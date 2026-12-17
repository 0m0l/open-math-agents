import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1
import Mathlib

/-!
# From finite disk covers back to Lebesgue measure, split by critical recurrence

Reduces `Mandelbrot.volume_frontier_mandelbrotSet_eq_zero.R1.H2.R1.H2`: for every height
`δ > 0` and every `m`, the part of `frontier Mandelbrot.mandelbrotSet` with `δ ≤ im c` is
covered by finitely many closed disks whose squared radii sum to at most `1 / (m + 1)`.

The covering statement is a consequence of a purely measure-theoretic fact proved here
(`exists_small_disk_cover`): every compact Lebesgue-null subset `K` of `ℂ` admits, for each
`e > 0`, a finite cover by closed disks with `∑ rᵢ² ≤ e`. Proof: by outer regularity pick an
open `U ⊇ K` of area `< π e / 25`; put a disk of radius `ρ(x) ≤ 1` around each `x ∈ K` with
closed disk inside `U`; extract a finite subcover by compactness; apply the Vitali covering
lemma with enlargement factor `5` to get a disjoint subfamily whose `5`-fold enlargements
still cover. Disjointness gives `π ∑ ρ_b² ≤ area U < π e / 25`, so the enlarged radii satisfy
`∑ (5 ρ_b)² ≤ e`. The upper boundary at height `≥ δ` is compact since the Mandelbrot set lies
in the closed disk of radius `2`.

It therefore suffices that the boundary in the open upper half-plane is Lebesgue-null. This
is split along the classical dynamical dichotomy for the critical orbit `fᶜᵏ(0)`:
* H1: parameters whose critical orbit is recurrent (returns arbitrarily late and arbitrarily
  close to the critical point `0`);
* H2: parameters whose critical orbit is not recurrent (Misiurewicz-type and
  Collet–Eckmann-type mechanisms).
-/

namespace OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1

open MeasureTheory Metric Set

/-- A compact Lebesgue-null subset of `ℂ` has finite closed-disk covers of arbitrarily small
total squared radius. -/
theorem exists_small_disk_cover {K : Set ℂ} (hK : IsCompact K) (h0 : volume K = 0)
    (e : ℝ) (he : 0 < e) :
    ∃ (N : ℕ) (z : Fin N → ℂ) (r : Fin N → ℝ), (∀ i, 0 ≤ r i) ∧
      (K ⊆ ⋃ i, closedBall (z i) (r i)) ∧ (∑ i, (r i) ^ 2) ≤ e := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hpos : (0 : ℝ) < Real.pi * (e / 25) := by positivity
  obtain ⟨U, hKU, hU, hvol⟩ := Set.exists_isOpen_lt_of_lt K (ENNReal.ofReal (Real.pi * (e / 25)))
    (by rw [h0]; exact ENNReal.ofReal_pos.mpr hpos)
  -- radius function
  have hrad : ∀ x ∈ K, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ closedBall x ρ ⊆ U := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
    refine ⟨min (ε / 2) 1, lt_min (half_pos hε) one_pos, min_le_right _ _, ?_⟩
    exact (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))).trans
      hball
  classical
  let ρ : ℂ → ℝ := fun x => if hx : x ∈ K then Classical.choose (hrad x hx) else 1
  have hρpos : ∀ x, 0 < ρ x := by
    intro x
    by_cases hx : x ∈ K
    · simp only [ρ, dif_pos hx]; exact (Classical.choose_spec (hrad x hx)).1
    · simp only [ρ, dif_neg hx]; exact one_pos
  have hρle : ∀ x, ρ x ≤ 1 := by
    intro x
    by_cases hx : x ∈ K
    · simp only [ρ, dif_pos hx]; exact (Classical.choose_spec (hrad x hx)).2.1
    · simp only [ρ, dif_neg hx]; exact le_rfl
  have hρU : ∀ x ∈ K, closedBall x (ρ x) ⊆ U := by
    intro x hx
    simp only [ρ, dif_pos hx]
    exact (Classical.choose_spec (hrad x hx)).2.2
  -- finite subcover
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x _ => ball_mem_nhds x (hρpos x))
  -- Vitali
  obtain ⟨u, hut, hdisj, henl⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    (↑t : Set ℂ) id ρ 1 (fun a _ => hρle a) 5 (by norm_num)
  let F : Finset ℂ := t.filter (fun b => b ∈ u)
  have hFu : (↑F : Set ℂ) = u := by
    ext b
    simp only [F, Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨hut h, h⟩⟩
  have hFK : ∀ b ∈ F, b ∈ K := fun b hb => htK b (Finset.mem_filter.mp hb).1
  -- the area estimate
  have hdisjF : (↑F : Set ℂ).PairwiseDisjoint (fun b => closedBall b (ρ b)) := by
    rw [hFu]; exact hdisj
  have hsumvol : ∑ b ∈ F, volume (closedBall b (ρ b)) ≤ volume U := by
    rw [← measure_biUnion_finset hdisjF (fun b _ => measurableSet_closedBall)]
    exact measure_mono (iUnion₂_subset fun b hb => hρU b (hFK b hb))
  have hvolball : ∀ b, volume (closedBall b (ρ b)) = ENNReal.ofReal (Real.pi * ρ b ^ 2) := by
    intro b
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (hρpos b).le,
      mul_comm, ENNReal.ofReal_mul hpi.le]
    congr 1
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi]
  have hreal : Real.pi * ∑ b ∈ F, ρ b ^ 2 < Real.pi * (e / 25) := by
    have h1 : ENNReal.ofReal (∑ b ∈ F, Real.pi * ρ b ^ 2) < ENNReal.ofReal (Real.pi * (e / 25)) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => by positivity)]
      simp_rw [← hvolball]
      exact lt_of_le_of_lt hsumvol hvol
    rw [Finset.mul_sum]
    exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp h1
  have hsum : ∑ b ∈ F, (5 * ρ b) ^ 2 ≤ e := by
    have h2 : ∑ b ∈ F, ρ b ^ 2 < e / 25 := lt_of_mul_lt_mul_left hreal hpi.le
    have h3 : ∑ b ∈ F, (5 * ρ b) ^ 2 = 25 * ∑ b ∈ F, ρ b ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
    rw [h3]; linarith
  -- the cover
  have hcovF : K ⊆ ⋃ b ∈ F, closedBall b (5 * ρ b) := by
    intro x hx
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp (hcov hx)
    obtain ⟨b, hb, hab⟩ := henl a (Finset.mem_coe.mpr ha)
    have hbF : b ∈ F := by rw [← Finset.mem_coe, hFu]; exact hb
    exact mem_iUnion₂.mpr ⟨b, hbF, hab (ball_subset_closedBall hxa)⟩
  -- reindex by `Fin F.card`
  let z : Fin F.card → ℂ := fun i => (F.equivFin.symm i : ℂ)
  refine ⟨F.card, z, fun i => 5 * ρ (z i), fun i => by have := hρpos (z i); positivity, ?_, ?_⟩
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp (hcovF hx)
    refine mem_iUnion.mpr ⟨F.equivFin ⟨b, hb⟩, ?_⟩
    simpa [z] using hxb
  · calc (∑ i, (5 * ρ (z i)) ^ 2) = ∑ b : F, (5 * ρ b) ^ 2 :=
          Equiv.sum_comp F.equivFin.symm (fun b : F => (5 * ρ b) ^ 2)
      _ = ∑ b ∈ F, (5 * ρ b) ^ 2 := Finset.sum_coe_sort F (fun b => (5 * ρ b) ^ 2)
      _ ≤ e := hsum

/-- The Mandelbrot set lies in the closed disk of radius `2`. -/
theorem mandelbrotSet_subset_closedBall :
    Mandelbrot.mandelbrotSet ⊆ closedBall (0 : ℂ) 2 := by
  intro z hz
  rw [Mandelbrot.mandelbrotSet_eq] at hz
  have h := hz 1
  rw [mem_closedBall, dist_zero_right]
  simpa using h

/-- The upper boundary above height `δ` is compact. -/
theorem isCompact_upper_frontier (δ : ℝ) :
    IsCompact (frontier Mandelbrot.mandelbrotSet ∩ {z : ℂ | δ ≤ z.im}) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_frontier.inter (isClosed_le continuous_const Complex.continuous_im)
  · refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset ?_
    intro x hx
    exact closure_minimal mandelbrotSet_subset_closedBall isClosed_closedBall
      (frontier_subset_closure hx.1)

/-- Recurrent critical orbit: boundary parameters in the open upper half-plane whose critical
orbit returns arbitrarily late and arbitrarily close to `0` form a Lebesgue-null set. -/
def H1 : Prop :=
  volume {c : ℂ | c ∈ frontier Mandelbrot.mandelbrotSet ∧ 0 < c.im ∧
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ 2 + c)^[k] 0‖ < ε} = 0

/-- Non-recurrent critical orbit: the remaining boundary parameters in the open upper
half-plane form a Lebesgue-null set. -/
def H2 : Prop :=
  volume {c : ℂ | c ∈ frontier Mandelbrot.mandelbrotSet ∧ 0 < c.im ∧
    ¬ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ 2 + c)^[k] 0‖ < ε} = 0

theorem main : H1 → H2 →
    OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1.H2 := by
  intro h1 h2 δ hδ m
  have hsub : frontier Mandelbrot.mandelbrotSet ∩ {z : ℂ | δ ≤ z.im} ⊆
      {c : ℂ | c ∈ frontier Mandelbrot.mandelbrotSet ∧ 0 < c.im ∧
        ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ 2 + c)^[k] 0‖ < ε} ∪
      {c : ℂ | c ∈ frontier Mandelbrot.mandelbrotSet ∧ 0 < c.im ∧
        ¬ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖(fun z : ℂ => z ^ 2 + c)^[k] 0‖ < ε} := by
    rintro x ⟨hx, hxi⟩
    have him : 0 < x.im := lt_of_lt_of_le hδ hxi
    by_cases hrec : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N,
        ‖(fun z : ℂ => z ^ 2 + x)^[k] 0‖ < ε
    · exact Or.inl ⟨hx, him, hrec⟩
    · exact Or.inr ⟨hx, him, hrec⟩
  have hnull : volume (frontier Mandelbrot.mandelbrotSet ∩ {z : ℂ | δ ≤ z.im}) = 0 :=
    measure_mono_null hsub (measure_union_null h1 h2)
  exact exists_small_disk_cover (isCompact_upper_frontier δ) hnull (1 / ((m : ℝ) + 1))
    (by positivity)

end OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1
