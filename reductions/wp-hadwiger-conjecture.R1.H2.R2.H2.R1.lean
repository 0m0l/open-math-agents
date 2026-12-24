import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R2
import Mathlib

/-!
# Nonpolytopal Hadwiger case from illumination of the body

The target asks, for a nonpolytopal convex body `K` (not a parallelepiped and
without a small polytopal summand), for one ratio `r < 1` such that every
finite sample of `K` is covered by `2^n - 1` translates of `r • K`.
We reduce this to the illumination form of the problem (Boltyanski–Hadwiger):
it suffices to find `2^n - 1` directions `d i` illuminating every point of `K`,
i.e. every `x ∈ K` has some `i` and `ε > 0` with `x + ε • d i ∈ interior K`.

The proof is Boltyanski's argument that illumination yields a covering with a
common ratio, made uniform by compactness of `K`:

* *common step.* If `y + ε • d ∈ interior K`, then for `(t, x)` near `(0, y)`
  with `x ∈ K` and `t > 0` we still have `x + t • d ∈ interior K`: openness
  of the interior moves `y` to `x`, and open segments from the closure into
  the interior stay in the interior. The tube lemma over the compact set `K`
  gives one `t > 0` that works for all points of `K`;
* *common ratio.* `(l, x) ↦ l⁻¹ • (x + t • d)` is continuous at `(1, y)`, so
  the tube lemma again gives one `l < 1` with `l⁻¹ • (x + t • d i) ∈ K` for a
  suitable `i`, for all `x ∈ K` at once;
* then `x = l • (l⁻¹ • (x + t • d i)) - t • d i` lies in `l • K - t • d i`,
  so all of `K` (in particular every finite sample) is covered with `r = l`.

The two hypotheses are the illumination statements in dimension three and in
dimensions at least four, under exactly the standing assumptions of the
target. Each is implied by the target, since for convex bodies the covering
and illumination numbers agree.
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R2_H2_R1

open OMA.S_wp_hadwiger_conjecture Filter Topology
open scoped Pointwise

/-- Illumination of a compact convex set gives a common step for all its points. -/
private lemma common_step {n m : ℕ} {K : Set (Fin n → ℝ)} (hc : IsCompact K) (hK : Convex ℝ K)
    (d : Fin m → Fin n → ℝ)
    (hd : ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ K, ∃ i, x + t • d i ∈ interior K := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, x ∈ K → 0 < t → ∃ i, x + t • d i ∈ interior K := by
    refine hc.eventually_forall_of_forall_eventually fun y hy => ?_
    obtain ⟨i, ε, hε, hq⟩ := hd y hy
    have h1 : ∀ᶠ z : ℝ × (Fin n → ℝ) in 𝓝 ((0 : ℝ), y), z.1 < ε :=
      continuousAt_fst.eventually (Iio_mem_nhds hε)
    have hcont : ContinuousAt (fun z : ℝ × (Fin n → ℝ) => z.2 + ε • d i) ((0 : ℝ), y) :=
      continuousAt_snd.add continuousAt_const
    have h2 : ∀ᶠ z : ℝ × (Fin n → ℝ) in 𝓝 ((0 : ℝ), y), z.2 + ε • d i ∈ interior K :=
      hcont.eventually (isOpen_interior.mem_nhds hq)
    filter_upwards [h1, h2] with z hz1 hz2 hzK hz0
    refine ⟨i, ?_⟩
    have hu : z.1 / ε ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨div_pos hz0 hε, (div_le_one hε).2 hz1.le⟩
    have key := hK.add_smul_sub_mem_interior' (subset_closure hzK) hz2 hu
    have e : (z.1 / ε) • (z.2 + ε • d i - z.2) = z.1 • d i := by
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ z.1 hε.ne']
    rwa [e] at key
  obtain ⟨t, ht, ht0⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin)).exists
  exact ⟨t, ht0, fun x hx => ht x hx hx ht0⟩

/-- A common step for a compact set gives a common dilation ratio `l < 1`. -/
private lemma common_ratio {n m : ℕ} {K : Set (Fin n → ℝ)} (hc : IsCompact K)
    (d : Fin m → Fin n → ℝ) (t : ℝ) (ht : ∀ x ∈ K, ∃ i, x + t • d i ∈ interior K) :
    ∃ l : ℝ, 0 < l ∧ l < 1 ∧ ∀ x ∈ K, ∃ i, l⁻¹ • (x + t • d i) ∈ K := by
  have hev : ∀ᶠ l in 𝓝 (1 : ℝ), ∀ x ∈ K, ∃ i, l⁻¹ • (x + t • d i) ∈ K := by
    refine hc.eventually_forall_of_forall_eventually fun y hy => ?_
    obtain ⟨i, hi⟩ := ht y hy
    have hcont : ContinuousAt (fun z : ℝ × (Fin n → ℝ) => z.1⁻¹ • (z.2 + t • d i))
        ((1 : ℝ), y) :=
      (continuousAt_fst.inv₀ (by norm_num)).smul (continuousAt_snd.add continuousAt_const)
    have hT : Tendsto (fun z : ℝ × (Fin n → ℝ) => z.1⁻¹ • (z.2 + t • d i))
        (𝓝 ((1 : ℝ), y)) (𝓝 (y + t • d i)) := by
      simpa using hcont.tendsto
    filter_upwards [hT.eventually (isOpen_interior.mem_nhds hi)] with z hz
    exact ⟨i, interior_subset hz⟩
  obtain ⟨l, hl, ⟨hl0, hl1⟩⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ l in 𝓝[<] (1 : ℝ), l ∈ Set.Ioo (0 : ℝ) 1 from
      Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num))).exists
  exact ⟨l, hl0, hl1, hl⟩

/-- Illumination of a compact convex set by `m` directions covers it by
`m` translates of one strict dilate. -/
private theorem cover_of_illum {n m : ℕ} {K : Set (Fin n → ℝ)} (hc : IsCompact K)
    (hK : Convex ℝ K) (d : Fin m → Fin n → ℝ)
    (hd : ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ F : Finset (Fin n → ℝ), (F : Set (Fin n → ℝ)) ⊆ K →
      ∃ v : Fin m → Fin n → ℝ, (F : Set (Fin n → ℝ)) ⊆ ⋃ i, (fun x => r • x + v i) '' K := by
  obtain ⟨t, -, ht⟩ := common_step hc hK d hd
  obtain ⟨l, hl0, hl1, hl⟩ := common_ratio hc d t ht
  refine ⟨l, hl0, hl1, fun F hF => ⟨fun i => -(t • d i), fun x hx => ?_⟩⟩
  obtain ⟨i, hi⟩ := hl x (hF hx)
  refine Set.mem_iUnion.2 ⟨i, l⁻¹ • (x + t • d i), hi, ?_⟩
  show l • (l⁻¹ • (x + t • d i)) + -(t • d i) = x
  rw [smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
  abel

/-- Illumination of a nonpolytopal convex body in `ℝ³` by seven directions. -/
def H1 : Prop := ∀ K : Set (Fin 3 → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty → ¬IsParallelepiped K →
    (∀ P : Finset (Fin 3 → ℝ), K ≠ convexHull ℝ (P : Set (Fin 3 → ℝ))) →
    (∀ Q : Finset (Fin 3 → ℝ), Q.card < 2 ^ 3 →
      (interior (convexHull ℝ (Q : Set (Fin 3 → ℝ)))).Nonempty →
      ∀ C : Set (Fin 3 → ℝ), Bornology.IsBounded C → K ≠ convexHull ℝ (Q : Set (Fin 3 → ℝ)) + C) →
    ∃ d : Fin (2 ^ 3 - 1) → Fin 3 → ℝ,
      ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K

/-- Illumination of a nonpolytopal convex body in `ℝⁿ`, `n ≥ 4`, by `2^n - 1` directions. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K →
    (interior K).Nonempty → ¬IsParallelepiped K →
    (∀ P : Finset (Fin n → ℝ), K ≠ convexHull ℝ (P : Set (Fin n → ℝ))) →
    (∀ Q : Finset (Fin n → ℝ), Q.card < 2 ^ n →
      (interior (convexHull ℝ (Q : Set (Fin n → ℝ)))).Nonempty →
      ∀ C : Set (Fin n → ℝ), Bornology.IsBounded C → K ≠ convexHull ℝ (Q : Set (Fin n → ℝ)) + C) →
    ∃ d : Fin (2 ^ n - 1) → Fin n → ℝ,
      ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1_H2_R2.H2 := by
  intro h3 h4 n hn K hc hK hint hpar hpoly hsum
  have hd : ∃ d : Fin (2 ^ n - 1) → Fin n → ℝ,
      ∀ x ∈ K, ∃ i, ∃ ε : ℝ, 0 < ε ∧ x + ε • d i ∈ interior K := by
    rcases Nat.lt_or_ge n 4 with h | h
    · obtain rfl : n = 3 := by omega
      exact h3 K hc hK hint hpar hpoly hsum
    · exact h4 n h K hc hK hint hpar hpoly hsum
  obtain ⟨d, hd⟩ := hd
  exact cover_of_illum hc hK d hd

end OMA.R_wp_hadwiger_conjecture_R1_H2_R2_H2_R1
