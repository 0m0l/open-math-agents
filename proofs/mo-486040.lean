import OMAStatements.S_mo_486040
import Mathlib

/-!
# Proof of characterization of spaces with geodesic tilings

We prove `OMA.S_mo_486040.main`:
- For `n = 1`, `stdSimplex ℝ (Fin 1)` is a singleton so `AdmitsTiling X 1` holds iff `X` is finite.
- For `n ≥ 2`, `AdmitsTiling X n` implies `Nonempty (Fin n ↪ X)` from any tile (`Nonempty X` ensures
  at least one tile). Conversely, given `f : Fin n ↪ X`, we use compactness and unique geodesics
  of `X` to construct a continuous surjection `unitInterval → X` (via a closed Cantor-like product
  embedded in `[0, 1]` and geodesic interpolation on complementary gaps), then build a mixing
  function `η` on `stdSimplex ℝ (Fin n)` with a single tile `tiles 0 = f`.
-/

namespace OMA.P_mo_486040

open OMA.S_mo_486040 Set

section GeodesicHelpers

noncomputable def geod {X : Type*} [MetricSpace X]
    (hgeod : ∀ x y : X, ∃! c : unitInterval → X, IsConstantSpeedGeodesic x y c)
    (x y : X) : unitInterval → X :=
  (hgeod x y).choose

lemma geod_spec {X : Type*} [MetricSpace X]
    (hgeod : ∀ x y : X, ∃! c : unitInterval → X, IsConstantSpeedGeodesic x y c)
    (x y : X) : IsConstantSpeedGeodesic x y (geod hgeod x y) :=
  (hgeod x y).choose_spec.1

lemma geod_zero {X : Type*} [MetricSpace X]
    (hgeod : ∀ x y : X, ∃! c : unitInterval → X, IsConstantSpeedGeodesic x y c)
    (x y : X) : geod hgeod x y 0 = x :=
  (geod_spec hgeod x y).1

lemma geod_one {X : Type*} [MetricSpace X]
    (hgeod : ∀ x y : X, ∃! c : unitInterval → X, IsConstantSpeedGeodesic x y c)
    (x y : X) : geod hgeod x y 1 = y :=
  (geod_spec hgeod x y).2.1

lemma geod_dist {X : Type*} [MetricSpace X]
    (hgeod : ∀ x y : X, ∃! c : unitInterval → X, IsConstantSpeedGeodesic x y c)
    (x y : X) (s t : unitInterval) :
    dist (geod hgeod x y s) (geod hgeod x y t) = dist s t * dist x y :=
  (geod_spec hgeod x y).2.2 s t

lemma geod_continuous {X : Type*} [MetricSpace X]
    (hgeod : ∀ x y : X, ∃! c : unitInterval → X, IsConstantSpeedGeodesic x y c)
    (x y : X) : Continuous (geod hgeod x y) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  refine ⟨ε / (dist x y + 1), div_pos hε (by positivity), fun t ht => ?_⟩
  rw [geod_dist hgeod x y t s]
  by_cases hxy : dist x y = 0
  · simp [hxy]
    exact hε
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    calc
      dist t s * dist x y < (ε / (dist x y + 1)) * dist x y :=
        mul_lt_mul_of_pos_right ht hpos
      _ ≤ ε := by
        have hnonneg : 0 ≤ dist x y := dist_nonneg
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith

lemma geod_dist_zero_le {X : Type*} [MetricSpace X]
    (hgeod : ∀ x y : X, ∃! c : unitInterval → X, IsConstantSpeedGeodesic x y c)
    (x y : X) (t : unitInterval) :
    dist (geod hgeod x y t) x ≤ dist x y := by
  nth_rw 2 [← geod_zero hgeod x y]
  rw [geod_dist hgeod x y t 0]
  have h1 : dist t (0 : unitInterval) ≤ 1 := by
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    change |(t : ℝ) - 0| ≤ 1
    rw [sub_zero, abs_of_nonneg ht0]
    exact ht1
  calc
    dist t (0 : unitInterval) * dist x y ≤ 1 * dist x y :=
      mul_le_mul_of_nonneg_right h1 dist_nonneg
    _ = dist x y := one_mul _

end GeodesicHelpers

section CompactSurjection

lemma exists_finite_net {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] (r : ℝ)
    (hr : 0 < r) : ∃ (m : ℕ) (B : Fin m → X), 0 < m ∧ ∀ x : X, ∃ i : Fin m, dist x (B i) < r := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => Metric.ball x r)
    (fun _ => Metric.isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hx₀ : x₀ ∈ ⋃ i ∈ t, Metric.ball i r := ht (mem_univ x₀)
    rcases mem_iUnion₂.mp hx₀ with ⟨i, hi, _⟩
    exact ⟨i, hi⟩
  let e := t.equivFin
  refine ⟨t.card, fun i => (e.symm i).1, Finset.Nonempty.card_pos ht_ne, fun x => ?_⟩
  have hx : x ∈ ⋃ i ∈ t, Metric.ball i r := ht (mem_univ x)
  rcases mem_iUnion₂.mp hx with ⟨y, hy, hxy⟩
  refine ⟨e ⟨y, hy⟩, ?_⟩
  simpa [Metric.mem_ball] using hxy

def validSeq {X : Type*} [MetricSpace X] (M : ℕ → ℕ) (B : ∀ k, Fin (M k) → X)
    (p : (k : ℕ) → Fin (M k)) : Prop :=
  ∀ k : ℕ, dist (B k (p k)) (B (k + 1) (p (k + 1))) ≤ 2 * (1 / 2 : ℝ) ^ k

lemma isClosed_validSeq {X : Type*} [MetricSpace X] (M : ℕ → ℕ) (B : ∀ k, Fin (M k) → X) :
    IsClosed {p : (k : ℕ) → Fin (M k) | validSeq M B p} := by
  have heq : {p : (k : ℕ) → Fin (M k) | validSeq M B p} =
      ⋂ k : ℕ, {p | dist (B k (p k)) (B (k + 1) (p (k + 1))) ≤ 2 * (1 / 2 : ℝ) ^ k} := by
    ext p
    simp [validSeq]
  rw [heq]
  refine isClosed_iInter fun k => ?_
  have hc1 : Continuous fun p : (j : ℕ) → Fin (M j) => B k (p k) :=
    continuous_of_discreteTopology.comp (continuous_apply k)
  have hc2 : Continuous fun p : (j : ℕ) → Fin (M j) => B (k + 1) (p (k + 1)) :=
    continuous_of_discreteTopology.comp (continuous_apply (k + 1))
  exact isClosed_le (hc1.dist hc2) continuous_const

lemma cauchy_of_validSeq {X : Type*} [MetricSpace X] (M : ℕ → ℕ) (B : ∀ k, Fin (M k) → X)
    {p : (k : ℕ) → Fin (M k)} (hp : validSeq M B p) :
    CauchySeq (fun k => B k (p k)) := by
  refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 2 (by norm_num) fun k => ?_
  simpa [mul_comm] using hp k

lemma exists_limit_of_validSeq {X : Type*} [MetricSpace X] [CompactSpace X]
    (M : ℕ → ℕ) (B : ∀ k, Fin (M k) → X)
    (p : {p : (k : ℕ) → Fin (M k) // validSeq M B p}) :
    ∃ x : X, Filter.Tendsto (fun k => B k (p.1 k)) Filter.atTop (nhds x) := by
  obtain ⟨x, _, hx⟩ := cauchySeq_tendsto_of_isComplete isCompact_univ.isComplete
    (fun k => mem_univ (B k (p.1 k))) (cauchy_of_validSeq M B p.2)
  exact ⟨x, hx⟩

noncomputable def limitOfValid {X : Type*} [MetricSpace X] [CompactSpace X]
    (M : ℕ → ℕ) (B : ∀ k, Fin (M k) → X)
    (p : {p : (k : ℕ) → Fin (M k) // validSeq M B p}) : X :=
  (exists_limit_of_validSeq M B p).choose

lemma tendsto_limitOfValid {X : Type*} [MetricSpace X] [CompactSpace X]
    (M : ℕ → ℕ) (B : ∀ k, Fin (M k) → X)
    (p : {p : (k : ℕ) → Fin (M k) // validSeq M B p}) :
    Filter.Tendsto (fun k => B k (p.1 k)) Filter.atTop (nhds (limitOfValid M B p)) :=
  (exists_limit_of_validSeq M B p).choose_spec

lemma dist_B_limitOfValid_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (M : ℕ → ℕ) (B : ∀ k, Fin (M k) → X)
    (p : {p : (k : ℕ) → Fin (M k) // validSeq M B p}) (k : ℕ) :
    dist (B k (p.1 k)) (limitOfValid M B p) ≤ 4 * (1 / 2 : ℝ) ^ k := by
  have hstep : ∀ m : ℕ, dist (B k (p.1 k)) (B (k + m) (p.1 (k + m))) ≤
      4 * (1 / 2 : ℝ) ^ k - 4 * (1 / 2 : ℝ) ^ (k + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have htri := dist_triangle (B k (p.1 k)) (B (k + m) (p.1 (k + m)))
        (B (k + m + 1) (p.1 (k + m + 1)))
      have hnext := p.2 (k + m)
      have hpow : 4 * (1 / 2 : ℝ) ^ (k + m + 1) =
          4 * (1 / 2 : ℝ) ^ (k + m) - 2 * (1 / 2 : ℝ) ^ (k + m) := by
        rw [pow_succ]
        ring
      rw [← add_assoc]
      linarith
  have hm : Filter.Tendsto (fun m => dist (B k (p.1 k)) (B (k + m) (p.1 (k + m))))
      Filter.atTop (nhds (dist (B k (p.1 k)) (limitOfValid M B p))) :=
    tendsto_const_nhds.dist ((tendsto_limitOfValid M B p).comp
      (by simpa [add_comm] using Filter.tendsto_add_atTop_nat k))
  have hbound : ∀ m : ℕ, dist (B k (p.1 k)) (B (k + m) (p.1 (k + m))) ≤ 4 * (1 / 2 : ℝ) ^ k := by
    intro m
    have hnonneg : 0 ≤ 4 * (1 / 2 : ℝ) ^ (k + m) := by positivity
    linarith [hstep m]
  exact le_of_tendsto hm (Filter.Eventually.of_forall hbound)

lemma continuous_limitOfValid {X : Type*} [MetricSpace X] [CompactSpace X]
    (M : ℕ → ℕ) (B : ∀ k, Fin (M k) → X) :
    Continuous (limitOfValid M B) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 8))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hk' : 8 * (1 / 2 : ℝ) ^ k < ε := by linarith
  have hopen : IsOpen {p : {p : (k : ℕ) → Fin (M k) // validSeq M B p} | p.1 k = p₀.1 k} := by
    have hc : Continuous fun p : {p : (j : ℕ) → Fin (M j) // validSeq M B p} => p.1 k :=
      (continuous_apply k).comp continuous_subtype_val
    exact (isOpen_discrete {p₀.1 k}).preimage hc
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨{p | p.1 k = p₀.1 k}, hopen.mem_nhds rfl, fun p hp => ?_⟩
  have h1 := dist_B_limitOfValid_le M B p k
  have h2 := dist_B_limitOfValid_le M B p₀ k
  have hpeq : p.1 k = p₀.1 k := hp
  have htri : dist (limitOfValid M B p) (limitOfValid M B p₀) ≤
      dist (limitOfValid M B p) (B k (p.1 k)) + dist (B k (p₀.1 k)) (limitOfValid M B p₀) := by
    rw [← hpeq]
    exact dist_triangle _ _ _
  rw [dist_comm (limitOfValid M B p) (B k (p.1 k))] at htri
  linarith

noncomputable def prodDenom (M : ℕ → ℕ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range (k + 1), (2 * ((M j : ℝ) + 1))

lemma prodDenom_pos (M : ℕ → ℕ) (k : ℕ) : 0 < prodDenom M k := by
  refine Finset.prod_pos fun j _ => ?_
  positivity

lemma prodDenom_add (M : ℕ → ℕ) (k m : ℕ) :
    prodDenom M (m + k + 1) =
      prodDenom M k * ∏ j ∈ Finset.Ico (k + 1) (m + k + 2), (2 * ((M j : ℝ) + 1)) := by
  unfold prodDenom
  have hle : k + 1 ≤ m + k + 2 := by omega
  rw [← Finset.prod_range_mul_prod_Ico _ hle]

noncomputable def embedTerm (M : ℕ → ℕ) (p : (k : ℕ) → Fin (M k)) (k : ℕ) : ℝ :=
  ((p k : ℕ) : ℝ) / prodDenom M k

lemma embedTerm_nonneg (M : ℕ → ℕ) (p : (k : ℕ) → Fin (M k)) (k : ℕ) :
    0 ≤ embedTerm M p k :=
  div_nonneg (Nat.cast_nonneg _) (prodDenom_pos M k).le

lemma embedTerm_le_half_pow (M : ℕ → ℕ) (hM : ∀ k, 0 < M k)
    (p : (k : ℕ) → Fin (M k)) (k : ℕ) :
    embedTerm M p k ≤ (1 / 2 : ℝ) ^ (k + 1) := by
  unfold embedTerm
  have hlt : ((p k : ℕ) : ℝ) ≤ (M k : ℝ) + 1 := by
    have h1 : (p k : ℕ) ≤ M k := (p k).isLt.le
    have h2 : ((p k : ℕ) : ℝ) ≤ M k := by exact_mod_cast h1
    linarith
  have hge : (2 : ℝ) ^ k * (2 * ((M k : ℝ) + 1)) ≤ prodDenom M k := by
    unfold prodDenom
    rw [Finset.prod_range_succ]
    have h2 : (2 : ℝ) ^ k ≤ ∏ j ∈ Finset.range k, (2 * ((M j : ℝ) + 1)) := by
      have h1 : (2 : ℝ) ^ k = ∏ _j ∈ Finset.range k, (2 : ℝ) := by simp
      rw [h1]
      refine Finset.prod_le_prod (fun _ _ => by norm_num) fun j _ => ?_
      have hMj : (1 : ℝ) ≤ M j := by exact_mod_cast hM j
      linarith
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  calc
    ((p k : ℕ) : ℝ) / prodDenom M k
        ≤ ((M k : ℝ) + 1) / ((2 : ℝ) ^ k * (2 * ((M k : ℝ) + 1))) :=
          div_le_div₀ (by positivity) hlt (by positivity) hge
    _ = (1 / 2 : ℝ) ^ (k + 1) := by
      have hne : (M k : ℝ) + 1 ≠ 0 := by positivity
      have hpow : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc
        ((M k : ℝ) + 1) / ((2 : ℝ) ^ k * (2 * ((M k : ℝ) + 1)))
            = 1 / (2 * (2 : ℝ) ^ k) := by field_simp [hne]
        _ = (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ', one_div, one_div, mul_inv, inv_pow, mul_comm]

lemma embedTerm_summable (M : ℕ → ℕ) (hM : ∀ k, 0 < M k) (p : (k : ℕ) → Fin (M k)) :
    Summable (embedTerm M p) := by
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
    simpa [pow_succ'] using (summable_geometric_two.mul_left (1 / 2 : ℝ))
  exact Summable.of_nonneg_of_le (embedTerm_nonneg M p) (embedTerm_le_half_pow M hM p) hgeo

lemma tsum_half_pow_succ : (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1)) = 1 := by
  have h1 : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) = fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k
    rw [pow_succ', mul_comm]
  rw [h1, tsum_mul_left, tsum_geometric_two]
  norm_num

lemma tsum_half_pow_shift (N : ℕ) :
    (∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1)) = (1 / 2 : ℝ) ^ N := by
  have h1 : (fun k : ℕ => (1 / 2 : ℝ) ^ (k + N + 1)) =
      fun k : ℕ => (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ (k + 1) := by
    ext k
    rw [show k + N + 1 = N + (k + 1) by omega, pow_add]
  rw [h1, tsum_mul_left, tsum_half_pow_succ, mul_one]

noncomputable def embedP (M : ℕ → ℕ) (hM : ∀ k, 0 < M k)
    (p : (k : ℕ) → Fin (M k)) : unitInterval :=
  ⟨∑' k : ℕ, embedTerm M p k, by
    refine ⟨tsum_nonneg (embedTerm_nonneg M p), ?_⟩
    have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) := by
      simpa [pow_succ'] using (summable_geometric_two.mul_left (1 / 2 : ℝ))
    calc
      ∑' k : ℕ, embedTerm M p k ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) :=
        (embedTerm_summable M hM p).tsum_le_tsum (embedTerm_le_half_pow M hM p) hgeo
      _ = 1 := tsum_half_pow_succ⟩

lemma embedP_continuous (M : ℕ → ℕ) (hM : ∀ k, 0 < M k) :
    Continuous (embedP M hM) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hopen : IsOpen {p : (k : ℕ) → Fin (M k) | ∀ k ∈ Finset.range N, p k = p₀ k} := by
    have heq : {p : (k : ℕ) → Fin (M k) | ∀ k ∈ Finset.range N, p k = p₀ k} =
        ⋂ k ∈ Finset.range N, {p | p k = p₀ k} := by
      ext p
      simp
    rw [heq]
    refine isOpen_biInter_finset fun k _ => ?_
    exact (isOpen_discrete {p₀ k}).preimage
      (continuous_apply k : Continuous fun p : ((j : ℕ) → Fin (M j)) => p k)
  rw [Filter.eventually_iff_exists_mem]
  refine ⟨{p | ∀ k ∈ Finset.range N, p k = p₀ k}, hopen.mem_nhds (fun _ _ => rfl), fun p hp => ?_⟩
  have hsplit := ((embedTerm_summable M hM p).sum_add_tsum_nat_add N).symm
  have hsplit₀ := ((embedTerm_summable M hM p₀).sum_add_tsum_nat_add N).symm
  have hfin : ∑ k ∈ Finset.range N, embedTerm M p k =
      ∑ k ∈ Finset.range N, embedTerm M p₀ k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp [embedTerm, hp k hk]
  have htail : ∀ q : (k : ℕ) → Fin (M k),
      0 ≤ (∑' k : ℕ, embedTerm M q (k + N)) ∧
        (∑' k : ℕ, embedTerm M q (k + N)) ≤ (1 / 2 : ℝ) ^ N := by
    intro q
    have hsumq : Summable (fun k : ℕ => embedTerm M q (k + N)) :=
      (embedTerm_summable M hM q).comp_injective (add_left_injective N)
    have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ (k + N + 1)) := by
      refine (summable_geometric_two.mul_left ((1 / 2 : ℝ) ^ (N + 1))).congr fun k => ?_
      rw [show k + N + 1 = (N + 1) + k by omega, pow_add]
      ring
    refine ⟨tsum_nonneg fun k => embedTerm_nonneg M q (k + N), ?_⟩
    calc
      ∑' k : ℕ, embedTerm M q (k + N)
          ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + N + 1) :=
            hsumq.tsum_le_tsum (fun k => embedTerm_le_half_pow M hM q (k + N)) hgeo
      _ = (1 / 2 : ℝ) ^ N := tsum_half_pow_shift N
  have ht1 := htail p
  have ht0 := htail p₀
  have hdiff : |(embedP M hM p : ℝ) - (embedP M hM p₀ : ℝ)| ≤ (1 / 2 : ℝ) ^ N := by
    change |∑' k, embedTerm M p k - ∑' k, embedTerm M p₀ k| ≤ (1 / 2 : ℝ) ^ N
    rw [hsplit, hsplit₀, hfin]
    have hsub : (∑ k ∈ Finset.range N, embedTerm M p₀ k + ∑' k, embedTerm M p (k + N)) -
        (∑ k ∈ Finset.range N, embedTerm M p₀ k + ∑' k, embedTerm M p₀ (k + N)) =
        (∑' k, embedTerm M p (k + N)) - (∑' k, embedTerm M p₀ (k + N)) := by ring
    rw [hsub, abs_le]
    constructor <;> linarith
  exact lt_of_le_of_lt hdiff hN

lemma embedTerm_tail_bound (M : ℕ → ℕ) (hM : ∀ k, 0 < M k)
    (p : (k : ℕ) → Fin (M k)) (k m : ℕ) :
    embedTerm M p (m + (k + 1)) ≤
      (1 / prodDenom M k) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m) := by
  unfold embedTerm
  have hadd : m + (k + 1) = m + k + 1 := by omega
  rw [hadd, prodDenom_add M k m]
  have hico : ∏ j ∈ Finset.Ico (k + 1) (m + k + 2), (2 * ((M j : ℝ) + 1)) =
      (∏ j ∈ Finset.Ico (k + 1) (m + k + 1), (2 * ((M j : ℝ) + 1))) *
        (2 * ((M (m + k + 1) : ℝ) + 1)) := by
    rw [Finset.prod_Ico_succ_top (by omega : k + 1 ≤ m + k + 1)]
  rw [hico]
  have h4 : (4 : ℝ) ^ m ≤ ∏ j ∈ Finset.Ico (k + 1) (m + k + 1), (2 * ((M j : ℝ) + 1)) := by
    have hcard : (Finset.Ico (k + 1) (m + k + 1)).card = m := by
      rw [Nat.card_Ico]
      omega
    have h1 : (4 : ℝ) ^ m = ∏ _j ∈ Finset.Ico (k + 1) (m + k + 1), (4 : ℝ) := by
      rw [Finset.prod_const, hcard]
    rw [h1]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun j _ => ?_
    have hMj : (1 : ℝ) ≤ M j := by exact_mod_cast hM j
    linarith
  have hlt : ((p (m + k + 1) : ℕ) : ℝ) ≤ (M (m + k + 1) : ℝ) + 1 := by
    have h1 : (p (m + k + 1) : ℕ) ≤ M (m + k + 1) := (p (m + k + 1)).isLt.le
    have h2 : ((p (m + k + 1) : ℕ) : ℝ) ≤ M (m + k + 1) := by exact_mod_cast h1
    linarith
  have hposD : 0 < prodDenom M k := prodDenom_pos M k
  have hden : prodDenom M k * (4 : ℝ) ^ m * (2 * ((M (m + k + 1) : ℝ) + 1)) ≤
      prodDenom M k *
        ((∏ j ∈ Finset.Ico (k + 1) (m + k + 1), (2 * ((M j : ℝ) + 1))) *
          (2 * ((M (m + k + 1) : ℝ) + 1))) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (by positivity)) hposD.le
  calc
    ((p (m + k + 1) : ℕ) : ℝ) /
        (prodDenom M k *
          ((∏ j ∈ Finset.Ico (k + 1) (m + k + 1), (2 * ((M j : ℝ) + 1))) *
            (2 * ((M (m + k + 1) : ℝ) + 1))))
        ≤ ((M (m + k + 1) : ℝ) + 1) /
            (prodDenom M k * (4 : ℝ) ^ m * (2 * ((M (m + k + 1) : ℝ) + 1))) :=
          div_le_div₀ (by positivity) hlt (by positivity) hden
    _ = (1 / prodDenom M k) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m) := by
      have hne1 : prodDenom M k ≠ 0 := hposD.ne'
      have hne2 : (M (m + k + 1) : ℝ) + 1 ≠ 0 := by positivity
      have hpow : (4 : ℝ) ^ m * (1 / 4 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
      field_simp [hne1, hne2]
      exact hpow.symm

lemma embedP_lt_of_first_diff (M : ℕ → ℕ) (hM : ∀ k, 0 < M k)
    {p q : (k : ℕ) → Fin (M k)} (k : ℕ)
    (hpref : ∀ j < k, p j = q j) (hlt : (p k : ℕ) < (q k : ℕ)) :
    (embedP M hM p : ℝ) < (embedP M hM q : ℝ) := by
  have hsplit_p := ((embedTerm_summable M hM p).sum_add_tsum_nat_add (k + 1)).symm
  have hsplit_q := ((embedTerm_summable M hM q).sum_add_tsum_nat_add (k + 1)).symm
  change ∑' j, embedTerm M p j < ∑' j, embedTerm M q j
  rw [hsplit_p, hsplit_q, Finset.sum_range_succ, Finset.sum_range_succ]
  have hpref_sum : ∑ j ∈ Finset.range k, embedTerm M p j =
      ∑ j ∈ Finset.range k, embedTerm M q j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [embedTerm, hpref j (Finset.mem_range.mp hj)]
  have hdiff_k : embedTerm M p k + 1 / prodDenom M k ≤ embedTerm M q k := by
    unfold embedTerm
    have hle1 : ((p k : ℕ) : ℝ) + 1 ≤ (q k : ℕ) := by exact_mod_cast hlt
    rw [← add_div]
    exact div_le_div_of_nonneg_right hle1 (prodDenom_pos M k).le
  have hsum_p_tail : Summable (fun m : ℕ => embedTerm M p (m + (k + 1))) :=
    (embedTerm_summable M hM p).comp_injective (add_left_injective (k + 1))
  have hsum_geom4 : Summable (fun m : ℕ => (1 / 4 : ℝ) ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum_bound : Summable (fun m : ℕ => (1 / prodDenom M k) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m)) :=
    (hsum_geom4.mul_left (1 / 2 : ℝ)).mul_left (1 / prodDenom M k)
  have htail_p : ∑' m : ℕ, embedTerm M p (m + (k + 1)) ≤ (2 / 3 : ℝ) / prodDenom M k := by
    calc
      ∑' m : ℕ, embedTerm M p (m + (k + 1))
          ≤ ∑' m : ℕ, (1 / prodDenom M k) * ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ m) :=
            hsum_p_tail.tsum_le_tsum (embedTerm_tail_bound M hM p k) hsum_bound
      _ = (1 / prodDenom M k) * ((1 / 2 : ℝ) * ∑' m : ℕ, (1 / 4 : ℝ) ^ m) := by
        rw [tsum_mul_left, tsum_mul_left]
      _ = (1 / prodDenom M k) * ((1 / 2 : ℝ) * (1 - 1 / 4 : ℝ)⁻¹) := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (2 / 3 : ℝ) / prodDenom M k := by ring
  have htail_q : 0 ≤ ∑' m : ℕ, embedTerm M q (m + (k + 1)) :=
    tsum_nonneg fun m => embedTerm_nonneg M q (m + (k + 1))
  have hstrict : (2 / 3 : ℝ) / prodDenom M k < 1 / prodDenom M k := by
    exact div_lt_div_of_pos_right (by norm_num) (prodDenom_pos M k)
  linarith

lemma embedP_injective (M : ℕ → ℕ) (hM : ∀ k, 0 < M k) :
    Function.Injective (embedP M hM) := by
  classical
  intro p q hpq
  by_contra hne
  have hex : ∃ k : ℕ, p k ≠ q k := by
    by_contra hall
    apply hne
    funext k
    by_contra hk
    exact hall ⟨k, hk⟩
  let k := Nat.find hex
  have hk_ne : p k ≠ q k := Nat.find_spec hex
  have hpref : ∀ j < k, p j = q j := fun j hj => by
    by_contra hneq
    exact Nat.find_min hex hj hneq
  have hval_ne : (p k : ℕ) ≠ (q k : ℕ) := fun h => hk_ne (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · have hlt' := embedP_lt_of_first_diff M hM k hpref hlt
    rw [hpq] at hlt'
    exact lt_irrefl _ hlt'
  · have hlt' := embedP_lt_of_first_diff M hM k (fun j hj => (hpref j hj).symm) hgt
    rw [hpq] at hlt'
    exact lt_irrefl _ hlt'

end CompactSurjection

section GapExtension

lemma exists_continuous_surjective_unitInterval {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (hgeod : ∀ x y : X, ∃! c : unitInterval → X, IsConstantSpeedGeodesic x y c) :
    ∃ γ : unitInterval → X, Continuous γ ∧ Function.Surjective γ := by
  classical
  choose M B hM hcov using fun k : ℕ => exists_finite_net (X := X) ((1 / 2 : ℝ) ^ k) (by positivity)
  let P := (k : ℕ) → Fin (M k)
  let S : Set P := {p : P | validSeq M B p}
  have hS_closed : IsClosed S := isClosed_validSeq M B
  have hS_compact : IsCompact S := hS_closed.isCompact
  let eS : S → unitInterval := fun p => embedP M hM p.1
  have heS_cont : Continuous eS := (embedP_continuous M hM).comp continuous_subtype_val
  have heS_inj : Function.Injective eS := (embedP_injective M hM).comp Subtype.coe_injective
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
  let eqv := Equiv.ofInjective eS heS_inj
  have heqv : Continuous eqv := heS_cont.subtype_mk _
  let homeo : S ≃ₜ range eS := heqv.homeoOfEquivCompactToT2
  let K' : Set ℝ := Subtype.val '' range eS
  have hK'_compact : IsCompact K' :=
    (isCompact_range heS_cont).image continuous_subtype_val
  have hK'_closed : IsClosed K' := hK'_compact.isClosed
  let K : Set ℝ := insert 0 (insert 1 K')
  have hK_compact : IsCompact K := hK'_compact.insert 1 |>.insert 0
  have hK_closed : IsClosed K := hK_compact.isClosed
  have hK_sub : K ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    rcases ht with rfl | rfl | ⟨u, _, rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact u.2
  have h0K : (0 : ℝ) ∈ K := mem_insert 0 _
  have h1K : (1 : ℝ) ∈ K := mem_insert_of_mem 0 (mem_insert 1 _)
  let x₀ : X := Classical.arbitrary X
  let hKR : ℝ → X := fun t =>
    if ht : t ∈ K' then
      limitOfValid M B (homeo.symm ⟨⟨t, by
        rcases ht with ⟨u, _, rfl⟩
        exact u.2⟩, by
        rcases ht with ⟨u, hu, rfl⟩
        exact hu⟩)
    else x₀
  have hKR_surj : ∀ x : X, ∃ t ∈ K, hKR t = x := by
    intro x
    choose p hp using fun k : ℕ => hcov k x
    have hp_valid : validSeq M B p := by
      intro k
      have htri := dist_triangle (B k (p k)) x (B (k + 1) (p (k + 1)))
      have hk1 : dist (B k (p k)) x < (1 / 2 : ℝ) ^ k := by rw [dist_comm]; exact hp k
      have hk2 : dist x (B (k + 1) (p (k + 1))) < (1 / 2 : ℝ) ^ (k + 1) := hp (k + 1)
      have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
        rw [pow_succ']
        have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
        linarith
      linarith
    let ps : S := ⟨p, hp_valid⟩
    have hlim_eq : limitOfValid M B ps = x := by
      refine tendsto_nhds_unique (tendsto_limitOfValid M B ps) ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun k hk => ?_⟩
      have hdk : dist (B k (ps.1 k)) x < (1 / 2 : ℝ) ^ k := by
        rw [dist_comm]
        exact hp k
      have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      linarith
    let u := eS ps
    have huK' : (u : ℝ) ∈ K' := ⟨u, ⟨ps, rfl⟩, rfl⟩
    refine ⟨u.1, mem_insert_of_mem 0 (mem_insert_of_mem 1 huK'), ?_⟩
    simp only [hKR, dif_pos huK']
    have hsymm : homeo.symm ⟨u, ⟨ps, rfl⟩⟩ = ps := homeo.symm_apply_apply ps
    rw [show (⟨⟨(u : ℝ), _⟩, _⟩ : range eS) = ⟨u, ⟨ps, rfl⟩⟩ from rfl, hsymm]
    exact hlim_eq
  have hKR_cont : ContinuousOn hKR K := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    by_cases ht₀' : t₀ ∈ K'
    · have hcont_comp : Continuous (fun z : range eS => limitOfValid M B (homeo.symm z)) :=
        (continuous_limitOfValid M B).comp homeo.symm.continuous
      let z₀ : range eS := ⟨⟨t₀, by rcases ht₀' with ⟨u, _, rfl⟩; exact u.2⟩,
        by rcases ht₀' with ⟨u, hu, rfl⟩; exact hu⟩
      have hcat := hcont_comp.continuousAt (x := z₀)
      rw [ContinuousAt, Metric.tendsto_nhds] at hcat
      have hmem := hcat ε hε
      rw [Metric.eventually_nhds_iff] at hmem
      rcases hmem with ⟨δ₁, hδ₁_pos, hδ₁⟩
      let δ₀ := min (if t₀ = 0 then 1 else |t₀ - 0|) (if t₀ = 1 then 1 else |t₀ - 1|)
      have hδ₀_pos : 0 < δ₀ := by
        refine lt_min ?_ ?_
        · split_ifs with h0
          · norm_num
          · exact abs_pos.mpr (sub_ne_zero.mpr h0)
        · split_ifs with h1
          · norm_num
          · exact abs_pos.mpr (sub_ne_zero.mpr h1)
      refine ⟨min δ₁ δ₀, lt_min hδ₁_pos hδ₀_pos, fun t htK hdist => ?_⟩
      have ht' : t ∈ K' := by
        rcases htK with rfl | rfl | ht'
        · by_cases h0K' : (0 : ℝ) ∈ K'
          · exact h0K'
          · exfalso
            have ht0_ne0 : t₀ ≠ 0 := fun h => h0K' (h ▸ ht₀')
            have hlt : |0 - t₀| < δ₀ := lt_of_lt_of_le hdist (min_le_right _ _)
            have hle : δ₀ ≤ if t₀ = 0 then 1 else |t₀ - 0| := min_le_left _ _
            rw [if_neg ht0_ne0, abs_sub_comm] at hle
            linarith
        · by_cases h1K' : (1 : ℝ) ∈ K'
          · exact h1K'
          · exfalso
            have ht0_ne1 : t₀ ≠ 1 := fun h => h1K' (h ▸ ht₀')
            have hlt : |1 - t₀| < δ₀ := lt_of_lt_of_le hdist (min_le_right _ _)
            have hle : δ₀ ≤ if t₀ = 1 then 1 else |t₀ - 1| := min_le_right _ _
            rw [if_neg ht0_ne1, abs_sub_comm] at hle
            linarith
        · exact ht'
      simp only [hKR, dif_pos ht', dif_pos ht₀']
      let z : range eS := ⟨⟨t, by rcases ht' with ⟨u, _, rfl⟩; exact u.2⟩,
        by rcases ht' with ⟨u, hu, rfl⟩; exact hu⟩
      refine hδ₁ (y := z) ?_
      exact lt_of_lt_of_le hdist (min_le_left _ _)
    · have hopen_c : IsOpen (K'ᶜ) := hK'_closed.isOpen_compl
      rw [Metric.isOpen_iff] at hopen_c
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hopen_c t₀ ht₀'
      refine ⟨min δ₁ (1 / 2), lt_min hδ₁_pos (by norm_num), fun t htK hdist => ?_⟩
      have ht_eq : t = t₀ := by
        have ht_not : t ∉ K' := fun h => hδ₁ (Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_left _ _))) h
        have hlt1 : |t - t₀| < 1 / 2 := lt_of_lt_of_le hdist (min_le_right _ _)
        rcases ht₀ with rfl | rfl | h0
        · rcases htK with rfl | rfl | ht'
          · rfl
          · norm_num at hlt1
          · exact False.elim (ht_not ht')
        · rcases htK with rfl | rfl | ht'
          · norm_num at hlt1
          · rfl
          · exact False.elim (ht_not ht')
        · exact False.elim (ht₀' h0)
      subst ht_eq
      simpa using hε
  let a : ℝ → ℝ := fun t => sSup {s ∈ K | s ≤ t}
  let b : ℝ → ℝ := fun t => sInf {s ∈ K | t ≤ s}
  have ha_mem : ∀ t ∈ Icc (0 : ℝ) 1, a t ∈ K ∧ 0 ≤ a t ∧ a t ≤ t := by
    intro t ht
    have hne : {s ∈ K | s ≤ t}.Nonempty := ⟨0, h0K, ht.1⟩
    have hbdd : BddAbove {s ∈ K | s ≤ t} := ⟨1, fun s hs => (hK_sub hs.1).2⟩
    have hcl : IsClosed {s ∈ K | s ≤ t} := hK_closed.inter isClosed_Iic
    have hmem := hcl.csSup_mem hne hbdd
    exact ⟨hmem.1, le_csSup hbdd ⟨h0K, ht.1⟩, hmem.2⟩
  have hb_mem : ∀ t ∈ Icc (0 : ℝ) 1, b t ∈ K ∧ t ≤ b t ∧ b t ≤ 1 := by
    intro t ht
    have hne : {s ∈ K | t ≤ s}.Nonempty := ⟨1, h1K, ht.2⟩
    have hbdd : BddBelow {s ∈ K | t ≤ s} := ⟨0, fun s hs => (hK_sub hs.1).1⟩
    have hcl : IsClosed {s ∈ K | t ≤ s} := hK_closed.inter isClosed_Ici
    have hmem := hcl.csInf_mem hne hbdd
    exact ⟨hmem.1, hmem.2, csInf_le hbdd ⟨h1K, ht.2⟩⟩
  have ha_of_mem : ∀ t ∈ K, a t = t := fun t ht => by
    have h := ha_mem t (hK_sub ht)
    have hbdd : BddAbove {s ∈ K | s ≤ t} := ⟨1, fun s hs => (hK_sub hs.1).2⟩
    exact le_antisymm h.2.2 (le_csSup hbdd ⟨ht, le_rfl⟩)
  have hb_of_mem : ∀ t ∈ K, b t = t := fun t ht => by
    have h := hb_mem t (hK_sub ht)
    have hbdd : BddBelow {s ∈ K | t ≤ s} := ⟨0, fun s hs => (hK_sub hs.1).1⟩
    exact le_antisymm (csInf_le hbdd ⟨ht, le_rfl⟩) h.2.1
  have hab_gap : ∀ t ∈ Icc (0 : ℝ) 1, t ∉ K →
      a t < t ∧ t < b t ∧ ∀ s ∈ Ioo (a t) (b t), s ∉ K ∧ a s = a t ∧ b s = b t := by
    intro t ht hnt
    have ha := ha_mem t ht
    have hb := hb_mem t ht
    have hat_lt : a t < t := lt_of_le_of_ne ha.2.2 (fun h => hnt (h ▸ ha.1))
    have htb_lt : t < b t := lt_of_le_of_ne hb.2.1 (fun h => hnt (h.symm ▸ hb.1))
    refine ⟨hat_lt, htb_lt, fun s hs => ?_⟩
    have hbdda : BddAbove {u ∈ K | u ≤ t} := ⟨1, fun u hu => (hK_sub hu.1).2⟩
    have hbddb : BddBelow {u ∈ K | t ≤ u} := ⟨0, fun u hu => (hK_sub hu.1).1⟩
    have hs_not : s ∉ K := by
      intro hsK
      rcases le_or_gt s t with hst | hts
      · have hle : s ≤ a t := le_csSup hbdda ⟨hsK, hst⟩
        linarith [hs.1]
      · have hge : b t ≤ s := csInf_le hbddb ⟨hsK, hts.le⟩
        linarith [hs.2]
    have hset_a : {u ∈ K | u ≤ s} = {u ∈ K | u ≤ t} := by
      ext u
      refine ⟨fun ⟨huK, hus⟩ => ⟨huK, ?_⟩, fun ⟨huK, hut⟩ => ⟨huK, ?_⟩⟩
      · by_contra htu
        have hts' : t ≤ u := le_of_not_ge htu
        have hbu : b t ≤ u := csInf_le hbddb ⟨huK, hts'⟩
        linarith [hs.2]
      · have hua : u ≤ a t := le_csSup hbdda ⟨huK, hut⟩
        linarith [hs.1]
    have hset_b : {u ∈ K | s ≤ u} = {u ∈ K | t ≤ u} := by
      ext u
      refine ⟨fun ⟨huK, hsu⟩ => ⟨huK, ?_⟩, fun ⟨huK, htu⟩ => ⟨huK, ?_⟩⟩
      · by_contra hut
        have hut' : u ≤ t := le_of_not_ge hut
        have hua : u ≤ a t := le_csSup hbdda ⟨huK, hut'⟩
        linarith [hs.1]
      · have hbu : b t ≤ u := csInf_le hbddb ⟨huK, htu⟩
        linarith [hs.2]
    exact ⟨hs_not, congrArg sSup hset_a, congrArg sInf hset_b⟩
  let ratio : unitInterval → unitInterval := fun t =>
    ⟨if a t.1 = b t.1 then 0 else (t.1 - a t.1) / (b t.1 - a t.1), by
      split_ifs with hab
      · exact ⟨le_rfl, zero_le_one⟩
      · have ha := ha_mem t.1 t.2
        have hb := hb_mem t.1 t.2
        have hpos : 0 < b t.1 - a t.1 := lt_of_le_of_ne (by linarith) (fun h => hab (by linarith))
        refine ⟨div_nonneg (by linarith) hpos.le, ?_⟩
        rw [div_le_one hpos]
        linarith⟩
  let γ : unitInterval → X := fun t =>
    geod hgeod (hKR (a t.1)) (hKR (b t.1)) (ratio t)
  have hγ_K : ∀ t : unitInterval, t.1 ∈ K → γ t = hKR t.1 := fun t ht => by
    have hr : ratio t = 0 := Subtype.ext (by
      dsimp only [ratio]
      rw [ha_of_mem t.1 ht, hb_of_mem t.1 ht, if_pos rfl]
      rfl)
    dsimp only [γ]
    rw [hr, ha_of_mem t.1 ht, geod_zero]
  refine ⟨γ, ?_, fun x => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro t₀
    by_cases ht₀K : t₀.1 ∈ K
    · rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      rw [hγ_K t₀ ht₀K]
      have hcont_at := (Metric.continuousOn_iff.mp hKR_cont) t₀.1 ht₀K (ε / 4) (by linarith)
      rcases hcont_at with ⟨δ, hδ_pos, hδ⟩
      have hexL : ∃ δL > 0, ∀ t : unitInterval, t₀.1 - δL < t.1 → t.1 ≤ t₀.1 →
          dist (γ t) (hKR t₀.1) < ε := by
        by_cases ht0 : t₀.1 = 0
        · refine ⟨1, one_pos, fun t ht1 ht2 => ?_⟩
          have hteq : t = t₀ := Subtype.ext (le_antisymm ht2 (ht0 ▸ t.2.1))
          rw [hteq, hγ_K t₀ ht₀K, dist_self]
          exact hε
        · have ht0_pos : 0 < t₀.1 := lt_of_le_of_ne t₀.2.1 (Ne.symm ht0)
          by_cases hneL : (K ∩ Ioo (t₀.1 - δ) t₀.1).Nonempty
          · rcases hneL with ⟨s₀, hs₀K, hs₀1, hs₀2⟩
            refine ⟨t₀.1 - s₀, sub_pos.mpr hs₀2, fun t ht1 ht2 => ?_⟩
            have ha := ha_mem t.1 t.2
            have hb := hb_mem t.1 t.2
            have hbdda : BddAbove {u ∈ K | u ≤ t.1} := ⟨1, fun u hu => (hK_sub hu.1).2⟩
            have hbddb : BddBelow {u ∈ K | t.1 ≤ u} := ⟨0, fun u hu => (hK_sub hu.1).1⟩
            have hs₀_le_a : s₀ ≤ a t.1 := le_csSup hbdda ⟨hs₀K, by linarith⟩
            have hb_le_t₀ : b t.1 ≤ t₀.1 := csInf_le hbddb ⟨ht₀K, ht2⟩
            have ha_dist : dist (a t.1) t₀.1 < δ := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith)]
              linarith
            have hb_dist : dist (b t.1) t₀.1 < δ := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith)]
              linarith
            have hfa := hδ (a t.1) ha.1 ha_dist
            have hfb := hδ (b t.1) hb.1 hb_dist
            have htri1 := dist_triangle (γ t) (hKR (a t.1)) (hKR t₀.1)
            have hgeod_le : dist (γ t) (hKR (a t.1)) ≤ dist (hKR (a t.1)) (hKR (b t.1)) :=
              geod_dist_zero_le hgeod (hKR (a t.1)) (hKR (b t.1)) (ratio t)
            have htri2 := dist_triangle (hKR (a t.1)) (hKR t₀.1) (hKR (b t.1))
            rw [dist_comm (hKR t₀.1) (hKR (b t.1))] at htri2
            linarith
          · have h0_le : 0 ≤ t₀.1 - δ := by
              by_contra hlt
              exact hneL ⟨0, h0K, by linarith, ht0_pos⟩
            have hset_eq : {s ∈ K | s < t₀.1} = {s ∈ K | s ≤ t₀.1 - δ} := by
              ext s
              refine ⟨fun ⟨hsK, hst⟩ => ⟨hsK, ?_⟩, fun ⟨hsK, hsd⟩ => ⟨hsK, by linarith⟩⟩
              by_contra hgt
              exact hneL ⟨s, hsK, lt_of_not_ge hgt, hst⟩
            let s₀ := sSup {s ∈ K | s < t₀.1}
            have hne_s : {s ∈ K | s ≤ t₀.1 - δ}.Nonempty := ⟨0, h0K, h0_le⟩
            have hbdd_s : BddAbove {s ∈ K | s ≤ t₀.1 - δ} := ⟨1, fun u hu => (hK_sub hu.1).2⟩
            have hcl_s : IsClosed {s ∈ K | s ≤ t₀.1 - δ} := hK_closed.inter isClosed_Iic
            have hs₀_mem : s₀ ∈ {s ∈ K | s ≤ t₀.1 - δ} := by
              change sSup {s ∈ K | s < t₀.1} ∈ {s ∈ K | s ≤ t₀.1 - δ}
              rw [hset_eq]
              exact hcl_s.csSup_mem hne_s hbdd_s
            have hs₀K : s₀ ∈ K := hs₀_mem.1
            have hs₀_lt : s₀ < t₀.1 := by linarith [hs₀_mem.2]
            let D := dist (hKR s₀) (hKR t₀.1)
            refine ⟨min (t₀.1 - s₀) (ε * (t₀.1 - s₀) / (D + 1)),
              lt_min (sub_pos.mpr hs₀_lt) (div_pos (mul_pos hε (sub_pos.mpr hs₀_lt)) (by positivity)),
              fun t ht1 ht2 => ?_⟩
            rcases eq_or_lt_of_le ht2 with hteq | hlt
            · have hteq' : t = t₀ := Subtype.ext hteq
              rw [hteq', hγ_K t₀ ht₀K, dist_self]
              exact hε
            · have hts₀ : s₀ < t.1 := by linarith [min_le_left (t₀.1 - s₀) (ε * (t₀.1 - s₀) / (D + 1))]
              have hbdda : BddAbove {u ∈ K | u ≤ t.1} := ⟨1, fun u hu => (hK_sub hu.1).2⟩
              have hbddb : BddBelow {u ∈ K | t.1 ≤ u} := ⟨0, fun u hu => (hK_sub hu.1).1⟩
              have ha_eq : a t.1 = s₀ := by
                refine le_antisymm ?_ (le_csSup hbdda ⟨hs₀K, hts₀.le⟩)
                have ha1 := ha_mem t.1 t.2
                have ha_lt : a t.1 < t₀.1 := lt_of_le_of_lt ha1.2.2 hlt
                have hbdd_s' : BddAbove {s ∈ K | s < t₀.1} := by rw [hset_eq]; exact hbdd_s
                exact le_csSup hbdd_s' ⟨ha1.1, ha_lt⟩
              have hb_eq : b t.1 = t₀.1 := by
                refine le_antisymm (csInf_le hbddb ⟨ht₀K, hlt.le⟩) ?_
                have hb1 := hb_mem t.1 t.2
                by_contra hlt_b
                have hlt_b' : b t.1 < t₀.1 := lt_of_not_ge hlt_b
                have hbdd_s' : BddAbove {s ∈ K | s < t₀.1} := by rw [hset_eq]; exact hbdd_s
                have hb_le_s₀ : b t.1 ≤ s₀ := le_csSup hbdd_s' ⟨hb1.1, hlt_b'⟩
                linarith [hb1.2.1]
              have hne_ab : a t.1 ≠ b t.1 := by rw [ha_eq, hb_eq]; exact hs₀_lt.ne
              have hratio : ratio t = ⟨(t.1 - s₀) / (t₀.1 - s₀), by
                  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
                  rw [div_le_one (by linarith)]
                  linarith⟩ := by
                ext
                simp only [ratio, ha_eq, hb_eq]
                rw [if_neg hs₀_lt.ne]
              have hγ_eq : γ t = geod hgeod (hKR s₀) (hKR t₀.1) (ratio t) := by
                simp only [γ, ha_eq, hb_eq]
              rw [hγ_eq]
              nth_rw 2 [← geod_one hgeod (hKR s₀) (hKR t₀.1)]
              rw [geod_dist hgeod (hKR s₀) (hKR t₀.1) (ratio t) 1]
              have hdist_r : dist (ratio t) 1 = (t₀.1 - t.1) / (t₀.1 - s₀) := by
                change |(ratio t : ℝ) - 1| = (t₀.1 - t.1) / (t₀.1 - s₀)
                rw [hratio]
                have hsub : (t.1 - s₀) / (t₀.1 - s₀) - 1 = -((t₀.1 - t.1) / (t₀.1 - s₀)) := by
                  have hne0 : t₀.1 - s₀ ≠ 0 := sub_ne_zero.mpr hs₀_lt.ne'
                  field_simp [hne0]
                  ring
                rw [hsub, abs_neg, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
              rw [hdist_r]
              have hlt_eps : t₀.1 - t.1 < ε * (t₀.1 - s₀) / (D + 1) := by
                linarith [min_le_right (t₀.1 - s₀) (ε * (t₀.1 - s₀) / (D + 1))]
              have hbound : ((t₀.1 - t.1) / (t₀.1 - s₀)) * D < ε := by
                by_cases hD0 : D = 0
                · simp [hD0, hε]
                · have hDpos : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hD0)
                  have hdiv1 : (t₀.1 - t.1) / (t₀.1 - s₀) < ε / (D + 1) := by
                    rw [div_lt_div_iff₀ (sub_pos.mpr hs₀_lt) (by positivity)]
                    have h1 : (t₀.1 - t.1) * (D + 1) < (ε * (t₀.1 - s₀) / (D + 1)) * (D + 1) :=
                      mul_lt_mul_of_pos_right hlt_eps (by positivity)
                    rw [div_mul_cancel₀ _ (by positivity)] at h1
                    linarith
                  calc
                    ((t₀.1 - t.1) / (t₀.1 - s₀)) * D < (ε / (D + 1)) * D :=
                      mul_lt_mul_of_pos_right hdiv1 hDpos
                    _ ≤ ε := by
                      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                      nlinarith
              exact hbound
      have hexR : ∃ δR > 0, ∀ t : unitInterval, t₀.1 ≤ t.1 → t.1 < t₀.1 + δR →
          dist (γ t) (hKR t₀.1) < ε := by
        by_cases ht1 : t₀.1 = 1
        · refine ⟨1, one_pos, fun t ht1' _ => ?_⟩
          have hteq : t = t₀ := Subtype.ext (le_antisymm (ht1 ▸ t.2.2) ht1')
          rw [hteq, hγ_K t₀ ht₀K, dist_self]
          exact hε
        · have ht1_lt : t₀.1 < 1 := lt_of_le_of_ne t₀.2.2 ht1
          by_cases hneR : (K ∩ Ioo t₀.1 (t₀.1 + δ)).Nonempty
          · rcases hneR with ⟨s₀, hs₀K, hs₀1, hs₀2⟩
            refine ⟨s₀ - t₀.1, sub_pos.mpr hs₀1, fun t ht1' ht2 => ?_⟩
            have ha := ha_mem t.1 t.2
            have hb := hb_mem t.1 t.2
            have hbdda : BddAbove {u ∈ K | u ≤ t.1} := ⟨1, fun u hu => (hK_sub hu.1).2⟩
            have hbddb : BddBelow {u ∈ K | t.1 ≤ u} := ⟨0, fun u hu => (hK_sub hu.1).1⟩
            have ht₀_le_a : t₀.1 ≤ a t.1 := le_csSup hbdda ⟨ht₀K, ht1'⟩
            have hb_le_s₀ : b t.1 ≤ s₀ := csInf_le hbddb ⟨hs₀K, by linarith⟩
            have ha_dist : dist (a t.1) t₀.1 < δ := by
              rw [Real.dist_eq, abs_of_nonneg (by linarith)]
              linarith [ha.2.2]
            have hb_dist : dist (b t.1) t₀.1 < δ := by
              rw [Real.dist_eq, abs_of_nonneg (by linarith)]
              linarith
            have hfa := hδ (a t.1) ha.1 ha_dist
            have hfb := hδ (b t.1) hb.1 hb_dist
            have htri1 := dist_triangle (γ t) (hKR (a t.1)) (hKR t₀.1)
            have hgeod_le : dist (γ t) (hKR (a t.1)) ≤ dist (hKR (a t.1)) (hKR (b t.1)) :=
              geod_dist_zero_le hgeod (hKR (a t.1)) (hKR (b t.1)) (ratio t)
            have htri2 := dist_triangle (hKR (a t.1)) (hKR t₀.1) (hKR (b t.1))
            rw [dist_comm (hKR t₀.1) (hKR (b t.1))] at htri2
            linarith
          · have h_le1 : t₀.1 + δ ≤ 1 := by
              by_contra hgt
              exact hneR ⟨1, h1K, ht1_lt, by linarith⟩
            have hset_eq : {s ∈ K | t₀.1 < s} = {s ∈ K | t₀.1 + δ ≤ s} := by
              ext s
              refine ⟨fun ⟨hsK, hts⟩ => ⟨hsK, ?_⟩, fun ⟨hsK, hsd⟩ => ⟨hsK, by linarith⟩⟩
              by_contra hlt
              exact hneR ⟨s, hsK, hts, lt_of_not_ge hlt⟩
            let s₀ := sInf {s ∈ K | t₀.1 < s}
            have hne_s : {s ∈ K | t₀.1 + δ ≤ s}.Nonempty := ⟨1, h1K, h_le1⟩
            have hbdd_s : BddBelow {s ∈ K | t₀.1 + δ ≤ s} := ⟨0, fun u hu => (hK_sub hu.1).1⟩
            have hcl_s : IsClosed {s ∈ K | t₀.1 + δ ≤ s} := hK_closed.inter isClosed_Ici
            have hs₀_mem : s₀ ∈ {s ∈ K | t₀.1 + δ ≤ s} := by
              change sInf {s ∈ K | t₀.1 < s} ∈ {s ∈ K | t₀.1 + δ ≤ s}
              rw [hset_eq]
              exact hcl_s.csInf_mem hne_s hbdd_s
            have hs₀K : s₀ ∈ K := hs₀_mem.1
            have ht₀_lt : t₀.1 < s₀ := by linarith [hs₀_mem.2]
            let D := dist (hKR t₀.1) (hKR s₀)
            refine ⟨min (s₀ - t₀.1) (ε * (s₀ - t₀.1) / (D + 1)),
              lt_min (sub_pos.mpr ht₀_lt) (div_pos (mul_pos hε (sub_pos.mpr ht₀_lt)) (by positivity)),
              fun t ht1' ht2 => ?_⟩
            rcases eq_or_lt_of_le ht1' with hteq | hlt
            · have hteq' : t = t₀ := Subtype.ext hteq.symm
              rw [hteq', hγ_K t₀ ht₀K, dist_self]
              exact hε
            · have hts₀ : t.1 < s₀ := by linarith [min_le_left (s₀ - t₀.1) (ε * (s₀ - t₀.1) / (D + 1))]
              have hbdda : BddAbove {u ∈ K | u ≤ t.1} := ⟨1, fun u hu => (hK_sub hu.1).2⟩
              have hbddb : BddBelow {u ∈ K | t.1 ≤ u} := ⟨0, fun u hu => (hK_sub hu.1).1⟩
              have ha_eq : a t.1 = t₀.1 := by
                refine le_antisymm ?_ (le_csSup hbdda ⟨ht₀K, hlt.le⟩)
                have ha1 := ha_mem t.1 t.2
                by_contra hgt_a
                have hgt_a' : t₀.1 < a t.1 := lt_of_not_ge hgt_a
                have hbdd_s' : BddBelow {s ∈ K | t₀.1 < s} := by rw [hset_eq]; exact hbdd_s
                have hs₀_le_a : s₀ ≤ a t.1 := csInf_le hbdd_s' ⟨ha1.1, hgt_a'⟩
                linarith [ha1.2.2]
              have hb_eq : b t.1 = s₀ := by
                refine le_antisymm (csInf_le hbddb ⟨hs₀K, hts₀.le⟩) ?_
                have hb1 := hb_mem t.1 t.2
                have hb_gt : t₀.1 < b t.1 := lt_of_lt_of_le hlt hb1.2.1
                have hbdd_s' : BddBelow {s ∈ K | t₀.1 < s} := by rw [hset_eq]; exact hbdd_s
                exact csInf_le hbdd_s' ⟨hb1.1, hb_gt⟩
              have hne_ab : a t.1 ≠ b t.1 := by rw [ha_eq, hb_eq]; exact ht₀_lt.ne
              have hratio : ratio t = ⟨(t.1 - t₀.1) / (s₀ - t₀.1), by
                  refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
                  rw [div_le_one (by linarith)]
                  linarith⟩ := by
                ext
                simp only [ratio, ha_eq, hb_eq]
                rw [if_neg ht₀_lt.ne]
              have hγ_eq : γ t = geod hgeod (hKR t₀.1) (hKR s₀) (ratio t) := by
                simp only [γ, ha_eq, hb_eq]
              rw [hγ_eq]
              nth_rw 2 [← geod_zero hgeod (hKR t₀.1) (hKR s₀)]
              rw [geod_dist hgeod (hKR t₀.1) (hKR s₀) (ratio t) 0]
              have hdist_r : dist (ratio t) 0 = (t.1 - t₀.1) / (s₀ - t₀.1) := by
                change |(ratio t : ℝ) - 0| = (t.1 - t₀.1) / (s₀ - t₀.1)
                rw [hratio]
                rw [sub_zero, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
              rw [hdist_r]
              have hlt_eps : t.1 - t₀.1 < ε * (s₀ - t₀.1) / (D + 1) := by
                linarith [min_le_right (s₀ - t₀.1) (ε * (s₀ - t₀.1) / (D + 1))]
              by_cases hD0 : D = 0
              · rw [show dist (hKR t₀.1) (hKR s₀) = 0 from hD0, mul_zero]
                exact hε
              · have hDpos : 0 < D := lt_of_le_of_ne dist_nonneg (Ne.symm hD0)
                have hdiv1 : (t.1 - t₀.1) / (s₀ - t₀.1) < ε / (D + 1) := by
                  rw [div_lt_div_iff₀ (sub_pos.mpr ht₀_lt) (by positivity)]
                  have h1 : (t.1 - t₀.1) * (D + 1) < (ε * (s₀ - t₀.1) / (D + 1)) * (D + 1) :=
                    mul_lt_mul_of_pos_right hlt_eps (by positivity)
                  rw [div_mul_cancel₀ _ (by positivity)] at h1
                  linarith
                calc
                  ((t.1 - t₀.1) / (s₀ - t₀.1)) * D < (ε / (D + 1)) * D :=
                    mul_lt_mul_of_pos_right hdiv1 hDpos
                  _ ≤ ε := by
                    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                    nlinarith
      rcases hexL with ⟨δL, hδL_pos, hL⟩
      rcases hexR with ⟨δR, hδR_pos, hR⟩
      rw [Metric.eventually_nhds_iff]
      refine ⟨min δL δR, lt_min hδL_pos hδR_pos, fun t ht => ?_⟩
      have hlt_L : t₀.1 - δL < t.1 := by
        have h1 : |t.1 - t₀.1| < δL := lt_of_lt_of_le ht (min_le_left _ _)
        linarith [(abs_lt.mp h1).1]
      have hlt_R : t.1 < t₀.1 + δR := by
        have h1 : |t.1 - t₀.1| < δR := lt_of_lt_of_le ht (min_le_right _ _)
        linarith [(abs_lt.mp h1).2]
      rcases le_or_gt t.1 t₀.1 with hle | hgt
      · exact hL t hlt_L hle
      · exact hR t hgt.le hlt_R
    · have hgap := hab_gap t₀.1 t₀.2 ht₀K
      let a₀ := a t₀.1
      let b₀ := b t₀.1
      have ha₀_lt_b₀ : a₀ < b₀ := hgap.1.trans hgap.2.1
      let U : Set unitInterval := {t : unitInterval | t.1 ∈ Ioo a₀ b₀}
      have hU_open : IsOpen U := isOpen_Ioo.preimage continuous_subtype_val
      have ht₀_U : t₀ ∈ U := ⟨hgap.1, hgap.2.1⟩
      let rfn : unitInterval → unitInterval := fun t =>
        ⟨max 0 (min 1 ((t.1 - a₀) / (b₀ - a₀))), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
      have hrfn_cont : Continuous rfn := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.max continuous_const (Continuous.min continuous_const ?_)
        exact (continuous_subtype_val.sub continuous_const).div_const _
      have hψ_cont : Continuous (fun t => geod hgeod (hKR a₀) (hKR b₀) (rfn t)) :=
        (geod_continuous hgeod (hKR a₀) (hKR b₀)).comp hrfn_cont
      have hEqOn : EqOn γ (fun t => geod hgeod (hKR a₀) (hKR b₀) (rfn t)) U := by
        intro t htU
        have hs := hgap.2.2 t.1 htU
        have hr_eq : ratio t = rfn t := by
          ext
          simp only [ratio, hs.2.1, hs.2.2, rfn]
          rw [if_neg ha₀_lt_b₀.ne]
          have h0 : 0 ≤ (t.1 - a₀) / (b₀ - a₀) :=
            div_nonneg (sub_nonneg.mpr htU.1.le) (sub_pos.mpr ha₀_lt_b₀).le
          have h1 : (t.1 - a₀) / (b₀ - a₀) ≤ 1 := by
            rw [div_le_one (sub_pos.mpr ha₀_lt_b₀)]
            linarith [htU.2]
          rw [min_eq_right h1, max_eq_right h0]
        simp only [γ, hs.2.1, hs.2.2]
        rw [hr_eq]
      exact hψ_cont.continuousAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (hU_open.mem_nhds ht₀_U) hEqOn)
  · rcases hKR_surj x with ⟨t, htK, htx⟩
    refine ⟨⟨t, hK_sub htK⟩, ?_⟩
    rw [hγ_K ⟨t, hK_sub htK⟩ htK, htx]

end GapExtension

section MainTheorem

lemma main_n_one {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] :
    AdmitsTiling X 1 ↔ Finite X := by
  constructor
  · rintro ⟨η, _, hvert, m, tiles, _, hcov, _⟩
    have hsurj : Function.Surjective (fun j : Fin m => tiles j 0) := by
      intro a
      rcases hcov a with ⟨j, w, hjw⟩
      have hw : w = vertex (0 : Fin 1) := by
        ext i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hsum := w.2.2
        have hsumv := (vertex (0 : Fin 1)).2.2
        rw [Fin.sum_univ_one] at hsum hsumv
        exact hsum.trans hsumv.symm
      rw [hw, hvert] at hjw
      exact ⟨j, hjw⟩
    exact Finite.of_surjective _ hsurj
  · intro hfin
    let e := Finite.equivFin X
    let m := Nat.card X
    refine ⟨fun _ x => x 0, fun _ => uniformContinuous_const, fun x i => ?_,
      m, fun j _ => e.symm j, fun j a b _ => Subsingleton.elim a b, fun a => ?_, fun j k hjk => ?_⟩
    · simp [Subsingleton.elim i 0]
    · refine ⟨e a, vertex 0, ?_⟩
      simp
    · rw [Set.disjoint_left]
      rintro y ⟨w, hw, _⟩
      have hw0 := w.2.2
      rw [Fin.sum_univ_one] at hw0
      linarith [(hw 0).2]

noncomputable def clamp01 (u : ℝ) : unitInterval :=
  ⟨max 0 (min 1 u), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

lemma continuous_clamp01 : Continuous clamp01 := by
  refine Continuous.subtype_mk ?_ _
  exact Continuous.max continuous_const (Continuous.min continuous_const continuous_id)

lemma clamp01_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : (clamp01 u : ℝ) = u := by
  simp only [clamp01, min_eq_right h1, max_eq_right h0]

lemma main_n_ge_two {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] (n : ℕ)
    (hn : 2 ≤ n)
    (hgeod : ∀ x y : X, ∃! c : unitInterval → X, IsConstantSpeedGeodesic x y c) :
    AdmitsTiling X n ↔ Nonempty (Fin n ↪ X) := by
  classical
  constructor
  · rintro ⟨η, _, _, m, tiles, hinj, hcov, _⟩
    obtain ⟨a⟩ := ‹Nonempty X›
    rcases hcov a with ⟨j, _, _⟩
    exact ⟨⟨tiles j, hinj j⟩⟩
  · rintro ⟨f⟩
    obtain ⟨γ, hγ_cont, hγ_surj⟩ := exists_continuous_surjective_unitInterval hgeod
    let mR : ℝ := (n : ℝ) - 1
    have hmR_pos : 0 < mR := by
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    let segMap : (Fin n → X) → ℕ → ℝ → X := fun x j t =>
      if h : j < n - 1 then
        if x = f ∧ j = 0 then
          let u := mR * t
          if u ≤ 1 / 3 then geod hgeod (x ⟨0, by omega⟩) (γ 0) (clamp01 (3 * u))
          else if u ≤ 2 / 3 then γ (clamp01 (3 * u - 1))
          else geod hgeod (γ 1) (x ⟨1, by omega⟩) (clamp01 (3 * u - 2))
        else
          geod hgeod (x ⟨j, by omega⟩) (x ⟨j + 1, by omega⟩) (clamp01 (mR * t - j))
      else x ⟨0, by omega⟩
    have hseg_cont : ∀ x j, Continuous (segMap x j) := fun x j => by
      by_cases hj : j < n - 1
      · simp only [segMap, dif_pos hj]
        split_ifs with hxf
        · refine Continuous.if_le ?_ ?_ (continuous_const.mul continuous_id) continuous_const ?_
          · exact (geod_continuous hgeod _ _).comp (continuous_clamp01.comp (by fun_prop))
          · refine Continuous.if_le (hγ_cont.comp (continuous_clamp01.comp (by fun_prop)))
              ((geod_continuous hgeod _ _).comp (continuous_clamp01.comp (by fun_prop)))
              (continuous_const.mul continuous_id) continuous_const ?_
            intro t ht
            have h23 : mR * t = 2 / 3 := ht
            have hc1 : clamp01 (3 * (mR * t) - 1) = 1 :=
              Subtype.ext (by simp only [clamp01, h23]; norm_num)
            have hc0 : clamp01 (3 * (mR * t) - 2) = 0 :=
              Subtype.ext (by simp only [clamp01, h23]; norm_num)
            rw [hc1, hc0, geod_zero]
          · intro t ht
            have h13 : mR * t = 1 / 3 := ht
            have hc1 : clamp01 (3 * (mR * t)) = 1 :=
              Subtype.ext (by simp only [clamp01, h13]; norm_num)
            have hc0 : clamp01 (3 * (mR * t) - 1) = 0 :=
              Subtype.ext (by simp only [clamp01, h13]; norm_num)
            rw [hc1, geod_one, if_pos (by linarith), hc0]
        · exact (geod_continuous hgeod _ _).comp
            (continuous_clamp01.comp ((continuous_const.mul continuous_id).sub continuous_const))
      · simp only [segMap, dif_neg hj]
        exact continuous_const
    let chain : (Fin n → X) → unitInterval → X := fun x t =>
      segMap x (min (Nat.floor (mR * t.1)) (n - 2)) t.1
    have hseg_left : ∀ (x : Fin n → X) (j : ℕ) (hj : j < n - 1),
        segMap x j ((j : ℝ) / mR) = x ⟨j, by omega⟩ := fun x j hj => by
      dsimp only [segMap]
      rw [dif_pos hj]
      by_cases hxf : x = f ∧ j = 0
      · rw [if_pos hxf]
        rcases hxf with ⟨_, rfl⟩
        have hu : mR * ((0 : ℕ) / mR) = 0 := by simp
        rw [if_pos (by rw [hu]; norm_num)]
        have hc0 : clamp01 (3 * (mR * (((0 : ℕ) : ℝ) / mR))) = 0 :=
          Subtype.ext (by simp [clamp01])
        rw [hc0, geod_zero]
      · rw [if_neg hxf]
        have hmul : mR * ((j : ℝ) / mR) - j = 0 := by
          rw [mul_div_cancel₀ _ hmR_pos.ne', sub_self]
        have hc0 : clamp01 (mR * ((j : ℝ) / mR) - j) = 0 :=
          Subtype.ext (by simp only [clamp01, hmul]; norm_num)
        rw [hc0, geod_zero]
    have hseg_right : ∀ (x : Fin n → X) (j : ℕ) (hj : j < n - 1),
        segMap x j (((j + 1 : ℕ) : ℝ) / mR) = x ⟨j + 1, by omega⟩ := fun x j hj => by
      dsimp only [segMap]
      rw [dif_pos hj]
      by_cases hxf : x = f ∧ j = 0
      · rw [if_pos hxf]
        rcases hxf with ⟨_, rfl⟩
        have hu : mR * (((0 + 1 : ℕ) : ℝ) / mR) = 1 := by
          push_cast
          exact mul_one_div_cancel hmR_pos.ne'
        rw [if_neg (by rw [hu]; norm_num), if_neg (by rw [hu]; norm_num)]
        have hc1 : clamp01 (3 * (mR * (((0 + 1 : ℕ) : ℝ) / mR)) - 2) = 1 :=
          Subtype.ext (by simp only [clamp01, hu]; norm_num)
        rw [hc1, geod_one]
      · rw [if_neg hxf]
        have hmul : mR * (((j + 1 : ℕ) : ℝ) / mR) - j = 1 := by
          rw [mul_div_cancel₀ _ hmR_pos.ne']
          push_cast
          ring
        have hc1 : clamp01 (mR * (((j + 1 : ℕ) : ℝ) / mR) - j) = 1 :=
          Subtype.ext (by simp only [clamp01, hmul]; norm_num)
        rw [hc1, geod_one]
    have hchain_eq : ∀ (x : Fin n → X) (j : Fin (n - 1)) (t : unitInterval),
        (j.1 : ℝ) / mR ≤ t.1 → t.1 ≤ ((j.1 + 1 : ℕ) : ℝ) / mR →
        chain x t = segMap x j.1 t.1 := fun x j t hlo hhi => by
      dsimp only [chain]
      have hmt_lo : (j.1 : ℝ) ≤ mR * t.1 := by
        have h := mul_le_mul_of_nonneg_left hlo hmR_pos.le
        rwa [mul_div_cancel₀ _ hmR_pos.ne'] at h
      have hmt_hi : mR * t.1 ≤ (j.1 + 1 : ℕ) := by
        have h := mul_le_mul_of_nonneg_left hhi hmR_pos.le
        rwa [mul_div_cancel₀ _ hmR_pos.ne'] at h
      rcases lt_or_eq_of_le hhi with hlt | heq
      · have hmt_lt : mR * t.1 < (j.1 + 1 : ℕ) := by
          have h := mul_lt_mul_of_pos_left hlt hmR_pos
          rwa [mul_div_cancel₀ _ hmR_pos.ne'] at h
        have hfl : Nat.floor (mR * t.1) = j.1 := by
          rw [Nat.floor_eq_iff (mul_nonneg hmR_pos.le t.2.1)]
          exact ⟨hmt_lo, by exact_mod_cast hmt_lt⟩
        rw [hfl, min_eq_left (by omega : j.1 ≤ n - 2)]
      · have hfl : Nat.floor (mR * t.1) = j.1 + 1 := by
          rw [heq, mul_div_cancel₀ _ hmR_pos.ne']
          exact Nat.floor_natCast (j.1 + 1)
        rw [hfl]
        by_cases hjmax : j.1 = n - 2
        · rw [hjmax, min_eq_right (by omega : n - 2 ≤ n - 2 + 1)]
        · have hle : j.1 + 1 ≤ n - 2 := by omega
          rw [min_eq_left hle, heq, hseg_left x (j.1 + 1) (by omega), hseg_right x j.1 j.2]
    have hchain_cont : ∀ x : Fin n → X, Continuous (chain x) := fun x => by
      rw [continuous_iff_isClosed]
      intro F hF
      let Ij : Fin (n - 1) → Set unitInterval := fun j =>
        {t : unitInterval | (j.1 : ℝ) / mR ≤ t.1 ∧ t.1 ≤ ((j.1 + 1 : ℕ) : ℝ) / mR}
      have hIj_closed : ∀ j : Fin (n - 1), IsClosed (Ij j) := fun j =>
        (isClosed_le continuous_const continuous_subtype_val).inter
          (isClosed_le continuous_subtype_val continuous_const)
      have heq : chain x ⁻¹' F = ⋃ j : Fin (n - 1),
          Ij j ∩ ((fun t : unitInterval => segMap x j.1 t.1) ⁻¹' F) := by
        ext t
        simp only [mem_preimage, mem_iUnion, mem_inter_iff]
        constructor
        · intro htF
          have ht_le : mR * t.1 ≤ (n - 1 : ℕ) := by
            have h1 : mR * t.1 ≤ mR * 1 := mul_le_mul_of_nonneg_left t.2.2 hmR_pos.le
            have hm_eq : mR = ((n - 1 : ℕ) : ℝ) := by
              have : 1 ≤ n := by omega
              rw [Nat.cast_sub this, Nat.cast_one]
            linarith
          let k := min (Nat.floor (mR * t.1)) (n - 2)
          have hk_lt : k < n - 1 := by omega
          refine ⟨⟨k, hk_lt⟩, ⟨?_, ?_⟩, ?_⟩
          · have hfl : (k : ℝ) ≤ mR * t.1 := by
              have h1 : (k : ℝ) ≤ Nat.floor (mR * t.1) := by exact_mod_cast min_le_left _ _
              exact le_trans h1 (Nat.floor_le (mul_nonneg hmR_pos.le t.2.1))
            rw [div_le_iff₀ hmR_pos]
            linarith
          · rw [le_div_iff₀ hmR_pos]
            dsimp only
            by_cases hmax : Nat.floor (mR * t.1) ≤ n - 2
            · have hk_eq : k = Nat.floor (mR * t.1) := min_eq_left hmax
              rw [hk_eq]
              have hlt := Nat.lt_floor_add_one (mR * t.1)
              push_cast
              linarith
            · have hk_eq : k = n - 2 := min_eq_right (le_of_not_ge hmax)
              rw [hk_eq]
              have hk1 : (n - 2 : ℕ) + 1 = n - 1 := by omega
              rw [hk1]
              linarith
          · rwa [← hchain_eq x ⟨k, hk_lt⟩ t (by
              have h1 : (k : ℝ) ≤ Nat.floor (mR * t.1) := by exact_mod_cast min_le_left _ _
              have h2 := le_trans h1 (Nat.floor_le (mul_nonneg hmR_pos.le t.2.1))
              rw [div_le_iff₀ hmR_pos]; linarith) (by
              rw [le_div_iff₀ hmR_pos]
              dsimp only
              by_cases hmax : Nat.floor (mR * t.1) ≤ n - 2
              · have hk_eq : k = Nat.floor (mR * t.1) := min_eq_left hmax
                rw [hk_eq]; push_cast; linarith [Nat.lt_floor_add_one (mR * t.1)]
              · have hk_eq : k = n - 2 := min_eq_right (le_of_not_ge hmax)
                rw [hk_eq, show (n - 2 : ℕ) + 1 = n - 1 by omega]; linarith)]
        · rintro ⟨j, ⟨hlo, hhi⟩, hseg⟩
          rwa [hchain_eq x j t hlo hhi]
      rw [heq]
      refine isClosed_iUnion_of_finite fun j => (hIj_closed j).inter
        (hF.preimage ((hseg_cont x j.1).comp continuous_subtype_val))
    let φ : stdSimplex ℝ (Fin n) → unitInterval := fun w =>
      ⟨∑ i : Fin n, w.1 i * ((i.1 : ℝ) / mR), by
        refine ⟨Finset.sum_nonneg fun i _ =>
          mul_nonneg (w.2.1 i) (div_nonneg (Nat.cast_nonneg _) hmR_pos.le), ?_⟩
        calc
          ∑ i : Fin n, w.1 i * ((i.1 : ℝ) / mR)
              ≤ ∑ i : Fin n, w.1 i * 1 := by
                refine Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_left ?_ (w.2.1 i)
                rw [div_le_one hmR_pos]
                have hi : (i.1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast Nat.le_pred_of_lt i.isLt
                have hm_eq : mR = ((n - 1 : ℕ) : ℝ) := by
                  have : 1 ≤ n := by omega
                  rw [Nat.cast_sub this, Nat.cast_one]
                linarith
          _ = 1 := by simp [w.2.2]⟩
    have hφ_cont : Continuous φ := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_finsetSum _ fun i _ => ?_
      exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const
    have hφ_vert : ∀ i : Fin n, (φ (vertex i) : ℝ) = (i.1 : ℝ) / mR := fun i => by
      simp [φ, vertex, Pi.single_apply]
    have hφ_surj : Function.Surjective φ := fun t => by
      let i₀ : Fin n := ⟨0, by omega⟩
      let i₁ : Fin n := ⟨n - 1, by omega⟩
      have hne01 : i₀ ≠ i₁ := by
        intro h
        have := congrArg Fin.val h
        dsimp [i₀, i₁] at this
        omega
      let w : stdSimplex ℝ (Fin n) :=
        ⟨fun i => if i = i₀ then 1 - t.1 else if i = i₁ then t.1 else 0, by
          refine ⟨fun i => ?_, ?_⟩
          · dsimp only
            split_ifs
            · linarith [t.2.2]
            · exact t.2.1
            · exact le_rfl
          · have hsplit :
                (fun i : Fin n => if i = i₀ then 1 - t.1 else if i = i₁ then t.1 else 0) =
                  fun i => (if i = i₀ then 1 - t.1 else 0) + (if i = i₁ then t.1 else 0) := by
              ext i
              by_cases hi0 : i = i₀ <;> by_cases hi1 : i = i₁ <;> simp_all
            rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
            simp⟩
      refine ⟨w, Subtype.ext ?_⟩
      change (∑ i : Fin n, w.1 i * ((i.1 : ℝ) / mR)) = t.1
      rw [Finset.sum_eq_single i₁]
      · have h1 : (i₁.1 : ℝ) = mR := by
          dsimp [i₁, mR]
          have : 1 ≤ n := by omega
          rw [Nat.cast_sub this, Nat.cast_one]
        dsimp only [w]
        rw [if_neg hne01.symm, if_pos rfl, h1, div_self hmR_pos.ne', mul_one]
      · intro i _ hi
        by_cases h0 : i = i₀ <;> simp [w, h0, hi, i₀]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i₁))
    let η : stdSimplex ℝ (Fin n) → (Fin n → X) → X := fun w x => chain x (φ w)
    let vertTime : Fin n → unitInterval := fun i => ⟨(i.1 : ℝ) / mR, by
      refine ⟨div_nonneg (Nat.cast_nonneg _) hmR_pos.le, ?_⟩
      rw [div_le_one hmR_pos]
      have hi : (i.1 : ℝ) ≤ (n - 1 : ℕ) := by exact_mod_cast Nat.le_pred_of_lt i.isLt
      have : 1 ≤ n := by omega
      have hm_eq : mR = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub this, Nat.cast_one]
      linarith⟩
    have hchain_vert : ∀ (x : Fin n → X) (i : Fin n),
        chain x (vertTime i) = x i := fun x i => by
      by_cases hi : i.1 < n - 1
      · have h1 := hchain_eq x ⟨i.1, hi⟩ (vertTime i) le_rfl
          (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i.1) hmR_pos.le)
        rw [h1, hseg_left x i.1 hi]
      · have hi_lt : i.1 < n := i.isLt
        have hi_eq : i.1 = n - 1 := by omega
        let j : Fin (n - 1) := ⟨n - 2, by omega⟩
        have hj1 : ((j.1 + 1 : ℕ) : ℝ) / mR = (i.1 : ℝ) / mR := by
          congr 1
          exact_mod_cast (show j.1 + 1 = i.1 by dsimp [j]; omega)
        have h1 := hchain_eq x j (vertTime i)
          (div_le_div_of_nonneg_right (by exact_mod_cast (show j.1 ≤ i.1 by dsimp [j]; omega)) hmR_pos.le)
          (le_of_eq hj1.symm)
        rw [h1]
        dsimp only [vertTime]
        rw [← hj1, hseg_right x j.1 j.2]
        congr 1
        ext
        dsimp [j]
        omega
    refine ⟨η, fun x => CompactSpace.uniformContinuous_of_continuous ((hchain_cont x).comp hφ_cont),
      fun x i => ?_, 1, fun _ => f, fun _ => f.injective, fun a => ?_,
      fun j k hjk => False.elim (hjk (Subsingleton.elim j k))⟩
    · have hφ_eq : φ (vertex i) = vertTime i := Subtype.ext (hφ_vert i)
      change chain x (φ (vertex i)) = x i
      rw [hφ_eq]
      exact hchain_vert x i
    · rcases hγ_surj a with ⟨s, hs⟩
      let t : unitInterval := ⟨(1 / 3 + s.1 / 3) / mR, by
        have hs0 := s.2.1
        have hs1 := s.2.2
        have h1m : 1 ≤ mR := by
          have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        refine ⟨div_nonneg (by linarith) hmR_pos.le, ?_⟩
        rw [div_le_one hmR_pos]
        linarith⟩
      rcases hφ_surj t with ⟨w, hw⟩
      refine ⟨0, w, ?_⟩
      change chain f (φ w) = a
      rw [hw]
      have h0_eq : chain f t = segMap f 0 t.1 :=
        hchain_eq f (⟨0, by omega⟩ : Fin (n - 1)) t (by simp [t]; have := s.2.1; positivity) (by
          change (1 / 3 + s.1 / 3) / mR ≤ ((0 + 1 : ℕ) : ℝ) / mR
          refine div_le_div_of_nonneg_right ?_ hmR_pos.le
          linarith [s.2.2])
      rw [h0_eq]
      dsimp only [segMap]
      rw [dif_pos (by omega : 0 < n - 1), if_pos ⟨rfl, rfl⟩]
      have hu : mR * t.1 = 1 / 3 + s.1 / 3 := by
        change mR * ((1 / 3 + s.1 / 3) / mR) = 1 / 3 + s.1 / 3
        exact mul_div_cancel₀ _ hmR_pos.ne'
      rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
      · rw [if_pos (by rw [hu, ← hs0]; norm_num)]
        have hc1 : clamp01 (3 * (mR * t.1)) = 1 :=
          Subtype.ext (by simp only [clamp01, hu, ← hs0]; norm_num)
        have hseq : s = 0 := Subtype.ext hs0.symm
        rw [hc1, geod_one, ← hseq]
        exact hs
      · rw [if_neg (by rw [hu]; linarith), if_pos (by rw [hu]; linarith [s.2.2])]
        have hcs : clamp01 (3 * (mR * t.1) - 1) = s := by
          ext
          rw [hu, clamp01_of_mem (by linarith [s.2.1]) (by linarith [s.2.2])]
          ring
        rw [hcs]
        exact hs

end MainTheorem

theorem main : ∀ (X : Type*) [MetricSpace X] [CompactSpace X] [Nonempty X] (n : ℕ),
    0 < n →
    (∀ x y : X, ∃! c : unitInterval → X, IsConstantSpeedGeodesic x y c) →
    (AdmitsTiling X n ↔ if n = 1 then Finite X else Nonempty (Fin n ↪ X)) := by
  intro X _ _ _ n hn hgeod
  by_cases hn1 : n = 1
  · subst hn1
    simpa using main_n_one (X := X)
  · have hn2 : 2 ≤ n := by omega
    simpa [hn1] using main_n_ge_two (X := X) n hn2 hgeod

end OMA.P_mo_486040

theorem OMA.solution : type_of% @OMA.S_mo_486040.main :=
  OMA.P_mo_486040.main

