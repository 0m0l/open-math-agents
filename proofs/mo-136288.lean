import OMAStatements.S_mo_136288

/-!
# Detecting finite depth by a return probability
Source: https://mathoverflow.net/questions/136288/can-you-tell-if-a-subfactor-is-finite-depth-by-the-growth-rate-of-the-standard-i
Credit: @Cameron-Lyons

Let bₙ be the n-th relative commutant dimension normalized by
the n-th power of the index I, starting at ℂ. It decreases to L.
Finite depth is equivalent to L > 0. Every width is then at most
1/L. If even one unnormalized consecutive ratio equals I, then
I is an integer, all ratios from n = 1 on are I, and no new blocks
appear after level two. The bound involves genuine attainment,
as distinguished from mere convergence in the source comments.

The argument only needs the principal graph data in the statement.
Divide the rooted path counts by δⁿ and by the vertex weight,
where δ² = I. This gives densities pₙ for the reversible random
walk with masses w². Their squared norms are bₙ; the drop is a sum
of edgewise squares. Thus at each fixed distance from the root,
p converges along the allowed parity to the same value L. Unit
mass gives the width bound. Conversely, bounded width lets us
capture the whole mass on a fixed finite set along one parity.
All sums in the proof are finite, even on infinite graphs.
-/

namespace OMA.S_mo_136288

open Filter Finset
open scoped Classical Topology BigOperators

noncomputable section

/-! ## The support of each level -/

section

variable {V : Type*} (G : Diagram V) {u v : V} {n : ℕ}

lemma wt_pos (u : V) : 0 < G.w u := lt_of_lt_of_le zero_lt_one (G.lower u)

lemma flip_nb : u ∈ G.nb v ↔ v ∈ G.nb u := by
  rw [G.mem, G.mem, G.symm]

lemma next_mem : v ∈ level G (n+1) ↔ ∃ u ∈ level G n, v ∈ G.nb u := by
  rw [level, mem_biUnion]

lemma step_mem (hu : u ∈ level G n) (hv : v ∈ G.nb u) :
    v ∈ level G (n+1) := (next_mem G).2 ⟨u, hu, hv⟩

lemma has_neighbor (u : V) : (G.nb u).Nonempty := by
  by_contra h
  have h0 := G.scale u
  rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at h0
  exact (mul_pos G.pos (wt_pos G u)).ne h0

lemma inhabited_level (n : ℕ) : (level G n).Nonempty := by
  induction n with
  | zero => exact ⟨G.root, by simp [level]⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := has_neighbor G u
    exact ⟨v, step_mem G hu hv⟩

lemma return_step (n : ℕ) : level G n ⊆ level G (n+2) := by
  intro u hu
  obtain ⟨v, hv⟩ := has_neighbor G u
  exact step_mem G (step_mem G hu hv) ((flip_nb G).mp hv)

lemma level_paths (n : ℕ) (u : V) : u ∈ level G n ↔ 0 < paths G n u := by
  induction n generalizing u with
  | zero => by_cases h : u = G.root <;> simp [level, paths, h]
  | succ n ih =>
    rw [next_mem, paths]
    constructor
    · rintro ⟨v, hv, he⟩
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨v, (flip_nb G).mp he,
        Nat.mul_pos ((G.mem _ _).mp ((flip_nb G).mp he)) ((ih v).mp hv)⟩
    · intro h
      by_contra! h'
      refine (ne_of_gt h) (sum_eq_zero fun v hv => ?_)
      have hv' : v ∉ level G n := fun e => h' v e ((flip_nb G).mp hv)
      rw [Nat.eq_zero_of_not_pos (mt (ih v).mpr hv'), mul_zero]

end

/-! ## The reversible walk -/

section

variable {V : Type*} (G : Diagram V) {u v : V} {n : ℕ}

/-- Reversible edge conductances and vertex masses. -/
def c (u v : V) : ℝ := (G.mult u v : ℝ) * G.w u * G.w v / G.δ
def μ (u : V) : ℝ := G.w u ^ 2

/-- Heat density relative to the vertex masses. -/
def p (n : ℕ) (u : V) : ℝ := (paths G n u : ℝ) / (G.δ ^ n * G.w u)

lemma mass_ge (u : V) : 1 ≤ μ G u := one_le_pow₀ (G.lower u)
lemma mass_pos (u : V) : 0 < μ G u := lt_of_lt_of_le zero_lt_one (mass_ge G u)
lemma c_symm (u v : V) : c G u v = c G v u := by
  unfold c
  rw [G.symm]
  ring

lemma c_pos (h : v ∈ G.nb u) : 0 < c G u v :=
  div_pos (mul_pos (mul_pos (by exact_mod_cast (G.mem u v).mp h) (wt_pos G u))
    (wt_pos G v)) G.pos

lemma c_off (h : v ∉ G.nb u) : c G u v = 0 := by
  have hz := Nat.eq_zero_of_not_pos (mt (G.mem u v).mpr h)
  simp [c, hz]

lemma p_nonneg (n : ℕ) (u : V) : 0 ≤ p G n u :=
  div_nonneg (Nat.cast_nonneg _) (mul_pos (pow_pos G.pos _) (wt_pos G u)).le

lemma p_pos (h : u ∈ level G n) : 0 < p G n u :=
  div_pos (by exact_mod_cast (level_paths G n u).mp h)
    (mul_pos (pow_pos G.pos _) (wt_pos G u))

lemma p_off (h : u ∉ level G n) : p G n u = 0 := by
  have hz := Nat.eq_zero_of_not_pos (mt (level_paths G n u).mpr h)
  simp [p, hz]

lemma c_sum (u : V) : ∑ v ∈ G.nb u, c G u v = μ G u := by
  calc
    _ = G.w u * (∑ v ∈ G.nb u, (G.mult u v : ℝ) * G.w v) / G.δ := by
      rw [mul_sum, sum_div]
      exact sum_congr rfl fun v _ => by unfold c; ring
    _ = _ := by rw [G.scale, div_eq_iff G.pos.ne']; unfold μ; ring

end

/-! ## Normalization -/

section

variable {V : Type*} (G : Diagram V)

lemma c_total {u : V} {S : Finset V} (h : G.nb u ⊆ S) :
    ∑ v ∈ S, c G u v = μ G u := by
  rw [← c_sum, sum_subset h (fun v _ hv => c_off G hv)]

lemma transfer (n : ℕ) (u : V) :
    ∑ v ∈ G.nb u, c G u v * p G n v = μ G u * p G (n+1) u := by
  calc
    _ = (∑ v ∈ G.nb u, (G.mult u v : ℝ) * paths G n v) * G.w u / G.δ^(n+1) := by
      rw [sum_mul, sum_div]
      refine sum_congr rfl fun v _ => ?_
      unfold c p
      have hd := G.pos
      have hv := wt_pos G v
      rw [pow_succ]
      field_simp
    _ = _ := by
      unfold μ p
      rw [paths, Nat.cast_sum]
      simp only [Nat.cast_mul]
      have hu := wt_pos G u
      have hd := G.pos
      field_simp

lemma transfer_on {n : ℕ} {S : Finset V} (h : level G n ⊆ S) (u : V) :
    ∑ v ∈ S, c G u v * p G n v = μ G u * p G (n+1) u := by
  rw [← transfer]
  apply sum_congr_of_eq_on_inter
  · intro v _ hv
    rw [c_off G hv, zero_mul]
  · intro v _ hv
    rw [p_off G (fun h' => hv (h h')), mul_zero]
  · exact fun _ _ _ => rfl

lemma norm_formula (n : ℕ) :
    ∑ u ∈ level G n, μ G u * (p G n u)^2 = growth G n := by
  unfold growth dimension
  rw [Nat.cast_sum, sum_div]
  refine sum_congr rfl fun u _ => ?_
  unfold μ p
  have hu := wt_pos G u
  have hd := G.pos
  rw [Nat.cast_pow, ← pow_mul, mul_comm 2 n, pow_mul]
  field_simp

end

/-! ## Returning to the root -/

section

variable {V : Type*} (G : Diagram V)

lemma nb_subset {u : V} {n : ℕ} (hu : u ∈ level G n) :
    G.nb u ⊆ level G (n+1) := fun _ hv => step_mem G hu hv

lemma reverse_step (n : ℕ) (g : V → ℝ) :
    ∑ u ∈ level G (n+1), μ G u * p G (n+1) u * g u =
    ∑ v ∈ level G n, (∑ u ∈ G.nb v, c G v u * g u) * p G n v := by
  simp_rw [← transfer_on G (Subset.refl (level G n)), sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => ?_
  refine (sum_congr rfl (g := fun u => c G v u * g u * p G n v)
    (fun u _ => by rw [c_symm]; ring)).trans ?_
  exact (sum_subset (nb_subset G hv)
    (fun u _ hu => by rw [c_off G hu, zero_mul, zero_mul])).symm

lemma unit_mass (n : ℕ) : ∑ u ∈ level G n, μ G u * p G n u = 1 := by
  induction n with
  | zero => simp [μ, p, level, paths, G.unit]
  | succ n ih =>
    simpa only [mul_one, c_sum, ih] using reverse_step G n (fun _ => 1)

def overlap (n k : ℕ) : ℝ := ∑ u ∈ level G n, μ G u * p G n u * p G k u

lemma shift (n k : ℕ) : overlap G (n+1) k = overlap G n (k+1) := by
  unfold overlap
  rw [reverse_step]
  exact sum_congr rfl fun u _ => by rw [transfer]; ring

lemma diagonal (n : ℕ) : overlap G n n = growth G n := by
  unfold overlap
  rw [← norm_formula]
  exact sum_congr rfl fun _ _ => by ring

lemma return_density (n : ℕ) : p G (2*n) G.root = growth G n := by
  have aux (a b : ℕ) : overlap G a b = p G (a+b) G.root := by
    induction a generalizing b with
    | zero => simp [overlap, level, μ, p, paths, G.unit]
    | succ a ih => rw [shift, ih, Nat.succ_add, Nat.add_succ]
  rw [← diagonal, aux, two_mul]

end

/-! ## The one-step loss is a sum of squares -/

section

variable {V : Type*} (G : Diagram V)

lemma transport_square (n : ℕ) :
    ∑ v ∈ level G (n+1), ∑ u ∈ G.nb v, c G v u * (p G n u)^2 = growth G n := by
  calc
    _ = ∑ v ∈ level G (n+1), ∑ u ∈ level G n, c G v u * (p G n u)^2 := by
      refine sum_congr rfl fun v _ => ?_
      apply sum_congr_of_eq_on_inter
      · intro u _ hu
        simp [p_off G hu]
      · intro u _ hu
        rw [c_off G hu, zero_mul]
      · exact fun _ _ _ => rfl
    _ = _ := by
      rw [sum_comm, ← norm_formula]
      refine sum_congr rfl fun u hu => ?_
      rw [← sum_mul, ← c_total G (nb_subset G hu)]
      congr 1
      exact sum_congr rfl fun v _ => c_symm G v u

lemma variance (n : ℕ) :
    ∑ v ∈ level G (n+1), ∑ u ∈ G.nb v,
      c G v u * (p G n u - p G (n+1) v)^2 = growth G n - growth G (n+1) := by
  rw [← transport_square G n, ← norm_formula, ← sum_sub_distrib]
  refine sum_congr rfl fun v _ => ?_
  let a := p G (n+1) v
  calc
    _ = (∑ u ∈ G.nb v, c G v u * (p G n u)^2) -
        (∑ u ∈ G.nb v, c G v u * p G n u) * (2*a) +
        (∑ u ∈ G.nb v, c G v u) * a^2 := by
      rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun u _ => by dsimp [a]; ring
    _ = _ := by rw [transfer, c_sum]; dsimp [a]; ring

end

section

variable {V : Type*} (G : Diagram V)

lemma growth_pos (n : ℕ) : 0 < growth G n := by
  rw [← norm_formula]
  exact sum_pos (fun u hu => mul_pos (mass_pos G u) (pow_pos (p_pos G hu) 2))
    (inhabited_level G n)

lemma growth_anti : Antitone (growth G) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← sub_nonneg, ← variance]
  exact sum_nonneg fun _ _ => sum_nonneg fun _ hu =>
    mul_nonneg (c_pos G hu).le (sq_nonneg _)

lemma edge_bound {n : ℕ} {u v : V} (hv : v ∈ level G (n+1)) (hu : u ∈ G.nb v) :
    c G v u * (p G n u - p G (n+1) v)^2 ≤ growth G n - growth G (n+1) := by
  rw [← variance]
  refine le_trans ?_ (single_le_sum (fun w _ => sum_nonneg fun z hz =>
    mul_nonneg (c_pos G hz).le (sq_nonneg _)) hv)
  refine single_le_sum (f := fun z => c G v z * (p G n z - p G (n+1) v)^2) ?_ hu
  exact fun z hz => mul_nonneg (c_pos G hz).le (sq_nonneg _)

lemma growth_limit : ∃ L : ℝ, 0 ≤ L ∧ Tendsto (growth G) atTop (𝓝 L) := by
  have hb : BddBelow (Set.range (growth G)) := ⟨0, by
    rintro _ ⟨n, rfl⟩
    exact (growth_pos G n).le⟩
  have h := tendsto_atTop_ciInf (growth_anti G) hb
  exact ⟨_, ge_of_tendsto h (Eventually.of_forall (fun n => (growth_pos G n).le)), h⟩

end

/-! ## Limits along any fixed walk -/

section

variable {V : Type*} (G : Diagram V) {u v : V} {n : ℕ}

lemma level_later (n k : ℕ) : level G n ⊆ level G (2*k+n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+n = (2*k+n)+2 by ring]
    exact ih.trans (return_step G _)

lemma later_tends (n : ℕ) : Tendsto (fun k : ℕ => 2*k+n) atTop atTop :=
  tendsto_atTop_mono (fun k => by change k ≤ 2*k+n; omega) tendsto_id

lemma edge_limit {L : ℝ} (h : Tendsto (growth G) atTop (𝓝 L))
    (hu : u ∈ level G n) (hv : v ∈ G.nb u) :
    Tendsto (fun k => p G (2*k+n) u - p G (2*k+n+1) v) atTop (𝓝 0) := by
  have he := (flip_nb G).mp hv
  have hc := c_pos G he
  have hz : Tendsto (fun k => growth G (2*k+n) - growth G (2*k+n+1)) atTop (𝓝 0) := by
    have ht := (h.comp (later_tends n)).sub (h.comp ((tendsto_add_atTop_nat 1).comp
      (later_tends n)))
    simpa only [Function.comp_def, sub_self] using ht
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz.eventually (gt_mem_nhds (mul_pos hc (pow_pos hε 2)))] with k hk
  have hk' := edge_bound G (step_mem G (level_later G n k hu) hv) he
  rw [Real.dist_eq, sub_zero]
  exact (sq_lt_sq₀ (abs_nonneg _) hε.le).mp (by
    rw [sq_abs]
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hk' hk) hc.le)

lemma local_limit {L : ℝ} (h : Tendsto (growth G) atTop (𝓝 L))
    (hu : u ∈ level G n) :
    Tendsto (fun k => p G (2*k+n) u) atTop (𝓝 L) := by
  induction n generalizing u with
  | zero =>
    simp only [level, mem_singleton] at hu
    simpa only [hu, Nat.add_zero, return_density] using
      (show Tendsto (fun k => growth G k) atTop (𝓝 L) from h)
  | succ n ih =>
    obtain ⟨v, hv, he⟩ := (next_mem G).mp hu
    have ht := (ih hv).sub (edge_limit G h hv he)
    simpa only [sub_sub_cancel, sub_zero, Nat.add_succ] using ht

end

/-! ## The finite-depth criterion -/

section

variable {V : Type*} (G : Diagram V) {L : ℝ}

lemma local_mass (h : Tendsto (growth G) atTop (𝓝 L)) (n : ℕ) :
    Tendsto (fun k => ∑ u ∈ level G n, μ G u * p G (2*k+n) u)
      atTop (𝓝 (∑ u ∈ level G n, μ G u * L)) :=
  tendsto_finsetSum _ fun _u hu => tendsto_const_nhds.mul (local_limit G h hu)

lemma width_bound (hL : 0 ≤ L) (h : Tendsto (growth G) atTop (𝓝 L)) (n : ℕ) :
    (level G n).card * L ≤ 1 := by
  calc
    _ = ∑ _u ∈ level G n, (1 : ℝ) * L := by simp
    _ ≤ ∑ u ∈ level G n, μ G u * L :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (mass_ge G u) hL
    _ ≤ _ := by
      refine le_of_tendsto (local_mass G h n) (Eventually.of_forall fun k => ?_)
      rw [← unit_mass G (2*k+n)]
      exact sum_le_sum_of_subset_of_nonneg (level_later G n k)
        (fun u _ _ => mul_nonneg (mass_pos G u).le (p_nonneg G _ u))

lemma width_criterion (hL : 0 ≤ L) (h : Tendsto (growth G) atTop (𝓝 L)) :
    0 < L ↔ finiteDepth G := by
  constructor
  · intro hl
    obtain ⟨B, hB⟩ := exists_nat_gt (1 / L)
    refine ⟨B, fun n => ?_⟩
    have hb := ((le_div_iff₀ hl).mpr (width_bound G hL h n)).trans hB.le
    exact_mod_cast hb
  · rintro ⟨B, hB⟩
    let sizes := fun n => (level G n).card
    have hb : BddAbove (Set.range sizes) := ⟨B, by
      rintro _ ⟨n, rfl⟩
      exact hB n⟩
    obtain ⟨n, hn⟩ := Nat.sSup_mem (Set.range_nonempty sizes) hb
    have ht : Tendsto (fun k => ∑ u ∈ level G n, μ G u * p G (2*k+n) u)
        atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
      have hc : sizes (2*k+n) ≤ sizes n := hn.symm ▸
        (le_csSup hb (Set.mem_range_self (2*k+n)))
      have he := eq_of_subset_of_card_le (level_later G n k) hc
      simp only [he, unit_mass]
    have heq := tendsto_nhds_unique (local_mass G h n) ht
    exact hL.lt_of_ne (by intro h0; rw [← h0] at heq; simp at heq)

end

/-! ## The two-step difference -/

section

variable {V : Type*} (G : Diagram V)

lemma late_square (n : ℕ) :
    ∑ u ∈ level G (n+2), μ G u * (p G n u)^2 = growth G n := by
  rw [← norm_formula]
  exact (sum_subset (return_step G n) fun u _ hu => by simp [p_off G hu]).symm

lemma mixed (n : ℕ) :
    ∑ u ∈ level G (n+2), μ G u * p G (n+2) u * p G n u = growth G (n+1) :=
  (shift G (n+1) n).trans (diagonal G _)

/-- A single quadratic gives log convexity and a way to propagate equality backwards. -/
lemma square_diff (n : ℕ) (t : ℝ) :
    ∑ u ∈ level G (n+2), μ G u * (p G (n+2) u - t * p G n u)^2 =
      growth G (n+2) - (2*t) * growth G (n+1) + t^2 * growth G n := by
  rw [← norm_formula G (n+2), ← mixed G n, ← late_square G n, mul_sum, mul_sum,
    ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by ring

lemma log_convex (n : ℕ) :
    growth G (n+1) * growth G (n+1) ≤ growth G (n+2) * growth G n := by
  let t := growth G (n+1) / growth G n
  have hs : 0 ≤ growth G (n+2) - (2*t) * growth G (n+1) + t^2 * growth G n := by
    rw [← square_diff]
    exact sum_nonneg fun u _ => mul_nonneg (mass_pos G u).le (sq_nonneg _)
  have ht : t * growth G n = growth G (n+1) := div_mul_cancel₀ _ (growth_pos G n).ne'
  have hx : t * growth G (n+1) ≤ growth G (n+2) := by
    nlinarith only [hs, congrArg (fun z => t*z) ht]
  have hy := mul_le_mul_of_nonneg_right hx (growth_pos G n).le
  rwa [mul_right_comm, ht] at hy

end

/-! ## Convergence of consecutive ratios -/

section

variable {V : Type*} (G : Diagram V)

lemma dim_pos (n : ℕ) : 0 < (dimension G n : ℝ) := by
  have h := growth_pos G n
  unfold growth at h
  rwa [lt_div_iff₀ (pow_pos (pow_pos G.pos 2) n), zero_mul] at h

lemma ratio_eq (n : ℕ) : ratio G n = G.δ ^ 2 * (growth G (n+1) / growth G n) := by
  have h := dim_pos G n
  have hd := G.pos
  unfold ratio growth
  rw [pow_succ _ n]
  field_simp

lemma ratio_mono : Monotone (ratio G) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [ratio_eq, ratio_eq G (n+1)]
  exact mul_le_mul_of_nonneg_left ((div_le_div_iff₀ (growth_pos G _) (growth_pos G _)).mpr
    (log_convex G n)) (sq_nonneg _)

lemma ratio_bound (n : ℕ) : ratio G n ≤ G.δ ^ 2 := by
  rw [ratio_eq]
  exact mul_le_of_le_one_right (sq_nonneg _)
    ((div_le_one (growth_pos G n)).mpr (growth_anti G (Nat.le_succ n)))

lemma ratio_limit : ∃ r : ℝ, Tendsto (ratio G) atTop (𝓝 r) ∧ r ≤ G.δ^2 := by
  have hb : BddAbove (Set.range (ratio G)) := ⟨G.δ^2, by
    rintro _ ⟨n, rfl⟩
    exact ratio_bound G n⟩
  have h := tendsto_atTop_ciSup (ratio_mono G) hb
  exact ⟨_, h, le_of_tendsto h (Eventually.of_forall (ratio_bound G))⟩

lemma attain_iff (n : ℕ) :
    ratio G n = G.δ^2 ↔ growth G (n+1) = growth G n := by
  rw [ratio_eq, mul_eq_left₀ (pow_pos G.pos 2).ne', div_eq_one_iff_eq (growth_pos G n).ne']

end

/-! ## One exact ratio forces two-periodicity from level one -/

section

variable {V : Type*} (G : Diagram V)

lemma later_attain {n m : ℕ} (h : ratio G n = G.δ^2) (hn : n ≤ m) :
    ratio G m = G.δ^2 :=
  le_antisymm (ratio_bound G m) (h ▸ ratio_mono G hn)

lemma two_periodic {n : ℕ} (h : ratio G n = G.δ^2) :
    p G (n+2) = p G n := by
  have h1 := (attain_iff G n).mp h
  have h2 := (attain_iff G (n+1)).mp (later_attain G h (Nat.le_succ n))
  have hz := square_diff G n 1
  rw [h2, h1, show growth G n - 2*1*growth G n + 1^2*growth G n = 0 by ring] at hz
  funext u
  by_cases hu : u ∈ level G (n+2)
  · have hu' := (sum_eq_zero_iff_of_nonneg (fun v _ =>
      mul_nonneg (mass_pos G v).le (sq_nonneg _))).mp hz u hu
    have he := (mul_eq_zero.mp hu').resolve_left (mass_pos G u).ne'
    simpa [sub_eq_zero] using he
  · rw [p_off G hu, p_off G (fun hm => hu (return_step G n hm))]

lemma earlier_attain {n : ℕ} (h : ratio G (n+2) = G.δ^2) : ratio G (n+1) = G.δ^2 := by
  apply (attain_iff G _).mpr
  calc
    _ = overlap G (n+2) (n+2) := (diagonal G _).symm
    _ = overlap G n (n+2+2) := by rw [shift G (n+1), shift G n]
    _ = overlap G n (n+2) := by unfold overlap; rw [two_periodic G h]
    _ = growth G (n+1) := by rw [← shift G n (n+1), diagonal]

lemma first_attain {n : ℕ} (h : ratio G n = G.δ^2) : ratio G 1 = G.δ^2 := by
  have h' := later_attain G h (Nat.le_succ n)
  clear h
  induction n with
  | zero => exact h'
  | succ n ih => exact ih (earlier_attain G h')

lemma supports_repeat {n : ℕ} (h : ratio G n = G.δ^2) : level G (n+2) = level G n := by
  refine Subset.antisymm ?_ (return_step G n)
  intro u hu
  by_contra hu'
  have hp := p_pos G hu
  rw [two_periodic G h, p_off G hu'] at hp
  exact (lt_irrefl _) hp

end

/-! ## Integrality and the depth bound -/

/-- A geometric progression of positive integers has integral ratio. -/
lemma geometric_integer (a : ℕ → ℕ) (ha : ∀ k, 0 < a k) (r : ℝ)
    (step : ∀ k, (a (k+1) : ℝ) / a k = r) : ∃ d : ℕ, r = d := by
  let g := Nat.gcd (a 0) (a 1)
  let b := a 0 / g
  let d := a 1 / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (ha _)
  have hr : b.Coprime d := Nat.coprime_div_gcd_div_gcd hg
  have hb : b*g = a 0 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hd : d*g = a 1 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by
    intro h
    rw [h, zero_mul] at hb
    exact (ha 0).ne hb)
  have hbr : 0 < (b : ℝ) := by exact_mod_cast hb0
  have hgr : 0 < (g : ℝ) := by exact_mod_cast hg
  have rd : r = (d : ℝ) / b := by
    rw [← step 0, ← hb, ← hd, Nat.cast_mul, Nat.cast_mul]
    field_simp
  have eqn (k : ℕ) : a (k+1) * b = d * a k := by
    have hk : 0 < (a k : ℝ) := by exact_mod_cast ha k
    exact_mod_cast (div_eq_div_iff hk.ne' hbr.ne').mp ((step k).trans rd)
  have powers (k : ℕ) : a k * b^k = d^k * a 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mul_assoc, eqn, mul_assoc, ih, ← mul_assoc, ← pow_succ']
  have bound (k : ℕ) : b^k ≤ a 0 := by
    apply Nat.le_of_dvd (ha _)
    apply (hr.pow k k).dvd_of_dvd_mul_left
    rw [← powers]
    exact dvd_mul_left _ _
  have beq : b = 1 := by
    by_contra h
    have ht : 2 ≤ b := by omega
    exact Nat.lt_two_pow_self.not_ge ((Nat.pow_le_pow_left ht (a 0)).trans (bound (a 0)))
  exact ⟨d, by simpa [beq] using rd⟩

section

variable {V : Type*} (G : Diagram V)

lemma bounded_by_three_levels
    (h : ∀ n, level G (n+3) = level G (n+1)) : finiteDepth G := by
  refine ⟨(level G 0).card + (level G 1).card + (level G 2).card, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => omega
    | k+3 =>
      rw [h]
      exact ih (k+1) (by omega)

lemma integral_index (h : ∀ n, ratio G (n+1) = G.δ^2) : ∃ d : ℕ, G.δ^2 = d :=
  geometric_integer (fun n => dimension G (n+1))
    (fun n => by exact_mod_cast dim_pos G (n+1)) (G.δ^2) h

end

end

end OMA.S_mo_136288

open OMA.S_mo_136288

theorem OMA.solution : type_of% @OMA.S_mo_136288.main := by
  intro V G
  obtain ⟨L, hL, h⟩ := growth_limit G
  refine ⟨⟨L, hL, h, width_criterion G hL h, width_bound G hL h⟩,
    ⟨ratio_mono G, ratio_bound G, ratio_limit G⟩, ?_⟩
  rintro ⟨n, hn⟩
  have hs (k : ℕ) := later_attain G (first_attain G hn) (Nat.succ_pos k)
  have ht (k : ℕ) := supports_repeat G (hs k)
  exact ⟨bounded_by_three_levels G ht, integral_index G hs, hs, ht⟩
