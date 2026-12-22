import OMAReductions.R_Erdos1083_erdos_1083_R1
import Mathlib

/-!
Dimension descent for the higher-dimensional distinct-distance lower bound.
Starting in dimension five, a set with half its points in an isometric copy of
the preceding dimension already inherits the desired bound from that dimension.
The gap between successive exponents absorbs the loss of half the points.
-/
namespace OMA.R_Erdos1083_erdos_1083_R1_H2_R2

open Filter
open scoped EuclideanGeometry

/-- The initial dimension in the higher-dimensional problem. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ ((2 : ℝ) / 4 - ε) ≤ (minimalDistinctDistances (ℝ^4) n : ℝ)

/-- The remaining configurations in dimensions at least five. No isometric
copy of the preceding dimension contains even half of the finite point set. -/
def H2 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ s : Finset (ℝ^(d + 1)), s.card = n →
      (¬ ∃ (t : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))),
        t.card = n / 2 ∧ Isometry f ∧ ∀ x ∈ t, f x ∈ s) →
      (n : ℝ) ^ ((2 : ℝ) / ((d : ℝ) + 1) - ε) ≤ (distinctDistances s : ℝ)

lemma distanceSet_contains_isometric {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Isometry f) {t : Finset X} {s : Finset Y}
    (hin : ∀ x ∈ t, f x ∈ s) : distanceSet t ⊆ distanceSet s := by
  classical
  intro r hr
  obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hxy
  exact Finset.mem_image.mpr ⟨(f x, f y),
    Finset.mem_offDiag.mpr ⟨hin x hx, hin y hy, hf.injective.ne hne⟩, hf.dist_eq x y⟩

lemma isometric_min_le {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {f : X → Y} (hf : Isometry f) {t : Finset X} {s : Finset Y}
    (hin : ∀ x ∈ t, f x ∈ s) : minimalDistinctDistances X t.card ≤ distinctDistances s := by
  calc
    minimalDistinctDistances X t.card ≤ distinctDistances t := Nat.sInf_le ⟨t, rfl, rfl⟩
    _ ≤ distinctDistances s := Finset.card_le_card (distanceSet_contains_isometric hf hin)

lemma minimizing_configuration {X : Type*} [MetricSpace X] [Infinite X] (n : ℕ) :
    ∃ s : Finset X, s.card = n ∧ distinctDistances s = minimalDistinctDistances X n := by
  obtain ⟨t, -, ht⟩ := Set.infinite_univ.exists_subset_card_eq (α := X) n
  exact Nat.sInf_mem (s := {m : ℕ | ∃ s : Finset X, s.card = n ∧ distinctDistances s = m})
    ⟨distinctDistances t, t, ht, rfl⟩

lemma euclidean_minimizing_configuration {d : ℕ} (hd : 0 < d) (n : ℕ) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin d)),
      s.card = n ∧ distinctDistances s = minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n := by
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  exact minimizing_configuration n

lemma lower_power_at_half {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ b ≤ ((n / 2 : ℕ) : ℝ) ^ a := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) ^ (a - b)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually_ge_atTop ((3:ℝ) ^ b))
  filter_upwards [eventually_ge_atTop (max 2 (2*M))] with n hn
  have hm : M ≤ n / 2 := by omega
  have hmpos : 0 < (n / 2 : ℕ) := by omega
  have hn' : n ≤ 3 * (n / 2) := by omega
  have hmpos' : (0:ℝ) < ((n / 2 : ℕ):ℝ) := by exact_mod_cast hmpos
  calc
    (n:ℝ)^b ≤ ((3:ℝ) * ((n/2 : ℕ):ℝ))^b :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn') hb
    _ = (3:ℝ)^b * ((n/2 : ℕ):ℝ)^b := Real.mul_rpow (by norm_num) hmpos'.le
    _ ≤ ((n/2 : ℕ):ℝ)^(a-b) * ((n/2 : ℕ):ℝ)^b :=
      mul_le_mul_of_nonneg_right (hM _ hm) (Real.rpow_nonneg hmpos'.le _)
    _ = ((n/2 : ℕ):ℝ)^a := by rw [← Real.rpow_add hmpos', sub_add_cancel]

theorem main : H1 → H2 → OMA.R_Erdos1083_erdos_1083_R1.H2 := by
  intro base spread d hd
  induction d, hd using Nat.le_induction with
  | base => exact base
  | succ d hd ih =>
    intro ε hε
    let b : ℝ := 2 / ((d : ℝ) + 1)
    let c : ℝ := 2 / (d : ℝ)
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hbc : b < c := div_lt_div_of_pos_left (by norm_num) hdpos (by linarith)
    let δ := (c - b) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hgap : b < c - δ := by dsimp [δ]; linarith
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ih δ hδ)
    have hscale := lower_power_at_half (a := c - δ) (b := b) (by dsimp [b]; positivity) hgap
    filter_upwards [spread d hd ε hε, hscale, eventually_ge_atTop (max 2 (2*M))]
      with n hspread hscale hn
    obtain ⟨s, hcard, hmin⟩ := euclidean_minimizing_configuration (d := d+1) (by omega) n
    rw [← hmin, Nat.cast_succ]
    by_cases h : ∃ (t : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))),
      t.card = n / 2 ∧ Isometry f ∧ ∀ x ∈ t, f x ∈ s
    · obtain ⟨t, f, ht, hf, hin⟩ := h
      have lower := isometric_min_le hf hin
      rw [ht] at lower
      calc
        (n : ℝ) ^ (b - ε) ≤ (n : ℝ) ^ b :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
        _ ≤ ((n / 2 : ℕ) : ℝ) ^ (c - δ) := hscale
        _ ≤ (minimalDistinctDistances (ℝ^d) (n/2) : ℝ) := hM _ (by omega)
        _ ≤ (distinctDistances s : ℝ) := by exact_mod_cast lower
    · exact hspread s hcard h

end OMA.R_Erdos1083_erdos_1083_R1_H2_R2
