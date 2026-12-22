import OMAStatements.S_mo_126440

-- Credit: @andreafulcheri

namespace OMA.Mo126440

section Helpers

lemma rayleighQuotient_le_deg {m d : ℕ} (E : Fin m → Fin m → Bool)
    (h_out : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (h_in : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (x : Fin m → ℝ) :
    OMA.S_mo_126440.rayleighQuotient E x ≤ (d : ℝ) := by
  unfold OMA.S_mo_126440.rayleighQuotient
  have h_row : ∀ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2 ≤
      (d : ℝ) * ∑ v : Fin m, if E u v then x v ^ 2 else 0 := by
    intro u
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun v => if E u v then (1 : ℝ) else 0) (fun v => if E u v then x v else 0)
    have h1 : (∑ v : Fin m, (if E u v then (1 : ℝ) else 0) * (if E u v then x v else 0)) =
        ∑ v : Fin m, if E u v then x v else 0 := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      cases E u v <;> simp
    have h2 : (∑ v : Fin m, (if E u v then (1 : ℝ) else 0) ^ 2) = (d : ℝ) := by
      have h_nat := congrArg (Nat.cast (R := ℝ)) (h_out u)
      push_cast at h_nat
      convert h_nat using 1
      refine Finset.sum_congr rfl (fun v _ => ?_)
      cases E u v <;> simp
    have h3 : (∑ v : Fin m, (if E u v then x v else 0) ^ 2) =
        ∑ v : Fin m, if E u v then x v ^ 2 else 0 := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      cases E u v <;> simp
    rw [h1, h2, h3] at hcs
    exact hcs
  have h_sum : (∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2) ≤
      (d : ℝ) ^ 2 * ∑ v : Fin m, x v ^ 2 := by
    calc (∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2)
        ≤ ∑ u : Fin m, (d : ℝ) * ∑ v : Fin m, if E u v then x v ^ 2 else 0 :=
          Finset.sum_le_sum (fun u _ => h_row u)
      _ = (d : ℝ) * ∑ u : Fin m, ∑ v : Fin m, if E u v then x v ^ 2 else 0 := by
          rw [← Finset.mul_sum]
      _ = (d : ℝ) * ∑ v : Fin m, ∑ u : Fin m, if E u v then x v ^ 2 else 0 := by
          rw [Finset.sum_comm]
      _ = (d : ℝ) * ∑ v : Fin m, (d : ℝ) * x v ^ 2 := by
          congr 1
          refine Finset.sum_congr rfl (fun v _ => ?_)
          have h_nat := congrArg (Nat.cast (R := ℝ)) (h_in v)
          push_cast at h_nat
          have h_eq : (∑ u : Fin m, if E u v then x v ^ 2 else 0) =
              (∑ u : Fin m, if E u v then (1 : ℝ) else 0) * x v ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun u _ => ?_)
            cases E u v <;> simp
          rw [h_eq, h_nat, mul_comm]
      _ = (d : ℝ) ^ 2 * ∑ v : Fin m, x v ^ 2 := by
          rw [← Finset.mul_sum]
          ring
  have h_sqrt : Real.sqrt (∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2) ≤
      (d : ℝ) * Real.sqrt (∑ v : Fin m, x v ^ 2) := by
    calc Real.sqrt (∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2)
        ≤ Real.sqrt ((d : ℝ) ^ 2 * ∑ v : Fin m, x v ^ 2) := Real.sqrt_le_sqrt h_sum
      _ = Real.sqrt ((d : ℝ) ^ 2) * Real.sqrt (∑ v : Fin m, x v ^ 2) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = (d : ℝ) * Real.sqrt (∑ v : Fin m, x v ^ 2) := by
          rw [Real.sqrt_sq (Nat.cast_nonneg d)]
  by_cases hx : Real.sqrt (∑ v : Fin m, x v ^ 2) = 0
  · rw [hx, div_zero]
    exact Nat.cast_nonneg d
  · have hpos : 0 < Real.sqrt (∑ v : Fin m, x v ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hx)
    exact (div_le_iff₀ hpos).mpr h_sqrt

abbrev V (m : ℕ) := Fin m ⊕ Fin m

def side {m : ℕ} : V m → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

def adj {m : ℕ} (E : Fin m → Fin m → Bool) : V m → V m → Bool
  | Sum.inl u, Sum.inr v => E u v
  | Sum.inr v, Sum.inl u => E u v
  | _, _ => false

lemma adj_symm {m : ℕ} (E : Fin m → Fin m → Bool) (a b : V m) :
    adj E a b = adj E b a := by
  cases a <;> cases b <;> rfl

lemma adj_side {m : ℕ} (E : Fin m → Fin m → Bool) {a b : V m} (h : adj E a b = true) :
    side a ≠ side b := by
  cases a <;> cases b <;> simp [adj, side] at h ⊢

def neighbors {m : ℕ} (E : Fin m → Fin m → Bool) (a : V m) : Finset (V m) :=
  Finset.univ.filter (fun b => adj E a b = true)

lemma mem_neighbors {m : ℕ} (E : Fin m → Fin m → Bool) (a b : V m) :
    b ∈ neighbors E a ↔ adj E a b = true := by
  simp [neighbors]

lemma neighbors_card {m d : ℕ} (E : Fin m → Fin m → Bool)
    (h_out : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (h_in : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (a : V m) : (neighbors E a).card = d := by
  rw [neighbors, Finset.card_filter]
  cases a with
  | inl u =>
    have hsum : (∑ b : V m, if adj E (Sum.inl u) b = true then (1 : ℕ) else 0) =
        ∑ v : Fin m, if E u v then 1 else 0 := by
      rw [Fintype.sum_sum_type]
      have h1 : (∑ x : Fin m, if adj E (Sum.inl u) (Sum.inl x) = true then (1 : ℕ) else 0) = 0 := by
        simp [adj]
      have h2 : (∑ v : Fin m, if adj E (Sum.inl u) (Sum.inr v) = true then (1 : ℕ) else 0) =
          ∑ v : Fin m, if E u v then (1 : ℕ) else 0 := rfl
      rw [h1, h2, zero_add]
    rw [hsum, h_out u]
  | inr v =>
    have hsum : (∑ b : V m, if adj E (Sum.inr v) b = true then (1 : ℕ) else 0) =
        ∑ u : Fin m, if E u v then 1 else 0 := by
      rw [Fintype.sum_sum_type]
      have h1 : (∑ u : Fin m, if adj E (Sum.inr v) (Sum.inl u) = true then (1 : ℕ) else 0) =
          ∑ u : Fin m, if E u v then (1 : ℕ) else 0 := rfl
      have h2 : (∑ x : Fin m, if adj E (Sum.inr v) (Sum.inr x) = true then (1 : ℕ) else 0) = 0 := by
        simp [adj]
      rw [h1, h2, add_zero]
    rw [hsum, h_in v]

def reach {m : ℕ} (E : Fin m → Fin m → Bool) : ℕ → V m → V m → Prop
  | 0, a, b => a = b
  | t + 1, a, b => reach E t a b ∨ ∃ c, reach E t a c ∧ adj E c b = true

lemma reach_trans {m : ℕ} (E : Fin m → Fin m → Bool) :
    ∀ t₂ t₁ a b c, reach E t₁ a b → reach E t₂ b c → reach E (t₁ + t₂) a c
  | 0, t₁, a, b, c, hab, hbc => by
    simp only [reach] at hbc
    subst hbc
    simpa using hab
  | t₂ + 1, t₁, a, b, c, hab, hbc => by
    rcases hbc with hbc | ⟨d, hbd, hdc⟩
    · left
      exact reach_trans E t₂ t₁ a b c hab hbc
    · right
      exact ⟨d, reach_trans E t₂ t₁ a b d hab hbd, hdc⟩

lemma reach_symm {m : ℕ} (E : Fin m → Fin m → Bool) :
    ∀ t a b, reach E t a b → reach E t b a
  | 0, a, b, h => h.symm
  | t + 1, a, b, h => by
    rcases h with h | ⟨c, hac, hcb⟩
    · left
      exact reach_symm E t a b h
    · have h1 : reach E 1 b c := Or.inr ⟨b, rfl, by rw [adj_symm]; exact hcb⟩
      have h2 : reach E t c a := reach_symm E t a c hac
      have h3 := reach_trans E t 1 b c a h1 h2
      rwa [add_comm] at h3

def ball {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) : ℕ → Finset (V m)
  | 0 => {s}
  | t + 1 => ball E s t ∪ (ball E s t).biUnion (neighbors E)

lemma mem_ball_iff_reach {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) :
    ∀ t b, b ∈ ball E s t ↔ reach E t s b
  | 0, b => by simp [ball, reach, eq_comm]
  | t + 1, b => by
    simp only [ball, Finset.mem_union, Finset.mem_biUnion, mem_neighbors, reach]
    rw [mem_ball_iff_reach E s t b]
    constructor
    · rintro (h | ⟨c, hc, hcb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, (mem_ball_iff_reach E s t c).mp hc, hcb⟩
    · rintro (h | ⟨c, hc, hcb⟩)
      · exact Or.inl h
      · exact Or.inr ⟨c, (mem_ball_iff_reach E s t c).mpr hc, hcb⟩

lemma ball_subset_succ {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) (t : ℕ) :
    ball E s t ⊆ ball E s (t + 1) :=
  Finset.subset_union_left

lemma ball_mono {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) {i j : ℕ} (hij : i ≤ j) :
    ball E s i ⊆ ball E s j := by
  induction hij with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (ball_subset_succ E s _)

def layer {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) : ℕ → Finset (V m)
  | 0 => {s}
  | i + 1 => ball E s (i + 1) \ ball E s i

lemma layer_subset_ball {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) (i : ℕ) :
    layer E s i ⊆ ball E s i := by
  cases i with
  | zero => exact Finset.Subset.rfl
  | succ i => exact Finset.sdiff_subset

lemma layer_disjoint {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (layer E s i) (layer E s j) := by
  wlog hlt : i < j
  · exact (this E s hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  cases j with
  | zero => omega
  | succ j =>
    have h1 : layer E s i ⊆ ball E s j :=
      (layer_subset_ball E s i).trans (ball_mono E s (Nat.lt_succ_iff.mp hlt))
    refine Finset.disjoint_left.mpr (fun v hv1 hv2 => ?_)
    exact (Finset.mem_sdiff.mp hv2).2 (h1 hv1)

lemma biUnion_layer_eq_ball {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) :
    ∀ k : ℕ, (Finset.range (k + 1)).biUnion (layer E s) = ball E s k
  | 0 => by simp [layer, ball]
  | k + 1 => by
    rw [Finset.range_add_one, Finset.biUnion_insert, biUnion_layer_eq_ball E s k]
    change (ball E s (k + 1) \ ball E s k) ∪ ball E s k = ball E s (k + 1)
    exact Finset.sdiff_union_of_subset (ball_subset_succ E s k)

lemma mem_layer_succ_pred {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) (i : ℕ) {v : V m}
    (hv : v ∈ layer E s (i + 1)) :
    ∃ u ∈ layer E s i, adj E u v = true := by
  simp only [layer, Finset.mem_sdiff] at hv
  rcases hv with ⟨hv1, hv0⟩
  simp only [ball, Finset.mem_union, Finset.mem_biUnion, mem_neighbors] at hv1
  rcases hv1 with hv1 | ⟨u, hu, huv⟩
  · exact absurd hv1 hv0
  · refine ⟨u, ?_, huv⟩
    cases i with
    | zero => simpa [ball, layer] using hu
    | succ i =>
      refine Finset.mem_sdiff.mpr ⟨hu, ?_⟩
      intro hu'
      apply hv0
      simp only [ball, Finset.mem_union, Finset.mem_biUnion, mem_neighbors]
      exact Or.inr ⟨u, hu', huv⟩

lemma side_layer {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) :
    ∀ i : ℕ, ∀ v ∈ layer E s i, side v = xor (side s) (decide (i % 2 = 1))
  | 0, v, hv => by
    simp only [layer, Finset.mem_singleton] at hv
    subst hv
    simp
  | i + 1, v, hv => by
    rcases mem_layer_succ_pred E s i hv with ⟨u, hu, huv⟩
    have ih := side_layer E s i u hu
    have hne := adj_side E huv
    have hmod : decide ((i + 1) % 2 = 1) = !(decide (i % 2 = 1)) := by
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [Nat.add_mod, h]
    cases h1 : side s <;> cases h2 : decide (i % 2 = 1) <;>
      cases h3 : side u <;> cases h4 : side v <;>
      simp_all

lemma adj_layer {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) {i j : ℕ} {u v : V m}
    (hu : u ∈ layer E s i) (hv : v ∈ layer E s j) (huv : adj E u v = true) :
    j = i + 1 ∨ i = j + 1 := by
  have hj : j ≤ i + 1 := by
    by_contra hlt
    have hlt' : i + 1 < j := Nat.lt_of_not_le hlt
    have hv_ball : v ∈ ball E s (i + 1) := by
      simp only [ball, Finset.mem_union, Finset.mem_biUnion, mem_neighbors]
      exact Or.inr ⟨u, layer_subset_ball E s i hu, huv⟩
    have hv_prev : v ∈ ball E s (j - 1) := ball_mono E s (by omega) hv_ball
    have hdisj : Disjoint (ball E s (j - 1)) (layer E s j) := by
      cases j with
      | zero => omega
      | succ j =>
        exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
    exact Finset.disjoint_left.mp hdisj hv_prev hv
  have hi : i ≤ j + 1 := by
    by_contra hlt
    have hlt' : j + 1 < i := Nat.lt_of_not_le hlt
    have hu_ball : u ∈ ball E s (j + 1) := by
      simp only [ball, Finset.mem_union, Finset.mem_biUnion, mem_neighbors]
      exact Or.inr ⟨v, layer_subset_ball E s j hv, by rw [adj_symm]; exact huv⟩
    have hu_prev : u ∈ ball E s (i - 1) := ball_mono E s (by omega) hu_ball
    have hdisj : Disjoint (ball E s (i - 1)) (layer E s i) := by
      cases i with
      | zero => omega
      | succ i =>
        exact Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx)
    exact Finset.disjoint_left.mp hdisj hu_prev hu
  have hne : i ≠ j := by
    intro heq
    subst heq
    have hsu := side_layer E s i u hu
    have hsv := side_layer E s i v hv
    exact adj_side E huv (hsu.trans hsv.symm)
  omega

lemma neighbor_mem_layer {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) {i : ℕ} {u v : V m}
    (hu : u ∈ layer E s i) (huv : adj E u v = true) :
    v ∈ layer E s (i + 1) ∨ (0 < i ∧ v ∈ layer E s (i - 1)) := by
  have hv_ball : v ∈ ball E s (i + 1) := by
    simp only [ball, Finset.mem_union, Finset.mem_biUnion, mem_neighbors]
    exact Or.inr ⟨u, layer_subset_ball E s i hu, huv⟩
  rw [← biUnion_layer_eq_ball E s (i + 1), Finset.mem_biUnion] at hv_ball
  rcases hv_ball with ⟨j, hj, hvj⟩
  rcases adj_layer E s hu hvj huv with rfl | rfl
  · exact Or.inl hvj
  · right
    exact ⟨Nat.succ_pos j, by simpa using hvj⟩

lemma layer_card_le_pow {m d : ℕ} (E : Fin m → Fin m → Bool)
    (h_out : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (h_in : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (s : V m) : ∀ i : ℕ, (layer E s i).card ≤ d ^ i
  | 0 => by simp [layer]
  | i + 1 => by
    have hsub : layer E s (i + 1) ⊆ (layer E s i).biUnion (neighbors E) := by
      intro v hv
      rcases mem_layer_succ_pred E s i hv with ⟨u, hu, huv⟩
      rw [Finset.mem_biUnion]
      exact ⟨u, hu, (mem_neighbors E u v).mpr huv⟩
    calc (layer E s (i + 1)).card
        ≤ ((layer E s i).biUnion (neighbors E)).card := Finset.card_le_card hsub
      _ ≤ ∑ u ∈ layer E s i, (neighbors E u).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ layer E s i, d := Finset.sum_congr rfl (fun u _ => neighbors_card E h_out h_in u)
      _ = (layer E s i).card * d := by simp
      _ ≤ d ^ i * d := Nat.mul_le_mul_right d (layer_card_le_pow E h_out h_in s i)
      _ = d ^ (i + 1) := by ring

lemma ball_card_le {m d : ℕ} (E : Fin m → Fin m → Bool)
    (h_out : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (h_in : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (s : V m) (t : ℕ) : (ball E s t).card ≤ ∑ i ∈ Finset.range (t + 1), d ^ i := by
  rw [← biUnion_layer_eq_ball E s t]
  calc ((Finset.range (t + 1)).biUnion (layer E s)).card
      ≤ ∑ i ∈ Finset.range (t + 1), (layer E s i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (t + 1), d ^ i :=
        Finset.sum_le_sum (fun i _ => layer_card_le_pow E h_out h_in s i)

def radialVec {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) (k : ℕ) (r : ℝ) (v : V m) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), if v ∈ layer E s i then r ^ i else 0

lemma radialVec_eq_of_mem_layer {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) (k : ℕ) (r : ℝ)
    {i : ℕ} (hi : i ≤ k) {v : V m} (hv : v ∈ layer E s i) :
    radialVec E s k r v = r ^ i := by
  unfold radialVec
  rw [Finset.sum_eq_single i]
  · simp [hv]
  · intro j _ hj
    have hnot : v ∉ layer E s j := Finset.disjoint_left.mp (layer_disjoint E s hj.symm) hv
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot

lemma radialVec_eq_zero_of_not_mem_ball {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) (k : ℕ)
    (r : ℝ) {v : V m} (hv : v ∉ ball E s k) :
    radialVec E s k r v = 0 := by
  unfold radialVec
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have hmem : v ∉ layer E s i := by
    intro hli
    apply hv
    rw [← biUnion_layer_eq_ball E s k]
    exact Finset.mem_biUnion.mpr ⟨i, hi, hli⟩
  simp [hmem]

def edgeCount {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) (i : ℕ) : ℕ :=
  ∑ u ∈ layer E s i, ∑ v ∈ layer E s (i + 1), if adj E u v = true then 1 else 0

def edgeIn {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) : ℕ → ℕ
  | 0 => 0
  | i + 1 => edgeCount E s i

lemma degree_balance {m d : ℕ} (E : Fin m → Fin m → Bool)
    (h_out : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (h_in : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (s : V m) (i : ℕ) :
    d * (layer E s i).card = edgeIn E s i + edgeIn E s (i + 1) := by
  have h_deg : ∑ u ∈ layer E s i, (neighbors E u).card = d * (layer E s i).card := by
    rw [Finset.sum_congr rfl (fun u _ => neighbors_card E h_out h_in u), Finset.sum_const,
      smul_eq_mul, mul_comm]
  rw [← h_deg]
  cases i with
  | zero =>
    simp only [edgeIn, zero_add, edgeCount]
    rw [Finset.sum_congr rfl]
    intro u hu
    have : neighbors E u = (layer E s 1).filter (fun v => adj E u v = true) := by
      ext v
      simp only [mem_neighbors, Finset.mem_filter]
      constructor
      · intro huv
        rcases neighbor_mem_layer E s hu huv with hv | ⟨h0, _⟩
        · exact ⟨hv, huv⟩
        · omega
      · exact fun h => h.2
    rw [this, Finset.card_filter]
  | succ i =>
    have h_split : ∀ u ∈ layer E s (i + 1), (neighbors E u).card =
        (∑ v ∈ layer E s (i + 2), if adj E u v = true then 1 else 0) +
        (∑ v ∈ layer E s i, if adj E u v = true then 1 else 0) := by
      intro u hu
      have hsub : neighbors E u =
          ((layer E s (i + 2)).filter (fun v => adj E u v = true)) ∪
          ((layer E s i).filter (fun v => adj E u v = true)) := by
        ext v
        simp only [mem_neighbors, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro huv
          rcases neighbor_mem_layer E s hu huv with hv | ⟨_, hv⟩
          · exact Or.inl ⟨hv, huv⟩
          · exact Or.inr ⟨hv, huv⟩
        · rintro (⟨_, huv⟩ | ⟨_, huv⟩) <;> exact huv
      have hdisj : Disjoint ((layer E s (i + 2)).filter (fun v => adj E u v = true))
          ((layer E s i).filter (fun v => adj E u v = true)) :=
        Finset.disjoint_left.mpr (fun v hv1 hv2 =>
          Finset.disjoint_left.mp (layer_disjoint E s (by omega))
            (Finset.mem_filter.mp hv1).1 (Finset.mem_filter.mp hv2).1)
      rw [hsub, Finset.card_union_of_disjoint hdisj, Finset.card_filter, Finset.card_filter]
    rw [Finset.sum_congr rfl h_split, Finset.sum_add_distrib, add_comm]
    congr 1
    simp only [edgeIn, edgeCount]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun u _ => ?_))
    rw [adj_symm]

lemma layer_card_le_edgeIn {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) (i : ℕ) :
    (layer E s (i + 1)).card ≤ edgeIn E s (i + 1) := by
  simp only [edgeIn, edgeCount]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum (fun v hv => ?_)
  rcases mem_layer_succ_pred E s i hv with ⟨u, hu, huv⟩
  calc 1 = (if adj E u v = true then (1 : ℕ) else 0) := by simp [huv]
    _ ≤ ∑ u' ∈ layer E s i, if adj E u' v = true then (1 : ℕ) else 0 :=
        Finset.single_le_sum (f := fun u' => if adj E u' v = true then (1 : ℕ) else 0)
          (fun _ _ => Nat.zero_le _) hu

lemma sum_radialVec_sq {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) (k : ℕ) (r : ℝ) :
    (∑ v : V m, (radialVec E s k r v) ^ 2) =
      ∑ i ∈ Finset.range (k + 1), ((layer E s i).card : ℝ) * (r ^ 2) ^ i := by
  have hzero : ∀ v ∉ ball E s k, (radialVec E s k r v) ^ 2 = 0 := by
    intro v hv
    rw [radialVec_eq_zero_of_not_mem_ball E s k r hv, zero_pow two_ne_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (ball E s k)) (fun v _ hv => hzero v hv)]
  rw [← biUnion_layer_eq_ball E s k]
  rw [Finset.sum_biUnion (fun i _ j _ hij => layer_disjoint E s hij)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hconst : ∀ v ∈ layer E s i, (radialVec E s k r v) ^ 2 = (r ^ 2) ^ i := by
    intro v hv
    rw [radialVec_eq_of_mem_layer E s k r hi' hv]
    ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

lemma sum_radialVec_adj {m : ℕ} (E : Fin m → Fin m → Bool) (s : V m) (k : ℕ) {r : ℝ}
    (hr : r ≠ 0) :
    (∑ u : V m, ∑ v : V m, if adj E u v = true then radialVec E s k r u * radialVec E s k r v else 0) =
      2 * r⁻¹ * ∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * (r ^ 2) ^ i := by
  have hzero_u : ∀ u ∉ ball E s k,
      (∑ v : V m, if adj E u v = true then radialVec E s k r u * radialVec E s k r v else 0) = 0 := by
    intro u hu
    refine Finset.sum_eq_zero (fun v _ => ?_)
    rw [radialVec_eq_zero_of_not_mem_ball E s k r hu, zero_mul, ite_self]
  have hzero_v : ∀ u ∈ ball E s k, ∀ v ∉ ball E s k,
      (if adj E u v = true then radialVec E s k r u * radialVec E s k r v else 0) = 0 := by
    intro u _ v hv
    rw [radialVec_eq_zero_of_not_mem_ball E s k r hv, mul_zero, ite_self]
  rw [← Finset.sum_subset (Finset.subset_univ (ball E s k)) (fun u _ hu => hzero_u u hu)]
  rw [Finset.sum_congr rfl (fun u hu =>
    (Finset.sum_subset (Finset.subset_univ (ball E s k)) (fun v _ hv => hzero_v u hu v hv)).symm)]
  rw [← biUnion_layer_eq_ball E s k]
  rw [Finset.sum_biUnion (fun i _ j _ hij => layer_disjoint E s hij)]
  have h_inner : ∀ i ∈ Finset.range (k + 1), ∀ u ∈ layer E s i,
      (∑ v ∈ (Finset.range (k + 1)).biUnion (layer E s),
        if adj E u v = true then radialVec E s k r u * radialVec E s k r v else 0) =
      ∑ j ∈ Finset.range (k + 1), ∑ v ∈ layer E s j,
        if adj E u v = true then r ^ i * r ^ j else 0 := by
    intro i hi u hu
    rw [Finset.sum_biUnion (fun a _ b _ hab => layer_disjoint E s hab)]
    refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun v hv => ?_))
    have hi' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [radialVec_eq_of_mem_layer E s k r hi' hu, radialVec_eq_of_mem_layer E s k r hj' hv]
  have h1 : (∑ i ∈ Finset.range (k + 1), ∑ u ∈ layer E s i,
      ∑ v ∈ (Finset.range (k + 1)).biUnion (layer E s),
        if adj E u v = true then radialVec E s k r u * radialVec E s k r v else 0) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        ∑ u ∈ layer E s i, ∑ v ∈ layer E s j,
          if adj E u v = true then r ^ i * r ^ j else 0 := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_congr rfl (fun u hu => h_inner i hi u hu), Finset.sum_comm]
  rw [h1]
  have h_split : ∀ i ∈ Finset.range (k + 1),
      (∑ j ∈ Finset.range (k + 1), ∑ u ∈ layer E s i, ∑ v ∈ layer E s j,
        if adj E u v = true then r ^ i * r ^ j else 0) =
      (if i + 1 < k + 1 then ∑ u ∈ layer E s i, ∑ v ∈ layer E s (i + 1),
        if adj E u v = true then r ^ i * r ^ (i + 1) else 0 else 0) +
      (if 0 < i then ∑ u ∈ layer E s i, ∑ v ∈ layer E s (i - 1),
        if adj E u v = true then r ^ i * r ^ (i - 1) else 0 else 0) := by
    intro i hi
    have h_zero_j : ∀ j ∈ Finset.range (k + 1), j ≠ i + 1 → ¬ (0 < i ∧ j = i - 1) →
        (∑ u ∈ layer E s i, ∑ v ∈ layer E s j,
          if adj E u v = true then r ^ i * r ^ j else 0) = 0 := by
      intro j _ hj1 hj2
      refine Finset.sum_eq_zero (fun u hu => Finset.sum_eq_zero (fun v hv => ?_))
      split_ifs with huv
      · rcases adj_layer E s hu hv huv with hji | hij
        · exact absurd hji hj1
        · exact absurd ⟨by omega, by omega⟩ hj2
      · rfl
    cases i with
    | zero =>
      simp only [lt_self_iff_false, ↓reduceIte, add_zero]
      by_cases hk : 1 < k + 1
      · simp only [hk, ↓reduceIte]
        rw [Finset.sum_eq_single 1]
        · intro j hj hne
          exact h_zero_j j hj hne (by omega)
        · intro hnot
          exact absurd (Finset.mem_range.mpr hk) hnot
      · simp only [hk, ↓reduceIte]
        refine Finset.sum_eq_zero (fun j hj => ?_)
        have hj0 : j = 0 := by
          have := Finset.mem_range.mp hj
          omega
        subst hj0
        refine Finset.sum_eq_zero (fun u hu => Finset.sum_eq_zero (fun v hv => ?_))
        split_ifs with huv
        · exfalso
          rcases adj_layer E s hu hv huv with h | h <;> omega
        · rfl
    | succ i =>
      have hsub0 : 0 < i + 1 := Nat.succ_pos i
      simp only [hsub0, ↓reduceIte, Nat.add_sub_cancel]
      have hi_in : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hi
        omega)
      by_cases hsucc : i + 2 < k + 1
      · simp only [hsucc, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hsucc)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hi_in⟩)]
        have hzero : (∑ j ∈ (Finset.range (k + 1)).erase (i + 2) |>.erase i,
            ∑ u ∈ layer E s (i + 1), ∑ v ∈ layer E s j,
              if adj E u v = true then r ^ (i + 1) * r ^ j else 0) = 0 := by
          refine Finset.sum_eq_zero (fun j hj => ?_)
          simp only [Finset.mem_erase] at hj
          exact h_zero_j j hj.2.2 hj.2.1 (fun h => hj.1 (by omega))
        rw [hzero, add_zero]
      · simp only [hsucc, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single i]
        · intro j hj hne
          apply h_zero_j j hj _ (fun h => hne (by omega))
          intro heq
          rw [heq] at hj
          exact hsucc (Finset.mem_range.mp hj)
        · intro hnot; exact absurd hi_in hnot
  rw [Finset.sum_congr rfl h_split, Finset.sum_add_distrib]
  have hpart1 : (∑ i ∈ Finset.range (k + 1),
      if i + 1 < k + 1 then ∑ u ∈ layer E s i, ∑ v ∈ layer E s (i + 1),
        if adj E u v = true then r ^ i * r ^ (i + 1) else 0 else 0) =
      r⁻¹ * ∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * (r ^ 2) ^ i := by
    cases k with
    | zero => simp [edgeIn]
    | succ k =>
      have h_eq : (∑ i ∈ Finset.range (k + 2),
          if i + 1 < k + 2 then ∑ u ∈ layer E s i, ∑ v ∈ layer E s (i + 1),
            if adj E u v = true then r ^ i * r ^ (i + 1) else 0 else 0) =
          ∑ i ∈ Finset.range (k + 1), ∑ u ∈ layer E s i, ∑ v ∈ layer E s (i + 1),
            if adj E u v = true then r ^ i * r ^ (i + 1) else 0 := by
        rw [Finset.sum_range_succ]
        simp only [lt_self_iff_false, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have := Finset.mem_range.mp hi
        simp [show i + 1 < k + 2 by omega]
      rw [h_eq]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [edgeIn, Nat.cast_zero, pow_zero, mul_one, zero_mul, add_zero]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [edgeIn, edgeCount, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      split_ifs
      · simp only [one_mul]
        calc r ^ i * r ^ (i + 1) = (r⁻¹ * r) * r ^ i * r ^ (i + 1) := by
                rw [inv_mul_cancel₀ hr, one_mul]
          _ = r⁻¹ * (r ^ 2) ^ (i + 1) := by ring
      · ring
  have hpart2 : (∑ i ∈ Finset.range (k + 1),
      if 0 < i then ∑ u ∈ layer E s i, ∑ v ∈ layer E s (i - 1),
        if adj E u v = true then r ^ i * r ^ (i - 1) else 0 else 0) =
      r⁻¹ * ∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * (r ^ 2) ^ i := by
    conv_lhs => rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [lt_self_iff_false, ↓reduceIte, add_zero, edgeIn, Nat.cast_zero, pow_zero, mul_one,
      zero_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, edgeIn, edgeCount, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [adj_symm]
    split_ifs
    · simp only [one_mul]
      calc r ^ (i + 1) * r ^ i = (r⁻¹ * r) * r ^ (i + 1) * r ^ i := by
              rw [inv_mul_cancel₀ hr, one_mul]
        _ = r⁻¹ * (r ^ 2) ^ (i + 1) := by ring
    · ring
  rw [hpart1, hpart2]
  ring

lemma telescoping_identity {m d : ℕ} (E : Fin m → Fin m → Bool)
    (h_out : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (h_in : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (s : V m) (hd : 2 ≤ d) (k : ℕ) :
    let p : ℝ := ((d : ℝ) - 1)⁻¹
    (d : ℝ) * (∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * p ^ i -
        ∑ i ∈ Finset.range (k + 1), ((layer E s i).card : ℝ) * p ^ i) =
      - (edgeIn E s (k + 1) : ℝ) * p ^ k := by
  intro p
  have hp_pos : (d : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    linarith
  have hdp : ((d : ℝ) - 1) * p = 1 := mul_inv_cancel₀ hp_pos
  have h_rewrite : (d : ℝ) * (∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * p ^ i -
        ∑ i ∈ Finset.range (k + 1), ((layer E s i).card : ℝ) * p ^ i) =
      ∑ i ∈ Finset.range (k + 1),
        ((d : ℝ) * (edgeIn E s i : ℝ) * p ^ i -
          ((edgeIn E s i : ℝ) + (edgeIn E s (i + 1) : ℝ)) * p ^ i) := by
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hbal := congrArg (Nat.cast (R := ℝ)) (degree_balance E h_out h_in s i)
    push_cast at hbal
    rw [mul_assoc, ← mul_assoc (d : ℝ) ((layer E s i).card : ℝ) (p ^ i), hbal]
  rw [h_rewrite]
  clear h_rewrite
  induction k with
  | zero =>
    simp [edgeIn]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpow : (d : ℝ) * (edgeIn E s (k + 1) : ℝ) * p ^ (k + 1) -
        ((edgeIn E s (k + 1) : ℝ) + (edgeIn E s (k + 2) : ℝ)) * p ^ (k + 1) =
        (edgeIn E s (k + 1) : ℝ) * p ^ k - (edgeIn E s (k + 2) : ℝ) * p ^ (k + 1) := by
      calc (d : ℝ) * (edgeIn E s (k + 1) : ℝ) * p ^ (k + 1) -
            ((edgeIn E s (k + 1) : ℝ) + (edgeIn E s (k + 2) : ℝ)) * p ^ (k + 1)
          = (edgeIn E s (k + 1) : ℝ) * (((d : ℝ) - 1) * p) * p ^ k -
              (edgeIn E s (k + 2) : ℝ) * p ^ (k + 1) := by ring
        _ = (edgeIn E s (k + 1) : ℝ) * p ^ k - (edgeIn E s (k + 2) : ℝ) * p ^ (k + 1) := by
            rw [hdp, mul_one]
    rw [hpow]
    ring

lemma nilli_ball_bound {m d : ℕ} (E : Fin m → Fin m → Bool)
    (h_out : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (h_in : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (s : V m) (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k) :
    let r : ℝ := 1 / Real.sqrt ((d : ℝ) - 1)
    let f := radialVec E s k r
    (2 * Real.sqrt ((d : ℝ) - 1) * (1 - 1 / (k : ℝ))) ^ 2 * (∑ v : V m, f v ^ 2) ≤
      ∑ u : V m, (∑ v : V m, if adj E u v = true then f v else 0) ^ 2 := by
  intro r f
  set p : ℝ := ((d : ℝ) - 1)⁻¹
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hp_nonneg : 0 ≤ p := inv_nonneg.mpr hd1_pos.le
  have hr_pos : 0 < r := div_pos one_pos (Real.sqrt_pos.mpr hd1_pos)
  have hr2 : r ^ 2 = p := by
    simp only [r, p, one_div, inv_pow, Real.sq_sqrt hd1_pos.le]
  have hdp : ((d : ℝ) - 1) * p = 1 := mul_inv_cancel₀ hd1_pos.ne'
  have h_tel := telescoping_identity E h_out h_in s hd k
  simp only at h_tel
  have h_edge_le : (edgeIn E s (k + 1) : ℝ) ≤ (d : ℝ) * ((layer E s k).card : ℝ) := by
    have hnat : edgeIn E s (k + 1) ≤ d * (layer E s k).card := by
      have := degree_balance E h_out h_in s k
      omega
    exact_mod_cast hnat
  have h_diff : - ((layer E s k).card : ℝ) * p ^ k ≤
      ∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * p ^ i -
        ∑ i ∈ Finset.range (k + 1), ((layer E s i).card : ℝ) * p ^ i := by
    have h1 : - (d : ℝ) * ((layer E s k).card : ℝ) * p ^ k ≤
        (d : ℝ) * (∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * p ^ i -
          ∑ i ∈ Finset.range (k + 1), ((layer E s i).card : ℝ) * p ^ i) := by
      rw [h_tel]
      have hpow_nonneg : 0 ≤ p ^ k := pow_nonneg hp_nonneg k
      nlinarith
    have h2 : (d : ℝ) * (- ((layer E s k).card : ℝ) * p ^ k) ≤
        (d : ℝ) * (∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * p ^ i -
          ∑ i ∈ Finset.range (k + 1), ((layer E s i).card : ℝ) * p ^ i) := by
      linarith
    exact le_of_mul_le_mul_left h2 hd_pos
  have h_mono : ∀ i : ℕ, 1 ≤ i →
      ((layer E s (i + 1)).card : ℝ) * p ^ (i + 1) ≤ ((layer E s i).card : ℝ) * p ^ i := by
    intro i hi
    have hle1 : (layer E s (i + 1)).card ≤ edgeIn E s (i + 1) := layer_card_le_edgeIn E s i
    have hle2 : edgeIn E s (i + 1) ≤ (d - 1) * (layer E s i).card := by
      have hbal := degree_balance E h_out h_in s i
      cases i with
      | zero => omega
      | succ j =>
        have hli := layer_card_le_edgeIn E s j
        rw [Nat.sub_mul, one_mul]
        omega
    have hle_real : ((layer E s (i + 1)).card : ℝ) ≤ ((d : ℝ) - 1) * ((layer E s i).card : ℝ) := by
      have h12 : (layer E s (i + 1)).card ≤ (d - 1) * (layer E s i).card := le_trans hle1 hle2
      have hcast : ((layer E s (i + 1)).card : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * ((layer E s i).card : ℝ) := by
        exact_mod_cast h12
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    calc ((layer E s (i + 1)).card : ℝ) * p ^ (i + 1)
        ≤ ((d : ℝ) - 1) * ((layer E s i).card : ℝ) * p ^ (i + 1) :=
          mul_le_mul_of_nonneg_right hle_real (pow_nonneg hp_nonneg _)
      _ = ((layer E s i).card : ℝ) * (((d : ℝ) - 1) * p) * p ^ i := by ring
      _ = ((layer E s i).card : ℝ) * p ^ i := by rw [hdp, mul_one]
  have h_tail_le_gen : ∀ i j : ℕ, 1 ≤ i → i ≤ j →
      ((layer E s j).card : ℝ) * p ^ j ≤ ((layer E s i).card : ℝ) * p ^ i := by
    intro i j hi hij
    induction hij with
    | refl => exact le_rfl
    | @step j' hm ih => exact (h_mono j' (le_trans hi hm)).trans ih
  have h_tail_le : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ((layer E s k).card : ℝ) * p ^ k ≤ ((layer E s i).card : ℝ) * p ^ i :=
    fun i hi hik => h_tail_le_gen i k hi hik
  have h_sum_tail : (k : ℝ) * (((layer E s k).card : ℝ) * p ^ k) ≤ ∑ v : V m, f v ^ 2 := by
    rw [sum_radialVec_sq, hr2]
    have hsub : Finset.Ico 1 (k + 1) ⊆ Finset.range (k + 1) := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      exact Finset.mem_range.mpr hx.2
    calc (k : ℝ) * (((layer E s k).card : ℝ) * p ^ k)
        = ∑ _ ∈ Finset.Ico 1 (k + 1), ((layer E s k).card : ℝ) * p ^ k := by
          have hcard : (Finset.Ico 1 (k + 1)).card = k := by simp
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.Ico 1 (k + 1), ((layer E s i).card : ℝ) * p ^ i :=
          Finset.sum_le_sum (fun i hi => by
            rw [Finset.mem_Ico] at hi
            exact h_tail_le i hi.1 (Nat.lt_succ_iff.mp hi.2))
      _ ≤ ∑ i ∈ Finset.range (k + 1), ((layer E s i).card : ℝ) * p ^ i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_nonneg i))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h_ak_le : ((layer E s k).card : ℝ) * p ^ k ≤ (∑ v : V m, f v ^ 2) / (k : ℝ) :=
    (le_div_iff₀ hk_pos).mpr (by linarith [h_sum_tail])
  have h_quad : 2 * (1 - 1 / (k : ℝ)) * (∑ v : V m, f v ^ 2) ≤
      r * (∑ u : V m, ∑ v : V m, if adj E u v = true then f u * f v else 0) := by
    have h1 := sum_radialVec_adj E s k hr_pos.ne'
    have h2 := sum_radialVec_sq E s k r
    simp only [f] at h1 h2 ⊢
    rw [h1, h2, hr2]
    have h_rr : r * (2 * r⁻¹ * ∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * p ^ i) =
        2 * ∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * p ^ i := by
      calc r * (2 * r⁻¹ * ∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * p ^ i)
          = 2 * (r * r⁻¹) * ∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * p ^ i := by ring
        _ = 2 * ∑ i ∈ Finset.range (k + 1), (edgeIn E s i : ℝ) * p ^ i := by
            rw [mul_inv_cancel₀ hr_pos.ne', mul_one]
    rw [h_rr]
    have h_eq_f : ∑ i ∈ Finset.range (k + 1), ((layer E s i).card : ℝ) * p ^ i =
        ∑ v : V m, f v ^ 2 := by
      rw [h2, hr2]
    rw [h_eq_f]
    have h_expand : 2 * (1 - 1 / (k : ℝ)) * (∑ v : V m, f v ^ 2) =
        2 * (∑ v : V m, f v ^ 2) - 2 * ((∑ v : V m, f v ^ 2) / (k : ℝ)) := by ring
    rw [h_expand]
    linarith [h_diff, h_ak_le, h_eq_f]
  have h_lin : 2 * Real.sqrt ((d : ℝ) - 1) * (1 - 1 / (k : ℝ)) * (∑ v : V m, f v ^ 2) ≤
      ∑ u : V m, f u * (∑ v : V m, if adj E u v = true then f v else 0) := by
    have h_sum_eq : (∑ u : V m, f u * (∑ v : V m, if adj E u v = true then f v else 0)) =
        ∑ u : V m, ∑ v : V m, if adj E u v = true then f u * f v else 0 := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      split_ifs <;> ring
    rw [h_sum_eq]
    have h_div : 2 * (1 - 1 / (k : ℝ)) * (∑ v : V m, f v ^ 2) / r ≤
        ∑ u : V m, ∑ v : V m, if adj E u v = true then f u * f v else 0 := by
      rw [div_le_iff₀ hr_pos]
      calc 2 * (1 - 1 / (k : ℝ)) * (∑ v : V m, f v ^ 2)
          ≤ r * (∑ u : V m, ∑ v : V m, if adj E u v = true then f u * f v else 0) := h_quad
        _ = (∑ u : V m, ∑ v : V m, if adj E u v = true then f u * f v else 0) * r := by ring
    have h_r_inv : 2 * (1 - 1 / (k : ℝ)) * (∑ v : V m, f v ^ 2) / r =
        2 * Real.sqrt ((d : ℝ) - 1) * (1 - 1 / (k : ℝ)) * (∑ v : V m, f v ^ 2) := by
      simp only [r, one_div, div_inv_eq_mul]
      ring
    rwa [h_r_inv] at h_div
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V m)) f
    (fun u => ∑ v : V m, if adj E u v = true then f v else 0)
  have h_lam_nonneg : 0 ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (1 - 1 / (k : ℝ)) := by
    have h1 : (1 : ℝ) / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk) hk_pos.le
    positivity
  have h_f2_nonneg : 0 ≤ ∑ v : V m, f v ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  by_cases hf0 : ∑ v : V m, f v ^ 2 = 0
  · rw [hf0, mul_zero]
    exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  · have hf_pos : 0 < ∑ v : V m, f v ^ 2 := lt_of_le_of_ne h_f2_nonneg (Ne.symm hf0)
    have hsq1 : (2 * Real.sqrt ((d : ℝ) - 1) * (1 - 1 / (k : ℝ)) * (∑ v : V m, f v ^ 2)) ^ 2 ≤
        (∑ u : V m, f u * (∑ v : V m, if adj E u v = true then f v else 0)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h_lam_nonneg h_f2_nonneg) h_lin 2
    have hsq2 : (2 * Real.sqrt ((d : ℝ) - 1) * (1 - 1 / (k : ℝ))) ^ 2 * (∑ v : V m, f v ^ 2) *
          (∑ v : V m, f v ^ 2) ≤
        (∑ u : V m, (∑ v : V m, if adj E u v = true then f v else 0) ^ 2) *
          (∑ v : V m, f v ^ 2) := by
      calc (2 * Real.sqrt ((d : ℝ) - 1) * (1 - 1 / (k : ℝ))) ^ 2 * (∑ v : V m, f v ^ 2) *
            (∑ v : V m, f v ^ 2)
          = (2 * Real.sqrt ((d : ℝ) - 1) * (1 - 1 / (k : ℝ)) * (∑ v : V m, f v ^ 2)) ^ 2 := by ring
        _ ≤ (∑ u : V m, f u * (∑ v : V m, if adj E u v = true then f v else 0)) ^ 2 := hsq1
        _ ≤ (∑ u : V m, f u ^ 2) *
            (∑ u : V m, (∑ v : V m, if adj E u v = true then f v else 0) ^ 2) := hcs
        _ = (∑ u : V m, (∑ v : V m, if adj E u v = true then f v else 0) ^ 2) *
            (∑ v : V m, f v ^ 2) := by ring
    exact le_of_mul_le_mul_right hsq2 hf_pos

lemma disjoint_ball_of_not_mem_double {m : ℕ} (E : Fin m → Fin m → Bool) {a b : V m} {t : ℕ}
    (hb : b ∉ ball E a (2 * t)) :
    Disjoint (ball E a t) (ball E b t) := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  apply hb
  rw [mem_ball_iff_reach] at hxa hxb ⊢
  have hbx : reach E t x b := reach_symm E t b x hxb
  have hab : reach E (t + t) a b := reach_trans E t t a x b hxa hbx
  rwa [show t + t = 2 * t by omega] at hab

lemma exists_three_disjoint_balls {m d : ℕ} (E : Fin m → Fin m → Bool)
    (h_out : ∀ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (h_in : ∀ v : Fin m, (∑ u : Fin m, if E u v then (1 : ℕ) else 0) = d)
    (k : ℕ) (hm : (∑ i ∈ Finset.range (2 * k + 3), d ^ i) + 1 ≤ m) :
    ∃ s₁ s₂ s₃ : V m,
      Disjoint (ball E s₁ (k + 1)) (ball E s₂ (k + 1)) ∧
      Disjoint (ball E s₁ (k + 1)) (ball E s₃ (k + 1)) ∧
      Disjoint (ball E s₂ (k + 1)) (ball E s₃ (k + 1)) := by
  set B : ℕ := ∑ i ∈ Finset.range (2 * k + 3), d ^ i
  have hm_pos : 0 < m := by omega
  let s₁ : V m := Sum.inl ⟨0, hm_pos⟩
  have hcardV : (Finset.univ : Finset (V m)).card = 2 * m := by
    simp [Fintype.card_sum, Fintype.card_fin]
    omega
  have hb1 : (ball E s₁ (2 * (k + 1))).card < (Finset.univ : Finset (V m)).card := by
    have hle := ball_card_le E h_out h_in s₁ (2 * (k + 1))
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at hle
    omega
  have hne1 : ((Finset.univ : Finset (V m)) \ ball E s₁ (2 * (k + 1))).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
    have := Finset.card_le_card h_empty
    omega
  rcases hne1 with ⟨s₂, hs₂⟩
  rw [Finset.mem_sdiff] at hs₂
  have hb12 : (ball E s₁ (2 * (k + 1)) ∪ ball E s₂ (2 * (k + 1))).card <
      (Finset.univ : Finset (V m)).card := by
    have h1 := ball_card_le E h_out h_in s₁ (2 * (k + 1))
    have h2 := ball_card_le E h_out h_in s₂ (2 * (k + 1))
    rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega] at h1 h2
    have hcu := Finset.card_union_le (ball E s₁ (2 * (k + 1))) (ball E s₂ (2 * (k + 1)))
    omega
  have hne2 : ((Finset.univ : Finset (V m)) \
      (ball E s₁ (2 * (k + 1)) ∪ ball E s₂ (2 * (k + 1)))).Nonempty := by
    by_contra h_empty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
    have := Finset.card_le_card h_empty
    omega
  rcases hne2 with ⟨s₃, hs₃⟩
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hs₃
  refine ⟨s₁, s₂, s₃, ?_, ?_, ?_⟩
  · exact disjoint_ball_of_not_mem_double E hs₂.2
  · exact disjoint_ball_of_not_mem_double E hs₃.2.1
  · exact disjoint_ball_of_not_mem_double E hs₃.2.2

lemma exists_nonzero_ortho_two (u₁ u₂ u₃ v₁ v₂ v₃ : ℝ) :
    ∃ c₁ c₂ c₃ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) ∧
      c₁ * u₁ + c₂ * u₂ + c₃ * u₃ = 0 ∧
      c₁ * v₁ + c₂ * v₂ + c₃ * v₃ = 0 := by
  set a₁ := u₂ * v₃ - u₃ * v₂
  set a₂ := u₃ * v₁ - u₁ * v₃
  set a₃ := u₁ * v₂ - u₂ * v₁
  by_cases ha : a₁ ≠ 0 ∨ a₂ ≠ 0 ∨ a₃ ≠ 0
  · refine ⟨a₁, a₂, a₃, ha, ?_, ?_⟩ <;> simp only [a₁, a₂, a₃] <;> ring
  · push Not at ha
    rcases ha with ⟨ha₁, ha₂, ha₃⟩
    by_cases hu₁ : u₁ ≠ 0
    · refine ⟨-u₂, u₁, 0, Or.inr (Or.inl hu₁), by ring, ?_⟩
      linarith [show a₃ = u₁ * v₂ - u₂ * v₁ from rfl]
    · by_cases hu₂ : u₂ ≠ 0
      · refine ⟨0, -u₃, u₂, Or.inr (Or.inr hu₂), by ring, ?_⟩
        linarith [show a₁ = u₂ * v₃ - u₃ * v₂ from rfl]
      · by_cases hu₃ : u₃ ≠ 0
        · refine ⟨u₃, 0, -u₁, Or.inl hu₃, by ring, ?_⟩
          linarith [show a₂ = u₃ * v₁ - u₁ * v₃ from rfl]
        · push Not at hu₁ hu₂ hu₃
          subst hu₁ hu₂ hu₃
          by_cases hv₁ : v₁ ≠ 0
          · exact ⟨-v₂, v₁, 0, Or.inr (Or.inl hv₁), by ring, by ring⟩
          · by_cases hv₂ : v₂ ≠ 0
            · exact ⟨0, -v₃, v₂, Or.inr (Or.inr hv₂), by ring, by ring⟩
            · push Not at hv₁ hv₂
              subst hv₁ hv₂
              exact ⟨1, 0, 0, Or.inl one_ne_zero, by ring, by ring⟩

end Helpers

end OMA.Mo126440

theorem OMA.solution : type_of% @OMA.S_mo_126440.main := by
  intro d hd ε hε
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsqrt_pos : 0 < 2 * Real.sqrt ((d : ℝ) - 1) := by positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (div_pos hε hsqrt_pos)
  set k : ℕ := k₀ + 2
  have hk_ge2 : 2 ≤ k := by omega
  have hk_ge1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h_eps_k : 2 * Real.sqrt ((d : ℝ) - 1) / (k : ℝ) ≤ ε := by
    have hk_le : (1 : ℝ) / (k : ℝ) ≤ 1 / ((k₀ : ℝ) + 1) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast (by omega : k₀ + 1 ≤ k)
    have h1 : 1 / ((k₀ : ℝ) + 1) < ε / (2 * Real.sqrt ((d : ℝ) - 1)) := hk₀
    have h2 : 1 / (k : ℝ) < ε / (2 * Real.sqrt ((d : ℝ) - 1)) := lt_of_le_of_lt hk_le h1
    rw [lt_div_iff₀ hsqrt_pos] at h2
    linarith [show 2 * Real.sqrt ((d : ℝ) - 1) / (k : ℝ) = (1 / (k : ℝ)) * (2 * Real.sqrt ((d : ℝ) - 1)) by ring]
  set lam : ℝ := 2 * Real.sqrt ((d : ℝ) - 1) * (1 - 1 / (k : ℝ))
  have h_lam_ge : 2 * Real.sqrt ((d : ℝ) - 1) - ε ≤ lam := by
    have : lam = 2 * Real.sqrt ((d : ℝ) - 1) - 2 * Real.sqrt ((d : ℝ) - 1) / (k : ℝ) := by
      simp only [lam]
      ring
    linarith
  have h_lam_pos : 0 < lam := by
    have h1k : (1 : ℝ) / (k : ℝ) ≤ 1 / 2 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact_mod_cast hk_ge2
    have : 0 < 1 - 1 / (k : ℝ) := by linarith
    exact mul_pos hsqrt_pos this
  refine ⟨(∑ i ∈ Finset.range (2 * k + 3), d ^ i) + 1, fun m hm E h_out h_in => ?_⟩
  obtain ⟨s₁, s₂, s₃, h12, h13, h23⟩ :=
    OMA.Mo126440.exists_three_disjoint_balls E h_out h_in k hm
  set r : ℝ := 1 / Real.sqrt ((d : ℝ) - 1)
  let f₁ := OMA.Mo126440.radialVec E s₁ k r
  let f₂ := OMA.Mo126440.radialVec E s₂ k r
  let f₃ := OMA.Mo126440.radialVec E s₃ k r
  obtain ⟨c₁, c₂, c₃, hc_ne, hcL, hcR⟩ := OMA.Mo126440.exists_nonzero_ortho_two
    (∑ u : Fin m, f₁ (Sum.inl u)) (∑ u : Fin m, f₂ (Sum.inl u)) (∑ u : Fin m, f₃ (Sum.inl u))
    (∑ v : Fin m, f₁ (Sum.inr v)) (∑ v : Fin m, f₂ (Sum.inr v)) (∑ v : Fin m, f₃ (Sum.inr v))
  let z : OMA.Mo126440.V m → ℝ := fun v => c₁ * f₁ v + c₂ * f₂ v + c₃ * f₃ v
  have hzL : (∑ u : Fin m, z (Sum.inl u)) = 0 := by
    simp only [z, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact hcL
  have hzR : (∑ v : Fin m, z (Sum.inr v)) = 0 := by
    simp only [z, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact hcR
  have h_f_self : ∀ s : OMA.Mo126440.V m, OMA.Mo126440.radialVec E s k r s = 1 := by
    intro s
    have hs : s ∈ OMA.Mo126440.layer E s 0 := by simp [OMA.Mo126440.layer]
    rw [OMA.Mo126440.radialVec_eq_of_mem_layer E s k r (Nat.zero_le k) hs, pow_zero]
  have h_f_other : ∀ {a b : OMA.Mo126440.V m},
      Disjoint (OMA.Mo126440.ball E a (k + 1)) (OMA.Mo126440.ball E b (k + 1)) →
      OMA.Mo126440.radialVec E a k r b = 0 := by
    intro a b hdisj
    apply OMA.Mo126440.radialVec_eq_zero_of_not_mem_ball
    intro hb
    have hb1 : b ∈ OMA.Mo126440.ball E a (k + 1) := OMA.Mo126440.ball_subset_succ E a k hb
    have hb2 : b ∈ OMA.Mo126440.ball E b (k + 1) :=
      OMA.Mo126440.ball_mono E b (Nat.zero_le (k + 1)) (by simp [OMA.Mo126440.ball])
    exact Finset.disjoint_left.mp hdisj hb1 hb2
  have hz_ne : z ≠ 0 := by
    intro h0
    rcases hc_ne with hc1 | hc2 | hc3
    · have := congrFun h0 s₁
      simp only [z, Pi.zero_apply] at this
      dsimp only [f₁, f₂, f₃] at this
      rw [h_f_self s₁, h_f_other h12.symm, h_f_other h13.symm, mul_one, mul_zero, mul_zero,
        add_zero, add_zero] at this
      exact hc1 this
    · have := congrFun h0 s₂
      simp only [z, Pi.zero_apply] at this
      dsimp only [f₁, f₂, f₃] at this
      rw [h_f_self s₂, h_f_other h12, h_f_other h23.symm, mul_one, mul_zero, mul_zero,
        zero_add, add_zero] at this
      exact hc2 this
    · have := congrFun h0 s₃
      simp only [z, Pi.zero_apply] at this
      dsimp only [f₁, f₂, f₃] at this
      rw [h_f_self s₃, h_f_other h13, h_f_other h23, mul_one, mul_zero, mul_zero,
        zero_add, zero_add] at this
      exact hc3 this
  have h_supp_f : ∀ {a b : OMA.Mo126440.V m} {v : OMA.Mo126440.V m},
      Disjoint (OMA.Mo126440.ball E a (k + 1)) (OMA.Mo126440.ball E b (k + 1)) →
      OMA.Mo126440.radialVec E a k r v * OMA.Mo126440.radialVec E b k r v = 0 := by
    intro a b v hdisj
    by_cases hva : v ∈ OMA.Mo126440.ball E a k
    · have hva1 : v ∈ OMA.Mo126440.ball E a (k + 1) := OMA.Mo126440.ball_subset_succ E a k hva
      have hvb1 : v ∉ OMA.Mo126440.ball E b (k + 1) := Finset.disjoint_left.mp hdisj hva1
      have hvb : v ∉ OMA.Mo126440.ball E b k := fun h => hvb1 (OMA.Mo126440.ball_subset_succ E b k h)
      rw [OMA.Mo126440.radialVec_eq_zero_of_not_mem_ball E b k r hvb, mul_zero]
    · rw [OMA.Mo126440.radialVec_eq_zero_of_not_mem_ball E a k r hva, zero_mul]
  let Az := fun s u => ∑ v : OMA.Mo126440.V m,
    if OMA.Mo126440.adj E u v = true then OMA.Mo126440.radialVec E s k r v else 0
  have h_supp_Az : ∀ {a b : OMA.Mo126440.V m} {u : OMA.Mo126440.V m},
      Disjoint (OMA.Mo126440.ball E a (k + 1)) (OMA.Mo126440.ball E b (k + 1)) →
      Az a u * Az b u = 0 := by
    intro a b u hdisj
    have h_out_ball : ∀ {s : OMA.Mo126440.V m}, u ∉ OMA.Mo126440.ball E s (k + 1) → Az s u = 0 := by
      intro s hu
      refine Finset.sum_eq_zero (fun v _ => ?_)
      split_ifs with huv
      · apply OMA.Mo126440.radialVec_eq_zero_of_not_mem_ball
        intro hv
        apply hu
        simp only [OMA.Mo126440.ball, Finset.mem_union, Finset.mem_biUnion,
          OMA.Mo126440.mem_neighbors]
        exact Or.inr ⟨v, hv, by rw [OMA.Mo126440.adj_symm]; exact huv⟩
      · rfl
    by_cases hua : u ∈ OMA.Mo126440.ball E a (k + 1)
    · rw [h_out_ball (Finset.disjoint_left.mp hdisj hua), mul_zero]
    · rw [h_out_ball hua, zero_mul]
  have h_z_sq : ∑ v : OMA.Mo126440.V m, z v ^ 2 =
      c₁ ^ 2 * ∑ v, f₁ v ^ 2 + c₂ ^ 2 * ∑ v, f₂ v ^ 2 + c₃ ^ 2 * ∑ v, f₃ v ^ 2 := by
    have hpt : ∀ v : OMA.Mo126440.V m, z v ^ 2 =
        c₁ ^ 2 * f₁ v ^ 2 + c₂ ^ 2 * f₂ v ^ 2 + c₃ ^ 2 * f₃ v ^ 2 := by
      intro v
      have d12 := h_supp_f (v := v) h12
      have d13 := h_supp_f (v := v) h13
      have d23 := h_supp_f (v := v) h23
      dsimp only [z, f₁, f₂, f₃] at d12 d13 d23 ⊢
      linear_combination (2 * c₁ * c₂) * d12 + (2 * c₁ * c₃) * d13 + (2 * c₂ * c₃) * d23
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_Az_sq : ∑ u : OMA.Mo126440.V m, (∑ v : OMA.Mo126440.V m,
        if OMA.Mo126440.adj E u v = true then z v else 0) ^ 2 =
      c₁ ^ 2 * ∑ u, Az s₁ u ^ 2 + c₂ ^ 2 * ∑ u, Az s₂ u ^ 2 + c₃ ^ 2 * ∑ u, Az s₃ u ^ 2 := by
    have hpt : ∀ u : OMA.Mo126440.V m,
        (∑ v : OMA.Mo126440.V m, if OMA.Mo126440.adj E u v = true then z v else 0) ^ 2 =
        c₁ ^ 2 * Az s₁ u ^ 2 + c₂ ^ 2 * Az s₂ u ^ 2 + c₃ ^ 2 * Az s₃ u ^ 2 := by
      intro u
      have hlin : (∑ v : OMA.Mo126440.V m, if OMA.Mo126440.adj E u v = true then z v else 0) =
          c₁ * Az s₁ u + c₂ * Az s₂ u + c₃ * Az s₃ u := by
        simp only [Az, Finset.mul_sum]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun v _ => ?_)
        split_ifs
        · rfl
        · ring
      rw [hlin]
      have d12 := h_supp_Az (u := u) h12
      have d13 := h_supp_Az (u := u) h13
      have d23 := h_supp_Az (u := u) h23
      linear_combination (2 * c₁ * c₂) * d12 + (2 * c₁ * c₃) * d13 + (2 * c₂ * c₃) * d23
    simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h_z_bound : lam ^ 2 * ∑ v : OMA.Mo126440.V m, z v ^ 2 ≤
      ∑ u : OMA.Mo126440.V m, (∑ v : OMA.Mo126440.V m,
        if OMA.Mo126440.adj E u v = true then z v else 0) ^ 2 := by
    rw [h_z_sq, h_Az_sq]
    have b1 := OMA.Mo126440.nilli_ball_bound E h_out h_in s₁ hd k hk_ge1
    have b2 := OMA.Mo126440.nilli_ball_bound E h_out h_in s₂ hd k hk_ge1
    have b3 := OMA.Mo126440.nilli_ball_bound E h_out h_in s₃ hd k hk_ge1
    have h1 : lam ^ 2 * (c₁ ^ 2 * ∑ v, f₁ v ^ 2) ≤ c₁ ^ 2 * ∑ u, Az s₁ u ^ 2 := by
      calc lam ^ 2 * (c₁ ^ 2 * ∑ v, f₁ v ^ 2) = c₁ ^ 2 * (lam ^ 2 * ∑ v, f₁ v ^ 2) := by ring
        _ ≤ c₁ ^ 2 * ∑ u, Az s₁ u ^ 2 := mul_le_mul_of_nonneg_left b1 (sq_nonneg _)
    have h2 : lam ^ 2 * (c₂ ^ 2 * ∑ v, f₂ v ^ 2) ≤ c₂ ^ 2 * ∑ u, Az s₂ u ^ 2 := by
      calc lam ^ 2 * (c₂ ^ 2 * ∑ v, f₂ v ^ 2) = c₂ ^ 2 * (lam ^ 2 * ∑ v, f₂ v ^ 2) := by ring
        _ ≤ c₂ ^ 2 * ∑ u, Az s₂ u ^ 2 := mul_le_mul_of_nonneg_left b2 (sq_nonneg _)
    have h3 : lam ^ 2 * (c₃ ^ 2 * ∑ v, f₃ v ^ 2) ≤ c₃ ^ 2 * ∑ u, Az s₃ u ^ 2 := by
      calc lam ^ 2 * (c₃ ^ 2 * ∑ v, f₃ v ^ 2) = c₃ ^ 2 * (lam ^ 2 * ∑ v, f₃ v ^ 2) := by ring
        _ ≤ c₃ ^ 2 * ∑ u, Az s₃ u ^ 2 := mul_le_mul_of_nonneg_left b3 (sq_nonneg _)
    linarith
  let y : Fin m → ℝ := fun u => z (Sum.inl u)
  let x : Fin m → ℝ := fun v => z (Sum.inr v)
  have h_sum_z : ∑ v : OMA.Mo126440.V m, z v ^ 2 = (∑ u : Fin m, y u ^ 2) + (∑ v : Fin m, x v ^ 2) := by
    rw [Fintype.sum_sum_type]
  have h_sum_Az : ∑ u : OMA.Mo126440.V m, (∑ v : OMA.Mo126440.V m,
        if OMA.Mo126440.adj E u v = true then z v else 0) ^ 2 =
      (∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2) +
      (∑ v : Fin m, (∑ u : Fin m, if E u v then y u else 0) ^ 2) := by
    have hL : (∑ u : Fin m, (∑ v : OMA.Mo126440.V m,
          if OMA.Mo126440.adj E (Sum.inl u) v = true then z v else 0) ^ 2) =
        ∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2 := by
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Fintype.sum_sum_type]
      have h0 : (∑ u' : Fin m,
          if OMA.Mo126440.adj E (Sum.inl u) (Sum.inl u') = true then z (Sum.inl u') else 0) = 0 := by
        simp [OMA.Mo126440.adj]
      rw [h0, zero_add]
      rfl
    have hR : (∑ v : Fin m, (∑ u : OMA.Mo126440.V m,
          if OMA.Mo126440.adj E (Sum.inr v) u = true then z u else 0) ^ 2) =
        ∑ v : Fin m, (∑ u : Fin m, if E u v then y u else 0) ^ 2 := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Fintype.sum_sum_type]
      have h0 : (∑ v' : Fin m,
          if OMA.Mo126440.adj E (Sum.inr v) (Sum.inr v') = true then z (Sum.inr v') else 0) = 0 := by
        simp [OMA.Mo126440.adj]
      rw [h0, add_zero]
      rfl
    rw [Fintype.sum_sum_type, hL, hR]
  rw [h_sum_z, h_sum_Az, mul_add] at h_z_bound
  have h_bdd : BddAbove { r : ℝ | ∃ w : Fin m → ℝ,
      (∑ v : Fin m, w v = 0) ∧ w ≠ 0 ∧ r = OMA.S_mo_126440.rayleighQuotient E w } :=
    ⟨(d : ℝ), fun r ⟨w, _, _, hr⟩ => hr ▸ OMA.Mo126440.rayleighQuotient_le_deg E h_out h_in w⟩
  have h_finish : ∀ w : Fin m → ℝ, (∑ v : Fin m, w v = 0) → w ≠ 0 →
      lam ^ 2 * (∑ v : Fin m, w v ^ 2) ≤ (∑ u : Fin m, (∑ v : Fin m, if E u v then w v else 0) ^ 2) →
      2 * Real.sqrt ((d : ℝ) - 1) - ε ≤ OMA.S_mo_126440.spectralLambda E := by
    intro w hw_sum hw_ne hw_bound
    have hw_sq_pos : 0 < ∑ v : Fin m, w v ^ 2 := by
      rcases Function.ne_iff.mp hw_ne with ⟨v₀, hv₀⟩
      calc 0 < w v₀ ^ 2 := sq_pos_of_ne_zero hv₀
        _ ≤ ∑ v : Fin m, w v ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ v₀)
    have hw_sqrt_pos : 0 < Real.sqrt (∑ v : Fin m, w v ^ 2) := Real.sqrt_pos.mpr hw_sq_pos
    have h_ray : lam ≤ OMA.S_mo_126440.rayleighQuotient E w := by
      unfold OMA.S_mo_126440.rayleighQuotient
      rw [le_div_iff₀ hw_sqrt_pos]
      calc lam * Real.sqrt (∑ v : Fin m, w v ^ 2)
          = Real.sqrt (lam ^ 2) * Real.sqrt (∑ v : Fin m, w v ^ 2) := by
            rw [Real.sqrt_sq h_lam_pos.le]
        _ = Real.sqrt (lam ^ 2 * ∑ v : Fin m, w v ^ 2) := (Real.sqrt_mul (sq_nonneg _) _).symm
        _ ≤ Real.sqrt (∑ u : Fin m, (∑ v : Fin m, if E u v then w v else 0) ^ 2) :=
            Real.sqrt_le_sqrt hw_bound
    exact le_trans h_lam_ge (le_trans h_ray (le_csSup h_bdd ⟨w, hw_sum, hw_ne, rfl⟩))
  by_cases hx_good : x ≠ 0 ∧ lam ^ 2 * (∑ v : Fin m, x v ^ 2) ≤
      ∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2
  · exact h_finish x hzR hx_good.1 hx_good.2
  · have hy_bound : lam ^ 2 * (∑ u : Fin m, y u ^ 2) ≤
        ∑ v : Fin m, (∑ u : Fin m, if E u v then y u else 0) ^ 2 := by
      by_cases hx0 : x = 0
      · have hx_sum0 : ∑ v : Fin m, x v ^ 2 = 0 := by simp [hx0]
        have hAx_sum0 : ∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2 = 0 := by
          simp [hx0]
        rw [hx_sum0, hAx_sum0, mul_zero, add_zero, zero_add] at h_z_bound
        exact h_z_bound
      · have hlt : ∑ u : Fin m, (∑ v : Fin m, if E u v then x v else 0) ^ 2 <
            lam ^ 2 * (∑ v : Fin m, x v ^ 2) := by
          by_contra hle
          exact hx_good ⟨hx0, not_lt.mp hle⟩
        linarith
    have hy_ne : y ≠ 0 := by
      intro hy0
      apply hz_ne
      ext v
      cases v with
      | inl u => exact congrFun hy0 u
      | inr v =>
        by_contra hxv
        have hx0 : x ≠ 0 := fun h => hxv (congrFun h v)
        have hsum_y0 : ∑ u : Fin m, y u ^ 2 = 0 := by simp [hy0]
        have hsum_Ay0 : ∑ v : Fin m, (∑ u : Fin m, if E u v then y u else 0) ^ 2 = 0 := by
          simp [hy0]
        rw [hsum_y0, hsum_Ay0, mul_zero, zero_add, add_zero] at h_z_bound
        exact hx_good ⟨hx0, h_z_bound⟩
    let x' : Fin m → ℝ := fun v => ∑ u : Fin m, if E u v then y u else 0
    have hx'_sum : ∑ v : Fin m, x' v = 0 := by
      calc ∑ v : Fin m, (∑ u : Fin m, if E u v then y u else 0)
          = ∑ u : Fin m, ∑ v : Fin m, if E u v then y u else 0 := Finset.sum_comm
        _ = ∑ u : Fin m, (∑ v : Fin m, if E u v then (1 : ℝ) else 0) * y u := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            cases E u v <;> simp
        _ = ∑ u : Fin m, (d : ℝ) * y u := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            have h_sum_u : (∑ v : Fin m, if E u v then (1 : ℝ) else 0) = (d : ℝ) := by
              have h_nat := congrArg (Nat.cast (R := ℝ)) (h_out u)
              push_cast at h_nat
              convert h_nat using 1
            rw [h_sum_u]
        _ = (d : ℝ) * ∑ u : Fin m, y u := (Finset.mul_sum _ _ _).symm
        _ = 0 := by rw [hzL, mul_zero]
    have hy_sq_pos : 0 < ∑ u : Fin m, y u ^ 2 := by
      rcases Function.ne_iff.mp hy_ne with ⟨u₀, hu₀⟩
      calc 0 < y u₀ ^ 2 := sq_pos_of_ne_zero hu₀
        _ ≤ ∑ u : Fin m, y u ^ 2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ u₀)
    have hx'_sq_pos : 0 < ∑ v : Fin m, x' v ^ 2 := by
      have : 0 < lam ^ 2 * ∑ u : Fin m, y u ^ 2 := mul_pos (sq_pos_of_pos h_lam_pos) hy_sq_pos
      exact lt_of_lt_of_le this hy_bound
    have hx'_ne : x' ≠ 0 := by
      intro h0
      rw [h0] at hx'_sq_pos
      simp at hx'_sq_pos
    have h_inner_eq : ∑ v : Fin m, x' v ^ 2 =
        ∑ u : Fin m, y u * (∑ v : Fin m, if E u v then x' v else 0) := by
      calc ∑ v : Fin m, x' v ^ 2
          = ∑ v : Fin m, x' v * (∑ u : Fin m, if E u v then y u else 0) := by
            refine Finset.sum_congr rfl (fun v _ => by ring)
        _ = ∑ v : Fin m, ∑ u : Fin m, if E u v then y u * x' v else 0 := by
            refine Finset.sum_congr rfl (fun v _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun u _ => by split_ifs <;> ring)
        _ = ∑ u : Fin m, ∑ v : Fin m, if E u v then y u * x' v else 0 := Finset.sum_comm
        _ = ∑ u : Fin m, y u * (∑ v : Fin m, if E u v then x' v else 0) := by
            refine Finset.sum_congr rfl (fun u _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => by split_ifs <;> ring)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m)) y
      (fun u => ∑ v : Fin m, if E u v then x' v else 0)
    rw [← h_inner_eq] at hcs
    have hx'_bound : lam ^ 2 * (∑ v : Fin m, x' v ^ 2) ≤
        ∑ u : Fin m, (∑ v : Fin m, if E u v then x' v else 0) ^ 2 := by
      have h_mul : (∑ u : Fin m, y u ^ 2) * (lam ^ 2 * (∑ v : Fin m, x' v ^ 2)) ≤
          (∑ u : Fin m, y u ^ 2) * (∑ u : Fin m, (∑ v : Fin m, if E u v then x' v else 0) ^ 2) := by
        calc (∑ u : Fin m, y u ^ 2) * (lam ^ 2 * (∑ v : Fin m, x' v ^ 2))
            = (lam ^ 2 * (∑ u : Fin m, y u ^ 2)) * (∑ v : Fin m, x' v ^ 2) := by ring
          _ ≤ (∑ v : Fin m, x' v ^ 2) * (∑ v : Fin m, x' v ^ 2) :=
              mul_le_mul_of_nonneg_right hy_bound hx'_sq_pos.le
          _ = (∑ v : Fin m, x' v ^ 2) ^ 2 := by ring
          _ ≤ (∑ u : Fin m, y u ^ 2) * (∑ u : Fin m, (∑ v : Fin m, if E u v then x' v else 0) ^ 2) := hcs
      exact le_of_mul_le_mul_left h_mul hy_sq_pos
    exact h_finish x' hx'_sum hx'_ne hx'_bound
