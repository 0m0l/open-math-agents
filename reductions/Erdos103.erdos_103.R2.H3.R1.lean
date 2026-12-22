import OMAReductions.R_Erdos103_erdos_103_R2

/-!
# Unit contacts at a strict increase of the optimal packing diameter

Pin the endpoints of all diameter pairs. If a nonempty set of the remaining points
has at most twice as many incident unit pairs as points, the linearized unit
constraints admit a nonzero velocity. Along its straight-line motion the unit
distances cannot decrease, and every pinned diameter pair stays fixed.
-/

-- Credit: @William7743
namespace OMA.R_Erdos103_erdos_103_R2_H3_R1

open Erdos103 EuclideanGeometry Finset Filter
open scoped Classical Topology

theorem exists_ne_zero_nonneg_of_card_le
    {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    (L : (ι → EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (κ → ℝ))
    (hcard : Fintype.card κ ≤ 2 * Fintype.card ι) :
    ∃ w, w ≠ 0 ∧ ∀ k, 0 ≤ L w k := by
  classical
  by_cases hL : Function.Injective L
  · have hdom : Module.finrank ℝ (ι → EuclideanSpace ℝ (Fin 2)) =
        2 * Fintype.card ι := by
      rw [Module.finrank_pi_fintype]
      simp [finrank_euclideanSpace, Nat.mul_comm]
    have hcod := Module.finrank_pi (ι := κ) ℝ
    have hle := LinearMap.finrank_le_finrank_of_injective hL
    rw [hdom, hcod] at hle
    have heq := le_antisymm hle hcard
    have hsurj : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (hdom.trans (heq.trans hcod.symm))).mp hL
    have hpos : 0 < Fintype.card κ := heq ▸ Nat.mul_pos (by decide) Fintype.card_pos
    obtain ⟨k⟩ := Fintype.card_pos_iff.mp hpos
    obtain ⟨w, hw⟩ := hsurj (fun _ => 1)
    refine ⟨w, ?_, fun j => by rw [hw]; exact zero_le_one⟩
    rintro rfl
    have hk := congrFun hw k
    simp at hk
  · unfold Function.Injective at hL
    push Not at hL
    obtain ⟨x, y, hxy, hne⟩ := hL
    refine ⟨x - y, sub_ne_zero.mpr hne, fun k => ?_⟩
    rw [map_sub, hxy, sub_self]
    exact le_refl _

/-- A nonempty set of unpinned points incident to at most two unit contacts per
point on average. Each contact may be represented in either orientation. -/
private def SparsePatch (A : Finset ℝ²) : Prop :=
  ∃ S : Finset ℝ², S.Nonempty ∧ S ⊆ A ∧ (∃ y ∈ A, y ∉ S) ∧
    (∀ x ∈ S, ∀ y ∈ A, dist x y < Metric.diam (A : Set ℝ²)) ∧
    ∃ E : Finset (ℝ² × ℝ²), E.card ≤ 2 * S.card ∧
      ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → x ∈ S ∨ y ∈ S →
        (x,y) ∈ E ∨ (y,x) ∈ E

private noncomputable def vertexValue (S : Finset ℝ²) (x : ℝ²) :
    (S → ℝ²) →ₗ[ℝ] ℝ² :=
  if hx : x ∈ S then LinearMap.proj (⟨x,hx⟩ : S) else 0

private noncomputable def contactMap (S : Finset ℝ²) (E : Finset (ℝ² × ℝ²)) :
    (S → ℝ²) →ₗ[ℝ] (E → ℝ) where
  toFun w e := inner ℝ (e.val.1 - e.val.2)
    (vertexValue S e.val.1 w - vertexValue S e.val.2 w)
  map_add' u v := by
    ext e
    simp only [map_add, Pi.add_apply]
    rw [add_sub_add_comm, inner_add_right]
  map_smul' c u := by
    ext e
    simp [← smul_sub, inner_smul_right]

theorem patch_velocity {A : Finset ℝ²} (h : SparsePatch A) :
    ∃ v : ℝ² → ℝ²,
      (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (x-y) (v x-v y)) ∧
      (∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) → v x = v y) ∧
      ∃ x ∈ A, ∃ y ∈ A, v x ≠ v y := by
  obtain ⟨S, hS, hSA, ⟨z, hz, hzS⟩, hdiam, E, hc, hcover⟩ := h
  let _ : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  obtain ⟨w, hw, hcone⟩ := exists_ne_zero_nonneg_of_card_le (contactMap S E) (by simpa using hc)
  let v (x : ℝ²) := vertexValue S x w
  have hout (x : ℝ²) (hx : x ∉ S) : v x = 0 := by simp [v, vertexValue, hx]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro x hx y hy hu
    by_cases hs : x ∈ S ∨ y ∈ S
    · rcases hcover x hx y hy hu hs with he | he
      · exact hcone ⟨(x,y),he⟩
      · have hv := hcone ⟨(y,x),he⟩
        change 0 ≤ inner ℝ (y-x) (v y-v x) at hv
        rwa [← neg_sub x y, ← neg_sub (v x) (v y), inner_neg_neg] at hv
    · rw [hout x (fun h => hs (Or.inl h)), hout y (fun h => hs (Or.inr h))]
      simp
  · intro x hx y hy hd
    have hxS : x ∉ S := fun h => (hdiam x h y hy).ne hd
    have hyS : y ∉ S := fun h => (hdiam y h x hx).ne ((dist_comm y x).trans hd)
    rw [hout x hxS, hout y hyS]
  · obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! hall
      exact hw (funext hall)
    refine ⟨i, hSA i.property, z, hz, ?_⟩
    rw [hout z hzS]
    simpa [v, vertexValue, i.property] using hi

/-- A feasible velocity with unequal values produces arbitrarily many minimiser classes. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Finset ℝ²), IsMinimiser n A → ∀ v : ℝ² → ℝ²,
    (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (x-y) (v x-v y)) →
    (∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) → v x = v y) →
    (∃ x ∈ A, ∃ y ∈ A, v x ≠ v y) → ∀ m : ℕ, (m : ℕ∞) ≤ h n

/-- The remaining strict jumps have more than two incident unit edges per free point
in every nonempty patch of every minimiser, counting each incident edge only once. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsMinimiser n A →
    (∀ B ∈ separatedSets (n + 1), Metric.diam (A : Set ℝ²) < Metric.diam (B : Set ℝ²)) →
    (∀ C : Finset ℝ², IsMinimiser n C →
      ∀ S : Finset ℝ², S.Nonempty → S ⊆ C → (∃ y ∈ C, y ∉ S) →
      (∀ x ∈ S, ∀ y ∈ C, dist x y < Metric.diam (C : Set ℝ²)) →
      ∀ E : Finset (ℝ² × ℝ²),
        (∀ x ∈ C, ∀ y ∈ C, dist x y = 1 → x ∈ S ∨ y ∈ S →
          (x,y) ∈ E ∨ (y,x) ∈ E) → 2 * S.card < E.card) → (m : ℕ∞) ≤ h n

theorem main : H1 → H2 → OMA.R_Erdos103_erdos_103_R2.H3 := by
  intro hmotion hremaining m
  filter_upwards [hremaining m] with n hn
  intro A hA hjump
  by_cases hpin : ∀ C : Finset ℝ², IsMinimiser n C → ¬ SparsePatch C
  · apply hn A hA hjump
    intro C hC S hS hsub hout hdiam E hcover
    by_contra! hsize
    exact hpin C hC ⟨S, hS, hsub, hout, hdiam, E, hsize, hcover⟩
  · push Not at hpin
    obtain ⟨C, hC, hs⟩ := hpin
    obtain ⟨v, hu, hd, hv⟩ := patch_velocity hs
    exact hmotion n C hC v hu hd hv m

end OMA.R_Erdos103_erdos_103_R2_H3_R1
