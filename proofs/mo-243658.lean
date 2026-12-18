import OMAStatements.S_mo_243658
import Mathlib

-- Problem: mo-243658
-- Upstream: https://mathoverflow.net/questions/243658
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux243658

variable {G : Type} [Group G] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem list_move (π : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (c : ℝ) (l : List G)
    (h : ∀ g ∈ l, ‖π g v - v‖ ≤ c) : ‖π l.prod v - v‖ ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have h1 := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    have h2 := h a List.mem_cons_self
    have e : π (a :: t).prod v - v = π a (π t.prod v - v) + (π a v - v) := by
      simp [map_mul, map_sub]
    rw [e]
    calc ‖π a (π t.prod v - v) + (π a v - v)‖ ≤ ‖π a (π t.prod v - v)‖ + ‖π a v - v‖ :=
          norm_add_le _ _
      _ = ‖π t.prod v - v‖ + ‖π a v - v‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ t.length * c + c := add_le_add h1 h2
      _ = ((a :: t).length : ℝ) * c := by simp; ring

theorem avg_fixed [Fintype G] (π : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (k : G) :
    π k (((Fintype.card G : ℂ)⁻¹) • ∑ g : G, π g v) = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, π g v := by
  rw [map_smul, map_sum]
  congr 1
  have : ∀ g : G, π k (π g v) = π (k * g) v := fun g => by simp [map_mul]
  simp_rw [this]
  exact Fintype.sum_equiv (Equiv.mulLeft k) _ _ (fun g => rfl)

theorem avg_dist [Fintype G] (π : G →* (V ≃ₗᵢ[ℂ] V)) (v : V) (c : ℝ)
    (h : ∀ g : G, ‖π g v - v‖ ≤ c) :
    ‖v - ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, π g v‖ ≤ c := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have e : v - ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, π g v
      = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (v - π g v) := by
    rw [Finset.sum_sub_distrib, smul_sub]
    simp [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc]
  rw [e, norm_smul, norm_inv, Complex.norm_natCast]
  have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rw [inv_mul_le_iff₀ hpos]
  calc ‖∑ g : G, (v - π g v)‖ ≤ ∑ g : G, ‖v - π g v‖ := norm_sum_le _ _
    _ ≤ ∑ _g : G, c := Finset.sum_le_sum (fun g _ => by rw [norm_sub_rev]; exact h g)
    _ = Fintype.card G * c := by simp [Finset.sum_const, Finset.card_univ]

end OMA.Aux243658

open OMA.Aux243658 in
theorem OMA.solution : type_of% @OMA.S_mo_243658.main := by
  intro G _ _ n hn H S ε hε hK hprod V _ _ π v
  have := Fintype.ofFinite G
  refine ⟨((Fintype.card G : ℂ)⁻¹) • ∑ g : G, π g v, avg_fixed π v, ?_⟩
  intro δ hδ
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- each element of H i moves v by at most 2 δ / ε
  have hH : ∀ i (x : H i), ‖π (x : G) v - v‖ ≤ 2 * δ / ε := by
    intro i x
    obtain ⟨w, hw, hw2⟩ := hK i V (π.comp (H i).subtype) v
    have h1 : ε * ‖v - w‖ ≤ δ := by
      apply hw2
      intro s hs
      exact hδ _ (Set.mem_iUnion.2 ⟨i, s, hs, rfl⟩)
    have h2 : ‖v - w‖ ≤ δ / ε := by
      rw [le_div_iff₀ hε]; linarith
    have hwx : π (x : G) w = w := hw x
    have e : π (x : G) v - v = π (x : G) (v - w) + (w - v) := by
      rw [map_sub, hwx]; abel
    rw [e]
    calc ‖π (x : G) (v - w) + (w - v)‖ ≤ ‖π (x : G) (v - w)‖ + ‖w - v‖ := norm_add_le _ _
      _ = ‖v - w‖ + ‖v - w‖ := by rw [LinearIsometryEquiv.norm_map, norm_sub_rev w v]
      _ ≤ 2 * δ / ε := by linarith [h2, show 2 * δ / ε = δ / ε + δ / ε by ring]
  have hG : ∀ g : G, ‖π g v - v‖ ≤ n * (2 * δ / ε) := by
    intro g
    obtain ⟨h, rfl⟩ := hprod g
    have := list_move π v (2 * δ / ε) (List.ofFn fun i => (h i : G)) (by
      intro g hg
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hg
      exact hH i (h i))
    simpa using this
  have := avg_dist π v _ hG
  calc ε / (2 * n) * ‖v - ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, π g v‖
      ≤ ε / (2 * n) * (n * (2 * δ / ε)) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = δ := by field_simp
