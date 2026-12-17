import OMAStatements.S_mo_500410

open OMA.S_mo_500410
open Set Filter Metric

namespace OMA.P_mo_500410

variable {X : Type} [MetricSpace X]

lemma end_eq {e : Set X → Set X} (he : IsEnd e) {K : Set X}
    (hK : IsCompact K) {x : X} (hx : x ∈ e K) :
    e K = connectedComponentIn Kᶜ x := by
  obtain ⟨y, hy, h⟩ := he.1 K hK
  rw [h] at hx
  exact h.trans (connectedComponentIn_eq hx)

lemma end_sub {e : Set X → Set X} (he : IsEnd e) {K : Set X}
    (hK : IsCompact K) : e K ⊆ Kᶜ := by
  obtain ⟨x, hx, h⟩ := he.1 K hK
  rw [h]
  exact connectedComponentIn_subset _ _

lemma ray_end (r : ℝ → X) (hr : IsProperRay r) :
    ∃ e : Set X → Set X, IsEnd e ∧ Represents r e := by
  classical
  have h : ∀ K : Set X, ∃ C : Set X, IsCompact K →
      (∃ x ∈ Kᶜ, C = connectedComponentIn Kᶜ x) ∧
      (∃ T : ℝ, ∀ t ≥ T, r t ∈ C) := by
    intro K
    by_cases hK : IsCompact K
    · obtain ⟨T, hT⟩ := eventually_atTop.1 (hr.2 hK.compl_mem_cocompact)
      let U := max T 0
      have hU : r '' Ici U ⊆ Kᶜ := by
        rintro y ⟨t, ht, rfl⟩
        exact hT t (le_trans (le_max_left _ _) ht)
      have hp : IsPreconnected (r '' Ici U) :=
        isPreconnected_Ici.image r (hr.1.mono (Ici_subset_Ici.2 (le_max_right _ _)))
      have hm : r U ∈ r '' Ici U := mem_image_of_mem _ (by simp : U ∈ Ici U)
      refine ⟨connectedComponentIn Kᶜ (r U), fun _ => ⟨⟨r U, hU hm, rfl⟩, U, ?_⟩⟩
      intro t ht
      exact hp.subset_connectedComponentIn hm hU (mem_image_of_mem _ ht)
    · exact ⟨∅, fun hc => (hK hc).elim⟩
  choose e he using h
  refine ⟨e, ⟨fun K hK => (he K hK).1, ?_⟩, fun K hK => (he K hK).2⟩
  intro K L hK hL hKL
  obtain ⟨T, hT⟩ := (he K hK).2
  obtain ⟨U, hU⟩ := (he L hL).2
  have h₁ := hT (max T U) (le_max_left _ _)
  have h₂ := hU (max T U) (le_max_right _ _)
  obtain ⟨x, hx, hx'⟩ := (he K hK).1
  obtain ⟨y, hy, hy'⟩ := (he L hL).1
  rw [hx'] at h₁ ⊢
  rw [hy'] at h₂ ⊢
  rw [connectedComponentIn_eq h₁, connectedComponentIn_eq h₂]
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (connectedComponentIn_subset _ _ h₂))
    ((connectedComponentIn_subset _ _).trans (compl_subset_compl.mpr hKL))

lemma end_ray [ProperSpace X] [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (e : Set X → Set X) (he : IsEnd e) :
    ∃ r : ℝ → X, IsProperRay r ∧ Represents r e := by
  classical
  let z : X := Classical.choice (inferInstance : Nonempty X)
  let B (n : ℕ) := closedBall z (n : ℝ)
  have hc (n : ℕ) : IsCompact (B n) := isCompact_closedBall _ _
  have hm {n m : ℕ} (h : n ≤ m) : e (B m) ⊆ e (B n) :=
    he.2 _ _ (hc _) (hc _) (closedBall_subset_closedBall (by exact_mod_cast h))
  have hn (n : ℕ) : ∃ x, x ∈ e (B n) := by
    obtain ⟨x, hx, h⟩ := he.1 _ (hc n)
    exact ⟨x, h ▸ mem_connectedComponentIn hx⟩
  choose x hx using hn
  have hj (n : ℕ) : JoinedIn (e (B n)) (x n) (x (n + 1)) := by
    obtain ⟨y, hy, h⟩ := he.1 _ (hc n)
    have ho : IsOpen (e (B n)) := by
      rw [h]
      exact (hc n).isClosed.isOpen_compl.connectedComponentIn
    have hi : IsConnected (e (B n)) := by
      rw [h]
      exact isConnected_connectedComponentIn_iff.mpr hy
    exact (ho.isConnected_iff_isPathConnected.mp hi).joinedIn _ (hx n) _
      (hm (Nat.le_succ n) (hx (n + 1)))
  let p (n : ℕ) := (hj n).somePath
  let r (t : ℝ) := (p ⌊t⌋₊).extend (t - (⌊t⌋₊ : ℝ))
  have hrmem (t : ℝ) : r t ∈ e (B ⌊t⌋₊) := by
    have hh : r t ∈ range (p ⌊t⌋₊).extend := mem_range_self _
    rw [Path.extend_range] at hh
    obtain ⟨u, hu⟩ := hh
    rw [← hu]
    exact (hj _).somePath_mem u
  have hrep : Represents r e := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall z
    obtain ⟨N : ℕ, hN⟩ := exists_nat_ge R
    refine ⟨N, fun t ht => he.2 K (B N) hK (hc N)
      (hR.trans (closedBall_subset_closedBall hN)) (hm (Nat.le_floor ht) (hrmem t))⟩
  refine ⟨r, ⟨?_, ?_⟩, hrep⟩
  · let S (n : ℕ) := Icc (n : ℝ) (n + 1)
    have hS : (⋃ n, S n) = Ici 0 := by
      ext t
      simp only [mem_iUnion, mem_Ici]
      constructor
      · rintro ⟨n, hn⟩
        exact (Nat.cast_nonneg n).trans hn.1
      · intro ht
        exact ⟨⌊t⌋₊, Nat.floor_le ht, (Nat.lt_floor_add_one t).le⟩
    have hfin : LocallyFinite S := by
      intro t
      obtain ⟨N : ℕ, hN⟩ := exists_nat_ge (t + 1)
      refine ⟨Iio (t+1), Iio_mem_nhds (by linarith), (finite_Iic N).subset ?_⟩
      rintro n ⟨u, hu, hu'⟩
      exact_mod_cast (show (n : ℝ) ≤ N from hu.1.trans (hu'.le.trans hN))
    rw [← hS]
    apply hfin.continuousOn_iUnion (fun _ => isClosed_Icc)
    intro n
    apply (((p n).continuous_extend.comp (continuous_id.sub continuous_const)).continuousOn).congr
    intro t ht
    change (p ⌊t⌋₊).extend (t - (⌊t⌋₊ : ℝ)) = (p n).extend (t - n)
    by_cases h : t = (n : ℝ) + 1
    · have hh : ⌊t⌋₊ = n+1 := by rw [h, ← Nat.cast_succ, Nat.floor_natCast]
      calc
        _ = (p (n+1)).extend (t - ((n+1 : ℕ) : ℝ)) :=
          congrArg (fun k : ℕ => (p k).extend (t - (k : ℝ))) hh
        _ = _ := by
          rw [h, Nat.cast_succ, sub_self, Path.extend_zero,
            show (n : ℝ) + 1 - n = 1 by ring, Path.extend_one]
    · have hlt : t < (n : ℝ) + 1 := lt_of_le_of_ne ht.2 h
      have hh : ⌊t⌋₊ = n := by
        apply le_antisymm _ (Nat.le_floor ht.1)
        have : ⌊t⌋₊ < n+1 := (Nat.floor_lt (le_trans (Nat.cast_nonneg n) ht.1)).2 (by simpa using hlt)
        omega
      exact congrArg (fun k : ℕ => (p k).extend (t - (k : ℝ))) hh
  · intro s hs
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp hs
    obtain ⟨T, hT⟩ := hrep K hK
    exact eventually_atTop.2 ⟨T, fun t ht => hKs (end_sub he hK (hT t ht))⟩

end OMA.P_mo_500410

open OMA.P_mo_500410

theorem OMA.solution : type_of% @OMA.S_mo_500410.main := by
  intro X _ _ _ _
  refine ⟨ray_end, end_ray, ?_, ?_⟩
  · intro r r' e hr hr' he hrep
    constructor
    · intro h K hK
      obtain ⟨T, hT⟩ := hrep K hK
      obtain ⟨U, hU⟩ := h K hK
      refine ⟨max T U, fun s hs t ht => ?_⟩
      rw [← end_eq he hK (hU t ((le_max_right _ _).trans ht))]
      exact hT s ((le_max_left _ _).trans hs)
    · intro h K hK
      obtain ⟨T, hT⟩ := hrep K hK
      obtain ⟨U, hU⟩ := h K hK
      refine ⟨max T U, fun t ht => ?_⟩
      have hh := hU t ((le_max_right _ _).trans ht) t ((le_max_right _ _).trans ht)
      rw [end_eq he hK (hT t ((le_max_left _ _).trans ht)), ← connectedComponentIn_eq hh]
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨_, hh⟩)
  · intro r e e' he he' h h' K hK
    obtain ⟨T, hT⟩ := h K hK
    obtain ⟨U, hU⟩ := h' K hK
    rw [end_eq he hK (hT (max T U) (le_max_left _ _)),
      end_eq he' hK (hU (max T U) (le_max_right _ _))]
