import OMAStatements.S_mo_250387
import Mathlib

open OMA.S_mo_250387 in
theorem OMA.solution : type_of% @OMA.S_mo_250387.main := by
  intro K _ G
  constructor
  · rintro ⟨Γ, _, v, hv⟩
    have key : ∀ x : K, InM G x ↔ v x < 1 := by
      intro x
      constructor
      · intro hx
        by_contra hlt
        rw [not_lt] at hlt
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at hlt
        rcases hlt.eq_or_lt with h1 | h1
        · have hG : (-(Units.mk0 x hx0)⁻¹) ∈ G := by
            rw [hv]
            simp [Valuation.map_neg, ← h1]
          obtain ⟨h, _, hh⟩ := hx _ hG
          have h0 : (h : K) = 0 := by
            rw [hh]
            simp [hx0]
          exact h.ne_zero h0
        · obtain ⟨h, hhG, hh⟩ := hx 1 (one_mem G)
          have h2 : v (h : K) = 1 := (hv h).1 hhG
          rw [hh] at h2
          simp only [Units.val_one, mul_one] at h2
          have h3 : v (1 + x) = v x :=
            Valuation.map_add_eq_of_lt_right v (by rw [Valuation.map_one]; exact h1)
          rw [h3] at h2
          exact absurd h2 (ne_of_gt h1)
      · intro hx g hg
        have hg1 : v (g : K) = 1 := (hv g).1 hg
        have h1 : v (x * g) < 1 := by
          rw [map_mul, hg1, mul_one]
          exact hx
        have h2 : v (1 + x * g) = 1 := Valuation.map_one_add_of_lt v h1
        have hne : (1 + x * (g : K)) ≠ 0 := by
          intro h0
          rw [h0] at h2
          simp at h2
        exact ⟨Units.mk0 _ hne, (hv _).2 (by simpa using h2), rfl⟩
    refine ⟨?_, ?_⟩
    · intro x
      rcases lt_trichotomy (v (x : K)) 1 with h | h | h
      · right; left
        exact (key _).2 h
      · left
        exact (hv x).2 h
      · right; right
        rw [key, map_inv₀]
        exact inv_lt_one_of_one_lt₀ h
    · intro x y hx hy
      rw [key] at hx hy ⊢
      exact Valuation.map_add_lt v hx hy
  · rintro ⟨ha, hb⟩
    have negone : (-1 : Kˣ) ∈ G := by
      rcases ha (-1) with h | h | h
      · exact h
      · obtain ⟨u, _, hu⟩ := h 1 (one_mem G)
        exfalso
        apply u.ne_zero
        rw [hu]
        simp
      · obtain ⟨u, _, hu⟩ := h 1 (one_mem G)
        exfalso
        apply u.ne_zero
        rw [hu]
        simp [inv_neg]
    have Mneg : ∀ x, InM G x → InM G (-x) := by
      intro x hx g hg
      obtain ⟨u, hu, e⟩ := hx (-g) (by simpa using mul_mem negone hg)
      exact ⟨u, hu, by rw [e]; simp⟩
    have GM : ∀ (u : Kˣ), u ∈ G → ∀ x, InM G x → InM G (u * x) := by
      intro u hu x hx g hg
      obtain ⟨w, hw, e⟩ := hx (u * g) (mul_mem hu hg)
      exact ⟨w, hw, by rw [e]; push_cast; ring⟩
    have Mzero : InM G 0 := fun g hg => ⟨1, one_mem G, by simp⟩
    have GaddM : ∀ (u : Kˣ), u ∈ G → ∀ x, InM G x → ∃ w ∈ G, (w : K) = u + x := by
      intro u hu x hx
      obtain ⟨w, hw, e⟩ := hx u⁻¹ (inv_mem hu)
      refine ⟨u * w, mul_mem hu hw, ?_⟩
      push_cast
      rw [e]
      have : (u : K) ≠ 0 := u.ne_zero
      simp only [Units.val_inv_eq_inv_val]
      field_simp
    have GaddG : ∀ (u w : Kˣ), u ∈ G → w ∈ G →
        InM G ((u : K) + w) ∨ ∃ z ∈ G, (z : K) = u + w := by
      intro u w hu hw
      by_cases h0 : (u : K) + w = 0
      · left
        rw [h0]
        exact Mzero
      · rcases ha (Units.mk0 _ h0) with h | h | h
        · right
          exact ⟨_, h, rfl⟩
        · left
          exact h
        · right
          simp only [Units.val_mk0] at h
          obtain ⟨t, ht, e⟩ := h (-w) (by simpa using mul_mem negone hw)
          refine ⟨u * t⁻¹, mul_mem hu (inv_mem ht), ?_⟩
          push_cast
          rw [eq_comm, eq_mul_inv_iff_mul_eq₀ t.ne_zero, e]
          push_cast
          field_simp
          ring
    have MM : ∀ x y, InM G x → InM G y → InM G (x * y) := by
      intro x y hx hy
      obtain ⟨u, hu, e⟩ := hx 1 (one_mem G)
      have h1 := hb _ _ (GM u hu y hy) (Mneg y hy)
      have e2 : (u : K) * y + -y = x * y := by
        rw [e]
        simp
        ring
      rwa [e2] at h1
    let R : Subring K :=
      { carrier := {x | InM G x ∨ ∃ u ∈ G, (u : K) = x}
        mul_mem' := by
          rintro x y (hx | ⟨u, hu, rfl⟩) (hy | ⟨w, hw, rfl⟩)
          · exact Or.inl (MM x y hx hy)
          · left
            rw [mul_comm]
            exact GM w hw x hx
          · exact Or.inl (GM u hu y hy)
          · exact Or.inr ⟨u * w, mul_mem hu hw, by push_cast; rfl⟩
        one_mem' := Or.inr ⟨1, one_mem G, rfl⟩
        add_mem' := by
          rintro x y (hx | ⟨u, hu, rfl⟩) (hy | ⟨w, hw, rfl⟩)
          · exact Or.inl (hb x y hx hy)
          · right
            rw [add_comm]
            exact GaddM w hw x hx
          · exact Or.inr (GaddM u hu y hy)
          · exact GaddG u w hu hw
        zero_mem' := Or.inl Mzero
        neg_mem' := by
          rintro x (hx | ⟨u, hu, rfl⟩)
          · exact Or.inl (Mneg x hx)
          · exact Or.inr ⟨-1 * u, mul_mem negone hu, by simp⟩ }
    have hR : ∀ x : K, x ∈ R ∨ x⁻¹ ∈ R := by
      intro x
      by_cases hx : x = 0
      · left
        rw [hx]
        exact Or.inl Mzero
      · rcases ha (Units.mk0 x hx) with h | h | h
        · exact Or.inl (Or.inr ⟨_, h, rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
    let A : ValuationSubring K := ValuationSubring.ofSubring R hR
    refine ⟨A.ValueGroup, inferInstance, A.valuation, ?_⟩
    intro x
    constructor
    · intro hx
      have h1 : A.valuation (x : K) ≤ 1 :=
        (A.valuation_le_one_iff _).2 (Or.inr ⟨x, hx, rfl⟩)
      have h2 : A.valuation ((x⁻¹ : Kˣ) : K) ≤ 1 :=
        (A.valuation_le_one_iff _).2 (Or.inr ⟨x⁻¹, inv_mem hx, rfl⟩)
      refine le_antisymm h1 ?_
      calc (1 : A.ValueGroup) = A.valuation (x : K) * A.valuation ((x⁻¹ : Kˣ) : K) := by
            rw [← map_mul]
            simp
        _ ≤ A.valuation (x : K) * 1 := mul_le_mul' le_rfl h2
        _ = A.valuation (x : K) := mul_one _
    · intro hx
      have h1 : (x : K) ∈ R := (A.valuation_le_one_iff _).1 (le_of_eq hx)
      have h2 : ((x : K)⁻¹) ∈ R := by
        refine (A.valuation_le_one_iff _).1 ?_
        rw [map_inv₀, hx, inv_one]
      rcases h1 with h1 | ⟨u, hu, e⟩
      · rcases h2 with h2 | ⟨w, hw, e⟩
        · obtain ⟨a, ha', ea⟩ := h1 1 (one_mem G)
          obtain ⟨b, hb', eb⟩ := h2 1 (one_mem G)
          have hxab : x = a * b⁻¹ := by
            apply Units.ext
            push_cast
            rw [eq_mul_inv_iff_mul_eq₀ b.ne_zero, ea, eb]
            have : (x : K) ≠ 0 := x.ne_zero
            push_cast
            field_simp
            ring
          rw [hxab]
          exact mul_mem ha' (inv_mem hb')
        · have hxw : x = w⁻¹ := by
            apply Units.ext
            push_cast
            rw [e, inv_inv]
          rw [hxw]
          exact inv_mem hw
      · have : u = x := Units.ext e
        rwa [← this]
