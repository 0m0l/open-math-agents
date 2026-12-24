import OMAStatements.S_mo_448401
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448401.main := by
  intro G _ e he
  rintro ⟨H₁, H₂, ⟨s, hsH, hsid⟩, ⟨r, hrH, hrid⟩, h1, h12, h2⟩
  -- coordinates of the identity
  have e_one : e 1 = (0, 0, 0) := by
    have h := he 1 1
    rw [mul_one] at h
    have ha : (e 1).1 = (e 1).1 + (e 1).1 := congrArg Prod.fst h
    have hb : (e 1).2.1 = (e 1).2.1 + (e 1).2.1 := congrArg (fun p => p.2.1) h
    have hc : (e 1).2.2 = (e 1).2.2 + (e 1).2.2 + (e 1).1 * (e 1).2.1 :=
      congrArg (fun p => p.2.2) h
    have ha' : (e 1).1 = 0 := by linarith
    have hb' : (e 1).2.1 = 0 := by linarith
    rw [ha', hb'] at hc
    have hc' : (e 1).2.2 = 0 := by linarith
    exact Prod.ext ha' (Prod.ext hb' hc')
  have hfst : ∀ g h : G, (e (g * h)).1 = (e g).1 + (e h).1 := fun g h => by rw [he]
  have hsnd : ∀ g h : G, (e (g * h)).2.1 = (e g).2.1 + (e h).2.1 := fun g h => by rw [he]
  have hthd : ∀ g h : G, (e (g * h)).2.2 = (e g).2.2 + (e h).2.2 + (e g).1 * (e h).2.1 :=
    fun g h => by rw [he]
  -- powers
  have hpow : ∀ (g : G) (k : ℤ), (e (g ^ k)).1 = k * (e g).1 ∧ (e (g ^ k)).2.1 = k * (e g).2.1 := by
    intro g k
    have hinv : (e g⁻¹).1 = -(e g).1 ∧ (e g⁻¹).2.1 = -(e g).2.1 := by
      have h1 := hfst g g⁻¹
      have h2 := hsnd g g⁻¹
      rw [mul_inv_cancel, e_one] at h1 h2
      simp only at h1 h2
      constructor <;> linarith
    induction k using Int.induction_on with
    | zero => simp [e_one]
    | succ n ih =>
      rw [zpow_add_one, hfst, hsnd, ih.1, ih.2]
      constructor <;> ring
    | pred n ih =>
      rw [zpow_sub_one, hfst, hsnd, ih.1, ih.2, hinv.1, hinv.2]
      constructor <;> ring
  -- central elements
  have hz : ∀ c : ℤ, e (e.symm (0, 0, c)) = (0, 0, c) := fun c => e.apply_symm_apply _
  have z_zero : e.symm (0, 0, 0) = 1 := by rw [← e_one, e.symm_apply_apply]
  have z_add : ∀ c d : ℤ, e.symm (0, 0, c + d) = e.symm (0, 0, c) * e.symm (0, 0, d) := by
    intro c d
    apply e.injective
    rw [he, hz, hz, hz]
    simp
  have z_inj : ∀ c d : ℤ, e.symm (0, 0, c) = e.symm (0, 0, d) → c = d := by
    intro c d h
    have := e.symm.injective h
    simpa using this
  have z_of : ∀ g : G, (e g).1 = 0 → (e g).2.1 = 0 → g = e.symm (0, 0, (e g).2.2) := by
    intro g h1 h2
    apply e.injective
    rw [hz]
    exact Prod.ext h1 (Prod.ext h2 rfl)
  -- commutation rule
  have comm : ∀ g h : G, g * h =
      h * g * e.symm (0, 0, (e g).1 * (e h).2.1 - (e h).1 * (e g).2.1) := by
    intro g h
    apply e.injective
    rw [he (h * g), he h g, he g h, hz]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  have rz : ∀ g h : G, r (e.symm (0, 0, (e g).1 * (e h).2.1 - (e h).1 * (e g).2.1)) =
      e.symm (0, 0, (e (r g)).1 * (e (r h)).2.1 - (e (r h)).1 * (e (r g)).2.1) := by
    intro g h
    have h1 := congrArg r (comm g h)
    rw [map_mul, map_mul, map_mul, comm (r g) (r h)] at h1
    exact (mul_left_cancel h1).symm
  -- the action of r on the centre
  have hx : e (e.symm (1, 0, 0)) = (1, 0, 0) := e.apply_symm_apply _
  have hy : e (e.symm (0, 1, 0)) = (0, 1, 0) := e.apply_symm_apply _
  obtain ⟨F, hF⟩ : ∃ F : ℤ → ℤ, ∀ c, r (e.symm (0, 0, c)) = e.symm (0, 0, F c) := by
    refine ⟨fun c => (e (r (e.symm (c, 0, 0)))).1 * (e (r (e.symm (0, 1, 0)))).2.1 -
      (e (r (e.symm (0, 1, 0)))).1 * (e (r (e.symm (c, 0, 0)))).2.1, fun c => ?_⟩
    have h := rz (e.symm (c, 0, 0)) (e.symm (0, 1, 0))
    rw [hy, e.apply_symm_apply] at h
    simpa using h
  have Fadd : ∀ c d, F (c + d) = F c + F d := by
    intro c d
    apply z_inj
    rw [← hF, z_add, map_mul, hF, hF, ← z_add]
  have Flin : ∀ c, F c = c * F 1 := by
    intro c
    have h := map_zsmul (AddMonoidHom.mk' F Fadd) c 1
    simpa using h
  have Fidem : F 1 * F 1 = F 1 := by
    have h := hrid _ (hrH (e.symm (0, 0, 1)))
    rw [hF, hF] at h
    have := z_inj _ _ h
    rw [Flin (F 1)] at this
    exact this
  have hD : F 1 = 0 ∨ F 1 = 1 := by
    have h : F 1 * (F 1 - 1) = 0 := by linear_combination Fidem
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases hD with hD | hD
  swap
  · -- r fixes the centre, hence is injective, hence the identity: H₂ = ⊤
    have hfix : ∀ c, r (e.symm (0, 0, c)) = e.symm (0, 0, c) := by
      intro c; rw [hF, Flin, hD, mul_one]
    have hker : ∀ k : G, r k = 1 → k = 1 := by
      intro k hk
      have hω : ∀ h : G, (e k).1 * (e h).2.1 - (e h).1 * (e k).2.1 = 0 := by
        intro h
        have h1 := rz k h
        rw [hfix, hk, e_one] at h1
        have := z_inj _ _ h1
        simpa using this
      have ha : (e k).1 = 0 := by
        have := hω (e.symm (0, 1, 0)); rw [hy] at this; simpa using this
      have hb : (e k).2.1 = 0 := by
        have := hω (e.symm (1, 0, 0)); rw [hx] at this; simpa using this
      have hk' := z_of k ha hb
      have : r k = k := by
        conv_lhs => rw [hk']
        rw [hfix, ← hk']
      rw [← this, hk]
    have htop : H₂ = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro g
      have hk : r (g⁻¹ * r g) = 1 := by
        rw [map_mul, map_inv, hrid _ (hrH g), inv_mul_cancel]
      have := hker _ hk
      rw [inv_mul_eq_one] at this
      rw [this]; exact hrH g
    exact (ne_of_lt h2) htop
  · -- r kills the centre
    have hkill : ∀ c, r (e.symm (0, 0, c)) = 1 := by
      intro c; rw [hF, Flin, hD, mul_zero, z_zero]
    have iso : ∀ u ∈ H₂, ∀ w ∈ H₂, (e u).1 * (e w).2.1 - (e w).1 * (e u).2.1 = 0 := by
      intro u hu w hw
      have h1 := rz u w
      rw [hkill, hrid u hu, hrid w hw, ← z_zero] at h1
      exact (z_inj _ _ h1).symm
    have triv : ∀ u ∈ H₂, (e u).1 = 0 → (e u).2.1 = 0 → u = 1 := by
      intro u hu ha hb
      have hu' := z_of u ha hb
      have h1 := hrid u hu
      rw [← h1]
      conv_lhs => rw [hu']
      exact hkill _
    obtain ⟨u, hu1, hune⟩ := SetLike.exists_of_lt h1
    have hune' : u ≠ 1 := fun h => hune (by rw [h]; exact Subgroup.one_mem _)
    obtain ⟨v, hv2, hv1⟩ := SetLike.exists_of_lt h12
    have hu2 : u ∈ H₂ := h12.le hu1
    have hw2 : v * (s v)⁻¹ ∈ H₂ := H₂.mul_mem hv2 (H₂.inv_mem (h12.le (hsH v)))
    have hsw : s (v * (s v)⁻¹) = 1 := by
      rw [map_mul, map_inv, hsid _ (hsH v), mul_inv_cancel]
    have key : ∀ w ∈ H₂, s w = 1 → ∀ k l : ℤ, k * (e u).1 = l * (e w).1 →
        k * (e u).2.1 = l * (e w).2.1 → l ≠ 0 → w = 1 := by
      intro w hw hsw k l hA hB hl
      have ht2 : u ^ k * w ^ (-l) ∈ H₂ := H₂.mul_mem (H₂.zpow_mem hu2 k) (H₂.zpow_mem hw _)
      have ht : u ^ k * w ^ (-l) = 1 := by
        apply triv _ ht2
        · rw [hfst, (hpow u k).1, (hpow w (-l)).1]; linarith
        · rw [hsnd, (hpow u k).2, (hpow w (-l)).2]; linarith
      have hst := congrArg s ht
      rw [map_mul, map_zpow, map_zpow, hsid u hu1, hsw, one_zpow, mul_one, map_one] at hst
      have hka : k * (e u).1 = 0 := by rw [← (hpow u k).1, hst, e_one]
      have hkb : k * (e u).2.1 = 0 := by rw [← (hpow u k).2, hst, e_one]
      have hk : k = 0 := by
        by_contra hk
        have ha := (mul_eq_zero.mp hka).resolve_left hk
        have hb := (mul_eq_zero.mp hkb).resolve_left hk
        exact hune' (triv u hu2 ha hb)
      rw [hk, zero_mul] at hA hB
      have ha := (mul_eq_zero.mp hA.symm).resolve_left hl
      have hb := (mul_eq_zero.mp hB.symm).resolve_left hl
      exact triv w hw ha hb
    have hω := iso u hu2 _ hw2
    have hw1 : v * (s v)⁻¹ = 1 := by
      by_cases hα : (e u).1 = 0
      · have hβ : (e u).2.1 ≠ 0 := fun hb => hune' (triv u hu2 hα hb)
        refine key _ hw2 hsw (e (v * (s v)⁻¹)).2.1 (e u).2.1 ?_ ?_ hβ
        · linarith
        · ring
      · refine key _ hw2 hsw (e (v * (s v)⁻¹)).1 (e u).1 ?_ ?_ hα
        · ring
        · linarith
    rw [mul_inv_eq_one] at hw1
    exact hv1 (hw1 ▸ hsH v)
