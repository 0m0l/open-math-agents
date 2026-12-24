import OMAStatements.S_mo_428094

open OMA.S_mo_428094 in
theorem OMA.solution : type_of% @OMA.S_mo_428094.main := by
  intro k _ _ n _ q ζ ξ hq hζ hξ
  classical
  have pmod : ∀ x : ℕ, q ^ x = q ^ (x % n) := by
    intro x
    conv_lhs => rw [← Nat.div_add_mod x n, pow_add, pow_mul, hq.pow_eq_one, one_pow, one_mul]
  have shift : ∀ a : ZMod n, q ^ (a + 1).val = q ^ a.val * q := by
    intro a
    have h : (a + 1).val ≡ a.val + 1 [MOD n] := (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp)
    rw [pmod, h, ← pmod, pow_succ]
  have inj : ∀ a b : ZMod n, q ^ a.val = q ^ b.val → a = b := by
    intro a b h
    exact ZMod.val_injective n (hq.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) h)
  refine ⟨?_, ?_⟩
  · refine LinearMap.ext fun v => funext fun i => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    show ζ * q ^ i.val * (ξ * v (i - 1)) = q * (ξ * (ζ * q ^ (i - 1).val * v (i - 1)))
    have := shift (i - 1)
    rw [sub_add_cancel] at this
    rw [this]; ring
  · intro W hX hY
    by_contra hne
    push_neg at hne
    obtain ⟨hbot, htop⟩ := hne
    obtain ⟨v, hvW, hv0⟩ := (Submodule.ne_bot_iff W).mp hbot
    -- find a coordinate vector
    have key : ∀ m : ℕ, ∀ v ∈ W, v ≠ 0 → (Finset.univ.filter (fun j => v j ≠ 0)).card ≤ m →
        ∃ i, Pi.single i (1 : k) ∈ W := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro v hvW hv0 hcard
        obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
          by_contra h; push_neg at h; exact hv0 (funext h)
        by_cases hall : ∀ j, j ≠ i → v j = 0
        · refine ⟨i, ?_⟩
          have : v = Pi.single i (v i) := by
            funext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj, hall j hj]
          have h2 : (v i)⁻¹ • v ∈ W := W.smul_mem _ hvW
          have h3 : (v i)⁻¹ • v = Pi.single i 1 := by
            rw [this]; funext j
            by_cases hj : j = i
            · subst hj; simp [inv_mul_cancel₀ hi]
            · simp [hj]
          rwa [h3] at h2
        · push_neg at hall
          obtain ⟨j, hji, hj⟩ := hall
          set w := X q ζ v - (ζ * q ^ i.val) • v with hw
          have hwW : w ∈ W := W.sub_mem (hX v hvW) (W.smul_mem _ hvW)
          have hwi : ∀ t, w t = (ζ * q ^ t.val - ζ * q ^ i.val) * v t := by
            intro t
            simp [hw, X]; ring
          have hwj : w j ≠ 0 := by
            rw [hwi]
            refine mul_ne_zero ?_ hj
            intro h
            have : q ^ j.val = q ^ i.val := by
              have : ζ * (q ^ j.val - q ^ i.val) = 0 := by linear_combination h
              rcases mul_eq_zero.mp this with h1 | h1
              · exact absurd h1 hζ
              · exact sub_eq_zero.mp h1
            exact hji (inj _ _ this)
          have hsub : (Finset.univ.filter (fun t => w t ≠ 0)) ⊂ (Finset.univ.filter (fun t => v t ≠ 0)) := by
            refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨i, ?_, ?_⟩
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
              rw [hwi] at ht
              intro h; apply ht; simp [h]
            · simp [hi]
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [hwi]; simp
          have hlt := Finset.card_lt_card hsub
          exact ih _ (by omega) w hwW (fun h => hwj (by simp [h])) le_rfl
    obtain ⟨i, hi⟩ := key _ v hvW hv0 le_rfl
    have hall : ∀ m : ℕ, Pi.single (i + (m : ZMod n)) (1 : k) ∈ W := by
      intro m
      induction m with
      | zero => simpa using hi
      | succ m ihm =>
        have := W.smul_mem ξ⁻¹ (hY _ ihm)
        have e : ξ⁻¹ • Y ξ (Pi.single (i + (m : ZMod n)) (1 : k)) = Pi.single (i + ((m + 1 : ℕ) : ZMod n)) (1 : k) := by
          funext t
          simp only [Y, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
          by_cases ht : t = i + ((m + 1 : ℕ) : ZMod n)
          · have : t - 1 = i + (m : ZMod n) := by rw [ht]; push_cast; ring
            rw [ht] at this ⊢
            simp only [Pi.single_eq_same]
            rw [this]; simp [inv_mul_cancel₀ hξ]
          · have : t - 1 ≠ i + (m : ZMod n) := by
              intro h; apply ht
              have h' : t = (t - 1) + 1 := by ring
              rw [h', h]; push_cast; ring
            have ht' : ¬ t = i + ((m : ZMod n) + 1) := by push_cast at ht; exact ht
            simp [Pi.single_apply, ht', this]
        rwa [e] at this
    apply htop
    rw [Submodule.eq_top_iff']
    intro v
    have hv : v = ∑ j, v j • (Pi.single j (1 : k) : ZMod n → k) := by
      funext t
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ ?_)
    have := hall (j - i).val
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
