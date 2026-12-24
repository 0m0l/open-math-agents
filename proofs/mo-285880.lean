import OMAStatements.S_mo_285880

theorem OMA.solution : type_of% @OMA.S_mo_285880.main := by
  open Classical in
  intro K _ A B C D _ _ _ _ _ _ _ _ P₁ G P₂ hB hC
  have hG_ker : ∀ b : B, G b ∈ LinearMap.ker P₂ := fun b => hC ▸ ⟨b, rfl⟩
  let G' : B →ₗ[K] LinearMap.ker P₂ :=
    { toFun := fun b => ⟨G b, hG_ker b⟩
      map_add' := fun b₁ b₂ => Subtype.ext (G.map_add b₁ b₂)
      map_smul' := fun k b => Subtype.ext (G.map_smul k b) }
  have hG'_surj : Function.Surjective G' := by
    rintro ⟨c, hc⟩
    rw [← hC] at hc
    rcases hc with ⟨b, rfl⟩
    exact ⟨b, rfl⟩
  let toWeak : (LinearMap.ker P₂ →ₗ[K] K) → OMA.S_mo_285880.weakSolutions P₁ :=
    fun ψ =>
      ⟨ψ.comp G', fun a => by
        have hGa : G (P₁ a) = 0 := by
          have : P₁ a ∈ LinearMap.ker G := hB ▸ ⟨a, rfl⟩
          exact this
        have hG'a : G' (P₁ a) = 0 := Subtype.ext hGa
        simp [hG'a]⟩
  let invFun : OMA.S_mo_285880.weakSolutions P₁ → (LinearMap.ker P₂ →ₗ[K] K) :=
    fun ⟨φ, hφ⟩ =>
      { toFun := fun c => φ (Classical.choose (hG'_surj c))
        map_add' := fun c₁ c₂ => by
          have h1 := Classical.choose_spec (hG'_surj c₁)
          have h2 := Classical.choose_spec (hG'_surj c₂)
          have h12 := Classical.choose_spec (hG'_surj (c₁ + c₂))
          have hdiff : Classical.choose (hG'_surj (c₁ + c₂)) -
              (Classical.choose (hG'_surj c₁) + Classical.choose (hG'_surj c₂)) ∈
              LinearMap.ker G := by
            rw [LinearMap.mem_ker, map_sub, map_add]
            have e1 : G (Classical.choose (hG'_surj c₁)) = c₁.1 := congrArg Subtype.val h1
            have e2 : G (Classical.choose (hG'_surj c₂)) = c₂.1 := congrArg Subtype.val h2
            have e12 : G (Classical.choose (hG'_surj (c₁ + c₂))) = (c₁ + c₂).1 :=
              congrArg Subtype.val h12
            rw [e1, e2, e12]
            simp
          rw [← hB] at hdiff
          rcases hdiff with ⟨a, ha⟩
          have hzero : φ (Classical.choose (hG'_surj (c₁ + c₂)) -
              (Classical.choose (hG'_surj c₁) + Classical.choose (hG'_surj c₂))) = 0 := by
            rw [← ha]
            exact hφ a
          rw [map_sub, map_add] at hzero
          exact sub_eq_zero.mp hzero
        map_smul' := fun k c => by
          have h1 := Classical.choose_spec (hG'_surj c)
          have hk := Classical.choose_spec (hG'_surj (k • c))
          have hdiff : Classical.choose (hG'_surj (k • c)) -
              k • Classical.choose (hG'_surj c) ∈ LinearMap.ker G := by
            rw [LinearMap.mem_ker, map_sub, map_smul]
            have e1 : G (Classical.choose (hG'_surj c)) = c.1 := congrArg Subtype.val h1
            have ek : G (Classical.choose (hG'_surj (k • c))) = (k • c).1 :=
              congrArg Subtype.val hk
            rw [e1, ek]
            simp
          rw [← hB] at hdiff
          rcases hdiff with ⟨a, ha⟩
          have hzero : φ (Classical.choose (hG'_surj (k • c)) -
              k • Classical.choose (hG'_surj c)) = 0 := by
            rw [← ha]
            exact hφ a
          rw [map_sub, map_smul] at hzero
          simpa using sub_eq_zero.mp hzero }
  refine ⟨{
    toFun := toWeak
    invFun := invFun
    map_add' := fun ψ₁ ψ₂ => by
      apply Subtype.ext
      ext b
      rfl
    map_smul' := fun k ψ => by
      apply Subtype.ext
      ext b
      rfl
    left_inv := fun ψ => by
      ext c
      change ψ (G' (Classical.choose (hG'_surj c))) = ψ c
      rw [Classical.choose_spec (hG'_surj c)]
    right_inv := fun ⟨φ, hφ⟩ => by
      apply Subtype.ext
      ext b
      change φ (Classical.choose (hG'_surj (G' b))) = φ b
      have hb := Classical.choose_spec (hG'_surj (G' b))
      have hdiff : Classical.choose (hG'_surj (G' b)) - b ∈ LinearMap.ker G := by
        rw [LinearMap.mem_ker, map_sub]
        have eb : G (Classical.choose (hG'_surj (G' b))) = G b := congrArg Subtype.val hb
        rw [eb, sub_self]
      rw [← hB] at hdiff
      rcases hdiff with ⟨a, ha⟩
      have hzero : φ (Classical.choose (hG'_surj (G' b)) - b) = 0 := by
        rw [← ha]
        exact hφ a
      rw [map_sub] at hzero
      exact sub_eq_zero.mp hzero
  }⟩
