import OMAStatements.S_arxiv_1906_03122
import Mathlib

open OMA.S_arxiv_1906_03122 Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_03122.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ Gu Gs Gr ΛG ΛGs hN hdisj hUS hSU hΛ hIw
    have hsub : setMul (setMul (Gr : Set G) ΛG) (Gr : Set G) ⊆
        setMul (setMul ((Gu ⊓ Gr : Subgroup G) : Set G) (Gs : Set G))
          ((Gu ⊓ Gr : Subgroup G) : Set G) := by
      rintro x ⟨y, ⟨g₁, hg₁, lam, hlam, rfl⟩, g₂, hg₂, rfl⟩
      rcases hΛ hlam with ⟨z, ⟨r₁, hr₁, lam₀, hlam₀, rfl⟩, r₂, hr₂, rfl⟩
      have hleft : g₁ * r₁ ∈ Gr := Gr.mul_mem hg₁ hr₁
      have hright : r₂ * g₂ ∈ Gr := Gr.mul_mem hr₂ hg₂
      rcases hUS (g₁ * r₁) hleft with ⟨u₁, hu₁, s₁, hs₁, heq1⟩
      rcases hSU (r₂ * g₂) hright with ⟨s₂, hs₂, u₂, hu₂, heq2⟩
      have hs_mem : s₁ * lam₀ * s₂ ∈ Gs := by
        have : s₁ * lam₀ * s₂ ∈ setMul (setMul ((Gs ⊓ Gr : Subgroup G) : Set G) ΛGs)
            ((Gs ⊓ Gr : Subgroup G) : Set G) :=
          ⟨s₁ * lam₀, ⟨s₁, hs₁, lam₀, hlam₀, rfl⟩, s₂, hs₂, rfl⟩
        rw [← hIw] at this
        exact this
      refine ⟨u₁ * (s₁ * lam₀ * s₂), ⟨u₁, hu₁, s₁ * lam₀ * s₂, hs_mem, rfl⟩, u₂, hu₂, ?_⟩
      calc g₁ * (r₁ * lam₀ * r₂) * g₂
          = (g₁ * r₁) * lam₀ * (r₂ * g₂) := by group
        _ = (u₁ * s₁) * lam₀ * (s₂ * u₂) := by rw [heq1, heq2]
        _ = u₁ * (s₁ * lam₀ * s₂) * u₂ := by group
    refine ⟨hsub, fun huniv u hu => ?_⟩
    have hmem : u ∈ setMul (setMul ((Gu ⊓ Gr : Subgroup G) : Set G) (Gs : Set G))
        ((Gu ⊓ Gr : Subgroup G) : Set G) := hsub (by rw [huniv]; trivial)
    rcases hmem with ⟨_, ⟨u₁, hu₁, s, hs, rfl⟩, u₂, hu₂, heq⟩
    have hs_in_Gu : s ∈ Gu := by
      have : s = u₁⁻¹ * u * u₂⁻¹ := by rw [heq]; group
      rw [this]
      exact Gu.mul_mem (Gu.mul_mem (Gu.inv_mem hu₁.1) hu) (Gu.inv_mem hu₂.1)
    have hs1 : s = 1 := by
      have hbot : s ∈ Gu ⊓ Gs := ⟨hs_in_Gu, hs⟩
      rwa [hdisj, Subgroup.mem_bot] at hbot
    rw [heq, hs1, mul_one]
    exact Gr.mul_mem hu₁.2 hu₂.2
  · intro K _ R n ⟨x, hx⟩ hall
    by_contra hne
    have hpos : 0 < n := Nat.pos_of_ne_zero hne
    exact hx (hall (fun _ => x) ⟨0, hpos⟩)
  · dsimp only
    intro a b d₁ d₂ h
    have h00 : d₁ = 1 := by
      have := congrFun (congrFun h 0) 0
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h11 : d₂ = 1 := by
      have := congrFun (congrFun h 1) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    have h01 : d₁ * (b : ℚ) + (a : ℚ) * d₂ = 1 / 2 := by
      have := congrFun (congrFun h 0) 1
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
    rw [h00, h11, one_mul, mul_one] at h01
    have hint : (2 * (a + b) : ℤ) = 1 := by
      have : (2 * ((a : ℚ) + (b : ℚ))) = 1 := by linarith
      exact_mod_cast this
    omega
  · intro G _ Gu Gs Gr ΛG ΛGs K _ R n e hN hdisj hUS hSU hΛ hIw huniv ⟨x, hx⟩ he
    have hGu_le : Gu ≤ Gr := fun u hu => by
      have hsub : setMul (setMul (Gr : Set G) ΛG) (Gr : Set G) ⊆
          setMul (setMul ((Gu ⊓ Gr : Subgroup G) : Set G) (Gs : Set G))
            ((Gu ⊓ Gr : Subgroup G) : Set G) := by
        rintro x' ⟨y, ⟨g₁, hg₁, lam, hlam, rfl⟩, g₂, hg₂, rfl⟩
        rcases hΛ hlam with ⟨z, ⟨r₁, hr₁, lam₀, hlam₀, rfl⟩, r₂, hr₂, rfl⟩
        rcases hUS (g₁ * r₁) (Gr.mul_mem hg₁ hr₁) with ⟨u₁, hu₁, s₁, hs₁, heq1⟩
        rcases hSU (r₂ * g₂) (Gr.mul_mem hr₂ hg₂) with ⟨s₂, hs₂, u₂, hu₂, heq2⟩
        have hs_mem : s₁ * lam₀ * s₂ ∈ Gs := by
          have : s₁ * lam₀ * s₂ ∈ setMul (setMul ((Gs ⊓ Gr : Subgroup G) : Set G) ΛGs)
              ((Gs ⊓ Gr : Subgroup G) : Set G) :=
            ⟨s₁ * lam₀, ⟨s₁, hs₁, lam₀, hlam₀, rfl⟩, s₂, hs₂, rfl⟩
          rw [← hIw] at this; exact this
        refine ⟨u₁ * (s₁ * lam₀ * s₂), ⟨u₁, hu₁, s₁ * lam₀ * s₂, hs_mem, rfl⟩, u₂, hu₂, ?_⟩
        calc g₁ * (r₁ * lam₀ * r₂) * g₂
            = (g₁ * r₁) * lam₀ * (r₂ * g₂) := by group
          _ = (u₁ * s₁) * lam₀ * (s₂ * u₂) := by rw [heq1, heq2]
          _ = u₁ * (s₁ * lam₀ * s₂) * u₂ := by group
      have hmem : u ∈ setMul (setMul ((Gu ⊓ Gr : Subgroup G) : Set G) (Gs : Set G))
          ((Gu ⊓ Gr : Subgroup G) : Set G) := hsub (by rw [huniv]; trivial)
      rcases hmem with ⟨_, ⟨u₁, hu₁, s, hs, rfl⟩, u₂, hu₂, heq⟩
      have hs_in_Gu : s ∈ Gu := by
        have : s = u₁⁻¹ * u * u₂⁻¹ := by rw [heq]; group
        rw [this]
        exact Gu.mul_mem (Gu.mul_mem (Gu.inv_mem hu₁.1) hu) (Gu.inv_mem hu₂.1)
      have hs1 : s = 1 := by
        have hbot : s ∈ Gu ⊓ Gs := ⟨hs_in_Gu, hs⟩
        rwa [hdisj, Subgroup.mem_bot] at hbot
      rw [heq, hs1, mul_one]
      exact Gr.mul_mem hu₁.2 hu₂.2
    by_contra hne
    have hpos : 0 < n := Nat.pos_of_ne_zero hne
    have hmem : (e (fun _ => x) : G) ∈ Gr := hGu_le (e (fun _ => x)).2
    exact hx ((he (fun _ => x)).mp hmem ⟨0, hpos⟩)
  · intro R K _ _ _ ι m N π g g₀ B D _ hπ hB hD
    let M : Matrix (Fin m) (Fin m) R := 1 - π • (D * B)
    have hM_map : M.map ι = g₀.val * (g⁻¹ : GL (Fin m) K).val := by
      have h2 : M.map ι = 1 - ι π • (D.map ι * B.map ι) := by
        ext i j
        have hij : ((D * B).map ι) i j = (D.map ι * B.map ι) i j := by rw [Matrix.map_mul]
        simp only [M, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          map_sub, map_mul]
        simp only [Matrix.map_apply] at hij
        rw [hij, Matrix.one_apply, Matrix.one_apply]
        split_ifs <;> simp
      rw [h2, hB]
      have hsmul : ι π • (D.map ι * ((ι π) ^ N • (g⁻¹ : GL (Fin m) K).val)) =
          ((ι π) ^ (N + 1) • D.map ι) * (g⁻¹ : GL (Fin m) K).val := by
        rw [Matrix.mul_smul, smul_smul, pow_succ', Matrix.smul_mul]
      rw [hsmul, hD, sub_mul]
      have hgg : g.val * (g⁻¹ : GL (Fin m) K).val = 1 := g.mul_inv
      rw [hgg]
      abel
    have hres_π : IsLocalRing.residue R π = 0 :=
      (IsLocalRing.residue_eq_zero_iff π).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hπ)
    have hres_M : M.map (IsLocalRing.residue R) = 1 := by
      ext i j
      simp only [M, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        map_sub, map_mul, hres_π, zero_mul, sub_zero, Matrix.one_apply]
      split_ifs <;> simp
    have hres_det : IsLocalRing.residue R M.det = 1 := by
      rw [RingHom.map_det, show (RingHom.mapMatrix (IsLocalRing.residue R)) M = 1 from hres_M,
        Matrix.det_one]
    have hdet_unit : IsUnit M.det := by
      by_contra hnu
      have h0 : IsLocalRing.residue R M.det = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr hnu)
      rw [h0] at hres_det
      exact zero_ne_one hres_det
    let u : GL (Fin m) R := Matrix.nonsingInvUnit M hdet_unit
    refine ⟨u⁻¹, ?_⟩
    have hu_val : u.val = M := rfl
    have hmap_u : (u.val.map ι) * ((u⁻¹).val.map ι) = 1 := by
      rw [← Matrix.map_mul, u.mul_inv, Matrix.map_one ι (map_zero ι) (map_one ι)]
    have hinv_eq : (g₀.val * (g⁻¹ : GL (Fin m) K).val) * (g * g₀⁻¹ : GL (Fin m) K).val = 1 := by
      have : (g₀ * g⁻¹) * (g * g₀⁻¹) = (1 : GL (Fin m) K) := by group
      exact congrArg Units.val this
    have hu_eq : u.val.map ι = g₀.val * (g⁻¹ : GL (Fin m) K).val := by rw [hu_val, hM_map]
    rw [hu_eq] at hmap_u
    have hleft_inv : (g * g₀⁻¹ : GL (Fin m) K).val * (g₀.val * (g⁻¹ : GL (Fin m) K).val) = 1 := by
      have : (g * g₀⁻¹) * (g₀ * g⁻¹) = (1 : GL (Fin m) K) := by group
      exact congrArg Units.val this
    calc (u⁻¹).val.map ι
        = 1 * ((u⁻¹).val.map ι) := (Matrix.one_mul _).symm
      _ = ((g * g₀⁻¹ : GL (Fin m) K).val * (g₀.val * (g⁻¹ : GL (Fin m) K).val)) *
            ((u⁻¹).val.map ι) := by rw [hleft_inv]
      _ = (g * g₀⁻¹ : GL (Fin m) K).val *
            ((g₀.val * (g⁻¹ : GL (Fin m) K).val) * ((u⁻¹).val.map ι)) := Matrix.mul_assoc _ _ _
      _ = (g * g₀⁻¹ : GL (Fin m) K).val * 1 := by rw [hmap_u]
      _ = (g * g₀⁻¹ : GL (Fin m) K).val := Matrix.mul_one _
