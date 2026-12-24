import OMAStatements.S_mo_273911
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_273911.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Genuine idempotent gives exact direct-factor bijection
    intro J _ e he f
    have hef : ∀ x : J, e (f x) = 0 := fun x ↦ by
      simp only [f, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub, he x, sub_self]
    have hfe : ∀ x : J, f (e x) = 0 := fun x ↦ by
      simp only [f, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, he x, sub_self]
    have hff : ∀ x : J, f (f x) = f x := fun x ↦ by
      simp only [f, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, map_sub, he x, sub_self, sub_zero]
    have hsum : ∀ x : J, e x + f x = x := fun x ↦ by
      simp only [f, AddMonoidHom.sub_apply, AddMonoidHom.id_apply]; abel
    refine ⟨hff, hef, hfe, hsum, ?_, ?_⟩
    · rintro ⟨⟨a₁, x₁, rfl⟩, ⟨b₁, y₁, rfl⟩⟩ ⟨⟨a₂, x₂, rfl⟩, ⟨b₂, y₂, rfl⟩⟩ heq
      dsimp only at heq
      have h1 : e x₁ = e x₂ := by
        have := congrArg e heq
        simp only [map_add, he, hef, add_zero] at this
        exact this
      have h2 : f y₁ = f y₂ := by
        have := congrArg f heq
        simp only [map_add, hfe, hff, zero_add] at this
        exact this
      exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
    · intro x
      exact ⟨(⟨e x, x, rfl⟩, ⟨f x, x, rfl⟩), hsum x⟩
  · -- 2. Poincaré reducibility quasi-idempotent σ^2 = n σ
    intro J _ σ n hσ τ
    have hst : ∀ x : J, σ (τ x) = 0 := fun x ↦ by
      simp only [τ, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
        map_sub, map_nsmul, hσ x, sub_self]
    have hts : ∀ x : J, τ (σ x) = 0 := fun x ↦ by
      simp only [τ, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
        hσ x, sub_self]
    have htt : ∀ x : J, τ (τ x) = n • τ x := fun x ↦ by
      simp only [τ, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
        map_sub, map_nsmul, hσ x, sub_self, sub_zero]
    have hsum : ∀ x : J, σ x + τ x = n • x := fun x ↦ by
      simp only [τ, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply]; abel
    refine ⟨htt, hst, hts, hsum, ?_, fun x ↦ ⟨σ x, ⟨x, rfl⟩, τ x, ⟨x, rfl⟩, hsum x⟩⟩
    rintro _ ⟨⟨y, rfl⟩, ⟨z, hz⟩⟩
    have h0 : σ (τ z) = 0 := hst z
    rw [hz, hσ y] at h0
    exact h0
  · -- 3. Non-splitting counterexamples: (1, 0) ∉ σ(ℤ²) + τ(ℤ²) and Z/4Z has no complement to 2Z/4Z
    intro σ τ
    refine ⟨fun ⟨x, y⟩ ↦ ⟨by ext <;> simp [σ] <;> ring, by ext <;> simp [τ] <;> ring,
        by ext <;> simp [σ, τ] <;> ring⟩, ?_, ?_⟩
    · rintro ⟨_, ⟨⟨x₁, y₁⟩, rfl⟩, _, ⟨⟨x₂, y₂⟩, rfl⟩, heq⟩
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only [σ, τ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_add_mk] at h1 h2
      omega
    · intro H ⟨hinf, hsup⟩
      have h1 : (1 : ZMod 4) ∈ AddSubgroup.zmultiples (2 : ZMod 4) ⊔ H := by
        rw [hsup]; trivial
      rw [AddSubgroup.mem_sup] at h1
      obtain ⟨a, ha, b, hb, hab⟩ := h1
      rw [AddSubgroup.mem_zmultiples_iff] at ha
      obtain ⟨k, rfl⟩ := ha
      have hb_eq : (2 : ℕ) • b = (2 : ZMod 4) := by
        have hb_val := congrArg (fun z : ZMod 4 ↦ (2 : ℕ) • z) hab
        rw [nsmul_add] at hb_val
        have hk_zero : (2 : ℕ) • (k • (2 : ZMod 4)) = 0 := by
          rw [nsmul_eq_mul, zsmul_eq_mul]
          have h4 : ((2 : ℕ) : ZMod 4) * (2 : ZMod 4) = 0 := by decide
          calc ((2 : ℕ) : ZMod 4) * ((k : ZMod 4) * 2)
              = (k : ZMod 4) * (((2 : ℕ) : ZMod 4) * 2) := by ring
            _ = 0 := by rw [h4, mul_zero]
        rw [hk_zero, zero_add] at hb_val
        simpa using hb_val
      have hb_2 : (2 : ℕ) • b ∈ AddSubgroup.zmultiples (2 : ZMod 4) ⊓ H :=
        ⟨(AddSubgroup.mem_zmultiples_iff).mpr ⟨1, by simpa using hb_eq.symm⟩, H.nsmul_mem hb 2⟩
      rw [hinf, AddSubgroup.mem_bot, hb_eq] at hb_2
      exact absurd hb_2 (by decide)
  · -- 4. In End^0 (ℚ-linear), e = n⁻¹ • σ is a genuine idempotent
    intro V _ _ σ n hn hσ e x
    have hne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [e, LinearMap.smul_apply]
    rw [map_smul, hσ x, smul_smul, smul_smul]
    congr 1; field_simp [hne]
