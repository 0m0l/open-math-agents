import OMAReductions.R_mo_386233_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_386233_R1.H3 := by
  intro S T S' T' _ _ _ _ _ _ _ _ hS _hT hS' hT' ⟨e⟩
  have hprod : Nat.card S * Nat.card T = Nat.card S' * Nat.card T' := by
    rw [← Nat.card_prod, ← Nat.card_prod]
    exact Nat.card_congr e.toEquiv
  have hSpos : 0 < Nat.card S := Nat.card_pos
  let ι : S →* S' × T' := e.toMonoidHom.comp (MonoidHom.inl S T)
  let φ₁ : S →* S' := (MonoidHom.fst S' T').comp ι
  let φ₂ : S →* T' := (MonoidHom.snd S' T').comp ι
  have hι_inj : Function.Injective ι :=
    e.injective.comp fun s₁ s₂ h => (Prod.mk.inj h).1
  have hφ₁_norm : φ₁.range.Normal := by
    refine ⟨fun x hx s' => ?_⟩
    rcases hx with ⟨s, rfl⟩
    obtain ⟨⟨a, b⟩, hab⟩ := e.surjective (s', 1)
    refine ⟨a * s * a⁻¹, ?_⟩
    have hconj : e (a * s * a⁻¹, 1) = e (a, b) * e (s, 1) * (e (a, b))⁻¹ := by
      rw [← map_mul, ← map_inv, ← map_mul]
      congr 1
      ext <;> simp [mul_assoc]
    have h1 := congrArg Prod.fst hconj
    simpa [φ₁, ι, hab] using h1
  have hφ₂_norm : φ₂.range.Normal := by
    refine ⟨fun y hy t' => ?_⟩
    rcases hy with ⟨s, rfl⟩
    obtain ⟨⟨a, b⟩, hab⟩ := e.surjective (1, t')
    refine ⟨a * s * a⁻¹, ?_⟩
    have hconj : e (a * s * a⁻¹, 1) = e (a, b) * e (s, 1) * (e (a, b))⁻¹ := by
      rw [← map_mul, ← map_inv, ← map_mul]
      congr 1
      ext <;> simp [mul_assoc]
    have h2 := congrArg Prod.snd hconj
    simpa [φ₂, ι, hab] using h2
  rcases hS'.eq_bot_or_eq_top_of_normal φ₁.range hφ₁_norm with hbot | htop
  · right
    have hφ₁_one : ∀ s : S, φ₁ s = 1 := fun s => by
      have : φ₁ s ∈ (⊥ : Subgroup S') := hbot ▸ ⟨s, rfl⟩
      exact this
    have hφ₂_inj : Function.Injective φ₂ := by
      intro s₁ s₂ h
      apply hι_inj
      ext
      · change φ₁ s₁ = φ₁ s₂
        rw [hφ₁_one, hφ₁_one]
      · exact h
    have hφ₂_ne_bot : φ₂.range ≠ ⊥ := by
      intro hbot2
      have : Nontrivial S := hS.toNontrivial
      obtain ⟨s, hs⟩ := exists_ne (1 : S)
      have h1 : φ₂ s ∈ (⊥ : Subgroup T') := hbot2 ▸ ⟨s, rfl⟩
      have h2 : φ₂ s = φ₂ 1 := by simpa using h1
      exact hs (hφ₂_inj h2)
    have hφ₂_top : φ₂.range = ⊤ :=
      (hT'.eq_bot_or_eq_top_of_normal φ₂.range hφ₂_norm).resolve_left hφ₂_ne_bot
    have hφ₂_surj : Function.Surjective φ₂ := by
      intro t'
      have : t' ∈ φ₂.range := hφ₂_top ▸ Subgroup.mem_top t'
      exact this
    have hcard : Nat.card S = Nat.card T' :=
      Nat.card_congr (Equiv.ofBijective φ₂ ⟨hφ₂_inj, hφ₂_surj⟩)
    refine ⟨hcard, ?_⟩
    rw [hcard, mul_comm (Nat.card S')] at hprod
    exact Nat.eq_of_mul_eq_mul_left (hcard ▸ hSpos) hprod
  · left
    have hφ₁_surj : Function.Surjective φ₁ := by
      intro s'
      have : s' ∈ φ₁.range := htop ▸ Subgroup.mem_top s'
      exact this
    have hφ₁_ker : φ₁.ker = ⊥ := by
      rcases hS.eq_bot_or_eq_top_of_normal φ₁.ker φ₁.normal_ker with hkb | hkt
      · exact hkb
      · exfalso
        have : Nontrivial S' := hS'.toNontrivial
        obtain ⟨s', hs'⟩ := exists_ne (1 : S')
        obtain ⟨s, rfl⟩ := hφ₁_surj s'
        have : s ∈ φ₁.ker := hkt ▸ Subgroup.mem_top s
        exact hs' this
    have hφ₁_inj : Function.Injective φ₁ :=
      (MonoidHom.ker_eq_bot_iff φ₁).mp hφ₁_ker
    have hcard : Nat.card S = Nat.card S' :=
      Nat.card_congr (Equiv.ofBijective φ₁ ⟨hφ₁_inj, hφ₁_surj⟩)
    refine ⟨hcard, ?_⟩
    rw [hcard] at hprod
    exact Nat.eq_of_mul_eq_mul_left (hcard ▸ hSpos) hprod
