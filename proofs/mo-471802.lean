import OMAStatements.S_mo_471802

open CategoryTheory MonoidalCategory Limits
open OMA.S_mo_471802


private def appendPow {C : Type} [Category C] [MonoidalCategory C]
    (A : C) (m : ℕ) : ∀ n : ℕ, tensorPow A n ⊗ tensorPow A m ≅ tensorPow A (m + n)
  | 0 => λ_ (tensorPow A m)
  | n + 1 => (α_ A (tensorPow A n) (tensorPow A m)) ≪≫
      (Iso.refl A ⊗ᵢ appendPow A m n)

private theorem appendPow_natural {C : Type} [Category C] [MonoidalCategory C]
    {A B : C} (f : A ⟶ B) (m n : ℕ) :
    (tensorPowMap f n ⊗ₘ tensorPowMap f m) ≫ (appendPow B m n).hom =
      (appendPow A m n).hom ≫ tensorPowMap f (m + n) := by
  induction n with
  | zero =>
    change (𝟙 (𝟙_ C) ⊗ₘ tensorPowMap f m) ≫ (λ_ _).hom =
      (λ_ _).hom ≫ tensorPowMap f m
    rw [id_tensorHom, leftUnitor_naturality]
  | succ n ih =>
    change ((f ⊗ₘ tensorPowMap f n) ⊗ₘ tensorPowMap f m) ≫
        ((α_ B _ _).hom ≫ (𝟙 B ⊗ₘ (appendPow B m n).hom)) =
      ((α_ A _ _).hom ≫ (𝟙 A ⊗ₘ (appendPow A m n).hom)) ≫
        (f ⊗ₘ tensorPowMap f (m + n))
    simp only [Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, ih]

private def flattenPow {C : Type} [Category C] [MonoidalCategory C] (S : C) (k : ℕ) :
    ∀ n : ℕ, tensorPow (tensorPow S k) n ≅ tensorPow S (k * n)
  | 0 => Iso.refl _
  | n + 1 => by
    rw [Nat.mul_succ]
    exact (Iso.refl (tensorPow S k) ⊗ᵢ flattenPow S k n) ≪≫ appendPow S (k * n) k

private theorem transportZero {C : Type} [Category C] [MonoidalCategory C]
    [HasZeroMorphisms C] {A B U V : C} (e : A ≅ B) (h : U ⟶ V)
    (hz : 𝟙 B ⊗ₘ h = 0) : 𝟙 A ⊗ₘ h = 0 := by
  calc
    𝟙 A ⊗ₘ h = (e.hom ⊗ₘ 𝟙 U) ≫ (𝟙 B ⊗ₘ h) ≫ (e.inv ⊗ₘ 𝟙 V) := by
      rw [← Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp only [Category.comp_id, Category.id_comp, Iso.hom_inv_id]
    _ = 0 := by rw [hz, zero_comp, comp_zero]

theorem OMA.solution : type_of% @OMA.S_mo_471802.main := by
  intro C _ _ _ absorb S X k hk f stable
  obtain ⟨m, N, hz⟩ := stable
  have pad (d : ℕ) : 𝟙 (tensorPow S (N + d)) ⊗ₘ tensorPowMap f m = 0 := by
    induction d with
    | zero => exact hz
    | succ d ih =>
      change 𝟙 (S ⊗ tensorPow S (N + d)) ⊗ₘ tensorPowMap f m = 0
      rw [← cancel_mono (α_ S (tensorPow S (N + d)) (tensorPow X m)).hom,
        zero_comp, ← id_tensorHom_id, associator_naturality, ih, absorb, comp_zero]
  have hle : N ≤ k * N := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right N hk
  have padded : 𝟙 (tensorPow S (k * N)) ⊗ₘ tensorPowMap f m = 0 := by
    have heq : N + (k * N - N) = k * N := Nat.add_sub_of_le hle
    exact heq ▸ pad (k * N - N)
  have hzero := transportZero (flattenPow S k N) (tensorPowMap f m) padded
  have merged : tensorPowMap f N ⊗ₘ tensorPowMap f m = 0 := by
    rw [← id_tensor_comp_tensor_id, hzero, zero_comp]
  refine ⟨m + N, (cancel_epi (appendPow _ m N).hom).mp ?_⟩
  rw [← appendPow_natural, merged, zero_comp, comp_zero]

