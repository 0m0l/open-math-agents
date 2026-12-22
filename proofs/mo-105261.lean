import OMAStatements.S_mo_105261

open CategoryTheory Opposite SimplexCategory OMA.S_mo_105261
open scoped MonoidalCategory

namespace OMA.P_mo_105261

universe u

/-! ### Part 1 & 2: Eckmann-Hilton classification and uniqueness of permutative structure -/

private theorem commOfMonoidal {G : Type u} [Group G] (M : MonoidalCategory (SingleObj G)) :
    ∀ g h : G, g * h = h * g := by
  let : MonoidalCategory (SingleObj G) := M
  let μ : G → G → G := fun g h =>
    @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
      (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) g h
  have hinter : ∀ g₁ g₂ h₁ h₂ : G, μ (g₂ * g₁) (h₂ * h₁) = μ g₂ h₂ * μ g₁ h₁ := by
    intro g₁ g₂ h₁ h₂
    have h := @MonoidalCategory.tensorHom_comp_tensorHom _ _ M
      (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)
      (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)
      g₁ h₁ g₂ h₂
    exact h.symm
  let l : G := (λ_ (SingleObj.star G)).hom
  let r : G := (ρ_ (SingleObj.star G)).hom
  have hleft : ∀ g : G, μ 1 g = l⁻¹ * g * l := by
    intro g
    have h := @MonoidalCategory.leftUnitor_naturality _ _ M
      (SingleObj.star G) (SingleObj.star G) g
    rw [← MonoidalCategory.id_tensorHom] at h
    have h' : l * μ 1 g = g * l := h
    calc
      μ 1 g = l⁻¹ * (l * μ 1 g) := by rw [inv_mul_cancel_left]
      _ = l⁻¹ * (g * l) := by rw [h']
      _ = l⁻¹ * g * l := (mul_assoc _ _ _).symm
  have hright : ∀ g : G, μ g 1 = r⁻¹ * g * r := by
    intro g
    have h := @MonoidalCategory.rightUnitor_naturality _ _ M
      (SingleObj.star G) (SingleObj.star G) g
    rw [← MonoidalCategory.tensorHom_id] at h
    have h' : r * μ g 1 = g * r := h
    calc
      μ g 1 = r⁻¹ * (r * μ g 1) := by rw [inv_mul_cancel_left]
      _ = r⁻¹ * (g * r) := by rw [h']
      _ = r⁻¹ * g * r := (mul_assoc _ _ _).symm
  intro a b
  let g : G := r * a * r⁻¹
  let h : G := l * b * l⁻¹
  have hg : μ g 1 = a := by
    rw [hright g]
    simp [g, mul_assoc]
  have hh : μ 1 h = b := by
    rw [hleft h]
    simp [h, mul_assoc]
  have h1 : a * b = μ g h := by
    rw [← hg, ← hh, ← hinter 1 g h 1, mul_one, one_mul]
  have h2 : b * a = μ g h := by
    rw [← hg, ← hh, ← hinter g 1 1 h, one_mul, mul_one]
  exact h1.trans h2.symm

private abbrev permutativeMonoidal (G : Type u) [CommGroup G] : MonoidalCategory (SingleObj G) where
  tensorObj _ _ := SingleObj.star G
  tensorUnit := SingleObj.star G
  tensorHom {X₁ Y₁ X₂ Y₂} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) := (f * g : G)
  whiskerLeft _ _ _ f := (f : G)
  whiskerRight f _ := (f : G)
  tensorHom_def f g := by
    change f * g = g * f
    exact mul_comm f g
  id_tensorHom_id _ _ := mul_one (1 : G)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change (g₁ * g₂) * (f₁ * f₂) = (g₁ * f₁) * (g₂ * f₂)
    exact mul_mul_mul_comm g₁ g₂ f₁ f₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator _ _ _ := Iso.refl (SingleObj.star G)
  associator_naturality f₁ f₂ f₃ := by
    change (1 : G) * ((f₁ * f₂) * f₃) = (f₁ * (f₂ * f₃)) * 1
    rw [one_mul, mul_one, mul_assoc]
  leftUnitor _ := Iso.refl (SingleObj.star G)
  leftUnitor_naturality f := by
    change (1 : G) * f = f * 1
    rw [one_mul, mul_one]
  rightUnitor _ := Iso.refl (SingleObj.star G)
  rightUnitor_naturality f := by
    change (1 : G) * f = f * 1
    rw [one_mul, mul_one]
  pentagon _ _ _ _ := by
    change (1 : G) * 1 * 1 = 1 * 1
    simp
  triangle _ _ := by
    change (1 : G) * 1 = 1
    exact mul_one (1 : G)

private abbrev permutativeSymmetric (G : Type u) [CommGroup G] :
    @SymmetricCategory (SingleObj G) _ (permutativeMonoidal G) := by
  letI : MonoidalCategory (SingleObj G) := permutativeMonoidal G
  refine
    { braiding := fun _ _ => Iso.refl (SingleObj.star G)
      braiding_naturality_left := by
        intro _ _ f _
        exact (one_mul (f : G)).trans (mul_one (f : G)).symm
      braiding_naturality_right := by
        intro _ _ _ g
        exact (one_mul (g : G)).trans (mul_one (g : G)).symm
      hexagon_forward := by
        intros
        rfl
      hexagon_reverse := by
        intros
        rfl
      symmetry := fun _ _ => by
        change (1 : G) * 1 = 1
        exact mul_one (1 : G) }

private theorem permutative_isPermutative (G : Type u) [CommGroup G] :
    @IsPermutativeSingleObj G _ (permutativeMonoidal G) (permutativeSymmetric G) :=
  ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem monoidal_iff_comm (G : Type u) [Group G] :
    Nonempty (MonoidalCategory (SingleObj G)) ↔ ∀ g h : G, g * h = h * g := by
  constructor
  · rintro ⟨M⟩
    exact commOfMonoidal M
  · intro hcomm
    let : CommGroup G := { ‹Group G› with mul_comm := hcomm }
    exact ⟨permutativeMonoidal G⟩

private theorem permutative_unique (G : Type u) [CommGroup G]
    (M : MonoidalCategory (SingleObj G)) (S : @SymmetricCategory (SingleObj G) _ M)
    (hP : @IsPermutativeSingleObj G _ M S) :
    (∀ (f g : SingleObj.star G ⟶ SingleObj.star G),
      @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct _ _ _ _ f g = f * g) ∧
    (∀ X Y : SingleObj G, (@BraidedCategory.braiding _ _ M S.toBraidedCategory X Y).hom = 𝟙 _) := by
  let : MonoidalCategory (SingleObj G) := M
  let : SymmetricCategory (SingleObj G) := S
  rcases hP with ⟨hAssoc, hLeftU, hRightU⟩
  have hmul : ∀ (f g : SingleObj.star G ⟶ SingleObj.star G),
      @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct _ _ _ _ f g = f * g := by
    intro f g
    have hl := @MonoidalCategory.leftUnitor_naturality _ _ M
      (SingleObj.star G) (SingleObj.star G) g
    rw [← MonoidalCategory.id_tensorHom] at hl
    have hL1 : (λ_ (SingleObj.star G)).hom = (1 : G) := hLeftU (SingleObj.star G)
    have hl' : (1 : G) * (@MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
        (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) 1 g) = g * 1 := by
      change (λ_ (SingleObj.star G)).hom *
        (@MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
          (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) 1 g) =
        g * (λ_ (SingleObj.star G)).hom at hl
      rw [hL1] at hl
      exact hl
    have h1g : @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
        (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) 1 g = g := by
      rw [one_mul, mul_one] at hl'
      exact hl'
    have hr := @MonoidalCategory.rightUnitor_naturality _ _ M
      (SingleObj.star G) (SingleObj.star G) f
    rw [← MonoidalCategory.tensorHom_id] at hr
    have hR1 : (ρ_ (SingleObj.star G)).hom = (1 : G) := hRightU (SingleObj.star G)
    have hr' : (1 : G) * (@MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
        (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) f 1) = f * 1 := by
      change (ρ_ (SingleObj.star G)).hom *
        (@MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
          (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) f 1) =
        f * (ρ_ (SingleObj.star G)).hom at hr
      rw [hR1] at hr
      exact hr
    have hf1 : @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
        (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) f 1 = f := by
      rw [one_mul, mul_one] at hr'
      exact hr'
    have hinter := @MonoidalCategory.tensorHom_comp_tensorHom _ _ M
      (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)
      (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)
      1 g f 1
    change @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
        (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) f 1 *
      @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
        (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) 1 g =
      @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
        (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)
        (f * 1) (1 * g) at hinter
    rw [mul_one, one_mul, hf1, h1g] at hinter
    exact hinter.symm
  refine ⟨hmul, ?_⟩
  intro X Y
  cases X
  cases Y
  have hhex := @BraidedCategory.hexagon_forward _ _ M S.toBraidedCategory
    (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)
  rw [← MonoidalCategory.tensorHom_id, ← MonoidalCategory.id_tensorHom] at hhex
  have hten : (SingleObj.star G ⊗ SingleObj.star G) = SingleObj.star G := Subsingleton.elim _ _
  rw [hten] at hhex
  have hA1 : (α_ (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)).hom = (1 : G) :=
    hAssoc (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)
  let b : G := (β_ (SingleObj.star G) (SingleObj.star G)).hom
  have hbL : @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
      (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) b 1 = b := by
    rw [hmul, mul_one]
  have hbR : @MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
      (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) 1 b = b := by
    rw [hmul, one_mul]
  rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul, SingleObj.comp_as_mul] at hhex
  change (α_ (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)).hom * b *
      (α_ (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)).hom =
      (@MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
          (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) 1 b) *
        (α_ (SingleObj.star G) (SingleObj.star G) (SingleObj.star G)).hom *
        (@MonoidalCategoryStruct.tensorHom _ _ M.toMonoidalCategoryStruct
          (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) (SingleObj.star G) b 1) at hhex
  rw [hA1, hbL, hbR, one_mul, mul_one] at hhex
  exact mul_left_cancel (hhex.symm.trans (mul_one b).symm)

/-! ### Part 3: Non-abelian obstruction on S_3 = Equiv.Perm (Fin 3) -/

private theorem no_monoidal_S3 :
    IsEmpty (MonoidalCategory (SingleObj (Equiv.Perm (Fin 3)))) := by
  refine ⟨fun M => ?_⟩
  have hcomm := commOfMonoidal M
  let σ : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
  let τ : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
  have h := congrArg (fun p : Equiv.Perm (Fin 3) => p (0 : Fin 3)) (hcomm σ τ)
  have hne : (σ * τ) (0 : Fin 3) ≠ (τ * σ) (0 : Fin 3) := by decide
  exact hne h

/-! ### Part 4: Simplicial abelian group nerve (SingleObj G) and Moore complex -/

private theorem nerve_map_mul (G : Type u) [CommGroup G] {m n : ℕ}
    (φ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    (x y : (nerve (SingleObj G)).obj (op (SimplexCategory.mk n))) :
    (nerve (SingleObj G)).map φ.op (x * y) =
      (nerve (SingleObj G)).map φ.op x * (nerve (SingleObj G)).map φ.op y := by
  apply CategoryTheory.Functor.ext
  · intro _ _ _
    simp
    rfl
  · intro _; rfl

private theorem nerve0_subsingleton (G : Type u) [CommGroup G] :
    Subsingleton ((nerve (SingleObj G)).obj (op (SimplexCategory.mk 0))) := by
  refine ⟨fun x y => ?_⟩
  apply CategoryTheory.Functor.ext
  · intro i j f
    have hij : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; dsimp at hi hj; omega)
    subst hij
    have hf : f = 𝟙 i := Subsingleton.elim f (𝟙 i)
    subst hf
    rw [x.map_id, y.map_id]
    simp
  · intro _; rfl

private theorem moore0_subsingleton (G : Type u) [CommGroup G] :
    Subsingleton (mooreSubgroup G 0) := by
  have := nerve0_subsingleton G
  exact ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩

private def simplex1OfElem (G : Type u) [CommGroup G] (g : G) :
    (nerve (SingleObj G)).obj (op (SimplexCategory.mk 1)) where
  obj _ := SingleObj.star G
  map {i j} _ := if i = j then (1 : G) else g
  map_id i := by simp [SingleObj.id_as_one]
  map_comp {i j k} f h := by
    have hij : i ≤ j := leOfHom f
    have hjk : j ≤ k := leOfHom h
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [SingleObj.comp_as_mul]

private theorem simplex1_mem_moore1 (G : Type u) [CommGroup G] (g : G) :
    simplex1OfElem G g ∈ mooreSubgroup G 1 := by
  intro i
  exact @Subsingleton.elim _ (nerve0_subsingleton G) _ _

private def moore1Equiv (G : Type u) [CommGroup G] : mooreSubgroup G 1 ≃* G where
  toFun x := x.1.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  invFun g := ⟨simplex1OfElem G g, simplex1_mem_moore1 G g⟩
  left_inv x := by
    apply Subtype.ext
    apply CategoryTheory.Functor.ext
    · intro i j f
      have hij : i ≤ j := leOfHom f
      fin_cases i <;> fin_cases j
      · have hf : f = 𝟙 (0 : Fin 2) := Subsingleton.elim f (𝟙 0)
        subst hf
        simp only [simplex1OfElem, ↓reduceIte, eqToHom_refl, Category.comp_id, Category.id_comp]
        exact (x.1.map_id (0 : Fin 2)).symm
      · have hf : f = homOfLE (by decide : (0 : Fin 2) ≤ 1) := Subsingleton.elim f _
        subst hf
        simp [simplex1OfElem]
      · exact absurd hij (by decide)
      · have hf : f = 𝟙 (1 : Fin 2) := Subsingleton.elim f (𝟙 1)
        subst hf
        simp only [simplex1OfElem, ↓reduceIte, eqToHom_refl, Category.comp_id, Category.id_comp]
        exact (x.1.map_id (1 : Fin 2)).symm
    · intro _; rfl
  right_inv g := by
    simp [simplex1OfElem]
  map_mul' _ _ := rfl

private theorem nerveFace_map_eq {G : Type u} [CommGroup G] {n : ℕ}
    (j : Fin (n + 2)) (x : (nerve (SingleObj G)).obj (op (SimplexCategory.mk (n + 1))))
    (a b : Fin (n + 1)) (hab : a ≤ b)
    (a' b' : Fin (n + 2)) (ha' : j.succAbove a = a') (hb' : j.succAbove b = b')
    (hab' : a' ≤ b') :
    (nerveFace G j x).map (homOfLE hab) = x.map (homOfLE hab') := by
  subst ha'
  subst hb'
  rfl

private theorem moore_ge2_subsingleton (G : Type u) [CommGroup G] :
    ∀ n : ℕ, 2 ≤ n → Subsingleton (mooreSubgroup G n) := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨fun x y => ?_⟩
  have htriv : ∀ z : mooreSubgroup G (m + 2), z.1 = 1 := by
    intro z
    have hstep : ∀ (k : ℕ) (hk : k + 1 < m + 3),
        z.1.map (homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ k) :
          (⟨k, by omega⟩ : Fin (m + 3)) ≤ ⟨k + 1, hk⟩)) = 1 := by
      intro k hk
      by_cases hlt : k + 1 < m + 2
      · have hface : nerveFace G (Fin.last (m + 1)).succ z.1 = 1 := z.2 (Fin.last (m + 1))
        have hmap := congrArg
          (fun F : (nerve (SingleObj G)).obj (op (SimplexCategory.mk (m + 1))) =>
            F.map (homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ k) :
              (⟨k, by omega⟩ : Fin (m + 2)) ≤ ⟨k + 1, hlt⟩)))
          hface
        have hlhs := nerveFace_map_eq (Fin.last (m + 1)).succ z.1
          ⟨k, by omega⟩ ⟨k + 1, hlt⟩ (Fin.mk_le_mk.mpr (Nat.le_succ k))
          ⟨k, by omega⟩ ⟨k + 1, hk⟩
          (by rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; rfl)
          (by rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; rfl)
          (Fin.mk_le_mk.mpr (Nat.le_succ k))
        exact hlhs.symm.trans hmap
      · have hkeq : k = m + 1 := by omega
        subst hkeq
        have hprev :
            z.1.map (homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ m) :
              (⟨m, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 1, by omega⟩)) = 1 := by
          have hface : nerveFace G (Fin.last (m + 1)).succ z.1 = 1 := z.2 (Fin.last (m + 1))
          have hmap := congrArg
            (fun F : (nerve (SingleObj G)).obj (op (SimplexCategory.mk (m + 1))) =>
              F.map (homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ m) :
                (⟨m, by omega⟩ : Fin (m + 2)) ≤ ⟨m + 1, by omega⟩)))
            hface
          have hlhs := nerveFace_map_eq (Fin.last (m + 1)).succ z.1
            ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.le_succ m))
            ⟨m, by omega⟩ ⟨m + 1, by omega⟩
            (by rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]; rfl)
            (by rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def])]; rfl)
            (Fin.mk_le_mk.mpr (Nat.le_succ m))
          exact hlhs.symm.trans hmap
        let j : Fin (m + 2) := ⟨m, by omega⟩
        have hface2 : nerveFace G j.succ z.1 = 1 := z.2 j
        have hmap2 := congrArg
          (fun F : (nerve (SingleObj G)).obj (op (SimplexCategory.mk (m + 1))) =>
            F.map (homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ m) :
              (⟨m, by omega⟩ : Fin (m + 2)) ≤ ⟨m + 1, by omega⟩)))
          hface2
        have hcomp2 := nerveFace_map_eq j.succ z.1
          ⟨m, by omega⟩ ⟨m + 1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.le_succ m))
          ⟨m, by omega⟩ ⟨m + 2, by omega⟩
          (by rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, j])]; rfl)
          (by rw [Fin.succAbove_of_le_castSucc _ _ (by simp [j])]; rfl)
          (Fin.mk_le_mk.mpr (by omega))
        have hskip :
            z.1.map (homOfLE (Fin.mk_le_mk.mpr (by omega) :
              (⟨m, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 2, by omega⟩)) = 1 :=
          hcomp2.symm.trans hmap2
        have hfac :
            z.1.map (homOfLE (Fin.mk_le_mk.mpr (by omega) :
              (⟨m, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 2, by omega⟩)) =
            z.1.map (homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ (m + 1)) :
              (⟨m + 1, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 2, by omega⟩)) *
            z.1.map (homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ m) :
              (⟨m, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 1, by omega⟩)) := by
          have hhom :
              homOfLE (Fin.mk_le_mk.mpr (by omega) :
                (⟨m, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 2, by omega⟩) =
              homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ m) :
                (⟨m, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 1, by omega⟩) ≫
              homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ (m + 1)) :
                (⟨m + 1, by omega⟩ : Fin (m + 3)) ≤ ⟨m + 2, by omega⟩) :=
            Subsingleton.elim _ _
          rw [hhom, z.1.map_comp, SingleObj.comp_as_mul]
        rw [hfac, hprev, mul_one] at hskip
        exact hskip
    have hall : ∀ (d : ℕ) (a b : Fin (m + 3)) (hab : a ≤ b), b.val - a.val = d →
        z.1.map (homOfLE hab) = 1 := by
      intro d
      induction d with
      | zero =>
        intro a b hab hd
        have heq : a = b := Fin.ext (by omega)
        subst heq
        have hf : homOfLE hab = 𝟙 a := Subsingleton.elim _ _
        rw [hf, z.1.map_id]
        rfl
      | succ d ih =>
        intro a b hab hd
        let c : Fin (m + 3) := ⟨a.val + 1, by omega⟩
        have hac : a ≤ c := Fin.mk_le_mk.mpr (Nat.le_succ a.val)
        have hcb : c ≤ b := by
          change a.val + 1 ≤ b.val
          omega
        have hhom : homOfLE hab = homOfLE hac ≫ homOfLE hcb := Subsingleton.elim _ _
        rw [hhom, z.1.map_comp, SingleObj.comp_as_mul]
        rw [ih c b hcb (by simp [c]; omega), hstep a.val (by omega), mul_one]
    apply CategoryTheory.Functor.ext
    · intro a b f
      have hf : f = homOfLE (leOfHom f) := Subsingleton.elim _ _
      rw [hf, hall (b.val - a.val) a b (leOfHom f) rfl]
      simp
      rfl
    · intro _; rfl
  exact Subtype.ext ((htriv x).trans (htriv y).symm)

/-! ### Part 5: Shifted ordinary cohomology isomorphism -/

private theorem mooreZ_subsingleton_of_ne_one (G : Type u) [CommGroup G] {m : ℤ} (hm : m ≠ 1) :
    Subsingleton (mooreZ G m) := by
  cases m with
  | ofNat k =>
    cases k with
    | zero =>
      have := moore0_subsingleton G
      exact ⟨fun a b => by
        change Additive.ofMul (Additive.toMul a) = Additive.ofMul (Additive.toMul b)
        exact congrArg Additive.ofMul (Subsingleton.elim _ _)⟩
    | succ k =>
      cases k with
      | zero => exact absurd rfl hm
      | succ r =>
        have := moore_ge2_subsingleton G (r + 2) (by omega)
        exact ⟨fun a b => by
          change Additive.ofMul (Additive.toMul a) = Additive.ofMul (Additive.toMul b)
          exact congrArg Additive.ofMul (Subsingleton.elim _ _)⟩
  | negSucc _ =>
    exact inferInstanceAs (Subsingleton PUnit.{u + 1})

private theorem mooreZBoundary_eq_zero (G : Type u) [CommGroup G] (m : ℤ) :
    mooreZBoundary G m = 0 := by
  ext x
  by_cases hm : m = 1
  · subst hm
    have := mooreZ_subsingleton_of_ne_one G (m := (1 : ℤ) - 1) (by omega)
    exact Subsingleton.elim _ _
  · have := mooreZ_subsingleton_of_ne_one G hm
    rw [Subsingleton.elim x 0, map_zero, AddMonoidHom.zero_apply]

private theorem cochainSign_mul_self (n : ℤ) : cochainSign n * cochainSign n = 1 := by
  unfold cochainSign
  split_ifs <;> norm_num

private theorem cochainSign_neg_cancel {A : Type u} [AddCommGroup A] (n : ℤ) (a : A) :
    -(cochainSign n • -(cochainSign n • a)) = a := by
  unfold cochainSign
  split_ifs <;> simp

private theorem mooreZCast_apply_trans {G : Type u} [CommGroup G] {a b c : ℤ}
    (h₁ : a = b) (h₂ : b = c) (x : mooreZ G a) :
    mooreZCast h₂ (mooreZCast h₁ x) = mooreZCast (h₁.trans h₂) x := by
  subst h₁
  subst h₂
  rfl

private theorem mooreZCast_rfl {G : Type u} [CommGroup G] {a : ℤ} (x : mooreZ G a) :
    mooreZCast (rfl : a = a) x = x :=
  rfl

private theorem homCochainsCast_apply {C : NonnegChainComplex.{u}} {G : Type u} [CommGroup G]
    {a b : ℤ} (h : a = b) (φ : homCochains C G a) (k : ℕ) (x : C.obj k) :
    homCochainsCast h φ k x = mooreZCast (by omega : (k : ℤ) - a = (k : ℤ) - b) (φ k x) := by
  subst h
  rfl

private def addEquivOfSubsingleton {A B : Type u} [AddCommGroup A] [AddCommGroup B]
    [Subsingleton A] [Subsingleton B] : A ≃+ B where
  toFun _ := 0
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_add' _ _ := (add_zero 0).symm

private def mooreZOneEquiv (G : Type u) [CommGroup G] : mooreZ G 1 ≃+ Additive G where
  toFun x := Additive.ofMul (moore1Equiv G (Additive.toMul x))
  invFun g := Additive.ofMul ((moore1Equiv G).symm (Additive.toMul g))
  left_inv x := congrArg Additive.ofMul ((moore1Equiv G).left_inv (Additive.toMul x))
  right_inv g := congrArg Additive.ofMul ((moore1Equiv G).right_inv (Additive.toMul g))
  map_add' x y := congrArg Additive.ofMul ((moore1Equiv G).map_mul (Additive.toMul x) (Additive.toMul y))

private def cochainEquivOfNat (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G]
    (m : ℕ) (n : ℤ) (hn : n + 1 = (m : ℤ)) :
    homCochains C G n ≃+ (C.obj m →+ Additive G) where
  toFun φ :=
    (mooreZOneEquiv G).toAddMonoidHom.comp
      ((mooreZCast (by omega : (m : ℤ) - n = 1)).comp (φ m))
  invFun ψ k :=
    if hk : k = m then
      (mooreZCast (by omega : (1 : ℤ) = (k : ℤ) - n)).comp
        ((mooreZOneEquiv G).symm.toAddMonoidHom.comp (hk ▸ ψ))
    else 0
  left_inv φ := by
    funext k
    apply AddMonoidHom.ext
    intro x
    by_cases hk : k = m
    · subst hk
      simp only [dite_true, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [AddEquiv.symm_apply_apply, mooreZCast_apply_trans, mooreZCast_rfl]
    · simp only [dif_neg hk, AddMonoidHom.zero_apply]
      have := mooreZ_subsingleton_of_ne_one G (m := (k : ℤ) - n) (by omega)
      exact Subsingleton.elim _ _
  right_inv ψ := by
    apply AddMonoidHom.ext
    intro x
    simp only [dite_true, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [mooreZCast_apply_trans, mooreZCast_rfl, AddEquiv.apply_symm_apply]
  map_add' φ ψ := by
    ext x
    simp [map_add]

private theorem spectrum_iso_ordinary (C : NonnegChainComplex.{u}) (G : Type u) [CommGroup G]
    (n : ℤ) :
    Nonempty (spectrumCohomology C G n ≃+ ordinaryCohomology C G (n + 1)) := by
  cases hnp : n + 1 with
  | negSucc r =>
    have hsub : Subsingleton (homCochains C G n) := by
      refine ⟨fun φ ψ => ?_⟩
      funext k
      ext x
      have := mooreZ_subsingleton_of_ne_one G (m := (k : ℤ) - n) (by omega)
      exact Subsingleton.elim _ _
    have : Subsingleton (homCocycles C G n) :=
      ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
    have : Subsingleton (spectrumCohomology C G n) :=
      ⟨fun a b => Quotient.inductionOn₂' a b (fun x y => congrArg QuotientAddGroup.mk (Subsingleton.elim x y))⟩
    have : Subsingleton (ordinaryCohomology C G (Int.negSucc r)) :=
      inferInstanceAs (Subsingleton PUnit.{u + 1})
    exact ⟨addEquivOfSubsingleton⟩
  | ofNat m =>
    have hnp' : n + 1 = (m : ℤ) := hnp
    let Φ := cochainEquivOfNat C G m n hnp'
    have hmem_cocycle : ∀ φ : homCochains C G n,
        φ ∈ homCocycles C G n ↔ Φ φ ∈ ordinaryCocycles C G m := by
      intro φ
      change homCoboundary C G n φ = 0 ↔ ordinaryCoboundary C G m (Φ φ) = 0
      constructor
      · intro h0
        ext x
        have hk := congrArg (fun f : homCochains C G (n + 1) => f (m + 1) x) h0
        simp only [homCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.sub_apply,
          AddMonoidHom.comp_apply, AddMonoidHom.zsmul_apply, mooreZBoundary_eq_zero,
          AddMonoidHom.zero_apply, map_zero, zero_sub, Pi.zero_apply, neg_eq_zero] at hk
        have hsign : (mooreZCast (by omega : (m : ℤ) - n = ((m + 1 : ℕ) : ℤ) - (n + 1)))
            (φ m (C.d m x)) = 0 := by
          have h1 := congrArg (fun z => cochainSign n • z) hk
          rw [← mul_zsmul, cochainSign_mul_self, one_zsmul, zsmul_zero] at h1
          exact h1
        have hcast : mooreZCast (by omega : (m : ℤ) - n = 1) (φ m (C.d m x)) = 0 := by
          have h2 := congrArg (mooreZCast (by omega : ((m + 1 : ℕ) : ℤ) - (n + 1) = 1)) hsign
          rw [mooreZCast_apply_trans, map_zero] at h2
          exact h2
        change (mooreZOneEquiv G) (mooreZCast _ (φ m (C.d m x))) = 0
        rw [hcast, map_zero]
      · intro h0
        funext k
        ext x
        cases k with
        | zero =>
          simp [homCoboundary, mooreZBoundary_eq_zero]
        | succ k =>
          by_cases hkm : k = m
          · subst k
            have hx : (mooreZOneEquiv G) (mooreZCast (by omega : (m : ℤ) - n = 1) (φ m (C.d m x))) = 0 :=
              congrArg (fun f : C.obj (m + 1) →+ Additive G => f x) h0
            have hcast : mooreZCast (by omega : (m : ℤ) - n = 1) (φ m (C.d m x)) = 0 :=
              (mooreZOneEquiv G).injective (hx.trans (map_zero _).symm)
            have hcast2 :
                mooreZCast (by omega : (m : ℤ) - n = ((m + 1 : ℕ) : ℤ) - (n + 1)) (φ m (C.d m x)) = 0 := by
              have h2 := congrArg (mooreZCast (by omega : (1 : ℤ) = ((m + 1 : ℕ) : ℤ) - (n + 1))) hcast
              rw [mooreZCast_apply_trans, map_zero] at h2
              exact h2
            simp only [homCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.sub_apply,
              AddMonoidHom.comp_apply, AddMonoidHom.zsmul_apply, mooreZBoundary_eq_zero,
              AddMonoidHom.zero_apply, map_zero, zero_sub, Pi.zero_apply]
            rw [hcast2, zsmul_zero, neg_zero]
          · have := mooreZ_subsingleton_of_ne_one G (m := ((k + 1 : ℕ) : ℤ) - (n + 1)) (by omega)
            exact Subsingleton.elim _ _
    let ZEquiv : homCocycles C G n ≃+ ordinaryCocycles C G m :=
      { toFun := fun z => ⟨Φ z.1, (hmem_cocycle z.1).mp z.2⟩
        invFun := fun w => ⟨Φ.symm w.1, (hmem_cocycle (Φ.symm w.1)).mpr (by rw [Φ.apply_symm_apply]; exact w.2)⟩
        left_inv := fun z => Subtype.ext (Φ.left_inv z.1)
        right_inv := fun w => Subtype.ext (Φ.right_inv w.1)
        map_add' := fun z₁ z₂ => Subtype.ext (Φ.map_add z₁.1 z₂.1) }
    have hmem_coboundary : ∀ z : homCocycles C G n,
        z ∈ homCoboundaries C G n ↔ ZEquiv z ∈ ordinaryCoboundaries C G m := by
      intro z
      cases m with
      | zero =>
        change z.1 ∈ ((homCochainsCast (by omega)).comp (homCoboundary C G (n - 1))).range ↔
          ZEquiv z = 0
        have hsub_prev : Subsingleton (homCochains C G (n - 1)) := by
          refine ⟨fun φ ψ => ?_⟩
          funext k
          ext x
          have := mooreZ_subsingleton_of_ne_one G (m := (k : ℤ) - (n - 1)) (by omega)
          exact Subsingleton.elim _ _
        constructor
        · rintro ⟨ψ, hψ⟩
          have hψ0 : ψ = 0 := Subsingleton.elim ψ 0
          subst hψ0
          rw [map_zero] at hψ
          apply Subtype.ext
          change Φ z.1 = 0
          rw [← hψ, map_zero]
        · intro hz0
          refine ⟨0, ?_⟩
          rw [map_zero]
          have hΦ0 : Φ z.1 = 0 := congrArg Subtype.val hz0
          exact (Φ.injective (hΦ0.trans (map_zero Φ).symm)).symm
      | succ r =>
        let Ψ := cochainEquivOfNat C G r (n - 1) (by omega)
        change z.1 ∈ ((homCochainsCast (by omega)).comp (homCoboundary C G (n - 1))).range ↔
          Φ z.1 ∈ (ordinaryCoboundary C G r).range
        constructor
        · rintro ⟨ψ, hψ⟩
          refine ⟨-(cochainSign (n - 1) • Ψ ψ), ?_⟩
          ext x
          have hx := congrArg (fun f : homCochains C G n => f (r + 1) x) hψ
          rw [AddMonoidHom.comp_apply, homCochainsCast_apply] at hx
          simp only [homCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.sub_apply,
            AddMonoidHom.comp_apply, AddMonoidHom.zsmul_apply, mooreZBoundary_eq_zero,
            AddMonoidHom.zero_apply, map_zero, zero_sub] at hx
          have h1 := congrArg (mooreZCast (by omega : ((r + 1 : ℕ) : ℤ) - n = 1)) hx
          rw [mooreZCast_apply_trans, map_neg, map_zsmul, mooreZCast_apply_trans] at h1
          have h2 := congrArg (mooreZOneEquiv G) h1
          rw [map_neg, map_zsmul] at h2
          exact h2
        · rintro ⟨η, hη⟩
          refine ⟨Ψ.symm (-(cochainSign (n - 1) • η)), ?_⟩
          apply Φ.injective
          ext x
          rw [AddMonoidHom.comp_apply]
          change (mooreZOneEquiv G) (mooreZCast _ (homCochainsCast _ (homCoboundary C G (n - 1)
            (Ψ.symm (-(cochainSign (n - 1) • η)))) (r + 1) x)) = Φ z.1 x
          rw [homCochainsCast_apply]
          simp only [homCoboundary, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.sub_apply,
            AddMonoidHom.comp_apply, AddMonoidHom.zsmul_apply, mooreZBoundary_eq_zero,
            AddMonoidHom.zero_apply, map_zero, zero_sub]
          rw [mooreZCast_apply_trans, map_neg, map_zsmul, mooreZCast_apply_trans, map_neg, map_zsmul]
          have hΨ : (mooreZOneEquiv G) (mooreZCast (by omega : (r : ℤ) - (n - 1) = 1)
              ((Ψ.symm (-(cochainSign (n - 1) • η))) r (C.d r x))) =
              -(cochainSign (n - 1) • η (C.d r x)) :=
            congrArg (fun f : C.obj r →+ Additive G => f (C.d r x))
              (Ψ.apply_symm_apply (-(cochainSign (n - 1) • η)))
          rw [hΨ, cochainSign_neg_cancel]
          exact congrArg (fun f : C.obj (r + 1) →+ Additive G => f x) hη
    let toHom : (homCocycles C G n ⧸ homCoboundaries C G n) →+
        (ordinaryCocycles C G m ⧸ ordinaryCoboundaries C G m) :=
      QuotientAddGroup.lift (homCoboundaries C G n)
        ((QuotientAddGroup.mk' (ordinaryCoboundaries C G m)).comp ZEquiv.toAddMonoidHom)
        (fun z hz => (QuotientAddGroup.eq_zero_iff (ZEquiv z)).mpr ((hmem_coboundary z).mp hz))
    let invHom : (ordinaryCocycles C G m ⧸ ordinaryCoboundaries C G m) →+
        (homCocycles C G n ⧸ homCoboundaries C G n) :=
      QuotientAddGroup.lift (ordinaryCoboundaries C G m)
        ((QuotientAddGroup.mk' (homCoboundaries C G n)).comp ZEquiv.symm.toAddMonoidHom)
        (fun w hw => (QuotientAddGroup.eq_zero_iff (ZEquiv.symm w)).mpr (by
          rw [hmem_coboundary, ZEquiv.apply_symm_apply]
          exact hw))
    refine ⟨{
      toFun := toHom
      invFun := invHom
      left_inv := fun q => Quotient.inductionOn' q (fun z =>
        congrArg QuotientAddGroup.mk (ZEquiv.symm_apply_apply z))
      right_inv := fun q => Quotient.inductionOn' q (fun w =>
        congrArg QuotientAddGroup.mk (ZEquiv.apply_symm_apply w))
      map_add' := toHom.map_add }⟩

end OMA.P_mo_105261

open OMA.S_mo_105261 OMA.P_mo_105261 in
theorem OMA.solution : type_of% @OMA.S_mo_105261.main := by
  refine ⟨fun G _ => monoidal_iff_comm G, ?_, no_monoidal_S3, ?_, ?_⟩
  · intro G _
    exact ⟨⟨permutativeMonoidal G, permutativeSymmetric G, permutative_isPermutative G⟩,
      fun M S hP => permutative_unique G M S hP⟩
  · intro G _
    exact ⟨fun φ x y => nerve_map_mul G φ x y, moore0_subsingleton G, ⟨moore1Equiv G⟩,
      moore_ge2_subsingleton G⟩
  · intro G _ C n
    refine ⟨spectrum_iso_ordinary C G n, ?_⟩
    have h := spectrum_iso_ordinary C G (-n)
    have heq : -n + 1 = 1 - n := by omega
    rw [heq] at h
    exact h
