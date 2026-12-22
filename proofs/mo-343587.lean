import OMAStatements.S_mo_343587

namespace OMA.Mo343587

open OMA.S_mo_343587

/-! ## Part 1: Eckmann-Hilton (`k = 0, n = 1, m = 2`) -/

private theorem part1 {α : Type} (mul₁ mul₂ : α → α → α) (e₁ e₂ : α)
    (hl₁ : ∀ x, mul₁ e₁ x = x) (hr₁ : ∀ x, mul₁ x e₁ = x)
    (hl₂ : ∀ x, mul₂ e₂ x = x) (hr₂ : ∀ x, mul₂ x e₂ = x)
    (inter : ∀ a b c d, mul₂ (mul₁ a b) (mul₁ c d) = mul₁ (mul₂ a c) (mul₂ b d)) :
    e₁ = e₂ ∧
    (∀ a b, mul₁ a b = mul₂ a b) ∧
    (∀ a b c, mul₁ (mul₁ a b) c = mul₁ a (mul₁ b c)) ∧
    (∀ a b, mul₁ a b = mul₁ b a) := by
  have he : e₁ = e₂ := by
    calc e₁ = mul₁ e₁ e₁ := (hl₁ e₁).symm
      _ = mul₁ (mul₂ e₁ e₂) (mul₂ e₂ e₁) := by rw [hr₂ e₁, hl₂ e₁]
      _ = mul₂ (mul₁ e₁ e₂) (mul₁ e₂ e₁) := (inter e₁ e₂ e₂ e₁).symm
      _ = mul₂ e₂ e₂ := by rw [hl₁ e₂, hr₁ e₂]
      _ = e₂ := hl₂ e₂
  have hmul : ∀ a b, mul₁ a b = mul₂ a b := by
    intro a b
    calc mul₁ a b = mul₁ (mul₂ a e₂) (mul₂ e₂ b) := by rw [hr₂ a, hl₂ b]
      _ = mul₂ (mul₁ a e₂) (mul₁ e₂ b) := (inter a e₂ e₂ b).symm
      _ = mul₂ a b := by rw [← he, hr₁ a, hl₁ b]
  have hcomm : ∀ a b, mul₁ a b = mul₁ b a := by
    intro a b
    calc mul₁ a b = mul₁ (mul₂ e₂ a) (mul₂ b e₂) := by rw [hl₂ a, hr₂ b]
      _ = mul₂ (mul₁ e₂ b) (mul₁ a e₂) := (inter e₂ b a e₂).symm
      _ = mul₂ b a := by rw [← he, hl₁ b, hr₁ a]
      _ = mul₁ b a := (hmul b a).symm
  have hassoc : ∀ a b c, mul₁ (mul₁ a b) c = mul₁ a (mul₁ b c) := by
    intro a b c
    calc mul₁ (mul₁ a b) c = mul₂ (mul₁ a b) (mul₁ e₁ c) := by rw [hmul, hl₁ c]
      _ = mul₁ (mul₂ a e₁) (mul₂ b c) := inter a b e₁ c
      _ = mul₁ a (mul₁ b c) := by rw [he, hr₂ a, ← hmul b c]
  exact ⟨he, hmul, hassoc, hcomm⟩

/-! ## Part 2: Non-associative unital magma on `Fin 3` (`k = 0, n = 0, m = 2`) -/

private theorem part2 :
    ∃ (mul : Fin 3 → Fin 3 → Fin 3),
      (∀ x, mul ⟨0, by omega⟩ x = x) ∧
      (∀ x, mul x ⟨0, by omega⟩ = x) ∧
      ∃ a b c, mul (mul a b) c ≠ mul a (mul b c) := by
  let mul : Fin 3 → Fin 3 → Fin 3 := fun x y =>
    if x.val = 0 then y
    else if y.val = 0 then x
    else if x.val = 1 ∧ y.val = 1 then ⟨2, by omega⟩
    else ⟨1, by omega⟩
  refine ⟨mul, ?_, ?_, ⟨1, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_⟩
  · intro x; simp [mul]
  · intro x
    match x with
    | ⟨0, _⟩ => simp [mul]
    | ⟨1, _⟩ => simp [mul]
    | ⟨2, _⟩ => simp [mul]
    | ⟨k + 3, hk⟩ => omega
  · decide

/-! ## Part 3: Drinfeld Center Splitting Theorem (`k = 1`) -/

private def braidToSec (C : MonCat) (β : Braiding C) : MonoidalSection C where
  hb X :=
    { hom := β.braid X
      inv := β.braidInv X
      hom_inv := β.braid_inv X
      inv_hom := β.inv_braid X
      nat := fun f => β.nat (C.id X) f
      hex := β.hex2 X }
  map_comm f Z := β.nat f (C.id Z)
  tensor_hb := β.hex1

private def secToBraid (C : MonCat) (s : MonoidalSection C) : Braiding C where
  braid X Y := (s.hb X).hom Y
  braidInv X Y := (s.hb X).inv Y
  braid_inv X Y := (s.hb X).hom_inv Y
  inv_braid X Y := (s.hb X).inv_hom Y
  nat {X₁ Y₁ X₂ Y₂} f g := by
    have h1 : C.tensorHom f g = C.comp (C.tensorHom f (C.id Y₂)) (C.tensorHom (C.id X₁) g) := by
      rw [← C.tensorHom_comp, C.comp_id, C.id_comp]
    have h2 : C.tensorHom g f = C.comp (C.tensorHom (C.id Y₂) f) (C.tensorHom g (C.id X₁)) := by
      rw [← C.tensorHom_comp, C.id_comp, C.comp_id]
    rw [h1, h2, ← C.comp_assoc, s.map_comm f Y₂, C.comp_assoc, (s.hb X₁).nat g, ← C.comp_assoc]
  hex1 := s.tensor_hb
  hex2 X := (s.hb X).hex

private theorem part3 (C : MonCat) :
    ∃ (toSec : Braiding C → MonoidalSection C)
      (toBraid : MonoidalSection C → Braiding C),
      (∀ β, toBraid (toSec β) = β) ∧
      (∀ s, toSec (toBraid s) = s) :=
  ⟨braidToSec C, secToBraid C, fun β => by cases β; rfl, fun s => by cases s; rfl⟩

/-! ## Part 4: Unit Half-Braiding, Tensor Half-Braiding, and Canonical Braiding in `Z(C)` -/

private theorem assocInv_nat (C : MonCat) {X₁ Y₁ X₂ Y₂ X₃ Y₃ : C.Obj}
    (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) (h : C.Hom X₃ Y₃) :
    C.comp (C.assocInv Y₁ Y₂ Y₃) (C.tensorHom f (C.tensorHom g h)) =
      C.comp (C.tensorHom (C.tensorHom f g) h) (C.assocInv X₁ X₂ X₃) := by
  have h1 := congrArg (fun k => C.comp (C.assocInv Y₁ Y₂ Y₃) (C.comp k (C.assocInv X₁ X₂ X₃)))
    (C.assoc_nat f g h)
  simp only [C.comp_assoc] at h1
  rw [C.inv_assoc, C.comp_id] at h1
  rw [← C.comp_assoc (C.assocInv Y₁ Y₂ Y₃), C.assoc_inv, C.id_comp] at h1
  exact h1.symm

private theorem runitInv_nat (C : MonCat) {X Y : C.Obj} (f : C.Hom X Y) :
    C.comp (C.runitInv Y) f = C.comp (C.tensorHom f (C.id C.unit)) (C.runitInv X) := by
  have h1 := congrArg (fun k => C.comp (C.runitInv Y) (C.comp k (C.runitInv X))) (C.runit_nat f)
  simp only [C.comp_assoc] at h1
  rw [C.inv_runit, C.comp_id] at h1
  rw [← C.comp_assoc (C.runitInv Y), C.runit_inv, C.id_comp] at h1
  exact h1.symm

private theorem pentagon_inv (C : MonCat) (W X Y Z : C.Obj) :
    C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z)) =
      C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
        (C.comp (C.assocInv W (C.tensor X Y) Z) (C.tensorHom (C.id W) (C.assocInv X Y Z))) := by
  have hp := C.pentagon W X Y Z
  have hL : C.comp (C.assocInv (C.tensor W X) Y Z)
      (C.comp (C.assocInv W X (C.tensor Y Z))
        (C.comp (C.assoc W X (C.tensor Y Z)) (C.assoc (C.tensor W X) Y Z))) =
      C.id (C.tensor (C.tensor (C.tensor W X) Y) Z) := by
    rw [← C.comp_assoc (C.assocInv W X (C.tensor Y Z)), C.assoc_inv, C.id_comp, C.assoc_inv]
  have hR : C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
      (C.comp (C.assocInv W (C.tensor X Y) Z)
        (C.comp (C.tensorHom (C.id W) (C.assocInv X Y Z))
          (C.comp (C.tensorHom (C.id W) (C.assoc X Y Z))
            (C.comp (C.assoc W (C.tensor X Y) Z) (C.tensorHom (C.assoc W X Y) (C.id Z)))))) =
      C.id (C.tensor (C.tensor (C.tensor W X) Y) Z) := by
    rw [← C.comp_assoc (C.tensorHom (C.id W) (C.assocInv X Y Z)),
        ← C.tensorHom_comp, C.id_comp, C.assoc_inv, C.tensorHom_id, C.id_comp,
        ← C.comp_assoc (C.assocInv W (C.tensor X Y) Z), C.assoc_inv, C.id_comp,
        ← C.tensorHom_comp, C.assoc_inv, C.id_comp, C.tensorHom_id]
  -- Standard uniqueness of left inverse:
  -- Let f = assoc W X (Y ⊗ Z) ∘ assoc (W ⊗ X) Y Z, g1 = LHS, g2 = RHS.
  -- Since g1 ∘ f = id and g2 ∘ f = id and f has right inverse g1_r = ..., we just compose on the right with g1!
  have hfg1 : C.comp (C.comp (C.assoc W X (C.tensor Y Z)) (C.assoc (C.tensor W X) Y Z))
      (C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z))) =
      C.id (C.tensor W (C.tensor X (C.tensor Y Z))) := by
    rw [C.comp_assoc, ← C.comp_assoc (C.assoc (C.tensor W X) Y Z), C.inv_assoc, C.id_comp, C.inv_assoc]
  calc C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z))
      = C.comp (C.id _) (C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z))) :=
        (C.id_comp _).symm
    _ = C.comp (C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
          (C.comp (C.assocInv W (C.tensor X Y) Z)
            (C.comp (C.tensorHom (C.id W) (C.assocInv X Y Z))
              (C.comp (C.tensorHom (C.id W) (C.assoc X Y Z))
                (C.comp (C.assoc W (C.tensor X Y) Z) (C.tensorHom (C.assoc W X Y) (C.id Z)))))))
          (C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z))) := by rw [hR]
    _ = C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
          (C.comp (C.assocInv W (C.tensor X Y) Z)
            (C.comp (C.tensorHom (C.id W) (C.assocInv X Y Z))
              (C.comp (C.comp (C.assoc W X (C.tensor Y Z)) (C.assoc (C.tensor W X) Y Z))
                (C.comp (C.assocInv (C.tensor W X) Y Z) (C.assocInv W X (C.tensor Y Z)))))) := by
        rw [← hp]; simp only [C.comp_assoc]
    _ = C.comp (C.tensorHom (C.assocInv W X Y) (C.id Z))
          (C.comp (C.assocInv W (C.tensor X Y) Z) (C.tensorHom (C.id W) (C.assocInv X Y Z))) := by
        rw [hfg1, C.comp_id]

private def unitHB (C : MonCat) : HalfBraiding C C.unit where
  hom Y := C.comp (C.runitInv Y) (C.lunit Y)
  inv Y := C.comp (C.lunitInv Y) (C.runit Y)
  hom_inv Y := by
    rw [C.comp_assoc, ← C.comp_assoc (C.runit Y), C.inv_runit, C.id_comp, C.lunit_inv]
  inv_hom Y := by
    rw [C.comp_assoc, ← C.comp_assoc (C.lunit Y), C.inv_lunit, C.id_comp, C.runit_inv]
  nat {Y Z} f := by
    rw [C.comp_assoc, C.lunit_nat, ← C.comp_assoc, runitInv_nat, C.comp_assoc]
  hex Y Z := by
    -- We want: runitInv (Y ⊗ Z) ∘ lunit (Y ⊗ Z) =
    --   assocInv Y Z I ∘ (id Y ⊗ (runitInv Z ∘ lunit Z)) ∘ assoc Y I Z ∘ ((runitInv Y ∘ lunit Y) ⊗ id Z) ∘ assocInv I Y Z
    have h1 : C.tensorHom (C.comp (C.runitInv Y) (C.lunit Y)) (C.id Z) =
        C.comp (C.tensorHom (C.runitInv Y) (C.id Z)) (C.tensorHom (C.lunit Y) (C.id Z)) := by
      rw [← C.tensorHom_comp, C.id_comp]
    have h2 : C.tensorHom (C.id Y) (C.comp (C.runitInv Z) (C.lunit Z)) =
        C.comp (C.tensorHom (C.id Y) (C.runitInv Z)) (C.tensorHom (C.id Y) (C.lunit Z)) := by
      rw [← C.tensorHom_comp, C.id_comp]
    have htri : C.comp (C.tensorHom (C.id Y) (C.lunit Z))
        (C.comp (C.assoc Y C.unit Z) (C.tensorHom (C.runitInv Y) (C.id Z))) =
        C.id (C.tensor Y Z) := by
      rw [← C.comp_assoc, C.triangle, ← C.tensorHom_comp, C.inv_runit, C.id_comp, C.tensorHom_id]
    have hrunit : C.comp (C.assocInv Y Z C.unit) (C.tensorHom (C.id Y) (C.runitInv Z)) =
        C.runitInv (C.tensor Y Z) := by
      have hr := congrArg (fun k => C.comp (C.assocInv Y Z C.unit)
        (C.comp (C.tensorHom (C.id Y) (C.runitInv Z)) (C.comp k (C.runitInv (C.tensor Y Z)))))
        (C.runit_tensor Y Z)
      simp only [C.comp_assoc] at hr
      rw [C.inv_runit, C.comp_id] at hr
      rw [← C.comp_assoc (C.tensorHom (C.id Y) (C.runitInv Z)),
          ← C.tensorHom_comp, C.id_comp, C.runit_inv, C.tensorHom_id, C.id_comp,
          ← C.comp_assoc (C.assocInv Y Z C.unit), C.assoc_inv, C.id_comp] at hr
      exact hr.symm
    rw [h1, h2]
    simp only [C.comp_assoc]
    rw [C.lunit_tensor]
    rw [← C.comp_assoc (C.tensorHom (C.id Y) (C.lunit Z)),
        ← C.comp_assoc (C.comp (C.tensorHom (C.id Y) (C.lunit Z)) (C.assoc Y C.unit Z))]
    have htri' : C.comp (C.comp (C.tensorHom (C.id Y) (C.lunit Z)) (C.assoc Y C.unit Z))
        (C.tensorHom (C.runitInv Y) (C.id Z)) = C.id (C.tensor Y Z) := by
      rw [C.comp_assoc]; exact htri
    rw [htri', C.id_comp, ← C.comp_assoc, hrunit]

private def tensorHB (C : MonCat) (A B : CenterObj C) : HalfBraiding C (C.tensor A.obj B.obj) where
  hom Z :=
    C.comp (C.assoc Z A.obj B.obj)
      (C.comp (C.tensorHom (A.hb.hom Z) (C.id B.obj))
        (C.comp (C.assocInv A.obj Z B.obj)
          (C.comp (C.tensorHom (C.id A.obj) (B.hb.hom Z)) (C.assoc A.obj B.obj Z))))
  inv Z :=
    C.comp (C.assocInv A.obj B.obj Z)
      (C.comp (C.tensorHom (C.id A.obj) (B.hb.inv Z))
        (C.comp (C.assoc A.obj Z B.obj)
          (C.comp (C.tensorHom (A.hb.inv Z) (C.id B.obj)) (C.assocInv Z A.obj B.obj))))
  hom_inv Z := by
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.assocInv Z A.obj B.obj), C.assoc_inv, C.id_comp]
    rw [← C.comp_assoc (C.tensorHom (A.hb.inv Z) (C.id B.obj)),
        ← C.tensorHom_comp, A.hb.hom_inv, C.id_comp, C.tensorHom_id, C.id_comp]
    rw [← C.comp_assoc (C.assoc A.obj Z B.obj), C.inv_assoc, C.id_comp]
    rw [← C.comp_assoc (C.tensorHom (C.id A.obj) (B.hb.inv Z)),
        ← C.tensorHom_comp, C.id_comp, B.hb.hom_inv, C.tensorHom_id, C.id_comp]
    exact C.assoc_inv A.obj B.obj Z
  inv_hom Z := by
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.assoc A.obj B.obj Z), C.inv_assoc, C.id_comp]
    rw [← C.comp_assoc (C.tensorHom (C.id A.obj) (B.hb.hom Z)),
        ← C.tensorHom_comp, C.id_comp, B.hb.inv_hom, C.tensorHom_id, C.id_comp]
    rw [← C.comp_assoc (C.assocInv A.obj Z B.obj), C.assoc_inv, C.id_comp]
    rw [← C.comp_assoc (C.tensorHom (A.hb.hom Z) (C.id B.obj)),
        ← C.tensorHom_comp, A.hb.inv_hom, C.id_comp, C.tensorHom_id, C.id_comp]
    exact C.inv_assoc Z A.obj B.obj
  nat {Y Z} f := by
    have hidAB : C.id (C.tensor A.obj B.obj) = C.tensorHom (C.id A.obj) (C.id B.obj) :=
      (C.tensorHom_id A.obj B.obj).symm
    rw [hidAB]
    simp only [C.comp_assoc]
    rw [C.assoc_nat (C.id A.obj) (C.id B.obj) f]
    rw [← C.comp_assoc (C.tensorHom (C.id A.obj) (B.hb.hom Z)),
        ← C.tensorHom_comp, C.id_comp, B.hb.nat f]
    have hB : C.tensorHom (C.id A.obj) (C.comp (C.tensorHom f (C.id B.obj)) (B.hb.hom Y)) =
        C.comp (C.tensorHom (C.id A.obj) (C.tensorHom f (C.id B.obj)))
          (C.tensorHom (C.id A.obj) (B.hb.hom Y)) := by
      rw [← C.tensorHom_comp, C.id_comp]
    rw [hB, C.comp_assoc, ← C.comp_assoc (C.assocInv A.obj Z B.obj),
        assocInv_nat C (C.id A.obj) f (C.id B.obj), C.comp_assoc]
    rw [← C.comp_assoc (C.tensorHom (A.hb.hom Z) (C.id B.obj)),
        ← C.tensorHom_comp, A.hb.nat f, C.id_comp]
    have hA : C.tensorHom (C.comp (C.tensorHom f (C.id A.obj)) (A.hb.hom Y)) (C.id B.obj) =
        C.comp (C.tensorHom (C.tensorHom f (C.id A.obj)) (C.id B.obj))
          (C.tensorHom (A.hb.hom Y) (C.id B.obj)) := by
      rw [← C.tensorHom_comp, C.id_comp]
    rw [hA, C.comp_assoc, ← C.comp_assoc (C.assoc Z A.obj B.obj),
        C.assoc_nat f (C.id A.obj) (C.id B.obj), C.comp_assoc]
  hex Y Z := by
    -- Shorthand for the two hexagons
    have hA := A.hb.hex Y Z
    have hB := B.hb.hex Y Z
    -- Rewrite LHS by expanding A.hb.hex and B.hb.hex
    rw [hA, hB]
    -- Helper: split tensorHom of a composition with id
    have thL : ∀ {X₁ X₂ X₃ W : C.Obj} (g : C.Hom X₂ X₃) (f : C.Hom X₁ X₂),
        C.tensorHom (C.comp g f) (C.id W) = C.comp (C.tensorHom g (C.id W)) (C.tensorHom f (C.id W)) := by
      intro _ _ _ _ g f; rw [← C.tensorHom_comp, C.id_comp]
    have thR : ∀ {W X₁ X₂ X₃ : C.Obj} (g : C.Hom X₂ X₃) (f : C.Hom X₁ X₂),
        C.tensorHom (C.id W) (C.comp g f) = C.comp (C.tensorHom (C.id W) g) (C.tensorHom (C.id W) f) := by
      intro _ _ _ _ g f; rw [← C.tensorHom_comp, C.id_comp]
    simp only [thL, thR, C.comp_assoc]
    -- Step 1 (front): assoc (Y⊗Z) A B ∘ (assocInv Y Z A ⊗ id B)
    --   = assocInv Y Z (A⊗B) ∘ (id Y ⊗ assoc Z A B) ∘ assoc Y (Z⊗A) B ∘ (id (Y⊗Z) ...)?
    -- From pentagon Y Z A B:
    --   assoc Y Z (A⊗B) ∘ assoc (Y⊗Z) A B = (id Y ⊗ assoc Z A B) ∘ assoc Y (Z⊗A) B ∘ (assoc Y Z A ⊗ id B)
    -- So assoc (Y⊗Z) A B ∘ (assocInv Y Z A ⊗ id B) = assocInv Y Z (A⊗B) ∘ (id Y ⊗ assoc Z A B) ∘ assoc Y (Z⊗A) B!
    have hfront : C.comp (C.assoc (C.tensor Y Z) A.obj B.obj)
        (C.tensorHom (C.assocInv Y Z A.obj) (C.id B.obj)) =
        C.comp (C.assocInv Y Z (C.tensor A.obj B.obj))
          (C.comp (C.tensorHom (C.id Y) (C.assoc Z A.obj B.obj)) (C.assoc Y (C.tensor Z A.obj) B.obj)) := by
      have hp := congrArg (fun k => C.comp (C.assocInv Y Z (C.tensor A.obj B.obj))
        (C.comp k (C.tensorHom (C.assocInv Y Z A.obj) (C.id B.obj)))) (C.pentagon Y Z A.obj B.obj)
      simp only [C.comp_assoc] at hp
      rw [← C.comp_assoc (C.assocInv Y Z (C.tensor A.obj B.obj)), C.assoc_inv, C.id_comp] at hp
      rw [← C.tensorHom_comp, C.inv_assoc, C.id_comp, C.tensorHom_id, C.comp_id] at hp
      exact hp
    -- Step 2 (back): (id A ⊗ assocInv B Y Z) ∘ assoc A B (Y⊗Z)
    --   = assocInv (A⊗B) Y Z? Wait:
    -- From pentagon A B Y Z:
    --   assoc A B (Y⊗Z) ∘ assoc (A⊗B) Y Z = (id A ⊗ assoc B Y Z) ∘ assoc A (B⊗Y) Z ∘ (assoc A B Y ⊗ id Z)
    -- So (id A ⊗ assocInv B Y Z) ∘ assoc A B (Y⊗Z) = assoc A (B⊗Y) Z ∘ (assoc A B Y ⊗ id Z) ∘ assocInv (A⊗B) Y Z!
    have hback : C.comp (C.tensorHom (C.id A.obj) (C.assocInv B.obj Y Z))
        (C.assoc A.obj B.obj (C.tensor Y Z)) =
        C.comp (C.assoc A.obj (C.tensor B.obj Y) Z)
          (C.comp (C.tensorHom (C.assoc A.obj B.obj Y) (C.id Z))
            (C.assocInv (C.tensor A.obj B.obj) Y Z)) := by
      have hp := congrArg (fun k => C.comp (C.tensorHom (C.id A.obj) (C.assocInv B.obj Y Z))
        (C.comp k (C.assocInv (C.tensor A.obj B.obj) Y Z))) (C.pentagon A.obj B.obj Y Z)
      simp only [C.comp_assoc] at hp
      rw [C.inv_assoc, C.comp_id] at hp
      rw [← C.comp_assoc (C.tensorHom (C.id A.obj) (C.assocInv B.obj Y Z)),
          ← C.tensorHom_comp, C.id_comp, C.assoc_inv, C.tensorHom_id, C.id_comp] at hp
      exact hp
    -- Step 3 (middle pentagon 1): (assocInv A Y Z ⊗ id B) ∘ assocInv A (Y⊗Z) B ∘ (id A ⊗ assocInv Y Z B)
    --   = assocInv (A⊗Y) Z B ∘ assocInv A Y (Z⊗B) ... wait:
    -- pentagon_inv A Y Z B says:
    --   assocInv (A⊗Y) Z B ∘ assocInv A Y (Z⊗B) = (assocInv A Y Z ⊗ id B) ∘ assocInv A (Y⊗Z) B ∘ (id A ⊗ assocInv Y Z B)!
    have hmid1 : C.comp (C.tensorHom (C.assocInv A.obj Y Z) (C.id B.obj))
        (C.comp (C.assocInv A.obj (C.tensor Y Z) B.obj) (C.tensorHom (C.id A.obj) (C.assocInv Y Z B.obj))) =
        C.comp (C.assocInv (C.tensor A.obj Y) Z B.obj) (C.assocInv A.obj Y (C.tensor Z B.obj)) :=
      (pentagon_inv C A.obj Y Z B.obj).symm
    -- Now apply hfront, hmid1, hback on LHS!
    rw [← C.comp_assoc (C.assoc (C.tensor Y Z) A.obj B.obj), hfront]
    simp only [C.comp_assoc]
    -- Slide assoc Y (Z⊗A) B past ((id Y ⊗ A.hom Z) ⊗ id B) using assoc_nat
    rw [← C.comp_assoc (C.assoc Y (C.tensor Z A.obj) B.obj),
        C.assoc_nat (C.id Y) (A.hb.hom Z) (C.id B.obj), C.comp_assoc]
    -- Next: assoc Y (A⊗Z) B ∘ (assoc Y A Z ⊗ id B)
    -- From pentagon Y A Z B:
    --   assoc Y A (Z⊗B) ∘ assoc (Y⊗A) Z B = (id Y ⊗ assoc A Z B) ∘ assoc Y (A⊗Z) B ∘ (assoc Y A Z ⊗ id B)
    -- So assoc Y (A⊗Z) B ∘ (assoc Y A Z ⊗ id B) = (id Y ⊗ assocInv A Z B) ∘ assoc Y A (Z⊗B) ∘ assoc (Y⊗A) Z B!
    have hmid2 : C.comp (C.assoc Y (C.tensor A.obj Z) B.obj)
        (C.tensorHom (C.assoc Y A.obj Z) (C.id B.obj)) =
        C.comp (C.tensorHom (C.id Y) (C.assocInv A.obj Z B.obj))
          (C.comp (C.assoc Y A.obj (C.tensor Z B.obj)) (C.assoc (C.tensor Y A.obj) Z B.obj)) := by
      have hp := congrArg (fun k => C.comp (C.tensorHom (C.id Y) (C.assocInv A.obj Z B.obj)) k)
        (C.pentagon Y A.obj Z B.obj)
      rw [← C.comp_assoc (C.tensorHom (C.id Y) (C.assocInv A.obj Z B.obj))
            (C.tensorHom (C.id Y) (C.assoc A.obj Z B.obj)),
          ← C.tensorHom_comp, C.id_comp, C.assoc_inv, C.tensorHom_id, C.id_comp] at hp
      exact hp.symm
    rw [← C.comp_assoc (C.assoc Y (C.tensor A.obj Z) B.obj), hmid2]
    simp only [C.comp_assoc]
    -- Slide assoc (Y⊗A) Z B past ((A.hom Y ⊗ id Z) ⊗ id B) using assoc_nat
    rw [← C.comp_assoc (C.assoc (C.tensor Y A.obj) Z B.obj),
        C.assoc_nat (A.hb.hom Y) (C.id Z) (C.id B.obj), C.comp_assoc]
    -- Now we have assoc (A⊗Y) Z B ∘ (assocInv A Y Z ⊗ id B) ∘ assocInv A (Y⊗Z) B ∘ (id A ⊗ assocInv Y Z B)
    -- Use hmid1!
    rw [← C.comp_assoc (C.assocInv A.obj (C.tensor Y Z) B.obj),
        ← C.comp_assoc (C.tensorHom (C.assocInv A.obj Y Z) (C.id B.obj)), hmid1]
    simp only [C.comp_assoc]
    rw [← C.comp_assoc (C.assoc (C.tensor A.obj Y) Z B.obj), C.inv_assoc, C.id_comp]
    -- Now we have (A.hom Y ⊗ id (Z⊗B)) ∘ assocInv A Y (Z⊗B) ∘ (id A ⊗ (id Y ⊗ B.hom Z))!
    -- Slide assocInv A Y (Z⊗B) past (id A ⊗ (id Y ⊗ B.hom Z)) using assocInv_nat
    rw [← C.comp_assoc (C.assocInv A.obj Y (C.tensor Z B.obj)),
        assocInv_nat C (C.id A.obj) (C.id Y) (B.hb.hom Z), C.comp_assoc]
    -- Commute (A.hom Y ⊗ id (Z⊗B)) and ((id A ⊗ id Y) ⊗ B.hom Z)!
    have hcomm : C.comp (C.tensorHom (A.hb.hom Y) (C.id (C.tensor Z B.obj)))
        (C.tensorHom (C.tensorHom (C.id A.obj) (C.id Y)) (B.hb.hom Z)) =
        C.comp (C.tensorHom (C.id (C.tensor Y A.obj)) (B.hb.hom Z))
          (C.tensorHom (A.hb.hom Y) (C.id (C.tensor B.obj Z))) := by
      rw [← C.tensorHom_comp, ← C.tensorHom_comp, C.tensorHom_id, C.comp_id, C.id_comp, C.id_comp, C.comp_id]
    rw [C.tensorHom_id Z B.obj, ← C.comp_assoc (C.tensorHom (A.hb.hom Y) (C.id (C.tensor Z B.obj))), hcomm]
    simp only [C.comp_assoc]
    -- Slide assoc Y A (Z⊗B) past (id (Y⊗A) ⊗ B.hom Z) using assoc_nat!
    rw [← C.tensorHom_id Y A.obj, ← C.comp_assoc (C.assoc Y A.obj (C.tensor Z B.obj)),
        C.assoc_nat (C.id Y) (C.id A.obj) (B.hb.hom Z), C.comp_assoc]
    -- Now we have: assoc Y A (B⊗Z) ∘ (A.hom Y ⊗ id (B⊗Z)) — wait, we want to match RHS!
    -- Let's also apply hback at the tail of LHS:
    rw [hback]
    -- Slide assocInv A Y (B⊗Z) ∘ (id A ⊗ assoc Y B Z) ∘ (id A ⊗ (B.hom Y ⊗ id Z)) ∘ assoc A (B⊗Y) Z!
    -- First, slide (id A ⊗ (B.hom Y ⊗ id Z)) past assoc A (B⊗Y) Z using ← assoc_nat:
    rw [← C.comp_assoc (C.tensorHom (C.id A.obj) (C.tensorHom (B.hb.hom Y) (C.id Z))),
        ← C.assoc_nat (C.id A.obj) (B.hb.hom Y) (C.id Z), C.comp_assoc]
    -- Now we have: assocInv A Y (B⊗Z) ∘ (id A ⊗ assoc Y B Z) ∘ assoc A (Y⊗B) Z!
    -- From pentagon A Y B Z:
    --   assoc A Y (B⊗Z) ∘ assoc (A⊗Y) B Z = (id A ⊗ assoc Y B Z) ∘ assoc A (Y⊗B) Z ∘ (assoc A Y B ⊗ id Z)
    -- So assocInv A Y (B⊗Z) ∘ (id A ⊗ assoc Y B Z) ∘ assoc A (Y⊗B) Z = assoc (A⊗Y) B Z ∘ (assocInv A Y B ⊗ id Z)!
    have hmid3 : C.comp (C.assocInv A.obj Y (C.tensor B.obj Z))
        (C.comp (C.tensorHom (C.id A.obj) (C.assoc Y B.obj Z)) (C.assoc A.obj (C.tensor Y B.obj) Z)) =
        C.comp (C.assoc (C.tensor A.obj Y) B.obj Z) (C.tensorHom (C.assocInv A.obj Y B.obj) (C.id Z)) := by
      have hp := congrArg (fun k => C.comp (C.assocInv A.obj Y (C.tensor B.obj Z))
        (C.comp k (C.tensorHom (C.assocInv A.obj Y B.obj) (C.id Z)))) (C.pentagon A.obj Y B.obj Z)
      simp only [C.comp_assoc] at hp
      rw [← C.comp_assoc (C.assocInv A.obj Y (C.tensor B.obj Z)), C.assoc_inv, C.id_comp] at hp
      rw [← C.tensorHom_comp, C.inv_assoc, C.id_comp, C.tensorHom_id, C.comp_id] at hp
      exact hp.symm
    rw [← C.comp_assoc (C.tensorHom (C.id A.obj) (C.assoc Y B.obj Z)),
        ← C.comp_assoc (C.assocInv A.obj Y (C.tensor B.obj Z)), hmid3]
    simp only [C.comp_assoc]
    -- Slide (A.hom Y ⊗ id (B⊗Z)) past assoc (A⊗Y) B Z using ← assoc_nat:
    rw [← C.tensorHom_id B.obj Z,
        ← C.comp_assoc (C.tensorHom (A.hb.hom Y) (C.tensorHom (C.id B.obj) (C.id Z))),
        ← C.assoc_nat (A.hb.hom Y) (C.id B.obj) (C.id Z), C.comp_assoc]
    -- Finally: assoc Y A (B⊗Z) ∘ assoc (Y⊗A) B Z = (id Y ⊗ assoc A B Z) ∘ assoc Y (A⊗B) Z ∘ (assoc Y A B ⊗ id Z)
    -- by C.pentagon Y A B Z!
    rw [← C.comp_assoc (C.assoc Y A.obj (C.tensor B.obj Z)), C.pentagon Y A.obj B.obj Z]
    simp only [C.comp_assoc]

private def centerBraidHom (C : MonCat) (A B : CenterObj C) :
    CenterHom C ⟨C.tensor A.obj B.obj, tensorHB C A B⟩ ⟨C.tensor B.obj A.obj, tensorHB C B A⟩ where
  val := A.hb.hom B.obj
  comm Z := by
    simp only [tensorHB]
    have hnat := A.hb.nat (B.hb.hom Z)
    rw [A.hb.hex Z B.obj, A.hb.hex B.obj Z] at hnat
    have h1 := congrArg (fun k => C.comp (C.assoc Z B.obj A.obj) (C.comp k (C.assoc A.obj B.obj Z))) hnat
    simp only [C.comp_assoc] at h1
    rw [← C.comp_assoc (C.assoc Z B.obj A.obj), C.inv_assoc, C.id_comp] at h1
    rw [C.assoc_inv, C.comp_id] at h1
    simp only [C.comp_assoc]
    exact h1.symm

private def centerBraidInv (C : MonCat) (A B : CenterObj C) :
    CenterHom C ⟨C.tensor B.obj A.obj, tensorHB C B A⟩ ⟨C.tensor A.obj B.obj, tensorHB C A B⟩ where
  val := A.hb.inv B.obj
  comm Z := by
    have hcomm := (centerBraidHom C A B).comm Z
    dsimp only [centerBraidHom] at hcomm
    have h1 := congrArg (fun k => C.comp (C.tensorHom (C.id Z) (A.hb.inv B.obj))
      (C.comp k (C.tensorHom (A.hb.inv B.obj) (C.id Z)))) hcomm
    simp only [C.comp_assoc] at h1
    rw [← C.tensorHom_comp, A.hb.inv_hom, C.id_comp, C.tensorHom_id, C.comp_id] at h1
    rw [← C.comp_assoc (C.tensorHom (C.id Z) (A.hb.inv B.obj)),
        ← C.tensorHom_comp, C.id_comp, A.hb.hom_inv, C.tensorHom_id, C.id_comp] at h1
    exact h1.symm

private theorem part4 (C : MonCat) :
    (∃ hbI : HalfBraiding C C.unit,
      ∀ Y, hbI.hom Y = C.comp (C.runitInv Y) (C.lunit Y)) ∧
    (∀ A B : CenterObj C,
      ∃ (hbAB : HalfBraiding C (C.tensor A.obj B.obj))
        (hbBA : HalfBraiding C (C.tensor B.obj A.obj))
        (cAB : CenterHom C ⟨C.tensor A.obj B.obj, hbAB⟩ ⟨C.tensor B.obj A.obj, hbBA⟩)
        (cBA : CenterHom C ⟨C.tensor B.obj A.obj, hbBA⟩ ⟨C.tensor A.obj B.obj, hbAB⟩),
        cAB.val = A.hb.hom B.obj ∧
        cBA.val = A.hb.inv B.obj ∧
        C.comp cBA.val cAB.val = C.id (C.tensor A.obj B.obj) ∧
        C.comp cAB.val cBA.val = C.id (C.tensor B.obj A.obj)) := by
  refine ⟨⟨unitHB C, fun _ => rfl⟩, fun A B =>
    ⟨tensorHB C A B, tensorHB C B A, centerBraidHom C A B, centerBraidInv C A B,
      rfl, rfl, A.hb.hom_inv B.obj, A.hb.inv_hom B.obj⟩⟩

/-! ## Part 5: Non-symmetric braided monoidal category on `Fin 4` -/

private structure Fin4Hom (a b : Fin 4) where
  eq : a = b
  phase : Fin 4

private def fin4Add (a b : Fin 4) : Fin 4 := ⟨(a.val + b.val) % 4, by omega⟩

private def fin4MonCat : MonCat where
  Obj := Fin 4
  Hom := Fin4Hom
  id X := ⟨rfl, ⟨0, by omega⟩⟩
  comp g f := ⟨f.eq.trans g.eq, fin4Add f.phase g.phase⟩
  id_comp f := by cases f with | mk eq ph => simp [fin4Add]; exact Fin.ext (Nat.mod_eq_of_lt ph.isLt)
  comp_id f := by cases f with | mk eq ph => simp [fin4Add]; exact Fin.ext (Nat.mod_eq_of_lt ph.isLt)
  comp_assoc h g f := by
    cases f; cases g; cases h
    simp only [Fin4Hom.mk.injEq, fin4Add, Fin.mk.injEq, true_and]
    omega
  unit := ⟨0, by omega⟩
  tensor := fin4Add
  tensorHom f g := ⟨by rw [f.eq, g.eq], fin4Add f.phase g.phase⟩
  tensorHom_id X Y := by simp [fin4Add]
  tensorHom_comp g₁ f₁ g₂ f₂ := by
    cases g₁; cases f₁; cases g₂; cases f₂
    dsimp only [fin4Add]; congr 1; apply Fin.ext; dsimp only; omega
  assoc X Y Z := ⟨Fin.ext (by dsimp [fin4Add]; omega), ⟨0, by omega⟩⟩
  assocInv X Y Z := ⟨Fin.ext (by dsimp [fin4Add]; omega), ⟨0, by omega⟩⟩
  assoc_inv X Y Z := by simp [fin4Add]
  inv_assoc X Y Z := by simp [fin4Add]
  assoc_nat f g h := by
    cases f; cases g; cases h
    dsimp only [fin4Add]; congr 1; apply Fin.ext; dsimp only; omega
  lunit X := ⟨Fin.ext (by dsimp [fin4Add]; omega), ⟨0, by omega⟩⟩
  lunitInv X := ⟨Fin.ext (by dsimp [fin4Add]; omega), ⟨0, by omega⟩⟩
  lunit_inv X := by simp [fin4Add]
  inv_lunit X := by simp [fin4Add]
  lunit_nat f := by
    cases f
    dsimp only [fin4Add]; congr 1; apply Fin.ext; dsimp only; omega
  runit X := ⟨Fin.ext (by dsimp [fin4Add]; omega), ⟨0, by omega⟩⟩
  runitInv X := ⟨Fin.ext (by dsimp [fin4Add]; omega), ⟨0, by omega⟩⟩
  runit_inv X := by simp [fin4Add]
  inv_runit X := by simp [fin4Add]
  runit_nat f := by
    cases f
    dsimp only [fin4Add]; congr 1; apply Fin.ext; dsimp only; omega
  pentagon W X Y Z := by simp [fin4Add]
  triangle X Y := by simp [fin4Add]
  lunit_tensor X Y := by simp [fin4Add]
  runit_tensor X Y := by simp [fin4Add]

private def fin4Braiding : Braiding fin4MonCat where
  braid X Y := ⟨Fin.ext (by dsimp [fin4MonCat, fin4Add]; omega), ⟨(X.val * Y.val) % 4, by omega⟩⟩
  braidInv X Y := ⟨Fin.ext (by dsimp [fin4MonCat, fin4Add]; omega), ⟨(4 - (X.val * Y.val) % 4) % 4, by omega⟩⟩
  braid_inv X Y := by
    simp only [fin4MonCat, Fin4Hom.mk.injEq, fin4Add, Fin.mk.injEq, true_and]
    omega
  inv_braid X Y := by
    simp only [fin4MonCat, Fin4Hom.mk.injEq, fin4Add, Fin.mk.injEq, true_and]
    omega
  nat f g := by
    cases f with | mk eqf phf =>
    cases g with | mk eqg phg =>
    dsimp only [fin4MonCat, fin4Add]
    congr 1
    apply Fin.ext
    dsimp only
    rw [eqf, eqg]
    omega
  hex1 X Y Z := by
    dsimp only [fin4MonCat, fin4Add]
    congr 1
    apply Fin.ext
    dsimp only
    have : ((X.val + Y.val) % 4 * Z.val) % 4 = (X.val * Z.val + Y.val * Z.val) % 4 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul]
    omega
  hex2 X Y Z := by
    dsimp only [fin4MonCat, fin4Add]
    congr 1
    apply Fin.ext
    dsimp only
    have : (X.val * ((Y.val + Z.val) % 4)) % 4 = (X.val * Y.val + X.val * Z.val) % 4 := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add]
    omega

private theorem part5 :
    ∃ (C : MonCat) (β : Braiding C),
      ∃ (X Y : C.Obj),
        C.comp (β.braid Y X) (β.braid X Y) ≠ C.id (C.tensor X Y) := by
  refine ⟨fin4MonCat, fin4Braiding, ⟨1, by omega⟩, ⟨1, by omega⟩, ?_⟩
  intro h
  have hph := congrArg Fin4Hom.phase h
  simp [fin4MonCat, fin4Braiding, fin4Add] at hph

end OMA.Mo343587

theorem OMA.solution : type_of% @OMA.S_mo_343587.main :=
  ⟨OMA.Mo343587.part1, OMA.Mo343587.part2, OMA.Mo343587.part3, OMA.Mo343587.part4, OMA.Mo343587.part5⟩
