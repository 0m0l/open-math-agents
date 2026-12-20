import OMAStatements.S_mo_377136

namespace OMA.S_mo_377136

/-! ## Helper lemmas for Part 2 & Part 3: Natural Transformations and Simplicial Homotopy -/

private structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  nat : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (app Y) (F.map f) = D.comp (G.map f) (app X)

private def Functor.id (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def Functor.comp {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

private theorem nerveSimplex_ext {C : Cat} {n : Nat} {σ τ : NerveSimplex C n}
    (hv : ∀ i, σ.vert i = τ.vert i)
    (ha : ∀ (i j : Fin (n + 1)) (hij : i.val ≤ j.val),
      HEq (σ.arr i j hij) (τ.arr i j hij)) : σ = τ := by
  cases σ with
  | mk v1 a1 _ _ =>
    cases τ with
    | mk v2 a2 _ _ =>
      have hv' : v1 = v2 := funext hv
      subst hv'
      have ha' : a1 = a2 := by
        funext i j hij
        exact eq_of_heq (ha i j hij)
      subst ha'
      rfl

private theorem mpr_mpr_heq {α₁ β₁ γ₁ α₂ β₂ γ₂ : Sort _}
    (h1 : α₁ = β₁) (h2 : β₁ = γ₁) (h3 : α₂ = β₂) (h4 : β₂ = γ₂)
    (x : γ₁) (y : γ₂) (hxy : HEq x y) :
    HEq (Eq.mpr h1 (Eq.mpr h2 x)) (Eq.mpr h3 (Eq.mpr h4 y)) := by
  subst h1; subst h2; subst h3; subst h4; exact hxy

private theorem mpr_mpr_left_heq {α₁ β₁ γ₁ γ₂ : Sort _}
    (h1 : α₁ = β₁) (h2 : β₁ = γ₁) (x : γ₁) (y : γ₂) (hxy : HEq x y) :
    HEq (Eq.mpr h1 (Eq.mpr h2 x)) y := by
  subst h1; subst h2; exact hxy

private theorem nerveMap_id (C : Cat) : nerveMap (Functor.id C) = SimpMap.id (nerve C) := by
  rfl

private theorem nerveMap_comp {C D E : Cat} (G : Functor D E) (F : Functor C D) :
    nerveMap (Functor.comp G F) = SimpMap.comp (nerveMap G) (nerveMap F) := by
  rfl

private lemma codegenFin_val {n : Nat} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    (codegenFin j k).val = if k.val ≤ j.val then k.val else k.val - 1 := by
  unfold codegenFin; split <;> rfl

private lemma cofaceFin_val {n : Nat} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (cofaceFin i k).val = if k.val < i.val then k.val else k.val + 1 := by
  unfold cofaceFin; split <;> rfl

private lemma codegenFin_mono {n : Nat} (j : Fin (n + 1)) (a b : Fin (n + 2))
    (hab : a.val ≤ b.val) : (codegenFin j a).val ≤ (codegenFin j b).val := by
  rw [codegenFin_val, codegenFin_val]
  split <;> split <;> omega

/-- A natural transformation `η : G ⇒ F` induces a simplicial prism homotopy
`nerveMap F ~ nerveMap G`. -/
private def simpHomotopyOfNatTrans {C D : Cat} {F G : Functor C D}
    (η : NatTrans G F) : SimpHomotopy (nerveMap F) (nerveMap G) where
  h := fun n j σ =>
    { vert := fun k =>
        if k.val ≤ j.val then G.obj (σ.vert (codegenFin j k))
        else F.obj (σ.vert (codegenFin j k))
      arr := fun a b hab =>
        if ha : a.val ≤ j.val then
          if hb : b.val ≤ j.val then
            by
              rw [if_pos ha, if_pos hb]
              exact G.map (σ.arr (codegenFin j a) (codegenFin j b) (codegenFin_mono j a b hab))
          else
            by
              rw [if_pos ha, if_neg hb]
              exact D.comp (η.app (σ.vert (codegenFin j b)))
                (G.map (σ.arr (codegenFin j a) (codegenFin j b) (codegenFin_mono j a b hab)))
        else
          have hb : ¬ (b.val ≤ j.val) := by omega
          by
            rw [if_neg ha, if_neg hb]
            exact F.map (σ.arr (codegenFin j a) (codegenFin j b) (codegenFin_mono j a b hab))
      arr_id := fun a => by
        have hid_cast : ∀ {A B : D.Obj} (h : A = B),
            cast (by rw [h]) (D.id B) = D.id A := by
          intro A B h; subst h; rfl
        by_cases ha : a.val ≤ j.val
        · simp [ha, σ.arr_id, G.map_id]; exact hid_cast (if_pos ha)
        · simp [ha, σ.arr_id, F.map_id]; exact hid_cast (if_neg ha)
      arr_comp := fun a b c hab hbc => by
        have hcomp_cast : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : D.Obj}
            (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
            (g : D.Hom B₂ C₂) (f : D.Hom A₂ B₂) (fg : D.Hom A₂ C₂),
            D.comp g f = fg →
            D.comp (@cast (D.Hom B₂ C₂) (D.Hom B₁ C₁) (by rw [hB, hC]) g)
              (@cast (D.Hom A₂ B₂) (D.Hom A₁ B₁) (by rw [hA, hB]) f) =
              @cast (D.Hom A₂ C₂) (D.Hom A₁ C₁) (by rw [hA, hC]) fg := by
          intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC g f fg hfg
          subst hA; subst hB; subst hC; exact hfg
        by_cases ha : a.val ≤ j.val
        · by_cases hb : b.val ≤ j.val
          · by_cases hc : c.val ≤ j.val
            · simp [ha, hb, hc]
              refine hcomp_cast (if_pos ha) (if_pos hb) (if_pos hc) _ _ _ ?_
              rw [← G.map_comp, σ.arr_comp]
            · simp [ha, hb, hc]
              refine hcomp_cast (if_pos ha) (if_pos hb) (if_neg hc) _ _ _ ?_
              rw [D.assoc, ← G.map_comp, σ.arr_comp]
          · have hc : ¬ (c.val ≤ j.val) := by omega
            simp [ha, hb, hc]
            refine hcomp_cast (if_pos ha) (if_neg hb) (if_neg hc) _ _ _ ?_
            rw [← D.assoc, ← η.nat, D.assoc, ← G.map_comp, σ.arr_comp]
        · have hb : ¬ (b.val ≤ j.val) := by omega
          have hc : ¬ (c.val ≤ j.val) := by omega
          simp [ha, hb, hc]
          refine hcomp_cast (if_neg ha) (if_neg hb) (if_neg hc) _ _ _ ?_
          rw [← F.map_comp, σ.arr_comp] }
  d0_h0 := fun n σ => by
    refine nerveSimplex_ext ?_ ?_
    · intro k
      dsimp only [nerve, NerveSimplex.reindex, nerveMap]
      have h1 : ¬ ((cofaceFin ⟨0, by omega⟩ k).val ≤ 0) := by
        rw [cofaceFin_val]; split <;> ((try dsimp only at *); omega)
      have h2 : codegenFin ⟨0, by omega⟩ (cofaceFin ⟨0, by omega⟩ k) = k := by
        apply Fin.ext; rw [codegenFin_val, cofaceFin_val]; repeat (any_goals split)
        all_goals first | rfl | (dsimp only at *; omega) | omega
      rw [if_neg h1, h2]
    · intro a b hab
      dsimp only [nerve, NerveSimplex.reindex, nerveMap]
      have ha : ¬ ((cofaceFin ⟨0, by omega⟩ a).val ≤ 0) := by
        rw [cofaceFin_val]; split <;> ((try dsimp only at *); omega)
      have hb : ¬ ((cofaceFin ⟨0, by omega⟩ b).val ≤ 0) := by
        rw [cofaceFin_val]; split <;> ((try dsimp only at *); omega)
      have hka : codegenFin ⟨0, by omega⟩ (cofaceFin ⟨0, by omega⟩ a) = a := by
        apply Fin.ext; rw [codegenFin_val, cofaceFin_val]; repeat (any_goals split)
        all_goals first | rfl | (dsimp only at *; omega) | omega
      have hkb : codegenFin ⟨0, by omega⟩ (cofaceFin ⟨0, by omega⟩ b) = b := by
        apply Fin.ext; rw [codegenFin_val, cofaceFin_val]; repeat (any_goals split)
        all_goals first | rfl | (dsimp only at *; omega) | omega
      simp only [ha, ↓reduceDIte]
      refine mpr_mpr_left_heq _ _ _ _ ?_
      have haux : ∀ (a' b' : Fin (n + 1)) (ea : a' = a) (eb : b' = b) (h' : a'.val ≤ b'.val),
          HEq (F.map (σ.arr a' b' h')) (F.map (σ.arr a b hab)) := by
        intro a' b' ea eb h'; subst ea; subst eb; exact HEq.rfl
      exact haux _ _ hka hkb _
  dlast_hlast := fun n σ => by
    refine nerveSimplex_ext ?_ ?_
    · intro k
      dsimp only [nerve, NerveSimplex.reindex, nerveMap]
      have h1 : (cofaceFin ⟨n + 1, by omega⟩ k).val ≤ n := by
        rw [cofaceFin_val]; split <;> ((try dsimp only at *); omega)
      have h2 : codegenFin ⟨n, by omega⟩ (cofaceFin ⟨n + 1, by omega⟩ k) = k := by
        apply Fin.ext; rw [codegenFin_val, cofaceFin_val]; repeat (any_goals split)
        all_goals first | rfl | (dsimp only at *; omega) | omega
      rw [if_pos h1, h2]
    · intro a b hab
      dsimp only [nerve, NerveSimplex.reindex, nerveMap]
      have ha : (cofaceFin ⟨n + 1, by omega⟩ a).val ≤ n := by
        rw [cofaceFin_val]; split <;> ((try dsimp only at *); omega)
      have hb : (cofaceFin ⟨n + 1, by omega⟩ b).val ≤ n := by
        rw [cofaceFin_val]; split <;> ((try dsimp only at *); omega)
      have hka : codegenFin ⟨n, by omega⟩ (cofaceFin ⟨n + 1, by omega⟩ a) = a := by
        apply Fin.ext; rw [codegenFin_val, cofaceFin_val]; repeat (any_goals split)
        all_goals first | rfl | (dsimp only at *; omega) | omega
      have hkb : codegenFin ⟨n, by omega⟩ (cofaceFin ⟨n + 1, by omega⟩ b) = b := by
        apply Fin.ext; rw [codegenFin_val, cofaceFin_val]; repeat (any_goals split)
        all_goals first | rfl | (dsimp only at *; omega) | omega
      simp only [ha, hb, ↓reduceDIte]
      refine mpr_mpr_left_heq _ _ _ _ ?_
      have haux : ∀ (a' b' : Fin (n + 1)) (ea : a' = a) (eb : b' = b) (h' : a'.val ≤ b'.val),
          HEq (G.map (σ.arr a' b' h')) (G.map (σ.arr a b hab)) := by
        intro a' b' ea eb h'; subst ea; subst eb; exact HEq.rfl
      exact haux _ _ hka hkb _
  face_lt := fun n i j hij σ => by
    have hidx : ∀ k : Fin (n + 2),
        codegenFin j (cofaceFin i k) =
          cofaceFin ⟨i.val, by omega⟩ (codegenFin ⟨j.val - 1, by omega⟩ k) := by
      intro k; apply Fin.ext
      rw [codegenFin_val, cofaceFin_val, cofaceFin_val, codegenFin_val]
      repeat (any_goals split)
      all_goals first | rfl | (dsimp only at *; omega) | omega
    have hbr : ∀ k : Fin (n + 2),
        ((cofaceFin i k).val ≤ j.val) ↔ (k.val ≤ j.val - 1) := by
      intro k; rw [cofaceFin_val]; split <;> ((try dsimp only at *); omega)
    refine nerveSimplex_ext ?_ ?_
    · intro k
      dsimp only [nerve, NerveSimplex.reindex]
      by_cases hk : k.val ≤ j.val - 1
      · have hk' : (cofaceFin i k).val ≤ j.val := (hbr k).mpr hk
        rw [if_pos hk', if_pos hk, hidx k]
      · have hk' : ¬ ((cofaceFin i k).val ≤ j.val) := fun h => hk ((hbr k).mp h)
        rw [if_neg hk', if_neg hk, hidx k]
    · intro a b hab
      dsimp only [nerve, NerveSimplex.reindex]
      by_cases ha : a.val ≤ j.val - 1
      · have ha' : (cofaceFin i a).val ≤ j.val := (hbr a).mpr ha
        by_cases hb : b.val ≤ j.val - 1
        · have hb' : (cofaceFin i b).val ≤ j.val := (hbr b).mpr hb
          simp only [ha, ha', hb, hb', ↓reduceDIte]
          refine mpr_mpr_heq _ _ _ _ _ _ ?_
          have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 2)) (ea : a₁ = a₂) (eb : b₁ = b₂)
              (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
              HEq (G.map (σ.arr a₁ b₁ h₁)) (G.map (σ.arr a₂ b₂ h₂)) := by
            intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
          exact haux _ _ _ _ (hidx a) (hidx b) _ _
        · have hb' : ¬ ((cofaceFin i b).val ≤ j.val) := fun h => hb ((hbr b).mp h)
          simp only [ha, ha', hb, hb', ↓reduceDIte]
          refine mpr_mpr_heq _ _ _ _ _ _ ?_
          have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 2)) (ea : a₁ = a₂) (eb : b₁ = b₂)
              (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
              HEq (D.comp (η.app (σ.vert b₁)) (G.map (σ.arr a₁ b₁ h₁)))
                  (D.comp (η.app (σ.vert b₂)) (G.map (σ.arr a₂ b₂ h₂))) := by
            intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
          exact haux _ _ _ _ (hidx a) (hidx b) _ _
      · have ha' : ¬ ((cofaceFin i a).val ≤ j.val) := fun h => ha ((hbr a).mp h)
        have hb : ¬ (b.val ≤ j.val - 1) := by omega
        simp only [ha, ha', ↓reduceDIte]
        refine mpr_mpr_heq _ _ _ _ _ _ ?_
        have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 2)) (ea : a₁ = a₂) (eb : b₁ = b₂)
            (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
            HEq (F.map (σ.arr a₁ b₁ h₁)) (F.map (σ.arr a₂ b₂ h₂)) := by
          intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
        exact haux _ _ _ _ (hidx a) (hidx b) _ _
  face_eq := fun n j σ => by
    have hidx : ∀ k : Fin (n + 2),
        codegenFin ⟨j.val + 1, by omega⟩ (cofaceFin ⟨j.val + 1, by omega⟩ k) =
          codegenFin ⟨j.val, by omega⟩ (cofaceFin ⟨j.val + 1, by omega⟩ k) := by
      intro k; apply Fin.ext
      rw [codegenFin_val, codegenFin_val, cofaceFin_val]
      repeat (any_goals split)
      all_goals first | rfl | (dsimp only at *; omega) | omega
    have hbr : ∀ k : Fin (n + 2),
        ((cofaceFin ⟨j.val + 1, by omega⟩ k).val ≤ j.val + 1) ↔
        ((cofaceFin ⟨j.val + 1, by omega⟩ k).val ≤ j.val) := by
      intro k; rw [cofaceFin_val]; split <;> ((try dsimp only at *); omega)
    refine nerveSimplex_ext ?_ ?_
    · intro k
      dsimp only [nerve, NerveSimplex.reindex]
      by_cases hk : (cofaceFin ⟨j.val + 1, by omega⟩ k).val ≤ j.val
      · have hk' : (cofaceFin ⟨j.val + 1, by omega⟩ k).val ≤ j.val + 1 := (hbr k).mpr hk
        rw [if_pos hk', if_pos hk, hidx k]
      · have hk' : ¬ ((cofaceFin ⟨j.val + 1, by omega⟩ k).val ≤ j.val + 1) :=
          fun h => hk ((hbr k).mp h)
        rw [if_neg hk', if_neg hk, hidx k]
    · intro a b hab
      dsimp only [nerve, NerveSimplex.reindex]
      by_cases ha : (cofaceFin ⟨j.val + 1, by omega⟩ a).val ≤ j.val
      · have ha' : (cofaceFin ⟨j.val + 1, by omega⟩ a).val ≤ j.val + 1 := (hbr a).mpr ha
        by_cases hb : (cofaceFin ⟨j.val + 1, by omega⟩ b).val ≤ j.val
        · have hb' : (cofaceFin ⟨j.val + 1, by omega⟩ b).val ≤ j.val + 1 := (hbr b).mpr hb
          simp only [ha, ha', hb, hb', ↓reduceDIte]
          refine mpr_mpr_heq _ _ _ _ _ _ ?_
          have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 2)) (ea : a₁ = a₂) (eb : b₁ = b₂)
              (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
              HEq (G.map (σ.arr a₁ b₁ h₁)) (G.map (σ.arr a₂ b₂ h₂)) := by
            intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
          exact haux _ _ _ _ (hidx a) (hidx b) _ _
        · have hb' : ¬ ((cofaceFin ⟨j.val + 1, by omega⟩ b).val ≤ j.val + 1) :=
            fun h => hb ((hbr b).mp h)
          simp only [ha, ha', hb, hb', ↓reduceDIte]
          refine mpr_mpr_heq _ _ _ _ _ _ ?_
          have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 2)) (ea : a₁ = a₂) (eb : b₁ = b₂)
              (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
              HEq (D.comp (η.app (σ.vert b₁)) (G.map (σ.arr a₁ b₁ h₁)))
                  (D.comp (η.app (σ.vert b₂)) (G.map (σ.arr a₂ b₂ h₂))) := by
            intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
          exact haux _ _ _ _ (hidx a) (hidx b) _ _
      · have ha' : ¬ ((cofaceFin ⟨j.val + 1, by omega⟩ a).val ≤ j.val + 1) :=
          fun h => ha ((hbr a).mp h)
        simp only [ha, ha', ↓reduceDIte]
        refine mpr_mpr_heq _ _ _ _ _ _ ?_
        have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 2)) (ea : a₁ = a₂) (eb : b₁ = b₂)
            (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
            HEq (F.map (σ.arr a₁ b₁ h₁)) (F.map (σ.arr a₂ b₂ h₂)) := by
          intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
        exact haux _ _ _ _ (hidx a) (hidx b) _ _
  face_gt := fun n i j hij σ => by
    have hidx : ∀ k : Fin (n + 2),
        codegenFin j (cofaceFin i k) =
          cofaceFin ⟨i.val - 1, by omega⟩ (codegenFin ⟨j.val, by omega⟩ k) := by
      intro k; apply Fin.ext
      rw [codegenFin_val, cofaceFin_val, cofaceFin_val, codegenFin_val]
      repeat (any_goals split)
      all_goals first | rfl | (dsimp only at *; omega) | omega
    have hbr : ∀ k : Fin (n + 2),
        ((cofaceFin i k).val ≤ j.val) ↔ (k.val ≤ j.val) := by
      intro k; rw [cofaceFin_val]; split <;> ((try dsimp only at *); omega)
    refine nerveSimplex_ext ?_ ?_
    · intro k
      dsimp only [nerve, NerveSimplex.reindex]
      by_cases hk : k.val ≤ j.val
      · have hk' : (cofaceFin i k).val ≤ j.val := (hbr k).mpr hk
        rw [if_pos hk', if_pos hk, hidx k]
      · have hk' : ¬ ((cofaceFin i k).val ≤ j.val) := fun h => hk ((hbr k).mp h)
        rw [if_neg hk', if_neg hk, hidx k]
    · intro a b hab
      dsimp only [nerve, NerveSimplex.reindex]
      by_cases ha : a.val ≤ j.val
      · have ha' : (cofaceFin i a).val ≤ j.val := (hbr a).mpr ha
        by_cases hb : b.val ≤ j.val
        · have hb' : (cofaceFin i b).val ≤ j.val := (hbr b).mpr hb
          simp only [ha, ha', hb, hb', ↓reduceDIte]
          refine mpr_mpr_heq _ _ _ _ _ _ ?_
          have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 2)) (ea : a₁ = a₂) (eb : b₁ = b₂)
              (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
              HEq (G.map (σ.arr a₁ b₁ h₁)) (G.map (σ.arr a₂ b₂ h₂)) := by
            intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
          exact haux _ _ _ _ (hidx a) (hidx b) _ _
        · have hb' : ¬ ((cofaceFin i b).val ≤ j.val) := fun h => hb ((hbr b).mp h)
          simp only [ha, ha', hb, hb', ↓reduceDIte]
          refine mpr_mpr_heq _ _ _ _ _ _ ?_
          have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 2)) (ea : a₁ = a₂) (eb : b₁ = b₂)
              (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
              HEq (D.comp (η.app (σ.vert b₁)) (G.map (σ.arr a₁ b₁ h₁)))
                  (D.comp (η.app (σ.vert b₂)) (G.map (σ.arr a₂ b₂ h₂))) := by
            intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
          exact haux _ _ _ _ (hidx a) (hidx b) _ _
      · have ha' : ¬ ((cofaceFin i a).val ≤ j.val) := fun h => ha ((hbr a).mp h)
        have hb : ¬ (b.val ≤ j.val) := by omega
        simp only [ha, ha', ↓reduceDIte]
        refine mpr_mpr_heq _ _ _ _ _ _ ?_
        have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 2)) (ea : a₁ = a₂) (eb : b₁ = b₂)
            (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
            HEq (F.map (σ.arr a₁ b₁ h₁)) (F.map (σ.arr a₂ b₂ h₂)) := by
          intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
        exact haux _ _ _ _ (hidx a) (hidx b) _ _
  degen_le := fun n i j hij σ => by
    have hidx : ∀ k : Fin (n + 3),
        codegenFin j (codegenFin i k) =
          codegenFin ⟨i.val, by omega⟩ (codegenFin ⟨j.val + 1, by omega⟩ k) := by
      intro k; apply Fin.ext
      rw [codegenFin_val, codegenFin_val, codegenFin_val, codegenFin_val]
      repeat (any_goals split)
      all_goals first | rfl | (dsimp only at *; omega) | omega
    have hbr : ∀ k : Fin (n + 3),
        ((codegenFin i k).val ≤ j.val) ↔ (k.val ≤ j.val + 1) := by
      intro k; rw [codegenFin_val]; split <;> omega
    refine nerveSimplex_ext ?_ ?_
    · intro k
      dsimp only [nerve, NerveSimplex.reindex]
      by_cases hk : k.val ≤ j.val + 1
      · have hk' : (codegenFin i k).val ≤ j.val := (hbr k).mpr hk
        rw [if_pos hk', if_pos hk, hidx k]
      · have hk' : ¬ ((codegenFin i k).val ≤ j.val) := fun h => hk ((hbr k).mp h)
        rw [if_neg hk', if_neg hk, hidx k]
    · intro a b hab
      dsimp only [nerve, NerveSimplex.reindex]
      by_cases ha : a.val ≤ j.val + 1
      · have ha' : (codegenFin i a).val ≤ j.val := (hbr a).mpr ha
        by_cases hb : b.val ≤ j.val + 1
        · have hb' : (codegenFin i b).val ≤ j.val := (hbr b).mpr hb
          simp only [ha, ha', hb, hb', ↓reduceDIte]
          refine mpr_mpr_heq _ _ _ _ _ _ ?_
          have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 1)) (ea : a₁ = a₂) (eb : b₁ = b₂)
              (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
              HEq (G.map (σ.arr a₁ b₁ h₁)) (G.map (σ.arr a₂ b₂ h₂)) := by
            intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
          exact haux _ _ _ _ (hidx a) (hidx b) _ _
        · have hb' : ¬ ((codegenFin i b).val ≤ j.val) := fun h => hb ((hbr b).mp h)
          simp only [ha, ha', hb, hb', ↓reduceDIte]
          refine mpr_mpr_heq _ _ _ _ _ _ ?_
          have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 1)) (ea : a₁ = a₂) (eb : b₁ = b₂)
              (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
              HEq (D.comp (η.app (σ.vert b₁)) (G.map (σ.arr a₁ b₁ h₁)))
                  (D.comp (η.app (σ.vert b₂)) (G.map (σ.arr a₂ b₂ h₂))) := by
            intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
          exact haux _ _ _ _ (hidx a) (hidx b) _ _
      · have ha' : ¬ ((codegenFin i a).val ≤ j.val) := fun h => ha ((hbr a).mp h)
        simp only [ha, ha', ↓reduceDIte]
        refine mpr_mpr_heq _ _ _ _ _ _ ?_
        have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 1)) (ea : a₁ = a₂) (eb : b₁ = b₂)
            (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
            HEq (F.map (σ.arr a₁ b₁ h₁)) (F.map (σ.arr a₂ b₂ h₂)) := by
          intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
        exact haux _ _ _ _ (hidx a) (hidx b) _ _
  degen_gt := fun n i j hij σ => by
    have hidx : ∀ k : Fin (n + 3),
        codegenFin j (codegenFin i k) =
          codegenFin ⟨i.val - 1, by omega⟩ (codegenFin ⟨j.val, by omega⟩ k) := by
      intro k; apply Fin.ext
      rw [codegenFin_val, codegenFin_val, codegenFin_val, codegenFin_val]
      repeat (any_goals split)
      all_goals first | rfl | (dsimp only at *; omega) | omega
    have hbr : ∀ k : Fin (n + 3),
        ((codegenFin i k).val ≤ j.val) ↔ (k.val ≤ j.val) := by
      intro k; rw [codegenFin_val]; split <;> omega
    refine nerveSimplex_ext ?_ ?_
    · intro k
      dsimp only [nerve, NerveSimplex.reindex]
      by_cases hk : k.val ≤ j.val
      · have hk' : (codegenFin i k).val ≤ j.val := (hbr k).mpr hk
        rw [if_pos hk', if_pos hk, hidx k]
      · have hk' : ¬ ((codegenFin i k).val ≤ j.val) := fun h => hk ((hbr k).mp h)
        rw [if_neg hk', if_neg hk, hidx k]
    · intro a b hab
      dsimp only [nerve, NerveSimplex.reindex]
      by_cases ha : a.val ≤ j.val
      · have ha' : (codegenFin i a).val ≤ j.val := (hbr a).mpr ha
        by_cases hb : b.val ≤ j.val
        · have hb' : (codegenFin i b).val ≤ j.val := (hbr b).mpr hb
          simp only [ha, ha', hb, hb', ↓reduceDIte]
          refine mpr_mpr_heq _ _ _ _ _ _ ?_
          have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 1)) (ea : a₁ = a₂) (eb : b₁ = b₂)
              (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
              HEq (G.map (σ.arr a₁ b₁ h₁)) (G.map (σ.arr a₂ b₂ h₂)) := by
            intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
          exact haux _ _ _ _ (hidx a) (hidx b) _ _
        · have hb' : ¬ ((codegenFin i b).val ≤ j.val) := fun h => hb ((hbr b).mp h)
          simp only [ha, ha', hb, hb', ↓reduceDIte]
          refine mpr_mpr_heq _ _ _ _ _ _ ?_
          have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 1)) (ea : a₁ = a₂) (eb : b₁ = b₂)
              (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
              HEq (D.comp (η.app (σ.vert b₁)) (G.map (σ.arr a₁ b₁ h₁)))
                  (D.comp (η.app (σ.vert b₂)) (G.map (σ.arr a₂ b₂ h₂))) := by
            intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
          exact haux _ _ _ _ (hidx a) (hidx b) _ _
      · have ha' : ¬ ((codegenFin i a).val ≤ j.val) := fun h => ha ((hbr a).mp h)
        simp only [ha, ha', ↓reduceDIte]
        refine mpr_mpr_heq _ _ _ _ _ _ ?_
        have haux : ∀ (a₁ a₂ b₁ b₂ : Fin (n + 1)) (ea : a₁ = a₂) (eb : b₁ = b₂)
            (h₁ : a₁.val ≤ b₁.val) (h₂ : a₂.val ≤ b₂.val),
            HEq (F.map (σ.arr a₁ b₁ h₁)) (F.map (σ.arr a₂ b₂ h₂)) := by
          intro a₁ a₂ b₁ b₂ ea eb h₁ h₂; subst ea; subst eb; exact HEq.rfl
        exact haux _ _ _ _ (hidx a) (hidx b) _ _

/-! ## Part 2: Contractibility of Terminal 2-Categorical Fibers -/

private theorem part2 (E : TwoCat) (hE : HasTerminal1 E) :
    IsSimpHomotopyEquiv (toPointSimpMap (nerve (ho1Cat E))) := by
  rcases hE with ⟨t, ht⟩
  let constF : Functor (ho1Cat E) (ho1Cat E) :=
    { obj := fun _ => t
      map := fun _ => (ho1Cat E).id t
      map_id := fun _ => rfl
      map_comp := fun _ _ => ((ho1Cat E).id_comp ((ho1Cat E).id t)).symm }
  let ptToNerve : SimpMap pointSimpSet (nerve (ho1Cat E)) :=
    { fn := fun n _ =>
        { vert := fun _ => t
          arr := fun _ _ _ => (ho1Cat E).id t
          arr_id := fun _ => rfl
          arr_comp := fun _ _ _ _ _ => (ho1Cat E).id_comp ((ho1Cat E).id t) }
      map_face := fun _ _ _ => rfl
      map_degen := fun _ _ _ => rfl }
  refine ⟨ptToNerve, ?_, ?_⟩
  · have hcomp : SimpMap.comp ptToNerve (toPointSimpMap (nerve (ho1Cat E))) = nerveMap constF := rfl
    rw [hcomp, ← nerveMap_id]
    have huniq : ∀ (x : E.Obj) (q : (ho1Cat E).Hom x t),
        q = Quot.mk _ (Classical.choose (ht x)) := by
      intro x q
      induction q using Quot.ind with
      | _ v => exact congrArg (Quot.mk _) (Classical.choose_spec (ht x) v)
    let η : NatTrans (Functor.id (ho1Cat E)) constF :=
      { app := fun x => Quot.mk _ (Classical.choose (ht x))
        nat := fun {x y} _ => (huniq x _).trans (huniq x _).symm }
    exact SimpHomotopic.step (simpHomotopyOfNatTrans η)
  · have hcomp : SimpMap.comp (toPointSimpMap (nerve (ho1Cat E))) ptToNerve =
        SimpMap.id pointSimpSet := rfl
    rw [hcomp]
    exact SimpHomotopic.refl _

/-! ## Part 3: Equivariant 2-Categorical Quillen's Theorem A -/

private theorem part3_core {C D : TwoCat} (K : TwoFunctor C D)
    (hT : ∀ d : D.Obj, HasTerminal1 (laxSlice K d)) :
    IsSimpHomotopyEquiv (nerveMap (ho1Functor K)) := by
  let T : ∀ d : D.Obj, LaxSliceObj K d := fun d => Classical.choose (hT d)
  have hTu : ∀ (d : D.Obj) (x : LaxSliceObj K d),
      ∃ u : LaxSliceHom x (T d), ∀ v : LaxSliceHom x (T d), v = u :=
    fun d => Classical.choose_spec (hT d)
  let uniqHom : ∀ {d : D.Obj} (x : LaxSliceObj K d), LaxSliceHom x (T d) :=
    fun {d} x => Classical.choose (hTu d x)
  have uniqHom_eq : ∀ {d : D.Obj} {x : LaxSliceObj K d} (v : LaxSliceHom x (T d)),
      v = uniqHom x := fun {d} {x} v => Classical.choose_spec (hTu d x) v
  let Robj : D.Obj → C.Obj := fun d => (T d).src
  let eps : ∀ d : D.Obj, D.Hom (K.obj (Robj d)) d := fun d => (T d).arr
  let Rmap1 : ∀ {d₁ d₂ : D.Obj}, D.Hom d₁ d₂ → C.Hom (Robj d₁) (Robj d₂) :=
    fun {d₁ d₂} f => (uniqHom (LaxSliceObj.mk (Robj d₁) (D.comp f (eps d₁)))).map
  have Rmap1_cell : ∀ {d₁ d₂ : D.Obj} (f : D.Hom d₁ d₂),
      D.TwoCell (D.comp f (eps d₁)) (D.comp (eps d₂) (K.map1 (Rmap1 f))) :=
    fun {d₁ d₂} f => (uniqHom (LaxSliceObj.mk (Robj d₁) (D.comp f (eps d₁)))).cell
  have Rmap1_eq_of_twoCell : ∀ {d₁ d₂ : D.Obj} {f g : D.Hom d₁ d₂},
      D.TwoCell f g → Rmap1 f = Rmap1 g := by
    intro d₁ d₂ f g α
    let v : LaxSliceHom (LaxSliceObj.mk (Robj d₁) (D.comp f (eps d₁))) (T d₂) :=
      { map := Rmap1 g
        cell := D.vcomp (Rmap1_cell g) (D.hcomp α (D.vid (eps d₁))) }
    have hv := uniqHom_eq v
    exact (congrArg LaxSliceHom.map hv).symm
  have Rmap1_id : ∀ d : D.Obj, Rmap1 (D.id d) = C.id (Robj d) := by
    intro d
    let v : LaxSliceHom (LaxSliceObj.mk (Robj d) (D.comp (D.id d) (eps d))) (T d) :=
      { map := C.id (Robj d)
        cell := twoCellCast rfl rfl (D.id_comp (eps d)).symm
          (by rw [K.map1_id, D.comp_id]) (D.vid (eps d)) }
    exact (congrArg LaxSliceHom.map (uniqHom_eq v)).symm
  have Rmap1_comp : ∀ {d₁ d₂ d₃ : D.Obj} (g : D.Hom d₂ d₃) (f : D.Hom d₁ d₂),
      Rmap1 (D.comp g f) = C.comp (Rmap1 g) (Rmap1 f) := by
    intro d₁ d₂ d₃ g f
    have h1 : D.TwoCell (D.comp (D.comp g f) (eps d₁))
        (D.comp g (D.comp (eps d₂) (K.map1 (Rmap1 f)))) :=
      twoCellCast rfl rfl (D.assoc g f (eps d₁)).symm rfl
        (D.hcomp (D.vid g) (Rmap1_cell f))
    have h2 : D.TwoCell (D.comp g (D.comp (eps d₂) (K.map1 (Rmap1 f))))
        (D.comp (D.comp (eps d₃) (K.map1 (Rmap1 g))) (K.map1 (Rmap1 f))) :=
      twoCellCast rfl rfl (D.assoc g (eps d₂) (K.map1 (Rmap1 f))) rfl
        (D.hcomp (Rmap1_cell g) (D.vid (K.map1 (Rmap1 f))))
    have h3 : D.TwoCell (D.comp (D.comp g f) (eps d₁))
        (D.comp (eps d₃) (K.map1 (C.comp (Rmap1 g) (Rmap1 f)))) :=
      twoCellCast rfl rfl rfl
        (by rw [D.assoc, ← K.map1_comp]) (D.vcomp h2 h1)
    let v : LaxSliceHom (LaxSliceObj.mk (Robj d₁) (D.comp (D.comp g f) (eps d₁))) (T d₃) :=
      { map := C.comp (Rmap1 g) (Rmap1 f)
        cell := h3 }
    exact (congrArg LaxSliceHom.map (uniqHom_eq v)).symm
  let R : Functor (ho1Cat D) (ho1Cat C) :=
    { obj := Robj
      map := Quot.lift (fun f => Quot.mk _ (Rmap1 f))
        (fun _ _ ⟨α⟩ => congrArg (Quot.mk _) (Rmap1_eq_of_twoCell α))
      map_id := fun d => congrArg (Quot.mk _) (Rmap1_id d)
      map_comp := fun qg qf => by
        induction qg using Quot.ind with
        | _ g =>
          induction qf using Quot.ind with
          | _ f => exact congrArg (Quot.mk _) (Rmap1_comp g f) }
  refine ⟨nerveMap R, ?_, ?_⟩
  · rw [← nerveMap_comp, ← nerveMap_id]
    let eta1 : ∀ c : C.Obj, C.Hom c (Robj (K.obj c)) :=
      fun c => (uniqHom (LaxSliceObj.mk c (D.id (K.obj c)))).map
    have eta1_cell : ∀ c : C.Obj,
        D.TwoCell (D.id (K.obj c)) (D.comp (eps (K.obj c)) (K.map1 (eta1 c))) :=
      fun c => (uniqHom (LaxSliceObj.mk c (D.id (K.obj c)))).cell
    have eta1_nat : ∀ {c₁ c₂ : C.Obj} (f : C.Hom c₁ c₂),
        C.comp (Rmap1 (K.map1 f)) (eta1 c₁) = C.comp (eta1 c₂) f := by
      intro c₁ c₂ f
      let x : LaxSliceObj K (K.obj c₂) := ⟨c₁, K.map1 f⟩
      have hL1 : D.TwoCell (K.map1 f)
          (D.comp (K.map1 f) (D.comp (eps (K.obj c₁)) (K.map1 (eta1 c₁)))) :=
        twoCellCast rfl rfl (D.comp_id (K.map1 f)) rfl
          (D.hcomp (D.vid (K.map1 f)) (eta1_cell c₁))
      have hL2 : D.TwoCell (D.comp (K.map1 f) (D.comp (eps (K.obj c₁)) (K.map1 (eta1 c₁))))
          (D.comp (D.comp (eps (K.obj c₂)) (K.map1 (Rmap1 (K.map1 f)))) (K.map1 (eta1 c₁))) :=
        twoCellCast rfl rfl (D.assoc (K.map1 f) (eps (K.obj c₁)) (K.map1 (eta1 c₁))) rfl
          (D.hcomp (Rmap1_cell (K.map1 f)) (D.vid (K.map1 (eta1 c₁))))
      let vL : LaxSliceHom x (T (K.obj c₂)) :=
        { map := C.comp (Rmap1 (K.map1 f)) (eta1 c₁)
          cell := twoCellCast rfl rfl rfl (by rw [D.assoc, ← K.map1_comp]) (D.vcomp hL2 hL1) }
      let vR : LaxSliceHom x (T (K.obj c₂)) :=
        { map := C.comp (eta1 c₂) f
          cell := twoCellCast rfl rfl (D.id_comp (K.map1 f))
            (by rw [D.assoc, ← K.map1_comp])
            (D.hcomp (eta1_cell c₂) (D.vid (K.map1 f))) }
      have hEq : vL = vR := (uniqHom_eq vL).trans (uniqHom_eq vR).symm
      exact congrArg LaxSliceHom.map hEq
    let η : NatTrans (Functor.id (ho1Cat C)) (Functor.comp R (ho1Functor K)) :=
      { app := fun c => Quot.mk _ (eta1 c)
        nat := fun {c₁ c₂} qf => by
          induction qf using Quot.ind with
          | _ f => exact (congrArg (Quot.mk _) (eta1_nat f)).symm }
    exact SimpHomotopic.step (simpHomotopyOfNatTrans η)
  · rw [← nerveMap_comp, ← nerveMap_id]
    let ε : NatTrans (Functor.comp (ho1Functor K) R) (Functor.id (ho1Cat D)) :=
      { app := fun d => Quot.mk _ (eps d)
        nat := fun {d₁ d₂} qf => by
          induction qf using Quot.ind with
          | _ f => exact (Quot.sound ⟨Rmap1_cell f⟩).symm }
    exact SimpHomotopic.symm (SimpHomotopic.step (simpHomotopyOfNatTrans ε))

/-! ## Part 1: Fixed-Point Lax Slice Identification -/

private lemma twoFunctor_ext {C D : TwoCat} {F G : TwoFunctor C D}
    (hobj : F.obj = G.obj)
    (hmap1 : ∀ (X Y : C.Obj) (f : C.Hom X Y),
      homCast (congrFun hobj X) (congrFun hobj Y) (F.map1 f) = G.map1 f)
    (hmap2 : ∀ (X Y : C.Obj) (f g : C.Hom X Y) (α : C.TwoCell f g),
      twoCellCast (congrFun hobj X) (congrFun hobj Y) (hmap1 X Y f) (hmap1 X Y g) (F.map2 α) =
        G.map2 α) : F = G := by
  cases F with
  | mk o1 m1 hi1 hc1 m2 hv2 hvc2 hhc2 =>
    cases G with
    | mk o2 m1' hi1' hc1' m2' hv2' hvc2' hhc2' =>
      dsimp only at hobj hmap1 hmap2
      subst hobj
      have haux : ∀ (a b : (X Y : C.Obj) → C.Hom X Y → D.Hom (o1 X) (o1 Y))
          (hab : a = b)
          (ia : ∀ X, a X X (C.id X) = D.id (o1 X)) (ib : ∀ X, b X X (C.id X) = D.id (o1 X))
          (ca : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y), a X Z (C.comp g f) = D.comp (a Y Z g) (a X Y f))
          (cb : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y), b X Z (C.comp g f) = D.comp (b Y Z g) (b X Y f))
          (ma : (X Y : C.Obj) → (f g : C.Hom X Y) → C.TwoCell f g → D.TwoCell (a X Y f) (a X Y g))
          (mb : (X Y : C.Obj) → (f g : C.Hom X Y) → C.TwoCell f g → D.TwoCell (b X Y f) (b X Y g))
          (va : ∀ {X Y} (f : C.Hom X Y), ma X Y f f (C.vid f) = D.vid (a X Y f))
          (vb : ∀ {X Y} (f : C.Hom X Y), mb X Y f f (C.vid f) = D.vid (b X Y f))
          (vca : ∀ {X Y} {f g h : C.Hom X Y} (β : C.TwoCell g h) (α : C.TwoCell f g),
            ma X Y f h (C.vcomp β α) = D.vcomp (ma X Y g h β) (ma X Y f g α))
          (vcb : ∀ {X Y} {f g h : C.Hom X Y} (β : C.TwoCell g h) (α : C.TwoCell f g),
            mb X Y f h (C.vcomp β α) = D.vcomp (mb X Y g h β) (mb X Y f g α))
          (hca : ∀ {X Y Z} {g₁ g₂ : C.Hom Y Z} {f₁ f₂ : C.Hom X Y}
            (β : C.TwoCell g₁ g₂) (α : C.TwoCell f₁ f₂),
            twoCellCast rfl rfl (ca g₁ f₁) (ca g₂ f₂) (ma X Z _ _ (C.hcomp β α)) = D.hcomp (ma Y Z g₁ g₂ β) (ma X Y f₁ f₂ α))
          (hcb : ∀ {X Y Z} {g₁ g₂ : C.Hom Y Z} {f₁ f₂ : C.Hom X Y}
            (β : C.TwoCell g₁ g₂) (α : C.TwoCell f₁ f₂),
            twoCellCast rfl rfl (cb g₁ f₁) (cb g₂ f₂) (mb X Z _ _ (C.hcomp β α)) = D.hcomp (mb Y Z g₁ g₂ β) (mb X Y f₁ f₂ α))
          (hm : ∀ (X Y : C.Obj) (f g : C.Hom X Y) (α : C.TwoCell f g)
            (hf : a X Y f = b X Y f) (hg : a X Y g = b X Y g),
            twoCellCast rfl rfl hf hg (ma X Y f g α) = mb X Y f g α),
          TwoFunctor.mk o1 (fun {X Y} f => a X Y f) ia ca (fun {X Y f g} α => ma X Y f g α) va vca hca =
          TwoFunctor.mk o1 (fun {X Y} f => b X Y f) ib cb (fun {X Y f g} α => mb X Y f g α) vb vcb hcb := by
        intro a b hab ia ib ca cb ma mb va vb vca vcb hca hcb hm
        subst hab
        have haux2 : ∀ (x y : (X Y : C.Obj) → (f g : C.Hom X Y) → C.TwoCell f g → D.TwoCell (a X Y f) (a X Y g))
            (hxy : x = y)
            (vx : ∀ {X Y} (f : C.Hom X Y), x X Y f f (C.vid f) = D.vid (a X Y f))
            (vy : ∀ {X Y} (f : C.Hom X Y), y X Y f f (C.vid f) = D.vid (a X Y f))
            (vcx : ∀ {X Y} {f g h : C.Hom X Y} (β : C.TwoCell g h) (α : C.TwoCell f g),
              x X Y f h (C.vcomp β α) = D.vcomp (x X Y g h β) (x X Y f g α))
            (vcy : ∀ {X Y} {f g h : C.Hom X Y} (β : C.TwoCell g h) (α : C.TwoCell f g),
              y X Y f h (C.vcomp β α) = D.vcomp (y X Y g h β) (y X Y f g α))
            (hcx : ∀ {X Y Z} {g₁ g₂ : C.Hom Y Z} {f₁ f₂ : C.Hom X Y}
              (β : C.TwoCell g₁ g₂) (α : C.TwoCell f₁ f₂),
              twoCellCast rfl rfl (ca g₁ f₁) (ca g₂ f₂) (x X Z _ _ (C.hcomp β α)) = D.hcomp (x Y Z g₁ g₂ β) (x X Y f₁ f₂ α))
            (hcy : ∀ {X Y Z} {g₁ g₂ : C.Hom Y Z} {f₁ f₂ : C.Hom X Y}
              (β : C.TwoCell g₁ g₂) (α : C.TwoCell f₁ f₂),
              twoCellCast rfl rfl (cb g₁ f₁) (cb g₂ f₂) (y X Z _ _ (C.hcomp β α)) = D.hcomp (y Y Z g₁ g₂ β) (y X Y f₁ f₂ α)),
            TwoFunctor.mk o1 (fun {X Y} f => a X Y f) ia ca (fun {X Y f g} α => x X Y f g α) vx vcx hcx =
            TwoFunctor.mk o1 (fun {X Y} f => a X Y f) ib cb (fun {X Y f g} α => y X Y f g α) vy vcy hcy := by
          intro x y hxy vx vy vcx vcy hcx hcy; subst hxy; rfl
        exact haux2 ma mb (by funext X Y f g α; exact hm X Y f g α rfl rfl) va vb vca vcb hca hcb
      exact haux (fun X Y f => m1 f) (fun X Y f => m1' f) (by funext X Y f; exact hmap1 X Y f)
        hi1 hi1' hc1 hc1' (fun X Y f g α => m2 α) (fun X Y f g α => m2' α)
        hv2 hv2' hvc2 hvc2' hhc2 hhc2' (fun X Y f g α _ _ => hmap2 X Y f g α)

private def sliceActFunctor {G : Grp} {C D : TwoCat}
    {actC : TwoCatAction G C} {actD : TwoCatAction G D}
    (F : EquivTwoFunctor G actC actD) {H : Subgroup G} (d : FixedObj actD H)
    (h : (subgroupGrp G H).Carrier) :
    TwoFunctor (laxSlice F.toTwoFunctor d.val) (laxSlice F.toTwoFunctor d.val) :=
  let heq_obj : ∀ c : C.Obj,
      (actD.act h.val).obj (F.toTwoFunctor.obj c) = F.toTwoFunctor.obj ((actC.act h.val).obj c) :=
    fun c => (congrArg (fun (Φ : TwoFunctor C D) => Φ.obj c) (F.equiv h.val)).symm
  let heq_map1 : ∀ {X Y : C.Obj} (f : C.Hom X Y),
      homCast (heq_obj X) (heq_obj Y) ((actD.act h.val).map1 (F.toTwoFunctor.map1 f)) =
        F.toTwoFunctor.map1 ((actC.act h.val).map1 f) := by
    intro X Y f
    have haux : ∀ (Φ Ψ : TwoFunctor C D) (he : Φ = Ψ)
        (hX : Ψ.obj X = Φ.obj X) (hY : Ψ.obj Y = Φ.obj Y),
        homCast hX hY (Ψ.map1 f) = Φ.map1 f := by
      intro Φ Ψ he hX hY; subst he; rfl
    exact haux _ _ (F.equiv h.val) (heq_obj X) (heq_obj Y)
  let heq_map2 : ∀ {X Y : C.Obj} {f g : C.Hom X Y} (α : C.TwoCell f g),
      twoCellCast (heq_obj X) (heq_obj Y) (heq_map1 f) (heq_map1 g)
        ((actD.act h.val).map2 (F.toTwoFunctor.map2 α)) =
        F.toTwoFunctor.map2 ((actC.act h.val).map2 α) := by
    intro X Y f g α
    have haux : ∀ (Φ Ψ : TwoFunctor C D) (he : Φ = Ψ)
        (hX : Ψ.obj X = Φ.obj X) (hY : Ψ.obj Y = Φ.obj Y)
        (hf : homCast hX hY (Ψ.map1 f) = Φ.map1 f)
        (hg : homCast hX hY (Ψ.map1 g) = Φ.map1 g),
        twoCellCast hX hY hf hg (Ψ.map2 α) = Φ.map2 α := by
      intro Φ Ψ he hX hY hf hg; subst he; rfl
    exact haux _ _ (F.equiv h.val) (heq_obj X) (heq_obj Y) (heq_map1 f) (heq_map1 g)
  let objFn : LaxSliceObj F.toTwoFunctor d.val → LaxSliceObj F.toTwoFunctor d.val :=
    fun x =>
      { src := (actC.act h.val).obj x.src
        arr := homCast (heq_obj x.src) (d.fixed h.val h.property)
          ((actD.act h.val).map1 x.arr) }
  let hcomp_cast : ∀ {x y : LaxSliceObj F.toTwoFunctor d.val} (f : C.Hom x.src y.src),
      homCast (heq_obj x.src) (d.fixed h.val h.property)
        ((actD.act h.val).map1 (D.comp y.arr (F.toTwoFunctor.map1 f))) =
      D.comp (objFn y).arr (F.toTwoFunctor.map1 ((actC.act h.val).map1 f)) := by
    intro x y f
    rw [(actD.act h.val).map1_comp]
    have haux : ∀ (A₁ A₂ B₁ B₂ C₁ C₂ : D.Obj)
        (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
        (g₁ : D.Hom B₁ C₁) (f₁ : D.Hom A₁ B₁),
        homCast hA hC (D.comp g₁ f₁) =
          D.comp (homCast hB hC g₁) (homCast hA hB f₁) := by
      intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC g₁ f₁; subst hA; subst hB; subst hC; rfl
    rw [haux _ _ _ _ _ _ (heq_obj x.src) (heq_obj y.src) (d.fixed h.val h.property),
      heq_map1 f]
  { obj := objFn
    map1 := fun {x y} u =>
      { map := (actC.act h.val).map1 u.map
        cell := twoCellCast (heq_obj x.src) (d.fixed h.val h.property) rfl (hcomp_cast u.map)
          ((actD.act h.val).map2 u.cell) }
    map1_id := fun x => by
      dsimp only [laxSlice]
      have haux : ∀ (f₁ f₂ : C.Hom (objFn x).src (objFn x).src) (hf : f₁ = f₂)
          (c₁ : D.TwoCell (objFn x).arr (D.comp (objFn x).arr (F.toTwoFunctor.map1 f₁)))
          (c₂ : D.TwoCell (objFn x).arr (D.comp (objFn x).arr (F.toTwoFunctor.map1 f₂))),
          twoCellCast rfl rfl rfl (congrArg (fun m => D.comp (objFn x).arr (F.toTwoFunctor.map1 m)) hf) c₁ = c₂ →
          LaxSliceHom.mk f₁ c₁ = LaxSliceHom.mk f₂ c₂ := by
        intro f₁ f₂ hf c₁ c₂ hc; subst hf; subst hc; rfl
      refine haux _ _ ((actC.act h.val).map1_id x.src) _ _ ?_
      have hvid : ∀ (A₁ A₂ B₁ B₂ : D.Obj)
          (hA : (actD.act h.val).obj A₁ = A₂) (hB : (actD.act h.val).obj B₁ = B₂)
          (a₁ b₁ : D.Hom A₁ B₁) (hab : a₁ = b₁)
          (a₂ : D.Hom A₂ B₂) (ha : homCast hA hB ((actD.act h.val).map1 a₁) = a₂)
          (b₂ b₃ : D.Hom A₂ B₂) (hb : homCast hA hB ((actD.act h.val).map1 b₁) = b₂) (hb23 : b₂ = b₃)
          (ha3 : a₂ = b₃),
          twoCellCast rfl rfl rfl hb23
            (twoCellCast hA hB ha hb
              ((actD.act h.val).map2 (twoCellCast rfl rfl rfl hab (D.vid a₁)))) =
          twoCellCast rfl rfl rfl ha3 (D.vid a₂) := by
        intro A₁ A₂ B₁ B₂ hA hB a₁ b₁ hab a₂ ha b₂ b₃ hb hb23 ha3
        subst hab; subst hA; subst hB; subst ha; subst hb; subst hb23
        dsimp only [twoCellCast]
        rw [(actD.act h.val).map2_vid]
      exact hvid _ _ _ _ (heq_obj x.src) (d.fixed h.val h.property) _ _ _ _ rfl _ _ _ _ _
    map1_comp := fun {x y z} v u => by
      dsimp only [laxSlice, laxSliceComp]
      have haux : ∀ (f₁ f₂ : C.Hom (objFn x).src (objFn z).src) (hf : f₁ = f₂)
          (c₁ : D.TwoCell (objFn x).arr (D.comp (objFn z).arr (F.toTwoFunctor.map1 f₁)))
          (c₂ : D.TwoCell (objFn x).arr (D.comp (objFn z).arr (F.toTwoFunctor.map1 f₂))),
          twoCellCast rfl rfl rfl (congrArg (fun m => D.comp (objFn z).arr (F.toTwoFunctor.map1 m)) hf) c₁ = c₂ →
          LaxSliceHom.mk f₁ c₁ = LaxSliceHom.mk f₂ c₂ := by
        intro f₁ f₂ hf c₁ c₂ hc; subst hf; subst hc; rfl
      refine haux _ _ ((actC.act h.val).map1_comp v.map u.map) _ _ ?_
      have hmain : ∀ (A₁ A₂ B₁ B₂ E₁ E₂ : D.Obj)
          (hA : (actD.act h.val).obj A₁ = A₂) (hB : (actD.act h.val).obj B₁ = B₂)
          (hE : (actD.act h.val).obj E₁ = E₂)
          (xA : D.Hom A₁ E₁) (yB : D.Hom B₁ E₁) (zC : D.Hom (F.toTwoFunctor.obj z.src) E₁)
          (m_v : D.Hom B₁ (F.toTwoFunctor.obj z.src)) (m_u : D.Hom A₁ B₁)
          (m_vu : D.Hom A₁ (F.toTwoFunctor.obj z.src)) (hmvu : m_vu = D.comp m_v m_u)
          (vc : D.TwoCell yB (D.comp zC m_v)) (uc : D.TwoCell xA (D.comp yB m_u))
          (hZ : (actD.act h.val).obj (F.toTwoFunctor.obj z.src) = F.toTwoFunctor.obj ((actC.act h.val).obj z.src))
          (xA2 : D.Hom A₂ E₂) (yB2 : D.Hom B₂ E₂)
          (zC2 : D.Hom (F.toTwoFunctor.obj ((actC.act h.val).obj z.src)) E₂)
          (mv2 : D.Hom B₂ (F.toTwoFunctor.obj ((actC.act h.val).obj z.src)))
          (mu2 : D.Hom A₂ B₂) (mvu2 : D.Hom A₂ (F.toTwoFunctor.obj ((actC.act h.val).obj z.src)))
          (hmvu2 : mvu2 = D.comp mv2 mu2)
          (hxA : homCast hA hE ((actD.act h.val).map1 xA) = xA2)
          (hyB : homCast hB hE ((actD.act h.val).map1 yB) = yB2)
          (hzC : homCast hZ hE ((actD.act h.val).map1 zC) = zC2)
          (hmv : homCast hB hZ ((actD.act h.val).map1 m_v) = mv2)
          (hmu : homCast hA hB ((actD.act h.val).map1 m_u) = mu2)
          (hmvu_eq : homCast hA hZ ((actD.act h.val).map1 m_vu) = mvu2)
          (hStep : D.comp (D.comp zC m_v) m_u = D.comp zC m_vu)
          (hEnd1 : homCast hA hE ((actD.act h.val).map1 (D.comp zC m_vu)) = D.comp zC2 mvu2)
          (hEnd2 : D.comp zC2 mvu2 = D.comp zC2 (D.comp mv2 mu2))
          (hU2 : homCast hA hE ((actD.act h.val).map1 (D.comp yB m_u)) = D.comp yB2 mu2)
          (hV2 : homCast hB hE ((actD.act h.val).map1 (D.comp zC m_v)) = D.comp zC2 mv2),
          twoCellCast rfl rfl rfl hEnd2
            (twoCellCast hA hE hxA hEnd1
              ((actD.act h.val).map2
                (twoCellCast rfl rfl rfl hStep
                  (D.vcomp (D.hcomp vc (D.vid m_u)) uc)))) =
          twoCellCast rfl rfl rfl (D.assoc zC2 mv2 mu2)
            (D.vcomp
              (D.hcomp (twoCellCast hB hE hyB hV2 ((actD.act h.val).map2 vc)) (D.vid mu2))
              (twoCellCast hA hE hxA hU2 ((actD.act h.val).map2 uc))) := by
        intro A₁ A₂ B₁ B₂ E₁ E₂ hA hB hE xA yB zC m_v m_u m_vu hmvu vc uc
          hZ xA2 yB2 zC2 mv2 mu2 mvu2 hmvu2
          hxA hyB hzC hmv hmu hmvu_eq hStep hEnd1 hEnd2 hU2 hV2
        subst hmvu; subst hmvu2
        have hstep_gen : ∀ (P Q : D.Obj) (p q r : D.Hom P Q) (hqr : q = r) (γ : D.TwoCell p q)
            (P' Q' : D.Obj) (hP : (actD.act h.val).obj P = P') (hQ : (actD.act h.val).obj Q = Q')
            (p' r' s' : D.Hom P' Q')
            (hp : homCast hP hQ ((actD.act h.val).map1 p) = p')
            (hr : homCast hP hQ ((actD.act h.val).map1 r) = r')
            (hrs : r' = s')
            (hqs : homCast hP hQ ((actD.act h.val).map1 q) = s'),
            twoCellCast rfl rfl rfl hrs
              (twoCellCast hP hQ hp hr ((actD.act h.val).map2 (twoCellCast rfl rfl rfl hqr γ))) =
            twoCellCast hP hQ hp hqs ((actD.act h.val).map2 γ) := by
          intro P Q p q r hqr γ P' Q' hP hQ p' r' s' hp hr hrs hqs
          subst hqr; subst hP; subst hQ; subst hp; subst hr; subst hrs; rfl
        have hq : homCast hA hE ((actD.act h.val).map1 (D.comp (D.comp zC m_v) m_u)) =
            D.comp (D.comp zC2 mv2) mu2 := by
          rw [(actD.act h.val).map1_comp, (actD.act h.val).map1_comp]
          have h1 : ∀ (X₁ X₂ Y₁ Y₂ Z₁ Z₂ : D.Obj) (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ' : Z₁ = Z₂)
              (g₁ : D.Hom Y₁ Z₁) (f₁ : D.Hom X₁ Y₁),
              homCast hX hZ' (D.comp g₁ f₁) = D.comp (homCast hY hZ' g₁) (homCast hX hY f₁) := by
            intro X₁ X₂ Y₁ Y₂ Z₁ Z₂ hX hY hZ' g₁ f₁; subst hX; subst hY; subst hZ'; rfl
          rw [h1 _ _ _ _ _ _ hA hB hE, h1 _ _ _ _ _ _ hB hZ hE, hzC, hmv, hmu]
        rw [hstep_gen _ _ _ _ _ hStep _ _ _ hA hE _ _ _ hxA hEnd1 hEnd2
          (hq.trans (D.assoc zC2 mv2 mu2))]
        rw [(actD.act h.val).map2_vcomp]
        have hv : ∀ (P Q : D.Obj) (hP : P = A₂) (hQ : Q = E₂)
            (a b c : D.Hom P Q) (a' b' c' d' : D.Hom A₂ E₂)
            (ha : homCast hP hQ a = a') (hb : homCast hP hQ b = b')
            (hc : homCast hP hQ c = c') (hcd : c' = d')
            (β : D.TwoCell b c) (α : D.TwoCell a b),
            twoCellCast hP hQ ha (hc.trans hcd) (D.vcomp β α) =
            twoCellCast rfl rfl rfl hcd
              (D.vcomp (twoCellCast hP hQ hb hc β) (twoCellCast hP hQ ha hb α)) := by
          intro P Q hP hQ a b c a' b' c' d' ha hb hc hcd β α
          subst hP; subst hQ; subst ha; subst hb; subst hc; subst hcd; rfl
        rw [hv _ _ hA hE _ _ _ _ _ _ _ hxA hU2 hq (D.assoc zC2 mv2 mu2)]
        congr 1; congr 1
        have hh := (actD.act h.val).map2_hcomp vc (D.vid m_u)
        rw [(actD.act h.val).map2_vid] at hh
        have hlift : ∀ (P₁ P₂ Q₁ Q₂ R₁ R₂ : D.Obj)
            (hP : P₁ = P₂) (hQ : Q₁ = Q₂) (hR : R₁ = R₂)
            (g₁ g₂ : D.Hom Q₁ R₁) (f₁ : D.Hom P₁ Q₁)
            (c₁ c₂ : D.Hom P₁ R₁)
            (hc₁ : c₁ = D.comp g₁ f₁) (hc₂ : c₂ = D.comp g₂ f₁)
            (g₁' g₂' : D.Hom Q₂ R₂) (f₁' : D.Hom P₂ Q₂)
            (hg₁ : homCast hQ hR g₁ = g₁') (hg₂ : homCast hQ hR g₂ = g₂')
            (hf₁ : homCast hP hQ f₁ = f₁')
            (hcast₁ : homCast hP hR c₁ = D.comp g₁' f₁')
            (hcast₂ : homCast hP hR c₂ = D.comp g₂' f₁')
            (γ : D.TwoCell c₁ c₂) (β : D.TwoCell g₁ g₂),
            twoCellCast rfl rfl hc₁ hc₂ γ = D.hcomp β (D.vid f₁) →
            twoCellCast hP hR hcast₁ hcast₂ γ =
              D.hcomp (twoCellCast hQ hR hg₁ hg₂ β) (D.vid f₁') := by
          intro P₁ P₂ Q₁ Q₂ R₁ R₂ hP hQ hR g₁ g₂ f₁ c₁ c₂ hc₁ hc₂
            g₁' g₂' f₁' hg₁ hg₂ hf₁ hcast₁ hcast₂ γ β hγ
          subst hP; subst hQ; subst hR; subst hc₁; subst hc₂
          subst hg₁; subst hg₂; subst hf₁; subst hγ; rfl
        exact hlift _ _ _ _ _ _ hA hB hE _ _ _ _ _
          ((actD.act h.val).map1_comp yB m_u) ((actD.act h.val).map1_comp (D.comp zC m_v) m_u)
          _ _ _ hyB hV2 hmu hU2 hq _ _ hh
      have hcast2 : ∀ {p q r : D.Hom (F.toTwoFunctor.obj (objFn x).src) d.val}
          (hpq : p = q) (hqr : q = r) (c : D.TwoCell (objFn x).arr p),
          twoCellCast rfl rfl rfl hqr (twoCellCast rfl rfl rfl hpq c) =
            twoCellCast rfl rfl rfl (hpq.trans hqr) c := by
        intro p q r hpq hqr c; subst hpq; subst hqr; rfl
      have hEq := hmain _ _ _ _ _ _ (heq_obj x.src) (heq_obj y.src) (d.fixed h.val h.property)
        x.arr y.arr z.arr (F.toTwoFunctor.map1 v.map) (F.toTwoFunctor.map1 u.map)
        (F.toTwoFunctor.map1 (C.comp v.map u.map)) (F.toTwoFunctor.map1_comp v.map u.map)
        v.cell u.cell
        (heq_obj z.src)
        (objFn x).arr (objFn y).arr (objFn z).arr
        (F.toTwoFunctor.map1 ((actC.act h.val).map1 v.map))
        (F.toTwoFunctor.map1 ((actC.act h.val).map1 u.map))
        (F.toTwoFunctor.map1 ((actC.act h.val).map1 (C.comp v.map u.map)))
        (by rw [(actC.act h.val).map1_comp, F.toTwoFunctor.map1_comp])
        rfl rfl rfl (heq_map1 v.map) (heq_map1 u.map) (heq_map1 (C.comp v.map u.map))
        ((D.assoc z.arr (F.toTwoFunctor.map1 v.map) (F.toTwoFunctor.map1 u.map)).trans
          (congrArg (D.comp z.arr) (F.toTwoFunctor.map1_comp v.map u.map).symm))
        (hcomp_cast (C.comp v.map u.map))
        (by rw [(actC.act h.val).map1_comp, F.toTwoFunctor.map1_comp])
        (hcomp_cast u.map) (hcomp_cast v.map)
      have hStepEq :
          twoCellCast rfl rfl rfl (congrArg (D.comp z.arr) (F.toTwoFunctor.map1_comp v.map u.map).symm)
            (twoCellCast rfl rfl rfl (D.assoc z.arr (F.toTwoFunctor.map1 v.map) (F.toTwoFunctor.map1 u.map))
              (D.vcomp (D.hcomp v.cell (D.vid (F.toTwoFunctor.map1 u.map))) u.cell)) =
          twoCellCast rfl rfl rfl
            ((D.assoc z.arr (F.toTwoFunctor.map1 v.map) (F.toTwoFunctor.map1 u.map)).trans
              (congrArg (D.comp z.arr) (F.toTwoFunctor.map1_comp v.map u.map).symm))
            (D.vcomp (D.hcomp v.cell (D.vid (F.toTwoFunctor.map1 u.map))) u.cell) := by
        have hc : ∀ {p q r : D.Hom (F.toTwoFunctor.obj x.src) d.val}
            (hpq : p = q) (hqr : q = r) (c : D.TwoCell x.arr p),
            twoCellCast rfl rfl rfl hqr (twoCellCast rfl rfl rfl hpq c) =
              twoCellCast rfl rfl rfl (hpq.trans hqr) c := by
          intro p q r hpq hqr c; subst hpq; subst hqr; rfl
        exact hc _ _ _
      rw [hStepEq]
      have hwrap : ∀ {p q r : D.Hom (F.toTwoFunctor.obj (objFn x).src) d.val}
          (hpq : p = q) (hqr : q = r) (c : D.TwoCell (objFn x).arr p) (d' : D.TwoCell (objFn x).arr q),
          twoCellCast rfl rfl rfl hpq c = d' →
          twoCellCast rfl rfl rfl (hpq.trans hqr) c = twoCellCast rfl rfl rfl hqr d' := by
        intro p q r hpq hqr c d' hcd; subst hpq; subst hqr; subst hcd; rfl
      exact hwrap _ (congrArg (D.comp (objFn z).arr)
        (F.toTwoFunctor.map1_comp ((actC.act h.val).map1 v.map) ((actC.act h.val).map1 u.map)).symm)
        _ _ hEq
    map2 := fun {x y} {u v} θ =>
      { cell := (actC.act h.val).map2 θ.cell
        coh := by
          have hcoh := congrArg (actD.act h.val).map2 θ.coh
          rw [(actD.act h.val).map2_vcomp] at hcoh
          have hmap := (actD.act h.val).map2_hcomp (D.vid y.arr) (F.toTwoFunctor.map2 θ.cell)
          rw [(actD.act h.val).map2_vid] at hmap
          have haux : ∀ (A₁ A₂ B₁ B₂ E₁ E₂ : D.Obj)
              (hA : A₁ = A₂) (hB : B₁ = B₂) (hE : E₁ = E₂)
              (xA : D.Hom A₁ E₁) (yB : D.Hom B₁ E₁)
              (f₁ f₂ : D.Hom A₁ B₁) (c₁ c₂ : D.Hom A₁ E₁)
              (hc₁ : c₁ = D.comp yB f₁) (hc₂ : c₂ = D.comp yB f₂)
              (xA2 : D.Hom A₂ E₂) (yB2 : D.Hom B₂ E₂)
              (f₁' f₂' : D.Hom A₂ B₂)
              (hxA : homCast hA hE xA = xA2) (hyB : homCast hB hE yB = yB2)
              (hf₁ : homCast hA hB f₁ = f₁') (hf₂ : homCast hA hB f₂ = f₂')
              (hcast₁ : homCast hA hE c₁ = D.comp yB2 f₁')
              (hcast₂ : homCast hA hE c₂ = D.comp yB2 f₂')
              (uc : D.TwoCell xA c₁) (vc : D.TwoCell xA c₂)
              (k : D.TwoCell c₁ c₂) (m : D.TwoCell f₁ f₂) (m' : D.TwoCell f₁' f₂'),
              twoCellCast rfl rfl hc₁ hc₂ k = D.hcomp (D.vid yB) m →
              twoCellCast hA hB hf₁ hf₂ m = m' →
              D.vcomp k uc = vc →
              D.vcomp (D.hcomp (D.vid yB2) m') (twoCellCast hA hE hxA hcast₁ uc) =
                twoCellCast hA hE hxA hcast₂ vc := by
            intro A₁ A₂ B₁ B₂ E₁ E₂ hA hB hE xA yB f₁ f₂ c₁ c₂ hc₁ hc₂
              xA2 yB2 f₁' f₂' hxA hyB hf₁ hf₂ hcast₁ hcast₂ uc vc k m m' hk hm hv
            subst hA; subst hB; subst hE; subst hc₁; subst hc₂
            subst hxA; subst hyB; subst hf₁; subst hf₂; subst hk; subst hm; subst hv; rfl
          exact haux _ _ _ _ _ _ (heq_obj x.src) (heq_obj y.src) (d.fixed h.val h.property)
            _ _ _ _ _ _
            ((actD.act h.val).map1_comp y.arr (F.toTwoFunctor.map1 u.map))
            ((actD.act h.val).map1_comp y.arr (F.toTwoFunctor.map1 v.map))
            _ _ _ _ rfl rfl (heq_map1 u.map) (heq_map1 v.map)
            (hcomp_cast u.map) (hcomp_cast v.map)
            _ _ _ _ _ hmap (heq_map2 θ.cell) hcoh }
    map2_vid := fun u => by
      dsimp only [laxSlice]; congr 1; exact (actC.act h.val).map2_vid u.map
    map2_vcomp := fun β α => by
      dsimp only [laxSlice]; congr 1; exact (actC.act h.val).map2_vcomp β.cell α.cell
    map2_hcomp := fun {x y z} {v₁ v₂} {u₁ u₂} β α => by
      have hC := (actC.act h.val).map2_hcomp β.cell α.cell
      dsimp only [laxSlice]
      have haux : ∀ {A B : LaxSliceObj F.toTwoFunctor d.val}
          (p₁ p₂ q₁ q₂ : LaxSliceHom A B) (hp : p₁ = p₂) (hq : q₁ = q₂)
          (γ : LaxSliceTwoCell p₁ q₁) (δ : LaxSliceTwoCell p₂ q₂),
          twoCellCast rfl rfl (congrArg LaxSliceHom.map hp) (congrArg LaxSliceHom.map hq) γ.cell = δ.cell →
          @twoCellCast (laxSlice F.toTwoFunctor d.val) A A B B p₁ q₁ p₂ q₂ rfl rfl hp hq γ = δ := by
        intro A B p₁ p₂ q₁ q₂ hp hq γ δ hval
        subst hp; subst hq; cases γ; cases δ; dsimp only [twoCellCast] at hval; subst hval; rfl
      exact haux _ _ _ _ _ _ _ _ hC }

private lemma laxSliceTwoCell_cast_eq {C D : TwoCat} {F : TwoFunctor C D} {d : D.Obj}
    {A₁ A₂ B₁ B₂ : LaxSliceObj F d} (hA : A₁ = A₂) (hB : B₁ = B₂)
    {u₁ v₁ : LaxSliceHom A₁ B₁} {u₂ v₂ : LaxSliceHom A₂ B₂}
    (hu : @homCast (laxSlice F d) _ _ _ _ hA hB u₁ = u₂)
    (hv : @homCast (laxSlice F d) _ _ _ _ hA hB v₁ = v₂)
    (γ₁ : LaxSliceTwoCell u₁ v₁) (γ₂ : LaxSliceTwoCell u₂ v₂)
    (hcell : twoCellCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB)
      (by subst hA; subst hB; subst hu; rfl)
      (by subst hA; subst hB; subst hv; rfl) γ₁.cell = γ₂.cell) :
    @twoCellCast (laxSlice F d) _ _ _ _ _ _ _ _ hA hB hu hv γ₁ = γ₂ := by
  subst hA; subst hB; subst hu; subst hv
  cases γ₁; cases γ₂; dsimp only [twoCellCast] at hcell; subst hcell; rfl

private theorem part1 (G : Grp) (C D : TwoCat)
    (actC : TwoCatAction G C) (actD : TwoCatAction G D)
    (F : EquivTwoFunctor G actC actD) (H : Subgroup G) (d : FixedObj actD H) :
    ∃ actSlice : TwoCatAction (subgroupGrp G H) (laxSlice F.toTwoFunctor d.val),
      (∀ (h : (subgroupGrp G H).Carrier) (x : LaxSliceObj F.toTwoFunctor d.val),
        ((actSlice.act h).obj x).src = (actC.act h.val).obj x.src) ∧
      Nonempty (TwoCatIso
        (fixedTwoCat actSlice (topSubgroup (subgroupGrp G H)))
        (laxSlice (fixedFunctor F H) d)) := by
  have hact_one : sliceActFunctor F d (subgroupGrp G H).one =
      TwoFunctor.id (laxSlice F.toTwoFunctor d.val) := by
    have hobj : (sliceActFunctor F d (subgroupGrp G H).one).obj =
        (TwoFunctor.id (laxSlice F.toTwoFunctor d.val)).obj := by
      funext x
      cases x with
      | mk c γ =>
        dsimp only [sliceActFunctor, TwoFunctor.id, subgroupGrp]
        have haux : ∀ (ΦC : TwoFunctor C C) (ΦD : TwoFunctor D D)
            (hC : ΦC = TwoFunctor.id C) (hD : ΦD = TwoFunctor.id D)
            (h1 : ΦD.obj (F.toTwoFunctor.obj c) = F.toTwoFunctor.obj (ΦC.obj c))
            (h2 : ΦD.obj d.val = d.val),
            LaxSliceObj.mk (ΦC.obj c) (homCast h1 h2 (ΦD.map1 γ)) = LaxSliceObj.mk c γ := by
          intro ΦC ΦD hC hD h1 h2; subst hC; subst hD; rfl
        exact haux (actC.act G.one) (actD.act G.one) actC.act_one actD.act_one _ _
    refine twoFunctor_ext hobj ?_ ?_
    · intro x y u
      cases x with | mk cx γx =>
      cases y with | mk cy γy =>
      cases u with | mk f α =>
      have haux : ∀ (ΦC : TwoFunctor C C) (ΦD : TwoFunctor D D)
          (hC : ΦC = TwoFunctor.id C) (hD : ΦD = TwoFunctor.id D)
          (hx1 : ΦD.obj (F.toTwoFunctor.obj cx) = F.toTwoFunctor.obj (ΦC.obj cx))
          (hy1 : ΦD.obj (F.toTwoFunctor.obj cy) = F.toTwoFunctor.obj (ΦC.obj cy))
          (hd : ΦD.obj d.val = d.val)
          (hxObj : LaxSliceObj.mk (ΦC.obj cx) (homCast hx1 hd (ΦD.map1 γx)) = LaxSliceObj.mk cx γx)
          (hyObj : LaxSliceObj.mk (ΦC.obj cy) (homCast hy1 hd (ΦD.map1 γy)) = LaxSliceObj.mk cy γy)
          (hc : homCast hx1 hd (ΦD.map1 (D.comp γy (F.toTwoFunctor.map1 f))) =
            D.comp (homCast hy1 hd (ΦD.map1 γy)) (F.toTwoFunctor.map1 (ΦC.map1 f))),
          @homCast (laxSlice F.toTwoFunctor d.val) _ _ _ _ hxObj hyObj
            (LaxSliceHom.mk (ΦC.map1 f) (twoCellCast hx1 hd rfl hc (ΦD.map2 α))) =
          LaxSliceHom.mk f α := by
        intro ΦC ΦD hC hD hx1 hy1 hd hxObj hyObj hc
        subst hC; subst hD; rfl
      exact haux (actC.act G.one) (actD.act G.one) actC.act_one actD.act_one _ _ _ _ _ _
    · intro x y u v θ
      apply laxSliceTwoCell_cast_eq
      dsimp only [sliceActFunctor, TwoFunctor.id, subgroupGrp]
      have haux : ∀ (ΦC : TwoFunctor C C) (hC : ΦC = TwoFunctor.id C)
          (hx : ΦC.obj x.src = x.src) (hy : ΦC.obj y.src = y.src)
          (hu : homCast hx hy (ΦC.map1 u.map) = u.map)
          (hv : homCast hx hy (ΦC.map1 v.map) = v.map),
          twoCellCast hx hy hu hv (ΦC.map2 θ.cell) = θ.cell := by
        intro ΦC hC hx hy hu hv; subst hC; rfl
      exact haux (actC.act G.one) actC.act_one _ _ _ _
  have hact_mul : ∀ a b : (subgroupGrp G H).Carrier,
      sliceActFunctor F d ((subgroupGrp G H).mul a b) =
        TwoFunctor.comp (sliceActFunctor F d a) (sliceActFunctor F d b) := by
    intro a b
    have hobj : (sliceActFunctor F d ((subgroupGrp G H).mul a b)).obj =
        (TwoFunctor.comp (sliceActFunctor F d a) (sliceActFunctor F d b)).obj := by
      funext x
      cases x with
      | mk c γ =>
        dsimp only [sliceActFunctor, TwoFunctor.comp, subgroupGrp]
        have haux : ∀ (ΦC ΨC ΩC : TwoFunctor C C) (ΦD ΨD ΩD : TwoFunctor D D)
            (hC : ΩC = TwoFunctor.comp ΦC ΨC) (hD : ΩD = TwoFunctor.comp ΦD ΨD)
            (h1 : ΩD.obj (F.toTwoFunctor.obj c) = F.toTwoFunctor.obj (ΩC.obj c))
            (h2 : ΩD.obj d.val = d.val)
            (hb1 : ΨD.obj (F.toTwoFunctor.obj c) = F.toTwoFunctor.obj (ΨC.obj c))
            (hb2 : ΨD.obj d.val = d.val)
            (ha1 : ΦD.obj (F.toTwoFunctor.obj (ΨC.obj c)) = F.toTwoFunctor.obj (ΦC.obj (ΨC.obj c)))
            (ha2 : ΦD.obj d.val = d.val),
            LaxSliceObj.mk (ΩC.obj c) (homCast h1 h2 (ΩD.map1 γ)) =
            LaxSliceObj.mk (ΦC.obj (ΨC.obj c))
              (homCast ha1 ha2 (ΦD.map1 (homCast hb1 hb2 (ΨD.map1 γ)))) := by
          intro ΦC ΨC ΩC ΦD ΨD ΩD hC hD h1 h2 hb1 hb2 ha1 ha2
          subst hC; subst hD
          dsimp only [TwoFunctor.comp] at h1 h2 ⊢
          congr 1
          have htr : ∀ (A₁ A₂ A₃ B₁ B₂ B₃ : D.Obj)
              (h12 : A₁ = A₂) (h23 : A₂ = A₃) (k12 : B₁ = B₂) (k23 : B₂ = B₃)
              (g1 : D.Hom A₁ B₁),
              homCast (h12.trans h23) (k12.trans k23) g1 =
                homCast h23 k23 (homCast h12 k12 g1) := by
            intro A₁ A₂ A₃ B₁ B₂ B₃ h12 h23 k12 k23 g1
            subst h12; subst h23; subst k12; subst k23; rfl
          have hnat : ∀ (A₁ A₂ B₁ B₂ : D.Obj) (hA : A₁ = A₂) (hB : B₁ = B₂) (g1 : D.Hom A₁ B₁),
              homCast (congrArg ΦD.obj hA) (congrArg ΦD.obj hB) (ΦD.map1 g1) =
                ΦD.map1 (homCast hA hB g1) := by
            intro A₁ A₂ B₁ B₂ hA hB g1; subst hA; subst hB; rfl
          rw [← hnat _ _ _ _ hb1 hb2 (ΨD.map1 γ)]
          exact htr _ _ _ _ _ _ (congrArg ΦD.obj hb1) ha1 (congrArg ΦD.obj hb2) ha2 (ΦD.map1 (ΨD.map1 γ))
        exact haux (actC.act a.val) (actC.act b.val) (actC.act (G.mul a.val b.val))
          (actD.act a.val) (actD.act b.val) (actD.act (G.mul a.val b.val))
          (actC.act_mul a.val b.val) (actD.act_mul a.val b.val) _ _ _ _ _ _
    refine twoFunctor_ext hobj ?_ ?_
    · intro x y u
      cases x with | mk cx γx =>
      cases y with | mk cy γy =>
      cases u with | mk f α =>
      dsimp only [sliceActFunctor, TwoFunctor.comp, subgroupGrp]
      have haux : ∀ (ΦC ΨC ΩC : TwoFunctor C C) (ΦD ΨD ΩD : TwoFunctor D D)
          (hC : ΩC = TwoFunctor.comp ΦC ΨC) (hD : ΩD = TwoFunctor.comp ΦD ΨD)
          (hx : ΩD.obj (F.toTwoFunctor.obj cx) = F.toTwoFunctor.obj (ΩC.obj cx))
          (hy : ΩD.obj (F.toTwoFunctor.obj cy) = F.toTwoFunctor.obj (ΩC.obj cy))
          (hd : ΩD.obj d.val = d.val)
          (hbx : ΨD.obj (F.toTwoFunctor.obj cx) = F.toTwoFunctor.obj (ΨC.obj cx))
          (hby : ΨD.obj (F.toTwoFunctor.obj cy) = F.toTwoFunctor.obj (ΨC.obj cy))
          (hbd : ΨD.obj d.val = d.val)
          (hax : ΦD.obj (F.toTwoFunctor.obj (ΨC.obj cx)) = F.toTwoFunctor.obj (ΦC.obj (ΨC.obj cx)))
          (hay : ΦD.obj (F.toTwoFunctor.obj (ΨC.obj cy)) = F.toTwoFunctor.obj (ΦC.obj (ΨC.obj cy)))
          (had : ΦD.obj d.val = d.val)
          (hOx : LaxSliceObj.mk (ΩC.obj cx) (homCast hx hd (ΩD.map1 γx)) =
            LaxSliceObj.mk (ΦC.obj (ΨC.obj cx)) (homCast hax had (ΦD.map1 (homCast hbx hbd (ΨD.map1 γx)))))
          (hOy : LaxSliceObj.mk (ΩC.obj cy) (homCast hy hd (ΩD.map1 γy)) =
            LaxSliceObj.mk (ΦC.obj (ΨC.obj cy)) (homCast hay had (ΦD.map1 (homCast hby hbd (ΨD.map1 γy)))))
          (hcΩ : homCast hx hd (ΩD.map1 (D.comp γy (F.toTwoFunctor.map1 f))) =
            D.comp (homCast hy hd (ΩD.map1 γy)) (F.toTwoFunctor.map1 (ΩC.map1 f)))
          (hcΨ : homCast hbx hbd (ΨD.map1 (D.comp γy (F.toTwoFunctor.map1 f))) =
            D.comp (homCast hby hbd (ΨD.map1 γy)) (F.toTwoFunctor.map1 (ΨC.map1 f)))
          (hcΦ : homCast hax had (ΦD.map1 (D.comp (homCast hby hbd (ΨD.map1 γy)) (F.toTwoFunctor.map1 (ΨC.map1 f)))) =
            D.comp (homCast hay had (ΦD.map1 (homCast hby hbd (ΨD.map1 γy))))
              (F.toTwoFunctor.map1 (ΦC.map1 (ΨC.map1 f)))),
          @homCast (laxSlice F.toTwoFunctor d.val) _ _ _ _ hOx hOy
            (LaxSliceHom.mk (ΩC.map1 f) (twoCellCast hx hd rfl hcΩ (ΩD.map2 α))) =
          LaxSliceHom.mk (ΦC.map1 (ΨC.map1 f))
            (twoCellCast hax had rfl hcΦ (ΦD.map2 (twoCellCast hbx hbd rfl hcΨ (ΨD.map2 α)))) := by
        intro ΦC ΨC ΩC ΦD ΨD ΩD hC hD hx hy hd hbx hby hbd hax hay had hOx hOy hcΩ hcΨ hcΦ
        subst hC; subst hD
        dsimp only [TwoFunctor.comp] at hx hy hd hOx hOy hcΩ ⊢
        have hproj : ∀ {c : C.Obj} {a b : D.Hom (F.toTwoFunctor.obj c) d.val},
            LaxSliceObj.mk c a = LaxSliceObj.mk c b → a = b := by
          intro c a b h; injection h
        have hOx' : homCast hx hd (ΦD.map1 (ΨD.map1 γx)) =
            homCast hax had (ΦD.map1 (homCast hbx hbd (ΨD.map1 γx))) := hproj hOx
        have hOy' : homCast hy hd (ΦD.map1 (ΨD.map1 γy)) =
            homCast hay had (ΦD.map1 (homCast hby hbd (ΨD.map1 γy))) := hproj hOy
        have hstep : ∀ (Ax1 Ax2 : D.Hom (F.toTwoFunctor.obj (ΦC.obj (ΨC.obj cx))) d.val)
            (Ay1 Ay2 : D.Hom (F.toTwoFunctor.obj (ΦC.obj (ΨC.obj cy))) d.val)
            (hAx : Ax1 = Ax2) (hAy : Ay1 = Ay2)
            (c1 : D.TwoCell Ax1 (D.comp Ay1 (F.toTwoFunctor.map1 (ΦC.map1 (ΨC.map1 f)))))
            (c2 : D.TwoCell Ax2 (D.comp Ay2 (F.toTwoFunctor.map1 (ΦC.map1 (ΨC.map1 f))))),
            twoCellCast rfl rfl hAx (congrArg (fun m => D.comp m (F.toTwoFunctor.map1 (ΦC.map1 (ΨC.map1 f)))) hAy) c1 = c2 →
            @homCast (laxSlice F.toTwoFunctor d.val)
              (LaxSliceObj.mk (ΦC.obj (ΨC.obj cx)) Ax1)
              (LaxSliceObj.mk (ΦC.obj (ΨC.obj cx)) Ax2)
              (LaxSliceObj.mk (ΦC.obj (ΨC.obj cy)) Ay1)
              (LaxSliceObj.mk (ΦC.obj (ΨC.obj cy)) Ay2)
              (congrArg (LaxSliceObj.mk _) hAx) (congrArg (LaxSliceObj.mk _) hAy)
              (LaxSliceHom.mk (ΦC.map1 (ΨC.map1 f)) c1) =
            LaxSliceHom.mk (ΦC.map1 (ΨC.map1 f)) c2 := by
          intro Ax1 Ax2 Ay1 Ay2 hAx hAy c1 c2 hc; subst hAx; subst hAy; subst hc; rfl
        refine hstep _ _ _ _ hOx' hOy' _ _ ?_
        have hnat2 : ∀ (P₁ P₂ Q₁ Q₂ : D.Obj) (hP : P₁ = P₂) (hQ : Q₁ = Q₂)
            (u₁ v₁ : D.Hom P₁ Q₁) (u₂ v₂ : D.Hom P₂ Q₂)
            (hu : homCast hP hQ u₁ = u₂) (hv : homCast hP hQ v₁ = v₂)
            (β : D.TwoCell u₁ v₁),
            twoCellCast (congrArg ΦD.obj hP) (congrArg ΦD.obj hQ)
              (by subst hP; subst hQ; subst hu; rfl)
              (by subst hP; subst hQ; subst hv; rfl)
              (ΦD.map2 β) =
            ΦD.map2 (twoCellCast hP hQ hu hv β) := by
          intro P₁ P₂ Q₁ Q₂ hP hQ u₁ v₁ u₂ v₂ hu hv β
          subst hP; subst hQ; subst hu; subst hv; rfl
        have hcomp2 : ∀ (P₁ P₂ P₃ Q₁ Q₂ Q₃ : D.Obj)
            (h12 : P₁ = P₂) (h23 : P₂ = P₃) (k12 : Q₁ = Q₂) (k23 : Q₂ = Q₃)
            (u₁ v₁ : D.Hom P₁ Q₁) (u₂ v₂ : D.Hom P₂ Q₂) (u₃ v₃ : D.Hom P₃ Q₃)
            (hu1 : homCast h12 k12 u₁ = u₂) (hv1 : homCast h12 k12 v₁ = v₂)
            (hu2 : homCast h23 k23 u₂ = u₃) (hv2 : homCast h23 k23 v₂ = v₃)
            (hu3 : homCast (h12.trans h23) (k12.trans k23) u₁ = u₃)
            (hv3 : homCast (h12.trans h23) (k12.trans k23) v₁ = v₃)
            (β : D.TwoCell u₁ v₁),
            twoCellCast (h12.trans h23) (k12.trans k23) hu3 hv3 β =
            twoCellCast h23 k23 hu2 hv2 (twoCellCast h12 k12 hu1 hv1 β) := by
          intro P₁ P₂ P₃ Q₁ Q₂ Q₃ h12 h23 k12 k23 u₁ v₁ u₂ v₂ u₃ v₃ hu1 hv1 hu2 hv2 hu3 hv3 β
          subst h12; subst h23; subst k12; subst k23; subst hu1; subst hv1; subst hu2; subst hv2; rfl
        have hflat : ∀ (P₁ P₂ Q₁ Q₂ : D.Obj) (hP : P₁ = P₂) (hQ : Q₁ = Q₂)
            (u₁ v₁ : D.Hom P₁ Q₁) (u₂ v₂ u₃ v₃ : D.Hom P₂ Q₂)
            (hu : homCast hP hQ u₁ = u₂) (hv : homCast hP hQ v₁ = v₂)
            (hu23 : u₂ = u₃) (hv23 : v₂ = v₃)
            (β : D.TwoCell u₁ v₁),
            twoCellCast rfl rfl hu23 hv23 (twoCellCast hP hQ hu hv β) =
              twoCellCast hP hQ (hu.trans hu23) (hv.trans hv23) β := by
          intro P₁ P₂ Q₁ Q₂ hP hQ u₁ v₁ u₂ v₂ u₃ v₃ hu hv hu23 hv23 β
          subst hP; subst hQ; subst hu; subst hv; subst hu23; subst hv23; rfl
        have h1 := hflat _ _ _ _ hx hd _ _ _ _ _ _ rfl hcΩ hOx'
          (congrArg (fun m => D.comp m (F.toTwoFunctor.map1 (ΦC.map1 (ΨC.map1 f)))) hOy')
          (ΦD.map2 (ΨD.map2 α))
        have h2 := hnat2 _ _ _ _ hbx hbd _ _ _ _ rfl hcΨ (ΨD.map2 α)
        rw [h1, ← h2]
        exact hcomp2 _ _ _ _ _ _ (congrArg ΦD.obj hbx) hax (congrArg ΦD.obj hbd) had
          _ _ _ _ _ _ _ _ rfl hcΦ _ _ (ΦD.map2 (ΨD.map2 α))
      exact haux (actC.act a.val) (actC.act b.val) (actC.act (G.mul a.val b.val))
        (actD.act a.val) (actD.act b.val) (actD.act (G.mul a.val b.val))
        (actC.act_mul a.val b.val) (actD.act_mul a.val b.val)
        _ _ _ _ _ _ _ _ _ _ _ _ _ _
    · intro x y u v θ
      apply laxSliceTwoCell_cast_eq
      dsimp only [sliceActFunctor, TwoFunctor.comp, subgroupGrp]
      have haux : ∀ (ΦC ΨC ΩC : TwoFunctor C C) (hC : ΩC = TwoFunctor.comp ΦC ΨC)
          (hx : ΩC.obj x.src = ΦC.obj (ΨC.obj x.src))
          (hy : ΩC.obj y.src = ΦC.obj (ΨC.obj y.src))
          (hu : homCast hx hy (ΩC.map1 u.map) = ΦC.map1 (ΨC.map1 u.map))
          (hv : homCast hx hy (ΩC.map1 v.map) = ΦC.map1 (ΨC.map1 v.map)),
          twoCellCast hx hy hu hv (ΩC.map2 θ.cell) = ΦC.map2 (ΨC.map2 θ.cell) := by
        intro ΦC ΨC ΩC hC hx hy hu hv; subst hC; rfl
      exact haux (actC.act a.val) (actC.act b.val) (actC.act (G.mul a.val b.val))
        (actC.act_mul a.val b.val) _ _ _ _
  let actSlice : TwoCatAction (subgroupGrp G H) (laxSlice F.toTwoFunctor d.val) :=
    { act := sliceActFunctor F d
      act_one := hact_one
      act_mul := hact_mul }
  refine ⟨actSlice, fun h x => rfl, ⟨?_⟩⟩
  let toFun : TwoFunctor (fixedTwoCat actSlice (topSubgroup (subgroupGrp G H)))
      (laxSlice (fixedFunctor F H) d) :=
    { obj := fun X =>
        { src :=
            { val := X.val.src
              fixed := fun g hg => congrArg LaxSliceObj.src (X.fixed ⟨g, hg⟩ trivial) }
          arr :=
            { val := X.val.arr
              fixed := fun g hg => by
                have hfix := X.fixed ⟨g, hg⟩ trivial
                have hsrc : (actC.act g).obj X.val.src = X.val.src :=
                  congrArg LaxSliceObj.src hfix
                have harr : ∀ (c₁ c₂ : C.Obj) (hc : c₁ = c₂)
                    (a₁ : D.Hom (F.toTwoFunctor.obj c₁) d.val)
                    (a₂ : D.Hom (F.toTwoFunctor.obj c₂) d.val),
                    LaxSliceObj.mk c₁ a₁ = LaxSliceObj.mk c₂ a₂ →
                    homCast (congrArg F.toTwoFunctor.obj hc) rfl a₁ = a₂ := by
                  intro c₁ c₂ hc a₁ a₂ h; subst hc; cases h; rfl
                have h1 := harr _ _ hsrc _ _ hfix
                have htr : ∀ (A₁ A₂ A₃ B₁ B₂ : D.Obj)
                    (h12 : A₁ = A₂) (h23 : A₂ = A₃) (hB : B₁ = B₂) (u : D.Hom A₁ B₁),
                    homCast h23 rfl (homCast h12 hB u) = homCast (h12.trans h23) hB u := by
                  intro A₁ A₂ A₃ B₁ B₂ h12 h23 hB u; subst h12; subst h23; subst hB; rfl
                rw [htr] at h1
                exact h1 } }
      map1 := fun {X Y} u =>
        { map :=
            { val := u.val.map
              fixed := fun g hg => by
                have hfix := u.fixed ⟨g, hg⟩ trivial
                have haux : ∀ (A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val)
                    (hA : A₁ = A₂) (hB : B₁ = B₂)
                    (u₁ : LaxSliceHom A₁ B₁) (u₂ : LaxSliceHom A₂ B₂),
                    @homCast (laxSlice F.toTwoFunctor d.val) _ _ _ _ hA hB u₁ = u₂ →
                    homCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB) u₁.map = u₂.map := by
                  intro A₁ A₂ B₁ B₂ hA hB u₁ u₂ h; subst hA; subst hB; subst h; rfl
                exact haux _ _ _ _ (X.fixed ⟨g, hg⟩ trivial) (Y.fixed ⟨g, hg⟩ trivial) _ _ hfix }
          cell :=
            { val := u.val.cell
              fixed := fun g hg => by
                have hfix := u.fixed ⟨g, hg⟩ trivial
                have haux : ∀ (A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val)
                    (hA : A₁ = A₂) (hB : B₁ = B₂)
                    (u₁ : LaxSliceHom A₁ B₁) (u₂ : LaxSliceHom A₂ B₂)
                    (hu : @homCast (laxSlice F.toTwoFunctor d.val) _ _ _ _ hA hB u₁ = u₂)
                    (hsrcA : (actD.act g).obj (F.toTwoFunctor.obj X.val.src) = F.toTwoFunctor.obj A₁.src)
                    (hd : (actD.act g).obj d.val = d.val)
                    (h1 : homCast hsrcA hd ((actD.act g).map1 X.val.arr) = A₁.arr)
                    (h2 : homCast hsrcA hd ((actD.act g).map1 (D.comp Y.val.arr (F.toTwoFunctor.map1 u.val.map))) =
                      D.comp B₁.arr (F.toTwoFunctor.map1 u₁.map))
                    (hc1 : u₁.cell = twoCellCast hsrcA hd h1 h2 ((actD.act g).map2 u.val.cell))
                    (hA_tot : (actD.act g).obj (F.toTwoFunctor.obj X.val.src) = F.toTwoFunctor.obj A₂.src)
                    (h1_tot : homCast hA_tot hd ((actD.act g).map1 X.val.arr) = A₂.arr)
                    (h2_tot : homCast hA_tot hd ((actD.act g).map1 (D.comp Y.val.arr (F.toTwoFunctor.map1 u.val.map))) =
                      D.comp B₂.arr (F.toTwoFunctor.map1 u₂.map)),
                    twoCellCast hA_tot hd h1_tot h2_tot ((actD.act g).map2 u.val.cell) = u₂.cell := by
                  intro A₁ A₂ B₁ B₂ hA hB u₁ u₂ hu hsrcA hd h1 h2 hc1 hA_tot h1_tot h2_tot
                  subst hA; subst hB; subst hu; exact hc1.symm
                exact haux _ _ _ _ (X.fixed ⟨g, hg⟩ trivial) (Y.fixed ⟨g, hg⟩ trivial) _ _ hfix
                  _ (d.fixed g hg) rfl _ rfl _ _ _ } }
      map1_id := fun X => by
        dsimp only [fixedTwoCat, laxSlice]
        congr 1
        have haux : ∀ {A B : FixedObj actD H} {p q₁ q₂ : FixedHom A B}
            (hq : q₁ = q₂) (γ : FixedTwoCell p q₁) (δ : FixedTwoCell p q₂),
            δ.val = twoCellCast rfl rfl rfl (congrArg FixedHom.val hq) γ.val →
            δ = @twoCellCast (fixedTwoCat actD H) A A B B p q₁ p q₂ rfl rfl rfl hq γ := by
          intro A B p q₁ q₂ hq γ δ hval
          subst hq; cases γ; cases δ; dsimp only [twoCellCast] at hval; subst hval; rfl
        exact haux _ _ _ rfl
      map1_comp := fun v u => by
        dsimp only [fixedTwoCat, fixedComp, laxSlice, laxSliceComp]
        congr 1
        have haux : ∀ {A B : FixedObj actD H} {p q₁ q₂ q₃ : FixedHom A B}
            (h12 : q₁ = q₂) (h23 : q₂ = q₃) (γ : FixedTwoCell p q₁) (δ : FixedTwoCell p q₃),
            δ.val = twoCellCast rfl rfl rfl (congrArg FixedHom.val h23)
              (twoCellCast rfl rfl rfl (congrArg FixedHom.val h12) γ.val) →
            δ = @twoCellCast (fixedTwoCat actD H) A A B B p q₂ p q₃ rfl rfl rfl h23
              (@twoCellCast (fixedTwoCat actD H) A A B B p q₁ p q₂ rfl rfl rfl h12 γ) := by
          intro A B p q₁ q₂ q₃ h12 h23 γ δ hval
          subst h12; subst h23; cases γ; cases δ; dsimp only [twoCellCast] at hval; subst hval; rfl
        exact haux _ _ _ _ rfl
      map2 := fun {X Y} {u v} θ =>
        { cell :=
            { val := θ.val.cell
              fixed := fun g hg => by
                have hfix := θ.fixed ⟨g, hg⟩ trivial
                have haux : ∀ (A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val)
                    (hA : A₁ = A₂) (hB : B₁ = B₂)
                    (u₁ v₁ : LaxSliceHom A₁ B₁) (u₂ v₂ : LaxSliceHom A₂ B₂)
                    (hu : @homCast (laxSlice F.toTwoFunctor d.val) _ _ _ _ hA hB u₁ = u₂)
                    (hv : @homCast (laxSlice F.toTwoFunctor d.val) _ _ _ _ hA hB v₁ = v₂)
                    (γ₁ : LaxSliceTwoCell u₁ v₁) (γ₂ : LaxSliceTwoCell u₂ v₂),
                    @twoCellCast (laxSlice F.toTwoFunctor d.val) _ _ _ _ _ _ _ _ hA hB hu hv γ₁ = γ₂ →
                    twoCellCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB)
                      (by subst hA; subst hB; subst hu; rfl)
                      (by subst hA; subst hB; subst hv; rfl) γ₁.cell = γ₂.cell := by
                  intro A₁ A₂ B₁ B₂ hA hB u₁ v₁ u₂ v₂ hu hv γ₁ γ₂ h
                  subst hA; subst hB; subst hu; subst hv; subst h; rfl
                exact haux _ _ _ _ (X.fixed ⟨g, hg⟩ trivial) (Y.fixed ⟨g, hg⟩ trivial)
                  _ _ _ _ _ _ _ _ hfix }
          coh := by
            dsimp only [fixedTwoCat, fixedFunctor]
            cases θ with | mk c hfix =>
            dsimp only
            congr 1
            exact c.coh }
      map2_vid := fun _ => rfl
      map2_vcomp := fun _ _ => rfl
      map2_hcomp := fun _ _ => by
        apply laxSliceTwoCell_cast_eq
        dsimp only [fixedTwoCat, fixedComp, laxSlice, laxSliceComp]
        have haux : ∀ {A B : FixedObj actC H} {p₁ p₂ q₁ q₂ : FixedHom A B}
            (hp : p₁ = p₂) (hq : q₁ = q₂) (γ : FixedTwoCell p₁ q₁) (δ : FixedTwoCell p₂ q₂),
            twoCellCast rfl rfl (congrArg FixedHom.val hp) (congrArg FixedHom.val hq) γ.val = δ.val →
            @twoCellCast (fixedTwoCat actC H) A A B B p₁ q₁ p₂ q₂ rfl rfl hp hq γ = δ := by
          intro A B p₁ p₂ q₁ q₂ hp hq γ δ hval
          subst hp; subst hq; cases γ; cases δ; dsimp only [twoCellCast] at hval; subst hval; rfl
        exact haux _ _ _ _ rfl }
  let invFun : TwoFunctor (laxSlice (fixedFunctor F H) d)
      (fixedTwoCat actSlice (topSubgroup (subgroupGrp G H))) :=
    { obj := fun x =>
        { val := ⟨x.src.val, x.arr.val⟩
          fixed := fun h _ => by
            dsimp only [actSlice, sliceActFunctor]
            have hsrc := x.src.fixed h.val h.property
            have harr := x.arr.fixed h.val h.property
            have haux : ∀ (c₁ c₂ : C.Obj) (hc : c₁ = c₂)
                (a₁ : D.Hom (F.toTwoFunctor.obj c₁) d.val)
                (a₂ : D.Hom (F.toTwoFunctor.obj c₂) d.val),
                homCast (congrArg F.toTwoFunctor.obj hc) rfl a₁ = a₂ →
                LaxSliceObj.mk c₁ a₁ = LaxSliceObj.mk c₂ a₂ := by
              intro c₁ c₂ hc a₁ a₂ h'; subst hc; subst h'; rfl
            refine haux _ _ hsrc _ _ ?_
            have htr : ∀ (A₁ A₂ A₃ B₁ B₂ : D.Obj)
                (h12 : A₁ = A₂) (h23 : A₂ = A₃) (hB : B₁ = B₂) (u : D.Hom A₁ B₁),
                homCast h23 rfl (homCast h12 hB u) = homCast (h12.trans h23) hB u := by
              intro A₁ A₂ A₃ B₁ B₂ h12 h23 hB u; subst h12; subst h23; subst hB; rfl
            rw [htr]
            exact harr }
      map1 := fun {x y} u =>
        { val := ⟨u.map.val, u.cell.val⟩
          fixed := fun h _ => by
            dsimp only [actSlice, sliceActFunctor]
            have hmap := u.map.fixed h.val h.property
            have hcell := u.cell.fixed h.val h.property
            have haux : ∀ (A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val)
                (hA : A₁ = A₂) (hB : B₁ = B₂)
                (u₁ : LaxSliceHom A₁ B₁) (u₂ : LaxSliceHom A₂ B₂)
                (hm : homCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB) u₁.map = u₂.map)
                (hc : twoCellCast (congrArg F.toTwoFunctor.obj (congrArg LaxSliceObj.src hA)) rfl
                  (by subst hA; rfl) (by subst hA; subst hB; dsimp only [homCast] at hm ⊢; rw [hm]) u₁.cell = u₂.cell),
                @homCast (laxSlice F.toTwoFunctor d.val) _ _ _ _ hA hB u₁ = u₂ := by
              intro A₁ A₂ B₁ B₂ hA hB u₁ u₂ hm hc
              subst hA; subst hB; cases u₁; cases u₂
              dsimp only [homCast, twoCellCast] at hm hc
              subst hm; dsimp only [homCast]; congr 1
            refine haux _ _ _ _ _ _ _ _ hmap ?_
            have htr : ∀ (P₁ P₂ P₃ Q₁ Q₂ : D.Obj)
                (h12 : P₁ = P₂) (h23 : P₂ = P₃) (hQ : Q₁ = Q₂)
                (a₁ b₁ : D.Hom P₁ Q₁) (a₂ b₂ : D.Hom P₂ Q₂) (a₃ b₃ : D.Hom P₃ Q₂)
                (ha1 : homCast h12 hQ a₁ = a₂) (hb1 : homCast h12 hQ b₁ = b₂)
                (ha2 : homCast h23 rfl a₂ = a₃) (hb2 : homCast h23 rfl b₂ = b₃)
                (ha3 : homCast (h12.trans h23) hQ a₁ = a₃) (hb3 : homCast (h12.trans h23) hQ b₁ = b₃)
                (γ : D.TwoCell a₁ b₁),
                twoCellCast h23 rfl ha2 hb2 (twoCellCast h12 hQ ha1 hb1 γ) =
                  twoCellCast (h12.trans h23) hQ ha3 hb3 γ := by
              intro P₁ P₂ P₃ Q₁ Q₂ h12 h23 hQ a₁ b₁ a₂ b₂ a₃ b₃ ha1 hb1 ha2 hb2 ha3 hb3 γ
              subst h12; subst h23; subst hQ; subst ha1; subst hb1; subst ha2; subst hb2; rfl
            rw [htr]
            exact hcell }
      map1_id := fun _ => by
        dsimp only [fixedTwoCat, laxSlice]
        congr 1; congr 1
        have haux : ∀ {A B : FixedObj actD H} {p q₁ q₂ : FixedHom A B}
            (hq : q₁ = q₂) (γ : FixedTwoCell p q₁),
            (@twoCellCast (fixedTwoCat actD H) A A B B p q₁ p q₂ rfl rfl rfl hq γ).val =
              twoCellCast rfl rfl rfl (congrArg FixedHom.val hq) γ.val := by
          intro A B p q₁ q₂ hq γ; subst hq; rfl
        exact haux _ _
      map1_comp := fun _ _ => by
        dsimp only [fixedTwoCat, fixedComp, laxSlice, laxSliceComp]
        congr 1; congr 1
        have haux : ∀ {A B : FixedObj actD H} {p q₁ q₂ q₃ : FixedHom A B}
            (h12 : q₁ = q₂) (h23 : q₂ = q₃) (γ : FixedTwoCell p q₁),
            (@twoCellCast (fixedTwoCat actD H) A A B B p q₂ p q₃ rfl rfl rfl h23
              (@twoCellCast (fixedTwoCat actD H) A A B B p q₁ p q₂ rfl rfl rfl h12 γ)).val =
              twoCellCast rfl rfl rfl (congrArg FixedHom.val h23)
                (twoCellCast rfl rfl rfl (congrArg FixedHom.val h12) γ.val) := by
          intro A B p q₁ q₂ q₃ h12 h23 γ; subst h12; subst h23; rfl
        exact haux _ _ _
      map2 := fun {x y} {u v} θ =>
        { val := ⟨θ.cell.val, congrArg FixedTwoCell.val θ.coh⟩
          fixed := fun h _ => by
            apply laxSliceTwoCell_cast_eq
            exact θ.cell.fixed h.val h.property }
      map2_vid := fun _ => rfl
      map2_vcomp := fun _ _ => rfl
      map2_hcomp := fun _ _ => by
        dsimp only [fixedTwoCat, fixedComp, laxSlice, laxSliceComp]
        have haux : ∀ {A B : FixedObj actSlice (topSubgroup (subgroupGrp G H))}
            {p₁ p₂ q₁ q₂ : FixedHom A B} (hp : p₁ = p₂) (hq : q₁ = q₂)
            (γ : FixedTwoCell p₁ q₁) (δ : FixedTwoCell p₂ q₂),
            twoCellCast rfl rfl (congrArg FixedHom.val hp) (congrArg FixedHom.val hq) γ.val = δ.val →
            @twoCellCast (fixedTwoCat actSlice (topSubgroup (subgroupGrp G H))) A A B B p₁ q₁ p₂ q₂ rfl rfl hp hq γ = δ := by
          intro A B p₁ p₂ q₁ q₂ hp hq γ δ hval
          subst hp; subst hq; cases γ; cases δ; dsimp only [twoCellCast] at hval; subst hval; rfl
        refine haux _ _ _ _ ?_
        apply laxSliceTwoCell_cast_eq
        rfl }
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := rfl
      right_inv := rfl }

/-! ## Part 4: Non-Trivial `ℤ/2`-Equivariant 2-Categorical Witness -/

private inductive WObj where
  | left
  | right
  | top

private def WHom : WObj → WObj → Type
  | WObj.left, WObj.left => Bool
  | WObj.right, WObj.right => Bool
  | _, WObj.top => PUnit
  | _, _ => PEmpty

private def wId : ∀ x : WObj, WHom x x
  | WObj.left => false
  | WObj.right => false
  | WObj.top => PUnit.unit

private def wComp : ∀ {x y z : WObj}, WHom y z → WHom x y → WHom x z
  | WObj.left, WObj.left, WObj.left, g, f => g || f
  | WObj.right, WObj.right, WObj.right, g, f => g || f
  | WObj.left, _, WObj.top, _, _ => PUnit.unit
  | WObj.right, _, WObj.top, _, _ => PUnit.unit
  | WObj.top, _, WObj.top, _, _ => PUnit.unit
  | WObj.left, WObj.left, WObj.right, g, _ => PEmpty.elim g
  | WObj.left, WObj.right, WObj.left, _, f => PEmpty.elim f
  | WObj.left, WObj.right, WObj.right, _, f => PEmpty.elim f
  | WObj.left, WObj.top, WObj.left, g, _ => PEmpty.elim g
  | WObj.left, WObj.top, WObj.right, g, _ => PEmpty.elim g
  | WObj.right, WObj.left, WObj.left, _, f => PEmpty.elim f
  | WObj.right, WObj.left, WObj.right, _, f => PEmpty.elim f
  | WObj.right, WObj.right, WObj.left, g, _ => PEmpty.elim g
  | WObj.right, WObj.top, WObj.left, g, _ => PEmpty.elim g
  | WObj.right, WObj.top, WObj.right, g, _ => PEmpty.elim g
  | WObj.top, WObj.left, WObj.left, _, f => PEmpty.elim f
  | WObj.top, WObj.left, WObj.right, _, f => PEmpty.elim f
  | WObj.top, WObj.right, WObj.left, _, f => PEmpty.elim f
  | WObj.top, WObj.right, WObj.right, _, f => PEmpty.elim f
  | WObj.top, WObj.top, WObj.left, g, _ => PEmpty.elim g
  | WObj.top, WObj.top, WObj.right, g, _ => PEmpty.elim g

private def WTwoCell : ∀ {x y : WObj}, WHom x y → WHom x y → Type
  | WObj.left, WObj.left, f, g => PLift (f = true → g = true)
  | WObj.right, WObj.right, f, g => PLift (f = true → g = true)
  | _, WObj.top, _, _ => PUnit
  | WObj.left, WObj.right, f, _ => PEmpty.elim f
  | WObj.right, WObj.left, f, _ => PEmpty.elim f
  | WObj.top, WObj.left, f, _ => PEmpty.elim f
  | WObj.top, WObj.right, f, _ => PEmpty.elim f

private lemma wTwoCell_subsingleton {x y : WObj} {f g : WHom x y}
    (α β : WTwoCell f g) : α = β := by
  cases x <;> cases y
  · cases α; cases β; rfl
  · exact PEmpty.elim f
  · cases α; cases β; rfl
  · exact PEmpty.elim f
  · cases α; cases β; rfl
  · cases α; cases β; rfl
  · exact PEmpty.elim f
  · exact PEmpty.elim f
  · cases α; cases β; rfl

private def witnessC : TwoCat where
  Obj := WObj
  Hom := WHom
  id := wId
  comp := wComp
  id_comp := fun {x y} f => by
    cases x <;> cases y
    · cases f <;> rfl
    · exact PEmpty.elim f
    · cases f; rfl
    · exact PEmpty.elim f
    · cases f <;> rfl
    · cases f; rfl
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · cases f; rfl
  comp_id := fun {x y} f => by
    cases x <;> cases y
    · cases f <;> rfl
    · exact PEmpty.elim f
    · cases f; rfl
    · exact PEmpty.elim f
    · cases f <;> rfl
    · cases f; rfl
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · cases f; rfl
  assoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z
    all_goals first
      | rfl
      | exact PEmpty.elim f
      | exact PEmpty.elim g
      | exact PEmpty.elim h
      | (cases h <;> cases g <;> cases f <;> rfl)
  TwoCell := WTwoCell
  vid := fun {x y} f => by
    cases x <;> cases y
    · exact ⟨fun h => h⟩
    · exact PEmpty.elim f
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact ⟨fun h => h⟩
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PUnit.unit
  vcomp := fun {x y} {f g h} β α => by
    cases x <;> cases y
    · exact ⟨fun hf => β.down (α.down hf)⟩
    · exact PEmpty.elim f
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact ⟨fun hf => β.down (α.down hf)⟩
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PUnit.unit
  vid_vcomp := fun _ => wTwoCell_subsingleton _ _
  vcomp_vid := fun _ => wTwoCell_subsingleton _ _
  vassoc := fun _ _ _ => wTwoCell_subsingleton _ _
  hcomp := fun {x y z} {g₁ g₂} {f₁ f₂} β α => by
    have hor : ∀ {a₁ a₂ b₁ b₂ : Bool}, (a₁ = true → a₂ = true) → (b₁ = true → b₂ = true) →
        ((a₁ || b₁) = true → (a₂ || b₂) = true) := by
      intro a₁ a₂ b₁ b₂ ha hb h
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        first | rfl | exact Bool.noConfusion h | exact Bool.noConfusion (ha rfl) | exact Bool.noConfusion (hb rfl)
    cases x <;> cases y <;> cases z
    · exact ⟨hor β.down α.down⟩
    · exact PEmpty.elim g₁
    · exact PUnit.unit
    · exact PEmpty.elim f₁
    · exact PEmpty.elim f₁
    · exact PUnit.unit
    · exact PEmpty.elim g₁
    · exact PEmpty.elim g₁
    · exact PUnit.unit
    · exact PEmpty.elim f₁
    · exact PEmpty.elim f₁
    · exact PUnit.unit
    · exact PEmpty.elim g₁
    · exact ⟨hor β.down α.down⟩
    · exact PUnit.unit
    · exact PEmpty.elim g₁
    · exact PEmpty.elim g₁
    · exact PUnit.unit
    · exact PEmpty.elim f₁
    · exact PEmpty.elim f₁
    · exact PUnit.unit
    · exact PEmpty.elim f₁
    · exact PEmpty.elim f₁
    · exact PUnit.unit
    · exact PEmpty.elim g₁
    · exact PEmpty.elim g₁
    · exact PUnit.unit
  hcomp_vid := fun _ _ => wTwoCell_subsingleton _ _
  interchange := fun _ _ _ _ => wTwoCell_subsingleton _ _
  hcomp_id_left := fun _ => wTwoCell_subsingleton _ _
  hcomp_id_right := fun _ => wTwoCell_subsingleton _ _
  hcomp_assoc := fun _ _ _ => wTwoCell_subsingleton _ _

private def swapObj : WObj → WObj
  | WObj.left => WObj.right
  | WObj.right => WObj.left
  | WObj.top => WObj.top

private def swapMap1 : ∀ {x y : WObj}, WHom x y → WHom (swapObj x) (swapObj y)
  | WObj.left, WObj.left, f => f
  | WObj.right, WObj.right, f => f
  | WObj.left, WObj.top, _ => PUnit.unit
  | WObj.right, WObj.top, _ => PUnit.unit
  | WObj.top, WObj.top, _ => PUnit.unit
  | WObj.left, WObj.right, f => PEmpty.elim f
  | WObj.right, WObj.left, f => PEmpty.elim f
  | WObj.top, WObj.left, f => PEmpty.elim f
  | WObj.top, WObj.right, f => PEmpty.elim f

private def swapFunctor : TwoFunctor witnessC witnessC where
  obj := swapObj
  map1 := swapMap1
  map1_id := fun x => by cases x <;> rfl
  map1_comp := fun {x y z} g f => by
    cases x <;> cases y <;> cases z
    all_goals first | rfl | exact PEmpty.elim f | exact PEmpty.elim g
  map2 := fun {x y} {f g} α => by
    cases x <;> cases y
    · exact α
    · exact PEmpty.elim f
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact α
    · exact PUnit.unit
    · exact PEmpty.elim f
    · exact PEmpty.elim f
    · exact PUnit.unit
  map2_vid := fun _ => wTwoCell_subsingleton _ _
  map2_vcomp := fun _ _ => wTwoCell_subsingleton _ _
  map2_hcomp := fun _ _ => wTwoCell_subsingleton _ _

private def witnessActC : TwoCatAction z2Grp witnessC where
  act := fun b => match b with | true => swapFunctor | false => TwoFunctor.id witnessC
  act_one := rfl
  act_mul := fun g h => by
    cases g <;> cases h
    · rfl
    · refine twoFunctor_ext rfl ?_ ?_
      · intro x y f; rfl
      · intro x y f g α; exact wTwoCell_subsingleton _ _
    · refine twoFunctor_ext rfl ?_ ?_
      · intro x y f; rfl
      · intro x y f g α; exact wTwoCell_subsingleton _ _
    · have hobj : (TwoFunctor.id witnessC).obj = (TwoFunctor.comp swapFunctor swapFunctor).obj := by
        funext x; cases x <;> rfl
      refine twoFunctor_ext hobj ?_ ?_
      · intro x y f
        cases x <;> cases y
        · rfl
        · exact PEmpty.elim f
        · cases f; rfl
        · exact PEmpty.elim f
        · rfl
        · cases f; rfl
        · exact PEmpty.elim f
        · exact PEmpty.elim f
        · cases f; rfl
      · intro x y f g α; exact wTwoCell_subsingleton _ _

private def pointTwoCat : TwoCat where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  TwoCell := fun _ _ => PUnit
  vid := fun _ => PUnit.unit
  vcomp := fun _ _ => PUnit.unit
  vid_vcomp := fun _ => rfl
  vcomp_vid := fun _ => rfl
  vassoc := fun _ _ _ => rfl
  hcomp := fun _ _ => PUnit.unit
  hcomp_vid := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  hcomp_id_left := fun _ => rfl
  hcomp_id_right := fun _ => rfl
  hcomp_assoc := fun _ _ _ => rfl

private def witnessActD : TwoCatAction z2Grp pointTwoCat where
  act := fun _ => TwoFunctor.id pointTwoCat
  act_one := rfl
  act_mul := fun _ _ => rfl

private def witnessF : EquivTwoFunctor z2Grp witnessActC witnessActD where
  toTwoFunctor :=
    { obj := fun _ => PUnit.unit
      map1 := fun _ => PUnit.unit
      map1_id := fun _ => rfl
      map1_comp := fun _ _ => rfl
      map2 := fun _ => PUnit.unit
      map2_vid := fun _ => rfl
      map2_vcomp := fun _ _ => rfl
      map2_hcomp := fun _ _ => rfl }
  equiv := fun _ => twoFunctor_ext rfl (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

private def wToTop : ∀ x : WObj, WHom x WObj.top
  | WObj.left => PUnit.unit
  | WObj.right => PUnit.unit
  | WObj.top => PUnit.unit

private lemma wToTop_eq : ∀ {x : WObj} (f : WHom x WObj.top), f = wToTop x
  | WObj.left, PUnit.unit => rfl
  | WObj.right, PUnit.unit => rfl
  | WObj.top, PUnit.unit => rfl

private theorem part4 :
    ∃ (C D : TwoCat) (actC : TwoCatAction z2Grp C) (actD : TwoCatAction z2Grp D)
      (F : EquivTwoFunctor z2Grp actC actD),
      (∃ x : C.Obj, (actC.act true).obj x ≠ x) ∧
      (∃ (x y : C.Obj) (f g : C.Hom x y), f ≠ g ∧ Nonempty (C.TwoCell f g)) ∧
      (∀ (H : Subgroup z2Grp) (d : FixedObj actD H),
        HasTerminal1 (laxSlice (fixedFunctor F H) d)) := by
  refine ⟨witnessC, pointTwoCat, witnessActC, witnessActD, witnessF, ?_, ?_, ?_⟩
  · exact ⟨WObj.left, fun h => WObj.noConfusion h⟩
  · exact ⟨WObj.left, WObj.left, false, true, Bool.false_ne_true, ⟨⟨fun h => Bool.noConfusion h⟩⟩⟩
  · intro H d
    let topFixed : FixedObj witnessActC H :=
      { val := WObj.top
        fixed := fun g _ => by cases g <;> rfl }
    let t : LaxSliceObj (fixedFunctor witnessF H) d :=
      { src := topFixed
        arr :=
          { val := PUnit.unit
            fixed := fun _ _ => rfl } }
    refine ⟨t, fun x => ?_⟩
    let u : LaxSliceHom x t :=
      { map :=
          { val := wToTop x.src.val
            fixed := fun _ _ => wToTop_eq _ }
        cell :=
          { val := PUnit.unit
            fixed := fun _ _ => rfl } }
    refine ⟨u, fun v => ?_⟩
    cases v with
    | mk m c =>
      cases m with
      | mk mv _ =>
        cases c with
        | mk cv _ =>
          cases cv
          congr 1
          · congr 1
            exact wToTop_eq mv

end OMA.S_mo_377136

theorem OMA.solution : type_of% @OMA.S_mo_377136.main :=
  ⟨OMA.S_mo_377136.part1,
   OMA.S_mo_377136.part2,
   fun _ _ _ _ _ F hT H => OMA.S_mo_377136.part3_core (OMA.S_mo_377136.fixedFunctor F H) (hT H),
   OMA.S_mo_377136.part4⟩

