import OMAStatements.S_mo_383025

open CategoryTheory OMA.S_mo_383025
noncomputable section

theorem OMA.solution : type_of% @OMA.S_mo_383025.main := by
  have sectionEq (n : ℕ) : grow n ⋙ shrink n = 𝟭 (Stage n) := by
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro a
      apply Subtype.ext
      change min a.val n = a.val
      exact Nat.min_eq_left a.property
    · intros
      apply Subsingleton.elim
  have contract (n : ℕ) : Zigzag (𝟭 (Stage n)) ((Functor.const (Stage n)).obj (vertex n)) := by
    induction n with
    | zero =>
      have he : 𝟭 (Stage 0) = (Functor.const (Stage 0)).obj (vertex 0) := by
        refine CategoryTheory.Functor.ext ?_ ?_
        · intro a
          apply Subtype.ext
          exact Nat.eq_zero_of_le_zero a.property
        · intros
          apply Subsingleton.elim
      rw [he]
    | succ n ih =>
      have hz : Zigzag (𝟭 (Stage (n+1))) (shrink n ⋙ grow n) := by
        by_cases hn : n % 2 = 0
        · apply Zigzag.of_inv
          refine { app := fun a => ⟨?_⟩ }
          change Edge (min a.val n) a.val
          by_cases h : a.val ≤ n
          · simp [Nat.min_eq_left h, Edge]
          · have ha : a.val = n+1 := by have := a.property; omega
            rw [ha, show min (n+1) n = n by omega]
            exact Or.inr ⟨hn, by omega, Or.inl rfl⟩
        · apply Zigzag.of_hom
          refine { app := fun a => ⟨?_⟩ }
          change Edge a.val (min a.val n)
          by_cases h : a.val ≤ n
          · simp [Nat.min_eq_left h, Edge]
          · have ha : a.val = n+1 := by have := a.property; omega
            rw [ha, show min (n+1) n = n by omega]
            exact Or.inr ⟨by omega, by omega, Or.inr rfl⟩
      let W : (Stage n ⥤ Stage n) ⥤ (Stage (n+1) ⥤ Stage (n+1)) :=
        (Functor.whiskeringLeft (Stage (n+1)) (Stage n) (Stage n)).obj (shrink n) ⋙
        (Functor.whiskeringRight (Stage (n+1)) (Stage n) (Stage (n+1))).obj (grow n)
      apply hz.trans
      exact zigzag_obj_of_zigzag W ih
  refine ⟨sectionEq, contract, ?_⟩
  let bottom : TowerLimit := ⟨vertex, fun n => Subtype.ext (by simp [vertex, shrink])⟩
  let top : TowerLimit := ⟨fun n => ⟨n, le_rfl⟩, fun n => Subtype.ext (by simp [shrink])⟩
  have stabilize (x : TowerLimit) (n : ℕ) (hx : (x.val n).val < n) (j : ℕ) :
      (x.val (n+j)).val = (x.val n).val := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have he := congrArg Subtype.val (x.property (n+j))
      change min (x.val (n+j+1)).val (n+j) = (x.val (n+j)).val at he
      rw [ih] at he
      have hn : n + j + 1 = n + (j+1) := by omega
      rw [hn] at he
      omega
  have isolated (x : TowerLimit)
      (e : (∀ n, Edge n (x.val n).val) ∨ (∀ n, Edge (x.val n).val n)) : x = top := by
    apply Subtype.ext
    funext n
    apply Subtype.ext
    change (x.val n).val = n
    by_contra he
    have hx : (x.val n).val < n := lt_of_le_of_ne (x.val n).property he
    have hh := stabilize x n hx 2
    rcases e with h | h
    · have hz := h (n+2)
      simp only [Edge] at hz
      omega
    · have hz := h (n+2)
      simp only [Edge] at hz
      omega
  have nd : ¬ Zigzag top bottom := by
    intro hz
    have hh : ∀ x : TowerLimit, Zigzag top x → x = top := by
      intro x h
      induction h with
      | refl => rfl
      | @tail x y _ step ih =>
        subst x
        change Nonempty (top ⟶ y) ∨ Nonempty (y ⟶ top) at step
        rcases step with h | h
        · obtain ⟨f⟩ := h
          exact isolated _ (Or.inl f.down)
        · obtain ⟨f⟩ := h
          exact isolated _ (Or.inr f.down)
    have he := congrArg (fun x : TowerLimit => (x.val 1).val) (hh _ hz)
    change (0 : ℕ) = 1 at he
    omega
  let x : ConnectedComponents TowerLimit := Quotient.mk _ top
  let y : ConnectedComponents TowerLimit := Quotient.mk _ bottom
  have hne : x ≠ y := fun h => nd (Quotient.exact h)
  refine ⟨Finsupp.single x 1, Finsupp.single y 1, ?_, ?_⟩
  · intro h
    have he := congrArg (fun f : zerothHomology TowerLimit => f x) h
    simp [hne] at he
  · intro n
    change Finsupp.mapDomain (project n).mapConnectedComponents (Finsupp.single x (1 : ℚ)) =
      Finsupp.mapDomain (project n).mapConnectedComponents (Finsupp.single y (1 : ℚ))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    change Finsupp.single (Quotient.mk _ ((project n).obj top)) (1 : ℚ) =
      Finsupp.single (Quotient.mk _ ((project n).obj bottom)) (1 : ℚ)
    apply congrArg (fun c : ConnectedComponents (Stage n) => Finsupp.single c (1 : ℚ))
    apply Quotient.sound
    let Ev : (Stage n ⥤ Stage n) ⥤ Stage n := ((evaluation _ _).obj ((project n).obj top))
    exact zigzag_obj_of_zigzag Ev (contract n)
