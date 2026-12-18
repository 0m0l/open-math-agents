import OMAStatements.S_mo_83041

namespace Mo83041Proof

open OMA.S_mo_83041

/-! ## Section 1: Closure of Finitely Presented Objects -/

theorem fp_zero (C : GrothAbCat) : IsFinitelyPresented C C.cat.zeroObj := by
  intro I D Y c _
  constructor
  · intro f
    refine ⟨I.base, C.cat.zeroMor _ _, ?_⟩
    rw [C.cat.comp_zero]
    exact (C.cat.zero_unique_from f).symm
  · intro i g₁ g₂ _
    refine ⟨i, I.le_refl i, ?_⟩
    rw [C.cat.zero_unique_from g₁, C.cat.zero_unique_from g₂]

theorem fp_biprod (C : GrothAbCat) (X Y : C.cat.Obj)
    (hX : IsFinitelyPresented C X) (hY : IsFinitelyPresented C Y) :
    IsFinitelyPresented C (C.cat.biprod X Y) := by
  intro I D Z c hc
  have hX' := hX I D Z c hc
  have hY' := hY I D Z c hc
  constructor
  · intro f
    rcases hX'.1 (C.cat.comp f (C.cat.inl X Y)) with ⟨i1, g1, hg1⟩
    rcases hY'.1 (C.cat.comp f (C.cat.inr X Y)) with ⟨i2, g2, hg2⟩
    let k := I.upper i1 i2
    let h1 := I.le_upper_left i1 i2
    let h2 := I.le_upper_right i1 i2
    refine ⟨k, C.cat.addMor
      (C.cat.comp (C.cat.comp (D.map h1) g1) (C.cat.fst X Y))
      (C.cat.comp (C.cat.comp (D.map h2) g2) (C.cat.snd X Y)), ?_⟩
    rw [C.cat.comp_add, ← C.cat.comp_assoc, ← C.cat.comp_assoc,
        ← C.cat.comp_assoc, ← C.cat.comp_assoc, c.comm h1, c.comm h2, hg1, hg2,
        C.cat.comp_assoc, C.cat.comp_assoc, ← C.cat.comp_add, C.cat.biprod_id, C.cat.comp_id]
  · intro i g₁ g₂ heq
    have heq1 : C.cat.comp (c.inj i) (C.cat.comp g₁ (C.cat.inl X Y)) =
                C.cat.comp (c.inj i) (C.cat.comp g₂ (C.cat.inl X Y)) := by
      rw [← C.cat.comp_assoc, ← C.cat.comp_assoc, heq]
    have heq2 : C.cat.comp (c.inj i) (C.cat.comp g₁ (C.cat.inr X Y)) =
                C.cat.comp (c.inj i) (C.cat.comp g₂ (C.cat.inr X Y)) := by
      rw [← C.cat.comp_assoc, ← C.cat.comp_assoc, heq]
    rcases hX'.2 i _ _ heq1 with ⟨j1, hj1, h1⟩
    rcases hY'.2 i _ _ heq2 with ⟨j2, hj2, h2⟩
    let k := I.upper j1 j2
    let hk1 := I.le_upper_left j1 j2
    let hk2 := I.le_upper_right j1 j2
    refine ⟨k, I.le_trans hj1 hk1, ?_⟩
    have h1' : C.cat.comp (C.cat.comp (D.map (I.le_trans hj1 hk1)) g₁) (C.cat.inl X Y) =
               C.cat.comp (C.cat.comp (D.map (I.le_trans hj1 hk1)) g₂) (C.cat.inl X Y) := by
      rw [← D.map_comp hj1 hk1, C.cat.comp_assoc, C.cat.comp_assoc,
          C.cat.comp_assoc, C.cat.comp_assoc, h1]
    have h2' : C.cat.comp (C.cat.comp (D.map (I.le_trans hj1 hk1)) g₁) (C.cat.inr X Y) =
               C.cat.comp (C.cat.comp (D.map (I.le_trans hj1 hk1)) g₂) (C.cat.inr X Y) := by
      have heq_le : D.map (I.le_trans hj1 hk1) = D.map (I.le_trans hj2 hk2) := rfl
      rw [heq_le, ← D.map_comp hj2 hk2, C.cat.comp_assoc, C.cat.comp_assoc,
          C.cat.comp_assoc, C.cat.comp_assoc, h2]
    calc C.cat.comp (D.map (I.le_trans hj1 hk1)) g₁
        = C.cat.comp (C.cat.comp (D.map (I.le_trans hj1 hk1)) g₁) (C.cat.id (C.cat.biprod X Y)) :=
          (C.cat.comp_id _).symm
      _ = C.cat.comp (C.cat.comp (D.map (I.le_trans hj1 hk1)) g₁)
            (C.cat.addMor (C.cat.comp (C.cat.inl X Y) (C.cat.fst X Y))
                          (C.cat.comp (C.cat.inr X Y) (C.cat.snd X Y))) := by rw [C.cat.biprod_id]
      _ = C.cat.addMor
            (C.cat.comp (C.cat.comp (C.cat.comp (D.map (I.le_trans hj1 hk1)) g₁) (C.cat.inl X Y)) (C.cat.fst X Y))
            (C.cat.comp (C.cat.comp (C.cat.comp (D.map (I.le_trans hj1 hk1)) g₁) (C.cat.inr X Y)) (C.cat.snd X Y)) := by
          rw [C.cat.comp_add, ← C.cat.comp_assoc, ← C.cat.comp_assoc]
      _ = C.cat.addMor
            (C.cat.comp (C.cat.comp (C.cat.comp (D.map (I.le_trans hj1 hk1)) g₂) (C.cat.inl X Y)) (C.cat.fst X Y))
            (C.cat.comp (C.cat.comp (C.cat.comp (D.map (I.le_trans hj1 hk1)) g₂) (C.cat.inr X Y)) (C.cat.snd X Y)) := by
          rw [h1', h2']
      _ = C.cat.comp (C.cat.comp (D.map (I.le_trans hj1 hk1)) g₂)
            (C.cat.addMor (C.cat.comp (C.cat.inl X Y) (C.cat.fst X Y))
                          (C.cat.comp (C.cat.inr X Y) (C.cat.snd X Y))) := by
          rw [C.cat.comp_add, ← C.cat.comp_assoc, ← C.cat.comp_assoc]
      _ = C.cat.comp (D.map (I.le_trans hj1 hk1)) g₂ := by rw [C.cat.biprod_id, C.cat.comp_id]

theorem fp_coker (C : GrothAbCat) {Q P : C.cat.Obj} (u : C.cat.Hom Q P)
    (hQ : IsFinitelyPresented C Q) (hP : IsFinitelyPresented C P) :
    IsFinitelyPresented C (C.cat.cokerObj u) := by
  intro I D Z c hc
  have hQ' := hQ I D Z c hc
  have hP' := hP I D Z c hc
  constructor
  · intro f
    rcases hP'.1 (C.cat.comp f (C.cat.cokerProj u)) with ⟨i, g, hg⟩
    have h0 : C.cat.comp (c.inj i) (C.cat.comp g u) = C.cat.comp (c.inj i) (C.cat.zeroMor Q (D.obj i)) := by
      rw [← C.cat.comp_assoc, hg, C.cat.comp_assoc, C.cat.coker_comp, C.cat.comp_zero, C.cat.comp_zero]
    rcases hQ'.2 i _ _ h0 with ⟨j, hij, hj⟩
    rw [C.cat.comp_zero, ← C.cat.comp_assoc] at hj
    refine ⟨j, C.cat.cokerDesc u (C.cat.comp (D.map hij) g) hj, ?_⟩
    apply C.cat.cokerProj_epi u
    rw [C.cat.comp_assoc, C.cat.cokerDesc_proj, ← C.cat.comp_assoc, c.comm hij, hg]
  · intro i g₁ g₂ heq
    have heq' : C.cat.comp (c.inj i) (C.cat.comp g₁ (C.cat.cokerProj u)) =
                C.cat.comp (c.inj i) (C.cat.comp g₂ (C.cat.cokerProj u)) := by
      rw [← C.cat.comp_assoc, ← C.cat.comp_assoc, heq]
    rcases hP'.2 i _ _ heq' with ⟨j, hij, hj⟩
    refine ⟨j, hij, ?_⟩
    apply C.cat.cokerProj_epi u
    rw [C.cat.comp_assoc, C.cat.comp_assoc]
    exact hj

/-! ## Section 2: Rydh's LFP Descent Theorem -/

theorem pull_preserves_fp {C C₀ : GrothAbCat} (h : NoetherianApprox C C₀)
    (A : C₀.cat.Obj) (hA : IsFinitelyPresented C₀ A) :
    IsFinitelyPresented C (h.pullObj A) := by
  intro I D Y c hc
  let D₀ : DirectedDiagram C₀.cat I :=
    { obj := fun i => h.pushObj (D.obj i)
      map := fun hij => h.pushMap (D.map hij)
      map_id := fun i => by rw [D.map_id, h.push_id]
      map_comp := fun hij hjk => by rw [← h.push_comp, D.map_comp] }
  let c₀ : Cocone D₀ (h.pushObj Y) :=
    { inj := fun i => h.pushMap (c.inj i)
      comm := fun hij => by rw [← h.push_comp, c.comm] }
  have hc₀ : IsColimitCocone D₀ c₀ := h.push_preserves_colim D c hc
  have hA' := hA I D₀ (h.pushObj Y) c₀ hc₀
  constructor
  · intro f
    rcases hA'.1 (h.adjTo f) with ⟨i, g₀, hg₀⟩
    refine ⟨i, h.adjFrom g₀, ?_⟩
    rw [← h.adj_nat_right, hg₀, h.adj_left_inv]
  · intro i g₁ g₂ heq
    have heq₀ : C₀.cat.comp (c₀.inj i) (h.adjTo g₁) = C₀.cat.comp (c₀.inj i) (h.adjTo g₂) := by
      have h1 : h.adjFrom (C₀.cat.comp (c₀.inj i) (h.adjTo g₁)) =
                h.adjFrom (C₀.cat.comp (c₀.inj i) (h.adjTo g₂)) := by
        rw [h.adj_nat_right, h.adj_nat_right, h.adj_left_inv, h.adj_left_inv, heq]
      have h2 := congrArg h.adjTo h1
      rw [h.adj_right_inv, h.adj_right_inv] at h2
      exact h2
    rcases hA'.2 i _ _ heq₀ with ⟨j, hij, hj⟩
    refine ⟨j, hij, ?_⟩
    have h1 := congrArg h.adjFrom hj
    rw [h.adj_nat_right, h.adj_nat_right, h.adj_left_inv, h.adj_left_inv] at h1
    exact h1

/-- Left adjoint `h.pullObj` preserves directed colimits. -/
theorem pull_preserves_colim {C C₀ : GrothAbCat} (h : NoetherianApprox C C₀)
    {I : DirectedPoset} (D₀ : DirectedDiagram C₀.cat I)
    {Y₀ : C₀.cat.Obj} (c₀ : Cocone D₀ Y₀) (hc₀ : IsColimitCocone D₀ c₀) :
    IsColimitCocone
      ({ obj := fun i => h.pullObj (D₀.obj i)
         map := fun hij => h.pullMap (D₀.map hij)
         map_id := fun i => by rw [D₀.map_id, h.pull_id]
         map_comp := fun hij hjk => by rw [← h.pull_comp, D₀.map_comp] } : DirectedDiagram C.cat I)
      ({ inj := fun i => h.pullMap (c₀.inj i)
         comm := fun hij => by rw [← h.pull_comp, c₀.comm] }) := by
  intro Z w
  let w₀ : Cocone D₀ (h.pushObj Z) :=
    { inj := fun i => h.adjTo (w.inj i)
      comm := fun {i j} hij => by
        have h1 : h.adjFrom (C₀.cat.comp (h.adjTo (w.inj j)) (D₀.map hij)) =
                  h.adjFrom (h.adjTo (w.inj i)) := by
          rw [h.adj_nat_left, h.adj_left_inv, h.adj_left_inv]
          exact w.comm hij
        have h2 := congrArg h.adjTo h1
        rw [h.adj_right_inv, h.adj_right_inv] at h2
        exact h2 }
  rcases hc₀ (h.pushObj Z) w₀ with ⟨⟨φ₀, hφ₀⟩, huniq₀⟩
  constructor
  · refine ⟨h.adjFrom φ₀, fun i => ?_⟩
    rw [← h.adj_nat_left, hφ₀ i, h.adj_left_inv]
  · intro φ₁ φ₂ h1 h2
    have h1' : ∀ i, C₀.cat.comp (h.adjTo φ₁) (c₀.inj i) = w₀.inj i := by
      intro i
      have ha : h.adjFrom (C₀.cat.comp (h.adjTo φ₁) (c₀.inj i)) = h.adjFrom (w₀.inj i) := by
        rw [h.adj_nat_left, h.adj_left_inv, h.adj_left_inv]
        exact h1 i
      have hb := congrArg h.adjTo ha
      rw [h.adj_right_inv, h.adj_right_inv] at hb
      exact hb
    have h2' : ∀ i, C₀.cat.comp (h.adjTo φ₂) (c₀.inj i) = w₀.inj i := by
      intro i
      have ha : h.adjFrom (C₀.cat.comp (h.adjTo φ₂) (c₀.inj i)) = h.adjFrom (w₀.inj i) := by
        rw [h.adj_nat_left, h.adj_left_inv, h.adj_left_inv]
        exact h2 i
      have hb := congrArg h.adjTo ha
      rw [h.adj_right_inv, h.adj_right_inv] at hb
      exact hb
    have heq := huniq₀ (h.adjTo φ₁) (h.adjTo φ₂) h1' h2'
    have := congrArg h.adjFrom heq
    rw [h.adj_left_inv, h.adj_left_inv] at this
    exact this

/-! ### Finite biproducts indexed by a list -/

section ListBiprod
variable (C : GrothAbCat)

def listObj {α : Type 0} (F : α → C.cat.Obj) : List α → C.cat.Obj
  | [] => C.cat.zeroObj
  | a :: as => C.cat.biprod (F a) (listObj F as)

theorem fp_listObj {α : Type 0} (F : α → C.cat.Obj) (hF : ∀ a, IsFinitelyPresented C (F a)) :
    ∀ L : List α, IsFinitelyPresented C (listObj C F L)
  | [] => fp_zero C
  | a :: as => fp_biprod C (F a) (listObj C F as) (hF a) (fp_listObj F hF as)

def listMap {α : Type 0} {F : α → C.cat.Obj} {Y : C.cat.Obj}
    (g : ∀ a, C.cat.Hom (F a) Y) : (L : List α) → C.cat.Hom (listObj C F L) Y
  | [] => C.cat.zeroMor C.cat.zeroObj Y
  | a :: as =>
    C.cat.addMor
      (C.cat.comp (g a) (C.cat.fst (F a) (listObj C F as)))
      (C.cat.comp (listMap g as) (C.cat.snd (F a) (listObj C F as)))

theorem comp_listMap {α : Type 0} {F : α → C.cat.Obj} {Y Z : C.cat.Obj}
    (u : C.cat.Hom Y Z) (g : ∀ a, C.cat.Hom (F a) Y) (L : List α) :
    C.cat.comp u (listMap C g L) = listMap C (fun a => C.cat.comp u (g a)) L := by
  induction L with
  | nil => exact C.cat.comp_zero u
  | cons a as ih =>
    simp only [listMap, listObj]
    rw [C.cat.comp_add, ← C.cat.comp_assoc, ← C.cat.comp_assoc, ih]

theorem comp_listMap_zero {α : Type 0} {F : α → C.cat.Obj} {Y Z : C.cat.Obj}
    (u : C.cat.Hom Y Z) (g : ∀ a, C.cat.Hom (F a) Y) (L : List α)
    (h : ∀ a ∈ L, C.cat.comp u (g a) = C.cat.zeroMor (F a) Z) :
    C.cat.comp u (listMap C g L) = C.cat.zeroMor (listObj C F L) Z := by
  induction L with
  | nil => exact C.cat.comp_zero u
  | cons a as ih =>
    simp only [listMap, listObj]
    rw [C.cat.comp_add, ← C.cat.comp_assoc, ← C.cat.comp_assoc,
        h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx)),
        C.cat.zero_comp, C.cat.zero_comp, C.cat.zero_add]

theorem listMap_mem_zero {α : Type 0} {F : α → C.cat.Obj} {Y Z : C.cat.Obj}
    (u : C.cat.Hom Y Z) (g : ∀ a, C.cat.Hom (F a) Y) (L : List α)
    (h : C.cat.comp u (listMap C g L) = C.cat.zeroMor (listObj C F L) Z)
    {a : α} (ha : a ∈ L) :
    C.cat.comp u (g a) = C.cat.zeroMor (F a) Z := by
  induction L with
  | nil => cases ha
  | cons b bs ih =>
    simp only [listMap] at h
    cases ha with
    | head =>
      have h1 := congrArg (fun m => C.cat.comp m (C.cat.inl (F a) (listObj C F bs))) h
      dsimp only [listObj] at h1
      rw [C.cat.zero_comp, C.cat.comp_assoc, C.cat.add_comp,
          C.cat.comp_assoc, C.cat.comp_assoc, C.cat.fst_inl, C.cat.snd_inl,
          C.cat.comp_id, C.cat.comp_zero, C.cat.add_comm, C.cat.zero_add] at h1
      exact h1
    | tail _ hmem =>
      apply ih _ hmem
      have h1 := congrArg (fun m => C.cat.comp m (C.cat.inr (F b) (listObj C F bs))) h
      dsimp only [listObj] at h1
      rw [C.cat.zero_comp, C.cat.comp_assoc, C.cat.add_comp,
          C.cat.comp_assoc, C.cat.comp_assoc, C.cat.fst_inr, C.cat.snd_inr,
          C.cat.comp_zero, C.cat.comp_id, C.cat.zero_add] at h1
      exact h1

end ListBiprod

/-! ### Rydh's LFP descent proof -/

theorem lfp_descent {C C₀ : GrothAbCat} (h : NoetherianApprox C C₀)
    (hLFP₀ : IsLocallyFinitelyPresentable C₀) :
    IsLocallyFinitelyPresentable C := by
  intro X
  -- Step 1: Write h_* X as a directed colimit of FP objects G_i in C₀
  have hpushX := hLFP₀ (h.pushObj X)
  let I : DirectedPoset := Classical.choose hpushX
  have hI1 := Classical.choose_spec hpushX
  let G : DirectedDiagram C₀.cat I := Classical.choose hI1
  have hI2 := Classical.choose_spec hI1
  let cG : Cocone G (h.pushObj X) := Classical.choose hI2
  have hI3 := Classical.choose_spec hI2
  have hG_fp : ∀ i : I.Idx, IsFinitelyPresented C₀ (G.obj i) := hI3.1
  have hcG : IsColimitCocone G cG := hI3.2
  -- Step 2: Pull back G to P_i = h^* G_i with maps p_i = ε_X ∘ h^* (cG.inj i) : P_i → X
  let P : I.Idx → C.cat.Obj := fun i => h.pullObj (G.obj i)
  let Pmap : ∀ {i j : I.Idx}, I.le i j → C.cat.Hom (P i) (P j) :=
    fun hij => h.pullMap (G.map hij)
  let p : ∀ i : I.Idx, C.cat.Hom (P i) X := fun i => h.adjFrom (cG.inj i)
  have hp_fp : ∀ i : I.Idx, IsFinitelyPresented C (P i) :=
    fun i => pull_preserves_fp h (G.obj i) (hG_fp i)
  have hp_comm : ∀ {i j : I.Idx} (hij : I.le i j), C.cat.comp (p j) (Pmap hij) = p i := by
    intro i j hij
    dsimp only [p, Pmap]
    rw [← h.adj_nat_left, cG.comm hij]
  -- Step 3: For each i, write h_* (ker(p_i)) as a directed colimit of FP objects H_{i,a} in C₀
  let K : I.Idx → C.cat.Obj := fun i => C.cat.kerObj (p i)
  have hpushK : ∀ i : I.Idx,
      ∃ (Ai : DirectedPoset) (Hi : DirectedDiagram C₀.cat Ai) (ci : Cocone Hi (h.pushObj (K i))),
        (∀ a : Ai.Idx, IsFinitelyPresented C₀ (Hi.obj a)) ∧ IsColimitCocone Hi ci :=
    fun i => hLFP₀ (h.pushObj (K i))
  let A : I.Idx → DirectedPoset := fun i => Classical.choose (hpushK i)
  let H : ∀ i, DirectedDiagram C₀.cat (A i) := fun i => Classical.choose (Classical.choose_spec (hpushK i))
  let cH : ∀ i, Cocone (H i) (h.pushObj (K i)) :=
    fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hpushK i)))
  have hH_fp : ∀ i (a : (A i).Idx), IsFinitelyPresented C₀ ((H i).obj a) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpushK i)))).1
  have hcH : ∀ i, IsColimitCocone (H i) (cH i) :=
    fun i => (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hpushK i)))).2
  let Q : (Σ j : I.Idx, (A j).Idx) → C.cat.Obj := fun e => h.pullObj ((H e.1).obj e.2)
  have hQ_fp : ∀ e, IsFinitelyPresented C (Q e) := fun e => pull_preserves_fp h _ (hH_fp e.1 e.2)
  let q : ∀ (j : I.Idx) (a : (A j).Idx), C.cat.Hom (Q ⟨j, a⟩) (K j) :=
    fun j a => h.adjFrom ((cH j).inj a)
  -- Step 4: Build the small directed poset J of pairs (i, L) where L is a list of relation generators
  -- living over indices j ≤ i
  let RelGen (i : I.Idx) : Type 0 := Σ (j : I.Idx), { a : (A j).Idx // I.le j i }
  let JIdx : Type 0 := Σ (i : I.Idx), List (RelGen i)
  let liftGen : ∀ {i₁ i₂ : I.Idx}, I.le i₁ i₂ → RelGen i₁ → RelGen i₂ :=
    fun hij e => ⟨e.1, ⟨e.2.1, I.le_trans e.2.2 hij⟩⟩
  let Jle : JIdx → JIdx → Prop :=
    fun α β => I.le α.1 β.1 ∧ ∀ (hij : I.le α.1 β.1), ∀ e ∈ α.2, liftGen hij e ∈ β.2
  let J : DirectedPoset :=
    { Idx := JIdx
      le := Jle
      base := ⟨I.base, []⟩
      le_refl := fun α => ⟨I.le_refl α.1, fun _ e he => he⟩
      le_trans := fun {α β γ} h1 h2 =>
        ⟨I.le_trans h1.1 h2.1, fun _ e he => h2.2 h2.1 (liftGen h1.1 e) (h1.2 h1.1 e he)⟩
      upper := fun α β =>
        let k := I.upper α.1 β.1
        ⟨k, α.2.map (liftGen (I.le_upper_left α.1 β.1)) ++
            β.2.map (liftGen (I.le_upper_right α.1 β.1))⟩
      le_upper_left := fun α β =>
        ⟨I.le_upper_left α.1 β.1, fun _ e he =>
          List.mem_append_left _ (List.mem_map_of_mem he)⟩
      le_upper_right := fun α β =>
        ⟨I.le_upper_right α.1 β.1, fun _ e he =>
          List.mem_append_right _ (List.mem_map_of_mem he)⟩ }
  -- Step 5: Define the relation morphism r α : R α → P α.1 and cokernel D α = coker(r α)
  let genObj : ∀ {i : I.Idx}, RelGen i → C.cat.Obj := fun e => Q ⟨e.1, e.2.1⟩
  let genMap : ∀ {i : I.Idx} (e : RelGen i), C.cat.Hom (genObj e) (P i) :=
    fun e => C.cat.comp (Pmap e.2.2) (C.cat.comp (C.cat.kerInc (p e.1)) (q e.1 e.2.1))
  let relObj : JIdx → C.cat.Obj := fun α => listObj C genObj α.2
  let relMap : ∀ α : JIdx, C.cat.Hom (relObj α) (P α.1) := fun α => listMap C genMap α.2
  have hp_rel : ∀ α : JIdx, C.cat.comp (p α.1) (relMap α) = C.cat.zeroMor (relObj α) X := by
    intro α
    apply comp_listMap_zero
    intro e _
    dsimp only [genMap]
    rw [← C.cat.comp_assoc, hp_comm e.2.2, ← C.cat.comp_assoc, C.cat.ker_comp, C.cat.zero_comp]
  let Dobj : JIdx → C.cat.Obj := fun α => C.cat.cokerObj (relMap α)
  have hD_fp : ∀ α : JIdx, IsFinitelyPresented C (Dobj α) := by
    intro α
    exact fp_coker C (relMap α) (fp_listObj C genObj (fun e => hQ_fp ⟨e.1, e.2.1⟩) α.2) (hp_fp α.1)
  have htrans_zero : ∀ {α β : JIdx} (hαβ : J.le α β),
      C.cat.comp (C.cat.comp (C.cat.cokerProj (relMap β)) (Pmap hαβ.1)) (relMap α) =
      C.cat.zeroMor (relObj α) (Dobj β) := by
    intro α β hαβ
    apply comp_listMap_zero
    intro e he
    have hmem : liftGen hαβ.1 e ∈ β.2 := hαβ.2 hαβ.1 e he
    have hgen_eq : C.cat.comp (Pmap hαβ.1) (genMap e) = genMap (liftGen hαβ.1 e) := by
      dsimp only [genMap, liftGen, Pmap]
      rw [← C.cat.comp_assoc, ← h.pull_comp, G.map_comp]
    rw [C.cat.comp_assoc, hgen_eq]
    exact listMap_mem_zero C (C.cat.cokerProj (relMap β)) genMap β.2 (C.cat.coker_comp (relMap β)) hmem
  let Dmap : ∀ {α β : JIdx}, J.le α β → C.cat.Hom (Dobj α) (Dobj β) :=
    fun {α β} hαβ => C.cat.cokerDesc (relMap α) (C.cat.comp (C.cat.cokerProj (relMap β)) (Pmap hαβ.1)) (htrans_zero hαβ)
  let DJ : DirectedDiagram C.cat J :=
    { obj := Dobj
      map := Dmap
      map_id := fun α => by
        apply C.cat.cokerProj_epi (relMap α)
        dsimp only [Dmap, Pmap]
        rw [C.cat.cokerDesc_proj, G.map_id, h.pull_id, C.cat.comp_id, C.cat.id_comp]
      map_comp := fun {α β γ} h1 h2 => by
        apply C.cat.cokerProj_epi (relMap α)
        dsimp only [Dmap, Pmap]
        rw [C.cat.comp_assoc, C.cat.cokerDesc_proj, ← C.cat.comp_assoc, C.cat.cokerDesc_proj,
            C.cat.cokerDesc_proj, C.cat.comp_assoc, ← h.pull_comp, G.map_comp] }
  let cJ : Cocone DJ X :=
    { inj := fun α => C.cat.cokerDesc (relMap α) (p α.1) (hp_rel α)
      comm := fun {α β} hαβ => by
        apply C.cat.cokerProj_epi (relMap α)
        dsimp only [DJ, Dmap]
        rw [C.cat.comp_assoc, C.cat.cokerDesc_proj, ← C.cat.comp_assoc,
            C.cat.cokerDesc_proj, C.cat.cokerDesc_proj, hp_comm hαβ.1] }
  refine ⟨J, DJ, cJ, hD_fp, ?_⟩
  -- Step 6: Prove cJ is a colimit cocone!
  intro Z w
  let wP : ∀ i : I.Idx, C.cat.Hom (P i) Z :=
    fun i => C.cat.comp (w.inj ⟨i, []⟩) (C.cat.cokerProj (relMap ⟨i, []⟩))
  have hwP_all : ∀ α : JIdx, C.cat.comp (w.inj α) (C.cat.cokerProj (relMap α)) = wP α.1 := by
    intro α
    have hle : J.le ⟨α.1, []⟩ α := ⟨I.le_refl α.1, fun _ _ hmem => by cases hmem⟩
    have hc := w.comm hle
    dsimp only [wP]
    rw [← hc, C.cat.comp_assoc]
    dsimp only [DJ, Dmap]
    rw [C.cat.cokerDesc_proj]
    dsimp only [Pmap]
    rw [G.map_id, h.pull_id, C.cat.comp_id]
  have hwP_comm : ∀ {i j : I.Idx} (hij : I.le i j), C.cat.comp (wP j) (Pmap hij) = wP i := by
    intro i j hij
    have hle : J.le ⟨i, []⟩ ⟨j, []⟩ := ⟨hij, fun _ _ hmem => by cases hmem⟩
    dsimp only [wP]
    rw [C.cat.comp_assoc, ← C.cat.cokerDesc_proj (relMap ⟨i, []⟩) _ (htrans_zero hle),
        ← C.cat.comp_assoc]
    have hc := w.comm hle
    dsimp only [DJ, Dmap] at hc
    rw [hc]
  -- Pull back colimit cocone: h^* h_* X = colim P_i
  let DP : DirectedDiagram C.cat I :=
    { obj := P
      map := Pmap
      map_id := fun i => by dsimp only [Pmap]; rw [G.map_id, h.pull_id]
      map_comp := fun hij hjk => by dsimp only [Pmap]; rw [← h.pull_comp, G.map_comp] }
  let cP : Cocone DP (h.pullObj (h.pushObj X)) :=
    { inj := fun i => h.pullMap (cG.inj i)
      comm := fun hij => by dsimp only [DP, Pmap]; rw [← h.pull_comp, cG.comm hij] }
  have hcP : IsColimitCocone DP cP := pull_preserves_colim h G cG hcG
  let wPCocone : Cocone DP Z := { inj := wP, comm := hwP_comm }
  rcases hcP Z wPCocone with ⟨⟨ψ, hψ⟩, hψ_uniq⟩
  -- Show ψ factors through the epimorphism ε_X : h^* h_* X → X using AB5
  let εX : C.cat.Hom (h.pullObj (h.pushObj X)) X := h.adjFrom (C₀.cat.id (h.pushObj X))
  have hεX_comp : ∀ i : I.Idx, C.cat.comp εX (cP.inj i) = p i := by
    intro i
    dsimp only [εX, cP, p]
    rw [← h.adj_nat_left, C₀.cat.id_comp]
  have hψ_ker : C.cat.comp ψ (C.cat.kerInc εX) = C.cat.zeroMor (C.cat.kerObj εX) Z := by
    apply C.ab5_ker_jointly_epi DP cP hcP εX ψ
    intro i
    rw [hψ i]
    -- Show wP i ∘ kerInc (εX ∘ cP.inj i) = 0, i.e. wP i ∘ kerInc (p i) = 0
    have hpi_ker : C.cat.comp (wP i) (C.cat.kerInc (p i)) = C.cat.zeroMor (K i) Z := by
      apply h.counit_epi (K i)
      rw [C.cat.zero_comp]
      -- Use pull_preserves_colim on K i = colim Q_{i, a}
      let DQ : DirectedDiagram C.cat (A i) :=
        { obj := fun a => Q ⟨i, a⟩
          map := fun hab => h.pullMap ((H i).map hab)
          map_id := fun a => by rw [(H i).map_id, h.pull_id]
          map_comp := fun hab hbc => by rw [← h.pull_comp, (H i).map_comp] }
      let cQ : Cocone DQ (h.pullObj (h.pushObj (K i))) :=
        { inj := fun a => h.pullMap ((cH i).inj a)
          comm := fun hab => by dsimp only [DQ]; rw [← h.pull_comp, (cH i).comm hab] }
      have hcQ : IsColimitCocone DQ cQ := pull_preserves_colim h (H i) (cH i) (hcH i)
      let zCocone : Cocone DQ Z :=
        { inj := fun a => C.cat.zeroMor (Q ⟨i, a⟩) Z
          comm := fun _ => C.cat.zero_comp _ }
      apply (hcQ Z zCocone).2
      · intro a
        dsimp only [zCocone]
        have hqa : C.cat.comp (h.adjFrom (C₀.cat.id (h.pushObj (K i)))) (cQ.inj a) = q i a := by
          dsimp only [cQ, q]
          rw [← h.adj_nat_left, C₀.cat.id_comp]
        rw [C.cat.comp_assoc, C.cat.comp_assoc, hqa]
        -- Use α = ⟨i, [⟨i, ⟨I.le_refl i, a⟩⟩]⟩
        let e : RelGen i := ⟨i, ⟨a, I.le_refl i⟩⟩
        let α : JIdx := ⟨i, [e]⟩
        rw [← hwP_all α, C.cat.comp_assoc]
        have hgen_e : genMap e = C.cat.comp (C.cat.kerInc (p i)) (q i a) := by
          dsimp only [genMap, e, Pmap]
          rw [G.map_id, h.pull_id, C.cat.id_comp]
        rw [← hgen_e]
        have hzero_e := listMap_mem_zero C (C.cat.cokerProj (relMap α)) genMap α.2
          (C.cat.coker_comp (relMap α)) (List.mem_cons_self ..)
        rw [hzero_e, C.cat.comp_zero]
      · intro a
        dsimp only [zCocone]
        exact C.cat.zero_comp _
    -- Transfer from p i to εX ∘ cP.inj i via hεX_comp i
    have htrans : ∀ (f : C.cat.Hom (P i) X), f = p i →
        C.cat.comp (wP i) (C.cat.kerInc f) = C.cat.zeroMor (C.cat.kerObj f) Z := by
      intro f hf; subst hf; exact hpi_ker
    exact htrans (C.cat.comp εX (cP.inj i)) (hεX_comp i)
  rcases C.cat.epi_desc_of_ker εX (h.counit_epi X) ψ hψ_ker with ⟨φ, hφ⟩
  constructor
  · refine ⟨φ, fun α => ?_⟩
    apply C.cat.cokerProj_epi (relMap α)
    dsimp only [cJ]
    rw [C.cat.comp_assoc, C.cat.cokerDesc_proj, hwP_all α, ← hεX_comp α.1,
        ← C.cat.comp_assoc, hφ, hψ α.1]
  · intro φ₁ φ₂ h1 h2
    apply h.counit_epi X
    apply hψ_uniq
    · intro i
      rw [C.cat.comp_assoc, hεX_comp i]
      dsimp only [wPCocone, wP]
      rw [← h1 ⟨i, []⟩, C.cat.comp_assoc]
      dsimp only [cJ]
      rw [C.cat.cokerDesc_proj]
    · intro i
      rw [C.cat.comp_assoc, hεX_comp i]
      dsimp only [wPCocone, wP]
      rw [← h2 ⟨i, []⟩, C.cat.comp_assoc]
      dsimp only [cJ]
      rw [C.cat.cokerDesc_proj]

theorem fg_quotient_of_fp {C C₀ : GrothAbCat} (h : NoetherianApprox C C₀)
    (hLFP₀ : IsLocallyFinitelyPresentable C₀)
    (X : C.cat.Obj) (hfg : IsFinitelyGenerated C X) :
    ∃ (P : C.cat.Obj) (e : C.cat.Hom P X),
      IsFinitelyPresented C P ∧ IsEpi C.cat e := by
  rcases lfp_descent h hLFP₀ X with ⟨I, D, c, hfp, hc⟩
  rcases hfg I D c hc with ⟨i, hepi⟩
  exact ⟨D.obj i, c.inj i, hfp i, hepi⟩

/-! ## Section 3: Concrete Non-Vacuous Non-Noetherian Instantiation -/

def boolSeqRing : NonNoetherianRing where
  carrier := Nat → Bool
  zero := fun _ => false
  one := fun _ => true
  add f g n := xor (f n) (g n)
  mul f g n := f n && g n
  ideal n f := ∀ k, n ≤ k → f k = false
  ideal_zero _ _ _ := rfl
  ideal_add n a b ha hb k hk := by simp [ha k hk, hb k hk]
  ideal_mul n r a ha k hk := by simp [ha k hk]
  ideal_mono n a ha k hk := ha k (by omega)
  ideal_strict n := by
    refine ⟨fun k => decide (k = n), ?_, ?_⟩
    · intro k hk
      have hne : k ≠ n := by omega
      simp [hne]
    · intro h
      have := h n (Nat.le_refl n)
      simp at this

def trivialAbCat : AbCat where
  Obj := PUnit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  zeroMor _ _ := ()
  addMor _ _ := ()
  negMor _ := ()
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_assoc _ _ _ := rfl
  add_neg _ := rfl
  comp_zero _ := rfl
  zero_comp _ := rfl
  comp_add _ _ _ := rfl
  add_comp _ _ _ := rfl
  zeroObj := PUnit.unit
  zero_unique_from _ := rfl
  zero_unique_to _ := rfl
  biprod _ _ := PUnit.unit
  inl _ _ := ()
  inr _ _ := ()
  fst _ _ := ()
  snd _ _ := ()
  fst_inl _ _ := rfl
  fst_inr _ _ := rfl
  snd_inl _ _ := rfl
  snd_inr _ _ := rfl
  biprod_id _ _ := rfl
  kerObj _ := PUnit.unit
  kerInc _ := ()
  ker_comp _ := rfl
  kerLift _ _ _ := ()
  kerInc_lift _ _ _ := rfl
  kerInc_mono _ _ _ _ := rfl
  cokerObj _ := PUnit.unit
  cokerProj _ := ()
  coker_comp _ := rfl
  cokerDesc _ _ _ := ()
  cokerDesc_proj _ _ _ := rfl
  cokerProj_epi _ _ _ _ := rfl
  epi_desc_of_ker _ _ _ _ := ⟨(), rfl⟩

def trivialGroth : GrothAbCat where
  cat := trivialAbCat
  colimObj _ := PUnit.unit
  colimCocone _ := { inj := fun _ => (), comm := fun _ => rfl }
  colim_isColimit _ _ _ := ⟨⟨(), fun _ => rfl⟩, fun _ _ _ _ => rfl⟩
  ab5_ker_jointly_epi _ _ _ _ _ _ _ _ _ := rfl

def trivialApprox : NoetherianApprox trivialGroth trivialGroth where
  pullObj _ := PUnit.unit
  pullMap _ := ()
  pull_id _ := rfl
  pull_comp _ _ := rfl
  pushObj _ := PUnit.unit
  pushMap _ := ()
  push_id _ := rfl
  push_comp _ _ := rfl
  adjTo _ := ()
  adjFrom _ := ()
  adj_left_inv _ := rfl
  adj_right_inv _ := rfl
  adj_nat_right _ _ := rfl
  adj_nat_left _ _ := rfl
  counit_epi _ _ _ _ _ := rfl
  push_preserves_colim _ _ _ _ _ _ := ⟨⟨(), fun _ => rfl⟩, fun _ _ _ _ => rfl⟩

def trivialPoset : DirectedPoset where
  Idx := Unit
  le _ _ := True
  base := ()
  le_refl _ := trivial
  le_trans _ _ := trivial
  upper _ _ := ()
  le_upper_left _ _ := trivial
  le_upper_right _ _ := trivial

theorem trivialGroth_lfp : IsLocallyFinitelyPresentable trivialGroth := by
  intro X
  refine ⟨trivialPoset,
    { obj := fun _ => PUnit.unit
      map := fun _ => ()
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl },
    { inj := fun _ => (), comm := fun _ => rfl },
    fun _ => fp_zero trivialGroth,
    fun _ _ => ⟨⟨(), fun _ => rfl⟩, fun _ _ _ _ => rfl⟩⟩

end Mo83041Proof

theorem OMA.solution : type_of% @OMA.S_mo_83041.main :=
  ⟨fun C => ⟨Mo83041Proof.fp_zero C, Mo83041Proof.fp_biprod C, Mo83041Proof.fp_coker C⟩,
   fun _ _ h =>
     ⟨Mo83041Proof.pull_preserves_fp h,
      Mo83041Proof.lfp_descent h,
      Mo83041Proof.fg_quotient_of_fp h⟩,
   ⟨Mo83041Proof.boolSeqRing, Mo83041Proof.trivialGroth, Mo83041Proof.trivialGroth,
    Mo83041Proof.trivialApprox, Mo83041Proof.trivialGroth_lfp, Mo83041Proof.trivialGroth_lfp⟩⟩
