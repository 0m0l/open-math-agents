import OMAStatements.S_mo_363473

namespace OMA.P_mo_363473

open OMA.S_mo_363473

/-! ### Part 1: Hilbert Propositional Calculus Helpers -/

section Hilbert

variable (S : ProvabilitySystem)

private theorem imp_refl (A : S.Form) : S.Prov (S.imp A A) :=
  S.mp (S.mp (S.axS A (S.imp A A) A) (S.axK A (S.imp A A))) (S.axK A A)

private theorem imp_trans {A B C : S.Form}
    (h1 : S.Prov (S.imp A B)) (h2 : S.Prov (S.imp B C)) : S.Prov (S.imp A C) :=
  S.mp (S.mp (S.axS A B C) (S.mp (S.axK (S.imp B C) A) h2)) h1

private theorem imp_const {A B : S.Form} (hB : S.Prov B) : S.Prov (S.imp A B) :=
  S.mp (S.axK B A) hB

private theorem ex_falso (A : S.Form) : S.Prov (S.imp S.bot A) :=
  imp_trans S (S.axK S.bot (fNeg S A)) (S.axDNE A)

private theorem contrapos {A B : S.Form} (h : S.Prov (S.imp A B)) :
    S.Prov (S.imp (fNeg S B) (fNeg S A)) := by
  -- From (A -> B) we derive ((B -> bot) -> (A -> bot)) via S and K:
  -- S : ((B -> bot) -> (A -> B)) -> (((B -> bot) -> A) -> ((B -> bot) -> bot)) — no,
  -- Better: B -> bot |- A -> bot by composing A -> B and B -> bot!
  -- Specifically:
  -- h1 : Prov ((B -> bot) -> (A -> (B -> bot))) = axK (B -> bot) A
  -- h2 : Prov (((A -> (B -> bot)) -> ((A -> B) -> (A -> bot)))) = axS A B bot
  -- Wait: we want Prov ((B -> bot) -> (A -> bot)).
  -- Let P := B -> bot.
  -- 1. Prov (P -> (A -> B)) = imp_const (A -> B) h
  -- 2. Prov (P -> (A -> (B -> bot))) = axK P A
  -- 3. Prov (P -> ((A -> B) -> (A -> bot))) = imp_trans (axK P A) (axS A B bot)
  -- 4. By axS P (A -> B) (A -> bot) applied to (3) and (1): Prov (P -> (A -> bot))!
  have h1 : S.Prov (S.imp (fNeg S B) (S.imp A B)) := imp_const S h
  have h2 : S.Prov (S.imp (fNeg S B) (S.imp A (fNeg S B))) := S.axK (fNeg S B) A
  have h3 : S.Prov (S.imp (fNeg S B) (S.imp (S.imp A B) (fNeg S A))) :=
    imp_trans S h2 (S.axS A B S.bot)
  exact S.mp (S.mp (S.axS (fNeg S B) (S.imp A B) (fNeg S A)) h3) h1

private theorem or_inl (A B : S.Form) : S.Prov (S.imp A (fOr S A B)) := by
  -- A -> ((A -> bot) -> B)
  -- 1. Prov (A -> ((A -> bot) -> bot)):
  --    Let's derive A -> (A -> bot) -> bot:
  --    h1 : Prov ((A -> bot) -> ((A -> bot) -> bot))? No,
  --    Using axK and axS:
  --    For any A, Prov (A -> (neg A -> bot)):
  --    Actually: imp_const gives (neg A -> A) from A? No, inside object logic!
  --    Let's use axDNE on (neg A -> B):
  --    Even simpler: flip_arg! If Prov (X -> (Y -> Z)), then Prov (Y -> (X -> Z)):
  --    Here Prov (neg A -> (A -> bot)) = imp_refl (neg A)!
  --    So by flip_arg: Prov (A -> (neg A -> bot)), then compose with ex_falso B!
  have hflip : ∀ X Y Z, S.Prov (S.imp X (S.imp Y Z)) → S.Prov (S.imp Y (S.imp X Z)) := by
    intro X Y Z h
    have h1 : S.Prov (S.imp Y (S.imp X (S.imp Y Z))) := imp_const S h
    have h2 : S.Prov (S.imp (S.imp X (S.imp Y Z)) (S.imp (S.imp X Y) (S.imp X Z))) :=
      S.axS X Y Z
    have h3 : S.Prov (S.imp Y (S.imp (S.imp X Y) (S.imp X Z))) := imp_trans S h1 h2
    exact S.mp (S.mp (S.axS Y (S.imp X Y) (S.imp X Z)) h3) (S.axK Y X)
  have h1 : S.Prov (S.imp A (S.imp (fNeg S A) S.bot)) := hflip (fNeg S A) A S.bot (imp_refl S (fNeg S A))
  have h2 : S.Prov (S.imp (S.imp (fNeg S A) S.bot) (S.imp (fNeg S A) B)) :=
    S.mp (S.axS (fNeg S A) S.bot B) (imp_const S (ex_falso S B))
  exact imp_trans S h1 h2

private theorem dni (A : S.Form) : S.Prov (S.imp A (fNeg S (fNeg S A))) := by
  have hflip : ∀ X Y Z, S.Prov (S.imp X (S.imp Y Z)) → S.Prov (S.imp Y (S.imp X Z)) := by
    intro X Y Z h
    have h1 : S.Prov (S.imp Y (S.imp X (S.imp Y Z))) := imp_const S h
    have h2 : S.Prov (S.imp (S.imp X (S.imp Y Z)) (S.imp (S.imp X Y) (S.imp X Z))) :=
      S.axS X Y Z
    have h3 : S.Prov (S.imp Y (S.imp (S.imp X Y) (S.imp X Z))) := imp_trans S h1 h2
    exact S.mp (S.mp (S.axS Y (S.imp X Y) (S.imp X Z)) h3) (S.axK Y X)
  exact hflip (fNeg S A) A S.bot (imp_refl S (fNeg S A))

/-! ### Part 2: Core Incompleteness & Undecidability Theorems -/

/-- Explosion inside S: box bot -> AllDecidable. -/
private theorem box_bot_imp_allDecidable : S.Prov (S.imp (S.box S.bot) (AllDecidable S)) := by
  apply S.forall_intro
  intro φ
  have h1 : S.Prov (S.imp S.bot φ) := ex_falso S φ
  have h2 : S.Prov (S.imp (S.box S.bot) (S.box φ)) := S.mp (S.hbl2 S.bot φ) (S.hbl1 h1)
  exact imp_trans S h2 (or_inl S (S.box φ) (S.box (fNeg S φ)))

/-- S proves: D -> Con(S). -/
private theorem existsUndecidable_imp_con :
    S.Prov (S.imp (ExistsUndecidable S) (Con S)) :=
  contrapos S (box_bot_imp_allDecidable S)

/-- S proves: neg Con(S) -> AllDecidable (i.e. neg Con(S) -> neg D). -/
private theorem neg_con_imp_allDecidable :
    S.Prov (S.imp (fNeg S (Con S)) (AllDecidable S)) :=
  imp_trans S (S.axDNE (S.box S.bot)) (box_bot_imp_allDecidable S)

/-- Godel's Second Incompleteness Theorem: Consistent S -> ¬ Prov (Con S). -/
private theorem godel_second (hcon : Consistent S) : ¬ S.Prov (Con S) := by
  intro hProvCon
  rcases S.godel_fixed with ⟨G, hG1, hG2⟩
  -- Step 1: Prov (box G -> box bot)
  have h1 : S.Prov (S.box (S.imp G (S.imp (S.box G) S.bot))) := S.hbl1 hG1
  have h2 : S.Prov (S.imp (S.box G) (S.box (S.imp (S.box G) S.bot))) :=
    S.mp (S.hbl2 G (S.imp (S.box G) S.bot)) h1
  have h3 : S.Prov (S.imp (S.box G) (S.imp (S.box (S.box G)) (S.box S.bot))) :=
    imp_trans S h2 (S.hbl2 (S.box G) S.bot)
  have hBG_bot : S.Prov (S.imp (S.box G) (S.box S.bot)) :=
    S.mp (S.mp (S.axS (S.box G) (S.box (S.box G)) (S.box S.bot)) h3) (S.hbl3 G)
  -- Step 2: Prov (Con S -> G)
  have hCon_G : S.Prov (S.imp (Con S) G) :=
    imp_trans S (contrapos S hBG_bot) hG2
  -- Step 3: Derive bot from Prov (Con S)
  have hG : S.Prov G := S.mp hCon_G hProvCon
  have hBG : S.Prov (S.box G) := S.hbl1 hG
  have hBot : S.Prov S.bot := S.mp (S.mp hG1 hG) hBG
  exact hcon hBot

/-- Main negative answer to mo-363473: Consistent S -> ¬ Prov (ExistsUndecidable S). -/
private theorem not_prov_existsUndecidable (hcon : Consistent S) :
    ¬ S.Prov (ExistsUndecidable S) := fun hD =>
  godel_second S hcon (S.mp (existsUndecidable_imp_con S) hD)

/-- S + neg Con(S) remains consistent whenever S is consistent. -/
private theorem addAxiom_neg_con_consistent (hcon : Consistent S) :
    ¬ addAxiom S (fNeg S (Con S)) S.bot := by
  intro h
  exact godel_second S hcon (S.mp (S.axDNE (Con S)) h)

end Hilbert

/-! ### Part 3: Concrete 3-World GL Provability Model (Zero-Axiom Witness) -/

private abbrev GL3 := Bool × Bool × Bool

private def gl3Imp (p q : GL3) : GL3 :=
  (!p.1 || q.1, !p.2.1 || q.2.1, !p.2.2 || q.2.2)

private def gl3Box (p : GL3) : GL3 :=
  (true, p.1, p.1 && p.2.1)

private def gl3All8 : List GL3 :=
  [(false, false, false), (false, false, true),
   (false, true, false),  (false, true, true),
   (true, false, false),  (true, false, true),
   (true, true, false),   (true, true, true)]

private def gl3Forall (P : GL3 → GL3) : GL3 :=
  (gl3All8.all (fun φ => (P φ).1),
   gl3All8.all (fun φ => (P φ).2.1),
   gl3All8.all (fun φ => (P φ).2.2))

private def gl3Prov (p : GL3) : Prop :=
  p.1 = true ∧ p.2.1 = true ∧ p.2.2 = true

private theorem gl3All8_mem (φ : GL3) : φ ∈ gl3All8 := by
  rcases φ with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> simp [gl3All8]

private theorem list_all_eq_true {α : Type} {l : List α} {f : α → Bool}
    (h : ∀ x, x ∈ l → f x = true) : l.all f = true := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨h x (List.mem_cons_self ..), ih (fun y hy => h y (List.mem_cons_of_mem x hy))⟩

private theorem list_all_mem {α : Type} {l : List α} {f : α → Bool}
    (h : l.all f = true) {x : α} (hx : x ∈ l) : f x = true := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact ih h.2 hmem

private def glModel3 : ProvabilitySystem where
  Form := GL3
  bot := (false, false, false)
  imp := gl3Imp
  box := gl3Box
  forallForm := gl3Forall
  Prov := gl3Prov
  mp := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨h1, h2, h3⟩ ⟨g1, g2, g3⟩
    simp only [gl3Prov, gl3Imp] at h1 h2 h3 g1 g2 g3 ⊢
    cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp_all
  axK := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    simp only [gl3Prov, gl3Imp]
    cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  axS := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ ⟨c1, c2, c3⟩
    simp only [gl3Prov, gl3Imp]
    refine ⟨?_, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> cases c1 <;> rfl
    · cases a2 <;> cases b2 <;> cases c2 <;> rfl
    · cases a3 <;> cases b3 <;> cases c3 <;> rfl
  axDNE := by
    rintro ⟨a1, a2, a3⟩
    simp only [gl3Prov, gl3Imp]
    refine ⟨?_, ?_, ?_⟩
    · cases a1 <;> rfl
    · cases a2 <;> rfl
    · cases a3 <;> rfl
  forall_intro := by
    rintro ⟨a1, a2, a3⟩ P h
    simp only [gl3Prov, gl3Imp, gl3Forall]
    refine ⟨?_, ?_, ?_⟩
    · cases ha : a1
      · rfl
      · simp only [Bool.not_true, Bool.false_or]
        apply list_all_eq_true
        intro φ _
        have hφ := (h φ).1
        simp only [gl3Imp, ha, Bool.not_true, Bool.false_or] at hφ
        exact hφ
    · cases ha : a2
      · rfl
      · simp only [Bool.not_true, Bool.false_or]
        apply list_all_eq_true
        intro φ _
        have hφ := (h φ).2.1
        simp only [gl3Imp, ha, Bool.not_true, Bool.false_or] at hφ
        exact hφ
    · cases ha : a3
      · rfl
      · simp only [Bool.not_true, Bool.false_or]
        apply list_all_eq_true
        intro φ _
        have hφ := (h φ).2.2
        simp only [gl3Imp, ha, Bool.not_true, Bool.false_or] at hφ
        exact hφ
  forall_elim := by
    intro P φ
    simp only [gl3Prov, gl3Imp, gl3Forall]
    refine ⟨?_, ?_, ?_⟩
    · cases hall : gl3All8.all (fun ψ => (P ψ).1)
      · rfl
      · simp only [Bool.not_true, Bool.false_or]
        exact list_all_mem hall (gl3All8_mem φ)
    · cases hall : gl3All8.all (fun ψ => (P ψ).2.1)
      · rfl
      · simp only [Bool.not_true, Bool.false_or]
        exact list_all_mem hall (gl3All8_mem φ)
    · cases hall : gl3All8.all (fun ψ => (P ψ).2.2)
      · rfl
      · simp only [Bool.not_true, Bool.false_or]
        exact list_all_mem hall (gl3All8_mem φ)
  hbl1 := by
    rintro ⟨a1, a2, a3⟩ ⟨h1, h2, _⟩
    dsimp only [gl3Prov, gl3Box] at h1 h2 ⊢
    exact ⟨rfl, h1, by rw [h1, h2]; rfl⟩
  hbl2 := by
    rintro ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    simp only [gl3Prov, gl3Imp, gl3Box]
    refine ⟨rfl, ?_, ?_⟩
    · cases a1 <;> cases b1 <;> rfl
    · cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl
  hbl3 := by
    rintro ⟨a1, a2, a3⟩
    simp only [gl3Prov, gl3Imp, gl3Box]
    refine ⟨rfl, ?_, ?_⟩
    · cases a1 <;> rfl
    · cases a1 <;> cases a2 <;> rfl
  godel_fixed := by
    refine ⟨(false, true, true), ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩

private theorem glModel3_consistent : Consistent glModel3 := by
  intro h
  exact Bool.noConfusion h.1

private theorem glModel3_not_allDecidable : ¬ glModel3.Prov (AllDecidable glModel3) := by
  intro h
  -- Evaluate at world 2: AllDecidable glModel3 has .2.2 = false (witnessed by (true, false, false))
  have h2 : (AllDecidable glModel3).2.2 = true := h.2.2
  exact Bool.noConfusion h2

end OMA.P_mo_363473

open OMA.S_mo_363473 in
theorem OMA.solution : type_of% @OMA.S_mo_363473.main :=
  ⟨fun S =>
    ⟨OMA.P_mo_363473.existsUndecidable_imp_con S,
     OMA.P_mo_363473.neg_con_imp_allDecidable S,
     OMA.P_mo_363473.godel_second S,
     OMA.P_mo_363473.not_prov_existsUndecidable S,
     fun hcon =>
       ⟨OMA.P_mo_363473.addAxiom_neg_con_consistent S hcon,
        OMA.P_mo_363473.neg_con_imp_allDecidable S⟩⟩,
   ⟨OMA.P_mo_363473.glModel3,
    OMA.P_mo_363473.glModel3_consistent,
    OMA.P_mo_363473.not_prov_existsUndecidable OMA.P_mo_363473.glModel3
      OMA.P_mo_363473.glModel3_consistent,
    OMA.P_mo_363473.glModel3_not_allDecidable,
    OMA.P_mo_363473.addAxiom_neg_con_consistent OMA.P_mo_363473.glModel3
      OMA.P_mo_363473.glModel3_consistent,
    OMA.P_mo_363473.neg_con_imp_allDecidable OMA.P_mo_363473.glModel3⟩⟩
