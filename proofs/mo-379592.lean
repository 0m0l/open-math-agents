import OMAStatements.S_mo_379592

open OMA.S_mo_379592

private theorem restrict_measure
    (K I : Type) (U M : (K → Prop) → Prop)
    (hU : IsMeasure U I)
    (hM : IsBoolSubalg M)
    (hMc : IsComplete M I) :
    let U_M : (K → Prop) → Prop := fun A => M A ∧ U A
    IsModelUltrafilter M U_M ∧ IsComplete U_M I ∧ IsNonPrincipal U_M := by
  rcases hU with ⟨⟨⟨hTop, hBot, hUp, hInter⟩, hUltra⟩, hComp, hNonPrin⟩
  rcases hM with ⟨hMTop, hMNeg, hMInter⟩
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro A hA
    exact hA.1
  · exact ⟨hMTop, hTop⟩
  · intro h
    exact hBot h.2
  · intro A B hA hMB hsub
    exact ⟨hMB, hUp A B hA.2 hsub⟩
  · intro A B hA hB
    exact ⟨hMInter A B hA.1 hB.1, hInter A B hA.2 hB.2⟩
  · intro A hMA
    cases hUltra A with
    | inl hUA => exact Or.inl ⟨hMA, hUA⟩
    | inr hUnA => exact Or.inr ⟨hMNeg A hMA, hUnA⟩
  · intro f hf
    exact ⟨hMc f (fun i => (hf i).1), hComp f (fun i => (hf i).2)⟩
  · intro x hx
    exact hNonPrin x hx.2

private theorem full_subalg_measure
    (K I : Type) (M U : (K → Prop) → Prop)
    (hFull : ∀ A : K → Prop, M A)
    (hMU : IsModelUltrafilter M U)
    (hComp : IsComplete U I)
    (hNonPrin : IsNonPrincipal U) :
    IsMeasure U I := by
  rcases hMU with ⟨⟨_, hTop, hBot, hUp, hInter⟩, hUltra⟩
  refine ⟨⟨⟨hTop, hBot, ?_, hInter⟩, ?_⟩, hComp, hNonPrin⟩
  · intro A B hA hsub
    exact hUp A B hA (hFull B) hsub
  · intro A
    exact hUltra A (hFull A)

private theorem filter_ext_is_filter
    (K : Type) (F : (K → Prop) → Prop) (S T : K → Prop)
    (hF : IsFilter F)
    (hCover : ∀ x, S x ∨ T x)
    (hNotT : ¬ F T) :
    IsFilter (FilterExt F S) := by
  rcases hF with ⟨hTop, _, hUp, hInter⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => True, hTop, fun _ _ _ => trivial⟩
  · intro hBot
    rcases hBot with ⟨A, hFA, hImp⟩
    apply hNotT
    apply hUp A T hFA
    intro x hAx
    cases hCover x with
    | inl hSx => exact False.elim (hImp x hAx hSx)
    | inr hTx => exact hTx
  · intro B C hB hsub
    rcases hB with ⟨A, hFA, hImp⟩
    exact ⟨A, hFA, fun x hAx hSx => hsub x (hImp x hAx hSx)⟩
  · intro B C hB hC
    rcases hB with ⟨A1, hFA1, hImp1⟩
    rcases hC with ⟨A2, hFA2, hImp2⟩
    exact ⟨fun x => A1 x ∧ A2 x, hInter A1 A2 hFA1 hFA2,
      fun x hA hSx => ⟨hImp1 x hA.1 hSx, hImp2 x hA.2 hSx⟩⟩

private theorem splitting_dichotomy
    (K : Type) (F : (K → Prop) → Prop) (S T : K → Prop)
    (hF : IsFilter F)
    (hCover : ∀ x, S x ∨ T x)
    (hDisj : ∀ x, ¬ (S x ∧ T x))
    (hNotS : ¬ F S)
    (hNotT : ¬ F T) :
    IsFilter (FilterExt F S) ∧
    IsFilter (FilterExt F T) ∧
    (∀ A, F A → FilterExt F S A) ∧
    (∀ A, F A → FilterExt F T A) ∧
    FilterExt F S S ∧
    FilterExt F T T ∧
    (∀ G : (K → Prop) → Prop, IsFilter G → G S → G T → False) := by
  have hFS : IsFilter (FilterExt F S) :=
    filter_ext_is_filter K F S T hF hCover hNotT
  have hCoverSwap : ∀ x, T x ∨ S x := fun x =>
    match hCover x with
    | Or.inl h => Or.inr h
    | Or.inr h => Or.inl h
  have hFT : IsFilter (FilterExt F T) :=
    filter_ext_is_filter K F T S hF hCoverSwap hNotS
  have hTop : F (fun _ => True) := hF.1
  refine ⟨hFS, hFT, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hFA
    exact ⟨A, hFA, fun _ hAx _ => hAx⟩
  · intro A hFA
    exact ⟨A, hFA, fun _ hAx _ => hAx⟩
  · exact ⟨fun _ => True, hTop, fun _ _ hSx => hSx⟩
  · exact ⟨fun _ => True, hTop, fun _ _ hTx => hTx⟩
  · intro G hG hGS hGT
    rcases hG with ⟨_, hGBot, hGUp, hGInter⟩
    apply hGBot
    exact hGUp (fun x => S x ∧ T x) (fun _ => False) (hGInter S T hGS hGT) hDisj

private theorem finite_coloring_partition
    (K : Type) (U : (K → Prop) → Prop)
    (hU : IsUltrafilter U) :
    ∀ (n : Nat) (c : K → Nat),
      (∀ x, c x < n) →
      ∃ k, k < n ∧ U (fun x => c x = k) := by
  rcases hU with ⟨⟨hTop, hBot, hUp, hInter⟩, hUltra⟩
  intro n
  induction n with
  | zero =>
    intro c hbound
    exfalso
    apply hBot
    exact hUp (fun _ => True) (fun _ => False) hTop
      (fun x _ => Nat.not_lt_zero (c x) (hbound x))
  | succ n ih =>
    intro c hbound
    cases n with
    | zero =>
      refine ⟨0, Nat.zero_lt_succ 0, ?_⟩
      apply hUp (fun _ => True) (fun x => c x = 0) hTop
      intro x _
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hbound x))
    | succ m =>
      let topColor : Nat := m + 1
      cases hUltra (fun x => c x = topColor) with
      | inl hTopCol =>
        exact ⟨topColor, Nat.lt_succ_self topColor, hTopCol⟩
      | inr hNotTop =>
        let c' : K → Nat := fun x => if c x < topColor then c x else 0
        have hc' : ∀ x, c' x < topColor := by
          intro x
          dsimp [c']
          split
          · assumption
          · exact Nat.zero_lt_succ m
        rcases ih c' hc' with ⟨k, hk, hUk⟩
        refine ⟨k, Nat.lt_succ_of_lt hk, ?_⟩
        have hBoth : U (fun x => c' x = k ∧ ¬ c x = topColor) :=
          hInter (fun x => c' x = k) (fun x => ¬ c x = topColor) hUk hNotTop
        apply hUp (fun x => c' x = k ∧ ¬ c x = topColor) (fun x => c x = k) hBoth
        intro x hx
        have hlt : c x < topColor := by
          have hle : c x ≤ topColor := Nat.le_of_lt_succ (hbound x)
          exact Nat.lt_of_le_of_ne hle hx.2
        have heq : c' x = c x := by
          dsimp [c']
          exact if_pos hlt
        exact Eq.trans heq.symm hx.1

private theorem forcing_product_projection_and_lifting
    (P Q : Type) (leP : P → P → Prop) (leQ : Q → Q → Prop)
    (hReflP : ∀ p, leP p p)
    (hReflQ : ∀ q, leQ q q) :
    (∀ G : P × Q → Prop,
      IsForcingFilter (ProdLe leP leQ) G →
      IsForcingFilter leP (fun p => ∃ q, G (p, q)) ∧
      IsForcingFilter leQ (fun q => ∃ p, G (p, q))) ∧
    (∀ (GP : P → Prop) (GQ : Q → Prop),
      IsForcingFilter leP GP →
      IsForcingFilter leQ GQ →
      IsForcingFilter (ProdLe leP leQ) (fun pq => GP pq.1 ∧ GQ pq.2) ∧
      (∀ D : P → Prop, (∃ p, GP p ∧ D p) ↔ (∃ pq : P × Q, (GP pq.1 ∧ GQ pq.2) ∧ D pq.1))) := by
  constructor
  · intro G hG
    rcases hG with ⟨⟨⟨p0, q0⟩, hG0⟩, hGUp, hGDir⟩
    constructor
    · refine ⟨⟨p0, ⟨q0, hG0⟩⟩, ?_, ?_⟩
      · intro p p' ⟨q, hGpq⟩ hle
        exact ⟨q, hGUp (p, q) (p', q) hGpq ⟨hle, hReflQ q⟩⟩
      · intro p1 p2 ⟨q1, h1⟩ ⟨q2, h2⟩
        rcases hGDir (p1, q1) (p2, q2) h1 h2 with ⟨⟨rP, rQ⟩, hGr, hle1, hle2⟩
        exact ⟨rP, ⟨rQ, hGr⟩, hle1.1, hle2.1⟩
    · refine ⟨⟨q0, ⟨p0, hG0⟩⟩, ?_, ?_⟩
      · intro q q' ⟨p, hGpq⟩ hle
        exact ⟨p, hGUp (p, q) (p, q') hGpq ⟨hReflP p, hle⟩⟩
      · intro q1 q2 ⟨p1, h1⟩ ⟨p2, h2⟩
        rcases hGDir (p1, q1) (p2, q2) h1 h2 with ⟨⟨rP, rQ⟩, hGr, hle1, hle2⟩
        exact ⟨rQ, ⟨rP, hGr⟩, hle1.2, hle2.2⟩
  · intro GP GQ hGP hGQ
    rcases hGP with ⟨⟨p0, hGP0⟩, hGPUp, hGPDir⟩
    rcases hGQ with ⟨⟨q0, hGQ0⟩, hGQUp, hGQDir⟩
    constructor
    · refine ⟨⟨(p0, q0), ⟨hGP0, hGQ0⟩⟩, ?_, ?_⟩
      · intro a b ⟨haP, haQ⟩ ⟨hleP, hleQ⟩
        exact ⟨hGPUp a.1 b.1 haP hleP, hGQUp a.2 b.2 haQ hleQ⟩
      · intro a b ⟨haP, haQ⟩ ⟨hbP, hbQ⟩
        rcases hGPDir a.1 b.1 haP hbP with ⟨rP, hrP, hlePa, hlePb⟩
        rcases hGQDir a.2 b.2 haQ hbQ with ⟨rQ, hrQ, hleQa, hleQb⟩
        exact ⟨(rP, rQ), ⟨hrP, hrQ⟩, ⟨hlePa, hleQa⟩, ⟨hlePb, hleQb⟩⟩
    · intro D
      constructor
      · intro ⟨p, hp, hDp⟩
        exact ⟨(p, q0), ⟨hp, hGQ0⟩, hDp⟩
      · intro ⟨⟨p, _⟩, ⟨hp, _⟩, hDp⟩
        exact ⟨p, hp, hDp⟩

theorem OMA.solution : type_of% @OMA.S_mo_379592.main :=
  ⟨restrict_measure, full_subalg_measure, splitting_dichotomy,
   fun K U n c hU hbound => finite_coloring_partition K U hU n c hbound,
   forcing_product_projection_and_lifting⟩
