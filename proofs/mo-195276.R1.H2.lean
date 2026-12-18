import OMAReductions.R_mo_195276_R1

-- Step mo-195276.R1.H2: hypothesis H2 of reduction mo-195276.R1
-- Credit: @vavo

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8e123230b0e91b2060f3146a0acddacbee62b3dc/proofs/mo-195276.lean#L19-L2397
-- @kent234535, PR #279228. The pushout product and endpoint fibration proof below
-- are theirs, with one redundant tactic removed. The final argument adapts their lifting square to a prescribed homotopy.
namespace OMA.P_mo_195276

open OMA.S_mo_195276

/-! ### Section 0: Core Simplicial Set & Sub-Simplicial Set Helpers -/

section CoreHelpers

private theorem MonoMap.ext {m n : Nat} {α β : MonoMap m n}
    (h : ∀ i, α.toFun i = β.toFun i) : α = β := by
  cases α; cases β; congr; funext i; exact h i

private theorem SSetHom.ext {X Y : SSet} {f g : SSetHom X Y}
    (h : ∀ {n : Nat} (x : X.obj n), f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext n x; exact h x

private theorem NerveSimplex.ext {C : SmallCat} {n : Nat} {σ τ : NerveSimplex C n}
    (hobj : σ.obj = τ.obj)
    (hhom : ∀ (i j : Fin (n + 1)) (hij : i ≤ j),
      HEq (σ.hom hij) (τ.hom hij)) : σ = τ := by
  cases σ with
  | mk o1 h1 hi1 hc1 =>
    cases τ with
    | mk o2 h2 hi2 hc2 =>
      cases hobj
      have hh : @h1 = @h2 := by
        funext i j hij
        exact eq_of_heq (hhom i j hij)
      cases hh
      rfl

private theorem posetNerveSimplex_ext {n m : Nat} {σ τ : (nerve (posetCat n)).obj m}
    (h : ∀ i, σ.obj i = τ.obj i) : σ = τ := by
  apply NerveSimplex.ext
  · funext i; exact h i
  · intro i j hij
    cases σ with
    | mk o1 h1 hi1 hc1 =>
      cases τ with
      | mk o2 h2 hi2 hc2 =>
        have ho : o1 = o2 := funext h
        cases ho
        exact heq_of_eq (by dsimp only; cases h1 hij; cases h2 hij; rfl)

private def SSetHom.id (X : SSet) : SSetHom X X where
  toFun := fun x => x
  naturality := fun _ _ => rfl

private theorem SSetHom.comp_assoc {W X Y Z : SSet}
    (h : SSetHom Y Z) (g : SSetHom X Y) (f : SSetHom W X) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

private theorem SSetHom.id_comp {X Y : SSet} (f : SSetHom X Y) :
    (SSetHom.id Y).comp f = f := by
  cases f; rfl

private theorem SSetHom.comp_id {X Y : SSet} (f : SSetHom X Y) :
    f.comp (SSetHom.id X) = f := by
  cases f; rfl

private theorem SubSSet.incl_isMono {Y : SSet} (S : SubSSet Y) : IsMono S.incl :=
  fun h => Subtype.ext h

private def SubSSet.le {Y : SSet} (S T : SubSSet Y) : Prop :=
  ∀ {n : Nat} (x : Y.obj n), S.mem x → T.mem x

private def SubSSet.inclLe {Y : SSet} {S T : SubSSet Y} (h : SubSSet.le S T) :
    SSetHom S.toSSet T.toSSet where
  toFun := fun x => ⟨x.1, h x.1 x.2⟩
  naturality := fun _ _ => rfl

private theorem SubSSet.le_of_singleStep {Y : SSet} {S T : SubSSet Y}
    (h : IsSingleInnerHornStep S T) : SubSSet.le S T := by
  rcases h with ⟨_, _, _, _, _, _, _, hT⟩
  intro _ x hx
  exact (hT x).mpr (Or.inl hx)

private theorem SubSSet.le_of_filtration {Y : SSet} {S T : SubSSet Y}
    (h : InnerHornFiltration S T) : SubSSet.le S T := by
  induction h with
  | refl => intro _ _ hx; exact hx
  | step _ hstep ih => intro _ x hx; exact SubSSet.le_of_singleStep hstep x (ih x hx)

private theorem hasLLP_id {A E X : SSet} (p : SSetHom E X) : HasLLP (SSetHom.id A) p := by
  intro f g hfg
  refine ⟨f, SSetHom.comp_id f, ?_⟩
  rw [hfg, SSetHom.comp_id]

private theorem hasLLP_comp {A B C E X : SSet} {i : SSetHom A B} {j : SSetHom B C}
    {p : SSetHom E X} (hi : HasLLP i p) (hj : HasLLP j p) : HasLLP (j.comp i) p := by
  intro f g hfg
  obtain ⟨h1, h1i, h1p⟩ := hi f (g.comp j) (by rw [hfg, SSetHom.comp_assoc])
  obtain ⟨h2, h2j, h2p⟩ := hj h1 g h1p
  refine ⟨h2, ?_, h2p⟩
  rw [← SSetHom.comp_assoc, h2j, h1i]

/-- Exact pushout lifting for a single inner-horn attachment `S ⊆ T` inside `Y`. -/
private theorem hasLLP_singleStep {Y E X : SSet} {S T : SubSSet Y}
    (hstep : IsSingleInnerHornStep S T) {p : SSetHom E X} (hp : IsInnerFibration p) :
    HasLLP (SubSSet.inclLe (SubSSet.le_of_singleStep hstep)) p := by
  rcases hstep with ⟨n, k, hk0, hkn, σ, hhorn_iff, hunique, hT_iff⟩
  intro f g hfg
  let σMap : SSetHom (stdSimplex n) T.toSSet :=
    { toFun := fun α => ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩
      naturality := fun γ α => Subtype.ext (Y.map_comp γ α σ) }
  let fHorn : SSetHom (horn n k).toSSet E :=
    { toFun := fun α => f.toFun ⟨Y.map α.1 σ, (hhorn_iff α.1).mpr α.2⟩
      naturality := fun γ α => by
        have hnat := f.naturality γ ⟨Y.map α.1 σ, (hhorn_iff α.1).mpr α.2⟩
        rw [← hnat]
        congr 1
        exact Subtype.ext (Y.map_comp γ α.1 σ) }
  have hsq : p.comp fHorn = (g.comp σMap).comp (horn n k).incl := by
    apply SSetHom.ext
    intro m α
    have h1 := congrArg (fun φ : SSetHom S.toSSet X => φ.toFun ⟨Y.map α.1 σ, (hhorn_iff α.1).mpr α.2⟩) hfg
    exact h1
  obtain ⟨hσ, hhσ_horn, hhσ_p⟩ := hp n k hk0 hkn fHorn (g.comp σMap) hsq
  -- Glue `f` and `hσ` on `T` using uniqueness outside `horn n k`
  let := Classical.propDecidable
  let hval : ∀ {m : Nat} (y : T.toSSet.obj m), E.obj m := fun {m} y =>
    if hs : S.mem y.1 then f.toFun ⟨y.1, hs⟩
    else
      have hex : ∃ α : MonoMap m n, y.1 = Y.map α σ :=
        ((hT_iff y.1).mp y.2).resolve_left hs
      hσ.toFun (Classical.choose hex)
  have hval_S : ∀ {m : Nat} (x : Y.obj m) (hs : S.mem x) (ht : T.mem x),
      hval ⟨x, ht⟩ = f.toFun ⟨x, hs⟩ := by
    intro m x hs ht
    dsimp only [hval]
    rw [dif_pos hs]
  have hval_σ : ∀ {m : Nat} (α : MonoMap m n),
      hval ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩ = hσ.toFun α := by
    intro m α
    dsimp only [hval]
    by_cases hs : S.mem (Y.map α σ)
    · rw [dif_pos hs]
      have hα : (horn n k).mem α := (hhorn_iff α).mp hs
      have h1 := congrArg (fun φ : SSetHom (horn n k).toSSet E => φ.toFun ⟨α, hα⟩) hhσ_horn
      exact h1.symm
    · rw [dif_neg hs]
      apply congrArg hσ.toFun
      have hβ_eq := Classical.choose_spec (((hT_iff (Y.map α σ)).mp ((hT_iff _).mpr (Or.inr ⟨α, rfl⟩))).resolve_left hs)
      have hα_nh : ¬ (horn n k).mem α := fun h => hs ((hhorn_iff α).mpr h)
      have hβ_nh : ¬ (horn n k).mem _ := fun h => hs (hβ_eq.symm ▸ (hhorn_iff _).mpr h)
      exact hunique _ α hβ_nh hα_nh hβ_eq.symm
  let h : SSetHom T.toSSet E :=
    { toFun := fun y => hval y
      naturality := fun γ y => by
        by_cases hs : S.mem y.1
        · have hs' : S.mem (Y.map γ y.1) := S.closed γ hs
          rcases y with ⟨yv, hy⟩
          change hval ⟨Y.map γ yv, _⟩ = E.map γ (hval ⟨yv, hy⟩)
          rw [hval_S _ hs' _, hval_S _ hs _]
          exact f.naturality γ ⟨yv, hs⟩
        · have hex : ∃ α : MonoMap _ n, y.1 = Y.map α σ :=
            ((hT_iff y.1).mp y.2).resolve_left hs
          rcases hex with ⟨α, hα⟩
          have hy : y = ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩ := Subtype.ext hα
          rw [hy]
          have hy' : T.toSSet.map γ ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩ =
              ⟨Y.map (α.comp γ) σ, (hT_iff _).mpr (Or.inr ⟨α.comp γ, rfl⟩)⟩ :=
            Subtype.ext (Y.map_comp γ α σ).symm
          rw [hy', hval_σ (α.comp γ), hval_σ α]
          exact hσ.naturality γ α }
  refine ⟨h, ?_, ?_⟩
  · apply SSetHom.ext
    intro m x
    exact hval_S x.1 x.2 _
  · apply SSetHom.ext
    intro m y
    by_cases hs : S.mem y.1
    · rcases y with ⟨yv, hy⟩
      change p.toFun (hval ⟨yv, hy⟩) = g.toFun ⟨yv, hy⟩
      rw [hval_S yv hs hy]
      have h1 := congrArg (fun φ : SSetHom S.toSSet X => φ.toFun ⟨yv, hs⟩) hfg
      exact h1
    · have hex : ∃ α : MonoMap m n, y.1 = Y.map α σ :=
        ((hT_iff y.1).mp y.2).resolve_left hs
      rcases hex with ⟨α, hα⟩
      have hy : y = ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩ := Subtype.ext hα
      rw [hy]
      change p.toFun (hval ⟨Y.map α σ, (hT_iff _).mpr (Or.inr ⟨α, rfl⟩)⟩) = _
      rw [hval_σ α]
      exact congrArg (fun φ : SSetHom (stdSimplex n) X => φ.toFun α) hhσ_p

/-- Any finite inner-horn filtration `S ⊆ T` has the left lifting property against all inner fibrations. -/
private theorem isInnerAnodyne_of_filtrationLe {Y : SSet} {S T : SubSSet Y}
    (h : InnerHornFiltration S T) :
    IsInnerAnodyne (SubSSet.inclLe (SubSSet.le_of_filtration h)) := by
  induction h with
  | refl =>
    intro E X p _
    exact hasLLP_id p
  | step hSM hMT ih =>
    intro E X p hp
    have hcomp : SubSSet.inclLe (SubSSet.le_of_filtration (InnerHornFiltration.step hSM hMT)) =
        (SubSSet.inclLe (SubSSet.le_of_singleStep hMT)).comp
          (SubSSet.inclLe (SubSSet.le_of_filtration hSM)) := rfl
    rw [hcomp]
    exact hasLLP_comp (ih E X p hp) (hasLLP_singleStep hMT hp)

/-- Any finite inner-horn filtration from `X` to `top Y` makes `X.incl` inner anodyne. -/
private theorem isInnerAnodyne_of_filtrationTop {Y : SSet} {X : SubSSet Y}
    (h : InnerHornFiltration X (SubSSet.top Y)) : IsInnerAnodyne X.incl := by
  intro E Z p hp f g hfg
  let toTop : SSetHom Y (SubSSet.top Y).toSSet :=
    { toFun := fun y => ⟨y, trivial⟩
      naturality := fun _ _ => rfl }
  have h1 := isInnerAnodyne_of_filtrationLe h E Z p hp f (g.comp (SubSSet.top Y).incl) hfg
  obtain ⟨h', h'X, h'p⟩ := h1
  refine ⟨h'.comp toTop, ?_, ?_⟩
  · apply SSetHom.ext
    intro m x
    exact congrArg (fun φ : SSetHom X.toSSet E => φ.toFun x) h'X
  · apply SSetHom.ext
    intro m y
    exact congrArg (fun φ : SSetHom (SubSSet.top Y).toSSet Z => φ.toFun ⟨y, trivial⟩) h'p

private theorem filtration_trans {Y : SSet} {A B C : SubSSet Y}
    (h1 : InnerHornFiltration A B) (h2 : InnerHornFiltration B C) :
    InnerHornFiltration A C := by
  induction h2 with
  | refl => exact h1
  | step _ hstep ih => exact InnerHornFiltration.step ih hstep

private theorem SubSSet.ext {Y : SSet} {S T : SubSSet Y}
    (h : ∀ {n : Nat} (x : Y.obj n), S.mem x ↔ T.mem x) : S = T := by
  cases S with
  | mk m1 c1 =>
    cases T with
    | mk m2 c2 =>
      have hm : @m1 = @m2 := by
        funext n x
        exact propext (h x)
      cases hm
      rfl

end CoreHelpers

/-! ### Section 1: Finite Sublist / Chain Combinatorics for Inner-Horn Filtrations -/

section ChainCombinatorics

/-- All sublists of a list `l` (preserving order). -/
private def allSublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: l =>
    let rest := allSublists l
    rest ++ rest.map (a :: ·)

private theorem mem_allSublists_of_sublist {α : Type} :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ → l₁ ∈ allSublists l₂
  | _, _, List.Sublist.slnil => List.Mem.head _
  | _, _, List.Sublist.cons _ h =>
    List.mem_append_left _ (mem_allSublists_of_sublist h)
  | _, _, List.Sublist.cons_cons a h =>
    List.mem_append_right _ (List.mem_map_of_mem (f := (a :: ·)) (mem_allSublists_of_sublist h))

/-- Deduplicate consecutive equal elements in a list. -/
private def dedupAdj {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: l => if a = b then dedupAdj (b :: l) else a :: dedupAdj (b :: l)

private theorem dedupAdj_ne_nil {α : Type} [DecidableEq α] {l : List α} (hl : l ≠ []) :
    dedupAdj l ≠ [] := by
  match l with
  | [] => exact (hl rfl).elim
  | [_] => simp [dedupAdj]
  | a :: b :: t =>
    simp only [dedupAdj]
    split
    · exact dedupAdj_ne_nil (List.cons_ne_nil _ _)
    · exact List.cons_ne_nil _ _

private theorem mem_dedupAdj {α : Type} [DecidableEq α] {l : List α} {x : α} :
    x ∈ dedupAdj l ↔ x ∈ l := by
  match l with
  | [] => simp [dedupAdj]
  | [a] => simp [dedupAdj]
  | a :: b :: t =>
    simp only [dedupAdj]
    split
    · next h =>
      rw [mem_dedupAdj, h]
      simp [List.mem_cons]
    · simp only [List.mem_cons, mem_dedupAdj]

private theorem dedupAdj_sublist {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedupAdj l).Sublist l
  | [] => List.Sublist.slnil
  | [_] => List.Sublist.refl _
  | a :: b :: t => by
    simp only [dedupAdj]
    split
    · exact List.Sublist.cons a (dedupAdj_sublist (b :: t))
    · exact List.Sublist.cons_cons a (dedupAdj_sublist (b :: t))

/-- Strictly increasing predicate on a list with respect to a strict relation `lt`. -/
private def IsStrictChain {α : Type} (lt : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: t => lt a b ∧ IsStrictChain lt (b :: t)

private theorem isStrictChain_tail {α : Type} {lt : α → α → Prop} {a : α} {t : List α}
    (h : IsStrictChain lt (a :: t)) : IsStrictChain lt t := by
  cases t with
  | nil => trivial
  | cons b t' => exact h.2

private theorem isStrictChain_of_trans_head {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z) :
    ∀ {a : α} {t : List α}, IsStrictChain lt (a :: t) → ∀ x ∈ t, lt a x
  | _, [], _, _, hx => nomatch hx
  | _, b :: t, ⟨hab, hbt⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact hab
    · exact htrans hab (isStrictChain_of_trans_head htrans hbt x hxt)

private theorem isStrictChain_sublist {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z) :
    ∀ {l₁ l₂ : List α}, l₁.Sublist l₂ → IsStrictChain lt l₂ → IsStrictChain lt l₁
  | _, _, List.Sublist.slnil, _ => trivial
  | _, _, List.Sublist.cons _ h, h2 => isStrictChain_sublist htrans h (isStrictChain_tail h2)
  | _, _, List.Sublist.cons_cons a h, h2 => by
    cases h with
    | slnil => trivial
    | cons c h' =>
      rename_i l₁' l₂'
      cases l₁' with
      | nil => trivial
      | cons b t' =>
        have htail := isStrictChain_sublist htrans (List.Sublist.cons c h') (isStrictChain_tail h2)
        have hb : b ∈ c :: l₂' := (List.Sublist.cons c h').subset (List.Mem.head _)
        exact ⟨isStrictChain_of_trans_head htrans h2 b hb, htail⟩
    | cons_cons b h' =>
      exact ⟨h2.1, isStrictChain_sublist htrans (List.Sublist.cons_cons b h') (isStrictChain_tail h2)⟩

private theorem isStrictChain_nodup {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (hirr : ∀ x, ¬ lt x x) :
    ∀ {l : List α}, IsStrictChain lt l → l.Nodup
  | [], _ => List.nodup_nil
  | a :: _, h =>
    List.nodup_cons.mpr
      ⟨fun ha => hirr a (isStrictChain_of_trans_head htrans h a ha),
       isStrictChain_nodup htrans hirr (isStrictChain_tail h)⟩

private theorem isStrictChain_eq_of_subset {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (hirr : ∀ x, ¬ lt x x) :
    ∀ {l₁ l₂ : List α}, IsStrictChain lt l₁ → IsStrictChain lt l₂ →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => nomatch (h b).mpr (List.Mem.head _)
  | a :: _, [], _, _, h => nomatch (h a).mp (List.Mem.head _)
  | a :: t₁, b :: t₂, h1, h2, hiff => by
    have ha : a = b := by
      have ha2 : a ∈ b :: t₂ := (hiff a).mp (List.Mem.head _)
      have hb1 : b ∈ a :: t₁ := (hiff b).mpr (List.Mem.head _)
      cases ha2 with
      | head => rfl
      | tail _ hat2 =>
        cases hb1 with
        | head => rfl
        | tail _ hbt1 =>
          have hba : lt b a := isStrictChain_of_trans_head htrans h2 a hat2
          have hab : lt a b := isStrictChain_of_trans_head htrans h1 b hbt1
          exact (hirr a (htrans hab hba)).elim
    subst ha
    congr 1
    apply isStrictChain_eq_of_subset htrans hirr (isStrictChain_tail h1) (isStrictChain_tail h2)
    intro x
    have hnd1 := (List.nodup_cons.mp (isStrictChain_nodup htrans hirr h1)).1
    have hnd2 := (List.nodup_cons.mp (isStrictChain_nodup htrans hirr h2)).1
    constructor
    · intro hx
      have hmem := (hiff x).mp (List.Mem.tail a hx)
      cases hmem with
      | head => exact (hnd1 hx).elim
      | tail _ h' => exact h'
    · intro hx
      have hmem := (hiff x).mpr (List.Mem.tail a hx)
      cases hmem with
      | head => exact (hnd2 hx).elim
      | tail _ h' => exact h'

private theorem isStrictChain_sublist_of_subset {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (hirr : ∀ x, ¬ lt x x) :
    ∀ {l₁ l₂ : List α}, IsStrictChain lt l₁ → IsStrictChain lt l₂ →
      (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.Sublist l₂
  | [], _, _, _, _ => List.nil_sublist _
  | a :: _, [], _, _, hsub => nomatch hsub a (List.Mem.head _)
  | a :: t₁, b :: t₂, h1, h2, hsub => by
    have ha : a ∈ b :: t₂ := hsub a (List.Mem.head _)
    cases ha with
    | head =>
      apply List.Sublist.cons_cons
      apply isStrictChain_sublist_of_subset htrans hirr (isStrictChain_tail h1) (isStrictChain_tail h2)
      intro x hx
      have hx2 := hsub x (List.Mem.tail a hx)
      cases hx2 with
      | head =>
        exact (hirr a (isStrictChain_of_trans_head htrans h1 a hx)).elim
      | tail _ h' => exact h'
    | tail _ hat2 =>
      apply List.Sublist.cons
      apply isStrictChain_sublist_of_subset htrans hirr h1 (isStrictChain_tail h2)
      intro x hx
      rcases List.mem_cons.mp (hsub x hx) with hxb | h'
      · subst hxb
        rcases List.mem_cons.mp hx with hba_eq | hbt1
        · subst hba_eq
          exact (hirr x (isStrictChain_of_trans_head htrans h2 x hat2)).elim
        · have hab : lt a x := isStrictChain_of_trans_head htrans h1 x hbt1
          have hba : lt x a := isStrictChain_of_trans_head htrans h2 a hat2
          exact (hirr a (htrans hab hba)).elim
      · exact h'

private theorem isStrictChain_get_lt {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z) :
    ∀ {l : List α}, IsStrictChain lt l → ∀ {i j : Fin l.length},
      i.val < j.val → lt (l.get i) (l.get j)
  | [], _, i, _, _ => i.elim0
  | [_], _, i, j, _ => by
    exfalso; have hi := i.isLt; have hj := j.isLt; simp only [List.length_singleton] at hi hj; omega
  | a :: b :: t, ⟨hab, hbt⟩, i, j, hij => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        simp only [List.get_eq_getElem]
        exact isStrictChain_of_trans_head htrans (a := a) (t := b :: t) ⟨hab, hbt⟩ _ (List.getElem_mem _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j' =>
        simp only [List.get_eq_getElem]
        exact isStrictChain_get_lt htrans hbt (i := i') (j := j') (by simpa using hij)

/-- Non-empty strict chain `l` induces a canonical map `Fin l.length → α`. -/
private theorem isStrictChain_get_inj {α : Type} {lt : α → α → Prop}
    (htrans : ∀ ⦃x y z⦄, lt x y → lt y z → lt x z)
    (hirr : ∀ x, ¬ lt x x)
    {l : List α} (hl : IsStrictChain lt l) {i j : Fin l.length}
    (heq : l.get i = l.get j) : i = j := by
  apply Fin.ext
  by_cases hlt : i.val < j.val
  · have := isStrictChain_get_lt htrans hl hlt
    rw [heq] at this
    exact (hirr _ this).elim
  · by_cases hgt : j.val < i.val
    · have := isStrictChain_get_lt htrans hl hgt
      rw [heq] at this
      exact (hirr _ this).elim
    · omega

/-- Insert an element `p` into a strict chain `l` at its unique sorted position (assuming `p` is
comparable to all elements of `l` and not already in `l`). -/
private def insertChain {α : Type} (lt : α → α → Prop) [DecidableRel lt] (p : α) :
    List α → List α
  | [] => [p]
  | a :: t => if lt p a then p :: a :: t else a :: insertChain lt p t

private theorem mem_insertChain {α : Type} {lt : α → α → Prop} [DecidableRel lt]
    (p : α) : ∀ (l : List α) (x : α), x ∈ insertChain lt p l ↔ x = p ∨ x ∈ l
  | [], x => by simp [insertChain]
  | a :: t, x => by
    simp only [insertChain]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, mem_insertChain p t x]
      exact ⟨fun h => by rcases h with rfl | rfl | h' <;> simp [*],
             fun h => by rcases h with rfl | rfl | h' <;> simp [*]⟩

private theorem length_insertChain {α : Type} {lt : α → α → Prop} [DecidableRel lt]
    (p : α) : ∀ (l : List α), (insertChain lt p l).length = l.length + 1
  | [] => rfl
  | a :: t => by
    simp only [insertChain]
    split
    · rfl
    · simp [length_insertChain p t]

private theorem isStrictChain_insertChain {α : Type} {lt : α → α → Prop} [DecidableRel lt]
    (p : α) :
    ∀ {l : List α}, IsStrictChain lt l →
      (∀ x ∈ l, lt x p ∨ lt p x) →
      IsStrictChain lt (insertChain lt p l)
  | [], _, _ => trivial
  | a :: t, hl, hcomp => by
    simp only [insertChain]
    split
    · next hpa => exact ⟨hpa, hl⟩
    · next hnpa =>
      have hap : lt a p := (hcomp a (List.Mem.head _)).resolve_right hnpa
      cases t with
      | nil => exact ⟨hap, trivial⟩
      | cons b t' =>
        simp only [insertChain]
        split
        · next hpb => exact ⟨hap, hpb, hl.2⟩
        · next hnpb =>
          have hrec := isStrictChain_insertChain p (l := b :: t') hl.2 (fun x hx => hcomp x (List.Mem.tail a hx))
          simp only [insertChain, if_neg hnpb] at hrec
          exact ⟨hl.1, hrec⟩

/-- Remove an element `v` from a list (first occurrence). -/
private def eraseOne {α : Type} [DecidableEq α] (v : α) : List α → List α
  | [] => []
  | a :: t => if a = v then t else a :: eraseOne v t

private theorem eraseOne_sublist {α : Type} [DecidableEq α] (v : α) :
    ∀ (l : List α), (eraseOne v l).Sublist l
  | [] => List.Sublist.slnil
  | a :: t => by
    simp only [eraseOne]
    split
    · exact List.Sublist.cons a (List.Sublist.refl t)
    · exact List.Sublist.cons_cons a (eraseOne_sublist v t)

private theorem mem_eraseOne_of_nodup {α : Type} [DecidableEq α] {v : α} :
    ∀ {l : List α}, l.Nodup → ∀ {x : α}, x ∈ eraseOne v l ↔ x ∈ l ∧ x ≠ v
  | [], _, x => by simp [eraseOne]
  | a :: t, hnd, x => by
    have ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    simp only [eraseOne]
    split
    · next hav =>
      subst hav
      constructor
      · intro hx; exact ⟨List.Mem.tail a hx, fun h => ha (h ▸ hx)⟩
      · rintro ⟨hx, hne⟩
        cases hx with
        | head => exact (hne rfl).elim
        | tail _ h' => exact h'
    · next hne =>
      simp only [List.mem_cons, mem_eraseOne_of_nodup ht]
      constructor
      · rintro (rfl | ⟨hxt, hxv⟩)
        · exact ⟨Or.inl rfl, hne⟩
        · exact ⟨Or.inr hxt, hxv⟩
      · rintro ⟨rfl | hxt, hxv⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxt, hxv⟩

private theorem length_eraseOne_of_mem {α : Type} [DecidableEq α] {v : α} :
    ∀ {l : List α}, v ∈ l → (eraseOne v l).length + 1 = l.length
  | [], hv => nomatch hv
  | a :: t, hv => by
    simp only [eraseOne]
    split
    · rfl
    · next hne =>
      cases hv with
      | head => exact (hne rfl).elim
      | tail _ hvt =>
        simp only [List.length_cons]
        have := length_eraseOne_of_mem hvt
        omega

end ChainCombinatorics

/-! ### Section 2: Joyal's Pushout-Product Theorem `(Λ^m_k ↪ Δ^m) □ (∂Δ^n ↪ Δ^n)` -/

section PushoutProduct

/-- Strict product order on `Fin (m + 1) × Fin (n + 1)`. -/
private def prodLt {m n : Nat} (p q : Fin (m + 1) × Fin (n + 1)) : Prop :=
  p.1.val ≤ q.1.val ∧ p.2.val ≤ q.2.val ∧ p ≠ q

private instance instDecidableProdLt {m n : Nat} : DecidableRel (@prodLt m n) :=
  fun p q =>
    if h1 : p.1.val ≤ q.1.val then
      if h2 : p.2.val ≤ q.2.val then
        if h3 : p ≠ q then isTrue ⟨h1, h2, h3⟩
        else isFalse (fun h => h3 h.2.2)
      else isFalse (fun h => h2 h.2.1)
    else isFalse (fun h => h1 h.1)

private theorem prodLt_trans {m n : Nat} ⦃p q r : Fin (m + 1) × Fin (n + 1)⦄
    (hpq : prodLt p q) (hqr : prodLt q r) : prodLt p r := by
  refine ⟨Nat.le_trans hpq.1 hqr.1, Nat.le_trans hpq.2.1 hqr.2.1, fun heq => ?_⟩
  subst heq
  apply hpq.2.2
  exact Prod.ext (Fin.ext (Nat.le_antisymm hpq.1 hqr.1)) (Fin.ext (Nat.le_antisymm hpq.2.1 hqr.2.1))

private theorem prodLt_irrefl {m n : Nat} (p : Fin (m + 1) × Fin (n + 1)) : ¬ prodLt p p :=
  fun h => h.2.2 rfl

/-- All pairs in `Fin (m + 1) × Fin (n + 1)` in lexicographic order. -/
private def allGridPairs (m n : Nat) : List (Fin (m + 1) × Fin (n + 1)) :=
  (List.finRange (m + 1)).flatMap fun a =>
    (List.finRange (n + 1)).map fun b => (a, b)

private def lexLt {m n : Nat} (p q : Fin (m + 1) × Fin (n + 1)) : Prop :=
  p.1.val < q.1.val ∨ (p.1.val = q.1.val ∧ p.2.val < q.2.val)

private theorem lexLt_trans {m n : Nat} ⦃p q r : Fin (m + 1) × Fin (n + 1)⦄
    (h1 : lexLt p q) (h2 : lexLt q r) : lexLt p r := by
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.lt_trans h1 h2⟩

private theorem lexLt_irrefl {m n : Nat} (p : Fin (m + 1) × Fin (n + 1)) : ¬ lexLt p p := by
  rintro (h | ⟨_, h⟩) <;> exact Nat.lt_irrefl _ h

private theorem lexLt_of_prodLt {m n : Nat} {p q : Fin (m + 1) × Fin (n + 1)}
    (h : prodLt p q) : lexLt p q := by
  by_cases h1 : p.1.val < q.1.val
  · exact Or.inl h1
  · have he1 : p.1.val = q.1.val := Nat.le_antisymm h.1 (Nat.le_of_not_lt h1)
    by_cases h2 : p.2.val < q.2.val
    · exact Or.inr ⟨he1, h2⟩
    · have he2 : p.2.val = q.2.val := Nat.le_antisymm h.2.1 (Nat.le_of_not_lt h2)
      exact (h.2.2 (Prod.ext (Fin.ext he1) (Fin.ext he2))).elim

private theorem mem_allGridPairs {m n : Nat} (p : Fin (m + 1) × Fin (n + 1)) :
    p ∈ allGridPairs m n := by
  simp only [allGridPairs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨p.1, p.2, rfl⟩

private theorem isStrictChain_finRange (k : Nat) :
    IsStrictChain (fun a b : Fin k => a.val < b.val) (List.finRange k) := by
  suffices ∀ (i : Nat) (hi : i ≤ k),
      IsStrictChain (fun a b : Fin k => a.val < b.val)
        ((List.finRange k).drop (k - i)) by
    simpa using this k (Nat.le_refl k)
  intro i
  induction i with
  | zero =>
    intro _
    rw [Nat.sub_zero, List.drop_of_length_le (by simp)]
    trivial
  | succ i ih =>
    intro hi
    have hlt : k - (i + 1) < (List.finRange k).length := by simp; omega
    have hdrop : (List.finRange k).drop (k - (i + 1)) =
        (List.finRange k)[k - (i + 1)] :: (List.finRange k).drop (k - i) := by
      rw [List.drop_eq_getElem_cons hlt]
      congr 2; omega
    rw [hdrop]
    have htail := ih (by omega)
    cases hcase : (List.finRange k).drop (k - i) with
    | nil => trivial
    | cons b t =>
      rw [hcase] at htail
      refine ⟨?_, htail⟩
      have hki : k - i < (List.finRange k).length := by
        apply Classical.byContradiction; intro hge
        have : (List.finRange k).drop (k - i) = [] := List.drop_of_length_le (by omega)
        rw [this] at hcase
        cases hcase
      have hb : b = (List.finRange k)[k - i] := by
        have := List.drop_eq_getElem_cons hki
        rw [hcase] at this
        exact (List.cons.inj this).1
      rw [hb]
      simp only [List.getElem_finRange, Fin.val_cast]
      omega

private theorem isStrictChain_allGridPairs (m n : Nat) :
    IsStrictChain (@lexLt m n) (allGridPairs m n) := by
  suffices ∀ (la : List (Fin (m + 1))),
      IsStrictChain (fun a₁ a₂ : Fin (m + 1) => a₁.val < a₂.val) la →
      IsStrictChain (@lexLt m n)
        (la.flatMap fun a => (List.finRange (n + 1)).map fun b => (a, b)) from
    this (List.finRange (m + 1)) (isStrictChain_finRange (m + 1))
  intro la hla
  induction la with
  | nil => trivial
  | cons a la' ih =>
    simp only [List.flatMap_cons]
    have hrow : IsStrictChain (@lexLt m n) ((List.finRange (n + 1)).map fun b => (a, b)) := by
      have hfin := isStrictChain_finRange (n + 1)
      generalize List.finRange (n + 1) = lb at hfin
      induction lb with
      | nil => trivial
      | cons b lb' ihb =>
        cases lb' with
        | nil => trivial
        | cons c lb'' => exact ⟨Or.inr ⟨rfl, hfin.1⟩, ihb hfin.2⟩
    have hrest := ih (isStrictChain_tail hla)
    -- Append two strict chains where every element of the first is lex-less than every element of the second
    have happ : ∀ {L₁ L₂ : List (Fin (m + 1) × Fin (n + 1))},
        IsStrictChain (@lexLt m n) L₁ → IsStrictChain (@lexLt m n) L₂ →
        (∀ p ∈ L₁, ∀ q ∈ L₂, lexLt p q) → IsStrictChain (@lexLt m n) (L₁ ++ L₂) := by
      intro L₁ L₂ h1 h2 hlt
      induction L₁ with
      | nil => exact h2
      | cons x xs ihx =>
        cases xs with
        | nil =>
          cases L₂ with
          | nil => trivial
          | cons y ys => exact ⟨hlt x (List.Mem.head _) y (List.Mem.head _), h2⟩
        | cons x' xs' =>
          exact ⟨h1.1, ihx h1.2 (fun p hp q hq => hlt p (List.Mem.tail x hp) q hq)⟩
    apply happ hrow hrest
    intro p hp q hq
    simp only [List.mem_map, List.mem_flatMap] at hp hq
    rcases hp with ⟨b, _, rfl⟩
    rcases hq with ⟨a', ha', b', _, rfl⟩
    exact Or.inl (isStrictChain_of_trans_head (lt := fun x y : Fin _ => x.val < y.val) (fun ⦃_ _ _⦄ h1 h2 => Nat.lt_trans h1 h2) hla a' ha')

private theorem chain_mem_allSublists {m n : Nat} {A : List (Fin (m + 1) × Fin (n + 1))}
    (hA : IsStrictChain (@prodLt m n) A) : A ∈ allSublists (allGridPairs m n) := by
  have hlex : IsStrictChain (@lexLt m n) A := by
    induction A with
    | nil => trivial
    | cons p t ih =>
      cases t with
      | nil => trivial
      | cons q t' => exact ⟨lexLt_of_prodLt hA.1, ih hA.2⟩
  exact mem_allSublists_of_sublist
    (isStrictChain_sublist_of_subset lexLt_trans lexLt_irrefl hlex
      (isStrictChain_allGridPairs m n) (fun x _ => mem_allGridPairs x))

/-- The pushout-product sub-simplicial set
`(Λ^m_k × Δ^n) ∪ (Δ^m × ∂Δ^n) ⊆ Δ^m × Δ^n`. -/
private def pushoutProdSub (m : Nat) (k : Fin (m + 1)) (n : Nat) :
    SubSSet (prodSSet (stdSimplex m) (stdSimplex n)) where
  mem := fun p =>
    (horn m k).mem p.1 ∨ ∃ j : Fin (n + 1), ∀ i, p.2.toFun i ≠ j
  closed := fun {_ _} γ {_} hp => by
    rcases hp with h1 | ⟨j, hj⟩
    · exact Or.inl ((horn m k).closed γ h1)
    · exact Or.inr ⟨j, fun i => hj (γ.toFun i)⟩

/-- Convert a non-empty strict chain `A` in `Fin (m + 1) × Fin (n + 1)` to a simplex
of `Δ^m × Δ^n` of dimension `A.length - 1`. -/
private def chainToGridSimplex {m n : Nat} (A : List (Fin (m + 1) × Fin (n + 1)))
    (hA : IsStrictChain (@prodLt m n) A) (hne : A ≠ []) :
    (prodSSet (stdSimplex m) (stdSimplex n)).obj (A.length - 1) :=
  have hlen : A.length - 1 + 1 = A.length := by
    cases A with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  ({ toFun := fun i => (A.get ⟨i.val, by omega⟩).1
     monotone := fun {i j} hij => by
       by_cases hlt : i.val < j.val
       · exact (isStrictChain_get_lt prodLt_trans hA hlt).1
       · have heq : i.val = j.val := Nat.le_antisymm hij (Nat.le_of_not_lt hlt)
         simp [heq] },
   { toFun := fun i => (A.get ⟨i.val, by omega⟩).2
     monotone := fun {i j} hij => by
       by_cases hlt : i.val < j.val
       · exact (isStrictChain_get_lt prodLt_trans hA hlt).2.1
       · have heq : i.val = j.val := Nat.le_antisymm hij (Nat.le_of_not_lt hlt)
         simp [heq] })

/-- Non-degenerate core of a `q`-simplex `(α, β)` of `Δ^m × Δ^n`. -/
private def gridCore {m n q : Nat} (x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q) :
    List (Fin (m + 1) × Fin (n + 1)) :=
  dedupAdj ((List.finRange (q + 1)).map fun i => (x.1.toFun i, x.2.toFun i))

private theorem gridCore_ne_nil {m n q : Nat}
    (x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q) : gridCore x ≠ [] :=
  dedupAdj_ne_nil (by intro h; have := congrArg List.length h; simp at this)

private theorem mem_gridCore {m n q : Nat}
    (x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q) (p : Fin (m + 1) × Fin (n + 1)) :
    p ∈ gridCore x ↔ ∃ i : Fin (q + 1), (x.1.toFun i, x.2.toFun i) = p := by
  simp only [gridCore, mem_dedupAdj, List.mem_map, List.mem_finRange, true_and]

private theorem isStrictChain_gridCore {m n q : Nat}
    (x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q) :
    IsStrictChain (@prodLt m n) (gridCore x) := by
  have hmono : ∀ (l : List (Fin (q + 1))),
      IsStrictChain (fun i j : Fin (q + 1) => i.val < j.val) l →
      IsStrictChain (@prodLt m n) (dedupAdj (l.map fun i => (x.1.toFun i, x.2.toFun i))) := by
    intro l hl
    induction l with
    | nil => trivial
    | cons i l' ih =>
      cases l' with
      | nil => trivial
      | cons j l'' =>
        simp only [List.map_cons, dedupAdj]
        split
        · exact ih hl.2
        · next hne =>
          have htail := ih hl.2
          have hij : i ≤ j := Nat.le_of_lt hl.1
          have hlt : prodLt (x.1.toFun i, x.2.toFun i) (x.1.toFun j, x.2.toFun j) :=
            ⟨x.1.monotone hij, x.2.monotone hij, hne⟩
          cases hcase : dedupAdj ((x.1.toFun j, x.2.toFun j) :: l''.map fun r => (x.1.toFun r, x.2.toFun r)) with
          | nil => exact (dedupAdj_ne_nil (List.cons_ne_nil _ _) hcase).elim
          | cons u us =>
            simp only [List.map_cons] at htail
            rw [hcase] at htail
            refine ⟨?_, htail⟩
            -- `u` is in `(x j) :: l''`, so either `u = x j` or `x j < u`
            have hu_mem : u ∈ (x.1.toFun j, x.2.toFun j) :: l''.map fun r => (x.1.toFun r, x.2.toFun r) :=
              (dedupAdj_sublist _).subset (hcase ▸ List.Mem.head _)
            rcases List.mem_cons.mp hu_mem with rfl | hu'
            · exact hlt
            · simp only [List.mem_map] at hu'
              rcases hu' with ⟨r, hr, rfl⟩
              have hjr : j.val < r.val :=
                isStrictChain_of_trans_head (lt := fun x y : Fin _ => x.val < y.val) (fun ⦃_ _ _⦄ h1 h2 => Nat.lt_trans h1 h2) hl.2 r hr
              by_cases hxr : (x.1.toFun j, x.2.toFun j) = (x.1.toFun r, x.2.toFun r)
              · rw [← hxr]; exact hlt
              · exact prodLt_trans hlt ⟨x.1.monotone (Nat.le_of_lt hjr), x.2.monotone (Nat.le_of_lt hjr), hxr⟩
  -- Cleanly handle `x j = x r` without contradiction:
  exact hmono (List.finRange (q + 1)) (isStrictChain_finRange (q + 1))

private theorem gridCore_factor_iff {m n q : Nat}
    {x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q}
    {B : List (Fin (m + 1) × Fin (n + 1))} (hB : IsStrictChain (@prodLt m n) B) (hne : B ≠ []) :
    (∃ α : MonoMap q (B.length - 1),
      x = (prodSSet (stdSimplex m) (stdSimplex n)).map α (chainToGridSimplex B hB hne)) ↔
    (∀ p, p ∈ gridCore x → p ∈ B) := by
  have hlen : B.length - 1 + 1 = B.length := by
    cases B with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  constructor
  · rintro ⟨α, rfl⟩ p hp
    rw [mem_gridCore] at hp
    rcases hp with ⟨i, rfl⟩
    exact List.get_mem B ⟨(α.toFun i).val, by omega⟩
  · intro hsub
    have hex : ∀ i : Fin (q + 1), ∃ idx : Fin (B.length - 1 + 1),
        B.get ⟨idx.val, by omega⟩ = (x.1.toFun i, x.2.toFun i) := by
      intro i
      have hmem : (x.1.toFun i, x.2.toFun i) ∈ B :=
        hsub _ ((mem_gridCore x _).mpr ⟨i, rfl⟩)
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hmem
      exact ⟨⟨idx.val, by omega⟩, hidx⟩
    let αFun : Fin (q + 1) → Fin (B.length - 1 + 1) := fun i => Classical.choose (hex i)
    have hαSpec : ∀ i, B.get ⟨(αFun i).val, by omega⟩ = (x.1.toFun i, x.2.toFun i) :=
      fun i => Classical.choose_spec (hex i)
    have hαMono : ∀ {i j : Fin (q + 1)}, i ≤ j → αFun i ≤ αFun j := by
      intro i j hij
      apply Classical.byContradiction; intro hgt
      have hlt : (αFun j).val < (αFun i).val := Nat.lt_of_not_le hgt
      have hplt := isStrictChain_get_lt prodLt_trans hB (i := ⟨(αFun j).val, by omega⟩)
        (j := ⟨(αFun i).val, by omega⟩) hlt
      rw [hαSpec j, hαSpec i] at hplt
      apply hplt.2.2
      exact Prod.ext
        (Fin.ext (Nat.le_antisymm hplt.1 (x.1.monotone hij)))
        (Fin.ext (Nat.le_antisymm hplt.2.1 (x.2.monotone hij)))
    refine ⟨⟨αFun, hαMono⟩, Prod.ext ?_ ?_⟩
    · apply MonoMap.ext; intro i
      exact (congrArg Prod.fst (hαSpec i)).symm
    · apply MonoMap.ext; intro i
      exact (congrArg Prod.snd (hαSpec i)).symm

private theorem chainToGridSimplex_map_inj {m n q : Nat}
    {B : List (Fin (m + 1) × Fin (n + 1))} (hB : IsStrictChain (@prodLt m n) B) (hne : B ≠ [])
    {α β : MonoMap q (B.length - 1)}
    (heq : (prodSSet (stdSimplex m) (stdSimplex n)).map α (chainToGridSimplex B hB hne) =
           (prodSSet (stdSimplex m) (stdSimplex n)).map β (chainToGridSimplex B hB hne)) :
    α = β := by
  have hlen : B.length - 1 + 1 = B.length := by
    cases B with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  apply MonoMap.ext
  intro i
  have h1 : (B.get ⟨(α.toFun i).val, by omega⟩).1 = (B.get ⟨(β.toFun i).val, by omega⟩).1 :=
    congrArg (fun p => p.1.toFun i) heq
  have h2 : (B.get ⟨(α.toFun i).val, by omega⟩).2 = (B.get ⟨(β.toFun i).val, by omega⟩).2 :=
    congrArg (fun p => p.2.toFun i) heq
  have hpair : B.get ⟨(α.toFun i).val, by omega⟩ = B.get ⟨(β.toFun i).val, by omega⟩ :=
    Prod.ext h1 h2
  have hfin := isStrictChain_get_inj prodLt_trans prodLt_irrefl hB hpair
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

/-- A chain `A` is outside `pushoutProdSub m k n` iff `pr₁(A)` covers `[m] \ {k}` and `pr₂(A)` covers `[n]`. -/
private def ChainOutsideU (m : Nat) (k : Fin (m + 1)) (n : Nat)
    (A : List (Fin (m + 1) × Fin (n + 1))) : Prop :=
  (∀ a : Fin (m + 1), a ≠ k → ∃ p ∈ A, p.1 = a) ∧
  (∀ b : Fin (n + 1), ∃ p ∈ A, p.2 = b)

private instance instDecidableChainOutsideU (m : Nat) (k : Fin (m + 1)) (n : Nat)
    (A : List (Fin (m + 1) × Fin (n + 1))) : Decidable (ChainOutsideU m k n A) := by
  unfold ChainOutsideU
  infer_instance

private theorem not_mem_pushoutProdSub_iff {m n q : Nat} (k : Fin (m + 1))
    (x : (prodSSet (stdSimplex m) (stdSimplex n)).obj q) :
    ¬ (pushoutProdSub m k n).mem x ↔ ChainOutsideU m k n (gridCore x) := by
  constructor
  · intro hnot
    constructor
    · intro a hak
      apply Classical.byContradiction; intro hall
      apply hnot
      left
      refine ⟨a, hak, fun i hi => hall ⟨(x.1.toFun i, x.2.toFun i), (mem_gridCore x _).mpr ⟨i, rfl⟩, hi⟩⟩
    · intro b
      apply Classical.byContradiction; intro hall
      apply hnot
      right
      refine ⟨b, fun i hi => hall ⟨(x.1.toFun i, x.2.toFun i), (mem_gridCore x _).mpr ⟨i, rfl⟩, hi⟩⟩
  · rintro ⟨h1, h2⟩ (⟨a, hak, hmiss⟩ | ⟨b, hmiss⟩)
    · rcases h1 a hak with ⟨p, hp, rfl⟩
      rcases (mem_gridCore x p).mp hp with ⟨i, rfl⟩
      exact hmiss i rfl
    · rcases h2 b with ⟨p, hp, rfl⟩
      rcases (mem_gridCore x p).mp hp with ⟨i, rfl⟩
      exact hmiss i rfl

/-- Largest second coordinate `j` among pairs `(k - 1, j) ∈ A`. -/
private def maxSecondAt {m n : Nat} (k : Fin (m + 1))
    (A : List (Fin (m + 1) × Fin (n + 1))) : Nat :=
  A.foldl (fun acc p => if p.1.val + 1 = k.val then max acc p.2.val else acc) 0

private theorem maxSecondAt_le_of_all {m n : Nat} (k : Fin (m + 1)) :
    ∀ (A : List (Fin (m + 1) × Fin (n + 1))) (acc b : Nat),
      acc ≤ b → (∀ p ∈ A, p.1.val + 1 = k.val → p.2.val ≤ b) →
      A.foldl (fun acc p => if p.1.val + 1 = k.val then max acc p.2.val else acc) acc ≤ b
  | [], _, _, hacc, _ => hacc
  | p :: t, acc, b, hacc, hall => by
    simp only [List.foldl_cons]
    apply maxSecondAt_le_of_all k t _ b
    · split
      · next hp => exact Nat.max_le.mpr ⟨hacc, hall p (List.Mem.head _) hp⟩
      · exact hacc
    · intro q hq; exact hall q (List.Mem.tail p hq)

private theorem le_maxSecondAt_foldl {m n : Nat} (k : Fin (m + 1)) :
    ∀ (A : List (Fin (m + 1) × Fin (n + 1))) (acc : Nat),
      acc ≤ A.foldl (fun acc p => if p.1.val + 1 = k.val then max acc p.2.val else acc) acc
  | [], acc => Nat.le_refl acc
  | p :: t, acc => by
    simp only [List.foldl_cons]
    refine Nat.le_trans ?_ (le_maxSecondAt_foldl k t _)
    split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _

private theorem mem_le_maxSecondAt {m n : Nat} (k : Fin (m + 1)) :
    ∀ (A : List (Fin (m + 1) × Fin (n + 1))) (acc : Nat) (p : Fin (m + 1) × Fin (n + 1)),
      p ∈ A → p.1.val + 1 = k.val →
      p.2.val ≤ A.foldl (fun acc q => if q.1.val + 1 = k.val then max acc q.2.val else acc) acc
  | [], _, _, hp, _ => nomatch hp
  | q :: t, acc, p, hp, hpk => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hp with rfl | hpt
    · rw [if_pos hpk]
      exact Nat.le_trans (Nat.le_max_right acc p.2.val) (le_maxSecondAt_foldl k t _)
    · exact mem_le_maxSecondAt k t _ p hpt hpk

private theorem maxSecondAt_mem_or_acc {m n : Nat} (k : Fin (m + 1)) :
    ∀ (A : List (Fin (m + 1) × Fin (n + 1))) (acc : Nat),
      (A.foldl (fun acc q => if q.1.val + 1 = k.val then max acc q.2.val else acc) acc = acc) ∨
      ∃ p ∈ A, p.1.val + 1 = k.val ∧
        p.2.val = A.foldl (fun acc q => if q.1.val + 1 = k.val then max acc q.2.val else acc) acc
  | [], acc => Or.inl rfl
  | q :: t, acc => by
    simp only [List.foldl_cons]
    rcases maxSecondAt_mem_or_acc k t (if q.1.val + 1 = k.val then max acc q.2.val else acc) with heq | ⟨p, hp, hpk, hpeq⟩
    · by_cases hqk : q.1.val + 1 = k.val
      · rw [if_pos hqk] at heq ⊢
        by_cases hle : q.2.val ≤ acc
        · left; rw [heq, Nat.max_eq_left hle]
        · right; refine ⟨q, List.Mem.head _, hqk, ?_⟩
          rw [heq, Nat.max_eq_right (Nat.le_of_lt (Nat.lt_of_not_le hle))]
      · rw [if_neg hqk] at heq ⊢
        exact Or.inl heq
    · exact Or.inr ⟨p, List.Mem.tail q hp, hpk, hpeq⟩

private theorem maxSecondAt_spec {m n : Nat} {k : Fin (m + 1)} {A : List (Fin (m + 1) × Fin (n + 1))}
    (hex : ∃ p ∈ A, p.1.val + 1 = k.val) :
    (∀ p ∈ A, p.1.val + 1 = k.val → p.2.val ≤ maxSecondAt k A) ∧
    (∃ p ∈ A, p.1.val + 1 = k.val ∧ p.2.val = maxSecondAt k A) := by
  refine ⟨fun p hp hpk => mem_le_maxSecondAt k A 0 p hp hpk, ?_⟩
  rcases maxSecondAt_mem_or_acc k A 0 with h0 | h1
  · rcases hex with ⟨p, hp, hpk⟩
    have hle := mem_le_maxSecondAt k A 0 p hp hpk
    rw [h0] at hle
    exact ⟨p, hp, hpk, by rw [maxSecondAt, h0]; omega⟩
  · exact h1

private theorem maxSecondAt_lt {m n : Nat} {k : Fin (m + 1)} {A : List (Fin (m + 1) × Fin (n + 1))}
    (hex : ∃ p ∈ A, p.1.val + 1 = k.val) : maxSecondAt k A < n + 1 := by
  rcases (maxSecondAt_spec hex).2 with ⟨p, _, _, hpeq⟩
  rw [← hpeq]; exact p.2.isLt

/-- The critical vertex `(k, j₀(A))` associated to a chain `A` (when `j₀(A) < n + 1`). -/
private def critVertex {m n : Nat} (k : Fin (m + 1)) (A : List (Fin (m + 1) × Fin (n + 1))) :
    Fin (m + 1) × Fin (n + 1) :=
  (k, ⟨min (maxSecondAt k A) n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)

private theorem critVertex_snd {m n : Nat} {k : Fin (m + 1)} {A : List (Fin (m + 1) × Fin (n + 1))}
    (hex : ∃ p ∈ A, p.1.val + 1 = k.val) : (critVertex k A).2.val = maxSecondAt k A := by
  have hlt := maxSecondAt_lt hex
  simp only [critVertex]
  exact Nat.min_eq_left (Nat.le_of_lt_succ hlt)

private theorem critVertex_comparable {m n : Nat} {k : Fin (m + 1)}
    {A : List (Fin (m + 1) × Fin (n + 1))}
    (hA : IsStrictChain (@prodLt m n) A)
    (hex : ∃ p ∈ A, p.1.val + 1 = k.val)
    (hnot : critVertex k A ∉ A) :
    ∀ x ∈ A, prodLt x (critVertex k A) ∨ prodLt (critVertex k A) x := by
  rcases maxSecondAt_spec hex with ⟨hmax, p₀, hp₀, hp₀k, hp₀val⟩
  have hcsnd : (critVertex k A).2.val = maxSecondAt k A := critVertex_snd hex
  intro x hx
  have hxne : x ≠ critVertex k A := fun heq => hnot (heq ▸ hx)
  by_cases hxa : x.1.val < k.val
  · left
    refine ⟨Nat.le_of_lt hxa, ?_, hxne⟩
    rw [hcsnd]
    by_cases hxk : x.1.val + 1 = k.val
    · exact hmax x hx hxk
    · -- `x.1.val < k.val - 1 = p₀.1.val`, so `x < p₀` in chain `A`, hence `x.2 ≤ p₀.2 = maxSecondAt`
      have hxp : x.1.val < p₀.1.val := by omega
      -- Since `x, p₀ ∈ A` and `A` is a strict chain, `x < p₀` in `prodLt`
      have hrel : prodLt x p₀ := by
        obtain ⟨ix, rfl⟩ := List.mem_iff_get.mp hx
        obtain ⟨ip, rfl⟩ := List.mem_iff_get.mp hp₀
        by_cases hilt : ix.val < ip.val
        · exact isStrictChain_get_lt prodLt_trans hA hilt
        · by_cases higt : ip.val < ix.val
          · have hgt := (isStrictChain_get_lt prodLt_trans hA higt).1
            omega
          · have : ix = ip := Fin.ext (by omega)
            rw [this] at hxp; omega
      rw [← hp₀val]; exact hrel.2.1
  · right
    have hk_le : k.val ≤ x.1.val := Nat.le_of_not_lt hxa
    refine ⟨hk_le, ?_, fun heq => hxne heq.symm⟩
    rw [hcsnd, ← hp₀val]
    have hpx : p₀.1.val < x.1.val := by omega
    obtain ⟨ix, rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨ip, rfl⟩ := List.mem_iff_get.mp hp₀
    by_cases hlt : ip.val < ix.val
    · exact (isStrictChain_get_lt prodLt_trans hA hlt).2.1
    · by_cases hgt : ix.val < ip.val
      · have hgt' := (isStrictChain_get_lt prodLt_trans hA hgt).1
        omega
      · have : ip = ix := Fin.ext (by omega)
        rw [this] at hpx; omega

private theorem maxSecondAt_insert_critVertex {m n : Nat} {k : Fin (m + 1)}
    (A : List (Fin (m + 1) × Fin (n + 1))) (hex : ∃ p ∈ A, p.1.val + 1 = k.val) :
    maxSecondAt k (insertChain (@prodLt m n) (critVertex k A) A) = maxSecondAt k A := by
  have hne : (critVertex k A).1.val + 1 ≠ k.val := by simp [critVertex]
  have hex' : ∃ p ∈ insertChain (@prodLt m n) (critVertex k A) A, p.1.val + 1 = k.val := by
    rcases hex with ⟨p, hp, hpk⟩
    exact ⟨p, (mem_insertChain _ _ _).mpr (Or.inr hp), hpk⟩
  rcases maxSecondAt_spec hex with ⟨hmaxA, pA, hpA, hpAk, hpAval⟩
  rcases maxSecondAt_spec hex' with ⟨hmaxB, pB, hpB, hpBk, hpBval⟩
  apply Nat.le_antisymm
  · rw [← hpBval]
    rcases (mem_insertChain _ _ _).mp hpB with rfl | hpBA
    · exact (hne hpBk).elim
    · exact hmaxA pB hpBA hpBk
  · rw [← hpAval]
    exact hmaxB pA ((mem_insertChain _ _ _).mpr (Or.inr hpA)) hpAk

private theorem maxSecondAt_erase_critVertex {m n : Nat} {k : Fin (m + 1)}
    {B : List (Fin (m + 1) × Fin (n + 1))} (hnd : B.Nodup)
    (hex : ∃ p ∈ B, p.1.val + 1 = k.val) :
    maxSecondAt k (eraseOne (critVertex k B) B) = maxSecondAt k B := by
  have hne : (critVertex k B).1.val + 1 ≠ k.val := by simp [critVertex]
  have hex' : ∃ p ∈ eraseOne (critVertex k B) B, p.1.val + 1 = k.val := by
    rcases hex with ⟨p, hp, hpk⟩
    exact ⟨p, (mem_eraseOne_of_nodup hnd).mpr ⟨hp, fun h => hne (h ▸ hpk)⟩, hpk⟩
  rcases maxSecondAt_spec hex with ⟨hmaxB, pB, hpB, hpBk, hpBval⟩
  rcases maxSecondAt_spec hex' with ⟨hmaxA, pA, hpA, hpAk, hpAval⟩
  apply Nat.le_antisymm
  · rw [← hpAval]
    exact hmaxB pA ((mem_eraseOne_of_nodup hnd).mp hpA).1 hpAk
  · rw [← hpBval]
    exact hmaxA pB ((mem_eraseOne_of_nodup hnd).mpr ⟨hpB, fun h => hne (h ▸ hpBk)⟩) hpBk

/-- Rank of a bottom chain `A`: `(A.length, maxSecondAt k A)` encoded as a single `Nat`. -/
private def ppRank {m n : Nat} (k : Fin (m + 1)) (A : List (Fin (m + 1) × Fin (n + 1))) : Nat :=
  A.length * (n + 2) + maxSecondAt k A

/-- Predicate for a bottom chain `A` of the pushout-product pairing:
strictly increasing, outside `U`, and missing its critical vertex `(k, j₀(A))`. -/
private def IsPPBottom (m : Nat) (k : Fin (m + 1)) (n : Nat)
    (A : List (Fin (m + 1) × Fin (n + 1))) : Prop :=
  IsStrictChain (@prodLt m n) A ∧ ChainOutsideU m k n A ∧ critVertex k A ∉ A

/-- Explicit finite list of all bottom chains of `(Λ^m_k ↪ Δ^m) □ (∂Δ^n ↪ Δ^n)`, ordered by
non-decreasing `ppRank k A`. -/
private def decStrictGrid {m n : Nat} : List (Fin (m + 1) × Fin (n + 1)) → Bool
  | [] => true
  | [_] => true
  | p :: q :: t => decide (prodLt p q) && decStrictGrid (q :: t)

private def ppBottomsOrdered (m : Nat) (k : Fin (m + 1)) (n : Nat) :
    List (List (Fin (m + 1) × Fin (n + 1))) :=
  let allB := (allSublists (allGridPairs m n)).filter fun A =>
    decStrictGrid A && decide (ChainOutsideU m k n A) && decide (critVertex k A ∉ A)
  let maxR := (m + n + 3) * (n + 2)
  (List.range maxR).flatMap fun r => allB.filter fun A => decide (ppRank k A = r)

private theorem decStrict_eq_true {m n : Nat} :
    ∀ (A : List (Fin (m + 1) × Fin (n + 1))),
      decStrictGrid A = true ↔ IsStrictChain (@prodLt m n) A
  | [] => by simp [decStrictGrid, IsStrictChain]
  | [_] => by simp [decStrictGrid, IsStrictChain]
  | p :: q :: t => by
    have ih := decStrict_eq_true (q :: t)
    simp only [decStrictGrid, Bool.and_eq_true, decide_eq_true_eq, IsStrictChain]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

private theorem length_le_of_strictChain_grid {m n : Nat} :
    ∀ {A : List (Fin (m + 1) × Fin (n + 1))},
      IsStrictChain (@prodLt m n) A → A.length ≤ m + n + 1
  | [], _ => Nat.zero_le _
  | [p], _ => by simp
  | p :: q :: t, ⟨hpq, hqt⟩ => by
    suffices ∀ (L : List (Fin (m + 1) × Fin (n + 1))) (x : Fin (m + 1) × Fin (n + 1)),
        IsStrictChain (@prodLt m n) (x :: L) → x.1.val + x.2.val + L.length ≤ m + n by
      have := this (q :: t) p ⟨hpq, hqt⟩
      simp only [List.length_cons] at this ⊢
      omega
    intro L
    induction L with
    | nil =>
      intro x _
      simp only [List.length_nil, Nat.add_zero]
      have h1 := x.1.isLt; have h2 := x.2.isLt; omega
    | cons y L' ih =>
      intro x ⟨hxy, hyL⟩
      have hstep : x.1.val + x.2.val + 1 ≤ y.1.val + y.2.val := by
        have h1 := hxy.1; have h2 := hxy.2.1; have h3 := hxy.2.2
        apply Classical.byContradiction; intro hlt
        have he1 : x.1.val = y.1.val := by omega
        have he2 : x.2.val = y.2.val := by omega
        exact h3 (Prod.ext (Fin.ext he1) (Fin.ext he2))
      have := ih y hyL
      simp only [List.length_cons] at this ⊢
      omega

private theorem mem_ppBottomsOrdered_iff {m n : Nat} {k : Fin (m + 1)} (hk0 : 0 < k.val)
    (A : List (Fin (m + 1) × Fin (n + 1))) :
    A ∈ ppBottomsOrdered m k n ↔ IsPPBottom m k n A := by
  simp only [ppBottomsOrdered, List.mem_flatMap, List.mem_filter, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, decStrict_eq_true]
  constructor
  · rintro ⟨r, _, ⟨⟨_, ⟨hstrict, hout⟩, hnot⟩, _⟩⟩
    exact ⟨hstrict, hout, hnot⟩
  · rintro ⟨hstrict, hout, hnot⟩
    refine ⟨ppRank k A, ?_, ⟨⟨chain_mem_allSublists hstrict, ⟨hstrict, hout⟩, hnot⟩, rfl⟩⟩
    have hlen : A.length ≤ m + n + 1 := length_le_of_strictChain_grid hstrict
    have hex : ∃ p ∈ A, p.1.val + 1 = k.val := by
      rcases hout.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
      exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
    have hms : maxSecondAt k A < n + 1 := maxSecondAt_lt hex
    unfold ppRank
    have hmul : A.length * (n + 2) ≤ (m + n + 1) * (n + 2) := Nat.mul_le_mul_right _ hlen
    have hsum : (m + n + 1) * (n + 2) + (n + 1) < (m + n + 3) * (n + 2) := by
      have h1 : (m + n + 3) * (n + 2) = (m + n + 1) * (n + 2) + 2 * (n + 2) := by
        rw [show m + n + 3 = (m + n + 1) + 2 by omega, Nat.add_mul]
      omega
    omega

/-- The sub-simplicial set of `Δ^m × Δ^n` generated by `U` and a prefix `P` of bottom chains
(each adding its pair `(A, insert (k, j₀(A)) A)`). -/
private def ppStage (m : Nat) (k : Fin (m + 1)) (n : Nat)
    (P : List (List (Fin (m + 1) × Fin (n + 1)))) :
    SubSSet (prodSSet (stdSimplex m) (stdSimplex n)) where
  mem := fun x =>
    (pushoutProdSub m k n).mem x ∨
    ∃ A ∈ P, ∀ p, p ∈ gridCore x → p ∈ insertChain (@prodLt m n) (critVertex k A) A
  closed := fun {_ _} γ {x} hx => by
    rcases hx with hu | ⟨A, hAP, hsub⟩
    · exact Or.inl ((pushoutProdSub m k n).closed γ hu)
    · right
      refine ⟨A, hAP, fun p hp => hsub p ?_⟩
      rw [mem_gridCore] at hp ⊢
      rcases hp with ⟨i, rfl⟩
      exact ⟨γ.toFun i, rfl⟩

/-- Key step: appending a bottom chain `A` (whose strictly smaller-rank predecessors are already
in `P`, and `A ∉ P` with no larger-rank chains in `P`) is a single inner-horn attachment! -/
private theorem ppStage_singleStep {m n : Nat} {k : Fin (m + 1)}
    (hk0 : 0 < k.val) (hkm : k.val < m)
    {P : List (List (Fin (m + 1) × Fin (n + 1)))}
    {A : List (Fin (m + 1) × Fin (n + 1))}
    (hA : IsPPBottom m k n A)
    (hP_bottom : ∀ A' ∈ P, IsPPBottom m k n A')
    (hP_le : ∀ A' ∈ P, ppRank k A' ≤ ppRank k A)
    (hA_notP : A ∉ P)
    (hP_lt : ∀ A', IsPPBottom m k n A' → ppRank k A' < ppRank k A → A' ∈ P) :
    IsSingleInnerHornStep (ppStage m k n P) (ppStage m k n (A :: P)) := by
  rcases hA with ⟨hA_strict, hA_out, hA_notcrit⟩
  have hex_k1 : ∃ p ∈ A, p.1.val + 1 = k.val := by
    rcases hA_out.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
    exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
  have hcomp : ∀ x ∈ A, prodLt x (critVertex k A) ∨ prodLt (critVertex k A) x :=
    critVertex_comparable hA_strict hex_k1 hA_notcrit
  let B := insertChain (@prodLt m n) (critVertex k A) A
  have hB_strict : IsStrictChain (@prodLt m n) B := isStrictChain_insertChain _ hA_strict hcomp
  have hB_nd : B.Nodup := isStrictChain_nodup prodLt_trans prodLt_irrefl hB_strict
  have hB_ne : B ≠ [] := by
    intro hnil
    have hmem : critVertex k A ∈ B := (mem_insertChain (lt := @prodLt m n) (critVertex k A) A (critVertex k A)).mpr (Or.inl rfl)
    rw [hnil] at hmem; cases hmem
  have hB_len : B.length = A.length + 1 := length_insertChain _ A
  -- Find the index `idx_c` of `critVertex k A` in `B`
  have hc_mem : critVertex k A ∈ B := (mem_insertChain _ _ _).mpr (Or.inl rfl)
  obtain ⟨idx_c, hidx_c⟩ := List.mem_iff_get.mp hc_mem
  have hB_len_sub : B.length - 1 + 1 = B.length := by omega
  let kc : Fin (B.length - 1 + 1) := ⟨idx_c.val, by omega⟩
  -- Prove `0 < kc.val` and `kc.val < B.length - 1`
  have hkc0 : 0 < kc.val := by
    rcases maxSecondAt_spec hex_k1 with ⟨_, p₀, hp₀, hp₀k, hp₀val⟩
    have hp₀B : p₀ ∈ B := (mem_insertChain _ _ _).mpr (Or.inr hp₀)
    obtain ⟨ip₀, hip₀⟩ := List.mem_iff_get.mp hp₀B
    have hlt_p : prodLt p₀ (critVertex k A) := by
      refine ⟨by simp [critVertex]; omega, ?_, fun h => hA_notcrit (h ▸ hp₀)⟩
      rw [critVertex_snd hex_k1, ← hp₀val]
    apply Classical.byContradiction; intro hle
    dsimp only [kc] at hle
    have h0 : idx_c.val = 0 := by omega
    by_cases heq : ip₀.val = idx_c.val
    · have : p₀ = critVertex k A := by rw [← hip₀, ← hidx_c]; congr 1; exact Fin.ext heq
      exact hlt_p.2.2 this
    · have hgt : idx_c.val < ip₀.val := by omega
      have hbad := isStrictChain_get_lt prodLt_trans hB_strict hgt
      rw [hidx_c, hip₀] at hbad
      exact prodLt_irrefl _ (prodLt_trans hlt_p hbad)
  have hkc_lt : kc.val < B.length - 1 := by
    rcases hA_out.1 ⟨m, Nat.lt_succ_self m⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨pm, hpm, hpm1⟩
    have hpmB : pm ∈ B := (mem_insertChain _ _ _).mpr (Or.inr hpm)
    obtain ⟨ipm, hipm⟩ := List.mem_iff_get.mp hpmB
    have hlt_m : prodLt (critVertex k A) pm := by
      have hcm := hcomp pm hpm
      rcases hcm with hbad | hok
      · have hle1 : pm.1.val ≤ (critVertex k A).1.val := hbad.1
        simp only [critVertex] at hle1; rw [hpm1] at hle1; dsimp only at hle1; omega
      · exact hok
    apply Classical.byContradiction; intro hge
    dsimp only [kc] at hge
    have hidx_lt := idx_c.isLt
    have hlast : idx_c.val = B.length - 1 := by omega
    by_cases heq : ipm.val = idx_c.val
    · have : pm = critVertex k A := by rw [← hipm, ← hidx_c]; congr 1; exact Fin.ext heq
      exact hlt_m.2.2 this.symm
    · have hipm_lt := ipm.isLt
      have hlt : ipm.val < idx_c.val := by omega
      have hbad := isStrictChain_get_lt prodLt_trans hB_strict hlt
      rw [hipm, hidx_c] at hbad
      exact prodLt_irrefl _ (prodLt_trans hlt_m hbad)
  let σ := chainToGridSimplex B hB_strict hB_ne
  refine ⟨B.length - 1, kc, hkc0, hkc_lt, σ, ?_, ?_, ?_⟩
  · -- `ppStage P` contains `map α σ` iff `α ∈ horn (B.length - 1) kc`
    intro q α
    constructor
    · intro hmem
      apply Classical.byContradiction; intro hnh
      -- `α` hits every vertex `j ≠ kc` of `B`, so `A ⊆ gridCore (map α σ)`
      have hA_sub : ∀ p ∈ A, p ∈ gridCore ((prodSSet (stdSimplex m) (stdSimplex n)).map α σ) := by
        intro p hpA
        have hpB : p ∈ B := (mem_insertChain _ _ _).mpr (Or.inr hpA)
        obtain ⟨ip, hip⟩ := List.mem_iff_get.mp hpB
        have hip_ne : (⟨ip.val, by omega⟩ : Fin (B.length - 1 + 1)) ≠ kc := by
          intro heq
          have : ip = idx_c := Fin.ext (by simpa [kc] using congrArg Fin.val heq)
          rw [this, hidx_c] at hip
          exact hA_notcrit (hip ▸ hpA)
        have hhit : ∃ i : Fin (q + 1), α.toFun i = ⟨ip.val, by omega⟩ := by
          apply Classical.byContradiction; intro hno
          exact hnh ⟨⟨ip.val, by omega⟩, hip_ne, fun i hi => hno ⟨i, hi⟩⟩
        rcases hhit with ⟨i, hi⟩
        rw [mem_gridCore]
        refine ⟨i, ?_⟩
        have hfin_eq : (⟨(α.toFun i).val, by omega⟩ : Fin B.length) = ip :=
          Fin.ext (by simpa using congrArg Fin.val hi)
        change B.get ⟨(α.toFun i).val, by omega⟩ = p
        rw [hfin_eq]; exact hip
      rcases hmem with hu | ⟨A', hA'P, hsub'⟩
      · -- Cannot be in `U` since `A ⊆ gridCore (map α σ)` and `A` is outside `U`
        have hout_x : ChainOutsideU m k n (gridCore ((prodSSet (stdSimplex m) (stdSimplex n)).map α σ)) :=
          ⟨fun a hak => let ⟨p, hp, hpa⟩ := hA_out.1 a hak; ⟨p, hA_sub p hp, hpa⟩,
           fun b => let ⟨p, hp, hpb⟩ := hA_out.2 b; ⟨p, hA_sub p hp, hpb⟩⟩
        exact (not_mem_pushoutProdSub_iff k _).mpr hout_x hu
      · -- `A ⊆ gridCore (map α σ) ⊆ B' = insert (crit A') A'`
        have hA_sub_B' : ∀ p ∈ A, p ∈ insertChain (@prodLt m n) (critVertex k A') A' :=
          fun p hp => hsub' p (hA_sub p hp)
        rcases hP_bottom A' hA'P with ⟨hA'_strict, hA'_out, hA'_notcrit⟩
        have hex'_k1 : ∃ p ∈ A', p.1.val + 1 = k.val := by
          rcases hA'_out.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
          exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
        let B' := insertChain (@prodLt m n) (critVertex k A') A'
        have hB'_strict : IsStrictChain (@prodLt m n) B' :=
          isStrictChain_insertChain _ hA'_strict (critVertex_comparable hA'_strict hex'_k1 hA'_notcrit)
        have hsublist : A.Sublist B' :=
          isStrictChain_sublist_of_subset prodLt_trans prodLt_irrefl hA_strict hB'_strict hA_sub_B'
        have hlen_le : A.length ≤ A'.length + 1 := by
          have := hsublist.length_le
          rw [length_insertChain] at this; exact this
        have hrank_le : ppRank k A' ≤ ppRank k A := hP_le A' hA'P
        have hA'_len_le : A'.length ≤ A.length := by
          unfold ppRank at hrank_le
          have hmsA : maxSecondAt k A < n + 1 := maxSecondAt_lt hex_k1
          apply Classical.byContradiction; intro hgt
          have h1 : (A.length + 1) * (n + 2) ≤ A'.length * (n + 2) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        -- Thus `A'.length = A.length` or `A'.length + 1 = A.length`
        have hA_sub_A'_or : A.length = A'.length ∨ A.length = A'.length + 1 := by omega
        rcases hA_sub_A'_or with heq_len | hgt_len
        · -- `A.length = A'.length`: if `crit A' ∉ A`, then `A ⊆ A'` with same length ⇒ `A = A'`, contradiction!
          by_cases hcr : critVertex k A' ∈ A
          · -- `crit A' ∈ A`: since `A ⊆ B'`, `maxSecondAt k A ≤ maxSecondAt k B' = maxSecondAt k A'`
            have hms_le : maxSecondAt k A ≤ maxSecondAt k A' := by
              rcases maxSecondAt_spec hex_k1 with ⟨_, pA, hpA, hpAk, hpAval⟩
              rw [← hpAval]
              have hpAB' := hA_sub_B' pA hpA
              have hmsB' := maxSecondAt_insert_critVertex A' hex'_k1
              rw [← hmsB']
              have hexB' : ∃ p ∈ B', p.1.val + 1 = k.val :=
                ⟨pA, hpAB', hpAk⟩
              exact (maxSecondAt_spec hexB').1 pA hpAB' hpAk
            have hms_eq : maxSecondAt k A = maxSecondAt k A' := by
              unfold ppRank at hrank_le
              rw [heq_len] at hrank_le
              omega
            have hcr_eq : critVertex k A = critVertex k A' := by
              simp only [critVertex, hms_eq]
            exact hA_notcrit (hcr_eq ▸ hcr)
          · have hA_sub_A' : ∀ p ∈ A, p ∈ A' := fun p hp =>
              ((mem_insertChain _ _ _).mp (hA_sub_B' p hp)).resolve_left (fun h => hcr (h ▸ hp))
            have hsubA' : A.Sublist A' :=
              isStrictChain_sublist_of_subset prodLt_trans prodLt_irrefl hA_strict hA'_strict hA_sub_A'
            have heqA : A = A' := List.Sublist.eq_of_length hsubA' heq_len
            exact hA_notP (heqA ▸ hA'P)
        · -- `A.length = A'.length + 1 = B'.length`: so `A = B'`!
          have heqAB' : A = B' := List.Sublist.eq_of_length hsublist (by rw [length_insertChain]; exact hgt_len)
          have hms_eq : maxSecondAt k A = maxSecondAt k A' := by
            rw [heqAB']; exact maxSecondAt_insert_critVertex A' hex'_k1
          have hcr_eq : critVertex k A = critVertex k A' := by simp only [critVertex, hms_eq]
          have hcr_mem : critVertex k A ∈ A := by
            rw [hcr_eq, heqAB']; exact (mem_insertChain _ _ _).mpr (Or.inl rfl)
          exact hA_notcrit hcr_mem
    · -- Conversely, if `α ∈ horn (B.length - 1) kc`, then `map α σ ∈ ppStage P`!
      rintro ⟨j, hjkc, hmiss⟩
      let v := B.get ⟨j.val, by omega⟩
      have hv_ne : v ≠ critVertex k A := by
        intro heq
        have hfin := isStrictChain_get_inj prodLt_trans prodLt_irrefl hB_strict (heq.trans hidx_c.symm)
        exact hjkc (Fin.ext (by simpa [kc] using congrArg Fin.val hfin))
      have hv_mem : v ∈ B := List.get_mem B _
      let C := eraseOne v B
      have hC_strict : IsStrictChain (@prodLt m n) C :=
        isStrictChain_sublist prodLt_trans (eraseOne_sublist v B) hB_strict
      have hC_len : C.length = A.length := by
        have hlenC : C.length + 1 = B.length := length_eraseOne_of_mem hv_mem
        omega
      have hcore_sub_C : ∀ p, p ∈ gridCore ((prodSSet (stdSimplex m) (stdSimplex n)).map α σ) → p ∈ C := by
        intro p hp
        rw [mem_gridCore] at hp
        rcases hp with ⟨i, rfl⟩
        have hmemB : B.get ⟨(α.toFun i).val, by omega⟩ ∈ B := List.get_mem B _
        have hne_v : B.get ⟨(α.toFun i).val, by omega⟩ ≠ v := by
          intro heq
          have hfin := isStrictChain_get_inj prodLt_trans prodLt_irrefl hB_strict heq
          exact hmiss i (Fin.ext (by simpa using congrArg Fin.val hfin))
        exact (mem_eraseOne_of_nodup hB_nd).mpr ⟨hmemB, hne_v⟩
      by_cases hCu : ChainOutsideU m k n C
      · -- `C` is outside `U`: either `crit C ∈ C` (smaller length) or `crit C ∉ C` (smaller `j₀`)
        have hexC : ∃ p ∈ C, p.1.val + 1 = k.val := by
          rcases hCu.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
          exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
        by_cases hcrC : critVertex k C ∈ C
        · -- `C' := eraseOne (critVertex k C) C` is a bottom chain with `C'.length = A.length - 1 < A.length`!
          let C' := eraseOne (critVertex k C) C
          have hC_nd : C.Nodup := isStrictChain_nodup prodLt_trans prodLt_irrefl hC_strict
          have hC'_strict : IsStrictChain (@prodLt m n) C' :=
            isStrictChain_sublist prodLt_trans (eraseOne_sublist _ C) hC_strict
          have hC'_len : C'.length + 1 = C.length := length_eraseOne_of_mem hcrC
          have hmsC' : maxSecondAt k C' = maxSecondAt k C := maxSecondAt_erase_critVertex hC_nd hexC
          have hcr_eq : critVertex k C' = critVertex k C := by simp only [critVertex, hmsC']
          have hC'_notcr : critVertex k C' ∉ C' := by
            rw [hcr_eq]; intro hm; exact ((mem_eraseOne_of_nodup hC_nd).mp hm).2 rfl
          have hC'_out : ChainOutsideU m k n C' := by
            constructor
            · intro a hak
              rcases hCu.1 a hak with ⟨p, hp, hpa⟩
              refine ⟨p, (mem_eraseOne_of_nodup hC_nd).mpr ⟨hp, fun h => ?_⟩, hpa⟩
              rw [h] at hpa; exact hak hpa.symm
            · intro b
              rcases hCu.2 b with ⟨p, hp, hpb⟩
              by_cases hpc : p = critVertex k C
              · -- `b = (critVertex k C).2 = maxSecondAt k C`, which is ALSO hit by `(k-1, maxSecondAt k C) ∈ C'`!
                rcases (maxSecondAt_spec hexC).2 with ⟨q, hqC, hqk, hqval⟩
                refine ⟨q, (mem_eraseOne_of_nodup hC_nd).mpr ⟨hqC, fun h => ?_⟩, ?_⟩
                · rw [h] at hqk; simp [critVertex] at hqk
                · apply Fin.ext
                  rw [hqval, ← critVertex_snd hexC, ← hpc, hpb]
              · exact ⟨p, (mem_eraseOne_of_nodup hC_nd).mpr ⟨hp, hpc⟩, hpb⟩
          have hC'_rank : ppRank k C' < ppRank k A := by
            unfold ppRank
            have hms_lt : maxSecondAt k C' < n + 1 := maxSecondAt_lt (by
              rcases hC'_out.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
              exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩)
            have hmul : (C'.length + 1) * (n + 2) ≤ A.length * (n + 2) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hmul
            omega
          have hC'_memP : C' ∈ P := hP_lt C' ⟨hC'_strict, hC'_out, hC'_notcr⟩ hC'_rank
          have hC_eq_ins : C = insertChain (@prodLt m n) (critVertex k C') C' := by
            have hexC' : ∃ p ∈ C', p.1.val + 1 = k.val := by
              rcases hC'_out.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
              exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
            have hins_strict := isStrictChain_insertChain _ hC'_strict
              (critVertex_comparable hC'_strict hexC' hC'_notcr)
            apply isStrictChain_eq_of_subset prodLt_trans prodLt_irrefl hC_strict hins_strict
            intro x
            rw [mem_insertChain, hcr_eq, mem_eraseOne_of_nodup hC_nd]
            constructor
            · intro hx; by_cases hxc : x = critVertex k C
              · exact Or.inl hxc
              · exact Or.inr ⟨hx, hxc⟩
            · rintro (rfl | ⟨hx, _⟩)
              · exact hcrC
              · exact hx
          right
          refine ⟨C', hC'_memP, fun p hp => ?_⟩
          rw [← hC_eq_ins]
          exact hcore_sub_C p hp
        · -- `critVertex k C ∉ C`: since `critVertex k A ∈ C`, we MUST have `maxSecondAt k C < maxSecondAt k A`!
          have hcrA_in_C : critVertex k A ∈ C := (mem_eraseOne_of_nodup hB_nd).mpr ⟨hc_mem, hv_ne.symm⟩
          have hms_le : maxSecondAt k C ≤ maxSecondAt k A := by
            rw [← maxSecondAt_insert_critVertex A hex_k1]
            rcases (maxSecondAt_spec hexC).2 with ⟨p, hpC, hpk, hpval⟩
            rw [← hpval]
            have hpB := ((mem_eraseOne_of_nodup hB_nd).mp hpC).1
            have hexB : ∃ q ∈ B, q.1.val + 1 = k.val := ⟨p, hpB, hpk⟩
            exact (maxSecondAt_spec hexB).1 p hpB hpk
          have hms_lt : maxSecondAt k C < maxSecondAt k A := by
            apply Classical.byContradiction; intro hge
            have heq : maxSecondAt k C = maxSecondAt k A := by omega
            have : critVertex k C = critVertex k A := by simp only [critVertex, heq]
            exact hcrC (this ▸ hcrA_in_C)
          have hC_rank : ppRank k C < ppRank k A := by
            unfold ppRank; rw [hC_len]; omega
          have hC_memP : C ∈ P := hP_lt C ⟨hC_strict, hCu, hcrC⟩ hC_rank
          right
          refine ⟨C, hC_memP, fun p hp => (mem_insertChain _ _ _).mpr (Or.inr (hcore_sub_C p hp))⟩
      · -- `C` is NOT outside `U`, so `gridCore (map α σ)` is also NOT outside `U`, hence in `U`!
        left
        apply Classical.byContradiction; intro hnotu
        have hout_x := (not_mem_pushoutProdSub_iff k _).mp hnotu
        apply hCu
        exact ⟨fun a hak => let ⟨p, hp, hpa⟩ := hout_x.1 a hak; ⟨p, hcore_sub_C p hp, hpa⟩,
               fun b => let ⟨p, hp, hpb⟩ := hout_x.2 b; ⟨p, hcore_sub_C p hp, hpb⟩⟩
  · -- Uniqueness of `α`
    intro q α β _ _ heq
    exact chainToGridSimplex_map_inj hB_strict hB_ne heq
  · -- Membership characterization of `ppStage (A :: P)`
    intro q x
    simp only [ppStage, List.mem_cons]
    constructor
    · rintro (hu | ⟨A', rfl | hA'P, hsub⟩)
      · exact Or.inl (Or.inl hu)
      · exact Or.inr ((gridCore_factor_iff hB_strict hB_ne).mpr hsub)
      · exact Or.inl (Or.inr ⟨A', hA'P, hsub⟩)
    · rintro ((hu | ⟨A', hA'P, hsub⟩) | ⟨α, rfl⟩)
      · exact Or.inl hu
      · exact Or.inr ⟨A', Or.inr hA'P, hsub⟩
      · exact Or.inr ⟨A, Or.inl rfl, (gridCore_factor_iff hB_strict hB_ne).mp ⟨α, rfl⟩⟩

private theorem ppBottomsOrdered_nodup (m : Nat) (k : Fin (m + 1)) (n : Nat) :
    (ppBottomsOrdered m k n).Nodup := by
  have hsub_nd : ∀ {α : Type} {l : List α}, l.Nodup → (allSublists l).Nodup := by
    intro α l hl
    induction l with
    | nil => simp [allSublists]
    | cons a t ih =>
      have ⟨ha, ht⟩ := List.nodup_cons.mp hl
      simp only [allSublists]
      apply List.nodup_append.mpr
      refine ⟨ih ht, List.Pairwise.map (a :: ·) (fun _ _ hne heq => hne (List.cons.inj heq).2) (ih ht), ?_⟩
      intro x hx y hy heq
      subst heq
      simp only [List.mem_map] at hy
      rcases hy with ⟨z, _, rfl⟩
      have ha_in : a ∈ a :: z := List.Mem.head _
      have hsub_t : ∀ {u v : List α}, u ∈ allSublists v → ∀ w ∈ u, w ∈ v := by
        intro u v huv
        induction v generalizing u with
        | nil =>
          simp only [allSublists, List.mem_singleton] at huv
          subst huv; intro _ hw; cases hw
        | cons b bs ihb =>
          simp only [allSublists, List.mem_append, List.mem_map] at huv
          rcases huv with h1 | ⟨u', hu', rfl⟩
          · intro w hw; exact List.Mem.tail b (ihb h1 w hw)
          · intro w hw
            cases hw with
            | head => exact List.Mem.head _
            | tail _ hw' => exact List.Mem.tail b (ihb hu' w hw')
      exact ha (hsub_t hx a ha_in)
  have hgrid_nd : (allGridPairs m n).Nodup :=
    isStrictChain_nodup lexLt_trans lexLt_irrefl (isStrictChain_allGridPairs m n)
  let allB := (allSublists (allGridPairs m n)).filter fun A =>
    decStrictGrid A && decide (ChainOutsideU m k n A) && decide (critVertex k A ∉ A)
  have hallB_nd : allB.Nodup := (hsub_nd hgrid_nd).filter _
  -- Disjoint buckets by `ppRank k A = r`
  have hflat : ∀ (rs : List Nat), rs.Nodup →
      (rs.flatMap fun r => allB.filter fun A => decide (ppRank k A = r)).Nodup := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r rs' ih =>
      have ⟨hr, hrs'⟩ := List.nodup_cons.mp hrs
      simp only [List.flatMap_cons]
      apply List.nodup_append.mpr
      refine ⟨hallB_nd.filter _, ih hrs', ?_⟩
      intro x hx y hy heq
      subst heq
      simp only [List.mem_filter, decide_eq_true_eq] at hx
      simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hy
      rcases hy with ⟨r', hr', _, hr'eq⟩
      exact hr (hx.2.symm.trans hr'eq ▸ hr')
  exact hflat (List.range ((m + n + 3) * (n + 2))) List.nodup_range

private theorem ppBottomsOrdered_sorted (m : Nat) (k : Fin (m + 1)) (n : Nat) :
    ∀ {L₁ L₂ : List (List (Fin (m + 1) × Fin (n + 1)))} {A : List (Fin (m + 1) × Fin (n + 1))},
      ppBottomsOrdered m k n = L₁ ++ A :: L₂ →
      (∀ A' ∈ L₁, ppRank k A' ≤ ppRank k A) ∧
      (∀ A' ∈ L₂, ppRank k A ≤ ppRank k A') := by
  -- Prove monotonicity of `ppRank k` along `ppBottomsOrdered` directly from `List.range`
  have hmono : ∀ (M : Nat) (allB : List (List (Fin (m + 1) × Fin (n + 1)))),
      (List.range M).flatMap (fun r => allB.filter fun A => decide (ppRank k A = r)) |>.Pairwise
        (fun A₁ A₂ => ppRank k A₁ ≤ ppRank k A₂) := by
    intro M allB
    induction M with
    | zero => simp
    | succ M ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      apply List.pairwise_append.mpr
      refine ⟨ih, ?_, ?_⟩
      · apply List.pairwise_iff_getElem.mpr
        intro i j hi hj _
        have h1 := (List.mem_filter.mp (List.getElem_mem hi)).2
        have h2 := (List.mem_filter.mp (List.getElem_mem hj)).2
        simp only [decide_eq_true_eq] at h1 h2
        omega
      · intro x hx y hy
        simp only [List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq] at hx hy
        rcases hx with ⟨r, hr, _, hrx⟩
        omega
  intro L₁ L₂ A heq
  have hpw := hmono ((m + n + 3) * (n + 2))
    ((allSublists (allGridPairs m n)).filter fun A =>
      decStrictGrid A && decide (ChainOutsideU m k n A) && decide (critVertex k A ∉ A))
  change List.Pairwise (fun A₁ A₂ => ppRank k A₁ ≤ ppRank k A₂) (ppBottomsOrdered m k n) at hpw
  rw [heq, List.pairwise_append] at hpw
  refine ⟨fun A' hA' => hpw.2.2 A' hA' A (List.Mem.head _),
          fun A' hA' => (List.pairwise_cons.mp hpw.2.1).1 A' hA'⟩

/-- **Joyal's Pushout-Product Theorem**: `(Λ^m_k ↪ Δ^m) □ (∂Δ^n ↪ Δ^n)` admits a finite
inner-horn filtration to `Δ^m × Δ^n` for all `0 < k < m` and `n : Nat`. -/
private theorem innerHornFiltration_pushoutProduct (m : Nat) (k : Fin (m + 1))
    (hk0 : 0 < k.val) (hkm : k.val < m) (n : Nat) :
    InnerHornFiltration (pushoutProdSub m k n)
      (SubSSet.top (prodSSet (stdSimplex m) (stdSimplex n))) := by
  let L := ppBottomsOrdered m k n
  -- Build filtration along `L` from `[]` to `L.reverse`
  have hwalk : ∀ (P R : List (List (Fin (m + 1) × Fin (n + 1)))),
      L = P.reverse ++ R →
      InnerHornFiltration (ppStage m k n P) (ppStage m k n (R.reverse ++ P)) := by
    intro P R
    induction R generalizing P with
    | nil =>
      intro _
      simp only [List.reverse_nil, List.nil_append]
      exact InnerHornFiltration.refl _
    | cons A R' ih =>
      intro hsplit
      have hnd : L.Nodup := ppBottomsOrdered_nodup m k n
      have hsort := ppBottomsOrdered_sorted m k n hsplit
      have hA_mem : A ∈ L := by rw [hsplit]; simp
      have hA_bot : IsPPBottom m k n A := (mem_ppBottomsOrdered_iff hk0 A).mp (by exact hA_mem)
      have hP_bot : ∀ A' ∈ P, IsPPBottom m k n A' := fun A' hA' =>
        (mem_ppBottomsOrdered_iff hk0 A').mp (show A' ∈ L by rw [hsplit]; simp [hA'])
      have hP_le : ∀ A' ∈ P, ppRank k A' ≤ ppRank k A := fun A' hA' =>
        hsort.1 A' (List.mem_reverse.mpr hA')
      have hA_notP : A ∉ P := by
        intro hAP
        rw [hsplit, List.nodup_append] at hnd
        exact hnd.2.2 A (List.mem_reverse.mpr hAP) A (List.Mem.head _) rfl
      have hP_lt : ∀ A', IsPPBottom m k n A' → ppRank k A' < ppRank k A → A' ∈ P := by
        intro A' hA' hlt
        have hmemL : A' ∈ L := (mem_ppBottomsOrdered_iff hk0 A').mpr hA'
        change A' ∈ L at hmemL
        rw [hsplit, List.mem_append, List.mem_cons] at hmemL
        rcases hmemL with h1 | rfl | h2
        · exact List.mem_reverse.mp h1
        · exact (Nat.lt_irrefl _ hlt).elim
        · have := hsort.2 A' h2; omega
      have hstep := ppStage_singleStep hk0 hkm hA_bot hP_bot hP_le hA_notP hP_lt
      have hnext := ih (A :: P) (by rw [hsplit]; simp [List.append_assoc])
      have heq_list : (A :: R').reverse ++ P = R'.reverse ++ (A :: P) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [heq_list]
      exact filtration_trans
        (InnerHornFiltration.step (InnerHornFiltration.refl _) hstep) hnext
  have hfull := hwalk [] L (by simp)
  have hbase : ppStage m k n [] = pushoutProdSub m k n := by
    apply SubSSet.ext; intro q x; simp [ppStage]
  have htop : ppStage m k n (L.reverse ++ []) =
      SubSSet.top (prodSSet (stdSimplex m) (stdSimplex n)) := by
    apply SubSSet.ext
    intro q x
    simp only [ppStage, SubSSet.top, iff_true, List.append_nil, List.mem_reverse]
    by_cases hu : (pushoutProdSub m k n).mem x
    · exact Or.inl hu
    · right
      have hout := (not_mem_pushoutProdSub_iff k x).mp hu
      have hstrict := isStrictChain_gridCore x
      have hnd := isStrictChain_nodup prodLt_trans prodLt_irrefl hstrict
      by_cases hcr : critVertex k (gridCore x) ∈ gridCore x
      · let A := eraseOne (critVertex k (gridCore x)) (gridCore x)
        have hex : ∃ p ∈ gridCore x, p.1.val + 1 = k.val := by
          rcases hout.1 ⟨k.val - 1, by have := k.isLt; omega⟩ (fun h => by have := congrArg Fin.val h; dsimp only at this; omega) with ⟨p, hp, hp1⟩
          exact ⟨p, hp, by rw [hp1]; dsimp only; omega⟩
        have hA_strict := isStrictChain_sublist prodLt_trans (eraseOne_sublist (critVertex k (gridCore x)) (gridCore x)) hstrict
        have hmsA := maxSecondAt_erase_critVertex hnd hex
        have hcrA_eq : critVertex k A = critVertex k (gridCore x) := Prod.ext rfl (Fin.ext (by dsimp only [critVertex]; rw [hmsA]))
        have hA_notcr : critVertex k A ∉ A := by
          rw [hcrA_eq]; intro hm; exact ((mem_eraseOne_of_nodup hnd).mp hm).2 rfl
        have hA_out : ChainOutsideU m k n A := by
          constructor
          · intro a hak
            rcases hout.1 a hak with ⟨p, hp, hpa⟩
            refine ⟨p, (mem_eraseOne_of_nodup hnd).mpr ⟨hp, fun h => ?_⟩, hpa⟩
            rw [h] at hpa; exact hak hpa.symm
          · intro b
            rcases hout.2 b with ⟨p, hp, hpb⟩
            by_cases hpc : p = critVertex k (gridCore x)
            · rcases (maxSecondAt_spec hex).2 with ⟨q', hq', hqk, hqval⟩
              refine ⟨q', (mem_eraseOne_of_nodup hnd).mpr ⟨hq', fun h => ?_⟩, ?_⟩
              · rw [h] at hqk; simp [critVertex] at hqk
              · apply Fin.ext; rw [hqval, ← critVertex_snd hex, ← hpc, hpb]
            · exact ⟨p, (mem_eraseOne_of_nodup hnd).mpr ⟨hp, hpc⟩, hpb⟩
        refine ⟨A, (mem_ppBottomsOrdered_iff hk0 A).mpr ⟨hA_strict, hA_out, hA_notcr⟩, fun p hp => ?_⟩
        rw [mem_insertChain, hcrA_eq, mem_eraseOne_of_nodup hnd]
        by_cases hpc : p = critVertex k (gridCore x)
        · exact Or.inl hpc
        · exact Or.inr ⟨hp, hpc⟩
      · refine ⟨gridCore x, (mem_ppBottomsOrdered_iff hk0 _).mpr ⟨hstrict, hout, hcr⟩,
          fun p hp => (mem_insertChain _ _ _).mpr (Or.inr hp)⟩
  rw [hbase, htop] at hfull
  exact hfull

end PushoutProduct

/-! ### Section 3: Part (1) — `IsInnerAnodyne i → IsJoyalEquiv i` via `eval01 : Q^J → Q × Q` -/

section InnerAnodyneToJoyalEquiv

/-- Internal hom simplicial set `Q^K` (`n`-simplices are maps `Δⁿ × K → Q`). -/
private def expSSet (K Q : SSet) : SSet where
  obj := fun n => SSetHom (prodSSet (stdSimplex n) K) Q
  map := fun {m n} α f =>
    { toFun := fun p => f.toFun (α.comp p.1, p.2)
      naturality := fun γ p => by
        have := f.naturality γ (α.comp p.1, p.2)
        exact this }
  map_id := fun f => by
    apply SSetHom.ext; intro r p; rfl
  map_comp := fun _ _ _ => rfl

/-- Evaluation map `eval01 : Q^J → Q × Q` at the two endpoints `false, true` of `J = N(I)`. -/
private theorem terminalHom_eq {A : SSet} (f g : SSetHom A (stdSimplex 0)) : f = g := by
  apply SSetHom.ext; intro _ x; apply MonoMap.ext; intro i
  exact Fin.ext (by have h1 := ((f.toFun x).toFun i).isLt; have h2 := ((g.toFun x).toFun i).isLt; omega)

private def eval01 (Q : SSet) : SSetHom (expSSet walkingIso Q) (prodSSet Q Q) where
  toFun := fun {n} f =>
    (f.toFun (MonoMap.id n, constWalkingIso false n),
     f.toFun (MonoMap.id n, constWalkingIso true n))
  naturality := fun {m n} α f => by
    apply Prod.ext
    · dsimp only [expSSet, prodSSet]
      have h := f.naturality α (MonoMap.id n, constWalkingIso false n)
      rw [← h]; congr 1
    · dsimp only [expSSet, prodSSet]
      have h := f.naturality α (MonoMap.id n, constWalkingIso true n)
      rw [← h]; congr 1

/-- Number of adjacent value changes in a boolean sequence `Fin (q + 1) → Bool`. -/
private def numChangesPrefix {q : Nat} (w : Fin (q + 1) → Bool) : (i : Nat) → i ≤ q → Nat
  | 0, _ => 0
  | i + 1, hi =>
    numChangesPrefix w i (Nat.le_of_succ_le hi) +
      if w ⟨i, by omega⟩ = w ⟨i + 1, by omega⟩ then 0 else 1

private def numChanges {q : Nat} (w : walkingIso.obj q) : Nat :=
  numChangesPrefix w.obj q (Nat.le_refl q)

private theorem numChangesPrefix_mono {q : Nat} (w : Fin (q + 1) → Bool) :
    ∀ {i j : Nat} (hi : i ≤ q) (hj : j ≤ q), i ≤ j →
      numChangesPrefix w i hi ≤ numChangesPrefix w j hj
  | i, 0, hi, _, hij => by
    have : i = 0 := by omega
    subst this; exact Nat.le_refl 0
  | i, j + 1, hi, hj, hij => by
    by_cases heq : i = j + 1
    · subst heq; exact Nat.le_refl _
    · have hle : i ≤ j := by omega
      exact Nat.le_trans (numChangesPrefix_mono w hi (Nat.le_of_succ_le hj) hle)
        (Nat.le_add_right _ _)

private theorem numChangesPrefix_eq_of_const {q : Nat} (w : Fin (q + 1) → Bool)
    {i j : Nat} (hi : i ≤ q) (hj : j ≤ q) (hij : i ≤ j)
    (heq : numChangesPrefix w i hi = numChangesPrefix w j hj) :
    w ⟨i, by omega⟩ = w ⟨j, by omega⟩ := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ j ih =>
    by_cases hij' : i = j + 1
    · subst hij'; rfl
    · have hle : i ≤ j := by omega
      have hm := numChangesPrefix_mono w hi (Nat.le_of_succ_le hj) hle
      simp only [numChangesPrefix] at heq
      have hstep : (if w ⟨j, by omega⟩ = w ⟨j + 1, by omega⟩ then 0 else 1) = 0 := by omega
      have hw : w ⟨j, by omega⟩ = w ⟨j + 1, by omega⟩ := by
        apply Classical.byContradiction; intro hne; rw [if_neg hne] at hstep; omega
      have heq' : numChangesPrefix w i hi = numChangesPrefix w j (Nat.le_of_succ_le hj) := by omega
      exact (ih (Nat.le_of_succ_le hj) hle heq').trans hw

private theorem numChangesPrefix_parity {q : Nat} (w : Fin (q + 1) → Bool) :
    ∀ (i : Nat) (hi : i ≤ q),
      w ⟨i, by omega⟩ = if numChangesPrefix w i hi % 2 = 0 then w ⟨0, Nat.zero_lt_succ q⟩ else !(w ⟨0, Nat.zero_lt_succ q⟩)
  | 0, _ => by simp [numChangesPrefix]
  | i + 1, hi => by
    have ih := numChangesPrefix_parity w i (Nat.le_of_succ_le hi)
    simp only [numChangesPrefix]
    split
    · next h =>
      rw [← h, ih]
      simp only [Nat.add_zero]
    · next h =>
      cases hw0 : w ⟨0, Nat.zero_lt_succ q⟩ <;> cases hwi : w ⟨i, by omega⟩ <;>
        cases hwi1 : w ⟨i + 1, by omega⟩
      all_goals
        rw [hw0, hwi] at ih
        rw [hwi, hwi1] at h
        try exact (h rfl).elim
        try (by_cases hp : numChangesPrefix w i (Nat.le_of_succ_le hi) % 2 = 0
             · have h1 : (numChangesPrefix w i (Nat.le_of_succ_le hi) + 1) % 2 ≠ 0 := by omega
               simp [hp, h1] at ih ⊢
             · have h1 : (numChangesPrefix w i (Nat.le_of_succ_le hi) + 1) % 2 = 0 := by omega
               simp [hp, h1] at ih ⊢)

private theorem numChanges_comp_le {p q : Nat} (α : MonoMap p q) (w : walkingIso.obj q) :
    numChanges (walkingIso.map α w) ≤ numChanges w := by
  suffices ∀ (i : Nat) (hi : i ≤ p),
      numChangesPrefix (fun r => w.obj (α.toFun r)) i hi ≤
        numChangesPrefix w.obj (α.toFun ⟨i, by omega⟩).val (Nat.le_of_lt_succ (α.toFun ⟨i, by omega⟩).isLt) by
    exact Nat.le_trans (this p (Nat.le_refl p))
      (numChangesPrefix_mono w.obj _ (Nat.le_refl q) (Nat.le_of_lt_succ (α.toFun ⟨p, Nat.lt_succ_self p⟩).isLt))
  intro i
  induction i with
  | zero => intro _; exact Nat.zero_le _
  | succ i ih =>
    intro hi
    have hle : (α.toFun ⟨i, by omega⟩).val ≤ (α.toFun ⟨i + 1, by omega⟩).val :=
      α.monotone (show (⟨i, by omega⟩ : Fin (p + 1)) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ i)
    have hstep := ih (Nat.le_of_succ_le hi)
    simp only [numChangesPrefix]
    split
    · next heq =>
      rw [Nat.add_zero]
      exact Nat.le_trans hstep (numChangesPrefix_mono w.obj _ _ hle)
    · next hne =>
      have hlt : numChangesPrefix w.obj (α.toFun ⟨i, by omega⟩).val
            (Nat.le_of_lt_succ (α.toFun ⟨i, by omega⟩).isLt) <
          numChangesPrefix w.obj (α.toFun ⟨i + 1, by omega⟩).val
            (Nat.le_of_lt_succ (α.toFun ⟨i + 1, by omega⟩).isLt) := by
        have hm := numChangesPrefix_mono w.obj
          (Nat.le_of_lt_succ (α.toFun ⟨i, by omega⟩).isLt)
          (Nat.le_of_lt_succ (α.toFun ⟨i + 1, by omega⟩).isLt) hle
        apply Classical.byContradiction; intro hnot
        have heq_nc : numChangesPrefix w.obj (α.toFun ⟨i, by omega⟩).val
              (Nat.le_of_lt_succ (α.toFun ⟨i, by omega⟩).isLt) =
            numChangesPrefix w.obj (α.toFun ⟨i + 1, by omega⟩).val
              (Nat.le_of_lt_succ (α.toFun ⟨i + 1, by omega⟩).isLt) := by omega
        exact hne (numChangesPrefix_eq_of_const w.obj _ _ hle heq_nc)
      omega

/-- Alternating non-degenerate `r`-simplex of `walkingIso` starting at `b : Bool`. -/
private def altWalkingIso (b : Bool) (r : Nat) : walkingIso.obj r where
  obj := fun i => if i.val % 2 = 0 then b else !b
  hom := fun _ => PUnit.unit
  hom_id := fun _ => rfl
  hom_comp := fun _ _ => rfl

/-- The `r`-skeleton `sk_r(J) ⊆ J = walkingIso`. -/
private def skWalkingIso (r : Nat) : SubSSet walkingIso where
  mem := fun w => numChanges w ≤ r
  closed := fun {_ _} α {w} hw => Nat.le_trans (numChanges_comp_le α w) hw

private theorem walkingIso_ext {q : Nat} {w₁ w₂ : walkingIso.obj q}
    (h : ∀ i, w₁.obj i = w₂.obj i) : w₁ = w₂ := by
  apply NerveSimplex.ext (funext h)
  intro i j hij
  cases w₁; cases w₂
  have ho : _ = _ := funext h
  cases ho
  exact heq_of_eq rfl

private theorem factor_through_alt {q r : Nat} (w : walkingIso.obj q) (h : numChanges w = r) :
    ∃ β : MonoMap q r,
      w = walkingIso.map β (altWalkingIso (w.obj ⟨0, Nat.zero_lt_succ q⟩) r) ∧
      (∀ j : Fin (r + 1), ∃ i : Fin (q + 1), β.toFun i = j) := by
  let βFun : Fin (q + 1) → Fin (r + 1) := fun i =>
    ⟨numChangesPrefix w.obj i.val (Nat.le_of_lt_succ i.isLt), by
      have hm := numChangesPrefix_mono w.obj (Nat.le_of_lt_succ i.isLt) (Nat.le_refl q)
        (Nat.le_of_lt_succ i.isLt)
      change numChangesPrefix w.obj i.val _ < r + 1
      have : numChangesPrefix w.obj q (Nat.le_refl q) = r := h
      omega⟩
  let β : MonoMap q r :=
    { toFun := βFun
      monotone := fun hij => numChangesPrefix_mono w.obj _ _ hij }
  refine ⟨β, ?_, ?_⟩
  · apply walkingIso_ext
    intro i
    exact numChangesPrefix_parity w.obj i.val (Nat.le_of_lt_succ i.isLt)
  · intro j
    -- By discrete intermediate value theorem: `numChangesPrefix` starts at `0`, ends at `r`, steps by `0` or `1`
    suffices ∀ (k : Nat) (hk : k ≤ q) (v : Nat), v ≤ numChangesPrefix w.obj k hk →
        ∃ i : Fin (q + 1), (βFun i).val = v by
      rcases this q (Nat.le_refl q) j.val (by change j.val ≤ numChanges w; omega) with ⟨i, hi⟩
      exact ⟨i, Fin.ext hi⟩
    intro k
    induction k with
    | zero =>
      intro hk v hv
      have hv0 : v = 0 := by simp [numChangesPrefix] at hv; omega
      exact ⟨⟨0, Nat.zero_lt_succ q⟩, by simp [βFun, numChangesPrefix, hv0]⟩
    | succ k ih =>
      intro hk v hv
      by_cases hle : v ≤ numChangesPrefix w.obj k (Nat.le_of_succ_le hk)
      · exact ih (Nat.le_of_succ_le hk) v hle
      · have heq : v = numChangesPrefix w.obj (k + 1) hk := by
          dsimp only [numChangesPrefix] at hv ⊢
          split at hv
          · next h => rw [if_pos h]; omega
          · next h => rw [if_neg h]; omega
        exact ⟨⟨k + 1, by omega⟩, by simp [βFun, heq]⟩

private theorem alt_map_eq_imp_eq {q r : Nat} {b : Bool} {β₁ β₂ : MonoMap q r}
    (hsurj1 : ∀ j : Fin (r + 1), ∃ i, β₁.toFun i = j)
    (hsurj2 : ∀ j : Fin (r + 1), ∃ i, β₂.toFun i = j)
    (heq : walkingIso.map β₁ (altWalkingIso b r) = walkingIso.map β₂ (altWalkingIso b r)) :
    β₁ = β₂ := by
  have hnc_alt : ∀ (β : MonoMap q r), (∀ j : Fin (r + 1), ∃ i, β.toFun i = j) →
      ∀ (i : Nat) (hi : i ≤ q),
        numChangesPrefix (walkingIso.map β (altWalkingIso b r)).obj i hi = (β.toFun ⟨i, by omega⟩).val := by
    intro β hsurj i
    induction i with
    | zero =>
      intro hi
      have h0 : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val = 0 := by
        rcases hsurj ⟨0, Nat.zero_lt_succ r⟩ with ⟨i₀, hi₀⟩
        have hm : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val ≤ (β.toFun i₀).val := β.monotone (show (⟨0, Nat.zero_lt_succ q⟩ : Fin (q + 1)) ≤ i₀ from Nat.zero_le i₀.val)
        rw [hi₀] at hm; dsimp only at hm; omega
      simp only [numChangesPrefix]; exact h0.symm
    | succ i ih =>
      intro hi
      have hprev := ih (Nat.le_of_succ_le hi)
      have hstep_le : (β.toFun ⟨i + 1, by omega⟩).val ≤ (β.toFun ⟨i, by omega⟩).val + 1 := by
        apply Classical.byContradiction; intro hgt
        have hmid_lt : (β.toFun ⟨i, by omega⟩).val + 1 < r + 1 := by
          have := (β.toFun ⟨i + 1, by omega⟩).isLt; omega
        rcases hsurj ⟨(β.toFun ⟨i, by omega⟩).val + 1, hmid_lt⟩ with ⟨j, hj⟩
        by_cases hji : j.val ≤ i
        · have hm : (β.toFun j).val ≤ (β.toFun ⟨i, by omega⟩).val := β.monotone (show j ≤ ⟨i, by omega⟩ from hji); rw [hj] at hm; dsimp only at hm; omega
        · have hle_j : i + 1 ≤ j.val := by omega
          have hm : (β.toFun ⟨i + 1, by omega⟩).val ≤ (β.toFun j).val := β.monotone (show (⟨i + 1, by omega⟩ : Fin (q + 1)) ≤ j from hle_j)
          rw [hj] at hm; dsimp only at hm; omega
      have hmono : (β.toFun ⟨i, by omega⟩).val ≤ (β.toFun ⟨i + 1, by omega⟩).val :=
        β.monotone (show (⟨i, by omega⟩ : Fin (q + 1)) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ i)
      simp only [numChangesPrefix, hprev]
      by_cases heq_β : (β.toFun ⟨i, by omega⟩).val = (β.toFun ⟨i + 1, by omega⟩).val
      · have hval : (walkingIso.map β (altWalkingIso b r)).obj ⟨i, by omega⟩ =
            (walkingIso.map β (altWalkingIso b r)).obj ⟨i + 1, by omega⟩ := by
          simp [walkingIso, nerve, altWalkingIso, heq_β]
        split
        · omega
        · next h => exact (h hval).elim
      · have hsucc : (β.toFun ⟨i + 1, by omega⟩).val = (β.toFun ⟨i, by omega⟩).val + 1 := by omega
        have hne_val : (walkingIso.map β (altWalkingIso b r)).obj ⟨i, by omega⟩ ≠
            (walkingIso.map β (altWalkingIso b r)).obj ⟨i + 1, by omega⟩ := by
          intro hcontra
          change (if (β.toFun ⟨i, by omega⟩).val % 2 = 0 then b else !b) =
                 (if (β.toFun ⟨i + 1, by omega⟩).val % 2 = 0 then b else !b) at hcontra
          rw [hsucc] at hcontra
          by_cases hp : (β.toFun ⟨i, by omega⟩).val % 2 = 0
          · have h1 : ((β.toFun ⟨i, by omega⟩).val + 1) % 2 ≠ 0 := by omega
            rw [if_pos hp, if_neg h1] at hcontra; cases b <;> cases hcontra
          · have h1 : ((β.toFun ⟨i, by omega⟩).val + 1) % 2 = 0 := by omega
            rw [if_neg hp, if_pos h1] at hcontra; cases b <;> cases hcontra
        split
        · next h => exact (hne_val h).elim
        · omega
  apply MonoMap.ext
  intro i
  apply Fin.ext
  rw [← hnc_alt β₁ hsurj1 i.val (Nat.le_of_lt_succ i.isLt),
      ← hnc_alt β₂ hsurj2 i.val (Nat.le_of_lt_succ i.isLt), heq]

/-- Extend a map on `Δ^m × sk_r(J)` (agreeing with `f` on `Λ^m_k × J`) to `Δ^m × sk_{r+1}(J)`
by attaching the two non-degenerate `(r+1)`-simplices `alt false (r+1)` and `alt true (r+1)`
via Joyal's Pushout-Product Theorem. -/
private theorem extend_skWalkingIso {Q : SSet} (hQ : IsQuasicat Q)
    {m : Nat} {k : Fin (m + 1)} (hk0 : 0 < k.val) (hkm : k.val < m)
    (f : SSetHom (prodSSet (horn m k).toSSet walkingIso) Q)
    (r : Nat)
    (Hr : SSetHom (prodSSet (stdSimplex m) (skWalkingIso r).toSSet) Q)
    (hHr_f : ∀ {q : Nat} (α : (horn m k).toSSet.obj q) (w : (skWalkingIso r).toSSet.obj q),
      Hr.toFun (α.1, w) = f.toFun (α, w.1)) :
    ∃ Hr1 : SSetHom (prodSSet (stdSimplex m) (skWalkingIso (r + 1)).toSSet) Q,
      (∀ {q : Nat} (α : (stdSimplex m).obj q) (w : (skWalkingIso r).toSSet.obj q),
        Hr1.toFun (α, ⟨w.1, Nat.le_succ_of_le w.2⟩) = Hr.toFun (α, w)) ∧
      (∀ {q : Nat} (α : (horn m k).toSSet.obj q) (w : (skWalkingIso (r + 1)).toSSet.obj q),
        Hr1.toFun (α.1, w) = f.toFun (α, w.1)) := by
  -- For each `b : Bool`, lift `pushoutProdSub m k (r + 1) → Q` to `Δ^m × Δ^(r+1) → Q`
  have hlift_b : ∀ b : Bool,
      ∃ Hb : SSetHom (prodSSet (stdSimplex m) (stdSimplex (r + 1))) Q,
        (∀ {q : Nat} (α : (horn m k).toSSet.obj q) (β : (stdSimplex (r + 1)).obj q),
          Hb.toFun (α.1, β) = f.toFun (α, walkingIso.map β (altWalkingIso b (r + 1)))) ∧
        (∀ {q : Nat} (α : (stdSimplex m).obj q) (β : (stdSimplex (r + 1)).obj q)
          (hbd : ∃ j : Fin (r + 2), ∀ i, β.toFun i ≠ j),
          ∀ (hw : (skWalkingIso r).mem (walkingIso.map β (altWalkingIso b (r + 1)))),
            Hb.toFun (α, β) = Hr.toFun (α, ⟨walkingIso.map β (altWalkingIso b (r + 1)), hw⟩)) := by
    intro b
    have hbd_le : ∀ {q : Nat} (β : MonoMap q (r + 1)),
        (∃ j : Fin (r + 2), ∀ i, β.toFun i ≠ j) →
        numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ r := by
      intro q β ⟨j, hj⟩
      -- Since `β` misses `j`, `β` factors through `Fin (r + 1)` via a monotone map `β' : MonoMap q r`?
      -- Even simpler: `numChangesPrefix` of `alt ∘ β` only increments when `β(i) < β(i+1)`, and there are
      -- at most `r + 1` distinct values in `Fin (r + 2) \ {j}`, so at most `r` strict increases!
      suffices ∀ (i : Nat) (hi : i ≤ q),
          numChangesPrefix (walkingIso.map β (altWalkingIso b (r + 1))).obj i hi ≤
            (β.toFun ⟨i, by omega⟩).val - (if j.val < (β.toFun ⟨i, by omega⟩).val then 1 else 0) by
        have h1 := this q (Nat.le_refl q)
        have h2 := (β.toFun ⟨q, Nat.lt_succ_self q⟩).isLt
        have hne := hj ⟨q, Nat.lt_succ_self q⟩
        change numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ _ at h1
        split at h1
        · omega
        · have : (β.toFun ⟨q, Nat.lt_succ_self q⟩).val < j.val := by
            apply Classical.byContradiction; intro hge
            have : (β.toFun ⟨q, Nat.lt_succ_self q⟩).val = j.val := by omega
            exact hne (Fin.ext this)
          have hjlt := j.isLt
          omega
      intro i
      induction i with
      | zero => intro _; simp [numChangesPrefix]
      | succ i ih =>
        intro hi
        have hprev := ih (Nat.le_of_succ_le hi)
        have hm := β.monotone (show (⟨i, by omega⟩ : Fin (q + 1)) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ i)
        have hne1 := hj ⟨i, by omega⟩
        have hne2 := hj ⟨i + 1, by omega⟩
        simp only [numChangesPrefix]
        split
        · rw [Nat.add_zero]
          have hm' : (β.toFun ⟨i, by omega⟩).val ≤ (β.toFun ⟨i + 1, by omega⟩).val := hm
          refine Nat.le_trans hprev ?_
          split <;> split <;> omega
        · next hne =>
          have hlt : (β.toFun ⟨i, by omega⟩).val < (β.toFun ⟨i + 1, by omega⟩).val := by
            have hm' : (β.toFun ⟨i, by omega⟩).val ≤ (β.toFun ⟨i + 1, by omega⟩).val := hm
            apply Classical.byContradiction; intro hge
            have heq : (β.toFun ⟨i, by omega⟩).val = (β.toFun ⟨i + 1, by omega⟩).val := by omega
            exact hne (by simp [walkingIso, nerve, altWalkingIso, heq]; rfl)
          split at hprev
          · next hj1 =>
            have hj2 : j.val < (β.toFun ⟨i + 1, by omega⟩).val := by omega
            rw [if_pos hj2]; omega
          · next hj1 =>
            have hlt_j : (β.toFun ⟨i, by omega⟩).val < j.val := by
              apply Classical.byContradiction; intro hge; exact hne1 (Fin.ext (by omega))
            split
            · next hj2 => omega
            · next hnj2 =>
              have hlt_j2 : (β.toFun ⟨i + 1, by omega⟩).val < j.val := by
                apply Classical.byContradiction; intro hge; exact hne2 (Fin.ext (by omega))
              omega
    let := Classical.propDecidable
    let baseMap : SSetHom (pushoutProdSub m k (r + 1)).toSSet Q :=
      { toFun := fun ⟨p, hp⟩ =>
          if hh : (horn m k).mem p.1 then
            f.toFun (⟨p.1, hh⟩, walkingIso.map p.2 (altWalkingIso b (r + 1)))
          else
            have hbd : ∃ j : Fin (r + 2), ∀ i, p.2.toFun i ≠ j := hp.resolve_left hh
            Hr.toFun (p.1, ⟨walkingIso.map p.2 (altWalkingIso b (r + 1)), hbd_le p.2 hbd⟩)
        naturality := fun γ ⟨p, hp⟩ => by
          dsimp only [SubSSet.toSSet, prodSSet, stdSimplex]
          by_cases hh : (horn m k).mem p.1
          · have hh' : (horn m k).mem (p.1.comp γ) := (horn m k).closed γ hh
            rw [dif_pos hh', dif_pos hh]
            have hnat := f.naturality γ (⟨p.1, hh⟩, walkingIso.map p.2 (altWalkingIso b (r + 1)))
            simpa [prodSSet, SubSSet.toSSet, stdSimplex, walkingIso.map_comp] using hnat
          · have hbd : ∃ j : Fin (r + 2), ∀ i, p.2.toFun i ≠ j := hp.resolve_left hh
            have hbd' : ∃ j : Fin (r + 2), ∀ i, (p.2.comp γ).toFun i ≠ j :=
              let ⟨j, hj⟩ := hbd; ⟨j, fun i => hj (γ.toFun i)⟩
            by_cases hh' : (horn m k).mem (p.1.comp γ)
            · rw [dif_pos hh', dif_neg hh]
              have hEq := hHr_f ⟨p.1.comp γ, hh'⟩ ⟨walkingIso.map (p.2.comp γ) (altWalkingIso b (r + 1)), hbd_le _ hbd'⟩
              have hnat := Hr.naturality γ (p.1, ⟨walkingIso.map p.2 (altWalkingIso b (r + 1)), hbd_le p.2 hbd⟩)
              exact hEq.symm.trans (by simpa [prodSSet, SubSSet.toSSet, stdSimplex, walkingIso.map_comp] using hnat)
            · rw [dif_neg hh', dif_neg hh]
              have hnat := Hr.naturality γ (p.1, ⟨walkingIso.map p.2 (altWalkingIso b (r + 1)), hbd_le p.2 hbd⟩)
              simpa [prodSSet, SubSSet.toSSet, stdSimplex, walkingIso.map_comp] using hnat }
    have hfilt := innerHornFiltration_pushoutProduct m k hk0 hkm (r + 1)
    have hllp := isInnerAnodyne_of_filtrationTop hfilt Q (stdSimplex 0) (terminalHom Q) hQ
    obtain ⟨Hb, hHb, _⟩ := hllp baseMap (terminalHom _) (terminalHom_eq _ _)
    refine ⟨Hb, ?_, ?_⟩
    · intro q α β
      have h1 := congrArg (fun φ : SSetHom (pushoutProdSub m k (r + 1)).toSSet Q =>
        φ.toFun ⟨(α.1, β), Or.inl α.2⟩) hHb
      dsimp only [SSetHom.comp, SubSSet.incl, baseMap] at h1
      rw [dif_pos α.2] at h1
      exact h1
    · intro q α β hbd hw
      have h1 := congrArg (fun φ : SSetHom (pushoutProdSub m k (r + 1)).toSSet Q =>
        φ.toFun ⟨(α, β), Or.inr hbd⟩) hHb
      dsimp only [SSetHom.comp, SubSSet.incl, baseMap] at h1
      by_cases hh : (horn m k).mem α
      · rw [dif_pos hh] at h1
        rw [h1, ← hHr_f ⟨α, hh⟩ ⟨walkingIso.map β (altWalkingIso b (r + 1)), hw⟩]
      · rw [dif_neg hh] at h1
        exact h1
  obtain ⟨Hfalse, hHf_horn, hHf_bd⟩ := hlift_b false
  obtain ⟨Htrue, hHt_horn, hHt_bd⟩ := hlift_b true
  -- Glue `Hr`, `Hfalse`, `Htrue` on `Δ^m × sk_{r+1}(J)`
  let val : ∀ {q : Nat}, (prodSSet (stdSimplex m) (skWalkingIso (r + 1)).toSSet).obj q → Q.obj q :=
    fun {q} p =>
      if hle : numChanges p.2.1 ≤ r then
        Hr.toFun (p.1, ⟨p.2.1, hle⟩)
      else
        have heq : numChanges p.2.1 = r + 1 := Nat.le_antisymm p.2.2 (Nat.lt_of_not_le hle)
        let β := Classical.choose (factor_through_alt p.2.1 heq)
        match p.2.1.obj ⟨0, Nat.zero_lt_succ q⟩ with
        | false => Hfalse.toFun (p.1, β)
        | true => Htrue.toFun (p.1, β)
  have hval_le : ∀ {q : Nat} (α : MonoMap q m) (w : walkingIso.obj q) (hw : numChanges w ≤ r)
      (hw1 : numChanges w ≤ r + 1),
      val (α, ⟨w, hw1⟩) = Hr.toFun (α, ⟨w, hw⟩) := by
    intro q α w hw hw1
    dsimp only [val]; rw [dif_pos hw]
  have hval_alt : ∀ {q : Nat} (α : MonoMap q m) (b : Bool) (β : MonoMap q (r + 1))
      (hw1 : numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ r + 1),
      val (α, ⟨walkingIso.map β (altWalkingIso b (r + 1)), hw1⟩) =
        (match b with | false => Hfalse | true => Htrue).toFun (α, β) := by
    intro q α b β hw1
    dsimp only [val]
    by_cases hle : numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ r
    · rw [dif_pos hle]
      -- `β` cannot be surjective onto `Fin (r + 2)`, else `numChanges = r + 1`!
      have hbd : ∃ j : Fin (r + 2), ∀ i, β.toFun i ≠ j := by
        apply Classical.byContradiction; intro hsurj
        have hsurj' : ∀ j : Fin (r + 2), ∃ i, β.toFun i = j := fun j => by
          apply Classical.byContradiction; intro hno; exact hsurj ⟨j, fun i hi => hno ⟨i, hi⟩⟩
        have hnc : numChanges (walkingIso.map β (altWalkingIso b (r + 1))) = r + 1 := by
          -- Same calculation as in `alt_map_eq_imp_eq`
          have hnc_aux : ∀ (i : Nat) (hi : i ≤ q),
              numChangesPrefix (walkingIso.map β (altWalkingIso b (r + 1))).obj i hi =
                (β.toFun ⟨i, by omega⟩).val := by
            intro i
            induction i with
            | zero =>
              intro hi
              rcases hsurj' ⟨0, Nat.zero_lt_succ _⟩ with ⟨i₀, hi₀⟩
              have hm : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val ≤ (β.toFun i₀).val := β.monotone (show (⟨0, Nat.zero_lt_succ q⟩ : Fin (q + 1)) ≤ i₀ from Nat.zero_le i₀.val); rw [hi₀] at hm; dsimp only at hm
              have h0 : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val = 0 := by omega
              simp only [numChangesPrefix]; exact h0.symm
            | succ i ih =>
              intro hi
              have hprev := ih (Nat.le_of_succ_le hi)
              have hstep_le : (β.toFun ⟨i + 1, by omega⟩).val ≤ (β.toFun ⟨i, by omega⟩).val + 1 := by
                apply Classical.byContradiction; intro hgt
                have hmid_lt : (β.toFun ⟨i, by omega⟩).val + 1 < r + 2 := by
                  have := (β.toFun ⟨i + 1, by omega⟩).isLt; omega
                rcases hsurj' ⟨(β.toFun ⟨i, by omega⟩).val + 1, hmid_lt⟩ with ⟨j, hj⟩
                by_cases hji : j.val ≤ i
                · have hm : (β.toFun j).val ≤ (β.toFun ⟨i, by omega⟩).val := β.monotone (show j ≤ ⟨i, by omega⟩ from hji); rw [hj] at hm; dsimp only at hm; omega
                · have hle_j : i + 1 ≤ j.val := by omega
                  have hm : (β.toFun ⟨i + 1, by omega⟩).val ≤ (β.toFun j).val := β.monotone (show (⟨i + 1, by omega⟩ : Fin (q + 1)) ≤ j from hle_j)
                  rw [hj] at hm; dsimp only at hm; omega
              have hmono : (β.toFun ⟨i, by omega⟩).val ≤ (β.toFun ⟨i + 1, by omega⟩).val :=
                β.monotone (show (⟨i, by omega⟩ : Fin (q + 1)) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ i)
              simp only [numChangesPrefix, hprev]
              by_cases heq_β : (β.toFun ⟨i, by omega⟩).val = (β.toFun ⟨i + 1, by omega⟩).val
              · have hval : (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨i, by omega⟩ =
                    (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨i + 1, by omega⟩ := by
                  simp [walkingIso, nerve, altWalkingIso, heq_β]
                split
                · omega
                · next h => exact (h hval).elim
              · have hsucc : (β.toFun ⟨i + 1, by omega⟩).val = (β.toFun ⟨i, by omega⟩).val + 1 := by omega
                have hne_val : (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨i, by omega⟩ ≠
                    (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨i + 1, by omega⟩ := by
                  intro hcontra
                  change (if (β.toFun ⟨i, by omega⟩).val % 2 = 0 then b else !b) =
                         (if (β.toFun ⟨i + 1, by omega⟩).val % 2 = 0 then b else !b) at hcontra
                  rw [hsucc] at hcontra
                  by_cases hp : (β.toFun ⟨i, by omega⟩).val % 2 = 0
                  · have h1 : ((β.toFun ⟨i, by omega⟩).val + 1) % 2 ≠ 0 := by omega
                    rw [if_pos hp, if_neg h1] at hcontra; cases b <;> cases hcontra
                  · have h1 : ((β.toFun ⟨i, by omega⟩).val + 1) % 2 = 0 := by omega
                    rw [if_neg hp, if_pos h1] at hcontra; cases b <;> cases hcontra
                split
                · next h => exact (hne_val h).elim
                · omega
          have hq_val : (β.toFun ⟨q, Nat.lt_succ_self q⟩).val = r + 1 := by
            rcases hsurj' ⟨r + 1, Nat.lt_succ_self _⟩ with ⟨iq, hiq⟩
            have hm : (β.toFun iq).val ≤ (β.toFun ⟨q, Nat.lt_succ_self q⟩).val := β.monotone (show iq ≤ ⟨q, Nat.lt_succ_self q⟩ from Nat.le_of_lt_succ iq.isLt); rw [hiq] at hm; dsimp only at hm
            have hlt := (β.toFun ⟨q, Nat.lt_succ_self q⟩).isLt; omega
          exact (hnc_aux q (Nat.le_refl q)).trans hq_val
        omega
      cases b
      · exact (hHf_bd α β hbd hle).symm
      · exact (hHt_bd α β hbd hle).symm
    · rw [dif_neg hle]
      have heq : numChanges (walkingIso.map β (altWalkingIso b (r + 1))) = r + 1 :=
        Nat.le_antisymm hw1 (Nat.lt_of_not_le hle)
      have hspec := Classical.choose_spec (factor_through_alt (walkingIso.map β (altWalkingIso b (r + 1))) heq)
      have hsurj_β : ∀ j : Fin (r + 2), ∃ i, β.toFun i = j := by
        intro j; apply Classical.byContradiction; intro hno
        -- If `β` misses `j`, then `numChanges ≤ r`, contradicting `heq`!
        have hbd : ∃ j' : Fin (r + 2), ∀ i, β.toFun i ≠ j' := ⟨j, fun i hi => hno ⟨i, hi⟩⟩
        -- Reuse the bound from above
        have hle_r : numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ r := by
          rcases hbd with ⟨j', hj'⟩
          suffices ∀ (i : Nat) (hi : i ≤ q),
              numChangesPrefix (walkingIso.map β (altWalkingIso b (r + 1))).obj i hi ≤
                (β.toFun ⟨i, by omega⟩).val - (if j'.val < (β.toFun ⟨i, by omega⟩).val then 1 else 0) by
            have h1 := this q (Nat.le_refl q)
            have h2 := (β.toFun ⟨q, Nat.lt_succ_self q⟩).isLt
            have hne := hj' ⟨q, Nat.lt_succ_self q⟩
            change numChanges (walkingIso.map β (altWalkingIso b (r + 1))) ≤ _ at h1
            split at h1
            · omega
            · have : (β.toFun ⟨q, Nat.lt_succ_self q⟩).val < j'.val := by
                apply Classical.byContradiction; intro hge; exact hne (Fin.ext (by omega))
              have := j'.isLt; omega
          intro i
          induction i with
          | zero => intro _; simp [numChangesPrefix]
          | succ i ih =>
            intro hi
            have hprev := ih (Nat.le_of_succ_le hi)
            have hm := β.monotone (show (⟨i, by omega⟩ : Fin (q + 1)) ≤ ⟨i + 1, by omega⟩ from Nat.le_succ i)
            have hne1 := hj' ⟨i, by omega⟩
            simp only [numChangesPrefix]
            split
            · rw [Nat.add_zero]; have hm' : (β.toFun ⟨i, by omega⟩).val ≤ (β.toFun ⟨i + 1, by omega⟩).val := hm; have hne1v : (β.toFun ⟨i, by omega⟩).val ≠ j'.val := fun h => hne1 (Fin.ext h); refine Nat.le_trans hprev ?_; split <;> split <;> omega
            · next hne =>
              have hlt : (β.toFun ⟨i, by omega⟩).val < (β.toFun ⟨i + 1, by omega⟩).val := by
                apply Classical.byContradiction; intro hge; exact hne (by simp [walkingIso, nerve, altWalkingIso, show (β.toFun ⟨i, by omega⟩).val = (β.toFun ⟨i + 1, by omega⟩).val by omega]; rfl)
              split at hprev
              · next hj1 => rw [if_pos (by omega)]; omega
              · next hj1 =>
                have hne2 := hj' ⟨i + 1, by omega⟩
                have hlt1 : (β.toFun ⟨i, by omega⟩).val < j'.val := by apply Classical.byContradiction; intro hge; exact hne1 (Fin.ext (by omega))
                split
                · next hj2 => omega
                · next hnj2 =>
                  have hlt2 : (β.toFun ⟨i + 1, by omega⟩).val < j'.val := by apply Classical.byContradiction; intro hge; exact hne2 (Fin.ext (by omega))
                  omega
        omega
      have hb0 : (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨0, Nat.zero_lt_succ q⟩ = b := by
        rcases hsurj_β ⟨0, Nat.zero_lt_succ _⟩ with ⟨i₀, hi₀⟩
        have hm : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val ≤ (β.toFun i₀).val := β.monotone (show (⟨0, Nat.zero_lt_succ q⟩ : Fin (q + 1)) ≤ i₀ from Nat.zero_le i₀.val); rw [hi₀] at hm; dsimp only at hm
        have h0 : (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val = 0 := by omega
        change (if (β.toFun ⟨0, Nat.zero_lt_succ q⟩).val % 2 = 0 then b else !b) = b; rw [h0]; rfl
      let β' := Classical.choose (factor_through_alt (walkingIso.map β (altWalkingIso b (r + 1))) heq)
      have hβ_eq : β' = β := by
        have h1 : walkingIso.map β' (altWalkingIso ((walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨0, Nat.zero_lt_succ q⟩) (r + 1)) =
            walkingIso.map β (altWalkingIso b (r + 1)) := hspec.1.symm
        rw [hb0] at h1
        exact alt_map_eq_imp_eq hspec.2 hsurj_β h1
      change (match (walkingIso.map β (altWalkingIso b (r + 1))).obj ⟨0, Nat.zero_lt_succ q⟩ with
        | false => Hfalse.toFun (α, β')
        | true => Htrue.toFun (α, β')) = _
      rw [hb0, hβ_eq]; cases b <;> rfl
  let Hr1 : SSetHom (prodSSet (stdSimplex m) (skWalkingIso (r + 1)).toSSet) Q :=
    { toFun := fun p => val p
      naturality := fun γ ⟨p1, ⟨w, hw⟩⟩ => by
        dsimp only [prodSSet, SubSSet.toSSet, stdSimplex]
        by_cases hle : numChanges w ≤ r
        · have hle' : numChanges (walkingIso.map γ w) ≤ r :=
            Nat.le_trans (numChanges_comp_le γ w) hle
          rw [hval_le (p1.comp γ) (walkingIso.map γ w) hle' (Nat.le_succ_of_le hle'), hval_le p1 w hle hw]
          exact Hr.naturality γ (p1, ⟨w, hle⟩)
        · have heq : numChanges w = r + 1 := Nat.le_antisymm hw (Nat.lt_of_not_le hle)
          rcases factor_through_alt w heq with ⟨β, hβ, _⟩
          have hw1' : numChanges (walkingIso.map (β.comp γ) (altWalkingIso (w.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1))) ≤ r + 1 := by
            rw [walkingIso.map_comp, ← hβ]; exact (skWalkingIso (r + 1)).closed γ hw
          have h1 := hval_alt (p1.comp γ) (w.obj ⟨0, Nat.zero_lt_succ _⟩) (β.comp γ) hw1'
          have h2 := hval_alt p1 (w.obj ⟨0, Nat.zero_lt_succ _⟩) β (hβ ▸ hw)
          have hmap_w : walkingIso.map γ w = walkingIso.map (β.comp γ) (altWalkingIso (w.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1)) :=
            (congrArg (walkingIso.map γ) hβ).trans (walkingIso.map_comp γ β _).symm
          have hpair1 : (p1.comp γ, (⟨walkingIso.map γ w, (skWalkingIso (r + 1)).closed γ hw⟩ : (skWalkingIso (r + 1)).toSSet.obj _)) =
              (p1.comp γ, ⟨walkingIso.map (β.comp γ) (altWalkingIso (w.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1)), hw1'⟩) :=
            Prod.ext rfl (Subtype.ext hmap_w)
          have hpair2 : (p1, (⟨w, hw⟩ : (skWalkingIso (r + 1)).toSSet.obj _)) =
              (p1, ⟨walkingIso.map β (altWalkingIso (w.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1)), hβ ▸ hw⟩) :=
            Prod.ext rfl (Subtype.ext hβ)
          have hlhs : val (p1.comp γ, ⟨walkingIso.map γ w, (skWalkingIso (r + 1)).closed γ hw⟩) =
              (match w.obj ⟨0, Nat.zero_lt_succ _⟩ with | false => Hfalse | true => Htrue).toFun (p1.comp γ, β.comp γ) :=
            (congrArg val hpair1).trans h1
          have hrhs : val (p1, ⟨w, hw⟩) =
              (match w.obj ⟨0, Nat.zero_lt_succ _⟩ with | false => Hfalse | true => Htrue).toFun (p1, β) :=
            (congrArg val hpair2).trans h2
          change val (p1.comp γ, ⟨walkingIso.map γ w, (skWalkingIso (r + 1)).closed γ hw⟩) = Q.map γ (val (p1, ⟨w, hw⟩))
          rw [hlhs, hrhs]
          cases w.obj ⟨0, Nat.zero_lt_succ _⟩
          · exact Hfalse.naturality γ (p1, β)
          · exact Htrue.naturality γ (p1, β) }
  refine ⟨Hr1, fun α w => hval_le α w.1 w.2 _, fun α w => ?_⟩
  by_cases hle : numChanges w.1 ≤ r
  · rw [show Hr1.toFun (α.1, w) = val (α.1, w) from rfl, hval_le α.1 w.1 hle w.2]
    exact hHr_f α ⟨w.1, hle⟩
  · have heq : numChanges w.1 = r + 1 := Nat.le_antisymm w.2 (Nat.lt_of_not_le hle)
    rcases factor_through_alt w.1 heq with ⟨β, hβ, _⟩
    have hw_eq : w = ⟨walkingIso.map β (altWalkingIso (w.1.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1)), hβ ▸ w.2⟩ :=
      Subtype.ext hβ
    have h1 := hval_alt α.1 (w.1.obj ⟨0, Nat.zero_lt_succ _⟩) β (hβ ▸ w.2)
    have hlhs : Hr1.toFun (α.1, w) = (match w.1.obj ⟨0, Nat.zero_lt_succ _⟩ with
        | false => Hfalse
        | true => Htrue).toFun (α.1, β) :=
      (congrArg (fun u => val (α.1, u)) hw_eq).trans h1
    have hrhs : f.toFun (α, w.1) = f.toFun (α, walkingIso.map β (altWalkingIso (w.1.obj ⟨0, Nat.zero_lt_succ _⟩) (r + 1))) :=
      congrArg (fun u => f.toFun (α, u)) hβ
    rw [hlhs, hrhs]
    cases w.1.obj ⟨0, Nat.zero_lt_succ _⟩
    · exact hHf_horn α β
    · exact hHt_horn α β

/-- For every quasicategory `Q`, `eval01 : Q^J → Q × Q` is an inner fibration. -/
private theorem isInnerFibration_eval01 (Q : SSet) (hQ : IsQuasicat Q) :
    IsInnerFibration (eval01 Q) := by
  intro m k hk0 hkm f g hfg
  -- Uncurry `f : Λ^m_k → Q^J` to `f_unc : Λ^m_k × J → Q`
  let f_unc : SSetHom (prodSSet (horn m k).toSSet walkingIso) Q :=
    { toFun := fun {q} p => (f.toFun p.1).toFun (MonoMap.id q, p.2)
      naturality := fun {p q} γ x => by
        dsimp only [prodSSet]
        have h1 := f.naturality γ x.1
        have h2 := congrArg (fun φ : SSetHom (prodSSet (stdSimplex p) walkingIso) Q =>
          φ.toFun (MonoMap.id p, walkingIso.map γ x.2)) h1
        rw [h2]
        have h3 := (f.toFun x.1).naturality γ (MonoMap.id q, x.2)
        rw [← h3]
        exact congrArg (f.toFun x.1).toFun (Prod.ext (MonoMap.ext fun _ => rfl) rfl) }
  -- Base `r = 0`: `sk_0(J)` consists of constant `false` and constant `true`
  have hconst_0 : ∀ {q : Nat} (w : walkingIso.obj q), numChanges w ≤ 0 →
      w = constWalkingIso (w.obj ⟨0, Nat.zero_lt_succ q⟩) q := by
    intro q w hw
    apply walkingIso_ext
    intro i
    have hle := numChangesPrefix_mono w.obj (Nat.le_of_lt_succ i.isLt) (Nat.le_refl q)
      (Nat.le_of_lt_succ i.isLt)
    have h0 : numChangesPrefix w.obj 0 (Nat.zero_le q) = numChangesPrefix w.obj i.val (Nat.le_of_lt_succ i.isLt) := by
      simp only [numChangesPrefix]
      change numChangesPrefix w.obj q (Nat.le_refl q) ≤ 0 at hw
      omega
    exact (numChangesPrefix_eq_of_const w.obj (Nat.zero_le q) (Nat.le_of_lt_succ i.isLt) (Nat.zero_le i.val) h0).symm
  let H0 : SSetHom (prodSSet (stdSimplex m) (skWalkingIso 0).toSSet) Q :=
    { toFun := fun {q} p =>
        match p.2.1.obj ⟨0, Nat.zero_lt_succ q⟩ with
        | false => (g.toFun p.1).1
        | true => (g.toFun p.1).2
      naturality := fun {p q} γ x => by
        dsimp only [prodSSet, SubSSet.toSSet]
        have hc := hconst_0 x.2.1 x.2.2
        have h0 : (walkingIso.map γ x.2.1).obj ⟨0, Nat.zero_lt_succ p⟩ = x.2.1.obj ⟨0, Nat.zero_lt_succ q⟩ := by
          conv => lhs; rw [hc]
          rfl
        rw [h0]
        cases x.2.1.obj ⟨0, Nat.zero_lt_succ q⟩
        · exact congrArg Prod.fst (g.naturality γ x.1)
        · exact congrArg Prod.snd (g.naturality γ x.1) }
  have hH0_f : ∀ {q : Nat} (α : (horn m k).toSSet.obj q) (w : (skWalkingIso 0).toSSet.obj q),
      H0.toFun (α.1, w) = f_unc.toFun (α, w.1) := by
    intro q α w
    have hc := hconst_0 w.1 w.2
    have hfg_α := congrArg (fun φ : SSetHom (horn m k).toSSet (prodSSet Q Q) => φ.toFun α) hfg
    cases hb : w.1.obj ⟨0, Nat.zero_lt_succ q⟩
    · simp only [H0, hb]
      have h1 := congrArg Prod.fst hfg_α
      dsimp only [SSetHom.comp, eval01, SubSSet.incl] at h1
      rw [← h1]
      change (f.toFun α).toFun (MonoMap.id q, constWalkingIso false q) = (f.toFun α).toFun (MonoMap.id q, w.1)
      rw [hc, hb]
    · simp only [H0, hb]
      have h2 := congrArg Prod.snd hfg_α
      dsimp only [SSetHom.comp, eval01, SubSSet.incl] at h2
      rw [← h2]
      change (f.toFun α).toFun (MonoMap.id q, constWalkingIso true q) = (f.toFun α).toFun (MonoMap.id q, w.1)
      rw [hc, hb]
  -- Countable skeletal induction using `extend_skWalkingIso`
  let State (r : Nat) :=
    { Hr : SSetHom (prodSSet (stdSimplex m) (skWalkingIso r).toSSet) Q //
      ∀ {q : Nat} (α : (horn m k).toSSet.obj q) (w : (skWalkingIso r).toSSet.obj q),
        Hr.toFun (α.1, w) = f_unc.toFun (α, w.1) }
  let stepState : ∀ r : Nat, State r → State (r + 1) := fun r s =>
    let hex := extend_skWalkingIso hQ hk0 hkm f_unc r s.1 s.2
    ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  let seq : ∀ r : Nat, State r := Nat.rec ⟨H0, hH0_f⟩ stepState
  have hseq_compat : ∀ {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) {q : Nat} (α : MonoMap q m)
      (w : walkingIso.obj q) (hw1 : numChanges w ≤ r₁),
      (seq r₂).1.toFun (α, ⟨w, Nat.le_trans hw1 hle⟩) = (seq r₁).1.toFun (α, ⟨w, hw1⟩) := by
    intro r₁ r₂ hle
    induction hle with
    | refl => intro _ _ _ _; rfl
    | @step r₂ hle' ih =>
      intro q α w hw1
      exact ((Classical.choose_spec (extend_skWalkingIso hQ hk0 hkm f_unc r₂ (seq r₂).1 (seq r₂).2)).1 α ⟨w, Nat.le_trans hw1 hle'⟩).trans (ih α w hw1)
  -- Assemble `H_unc : Δ^m × J → Q`
  let H_unc : SSetHom (prodSSet (stdSimplex m) walkingIso) Q :=
    { toFun := fun p => (seq (numChanges p.2)).1.toFun (p.1, ⟨p.2, Nat.le_refl _⟩)
      naturality := fun γ p => by
        dsimp only [prodSSet, stdSimplex]
        have hle := numChanges_comp_le γ p.2
        have h1 := hseq_compat hle (p.1.comp γ) (walkingIso.map γ p.2) (Nat.le_refl _)
        exact h1.symm.trans ((seq (numChanges p.2)).1.naturality γ (p.1, ⟨p.2, Nat.le_refl _⟩)) }
  -- Curry `H_unc` into `h : Δ^m → Q^J`
  let h : SSetHom (stdSimplex m) (expSSet walkingIso Q) :=
    { toFun := fun {q} α =>
        { toFun := fun p => H_unc.toFun (α.comp p.1, p.2)
          naturality := fun γ p => H_unc.naturality γ (α.comp p.1, p.2) }
      naturality := fun _ _ => rfl }
  refine ⟨h, ?_, ?_⟩
  · apply SSetHom.ext
    intro q α
    apply SSetHom.ext
    intro r p
    change (seq (numChanges p.2)).1.toFun (α.1.comp p.1, ⟨p.2, Nat.le_refl _⟩) = (f.toFun α).toFun p
    have h1 := (seq (numChanges p.2)).2 ⟨α.1.comp p.1, (horn m k).closed p.1 α.2⟩ ⟨p.2, Nat.le_refl _⟩
    rw [h1]
    change (f.toFun ((horn m k).toSSet.map p.1 α)).toFun (MonoMap.id r, p.2) = (f.toFun α).toFun p
    rw [f.naturality p.1 α]
    change (f.toFun α).toFun (p.1.comp (MonoMap.id r), p.2) = (f.toFun α).toFun p
    congr 1
  · apply SSetHom.ext
    intro q α
    have hnc0 : ∀ b : Bool, numChanges (constWalkingIso b q) = 0 := by
      intro b
      suffices ∀ (i : Nat) (hi : i ≤ q), numChangesPrefix (constWalkingIso b q).obj i hi = 0 from
        this q (Nat.le_refl q)
      intro i; induction i with
      | zero => intro _; rfl
      | succ i ih => intro hi; dsimp only [numChangesPrefix]; rw [ih (Nat.le_of_succ_le hi)]; change 0 + (if b = b then 0 else 1) = 0; simp
    apply Prod.ext
    · change (seq (numChanges (constWalkingIso false q))).1.toFun (α.comp (MonoMap.id q), ⟨constWalkingIso false q, _⟩) = (g.toFun α).1
      have h1 := hseq_compat (Nat.zero_le (numChanges (constWalkingIso false q)))
        (α.comp (MonoMap.id q)) (constWalkingIso false q) (Nat.le_of_eq (hnc0 false))
      rw [h1]
      change (g.toFun (α.comp (MonoMap.id q))).1 = (g.toFun α).1
      congr 1
    · change (seq (numChanges (constWalkingIso true q))).1.toFun (α.comp (MonoMap.id q), ⟨constWalkingIso true q, _⟩) = (g.toFun α).2
      have h1 := hseq_compat (Nat.zero_le (numChanges (constWalkingIso true q)))
        (α.comp (MonoMap.id q)) (constWalkingIso true q) (Nat.le_of_eq (hnc0 true))
      rw [h1]
      change (g.toFun (α.comp (MonoMap.id q))).2 = (g.toFun α).2
      congr 1

-- Retain both equations of the lift. The first fixes the given homotopy on X.
private theorem relativeExtension : OMA.R_mo_195276_R1.H2 := by
  intro X Y i hi _ Q hQ f₁ f₂ H h0 h1
  let H_curr : SSetHom X (expSSet walkingIso Q) :=
    { toFun := fun {n} x =>
        { toFun := fun p => H.toFun (X.map p.1 x, p.2)
          naturality := fun γ p => by
            have := H.naturality γ (X.map p.1 x, p.2)
            rw [← this]; congr 1; exact Prod.ext (X.map_comp γ p.1 x) rfl }
      naturality := fun {m n} α x => by
        apply SSetHom.ext; intro r p
        change H.toFun (X.map p.1 (X.map α x), p.2) = H.toFun (X.map (α.comp p.1) x, p.2)
        congr 1; exact Prod.ext (X.map_comp p.1 α x).symm rfl }
  let pairF : SSetHom Y (prodSSet Q Q) :=
    { toFun := fun y => (f₁.toFun y, f₂.toFun y)
      naturality := fun γ y => Prod.ext (f₁.naturality γ y) (f₂.naturality γ y) }
  have hsq : (eval01 Q).comp H_curr = pairF.comp i := by
    apply SSetHom.ext; intro n x
    apply Prod.ext
    · change H.toFun (X.map (MonoMap.id n) x, constWalkingIso false n) = f₁.toFun (i.toFun x)
      rw [X.map_id, h0 x]; rfl
    · change H.toFun (X.map (MonoMap.id n) x, constWalkingIso true n) = f₂.toFun (i.toFun x)
      rw [X.map_id, h1 x]; rfl
  obtain ⟨H_lift, onX, hHp⟩ := hi (expSSet walkingIso Q) (prodSSet Q Q) (eval01 Q)
    (isInnerFibration_eval01 Q hQ) H_curr pairF hsq
  let H_out : SSetHom (prodSSet Y walkingIso) Q :=
    { toFun := fun {n} p => (H_lift.toFun p.1).toFun (MonoMap.id n, p.2)
      naturality := fun {m n} γ p => by
        dsimp only [prodSSet]
        have h1 := H_lift.naturality γ p.1
        have h2 := congrArg (fun φ : SSetHom (prodSSet (stdSimplex m) walkingIso) Q =>
          φ.toFun (MonoMap.id m, walkingIso.map γ p.2)) h1
        rw [h2]
        have h3 := (H_lift.toFun p.1).naturality γ (MonoMap.id n, p.2)
        rw [← h3]
        exact congrArg (H_lift.toFun p.1).toFun (Prod.ext (MonoMap.ext fun _ => rfl) rfl) }
  refine ⟨H_out, ?_, ?_, ?_⟩
  · intro m x t
    have e := congrArg (fun u : SSetHom X (expSSet walkingIso Q) =>
      (u.toFun x).toFun (MonoMap.id m,t)) onX
    change H_out.toFun (i.toFun x,t) = H.toFun (X.map (MonoMap.id m) x,t) at e
    rw [X.map_id] at e
    exact e
  · intro m y
    exact congrArg (fun u : SSetHom Y (prodSSet Q Q) => (u.toFun y).1) hHp
  · intro m y
    exact congrArg (fun u : SSetHom Y (prodSSet Q Q) => (u.toFun y).2) hHp

end InnerAnodyneToJoyalEquiv
end OMA.P_mo_195276

theorem OMA.solution : OMA.R_mo_195276_R1.H2 := OMA.P_mo_195276.relativeExtension

