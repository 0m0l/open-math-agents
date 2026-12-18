import OMAStatements.S_mo_467923

namespace OMA.P_mo_467923

open OMA.S_mo_467923

/-! ## Section 1: Combinatorial & Equivalence Lemmas on `Pol`, `ClosedLoop`, `PlanarForest` -/

private theorem flip_flip (p : Pol) : p.flip.flip = p := by
  cases p <;> rfl

private theorem flip_inj {p q : Pol} (h : p.flip = q.flip) : p = q := by
  cases p <;> cases q <;> simp [Pol.flip] at h ⊢

private theorem dualWire_dualWire {O : Type} (x : O × Pol) : dualWire (dualWire x) = x := by
  cases x with | mk a p => cases p <;> rfl

private theorem dualWord_dualWord {O : Type} (w : List (O × Pol)) : dualWord (dualWord w) = w := by
  unfold dualWord
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have h : (dualWire ∘ dualWire : O × Pol → O × Pol) = id := by
    funext x; exact dualWire_dualWire x
  rw [h, List.map_id]

private theorem dualWord_append {O : Type} (u v : List (O × Pol)) :
    dualWord (u ++ v) = dualWord v ++ dualWord u := by
  unfold dualWord
  rw [List.map_append, List.reverse_append]

private theorem dualWord_length {O : Type} (w : List (O × Pol)) :
    (dualWord w).length = w.length := by
  simp [dualWord]

mutual
  private theorem loopEq_refl {O : Type} : (c : ClosedLoop O) → LoopEq c c
    | .mk a p inner => .mk a p (bagEq_refl inner)

  private theorem bagEq_refl {O : Type} : (l : List (ClosedLoop O)) → BagEq l l
    | [] => .nil
    | x :: xs => .cons (loopEq_refl x) (bagEq_refl xs)
end

mutual
private theorem loopEq_symm {O : Type} : ∀ {c₁ c₂ : ClosedLoop O}, LoopEq c₁ c₂ → LoopEq c₂ c₁
  | _, _, .mk a p h => .mk a p (bagEq_symm h)

private theorem bagEq_symm {O : Type} : ∀ {l₁ l₂ : List (ClosedLoop O)}, BagEq l₁ l₂ → BagEq l₂ l₁
  | _, _, .nil => .nil
  | _, _, .cons h1 h2 => .cons (loopEq_symm h1) (bagEq_symm h2)
  | _, _, .swap x y l => .swap y x l
  | _, _, .trans h1 h2 => .trans (bagEq_symm h2) (bagEq_symm h1)
end

private theorem bagEq_append_left {O : Type} (l : List (ClosedLoop O))
    {l₁ l₂ : List (ClosedLoop O)} (h : BagEq l₁ l₂) : BagEq (l ++ l₁) (l ++ l₂) := by
  induction l with
  | nil => exact h
  | cons x xs ih => exact .cons (loopEq_refl x) ih

private theorem bagEq_append_right {O : Type} :
    ∀ {l₁ l₂ : List (ClosedLoop O)}, BagEq l₁ l₂ → (l : List (ClosedLoop O)) → BagEq (l₁ ++ l) (l₂ ++ l)
  | _, _, .nil, l => bagEq_refl l
  | _, _, .cons hx hxs, l => .cons hx (bagEq_append_right hxs l)
  | _, _, .swap x y xs, l => .swap x y (xs ++ l)
  | _, _, .trans h1 h2, l => .trans (bagEq_append_right h1 l) (bagEq_append_right h2 l)

private theorem bagEq_append {O : Type} {l₁ l₂ r₁ r₂ : List (ClosedLoop O)}
    (hl : BagEq l₁ l₂) (hr : BagEq r₁ r₂) : BagEq (l₁ ++ r₁) (l₂ ++ r₂) :=
  .trans (bagEq_append_right hl r₁) (bagEq_append_left l₂ hr)

private theorem bagEq_cons_append {O : Type} (x : ClosedLoop O) (l₁ l₂ : List (ClosedLoop O)) :
    BagEq (x :: (l₁ ++ l₂)) (l₁ ++ x :: l₂) := by
  induction l₁ with
  | nil => exact bagEq_refl _
  | cons y ys ih =>
      exact .trans (.swap x y (ys ++ l₂)) (.cons (loopEq_refl y) ih)

private theorem bagEq_append_comm {O : Type} (l₁ l₂ : List (ClosedLoop O)) :
    BagEq (l₁ ++ l₂) (l₂ ++ l₁) := by
  induction l₁ with
  | nil => simp [bagEq_refl]
  | cons x xs ih =>
      exact .trans (.cons (loopEq_refl x) ih) (bagEq_cons_append x l₂ xs)

private theorem bagEq_length {O : Type} :
    ∀ {l₁ l₂ : List (ClosedLoop O)}, BagEq l₁ l₂ → l₁.length = l₂.length
  | _, _, .nil => rfl
  | _, _, .cons _ hxs => by simp [bagEq_length hxs]
  | _, _, .swap _ _ _ => rfl
  | _, _, .trans h1 h2 => (bagEq_length h1).trans (bagEq_length h2)

private def countPosLoops {O : Type} : List (ClosedLoop O) → Nat
  | [] => 0
  | .mk _ .pos _ :: xs => 1 + countPosLoops xs
  | .mk _ .neg _ :: xs => countPosLoops xs

private theorem bagEq_countPosLoops {O : Type} :
    ∀ {l₁ l₂ : List (ClosedLoop O)}, BagEq l₁ l₂ → countPosLoops l₁ = countPosLoops l₂
  | _, _, .nil => rfl
  | _, _, .cons hl hxs => by
      cases hl with
      | mk a p _ =>
          cases p <;> simp [countPosLoops, bagEq_countPosLoops hxs]
  | _, _, .swap x y xs => by
      rcases x with ⟨_, px, _⟩; rcases y with ⟨_, py, _⟩
      cases px <;> cases py <;> simp [countPosLoops]
  | _, _, .trans h1 h2 => (bagEq_countPosLoops h1).trans (bagEq_countPosLoops h2)

private theorem getElem_append_mid {α : Type} (l : List α) (x : α) (r : List α)
    {w : List α} (hw : w = l ++ x :: r) (h : l.length < w.length) :
    w[l.length]'h = x := by
  subst hw; simp

private theorem getElem_append_mid_eq {α : Type} (l : List α) (x : α) (r : List α)
    {w : List α} (hw : w = l ++ x :: r) {k : Nat} (hk : k = l.length) (h : k < w.length) :
    w[k]'h = x := by
  subst hw; subst hk; simp

private theorem applyCapAt_succ {O : Type} (k : Nat) (b : O) (q : Pol) (m1 m2 : PlanarForest O) :
    applyCapAt (k + 1) (.arch b q m1 m2) =
      if k + 1 < m1.boundary.length then
        .arch b q (applyCapAt k m1) m2
      else if k + 1 = m1.boundary.length then
        match m1.peelLast with
        | none => .arch b q m1 m2
        | some (pref, _, _, inner, tl) => .arch b q (pref.addLoops tl) (inner.append m2)
      else if k = m1.boundary.length then
        match m2 with
        | .empty l => .arch b q m1 (.empty l)
        | .arch _ _ m2a m2b => .arch b q (m1.append m2a) m2b
      else
        .arch b q m1 (applyCapAt (k - m1.boundary.length - 1) m2) := by
  cases m1 <;> rfl

private theorem forestEq_refl {O : Type} (f : PlanarForest O) : ForestEq f f := by
  induction f with
  | empty l => exact .empty (bagEq_refl l)
  | arch a p m1 m2 ih1 ih2 => exact .arch a p ih1 ih2

private theorem forestEq_symm {O : Type} {f₁ f₂ : PlanarForest O} (h : ForestEq f₁ f₂) :
    ForestEq f₂ f₁ := by
  induction h with
  | empty hb => exact .empty (bagEq_symm hb)
  | arch a p _ _ ih1 ih2 => exact .arch a p ih1 ih2

private theorem forestEq_trans {O : Type} {f₁ f₂ f₃ : PlanarForest O}
    (h1 : ForestEq f₁ f₂) (h2 : ForestEq f₂ f₃) : ForestEq f₁ f₃ := by
  induction h1 generalizing f₃ with
  | empty hb1 =>
      cases h2 with
      | empty hb2 => exact .empty (.trans hb1 hb2)
  | arch a p _ _ ih1 ih2 =>
      cases h2 with
      | arch _ _ h2a h2b => exact .arch a p (ih1 h2a) (ih2 h2b)

private theorem forestEq_boundary {O : Type} {f₁ f₂ : PlanarForest O} (h : ForestEq f₁ f₂) :
    f₁.boundary = f₂.boundary := by
  induction h with
  | empty _ => rfl
  | arch a p _ _ ih1 ih2 => simp [PlanarForest.boundary, ih1, ih2]

private theorem addLoops_boundary {O : Type} (lps : List (ClosedLoop O)) (f : PlanarForest O) :
    (f.addLoops lps).boundary = f.boundary := by
  induction f with
  | empty _ => rfl
  | arch a p m1 m2 _ ih2 => simp [PlanarForest.addLoops, PlanarForest.boundary, ih2]

private theorem addLoops_nil {O : Type} (f : PlanarForest O) :
    f.addLoops [] = f := by
  induction f with
  | empty _ => rfl
  | arch a p m1 m2 _ ih2 => simp [PlanarForest.addLoops, ih2]

private theorem addLoops_addLoops {O : Type} (l1 l2 : List (ClosedLoop O)) (f : PlanarForest O) :
    (f.addLoops l1).addLoops l2 = f.addLoops (l2 ++ l1) := by
  induction f with
  | empty l => simp [PlanarForest.addLoops, List.append_assoc]
  | arch a p m1 m2 _ ih2 => simp [PlanarForest.addLoops, ih2]

private theorem addLoops_congr {O : Type} {l₁ l₂ : List (ClosedLoop O)} {f₁ f₂ : PlanarForest O}
    (hl : BagEq l₁ l₂) (hf : ForestEq f₁ f₂) : ForestEq (f₁.addLoops l₁) (f₂.addLoops l₂) := by
  induction hf with
  | empty hb => exact .empty (bagEq_append hl hb)
  | arch a p h1 _ _ ih2 => exact .arch a p h1 ih2

private theorem addLoops_comm {O : Type} (l1 l2 : List (ClosedLoop O)) (f : PlanarForest O) :
    ForestEq ((f.addLoops l1).addLoops l2) ((f.addLoops l2).addLoops l1) := by
  rw [addLoops_addLoops, addLoops_addLoops]
  exact addLoops_congr (bagEq_append_comm l2 l1) (forestEq_refl f)

private theorem append_boundary {O : Type} (f1 f2 : PlanarForest O) :
    (f1.append f2).boundary = f1.boundary ++ f2.boundary := by
  induction f1 with
  | empty l => simp [PlanarForest.append, PlanarForest.boundary, addLoops_boundary]
  | arch a p x y _ ihy =>
      simp [PlanarForest.append, PlanarForest.boundary, ihy, List.append_assoc]

private theorem append_empty_right {O : Type} (f : PlanarForest O) :
    f.append (.empty []) = f := by
  induction f with
  | empty l => simp [PlanarForest.append, PlanarForest.addLoops]
  | arch a p x y _ ihy => simp [PlanarForest.append, ihy]

private theorem append_addLoops_right {O : Type} (lps : List (ClosedLoop O))
    (f1 f2 : PlanarForest O) :
    ForestEq (f1.append (f2.addLoops lps)) ((f1.append f2).addLoops lps) := by
  induction f1 with
  | empty l =>
      simp only [PlanarForest.append]
      exact addLoops_comm lps l f2
  | arch a p x y _ ihy =>
      exact .arch a p (forestEq_refl x) ihy

private theorem append_addLoops_left {O : Type} (lps : List (ClosedLoop O))
    (f1 f2 : PlanarForest O) :
    ForestEq ((f1.addLoops lps).append f2) ((f1.append f2).addLoops lps) := by
  induction f1 with
  | empty l =>
      simp only [PlanarForest.addLoops, PlanarForest.append]
      rw [addLoops_addLoops]
      exact addLoops_congr (bagEq_refl _) (forestEq_refl f2)
  | arch a p x y _ ihy =>
      exact .arch a p (forestEq_refl x) ihy

private theorem append_assoc_forest {O : Type} (f1 f2 f3 : PlanarForest O) :
    ForestEq ((f1.append f2).append f3) (f1.append (f2.append f3)) := by
  induction f1 with
  | empty l =>
      simp only [PlanarForest.append]
      exact append_addLoops_left l f2 f3
  | arch a p x y _ ihy =>
      exact .arch a p (forestEq_refl x) ihy

private theorem append_congr {O : Type} {f1 f2 g1 g2 : PlanarForest O}
    (hf : ForestEq f1 f2) (hg : ForestEq g1 g2) :
    ForestEq (f1.append g1) (f2.append g2) := by
  induction hf with
  | empty hb => exact addLoops_congr hb hg
  | arch a p h1 _ _ ih2 => exact .arch a p h1 ih2

private theorem peelLast_eq_none_iff {O : Type} (f : PlanarForest O) :
    f.peelLast = none ↔ ∃ l, f = .empty l := by
  cases f with
  | empty l => exact ⟨fun _ => ⟨l, rfl⟩, fun _ => rfl⟩
  | arch a p m1 m2 =>
      constructor
      · intro h
        exfalso
        induction m2 generalizing a p m1 with
        | empty l => simp [PlanarForest.peelLast] at h
        | arch b q m2a m2b _ ih =>
            simp only [PlanarForest.peelLast] at h
            cases h2 : (PlanarForest.arch b q m2a m2b).peelLast with
            | none => exact ih b q m2a h2
            | some val => rw [h2] at h; simp at h
      · rintro ⟨l, h⟩; cases h

private theorem peelLast_spec {O : Type} (f : PlanarForest O)
    {pref : PlanarForest O} {a : O} {p : Pol} {inner : PlanarForest O} {tl : List (ClosedLoop O)}
    (h : f.peelLast = some (pref, a, p, inner, tl)) :
    f = pref.append (.arch a p inner (.empty tl)) := by
  induction f generalizing pref a p inner tl with
  | empty _ => simp [PlanarForest.peelLast] at h
  | arch b q m1 m2 _ ihm2 =>
      cases m2 with
      | empty l =>
          simp [PlanarForest.peelLast] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          simp [PlanarForest.append, addLoops_nil]
      | arch c r m2a m2b =>
          simp only [PlanarForest.peelLast] at h
          cases h2 : (PlanarForest.arch c r m2a m2b).peelLast with
          | none =>
              obtain ⟨l, hl⟩ := (peelLast_eq_none_iff _).mp h2
              cases hl
          | some val =>
              rcases val with ⟨pref', a', p', inner', tl'⟩
              rw [h2] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              have ih := ihm2 h2
              simp [PlanarForest.append, ih]

private theorem peelLast_append_arch_clean {O : Type} (pref : PlanarForest O)
    (a : O) (p : Pol) (inner : PlanarForest O) (tl : List (ClosedLoop O)) :
    ∃ (pref' : PlanarForest O) (tl' : List (ClosedLoop O)),
      (pref.append (.arch a p inner (.empty tl))).peelLast = some (pref', a, p, inner, tl') ∧
      ForestEq (pref'.addLoops tl') (pref.addLoops tl) := by
  induction pref with
  | empty l =>
      refine ⟨.empty [], l ++ tl, ?_, ?_⟩
      · simp [PlanarForest.append, PlanarForest.addLoops, PlanarForest.peelLast]
      · simp only [PlanarForest.addLoops, List.append_nil]
        exact .empty (bagEq_append_comm l tl)
  | arch b q x y _ ihy =>
      rcases ihy with ⟨pref', tl', hpeel, hfeq⟩
      refine ⟨.arch b q x pref', tl', ?_, ?_⟩
      · simp only [PlanarForest.append]
        cases hy : y.append (.arch a p inner (.empty tl)) with
        | empty l =>
            cases y <;> simp [PlanarForest.append, PlanarForest.addLoops] at hy
        | arch c r z w =>
            rw [hy] at hpeel
            simp [PlanarForest.peelLast, hpeel]
      · exact .arch b q (forestEq_refl x) hfeq

private theorem peelLast_addLoops {O : Type} (lps : List (ClosedLoop O)) (f : PlanarForest O) :
    match f.peelLast with
    | none => (f.addLoops lps).peelLast = none
    | some (pref, a, p, inner, tl) =>
        (f.addLoops lps).peelLast = some (pref, a, p, inner, lps ++ tl) := by
  induction f with
  | empty l => simp [PlanarForest.peelLast, PlanarForest.addLoops]
  | arch b q x y _ ihy =>
      cases y with
      | empty l =>
          simp [PlanarForest.peelLast, PlanarForest.addLoops]
      | arch c r ya yb =>
          simp only [PlanarForest.peelLast, PlanarForest.addLoops] at ihy ⊢
          cases h2 : (PlanarForest.arch c r ya yb).peelLast with
          | none =>
              rw [h2] at ihy
              simp [ihy]
          | some val =>
              rcases val with ⟨pref, a, p, inner, tl⟩
              rw [h2] at ihy
              simp [ihy]

private theorem peelLast_congr {O : Type} {f₁ f₂ : PlanarForest O} (h : ForestEq f₁ f₂) :
    match f₁.peelLast, f₂.peelLast with
    | none, none => True
    | some (p1, a1, q1, i1, t1), some (p2, a2, q2, i2, t2) =>
        ForestEq p1 p2 ∧ a1 = a2 ∧ q1 = q2 ∧ ForestEq i1 i2 ∧ BagEq t1 t2
    | _, _ => False := by
  induction h with
  | empty _ => simp [PlanarForest.peelLast]
  | arch a p h1 h2 ih1 ih2 =>
      cases h2 with
      | empty hb =>
          simp [PlanarForest.peelLast]
          exact ⟨forestEq_refl _, h1, hb⟩
      | arch b q h2a h2b =>
          simp only [PlanarForest.peelLast] at ih2 ⊢
          cases hp1 : (PlanarForest.arch b q _ _).peelLast with
          | none =>
              obtain ⟨l, hl⟩ := (peelLast_eq_none_iff _).mp hp1
              cases hl
          | some v1 =>
              rcases v1 with ⟨p1, a1, q1, i1, t1⟩
              cases hp2 : (PlanarForest.arch b q _ _).peelLast with
              | none =>
                  obtain ⟨l, hl⟩ := (peelLast_eq_none_iff _).mp hp2
                  cases hl
              | some v2 =>
                  rcases v2 with ⟨p2, a2, q2, i2, t2⟩
                  rw [hp1, hp2] at ih2
                  rcases ih2 with ⟨hp, rfl, rfl, hi, ht⟩
                  exact ⟨.arch a p h1 hp, rfl, rfl, hi, ht⟩

private theorem insertCupAt_boundary_length {O : Type} (k : Nat) (a : O) (p : Pol)
    (f : PlanarForest O) :
    (insertCupAt k a p f).boundary.length = f.boundary.length + 2 := by
  induction f generalizing k with
  | empty l => cases k <;> simp [insertCupAt, PlanarForest.boundary]
  | arch b q m1 m2 ihm1 ihm2 =>
      cases k with
      | zero => simp [insertCupAt, PlanarForest.boundary]
      | succ k' =>
          simp only [insertCupAt]
          by_cases hle : k' ≤ m1.boundary.length
          · rw [if_pos hle]; simp [PlanarForest.boundary, ihm1]; omega
          · rw [if_neg hle]; simp [PlanarForest.boundary, ihm2]; omega

private theorem applyCapAt_boundary_length {O : Type} (k : Nat) (f : PlanarForest O)
    (hk : k + 2 ≤ f.boundary.length) :
    (applyCapAt k f).boundary.length + 2 = f.boundary.length := by
  induction f generalizing k with
  | empty _ => simp [PlanarForest.boundary] at hk
  | arch b q m1 m2 ihm1 ihm2 =>
      cases k with
      | zero =>
          cases m1 with
          | empty l => simp [applyCapAt, addLoops_boundary, PlanarForest.boundary]
          | arch c r m1a m1b =>
              simp [applyCapAt, append_boundary, PlanarForest.boundary]
      | succ k' =>
          simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hk
          rw [applyCapAt_succ]
          by_cases h1 : k' + 1 < m1.boundary.length
          · rw [if_pos h1]
            have ih := ihm1 k' (by omega)
            simp [PlanarForest.boundary]; omega
          · rw [if_neg h1]
            by_cases h2 : k' + 1 = m1.boundary.length
            · rw [if_pos h2]
              cases hp : m1.peelLast with
              | none =>
                  obtain ⟨l, rfl⟩ := (peelLast_eq_none_iff m1).mp hp
                  simp [PlanarForest.boundary] at h2
              | some val =>
                  rcases val with ⟨pref, c, r, inner, tl⟩
                  have hm1 := peelLast_spec m1 hp
                  subst hm1
                  simp [PlanarForest.boundary, append_boundary, addLoops_boundary]; omega
            · rw [if_neg h2]
              by_cases h3 : k' = m1.boundary.length
              · rw [if_pos h3]
                cases m2 with
                | empty _ => simp [PlanarForest.boundary] at hk; omega
                | arch c r m2a m2b =>
                    simp [PlanarForest.boundary, append_boundary]; omega
              · rw [if_neg h3]
                have ih := ihm2 (k' - m1.boundary.length - 1) (by omega)
                simp [PlanarForest.boundary]; omega

private theorem insertCupAt_congr {O : Type} (k : Nat) (a : O) (p : Pol)
    {f₁ f₂ : PlanarForest O} (h : ForestEq f₁ f₂) :
    ForestEq (insertCupAt k a p f₁) (insertCupAt k a p f₂) := by
  induction h generalizing k with
  | empty hb =>
      cases k <;> exact .arch a p (.empty .nil) (.empty hb)
  | @arch b q m1 n1 m2 n2 h1 h2 ih1 ih2 =>
      cases k with
      | zero => exact .arch a p (.empty .nil) (.arch b q h1 h2)
      | succ k' =>
          simp only [insertCupAt, forestEq_boundary h1]
          by_cases hle : k' ≤ n1.boundary.length
          · rw [if_pos hle, if_pos hle]; exact .arch b q (ih1 k') h2
          · rw [if_neg hle, if_neg hle]; exact .arch b q h1 (ih2 _)

private theorem applyCapAt_congr {O : Type} (k : Nat)
    {f₁ f₂ : PlanarForest O} (h : ForestEq f₁ f₂) :
    ForestEq (applyCapAt k f₁) (applyCapAt k f₂) := by
  induction h generalizing k with
  | empty hb => exact .empty hb
  | @arch b q m1 n1 m2 n2 h1 h2 ih1 ih2 =>
      cases k with
      | zero =>
          cases h1 with
          | empty hb =>
              exact addLoops_congr (.cons (.mk b q hb) .nil) h2
          | arch c r h1a h1b =>
              exact append_congr h1a (.arch b q h1b h2)
      | succ k' =>
          rw [applyCapAt_succ, applyCapAt_succ, forestEq_boundary h1]
          by_cases hlt : k' + 1 < n1.boundary.length
          · rw [if_pos hlt, if_pos hlt]; exact .arch b q (ih1 k') h2
          · rw [if_neg hlt, if_neg hlt]
            by_cases heq1 : k' + 1 = n1.boundary.length
            · rw [if_pos heq1, if_pos heq1]
              have hpc := peelLast_congr h1
              cases hp1 : m1.peelLast <;> cases hp2 : n1.peelLast
              · exact .arch b q h1 h2
              · rw [hp1, hp2] at hpc; exact False.elim hpc
              · rw [hp1, hp2] at hpc; exact False.elim hpc
              · rw [hp1, hp2] at hpc
                rcases hpc with ⟨hp, _, _, hi, ht⟩
                exact .arch b q (addLoops_congr ht hp) (append_congr hi h2)
            · rw [if_neg heq1, if_neg heq1]
              by_cases heq2 : k' = n1.boundary.length
              · rw [if_pos heq2, if_pos heq2]
                cases h2 with
                | empty hb => exact .arch b q h1 (.empty hb)
                | arch c r h2a h2b => exact .arch b q (append_congr h1 h2a) h2b
              · rw [if_neg heq2, if_neg heq2]
                exact .arch b q h1 (ih2 _)

/-! ## Section 2: Geometric Non-Crossing Faithfulness & Open-Wire Injectivity -/


private theorem getElem_cons_pos {α : Type} (x : α) (xs : List α) {i j : Nat}
    (h1 : i < (x :: xs).length) (h2 : i = j + 1) :
    (x :: xs)[i]'h1 = xs[j]'(by simp at h1; omega) := by
  subst h2; rfl

private theorem insertCupAt_succ {O : Type} (k : Nat) (a : O) (p : Pol)
    (b : O) (q : Pol) (m1 m2 : PlanarForest O) :
    insertCupAt (k + 1) a p (.arch b q m1 m2) =
      if k ≤ m1.boundary.length then
        .arch b q (insertCupAt k a p m1) m2
      else
        .arch b q m1 (insertCupAt (k - m1.boundary.length - 1) a p m2) := rfl

private theorem partnerIdx_lt {O : Type} (f : PlanarForest O) :
    ∀ i, i < f.boundary.length → partnerIdx f i < f.boundary.length := by
  induction f with
  | empty _ => intro i hi; simp [PlanarForest.boundary] at hi
  | arch a p m1 m2 ihm1 ihm2 =>
      intro i hi
      simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hi ⊢
      simp only [partnerIdx]
      by_cases h0 : i = 0
      · rw [if_pos h0]; omega
      · rw [if_neg h0]
        by_cases h1 : i ≤ m1.boundary.length
        · rw [if_pos h1]; have := ihm1 (i - 1) (by omega); omega
        · rw [if_neg h1]
          by_cases h2 : i = m1.boundary.length + 1
          · rw [if_pos h2]; omega
          · rw [if_neg h2]; have := ihm2 (i - m1.boundary.length - 2) (by omega); omega

private theorem partnerIdx_invol {O : Type} (f : PlanarForest O) :
    ∀ i, i < f.boundary.length → partnerIdx f (partnerIdx f i) = i := by
  induction f with
  | empty _ => intro i hi; simp [PlanarForest.boundary] at hi
  | arch a p m1 m2 ihm1 ihm2 =>
      intro i hi
      simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hi
      simp only [partnerIdx]
      by_cases h0 : i = 0
      · subst h0; simp
      · simp only [h0, ↓reduceIte]
        by_cases h1 : i ≤ m1.boundary.length
        · rw [if_pos h1]
          have hlt := partnerIdx_lt m1 (i - 1) (by omega)
          have hne0 : 1 + partnerIdx m1 (i - 1) ≠ 0 := by omega
          have hle1 : 1 + partnerIdx m1 (i - 1) ≤ m1.boundary.length := by omega
          rw [if_neg hne0, if_pos hle1]
          have hsub : 1 + partnerIdx m1 (i - 1) - 1 = partnerIdx m1 (i - 1) := by omega
          rw [hsub, ihm1 (i - 1) (by omega)]; omega
        · rw [if_neg h1]
          by_cases h2 : i = m1.boundary.length + 1
          · subst h2; simp
          · rw [if_neg h2]
            have hlt := partnerIdx_lt m2 (i - m1.boundary.length - 2) (by omega)
            have hne0 : m1.boundary.length + 2 + partnerIdx m2 (i - m1.boundary.length - 2) ≠ 0 := by omega
            have hgt1 : ¬ (m1.boundary.length + 2 + partnerIdx m2 (i - m1.boundary.length - 2) ≤ m1.boundary.length) := by omega
            have hne2 : m1.boundary.length + 2 + partnerIdx m2 (i - m1.boundary.length - 2) ≠ m1.boundary.length + 1 := by omega
            rw [if_neg hne0, if_neg hgt1, if_neg hne2]
            have hsub : m1.boundary.length + 2 + partnerIdx m2 (i - m1.boundary.length - 2) - m1.boundary.length - 2 =
                partnerIdx m2 (i - m1.boundary.length - 2) := by omega
            rw [hsub, ihm2 (i - m1.boundary.length - 2) (by omega)]; omega

private theorem partnerIdx_ne {O : Type} (f : PlanarForest O) :
    ∀ i, i < f.boundary.length → partnerIdx f i ≠ i := by
  induction f with
  | empty _ => intro i hi; simp [PlanarForest.boundary] at hi
  | arch a p m1 m2 ihm1 ihm2 =>
      intro i hi
      simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hi
      simp only [partnerIdx]
      by_cases h0 : i = 0
      · subst h0; simp
      · rw [if_neg h0]
        by_cases h1 : i ≤ m1.boundary.length
        · rw [if_pos h1]; have := ihm1 (i - 1) (by omega); omega
        · rw [if_neg h1]
          by_cases h2 : i = m1.boundary.length + 1
          · subst h2; simp
          · rw [if_neg h2]; have := ihm2 (i - m1.boundary.length - 2) (by omega); omega

private theorem partnerIdx_dual {O : Type} (f : PlanarForest O) :
    ∀ i (hi : i < f.boundary.length) (hpi : partnerIdx f i < f.boundary.length),
      f.boundary[partnerIdx f i]'hpi = dualWire (f.boundary[i]'hi) := by
  induction f with
  | empty _ => intro i hi; simp [PlanarForest.boundary] at hi
  | arch a p m1 m2 ihm1 ihm2 =>
      intro i hi hpi
      have hi' : i < m1.boundary.length + (m2.boundary.length + 1) + 1 := by
        simpa [PlanarForest.boundary] using hi
      by_cases h0 : i = 0
      · subst h0; simp [PlanarForest.boundary, partnerIdx, dualWire, flip_flip]
      · by_cases h1 : i ≤ m1.boundary.length
        · have hpi_eq : partnerIdx (.arch a p m1 m2) i = 1 + partnerIdx m1 (i - 1) := by
            simp [partnerIdx, h0, h1]
          have hlt1 : i - 1 < m1.boundary.length := by omega
          have hplt1 : partnerIdx m1 (i - 1) < m1.boundary.length := partnerIdx_lt m1 (i - 1) hlt1
          have hL : (PlanarForest.arch a p m1 m2).boundary[partnerIdx (.arch a p m1 m2) i]'hpi =
              m1.boundary[partnerIdx m1 (i - 1)]'hplt1 := by
            simp only [PlanarForest.boundary]
            have hidx : partnerIdx (.arch a p m1 m2) i = (partnerIdx m1 (i - 1)) + 1 := by omega
            simp only [hidx, List.getElem_cons_succ]
            rw [List.getElem_append_left hplt1]
          have hR : (PlanarForest.arch a p m1 m2).boundary[i]'hi = m1.boundary[i - 1]'hlt1 := by
            simp only [PlanarForest.boundary]
            obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
            simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
            exact List.getElem_append_left (by omega)
          rw [hL, hR]; exact ihm1 (i - 1) hlt1 hplt1
        · by_cases h2 : i = m1.boundary.length + 1
          · subst h2
            have hng : ¬ (m1.boundary.length + 1 ≤ m1.boundary.length) := by omega
            simp only [PlanarForest.boundary, partnerIdx, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
              hng, ↓reduceIte, List.getElem_cons_zero, List.getElem_cons_succ, dualWire]
            rw [List.getElem_append_right (by omega)]; simp
          · have hpi_eq : partnerIdx (.arch a p m1 m2) i =
                m1.boundary.length + 2 + partnerIdx m2 (i - m1.boundary.length - 2) := by
              simp [partnerIdx, h0, h1, h2]
            have hlt2 : i - m1.boundary.length - 2 < m2.boundary.length := by omega
            have hplt2 : partnerIdx m2 (i - m1.boundary.length - 2) < m2.boundary.length :=
              partnerIdx_lt m2 _ hlt2
            have hL : (PlanarForest.arch a p m1 m2).boundary[partnerIdx (.arch a p m1 m2) i]'hpi =
                m2.boundary[partnerIdx m2 (i - m1.boundary.length - 2)]'hplt2 := by
              simp only [PlanarForest.boundary]
              have hidx : partnerIdx (.arch a p m1 m2) i =
                  (m1.boundary.length + (partnerIdx m2 (i - m1.boundary.length - 2) + 1)) + 1 := by omega
              simp only [hidx, List.getElem_cons_succ]
              rw [List.getElem_append_right (by omega)]
              have hsub : m1.boundary.length + (partnerIdx m2 (i - m1.boundary.length - 2) + 1) -
                  m1.boundary.length = partnerIdx m2 (i - m1.boundary.length - 2) + 1 := by omega
              simp [hsub]
            have hR : (PlanarForest.arch a p m1 m2).boundary[i]'hi =
                m2.boundary[i - m1.boundary.length - 2]'hlt2 := by
              simp only [PlanarForest.boundary]
              obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
              simp only [List.getElem_cons_succ]
              rw [List.getElem_append_right (by omega)]
              have hsub : k - m1.boundary.length = (k + 1 - m1.boundary.length - 2) + 1 := by omega
              simp [hsub]
            rw [hL, hR]; exact ihm2 (i - m1.boundary.length - 2) hlt2 hplt2

private theorem partnerIdx_noncrossing {O : Type} (f : PlanarForest O) :
    ∀ i j, i < j → j < partnerIdx f i → partnerIdx f i < f.boundary.length →
      i < partnerIdx f j ∧ partnerIdx f j < partnerIdx f i := by
  induction f with
  | empty _ => intro i j _ _ hpi; simp [PlanarForest.boundary] at hpi
  | arch a p m1 m2 ihm1 ihm2 =>
      intro i j hij hjpi hpi
      simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hpi
      by_cases hi0 : i = 0
      · subst hi0
        simp only [partnerIdx, ↓reduceIte] at hjpi ⊢
        have hj0 : j ≠ 0 := by omega
        have hj1 : j ≤ m1.boundary.length := by omega
        rw [if_neg hj0, if_pos hj1]
        have := partnerIdx_lt m1 (j - 1) (by omega); omega
      · by_cases hi1 : i ≤ m1.boundary.length
        · simp only [partnerIdx, hi0, hi1, ↓reduceIte] at hjpi hpi ⊢
          have hlt1 := partnerIdx_lt m1 (i - 1) (by omega)
          have hj0 : j ≠ 0 := by omega
          have hj1 : j ≤ m1.boundary.length := by omega
          rw [if_neg hj0, if_pos hj1]
          have ih := ihm1 (i - 1) (j - 1) (by omega) (by omega) hlt1; omega
        · by_cases hi2 : i = m1.boundary.length + 1
          · unfold partnerIdx at hjpi; rw [if_neg hi0, if_neg hi1, if_pos hi2] at hjpi; omega
          · simp only [partnerIdx, hi0, hi1, hi2, ↓reduceIte] at hjpi hpi ⊢
            have hj0 : j ≠ 0 := by omega
            have hj1 : ¬ (j ≤ m1.boundary.length) := by omega
            have hj2 : j ≠ m1.boundary.length + 1 := by omega
            rw [if_neg hj0, if_neg hj1, if_neg hj2]
            have ih := ihm2 (i - m1.boundary.length - 2) (j - m1.boundary.length - 2)
              (by omega) (by omega) (by omega); omega

private theorem forest_isNonCrossing {O : Type} (f : PlanarForest O) :
    IsNonCrossingMatching f.boundary (partnerIdx f) :=
  ⟨partnerIdx_lt f, partnerIdx_invol f, partnerIdx_ne f,
   partnerIdx_dual f, partnerIdx_noncrossing f⟩

private theorem partnerIdx_injective_eraseLoops {O : Type} (f₁ f₂ : PlanarForest O)
    (hb : f₁.boundary = f₂.boundary)
    (hp : ∀ i, i < f₁.boundary.length → partnerIdx f₁ i = partnerIdx f₂ i) :
    f₁.eraseLoops = f₂.eraseLoops := by
  induction f₁ generalizing f₂ with
  | empty _ =>
      cases f₂ with
      | empty _ => rfl
      | arch _ _ _ _ => simp [PlanarForest.boundary] at hb
  | arch a p m1a m1b ih1a ih1b =>
      cases f₂ with
      | empty _ => simp [PlanarForest.boundary] at hb
      | arch b q m2a m2b =>
          have h0 := hp 0 (by simp [PlanarForest.boundary])
          simp [partnerIdx] at h0
          simp [PlanarForest.boundary] at hb
          rcases hb with ⟨⟨rfl, hpq⟩, hrest⟩
          have hpq' : p = q := flip_inj hpq
          subst hpq'
          have hsplit := List.append_inj hrest h0
          rcases hsplit with ⟨hba, hcons⟩
          simp only [List.cons.injEq] at hcons
          have hbb : m1b.boundary = m2b.boundary := hcons.2
          have ha_eq := ih1a m2a hba (fun i hi => by
            have h := hp (i + 1) (by simp [PlanarForest.boundary]; omega)
            simp [partnerIdx] at h
            have hle1 : i + 1 ≤ m1a.boundary.length := by omega
            have hle2 : i + 1 ≤ m2a.boundary.length := by omega
            rw [if_pos hle1, if_pos hle2] at h; omega)
          have hb_eq := ih1b m2b hbb (fun i hi => by
            have h := hp (m1a.boundary.length + 2 + i) (by simp [PlanarForest.boundary]; omega)
            simp only [partnerIdx] at h
            have hne0 : m1a.boundary.length + 2 + i ≠ 0 := by omega
            have hgt1 : ¬ (m1a.boundary.length + 2 + i ≤ m1a.boundary.length) := by omega
            have hne1 : m1a.boundary.length + 2 + i ≠ m1a.boundary.length + 1 := by omega
            rw [h0] at h
            have hgt2 : ¬ (m2a.boundary.length + 2 + i ≤ m2a.boundary.length) := by omega
            have hne2 : m2a.boundary.length + 2 + i ≠ m2a.boundary.length + 1 := by omega
            have hne0' : m2a.boundary.length + 2 + i ≠ 0 := by omega
            simp only [hne0', hgt2, hne2, ↓reduceIte] at h
            have hs2 : m2a.boundary.length + 2 + i - m2a.boundary.length - 2 = i := by omega
            rw [hs2] at h; omega)
          simp [PlanarForest.eraseLoops, ha_eq, hb_eq]

/-! ## Section 3: Commutation, Snake Lemmas, Soundness, and Planar Separations -/

private theorem insertCupAt_boundary {O : Type} (f : PlanarForest O) (a : O) (p : Pol)
    {l r : List (O × Pol)} (hb : f.boundary = l ++ r) :
    (insertCupAt l.length a p f).boundary = l ++ [(a, p.flip), (a, p)] ++ r := by
  induction f generalizing l r with
  | empty _ =>
      simp [PlanarForest.boundary] at hb
      rcases hb with ⟨rfl, rfl⟩
      simp [insertCupAt, PlanarForest.boundary]
  | arch b q m1 m2 ihm1 ihm2 =>
      cases l with
      | nil =>
          simp [PlanarForest.boundary] at hb; subst hb
          simp [insertCupAt, PlanarForest.boundary]
      | cons hd tl =>
          simp [PlanarForest.boundary] at hb
          rcases hb with ⟨rfl, hrest⟩
          simp only [List.length_cons, insertCupAt]
          by_cases hle : tl.length ≤ m1.boundary.length
          · rw [if_pos hle]
            have hsplit : ∃ r1, m1.boundary = tl ++ r1 ∧ r = r1 ++ (b, q) :: m2.boundary := by
              have := List.append_eq_append_iff.mp hrest
              rcases this with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
              · have hs0 : s = [] := by
                  have hlen := congrArg List.length hs1; simp at hlen
                  have hlen0 : s.length = 0 := by omega
                  exact List.eq_nil_of_length_eq_zero hlen0
                subst hs0; simp at hs1 hs2
                exact ⟨[], by simpa using hs1.symm, by simpa using hs2.symm⟩
              · exact ⟨s, hs1, hs2⟩
            rcases hsplit with ⟨r1, hm1, hr⟩
            simp [PlanarForest.boundary, ihm1 hm1, hr, List.append_assoc]
          · rw [if_neg hle]
            have hsplit : ∃ l2, tl = m1.boundary ++ (b, q) :: l2 ∧ m2.boundary = l2 ++ r := by
              have := List.append_eq_append_iff.mp hrest
              rcases this with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
              · cases s with
                | nil => have hlen := congrArg List.length hs1; simp at hlen; omega
                | cons sh st => simp at hs2; rcases hs2 with ⟨rfl, hm2⟩; exact ⟨st, hs1, hm2⟩
              · have hlen := congrArg List.length hs1; simp at hlen; omega
            rcases hsplit with ⟨l2, htl, hm2⟩
            have hlen : tl.length - m1.boundary.length - 1 = l2.length := by rw [htl]; simp
            rw [hlen]
            simp [PlanarForest.boundary, ihm2 hm2, htl, List.append_assoc]

private theorem applyCapAt_boundary {O : Type} (f : PlanarForest O) (a : O) (p : Pol)
    {l r : List (O × Pol)} (hb : f.boundary = l ++ [(a, p), (a, p.flip)] ++ r) :
    (applyCapAt l.length f).boundary = l ++ r := by
  induction f generalizing l r with
  | empty _ => simp [PlanarForest.boundary] at hb
  | arch b q m1 m2 ihm1 ihm2 =>
      cases l with
      | nil =>
          simp [PlanarForest.boundary] at hb
          rcases hb with ⟨⟨rfl, hpq⟩, hrest⟩
          cases m1 with
          | empty lIn =>
              simp [PlanarForest.boundary] at hrest
              simp [applyCapAt, addLoops_boundary, hrest.2]
          | arch c r1 m1a m1b =>
              simp [PlanarForest.boundary] at hrest
              rcases hrest with ⟨⟨rfl, hr1⟩, hrest2⟩
              have hr1' : r1 = q.flip := by
                have h1 : r1.flip = p.flip := hr1
                have h2 : q.flip = p := hpq
                rw [← h2] at h1
                exact flip_inj h1
              subst hr1'
              simp [applyCapAt, append_boundary, PlanarForest.boundary, hrest2]
      | cons hd tl =>
          simp [PlanarForest.boundary] at hb
          rcases hb with ⟨rfl, hrest⟩
          simp only [List.length_cons]; rw [applyCapAt_succ]
          by_cases h1 : tl.length + 1 < m1.boundary.length
          · rw [if_pos h1]
            have hsplit : ∃ r1, m1.boundary = tl ++ [(a, p), (a, p.flip)] ++ r1 ∧
                r = r1 ++ (b, q) :: m2.boundary := by
              have hrest2 : m1.boundary ++ (b, q) :: m2.boundary = (tl ++ [(a, p), (a, p.flip)]) ++ r := by
                simpa [List.append_assoc] using hrest
              have := List.append_eq_append_iff.mp hrest2
              rcases this with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
              · have hlen := congrArg List.length hs1; simp at hlen
                have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hs0
                exact ⟨[], by simpa [List.append_assoc] using hs1.symm, by simpa using hs2.symm⟩
              · exact ⟨s, by simpa [List.append_assoc] using hs1, hs2⟩
            rcases hsplit with ⟨r1, hm1, hr⟩
            simp [PlanarForest.boundary, ihm1 hm1, hr, List.append_assoc]
          · rw [if_neg h1]
            by_cases h2 : tl.length + 1 = m1.boundary.length
            · rw [if_pos h2]
              cases hp : m1.peelLast with
              | none =>
                  obtain ⟨l0, rfl⟩ := (peelLast_eq_none_iff m1).mp hp
                  simp [PlanarForest.boundary] at h2
              | some val =>
                  rcases val with ⟨pref, c, rc, inner, tl0⟩
                  have hm1 := peelLast_spec m1 hp
                  subst hm1
                  simp only [append_boundary, PlanarForest.boundary, List.append_assoc,
                    List.cons_append, List.nil_append] at hrest h2 ⊢
                  have hlen_pref : (pref.boundary ++ (c, rc.flip) :: inner.boundary).length = tl.length := by
                    simp at h2 ⊢; omega
                  have hrest' : (pref.boundary ++ (c, rc.flip) :: inner.boundary) ++ (c, rc) :: (b, q) :: m2.boundary =
                      tl ++ (a, p) :: (a, p.flip) :: r := by
                    simpa [List.append_assoc] using hrest
                  have hinj := List.append_inj hrest' hlen_pref
                  rcases hinj with ⟨htl, htail⟩
                  simp only [List.cons.injEq, Prod.mk.injEq] at htail
                  rcases htail with ⟨⟨rfl, hrc⟩, ⟨rfl, hq⟩, hr_eq⟩
                  have hrc' : rc.flip = q := by rw [hrc, hq]
                  rw [← htl, ← hr_eq, hrc']
                  simp [addLoops_boundary, List.append_assoc]
            · rw [if_neg h2]
              by_cases h3 : tl.length = m1.boundary.length
              · rw [if_pos h3]
                have hinj := List.append_inj hrest h3.symm
                rcases hinj with ⟨htl, htail⟩
                cases m2 with
                | empty _ => simp [PlanarForest.boundary] at htail
                | arch c rc m2a m2b =>
                    simp [PlanarForest.boundary] at htail
                    rcases htail with ⟨⟨rfl, hq⟩, ⟨rfl, hrc⟩, hr_eq⟩
                    have hrc' : rc = q := flip_inj (by rw [hrc, hq])
                    subst hrc'
                    simp [PlanarForest.boundary, append_boundary, htl, hr_eq, List.append_assoc]
              · rw [if_neg h3]
                have hsplit : ∃ l2, tl = m1.boundary ++ (b, q) :: l2 ∧
                    m2.boundary = l2 ++ [(a, p), (a, p.flip)] ++ r := by
                  have := List.append_eq_append_iff.mp hrest
                  rcases this with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
                  · cases s with
                    | nil => have hlen := congrArg List.length hs1; simp at hlen; omega
                    | cons sh st =>
                        simp at hs2; rcases hs2 with ⟨rfl, hm2⟩
                        exact ⟨st, hs1, by simpa [List.append_assoc] using hm2⟩
                  · have hlen := congrArg List.length hs1; simp at hlen; omega
                rcases hsplit with ⟨l2, htl, hm2⟩
                have hlen : tl.length - m1.boundary.length - 1 = l2.length := by rw [htl]; simp
                rw [hlen]
                simp [PlanarForest.boundary, ihm2 hm2, htl, List.append_assoc]

private theorem idForest_boundary {O : Type} (u : List (O × Pol)) :
    (idForest u).boundary = dualWord u ++ u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
      rcases x with ⟨a, p⟩
      simp only [idForest]
      rw [← dualWord_length xs]
      simpa [dualWord, dualWire, List.append_assoc] using insertCupAt_boundary (idForest xs) a p ih

private theorem actTerm_boundary {O : Type}
    {u v : List (O × Pol)} (t : PivTerm O (EmptySig O) u v) :
    ∀ (l r : List (O × Pol)) (f : PlanarForest O),
      f.boundary = l ++ u ++ r →
      (actTerm l.length t f).boundary = l ++ v ++ r := by
  induction t with
  | id _ => intro _ _ _ hb; exact hb
  | box b => exact Empty.elim b
  | rew hu hv _ ih => subst hu; subst hv; exact ih
  | comp _ _ ihg ihf => intro l r f hb; exact ihg l r _ (ihf l r f hb)
  | @tens u₁ v₁ u₂ v₂ f g ihf ihg =>
      intro l r d hb
      have h1 := ihf l (u₂ ++ r) d (by simpa [List.append_assoc] using hb)
      have h2 := ihg (l ++ v₁) r (actTerm l.length f d) (by simpa [List.append_assoc] using h1)
      simpa [actTerm, List.length_append, List.append_assoc] using h2
  | cup x =>
      rcases x with ⟨a, p⟩
      intro l r d hb
      simp only [List.append_nil] at hb
      simpa [actTerm, dualWire, List.append_assoc] using insertCupAt_boundary d a p hb
  | cap x =>
      rcases x with ⟨a, p⟩
      intro l r d hb
      simpa [actTerm, dualWire, List.append_nil] using applyCapAt_boundary d a p hb

private theorem insertCupAt_addLoops {O : Type} (k : Nat) (a : O) (p : Pol)
    (lps : List (ClosedLoop O)) (f : PlanarForest O) :
    insertCupAt k a p (f.addLoops lps) = (insertCupAt k a p f).addLoops lps := by
  induction f generalizing k with
  | empty l => cases k <;> rfl
  | arch b q m1 m2 ihm1 ihm2 =>
      cases k with
      | zero => rfl
      | succ k' =>
          simp only [PlanarForest.addLoops, insertCupAt]
          by_cases hle : k' ≤ m1.boundary.length
          · rw [if_pos hle, if_pos hle]; rfl
          · rw [if_neg hle, if_neg hle, ihm2]; rfl

private theorem applyCapAt_addLoops {O : Type} (k : Nat)
    (lps : List (ClosedLoop O)) (f : PlanarForest O) :
    ForestEq (applyCapAt k (f.addLoops lps)) ((applyCapAt k f).addLoops lps) := by
  induction f generalizing k with
  | empty l => exact forestEq_refl _
  | arch b q m1 m2 ihm1 ihm2 =>
      cases k with
      | zero =>
          cases m1 with
          | empty lIn =>
              simp only [PlanarForest.addLoops, applyCapAt]
              exact addLoops_comm lps [.mk b q lIn] m2
          | arch c r m1a m1b =>
              simp only [PlanarForest.addLoops, applyCapAt]
              exact append_addLoops_right lps m1a (.arch b q m1b m2)
      | succ k' =>
          simp only [PlanarForest.addLoops]; rw [applyCapAt_succ, applyCapAt_succ]
          by_cases h1 : k' + 1 < m1.boundary.length
          · rw [if_pos h1, if_pos h1]; exact forestEq_refl _
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : k' + 1 = m1.boundary.length
            · rw [if_pos h2, if_pos h2]
              cases hp : m1.peelLast with
              | none => exact forestEq_refl _
              | some val =>
                  rcases val with ⟨pref, c, r, inner, tl⟩
                  exact .arch b q (forestEq_refl _) (append_addLoops_right lps inner m2)
            · rw [if_neg h2, if_neg h2]
              by_cases h3 : k' = m1.boundary.length
              · rw [if_pos h3, if_pos h3]
                cases m2 with
                | empty l2 => exact forestEq_refl _
                | arch c r m2a m2b => exact forestEq_refl _
              · rw [if_neg h3, if_neg h3]
                exact .arch b q (forestEq_refl m1) (ihm2 _)

private theorem insertCupAt_append_left {O : Type} (k : Nat) (a : O) (p : Pol)
    (f1 f2 : PlanarForest O) (hk : k ≤ f1.boundary.length) :
    insertCupAt k a p (f1.append f2) = (insertCupAt k a p f1).append f2 := by
  induction f1 generalizing k with
  | empty l =>
      have hk0 : k = 0 := by simp [PlanarForest.boundary] at hk; omega
      subst hk0
      simp [PlanarForest.append, insertCupAt]
  | arch b q x y _ ihy =>
      cases k with
      | zero => rfl
      | succ k' =>
          simp only [PlanarForest.append, insertCupAt]
          by_cases hle : k' ≤ x.boundary.length
          · rw [if_pos hle, if_pos hle]; rfl
          · rw [if_neg hle, if_neg hle]
            simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hk
            rw [ihy (k' - x.boundary.length - 1) (by omega)]; rfl

private theorem insertCupAt_append_right {O : Type} (k : Nat) (a : O) (p : Pol)
    (f1 f2 : PlanarForest O) :
    insertCupAt (f1.boundary.length + k) a p (f1.append f2) =
      f1.append (insertCupAt k a p f2) := by
  induction f1 with
  | empty l =>
      simp only [PlanarForest.boundary, List.length_nil, Nat.zero_add, PlanarForest.append]
      exact insertCupAt_addLoops k a p l f2
  | arch b q x y _ ihy =>
      have hpos : (PlanarForest.arch b q x y).boundary.length + k =
          (x.boundary.length + 1 + (y.boundary.length + k)) + 1 := by
        simp [PlanarForest.boundary]; omega
      rw [hpos]
      simp only [PlanarForest.append, insertCupAt]
      have hgt : ¬ (x.boundary.length + 1 + (y.boundary.length + k) ≤ x.boundary.length) := by omega
      rw [if_neg hgt]
      have hsub : x.boundary.length + 1 + (y.boundary.length + k) - x.boundary.length - 1 =
          y.boundary.length + k := by omega
      rw [hsub, ihy]

private theorem applyCapAt_append_left {O : Type} (k : Nat) (f1 f2 : PlanarForest O)
    (hk : k + 2 ≤ f1.boundary.length) :
    ForestEq (applyCapAt k (f1.append f2)) ((applyCapAt k f1).append f2) := by
  induction f1 generalizing k with
  | empty _ => simp [PlanarForest.boundary] at hk
  | arch b q x y _ ihy =>
      cases k with
      | zero =>
          cases x with
          | empty lIn =>
              simp only [PlanarForest.append, applyCapAt]
              exact forestEq_symm (append_addLoops_left [.mk b q lIn] y f2)
          | arch c r xa xb =>
              simp only [PlanarForest.append, applyCapAt]
              exact forestEq_symm (append_assoc_forest xa (.arch b q xb y) f2)
      | succ k' =>
          simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hk
          simp only [PlanarForest.append]; rw [applyCapAt_succ, applyCapAt_succ]
          by_cases h1 : k' + 1 < x.boundary.length
          · rw [if_pos h1, if_pos h1]; exact forestEq_refl _
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : k' + 1 = x.boundary.length
            · rw [if_pos h2, if_pos h2]
              cases hx : x.peelLast with
              | none => exact forestEq_refl _
              | some val =>
                  rcases val with ⟨pref, c, r, inner, tl⟩
                  exact .arch b q (forestEq_refl _) (forestEq_symm (append_assoc_forest inner y f2))
            · rw [if_neg h2, if_neg h2]
              by_cases h3 : k' = x.boundary.length
              · rw [if_pos h3, if_pos h3]
                cases y with
                | empty _ => simp [PlanarForest.boundary] at hk; omega
                | arch c r ya yb => exact forestEq_refl _
              · rw [if_neg h3, if_neg h3]
                exact .arch b q (forestEq_refl x) (ihy (k' - x.boundary.length - 1) (by omega))

private theorem applyCapAt_append_right {O : Type} (k : Nat) (f1 f2 : PlanarForest O) :
    ForestEq (applyCapAt (f1.boundary.length + k) (f1.append f2))
      (f1.append (applyCapAt k f2)) := by
  induction f1 with
  | empty l =>
      simp only [PlanarForest.boundary, List.length_nil, Nat.zero_add, PlanarForest.append]
      exact applyCapAt_addLoops k l f2
  | arch b q x y _ ihy =>
      have hpos : (PlanarForest.arch b q x y).boundary.length + k =
          (x.boundary.length + 1 + (y.boundary.length + k)) + 1 := by
        simp [PlanarForest.boundary]; omega
      rw [hpos]
      simp only [PlanarForest.append]; rw [applyCapAt_succ]
      have h1 : ¬ (x.boundary.length + 1 + (y.boundary.length + k) + 1 < x.boundary.length) := by omega
      have h2 : ¬ (x.boundary.length + 1 + (y.boundary.length + k) + 1 = x.boundary.length) := by omega
      have h3 : ¬ (x.boundary.length + 1 + (y.boundary.length + k) = x.boundary.length) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3]
      have hsub : x.boundary.length + 1 + (y.boundary.length + k) - x.boundary.length - 1 =
          y.boundary.length + k := by omega
      rw [hsub]
      exact .arch b q (forestEq_refl x) ihy

private theorem applyCapAt_append_seam_clean {O : Type} (f1 : PlanarForest O)
    (b : O) (q : Pol) (m2a m2b : PlanarForest O) :
    match f1.peelLast with
    | none => True
    | some (pref, c, r, inner, tl) =>
        ForestEq (applyCapAt (f1.boundary.length - 1) (f1.append (.arch b q m2a m2b)))
          (pref.append (.arch c r (inner.append m2a) (m2b.addLoops tl))) := by
  cases hp : f1.peelLast with
  | none => trivial
  | some val =>
      rcases val with ⟨pref, c, r, inner, tl⟩
      have hf1 := peelLast_spec f1 hp
      rw [hf1]
      have hlen : (pref.append (.arch c r inner (.empty tl))).boundary.length - 1 =
          pref.boundary.length + (inner.boundary.length + 1) := by
        simp [append_boundary, PlanarForest.boundary]
      rw [hlen]
      refine forestEq_trans (applyCapAt_congr _ (append_assoc_forest pref _ _)) ?_
      refine forestEq_trans (applyCapAt_append_right _ pref _) ?_
      simp only [PlanarForest.append, PlanarForest.addLoops]
      rw [applyCapAt_succ]
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
      exact append_congr (forestEq_refl pref) (.arch c r (forestEq_refl _) (forestEq_refl _))

private theorem insertCupAt_insertCupAt {O : Type} (k j : Nat) (a b : O) (p q : Pol)
    (f : PlanarForest O) (hkj : k ≤ j) (hj : j ≤ f.boundary.length) :
    insertCupAt (j + 2) b q (insertCupAt k a p f) =
      insertCupAt k a p (insertCupAt j b q f) := by
  induction f generalizing k j with
  | empty l =>
      have hj0 : j = 0 := by simp [PlanarForest.boundary] at hj; omega
      have hk0 : k = 0 := by omega
      subst hj0; subst hk0
      simp [insertCupAt, PlanarForest.boundary]
  | arch c r m1 m2 ihm1 ihm2 =>
      cases k with
      | zero => simp [insertCupAt, PlanarForest.boundary]
      | succ k' =>
          cases j with
          | zero => omega
          | succ j' =>
              simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hj
              simp only [insertCupAt]
              by_cases h1 : k' ≤ m1.boundary.length
              · rw [if_pos h1]
                by_cases h2 : j' ≤ m1.boundary.length
                · rw [if_pos h2]
                  simp only [insertCupAt, insertCupAt_boundary_length]
                  rw [if_pos (by omega), if_pos (by omega), ihm1 k' j' (by omega) h2]
                · rw [if_neg h2]
                  simp only [insertCupAt, insertCupAt_boundary_length]
                  rw [if_neg (by omega), if_pos h1]
                  have hsub : j' + 2 - (m1.boundary.length + 2) - 1 = j' - m1.boundary.length - 1 := by omega
                  rw [hsub]
              · rw [if_neg h1]
                have h2 : ¬ (j' ≤ m1.boundary.length) := by omega
                rw [if_neg h2]
                simp only [insertCupAt]
                rw [if_neg (by omega), if_neg h1]
                have hsub : j' + 2 - m1.boundary.length - 1 = (j' - m1.boundary.length - 1) + 2 := by omega
                rw [hsub, ihm2 (k' - m1.boundary.length - 1) (j' - m1.boundary.length - 1) (by omega) (by omega)]

private theorem snake_left_forest {O : Type} (k : Nat) (a : O) (p : Pol) (f : PlanarForest O)
    (hk : k < f.boundary.length) :
    ForestEq (applyCapAt k (insertCupAt (k + 1) a p f)) f := by
  induction f generalizing k with
  | empty _ => simp [PlanarForest.boundary] at hk
  | arch b q m1 m2 ihm1 ihm2 =>
      cases k with
      | zero =>
          simp [insertCupAt, applyCapAt, PlanarForest.append, addLoops_nil, forestEq_refl]
      | succ k' =>
          simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hk
          simp only [insertCupAt]
          by_cases h1 : k' + 1 ≤ m1.boundary.length
          · rw [if_pos h1]
            rw [applyCapAt_succ]; simp only [insertCupAt_boundary_length]
            rw [if_pos (by omega)]
            exact .arch b q (ihm1 k' (by omega)) (forestEq_refl m2)
          · rw [if_neg h1]
            by_cases h2 : k' = m1.boundary.length
            · have hsub : k' + 1 - m1.boundary.length - 1 = 0 := by omega
              rw [hsub]
              simp only [insertCupAt]; rw [applyCapAt_succ]
              rw [if_neg (by omega), if_neg (by omega), if_pos h2]
              simp only [append_empty_right]
              exact forestEq_refl _
            · rw [applyCapAt_succ]
              rw [if_neg (by omega), if_neg (by omega), if_neg h2]
              have hsub : k' + 1 - m1.boundary.length - 1 = (k' - m1.boundary.length - 1) + 1 := by omega
              rw [hsub]
              exact .arch b q (forestEq_refl m1) (ihm2 (k' - m1.boundary.length - 1) (by omega))

private theorem snake_right_forest {O : Type} (k : Nat) (a : O) (p : Pol) (f : PlanarForest O)
    (hk : k < f.boundary.length) (hget : f.boundary[k]'hk = (a, p)) :
    ForestEq (applyCapAt (k + 1) (insertCupAt k a p.flip f)) f := by
  induction f generalizing k with
  | empty _ => simp [PlanarForest.boundary] at hk
  | arch b q m1 m2 ihm1 ihm2 =>
      cases k with
      | zero =>
          simp [PlanarForest.boundary] at hget
          rcases hget with ⟨rfl, rfl⟩
          simp only [insertCupAt]
          rw [applyCapAt_succ]
          simp [PlanarForest.boundary, PlanarForest.append, addLoops_nil, flip_flip, forestEq_refl]
      | succ k' =>
          simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hk
          simp only [insertCupAt]
          by_cases h1 : k' ≤ m1.boundary.length
          · rw [if_pos h1]
            rw [applyCapAt_succ]; simp only [insertCupAt_boundary_length]
            by_cases hlt : k' < m1.boundary.length
            · rw [if_pos (by omega)]
              have hget1 : m1.boundary[k']'hlt = (a, p) := by
                simpa [PlanarForest.boundary, List.getElem_append_left hlt] using hget
              exact .arch b q (ihm1 k' hlt hget1) (forestEq_refl m2)
            · have heq : k' = m1.boundary.length := by omega
              rw [if_neg (by omega), if_pos (by omega)]
              have hget_bq : (b, q) = (a, p) := by
                simp only [PlanarForest.boundary, List.getElem_cons_succ] at hget
                rw [List.getElem_append_right (by omega)] at hget
                have hsub : k' - m1.boundary.length = 0 := by omega
                simpa [hsub] using hget
              rcases hget_bq with ⟨rfl, rfl⟩
              have hins : insertCupAt m1.boundary.length a p.flip m1 =
                  m1.append (.arch a p.flip (.empty []) (.empty [])) := by
                have := insertCupAt_append_right 0 a p.flip m1 (.empty [])
                simpa [append_empty_right, insertCupAt] using this
              rw [heq, hins]
              rcases peelLast_append_arch_clean m1 a p.flip (.empty []) [] with ⟨pref', tl', hpeel, hfeq⟩
              rw [hpeel]
              simp only [PlanarForest.append, addLoops_nil]
              exact .arch a p (forestEq_trans hfeq (by rw [addLoops_nil]; exact forestEq_refl m1)) (forestEq_refl m2)
          · rw [if_neg h1]
            rw [applyCapAt_succ]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            have hlt2 : k' - m1.boundary.length - 1 < m2.boundary.length := by omega
            have hget2 : m2.boundary[k' - m1.boundary.length - 1]'hlt2 = (a, p) := by
              simp only [PlanarForest.boundary, List.getElem_cons_succ] at hget
              rw [List.getElem_append_right (by omega)] at hget
              have hsub : k' - m1.boundary.length = (k' - m1.boundary.length - 1) + 1 := by omega
              have hget' : ((b, q) :: m2.boundary)[(k' - m1.boundary.length - 1) + 1]'(by simp; omega) = (a, p) := by
                exact Eq.trans (by congr 1; exact hsub.symm) hget
              simpa using hget'
            have hsub2 : k' + 1 - m1.boundary.length - 1 = (k' - m1.boundary.length - 1) + 1 := by omega
            rw [hsub2]
            exact .arch b q (forestEq_refl m1) (ihm2 (k' - m1.boundary.length - 1) hlt2 hget2)

private theorem peelLast_insertCupAt_lt {O : Type} (m : PlanarForest O) (k : Nat) (a : O) (p : Pol)
    (pref : PlanarForest O) (c : O) (r : Pol) (inner : PlanarForest O) (tl : List (ClosedLoop O))
    (hp : m.peelLast = some (pref, c, r, inner, tl)) (hk : k < m.boundary.length) :
    (k ≤ pref.boundary.length →
      ∃ pref' tl',
        (insertCupAt k a p m).peelLast = some (pref', c, r, inner, tl') ∧
        ForestEq (pref'.addLoops tl') ((insertCupAt k a p pref).addLoops tl)) ∧
    (pref.boundary.length < k →
      ∃ pref' tl',
        (insertCupAt k a p m).peelLast =
          some (pref', c, r, insertCupAt (k - pref.boundary.length - 1) a p inner, tl') ∧
        ForestEq (pref'.addLoops tl') (pref.addLoops tl)) := by
  have hm := peelLast_spec m hp
  subst hm
  simp only [append_boundary, PlanarForest.boundary, List.length_append, List.length_cons,
    List.length_nil] at hk
  constructor
  · intro hle
    rw [insertCupAt_append_left k a p pref (.arch c r inner (.empty tl)) hle]
    exact peelLast_append_arch_clean (insertCupAt k a p pref) c r inner tl
  · intro hgt
    have hk_eq : k = pref.boundary.length + (k - pref.boundary.length) := by omega
    rw [hk_eq, insertCupAt_append_right]
    have hpos : k - pref.boundary.length = (k - pref.boundary.length - 1) + 1 := by omega
    rw [hpos]
    simp only [insertCupAt]
    rw [if_pos (by omega)]
    rcases peelLast_append_arch_clean pref c r (insertCupAt (k - pref.boundary.length - 1) a p inner) tl with ⟨pref', tl', hpeel, hfeq⟩
    exact ⟨pref', tl', by simpa using hpeel, hfeq⟩

private theorem applyCapAt_insertCupAt_right {O : Type} (k j : Nat) (a : O) (p : Pol)
    (f : PlanarForest O) (hkj : k ≤ j) (hj : j + 2 ≤ f.boundary.length) :
    ForestEq (applyCapAt (j + 2) (insertCupAt k a p f))
      (insertCupAt k a p (applyCapAt j f)) := by
  induction f generalizing k j with
  | empty _ => simp [PlanarForest.boundary] at hj
  | arch b q m1 m2 ihm1 ihm2 =>
      cases k with
      | zero =>
          simp only [insertCupAt]
          rw [applyCapAt_succ]
          simp only [PlanarForest.boundary, List.length_nil]
          have h1 : ¬ (j + 1 + 1 < 0) := by omega
          have h2 : ¬ (j + 1 + 1 = 0) := by omega
          have h3 : ¬ (j + 1 = 0) := by omega
          simp only [h1, h2, h3, ↓reduceIte]
          have hsub : j + 1 - 0 - 1 = j := by omega
          rw [hsub]
          exact forestEq_refl _
      | succ k' =>
          cases j with
          | zero => omega
          | succ j' =>
              simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hj
              simp only [insertCupAt]
              by_cases hk1 : k' ≤ m1.boundary.length
              · rw [if_pos hk1]
                rw [applyCapAt_succ, applyCapAt_succ]; simp only [insertCupAt_boundary_length]
                by_cases hj1 : j' + 1 < m1.boundary.length
                · rw [if_pos (by omega), if_pos hj1]
                  simp only [insertCupAt]
                  have hlen := applyCapAt_boundary_length j' m1 (by omega)
                  have hk_lt : k' ≤ (applyCapAt j' m1).boundary.length := by omega
                  rw [if_pos hk_lt]
                  exact .arch b q (ihm1 k' j' (by omega) (by omega)) (forestEq_refl m2)
                · rw [if_neg (by omega), if_neg hj1]
                  by_cases hj2 : j' + 1 = m1.boundary.length
                  · rw [if_pos (by omega), if_pos hj2]
                    cases hp : m1.peelLast with
                    | none =>
                        obtain ⟨l, rfl⟩ := (peelLast_eq_none_iff m1).mp hp
                        simp [PlanarForest.boundary] at hj2
                    | some val =>
                        rcases val with ⟨pref, c, r, inner, tl⟩
                        have hm1_spec := peelLast_spec m1 hp
                        have hm1_len : m1.boundary.length =
                            pref.boundary.length + inner.boundary.length + 2 := by
                          rw [hm1_spec]; simp [append_boundary, PlanarForest.boundary]; omega
                        have hpl := peelLast_insertCupAt_lt m1 k' a p pref c r inner tl hp (by omega)
                        simp only [insertCupAt, addLoops_boundary]
                        by_cases hkp : k' ≤ pref.boundary.length
                        · rcases hpl.1 hkp with ⟨pref', tl', hpeel', hfeq⟩
                          rw [hpeel', if_pos hkp]
                          rw [insertCupAt_addLoops]
                          exact .arch b q hfeq (forestEq_refl _)
                        · rcases hpl.2 (by omega) with ⟨pref', tl', hpeel', hfeq⟩
                          rw [hpeel', if_neg hkp]
                          rw [insertCupAt_append_left (k' - pref.boundary.length - 1) a p inner m2 (by omega)]
                          exact .arch b q hfeq (forestEq_refl _)
                  · rw [if_neg (by omega), if_neg hj2]
                    by_cases hj3 : j' = m1.boundary.length
                    · rw [if_pos (by omega), if_pos hj3]
                      cases m2 with
                      | empty _ => simp [PlanarForest.boundary] at hj; omega
                      | arch c r m2a m2b =>
                          simp only [insertCupAt, append_boundary, List.length_append]
                          rw [if_pos (by omega), insertCupAt_append_left k' a p m1 m2a hk1]
                          exact forestEq_refl _
                    · rw [if_neg (by omega), if_neg hj3]
                      simp only [insertCupAt]
                      rw [if_pos hk1]
                      have hsub : j' + 2 - (m1.boundary.length + 2) - 1 = j' - m1.boundary.length - 1 := by omega
                      rw [hsub]
                      exact forestEq_refl _
              · rw [if_neg hk1]
                rw [applyCapAt_succ, applyCapAt_succ]
                have hj1 : ¬ (j' + 1 < m1.boundary.length) := by omega
                have hj2 : ¬ (j' + 1 = m1.boundary.length) := by omega
                have hj3 : ¬ (j' = m1.boundary.length) := by omega
                rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                rw [if_neg hj1, if_neg hj2, if_neg hj3]
                simp only [insertCupAt]
                rw [if_neg hk1]
                have hsub : j' + 2 - m1.boundary.length - 1 = (j' - m1.boundary.length - 1) + 2 := by omega
                rw [hsub]
                exact .arch b q (forestEq_refl m1)
                  (ihm2 (k' - m1.boundary.length - 1) (j' - m1.boundary.length - 1) (by omega) (by omega))

private theorem applyCapAt_insertCupAt_left {O : Type} (j k : Nat) (a : O) (p : Pol)
    (f : PlanarForest O) (hjk : j + 2 ≤ k) (hk : k ≤ f.boundary.length) :
    ForestEq (applyCapAt j (insertCupAt k a p f))
      (insertCupAt (k - 2) a p (applyCapAt j f)) := by
  induction f generalizing j k with
  | empty _ => simp [PlanarForest.boundary] at hk; omega
  | arch b q m1 m2 ihm1 ihm2 =>
      cases j with
      | zero =>
          cases k with
          | zero => omega
          | succ k' =>
              cases k' with
              | zero => omega
              | succ k'' =>
                  simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hk
                  simp only [insertCupAt]
                  have hsub : k'' + 1 + 1 - 2 = k'' := by omega
                  rw [hsub]
                  cases m1 with
                  | empty lIn =>
                      simp only [PlanarForest.boundary, List.length_nil] at hk ⊢
                      have hneg : ¬ (k'' + 1 ≤ 0) := by omega
                      simp only [hneg, ↓reduceIte, applyCapAt]
                      have hsub2 : k'' + 1 - 0 - 1 = k'' := by omega
                      rw [hsub2, insertCupAt_addLoops]
                      exact forestEq_refl _
                  | arch c r m1a m1b =>
                      simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hk ⊢
                      by_cases hk1 : k'' + 1 ≤ m1a.boundary.length + 1 + m1b.boundary.length + 1
                      · have hk1' : k'' + 1 ≤ m1a.boundary.length + (m1b.boundary.length + 1) + 1 := by omega
                        simp only [hk1', ↓reduceIte, insertCupAt, applyCapAt]
                        by_cases hka : k'' ≤ m1a.boundary.length
                        · rw [if_pos hka, insertCupAt_append_left k'' a p m1a (.arch b q m1b m2) hka]
                          exact forestEq_refl _
                        · rw [if_neg hka]
                          have hk_eq : k'' = m1a.boundary.length + (k'' - m1a.boundary.length) := by omega
                          have hrw : insertCupAt k'' a p (m1a.append (.arch b q m1b m2)) =
                              m1a.append (insertCupAt (k'' - m1a.boundary.length) a p (.arch b q m1b m2)) := by
                            have h1 := insertCupAt_append_right (k'' - m1a.boundary.length) a p m1a (.arch b q m1b m2)
                            rwa [← hk_eq] at h1
                          rw [hrw]
                          have hpos : k'' - m1a.boundary.length = (k'' - m1a.boundary.length - 1) + 1 := by omega
                          rw [hpos]
                          simp only [insertCupAt]
                          rw [if_pos (by omega)]
                          exact forestEq_refl _
                      · have hk1' : ¬ (k'' + 1 ≤ m1a.boundary.length + (m1b.boundary.length + 1) + 1) := by omega
                        simp only [hk1', ↓reduceIte, applyCapAt]
                        have hk_eq : k'' = m1a.boundary.length + (k'' - m1a.boundary.length) := by omega
                        have hrw : insertCupAt k'' a p (m1a.append (.arch b q m1b m2)) =
                            m1a.append (insertCupAt (k'' - m1a.boundary.length) a p (.arch b q m1b m2)) := by
                          have h1 := insertCupAt_append_right (k'' - m1a.boundary.length) a p m1a (.arch b q m1b m2)
                          rwa [← hk_eq] at h1
                        rw [hrw]
                        have hpos : k'' - m1a.boundary.length = (k'' - m1a.boundary.length - 1) + 1 := by omega
                        rw [hpos]
                        simp only [insertCupAt]
                        rw [if_neg (by omega)]
                        have hsub2 : k'' - m1a.boundary.length - 1 - m1b.boundary.length - 1 =
                            k'' + 1 - (m1a.boundary.length + (m1b.boundary.length + 1) + 1) - 1 := by omega
                        rw [hsub2]
                        exact forestEq_refl _
      | succ j' =>
          cases k with
          | zero => omega
          | succ k' =>
              simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hk
              have hsubk : k' + 1 - 2 = (k' - 2) + 1 := by omega
              rw [hsubk]
              simp only [insertCupAt]
              by_cases hk1 : k' ≤ m1.boundary.length
              · rw [if_pos hk1]
                rw [applyCapAt_succ, applyCapAt_succ]; simp only [insertCupAt_boundary_length]
                have hj1 : j' + 1 < m1.boundary.length := by omega
                rw [if_pos (by omega), if_pos hj1]
                simp only [insertCupAt]
                have hlen := applyCapAt_boundary_length j' m1 (by omega)
                rw [if_pos (by omega)]
                exact .arch b q (ihm1 j' k' (by omega) hk1) (forestEq_refl m2)
              · rw [if_neg hk1]
                rw [applyCapAt_succ, applyCapAt_succ]
                by_cases hj1 : j' + 1 < m1.boundary.length
                · rw [if_pos hj1, if_pos hj1]
                  simp only [insertCupAt]
                  have hlen := applyCapAt_boundary_length j' m1 (by omega)
                  rw [if_neg (by omega)]
                  have hsub2 : k' - 2 - (applyCapAt j' m1).boundary.length - 1 =
                      k' - m1.boundary.length - 1 := by omega
                  rw [hsub2]
                  exact forestEq_refl _
                · rw [if_neg hj1, if_neg hj1]
                  by_cases hj2 : j' + 1 = m1.boundary.length
                  · rw [if_pos hj2, if_pos hj2]
                    cases hp : m1.peelLast with
                    | none =>
                        obtain ⟨l, rfl⟩ := (peelLast_eq_none_iff m1).mp hp
                        simp [PlanarForest.boundary] at hj2
                    | some val =>
                        rcases val with ⟨pref, c, r, inner, tl⟩
                        have hm1 := peelLast_spec m1 hp
                        have hm1_len : m1.boundary.length =
                            pref.boundary.length + inner.boundary.length + 2 := by
                          rw [hm1]; simp [append_boundary, PlanarForest.boundary]; omega
                        simp only [insertCupAt, addLoops_boundary]
                        rw [if_neg (by omega)]
                        have hsub2 : k' - 2 - pref.boundary.length - 1 =
                            inner.boundary.length + (k' - m1.boundary.length - 1) := by omega
                        rw [hsub2, insertCupAt_append_right]
                        exact forestEq_refl _
                  · rw [if_neg hj2, if_neg hj2]
                    by_cases hj3 : j' = m1.boundary.length
                    · rw [if_pos hj3, if_pos hj3]
                      cases m2 with
                      | empty _ => simp [PlanarForest.boundary] at hk; omega
                      | arch c r m2a m2b =>
                          simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hk
                          have hpos : k' - m1.boundary.length - 1 = (k' - m1.boundary.length - 2) + 1 := by omega
                          rw [hpos]
                          simp only [insertCupAt, append_boundary, List.length_append]
                          by_cases hka : k' - m1.boundary.length - 2 ≤ m2a.boundary.length
                          · rw [if_pos hka, if_pos (by omega)]
                            have hsub2 : k' - 2 = m1.boundary.length + (k' - m1.boundary.length - 2) := by omega
                            rw [hsub2, insertCupAt_append_right]
                            exact forestEq_refl _
                          · have hneg2 : ¬ (k' - 2 ≤ m1.boundary.length + m2a.boundary.length) := by omega
                            simp only [hka, hneg2, ↓reduceIte]
                            have hsub2 : k' - 2 - (m1.boundary.length + m2a.boundary.length) - 1 =
                                k' - m1.boundary.length - 2 - m2a.boundary.length - 1 := by omega
                            rw [hsub2]
                            exact forestEq_refl _
                    · rw [if_neg hj3, if_neg hj3]
                      simp only [insertCupAt]
                      rw [if_neg (by omega)]
                      have hsub2 : k' - 2 - m1.boundary.length - 1 =
                          (k' - m1.boundary.length - 1) - 2 := by omega
                      rw [hsub2]
                      exact .arch b q (forestEq_refl m1)
                        (ihm2 (j' - m1.boundary.length - 1) (k' - m1.boundary.length - 1) (by omega) (by omega))

private theorem peelLast_append_some {O : Type} (f1 f2 : PlanarForest O)
    (p2 : PlanarForest O) (c : O) (r : Pol) (inner : PlanarForest O) (tl : List (ClosedLoop O))
    (hp : f2.peelLast = some (p2, c, r, inner, tl)) :
    ∃ p' tl',
      (f1.append f2).peelLast = some (p', c, r, inner, tl') ∧
      ForestEq (p'.addLoops tl') ((f1.append p2).addLoops tl) := by
  induction f1 with
  | empty l =>
      simp only [PlanarForest.append]
      have h := peelLast_addLoops l f2
      rw [hp] at h
      refine ⟨p2, l ++ tl, h, ?_⟩
      rw [addLoops_addLoops]; exact addLoops_congr (bagEq_append_comm l tl) (forestEq_refl p2)
  | arch b q x y _ ihy =>
      rcases ihy with ⟨p', tl', hpeel, hfeq⟩
      refine ⟨.arch b q x p', tl', ?_, ?_⟩
      · simp only [PlanarForest.append]
        cases hy : y.append f2 with
        | empty _ =>
            rw [hy] at hpeel; simp [PlanarForest.peelLast] at hpeel
        | arch _ _ _ _ =>
            rw [hy] at hpeel
            simp [PlanarForest.peelLast, hpeel]
      · exact .arch b q (forestEq_refl x) hfeq

private theorem applyCapAt_applyCapAt {O : Type} (k j : Nat) (f : PlanarForest O)
    (hkj : k + 2 ≤ j) (hj : j + 2 ≤ f.boundary.length)
    (hmk : f.boundary[k]'(by omega) = dualWire (f.boundary[k + 1]'(by omega)))
    (hmj : f.boundary[j]'(by omega) = dualWire (f.boundary[j + 1]'(by omega))) :
    ForestEq (applyCapAt (j - 2) (applyCapAt k f))
      (applyCapAt k (applyCapAt j f)) := by
  induction f generalizing k j with
  | empty _ => simp [PlanarForest.boundary] at hj
  | arch b q m1 m2 ihm1 ihm2 =>
      cases k with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              cases j' with
              | zero => omega
              | succ j'' =>
                  simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hj
                  have hsub : j'' + 1 + 1 - 2 = j'' := by omega
                  rw [hsub]
                  cases m1 with
                  | empty lIn =>
                      simp only [PlanarForest.boundary, List.length_nil] at hj
                      rw [applyCapAt_succ]
                      simp only [applyCapAt, PlanarForest.boundary, List.length_nil]
                      have hn1 : ¬ (j'' + 1 + 1 < 0) := by omega
                      have hn2 : ¬ (j'' + 1 + 1 = 0) := by omega
                      have hn3 : ¬ (j'' + 1 = 0) := by omega
                      simp only [hn1, hn2, hn3, ↓reduceIte, applyCapAt]
                      have hsub2 : j'' + 1 - 0 - 1 = j'' := by omega
                      rw [hsub2]
                      exact applyCapAt_addLoops j'' [.mk b q lIn] m2
                  | arch c r m1a m1b =>
                      have hcr : c = b ∧ r = q.flip := by
                        simp [PlanarForest.boundary, dualWire, flip_flip] at hmk
                        exact ⟨hmk.1.symm, hmk.2.symm⟩
                      rcases hcr with ⟨hc_eq, hr_eq⟩
                      subst c; subst r
                      simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hj
                      rw [applyCapAt_succ]
                      simp only [applyCapAt, PlanarForest.boundary, List.length_cons, List.length_append]
                      by_cases hj1 : j'' + 1 + 1 < m1a.boundary.length + 1 + m1b.boundary.length + 1
                      · rw [if_pos (by omega)]
                        rw [applyCapAt_succ]
                        by_cases ha1 : j'' + 1 < m1a.boundary.length
                        · rw [if_pos ha1]
                          exact applyCapAt_append_left j'' m1a (.arch b q m1b m2) (by omega)
                        · rw [if_neg ha1]
                          by_cases ha2 : j'' + 1 = m1a.boundary.length
                          · rw [if_pos ha2]
                            cases hpa : m1a.peelLast with
                            | none =>
                                obtain ⟨l, rfl⟩ := (peelLast_eq_none_iff m1a).mp hpa
                                simp [PlanarForest.boundary] at ha2
                            | some val =>
                                rcases val with ⟨pref, d, s, inner, tl⟩
                                have hds : d = b ∧ s = q := by
                                  have hm1a := peelLast_spec m1a hpa
                                  have hlen_p : (pref.boundary ++ (d, s.flip) :: inner.boundary).length = j'' := by
                                    rw [hm1a] at ha2
                                    simp [append_boundary, PlanarForest.boundary] at ha2 ⊢
                                    omega
                                  have hb_eq : (PlanarForest.arch b q (.arch b q.flip m1a m1b) m2).boundary =
                                      [(b, q.flip), (b, q)] ++
                                      (pref.boundary ++ (d, s.flip) :: inner.boundary) ++
                                      [(d, s), (b, q.flip)] ++ (m1b.boundary ++ (b, q) :: m2.boundary) := by
                                    rw [hm1a]
                                    simp [PlanarForest.boundary, append_boundary, flip_flip, List.append_assoc]
                                  have hget_j : (PlanarForest.arch b q (.arch b q.flip m1a m1b) m2).boundary[j'' + 2]'(by simp [PlanarForest.boundary]; omega) = (d, s) := by
                                    have hpre : ([(b, q.flip), (b, q)] ++ (pref.boundary ++ (d, s.flip) :: inner.boundary)).length = j'' + 2 := by
                                      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_p ⊢; omega
                                    have hbm : (PlanarForest.arch b q (.arch b q.flip m1a m1b) m2).boundary =
                                        ([(b, q.flip), (b, q)] ++ (pref.boundary ++ (d, s.flip) :: inner.boundary)) ++
                                        (d, s) :: ((b, q.flip) :: (m1b.boundary ++ (b, q) :: m2.boundary)) := by
                                      simpa [List.append_assoc] using hb_eq
                                    exact getElem_append_mid_eq _ (d, s) _ hbm hpre.symm (by simp [PlanarForest.boundary]; omega)
                                  have hget_j1 : (PlanarForest.arch b q (.arch b q.flip m1a m1b) m2).boundary[j'' + 3]'(by simp [PlanarForest.boundary]; omega) = (b, q.flip) := by
                                    have hpre : ([(b, q.flip), (b, q)] ++ (pref.boundary ++ (d, s.flip) :: inner.boundary) ++ [(d, s)]).length = j'' + 3 := by
                                      simp only [List.length_append, List.length_cons, List.length_nil] at hlen_p ⊢; omega
                                    have hbm : (PlanarForest.arch b q (.arch b q.flip m1a m1b) m2).boundary =
                                        ([(b, q.flip), (b, q)] ++ (pref.boundary ++ (d, s.flip) :: inner.boundary) ++ [(d, s)]) ++
                                        (b, q.flip) :: (m1b.boundary ++ (b, q) :: m2.boundary) := by
                                      simpa [List.append_assoc] using hb_eq
                                    exact getElem_append_mid_eq _ (b, q.flip) _ hbm hpre.symm (by simp [PlanarForest.boundary]; omega)
                                  rw [hget_j, hget_j1] at hmj
                                  simp [dualWire, flip_flip] at hmj
                                  exact hmj
                                rcases hds with ⟨hd_eq, hs_eq⟩
                                subst d; subst s
                                have hseam := applyCapAt_append_seam_clean m1a b q m1b m2
                                rw [hpa] at hseam
                                have hjj : j'' = m1a.boundary.length - 1 := by omega
                                rw [hjj]
                                refine forestEq_trans hseam ?_
                                refine forestEq_trans (append_addLoops_right tl pref (.arch b q (inner.append m1b) m2)) ?_
                                simp only [applyCapAt]; exact forestEq_symm (append_addLoops_left tl pref (.arch b q (inner.append m1b) m2))
                          · rw [if_neg ha2]
                            by_cases ha3 : j'' = m1a.boundary.length
                            · rw [if_pos ha3]
                              cases m1b with
                              | empty _ => simp [PlanarForest.boundary] at hj1; omega
                              | arch d s m1ba m1bb =>
                                  have hjj : j'' = m1a.boundary.length + 0 := by omega
                                  rw [hjj]
                                  refine forestEq_trans (applyCapAt_append_right 0 m1a (.arch b q (.arch d s m1ba m1bb) m2)) ?_
                                  simp only [applyCapAt]
                                  exact forestEq_symm (append_assoc_forest m1a m1ba (.arch b q m1bb m2))
                            · rw [if_neg ha3]
                              have hjj : j'' = m1a.boundary.length + (j'' - m1a.boundary.length) := by omega
                              rw [hjj]
                              refine forestEq_trans (applyCapAt_append_right (j'' - m1a.boundary.length) m1a (.arch b q m1b m2)) ?_
                              have hpos : j'' - m1a.boundary.length = (j'' - m1a.boundary.length - 1) + 1 := by omega
                              rw [hpos]
                              rw [applyCapAt_succ]
                              rw [if_pos (by omega)]
                              simp only [applyCapAt]
                              have hsub : m1a.boundary.length + (j'' - m1a.boundary.length - 1 + 1) - m1a.boundary.length - 1 = j'' - m1a.boundary.length - 1 := by omega
                              rw [hsub]; exact forestEq_refl _
                      · rw [if_neg (by omega)]
                        by_cases hj2 : j'' + 1 + 1 = m1a.boundary.length + 1 + m1b.boundary.length + 1
                        · rw [if_pos (by omega)]
                          cases m1b with
                          | empty l2 =>
                              simp only [PlanarForest.boundary, List.length_nil] at hj2 ⊢
                              simp only [PlanarForest.peelLast]
                              have hjj : j'' = m1a.boundary.length + 0 := by omega
                              rw [hjj]
                              refine forestEq_trans (applyCapAt_append_right 0 m1a (.arch b q (.empty l2) m2)) ?_
                              simp only [applyCapAt, PlanarForest.addLoops, List.append_nil]
                              exact append_addLoops_right [.mk b q l2] m1a m2
                          | arch d s m1ba m1bb =>
                              simp only [PlanarForest.peelLast]
                              cases hpb : (PlanarForest.arch d s m1ba m1bb).peelLast with
                              | none =>
                                  obtain ⟨l, hl⟩ := (peelLast_eq_none_iff _).mp hpb
                                  cases hl
                              | some val =>
                                  rcases val with ⟨p2, e, t, in2, tl2⟩
                                  have hjj : j'' = m1a.boundary.length + ((PlanarForest.arch d s m1ba m1bb).boundary.length) := by
                                    simp [PlanarForest.boundary] at hj2 ⊢; omega
                                  rw [hjj]
                                  refine forestEq_trans (applyCapAt_append_right _ m1a (.arch b q (.arch d s m1ba m1bb) m2)) ?_
                                  have hpos : (PlanarForest.arch d s m1ba m1bb).boundary.length =
                                      ((PlanarForest.arch d s m1ba m1bb).boundary.length - 1) + 1 := by
                                    simp [PlanarForest.boundary]
                                  rw [hpos]
                                  rw [applyCapAt_succ]
                                  rw [if_neg (by omega), if_pos (by omega), hpb]
                                  simp only [PlanarForest.addLoops]
                                  exact forestEq_refl _
                        · rw [if_neg (by omega)]
                          by_cases hj3 : j'' + 1 = m1a.boundary.length + 1 + m1b.boundary.length + 1
                          · rw [if_pos (by omega)]
                            cases m2 with
                            | empty _ => simp [PlanarForest.boundary] at hj; omega
                            | arch d s m2a m2b =>
                                have hjj : j'' = m1a.boundary.length + (m1b.boundary.length + 1) := by omega
                                rw [hjj]
                                refine forestEq_trans (applyCapAt_append_right (m1b.boundary.length + 1) m1a (.arch b q m1b (.arch d s m2a m2b))) ?_
                                rw [applyCapAt_succ]
                                rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
                                simp only [PlanarForest.append]
                                exact forestEq_refl _
                          · rw [if_neg (by omega)]
                            have hjj : j'' = m1a.boundary.length + (j'' - m1a.boundary.length) := by omega
                            rw [hjj]
                            refine forestEq_trans (applyCapAt_append_right (j'' - m1a.boundary.length) m1a (.arch b q m1b m2)) ?_
                            have hpos : j'' - m1a.boundary.length = (j'' - m1a.boundary.length - 1) + 1 := by omega
                            rw [hpos]
                            rw [applyCapAt_succ]
                            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                            simp only [applyCapAt]
                            have hsub2 : j'' - m1a.boundary.length - 1 - m1b.boundary.length - 1 =
                                m1a.boundary.length + (j'' - m1a.boundary.length - 1 + 1) + 1 - (m1a.boundary.length + (m1b.boundary.length + 1) + 1) - 1 := by omega
                            rw [hsub2]
                            exact forestEq_refl _
      | succ k' =>
          cases j with
          | zero => omega
          | succ j' =>
              simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hj
              have hsubj : j' + 1 - 2 = (j' - 2) + 1 := by omega
              rw [hsubj]
              rw [applyCapAt_succ, applyCapAt_succ]
              by_cases hj1 : j' + 1 < m1.boundary.length
              · have hk1 : k' + 1 < m1.boundary.length := by omega
                rw [if_pos hk1, if_pos hj1]
                rw [applyCapAt_succ, applyCapAt_succ]
                have hlen_k := applyCapAt_boundary_length k' m1 (by omega)
                have hlen_j := applyCapAt_boundary_length j' m1 (by omega)
                rw [if_pos (by omega), if_pos (by omega)]
                have hmk1 : m1.boundary[k']'(by omega) = dualWire (m1.boundary[k' + 1]'(by omega)) := by
                  simpa [PlanarForest.boundary, List.getElem_append_left (by omega : k' < m1.boundary.length),
                    List.getElem_append_left (by omega : k' + 1 < m1.boundary.length)] using hmk
                have hmj1 : m1.boundary[j']'(by omega) = dualWire (m1.boundary[j' + 1]'(by omega)) := by
                  simpa [PlanarForest.boundary, List.getElem_append_left (by omega : j' < m1.boundary.length),
                    List.getElem_append_left (by omega : j' + 1 < m1.boundary.length)] using hmj
                exact .arch b q (ihm1 k' j' (by omega) (by omega) hmk1 hmj1) (forestEq_refl m2)
              · rw [if_neg hj1]
                by_cases hj2 : j' + 1 = m1.boundary.length
                · have hk1 : k' + 1 < m1.boundary.length := by omega
                  rw [if_pos hk1, if_pos hj2]
                  cases hp : m1.peelLast with
                  | none =>
                      obtain ⟨l, rfl⟩ := (peelLast_eq_none_iff m1).mp hp
                      simp [PlanarForest.boundary] at hj2
                  | some val =>
                      rcases val with ⟨pref, c, r, inner, tl⟩
                      have hm1 := peelLast_spec m1 hp
                      have hm1_len : m1.boundary.length =
                          pref.boundary.length + inner.boundary.length + 2 := by
                        rw [hm1]; simp [append_boundary, PlanarForest.boundary]; omega
                      have hlen_k := applyCapAt_boundary_length k' m1 (by omega)
                      rw [applyCapAt_succ, applyCapAt_succ]; simp only [addLoops_boundary]
                      rw [if_neg (by omega), if_pos (by omega)]
                      by_cases hkp1 : k' + 1 < pref.boundary.length
                      · rw [if_pos hkp1]
                        have hcap_m1 : ForestEq (applyCapAt k' m1)
                            ((applyCapAt k' pref).append (.arch c r inner (.empty tl))) := by
                          rw [hm1]
                          exact applyCapAt_append_left k' pref (.arch c r inner (.empty tl)) (by omega)
                        rcases peelLast_append_arch_clean (applyCapAt k' pref) c r inner tl with
                          ⟨p', tl', hpeel', hfeq'⟩
                        have hpc := peelLast_congr hcap_m1
                        rw [hpeel'] at hpc
                        cases hpm : (applyCapAt k' m1).peelLast with
                        | none => rw [hpm] at hpc; exact False.elim hpc
                        | some val2 =>
                            rcases val2 with ⟨pa, ca, ra, ina, tla⟩
                            rw [hpm] at hpc
                            rcases hpc with ⟨hpa, rfl, rfl, hina, htla⟩
                            refine .arch b q ?_ (append_congr hina (forestEq_refl m2))
                            refine forestEq_trans (addLoops_congr htla hpa) ?_
                            refine forestEq_trans hfeq' ?_
                            exact forestEq_symm (applyCapAt_addLoops k' tl pref)
                      · rw [if_neg hkp1]
                        by_cases hkp2 : k' + 1 = pref.boundary.length
                        · rw [if_pos hkp2]
                          have hpl_tl := peelLast_addLoops tl pref
                          cases hpp : pref.peelLast with
                          | none =>
                              obtain ⟨l, rfl⟩ := (peelLast_eq_none_iff pref).mp hpp
                              simp [PlanarForest.boundary] at hkp2
                          | some valp =>
                              rcases valp with ⟨pp, d, s, pin, ptl⟩
                              rw [hpp] at hpl_tl
                              rw [hpl_tl]
                              have hseam := applyCapAt_append_seam_clean pref c r inner (.empty tl)
                              rw [hpp] at hseam
                              have hk_eq : k' = pref.boundary.length - 1 := by omega
                              have hcap_m1 : ForestEq (applyCapAt k' m1)
                                  (pp.append (.arch d s (pin.append inner) (.empty (tl ++ ptl)))) := by
                                rw [hm1, hk_eq]
                                exact forestEq_trans hseam (append_congr (forestEq_refl pp)
                                  (.arch d s (forestEq_refl _) (.empty (bagEq_append_comm ptl tl))))
                              rcases peelLast_append_arch_clean pp d s (pin.append inner) (tl ++ ptl) with
                                ⟨p', tl', hpeel', hfeq'⟩
                              have hpc := peelLast_congr hcap_m1
                              rw [hpeel'] at hpc
                              cases hpm : (applyCapAt k' m1).peelLast with
                              | none => rw [hpm] at hpc; exact False.elim hpc
                              | some val2 =>
                                  rcases val2 with ⟨pa, ca, ra, ina, tla⟩
                                  rw [hpm] at hpc
                                  rcases hpc with ⟨hpa, rfl, rfl, hina, htla⟩
                                  refine .arch b q ?_ ?_
                                  · exact forestEq_trans (addLoops_congr htla hpa) hfeq'
                                  · exact forestEq_trans (append_congr hina (forestEq_refl m2))
                                      (append_assoc_forest pin inner m2)
                        · rw [if_neg hkp2]
                          by_cases hkp3 : k' = pref.boundary.length
                          · rw [if_pos hkp3]
                            cases inner with
                            | empty _ => simp [PlanarForest.boundary] at hm1_len; omega
                            | arch d s ia ib =>
                                have hcap_m1 : ForestEq (applyCapAt k' m1)
                                    ((pref.append ia).append (.arch c r ib (.empty tl))) := by
                                  rw [hm1, hkp3]
                                  have h1 := applyCapAt_append_right 0 pref (.arch c r (.arch d s ia ib) (.empty tl))
                                  simp only [Nat.add_zero, applyCapAt] at h1
                                  exact forestEq_trans h1 (forestEq_symm (append_assoc_forest pref ia (.arch c r ib (.empty tl))))
                                rcases peelLast_append_arch_clean (pref.append ia) c r ib tl with
                                  ⟨p', tl', hpeel', hfeq'⟩
                                have hpc := peelLast_congr hcap_m1
                                rw [hpeel'] at hpc
                                cases hpm : (applyCapAt k' m1).peelLast with
                                | none => rw [hpm] at hpc; exact False.elim hpc
                                | some val2 =>
                                    rcases val2 with ⟨pa, ca, ra, ina, tla⟩
                                    rw [hpm] at hpc
                                    rcases hpc with ⟨hpa, rfl, rfl, hina, htla⟩
                                    simp only [PlanarForest.append]
                                    refine .arch b q ?_ (append_congr hina (forestEq_refl m2))
                                    exact forestEq_trans (addLoops_congr htla hpa)
                                      (forestEq_trans hfeq' (forestEq_symm (append_addLoops_left tl pref ia)))
                          · rw [if_neg hkp3]
                            have hcap_m1 : ForestEq (applyCapAt k' m1)
                                (pref.append (.arch c r (applyCapAt (k' - pref.boundary.length - 1) inner) (.empty tl))) := by
                              rw [hm1]
                              have hk_eq : k' = pref.boundary.length + ((k' - pref.boundary.length - 1) + 1) := by omega
                              rw [hk_eq]
                              have h1 := applyCapAt_append_right ((k' - pref.boundary.length - 1) + 1) pref (.arch c r inner (.empty tl))
                              rw [applyCapAt_succ] at h1
                              rw [if_pos (by omega)] at h1
                              have hsub : pref.boundary.length + (k' - pref.boundary.length - 1 + 1) - pref.boundary.length - 1 = k' - pref.boundary.length - 1 := by omega
                              rw [hsub]; exact h1
                            rcases peelLast_append_arch_clean pref c r (applyCapAt (k' - pref.boundary.length - 1) inner) tl with
                              ⟨p', tl', hpeel', hfeq'⟩
                            have hpc := peelLast_congr hcap_m1
                            rw [hpeel'] at hpc
                            cases hpm : (applyCapAt k' m1).peelLast with
                            | none => rw [hpm] at hpc; exact False.elim hpc
                            | some val2 =>
                                rcases val2 with ⟨pa, ca, ra, ina, tla⟩
                                rw [hpm] at hpc
                                rcases hpc with ⟨hpa, rfl, rfl, hina, htla⟩
                                refine .arch b q (forestEq_trans (addLoops_congr htla hpa) hfeq') ?_
                                exact forestEq_trans (append_congr hina (forestEq_refl m2))
                                  (forestEq_symm (applyCapAt_append_left (k' - pref.boundary.length - 1) inner m2 (by omega)))
                · rw [if_neg hj2]
                  by_cases hj3 : j' = m1.boundary.length
                  · have hk1 : k' + 1 < m1.boundary.length := by omega
                    rw [if_pos hk1, if_pos hj3]
                    cases m2 with
                    | empty _ => simp [PlanarForest.boundary] at hj; omega
                    | arch c r m2a m2b =>
                        have hlen_k := applyCapAt_boundary_length k' m1 (by omega)
                        rw [applyCapAt_succ, applyCapAt_succ]; simp only [append_boundary, List.length_append]
                        rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
                        exact .arch b q (forestEq_symm (applyCapAt_append_left k' m1 m2a (by omega))) (forestEq_refl m2b)
                  · rw [if_neg hj3]
                    by_cases hk1 : k' + 1 < m1.boundary.length
                    · rw [if_pos hk1]
                      have hlen_k := applyCapAt_boundary_length k' m1 (by omega)
                      rw [applyCapAt_succ, applyCapAt_succ]
                      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos hk1]
                      have hsub2 : j' - 2 - (applyCapAt k' m1).boundary.length - 1 =
                          j' - m1.boundary.length - 1 := by omega
                      rw [hsub2]
                      exact forestEq_refl _
                    · rw [if_neg hk1]
                      by_cases hk2 : k' + 1 = m1.boundary.length
                      · rw [if_pos hk2]
                        cases hp : m1.peelLast with
                        | none =>
                            obtain ⟨l, rfl⟩ := (peelLast_eq_none_iff m1).mp hp
                            simp [PlanarForest.boundary] at hk2
                        | some val =>
                            rcases val with ⟨pref, c, r, inner, tl⟩
                            have hm1 := peelLast_spec m1 hp
                            have hm1_len : m1.boundary.length =
                                pref.boundary.length + inner.boundary.length + 2 := by
                              rw [hm1]; simp [append_boundary, PlanarForest.boundary]; omega
                            rw [applyCapAt_succ, applyCapAt_succ]; simp only [addLoops_boundary]
                            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                            rw [if_neg hk1, if_pos hk2, hp]
                            have hsub2 : j' - 2 - pref.boundary.length - 1 =
                                inner.boundary.length + (j' - m1.boundary.length - 1) := by omega
                            rw [hsub2]
                            exact .arch b q (forestEq_refl _)
                              (applyCapAt_append_right (j' - m1.boundary.length - 1) inner m2)
                      · rw [if_neg hk2]
                        by_cases hk3 : k' = m1.boundary.length
                        · rw [if_pos hk3]
                          cases m2 with
                          | empty _ => simp [PlanarForest.boundary] at hj; omega
                          | arch c r m2a m2b =>
                              simp only [PlanarForest.boundary, List.length_cons, List.length_append] at hj
                              have hpos : j' - m1.boundary.length - 1 = (j' - m1.boundary.length - 2) + 1 := by omega
                              rw [hpos]
                              dsimp only; rw [applyCapAt_succ, applyCapAt_succ, applyCapAt_succ]
                              rw [if_neg hk1, if_neg hk2, if_pos hk3]; simp only [append_boundary, List.length_append]
                              by_cases ha1 : j' - m1.boundary.length - 2 + 1 < m2a.boundary.length
                              · have ha1' : j' - 2 + 1 < m1.boundary.length + m2a.boundary.length := by omega
                                simp only [ha1, ha1', ↓reduceIte]
                                have hsub2 : j' - 2 = m1.boundary.length + (j' - m1.boundary.length - 2) := by omega
                                rw [hsub2]
                                exact .arch b q (applyCapAt_append_right (j' - m1.boundary.length - 2) m1 m2a)
                                  (forestEq_refl m2b)
                              · have ha1' : ¬ (j' - 2 + 1 < m1.boundary.length + m2a.boundary.length) := by omega
                                simp only [ha1, ha1', ↓reduceIte]
                                by_cases ha2 : j' - m1.boundary.length - 2 + 1 = m2a.boundary.length
                                · rw [if_pos ha2, if_pos (by omega)]
                                  cases hp2 : m2a.peelLast with
                                  | none =>
                                      obtain ⟨l, rfl⟩ := (peelLast_eq_none_iff m2a).mp hp2
                                      simp [PlanarForest.boundary] at ha2
                                  | some val2 =>
                                      rcases val2 with ⟨p2, d, s, in2, tl2⟩
                                      rcases peelLast_append_some m1 m2a p2 d s in2 tl2 hp2 with
                                        ⟨p', tl', hpeel', hfeq'⟩
                                      rw [hpeel']
                                      refine .arch b q ?_ (forestEq_refl _)
                                      exact forestEq_trans hfeq' (forestEq_symm (append_addLoops_right tl2 m1 p2))
                                · rw [if_neg ha2]
                                  by_cases ha3 : j' - m1.boundary.length - 2 = m2a.boundary.length
                                  · rw [if_pos ha3, if_neg (by omega), if_pos (by omega)]
                                    cases m2b with
                                    | empty _ => simp [PlanarForest.boundary] at hj; omega
                                    | arch d s m2ba m2bb =>
                                        exact .arch b q (append_assoc_forest m1 m2a m2ba)
                                          (forestEq_refl m2bb)
                                  · rw [if_neg ha3, if_neg (by omega), if_neg (by omega)]
                                    dsimp only
                                    have hsub2 : j' - 2 - (m1.boundary.length + m2a.boundary.length) - 1 =
                                        j' - m1.boundary.length - 2 - m2a.boundary.length - 1 := by omega
                                    rw [hsub2]
                                    exact forestEq_refl _
                        · rw [if_neg hk3]
                          rw [applyCapAt_succ, applyCapAt_succ]
                          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
                          rw [if_neg hk1, if_neg hk2, if_neg hk3]
                          have hsub2 : j' - 2 - m1.boundary.length - 1 =
                              (j' - m1.boundary.length - 1) - 2 := by omega
                          rw [hsub2]
                          have hmk2 : m2.boundary[k' - m1.boundary.length - 1]'(by omega) =
                              dualWire (m2.boundary[k' - m1.boundary.length - 1 + 1]'(by omega)) := by
                            simp only [PlanarForest.boundary, List.getElem_cons_succ] at hmk
                            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hmk
                            have h1 : ((b, q) :: m2.boundary)[k' - m1.boundary.length]'(by simp; omega) =
                                m2.boundary[k' - m1.boundary.length - 1]'(by omega) :=
                              getElem_cons_pos (b, q) m2.boundary (by simp; omega) (by omega)
                            have h2 : ((b, q) :: m2.boundary)[k' + 1 - m1.boundary.length]'(by simp; omega) =
                                m2.boundary[k' - m1.boundary.length - 1 + 1]'(by omega) :=
                              getElem_cons_pos (b, q) m2.boundary (by simp; omega) (by omega)
                            rw [h1, h2] at hmk; exact hmk
                          have hmj2 : m2.boundary[j' - m1.boundary.length - 1]'(by omega) =
                              dualWire (m2.boundary[j' - m1.boundary.length - 1 + 1]'(by omega)) := by
                            simp only [PlanarForest.boundary, List.getElem_cons_succ] at hmj
                            rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)] at hmj
                            have h1 : ((b, q) :: m2.boundary)[j' - m1.boundary.length]'(by simp; omega) =
                                m2.boundary[j' - m1.boundary.length - 1]'(by omega) :=
                              getElem_cons_pos (b, q) m2.boundary (by simp; omega) (by omega)
                            have h2 : ((b, q) :: m2.boundary)[j' + 1 - m1.boundary.length]'(by simp; omega) =
                                m2.boundary[j' - m1.boundary.length - 1 + 1]'(by omega) :=
                              getElem_cons_pos (b, q) m2.boundary (by simp; omega) (by omega)
                            rw [h1, h2] at hmj; exact hmj
                          exact .arch b q (forestEq_refl m1)
                            (ihm2 (k' - m1.boundary.length - 1) (j' - m1.boundary.length - 1)
                              (by omega) (by omega) hmk2 hmj2)

private theorem actTerm_congr {O : Type}
    {u v : List (O × Pol)} (t : PivTerm O (EmptySig O) u v)
    (k : Nat) {f₁ f₂ : PlanarForest O} (h : ForestEq f₁ f₂) :
    ForestEq (actTerm k t f₁) (actTerm k t f₂) := by
  induction t generalizing k f₁ f₂ with
  | id _ => exact h
  | box b => exact Empty.elim b
  | rew hu hv _ ih => subst hu; subst hv; exact ih k h
  | comp _ _ ihg ihf => exact ihg k (ihf k h)
  | tens _ _ ihf ihg => exact ihg _ (ihf k h)
  | cup x => exact insertCupAt_congr k x.1 x.2 h
  | cap _ => exact applyCapAt_congr k h

private theorem actTerm_comm {O : Type}
    {u₁ v₁ u₂ v₂ : List (O × Pol)}
    (f : PivTerm O (EmptySig O) u₁ v₁)
    (g : PivTerm O (EmptySig O) u₂ v₂) :
    ∀ (l mid r : List (O × Pol)) (d : PlanarForest O),
      d.boundary = l ++ u₁ ++ mid ++ u₂ ++ r →
      ForestEq
        (actTerm (l.length + v₁.length + mid.length) g (actTerm l.length f d))
        (actTerm l.length f (actTerm (l.length + u₁.length + mid.length) g d)) := by
  induction f with
  | id w => intro _ _ _ _ _; exact forestEq_refl _
  | box b => exact Empty.elim b
  | rew hu hv _ ih => subst hu; subst hv; exact ih
  | @comp u_a u_b u_c f2 f1 ih2 ih1 =>
      intro l mid r d hb
      have hb1 : (actTerm l.length f1 d).boundary = l ++ u_b ++ mid ++ u₂ ++ r := by
        have := actTerm_boundary f1 l (mid ++ u₂ ++ r) d (by simpa [List.append_assoc] using hb)
        simpa [List.append_assoc] using this
      have hA := ih2 l mid r (actTerm l.length f1 d) hb1
      have hB := ih1 l mid r d hb
      exact forestEq_trans hA (actTerm_congr f2 l.length hB)
  | @tens a1 b1 a2 b2 f1 f2 ih1 ih2 =>
      intro l mid r d hb
      have hb1 : (actTerm l.length f1 d).boundary = l ++ b1 ++ a2 ++ mid ++ u₂ ++ r := by
        have := actTerm_boundary f1 l (a2 ++ mid ++ u₂ ++ r) d (by simpa [List.append_assoc] using hb)
        simpa [List.append_assoc] using this
      have hA := ih2 (l ++ b1) mid r (actTerm l.length f1 d) (by simpa [List.append_assoc] using hb1)
      have hB := ih1 l (a2 ++ mid) r d (by simpa [List.append_assoc] using hb)
      simp only [actTerm, List.length_append, Nat.add_assoc] at hA hB ⊢
      exact forestEq_trans hA (actTerm_congr f2 (l.length + b1.length) hB)
  | cup x =>
      rcases x with ⟨a, p⟩
      induction g with
      | id w => intro _ _ _ _ _; exact forestEq_refl _
      | box b => exact Empty.elim b
      | rew hu hv _ ihg => subst hu; subst hv; exact ihg
      | @comp u_a u_b u_c g2 g1 ih2 ih1 =>
          intro l mid r d hb
          have hb1 : (actTerm (l.length + 0 + mid.length) g1 d).boundary =
              l ++ [] ++ mid ++ u_b ++ r := by
            have := actTerm_boundary g1 (l ++ mid) r d (by simpa [List.append_assoc] using hb)
            simpa [List.length_append, List.append_assoc] using this
          have h1 := ih1 l mid r d hb
          have h2 := ih2 l mid r (actTerm (l.length + 0 + mid.length) g1 d) hb1
          exact forestEq_trans (actTerm_congr g2 _ h1) h2
      | @tens c1 d1 c2 d2 g1 g2 ih1 ih2 =>
          intro l mid r d hb
          have hb1 : (actTerm (l.length + 0 + mid.length) g1 d).boundary =
              l ++ [] ++ (mid ++ d1) ++ c2 ++ r := by
            have := actTerm_boundary g1 (l ++ mid) (c2 ++ r) d (by simpa [List.append_assoc] using hb)
            simpa [List.length_append, List.append_assoc] using this
          have h1 := ih1 l mid (c2 ++ r) d (by simpa [List.append_assoc] using hb)
          have h2 := ih2 l (mid ++ d1) r (actTerm (l.length + 0 + mid.length) g1 d) hb1
          simp only [actTerm, List.length_append, List.length_nil, Nat.add_zero, Nat.add_assoc] at h1 h2 ⊢
          exact forestEq_trans (actTerm_congr g2 _ h1) h2
      | cup y =>
          rcases y with ⟨b, q⟩
          intro l mid r d hb
          have hlen : l.length + mid.length ≤ d.boundary.length := by rw [hb]; simp
          simp only [actTerm, List.length_cons, List.length_nil, Nat.add_zero]
          have hidx : l.length + 2 + mid.length = (l.length + mid.length) + 2 := by omega
          rw [hidx, insertCupAt_insertCupAt l.length (l.length + mid.length) a b p q d (by omega) hlen]
          exact forestEq_refl _
      | cap y =>
          rcases y with ⟨b, q⟩
          intro l mid r d hb
          have hlen : (l.length + mid.length) + 2 ≤ d.boundary.length := by rw [hb]; simp; omega
          simp only [actTerm, List.length_cons, List.length_nil, Nat.add_zero]
          have hidx : l.length + 2 + mid.length = (l.length + mid.length) + 2 := by omega
          rw [hidx]
          exact applyCapAt_insertCupAt_right l.length (l.length + mid.length) a p d (by omega) hlen
  | cap x =>
      rcases x with ⟨a, p⟩
      induction g with
      | id w => intro _ _ _ _ _; exact forestEq_refl _
      | box b => exact Empty.elim b
      | rew hu hv _ ihg => subst hu; subst hv; exact ihg
      | @comp u_a u_b u_c g2 g1 ih2 ih1 =>
          intro l mid r d hb
          have hb1 : (actTerm (l.length + 2 + mid.length) g1 d).boundary =
              l ++ [(a, p), dualWire (a, p)] ++ mid ++ u_b ++ r := by
            have := actTerm_boundary g1 (l ++ [(a, p), dualWire (a, p)] ++ mid) r d
              (by simpa [List.append_assoc] using hb)
            have hidx : (l ++ [(a, p), dualWire (a, p)] ++ mid).length = l.length + 2 + mid.length := by simp; omega
            rw [hidx] at this
            simpa [List.append_assoc] using this
          have h1 := ih1 l mid r d hb
          have h2 := ih2 l mid r (actTerm (l.length + 2 + mid.length) g1 d) hb1
          exact forestEq_trans (actTerm_congr g2 _ h1) h2
      | @tens c1 d1 c2 d2 g1 g2 ih1 ih2 =>
          intro l mid r d hb
          have hb1 : (actTerm (l.length + 2 + mid.length) g1 d).boundary =
              l ++ [(a, p), dualWire (a, p)] ++ (mid ++ d1) ++ c2 ++ r := by
            have := actTerm_boundary g1 (l ++ [(a, p), dualWire (a, p)] ++ mid) (c2 ++ r) d
              (by simpa [List.append_assoc] using hb)
            have hidx : (l ++ [(a, p), dualWire (a, p)] ++ mid).length = l.length + 2 + mid.length := by simp; omega
            rw [hidx] at this
            simpa [List.append_assoc] using this
          have h1 := ih1 l mid (c2 ++ r) d (by simpa [List.append_assoc] using hb)
          have h2 := ih2 l (mid ++ d1) r (actTerm (l.length + 2 + mid.length) g1 d) hb1
          simp only [actTerm, List.length_append, List.length_cons, List.length_nil, Nat.add_zero] at h1 h2 ⊢
          have hidx2 : l.length + (mid.length + d1.length) = l.length + mid.length + d1.length := by omega
          have hidx3 : l.length + 2 + mid.length + d1.length = l.length + 2 + (mid.length + d1.length) := by omega
          rw [hidx2] at h2
          rw [hidx3]
          exact forestEq_trans (actTerm_congr g2 _ h1) h2
      | cup y =>
          rcases y with ⟨b, q⟩
          intro l mid r d hb
          have hlen : l.length + 2 + mid.length ≤ d.boundary.length := by rw [hb]; simp; omega
          simp only [actTerm, List.length_cons, List.length_nil, Nat.add_zero]
          have hsub : (l.length + 2 + mid.length) - 2 = l.length + mid.length := by omega
          rw [← hsub]
          exact forestEq_symm (applyCapAt_insertCupAt_left l.length (l.length + 2 + mid.length) b q d (by omega) hlen)
      | cap y =>
          rcases y with ⟨b, q⟩
          intro l mid r d hb
          have hlen : (l.length + 2 + mid.length) + 2 ≤ d.boundary.length := by rw [hb]; simp; omega
          simp only [actTerm, List.length_cons, List.length_nil, Nat.add_zero]
          have hsub : (l.length + 2 + mid.length) - 2 = l.length + mid.length := by omega
          rw [← hsub]
          have hmk : d.boundary[l.length]'(by omega) = dualWire (d.boundary[l.length + 1]'(by omega)) := by
            have h1 : d.boundary[l.length]'(by omega) = (a, p) :=
              getElem_append_mid l (a, p) (dualWire (a, p) :: (mid ++ (b, q) :: dualWire (b, q) :: r))
                (by simpa [List.append_assoc] using hb) (by omega)
            have h2 : d.boundary[l.length + 1]'(by omega) = dualWire (a, p) := by
              have hlen1 : (l ++ [(a, p)]).length = l.length + 1 := by simp
              have := getElem_append_mid (l ++ [(a, p)]) (dualWire (a, p)) (mid ++ (b, q) :: dualWire (b, q) :: r)
                (by simpa [List.append_assoc] using hb) (by rw [hlen1]; omega)
              simpa [hlen1] using this
            rw [h1, h2]; simp [dualWire, flip_flip]
          have hmj : d.boundary[l.length + 2 + mid.length]'(by omega) =
              dualWire (d.boundary[l.length + 2 + mid.length + 1]'(by omega)) := by
            have hpre1 : (l ++ [(a, p), dualWire (a, p)] ++ mid).length = l.length + 2 + mid.length := by simp; omega
            have h1 : d.boundary[l.length + 2 + mid.length]'(by omega) = (b, q) :=
              getElem_append_mid_eq (l ++ [(a, p), dualWire (a, p)] ++ mid) (b, q) (dualWire (b, q) :: r)
                (by simpa [List.append_assoc] using hb) hpre1.symm (by omega)
            have hpre2 : (l ++ [(a, p), dualWire (a, p)] ++ mid ++ [(b, q)]).length = l.length + 2 + mid.length + 1 := by simp; omega
            have h2 : d.boundary[l.length + 2 + mid.length + 1]'(by omega) = dualWire (b, q) :=
              getElem_append_mid_eq (l ++ [(a, p), dualWire (a, p)] ++ mid ++ [(b, q)]) (dualWire (b, q)) r
                (by simpa [List.append_assoc] using hb) hpre2.symm (by omega)
            rw [h1, h2]; simp [dualWire, flip_flip]
          exact applyCapAt_applyCapAt l.length (l.length + 2 + mid.length) d (by omega) hlen hmk hmj

private theorem actTerm_sound {O : Type}
    {u v : List (O × Pol)} {t₁ t₂ : PivTerm O (EmptySig O) u v}
    (h : PivEq t₁ t₂) :
    ∀ (l r : List (O × Pol)) (d : PlanarForest O),
      d.boundary = l ++ u ++ r →
      ForestEq (actTerm l.length t₁ d) (actTerm l.length t₂ d) := by
  induction h with
  | refl _ => intro _ _ _ _; exact forestEq_refl _
  | symm _ ih => intro l r d hb; exact forestEq_symm (ih l r d hb)
  | trans _ _ ih1 ih2 => intro l r d hb; exact forestEq_trans (ih1 l r d hb) (ih2 l r d hb)
  | @comp_congr u_a u_b u_c g₁ g₂ f₁ f₂ _ _ ihg ihf =>
      intro l r d hb
      have h1 := ihf l r d hb
      have hb1 := actTerm_boundary f₂ l r d hb
      exact forestEq_trans (actTerm_congr g₁ l.length h1) (ihg l r _ hb1)
  | @tens_congr u₁ v₁ u₂ v₂ f₁ f₂ g₁ g₂ _ _ ihf ihg =>
      intro l r d hb
      have h1 := ihf l (u₂ ++ r) d (by simpa [List.append_assoc] using hb)
      have hb1 := actTerm_boundary f₂ l (u₂ ++ r) d (by simpa [List.append_assoc] using hb)
      have h2 := ihg (l ++ v₁) r (actTerm l.length f₂ d) (by simpa [List.append_assoc] using hb1)
      simp only [actTerm, List.length_append] at h2 ⊢
      exact forestEq_trans (actTerm_congr g₁ _ h1) h2
  | rew_congr hu hv _ ih => subst hu; subst hv; exact ih
  | rew_rfl _ => intro _ _ _ _; exact forestEq_refl _
  | rew_rew hu₁ hv₁ hu₂ hv₂ _ => subst hu₁; subst hv₁; subst hu₂; subst hv₂; intro _ _ _ _; exact forestEq_refl _
  | rew_comp hu hv hw _ _ => subst hu; subst hv; subst hw; intro _ _ _ _; exact forestEq_refl _
  | rew_tens hu₁ hv₁ hu₂ hv₂ _ _ => subst hu₁; subst hv₁; subst hu₂; subst hv₂; intro _ _ _ _; exact forestEq_refl _
  | comp_assoc _ _ _ => intro _ _ _ _; exact forestEq_refl _
  | id_comp _ => intro _ _ _ _; exact forestEq_refl _
  | comp_id _ => intro _ _ _ _; exact forestEq_refl _
  | tens_id _ _ => intro _ _ _ _; exact forestEq_refl _
  | @interchange u₁ v₁ w₁ u₂ v₂ w₂ g₁ f₁ g₂ f₂ =>
      intro l r d hb
      have hb1 := actTerm_boundary f₁ l (u₂ ++ r) d (by simpa [List.append_assoc] using hb)
      have hcomm := actTerm_comm g₁ f₂ l [] r (actTerm l.length f₁ d)
        (by simpa [List.append_assoc] using hb1)
      simp only [actTerm, List.length_nil, Nat.add_zero] at hcomm ⊢
      exact actTerm_congr g₂ (l.length + w₁.length) (forestEq_symm hcomm)
  | tens_assoc _ _ _ =>
      intro l r d _; simp [actTerm, List.length_append, Nat.add_assoc, forestEq_refl]
  | tens_unit_left _ => intro l r d _; simp [actTerm, forestEq_refl]
  | tens_unit_right _ => intro l r d _; simp [actTerm, forestEq_refl]
  | snake_left x =>
      rcases x with ⟨a, p⟩
      intro l r d hb
      simp only [actTerm, List.length_cons, List.length_nil]
      have hlt : l.length < d.boundary.length := by rw [hb]; simp
      exact snake_left_forest l.length a p d hlt
  | snake_right x =>
      rcases x with ⟨a, p⟩
      intro l r d hb
      simp only [actTerm, List.length_cons, List.length_nil, dualWire]
      have hlt : l.length < d.boundary.length := by rw [hb]; simp
      have hget : d.boundary[l.length]'hlt = (a, p) :=
        getElem_append_mid l (a, p) r (by simpa [List.append_assoc] using hb) hlt
      exact snake_right_forest l.length a p d hlt hget
  | piv_box b => exact Empty.elim b

private theorem evalPlanar_sound {O : Type}
    {u v : List (O × Pol)} {t₁ t₂ : PivTerm O (EmptySig O) u v}
    (h : PivEq t₁ t₂) :
    ForestEq (evalPlanar t₁) (evalPlanar t₂) := by
  unfold evalPlanar
  have hb : (idForest u).boundary = dualWord u ++ u ++ [] := by
    simp [idForest_boundary]
  have h1 := actTerm_sound h (dualWord u) [] (idForest u) hb
  simpa [dualWord_length] using h1

/-! ### Part (3): Planar Isotopy Separations -/

private theorem cwLoop_ne_ccwLoop (O : Type) (a : O) :
    ¬ PivEq (cwLoop (S := EmptySig O) a) (ccwLoop (S := EmptySig O) a) := by
  intro h
  have hf := evalPlanar_sound h
  simp only [evalPlanar, cwLoop, ccwLoop, idForest, actTerm, insertCupAt, applyCapAt,
    PlanarForest.addLoops, List.append_nil, List.length_nil] at hf
  cases hf with
  | empty hb =>
      have hc := bagEq_countPosLoops hb
      simp [countPosLoops] at hc

private theorem loop_left_ne_right (O : Type) (a b : O) :
    ¬ PivEq
      (.rew (List.nil_append [(b, Pol.pos)]) (List.nil_append [(b, Pol.pos)])
        (.tens (cwLoop (S := EmptySig O) a) (.id [(b, .pos)])))
      (.rew (List.append_nil [(b, Pol.pos)]) (List.append_nil [(b, Pol.pos)])
        (.tens (.id [(b, .pos)]) (cwLoop (S := EmptySig O) a))) := by
  intro h
  have hf := evalPlanar_sound h
  simp only [evalPlanar, cwLoop, idForest, actTerm, insertCupAt, 
    PlanarForest.boundary, List.length_cons, List.length_nil] at hf
  cases hf with
  | arch _ _ h1 _ =>
      cases h1 with
      | empty hb =>
          have hlen := bagEq_length hb
          simp at hlen

private theorem nestedLoop_ne_sideBySide (O : Type) (a b : O) :
    ¬ PivEq (nestedCwLoop (S := EmptySig O) b a)
      (.comp (cwLoop (S := EmptySig O) a) (cwLoop (S := EmptySig O) b)) := by
  intro h
  have hf := evalPlanar_sound h
  simp only [evalPlanar, nestedCwLoop, cwLoop, idForest, actTerm, insertCupAt, applyCapAt,
    PlanarForest.addLoops, PlanarForest.boundary, List.length_cons, List.length_nil,
    List.append_nil] at hf
  cases hf with
  | empty hb =>
      have hlen := bagEq_length hb
      simp at hlen

/-! ## Section 4: Completeness of the Planar Graphical Language -/

private theorem piv_rew_symm {O : Type} {S : BoxSig O} {u₁ u₂ v₁ v₂ : List (O × Pol)}
    {hu : u₁ = u₂} {hv : v₁ = v₂} {f : PivTerm O S u₁ v₁} {g : PivTerm O S u₂ v₂}
    (h : PivEq (.rew hu hv f) g) :
    PivEq f (.rew hu.symm hv.symm g) := by
  subst hu; subst hv
  exact .trans (.symm (.rew_rfl f)) (.trans h (.symm (.rew_rfl g)))

private theorem piv_rew_id {O : Type} {S : BoxSig O} {u₁ u₂ : List (O × Pol)} (hu : u₁ = u₂) :
    PivEq (.rew hu hu (.id u₁) : PivTerm O S u₂ u₂) (.id u₂) := by
  subst hu; exact .rew_rfl _

private theorem piv_rew_split {O : Type} {S : BoxSig O} {u₁ u₂ v₁ v₂ : List (O × Pol)}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (f : PivTerm O S u₁ v₁) :
    PivEq (.rew hu hv f) (.rew rfl hv (.rew hu rfl f)) :=
  .symm (.rew_rew hu rfl rfl hv f)

private theorem piv_rew_comp_l {O : Type} {S : BoxSig O} {u v₁ v₂ w₁ w₂ : List (O × Pol)}
    (hv : v₁ = v₂) (hw : w₁ = w₂) (g : PivTerm O S v₁ w₁) (f : PivTerm O S u v₂) :
    PivEq (.comp (.rew hv hw g) f) (.rew rfl hw (.comp g (.rew rfl hv.symm f))) := by
  subst hv; subst hw
  exact .trans (.comp_congr (.rew_rfl g) (.symm (.rew_rfl f)))
    (.symm (.rew_rfl (.comp g (.rew rfl rfl f))))

private theorem piv_rew_comp_r {O : Type} {S : BoxSig O} {u₁ u₂ v₁ v₂ w : List (O × Pol)}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (g : PivTerm O S v₂ w) (f : PivTerm O S u₁ v₁) :
    PivEq (.comp g (.rew hu hv f)) (.rew hu rfl (.comp (.rew hv.symm rfl g) f)) := by
  subst hu; subst hv
  exact .trans (.comp_congr (.symm (.rew_rfl g)) (.rew_rfl f))
    (.symm (.rew_rfl (.comp (.rew rfl rfl g) f)))

private theorem piv_tens_split_l {O : Type} {S : BoxSig O} {u₁ v₁ u₂ v₂ : List (O × Pol)}
    (f : PivTerm O S u₁ v₁) (g : PivTerm O S u₂ v₂) :
    PivEq (.tens f g) (.comp (.tens (.id v₁) g) (.tens f (.id u₂))) :=
  .symm (.trans (.interchange (.id v₁) f g (.id u₂)) (.tens_congr (.id_comp f) (.comp_id g)))

private theorem piv_tens_split_r {O : Type} {S : BoxSig O} {u₁ v₁ u₂ v₂ : List (O × Pol)}
    (f : PivTerm O S u₁ v₁) (g : PivTerm O S u₂ v₂) :
    PivEq (.tens f g) (.comp (.tens f (.id v₂)) (.tens (.id u₁) g)) :=
  .symm (.trans (.interchange f (.id u₁) (.id v₂) g) (.tens_congr (.comp_id f) (.id_comp g)))

private theorem piv_tens_assoc_inv {O : Type} {S : BoxSig O}
    {u₁ v₁ u₂ v₂ u₃ v₃ : List (O × Pol)}
    (f : PivTerm O S u₁ v₁) (g : PivTerm O S u₂ v₂) (h : PivTerm O S u₃ v₃) :
    PivEq (.tens (.tens f g) h)
      (.rew (List.append_assoc u₁ u₂ u₃).symm (List.append_assoc v₁ v₂ v₃).symm
        (.tens f (.tens g h))) :=
  piv_rew_symm (.tens_assoc f g h)

private theorem piv_state_scalar_left {O : Type} {S : BoxSig O} {w : List (O × Pol)}
    (s : PivTerm O S [] []) (f : PivTerm O S [] w) :
    PivEq (.rew (List.nil_append []) (List.nil_append w) (.tens s f)) (.comp f s) := by
  refine .trans (.rew_congr _ _ (piv_tens_split_l s f)) ?_
  refine .trans (.symm (.rew_comp (List.nil_append []) (List.nil_append []) (List.nil_append w)
    (.tens (.id []) f) (.tens s (.id [])))) ?_
  exact .comp_congr (.tens_unit_left f) (.tens_unit_right s)

private theorem piv_state_scalar_right {O : Type} {S : BoxSig O} {w : List (O × Pol)}
    (f : PivTerm O S [] w) (s : PivTerm O S [] []) :
    PivEq (.rew (List.append_nil []) (List.append_nil w) (.tens f s)) (.comp f s) := by
  refine .trans (.rew_congr _ _ (piv_tens_split_r f s)) ?_
  refine .trans (.symm (.rew_comp (List.append_nil []) (List.append_nil []) (List.append_nil w)
    (.tens f (.id [])) (.tens (.id []) s))) ?_
  exact .comp_congr (.tens_unit_right f) (.tens_unit_left s)

private theorem piv_scalar_comm {O : Type} {S : BoxSig O}
    (s₁ s₂ : PivTerm O S [] []) :
    PivEq (.comp s₁ s₂) (.comp s₂ s₁) :=
  .trans (.symm (piv_state_scalar_left s₂ s₁)) (piv_state_scalar_right s₂ s₁)

private def archTerm {O : Type} {S : BoxSig O} (a : O) (p : Pol) {w : List (O × Pol)}
    (s : PivTerm O S [] w) : PivTerm O S [] ((a, p.flip) :: w ++ [(a, p)]) :=
  .comp
    (.rew (show [(a, p.flip)] ++ ([] ++ [(a, p)]) = [dualWire (a, p), (a, p)] from rfl)
          (show [(a, p.flip)] ++ (w ++ [(a, p)]) = (a, p.flip) :: w ++ [(a, p)] from rfl)
      (.tens (.id [(a, p.flip)]) (.tens s (.id [(a, p)]))))
    (.cup (a, p))

mutual
  private def reifyLoop {O : Type} {S : BoxSig O} : ClosedLoop O → PivTerm O S [] []
    | .mk a p inner =>
        .comp (.cap (a, p.flip))
          (.rew rfl (show (a, p.flip) :: [] ++ [(a, p)] = [(a, p.flip), dualWire (a, p.flip)] by
              simp [dualWire, flip_flip])
            (archTerm a p (reifyBag inner)))

  private def reifyBag {O : Type} {S : BoxSig O} : List (ClosedLoop O) → PivTerm O S [] []
    | [] => .id []
    | c :: cs => .comp (reifyLoop c) (reifyBag cs)
end

private def reifyForest {O : Type} {S : BoxSig O} :
    (f : PlanarForest O) → PivTerm O S [] f.boundary
  | .empty l => reifyBag l
  | .arch a p m1 m2 =>
      .rew (List.nil_append [])
        (show ((a, p.flip) :: m1.boundary ++ [(a, p)]) ++ m2.boundary =
            (PlanarForest.arch a p m1 m2).boundary by
          simp [PlanarForest.boundary, List.append_assoc])
        (.tens (archTerm a p (reifyForest m1)) (reifyForest m2))

private theorem archTerm_congr {O : Type} {S : BoxSig O} (a : O) (p : Pol)
    {w : List (O × Pol)} {s₁ s₂ : PivTerm O S [] w} (h : PivEq s₁ s₂) :
    PivEq (archTerm a p s₁) (archTerm a p s₂) :=
  .comp_congr (.rew_congr _ _ (.tens_congr (.refl _) (.tens_congr h (.refl _)))) (.refl _)

private theorem archTerm_rew {O : Type} {S : BoxSig O} (a : O) (p : Pol)
    {w₁ w₂ : List (O × Pol)} (hw : w₁ = w₂) (s : PivTerm O S [] w₁) :
    PivEq (archTerm a p (.rew rfl hw s))
      (.rew rfl (by rw [hw]) (archTerm a p s)) := by
  subst hw
  exact .trans (archTerm_congr a p (.rew_rfl s)) (.symm (.rew_rfl _))

private theorem reifyBag_append {O : Type} {S : BoxSig O} (l₁ l₂ : List (ClosedLoop O)) :
    PivEq (reifyBag (S := S) (l₁ ++ l₂)) (.comp (reifyBag l₁) (reifyBag l₂)) := by
  induction l₁ with
  | nil => exact .symm (.id_comp _)
  | cons c cs ih =>
      simp only [List.cons_append, reifyBag]
      exact .trans (.comp_congr (.refl _) ih) (.symm (.comp_assoc _ _ _))

mutual
  private theorem reifyLoop_congr {O : Type} {S : BoxSig O} :
      ∀ {c₁ c₂ : ClosedLoop O}, LoopEq c₁ c₂ →
      PivEq (reifyLoop (S := S) c₁) (reifyLoop c₂)
    | _, _, .mk a p hb => by
        simp only [reifyLoop]
        exact .comp_congr (.refl _) (.rew_congr _ _ (archTerm_congr a p (reifyBag_congr hb)))

  private theorem reifyBag_congr {O : Type} {S : BoxSig O} :
      ∀ {l₁ l₂ : List (ClosedLoop O)}, BagEq l₁ l₂ →
      PivEq (reifyBag (S := S) l₁) (reifyBag l₂)
    | _, _, .nil => .refl _
    | _, _, .cons hl hxs => by
        simp only [reifyBag]
        exact .comp_congr (reifyLoop_congr hl) (reifyBag_congr hxs)
    | _, _, .swap x y l => by
        simp only [reifyBag]
        refine .trans (.symm (.comp_assoc _ _ _)) ?_
        refine .trans (.comp_congr (piv_scalar_comm _ _) (.refl _)) ?_
        exact .comp_assoc _ _ _
    | _, _, .trans h1 h2 => .trans (reifyBag_congr h1) (reifyBag_congr h2)
end

private theorem reifyForest_congr {O : Type} {S : BoxSig O} {f₁ f₂ : PlanarForest O}
    (h : ForestEq f₁ f₂) :
    PivEq (reifyForest (S := S) f₁)
      (.rew rfl (forestEq_boundary h).symm (reifyForest f₂)) := by
  induction h with
  | empty hb =>
      exact .trans (reifyBag_congr hb) (.symm (.rew_rfl _))
  | @arch a p m1 n1 m2 n2 h1 h2 ih1 ih2 =>
      simp only [reifyForest]
      have hb1 := forestEq_boundary h1
      have harch : PivEq (archTerm (S := S) a p (reifyForest m1))
          (.rew rfl (by rw [hb1]) (archTerm a p (reifyForest n1))) :=
        .trans (archTerm_congr a p ih1) (archTerm_rew a p hb1.symm (reifyForest n1))
      refine .trans (.rew_congr _ _ (.tens_congr harch ih2)) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      exact .symm (.rew_rew _ _ _ _ _)

private theorem reifyForest_addLoops {O : Type} {S : BoxSig O}
    (lps : List (ClosedLoop O)) (f : PlanarForest O) :
    PivEq (reifyForest (S := S) (f.addLoops lps))
      (.rew rfl (addLoops_boundary lps f).symm (.comp (reifyForest f) (reifyBag lps))) := by
  induction f with
  | empty l =>
      simp only [PlanarForest.addLoops, reifyForest]
      refine .trans (reifyBag_append lps l) ?_
      refine .trans (piv_scalar_comm _ _) ?_
      exact .symm (.rew_rfl _)
  | arch a p m1 m2 _ ihm2 =>
      simp only [PlanarForest.addLoops, reifyForest]
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) ihm2)) ?_
      have h1 : PivEq
          (.tens (archTerm (S := S) a p (reifyForest m1))
            (.rew rfl (addLoops_boundary lps m2).symm (.comp (reifyForest m2) (reifyBag lps))))
          (.rew (by simp) (by simp [addLoops_boundary])
            (.tens (archTerm a p (reifyForest m1)) (.comp (reifyForest m2) (reifyBag lps)))) := by
        refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _)
      refine .trans (.rew_congr _ _ h1) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      have h2 : PivEq
          (.tens (archTerm (S := S) a p (reifyForest m1)) (.comp (reifyForest m2) (reifyBag lps)))
          (.comp (.tens (archTerm a p (reifyForest m1)) (reifyForest m2)) (.tens (.id []) (reifyBag lps))) :=
        .symm (.trans (.interchange (archTerm a p (reifyForest m1)) (.id []) (reifyForest m2) (reifyBag lps))
          (.tens_congr (.comp_id _) (.refl _)))
      refine .trans (.rew_congr _ _ h2) ?_
      refine .trans (.symm (.rew_comp (List.nil_append []) (List.nil_append []) _ _ _)) ?_
      refine .trans (.comp_congr (.refl _) (.tens_unit_left (reifyBag lps))) ?_
      refine .symm (.trans (.symm (.rew_comp rfl rfl (addLoops_boundary lps (.arch a p m1 m2)).symm _ _)) ?_)
      exact .comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)

private theorem reifyForest_append {O : Type} {S : BoxSig O} (f₁ f₂ : PlanarForest O) :
    PivEq (reifyForest (S := S) (f₁.append f₂))
      (.rew (List.nil_append []) (append_boundary f₁ f₂).symm
        (.tens (reifyForest f₁) (reifyForest f₂))) := by
  induction f₁ with
  | empty l =>
      simp only [PlanarForest.append, reifyForest]
      refine .trans (reifyForest_addLoops l f₂) ?_
      exact .trans (.rew_congr rfl _ (.symm (piv_state_scalar_left (reifyBag l) (reifyForest f₂)))) (.rew_rew _ _ _ _ _)
  | arch a p x y _ ihy =>
      simp only [PlanarForest.append, reifyForest]
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) ihy)) ?_
      have h1 : PivEq
          (.tens (archTerm (S := S) a p (reifyForest x))
            (.rew (List.nil_append []) (append_boundary y f₂).symm (.tens (reifyForest y) (reifyForest f₂))))
          (.rew (by simp) (by simp [append_boundary])
            (.tens (archTerm a p (reifyForest x)) (.tens (reifyForest y) (reifyForest f₂)))) := by
        refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _)
      refine .trans (.rew_congr _ _ h1) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.symm (.tens_assoc (archTerm a p (reifyForest x)) (reifyForest y) (reifyForest f₂)))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      have h2 : PivEq
          (.tens (.rew (List.nil_append [])
            (show ((a, p.flip) :: x.boundary ++ [(a, p)]) ++ y.boundary = (PlanarForest.arch a p x y).boundary by
              simp [PlanarForest.boundary, List.append_assoc])
            (.tens (archTerm (S := S) a p (reifyForest x)) (reifyForest y)))
            (reifyForest f₂))
          (.rew (by simp) (by simp [PlanarForest.boundary, List.append_assoc])
            (.tens (.tens (archTerm a p (reifyForest x)) (reifyForest y)) (reifyForest f₂))) := by
        refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)
      exact .symm (.trans (.rew_congr _ _ h2) (.rew_rew _ _ _ _ _))

private theorem piv_apply_left_tens {O : Type} {S : BoxSig O}
    {w₁ w₁' w₂ : List (O × Pol)}
    (f : PivTerm O S w₁ w₁') (s₁ : PivTerm O S [] w₁) (s₂ : PivTerm O S [] w₂) :
    PivEq (.comp (.tens f (.id w₂)) (.tens s₁ s₂))
      (.tens (.comp f s₁) s₂) :=
  .trans (.interchange f s₁ (.id w₂) s₂) (.tens_congr (.refl _) (.id_comp s₂))

private theorem piv_apply_right_tens {O : Type} {S : BoxSig O}
    {w₁ w₂ w₂' : List (O × Pol)}
    (g : PivTerm O S w₂ w₂') (s₁ : PivTerm O S [] w₁) (s₂ : PivTerm O S [] w₂) :
    PivEq (.comp (.tens (.id w₁) g) (.tens s₁ s₂))
      (.tens s₁ (.comp g s₂)) :=
  .trans (.interchange (.id w₁) s₁ g s₂) (.tens_congr (.id_comp s₁) (.refl _))

private theorem piv_apply_inside_arch {O : Type} {S : BoxSig O} (a : O) (p : Pol)
    {w w' : List (O × Pol)} (f : PivTerm O S w w') (s : PivTerm O S [] w) :
    PivEq
      (.comp
        (.rew (show [(a, p.flip)] ++ (w ++ [(a, p)]) = (a, p.flip) :: w ++ [(a, p)] from rfl)
              (show [(a, p.flip)] ++ (w' ++ [(a, p)]) = (a, p.flip) :: w' ++ [(a, p)] from rfl)
          (.tens (.id [(a, p.flip)]) (.tens f (.id [(a, p)]))))
        (archTerm a p s))
      (archTerm a p (.comp f s)) := by
  simp only [archTerm]
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  refine .comp_congr ?_ (.refl _)
  refine .trans (.rew_comp _ _ _ _ _) ?_
  refine .rew_congr _ _ ?_
  refine .trans (.interchange (.id [(a, p.flip)]) (.id [(a, p.flip)]) _ _) ?_
  refine .tens_congr (.id_comp _) ?_
  exact .trans (.interchange f s (.id [(a, p)]) (.id [(a, p)])) (.tens_congr (.refl _) (.id_comp _))

private theorem piv_id_append_tens {O : Type} {S : BoxSig O}
    {l₁ l₂ u v r : List (O × Pol)} (t : PivTerm O S u v) :
    PivEq
      (.rew (by simp [List.append_assoc]) (by simp [List.append_assoc])
        (.tens (.id (l₁ ++ l₂)) (.tens t (.id r))))
      (.tens (.id l₁) (.tens (.id l₂) (.tens t (.id r)))) := by
  refine .trans (.rew_congr _ _ (.tens_congr (.symm (.tens_id l₁ l₂)) (.refl _))) ?_
  exact .tens_assoc (.id l₁) (.id l₂) (.tens t (.id r))

private theorem piv_tens_id_append {O : Type} {S : BoxSig O}
    {l u v r₁ r₂ : List (O × Pol)} (t : PivTerm O S u v) :
    PivEq
      (.rew (by simp [List.append_assoc]) (by simp [List.append_assoc])
        (.tens (.id l) (.tens t (.id (r₁ ++ r₂)))))
      (.tens (.tens (.id l) (.tens t (.id r₁))) (.id r₂)) := by
  refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.tens_congr (.refl _) (.symm (.tens_id r₁ r₂))))) ?_
  have h1 : PivEq (.tens t (.tens (.id r₁) (.id r₂)))
      (.rew (List.append_assoc u r₁ r₂) (List.append_assoc v r₁ r₂) (.tens (.tens t (.id r₁)) (.id r₂))) :=
    .symm (.tens_assoc t (.id r₁) (.id r₂))
  refine .trans (.rew_congr _ _ (.tens_congr (.refl _) h1)) ?_
  have h2 : PivEq (.tens (.id l) (.rew (List.append_assoc u r₁ r₂) (List.append_assoc v r₁ r₂) (.tens (.tens t (.id r₁)) (.id r₂))))
      (.rew (by rw [List.append_assoc]) (by rw [List.append_assoc])
        (.tens (.id l) (.tens (.tens t (.id r₁)) (.id r₂)))) := by
    refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _)
  refine .trans (.rew_congr _ _ h2) ?_
  refine .trans (.rew_rew _ _ _ _ _) ?_
  exact .symm (piv_rew_symm (.tens_assoc (.id l) (.tens t (.id r₁)) (.id r₂)))

private theorem archTerm_empty {O : Type} {S : BoxSig O} (a : O) (p : Pol) :
    PivEq (archTerm (S := S) a p (.id []))
      (.rew rfl (show [dualWire (a, p), (a, p)] = (a, p.flip) :: [] ++ [(a, p)] from rfl)
        (.cup (a, p))) := by
  simp only [archTerm]
  have h1 : PivEq (.tens (.id (S := S) [(a, p.flip)]) (.tens (.id ([] : List (O × Pol))) (.id [(a, p)])))
      (.id ([(a, p.flip)] ++ ([] ++ [(a, p)]))) :=
    .trans (.tens_congr (.refl _) (.tens_id [] [(a, p)])) (.tens_id [(a, p.flip)] ([] ++ [(a, p)]))
  refine .trans (.comp_congr (.rew_congr _ _ h1) (.refl _)) ?_
  refine .trans (.comp_congr (piv_rew_id _) (.refl _)) ?_
  exact .trans (.id_comp (.cup (a, p))) (.symm (.rew_rfl _))

private theorem piv_op_inside {O : Type} {S : BoxSig O}
    (x y : O × Pol) (tl r1 w2 : List (O × Pol))
    {u v : List (O × Pol)} (t : PivTerm O S u v) :
    PivEq
      (.rew (show (x :: tl) ++ (u ++ (r1 ++ y :: w2)) =
              ([x] ++ ((tl ++ (u ++ r1)) ++ [y])) ++ w2 by simp [List.append_assoc])
            (show (x :: tl) ++ (v ++ (r1 ++ y :: w2)) =
              ([x] ++ ((tl ++ (v ++ r1)) ++ [y])) ++ w2 by simp [List.append_assoc])
        (.tens (.id (x :: tl)) (.tens t (.id (r1 ++ y :: w2)))))
      (.tens (.tens (.id [x]) (.tens (.tens (.id tl) (.tens t (.id r1))) (.id [y]))) (.id w2)) := by
  have h1 := piv_id_append_tens (S := S) (l₁ := [x]) (l₂ := tl) (r := r1 ++ y :: w2) t
  have h2 := piv_tens_id_append (S := S) (l := tl) (r₁ := r1) (r₂ := [y] ++ w2) t
  have h3 : PivEq
      (.tens (.tens (.id tl) (.tens t (.id r1))) (.id ([y] ++ w2)))
      (.rew (List.append_assoc _ [y] w2) (List.append_assoc _ [y] w2)
        (.tens (.tens (.tens (.id tl) (.tens t (.id r1))) (.id [y])) (.id w2))) := by
    refine .trans (.tens_congr (.refl _) (.symm (.tens_id [y] w2))) ?_
    exact .symm (.tens_assoc (.tens (.id tl) (.tens t (.id r1))) (.id [y]) (.id w2))
  have h23 : PivEq
      (.tens (.id tl) (.tens t (.id (r1 ++ y :: w2))))
      (.rew (by simp [List.append_assoc]) (by simp [List.append_assoc])
        (.tens (.tens (.tens (.id tl) (.tens t (.id r1))) (.id [y])) (.id w2))) := by
    refine .trans (piv_rew_symm h2) ?_
    refine .trans (.rew_congr _ _ h3) (.rew_rew _ _ _ _ _)
  have h123 : PivEq
      (.tens (.id [x]) (.tens (.id tl) (.tens t (.id (r1 ++ y :: w2)))))
      (.rew (by simp [List.append_assoc]) (by simp [List.append_assoc])
        (.tens (.id [x]) (.tens (.tens (.tens (.id tl) (.tens t (.id r1))) (.id [y])) (.id w2)))) := by
    refine .trans (.tens_congr (.symm (.rew_rfl _)) h23) (.rew_tens _ _ _ _ _ _)
  refine .trans (.rew_congr _ _ (piv_rew_symm h1)) ?_
  refine .trans (.rew_rew _ _ _ _ _) ?_
  refine .trans (.rew_congr _ _ h123) ?_
  refine .trans (.rew_rew _ _ _ _ _) ?_
  refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id [x]) (.tens (.tens (.id tl) (.tens t (.id r1))) (.id [y])) (.id w2)))) ?_
  refine .trans (.rew_rew _ _ _ _ _) (.rew_rfl _)

private theorem piv_step_inside_arch {O : Type} {S : BoxSig O}
    (b : O) (q : Pol) (m1 m1' m2 : PlanarForest O)
    {tl r1 u v : List (O × Pol)} (t : PivTerm O S u v)
    (hm1 : m1.boundary = tl ++ u ++ r1)
    (hm1' : m1'.boundary = tl ++ v ++ r1)
    (hstep : PivEq (reifyForest (S := S) m1')
      (.rew rfl hm1'.symm
        (.comp (.rew (by simp [hm1, List.append_assoc]) (by simp [List.append_assoc])
          (.tens (.id tl) (.tens t (.id r1)))) (reifyForest m1)))) :
    PivEq (reifyForest (S := S) (.arch b q m1' m2))
      (.rew rfl (show (PlanarForest.arch b q m1' m2).boundary =
          ((b, q.flip) :: tl) ++ v ++ (r1 ++ (b, q) :: m2.boundary) by
            simp [PlanarForest.boundary, hm1', List.append_assoc]).symm
        (.comp
          (.rew (show ((b, q.flip) :: tl) ++ (u ++ (r1 ++ (b, q) :: m2.boundary)) =
                  (PlanarForest.arch b q m1 m2).boundary by
                    simp [PlanarForest.boundary, hm1, List.append_assoc])
                (show ((b, q.flip) :: tl) ++ (v ++ (r1 ++ (b, q) :: m2.boundary)) =
                  ((b, q.flip) :: tl) ++ v ++ (r1 ++ (b, q) :: m2.boundary) by
                    simp [List.append_assoc])
            (.tens (.id ((b, q.flip) :: tl)) (.tens t (.id (r1 ++ (b, q) :: m2.boundary)))))
          (reifyForest (.arch b q m1 m2)))) := by
  let op_m1 : PivTerm O S ((b, q.flip) :: m1.boundary ++ [(b, q)]) ((b, q.flip) :: (tl ++ v ++ r1) ++ [(b, q)]) :=
    .rew (show [(b, q.flip)] ++ (m1.boundary ++ [(b, q)]) = (b, q.flip) :: m1.boundary ++ [(b, q)] from rfl)
         (show [(b, q.flip)] ++ ((tl ++ v ++ r1) ++ [(b, q)]) = (b, q.flip) :: (tl ++ v ++ r1) ++ [(b, q)] from rfl)
      (.tens (.id [(b, q.flip)])
        (.tens (.rew (show tl ++ (u ++ r1) = m1.boundary by simp [hm1, List.append_assoc])
                     (show tl ++ (v ++ r1) = tl ++ v ++ r1 by simp [List.append_assoc])
          (.tens (.id tl) (.tens t (.id r1)))) (.id [(b, q)])))
  have h1 : PivEq (archTerm (S := S) b q (reifyForest m1'))
      (.rew rfl (show (b, q.flip) :: (tl ++ v ++ r1) ++ [(b, q)] = (b, q.flip) :: m1'.boundary ++ [(b, q)] by
            simp [hm1', List.append_assoc])
        (.comp op_m1 (archTerm b q (reifyForest m1)))) := by
    refine .trans (archTerm_congr b q hstep) ?_
    refine .trans (archTerm_rew b q hm1'.symm _) ?_
    exact .rew_congr rfl _ (.symm (piv_apply_inside_arch b q _ _))
  simp only [reifyForest]
  refine .trans (.rew_congr _ _ (.tens_congr h1 (.refl _))) ?_
  have h2 : PivEq
      (.tens (.rew rfl (show (b, q.flip) :: (tl ++ v ++ r1) ++ [(b, q)] = (b, q.flip) :: m1'.boundary ++ [(b, q)] by
            simp [hm1', List.append_assoc])
        (.comp op_m1 (archTerm (S := S) b q (reifyForest m1))))
        (reifyForest m2))
      (.rew rfl (show ((b, q.flip) :: (tl ++ v ++ r1) ++ [(b, q)]) ++ m2.boundary =
            ((b, q.flip) :: m1'.boundary ++ [(b, q)]) ++ m2.boundary by simp [hm1', List.append_assoc])
        (.tens (.comp op_m1 (archTerm b q (reifyForest m1))) (reifyForest m2))) := by
    refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)
  refine .trans (.rew_congr _ _ h2) ?_
  refine .trans (.rew_rew _ _ _ _ _) ?_
  refine .trans (.rew_congr _ _ (.symm (piv_apply_left_tens _ (archTerm b q (reifyForest m1)) (reifyForest m2)))) ?_
  refine .trans (.symm (.rew_comp (List.nil_append [])
    (show ((b, q.flip) :: m1.boundary ++ [(b, q)]) ++ m2.boundary =
      (PlanarForest.arch b q m1 m2).boundary by simp [PlanarForest.boundary, List.append_assoc])
    _ _ _)) ?_
  refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
  refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
  refine .comp_congr ?_ (.refl _)
  have hop := piv_op_inside (S := S) (b, q.flip) (b, q) tl r1 m2.boundary t
  have hinner : PivEq
      (.tens (.rew rfl rfl (.tens (.id [(b, q.flip)])
        (.tens (.rew (show tl ++ (u ++ r1) = m1.boundary by simp [hm1, List.append_assoc])
                     (show tl ++ (v ++ r1) = tl ++ v ++ r1 by simp [List.append_assoc])
          (.tens (.id tl) (.tens t (.id r1)))) (.id [(b, q)]))))
        (.id m2.boundary))
      (.rew (show ([(b, q.flip)] ++ ((tl ++ (u ++ r1)) ++ [(b, q)])) ++ m2.boundary =
                  ((b, q.flip) :: m1.boundary ++ [(b, q)]) ++ m2.boundary by simp [hm1, List.append_assoc])
            (show ([(b, q.flip)] ++ ((tl ++ (v ++ r1)) ++ [(b, q)])) ++ m2.boundary =
                  ((b, q.flip) :: (tl ++ v ++ r1) ++ [(b, q)]) ++ m2.boundary by simp [List.append_assoc])
        (.tens (.tens (.id [(b, q.flip)]) (.tens (.tens (.id tl) (.tens t (.id r1))) (.id [(b, q)])))
          (.id m2.boundary))) := by
    refine .trans (.tens_congr (.rew_rfl _) (.refl _)) ?_
    have ha : PivEq
        (.tens (.rew (show tl ++ (u ++ r1) = m1.boundary by simp [hm1, List.append_assoc])
                     (show tl ++ (v ++ r1) = tl ++ v ++ r1 by simp [List.append_assoc])
          (.tens (.id tl) (.tens t (.id r1)))) (.id [(b, q)]))
        (.rew (show (tl ++ (u ++ r1)) ++ [(b, q)] = m1.boundary ++ [(b, q)] by simp [hm1, List.append_assoc])
              (show (tl ++ (v ++ r1)) ++ [(b, q)] = (tl ++ v ++ r1) ++ [(b, q)] by simp [List.append_assoc])
          (.tens (.tens (.id tl) (.tens t (.id r1))) (.id [(b, q)]))) := by
      refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)
    have hb : PivEq
        (.tens (.id [(b, q.flip)]) (.tens (.rew (show tl ++ (u ++ r1) = m1.boundary by simp [hm1, List.append_assoc])
                     (show tl ++ (v ++ r1) = tl ++ v ++ r1 by simp [List.append_assoc])
          (.tens (.id tl) (.tens t (.id r1)))) (.id [(b, q)])))
        (.rew (show [(b, q.flip)] ++ ((tl ++ (u ++ r1)) ++ [(b, q)]) = (b, q.flip) :: m1.boundary ++ [(b, q)] by simp [hm1, List.append_assoc])
              (show [(b, q.flip)] ++ ((tl ++ (v ++ r1)) ++ [(b, q)]) = (b, q.flip) :: (tl ++ v ++ r1) ++ [(b, q)] by simp [List.append_assoc])
          (.tens (.id [(b, q.flip)]) (.tens (.tens (.id tl) (.tens t (.id r1))) (.id [(b, q)])))) := by
      refine .trans (.tens_congr (.symm (.rew_rfl _)) ha) (.rew_tens _ _ _ _ _ _)
    refine .trans (.tens_congr hb (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)
  refine .symm (.trans (.rew_congr _ _ hinner) ?_)
  refine .trans (.rew_rew _ _ _ _ _) ?_
  refine .symm (.trans (.rew_congr _ _ (piv_rew_symm hop)) ?_)
  exact .rew_rew _ _ _ _ _

private theorem piv_step_right_arch {O : Type} {S : BoxSig O}
    (b : O) (q : Pol) (m1 m2 m2' : PlanarForest O)
    {l2 r u v : List (O × Pol)} (t : PivTerm O S u v)
    (hm2 : m2.boundary = l2 ++ u ++ r)
    (hm2' : m2'.boundary = l2 ++ v ++ r)
    (hstep : PivEq (reifyForest (S := S) m2')
      (.rew rfl hm2'.symm
        (.comp (.rew (by simp [hm2, List.append_assoc]) (by simp [List.append_assoc])
          (.tens (.id l2) (.tens t (.id r)))) (reifyForest m2)))) :
    PivEq (reifyForest (S := S) (.arch b q m1 m2'))
      (.rew rfl (show (PlanarForest.arch b q m1 m2').boundary =
          ((b, q.flip) :: m1.boundary ++ (b, q) :: l2) ++ v ++ r by
            simp [PlanarForest.boundary, hm2', List.append_assoc]).symm
        (.comp
          (.rew (show ((b, q.flip) :: m1.boundary ++ (b, q) :: l2) ++ (u ++ r) =
                  (PlanarForest.arch b q m1 m2).boundary by
                    simp [PlanarForest.boundary, hm2, List.append_assoc])
                (show ((b, q.flip) :: m1.boundary ++ (b, q) :: l2) ++ (v ++ r) =
                  ((b, q.flip) :: m1.boundary ++ (b, q) :: l2) ++ v ++ r by
                    simp [List.append_assoc])
            (.tens (.id ((b, q.flip) :: m1.boundary ++ (b, q) :: l2)) (.tens t (.id r))))
          (reifyForest (.arch b q m1 m2)))) := by
  simp only [reifyForest]
  refine .trans (.rew_congr _ _ (.tens_congr (.refl _) hstep)) ?_
  have h1 : PivEq
      (.tens (archTerm (S := S) b q (reifyForest m1))
        (.rew rfl hm2'.symm
          (.comp (.rew (by simp [List.append_assoc, hm2]) (by simp [List.append_assoc])
            (.tens (.id l2) (.tens t (.id r)))) (reifyForest m2))))
      (.rew (by simp) (by simp [List.append_assoc, hm2'])
        (.tens (archTerm b q (reifyForest m1))
          (.comp (.rew (show l2 ++ (u ++ r) = m2.boundary by simp [hm2, List.append_assoc])
                       (show l2 ++ (v ++ r) = l2 ++ v ++ r by simp [List.append_assoc])
            (.tens (.id l2) (.tens t (.id r)))) (reifyForest m2)))) := by
    refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _)
  refine .trans (.rew_congr _ _ h1) ?_
  refine .trans (.rew_rew _ _ _ _ _) ?_
  refine .trans (.rew_congr _ _ (.symm (piv_apply_right_tens _ (archTerm b q (reifyForest m1)) (reifyForest m2)))) ?_
  refine .trans (.symm (.rew_comp (List.nil_append [])
    (show ((b, q.flip) :: m1.boundary ++ [(b, q)]) ++ m2.boundary =
      (PlanarForest.arch b q m1 m2).boundary by simp [PlanarForest.boundary, List.append_assoc])
    _ _ _)) ?_
  refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
  refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
  refine .comp_congr ?_ (.refl _)
  have hop_raw := piv_id_append_tens (S := S)
    (l₁ := (b, q.flip) :: m1.boundary ++ [(b, q)]) (l₂ := l2) (r := r) t
  have hEq_l : ((b, q.flip) :: m1.boundary ++ [(b, q)]) ++ l2 = (b, q.flip) :: m1.boundary ++ (b, q) :: l2 := by
    simp [List.append_assoc]
  have hop_gen : ∀ (w : List (O × Pol)) (hw : ((b, q.flip) :: m1.boundary ++ [(b, q)]) ++ l2 = w),
      PivEq (.rew (by rw [← hw, List.append_assoc]) (by rw [← hw, List.append_assoc])
          (.tens (.id w) (.tens t (.id r))))
        (.tens (.id ((b, q.flip) :: m1.boundary ++ [(b, q)])) (.tens (.id l2) (.tens t (.id r)))) := by
    intro w hw; subst hw; exact hop_raw
  have hop := hop_gen _ hEq_l
  have hinner : PivEq
      (.tens (.id ((b, q.flip) :: m1.boundary ++ [(b, q)]))
        (.rew (show l2 ++ (u ++ r) = m2.boundary by simp [hm2, List.append_assoc])
              (show l2 ++ (v ++ r) = l2 ++ v ++ r by simp [List.append_assoc])
          (.tens (.id l2) (.tens t (.id r)))))
      (.rew (show ((b, q.flip) :: m1.boundary ++ [(b, q)]) ++ (l2 ++ (u ++ r)) =
              ((b, q.flip) :: m1.boundary ++ [(b, q)]) ++ m2.boundary by simp [hm2, List.append_assoc])
            (show ((b, q.flip) :: m1.boundary ++ [(b, q)]) ++ (l2 ++ (v ++ r)) =
              ((b, q.flip) :: m1.boundary ++ [(b, q)]) ++ (l2 ++ v ++ r) by simp [List.append_assoc])
        (.tens (.id ((b, q.flip) :: m1.boundary ++ [(b, q)])) (.tens (.id l2) (.tens t (.id r))))) := by
    refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _)
  refine .symm (.trans (.rew_congr _ _ hinner) ?_)
  refine .trans (.rew_rew _ _ _ _ _) ?_
  refine .symm (.trans (.rew_congr _ _ (piv_rew_symm hop)) ?_)
  exact .rew_rew _ _ _ _ _

private theorem reifyForest_eq {O : Type} {S : BoxSig O} {f₁ f₂ : PlanarForest O} (h : f₁ = f₂) :
    PivEq (reifyForest (S := S) f₁)
      (.rew rfl (congrArg PlanarForest.boundary h).symm (reifyForest f₂)) := by
  subst h; exact .symm (.rew_rfl _)

private theorem reifyForest_insertCupAt {O : Type} {S : BoxSig O}
    (f : PlanarForest O) (a : O) (p : Pol) {l r : List (O × Pol)}
    (hb : f.boundary = l ++ r) :
    PivEq (reifyForest (S := S) (insertCupAt l.length a p f))
      (.rew rfl (insertCupAt_boundary f a p hb).symm
        (.comp
          (.rew (by simp [hb]) (by simp [dualWire, List.append_assoc])
            (.tens (.id l) (.tens (.cup (a, p)) (.id r))))
          (reifyForest f))) := by
  induction f generalizing l r with
  | empty l0 =>
      simp [PlanarForest.boundary] at hb
      rcases hb with ⟨rfl, rfl⟩
      simp only [List.length_nil, insertCupAt, reifyForest]
      refine .trans (.rew_congr _ _ (.tens_congr (archTerm_empty a p) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.rew_rfl _) (.refl _))) ?_
      refine .trans (piv_state_scalar_right (.cup (a, p)) (reifyBag l0)) ?_
      have h2 : PivEq
          (.rew (by simp) (by simp [dualWire])
            (.tens (.id (S := S) ([] : List (O × Pol))) (.tens (.cup (a, p)) (.id ([] : List (O × Pol))))))
          (.cup (a, p)) := by
        have h3 : PivEq (.tens (.cup (S := S) (a, p)) (.id ([] : List (O × Pol))))
            (.rew (List.append_nil []).symm (List.append_nil _).symm (.cup (a, p))) :=
          piv_rew_symm (.tens_unit_right (.cup (a, p)))
        refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) h3)) ?_
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
        refine .trans (.rew_rew _ _ _ _ _) (.tens_unit_left (.cup (a, p)))
      exact .symm (.trans (.rew_rfl _) (.comp_congr h2 (.refl _)))
  | arch b q m1 m2 ihm1 ihm2 =>
      cases l with
      | nil =>
          simp only [List.nil_append] at hb
          subst hb
          simp only [List.length_nil, insertCupAt, reifyForest]
          refine .trans (.rew_congr _ _ (.tens_congr (archTerm_empty a p) (.refl _))) ?_
          refine .trans (.rew_congr _ _ (.tens_congr (.rew_rfl _) (.refl _))) ?_
          have h1 : PivEq (.tens (.cup (a, p)) (reifyForest (S := S) (.arch b q m1 m2)))
              (.comp (.tens (.cup (a, p)) (.id (PlanarForest.arch b q m1 m2).boundary))
                (.tens (.id []) (reifyForest (.arch b q m1 m2)))) :=
            piv_tens_split_r (.cup (a, p)) (reifyForest (.arch b q m1 m2))
          refine .trans (.rew_congr _ _ h1) ?_
          refine .trans (.symm (.rew_comp (List.nil_append []) (List.nil_append _) _ _ _)) ?_
          refine .trans (.comp_congr (.refl _) (.tens_unit_left _)) ?_
          refine .symm (.trans (.rew_rfl _) (.comp_congr ?_ (.refl _)))
          have h2 := PivEq.tens_unit_left
            (.tens (.cup (a, p)) (.id (PlanarForest.arch b q m1 m2).boundary) : PivTerm O S _ _)
          exact .trans (.rew_congr _ _ (piv_rew_symm h2)) (.rew_rew _ _ _ _ _)
      | cons hd tl =>
          simp only [PlanarForest.boundary, List.cons_append, List.cons.injEq] at hb
          rcases hb with ⟨rfl, hrest⟩
          by_cases hle : tl.length ≤ m1.boundary.length
          · have hsplit : ∃ r1, m1.boundary = tl ++ r1 ∧ r = r1 ++ (b, q) :: m2.boundary := by
              have := List.append_eq_append_iff.mp hrest
              rcases this with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
              · have hs0 : s = [] := by
                  have hlen := congrArg List.length hs1; simp at hlen
                  exact List.eq_nil_of_length_eq_zero (by omega)
                subst hs0; simp at hs1 hs2
                exact ⟨[], by simpa using hs1.symm, by simpa using hs2.symm⟩
              · exact ⟨s, hs1, hs2⟩
            rcases hsplit with ⟨r1, hm1, hr⟩
            subst hr
            have hm1' := insertCupAt_boundary m1 a p hm1
            have hstep := ihm1 hm1
            have hins : insertCupAt ((b, q.flip) :: tl).length a p (.arch b q m1 m2) =
                .arch b q (insertCupAt tl.length a p m1) m2 := by
              simp only [List.length_cons]; rw [insertCupAt_succ, if_pos hle]
            refine .trans (reifyForest_eq hins) ?_
            refine .trans (.rew_congr rfl _ (piv_step_inside_arch b q m1 (insertCupAt tl.length a p m1) m2 (.cup (a, p))
              (by simpa using hm1) (by simpa [dualWire] using hm1')
              (by simpa [dualWire] using hstep))) (.rew_rew _ _ _ _ _)
          · have hsplit : ∃ l2, tl = m1.boundary ++ (b, q) :: l2 ∧ m2.boundary = l2 ++ r := by
              have := List.append_eq_append_iff.mp hrest
              rcases this with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
              · cases s with
                | nil => have hlen := congrArg List.length hs1; simp at hlen; omega
                | cons sh st => simp at hs2; rcases hs2 with ⟨rfl, hm2⟩; exact ⟨st, hs1, hm2⟩
              · have hlen := congrArg List.length hs1; simp at hlen; omega
            rcases hsplit with ⟨l2, htl, hm2⟩
            subst htl
            have hlen : (m1.boundary ++ (b, q) :: l2).length - m1.boundary.length - 1 = l2.length := by
              simp
            have hm2' := insertCupAt_boundary m2 a p hm2
            have hstep := ihm2 hm2
            have hins : insertCupAt ((b, q.flip) :: (m1.boundary ++ (b, q) :: l2)).length a p (.arch b q m1 m2) =
                .arch b q m1 (insertCupAt l2.length a p m2) := by
              simp only [List.length_cons]; rw [insertCupAt_succ, if_neg hle, hlen]
            refine .trans (reifyForest_eq hins) ?_
            refine .trans (.rew_congr rfl _ (piv_step_right_arch b q m1 m2 (insertCupAt l2.length a p m2) (.cup (a, p))
              (by simpa using hm2) (by simpa [dualWire] using hm2')
              (by simpa [dualWire] using hstep))) (.rew_rew _ _ _ _ _)

private theorem piv_cup_cup_cap_left {O : Type} {S : BoxSig O} (a : O) (p : Pol) :
    PivEq
      (.comp
        (.rew (show [(a, p), (a, p.flip)] ++ [(a, p), (a, p.flip)] =
                [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) from rfl)
              (show [] ++ [(a, p), (a, p.flip)] = [dualWire (a, p.flip), (a, p.flip)] by
                simp [dualWire, flip_flip])
          (.tens (.cap (S := S) (a, p)) (.id [(a, p), (a, p.flip)])))
        (.comp
          (.rew (show [(a, p)] ++ ([] ++ [(a, p.flip)]) = [dualWire (a, p.flip), (a, p.flip)] by
                  simp [dualWire, flip_flip])
                rfl
            (.tens (.id [(a, p)]) (.tens (.cup (a, p)) (.id [(a, p.flip)]))))
          (.cup (a, p.flip))))
      (.cup (S := S) (a, p.flip)) := by
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  have h1 : PivEq
      (.tens (.cap (S := S) (a, p)) (.id [(a, p), (a, p.flip)]))
      (.rew (List.append_assoc [(a, p), (a, p.flip)] [(a, p)] [(a, p.flip)])
            (List.append_assoc [] [(a, p)] [(a, p.flip)])
        (.tens (.tens (.cap (a, p)) (.id [(a, p)])) (.id [(a, p.flip)]))) := by
    refine .trans (.tens_congr (.refl _) (.symm (.tens_id [(a, p)] [(a, p.flip)]))) ?_
    exact .symm (.tens_assoc (.cap (a, p)) (.id [(a, p)]) (.id [(a, p.flip)]))
  have h2 : PivEq
      (.tens (.id (S := S) [(a, p)]) (.tens (.cup (a, p)) (.id [(a, p.flip)])))
      (.rew (List.append_assoc [(a, p)] [] [(a, p.flip)])
            (List.append_assoc [(a, p)] [(a, p.flip), (a, p)] [(a, p.flip)])
        (.tens (.tens (.id [(a, p)]) (.cup (a, p))) (.id [(a, p.flip)]))) :=
    .symm (.tens_assoc (.id [(a, p)]) (.cup (a, p)) (.id [(a, p.flip)]))
  have hmid : PivEq
      (.comp
        (.rew (show [(a, p), (a, p.flip)] ++ [(a, p), (a, p.flip)] =
                [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) from rfl)
              (show [] ++ [(a, p), (a, p.flip)] = [dualWire (a, p.flip), (a, p.flip)] by
                simp [dualWire, flip_flip])
          (.tens (.cap (a, p)) (.id [(a, p), (a, p.flip)])))
        (.rew (show [(a, p)] ++ ([] ++ [(a, p.flip)]) = [dualWire (a, p.flip), (a, p.flip)] by
                simp [dualWire, flip_flip])
              rfl
          (.tens (.id [(a, p)]) (.tens (.cup (a, p)) (.id [(a, p.flip)])))))
      (.id (S := S) [dualWire (a, p.flip), (a, p.flip)]) := by
    refine .trans (.comp_congr (.trans (.rew_congr _ _ h1) (.rew_rew _ _ _ _ _))
      (.trans (.rew_congr _ _ h2) (.rew_rew _ _ _ _ _))) ?_
    refine .trans (.rew_comp _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.interchange _ _ (.id [(a, p.flip)]) (.id [(a, p.flip)]))) ?_
    have hsn := PivEq.snake_left (S := S) (a, p)
    let f_sn : PivTerm O S ([(a, p)] ++ []) ([(a, p)] ++ [dualWire (a, p), (a, p)]) :=
      .tens (.id [(a, p)]) (.cup (a, p))
    let g_sn : PivTerm O S ([(a, p), dualWire (a, p)] ++ [(a, p)]) ([] ++ [(a, p)]) :=
      .tens (.cap (a, p)) (.id [(a, p)])
    have hsc : PivEq
        (.comp (.rew (show [(a, p), dualWire (a, p)] ++ [(a, p)] = [(a, p)] ++ [dualWire (a, p), (a, p)] from rfl) rfl g_sn)
          (.rew (List.append_nil [(a, p)]) rfl f_sn))
        (.rew (List.append_nil [(a, p)]) rfl (.comp g_sn f_sn)) :=
      .rew_comp (List.append_nil [(a, p)]) rfl rfl g_sn f_sn
    have hsn' := piv_rew_symm (.trans (.symm hsc) hsn)
    refine .trans (.rew_congr _ _ (.tens_congr hsn' (.id_comp (.id [(a, p.flip)])))) ?_
    have ht : PivEq
        (.tens (.rew (List.append_nil [(a, p)]).symm rfl (.id (S := S) [(a, p)])) (.id [(a, p.flip)]))
        (.rew (by simp) (by simp) (.tens (.id [(a, p)]) (.id [(a, p.flip)]))) := by
      refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)
    refine .trans (.rew_congr _ _ ht) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.tens_id [(a, p)] [(a, p.flip)])) (piv_rew_id _)
  exact .trans (.comp_congr hmid (.refl _)) (.id_comp _)

private theorem piv_cup_cup_cap_right {O : Type} {S : BoxSig O} (a : O) (p : Pol) :
    PivEq
      (.comp
        (.rew (show [(a, p), (a, p.flip)] ++ [(a, p), (a, p.flip)] =
                [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) from rfl)
              (show [(a, p), (a, p.flip)] ++ [] = [dualWire (a, p.flip), (a, p.flip)] by
                simp [dualWire, flip_flip])
          (.tens (.id (S := S) [(a, p), (a, p.flip)]) (.cap (a, p))))
        (.comp
          (.rew (show [(a, p)] ++ ([] ++ [(a, p.flip)]) = [dualWire (a, p.flip), (a, p.flip)] by
                  simp [dualWire, flip_flip])
                rfl
            (.tens (.id [(a, p)]) (.tens (.cup (a, p)) (.id [(a, p.flip)]))))
          (.cup (a, p.flip))))
      (.cup (S := S) (a, p.flip)) := by
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  have h1 : PivEq
      (.tens (.id (S := S) [(a, p), (a, p.flip)]) (.cap (a, p)))
      (.rew (List.append_assoc [(a, p)] [(a, p.flip)] [(a, p), (a, p.flip)]).symm
            (List.append_assoc [(a, p)] [(a, p.flip)] []).symm
        (.tens (.id [(a, p)]) (.tens (.id [(a, p.flip)]) (.cap (a, p))))) := by
    refine .trans (.tens_congr (.symm (.tens_id [(a, p)] [(a, p.flip)])) (.refl _)) ?_
    exact piv_tens_assoc_inv (.id [(a, p)]) (.id [(a, p.flip)]) (.cap (a, p))
  have hmid : PivEq
      (.comp
        (.rew (show [(a, p), (a, p.flip)] ++ [(a, p), (a, p.flip)] =
                [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) from rfl)
              (show [(a, p), (a, p.flip)] ++ [] = [dualWire (a, p.flip), (a, p.flip)] by
                simp [dualWire, flip_flip])
          (.tens (.id [(a, p), (a, p.flip)]) (.cap (a, p))))
        (.rew (show [(a, p)] ++ ([] ++ [(a, p.flip)]) = [dualWire (a, p.flip), (a, p.flip)] by
                simp [dualWire, flip_flip])
              rfl
          (.tens (.id [(a, p)]) (.tens (.cup (a, p)) (.id [(a, p.flip)])))))
      (.id (S := S) [dualWire (a, p.flip), (a, p.flip)]) := by
    refine .trans (.comp_congr (.trans (.rew_congr _ _ h1) (.rew_rew _ _ _ _ _)) (.refl _)) ?_
    refine .trans (.rew_comp _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.interchange (.id [(a, p)]) (.id [(a, p)]) _ _)) ?_
    have hsn := PivEq.snake_right (S := S) (a, p.flip)
    have hsn' : PivEq
        (.comp
          (.rew (show [(a, p.flip)] ++ [(a, p), (a, p.flip)] = [(a, p.flip), (a, p)] ++ [(a, p.flip)] from rfl)
                (List.append_nil [(a, p.flip)])
            (.tens (.id [(a, p.flip)]) (.cap (a, p))))
          (.tens (.cup (a, p)) (.id [(a, p.flip)])))
        (.id (S := S) [(a, p.flip)]) := by
      cases p <;> exact .trans (.comp_congr (.refl _) (.symm (.rew_rfl _))) hsn
    let f_sn : PivTerm O S ([] ++ [(a, p.flip)]) ([dualWire (a, p), (a, p)] ++ [(a, p.flip)]) :=
      .tens (.cup (a, p)) (.id [(a, p.flip)])
    let g_sn : PivTerm O S ([(a, p.flip)] ++ [(a, p), dualWire (a, p)]) ([(a, p.flip)] ++ []) :=
      .tens (.id [(a, p.flip)]) (.cap (a, p))
    have hsc : PivEq
        (.comp (.rew (show [(a, p.flip)] ++ [(a, p), (a, p.flip)] = [(a, p.flip), (a, p)] ++ [(a, p.flip)] from rfl)
                (List.append_nil [(a, p.flip)]) g_sn)
          (.rew rfl rfl f_sn))
        (.rew rfl (List.append_nil [(a, p.flip)]) (.comp g_sn f_sn)) :=
      .rew_comp rfl rfl (List.append_nil [(a, p.flip)]) g_sn f_sn
    have hsn'' := piv_rew_symm (.trans (.symm hsc) (.trans (.comp_congr (.refl _) (.rew_rfl _)) hsn'))
    refine .trans (.rew_congr _ _ (.tens_congr (.id_comp (.id [(a, p)])) hsn'')) ?_
    have ht : PivEq
        (.tens (.id (S := S) [(a, p)]) (.rew rfl (List.append_nil [(a, p.flip)]).symm (.id [(a, p.flip)])))
        (.rew (by simp) (by simp) (.tens (.id [(a, p)]) (.id [(a, p.flip)]))) := by
      refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _)
    refine .trans (.rew_congr _ _ ht) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.tens_id [(a, p)] [(a, p.flip)])) (piv_rew_id _)
  exact .trans (.comp_congr hmid (.refl _)) (.id_comp _)

private theorem piv_cup_tens_cup_cap_mid {O : Type} {S : BoxSig O} (a : O) (p : Pol) :
    PivEq
      (.comp
        (.rew (show [(a, p.flip)] ++ ([(a, p), (a, p.flip)] ++ [(a, p)]) =
                [dualWire (a, p), (a, p)] ++ [dualWire (a, p), (a, p)] from rfl)
              (show [(a, p.flip)] ++ ([] ++ [(a, p)]) = [dualWire (a, p), (a, p)] from rfl)
          (.tens (.id [(a, p.flip)]) (.tens (.cap (a, p)) (.id [(a, p)]))))
        (.rew (List.nil_append []) rfl (.tens (.cup (a, p)) (.cup (a, p)))))
      (.cup (S := S) (a, p)) := by
  have hsplit : PivEq (.tens (.cup (S := S) (a, p)) (.cup (a, p)))
      (.comp (.tens (.id [dualWire (a, p), (a, p)]) (.cup (a, p))) (.tens (.cup (a, p)) (.id []))) :=
    piv_tens_split_l (.cup (a, p)) (.cup (a, p))
  refine .trans (.comp_congr (.refl _) (.rew_congr _ _ hsplit)) ?_
  refine .trans (.comp_congr (.refl _) (.symm (.rew_comp (List.nil_append []) (List.append_nil _) rfl _ _))) ?_
  refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.tens_unit_right (.cup (a, p))))) ?_
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  have h2 : PivEq (.tens (.id (S := S) [dualWire (a, p), (a, p)]) (.cup (a, p)))
      (.rew (List.append_assoc [(a, p.flip)] [(a, p)] []).symm
            (List.append_assoc [(a, p.flip)] [(a, p)] [dualWire (a, p), (a, p)]).symm
        (.tens (.id [(a, p.flip)]) (.tens (.id [(a, p)]) (.cup (a, p))))) := by
    refine .trans (.tens_congr (.symm (.tens_id [(a, p.flip)] [(a, p)])) (.refl _)) ?_
    exact piv_tens_assoc_inv (.id [(a, p.flip)]) (.id [(a, p)]) (.cup (a, p))
  have hmid : PivEq
      (.comp
        (.rew (show [(a, p.flip)] ++ ([(a, p), (a, p.flip)] ++ [(a, p)]) =
                [dualWire (a, p), (a, p)] ++ [dualWire (a, p), (a, p)] from rfl)
              (show [(a, p.flip)] ++ ([] ++ [(a, p)]) = [dualWire (a, p), (a, p)] from rfl)
          (.tens (.id [(a, p.flip)]) (.tens (.cap (a, p)) (.id [(a, p)]))))
        (.rew (List.append_nil _) rfl (.tens (.id [dualWire (a, p), (a, p)]) (.cup (a, p)))))
      (.id (S := S) [dualWire (a, p), (a, p)]) := by
    refine .trans (.comp_congr (.refl _) (.trans (.rew_congr _ _ h2) (.rew_rew _ _ _ _ _))) ?_
    refine .trans (.rew_comp _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.interchange (.id [(a, p.flip)]) (.id [(a, p.flip)]) _ _)) ?_
    have hsn := PivEq.snake_left (S := S) (a, p)
    let f_sn : PivTerm O S ([(a, p)] ++ []) ([(a, p)] ++ [dualWire (a, p), (a, p)]) :=
      .tens (.id [(a, p)]) (.cup (a, p))
    let g_sn : PivTerm O S ([(a, p), dualWire (a, p)] ++ [(a, p)]) ([] ++ [(a, p)]) :=
      .tens (.cap (a, p)) (.id [(a, p)])
    have hsc : PivEq
        (.comp (.rew (show [(a, p), dualWire (a, p)] ++ [(a, p)] = [(a, p)] ++ [dualWire (a, p), (a, p)] from rfl) rfl g_sn)
          (.rew (List.append_nil [(a, p)]) rfl f_sn))
        (.rew (List.append_nil [(a, p)]) rfl (.comp g_sn f_sn)) :=
      .rew_comp (List.append_nil [(a, p)]) rfl rfl g_sn f_sn
    have hsn' := piv_rew_symm (.trans (.symm hsc) hsn)
    refine .trans (.rew_congr _ _ (.tens_congr (.id_comp (.id [(a, p.flip)])) hsn')) ?_
    have ht : PivEq
        (.tens (.id (S := S) [(a, p.flip)]) (.rew (List.append_nil [(a, p)]).symm rfl (.id [(a, p)])))
        (.rew (by simp) (by simp) (.tens (.id [(a, p.flip)]) (.id [(a, p)]))) := by
      refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _)
    refine .trans (.rew_congr _ _ ht) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.tens_id [(a, p.flip)] [(a, p)])) (piv_rew_id _)
  exact .trans (.comp_congr hmid (.refl _)) (.id_comp _)

private theorem archTerm_flip_flip {O : Type} {S : BoxSig O} (a : O) (p : Pol)
    {w : List (O × Pol)} (s : PivTerm O S [] w) :
    PivEq (archTerm a p.flip s)
      (.rew rfl (show (a, p) :: w ++ [(a, p.flip)] = (a, p.flip.flip) :: w ++ [(a, p.flip)] by simp [flip_flip])
        (.comp
          (.rew (show [(a, p)] ++ ([] ++ [(a, p.flip)]) = [dualWire (a, p.flip), (a, p.flip)] by simp [dualWire, flip_flip])
                (show [(a, p)] ++ (w ++ [(a, p.flip)]) = (a, p) :: w ++ [(a, p.flip)] from rfl)
            (.tens (.id [(a, p)]) (.tens s (.id [(a, p.flip)]))))
          (.cup (a, p.flip)))) := by
  cases p <;> exact .symm (.rew_rfl _)

private theorem piv_cap_arch_nested_left {O : Type} {S : BoxSig O} (a : O) (p : Pol)
    {w1 w2 : List (O × Pol)} (s1 : PivTerm O S [] w1) (s2 : PivTerm O S [] w2) :
    PivEq
      (.comp
        (.rew (show [(a, p), (a, p.flip)] ++ (w1 ++ [(a, p)] ++ w2 ++ [(a, p.flip)]) =
                (a, p.flip.flip) :: (((a, p.flip) :: w1 ++ [(a, p)]) ++ w2) ++ [(a, p.flip)] by
                  simp [flip_flip, List.append_assoc])
              (show [] ++ (w1 ++ [(a, p)] ++ w2 ++ [(a, p.flip)]) =
                w1 ++ ((a, p.flip.flip) :: w2 ++ [(a, p.flip)]) by
                  simp [flip_flip, List.append_assoc])
          (.tens (.cap (a, p)) (.id (w1 ++ [(a, p)] ++ w2 ++ [(a, p.flip)]))))
        (archTerm a p.flip (.rew (List.nil_append []) rfl (.tens (archTerm a p s1) s2))))
      (.rew (List.nil_append []) rfl (.tens s1 (archTerm a p.flip s2))) := by
  let top_rest : PivTerm O S [(a, p), (a, p.flip)] (w1 ++ [(a, p)] ++ w2 ++ [(a, p.flip)]) :=
    .rew (show [] ++ ([(a, p)] ++ ([] ++ [(a, p.flip)])) = [(a, p), (a, p.flip)] from rfl)
         (show w1 ++ ([(a, p)] ++ (w2 ++ [(a, p.flip)])) = w1 ++ [(a, p)] ++ w2 ++ [(a, p.flip)] by
           simp [List.append_assoc])
      (.tens s1 (.tens (.id [(a, p)]) (.tens s2 (.id [(a, p.flip)]))))
  have hfactor : PivEq
      (archTerm a p.flip (.rew (List.nil_append []) rfl (.tens (archTerm a p s1) s2)))
      (.comp
        (.rew (show [(a, p), (a, p.flip)] ++ [(a, p), (a, p.flip)] =
                [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) from rfl)
              (show [(a, p), (a, p.flip)] ++ (w1 ++ [(a, p)] ++ w2 ++ [(a, p.flip)]) =
                (a, p.flip.flip) :: (((a, p.flip) :: w1 ++ [(a, p)]) ++ w2) ++ [(a, p.flip)] by
                  simp [flip_flip, List.append_assoc])
          (.tens (.id [(a, p), (a, p.flip)]) top_rest))
        (.comp
          (.rew (show [(a, p)] ++ ([] ++ [(a, p.flip)]) = [dualWire (a, p.flip), (a, p.flip)] by
                  simp [dualWire, flip_flip])
                rfl
            (.tens (.id [(a, p)]) (.tens (.cup (a, p)) (.id [(a, p.flip)]))))
          (.cup (a, p.flip)))) := by
    have h_inner_tens : PivEq
        (.rew (List.nil_append []) rfl (.tens (archTerm a p s1) s2))
        (.comp
          (.rew (show [(a, p.flip)] ++ ([] ++ [(a, p)]) ++ [] = [dualWire (a, p), (a, p)] from rfl)
                (show ([(a, p.flip)] ++ (w1 ++ [(a, p)])) ++ w2 = ((a, p.flip) :: w1 ++ [(a, p)]) ++ w2 from rfl)
            (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)]))) s2))
          (.cup (a, p))) := by
      simp only [archTerm]
      have ha : PivEq
          (.tens (.comp (.rew (show [(a, p.flip)] ++ ([] ++ [(a, p)]) = [dualWire (a, p), (a, p)] from rfl) rfl
            (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)])))) (.cup (a, p))) s2)
          (.comp
            (.tens (.rew (show [(a, p.flip)] ++ ([] ++ [(a, p)]) = [dualWire (a, p), (a, p)] from rfl) rfl
              (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)])))) s2)
            (.tens (.cup (a, p)) (.id []))) :=
        .symm (.trans (.interchange _ (.cup (a, p)) s2 (.id [])) (.tens_congr (.refl _) (.comp_id s2)))
      refine .trans (.rew_congr _ _ ha) ?_
      refine .trans (.symm (.rew_comp (List.nil_append []) (List.append_nil _) rfl _ _)) ?_
      refine .trans (.comp_congr (.refl _) (.tens_unit_right (.cup (a, p)))) ?_
      refine .comp_congr ?_ (.refl _)
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl s2)))) ?_
      exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
    refine .trans (archTerm_congr a p.flip h_inner_tens) ?_
    refine .trans (archTerm_flip_flip a p _) ?_
    refine .trans (.symm (.rew_comp rfl rfl _ _ _)) ?_
    refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
    have hsplit_inner : PivEq
        (.tens (.id [(a, p)]) (.tens (.comp
          (.rew (show ([(a, p.flip)] ++ ([] ++ [(a, p)])) ++ [] = [dualWire (a, p), (a, p)] from rfl)
                (show ([(a, p.flip)] ++ (w1 ++ [(a, p)])) ++ w2 = ((a, p.flip) :: w1 ++ [(a, p)]) ++ w2 from rfl)
            (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)]))) s2))
          (.cup (a, p))) (.id [(a, p.flip)])))
        (.comp
          (.tens (.id [(a, p)]) (.tens
            (.rew (show ([(a, p.flip)] ++ ([] ++ [(a, p)])) ++ [] = [dualWire (a, p), (a, p)] from rfl)
                  (show ([(a, p.flip)] ++ (w1 ++ [(a, p)])) ++ w2 = ((a, p.flip) :: w1 ++ [(a, p)]) ++ w2 from rfl)
              (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)]))) s2)) (.id [(a, p.flip)])))
          (.tens (.id [(a, p)]) (.tens (.cup (a, p)) (.id [(a, p.flip)])))) :=
      .symm (.trans (.interchange (.id [(a, p)]) (.id [(a, p)]) _ _)
        (.tens_congr (.id_comp _) (.trans (.interchange _ (.cup (a, p)) (.id [(a, p.flip)]) (.id [(a, p.flip)]))
          (.tens_congr (.refl _) (.id_comp _)))))
    refine .trans (.comp_congr (.rew_congr _ _ hsplit_inner) (.refl _)) ?_
    refine .trans (.comp_congr (.symm (.rew_comp _ rfl _ _ _)) (.refl _)) ?_
    refine .trans (.comp_assoc _ _ _) ?_
    refine .comp_congr ?_ (.refl _)
    have hreassoc : PivEq
        (.tens (.id [(a, p)])
          (.tens (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)]))) s2) (.id [(a, p.flip)])))
        (.rew (by simp) (by simp [List.append_assoc])
          (.tens (.id [(a, p), (a, p.flip)])
            (.tens s1 (.tens (.id [(a, p)]) (.tens s2 (.id [(a, p.flip)])))))) := by
      have r12 : PivEq
          (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)]))) s2)
          (.rew (by simp) (by simp [List.append_assoc])
            (.tens (.id [(a, p.flip)]) (.tens s1 (.tens (.id [(a, p)]) s2)))) := by
        refine .trans (piv_tens_assoc_inv (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)])) s2) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (piv_tens_assoc_inv s1 (.id [(a, p)]) s2))) ?_
        exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
      have r3 : PivEq
          (.tens (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)]))) s2) (.id [(a, p.flip)]))
          (.rew (by simp) (by simp [List.append_assoc])
            (.tens (.id [(a, p.flip)]) (.tens s1 (.tens (.id [(a, p)]) (.tens s2 (.id [(a, p.flip)])))))) := by
        refine .trans (.tens_congr r12 (.symm (.rew_rfl _))) ?_
        refine .trans (.rew_tens _ _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (piv_tens_assoc_inv _ _ _)) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (piv_tens_assoc_inv _ _ _))) ?_
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _))
          (.trans (.tens_congr (.symm (.rew_rfl _)) (piv_tens_assoc_inv _ _ _)) (.rew_tens _ _ _ _ _ _)))) ?_
        exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
      refine .trans (.tens_congr (.symm (.rew_rfl _)) r3) ?_
      refine .trans (.rew_tens _ _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id [(a, p)]) (.id [(a, p.flip)]) _))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      exact .rew_congr _ _ (.tens_congr (.tens_id [(a, p)] [(a, p.flip)]) (.refl _))
    have hL : PivEq
        (.tens (.id [(a, p)])
          (.tens (.rew (show ([(a, p.flip)] ++ ([] ++ [(a, p)])) ++ [] = [(a, p.flip), (a, p)] by simp)
                       (show ([(a, p.flip)] ++ (w1 ++ [(a, p)])) ++ w2 = ((a, p.flip) :: w1 ++ [(a, p)]) ++ w2 by simp)
            (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)]))) s2)) (.id [(a, p.flip)])))
        (.rew (show [(a, p)] ++ ((([(a, p.flip)] ++ ([] ++ [(a, p)])) ++ []) ++ [(a, p.flip)]) =
                    [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) by simp)
              (show [(a, p)] ++ ((([(a, p.flip)] ++ (w1 ++ [(a, p)])) ++ w2) ++ [(a, p.flip)]) =
                    [(a, p)] ++ ((((a, p.flip) :: w1 ++ [(a, p)]) ++ w2) ++ [(a, p.flip)]) by simp)
          (.tens (.id [(a, p)])
            (.tens (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)]))) s2) (.id [(a, p.flip)])))) := by
      have ha : PivEq
          (.tens (.rew (show ([(a, p.flip)] ++ ([] ++ [(a, p)])) ++ [] = [(a, p.flip), (a, p)] by simp)
                       (show ([(a, p.flip)] ++ (w1 ++ [(a, p)])) ++ w2 = ((a, p.flip) :: w1 ++ [(a, p)]) ++ w2 by simp)
            (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)]))) s2)) (.id [(a, p.flip)]))
          (.rew (show ((([(a, p.flip)] ++ ([] ++ [(a, p)])) ++ []) ++ [(a, p.flip)]) = [(a, p.flip), (a, p)] ++ [(a, p.flip)] by simp)
                (show ((([(a, p.flip)] ++ (w1 ++ [(a, p)])) ++ w2) ++ [(a, p.flip)]) = (((a, p.flip) :: w1 ++ [(a, p)]) ++ w2) ++ [(a, p.flip)] by simp)
            (.tens (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)]))) s2) (.id [(a, p.flip)]))) := by
        refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)
      refine .trans (.tens_congr (.symm (.rew_rfl _)) ha) (.rew_tens _ _ _ _ _ _)
    have hR : PivEq
        (.tens (.id [(a, p), (a, p.flip)]) top_rest)
        (.rew (by simp) (by simp [List.append_assoc])
          (.tens (.id [(a, p), (a, p.flip)])
            (.tens s1 (.tens (.id [(a, p)]) (.tens s2 (.id [(a, p.flip)])))))) := by
      refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _)
    refine .trans (.rew_congr _ _ hL) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ hreassoc) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    exact .symm (.trans (.rew_congr _ _ hR) (.rew_rew _ _ _ _ _))
  refine .trans (.comp_congr (.refl _) hfactor) ?_
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  have hcomm : PivEq
      (.comp
        (.rew (show [(a, p), (a, p.flip)] ++ (w1 ++ [(a, p)] ++ w2 ++ [(a, p.flip)]) =
                (a, p.flip.flip) :: (((a, p.flip) :: w1 ++ [(a, p)]) ++ w2) ++ [(a, p.flip)] by
                  simp [flip_flip, List.append_assoc])
              (show [] ++ (w1 ++ [(a, p)] ++ w2 ++ [(a, p.flip)]) =
                w1 ++ ((a, p.flip.flip) :: w2 ++ [(a, p.flip)]) by
                  simp [flip_flip, List.append_assoc])
          (.tens (.cap (a, p)) (.id (w1 ++ [(a, p)] ++ w2 ++ [(a, p.flip)]))))
        (.rew (show [(a, p), (a, p.flip)] ++ [(a, p), (a, p.flip)] =
                [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) from rfl)
              (show [(a, p), (a, p.flip)] ++ (w1 ++ [(a, p)] ++ w2 ++ [(a, p.flip)]) =
                (a, p.flip.flip) :: (((a, p.flip) :: w1 ++ [(a, p)]) ++ w2) ++ [(a, p.flip)] by
                  simp [flip_flip, List.append_assoc])
          (.tens (.id [(a, p), (a, p.flip)]) top_rest)))
      (.comp
        (.rew (show [(a, p), (a, p.flip)] = [dualWire (a, p.flip), (a, p.flip)] by simp [dualWire, flip_flip])
              (show w1 ++ [(a, p)] ++ w2 ++ [(a, p.flip)] = w1 ++ ((a, p.flip.flip) :: w2 ++ [(a, p.flip)]) by
                simp [flip_flip, List.append_assoc])
          top_rest)
        (.rew (show [(a, p), (a, p.flip)] ++ [(a, p), (a, p.flip)] =
                [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) from rfl)
              (show [] ++ [(a, p), (a, p.flip)] = [dualWire (a, p.flip), (a, p.flip)] by
                simp [dualWire, flip_flip])
          (.tens (.cap (a, p)) (.id [(a, p), (a, p.flip)])))) := by
    refine .trans (.rew_comp _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.interchange (.cap (a, p)) (.id [(a, p), (a, p.flip)]) (.id _) top_rest)) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (.comp_id _) (.id_comp _))) ?_
    refine .trans (.rew_congr _ _ (piv_tens_split_l (.cap (a, p)) top_rest)) ?_
    refine .trans (.symm (.rew_comp _ (show [] ++ [(a, p), (a, p.flip)] = [dualWire (a, p.flip), (a, p.flip)] by
      simp [dualWire, flip_flip]) _ _ _)) ?_
    refine .comp_congr ?_ (.refl _)
    exact .trans (.rew_congr _ _ (piv_rew_symm (.tens_unit_left top_rest))) (.rew_rew _ _ _ _ _)
  refine .trans (.comp_congr hcomm (.refl _)) ?_
  refine .trans (.comp_assoc _ _ _) ?_
  refine .trans (.comp_congr (.refl _) (piv_cup_cup_cap_left a p)) ?_
  refine .symm (.trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl s1)) (archTerm_flip_flip a p s2))) ?_)
  refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
  refine .trans (.rew_rew _ _ _ _ _) ?_
  simp only [top_rest]
  have hfin : PivEq
      (.tens s1 (.comp
        (.rew (show [(a, p)] ++ ([] ++ [(a, p.flip)]) = [dualWire (a, p.flip), (a, p.flip)] by
                simp [dualWire, flip_flip])
              (show [(a, p)] ++ (w2 ++ [(a, p.flip)]) = (a, p) :: w2 ++ [(a, p.flip)] from rfl)
          (.tens (.id [(a, p)]) (.tens s2 (.id [(a, p.flip)]))))
        (.cup (a, p.flip))))
      (.comp
        (.tens s1 (.rew (show [(a, p)] ++ ([] ++ [(a, p.flip)]) = [dualWire (a, p.flip), (a, p.flip)] by
                  simp [dualWire, flip_flip])
                (show [(a, p)] ++ (w2 ++ [(a, p.flip)]) = (a, p) :: w2 ++ [(a, p.flip)] from rfl)
            (.tens (.id [(a, p)]) (.tens s2 (.id [(a, p.flip)])))))
        (.tens (.id []) (.cup (a, p.flip)))) :=
    .symm (.trans (.interchange s1 (.id []) _ (.cup (a, p.flip))) (.tens_congr (.comp_id s1) (.refl _)))
  refine .trans (.rew_congr _ _ hfin) ?_
  refine .trans (.symm (.rew_comp (List.nil_append []) (List.nil_append _) _ _ _)) ?_
  refine .trans (.comp_congr (.refl _) (.tens_unit_left (.cup (a, p.flip)))) ?_
  refine .comp_congr ?_ (.refl _)
  refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl s1)) (.refl _))) ?_
  refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
  exact .trans (.rew_rew _ _ _ _ _) (.symm (.rew_rew _ _ _ _ _))

private theorem piv_cap_arch_nested_right {O : Type} {S : BoxSig O} (a : O) (p : Pol)
    {wp win : List (O × Pol)} (sp : PivTerm O S [] wp) (sin : PivTerm O S [] win) :
    PivEq
      (.comp
        (.rew (show ((a, p) :: wp ++ (a, p.flip) :: win) ++ [(a, p), (a, p.flip)] =
                (a, p.flip.flip) :: (wp ++ ((a, p.flip) :: win ++ [(a, p)])) ++ [(a, p.flip)] by
                  simp [flip_flip, List.append_assoc])
              (show ((a, p) :: wp ++ (a, p.flip) :: win) ++ [] =
                ((a, p.flip.flip) :: wp ++ [(a, p.flip)]) ++ win by
                  simp [flip_flip, List.append_assoc])
          (.tens (.id ((a, p) :: wp ++ (a, p.flip) :: win)) (.cap (a, p))))
        (archTerm a p.flip (.rew (List.nil_append []) rfl (.tens sp (archTerm a p sin)))))
      (.rew (List.nil_append []) rfl (.tens (archTerm a p.flip sp) sin)) := by
  let top_left : PivTerm O S [(a, p), (a, p.flip)] ((a, p) :: wp ++ (a, p.flip) :: win) :=
    .rew (show ([(a, p)] ++ ([] ++ [(a, p.flip)])) ++ [] = [(a, p), (a, p.flip)] from rfl)
         (show ([(a, p)] ++ (wp ++ [(a, p.flip)])) ++ win = (a, p) :: wp ++ (a, p.flip) :: win by
           simp [List.append_assoc])
      (.tens (.tens (.id [(a, p)]) (.tens sp (.id [(a, p.flip)]))) sin)
  have hfactor : PivEq
      (archTerm a p.flip (.rew (List.nil_append []) rfl (.tens sp (archTerm a p sin))))
      (.comp
        (.rew (show [(a, p), (a, p.flip)] ++ [(a, p), (a, p.flip)] =
                [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) from rfl)
              (show ((a, p) :: wp ++ (a, p.flip) :: win) ++ [(a, p), (a, p.flip)] =
                (a, p.flip.flip) :: (wp ++ ((a, p.flip) :: win ++ [(a, p)])) ++ [(a, p.flip)] by
                  simp [flip_flip, List.append_assoc])
          (.tens top_left (.id [(a, p), (a, p.flip)])))
        (.comp
          (.rew (show [(a, p)] ++ ([] ++ [(a, p.flip)]) = [dualWire (a, p.flip), (a, p.flip)] by
                  simp [dualWire, flip_flip])
                rfl
            (.tens (.id [(a, p)]) (.tens (.cup (a, p)) (.id [(a, p.flip)]))))
          (.cup (a, p.flip)))) := by
    have h_inner_tens : PivEq
        (.rew (List.nil_append []) rfl (.tens sp (archTerm a p sin)))
        (.comp
          (.rew (show [] ++ ([(a, p.flip)] ++ ([] ++ [(a, p)])) = [dualWire (a, p), (a, p)] from rfl)
                (show wp ++ ([(a, p.flip)] ++ (win ++ [(a, p)])) = wp ++ ((a, p.flip) :: win ++ [(a, p)]) from rfl)
            (.tens sp (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)])))))
          (.cup (a, p))) := by
      simp only [archTerm]
      have ha : PivEq
          (.tens sp (.comp (.rew (show [(a, p.flip)] ++ ([] ++ [(a, p)]) = [dualWire (a, p), (a, p)] from rfl) rfl
            (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)])))) (.cup (a, p))))
          (.comp
            (.tens sp (.rew (show [(a, p.flip)] ++ ([] ++ [(a, p)]) = [dualWire (a, p), (a, p)] from rfl) rfl
              (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)])))))
            (.tens (.id []) (.cup (a, p)))) :=
        .symm (.trans (.interchange sp (.id []) _ (.cup (a, p))) (.tens_congr (.comp_id sp) (.refl _)))
      refine .trans (.rew_congr _ _ ha) ?_
      refine .trans (.symm (.rew_comp (List.nil_append []) (List.nil_append _) rfl _ _)) ?_
      refine .trans (.comp_congr (.refl _) (.tens_unit_left (.cup (a, p)))) ?_
      refine .comp_congr ?_ (.refl _)
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl sp)) (.refl _))) ?_
      exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
    refine .trans (archTerm_congr a p.flip h_inner_tens) ?_
    refine .trans (archTerm_flip_flip a p _) ?_
    refine .trans (.symm (.rew_comp rfl rfl _ _ _)) ?_
    refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
    have hsplit_inner : PivEq
        (.tens (.id [(a, p)]) (.tens (.comp
          (.rew (show [] ++ ([(a, p.flip)] ++ ([] ++ [(a, p)])) = [dualWire (a, p), (a, p)] from rfl)
                (show wp ++ ([(a, p.flip)] ++ (win ++ [(a, p)])) = wp ++ ((a, p.flip) :: win ++ [(a, p)]) from rfl)
            (.tens sp (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)])))))
          (.cup (a, p))) (.id [(a, p.flip)])))
        (.comp
          (.tens (.id [(a, p)]) (.tens
            (.rew (show [] ++ ([(a, p.flip)] ++ ([] ++ [(a, p)])) = [dualWire (a, p), (a, p)] from rfl)
                  (show wp ++ ([(a, p.flip)] ++ (win ++ [(a, p)])) = wp ++ ((a, p.flip) :: win ++ [(a, p)]) from rfl)
              (.tens sp (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)]))))) (.id [(a, p.flip)])))
          (.tens (.id [(a, p)]) (.tens (.cup (a, p)) (.id [(a, p.flip)])))) :=
      .symm (.trans (.interchange (.id [(a, p)]) (.id [(a, p)]) _ _)
        (.tens_congr (.id_comp _) (.trans (.interchange _ (.cup (a, p)) (.id [(a, p.flip)]) (.id [(a, p.flip)]))
          (.tens_congr (.refl _) (.id_comp _)))))
    refine .trans (.comp_congr (.rew_congr _ _ hsplit_inner) (.refl _)) ?_
    refine .trans (.comp_congr (.symm (.rew_comp _ rfl _ _ _)) (.refl _)) ?_
    refine .trans (.comp_assoc _ _ _) ?_
    refine .comp_congr ?_ (.refl _)
    have hreassoc : PivEq
        (.tens (.id [(a, p)])
          (.tens (.tens sp (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)])))) (.id [(a, p.flip)])))
        (.rew (by simp) (by simp [List.append_assoc])
          (.tens (.tens (.tens (.id [(a, p)]) (.tens sp (.id [(a, p.flip)]))) sin)
            (.id [(a, p), (a, p.flip)]))) := by
      have r1 : PivEq
          (.tens (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)]))) (.id [(a, p.flip)]))
          (.rew (by simp) (by simp [List.append_assoc])
            (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p), (a, p.flip)])))) := by
        refine .trans (piv_tens_assoc_inv (.id [(a, p.flip)]) (.tens sin (.id [(a, p)])) (.id [(a, p.flip)])) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (piv_tens_assoc_inv sin (.id [(a, p)]) (.id [(a, p.flip)])))) ?_
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        exact .rew_congr _ _ (.tens_congr (.refl _) (.tens_congr (.refl _) (.tens_id [(a, p)] [(a, p.flip)])))
      have r2 : PivEq
          (.tens (.tens sp (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)])))) (.id [(a, p.flip)]))
          (.rew (by simp) (by simp [List.append_assoc])
            (.tens (.tens (.tens sp (.id [(a, p.flip)])) sin) (.id [(a, p), (a, p.flip)]))) := by
        refine .trans (piv_tens_assoc_inv sp _ (.id [(a, p.flip)])) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) r1)) ?_
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.symm (.tens_assoc sp (.id [(a, p.flip)]) (.tens sin (.id [(a, p), (a, p.flip)]))))) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.tens sp (.id [(a, p.flip)])) sin (.id [(a, p), (a, p.flip)])))) ?_
        exact .rew_rew _ _ _ _ _
      refine .trans (.tens_congr (.symm (.rew_rfl _)) r2) ?_
      refine .trans (.rew_tens _ _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id [(a, p)]) (.tens (.tens sp (.id [(a, p.flip)])) sin) (.id [(a, p), (a, p.flip)])))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.tens_assoc (.id [(a, p)]) (.tens sp (.id [(a, p.flip)])) sin)) (.symm (.rew_rfl _)))) ?_
      exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
    have hL : PivEq
        (.tens (.id [(a, p)])
          (.tens (.rew (show [] ++ ([(a, p.flip)] ++ ([] ++ [(a, p)])) = [(a, p.flip), (a, p)] by simp)
                       (show wp ++ ([(a, p.flip)] ++ (win ++ [(a, p)])) = wp ++ ((a, p.flip) :: win ++ [(a, p)]) by simp)
            (.tens sp (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)]))))) (.id [(a, p.flip)])))
        (.rew (show [(a, p)] ++ (([] ++ ([(a, p.flip)] ++ ([] ++ [(a, p)]))) ++ [(a, p.flip)]) =
                    [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) by simp)
              (show [(a, p)] ++ ((wp ++ ([(a, p.flip)] ++ (win ++ [(a, p)]))) ++ [(a, p.flip)]) =
                    [(a, p)] ++ ((wp ++ ((a, p.flip) :: win ++ [(a, p)])) ++ [(a, p.flip)]) by simp)
          (.tens (.id [(a, p)])
            (.tens (.tens sp (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)])))) (.id [(a, p.flip)])))) := by
      have ha : PivEq
          (.tens (.rew (show [] ++ ([(a, p.flip)] ++ ([] ++ [(a, p)])) = [(a, p.flip), (a, p)] by simp)
                       (show wp ++ ([(a, p.flip)] ++ (win ++ [(a, p)])) = wp ++ ((a, p.flip) :: win ++ [(a, p)]) by simp)
            (.tens sp (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)]))))) (.id [(a, p.flip)]))
          (.rew (show ([] ++ ([(a, p.flip)] ++ ([] ++ [(a, p)]))) ++ [(a, p.flip)] = [(a, p.flip), (a, p)] ++ [(a, p.flip)] by simp)
                (show (wp ++ ([(a, p.flip)] ++ (win ++ [(a, p)]))) ++ [(a, p.flip)] = (wp ++ ((a, p.flip) :: win ++ [(a, p)])) ++ [(a, p.flip)] by simp)
            (.tens (.tens sp (.tens (.id [(a, p.flip)]) (.tens sin (.id [(a, p)])))) (.id [(a, p.flip)]))) := by
        refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)
      refine .trans (.tens_congr (.symm (.rew_rfl _)) ha) (.rew_tens _ _ _ _ _ _)
    have hR : PivEq
        (.tens top_left (.id [(a, p), (a, p.flip)]))
        (.rew (by simp) (by simp [List.append_assoc])
          (.tens (.tens (.tens (.id [(a, p)]) (.tens sp (.id [(a, p.flip)]))) sin)
            (.id [(a, p), (a, p.flip)]))) := by
      refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)
    refine .trans (.rew_congr _ _ hL) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ hreassoc) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    exact .symm (.trans (.rew_congr _ _ hR) (.rew_rew _ _ _ _ _))
  refine .trans (.comp_congr (.refl _) hfactor) ?_
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  have hcomm : PivEq
      (.comp
        (.rew (show ((a, p) :: wp ++ (a, p.flip) :: win) ++ [(a, p), (a, p.flip)] =
                (a, p.flip.flip) :: (wp ++ ((a, p.flip) :: win ++ [(a, p)])) ++ [(a, p.flip)] by
                  simp [flip_flip, List.append_assoc])
              (show ((a, p) :: wp ++ (a, p.flip) :: win) ++ [] =
                ((a, p.flip.flip) :: wp ++ [(a, p.flip)]) ++ win by
                  simp [flip_flip, List.append_assoc])
          (.tens (.id ((a, p) :: wp ++ (a, p.flip) :: win)) (.cap (a, p))))
        (.rew (show [(a, p), (a, p.flip)] ++ [(a, p), (a, p.flip)] =
                [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) from rfl)
              (show ((a, p) :: wp ++ (a, p.flip) :: win) ++ [(a, p), (a, p.flip)] =
                (a, p.flip.flip) :: (wp ++ ((a, p.flip) :: win ++ [(a, p)])) ++ [(a, p.flip)] by
                  simp [flip_flip, List.append_assoc])
          (.tens top_left (.id [(a, p), (a, p.flip)]))))
      (.comp
        (.rew (show [(a, p), (a, p.flip)] = [dualWire (a, p.flip), (a, p.flip)] by simp [dualWire, flip_flip])
              (show (a, p) :: wp ++ (a, p.flip) :: win = ((a, p.flip.flip) :: wp ++ [(a, p.flip)]) ++ win by
                simp [flip_flip, List.append_assoc])
          top_left)
        (.rew (show [(a, p), (a, p.flip)] ++ [(a, p), (a, p.flip)] =
                [(a, p)] ++ ([(a, p.flip), (a, p)] ++ [(a, p.flip)]) from rfl)
              (show [(a, p), (a, p.flip)] ++ [] = [dualWire (a, p.flip), (a, p.flip)] by
                simp [dualWire, flip_flip])
          (.tens (.id [(a, p), (a, p.flip)]) (.cap (a, p))))) := by
    refine .trans (.rew_comp _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.interchange (.id _) top_left (.cap (a, p)) (.id [(a, p), (a, p.flip)]))) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (.id_comp _) (.comp_id _))) ?_
    refine .trans (.rew_congr _ _ (piv_tens_split_r top_left (.cap (a, p)))) ?_
    refine .trans (.symm (.rew_comp _ (show [(a, p), (a, p.flip)] ++ [] = [dualWire (a, p.flip), (a, p.flip)] by
      simp [dualWire, flip_flip]) _ _ _)) ?_
    refine .comp_congr ?_ (.refl _)
    exact .trans (.rew_congr _ _ (piv_rew_symm (.tens_unit_right top_left))) (.rew_rew _ _ _ _ _)
  refine .trans (.comp_congr hcomm (.refl _)) ?_
  refine .trans (.comp_assoc _ _ _) ?_
  refine .trans (.comp_congr (.refl _) (piv_cup_cup_cap_right a p)) ?_
  refine .symm (.trans (.rew_congr _ _ (.tens_congr (archTerm_flip_flip a p sp) (.symm (.rew_rfl sin)))) ?_)
  refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
  refine .trans (.rew_rew _ _ _ _ _) ?_
  simp only [top_left]
  have hfin : PivEq
      (.tens (.comp
        (.rew (show [(a, p)] ++ ([] ++ [(a, p.flip)]) = [dualWire (a, p.flip), (a, p.flip)] by
                simp [dualWire, flip_flip])
              (show [(a, p)] ++ (wp ++ [(a, p.flip)]) = (a, p) :: wp ++ [(a, p.flip)] from rfl)
          (.tens (.id [(a, p)]) (.tens sp (.id [(a, p.flip)]))))
        (.cup (a, p.flip))) sin)
      (.comp
        (.tens (.rew (show [(a, p)] ++ ([] ++ [(a, p.flip)]) = [dualWire (a, p.flip), (a, p.flip)] by
                  simp [dualWire, flip_flip])
                (show [(a, p)] ++ (wp ++ [(a, p.flip)]) = (a, p) :: wp ++ [(a, p.flip)] from rfl)
            (.tens (.id [(a, p)]) (.tens sp (.id [(a, p.flip)])))) sin)
        (.tens (.cup (a, p.flip)) (.id []))) :=
    .symm (.trans (.interchange _ (.cup (a, p.flip)) sin (.id [])) (.tens_congr (.refl _) (.comp_id sin)))
  refine .trans (.rew_congr _ _ hfin) ?_
  refine .trans (.symm (.rew_comp (List.nil_append []) (List.append_nil _) _ _ _)) ?_
  refine .trans (.comp_congr (.refl _) (.tens_unit_right (.cup (a, p.flip)))) ?_
  refine .comp_congr ?_ (.refl _)
  refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl sin)))) ?_
  refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
  exact .trans (.rew_rew _ _ _ _ _) (.symm (.rew_rew _ _ _ _ _))

private theorem piv_cap_arch_adjacent {O : Type} {S : BoxSig O} (a : O) (p : Pol)
    {w1 w2 : List (O × Pol)} (s1 : PivTerm O S [] w1) (s2 : PivTerm O S [] w2) :
    PivEq
      (.comp
        (.rew (show ((a, p.flip) :: w1) ++ ([(a, p), (a, p.flip)] ++ (w2 ++ [(a, p)])) =
                ((a, p.flip) :: w1 ++ [(a, p)]) ++ ((a, p.flip) :: w2 ++ [(a, p)]) by
                  simp [List.append_assoc])
              (show ((a, p.flip) :: w1) ++ ([] ++ (w2 ++ [(a, p)])) =
                (a, p.flip) :: (w1 ++ w2) ++ [(a, p)] by
                  simp [List.append_assoc])
          (.tens (.id ((a, p.flip) :: w1)) (.tens (.cap (a, p)) (.id (w2 ++ [(a, p)])))))
        (.rew (List.nil_append []) rfl (.tens (archTerm a p s1) (archTerm a p s2))))
      (archTerm a p (.rew (List.nil_append []) rfl (.tens s1 s2))) := by
  let L_op : PivTerm O S [(a, p.flip)] ((a, p.flip) :: w1) :=
    .rew (show [(a, p.flip)] ++ [] = [(a, p.flip)] from rfl)
         (show [(a, p.flip)] ++ w1 = (a, p.flip) :: w1 from rfl)
      (.tens (.id [(a, p.flip)]) s1)
  let R_op : PivTerm O S [(a, p)] (w2 ++ [(a, p)]) :=
    .rew (show [] ++ [(a, p)] = [(a, p)] from rfl) rfl
      (.tens s2 (.id [(a, p)]))
  have hfactor : PivEq
      (.rew (List.nil_append []) rfl (.tens (archTerm a p s1) (archTerm a p s2)))
      (.comp
        (.rew (show [(a, p.flip)] ++ ([(a, p), (a, p.flip)] ++ [(a, p)]) =
                [dualWire (a, p), (a, p)] ++ [dualWire (a, p), (a, p)] from rfl)
              (show ((a, p.flip) :: w1) ++ ([(a, p), (a, p.flip)] ++ (w2 ++ [(a, p)])) =
                ((a, p.flip) :: w1 ++ [(a, p)]) ++ ((a, p.flip) :: w2 ++ [(a, p)]) by
                  simp [List.append_assoc])
          (.tens L_op (.tens (.id [(a, p), (a, p.flip)]) R_op)))
        (.rew (List.nil_append []) rfl (.tens (.cup (a, p)) (.cup (a, p))))) := by
    simp only [archTerm]
    refine .trans (.rew_congr _ _ (.symm (.interchange _ (.cup (a, p)) _ (.cup (a, p))))) ?_
    refine .trans (.symm (.rew_comp (List.nil_append []) rfl rfl _ _)) ?_
    refine .comp_congr ?_ (.refl _)
    have hreassoc : PivEq
        (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)])))
               (.tens (.id [(a, p.flip)]) (.tens s2 (.id [(a, p)]))))
        (.rew (by simp) (by simp [List.append_assoc])
          (.tens (.tens (.id [(a, p.flip)]) s1)
                 (.tens (.id [(a, p), (a, p.flip)]) (.tens s2 (.id [(a, p)]))))) := by
      have r1 : PivEq
          (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)])))
          (.rew (List.append_assoc [(a, p.flip)] [] [(a, p)]) (List.append_assoc [(a, p.flip)] w1 [(a, p)])
            (.tens (.tens (.id [(a, p.flip)]) s1) (.id [(a, p)]))) :=
        .symm (.tens_assoc (.id [(a, p.flip)]) s1 (.id [(a, p)]))
      refine .trans (.tens_congr r1 (.symm (.rew_rfl _))) ?_
      refine .trans (.rew_tens _ _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.tens (.id [(a, p.flip)]) s1) (.id [(a, p)]) _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _))
        (.symm (.tens_assoc (.id [(a, p)]) (.id [(a, p.flip)]) (.tens s2 (.id [(a, p)])))))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      exact .rew_congr _ _ (.tens_congr (.refl _) (.tens_congr (.tens_id [(a, p)] [(a, p.flip)]) (.refl _)))
    have hL : PivEq
        (.tens (.rew (show [(a, p.flip)] ++ ([] ++ [(a, p)]) = [dualWire (a, p), (a, p)] from rfl)
                     (show [(a, p.flip)] ++ (w1 ++ [(a, p)]) = (a, p.flip) :: w1 ++ [(a, p)] from rfl)
                  (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)]))))
               (.rew (show [(a, p.flip)] ++ ([] ++ [(a, p)]) = [dualWire (a, p), (a, p)] from rfl)
                     (show [(a, p.flip)] ++ (w2 ++ [(a, p)]) = (a, p.flip) :: w2 ++ [(a, p)] from rfl)
                  (.tens (.id [(a, p.flip)]) (.tens s2 (.id [(a, p)])))))
        (.rew (show ([(a, p.flip)] ++ ([] ++ [(a, p)])) ++ ([(a, p.flip)] ++ ([] ++ [(a, p)])) =
                  [dualWire (a, p), (a, p)] ++ [dualWire (a, p), (a, p)] from rfl)
              (show ([(a, p.flip)] ++ (w1 ++ [(a, p)])) ++ ([(a, p.flip)] ++ (w2 ++ [(a, p)])) =
                  ((a, p.flip) :: w1 ++ [(a, p)]) ++ ((a, p.flip) :: w2 ++ [(a, p)]) from rfl)
          (.tens (.tens (.id [(a, p.flip)]) (.tens s1 (.id [(a, p)])))
                 (.tens (.id [(a, p.flip)]) (.tens s2 (.id [(a, p)]))))) :=
      .rew_tens _ _ _ _ _ _
    have hR : PivEq
        (.tens L_op (.tens (.id [(a, p), (a, p.flip)]) R_op))
        (.rew (by simp) (by simp)
          (.tens (.tens (.id [(a, p.flip)]) s1)
                 (.tens (.id [(a, p), (a, p.flip)]) (.tens s2 (.id [(a, p)]))))) := by
      have ha : PivEq (.tens (.id [(a, p), (a, p.flip)]) R_op)
          (.rew (by simp) (by simp) (.tens (.id [(a, p), (a, p.flip)]) (.tens s2 (.id [(a, p)])))) := by
        refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _)
      refine .trans (.tens_congr (.refl _) ha) (.rew_tens _ _ _ _ _ _)
    refine .trans (.rew_congr _ _ hL) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ hreassoc) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    exact .symm (.trans (.rew_congr _ _ hR) (.rew_rew _ _ _ _ _))
  refine .trans (.comp_congr (.refl _) hfactor) ?_
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  have hcomm : PivEq
      (.comp
        (.rew (show ((a, p.flip) :: w1) ++ ([(a, p), (a, p.flip)] ++ (w2 ++ [(a, p)])) =
                ((a, p.flip) :: w1 ++ [(a, p)]) ++ ((a, p.flip) :: w2 ++ [(a, p)]) by
                  simp [List.append_assoc])
              (show ((a, p.flip) :: w1) ++ ([] ++ (w2 ++ [(a, p)])) =
                (a, p.flip) :: (w1 ++ w2) ++ [(a, p)] by
                  simp [List.append_assoc])
          (.tens (.id ((a, p.flip) :: w1)) (.tens (.cap (a, p)) (.id (w2 ++ [(a, p)])))))
        (.rew (show [(a, p.flip)] ++ ([(a, p), (a, p.flip)] ++ [(a, p)]) =
                [dualWire (a, p), (a, p)] ++ [dualWire (a, p), (a, p)] from rfl)
              (show ((a, p.flip) :: w1) ++ ([(a, p), (a, p.flip)] ++ (w2 ++ [(a, p)])) =
                ((a, p.flip) :: w1 ++ [(a, p)]) ++ ((a, p.flip) :: w2 ++ [(a, p)]) by
                  simp [List.append_assoc])
          (.tens L_op (.tens (.id [(a, p), (a, p.flip)]) R_op))))
      (.comp
        (.rew (show [(a, p.flip)] ++ ([] ++ [(a, p)]) = [dualWire (a, p), (a, p)] from rfl)
              (show ((a, p.flip) :: w1) ++ ([] ++ (w2 ++ [(a, p)])) = (a, p.flip) :: (w1 ++ w2) ++ [(a, p)] by
                simp [List.append_assoc])
          (.tens L_op (.tens (.id []) R_op)))
        (.rew (show [(a, p.flip)] ++ ([(a, p), (a, p.flip)] ++ [(a, p)]) =
                [dualWire (a, p), (a, p)] ++ [dualWire (a, p), (a, p)] from rfl)
              (show [(a, p.flip)] ++ ([] ++ [(a, p)]) = [dualWire (a, p), (a, p)] from rfl)
          (.tens (.id [(a, p.flip)]) (.tens (.cap (a, p)) (.id [(a, p)]))))) := by
    refine .trans (.rew_comp _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.interchange (.id _) L_op _ _)) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (.id_comp L_op)
      (.trans (.interchange (.cap (a, p)) (.id [(a, p), (a, p.flip)]) (.id _) R_op)
        (.tens_congr (.comp_id _) (.id_comp R_op))))) ?_
    refine .symm (.trans (.rew_comp _ _ _ _ _) ?_)
    refine .rew_congr _ _ ?_
    refine .trans (.interchange L_op (.id [(a, p.flip)]) _ _) ?_
    refine .tens_congr (.comp_id L_op) ?_
    exact .trans (.interchange (.id []) (.cap (a, p)) R_op (.id [(a, p)]))
      (.tens_congr (.id_comp _) (.comp_id R_op))
  refine .trans (.comp_congr hcomm (.refl _)) ?_
  refine .trans (.comp_assoc _ _ _) ?_
  refine .trans (.comp_congr (.refl _) (piv_cup_tens_cup_cap_mid a p)) ?_
  simp only [archTerm]
  refine .comp_congr ?_ (.refl _)
  have hLR : PivEq
      (.tens L_op (.tens (.id []) R_op))
      (.rew (by simp) (by simp [List.append_assoc])
        (.tens (.id [(a, p.flip)]) (.tens (.rew (List.nil_append []) rfl (.tens s1 s2)) (.id [(a, p)])))) := by
    have h1 : PivEq (.tens (.id []) R_op)
        (.rew (List.nil_append [(a, p)]).symm (List.nil_append (w2 ++ [(a, p)])).symm R_op) :=
      piv_rew_symm (.tens_unit_left R_op)
    refine .trans (.tens_congr (.refl _) h1) ?_
    refine .trans (.rew_tens _ _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id [(a, p.flip)]) s1 (.tens s2 (.id [(a, p)])))) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.symm (.tens_assoc s1 s2 (.id [(a, p)]))))) ?_
    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    have hR : PivEq
        (.tens (.id [(a, p.flip)]) (.tens (.rew (List.nil_append []) rfl (.tens s1 s2)) (.id [(a, p)])))
        (.rew (by simp) (by simp)
          (.tens (.id [(a, p.flip)]) (.tens (.tens s1 s2) (.id [(a, p)])))) := by
      have ha : PivEq (.tens (.rew (List.nil_append []) rfl (.tens s1 s2)) (.id [(a, p)]))
          (.rew (by simp) (by simp) (.tens (.tens s1 s2) (.id [(a, p)]))) := by
        refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)
      refine .trans (.tens_congr (.symm (.rew_rfl _)) ha) (.rew_tens _ _ _ _ _ _)
    exact .symm (.trans (.rew_congr _ _ hR) (.rew_rew _ _ _ _ _))
  exact .trans (.rew_congr _ _ hLR) (.rew_rew _ _ _ _ _)

private theorem reifyForest_applyCapAt {O : Type} {S : BoxSig O}
    (f : PlanarForest O) (a : O) (p : Pol) {l r : List (O × Pol)}
    (hb : f.boundary = l ++ [(a, p), (a, p.flip)] ++ r) :
    PivEq (reifyForest (S := S) (applyCapAt l.length f))
      (.rew rfl (applyCapAt_boundary f a p hb).symm
        (.comp
          (.rew (by simp [hb, dualWire, List.append_assoc]) (by simp)
            (.tens (.id l) (.tens (.cap (a, p)) (.id r))))
          (reifyForest f))) := by
  induction f generalizing l r with
  | empty _ => simp [PlanarForest.boundary] at hb
  | arch b q m1 m2 ihm1 ihm2 =>
      cases l with
      | nil =>
          simp only [List.nil_append, PlanarForest.boundary, List.cons_append, List.cons.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨⟨hba, hpq⟩, hrest⟩
          subst b
          have hq : q = p.flip := by rw [← hpq, flip_flip]
          subst hq
          simp only [List.length_nil]
          cases m1 with
          | empty lIn =>
              simp only [PlanarForest.boundary, List.nil_append, List.cons.injEq] at hrest
              rcases hrest with ⟨_, hr⟩
              subst hr
              simp only [applyCapAt]
              refine .trans (reifyForest_addLoops [.mk a p.flip lIn] m2) ?_
              simp only [reifyBag]
              refine .trans (.rew_congr rfl _ (.comp_congr (.refl _) (.comp_id _))) ?_
              refine .trans (.rew_congr rfl _ (.symm (piv_state_scalar_left (reifyLoop (.mk a p.flip lIn)) (reifyForest m2)))) ?_
              simp only [reifyLoop, reifyForest]
              have hcap_f : PivEq
                  (.rew (List.nil_append []) (List.nil_append m2.boundary)
                    (.tens (.comp (.cap (S := S) (a, p.flip.flip))
                      (.rew rfl (show (a, p.flip.flip) :: [] ++ [(a, p.flip)] = [(a, p.flip.flip), dualWire (a, p.flip.flip)] by
                          simp [dualWire, flip_flip])
                        (archTerm a p.flip (reifyBag lIn)))) (reifyForest m2)))
                  (.rew (List.nil_append []) (List.nil_append m2.boundary)
                    (.tens (.comp (.cap (a, p))
                      (.rew rfl (show (a, p.flip.flip) :: [] ++ [(a, p.flip)] = [(a, p), dualWire (a, p)] by
                          simp [dualWire, flip_flip])
                        (archTerm a p.flip (reifyBag lIn)))) (reifyForest m2))) := by
                cases p <;> exact .refl _
              have h1 : PivEq
                  (.tens (.comp (.cap (S := S) (a, p))
                    (.rew rfl (show (a, p.flip.flip) :: [] ++ [(a, p.flip)] = [(a, p), dualWire (a, p)] by
                        simp [dualWire, flip_flip])
                      (archTerm a p.flip (reifyBag lIn))))
                    (reifyForest m2))
                  (.comp (.tens (.cap (a, p)) (.id m2.boundary))
                    (.tens (.rew rfl (show (a, p.flip.flip) :: [] ++ [(a, p.flip)] = [(a, p), dualWire (a, p)] by
                        simp [dualWire, flip_flip])
                      (archTerm a p.flip (reifyBag lIn))) (reifyForest m2))) :=
                .symm (piv_apply_left_tens (.cap (a, p)) _ (reifyForest m2))
              have h2 : PivEq
                  (.tens (.rew rfl (show (a, p.flip.flip) :: [] ++ [(a, p.flip)] = [(a, p), dualWire (a, p)] by
                      simp [dualWire, flip_flip])
                    (archTerm (S := S) a p.flip (reifyBag lIn))) (reifyForest m2))
                  (.rew (by simp) (by simp [dualWire, flip_flip])
                    (.tens (archTerm a p.flip (reifyBag lIn)) (reifyForest m2))) := by
                refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)
              refine .rew_congr rfl _ ?_
              refine .trans hcap_f ?_
              refine .trans (.rew_congr _ _ h1) ?_
              refine .trans (.rew_congr _ _ (.comp_congr (.refl _) h2)) ?_
              refine .trans (.symm (.rew_comp (List.nil_append [])
                (show [(a, p), dualWire (a, p)] ++ m2.boundary =
                  (PlanarForest.arch a p.flip (.empty lIn) m2).boundary by
                    simp [PlanarForest.boundary, dualWire, flip_flip]) _ _ _)) ?_
              refine .trans (.comp_congr (.refl _) (.rew_rew _ _ _ _ _)) ?_
              refine .comp_congr ?_ (.refl _)
              have hu := PivEq.tens_unit_left (.tens (.cap (a, p)) (.id m2.boundary) : PivTerm O S _ _)
              exact .symm (.trans (.rew_congr _ _ (piv_rew_symm hu)) (.rew_rew _ _ _ _ _))
          | arch c r1 m1a m1b =>
              simp only [PlanarForest.boundary, List.cons_append, List.cons.injEq, Prod.mk.injEq] at hrest
              rcases hrest with ⟨⟨hc_eq, hr1⟩, hrest2⟩
              subst c
              have hr1' : r1 = p := flip_inj hr1
              subst r1; subst hrest2
              simp only [applyCapAt]
              refine .trans (reifyForest_append m1a (.arch a p.flip m1b m2)) ?_
              simp only [reifyForest]
              have hreassoc : PivEq
                  (.rew (List.nil_append []) (append_boundary m1a (.arch a p.flip m1b m2)).symm
                    (.tens (reifyForest (S := S) m1a)
                      (.rew (List.nil_append [])
                        (show ((a, p.flip.flip) :: m1b.boundary ++ [(a, p.flip)]) ++ m2.boundary =
                          (PlanarForest.arch a p.flip m1b m2).boundary by
                            simp [PlanarForest.boundary, List.append_assoc])
                        (.tens (archTerm a p.flip (reifyForest m1b)) (reifyForest m2)))))
                  (.rew (List.nil_append [])
                    (show (m1a.boundary ++ ((a, p.flip.flip) :: m1b.boundary ++ [(a, p.flip)])) ++ m2.boundary =
                      (m1a.append (.arch a p.flip m1b m2)).boundary by
                        simp [append_boundary, PlanarForest.boundary, List.append_assoc])
                    (.tens (.rew (List.nil_append []) rfl (.tens (reifyForest m1a) (archTerm a p.flip (reifyForest m1b))))
                      (reifyForest m2))) := by
                refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
                refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
                refine .trans (.rew_rew _ _ _ _ _) ?_
                refine .trans (.rew_congr _ _ (.symm (.tens_assoc (reifyForest m1a) (archTerm a p.flip (reifyForest m1b)) (reifyForest m2)))) ?_
                refine .trans (.rew_rew _ _ _ _ _) ?_
                refine .symm (.trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_)
                exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
              refine .trans hreassoc ?_
              have hsn := piv_cap_arch_nested_left (S := S) a p (reifyForest m1a) (reifyForest m1b)
              refine .trans (.rew_congr _ _ (.tens_congr (.symm hsn) (.refl _))) ?_
              refine .trans (.rew_congr _ _ (.symm (piv_apply_left_tens _ _ (reifyForest m2)))) ?_
              refine .trans (.symm (.rew_comp (List.nil_append [])
                (show ((a, p.flip.flip) :: (((a, p.flip) :: m1a.boundary ++ [(a, p)]) ++ m1b.boundary) ++ [(a, p.flip)]) ++ m2.boundary =
                  (PlanarForest.arch a p.flip (.arch a p m1a m1b) m2).boundary by
                    simp [PlanarForest.boundary, List.append_assoc]) _ _ _)) ?_
              have harch_m1 : PivEq
                  (archTerm (S := S) a p.flip (.rew (List.nil_append []) rfl (.tens (archTerm a p (reifyForest m1a)) (reifyForest m1b))))
                  (.rew rfl (by simp [PlanarForest.boundary, flip_flip, List.append_assoc])
                    (archTerm a p.flip (reifyForest (.arch a p m1a m1b)))) := by
                have h1 : PivEq (reifyForest (S := S) (.arch a p m1a m1b))
                    (.rew rfl (by simp [PlanarForest.boundary, List.append_assoc])
                      (.rew (List.nil_append []) rfl (.tens (archTerm a p (reifyForest m1a)) (reifyForest m1b)))) := by
                  simp only [reifyForest]; exact .symm (.rew_rew _ _ _ _ _)
                exact piv_rew_symm (.symm (.trans (archTerm_congr a p.flip h1) (archTerm_rew a p.flip _ _)))
              refine .trans (.comp_congr (.refl _) (.trans (.rew_congr _ _ (.tens_congr harch_m1 (.symm (.rew_rfl _))))
                (.trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)))) ?_
              refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) (.trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) (.comp_congr ?_ (.refl _))))
              have hop1 := PivEq.tens_unit_left
                (.tens (.cap (a, p)) (.id (m1a.boundary ++ (a, p) :: m1b.boundary ++ (a, p.flip) :: m2.boundary)) : PivTerm O S _ _)
              refine .trans (.rew_congr _ _ (piv_rew_symm hop1)) ?_
              refine .trans (.rew_rew _ _ _ _ _) ?_
              refine .symm (.trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_)
              refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
              refine .trans (.rew_rew _ _ _ _ _) ?_
              have hsp : PivEq
                  (.tens (.cap (S := S) (a, p)) (.id ((m1a.boundary ++ [(a, p)] ++ m1b.boundary ++ [(a, p.flip)]) ++ m2.boundary)))
                  (.rew (List.append_assoc _ _ _) (List.append_assoc _ _ _)
                    (.tens (.tens (.cap (a, p)) (.id (m1a.boundary ++ [(a, p)] ++ m1b.boundary ++ [(a, p.flip)]))) (.id m2.boundary))) := by
                refine .trans (.tens_congr (.refl _) (.symm (.tens_id _ m2.boundary))) ?_
                exact .symm (.tens_assoc (.cap (a, p)) _ (.id m2.boundary))
              have hsp_gen : ∀ (w : List (O × Pol))
                  (hw : w = (m1a.boundary ++ [(a, p)] ++ m1b.boundary ++ [(a, p.flip)]) ++ m2.boundary),
                  PivEq
                    (.rew (show [(a, p), dualWire (a, p)] ++ w =
                                (PlanarForest.arch a p.flip (.arch a p m1a m1b) m2).boundary by
                            simp [hw, PlanarForest.boundary, dualWire, flip_flip, List.append_assoc])
                          (show [] ++ w = (m1a.append (.arch a p.flip m1b m2)).boundary by
                            simp [hw, append_boundary, PlanarForest.boundary, flip_flip, List.append_assoc])
                      (.tens (.cap (S := S) (a, p)) (.id w)))
                    (.rew (show ([(a, p), dualWire (a, p)] ++ (m1a.boundary ++ [(a, p)] ++ m1b.boundary ++ [(a, p.flip)])) ++ m2.boundary =
                                (PlanarForest.arch a p.flip (.arch a p m1a m1b) m2).boundary by
                            simp [PlanarForest.boundary, dualWire, flip_flip, List.append_assoc])
                          (show ([] ++ (m1a.boundary ++ [(a, p)] ++ m1b.boundary ++ [(a, p.flip)])) ++ m2.boundary =
                                (m1a.append (.arch a p.flip m1b m2)).boundary by
                            simp [append_boundary, PlanarForest.boundary, flip_flip, List.append_assoc])
                      (.tens (.tens (.cap (a, p)) (.id (m1a.boundary ++ [(a, p)] ++ m1b.boundary ++ [(a, p.flip)]))) (.id m2.boundary))) := by
                intro w hw; subst hw
                exact .trans (.rew_congr _ _ hsp) (.rew_rew _ _ _ _ _)
              exact .symm (hsp_gen (m1a.boundary ++ (a, p) :: m1b.boundary ++ (a, p.flip) :: m2.boundary) (by simp [List.append_assoc]))
      | cons hd tl =>
          simp only [PlanarForest.boundary, List.cons_append, List.cons.injEq] at hb
          rcases hb with ⟨rfl, hrest⟩
          simp only [List.length_cons]
          by_cases h1 : tl.length + 1 < m1.boundary.length
          · have hcap : applyCapAt (tl.length + 1) (.arch b q m1 m2) = .arch b q (applyCapAt tl.length m1) m2 := by
              rw [applyCapAt_succ, if_pos h1]
            refine .trans (reifyForest_eq hcap) ?_
            have hsplit : ∃ r1, m1.boundary = tl ++ [(a, p), (a, p.flip)] ++ r1 ∧
                r = r1 ++ (b, q) :: m2.boundary := by
              have hrest' : m1.boundary ++ ((b, q) :: m2.boundary) = (tl ++ [(a, p), (a, p.flip)]) ++ r := by
                simpa [List.append_assoc] using hrest
              rcases List.append_eq_append_iff.mp hrest' with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
              · have hs0 : s = [] := by
                  have hlen := congrArg List.length hs1
                  simp at hlen
                  exact List.eq_nil_of_length_eq_zero (by omega)
                subst hs0
                exact ⟨[], by simpa [List.append_assoc] using hs1.symm, by simpa using hs2.symm⟩
              · exact ⟨s, by simpa [List.append_assoc] using hs1, hs2⟩
            rcases hsplit with ⟨r1, hm1, hr⟩
            subst hr
            have hm1' := applyCapAt_boundary m1 a p hm1
            have hstep := ihm1 hm1
            have hstep' : PivEq (reifyForest (S := S) (applyCapAt tl.length m1))
                (.rew rfl (show (applyCapAt tl.length m1).boundary = tl ++ [] ++ r1 by simpa using hm1').symm
                  (.comp (.rew (show tl ++ ([(a, p), dualWire (a, p)] ++ r1) = m1.boundary by simp [hm1, dualWire, List.append_assoc])
                               (show tl ++ ([] ++ r1) = tl ++ [] ++ r1 by simp)
                    (.tens (.id tl) (.tens (.cap (a, p)) (.id r1)))) (reifyForest m1))) := by
              refine .trans hstep ?_
              refine .trans (.symm (.rew_comp rfl rfl _ _ _)) ?_
              refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
              refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
              exact .comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)
            refine .trans (.rew_congr rfl _ (piv_step_inside_arch b q m1 (applyCapAt tl.length m1) m2 (.cap (a, p))
              (by simpa [dualWire] using hm1) (by simpa using hm1') hstep')) ?_
            refine .trans (.rew_rew _ _ _ _ _) ?_
            refine .trans (.symm (.rew_comp rfl rfl _ _ _)) ?_
            refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
            refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
            exact .comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)
          · by_cases h2 : tl.length + 1 = m1.boundary.length
            · cases hp : m1.peelLast with
              | none =>
                  obtain ⟨l0, rfl⟩ := (peelLast_eq_none_iff m1).mp hp
                  simp [PlanarForest.boundary] at h2
              | some val =>
                  rcases val with ⟨pref, c, rc, inner, tl0⟩
                  have hcap : applyCapAt (tl.length + 1) (.arch b q m1 m2) =
                      .arch b q (pref.addLoops tl0) (inner.append m2) := by
                    rw [applyCapAt_succ, if_neg h1, if_pos h2, hp]
                  refine .trans (reifyForest_eq hcap) ?_
                  have hm1_eq := peelLast_spec m1 hp
                  subst hm1_eq
                  simp only [append_boundary, PlanarForest.boundary, List.append_assoc,
                    List.cons_append, List.nil_append] at hrest h2
                  have hlen_pref : (pref.boundary ++ (c, rc.flip) :: inner.boundary).length = tl.length := by
                    simp at h2 ⊢; omega
                  have hrest' : (pref.boundary ++ (c, rc.flip) :: inner.boundary) ++ (c, rc) :: (b, q) :: m2.boundary =
                      tl ++ (a, p) :: (a, p.flip) :: r := by
                    simpa [List.append_assoc] using hrest
                  have hinj := List.append_inj hrest' hlen_pref
                  rcases hinj with ⟨htl, htail⟩
                  simp only [List.cons.injEq] at htail
                  rcases htail with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hr_eq⟩
                  subst htl; subst hr_eq
                  refine .trans (.rew_congr rfl (congrArg PlanarForest.boundary hcap.symm)
                    (g := .rew (List.nil_append [])
                      (show ((a, p.flip.flip) :: (pref.boundary ++ (a, p.flip) :: inner.boundary)) ++ ([] ++ m2.boundary) =
                          (PlanarForest.arch a p.flip (pref.addLoops tl0) (inner.append m2)).boundary by
                        simp [PlanarForest.boundary, addLoops_boundary, append_boundary, flip_flip, List.append_assoc]) _) ?_)
                    (.rew_rew _ _ _ _ _)
                  -- Show `reifyForest (pref.append (.arch a p inner (.empty tl0)))` ≈ `reifyForest (pref.addLoops tl0) ⊗ archTerm a p (reifyForest inner)`
                  have h_m1_shift : PivEq
                      (reifyForest (S := S) (pref.append (.arch a p inner (.empty tl0))))
                      (.rew (List.nil_append [])
                        (show (pref.addLoops tl0).boundary ++ ((a, p.flip) :: inner.boundary ++ [(a, p)]) =
                            (pref.append (.arch a p inner (.empty tl0))).boundary by
                          simp [addLoops_boundary, append_boundary, PlanarForest.boundary])
                        (.tens (reifyForest (pref.addLoops tl0)) (archTerm a p (reifyForest inner)))) := by
                    refine .trans (reifyForest_append pref (.arch a p inner (.empty tl0))) ?_
                    simp only [reifyForest]
                    refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (piv_state_scalar_right (archTerm a p (reifyForest inner)) (reifyBag tl0)))) ?_
                    have hslide : PivEq
                        (.tens (reifyForest (S := S) pref) (.comp (archTerm a p (reifyForest inner)) (reifyBag tl0)))
                        (.tens (.comp (reifyForest pref) (reifyBag tl0)) (archTerm a p (reifyForest inner))) := by
                      have hA : PivEq
                          (.tens (reifyForest (S := S) pref) (.comp (archTerm a p (reifyForest inner)) (reifyBag tl0)))
                          (.comp (.tens (reifyForest pref) (archTerm a p (reifyForest inner)))
                            (.tens (.id []) (reifyBag tl0))) :=
                        .symm (.trans (.interchange (reifyForest pref) (.id []) (archTerm a p (reifyForest inner)) (reifyBag tl0))
                          (.tens_congr (.comp_id _) (.refl _)))
                      have hB : PivEq
                          (.tens (.comp (reifyForest (S := S) pref) (reifyBag tl0)) (archTerm a p (reifyForest inner)))
                          (.comp (.tens (reifyForest pref) (archTerm a p (reifyForest inner)))
                            (.tens (reifyBag tl0) (.id []))) :=
                        .symm (.trans (.interchange (reifyForest pref) (reifyBag tl0) (archTerm a p (reifyForest inner)) (.id []))
                          (.tens_congr (.refl _) (.comp_id _)))
                      have hC : PivEq (.tens (.id ([] : List (O × Pol))) (reifyBag (S := S) tl0))
                          (.tens (reifyBag tl0) (.id ([] : List (O × Pol)))) := by
                        have hl := PivEq.tens_unit_left (reifyBag (S := S) tl0)
                        have hr := PivEq.tens_unit_right (reifyBag (S := S) tl0)
                        exact .trans (.symm (.rew_rfl _)) (.trans hl (.symm (.trans (.symm (.rew_rfl _)) hr)))
                      exact .trans hA (.trans (.comp_congr (.refl _) hC) (.symm hB))
                    refine .trans (.rew_congr _ _ hslide) ?_
                    have hadd := reifyForest_addLoops (S := S) tl0 pref
                    refine .trans (.rew_congr _ _ (.tens_congr (piv_rew_symm (.symm hadd)) (.symm (.rew_rfl _)))) ?_
                    exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
                  -- Now evaluate LHS `reifyForest (.arch a p.flip (pref.addLoops tl0) (inner.append m2))`:
                  simp only [reifyForest]
                  refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (reifyForest_append inner m2))) ?_
                  have hreassoc : PivEq
                      (.rew (List.nil_append [])
                        (show ((a, p.flip.flip) :: (pref.addLoops tl0).boundary ++ [(a, p.flip)]) ++ (inner.append m2).boundary =
                            (PlanarForest.arch a p.flip (pref.addLoops tl0) (inner.append m2)).boundary by
                          simp [PlanarForest.boundary, List.append_assoc])
                        (.tens (archTerm (S := S) a p.flip (reifyForest (pref.addLoops tl0)))
                          (.rew (List.nil_append []) (append_boundary inner m2).symm (.tens (reifyForest inner) (reifyForest m2)))))
                      (.rew (List.nil_append [])
                        (show (((a, p.flip.flip) :: (pref.addLoops tl0).boundary ++ [(a, p.flip)]) ++ inner.boundary) ++ m2.boundary =
                            (PlanarForest.arch a p.flip (pref.addLoops tl0) (inner.append m2)).boundary by
                          simp [PlanarForest.boundary, append_boundary, List.append_assoc])
                        (.tens (.rew (List.nil_append []) rfl (.tens (archTerm a p.flip (reifyForest (pref.addLoops tl0))) (reifyForest inner)))
                          (reifyForest m2))) := by
                    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
                    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
                    refine .trans (.rew_rew _ _ _ _ _) ?_
                    refine .trans (.rew_congr _ _ (.symm (.tens_assoc (archTerm a p.flip (reifyForest (pref.addLoops tl0))) (reifyForest inner) (reifyForest m2)))) ?_
                    refine .trans (.rew_rew _ _ _ _ _) ?_
                    refine .symm (.trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_)
                    exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
                  refine .trans hreassoc ?_
                  have hsn := piv_cap_arch_nested_right (S := S) a p (reifyForest (pref.addLoops tl0)) (reifyForest inner)
                  refine .trans (.rew_congr _ _ (.tens_congr (.symm hsn) (.refl _))) ?_
                  refine .trans (.rew_congr _ _ (.symm (piv_apply_left_tens _ _ (reifyForest m2)))) ?_
                  refine .trans (.symm (.rew_comp (List.nil_append [])
                    (show ((a, p.flip.flip) :: ((pref.addLoops tl0).boundary ++ ((a, p.flip) :: inner.boundary ++ [(a, p)])) ++ [(a, p.flip)]) ++ m2.boundary =
                      (PlanarForest.arch a p.flip (pref.append (.arch a p inner (.empty tl0))) m2).boundary by
                        simp [PlanarForest.boundary, addLoops_boundary, append_boundary, List.append_assoc]) _ _ _)) ?_
                  -- Connect `archTerm a p.flip (reifyForest (pref.addLoops tl0) ⊗ archTerm a p (reifyForest inner))`
                  -- with `archTerm a p.flip (reifyForest (pref.append (.arch a p inner (.empty tl0))))` using `h_m1_shift`!
                  have harch_m1 : PivEq
                      (archTerm (S := S) a p.flip (.rew (List.nil_append []) rfl (.tens (reifyForest (pref.addLoops tl0)) (archTerm a p (reifyForest inner)))))
                      (.rew rfl (by simp [addLoops_boundary, append_boundary, PlanarForest.boundary, flip_flip, List.append_assoc])
                        (archTerm a p.flip (reifyForest (pref.append (.arch a p inner (.empty tl0)))))) := by
                    have h1 : PivEq (reifyForest (S := S) (pref.append (.arch a p inner (.empty tl0))))
                        (.rew rfl (by simp [addLoops_boundary, append_boundary, PlanarForest.boundary])
                          (.rew (List.nil_append []) rfl (.tens (reifyForest (pref.addLoops tl0)) (archTerm a p (reifyForest inner))))) :=
                      .trans h_m1_shift (.symm (.rew_rew _ _ _ _ _))
                    exact piv_rew_symm (.symm (.trans (archTerm_congr a p.flip h1) (archTerm_rew a p.flip _ _)))
                  refine .trans (.comp_congr (.refl _) (.trans (.rew_congr _ _ (.tens_congr harch_m1 (.symm (.rew_rfl _))))
                    (.trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)))) ?_
                  refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
                  refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
                  refine .comp_congr ?_ (.refl _)
                  -- Operator equality: `(id l ⊗ cap (a, p)) ⊗ id m2` = `id l ⊗ (cap (a, p) ⊗ id m2)`!
                  refine .symm (.trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_)
                  refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
                  refine .trans (.rew_rew _ _ _ _ _) ?_
                  have hgen_op : ∀ (w₁ w₂ : List (O × Pol)) (hw : w₁ = w₂),
                      PivEq (.tens (.tens (.id (S := S) w₁) (.cap (a, p))) (.id m2.boundary))
                        (.rew (show w₂ ++ ([(a, p), (a, p.flip)] ++ m2.boundary) = (w₁ ++ [(a, p), (a, p.flip)]) ++ m2.boundary by rw [hw, List.append_assoc])
                              (show w₂ ++ ([] ++ m2.boundary) = (w₁ ++ []) ++ m2.boundary by rw [hw, List.append_assoc])
                          (.tens (.id w₂) (.tens (.cap (a, p)) (.id m2.boundary)))) := by
                    intro w₁ w₂ hw; subst hw
                    exact piv_tens_assoc_inv (.id w₁) (.cap (a, p)) (.id m2.boundary)
                  refine .trans (.rew_congr _ _ (hgen_op _ ((a, p.flip.flip) :: (pref.boundary ++ (a, p.flip) :: inner.boundary))
                    (by simp [addLoops_boundary, flip_flip]))) ?_
                  exact .rew_rew _ _ _ _ _
            · by_cases h3 : tl.length = m1.boundary.length
              · have hrest' : m1.boundary ++ ((b, q) :: m2.boundary) = tl ++ ([(a, p), (a, p.flip)] ++ r) := by
                  simpa [List.append_assoc] using hrest
                have hinj := List.append_inj hrest' h3.symm
                rcases hinj with ⟨htl, htail⟩
                cases m2 with
                | empty _ => simp [PlanarForest.boundary] at htail
                | arch c rc m2a m2b =>
                    simp only [PlanarForest.boundary, List.cons_append, List.cons.injEq, Prod.mk.injEq] at htail
                    rcases htail with ⟨⟨hb_eq, hq_eq⟩, ⟨hc_eq, hrc⟩, hr_eq⟩
                    subst b; subst q; subst c
                    have hrc' : rc = p := flip_inj hrc
                    clear hrc; subst rc; subst htl; subst hr_eq
                    have hcap : applyCapAt (m1.boundary.length + 1) (.arch a p m1 (.arch a p m2a m2b)) =
                        .arch a p (m1.append m2a) m2b := by
                      rw [applyCapAt_succ, if_neg h1, if_neg h2, if_pos h3]
                    refine .trans (reifyForest_eq hcap) ?_
                    refine .trans (.rew_congr rfl (congrArg PlanarForest.boundary hcap.symm)
                      (g := .rew (List.nil_append [])
                        (show ((a, p.flip) :: m1.boundary) ++ ([] ++ (m2a.boundary ++ (a, p) :: m2b.boundary)) =
                            (PlanarForest.arch a p (m1.append m2a) m2b).boundary by
                          simp [PlanarForest.boundary, append_boundary, List.append_assoc]) _) ?_)
                      (.rew_rew _ _ _ _ _)
                    -- Goal: `reifyForest (.arch a p (m1.append m2a) m2b)`
                    simp only [reifyForest]
                    refine .trans (.rew_congr _ _ (.tens_congr (archTerm_congr a p (.trans (reifyForest_append m1 m2a) (piv_rew_split (List.nil_append []) (append_boundary m1 m2a).symm _))) (.refl _))) ?_
                    refine .trans (.rew_congr _ _ (.tens_congr (archTerm_rew a p (append_boundary m1 m2a).symm _) (.refl _))) ?_
                    have hsn := piv_cap_arch_adjacent (S := S) a p (reifyForest m1) (reifyForest m2a)
                    refine .trans (.rew_congr _ _ (.tens_congr (.rew_congr _ _ (.symm hsn)) (.refl _))) ?_
                    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_comp rfl rfl _ _ _)) (.refl _))) ?_
                    refine .trans (.rew_congr _ _ (.symm (piv_apply_left_tens _ _ (reifyForest m2b)))) ?_
                    refine .trans (.symm (.rew_comp (List.nil_append [])
                      (show (((a, p.flip) :: m1.boundary ++ [(a, p)]) ++ ((a, p.flip) :: m2a.boundary ++ [(a, p)])) ++ m2b.boundary =
                        (PlanarForest.arch a p m1 (.arch a p m2a m2b)).boundary by
                          simp [PlanarForest.boundary, List.append_assoc]) _ _ _)) ?_
                    -- Reassociate `((archTerm m1 ⊗ archTerm m2a) ⊗ m2b)` to `(archTerm m1 ⊗ (archTerm m2a ⊗ m2b))`:
                    have hstate : PivEq
                        (.rew (List.nil_append [])
                          (show (((a, p.flip) :: m1.boundary ++ [(a, p)]) ++ ((a, p.flip) :: m2a.boundary ++ [(a, p)])) ++ m2b.boundary =
                            (PlanarForest.arch a p m1 (.arch a p m2a m2b)).boundary by
                              simp [PlanarForest.boundary, List.append_assoc])
                          (.tens (.rew (List.nil_append []) rfl (.tens (archTerm (S := S) a p (reifyForest m1)) (archTerm a p (reifyForest m2a))))
                            (reifyForest m2b)))
                        (reifyForest (.arch a p m1 (.arch a p m2a m2b))) := by
                      simp only [reifyForest]
                      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
                      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
                      refine .trans (.rew_rew _ _ _ _ _) ?_
                      refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (archTerm a p (reifyForest m1)) (archTerm a p (reifyForest m2a)) (reifyForest m2b))) ?_
                      refine .trans (.rew_rew _ _ _ _ _) ?_
                      refine .symm (.trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_)
                      exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
                    refine .trans (.comp_congr (.refl _) (.trans (.rew_congr _ _ (.tens_congr (.rew_rew _ _ _ _ _) (.refl _))) hstate)) ?_
                    refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
                    refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
                    refine .comp_congr ?_ (.refl _)
                    -- Operator equality: `piv_tens_id_append`!
                    refine .symm (.trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_)
                    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
                    refine .trans (.rew_rew _ _ _ _ _) ?_
                    refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
                    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
                    refine .trans (.rew_rew _ _ _ _ _) ?_
                    have hgen_adj : ∀ (r_all : List (O × Pol)) (hr_all : (m2a.boundary ++ [(a, p)]) ++ m2b.boundary = r_all),
                        PivEq
                          (.tens (.tens (.id (S := S) ((a, p.flip) :: m1.boundary)) (.tens (.cap (a, p)) (.id (m2a.boundary ++ [(a, p)])))) (.id m2b.boundary))
                          (.rew (show ((a, p.flip) :: m1.boundary) ++ ([(a, p), (a, p.flip)] ++ r_all) =
                                      (((a, p.flip) :: m1.boundary) ++ ([(a, p), (a, p.flip)] ++ (m2a.boundary ++ [(a, p)]))) ++ m2b.boundary by
                                  rw [← hr_all]; simp [List.append_assoc])
                                (show ((a, p.flip) :: m1.boundary) ++ ([] ++ r_all) =
                                      (((a, p.flip) :: m1.boundary) ++ ([] ++ (m2a.boundary ++ [(a, p)]))) ++ m2b.boundary by
                                  rw [← hr_all]; simp [List.append_assoc])
                            (.tens (.id ((a, p.flip) :: m1.boundary)) (.tens (.cap (a, p)) (.id r_all)))) := by
                      intro r_all hr_all; subst hr_all
                      exact .symm (piv_tens_id_append (S := S) (l := (a, p.flip) :: m1.boundary)
                        (r₁ := m2a.boundary ++ [(a, p)]) (r₂ := m2b.boundary) (.cap (a, p)))
                    refine .trans (.rew_congr _ _ (hgen_adj (m2a.boundary ++ (a, p) :: m2b.boundary) (by simp [List.append_assoc]))) ?_
                    exact .rew_rew _ _ _ _ _
              · have hsplit : ∃ l2, tl = m1.boundary ++ (b, q) :: l2 ∧
                    m2.boundary = l2 ++ [(a, p), (a, p.flip)] ++ r := by
                  have hrest' : m1.boundary ++ ((b, q) :: m2.boundary) = tl ++ ([(a, p), (a, p.flip)] ++ r) := by
                    simpa [List.append_assoc] using hrest
                  rcases List.append_eq_append_iff.mp hrest' with ⟨s, hs1, hs2⟩ | ⟨s, hs1, hs2⟩
                  · cases s with
                    | nil => have hlen := congrArg List.length hs1; simp at hlen; omega
                    | cons sh st =>
                        simp at hs2; rcases hs2 with ⟨rfl, hm2⟩
                        exact ⟨st, hs1, by simpa [List.append_assoc] using hm2⟩
                  · have hlen := congrArg List.length hs1; simp at hlen; omega
                rcases hsplit with ⟨l2, htl, hm2⟩
                subst htl
                have hlen : (m1.boundary ++ (b, q) :: l2).length - m1.boundary.length - 1 = l2.length := by
                  simp
                have hcap : applyCapAt ((m1.boundary ++ (b, q) :: l2).length + 1) (.arch b q m1 m2) =
                    .arch b q m1 (applyCapAt l2.length m2) := by
                  rw [applyCapAt_succ, if_neg h1, if_neg h2, if_neg h3, hlen]
                refine .trans (reifyForest_eq hcap) ?_
                have hm2' := applyCapAt_boundary m2 a p hm2
                have hstep := ihm2 hm2
                have hstep' : PivEq (reifyForest (S := S) (applyCapAt l2.length m2))
                    (.rew rfl (show (applyCapAt l2.length m2).boundary = l2 ++ [] ++ r by simpa using hm2').symm
                      (.comp (.rew (show l2 ++ ([(a, p), dualWire (a, p)] ++ r) = m2.boundary by simp [hm2, dualWire, List.append_assoc])
                                   (show l2 ++ ([] ++ r) = l2 ++ [] ++ r by simp)
                        (.tens (.id l2) (.tens (.cap (a, p)) (.id r)))) (reifyForest m2))) := by
                  refine .trans hstep ?_
                  refine .trans (.symm (.rew_comp rfl rfl _ _ _)) ?_
                  refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
                  refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
                  exact .comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)
                refine .trans (.rew_congr rfl _ (piv_step_right_arch b q m1 m2 (applyCapAt l2.length m2) (.cap (a, p))
                  (by simpa [dualWire] using hm2) (by simpa using hm2') hstep')) ?_
                refine .trans (.rew_rew _ _ _ _ _) ?_
                refine .trans (.symm (.rew_comp rfl rfl _ _ _)) ?_
                refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
                refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
                exact .comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)

private theorem reifyForest_idForest {O : Type} {S : BoxSig O} (u : List (O × Pol)) :
    PivEq (reifyForest (S := S) (idForest u))
      (.rew rfl (idForest_boundary u).symm (cupW u)) := by
  induction u with
  | nil => exact .symm (.rew_rfl _)
  | cons x xs ih =>
      rcases x with ⟨a, p⟩
      simp only [idForest, cupW]
      have hb := idForest_boundary xs
      have hlen : xs.length = (dualWord xs).length := (dualWord_length xs).symm
      have hcup := reifyForest_insertCupAt (S := S) (idForest xs) a p hb
      refine .trans (reifyForest_eq (congrArg (fun n => insertCupAt n a p (idForest xs)) hlen)) ?_
      refine .trans (.rew_congr rfl _ hcup) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr rfl _ (.comp_congr (.refl _) ih)) ?_
      refine .trans (.rew_congr rfl _ (piv_rew_comp_r rfl (idForest_boundary xs).symm _ (cupW xs))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.symm (.rew_comp rfl rfl _ _ _)) ?_
      refine .trans (.comp_congr (.trans (.rew_congr rfl _ (.rew_rew _ _ _ _ _)) (.rew_rew _ _ _ _ _)) (.rew_rfl _)) ?_
      refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
      exact .comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)

private theorem reifyForest_actTerm {O : Type}
    {u v : List (O × Pol)} (t : PivTerm O (EmptySig O) u v) :
    ∀ (l r : List (O × Pol)) (f : PlanarForest O) (hb : f.boundary = l ++ u ++ r),
      PivEq (reifyForest (S := EmptySig O) (actTerm l.length t f))
        (.rew rfl (actTerm_boundary t l r f hb).symm
          (.comp
            (.rew (by simp [hb, List.append_assoc]) (by simp [List.append_assoc])
              (.tens (.id l) (.tens t (.id r))))
            (reifyForest f))) := by
  induction t with
  | id w =>
      intro l r f hb
      simp only [actTerm]
      have hid : PivEq (.tens (.id l) (.tens (.id w) (.id r)) : PivTerm O (EmptySig O) _ _)
          (.id (l ++ (w ++ r))) :=
        .trans (.tens_congr (.refl _) (.tens_id w r)) (.tens_id l (w ++ r))
      refine .symm (.trans (.rew_congr rfl _ (.comp_congr (.rew_congr _ _ hid) (.refl _))) ?_)
      refine .trans (.rew_congr rfl _ (piv_rew_comp_l _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr rfl _ (.id_comp _)) ?_
      exact .trans (.rew_rew _ _ _ _ _) (.rew_rfl _)
  | box b => exact Empty.elim b
  | rew hu hv _ ih =>
      subst hu; subst hv
      intro l r f hb
      refine .trans (ih l r f hb) ?_
      exact .rew_congr rfl _ (.comp_congr (.rew_congr _ _ (.tens_congr (.refl _) (.tens_congr (.symm (.rew_rfl _)) (.refl _)))) (.refl _))
  | comp g f ihg ihf =>
      intro l r d hb
      have hb1 := actTerm_boundary f l r d hb
      refine .trans (ihg l r (actTerm l.length f d) hb1) ?_
      refine .trans (.rew_congr rfl _ (.comp_congr (.refl _) (ihf l r d hb))) ?_
      refine .trans (.rew_congr rfl _ (piv_rew_comp_r rfl hb1.symm _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr rfl _ (.symm (.comp_assoc _ _ _))) ?_
      refine .trans (.rew_congr rfl _ (.comp_congr (.trans (.comp_congr (.rew_rew _ _ _ _ _) (.refl _)) (.rew_comp _ _ _ _ _)) (.refl _))) ?_
      refine .rew_congr rfl _ (.comp_congr (.rew_congr _ _ ?_) (.refl _))
      refine .trans (.interchange (.id l) (.id l) _ _) ?_
      exact .tens_congr (.id_comp _) (.trans (.interchange g f (.id r) (.id r)) (.tens_congr (.refl _) (.id_comp _)))
  | @tens u₁ v₁ u₂ v₂ f g ihf ihg =>
      intro l r d hb
      have hb1 := actTerm_boundary f l (u₂ ++ r) d (by simpa [List.append_assoc] using hb)
      have h1 := ihf l (u₂ ++ r) d (by simpa [List.append_assoc] using hb)
      have h2 := ihg (l ++ v₁) r (actTerm l.length f d) (by simpa [List.append_assoc] using hb1)
      simp only [actTerm]
      refine .trans (reifyForest_eq (congrArg (fun n => actTerm n g (actTerm l.length f d)) (List.length_append).symm)) ?_
      refine .trans (.rew_congr rfl _ h2) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr rfl _ (.comp_congr (.refl _) h1)) ?_
      refine .trans (.rew_congr rfl _ (piv_rew_comp_r rfl _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr rfl _ (.symm (.comp_assoc _ _ _))) ?_
      refine .trans (.symm (.rew_comp rfl rfl _ _ _)) ?_
      refine .trans (.comp_congr (.rew_congr rfl _ (.comp_congr (.rew_rew _ _ _ _ _) (.refl _))) (.rew_rfl _)) ?_
      refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
      refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
      refine .symm (.trans (.comp_congr (.symm (.rew_comp rfl rfl _ _ _)) (.refl _)) ?_)
      refine .trans (.comp_congr (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) (.refl _)) ?_
      refine .comp_congr ?_ (.refl _)
      -- Compare `((id (l ++ v₁) ⊗ (g ⊗ id r)) ∘ (id l ⊗ (f ⊗ id (u₂ ++ r))))` with `id l ⊗ ((f ⊗ g) ⊗ id r)`!
      have hg_op := piv_id_append_tens (S := EmptySig O) (l₁ := l) (l₂ := v₁) (r := r) g
      have hf_op : PivEq
          (.rew (by simp) (by simp)
            (.tens (.id l) (.tens f (.id (u₂ ++ r)))))
          (.tens (.id l) (.tens f (.tens (.id u₂) (.id r)))) := by
        refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.tens_congr (.refl _) (.symm (.tens_id u₂ r))))) ?_
        exact .rew_rfl _
      have hmid : PivEq
          (.comp (.tens (.id l) (.tens (.id v₁) (.tens g (.id r))))
                 (.tens (.id l) (.tens f (.tens (.id u₂) (.id r)))))
          (.rew (by simp [List.append_assoc]) (by simp [List.append_assoc])
            (.tens (.id l) (.tens (.tens f g) (.id r)))) := by
        refine .trans (.interchange (.id l) (.id l) _ _) ?_
        refine .trans (.tens_congr (.id_comp _)
          (.trans (.interchange (.id v₁) f (.tens g (.id r)) (.tens (.id u₂) (.id r)))
            (.tens_congr (.id_comp f) (.trans (.interchange g (.id u₂) (.id r) (.id r))
              (.tens_congr (.comp_id g) (.id_comp (.id r))))))) ?_
        refine .trans (.tens_congr (.symm (.rew_rfl _)) (.symm (.tens_assoc f g (.id r)))) ?_
        exact .rew_tens _ _ _ _ _ _
      refine .trans (.comp_congr (.trans (.rew_congr _ _ (piv_rew_symm hg_op)) (.rew_rew _ _ _ _ _))
        (.trans (.rew_congr _ _ (piv_rew_symm hf_op)) (.rew_rew _ _ _ _ _))) ?_
      refine .trans (.rew_comp _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ hmid) ?_
      exact .rew_rew _ _ _ _ _
  | cup x =>
      rcases x with ⟨a, p⟩
      intro l r d hb
      simp only [actTerm]
      exact reifyForest_insertCupAt d a p (by simpa using hb)
  | cap x =>
      rcases x with ⟨a, p⟩
      intro l r d hb
      simp only [actTerm]
      refine .trans (reifyForest_applyCapAt d a p (by simpa [dualWire] using hb)) ?_
      refine .trans (.symm (.rew_comp rfl rfl _ _ _)) ?_
      refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
      refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
      exact .comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)

private theorem word_snake_left {O : Type} {S : BoxSig O} (u : List (O × Pol)) :
    PivEq
      (.comp
        (.rew (List.append_assoc u (dualWord u) u) (List.nil_append u)
          (.tens (capW (S := S) u) (.id u)))
        (.rew (List.append_nil u) rfl (.tens (.id u) (cupW u))))
      (.id u) := by
  induction u with
  | nil =>
      simp only [cupW, capW, dualWord]
      refine .trans (.comp_congr (.tens_unit_left (.id [])) (.tens_unit_right (.id []))) (.id_comp _)
  | cons x xs ih =>
      simp only [cupW, capW]
      -- Pull `cap x ⊗ id (x :: xs)` out of `capW (x :: xs) ⊗ id (x :: xs)` and `id (x :: xs) ⊗ cupW xs` out:
      -- Step 1: Rewrite `id (x :: xs) ⊗ cupW (x :: xs)`
      have hcup : PivEq
          (.rew (List.append_nil (x :: xs)) rfl
            (.tens (.id (S := S) (x :: xs))
              (.comp (.rew (show dualWord xs ++ ([] ++ xs) = dualWord xs ++ xs by simp)
                           (show dualWord xs ++ ([dualWire x, x] ++ xs) = dualWord (x :: xs) ++ (x :: xs) by simp [dualWord])
                (.tens (.id (dualWord xs)) (.tens (.cup x) (.id xs)))) (cupW xs))))
          (.comp
            (.rew (show [x] ++ ((xs ++ dualWord xs) ++ ([] ++ xs)) = (x :: xs) ++ (dualWord xs ++ xs) by
                    simp [List.append_assoc])
                  (show [x] ++ ((xs ++ dualWord xs) ++ ([dualWire x, x] ++ xs)) = (x :: xs) ++ (dualWord (x :: xs) ++ (x :: xs)) by
                    simp [dualWord, List.append_assoc])
              (.tens (.id [x])
                (.tens (.id (xs ++ dualWord xs))
                  (.tens (.cup x) (.id xs)))))
            (.rew (show [x] ++ (xs ++ []) = x :: xs by simp)
                  (show [x] ++ (xs ++ (dualWord xs ++ xs)) = (x :: xs) ++ (dualWord xs ++ xs) by
                    simp)
              (.tens (.id [x]) (.tens (.id xs) (cupW xs))))) := by
        refine .trans (.rew_congr _ _ (.symm (.trans (.interchange (.id (x :: xs)) (.id (x :: xs)) _ (cupW xs))
          (.tens_congr (.id_comp _) (.refl _))))) ?_
        refine .trans (.symm (.rew_comp (List.append_nil (x :: xs)) rfl rfl _ _)) ?_
        -- Split `id (x :: xs)` into `id [x] ⊗ id xs` in both factors!
        have hA : PivEq
            (.tens (.id (S := S) (x :: xs))
              (.rew (show dualWord xs ++ ([] ++ xs) = dualWord xs ++ xs by simp)
                    (show dualWord xs ++ ([dualWire x, x] ++ xs) = dualWord (x :: xs) ++ (x :: xs) by simp [dualWord])
                (.tens (.id (dualWord xs)) (.tens (.cup x) (.id xs)))))
            (.rew (show [x] ++ ((xs ++ dualWord xs) ++ ([] ++ xs)) = (x :: xs) ++ (dualWord xs ++ xs) by
                    simp [List.append_assoc])
                  (show [x] ++ ((xs ++ dualWord xs) ++ ([dualWire x, x] ++ xs)) = (x :: xs) ++ (dualWord (x :: xs) ++ (x :: xs)) by
                    simp [dualWord, List.append_assoc])
              (.tens (.id [x]) (.tens (.id (xs ++ dualWord xs)) (.tens (.cup x) (.id xs))))) := by
          refine .trans (.tens_congr (.symm (.tens_id [x] xs)) (.refl _)) ?_
          refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) ?_
          refine .trans (.rew_tens _ _ _ _ _ _) ?_
          refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id [x]) (.id xs) (.tens (.id (dualWord xs)) (.tens (.cup x) (.id xs))))) ?_
          refine .trans (.rew_rew _ _ _ _ _) ?_
          refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _))
            (.symm (.tens_assoc (.id xs) (.id (dualWord xs)) (.tens (.cup x) (.id xs)))))) ?_
          refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
          refine .trans (.rew_rew _ _ _ _ _) ?_
          exact .rew_congr _ _ (.tens_congr (.refl _) (.tens_congr (.tens_id xs (dualWord xs)) (.refl _)))
        have hB : PivEq
            (.tens (.id (S := S) (x :: xs)) (cupW xs))
            (.rew (by simp) (by simp)
              (.tens (.id [x]) (.tens (.id xs) (cupW xs)))) := by
          refine .trans (.tens_congr (.symm (.tens_id [x] xs)) (.refl _)) ?_
          exact piv_tens_assoc_inv (.id [x]) (.id xs) (cupW xs)
        exact .comp_congr (.trans (.rew_congr _ _ hA) (.rew_rew _ _ _ _ _))
          (.trans (.rew_congr _ _ hB) (.rew_rew _ _ _ _ _))
      -- Step 2: Rewrite `capW (x :: xs) ⊗ id (x :: xs)`
      have hcap : PivEq
          (.rew (List.append_assoc (x :: xs) (dualWord (x :: xs)) (x :: xs)) (List.nil_append (x :: xs))
            (.tens
              (.comp (.cap (S := S) x)
                (.rew (show [x] ++ ((xs ++ dualWord xs) ++ [dualWire x]) = (x :: xs) ++ dualWord (x :: xs) by simp [dualWord])
                      (show [x] ++ ([] ++ [dualWire x]) = [x, dualWire x] by simp)
                  (.tens (.id [x]) (.tens (capW xs) (.id [dualWire x])))))
              (.id (x :: xs))))
          (.comp
            (.rew (show (([x, dualWire x] ++ [x]) ++ xs) = [x, dualWire x] ++ (x :: xs) by simp)
                  (show (([] ++ [x]) ++ xs) = x :: xs by simp)
              (.tens (.tens (.cap x) (.id [x])) (.id xs)))
            (.rew (show [x] ++ ((xs ++ dualWord xs) ++ ([dualWire x, x] ++ xs)) = (x :: xs) ++ (dualWord (x :: xs) ++ (x :: xs)) by
                    simp [dualWord, List.append_assoc])
                  (show [x] ++ ([] ++ ([dualWire x, x] ++ xs)) = [x, dualWire x] ++ (x :: xs) by simp)
              (.tens (.id [x]) (.tens (capW xs) (.tens (.id [dualWire x, x]) (.id xs)))))) := by
        refine .trans (.rew_congr _ _ (.symm (.trans (.interchange (.cap x) _ (.id (x :: xs)) (.id (x :: xs)))
          (.tens_congr (.refl _) (.id_comp _))))) ?_
        refine .trans (.symm (.rew_comp (List.append_assoc _ _ _) rfl (List.nil_append _) _ _)) ?_
        have hA : PivEq
            (.tens (.cap (S := S) x) (.id (x :: xs)))
            (.rew (by simp) (by simp)
              (.tens (.tens (.cap x) (.id [x])) (.id xs))) := by
          refine .trans (.tens_congr (.refl _) (.symm (.tens_id [x] xs))) ?_
          exact .symm (.tens_assoc (.cap x) (.id [x]) (.id xs))
        have hB : PivEq
            (.tens (.rew (show [x] ++ ((xs ++ dualWord xs) ++ [dualWire x]) = (x :: xs) ++ dualWord (x :: xs) by simp [dualWord])
                         (show [x] ++ ([] ++ [dualWire x]) = [x, dualWire x] by simp)
              (.tens (.id (S := S) [x]) (.tens (capW xs) (.id [dualWire x])))) (.id (x :: xs)))
            (.rew (show [x] ++ ((xs ++ dualWord xs) ++ ([dualWire x, x] ++ xs)) = ((x :: xs) ++ dualWord (x :: xs)) ++ (x :: xs) by
                    simp [dualWord, List.append_assoc])
                  (show [x] ++ ([] ++ ([dualWire x, x] ++ xs)) = [x, dualWire x] ++ (x :: xs) by
                    simp)
              (.tens (.id [x]) (.tens (capW xs) (.tens (.id [dualWire x, x]) (.id xs))))) := by
          refine .trans (.tens_congr (.refl _) (.symm (.tens_id [x] xs))) ?_
          refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) ?_
          refine .trans (.rew_tens _ _ _ _ _ _) ?_
          refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id [x]) (.tens (capW xs) (.id [dualWire x])) (.tens (.id [x]) (.id xs)))) ?_
          refine .trans (.rew_rew _ _ _ _ _) ?_
          refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _))
            (piv_tens_assoc_inv (capW xs) (.id [dualWire x]) (.tens (.id [x]) (.id xs))))) ?_
          refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
          refine .trans (.rew_rew _ _ _ _ _) ?_
          refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _))
            (.trans (.tens_congr (.symm (.rew_rfl _)) (.symm (.tens_assoc (.id [dualWire x]) (.id [x]) (.id xs))))
              (.rew_tens _ _ _ _ _ _)))) ?_
          refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
          refine .trans (.rew_rew _ _ _ _ _) ?_
          exact .rew_congr _ _ (.tens_congr (.refl _) (.tens_congr (.refl _) (.tens_congr (.tens_id [dualWire x] [x]) (.refl _))))
        refine .trans (.comp_congr (.trans (.rew_congr _ _ hA) (.rew_rew _ _ _ _ _))
          (.trans (.rew_congr _ _ hB) (.rew_rew _ _ _ _ _))) ?_
        refine .trans (.rew_comp _ _ _ _ _) ?_
        exact .symm (.rew_comp _ _ _ _ _)
      -- Step 3: Compose `hcap` and `hcup`, commute `capW xs` past `cup x`, apply `ih` and `snake_left x`!
      refine .trans (.comp_congr hcap hcup) ?_
      refine .trans (.comp_assoc _ _ _) ?_
      refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
      have hcomm : PivEq
          (.comp
            (.rew (show [x] ++ ((xs ++ dualWord xs) ++ ([dualWire x, x] ++ xs)) =
                        (x :: xs) ++ (dualWord (x :: xs) ++ (x :: xs)) by simp [dualWord, List.append_assoc])
                  (show [x] ++ ([] ++ ([dualWire x, x] ++ xs)) =
                        [x, dualWire x] ++ (x :: xs) by simp)
              (.tens (.id (S := S) [x]) (.tens (capW xs) (.tens (.id [dualWire x, x]) (.id xs)))))
            (.rew (show [x] ++ ((xs ++ dualWord xs) ++ ([] ++ xs)) =
                        (x :: xs) ++ (dualWord xs ++ xs) by simp [List.append_assoc])
                  (show [x] ++ ((xs ++ dualWord xs) ++ ([dualWire x, x] ++ xs)) =
                        (x :: xs) ++ (dualWord (x :: xs) ++ (x :: xs)) by simp [dualWord, List.append_assoc])
              (.tens (.id [x]) (.tens (.id (xs ++ dualWord xs)) (.tens (.cup x) (.id xs))))))
          (.comp
            (.rew (show ([x] ++ []) ++ xs = [x] ++ xs by simp)
                  (show ([x] ++ [dualWire x, x]) ++ xs = [x, dualWire x] ++ (x :: xs) by simp)
              (.tens (.tens (.id [x]) (.cup x)) (.id xs)))
            (.rew (show [x] ++ ((xs ++ dualWord xs) ++ xs) = (x :: xs) ++ (dualWord xs ++ xs) by simp [List.append_assoc])
                  (show [x] ++ ([] ++ xs) = [x] ++ xs by simp)
              (.tens (.id [x]) (.tens (capW xs) (.id xs))))) := by
        refine .trans (.rew_comp _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.interchange (.id [x]) (.id [x]) _ _)) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.id_comp _)
          (.trans (.interchange (capW xs) (.id (xs ++ dualWord xs)) _ _)
            (.tens_congr (.comp_id _) (.trans (.interchange (.id [dualWire x, x]) (.cup x) (.id xs) (.id xs))
              (.tens_congr (.id_comp _) (.id_comp _))))))) ?_
        -- Now we have `id [x] ⊗ (capW xs ⊗ (cup x ⊗ id xs))`!
        -- Split it as `(id [x] ⊗ (id [] ⊗ (cup x ⊗ id xs))) ∘ (id [x] ⊗ (capW xs ⊗ (id [] ⊗ id xs)))`!
        have hsp : PivEq
            (.tens (.id (S := S) [x]) (.tens (capW xs) (.tens (.cup x) (.id xs))))
            (.comp
              (.tens (.id [x]) (.tens (.id []) (.tens (.cup x) (.id xs))))
              (.tens (.id [x]) (.tens (capW xs) (.tens (.id []) (.id xs))))) :=
          .symm (.trans (.interchange (.id [x]) (.id [x]) _ _)
            (.tens_congr (.id_comp _) (.trans (.interchange (.id []) (capW xs) _ _)
              (.tens_congr (.id_comp _) (.trans (.interchange (.cup x) (.id []) (.id xs) (.id xs))
                (.tens_congr (.comp_id _) (.id_comp _)))))))
        refine .trans (.rew_congr _ _ hsp) ?_
        refine .trans (.symm (.rew_comp
          (show [x] ++ ((xs ++ dualWord xs) ++ ([] ++ xs)) = (x :: xs) ++ (dualWord xs ++ xs) by simp [List.append_assoc])
          (show [x] ++ ([] ++ ([] ++ xs)) = [x] ++ xs by simp) _ _ _)) ?_
        refine .comp_congr ?_ ?_
        · -- `id [x] ⊗ (id [] ⊗ (cup x ⊗ id xs))` ≈ `(id [x] ⊗ cup x) ⊗ id xs`
          have hu := PivEq.tens_unit_left (.tens (.cup x) (.id xs) : PivTerm O S _ _)
          refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (piv_rew_symm hu))) ?_
          refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
          refine .trans (.rew_rew _ _ _ _ _) ?_
          refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id [x]) (.cup x) (.id xs)))) ?_
          exact .rew_rew _ _ _ _ _
        · -- `id [x] ⊗ (capW xs ⊗ (id [] ⊗ id xs))` ≈ `id [x] ⊗ (capW xs ⊗ id xs)`
          have hu := PivEq.tens_unit_left (.id xs : PivTerm O S _ _)
          refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _))
            (.trans (.tens_congr (.symm (.rew_rfl _)) (piv_rew_symm hu)) (.rew_tens _ _ _ _ _ _)))) ?_
          refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
          exact .rew_rew _ _ _ _ _
      refine .trans (.comp_congr (.refl _) (.comp_congr hcomm (.refl _))) ?_
      refine .trans (.comp_congr (.refl _) (.comp_assoc _ _ _)) ?_
      -- Now apply `ih` to the bottom `(id [x] ⊗ (capW xs ⊗ id xs)) ∘ (id [x] ⊗ (id xs ⊗ cupW xs))`!
      have hbot : PivEq
          (.comp
            (.rew (show [x] ++ ((xs ++ dualWord xs) ++ xs) = (x :: xs) ++ (dualWord xs ++ xs) by simp [List.append_assoc])
                  (show [x] ++ ([] ++ xs) = [x] ++ xs by simp)
              (.tens (.id (S := S) [x]) (.tens (capW xs) (.id xs))))
            (.rew (show [x] ++ (xs ++ []) = x :: xs by simp)
                  (show [x] ++ (xs ++ (dualWord xs ++ xs)) = (x :: xs) ++ (dualWord xs ++ xs) by simp)
              (.tens (.id [x]) (.tens (.id xs) (cupW xs)))))
          (.id (x :: xs)) := by
        have hbot1 : PivEq
            (.rew (show [x] ++ ((xs ++ dualWord xs) ++ xs) = (x :: xs) ++ (dualWord xs ++ xs) by simp [List.append_assoc])
                  (show [x] ++ ([] ++ xs) = [x] ++ xs by simp)
              (.tens (.id (S := S) [x]) (.tens (capW xs) (.id xs))))
            (.rew (show [x] ++ (xs ++ (dualWord xs ++ xs)) = (x :: xs) ++ (dualWord xs ++ xs) by simp) rfl
              (.tens (.id [x]) (.rew (List.append_assoc xs (dualWord xs) xs) (List.nil_append xs) (.tens (capW xs) (.id xs))))) := by
          refine .symm (.trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_)
          exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
        have hbot2 : PivEq
            (.rew (show [x] ++ (xs ++ []) = x :: xs by simp)
                  (show [x] ++ (xs ++ (dualWord xs ++ xs)) = (x :: xs) ++ (dualWord xs ++ xs) by simp)
              (.tens (.id (S := S) [x]) (.tens (.id xs) (cupW xs))))
            (.rew rfl (show [x] ++ (xs ++ (dualWord xs ++ xs)) = (x :: xs) ++ (dualWord xs ++ xs) by simp)
              (.tens (.id [x]) (.rew (List.append_nil xs) rfl (.tens (.id xs) (cupW xs))))) := by
          refine .symm (.trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_)
          exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
        refine .trans (.comp_congr hbot1 hbot2) ?_
        refine .trans (.rew_comp rfl _ rfl _ _) ?_
        refine .trans (.rew_congr _ _ (.interchange (.id [x]) (.id [x]) _ _)) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.id_comp _) ih)) ?_
        exact .trans (.rew_congr _ _ (.tens_id [x] xs)) (.rew_rfl _)
      refine .trans (.comp_congr (.refl _) (.trans (.comp_congr (.refl _) hbot) (.comp_id _))) ?_
      -- Now apply `snake_left x` to the top `((cap x ⊗ id [x]) ⊗ id xs) ∘ ((id [x] ⊗ cup x) ⊗ id xs)`!
      have htop1 : PivEq
          (.rew (show ([x, dualWire x] ++ [x]) ++ xs = [x, dualWire x] ++ (x :: xs) by simp)
                (show ([] ++ [x]) ++ xs = x :: xs by simp)
            (.tens (.tens (.cap (S := S) x) (.id [x])) (.id xs)))
          (.rew (show ([x] ++ [dualWire x, x]) ++ xs = [x, dualWire x] ++ (x :: xs) by simp) rfl
            (.tens (.rew (show [x, dualWire x] ++ [x] = [x] ++ [dualWire x, x] from rfl) (List.nil_append [x])
              (.tens (.cap x) (.id [x]))) (.id xs))) := by
        refine .symm (.trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_)
        exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
      have htop2 : PivEq
          (.rew (show ([x] ++ []) ++ xs = [x] ++ xs by simp)
                (show ([x] ++ [dualWire x, x]) ++ xs = [x, dualWire x] ++ (x :: xs) by simp)
            (.tens (.tens (.id (S := S) [x]) (.cup x)) (.id xs)))
          (.rew rfl (show ([x] ++ [dualWire x, x]) ++ xs = [x, dualWire x] ++ (x :: xs) by simp)
            (.tens (.rew (List.append_nil [x]) rfl (.tens (.id [x]) (.cup x))) (.id xs))) := by
        refine .symm (.trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_)
        exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
      refine .trans (.comp_congr htop1 htop2) ?_
      refine .trans (.rew_comp rfl _ rfl _ _) ?_
      refine .trans (.rew_congr _ _ (.interchange _ _ (.id xs) (.id xs))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.snake_left x) (.id_comp _))) ?_
      exact .trans (.rew_congr _ _ (.tens_id [x] xs)) (.rew_rfl _)

/-- Unbend a state `s : [] → dualWord u ++ v` into a morphism `u → v`. -/
private def unbend {O : Type} {S : BoxSig O} {u v : List (O × Pol)}
    (s : PivTerm O S [] (dualWord u ++ v)) : PivTerm O S u v :=
  .comp
    (.rew (List.append_assoc u (dualWord u) v) (List.nil_append v)
      (.tens (capW u) (.id v)))
    (.rew (List.append_nil u) rfl (.tens (.id u) s))

private theorem unbend_bend {O : Type} {S : BoxSig O} {u v : List (O × Pol)}
    (t : PivTerm O S u v) :
    PivEq
      (unbend (.comp
        (.rew rfl rfl (.tens (.id (dualWord u)) t))
        (cupW u)))
      t := by
  unfold unbend
  have h1 : PivEq
      (.rew (List.append_nil u) rfl (.tens (.id u) (.comp (.rew rfl rfl (.tens (.id (dualWord u)) t)) (cupW u))))
      (.comp
        (.tens (.id u) (.tens (.id (dualWord u)) t))
        (.rew (List.append_nil u) rfl (.tens (.id u) (cupW u)))) := by
    refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.comp_congr (.rew_rfl _) (.refl _)))) ?_
    refine .trans (.rew_congr _ _ (.symm (.trans (.interchange (.id u) (.id u) _ (cupW u))
      (.tens_congr (.id_comp _) (.refl _))))) ?_
    refine .trans (.symm (.rew_comp (List.append_nil u) rfl rfl _ _)) ?_
    exact .comp_congr (.rew_rfl _) (.refl _)
  refine .trans (.comp_congr (.refl _) h1) ?_
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  have hslide : PivEq
      (.comp
        (.rew (List.append_assoc u (dualWord u) v) (List.nil_append v) (.tens (capW u) (.id v)))
        (.tens (.id u) (.tens (.id (dualWord u)) t)))
      (.comp t (.rew (List.append_assoc u (dualWord u) u) (List.nil_append u) (.tens (capW u) (.id u)))) := by
    have ha : PivEq (.tens (.id u) (.tens (.id (dualWord u)) t))
        (.rew (List.append_assoc u (dualWord u) u) (List.append_assoc u (dualWord u) v)
          (.tens (.id (u ++ dualWord u)) t)) := by
      refine .trans (.symm (.tens_assoc (.id u) (.id (dualWord u)) t)) ?_
      exact .rew_congr _ _ (.tens_congr (.tens_id u (dualWord u)) (.refl _))
    refine .trans (.comp_congr (.refl _) ha) ?_
    refine .trans (.rew_comp _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.interchange (capW u) (.id (u ++ dualWord u)) (.id v) t)) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (.comp_id _) (.id_comp _))) ?_
    refine .trans (.rew_congr _ _ (piv_tens_split_l (capW u) t)) ?_
    refine .trans (.symm (.rew_comp _ (List.nil_append u) (List.nil_append v) _ _)) ?_
    exact .comp_congr (.tens_unit_left t) (.refl _)
  refine .trans (.comp_congr hslide (.refl _)) ?_
  refine .trans (.comp_assoc _ _ _) ?_
  exact .trans (.comp_congr (.refl _) (word_snake_left u)) (.comp_id t)

private theorem evalPlanar_complete {O : Type} {u v : List (O × Pol)}
    {t₁ t₂ : PivTerm O (EmptySig O) u v}
    (h : ForestEq (evalPlanar t₁) (evalPlanar t₂)) :
    PivEq t₁ t₂ := by
  -- Reify `evalPlanar t` to `(.tens (.id (dualWord u)) t) ∘ cupW u`!
  have hreify : ∀ (t : PivTerm O (EmptySig O) u v),
      PivEq (reifyForest (S := EmptySig O) (evalPlanar t))
        (.rew rfl (show (evalPlanar t).boundary = dualWord u ++ v by
            unfold evalPlanar
            have hb : (idForest u).boundary = dualWord u ++ u ++ [] := by simp [idForest_boundary]
            have := actTerm_boundary t (dualWord u) [] (idForest u) hb
            simpa [dualWord_length] using this).symm
          (.comp (.rew rfl rfl (.tens (.id (dualWord u)) t)) (cupW u))) := by
    intro t
    unfold evalPlanar
    have hb : (idForest u).boundary = dualWord u ++ u ++ [] := by simp [idForest_boundary]
    have hact := reifyForest_actTerm t (dualWord u) [] (idForest u) hb
    refine .trans (reifyForest_eq (congrArg (fun n => actTerm n t (idForest u)) (dualWord_length u).symm)) ?_
    refine .trans (.rew_congr rfl _ hact) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr rfl _ (.comp_congr (.refl _) (reifyForest_idForest u))) ?_
    refine .trans (.rew_congr rfl _ (piv_rew_comp_r rfl (idForest_boundary u).symm _ (cupW u))) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.symm (.rew_comp rfl rfl _ _ _)) ?_
    refine .trans (.comp_congr (.rew_congr rfl _ (.rew_rew _ _ _ _ _)) (.rew_rfl _)) ?_
    refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.refl _)) ?_
    refine .symm (.trans (.symm (.rew_comp rfl rfl _ _ _)) ?_)
    refine .trans (.comp_congr (.rew_rew _ _ _ _ _) (.rew_rfl _)) ?_
    refine .comp_congr ?_ (.refl _)
    have hu := PivEq.tens_unit_right t
    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.symm hu))) ?_
    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
    exact .rew_rew _ _ _ _ _
  have hb1 : (evalPlanar t₁).boundary = dualWord u ++ v := by
    unfold evalPlanar
    have hb : (idForest u).boundary = dualWord u ++ u ++ [] := by simp [idForest_boundary]
    have := actTerm_boundary t₁ (dualWord u) [] (idForest u) hb
    simpa [dualWord_length] using this
  have hb2 : (evalPlanar t₂).boundary = dualWord u ++ v := by
    unfold evalPlanar
    have hb : (idForest u).boundary = dualWord u ++ u ++ [] := by simp [idForest_boundary]
    have := actTerm_boundary t₂ (dualWord u) [] (idForest u) hb
    simpa [dualWord_length] using this
  have h1 : PivEq (.comp (.rew rfl rfl (.tens (.id (dualWord u)) t₁)) (cupW u))
      (.comp (.rew rfl rfl (.tens (.id (dualWord u)) t₂)) (cupW u)) := by
    have hB := reifyForest_congr (S := EmptySig O) h
    have htot := PivEq.trans (.symm (hreify t₁)) (.trans hB (.trans (.rew_congr rfl _ (hreify t₂)) (.rew_rew _ _ _ _ _)))
    have htot' := piv_rew_symm htot
    exact .trans htot' (.trans (.rew_rew _ _ _ _ _) (.rew_rfl _))
  have hunb : PivEq
      (unbend (.comp (.rew rfl rfl (.tens (.id (dualWord u)) t₁)) (cupW u)))
      (unbend (.comp (.rew rfl rfl (.tens (.id (dualWord u)) t₂)) (cupW u))) :=
    .comp_congr (.refl _) (.rew_congr _ _ (.tens_congr (.refl _) h1))
  exact .trans (.symm (unbend_bend t₁)) (.trans hunb (unbend_bend t₂))

/-! ## Section 5: General Signature Box-Rotation Coherence & Contravariant Functoriality -/

private def embedEmpty {O : Type} {S : BoxSig O} :
    {u v : List (O × Pol)} → PivTerm O (EmptySig O) u v → PivTerm O S u v
  | _, _, .id w => .id w
  | _, _, .box b => Empty.elim b
  | _, _, .rew hu hv f => .rew hu hv (embedEmpty f)
  | _, _, .comp g f => .comp (embedEmpty g) (embedEmpty f)
  | _, _, .tens f g => .tens (embedEmpty f) (embedEmpty g)
  | _, _, .cup x => .cup x
  | _, _, .cap x => .cap x

private theorem embedEmpty_pivEq {O : Type} {S : BoxSig O}
    {u v : List (O × Pol)} {t₁ t₂ : PivTerm O (EmptySig O) u v}
    (h : PivEq t₁ t₂) :
    PivEq (embedEmpty (S := S) t₁) (embedEmpty (S := S) t₂) := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | comp_congr _ _ ihg ihf => exact .comp_congr ihg ihf
  | tens_congr _ _ ihf ihg => exact .tens_congr ihf ihg
  | rew_congr hu hv _ ih => exact .rew_congr hu hv ih
  | rew_rfl _ => exact .rew_rfl _
  | rew_rew hu₁ hv₁ hu₂ hv₂ _ => exact .rew_rew hu₁ hv₁ hu₂ hv₂ _
  | rew_comp hu hv hw _ _ => exact .rew_comp hu hv hw _ _
  | rew_tens hu₁ hv₁ hu₂ hv₂ _ _ => exact .rew_tens hu₁ hv₁ hu₂ hv₂ _ _
  | comp_assoc _ _ _ => exact .comp_assoc _ _ _
  | id_comp _ => exact .id_comp _
  | comp_id _ => exact .comp_id _
  | tens_id u v => exact .tens_id u v
  | interchange _ _ _ _ => exact .interchange _ _ _ _
  | tens_assoc _ _ _ => exact .tens_assoc _ _ _
  | tens_unit_left _ => exact .tens_unit_left _
  | tens_unit_right _ => exact .tens_unit_right _
  | snake_left x => exact .snake_left x
  | snake_right x => exact .snake_right x
  | piv_box b => exact Empty.elim b

private theorem embedEmpty_cupW {O : Type} {S : BoxSig O} (w : List (O × Pol)) :
    embedEmpty (S := S) (cupW w) = cupW w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [cupW, embedEmpty, ih]

private theorem embedEmpty_capW {O : Type} {S : BoxSig O} (w : List (O × Pol)) :
    embedEmpty (S := S) (capW w) = capW w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp [capW, embedEmpty, ih]

private theorem embedEmpty_leftMate {O : Type} {S : BoxSig O} {u v : List (O × Pol)}
    (t : PivTerm O (EmptySig O) u v) :
    embedEmpty (S := S) (leftMate t) = leftMate (embedEmpty t) := by
  simp [leftMate, embedEmpty, embedEmpty_cupW, embedEmpty_capW]

private theorem embedEmpty_rightMate {O : Type} {S : BoxSig O} {u v : List (O × Pol)}
    (t : PivTerm O (EmptySig O) u v) :
    embedEmpty (S := S) (rightMate t) = rightMate (embedEmpty t) := by
  simp [rightMate, embedEmpty, embedEmpty_cupW, embedEmpty_capW]

private theorem leftMate_congr {O : Type} {S : BoxSig O} {u v : List (O × Pol)}
    {f g : PivTerm O S u v} (h : PivEq f g) :
    PivEq (leftMate f) (leftMate g) :=
  .comp_congr (.refl _) (.comp_congr (.tens_congr (.refl _) (.tens_congr h (.refl _))) (.refl _))

private theorem rightMate_congr {O : Type} {S : BoxSig O} {u v : List (O × Pol)}
    {f g : PivTerm O S u v} (h : PivEq f g) :
    PivEq (rightMate f) (rightMate g) :=
  .comp_congr (.refl _) (.comp_congr (.tens_congr (.tens_congr (.refl _) h) (.refl _)) (.refl _))

private theorem cupW_append {O : Type} {S : BoxSig O} (u₁ u₂ : List (O × Pol)) :
    PivEq (cupW (S := S) (u₁ ++ u₂))
      (.comp
        (.rew (by simp) (by simp [dualWord_append, List.append_assoc])
          (.tens (.id (dualWord u₂)) (.tens (cupW u₁) (.id u₂))))
        (cupW u₂)) := by
  induction u₁ with
  | nil =>
      simp only [List.nil_append, cupW]
      have h1 : PivEq (.tens (.id (dualWord u₂)) (.tens (.id ([] : List (O × Pol))) (.id u₂)) : PivTerm O S _ _)
          (.id (dualWord u₂ ++ ([] ++ u₂))) :=
        .trans (.tens_congr (.refl _) (.tens_id [] u₂)) (.tens_id (dualWord u₂) ([] ++ u₂))
      exact .symm (.trans (.comp_congr (.trans (.rew_congr _ _ h1) (piv_rew_id _)) (.refl _)) (.id_comp _))
  | cons x xs ih =>
      simp only [List.cons_append, cupW]
      refine .trans (.comp_congr (.refl _) ih) ?_
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      refine .comp_congr ?_ (.refl _)
      have h1 : PivEq
          (.rew (show dualWord (xs ++ u₂) ++ ([] ++ (xs ++ u₂)) = dualWord (xs ++ u₂) ++ (xs ++ u₂) by simp)
                (show dualWord (xs ++ u₂) ++ ([dualWire x, x] ++ (xs ++ u₂)) = dualWord (x :: (xs ++ u₂)) ++ (x :: (xs ++ u₂)) by
                  simp [dualWord])
            (.tens (.id (S := S) (dualWord (xs ++ u₂))) (.tens (.cup x) (.id (xs ++ u₂)))))
          (.rew (show dualWord u₂ ++ ((dualWord xs ++ xs) ++ u₂) = dualWord (xs ++ u₂) ++ (xs ++ u₂) by
                  simp [dualWord_append, List.append_assoc])
                (show dualWord u₂ ++ ((dualWord (x :: xs) ++ (x :: xs)) ++ u₂) = dualWord (x :: (xs ++ u₂)) ++ (x :: (xs ++ u₂)) by
                  simp [dualWord, List.append_assoc])
            (.tens (.id (dualWord u₂))
              (.tens (.rew (show dualWord xs ++ ([] ++ xs) = dualWord xs ++ xs by simp)
                           (show dualWord xs ++ ([dualWire x, x] ++ xs) = dualWord (x :: xs) ++ (x :: xs) by simp [dualWord])
                (.tens (.id (dualWord xs)) (.tens (.cup x) (.id xs)))) (.id u₂)))) := by
        have ha : PivEq
            (.rew (by simp [dualWord_append, List.append_assoc]) (by simp [dualWord_append, List.append_assoc])
              (.tens (.id (S := S) (dualWord (xs ++ u₂))) (.tens (.cup x) (.id (xs ++ u₂)))))
            (.tens (.id (dualWord u₂)) (.tens (.id (dualWord xs)) (.tens (.cup x) (.id (xs ++ u₂))))) := by
          have hgen : ∀ (dw : List (O × Pol)) (hdw : dw = dualWord u₂ ++ dualWord xs),
              PivEq
                (.rew (show dw ++ ([] ++ (xs ++ u₂)) = dualWord u₂ ++ (dualWord xs ++ ([] ++ (xs ++ u₂))) by
                        simp [hdw, List.append_assoc])
                      (show dw ++ ([dualWire x, x] ++ (xs ++ u₂)) = dualWord u₂ ++ (dualWord xs ++ ([dualWire x, x] ++ (xs ++ u₂))) by
                        simp [hdw, List.append_assoc])
                  (.tens (.id (S := S) dw) (.tens (.cup x) (.id (xs ++ u₂)))))
                (.tens (.id (dualWord u₂)) (.tens (.id (dualWord xs)) (.tens (.cup x) (.id (xs ++ u₂))))) := by
            intro dw hdw; subst hdw
            exact piv_id_append_tens (l₁ := dualWord u₂) (l₂ := dualWord xs) (r := xs ++ u₂) (.cup x)
          exact hgen _ (dualWord_append xs u₂)
        have hb := piv_tens_id_append (S := S) (l := dualWord xs) (r₁ := xs) (r₂ := u₂) (.cup x)
        refine .trans (.rew_congr _ _ (piv_rew_symm ha)) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (piv_rew_symm hb))) ?_
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        refine .symm (.trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _))
          (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)))) ?_)
        exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
      refine .trans (.comp_congr h1 (.refl _)) ?_
      refine .trans (.rew_comp _ _ _ _ _) ?_
      refine .rew_congr _ _ ?_
      refine .trans (.interchange (.id (dualWord u₂)) (.id (dualWord u₂)) _ _) ?_
      refine .tens_congr (.id_comp _) ?_
      exact .trans (.interchange _ (cupW xs) (.id u₂) (.id u₂)) (.tens_congr (.refl _) (.id_comp _))

private theorem capW_append {O : Type} {S : BoxSig O} (u₁ u₂ : List (O × Pol)) :
    PivEq (capW (S := S) (u₁ ++ u₂))
      (.comp (capW u₁)
        (.rew (by simp [dualWord_append, List.append_assoc]) (by simp)
          (.tens (.id u₁) (.tens (capW u₂) (.id (dualWord u₁)))))) := by
  induction u₁ with
  | nil =>
      simp only [List.nil_append, capW, dualWord]
      refine .symm (.trans (.id_comp _) ?_)
      have h1 : PivEq (.tens (capW (S := S) u₂) (.id ([] : List (O × Pol))))
          (.rew (List.append_nil _).symm (List.append_nil []).symm (capW u₂)) :=
        piv_rew_symm (.tens_unit_right (capW u₂))
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) h1)) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) (.tens_unit_left (capW u₂))
  | cons x xs ih =>
      simp only [List.cons_append, capW]
      refine .trans (.comp_congr (.refl _) (.rew_congr _ _ (.tens_congr (.refl _) (.tens_congr ih (.refl _))))) ?_
      have hpull : PivEq
          (.tens (.id (S := S) [x]) (.tens (.comp (capW xs)
            (.rew (show xs ++ ((u₂ ++ dualWord u₂) ++ dualWord xs) = (xs ++ u₂) ++ dualWord (xs ++ u₂) by
                    simp [dualWord_append, List.append_assoc])
                  (show xs ++ ([] ++ dualWord xs) = xs ++ dualWord xs by simp)
              (.tens (.id xs) (.tens (capW u₂) (.id (dualWord xs)))))) (.id [dualWire x])))
          (.comp
            (.tens (.id [x]) (.tens (capW xs) (.id [dualWire x])))
            (.tens (.id [x]) (.tens
              (.rew (show xs ++ ((u₂ ++ dualWord u₂) ++ dualWord xs) = (xs ++ u₂) ++ dualWord (xs ++ u₂) by
                      simp [dualWord_append, List.append_assoc])
                    (show xs ++ ([] ++ dualWord xs) = xs ++ dualWord xs by simp)
                (.tens (.id xs) (.tens (capW u₂) (.id (dualWord xs))))) (.id [dualWire x])))) :=
        .symm (.trans (.interchange (.id [x]) (.id [x]) _ _)
          (.tens_congr (.id_comp _) (.trans (.interchange (capW xs) _ (.id [dualWire x]) (.id [dualWire x]))
            (.tens_congr (.refl _) (.id_comp _)))))
      refine .trans (.comp_congr (.refl _) (.rew_congr _ _ hpull)) ?_
      refine .trans (.comp_congr (.refl _) (.symm (.rew_comp _ (show [x] ++ ((xs ++ dualWord xs) ++ [dualWire x]) = (x :: xs) ++ dualWord (x :: xs) by simp [dualWord]) _ _ _))) ?_
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      refine .comp_congr (.refl _) ?_
      -- Reassociate `id [x] ⊗ ((id xs ⊗ (capW u₂ ⊗ id (dualWord xs))) ⊗ id [dualWire x])`
      -- to `id (x :: xs) ⊗ (capW u₂ ⊗ id (dualWord (x :: xs)))`!
      have hinner : PivEq
          (.tens (.id (S := S) [x]) (.tens
            (.rew (show xs ++ ((u₂ ++ dualWord u₂) ++ dualWord xs) = (xs ++ u₂) ++ dualWord (xs ++ u₂) by
                    simp [dualWord_append, List.append_assoc])
                  (show xs ++ ([] ++ dualWord xs) = xs ++ dualWord xs by simp)
              (.tens (.id xs) (.tens (capW u₂) (.id (dualWord xs))))) (.id [dualWire x])))
          (.rew (show [x] ++ ((xs ++ ((u₂ ++ dualWord u₂) ++ dualWord xs)) ++ [dualWire x]) =
                      [x] ++ (((xs ++ u₂) ++ dualWord (xs ++ u₂)) ++ [dualWire x]) by
                  simp [dualWord_append, List.append_assoc])
                (show [x] ++ ((xs ++ ([] ++ dualWord xs)) ++ [dualWire x]) =
                      [x] ++ ((xs ++ dualWord xs) ++ [dualWire x]) by simp)
            (.tens (.id [x]) (.tens (.tens (.id xs) (.tens (capW u₂) (.id (dualWord xs)))) (.id [dualWire x])))) := by
        have ha : PivEq
            (.tens (.rew (show xs ++ ((u₂ ++ dualWord u₂) ++ dualWord xs) = (xs ++ u₂) ++ dualWord (xs ++ u₂) by
                           simp [dualWord_append, List.append_assoc])
                         (show xs ++ ([] ++ dualWord xs) = xs ++ dualWord xs by simp)
              (.tens (.id (S := S) xs) (.tens (capW u₂) (.id (dualWord xs))))) (.id [dualWire x]))
            (.rew (show (xs ++ ((u₂ ++ dualWord u₂) ++ dualWord xs)) ++ [dualWire x] =
                        ((xs ++ u₂) ++ dualWord (xs ++ u₂)) ++ [dualWire x] by
                    simp [dualWord_append, List.append_assoc])
                  (show (xs ++ ([] ++ dualWord xs)) ++ [dualWire x] =
                        (xs ++ dualWord xs) ++ [dualWire x] by simp)
              (.tens (.tens (.id xs) (.tens (capW u₂) (.id (dualWord xs)))) (.id [dualWire x]))) := by
          refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)
        refine .trans (.tens_congr (.symm (.rew_rfl _)) ha) (.rew_tens _ _ _ _ _ _)
      refine .trans (.rew_congr _ _ hinner) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      have hgen : ∀ (dw : List (O × Pol)) (hdw : dw = dualWord xs ++ [dualWire x]),
          PivEq
            (.rew (show [x] ++ ((xs ++ ((u₂ ++ dualWord u₂) ++ dualWord xs)) ++ [dualWire x]) =
                        (x :: xs ++ u₂) ++ dualWord (x :: xs ++ u₂) by
                    simp [dualWord, List.append_assoc])
                  (show [x] ++ ((xs ++ ([] ++ dualWord xs)) ++ [dualWire x]) =
                        (x :: xs) ++ dualWord (x :: xs) by simp [dualWord])
              (.tens (.id (S := S) [x]) (.tens (.tens (.id xs) (.tens (capW u₂) (.id (dualWord xs)))) (.id [dualWire x]))))
            (.rew (show (x :: xs) ++ ((u₂ ++ dualWord u₂) ++ dw) = (x :: xs ++ u₂) ++ dualWord (x :: xs ++ u₂) by
                    simp [hdw, dualWord, List.append_assoc])
                  (show (x :: xs) ++ ([] ++ dw) = (x :: xs) ++ dualWord (x :: xs) by simp [hdw, dualWord])
              (.tens (.id (x :: xs)) (.tens (capW u₂) (.id dw)))) := by
        intro dw hdw; subst hdw
        have hop1 := piv_id_append_tens (S := S) (l₁ := [x]) (l₂ := xs) (r := dualWord xs ++ [dualWire x]) (capW u₂)
        have hop2 := piv_tens_id_append (S := S) (l := xs) (r₁ := dualWord xs) (r₂ := [dualWire x]) (capW u₂)
        refine .symm (.trans (.rew_congr _ _ (piv_rew_symm hop1)) ?_)
        refine .trans (.rew_rew _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (piv_rew_symm hop2))) ?_
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
        exact .rew_rew _ _ _ _ _
      exact hgen (dualWord (x :: xs)) (by simp [dualWord])


private theorem actTerm_word_snake_right {O : Type} (u : List (O × Pol)) :
    ∀ (l r : List (O × Pol)) (d : PlanarForest O),
      d.boundary = l ++ u ++ r →
      ForestEq
        (actTerm (l.length + u.length) (capW (dualWord u))
          (actTerm l.length (cupW (dualWord u)) d))
        d := by
  induction u with
  | nil => intro _ _ _ _; exact forestEq_refl _
  | cons x xs ih =>
      rcases x with ⟨a, p⟩
      intro l r d hb
      have hd : dualWord ((a, p) :: xs) = dualWord xs ++ [(a, p.flip)] := by simp [dualWord, dualWire]
      -- Use `cupW_append (dualWord xs) [(a, p.flip)]` and `capW_append (dualWord xs) [(a, p.flip)]` via `actTerm_sound`
      have hcup_eq := actTerm_sound (cupW_append (S := EmptySig O) (dualWord xs) [(a, p.flip)])
        l ((a, p) :: xs ++ r) d (by simpa [List.append_assoc] using hb)
      have hb_cup : (actTerm l.length (cupW (dualWord ((a, p) :: xs))) d).boundary =
          (l ++ (a, p) :: xs) ++ (dualWord ((a, p) :: xs) ++ ((a, p) :: xs)) ++ r := by
        have := actTerm_boundary (cupW (dualWord ((a, p) :: xs))) l ((a, p) :: xs ++ r) d
          (by simpa [List.append_assoc] using hb)
        simpa [dualWord_dualWord, List.append_assoc] using this
      -- Step 1: Simplify `actTerm l.length (cupW (dualWord xs ++ [(a, p.flip)])) d`
      --   = `actTerm (l.length + 1) (cupW (dualWord xs)) (insertCupAt l.length a p.flip d)`
      have hcup1 : ForestEq
          (actTerm l.length (cupW (dualWord ((a, p) :: xs))) d)
          (actTerm (l.length + 1) (cupW (dualWord xs)) (insertCupAt l.length a p.flip d)) := by
        rw [hd]
        refine forestEq_trans hcup_eq ?_
        simp only [actTerm, cupW, dualWord, dualWire]
        exact forestEq_refl _
      -- Step 2: Simplify `actTerm (l.length + 1 + xs.length) (capW (dualWord xs ++ [(a, p.flip)])) f`
      --   = `actTerm (l.length + 1 + xs.length) (capW (dualWord xs)) (applyCapAt (l.length + 1 + xs.length + xs.length) f)`
      let d1 := insertCupAt l.length a p.flip d
      let d2 := actTerm (l.length + 1) (cupW (dualWord xs)) d1
      have hd1_b : d1.boundary = (l ++ [(a, p)]) ++ [(a, p.flip), (a, p)] ++ (xs ++ r) := by
        have := insertCupAt_boundary d a p.flip (l := l) (r := (a, p) :: xs ++ r) (by simpa [List.append_assoc] using hb)
        simpa [d1, flip_flip, List.append_assoc] using this
      have hd2_b : d2.boundary =
          (l ++ [(a, p)] ++ xs) ++ (dualWord xs ++ [(a, p.flip), (a, p)]) ++ (xs ++ r) := by
        have := actTerm_boundary (cupW (dualWord xs)) (l ++ [(a, p)]) ([(a, p.flip), (a, p)] ++ xs ++ r) d1
          (by simpa [List.append_assoc] using hd1_b)
        simpa [d2, List.length_append, List.length_cons, List.length_nil, dualWord_dualWord, List.append_assoc] using this
      have hcap_eq := actTerm_sound (capW_append (S := EmptySig O) (dualWord xs) [(a, p.flip)])
        (l ++ [(a, p)] ++ xs) r d2
        (by
          have hdw : dualWord (dualWord xs ++ [(a, p.flip)]) = (a, p) :: xs := by
            rw [dualWord_append, dualWord_dualWord]
            simp [dualWord, dualWire, flip_flip]
          rw [hdw]
          simpa [List.append_assoc] using hd2_b)
      have hcap1 : ForestEq
          (actTerm (l.length + ((a, p) :: xs).length) (capW (dualWord ((a, p) :: xs))) d2)
          (actTerm (l.length + 1 + xs.length) (capW (dualWord xs))
            (applyCapAt (l.length + 1 + xs.length + xs.length) d2)) := by
        have hlen : l.length + ((a, p) :: xs).length = (l ++ [(a, p)] ++ xs).length := by
          simp [Nat.add_left_comm]
        rw [hlen, hd]
        refine forestEq_trans hcap_eq ?_
        simp only [actTerm, capW, dualWord, dualWire, List.length_append, List.length_cons,
          List.length_nil, List.length_reverse, List.length_map]
        have hidx1 : l.length + (0 + 1) + xs.length = l.length + 1 + xs.length := by omega
        rw [hidx1]
        exact forestEq_refl _
      -- Step 3: Commute `applyCapAt` past `actTerm (l.length + 1) (cupW (dualWord xs))`!
      have hcomm := actTerm_comm (cupW (dualWord xs)) (.cap (a, p.flip))
        (l ++ [(a, p)]) [] (xs ++ r) d1
        (by simpa [dualWire, flip_flip, List.append_assoc] using hd1_b)
      simp only [actTerm, List.length_append, List.length_cons, List.length_nil, Nat.add_zero,
        dualWord_length] at hcomm
      -- `hcomm` already has `xs.length + xs.length` after `simp only`
      -- Step 4: `applyCapAt (l.length + 1) (insertCupAt l.length a p.flip d)` ≈ `d` by `snake_right_forest`!
      have hlt : l.length < d.boundary.length := by rw [hb]; simp
      have hget : d.boundary[l.length]'hlt = (a, p) := by
        have h' : d.boundary = l ++ (a, p) :: (xs ++ r) := by simpa [List.append_assoc] using hb
        simp only [h']
        rw [List.getElem_append_right (by omega)]; simp
      have hsn := snake_right_forest l.length a p d hlt hget
      -- Step 5: Combine and apply `ih`!
      refine forestEq_trans (actTerm_congr (capW (dualWord ((a, p) :: xs))) _ hcup1) ?_
      refine forestEq_trans hcap1 ?_
      have hidx_eq : l.length + 1 + xs.length + xs.length = l.length + 1 + (xs.length + xs.length) := by omega
      rw [hidx_eq]
      refine forestEq_trans (actTerm_congr (capW (dualWord xs)) _ hcomm) ?_
      refine forestEq_trans (actTerm_congr (capW (dualWord xs)) _ (actTerm_congr (cupW (dualWord xs)) _ hsn)) ?_
      have hih := ih (l ++ [(a, p)]) r d (by simpa [List.append_assoc] using hb)
      simpa [List.length_append, List.length_cons, List.length_nil] using hih

private theorem word_snake_right {O : Type} {S : BoxSig O} (u : List (O × Pol)) :
    PivEq
      (.comp
        (.rew (show u ++ (dualWord u ++ dualWord (dualWord u)) = (u ++ dualWord u) ++ u by simp [dualWord_dualWord, List.append_assoc])
          (List.append_nil u)
          (.tens (.id u) (capW (S := S) (dualWord u))))
        (.rew (List.nil_append u)
          (show (dualWord (dualWord u) ++ dualWord u) ++ u = (u ++ dualWord u) ++ u by simp [dualWord_dualWord])
          (.tens (cupW (dualWord u)) (.id u))))
      (.id u) := by
  let lhs : PivTerm O (EmptySig O) u u :=
    .comp
      (.rew (show u ++ (dualWord u ++ dualWord (dualWord u)) = (u ++ dualWord u) ++ u by simp [dualWord_dualWord, List.append_assoc])
            (List.append_nil u)
        (.tens (.id u) (capW (dualWord u))))
      (.rew (List.nil_append u)
            (show (dualWord (dualWord u) ++ dualWord u) ++ u = (u ++ dualWord u) ++ u by simp [dualWord_dualWord])
        (.tens (cupW (dualWord u)) (.id u)))
  have heval : ForestEq (evalPlanar lhs) (evalPlanar (.id u)) := by
    unfold evalPlanar lhs
    simp only [actTerm]
    have hb : (idForest u).boundary = dualWord u ++ u ++ [] := by simp [idForest_boundary]
    have h := actTerm_word_snake_right u (dualWord u) [] (idForest u) hb
    simpa [dualWord_length] using h
  have hp := evalPlanar_complete heval
  have hemb := embedEmpty_pivEq (S := S) hp
  simpa [lhs, embedEmpty, embedEmpty_cupW, embedEmpty_capW] using hemb

private theorem word_snake_right_of_eq {O : Type} {S : BoxSig O} {u u' : List (O × Pol)}
    (h : dualWord u = u') :
    PivEq
      (.comp
        (.rew (show u ++ (u' ++ dualWord u') = u ++ (u' ++ u) by simp [← h, dualWord_dualWord])
              (List.append_nil u)
          (.tens (.id u) (capW (S := S) u')))
        (.rew (List.nil_append u)
              (show (dualWord u' ++ u') ++ u = u ++ (u' ++ u) by simp [← h, dualWord_dualWord, List.append_assoc])
          (.tens (cupW u') (.id u))))
      (.id u) := by
  subst h
  have hsn := word_snake_right (S := S) u
  refine .trans ?_ hsn
  refine .trans (.comp_congr
    (.symm (.rew_rew (show u ++ (dualWord u ++ dualWord (dualWord u)) = (u ++ dualWord u) ++ u by simp [dualWord_dualWord, List.append_assoc])
                     (List.append_nil u) (List.append_assoc u (dualWord u) u) rfl _))
    (.symm (.rew_rew (List.nil_append u)
                     (show (dualWord (dualWord u) ++ dualWord u) ++ u = (u ++ dualWord u) ++ u by simp [dualWord_dualWord])
                     rfl (List.append_assoc u (dualWord u) u) _))) ?_
  exact .trans (.rew_comp rfl (List.append_assoc u (dualWord u) u) rfl _ _) (.rew_rfl _)

private theorem leftMate_id {O : Type} {S : BoxSig O} (w : List (O × Pol)) :
    PivEq (leftMate (S := S) (.id w)) (.id (dualWord w)) := by
  unfold leftMate
  have hid : PivEq (.tens (.id (dualWord w)) (.tens (.id w) (.id (dualWord w))) : PivTerm O S _ _)
      (.id (dualWord w ++ (w ++ dualWord w))) :=
    .trans (.tens_congr (.refl _) (.tens_id w (dualWord w))) (.tens_id (dualWord w) (w ++ dualWord w))
  refine .trans (.comp_congr (.refl _) (.trans (.comp_congr hid (.refl _)) (.id_comp _))) ?_
  have hsn := word_snake_right (S := S) (dualWord w)
  -- `word_snake_right (dualWord w)` has `cupW (dualWord (dualWord w))` and `capW (dualWord (dualWord w))`
  exact word_snake_right_of_eq (dualWord_dualWord w)

private theorem word_snake_left_of_eq {O : Type} {S : BoxSig O} {u u' : List (O × Pol)}
    (h : dualWord u = u') :
    PivEq
      (.comp
        (.rew (show (u ++ dualWord u) ++ u = (u ++ u') ++ u by simp [h]) (List.nil_append u)
          (.tens (capW (S := S) u) (.id u)))
        (.rew (List.append_nil u)
              (show u ++ (dualWord u ++ u) = (u ++ u') ++ u by simp [h, List.append_assoc])
          (.tens (.id u) (cupW u))))
      (.id u) := by
  subst h
  have hsn := word_snake_left (S := S) u
  refine .trans ?_ hsn
  refine .trans (.comp_congr
    (.symm (.rew_rew (List.append_assoc u (dualWord u) u) (List.nil_append u)
                     (List.append_assoc u (dualWord u) u).symm rfl _))
    (.symm (.rew_rew (List.append_nil u) rfl
                     rfl (List.append_assoc u (dualWord u) u).symm _))) ?_
  exact .trans (.rew_comp rfl (List.append_assoc u (dualWord u) u).symm rfl _ _) (.rew_rfl _)

private theorem rightMate_id {O : Type} {S : BoxSig O} (w : List (O × Pol)) :
    PivEq (rightMate (S := S) (.id w)) (.id (dualWord w)) := by
  unfold rightMate
  have hid : PivEq (.tens (.tens (.id (dualWord w)) (.id w)) (.id (dualWord w)) : PivTerm O S _ _)
      (.id ((dualWord w ++ w) ++ dualWord w)) :=
    .trans (.tens_congr (.tens_id (dualWord w) w) (.refl _)) (.tens_id (dualWord w ++ w) (dualWord w))
  refine .trans (.comp_congr (.refl _) (.trans (.comp_congr hid (.refl _)) (.id_comp _))) ?_
  exact word_snake_left_of_eq (dualWord_dualWord w)


private theorem piv_slide_state_left {O : Type} {S : BoxSig O} {a b c : List (O × Pol)}
    (s : PivTerm O S [] a) (k : PivTerm O S b c) :
    PivEq
      (.comp (.rew (List.nil_append c) rfl (.tens s (.id c))) k)
      (.comp (.tens (.id a) k) (.rew (List.nil_append b) rfl (.tens s (.id b)))) := by
  refine .trans (.comp_congr (.refl _) (.symm (.tens_unit_left k))) ?_
  refine .trans (.rew_comp (List.nil_append b) (List.nil_append c) rfl (.tens s (.id c)) (.tens (.id []) k)) ?_
  refine .trans (.rew_congr _ _ (.interchange s (.id []) (.id c) k)) ?_
  refine .trans (.rew_congr _ _ (.tens_congr (.comp_id s) (.id_comp k))) ?_
  refine .trans (.rew_congr _ _ (piv_tens_split_l s k)) ?_
  refine .trans (.symm (.rew_comp (List.nil_append b) rfl rfl (.tens (.id a) k) (.tens s (.id b)))) ?_
  exact .comp_congr (.rew_rfl _) (.refl _)

private theorem piv_slide_state_right {O : Type} {S : BoxSig O} {a b c : List (O × Pol)}
    (k : PivTerm O S b c) (s : PivTerm O S [] a) :
    PivEq
      (.comp (.rew (List.append_nil c) rfl (.tens (.id c) s)) k)
      (.comp (.tens k (.id a)) (.rew (List.append_nil b) rfl (.tens (.id b) s))) := by
  refine .trans (.comp_congr (.refl _) (.symm (.tens_unit_right k))) ?_
  refine .trans (.rew_comp (List.append_nil b) (List.append_nil c) rfl (.tens (.id c) s) (.tens k (.id []))) ?_
  refine .trans (.rew_congr _ _ (.interchange (.id c) k s (.id []))) ?_
  refine .trans (.rew_congr _ _ (.tens_congr (.id_comp k) (.comp_id s))) ?_
  refine .trans (.rew_congr _ _ (piv_tens_split_r k s)) ?_
  refine .trans (.symm (.rew_comp (List.append_nil b) rfl rfl (.tens k (.id a)) (.tens (.id b) s))) ?_
  exact .comp_congr (.rew_rfl _) (.refl _)

/-- Part (5a): Contravariant functoriality of `leftMate` on composition. -/
private theorem leftMate_comp {O : Type} {S : BoxSig O} {u v w : List (O × Pol)}
    (g : PivTerm O S v w) (f : PivTerm O S u v) :
    PivEq (leftMate (.comp g f)) (.comp (leftMate f) (leftMate g)) := by
  -- Start from RHS = `leftMate f ∘ leftMate g` and reduce to LHS = `leftMate (g ∘ f)`
  refine .symm ?_
  unfold leftMate
  -- Step 1: Slide `cupW u ⊗ id (dualWord v)` past `leftMate g` via `piv_slide_state_left`!
  let L_g : PivTerm O S (dualWord w) (dualWord v) :=
    .comp (.rew rfl (List.append_nil (dualWord v)) (.tens (.id (dualWord v)) (capW w)))
      (.comp (.tens (.id (dualWord v)) (.tens g (.id (dualWord w))))
        (.rew rfl (List.append_assoc (dualWord v) v (dualWord w)) (.tens (cupW v) (.id (dualWord w)))))
  change PivEq
    (.comp (.comp (.rew rfl (List.append_nil (dualWord u)) (.tens (.id (dualWord u)) (capW v)))
      (.comp (.tens (.id (dualWord u)) (.tens f (.id (dualWord v))))
        (.rew rfl (List.append_assoc (dualWord u) u (dualWord v)) (.tens (cupW u) (.id (dualWord v)))))) L_g)
    (.comp (.rew rfl (List.append_nil (dualWord u)) (.tens (.id (dualWord u)) (capW w)))
      (.comp (.tens (.id (dualWord u)) (.tens (.comp g f) (.id (dualWord w))))
        (.rew rfl (List.append_assoc (dualWord u) u (dualWord w)) (.tens (cupW u) (.id (dualWord w))))))
  -- Associate to isolate `(rew _ _ (cupW u ⊗ id (dualWord v))) ∘ L_g`
  refine .trans (.comp_assoc _ _ L_g) ?_
  refine .trans (.comp_congr (.refl _) (.comp_assoc _ _ L_g)) ?_
  have hslide_cup : PivEq
      (.comp (.rew rfl (List.append_assoc (dualWord u) u (dualWord v)) (.tens (cupW u) (.id (dualWord v)))) L_g)
      (.comp (.rew (List.append_assoc (dualWord u) u (dualWord w)) (List.append_assoc (dualWord u) u (dualWord v))
                (.tens (.id (dualWord u ++ u)) L_g))
        (.rew rfl (List.append_assoc (dualWord u) u (dualWord w)) (.tens (cupW u) (.id (dualWord w))))) := by
    have hs := piv_slide_state_left (cupW u) L_g
    refine .trans (.comp_congr (.symm (.rew_rew (List.nil_append (dualWord v)) rfl rfl (List.append_assoc (dualWord u) u (dualWord v)) _)) (.refl _)) ?_
    refine .trans (piv_rew_comp_l rfl (List.append_assoc (dualWord u) u (dualWord v)) _ L_g) ?_
    refine .trans (.rew_congr rfl _ (.comp_congr (.refl _) (.rew_rfl _))) ?_
    refine .trans (.rew_congr rfl _ hs) ?_
    refine .trans (.symm (.rew_comp rfl (List.append_assoc (dualWord u) u (dualWord w)) (List.append_assoc (dualWord u) u (dualWord v)) _ _)) ?_
    exact .comp_congr (.refl _) (.rew_rew _ _ _ _ _)
  refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) hslide_cup)) ?_
  refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  refine .trans ?_ (.comp_assoc _ _ _)
  refine .comp_congr ?_ (.refl _)
  -- Now we have:
  --   `(id u* ⊗ capW v) ∘ (id u* ⊗ (f ⊗ id v*)) ∘ (id (u* ++ u) ⊗ L_g)`
  -- Rewrite `id (u* ++ u) ⊗ L_g` as `id u* ⊗ (id u ⊗ L_g)` and pull `id u*` outside!
  have h_u_out : PivEq
      (.rew (List.append_assoc (dualWord u) u (dualWord w)) (List.append_assoc (dualWord u) u (dualWord v))
        (.tens (.id (dualWord u ++ u)) L_g))
      (.tens (.id (dualWord u)) (.tens (.id u) L_g)) := by
    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.tens_id (dualWord u) u)) (.refl _))) ?_
    exact .tens_assoc (.id (dualWord u)) (.id u) L_g
  refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) h_u_out)) ?_
  -- Combine all three under `id (dualWord u) ⊗ _`!
  have h_merge_u : ∀ {a b c : List (O × Pol)} (p : PivTerm O S b c) (q : PivTerm O S a b),
      PivEq (.comp (.tens (.id (dualWord u)) p) (.tens (.id (dualWord u)) q))
        (.tens (.id (dualWord u)) (.comp p q)) := fun p q =>
    .trans (.interchange (.id (dualWord u)) (.id (dualWord u)) p q) (.tens_congr (.id_comp _) (.refl _))
  refine .trans (.comp_congr (.refl _) (h_merge_u _ _)) ?_
  refine .trans (piv_rew_comp_l rfl (List.append_nil (dualWord u)) _ _) ?_
  refine .trans (.rew_congr rfl _ (.comp_congr (.refl _) (.rew_rfl _))) ?_
  refine .trans (.rew_congr rfl _ (h_merge_u _ _)) ?_
  -- Goal now reduces to showing inside `id (dualWord u) ⊗ _`:
  --   `capW v ∘ (f ⊗ id v*) ∘ (id u ⊗ L_g) = capW w ∘ ((g ∘ f) ⊗ id w*)`!
  have hcore : PivEq
      (.comp (capW v) (.comp (.tens f (.id (dualWord v))) (.tens (.id u) L_g)))
      (.comp (capW w) (.tens (.comp g f) (.id (dualWord w)))) := by
    -- First commute `(f ⊗ id v*)` past `(id u ⊗ L_g)` to `(id v ⊗ L_g) ∘ (f ⊗ id w*)`:
    have hcomm_f : PivEq
        (.comp (.tens f (.id (dualWord v))) (.tens (.id u) L_g))
        (.comp (.tens (.id v) L_g) (.tens f (.id (dualWord w)))) :=
      .trans (.interchange f (.id u) (.id (dualWord v)) L_g)
        (.trans (.tens_congr (.comp_id f) (.id_comp L_g))
          (.symm (.trans (.interchange (.id v) f L_g (.id (dualWord w)))
            (.tens_congr (.id_comp f) (.comp_id L_g)))))
    refine .trans (.comp_congr (.refl _) hcomm_f) ?_
    refine .trans (.symm (.comp_assoc _ _ _)) ?_
    -- Now expand `id v ⊗ L_g` into 3 layers and slide `capW v` down through `capW w` and `g` to hit `cupW v`!
    have hLg : PivEq
        (.tens (.id v) L_g)
        (.comp
          (.tens (.id v) (.rew rfl (List.append_nil (dualWord v)) (.tens (.id (dualWord v)) (capW w))))
          (.comp
            (.tens (.id v) (.tens (.id (dualWord v)) (.tens g (.id (dualWord w)))))
            (.tens (.id v) (.rew rfl (List.append_assoc (dualWord v) v (dualWord w)) (.tens (cupW v) (.id (dualWord w))))))) := by
      have hA : PivEq (.tens (.id v) L_g)
          (.comp (.tens (.id v) (.rew rfl (List.append_nil (dualWord v)) (.tens (.id (dualWord v)) (capW w))))
            (.tens (.id v) (.comp (.tens (.id (dualWord v)) (.tens g (.id (dualWord w))))
              (.rew rfl (List.append_assoc (dualWord v) v (dualWord w)) (.tens (cupW v) (.id (dualWord w))))))) :=
        .symm (.trans (.interchange (.id v) (.id v) _ _) (.tens_congr (.id_comp _) (.refl _)))
      refine .trans hA (.comp_congr (.refl _) ?_)
      exact .symm (.trans (.interchange (.id v) (.id v) _ _) (.tens_congr (.id_comp _) (.refl _)))
    -- Show `capW v ∘ (id v ⊗ L_g) = capW w ∘ (g ⊗ id w*)`!
    have h_cap_Lg : PivEq (.comp (capW v) (.tens (.id v) L_g))
        (.comp (capW w) (.tens g (.id (dualWord w)))) := by
      refine .trans (.comp_congr (.refl _) hLg) ?_
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      -- Step A: `capW v ∘ (id v ⊗ (id v* ⊗ capW w)) = capW w ∘ (capW v ⊗ id (w ++ w*))`!
      have hA : PivEq
          (.comp (capW (S := S) v) (.tens (.id v) (.rew rfl (List.append_nil (dualWord v)) (.tens (.id (dualWord v)) (capW w)))))
          (.comp (capW w)
            (.rew (List.append_assoc v (dualWord v) (w ++ dualWord w)) (List.nil_append (w ++ dualWord w))
              (.tens (capW v) (.id (w ++ dualWord w))))) := by
        have ht : PivEq
            (.tens (.id (S := S) v) (.rew rfl (List.append_nil (dualWord v)) (.tens (.id (dualWord v)) (capW w))))
            (.rew (List.append_assoc v (dualWord v) (w ++ dualWord w)) (List.append_nil (v ++ dualWord v))
              (.tens (.id (v ++ dualWord v)) (capW w))) := by
          refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) ?_
          refine .trans (.rew_tens _ _ _ _ _ _) ?_
          refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id v) (.id (dualWord v)) (capW w)))) ?_
          refine .trans (.rew_rew _ _ _ _ _) ?_
          exact .rew_congr _ _ (.tens_congr (.tens_id v (dualWord v)) (.refl _))
        refine .trans (.comp_congr (.refl _) ht) ?_
        -- `capW v ∘ (id (v ++ v*) ⊗ capW w) = capW w ∘ (capW v ⊗ id (w ++ w*))`
        refine .trans (piv_rew_comp_r (List.append_assoc v (dualWord v) (w ++ dualWord w)) (List.append_nil (v ++ dualWord v)) (capW v) _) ?_
        have h1 : PivEq (.comp (.rew (List.append_nil (v ++ dualWord v)).symm rfl (capW (S := S) v)) (.tens (.id (v ++ dualWord v)) (capW w)))
            (.comp (capW w) (.rew (List.append_assoc v (dualWord v) (w ++ dualWord w)).symm (List.nil_append (w ++ dualWord w))
              (.rew (List.append_assoc v (dualWord v) (w ++ dualWord w)) rfl (.tens (capW v) (.id (w ++ dualWord w)))))) := by
          -- Wait: `capW v : v ++ v* → []`, `capW w : w ++ w* → []`.
          -- `(capW v ⊗ id []) ∘ (id (v ++ v*) ⊗ capW w) = capW v ⊗ capW w = (id [] ⊗ capW w) ∘ (capW v ⊗ id (w ++ w*))`!
          have hmid : PivEq
              (.comp (.tens (capW (S := S) v) (.id [])) (.tens (.id (v ++ dualWord v)) (capW w)))
              (.comp (.tens (.id []) (capW w)) (.tens (capW v) (.id (w ++ dualWord w)))) :=
            .trans (.symm (piv_tens_split_r (capW v) (capW w))) (piv_tens_split_l (capW v) (capW w))
          refine .trans (.comp_congr (.symm (piv_rew_symm (.tens_unit_right (capW v)))) (.refl _)) ?_
          refine .trans hmid ?_
          refine .trans (.symm (.rew_rfl _)) ?_
          refine .trans (.symm (.rew_comp rfl (List.nil_append (w ++ dualWord w)) (List.nil_append []) _ _)) ?_
          refine .comp_congr (.tens_unit_left (capW w)) ?_
          exact .symm (.rew_rew _ _ _ _ _)
        refine .trans (.rew_congr _ _ h1) ?_
        refine .trans (.symm (.rew_comp _ rfl rfl _ _)) ?_
        refine .comp_congr (.rew_rfl _) ?_
        exact .trans (.rew_rew _ _ _ _ _) (.rew_rew _ _ _ _ _)
      refine .trans (.comp_congr hA (.refl _)) ?_
      refine .trans (.comp_assoc _ _ _) ?_
      refine .comp_congr (.refl _) ?_
      -- Step B: Commute `capW v ⊗ id (w ++ w*)` past `id v ⊗ (id v* ⊗ (g ⊗ id w*))`!
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      have hB : PivEq
          (.comp
            (.rew (List.append_assoc v (dualWord v) (w ++ dualWord w)) (List.nil_append (w ++ dualWord w))
              (.tens (capW v) (.id (w ++ dualWord w))))
            (.tens (.id v) (.tens (.id (dualWord v)) (.tens g (.id (dualWord w))))))
          (.comp (.tens g (.id (dualWord w)))
            (.rew (List.append_assoc v (dualWord v) (v ++ dualWord w)) (List.nil_append (v ++ dualWord w))
              (.tens (capW v) (.id (v ++ dualWord w))))) := by
        have ht : PivEq (.tens (.id v) (.tens (.id (dualWord v)) (.tens g (.id (dualWord w)))))
            (.rew (List.append_assoc v (dualWord v) (v ++ dualWord w)) (List.append_assoc v (dualWord v) (w ++ dualWord w))
              (.tens (.id (v ++ dualWord v)) (.tens g (.id (dualWord w))))) := by
          refine .trans (.symm (.tens_assoc (.id v) (.id (dualWord v)) (.tens g (.id (dualWord w))))) ?_
          exact .rew_congr _ _ (.tens_congr (.tens_id v (dualWord v)) (.refl _))
        refine .trans (.comp_congr (.refl _) ht) ?_
        refine .trans (.rew_comp _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.interchange (capW v) (.id (v ++ dualWord v)) (.id (w ++ dualWord w)) (.tens g (.id (dualWord w))))) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.comp_id _) (.id_comp _))) ?_
        refine .trans (.rew_congr _ _ (piv_tens_split_l (capW v) (.tens g (.id (dualWord w))))) ?_
        refine .trans (.symm (.rew_comp _ (List.nil_append (v ++ dualWord w)) (List.nil_append (w ++ dualWord w)) _ _)) ?_
        exact .comp_congr (.tens_unit_left _) (.refl _)
      refine .trans (.comp_congr hB (.refl _)) ?_
      refine .trans (.comp_assoc _ _ _) ?_
      refine .trans (.comp_congr (.refl _) ?_) (.comp_id _)
      -- Step C: `(capW v ⊗ id (v ++ w*)) ∘ (id v ⊗ (cupW v ⊗ id w*)) = id (v ++ w*)` by `word_snake_left v`!
      have hC1 : PivEq
          (.tens (capW (S := S) v) (.id (v ++ dualWord w)))
          (.rew (show (v ++ (dualWord v ++ v)) ++ dualWord w = (v ++ dualWord v) ++ (v ++ dualWord w) by
                  simp [List.append_assoc])
                (show v ++ dualWord w = [] ++ (v ++ dualWord w) by simp)
            (.tens (.rew (List.append_assoc v (dualWord v) v) (List.nil_append v) (.tens (capW v) (.id v))) (.id (dualWord w)))) := by
        refine .trans (.tens_congr (.refl _) (.symm (.tens_id v (dualWord w)))) ?_
        refine .trans (.symm (.tens_assoc (capW v) (.id v) (.id (dualWord w)))) ?_
        refine .symm (.trans (.rew_congr _ _ (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _))) (.rew_rew _ _ _ _ _))
      have hC2 : PivEq
          (.tens (.id (S := S) v) (.rew rfl (List.append_assoc (dualWord v) v (dualWord w)) (.tens (cupW v) (.id (dualWord w)))))
          (.rew (show v ++ dualWord w = v ++ ([] ++ dualWord w) by simp)
                (show (v ++ (dualWord v ++ v)) ++ dualWord w = v ++ (dualWord v ++ (v ++ dualWord w)) by
                  simp [List.append_assoc])
            (.tens (.rew (List.append_nil v) rfl (.tens (.id v) (cupW v))) (.id (dualWord w)))) := by
        refine .trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) ?_
        refine .trans (.rew_tens _ _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id v) (cupW v) (.id (dualWord w))))) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        exact .symm (.trans (.rew_congr _ _ (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _))) (.rew_rew _ _ _ _ _))
      refine .trans (.comp_congr (.trans (.rew_congr _ _ hC1) (.rew_rew _ _ _ _ _)) hC2) ?_
      refine .trans (.rew_comp _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.interchange _ _ (.id (dualWord w)) (.id (dualWord w)))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (word_snake_left (S := S) v) (.id_comp _))) ?_
      exact .trans (.rew_congr _ _ (.tens_id v (dualWord w))) (piv_rew_id _)
    refine .trans (.comp_congr h_cap_Lg (.refl _)) ?_
    refine .trans (.comp_assoc _ _ _) ?_
    refine .comp_congr (.refl _) ?_
    exact .trans (.interchange g f (.id (dualWord w)) (.id (dualWord w))) (.tens_congr (.refl _) (.id_comp _))
  refine .trans (.rew_congr rfl _ (.tens_congr (.refl _) hcore)) ?_
  refine .trans (.rew_congr rfl _ (.symm (h_merge_u _ _))) ?_
  refine .trans (.symm (.rew_comp rfl rfl (List.append_nil (dualWord u)) _ _)) ?_
  exact .comp_congr (.refl _) (.rew_rfl _)

/-- Contravariant functoriality of `rightMate` on composition. -/
private theorem rightMate_comp {O : Type} {S : BoxSig O} {u v w : List (O × Pol)}
    (g : PivTerm O S v w) (f : PivTerm O S u v) :
    PivEq (rightMate (.comp g f)) (.comp (rightMate f) (rightMate g)) := by
  refine .symm ?_
  unfold rightMate
  let R_g : PivTerm O S (dualWord w) (dualWord v) :=
    .comp (.rew (by rw [dualWord_dualWord w]) rfl (.tens (capW (dualWord w)) (.id (dualWord v))))
      (.comp (.tens (.tens (.id (dualWord w)) g) (.id (dualWord v)))
        (.rew (List.append_nil (dualWord w)) (by rw [dualWord_dualWord v, List.append_assoc])
          (.tens (.id (dualWord w)) (cupW (dualWord v)))))
  change PivEq
    (.comp (.comp (.rew (by rw [dualWord_dualWord v]) rfl (.tens (capW (dualWord v)) (.id (dualWord u))))
      (.comp (.tens (.tens (.id (dualWord v)) f) (.id (dualWord u)))
        (.rew (List.append_nil (dualWord v)) (by rw [dualWord_dualWord u, List.append_assoc])
          (.tens (.id (dualWord v)) (cupW (dualWord u)))))) R_g)
    (.comp (.rew (by rw [dualWord_dualWord w]) rfl (.tens (capW (dualWord w)) (.id (dualWord u))))
      (.comp (.tens (.tens (.id (dualWord w)) (.comp g f)) (.id (dualWord u)))
        (.rew (List.append_nil (dualWord w)) (by rw [dualWord_dualWord u, List.append_assoc])
          (.tens (.id (dualWord w)) (cupW (dualWord u))))))
  refine .trans (.comp_assoc _ _ R_g) ?_
  refine .trans (.comp_congr (.refl _) (.comp_assoc _ _ R_g)) ?_
  have hslide_cup : PivEq
      (.comp (.rew (List.append_nil (dualWord v))
            (show dualWord v ++ (dualWord (dualWord u) ++ dualWord u) = (dualWord v ++ u) ++ dualWord u by simp [dualWord_dualWord, List.append_assoc])
          (.tens (.id (dualWord v)) (cupW (dualWord u)))) R_g)
      (.comp (.rew (show dualWord w ++ (dualWord (dualWord u) ++ dualWord u) = (dualWord w ++ u) ++ dualWord u by simp [dualWord_dualWord, List.append_assoc])
            (show dualWord v ++ (dualWord (dualWord u) ++ dualWord u) = (dualWord v ++ u) ++ dualWord u by simp [dualWord_dualWord, List.append_assoc])
          (.tens R_g (.id (dualWord (dualWord u) ++ dualWord u))))
        (.rew (List.append_nil (dualWord w))
            (show dualWord w ++ (dualWord (dualWord u) ++ dualWord u) = (dualWord w ++ u) ++ dualWord u by simp [dualWord_dualWord, List.append_assoc])
          (.tens (.id (dualWord w)) (cupW (dualWord u))))) := by
    have hs := piv_slide_state_right R_g (cupW (dualWord u))
    have hmid_v : dualWord v ++ (dualWord (dualWord u) ++ dualWord u) = (dualWord v ++ u) ++ dualWord u := by simp [dualWord_dualWord, List.append_assoc]
    have hmid_w : dualWord w ++ (dualWord (dualWord u) ++ dualWord u) = (dualWord w ++ u) ++ dualWord u := by simp [dualWord_dualWord, List.append_assoc]
    refine .trans (.comp_congr (.symm (.rew_rew (List.append_nil (dualWord v)) rfl rfl hmid_v _)) (.refl _)) ?_
    refine .trans (piv_rew_comp_l rfl hmid_v _ R_g) ?_
    refine .trans (.rew_congr rfl _ (.comp_congr (.refl _) (.rew_rfl _))) ?_
    refine .trans (.rew_congr rfl _ hs) ?_
    refine .trans (.symm (.rew_comp rfl hmid_w hmid_v _ _)) ?_
    exact .comp_congr (.refl _) (.rew_rew _ _ _ _ _)
  refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) hslide_cup)) ?_
  refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  refine .trans ?_ (.comp_assoc _ _ _)
  refine .comp_congr ?_ (.refl _)
  have h_u_out : PivEq
      (.rew (by rw [dualWord_dualWord u, List.append_assoc]) (by rw [dualWord_dualWord u, List.append_assoc])
        (.tens R_g (.id (dualWord (dualWord u) ++ dualWord u))))
      (.tens (.tens R_g (.id u)) (.id (dualWord u))) := by
    refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.tens_id (dualWord (dualWord u)) (dualWord u))))) ?_
    refine .trans (.rew_congr _ _ (.symm (.tens_assoc R_g (.id (dualWord (dualWord u))) (.id (dualWord u))))) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    have hgen : ∀ (u' : List (O × Pol)) (hu' : u' = u),
        PivEq (.rew (by rw [hu']) (by rw [hu']) (.tens (.tens R_g (.id u')) (.id (dualWord u))))
          (.tens (.tens R_g (.id u)) (.id (dualWord u))) := by
      intro _ hu'; subst hu'; exact .rew_rfl _
    exact hgen (dualWord (dualWord u)) (dualWord_dualWord u)
  refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) h_u_out)) ?_
  have h_merge_u : ∀ {a b c : List (O × Pol)} (p : PivTerm O S b c) (q : PivTerm O S a b),
      PivEq (.comp (.tens p (.id (dualWord u))) (.tens q (.id (dualWord u))))
        (.tens (.comp p q) (.id (dualWord u))) := fun p q =>
    .trans (.interchange p q (.id (dualWord u)) (.id (dualWord u))) (.tens_congr (.refl _) (.id_comp _))
  refine .trans (.comp_congr (.refl _) (h_merge_u _ _)) ?_
  -- Push `capW (dualWord v)` directly into the first factor of `⊗ id (dualWord u)`:
  have hcore : PivEq
      (.comp (.rew (by rw [dualWord_dualWord v]) rfl (capW (dualWord v)))
        (.comp (.tens (.id (dualWord v)) f) (.tens R_g (.id u))))
      (.comp (.rew (by rw [dualWord_dualWord w]) rfl (capW (dualWord w)))
        (.tens (.id (dualWord w)) (.comp g f))) := by
    have hcomm_f : PivEq
        (.comp (.tens (.id (dualWord v)) f) (.tens R_g (.id u)))
        (.comp (.tens R_g (.id v)) (.tens (.id (dualWord w)) f)) :=
      .trans (.interchange (.id (dualWord v)) R_g f (.id u))
        (.trans (.tens_congr (.id_comp R_g) (.comp_id f))
          (.symm (.trans (.interchange R_g (.id (dualWord w)) (.id v) f)
            (.tens_congr (.comp_id R_g) (.id_comp f)))))
    refine .trans (.comp_congr (.refl _) hcomm_f) ?_
    refine .trans (.symm (.comp_assoc _ _ _)) ?_
    -- Show `capW (dualWord v) ∘ (R_g ⊗ id v) = capW (dualWord w) ∘ (id w* ⊗ g)`!
    have hRg : PivEq (.tens R_g (.id v))
        (.comp
          (.tens (.rew (by rw [dualWord_dualWord w]) rfl (.tens (capW (dualWord w)) (.id (dualWord v)))) (.id v))
          (.comp
            (.tens (.tens (.tens (.id (dualWord w)) g) (.id (dualWord v))) (.id v))
            (.tens (.rew (List.append_nil (dualWord w)) (by rw [dualWord_dualWord v, List.append_assoc])
              (.tens (.id (dualWord w)) (cupW (dualWord v)))) (.id v)))) := by
      have hA : PivEq (.tens R_g (.id v))
          (.comp (.tens (.rew (by rw [dualWord_dualWord w]) rfl (.tens (capW (dualWord w)) (.id (dualWord v)))) (.id v))
            (.tens (.comp (.tens (.tens (.id (dualWord w)) g) (.id (dualWord v)))
              (.rew (List.append_nil (dualWord w)) (by rw [dualWord_dualWord v, List.append_assoc])
                (.tens (.id (dualWord w)) (cupW (dualWord v))))) (.id v))) :=
        .symm (.trans (.interchange _ _ (.id v) (.id v)) (.tens_congr (.refl _) (.id_comp _)))
      refine .trans hA (.comp_congr (.refl _) ?_)
      exact .symm (.trans (.interchange _ _ (.id v) (.id v)) (.tens_congr (.refl _) (.id_comp _)))
    have h_cap_Rg : PivEq
        (.comp (.rew (by rw [dualWord_dualWord v]) rfl (capW (dualWord v))) (.tens R_g (.id v)))
        (.comp (.rew (by rw [dualWord_dualWord w]) rfl (capW (dualWord w))) (.tens (.id (dualWord w)) g)) := by
      refine .trans (.comp_congr (.refl _) hRg) ?_
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      -- Step A: `capW (dualWord v) ∘ ((capW (dualWord w) ⊗ id v*) ⊗ id v) = capW (dualWord w) ∘ (id (w* ++ w) ⊗ capW (dualWord v))`
      have hA : PivEq
          (.comp (.rew (by simp [dualWord_dualWord]) rfl (capW (S := S) (dualWord v)))
            (.tens (.rew (by rw [dualWord_dualWord w]) rfl (.tens (capW (dualWord w)) (.id (dualWord v)))) (.id v)))
          (.comp (.rew (by rw [dualWord_dualWord w]) rfl (capW (dualWord w)))
            (.rew (by simp [dualWord_dualWord, List.append_assoc]) (List.append_nil (dualWord w ++ w))
              (.tens (.id (dualWord w ++ w)) (capW (dualWord v))))) := by
        have ht : PivEq
            (.tens (.rew (by rw [dualWord_dualWord w]) rfl (.tens (capW (S := S) (dualWord w)) (.id (dualWord v)))) (.id v))
            (.rew (show (dualWord w ++ dualWord (dualWord w)) ++ (dualWord v ++ v) = ((dualWord w ++ w) ++ dualWord v) ++ v by
                    simp [dualWord_dualWord, List.append_assoc])
                  (show [] ++ (dualWord v ++ v) = ([] ++ dualWord v) ++ v by simp)
              (.tens (capW (dualWord w)) (.id (dualWord v ++ v)))) := by
          refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) ?_
          refine .trans (.rew_tens _ _ _ _ _ _) ?_
          refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (capW (dualWord w)) (.id (dualWord v)) (.id v))) ?_
          refine .trans (.rew_rew _ _ _ _ _) ?_
          exact .rew_congr _ _ (.tens_congr (.refl _) (.tens_id (dualWord v) v))
        refine .trans (.comp_congr (.refl _) ht) ?_
        have hmid_gen : ∀ (v' w' : List (O × Pol)) (hv' : dualWord (dualWord v) = v') (hw' : dualWord (dualWord w) = w'),
            PivEq
              (.comp (.rew (show dualWord v ++ dualWord (dualWord v) = dualWord v ++ v' by rw [hv']) rfl (capW (S := S) (dualWord v)))
                (.rew (show (dualWord w ++ dualWord (dualWord w)) ++ (dualWord v ++ v') = ((dualWord w ++ w') ++ dualWord v) ++ v' by
                        simp [hw', List.append_assoc])
                      (show [] ++ (dualWord v ++ v') = ([] ++ dualWord v) ++ v' by simp)
                  (.tens (capW (dualWord w)) (.id (dualWord v ++ v')))))
              (.comp (.rew (show dualWord w ++ dualWord (dualWord w) = dualWord w ++ w' by rw [hw']) rfl (capW (dualWord w)))
                (.rew (show (dualWord w ++ w') ++ (dualWord v ++ dualWord (dualWord v)) = ((dualWord w ++ w') ++ dualWord v) ++ v' by
                        simp [hv', List.append_assoc])
                      (List.append_nil (dualWord w ++ w'))
                  (.tens (.id (dualWord w ++ w')) (capW (dualWord v))))) := by
          intro v' w' hv' hw'; subst hv'; subst hw'
          have hmid : PivEq
              (.comp (.tens (.id []) (capW (S := S) (dualWord v))) (.tens (capW (dualWord w)) (.id (dualWord v ++ dualWord (dualWord v)))))
              (.comp (.tens (capW (dualWord w)) (.id [])) (.tens (.id (dualWord w ++ dualWord (dualWord w))) (capW (dualWord v)))) :=
            .trans (.symm (piv_tens_split_l (capW (dualWord w)) (capW (dualWord v))))
              (piv_tens_split_r (capW (dualWord w)) (capW (dualWord v)))
          refine .trans (.comp_congr (.trans (.rew_rfl _) (.symm (.tens_unit_left (capW (dualWord v))))) (.refl _)) ?_
          refine .trans (.rew_comp _ _ (List.nil_append []) _ _) ?_
          refine .trans (.rew_congr _ _ hmid) ?_
          refine .trans (.symm (.rew_comp _ (List.append_nil _) (List.append_nil []) _ _)) ?_
          exact .comp_congr (.trans (.tens_unit_right (capW (dualWord w))) (.symm (.rew_rfl _))) (.refl _)
        exact hmid_gen v w (dualWord_dualWord v) (dualWord_dualWord w)
      refine .trans (.comp_congr hA (.refl _)) ?_
      refine .trans (.comp_assoc _ _ _) ?_
      refine .comp_congr (.refl _) ?_
      -- Step B: Commute `id (w* ++ w) ⊗ capW (dualWord v)` past `((id w* ⊗ g) ⊗ id v*) ⊗ id v`!
      refine .trans (.symm (.comp_assoc _ _ _)) ?_
      have hB : PivEq
          (.comp
            (.rew (show (dualWord w ++ w) ++ (dualWord v ++ dualWord (dualWord v)) = ((dualWord w ++ w) ++ dualWord v) ++ v by
                    simp [dualWord_dualWord, List.append_assoc])
                  (List.append_nil (dualWord w ++ w))
              (.tens (.id (dualWord w ++ w)) (capW (dualWord v))))
            (.tens (.tens (.tens (.id (dualWord w)) g) (.id (dualWord v))) (.id v)))
          (.comp (.tens (.id (dualWord w)) g)
            (.rew (show (dualWord w ++ v) ++ (dualWord v ++ dualWord (dualWord v)) = ((dualWord w ++ v) ++ dualWord v) ++ v by
                    simp [dualWord_dualWord, List.append_assoc])
                  (List.append_nil (dualWord w ++ v))
              (.tens (.id (dualWord w ++ v)) (capW (dualWord v))))) := by
        have ht : PivEq
            (.tens (.tens (.tens (.id (dualWord w)) g) (.id (dualWord v))) (.id v))
            (.rew (List.append_assoc (dualWord w ++ v) (dualWord v) v).symm
                  (List.append_assoc (dualWord w ++ w) (dualWord v) v).symm
              (.tens (.tens (.id (dualWord w)) g) (.id (dualWord v ++ v)))) := by
          refine .trans (piv_tens_assoc_inv (.tens (.id (dualWord w)) g) (.id (dualWord v)) (.id v)) ?_
          exact .rew_congr _ _ (.tens_congr (.refl _) (.tens_id (dualWord v) v))
        refine .trans (.comp_congr (.refl _) ht) ?_
        have hB_gen : ∀ (v' : List (O × Pol)) (hv' : dualWord (dualWord v) = v'),
            PivEq
              (.comp
                (.rew (show (dualWord w ++ w) ++ (dualWord v ++ dualWord (dualWord v)) = ((dualWord w ++ w) ++ dualWord v) ++ v' by
                        simp [hv', List.append_assoc])
                      (List.append_nil (dualWord w ++ w))
                  (.tens (.id (dualWord w ++ w)) (capW (dualWord v))))
                (.rew (List.append_assoc (dualWord w ++ v) (dualWord v) v').symm
                      (List.append_assoc (dualWord w ++ w) (dualWord v) v').symm
                  (.tens (.tens (.id (dualWord w)) g) (.id (dualWord v ++ v')))))
              (.comp (.tens (.id (dualWord w)) g)
                (.rew (show (dualWord w ++ v) ++ (dualWord v ++ dualWord (dualWord v)) = ((dualWord w ++ v) ++ dualWord v) ++ v' by
                        simp [hv', List.append_assoc])
                      (List.append_nil (dualWord w ++ v))
                  (.tens (.id (dualWord w ++ v)) (capW (dualWord v))))) := by
          intro v' hv'; subst hv'
          refine .trans (.rew_comp _ _ _ _ _) ?_
          refine .trans (.rew_congr _ _ (.interchange (.id (dualWord w ++ w)) (.tens (.id (dualWord w)) g) (capW (dualWord v)) (.id (dualWord v ++ dualWord (dualWord v))))) ?_
          refine .trans (.rew_congr _ _ (.tens_congr (.id_comp _) (.comp_id _))) ?_
          refine .trans (.rew_congr _ _ (piv_tens_split_r (.tens (.id (dualWord w)) g) (capW (dualWord v)))) ?_
          refine .trans (.symm (.rew_comp _ (List.append_nil _) (List.append_nil _) _ _)) ?_
          exact .comp_congr (.tens_unit_right _) (.refl _)
        exact hB_gen v (dualWord_dualWord v)
      refine .trans (.comp_congr hB (.refl _)) ?_
      refine .trans (.comp_assoc _ _ _) ?_
      refine .trans (.comp_congr (.refl _) ?_) (.comp_id _)
      -- Step C: `(id (w* ++ v) ⊗ capW (dualWord v)) ∘ ((id w* ⊗ cupW (dualWord v)) ⊗ id v) = id (w* ++ v)` by `word_snake_right v`!
      have hC1 : PivEq
          (.tens (.id (S := S) (dualWord w ++ v)) (capW (dualWord v)))
          (.rew (List.append_assoc (dualWord w) v _).symm (List.append_assoc (dualWord w) v []).symm
            (.tens (.id (dualWord w)) (.tens (.id v) (capW (dualWord v))))) := by
        refine .trans (.tens_congr (.symm (.tens_id (dualWord w) v)) (.refl _)) ?_
        exact piv_tens_assoc_inv (.id (dualWord w)) (.id v) (capW (dualWord v))
      have hC2 : PivEq
          (.tens (.rew (List.append_nil (dualWord w))
                       (show dualWord w ++ (dualWord (dualWord v) ++ dualWord v) = (dualWord w ++ v) ++ dualWord v by
                         simp [dualWord_dualWord, List.append_assoc])
            (.tens (.id (S := S) (dualWord w)) (cupW (dualWord v)))) (.id v))
          (.rew (show dualWord w ++ ([] ++ v) = dualWord w ++ v by simp)
                (show dualWord w ++ ((dualWord (dualWord v) ++ dualWord v) ++ v) = ((dualWord w ++ v) ++ dualWord v) ++ v by
                  simp [dualWord_dualWord, List.append_assoc])
            (.tens (.id (dualWord w)) (.tens (cupW (dualWord v)) (.id v)))) := by
        refine .trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) ?_
        refine .trans (.rew_tens _ _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id (dualWord w)) (cupW (dualWord v)) (.id v))) ?_
        exact .rew_rew _ _ _ _ _
      refine .trans (.comp_congr (.trans (.rew_congr _ _ hC1) (.rew_rew _ _ _ _ _)) hC2) ?_
      have hC1' : PivEq
          (.rew (show dualWord w ++ (v ++ (dualWord v ++ dualWord (dualWord v))) = ((dualWord w ++ v) ++ dualWord v) ++ v by
                  simp [dualWord_dualWord, List.append_assoc])
                (show dualWord w ++ (v ++ []) = dualWord w ++ v by simp)
            (.tens (.id (S := S) (dualWord w)) (.tens (.id v) (capW (dualWord v)))))
          (.rew (show dualWord w ++ (v ++ (dualWord v ++ v)) = ((dualWord w ++ v) ++ dualWord v) ++ v by
                  simp [List.append_assoc]) rfl
            (.tens (.id (dualWord w))
              (.rew (show v ++ (dualWord v ++ dualWord (dualWord v)) = v ++ (dualWord v ++ v) by simp [dualWord_dualWord])
                    (List.append_nil v)
                (.tens (.id v) (capW (dualWord v)))))) := by
        refine .symm (.trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_)
        exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
      have hC2' : PivEq
          (.rew (show dualWord w ++ ([] ++ v) = dualWord w ++ v by simp)
                (show dualWord w ++ ((dualWord (dualWord v) ++ dualWord v) ++ v) = ((dualWord w ++ v) ++ dualWord v) ++ v by
                  simp [dualWord_dualWord, List.append_assoc])
            (.tens (.id (S := S) (dualWord w)) (.tens (cupW (dualWord v)) (.id v))))
          (.rew rfl (show dualWord w ++ (v ++ (dualWord v ++ v)) = ((dualWord w ++ v) ++ dualWord v) ++ v by
                  simp [List.append_assoc])
            (.tens (.id (dualWord w))
              (.rew (List.nil_append v)
                    (show (dualWord (dualWord v) ++ dualWord v) ++ v = v ++ (dualWord v ++ v) by
                      simp [dualWord_dualWord, List.append_assoc])
                (.tens (cupW (dualWord v)) (.id v))))) := by
        refine .symm (.trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_)
        exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
      refine .trans (.comp_congr hC1' hC2') ?_
      refine .trans (.rew_comp rfl _ rfl _ _) ?_
      refine .trans (.rew_congr _ _ (.interchange (.id (dualWord w)) (.id (dualWord w)) _ _)) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.id_comp _) (word_snake_right_of_eq (rfl : dualWord v = dualWord v)))) ?_
      exact .trans (.rew_congr _ _ (.tens_id (dualWord w) v)) (.rew_rfl _)
    refine .trans (.comp_congr h_cap_Rg (.refl _)) ?_
    refine .trans (.comp_assoc _ _ _) ?_
    refine .comp_congr (.refl _) ?_
    exact .trans (.interchange (.id (dualWord w)) (.id (dualWord w)) g f) (.tens_congr (.id_comp _) (.refl _))
  -- Lift `hcore` under `_ ⊗ id (dualWord u)`!
  have hL : PivEq
      (.comp (.rew (by rw [dualWord_dualWord w]) rfl (.tens (capW (dualWord w)) (.id (dualWord u))))
        (.tens (.tens (.id (dualWord w)) (.comp g f)) (.id (dualWord u))))
      (.tens (.comp (.rew (by rw [dualWord_dualWord w]) rfl (capW (dualWord w)))
        (.tens (.id (dualWord w)) (.comp g f))) (.id (dualWord u))) := by
    have h1 : PivEq
        (.rew (by rw [dualWord_dualWord w]) rfl (.tens (capW (S := S) (dualWord w)) (.id (dualWord u))))
        (.tens (.rew (by rw [dualWord_dualWord w]) rfl (capW (dualWord w))) (.id (dualWord u))) :=
      .symm (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _))
    exact .trans (.comp_congr h1 (.refl _)) (h_merge_u _ _)
  have hR : PivEq
      (.comp (.rew (by rw [dualWord_dualWord v]) rfl (.tens (capW (dualWord v)) (.id (dualWord u))))
        (.tens (.comp (.tens (.id (dualWord v)) f) (.tens R_g (.id u))) (.id (dualWord u))))
      (.tens (.comp (.rew (by rw [dualWord_dualWord v]) rfl (capW (dualWord v)))
        (.comp (.tens (.id (dualWord v)) f) (.tens R_g (.id u)))) (.id (dualWord u))) := by
    have h1 : PivEq
        (.rew (by rw [dualWord_dualWord v]) rfl (.tens (capW (S := S) (dualWord v)) (.id (dualWord u))))
        (.tens (.rew (by rw [dualWord_dualWord v]) rfl (capW (dualWord v))) (.id (dualWord u))) :=
      .symm (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _))
    exact .trans (.comp_congr h1 (.refl _)) (h_merge_u _ _)
  exact .trans hR (.trans (.tens_congr hcore (.refl _)) (.symm hL))


private theorem leftMate_tens {O : Type} {S : BoxSig O} {u₁ v₁ u₂ v₂ : List (O × Pol)}
    (f : PivTerm O S u₁ v₁) (g : PivTerm O S u₂ v₂) :
    PivEq (leftMate (.tens f g))
      (.rew (dualWord_append v₁ v₂).symm (dualWord_append u₁ u₂).symm
        (.tens (leftMate g) (leftMate f))) := by
  have huv : dualWord (u₁ ++ u₂) = dualWord u₂ ++ dualWord u₁ := dualWord_append u₁ u₂
  have hvv : dualWord (v₁ ++ v₂) = dualWord v₂ ++ dualWord v₁ := dualWord_append v₁ v₂
  -- Rewrite into the explicit `dualWord v₂ ++ dualWord v₁ → dualWord u₂ ++ dualWord u₁` form
  refine piv_rew_symm (hu := hvv) (hv := huv) ?_
  unfold leftMate
  -- Push the outer `.rew hvv huv` through the 3-part composition
  have h1_gen : ∀ (du dv : List (O × Pol)) (hdu : dualWord (u₁ ++ u₂) = du) (hdv : dualWord (v₁ ++ v₂) = dv),
      PivEq
        (.rew hdv hdu
          (.comp (.rew rfl (List.append_nil _)
              (.tens (.id (dualWord (u₁ ++ u₂))) (capW (v₁ ++ v₂))))
            (.comp (.tens (.id (dualWord (u₁ ++ u₂))) (.tens (.tens f g) (.id (dualWord (v₁ ++ v₂)))))
              (.rew (List.nil_append _) (List.append_assoc _ _ _)
                (.tens (cupW (u₁ ++ u₂)) (.id (dualWord (v₁ ++ v₂))))))))
        (.comp
          (.rew (show du ++ ((v₁ ++ v₂) ++ dualWord (v₁ ++ v₂)) = du ++ ((v₁ ++ v₂) ++ dv) by rw [hdv])
                (List.append_nil du)
            (.tens (.id du) (capW (v₁ ++ v₂))))
          (.comp
            (.rew rfl rfl
              (.tens (.id du) (.tens (.tens f g) (.id dv))))
            (.rew (List.nil_append dv)
                  (show (dualWord (u₁ ++ u₂) ++ (u₁ ++ u₂)) ++ dv = du ++ ((u₁ ++ u₂) ++ dv) by rw [hdu, List.append_assoc])
              (.tens (cupW (u₁ ++ u₂)) (.id dv))))) := by
    intro du dv hdu hdv
    subst hdu; subst hdv
    refine .trans (.rew_rfl _) ?_
    exact .comp_congr (.refl _) (.comp_congr (.symm (.rew_rfl _)) (.refl _))
  have h1 := h1_gen (dualWord u₂ ++ dualWord u₁) (dualWord v₂ ++ dualWord v₁) huv hvv
  refine .trans h1 ?_
  -- Step 1: expand `cupW (u₁ ++ u₂)` via `cupW_append`
  have hcup : PivEq
      (.rew (List.nil_append (dualWord v₂ ++ dualWord v₁))
            (show (dualWord (u₁ ++ u₂) ++ (u₁ ++ u₂)) ++ (dualWord v₂ ++ dualWord v₁) =
                  (dualWord u₂ ++ dualWord u₁) ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁)) by
              rw [huv, List.append_assoc])
        (.tens (cupW (S := S) (u₁ ++ u₂)) (.id (dualWord v₂ ++ dualWord v₁))))
      (.comp
        (.rew (show dualWord u₂ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁)) =
                    (dualWord u₂ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc])
              (show dualWord u₂ ++ (dualWord u₁ ++ (u₁ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁)))) =
                    (dualWord u₂ ++ dualWord u₁) ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                simp [List.append_assoc])
          (.tens (.id (dualWord u₂)) (.rew (List.nil_append _) (List.append_assoc _ _ _)
            (.tens (cupW u₁) (.id (u₂ ++ (dualWord v₂ ++ dualWord v₁)))))))
        (.rew rfl
              (show (dualWord u₂ ++ (u₂ ++ dualWord v₂)) ++ dualWord v₁ =
                    (dualWord u₂ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc])
          (.tens (.rew (List.nil_append _) (List.append_assoc _ _ _)
            (.tens (cupW u₂) (.id (dualWord v₂)))) (.id (dualWord v₁))))) := by
    have hcu := cupW_append (S := S) u₁ u₂
    refine .trans (.rew_congr _ _ (.tens_congr hcu (.symm (.id_comp (.id (dualWord v₂ ++ dualWord v₁)))))) ?_
    refine .trans (.rew_congr _ _ (.symm (.interchange _ _ _ _))) ?_
    refine .trans (.symm (.rew_comp (List.nil_append (dualWord v₂ ++ dualWord v₁)) rfl _ _ _)) ?_
    refine .comp_congr ?_ ?_
    · -- Top part: `((id u₂* ⊗ (cupW u₁ ⊗ id u₂)) ⊗ id (v₂* ++ v₁*))`
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id (dualWord u₂)) (.tens (cupW u₁) (.id u₂)) (.id (dualWord v₂ ++ dualWord v₁)))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (piv_tens_assoc_inv (cupW u₁) (.id u₂) (.id (dualWord v₂ ++ dualWord v₁))))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.rew_congr _ _ (.tens_congr (.refl _) (.tens_id u₂ (dualWord v₂ ++ dualWord v₁)))))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .symm (.trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_)
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
    · -- Bottom part: `cupW u₂ ⊗ id (v₂* ++ v₁*)`
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.tens_id (dualWord v₂) (dualWord v₁))))) ?_
      refine .trans (.rew_congr _ _ (.symm (.tens_assoc (cupW u₂) (.id (dualWord v₂)) (.id (dualWord v₁))))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .symm (.trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_)
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
  -- Step 2: expand `capW (v₁ ++ v₂)` via `capW_append`
  have hcap : PivEq
      (.rew (show (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ dualWord (v₁ ++ v₂)) =
                  (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by rw [hvv])
            (List.append_nil (dualWord u₂ ++ dualWord u₁))
        (.tens (.id (S := S) (dualWord u₂ ++ dualWord u₁)) (capW (v₁ ++ v₂))))
      (.comp
        (.tens (.id (dualWord u₂))
          (.rew (List.append_assoc (dualWord u₁) v₁ (dualWord v₁)).symm (List.append_nil (dualWord u₁))
            (.tens (.id (dualWord u₁)) (capW v₁))))
        (.rew (show dualWord u₂ ++ (dualWord u₁ ++ (v₁ ++ ((v₂ ++ dualWord v₂) ++ dualWord v₁))) =
                    (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                simp [List.append_assoc])
              (show dualWord u₂ ++ (dualWord u₁ ++ (v₁ ++ dualWord v₁)) =
                    dualWord u₂ ++ ((dualWord u₁ ++ v₁) ++ dualWord v₁) by
                simp [List.append_assoc])
          (.tens (.id (dualWord u₂))
            (.tens (.id (dualWord u₁))
              (.tens (.id v₁) (.rew rfl (List.nil_append (dualWord v₁))
                (.tens (capW v₂) (.id (dualWord v₁))))))))) := by
    have hca := capW_append (S := S) v₁ v₂
    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.id_comp (.id (dualWord u₂ ++ dualWord u₁)))) hca)) ?_
    refine .trans (.rew_congr _ _ (.symm (.interchange _ _ _ _))) ?_
    refine .trans (.symm (.rew_comp
      (show (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ dualWord (v₁ ++ v₂)) =
            (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by rw [hvv])
      (show (dualWord u₂ ++ dualWord u₁) ++ (v₁ ++ dualWord v₁) =
            dualWord u₂ ++ ((dualWord u₁ ++ v₁) ++ dualWord v₁) by simp [List.append_assoc]) _ _ _)) ?_
    refine .comp_congr ?_ ?_
    · refine .trans (.rew_congr _ _ (.tens_congr (.symm (.tens_id (dualWord u₂) (dualWord u₁))) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id (dualWord u₂)) (.id (dualWord u₁)) (capW v₁))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .symm (.trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _))
    · refine .trans (.rew_congr _ _ (.tens_congr (.symm (.tens_id (dualWord u₂) (dualWord u₁))) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id (dualWord u₂)) (.id (dualWord u₁)) _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .symm ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _))
        (.trans (.tens_congr (.symm (.rew_rfl _))
          (.trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _)))
          (.rew_tens _ _ _ _ _ _)))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
  -- Step 3: rewrite the middle `id (u₂* ++ u₁*) ⊗ ((f ⊗ g) ⊗ id (v₂* ++ v₁*))`
  have hmid : PivEq
      (.rew rfl rfl
        (.tens (.id (S := S) (dualWord u₂ ++ dualWord u₁)) (.tens (.tens f g) (.id (dualWord v₂ ++ dualWord v₁)))))
      (.rew (show dualWord u₂ ++ (dualWord u₁ ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁))) =
                  (dualWord u₂ ++ dualWord u₁) ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁)) by
              simp [List.append_assoc])
            (show dualWord u₂ ++ (dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁))) =
                  (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by
              simp [List.append_assoc])
        (.tens (.id (dualWord u₂))
          (.tens (.id (dualWord u₁)) (.tens (.tens f g) (.id (dualWord v₂ ++ dualWord v₁)))))) := by
    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.tens_id (dualWord u₂) (dualWord u₁))) (.refl _))) ?_
    refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id (dualWord u₂)) (.id (dualWord u₁)) _)) ?_
    exact .rew_rew _ _ _ _ _
  refine .trans (.comp_congr hcap (.comp_congr hmid hcup)) ?_
  -- Pull out `id (dualWord u₂) ⊗ (...)` from the top 4 layers
  refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  refine .trans (.comp_congr (.comp_assoc _ _ _) (.refl _)) ?_
  -- Factor `id (dualWord u₂)` out of the top 4 layers into a single inner term `M : u₂ ++ (v₂* ++ v₁*) → u₁*`
  have hM : PivEq
      (.comp
        (.rew (List.append_assoc (dualWord u₁) v₁ (dualWord v₁)).symm (List.append_nil (dualWord u₁))
          (.tens (.id (S := S) (dualWord u₁)) (capW v₁)))
        (.comp
          (.rew (show dualWord u₁ ++ (v₁ ++ ((v₂ ++ dualWord v₂) ++ dualWord v₁)) =
                      dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by simp [List.append_assoc])
                (show dualWord u₁ ++ (v₁ ++ dualWord v₁) = (dualWord u₁ ++ v₁) ++ dualWord v₁ by simp [List.append_assoc])
            (.tens (.id (dualWord u₁))
              (.tens (.id v₁) (.rew rfl (List.nil_append (dualWord v₁))
                (.tens (capW v₂) (.id (dualWord v₁)))))))
          (.comp
            (.rew (show dualWord u₁ ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁)) =
                        dualWord u₁ ++ (u₁ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁))) by simp [List.append_assoc])
                  rfl
              (.tens (.id (dualWord u₁)) (.tens (.tens f g) (.id (dualWord v₂ ++ dualWord v₁)))))
            (.rew (List.nil_append (u₂ ++ (dualWord v₂ ++ dualWord v₁)))
                  (List.append_assoc (dualWord u₁) u₁ (u₂ ++ (dualWord v₂ ++ dualWord v₁)))
              (.tens (cupW u₁) (.id (u₂ ++ (dualWord v₂ ++ dualWord v₁))))))))
      (.comp (leftMate f)
        (.comp
          (.rew (show (v₂ ++ dualWord v₂) ++ dualWord v₁ = v₂ ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc])
                (List.nil_append (dualWord v₁))
            (.tens (capW v₂) (.id (dualWord v₁))))
          (.rew rfl rfl
            (.tens g (.id (dualWord v₂ ++ dualWord v₁)))))) := by
    -- Split `(f ⊗ g) ⊗ id (v₂* ++ v₁*)` into `(f ⊗ id (v₂ ++ (v₂* ++ v₁*))) ∘ (id u₁ ⊗ (g ⊗ id (v₂* ++ v₁*)))`
    have hfg : PivEq
        (.rew (show dualWord u₁ ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁)) =
                    dualWord u₁ ++ (u₁ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁))) by simp [List.append_assoc]) rfl
          (.tens (.id (S := S) (dualWord u₁)) (.tens (.tens f g) (.id (dualWord v₂ ++ dualWord v₁)))))
        (.comp
          (.rew (show dualWord u₁ ++ (u₁ ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁))) =
                      (dualWord u₁ ++ u₁) ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁)) by simp [List.append_assoc])
                (show dualWord u₁ ++ (v₁ ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁))) =
                      dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by simp [List.append_assoc])
            (.tens (.id (dualWord u₁)) (.tens f (.id (v₂ ++ (dualWord v₂ ++ dualWord v₁))))))
          (.rew (show (dualWord u₁ ++ u₁) ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁)) =
                      dualWord u₁ ++ (u₁ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁))) by simp [List.append_assoc]) rfl
            (.tens (.id (dualWord u₁ ++ u₁)) (.tens g (.id (dualWord v₂ ++ dualWord v₁)))))) := by
      have hsplit : PivEq (.tens (.tens f g) (.id (dualWord v₂ ++ dualWord v₁)))
          (.comp
            (.rew (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
              (.tens f (.id (v₂ ++ (dualWord v₂ ++ dualWord v₁)))))
            (.rew (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
              (.tens (.id u₁) (.tens g (.id (dualWord v₂ ++ dualWord v₁)))))) := by
        refine .trans (.tens_congr (piv_tens_split_r f g) (.symm (.id_comp _))) ?_
        refine .trans (.symm (.interchange _ _ _ _)) ?_
        refine .comp_congr ?_ ?_
        · refine .trans (piv_tens_assoc_inv f (.id v₂) (.id (dualWord v₂ ++ dualWord v₁))) ?_
          exact .rew_congr _ _ (.tens_congr (.refl _) (.tens_id v₂ _))
        · exact piv_tens_assoc_inv (.id u₁) g (.id (dualWord v₂ ++ dualWord v₁))
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.id_comp _)) hsplit)) ?_
      refine .trans (.rew_congr _ _ (.symm (.interchange _ _ _ _))) ?_
      refine .trans (.symm (.rew_comp _ (show dualWord u₁ ++ ((u₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) =
        (dualWord u₁ ++ u₁) ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁)) by simp [List.append_assoc]) _ _ _)) ?_
      refine .comp_congr ?_ ?_
      · refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
      · refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id (dualWord u₁)) (.id u₁) _))) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        exact .rew_congr _ _ (.tens_congr (.tens_id (dualWord u₁) u₁) (.refl _))
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_congr hfg (.refl _)))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_assoc _ _ _))) ?_
    -- Commute `cupW u₁` UP past `g ⊗ id (v₂* ++ v₁*)` via `piv_slide_state_left`!
    have hslide_g : PivEq
        (.comp
          (.rew (show (dualWord u₁ ++ u₁) ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁)) =
                      dualWord u₁ ++ (u₁ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁))) by simp [List.append_assoc]) rfl
            (.tens (.id (dualWord u₁ ++ u₁)) (.tens g (.id (dualWord v₂ ++ dualWord v₁)))))
          (.rew (List.nil_append (u₂ ++ (dualWord v₂ ++ dualWord v₁)))
                (List.append_assoc (dualWord u₁) u₁ (u₂ ++ (dualWord v₂ ++ dualWord v₁)))
            (.tens (cupW u₁) (.id (u₂ ++ (dualWord v₂ ++ dualWord v₁))))))
        (.comp
          (.rew (List.nil_append (v₂ ++ (dualWord v₂ ++ dualWord v₁))) rfl
            (.tens (cupW u₁) (.id (v₂ ++ (dualWord v₂ ++ dualWord v₁)))))
          (.rew rfl rfl
            (.tens g (.id (dualWord v₂ ++ dualWord v₁))))) := by
      have hs := piv_slide_state_left (cupW (S := S) u₁)
        (.rew rfl rfl (.tens g (.id (dualWord v₂ ++ dualWord v₁))))
      refine .symm (.trans hs ?_)
      refine .trans (.comp_congr (.symm (.rew_rfl _)) (.refl _)) ?_
      refine .trans (.rew_comp _ _ _ _ _) ?_
      refine .trans (.symm (.rew_comp (List.nil_append _)
        (show (dualWord u₁ ++ u₁) ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁)) =
              dualWord u₁ ++ (u₁ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁))) by simp [List.append_assoc]) rfl _ _)) ?_
      refine .comp_congr ?_ (.refl _)
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_congr (.refl _) hslide_g))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _)))) ?_
    refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
    refine .trans (.symm (.comp_assoc _ _ _)) ?_
    refine .trans ?_ (.comp_assoc _ _ _)
    refine .comp_congr ?_ (.refl _)
    -- Commute `id u₁* ⊗ (id v₁ ⊗ (capW v₂ ⊗ id v₁*))` DOWN past `id u₁* ⊗ (f ⊗ id (v₂ ++ v₂* ++ v₁*))`!
    have hcomm_f : PivEq
        (.comp
          (.rew (show dualWord u₁ ++ (v₁ ++ ((v₂ ++ dualWord v₂) ++ dualWord v₁)) =
                      dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by simp [List.append_assoc])
                (show dualWord u₁ ++ (v₁ ++ dualWord v₁) = (dualWord u₁ ++ v₁) ++ dualWord v₁ by simp [List.append_assoc])
            (.tens (.id (dualWord u₁))
              (.tens (.id v₁) (.rew rfl (List.nil_append (dualWord v₁))
                (.tens (capW v₂) (.id (dualWord v₁)))))))
          (.rew (show dualWord u₁ ++ (u₁ ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁))) =
                      (dualWord u₁ ++ u₁) ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁)) by simp [List.append_assoc])
                (show dualWord u₁ ++ (v₁ ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁))) =
                      dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by simp [List.append_assoc])
            (.tens (.id (dualWord u₁)) (.tens f (.id (v₂ ++ (dualWord v₂ ++ dualWord v₁)))))))
        (.comp
          (.rew rfl (show dualWord u₁ ++ (v₁ ++ dualWord v₁) = (dualWord u₁ ++ v₁) ++ dualWord v₁ by simp [List.append_assoc])
            (.tens (.id (dualWord u₁)) (.tens f (.id (dualWord v₁)))))
          (.rew (show (dualWord u₁ ++ u₁) ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁)) =
                      (dualWord u₁ ++ u₁) ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁)) by rfl)
                (show (dualWord u₁ ++ u₁) ++ dualWord v₁ = dualWord u₁ ++ (u₁ ++ dualWord v₁) by simp [List.append_assoc])
            (.tens (.id (dualWord u₁ ++ u₁))
              (.rew (show (v₂ ++ dualWord v₂) ++ dualWord v₁ = v₂ ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc])
                    (List.nil_append (dualWord v₁))
                (.tens (capW v₂) (.id (dualWord v₁))))))) := by
      have hfst : PivEq
          (.rew (show dualWord u₁ ++ (v₁ ++ ((v₂ ++ dualWord v₂) ++ dualWord v₁)) =
                      dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by simp [List.append_assoc])
                (show dualWord u₁ ++ (v₁ ++ dualWord v₁) = (dualWord u₁ ++ v₁) ++ dualWord v₁ by simp [List.append_assoc])
            (.tens (.id (S := S) (dualWord u₁))
              (.tens (.id v₁) (.rew rfl (List.nil_append (dualWord v₁))
                (.tens (capW v₂) (.id (dualWord v₁)))))))
          (.rew (show dualWord u₁ ++ (v₁ ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁))) =
                      dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by simp [List.append_assoc])
                (show dualWord u₁ ++ (v₁ ++ dualWord v₁) = (dualWord u₁ ++ v₁) ++ dualWord v₁ by simp [List.append_assoc])
            (.tens (.id (dualWord u₁))
              (.tens (.id v₁) (.rew (List.append_assoc v₂ (dualWord v₂) (dualWord v₁)) (List.nil_append (dualWord v₁))
                (.tens (capW v₂) (.id (dualWord v₁))))))) := by
        refine .symm (.trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _))
          (.trans (.tens_congr (.symm (.rew_rfl _)) (.symm (.rew_rew rfl (List.nil_append _) (List.append_assoc _ _ _) rfl _)))
            (.rew_tens _ _ _ _ _ _)))) ?_)
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
      refine .trans (.comp_congr hfst (.refl _)) ?_
      refine .trans (.rew_comp _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.interchange (.id (dualWord u₁)) (.id (dualWord u₁)) _ _)) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.id_comp _) (.interchange (.id v₁) f _ _))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.tens_congr (.id_comp f) (.comp_id _)))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.id_comp _)) (.symm (.trans (.interchange f (.id u₁) (.id (dualWord v₁)) _) (.tens_congr (.comp_id f) (.id_comp _)))))) ?_
      refine .trans (.rew_congr _ _ (.symm (.interchange (.id (dualWord u₁)) (.id (dualWord u₁)) _ _))) ?_
      refine .trans (.symm (.rew_comp _ rfl _ _ _)) ?_
      refine .comp_congr (.refl _) ?_
      refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id (dualWord u₁)) (.id u₁) _))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      exact .rew_congr _ _ (.tens_congr (.tens_id (dualWord u₁) u₁) (.refl _))
    refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_congr hcomm_f (.refl _))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_assoc _ _ _)) ?_
    -- Commute `cupW u₁` UP past `capW v₂ ⊗ id v₁*` via `piv_slide_state_left`!
    have hslide_cap : PivEq
        (.comp
          (.rew rfl
                (show (dualWord u₁ ++ u₁) ++ dualWord v₁ = dualWord u₁ ++ (u₁ ++ dualWord v₁) by simp [List.append_assoc])
            (.tens (.id (S := S) (dualWord u₁ ++ u₁))
              (.rew (show (v₂ ++ dualWord v₂) ++ dualWord v₁ = v₂ ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc])
                    (List.nil_append (dualWord v₁))
                (.tens (capW v₂) (.id (dualWord v₁))))))
          (.rew (List.nil_append (v₂ ++ (dualWord v₂ ++ dualWord v₁))) rfl
            (.tens (cupW u₁) (.id (v₂ ++ (dualWord v₂ ++ dualWord v₁))))))
        (.comp
          (.rew (List.nil_append (dualWord v₁))
                (List.append_assoc (dualWord u₁) u₁ (dualWord v₁))
            (.tens (cupW u₁) (.id (dualWord v₁))))
          (.rew (show (v₂ ++ dualWord v₂) ++ dualWord v₁ = v₂ ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc])
                (List.nil_append (dualWord v₁))
            (.tens (capW v₂) (.id (dualWord v₁))))) := by
      have hs := piv_slide_state_left (cupW (S := S) u₁)
        (.rew (show (v₂ ++ dualWord v₂) ++ dualWord v₁ = v₂ ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc])
              (List.nil_append (dualWord v₁))
          (.tens (capW v₂) (.id (dualWord v₁))))
      refine .symm ?_
      refine .trans (.comp_congr (piv_rew_split (List.nil_append _) (List.append_assoc _ _ _) _) (.refl _)) ?_
      refine .trans (piv_rew_comp_l _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.comp_congr (.refl _) (.rew_rfl _))) ?_
      refine .trans (.rew_congr _ _ hs) ?_
      refine .trans (.symm (.rew_comp (List.nil_append _) rfl _ _ _)) ?_
      exact .comp_congr (.refl _) (.rew_rew _ _ _ _ _)
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) hslide_cap)) ?_
    refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
    refine .trans (.symm (.comp_assoc _ _ _)) ?_
    refine .comp_congr ?_ (.refl _)
    -- Match `leftMate f` by absorbing `.rew rfl (List.append_assoc ...)` from middle factor into top cap factor
    refine .trans (.symm (.comp_assoc _ _ _)) ?_
    refine .trans (.comp_congr (.rew_comp _ _ _ _ _) (.refl _)) ?_
    refine .trans (.comp_congr (.symm (.trans (piv_rew_comp_l rfl (List.append_nil (dualWord u₁)) _ _) (.rew_congr _ _ (.comp_congr (.refl _) (.rew_rfl _))))) (.refl _)) ?_
    exact .comp_assoc _ _ _
  -- Now reassemble the top 4 layers under `id (dualWord u₂) ⊗ (...)`, substitute `hM`, and combine with bottom!
  have hmerge : ∀ {a b c : List (O × Pol)} (p : PivTerm O S b c) (q : PivTerm O S a b),
      PivEq (.comp (.tens (.id (dualWord u₂)) p) (.tens (.id (dualWord u₂)) q))
        (.tens (.id (dualWord u₂)) (.comp p q)) := fun p q =>
    .trans (.interchange (.id (dualWord u₂)) (.id (dualWord u₂)) p q) (.tens_congr (.id_comp _) (.refl _))
  have htop : PivEq
      (.comp
        (.tens (.id (S := S) (dualWord u₂))
          (.rew (List.append_assoc (dualWord u₁) v₁ (dualWord v₁)).symm (List.append_nil (dualWord u₁))
            (.tens (.id (dualWord u₁)) (capW v₁))))
        (.comp
          (.rew (show dualWord u₂ ++ (dualWord u₁ ++ (v₁ ++ ((v₂ ++ dualWord v₂) ++ dualWord v₁))) =
                      (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                  simp [List.append_assoc])
                (show dualWord u₂ ++ (dualWord u₁ ++ (v₁ ++ dualWord v₁)) =
                      dualWord u₂ ++ ((dualWord u₁ ++ v₁) ++ dualWord v₁) by simp [List.append_assoc])
            (.tens (.id (dualWord u₂))
              (.tens (.id (dualWord u₁))
                (.tens (.id v₁) (.rew rfl (List.nil_append (dualWord v₁))
                  (.tens (capW v₂) (.id (dualWord v₁))))))))
          (.comp
            (.rew (show dualWord u₂ ++ (dualWord u₁ ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁))) =
                        (dualWord u₂ ++ dualWord u₁) ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                    simp [List.append_assoc])
                  (show dualWord u₂ ++ (dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁))) =
                        (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                    simp [List.append_assoc])
              (.tens (.id (dualWord u₂))
                (.tens (.id (dualWord u₁)) (.tens (.tens f g) (.id (dualWord v₂ ++ dualWord v₁))))))
            (.rew (show dualWord u₂ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁)) =
                        (dualWord u₂ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc])
                  (show dualWord u₂ ++ (dualWord u₁ ++ (u₁ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁)))) =
                        (dualWord u₂ ++ dualWord u₁) ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                    simp [List.append_assoc])
              (.tens (.id (dualWord u₂)) (.rew (List.nil_append (u₂ ++ (dualWord v₂ ++ dualWord v₁)))
                (List.append_assoc (dualWord u₁) u₁ (u₂ ++ (dualWord v₂ ++ dualWord v₁)))
                (.tens (cupW u₁) (.id (u₂ ++ (dualWord v₂ ++ dualWord v₁))))))))))
      (.rew (show dualWord u₂ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁)) =
                  (dualWord u₂ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc]) rfl
        (.tens (.id (dualWord u₂))
          (.comp (leftMate f)
            (.comp
              (.rew (show (v₂ ++ dualWord v₂) ++ dualWord v₁ = v₂ ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc])
                    (List.nil_append (dualWord v₁))
                (.tens (capW v₂) (.id (dualWord v₁))))
              (.rew rfl rfl
                (.tens g (.id (dualWord v₂ ++ dualWord v₁)))))))) := by
    have hp1 : PivEq
        (.rew (show dualWord u₂ ++ (dualWord u₁ ++ (v₁ ++ ((v₂ ++ dualWord v₂) ++ dualWord v₁))) =
                    (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                simp [List.append_assoc])
              (show dualWord u₂ ++ (dualWord u₁ ++ (v₁ ++ dualWord v₁)) =
                    dualWord u₂ ++ ((dualWord u₁ ++ v₁) ++ dualWord v₁) by simp [List.append_assoc])
          (.tens (.id (S := S) (dualWord u₂))
            (.tens (.id (dualWord u₁))
              (.tens (.id v₁) (.rew rfl (List.nil_append (dualWord v₁))
                (.tens (capW v₂) (.id (dualWord v₁))))))))
        (.rew (show dualWord u₂ ++ (dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁))) =
                    (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                simp [List.append_assoc]) rfl
          (.tens (.id (dualWord u₂))
            (.rew (show dualWord u₁ ++ (v₁ ++ ((v₂ ++ dualWord v₂) ++ dualWord v₁)) =
                        dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by simp [List.append_assoc])
                  (show dualWord u₁ ++ (v₁ ++ dualWord v₁) = (dualWord u₁ ++ v₁) ++ dualWord v₁ by simp [List.append_assoc])
              (.tens (.id (dualWord u₁))
                (.tens (.id v₁) (.rew rfl (List.nil_append (dualWord v₁))
                  (.tens (capW v₂) (.id (dualWord v₁))))))))) :=
      .symm (.trans (.rew_congr _ _ (.trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _))) (.rew_rew _ _ _ _ _))
    have hp2 : PivEq
        (.rew (show dualWord u₂ ++ (dualWord u₁ ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁))) =
                    (dualWord u₂ ++ dualWord u₁) ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                simp [List.append_assoc])
              (show dualWord u₂ ++ (dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁))) =
                    (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                simp [List.append_assoc])
          (.tens (.id (dualWord u₂))
            (.tens (.id (dualWord u₁)) (.tens (.tens f g) (.id (dualWord v₂ ++ dualWord v₁))))))
        (.rew (show dualWord u₂ ++ (dualWord u₁ ++ (u₁ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁)))) =
                    (dualWord u₂ ++ dualWord u₁) ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                simp [List.append_assoc])
              (show dualWord u₂ ++ (dualWord u₁ ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁))) =
                    (dualWord u₂ ++ dualWord u₁) ++ ((v₁ ++ v₂) ++ (dualWord v₂ ++ dualWord v₁)) by
                simp [List.append_assoc])
          (.tens (.id (dualWord u₂))
            (.rew (show dualWord u₁ ++ ((u₁ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁)) =
                        dualWord u₁ ++ (u₁ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁))) by simp [List.append_assoc])
                  rfl
              (.tens (.id (dualWord u₁)) (.tens (.tens f g) (.id (dualWord v₂ ++ dualWord v₁))))))) :=
      .symm (.trans (.rew_congr _ _ (.trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _))) (.rew_rew _ _ _ _ _))
    refine .trans (.comp_congr (.refl _) (.comp_congr hp1 (.comp_congr hp2 (.refl _)))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.rew_comp _ _ _ _ _))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.rew_congr _ _ (hmerge _ _)))) ?_
    refine .trans (.comp_congr (.refl _) (.rew_comp _ _ _ _ _)) ?_
    refine .trans (.comp_congr (.refl _) (.rew_congr _ _ (hmerge _ _))) ?_
    refine .trans (piv_rew_comp_r _ rfl _ _) ?_
    refine .trans (.rew_congr _ _ (.comp_congr (.rew_rfl _) (.refl _))) ?_
    refine .trans (.rew_congr _ _ (hmerge _ _)) ?_
    exact .rew_congr _ _ (.tens_congr (.refl _) hM)
  refine .trans (.comp_congr htop (.refl _)) ?_
  -- Split `id u₂* ⊗ (leftMate f ∘ ...)` and absorb `capW v₂`, `g`, `cupW u₂` into `leftMate g ⊗ id v₁*`!
  refine .trans (.comp_congr (.rew_congr _ _ (.symm (hmerge (leftMate f) _))) (.refl _)) ?_
  refine .trans (.comp_congr (.symm (.trans (piv_rew_comp_r _ rfl _ _) (.rew_congr _ _ (.comp_congr (.rew_rfl _) (.refl _))))) (.refl _)) ?_
  refine .trans (.comp_assoc _ _ _) ?_
  refine .trans (.comp_congr (.refl _) ?_) (.symm (piv_tens_split_l (leftMate g) (leftMate f)))
  -- Show `(id u₂* ⊗ ((capW v₂ ⊗ id v₁*) ∘ (g ⊗ id (v₂* ++ v₁*)))) ∘ ((cupW u₂ ⊗ id v₂*) ⊗ id v₁*) = leftMate g ⊗ id v₁*`
  refine .trans (.comp_congr (.rew_congr _ _ (.symm (hmerge _ _))) (.refl _)) ?_
  refine .trans (.comp_congr (.symm (.rew_comp _
    (show dualWord u₂ ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁)) =
          (dualWord u₂ ++ (v₂ ++ dualWord v₂)) ++ dualWord v₁ by simp [List.append_assoc]) _ _ _)) (.refl _)) ?_
  refine .trans (.comp_assoc _ _ _) ?_
  have hL1 : PivEq
      (.rew (show dualWord u₂ ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁)) =
                  (dualWord u₂ ++ (v₂ ++ dualWord v₂)) ++ dualWord v₁ by simp [List.append_assoc]) rfl
        (.tens (.id (S := S) (dualWord u₂))
          (.rew (show (v₂ ++ dualWord v₂) ++ dualWord v₁ = v₂ ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc])
                (List.nil_append (dualWord v₁)) (.tens (capW v₂) (.id (dualWord v₁))))))
      (.tens (.rew rfl (List.append_nil (dualWord u₂))
        (.tens (.id (dualWord u₂)) (capW v₂))) (.id (dualWord v₁))) := by
    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id (dualWord u₂)) (capW v₂) (.id (dualWord v₁))))) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .symm (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _))
  have hL2 : PivEq
      (.rew (show dualWord u₂ ++ (u₂ ++ (dualWord v₂ ++ dualWord v₁)) =
                  (dualWord u₂ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc])
            (show dualWord u₂ ++ (v₂ ++ (dualWord v₂ ++ dualWord v₁)) =
                  (dualWord u₂ ++ (v₂ ++ dualWord v₂)) ++ dualWord v₁ by simp [List.append_assoc])
        (.tens (.id (dualWord u₂))
          (.rew rfl rfl (.tens g (.id (dualWord v₂ ++ dualWord v₁))))))
      (.rew (show (dualWord u₂ ++ (u₂ ++ dualWord v₂)) ++ dualWord v₁ =
                  (dualWord u₂ ++ u₂) ++ (dualWord v₂ ++ dualWord v₁) by simp [List.append_assoc]) rfl
        (.tens (.tens (.id (dualWord u₂)) (.tens g (.id (dualWord v₂)))) (.id (dualWord v₁)))) := by
    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.tens_congr (.refl _) (.symm (.tens_id (dualWord v₂) (dualWord v₁)))))) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.tens_assoc g (.id (dualWord v₂)) (.id (dualWord v₁)))))) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id (dualWord u₂)) (.tens g (.id (dualWord v₂))) (.id (dualWord v₁))))) ?_
    exact .rew_rew _ _ _ _ _
  refine .trans (.comp_congr hL1 (.trans (.comp_congr hL2 (.refl _)) (.trans (.rew_comp _ _ _ _ _) (.rew_rfl _)))) ?_
  have hmu : ∀ {a b c : List (O × Pol)} (p : PivTerm O S b c) (q : PivTerm O S a b),
      PivEq (.comp (.tens p (.id (dualWord v₁))) (.tens q (.id (dualWord v₁))))
        (.tens (.comp p q) (.id (dualWord v₁))) := fun p q =>
    .trans (.interchange p q (.id (dualWord v₁)) (.id (dualWord v₁))) (.tens_congr (.refl _) (.id_comp _))
  exact .trans (.comp_congr (.refl _) (hmu _ _)) (hmu _ _)

private theorem rightMate_tens {O : Type} {S : BoxSig O} {u₁ v₁ u₂ v₂ : List (O × Pol)}
    (f : PivTerm O S u₁ v₁) (g : PivTerm O S u₂ v₂) :
    PivEq (rightMate (.tens f g))
      (.rew (dualWord_append v₁ v₂).symm (dualWord_append u₁ u₂).symm
        (.tens (rightMate g) (rightMate f))) := by
  have huv : dualWord (u₁ ++ u₂) = dualWord u₂ ++ dualWord u₁ := dualWord_append u₁ u₂
  have hvv : dualWord (v₁ ++ v₂) = dualWord v₂ ++ dualWord v₁ := dualWord_append v₁ v₂
  refine piv_rew_symm (hu := hvv) (hv := huv) ?_
  unfold rightMate
  have h1_gen : ∀ (du dv : List (O × Pol)) (hdu : dualWord (u₁ ++ u₂) = du) (hdv : dualWord (v₁ ++ v₂) = dv),
      PivEq
        (.rew hdv hdu
          (.comp (.rew (by rw [dualWord_dualWord (v₁ ++ v₂)]) (List.nil_append _)
              (.tens (capW (dualWord (v₁ ++ v₂))) (.id (dualWord (u₁ ++ u₂)))))
            (.comp (.tens (.tens (.id (dualWord (v₁ ++ v₂))) (.tens f g)) (.id (dualWord (u₁ ++ u₂))))
              (.rew (List.append_nil (dualWord (v₁ ++ v₂)))
                    (show dualWord (v₁ ++ v₂) ++ (dualWord (dualWord (u₁ ++ u₂)) ++ dualWord (u₁ ++ u₂)) =
                          (dualWord (v₁ ++ v₂) ++ (u₁ ++ u₂)) ++ dualWord (u₁ ++ u₂) by
                      simp [dualWord_dualWord, List.append_assoc])
                (.tens (.id (dualWord (v₁ ++ v₂))) (cupW (dualWord (u₁ ++ u₂))))))))
        (.comp
          (.rew (show (dv ++ dualWord dv) ++ du = (dv ++ (v₁ ++ v₂)) ++ du by rw [← hdv, dualWord_dualWord])
                (List.nil_append du)
            (.tens (capW dv) (.id du)))
          (.comp
            (.rew rfl rfl
              (.tens (.tens (.id dv) (.tens f g)) (.id du)))
            (.rew (List.append_nil dv)
                  (show dv ++ (dualWord du ++ du) = (dv ++ (u₁ ++ u₂)) ++ du by simp [← hdu, dualWord_dualWord, List.append_assoc])
              (.tens (.id dv) (cupW du))))) := by
    intro du dv hdu hdv
    subst hdu; subst hdv
    refine .trans (.rew_rfl _) ?_
    exact .comp_congr (.refl _) (.comp_congr (.symm (.rew_rfl _)) (.refl _))
  have h1 := h1_gen (dualWord u₂ ++ dualWord u₁) (dualWord v₂ ++ dualWord v₁) huv hvv
  refine .trans h1 ?_
  -- Step 1: expand `cupW (dualWord u₂ ++ dualWord u₁)` via `cupW_append`
  have hcup : PivEq
      (.rew (List.append_nil (dualWord v₂ ++ dualWord v₁))
            (show (dualWord v₂ ++ dualWord v₁) ++ (dualWord (dualWord u₂ ++ dualWord u₁) ++ (dualWord u₂ ++ dualWord u₁)) =
                  ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ (dualWord u₂ ++ dualWord u₁) by
              simp [← huv, dualWord_dualWord, List.append_assoc])
        (.tens (.id (S := S) (dualWord v₂ ++ dualWord v₁)) (cupW (dualWord u₂ ++ dualWord u₁))))
      (.comp
        (.rew rfl
              (show (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ ++ dualWord u₁ =
                    ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                simp [List.append_assoc])
          (.tens (.rew (List.append_nil ((dualWord v₂ ++ dualWord v₁) ++ u₁))
                       (show ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
                             (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ by
                         simp [dualWord_dualWord, List.append_assoc])
            (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ u₁)) (cupW (dualWord u₂)))) (.id (dualWord u₁))))
        (.rew rfl
              (show dualWord v₂ ++ ((dualWord v₁ ++ u₁) ++ dualWord u₁) =
                    ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ dualWord u₁ by simp [List.append_assoc])
          (.tens (.id (dualWord v₂))
            (.rew (List.append_nil (dualWord v₁))
                  (show dualWord v₁ ++ (dualWord (dualWord u₁) ++ dualWord u₁) = (dualWord v₁ ++ u₁) ++ dualWord u₁ by
                    rw [dualWord_dualWord u₁, List.append_assoc])
              (.tens (.id (dualWord v₁)) (cupW (dualWord u₁))))))) := by
    have hcu := cupW_append (S := S) (dualWord u₂) (dualWord u₁)
    refine .trans (.rew_congr _ _ (.tens_congr (.symm (.id_comp (.id (dualWord v₂ ++ dualWord v₁)))) hcu)) ?_
    refine .trans (.rew_congr _ _ (.symm (.interchange _ _ _ _))) ?_
    refine .trans (.symm (.rew_comp (List.append_nil (dualWord v₂ ++ dualWord v₁))
      (show (dualWord v₂ ++ dualWord v₁) ++ (dualWord (dualWord u₁) ++ dualWord u₁) =
            ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ dualWord u₁ by
        simp [dualWord_dualWord, List.append_assoc]) _ _ _)) ?_
    refine .comp_congr ?_ ?_
    · refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id (dualWord v₂ ++ dualWord v₁)) (.id (dualWord (dualWord u₁))) _))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.tens_id _ _) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord u₁))) (cupW (dualWord u₂)) (.id (dualWord u₁))))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .symm ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      have hgen : ∀ (u1' : List (O × Pol)) (hu1' : dualWord (dualWord u₁) = u1'),
          PivEq
            (.rew (show (((dualWord v₂ ++ dualWord v₁) ++ u1') ++ []) ++ dualWord u₁ =
                        ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ dualWord u₁ by simp [← hu1', dualWord_dualWord])
                  (show (((dualWord v₂ ++ dualWord v₁) ++ u1') ++ (dualWord (dualWord u₂) ++ dualWord u₂)) ++ dualWord u₁ =
                        ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                    simp [← hu1', dualWord_dualWord, List.append_assoc])
              (.tens (.tens (.id (S := S) ((dualWord v₂ ++ dualWord v₁) ++ u1')) (cupW (dualWord u₂))) (.id (dualWord u₁))))
            (.rew (show (((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord u₁)) ++ []) ++ dualWord u₁ =
                        ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ dualWord u₁ by simp [dualWord_dualWord])
                  (show (((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord u₁)) ++ (dualWord (dualWord u₂) ++ dualWord u₂)) ++ dualWord u₁ =
                        ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                    simp [dualWord_dualWord, List.append_assoc])
              (.tens (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord u₁))) (cupW (dualWord u₂))) (.id (dualWord u₁)))) := by
        intro u1' hu1'; subst hu1'; exact .refl _
      exact hgen u₁ (dualWord_dualWord u₁)
    · refine .trans (.rew_congr _ _ (.tens_congr (.symm (.tens_id (dualWord v₂) (dualWord v₁))) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id (dualWord v₂)) (.id (dualWord v₁)) (cupW (dualWord u₁)))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .symm (.trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_)
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
  -- Step 2: expand `capW (dualWord v₂ ++ dualWord v₁)` via `capW_append`
  have hcap : PivEq
      (.rew (show ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₂ ++ dualWord v₁)) ++ (dualWord u₂ ++ dualWord u₁) =
                  ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
              simp [← hvv, dualWord_dualWord])
            (List.nil_append (dualWord u₂ ++ dualWord u₁))
        (.tens (capW (S := S) (dualWord v₂ ++ dualWord v₁)) (.id (dualWord u₂ ++ dualWord u₁))))
      (.comp
        (.tens (.rew (show (dualWord v₂ ++ dualWord (dualWord v₂)) ++ dualWord u₂ = (dualWord v₂ ++ v₂) ++ dualWord u₂ by
                       rw [dualWord_dualWord v₂])
                     (List.nil_append (dualWord u₂))
          (.tens (capW (dualWord v₂)) (.id (dualWord u₂)))) (.id (dualWord u₁)))
        (.rew (show (dualWord v₂ ++ ((dualWord v₁ ++ v₁) ++ (v₂ ++ dualWord u₂))) ++ dualWord u₁ =
                    ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                simp [List.append_assoc])
              (show (dualWord v₂ ++ (v₂ ++ dualWord u₂)) ++ dualWord u₁ =
                    ((dualWord v₂ ++ v₂) ++ dualWord u₂) ++ dualWord u₁ by
                simp [List.append_assoc])
          (.tens
            (.rew (show dualWord v₂ ++ ((dualWord v₁ ++ dualWord (dualWord v₁)) ++ (v₂ ++ dualWord u₂)) =
                        dualWord v₂ ++ ((dualWord v₁ ++ v₁) ++ (v₂ ++ dualWord u₂)) by
                    rw [dualWord_dualWord v₁])
                  (show dualWord v₂ ++ ([] ++ (v₂ ++ dualWord u₂)) =
                        dualWord v₂ ++ (v₂ ++ dualWord u₂) by simp)
              (.tens (.id (dualWord v₂)) (.tens (capW (dualWord v₁)) (.id (v₂ ++ dualWord u₂)))))
            (.id (dualWord u₁))))) := by
    have hca := capW_append (S := S) (dualWord v₂) (dualWord v₁)
    refine .trans (.rew_congr _ _ (.tens_congr hca (.symm (.id_comp (.id (dualWord u₂ ++ dualWord u₁)))))) ?_
    refine .trans (.rew_congr _ _ (.symm (.interchange _ _ _ _))) ?_
    refine .trans (.symm (.rew_comp
      (show ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₂ ++ dualWord v₁)) ++ (dualWord u₂ ++ dualWord u₁) =
            ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
        simp [← hvv, dualWord_dualWord])
      (show (dualWord v₂ ++ dualWord (dualWord v₂)) ++ (dualWord u₂ ++ dualWord u₁) =
            ((dualWord v₂ ++ v₂) ++ dualWord u₂) ++ dualWord u₁ by
        simp [dualWord_dualWord, List.append_assoc]) _ _ _)) ?_
    refine .comp_congr ?_ ?_
    · refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.tens_id (dualWord u₂) (dualWord u₁))))) ?_
      refine .trans (.rew_congr _ _ (.symm (.tens_assoc (capW (dualWord v₂)) (.id (dualWord u₂)) (.id (dualWord u₁))))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .symm (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _))
    · refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.tens_id (dualWord u₂) (dualWord u₁))))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.symm (.tens_assoc _ (.id (dualWord u₂)) (.id (dualWord u₁))))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (piv_tens_assoc_inv (.id (dualWord v₂)) (.tens (capW (dualWord v₁)) (.id (dualWord (dualWord v₂)))) (.id (dualWord u₂))) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.rew_congr _ _ (.tens_congr (.refl _) (piv_tens_assoc_inv (capW (dualWord v₁)) (.id (dualWord (dualWord v₂))) (.id (dualWord u₂))))) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.rew_congr _ _ (.tens_congr (.refl _) (.rew_congr _ _ (.tens_congr (.refl _) (.tens_id _ _))))) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.rew_rew _ _ _ _ _) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .symm ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      have hgen : ∀ (v2' : List (O × Pol)) (hv2' : dualWord (dualWord v₂) = v2'),
          PivEq
            (.rew (show (dualWord v₂ ++ ((dualWord v₁ ++ dualWord (dualWord v₁)) ++ (v2' ++ dualWord u₂))) ++ dualWord u₁ =
                        ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                    simp [← hv2', dualWord_dualWord, List.append_assoc])
                  (show (dualWord v₂ ++ ([] ++ (v2' ++ dualWord u₂))) ++ dualWord u₁ =
                        ((dualWord v₂ ++ v₂) ++ dualWord u₂) ++ dualWord u₁ by
                    simp [← hv2', dualWord_dualWord, List.append_assoc])
              (.tens (.tens (.id (S := S) (dualWord v₂)) (.tens (capW (dualWord v₁)) (.id (v2' ++ dualWord u₂)))) (.id (dualWord u₁))))
            (.rew (show (dualWord v₂ ++ ((dualWord v₁ ++ dualWord (dualWord v₁)) ++ (dualWord (dualWord v₂) ++ dualWord u₂))) ++ dualWord u₁ =
                        ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                    simp [dualWord_dualWord, List.append_assoc])
                  (show (dualWord v₂ ++ ([] ++ (dualWord (dualWord v₂) ++ dualWord u₂))) ++ dualWord u₁ =
                        ((dualWord v₂ ++ v₂) ++ dualWord u₂) ++ dualWord u₁ by
                    simp [dualWord_dualWord, List.append_assoc])
              (.tens (.tens (.id (dualWord v₂)) (.tens (capW (dualWord v₁)) (.id (dualWord (dualWord v₂) ++ dualWord u₂)))) (.id (dualWord u₁)))) := by
        intro v2' hv2'; subst hv2'; exact .refl _
      exact hgen v₂ (dualWord_dualWord v₂)
  -- Step 3: rewrite the middle layer as `(...) ⊗ id (dualWord u₁)`
  have hmid : PivEq
      (.rew rfl rfl
        (.tens (.tens (.id (S := S) (dualWord v₂ ++ dualWord v₁)) (.tens f g)) (.id (dualWord u₂ ++ dualWord u₁))))
      (.rew (show (((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ dualWord u₂) ++ dualWord u₁ =
                  ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ (dualWord u₂ ++ dualWord u₁) by
              simp [List.append_assoc])
            (show (((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ dualWord u₂) ++ dualWord u₁ =
                  ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
              simp [List.append_assoc])
        (.tens (.tens (.tens (.id (dualWord v₂ ++ dualWord v₁)) (.tens f g)) (.id (dualWord u₂))) (.id (dualWord u₁)))) := by
    refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.tens_id (dualWord u₂) (dualWord u₁))))) ?_
    refine .trans (.rew_congr _ _ (.symm (.tens_assoc _ (.id (dualWord u₂)) (.id (dualWord u₁))))) ?_
    exact .rew_rew _ _ _ _ _
  refine .trans (.comp_congr hcap (.comp_congr hmid hcup)) ?_
  refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  refine .trans (.comp_congr (.comp_assoc _ _ _) (.refl _)) ?_
  -- Inner 4-layer lemma `M : (v₂* ++ v₁*) ++ u₁ → u₂*`
  have hM : PivEq
      (.comp
        (.rew (show (dualWord v₂ ++ dualWord (dualWord v₂)) ++ dualWord u₂ = (dualWord v₂ ++ v₂) ++ dualWord u₂ by
                rw [dualWord_dualWord v₂])
              (List.nil_append (dualWord u₂))
          (.tens (capW (S := S) (dualWord v₂)) (.id (dualWord u₂))))
        (.comp
          (.rew (show dualWord v₂ ++ ((dualWord v₁ ++ dualWord (dualWord v₁)) ++ (v₂ ++ dualWord u₂)) =
                      ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ dualWord u₂ by
                  simp [dualWord_dualWord, List.append_assoc])
                (show dualWord v₂ ++ ([] ++ (v₂ ++ dualWord u₂)) = (dualWord v₂ ++ v₂) ++ dualWord u₂ by
                  simp [List.append_assoc])
            (.tens (.id (dualWord v₂)) (.tens (capW (dualWord v₁)) (.id (v₂ ++ dualWord u₂)))))
          (.comp
            (.rew (show ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ dualWord u₂ =
                        (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ by simp [List.append_assoc])
                  rfl
              (.tens (.tens (.id (dualWord v₂ ++ dualWord v₁)) (.tens f g)) (.id (dualWord u₂))))
            (.rew (List.append_nil ((dualWord v₂ ++ dualWord v₁) ++ u₁))
                  (show ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
                        (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ by
                    simp [dualWord_dualWord, List.append_assoc])
              (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ u₁)) (cupW (dualWord u₂)))))))
      (.comp (rightMate g)
        (.comp
          (.rew (show dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁)) = (dualWord v₂ ++ dualWord v₁) ++ v₁ by
                  simp [dualWord_dualWord, List.append_assoc])
                (List.append_nil (dualWord v₂))
            (.tens (.id (dualWord v₂)) (capW (dualWord v₁))))
          (.rew rfl rfl
            (.tens (.id (dualWord v₂ ++ dualWord v₁)) f)))) := by
    -- Split `id (v₂* ++ v₁*) ⊗ (f ⊗ g) ⊗ id u₂*` into `(id (v₂* ++ v₁* ++ v₁) ⊗ g ⊗ id u₂*) ∘ ((id (v₂* ++ v₁*) ⊗ f) ⊗ id (u₂ ++ u₂*))`
    have hfg : PivEq
        (.rew (show ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ dualWord u₂ =
                    (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ by simp [List.append_assoc]) rfl
          (.tens (.tens (.id (S := S) (dualWord v₂ ++ dualWord v₁)) (.tens f g)) (.id (dualWord u₂))))
        (.comp
          (.rew (show (((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ u₂) ++ dualWord u₂ =
                      ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (u₂ ++ dualWord u₂) by simp [List.append_assoc])
                (show (((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ v₂) ++ dualWord u₂ =
                      ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ dualWord u₂ by simp [List.append_assoc])
            (.tens (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ v₁)) g) (.id (dualWord u₂))))
          (.rew (show ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ (u₂ ++ dualWord u₂) =
                      (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ by simp [List.append_assoc]) rfl
            (.tens (.tens (.id (dualWord v₂ ++ dualWord v₁)) f) (.id (u₂ ++ dualWord u₂))))) := by
      have hsplit : PivEq (.tens (.id (dualWord v₂ ++ dualWord v₁)) (.tens f g))
          (.comp
            (.rew (List.append_assoc _ _ _) (List.append_assoc _ _ _)
              (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ v₁)) g))
            (.rew (List.append_assoc _ _ _) (List.append_assoc _ _ _)
              (.tens (.tens (.id (dualWord v₂ ++ dualWord v₁)) f) (.id u₂)))) := by
        refine .trans (.tens_congr (.symm (.id_comp _)) (piv_tens_split_l f g)) ?_
        refine .trans (.symm (.interchange _ _ _ _)) ?_
        refine .comp_congr ?_ ?_
        · refine .trans (.symm (.tens_assoc (.id (dualWord v₂ ++ dualWord v₁)) (.id v₁) g)) ?_
          exact .rew_congr _ _ (.tens_congr (.tens_id _ _) (.refl _))
        · exact .symm (.tens_assoc (.id (dualWord v₂ ++ dualWord v₁)) f (.id u₂))
      refine .trans (.rew_congr _ _ (.tens_congr hsplit (.symm (.id_comp _)))) ?_
      refine .trans (.rew_congr _ _ (.symm (.interchange _ _ _ _))) ?_
      refine .trans (.symm (.rew_comp _ (show ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ u₂)) ++ dualWord u₂ =
        ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (u₂ ++ dualWord u₂) by simp [List.append_assoc]) _ _ _)) ?_
      refine .comp_congr ?_ ?_
      · refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
      · refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (piv_tens_assoc_inv _ (.id u₂) (.id (dualWord u₂)))) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        exact .rew_congr _ _ (.tens_congr (.refl _) (.tens_id u₂ (dualWord u₂)))
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_congr hfg (.refl _)))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_assoc _ _ _))) ?_
    -- Commute `cupW (dualWord u₂)` UP past `id (v₂* ++ v₁*) ⊗ f` via `piv_slide_state_right`!
    have hslide_f : PivEq
        (.comp
          (.rew (show ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ (u₂ ++ dualWord u₂) =
                      (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ by simp [List.append_assoc]) rfl
            (.tens (.tens (.id (dualWord v₂ ++ dualWord v₁)) f) (.id (u₂ ++ dualWord u₂))))
          (.rew (List.append_nil ((dualWord v₂ ++ dualWord v₁) ++ u₁))
                (show ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
                      (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ by
                  simp [dualWord_dualWord, List.append_assoc])
            (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ u₁)) (cupW (dualWord u₂)))))
        (.comp
          (.rew (List.append_nil ((dualWord v₂ ++ dualWord v₁) ++ v₁))
                (show ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
                      ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (u₂ ++ dualWord u₂) by
                  simp [dualWord_dualWord, List.append_assoc])
            (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ v₁)) (cupW (dualWord u₂))))
          (.rew rfl rfl
            (.tens (.id (dualWord v₂ ++ dualWord v₁)) f))) := by
      have hs := piv_slide_state_right
        (.rew rfl rfl (.tens (.id (dualWord v₂ ++ dualWord v₁)) f))
        (cupW (S := S) (dualWord u₂))
      refine .symm ?_
      refine .trans (.comp_congr (piv_rew_split (List.append_nil _)
        (show ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
              ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (u₂ ++ dualWord u₂) by rw [dualWord_dualWord u₂]) _) (.refl _)) ?_
      refine .trans (piv_rew_comp_l _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.comp_congr (.refl _) (.rew_rfl _))) ?_
      refine .trans (.rew_congr _ _ hs) ?_
      refine .trans (.symm (.rew_comp rfl
        (show (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂)) =
              (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ by simp [dualWord_dualWord, List.append_assoc]) _ _ _)) ?_
      refine .comp_congr ?_ (.rew_rew _ _ _ _ _)
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      have hgen : ∀ (w : List (O × Pol)) (hw : dualWord (dualWord u₂) = w),
          PivEq
            (.rew (show ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
                        (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ w) ++ dualWord u₂ by simp [hw, List.append_assoc])
                  (show ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
                        ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (w ++ dualWord u₂) by simp [hw])
              (.tens (.tens (.id (dualWord v₂ ++ dualWord v₁)) f) (.id (dualWord (dualWord u₂) ++ dualWord u₂))))
            (.rew (show ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ (w ++ dualWord u₂) =
                        (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ w) ++ dualWord u₂ by simp [List.append_assoc]) rfl
              (.tens (.tens (.id (dualWord v₂ ++ dualWord v₁)) f) (.id (w ++ dualWord u₂)))) := by
        intro w hw; subst hw; exact .refl _
      exact hgen u₂ (dualWord_dualWord u₂)
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_congr (.refl _) hslide_f))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _)))) ?_
    refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
    refine .trans (.symm (.comp_assoc _ _ _)) ?_
    refine .trans ?_ (.comp_assoc _ _ _)
    refine .comp_congr ?_ (.refl _)
    -- Commute `id v₂* ⊗ (capW v₁* ⊗ id (v₂ ++ u₂*))` DOWN past `id (v₂* ++ v₁* ++ v₁) ⊗ g ⊗ id u₂*`!
    have hcomm_g : PivEq
        (.comp
          (.rew (show dualWord v₂ ++ ((dualWord v₁ ++ dualWord (dualWord v₁)) ++ (v₂ ++ dualWord u₂)) =
                      ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ dualWord u₂ by
                  simp [dualWord_dualWord, List.append_assoc])
                (show dualWord v₂ ++ ([] ++ (v₂ ++ dualWord u₂)) = (dualWord v₂ ++ v₂) ++ dualWord u₂ by
                  simp [List.append_assoc])
            (.tens (.id (dualWord v₂)) (.tens (capW (dualWord v₁)) (.id (v₂ ++ dualWord u₂)))))
          (.rew (show (((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ u₂) ++ dualWord u₂ =
                      ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (u₂ ++ dualWord u₂) by simp [List.append_assoc])
                (show (((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ v₂) ++ dualWord u₂ =
                      ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ dualWord u₂ by simp [List.append_assoc])
            (.tens (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ v₁)) g) (.id (dualWord u₂)))))
        (.comp
          (.tens (.tens (.id (dualWord v₂)) g) (.id (dualWord u₂)))
          (.rew rfl
                (show dualWord v₂ ++ (u₂ ++ dualWord u₂) = (dualWord v₂ ++ u₂) ++ dualWord u₂ by simp [List.append_assoc])
            (.tens (.rew (show dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁)) =
                               (dualWord v₂ ++ dualWord v₁) ++ v₁ by simp [dualWord_dualWord, List.append_assoc])
                         (List.append_nil (dualWord v₂))
              (.tens (.id (dualWord v₂)) (capW (dualWord v₁)))) (.id (u₂ ++ dualWord u₂))))) := by
      have hcomm_gen : ∀ (w₁ : List (O × Pol)) (hw₁ : dualWord (dualWord v₁) = w₁),
          PivEq
            (.comp
              (.rew (show dualWord v₂ ++ ((dualWord v₁ ++ dualWord (dualWord v₁)) ++ (v₂ ++ dualWord u₂)) =
                          ((dualWord v₂ ++ dualWord v₁) ++ (w₁ ++ v₂)) ++ dualWord u₂ by
                      simp [hw₁, List.append_assoc])
                    (show dualWord v₂ ++ ([] ++ (v₂ ++ dualWord u₂)) = (dualWord v₂ ++ v₂) ++ dualWord u₂ by
                      simp [List.append_assoc])
                (.tens (.id (dualWord v₂)) (.tens (capW (dualWord v₁)) (.id (v₂ ++ dualWord u₂)))))
              (.rew (show (((dualWord v₂ ++ dualWord v₁) ++ w₁) ++ u₂) ++ dualWord u₂ =
                          ((dualWord v₂ ++ dualWord v₁) ++ w₁) ++ (u₂ ++ dualWord u₂) by simp [List.append_assoc])
                    (show (((dualWord v₂ ++ dualWord v₁) ++ w₁) ++ v₂) ++ dualWord u₂ =
                          ((dualWord v₂ ++ dualWord v₁) ++ (w₁ ++ v₂)) ++ dualWord u₂ by simp [List.append_assoc])
                (.tens (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ w₁)) g) (.id (dualWord u₂)))))
            (.comp
              (.tens (.tens (.id (dualWord v₂)) g) (.id (dualWord u₂)))
              (.rew rfl
                    (show dualWord v₂ ++ (u₂ ++ dualWord u₂) = (dualWord v₂ ++ u₂) ++ dualWord u₂ by simp [List.append_assoc])
                (.tens (.rew (show dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁)) =
                                   (dualWord v₂ ++ dualWord v₁) ++ w₁ by simp [hw₁, List.append_assoc])
                             (List.append_nil (dualWord v₂))
                  (.tens (.id (dualWord v₂)) (capW (dualWord v₁)))) (.id (u₂ ++ dualWord u₂))))) := by
        intro w₁ hw₁; subst hw₁
        have ha : PivEq
            (.rew (show dualWord v₂ ++ ((dualWord v₁ ++ dualWord (dualWord v₁)) ++ (v₂ ++ dualWord u₂)) =
                        ((dualWord v₂ ++ dualWord v₁) ++ (dualWord (dualWord v₁) ++ v₂)) ++ dualWord u₂ by simp [List.append_assoc])
                  (show dualWord v₂ ++ ([] ++ (v₂ ++ dualWord u₂)) = (dualWord v₂ ++ v₂) ++ dualWord u₂ by simp [List.append_assoc])
              (.tens (.id (S := S) (dualWord v₂)) (.tens (capW (dualWord v₁)) (.id (v₂ ++ dualWord u₂)))))
            (.rew (show (dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁))) ++ (v₂ ++ dualWord u₂) =
                        ((dualWord v₂ ++ dualWord v₁) ++ (dualWord (dualWord v₁) ++ v₂)) ++ dualWord u₂ by simp [List.append_assoc])
                  (show (dualWord v₂ ++ []) ++ (v₂ ++ dualWord u₂) = (dualWord v₂ ++ v₂) ++ dualWord u₂ by simp [List.append_assoc])
              (.tens (.tens (.id (dualWord v₂)) (capW (dualWord v₁))) (.id (v₂ ++ dualWord u₂)))) := by
          refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id (dualWord v₂)) (capW (dualWord v₁)) (.id (v₂ ++ dualWord u₂))))) ?_
          exact .rew_rew _ _ _ _ _
        have hb : PivEq
            (.rew (show (((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁)) ++ u₂) ++ dualWord u₂ =
                        ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁)) ++ (u₂ ++ dualWord u₂) by simp [List.append_assoc])
                  (show (((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁)) ++ v₂) ++ dualWord u₂ =
                        ((dualWord v₂ ++ dualWord v₁) ++ (dualWord (dualWord v₁) ++ v₂)) ++ dualWord u₂ by simp [List.append_assoc])
              (.tens (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁))) g) (.id (dualWord u₂))))
            (.rew (show (dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁))) ++ (u₂ ++ dualWord u₂) =
                        ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁)) ++ (u₂ ++ dualWord u₂) by simp [List.append_assoc])
                  (show (dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁))) ++ (v₂ ++ dualWord u₂) =
                        ((dualWord v₂ ++ dualWord v₁) ++ (dualWord (dualWord v₁) ++ v₂)) ++ dualWord u₂ by simp [List.append_assoc])
              (.tens (.id (dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁)))) (.tens g (.id (dualWord u₂))))) := by
          refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁))) g (.id (dualWord u₂)))) ?_
          refine .trans (.rew_rew _ _ _ _ _) ?_
          have hgen2 : ∀ (m : List (O × Pol)) (hm : (dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁) = m),
              PivEq
                (.rew (show ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁)) ++ (u₂ ++ dualWord u₂) =
                            ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁)) ++ (u₂ ++ dualWord u₂) by rfl)
                      (show ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁)) ++ (v₂ ++ dualWord u₂) =
                            ((dualWord v₂ ++ dualWord v₁) ++ (dualWord (dualWord v₁) ++ v₂)) ++ dualWord u₂ by simp [List.append_assoc])
                  (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁))) (.tens g (.id (dualWord u₂)))))
                (.rew (show m ++ (u₂ ++ dualWord u₂) =
                            ((dualWord v₂ ++ dualWord v₁) ++ dualWord (dualWord v₁)) ++ (u₂ ++ dualWord u₂) by rw [hm])
                      (show m ++ (v₂ ++ dualWord u₂) =
                            ((dualWord v₂ ++ dualWord v₁) ++ (dualWord (dualWord v₁) ++ v₂)) ++ dualWord u₂ by simp [← hm, List.append_assoc])
                  (.tens (.id m) (.tens g (.id (dualWord u₂))))) := by
            intro m hm; subst hm; exact .refl _
          exact hgen2 _ (List.append_assoc _ _ _)
        refine .trans (.comp_congr ha hb) ?_
        refine .trans (.rew_comp _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.interchange _ _ _ _)) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.comp_id _) (.id_comp _))) ?_
        refine .trans (.rew_congr _ _ (piv_tens_split_l (.tens (.id (dualWord v₂)) (capW (dualWord v₁))) (.tens g (.id (dualWord u₂))))) ?_
        refine .trans (.symm (.rew_comp _ (show (dualWord v₂ ++ []) ++ (u₂ ++ dualWord u₂) =
          (dualWord v₂ ++ u₂) ++ dualWord u₂ by simp [List.append_assoc]) _ _ _)) ?_
        refine .comp_congr ?_ ?_
        · refine .trans (.rew_congr _ _ (.symm (.tens_assoc (.id (dualWord v₂ ++ [])) g (.id (dualWord u₂))))) ?_
          refine .trans (.rew_rew _ _ _ _ _) ?_
          have hgen3 : ∀ (m : List (O × Pol)) (hm : dualWord v₂ ++ [] = m),
              PivEq
                (.rew (show ((dualWord v₂ ++ []) ++ u₂) ++ dualWord u₂ = (m ++ u₂) ++ dualWord u₂ by rw [← hm])
                      (show ((dualWord v₂ ++ []) ++ v₂) ++ dualWord u₂ = (m ++ v₂) ++ dualWord u₂ by rw [← hm])
                  (.tens (.tens (.id (dualWord v₂ ++ [])) g) (.id (dualWord u₂))))
                (.tens (.tens (.id m) g) (.id (dualWord u₂))) := by
            intro m hm; subst hm; exact .rew_rfl _
          exact hgen3 _ (List.append_nil _)
        · refine .symm (.trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_)
          refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
      exact hcomm_gen v₁ (dualWord_dualWord v₁)
    refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_congr hcomm_g (.refl _))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_assoc _ _ _)) ?_
    -- Commute `cupW (dualWord u₂)` UP past `id v₂* ⊗ capW v₁*` via `piv_slide_state_right`!
    have hslide_cap : PivEq
        (.comp
          (.rew rfl
                (show dualWord v₂ ++ (u₂ ++ dualWord u₂) = (dualWord v₂ ++ u₂) ++ dualWord u₂ by simp [List.append_assoc])
            (.tens (.rew (show dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁)) =
                               (dualWord v₂ ++ dualWord v₁) ++ v₁ by simp [dualWord_dualWord, List.append_assoc])
                         (List.append_nil (dualWord v₂))
              (.tens (.id (S := S) (dualWord v₂)) (capW (dualWord v₁)))) (.id (u₂ ++ dualWord u₂))))
          (.rew (List.append_nil ((dualWord v₂ ++ dualWord v₁) ++ v₁))
                (show ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
                      ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (u₂ ++ dualWord u₂) by rw [dualWord_dualWord u₂])
            (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ v₁)) (cupW (dualWord u₂)))))
        (.comp
          (.rew (List.append_nil (dualWord v₂))
                (show dualWord v₂ ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
                      (dualWord v₂ ++ u₂) ++ dualWord u₂ by simp [dualWord_dualWord, List.append_assoc])
            (.tens (.id (dualWord v₂)) (cupW (dualWord u₂))))
          (.rew (show dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁)) =
                      (dualWord v₂ ++ dualWord v₁) ++ v₁ by simp [dualWord_dualWord, List.append_assoc])
                (List.append_nil (dualWord v₂))
            (.tens (.id (dualWord v₂)) (capW (dualWord v₁))))) := by
      have hs := piv_slide_state_right
        (.rew (show dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁)) =
                    (dualWord v₂ ++ dualWord v₁) ++ v₁ by simp [dualWord_dualWord, List.append_assoc])
              (List.append_nil (dualWord v₂))
          (.tens (.id (dualWord v₂)) (capW (dualWord v₁))))
        (cupW (S := S) (dualWord u₂))
      refine .symm ?_
      refine .trans (.comp_congr (piv_rew_split (List.append_nil _)
        (show dualWord v₂ ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
              (dualWord v₂ ++ u₂) ++ dualWord u₂ by simp [dualWord_dualWord, List.append_assoc]) _) (.refl _)) ?_
      refine .trans (piv_rew_comp_l _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.comp_congr (.refl _) (.rew_rfl _))) ?_
      refine .trans (.rew_congr _ _ hs) ?_
      refine .trans (.symm (.rew_comp rfl
        (show ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
              ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (u₂ ++ dualWord u₂) by rw [dualWord_dualWord u₂]) _ _ _)) ?_
      refine .comp_congr ?_ (.rew_rew _ _ _ _ _)
      have hgen : ∀ (w : List (O × Pol)) (hw : dualWord (dualWord u₂) = w),
          PivEq
            (.rew (show ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
                        ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ (w ++ dualWord u₂) by rw [hw])
                  (show dualWord v₂ ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
                        (dualWord v₂ ++ w) ++ dualWord u₂ by simp [hw, List.append_assoc])
              (.tens (.rew (show dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁)) =
                                 (dualWord v₂ ++ dualWord v₁) ++ v₁ by simp [dualWord_dualWord, List.append_assoc])
                           (List.append_nil (dualWord v₂))
                (.tens (.id (S := S) (dualWord v₂)) (capW (dualWord v₁)))) (.id (dualWord (dualWord u₂) ++ dualWord u₂))))
            (.rew rfl (show dualWord v₂ ++ (w ++ dualWord u₂) = (dualWord v₂ ++ w) ++ dualWord u₂ by simp [List.append_assoc])
              (.tens (.rew (show dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁)) =
                                 (dualWord v₂ ++ dualWord v₁) ++ v₁ by simp [dualWord_dualWord, List.append_assoc])
                           (List.append_nil (dualWord v₂))
                (.tens (.id (dualWord v₂)) (capW (dualWord v₁)))) (.id (w ++ dualWord u₂)))) := by
        intro w hw; subst hw; exact .refl _
      exact hgen u₂ (dualWord_dualWord u₂)
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) hslide_cap)) ?_
    refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
    refine .trans (.symm (.comp_assoc _ _ _)) ?_
    exact .comp_congr (.refl _) (.refl _)
  -- Reassemble under `(...) ⊗ id (dualWord u₁)`
  have hmerge : ∀ {a b c : List (O × Pol)} (p : PivTerm O S b c) (q : PivTerm O S a b),
      PivEq (.comp (.tens p (.id (dualWord u₁))) (.tens q (.id (dualWord u₁))))
        (.tens (.comp p q) (.id (dualWord u₁))) := fun p q =>
    .trans (.interchange p q (.id (dualWord u₁)) (.id (dualWord u₁))) (.tens_congr (.refl _) (.id_comp _))
  have htop : PivEq
      (.comp
        (.tens (.rew (show (dualWord v₂ ++ dualWord (dualWord v₂)) ++ dualWord u₂ = (dualWord v₂ ++ v₂) ++ dualWord u₂ by
                       rw [dualWord_dualWord v₂])
                     (List.nil_append (dualWord u₂))
          (.tens (capW (S := S) (dualWord v₂)) (.id (dualWord u₂)))) (.id (dualWord u₁)))
        (.comp
          (.rew (show (dualWord v₂ ++ ((dualWord v₁ ++ v₁) ++ (v₂ ++ dualWord u₂))) ++ dualWord u₁ =
                      ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                  simp [List.append_assoc])
                (show (dualWord v₂ ++ (v₂ ++ dualWord u₂)) ++ dualWord u₁ =
                      ((dualWord v₂ ++ v₂) ++ dualWord u₂) ++ dualWord u₁ by simp [List.append_assoc])
            (.tens
              (.rew (show dualWord v₂ ++ ((dualWord v₁ ++ dualWord (dualWord v₁)) ++ (v₂ ++ dualWord u₂)) =
                          dualWord v₂ ++ ((dualWord v₁ ++ v₁) ++ (v₂ ++ dualWord u₂)) by rw [dualWord_dualWord v₁])
                    (show dualWord v₂ ++ ([] ++ (v₂ ++ dualWord u₂)) = dualWord v₂ ++ (v₂ ++ dualWord u₂) by simp)
                (.tens (.id (dualWord v₂)) (.tens (capW (dualWord v₁)) (.id (v₂ ++ dualWord u₂)))))
              (.id (dualWord u₁))))
          (.comp
            (.rew (show (((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ dualWord u₂) ++ dualWord u₁ =
                        ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                    simp [List.append_assoc])
                  (show (((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ dualWord u₂) ++ dualWord u₁ =
                        ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                    simp [List.append_assoc])
              (.tens (.tens (.tens (.id (dualWord v₂ ++ dualWord v₁)) (.tens f g)) (.id (dualWord u₂))) (.id (dualWord u₁))))
            (.rew rfl
                  (show (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ ++ dualWord u₁ =
                        ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                    simp [List.append_assoc])
              (.tens (.rew (List.append_nil ((dualWord v₂ ++ dualWord v₁) ++ u₁))
                           (show ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ (dualWord (dualWord u₂) ++ dualWord u₂) =
                                 (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ by
                             simp [dualWord_dualWord, List.append_assoc])
                (.tens (.id ((dualWord v₂ ++ dualWord v₁) ++ u₁)) (cupW (dualWord u₂)))) (.id (dualWord u₁)))))))
      (.rew rfl rfl
        (.tens
          (.comp (rightMate g)
            (.comp
              (.rew (show dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁)) = (dualWord v₂ ++ dualWord v₁) ++ v₁ by
                      simp [dualWord_dualWord, List.append_assoc])
                    (List.append_nil (dualWord v₂))
                (.tens (.id (dualWord v₂)) (capW (dualWord v₁))))
              (.rew rfl rfl
                (.tens (.id (dualWord v₂ ++ dualWord v₁)) f))))
          (.id (dualWord u₁)))) := by
    have hp1 : PivEq
        (.rew (show (dualWord v₂ ++ ((dualWord v₁ ++ v₁) ++ (v₂ ++ dualWord u₂))) ++ dualWord u₁ =
                    ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                simp [List.append_assoc])
              (show (dualWord v₂ ++ (v₂ ++ dualWord u₂)) ++ dualWord u₁ =
                    ((dualWord v₂ ++ v₂) ++ dualWord u₂) ++ dualWord u₁ by simp [List.append_assoc])
          (.tens
            (.rew (show dualWord v₂ ++ ((dualWord v₁ ++ dualWord (dualWord v₁)) ++ (v₂ ++ dualWord u₂)) =
                        dualWord v₂ ++ ((dualWord v₁ ++ v₁) ++ (v₂ ++ dualWord u₂)) by rw [dualWord_dualWord v₁])
                  (show dualWord v₂ ++ ([] ++ (v₂ ++ dualWord u₂)) = dualWord v₂ ++ (v₂ ++ dualWord u₂) by simp)
              (.tens (.id (S := S) (dualWord v₂)) (.tens (capW (dualWord v₁)) (.id (v₂ ++ dualWord u₂)))))
            (.id (dualWord u₁))))
        (.rew (show (((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ dualWord u₂) ++ dualWord u₁ =
                    ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                simp [List.append_assoc]) rfl
          (.tens
            (.rew (show dualWord v₂ ++ ((dualWord v₁ ++ dualWord (dualWord v₁)) ++ (v₂ ++ dualWord u₂)) =
                        ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ dualWord u₂ by
                    simp [dualWord_dualWord, List.append_assoc])
                  (show dualWord v₂ ++ ([] ++ (v₂ ++ dualWord u₂)) = (dualWord v₂ ++ v₂) ++ dualWord u₂ by
                    simp [List.append_assoc])
              (.tens (.id (dualWord v₂)) (.tens (capW (dualWord v₁)) (.id (v₂ ++ dualWord u₂)))))
            (.id (dualWord u₁)))) := by
      refine .trans (.rew_congr _ _ (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      exact .symm (.trans (.rew_congr _ _ (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _))) (.rew_rew _ _ _ _ _))
    have hp2 : PivEq
        (.rew (show (((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ dualWord u₂) ++ dualWord u₁ =
                    ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                simp [List.append_assoc])
              (show (((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ dualWord u₂) ++ dualWord u₁ =
                    ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                simp [List.append_assoc])
          (.tens (.tens (.tens (.id (dualWord v₂ ++ dualWord v₁)) (.tens f g)) (.id (dualWord u₂))) (.id (dualWord u₁))))
        (.rew (show ((((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂) ++ dualWord u₁ =
                    ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                simp [List.append_assoc])
              (show (((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ dualWord u₂) ++ dualWord u₁ =
                    ((dualWord v₂ ++ dualWord v₁) ++ (v₁ ++ v₂)) ++ (dualWord u₂ ++ dualWord u₁) by
                simp [List.append_assoc])
          (.tens
            (.rew (show ((dualWord v₂ ++ dualWord v₁) ++ (u₁ ++ u₂)) ++ dualWord u₂ =
                        (((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ u₂) ++ dualWord u₂ by simp [List.append_assoc])
                  rfl
              (.tens (.tens (.id (dualWord v₂ ++ dualWord v₁)) (.tens f g)) (.id (dualWord u₂))))
            (.id (dualWord u₁)))) :=
      .symm (.trans (.rew_congr _ _ (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _))) (.rew_rew _ _ _ _ _))
    refine .trans (.comp_congr (.refl _) (.comp_congr hp1 (.comp_congr hp2 (.refl _)))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.rew_comp _ _ _ _ _))) ?_
    refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.rew_congr _ _ (hmerge _ _)))) ?_
    refine .trans (.comp_congr (.refl _) (.rew_comp _ _ _ _ _)) ?_
    refine .trans (.comp_congr (.refl _) (.rew_congr _ _ (hmerge _ _))) ?_
    refine .trans (piv_rew_comp_r _ rfl _ _) ?_
    refine .trans (.rew_congr _ _ (.comp_congr (.rew_rfl _) (.refl _))) ?_
    refine .trans (.rew_congr _ _ (hmerge _ _)) ?_
    exact .rew_congr _ _ (.tens_congr hM (.refl _))
  refine .trans (.comp_congr htop (.refl _)) ?_
  refine .trans (.comp_congr (.rew_congr _ _ (.symm (hmerge (rightMate g) _))) (.refl _)) ?_
  refine .trans (.comp_congr (.symm (.trans (piv_rew_comp_r _ rfl _ _) (.rew_congr _ _ (.comp_congr (.rew_rfl _) (.refl _))))) (.refl _)) ?_
  refine .trans (.comp_assoc _ _ _) ?_
  refine .trans (.comp_congr (.refl _) ?_) (.symm (piv_tens_split_r (rightMate g) (rightMate f)))
  refine .trans (.comp_congr (.rew_congr _ _ (.symm (hmerge _ _))) (.refl _)) ?_
  refine .trans (.comp_congr (.symm (.rew_comp _
    (show ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ dualWord u₁ =
          dualWord v₂ ++ ((dualWord v₁ ++ v₁) ++ dualWord u₁) by simp [List.append_assoc]) _ _ _)) (.refl _)) ?_
  refine .trans (.comp_assoc _ _ _) ?_
  have hR1 : PivEq
      (.rew (show ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ dualWord u₁ =
                  dualWord v₂ ++ ((dualWord v₁ ++ v₁) ++ dualWord u₁) by simp [List.append_assoc]) rfl
        (.tens (.rew (show dualWord v₂ ++ (dualWord v₁ ++ dualWord (dualWord v₁)) =
                           (dualWord v₂ ++ dualWord v₁) ++ v₁ by simp [dualWord_dualWord, List.append_assoc])
                     (List.append_nil (dualWord v₂))
          (.tens (.id (S := S) (dualWord v₂)) (capW (dualWord v₁)))) (.id (dualWord u₁))))
      (.tens (.id (dualWord v₂))
        (.rew (show (dualWord v₁ ++ dualWord (dualWord v₁)) ++ dualWord u₁ =
                    (dualWord v₁ ++ v₁) ++ dualWord u₁ by rw [dualWord_dualWord v₁])
              (List.nil_append (dualWord u₁))
          (.tens (capW (dualWord v₁)) (.id (dualWord u₁))))) := by
    refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id (dualWord v₂)) (capW (dualWord v₁)) (.id (dualWord u₁)))) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .symm (.trans (.tens_congr (.symm (.rew_rfl _)) (.refl _)) (.rew_tens _ _ _ _ _ _))
  have hR2 : PivEq
      (.rew rfl
            (show ((dualWord v₂ ++ dualWord v₁) ++ v₁) ++ dualWord u₁ =
                  dualWord v₂ ++ ((dualWord v₁ ++ v₁) ++ dualWord u₁) by simp [List.append_assoc])
        (.tens (.rew rfl rfl (.tens (.id (dualWord v₂ ++ dualWord v₁)) f)) (.id (dualWord u₁))))
      (.rew (show dualWord v₂ ++ ((dualWord v₁ ++ u₁) ++ dualWord u₁) =
                  ((dualWord v₂ ++ dualWord v₁) ++ u₁) ++ dualWord u₁ by simp [List.append_assoc]) rfl
        (.tens (.id (dualWord v₂)) (.tens (.tens (.id (dualWord v₁)) f) (.id (dualWord u₁))))) := by
    refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (.tens_congr (.symm (.tens_id (dualWord v₂) (dualWord v₁))) (.refl _)) (.refl _))) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (piv_tens_assoc_inv (.id (dualWord v₂)) (.id (dualWord v₁)) f) (.refl _))) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
    refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
    refine .trans (.rew_rew _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id (dualWord v₂)) (.tens (.id (dualWord v₁)) f) (.id (dualWord u₁)))) ?_
    exact .rew_rew _ _ _ _ _
  refine .trans (.comp_congr hR1 (.trans (.comp_congr hR2 (.refl _)) (.trans (.rew_comp _ _ _ _ _) (.rew_rfl _)))) ?_
  have hmv : ∀ {a b c : List (O × Pol)} (p : PivTerm O S b c) (q : PivTerm O S a b),
      PivEq (.comp (.tens (.id (dualWord v₂)) p) (.tens (.id (dualWord v₂)) q))
        (.tens (.id (dualWord v₂)) (.comp p q)) := fun p q =>
    .trans (.interchange (.id (dualWord v₂)) (.id (dualWord v₂)) p q) (.tens_congr (.id_comp _) (.refl _))
  exact .trans (.comp_congr (.refl _) (hmv _ _)) (hmv _ _)

/-- Part 4a: Left mate equals right mate for every term in an arbitrary box signature `S`. -/
private theorem leftMate_eq_rightMate {O : Type} {S : BoxSig O}
    {u v : List (O × Pol)} (f : PivTerm O S u v) :
    PivEq (leftMate f) (rightMate f) := by
  induction f with
  | id w => exact .trans (leftMate_id w) (.symm (rightMate_id w))
  | box b => exact .piv_box b
  | cup x =>
    rcases x with ⟨a, p⟩
    have hempty : PivEq (leftMate (S := EmptySig O) (.cup (a, p))) (rightMate (S := EmptySig O) (.cup (a, p))) := by
      apply evalPlanar_complete
      cases p <;> simp [evalPlanar, leftMate, rightMate, cupW, capW, dualWord, dualWire, Pol.flip,
        actTerm, idForest, insertCupAt, applyCapAt, PlanarForest.boundary, PlanarForest.append,
        PlanarForest.peelLast, PlanarForest.addLoops] <;> exact forestEq_refl _
    have h := embedEmpty_pivEq (S := S) hempty
    rw [embedEmpty_leftMate, embedEmpty_rightMate] at h
    exact h
  | cap x =>
    rcases x with ⟨a, p⟩
    have hempty : PivEq (leftMate (S := EmptySig O) (.cap (a, p))) (rightMate (S := EmptySig O) (.cap (a, p))) := by
      apply evalPlanar_complete
      cases p <;> simp [evalPlanar, leftMate, rightMate, cupW, capW, dualWord, dualWire, Pol.flip,
        actTerm, idForest, insertCupAt, applyCapAt, PlanarForest.boundary, PlanarForest.append,
        PlanarForest.peelLast, PlanarForest.addLoops] <;> exact forestEq_refl _
    have h := embedEmpty_pivEq (S := S) hempty
    rw [embedEmpty_leftMate, embedEmpty_rightMate] at h
    exact h
  | comp g f ihg ihf =>
    exact .trans (leftMate_comp g f)
      (.trans (.comp_congr ihf ihg) (.symm (rightMate_comp g f)))
  | tens f g ihf ihg =>
    exact .trans (leftMate_tens f g)
      (.trans (.rew_congr _ _ (.tens_congr ihg ihf)) (.symm (rightMate_tens f g)))
  | rew hu hv f ih =>
    subst hu; subst hv
    exact .trans (leftMate_congr (.rew_rfl f)) (.trans ih (.symm (rightMate_congr (.rew_rfl f))))

/-- Part 4b: Double 180° box rotation equals the original morphism (up to `dualWord_dualWord`). -/
private theorem leftMate_leftMate {O : Type} {S : BoxSig O} {u v : List (O × Pol)}
    (f : PivTerm O S u v) :
    PivEq (leftMate (leftMate f))
      (.rew (dualWord_dualWord u).symm (dualWord_dualWord v).symm f) := by
  refine .trans (leftMate_congr (leftMate_eq_rightMate f)) ?_
  -- Now prove `PivEq (leftMate (rightMate f)) (.rew (dualWord_dualWord u).symm (dualWord_dualWord v).symm f)`!
  refine piv_rew_symm (hu := dualWord_dualWord u) (hv := dualWord_dualWord v) ?_
  -- Work directly on `u → v` by rewriting the outer endpoints
  have hdu : dualWord (dualWord u) = u := dualWord_dualWord u
  have hdv : dualWord (dualWord v) = v := dualWord_dualWord v
  unfold leftMate rightMate
  -- Push outer `.rew hdu hdv` into the 3 stages of `leftMate`
  have h0_gen : ∀ (u' v' : List (O × Pol)) (hu' : dualWord (dualWord u) = u') (hv' : dualWord (dualWord v) = v'),
      PivEq
        (.rew hu' hv'
          (.comp (.rew rfl (List.append_nil _)
              (.tens (.id (dualWord (dualWord v))) (capW (dualWord u))))
            (.comp
              (.tens (.id (dualWord (dualWord v)))
                (.tens
                  (.comp (.rew (by rw [hdv]) (List.nil_append _) (.tens (capW (dualWord v)) (.id (dualWord u))))
                    (.comp (.tens (.tens (.id (dualWord v)) f) (.id (dualWord u)))
                      (.rew (List.append_nil _) (by rw [hdu, List.append_assoc])
                        (.tens (.id (dualWord v)) (cupW (dualWord u))))))
                  (.id (dualWord (dualWord u)))))
              (.rew (List.nil_append _) (List.append_assoc _ _ _)
                (.tens (cupW (dualWord v)) (.id (dualWord (dualWord u))))))))
        (.comp
          (.rew (by rw [hu']) (List.append_nil v')
            (.tens (.id v') (capW (dualWord u))))
          (.comp
            (.tens (.id v')
              (.tens (.rew (by rw [hdv]) (List.nil_append _) (.tens (capW (dualWord v)) (.id (dualWord u)))) (.id u')))
            (.comp
              (.tens (.id v')
                (.tens (.tens (.tens (.id (dualWord v)) f) (.id (dualWord u))) (.id u')))
              (.comp
                (.tens (.id v')
                  (.tens (.rew (List.append_nil _) (by rw [hdu, List.append_assoc])
                    (.tens (.id (dualWord v)) (cupW (dualWord u)))) (.id u')))
                (.rew (List.nil_append u') (by rw [hv', List.append_assoc])
                  (.tens (cupW (dualWord v)) (.id u'))))))) := by
    intro u' v' hu' hv'
    subst hu'; subst hv'
    refine .trans (.rew_rfl _) ?_
    refine .comp_congr (.refl _) ?_
    have hsplit : ∀ {a b c d : List (O × Pol)}
        (p : PivTerm O S c d) (q : PivTerm O S b c) (r : PivTerm O S a b),
        PivEq (.tens (.id (dualWord (dualWord v))) (.tens (.comp p (.comp q r)) (.id (dualWord (dualWord u)))))
          (.comp (.tens (.id (dualWord (dualWord v))) (.tens p (.id (dualWord (dualWord u)))))
            (.comp (.tens (.id (dualWord (dualWord v))) (.tens q (.id (dualWord (dualWord u)))))
              (.tens (.id (dualWord (dualWord v))) (.tens r (.id (dualWord (dualWord u))))))) := by
      intro a b c d p q r
      have h2 : ∀ {x y z : List (O × Pol)} (p1 : PivTerm O S y z) (q1 : PivTerm O S x y),
          PivEq (.tens (.id (dualWord (dualWord v))) (.tens (.comp p1 q1) (.id (dualWord (dualWord u)))))
            (.comp (.tens (.id (dualWord (dualWord v))) (.tens p1 (.id (dualWord (dualWord u)))))
              (.tens (.id (dualWord (dualWord v))) (.tens q1 (.id (dualWord (dualWord u)))))) := fun p1 q1 =>
        .symm (.trans (.interchange (.id _) (.id _) _ _)
          (.tens_congr (.id_comp _) (.trans (.interchange p1 q1 (.id _) (.id _)) (.tens_congr (.refl _) (.id_comp _)))))
      exact .trans (h2 p (.comp q r)) (.comp_congr (.refl _) (h2 q r))
    refine .trans (.comp_congr (hsplit _ _ _) (.refl _)) ?_
    exact .trans (.comp_assoc _ _ _) (.comp_congr (.refl _) (.comp_assoc _ _ _))
  have h0 := h0_gen u v hdu hdv
  refine .trans h0 ?_
  -- Slide `cupW (dualWord v)` UP past `cupW (dualWord u)` and `f`, so it immediately cancels `capW (dualWord v)`!
  -- Step A: commute `id v ⊗ ((id v* ⊗ cupW u*) ⊗ id u)` and `cupW v* ⊗ id u`
  have hA : PivEq
      (.comp
        (.tens (.id (S := S) v)
          (.tens (.rew (List.append_nil (dualWord v))
                       (show dualWord v ++ (dualWord (dualWord u) ++ dualWord u) = (dualWord v ++ u) ++ dualWord u by
                         rw [hdu, List.append_assoc])
            (.tens (.id (dualWord v)) (cupW (dualWord u)))) (.id u)))
        (.rew (List.nil_append u)
              (show (dualWord (dualWord v) ++ dualWord v) ++ u = v ++ (dualWord v ++ u) by
                rw [hdv, List.append_assoc])
          (.tens (cupW (dualWord v)) (.id u))))
      (.comp
        (.rew (List.nil_append ((u ++ dualWord u) ++ u))
              (show (dualWord (dualWord v) ++ dualWord v) ++ ((u ++ dualWord u) ++ u) =
                    v ++ (((dualWord v ++ u) ++ dualWord u) ++ u) by
                simp [hdv, List.append_assoc])
          (.tens (cupW (dualWord v)) (.id ((u ++ dualWord u) ++ u))))
        (.rew (List.nil_append u)
              (show (dualWord (dualWord u) ++ dualWord u) ++ u = (u ++ dualWord u) ++ u by rw [hdu])
          (.tens (cupW (dualWord u)) (.id u)))) := by
    have hs := piv_slide_state_left (cupW (S := S) (dualWord v))
      (.rew (List.nil_append u) (by rw [hdu]) (.tens (cupW (dualWord u)) (.id u)))
    refine .symm ?_
    refine .trans (.comp_congr (.symm (.rew_rew (List.nil_append ((u ++ dualWord u) ++ u)) rfl rfl
      (show (dualWord (dualWord v) ++ dualWord v) ++ ((u ++ dualWord u) ++ u) =
            v ++ (((dualWord v ++ u) ++ dualWord u) ++ u) by simp [hdv, List.append_assoc]) _)) (.refl _)) ?_
    refine .trans (piv_rew_comp_l rfl _ _ _) ?_
    refine .trans (.rew_congr _ _ (.trans (.comp_congr (.refl _) (.rew_rfl _)) hs)) ?_
    refine .trans (.symm (.rew_comp rfl
      (show (dualWord (dualWord v) ++ dualWord v) ++ u = v ++ (dualWord v ++ u) by rw [hdv, List.append_assoc]) _ _ _)) ?_
    refine .comp_congr ?_ (.rew_rew _ _ _ _ _)
    have hA_gen : ∀ (v' : List (O × Pol)) (hv' : dualWord (dualWord v) = v'),
        PivEq
          (.rew (show (v' ++ dualWord v) ++ u = v ++ (dualWord v ++ u) by simp [← hv', hdv, List.append_assoc])
                (show (v' ++ dualWord v) ++ ((u ++ dualWord u) ++ u) = v ++ (((dualWord v ++ u) ++ dualWord u) ++ u) by
                  simp [← hv', hdv, List.append_assoc])
            (.tens (.id (S := S) (v' ++ dualWord v))
              (.rew (List.nil_append u) (show (dualWord (dualWord u) ++ dualWord u) ++ u = (u ++ dualWord u) ++ u by rw [hdu])
                (.tens (cupW (dualWord u)) (.id u)))))
          (.rew (show v' ++ (dualWord v ++ u) = v ++ (dualWord v ++ u) by simp [← hv', hdv])
                (show v' ++ (((dualWord v ++ u) ++ dualWord u) ++ u) = v ++ (((dualWord v ++ u) ++ dualWord u) ++ u) by
                  simp [← hv', hdv])
            (.tens (.id v')
              (.tens (.rew (List.append_nil (dualWord v))
                           (show dualWord v ++ (dualWord (dualWord u) ++ dualWord u) = (dualWord v ++ u) ++ dualWord u by
                             rw [hdu, List.append_assoc])
                (.tens (.id (dualWord v)) (cupW (dualWord u)))) (.id u)))) := by
      intro v' hv'
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.tens_id v' (dualWord v))) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id v') (.id (dualWord v)) _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.tens_congr (.symm (.rew_rfl _)) (.refl _)))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.rew_tens _ _ _ _ _ _))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.rew_congr _ _ (.symm (.tens_assoc (.id (dualWord v)) (cupW (dualWord u)) (.id u)))))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.rew_rew _ _ _ _ _))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .symm (.trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _))
        (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _)))) ?_)
      exact .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) (.rew_rew _ _ _ _ _)
    have hA_fin := hA_gen (dualWord (dualWord v)) rfl
    have hA_subst : ∀ (v' : List (O × Pol)) (hv' : v' = v),
        PivEq
          (.rew (show v' ++ (dualWord v ++ u) = v ++ (dualWord v ++ u) by simp [hv'])
                (show v' ++ (((dualWord v ++ u) ++ dualWord u) ++ u) = v ++ (((dualWord v ++ u) ++ dualWord u) ++ u) by
                  simp [hv'])
            (.tens (.id (S := S) v')
              (.tens (.rew (List.append_nil (dualWord v))
                           (show dualWord v ++ (dualWord (dualWord u) ++ dualWord u) = (dualWord v ++ u) ++ dualWord u by
                             rw [hdu, List.append_assoc])
                (.tens (.id (dualWord v)) (cupW (dualWord u)))) (.id u))))
          (.tens (.id v)
            (.tens (.rew (List.append_nil (dualWord v))
                         (show dualWord v ++ (dualWord (dualWord u) ++ dualWord u) = (dualWord v ++ u) ++ dualWord u by
                           rw [hdu, List.append_assoc])
              (.tens (.id (dualWord v)) (cupW (dualWord u)))) (.id u))) := by
      intro v' hv'; subst hv'; exact .rew_rfl _
    exact .trans hA_fin (hA_subst (dualWord (dualWord v)) hdv)
  refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_congr (.refl _) hA))) ?_
  refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _)))) ?_
  -- Step B: commute `id v ⊗ (((id v* ⊗ f) ⊗ id u*) ⊗ id u)` and `cupW v* ⊗ id ((u ++ u*) ++ u)`
  have hB : PivEq
      (.comp
        (.tens (.id (S := S) v) (.tens (.tens (.tens (.id (dualWord v)) f) (.id (dualWord u))) (.id u)))
        (.rew (List.nil_append ((u ++ dualWord u) ++ u))
              (show (dualWord (dualWord v) ++ dualWord v) ++ ((u ++ dualWord u) ++ u) =
                    v ++ (((dualWord v ++ u) ++ dualWord u) ++ u) by simp [hdv, List.append_assoc])
          (.tens (cupW (dualWord v)) (.id ((u ++ dualWord u) ++ u)))))
      (.comp
        (.rew (List.nil_append ((v ++ dualWord u) ++ u))
              (show (dualWord (dualWord v) ++ dualWord v) ++ ((v ++ dualWord u) ++ u) =
                    v ++ (((dualWord v ++ v) ++ dualWord u) ++ u) by simp [hdv, List.append_assoc])
          (.tens (cupW (dualWord v)) (.id ((v ++ dualWord u) ++ u))))
        (.tens (.tens f (.id (dualWord u))) (.id u))) := by
    have hs := piv_slide_state_left (cupW (S := S) (dualWord v))
      (.tens (.tens f (.id (dualWord u))) (.id u))
    refine .symm ?_
    refine .trans (.comp_congr (.symm (.rew_rew (List.nil_append ((v ++ dualWord u) ++ u)) rfl rfl
      (show (dualWord (dualWord v) ++ dualWord v) ++ ((v ++ dualWord u) ++ u) =
            v ++ (((dualWord v ++ v) ++ dualWord u) ++ u) by simp [hdv, List.append_assoc]) _)) (.refl _)) ?_
    refine .trans (piv_rew_comp_l rfl _ _ _) ?_
    refine .trans (.rew_congr _ _ (.trans (.comp_congr (.refl _) (.rew_rfl _)) hs)) ?_
    refine .trans (.symm (.rew_comp rfl
      (show (dualWord (dualWord v) ++ dualWord v) ++ ((u ++ dualWord u) ++ u) =
            v ++ (((dualWord v ++ u) ++ dualWord u) ++ u) by simp [hdv, List.append_assoc]) _ _ _)) ?_
    refine .comp_congr ?_ (.rew_rew _ _ _ _ _)
    have hB_gen : ∀ (v' : List (O × Pol)) (hv' : v' = v),
        PivEq
          (.rew (show (v' ++ dualWord v) ++ ((u ++ dualWord u) ++ u) = v ++ (((dualWord v ++ u) ++ dualWord u) ++ u) by
                  simp [hv', List.append_assoc])
                (show (v' ++ dualWord v) ++ ((v ++ dualWord u) ++ u) = v ++ (((dualWord v ++ v) ++ dualWord u) ++ u) by
                  simp [hv', List.append_assoc])
            (.tens (.id (S := S) (v' ++ dualWord v)) (.tens (.tens f (.id (dualWord u))) (.id u))))
          (.tens (.id v) (.tens (.tens (.tens (.id (dualWord v)) f) (.id (dualWord u))) (.id u))) := by
      intro v' hv'
      have h1 : PivEq
          (.rew (show (v' ++ dualWord v) ++ ((u ++ dualWord u) ++ u) = v ++ (((dualWord v ++ u) ++ dualWord u) ++ u) by
                  simp [hv', List.append_assoc])
                (show (v' ++ dualWord v) ++ ((v ++ dualWord u) ++ u) = v ++ (((dualWord v ++ v) ++ dualWord u) ++ u) by
                  simp [hv', List.append_assoc])
            (.tens (.id (S := S) (v' ++ dualWord v)) (.tens (.tens f (.id (dualWord u))) (.id u))))
          (.rew (show v' ++ (((dualWord v ++ u) ++ dualWord u) ++ u) = v ++ (((dualWord v ++ u) ++ dualWord u) ++ u) by
                  simp [hv'])
                (show v' ++ (((dualWord v ++ v) ++ dualWord u) ++ u) = v ++ (((dualWord v ++ v) ++ dualWord u) ++ u) by
                  simp [hv'])
            (.tens (.id v') (.tens (.tens (.tens (.id (dualWord v)) f) (.id (dualWord u))) (.id u)))) := by
        refine .trans (.rew_congr _ _ (.tens_congr (.symm (.tens_id v' (dualWord v))) (.refl _))) ?_
        refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id v') (.id (dualWord v)) _)) ?_
        refine .trans (.rew_rew _ _ _ _ _) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.tens_assoc (.id (dualWord v)) (.tens f (.id (dualWord u))) (.id u))))) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.rew_congr _ _ (.tens_congr (.symm (.tens_assoc (.id (dualWord v)) f (.id (dualWord u)))) (.refl _))))) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.rew_congr _ _ (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _))))) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.rew_rew _ _ _ _ _))) ?_
        refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
        refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
        exact .rew_rew _ _ _ _ _
      refine .trans h1 ?_
      subst hv'; exact .rew_rfl _
    exact hB_gen (dualWord (dualWord v)) hdv
  refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_congr hB (.refl _)))) ?_
  refine .trans (.comp_congr (.refl _) (.comp_congr (.refl _) (.comp_assoc _ _ _))) ?_
  refine .trans (.comp_congr (.refl _) (.symm (.comp_assoc _ _ _))) ?_
  -- Step C: `id v ⊗ ((capW v* ⊗ id u*) ⊗ id u) ∘ (cupW v* ⊗ id ((v ++ u*) ++ u)) = id ((v ++ u*) ++ u)` by `word_snake_right v`!
  have hC : PivEq
      (.comp
        (.tens (.id (S := S) v)
          (.tens (.rew (show (dualWord v ++ dualWord (dualWord v)) ++ dualWord u = (dualWord v ++ v) ++ dualWord u by rw [hdv])
                       (List.nil_append (dualWord u))
            (.tens (capW (dualWord v)) (.id (dualWord u)))) (.id u)))
        (.rew (List.nil_append ((v ++ dualWord u) ++ u))
              (show (dualWord (dualWord v) ++ dualWord v) ++ ((v ++ dualWord u) ++ u) =
                    v ++ (((dualWord v ++ v) ++ dualWord u) ++ u) by simp [hdv, List.append_assoc])
          (.tens (cupW (dualWord v)) (.id ((v ++ dualWord u) ++ u)))))
      (.rew (List.append_assoc v (dualWord u) u).symm rfl (.id (v ++ (dualWord u ++ u)))) := by
    have h1 : PivEq
        (.tens (.id (S := S) v)
          (.tens (.rew (show (dualWord v ++ dualWord (dualWord v)) ++ dualWord u = (dualWord v ++ v) ++ dualWord u by rw [hdv])
                       (List.nil_append (dualWord u))
            (.tens (capW (dualWord v)) (.id (dualWord u)))) (.id u)))
        (.rew (show ((v ++ dualWord v) ++ v) ++ (dualWord u ++ u) = v ++ (((dualWord v ++ v) ++ dualWord u) ++ u) by
                simp [List.append_assoc]) rfl
          (.tens (.rew (show v ++ (dualWord v ++ dualWord (dualWord v)) = (v ++ dualWord v) ++ v by
                         simp [hdv, List.append_assoc])
                       (List.append_nil v)
            (.tens (.id v) (capW (dualWord v))))
            (.id (dualWord u ++ u)))) := by
      refine .symm ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.tens_id (dualWord u) u)))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (.id v) (capW (dualWord v)) (.tens (.id (dualWord u)) (.id u)))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.tens_assoc (capW (dualWord v)) (.id (dualWord u)) (.id u))))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.symm (.rew_rfl _)) (.refl _))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .symm (.trans (.tens_congr (.symm (.rew_rfl _)) (.trans (.tens_congr (.refl _) (.symm (.rew_rfl _))) (.rew_tens _ _ _ _ _ _))) (.rew_tens _ _ _ _ _ _))
    have h2 : PivEq
        (.rew (List.nil_append ((v ++ dualWord u) ++ u))
              (show (dualWord (dualWord v) ++ dualWord v) ++ ((v ++ dualWord u) ++ u) =
                    v ++ (((dualWord v ++ v) ++ dualWord u) ++ u) by simp [hdv, List.append_assoc])
          (.tens (cupW (S := S) (dualWord v)) (.id ((v ++ dualWord u) ++ u))))
        (.rew (List.append_assoc v (dualWord u) u).symm
              (show ((v ++ dualWord v) ++ v) ++ (dualWord u ++ u) = v ++ (((dualWord v ++ v) ++ dualWord u) ++ u) by
                simp [List.append_assoc])
          (.tens (.rew (List.nil_append v)
                       (show (dualWord (dualWord v) ++ dualWord v) ++ v = (v ++ dualWord v) ++ v by rw [hdv])
            (.tens (cupW (dualWord v)) (.id v)))
            (.id (dualWord u ++ u)))) := by
      refine .symm ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.symm (.rew_rfl _)))) ?_
      refine .trans (.rew_congr _ _ (.rew_tens _ _ _ _ _ _)) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (piv_tens_assoc_inv (cupW (dualWord v)) (.id v) (.id (dualWord u ++ u)))) ?_
      refine .trans (.rew_rew _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.refl _) (.tens_id v (dualWord u ++ u)))) ?_
      have hgen : ∀ (w : List (O × Pol)) (hw : w = (v ++ dualWord u) ++ u),
          PivEq
            (.rew (show [] ++ w = (v ++ dualWord u) ++ u by simp [hw])
                  (show (dualWord (dualWord v) ++ dualWord v) ++ w = v ++ (((dualWord v ++ v) ++ dualWord u) ++ u) by
                    simp [hw, hdv, List.append_assoc])
              (.tens (cupW (S := S) (dualWord v)) (.id w)))
            (.rew (List.nil_append ((v ++ dualWord u) ++ u))
                  (show (dualWord (dualWord v) ++ dualWord v) ++ ((v ++ dualWord u) ++ u) =
                        v ++ (((dualWord v ++ v) ++ dualWord u) ++ u) by simp [hdv, List.append_assoc])
              (.tens (cupW (dualWord v)) (.id ((v ++ dualWord u) ++ u)))) := by
        intro w hw; subst hw; exact .refl _
      exact hgen (v ++ (dualWord u ++ u)) (List.append_assoc v (dualWord u) u).symm
    refine .trans (.comp_congr h1 h2) ?_
    refine .trans (.rew_comp _ _ _ _ _) ?_
    refine .trans (.rew_congr _ _ (.interchange _ _ _ _)) ?_
    refine .trans (.rew_congr _ _ (.tens_congr (word_snake_right v) (.id_comp _))) ?_
    exact .rew_congr _ _ (.tens_id v (dualWord u ++ u))
  refine .trans (.comp_congr (.refl _) (.comp_congr hC (.refl _))) ?_
  refine .trans (.comp_congr (.refl _) (.trans (piv_rew_comp_l _ rfl _ _) (.trans (.rew_rfl _) (.id_comp _)))) ?_
  refine .trans (.comp_congr (.refl _) (.symm (.trans (piv_rew_comp_l rfl (List.append_assoc v (dualWord u) u) _ _) (.rew_congr _ _ (.comp_congr (.refl _) (.rew_rfl _)))))) ?_
  -- Step D: `(id v ⊗ capW u*) ∘ ((f ⊗ id u*) ⊗ id u) ∘ (cupW u* ⊗ id u) = f` by `word_snake_right u`!
  refine .trans (.symm (.comp_assoc _ _ _)) ?_
  have hD : PivEq
      (.comp
        (.rew (show v ++ (dualWord u ++ dualWord (dualWord u)) = v ++ (dualWord u ++ u) by rw [hdu])
              (List.append_nil v) (.tens (.id v) (capW (dualWord u))))
        (.rew rfl (List.append_assoc v (dualWord u) u) (.tens (.tens f (.id (dualWord u))) (.id u))))
      (.comp f
        (.rew (show u ++ (dualWord u ++ dualWord (dualWord u)) = (u ++ dualWord u) ++ u by simp [hdu, List.append_assoc])
              (List.append_nil u) (.tens (.id u) (capW (dualWord u))))) := by
    have ht : PivEq (.tens (.tens f (.id (dualWord u))) (.id u))
        (.rew (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm
          (.tens f (.id (dualWord u ++ u)))) :=
      .trans (piv_tens_assoc_inv f (.id (dualWord u)) (.id u))
        (.rew_congr _ _ (.tens_congr (.refl _) (.tens_id (dualWord u) u)))
    refine .trans (.comp_congr (.refl _) (.trans (.rew_congr rfl _ ht) (.rew_rew _ _ _ _ _))) ?_
    have hD_gen : ∀ (u' : List (O × Pol)) (hu' : dualWord (dualWord u) = u'),
        PivEq
          (.comp
            (.rew (show v ++ (dualWord u ++ dualWord (dualWord u)) = v ++ (dualWord u ++ u') by rw [hu'])
                  (List.append_nil v) (.tens (.id v) (capW (dualWord u))))
            (.rew (List.append_assoc u (dualWord u) u').symm rfl (.tens f (.id (dualWord u ++ u')))))
          (.comp f
            (.rew (show u ++ (dualWord u ++ dualWord (dualWord u)) = (u ++ dualWord u) ++ u' by simp [hu', List.append_assoc])
                  (List.append_nil u) (.tens (.id u) (capW (dualWord u))))) := by
      intro u' hu'; subst hu'
      refine .trans (.rew_comp _ _ _ _ _) ?_
      refine .trans (.rew_congr _ _ (.interchange (.id v) f (capW (dualWord u)) (.id (dualWord u ++ dualWord (dualWord u))))) ?_
      refine .trans (.rew_congr _ _ (.tens_congr (.id_comp f) (.comp_id _))) ?_
      refine .trans (.rew_congr _ _ (piv_tens_split_r f (capW (dualWord u)))) ?_
      refine .trans (.symm (.rew_comp _ (List.append_nil u) (List.append_nil v) _ _)) ?_
      exact .comp_congr (.tens_unit_right f) (.refl _)
    exact hD_gen u hdu
  refine .trans (.comp_congr hD (.refl _)) ?_
  refine .trans (.comp_assoc _ _ _) ?_
  exact .trans (.comp_congr (.refl _) (word_snake_right u)) (.comp_id f)

/-! ## Section 6: Universal Property (Strict Pivotal Functor Semantics) -/

private theorem interpObj_append {O : Type} (C : StrictPivotalCat) (ov : O → C.Obj) :
    ∀ (u v : List (O × Pol)),
      interpObj C ov (u ++ v) = C.tensObj (interpObj C ov u) (interpObj C ov v)
  | [], v => (C.tensObj_unit_left (interpObj C ov v)).symm
  | (a, .pos) :: xs, v => by
    simp only [List.cons_append, interpObj]
    rw [interpObj_append C ov xs v, C.tensObj_assoc]
  | (a, .neg) :: xs, v => by
    simp only [List.cons_append, interpObj]
    rw [interpObj_append C ov xs v, C.tensObj_assoc]

private theorem interpObj_dualWire {O : Type} (C : StrictPivotalCat) (ov : O → C.Obj) (x : O × Pol) :
    interpObj C ov [dualWire x] = C.dual (interpObj C ov [x]) := by
  rcases x with ⟨a, p⟩
  cases p
  · simp [dualWire, Pol.flip, interpObj, C.tensObj_unit_right]
  · simp [dualWire, Pol.flip, interpObj, C.tensObj_unit_right, C.dual_dual]

private theorem interpObj_dualWord {O : Type} (C : StrictPivotalCat) (ov : O → C.Obj) :
    ∀ (w : List (O × Pol)),
      interpObj C ov (dualWord w) = C.dual (interpObj C ov w)
  | [] => C.dual_unit.symm
  | (a, .pos) :: xs => by
    have hdc : dualWord ((a, Pol.pos) :: xs) = dualWord xs ++ [dualWire (a, Pol.pos)] := by simp [dualWord]
    rw [hdc, interpObj_append, interpObj_dualWord C ov xs, interpObj_dualWire]
    simp only [interpObj, C.tensObj_unit_right]
    exact (C.dual_tens (ov a) (interpObj C ov xs)).symm
  | (a, .neg) :: xs => by
    have hdc : dualWord ((a, Pol.neg) :: xs) = dualWord xs ++ [dualWire (a, Pol.neg)] := by simp [dualWord]
    rw [hdc, interpObj_append, interpObj_dualWord C ov xs, interpObj_dualWire]
    simp only [interpObj, C.tensObj_unit_right]
    exact (C.dual_tens (C.dual (ov a)) (interpObj C ov xs)).symm

private theorem heq_mp {α β : Sort _} (h : α = β) (x : α) : HEq (Eq.mp h x) x := by
  cases h; rfl

private theorem heq_comp (C : StrictPivotalCat)
    {A B C₁ A' B' C' : C.Obj}
    (hA : A = A') (hB : B = B') (hC : C₁ = C')
    {g : C.Hom B C₁} {g' : C.Hom B' C'}
    {f : C.Hom A B} {f' : C.Hom A' B'}
    (hg : HEq g g') (hf : HEq f f') :
    HEq (C.comp g f) (C.comp g' f') := by
  cases hA; cases hB; cases hC; cases hg; cases hf; rfl

private theorem heq_tensHom (C : StrictPivotalCat)
    {A₁ B₁ A₂ B₂ A₁' B₁' A₂' B₂' : C.Obj}
    (hA₁ : A₁ = A₁') (hB₁ : B₁ = B₁') (hA₂ : A₂ = A₂') (hB₂ : B₂ = B₂')
    {f : C.Hom A₁ B₁} {f' : C.Hom A₁' B₁'}
    {g : C.Hom A₂ B₂} {g' : C.Hom A₂' B₂'}
    (hf : HEq f f') (hg : HEq g g') :
    HEq (C.tensHom f g) (C.tensHom f' g') := by
  cases hA₁; cases hB₁; cases hA₂; cases hB₂; cases hf; cases hg; rfl

private theorem heq_id (C : StrictPivotalCat) {A B : C.Obj} (h : A = B) :
    HEq (C.id A) (C.id B) := by
  cases h; rfl

private def evalCat {O : Type} {S : BoxSig O} (C : StrictPivotalCat) (I : PivInterp O S C) :
    ∀ {u v : List (O × Pol)},
      PivTerm O S u v → C.Hom (interpObj C I.objVal u) (interpObj C I.objVal v)
  | _, _, .id w => C.id (interpObj C I.objVal w)
  | _, _, .box b => I.boxVal b
  | _, _, .comp g f => C.comp (evalCat C I g) (evalCat C I f)
  | _, _, .tens f g =>
    Eq.mp (by rw [← interpObj_append, ← interpObj_append]) (C.tensHom (evalCat C I f) (evalCat C I g))
  | _, _, .cup (a, .pos) =>
    Eq.mp (by simp [interpObj, dualWire, Pol.flip, C.tensObj_unit_right]) (C.cup (I.objVal a))
  | _, _, .cup (a, .neg) =>
    Eq.mp (by simp [interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual]) (C.cup (C.dual (I.objVal a)))
  | _, _, .cap (a, .pos) =>
    Eq.mp (by simp [interpObj, dualWire, Pol.flip, C.tensObj_unit_right]) (C.cap (I.objVal a))
  | _, _, .cap (a, .neg) =>
    Eq.mp (by simp [interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual]) (C.cap (C.dual (I.objVal a)))
  | _, _, .rew hu hv f => Eq.mp (by rw [hu, hv]) (evalCat C I f)

private theorem evalCat_tens_heq {O : Type} {S : BoxSig O} (C : StrictPivotalCat) (I : PivInterp O S C)
    {u₁ v₁ u₂ v₂ : List (O × Pol)} (f : PivTerm O S u₁ v₁) (g : PivTerm O S u₂ v₂) :
    HEq (evalCat C I (.tens f g)) (C.tensHom (evalCat C I f) (evalCat C I g)) :=
  heq_mp _ _

private theorem evalCat_rew_heq {O : Type} {S : BoxSig O} (C : StrictPivotalCat) (I : PivInterp O S C)
    {u u' v v' : List (O × Pol)} (hu : u = u') (hv : v = v') (f : PivTerm O S u v) :
    HEq (evalCat C I (.rew hu hv f)) (evalCat C I f) :=
  heq_mp _ _

private theorem evalCat_cup_heq {O : Type} {S : BoxSig O} (C : StrictPivotalCat) (I : PivInterp O S C)
    (x : O × Pol) :
    HEq (evalCat C I (.cup (S := S) x)) (C.cup (interpObj C I.objVal [x])) := by
  rcases x with ⟨a, p⟩
  cases p
  · simp only [evalCat, interpObj]; rw [C.tensObj_unit_right]; exact heq_mp _ _
  · simp only [evalCat, interpObj]; rw [C.tensObj_unit_right]; exact heq_mp _ _

private theorem evalCat_cap_heq {O : Type} {S : BoxSig O} (C : StrictPivotalCat) (I : PivInterp O S C)
    (x : O × Pol) :
    HEq (evalCat C I (.cap (S := S) x)) (C.cap (interpObj C I.objVal [x])) := by
  rcases x with ⟨a, p⟩
  cases p
  · simp only [evalCat, interpObj]; rw [C.tensObj_unit_right]; exact heq_mp _ _
  · simp only [evalCat, interpObj]; rw [C.tensObj_unit_right]; exact heq_mp _ _

private theorem evalCat_cupW_heq {O : Type} {S : BoxSig O} (C : StrictPivotalCat) (I : PivInterp O S C) :
    ∀ (w : List (O × Pol)),
      HEq (evalCat C I (cupW (S := S) w)) (C.cup (interpObj C I.objVal w))
  | [] => by
    simp only [cupW, evalCat, interpObj]
    exact C.cup_unit.symm
  | x :: xs => by
    have ih := evalCat_cupW_heq C I xs
    let A := interpObj C I.objVal [x]
    let B := interpObj C I.objVal xs
    have hAB : interpObj C I.objVal (x :: xs) = C.tensObj A B := by
      rcases x with ⟨a, p⟩; cases p <;> simp [A, B, interpObj, C.tensObj_unit_right]
    have hdB : interpObj C I.objVal (dualWord xs) = C.dual B := interpObj_dualWord C I.objVal xs
    have hdAB : interpObj C I.objVal (dualWord (x :: xs)) = C.dual (C.tensObj A B) := by
      rw [← hAB]; exact interpObj_dualWord C I.objVal (x :: xs)
    have hdx : interpObj C I.objVal [dualWire x, x] = C.tensObj (C.dual A) A := by
      rcases x with ⟨a, p⟩; cases p <;> simp [A, interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual]
    have hct := (C.cup_tens A B).symm
    refine HEq.trans ?_ (HEq.trans hct (by rw [← hAB]))
    simp only [cupW]
    refine heq_comp C rfl
      (by rw [interpObj_append, hdB, C.tensObj_unit_left])
      (by simp only [interpObj_append, hdAB, hAB, C.dual_tens, C.tensObj_assoc]) ?_
      (HEq.trans ih (heq_mp _ _).symm)
    refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
    refine HEq.trans (evalCat_tens_heq C I (.id (dualWord xs)) (.tens (.cup x) (.id xs))) ?_
    refine heq_tensHom C hdB hdB
      (by rw [interpObj_append, interpObj, C.tensObj_unit_left])
      (by rw [interpObj_append, hdx])
      (heq_id C hdB) ?_
    refine HEq.trans (evalCat_tens_heq C I (.cup x) (.id xs)) ?_
    exact heq_tensHom C rfl hdx rfl rfl (evalCat_cup_heq C I x) HEq.rfl

private theorem evalCat_capW_heq {O : Type} {S : BoxSig O} (C : StrictPivotalCat) (I : PivInterp O S C) :
    ∀ (w : List (O × Pol)),
      HEq (evalCat C I (capW (S := S) w)) (C.cap (interpObj C I.objVal w))
  | [] => by
    simp only [capW, evalCat, interpObj]
    exact C.cap_unit.symm
  | x :: xs => by
    have ih := evalCat_capW_heq C I xs
    let A := interpObj C I.objVal [x]
    let B := interpObj C I.objVal xs
    have hAB : interpObj C I.objVal (x :: xs) = C.tensObj A B := by
      rcases x with ⟨a, p⟩; cases p <;> simp [A, B, interpObj, C.tensObj_unit_right]
    have hdB : interpObj C I.objVal (dualWord xs) = C.dual B := interpObj_dualWord C I.objVal xs
    have hdA : interpObj C I.objVal [dualWire x] = C.dual A := by
      rcases x with ⟨a, p⟩; cases p <;> simp [A, interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual]
    have hdAB : interpObj C I.objVal (dualWord (x :: xs)) = C.dual (C.tensObj A B) := by
      rw [← hAB]; exact interpObj_dualWord C I.objVal (x :: xs)
    have hcapA : interpObj C I.objVal [x, dualWire x] = C.tensObj A (C.dual A) := by
      rcases x with ⟨a, p⟩; cases p <;> simp [A, interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual]
    have hct := (C.cap_tens A B).symm
    refine HEq.trans ?_ (HEq.trans hct (by rw [← hAB]))
    simp only [capW]
    refine heq_comp C
      (by rw [interpObj_append, hAB, hdAB, C.dual_tens, C.tensObj_assoc, C.tensObj_assoc])
      hcapA rfl
      (evalCat_cap_heq C I x) ?_
    refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
    refine HEq.trans (evalCat_tens_heq C I (.id [x]) (.tens (capW xs) (.id [dualWire x]))) ?_
    refine HEq.trans ?_ (heq_mp _ _).symm
    refine heq_tensHom C rfl rfl
      (by rw [interpObj_append, interpObj_append, hdB, hdA])
      (by rw [interpObj_append, interpObj, hdA, C.tensObj_unit_left])
      HEq.rfl ?_
    refine HEq.trans (evalCat_tens_heq C I (capW xs) (.id [dualWire x])) ?_
    exact heq_tensHom C (by rw [interpObj_append, hdB]) rfl hdA hdA ih (heq_id C hdA)

private theorem evalCat_pivEq {O : Type} {S : BoxSig O} (C : StrictPivotalCat) (I : PivInterp O S C)
    {u v : List (O × Pol)} {f g : PivTerm O S u v} (h : PivEq f g) :
    evalCat C I f = evalCat C I g := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | comp_congr _ _ ih1 ih2 => simp only [evalCat, ih1, ih2]
  | tens_congr _ _ ih1 ih2 => simp only [evalCat, ih1, ih2]
  | rew_congr _ _ _ ih => simp only [evalCat, ih]
  | rew_rfl _ => rfl
  | rew_rew _ _ _ _ _ =>
    apply eq_of_heq
    exact HEq.trans (evalCat_rew_heq C I _ _ _) (HEq.trans (evalCat_rew_heq C I _ _ _) (evalCat_rew_heq C I _ _ _).symm)
  | rew_comp hu hv hw g f => subst hu; subst hv; subst hw; rfl
  | rew_tens hu₁ hv₁ hu₂ hv₂ f g => subst hu₁; subst hv₁; subst hu₂; subst hv₂; rfl
  | comp_assoc h g f => exact C.comp_assoc (evalCat C I h) (evalCat C I g) (evalCat C I f)
  | id_comp f => exact C.id_comp (evalCat C I f)
  | comp_id f => exact C.comp_id (evalCat C I f)
  | tens_id u v =>
    apply eq_of_heq
    refine HEq.trans (evalCat_tens_heq C I (.id u) (.id v)) ?_
    simp only [evalCat]
    rw [C.tensHom_id]
    exact heq_id C (interpObj_append C I.objVal u v).symm
  | interchange g₁ f₁ g₂ f₂ =>
    apply eq_of_heq
    simp only [evalCat]
    refine HEq.trans (heq_comp C (interpObj_append C I.objVal _ _) (interpObj_append C I.objVal _ _)
      (interpObj_append C I.objVal _ _) (heq_mp _ _) (heq_mp _ _)) ?_
    rw [C.interchange]
    exact (heq_mp _ _).symm
  | tens_assoc f g h =>
    apply eq_of_heq
    refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
    refine HEq.trans (evalCat_tens_heq C I (.tens f g) h) ?_
    refine HEq.trans (heq_tensHom C (interpObj_append C I.objVal _ _) (interpObj_append C I.objVal _ _) rfl rfl
      (evalCat_tens_heq C I f g) HEq.rfl) ?_
    refine HEq.trans (C.tensHom_assoc (evalCat C I f) (evalCat C I g) (evalCat C I h)) ?_
    refine HEq.trans (heq_tensHom C rfl rfl (interpObj_append C I.objVal _ _).symm (interpObj_append C I.objVal _ _).symm
      HEq.rfl (evalCat_tens_heq C I g h).symm) ?_
    exact (evalCat_tens_heq C I f (.tens g h)).symm
  | tens_unit_left f =>
    apply eq_of_heq
    refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
    refine HEq.trans (evalCat_tens_heq C I (.id []) f) ?_
    exact C.tensHom_unit_left (evalCat C I f)
  | tens_unit_right f =>
    apply eq_of_heq
    refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
    refine HEq.trans (evalCat_tens_heq C I f (.id [])) ?_
    exact C.tensHom_unit_right (evalCat C I f)
  | snake_left x =>
    apply eq_of_heq
    let A := interpObj C I.objVal [x]
    have hdA : interpObj C I.objVal [dualWire x] = C.dual A := by
      rcases x with ⟨a, p⟩; cases p <;> simp [A, interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual]
    have hsn := C.snake_left A
    refine HEq.trans ?_ hsn
    refine heq_comp C
      (C.tensObj_unit_right A).symm
      (by rcases x with ⟨a, p⟩; cases p <;> simp [A, interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual])
      (C.tensObj_unit_left A).symm ?_ ?_
    · refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
      refine HEq.trans (evalCat_tens_heq C I (.cap x) (.id [x])) ?_
      refine HEq.trans ?_ (heq_mp _ _).symm
      exact heq_tensHom C
        (by rcases x with ⟨a, p⟩; cases p <;> simp [A, interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual])
        rfl rfl rfl (evalCat_cap_heq C I x) HEq.rfl
    · refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
      refine HEq.trans (evalCat_tens_heq C I (.id [x]) (.cup x)) ?_
      exact heq_tensHom C rfl rfl rfl
        (by rcases x with ⟨a, p⟩; cases p <;> simp [A, interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual])
        HEq.rfl (evalCat_cup_heq C I x)
  | snake_right x =>
    apply eq_of_heq
    let A := interpObj C I.objVal [x]
    have hdA : interpObj C I.objVal [dualWire x] = C.dual A := by
      rcases x with ⟨a, p⟩; cases p <;> simp [A, interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual]
    have hsn := C.snake_right A
    refine HEq.trans ?_ hsn
    refine heq_comp C
      (C.tensObj_unit_left A).symm
      (by rcases x with ⟨a, p⟩; cases p <;> simp [A, interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.tensObj_assoc, C.dual_dual])
      (C.tensObj_unit_right A).symm ?_ ?_
    · refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
      refine HEq.trans (evalCat_tens_heq C I (.id [x]) (.cap (dualWire x))) ?_
      refine HEq.trans ?_ (heq_mp _ _).symm
      refine heq_tensHom C rfl rfl
        (by rcases x with ⟨a, p⟩; cases p <;> simp [A, interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual])
        rfl HEq.rfl ?_
      exact HEq.trans (evalCat_cap_heq C I (dualWire x))
        (HEq.trans (by rw [hdA]) (heq_mp _ _).symm)
    · refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
      refine HEq.trans (evalCat_tens_heq C I (.cup (dualWire x)) (.id [x])) ?_
      refine HEq.trans ?_ (heq_mp _ _).symm
      refine heq_tensHom C rfl
        (by rcases x with ⟨a, p⟩; cases p <;> simp [A, interpObj, dualWire, Pol.flip, C.tensObj_unit_right, C.dual_dual])
        rfl rfl ?_ HEq.rfl
      have hcup : HEq (C.cup (interpObj C I.objVal [dualWire x])) (C.cup (C.dual A)) := by rw [hdA]
      exact HEq.trans (evalCat_cup_heq C I (dualWire x)) hcup
  | piv_box b =>
    apply eq_of_heq
    let A := interpObj C I.objVal (S.dom b)
    let B := interpObj C I.objVal (S.cod b)
    have hA : interpObj C I.objVal (dualWord (S.dom b)) = C.dual A := interpObj_dualWord C I.objVal (S.dom b)
    have hB : interpObj C I.objVal (dualWord (S.cod b)) = C.dual B := interpObj_dualWord C I.objVal (S.cod b)
    have hL : HEq (evalCat C I (leftMate (.box b)))
        (C.comp (C.tensHom (C.id (C.dual A)) (C.cap B))
          (C.comp (C.tensHom (C.id (C.dual A)) (C.tensHom (I.boxVal b) (C.id (C.dual B))))
            (Eq.mp (congrArg (fun X => C.Hom (C.tensObj C.unit (C.dual B)) X) (C.tensObj_assoc (C.dual A) A (C.dual B)))
              (C.tensHom (C.cup A) (C.id (C.dual B)))))) := by
      unfold leftMate
      refine heq_comp C
        (by rw [hB, C.tensObj_unit_left])
        (by rw [interpObj_append, interpObj_append, hA, hB])
        (by rw [hA, C.tensObj_unit_right]) ?_ ?_
      · refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
        refine HEq.trans (evalCat_tens_heq C I (.id (dualWord (S.dom b))) (capW (S.cod b))) ?_
        exact heq_tensHom C hA hA (by rw [interpObj_append, hB]) rfl
          (heq_id C hA) (evalCat_capW_heq C I (S.cod b))
      · refine heq_comp C
          (by rw [hB, C.tensObj_unit_left])
          (by rw [interpObj_append, interpObj_append, hA, hB])
          (by rw [interpObj_append, interpObj_append, hA, hB]) ?_ ?_
        · refine HEq.trans (evalCat_tens_heq C I (.id (dualWord (S.dom b))) (.tens (.box b) (.id (dualWord (S.cod b))))) ?_
          refine heq_tensHom C hA hA (by rw [interpObj_append, hB]) (by rw [interpObj_append, hB])
            (heq_id C hA) ?_
          refine HEq.trans (evalCat_tens_heq C I (.box b) (.id (dualWord (S.cod b)))) ?_
          exact heq_tensHom C rfl rfl hB hB HEq.rfl (heq_id C hB)
        · refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
          refine HEq.trans (evalCat_tens_heq C I (cupW (S.dom b)) (.id (dualWord (S.cod b)))) ?_
          refine HEq.trans ?_ (heq_mp _ _).symm
          exact heq_tensHom C rfl (by rw [interpObj_append, hA]) hB hB
            (evalCat_cupW_heq C I (S.dom b)) (heq_id C hB)
    have hR : HEq (evalCat C I (rightMate (.box b)))
        (C.comp (Eq.mp (congrArg (fun X => C.Hom (C.tensObj (C.tensObj (C.dual B) X) (C.dual A)) (C.tensObj C.unit (C.dual A)))
                (C.dual_dual B))
              (C.tensHom (C.cap (C.dual B)) (C.id (C.dual A))))
          (C.comp (C.tensHom (C.tensHom (C.id (C.dual B)) (I.boxVal b)) (C.id (C.dual A)))
            (Eq.mp (congrArg (fun X => C.Hom (C.tensObj (C.dual B) C.unit) (C.tensObj (C.tensObj (C.dual B) X) (C.dual A)))
                (C.dual_dual A))
              (Eq.mp (congrArg (fun X => C.Hom (C.tensObj (C.dual B) C.unit) X)
                  (C.tensObj_assoc (C.dual B) (C.dual (C.dual A)) (C.dual A)).symm)
                (C.tensHom (C.id (C.dual B)) (C.cup (C.dual A))))))) := by
      unfold rightMate
      refine heq_comp C
        (by rw [hB, C.tensObj_unit_right])
        (by rw [interpObj_append, interpObj_append, hA, hB])
        (by rw [hA, C.tensObj_unit_left]) ?_ ?_
      · refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
        refine HEq.trans (evalCat_tens_heq C I (capW (dualWord (S.cod b))) (.id (dualWord (S.dom b)))) ?_
        refine HEq.trans ?_ (heq_mp _ _).symm
        exact heq_tensHom C
          (by rw [interpObj_append, hB, interpObj_dualWord, hB]) rfl hA hA
          (HEq.trans (evalCat_capW_heq C I (dualWord (S.cod b))) (by rw [hB]; exact HEq.rfl))
          (heq_id C hA)
      · refine heq_comp C
          (by rw [hB, C.tensObj_unit_right])
          (by rw [interpObj_append, interpObj_append, hA, hB])
          (by rw [interpObj_append, interpObj_append, hA, hB]) ?_ ?_
        · refine HEq.trans (evalCat_tens_heq C I (.tens (.id (dualWord (S.cod b))) (.box b)) (.id (dualWord (S.dom b)))) ?_
          refine heq_tensHom C (by rw [interpObj_append, hB]) (by rw [interpObj_append, hB]) hA hA ?_ (heq_id C hA)
          refine HEq.trans (evalCat_tens_heq C I (.id (dualWord (S.cod b))) (.box b)) ?_
          exact heq_tensHom C hB hB rfl rfl (heq_id C hB) HEq.rfl
        · refine HEq.trans (evalCat_rew_heq C I _ _ _) ?_
          refine HEq.trans (evalCat_tens_heq C I (.id (dualWord (S.cod b))) (cupW (dualWord (S.dom b)))) ?_
          refine HEq.trans ?_ (heq_mp _ _).symm
          refine HEq.trans ?_ (heq_mp _ _).symm
          exact heq_tensHom C hB hB rfl (by rw [interpObj_append, hA, interpObj_dualWord, hA])
            (heq_id C hB)
            (HEq.trans (evalCat_cupW_heq C I (dualWord (S.dom b))) (by rw [hA]; exact HEq.rfl))
    exact HEq.trans hL (HEq.trans (C.pivotal (I.boxVal b)) hR.symm)

end OMA.P_mo_467923

open OMA.P_mo_467923 in
theorem OMA.solution : type_of% @OMA.S_mo_467923.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Soundness & Completeness of the planar graphical language
    intro O u v t₁ t₂
    exact ⟨evalPlanar_sound, evalPlanar_complete⟩
  · -- (2a) Geometric faithfulness: `partnerIdx f` is a non-crossing matching
    intro O f
    exact forest_isNonCrossing f
  · -- (2b) Geometric faithfulness: `partnerIdx` uniquely determines `eraseLoops`
    intro O f₁ f₂ hb hp
    exact partnerIdx_injective_eraseLoops f₁ f₂ hb hp
  · -- (3a) Planar vs. Spherical: CW ≠ CCW
    intro O a
    exact cwLoop_ne_ccwLoop O a
  · -- (3b) Face separation: loop on left ≠ loop on right
    intro O a b
    exact loop_left_ne_right O a b
  · -- (3c) Jordan nesting: nested loop ≠ side-by-side loops
    intro O a b
    exact nestedLoop_ne_sideBySide O a b
  · -- (4) General Signature Box-Rotation Coherence
    intro O S u v f
    exact ⟨leftMate_eq_rightMate f, (dualWord_dualWord u).symm, (dualWord_dualWord v).symm,
      leftMate_leftMate f⟩
  · -- (5a) Contravariant functoriality on composition
    intro O S u v w g f
    exact leftMate_comp g f
  · -- (5b) Contravariant functoriality on tensor
    intro O S u₁ v₁ u₂ v₂ f g
    exact ⟨(dualWord_append v₁ v₂).symm, (dualWord_append u₁ u₂).symm, leftMate_tens f g⟩
  · -- (6) Universal Property
    intro O S C I
    exact ⟨@evalCat O S C I, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun h => evalCat_pivEq C I h⟩

