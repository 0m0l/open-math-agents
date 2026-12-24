import OMAReductions.R_mo_423223_R1

-- Step mo-423223.R1.H2: hypothesis H2 of reduction mo-423223.R1
-- Credit: @ordinarybob

open OMA.S_mo_423223

namespace OMA.P_mo_423223_R1_H2

private def edgeCode (u v : Fin 6) : Nat :=
  let a := min u.1 v.1
  let b := max u.1 v.1
  match a, b with
  | 0, 1 => 0  | 0, 2 => 1  | 0, 3 => 2  | 0, 4 => 3  | 0, 5 => 4
  | 1, 2 => 5  | 1, 3 => 6  | 1, 4 => 7  | 1, 5 => 8
  | 2, 3 => 9  | 2, 4 => 10 | 2, 5 => 11
  | 3, 4 => 12 | 3, 5 => 13
  | 4, 5 => 14
  | _, _ => 15

private def edgePair : Nat → Fin 6 × Fin 6
  | 0  => (0, 1) | 1  => (0, 2) | 2  => (0, 3) | 3  => (0, 4) | 4  => (0, 5)
  | 5  => (1, 2) | 6  => (1, 3) | 7  => (1, 4) | 8  => (1, 5)
  | 9  => (2, 3) | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5)
  | 14 => (4, 5)
  | _  => (0, 0)

private def matchingEdges : List (Nat × Nat × Nat) :=
  [(0, 9, 14), (0, 10, 13), (0, 11, 12),
   (1, 6, 14), (1, 7, 13),  (1, 8, 12),
   (2, 5, 14), (2, 7, 11),  (2, 8, 10),
   (3, 5, 13), (3, 6, 11),  (3, 8, 9),
   (4, 5, 12), (4, 6, 10),  (4, 7, 9)]

private def compTriples (e : Nat) : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) :=
  match e with
  | 0  => ((9, 14), (10, 13), (11, 12))
  | 1  => ((6, 14), (7, 13),  (8, 12))
  | 2  => ((5, 14), (7, 11),  (8, 10))
  | 3  => ((5, 13), (6, 11),  (8, 9))
  | 4  => ((5, 12), (6, 10),  (7, 9))
  | 5  => ((2, 14), (3, 13),  (4, 12))
  | 6  => ((1, 14), (3, 11),  (4, 10))
  | 7  => ((1, 13), (2, 11),  (4, 9))
  | 8  => ((1, 12), (2, 10),  (3, 9))
  | 9  => ((0, 14), (3, 8),   (4, 7))
  | 10 => ((0, 13), (2, 8),   (4, 6))
  | 11 => ((0, 12), (2, 7),   (3, 6))
  | 12 => ((0, 11), (1, 8),   (4, 5))
  | 13 => ((0, 10), (1, 7),   (3, 5))
  | 14 => ((0, 9),  (1, 6),   (2, 5))
  | _  => ((0, 0),  (0, 0),   (0, 0))

private def hasRainbow (a b c : Nat) : Bool :=
  matchingEdges.any fun (x, y, z) =>
    (a.testBit x && b.testBit y && c.testBit z) ||
    (a.testBit x && b.testBit z && c.testBit y) ||
    (a.testBit y && b.testBit x && c.testBit z) ||
    (a.testBit y && b.testBit z && c.testBit x) ||
    (a.testBit z && b.testBit x && c.testBit y) ||
    (a.testBit z && b.testBit y && c.testBit x)

private def findBadFor (x y : Nat) : Nat → Option ((Nat × Nat) × (Nat × Nat))
  | 0 => none
  | e + 1 =>
    if x.testBit e then
      let ((p1, q1), (p2, q2), (p3, q3)) := compTriples e
      let m1 := y.testBit p1 && y.testBit q1
      let m2 := y.testBit p2 && y.testBit q2
      let m3 := y.testBit p3 && y.testBit q3
      if m1 && !m2 && !m3 then some ((p2, q2), (p3, q3))
      else if !m1 && m2 && !m3 then some ((p1, q1), (p3, q3))
      else if !m1 && !m2 && m3 then some ((p1, q1), (p2, q2))
      else findBadFor x y e
    else findBadFor x y e

private def addPair (m : Nat) (p : Nat × Nat) : Nat :=
  m ||| (1 <<< p.1) ||| (1 <<< p.2)

private def refute : Nat → Nat → Nat → Nat → Bool
  | 0, a, b, c => hasRainbow a b c
  | fuel + 1, a, b, c =>
    if hasRainbow a b c then true
    else match findBadFor a b 15 with
    | some (o1, o2) => refute fuel a (addPair b o1) c && refute fuel a (addPair b o2) c
    | none => match findBadFor a c 15 with
    | some (o1, o2) => refute fuel a b (addPair c o1) && refute fuel a b (addPair c o2)
    | none => match findBadFor b a 15 with
    | some (o1, o2) => refute fuel (addPair a o1) b c && refute fuel (addPair a o2) b c
    | none => match findBadFor b c 15 with
    | some (o1, o2) => refute fuel a b (addPair c o1) && refute fuel a b (addPair c o2)
    | none => match findBadFor c a 15 with
    | some (o1, o2) => refute fuel (addPair a o1) b c && refute fuel (addPair a o2) b c
    | none => match findBadFor c b 15 with
    | some (o1, o2) => refute fuel a (addPair b o1) c && refute fuel a (addPair b o2) c
    | none => false

private def maskOf (t : Nat × Nat × Nat) : Nat :=
  (1 <<< t.1) ||| (1 <<< t.2.1) ||| (1 <<< t.2.2)

private def mA0 : Nat := maskOf (0, 9, 14)

private lemma all_refuted :
    (matchingEdges.all fun tB => matchingEdges.all fun tC =>
      refute 7 mA0 (maskOf tB) (maskOf tC)) = true := by
  decide

private def SubMask (m M : Nat) : Prop :=
  ∀ e : Nat, m.testBit e = true → M.testBit e = true

private lemma testBit_one_shiftLeft (p e : Nat) : (1 <<< p).testBit e = true ↔ e = p := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hge, hb⟩
    by_cases hz : e - p = 0
    · omega
    · exfalso
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at hb
      have hlt : 1 < 2 ^ (e - p) := Nat.one_lt_two_pow hz
      rw [Nat.div_eq_of_lt hlt] at hb
      omega
  · rintro rfl; simp

private lemma subMask_addPair {m M : Nat} {p : Nat × Nat}
    (hm : SubMask m M) (h1 : M.testBit p.1 = true) (h2 : M.testBit p.2 = true) :
    SubMask (addPair m p) M := by
  intro e he
  simp only [addPair, Nat.testBit_lor, Bool.or_eq_true, testBit_one_shiftLeft] at he
  rcases he with (he | rfl) | rfl
  · exact hm e he
  · exact h1
  · exact h2

private def ValidTriple (A B C : Nat) : Prop :=
  hasRainbow A B C = false ∧
  (∀ e < 15,
    let ((p1, q1), (p2, q2), (p3, q3)) := compTriples e
    (A.testBit e = true →
      ((B.testBit p1 = true ∧ B.testBit q1 = true) →
        (B.testBit p2 = true ∧ B.testBit q2 = true) ∨ (B.testBit p3 = true ∧ B.testBit q3 = true)) ∧
      ((B.testBit p2 = true ∧ B.testBit q2 = true) →
        (B.testBit p1 = true ∧ B.testBit q1 = true) ∨ (B.testBit p3 = true ∧ B.testBit q3 = true)) ∧
      ((B.testBit p3 = true ∧ B.testBit q3 = true) →
        (B.testBit p1 = true ∧ B.testBit q1 = true) ∨ (B.testBit p2 = true ∧ B.testBit q2 = true))) ∧
    (A.testBit e = true →
      ((C.testBit p1 = true ∧ C.testBit q1 = true) →
        (C.testBit p2 = true ∧ C.testBit q2 = true) ∨ (C.testBit p3 = true ∧ C.testBit q3 = true)) ∧
      ((C.testBit p2 = true ∧ C.testBit q2 = true) →
        (C.testBit p1 = true ∧ C.testBit q1 = true) ∨ (C.testBit p3 = true ∧ C.testBit q3 = true)) ∧
      ((C.testBit p3 = true ∧ C.testBit q3 = true) →
        (C.testBit p1 = true ∧ C.testBit q1 = true) ∨ (C.testBit p2 = true ∧ C.testBit q2 = true))) ∧
    (B.testBit e = true →
      ((A.testBit p1 = true ∧ A.testBit q1 = true) →
        (A.testBit p2 = true ∧ A.testBit q2 = true) ∨ (A.testBit p3 = true ∧ A.testBit q3 = true)) ∧
      ((A.testBit p2 = true ∧ A.testBit q2 = true) →
        (A.testBit p1 = true ∧ A.testBit q1 = true) ∨ (A.testBit p3 = true ∧ A.testBit q3 = true)) ∧
      ((A.testBit p3 = true ∧ A.testBit q3 = true) →
        (A.testBit p1 = true ∧ A.testBit q1 = true) ∨ (A.testBit p2 = true ∧ A.testBit q2 = true))) ∧
    (B.testBit e = true →
      ((C.testBit p1 = true ∧ C.testBit q1 = true) →
        (C.testBit p2 = true ∧ C.testBit q2 = true) ∨ (C.testBit p3 = true ∧ C.testBit q3 = true)) ∧
      ((C.testBit p2 = true ∧ C.testBit q2 = true) →
        (C.testBit p1 = true ∧ C.testBit q1 = true) ∨ (C.testBit p3 = true ∧ C.testBit q3 = true)) ∧
      ((C.testBit p3 = true ∧ C.testBit q3 = true) →
        (C.testBit p1 = true ∧ C.testBit q1 = true) ∨ (C.testBit p2 = true ∧ C.testBit q2 = true))) ∧
    (C.testBit e = true →
      ((A.testBit p1 = true ∧ A.testBit q1 = true) →
        (A.testBit p2 = true ∧ A.testBit q2 = true) ∨ (A.testBit p3 = true ∧ A.testBit q3 = true)) ∧
      ((A.testBit p2 = true ∧ A.testBit q2 = true) →
        (A.testBit p1 = true ∧ A.testBit q1 = true) ∨ (A.testBit p3 = true ∧ A.testBit q3 = true)) ∧
      ((A.testBit p3 = true ∧ A.testBit q3 = true) →
        (A.testBit p1 = true ∧ A.testBit q1 = true) ∨ (A.testBit p2 = true ∧ A.testBit q2 = true))) ∧
    (C.testBit e = true →
      ((B.testBit p1 = true ∧ B.testBit q1 = true) →
        (B.testBit p2 = true ∧ B.testBit q2 = true) ∨ (B.testBit p3 = true ∧ B.testBit q3 = true)) ∧
      ((B.testBit p2 = true ∧ B.testBit q2 = true) →
        (B.testBit p1 = true ∧ B.testBit q1 = true) ∨ (B.testBit p3 = true ∧ B.testBit q3 = true)) ∧
      ((B.testBit p3 = true ∧ B.testBit q3 = true) →
        (B.testBit p1 = true ∧ B.testBit q1 = true) ∨ (B.testBit p2 = true ∧ B.testBit q2 = true))))

private lemma hasRainbow_mono {a b c A B C : Nat}
    (ha : SubMask a A) (hb : SubMask b B) (hc : SubMask c C)
    (hr : hasRainbow a b c = true) : hasRainbow A B C = true := by
  simp only [hasRainbow, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hr ⊢
  rcases hr with ⟨⟨x, y, z⟩, hmem, h⟩
  refine ⟨(x, y, z), hmem, ?_⟩
  rcases h with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
    ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
  · left; left; left; left; left; exact ⟨⟨ha _ h1, hb _ h2⟩, hc _ h3⟩
  · left; left; left; left; right; exact ⟨⟨ha _ h1, hb _ h2⟩, hc _ h3⟩
  · left; left; left; right; exact ⟨⟨ha _ h1, hb _ h2⟩, hc _ h3⟩
  · left; left; right; exact ⟨⟨ha _ h1, hb _ h2⟩, hc _ h3⟩
  · left; right; exact ⟨⟨ha _ h1, hb _ h2⟩, hc _ h3⟩
  · right; exact ⟨⟨ha _ h1, hb _ h2⟩, hc _ h3⟩

private lemma findBadFor_sound {x y X Y : Nat} {k : Nat} {o1 o2 : Nat × Nat}
    (hk : k ≤ 15) (hx : SubMask x X) (hy : SubMask y Y)
    (hprop : ∀ e < 15,
      let ((p1, q1), (p2, q2), (p3, q3)) := compTriples e
      X.testBit e = true →
      ((Y.testBit p1 = true ∧ Y.testBit q1 = true) →
        (Y.testBit p2 = true ∧ Y.testBit q2 = true) ∨ (Y.testBit p3 = true ∧ Y.testBit q3 = true)) ∧
      ((Y.testBit p2 = true ∧ Y.testBit q2 = true) →
        (Y.testBit p1 = true ∧ Y.testBit q1 = true) ∨ (Y.testBit p3 = true ∧ Y.testBit q3 = true)) ∧
      ((Y.testBit p3 = true ∧ Y.testBit q3 = true) →
        (Y.testBit p1 = true ∧ Y.testBit q1 = true) ∨ (Y.testBit p2 = true ∧ Y.testBit q2 = true)))
    (hf : findBadFor x y k = some (o1, o2)) :
    SubMask (addPair y o1) Y ∨ SubMask (addPair y o2) Y := by
  induction k with
  | zero => simp [findBadFor] at hf
  | succ e ih =>
    dsimp only [findBadFor] at hf
    by_cases hxe : x.testBit e = true
    · rw [if_pos hxe] at hf
      have hpe := hprop e (by omega)
      generalize hct : compTriples e = ct at hf hpe
      rcases ct with ⟨⟨p1, q1⟩, ⟨p2, q2⟩, ⟨p3, q3⟩⟩
      dsimp only at hf hpe
      have hp := hpe (hx e hxe)
      split_ifs at hf with h1 h2 h3
      · cases hf
        simp only [Bool.and_eq_true] at h1
        rcases hp.1 ⟨hy _ h1.1.1.1, hy _ h1.1.1.2⟩ with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (subMask_addPair hy ha hb)
        · exact Or.inr (subMask_addPair hy ha hb)
      · cases hf
        simp only [Bool.and_eq_true] at h2
        rcases hp.2.1 ⟨hy _ h2.1.2.1, hy _ h2.1.2.2⟩ with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (subMask_addPair hy ha hb)
        · exact Or.inr (subMask_addPair hy ha hb)
      · cases hf
        simp only [Bool.and_eq_true] at h3
        rcases hp.2.2 ⟨hy _ h3.2.1, hy _ h3.2.2⟩ with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (subMask_addPair hy ha hb)
        · exact Or.inr (subMask_addPair hy ha hb)
      · exact ih (by omega) hf
    · rw [if_neg hxe] at hf
      exact ih (by omega) hf

private lemma refute_sound {A B C : Nat} (hv : ValidTriple A B C) :
    ∀ fuel a b c, SubMask a A → SubMask b B → SubMask c C → refute fuel a b c = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro a b c ha hb hc hr
    have := hasRainbow_mono ha hb hc hr
    rw [hv.1] at this
    cases this
  | succ fuel ih =>
    intro a b c ha hb hc hr
    unfold refute at hr
    by_cases hrb : hasRainbow a b c = true
    · have := hasRainbow_mono ha hb hc hrb
      rw [hv.1] at this
      cases this
    · simp only [hrb, Bool.false_eq_true, ↓reduceIte] at hr
      cases h1 : findBadFor a b 15 with
      | some p =>
        rw [h1] at hr
        simp only [Bool.and_eq_true] at hr
        rcases findBadFor_sound le_rfl ha hb (fun e he => (hv.2 e he).1) h1 with hL | hR
        · exact ih a (addPair b p.1) c ha hL hc hr.1
        · exact ih a (addPair b p.2) c ha hR hc hr.2
      | none =>
        rw [h1] at hr
        cases h2 : findBadFor a c 15 with
        | some p =>
          rw [h2] at hr
          simp only [Bool.and_eq_true] at hr
          rcases findBadFor_sound le_rfl ha hc (fun e he => (hv.2 e he).2.1) h2 with hL | hR
          · exact ih a b (addPair c p.1) ha hb hL hr.1
          · exact ih a b (addPair c p.2) ha hb hR hr.2
        | none =>
          rw [h2] at hr
          cases h3 : findBadFor b a 15 with
          | some p =>
            rw [h3] at hr
            simp only [Bool.and_eq_true] at hr
            rcases findBadFor_sound le_rfl hb ha (fun e he => (hv.2 e he).2.2.1) h3 with hL | hR
            · exact ih (addPair a p.1) b c hL hb hc hr.1
            · exact ih (addPair a p.2) b c hR hb hc hr.2
          | none =>
            rw [h3] at hr
            cases h4 : findBadFor b c 15 with
            | some p =>
              rw [h4] at hr
              simp only [Bool.and_eq_true] at hr
              rcases findBadFor_sound le_rfl hb hc (fun e he => (hv.2 e he).2.2.2.1) h4 with hL | hR
              · exact ih a b (addPair c p.1) ha hb hL hr.1
              · exact ih a b (addPair c p.2) ha hb hR hr.2
            | none =>
              rw [h4] at hr
              cases h5 : findBadFor c a 15 with
              | some p =>
                rw [h5] at hr
                simp only [Bool.and_eq_true] at hr
                rcases findBadFor_sound le_rfl hc ha (fun e he => (hv.2 e he).2.2.2.2.1) h5 with hL | hR
                · exact ih (addPair a p.1) b c hL hb hc hr.1
                · exact ih (addPair a p.2) b c hR hb hc hr.2
              | none =>
                rw [h5] at hr
                cases h6 : findBadFor c b 15 with
                | some p =>
                  rw [h6] at hr
                  simp only [Bool.and_eq_true] at hr
                  rcases findBadFor_sound le_rfl hc hb (fun e he => (hv.2 e he).2.2.2.2.2) h6 with hL | hR
                  · exact ih a (addPair b p.1) c ha hL hc hr.1
                  · exact ih a (addPair b p.2) c ha hR hc hr.2
                | none =>
                  rw [h6] at hr
                  cases hr

private lemma edgeCode_symm (u v : Fin 6) : edgeCode v u = edgeCode u v := by
  revert u v; decide

private lemma edgeCode_lt_15 (u v : Fin 6) (h : u ≠ v) : edgeCode u v < 15 := by
  revert u v; decide

private lemma edgePair_edgeCode (u v : Fin 6) (h : u ≠ v) :
    edgePair (edgeCode u v) = (u, v) ∨ edgePair (edgeCode u v) = (v, u) := by
  revert u v; decide

private lemma edgeCode_edgePair (e : Fin 15) :
    edgeCode (edgePair e.1).1 (edgePair e.1).2 = e.1 := by
  revert e; decide

private lemma mem_matchingEdges_of_disjoint (e1 e2 e3 : Fin 15)
    (h12 : e1 < e2) (h23 : e2 < e3)
    (hnd : [(edgePair e1.1).1, (edgePair e1.1).2, (edgePair e2.1).1, (edgePair e2.1).2,
            (edgePair e3.1).1, (edgePair e3.1).2].Nodup) :
    (e1.1, e2.1, e3.1) ∈ matchingEdges := by
  revert e1 e2 e3; decide

private lemma matchingEdges_nodup :
    ∀ t ∈ matchingEdges,
      [(edgePair t.1).1, (edgePair t.1).2,
       (edgePair t.2.1).1, (edgePair t.2.1).2,
       (edgePair t.2.2).1, (edgePair t.2.2).2].Nodup := by
  decide

private lemma compTriples_spec (e : Fin 15) :
    let ((p1, q1), (p2, q2), (p3, q3)) := compTriples e.1
    let (a, b) := edgePair e.1
    let (c, d) := edgePair p1
    let (u, v) := edgePair q1
    [a, b, c, d, u, v].Nodup ∧
    ((edgeCode c u = p2 ∧ edgeCode d v = q2) ∨ (edgeCode c u = q2 ∧ edgeCode d v = p2) ∨
     (edgeCode c u = p3 ∧ edgeCode d v = q3) ∨ (edgeCode c u = q3 ∧ edgeCode d v = p3)) ∧
    ((edgeCode c v = p2 ∧ edgeCode d u = q2) ∨ (edgeCode c v = q2 ∧ edgeCode d u = p2) ∨
     (edgeCode c v = p3 ∧ edgeCode d u = q3) ∨ (edgeCode c v = q3 ∧ edgeCode d u = p3)) ∧
    edgeCode c u ≠ edgeCode c v ∧
    p1 < 15 ∧ q1 < 15 ∧ p2 < 15 ∧ q2 < 15 ∧ p3 < 15 ∧ q3 < 15 ∧
    (let (c2, d2) := edgePair p2; let (u2, v2) := edgePair q2; [a, b, c2, d2, u2, v2].Nodup) ∧
    (let (c3, d3) := edgePair p3; let (u3, v3) := edgePair q3; [a, b, c3, d3, u3, v3].Nodup) := by
  revert e; decide

private lemma other_pairs_cover (e : Fin 15) (i : Fin 3) :
    let ((p1, q1), (p2, q2), (p3, q3)) := compTriples e.1
    let cur := match i with | 0 => (p1, q1) | 1 => (p2, q2) | 2 => (p3, q3)
    let oth1 := match i with | 0 => (p2, q2) | 1 => (p1, q1) | 2 => (p1, q1)
    let oth2 := match i with | 0 => (p3, q3) | 1 => (p3, q3) | 2 => (p2, q2)
    let (c, d) := edgePair cur.1
    let (u, v) := edgePair cur.2
    (((edgeCode c u = oth1.1 ∧ edgeCode d v = oth1.2) ∨ (edgeCode c u = oth1.2 ∧ edgeCode d v = oth1.1)) ∧
     ((edgeCode c v = oth2.1 ∧ edgeCode d u = oth2.2) ∨ (edgeCode c v = oth2.2 ∧ edgeCode d u = oth2.1))) ∨
    (((edgeCode c u = oth2.1 ∧ edgeCode d v = oth2.2) ∨ (edgeCode c u = oth2.2 ∧ edgeCode d v = oth2.1)) ∧
     ((edgeCode c v = oth1.1 ∧ edgeCode d u = oth1.2) ∨ (edgeCode c v = oth1.2 ∧ edgeCode d u = oth1.1))) := by
  revert e i; decide

private lemma pairVertex_vals :
    pairVertex 3 0 0 = 0 ∧ pairVertex 3 0 1 = 1 ∧
    pairVertex 3 1 0 = 2 ∧ pairVertex 3 1 1 = 3 ∧
    pairVertex 3 2 0 = 4 ∧ pairVertex 3 2 1 = 5 := by
  decide

private noncomputable def permOfNodup (v0 v1 v2 v3 v4 v5 : Fin 6)
    (hnd : [v0, v1, v2, v3, v4, v5].Nodup) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective ![v0, v1, v2, v3, v4, v5] (by
    rw [← Finite.injective_iff_bijective]
    intro i j hij
    have hget : ∀ k : Fin 6, ![v0, v1, v2, v3, v4, v5] k = [v0, v1, v2, v3, v4, v5].get (k.cast rfl) := by
      intro k; fin_cases k <;> rfl
    rw [hget i, hget j] at hij
    have := (List.nodup_iff_injective_get.mp hnd) hij
    exact Fin.ext (congrArg Fin.val this))

private lemma permOfNodup_apply (v0 v1 v2 v3 v4 v5 : Fin 6)
    (hnd : [v0, v1, v2, v3, v4, v5].Nodup) :
    permOfNodup v0 v1 v2 v3 v4 v5 hnd 0 = v0 ∧
    permOfNodup v0 v1 v2 v3 v4 v5 hnd 1 = v1 ∧
    permOfNodup v0 v1 v2 v3 v4 v5 hnd 2 = v2 ∧
    permOfNodup v0 v1 v2 v3 v4 v5 hnd 3 = v3 ∧
    permOfNodup v0 v1 v2 v3 v4 v5 hnd 4 = v4 ∧
    permOfNodup v0 v1 v2 v3 v4 v5 hnd 5 = v5 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma pair_eq_unordered {u v a b : Fin 6}
    (huv : u ≠ v) (hu : u = a ∨ u = b) (hv : v = a ∨ v = b) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl huv

private lemma no_rainbow_perm {c : ℕ} {ω : Fin (3 * 2) → Fin (3 * 2) → Fin c → Fin c → ℂ}
    (hmono : MonoEdgeOnly 3 c ω) (hchrom : Monochromatic 3 c ω)
    {k0 k1 k2 : Fin c} (h01 : k0 ≠ k1) (h02 : k0 ≠ k2) (h12 : k1 ≠ k2)
    (a b u v r s : Fin 6) (hnd : [a, b, u, v, r, s].Nodup) :
    ω a b k0 k0 * ω u v k1 k1 * ω r s k2 k2 = 0 := by
  by_contra hne
  let τ := permOfNodup a b u v r s hnd
  have hτ := permOfNodup_apply a b u v r s hnd
  let x : Fin 6 → Fin c := fun w =>
    if w = a ∨ w = b then k0 else if w = u ∨ w = v then k1 else k2
  have hx_not_const : ¬ ∀ i k : Fin 6, x i = x k := by
    intro hall
    have hab_ne : a ≠ u := by
      have := hnd; simp only [List.nodup_cons, List.mem_cons, not_or] at this; exact this.1.2.1
    have hxu : x u = k1 := by
      have : ¬ (u = a ∨ u = b) := by
        have := hnd; simp only [List.nodup_cons, List.mem_cons, not_or] at this
        exact fun h => h.elim (fun h' => this.1.2.1 h'.symm) (fun h' => this.2.1.1 h'.symm)
      simp [x, this]
    have hxa : x a = k0 := by simp [x]
    have := hall a u
    rw [hxa, hxu] at this
    exact h01 this
  have hsum0 := hchrom x
  rw [if_neg hx_not_const] at hsum0
  let term : Equiv.Perm (Fin 6) → ℂ := fun σ =>
    ∏ j : Fin 3, ω (σ (pairVertex 3 j 0)) (σ (pairVertex 3 j 1))
      (x (σ (pairVertex 3 j 0))) (x (σ (pairVertex 3 j 1)))
  have hvals := pairVertex_vals
  have hx_vals : x a = k0 ∧ x b = k0 ∧ x u = k1 ∧ x v = k1 ∧ x r = k2 ∧ x s = k2 := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hab, hau, hav, har, has⟩, ⟨hbu, hbv, hbr, hbs⟩, ⟨huv, hur, hus⟩, ⟨hvr, hvs⟩, hrs, _⟩
    refine ⟨by simp [x], by simp [x],
      by simp [x, Ne.symm hau, Ne.symm hbu],
      by simp [x, Ne.symm hav, Ne.symm hbv],
      by simp [x, Ne.symm har, Ne.symm hbr, Ne.symm hur, Ne.symm hvr],
      by simp [x, Ne.symm has, Ne.symm hbs, Ne.symm hus, Ne.symm hvs]⟩
  have hterm_τ : term τ = ω a b k0 k0 * ω u v k1 k1 * ω r s k2 k2 := by
    dsimp only [term, τ]
    simp only [Fin.prod_univ_three, hvals, hτ, hx_vals]
  let P : ℂ := ω a b k0 k0 * ω u v k1 k1 * ω r s k2 k2
  have hterm_eq : ∀ σ : Equiv.Perm (Fin 6), term σ ≠ 0 → term σ = P := by
    intro σ hσ
    simp only [term, Fin.prod_univ_three, hvals] at hσ ⊢
    have hf0 : ω (σ 0) (σ 1) (x (σ 0)) (x (σ 1)) ≠ 0 := fun h => hσ (by rw [h]; ring)
    have hf1 : ω (σ 2) (σ 3) (x (σ 2)) (x (σ 3)) ≠ 0 := fun h => hσ (by rw [h]; ring)
    have hf2 : ω (σ 4) (σ 5) (x (σ 4)) (x (σ 5)) ≠ 0 := fun h => hσ (by rw [h]; ring)
    have he0 : x (σ 0) = x (σ 1) := by by_contra h; exact hf0 (hmono.2 _ _ _ _ h)
    have he1 : x (σ 2) = x (σ 3) := by by_contra h; exact hf1 (hmono.2 _ _ _ _ h)
    have he2 : x (σ 4) = x (σ 5) := by by_contra h; exact hf2 (hmono.2 _ _ _ _ h)
    have hcard_le : ∀ q : Fin c, (Finset.univ.filter (fun w : Fin 6 => x w = q)).card ≤ 2 := by
      intro q
      have hsub : Finset.univ.filter (fun w : Fin 6 => x w = q) ⊆
          if q = k0 then {a, b} else if q = k1 then {u, v} else if q = k2 then {r, s} else ∅ := by
        intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        have hw_cases : w = a ∨ w = b ∨ w = u ∨ w = v ∨ w = r ∨ w = s := by
          rcases τ.surjective w with ⟨i, hi⟩
          fin_cases i
          · exact Or.inl hi.symm
          · exact Or.inr (Or.inl hi.symm)
          · exact Or.inr (Or.inr (Or.inl hi.symm))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi.symm))))
        rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [hx_vals.1] at hw; subst hw; simp
        · rw [hx_vals.2.1] at hw; subst hw; simp
        · rw [hx_vals.2.2.1] at hw; subst hw; simp [h01.symm]
        · rw [hx_vals.2.2.2.1] at hw; subst hw; simp [h01.symm]
        · rw [hx_vals.2.2.2.2.1] at hw; subst hw; simp [h02.symm, h12.symm]
        · rw [hx_vals.2.2.2.2.2] at hw; subst hw; simp [h02.symm, h12.symm]
      calc (Finset.univ.filter (fun w : Fin 6 => x w = q)).card
          ≤ (if q = k0 then ({a, b} : Finset (Fin 6)) else if q = k1 then {u, v} else if q = k2 then {r, s} else ∅).card :=
            Finset.card_le_card hsub
        _ ≤ 2 := by
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
    have hpair_ne : ∀ i j : Fin 6, i ≠ j → σ i ≠ σ j := fun i j hij h => hij (σ.injective h)
    have hno_dup : x (σ 0) ≠ x (σ 2) ∧ x (σ 0) ≠ x (σ 4) ∧ x (σ 2) ≠ x (σ 4) := by
      refine ⟨?_, ?_, ?_⟩
      · intro h02'
        have h4 : ({σ 0, σ 1, σ 2, σ 3} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun w => x w = x (σ 0)) := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hw with rfl | rfl | rfl | rfl
          · rfl
          · exact he0.symm
          · exact h02'.symm
          · rw [← he1, h02']
        have hcard4 : ({σ 0, σ 1, σ 2, σ 3} : Finset (Fin 6)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [hpair_ne]
        have := le_trans (Finset.card_le_card h4) (hcard_le (x (σ 0)))
        omega
      · intro h04'
        have h4 : ({σ 0, σ 1, σ 4, σ 5} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun w => x w = x (σ 0)) := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hw with rfl | rfl | rfl | rfl
          · rfl
          · exact he0.symm
          · exact h04'.symm
          · rw [← he2, h04']
        have hcard4 : ({σ 0, σ 1, σ 4, σ 5} : Finset (Fin 6)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [hpair_ne]
        have := le_trans (Finset.card_le_card h4) (hcard_le (x (σ 0)))
        omega
      · intro h24'
        have h4 : ({σ 2, σ 3, σ 4, σ 5} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun w => x w = x (σ 2)) := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hw with rfl | rfl | rfl | rfl
          · rfl
          · exact he1.symm
          · exact h24'.symm
          · rw [← he2, h24']
        have hcard4 : ({σ 2, σ 3, σ 4, σ 5} : Finset (Fin 6)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [hpair_ne]
        have := le_trans (Finset.card_le_card h4) (hcard_le (x (σ 2)))
        omega
    have hfac : ∀ (i j : Fin 6), i ≠ j → x (σ i) = x (σ j) →
        (x (σ i) = k0 → ω (σ i) (σ j) (x (σ i)) (x (σ j)) = ω a b k0 k0) ∧
        (x (σ i) = k1 → ω (σ i) (σ j) (x (σ i)) (x (σ j)) = ω u v k1 k1) ∧
        (x (σ i) = k2 → ω (σ i) (σ j) (x (σ i)) (x (σ j)) = ω r s k2 k2) := by
      intro i j hij heq
      have hmem : ∀ w : Fin 6, (x w = k0 → w = a ∨ w = b) ∧ (x w = k1 → w = u ∨ w = v) ∧
          (x w = k2 → w = r ∨ w = s) := by
        intro w
        have hw_cases : w = a ∨ w = b ∨ w = u ∨ w = v ∨ w = r ∨ w = s := by
          rcases τ.surjective w with ⟨idx, hi⟩
          fin_cases idx
          · exact Or.inl hi.symm
          · exact Or.inr (Or.inl hi.symm)
          · exact Or.inr (Or.inr (Or.inl hi.symm))
          · exact Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi.symm))))
        rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hx_vals, h01, h01.symm, h02, h02.symm, h12, h12.symm]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have hj : x (σ j) = k0 := heq.symm.trans h
        rcases pair_eq_unordered (hpair_ne i j hij) ((hmem (σ i)).1 h) ((hmem (σ j)).1 hj) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h, hj, h1, h2]
        · rw [h, hj, h1, h2, hmono.1]
      · have hj : x (σ j) = k1 := heq.symm.trans h
        rcases pair_eq_unordered (hpair_ne i j hij) ((hmem (σ i)).2.1 h) ((hmem (σ j)).2.1 hj) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h, hj, h1, h2]
        · rw [h, hj, h1, h2, hmono.1]
      · have hj : x (σ j) = k2 := heq.symm.trans h
        rcases pair_eq_unordered (hpair_ne i j hij) ((hmem (σ i)).2.2 h) ((hmem (σ j)).2.2 hj) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h, hj, h1, h2]
        · rw [h, hj, h1, h2, hmono.1]
    have hx_val3 : ∀ w : Fin 6, x w = k0 ∨ x w = k1 ∨ x w = k2 := by
      intro w; dsimp only [x]; split_ifs <;> simp
    have hF0 := hfac 0 1 (by decide) he0
    have hF1 := hfac 2 3 (by decide) he1
    have hF2 := hfac 4 5 (by decide) he2
    rcases hx_val3 (σ 0) with c0 | c0 | c0 <;>
    rcases hx_val3 (σ 2) with c1 | c1 | c1 <;>
    rcases hx_val3 (σ 4) with c2 | c2 | c2
    all_goals
      try (exfalso; exact hno_dup.1 (c0.trans c1.symm))
      try (exfalso; exact hno_dup.2.1 (c0.trans c2.symm))
      try (exfalso; exact hno_dup.2.2 (c1.trans c2.symm))
    · rw [hF0.1 c0, hF1.2.1 c1, hF2.2.2 c2]
    · rw [hF0.1 c0, hF1.2.2 c1, hF2.2.1 c2]; ring
    · rw [hF0.2.1 c0, hF1.1 c1, hF2.2.2 c2]; ring
    · rw [hF0.2.1 c0, hF1.2.2 c1, hF2.1 c2]; ring
    · rw [hF0.2.2 c0, hF1.1 c1, hF2.2.1 c2]; ring
    · rw [hF0.2.2 c0, hF1.2.1 c1, hF2.1 c2]; ring
  let S : Finset (Equiv.Perm (Fin 6)) := Finset.univ.filter (fun σ => term σ ≠ 0)
  have hS_ne : S.Nonempty := ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hterm_τ]; exact hne⟩⟩
  have hsum_eq : ∑ σ : Equiv.Perm (Fin 6), term σ = (S.card : ℂ) * P := by
    rw [← Finset.sum_filter_ne_zero]
    change ∑ σ ∈ S, term σ = (S.card : ℂ) * P
    rw [Finset.sum_congr rfl (fun σ hσ => hterm_eq σ (Finset.mem_filter.mp hσ).2),
        Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hsum0
  have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero hS_ne)
  exact mul_ne_zero hcard_ne hne hsum0

private lemma no_single_4match {c : ℕ} {ω : Fin (3 * 2) → Fin (3 * 2) → Fin c → Fin c → ℂ}
    (hmono : MonoEdgeOnly 3 c ω) (hchrom : Monochromatic 3 c ω)
    {k0 k1 : Fin c} (h01 : k0 ≠ k1)
    (a b u v r s : Fin 6) (hnd : [a, b, u, v, r, s].Nodup)
    (hab : ω a b k0 k0 ≠ 0) (huv : ω u v k1 k1 ≠ 0) (hrs : ω r s k1 k1 ≠ 0) :
    (ω u r k1 k1 ≠ 0 ∧ ω v s k1 k1 ≠ 0) ∨ (ω u s k1 k1 ≠ 0 ∧ ω v r k1 k1 ≠ 0) := by
  by_contra hno
  push Not at hno
  have hzero1 : ω u r k1 k1 * ω v s k1 k1 = 0 := by
    by_cases h : ω u r k1 k1 = 0
    · simp [h]
    · simp [hno.1 h]
  have hzero2 : ω u s k1 k1 * ω v r k1 k1 = 0 := by
    by_cases h : ω u s k1 k1 = 0
    · simp [h]
    · simp [hno.2 h]
  let τ := permOfNodup a b u v r s hnd
  have hτ := permOfNodup_apply a b u v r s hnd
  let x : Fin 6 → Fin c := fun w => if w = a ∨ w = b then k0 else k1
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
  rcases hnd' with ⟨⟨hab_ne, hau, hav, har, has⟩, ⟨hbu, hbv, hbr, hbs⟩, ⟨huv_ne, hur, hus⟩, ⟨hvr, hvs⟩, hrs_ne, _⟩
  have hx_vals : x a = k0 ∧ x b = k0 ∧ x u = k1 ∧ x v = k1 ∧ x r = k1 ∧ x s = k1 :=
    ⟨by simp [x], by simp [x],
     by simp [x, Ne.symm hau, Ne.symm hbu],
     by simp [x, Ne.symm hav, Ne.symm hbv],
     by simp [x, Ne.symm har, Ne.symm hbr],
     by simp [x, Ne.symm has, Ne.symm hbs]⟩
  have hx_not_const : ¬ ∀ i k : Fin 6, x i = x k := by
    intro hall
    have := hall a u
    rw [hx_vals.1, hx_vals.2.2.1] at this
    exact h01 this
  have hsum0 := hchrom x
  rw [if_neg hx_not_const] at hsum0
  let term : Equiv.Perm (Fin 6) → ℂ := fun σ =>
    ∏ j : Fin 3, ω (σ (pairVertex 3 j 0)) (σ (pairVertex 3 j 1))
      (x (σ (pairVertex 3 j 0))) (x (σ (pairVertex 3 j 1)))
  have hvals := pairVertex_vals
  let P : ℂ := ω a b k0 k0 * ω u v k1 k1 * ω r s k1 k1
  have hP_ne : P ≠ 0 := mul_ne_zero (mul_ne_zero hab huv) hrs
  have hterm_τ : term τ = P := by
    dsimp only [term, τ, P]
    simp only [Fin.prod_univ_three, hvals, hτ, hx_vals]
  have hpair4 : ∀ (p1 p2 q1 q2 : Fin 6),
      [p1, p2, q1, q2].Nodup →
      (∀ w ∈ ([p1, p2, q1, q2] : List (Fin 6)), w = u ∨ w = v ∨ w = r ∨ w = s) →
      ω p1 p2 k1 k1 * ω q1 q2 k1 k1 ≠ 0 →
      ω p1 p2 k1 k1 * ω q1 q2 k1 k1 = ω u v k1 k1 * ω r s k1 k1 := by
    intro p1 p2 q1 q2 hnd4 hmem4 hnz4
    have h4_eq_finset : ({p1, p2, q1, q2} : Finset (Fin 6)) = {u, v, r, s} := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
        have := hmem4 w (by simp [hw])
        exact this
      · have hc1 : ({p1, p2, q1, q2} : Finset (Fin 6)).card = 4 := by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [hnd4]
        have hc2 : ({u, v, r, s} : Finset (Fin 6)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          simp [huv_ne, hur, hus, hvr, hvs, hrs_ne]
        omega
    have hu_in : u ∈ ({p1, p2, q1, q2} : Finset (Fin 6)) := by rw [h4_eq_finset]; simp
    have hcase : ∀ (x1 x2 y1 y2 : Fin 6),
        ({x1, x2, y1, y2} : Finset (Fin 6)) = {u, v, r, s} →
        [x1, x2, y1, y2].Nodup → x1 = u →
        ω x1 x2 k1 k1 * ω y1 y2 k1 k1 ≠ 0 →
        ω x1 x2 k1 k1 * ω y1 y2 k1 k1 = ω u v k1 k1 * ω r s k1 k1 := by
      intro x1 x2 y1 y2 heqF hndX hx1 hnzX
      subst x1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndX
      have hx2_mem : x2 ∈ ({u, v, r, s} : Finset (Fin 6)) := by
        rw [← heqF]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hy1_mem : y1 ∈ ({u, v, r, s} : Finset (Fin 6)) := by
        rw [← heqF]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hy2_mem : y2 ∈ ({u, v, r, s} : Finset (Fin 6)) := by
        rw [← heqF]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2_mem hy1_mem hy2_mem
      rcases hx2_mem with rfl | rfl | rfl | rfl
      · exact absurd rfl hndX.1.1
      · rcases @pair_eq_unordered y1 y2 r s hndX.2.2.1
          (by rcases hy1_mem with h | h | h | h
              · exact absurd h.symm hndX.1.2.1
              · exact absurd h.symm hndX.2.1.1
              · exact Or.inl h
              · exact Or.inr h)
          (by rcases hy2_mem with h | h | h | h
              · exact absurd h.symm hndX.1.2.2
              · exact absurd h.symm hndX.2.1.2
              · exact Or.inl h
              · exact Or.inr h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · rw [hmono.1 y2 y1 k1 k1]
      · exfalso
        rcases @pair_eq_unordered y1 y2 v s hndX.2.2.1
          (by rcases hy1_mem with h | h | h | h
              · exact absurd h.symm hndX.1.2.1
              · exact Or.inl h
              · exact absurd h.symm hndX.2.1.1
              · exact Or.inr h)
          (by rcases hy2_mem with h | h | h | h
              · exact absurd h.symm hndX.1.2.2
              · exact Or.inl h
              · exact absurd h.symm hndX.2.1.2
              · exact Or.inr h) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnzX hzero1
        · rw [hmono.1 y2 y1 k1 k1] at hnzX; exact hnzX hzero1
      · exfalso
        rcases @pair_eq_unordered y1 y2 v r hndX.2.2.1
          (by rcases hy1_mem with h | h | h | h
              · exact absurd h.symm hndX.1.2.1
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h.symm hndX.2.1.1)
          (by rcases hy2_mem with h | h | h | h
              · exact absurd h.symm hndX.1.2.2
              · exact Or.inl h
              · exact Or.inr h
              · exact absurd h.symm hndX.2.1.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnzX hzero2
        · rw [hmono.1 y2 y1 k1 k1] at hnzX; exact hnzX hzero2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd4
    rcases hu_in with rfl | rfl | rfl | rfl
    · exact hcase u p2 q1 q2 h4_eq_finset (by simp [hnd4]) rfl hnz4
    · rw [hmono.1 u p1 k1 k1] at hnz4 ⊢
      exact hcase u p1 q1 q2
        (by rw [← h4_eq_finset]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                   fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
        (by simp [hnd4, Ne.symm hnd4.1.1]) rfl hnz4
    · rw [mul_comm] at hnz4 ⊢
      exact hcase u q2 p1 p2
        (by rw [← h4_eq_finset]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                   fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
        (by simp [hnd4, Ne.symm hnd4.1.2.1, Ne.symm hnd4.1.2.2, Ne.symm hnd4.2.1.1, Ne.symm hnd4.2.1.2]) rfl hnz4
    · rw [mul_comm, hmono.1 u q1 k1 k1] at hnz4 ⊢
      exact hcase u q1 p1 p2
        (by rw [← h4_eq_finset]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp,
                   fun h => by rcases h with rfl | rfl | rfl | rfl <;> simp⟩)
        (by simp [hnd4, Ne.symm hnd4.1.2.1, Ne.symm hnd4.1.2.2, Ne.symm hnd4.2.1.1, Ne.symm hnd4.2.1.2, Ne.symm hnd4.2.2.1]) rfl hnz4
  have hterm_eq : ∀ σ : Equiv.Perm (Fin 6), term σ ≠ 0 → term σ = P := by
    intro σ hσ
    simp only [term, Fin.prod_univ_three, hvals] at hσ ⊢
    have hf0 : ω (σ 0) (σ 1) (x (σ 0)) (x (σ 1)) ≠ 0 := fun h => hσ (by rw [h]; ring)
    have hf1 : ω (σ 2) (σ 3) (x (σ 2)) (x (σ 3)) ≠ 0 := fun h => hσ (by rw [h]; ring)
    have hf2 : ω (σ 4) (σ 5) (x (σ 4)) (x (σ 5)) ≠ 0 := fun h => hσ (by rw [h]; ring)
    have he0 : x (σ 0) = x (σ 1) := by by_contra h; exact hf0 (hmono.2 _ _ _ _ h)
    have he1 : x (σ 2) = x (σ 3) := by by_contra h; exact hf1 (hmono.2 _ _ _ _ h)
    have he2 : x (σ 4) = x (σ 5) := by by_contra h; exact hf2 (hmono.2 _ _ _ _ h)
    have hpair_ne : ∀ i j : Fin 6, i ≠ j → σ i ≠ σ j := fun i j hij h => hij (σ.injective h)
    have hmem_x : ∀ w : Fin 6, (x w = k0 ↔ w = a ∨ w = b) ∧ (x w = k1 ↔ w = u ∨ w = v ∨ w = r ∨ w = s) := by
      intro w
      have hw_cases : w = a ∨ w = b ∨ w = u ∨ w = v ∨ w = r ∨ w = s := by
        rcases τ.surjective w with ⟨idx, hi⟩
        fin_cases idx
        · exact Or.inl hi.symm
        · exact Or.inr (Or.inl hi.symm)
        · exact Or.inr (Or.inr (Or.inl hi.symm))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hi.symm)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi.symm))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hi.symm))))
      rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hx_vals, h01, h01.symm, hab_ne, hau, hav, har, has, hbu, hbv, hbr, hbs,
          Ne.symm hau, Ne.symm hav, Ne.symm har, Ne.symm has, Ne.symm hbu, Ne.symm hbv, Ne.symm hbr, Ne.symm hbs]
    have hcard_k0 : (Finset.univ.filter (fun w : Fin 6 => x w = k0)).card ≤ 2 := by
      have hsub : Finset.univ.filter (fun w : Fin 6 => x w = k0) ⊆ {a, b} := by
        intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp [(hmem_x w).1.mp hw]
      exact le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_insert_le _ _) (by simp))
    have hsome_k0 : x (σ 0) = k0 ∨ x (σ 2) = k0 ∨ x (σ 4) = k0 := by
      rcases σ.surjective a with ⟨idx, hi⟩
      fin_cases idx
      · change σ 0 = a at hi; left; rw [hi, hx_vals.1]
      · change σ 1 = a at hi; left; rw [he0, hi, hx_vals.1]
      · change σ 2 = a at hi; right; left; rw [hi, hx_vals.1]
      · change σ 3 = a at hi; right; left; rw [he1, hi, hx_vals.1]
      · change σ 4 = a at hi; right; right; rw [hi, hx_vals.1]
      · change σ 5 = a at hi; right; right; rw [he2, hi, hx_vals.1]
    have hnot_two : ∀ i1 i2 j1 j2 : Fin 6,
        [i1, i2, j1, j2].Nodup → x (σ i1) = k0 → x (σ i2) = k0 → x (σ j1) = k0 → x (σ j2) = k0 → False := by
      intro i1 i2 j1 j2 hndI h1 h2 h3 h4
      have hsub : ({σ i1, σ i2, σ j1, σ j2} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun w => x w = k0) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hndI
      have hc4 : ({σ i1, σ i2, σ j1, σ j2} : Finset (Fin 6)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton] <;>
        simp [hpair_ne, hndI]
      have := le_trans (Finset.card_le_card hsub) hcard_k0
      omega
    have hx_val2 : ∀ w : Fin 6, x w = k0 ∨ x w = k1 := by
      intro w; dsimp only [x]; split_ifs <;> simp
    have hpair_ab : ∀ i j : Fin 6, i ≠ j → x (σ i) = k0 → x (σ j) = k0 →
        ω (σ i) (σ j) k0 k0 = ω a b k0 k0 := by
      intro i j hij hi hj
      rcases pair_eq_unordered (hpair_ne i j hij) ((hmem_x _).1.mp hi) ((hmem_x _).1.mp hj) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, hmono.1]
    rcases hsome_k0 with h0 | h2 | h4
    · have h0' : x (σ 1) = k0 := he0.symm.trans h0
      have h2' : x (σ 2) = k1 := by
        rcases hx_val2 (σ 2) with c | c
        · exact absurd (hnot_two 0 1 2 3 (by decide) h0 h0' c (he1.symm.trans c)) id
        · exact c
      have h3' : x (σ 3) = k1 := he1.symm.trans h2'
      have h4' : x (σ 4) = k1 := by
        rcases hx_val2 (σ 4) with c | c
        · exact absurd (hnot_two 0 1 4 5 (by decide) h0 h0' c (he2.symm.trans c)) id
        · exact c
      have h5' : x (σ 5) = k1 := he2.symm.trans h4'
      rw [h0, h0', h2', h3', h4', h5'] at hσ ⊢
      rw [hpair_ab 0 1 (by decide) h0 h0', mul_assoc]
      have h4eq := hpair4 (σ 2) (σ 3) (σ 4) (σ 5)
        (by simp [hpair_ne])
        (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact (hmem_x _).2.mp h2'
            · exact (hmem_x _).2.mp h3'
            · exact (hmem_x _).2.mp h4'
            · exact (hmem_x _).2.mp h5')
        (fun h => hσ (by rw [mul_assoc, h, mul_zero]))
      rw [h4eq]; ring
    · have h2' : x (σ 3) = k0 := he1.symm.trans h2
      have h0' : x (σ 0) = k1 := by
        rcases hx_val2 (σ 0) with c | c
        · exact absurd (hnot_two 0 1 2 3 (by decide) c (he0.symm.trans c) h2 h2') id
        · exact c
      have h1' : x (σ 1) = k1 := he0.symm.trans h0'
      have h4' : x (σ 4) = k1 := by
        rcases hx_val2 (σ 4) with c | c
        · exact absurd (hnot_two 2 3 4 5 (by decide) h2 h2' c (he2.symm.trans c)) id
        · exact c
      have h5' : x (σ 5) = k1 := he2.symm.trans h4'
      rw [h0', h1', h2, h2', h4', h5'] at hσ ⊢
      rw [hpair_ab 2 3 (by decide) h2 h2']
      have h4eq := hpair4 (σ 0) (σ 1) (σ 4) (σ 5)
        (by simp [hpair_ne])
        (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact (hmem_x _).2.mp h0'
            · exact (hmem_x _).2.mp h1'
            · exact (hmem_x _).2.mp h4'
            · exact (hmem_x _).2.mp h5')
        (fun h => hσ (by
          have : ω (σ 0) (σ 1) k1 k1 * ω (σ 2) (σ 3) k0 k0 * ω (σ 4) (σ 5) k1 k1 =
              (ω (σ 0) (σ 1) k1 k1 * ω (σ 4) (σ 5) k1 k1) * ω (σ 2) (σ 3) k0 k0 := by ring
          rw [this, h, zero_mul]))
      calc ω (σ 0) (σ 1) k1 k1 * ω a b k0 k0 * ω (σ 4) (σ 5) k1 k1
          = ω a b k0 k0 * (ω (σ 0) (σ 1) k1 k1 * ω (σ 4) (σ 5) k1 k1) := by ring
        _ = ω a b k0 k0 * (ω u v k1 k1 * ω r s k1 k1) := by rw [h4eq]
        _ = P := by dsimp only [P]; ring
    · have h4' : x (σ 5) = k0 := he2.symm.trans h4
      have h0' : x (σ 0) = k1 := by
        rcases hx_val2 (σ 0) with c | c
        · exact absurd (hnot_two 0 1 4 5 (by decide) c (he0.symm.trans c) h4 h4') id
        · exact c
      have h1' : x (σ 1) = k1 := he0.symm.trans h0'
      have h2' : x (σ 2) = k1 := by
        rcases hx_val2 (σ 2) with c | c
        · exact absurd (hnot_two 2 3 4 5 (by decide) c (he1.symm.trans c) h4 h4') id
        · exact c
      have h3' : x (σ 3) = k1 := he1.symm.trans h2'
      rw [h0', h1', h2', h3', h4, h4'] at hσ ⊢
      rw [hpair_ab 4 5 (by decide) h4 h4']
      have h4eq := hpair4 (σ 0) (σ 1) (σ 2) (σ 3)
        (by simp [hpair_ne])
        (by intro w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
            rcases hw with rfl | rfl | rfl | rfl
            · exact (hmem_x _).2.mp h0'
            · exact (hmem_x _).2.mp h1'
            · exact (hmem_x _).2.mp h2'
            · exact (hmem_x _).2.mp h3')
        (fun h => hσ (by rw [h, zero_mul]))
      rw [h4eq]; dsimp only [P]; ring
  let S : Finset (Equiv.Perm (Fin 6)) := Finset.univ.filter (fun σ => term σ ≠ 0)
  have hS_ne : S.Nonempty := ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hterm_τ]; exact hP_ne⟩⟩
  have hsum_eq : ∑ σ : Equiv.Perm (Fin 6), term σ = (S.card : ℂ) * P := by
    rw [← Finset.sum_filter_ne_zero]
    change ∑ σ ∈ S, term σ = (S.card : ℂ) * P
    rw [Finset.sum_congr rfl (fun σ hσ => hterm_eq σ (Finset.mem_filter.mp hσ).2),
        Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hsum0
  have hcard_ne : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero hS_ne)
  exact mul_ne_zero hcard_ne hP_ne hsum0

private lemma exists_nonzero_perm {c : ℕ} {ω : Fin (3 * 2) → Fin (3 * 2) → Fin c → Fin c → ℂ}
    (hchrom : Monochromatic 3 c ω) (k : Fin c) :
    ∃ σ : Equiv.Perm (Fin 6),
      ω (σ 0) (σ 1) k k ≠ 0 ∧ ω (σ 2) (σ 3) k k ≠ 0 ∧ ω (σ 4) (σ 5) k k ≠ 0 := by
  have hsum := hchrom (fun _ => k)
  rw [if_pos (fun _ _ => rfl)] at hsum
  have hne : (∑ σ : Equiv.Perm (Fin 6), ∏ j : Fin 3,
      ω (σ (pairVertex 3 j 0)) (σ (pairVertex 3 j 1)) k k) ≠ 0 := by
    rw [hsum]
    norm_num [Nat.factorial]
  rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨σ, _, hσ⟩
  have hvals := pairVertex_vals
  simp only [Fin.prod_univ_three, hvals] at hσ
  exact ⟨σ, fun h => hσ (by rw [h]; ring), fun h => hσ (by rw [h]; ring), fun h => hσ (by rw [h]; ring)⟩

private noncomputable def buildMask (W : Fin 6 → Fin 6 → ℂ) : Nat :=
  open Classical in
  (Finset.range 15).sum fun e => if W (edgePair e).1 (edgePair e).2 ≠ 0 then 1 <<< e else 0

private lemma testBit_buildMask (W : Fin 6 → Fin 6 → ℂ) (e : Nat) (he : e < 15) :
    (buildMask W).testBit e = true ↔ W (edgePair e).1 (edgePair e).2 ≠ 0 := by
  classical
  have hgen : ∀ n : ℕ, ∀ f : ℕ → Bool, ∀ i : ℕ,
      ((Finset.range n).sum fun j => if f j then 1 <<< j else 0).testBit i =
      if i < n then f i else false := by
    intro n f
    induction n with
    | zero => intro i; simp
    | succ n ih =>
      intro i
      rw [Finset.sum_range_succ]
      have hlt : ((Finset.range n).sum fun j => if f j then 1 <<< j else 0) < 2 ^ n := by
        clear ih i
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ]
          have hterm : (if f m then 1 <<< m else 0) ≤ 2 ^ m := by
            split_ifs
            · simp [Nat.shiftLeft_eq]
            · omega
          have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
          omega
      have htest_add : ∀ (s : ℕ), s < 2 ^ n →
          (2 ^ n + s).testBit i = if i = n then true else s.testBit i := by
        intro s hs
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        by_cases h1 : i = n
        · subst h1
          have hdiv : (2 ^ i + s) / 2 ^ i = 1 := by
            rw [Nat.add_div_left _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hs]
          simp [hdiv]
        · rw [if_neg h1]
          by_cases h2 : i < n
          · have hpow : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
              rw [← Nat.pow_add, Nat.add_sub_cancel' (le_of_lt h2)]
            have hdiv : (2 ^ n + s) / 2 ^ i = 2 ^ (n - i) + s / 2 ^ i := by
              rw [hpow, Nat.mul_add_div (Nat.two_pow_pos i)]
            have heven : 2 ^ (n - i) % 2 = 0 := by
              have hsub : n - i = (n - i - 1) + 1 := by omega
              rw [hsub, pow_succ]; omega
            rw [hdiv]
            simp [Nat.add_mod, heven]
          · have hlt2 : 2 ^ n + s < 2 ^ i := by
              have hle : 2 ^ (n + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
              have h2n : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
              omega
            have hlt1 : s < 2 ^ i := by omega
            rw [Nat.div_eq_of_lt hlt2, Nat.div_eq_of_lt hlt1]
      by_cases hfn : f n = true
      · rw [if_pos hfn, Nat.shiftLeft_eq, one_mul, Nat.add_comm, htest_add _ hlt]
        by_cases h1 : i = n
        · subst h1; simp [hfn]
        · rw [if_neg h1, ih i]
          by_cases h2 : i < n
          · rw [if_pos h2, if_pos (by omega)]
          · rw [if_neg h2, if_neg (by omega)]
      · have hfnf : f n = false := by cases hf : f n <;> simp_all
        rw [if_neg hfn, add_zero, ih i]
        by_cases h1 : i = n
        · subst h1; simp [hfnf]
        · by_cases h2 : i < n
          · rw [if_pos h2, if_pos (by omega)]
          · rw [if_neg h2, if_neg (by omega)]
  have h1 := hgen 15 (fun j => decide (W (edgePair j).1 (edgePair j).2 ≠ 0)) e
  simp only [buildMask, he, ↓reduceIte, decide_eq_true_eq] at h1 ⊢
  rw [h1]
  simp

private lemma matching_subMask_of_perm {W : Fin 6 → Fin 6 → ℂ}
    (hWsym : ∀ u v, W v u = W u v)
    (σ : Equiv.Perm (Fin 6))
    (h0 : W (σ 0) (σ 1) ≠ 0) (h1 : W (σ 2) (σ 3) ≠ 0) (h2 : W (σ 4) (σ 5) ≠ 0) :
    ∃ t ∈ matchingEdges, SubMask (maskOf t) (buildMask W) := by
  have hne01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; omega
  have hne23 : σ 2 ≠ σ 3 := fun h => by have := σ.injective h; omega
  have hne45 : σ 4 ≠ σ 5 := fun h => by have := σ.injective h; omega
  let e0 : Fin 15 := ⟨edgeCode (σ 0) (σ 1), edgeCode_lt_15 _ _ hne01⟩
  let e1 : Fin 15 := ⟨edgeCode (σ 2) (σ 3), edgeCode_lt_15 _ _ hne23⟩
  let e2 : Fin 15 := ⟨edgeCode (σ 4) (σ 5), edgeCode_lt_15 _ _ hne45⟩
  have hbit : ∀ (e : Fin 15) (u v : Fin 6), u ≠ v → e.1 = edgeCode u v → W u v ≠ 0 →
      (buildMask W).testBit e.1 = true := by
    intro e u v huv he hnz
    rw [testBit_buildMask W e.1 e.2, he]
    rcases edgePair_edgeCode u v huv with hp | hp
    · rw [hp]; exact hnz
    · rw [hp, hWsym]; exact hnz
  have hb0 : (buildMask W).testBit e0.1 = true := hbit e0 (σ 0) (σ 1) hne01 rfl h0
  have hb1 : (buildMask W).testBit e1.1 = true := hbit e1 (σ 2) (σ 3) hne23 rfl h1
  have hb2 : (buildMask W).testBit e2.1 = true := hbit e2 (σ 4) (σ 5) hne45 rfl h2
  have hpair_set : ∀ (e : Fin 15) (u v : Fin 6), u ≠ v → e.1 = edgeCode u v →
      ((edgePair e.1).1 = u ∧ (edgePair e.1).2 = v) ∨ ((edgePair e.1).1 = v ∧ (edgePair e.1).2 = u) := by
    intro e u v huv he
    rw [he]
    rcases edgePair_edgeCode u v huv with hp | hp <;> simp [hp]
  have hnd6 : ∀ (x0 x1 x2 : Fin 15),
      ({x0, x1, x2} : Finset (Fin 15)) = {e0, e1, e2} → x0 < x1 → x1 < x2 →
      [(edgePair x0.1).1, (edgePair x0.1).2, (edgePair x1.1).1, (edgePair x1.1).2,
       (edgePair x2.1).1, (edgePair x2.1).2].Nodup := by
    intro x0 x1 x2 hset hx01 hx12
    have hdisj_e : e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 := by
      have hpair_eq : ∀ u1 v1 u2 v2 : Fin 6, u1 ≠ v1 → u2 ≠ v2 →
          edgeCode u1 v1 = edgeCode u2 v2 → (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by
        intro u1 v1 u2 v2; revert u1 v1 u2 v2; decide
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases hpair_eq _ _ _ _ hne01 hne23 (congrArg Fin.val h) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        · have := σ.injective h'; omega
      · rcases hpair_eq _ _ _ _ hne01 hne45 (congrArg Fin.val h) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        · have := σ.injective h'; omega
      · rcases hpair_eq _ _ _ _ hne23 hne45 (congrArg Fin.val h) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        · have := σ.injective h'; omega
    have hnd_all : [σ 0, σ 1, σ 2, σ 3, σ 4, σ 5].Nodup := by
      have hne : ∀ i j : Fin 6, i ≠ j → σ i ≠ σ j := fun i j hij h => hij (σ.injective h)
      simp [hne]
    have hperm_el : ∀ (a b c d r s : Fin 6), [a, b, c, d, r, s].Nodup →
        ∀ (a' b' : Fin 6), (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) →
        ∀ (c' d' : Fin 6), (c' = c ∧ d' = d) ∨ (c' = d ∧ d' = c) →
        ∀ (r' s' : Fin 6), (r' = r ∧ s' = s) ∨ (r' = s ∧ s' = r) →
        [a', b', c', d', r', s'].Nodup := by
      intro a b c d r s hnd' a' b' hab c' d' hcd r' s' hrs
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd' ⊢
        tauto
    have hnd_e012 : [(edgePair e0.1).1, (edgePair e0.1).2, (edgePair e1.1).1, (edgePair e1.1).2,
        (edgePair e2.1).1, (edgePair e2.1).2].Nodup :=
      hperm_el _ _ _ _ _ _ hnd_all _ _ (hpair_set e0 _ _ hne01 rfl)
        _ _ (hpair_set e1 _ _ hne23 rfl) _ _ (hpair_set e2 _ _ hne45 rfl)
    have hx_mem : x0 ∈ ({e0, e1, e2} : Finset (Fin 15)) ∧ x1 ∈ ({e0, e1, e2} : Finset (Fin 15)) ∧
        x2 ∈ ({e0, e1, e2} : Finset (Fin 15)) := by
      rw [← hset]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
    have hx_ne : x0 ≠ x1 ∧ x0 ≠ x2 ∧ x1 ≠ x2 := ⟨ne_of_lt hx01, ne_of_lt (lt_trans hx01 hx12), ne_of_lt hx12⟩
    have hperm_pair : ∀ (a b c d r s : Fin 6), [a, b, c, d, r, s].Nodup →
        [a, b, r, s, c, d].Nodup ∧ [c, d, a, b, r, s].Nodup ∧
        [c, d, r, s, a, b].Nodup ∧ [r, s, a, b, c, d].Nodup ∧ [r, s, c, d, a, b].Nodup := by
      intro a b c d r s h
      have h1 : ([a, b, c, d, r, s] : List (Fin 6)).Perm [a, b, r, s, c, d] := by
        have : ([c, d] ++ [r, s]).Perm ([r, s] ++ [c, d]) := List.perm_append_comm
        exact List.Perm.cons a (List.Perm.cons b this)
      have h2 : ([a, b, c, d, r, s] : List (Fin 6)).Perm [c, d, a, b, r, s] := by
        have : ([a, b] ++ [c, d]).Perm ([c, d] ++ [a, b]) := List.perm_append_comm
        exact List.Perm.append_right [r, s] this
      have h3 : ([a, b, c, d, r, s] : List (Fin 6)).Perm [c, d, r, s, a, b] :=
        List.perm_append_comm (l₁ := [a, b]) (l₂ := [c, d, r, s])
      have h4 : ([a, b, c, d, r, s] : List (Fin 6)).Perm [r, s, a, b, c, d] :=
        List.perm_append_comm (l₁ := [a, b, c, d]) (l₂ := [r, s])
      have h5 : ([a, b, c, d, r, s] : List (Fin 6)).Perm [r, s, c, d, a, b] :=
        h1.trans (List.perm_append_comm (l₁ := [a, b]) (l₂ := [r, s, c, d]))
      exact ⟨h1.nodup_iff.mp h, h2.nodup_iff.mp h, h3.nodup_iff.mp h, h4.nodup_iff.mp h, h5.nodup_iff.mp h⟩
    have hP6 := hperm_pair _ _ _ _ _ _ hnd_e012
    rcases hx_mem.1 with rfl | rfl | rfl <;>
    rcases hx_mem.2.1 with rfl | rfl | rfl <;>
    rcases hx_mem.2.2 with rfl | rfl | rfl
    all_goals
      try (exfalso; exact hx_ne.1 rfl)
      try (exfalso; exact hx_ne.2.1 rfl)
      try (exfalso; exact hx_ne.2.2 rfl)
    · exact hnd_e012
    · exact hP6.1
    · exact hP6.2.1
    · exact hP6.2.2.1
    · exact hP6.2.2.2.1
    · exact hP6.2.2.2.2
  have hsub_of_bits : ∀ a b c : Nat,
      (buildMask W).testBit a = true → (buildMask W).testBit b = true → (buildMask W).testBit c = true →
      SubMask (maskOf (a, b, c)) (buildMask W) := by
    intro a b c ha hb hc e he
    simp only [maskOf, Nat.testBit_lor, Bool.or_eq_true, testBit_one_shiftLeft] at he
    rcases he with (rfl | rfl) | rfl
    · exact ha
    · exact hb
    · exact hc
  have hsort : ∃ x0 x1 x2 : Fin 15, x0 < x1 ∧ x1 < x2 ∧
      ({x0, x1, x2} : Finset (Fin 15)) = {e0, e1, e2} ∧
      (buildMask W).testBit x0.1 = true ∧ (buildMask W).testBit x1.1 = true ∧ (buildMask W).testBit x2.1 = true := by
    have hdisj_e : e0 ≠ e1 ∧ e0 ≠ e2 ∧ e1 ≠ e2 := by
      have hpair_eq : ∀ u1 v1 u2 v2 : Fin 6, u1 ≠ v1 → u2 ≠ v2 →
          edgeCode u1 v1 = edgeCode u2 v2 → (u1 = u2 ∧ v1 = v2) ∨ (u1 = v2 ∧ v1 = u2) := by
        intro u1 v1 u2 v2; revert u1 v1 u2 v2; decide
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · rcases hpair_eq _ _ _ _ hne01 hne23 (congrArg Fin.val h) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        · have := σ.injective h'; omega
      · rcases hpair_eq _ _ _ _ hne01 hne45 (congrArg Fin.val h) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        · have := σ.injective h'; omega
      · rcases hpair_eq _ _ _ _ hne23 hne45 (congrArg Fin.val h) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        · have := σ.injective h'; omega
    have hset3 : ∀ (a b c : Fin 15),
        (a = e0 ∨ a = e1 ∨ a = e2) → (b = e0 ∨ b = e1 ∨ b = e2) → (c = e0 ∨ c = e1 ∨ c = e2) →
        (e0 = a ∨ e0 = b ∨ e0 = c) → (e1 = a ∨ e1 = b ∨ e1 = c) → (e2 = a ∨ e2 = b ∨ e2 = c) →
        ({a, b, c} : Finset (Fin 15)) = {e0, e1, e2} := by
      intro a b c ha hb hc h0 h1 h2
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun hx => by rcases hx with rfl | rfl | rfl <;> assumption,
             fun hx => by rcases hx with rfl | rfl | rfl <;> assumption⟩
    rcases lt_or_gt_of_ne hdisj_e.1 with h01 | h10 <;>
    rcases lt_or_gt_of_ne hdisj_e.2.1 with h02 | h20 <;>
    rcases lt_or_gt_of_ne hdisj_e.2.2 with h12 | h21
    · exact ⟨e0, e1, e2, h01, h12, rfl, hb0, hb1, hb2⟩
    · exact ⟨e0, e2, e1, h02, h21, hset3 _ _ _ (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)), hb0, hb2, hb1⟩
    · exact absurd (lt_trans h01 h12) (not_lt.mpr (le_of_lt h20))
    · exact ⟨e2, e0, e1, h20, h01, hset3 _ _ _ (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl), hb2, hb0, hb1⟩
    · exact ⟨e1, e0, e2, h10, h02, hset3 _ _ _ (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)), hb1, hb0, hb2⟩
    · exact absurd (lt_trans h10 h02) (not_lt.mpr (le_of_lt h21))
    · exact ⟨e1, e2, e0, h12, h20, hset3 _ _ _ (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl) (Or.inr (Or.inl rfl)), hb1, hb2, hb0⟩
    · exact ⟨e2, e1, e0, h21, h10, hset3 _ _ _ (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) (Or.inl rfl), hb2, hb1, hb0⟩
  rcases hsort with ⟨x0, x1, x2, hx01, hx12, hset, hx0, hx1, hx2⟩
  exact ⟨(x0.1, x1.1, x2.1), mem_matchingEdges_of_disjoint x0 x1 x2 hx01 hx12 (hnd6 x0 x1 x2 hset hx01 hx12),
    hsub_of_bits x0.1 x1.1 x2.1 hx0 hx1 hx2⟩

end OMA.P_mo_423223_R1_H2

theorem OMA.solution : OMA.R_mo_423223_R1.H2 := by
  intro c hc
  by_contra hgt
  have hc3 : 3 ≤ c := by omega
  rcases hc with ⟨ω0, hmono0, hchrom0⟩
  let c0 : Fin c := ⟨0, by omega⟩
  let c1 : Fin c := ⟨1, by omega⟩
  let c2 : Fin c := ⟨2, by omega⟩
  have hc01 : c0 ≠ c1 := by intro h; have := congrArg Fin.val h; dsimp only [c0, c1] at this; omega
  have hc02 : c0 ≠ c2 := by intro h; have := congrArg Fin.val h; dsimp only [c0, c2] at this; omega
  have hc12 : c1 ≠ c2 := by intro h; have := congrArg Fin.val h; dsimp only [c1, c2] at this; omega
  rcases OMA.P_mo_423223_R1_H2.exists_nonzero_perm hchrom0 c0 with ⟨σ₀, hσ0, hσ1, hσ2⟩
  let ω : Fin (3 * 2) → Fin (3 * 2) → Fin c → Fin c → ℂ := fun u v a b => ω0 (σ₀ u) (σ₀ v) a b
  have hmono : MonoEdgeOnly 3 c ω :=
    ⟨fun v w a b => hmono0.1 (σ₀ v) (σ₀ w) a b, fun v w a b hab => hmono0.2 (σ₀ v) (σ₀ w) a b hab⟩
  have hchrom : Monochromatic 3 c ω := by
    intro x
    have h := hchrom0 (x ∘ σ₀.symm)
    have hconst : (∀ i k : Fin 6, (x ∘ σ₀.symm) i = (x ∘ σ₀.symm) k) ↔ (∀ i k : Fin 6, x i = x k) := by
      constructor
      · intro h' i k; have := h' (σ₀ i) (σ₀ k); simpa using this
      · intro h' i k; exact h' (σ₀.symm i) (σ₀.symm k)
    calc (∑ σ : Equiv.Perm (Fin 6), ∏ j : Fin 3,
            ω (σ (pairVertex 3 j 0)) (σ (pairVertex 3 j 1))
              (x (σ (pairVertex 3 j 0))) (x (σ (pairVertex 3 j 1))))
        = ∑ σ : Equiv.Perm (Fin 6), ∏ j : Fin 3,
            ω0 (σ (pairVertex 3 j 0)) (σ (pairVertex 3 j 1))
              ((x ∘ σ₀.symm) (σ (pairVertex 3 j 0))) ((x ∘ σ₀.symm) (σ (pairVertex 3 j 1))) := by
            conv_rhs => rw [← Equiv.sum_comp (Equiv.mulLeft σ₀)]
            refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun j _ => ?_
            simp [ω, Equiv.mulLeft, Function.comp_apply, Equiv.Perm.mul_apply]
      _ = if ∀ i k, (x ∘ σ₀.symm) i = (x ∘ σ₀.symm) k then ((Nat.factorial 3 * 2 ^ 3 : ℕ) : ℂ) else 0 := h
      _ = if ∀ i k, x i = x k then ((Nat.factorial 3 * 2 ^ 3 : ℕ) : ℂ) else 0 := by simp only [hconst]
  let W0 : Fin 6 → Fin 6 → ℂ := fun u v => ω u v c0 c0
  let W1 : Fin 6 → Fin 6 → ℂ := fun u v => ω u v c1 c1
  let W2 : Fin 6 → Fin 6 → ℂ := fun u v => ω u v c2 c2
  let A : Nat := OMA.P_mo_423223_R1_H2.buildMask W0
  let B : Nat := OMA.P_mo_423223_R1_H2.buildMask W1
  let C : Nat := OMA.P_mo_423223_R1_H2.buildMask W2
  have hA0 : OMA.P_mo_423223_R1_H2.SubMask OMA.P_mo_423223_R1_H2.mA0 A := by
    have hb0 : A.testBit 0 = true :=
      (OMA.P_mo_423223_R1_H2.testBit_buildMask W0 0 (by omega)).mpr hσ0
    have hb9 : A.testBit 9 = true :=
      (OMA.P_mo_423223_R1_H2.testBit_buildMask W0 9 (by omega)).mpr hσ1
    have hb14 : A.testBit 14 = true :=
      (OMA.P_mo_423223_R1_H2.testBit_buildMask W0 14 (by omega)).mpr hσ2
    intro e he
    simp only [OMA.P_mo_423223_R1_H2.mA0, OMA.P_mo_423223_R1_H2.maskOf,
      Nat.testBit_lor, Bool.or_eq_true, OMA.P_mo_423223_R1_H2.testBit_one_shiftLeft] at he
    rcases he with (rfl | rfl) | rfl
    · exact hb0
    · exact hb9
    · exact hb14
  rcases OMA.P_mo_423223_R1_H2.exists_nonzero_perm hchrom c1 with ⟨σ1, hs10, hs11, hs12⟩
  rcases OMA.P_mo_423223_R1_H2.matching_subMask_of_perm (fun u v => hmono.1 u v c1 c1) σ1 hs10 hs11 hs12 with
    ⟨tB, htB_mem, hBsub⟩
  rcases OMA.P_mo_423223_R1_H2.exists_nonzero_perm hchrom c2 with ⟨σ2, hs20, hs21, hs22⟩
  rcases OMA.P_mo_423223_R1_H2.matching_subMask_of_perm (fun u v => hmono.1 u v c2 c2) σ2 hs20 hs21 hs22 with
    ⟨tC, htC_mem, hCsub⟩
  have hvalid : OMA.P_mo_423223_R1_H2.ValidTriple A B C := by
    have hmatch_lt : ∀ t ∈ OMA.P_mo_423223_R1_H2.matchingEdges, t.1 < 15 ∧ t.2.1 < 15 ∧ t.2.2 < 15 := by decide
    have hrb : OMA.P_mo_423223_R1_H2.hasRainbow A B C = false := by
      by_contra htr
      have htr' : OMA.P_mo_423223_R1_H2.hasRainbow A B C = true := by cases h : OMA.P_mo_423223_R1_H2.hasRainbow A B C <;> simp_all
      simp only [OMA.P_mo_423223_R1_H2.hasRainbow, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true] at htr'
      rcases htr' with ⟨⟨x, y, z⟩, hmem, h⟩
      have hlt := hmatch_lt (x, y, z) hmem
      have hnd := OMA.P_mo_423223_R1_H2.matchingEdges_nodup (x, y, z) hmem
      rcases h with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) |
        ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
      · have w1 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W0 x hlt.1).mp h1
        have w2 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W1 y hlt.2.1).mp h2
        have w3 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W2 z hlt.2.2).mp h3
        exact mul_ne_zero (mul_ne_zero w1 w2) w3
          (OMA.P_mo_423223_R1_H2.no_rainbow_perm hmono hchrom hc01 hc02 hc12 _ _ _ _ _ _ hnd)
      · have w1 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W0 x hlt.1).mp h1
        have w2 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W1 z hlt.2.2).mp h2
        have w3 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W2 y hlt.2.1).mp h3
        exact mul_ne_zero (mul_ne_zero w1 w3) w2
          (OMA.P_mo_423223_R1_H2.no_rainbow_perm hmono hchrom hc02 hc01 hc12.symm _ _ _ _ _ _ hnd)
      · have w1 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W0 y hlt.2.1).mp h1
        have w2 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W1 x hlt.1).mp h2
        have w3 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W2 z hlt.2.2).mp h3
        exact mul_ne_zero (mul_ne_zero w2 w1) w3
          (OMA.P_mo_423223_R1_H2.no_rainbow_perm hmono hchrom hc01.symm hc12 hc02 _ _ _ _ _ _ hnd)
      · have w1 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W0 y hlt.2.1).mp h1
        have w2 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W1 z hlt.2.2).mp h2
        have w3 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W2 x hlt.1).mp h3
        exact mul_ne_zero (mul_ne_zero w3 w1) w2
          (OMA.P_mo_423223_R1_H2.no_rainbow_perm hmono hchrom hc02.symm hc12.symm hc01 _ _ _ _ _ _ hnd)
      · have w1 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W0 z hlt.2.2).mp h1
        have w2 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W1 x hlt.1).mp h2
        have w3 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W2 y hlt.2.1).mp h3
        exact mul_ne_zero (mul_ne_zero w2 w3) w1
          (OMA.P_mo_423223_R1_H2.no_rainbow_perm hmono hchrom hc12 hc01.symm hc02.symm _ _ _ _ _ _ hnd)
      · have w1 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W0 z hlt.2.2).mp h1
        have w2 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W1 y hlt.2.1).mp h2
        have w3 := (OMA.P_mo_423223_R1_H2.testBit_buildMask W2 x hlt.1).mp h3
        exact mul_ne_zero (mul_ne_zero w3 w2) w1
          (OMA.P_mo_423223_R1_H2.no_rainbow_perm hmono hchrom hc12.symm hc02.symm hc01.symm _ _ _ _ _ _ hnd)
    have h4prop : ∀ (kX kY : Fin c), kX ≠ kY → ∀ e : Fin 15,
        let MX := OMA.P_mo_423223_R1_H2.buildMask (fun u v => ω u v kX kX)
        let MY := OMA.P_mo_423223_R1_H2.buildMask (fun u v => ω u v kY kY)
        let ((p1, q1), (p2, q2), (p3, q3)) := OMA.P_mo_423223_R1_H2.compTriples e.1
        MX.testBit e.1 = true →
        ((MY.testBit p1 = true ∧ MY.testBit q1 = true) →
          (MY.testBit p2 = true ∧ MY.testBit q2 = true) ∨ (MY.testBit p3 = true ∧ MY.testBit q3 = true)) ∧
        ((MY.testBit p2 = true ∧ MY.testBit q2 = true) →
          (MY.testBit p1 = true ∧ MY.testBit q1 = true) ∨ (MY.testBit p3 = true ∧ MY.testBit q3 = true)) ∧
        ((MY.testBit p3 = true ∧ MY.testBit q3 = true) →
          (MY.testBit p1 = true ∧ MY.testBit q1 = true) ∨ (MY.testBit p2 = true ∧ MY.testBit q2 = true)) := by
      intro kX kY hXY e
      have hsp := OMA.P_mo_423223_R1_H2.compTriples_spec e
      dsimp only
      intro hMX
      have hWX : ω (OMA.P_mo_423223_R1_H2.edgePair e.1).1 (OMA.P_mo_423223_R1_H2.edgePair e.1).2 kX kX ≠ 0 :=
        (OMA.P_mo_423223_R1_H2.testBit_buildMask _ e.1 e.2).mp hMX
      have hstep : ∀ (i : Fin 3),
          let ((p1, q1), (p2, q2), (p3, q3)) := OMA.P_mo_423223_R1_H2.compTriples e.1
          let cur := match i with | 0 => (p1, q1) | 1 => (p2, q2) | 2 => (p3, q3)
          let oth1 := match i with | 0 => (p2, q2) | 1 => (p1, q1) | 2 => (p1, q1)
          let oth2 := match i with | 0 => (p3, q3) | 1 => (p3, q3) | 2 => (p2, q2)
          let MY := OMA.P_mo_423223_R1_H2.buildMask (fun u v => ω u v kY kY)
          MY.testBit cur.1 = true ∧ MY.testBit cur.2 = true →
          (MY.testBit oth1.1 = true ∧ MY.testBit oth1.2 = true) ∨
          (MY.testBit oth2.1 = true ∧ MY.testBit oth2.2 = true) := by
        intro i
        have hov := OMA.P_mo_423223_R1_H2.other_pairs_cover e i
        have hlt_all :
            (OMA.P_mo_423223_R1_H2.compTriples e.1).1.1 < 15 ∧
            (OMA.P_mo_423223_R1_H2.compTriples e.1).1.2 < 15 ∧
            (OMA.P_mo_423223_R1_H2.compTriples e.1).2.1.1 < 15 ∧
            (OMA.P_mo_423223_R1_H2.compTriples e.1).2.1.2 < 15 ∧
            (OMA.P_mo_423223_R1_H2.compTriples e.1).2.2.1 < 15 ∧
            (OMA.P_mo_423223_R1_H2.compTriples e.1).2.2.2 < 15 := by
          exact ⟨hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1,
                 hsp.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.2.2.1⟩
        have hnd_i :
            let ((p1, q1), (p2, q2), (p3, q3)) := OMA.P_mo_423223_R1_H2.compTriples e.1
            let cur := match i with | 0 => (p1, q1) | 1 => (p2, q2) | 2 => (p3, q3)
            [(OMA.P_mo_423223_R1_H2.edgePair e.1).1, (OMA.P_mo_423223_R1_H2.edgePair e.1).2,
             (OMA.P_mo_423223_R1_H2.edgePair cur.1).1, (OMA.P_mo_423223_R1_H2.edgePair cur.1).2,
             (OMA.P_mo_423223_R1_H2.edgePair cur.2).1, (OMA.P_mo_423223_R1_H2.edgePair cur.2).2].Nodup := by
          fin_cases i
          · exact hsp.1
          · exact hsp.2.2.2.2.2.2.2.2.2.2.1
          · exact hsp.2.2.2.2.2.2.2.2.2.2.2
        have hlt_cur :
            let ((p1, q1), (p2, q2), (p3, q3)) := OMA.P_mo_423223_R1_H2.compTriples e.1
            let cur := match i with | 0 => (p1, q1) | 1 => (p2, q2) | 2 => (p3, q3)
            let oth1 := match i with | 0 => (p2, q2) | 1 => (p1, q1) | 2 => (p1, q1)
            let oth2 := match i with | 0 => (p3, q3) | 1 => (p3, q3) | 2 => (p2, q2)
            cur.1 < 15 ∧ cur.2 < 15 ∧ oth1.1 < 15 ∧ oth1.2 < 15 ∧ oth2.1 < 15 ∧ oth2.2 < 15 := by
          fin_cases i
          · exact ⟨hlt_all.1, hlt_all.2.1, hlt_all.2.2.1, hlt_all.2.2.2.1, hlt_all.2.2.2.2.1, hlt_all.2.2.2.2.2⟩
          · exact ⟨hlt_all.2.2.1, hlt_all.2.2.2.1, hlt_all.1, hlt_all.2.1, hlt_all.2.2.2.2.1, hlt_all.2.2.2.2.2⟩
          · exact ⟨hlt_all.2.2.2.2.1, hlt_all.2.2.2.2.2, hlt_all.1, hlt_all.2.1, hlt_all.2.2.1, hlt_all.2.2.2.1⟩
        dsimp only at hov hnd_i hlt_cur ⊢
        rintro ⟨hc1, hc2⟩
        have hw1 := (OMA.P_mo_423223_R1_H2.testBit_buildMask (fun u v => ω u v kY kY) _ hlt_cur.1).mp hc1
        have hw2 := (OMA.P_mo_423223_R1_H2.testBit_buildMask (fun u v => ω u v kY kY) _ hlt_cur.2.1).mp hc2
        have hres := OMA.P_mo_423223_R1_H2.no_single_4match hmono hchrom hXY _ _ _ _ _ _ hnd_i hWX hw1 hw2
        have hbit_from_edge : ∀ (x y : Fin 6) (m : Nat), m < 15 → x ≠ y →
            OMA.P_mo_423223_R1_H2.edgeCode x y = m → ω x y kY kY ≠ 0 →
            (OMA.P_mo_423223_R1_H2.buildMask (fun u v => ω u v kY kY)).testBit m = true := by
          intro x y m hm hxy hcode hnz
          rw [OMA.P_mo_423223_R1_H2.testBit_buildMask _ m hm, ← hcode]
          rcases OMA.P_mo_423223_R1_H2.edgePair_edgeCode x y hxy with hp | hp
          · rw [hp]; exact hnz
          · rw [hp, hmono.1]; exact hnz
        have hnd_e : ∀ (a b c d u v : Fin 6), [a, b, c, d, u, v].Nodup →
            c ≠ u ∧ d ≠ v ∧ c ≠ v ∧ d ≠ u := by
          intro a b c d u v hnd'
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd'
          exact ⟨hnd'.2.2.1.2.1, hnd'.2.2.2.1.2, hnd'.2.2.1.2.2, hnd'.2.2.2.1.1⟩
        have hdis := hnd_e _ _ _ _ _ _ hnd_i
        rcases hov with ⟨⟨hA1, hA2⟩ | ⟨hA1, hA2⟩, ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩⟩ |
                         ⟨⟨hA1, hA2⟩ | ⟨hA1, hA2⟩, ⟨hB1, hB2⟩ | ⟨hB1, hB2⟩⟩
        all_goals
          rcases hres with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
        · left; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.1 hdis.1 hA1 hr1, hbit_from_edge _ _ _ hlt_cur.2.2.2.1 hdis.2.1 hA2 hr2⟩
        · right; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.2.2.1 hdis.2.2.1 hB1 hr1, hbit_from_edge _ _ _ hlt_cur.2.2.2.2.2 hdis.2.2.2 hB2 hr2⟩
        · left; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.1 hdis.1 hA1 hr1, hbit_from_edge _ _ _ hlt_cur.2.2.2.1 hdis.2.1 hA2 hr2⟩
        · right; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.2.2.1 hdis.2.2.2 hB2 hr2, hbit_from_edge _ _ _ hlt_cur.2.2.2.2.2 hdis.2.2.1 hB1 hr1⟩
        · left; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.1 hdis.2.1 hA2 hr2, hbit_from_edge _ _ _ hlt_cur.2.2.2.1 hdis.1 hA1 hr1⟩
        · right; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.2.2.1 hdis.2.2.1 hB1 hr1, hbit_from_edge _ _ _ hlt_cur.2.2.2.2.2 hdis.2.2.2 hB2 hr2⟩
        · left; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.1 hdis.2.1 hA2 hr2, hbit_from_edge _ _ _ hlt_cur.2.2.2.1 hdis.1 hA1 hr1⟩
        · right; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.2.2.1 hdis.2.2.2 hB2 hr2, hbit_from_edge _ _ _ hlt_cur.2.2.2.2.2 hdis.2.2.1 hB1 hr1⟩
        · right; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.2.2.1 hdis.1 hA1 hr1, hbit_from_edge _ _ _ hlt_cur.2.2.2.2.2 hdis.2.1 hA2 hr2⟩
        · left; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.1 hdis.2.2.1 hB1 hr1, hbit_from_edge _ _ _ hlt_cur.2.2.2.1 hdis.2.2.2 hB2 hr2⟩
        · right; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.2.2.1 hdis.1 hA1 hr1, hbit_from_edge _ _ _ hlt_cur.2.2.2.2.2 hdis.2.1 hA2 hr2⟩
        · left; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.1 hdis.2.2.2 hB2 hr2, hbit_from_edge _ _ _ hlt_cur.2.2.2.1 hdis.2.2.1 hB1 hr1⟩
        · right; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.2.2.1 hdis.2.1 hA2 hr2, hbit_from_edge _ _ _ hlt_cur.2.2.2.2.2 hdis.1 hA1 hr1⟩
        · left; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.1 hdis.2.2.1 hB1 hr1, hbit_from_edge _ _ _ hlt_cur.2.2.2.1 hdis.2.2.2 hB2 hr2⟩
        · right; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.2.2.1 hdis.2.1 hA2 hr2, hbit_from_edge _ _ _ hlt_cur.2.2.2.2.2 hdis.1 hA1 hr1⟩
        · left; exact ⟨hbit_from_edge _ _ _ hlt_cur.2.2.1 hdis.2.2.2 hB2 hr2, hbit_from_edge _ _ _ hlt_cur.2.2.2.1 hdis.2.2.1 hB1 hr1⟩
      exact ⟨hstep 0, hstep 1, hstep 2⟩
    refine ⟨hrb, fun e he => ?_⟩
    exact ⟨h4prop c0 c1 hc01 ⟨e, he⟩, h4prop c0 c2 hc02 ⟨e, he⟩,
           h4prop c1 c0 hc01.symm ⟨e, he⟩, h4prop c1 c2 hc12 ⟨e, he⟩,
           h4prop c2 c0 hc02.symm ⟨e, he⟩, h4prop c2 c1 hc12.symm ⟨e, he⟩⟩
  have href : OMA.P_mo_423223_R1_H2.refute 7 OMA.P_mo_423223_R1_H2.mA0
      (OMA.P_mo_423223_R1_H2.maskOf tB) (OMA.P_mo_423223_R1_H2.maskOf tC) = true := by
    have hall := OMA.P_mo_423223_R1_H2.all_refuted
    simp only [List.all_eq_true] at hall
    exact hall tB htB_mem tC htC_mem
  exact OMA.P_mo_423223_R1_H2.refute_sound hvalid 7 _ _ _ hA0 hBsub hCsub href
