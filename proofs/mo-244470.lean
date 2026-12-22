import OMAStatements.S_mo_244470

namespace OMA.S_mo_244470

private theorem posetHom_ext {P Q : FinPos} {f g : PosetHom P Q} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g; congr; exact funext h

/-! ### Part 1: Embeddings of Δ, G, □, Ω_pos into FinPosCat -/

private theorem part1_globe_faithful : IsFaithful globeToFinPos := by
  intro m n f g hfg
  let m' : Nat := m
  let n' : Nat := n
  cases f with
  | id =>
    cases g with
    | id => rfl
    | face h _ => exact absurd h (Nat.lt_irrefl _)
  | face h1 s1 =>
    cases g with
    | id => exact absurd h1 (Nat.lt_irrefl _)
    | face h2 s2 =>
      have htop := congrArg (fun (φ : PosetHom (globePoset m') (globePoset n')) =>
        (φ.toFun ⟨2 * m', Nat.lt_succ_self (2 * m')⟩).val) hfg
      dsimp only [globeToFinPos, globeMapFin] at htop
      rw [dif_neg (Nat.lt_irrefl (2 * m')), dif_neg (Nat.lt_irrefl (2 * m'))] at htop
      cases s1 <;> cases s2
      · rfl
      · simp at htop
      · simp at htop
      · rfl

/-! ### Part 2a: Pushouts Along Downward-Closed Embeddings in FinPosCat -/

private def findPreimage {A Q : FinPos} (j : DownClosedEmb A Q) (q : Fin Q.card) : Option (Fin A.card) :=
  (List.finRange A.card).find? (fun a => decide (j.toHom.toFun a = q))

private theorem findPreimage_some {A Q : FinPos} (j : DownClosedEmb A Q) {q : Fin Q.card} {a : Fin A.card}
    (h : findPreimage j q = some a) : j.toHom.toFun a = q := by
  dsimp only [findPreimage] at h
  have h1 := List.find?_some h
  exact of_decide_eq_true h1

private theorem findPreimage_none {A Q : FinPos} (j : DownClosedEmb A Q) {q : Fin Q.card}
    (h : findPreimage j q = none) (a : Fin A.card) : j.toHom.toFun a ≠ q := by
  intro heq
  have h1 := List.find?_eq_none.mp h a (List.mem_finRange a)
  rw [decide_eq_true heq] at h1
  exact h1 rfl

private theorem findPreimage_eq_some_of_eq {A Q : FinPos} (j : DownClosedEmb A Q) (a : Fin A.card) :
    findPreimage j (j.toHom.toFun a) = some a := by
  cases h : findPreimage j (j.toHom.toFun a) with
  | none => exact absurd rfl (findPreimage_none j h a)
  | some a' =>
    have heq := findPreimage_some j h
    rw [j.injective a' a heq]

/-- Index of an element in a list (0-based, returns `l.length` if absent). -/
private def idxOf {α : Type} [DecidableEq α] : List α → α → Nat
  | [], _ => 0
  | x :: xs, y => if x = y then 0 else idxOf xs y + 1

private theorem idxOf_lt {α : Type} [DecidableEq α] {l : List α} {y : α} (h : y ∈ l) :
    idxOf l y < l.length := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    dsimp only [idxOf, List.length_cons]
    by_cases hxy : x = y
    · rw [if_pos hxy]; exact Nat.zero_lt_succ _
    · rw [if_neg hxy]
      cases h with
      | head => exact absurd rfl hxy
      | tail _ hmem => exact Nat.succ_lt_succ (ih hmem)

private theorem getElem_idxOf {α : Type} [DecidableEq α] {l : List α} {y : α} (h : y ∈ l) :
    l[idxOf l y]'(idxOf_lt h) = y := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    dsimp only [idxOf]
    by_cases hxy : x = y
    · simp only [if_pos hxy, List.getElem_cons_zero]; exact hxy
    · simp only [if_neg hxy, List.getElem_cons_succ]
      cases h with
      | head => exact absurd rfl hxy
      | tail _ hmem => exact ih hmem

private theorem idxOf_getElem {α : Type} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (k : Nat) (hk : k < l.length) : idxOf l (l[k]'hk) = k := by
  induction l generalizing k with
  | nil => cases hk
  | cons x xs ih =>
    cases hnd with
    | cons hx hnd' =>
      cases k with
      | zero => dsimp only [idxOf, List.getElem_cons_zero]; rw [if_pos rfl]
      | succ k' =>
        dsimp only [idxOf, List.getElem_cons_succ]
        have hne : x ≠ xs[k']'(Nat.lt_of_succ_lt_succ hk) := fun heq =>
          hx _ (List.getElem_mem _) heq
        rw [if_neg hne, ih hnd' k' (Nat.lt_of_succ_lt_succ hk)]

private theorem part2a_pushout (A P Q : FinPos) (i : DownClosedEmb A P) (j : DownClosedEmb A Q) :
    ∃ (R : FinPos) (inl : DownClosedEmb P R) (inr : DownClosedEmb Q R),
      IsPushout (C := FinPosCat) i.toHom j.toHom inl.toHom inr.toHom ∧
      ∀ (p : Fin P.card) (q : Fin Q.card),
        (∀ a : Fin A.card, i.toHom.toFun a ≠ p) →
        (∀ a : Fin A.card, j.toHom.toFun a ≠ q) →
        R.le (inl.toHom.toFun p) (inr.toHom.toFun q) = false ∧
        R.le (inr.toHom.toFun q) (inl.toHom.toFun p) = false := by
  let qRest : List (Fin Q.card) :=
    (List.finRange Q.card).filter (fun q => (findPreimage j q).isNone)
  have hqRest_nodup : qRest.Nodup := (List.nodup_finRange Q.card).filter _
  have hqRest_mem : ∀ q : Fin Q.card, q ∈ qRest ↔ findPreimage j q = none := by
    intro q
    dsimp only [qRest]
    rw [List.mem_filter]
    constructor
    · intro ⟨_, h⟩; cases hfp : findPreimage j q with | none => rfl | some _ => rw [hfp] at h; cases h
    · intro h; exact ⟨List.mem_finRange q, by rw [h]; rfl⟩
  let rCard := P.card + qRest.length
  let rLe : Fin rCard → Fin rCard → Bool := fun x y =>
    if hx : x.val < P.card then
      if hy : y.val < P.card then
        P.le ⟨x.val, hx⟩ ⟨y.val, hy⟩
      else
        match findPreimage i ⟨x.val, hx⟩ with
        | some a => Q.le (j.toHom.toFun a) (qRest[y.val - P.card]'(by omega))
        | none => false
    else
      if hy : y.val < P.card then
        false
      else
        Q.le (qRest[x.val - P.card]'(by omega)) (qRest[y.val - P.card]'(by omega))
  let R : FinPos :=
    { card := rCard
      le := rLe
      le_refl := fun x => by
        dsimp only [rLe]
        by_cases hx : x.val < P.card
        · rw [dif_pos hx, dif_pos hx]; exact P.le_refl _
        · rw [dif_neg hx, dif_neg hx]; exact Q.le_refl _
      le_antisymm := fun x y hxy hyx => by
        dsimp only [rLe] at hxy hyx
        by_cases hx : x.val < P.card <;> by_cases hy : y.val < P.card
        · rw [dif_pos hx, dif_pos hy] at hxy; rw [dif_pos hy, dif_pos hx] at hyx
          have h := P.le_antisymm ⟨x.val, hx⟩ ⟨y.val, hy⟩ hxy hyx
          have hv := congrArg Fin.val h
          exact Fin.ext hv
        · rw [dif_neg hy, dif_pos hx] at hyx; exact Bool.noConfusion hyx
        · rw [dif_neg hx, dif_pos hy] at hxy; exact Bool.noConfusion hxy
        · rw [dif_neg hx, dif_neg hy] at hxy; rw [dif_neg hy, dif_neg hx] at hyx
          have h := Q.le_antisymm _ _ hxy hyx
          have hidx := congrArg (idxOf qRest) h
          rw [idxOf_getElem hqRest_nodup, idxOf_getElem hqRest_nodup] at hidx
          exact Fin.ext (by omega)
      le_trans := fun x y z hxy hyz => by
        dsimp only [rLe] at hxy hyz ⊢
        by_cases hx : x.val < P.card <;> by_cases hy : y.val < P.card <;> by_cases hz : z.val < P.card
        · rw [dif_pos hx, dif_pos hy] at hxy; rw [dif_pos hy, dif_pos hz] at hyz; rw [dif_pos hx, dif_pos hz]
          exact P.le_trans _ _ _ hxy hyz
        · rw [dif_pos hx, dif_pos hy] at hxy; rw [dif_pos hy, dif_neg hz] at hyz; rw [dif_pos hx, dif_neg hz]
          cases hfy : findPreimage i ⟨y.val, hy⟩ with
          | none => rw [hfy] at hyz; exact Bool.noConfusion hyz
          | some a =>
            rw [hfy] at hyz
            have hya : i.toHom.toFun a = ⟨y.val, hy⟩ := findPreimage_some i hfy
            obtain ⟨a', ha'⟩ := i.downClosed a ⟨x.val, hx⟩ (hya.symm ▸ hxy)
            have hfx : findPreimage i ⟨x.val, hx⟩ = some a' := ha' ▸ findPreimage_eq_some_of_eq i a'
            rw [hfx]
            have ha'a : A.le a' a = true := i.reflects a' a (by rw [ha', hya]; exact hxy)
            exact Q.le_trans _ _ _ (j.toHom.monotone a' a ha'a) hyz
        · rw [dif_neg hy, dif_pos hz] at hyz; exact Bool.noConfusion hyz
        · rw [dif_pos hx, dif_neg hy] at hxy; rw [dif_neg hy, dif_neg hz] at hyz; rw [dif_pos hx, dif_neg hz]
          cases hfx : findPreimage i ⟨x.val, hx⟩ with
          | none => rw [hfx] at hxy; exact Bool.noConfusion hxy
          | some a =>
            rw [hfx] at hxy
            exact Q.le_trans _ _ _ hxy hyz
        · rw [dif_neg hx, dif_pos hy] at hxy; exact Bool.noConfusion hxy
        · rw [dif_neg hx, dif_pos hy] at hxy; exact Bool.noConfusion hxy
        · rw [dif_neg hy, dif_pos hz] at hyz; exact Bool.noConfusion hyz
        · rw [dif_neg hx, dif_neg hy] at hxy; rw [dif_neg hy, dif_neg hz] at hyz; rw [dif_neg hx, dif_neg hz]
          exact Q.le_trans _ _ _ hxy hyz }
  let inlHom : PosetHom P R :=
    { toFun := fun p => ⟨p.val, by dsimp only [R, rCard]; omega⟩
      monotone := fun p1 p2 h => by
        dsimp only [R, rLe]
        rw [dif_pos p1.isLt, dif_pos p2.isLt]; exact h }
  let inl : DownClosedEmb P R :=
    { toHom := inlHom
      injective := fun p1 p2 h => by
        have hv := congrArg Fin.val h
        exact Fin.ext hv
      reflects := fun p1 p2 h => by
        dsimp only [R, rLe, inlHom] at h
        rw [dif_pos p1.isLt, dif_pos p2.isLt] at h; exact h
      downClosed := fun p r hr => by
        dsimp only [R, rLe, inlHom] at hr
        by_cases hrp : r.val < P.card
        · exact ⟨⟨r.val, hrp⟩, Fin.ext rfl⟩
        · rw [dif_neg hrp, dif_pos p.isLt] at hr; exact Bool.noConfusion hr }
  let inrFun : Fin Q.card → Fin R.card := fun q =>
    match h : findPreimage j q with
    | some a => ⟨(i.toHom.toFun a).val, by dsimp only [R, rCard]; omega⟩
    | none => ⟨P.card + idxOf qRest q, by
        have hmem : q ∈ qRest := (hqRest_mem q).mpr h
        have hlt := idxOf_lt hmem
        dsimp only [R, rCard]; omega⟩
  have hinr_some : ∀ q a, findPreimage j q = some a → (inrFun q).val = (i.toHom.toFun a).val := by
    intro q a h; dsimp only [inrFun]; split
    · next a' h' => rw [h] at h'; cases h'; rfl
    · next h' => rw [h] at h'; cases h'
  have hinr_none : ∀ q, findPreimage j q = none → (inrFun q).val = P.card + idxOf qRest q := by
    intro q h; dsimp only [inrFun]; split
    · next a' h' => rw [h] at h'; cases h'
    · rfl
  have hinr_le : ∀ q1 q2 : Fin Q.card, R.le (inrFun q1) (inrFun q2) = Q.le q1 q2 := by
    intro q1 q2
    cases h1 : findPreimage j q1 with
    | some a1 =>
      have hv1 := hinr_some q1 a1 h1
      have hq1 : j.toHom.toFun a1 = q1 := findPreimage_some j h1
      cases h2 : findPreimage j q2 with
      | some a2 =>
        have hv2 := hinr_some q2 a2 h2
        have hq2 : j.toHom.toFun a2 = q2 := findPreimage_some j h2
        dsimp only [R, rLe]
        rw [dif_pos (by omega), dif_pos (by omega)]
        have he1 : (⟨(inrFun q1).val, by omega⟩ : Fin P.card) = i.toHom.toFun a1 := Fin.ext hv1
        have he2 : (⟨(inrFun q2).val, by omega⟩ : Fin P.card) = i.toHom.toFun a2 := Fin.ext hv2
        rw [he1, he2]
        cases hq : Q.le q1 q2
        · cases hp : P.le (i.toHom.toFun a1) (i.toHom.toFun a2)
          · rfl
          · have ha := i.reflects a1 a2 hp
            have hq' := j.toHom.monotone a1 a2 ha
            rw [hq1, hq2, hq] at hq'; exact Bool.noConfusion hq'
        · rw [← hq1, ← hq2] at hq
          exact i.toHom.monotone a1 a2 (j.reflects a1 a2 hq)
      | none =>
        have hv2 := hinr_none q2 h2
        have hmem2 : q2 ∈ qRest := (hqRest_mem q2).mpr h2
        dsimp only [R, rLe]
        rw [dif_pos (by omega), dif_neg (by omega)]
        have he1 : (⟨(inrFun q1).val, by omega⟩ : Fin P.card) = i.toHom.toFun a1 := Fin.ext hv1
        rw [he1, findPreimage_eq_some_of_eq i a1]
        dsimp only
        rw [hq1]
        have hsub : (inrFun q2).val - P.card = idxOf qRest q2 := by omega
        simp only [hsub, getElem_idxOf hmem2]
    | none =>
      have hv1 := hinr_none q1 h1
      have hmem1 : q1 ∈ qRest := (hqRest_mem q1).mpr h1
      cases h2 : findPreimage j q2 with
      | some a2 =>
        have hv2 := hinr_some q2 a2 h2
        have hq2 : j.toHom.toFun a2 = q2 := findPreimage_some j h2
        dsimp only [R, rLe]
        rw [dif_neg (by omega), dif_pos (by omega)]
        cases hq : Q.le q1 q2
        · rfl
        · obtain ⟨a1, ha1⟩ := j.downClosed a2 q1 (hq2.symm ▸ hq)
          exact absurd ha1 (findPreimage_none j h1 a1)
      | none =>
        have hv2 := hinr_none q2 h2
        have hmem2 : q2 ∈ qRest := (hqRest_mem q2).mpr h2
        dsimp only [R, rLe]
        rw [dif_neg (by omega), dif_neg (by omega)]
        have hsub1 : (inrFun q1).val - P.card = idxOf qRest q1 := by omega
        have hsub2 : (inrFun q2).val - P.card = idxOf qRest q2 := by omega
        simp only [hsub1, hsub2, getElem_idxOf hmem1, getElem_idxOf hmem2]
  let inrHom : PosetHom Q R :=
    { toFun := inrFun
      monotone := fun q1 q2 h => by rw [hinr_le]; exact h }
  let inr : DownClosedEmb Q R :=
    { toHom := inrHom
      injective := fun q1 q2 h => by
        dsimp only [inrHom] at h
        have h1 : R.le (inrFun q1) (inrFun q2) = true := by rw [h]; exact R.le_refl _
        have h2 : R.le (inrFun q2) (inrFun q1) = true := by rw [h]; exact R.le_refl _
        rw [hinr_le] at h1 h2
        exact Q.le_antisymm q1 q2 h1 h2
      reflects := fun q1 q2 h => by
        dsimp only [inrHom] at h; rwa [hinr_le] at h
      downClosed := fun q r hr => by
        dsimp only [inrHom] at hr
        by_cases hrp : r.val < P.card
        · cases hq : findPreimage j q with
          | some a =>
            have hv := hinr_some q a hq
            dsimp only [R, rLe] at hr
            rw [dif_pos hrp, dif_pos (by omega)] at hr
            have heq : (⟨(inrFun q).val, by omega⟩ : Fin P.card) = i.toHom.toFun a := Fin.ext hv
            rw [heq] at hr
            obtain ⟨a', ha'⟩ := i.downClosed a ⟨r.val, hrp⟩ hr
            refine ⟨j.toHom.toFun a', ?_⟩
            apply Fin.ext
            dsimp only [inrHom]
            rw [hinr_some (j.toHom.toFun a') a' (findPreimage_eq_some_of_eq j a')]
            exact congrArg Fin.val ha'
          | none =>
            have hv := hinr_none q hq
            dsimp only [R, rLe] at hr
            rw [dif_pos hrp, dif_neg (by omega)] at hr
            cases hfr : findPreimage i ⟨r.val, hrp⟩ with
            | none => rw [hfr] at hr; exact Bool.noConfusion hr
            | some a' =>
              have hr' : i.toHom.toFun a' = ⟨r.val, hrp⟩ := findPreimage_some i hfr
              refine ⟨j.toHom.toFun a', ?_⟩
              apply Fin.ext
              dsimp only [inrHom]
              rw [hinr_some (j.toHom.toFun a') a' (findPreimage_eq_some_of_eq j a')]
              exact congrArg Fin.val hr'
        · let q' := qRest[r.val - P.card]'(by have := r.isLt; dsimp only [R, rCard] at this; omega)
          have hq'_none : findPreimage j q' = none := (hqRest_mem q').mp (List.getElem_mem _)
          refine ⟨q', ?_⟩
          apply Fin.ext
          dsimp only [inrHom]
          rw [hinr_none q' hq'_none]
          dsimp only [q']
          rw [idxOf_getElem hqRest_nodup]
          omega }
  have hcomm : FinPosCat.comp inl.toHom i.toHom = FinPosCat.comp inr.toHom j.toHom := by
    apply posetHom_ext; intro a
    apply Fin.ext
    dsimp only [FinPosCat, inl, inlHom, inr, inrHom]
    exact (hinr_some (j.toHom.toFun a) a (findPreimage_eq_some_of_eq j a)).symm
  refine ⟨R, inl, inr, ⟨hcomm, fun Z u v huv => ?_⟩, ?_⟩
  · -- Universal property of pushout
    let wFun : Fin R.card → Fin Z.card := fun r =>
      if hr : r.val < P.card then
        u.toFun ⟨r.val, hr⟩
      else
        v.toFun (qRest[r.val - P.card]'(by have := r.isLt; dsimp only [R, rCard] at this; omega))
    let w : PosetHom R Z :=
      { toFun := wFun
        monotone := fun x y hxy => by
          dsimp only [wFun, R, rLe] at hxy ⊢
          by_cases hx : x.val < P.card <;> by_cases hy : y.val < P.card
          · rw [dif_pos hx, dif_pos hy] at hxy ⊢
            exact u.monotone _ _ hxy
          · rw [dif_pos hx, dif_neg hy] at hxy ⊢
            cases hfx : findPreimage i ⟨x.val, hx⟩ with
            | none => rw [hfx] at hxy; exact Bool.noConfusion hxy
            | some a =>
              rw [hfx] at hxy
              have hxa : i.toHom.toFun a = ⟨x.val, hx⟩ := findPreimage_some i hfx
              have h1 : u.toFun ⟨x.val, hx⟩ = v.toFun (j.toHom.toFun a) := by
                rw [← hxa]
                exact congrArg (fun (φ : PosetHom A Z) => φ.toFun a) huv
              rw [h1]
              exact v.monotone _ _ hxy
          · rw [dif_neg hx, dif_pos hy] at hxy; exact Bool.noConfusion hxy
          · rw [dif_neg hx, dif_neg hy] at hxy ⊢
            exact v.monotone _ _ hxy }
    have hwl : FinPosCat.comp w inl.toHom = u := by
      apply posetHom_ext; intro p
      dsimp only [FinPosCat, w, wFun, inl, inlHom]
      rw [dif_pos p.isLt]
    have hwr : FinPosCat.comp w inr.toHom = v := by
      apply posetHom_ext; intro q
      dsimp only [FinPosCat, w, wFun, inr, inrHom]
      cases hq : findPreimage j q with
      | some a =>
        have hv := hinr_some q a hq
        rw [dif_pos (by omega)]
        have hqa : j.toHom.toFun a = q := findPreimage_some j hq
        have heq : (⟨(inrFun q).val, by omega⟩ : Fin P.card) = i.toHom.toFun a := Fin.ext hv
        rw [heq, ← hqa]
        exact congrArg (fun (φ : PosetHom A Z) => φ.toFun a) huv
      | none =>
        have hv := hinr_none q hq
        rw [dif_neg (by omega)]
        have hmem : q ∈ qRest := (hqRest_mem q).mpr hq
        have hsub : (inrFun q).val - P.card = idxOf qRest q := by omega
        simp only [hsub, getElem_idxOf hmem]
    refine ⟨w, hwl, hwr, fun w' hwl' hwr' => ?_⟩
    apply posetHom_ext; intro r
    by_cases hr : r.val < P.card
    · have h1 := congrArg (fun (φ : PosetHom P Z) => φ.toFun ⟨r.val, hr⟩) hwl'
      have h2 := congrArg (fun (φ : PosetHom P Z) => φ.toFun ⟨r.val, hr⟩) hwl
      exact h1.trans h2.symm
    · let q := qRest[r.val - P.card]'(by have := r.isLt; dsimp only [R, rCard] at this; omega)
      have hq_none : findPreimage j q = none := (hqRest_mem q).mp (List.getElem_mem _)
      have hinr_q : inr.toHom.toFun q = r := by
        apply Fin.ext
        dsimp only [inr, inrHom]
        rw [hinr_none q hq_none]
        dsimp only [q]
        rw [idxOf_getElem hqRest_nodup]
        omega
      have h1 := congrArg (fun (φ : PosetHom Q Z) => φ.toFun q) hwr'
      have h2 := congrArg (fun (φ : PosetHom Q Z) => φ.toFun q) hwr
      dsimp only [FinPosCat] at h1 h2
      rw [hinr_q] at h1 h2
      exact h1.trans h2.symm
  · -- Separation of P \ A from Q \ A
    intro p q hp hq
    have hfp : findPreimage i p = none := by
      cases h : findPreimage i p with
      | none => rfl
      | some a => exact absurd (findPreimage_some i h) (hp a)
    have hfq : findPreimage j q = none := by
      cases h : findPreimage j q with
      | none => rfl
      | some a => exact absurd (findPreimage_some j h) (hq a)
    have hinrq : (inrFun q).val = P.card + idxOf qRest q := by
      dsimp only [inrFun]
      split
      · next a ha => rw [hfq] at ha; cases ha
      · rfl
    constructor
    · dsimp only [R, rLe, inl, inlHom, inr, inrHom]
      rw [dif_pos p.isLt, dif_neg (by omega), hfp]
    · dsimp only [R, rLe, inl, inlHom, inr, inrHom]
      rw [dif_neg (by omega), dif_pos p.isLt]

/-! ### Part 2b: Counterexample Without Order-Reflection / Downward-Closure -/

private def disc2Poset : FinPos where
  card := 2
  le x y := decide (x = y)
  le_refl _ := decide_eq_true rfl
  le_antisymm _ _ h _ := of_decide_eq_true h
  le_trans _ _ _ h1 h2 := decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2))

private theorem part2b_collapse :
    ∃ (A P Q : FinPos) (i : PosetHom A P) (j : PosetHom A Q),
      (∀ a₁ a₂, i.toFun a₁ = i.toFun a₂ → a₁ = a₂) ∧
      (∀ a₁ a₂, j.toFun a₁ = j.toFun a₂ → a₁ = a₂) ∧
      ∀ (Z : FinPos) (u : PosetHom P Z) (v : PosetHom Q Z),
        FinPosCat.comp u i = FinPosCat.comp v j →
        ∃ p₁ p₂ : Fin P.card, p₁ ≠ p₂ ∧ u.toFun p₁ = u.toFun p₂ := by
  let i : PosetHom disc2Poset (simplexPoset 1) :=
    ⟨fun x => x, fun x y h => by
      dsimp only [disc2Poset] at h
      have heq : x = y := of_decide_eq_true h
      rw [heq]; exact (simplexPoset 1).le_refl _⟩
  let j : PosetHom disc2Poset (simplexPoset 1) :=
    ⟨fun x => ⟨1 - x.val, by have := x.isLt; dsimp only [disc2Poset, simplexPoset] at this ⊢; omega⟩,
     fun x y h => by
      dsimp only [disc2Poset] at h
      have heq : x = y := of_decide_eq_true h
      rw [heq]; exact (simplexPoset 1).le_refl _⟩
  let d0 : Fin 2 := ⟨0, by omega⟩
  let d1 : Fin 2 := ⟨1, by omega⟩
  refine ⟨disc2Poset, simplexPoset 1, simplexPoset 1, i, j,
    fun _ _ h => h,
    fun a1 a2 h => Fin.ext (by
      have h1 := congrArg Fin.val h
      have ha1 := a1.isLt; have ha2 := a2.isLt
      dsimp only [j, disc2Poset] at h1 ha1 ha2; omega),
    fun Z u v huv => ?_⟩
  have h0 : u.toFun d0 = v.toFun d1 :=
    congrArg (fun (φ : PosetHom disc2Poset Z) => φ.toFun d0) huv
  have h1 : u.toFun d1 = v.toFun d0 :=
    congrArg (fun (φ : PosetHom disc2Poset Z) => φ.toFun d1) huv
  have hle1 : Z.le (u.toFun d0) (u.toFun d1) = true :=
    u.monotone d0 d1 (by decide)
  have hle2 : Z.le (u.toFun d1) (u.toFun d0) = true := by
    rw [h0, h1]
    exact v.monotone d0 d1 (by decide)
  exact ⟨d0, d1, fun h => by have := congrArg Fin.val h; dsimp only [d0, d1] at this; omega,
    Z.le_antisymm _ _ hle1 hle2⟩

/-! ### Part 3: Yoneda Lemma & Baas Triad Realization -/

private theorem part3_yoneda (P : FinPos) (F : FinPosPresheaf) :
    ∃ (toVal : FinPosPShHom (yonedaFinPos P) F → F.obj P)
      (ofVal : F.obj P → FinPosPShHom (yonedaFinPos P) F),
      (∀ α, ofVal (toVal α) = α) ∧ (∀ x, toVal (ofVal x) = x) := by
  let toVal : FinPosPShHom (yonedaFinPos P) F → F.obj P := fun α => α.app P (FinPosCat.id P)
  let ofVal : F.obj P → FinPosPShHom (yonedaFinPos P) F := fun x =>
    { app := fun _ f => F.map f x
      nat := fun f g => F.map_comp g f x }
  refine ⟨toVal, ofVal, fun α => ?_, fun x => F.map_id P x⟩
  cases α with
  | mk app nat =>
    dsimp only [toVal, ofVal]
    congr
    funext Q f
    exact (nat f (FinPosCat.id P)).symm

private def baasTriadHyp : BaasHyperstructure where
  card := 4
  level x := if x.val = 3 then 1 else 0
  inc x y := decide (x.val < 3 ∧ y.val = 3)
  inc_level x y h := by
    obtain ⟨hx, hy⟩ := of_decide_eq_true h
    rw [if_neg (by omega), if_pos hy]
    exact Nat.zero_lt_one

private theorem part3_baas_triad :
    ∃ H : BaasHyperstructure, IsIsoObj (C := FinPosCat) (incidencePoset H) baasTriadPoset := by
  have hle : ∀ x y : Fin 4, (incidencePoset baasTriadHyp).le x y = baasTriadPoset.le x y := by
    intro x y
    match x, y with
    | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩ | ⟨0, _⟩, ⟨3, _⟩
    | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩ | ⟨1, _⟩, ⟨3, _⟩
    | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ | ⟨2, _⟩, ⟨3, _⟩
    | ⟨3, _⟩, ⟨0, _⟩ | ⟨3, _⟩, ⟨1, _⟩ | ⟨3, _⟩, ⟨2, _⟩ | ⟨3, _⟩, ⟨3, _⟩ => rfl
  refine ⟨baasTriadHyp,
    ⟨fun x => x, fun x y h => (hle x y).symm.trans h⟩,
    ⟨fun x => x, fun x y h => (hle x y).trans h⟩,
    rfl, rfl⟩

/-! ### Part 4: Strict Generality Over Δ, G, and □ -/

private theorem part4_not_simplex (n : Nat) :
    ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (deltaToFinPos.obj n) := by
  rintro ⟨f, g, hgf, _⟩
  let z0 : Fin 4 := ⟨0, by omega⟩
  let z1 : Fin 4 := ⟨1, by omega⟩
  have htot : (simplexPoset n).le (f.toFun z0) (f.toFun z1) = true ∨
      (simplexPoset n).le (f.toFun z1) (f.toFun z0) = true := by
    dsimp only [simplexPoset]
    by_cases h : (f.toFun z0).val ≤ (f.toFun z1).val
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (decide_eq_true (by omega))
  have hgf0 : g.toFun (f.toFun z0) = z0 :=
    congrArg (fun (φ : PosetHom baasTriadPoset baasTriadPoset) => φ.toFun z0) hgf
  have hgf1 : g.toFun (f.toFun z1) = z1 :=
    congrArg (fun (φ : PosetHom baasTriadPoset baasTriadPoset) => φ.toFun z1) hgf
  rcases htot with h | h
  · have h' := g.monotone _ _ h
    rw [hgf0, hgf1] at h'
    exact Bool.noConfusion h'
  · have h' := g.monotone _ _ h
    rw [hgf0, hgf1] at h'
    exact Bool.noConfusion h'

private theorem part4_not_globe (n : Nat) :
    ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (globeToFinPos.obj n) := by
  rintro ⟨f, g, hgf, _⟩
  have hgf_pt : ∀ x : Fin 4, g.toFun (f.toFun x) = x := fun x =>
    congrArg (fun (φ : PosetHom baasTriadPoset baasTriadPoset) => φ.toFun x) hgf
  have hinj : ∀ x y : Fin 4, f.toFun x = f.toFun y → x = y := fun x y h => by
    have := congrArg g.toFun h; rwa [hgf_pt, hgf_pt] at this
  let z0 : Fin 4 := ⟨0, by omega⟩
  let z1 : Fin 4 := ⟨1, by omega⟩
  let z2 : Fin 4 := ⟨2, by omega⟩
  let a := f.toFun z0
  let b := f.toFun z1
  let c := f.toFun z2
  have hab : a.val ≠ b.val := fun h => by
    have := congrArg Fin.val (hinj z0 z1 (Fin.ext h)); dsimp only [z0, z1] at this; omega
  have hac : a.val ≠ c.val := fun h => by
    have := congrArg Fin.val (hinj z0 z2 (Fin.ext h)); dsimp only [z0, z2] at this; omega
  have hbc : b.val ≠ c.val := fun h => by
    have := congrArg Fin.val (hinj z1 z2 (Fin.ext h)); dsimp only [z1, z2] at this; omega
  have hcomp : ∀ (x y : Fin 4), x.val < 3 → y.val < 3 → x ≠ y →
      (f.toFun x).val / 2 = (f.toFun y).val / 2 := by
    intro x y hx hy hne
    by_cases hlt : (f.toFun x).val / 2 < (f.toFun y).val / 2
    · have h1 : (globePoset n).le (f.toFun x) (f.toFun y) = true := decide_eq_true (Or.inr hlt)
      have h2 := g.monotone _ _ h1
      rw [hgf_pt, hgf_pt] at h2
      have h3 := of_decide_eq_true h2
      rcases h3 with heq | hy3
      · exact absurd (Fin.ext heq) hne
      · omega
    · by_cases hgt : (f.toFun y).val / 2 < (f.toFun x).val / 2
      · have h1 : (globePoset n).le (f.toFun y) (f.toFun x) = true := decide_eq_true (Or.inr hgt)
        have h2 := g.monotone _ _ h1
        rw [hgf_pt, hgf_pt] at h2
        have h3 := of_decide_eq_true h2
        rcases h3 with heq | hx3
        · exact absurd (Fin.ext heq.symm) hne
        · omega
      · omega
  have h1 := hcomp z0 z1 (by dsimp only [z0]; omega) (by dsimp only [z1]; omega)
    (fun h => by have := congrArg Fin.val h; dsimp only [z0, z1] at this; omega)
  have h2 := hcomp z0 z2 (by dsimp only [z0]; omega) (by dsimp only [z2]; omega)
    (fun h => by have := congrArg Fin.val h; dsimp only [z0, z2] at this; omega)
  omega

private theorem part4_not_cube (n : Nat) :
    ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (cubeToFinPos.obj n) := by
  rintro ⟨f, g, hgf, _⟩
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hmin_cube : ∀ y : Fin (2 ^ n), (cubePoset n).le ⟨0, hpos⟩ y = true := by
    intro y
    have h0 : ∀ k m, bitLe k 0 m = true := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro m; dsimp [bitLe]; exact ih (m / 2)
    exact h0 n y.val
  have hmin : ∀ x : Fin 4, baasTriadPoset.le (g.toFun ⟨0, hpos⟩) x = true := by
    intro x
    have h1 := g.monotone ⟨0, hpos⟩ (f.toFun x) (hmin_cube (f.toFun x))
    have hgf_x : g.toFun (f.toFun x) = x :=
      congrArg (fun (φ : PosetHom baasTriadPoset baasTriadPoset) => φ.toFun x) hgf
    rwa [hgf_x] at h1
  let z0 : Fin 4 := ⟨0, by omega⟩
  let z1 : Fin 4 := ⟨1, by omega⟩
  have h0 := of_decide_eq_true (hmin z0)
  have h1 := of_decide_eq_true (hmin z1)
  dsimp only [z0, z1] at h0 h1
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> omega

end OMA.S_mo_244470

theorem OMA.solution : type_of% @OMA.S_mo_244470.main :=
  ⟨⟨⟨fun h => ⟨h, rfl⟩, fun _ _ h => h⟩,
    OMA.S_mo_244470.part1_globe_faithful,
    ⟨fun h => ⟨h, rfl⟩, fun _ _ h => h⟩,
    ⟨fun h => ⟨h, rfl⟩, fun _ _ h => h⟩⟩,
   ⟨OMA.S_mo_244470.part2a_pushout,
    OMA.S_mo_244470.part2b_collapse⟩,
   ⟨OMA.S_mo_244470.part3_yoneda,
    OMA.S_mo_244470.part3_baas_triad⟩,
   ⟨OMA.S_mo_244470.part4_not_simplex,
    OMA.S_mo_244470.part4_not_globe,
    OMA.S_mo_244470.part4_not_cube⟩⟩
