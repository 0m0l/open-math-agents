import OMAStatements.S_mo_455373

open OMA.S_mo_455373

namespace OMA.P_mo_455373

def lastAux {α : Type} (a : α) : List α → α
  | [] => a
  | b :: t => lastAux b t

def pick {α : Type} (x : L α) : α := lastAux x.1 x.2

@[simp] theorem lastAux_map {α β : Type} (f : α → β) (a : α) (t : List α) :
    lastAux (f a) (t.map f) = f (lastAux a t) := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => exact ih b

@[simp] theorem pick_map {α β : Type} (f : α → β) (x : L α) :
    pick (lMap f x) = f (pick x) := lastAux_map f x.1 x.2

theorem lastAux_append {α : Type} (a : α) (s t : List α) :
    lastAux a (s ++ t) = lastAux (lastAux a s) t := by
  induction s generalizing a with
  | nil => rfl
  | cons b s ih => exact ih b

theorem lastAux_flatMap {α : Type} (a : L α) (t : List (L α)) :
    lastAux (pick a) (t.flatMap toList) = pick (lastAux a t) := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih =>
    rw [List.flatMap_cons, lastAux_append]
    exact ih b

@[simp] theorem pick_join {α : Type} (x : L (L α)) :
    pick (lJoin x) = pick (pick x) := by
  change lastAux x.1.1 (x.1.2 ++ x.2.flatMap toList) = pick (lastAux x.1 x.2)
  rw [lastAux_append]
  exact lastAux_flatMap x.1 x.2

def dist {α : Type} (x : L (L α)) : L (L α) :=
  lMap (fun a => (a, x.2.map pick)) x.1

theorem join_map {α β : Type} (f : α → β) (x : L (L α)) :
    lJoin (lMap (lMap f) x) = lMap f (lJoin x) := by
  have h (t : List (L α)) :
      (t.map (lMap f)).flatMap toList = (t.flatMap toList).map f := by
    induction t with
    | nil => rfl
    | cons a t ih => simp [lMap, toList, ih, List.flatMap_cons]
  simp [lJoin, lMap, h]

theorem suffix_map {α β : Type} (f : α → β) (t : List α) :
    suffixes (t.map f) = (suffixes t).map (lMap f) := by
  induction t with
  | nil => rfl
  | cons a t ih => simp [suffixes, lMap, ih]

theorem lMap_comp {α β γ : Type} (f : β → γ) (g : α → β) (x : L α) :
    lMap f (lMap g x) = lMap (fun a => f (g a)) x := by
  simp [lMap, List.map_map, Function.comp_def]

@[simp] theorem dist_pick {α : Type} (y : L (L α)) :
    pick (dist y) = lMap pick y := by
  rw [dist, pick_map]
  rfl

theorem listLaw : ListLaw (@dist) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α β f x
    simp [dist, lMap, List.map_map, Function.comp_def, ← pick_map f]
  · intro α x
    simp [dist, lMap, lPure, List.map_map, Function.comp_def, pick, lastAux]
  · intro α x
    simp [dist, lMap, List.map_map, Function.comp_def]
  · intro α x
    change lMap (fun a => (a, (x.2.map lJoin).map pick)) (lJoin x.1) =
      lJoin (lMap dist (lMap (fun a => (a, x.2.map pick)) x.1))
    rw [lMap_comp]
    simp only [List.map_map, Function.comp_def, pick_join]
    change lMap (fun a => (a, x.2.map (fun a => pick (pick a)))) (lJoin x.1) =
      lJoin (lMap (lMap (fun a => (a, (x.2.map pick).map pick))) x.1)
    simpa only [join_map, List.map_map, Function.comp_def]
  · intro α x
    change lMap lDup (lMap (fun a => (a, x.2.map pick)) x.1) =
      lMap (fun r => (r, ((suffixes x.2).map dist).map pick))
        (dist x)
    rw [show dist x = lMap (fun a => (a, x.2.map pick)) x.1 from rfl]
    rw [lMap_comp, lMap_comp]
    simp only [List.map_map, Function.comp_def, dist_pick, lDup, suffix_map]

theorem setImpossible : ¬ (∃ ξ : (∀ {α : Type}, L (P α) → P (L α)), SetLaw ξ) := by
  rintro ⟨ξ, hn, hu, hc, hm, hd⟩
  have plen {α : Type} (x : L (P α)) (r : L α) (hr : r ∈ (ξ x).1) :
      r.2.length = x.2.length := by
    let f : α → Unit := fun _ => ()
    have hp (a : P α) : pMap f a = pPure () := by
      apply Subtype.ext
      ext u
      cases u
      simp only [pMap, pPure, Set.mem_image, Set.mem_singleton_iff, iff_true]
      obtain ⟨z, hz⟩ := a.2
      exact ⟨z, hz, trivial⟩
    let u : L Unit := ((), x.2.map (fun _ => ()))
    have he : lMap (pMap f) x = lMap pPure u := by
      simp [lMap, hp, u, List.map_map, Function.comp_def]
    have hn' := hn f x
    rw [he, hu] at hn'
    have hh : lMap f r ∈ (pMap (lMap f) (ξ x)).1 := ⟨r, hr, rfl⟩
    rw [hn'] at hh
    have hh' : lMap f r = u := hh
    simpa [lMap, u] using congrArg (fun y : L Unit => y.2.length) hh'
  let allB : P Bool := ⟨Set.univ, ⟨false, Set.mem_univ _⟩⟩
  let x : L (P Bool) := (pPure false, [allB])
  let q : P (L Bool) := ξ x
  let b : P (L Bool) := ξ (allB, [])
  have hq (r : L Bool) (hr : r ∈ q.1) : r.2.length = 1 := plen x r hr
  have hb (r : L Bool) : r ∈ b.1 ↔ r.2 = [] := by
    constructor
    · intro hr
      exact List.length_eq_zero_iff.mp (plen (allB, []) r hr)
    · intro ht
      have hh : r.1 ∈ (pMap Prod.fst b).1 := by
        rw [show pMap Prod.fst b = allB from hc (allB, [])]
        exact Set.mem_univ _
      obtain ⟨v, hv, he⟩ := hh
      have hv' : v.2 = [] := List.length_eq_zero_iff.mp (plen (allB, []) v hv)
      have e : v = r := Prod.ext he (hv'.trans ht.symm)
      rwa [e] at hv
  let F : L Bool → L Bool := fun y => if y.2 = [] then (!y.1, []) else y
  have hfq (r : L Bool) (hr : r ∈ q.1) : F r = r := by
    have hl := hq r hr
    have ht : r.2 ≠ [] := by intro h; simp [h] at hl
    simp [F, ht]
  have hFq : pMap F q = q := by
    apply Subtype.ext
    ext r
    change (∃ v ∈ q.1, F v = r) ↔ r ∈ q.1
    constructor
    · rintro ⟨v, hv, e⟩
      rw [hfq v hv] at e
      exact e ▸ hv
    · intro hr
      exact ⟨r, hr, hfq r hr⟩
  have hFb : pMap F b = b := by
    apply Subtype.ext
    ext r
    change (∃ v ∈ b.1, F v = r) ↔ r ∈ b.1
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [hb]
      simp [F, (hb v).mp hv]
    · intro hr
      have ht := (hb r).mp hr
      refine ⟨(!r.1, []), (hb _).mpr rfl, ?_⟩
      simp [F, ← ht, Prod.eta]
  have hD : pMap lDup q = ξ (q, [b]) := hd x
  have hN := hn F (q, [b])
  have hE : lMap (pMap F) (q, [b]) = (q, [b]) := by simp [lMap, hFq, hFb]
  rw [hE] at hN
  change pMap (lMap F) (ξ (q, [b])) = ξ (q, [b]) at hN
  rw [← hD] at hN
  obtain ⟨r, hr⟩ := q.2
  have hw : lMap F (lDup r) ∈ (pMap (lMap F) (pMap lDup q)).1 :=
    ⟨lDup r, ⟨r, hr, rfl⟩, rfl⟩
  rw [hN] at hw
  obtain ⟨s, hs, eq⟩ := hw
  have es : s = r := by
    have h := congrArg Prod.fst eq
    change s = F r at h
    rw [hfq r hr] at h
    exact h
  subst s
  have hl := hq r hr
  obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (show r.2 ≠ [] from by
    intro h; simp [h] at hl)
  have ht' : t = [] := by
    rw [ht] at hl
    simpa using hl
  have ht'' : r.2 = [a] := by simp [ht, ht']
  have eq' := congrArg Prod.snd eq
  simp [lDup, lMap, ht'', suffixes, F] at eq'

end OMA.P_mo_455373

theorem OMA.solution : type_of% @OMA.S_mo_455373.main := by
  exact ⟨⟨@OMA.P_mo_455373.dist, OMA.P_mo_455373.listLaw⟩, OMA.P_mo_455373.setImpossible⟩
