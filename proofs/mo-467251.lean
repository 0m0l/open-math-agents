import OMAStatements.S_mo_467251
import Mathlib

-- Problem: mo-467251
-- Upstream: https://mathoverflow.net/questions/467251
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_467251 in
def OMA.P467251.isoSymm {C : CatData} {X Y : C.Obj} (a : CatIso C X Y) : CatIso C Y X :=
  ⟨a.inv, a.hom, a.comp_inv, a.inv_comp⟩

open OMA.S_mo_467251 in
def OMA.P467251.isoTrans {C : CatData} {X Y Z : C.Obj} (a : CatIso C X Y) (b : CatIso C Y Z) :
    CatIso C X Z where
  hom := C.comp b.hom a.hom
  inv := C.comp a.inv b.inv
  inv_comp := by
    rw [C.comp_assoc, ← C.comp_assoc b.inv, b.inv_comp, C.id_comp, a.inv_comp]
  comp_inv := by
    rw [C.comp_assoc, ← C.comp_assoc a.hom, a.comp_inv, C.id_comp, b.comp_inv]

open OMA.S_mo_467251 in
def OMA.P467251.isoMap {C D : CatData} (F : FunctorData C D) {X Y : C.Obj} (a : CatIso C X Y) :
    CatIso D (F.obj X) (F.obj Y) where
  hom := F.map a.hom
  inv := F.map a.inv
  inv_comp := by rw [← F.map_comp, a.inv_comp, F.map_id]
  comp_inv := by rw [← F.map_comp, a.comp_inv, F.map_id]

open OMA.S_mo_467251 in
theorem OMA.P467251.ext_alg {CohX CohXbar CohXan CohXbaran : CatData}
    (G : CompactificationGAGA CohX CohXbar CohXan CohXbaran) (E : CohXan.Obj)
    (h : ExtendsToCompactification G.jAn E) : IsAlgebraizable G.anX E := by
  obtain ⟨Eb, ⟨e⟩⟩ := h
  exact ⟨G.jAlg.obj (G.gagaXbar.invFun.obj Eb),
    ⟨OMA.P467251.isoTrans (OMA.P467251.isoSymm (G.commIso.app (G.gagaXbar.invFun.obj Eb)))
      (OMA.P467251.isoTrans (OMA.P467251.isoMap G.jAn (G.gagaXbar.counitIso.app Eb)) e)⟩⟩

open OMA.S_mo_467251 in
theorem OMA.P467251.divide (a : Int) : ∀ (d : Nat) (L : List Int), L.length = d + 2 →
    HasNonzeroLead L → ∃ Q : List Int, Q.length = d + 1 ∧ HasNonzeroLead Q ∧
      ∀ x, evalPoly L x = (x - a) * evalPoly Q x + evalPoly L a := by
  intro d
  induction d with
  | zero =>
    intro L hl hn
    match L, hl, hn with
    | [c, b], _, hn =>
      refine ⟨[b], rfl, hn, fun x => ?_⟩
      simp only [evalPoly]
      grind
  | succ d ih =>
    intro L hl hn
    match L, hl, hn with
    | c :: b :: cs, hl, hn =>
      obtain ⟨Q, hQl, hQn, hQ⟩ := ih (b :: cs) (by simpa using hl) hn
      refine ⟨evalPoly (b :: cs) a :: Q, by simp [hQl], ?_, fun x => ?_⟩
      · match Q, hQl, hQn with
        | q :: qs, _, hQn => exact hQn
      · have h := hQ x
        have e1 : ∀ y, evalPoly (c :: b :: cs) y = c + y * evalPoly (b :: cs) y := fun _ => rfl
        have e2 : evalPoly (evalPoly (b :: cs) a :: Q) x
          = evalPoly (b :: cs) a + x * evalPoly Q x := rfl
        rw [e1, e1, e2, h]
        generalize evalPoly (b :: cs) a = u
        generalize evalPoly Q x = v
        grind

open OMA.S_mo_467251 in
theorem OMA.P467251.roots : ∀ (d : Nat) (L : List Int), L.length = d + 1 → HasNonzeroLead L →
    ∀ S : List Int, S.Nodup → (∀ x ∈ S, evalPoly L x = 0) → S.length ≤ d := by
  intro d
  induction d with
  | zero =>
    intro L hl hn S _ hr
    match L, hl, hn with
    | [c], _, hn =>
      match S, hr with
      | [], _ => simp
      | s :: _, hr =>
        have h := hr s (by simp)
        simp only [evalPoly] at h
        exact absurd (by simpa using h) hn
  | succ d ih =>
    intro L hl hn S hS hr
    match S, hS, hr with
    | [], _, _ => simp
    | a :: T, hS, hr =>
      obtain ⟨Q, hQl, hQn, hQ⟩ := OMA.P467251.divide a d L hl hn
      have ha := hr a (by simp)
      rw [List.nodup_cons] at hS
      have := ih Q hQl hQn T hS.2 (fun x hx => by
        have h1 := hQ x
        rw [hr x (by simp [hx]), ha, Int.add_zero] at h1
        rcases Int.mul_eq_zero.mp h1.symm with h2 | h2
        · have : x = a := by omega
          exact absurd (this ▸ hx) hS.1
        · exact h2)
      simp only [List.length_cons]
      omega

open OMA.S_mo_467251 in
theorem OMA.P467251.slope (n : Nat) : newtonSlope quadVal n = 2 * (n : Int) + 1 := by
  simp only [newtonSlope, quadVal, Int.natCast_add, Int.natCast_one]
  grind

theorem OMA.solution : type_of% @OMA.S_mo_467251.main := by
  refine ⟨fun _ _ _ _ G => ⟨OMA.P467251.ext_alg G,
      fun P h E hE => OMA.P467251.ext_alg G E (h E hE)⟩,
    ⟨fun r hr m => ⟨fun h j => ?_, fun h i j _ => h j⟩, fun _ => -1, ?_, ?_⟩,
    OMA.P467251.roots, ?_, OMA.P467251.slope, ?_, ?_⟩
  · by_cases hj : j.val = 0
    · exact h ⟨1, by omega⟩ j (fun e => by rw [e] at hj; simp at hj)
    · exact h ⟨0, by omega⟩ j (fun e => hj (by rw [e]))
  · intro i j hij
    exact absurd (Subsingleton.elim j i) hij
  · intro h
    have := h 0
    simp at this
  · intro R
    refine ⟨R, fun n hn => ?_⟩
    exact Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  · intro m n h
    rw [OMA.P467251.slope, OMA.P467251.slope]
    omega
  · intro d
    refine ⟨(List.range (d + 1)).map (fun n : Nat => 2 * (n : Int) + 1), by simp, ?_, ?_⟩
    · refine List.Pairwise.map _ ?_ (List.nodup_range (n := d + 1))
      intro a b hab h
      exact hab (by omega)
    · intro s hs
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp hs
      exact ⟨n, OMA.P467251.slope n⟩
