import OMAStatements.S_mo_330784
import Mathlib

open SimpleGraph Set
open scoped BigOperators

namespace OMA.P_mo_330784

variable {V C : Type}

private abbrev Coloring (V C : Type) := Sym2 V → Option C

private def Proper (c : Coloring V C) : Prop :=
  ∀ ⦃x y z q⦄, c s(x, y) = some q → c s(x, z) = some q → y = z

private def Missing (c : Coloring V C) (x : V) (q : C) : Prop :=
  ∀ y, c s(x, y) ≠ some q

private def Fits (G : SimpleGraph V) (c : Coloring V C) : Prop :=
  ∀ x y, (c s(x, y)).isSome ↔ G.Adj x y

private theorem pair_eq_of_mem {e : Sym2 V} {x : V} (h : x ∈ e) :
    ∃ y, e = s(x, y) := by
  exact Sym2.mem_iff_exists.mp h

private theorem replace_preserves [DecidableEq (Sym2 V)] {c : Coloring V C} (hc : Proper c) {x y : V}
    {q : Option C} (hm : ∀ a, q = some a → Missing c x a ∧ Missing c y a) :
    Proper (Function.update c s(x, y) q) := by
  classical
  intro u v w a hv hw
  by_cases he : s(u, v) = s(x, y)
  · by_cases hf : s(u, w) = s(x, y)
    · exact Sym2.congr_right.mp (he.trans hf.symm)
    · simp only [he, Function.update_self] at hv
      rw [Function.update_of_ne hf] at hw
      rcases (Sym2.eq_iff.mp he) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ((hm a hv).1 w hw).elim
      · exact ((hm a hv).2 w hw).elim
  · by_cases hf : s(u, w) = s(x, y)
    · rw [Function.update_of_ne he] at hv
      simp only [hf, Function.update_self] at hw
      rcases (Sym2.eq_iff.mp hf) with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ((hm a hw).1 v hv).elim
      · exact ((hm a hw).2 v hv).elim
    · rw [Function.update_of_ne he] at hv
      rw [Function.update_of_ne hf] at hw
      exact hc hv hw

-- The two colors form paths and even cycles. Counting degrees in a connected
-- component shows that at most two of its vertices can miss one of the colors.
set_option maxHeartbeats 1000000 in
private theorem no_three_low_degrees [Fintype V] (A : SimpleGraph V) [DecidableRel A.Adj]
    (hdeg : ∀ w, A.degree w ≤ 2) {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (dx : A.degree x ≤ 1) (dy : A.degree y ≤ 1) (dz : A.degree z ≤ 1)
    (hy : A.Reachable x y) (hz : A.Reachable x z) : False := by
  classical
  let K := A.connectedComponentMk x
  have memK (w : V) (hw : A.Reachable x w) : w ∈ K.supp :=
    (ConnectedComponent.mem_supp_iff _ _).mpr (ConnectedComponent.eq.mpr hw.symm)
  let a : K := ⟨x, memK x (Reachable.rfl)⟩
  let b : K := ⟨y, memK y hy⟩
  let d : K := ⟨z, memK z hz⟩
  let B := K.toSimpleGraph
  have degree_eq (i : K) : B.degree i = A.degree i.val := by
    rw [← card_neighborSet_eq_degree B i, ← card_neighborSet_eq_degree A i.val]
    exact Fintype.card_congr
      { toFun := fun j => ⟨j.val.val, j.property⟩
        invFun := fun j => ⟨⟨j.val, K.mem_supp_of_adj_mem_supp i.property j.property⟩, j.property⟩
        left_inv := fun j => Subtype.ext (Subtype.ext rfl)
        right_inv := fun j => Subtype.ext rfl }
  have hcard : Fintype.card K ≤ B.edgeFinset.card + 1 := by
    simpa only [Nat.card_eq_fintype_card, edgeFinset_card] using
      K.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  let T : Finset K := {a, b, d}
  have hab : a ≠ b := fun h => hxy (congrArg Subtype.val h)
  have had : a ≠ d := fun h => hxz (congrArg Subtype.val h)
  have hbd : b ≠ d := fun h => hyz (congrArg Subtype.val h)
  have hT : T.card = 3 := by simp [T, hab, had, hbd]
  have bound (i : K) : B.degree i ≤ 1 + (if i ∈ T then 0 else 1) := by
    rw [degree_eq]
    split_ifs with hi
    · simp only [T, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact dx
      · exact dy
      · exact dz
    · exact hdeg _
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [B.sum_degrees_eq_twice_card_edges, Finset.sum_add_distrib] at hsum
  have hs : (∑ i : K, if i ∈ T then 0 else 1) = Fintype.card K - 3 := by
    calc
      _ = ∑ i ∈ (Finset.univ \ T), (1 : ℕ) := by
        rw [← Finset.filter_notMem_eq_sdiff, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ T <;> simp [hi]
      _ = _ := by simp [Finset.card_univ_sdiff, hT]
  simp only [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul, Nat.mul_one, hs] at hsum
  change 2 * B.edgeFinset.card ≤ Fintype.card K + (Fintype.card K - 3) at hsum
  have ht : 3 ≤ Fintype.card K := by rw [← hT]; exact Finset.card_le_univ _
  omega

private def twoColors (c : Coloring V C) (a b : C) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (c s(x,y) = some a ∨ c s(x,y) = some b)
  symm := ⟨fun x y h => ⟨h.1.symm, by simpa only [← Sym2.eq_swap (a := x) (b := y)] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem twoColors_degree [Fintype V] {c : Coloring V C} (hc : Proper c) (a b : C)
    (x : V) [DecidableRel (twoColors c a b).Adj] : (twoColors c a b).degree x ≤ 2 := by
  classical
  let f (i : (twoColors c a b).neighborSet x) : Bool := if c s(x,i.val) = some a then true else false
  have hf : Function.Injective f := by
    intro y z h
    apply Subtype.ext
    have hy := y.property.2
    have hz := z.property.2
    by_cases hya : c s(x,y.val) = some a <;> by_cases hza : c s(x,z.val) = some a
    · exact hc hya hza
    · simp [f, hya, hza] at h
    · simp [f, hya, hza] at h
    · exact hc (hy.resolve_left hya) (hz.resolve_left hza)
  simpa only [card_neighborSet_eq_degree, Fintype.card_bool] using
    Fintype.card_le_of_injective f hf

private theorem twoColors_degree_missing [Fintype V] {c : Coloring V C} (hc : Proper c)
    {a b : C} {x : V} (hm : Missing c x a) [DecidableRel (twoColors c a b).Adj] :
    (twoColors c a b).degree x ≤ 1 := by
  have h (y z : (twoColors c a b).neighborSet x) : y = z := Subtype.ext
    (hc (y.property.2.resolve_left (hm _)) (z.property.2.resolve_left (hm _)))
  simpa only [card_neighborSet_eq_degree] using
    (Fintype.card_le_one_iff_subsingleton.mpr ⟨h⟩ :
      Fintype.card ((twoColors c a b).neighborSet x) ≤ 1)

private theorem twoColors_degree_missing_right [Fintype V] {c : Coloring V C} (hc : Proper c)
    {a b : C} {x : V} (hm : Missing c x b) [DecidableRel (twoColors c a b).Adj] :
    (twoColors c a b).degree x ≤ 1 := by
  have h (y z : (twoColors c a b).neighborSet x) : y = z := Subtype.ext
    (hc (y.property.2.resolve_right (hm _)) (z.property.2.resolve_right (hm _)))
  simpa only [card_neighborSet_eq_degree] using
    (Fintype.card_le_one_iff_subsingleton.mpr ⟨h⟩ :
      Fintype.card ((twoColors c a b).neighborSet x) ≤ 1)

private theorem switch_colors [DecidableEq C] {c : Coloring V C} (hc : Proper c) (a b : C) (v : V) :
    ∃ d : Coloring V C, Proper d ∧
      (∀ x y, (d s(x,y)).isSome = (c s(x,y)).isSome) ∧
      (∀ x y, ¬ (twoColors c a b).Reachable v x → d s(x,y) = c s(x,y)) ∧
      (∀ x, (twoColors c a b).Reachable v x → ∀ q, Missing d x q ↔
          Missing c x (Equiv.swap a b q)) := by
  classical
  let R := (twoColors c a b).Reachable v
  let p := Equiv.swap a b
  let d : Coloring V C := Sym2.lift
    ⟨fun x y => if R x ∧ R y then (c s(x,y)).map p else c s(x,y), by
      intro x y
      dsimp only
      rw [Sym2.eq_swap (a := x) (b := y)]
      by_cases hx : R x <;> by_cases hy : R y <;> simp [hx, hy]⟩
  have at_vertex (x y : V) : d s(x,y) = if R x then (c s(x,y)).map p else c s(x,y) := by
    change (if R x ∧ R y then (c s(x,y)).map p else c s(x,y)) = _
    by_cases hx : R x
    · by_cases hy : R y
      · simp [hx, hy]
      · simp only [hx, hy, and_false, if_false, if_true]
        cases he : c s(x,y) with
        | none => rfl
        | some q =>
          have hn : x ≠ y := fun e => hy (e ▸ hx)
          have hqa : q ≠ a := fun e => hy (hx.trans (Adj.reachable ⟨hn, Or.inl (e ▸ he)⟩))
          have hqb : q ≠ b := fun e => hy (hx.trans (Adj.reachable ⟨hn, Or.inr (e ▸ he)⟩))
          simp [p, Equiv.swap_apply_of_ne_of_ne hqa hqb]
    · simp [hx]
  have color (x y : V) (q : C) (hx : R x) : d s(x,y) = some q ↔ c s(x,y) = some (p q) := by
    rw [at_vertex, if_pos hx]
    cases c s(x,y) <;> simp [p, Equiv.swap_apply_eq_iff]
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · intro x y z q hy hz
    by_cases hx : R x
    · exact hc ((color x y q hx).mp hy) ((color x z q hx).mp hz)
    · rw [at_vertex, if_neg hx] at hy hz
      exact hc hy hz
  · intro x y
    rw [at_vertex]
    split <;> simp
  · intro x y hx
    rw [at_vertex, if_neg hx]
  · intro x hx q
    exact forall_congr' (fun y => not_congr (color x y q hx))

private def Step (c : Coloring V C) (x y z : V) : Prop :=
  ∃ q, c s(x,z) = some q ∧ Missing c y q

private inductive Fan (r : V → V → Prop) (u : V) : V → List V → Prop
  | start : Fan r u u [u]
  | extend {y z L} : Fan r u y L → r y z → z ∉ L → Fan r u z (z :: L)

private theorem Fan.mem {r : V → V → Prop} {u y : V} {L : List V} (h : Fan r u y L) :
    y ∈ L := by cases h <;> simp

private theorem Fan.findEarlier {r : V → V → Prop} {u y z : V} {L : List V}
    (h : Fan r u y L) (hz : z ∈ L) : ∃ L', Fan r u z L' := by
  induction h with
  | start =>
    have he : z = u := by simpa using hz
    subst z
    exact ⟨_, Fan.start⟩
  | @extend y w L h hs hn ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨_, h.extend hs hn⟩
    · exact ih hz

private theorem Fan.exists_of_reachable {r : V → V → Prop} {u z : V}
    (h : Relation.ReflTransGen r u z) : ∃ L, Fan r u z L := by
  classical
  induction h with
  | refl => exact ⟨_, Fan.start⟩
  | @tail y z _ hs ih =>
    obtain ⟨L, hL⟩ := ih
    by_cases hz : z ∈ L
    · exact hL.findEarlier hz
    · exact ⟨_, hL.extend hs hz⟩

private theorem move_color {c : Coloring V C} (hc : Proper c) {x y z : V} (hyz : y ≠ z)
    {q : C} (hz : c s(x,z) = some q) (hy0 : c s(x,y) = none) (hy : Missing c y q) :
    ∃ d : Coloring V C, Proper d ∧ d s(x,y) = some q ∧ d s(x,z) = none ∧
      (∀ e, e ≠ s(x,y) → e ≠ s(x,z) → d e = c e) ∧
      ∀ p, Missing d x p ↔ Missing c x p := by
  classical
  let c' := Function.update c s(x,z) none
  let d := Function.update c' s(x,y) (some q)
  have hne : s(x,y) ≠ s(x,z) := fun h => hyz (Sym2.congr_right.mp h)
  have hcx : Missing c' x q := by
    intro w hw
    by_cases h : w = z
    · subst w
      simp [c'] at hw
    · have he : s(x,w) ≠ s(x,z) := fun h' => h (Sym2.congr_right.mp h')
      rw [show c' s(x,w) = c s(x,w) by simp [c', he]] at hw
      exact h (hc hw hz)
  have hcy : Missing c' y q := by
    intro w hw
    by_cases he : s(y,w) = s(x,z)
    · simp [c', he] at hw
    · exact hy w (by simpa [c', he] using hw)
  have hc' : Proper c' := replace_preserves (x := x) (y := z) (q := none) hc (by
    intro a h
    contradiction)
  have hproper : Proper d := replace_preserves (x := x) (y := y) (q := some q) hc' (by
    intro a h
    have he := Option.some.inj h
    subst a
    exact ⟨hcx, hcy⟩)
  have hdY : d s(x,y) = some q := by simp [d]
  have hdZ : d s(x,z) = none := by simp [d, c', hne.symm]
  have unchanged (e : Sym2 V) (h1 : e ≠ s(x,y)) (h2 : e ≠ s(x,z)) : d e = c e := by
    simp [d, c', h1, h2]
  refine ⟨d, hproper, hdY, hdZ, unchanged, ?_⟩
  intro p
  by_cases hp : p = q
  · subst p
    exact ⟨fun h => (h y hdY).elim, fun h => (h z hz).elim⟩
  · constructor <;> intro hm w hw
    · by_cases hyw : w = y
      · subst w
        rw [hy0] at hw
        contradiction
      · by_cases hzw : w = z
        · subst w
          exact hp (Option.some.inj (hw.symm.trans hz))
        · exact hm w ((unchanged _ (fun h => hyw (Sym2.congr_right.mp h))
            (fun h => hzw (Sym2.congr_right.mp h))).trans hw)
    · by_cases hyw : w = y
      · subst w
        exact hp (Option.some.inj (hw.symm.trans hdY))
      · by_cases hzw : w = z
        · subst w
          rw [hdZ] at hw
          contradiction
        · exact hm w ((unchanged _ (fun h => hyw (Sym2.congr_right.mp h))
            (fun h => hzw (Sym2.congr_right.mp h))).symm.trans hw)

private theorem rotate_fan {c : Coloring V C} {x u z : V} {L : List V}
    (hF : Fan (Step c x) u z L) (hc : Proper c) (hu : x ≠ u)
    (hloop : c s(x,x) = none) (h0 : c s(x,u) = none) :
    ∃ d : Coloring V C, Proper d ∧ d s(x,z) = none ∧
      (∀ e, (∀ t ∈ L, e ≠ s(x,t)) → d e = c e) ∧
      (∀ p, Missing d x p ↔ Missing c x p) ∧
      ∀ e, (d e).isSome ↔ e ≠ s(x,z) ∧ ((c e).isSome ∨ e = s(x,u)) := by
  classical
  induction hF with
  | start =>
    refine ⟨c, hc, h0, fun _ _ => rfl, fun _ => Iff.rfl, ?_⟩
    intro e
    by_cases h : e = s(x,u) <;> simp_all
  | @extend y z L hF hs hn ih =>
    obtain ⟨d, hd, hdy, hsame, hmiss, hsome⟩ := ih
    obtain ⟨q, hq, hqy⟩ := hs
    have hzy : z ≠ y := fun h => hn (h.symm ▸ hF.mem)
    have hdz : d s(x,z) = some q := by
      rw [hsame]
      · exact hq
      · intro t ht he
        have e : z = t := Sym2.congr_right.mp he
        exact hn (by simpa only [e] using ht)
    have hyx : y ≠ x := by
      cases hF with
      | start => exact hu.symm
      | @extend w y T h' hs' hn' =>
        obtain ⟨p, hp, _⟩ := hs'
        exact fun he => by simp [he, hloop] at hp
    have hmissing : Missing d y q := by
      intro w hw
      by_cases h : w = x
      · subst w
        rw [Sym2.eq_swap, hdy] at hw
        contradiction
      · have he (t : V) (_ : t ∈ L) : s(y,w) ≠ s(x,t) := by
          intro he
          rcases Sym2.eq_iff.mp he with ⟨h', _⟩ | ⟨_, h'⟩
          · exact hyx h'
          · exact h h'
        exact hqy w ((hsame _ he).symm.trans hw)
    obtain ⟨d', hd', hd'y, hd'z, hd'same, hd'miss⟩ :=
      move_color hd hzy.symm hdz hdy hmissing
    refine ⟨d', hd', hd'z, ?_, fun p => (hd'miss p).trans (hmiss p), ?_⟩
    · intro e he
      rw [hd'same _ (he _ (List.mem_cons_of_mem _ hF.mem)) (he _ List.mem_cons_self)]
      exact hsame _ fun t ht => he t (List.mem_cons_of_mem _ ht)
    · intro e
      have heyz : s(x,y) ≠ s(x,z) := fun h => hzy.symm (Sym2.congr_right.mp h)
      by_cases hy : e = s(x,y)
      · subst e
        have hbase : (c s(x,y)).isSome ∨ s(x,y) = s(x,u) := by
          cases hF with
          | start => exact Or.inr rfl
          | @extend w y T h' hs' hn' =>
            obtain ⟨p, hp, _⟩ := hs'
            exact Or.inl (by simp [hp])
        rw [hd'y]
        exact ⟨fun _ => ⟨heyz, hbase⟩, fun _ => rfl⟩
      · by_cases hz : e = s(x,z)
        · simp [hz, hd'z]
        · rw [hd'same _ hy hz, hsome]
          simp [hy, hz]

private theorem fill_fan {G : SimpleGraph V} {c : Coloring V C} {x u z : V}
    (hr : Relation.ReflTransGen (Step c x) u z) (hc : Proper c)
    (hu : G.Adj x u) (hf : Fits (G.deleteEdges {s(x,u)}) c) {a : C}
    (hxa : Missing c x a) (hza : Missing c z a) :
    ∃ d : Coloring V C, Proper d ∧ Fits G d := by
  classical
  obtain ⟨L, hL⟩ := Fan.exists_of_reachable hr
  have none_of_not_adj (y w : V) (h : ¬ (G.deleteEdges {s(x,u)}).Adj y w) : c s(y,w) = none := by
    cases he : c s(y,w) with
    | none => rfl
    | some q => exact (h ((hf _ _).mp (by simp [he]))).elim
  have hloop := none_of_not_adj x x (by simp)
  have h0 := none_of_not_adj x u (by simp)
  obtain ⟨d, hd, hdz, hsame, hxm, hsome⟩ := rotate_fan hL hc hu.ne hloop h0
  have hxz : G.Adj x z := by
    cases hL with
    | start => exact hu
    | @extend y z L hF hs hn =>
      obtain ⟨q, hq, _⟩ := hs
      exact ((hf x z).mp (by simp [hq])).1
  have hzm : Missing d z a := by
    intro w hw
    by_cases h : w = x
    · subst w
      rw [Sym2.eq_swap, hdz] at hw
      contradiction
    · have he (t : V) (_ : t ∈ L) : s(z,w) ≠ s(x,t) := by
        intro he
        rcases Sym2.eq_iff.mp he with ⟨h', _⟩ | ⟨_, h'⟩
        · exact hxz.ne' h'
        · exact h h'
      exact hza w ((hsame _ he).symm.trans hw)
  let result := Function.update d s(x,z) (some a)
  refine ⟨result, replace_preserves (x := x) (y := z) (q := some a) hd ?_, ?_⟩
  · intro q h
    have he := Option.some.inj h
    subst q
    exact ⟨(hxm _).mpr hxa, hzm⟩
  · intro y w
    by_cases hz : s(y,w) = s(x,z)
    · have he : G.Adj y w := by
        rw [← mem_edgeSet, hz]; exact hxz
      simp [result, hz, he]
    · rw [show result s(y,w) = d s(y,w) by simp [result, hz], hsome]
      by_cases hy : s(y,w) = s(x,u)
      · have he : G.Adj y w := by rw [← mem_edgeSet, hy]; exact hu
        exact ⟨fun _ => he, fun _ => ⟨hz, Or.inr hy⟩⟩
      · simpa [hz, hy] using hf y w

private theorem extend_coloring [Fintype V] {G : SimpleGraph V} {c : Coloring V C}
    {x u : V} (hu : G.Adj x u) (hc : Proper c) (hf : Fits (G.deleteEdges {s(x,u)}) c)
    {a : C} (ha : Missing c x a) (hm : ∀ y, G.Adj x y → ∃ q, Missing c y q) :
    ∃ d : Coloring V C, Proper d ∧ Fits G d := by
  classical
  by_contra hbad
  let R := {y | Relation.ReflTransGen (Step c x) u y}
  have hreach_adj (w : V) (hw : Relation.ReflTransGen (Step c x) u w) : G.Adj x w := by
    cases hw with
    | refl => exact hu
    | tail _ hs =>
      obtain ⟨q, hq, _⟩ := hs
      exact (deleteEdges_adj.mp ((hf _ _).mp (by simp [hq]))).1
  have hR (y : R) : G.Adj x y.val := hreach_adj _ y.property
  choose miss hmiss using fun y : R => hm y (hR y)
  have used (y : R) : ∃ z, c s(x,z) = some (miss y) := by
    by_contra! h
    exact hbad (fill_fan y.property hc hu hf h (hmiss y))
  choose next hnext using used
  let f (y : R) : R := ⟨next y, y.property.tail ⟨miss y, hnext y, hmiss y⟩⟩
  have hne (y : R) : next y ≠ u := by
    intro he
    have hz := (hf x (next y)).mp (by simp [hnext y])
    simp [he] at hz
  have hni : ¬ Function.Injective f := by
    intro hi
    obtain ⟨y, hy⟩ := Finite.surjective_of_injective hi (⟨u, Relation.ReflTransGen.refl⟩ : R)
    exact hne y (congrArg Subtype.val hy)
  unfold Function.Injective at hni
  push_neg at hni
  obtain ⟨y, z, he, hyz⟩ := hni
  let b := miss y
  have hnext_eq : next y = next z := congrArg Subtype.val he
  have hb : miss z = b := Option.some.inj ((hnext z).symm.trans (hnext_eq ▸ hnext y))
  have hy : Missing c y.val b := hmiss y
  have hz : Missing c z.val b := hb ▸ hmiss z
  let A := twoColors c a b
  letI : DecidableRel A.Adj := Classical.decRel A.Adj
  have hsep : ¬ A.Reachable x y.val ∨ ¬ A.Reachable x z.val := by
    by_contra! hh
    exact no_three_low_degrees A (fun w => twoColors_degree hc a b w) (hR y).ne (hR z).ne
      (fun h => hyz (Subtype.ext h)) (twoColors_degree_missing hc ha)
      (twoColors_degree_missing_right hc hy) (twoColors_degree_missing_right hc hz) hh.1 hh.2
  obtain ⟨v, hv, hvb⟩ : ∃ v : R, ¬ A.Reachable x v.val ∧ Missing c v.val b := by
    rcases hsep with h | h
    · exact ⟨y, h, hy⟩
    · exact ⟨z, h, hz⟩
  obtain ⟨d, hd, hsome, hs, hswap⟩ := switch_colors hc a b v.val
  have hx : ¬ A.Reachable v.val x := fun h => hv h.symm
  have hda : Missing d x a := fun w h => ha w ((hs x w hx).symm.trans h)
  have hdf : Fits (G.deleteEdges {s(x,u)}) d := fun w t => by rw [hsome]; exact hf w t
  have changed (w : V) (hw : A.Reachable v.val w) : Missing d w a ↔ Missing c w b := by
    simpa only [Equiv.swap_apply_left] using hswap w hw a
  have transfer (w : V) (hw : Relation.ReflTransGen (Step c x) u w) :
      Relation.ReflTransGen (Step d x) u w ∨
        ∃ t, Relation.ReflTransGen (Step d x) u t ∧ Missing d t a := by
    induction hw with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail w t _ hstep ih =>
      rcases ih with hreach | hsuccess
      · obtain ⟨q, hq, hmq⟩ := hstep
        have hdq := (hs x t hx).trans hq
        by_cases hw : A.Reachable v.val w
        · by_cases hqb : q = b
          · subst q
            exact Or.inr ⟨w, hreach, (changed w hw).mpr hmq⟩
          · have hqa : q ≠ a := fun he => ha t (he ▸ hq)
            have hdm : Missing d w q := (hswap w hw q).mpr
              (by rwa [Equiv.swap_apply_of_ne_of_ne hqa hqb])
            exact Or.inl (hreach.tail ⟨q, hdq, hdm⟩)
        · have hdm : Missing d w q := fun j hj => hmq j ((hs w j hw).symm.trans hj)
          exact Or.inl (hreach.tail ⟨q, hdq, hdm⟩)
      · exact Or.inr hsuccess
  rcases transfer v.val v.property with h | ⟨w, hw, hwm⟩
  · exact hbad (fill_fan h hd hu hdf hda ((changed v.val Reachable.rfl).mpr hvb))
  · exact hbad (fill_fan hw hd hu hdf hda hwm)

open scoped Classical

private theorem missing_of_degree_lt [Fintype V] [Fintype C] {G : SimpleGraph V}
    [DecidableRel G.Adj] {c : Coloring V C} (hf : Fits G c) (x : V) (hlt : G.degree x < Fintype.card C) :
    ∃ q, Missing c x q := by
  classical
  by_contra! h
  have choices (q : C) : ∃ y : G.neighborSet x, c s(x,y.val) = some q := by
    obtain ⟨y, hy⟩ : ∃ y, c s(x,y) = some q := by
      simpa only [Missing, not_forall, not_not] using h q
    exact ⟨⟨y, (hf _ _).mp (by simp [hy])⟩, hy⟩
  choose f hf' using choices
  have injective : Function.Injective f := by
    intro a b he
    exact Option.some.inj ((hf' a).symm.trans (by rw [he]; exact hf' b))
  exact hlt.not_ge (by simpa only [card_neighborSet_eq_degree] using
    Fintype.card_le_of_injective f injective)

private theorem degree_lt_of_lost_neighbor [Fintype V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hle : H ≤ G)
    {x y : V} (hG : G.Adj x y) (hH : ¬ H.Adj x y) : H.degree x < G.degree x := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro w hw
    exact (mem_neighborFinset _ _ _).mpr (hle ((mem_neighborFinset _ _ _).mp hw))
  · intro he
    apply hH
    apply (mem_neighborFinset _ _ _).mp
    rw [he]
    exact (mem_neighborFinset _ _ _).mpr hG

-- An edge can be inserted at a vertex all of whose neighbors have spare colors.
private theorem color_low_neighbors [Fintype V] (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x ≤ k)
    (hnear : ∀ x y, G.Adj x y → G.degree x < k ∨ G.degree y < k) :
    ∃ c : Coloring V (Fin k), Proper c ∧ Fits G c := by
  classical
  by_cases hempty : G.edgeFinset = ∅
  · refine ⟨fun _ => none, (by simp [Proper]), ?_⟩
    intro x y
    have hn : ¬ G.Adj x y := fun h => by
      have he : s(x,y) ∈ G.edgeFinset := mem_edgeFinset.mpr h
      simp [hempty] at he
    simp [hn]
  · obtain ⟨x, u, hu, hlt⟩ : ∃ x u, G.Adj x u ∧ ∀ y, G.Adj x y → G.degree y < k := by
      by_cases hfull : ∃ x, G.degree x = k ∧ (G.neighborFinset x).Nonempty
      · obtain ⟨x, hx, u, hu⟩ := hfull
        exact ⟨x, u, (mem_neighborFinset _ _ _).mp hu, fun y hy =>
          (hnear x y hy).resolve_left (by simp [hx])⟩
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        induction e using Sym2.ind with
        | h x u =>
          have hu : G.Adj x u := mem_edgeFinset.mp he
          exact ⟨x, u, hu, fun y hy => lt_of_le_of_ne (hdeg y)
            (fun h => hfull ⟨y, h, x, (mem_neighborFinset _ _ _).mpr hy.symm⟩)⟩
    let H := G.deleteEdges {s(x,u)}
    have hle : H ≤ G := G.deleteEdges_le _
    have hd (y : V) : H.degree y ≤ G.degree y := degree_le_of_le hle
    have hlt' (y : V) (hy : G.Adj x y) : H.degree y < k := (hd y).trans_lt (hlt y hy)
    have hxd : H.degree x < k :=
      (degree_lt_of_lost_neighbor hle hu (by simp [H])).trans_le (hdeg x)
    obtain ⟨c, hc, hf⟩ := color_low_neighbors k H (fun y => (hd y).trans (hdeg y))
      (fun y z hy => (hnear y z (hle hy)).imp ((hd y).trans_lt) ((hd z).trans_lt))
    obtain ⟨a, ha⟩ := missing_of_degree_lt hf x (by simpa using hxd)
    have hm (y : V) (hy : G.Adj x y) : ∃ q, Missing c y q :=
      missing_of_degree_lt hf y (by simpa using hlt' y hy)
    exact extend_coloring hu hc hf ha hm
termination_by G.edgeFinset.card
decreasing_by
  apply Finset.card_lt_card
  apply edgeFinset_strict_mono
  exact lt_of_le_not_ge hle (fun h => (show ¬ H.Adj x u by simp [H]) (h hu))

-- Extend the prescribed set by disjoint edges until every remaining edge meets
-- one of the selected edges. Deleting the selected edges lowers the degree at
-- each covered vertex, so maximum-degree vertices in the remainder are independent.
private theorem color_prescribed [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set G.edgeSet) : ∃ col : G.edgeSet → Fin (G.maxDegree + 1),
      (∀ e f : G.edgeSet, G.lineGraph.Adj e f → ¬ (e ∈ S ∧ f ∈ S) → col e ≠ col f) ∧
      ∀ e ∈ S, ∀ f ∈ S, col e = col f := by
  classical
  let Good (T : Finset G.edgeSet) : Prop :=
    (∀ e ∈ S, e ∈ T) ∧
    ∀ e ∈ T, ∀ f ∈ T, G.lineGraph.Adj e f → e ∈ S ∧ f ∈ S
  have hGood : Good S.toFinset := by
    exact ⟨fun e he => Set.mem_toFinset.mpr he,
      fun e he f hf _ => ⟨Set.mem_toFinset.mp he, Set.mem_toFinset.mp hf⟩⟩
  obtain ⟨T, hT⟩ := (Set.toFinite {T | Good T}).exists_maximal ⟨S.toFinset, hGood⟩
  change Maximal Good T at hT
  have covers (e : G.edgeSet) : e ∈ T ∨ ∃ f ∈ T, G.lineGraph.Adj e f := by
    by_contra! h
    have good_insert : Good (insert e T) := by
      refine ⟨fun g hg => Finset.mem_insert_of_mem (hT.1.1 g hg), ?_⟩
      intro p hp q hq hadj
      rcases Finset.mem_insert.mp hp with pe | hp
      · subst p
        rcases Finset.mem_insert.mp hq with qe | hq
        · subst q
          exact (G.lineGraph.irrefl hadj).elim
        · exact (h.2 q hq hadj).elim
      · rcases Finset.mem_insert.mp hq with qe | hq
        · subst q
          exact (h.2 p hp hadj.symm).elim
        · exact hT.1.2 p hp q hq hadj
    exact h.1 (hT.2 good_insert (Finset.subset_insert _ _) (Finset.mem_insert_self _ _))
  let F : Set (Sym2 V) := Subtype.val '' (T : Set G.edgeSet)
  let H := G.deleteEdges F
  have hle : H ≤ G := G.deleteEdges_le _
  have drop {x : V} {f : G.edgeSet} (hf : f ∈ T) (hx : x ∈ (f : Sym2 V)) :
      H.degree x < G.maxDegree := by
    obtain ⟨y, hy⟩ := pair_eq_of_mem hx
    have hg : G.Adj x y := by
      rw [← mem_edgeSet]
      rw [← hy]
      exact f.property
    have hn : ¬ H.Adj x y := by
      intro h
      exact (deleteEdges_adj.mp h).2 ⟨f, hf, hy⟩
    exact (degree_lt_of_lost_neighbor hle hg hn).trans_le (G.degree_le_maxDegree x)
  have neighbor (x y : V) (hxy : H.Adj x y) : H.degree x < G.maxDegree ∨ H.degree y < G.maxDegree := by
    let e : G.edgeSet := ⟨s(x,y), hle hxy⟩
    rcases covers e with he | ⟨f, hf, hadj⟩
    · exact ((deleteEdges_adj.mp hxy).2 ⟨e, he, rfl⟩).elim
    · obtain ⟨_, z, hz, hzf⟩ := lineGraph_adj_iff_exists.mp hadj
      change z ∈ s(x,y) at hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl
      · exact Or.inl (drop hf hzf)
      · exact Or.inr (drop hf hzf)
  obtain ⟨c, hc, hFits⟩ := color_low_neighbors G.maxDegree H
    (fun x => (degree_le_of_le hle).trans (G.degree_le_maxDegree x)) neighbor
  let col (e : G.edgeSet) : Fin (G.maxDegree + 1) :=
    if e ∈ T then Fin.last _ else (c e.val).elim (Fin.last _) Fin.castSucc
  have colT (e) (he : e ∈ T) : col e = Fin.last _ := if_pos he
  have colH (e : G.edgeSet) (he : e ∉ T) : ∃ q, c e.val = some q ∧ col e = q.castSucc := by
    have hh : (e : Sym2 V) ∈ H.edgeSet := by
      change (e : Sym2 V) ∈ (G.deleteEdges F).edgeSet
      rw [edgeSet_deleteEdges]
      refine ⟨e.property, ?_⟩
      rintro ⟨f, hf, hfe⟩
      exact he (Subtype.ext hfe ▸ hf)
    have rep : ∃ x y, e.val = s(x,y) := Sym2.inductionOn e.val (fun x y => ⟨x, y, rfl⟩)
    obtain ⟨x, y, hxy⟩ := rep
    have hs : (c e.val).isSome := by
      rw [hxy]
      apply (hFits x y).mpr
      rw [← mem_edgeSet]
      rwa [← hxy]
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨q, hq, by simp [col, he, hq]⟩
  refine ⟨col, ?_, fun e he f hf => (colT e (hT.1.1 e he)).trans (colT f (hT.1.1 f hf)).symm⟩
  intro e f hadj hS same
  by_cases he : e ∈ T <;> by_cases hf : f ∈ T
  · exact hS (hT.1.2 e he f hf hadj)
  · obtain ⟨q, _, hq⟩ := colH f hf
    rw [colT e he, hq] at same
    exact Fin.castSucc_ne_last q same.symm
  · obtain ⟨q, _, hq⟩ := colH e he
    rw [hq, colT f hf] at same
    exact Fin.castSucc_ne_last q same
  · obtain ⟨p, hp, hp'⟩ := colH e he
    obtain ⟨q, hq, hq'⟩ := colH f hf
    have hcolor : p = q := Fin.castSucc_injective _ (hp'.symm.trans (same.trans hq'))
    subst q
    obtain ⟨hne, x, hxe, hxf⟩ := lineGraph_adj_iff_exists.mp hadj
    obtain ⟨y, hy⟩ := pair_eq_of_mem hxe
    obtain ⟨z, hz⟩ := pair_eq_of_mem hxf
    rw [hy] at hp
    rw [hz] at hq
    have heq : y = z := hc hp hq
    subst z
    exact hne (Subtype.ext (hy.trans hz.symm))

end OMA.P_mo_330784

open OMA.P_mo_330784

theorem OMA.solution : type_of% @OMA.S_mo_330784.main := by
  constructor
  · intro V _ _ G _ k hk _ _ a b _ _ _
    subst k
    exact color_prescribed G {a, b}
  · intro V _ _ G _ k hk _ _ a b c _ _ _ _ _ _
    subst k
    exact color_prescribed G {a, b, c}
