import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2

/-!
A cubic bipartite graph with no cycles of lengths four, six or eight gives
a six-regular square-free point graph. Each edge lies on a triangle.
A simple polygon without a span-two chord lifts to a cycle of twice its
length. Thus the absence of a sixteen-cycle forces an ear in every octagon.

Work in a single connected component of the point graph. On at most 63
points only lengths 16 and 32 can lift to a dyadic cycle of length at least
32. Test these by two paths of eight or sixteen edges. The finite recurrence
keeps the vertex set and the last two points, and disallows triangular turns.
The larger component problem only refers to the ordinary point graph.
Every component has at least 49 points: the 384 four-step paths from a root
end away from it, at most eight per endpoint by the octagon obstruction.

The point-graph and order lemmas adapt the author's bounded cage work.
-/

open Finset Matrix SimpleGraph

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1

/-- The finite path-signature search for components of orders 49 through 63. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 49 ≤ Fintype.card V → Fintype.card V < 64 → (∀ v, G.degree v = 6) →
    (∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b) →
    (∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (∀ a : Fin 8 ↪ V, (∀ i, G.Adj (a i) (a (i+1))) → ∃ i, G.Adj (a i) (a (i+1+1))) →
    let move := fun (U : Finset (Finset V × V × V)) => U.biUnion fun ⟨S,x,y⟩ =>
      ((G.neighborFinset y).filter fun z => z ∉ S ∧ ¬ G.Adj x z).image fun z => (insert z S,y,z)
    ∃ m : ℕ, (m = 8 ∨ m = 16) ∧ ∃ (a b c y x z : V) (S T : Finset V),
      G.Adj a b ∧ G.Adj a c ∧ (S,x,y) ∈ move^[m-1] {({a,b},a,b)} ∧
      (T,z,y) ∈ move^[m-1] {({a,c},a,c)} ∧ S ∩ T ⊆ {a,y} ∧
      ¬ G.Adj c b ∧ ¬ G.Adj x z

/-- The large connected point graph problem with all local octagon obstructions. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → 64 ≤ Fintype.card V → (∀ v, G.degree v = 6) →
    (∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b) →
    (∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z) →
    (∀ a : Fin 8 ↪ V, (∀ i, G.Adj (a i) (a (i+1))) → ∃ i, G.Adj (a i) (a (i+1+1))) →
    ∃ j : ℕ, 4 ≤ j ∧ ∃ a : Fin (2^j) ↪ V, (∀ i, G.Adj (a i) (a (i+1))) ∧
      ∀ i, ¬ G.Adj (a i) (a (i+1+1))

theorem alternating_copy {V : Type*} (G : SimpleGraph V) {n : ℕ} [NeZero n]
    (hn : 2 ≤ n) (p q : Fin n → V) (hp : Function.Injective p) (hq : Function.Injective q)
    (apart : ∀ i j, p i ≠ q j)
    (left : ∀ i, G.Adj (p i) (q i)) (right : ∀ i, G.Adj (q i) (p (i + 1))) :
    cycleGraph (2 * n) ⊑ G := by
  let half (i : Fin (2*n)) : Fin n := ⟨i.val / 2, by omega⟩
  let f (i : Fin (2*n)) := if i.val % 2 = 0 then p (half i) else q (half i)
  have inj : Function.Injective f := by
    intro i j he
    dsimp only [f] at he
    split_ifs at he with h₁ h₂ h₃
    · have h := congrArg Fin.val (hp he)
      dsimp [half] at h
      exact Fin.ext (by omega)
    · exact (apart _ _ he).elim
    · exact (apart _ _ he.symm).elim
    · have h := congrArg Fin.val (hq he)
      dsimp [half] at h
      exact Fin.ext (by omega)
  have addOne {m : ℕ} [NeZero m] (hm : 1 < m) (i : Fin m) :
      (i+1 : Fin m).val = (i.val+1)%m := by
    rw [Fin.val_add]
    have o : (1 : Fin m).val = 1 := Nat.mod_eq_of_lt hm
    rw [o]
  have link (i : Fin (2*n)) : G.Adj (f i) (f (i+1)) := by
    by_cases last : i.val + 1 = 2*n
    · have wrap : (i+1 : Fin (2*n)).val = 0 := by
        rw [addOne (by omega), last, Nat.mod_self]
      have ix : half i + 1 = half (i+1) := by
        apply Fin.ext
        rw [addOne hn]
        simp only [half, wrap]
        rw [show i.val / 2 + 1 = n by omega, Nat.mod_self]
      simpa [f, wrap, show i.val % 2 ≠ 0 by omega, ix] using right (half i)
    · have nxt : (i+1 : Fin (2*n)).val = i.val+1 := by
        rw [addOne (by omega), Nat.mod_eq_of_lt (by omega)]
      by_cases even : i.val % 2 = 0
      · have ix : half (i+1) = half i := Fin.ext (by dsimp [half]; omega)
        simpa [f, even, nxt, show (i.val+1)%2 ≠ 0 by omega, ix] using left (half i)
      · have ix : half i + 1 = half (i+1) := by
          apply Fin.ext
          rw [addOne hn]
          simp only [half, nxt]
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        simpa [f, even, nxt, show (i.val+1)%2 = 0 by omega, ix] using right (half i)
  have turn (i j : Fin (2*n)) (h : (cycleGraph (2*n)).Adj i j) :
      i = j+1 ∨ j = i+1 := by
    have toOne (t : Fin (2*n)) (h : t.val = 1) : t = 1 :=
      Fin.ext (h.trans (Nat.mod_eq_of_lt (by omega : 1 < 2*n)).symm)
    rcases cycleGraph_adj'.mp h with h | h
    · exact Or.inl ((sub_eq_iff_eq_add.mp (toOne _ h)).trans (add_comm _ _))
    · exact Or.inr ((sub_eq_iff_eq_add.mp (toOne _ h)).trans (add_comm _ _))
  refine ⟨⟨⟨f, ?_⟩, inj⟩⟩
  intro i j h
  rcases turn i j h with e | e
  · rw [e]
    exact (link j).symm
  · rw [e]
    exact link i

theorem quadrangle_lifts {V : Type*} (G : SimpleGraph V) (p q : Fin 4 → V)
    (points : Function.Injective p) (apart : ∀ i j, p i ≠ q j)
    (left : ∀ i, G.Adj (p i) (q i)) (right : ∀ i, G.Adj (q i) (p (i+1)))
    (cap : ∀ l, (∀ i, G.Adj (p i) l) → False)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no6 : ¬ cycleGraph 6 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) :
    False := by
  have shift (i : Fin 4) :
      i + 0 = i ∧ (i+1)+1 = i+2 ∧ (i+2)+1 = i+3 ∧ (i+3)+1 = i ∧
        (i+1)+2 = i+3 := by revert i; decide
  have opp (i : Fin 4) : q i ≠ q (i+2) := by
    intro equal
    apply cap (q i)
    intro j
    have choices : ∀ i j : Fin 4, j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+3 := by decide
    rcases choices i j with e | e | e | e <;> rw [e]
    · exact left i
    · exact (right i).symm
    · rw [equal]; exact left _
    · rw [equal, ← (shift i).2.2.1]; exact (right _).symm
  have succNe (i : Fin 4) : q i ≠ q (i+1) := by
    intro same
    let a := p i
    let b := p (i+2)
    let c := p (i+3)
    let u := q i
    let v := q (i+2)
    let w := q (i+3)
    have au : G.Adj a u := left i
    have bu : G.Adj b u := by
      change G.Adj (p (i+2)) (q i)
      rw [same, ← (shift i).2.1]
      exact (right _).symm
    have bv : G.Adj b v := left _
    have cv : G.Adj c v := by
      change G.Adj (p (i+3)) _
      rw [← (shift i).2.2.1]
      exact (right _).symm
    have cw : G.Adj c w := left _
    have aw : G.Adj a w := by
      have h := (right (i+3)).symm
      simpa only [(shift i).2.2.2.1] using h
    have ab : a ≠ b := fun e => (by decide : ∀ i : Fin 4, i ≠ i+2) i (points e)
    have ac : a ≠ c := fun e => (by decide : ∀ i : Fin 4, i ≠ i+3) i (points e)
    have bc : b ≠ c := fun e => (by decide : ∀ i : Fin 4, i+2 ≠ i+3) i (points e)
    have uv : u ≠ v := opp i
    have uw : u ≠ w := by
      have h := opp (i+1)
      simpa only [← same, (shift i).2.2.2.2] using h
    by_cases vw : v = w
    · apply no4
      apply alternating_copy G (n := 2) (by decide) ![a,b] ![u,v]
      · intro j k; fin_cases j <;> fin_cases k <;> simp_all <;> grind
      · intro j k; fin_cases j <;> fin_cases k <;> simp_all <;> grind
      · intro j k; fin_cases j <;> fin_cases k <;> first | exact apart _ _
      · intro j; fin_cases j <;> first | exact au | exact bv
      · intro j; fin_cases j
        · exact bu.symm
        · exact vw ▸ aw.symm
    · apply no6
      apply alternating_copy G (n := 3) (by decide) ![a,b,c] ![u,v,w]
      · intro j k; fin_cases j <;> fin_cases k <;> simp_all <;> grind
      · intro j k; fin_cases j <;> fin_cases k <;> simp_all <;> grind
      · intro j k; fin_cases j <;> fin_cases k <;> first | exact apart _ _
      · intro j; fin_cases j <;> first | exact au | exact bv | exact cw
      · intro j; fin_cases j <;> first | exact bu.symm | exact cv.symm | exact aw.symm
  apply no8
  apply alternating_copy G (n := 4) (by decide) p q points _ apart left right
  intro i j h
  have test : ∀ i j : Fin 4, i=j ∨ j=i+1 ∨ j=i+2 ∨ i=j+1 := by decide
  rcases test i j with e | e | e | e
  · exact e
  · exact (succNe i (e ▸ h)).elim
  · exact (opp i (e ▸ h)).elim
  · exact (succNe j (e ▸ h.symm)).elim

theorem point_graph_constraints {V P L : Type*} [Fintype V] [Fintype P] [Fintype L] [Nonempty P]
    (G : SimpleGraph V) (degreeThree : ∀ z, (G.neighborSet z).ncard = 3) (p : P ↪ V) (l : L ↪ V) (apart : ∀ x z, p x ≠ l z)
    (R : P → L → Bool) (edge : ∀ x z, R x z = true → G.Adj (p x) (l z))
    (rows : ∀ x, (univ.filter (fun z => R x z = true)).card = 3)
    (cols : ∀ z, (univ.filter (fun x => R x z = true)).card = 3)
    (no4 : ¬ cycleGraph 4 ⊑ G) (no6 : ¬ cycleGraph 6 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) :
    ∃ H : SimpleGraph P, (∀ x y, H.Adj x y ↔ x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true) ∧
      (∀ x, (H.neighborSet x).ncard = 6) ∧
      ∀ x y a b, x ≠ y → H.Adj x a → H.Adj y a → H.Adj x b → H.Adj y b → a=b := by
  classical
  let H : SimpleGraph P := {
    Adj := fun x y => x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true
    symm := ⟨fun _ _ ⟨h,z,hx,hy⟩ => ⟨h.symm,z,hy,hx⟩⟩
    loopless := ⟨fun x h => h.1 rfl⟩ }
  have pair (x y : P) (a b : L) (ne : x ≠ y)
      (xa : R x a = true) (ya : R y a = true) (xb : R x b = true) (yb : R y b = true) : a = b := by
    by_contra ab
    apply no4
    apply alternating_copy G (n := 2) (by decide) (p ∘ ![x,y]) (l ∘ ![a,b])
    · apply p.injective.comp
      intro i j eq; fin_cases i <;> fin_cases j <;> first | rfl | (simp at eq; grind)
    · apply l.injective.comp
      intro i j eq; fin_cases i <;> fin_cases j <;> first | rfl | (simp at eq; grind)
    · exact fun i j => apart _ _
    · intro i; fin_cases i <;> first | exact edge _ _ xa | exact edge _ _ yb
    · intro i; fin_cases i <;> first | exact (edge _ _ ya).symm | exact (edge _ _ xb).symm
  have square {x y a b : P} (ne : x ≠ y) (xa : H.Adj x a) (ya : H.Adj y a)
      (xb : H.Adj x b) (yb : H.Adj y b) : a = b := by
    by_contra ab
    obtain ⟨xna,i,xi,ai⟩ := xa
    obtain ⟨yna,j,yj,aj⟩ := ya
    obtain ⟨xnb,k,xk,bk⟩ := xb
    obtain ⟨ynb,m,ym,bm⟩ := yb
    let pp : Fin 4 → P := ![x,a,y,b]
    let ll : Fin 4 → L := ![i,j,m,k]
    have pinj : Function.Injective pp := by
      intro v w eq; fin_cases v <;> fin_cases w <;> first | rfl | (simp [pp] at eq; grind)
    apply quadrangle_lifts G (p ∘ pp) (l ∘ ll) (p.injective.comp pinj)
      (fun _ _ => apart _ _) _ _ _ no4 no6 no8
    · intro v; fin_cases v <;> first | exact edge _ _ xi | exact edge _ _ aj | exact edge _ _ ym | exact edge _ _ bk
    · intro v; fin_cases v <;> first | exact (edge _ _ ai).symm | exact (edge _ _ yj).symm | exact (edge _ _ bm).symm | exact (edge _ _ xk).symm
    · intro z hz
      let f (i : Fin 4) : G.neighborSet z := ⟨p (pp i), (hz i).symm⟩
      have inj : Function.Injective f := fun i j eq =>
        pinj (p.injective (congrArg Subtype.val eq))
      have bad := Nat.card_le_card_of_injective f inj
      change Nat.card (Fin 4) ≤ (G.neighborSet z).ncard at bad
      rw [Nat.card_fin, degreeThree] at bad
      omega
  have deg (x : P) : H.degree x = 6 := by
    let ls := univ.filter (fun z => R x z = true)
    let pts := fun z => (univ.filter (fun a => R a z = true)).erase x
    have covers : H.neighborFinset x = ls.biUnion pts := by
      ext y
      simp only [mem_neighborFinset, mem_biUnion, ls, pts, mem_filter, mem_univ, true_and, mem_erase]
      change (x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true) ↔ _
      grind
    have disj : (ls : Set L).PairwiseDisjoint pts := by
      intro a ha b hb ab
      apply Finset.disjoint_left.mpr
      intro y ya yb
      have ya' := mem_erase.mp ya
      have yb' := mem_erase.mp yb
      exact ab (pair x y a b (Ne.symm ya'.1) (mem_filter.mp ha).2
        (mem_filter.mp ya'.2).2 (mem_filter.mp hb).2 (mem_filter.mp yb'.2).2)
    rw [← card_neighborFinset_eq_degree, covers, card_biUnion disj]
    calc
      _ = ∑ _z ∈ ls, 2 := by
        apply sum_congr rfl
        intro z hz
        dsimp only [pts]
        rw [card_erase_of_mem (show x ∈ univ.filter (fun a => R a z = true) from
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩), cols z]
      _ = 6 := by simp [ls, rows]
  refine ⟨H, fun _ _ => Iff.rfl, fun x => ?_, fun _ _ _ _ => square⟩
  rw [← Set.fintypeCard_eq_ncard, H.card_neighborSet_eq_degree, deg]

theorem incidence_numbering {V : Type} [Fintype V] (G : SimpleGraph V)
    (s : V → Bool) (proper : ∀ {x y}, G.Adj x y → s x ≠ s y)
    (three : ∀ z, (G.neighborSet z).ncard = 3) :
    ∃ n, Fintype.card V = 2 * n ∧ ∃ e : (Fin n ⊕ Fin n) ≃ V, ∃ R : Fin n → Fin n → Bool,
      (∀ x z, R x z = true ↔ G.Adj (e (.inl x)) (e (.inr z))) ∧
      (∀ x, (univ.filter (fun z => R x z = true)).card = 3) ∧
      (∀ z, (univ.filter (fun x => R x z = true)).card = 3) := by
  classical
  let P := {v : V // s v = false}
  let L := {v : V // ¬ s v = false}
  let partition : (P ⊕ L) ≃ V := Equiv.sumCompl (fun v => s v = false)
  have count {W : Type} [Fintype W] (f : W ↪ V) (v : V)
      (covers : ∀ y, G.Adj v y → y ∈ Set.range f) :
      (univ.filter (fun t => G.Adj v (f t))).card = 3 := by
    have e : (univ.filter (fun t => G.Adj v (f t))).map f = G.neighborFinset v := by
      ext y
      simp only [mem_map, mem_filter, mem_univ, true_and, mem_neighborFinset]
      constructor
      · rintro ⟨t, h, rfl⟩
        exact h
      · intro h
        obtain ⟨t, ht⟩ := covers y h
        exact ⟨t, ht.symm ▸ h, ht⟩
    rw [← card_map (f := f), e, card_neighborFinset_eq_degree,
      ← G.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard, three]
  have fromP (x : P) (y : V) (h : G.Adj x.val y) : ¬ s y = false := by
    have ne := proper h
    rw [x.property] at ne
    exact Ne.symm ne
  have fromL (z : L) (y : V) (h : G.Adj z.val y) : s y = false := by
    have ne := proper h
    have hz := z.property
    cases eq : s y <;> cases e : s z.val <;> simp_all
  have row (x : P) : (univ.filter (fun z : L => G.Adj x.val z.val)).card = 3 :=
    count (.subtype _) _ fun y h => ⟨⟨y,fromP x y h⟩,rfl⟩
  have col (z : L) : (univ.filter (fun x : P => G.Adj x.val z.val)).card = 3 := by
    have h := count (Function.Embedding.subtype (fun y => s y = false)) z.val
      (fun y h => ⟨⟨y,fromL z y h⟩,rfl⟩)
    simpa only [Function.Embedding.subtype_apply, G.adj_comm z.val] using h
  have balance := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := (univ : Finset P)) (t := (univ : Finset L)) (fun (x : P) (z : L) => G.Adj x.val z.val)
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow, row, col,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at balance
  have eq : Fintype.card L = Fintype.card P := by omega
  let n := Fintype.card P
  let a : Fin n ≃ P := (Fintype.equivFin P).symm
  let b : Fin n ≃ L := (Fintype.equivFinOfCardEq eq).symm
  let e := (a.sumCongr b).trans partition
  let R (x z : Fin n) := decide (G.Adj (a x).val (b z).val)
  have order := Fintype.card_congr partition
  rw [Fintype.card_sum, eq] at order
  refine ⟨n, by dsimp [n]; omega, e, R, ?_, ?_, ?_⟩
  · intro x z
    exact decide_eq_true_iff
  · intro x
    simp only [R, decide_eq_true_eq]
    exact count (b.toEmbedding.trans (.subtype _)) _ fun y h => by
      let z : L := ⟨y, fromP (a x) y h⟩
      exact ⟨b.symm z, congrArg Subtype.val (b.apply_symm_apply z)⟩
  · intro z
    simp only [R, decide_eq_true_eq]
    have h := count (a.toEmbedding.trans (.subtype (fun v => s v = false))) (b z).val
      (fun y h => by
        let x : P := ⟨y, fromL (b z) y h⟩
        exact ⟨a.symm x, congrArg Subtype.val (a.apply_symm_apply x)⟩)
    convert h using 1
    congr 1
    ext i
    exact (by simp only [mem_filter, mem_univ, true_and]; exact G.adj_comm _ _)

theorem four_points {P L : Type*} [Fintype P] {R : P → L → Bool}
    (cols : ∀ z, (univ.filter (fun x => R x z = true)).card = 3)
    (z : L) (x : Fin 4 → P) (inj : Function.Injective x) (all : ∀ i, R (x i) z = true) : False := by
  classical
  let f (i : Fin 4) : ↥(univ.filter (fun v => R v z = true)) := ⟨x i, by simpa using all i⟩
  have lim := Fintype.card_le_of_injective f (fun i j h => inj (congrArg Subtype.val h))
  rw [Fintype.card_fin, Fintype.card_coe, cols] at lim
  omega

set_option maxHeartbeats 800000 in
theorem ring_labels {P L : Type*} [Fintype P] (K : SimpleGraph P) (R : P → L → Bool)
    (linked : ∀ x y, K.Adj x y ↔ x ≠ y ∧ ∃ z, R x z = true ∧ R y z = true)
    (cols : ∀ z, (univ.filter (fun x => R x z = true)).card = 3)
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (p : Fin n ↪ P)
    (along : ∀ i, K.Adj (p i) (p (i+1)))
    (angle : ∀ i, ¬ K.Adj (p i) (p (i+1+1))) :
    ∃ q : Fin n ↪ L, ∀ i, R (p i) (q i) = true ∧ R (p (i+1)) (q i) = true := by
  classical
  choose q left right using fun i => ((linked _ _).mp (along i)).2
  have two (i : Fin n) : i ≠ i+1+1 := by
    intro h
    have e : (0 : Fin n) = (1+1) := add_left_cancel (a := i) (by simpa [add_assoc] using h)
    have oe : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (show 1 < n by omega)
    have hn2 : (1+1) % n = 2 := Nat.mod_eq_of_lt (by omega)
    have z := congrArg Fin.val e
    rw [Fin.val_zero, Fin.val_add, oe, hn2] at z
    omega
  have nearby (i : Fin n) : q i ≠ q (i+1) := by
    intro e
    apply angle i
    apply (linked _ _).mpr
    exact ⟨fun h => two i (p.injective h), q i, left i, e ▸ right (i+1)⟩
  refine ⟨⟨q, ?_⟩, fun i => ⟨left i,right i⟩⟩
  intro i j h
  by_contra ne
  have dif : i+1 ≠ j := fun e => nearby i (e ▸ h)
  have fid : j+1 ≠ i := fun e => nearby j (e ▸ h.symm)
  have suc (i : Fin n) : i ≠ i+1 := fun e => (along i).ne (congrArg p e)
  let a : Fin 4 → Fin n := ![i,i+1,j,j+1]
  have ai : Function.Injective a := by
    intro v w eq
    have ii := suc i
    have jj := suc j
    have nn : i+1 ≠ j+1 := fun h => ne (add_right_cancel h)
    fin_cases v <;> fin_cases w <;> first | rfl | (exfalso; exact ii eq) | (exfalso; exact jj eq) | (exfalso; exact ne eq) | (exfalso; exact dif eq) | (exfalso; exact fid eq) | (exfalso; exact nn eq) | (exfalso; exact ii eq.symm) | (exfalso; exact jj eq.symm) | (exfalso; exact ne eq.symm) | (exfalso; exact dif eq.symm) | (exfalso; exact fid eq.symm) | (exfalso; exact nn eq.symm)
  apply four_points cols (q i) (p ∘ a) (p.injective.comp ai)
  intro v
  fin_cases v <;> first | exact left i | exact right i | exact h ▸ left j | exact h ▸ right j

theorem third_on_line {P L : Type*} [Fintype P] {R : P → L → Bool}
    (cols : ∀ z, (univ.filter (fun x => R x z = true)).card = 3)
    {a b : P} {z : L} (ne : a ≠ b) (az : R a z = true) (bz : R b z = true) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ R c z = true := by
  classical
  by_contra! fail
  have sub : (univ.filter (fun x => R x z = true)) ⊆ ({a,b} : Finset P) := by
    intro c hc
    have rc := (mem_filter.mp hc).2
    by_contra h
    simp only [mem_insert, mem_singleton, not_or] at h
    exact (fail c h.1 h.2) rc
  have lim := card_le_card sub
  rw [cols, card_pair ne] at lim
  omega

theorem path_states {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) (ab : G.Adj a b) (k : ℕ) (S : Finset V) (x y : V) :
    let move := fun (U : Finset (Finset V × V × V)) => U.biUnion fun ⟨S,x,y⟩ =>
      ((G.neighborFinset y).filter fun z => z ∉ S ∧ ¬ G.Adj x z).image fun z => (insert z S,y,z)
    (S,x,y) ∈ move^[k] {({a,b},a,b)} ↔
    ∃ f : ℕ → V, f 0 = a ∧ f 1 = b ∧ f k = x ∧ f (k+1) = y ∧
      S = (range (k+2)).image f ∧ (∀ i j, i < k+2 → j < k+2 → f i = f j → i = j) ∧
      (∀ i, i < k+1 → G.Adj (f i) (f (i+1))) ∧
      ∀ i, i < k → ¬ G.Adj (f i) (f (i+2)) := by
  dsimp only
  induction k generalizing S x y with
  | zero =>
    simp only [Function.iterate_zero, id_eq, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hs, hx, hy⟩
      subst S; subst x; subst y
      let f (i : ℕ) := if i = 0 then a else b
      refine ⟨f, by simp [f], by simp [f], by simp [f], by simp [f], ?_, ?_, ?_, by omega⟩
      · ext z; simp [range_add_one, f, or_comm]
      · intro i j hi hj h
        have ne := ab.ne
        interval_cases i <;> interval_cases j <;> simp_all [f]
      · intro i hi
        have : i = 0 := by omega
        simpa [f, this] using ab
    · rintro ⟨f,ha,hb,hx,hy,hS,_,_,_⟩
      refine ⟨?_, by grind, by grind⟩
      rw [hS]
      ext z; simp [range_add_one, ha, hb, or_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [ mem_biUnion, Prod.exists, mem_image, mem_filter, mem_neighborFinset,
      Prod.mk.injEq] 
    constructor
    · rintro ⟨T,u,v,prev,z,⟨vz,fresh,skip⟩,sets,rfl,rfl⟩
      obtain ⟨f,ha,hb,hu,hv,hT,inj,along,ang⟩ := (ih T u v).mp prev
      let g (i : ℕ) := if i < k+2 then f i else z
      have old {i : ℕ} (h : i < k+2) : g i = f i := if_pos h
      have last : g (k+2) = z := if_neg (by omega)
      have avoid {i : ℕ} (h : i < k+2) : f i ≠ z := by
        intro eq
        apply fresh
        rw [hT]
        exact mem_image.mpr ⟨i, mem_range.mpr h, eq⟩
      refine ⟨g, (old (by omega)).trans ha, (old (by omega)).trans hb,
        (old (by omega)).trans hv, last, ?_, ?_, ?_, ?_⟩
      · rw [← sets, hT, range_add_one (n := k+2), image_insert, last]
        congr 1
        exact image_congr (fun i hi => (old (mem_range.mp hi)).symm)
      · intro i j hi hj eq
        by_cases l : i < k+2 <;> by_cases r : j < k+2
        · exact inj i j l r ((old l).symm.trans (eq.trans (old r)))
        · have e : j = k+2 := by omega
          exact (avoid l ((old l).symm.trans (eq.trans (e ▸ last)))).elim
        · have e : i = k+2 := by omega
          exact (avoid r ((old r).symm.trans (eq.symm.trans (e ▸ last)))).elim
        · omega
      · intro i hi
        by_cases h : i < k+1
        · simpa only [old (show i < k+2 by omega), old (show i+1<k+2 by omega)] using along i h
        · obtain rfl : i = k+1 := by omega
          simpa only [old (show k+1<k+2 by omega), hv, last] using vz
      · intro i hi
        by_cases h : i < k
        · simpa only [old (show i < k+2 by omega), old (show i+2<k+2 by omega)] using ang i h
        · have ik : i = k := by omega
          subst i
          simpa only [old (show k<k+2 by omega), hu, last] using skip
    · rintro ⟨f,ha,hb,hx,hy,hS,inj,along,ang⟩
      refine ⟨(range (k+2)).image f, f k, f (k+1), (ih _ _ _).mpr
        ⟨f, ha, hb, rfl, rfl, rfl, fun i j hi hj => inj i j (by omega) (by omega),
          fun i hi => along i (by omega), fun i hi => ang i (by omega)⟩,
        f (k+2), ⟨along (k+1) (by omega), ?_, ang k (by omega)⟩, ?_, hx, hy⟩
      · intro h
        obtain ⟨i,hi,eq⟩ := mem_image.mp h
        have lt := mem_range.mp hi
        have := inj i (k+2) (by omega) (by omega) eq
        omega
      · rw [hS, range_add_one (n := k+2), image_insert]



theorem join_arms {V : Type*} (G : SimpleGraph V) (m : ℕ) (hm : 2 ≤ m)
    (f g : ℕ → V) (start : f 0 = g 0) (finish : f m = g m)
    (fi : ∀ i j, i ≤ m → j ≤ m → f i = f j → i=j)
    (gi : ∀ i j, i ≤ m → j ≤ m → g i = g j → i=j)
    (cross : ∀ i j, i ≤ m → j ≤ m → f i = g j → (i=0 ∧ j=0) ∨ (i=m ∧ j=m))
    (fe : ∀ i, i < m → G.Adj (f i) (f (i+1)))
    (ge : ∀ i, i < m → G.Adj (g i) (g (i+1)))
    (fa : ∀ i, i+2 ≤ m → ¬ G.Adj (f i) (f (i+2)))
    (ga : ∀ i, i+2 ≤ m → ¬ G.Adj (g i) (g (i+2)))
    (first : ¬ G.Adj (g 1) (f 1)) (last : ¬ G.Adj (f (m-1)) (g (m-1))) :
    letI : NeZero (2*m) := ⟨by omega⟩
    ∃ p : Fin (2*m) ↪ V, (∀ i, G.Adj (p i) (p (i+1))) ∧
      ∀ i, ¬ G.Adj (p i) (p (i+1+1)) := by
  letI : NeZero (2*m) := ⟨by omega⟩
  let w (i : ℕ) := if i ≤ m then f i else g (2*m-i)
  have left {i : ℕ} (h : i ≤ m) : w i = f i := if_pos h
  have right {i : ℕ} (h : m ≤ i) : w i = g (2*m-i) := by
    rcases h.eq_or_lt with eq | lt
    · subst i
      simpa only [left (le_refl m), show 2*m-m=m by omega] using finish
    · exact if_neg (by omega)
  have periodic : w (2*m) = w 0 := by
    simpa only [right (show m ≤ 2*m by omega), Nat.sub_self, left (Nat.zero_le m)] using start.symm
  have inject (i j : Fin (2*m)) (h : w i = w j) : i=j := by
    apply Fin.ext
    by_cases l : i.val ≤ m <;> by_cases r : j.val ≤ m
    · exact fi _ _ l r ((left l).symm.trans (h.trans (left r)))
    · have eq := (left l).symm.trans (h.trans (right (show m ≤ j.val by omega)))
      rcases cross _ _ l (by omega) eq with a | b <;> omega
    · have eq := (left r).symm.trans (h.symm.trans (right (show m ≤ i.val by omega)))
      rcases cross _ _ r (by omega) eq with a | b <;> omega
    · have eq := (right (show m ≤ i.val by omega)).symm.trans (h.trans (right (show m ≤ j.val by omega)))
      have := gi _ _ (by omega) (by omega) eq
      omega
  have edge {i : ℕ} (hi : i < 2*m) : G.Adj (w i) (w (i+1)) := by
    by_cases h : i < m
    · simpa only [left (show i ≤ m by omega), left (show i+1 ≤ m by omega)] using fe i h
    · rw [right (by omega),right (by omega),show 2*m-i = 2*m-(i+1)+1 by omega]
      exact (ge _ (by omega)).symm
  have angle {i : ℕ} (hi : i+2 ≤ 2*m) : ¬ G.Adj (w i) (w (i+2)) := by
    by_cases l : i+2 ≤ m
    · simpa only [left (show i ≤ m by omega),left l] using fa i l
    by_cases r : m ≤ i
    · rw [right r,right (by omega),show 2*m-i = 2*m-(i+2)+2 by omega,G.adj_comm]
      exact ga _ (by omega)
    · rw [left (by omega),right (by omega),show i=m-1 by omega,show 2*m-(m-1+2)=m-1 by omega]
      exact last
  have next (i : Fin (2*m)) : (i+1 : Fin (2*m)).val =
      if i.val+1 < 2*m then i.val+1 else 0 := by
    rw [Fin.val_add, show (1 : Fin (2*m)).val = 1 from Nat.mod_eq_of_lt (by omega : 1 < 2*m)]
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [show i.val+1=2*m by omega,Nat.mod_self]
  refine ⟨⟨fun i => w i, fun i j h => inject i j h⟩, ?_, ?_⟩
  · intro i
    change G.Adj (w i.val) (w (i+1 : Fin (2*m)).val)
    rw [next]
    split_ifs with h
    · exact edge i.isLt
    · simpa only [show i.val+1=2*m by omega, periodic] using edge i.isLt
  · intro i
    change ¬ G.Adj (w i.val) (w (i+1+1 : Fin (2*m)).val)
    rw [next, next i]
    by_cases hi : i.val+1 < 2*m
    · simp only [if_pos hi]
      split_ifs with h
      · exact angle (by omega)
      · simpa only [show i.val+2=2*m by omega, periodic] using (angle (i := i.val) (by omega))
    · simp only [if_neg hi, Nat.zero_add, if_pos (show 1 < 2*m by omega)]
      rw [right (by omega),left (by omega),show 2*m-i.val=1 by omega]
      exact first

theorem signature_ring {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (hm : 2 ≤ m) [NeZero (2*m)]
    (a b c y x z : V) (S T : Finset V) (ab : G.Adj a b) (ac : G.Adj a c)
    :
    let move := fun (U : Finset (Finset V × V × V)) => U.biUnion fun ⟨S,x,y⟩ =>
      ((G.neighborFinset y).filter fun z => z ∉ S ∧ ¬ G.Adj x z).image fun z => (insert z S,y,z)
    (S,x,y) ∈ move^[m-1] {({a,b},a,b)} →
    (T,z,y) ∈ move^[m-1] {({a,c},a,c)} →
    S ∩ T ⊆ {a,y} → (¬ G.Adj c b) → (¬ G.Adj x z) →
    ∃ p : Fin (2*m) ↪ V, (∀ i, G.Adj (p i) (p (i+1))) ∧
      ∀ i, ¬ G.Adj (p i) (p (i+1+1)) := by
  dsimp only
  intro one two overlap first last
  obtain ⟨f,fa,fb,fx,fy,hS,fi,fe,fg⟩ := (path_states G a b ab (m-1) S x y).mp one
  obtain ⟨g,ga,gc,gz,gy,hT,gi,ge,gg⟩ := (path_states G a c ac (m-1) T z y).mp two
  have endeq : m-1+1=m := by omega
  rw [endeq] at fy gy fe ge
  apply join_arms G m hm f g (fa.trans ga.symm) (fy.trans gy.symm)
    (fun i j hi hj => fi i j (by omega) (by omega))
    (fun i j hi hj => gi i j (by omega) (by omega)) _ fe ge
    (fun i hi => fg i (by omega)) (fun i hi => gg i (by omega))
    (by simpa only [gc,fb] using first) (by simpa only [fx,gz] using last)
  intro i j hi hj h
  have inS : f i ∈ S := hS ▸ mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩
  have inT : f i ∈ T := hT ▸ mem_image.mpr ⟨j, mem_range.mpr (by omega), h.symm⟩
  have hit := overlap (mem_inter.mpr ⟨inS,inT⟩)
  simp only [mem_insert, mem_singleton] at hit
  rcases hit with eq | eq
  · exact Or.inl ⟨fi i 0 (by omega) (by omega) (eq.trans fa.symm),
        gi j 0 (by omega) (by omega) (h.symm.trans (eq.trans ga.symm))⟩
  · exact Or.inr ⟨fi i m (by omega) (by omega) (eq.trans fy.symm),
        gi j m (by omega) (by omega) (h.symm.trans (eq.trans gy.symm))⟩
theorem signature_of_ring {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (hm : 2 ≤ m) [NeZero (2*m)] (p : Fin (2*m) ↪ V)
    (edges : ∀ i, G.Adj (p i) (p (i+1))) (turns : ∀ i, ¬ G.Adj (p i) (p (i+1+1))) :
    let move := fun (U : Finset (Finset V × V × V)) => U.biUnion fun ⟨S,x,y⟩ =>
      ((G.neighborFinset y).filter fun z => z ∉ S ∧ ¬ G.Adj x z).image fun z => (insert z S,y,z)
    ∃ (a b c y x z : V) (S T : Finset V),
      G.Adj a b ∧ G.Adj a c ∧ (S,x,y) ∈ move^[m-1] {({a,b},a,b)} ∧
      (T,z,y) ∈ move^[m-1] {({a,c},a,c)} ∧ S ∩ T ⊆ {a,y} ∧
      ¬ G.Adj c b ∧ ¬ G.Adj x z := by
  dsimp only
  let n := 2*m
  let idx (i : ℕ) : Fin (2*m) := Fin.ofNat (2*m) i
  have inc (i : ℕ) : idx (i+1) = idx i + 1 := by
    apply Fin.ext
    rw [Fin.val_add, show (1 : Fin (2*m)).val = 1 from Nat.mod_eq_of_lt (by omega : 1 < 2*m)]
    change (i+1)%(2*m) = (i%(2*m)+1)%(2*m)
    rw [Nat.mod_add_mod]
  have back (i : ℕ) (hi : i < m) : idx (n-(i+1))+1 = idx (n-i) := by
    rw [← inc,show n-(i+1)+1 = n-i by dsimp [n]; omega]
  let f (i : ℕ) := p (idx i)
  let g (i : ℕ) := p (idx (n-i))
  have h0 : g 0 = f 0 := by
    apply congrArg p; apply Fin.ext; simp [n,idx,Fin.ofNat]
  have hm' : n-m=m := by dsimp [n]; omega
  have fin : g m = f m := by dsimp only [g,f]; rw [hm']
  have fd (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (eq : f i = f j) : i=j := by
    have h := congrArg Fin.val (p.injective eq)
    simpa [idx,Fin.ofNat,Nat.mod_eq_of_lt (by omega : i < 2*m),Nat.mod_eq_of_lt (by omega : j < 2*m)] using h
  have gv {i : ℕ} (hi : i ≤ m) : (idx (n-i)).val = if i=0 then 0 else n-i := by
    by_cases z : i=0
    · subst i; simp [n,idx,Fin.ofNat]
    · simp [idx,Fin.ofNat,z,Nat.mod_eq_of_lt (show n-i<2*m by dsimp [n]; omega)]
  have gd (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) (eq : g i = g j) : i=j := by
    have h := congrArg Fin.val (p.injective eq)
    rw [gv hi,gv hj] at h
    dsimp only [n] at h
    split_ifs at h <;> omega
  have fe (i : ℕ) : G.Adj (f i) (f (i+1)) := by simpa only [f,inc] using edges (idx i)
  have fa (i : ℕ) : ¬ G.Adj (f i) (f (i+2)) := by simpa only [f,show i+2=i+1+1 by omega,inc] using turns (idx i)
  have ge (i : ℕ) (hi : i < m) : G.Adj (g i) (g (i+1)) := by
    simpa only [g,back i hi] using (edges (idx (n-(i+1)))).symm
  have ga (i : ℕ) (hi : i+2 ≤ m) : ¬ G.Adj (g i) (g (i+2)) := by
    intro h
    apply turns (idx (n-(i+2)))
    simpa only [back (i+1) (by omega),back i (by omega)] using (show G.Adj (g (i+2)) (g i) from h.symm)
  let S := (range (m+1)).image f
  let T := (range (m+1)).image g
  have end1 : m-1+1=m := by omega
  have end2 : m-1+2=m+1 := by omega
  have ac : G.Adj (f 0) (g 1) := h0 ▸ ge 0 (by omega)
  refine ⟨f 0, f 1, g 1, f m, f (m-1), g (m-1), S,T,fe 0,ac,
    (path_states G _ _ (fe 0) (m-1) _ _ _).mpr ?_,(path_states G _ _ ac (m-1) _ _ _).mpr ?_,?_,?_,?_⟩
  · rw [end1,end2]
    exact ⟨f,rfl,rfl,rfl,rfl,rfl,fun i j hi hj => fd i j (by omega) (by omega),
      fun i _ => fe i,fun i _ => fa i⟩
  · rw [end1,end2]
    exact ⟨g,h0,rfl,rfl,fin,rfl,fun i j hi hj => gd i j (by omega) (by omega),
      ge,fun i hi => ga i (by omega)⟩
  · intro v hv
    obtain ⟨inS,inT⟩ := mem_inter.mp hv
    obtain ⟨i,ii,eq⟩ := mem_image.mp inS
    obtain ⟨j,jj,eq'⟩ := mem_image.mp inT
    have hi := mem_range.mp ii
    have hj := mem_range.mp jj
    have h := congrArg Fin.val (p.injective (eq.trans eq'.symm))
    have iv : (idx i).val=i := Nat.mod_eq_of_lt (by omega)
    rw [iv,gv (by omega : j ≤ m)] at h
    simp only [mem_insert,mem_singleton]
    split_ifs at h with ej
    · exact Or.inl (eq.symm.trans (congrArg f h))
    · have im : i=m := by dsimp [n] at h; omega
      exact Or.inr (eq.symm.trans (congrArg f im))
  · have prev : idx (n-1)+1=idx 0 := by
      simpa [idx, n, Fin.ofNat] using back 0 (by omega)
    have h := turns (idx (n-1))
    simpa only [g,f,prev,← inc] using h
  · have e : m-1+1+1 = n-(m-1) := by dsimp [n]; omega
    have h := turns (idx (m-1))
    simpa only [g,f,← inc,e] using h


theorem three_local_counts {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : ∀ v, G.degree v = 6)
    (sq : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b)
    (tri : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (x a : V) (h : G.Adj x a) :
    letI := Classical.decEq V
    ((G.neighborFinset x).filter (fun b => b=a ∨ G.Adj a b)).card = 2 ∧
    ((G.neighborFinset a).filter (fun b => b ≠ x ∧ ¬ G.Adj x b)).card = 4 := by
  classical
  obtain ⟨z,xz,az⟩ := tri x a h
  have same {w : V} (xw : G.Adj x w) (aw : G.Adj a w) : w=z := sq x a w z h.ne xw aw xz az
  have two : (G.neighborFinset x).filter (fun b => b=a ∨ G.Adj a b) = {a,z} := by
    ext b
    simp only [mem_filter,mem_neighborFinset,mem_insert,mem_singleton]
    grind
  have four : (G.neighborFinset a).filter (fun b => b ≠ x ∧ ¬ G.Adj x b) =
      ((G.neighborFinset a).erase x).erase z := by
    ext b
    simp only [mem_filter,mem_neighborFinset,mem_erase]
    grind
  have xmem := (G.mem_neighborFinset a x).2 h.symm
  have zmem := mem_erase.mpr ⟨xz.ne.symm,(G.mem_neighborFinset a z).2 az⟩
  rw [two, card_pair az.ne, four, card_erase_of_mem zmem, card_erase_of_mem xmem,
    card_neighborFinset_eq_degree,reg]
  decide

theorem neighbor_class_trans {V : Type*} (G : SimpleGraph V)
    (sq : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b)
    {r a b c : V} (ra : G.Adj r a) (rb : G.Adj r b) (rc : G.Adj r c)
    (ab : a=b ∨ G.Adj a b) (bc : b=c ∨ G.Adj b c) : a=c ∨ G.Adj a c := by
  rcases ab with rfl | ab
  · exact bc
  rcases bc with rfl | bc
  · exact Or.inr ab
  exact Or.inl (sq r b a c rb.ne ra ab.symm rc bc)

theorem separate_prefix {V : Type*} (G : SimpleGraph V)
    (sq : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b)
    {r a b c u v w : V} (ra : G.Adj r a) (ab : G.Adj a b) (bc : G.Adj b c)
    (ru : G.Adj r u) (uv : G.Adj u v) (vw : G.Adj v w)
    (rb : r ≠ b) (rv : r ≠ v) (au : a ≠ u) (gap : ¬ G.Adj a u) :
    a ≠ u ∧ a ≠ v ∧ b ≠ u ∧ b ≠ v ∧ a ≠ w ∧ c ≠ u := by
  refine ⟨au, fun e => gap (e ▸ uv.symm), fun e => gap (e ▸ ab), ?_, ?_, ?_⟩
  · intro e
    exact au (sq r b a u rb ra ab.symm ru (e ▸ uv.symm))
  · intro e
    exact au (sq r v a u rv ra (e ▸ vw) ru uv.symm)
  · intro e
    exact au (sq r b a u rb ra ab.symm ru (e ▸ bc))

theorem octagon_star {V : Type*} (G : SimpleGraph V)
    (sq : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b)
    (oct : ∀ p : Fin 8 ↪ V, (∀ i, G.Adj (p i) (p (i+1))) → ∃ i, G.Adj (p i) (p (i+1+1)))
    {r a b c y u v w : V} (ra : G.Adj r a) (ab : G.Adj a b) (bc : G.Adj b c) (cy : G.Adj c y)
    (ru : G.Adj r u) (uv : G.Adj u v) (vw : G.Adj v w) (wy : G.Adj w y)
    (i₁ : Function.Injective (![r,a,b,c,y] : Fin 5 → V))
    (i₂ : Function.Injective (![r,u,v,w,y] : Fin 5 → V))
    (a₁ : ¬ G.Adj r b) (a₂ : ¬ G.Adj a c) (a₃ : ¬ G.Adj b y)
    (b₁ : ¬ G.Adj r v) (b₂ : ¬ G.Adj u w) (b₃ : ¬ G.Adj v y) :
    (a=u ∨ G.Adj a u) ∨ (c=w ∨ G.Adj c w) := by
  by_contra! h
  obtain ⟨⟨au,gap⟩,cw,gap'⟩ := h
  have distinct (t : Fin 5 → V) (ht : Function.Injective t) (i j : Fin 5) (ne : i ≠ j) :
      t i ≠ t j := fun e => ne (ht e)
  have pref := separate_prefix G sq ra ab bc ru uv vw (distinct _ i₁ 0 2 (by decide))
    (distinct _ i₂ 0 2 (by decide)) au gap
  have suff := separate_prefix G sq cy.symm bc.symm ab.symm wy.symm vw.symm uv.symm
    (distinct _ i₁ 4 2 (by decide)) (distinct _ i₂ 4 2 (by decide)) cw gap'
  obtain ⟨_,av,bu,bv,aw,cu⟩ := pref
  obtain ⟨_,cv,bw,_,_,_⟩ := suff
  let p : Fin 8 → V := [r,a,b,c,y,w,v,u].get
  have pinj : Function.Injective p := by
    have nra : r ≠ a := distinct _ i₁ 0 1 (by decide)
    have nrb : r ≠ b := distinct _ i₁ 0 2 (by decide)
    have nrc : r ≠ c := distinct _ i₁ 0 3 (by decide)
    have nry : r ≠ y := distinct _ i₁ 0 4 (by decide)
    have nab : a ≠ b := distinct _ i₁ 1 2 (by decide)
    have nac : a ≠ c := distinct _ i₁ 1 3 (by decide)
    have nay : a ≠ y := distinct _ i₁ 1 4 (by decide)
    have nbc : b ≠ c := distinct _ i₁ 2 3 (by decide)
    have nby : b ≠ y := distinct _ i₁ 2 4 (by decide)
    have ncy : c ≠ y := distinct _ i₁ 3 4 (by decide)
    have nru : r ≠ u := distinct _ i₂ 0 1 (by decide)
    have nrv : r ≠ v := distinct _ i₂ 0 2 (by decide)
    have nrw : r ≠ w := distinct _ i₂ 0 3 (by decide)
    have nry : r ≠ y := distinct _ i₂ 0 4 (by decide)
    have nuv : u ≠ v := distinct _ i₂ 1 2 (by decide)
    have nuw : u ≠ w := distinct _ i₂ 1 3 (by decide)
    have nuy : u ≠ y := distinct _ i₂ 1 4 (by decide)
    have nvw : v ≠ w := distinct _ i₂ 2 3 (by decide)
    have nvy : v ≠ y := distinct _ i₂ 2 4 (by decide)
    have nwy : w ≠ y := distinct _ i₂ 3 4 (by decide)
    apply List.Nodup.injective_get
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind
  obtain ⟨i,ear⟩ := oct ⟨p,pinj⟩ (by
    intro i
    fin_cases i <;> first | exact ra | exact ab | exact bc | exact cy | exact wy.symm | exact vw.symm | exact uv.symm | exact ru.symm)
  fin_cases i <;> first | exact a₁ ear | exact a₂ ear | exact a₃ ear | exact gap' ear | exact b₃ ear.symm | exact b₂ ear.symm | exact b₁ ear.symm | exact gap ear.symm

theorem simple_four {V : Type*} (G : SimpleGraph V)
    (sq : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b)
    {r a b c y : V} (ra : G.Adj r a) (ab : G.Adj a b) (bc : G.Adj b c) (cy : G.Adj c y)
    (rb : b ≠ r) (ac : c ≠ a) (by' : y ≠ b) (ng : ¬ G.Adj r b) (nh : ¬ G.Adj b y) :
    Function.Injective (![r,a,b,c,y] : Fin 5 → V) := by
  have ry : r ≠ y := by
    rintro rfl
    exact ac (sq r b c a rb.symm cy.symm bc ra ab.symm)
  have rc : r ≠ c := fun e => ng (e ▸ bc.symm)
  have ay : a ≠ y := fun e => nh (e ▸ ab.symm)
  have d1 := ra.ne
  have d2 := ab.ne
  have d3 := bc.ne
  have d4 := cy.ne
  intro i j eq
  fin_cases i <;> fin_cases j <;> first | rfl | (simp at eq; grind)

theorem star_cover {A V : Type*} (U : Finset A) (f g : A → V) (L R : V → V → Prop)
    (ls : ∀ x y, L x y → L y x) (rs : ∀ x y, R x y → R y x)
    (lt : ∀ p ∈ U, ∀ q ∈ U, ∀ t ∈ U, L (f p) (f q) → L (f q) (f t) → L (f p) (f t))
    (rt : ∀ p ∈ U, ∀ q ∈ U, ∀ t ∈ U, R (g p) (g q) → R (g q) (g t) → R (g p) (g t))
    (choices : ∀ p ∈ U, ∀ q ∈ U, L (f p) (f q) ∨ R (g p) (g q)) (hne : U.Nonempty) :
    (∃ p ∈ U, ∀ q ∈ U, L (f p) (f q)) ∨ (∃ p ∈ U, ∀ q ∈ U, R (g p) (g q)) := by
  classical
  obtain ⟨p,hp⟩ := hne
  by_cases all : ∀ q ∈ U, L (f p) (f q)
  · exact Or.inl ⟨p,hp,all⟩
  push_neg at all
  obtain ⟨t,ht,miss⟩ := all
  have pt := (choices p hp t ht).resolve_left miss
  refine Or.inr ⟨p,hp,fun q hq => ?_⟩
  rcases choices p hp q hq with pq | pq
  · have tq : ¬ L (f t) (f q) := fun h => miss (lt p hp q hq t ht pq (ls _ _ h))
    exact rt p hp t ht q hq pt ((choices t ht q hq).resolve_left tq)
  · exact pq

theorem eight_per_star {A V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : ∀ v, G.degree v = 6)
    (sq : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b)
    (tri : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (r y u : V) (ru : G.Adj r u) (U : Finset A) (a b c : A → V)
    (agree : ∀ s ∈ U, ∀ t ∈ U, a s=a t → b s=b t → c s=c t → s=t)
    (walk : ∀ t ∈ U, G.Adj r (a t) ∧ G.Adj (a t) (b t) ∧ G.Adj (b t) (c t) ∧
      G.Adj (c t) y ∧ b t ≠ r ∧ ¬ G.Adj r (b t) ∧ b t ≠ y)
    (star : ∀ t ∈ U, u = a t ∨ G.Adj u (a t)) : U.card ≤ 8 := by
  classical
  let band := (G.neighborFinset r).filter (fun z => z = u ∨ G.Adj u z)
  let next (z : V) := (G.neighborFinset z).filter (fun v => v ≠ r ∧ ¬ G.Adj r v)
  let B := band.sigma fun z => next z
  have size : B.card = 8 := by
    dsimp only [B]
    rw [card_sigma]
    calc
      _ = ∑ _z ∈ band, 4 := by
        apply sum_congr rfl
        intro z hz
        exact (three_local_counts G reg sq tri r z ((G.mem_neighborFinset _ _).mp (mem_filter.mp hz).1)).2
      _ = 8 := by simp [band, (three_local_counts G reg sq tri r u ru).1]
  rw [← size]
  apply card_le_card_of_injOn (fun t => (⟨a t,b t⟩ : Σ _ : V, V))
  · intro t ht
    obtain ⟨ra,ab,bc,cy,br,ng,by'⟩ := walk t ht
    have h := star t ht
    refine mem_sigma.mpr ⟨mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ra, h.imp Eq.symm id⟩,
      mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ab, br, ng⟩⟩
  · intro s hs t ht h
    have ea : a s = a t := congrArg Sigma.fst h
    have eb : b s = b t := congrArg (fun q : (Σ _ : V, V) => q.2) h
    obtain ⟨_,_,bc,cy,_,_,by'⟩ := walk s hs
    obtain ⟨_,_,bc',cy',_,_,_⟩ := walk t ht
    exact agree s hs t ht ea eb (sq (b s) y (c s) (c t) by' bc cy.symm (eb ▸ bc') cy'.symm)

theorem octagon_order {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (reg : ∀ v, G.degree v = 6)
    (sq : ∀ x y a b, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a=b)
    (tri : ∀ x y, G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (oct : ∀ p : Fin 8 ↪ V, (∀ i, G.Adj (p i) (p (i+1))) → ∃ i, G.Adj (p i) (p (i+1+1))) :
    49 ≤ Fintype.card V := by
  classical
  let r := Classical.choice (inferInstance : Nonempty V)
  let next (x a : V) := (G.neighborFinset a).filter (fun b => b ≠ x ∧ ¬ G.Adj x b)
  let Q := Σ _ : V, Σ _ : V, Σ _ : V, V
  let walks : Finset Q := (G.neighborFinset r).sigma fun a =>
    (next r a).sigma fun b => (next a b).sigma fun c => next b c
  let A (q : Q) := q.1
  let B (q : Q) := q.2.1
  let C (q : Q) := q.2.2.1
  let Y (q : Q) := q.2.2.2
  have size {x a : V} (h : G.Adj x a) : (next x a).card = 4 := (three_local_counts G reg sq tri x a h).2
  have adjNext {x a v : V} (h : v ∈ next x a) : G.Adj a v := (G.mem_neighborFinset _ _).mp (mem_filter.mp h).1
  have count : walks.card = 384 := by
    dsimp only [walks]
    rw [card_sigma]
    calc
      _ = ∑ _a ∈ G.neighborFinset r, 64 := by
        apply sum_congr rfl
        intro a ha
        rw [card_sigma]
        calc
          _ = ∑ _b ∈ next r a, 16 := by
            apply sum_congr rfl
            intro b hb
            rw [card_sigma]
            calc
              _ = ∑ _c ∈ next a b, 4 := sum_congr rfl (fun c hc => size (adjNext hc))
              _ = 16 := by simp [size (adjNext hb)]
          _ = 64 := by simp [size ((G.mem_neighborFinset _ _).mp ha)]
      _ = 384 := by simp [reg]
  have record (q : Q) (y : V) (h : q ∈ walks) (dest : Y q = y) :
      G.Adj r (A q) ∧ G.Adj (A q) (B q) ∧ G.Adj (B q) (C q) ∧ G.Adj (C q) y ∧
      B q ≠ r ∧ C q ≠ A q ∧ y ≠ B q ∧ ¬ G.Adj r (B q) ∧ ¬ G.Adj (A q) (C q) ∧
      ¬ G.Adj (B q) y ∧ Function.Injective (![r,A q,B q,C q,y] : Fin 5 → V) := by
    rcases q with ⟨a,b,c,d⟩
    change d=y at dest
    subst d
    obtain ⟨ha,hbc⟩ := mem_sigma.mp h
    obtain ⟨hb,hcy⟩ := mem_sigma.mp hbc
    obtain ⟨hc,hd⟩ := mem_sigma.mp hcy
    have ra : G.Adj r a := (G.mem_neighborFinset _ _).mp ha
    have unpack {p i j : V} (hj : j ∈ next p i) : G.Adj i j ∧ j ≠ p ∧ ¬ G.Adj p j := by
      exact ⟨adjNext hj,(mem_filter.mp hj).2⟩
    obtain ⟨ab,br,ng⟩ := unpack hb
    obtain ⟨bc,ca,nh⟩ := unpack hc
    obtain ⟨cy,yb,ni⟩ := unpack hd
    exact ⟨ra,ab,bc,cy,br,ca,yb,ng,nh,ni,simple_four G sq ra ab bc cy br ca yb ng ni⟩
  have same (p q : Q) (a : A p = A q) (b : B p = B q) (c : C p = C q) (y : Y p = Y q) : p=q := by
    rcases p with ⟨a₁,b₁,c₁,y₁⟩
    rcases q with ⟨a₂,b₂,c₂,y₂⟩
    change a₁=a₂ at a
    change b₁=b₂ at b
    change c₁=c₂ at c
    change y₁=y₂ at y
    grind
  let near (x z : V) := x=z ∨ G.Adj x z
  have ns (x z : V) (h : near x z) : near z x := h.imp Eq.symm Adj.symm
  have fiber (y : V) : (walks.filter (fun q => Y q = y)).card ≤ 8 := by
    let U := walks.filter (fun q => Y q = y)
    change U.card ≤ 8
    rcases U.eq_empty_or_nonempty with empty | some
    · simp [empty]
    have data (q : Q) (h : q ∈ U) := record q y (mem_filter.mp h).1 (mem_filter.mp h).2
    have dy (p q : Q) (hp : p∈U) (hq : q∈U) : Y p = Y q := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    have nt {a b c root : V} (ra : G.Adj root a) (rb : G.Adj root b) (rc : G.Adj root c) :
        near a b → near b c → near a c := neighbor_class_trans G sq ra rb rc
    have alt (p : Q) (hp : p∈U) (q : Q) (hq : q∈U) : near (A p) (A q) ∨ near (C p) (C q) := by
      obtain ⟨ra,ab,bc,cy,_,_,_,ng,nh,ni,i₁⟩ := data p hp
      obtain ⟨ru,uv,vw,wy,_,_,_,og,oh,oi,i₂⟩ := data q hq
      exact octagon_star G sq oct ra ab bc cy ru uv vw wy i₁ i₂ ng nh ni og oh oi
    rcases star_cover U A C near near ns ns
      (fun p hp q hq t ht => nt (data p hp).1 (data q hq).1 (data t ht).1)
      (fun p hp q hq t ht => nt (data p hp).2.2.2.1.symm (data q hq).2.2.2.1.symm (data t ht).2.2.2.1.symm)
      alt some with ⟨u,hu,h⟩ | ⟨u,hu,h⟩
    · apply eight_per_star G reg sq tri r y (A u) (data u hu).1 U A B C
        (fun p hp q hq a b c => same p q a b c (dy p q hp hq)) _ h
      intro t ht
      obtain ⟨ra,ab,bc,cy,br,_,yb,ng,_,_,_⟩ := data t ht
      exact ⟨ra,ab,bc,cy,br,ng,yb.symm⟩
    · apply eight_per_star G reg sq tri y r (C u) (data u hu).2.2.2.1.symm U C B A
        (fun p hp q hq c b a => same p q a b c (dy p q hp hq)) _ h
      intro t ht
      obtain ⟨ra,ab,bc,cy,br,_,yb,_,_,ni,_⟩ := data t ht
      exact ⟨cy.symm,bc.symm,ab.symm,ra.symm,yb.symm,fun h => ni h.symm,br⟩
  have nonroot : (walks : Set Q).MapsTo Y (univ.erase r) := by
    intro q hq
    obtain ⟨_,_,_,_,_,_,_,_,_,_,inj⟩ := record q (Y q) hq rfl
    refine mem_erase.mpr ⟨fun eq => ?_,mem_univ _⟩
    exact (by decide : (4 : Fin 5) ≠ 0) (@inj 4 0 eq)
  have bound := calc
    walks.card = _ := card_eq_sum_card_fiberwise nonroot
    _ ≤ ∑ _y ∈ univ.erase r, 8 := sum_le_sum fun y _ => fiber y
    _ = (Fintype.card V - 1)*8 := by simp
  omega


theorem point_component {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (s : V → Bool) (proper : ∀ {a b}, G.Adj a b → s a ≠ s b)
    (cubic : ∀ x, (G.neighborSet x).ncard = 3) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no6 : ¬ cycleGraph 6 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) (no16 : ¬ cycleGraph 16 ⊑ G) :
    ∃ (P : Type) (_ : Fintype P) (_ : DecidableEq P) (D : SimpleGraph P) (_ : DecidableRel D.Adj),
      D.Connected ∧ 2*Fintype.card P ≤ Fintype.card V ∧ 49 ≤ Fintype.card P ∧
      (∀ x, D.degree x = 6) ∧
      (∀ x y a b, x ≠ y → D.Adj x a → D.Adj y a → D.Adj x b → D.Adj y b → a=b) ∧
      (∀ x y, D.Adj x y → ∃ z, D.Adj x z ∧ D.Adj y z) ∧
      (∀ a : Fin 8 ↪ P, (∀ i, D.Adj (a i) (a (i+1))) → ∃ i, D.Adj (a i) (a (i+1+1))) ∧
      ∀ j : ℕ, 4 ≤ j → ∀ a : Fin (2^j) ↪ P, (∀ i, D.Adj (a i) (a (i+1))) →
        (∀ i, ¬ D.Adj (a i) (a (i+1+1))) → cycleGraph (2*2^j) ⊑ G := by
  classical
  have positive : 0 < Fintype.card V := Fintype.card_pos
  obtain ⟨n, hn, e, R, edge, rows, cols⟩ := incidence_numbering G s proper cubic
  let p := (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin n).trans e.toEmbedding
  let l := (Function.Embedding.inr : Fin n ↪ Fin n ⊕ Fin n).trans e.toEmbedding
  have apart (x z : Fin n) : p x ≠ l z := by
    intro h
    have bad : (Sum.inl x : Fin n ⊕ Fin n) = Sum.inr z := e.injective h
    cases bad
  have inc (x z : Fin n) (h : R x z = true) : G.Adj (p x) (l z) := (edge x z).mp h
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨K,linked,reg,sq⟩ := point_graph_constraints G cubic p l apart R inc rows cols no4 no6 no8
  have liftRing {t : ℕ} [NeZero t] (ht : 3 ≤ t) (a : Fin t ↪ Fin n)
      (edges : ∀ i, K.Adj (a i) (a (i+1))) (turns : ∀ i, ¬ K.Adj (a i) (a (i+1+1))) :
      cycleGraph (2*t) ⊑ G := by
    obtain ⟨b,hit⟩ := ring_labels K R linked cols ht a edges turns
    exact alternating_copy G (by omega) (p ∘ a) (l ∘ b) (p.injective.comp a.injective)
      (l.injective.comp b.injective) (fun _ _ => apart _ _)
      (fun i => inc _ _ (hit i).1) (fun i => (inc _ _ (hit i).2).symm)
  let C := K.connectedComponentMk (Classical.choice (inferInstance : Nonempty (Fin n)))
  let D := C.toSimpleGraph
  letI : Fintype C := Fintype.ofFinite C
  letI : Nonempty C := C.connected_toSimpleGraph.nonempty
  have dreg (x : C) : D.degree x = 6 := by
    let eqv : D.neighborSet x ≃ K.neighborSet x.val := {
      toFun := fun y => ⟨y.val.val, y.property⟩
      invFun := fun y => ⟨⟨y.val,C.mem_supp_of_adj_mem_supp x.property y.property⟩,y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    rw [← D.card_neighborSet_eq_degree, Fintype.card_congr eqv, Set.fintypeCard_eq_ncard, reg]
  have dsq (x y a b : C) (ne : x ≠ y)
      (xa : D.Adj x a) (ya : D.Adj y a) (xb : D.Adj x b) (yb : D.Adj y b) : a=b :=
    Subtype.ext (sq x.val y.val a.val b.val (fun e => ne (Subtype.ext e)) xa ya xb yb)
  have trio (x y : C) (h : D.Adj x y) : ∃ z, D.Adj x z ∧ D.Adj y z := by
    obtain ⟨ne,j,xj,yj⟩ := (linked _ _).mp (show K.Adj x.val y.val from h)
    obtain ⟨z,zx,zy,zj⟩ := third_on_line cols ne xj yj
    have xz := (linked _ _).2 ⟨zx.symm,j,xj,zj⟩
    exact ⟨⟨z,C.mem_supp_of_adj_mem_supp x.property xz⟩, xz, (linked _ _).2 ⟨zy.symm,j,yj,zj⟩⟩
  have oct (a : Fin 8 ↪ C) (edges : ∀ i, D.Adj (a i) (a (i+1))) :
      ∃ i, D.Adj (a i) (a (i+1+1)) := by
    by_contra! h
    exact no16 (liftRing (by decide : 3 ≤ 8) (a.trans (.subtype _)) edges h)
  have lower : 49 ≤ Fintype.card C := octagon_order D dreg dsq trio oct
  have sub := Fintype.card_le_of_injective (fun x : C => x.val) Subtype.val_injective
  rw [Fintype.card_fin] at sub
  refine ⟨C, inferInstance, inferInstance, D, inferInstance, C.connected_toSimpleGraph,
    by omega, lower, dreg, dsq, trio, oct, ?_⟩
  intro j hj a edges turns
  have len : 3 ≤ 2^j := le_trans (by decide : 3 ≤ 2^4) (Nat.pow_le_pow_right (by decide) hj)
  exact liftRing len (a.trans (.subtype _)) edges turns

/-- In the absence of four-, six- and eight-cycles, every nonempty cubic
bipartite graph on at most 97 vertices has a cycle of length sixteen. -/
theorem sixteen_below_98 {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (s : V → Bool) (proper : ∀ {a b}, G.Adj a b → s a ≠ s b)
    (cubic : ∀ x, (G.neighborSet x).ncard = 3) (no4 : ¬ cycleGraph 4 ⊑ G)
    (no6 : ¬ cycleGraph 6 ⊑ G) (no8 : ¬ cycleGraph 8 ⊑ G) (small : Fintype.card V < 98) :
    cycleGraph 16 ⊑ G := by
  by_contra no16
  obtain ⟨P, fin, _, _, _, _, upper, lower, _⟩ := point_component G s proper cubic no4 no6 no8 no16
  omega

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2.H2 := by
  classical
  intro small large V _ _ G s proper cubic no4 no6 no8 order no16
  obtain ⟨C,fin,deq,D,dec,conn,_,lower,dreg,dsq,trio,oct,liftRing⟩ :=
    point_component G s proper cubic no4 no6 no8 no16
  have solved : ∃ j : ℕ, 4 ≤ j ∧ ∃ a : Fin (2^j) ↪ C,
      (∀ i, D.Adj (a i) (a (i+1))) ∧ ∀ i, ¬ D.Adj (a i) (a (i+1+1)) := by
    by_cases upper : Fintype.card C < 64
    · obtain ⟨m,hm,a,b,c,y,x,z,S,T,ab,ac,u,v,ov,hfirst,hlast⟩ :=
        small C D conn lower upper dreg dsq trio oct
      rcases hm with rfl | rfl
      · exact ⟨4,by decide, signature_ring D 8 (by decide) a b c y x z S T ab ac u v ov hfirst hlast⟩
      · exact ⟨5,by decide, signature_ring D 16 (by decide) a b c y x z S T ab ac u v ov hfirst hlast⟩
    · exact large C D conn (by omega) dreg dsq trio oct
  obtain ⟨j,hj,a,edges,turns⟩ := solved
  have len : 3 ≤ 2^j := le_trans (by decide : 3 ≤ 2^4) (Nat.pow_le_pow_right (by decide) hj)
  have cycle := liftRing j hj a edges turns
  obtain ⟨v,w,hw,hl⟩ := (cycleGraph_isContained_iff (show 2 < 2*2^j by omega)).mp cycle
  exact ⟨j+1,v,w,by omega,hw,by rw [hl,pow_succ,Nat.mul_comm]⟩

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H2_R1
