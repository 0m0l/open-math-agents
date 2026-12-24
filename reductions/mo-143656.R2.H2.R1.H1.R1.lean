import OMAReductions.R_mo_143656_R2_H2_R1

/-!
Reducing the linear case to five colors

Parent reduction by @Eloitor. Reduction of mo-143656.R2.H2.R1.H1 by @dywsy21.

We work with the reflexive relation of agreeing in at least one coordinate.
All neighborhoods exclude the vertex itself. Write S for the original
obstruction and x for the marked vertex.

First, a vertex outside a fiber sees at most two members, and the contact
edges between different sides at x are matchings. An adjacent pair has
at most four common neighbors. The external paths therefore exclude a
singleton class in every six-coloring after one deletion. Transferring
the missing vertex to a member of a two-element class forces the exterior
members of such classes to form a clique. The stronger independent-triple
argument and the fiber sizes at x give the lower bound of fifteen on S.

Choose a largest color class A over all colorings of S without x that
leave at most five neighbors of x outside A. This forces A to dominate.
If it only had two members, x would have degree seven. The two members
would give a dominating pair. At least two other colors allow switching a
member of that pair. Counting common neighbors forces the same member to
move in both switches, contradicting the matching between two sides at x.

Removing A lowers every remaining degree. A smallest obstruction T to
five colors in the remainder contains x and all five remaining neighbors
of x. It is at least three vertices smaller than S. A triangle has at most
one completion to a four-clique. Using this with a simultaneous recoloring
at two adjacent deleted vertices excludes singleton classes at deletions
of degree at most seven, and at every deletion up to order eleven. Applying
the pair count again now gives at least twelve vertices in T.

The two remaining five-color questions concern maximum degree at most
seven and maximum degree eight. In the latter case we retain maximality
of A and the unique exterior neighbor of every degree-eight vertex of T.
-/

namespace OMA.R_mo_143656_R2_H2_R1_H1_R1

open Finset

section Geometry

variable {V : Type} [DecidableEq V] {S : Finset V} {L : Fin 3 → V → V}
    {E : V → V → Prop}
    (edge : ∀ v w, E v w ↔ ∃ i, L i v = L i w)
    (cap : ∀ h y, (S.filter (fun v => L h v = L h y)).card ≤ 4)
    (lin : ∀ v ∈ S, ∀ w ∈ S, ∀ h l, h ≠ l →
      L h v = L h w → L l v = L l w → v = w)

lemma linear_of_inter
    (small : ∀ v ∈ S, ∀ h l, h ≠ l →
      (S.filter (fun w => L h w = L h v) ∩ S.filter (fun w => L l w = L l v)).card ≤ 1) :
    ∀ v ∈ S, ∀ w ∈ S, ∀ h l, h ≠ l → L h v = L h w → L l v = L l w → v = w := by
  intro v hv w hw h l ne he le
  exact card_le_one.mp (small v hv h l ne) v
    (mem_inter.mpr ⟨mem_filter.mpr ⟨hv, rfl⟩, mem_filter.mpr ⟨hv, rfl⟩⟩) w
    (mem_inter.mpr ⟨mem_filter.mpr ⟨hw, he.symm⟩, mem_filter.mpr ⟨hw, le.symm⟩⟩)

omit [DecidableEq V] in
include edge lin in
/-- Two distinct vertices on one side of a neighborhood cannot both join
the same vertex on another side. -/
lemma cross_matching {x u v w : V} {i j : Fin 3}
    (hv : v ∈ S) (hw : w ∈ S) (ij : i ≠ j)
    (ui : L i u = L i x) (uj : L j u ≠ L j x)
    (vi : L i v ≠ L i x) (vj : L j v = L j x)
    (wi : L i w ≠ L i x) (wj : L j w = L j x)
    (ev : E u v) (ew : E u w) : v = w := by
  obtain ⟨h, eh⟩ := (edge _ _).mp ev
  obtain ⟨l, el⟩ := (edge _ _).mp ew
  have hi : h ≠ i := by rintro rfl; exact vi (eh.symm.trans ui)
  have hj : h ≠ j := by rintro rfl; exact uj (eh.trans vj)
  have li : l ≠ i := by rintro rfl; exact wi (el.symm.trans ui)
  have lj : l ≠ j := by rintro rfl; exact uj (el.trans wj)
  have hl : h = l := by omega
  subst l
  exact lin v hv w hw h j hj (eh.symm.trans el) (vj.trans wj.symm)

/-- If each admissible layer accounts for at most one member, count
members by assigning to each of them a witnessing layer. -/
lemma count_layers (C : Finset V) (I : Finset (Fin 3)) (P : V → Fin 3 → Prop)
    (cover : ∀ v ∈ C, ∃ i ∈ I, P v i)
    (unique : ∀ v ∈ C, ∀ w ∈ C, ∀ i ∈ I, P v i → P w i → v = w) :
    C.card ≤ I.card := by
  classical
  let f i := C.filter (fun v => P v i)
  have incl : C ⊆ I.biUnion f := by
    intro v hv
    obtain ⟨i, hi, h⟩ := cover v hv
    exact mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hv, h⟩⟩
  calc
    C.card ≤ _ := card_le_card incl
    _ ≤ ∑ i ∈ I, (f i).card := card_biUnion_le
    _ ≤ ∑ _i ∈ I, 1 := sum_le_sum fun i hi => card_le_one.mpr fun v hv w hw =>
      unique v (mem_filter.mp hv).1 w (mem_filter.mp hw).1 i hi
        (mem_filter.mp hv).2 (mem_filter.mp hw).2
    _ = I.card := by simp

include edge lin in
/-- A vertex outside a fiber can see only two of its members. -/
lemma off_fiber (C : Finset V) (sub : C ⊆ S) {i : Fin 3} {x u : V}
    (onRow : ∀ v ∈ C, L i v = L i x)
    (offRow : L i u ≠ L i x) (touch : ∀ v ∈ C, E u v) :
    C.card ≤ 2 := by
  have h : C.card ≤ (univ.erase i).card := by
    refine count_layers C _ (fun v j => L j u = L j v) ?_ ?_
    · intro v hv
      obtain ⟨j, ej⟩ := (edge _ _).mp (touch v hv)
      have ji : j ≠ i := by rintro rfl; exact offRow (ej.trans (onRow v hv))
      exact ⟨j, mem_erase.mpr ⟨ji, mem_univ _⟩, ej⟩
    · intro v hv w hw j hj ev ew
      exact lin v (sub hv) w (sub hw) j i (ne_of_mem_erase hj)
        (ev.symm.trans ew) ((onRow v hv).trans (onRow w hw).symm)
  simpa using h

include edge cap lin in
/-- Every clique of order at least five would have three members on one
fiber. The other vertices would have to lie on this fiber too. -/
lemma clique_bound (C : Finset V) (sub : C ⊆ S) (cl : (C : Set V).Pairwise E) :
    C.card ≤ 4 := by
  by_contra! big
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < C.card by omega)
  have three : ∃ i, 2 < (C.filter (fun v => L i v = L i x)).card := by
    by_contra! small
    have bound : (C.erase x).card ≤ (univ : Finset (Fin 3)).card := by
      refine count_layers _ _ (fun v i => L i v = L i x) ?_ ?_
      · intro v hv
        obtain ⟨i, hi⟩ := (edge _ _).mp (cl (mem_of_mem_erase hv) hx (ne_of_mem_erase hv))
        exact ⟨i, mem_univ _, hi⟩
      · intro v hv w hw i _ vi wi
        let A := C.filter (fun y => L i y = L i x)
        have mem : x ∈ A := mem_filter.mpr ⟨hx, rfl⟩
        have h : (A.erase x).card ≤ 1 := by
          rw [card_erase_of_mem mem]
          exact Nat.sub_le_iff_le_add.mpr (small i)
        exact card_le_one.mp h _ (mem_erase.mpr ⟨ne_of_mem_erase hv,
          mem_filter.mpr ⟨mem_of_mem_erase hv, vi⟩⟩) _ (mem_erase.mpr ⟨ne_of_mem_erase hw,
          mem_filter.mpr ⟨mem_of_mem_erase hw, wi⟩⟩)
    rw [card_erase_of_mem hx, card_univ, Fintype.card_fin] at bound
    omega
  obtain ⟨i, hi⟩ := three
  have incl : C ⊆ S.filter (fun v => L i v = L i x) := by
    intro u hu
    refine mem_filter.mpr ⟨sub hu, ?_⟩
    by_contra offRow
    apply (not_le.mpr hi)
    apply off_fiber edge lin _ ((filter_subset _ _).trans sub)
      (fun _ hv => (mem_filter.mp hv).2) offRow
    intro v hv
    exact cl hu (mem_filter.mp hv).1 fun eq => offRow (eq.symm ▸ (mem_filter.mp hv).2)
  exact (not_le.mpr big) ((card_le_card incl).trans (cap i x))

include edge lin in
/-- An edge has at most two common neighbors on its own fiber and at
most one in each of the other two directions. -/
lemma common_by_fiber [DecidableRel E] {x u : V} (hx : x ∈ S) (hu : u ∈ S)
    (ne : u ≠ x) (i : Fin 3) (hi : L i x = L i u) :
    (((S.erase x).erase u).filter (fun v => E x v ∧ E u v)).card ≤
      (S.filter (fun v => L i v = L i x)).card := by
  let C := ((S.erase x).erase u).filter (fun v => E x v ∧ E u v)
  let F := S.filter (fun v => L i v = L i x)
  let P v := L i v = L i x
  have ha : (C.filter P).card + 2 ≤ F.card := by
    have incl : C.filter P ⊆ (F.erase x).erase u := by
      intro v hv
      obtain ⟨hv, vi⟩ := mem_filter.mp hv
      obtain ⟨vu, vx⟩ := mem_erase.mp (mem_filter.mp hv).1
      exact mem_erase.mpr ⟨vu, mem_erase.mpr ⟨ne_of_mem_erase vx,
        mem_filter.mpr ⟨mem_of_mem_erase vx, vi⟩⟩⟩
    have fx : x ∈ F := mem_filter.mpr ⟨hx, rfl⟩
    have fu : u ∈ F.erase x := mem_erase.mpr ⟨ne, mem_filter.mpr ⟨hu, hi.symm⟩⟩
    have h := card_le_card incl
    rw [card_erase_of_mem fu, card_erase_of_mem fx] at h
    have pos := card_pos.mpr (show (F.erase x).Nonempty from ⟨u, fu⟩)
    rw [card_erase_of_mem fx] at pos
    omega
  have hb : (C.filter (fun v => ¬ P v)).card ≤ (univ.erase i).card := by
    refine count_layers _ _ (fun v j => L j v = L j x) ?_ ?_
    · intro v hv
      obtain ⟨hv, vi⟩ := mem_filter.mp hv
      obtain ⟨j, hj⟩ := (edge _ _).mp (mem_filter.mp hv).2.1
      have ji : j ≠ i := by rintro rfl; exact vi hj.symm
      exact ⟨j, mem_erase.mpr ⟨ji, mem_univ _⟩, hj.symm⟩
    · intro v hv w hw j hj vj wj
      obtain ⟨hv, vi⟩ := mem_filter.mp hv
      obtain ⟨hw, wi⟩ := mem_filter.mp hw
      obtain ⟨vs, _, ev⟩ := mem_filter.mp hv
      obtain ⟨ws, _, ew⟩ := mem_filter.mp hw
      have ij := (ne_of_mem_erase hj).symm
      have uj : L j u ≠ L j x := fun h => ne (lin u hu x hx i j ij hi.symm h)
      exact cross_matching edge lin (mem_of_mem_erase (mem_of_mem_erase vs))
        (mem_of_mem_erase (mem_of_mem_erase ws)) ij hi.symm uj vi vj wi wj ev ew
  have c : (univ.erase i).card = 2 := by simp
  have total := card_filter_add_card_filter_not (s := C) P
  change C.card ≤ F.card
  omega

include edge cap lin in
lemma common_bound [DecidableRel E] {x u : V} (hx : x ∈ S) (hu : u ∈ S)
    (ne : u ≠ x) (eu : E x u) :
    (((S.erase x).erase u).filter (fun v => E x v ∧ E u v)).card ≤ 4 := by
  obtain ⟨i, hi⟩ := (edge _ _).mp eu
  exact (common_by_fiber edge lin hx hu ne i hi).trans (cap i x)

end Geometry

section Full

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {x : V}

/-- Every hue must occur around the deleted vertex. -/
lemma boundary_full {n : ℕ} {T : Finset V} (sym : ∀ v w, E v w → E w v)
    (bad : ¬ ∃ f : V → Fin n, (T : Set V).Pairwise (fun v w => E v w → f v ≠ f w))
    {d : V → Fin n} (proper : (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w))
    (b : Fin n) : ∃ v ∈ T.erase x, E x v ∧ d v = b := by
  by_contra no
  apply bad
  refine ⟨fun v => if v = x then b else d v, ?_⟩
  intro v hv w hw ne e
  by_cases vx : v = x
  · subst v
    simpa [ne.symm] using (show b ≠ d w from fun eq =>
      no ⟨w, mem_erase.mpr ⟨ne.symm, hw⟩, e, eq.symm⟩)
  by_cases wx : w = x
  · subst w
    simpa [vx] using (show d v ≠ b from fun eq =>
      no ⟨v, mem_erase.mpr ⟨vx, hv⟩, sym _ _ e, eq⟩)
  simpa [vx, wx] using proper (mem_erase.mpr ⟨vx, hv⟩) (mem_erase.mpr ⟨wx, hw⟩) ne e

end Full

section Palette

variable {V : Type} [DecidableEq V] {S : Finset V} {E : V → V → Prop}
  (sym : ∀ v w, E v w → E w v)
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  {x : V} {c : V → Fin 6}
  (proper : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

include sym bad proper in
/-- The last edge of an external alternating path gives a boundary vertex
of color b touching a vertex of color a. The tail cannot be a loop. -/
lemma boundary_contact (a b : Fin 6) (ab : a ≠ b) :
    ∃ v ∈ S.erase x, E x v ∧ c v = b ∧ ∃ w ∈ S.erase x, E w v ∧ c w = a := by
  obtain ⟨u, _, v, hv, _, ev, au, bv, path⟩ :=
    OMA.R_mo_143656_R2_H2_R1.external_path sym S x bad c proper a b ab
  refine ⟨v, hv, ev, bv, ?_⟩
  rcases path.cases_tail with vu | ⟨w, _, hw, _, e, colors, _, first, _⟩
  · exact (ab (au.symm.trans ((congrArg c vu.symm).trans bv))).elim
  have wv : w ≠ v := by
    rintro rfl
    exact ab ((first ev).symm.trans bv)
  exact ⟨w, hw, e, colors.resolve_right fun wb => proper hw hv wv e (wb.trans bv.symm)⟩

include sym bad proper in
/-- If a color occurs only at u, the five other colors all occur among
common neighbors of x and u. -/
lemma two_per_color [DecidableRel E] (hx : x ∈ S)
    (common : ∀ y ∈ S, ∀ u ∈ S, u ≠ y → E y u →
      (((S.erase y).erase u).filter (fun v => E y v ∧ E u v)).card ≤ 4)
    (a : Fin 6) : 2 ≤ ((S.erase x).filter fun v => c v = a).card := by
  obtain ⟨u, hu, eu, au⟩ := boundary_full sym bad proper a
  by_contra! few
  have only := card_le_one.mp (show ((S.erase x).filter fun v => c v = a).card ≤ 1 by omega)
  let C := ((S.erase x).erase u).filter (fun v => E x v ∧ E u v)
  have all : univ.erase a ⊆ C.image c := by
    intro b hb
    have ab := (ne_of_mem_erase hb).symm
    obtain ⟨v, hv, ev, bv, w, hw, ew, aw⟩ := boundary_contact sym bad proper a b ab
    have wu := only w (mem_filter.mpr ⟨hw, aw⟩) u (mem_filter.mpr ⟨hu, au⟩)
    subst w
    have vu : v ≠ u := by rintro rfl; exact ab (au.symm.trans bv)
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨mem_erase.mpr ⟨vu, hv⟩, ev, ew⟩, bv⟩
  have le : (univ.erase a).card ≤ 4 := (card_le_card all).trans
    (card_image_le.trans (common x hx u (mem_of_mem_erase hu) (ne_of_mem_erase hu) eu))
  simp at le

end Palette

section Pairs

variable {n : ℕ} {V : Type} [DecidableEq V] {S : Finset V} {E : V → V → Prop}
  (sym : ∀ v w, E v w → E w v)
  (bad : ¬ ∃ c : V → Fin n, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  {x : V} {c : V → Fin n}
  (proper : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

include sym proper in
/-- Move the hole to the other occurrence p of a color. Its remaining
occurrence u is outside the boundary, so the same color fits at x and at u.
Any b-vertices missing both x and u can join their new class at once. -/
lemma move_pair [DecidableRel E] {p u : V} (away : ¬ E x u)
    (pair : ∀ v ∈ S.erase x, c v = c u → v = p ∨ v = u) (b : Fin n) :
    let d := fun v => if v = x ∨ (c v = b ∧ ¬ E x v ∧ ¬ E u v) then c u else c v
    (↑(S.erase p) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) := by
  intro d
  let D v := v = x ∨ (c v = b ∧ ¬ E x v ∧ ¬ E u v)
  have old (v) (hv : v ∈ S.erase p) (h : ¬ D v) : v ∈ S.erase x :=
    mem_erase.mpr ⟨fun e => h (.inl e), mem_of_mem_erase hv⟩
  have clean (v w) (hv : D v) (hw : D w) (vs : v ∈ S.erase p) (ws : w ∈ S.erase p)
      (ne : v ≠ w) (e : E v w) : False := by
    rcases hv with rfl | ⟨cv, vx, _⟩
    · rcases hw with rfl | hw
      · exact ne rfl
      · exact hw.2.1 e
    rcases hw with rfl | ⟨cw, wx, _⟩
    · exact vx (sym _ _ e)
    by_cases h : v = x
    · exact wx (h ▸ e : E x w)
    by_cases g : w = x
    · exact vx (g ▸ sym _ _ e : E x v)
    exact proper (mem_erase.mpr ⟨h, mem_of_mem_erase vs⟩)
      (mem_erase.mpr ⟨g, mem_of_mem_erase ws⟩) ne e (cv.trans cw.symm)
  have mixed (v w) (hv : D v) (hw : ¬ D w) (ws : w ∈ S.erase p) (e : E v w) :
      c u ≠ c w := by
    intro eq
    have wu := (pair w (old w ws hw) eq.symm).resolve_left (ne_of_mem_erase ws)
    subst w
    rcases hv with rfl | hv
    · exact away e
    exact hv.2.2 (sym _ _ e)
  intro v hv w hw ne e
  change (if D v then c u else c v) ≠ (if D w then c u else c w)
  split <;> split
  · exact (clean v w ‹D v› ‹D w› hv hw ne e).elim
  · exact mixed v w ‹D v› ‹¬ D w› hw e
  · exact (mixed w v ‹D w› ‹¬ D v› hv (sym _ _ e)).symm
  · exact proper (old v hv ‹¬ D v›) (old w hw ‹¬ D w›) ne e

variable (twice : ∀ y ∈ S, ∀ d : V → Fin n,
  (↑(S.erase y) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
  ∀ a, 2 ≤ ((S.erase y).filter (fun v => d v = a)).card)

lemma mate_only {u p : V} (hu : u ∈ S.erase x) (hp : p ∈ S.erase x) (pu : p ≠ u)
    (cp : c p = c u) (size : ((S.erase x).filter (fun v => c v = c u)).card = 2) :
    ∀ v ∈ S.erase x, c v = c u → v = p ∨ v = u := by
  let A := (S.erase x).filter (fun v => c v = c u)
  have au : u ∈ A := mem_filter.mpr ⟨hu, rfl⟩
  have small : (A.erase u).card ≤ 1 := by
    rw [card_erase_of_mem au, show A.card = 2 from size]
  intro v hv cv
  by_cases h : v = u
  · exact .inr h
  exact .inl (card_le_one.mp small v (mem_erase.mpr ⟨h, mem_filter.mpr ⟨hv, cv⟩⟩)
    p (mem_erase.mpr ⟨pu, mem_filter.mpr ⟨hp, cp⟩⟩))

include sym bad proper twice in
/-- If u is the exterior occurrence of a pair, every other color has at
least two occurrences touching x or u. -/
lemma pair_contacts [DecidableRel E] {u : V} (hu : u ∈ S.erase x)
    (away : ¬ E x u) (size : ((S.erase x).filter (fun v => c v = c u)).card = 2)
    (b : Fin n) (ne : c u ≠ b) :
    2 ≤ ((S.erase x).filter fun v => c v = b ∧ (E x v ∨ E u v)).card := by
  obtain ⟨p, hp, ep, cp⟩ := boundary_full sym bad proper (c u)
  have pu : p ≠ u := fun h => away (h ▸ ep)
  have pair := mate_only hu hp pu cp size
  let d := fun v => if v = x ∨ (c v = b ∧ ¬ E x v ∧ ¬ E u v) then c u else c v
  have hd := move_pair sym proper away pair b
  have le : 2 ≤ ((S.erase p).filter fun v => d v = b).card :=
    twice p (mem_of_mem_erase hp) d hd b
  apply le.trans
  apply card_le_card
  intro v hv
  obtain ⟨hvp, eq⟩ := mem_filter.mp hv
  change (if _ then _ else _) = b at eq
  split at eq
  · exact (ne eq).elim
  next h =>
    have vx : v ≠ x := fun he => h (.inl he)
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨vx, mem_of_mem_erase hvp⟩, eq,
      Classical.byContradiction fun no => h (.inr ⟨eq, (not_or.mp no).1, (not_or.mp no).2⟩)⟩

include sym bad proper twice in
/-- Two exterior occurrences of colors of multiplicity two must be adjacent.
Otherwise a move increases one class and leaves the other with one member. -/
lemma exterior_clique [DecidableRel E] {u v : V}
    (hu : u ∈ S.erase x) (hv : v ∈ S.erase x) (uv : u ≠ v)
    (xu : ¬ E x u) (xv : ¬ E x v)
    (su : ((S.erase x).filter (fun w => c w = c u)).card = 2)
    (sv : ((S.erase x).filter (fun w => c w = c v)).card = 2) : E u v := by
  have diff : c u ≠ c v := by
    intro eq
    obtain ⟨p, hp, ep, cp⟩ := boundary_full sym bad proper (c u)
    rcases mate_only hu hv uv.symm eq.symm su p hp cp with h | h
    · exact xv (h ▸ ep)
    · exact xu (h ▸ ep)
  have two := pair_contacts sym bad proper twice hu xu su (c v) diff
  by_contra no
  let A := (S.erase x).filter (fun w => c w = c v)
  have av : v ∈ A := mem_filter.mpr ⟨hv, rfl⟩
  have incl : ((S.erase x).filter fun w => c w = c v ∧ (E x w ∨ E u w)) ⊆ A.erase v := by
    intro w hw
    obtain ⟨hs, cw, near⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨by rintro rfl; exact near.elim xv no, mem_filter.mpr ⟨hs, cw⟩⟩
  have le := two.trans (card_le_card incl)
  rw [card_erase_of_mem av, show A.card = 2 from sv] at le
  omega

include sym bad proper twice in
/-- The number of vertices plus the degree of the hole is bounded below.
For each color count its total size, its boundary size and
the number of its exterior occurrences in two-element classes. -/
lemma size_plus_degree [DecidableRel E] (hx : x ∈ S)
    (clique : ∀ D ⊆ S, (D : Set V).Pairwise E → D.card ≤ 4) :
    4 * n + 1 ≤ S.card + ((S.erase x).filter (E x)).card + 4 := by
  let T := S.erase x
  let N := T.filter (E x)
  let F t a := Finset.filter (fun v => c v = a) t
  let D := T.filter (fun v => ¬ E x v ∧ (F T (c v)).card = 2)
  have ds : D ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
  have few : D.card ≤ 4 := by
    apply clique D ds
    intro u hu v hv ne
    obtain ⟨hu, xu, su⟩ := mem_filter.mp hu
    obtain ⟨hv, xv, sv⟩ := mem_filter.mp hv
    exact exterior_clique sym bad proper twice hu hv ne xu xv su sv
  have single (a : Fin n) : 4 ≤ (F T a).card + (F N a).card + (F D a).card := by
    have lo : 2 ≤ (F T a).card := twice x hx c proper a
    have one : 0 < (F N a).card := by
      obtain ⟨v, hv, ev, cv⟩ := boundary_full sym bad proper a
      exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_filter.mpr ⟨hv, ev⟩, cv⟩⟩
    by_cases h : (F T a).card = 2
    · have incl : F T a ⊆ F N a ∪ F D a := by
        intro v hv
        obtain ⟨vt, cv⟩ := mem_filter.mp hv
        by_cases e : E x v
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨vt, e⟩, cv⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨vt, e, cv.symm ▸ h⟩, cv⟩)
      have le := (card_le_card incl).trans (card_union_le _ _)
      omega
    omega
  have count (t : Finset V) : (∑ a, (F t a).card) = t.card :=
    (card_eq_sum_card_fiberwise (f := c) (s := t) (t := univ) (fun v _ => mem_univ _)).symm
  have total := sum_le_sum (s := univ) (fun a _ => single a)
  rw [sum_add_distrib, sum_add_distrib, count, count, count, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul] at total
  have st : T.card = S.card - 1 := card_erase_of_mem hx
  have pos := card_pos.mpr (show S.Nonempty from ⟨x, hx⟩)
  change 4 * n + 1 ≤ S.card + N.card + 4
  omega

end Pairs

section Triple

variable {V : Type} [DecidableEq V] {S : Finset V} {E : V → V → Prop}
  (sym : ∀ v w, E v w → E w v)
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  {x : V} {c : V → Fin 6}
  (proper : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  (twice : ∀ y ∈ S, ∀ d : V → Fin 6,
    (↑(S.erase y) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
    ∀ a, 2 ≤ ((S.erase y).filter (fun v => d v = a)).card)

include sym proper twice in
/-- Neither member of a two-element color class can switch to a free color. -/
lemma pair_frozen (hx : x ∈ S) {v : V} (hv : v ∈ S.erase x)
    (sv : ((S.erase x).filter (fun w => c w = c v)).card = 2)
    (b : Fin 6) (ne : c v ≠ b) :
    ∃ w ∈ S.erase x, c w = b ∧ E v w := by
  by_contra none
  let d u := if u = v then b else c u
  have hd : (↑(S.erase x) : Set V).Pairwise (fun u w => E u w → d u ≠ d w) := by
    intro u hu w hw uw e
    by_cases h : u = v
    · subst u
      simpa [d, uw.symm] using
        (show b ≠ c w from fun eq => none ⟨w, hw, eq.symm, e⟩)
    by_cases g : w = v
    · subst w
      simpa [d, h] using
        (show c u ≠ b from fun eq => none ⟨u, hu, eq, sym _ _ e⟩)
    simpa [d, h, g] using proper hu hw uw e
  let A := (S.erase x).filter (fun w => c w = c v)
  have incl : ((S.erase x).filter fun w => d w = c v) ⊆ A.erase v := by
    intro w hw
    obtain ⟨hw, eq⟩ := mem_filter.mp hw
    have wv : w ≠ v := by rintro rfl; exact ne (by simpa [d] using eq.symm)
    exact mem_erase.mpr ⟨wv, mem_filter.mpr ⟨hw, by simpa [d, wv] using eq⟩⟩
  have le := (twice x hx d hd (c v)).trans (card_le_card incl)
  have av : v ∈ A := mem_filter.mpr ⟨hv, rfl⟩
  rw [card_erase_of_mem av, show A.card = 2 from sv] at le
  omega

include sym proper in
/-- Move the blank to a carrier that is unique on the boundary. -/
lemma move_unique {u : V}
    (only : ∀ v ∈ S.erase x, E x v → c v = c u → v = u) :
    let d := fun v => if v = x then c u else c v
    (↑(S.erase u) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) := by
  intro d v hv w hw ne e
  have old (p) (hp : p ∈ S.erase u) (px : p ≠ x) : p ∈ S.erase x :=
    mem_erase.mpr ⟨px, mem_of_mem_erase hp⟩
  have fresh (p) (hp : p ∈ S.erase u) (px : p ≠ x) (ep : E x p) : c p ≠ c u :=
    fun eq => ne_of_mem_erase hp (only p (old p hp px) ep eq)
  by_cases h : v = x
  · subst v
    simpa [d, ne.symm] using (fresh w hw ne.symm e).symm
  by_cases g : w = x
  · subst w
    simpa [d, h] using fresh v hv h (sym _ _ e)
  simpa [d, h, g] using proper (old v hv h) (old w hw g) ne e

include sym bad proper twice in
/-- In an independent triple from the two-element classes, none of the
three vertices can be a unique carrier of its color on the boundary. -/
lemma not_unique [DecidableRel E] (hx : x ∈ S) {u v w : V}
    (hu : u ∈ S.erase x) (hv : v ∈ S.erase x) (hw : w ∈ S.erase x)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (nuv : ¬ E u v) (nuw : ¬ E u w) (nvw : ¬ E v w)
    (su : ((S.erase x).filter (fun t => c t = c u)).card = 2)
    (sv : ((S.erase x).filter (fun t => c t = c v)).card = 2)
    (sw : ((S.erase x).filter (fun t => c t = c w)).card = 2)
    (only : ∀ z ∈ S.erase x, E x z → c z = c u → z = u) : False := by
  have different {p q : V} (hp : p ∈ S.erase x) (hq : q ∈ S.erase x)
      (up : u ≠ p) (uq : u ≠ q) (pq : p ≠ q) (nq : ¬ E u q) (npq : ¬ E p q)
      (sq : ((S.erase x).filter (fun t => c t = c q)).card = 2) : c u ≠ c p := by
    intro eq
    have pair := mate_only hu hp up.symm eq.symm su
    have diff : c q ≠ c u := fun h => (pair q hq h).elim pq.symm uq.symm
    obtain ⟨r, hr, cr, er⟩ := pair_frozen sym proper twice hx hq sq (c u) diff
    rcases pair r hr cr with rfl | rfl
    · exact npq (sym _ _ er)
    · exact nq (sym _ _ er)
  have cv := different hv hw uv uw vw nuw nvw sw
  have cw := different hw hv uw uv vw.symm nuv (fun e => nvw (sym _ _ e)) sv
  let d := fun z => if z = x then c u else c z
  have hd : (↑(S.erase u) : Set V).Pairwise (fun y z => E y z → d y ≠ d z) :=
    move_unique sym proper only
  have keep (p) (hp : p ∈ S.erase x) (cp : c u ≠ c p) :
      ((S.erase u).filter (fun z => d z = d p)) =
        (S.erase x).filter (fun z => c z = c p) := by
    ext z
    have px := ne_of_mem_erase hp
    by_cases zx : z = x
    · subst z; simp [d, px, cp]
    by_cases zu : z = u
    · subst z; simp [cp]
    simp [d, px, zx, zu]
  exact nvw (exterior_clique sym bad hd twice
    (mem_erase.mpr ⟨uv.symm, mem_of_mem_erase hv⟩)
    (mem_erase.mpr ⟨uw.symm, mem_of_mem_erase hw⟩) vw nuv nuw
    (by rw [keep v hv cv]; exact sv) (by rw [keep w hw cw]; exact sw))

include sym bad proper twice in
/-- Among the pairs and the deleted vertex there is no independent triple,
provided the hole has at most seven neighbors. -/
lemma no_triple [DecidableRel E] (hx : x ∈ S) (deg : ((S.erase x).filter (E x)).card ≤ 7) :
    let A := fun a => (S.erase x).filter (fun v => c v = a)
    let H := insert x ((S.erase x).filter (fun v => (A (c v)).card = 2))
    ∀ u ∈ H, ∀ v ∈ H, ∀ w ∈ H, u ≠ v → u ≠ w → v ≠ w →
      ¬ E u v → ¬ E u w → ¬ E v w → False := by
  intro A H
  let N := (S.erase x).filter (E x)
  have enough (C : Finset V) (all : ∀ a, ∃ u ∈ C, c u = a) : 6 ≤ C.card := by
    have sub : univ ⊆ C.image c := by
      intro a _
      obtain ⟨u, hu, cu⟩ := all a
      exact mem_image.mpr ⟨u, hu, cu⟩
    simpa using (card_le_card sub).trans card_image_le
  have ext_pair (v) (hv : v ∈ H) (vx : v ≠ x) :
      v ∈ S.erase x ∧ (A (c v)).card = 2 :=
    mem_filter.mp ((mem_insert.mp hv).resolve_left vx)
  have ext_cl (v) (hv : v ∈ H) (vx : v ≠ x) (w) (hw : w ∈ H) (wx : w ≠ x)
      (vw : v ≠ w) (xv : ¬ E x v) (xw : ¬ E x w) : E v w :=
    exterior_clique sym bad proper twice (ext_pair _ hv vx).1 (ext_pair _ hw wx).1 vw
      xv xw (ext_pair _ hv vx).2 (ext_pair _ hw wx).2
  have at_most_one {u v w : V} (hu : u ∈ H) (hv : v ∈ H) (hw : w ∈ H)
      (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (ux : u ≠ x) (vx : v ≠ x) (wx : w ≠ x)
      (nuv : ¬ E u v) (nuw : ¬ E u w) (nvw : ¬ E v w)
      (eu : E x u) (ev : E x v) : False := by
    obtain ⟨us, su⟩ := ext_pair u hu ux
    obtain ⟨vs, sv⟩ := ext_pair v hv vx
    obtain ⟨ws, sw⟩ := ext_pair w hw wx
    have duv : c u ≠ c v := by
      intro eq
      have only := mate_only us vs uv.symm eq.symm su
      have ne : c w ≠ c u := fun cw => (only w ws cw).elim vw.symm uw.symm
      obtain ⟨r, hr, cr, er⟩ := pair_frozen sym proper twice hx ws sw (c u) ne
      rcases only r hr cr with rfl | rfl
      · exact nvw (sym _ _ er)
      · exact nuw (sym _ _ er)
    have am : ∃ p ∈ N, p ≠ u ∧ c p = c u := by
      by_contra none
      exact not_unique sym bad proper twice hx us vs ws uv uw vw nuv nuw nvw su sv sw
        (fun z hz e eq => Classical.byContradiction fun ne => none
          ⟨z, mem_filter.mpr ⟨hz, e⟩, ne, eq⟩)
    have bm : ∃ q ∈ N, q ≠ v ∧ c q = c v := by
      by_contra none
      exact not_unique sym bad proper twice hx vs us ws uv.symm vw uw
        (fun e => nuv (sym _ _ e)) nvw nuw sv su sw
        (fun z hz e eq => Classical.byContradiction fun ne => none
          ⟨z, mem_filter.mpr ⟨hz, e⟩, ne, eq⟩)
    obtain ⟨p, hp, pu, cp⟩ := am
    obtain ⟨q, hq, qv, cq⟩ := bm
    have six : 6 ≤ ((N.erase u).erase v).card := by
      apply enough
      intro a
      by_cases h : a = c u
      · have pv : p ≠ v := fun e => duv (cp.symm.trans (congrArg c e))
        exact ⟨p, mem_erase.mpr ⟨pv, mem_erase.mpr ⟨pu, hp⟩⟩, cp.trans h.symm⟩
      by_cases g : a = c v
      · have qu : q ≠ u := fun e => duv ((congrArg c e.symm).trans cq)
        exact ⟨q, mem_erase.mpr ⟨qv, mem_erase.mpr ⟨qu, hq⟩⟩, cq.trans g.symm⟩
      obtain ⟨r, hr, er, cr⟩ := boundary_full sym bad proper a
      have ru : r ≠ u := fun e => h (cr.symm.trans (congrArg c e))
      have rv : r ≠ v := fun e => g (cr.symm.trans (congrArg c e))
      exact ⟨r, mem_erase.mpr ⟨rv, mem_erase.mpr ⟨ru, mem_filter.mpr ⟨hr, er⟩⟩⟩, cr⟩
    have memu : u ∈ N := mem_filter.mpr ⟨us, eu⟩
    have memv : v ∈ N.erase u := mem_erase.mpr ⟨uv.symm, mem_filter.mpr ⟨vs, ev⟩⟩
    rw [card_erase_of_mem memv, card_erase_of_mem memu] at six
    change N.card ≤ 7 at deg
    omega
  intro u hu v hv w hw uv uw vw nuv nuw nvw
  have nvu : ¬ E v u := fun e => nuv (sym _ _ e)
  have nwu : ¬ E w u := fun e => nuw (sym _ _ e)
  have nwv : ¬ E w v := fun e => nvw (sym _ _ e)
  by_cases ux : u = x
  · subst u
    exact nvw (ext_cl v hv uv.symm w hw uw.symm vw nuv nuw)
  by_cases vx : v = x
  · subst v
    exact nuw (ext_cl u hu uv w hw vw.symm uw nvu nvw)
  by_cases wx : w = x
  · subst w
    exact nuv (ext_cl u hu uw v hv vw uv nwu nwv)
  by_cases eu : E x u
  · by_cases ev : E x v
    · exact at_most_one hu hv hw uv uw vw ux vx wx nuv nuw nvw eu ev
    by_cases ew : E x w
    · exact at_most_one hu hw hv uw uv vw.symm ux wx vx nuw nuv nwv eu ew
    exact nvw (ext_cl v hv vx w hw wx vw ev ew)
  by_cases ev : E x v
  · by_cases ew : E x w
    · exact at_most_one hv hw hu vw uv.symm uw.symm vx wx ux nvw nvu nwu ev ew
    exact nuw (ext_cl u hu ux w hw wx uw eu ew)
  exact nuv (ext_cl u hu ux v hv vx uv eu ev)

end Triple

section GeometryOfPairs

variable {V : Type} [DecidableEq V] {S : Finset V} {L : Fin 3 → V → V}
    {E : V → V → Prop}
    (edge : ∀ v w, E v w ↔ ∃ i, L i v = L i w)
    (cap : ∀ h y, (S.filter (fun v => L h v = L h y)).card ≤ 4)
    (lin : ∀ v ∈ S, ∀ w ∈ S, ∀ h l, h ≠ l →
      L h v = L h w → L l v = L l w → v = w)
    {T : Finset V} (sub : T ⊆ S)
    (tr : ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, u ≠ v → u ≠ w → v ≠ w →
      ¬ E u v → ¬ E u w → ¬ E v w → False)

include edge cap lin sub tr in
/-- Nonneighbors of any one vertex form a clique when triples are excluded. -/
lemma few_far [DecidableRel E] (y : V) (hy : y ∈ T) :
    (T.filter (fun u => ¬ E y u)).card ≤ 4 := by
  apply clique_bound edge cap lin _ ((filter_subset _ _).trans sub)
  intro u hu v hv uv
  obtain ⟨hu, yu⟩ := mem_filter.mp hu
  obtain ⟨hv, yv⟩ := mem_filter.mp hv
  have yy : E y y := (edge _ _).mpr ⟨0, rfl⟩
  by_contra no
  exact tr y hy u hu v hv (fun e => yu (e ▸ yy)) (fun e => yv (e ▸ yy)) uv yu yv no

include edge lin sub tr in
/-- Side sizes at least one, two and three allow an independent triple
by successive choices. Cross edges are matchings. -/
lemma no_staircase [DecidableRel E] (y : V) (hy : y ∈ T)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    let A := fun h => (T.erase y).filter (fun u => L h u = L h y)
    1 ≤ (A i).card → 2 ≤ (A j).card → 3 ≤ (A k).card → False := by
  intro A si sj sk
  have mem (h) {u} (hu : u ∈ A h) : u ∈ T := mem_of_mem_erase (mem_filter.mp hu).1
  have disj {h l} (hl : h ≠ l) {u} (hu : u ∈ A h) : L l u ≠ L l y :=
    fun e => ne_of_mem_erase (mem_filter.mp hu).1
      (lin u (sub (mem _ hu)) y (sub hy) h l hl (mem_filter.mp hu).2 e)
  have sep {h l} (hl : h ≠ l) {u v} (hu : u ∈ A h) (hv : v ∈ A l) : u ≠ v :=
    fun e => disj hl hu (e.symm ▸ (mem_filter.mp hv).2)
  have hit {h l} (hl : h ≠ l) {u} (hu : u ∈ A h) :
      ((A l).filter (E u)).card ≤ 1 := by
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨hv, ev⟩ := mem_filter.mp hv
    obtain ⟨hw, ew⟩ := mem_filter.mp hw
    exact cross_matching edge lin (sub (mem _ hv)) (sub (mem _ hw)) hl (mem_filter.mp hu).2
      (disj hl hu) (disj hl.symm hv) (mem_filter.mp hv).2
      (disj hl.symm hw) (mem_filter.mp hw).2 ev ew
  obtain ⟨u, hu⟩ := card_pos.mp si
  obtain ⟨v, hv, n⟩ := exists_mem_notMem_of_card_lt_card
    (show ((A j).filter (E u)).card < (A j).card by have := hit ij hu; omega)
  have uv : ¬ E u v := fun e => n (mem_filter.mpr ⟨hv, e⟩)
  have few := card_union_le ((A k).filter (E u)) ((A k).filter (E v))
  obtain ⟨w, hw, no⟩ := exists_mem_notMem_of_card_lt_card
    (show ((A k).filter (E u) ∪ (A k).filter (E v)).card < (A k).card by
      have := hit ik hu
      have := hit jk hv
      omega)
  exact tr u (mem _ hu) v (mem _ hv) w (mem _ hw) (sep ij hu hv)
    (sep ik hu hw) (sep jk hv hw) uv
    (fun e => no (mem_union_left _ (mem_filter.mpr ⟨hw, e⟩)))
    (fun e => no (mem_union_right _ (mem_filter.mpr ⟨hw, e⟩)))

include edge cap lin sub tr in
/-- In a set of at least eleven vertices with no independent triple, the
only possible rows at a vertex have sizes 3,3,3 or 4,4,1. -/
lemma pair_shapes [DecidableRel E] (big : 11 ≤ T.card) (y : V) (hy : y ∈ T) :
    let F := fun i => T.filter (fun z => L i z = L i y)
    T.card = 11 ∧ ((∀ i, (F i).card = 3) ∨
      ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
        (F i).card = 4 ∧ (F j).card = 4 ∧ (F k).card = 1) := by
  intro F
  let A := fun i => (T.erase y).filter (fun z => L i z = L i y)
  have size (i) : (F i).card = (A i).card + 1 := by
    have eq : A i = (F i).erase y := by
      ext z
      simp [A, F, and_assoc]
    have fy : y ∈ F i := mem_filter.mpr ⟨hy, rfl⟩
    rw [eq, card_erase_of_mem fy]
    have := card_pos.mpr (show (F i).Nonempty from ⟨y, fy⟩)
    omega
  have bound (i) : (A i).card ≤ 3 := by
    have le : F i ⊆ S.filter (fun z => L i z = L i y) :=
      fun _ hz => mem_filter.mpr ⟨sub (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
    have h := (card_le_card le).trans (cap i y)
    rw [size] at h
    omega
  have total (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      T.card ≤ (A i).card + (A j).card + (A k).card + 5 := by
    let B := T.filter (fun u => ¬ E y u)
    have incl : T.erase y ⊆ A i ∪ A j ∪ A k ∪ B := by
      intro u hu
      by_cases e : E y u
      · obtain ⟨l, el⟩ := (edge _ _).mp e
        have near : u ∈ A l := mem_filter.mpr ⟨hu, el.symm⟩
        apply mem_union_left
        rcases (show l = i ∨ l = j ∨ l = k by omega) with rfl | rfl | rfl
        · exact mem_union_left _ (mem_union_left _ near)
        · exact mem_union_left _ (mem_union_right _ near)
        · exact mem_union_right _ near
      exact mem_union_right _ (mem_filter.mpr ⟨mem_of_mem_erase hu, e⟩)
    have left := card_le_card incl
    rw [card_erase_of_mem hy] at left
    have bb : B.card ≤ 4 := few_far edge cap lin sub tr y hy
    have h1 := card_union_le (A i) (A j)
    have h2 := card_union_le (A i ∪ A j) (A k)
    have h3 := card_union_le (A i ∪ A j ∪ A k) B
    omega
  by_cases full : ∃ h, (A h).card = 3
  · obtain ⟨h, high⟩ := full
    obtain ⟨i, j, hi, hj, ij⟩ :=
      (by decide : ∀ h : Fin 3, ∃ i j, h ≠ i ∧ h ≠ j ∧ i ≠ j) h
    have a := total h i j hi hj ij
    have b := bound i
    have d := bound j
    have left : 1 ≤ (A i).card → 2 ≤ (A j).card → 3 ≤ (A h).card → False :=
      no_staircase edge lin sub tr y hy i j h ij hi.symm hj.symm
    have right : 1 ≤ (A j).card → 2 ≤ (A i).card → 3 ≤ (A h).card → False :=
      no_staircase edge lin sub tr y hy j i h ij.symm hj.symm hi.symm
    have cases : (A i).card = 3 ∧ (A j).card = 0 ∨ (A j).card = 3 ∧ (A i).card = 0 := by
      by_cases a0 : (A i).card = 0
      · omega
      by_cases b0 : (A j).card = 0
      · omega
      by_cases b2 : 2 ≤ (A j).card
      · exact (left (by omega) b2 high.ge).elim
      exact (right (by omega) (by omega) high.ge).elim
    refine ⟨by omega, Or.inr ?_⟩
    rcases cases with ⟨fi, fj⟩ | ⟨fj, fi⟩
    · exact ⟨h, i, j, hi, hj, ij, by rw [size, high], by rw [size, fi], by rw [size, fj]⟩
    · exact ⟨h, j, i, hj, hi, ij.symm, by rw [size, high], by rw [size, fj], by rw [size, fi]⟩
  have few (i) : (A i).card ≤ 2 := by
    have := bound i
    by_contra! h
    exact full ⟨i, by omega⟩
  have a := total 0 1 2 (by decide) (by decide) (by decide)
  have f0 := few 0
  have f1 := few 1
  have f2 := few 2
  refine ⟨by omega, .inl ?_⟩
  intro i
  rw [size]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> omega

include edge cap lin sub tr in
/-- At the marked vertex two short fibers exclude the 4,4,1 option.
Fiber size three propagates to all vertices, contradicting divisibility. -/
lemma small_core [DecidableRel E] {x : V} (hx : x ∈ T) (i j : Fin 3) (ij : i ≠ j)
    (si : (S.filter fun z => L i z = L i x).card ≤ 3)
    (sj : (S.filter fun z => L j z = L j x).card ≤ 3) : T.card ≤ 10 := by
  by_contra! large
  let F := fun h y => T.filter (fun z => L h z = L h y)
  have big : 11 ≤ T.card := large
  have shapes (y) (hy : y ∈ T) : T.card = 11 ∧ ((∀ h, (F h y).card = 3) ∨
      ∃ a b d, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        (F a y).card = 4 ∧ (F b y).card = 4 ∧ (F d y).card = 1) :=
    pair_shapes edge cap lin sub tr big y hy
  obtain ⟨size, caseX⟩ := shapes x hx
  have start : ∀ h, (F h x).card = 3 := by
    rcases caseX with done | ⟨a, b, _, ab, _, _, fa, fb, _⟩
    · exact done
    have low (h) (eq : h = i ∨ h = j) : (F h x).card ≤ 3 := by
      have le : F h x ⊆ S.filter (fun z => L h z = L h x) :=
        fun _ hz => mem_filter.mpr ⟨sub (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
      apply (card_le_card le).trans
      rcases eq with rfl | rfl <;> assumption
    rcases (show a = i ∨ a = j ∨ b = i ∨ b = j by omega) with h | h | h | h
    · have := low a (.inl h); omega
    · have := low a (.inr h); omega
    · have := low b (.inl h); omega
    · have := low b (.inr h); omega
  have step {y z : V} (hy : y ∈ T) (ey : E y z) (ok : ∀ h, (F h z).card = 3) :
      ∀ h, (F h y).card = 3 := by
    obtain ⟨l, el⟩ := (edge _ _).mp ey
    have line : (F l y).card = 3 := by simpa only [F, el] using ok l
    rcases (shapes y hy).2 with done | ⟨a, b, d, ab, ad, bd, fa, fb, fd⟩
    · exact done
    rcases (show l = a ∨ l = b ∨ l = d by omega) with rfl | rfl | rfl <;> omega
  have all (y) (hy : y ∈ T) : ∀ h, (F h y).card = 3 := by
    have both : ∃ z ∈ T, E x z ∧ E y z := by
      by_contra none
      have incl : T ⊆ T.filter (fun z => ¬ E x z) ∪ T.filter (fun z => ¬ E y z) := by
        intro z hz
        by_cases e : E x z
        · exact mem_union_right _ (mem_filter.mpr ⟨hz, fun e' => none ⟨z, hz, e, e'⟩⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨hz, e⟩)
      have h := (card_le_card incl).trans (card_union_le _ _)
      have a := few_far edge cap lin sub tr x hx
      have b := few_far edge cap lin sub tr y hy
      omega
    obtain ⟨z, hz, ex, ey⟩ := both
    obtain ⟨l, e⟩ := (edge _ _).mp ex
    exact step hy ey (step hz ((edge z x).mpr ⟨l, e.symm⟩) start)
  have count : T.card = (T.image (L 0)).card * 3 := by
    calc
      T.card = ∑ a ∈ T.image (L 0), (T.filter (fun y => L 0 y = a)).card :=
        card_eq_sum_card_image _ _
      _ = ∑ _a ∈ T.image (L 0), 3 := by
        apply sum_congr rfl
        intro a ha
        obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
        exact all v hv 0
      _ = _ := by simp
  omega

end GeometryOfPairs

section Counting

variable {V : Type} [DecidableEq V] {S : Finset V} {E : V → V → Prop}
    {L : Fin 3 → V → V}

lemma count_pairs {x : V} (hx : x ∈ S) (c : V → Fin 6)
    (minSize : ∀ a, 2 ≤ ((S.erase x).filter (fun v => c v = a)).card)
    (small : (insert x ((S.erase x).filter
      (fun u => ((S.erase x).filter (fun v => c v = c u)).card = 2))).card ≤ 10) :
    15 ≤ S.card := by
  let R := S.erase x
  let F t a := Finset.filter (fun v => c v = a) t
  let M := R.filter (fun u => (F R (c u)).card = 2)
  have xm : x ∉ M := fun h => notMem_erase _ _ (mem_filter.mp h).1
  change (insert x M).card ≤ 10 at small
  rw [card_insert_of_notMem xm] at small
  have one (a : Fin 6) : 6 ≤ (F R a).card + (F R a).card + (F M a).card := by
    have two : 2 ≤ (F R a).card := minSize a
    by_cases eq : (F R a).card = 2
    · have incl : F R a ⊆ F M a := by
        intro v hv
        obtain ⟨hr, cv⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr, cv.symm ▸ eq⟩, cv⟩
      have := card_le_card incl
      omega
    omega
  have count (t : Finset V) : (∑ a, (F t a).card) = t.card :=
    (card_eq_sum_card_fiberwise (f := c) (s := t) (t := univ) (fun v _ => mem_univ _)).symm
  have total := sum_le_sum (s := univ) (fun a _ => one a)
  rw [sum_add_distrib, sum_add_distrib, count, count, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at total
  have st : R.card = S.card - 1 := card_erase_of_mem hx
  omega

/-- A marked obstruction must have at least fifteen vertices. -/
lemma order_bound [DecidableRel E]
    (edge : ∀ v w, E v w ↔ ∃ i, L i v = L i w)
    (cap : ∀ h y, (S.filter (fun v => L h v = L h y)).card ≤ 4)
    (lin : ∀ v ∈ S, ∀ w ∈ S, ∀ h l, h ≠ l →
      L h v = L h w → L l v = L l w → v = w)
    (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    {x : V} {c : V → Fin 6} (hx : x ∈ S)
    (proper : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (deg : ((S.erase x).filter (E x)).card ≤ 7) (i j : Fin 3) (ij : i ≠ j)
    (shape : ((S.erase x).filter (E x)).card ≤ 6 ∨
      ((S.filter fun z => L i z = L i x).card ≤ 3 ∧
        (S.filter fun z => L j z = L j x).card ≤ 3)) :
    15 ≤ S.card := by
  have sym : ∀ v w, E v w → E w v := by
    intro v w e
    obtain ⟨h, he⟩ := (edge _ _).mp e
    exact (edge _ _).mpr ⟨h, he.symm⟩
  have common (y) (hy : y ∈ S) (u) (hu : u ∈ S) := common_bound edge cap lin hy hu
  have twice (y) (hy : y ∈ S) (d : V → Fin 6)
      (hd : (↑(S.erase y) : Set V).Pairwise (fun v w => E v w → d v ≠ d w)) :=
    two_per_color sym bad hd hy common
  rcases shape with low | ⟨si, sj⟩
  · have le := size_plus_degree sym bad proper twice hx (clique_bound edge cap lin)
    omega
  let T := insert x ((S.erase x).filter
    (fun u => ((S.erase x).filter (fun v => c v = c u)).card = 2))
  have sub : T ⊆ S := insert_subset hx ((filter_subset _ _).trans (erase_subset _ _))
  have xt : x ∈ T := mem_insert_self _ _
  exact count_pairs hx c (twice x hx c proper) (small_core edge cap lin sub
    (no_triple sym bad proper twice hx deg) xt i j ij si sj)

end Counting

section Reserve

variable {V : Type} [DecidableEq V] {R N : Finset V} {E : V → V → Prop}
    (sym : ∀ v w, E v w → E w v)
    {c : V → Fin 6} {a : Fin 6}
    (proper : (R : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (quota : (N.filter (fun v => c v ≠ a)).card ≤ 5)
    (best : ∀ d : V → Fin 6, (R : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
      ∀ b, (N.filter (fun v => d v ≠ b)).card ≤ 5 →
        (R.filter (fun v => d v = b)).card ≤ (R.filter (fun v => c v = a)).card)

omit [DecidableEq V] in
lemma quota_count (N : Finset V) (c : V → Fin 6) (a : Fin 6) :
    (N.filter (fun v => c v = a)).card + (N.filter (fun v => c v ≠ a)).card = N.card :=
  card_filter_add_card_filter_not (fun v => c v = a)

omit [DecidableEq V] in
/-- A boundary of size at most seven has a color whose removal leaves
at most five carriers. -/
lemma exists_quota (c : V → Fin 6) (few : N.card ≤ 7) :
    ∃ a : Fin 6, (N.filter (fun v => c v ≠ a)).card ≤ 5 := by
  by_contra! no
  have each (a : Fin 6) : (N.filter (fun v => c v = a)).card + 6 ≤ N.card := by
    have h := quota_count N c a
    have := no a
    omega
  have sum := sum_le_sum (s := univ) (fun a _ => each a)
  have count : N.card = ∑ a, (N.filter (fun v => c v = a)).card :=
    card_eq_sum_card_fiberwise (f := c) (t := univ) (fun v _ => mem_univ _)
  rw [sum_add_distrib, ← count, sum_const, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, smul_eq_mul] at sum
  omega

omit [DecidableEq V] in
/-- Maximize the removed class over all colorings of the punctured graph.
At degree seven we must use the repeated boundary color. -/
lemma maximum_reserve [Fintype V] (few : N.card ≤ 7)
    (ok : ∃ c : V → Fin 6, (R : Set V).Pairwise (fun v w => E v w → c v ≠ c w)) :
    ∃ (c : V → Fin 6) (a : Fin 6),
      (R : Set V).Pairwise (fun v w => E v w → c v ≠ c w) ∧
      (N.filter (fun v => c v ≠ a)).card ≤ 5 ∧
      ∀ d : V → Fin 6, (R : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
        ∀ b, (N.filter (fun v => d v ≠ b)).card ≤ 5 →
          (R.filter (fun v => d v = b)).card ≤ (R.filter (fun v => c v = a)).card := by
  classical
  let D := univ.filter (fun z : (V → Fin 6) × Fin 6 =>
    (R : Set V).Pairwise (fun v w => E v w → z.1 v ≠ z.1 w) ∧
      (N.filter (fun v => z.1 v ≠ z.2)).card ≤ 5)
  obtain ⟨c, hc⟩ := ok
  obtain ⟨a, ha⟩ := exists_quota c few
  have nonempty : D.Nonempty := ⟨(c, a), mem_filter.mpr ⟨mem_univ _, hc, ha⟩⟩
  obtain ⟨⟨f, b⟩, hf, top⟩ :=
    exists_max_image D (fun z => (R.filter (fun v => z.1 v = z.2)).card) nonempty
  obtain ⟨_, hp, hq⟩ := mem_filter.mp hf
  exact ⟨f, b, hp, hq, fun d hd u hu => top (d, u) (mem_filter.mpr ⟨mem_univ _, hd, hu⟩)⟩

include sym proper quota best in
/-- The removed independent class dominates every other color class. -/
lemma reserve_dominates (v : V) (hv : v ∈ R) (cv : c v ≠ a) :
    ∃ u ∈ R, c u = a ∧ E v u := by
  by_contra no
  let d w := if w = v then a else c w
  have hd : (R : Set V).Pairwise (fun u w => E u w → d u ≠ d w) := by
    intro u hu w hw uw e
    by_cases h : u = v
    · subst u
      simpa [d, uw.symm] using
        (show a ≠ c w from fun eq => no ⟨w, hw, eq.symm, e⟩)
    by_cases g : w = v
    · subst w
      simpa [d, h] using
        (show c u ≠ a from fun eq => no ⟨u, hu, eq, sym _ _ e⟩)
    simpa [d, h, g] using proper hu hw uw e
  have ok : N.filter (fun w => d w ≠ a) ⊆ N.filter (fun w => c w ≠ a) := by
    intro w hw
    obtain ⟨wn, dw⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨wn, fun h => dw (by simp [d, h])⟩
  have more : R.filter (fun w => c w = a) ⊂ R.filter (fun w => d w = a) := by
    constructor
    · intro w hw
      obtain ⟨wr, cw⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨wr, by simp [d, cw]⟩
    intro h
    exact cv (mem_filter.mp (h (mem_filter.mpr ⟨hv, by simp [d]⟩))).2
  exact (not_lt.mpr (best d hd a ((card_le_card ok).trans quota))) (card_lt_card more)

omit [DecidableEq V] in
/-- The boundary contains all colors. For a distinguished color a its
complement therefore has at least five members. -/
lemma boundary_others (full : ∀ b, ∃ u ∈ N, c u = b) (a : Fin 6) :
    5 ≤ (N.filter (fun v => c v ≠ a)).card := by
  have sub : univ.erase a ⊆ (N.filter (fun v => c v ≠ a)).image c := by
    intro b hb
    obtain ⟨u, hu, cu⟩ := full b
    exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, fun h => ne_of_mem_erase hb (cu.symm.trans h)⟩, cu⟩
  simpa using (card_le_card sub).trans card_image_le

omit [DecidableEq V] in
include quota in
lemma quota_twice (full : ∀ b, ∃ u ∈ N, c u = b) (seven : N.card = 7) :
    (N.filter (fun v => c v = a)).card = 2 := by
  have h := quota_count N c a
  have := boundary_others full a
  omega

omit [DecidableEq V] in
include best in
lemma quota_needs_repeat (full : ∀ b, ∃ u ∈ N, c u = b)
    (big : 14 ≤ R.card)
    (pair : (R.filter (fun v => c v = a)).card = 2)
    (hc : (R : Set V).Pairwise (fun v w => E v w → c v ≠ c w)) :
    7 ≤ N.card := by
  by_contra! small
  have bound (b : Fin 6) : (R.filter (fun v => c v = b)).card ≤ 2 := by
    rw [← pair]
    apply best c hc b
    obtain ⟨v, hv, cv⟩ := full b
    have pos := card_pos.mpr (show (N.filter (fun u => c u = b)).Nonempty from
      ⟨v, mem_filter.mpr ⟨hv, cv⟩⟩)
    have := quota_count N c b
    omega
  have total := sum_le_sum (s := univ) fun b _ => bound b
  have count : R.card = ∑ b, (R.filter (fun v => c v = b)).card :=
    card_eq_sum_card_fiberwise (f := c) (t := univ) (fun v _ => mem_univ _)
  rw [← count, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at total
  omega

end Reserve

section PairSwap

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {S : Finset V}
    {x : V} (sym : ∀ v w, E v w → E w v)
    (refl : ∀ v, E v v)
    [DecidableRel E]
    (few : ((S.erase x).filter (E x)).card ≤ 7)
    (top : ∀ d : V → Fin 6,
      (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
      ∀ b, (((S.erase x).filter (E x)).filter (fun v => d v ≠ b)).card ≤ 5 →
        ((S.erase x).filter (fun v => d v = b)).card ≤ 2)
    {c : V → Fin 6}
    (proper : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    {p q : V}
    (hp : p ∈ (S.erase x).filter (E x))
    (hq : q ∈ (S.erase x).filter (E x))
    (pq : p ≠ q) (same : c p = c q)

include few top proper hp hq pq same in
lemma repeated_pair :
    (((S.erase x).filter (E x)).filter (fun v => c v ≠ c p)).card ≤ 5 ∧
    ((S.erase x).filter (fun v => c v = c p)).card = 2 := by
  let N := (S.erase x).filter (E x)
  have two (D : Finset V) (pd : p ∈ D) (qd : q ∈ D) :
      2 ≤ (D.filter (fun v => c v = c p)).card := by
    by_contra! h
    exact pq (card_le_one.mp (Nat.le_of_lt_succ h) p (mem_filter.mpr ⟨pd, rfl⟩)
      q (mem_filter.mpr ⟨qd, same.symm⟩))
  have small : (N.filter (fun v => c v ≠ c p)).card ≤ 5 := by
    have s : N.card ≤ 7 := few
    have lo := two N hp hq
    have count := quota_count N c (c p)
    omega
  exact ⟨small, le_antisymm (top c proper _ small)
    (two _ (mem_filter.mp hp).1 (mem_filter.mp hq).1)⟩

include sym refl few top proper hp hq pq same in
/-- When no admissible class exceeds two, any repeated boundary pair
dominates the entire graph, including after an exchange. -/
lemma repeated_covers (v : V) (hv : v ∈ S) : E v p ∨ E v q := by
  by_cases h : v = x
  · subst v; exact .inl (mem_filter.mp hp).2
  have hr := mem_erase.mpr ⟨h, hv⟩
  obtain ⟨ok, two⟩ := repeated_pair few top proper hp hq pq same
  have only := mate_only (mem_filter.mp hp).1 (mem_filter.mp hq).1 pq.symm same.symm two
  have hit (u) (hu : u ∈ S.erase x) (cu : c u = c p) (e : E v u) : E v p ∨ E v q := by
    rcases only u hu cu with rfl | rfl
    · exact .inr e
    · exact .inl e
  by_cases eq : c v = c p
  · exact hit v hr eq (refl _)
  obtain ⟨u, hu, cu, e⟩ := reserve_dominates sym proper ok
    (fun d hd b hb => (top d hd b hb).trans two.ge) v hr eq
  exact hit u hu cu e

include sym refl few top proper hp hq pq same in
/-- If a boundary carrier w touches p, and no vertex of its color touches
both p and q, swap p and its contacts of that color. The new repeated
boundary pair is w,q. -/
lemma switch_pair {w : V} (hw : w ∈ (S.erase x).filter (E x))
    (ne : c w ≠ c p) (wp : E w p)
    (split : ∀ v ∈ S.erase x, c v = c w → E v p → ¬ E v q) :
    ∀ v ∈ S, E v w ∨ E v q := by
  let R := S.erase x
  let U := insert p (R.filter (fun v => c v = c w ∧ E v p))
  let d v := if v ∈ U then Equiv.swap (c p) (c w) (c v) else c v
  obtain ⟨_, two⟩ := repeated_pair few top proper hp hq pq same
  have only := mate_only (mem_filter.mp hp).1 (mem_filter.mp hq).1 pq.symm same.symm two
  have qu : q ∉ U := by
    simp [U, pq.symm, ← same, ne.symm]
  have mix (u) (hu : u ∈ R) (v) (hv : v ∈ R) (e : E u v)
      (cu : c u = c p) (cv : c v = c w) : u ∈ U ↔ v ∈ U := by
    rcases only u hu cu with rfl | rfl
    · have nv : v ∉ U := by
        intro h
        rcases mem_insert.mp h with vp | h
        · exact ne (cv.symm.trans (congrArg c vp))
        exact split v hv cv (mem_filter.mp h).2.2 (sym _ _ e)
      exact iff_of_false qu nv
    exact iff_of_true (mem_insert_self _ _)
      (mem_insert_of_mem (mem_filter.mpr ⟨hv, cv, sym _ _ e⟩))
  have hd : (R : Set V).Pairwise (fun u v => E u v → d u ≠ d v) := by
    apply OMA.R_mo_143656_R2_H2_R1.exchange_proper R E c (c p) (c w)
      (↑U : Set V) proper
    intro u hu v hv e cu cv
    have same_mem (eq : c u = c v) : u ∈ U ↔ v ∈ U := by
      have vu : u = v := Classical.byContradiction fun n => proper hu hv n e eq
      rw [vu]
    rcases cu with cu | cu <;> rcases cv with cv | cv
    · exact same_mem (cu.trans cv.symm)
    · exact mix u hu v hv e cu cv
    · exact (mix v hv u hu (sym _ _ e) cv cu).symm
    · exact same_mem (cu.trans cv.symm)
  have wu : w ∈ U := mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hw).1, rfl, wp⟩)
  have wq : w ≠ q := fun h => ne ((congrArg c h).trans same.symm)
  have cd : d w = d q := by
    simp only [d, if_pos wu, if_neg qu, Equiv.swap_apply_right, same]
  exact repeated_covers sym refl few top hd hw hq wq cd

end PairSwap

section Cover

variable {V : Type} [DecidableEq V] {E : V → V → Prop} [DecidableRel E]
    {L : Fin 3 → V → V} {S : Finset V}
    (edge : ∀ v w, E v w ↔ ∃ i, L i v = L i w)
    (cap : ∀ h y, (S.filter (fun v => L h v = L h y)).card ≤ 4)
    (lin : ∀ v ∈ S, ∀ w ∈ S, ∀ h l, h ≠ l →
      L h v = L h w → L l v = L l w → v = w)
    (bound : ∀ v ∈ S, ∀ h,
      ((S.erase v).filter (E v)).card ≤ (S.filter (fun u => L h u = L h v)).card + 5)
    (big : 15 ≤ S.card)
    {x p q : V} (hx : x ∈ S)
    (hp : p ∈ (S.erase x).filter (E x))
    (hq : q ∈ (S.erase x).filter (E x))
    (apart : ¬ E p q)
    (cover : ∀ v ∈ S, E v p ∨ E v q)

omit [DecidableEq V] [DecidableRel E] in
include edge in
lemma reverse_edge (v w : V) (e : E v w) : E w v := by
  obtain ⟨h, eh⟩ := (edge _ _).mp e
  exact (edge _ _).mpr ⟨h, eh.symm⟩

include edge in
lemma closed_size (u : V) (hu : u ∈ S) :
    (S.filter (fun v => E v u)).card = ((S.erase u).filter (E u)).card + 1 := by
  have eq : (S.filter (fun v => E v u)).erase u = (S.erase u).filter (E u) := by
    ext v
    rw [mem_erase, mem_filter, mem_filter, mem_erase]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, reverse_edge edge _ _ h.2.2⟩,
      fun h => ⟨h.1.1, h.1.2, reverse_edge edge _ _ h.2⟩⟩
  have mem : u ∈ S.filter (fun v => E v u) :=
    mem_filter.mpr ⟨hu, (edge _ _).mpr ⟨0, rfl⟩⟩
  rw [← eq, card_erase_of_mem mem]
  have := card_pos.mpr (show (S.filter (fun v => E v u)).Nonempty from ⟨u, mem⟩)
  omega

include edge cover hp hq in
lemma cover_count :
    let C := S.filter (fun v => E v p ∧ E v q)
    S.card + C.card =
      ((S.erase p).filter (E p)).card + ((S.erase q).filter (E q)).card + 2 := by
  intro C
  let A := S.filter (fun v => E v p)
  let B := S.filter (fun v => E v q)
  have un : A ∪ B = S := by
    apply Subset.antisymm (union_subset (filter_subset _ _) (filter_subset _ _))
    intro v hv
    rcases cover v hv with e | e
    · exact mem_union_left _ (mem_filter.mpr ⟨hv, e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv, e⟩)
  have inter : A ∩ B = C := by
    ext v
    simp only [A, B, C, mem_inter, mem_filter]
    tauto
  have h := card_union_add_card_inter A B
  rw [un, inter, closed_size edge p (mem_of_mem_erase (mem_filter.mp hp).1),
    closed_size edge q (mem_of_mem_erase (mem_filter.mp hq).1)] at h
  omega

include edge cap lin bound big hx hp hq apart cover in
/-- If p and w both form dominating pairs with q, their common neighbors
include x and every vertex missing q except p and w. Even at order
fifteen this forces equality in both the degree and the common bound. -/
lemma tight_switch {w : V} (hw : w ∈ (S.erase x).filter (E x))
    (pw : p ≠ w) (wq : ¬ E w q)
    (other : ∀ v ∈ S, E v w ∨ E v q) :
    ((S.erase q).filter (E q)).card = 9 ∧
      ∀ h, L h p = L h w → (S.filter (fun v => L h v = L h p)).card = 4 := by
  let D := S.filter (fun v => ¬ E v q)
  let T := insert x D
  have ps := mem_of_mem_erase (mem_filter.mp hp).1
  have qs := mem_of_mem_erase (mem_filter.mp hq).1
  have ws := mem_of_mem_erase (mem_filter.mp hw).1
  have pd : p ∈ D := mem_filter.mpr ⟨ps, apart⟩
  have wd : w ∈ D := mem_filter.mpr ⟨ws, wq⟩
  have xd : x ∉ D := fun h => (mem_filter.mp h).2 (mem_filter.mp hq).2
  have wmem : w ∈ T.erase p :=
    mem_erase.mpr ⟨pw.symm, mem_insert_of_mem wd⟩
  have pmem : p ∈ T := mem_insert_of_mem pd
  let C := ((S.erase p).erase w).filter (fun v => E p v ∧ E w v)
  have sub : (T.erase p).erase w ⊆ C := by
    intro v hv
    obtain ⟨vw, hv⟩ := mem_erase.mp hv
    obtain ⟨vp, vt⟩ := mem_erase.mp hv
    have h : v ∈ S ∧ E v p ∧ E v w := by
      rcases mem_insert.mp vt with rfl | hd
      · exact ⟨hx, (mem_filter.mp hp).2, (mem_filter.mp hw).2⟩
      obtain ⟨vs, miss⟩ := mem_filter.mp hd
      exact ⟨vs, (cover v vs).resolve_right miss, (other v vs).resolve_right miss⟩
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨vw, mem_erase.mpr ⟨vp, h.1⟩⟩,
      reverse_edge edge _ _ h.2.1, reverse_edge edge _ _ h.2.2⟩
  have le := card_le_card sub
  rw [card_erase_of_mem wmem, card_erase_of_mem pmem, card_insert_of_notMem xd] at le
  have total : ((S.erase q).filter (E q)).card + 1 + D.card = S.card := by
    rw [← closed_size edge q qs]
    exact card_filter_add_card_filter_not (fun v => E v q)
  have mx : ((S.erase q).filter (E q)).card ≤ 9 := by
    have h := bound q qs 0
    have := cap 0 q
    omega
  have full (i) (hi : L i p = L i w) :
      ((S.erase q).filter (E q)).card = 9 ∧
      (S.filter (fun v => L i v = L i p)).card = 4 := by
    have f : C.card ≤ (S.filter (fun v => L i v = L i p)).card :=
      common_by_fiber edge lin ps ws pw.symm i hi
    have := cap i p
    omega
  obtain ⟨h, hh⟩ := (edge _ _).mp ((other p ps).resolve_right apart)
  exact ⟨(full h hh).1, fun i hi => (full i hi).2⟩

end Cover

section Two

variable {V : Type} [DecidableEq V] {E : V → V → Prop} [DecidableRel E]
    {L : Fin 3 → V → V} {S : Finset V}
    (edge : ∀ v w, E v w ↔ ∃ i, L i v = L i w)
    (cap : ∀ h y, (S.filter (fun v => L h v = L h y)).card ≤ 4)
    (lin : ∀ v ∈ S, ∀ w ∈ S, ∀ h l, h ≠ l →
      L h v = L h w → L l v = L l w → v = w)
    (bound : ∀ v ∈ S, ∀ h,
      ((S.erase v).filter (E v)).card ≤ (S.filter (fun u => L h u = L h v)).card + 5)
    (big : 15 ≤ S.card)
    {x : V} (hx : x ∈ S)
    (few : ((S.erase x).filter (E x)).card ≤ 7)
    (top : ∀ d : V → Fin 6,
      (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
      ∀ b, (((S.erase x).filter (E x)).filter (fun v => d v ≠ b)).card ≤ 5 →
        ((S.erase x).filter (fun v => d v = b)).card ≤ 2)
    {c : V → Fin 6}
    (proper : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (full : ∀ b, ∃ u ∈ (S.erase x).filter (E x), c u = b)

include edge cap lin bound big hx few top proper full in
/-- Two different colors must be absent from the common neighbors of
the repeated pair other than x. They both give switches with the same
fixed endpoint. This would violate the matching between two sides at x. -/
lemma exclude_short_pair {p q : V}
    (hp : p ∈ (S.erase x).filter (E x)) (hq : q ∈ (S.erase x).filter (E x))
    (pq : p ≠ q) (same : c p = c q)
    {i : Fin 3} (pi : L i p = L i x)
    (short : (S.filter (fun v => L i v = L i x)).card ≤ 3) : False := by
  let N := (S.erase x).filter (E x)
  let C := S.filter (fun v => E v p ∧ E v q)
  let J := univ.erase (c p) \ (C.erase x).image c
  have sym := reverse_edge edge
  have refl : ∀ v, E v v := fun v => (edge _ _).mpr ⟨0, rfl⟩
  have ps := mem_of_mem_erase (mem_filter.mp hp).1
  have qs := mem_of_mem_erase (mem_filter.mp hq).1
  have apart : ¬ E p q :=
    fun e => proper (mem_filter.mp hp).1 (mem_filter.mp hq).1 pq e same
  have cover := repeated_covers sym refl few top proper hp hq pq same
  have dp : ((S.erase p).filter (E p)).card ≤ 8 := by
    have h := bound p ps i
    rw [pi] at h
    omega
  have dq : ((S.erase q).filter (E q)).card ≤ 9 :=
    (bound q qs 0).trans (Nat.add_le_add_right (cap 0 q) 5)
  have xc : x ∈ C := mem_filter.mpr ⟨hx, (mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
  have missing : 1 < J.card := by
    have sum : S.card + C.card =
        ((S.erase p).filter (E p)).card + ((S.erase q).filter (E q)).card + 2 :=
      cover_count edge hp hq cover
    have le : ((C.erase x).image c).card ≤ (C.erase x).card := card_image_le
    rw [card_erase_of_mem xc] at le
    have all := card_sdiff_add_card_inter (univ.erase (c p)) ((C.erase x).image c)
    have inter : (univ.erase (c p) ∩ (C.erase x).image c).card ≤ ((C.erase x).image c).card :=
      card_le_card inter_subset_right
    have g : (univ.erase (c p)).card = 5 := by simp
    dsimp only [J]
    omega
  obtain ⟨k, kq⟩ := (edge q x).mp (sym _ _ (mem_filter.mp hq).2)
  have pk : L k p ≠ L k x := fun e => apart ((edge _ _).mpr ⟨k, e.trans kq.symm⟩)
  have ik : i ≠ k := by rintro rfl; exact pk pi
  obtain ⟨l, il, kl⟩ := (by decide :
    ∀ i k : Fin 3, i ≠ k → ∃ l, i ≠ l ∧ k ≠ l) i k ik
  have pl : L l p ≠ L l x := fun h =>
    ne_of_mem_erase (mem_filter.mp hp).1 (lin p ps x hx i l il pi h)
  have force (b) (hb : b ∈ J) :
      ∃ w ∈ S, c w = b ∧ L i w ≠ L i x ∧ L l w = L l x ∧ E p w := by
    obtain ⟨ba, out⟩ := mem_sdiff.mp hb
    have ne := ne_of_mem_erase ba
    obtain ⟨w, hw, cw⟩ := full b
    have ws := mem_of_mem_erase (mem_filter.mp hw).1
    have split (v) (hv : v ∈ S.erase x) (eq : c v = c w) (ep : E v p) (eq' : E v q) :
        False :=
      out (mem_image.mpr ⟨v, mem_erase.mpr ⟨ne_of_mem_erase hv,
        mem_filter.mpr ⟨mem_of_mem_erase hv, ep, eq'⟩⟩, eq.trans cw⟩)
    have wp : c w ≠ c p := fun h => ne (cw.symm.trans h)
    have wq : c w ≠ c q := fun h => wp (h.trans same.symm)
    have away : ¬ E w q := by
      intro e
      have other := switch_pair sym refl few top proper hq hp pq.symm same.symm hw wq e
        (fun v hv eq eq' ep => split v hv eq ep eq')
      have tall := tight_switch edge cap lin bound big hx hq hp
        (fun ep => apart (sym _ _ ep)) (fun v hv => (cover v hv).symm)
        hw (fun h => wq (congrArg c h.symm))
        (fun ep => split w (mem_filter.mp hw).1 rfl ep e) other
      omega
    have ep := (cover w ws).resolve_right away
    have other := switch_pair sym refl few top proper hp hq pq same hw wp ep split
    have tall := tight_switch edge cap lin bound big hx hp hq apart cover
      hw (fun h => wp (congrArg c h.symm)) away other
    have wi : L i w ≠ L i x := by
      intro wi
      have h := tall.2 i (pi.trans wi.symm)
      rw [pi] at h
      omega
    refine ⟨w, ws, cw, wi, ?_, sym _ _ ep⟩
    obtain ⟨h, eh⟩ := (edge w x).mp (sym _ _ (mem_filter.mp hw).2)
    have hi : h ≠ i := by rintro rfl; exact wi eh
    have hk : h ≠ k := by rintro rfl; exact away ((edge _ _).mpr ⟨_, eh.trans kq.symm⟩)
    have : h = l := by omega
    exact this ▸ eh
  obtain ⟨b, hb, d, hd, bd⟩ := one_lt_card.mp missing
  obtain ⟨v, hv, cv, vi, vl, ev⟩ := force b hb
  obtain ⟨w, hw, cw, wi, wl, ew⟩ := force d hd
  have eq := cross_matching edge lin hv hw il pi pl vi vl wi wl ev ew
  exact bd (cv.symm.trans ((congrArg c eq).trans cw))

include edge cap lin bound big hx few proper full in
/-- A maximum admissible class has at least three members. -/
lemma large_reserve {a : Fin 6}
    (shape : ((S.erase x).filter (E x)).card ≤ 6 ∨
      ∃ i j, i ≠ j ∧ (S.filter (fun v => L i v = L i x)).card ≤ 3 ∧
        (S.filter (fun v => L j v = L j x)).card ≤ 3)
    (quota : (((S.erase x).filter (E x)).filter (fun v => c v ≠ a)).card ≤ 5)
    (best : ∀ d : V → Fin 6,
      (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
      ∀ b, (((S.erase x).filter (E x)).filter (fun v => d v ≠ b)).card ≤ 5 →
        ((S.erase x).filter (fun v => d v = b)).card ≤ ((S.erase x).filter (fun v => c v = a)).card)
    (two : 2 ≤ ((S.erase x).filter (fun v => c v = a)).card) :
    3 ≤ ((S.erase x).filter (fun v => c v = a)).card := by
  by_contra! tiny
  have pair := le_antisymm (Nat.le_of_lt_succ tiny) two
  have n : 14 ≤ (S.erase x).card := by rw [card_erase_of_mem hx]; omega
  have seven := le_antisymm few (quota_needs_repeat best full n pair proper)
  obtain ⟨i, j, ij, si, sj⟩ := shape.resolve_left (by omega)
  have repeated := quota_twice quota full seven
  obtain ⟨p, hp, q, hq, pq⟩ := one_lt_card.mp (show 1 <
    (((S.erase x).filter (E x)).filter (fun v => c v = a)).card by omega)
  obtain ⟨hp, cp⟩ := mem_filter.mp hp
  obtain ⟨hq, cq⟩ := mem_filter.mp hq
  have same := cp.trans cq.symm
  obtain ⟨h, ph⟩ := (edge p x).mp (reverse_edge edge _ _ (mem_filter.mp hp).2)
  obtain ⟨k, qk⟩ := (edge q x).mp (reverse_edge edge _ _ (mem_filter.mp hq).2)
  have hk : h ≠ k := by
    rintro rfl
    exact proper (mem_filter.mp hp).1 (mem_filter.mp hq).1 pq
      ((edge _ _).mpr ⟨_, ph.trans qk.symm⟩) same
  rw [pair] at best
  have exclude := @exclude_short_pair V _ E _ L S edge cap lin bound big x hx few best c proper full
  rcases (show h = i ∨ h = j ∨ k = i ∨ k = j by omega) with rfl | rfl | rfl | rfl
  · exact exclude hp hq pq same ph si
  · exact exclude hp hq pq same ph sj
  · exact exclude hq hp pq.symm same.symm qk si
  · exact exclude hq hp pq.symm same.symm qk sj

end Two

section Descent

variable {V : Type} [DecidableEq V] {E : V → V → Prop}
    {S A D T : Finset V} {x : V} {c : V → Fin 6} {a : Fin 6}

/-- Deleting one independent set saves a color, in either direction. -/
lemma paint_class (ind : (A : Set V).Pairwise (fun v w => ¬ E v w))
    {d : V → Fin 5} (hd : (↑(S \ A) : Set V).Pairwise (fun v w => E v w → d v ≠ d w)) :
    let f := fun v => if v ∈ A then Fin.last 5 else (d v).castSucc
    (S : Set V).Pairwise (fun v w => E v w → f v ≠ f w) := by
  dsimp only
  intro v hv w hw ne e
  split <;> split
  · exact (ind ‹v ∈ A› ‹w ∈ A› ne e).elim
  · exact (Fin.castSucc_lt_last _).ne.symm
  · exact (Fin.castSucc_lt_last _).ne
  exact Fin.castSucc_injective _ |>.ne
    (hd (mem_sdiff.mpr ⟨hv, ‹v ∉ A›⟩) (mem_sdiff.mpr ⟨hw, ‹w ∉ A›⟩) ne e)

lemma drop_class
    (proper : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (a : Fin 6) :
    let A := (S.erase x).filter (fun v => c v = a)
    ∃ d : V → Fin 5, (↑((S \ A).erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) := by
  intro A
  have pre (v : V) : ∃ i : Fin 5, c v ≠ a → a.succAbove i = c v := by
    by_cases h : c v = a
    · exact ⟨0, fun n => (n h).elim⟩
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h
    exact ⟨i, fun _ => hi⟩
  choose d hd using pre
  have prior (v) (hv : v ∈ (S \ A).erase x) : v ∈ S.erase x ∧ a.succAbove (d v) = c v := by
    obtain ⟨ne, h⟩ := mem_erase.mp hv
    obtain ⟨vs, out⟩ := mem_sdiff.mp h
    have hr := mem_erase.mpr ⟨ne, vs⟩
    exact ⟨hr, hd v (fun eq => out (mem_filter.mpr ⟨hr, eq⟩))⟩
  refine ⟨d, ?_⟩
  intro v hv w hw ne e eq
  obtain ⟨vr, cv⟩ := prior v hv
  obtain ⟨wr, cw⟩ := prior w hw
  exact proper vr wr ne e (cv.symm.trans ((congrArg a.succAbove eq).trans cw))

/-- A smallest non-five-colorable subset contains the puncture and has
the full set of its five remaining neighbors. -/
lemma critical_five [DecidableRel E] (sym : ∀ v w, E v w → E w v)
    (bad : ¬ ∃ f : V → Fin 5, (D : Set V).Pairwise (fun v w => E v w → f v ≠ f w))
    (good : ∃ d : V → Fin 5, (↑(D.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w))
    (few : ((D.erase x).filter (E x)).card ≤ 5)
    (high : ∀ v ∈ D, ((D.erase v).filter (E v)).card ≤ 8) :
    ∃ T ⊆ D, x ∈ T ∧ ((T.erase x).filter (E x)).card = 5 ∧
      (∀ v ∈ T, 5 ≤ ((T.erase v).filter (E v)).card ∧ ((T.erase v).filter (E v)).card ≤ 8) ∧
      (∀ v ∈ T, ∃ d : V → Fin 5, (↑(T.erase v) : Set V).Pairwise (fun u w => E u w → d u ≠ d w)) ∧
      ¬ ∃ f : V → Fin 5, (T : Set V).Pairwise (fun v w => E v w → f v ≠ f w) := by
  classical
  let C := D.powerset.filter (fun U : Finset V =>
    ¬ ∃ f : V → Fin 5, (U : Set V).Pairwise (fun v w => E v w → f v ≠ f w))
  obtain ⟨T, ht, minT⟩ := exists_min_image C card
    ⟨D, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), bad⟩⟩
  obtain ⟨sub, fail⟩ := mem_filter.mp ht
  have td := mem_powerset.mp sub
  have xt : x ∈ T := by
    by_contra miss
    obtain ⟨d, hd⟩ := good
    have incl : T ⊆ D.erase x := fun v hv =>
      mem_erase.mpr ⟨fun eq => miss (eq ▸ hv), td hv⟩
    exact fail ⟨d, fun _ hv _ hw => hd (incl hv) (incl hw)⟩
  have punct (v) (hv : v ∈ T) :
      ∃ d : V → Fin 5, (↑(T.erase v) : Set V).Pairwise (fun u w => E u w → d u ≠ d w) := by
    by_contra no
    have mem : T.erase v ∈ C := mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans td), no⟩
    exact (not_lt.mpr (minT _ mem)) (card_erase_lt_of_mem hv)
  have near (v) : ((T.erase v).filter (E v)).card ≤ ((D.erase v).filter (E v)).card :=
    card_le_card (filter_subset_filter _ (erase_subset_erase v td))
  have low (v) (hv : v ∈ T) : 5 ≤ ((T.erase v).filter (E v)).card := by
    obtain ⟨d, hd⟩ := punct v hv
    have sub : univ ⊆ ((T.erase v).filter (E v)).image d := by
      intro b _
      obtain ⟨u, hu, e, eq⟩ := boundary_full sym fail hd b
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, e⟩, eq⟩
    simpa using (card_le_card sub).trans card_image_le
  exact ⟨T, td, xt, le_antisymm ((near x).trans few) (low x xt),
    fun v hv => ⟨low v hv, (near v).trans (high v (td hv))⟩, punct, fail⟩

end Descent

section Remove

variable {V : Type} [DecidableEq V] {E : V → V → Prop} [DecidableRel E]
    {S : Finset V} {x : V} {c : V → Fin 6} {a : Fin 6}

/-- Removing the maximum admissible class strictly lowers every surviving
degree. The deletion coloring on the rest gives a critical core through x. -/
lemma smaller_core (sym : ∀ v w, E v w → E w v)
    (high : ∀ v ∈ S, ((S.erase v).filter (E v)).card ≤ 9)
    (bad : ¬ ∃ f : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → f v ≠ f w))
    (proper : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (full : ∀ b, ∃ u ∈ (S.erase x).filter (E x), c u = b)
    (quota : (((S.erase x).filter (E x)).filter (fun v => c v ≠ a)).card ≤ 5)
    (best : ∀ d : V → Fin 6,
      (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) →
      ∀ b, (((S.erase x).filter (E x)).filter (fun v => d v ≠ b)).card ≤ 5 →
        ((S.erase x).filter (fun v => d v = b)).card ≤ ((S.erase x).filter (fun v => c v = a)).card)
    (large : 3 ≤ ((S.erase x).filter (fun v => c v = a)).card) :
    ∃ (A T : Finset V), A ⊆ S.erase x ∧ 3 ≤ A.card ∧
      (A : Set V).Pairwise (fun v w => ¬ E v w) ∧
      (∀ v ∈ S \ A, ∃ u ∈ A, E v u) ∧
      (∃ d : V → Fin 5, (↑((S \ A).erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w)) ∧
      (∀ B ⊆ S.erase x, (B : Set V).Pairwise (fun v w => ¬ E v w) →
        (((S \ B).erase x).filter (E x)).card ≤ 5 →
        (∃ d : V → Fin 5, (↑((S \ B).erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w)) →
        B.card ≤ A.card) ∧
      T ⊆ S \ A ∧ T.card + 3 ≤ S.card ∧
      (T.erase x).filter (E x) = ((S \ A).erase x).filter (E x) ∧
      x ∈ T ∧ ((T.erase x).filter (E x)).card = 5 ∧
      (∀ v ∈ T, 5 ≤ ((T.erase v).filter (E v)).card ∧ ((T.erase v).filter (E v)).card ≤ 8) ∧
      (∀ v ∈ T, ∃ d : V → Fin 5, (↑(T.erase v) : Set V).Pairwise (fun u w => E u w → d u ≠ d w)) ∧
      ¬ ∃ f : V → Fin 5, (T : Set V).Pairwise (fun v w => E v w → f v ≠ f w) := by
  let A := (S.erase x).filter (fun v => c v = a)
  let D := S \ A
  have asub : A ⊆ S.erase x := filter_subset _ _
  have ind : (A : Set V).Pairwise (fun v w => ¬ E v w) := by
    intro v hv w hw ne e
    exact proper (asub hv) (asub hw) ne e
      ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm)
  have dominates (v) (hv : v ∈ D) : ∃ u ∈ A, E v u := by
    by_cases vx : v = x
    · subst v
      obtain ⟨u, hu, cu⟩ := full a
      exact ⟨u, mem_filter.mpr ⟨(mem_filter.mp hu).1, cu⟩, (mem_filter.mp hu).2⟩
    obtain ⟨vs, out⟩ := mem_sdiff.mp hv
    have hr := mem_erase.mpr ⟨vx, vs⟩
    obtain ⟨u, hu, cu, e⟩ := reserve_dominates sym proper quota best v hr
      (fun h => out (mem_filter.mpr ⟨hr, h⟩))
    exact ⟨u, mem_filter.mpr ⟨hu, cu⟩, e⟩
  have lowered (v) (hv : v ∈ D) : ((D.erase v).filter (E v)).card ≤ 8 := by
    obtain ⟨u, hu, e⟩ := dominates v hv
    have strict : (D.erase v).filter (E v) ⊂ (S.erase v).filter (E v) := by
      refine ⟨filter_subset_filter _ (erase_subset_erase v sdiff_subset), ?_⟩
      intro back
      have uv : u ≠ v := by rintro rfl; exact (mem_sdiff.mp hv).2 hu
      have h := back (mem_filter.mpr ⟨mem_erase.mpr ⟨uv, mem_of_mem_erase (asub hu)⟩, e⟩)
      exact (mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp h).1)).2 hu
    have lt := card_lt_card strict
    have := high v (mem_sdiff.mp hv).1
    omega
  have few : ((D.erase x).filter (E x)).card ≤ 5 := by
    refine le_trans (card_le_card ?_) quota
    intro v hv
    obtain ⟨h, e⟩ := mem_filter.mp hv
    obtain ⟨vx, hd⟩ := mem_erase.mp h
    obtain ⟨vs, out⟩ := mem_sdiff.mp hd
    have vr := mem_erase.mpr ⟨vx, vs⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨vr, e⟩, fun eq => out (mem_filter.mpr ⟨vr, eq⟩)⟩
  have fail : ¬ ∃ f : V → Fin 5, (D : Set V).Pairwise (fun v w => E v w → f v ≠ f w) :=
    fun ⟨_, hd⟩ => bad ⟨_, paint_class ind hd⟩
  obtain ⟨T, td, rest⟩ := critical_five sym fail (drop_class proper a) few lowered
  have size : T.card + 3 ≤ S.card := by
    have am := card_sdiff_add_card_eq_card (asub.trans (erase_subset _ _))
    exact (Nat.add_le_add (card_le_card td) large).trans am.le
  have keeps : (T.erase x).filter (E x) = (D.erase x).filter (E x) :=
    eq_of_subset_of_card_le (filter_subset_filter _ (erase_subset_erase x td))
      (few.trans rest.2.1.ge)
  refine ⟨A, T, asub, large, ind, dominates, drop_class proper a, ?_, td, size, keeps, rest⟩
  intro B bs ib nb ok
  obtain ⟨d, hd⟩ := ok
  have eq : (S \ B).erase x = S.erase x \ B := by ext; simp [and_assoc]
  rw [eq] at hd nb
  let f v := if v ∈ B then Fin.last 5 else (d v).castSucc
  have eligible : (((S.erase x).filter (E x)).filter (fun v => f v ≠ Fin.last 5)).card ≤ 5 := by
    refine le_trans (card_le_card ?_) nb
    intro v hv
    obtain ⟨h, n⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp h).1,
      fun vb => n (by simp [f, vb])⟩, (mem_filter.mp h).2⟩
  refine le_trans (card_le_card ?_) (best f (paint_class ib hd) _ eligible)
  exact fun v hv => mem_filter.mpr ⟨bs hv, by simp [f, hv]⟩

end Remove

section Completion

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {T : Finset V}
    {L : Fin 3 → V → V}
    (edge : ∀ v w, E v w ↔ ∃ i, L i v = L i w)
    (cap : ∀ h y, (T.filter (fun v => L h v = L h y)).card ≤ 4)
    (lin : ∀ v ∈ T, ∀ w ∈ T, ∀ h l, h ≠ l →
      L h v = L h w → L l v = L l w → v = w)

omit [DecidableEq V] in
include edge lin in
/-- Within a neighborhood, a vertex on a different side cannot see both
members of a pair on the same side. -/
lemma side_forced {u y z r : V} (hu : u ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (yu : y ≠ u) (zu : z ≠ u) (yz : y ≠ z)
    {i : Fin 3} (yi : L i y = L i u) (zi : L i z = L i u)
    (ru : E r u) (ry : E r y) (rz : E r z) : L i r = L i u := by
  by_contra off
  obtain ⟨j, rj⟩ := (edge _ _).mp ru
  have ji : j ≠ i := by rintro rfl; exact off rj
  have yj : L j y ≠ L j u := fun h => yu (lin y hy u hu j i ji h yi)
  have zj : L j z ≠ L j u := fun h => zu (lin z hz u hu j i ji h zi)
  exact yz (cross_matching edge lin hy hz ji rj off yj yi zj zi ry rz)

include edge cap lin in
/-- Every triangle extends to at most one four-clique. If the triangle
is on a single fiber, that fiber has only one slot left. Otherwise a
fourth vertex is forced onto the third side. -/
lemma triangle_completion {u y z r s : V}
    (hu : u ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hr : r ∈ T) (hs : s ∈ T)
    (yu : y ≠ u) (zu : z ≠ u) (yz : y ≠ z)
    (ru : r ≠ u) (ry : r ≠ y) (rz : r ≠ z)
    (su : s ≠ u) (sy : s ≠ y) (sz : s ≠ z)
    (ey : E y u) (ez : E z u) (eyz : E y z)
    (eru : E r u) (ery : E r y) (erz : E r z)
    (esu : E s u) (esy : E s y) (esz : E s z) : r = s := by
  have sym := reverse_edge edge
  obtain ⟨i, yi⟩ := (edge _ _).mp ey
  obtain ⟨j, zj⟩ := (edge _ _).mp ez
  by_cases ij : i = j
  · subst j
    have ri := side_forced edge lin hu hy hz yu zu yz yi zj eru ery erz
    have si := side_forced edge lin hu hy hz yu zu yz yi zj esu esy esz
    let F := T.filter (fun v => L i v = L i u)
    have um : u ∈ F := mem_filter.mpr ⟨hu, rfl⟩
    have ym : y ∈ F.erase u := mem_erase.mpr ⟨yu, mem_filter.mpr ⟨hy, yi⟩⟩
    have zm : z ∈ (F.erase u).erase y :=
      mem_erase.mpr ⟨yz.symm, mem_erase.mpr ⟨zu, mem_filter.mpr ⟨hz, zj⟩⟩⟩
    have one : (((F.erase u).erase y).erase z).card ≤ 1 := by
      rw [card_erase_of_mem zm, card_erase_of_mem ym, card_erase_of_mem um]
      have : F.card ≤ 4 := cap _ _
      omega
    exact card_le_one.mp one r (mem_erase.mpr ⟨rz, mem_erase.mpr ⟨ry, mem_erase.mpr
      ⟨ru, mem_filter.mpr ⟨hr, ri⟩⟩⟩⟩) s (mem_erase.mpr ⟨sz, mem_erase.mpr ⟨sy,
        mem_erase.mpr ⟨su, mem_filter.mpr ⟨hs, si⟩⟩⟩⟩)
  have yj : L j y ≠ L j u := fun h => yu (lin y hy u hu i j ij yi h)
  have zi : L i z ≠ L i u := fun h => zu (lin z hz u hu i j ij h zj)
  obtain ⟨k, ik, jk⟩ := (by decide :
    ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k) i j ij
  have force (v) (hv : v ∈ T) (vu : v ≠ u) (vy : v ≠ y) (vz : v ≠ z)
      (eu : E v u) (evy : E v y) (evz : E v z) : L i v ≠ L i u ∧ L k v = L k u := by
    have ni : L i v ≠ L i u := fun vi => zi
      (side_forced edge lin hu hv hy vu yu vy vi yi ez (sym _ _ evz) (sym _ _ eyz))
    have nj : L j v ≠ L j u := fun vj => yj
      (side_forced edge lin hu hv hz vu zu vz vj zj ey (sym _ _ evy) eyz)
    obtain ⟨l, vl⟩ := (edge _ _).mp eu
    have li : l ≠ i := by rintro rfl; exact ni vl
    have lj : l ≠ j := by rintro rfl; exact nj vl
    exact ⟨ni, (show l = k by omega) ▸ vl⟩
  obtain ⟨ri, rk⟩ := force r hr ru ry rz eru ery erz
  obtain ⟨si, sk⟩ := force s hs su sy sz esu esy esz
  have yk : L k y ≠ L k u := fun h => yu (lin y hy u hu i k ik yi h)
  exact cross_matching edge lin hr hs ik yi yk ri rk si sk (sym _ _ ery) (sym _ _ esy)

end Completion

section TwoHoles

variable {V : Type} [DecidableEq V] {E : V → V → Prop} [DecidableRel E]
    {T R : Finset V} {y u : V} {c : V → Fin 5} {a : Fin 5}
    (sym : ∀ v w, E v w → E w v)
    (bad : ¬ ∃ f : V → Fin 5, (T : Set V).Pairwise (fun v w => E v w → f v ≠ f w))
    (cover : ∀ v ∈ T, v ≠ y → v ≠ u → v ∈ R)
    (proper : (R : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (fresh : ∀ v ∈ R, c v ≠ a)

include sym bad cover proper fresh in
/-- Changing an independent subset of R to the spare hue allows us to
assign distinct colors to the two omitted vertices. -/
lemma recolor_two (b d : Fin 5) (bd : b ≠ d) (ba : b ≠ a)
    (no : d = a → ∀ v ∈ R, E y v → c v = b → ¬ E u v)
    (sep : ∀ v ∈ R, E y v → c v = b → ∀ w ∈ R, E u w → c w = d → ¬ E v w) : False := by
  let P v := (E y v ∧ c v = b) ∨ (E u v ∧ c v = d)
  let f v := if P v then a else c v
  have left (v) (_hv : v ∈ R) (e : E y v) : f v ≠ b := by
    dsimp only [f]
    split
    · exact ba.symm
    next h => exact fun eq => h (.inl ⟨e, eq⟩)
  have right (v) (hv : v ∈ R) (e : E u v) : f v ≠ d := by
    dsimp only [f]
    split
    next h =>
      intro eq
      rcases h with ⟨ey, cv⟩ | ⟨_, cv⟩
      · exact no eq.symm v hv ey cv e
      exact fresh v hv (cv.trans eq.symm)
    next h => exact fun eq => h (.inr ⟨e, eq⟩)
  have clean : (R : Set V).Pairwise (fun v w => E v w → f v ≠ f w) := by
    intro v hv w hw ne e
    have diff := proper hv hw ne e
    dsimp only [f]
    split <;> split
    · rcases ‹P v› with ⟨ey, cv⟩ | ⟨eu, cv⟩ <;>
        rcases ‹P w› with ⟨wy, cw⟩ | ⟨wu, cw⟩
      · exact (diff (cv.trans cw.symm)).elim
      · exact (sep v hv ey cv w hw wu cw e).elim
      · exact (sep w hw wy cw v hv eu cv (sym _ _ e)).elim
      · exact (diff (cv.trans cw.symm)).elim
    · exact (fresh w hw).symm
    · exact fresh v hv
    exact diff
  apply bad
  refine ⟨fun v => if v = y then b else if v = u then d else f v, ?_⟩
  intro v hv w hw ne e
  dsimp only
  split <;> split
  · exact (ne (‹v = y›.trans ‹w = y›.symm)).elim
  · split
    · exact bd
    next wu => exact (left w (cover w hw ‹w ≠ y› wu) (‹v = y› ▸ e)).symm
  · split
    · exact bd.symm
    split
    · exact (ne (‹v = u›.trans ‹w = u›.symm)).elim
    · exact (right w (cover w hw ‹w ≠ y› ‹w ≠ u›) (‹v = u› ▸ e)).symm
  · split
    · exact left v (cover v hv ‹v ≠ y› ‹v ≠ u›) (‹w = y› ▸ sym _ _ e)
    split
    · exact right v (cover v hv ‹v ≠ y› ‹v ≠ u›) (‹w = u› ▸ sym _ _ e)
    exact clean (cover v hv ‹v ≠ y› ‹v ≠ u›) (cover w hw ‹w ≠ y› ‹w ≠ u›) ne e

include sym bad cover proper fresh in
lemma common_rainbow (b : Fin 5) (ba : b ≠ a) :
    ∃ v ∈ R, E y v ∧ E u v ∧ c v = b := by
  by_contra no
  exact recolor_two sym bad cover proper fresh b a ba ba
    (fun _ v hv ev cv eu => no ⟨v, hv, ev, eu, cv⟩)
    (fun _ _ _ _ w hw _ cw => (fresh w hw cw).elim)

include sym bad cover proper fresh in
lemma solo_links {z : V} (hz : z ∈ R) (_ez : E y z)
    (solo : ∀ v ∈ R, E y v → c v = c z → v = z)
    (refl : ∀ v, E v v) :
    E u z ∧ ∀ b : Fin 5, b ≠ a → ∃ w ∈ R, E u w ∧ E z w ∧ c w = b := by
  obtain ⟨v, hv, ev, eu, cv⟩ := common_rainbow sym bad cover proper fresh (c z) (fresh z hz)
  have hit : E u z := solo v hv ev cv ▸ eu
  refine ⟨hit, ?_⟩
  intro b ba
  by_cases eq : c z = b
  · exact ⟨z, hz, hit, refl _, eq⟩
  by_contra no
  apply recolor_two sym bad cover proper fresh (c z) b eq (fresh z hz)
  · exact fun e => (ba e).elim
  intro p hp ep cp w hw ew cw e
  exact no ⟨w, hw, ew, solo p hp ep cp ▸ e, cw⟩

end TwoHoles

section Solo

variable {V : Type} [DecidableEq V] {E : V → V → Prop} [DecidableRel E]
    {R : Finset V} {y : V} {c : V → Fin 5} {a : Fin 5}

lemma solo_count (full : ∀ b, b ≠ a → ∃ v ∈ R, E y v ∧ c v = b)
    (fresh : ∀ v ∈ R, c v ≠ a) :
    let Y := R.filter (E y)
    let Z := Y.filter (fun z => ∀ v ∈ R, E y v → c v = c z → v = z)
    8 ≤ Y.card + Z.card := by
  intro Y Z
  let F t b := Finset.filter (fun v => c v = b) t
  have one (b) (hb : b ∈ univ.erase a) : 2 ≤ (F Y b).card + (F Z b).card := by
    obtain ⟨z, hz, ey, cz⟩ := full b (ne_of_mem_erase hb)
    have zy : z ∈ Y := mem_filter.mpr ⟨hz, ey⟩
    have fz : z ∈ F Y b := mem_filter.mpr ⟨zy, cz⟩
    have pos := card_pos.mpr (show (F Y b).Nonempty from ⟨z, fz⟩)
    by_cases h : (F Y b).card ≤ 1
    · have zz : z ∈ Z := mem_filter.mpr ⟨zy, fun v hv e eq => card_le_one.mp h v
        (mem_filter.mpr ⟨mem_filter.mpr ⟨hv, e⟩, eq.trans cz⟩) z fz⟩
      have p := card_pos.mpr (show (F Z b).Nonempty from ⟨z, mem_filter.mpr ⟨zz, cz⟩⟩)
      omega
    omega
  have total := sum_le_sum one
  have count (D : Finset V) (sub : D ⊆ R) :
      (∑ b ∈ univ.erase a, (F D b).card) = D.card :=
    (card_eq_sum_card_fiberwise (f := c) (s := D) (t := univ.erase a)
      (fun v hv => mem_erase.mpr ⟨fresh v (sub hv), mem_univ _⟩)).symm
  rw [sum_add_distrib, count Y (filter_subset _ _),
    count Z ((filter_subset _ _).trans (filter_subset _ _))] at total
  simpa using total

end Solo

section Small

variable {V : Type} [DecidableEq V] {E : V → V → Prop} [DecidableRel E]
    {L : Fin 3 → V → V} {T : Finset V}
    (edge : ∀ v w, E v w ↔ ∃ i, L i v = L i w)
    (cap : ∀ h y, (T.filter (fun v => L h v = L h y)).card ≤ 4)
    (lin : ∀ v ∈ T, ∀ w ∈ T, ∀ h l, h ≠ l →
      L h v = L h w → L l v = L l w → v = w)
    (bad : ¬ ∃ f : V → Fin 5, (T : Set V).Pairwise (fun v w => E v w → f v ≠ f w))

include edge cap lin bad in
/-- In the graph left after removing adjacent y,u there cannot be a
spare fifth color if y has at most six and u at most seven remaining
neighbors. Each of two unique carriers at y would need two private
contacts among the at most three exclusive neighbors of u. -/
lemma small_spare {R : Finset V} {y u : V}
    (hy : y ∈ T) (hu : u ∈ T) (yu : y ≠ u) (e : E y u)
    (rest : ∀ v ∈ R, v ∈ T ∧ v ≠ y ∧ v ≠ u)
    (cover : ∀ v ∈ T, v ≠ y → v ≠ u → v ∈ R)
    (dy : (R.filter (E y)).card ≤ 6) (du : (R.filter (E u)).card ≤ 7)
    {c : V → Fin 5} {a : Fin 5}
    (proper : (R : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (fresh : ∀ v ∈ R, c v ≠ a) : False := by
  let Y := R.filter (E y)
  let U := R.filter (E u)
  let C := Y ∩ U
  let Z := Y.filter (fun z => ∀ v ∈ R, E y v → c v = c z → v = z)
  let W := U.filter (fun z => ∀ v ∈ R, E u v → c v = c z → v = z)
  have sym := reverse_edge edge
  have refl : ∀ v, E v v := fun v => (edge _ _).mpr ⟨0, rfl⟩
  have all := common_rainbow sym bad cover proper fresh
  have count (F : Finset V) (hit : ∀ b : Fin 5, b ≠ a → ∃ v ∈ F, c v = b) :
      4 ≤ F.card := by
    have sub : univ.erase a ⊆ F.image c := by
      intro b hb
      obtain ⟨v, hv, cv⟩ := hit b (ne_of_mem_erase hb)
      exact mem_image.mpr ⟨v, hv, cv⟩
    simpa using (card_le_card sub).trans card_image_le
  have cc : 4 ≤ C.card := by
    apply count
    intro b hb
    obtain ⟨v, hv, ey, eu, cv⟩ := all b hb
    exact ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨hv, ey⟩, mem_filter.mpr ⟨hv, eu⟩⟩, cv⟩
  have zy : 8 ≤ Y.card + Z.card :=
    solo_count (y := y) (E := E) (fun b h => by
      obtain ⟨v, hv, ey, _, cv⟩ := all b h
      exact ⟨v, hv, ey, cv⟩) fresh
  have wu : 8 ≤ U.card + W.card :=
    solo_count (y := u) (E := E) (fun b h => by
      obtain ⟨v, hv, _, eu, cv⟩ := all b h
      exact ⟨v, hv, eu, cv⟩) fresh
  change Y.card ≤ 6 at dy
  change U.card ≤ 7 at du
  obtain ⟨z, hz, t, ht, zt⟩ := one_lt_card.mp (show 1 < Z.card by omega)
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < W.card by omega)
  have links (v) (hv : v ∈ Z) : v ∈ C ∧ E v w ∧ 4 ≤ (U.filter (E v)).card := by
    obtain ⟨vy, solo⟩ := mem_filter.mp hv
    obtain ⟨vr, ev⟩ := mem_filter.mp vy
    obtain ⟨eu, hits⟩ := solo_links sym bad cover proper fresh vr ev solo refl
    obtain ⟨wU, only⟩ := mem_filter.mp hw
    obtain ⟨q, qr, uq, vq, cq⟩ := hits (c w) (fresh w (mem_filter.mp wU).1)
    refine ⟨mem_inter.mpr ⟨vy, mem_filter.mpr ⟨vr, eu⟩⟩, only q qr uq cq ▸ vq, count _ ?_⟩
    intro b hb
    obtain ⟨r, hr, er, vr', cr⟩ := hits b hb
    exact ⟨r, mem_filter.mpr ⟨mem_filter.mpr ⟨hr, er⟩, vr'⟩, cr⟩
  have data (v) (hv : v ∈ C) : v ∈ T ∧ v ≠ y ∧ v ≠ u ∧ E v y ∧ E v u := by
    obtain ⟨vy, vu⟩ := mem_inter.mp hv
    obtain ⟨vs, ne, ne'⟩ := rest v (mem_filter.mp vy).1
    exact ⟨vs, ne, ne', sym _ _ (mem_filter.mp vy).2, sym _ _ (mem_filter.mp vu).2⟩
  have uniq (v) (hv : v ∈ C) (p) (hp : p ∈ C) (q) (hq : q ∈ C)
      (pv : p ≠ v) (qv : q ≠ v) (pe : E p v) (qe : E q v) : p = q := by
    obtain ⟨vs, vy, vu, evy, evu⟩ := data v hv
    obtain ⟨ps, py, pu, epy, epu⟩ := data p hp
    obtain ⟨qs, qy, qu, eqy, equ⟩ := data q hq
    exact triangle_completion edge cap lin hu hy vs ps qs yu vu vy.symm pu py pv qu qy qv
      e evu (sym _ _ evy) epu epy pe equ eqy qe
  obtain ⟨zc, zw, nz⟩ := links z hz
  obtain ⟨tc, tw, nt⟩ := links t ht
  have wc : w ∈ C := by
    obtain ⟨wu', only⟩ := mem_filter.mp hw
    obtain ⟨v, hv, ev, eu, eq⟩ := all (c w) (fresh w (mem_filter.mp wu').1)
    exact mem_inter.mpr ⟨only v hv eu eq ▸ (show v ∈ Y from mem_filter.mpr ⟨hv, ev⟩), wu'⟩
  have ez : E z t := by
    by_cases h : z = w
    · exact h.symm ▸ sym _ _ tw
    by_cases g : t = w
    · exact g.symm ▸ zw
    exact (zt (uniq w wc z zc t tc h g zw tw)).elim
  let X := U \ C
  have size : X.card ≤ 3 := by
    have h : X.card + C.card = U.card := card_sdiff_add_card_eq_card inter_subset_right
    omega
  have extras (v) (hv : v ∈ C) (n : 4 ≤ (U.filter (E v)).card) :
      2 ≤ (X.filter (E v)).card := by
    have small : ((C.filter (E v)).erase v).card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      obtain ⟨pn, hp⟩ := mem_erase.mp hp
      obtain ⟨qn, hq⟩ := mem_erase.mp hq
      exact uniq v hv p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 pn qn
        (sym _ _ (mem_filter.mp hp).2) (sym _ _ (mem_filter.mp hq).2)
    rw [card_erase_of_mem (show v ∈ C.filter (E v) from mem_filter.mpr ⟨hv, refl v⟩)] at small
    have sub : U.filter (E v) ⊆ C.filter (E v) ∪ X.filter (E v) := by
      intro r hr
      obtain ⟨ru, ev⟩ := mem_filter.mp hr
      by_cases h : r ∈ C
      · exact mem_union_left _ (mem_filter.mpr ⟨h, ev⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ru, h⟩, ev⟩)
    have := (card_le_card sub).trans (card_union_le _ _)
    omega
  have disj : Disjoint (X.filter (E z)) (X.filter (E t)) := by
    apply disjoint_left.mpr
    intro r hr hr'
    obtain ⟨rx, zr⟩ := mem_filter.mp hr
    obtain ⟨ru, out⟩ := mem_sdiff.mp rx
    obtain ⟨rs, ry, rnu⟩ := rest r (mem_filter.mp ru).1
    obtain ⟨zs, zy', zu, ezy, ezu⟩ := data z zc
    obtain ⟨ts, ty, tu, ety, etu⟩ := data t tc
    have rz : r ≠ z := fun eq => out (eq.symm ▸ zc)
    have rt : r ≠ t := fun eq => out (eq.symm ▸ tc)
    exact ry (triangle_completion edge cap lin hu zs ts rs hy zu tu zt rnu rz rt yu
      zy'.symm ty.symm ezu etu ez (sym _ _ (mem_filter.mp ru).2) (sym _ _ zr)
      (sym _ _ (mem_filter.mp hr').2) e (sym _ _ ezy) (sym _ _ ety))
  have le : (X.filter (E z) ∪ X.filter (E t)).card ≤ X.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint disj] at le
  have := extras z zc nz
  have := extras t tc nt
  omega

end Small

section Floor

variable {V : Type} [DecidableEq V] {E : V → V → Prop} [DecidableRel E]
    {L : Fin 3 → V → V} {T : Finset V}
    (edge : ∀ v w, E v w ↔ ∃ i, L i v = L i w)
    (cap : ∀ h y, (T.filter (fun v => L h v = L h y)).card ≤ 4)
    (lin : ∀ v ∈ T, ∀ w ∈ T, ∀ h l, h ≠ l →
      L h v = L h w → L l v = L l w → v = w)
    (bad : ¬ ∃ f : V → Fin 5, (T : Set V).Pairwise (fun v w => E v w → f v ≠ f w))

include edge cap lin bad in
/-- A singleton after a deletion requires both ends to have degree
eight. This is impossible in a graph of order at most eleven. -/
lemma five_twice (high : ∀ y ∈ T, ((T.erase y).filter (E y)).card ≤ 8)
    (y) (hy : y ∈ T) (limit : T.card ≤ 11 ∨ ((T.erase y).filter (E y)).card ≤ 7)
    (c : V → Fin 5)
      (proper : (↑(T.erase y) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
      (a : Fin 5) : 2 ≤ ((T.erase y).filter (fun v => c v = a)).card := by
    have sym := reverse_edge edge
    by_contra! few
    obtain ⟨u, hu, e, cu⟩ := boundary_full sym bad proper a
    have us := mem_of_mem_erase hu
    have uy := ne_of_mem_erase hu
    let R := (T.erase y).erase u
    let Y := R.filter (E y)
    let U := R.filter (E u)
    have rest (v) (hv : v ∈ R) : v ∈ T ∧ v ≠ y ∧ v ≠ u := by
      obtain ⟨vu, h⟩ := mem_erase.mp hv
      exact ⟨mem_of_mem_erase h, ne_of_mem_erase h, vu⟩
    have cover (v) (hv : v ∈ T) (vy : v ≠ y) (vu : v ≠ u) : v ∈ R :=
      mem_erase.mpr ⟨vu, mem_erase.mpr ⟨vy, hv⟩⟩
    have pr : (R : Set V).Pairwise (fun v w => E v w → c v ≠ c w) :=
      fun _ hv _ hw => proper (mem_of_mem_erase hv) (mem_of_mem_erase hw)
    have fresh (v) (hv : v ∈ R) (cv : c v = a) : False :=
      ne_of_mem_erase hv (card_le_one.mp (Nat.le_of_lt_succ few) v
        (mem_filter.mpr ⟨mem_of_mem_erase hv, cv⟩) u (mem_filter.mpr ⟨hu, cu⟩))
    have dy : Y.card ≤ 7 ∧ (((T.erase y).filter (E y)).card ≤ 7 → Y.card ≤ 6) := by
      have eq : Y = ((T.erase y).filter (E y)).erase u := by ext; simp [Y, R, and_assoc]
      rw [eq, card_erase_of_mem (mem_filter.mpr ⟨hu, e⟩)]
      have := high y hy
      omega
    have du : U.card ≤ 7 := by
      have eq : U = ((T.erase u).filter (E u)).erase y := by
        ext; simp [U, R, and_left_comm, and_comm]
      rw [eq, card_erase_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨uy.symm, hy⟩, sym _ _ e⟩)]
      have := high u us
      omega
    have smallR : T.card ≤ 11 → R.card ≤ 9 := by
      dsimp only [R]; rw [card_erase_of_mem hu, card_erase_of_mem hy]; omega
    have inter : (Y ∩ U).card ≤ 4 := by
      have sub : Y ∩ U ⊆ R.filter (fun v => E y v ∧ E u v) := by
        intro v hv
        obtain ⟨h, h'⟩ := mem_inter.mp hv
        exact mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2, (mem_filter.mp h').2⟩
      exact (card_le_card sub).trans (common_bound edge cap lin hy us uy e)
    have un : (Y ∪ U).card ≤ R.card :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have sum := card_union_add_card_inter Y U
    by_cases d : Y.card ≤ 6
    · exact small_spare edge cap lin bad hy us uy.symm e rest cover d du pr fresh
    exact small_spare edge cap lin bad us hy uy (sym _ _ e)
      (fun v hv => ⟨(rest v hv).1, (rest v hv).2.2, (rest v hv).2.1⟩)
      (fun v hv vu vy => cover v hv vy vu) (show U.card ≤ 6 by
        have h := limit.resolve_right fun h => d (dy.2 h)
        have := smallR h
        omega) dy.1 pr fresh

include edge cap lin bad in
/-- Up to order eleven, any singleton would give the two adjacent
holes of the preceding lemma. With no singleton, the pair count at
the degree-five vertex already forces order at least twelve. -/
lemma five_order {x : V} (hx : x ∈ T) (deg : ((T.erase x).filter (E x)).card = 5)
    (high : ∀ y ∈ T, ((T.erase y).filter (E y)).card ≤ 8)
    (punct : ∃ d : V → Fin 5, (↑(T.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w)) :
    12 ≤ T.card := by
  by_contra! small
  have sym := reverse_edge edge
  have twice (y) (hy : y ∈ T) :=
    five_twice edge cap lin bad high y hy (.inl (by omega))
  obtain ⟨d, hd⟩ := punct
  have := size_plus_degree sym bad hd twice hx (clique_bound edge cap lin)
  omega

end Floor

section Boundary

/-- A degree-eight vertex in the core has exactly one neighbor outside
the core, and this neighbor belongs to the removed class. -/
lemma unique_outside {V : Type} [DecidableEq V] {E : V → V → Prop} [DecidableRel E]
    {S T A : Finset V} (sub : T ⊆ S \ A) (ain : A ⊆ S)
    (hit : ∀ v ∈ S \ A, ∃ u ∈ A, E v u)
    (high : ∀ v ∈ S, ((S.erase v).filter (E v)).card ≤ 9)
    (v) (hv : v ∈ T) (sat : ((T.erase v).filter (E v)).card = 8) :
    ∃ u ∈ A, E v u ∧ ∀ w ∈ S, E v w → w ∈ T ∨ w = u := by
  obtain ⟨u, hu, e⟩ := hit v (sub hv)
  let M := (T.erase v).filter (E v)
  let N := (S.erase v).filter (E v)
  have out : u ∉ T := fun h => (mem_sdiff.mp (sub h)).2 hu
  have um : u ∉ M := fun h => out (mem_of_mem_erase (mem_filter.mp h).1)
  have un : u ∈ N := mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => out (h.symm ▸ hv), ain hu⟩, e⟩
  have incl : insert u M ⊆ N := insert_subset un
    (filter_subset_filter _ (erase_subset_erase _ (sub.trans sdiff_subset)))
  have eq : insert u M = N := by
    apply eq_of_subset_of_card_le incl
    rw [card_insert_of_notMem um, show M.card = 8 from sat]
    exact high v (mem_sdiff.mp (sub hv)).1
  refine ⟨u, hu, e, ?_⟩
  intro w hw ew
  by_cases wv : w = v
  · exact .inl (wv.symm ▸ hv)
  have wn : w ∈ N := mem_filter.mpr ⟨mem_erase.mpr ⟨wv, hw⟩, ew⟩
  rw [← eq] at wn
  rcases mem_insert.mp wn with h | h
  · exact .inr h
  exact .inl (mem_of_mem_erase (mem_filter.mp h).1)

end Boundary

/-- A five-color problem on the smaller core with all degrees at most
seven. In every deletion coloring all five classes have size at least two. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L : Fin 3 → Fin n → Fin n) (T : Finset (Fin n)) (x : Fin n),
    let E := fun v w => ∃ h, L h v = L h w
    let N := fun v => (T.erase v).filter (E v)
    let P := fun (y : Fin n) (d : Fin n → Fin 5) =>
      (↑(T.erase y) : Set _).Pairwise (fun v w => E v w → d v ≠ d w)
    (∀ h y, (T.filter (fun v => L h v = L h y)).card ≤ 4) →
    (∀ v ∈ T, ∀ w ∈ T, ∀ h l, h ≠ l → L h v = L h w → L l v = L l w → v = w) →
    12 ≤ T.card → x ∈ T → (N x).card = 5 →
    (∀ y ∈ T, 5 ≤ (N y).card ∧ (N y).card ≤ 7) →
    (∀ y ∈ T, ∃ d, P y d) →
    (∀ y ∈ T, ∀ d, P y d → ∀ a, 2 ≤ ((T.erase y).filter (fun v => d v = a)).card) →
    ∃ d : Fin n → Fin 5, (T : Set _).Pairwise (fun v w => E v w → d v ≠ d w)

/-- The degree-eight case retains the independent dominating class A.
Every degree-eight vertex has a unique exterior contact in A. The
five-color obstruction is confined to T, at least three vertices smaller. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : Fin 3 → Fin n → Fin n) (S A T : Finset (Fin n)) (x : Fin n),
    let E := fun v w => ∃ h, L h v = L h w
    let N := fun v => (T.erase v).filter (E v)
    let P := fun (y : Fin n) (d : Fin n → Fin 5) =>
      (↑(T.erase y) : Set _).Pairwise (fun v w => E v w → d v ≠ d w)
    (∀ h y, (S.filter (fun v => L h v = L h y)).card ≤ 4) →
    (∀ v ∈ S, ∀ w ∈ S, ∀ h l, h ≠ l → L h v = L h w → L l v = L l w → v = w) →
    15 ≤ S.card → (∀ y ∈ S, 6 ≤ ((S.erase y).filter (E y)).card) →
    ((S.erase x).filter (E x)).card ≤ 7 →
    A ⊆ S.erase x → 3 ≤ A.card → (A : Set _).Pairwise (fun v w => ¬ E v w) →
    (∀ y ∈ S \ A, ∃ u ∈ A, E y u) →
    (∃ d : Fin n → Fin 5, (↑((S \ A).erase x) : Set _).Pairwise (fun v w => E v w → d v ≠ d w)) →
    (∀ B ⊆ S.erase x, (B : Set _).Pairwise (fun v w => ¬ E v w) →
      (((S \ B).erase x).filter (E x)).card ≤ 5 →
      (∃ d : Fin n → Fin 5, (↑((S \ B).erase x) : Set _).Pairwise (fun v w => E v w → d v ≠ d w)) →
      B.card ≤ A.card) →
    T ⊆ S \ A → T.card + 3 ≤ S.card → N x = ((S \ A).erase x).filter (E x) →
    12 ≤ T.card → x ∈ T → (N x).card = 5 →
    (∀ y ∈ T, 5 ≤ (N y).card ∧ (N y).card ≤ 8) → (∃ y ∈ T, (N y).card = 8) →
    (∀ y ∈ T, (N y).card = 8 → ∃ u ∈ A, E y u ∧ ∀ w ∈ S, E y w → w ∈ T ∨ w = u) →
    (∀ y ∈ T, ∃ d, P y d) →
    (∀ y ∈ T, (N y).card ≤ 7 → ∀ d, P y d → ∀ a,
      2 ≤ ((T.erase y).filter (fun v => d v = a)).card) →
    ∃ d : Fin n → Fin 5, (T : Set _).Pairwise (fun v w => E v w → d v ≠ d w)

theorem main : H1 → H2 → OMA.R_mo_143656_R2_H2_R1.H1 := by
  intro low dense k L _ S x i j hx ij F E N P cap _ _ shape linear few minDeg _ punct paths
  have edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w := fun _ _ => Iff.rfl
  have sym := reverse_edge edge
  have lin := linear_of_inter (L := L) (S := S) linear
  have bad : ¬ ∃ f : Fin (4*k) → Fin 6, (S : Set _).Pairwise (fun v w => E v w → f v ≠ f w) := by
    rintro ⟨f, hf⟩
    have pr : P x f := fun _ hv _ hw => hf (mem_of_mem_erase hv) (mem_of_mem_erase hw)
    obtain ⟨b, nb⟩ := exists_ne (f x)
    obtain ⟨v, hv, _, _, e, _, eq, _⟩ := paths x hx f pr (f x) b nb.symm
    exact hf hx (mem_of_mem_erase hv) (ne_of_mem_erase hv).symm e eq.symm
  have bound (v) (hv : v ∈ S) (h) : (N v).card ≤ (F h v).card + 5 := by
    obtain ⟨l, lh⟩ := exists_ne h
    have d : (N v).card + (F h v ∩ F l v).card ≤ (F h v).card + (F l v).card + 2 :=
      OMA.R_mo_143656_R2_H2_R1.degree_bound L S cap v hv h l lh.symm
    have pos := card_pos.mpr (show (F h v ∩ F l v).Nonempty from
      ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨hv, rfl⟩, mem_filter.mpr ⟨hv, rfl⟩⟩⟩)
    have := cap l v
    omega
  have high (v) (hv : v ∈ S) : (N v).card ≤ 9 :=
    (bound v hv 0).trans (Nat.add_le_add_right (cap 0 v) 5)
  have marked : (N x).card ≤ 6 ∨ ((F i x).card ≤ 3 ∧ (F j x).card ≤ 3) := by
    rcases shape with si | h
    · have := bound x hx i
      left; omega
    exact .inr h
  obtain ⟨c, a, proper, quota, best⟩ := maximum_reserve (N := N x) (R := S.erase x)
    (E := E) few (punct x hx)
  have full (b) : ∃ v ∈ N x, c v = b := by
    obtain ⟨v, hv, e, eq⟩ := boundary_full sym bad proper b
    exact ⟨v, mem_filter.mpr ⟨hv, e⟩, eq⟩
  have big := order_bound edge cap lin bad hx proper few i j ij marked
  have two := two_per_color sym bad proper hx
    (fun _ hy _ hu => common_bound edge cap lin hy hu) a
  have large := large_reserve edge cap lin bound big hx few proper full
    (marked.imp_right fun h => ⟨i, j, ij, h⟩) quota best two
  obtain ⟨A, T, sub, num, ind, hit, draw, optimal, td, size, keeps, xt, dx, deg, color, fail⟩ :=
    smaller_core sym high bad proper full quota best large
  have ts : T ⊆ S := td.trans sdiff_subset
  have capT (h y) : (T.filter (fun v => L h v = L h y)).card ≤ 4 :=
    (card_le_card (filter_subset_filter _ ts)).trans (cap h y)
  have linT (v) (hv : v ∈ T) (w) (hw : w ∈ T) := lin v (ts hv) w (ts hw)
  have hi (y) (hy : y ∈ T) := (deg y hy).2
  have lower := five_order edge capT linT fail xt dx hi (color x xt)
  have twice (y) (hy : y ∈ T) (d : ((T.erase y).filter (E y)).card ≤ 7) :=
    five_twice edge capT linT fail hi y hy (.inr d)
  apply fail
  by_cases h : ∃ y ∈ T, ((T.erase y).filter (E y)).card = 8
  · exact dense _ L S A T x cap lin big minDeg few sub num ind hit draw optimal td size keeps
      lower xt dx deg h
      (unique_outside td (sub.trans (erase_subset _ _)) hit high) color twice
  have seven (y) (hy : y ∈ T) : ((T.erase y).filter (E y)).card ≤ 7 := by
    have le := hi y hy
    have ne : ((T.erase y).filter (E y)).card ≠ 8 := fun eq => h ⟨y, hy, eq⟩
    omega
  exact low _ L T x capT linT lower xt dx (fun y hy => ⟨(deg _ hy).1, seven y hy⟩)
    color (fun y hy => twice y hy (seven y hy))

end OMA.R_mo_143656_R2_H2_R1_H1_R1
