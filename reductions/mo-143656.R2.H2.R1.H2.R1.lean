import OMAReductions.R_mo_143656_R2_H2_R1

/-!
Reduction of mo-143656.R2.H2.R1.H2 by @dywsy21.
Parent reduction by @Eloitor. The sibling reduction in PR 270485
motivated the study of small color classes under deletion.

Two vertices are related if they agree in a coordinate. Neighborhoods
exclude the center. A doubled edge joins distinct vertices agreeing in
two coordinates.

First we rule out a five-coloring after two deletions. Each of the
five colors would occur at a common neighbor, and witnesses unique at
opposite ends would have to be adjacent. Moving a deletion to a unique
witness forces degree nine there. Counting contacts outside the shared
fiber then contradicts the capacity of the other two fibers. Thus after
one deletion each of the six colors occurs at least twice. The geometry
of a doubled edge rules out equality in the resulting bound of thirteen.

At a doubled edge we find two nonadjacent neighbors p and q of x whose
colors each occur just once around x. Minimize their two independent
classes P and Q while keeping those contacts. The remaining set R can use
four colors and is maximal with that property inside S.

Both questions below concern coloring the exterior A obtained by removing
P, x and q, hence at least four vertices. For a coloring of A, M gives
the colors missing at a vertex. K discards choices that would leave an
adjacent leaf in P without a color. The two remaining lists need only
satisfy the two-set Hall condition. The vertices in P have no edges
among themselves and none is adjacent to both centers.

If a doubled mate can be a unique witness, choose it as q. The omitted
vertices induce a path and isolated vertices. Otherwise the doubled edges
form a matching. In this case the exterior test may ignore the marked
doubled edge at x. Any conflict left over would give a unique witness
and hence return us to the path case.
-/

namespace OMA.R_mo_143656_R2_H2_R1_H2_R1
open Finset

section TwoHoles

variable {V : Type} [DecidableEq V] {S : Finset V} {E : V → V → Prop}
  (sym : ∀ v w, E v w → E w v)
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

include bad in
/-- A stable set can use the sixth color. -/
lemma no_five_off (D : Finset V) (ind : (D : Set V).Pairwise fun v w => ¬ E v w)
    (c : V → Fin 5)
    (pr : (↑(S \ D) : Set V).Pairwise (fun v w => E v w → c v ≠ c w)) : False := by
  apply bad
  refine ⟨fun v => if v ∈ D then Fin.last 5 else (c v).castSucc, ?_⟩
  intro v hv w hw ne e
  by_cases vd : v ∈ D
  · by_cases wd : w ∈ D
    · exact (ind vd wd ne e).elim
    simp only [if_pos vd, if_neg wd]
    exact (Fin.castSucc_ne_last (c w)).symm
  by_cases wd : w ∈ D
  · simp only [if_neg vd, if_pos wd]
    exact Fin.castSucc_ne_last (c v)
  simp only [if_neg vd, if_neg wd]
  exact Fin.castSucc_injective _ |>.ne (pr (mem_sdiff.mpr ⟨hv, vd⟩)
    (mem_sdiff.mpr ⟨hw, wd⟩) ne e)

variable {x u : V} {R : Finset V} {c : V → Fin 5}
  (cover : ∀ v ∈ S, v ≠ x → v ≠ u → v ∈ R)
  (pr : (R : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

include sym in
lemma put_back {n : ℕ} {T : Finset V} {d : V → Fin n} {p : V}
    (good : (↑(T.erase p) : Set V).Pairwise (fun v w => E v w → d v ≠ d w))
    (a : Fin n) (free : ∀ v ∈ T.erase p, E p v → d v ≠ a) :
    (T : Set V).Pairwise (fun v w => E v w →
      (if v = p then a else d v) ≠ (if w = p then a else d w)) := by
  intro v hv w hw ne e
  by_cases vp : v = p
  · subst v
    simpa [ne.symm] using
      (free w (mem_erase.mpr ⟨ne.symm, hw⟩) e).symm
  by_cases wp : w = p
  · subst w
    simpa [vp] using free v (mem_erase.mpr ⟨vp, hv⟩) (sym _ _ e)
  simpa only [if_neg vp, if_neg wp] using
    good (mem_erase.mpr ⟨vp, hv⟩) (mem_erase.mpr ⟨wp, hw⟩) ne e

include sym bad cover pr in
/-- Giving the two missing vertices prescribed colors is impossible if all
conflicts can be moved to one stable set. We can also put u in that set. -/
lemma forbidden_move (D : Finset V) (ind : (D : Set V).Pairwise fun v w => ¬ E v w)
    (a b : Fin 5) (hit : ∀ w ∈ R, E x w → c w = a → w ∈ D)
    (other : u ∈ D ∨ (a ≠ b ∧ ∀ w ∈ R, E u w → c w = b → w ∈ D)) : False := by
  let T := S \ D
  have old (v) (hv : v ∈ (T.erase x).erase u) : v ∈ R :=
    cover v (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hv))).1
      (ne_of_mem_erase (mem_of_mem_erase hv)) (ne_of_mem_erase hv)
  have good : (↑((T.erase x).erase u) : Set V).Pairwise (fun v w => E v w → c v ≠ c w) :=
    fun v hv w hw => pr (old v hv) (old w hw)
  have left : (↑(T.erase x) : Set V).Pairwise (fun v w => E v w →
      (if v = u then b else c v) ≠ (if w = u then b else c w)) := by
    by_cases ud : u ∈ D
    · have away (v) (hv : v ∈ T.erase x) : v ≠ u := by
        intro e
        exact (mem_sdiff.mp (mem_of_mem_erase hv)).2 (e.symm ▸ ud)
      intro v hv w hw ne e
      rw [if_neg (away v hv), if_neg (away w hw)]
      exact good (mem_erase.mpr ⟨away v hv, hv⟩) (mem_erase.mpr ⟨away w hw, hw⟩) ne e
    apply put_back sym good b
    intro v hv ev eq
    exact (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hv))).2
      ((other.resolve_left ud).2 v (old v hv) ev eq)
  apply no_five_off bad D ind
    (fun v => if v = x then a else if v = u then b else c v)
  apply put_back sym left a
  intro v hv ev
  have vs := mem_sdiff.mp (mem_of_mem_erase hv)
  split
  next h => exact (other.resolve_left (fun ud => vs.2 (h.symm ▸ ud))).1.symm
  next h => exact fun eq => vs.2 (hit v (cover v vs.1 (ne_of_mem_erase hv) h) ev eq)

include sym bad cover pr in
lemma common_color [DecidableRel E] (a : Fin 5) :
    ∃ v ∈ R, E x v ∧ E u v ∧ c v = a := by
  by_contra none
  let D := R.filter fun v => E x v ∧ c v = a
  have miss (v) (hv : v ∈ D) : ¬ E u v := by
    obtain ⟨vr, xv, cv⟩ := mem_filter.mp hv
    exact fun uv => none ⟨v, vr, xv, uv, cv⟩
  apply forbidden_move sym bad cover pr (insert u D) _ a a
    (fun v hv e eq => mem_insert_of_mem (mem_filter.mpr ⟨hv, e, eq⟩)) (.inl (mem_insert_self _ _))
  intro v hv w hw ne e
  rcases mem_insert.mp hv with rfl | vd
  · exact miss w ((mem_insert.mp hw).resolve_left ne.symm) e
  rcases mem_insert.mp hw with rfl | wd
  · exact miss v vd (sym _ _ e)
  obtain ⟨vr, _, cv⟩ := mem_filter.mp vd
  obtain ⟨wr, _, cw⟩ := mem_filter.mp wd
  exact pr vr wr ne e (cv.trans cw.symm)

include sym cover pr in
/-- Move one hole to a neighbor which is alone in its color at x. -/
lemma move_hole {w : V} (unique : ∀ v ∈ R, E x v → c v = c w → v = w) :
    ∃ d : V → Fin 5, (↑((S.erase w).erase u) : Set V).Pairwise
      (fun v z => E v z → d v ≠ d z) := by
  let T := (S.erase w).erase u
  have old (v) (hv : v ∈ T.erase x) : v ∈ R :=
    cover v (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv)))
      (ne_of_mem_erase hv) (ne_of_mem_erase (mem_of_mem_erase hv))
  refine ⟨fun v => if v = x then c w else c v, put_back sym (T := T) (p := x) (d := c)
    (fun v hv z hz => pr (old v hv) (old z hz)) (c w) ?_⟩
  intro v hv e eq
  exact ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv)) (unique v (old v hv) e eq)

include sym bad cover pr in
/-- Unique witnesses at opposite ends must be joined. -/
lemma opposite_link [DecidableRel E] (refl : ∀ v, E v v)
    {v w : V} (one : ∀ z ∈ R, E x z → c z = c v → z = v)
    (two : ∀ z ∈ R, E u z → c z = c w → z = w) : E v w := by
  by_contra no
  have ne : v ≠ w := by rintro rfl; exact no (refl _)
  have diff : c v ≠ c w := by
    intro eq
    obtain ⟨z, hz, xz, uz, cz⟩ := common_color sym bad cover pr (c v)
    exact ne ((one z hz xz cz).symm.trans (two z hz uz (cz.trans eq)))
  apply forbidden_move sym bad cover pr {v,w} _ (c v) (c w)
    (fun z hz e eq => mem_insert.mpr (.inl (one z hz e eq)))
    (.inr ⟨diff, fun z hz e eq => mem_insert.mpr (.inr (mem_singleton.mpr (two z hz e eq)))⟩)
  intro p hp q hq pq e
  simp only [mem_coe, mem_insert, mem_singleton] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact pq rfl
  · exact no e
  · exact no (sym _ _ e)
  · exact pq rfl

end TwoHoles

section Multiplicities

variable {V : Type}

/-- Count the vertices alone in their color, with multiplicities taken
only on the specified neighborhood. -/
lemma unique_count {n : ℕ} (B : Finset V) (c : V → Fin n)
    (U : Finset V) (alone : ∀ v, v ∈ U ↔ v ∈ B ∧ ∀ w ∈ B, c w = c v → w = v)
    (full : ∀ a, ∃ v ∈ B, c v = a) : 2 * n ≤ B.card + U.card := by
  let F (T : Finset V) (a : Fin n) := T.filter fun v => c v = a
  have single (a : Fin n) : 2 ≤ (F B a).card + (F U a).card := by
    obtain ⟨v, hv, cv⟩ := full a
    have ha : v ∈ F B a := mem_filter.mpr ⟨hv, cv⟩
    have pos := card_pos.mpr (show (F B a).Nonempty from ⟨_, ha⟩)
    by_cases many : 1 < (F B a).card
    · omega
    have u : v ∈ U := (alone _).mpr ⟨hv, fun w hw eq =>
      card_le_one.mp (le_of_not_gt many) _ (mem_filter.mpr ⟨hw, eq.trans cv⟩) _ ha⟩
    have pos' := card_pos.mpr (show (F U a).Nonempty from ⟨_, mem_filter.mpr ⟨u, cv⟩⟩)
    omega
  have total (T : Finset V) : ∑ a, (F T a).card = T.card :=
    (card_eq_sum_card_fiberwise (f := c) (t := univ) (s := T) fun _ _ => mem_univ _).symm
  have le := sum_le_sum (s := univ) fun a _ => single a
  rw [sum_add_distrib, total, total] at le
  simpa [Nat.mul_comm] using le

/-- A clique disjoint from U avoids the colors of U, which all differ. -/
lemma spare_bound {n : ℕ} {B U D : Finset V} {c : V → Fin n}
    (alone : ∀ v, v ∈ U ↔ v ∈ B ∧ ∀ w ∈ B, c w = c v → w = v)
    (db : D ⊆ B) (dj : Disjoint D U) (inj : Set.InjOn c (D : Set V)) :
    D.card + U.card ≤ n := by
  have ui : Set.InjOn c (U : Set V) := by
    intro v hv w hw eq
    exact ((alone w).mp hw).2 v ((alone _).mp hv).1 eq
  have dis : Disjoint (D.image c) (U.image c) := by
    rw [disjoint_left]
    intro a hd hu
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hd
    obtain ⟨w, hw, eq⟩ := mem_image.mp hu
    exact disjoint_left.mp dj hv ((((alone w).mp hw).2 v (db hv) eq.symm).symm ▸ hw)
  have le := card_le_univ (D.image c ∪ U.image c)
  rwa [card_union_of_disjoint dis, card_image_iff.mpr inj, card_image_iff.mpr ui,
    Fintype.card_fin] at le

end Multiplicities

section Geometry

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {S : Finset V} {E : V → V → Prop}
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (inj : Function.Injective (fun v i => L i v))
  (mult : ∀ v ∈ S, ∀ i j, i ≠ j →
    (S.filter (fun w => L i w = L i v) ∩ S.filter (fun w => L j w = L j v)).card ≤ 2)

omit [DecidableEq V] in
include edge in
lemma flip_edge (v w) (e : E v w) : E w v := by
  obtain ⟨i, h⟩ := (edge v w).mp e
  exact (edge w v).mpr ⟨i, h.symm⟩

omit [DecidableEq V] in
include edge in
lemma three_sides {i j t : Fin 3} (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
    {v w : V} (e : E v w) :
    L i v = L i w ∨ L j v = L j w ∨ L t v = L t w := by
  obtain ⟨a, h⟩ := (edge v w).mp e
  rcases (show a = i ∨ a = j ∨ a = t by omega) with rfl | rfl | rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

omit [DecidableEq V] in
include inj in
lemma three_equal {i j t : Fin 3} (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
    {v w : V} (a : L i v = L i w) (b : L j v = L j w) (d : L t v = L t w) : v = w := by
  apply inj
  funext l
  rcases (show l = i ∨ l = j ∨ l = t by omega) with rfl | rfl | rfl <;> assumption

include mult in
lemma no_third {x v w : V} {i j : Fin 3} (hx : x ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (ij : i ≠ j) (vx : v ≠ x) (wx : w ≠ x)
    (vi : L i v = L i x) (vj : L j v = L j x)
    (wi : L i w = L i x) (wj : L j w = L j x) : v = w := by
  let F := S.filter (fun z => L i z = L i x) ∩ S.filter (fun z => L j z = L j x)
  have mem (z) (hz : z ∈ S) (hi : L i z = L i x) (hj : L j z = L j x) : z ∈ F :=
    mem_inter.mpr ⟨mem_filter.mpr ⟨hz, hi⟩, mem_filter.mpr ⟨hz, hj⟩⟩
  have sm : (F.erase x).card ≤ 1 := by
    rw [card_erase_of_mem (mem x hx rfl rfl)]
    have : F.card ≤ 2 := mult _ hx _ _ ij
    omega
  exact card_le_one.mp sm _ (mem_erase.mpr ⟨vx, mem _ hv vi vj⟩)
    _ (mem_erase.mpr ⟨wx, mem _ hw wi wj⟩)

include edge cap in
/-- At degree nine every contact is through exactly one coordinate. -/
lemma full_degree {x u : V} (hx : x ∈ S) (hu : u ∈ S) (xu : x ≠ u) (eu : E x u)
    (B : Finset V) (inside : ∀ v ∈ B, v ∈ S ∧ v ≠ x ∧ v ≠ u ∧ E x v) :
    B.card ≤ 8 ∧ (8 ≤ B.card → ∀ v ∈ S, v ≠ x → ∀ i j, i ≠ j →
      L i v = L i x → L j v ≠ L j x) := by
  let F i := S.filter fun v => L i v = L i x
  have mem (i) : x ∈ F i := mem_filter.mpr ⟨hx, rfl⟩
  have ux : u ∉ B := fun b => (inside _ b).2.2.1 rfl
  have xx : x ∉ insert u B := fun b =>
    (inside _ ((mem_insert.mp b).resolve_left xu)).2.1 rfl
  have bound (i j : Fin 3) (ij : i ≠ j) : B.card + (F i ∩ F j).card ≤ 9 := by
    obtain ⟨t, ti, tj⟩ := (by decide : ∀ i j : Fin 3, ∃ t : Fin 3, t ≠ i ∧ t ≠ j) i j
    have sub : insert x (insert u B) ⊆ (F i ∪ F j) ∪ (F t).erase x := by
      intro v hv
      rcases mem_insert.mp hv with rfl | htail
      · exact mem_union_left _ (mem_union_left _ (mem _))
      have vx : v ≠ x := fun e => xx (e ▸ htail)
      have data : v ∈ S ∧ E x v := by
        rcases mem_insert.mp htail with rfl | h
        · exact ⟨hu, eu⟩
        exact ⟨(inside v h).1, (inside v h).2.2.2⟩
      have put (l) (e : L l x = L l v) : v ∈ F l := mem_filter.mpr ⟨data.1, e.symm⟩
      rcases three_sides edge ij ti tj data.2 with e | e | e
      · exact mem_union_left _ (mem_union_left _ (put i e))
      · exact mem_union_left _ (mem_union_right _ (put j e))
      · exact mem_union_right _ (mem_erase.mpr ⟨vx, put t e⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_insert_of_notMem xx, card_insert_of_notMem ux, card_erase_of_mem (mem t)] at h
    have hi : (F i).card ≤ 4 := cap _ _
    have hj : (F j).card ≤ 4 := cap _ _
    have ht : (F t).card ≤ 4 := cap _ _
    have := card_union_add_card_inter (F i) (F j)
    omega
  constructor
  · have b := bound 0 1 (by decide)
    have := card_pos.mpr (show (F 0 ∩ F 1).Nonempty from ⟨_, mem_inter.mpr ⟨mem _, mem _⟩⟩)
    omega
  intro big v hv vx i j ij vi vj
  have two : 1 < (F i ∩ F j).card := one_lt_card.mpr
    ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨hv, vi⟩, mem_filter.mpr ⟨hv, vj⟩⟩,
      x, mem_inter.mpr ⟨mem _, mem _⟩, vx⟩
  have := bound i j ij
  omega

include edge inj in
/-- For a doubled pair, a common neighbor cannot miss both shared fibers. -/
lemma common_side {x u v : V} {i j : Fin 3} (xu : x ≠ u) (ij : i ≠ j)
    (xi : L i x = L i u) (xj : L j x = L j u) (xv : E x v) (uv : E u v) :
    L i v = L i x ∨ L j v = L j x := by
  obtain ⟨t, ti, tj⟩ := (by decide : ∀ i j : Fin 3, ∃ t : Fin 3, t ≠ i ∧ t ≠ j) i j
  by_contra! no
  have a := ((three_sides edge ij ti tj xv).resolve_left (Ne.symm no.1)).resolve_left (Ne.symm no.2)
  have b := ((three_sides edge ij ti tj uv).resolve_left
    (fun h => no.1 (h.symm.trans xi.symm))).resolve_left (fun h => no.2 (h.symm.trans xj.symm))
  exact xu (three_equal inj ij ti tj xi xj (a.trans b.symm))

include edge inj cap in
lemma common_small {x u : V} {i j : Fin 3} (hx : x ∈ S) (hu : u ∈ S) (xu : x ≠ u)
    (ij : i ≠ j) (xi : L i x = L i u) (xj : L j x = L j u)
    (C : Finset V) (only : ∀ v ∈ C, v ∈ S ∧ v ≠ x ∧ v ≠ u ∧ E x v ∧ E u v) :
    C.card ≤ 4 := by
  let F (a) := S.filter fun v => L a v = L a x
  let R (a) := ((F a).erase x).erase u
  have small (a) (eq : L a x = L a u) : (R a).card ≤ 2 := by
    have xv : x ∈ F a := mem_filter.mpr ⟨hx, rfl⟩
    have uv : u ∈ (F a).erase x := mem_erase.mpr ⟨xu.symm, mem_filter.mpr ⟨hu, eq.symm⟩⟩
    unfold R
    rw [card_erase_of_mem uv, card_erase_of_mem xv]
    have : (F a).card ≤ 4 := cap _ _
    omega
  have sub : C ⊆ R i ∪ R j := by
    intro v hv
    obtain ⟨vs, vx, vu, xv, uv⟩ := only _ hv
    have put (a) (e : L a v = L a x) : v ∈ R a :=
      mem_erase.mpr ⟨vu, mem_erase.mpr ⟨vx, mem_filter.mpr ⟨vs, e⟩⟩⟩
    exact mem_union.mpr ((common_side edge inj xu ij xi xj xv uv).imp (put _) (put _))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (small _ xi) (small _ xj)))

end Geometry

section Witnesses

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {S : Finset V} {E : V → V → Prop}
  [DecidableRel E]
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (inj : Function.Injective (fun v i => L i v))
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  {x u : V} (hx : x ∈ S) (hu : u ∈ S) (xu : x ≠ u)
  {c : V → Fin 5}
  (pr : (↑((S.erase x).erase u) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

lemma cover_pair (x u : V) (S : Finset V) (v) (hv : v ∈ S) (vx : v ≠ x) (vu : v ≠ u) :
    v ∈ (S.erase x).erase u := mem_erase.mpr ⟨vu, mem_erase.mpr ⟨vx, hv⟩⟩

include edge cap inj bad hx hu xu pr in
/-- A five-coloring off two vertices forces precisely one common label
and at least five other common neighbors. -/
lemma deleted_pair :
    let C := ((S.erase x).erase u).filter fun v => E x v ∧ E u v
    E x u ∧ (∀ i j, i ≠ j → L i x = L i u → L j x ≠ L j u) ∧ 5 ≤ C.card := by
  intro C
  have sym := flip_edge edge
  have eu : E x u := by
    by_contra no
    apply no_five_off bad {x,u} _ c
    · intro v hv w hw
      have old (p) (hp : p ∈ S \ ({x,u} : Finset V)) : p ∈ (S.erase x).erase u := by
        simpa [and_assoc, and_left_comm, and_comm] using hp
      exact pr (old _ hv) (old _ hw)
    · intro v hv w hw ne e
      simp only [mem_coe, mem_insert, mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact ne rfl
      · exact no e
      · exact no (sym _ _ e)
      · exact ne rfl
  have all : univ ⊆ C.image c := by
    intro a _
    obtain ⟨v, hv, xv, uv, eq⟩ := common_color sym bad (cover_pair x u S) pr a
    exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, xv, uv⟩, eq⟩
  have five : 5 ≤ C.card := by simpa using (card_le_card all).trans card_image_le
  refine ⟨eu, ?_, five⟩
  intro i j ij h g
  have le := common_small edge cap inj hx hu xu ij h g C (by
    intro v hv
    obtain ⟨vs, xv, uv⟩ := mem_filter.mp hv
    obtain ⟨vu, vs⟩ := mem_erase.mp vs
    exact ⟨mem_of_mem_erase vs, ne_of_mem_erase vs, vu, xv, uv⟩)
  omega

include edge cap inj bad hx hu xu pr in
lemma witnesses (U : Finset V)
    (alone : let B := ((S.erase x).erase u).filter (E x)
             ∀ v, v ∈ U ↔ v ∈ B ∧ ∀ w ∈ B, c w = c v → w = v) :
    let B := ((S.erase x).erase u).filter (E x)
    10 ≤ B.card + U.card ∧ 2 ≤ U.card ∧
    (U.card ≤ 2 → ∀ v ∈ S, v ≠ x → ∀ i j, i ≠ j → L i v = L i x → L j v ≠ L j x) ∧
    ∀ v ∈ U, v ∈ S ∧ v ≠ x ∧ v ≠ u ∧ E x v ∧ E u v ∧
      (∀ i j, i ≠ j → L i v = L i u → L j v ≠ L j u) ∧
      ∃ d : V → Fin 5, (↑((S.erase v).erase u) : Set V).Pairwise
        (fun p q => E p q → d p ≠ d q) := by
  intro B
  have inside (v) (hv : v ∈ B) : v ∈ S ∧ v ≠ x ∧ v ≠ u ∧ E x v := by
    obtain ⟨he, e⟩ := mem_filter.mp hv
    obtain ⟨vu, he⟩ := mem_erase.mp he
    exact ⟨mem_of_mem_erase he, ne_of_mem_erase he, vu, e⟩
  have total : 10 ≤ B.card + U.card := unique_count B c U alone (by
    intro a
    obtain ⟨v, hv, xv, _, eq⟩ := common_color (flip_edge edge) bad (cover_pair x u S) pr a
    exact ⟨v, mem_filter.mpr ⟨hv, xv⟩, eq⟩)
  obtain ⟨degree, strict⟩ :=
    full_degree edge cap hx hu xu (deleted_pair edge cap inj bad hx hu xu pr).1 B inside
  refine ⟨total, by omega, fun le => strict (by omega), ?_⟩
  intro v hv
  obtain ⟨vb, only⟩ := (alone v).mp hv
  obtain ⟨vs, vx, vu, xv⟩ := inside v vb
  obtain ⟨d, hd⟩ := move_hole (flip_edge edge) (cover_pair x u S) pr (w := v)
    (fun z hz e => only z (mem_filter.mpr ⟨hz,e⟩))
  obtain ⟨e, single, _⟩ := deleted_pair edge cap inj bad vs hu vu hd
  exact ⟨vs, vx, vu, xv, flip_edge edge _ _ e, single, d, hd⟩

end Witnesses

section Sides

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {S : Finset V} {E : V → V → Prop}
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (inj : Function.Injective (fun v i => L i v))
  (mult : ∀ v ∈ S, ∀ i j, i ≠ j →
    (S.filter (fun w => L i w = L i v) ∩ S.filter (fun w => L j w = L j v)).card ≤ 2)
  {x u : V} {i j t : Fin 3}
  (hx : x ∈ S) (hu : u ∈ S) (xu : x ≠ u) (hi : L i x = L i u)
  (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
  (hj : L j x ≠ L j u) (ht : L t x ≠ L t u)

include cap hx in
lemma three_slots (i : Fin 3) (A : Finset V) (inside : ∀ v ∈ A, v ∈ S ∧ v ≠ x ∧ L i v = L i x) :
    A.card ≤ 3 := by
  let F := S.filter fun v => L i v = L i x
  have sub : insert x A ⊆ F := by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact mem_filter.mpr ⟨hx,rfl⟩
    exact mem_filter.mpr ⟨(inside _ h).1, (inside _ h).2.2⟩
  have le := (card_le_card sub).trans (cap _ _)
  rw [card_insert_of_notMem (show x ∉ A from fun h => (inside _ h).2.1 rfl)] at le
  omega

include cap hx hu xu hi in
lemma two_slots (A : Finset V) (inside : ∀ v ∈ A, v ∈ S ∧ v ≠ x ∧ v ≠ u ∧ L i v = L i x) :
    A.card ≤ 2 := by
  have le := three_slots cap hx i (insert u A) (by
    intro v hv
    rcases mem_insert.mp hv with rfl | h
    · exact ⟨hu, xu.symm, hi.symm⟩
    exact ⟨(inside _ h).1, (inside _ h).2.1, (inside _ h).2.2.2⟩)
  rw [card_insert_of_notMem (show u ∉ A from fun h => (inside _ h).2.2.1 rfl)] at le
  omega

include mult ij in
lemma fixed_pair (A : Finset V) (inside : A ⊆ S)
    (left : ∀ v ∈ A, L i v = L i x) (right : ∀ v ∈ A, L j v = L j u) : A.card ≤ 2 := by
  by_cases empty : A = ∅
  · simp [empty]
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr empty
  refine le_trans (card_le_card ?_) (mult _ (inside hv) _ _ ij)
  intro w hw
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨inside hw, (left _ hw).trans (left _ hv).symm⟩,
    mem_filter.mpr ⟨inside hw, (right _ hw).trans (right _ hv).symm⟩⟩

omit [DecidableEq V] in
include edge hi ij ti tj hj ht in
/-- Outside the shared fiber, common neighbors have one of two patterns. -/
lemma outside_pattern {v : V} (xv : E x v) (uv : E u v) (off : L i v ≠ L i x) :
    (L j v = L j x ∧ L t v = L t u) ∨ (L t v = L t x ∧ L j v = L j u) := by
  have a := (three_sides edge ij ti tj xv).resolve_left off.symm
  have b := (three_sides edge ij ti tj uv).resolve_left (fun e => off (e.symm.trans hi.symm))
  rcases a with a | a
  · exact .inl ⟨a.symm, (b.resolve_left (fun e => hj (a.trans e.symm))).symm⟩
  exact .inr ⟨a.symm, (b.resolve_right (fun e => ht (a.trans e.symm))).symm⟩

include edge mult hu hi ij ti tj in
/-- A witness off the common fiber forces at most one opposite witness
on that fiber. Its extra agreement with u prevents degree nine there. -/
lemma outside_two_aux {v : V} (off : L i v ≠ L i x)
    (vj : L j v = L j x) (vt : L t v = L t u) (W : Finset V)
    (size : 2 ≤ W.card)
    (high : W.card ≤ 2 → ∀ w ∈ S, w ≠ u → ∀ a b, a ≠ b → L a w = L a u → L b w ≠ L b u)
    (data : ∀ w ∈ W, w ∈ S ∧ w ≠ u ∧ E v w ∧
      (∀ a b, a ≠ b → L a w = L a x → L b w ≠ L b x)) :
    2 ≤ (W.filter fun w => L i w ≠ L i x).card := by
  let A := W.filter fun w => L i w = L i x
  have inA (w) (hw : w ∈ A) : w ∈ S ∧ w ≠ u ∧ L i w = L i u ∧ L t w = L t u := by
    obtain ⟨ww, wi⟩ := mem_filter.mp hw
    obtain ⟨ws, wu, e, single⟩ := data _ ww
    have contact := three_sides edge ij ti tj e
    have hit := (contact.resolve_left (fun h => off (h.trans wi))).resolve_left
      (fun h => single _ _ ij wi (h.symm.trans vj))
    exact ⟨ws, wu, wi.trans hi, hit.symm.trans vt⟩
  have one : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨ps, pu, pi, pt⟩ := inA p hp
    obtain ⟨qs, qu, qi, qt⟩ := inA q hq
    exact no_third mult hu ps qs ti.symm pu qu pi pt qi qt
  have add : A.card + (W.filter fun w => L i w ≠ L i x).card = W.card :=
    card_filter_add_card_filter_not _
  by_contra! small
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨ws,wu,wi,wt⟩ := inA w hw
  exact high (by omega) w ws wu _ _ ti.symm wi wt

omit [DecidableEq V] in
include edge hi ij ti tj hj ht in
/-- An off-fiber witness w matching x at j determines all three
labels of any opposite witness which does not match x at j. -/
lemma miss_pattern {w v : V} (off : L i w ≠ L i x)
    (wj : L j w = L j x) (wt : L t w = L t u)
    (xv : E x v) (uv : E u v) (single : ∀ a b, a ≠ b → L a v = L a u → L b v ≠ L b u)
    (e : E v w) (miss : L j v ≠ L j x) :
    L i v = L i w ∧ L j v = L j u ∧ L t v = L t x := by
  have a := (three_sides edge ij ti tj e).imp_right
    (fun h => h.resolve_left (fun h => miss (h.trans wj)))
  have out : L i v ≠ L i x := by
    intro vi
    exact single _ _ ti.symm (vi.trans hi)
      ((a.resolve_left (fun h => off (h.symm.trans vi))).trans wt)
  obtain ⟨vt,vj⟩ := (outside_pattern edge hi ij ti tj hj ht xv uv out).resolve_left (fun h => miss h.1)
  exact ⟨a.resolve_right (fun h => ht (vt.symm.trans (h.trans wt))), vj, vt⟩

omit [DecidableEq V] in
include edge inj hi ij ti tj hj ht in
lemma align_from {w z : V} (wz : w ≠ z) (off : L i w ≠ L i x)
    (wj : L j w = L j x) (wt : L t w = L t u)
    (zo : L i z ≠ L i x) (xz : E x z) (uz : E u z) (U : Finset V) (large : 3 ≤ U.card)
    (away : x ∉ U)
    (data : ∀ v ∈ U, E x v ∧ E u v ∧ E v w ∧ E v z ∧
      (∀ a b, a ≠ b → L a v = L a u → L b v ≠ L b u)) :
    ∀ v ∈ U, L j v = L j x := by
  classical
  have missW (v) (hv : v ∈ U) :=
    miss_pattern edge hi ij ti tj hj ht off wj wt (data _ hv).1 (data _ hv).2.1
      (data _ hv).2.2.2.2 (data _ hv).2.2.1
  rcases outside_pattern edge hi ij ti tj hj ht xz uz zo with ⟨zj,zt⟩ | ⟨zt,zj⟩
  · intro v hv
    by_contra miss
    obtain ⟨_, _, _, vz, single⟩ := data _ hv
    have a := missW _ hv miss
    have b := miss_pattern edge hi ij ti tj hj ht zo zj zt (data _ hv).1 (data _ hv).2.1
      single vz miss
    exact wz (three_equal inj ij ti tj (a.1.symm.trans b.1) (wj.trans zj.symm) (wt.trans zt.symm))
  · have missZ (v) (hv : v ∈ U) :=
      miss_pattern edge hi ti.symm ij.symm tj.symm ht hj zo zt zj (data _ hv).1 (data _ hv).2.1
        (data _ hv).2.2.2.2 (data _ hv).2.2.2.1
    have few : (U.filter fun v => L j v ≠ L j x).card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      obtain ⟨up,ap⟩ := mem_filter.mp hp
      obtain ⟨uq,aq⟩ := mem_filter.mp hq
      obtain ⟨pi,pj,pt⟩ := missW p up ap
      obtain ⟨qi,qj,qt⟩ := missW q uq aq
      exact three_equal inj ij ti tj (pi.trans qi.symm) (pj.trans qj.symm) (pt.trans qt.symm)
    have hit (v) (hv : v ∈ U) (vj : L j v = L j x) : L t v ≠ L t x := by
      intro vt
      have vi := (three_sides edge ij ti tj (data _ hv).2.1).resolve_right (by
        rintro (h | h)
        · exact hj (vj.symm.trans h.symm)
        · exact ht (vt.symm.trans h.symm))
      exact away ((three_equal inj ij ti tj (vi.symm.trans hi.symm) vj vt) ▸ hv)
    have other : (U.filter fun v => L j v = L j x).card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      obtain ⟨up,ap⟩ := mem_filter.mp hp
      obtain ⟨uq,aq⟩ := mem_filter.mp hq
      obtain ⟨pi,pt,pj⟩ := missZ p up (hit p up ap)
      obtain ⟨qi,qt,qj⟩ := missZ q uq (hit q uq aq)
      exact three_equal inj ij ti tj (pi.trans qi.symm) (pj.trans qj.symm) (pt.trans qt.symm)
    have add : (U.filter fun v => L j v = L j x).card +
        (U.filter fun v => L j v ≠ L j x).card = U.card :=
      card_filter_add_card_filter_not (s := U) (fun v => L j v = L j x)
    omega

end Sides

section Alignment

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {S : Finset V} {E : V → V → Prop}
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (inj : Function.Injective (fun v i => L i v))
  (mult : ∀ v ∈ S, ∀ i j, i ≠ j →
    (S.filter (fun w => L i w = L i v) ∩ S.filter (fun w => L j w = L j v)).card ≤ 2)
  {x u : V} {i j t : Fin 3}
  (hx : x ∈ S) (hu : u ∈ S) (xu : x ≠ u) (hi : L i x = L i u)
  (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
  (hj : L j x ≠ L j u) (ht : L t x ≠ L t u)
  {U W : Finset V} (large : 3 ≤ U.card)
  (data : ∀ v ∈ U, v ∈ S ∧ v ≠ x ∧ v ≠ u ∧ E x v ∧ E u v ∧
    (∀ a b, a ≠ b → L a v = L a u → L b v ≠ L b u))
  (info : ∀ w ∈ W, w ∈ S ∧ w ≠ u ∧ w ≠ x ∧ E u w ∧ E x w ∧
    (∀ a b, a ≠ b → L a w = L a x → L b w ≠ L b x))
  (link : ∀ v ∈ U, ∀ w ∈ W, E v w)

include edge cap inj mult hx hu xu hi ij ti tj hj ht large data info link in
/-- Three or more unique witnesses would have to lie in a single
fiber of x other than the shared one. -/
lemma aligned (size : 2 ≤ W.card)
    (high : W.card ≤ 2 → ∀ w ∈ S, w ≠ u → ∀ a b, a ≠ b → L a w = L a u → L b w ≠ L b u) :
    (∀ v ∈ U, L j v = L j x) ∨ (∀ v ∈ U, L t v = L t x) := by
  have offU : ∃ v ∈ U, L i v ≠ L i x := by
    by_contra! all
    have small := two_slots cap hx hu xu hi U (by
      intro v hv
      obtain ⟨vs, vx, vu, _⟩ := data _ hv
      exact ⟨vs, vx, vu, all _ hv⟩)
    omega
  obtain ⟨v, hv, vi⟩ := offU
  have two : 2 ≤ (W.filter fun w => L i w ≠ L i x).card := by
    have aux (w) (hw : w ∈ W) : w ∈ S ∧ w ≠ u ∧ E v w ∧
        (∀ a b, a ≠ b → L a w = L a x → L b w ≠ L b x) := by
      obtain ⟨ws, wu, _, _, _, single⟩ := info _ hw
      exact ⟨ws, wu, link _ hv _ hw, single⟩
    obtain ⟨_, _, _, xv, uv, _⟩ := data _ hv
    rcases outside_pattern edge hi ij ti tj hj ht xv uv vi with ⟨a,b⟩ | ⟨a,b⟩
    · exact outside_two_aux edge mult hu hi ij ti tj vi a b W size high aux
    · exact outside_two_aux edge mult hu hi ti.symm ij.symm tj.symm vi a b W size high aux
  obtain ⟨w,hw,z,hz,wz⟩ := one_lt_card.mp two
  obtain ⟨ww,wo⟩ := mem_filter.mp hw
  obtain ⟨zw,zo⟩ := mem_filter.mp hz
  obtain ⟨_, _, _, uw, xw, _⟩ := info w ww
  obtain ⟨_, _, _, uz, xz, _⟩ := info z zw
  have away : x ∉ U := fun hu => (data _ hu).2.1 rfl
  have both (p) (hp : p ∈ U) : E x p ∧ E u p ∧ E p w ∧ E p z ∧
      (∀ a b, a ≠ b → L a p = L a u → L b p ≠ L b u) := by
    obtain ⟨_,_,_,xp,up,single⟩ := data p hp
    exact ⟨xp, up, link _ hp _ ww, link _ hp _ zw, single⟩
  rcases outside_pattern edge hi ij ti tj hj ht xw uw wo with ⟨a,b⟩ | ⟨a,b⟩
  · exact .inl (align_from edge inj hi ij ti tj hj ht wz wo a b zo xz uz U large away both)
  · exact .inr (align_from edge inj hi ti.symm ij.symm tj.symm ht hj wz wo a b zo xz uz U large away both)

include edge cap inj mult hx hu xu hi ij ti tj hj ht large data in
/-- Three aligned unique witnesses leave only two colors for the
last fiber. Count the overlap with the first fiber to save one slot. -/
lemma alignment_impossible (same : ∀ v ∈ U, L j v = L j x)
    {B : Finset V} {c : V → Fin 5} (inside : ∀ v ∈ B, v ∈ S ∧ v ≠ x ∧ v ≠ u ∧ E x v)
    (proper : (B : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (alone : ∀ v, v ∈ U ↔ v ∈ B ∧ ∀ w ∈ B, c w = c v → w = v)
    (total : 10 ≤ B.card + U.card) : False := by
  let D (a) := B.filter fun v => L a v = L a x
  have meet : ∃ v ∈ U, L i v = L i x := by
    by_contra! none
    have small := fixed_pair (x := x) (u := u) mult tj.symm U (fun _ hv => (data _ hv).1) same
      (by
        intro v hv
        obtain ⟨_, _, _, xv, uv, _⟩ := data _ hv
        rcases outside_pattern edge hi ij ti tj hj ht xv uv (none _ hv) with h | h
        · exact h.2
        exact (hj ((same v hv).symm.trans h.2)).elim)
    omega
  obtain ⟨v,hv,vi⟩ := meet
  have sub : U ⊆ D j := fun w hw => mem_filter.mpr ⟨((alone w).mp hw).1, same w hw⟩
  have one : 0 < (D i ∩ D j).card := card_pos.mpr ⟨v, mem_inter.mpr
    ⟨mem_filter.mpr ⟨((alone _).mp hv).1, vi⟩, sub hv⟩⟩
  have di := two_slots cap hx hu xu hi (D i) (by
    intro w hw
    obtain ⟨wb, eq⟩ := mem_filter.mp hw
    obtain ⟨ws, wx, wu, _⟩ := inside _ wb
    exact ⟨ws,wx,wu,eq⟩)
  have dj := three_slots cap hx j (D j) (by
    intro w hw
    obtain ⟨wb, eq⟩ := mem_filter.mp hw
    exact ⟨(inside _ wb).1, (inside _ wb).2.1, eq⟩)
  have dt : (D t).card + U.card ≤ 5 := by
    apply spare_bound (c := c) alone (filter_subset _ _)
    · rw [disjoint_left]
      intro p hp up
      obtain ⟨_,px,_,_,ep,_⟩ := data _ up
      have jp := same _ up
      have tp := (mem_filter.mp hp).2
      have ip := (three_sides edge ij ti tj ep).resolve_right (by
        rintro (h | h)
        · exact hj (jp.symm.trans h.symm)
        · exact ht (tp.symm.trans h.symm))
      exact px (three_equal inj ij ti tj (ip.symm.trans hi.symm) jp tp)
    · intro p hp q hq e
      obtain ⟨pb,pt⟩ := mem_filter.mp hp
      obtain ⟨qb,qt⟩ := mem_filter.mp hq
      by_contra pq
      exact proper pb qb pq ((edge p q).mpr ⟨t, pt.trans qt.symm⟩) e
  have cover : B ⊆ (D i ∪ D j) ∪ D t := by
    intro w hw
    have put (a) (e : L a x = L a w) : w ∈ D a := mem_filter.mpr ⟨hw, e.symm⟩
    rcases three_sides edge ij ti tj (inside _ hw).2.2.2 with h | h | h
    · exact mem_union_left _ (mem_union_left _ (put i h))
    · exact mem_union_left _ (mem_union_right _ (put j h))
    · exact mem_union_right _ (put t h)
  have le := (card_le_card cover).trans (card_union_le _ _)
  have add := card_union_add_card_inter (D i) (D j)
  omega

end Alignment

section High

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {S : Finset V} {E : V → V → Prop}
  [DecidableRel E]
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (inj : Function.Injective (fun v i => L i v))
  (mult : ∀ v ∈ S, ∀ i j, i ≠ j →
    (S.filter (fun w => L i w = L i v) ∩ S.filter (fun w => L j w = L j v)).card ≤ 2)
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  {x u : V} (hx : x ∈ S) (hu : u ∈ S) (xu : x ≠ u)
  {c : V → Fin 5}
  (pr : (↑((S.erase x).erase u) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

include edge cap inj mult bad hx hu xu pr in
/-- At either missing vertex there are exactly two colors with a unique
witness. In particular every incidence at that vertex is simple. -/
lemma holes_high :
    ∀ v ∈ S, v ≠ x → ∀ a b, a ≠ b → L a v = L a x → L b v ≠ L b x := by
  classical
  let R := (S.erase x).erase u
  let B := R.filter (E x)
  let D := R.filter (E u)
  let U := B.filter fun v => ∀ w ∈ B, c w = c v → w = v
  let W := D.filter fun v => ∀ w ∈ D, c w = c v → w = v
  have alone (v) : v ∈ U ↔ v ∈ B ∧ ∀ w ∈ B, c w = c v → w = v := mem_filter
  have other (v) : v ∈ W ↔ v ∈ D ∧ ∀ w ∈ D, c w = c v → w = v := mem_filter
  obtain ⟨total, _, high, left⟩ := witnesses edge cap inj bad hx hu xu pr U alone
  apply high
  by_contra! large
  have rev : (S.erase u).erase x = R := erase_right_comm
  have pr' : (↑((S.erase u).erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w) :=
    rev.symm ▸ (show (R : Set V).Pairwise _ from pr)
  obtain ⟨_, count, full, right⟩ :=
    witnesses edge cap inj bad hu hx xu.symm pr' W (by rw [rev]; exact other)
  obtain ⟨e, single, _⟩ := deleted_pair edge cap inj bad hx hu xu pr
  obtain ⟨i,hi⟩ := (edge _ _).mp e
  obtain ⟨j,t,ij,ti,tj⟩ :=
    (by decide : ∀ i : Fin 3, ∃ j t : Fin 3, i ≠ j ∧ t ≠ i ∧ t ≠ j) i
  have hj := single i j ij hi
  have ht := single i t ti.symm hi
  have data (v) (hv : v ∈ U) : v ∈ S ∧ v ≠ x ∧ v ≠ u ∧ E x v ∧ E u v ∧
      (∀ a b, a ≠ b → L a v = L a u → L b v ≠ L b u) := by
    obtain ⟨vs,vx,vu,xv,uv,f,_⟩ := left v hv
    exact ⟨vs,vx,vu,xv,uv,f⟩
  have info (w) (hw : w ∈ W) : w ∈ S ∧ w ≠ u ∧ w ≠ x ∧ E u w ∧ E x w ∧
      (∀ a b, a ≠ b → L a w = L a x → L b w ≠ L b x) := by
    obtain ⟨ws,wu,wx,uw,xw,f,_⟩ := right w hw
    exact ⟨ws,wu,wx,uw,xw,f⟩
  have link (v) (hv : v ∈ U) (w) (hw : w ∈ W) : E v w :=
    opposite_link (flip_edge edge) bad (cover_pair x u S) pr
      (fun p => (edge p p).mpr ⟨0,rfl⟩)
      (fun z hz ez => ((alone v).mp hv).2 z (mem_filter.mpr ⟨hz,ez⟩))
      (fun z hz ez => ((other w).mp hw).2 z (mem_filter.mpr ⟨hz,ez⟩))
  have inside (v) (hv : v ∈ B) : v ∈ S ∧ v ≠ x ∧ v ≠ u ∧ E x v := by
    obtain ⟨he, e⟩ := mem_filter.mp hv
    obtain ⟨vu, he⟩ := mem_erase.mp he
    exact ⟨mem_of_mem_erase he, ne_of_mem_erase he, vu, e⟩
  have good : (B : Set V).Pairwise (fun v w => E v w → c v ≠ c w) :=
    fun _ hv _ hw => pr (mem_filter.mp hv).1 (mem_filter.mp hw).1
  rcases aligned edge cap inj mult hx hu xu hi ij ti tj hj ht large data info link count full with h | h
  · exact alignment_impossible edge cap inj mult hx hu xu hi ij ti tj hj ht large data h
      inside good alone total
  · exact alignment_impossible edge cap inj mult hx hu xu hi ti.symm ij.symm tj.symm ht hj large
      data h inside good alone total

end High

section Contacts

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {S : Finset V} {E : V → V → Prop}
  [DecidableRel E]
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  {x u : V} {i j t : Fin 3}
  (hx : x ∈ S) (hu : u ∈ S) (xu : x ≠ u) (hi : L i x = L i u)
  (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
  (hj : L j x ≠ L j u) (ht : L t x ≠ L t u)

include edge cap hx hu xu hi ij ti tj hj ht in
/-- Two simple witnesses outside the shared fiber exhaust both possible
patterns. This would leave only four common neighbors. -/
lemma inside_witness (W : Finset V) (size : 2 ≤ W.card)
    (five : 5 ≤ (((S.erase x).erase u).filter fun v => E x v ∧ E u v).card)
    (info : ∀ w ∈ W, w ∈ S ∧ E x w ∧ E u w ∧
      ∀ v ∈ S, v ≠ w → L j v = L j w → L t v ≠ L t w) :
    ∃ w ∈ W, L i w = L i x := by
  by_contra! off
  let C := ((S.erase x).erase u).filter fun v => E x v ∧ E u v
  let P (v : V) := L i v = L i x
  have few := two_slots cap hx hu xu hi (C.filter P) (by
    intro v hv
    obtain ⟨vc, pv⟩ := mem_filter.mp hv
    obtain ⟨vu,vx⟩ := mem_erase.mp (mem_filter.mp vc).1
    exact ⟨mem_of_mem_erase vx, ne_of_mem_erase vx, vu, pv⟩)
  have pattern (w) (hw : w ∈ W) := outside_pattern edge hi ij ti tj hj ht
    (info _ hw).2.1 (info _ hw).2.2.1 (off _ hw)
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp size
  have unique (w) (hw : w ∈ W) (v) (vs : v ∈ S)
      (vj : L j v = L j w) (vt : L t v = L t w) : v = w :=
    Classical.byContradiction fun ne => (info _ hw).2.2.2 _ vs ne vj vt
  have sub : C.filter (fun v => ¬P v) ⊆ ({p,q} : Finset V) := by
    intro v hv
    obtain ⟨vc, vo⟩ := mem_filter.mp hv
    obtain ⟨vs, xv, uv⟩ := mem_filter.mp vc
    have vs' := mem_of_mem_erase (mem_of_mem_erase vs)
    have pat := outside_pattern edge hi ij ti tj hj ht xv uv vo
    simp only [mem_insert, mem_singleton]
    rcases pattern p hp with ⟨pj,pt⟩ | ⟨pt,pj⟩ <;>
      rcases pattern q hq with ⟨qj,qt⟩ | ⟨qt,qj⟩
    · exact (pq (unique q hq p (info _ hp).1 (pj.trans qj.symm) (pt.trans qt.symm))).elim
    · rcases pat with ⟨vj,vt⟩ | ⟨vt,vj⟩
      · exact .inl (unique _ hp v vs' (vj.trans pj.symm) (vt.trans pt.symm))
      · exact .inr (unique _ hq v vs' (vj.trans qj.symm) (vt.trans qt.symm))
    · rcases pat with ⟨vj,vt⟩ | ⟨vt,vj⟩
      · exact .inr (unique _ hq v vs' (vj.trans qj.symm) (vt.trans qt.symm))
      · exact .inl (unique _ hp v vs' (vj.trans pj.symm) (vt.trans pt.symm))
    · exact (pq (unique q hq p (info _ hp).1 (pj.trans qj.symm) (pt.trans qt.symm))).elim
  have out := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at out
  have add := card_filter_add_card_filter_not (s := C) P
  change 5 ≤ C.card at five
  omega

omit [DecidableEq V] [DecidableRel E] in
include edge hi ij ti tj hj ht in
lemma separate_sides {v w : V} (xv : E x v) (uv : E u v)
    (wi : L i w = L i x) (noX : ∀ a, i ≠ a → L a w ≠ L a x)
    (noU : ∀ a, i ≠ a → L a w ≠ L a u) (e : E v w) : L i v = L i x := by
  by_contra off
  have h := (three_sides edge ij ti tj e).resolve_left (fun h => off (h.trans wi))
  rcases outside_pattern edge hi ij ti tj hj ht xv uv off with ⟨a,b⟩ | ⟨a,b⟩
  · exact h.elim (fun h => noX _ ij (h.symm.trans a)) (fun h => noU _ ti.symm (h.symm.trans b))
  · exact h.elim (fun h => noU _ ij (h.symm.trans b)) (fun h => noX _ ti.symm (h.symm.trans a))

include edge cap hu ij ti tj in
/-- At most two simple members of a fiber can each have five common
neighbors with u. Every such member needs three of the six contacts at u
outside that fiber, and a contact can serve only one member. -/
lemma contact_bound (A : Finset V)
    (atU : ∀ v ∈ A, v ∈ S ∧ v ≠ u ∧ L i v = L i u ∧ L j v ≠ L j u ∧ L t v ≠ L t u)
    (simple : ∀ v ∈ A, ∀ w ∈ S, w ≠ v → ∀ a, a ≠ i →
      L i w = L i v → L a w ≠ L a v)
    (many : ∀ v ∈ A, 5 ≤ (((S.erase v).erase u).filter fun z => E v z ∧ E u z).card) :
    A.card ≤ 2 := by
  let B := S.filter fun w => E u w ∧ L i w ≠ L i u
  let D (v : V) := B.filter (E v)
  let F (a) := (S.erase u).filter fun w => L a w = L a u
  have le (a) : (F a).card ≤ 3 := three_slots cap hu a _ (by
    intro w hw
    obtain ⟨ws, h⟩ := mem_filter.mp hw
    exact ⟨mem_of_mem_erase ws, ne_of_mem_erase ws, h⟩)
  have small : B.card ≤ 6 := by
    have sub : B ⊆ F j ∪ F t := by
      intro w hw
      obtain ⟨ws,uw,off⟩ := mem_filter.mp hw
      have wu : w ≠ u := by rintro rfl; exact off rfl
      have atSide (a) (e : L a u = L a w) : w ∈ F a :=
        mem_filter.mpr ⟨mem_erase.mpr ⟨wu, ws⟩, e.symm⟩
      exact mem_union.mpr (((three_sides edge ij ti tj uw).resolve_left off.symm).imp
        (atSide j) (atSide t))
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (le j) (le t)))
  have three (v) (hv : v ∈ A) : 3 ≤ (D v).card := by
    obtain ⟨vs, vu, vi, _⟩ := atU _ hv
    let C := ((S.erase v).erase u).filter fun z => E v z ∧ E u z
    let P (z : V) := L i z = L i u
    have few := two_slots cap vs hu vu vi (C.filter P) (by
      intro z hz
      obtain ⟨zc,zp⟩ := mem_filter.mp hz
      obtain ⟨zu,zv⟩ := mem_erase.mp (mem_filter.mp zc).1
      exact ⟨mem_of_mem_erase zv, ne_of_mem_erase zv, zu, Eq.trans zp vi.symm⟩)
    have sub : C.filter (fun z => ¬ P z) ⊆ D v := by
      intro z hz
      obtain ⟨zc,zp⟩ := mem_filter.mp hz
      obtain ⟨zs,vz,uz⟩ := mem_filter.mp zc
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_of_mem_erase (mem_of_mem_erase zs), uz, zp⟩, vz⟩
    have big : 5 ≤ C.card := many _ hv
    have := card_le_card sub
    have add := card_filter_add_card_filter_not (s := C) P
    omega
  have apart : (A : Set V).PairwiseDisjoint D := by
    intro v hv w hw ne
    rw [Function.onFun, disjoint_left]
    intro z hz gz
    obtain ⟨zb,vz⟩ := mem_filter.mp hz
    obtain ⟨_,uz,zi⟩ := mem_filter.mp zb
    have wz := (mem_filter.mp gz).2
    obtain ⟨_,_,vi,vj,vt⟩ := atU v hv
    obtain ⟨ws,_,wi,wj,wt⟩ := atU w hw
    have vp := (three_sides edge ij ti tj vz).resolve_left (fun h => zi (h.symm.trans vi))
    have wp := (three_sides edge ij ti tj wz).resolve_left (fun h => zi (h.symm.trans wi))
    have clash := simple _ hv w ws ne.symm
    rcases (three_sides edge ij ti tj uz).resolve_left zi.symm with h | h
    · exact clash t ti (wi.trans vi.symm)
        ((wp.resolve_left (fun e => wj (e.trans h.symm))).trans
          (vp.resolve_left (fun e => vj (e.trans h.symm))).symm)
    · exact clash j ij.symm (wi.trans vi.symm)
        ((wp.resolve_right (fun e => wt (e.trans h.symm))).trans
          (vp.resolve_right (fun e => vt (e.trans h.symm))).symm)
  have sub : A.biUnion D ⊆ B := by
    intro w hw
    obtain ⟨v,_,d⟩ := mem_biUnion.mp hw
    exact (mem_filter.mp d).1
  have count := (card_le_card sub).trans small
  rw [card_biUnion apart] at count
  have total := (sum_le_sum (s := A) (f := fun _ => 3) three).trans count
  simp only [sum_const, smul_eq_mul] at total
  omega

end Contacts

section DoubleCritical

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {S : Finset V} {E : V → V → Prop}
  [DecidableRel E]
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (inj : Function.Injective (fun v i => L i v))
  (mult : ∀ v ∈ S, ∀ i j, i ≠ j →
    (S.filter (fun w => L i w = L i v) ∩ S.filter (fun w => L j w = L j v)).card ≤ 2)
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

set_option maxHeartbeats 800000 in
include edge cap inj mult bad in
/-- No pair deletion can save two colors. -/
lemma no_five_pair {x u : V} (hx : x ∈ S) (hu : u ∈ S) (xu : x ≠ u)
    {c : V → Fin 5}
    (pr : (↑((S.erase x).erase u) : Set V).Pairwise (fun v w => E v w → c v ≠ c w)) :
    False := by
  classical
  let R := (S.erase x).erase u
  let B := R.filter (E x)
  let D := R.filter (E u)
  let U := B.filter fun v => ∀ w ∈ B, c w = c v → w = v
  let W := D.filter fun v => ∀ w ∈ D, c w = c v → w = v
  have alone (v) : v ∈ U ↔ v ∈ B ∧ ∀ w ∈ B, c w = c v → w = v := mem_filter
  have other (v) : v ∈ W ↔ v ∈ D ∧ ∀ w ∈ D, c w = c v → w = v := mem_filter
  have rev : (S.erase u).erase x = R := erase_right_comm
  have pr' : (↑((S.erase u).erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w) :=
    rev.symm ▸ (show (R : Set V).Pairwise _ from pr)
  obtain ⟨_, leftSize, _, left⟩ := witnesses edge cap inj bad hx hu xu pr U alone
  obtain ⟨_, rightSize, _, right⟩ :=
    witnesses edge cap inj bad hu hx xu.symm pr' W (by rw [rev]; exact other)
  obtain ⟨e, single, five⟩ := deleted_pair edge cap inj bad hx hu xu pr
  obtain ⟨i,hi⟩ := (edge _ _).mp e
  obtain ⟨j,t,ij,ti,tj⟩ :=
    (by decide : ∀ i : Fin 3, ∃ j t : Fin 3, i ≠ j ∧ t ≠ i ∧ t ≠ j) i
  have hj := single i j ij hi
  have ht := single i t ti.symm hi
  have highX := holes_high edge cap inj mult bad hx hu xu pr
  have highU := holes_high edge cap inj mult bad hu hx xu.symm pr'
  obtain ⟨w,hw,wi⟩ := inside_witness edge cap hx hu xu hi ij ti tj hj ht W rightSize five (by
    intro w hw
    obtain ⟨ws,_,wx,uw,xw,_,d,hd⟩ := right w hw
    exact ⟨ws,xw,uw,fun v vs vw => holes_high edge cap inj mult bad ws hx wx hd v vs vw _ _ tj.symm⟩)
  obtain ⟨ws,wu,wx,_,_,_,_⟩ := right w hw
  have atI (v) (hv : v ∈ U) : L i v = L i x := by
    obtain ⟨_,_,_,xv,uv,_⟩ := left _ hv
    apply separate_sides edge hi ij ti tj hj ht xv uv wi
      (fun _ ne => highX _ ws wx _ _ ne wi)
      (fun _ ne => highU _ ws wu _ _ ne (wi.trans hi))
    exact opposite_link (flip_edge edge) bad (cover_pair x u S) pr
      (fun p => (edge p p).mpr ⟨0,rfl⟩)
      (fun z hz ez => ((alone v).mp hv).2 z (mem_filter.mpr ⟨hz,ez⟩))
      (fun z hz ez => ((other w).mp hw).2 z (mem_filter.mpr ⟨hz,ez⟩))
  have data (v) (hv : v ∈ insert x U) : v ∈ S ∧ v ≠ u ∧ L i v = L i u ∧
      ∃ d : V → Fin 5, (↑((S.erase v).erase u) : Set V).Pairwise
        (fun p q => E p q → d p ≠ d q) := by
    rcases mem_insert.mp hv with rfl | h
    · exact ⟨hx,xu,hi,c,pr⟩
    obtain ⟨vs,_,vu,_,_,_,d,hd⟩ := left _ h
    exact ⟨vs,vu,(atI _ h).trans hi,d,hd⟩
  have bound : (insert x U).card ≤ 2 := by
    apply contact_bound edge cap hu ij ti tj
    · intro v hv
      obtain ⟨vs,vu,vi,_⟩ := data _ hv
      exact ⟨vs,vu,vi,highU v vs vu _ _ ij vi,highU v vs vu _ _ ti.symm vi⟩
    · intro v hv z zs zv a ai
      obtain ⟨vs,vu,_,d,hd⟩ := data _ hv
      exact holes_high edge cap inj mult bad vs hu vu hd z zs zv _ _ ai.symm
    · intro v hv
      obtain ⟨vs,vu,_,d,hd⟩ := data _ hv
      exact (deleted_pair edge cap inj bad vs hu vu hd).2.2
  rw [card_insert_of_notMem (show x ∉ U from fun h => (left _ h).2.1 rfl)] at bound
  omega

end DoubleCritical

section Colors

variable {V : Type} {E : V → V → Prop} {S : Finset V}

/-- Compress the palette to a prescribed number of colors. -/
lemma compress {n m : ℕ} [NeZero m] {c : V → Fin n} (A : Finset (Fin n))
    (le : A.card ≤ m) (maps : ∀ v ∈ S, c v ∈ A)
    (proper : (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w)) :
    ∃ d : V → Fin m, (S : Set V).Pairwise (fun v w => E v w → d v ≠ d w) := by
  let f : A ↪ Fin m := (Fintype.equivFin A).toEmbedding.trans
    (Fin.castLEEmb (by simpa using le))
  refine ⟨fun v => if h : c v ∈ A then f ⟨c v,h⟩ else 0, ?_⟩
  intro v hv w hw ne e
  simp only [dif_pos (maps _ hv), dif_pos (maps _ hw)]
  exact fun eq => proper hv hw ne e (congrArg Subtype.val (f.injective eq))

variable [DecidableEq V] {L : Fin 3 → V → V} [DecidableRel E]
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (inj : Function.Injective (fun v i => L i v))
  (mult : ∀ v ∈ S, ∀ i j, i ≠ j →
    (S.filter (fun w => L i w = L i v) ∩ S.filter (fun w => L j w = L j v)).card ≤ 2)
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

include edge cap inj mult bad in
lemma twice {x : V} (hx : x ∈ S) (c : V → Fin 6)
    (proper : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w)) (a : Fin 6) :
    2 ≤ ((S.erase x).filter fun v => c v = a).card := by
  have hits : ∃ u ∈ S.erase x, E x u ∧ c u = a := by
    by_contra no
    exact bad (OMA.R_mo_143656_R2_H2_R1.fill_vertex (flip_edge edge) S x c proper a
      fun v hv e eq => no ⟨v,hv,e,eq⟩)
  obtain ⟨u,hu,_,ua⟩ := hits
  by_contra! few
  let A := (S.erase x).filter fun v => c v = a
  change A.card < 2 at few
  have only := card_le_one.mp (show A.card ≤ 1 by omega)
  have maps (v) (hv : v ∈ (S.erase x).erase u) : c v ∈ univ.erase a :=
    mem_erase.mpr ⟨fun eq => ne_of_mem_erase hv (only v
      (mem_filter.mpr ⟨mem_of_mem_erase hv, eq⟩) u (mem_filter.mpr ⟨hu, ua⟩)), mem_univ _⟩
  obtain ⟨d,hd⟩ := compress (E := E) (m := 5) (univ.erase a) (by simp) maps
    (fun _ hv _ hw => proper (mem_of_mem_erase hv) (mem_of_mem_erase hw))
  exact no_five_pair edge cap inj mult bad hx (mem_of_mem_erase hu) (ne_of_mem_erase hu).symm hd

end Colors

section Selection

variable {V : Type} [DecidableEq V] {E : V → V → Prop} {N U A B D : Finset V}
  {c : V → Fin 6} {y : V}
  (alone : ∀ v, v ∈ U ↔ v ∈ N ∧ ∀ w ∈ N, c w = c v → w = v)
  (full : ∀ a, ∃ v ∈ N, c v = a)
  (proper : (N : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

include alone full proper in
lemma select_side (side : (A : Set V).Pairwise E)
    (R : Finset V) (few : R.card ≤ 5)
    (cover : ∀ v ∈ N, v ∉ A → c v ∈ R.image c) :
    ∃ v ∈ U, v ∈ A := by
  have missing : ∃ a, a ∉ R.image c := by
    by_contra! all
    have sub : univ ⊆ R.image c := fun a _ => all a
    have h : 6 ≤ R.card := by simpa using (card_le_card sub).trans card_image_le
    omega
  obtain ⟨a,ha⟩ := missing
  obtain ⟨v,hv,cv⟩ := full a
  have sits (w) (hw : w ∈ N) (cw : c w = a) : w ∈ A :=
    Classical.byContradiction fun miss => ha (cw ▸ cover _ hw miss)
  have va := sits v hv cv
  refine ⟨v, (alone _).mpr ⟨hv, ?_⟩, va⟩
  intro w hw eq
  by_contra ne
  exact proper hw hv ne (side (sits _ hw (eq.trans cv)) va ne) eq

include alone full proper in
lemma representatives (ny : y ∈ N)
    (cover : ∀ v ∈ N, v = y ∨ v ∈ A ∨ v ∈ B ∨ v ∈ D)
    (ca : A.card ≤ 2) (cb : B.card ≤ 2) (cd : D.card ≤ 3)
    (clA : (A : Set V).Pairwise E) (clB : (B : Set V).Pairwise E)
    (clD : (D : Set V).Pairwise E)
    (near : ∀ v ∈ A ∪ B, E v y) :
    (y ∈ U ∧ ∃ v ∈ U, v ∈ D) ∨
    (2 ≤ D.card ∧ (∃ v ∈ U, v ∈ A) ∧ (∃ v ∈ U, v ∈ B) ∧ (∃ v ∈ U, v ∈ D)) := by
  have pickD : ∃ v ∈ U, v ∈ D := by
    apply select_side alone full proper clD (insert y (A ∪ B))
    · exact (card_insert_le _ _).trans
        (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add ca cb)) 1)
    intro v vn vd
    apply mem_image_of_mem
    rcases cover _ vn with rfl | va | vb | h
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_union_left _ va)
    · exact mem_insert_of_mem (mem_union_right _ vb)
    · exact (vd h).elim
  by_cases yu : y ∈ U
  · exact .inl ⟨yu,pickD⟩
  have extra : ∃ d ∈ D, d ∈ N ∧ d ≠ y ∧ c d = c y := by
    by_contra none
    apply yu
    refine (alone y).mpr ⟨ny, ?_⟩
    intro d dn eq
    by_contra dy
    rcases (cover _ dn).resolve_left dy with a | b | g
    · exact proper dn ny dy (near _ (mem_union_left _ a)) eq
    · exact proper dn ny dy (near _ (mem_union_right _ b)) eq
    · exact none ⟨d, g, dn, dy, eq⟩
  obtain ⟨d,dd,dn,dy,eq⟩ := extra
  obtain ⟨p,pu,pd⟩ := pickD
  have dp : d ≠ p := by
    rintro rfl
    exact dy (((alone _).mp pu).2 _ ny eq.symm).symm
  refine .inr ⟨one_lt_card.mpr ⟨d,dd,p,pd,dp⟩, ?_, ?_, p,pu,pd⟩
  · apply select_side alone full proper clA (B ∪ D) ((card_union_le _ _).trans (Nat.add_le_add cb cd))
    intro v vn na
    rcases cover _ vn with rfl | va | vb | vd
    · exact mem_image.mpr ⟨d, mem_union_right _ dd, eq⟩
    · exact (na va).elim
    · exact mem_image_of_mem _ (mem_union_left _ vb)
    · exact mem_image_of_mem _ (mem_union_right _ vd)
  · apply select_side alone full proper clB (A ∪ D) ((card_union_le _ _).trans (Nat.add_le_add ca cd))
    intro v vn nb
    rcases cover _ vn with rfl | va | vb | vd
    · exact mem_image.mpr ⟨d, mem_union_right _ dd, eq⟩
    · exact mem_image_of_mem _ (mem_union_left _ va)
    · exact (nb vb).elim
    · exact mem_image_of_mem _ (mem_union_right _ vd)

end Selection

section Private

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {S : Finset V} {E : V → V → Prop}
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (inj : Function.Injective (fun v i => L i v))
  {x : V} (hx : x ∈ S)
  {i j t : Fin 3} (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
  {U A B D : Finset V}
  (sideA : ∀ v ∈ A, v ∈ S ∧ v ≠ x ∧ L i v = L i x ∧ L j v ≠ L j x)
  (sideB : ∀ v ∈ B, v ∈ S ∧ v ≠ x ∧ L j v = L j x ∧ L i v ≠ L i x)
  (sideD : ∀ v ∈ D, v ∈ S ∧ v ≠ x ∧ L t v = L t x ∧ L i v ≠ L i x ∧ L j v ≠ L j x)
  (two : 2 ≤ D.card) (cl : ∀ v ∈ U, ∀ w ∈ U, E v w)

include edge cap hx ij ti tj sideA sideB sideD two cl in
/-- Three mutually adjacent witnesses, one on each side, have all
three cross labels fixed. In particular A and B cannot meet in the
third fiber through x, which already contains x and two private vertices. -/
lemma triangle_labels {a b d : V} (ua : a ∈ U) (ub : b ∈ U) (ud : d ∈ U)
    (ha : a ∈ A) (hb : b ∈ B) (hd : d ∈ D) :
    L t a = L t b ∧ L j a = L j d ∧ L i b = L i d := by
  obtain ⟨as',ax,ai,aj⟩ := sideA _ ha
  obtain ⟨bs,bx,bj,bi⟩ := sideB _ hb
  obtain ⟨_,_,dt,di,dj⟩ := sideD _ hd
  have ab : L t a = L t b :=
    ((three_sides edge ij ti tj (cl _ ua _ ub)).resolve_left
      (fun h => bi (h.symm.trans ai))).resolve_left (fun h => aj (h.trans bj))
  have diff : L t a ≠ L t x := by
    intro atx
    have ad : a ∉ D := fun h => (sideD _ h).2.2.2.1 ai
    have bd : b ∉ D := fun h => (sideD _ h).2.2.2.2 bj
    have ne : a ≠ b := by rintro rfl; exact aj bj
    have le := three_slots cap hx t (insert a (insert b D)) (by
      intro v hv
      rcases mem_insert.mp hv with rfl | h
      · exact ⟨as',ax,atx⟩
      rcases mem_insert.mp h with rfl | h'
      · exact ⟨bs,bx,ab.symm.trans atx⟩
      exact ⟨(sideD _ h').1, (sideD _ h').2.1, (sideD _ h').2.2.1⟩)
    rw [card_insert_of_notMem (show a ∉ insert b D from fun h =>
      ad ((mem_insert.mp h).resolve_left ne)), card_insert_of_notMem bd] at le
    omega
  refine ⟨ab, ?_, ?_⟩
  · exact ((three_sides edge ij ti tj (cl _ ua _ ud)).resolve_left
      (fun h => di (h.symm.trans ai))).resolve_right (fun h => diff (h.trans dt))
  · exact (three_sides edge ij ti tj (cl _ ub _ ud)).resolve_right (by
      rintro (h | h)
      · exact dj (h.symm.trans bj)
      · exact diff (ab.trans (h.trans dt)))

include edge cap inj hx ij ti tj sideA sideB sideD two cl in
lemma three_witnesses (cover : ∀ v ∈ U, v ∈ A ∨ v ∈ B ∨ v ∈ D)
    (hasA : ∃ a ∈ U, a ∈ A) (hasB : ∃ b ∈ U, b ∈ B) (hasD : ∃ d ∈ U, d ∈ D) :
    U.card ≤ 3 := by
  obtain ⟨a,ua,ha⟩ := hasA
  obtain ⟨b,ub,hb⟩ := hasB
  obtain ⟨d,ud,hd⟩ := hasD
  have tri {p q r : V} := triangle_labels edge cap hx ij ti tj sideA sideB sideD two cl
    (a := p) (b := q) (d := r)
  obtain ⟨ab,ad,bd⟩ := tri ua ub ud ha hb hd
  have sub : U ⊆ ({a,b,d} : Finset V) := by
    intro v hv
    simp only [mem_insert, mem_singleton]
    rcases cover _ hv with va | vb | vd
    · obtain ⟨vb',vd',_⟩ := tri hv ub ud va hb hd
      exact .inl (three_equal inj ij ti tj ((sideA _ va).2.2.1.trans (sideA _ ha).2.2.1.symm)
        (vd'.trans ad.symm) (vb'.trans ab.symm))
    · obtain ⟨av,_,vd'⟩ := tri ua hv ud ha vb hd
      exact .inr (.inl (three_equal inj ij ti tj (vd'.trans bd.symm)
        ((sideB _ vb).2.2.1.trans (sideB _ hb).2.2.1.symm) (av.symm.trans ab)))
    · obtain ⟨_,av,bv⟩ := tri ua ub hv ha hb vd
      exact .inr (.inr (three_equal inj ij ti tj (bv.symm.trans bd) (av.symm.trans ad)
        ((sideD _ vd).2.2.1.trans (sideD _ hd).2.2.1.symm)))
  have le := card_le_card sub
  have l1 := card_insert_le a ({b,d} : Finset V)
  have l2 := card_insert_le b ({d} : Finset V)
  rw [card_singleton] at l2
  omega

set_option maxHeartbeats 800000 in
include edge cap inj hx ij ti tj in
/-- In any deletion coloring at a doubled pair, two of the colors
occurring just once in the neighborhood have nonadjacent witnesses. -/
lemma nonadjacent_witnesses {y : V} (hy : y ∈ S) (xy : x ≠ y)
    (yi : L i y = L i x) (yj : L j y = L j x)
    (pair : ∀ v ∈ S, v ≠ x → L i v = L i x → L j v = L j x → v = y)
    {N : Finset V} (mem : ∀ v, v ∈ N ↔ v ∈ S ∧ v ≠ x ∧ E x v) (few : N.card ≤ 8)
    {c : V → Fin 6} (proper : (N : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (full : ∀ a, ∃ v ∈ N, c v = a) :
    ∃ p ∈ N, ∃ q ∈ N, ¬ E p q ∧ c p ≠ c q ∧
      (∀ w ∈ N, c w = c p → w = p) ∧ (∀ w ∈ N, c w = c q → w = q) := by
  classical
  let A := N.filter fun v => L i v = L i x ∧ L j v ≠ L j x
  let B := N.filter fun v => L j v = L j x ∧ L i v ≠ L i x
  let D := N.filter fun v => L i v ≠ L i x ∧ L j v ≠ L j x
  let U := N.filter fun v => ∀ w ∈ N, c w = c v → w = v
  have alone (v) : v ∈ U ↔ v ∈ N ∧ ∀ w ∈ N, c w = c v → w = v := mem_filter
  have cover (v) (hn : v ∈ N) : v = y ∨ v ∈ A ∨ v ∈ B ∨ v ∈ D := by
    obtain ⟨vs,vx,_⟩ := (mem _).mp hn
    by_cases vi : L i v = L i x
    · by_cases vj : L j v = L j x
      · exact .inl (pair _ vs vx vi vj)
      exact .inr (.inl (mem_filter.mpr ⟨hn,vi,vj⟩))
    by_cases vj : L j v = L j x
    · exact .inr (.inr (.inl (mem_filter.mpr ⟨hn,vj,vi⟩)))
    exact .inr (.inr (.inr (mem_filter.mpr ⟨hn,vi,vj⟩)))
  have sideA (v) (hv : v ∈ A) : v ∈ S ∧ v ≠ x ∧ L i v = L i x ∧ L j v ≠ L j x := by
    obtain ⟨vn, d⟩ := mem_filter.mp hv
    exact ⟨((mem _).mp vn).1, ((mem _).mp vn).2.1, d⟩
  have sideB (v) (hv : v ∈ B) : v ∈ S ∧ v ≠ x ∧ L j v = L j x ∧ L i v ≠ L i x := by
    obtain ⟨vn, d⟩ := mem_filter.mp hv
    exact ⟨((mem _).mp vn).1, ((mem _).mp vn).2.1, d⟩
  have sideD (v) (hv : v ∈ D) : v ∈ S ∧ v ≠ x ∧ L t v = L t x ∧ L i v ≠ L i x ∧ L j v ≠ L j x := by
    obtain ⟨vn, vi, vj⟩ := mem_filter.mp hv
    obtain ⟨vs,vx,e⟩ := (mem _).mp vn
    exact ⟨vs,vx,(((three_sides edge ij ti tj e).resolve_left vi.symm).resolve_left vj.symm).symm,vi,vj⟩
  have ca := two_slots cap hx hy xy yi.symm A (by
    intro v hv
    obtain ⟨vs,vx,vi,vj⟩ := sideA _ hv
    exact ⟨vs,vx,fun e => vj ((congrArg (L j) e).trans yj),vi⟩)
  have cb := two_slots cap hx hy xy yj.symm B (by
    intro v hv
    obtain ⟨vs,vx,vj,vi⟩ := sideB _ hv
    exact ⟨vs,vx,fun e => vi ((congrArg (L i) e).trans yi),vj⟩)
  have cd := three_slots cap hx t D (fun _ hv =>
    ⟨(sideD _ hv).1, (sideD _ hv).2.1, (sideD _ hv).2.2.1⟩)
  have fiber (Z : Finset V) (h) (same : ∀ v ∈ Z, L h v = L h x) : (Z : Set V).Pairwise E :=
    fun v hv w hw _ => (edge _ _).mpr ⟨h, (same _ hv).trans (same _ hw).symm⟩
  have ny := (mem y).mpr ⟨hy,xy.symm,(edge _ _).mpr ⟨i,yi.symm⟩⟩
  have reps := representatives alone full proper ny cover ca cb cd
    (fiber A i fun _ hv => (sideA _ hv).2.2.1) (fiber B j fun _ hv => (sideB _ hv).2.2.1)
    (fiber D t fun _ hv => (sideD _ hv).2.2.1) (by
      intro v hv
      apply (edge _ _).mpr
      rcases mem_union.mp hv with va | vb
      · exact ⟨i, (sideA _ va).2.2.1.trans yi.symm⟩
      · exact ⟨j, (sideB _ vb).2.2.1.trans yj.symm⟩)
  by_contra none
  have cl (v) (hv : v ∈ U) (w) (hw : w ∈ U) : E v w := by
    obtain ⟨vn,vo⟩ := (alone _).mp hv
    obtain ⟨wn,wo⟩ := (alone _).mp hw
    by_contra no
    exact none ⟨v,vn,w,wn,no,fun h => no ((edge _ _).mpr ⟨i,congrArg (L i) (wo _ vn h)⟩),vo,wo⟩
  have outside (d) (hd : d ∈ D) : ¬ E y d := by
    obtain ⟨_,_,_,di,dj⟩ := sideD _ hd
    intro e
    exact (common_side edge inj xy ij yi.symm yj.symm
      ((mem _).mp (mem_filter.mp hd).1).2.2 e).elim di dj
  rcases reps with ⟨yu,d,du,dd⟩ | ⟨two,ha,hb,hd⟩
  · exact outside d dd (cl y yu d du)
  obtain ⟨d,du,dd⟩ := hd
  have away : y ∉ U := fun yu => outside d dd (cl y yu d du)
  have small := three_witnesses edge cap inj hx ij ti tj sideA sideB sideD two cl
    (fun v hv => (cover v ((alone v).mp hv).1).resolve_left (fun he => away (he ▸ hv)))
    ha hb ⟨d,du,dd⟩
  have count : 12 ≤ N.card + U.card := unique_count N c U alone full
  omega

end Private

section CloseOrder

variable {V : Type} [DecidableEq V] {S : Finset V} {E : V → V → Prop}
  (sym : ∀ v w, E v w → E w v)
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  (del : ∀ x ∈ S, ∃ c : V → Fin 6,
    (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  (dup : ∀ x ∈ S, ∀ c : V → Fin 6,
    (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w) →
    ∀ a, 2 ≤ ((S.erase x).filter fun v => c v = a).card)

include dup in
lemma counted_hues {x : V} (hx : x ∈ S) {c : V → Fin 6}
    (pr : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w)) (a : Fin 6) :
    11 + ((S.erase x).filter fun v => c v = a).card ≤ S.card := by
  let F (b) := ((S.erase x).filter fun v => c v = b).card
  have all : ∑ b, F b = (S.erase x).card :=
    (card_eq_sum_card_fiberwise (f := c) (t := univ) (s := S.erase x) fun _ _ => mem_univ _).symm
  have le : 10 ≤ ∑ b ∈ univ.erase a, F b := by
    have h := sum_le_sum (s := univ.erase a) (f := fun _ => 2) (g := F)
      (fun b _ => dup _ hx _ pr b)
    simpa using h
  rw [← add_sum_erase univ F (mem_univ a), card_erase_of_mem hx] at all
  change 11 + F a ≤ S.card
  omega

include sym bad del dup in
/-- A stable triple rules out equality in the basic order bound.
Move the hole to the neighbor paired with v, then put x,v,w together. -/
lemma stable_order {x v w : V} (hx : x ∈ S) (hv : v ∈ S) (hw : w ∈ S)
    (xv : x ≠ v) (xw : x ≠ w) (vw : v ≠ w)
    (a : ¬ E x v) (b : ¬ E x w) (d : ¬ E v w) : 14 ≤ S.card := by
  obtain ⟨c,pr⟩ := del _ hx
  have hit : ∃ z ∈ S.erase x, E x z ∧ c z = c v := by
    by_contra no
    exact bad (OMA.R_mo_143656_R2_H2_R1.fill_vertex sym S x c pr (c v)
      fun z hz e eq => no ⟨z,hz,e,eq⟩)
  obtain ⟨z,hz,ez,cz⟩ := hit
  have zv : z ≠ v := fun h => a (h ▸ ez)
  have zw : z ≠ w := fun h => b (h ▸ ez)
  have zx := ne_of_mem_erase hz
  have zs := mem_of_mem_erase hz
  by_contra! few
  let A := (S.erase x).filter fun p => c p = c v
  have close : A.card ≤ 2 := by
    have n : 11 + A.card ≤ S.card := counted_hues dup hx pr (c v)
    omega
  have az : z ∈ A := mem_filter.mpr ⟨hz,cz⟩
  have av : v ∈ A.erase z := mem_erase.mpr ⟨zv.symm, mem_filter.mpr ⟨mem_erase.mpr ⟨xv.symm,hv⟩, rfl⟩⟩
  have one : (A.erase z).card ≤ 1 := by rw [card_erase_of_mem az]; omega
  let D : Finset V := {x,v,w}
  have ind : (D : Set V).Pairwise (fun p q => ¬ E p q) := by
    intro p hp q hq ne e
    have rev := sym _ _ e
    simp only [D, mem_coe, mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> first
      | exact ne rfl
      | exact a e
      | exact a rev
      | exact b e
      | exact b rev
      | exact d e
      | exact d rev
  let f (p) := if p ∈ D then c v else c p
  have old (p) (hp : p ∈ S.erase z) (out : p ∉ D) : p ∈ S.erase x ∧ c p ≠ c v := by
    have px : p ≠ x := fun h => out (mem_insert.mpr (.inl h))
    have ps := mem_erase.mpr ⟨px, mem_of_mem_erase hp⟩
    refine ⟨ps, fun eq => ?_⟩
    have pv := card_le_one.mp one p (mem_erase.mpr ⟨ne_of_mem_erase hp, mem_filter.mpr ⟨ps,eq⟩⟩) v av
    exact out (mem_insert_of_mem (mem_insert.mpr (.inl pv)))
  have good : (↑(S.erase z) : Set V).Pairwise (fun p q => E p q → f p ≠ f q) := by
    intro p hp q hq ne e
    unfold f
    split <;> split
    · exact (ind ‹p ∈ D› ‹q ∈ D› ne e).elim
    · exact (old q hq ‹q ∉ D›).2.symm
    · exact (old p hp ‹p ∉ D›).2
    · exact pr (old p hp ‹p ∉ D›).1 (old q hq ‹q ∉ D›).1 ne e
  have sub : D ⊆ (S.erase z).filter fun p => f p = c v := by
    intro p hp
    refine mem_filter.mpr ⟨?_, if_pos hp⟩
    simp only [D, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact mem_erase.mpr ⟨zx.symm,hx⟩
    · exact mem_erase.mpr ⟨zv.symm,hv⟩
    · exact mem_erase.mpr ⟨zw.symm,hw⟩
  have three : D.card = 3 := by simp [D,xv,xw,vw]
  have le := card_le_card sub
  have endBound := counted_hues dup zs good (c v)
  omega

end CloseOrder

section Rows

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {S : Finset V} {E : V → V → Prop}
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (inj : Function.Injective (fun v i => L i v))
  (mult : ∀ v ∈ S, ∀ i j, i ≠ j →
    (S.filter (fun w => L i w = L i v) ∩ S.filter (fun w => L j w = L j v)).card ≤ 2)
  {i j t : Fin 3} (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
  {T W : Finset V} (ts : T ⊆ S) (ws : W ⊆ S) (dj : Disjoint W T)
  (cross : ∀ w ∈ W, ∀ v ∈ T, L i w = L i v ∨ L j w = L j v)
  (cl : ∀ p ∈ W, ∀ q ∈ W, E p q)

include cap mult ij ts ws dj cross in
lemma two_in_row {p q : V} (hp : p ∈ W) (hq : q ∈ W) (pq : p ≠ q) :
    (T.filter fun v => L i v = L i p).card ≤ 2 := by
  by_cases h : L i p = L i q
  · apply two_slots cap (ws hp) (ws hq) pq h
    intro v hv
    obtain ⟨vt, vi⟩ := mem_filter.mp hv
    exact ⟨ts vt, fun e => disjoint_left.mp dj hp (e ▸ vt),
      fun e => disjoint_left.mp dj hq (e ▸ vt), vi⟩
  apply fixed_pair (x := p) (u := q) mult ij _ ((filter_subset _ _).trans ts) (fun _ hv => (mem_filter.mp hv).2)
  intro v hv
  obtain ⟨vt, vi⟩ := mem_filter.mp hv
  exact ((cross _ hq _ vt).resolve_left (fun eq => h (vi.symm.trans eq.symm))).symm

include cap mult ij ts ws dj cross in
/-- Two vertices on one side of a complete bipartite contact across
two coordinates leave at most four vertices on the other side. -/
lemma four_across (two : 2 ≤ W.card) : T.card ≤ 4 := by
  obtain ⟨p,hp,q,hq,pq⟩ := one_lt_card.mp two
  let F (a) := T.filter fun v => L a v = L a p
  have a : (F i).card ≤ 2 := two_in_row cap mult ij ts ws dj cross hp hq pq
  have b : (F j).card ≤ 2 := two_in_row cap mult ij.symm ts ws dj
    (fun _ hw _ hv => (cross _ hw _ hv).symm) hp hq pq
  have sub : T ⊆ F i ∪ F j := by
    intro v hv
    rcases cross _ hp _ hv with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,h.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,h.symm⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add a b))

include cap ts ws dj cross in
lemma same_row {p q : V} (hp : p ∈ W) (hq : q ∈ W) (many : 3 ≤ T.card)
    (same : L i p = L i q) : L j p = L j q := by
  by_contra ne
  have pq : p ≠ q := fun eq => ne (congrArg (L _) eq)
  have small := two_slots cap (ws hp) (ws hq) pq same T (by
    intro v hv
    refine ⟨ts hv, fun e => disjoint_left.mp dj hp (e ▸ hv),
      fun e => disjoint_left.mp dj hq (e ▸ hv), ?_⟩
    by_contra bad
    exact ne (((cross _ hp _ hv).resolve_left (Ne.symm bad)).trans
      ((cross _ hq _ hv).resolve_left (fun eq => bad (same.trans eq).symm)).symm))
  omega

include edge cap inj mult ij ti tj ts ws dj cross cl in
lemma thin_row (many : 3 ≤ T.card) (big : 3 ≤ W.card)
    (p) (hp : p ∈ W) (q) (hq : q ∈ W) (row : L i p = L i q) : p = q := by
  have eq := same_row cap ts ws dj cross hp hq many row
  have more : ∃ z ∈ W, L i z ≠ L i p := by
    by_contra! all
    have le := fixed_pair (x := p) (u := p) mult ij W ws all
      (fun v hv => same_row cap ts ws dj cross hv hp many (all v hv))
    omega
  obtain ⟨z,hz,zi⟩ := more
  have zj : L j z ≠ L j p := fun h => zi (same_row cap ts ws dj
    (fun _ hw _ hv => (cross _ hw _ hv).symm) hz hp many h)
  have sameT (v) (hv : v ∈ W) (a : L i p = L i v) (b : L j p = L j v) : L t z = L t v :=
    ((three_sides edge ij ti tj (cl _ hz _ hv)).resolve_left
      (fun h => zi (h.trans a.symm))).resolve_left (fun h => zj (h.trans b.symm))
  exact three_equal inj ij ti tj row eq ((sameT _ hp rfl rfl).symm.trans (sameT _ hq row eq))

include edge cap inj mult ij ti tj ts ws dj cross cl in
/-- The vertices missing both ends of the marked pair form a clique.
When there are at least seven vertices off the two central fibers,
only one of them can miss both ends. -/
lemma lone_vertex (many : 7 ≤ W.card + T.card) (two : 2 ≤ T.card) : W.card ≤ 1 := by
  by_contra! wbig
  have a := four_across cap mult ij ts ws dj cross wbig
  have b := four_across cap mult ij ws ts dj.symm
    (fun _ hv _ hw => (cross _ hw _ hv).imp Eq.symm Eq.symm) two
  have nt : 3 ≤ T.card := by omega
  have nw : 3 ≤ W.card := by omega
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by omega)
  let D (k) := W.filter fun w => L k w = L k v
  have one (k) (unique : ∀ p ∈ W, ∀ q ∈ W, L k p = L k q → p = q) : (D k).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨pw,pe⟩ := mem_filter.mp hp
    obtain ⟨qw,qe⟩ := mem_filter.mp hq
    exact unique _ pw _ qw (pe.trans qe.symm)
  have di := one i (thin_row edge cap inj mult ij ti tj ts ws dj cross cl nt nw)
  have dj' := one j (thin_row edge cap inj mult ij.symm tj ti ts ws dj
    (fun _ hw _ hv => (cross _ hw _ hv).symm) cl nt nw)
  have sub : W ⊆ D i ∪ D j := by
    intro w hw
    rcases cross _ hw _ hv with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw,h⟩)
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

end Rows

section FullSides

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {S : Finset V} {E : V → V → Prop}
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (mult : ∀ v ∈ S, ∀ i j, i ≠ j →
    (S.filter (fun w => L i w = L i v) ∩ S.filter (fun w => L j w = L j v)).card ≤ 2)
  {T : Finset V} (ts : T ⊆ S)

include cap ts in
lemma full_row {i j : Fin 3} {x y : V}
    (hx : x ∈ S) (hy : y ∈ S) (xo : x ∉ T) (yo : y ∉ T)
    (many : 6 ≤ T.card) (cov : ∀ v ∈ T, L i v = L i x ∨ L j v = L j y) :
    let A := T.filter fun v => L i v = L i x
    let B := T.filter fun v => L j v = L j y
    A.card = 3 ∧ Disjoint A B ∧ ∀ a ∈ S, a ∉ T → a ≠ x → L i a ≠ L i x := by
  intro A B
  have left := three_slots cap hx i A (by
    intro v hv
    obtain ⟨vt,vi⟩ := mem_filter.mp hv
    exact ⟨ts vt, fun h => xo (h ▸ vt), vi⟩)
  have right := three_slots cap hy j B (by
    intro v hv
    obtain ⟨vt,vj⟩ := mem_filter.mp hv
    exact ⟨ts vt, fun h => yo (h ▸ vt), vj⟩)
  have sub : T ⊆ A ∪ B := by
    intro v hv
    rcases cov v hv with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hv,h⟩)
  have n := card_le_card sub
  have add := card_union_add_card_inter A B
  refine ⟨by omega, disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega)), ?_⟩
  intro a ha out ax eq
  have le := two_slots cap hx ha ax.symm eq.symm A (by
    intro v hv
    obtain ⟨vt,vi⟩ := mem_filter.mp hv
    exact ⟨ts vt,fun h => xo (h ▸ vt),fun h => out (h ▸ vt),vi⟩)
  omega

include edge cap mult ts in
/-- If all six exterior slots are needed at the remaining vertex z,
a vertex a on the i-side misses two mutually nonadjacent slots. -/
lemma six_outside {i j t : Fin 3} (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
    {x y z a : V} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (ha : a ∈ S)
    (xo : x ∉ T) (yo : y ∉ T) (zo : z ∉ T) (ao : a ∉ T)
    (ax : a ≠ x) (ay : a ≠ y) (az : a ≠ z)
    (ai : L i a = L i x) (miss : ∀ v ∈ T, L i v ≠ L i x)
    (six : 6 ≤ T.card)
    (tags : ∀ v ∈ T, L t v = L t x ∨ L t v = L t y)
    (rows : ∀ v ∈ T, L i v = L i z ∨ L j v = L j z) :
    ∃ p ∈ T, ∃ q ∈ T, ¬ E a p ∧ ¬ E a q ∧ ¬ E p q := by
  let P := T.filter fun v => L i v = L i z
  let Q := T.filter fun v => L j v = L j z
  have tx := (full_row cap ts hx hy xo yo six tags).2.2 a ha ao ax
  have ty := (full_row cap ts hy hx yo xo six (fun v hv => (tags v hv).symm)).2.2 a ha ao ay
  obtain ⟨pc, dis, _⟩ := full_row cap ts hz hz zo zo six rows
  obtain ⟨qc, _, noJ⟩ := full_row cap ts hz hz zo zo six (fun v hv => (rows v hv).symm)
  change P.card = 3 at pc
  change Q.card = 3 at qc
  change Disjoint P Q at dis
  have first : ∃ p ∈ P, L j p ≠ L j a := by
    by_contra! all
    have le := fixed_pair (x := z) (u := a) mult ij P ((filter_subset _ _).trans ts)
      (fun _ hv => (mem_filter.mp hv).2) all
    omega
  obtain ⟨p,hp,pj⟩ := first
  have second : ∃ q ∈ Q, L t q ≠ L t p := by
    by_contra! all
    have le := fixed_pair (x := z) (u := p) mult tj.symm Q ((filter_subset _ _).trans ts)
      (fun _ hv => (mem_filter.mp hv).2) all
    omega
  obtain ⟨q,hq,qt⟩ := second
  obtain ⟨pt,pi⟩ := mem_filter.mp hp
  obtain ⟨qu,qj⟩ := mem_filter.mp hq
  have away (v) (vt : v ∈ T) (vj : L j v ≠ L j a) : ¬ E a v := by
    intro e
    rcases three_sides edge ij ti tj e with h | h | h
    · exact miss _ vt (h.symm.trans ai)
    · exact vj h.symm
    · exact (tags _ vt).elim (fun l => tx (h.trans l)) (fun l => ty (h.trans l))
  refine ⟨p,pt,q,qu,away _ pt pj,away _ qu (fun h => noJ _ ha ao az (h.symm.trans qj)),?_⟩
  intro e
  rcases three_sides edge ij ti tj e with h | h | h
  · exact disjoint_left.mp dis (mem_filter.mpr ⟨qu,h.symm.trans pi⟩) hq
  · exact disjoint_left.mp dis hp (mem_filter.mpr ⟨pt,h.trans qj⟩)
  · exact qt h.symm

end FullSides

section Order

variable {V : Type} [DecidableEq V] {S : Finset V} {L : Fin 3 → V → V} {E : V → V → Prop}
  [DecidableRel E]
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (inj : Function.Injective (fun v i => L i v))
  (mult : ∀ v ∈ S, ∀ i j, i ≠ j →
    (S.filter (fun w => L i w = L i v) ∩ S.filter (fun w => L j w = L j v)).card ≤ 2)
  (low : ∀ v ∈ S, 6 ≤ ((S.erase v).filter (E v)).card)
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  (del : ∀ x ∈ S, ∃ c : V → Fin 6,
    (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

include low in
lemma exits {C : Finset V} {x : V} (small : C.card ≤ 6) (hx : x ∈ S) (xc : x ∈ C) :
    ∃ v ∈ S \ C, E x v := by
  by_contra none
  have sub : (S.erase x).filter (E x) ⊆ C.erase x := by
    intro v hv
    obtain ⟨he,e⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨ne_of_mem_erase he, Classical.byContradiction fun no =>
      none ⟨v, mem_sdiff.mpr ⟨mem_of_mem_erase he, no⟩,e⟩⟩
  have h := (low _ hx).trans (card_le_card sub)
  rw [card_erase_of_mem xc] at h
  omega

set_option maxHeartbeats 1000000 in
include edge cap inj mult low bad del in
lemma marked_order {x y : V} {i j t : Fin 3} (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y)
    (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j)
    (yi : L i y = L i x) (yj : L j y = L j x)
    (extra : ∃ a ∈ S, L i a = L i x ∧ L j a ≠ L j x) : 14 ≤ S.card := by
  have dup {v : V} := twice edge cap inj mult bad (x := v)
  have n : 13 ≤ S.card := by
    obtain ⟨c,hc⟩ := del x hx
    have h := counted_hues (fun _ h => dup h) hx hc 0
    have h' := dup hx c hc 0
    omega
  have yt : L t y ≠ L t x := fun h => xy (three_equal inj ij ti tj yi yj h).symm
  let F a := S.filter fun v => L a v = L a x
  let C := F i ∪ F j
  have xs : x ∈ F i ∩ F j := mem_inter.mpr ⟨mem_filter.mpr ⟨hx,rfl⟩,mem_filter.mpr ⟨hx,rfl⟩⟩
  have ys : y ∈ F i ∩ F j := mem_inter.mpr ⟨mem_filter.mpr ⟨hy,yi⟩,mem_filter.mpr ⟨hy,yj⟩⟩
  have small : C.card ≤ 6 := by
    have h : 1 < (F i ∩ F j).card := one_lt_card.mpr ⟨_,xs,_,ys,xy⟩
    have a : (F i).card ≤ 4 := cap _ _
    have b : (F j).card ≤ 4 := cap _ _
    have add : C.card + (F i ∩ F j).card = _ := card_union_add_card_inter (F i) (F j)
    omega
  let H := S \ C
  let T := H.filter fun v => L t v = L t x ∨ L t v = L t y
  let W := H \ T
  have th : T ⊆ H := filter_subset _ _
  have wh : W ⊆ H := sdiff_subset
  have hs : H ⊆ S := sdiff_subset
  have ts := th.trans hs
  have ws := wh.trans hs
  have dj : Disjoint W T := disjoint_left.mpr fun _ hv => (mem_sdiff.mp hv).2
  have many : 7 ≤ W.card + T.card := by
    have cs : C ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
    have h : H.card + C.card = S.card := card_sdiff_add_card_eq_card cs
    rw [show W.card + T.card = H.card from card_sdiff_add_card_eq_card th]
    omega
  have out (v) (hv : v ∈ H) : L i v ≠ L i x ∧ L j v ≠ L j x := by
    obtain ⟨vs,vc⟩ := mem_sdiff.mp hv
    exact ⟨fun h => vc (mem_union_left _ (mem_filter.mpr ⟨vs,h⟩)),
      fun h => vc (mem_union_right _ (mem_filter.mpr ⟨vs,h⟩))⟩
  have touchX (v) (hv : v ∈ H) (e : E x v) : L t v = L t x :=
    (((three_sides edge ij ti tj e).resolve_left (out _ hv).1.symm).resolve_left (out _ hv).2.symm).symm
  have touchY (v) (hv : v ∈ H) (e : E y v) : L t v = L t y :=
    (((three_sides edge ij ti tj e).resolve_left (fun h => (out _ hv).1 (h.symm.trans yi))).resolve_left
      (fun h => (out _ hv).2 (h.symm.trans yj))).symm
  have two : 2 ≤ T.card := by
    obtain ⟨v,vh,xv⟩ := exits low small hx (mem_union_left _ (mem_inter.mp xs).1)
    obtain ⟨w,whereW,yw⟩ := exits low small hy (mem_union_left _ (mem_inter.mp ys).1)
    have a := touchX v vh xv
    have b := touchY w whereW yw
    exact one_lt_card.mpr ⟨v,mem_filter.mpr ⟨vh,.inl a⟩,w,mem_filter.mpr ⟨whereW,.inr b⟩,
      fun h => yt (b.symm.trans ((congrArg (L t) h.symm).trans a))⟩
  by_contra! few
  have connected (p) (hp : p ∈ S) (q) (hq : q ∈ S) (r) (hr : r ∈ S)
      (pq : ¬ E p q) (pr : ¬ E p r) : E q r := by
    have ne (a b : V) (n : ¬ E a b) : a ≠ b := fun h => n ((edge _ _).mpr ⟨i,congrArg (L _) h⟩)
    by_contra qr
    exact (not_le.mpr few) (stable_order (flip_edge edge) bad del (fun _ h => dup h) hp hq hr
      (ne _ _ pq) (ne _ _ pr) (ne _ _ qr) pq pr qr)
  have diff (w) (hw : w ∈ W) : L t w ≠ L t x ∧ L t w ≠ L t y := by
    obtain ⟨h,no⟩ := mem_sdiff.mp hw
    exact ⟨fun e => no (mem_filter.mpr ⟨h,.inl e⟩), fun e => no (mem_filter.mpr ⟨h,.inr e⟩)⟩
  have touch (w) (hw : w ∈ W) (v) (hv : v ∈ H) : E w v := by
    by_cases xv : E x v
    · apply connected y hy w (ws hw) v (hs hv)
      · exact fun yw => (diff _ hw).2 (touchY w (wh hw) yw)
      · exact fun yv => yt ((touchY v hv yv).symm.trans (touchX v hv xv))
    exact connected x hx w (ws hw) v (hs hv) (fun xw => (diff _ hw).1 (touchX w (wh hw) xw)) xv
  have cross (w) (hw : w ∈ W) (v) (hv : v ∈ T) : L i w = L i v ∨ L j w = L j v := by
    rcases three_sides edge ij ti tj (touch w hw v (th hv)) with h | h | h
    · exact .inl h
    · exact .inr h
    exact ((mem_filter.mp hv).2.elim (fun e => (diff _ hw).1 (h.trans e))
      (fun e => (diff _ hw).2 (h.trans e))).elim
  have lone := lone_vertex edge cap inj mult ij ti tj ts ws dj cross
    (fun _ hw _ hv => touch _ hw _ (wh hv)) many two
  have xo : x ∉ T := fun h => (out _ (th h)).1 rfl
  have yo : y ∉ T := fun h => (out _ (th h)).1 yi
  have tags (v) (hv : v ∈ T) : L t v = L t x ∨ L t v = L t y := (mem_filter.mp hv).2
  have six : 6 ≤ T.card := by omega
  have upper : T.card ≤ 6 := by
    let A p := T.filter fun v => L t v = L t p
    have le (p) (hp : p ∈ S) (po : p ∉ T) : (A p).card ≤ 3 := three_slots cap hp _ _ (by
      intro v hv
      obtain ⟨vt, e⟩ := mem_filter.mp hv
      exact ⟨ts vt,fun h => po (h ▸ vt),e⟩)
    have sub : T ⊆ A x ∪ A y := by
      intro v hv
      rcases tags v hv with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hv,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hv,h⟩)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (le _ hx xo) (le _ hy yo)))
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨a,ha,ai,aj⟩ := extra
  have ao : a ∉ T := fun h => (out _ (th h)).1 ai
  have ax : a ≠ x := fun e => aj (congrArg (L _) e)
  have ay : a ≠ y := fun e => aj ((congrArg (L _) e).trans yj)
  have az : a ≠ z := fun e => (out _ (wh hz)).1 ((congrArg (L _) e.symm).trans ai)
  obtain ⟨p,hp,q,hq,ap,aq,pq⟩ :=
    six_outside edge cap mult ts ij ti tj hx hy (ws hz) ha xo yo (disjoint_left.mp dj hz) ao
      ax ay az ai (fun _ h => (out _ (th h)).1) six tags
      (fun _ hv => (cross _ hz _ hv).imp Eq.symm Eq.symm)
  exact pq (connected a ha p (ts hp) q (ts hq) ap aq)

end Order

section Partition

variable {V : Type} [DecidableEq V] {S P Q R : Finset V} {E : V → V → Prop}
  (sym : ∀ v w, E v w → E w v)

/-- Combine two stable sets with four remaining colors. -/
lemma six_parts (cover : ∀ v ∈ S, v ∈ P ∨ v ∈ Q ∨ v ∈ R)
    (ip : (P : Set V).Pairwise fun v w => ¬ E v w)
    (iq : (Q : Set V).Pairwise fun v w => ¬ E v w)
    {d : V → Fin 4} (good : (R : Set V).Pairwise (fun v w => E v w → d v ≠ d w)) :
    let f (v) := if v ∈ P then (0 : Fin 6) else if v ∈ Q then 1 else (d v).succ.succ
    (S : Set V).Pairwise (fun v w => E v w → f v ≠ f w) := by
  intro f v hv w hw ne e
  have out (p) (hp : p ∈ S) (a : p ∉ P) (b : p ∉ Q) : p ∈ R :=
    ((cover _ hp).resolve_left a).resolve_left b
  unfold f
  split
  · split
    · exact (ip ‹v ∈ P› ‹w ∈ P› ne e).elim
    split
    · decide
    exact (Fin.succ_ne_zero _).symm
  split
  · split
    · decide
    split
    · exact (iq ‹v ∈ Q› ‹w ∈ Q› ne e).elim
    exact (by decide : ∀ a : Fin 4, (1 : Fin 6) ≠ a.succ.succ) _
  split
  · exact Fin.succ_ne_zero _
  split
  · exact ((by decide : ∀ a : Fin 4, (1 : Fin 6) ≠ a.succ.succ) _).symm
  · intro eq
    exact good (out v hv ‹v ∉ P› ‹v ∉ Q›) (out w hw ‹w ∉ P› ‹w ∉ Q›) ne e
      (Fin.succ_injective _ (Fin.succ_injective _ eq))

include sym in
lemma stable_insert {x : V} (ind : (P : Set V).Pairwise fun v w => ¬ E v w)
    (avoid : ∀ v ∈ P, ¬ E x v) :
    (↑(insert x P) : Set V).Pairwise fun v w => ¬ E v w := by
  intro v hv w hw ne e
  rcases mem_insert.mp hv with rfl | vp
  · exact avoid w ((mem_insert.mp hw).resolve_left ne.symm) e
  rcases mem_insert.mp hw with rfl | wp
  · exact avoid v vp (sym _ _ e)
  exact ind vp wp ne e

omit [DecidableEq V] in
lemma restrict_set {T : Finset V} {rel : V → V → Prop} (sub : T ⊆ S)
    (good : (S : Set V).Pairwise rel) : (T : Set V).Pairwise rel :=
  fun _ hv _ hw => good (sub hv) (sub hw)

variable {x p q : V}
  (ps : P ⊆ S.erase x) (qs : Q ⊆ S.erase x) (dj : Disjoint P Q)
  (ip : (P : Set V).Pairwise fun v w => ¬ E v w)
  (iq : (Q : Set V).Pairwise fun v w => ¬ E v w)
  (hp : p ∈ P) (hq : q ∈ Q)
  (xp : ∀ v ∈ P, E x v → v = p) (xq : ∀ v ∈ Q, E x v → v = q)
  (pq : ¬ E p q)
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))

include sym ip iq xq pq bad in
/-- Some neighbor of q in P must have a second contact with Q.
Otherwise move q into P and all of its contacts into Q, freeing x. -/
lemma bridge [DecidableRel E] (xp : ∀ v ∈ P, E x v → v = p)
    {d : V → Fin 4} (good : (↑(S.erase x \ (P ∪ Q)) : Set V).Pairwise
      (fun v w => E v w → d v ≠ d w)) :
    ∃ r ∈ P, E q r ∧ ∃ s ∈ Q, s ≠ q ∧ E r s := by
  by_contra no
  let A := P.filter fun v => ¬ E q v
  let B := P.filter (E q)
  have pa := stable_insert (x := q) sym (restrict_set (show A ⊆ P from filter_subset _ _) ip)
    (fun _ ha => (mem_filter.mp ha).2)
  have qb : (↑(Q.erase q ∪ B) : Set V).Pairwise fun v w => ¬ E v w := by
    have miss (r) (hr : r ∈ B) (s) (hs : s ∈ Q.erase q) (e : E r s) : False :=
      no ⟨r, (mem_filter.mp hr).1, (mem_filter.mp hr).2, s,
        mem_of_mem_erase hs, ne_of_mem_erase hs, e⟩
    intro v hv w hw ne e
    rcases mem_union.mp hv with vq | vb <;> rcases mem_union.mp hw with wq | wb
    · exact iq (mem_of_mem_erase vq) (mem_of_mem_erase wq) ne e
    · exact miss _ wb _ vq (sym _ _ e)
    · exact miss _ vb _ wq e
    · exact ip (mem_filter.mp vb).1 (mem_filter.mp wb).1 ne e
  have free (v) (hv : v ∈ Q.erase q ∪ B) (e : E x v) : False := by
    rcases mem_union.mp hv with h | h
    · exact ne_of_mem_erase h (xq _ (mem_of_mem_erase h) e)
    obtain ⟨vp,ev⟩ := mem_filter.mp h
    exact pq (xp _ vp e ▸ sym _ _ ev)
  have qc := stable_insert sym qb free
  have cover (v) (hv : v ∈ S) :
      v ∈ insert q A ∨ v ∈ insert x (Q.erase q ∪ B) ∨ v ∈ S.erase x \ (P ∪ Q) := by
    by_cases vx : v = x
    · exact .inr (.inl (mem_insert.mpr (.inl vx)))
    by_cases vq : v = q
    · exact .inl (mem_insert.mpr (.inl vq))
    by_cases vp : v ∈ P
    · by_cases e : E q v
      · exact .inr (.inl (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨vp,e⟩))))
      exact .inl (mem_insert_of_mem (mem_filter.mpr ⟨vp,e⟩))
    by_cases h : v ∈ Q
    · exact .inr (.inl (mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨vq,h⟩))))
    exact .inr (.inr (mem_sdiff.mpr ⟨mem_erase.mpr ⟨vx,hv⟩,fun he => (mem_union.mp he).elim vp h⟩))
  exact bad ⟨_, six_parts cover pa qc good⟩

include ip iq in
lemma part_sizes
    (dup : ∀ c : V → Fin 6, (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w) →
      ∀ a, 2 ≤ ((S.erase x).filter (fun v => c v = a)).card)
    {d : V → Fin 4} (good : (↑(S.erase x \ (P ∪ Q)) : Set V).Pairwise
      (fun v w => E v w → d v ≠ d w)) :
    2 ≤ P.card ∧ 2 ≤ Q.card ∧ 8 ≤ (S.erase x \ (P ∪ Q)).card := by
  let M := S.erase x
  let F := M \ (P ∪ Q)
  let f (v) := if v ∈ P then (0 : Fin 6) else if v ∈ Q then 1 else (d v).succ.succ
  have cover (v) (hv : v ∈ M) : v ∈ P ∨ v ∈ Q ∨ v ∈ F := by
    by_cases vp : v ∈ P
    · exact .inl vp
    by_cases vq : v ∈ Q
    · exact .inr (.inl vq)
    exact .inr (.inr (mem_sdiff.mpr ⟨hv,fun h => (mem_union.mp h).elim vp vq⟩))
  have pr : (M : Set V).Pairwise (fun v w => E v w → f v ≠ f w) := six_parts cover ip iq good
  have one : ∀ a : Fin 4, (a.succ.succ : Fin 6) ≠ 1 := by decide
  have left : M.filter (fun v => f v = 0) ⊆ P := by
    intro v hv
    have h := (mem_filter.mp hv).2
    unfold f at h
    split at h
    · assumption
    split at h
    · exact (by decide : (1 : Fin 6) ≠ 0) h |>.elim
    exact (Fin.succ_ne_zero _ h).elim
  have right : M.filter (fun v => f v = 1) ⊆ Q := by
    intro v hv
    have h := (mem_filter.mp hv).2
    unfold f at h
    split at h
    · exact (by decide : (0 : Fin 6) ≠ 1) h |>.elim
    split at h
    · assumption
    exact (one _ h).elim
  refine ⟨(dup f pr 0).trans (card_le_card left), (dup f pr 1).trans (card_le_card right), ?_⟩
  have two (b : Fin 4) : 2 ≤ (F.filter fun v => d v = b).card := by
    apply (dup f pr b.succ.succ).trans
    apply card_le_card
    intro v hv
    obtain ⟨vm, h⟩ := mem_filter.mp hv
    unfold f at h
    split at h
    · exact (Fin.succ_ne_zero _ h.symm).elim
    split at h
    · exact (one b h.symm).elim
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨vm, fun e => (mem_union.mp e).elim ‹v ∉ P› ‹v ∉ Q›⟩,
      Fin.succ_injective _ (Fin.succ_injective _ h)⟩
  have le := sum_le_sum (s := univ) fun b _ => two b
  rw [← card_eq_sum_card_fiberwise (f := d) (s := F) (t := univ) (fun _ _ => mem_univ _)] at le
  simpa using le

end Partition

section Maximal

variable {V : Type} [DecidableEq V] {S P Q R : Finset V} {E : V → V → Prop}
  (sym : ∀ v w, E v w → E w v)
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  {x p q : V}

include sym bad in
lemma block_end (ip : (P : Set V).Pairwise fun v w => ¬ E v w)
    (iq : (Q : Set V).Pairwise fun v w => ¬ E v w)
    (xp : ∀ v ∈ P, E x v → v = p)
    {d : V → Fin 4} (pr : (↑(insert p (S.erase x \ (P ∪ Q))) : Set V).Pairwise
      (fun v w => E v w → d v ≠ d w)) : False := by
  have ps := stable_insert (x := x) sym (restrict_set (erase_subset p P) ip)
    (fun v hv e => ne_of_mem_erase hv (xp v (mem_of_mem_erase hv) e))
  apply bad
  refine ⟨_, six_parts ?_ ps iq pr⟩
  intro v hv
  by_cases vx : v = x
  · exact .inl (mem_insert.mpr (.inl vx))
  by_cases vp : v = p
  · exact .inr (.inr (mem_insert.mpr (.inl vp)))
  by_cases h : v ∈ P
  · exact .inl (mem_insert_of_mem (mem_erase.mpr ⟨vp,h⟩))
  by_cases g : v ∈ Q
  · exact .inr (.inl g)
  exact .inr (.inr (mem_insert_of_mem
    (mem_sdiff.mpr ⟨mem_erase.mpr ⟨vx,hv⟩,fun or' => (mem_union.mp or').elim h g⟩)))

include bad in
lemma block_center (ip : (P : Set V).Pairwise fun v w => ¬ E v w)
    (iq : (Q : Set V).Pairwise fun v w => ¬ E v w)
    {d : V → Fin 4} (pr : (↑(insert x (S.erase x \ (P ∪ Q))) : Set V).Pairwise
      (fun v w => E v w → d v ≠ d w)) : False := by
  apply bad
  refine ⟨_, six_parts ?_ ip iq pr⟩
  intro v hv
  by_cases vx : v = x
  · exact .inr (.inr (mem_insert.mpr (.inl vx)))
  by_cases h : v ∈ P
  · exact .inl h
  by_cases g : v ∈ Q
  · exact .inr (.inl g)
  exact .inr (.inr (mem_insert_of_mem
    (mem_sdiff.mpr ⟨mem_erase.mpr ⟨vx,hv⟩,fun or' => (mem_union.mp or').elim h g⟩)))

lemma delete_one {v : V} :
    S.erase x \ (P.erase v ∪ Q) ⊆ insert v (S.erase x \ (P ∪ Q)) := by
  intro w hw
  obtain ⟨ws,no⟩ := mem_sdiff.mp hw
  by_cases e : w = v
  · exact mem_insert.mpr (.inl e)
  apply mem_insert_of_mem
  refine mem_sdiff.mpr ⟨ws, fun h => no ?_⟩
  rcases mem_union.mp h with h | h
  · exact mem_union_left _ (mem_erase.mpr ⟨e,h⟩)
  · exact mem_union_right _ h

set_option maxHeartbeats 800000 in
include sym bad in
/-- Choose the two independent sides as small as possible, keeping p
and q as the only neighbors of x in their respective sides. Every other
vertex can be handled by four colors, and no further vertex can join them. -/
lemma smallest_sides {c : V → Fin 6}
    (pr : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (hp : p ∈ S.erase x) (hq : q ∈ S.erase x) (ne : c p ≠ c q)
    (xp : ∀ v ∈ S.erase x, E x v → c v = c p → v = p)
    (xq : ∀ v ∈ S.erase x, E x v → c v = c q → v = q) :
    ∃ P Q : Finset V, P ⊆ S.erase x ∧ Q ⊆ S.erase x ∧ Disjoint P Q ∧
      (P : Set V).Pairwise (fun v w => ¬ E v w) ∧ (Q : Set V).Pairwise (fun v w => ¬ E v w) ∧
      p ∈ P ∧ q ∈ Q ∧ (∀ v ∈ P, E x v → v = p) ∧ (∀ v ∈ Q, E x v → v = q) ∧
      (let R := S.erase x \ (P ∪ Q)
       (∃ d : V → Fin 4, (R : Set V).Pairwise (fun v w => E v w → d v ≠ d w)) ∧
       ∀ v ∈ S, v ∉ R → ¬ ∃ d : V → Fin 4, (↑(insert v R) : Set V).Pairwise
         (fun w z => E w z → d w ≠ d z)) := by
  classical
  let M := S.erase x
  let stable (D : Finset V) := (D : Set V).Pairwise fun v w => ¬ E v w
  let fits (D : Finset V) := ∃ d : V → Fin 4, (D : Set V).Pairwise (fun v w => E v w → d v ≠ d w)
  let good (P Q : Finset V) := Disjoint P Q ∧ stable P ∧ stable Q ∧
    p ∈ P ∧ q ∈ Q ∧ (∀ v ∈ P, E x v → v = p) ∧ (∀ v ∈ Q, E x v → v = q) ∧ fits (M \ (P ∪ Q))
  let domain := (M.powerset ×ˢ M.powerset).filter fun z => good z.1 z.2
  have eligible (P Q) (ps : P ⊆ M) (qs : Q ⊆ M) (ok : good P Q) : (P,Q) ∈ domain :=
    mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ps, mem_powerset.mpr qs⟩, ok⟩
  let F (a) := M.filter fun v => c v = a
  have st (a) : stable (F a) := by
    intro v hv w hw vw e
    obtain ⟨vs,va⟩ := mem_filter.mp hv
    obtain ⟨ws,wa⟩ := mem_filter.mp hw
    exact pr vs ws vw e (va.trans wa.symm)
  have init : good (F (c p)) (F (c q)) := by
    refine ⟨disjoint_left.mpr (fun _ hv hw =>
      ne ((mem_filter.mp hv).2.symm.trans (mem_filter.mp hw).2)), st _, st _,
      mem_filter.mpr ⟨hp,rfl⟩, mem_filter.mpr ⟨hq,rfl⟩,
      fun v hv e => xp v (mem_filter.mp hv).1 e (mem_filter.mp hv).2,
      fun v hv e => xq v (mem_filter.mp hv).1 e (mem_filter.mp hv).2, ?_⟩
    apply compress (c := c) ((univ.erase (c p)).erase (c q))
    · simp [ne.symm]
    · intro v hv
      obtain ⟨vm,none⟩ := mem_sdiff.mp hv
      exact mem_erase.mpr ⟨fun e => none (mem_union_right _ (mem_filter.mpr ⟨vm,e⟩)),
        mem_erase.mpr ⟨fun e => none (mem_union_left _ (mem_filter.mpr ⟨vm,e⟩)), mem_univ _⟩⟩
    · exact restrict_set sdiff_subset pr
  obtain ⟨⟨A,B⟩,mem,best⟩ := exists_min_image domain (fun z => z.1.card + z.2.card)
    ⟨_,eligible _ _ (filter_subset _ _) (filter_subset _ _) init⟩
  obtain ⟨dom,ok⟩ := mem_filter.mp mem
  obtain ⟨as',bs⟩ := mem_product.mp dom
  have am : A ⊆ M := mem_powerset.mp as'
  have bm : B ⊆ M := mem_powerset.mp bs
  obtain ⟨dj,ia,ib,ap,bq,pa,qb,fit⟩ := (show good A B from ok)
  refine ⟨A,B,am,bm,dj,ia,ib,ap,bq,pa,qb,fit,?_⟩
  have minimal (P Q) (ps : P ⊆ M) (qs : Q ⊆ M) (h : good P Q) : A.card + B.card ≤ P.card + Q.card :=
    best _ (eligible _ _ ps qs h)
  rintro v vs out ⟨d,hd⟩
  by_cases vx : v = x
  · subst v; exact block_center bad ia ib hd
  by_cases vp : v = p
  · subst v; exact block_end sym bad ia ib pa hd
  by_cases vq : v = q
  · subst v
    rw [union_comm A B] at hd
    exact block_end sym bad ib ia qb hd
  have whereV : v ∈ A ∪ B := Classical.byContradiction fun no =>
    out (mem_sdiff.mpr ⟨mem_erase.mpr ⟨vx, vs⟩, no⟩)
  rcases mem_union.mp whereV with va | vb
  · have h := minimal (A.erase v) B ((erase_subset _ _).trans am) bm
      ⟨dj.mono_left (erase_subset _ _), restrict_set (erase_subset _ _) ia, ib,
        mem_erase.mpr ⟨Ne.symm vp, ap⟩, bq, (fun w h => pa _ (mem_of_mem_erase h)), qb,
        d, restrict_set delete_one hd⟩
    rw [card_erase_of_mem va] at h
    have := card_pos.mpr (show A.Nonempty from ⟨v,va⟩)
    omega
  · have sub : M \ (A ∪ B.erase v) ⊆ insert v (M \ (A ∪ B)) := by
      rw [union_comm A (B.erase v), union_comm A B]
      exact delete_one
    have h := minimal A (B.erase v) am ((erase_subset _ _).trans bm)
      ⟨dj.mono_right (erase_subset _ _), ia, restrict_set (erase_subset _ _) ib,
        ap, mem_erase.mpr ⟨Ne.symm vq, bq⟩, pa, (fun w h => qb _ (mem_of_mem_erase h)),
        d, restrict_set sub hd⟩
    rw [card_erase_of_mem vb] at h
    have := card_pos.mpr (show B.Nonempty from ⟨v,vb⟩)
    omega

end Maximal

section Pairs

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {S N : Finset V} {E : V → V → Prop}
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  (cap : ∀ i v, (S.filter fun w => L i w = L i v).card ≤ 4)
  (inj : Function.Injective (fun v i => L i v))
  {x y z : V} (hx : x ∈ S) (hy : y ∈ S)
  (mem : ∀ v, v ∈ N ↔ v ∈ S ∧ v ≠ x ∧ E x v)
  {c : V → Fin 6}
  (pr : (N : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  (full : ∀ a, ∃ v ∈ N, c v = a)

include edge cap hx mem in
/-- Every doubled neighbor consumes at least one extra slot. -/
lemma two_doubles (ny : y ∈ N) (nz : z ∈ N) (yz : y ≠ z)
    (dy : ∃ i j, i ≠ j ∧ L i y = L i x ∧ L j y = L j x)
    (dz : ∃ i j, i ≠ j ∧ L i z = L i x ∧ L j z = L j x) :
    N.card ≤ 7 ∧ E y z := by
  let D v := univ.filter fun i => L i v = L i x
  have both (v) (h : ∃ i j, i ≠ j ∧ L i v = L i x ∧ L j v = L j x) : 2 ≤ (D v).card := by
    obtain ⟨i,j,ij,a,b⟩ := h
    exact one_lt_card.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,a⟩,j,mem_filter.mpr ⟨mem_univ _,b⟩,ij⟩
  have a := both y dy
  have b := both z dz
  have atMost (i) : (N.filter fun v => L i v = L i x).card ≤ 3 := by
    apply three_slots cap hx i
    intro v hv
    obtain ⟨vn,vi⟩ := mem_filter.mp hv
    exact ⟨((mem _).mp vn).1, ((mem _).mp vn).2.1, vi⟩
  have total : ∑ v ∈ N, (D v).card ≤ 9 := by
    simp only [D,card_filter]
    rw [sum_comm]
    have h := sum_le_sum (s := univ) fun i _ => atMost i
    simpa only [card_filter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using h
  have nz' : z ∈ N.erase y := mem_erase.mpr ⟨yz.symm,nz⟩
  have extra : ((N.erase y).erase z).card ≤ ∑ v ∈ (N.erase y).erase z, (D v).card := by
    rw [show ((N.erase y).erase z).card = ∑ _v ∈ (N.erase y).erase z, (1 : ℕ) by simp]
    apply sum_le_sum
    intro v hv
    obtain ⟨i,hi⟩ := (edge _ _).mp (((mem _).mp (mem_of_mem_erase (mem_of_mem_erase hv))).2.2)
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi.symm⟩⟩
  constructor
  · rw [card_erase_of_mem nz',card_erase_of_mem ny] at extra
    rw [← add_sum_erase N _ ny, ← add_sum_erase (N.erase y) _ nz'] at total
    omega
  · have le := card_le_univ (D y ∪ D z)
    rw [Fintype.card_fin] at le
    have := card_union_add_card_inter (D y) (D z)
    obtain ⟨i,h⟩ := card_pos.mp (show 0 < (D y ∩ D z).card by omega)
    obtain ⟨i1,i2⟩ := mem_inter.mp h
    exact (edge _ _).mpr ⟨i,(mem_filter.mp i1).2.trans (mem_filter.mp i2).2.symm⟩

include pr full in
/-- In a neighborhood with at most seven vertices, two adjacent
vertices cannot both have a second witness of their color. -/
lemma one_single (ny : y ∈ N) (nz : z ∈ N) (yz : y ≠ z) (e : E y z) (few : N.card ≤ 7)
    (rep : ¬ ∀ v ∈ N, c v = c y → v = y) : ∀ v ∈ N, c v = c z → v = z := by
  by_contra other
  push Not at rep other
  obtain ⟨u,un,uy,nu⟩ := rep
  obtain ⟨w,wn,wz,nw⟩ := other
  have ne := pr ny nz yz e
  let B := (N.erase y).erase z
  have sub : univ ⊆ B.image c := by
    intro a _
    obtain ⟨v,vn,rfl⟩ := full a
    by_cases vy : v = y
    · subst v
      exact mem_image.mpr ⟨u,mem_erase.mpr ⟨fun t => ne (uy.symm.trans (congrArg c t)),
        mem_erase.mpr ⟨nu,un⟩⟩,uy⟩
    by_cases vz : v = z
    · subst v
      exact mem_image.mpr ⟨w,mem_erase.mpr ⟨nw,mem_erase.mpr
        ⟨fun t => ne ((congrArg c t).symm.trans wz),wn⟩⟩,wz⟩
    exact mem_image_of_mem _ (mem_erase.mpr ⟨vz,mem_erase.mpr ⟨vy,vn⟩⟩)
  have h : 6 ≤ B.card := by simpa using (card_le_card sub).trans card_image_le
  unfold B at h
  rw [card_erase_of_mem (mem_erase.mpr ⟨yz.symm,nz⟩), card_erase_of_mem ny] at h
  omega

include edge cap inj hx hy mem pr full in
lemma private_single {i j : Fin 3} (xy : x ≠ y) (ij : i ≠ j)
    (yi : L i y = L i x) (yj : L j y = L j x) :
    ∃ p ∈ N, ¬ E p y ∧ c p ≠ c y ∧ ∀ w ∈ N, c w = c p → w = p := by
  classical
  let U := N.filter fun v => ∀ w ∈ N, c w = c v → w = v
  let C := N.filter (E y)
  let P := N.filter fun v => ¬ E y v
  have ny := (mem y).mpr ⟨hy,xy.symm,(edge _ _).mpr ⟨i,yi.symm⟩⟩
  have small : C.card ≤ 5 := by
    have h := common_small edge cap inj hx hy xy ij yi.symm yj.symm (C.erase y) (by
      intro v hv
      obtain ⟨vn,yv⟩ := mem_filter.mp (mem_of_mem_erase hv)
      obtain ⟨vs,vx,xv⟩ := (mem _).mp vn
      exact ⟨vs,vx,ne_of_mem_erase hv,xv,yv⟩)
    rw [card_erase_of_mem (show y ∈ C from mem_filter.mpr ⟨ny,(edge _ _).mpr ⟨i,rfl⟩⟩)] at h
    omega
  obtain ⟨t,ti,tj⟩ := (by decide : ∀ i j : Fin 3, ∃ t : Fin 3, t ≠ i ∧ t ≠ j) i j
  have side (v) (hv : v ∈ P) : L t x = L t v := by
    obtain ⟨vn, miss⟩ := mem_filter.mp hv
    exact ((three_sides edge ij ti tj (((mem _).mp vn).2.2)).resolve_left
      (fun e => miss ((edge _ _).mpr ⟨i,yi.trans e⟩))).resolve_left
        fun e => miss ((edge _ _).mpr ⟨j,yj.trans e⟩)
  have cl : (P : Set V).Pairwise E := fun v hv w hw _ =>
    (edge _ _).mpr ⟨t,(side _ hv).symm.trans (side _ hw)⟩
  obtain ⟨p,pu,pp⟩ := select_side (U := U) (fun _ => mem_filter) full pr cl C small (by
    intro v vn np
    exact mem_image_of_mem _ (mem_filter.mpr ⟨vn,Classical.byContradiction fun no =>
      np (mem_filter.mpr ⟨vn,no⟩)⟩))
  obtain ⟨pn,one⟩ := mem_filter.mp pu
  have no := (mem_filter.mp pp).2
  exact ⟨p,pn,fun e => no (flip_edge edge _ _ e),
    fun h => no ((edge _ _).mpr ⟨i,congrArg (L i) (one y ny h.symm)⟩), one⟩

end Pairs

section Leaves

variable {V : Type} [DecidableEq V] {L : Fin 3 → V → V} {P Q S : Finset V} {E : V → V → Prop}
  [DecidableRel E]
  (edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w)
  {x p q : V} (ip : (P : Set V).Pairwise fun v w => ¬ E v w)
  (xp : ∀ v ∈ P, E x v → v = p) (pq : ¬ E p q)

omit [DecidableEq V] in
include edge xp pq in
lemma leaf_misses {i : Fin 3} (same : L i q = L i x) {v : V}
    (hv : v ∈ P.filter (E q)) : L i q ≠ L i v := by
  intro eq
  obtain ⟨vp,e⟩ := mem_filter.mp hv
  have h := xp v vp ((edge _ _).mpr ⟨i,same.symm.trans eq⟩)
  exact pq (h ▸ flip_edge edge _ _ e)

include edge ip xp pq in
lemma leaf_bound (xq : E x q) :
    (P.filter (E q)).card ≤ 2 ∧
    ((∃ i j, i ≠ j ∧ L i q = L i x ∧ L j q = L j x) → (P.filter (E q)).card ≤ 1) := by
  let U := P.filter (E q)
  let B i := P.filter fun v => L i q = L i v
  have one (i) : (B i).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro v hv w hw
    obtain ⟨vp,vq⟩ := mem_filter.mp hv
    obtain ⟨wp,wq⟩ := mem_filter.mp hw
    exact Classical.byContradiction fun vw =>
      ip vp wp vw ((edge _ _).mpr ⟨i,vq.symm.trans wq⟩)
  have rem {i j t : Fin 3} (ij : i ≠ j) (ti : t ≠ i) (tj : t ≠ j) (a : L i q = L i x)
      (v) (hv : v ∈ U) : L j q = L j v ∨ L t q = L t v :=
    (three_sides edge ij ti tj (mem_filter.mp hv).2).resolve_left (leaf_misses edge xp pq a hv)
  constructor
  · obtain ⟨i,hi⟩ := (edge _ _).mp xq
    obtain ⟨j,ji⟩ := exists_ne i
    obtain ⟨t,ti,tj⟩ := (by decide : ∀ i j : Fin 3, ∃ t : Fin 3, t ≠ i ∧ t ≠ j) i j
    have sub : U ⊆ B j ∪ B t := by
      intro v hv
      exact mem_union.mpr ((rem ji.symm ti tj hi.symm v hv).imp
        (fun e => mem_filter.mpr ⟨(mem_filter.mp hv).1,e⟩)
        (fun e => mem_filter.mpr ⟨(mem_filter.mp hv).1,e⟩))
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (one j) (one t)))
  · rintro ⟨i,j,ij,hi,hj⟩
    obtain ⟨t,ti,tj⟩ := (by decide : ∀ i j : Fin 3, ∃ t : Fin 3, t ≠ i ∧ t ≠ j) i j
    apply le_trans _ (one t)
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,
      (rem ij ti tj hi v hv).resolve_left (leaf_misses edge xp pq hj hv)⟩

lemma outside_smaller (hx : x ∈ S) (ps : P ⊆ S.erase x) (qs : Q ⊆ S.erase x)
    (dj : Disjoint P Q) (hq : q ∈ Q) (two : 2 ≤ P.card) :
    (((S.erase x).erase q) \ P).card + 4 ≤ S.card := by
  have sub : P ⊆ (S.erase x).erase q := fun v hv => mem_erase.mpr
    ⟨fun e => disjoint_left.mp dj hv (e.symm ▸ hq), ps hv⟩
  have h := card_sdiff_add_card_eq_card sub
  rw [card_erase_of_mem (qs hq),card_erase_of_mem hx] at h
  omega

end Leaves

section Lists

variable {V : Type} [DecidableEq V] {S P Q : Finset V} {E : V → V → Prop}
  [DecidableRel E] (sym : ∀ v w, E v w → E w v)
  (bad : ¬ ∃ c : V → Fin 6, (S : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
  {x p q o : V}

include sym bad in
lemma all_hues {c : V → Fin 6}
    (pr : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w)) (a) :
    ∃ v ∈ (S.erase x).filter (E x), c v = a := by
  by_contra no
  exact bad (OMA.R_mo_143656_R2_H2_R1.fill_vertex sym S x c pr a
    fun v hv e eq => no ⟨v,mem_filter.mpr ⟨hv,e⟩,eq⟩)

lemma hall_two {X Y : Finset (Fin 6)} (hx : X.Nonempty) (hy : Y.Nonempty)
    (two : 2 ≤ (X ∪ Y).card) : ∃ a ∈ X, ∃ b ∈ Y, a ≠ b := by
  by_contra! same
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have sub : X ∪ Y ⊆ {a} := by
    intro v hv
    apply mem_singleton.mpr
    rcases mem_union.mp hv with vx | vy
    · exact (same v vx b hb).trans (same a ha b hb).symm
    exact (same a ha v vy).symm
  have := two.trans (card_le_card sub)
  rw [card_singleton] at this
  omega

omit [DecidableEq V] in
include sym in
/-- Once the two central colors differ, each leaf has at most one
additional color to avoid. The vertices of P can be colored independently. -/
lemma pick_leaves {M : V → Finset (Fin 6)} {a b : Fin 6}
    (xp : ∀ v ∈ P, E x v → v = p) (pq : ¬ E p q)
    (avail : ∀ v ∈ P, (M v).Nonempty)
    (ax : ∀ v ∈ P, E x v → ((M v).erase a).Nonempty)
    (bq : ∀ v ∈ P, E q v → ((M v).erase b).Nonempty) :
    ∃ f : V → Fin 6, ∀ v ∈ P, f v ∈ M v ∧ (E x v → f v ≠ a) ∧ (E q v → f v ≠ b) := by
  have pick (v) (hv : v ∈ P) : ∃ k ∈ M v, (E x v → k ≠ a) ∧ (E q v → k ≠ b) := by
    by_cases e : E x v
    · obtain ⟨k,hk⟩ := ax v hv e
      exact ⟨k,mem_of_mem_erase hk,fun _ => ne_of_mem_erase hk,
        fun h => (pq (xp v hv e ▸ sym _ _ h)).elim⟩
    by_cases h : E q v
    · obtain ⟨k,hk⟩ := bq v hv h
      exact ⟨k,mem_of_mem_erase hk,fun h' => (e h').elim,fun _ => ne_of_mem_erase hk⟩
    obtain ⟨k,hk⟩ := avail v hv
    exact ⟨k,hk,fun e' => (e e').elim,fun h' => (h h').elim⟩
  choose! f hf using pick
  exact ⟨f,hf⟩

omit [DecidableRel E] in
include sym in
lemma attach_stable {T : Finset V} {c f : V → Fin 6}
    (pr : (↑(T \ P) : Set V).Pairwise (fun v w => E v w → c v ≠ c w))
    (ip : (P : Set V).Pairwise (fun v w => ¬ E v w))
    (safe : ∀ v ∈ P, ∀ w ∈ T \ P, E v w → c w ≠ f v) :
    (T : Set V).Pairwise (fun v w => E v w →
      (if v ∈ P then f v else c v) ≠ (if w ∈ P then f w else c w)) := by
  intro v hv w hw ne e
  split <;> split
  · exact (ip ‹v ∈ P› ‹w ∈ P› ne e).elim
  · exact (safe _ ‹v ∈ P› _ (mem_sdiff.mpr ⟨hw,‹w ∉ P›⟩) e).symm
  · exact safe _ ‹w ∈ P› _ (mem_sdiff.mpr ⟨hv,‹v ∉ P›⟩) (sym _ _ e)
  · exact pr (mem_sdiff.mpr ⟨hv,‹v ∉ P›⟩) (mem_sdiff.mpr ⟨hw,‹w ∉ P›⟩) ne e

include sym bad in
/-- The Hall condition leaves only a possible conflict on x,o.
Under noncolorability that edge has to be present, with o the sole
witness of its color. Taking o = x immediately gives a contradiction. -/
lemma list_repair (B : Finset V)
    (test : ∀ v ∈ ((S.erase x).erase q) \ P, v ≠ o → v ∈ B)
    (ip : (P : Set V).Pairwise fun v w => ¬ E v w)
    (xp : ∀ v ∈ P, E x v → v = p) (pq : ¬ E p q)
    (h : let A := ((S.erase x).erase q) \ P
         ∃ c : V → Fin 6, (A : Set V).Pairwise (fun v w => E v w → c v ≠ c w) ∧
         let M := fun v => ((A.filter (E v)).image c)ᶜ
         let K := fun v (T : Finset (Fin 6)) =>
           T.filter fun a => ∀ w ∈ P, E v w → ((M w).erase a).Nonempty
         let X := K x ((B.filter (E x)).image c)ᶜ
         let Y := K q (M q)
         (∀ v ∈ P, (M v).Nonempty) ∧ X.Nonempty ∧ Y.Nonempty ∧ 2 ≤ (X ∪ Y).card) :
    o ∈ S.erase x ∧ ∃ d : V → Fin 6,
      (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) ∧
      ∀ v ∈ (S.erase x).filter (E x), d v = d o → v = o := by
  obtain ⟨c,good,all,hX,hY,large⟩ := h
  obtain ⟨a,ha,b,hb,ab⟩ := hall_two hX hY large
  obtain ⟨xa,la⟩ := mem_filter.mp ha
  obtain ⟨qb,lb⟩ := mem_filter.mp hb
  obtain ⟨f,hf⟩ := pick_leaves sym xp pq all la lb
  let A := ((S.erase x).erase q) \ P
  let g v := if v ∈ P then f v else c v
  let d v := if v = q then b else g v
  have outside {k : Fin 6} {U : Finset V} {v : V} (hk : k ∈ ((U.filter (E v)).image c)ᶜ)
      {w : V} (hw : w ∈ U) (e : E v w) : c w ≠ k :=
    fun eq => mem_compl.mp hk (mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,e⟩,eq⟩)
  have pr : (↑((S.erase x).erase q) : Set V).Pairwise (fun v w => E v w → g v ≠ g w) :=
    attach_stable sym good ip fun v hv _ hw ev => outside (hf v hv).1 hw ev
  have hd : (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → d v ≠ d w) := by
    refine put_back sym pr b ?_
    intro v hv e
    unfold g
    split
    · exact (hf v ‹v ∈ P›).2.2 e
    exact outside qb (mem_sdiff.mpr ⟨hv,‹v ∉ P›⟩) e
  have only (v) (hv : v ∈ (S.erase x).filter (E x)) (cv : d v = a) : v = o := by
    obtain ⟨vs,e⟩ := mem_filter.mp hv
    by_contra vo
    unfold d g at cv
    split at cv
    · exact ab cv.symm
    next vq =>
      split at cv
      · exact (hf v ‹v ∈ P›).2.1 e cv
      have va : v ∈ A := mem_sdiff.mpr ⟨mem_erase.mpr ⟨vq,vs⟩,‹v ∉ P›⟩
      exact outside xa (test _ va vo) e cv
  obtain ⟨w,hw,ew⟩ := all_hues sym bad hd a
  have wo := only w hw ew
  subst w
  exact ⟨(mem_filter.mp hw).1,d,hd,fun v hv eq => only v hv (eq.trans ew)⟩

end Lists

/-- Path case. The vertices removed from A induce a four-vertex path
p,x,q,r and isolated vertices. Find a coloring of A leaving nonempty
lists for all leaves and distinct available colors at the two centers. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (L : Fin 3 → V → V)
    (E : V → V → Prop) [DecidableRel E] (S P Q : Finset V) (x p q : V),
    (∀ v w, E v w ↔ ∃ i, L i v = L i w) →
    let D := fun u v => u ≠ v ∧ ∃ i j, i ≠ j ∧ L i v = L i u ∧ L j v = L j u
    let F := fun i v => S.filter fun w => L i w = L i v
    let G := fun m (T : Finset V) (d : V → Fin m) =>
      (T : Set _).Pairwise (fun v w => E v w → d v ≠ d w)
    let R := S.erase x \ (P ∪ Q)
    let A := ((S.erase x).erase q) \ P
    Function.Injective (fun v i => L i v) →
    (∀ i v, (F i v).card ≤ 4) →
    (∀ v ∈ S, ∀ i j, i ≠ j → (F i v ∩ F j v).card ≤ 2) →
    (∀ v ∈ S, 6 ≤ ((S.erase v).filter (E v)).card) →
    (∀ v ∈ S, ∃ c, G 6 (S.erase v) c) →
    (∀ v ∈ S, ∀ h, 1 < (F h v).card →
      ∃ w ∈ S, w ≠ v ∧ L h w = L h v ∧ ∀ l, L l w = L l v → l = h) →
    14 ≤ S.card → x ∈ S → P ⊆ S.erase x → Q ⊆ S.erase x → Disjoint P Q →
    (P : Set _).Pairwise (fun v w => ¬ E v w) → (Q : Set _).Pairwise (fun v w => ¬ E v w) →
    p ∈ P → q ∈ Q → E x p → E x q → ¬ E p q →
    (∀ v ∈ P, E x v → v = p) → (∀ v ∈ Q, E x v → v = q) →
    2 ≤ P.card → 2 ≤ Q.card → 8 ≤ R.card → A.card + 4 ≤ S.card →
    (∃ d, G 4 R d) → (∀ v ∈ S, v ∉ R → ¬ ∃ d, G 4 (insert v R) d) →
    (∃ r ∈ P, E q r ∧ ∃ s ∈ Q, s ≠ q ∧ E r s) →
    D x q → (P.filter (E q)).card = 1 →
    ∃ c, G 6 A c ∧
      let M := fun v => ((A.filter (E v)).image c)ᶜ
      let K := fun v (T : Finset (Fin 6)) =>
        T.filter fun a => ∀ w ∈ P, E v w → ((M w).erase a).Nonempty
      let X := K x (M x)
      let Y := K q (M q)
      (∀ v ∈ P, (M v).Nonempty) ∧ X.Nonempty ∧ Y.Nonempty ∧ 2 ≤ (X ∪ Y).card

/-- Matching case. Here all doubled edges form a matching and the mate y
belongs to the four-colorable part. The lists for x may ignore y,
so the only conflict permitted by this test is on the doubled edge x,y. -/
def H2 : Prop :=
  ∀ (V : Type) [DecidableEq V] (L : Fin 3 → V → V)
    (E : V → V → Prop) [DecidableRel E] (S P Q : Finset V) (x p q y : V),
    (∀ v w, E v w ↔ ∃ i, L i v = L i w) →
    let D := fun u v => u ≠ v ∧ ∃ i j, i ≠ j ∧ L i v = L i u ∧ L j v = L j u
    let F := fun i v => S.filter fun w => L i w = L i v
    let G := fun m (T : Finset V) (d : V → Fin m) =>
      (T : Set _).Pairwise (fun v w => E v w → d v ≠ d w)
    let R := S.erase x \ (P ∪ Q)
    let A := ((S.erase x).erase q) \ P
    Function.Injective (fun v i => L i v) →
    (∀ i v, (F i v).card ≤ 4) →
    (∀ v ∈ S, ∀ i j, i ≠ j → (F i v ∩ F j v).card ≤ 2) →
    (∀ v ∈ S, 6 ≤ ((S.erase v).filter (E v)).card) →
    (∀ v ∈ S, ∃ c, G 6 (S.erase v) c) →
    (∀ v ∈ S, ∀ h, 1 < (F h v).card →
      ∃ w ∈ S, w ≠ v ∧ L h w = L h v ∧ ∀ l, L l w = L l v → l = h) →
    14 ≤ S.card → x ∈ S → P ⊆ S.erase x → Q ⊆ S.erase x → Disjoint P Q →
    (P : Set _).Pairwise (fun v w => ¬ E v w) → (Q : Set _).Pairwise (fun v w => ¬ E v w) →
    p ∈ P → q ∈ Q → E x p → E x q → ¬ E p q →
    (∀ v ∈ P, E x v → v = p) → (∀ v ∈ Q, E x v → v = q) →
    2 ≤ P.card → 2 ≤ Q.card → 8 ≤ R.card → A.card + 4 ≤ S.card →
    (∃ d, G 4 R d) → (∀ v ∈ S, v ∉ R → ¬ ∃ d, G 4 (insert v R) d) →
    (∃ r ∈ P, E q r ∧ ∃ s ∈ Q, s ≠ q ∧ E r s) →
    D x y → y ∈ R → (P.filter (E q)).card ≤ 2 →
    (∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S, D v w → D v z → w = z) →
    (∀ d, G 4 R d → ∃ z ∈ R, z ≠ y ∧ E x z ∧ d z = d y) →
    ∃ c, G 6 A c ∧
      let M := fun v => ((A.filter (E v)).image c)ᶜ
      let K := fun v (T : Finset (Fin 6)) =>
        T.filter fun a => ∀ w ∈ P, E v w → ((M w).erase a).Nonempty
      let X := K x (((A.erase y).filter (E x)).image c)ᶜ
      let Y := K q (M q)
      (∀ v ∈ P, (M v).Nonempty) ∧ X.Nonempty ∧ Y.Nonempty ∧ 2 ≤ (X ∪ Y).card


section Finish

variable {V : Type} [DecidableEq V] {S P Q : Finset V} {E : V → V → Prop}
  [DecidableRel E] {x y : V}

/-- A repeated color at y in every deletion coloring remains repeated
inside R when the two independent sets are given their own colors. -/
lemma repeated_inside (ip : (P : Set V).Pairwise fun v w => ¬ E v w)
    (iq : (Q : Set V).Pairwise fun v w => ¬ E v w)
    (yr : y ∈ S.erase x \ (P ∪ Q))
    (rep : ∀ c : V → Fin 6, (↑(S.erase x) : Set V).Pairwise (fun v w => E v w → c v ≠ c w) →
      ¬ ∀ v ∈ (S.erase x).filter (E x), c v = c y → v = y)
    (d : V → Fin 4) (pr : (↑(S.erase x \ (P ∪ Q)) : Set V).Pairwise
      (fun v w => E v w → d v ≠ d w)) :
    ∃ z ∈ S.erase x \ (P ∪ Q), z ≠ y ∧ E x z ∧ d z = d y := by
  let c (v) := if v ∈ P then (0 : Fin 6) else if v ∈ Q then 1 else (d v).succ.succ
  have cover (v) (hv : v ∈ S.erase x) : v ∈ P ∨ v ∈ Q ∨ v ∈ S.erase x \ (P ∪ Q) := by
    by_cases vp : v ∈ P
    · exact .inl vp
    by_cases vq : v ∈ Q
    · exact .inr (.inl vq)
    exact .inr (.inr (mem_sdiff.mpr ⟨hv,fun h => (mem_union.mp h).elim vp vq⟩))
  have yp : y ∉ P := fun h => (mem_sdiff.mp yr).2 (mem_union_left _ h)
  have yq : y ∉ Q := fun h => (mem_sdiff.mp yr).2 (mem_union_right _ h)
  have cy : c y = (d y).succ.succ := by simp [c,yp,yq]
  by_contra none
  apply rep c (six_parts cover ip iq pr)
  intro v hv eq
  obtain ⟨vs,e⟩ := mem_filter.mp hv
  rw [cy] at eq
  unfold c at eq
  split at eq
  · exact (Fin.succ_ne_zero _ eq.symm).elim
  split at eq
  · exact ((by decide : ∀ a : Fin 4, (1 : Fin 6) ≠ a.succ.succ) _ eq).elim
  by_contra ne
  exact none ⟨v,mem_sdiff.mpr ⟨vs,fun h => (mem_union.mp h).elim ‹v ∉ P› ‹v ∉ Q›⟩,ne,e,
    Fin.succ_injective _ (Fin.succ_injective _ eq)⟩

end Finish

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_mo_143656_R2_H2_R1.H2 := by
  intro path matching k L inj S x i j hx ij F E N Pr cap essential meet bigI _ mult few low _ del paths
  have edge : ∀ v w, E v w ↔ ∃ h, L h v = L h w := fun _ _ => Iff.rfl
  have sym := flip_edge edge
  let D := fun u v => u ≠ v ∧ ∃ i j, i ≠ j ∧ L i v = L i u ∧ L j v = L j u
  have mem (u v) : v ∈ N u ↔ v ∈ S ∧ v ≠ u ∧ E u v := by
    simp only [N,mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.1.1,h.2⟩,fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩
  have near (u v) (hv : v ∈ S) (d : D u v) : v ∈ N u := by
    obtain ⟨ne,a,_,_,av,_⟩ := d
    exact (mem _ _).mpr ⟨hv,ne.symm,(edge _ _).mpr ⟨a,av.symm⟩⟩
  have properN (u c) (hc : Pr u c) :
      (↑(N u) : Set _).Pairwise (fun v w => E v w → c v ≠ c w) :=
    fun _ hv _ hw => hc (mem_filter.mp hv).1 (mem_filter.mp hw).1
  have bad : ¬ ∃ c : Fin (4*k) → Fin 6, (S : Set _).Pairwise (fun v w => E v w → c v ≠ c w) := by
    rintro ⟨c,hc⟩
    have pr : Pr x c := restrict_set (erase_subset _ _) hc
    obtain ⟨b,hb⟩ := exists_ne (c x)
    obtain ⟨v,hv,_,_,e,_,cv,_⟩ := paths x hx c pr (c x) b hb.symm
    exact hc hx (mem_of_mem_erase hv) (ne_of_mem_erase hv).symm e cv.symm
  have full (u c) (hc : Pr u c) (a) : ∃ v ∈ N u, c v = a :=
    all_hues sym bad (x := u) (c := c) hc a
  have dup (u) (hu : u ∈ S) (c) (hc : Pr u c) (a) :
      2 ≤ ((S.erase u).filter fun v => c v = a).card :=
    twice edge cap inj mult bad hu c hc a
  obtain ⟨y,hy',yx⟩ := exists_mem_ne (show 1 < (F i x ∩ F j x).card by omega) x
  obtain ⟨yi',yj'⟩ := mem_inter.mp hy'
  obtain ⟨hy,yi⟩ := mem_filter.mp yi'
  have yj := (mem_filter.mp yj').2
  have dxy : D x y := ⟨yx.symm,i,j,ij,yi,yj⟩
  obtain ⟨t,ti,tj⟩ := (by decide : ∀ i j : Fin 3, ∃ t : Fin 3, t ≠ i ∧ t ≠ j) i j
  have order : 14 ≤ S.card := by
    obtain ⟨a,ha,_,ai,only⟩ := essential x hx i (by omega)
    exact marked_order edge cap inj mult low bad del hx hy yx.symm ij ti tj yi yj
      ⟨a,ha,ai,fun aj => ij (only _ aj).symm⟩
  -- Apply the path hypothesis anywhere a doubled mate has a unique color.
  have repeatMate (u) (hu : u ∈ S) (q) (hq : q ∈ S) (double : D u q)
      (c) (hc : Pr u c) : ¬ ∀ w ∈ N u, c w = c q → w = q := by
    intro uq
    have qn := near u q hq double
    obtain ⟨ne,a,b,ab,qa,qb⟩ := double
    obtain ⟨p,pn,pq,diff,up⟩ :=
      private_single edge cap inj hu hq (mem u) (properN u c hc) (full u c hc) ne ab qa qb
    obtain ⟨pe,ep⟩ := mem_filter.mp pn
    obtain ⟨qe,eq⟩ := mem_filter.mp qn
    obtain ⟨P,Q,ps,qs,dj,ip,iq,hp,hq',xp,xq,⟨d,hd⟩,stop⟩ :=
      smallest_sides sym bad (x := u) (c := c) hc pe qe diff
        (fun w hw e => up w (mem_filter.mpr ⟨hw,e⟩))
        (fun w hw e => uq w (mem_filter.mpr ⟨hw,e⟩))
    obtain ⟨np,nq,nr⟩ := part_sizes ip iq (dup u hu) hd
    have sm := outside_smaller hu ps qs dj hq' np
    have link := bridge sym ip iq xq pq bad xp hd
    have one : (P.filter (E q)).card = 1 := by
      have max1 := (leaf_bound edge ip xp pq eq).2 ⟨a,b,ab,qa,qb⟩
      obtain ⟨r,hr,er,_⟩ := link
      have pos := card_pos.mpr (show (P.filter (E q)).Nonempty from ⟨r,mem_filter.mpr ⟨hr,er⟩⟩)
      omega
    have h := path _ L E S P Q u p q edge inj cap mult low del essential order hu ps qs dj ip iq
      hp hq' ep eq pq xp xq np nq nr sm ⟨d,hd⟩ stop link ⟨ne,a,b,ab,qa,qb⟩ one
    have done := list_repair sym bad (x := u) (o := u) (((S.erase u).erase q) \ P)
      (fun _ hv _ => hv) ip xp pq h
    exact ne_of_mem_erase done.1 rfl
  -- Two doubled neighbors would be adjacent and leave at most seven slots.
  have disjointPairs (u) (hu : u ∈ S) (v) (hv : v ∈ S) (w) (hw : w ∈ S)
      (duv : D u v) (duw : D u w) : v = w := by
    by_contra ne
    have vn := near _ _ hv duv
    have wn := near _ _ hw duw
    obtain ⟨sm,evw⟩ := two_doubles edge cap hu (mem u) vn wn ne duv.2 duw.2
    obtain ⟨c,hc⟩ := del u hu
    exact repeatMate u hu w hw duw c hc
      (one_single (properN u c hc) (full u c hc) vn wn ne evw sm (repeatMate u hu v hv duv c hc))
  -- At the marked pair take nonadjacent witnesses of two singleton colors.
  have pair (v) (hv : v ∈ S) (vx : v ≠ x) (vi : L i v = L i x) (vj : L j v = L j x) : v = y :=
    no_third mult hx hv hy ij vx yx vi vj yi yj
  obtain ⟨c,hc⟩ := del x hx
  obtain ⟨p,pn,q,qn,pq,diff,up,uq⟩ :=
    nonadjacent_witnesses edge cap inj hx ij ti tj hy yx.symm yi yj pair (mem x) few
      (properN x c hc) (full x c hc)
  obtain ⟨pe,ep⟩ := mem_filter.mp pn
  obtain ⟨qe,eq⟩ := mem_filter.mp qn
  obtain ⟨P,Q,ps,qs,dj,ip,iq,hp,hq,xp,xq,⟨d,hd⟩,stop⟩ :=
    smallest_sides sym bad (x := x) (c := c) hc pe qe diff
      (fun w hw e => up w (mem_filter.mpr ⟨hw,e⟩))
      (fun w hw e => uq w (mem_filter.mpr ⟨hw,e⟩))
  obtain ⟨np,nq,nr⟩ := part_sizes ip iq (dup x hx) hd
  have sm := outside_smaller hx ps qs dj hq np
  have link := bridge sym ip iq xq pq bad xp hd
  have leaf := (leaf_bound edge ip xp pq eq).1
  have rep := repeatMate x hx y hy dxy
  have yr : y ∈ S.erase x \ (P ∪ Q) := by
    obtain ⟨ye,ey⟩ := mem_filter.mp (near x y hy dxy)
    refine mem_sdiff.mpr ⟨ye,fun h => rep c hc ?_⟩
    rcases mem_union.mp h with yp | yq
    · rw [xp y yp ey]
      exact up
    · rw [xq y yq ey]
      exact uq
  have again := repeated_inside ip iq yr rep
  have h := matching _ L E S P Q x p q y edge inj cap mult low del essential order hx ps qs dj ip iq
    hp hq ep eq pq xp xq np nq nr sm ⟨d,hd⟩ stop link dxy yr leaf disjointPairs again
  obtain ⟨_,f,hf,unique⟩ := list_repair sym bad (x := x) (o := y)
    ((((S.erase x).erase q) \ P).erase y) (fun _ hv ne => mem_erase.mpr ⟨ne,hv⟩) ip xp pq h
  exact rep f hf unique

end OMA.R_mo_143656_R2_H2_R1_H2_R1
