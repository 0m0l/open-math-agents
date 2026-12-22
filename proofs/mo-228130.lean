import OMAStatements.S_mo_228130
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Data.List.Nodup

open OMA.S_mo_228130

/-! ### Part 1: Generic oriented star tree (`In → center → Out`) -/

private inductive StarNode (In Out : Type) where
  | center
  | inLeaf (a : In)
  | outLeaf (b : Out)

private def starGraph (In Out : Type) : DirGraph (StarNode In Out) where
  edge x y :=
    match x, y with
    | .inLeaf _, .center => True
    | .center, .outLeaf _ => True
    | _, _ => False
  irrefl x := by cases x <;> exact id

private lemma star_undir_center_of_adj {In Out : Type} {x y : StarNode In Out}
    (h : (starGraph In Out).edge x y ∨ (starGraph In Out).edge y x) :
    x = .center ∨ y = .center := by
  cases x <;> cases y <;> simp [starGraph] at h ⊢

private lemma star_path_eq {In Out : Type} {p : List (StarNode In Out)}
    (hp : UndirPath (starGraph In Out) p) :
    (∃ x, p = [x]) ∨
    (∃ x y, p = [x, y] ∧ (x = .center ∨ y = .center) ∧ x ≠ y) ∨
    (∃ x y, p = [x, .center, y] ∧ x ≠ .center ∧ y ≠ .center ∧ x ≠ y) := by
  rcases hp with ⟨hw, hnd⟩
  match p with
  | [] => exact False.elim hw
  | [x] => exact Or.inl ⟨x, rfl⟩
  | [x, y] =>
    rcases hw with ⟨hxy, _⟩
    have hne : x ≠ y := by
      simp only [List.nodup_cons, List.mem_singleton] at hnd
      exact hnd.1
    exact Or.inr (Or.inl ⟨x, y, rfl, star_undir_center_of_adj hxy, hne⟩)
  | [x, y, z] =>
    rcases hw with ⟨hxy, hyz, _⟩
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hxy_ne, hxz_ne, _⟩, ⟨hyz_ne, _⟩, _⟩
    have hyc : y = .center := by
      rcases star_undir_center_of_adj hxy with rfl | rfl
      · rcases star_undir_center_of_adj hyz with hyc | rfl
        · exact hyc
        · exact (hxz_ne rfl).elim
      · rfl
    subst hyc
    exact Or.inr (Or.inr ⟨x, z, rfl, hxy_ne, Ne.symm hyz_ne, hxz_ne⟩)
  | x :: y :: z :: w :: rest =>
    rcases hw with ⟨hxy, hyz, hzw, _⟩
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hxy_ne, hxz_ne, hxw_ne, _⟩, ⟨hyz_ne, hyw_ne, _⟩, ⟨hzw_ne, _⟩, _⟩
    rcases star_undir_center_of_adj hxy with rfl | rfl
    · rcases star_undir_center_of_adj hyz with rfl | rfl
      · exact (hxy_ne rfl).elim
      · exact (hxz_ne rfl).elim
    · rcases star_undir_center_of_adj hzw with rfl | rfl
      · exact (hyz_ne rfl).elim
      · exact (hyw_ne rfl).elim

private lemma starGraph_isDirTree (In Out : Type) : IsDirTree (starGraph In Out) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h1 h2
    cases x <;> cases y <;> simp [starGraph] at h1 h2
  · intro x y
    by_cases hxy : x = y
    · subst hxy
      exact ⟨[x], rfl, rfl, trivial, List.nodup_singleton x⟩
    · cases x with
      | center =>
        refine ⟨[.center, y], rfl, rfl, ⟨?_, trivial⟩, by simp [hxy]⟩
        cases y with
        | center => exact (hxy rfl).elim
        | inLeaf a => exact Or.inr trivial
        | outLeaf b => exact Or.inl trivial
      | inLeaf a =>
        cases y with
        | center =>
          exact ⟨[.inLeaf a, .center], rfl, rfl, ⟨Or.inl trivial, trivial⟩, by simp [hxy]⟩
        | inLeaf a' =>
          refine ⟨[.inLeaf a, .center, .inLeaf a'], rfl, rfl,
            ⟨Or.inl trivial, Or.inr trivial, trivial⟩, ?_⟩
          simp [hxy]
        | outLeaf b =>
          refine ⟨[.inLeaf a, .center, .outLeaf b], rfl, rfl,
            ⟨Or.inl trivial, Or.inl trivial, trivial⟩, ?_⟩
          simp
      | outLeaf b =>
        cases y with
        | center =>
          exact ⟨[.outLeaf b, .center], rfl, rfl, ⟨Or.inr trivial, trivial⟩, by simp [hxy]⟩
        | inLeaf a =>
          refine ⟨[.outLeaf b, .center, .inLeaf a], rfl, rfl,
            ⟨Or.inr trivial, Or.inr trivial, trivial⟩, ?_⟩
          simp
        | outLeaf b' =>
          refine ⟨[.outLeaf b, .center, .outLeaf b'], rfl, rfl,
            ⟨Or.inr trivial, Or.inl trivial, trivial⟩, ?_⟩
          simp [hxy]
  · intro p q hp hq hhead hlast
    rcases star_path_eq hp with ⟨x, rfl⟩ | ⟨x, y, rfl, hxy_c, hxy_ne⟩ | ⟨x, y, rfl, hx_ne, hy_ne, hxy_ne⟩ <;>
    rcases star_path_eq hq with ⟨x', rfl⟩ | ⟨x', y', rfl, hxy'_c, hxy'_ne⟩ | ⟨x', y', rfl, hx'_ne, hy'_ne, hxy'_ne⟩
    · simp at hhead; rw [hhead]
    · simp at hhead hlast; exact (hxy'_ne (hhead.symm.trans hlast)).elim
    · simp at hhead hlast; exact (hxy'_ne (hhead.symm.trans hlast)).elim
    · simp at hhead hlast; exact (hxy_ne (hhead.trans hlast.symm)).elim
    · simp at hhead hlast; rw [hhead, hlast]
    · simp at hhead hlast; subst hhead; subst hlast
      rcases hxy_c with rfl | rfl
      · exact (hx'_ne rfl).elim
      · exact (hy'_ne rfl).elim
    · simp at hhead hlast; exact (hxy_ne (hhead.trans hlast.symm)).elim
    · simp at hhead hlast; subst hhead; subst hlast
      rcases hxy'_c with rfl | rfl
      · exact (hx_ne rfl).elim
      · exact (hy_ne rfl).elim
    · simp at hhead hlast; rw [hhead, hlast]

/-! ### Part 2: `k22SplitGraph` is unrooted DPG, not rooted DPG -/

private lemma k22_isUnrootedDPG : IsUnrootedDPG k22SplitGraph := by
  let P : K22SplitVertex → List (StarNode (Fin 2) (Fin 2))
    | .u i => [.inLeaf i]
    | .w j => [.outLeaf j]
    | .e i j => [.inLeaf i, .center, .outLeaf j]
  refine ⟨StarNode (Fin 2) (Fin 2), starGraph (Fin 2) (Fin 2), P,
    starGraph_isDirTree (Fin 2) (Fin 2), ?_, ?_⟩
  · intro v
    cases v with
    | u i => exact ⟨trivial, List.nodup_singleton _⟩
    | w j => exact ⟨trivial, List.nodup_singleton _⟩
    | e i j =>
      refine ⟨⟨trivial, trivial, trivial⟩,
        List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩⟩⟩
  · intro x y hne
    cases x <;> cases y <;> simp [k22SplitGraph, k22SplitAdj, P] at hne ⊢
    · exact hne
    · exact eq_comm
    · exact hne
    · exact eq_comm
    · exact eq_comm
    · exact eq_comm
    · by_contra h
      exact hne (by by_contra hc; exact h (Or.inl hc)) (by by_contra hc; exact h (Or.inr hc))

/-! #### Rooted directed tree path properties -/

private lemma dirWalk_to_undirWalk {W : Type} {D : DirGraph W} {p : List W}
    (h : DirWalk D p) : UndirWalk D p := by
  induction p with
  | nil => exact False.elim h
  | cons x rest ih =>
    cases rest with
    | nil => exact trivial
    | cons y rest' => exact ⟨Or.inl h.1, ih h.2⟩

private lemma dirPath_to_undirPath {W : Type} {D : DirGraph W} {p : List W}
    (h : DirPath D p) : UndirPath D p :=
  ⟨dirWalk_to_undirWalk h.1, h.2⟩

private lemma undirWalk_reverse {W : Type} {D : DirGraph W} {p : List W}
    (h : UndirWalk D p) : UndirWalk D p.reverse := by
  have hcons : ∀ (q : List W) (a : W), UndirWalk D q →
      (∀ b, q.getLast? = some b → D.edge b a ∨ D.edge a b) → UndirWalk D (q ++ [a]) := by
    intro q a hq hlast
    induction q with
    | nil => exact False.elim hq
    | cons x rest ih =>
      cases rest with
      | nil => exact ⟨hlast x rfl, trivial⟩
      | cons y rest' => exact ⟨hq.1, ih hq.2 hlast⟩
  induction p with
  | nil => exact False.elim h
  | cons x rest ih =>
    cases rest with
    | nil => exact trivial
    | cons y rest' =>
      rw [List.reverse_cons]
      refine hcons (y :: rest').reverse x (ih h.2) ?_
      intro b hb
      rw [List.getLast?_reverse] at hb
      simp at hb
      subst hb
      exact h.1.symm

private lemma undirPath_reverse {W : Type} {D : DirGraph W} {p : List W}
    (h : UndirPath D p) : UndirPath D p.reverse :=
  ⟨undirWalk_reverse h.1, List.nodup_reverse.mpr h.2⟩

private lemma dirWalk_append_right {W : Type} {D : DirGraph W} {a b : List W}
    (h : DirWalk D (a ++ b)) (hb : b ≠ []) : DirWalk D b := by
  induction a with
  | nil => exact h
  | cons x rest ih =>
    cases rest with
    | nil =>
      cases b with
      | nil => exact (hb rfl).elim
      | cons y rest' => exact h.2
    | cons y rest' => exact ih h.2

private lemma dirWalk_append_left {W : Type} {D : DirGraph W} {a b : List W}
    (h : DirWalk D (a ++ b)) (ha : a ≠ []) : DirWalk D a := by
  induction a with
  | nil => exact (ha rfl).elim
  | cons x rest ih =>
    cases rest with
    | nil => exact trivial
    | cons y rest' => exact ⟨h.1, ih h.2 (by simp)⟩

private lemma dirPath_split {W : Type} {D : DirGraph W} {p : List W} {x : W}
    (hp : DirPath D p) (hx : x ∈ p) :
    ∃ p1 p2 : List W, p = p1 ++ x :: p2 ∧
      DirPath D (p1 ++ [x]) ∧ DirPath D (x :: p2) := by
  rcases List.append_of_mem hx with ⟨p1, p2, rfl⟩
  have h1 : DirWalk D (p1 ++ [x]) := by
    have : p1 ++ x :: p2 = (p1 ++ [x]) ++ p2 := by simp
    rw [this] at hp
    exact dirWalk_append_left hp.1 (by simp)
  have h2 : DirWalk D (x :: p2) := dirWalk_append_right hp.1 (by simp)
  have hnd1 : (p1 ++ [x]).Nodup :=
    hp.2.sublist (List.Sublist.append (List.Sublist.refl p1) (List.Sublist.cons_cons x (List.nil_sublist p2)))
  have hnd2 : (x :: p2).Nodup :=
    hp.2.sublist (List.sublist_append_right p1 (x :: p2))
  exact ⟨p1, p2, rfl, ⟨h1, hnd1⟩, ⟨h2, hnd2⟩⟩

private lemma dirWalk_concat {W : Type} {D : DirGraph W} {p q : List W} {x : W}
    (hp : DirWalk D (p ++ [x])) (hq : DirWalk D (x :: q)) :
    DirWalk D (p ++ x :: q) := by
  induction p with
  | nil => exact hq
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨hp.1, hq⟩
    | cons b rest' => exact ⟨hp.1, ih hp.2⟩

private lemma no_reverse_dirPath {W : Type} {D : DirGraph W}
    (hT : IsDirTree D) {p q : List W} {x y : W}
    (hp : DirPath D p) (hq : DirPath D q)
    (hp_h : p.head? = some x) (hp_l : p.getLast? = some y)
    (hq_h : q.head? = some y) (hq_l : q.getLast? = some x) :
    x = y := by
  have hqrev : UndirPath D q.reverse := undirPath_reverse (dirPath_to_undirPath hq)
  have hqrev_h : q.reverse.head? = some x := by rw [List.head?_reverse]; exact hq_l
  have hqrev_l : q.reverse.getLast? = some y := by rw [List.getLast?_reverse]; exact hq_h
  have heq : p = q.reverse :=
    hT.2.2 p q.reverse (dirPath_to_undirPath hp) hqrev (hp_h.trans hqrev_h.symm) (hp_l.trans hqrev_l.symm)
  cases p with
  | nil => exact False.elim hp.1
  | cons a rest =>
    simp at hp_h; subst hp_h
    cases rest with
    | nil => simp at hp_l; exact hp_l
    | cons b rest' =>
      have hab : D.edge a b := hp.1.1
      have hq_eq : q = (a :: b :: rest').reverse := by
        rw [← List.reverse_reverse q, ← heq]
      have hba : D.edge b a := by
        have hq_w : DirWalk D (rest'.reverse ++ [b, a]) := by
          simpa [hq_eq, List.reverse_cons, List.append_assoc] using hq.1
        have hba_w : DirWalk D [b, a] := dirWalk_append_right hq_w (by simp)
        exact hba_w.1
      exact (hT.1 a b hab hba).elim

private lemma rooted_dirPath_append {W : Type} {D : DirGraph W} {r : W}
    (hT : IsDirTree D)
    {px py q : List W} {x y : W}
    (hpx : px.head? = some r ∧ px.getLast? = some x ∧ DirPath D px)
    (hpy : py.head? = some r ∧ py.getLast? = some y ∧ DirPath D py)
    (hq : q.head? = some x ∧ q.getLast? = some y ∧ DirPath D q) :
    py = px ++ q.tail := by
  -- Find the first element of px that lies in q
  have hex : ∃ v, v ∈ px ∧ v ∈ q := ⟨x, List.mem_of_getLast? hpx.2.1, List.mem_of_head? hq.1⟩
  have hfirst : ∃ a b : List W, ∃ v : W, px = a ++ v :: b ∧ v ∈ q ∧ ∀ u ∈ a, u ∉ q := by
    clear hpy hpx
    induction px with
    | nil => rcases hex with ⟨_, h, _⟩; cases h
    | cons z rest ih =>
      by_cases hz : z ∈ q
      · exact ⟨[], rest, z, rfl, hz, by simp⟩
      · have hex' : ∃ v, v ∈ rest ∧ v ∈ q := by
          rcases hex with ⟨v, hv1, hv2⟩
          rcases List.mem_cons.mp hv1 with rfl | hrest
          · exact (hz hv2).elim
          · exact ⟨v, hrest, hv2⟩
        rcases ih hex' with ⟨a, b, v, rfl, hvq, hna⟩
        refine ⟨z :: a, b, v, rfl, hvq, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hua
        · exact hz
        · exact hna u hua
  rcases hfirst with ⟨a, b, v, hpx_eq, hvq, hna⟩
  rcases dirPath_split hq.2.2 hvq with ⟨q1, q2, hq_eq, hq1, hq2⟩
  -- Check that v = x using no_reverse_dirPath on (v :: b) and (q1 ++ [v])!
  have hv_eq_x : v = x := by
    have hvb : DirPath D (v :: b) := by
      rw [hpx_eq] at hpx
      exact ⟨dirWalk_append_right hpx.2.2.1 (by simp), hpx.2.2.2.sublist (by simp)⟩
    have hvb_l : (v :: b).getLast? = some x := by
      have := hpx.2.1
      rw [hpx_eq, List.getLast?_append_of_ne_nil _ (by simp)] at this
      exact this
    have hq1_h : (q1 ++ [v]).head? = some x := by
      have := hq.1
      rw [hq_eq] at this
      cases q1 with
      | nil => simpa using this
      | cons z rest => simpa using this
    have hq1_l : (q1 ++ [v]).getLast? = some v := by simp
    exact no_reverse_dirPath hT hvb hq1 rfl hvb_l hq1_h hq1_l
  rcases hv_eq_x with rfl
  -- Since px is Nodup and ends at v, b = []!
  have hb_nil : b = [] := by
    have hlast := hpx.2.1
    rw [hpx_eq, List.getLast?_append_of_ne_nil _ (by simp)] at hlast
    cases b with
    | nil => rfl
    | cons z rest =>
      have hx_in : v ∈ z :: rest := List.mem_of_getLast? (by simpa using hlast)
      have hnd := hpx.2.2.2
      rw [hpx_eq] at hnd
      have hnd' : (v :: z :: rest).Nodup := hnd.sublist (by simp)
      exact ((List.nodup_cons.mp hnd').1 hx_in).elim
  subst hb_nil
  -- Also q1 = [] since q starts at v and is Nodup!
  have hq1_nil : q1 = [] := by
    cases q1 with
    | nil => rfl
    | cons z rest =>
      have hz_eq : z = v := by
        have := hq.1
        rw [hq_eq] at this
        simpa using this
      subst hz_eq
      have hnd := hq.2.2.2
      rw [hq_eq] at hnd
      have hmem : z ∈ rest ++ z :: q2 := by simp
      exact ((List.nodup_cons.mp hnd).1 hmem).elim
  subst hq1_nil
  simp only [List.nil_append] at hq_eq
  -- Now a ++ v :: q2 is a DirPath from r to y!
  have hwalk : DirWalk D (a ++ v :: q2) := by
    rw [hpx_eq] at hpx
    exact dirWalk_concat hpx.2.2.1 hq2.1
  have hnd : (a ++ v :: q2).Nodup := by
    rw [List.nodup_append]
    refine ⟨?_, hq2.2, ?_⟩
    · rw [hpx_eq] at hpx
      exact hpx.2.2.2.sublist (by simp)
    · intro u hu1 u' hu2 heq
      subst heq
      exact hna u hu1 (by rw [hq_eq]; exact hu2)
  have hhead : (a ++ v :: q2).head? = some r := by
    have := hpx.1
    rw [hpx_eq] at this
    cases a with
    | nil => simpa using this
    | cons z rest => simpa using this
  have hlast : (a ++ v :: q2).getLast? = some y := by
    have := hq.2.1
    rw [hq_eq] at this
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    exact this
  have heq_py : py = a ++ v :: q2 :=
    hT.2.2 py (a ++ v :: q2) (dirPath_to_undirPath hpy.2.2) (dirPath_to_undirPath ⟨hwalk, hnd⟩)
      (hpy.1.trans hhead.symm) (hpy.2.1.trans hlast.symm)
  rw [heq_py, hpx_eq, hq_eq]
  simp

private lemma k22_not_rootedDPG : ¬ IsRootedDPG k22SplitGraph := by
  rintro ⟨W, D, P, ⟨hT, r, hroot⟩, hP, hAdj⟩
  choose rp hrp_h hrp_l hrp_p using hroot
  -- Define ancestor relation: x ≼ y iff rp x <+: rp y
  let anc (x y : W) : Prop := ∃ t : List W, rp y = rp x ++ t
  let sanc (x y : W) : Prop := anc x y ∧ x ≠ y
  have anc_refl : ∀ x, anc x x := fun x => ⟨[], by simp⟩
  have anc_trans : ∀ {x y z}, anc x y → anc y z → anc x z := by
    rintro x y z ⟨t1, h1⟩ ⟨t2, h2⟩
    exact ⟨t1 ++ t2, by rw [h2, h1, List.append_assoc]⟩
  have sanc_lt_len : ∀ {x y}, sanc x y → (rp x).length < (rp y).length := by
    rintro x y ⟨⟨t, ht⟩, hne⟩
    cases t with
    | nil =>
      simp at ht
      have hx : some x = some y := (hrp_l x).symm.trans (by rw [← ht]; exact hrp_l y)
      exact (hne (Option.some.inj hx)).elim
    | cons a rest =>
      rw [ht, List.length_append]
      simp
  have sanc_trans : ∀ {x y z}, sanc x y → sanc y z → sanc x z := by
    intro x y z h1 h2
    refine ⟨anc_trans h1.1 h2.1, ?_⟩
    rintro rfl
    have := Nat.lt_trans (sanc_lt_len h1) (sanc_lt_len h2)
    exact Nat.lt_irrefl _ this
  have anc_sanc_trans : ∀ {x y z}, anc x y → sanc y z → sanc x z := by
    intro x y z h1 h2
    refine ⟨anc_trans h1 h2.1, ?_⟩
    rintro rfl
    rcases h1 with ⟨t1, ht1⟩
    have hle : (rp x).length ≤ (rp y).length := by rw [ht1, List.length_append]; exact Nat.le_add_right _ _
    have hlt := sanc_lt_len h2
    omega
  have sanc_anc_trans : ∀ {x y z}, sanc x y → anc y z → sanc x z := by
    intro x y z h1 h2
    refine ⟨anc_trans h1.1 h2, ?_⟩
    rintro rfl
    rcases h2 with ⟨t2, ht2⟩
    have hle : (rp y).length ≤ (rp x).length := by rw [ht2, List.length_append]; exact Nat.le_add_right _ _
    have hlt := sanc_lt_len h1
    omega
  have sanc_irrefl : ∀ x, ¬ sanc x x := fun x h => h.2 rfl
  -- Two ancestors of the same vertex z are comparable
  have anc_comparable : ∀ {x y z}, anc x z → anc y z → anc x y ∨ anc y x := by
    rintro x y z ⟨tx, htx⟩ ⟨ty, hty⟩
    have heq : rp x ++ tx = rp y ++ ty := htx.symm.trans hty
    by_cases hle : (rp x).length ≤ (rp y).length
    · left
      have htake := congrArg (List.take (rp y).length) heq
      rw [List.take_left, List.take_append, List.take_of_length_le hle] at htake
      exact ⟨tx.take ((rp y).length - (rp x).length), htake.symm⟩
    · right
      have htake := congrArg (List.take (rp x).length) heq
      rw [List.take_left, List.take_append, List.take_of_length_le (by omega)] at htake
      exact ⟨ty.take ((rp x).length - (rp y).length), htake⟩
  -- If x, y ∈ P v, then anc x y ∨ anc y x; and if x, z ∈ P v and anc x y and anc y z, then y ∈ P v
  have mem_dirPath_anc : ∀ {p : List W} {x y : W}, DirPath D p → x ∈ p → y ∈ p → anc x y ∨ anc y x := by
    intro p x y hp hx hy
    rcases dirPath_split hp hx with ⟨p1, p2, rfl, _, hp2⟩
    have hy' : y ∈ p1 ∨ y ∈ x :: p2 := List.mem_append.mp hy
    rcases hy' with hy1 | hy2
    · -- y is in p1, so y precedes x in p
      have hp1x : DirPath D (p1 ++ [x]) := by
        have : p1 ++ x :: p2 = (p1 ++ [x]) ++ p2 := by simp
        rw [this] at hp
        exact ⟨dirWalk_append_left hp.1 (by simp), hp.2.sublist (by simp)⟩
      rcases dirPath_split hp1x (List.mem_append_left _ hy1) with ⟨q1, q2, hq_eq, _, hq2⟩
      have hq2_l : (y :: q2).getLast? = some x := by
        have : (p1 ++ [x]).getLast? = some x := by simp
        rw [hq_eq, List.getLast?_append_of_ne_nil _ (by simp)] at this
        exact this
      have hpy := rooted_dirPath_append hT ⟨hrp_h y, hrp_l y, hrp_p y⟩
        ⟨hrp_h x, hrp_l x, hrp_p x⟩ ⟨rfl, hq2_l, hq2⟩
      exact Or.inr ⟨(y :: q2).tail, hpy⟩
    · -- y is in x :: p2, so x precedes y in p
      rcases dirPath_split hp2 hy2 with ⟨q1, q2, hq_eq, hq1, _⟩
      have hq1_h : (q1 ++ [y]).head? = some x := by
        cases q1 with
        | nil => simp at hq_eq ⊢; exact hq_eq.1.symm
        | cons a rest => simp at hq_eq ⊢; exact hq_eq.1.symm
      have hpy := rooted_dirPath_append hT ⟨hrp_h x, hrp_l x, hrp_p x⟩
        ⟨hrp_h y, hrp_l y, hrp_p y⟩ ⟨hq1_h, by simp, hq1⟩
      exact Or.inl ⟨(q1 ++ [y]).tail, hpy⟩
  have mem_between_of_dirPath : ∀ {p : List W} {x y z : W},
      DirPath D p → x ∈ p → z ∈ p → anc x y → anc y z → y ∈ p := by
    intro p x y z hp hx hz hxy hyz
    by_cases hxy_eq : x = y
    · rwa [← hxy_eq]
    by_cases hyz_eq : y = z
    · rwa [hyz_eq]
    have hsxy : sanc x y := ⟨hxy, hxy_eq⟩
    have hsyz : sanc y z := ⟨hyz, hyz_eq⟩
    have hsxz : sanc x z := sanc_trans hsxy hsyz
    -- Since x, z ∈ p and sanc x z, z must appear after x in p
    rcases dirPath_split hp hx with ⟨p1, p2, rfl, _, hp2⟩
    have hz2 : z ∈ x :: p2 := by
      rcases List.mem_append.mp hz with hz1 | hz2
      · -- impossible: would give anc z x, contradicting sanc x z
        have hp1x : DirPath D (p1 ++ [x]) := by
          have : p1 ++ x :: p2 = (p1 ++ [x]) ++ p2 := by simp
          rw [this] at hp
          exact ⟨dirWalk_append_left hp.1 (by simp), hp.2.sublist (by simp)⟩
        rcases dirPath_split hp1x (List.mem_append_left _ hz1) with ⟨q1, q2, hq_eq, _, hq2⟩
        have hq2_l : (z :: q2).getLast? = some x := by
          have : (p1 ++ [x]).getLast? = some x := by simp
          rw [hq_eq, List.getLast?_append_of_ne_nil _ (by simp)] at this
          exact this
        have hpx := rooted_dirPath_append hT ⟨hrp_h z, hrp_l z, hrp_p z⟩
          ⟨hrp_h x, hrp_l x, hrp_p x⟩ ⟨rfl, hq2_l, hq2⟩
        have hzx : anc z x := ⟨(z :: q2).tail, hpx⟩
        exact (sanc_irrefl x (sanc_anc_trans hsxz hzx)).elim
      · exact hz2
    rcases dirPath_split hp2 hz2 with ⟨q1, q2, hq_eq, hq1, _⟩
    have hq1_h : (q1 ++ [z]).head? = some x := by
      cases q1 with
      | nil => simp at hq_eq ⊢; exact hq_eq.1.symm
      | cons a rest => simp at hq_eq ⊢; exact hq_eq.1.symm
    have hpz := rooted_dirPath_append hT ⟨hrp_h x, hrp_l x, hrp_p x⟩
      ⟨hrp_h z, hrp_l z, hrp_p z⟩ ⟨hq1_h, by simp, hq1⟩
    -- Now rp z = rp x ++ (q1 ++ [z]).tail, and rp z = rp y ++ ty, with |rp x| < |rp y| < |rp z|
    -- So y = (rp y).getLast? ∈ (q1 ++ [z]).tail ⊆ x :: p2 ⊆ p1 ++ x :: p2!
    rcases hxy with ⟨tx, htx⟩
    rcases hyz with ⟨ty, hty⟩
    have hy_in_rpz : y ∈ rp x ++ (q1 ++ [z]).tail := by
      rw [← hpz, hty]
      exact List.mem_append_left _ (List.mem_of_getLast? (hrp_l y))
    have hy_not_rpx : y ∉ rp x := by
      intro hmem
      -- If y ∈ rp x, then since rp y = rp x ++ tx and rp y is Nodup, tx = [] so y = x, contradiction
      have hnd := (hrp_p y).2
      rw [htx] at hnd
      cases tx with
      | nil =>
        simp at htx
        exact hxy_eq (Option.some.inj ((hrp_l x).symm.trans (htx ▸ hrp_l y)))
      | cons a rest =>
        have hy_in_tx : y ∈ a :: rest := by
          have := hrp_l y
          rw [htx, List.getLast?_append_of_ne_nil _ (by simp)] at this
          exact List.mem_of_getLast? this
        exact ((List.nodup_append.mp hnd).2.2 y hmem y hy_in_tx rfl).elim
    have hy_in_tail : y ∈ (q1 ++ [z]).tail := by
      rcases List.mem_append.mp hy_in_rpz with h1 | h2
      · exact (hy_not_rpx h1).elim
      · exact h2
    have hy_in_q1z : y ∈ q1 ++ [z] := List.mem_of_mem_tail hy_in_tail
    have hy_in_xp2 : y ∈ x :: p2 := by
      rw [hq_eq]
      rcases List.mem_append.mp hy_in_q1z with h1 | h2
      · exact List.mem_append_left _ h1
      · simp at h2; subst h2; exact List.mem_append_right _ List.mem_cons_self
    exact List.mem_append_right _ hy_in_xp2
  -- Define head of each path P v
  have hP_ne : ∀ v, P v ≠ [] := fun v h => by
    have := (hP v).1
    rw [h] at this
    exact this
  let hd (v : K22SplitVertex) : W := (P v).head (hP_ne v)
  have hd_mem : ∀ v, hd v ∈ P v := fun v => List.head_mem (hP_ne v)
  have hd_anc : ∀ v w, w ∈ P v → anc (hd v) w := by
    intro v w hw
    rcases dirPath_split (hP v) hw with ⟨q1, q2, hq_eq, hq1, _⟩
    have hq1_h : (q1 ++ [w]).head? = some (hd v) := by
      have h1 : (P v).head? = some (hd v) := List.head?_eq_some_head (hP_ne v)
      rw [hq_eq] at h1
      cases q1 with
      | nil => simpa using h1
      | cons a rest => simpa using h1
    have hpw := rooted_dirPath_append hT ⟨hrp_h (hd v), hrp_l (hd v), hrp_p (hd v)⟩
      ⟨hrp_h w, hrp_l w, hrp_p w⟩ ⟨hq1_h, by simp, hq1⟩
    exact ⟨(q1 ++ [w]).tail, hpw⟩
  -- Key lemma: if P A and P B are disjoint, and x ∈ P A, y ∈ P B with sanc x y, then sanc (hd A) (hd B)!
  have hd_sanc_of_disj : ∀ {A B : K22SplitVertex} {x y : W},
      (∀ w, w ∈ P A → w ∉ P B) → x ∈ P A → y ∈ P B → sanc x y → sanc (hd A) (hd B) := by
    intro A B x y hdisj hx hy hsxy
    have hA_y : anc (hd A) y := anc_trans (hd_anc A x hx) hsxy.1
    have hB_y : anc (hd B) y := hd_anc B y hy
    rcases anc_comparable hA_y hB_y with hAB | hBA
    · refine ⟨hAB, ?_⟩
      rintro heq
      exact hdisj (hd A) (hd_mem A) (heq ▸ hd_mem B)
    · have hB_x : anc (hd B) x := anc_trans hBA (hd_anc A x hx)
      have hx_in_B : x ∈ P B := mem_between_of_dirPath (hP B) (hd_mem B) hy hB_x hsxy.1
      exact (hdisj x hx hx_in_B).elim
  -- Helper: disjointness of non-adjacent vertices in k22SplitGraph
  have disj_of_nadj : ∀ {A B : K22SplitVertex}, A ≠ B → ¬ k22SplitAdj A B → ∀ w, w ∈ P A → w ∉ P B := by
    intro A B hne hnadj w hwA hwB
    exact hnadj ((hAdj A B hne).mpr ⟨w, hwA, hwB⟩)
  -- Helper: intersection of adjacent vertices
  have inter_of_adj : ∀ (A B : K22SplitVertex), A ≠ B → k22SplitAdj A B → ∃ w, w ∈ P A ∧ w ∈ P B := by
    intro A B hne hadj
    exact (hAdj A B hne).mp hadj
  -- Key lemma: no vertex V can have two distinct neighbors A1, A2 (in the independent set)
  -- with paths E1, E2 such that E1 connects A1 to V (sanc x1 y1) and E2 connects A2 to V (sanc x2 y2)
  -- where E1 is non-adjacent to A2 and E2 is non-adjacent to A1!
  have no_two_in : ∀ {A1 A2 V E1 E2 : K22SplitVertex},
      (∀ w, w ∈ P A1 → w ∉ P A2) →
      (∀ w, w ∈ P A1 → w ∉ P V) →
      (∀ w, w ∈ P A2 → w ∉ P V) →
      (∀ w, w ∈ P E1 → w ∉ P A2) →
      (∀ w, w ∈ P E2 → w ∉ P A1) →
      ∀ {x1 y1 x2 y2 : W},
        x1 ∈ P A1 → x1 ∈ P E1 → y1 ∈ P V → y1 ∈ P E1 → sanc x1 y1 →
        x2 ∈ P A2 → x2 ∈ P E2 → y2 ∈ P V → y2 ∈ P E2 → sanc x2 y2 → False := by
    intro A1 A2 V E1 E2 hA12 hA1V hA2V hE1A2 hE2A1 x1 y1 x2 y2 hx1A hx1E hy1V hy1E hs1 hx2A hx2E hy2V hy2E hs2
    have hx12_ne : x1 ≠ x2 := fun h => hA12 x1 hx1A (h ▸ hx2A)
    rcases mem_dirPath_anc (hP V) hy1V hy2V with hy12 | hy21
    · have hx1_y2 : sanc x1 y2 := sanc_anc_trans hs1 hy12
      rcases anc_comparable hx1_y2.1 hs2.1 with h12 | h21
      · rcases anc_comparable hs2.1 hy12 with hx2_y1 | hy1_x2
        · have hx2_in_E1 : x2 ∈ P E1 := mem_between_of_dirPath (hP E1) hx1E hy1E h12 hx2_y1
          exact hE1A2 x2 hx2_in_E1 hx2A
        · have hx2_in_V : x2 ∈ P V := mem_between_of_dirPath (hP V) hy1V hy2V hy1_x2 hs2.1
          exact hA2V x2 hx2A hx2_in_V
      · have hx1_in_E2 : x1 ∈ P E2 := mem_between_of_dirPath (hP E2) hx2E hy2E h21 hx1_y2.1
        exact hE2A1 x1 hx1_in_E2 hx1A
    · have hx2_y1 : sanc x2 y1 := sanc_anc_trans hs2 hy21
      rcases anc_comparable hs1.1 hx2_y1.1 with h12 | h21
      · have hx2_in_E1 : x2 ∈ P E1 := mem_between_of_dirPath (hP E1) hx1E hy1E h12 hx2_y1.1
        exact hE1A2 x2 hx2_in_E1 hx2A
      · rcases anc_comparable hs1.1 hy21 with hx1_y2 | hy2_x1
        · have hx1_in_E2 : x1 ∈ P E2 := mem_between_of_dirPath (hP E2) hx2E hy2E h21 hx1_y2
          exact hE2A1 x1 hx1_in_E2 hx1A
        · have hx1_in_V : x1 ∈ P V := mem_between_of_dirPath (hP V) hy2V hy1V hy2_x1 hs1.1
          exact hA1V x1 hx1A hx1_in_V
  -- Now extract the 8 intersection points for the 4 edges of K_{2,2}
  rcases inter_of_adj (.u 0) (.e 0 0) (by decide) rfl with ⟨x00, hx00u, hx00e⟩
  rcases inter_of_adj (.w 0) (.e 0 0) (by decide) rfl with ⟨y00, hy00w, hy00e⟩
  rcases inter_of_adj (.u 0) (.e 0 1) (by decide) rfl with ⟨x01, hx01u, hx01e⟩
  rcases inter_of_adj (.w 1) (.e 0 1) (by decide) rfl with ⟨y01, hy01w, hy01e⟩
  rcases inter_of_adj (.u 1) (.e 1 0) (by decide) rfl with ⟨x10, hx10u, hx10e⟩
  rcases inter_of_adj (.w 0) (.e 1 0) (by decide) rfl with ⟨y10, hy10w, hy10e⟩
  rcases inter_of_adj (.u 1) (.e 1 1) (by decide) rfl with ⟨x11, hx11u, hx11e⟩
  rcases inter_of_adj (.w 1) (.e 1 1) (by decide) rfl with ⟨y11, hy11w, hy11e⟩
  have hdu0u1 : ∀ w, w ∈ P (.u 0) → w ∉ P (.u 1) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hdw0w1 : ∀ w, w ∈ P (.w 0) → w ∉ P (.w 1) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hdu0w0 : ∀ w, w ∈ P (.u 0) → w ∉ P (.w 0) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hdu0w1 : ∀ w, w ∈ P (.u 0) → w ∉ P (.w 1) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hdu1w0 : ∀ w, w ∈ P (.u 1) → w ∉ P (.w 0) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hdu1w1 : ∀ w, w ∈ P (.u 1) → w ∉ P (.w 1) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hdw0u0 : ∀ w, w ∈ P (.w 0) → w ∉ P (.u 0) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hdw1u0 : ∀ w, w ∈ P (.w 1) → w ∉ P (.u 0) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hdw0u1 : ∀ w, w ∈ P (.w 0) → w ∉ P (.u 1) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hdw1u1 : ∀ w, w ∈ P (.w 1) → w ∉ P (.u 1) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hde00u1 : ∀ w, w ∈ P (.e 0 0) → w ∉ P (.u 1) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hde10u0 : ∀ w, w ∈ P (.e 1 0) → w ∉ P (.u 0) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hde01u1 : ∀ w, w ∈ P (.e 0 1) → w ∉ P (.u 1) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hde11u0 : ∀ w, w ∈ P (.e 1 1) → w ∉ P (.u 0) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hde00w1 : ∀ w, w ∈ P (.e 0 0) → w ∉ P (.w 1) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hde01w0 : ∀ w, w ∈ P (.e 0 1) → w ∉ P (.w 0) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hde10w1 : ∀ w, w ∈ P (.e 1 0) → w ∉ P (.w 1) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hde11w0 : ∀ w, w ∈ P (.e 1 1) → w ∉ P (.w 0) := disj_of_nadj (by decide) (by simp [k22SplitAdj])
  have hdir00 : sanc x00 y00 ∨ sanc y00 x00 := by
    have hne : x00 ≠ y00 := fun h => hdu0w0 x00 hx00u (h ▸ hy00w)
    rcases mem_dirPath_anc (hP (.e 0 0)) hx00e hy00e with h | h
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, Ne.symm hne⟩
  have hdir01 : sanc x01 y01 ∨ sanc y01 x01 := by
    have hne : x01 ≠ y01 := fun h => hdu0w1 x01 hx01u (h ▸ hy01w)
    rcases mem_dirPath_anc (hP (.e 0 1)) hx01e hy01e with h | h
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, Ne.symm hne⟩
  have hdir10 : sanc x10 y10 ∨ sanc y10 x10 := by
    have hne : x10 ≠ y10 := fun h => hdu1w0 x10 hx10u (h ▸ hy10w)
    rcases mem_dirPath_anc (hP (.e 1 0)) hx10e hy10e with h | h
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, Ne.symm hne⟩
  have hdir11 : sanc x11 y11 ∨ sanc y11 x11 := by
    have hne : x11 ≠ y11 := fun h => hdu1w1 x11 hx11u (h ▸ hy11w)
    rcases mem_dirPath_anc (hP (.e 1 1)) hx11e hy11e with h | h
    · exact Or.inl ⟨h, hne⟩
    · exact Or.inr ⟨h, Ne.symm hne⟩
  rcases hdir00 with h00 | h00 <;> rcases hdir01 with h01 | h01 <;>
  rcases hdir10 with h10 | h10 <;> rcases hdir11 with h11 | h11
  · exact no_two_in hdu0u1 hdu0w0 hdu1w0 hde00u1 hde10u0 hx00u hx00e hy00w hy00e h00 hx10u hx10e hy10w hy10e h10
  · exact no_two_in hdu0u1 hdu0w0 hdu1w0 hde00u1 hde10u0 hx00u hx00e hy00w hy00e h00 hx10u hx10e hy10w hy10e h10
  · exact no_two_in hdu0u1 hdu0w1 hdu1w1 hde01u1 hde11u0 hx01u hx01e hy01w hy01e h01 hx11u hx11e hy11w hy11e h11
  · exact no_two_in hdw0w1 hdw0u1 hdw1u1 hde10w1 hde11w0 hy10w hy10e hx10u hx10e h10 hy11w hy11e hx11u hx11e h11
  · exact no_two_in hdu0u1 hdu0w0 hdu1w0 hde00u1 hde10u0 hx00u hx00e hy00w hy00e h00 hx10u hx10e hy10w hy10e h10
  · exact no_two_in hdu0u1 hdu0w0 hdu1w0 hde00u1 hde10u0 hx00u hx00e hy00w hy00e h00 hx10u hx10e hy10w hy10e h10
  · -- Cycle u0 → w0 → u1 → w1 → u0!
    have c1 := hd_sanc_of_disj hdu0w0 hx00u hy00w h00
    have c2 := hd_sanc_of_disj hdw0u1 hy10w hx10u h10
    have c3 := hd_sanc_of_disj hdu1w1 hx11u hy11w h11
    have c4 := hd_sanc_of_disj hdw1u0 hy01w hx01u h01
    exact sanc_irrefl _ (sanc_trans c1 (sanc_trans c2 (sanc_trans c3 c4)))
  · exact no_two_in hdw0w1 hdw0u1 hdw1u1 hde10w1 hde11w0 hy10w hy10e hx10u hx10e h10 hy11w hy11e hx11u hx11e h11
  · exact no_two_in hdu0u1 hdu0w1 hdu1w1 hde01u1 hde11u0 hx01u hx01e hy01w hy01e h01 hx11u hx11e hy11w hy11e h11
  · -- Cycle u0 → w1 → u1 → w0 → u0!
    have c1 := hd_sanc_of_disj hdu0w1 hx01u hy01w h01
    have c2 := hd_sanc_of_disj hdw1u1 hy11w hx11u h11
    have c3 := hd_sanc_of_disj hdu1w0 hx10u hy10w h10
    have c4 := hd_sanc_of_disj hdw0u0 hy00w hx00u h00
    exact sanc_irrefl _ (sanc_trans c1 (sanc_trans c2 (sanc_trans c3 c4)))
  · exact no_two_in hdu0u1 hdu0w1 hdu1w1 hde01u1 hde11u0 hx01u hx01e hy01w hy01e h01 hx11u hx11e hy11w hy11e h11
  · exact no_two_in hdw0w1 hdw0u1 hdw1u1 hde10w1 hde11w0 hy10w hy10e hx10u hx10e h10 hy11w hy11e hx11u hx11e h11
  · exact no_two_in hdw0w1 hdw0u0 hdw1u0 hde00w1 hde01w0 hy00w hy00e hx00u hx00e h00 hy01w hy01e hx01u hx01e h01
  · exact no_two_in hdw0w1 hdw0u0 hdw1u0 hde00w1 hde01w0 hy00w hy00e hx00u hx00e h00 hy01w hy01e hx01u hx01e h01
  · exact no_two_in hdw0w1 hdw0u0 hdw1u0 hde00w1 hde01w0 hy00w hy00e hx00u hx00e h00 hy01w hy01e hx01u hx01e h01
  · exact no_two_in hdw0w1 hdw0u0 hdw1u0 hde00w1 hde01w0 hy00w hy00e hx00u hx00e h00 hy01w hy01e hx01u hx01e h01

/-! ### Part 3: `bptGraph G` is always an unrooted DPG -/

private lemma bpt_isUnrootedDPG (n : Nat) (G : SimpleGraph (Fin n)) :
    IsUnrootedDPG (bptGraph G) := by
  let P : ReductionVertex G → List (StarNode (PaddedVertex n) (PaddedEdge G))
    | .pv x => [.inLeaf x]
    | .pe e => [.outLeaf e]
    | .cl e b => [.inLeaf (paddedEnd e b), .center, .outLeaf e]
  refine ⟨StarNode (PaddedVertex n) (PaddedEdge G),
    starGraph (PaddedVertex n) (PaddedEdge G), P,
    starGraph_isDirTree (PaddedVertex n) (PaddedEdge G), ?_, ?_⟩
  · intro v
    cases v with
    | pv x => exact ⟨trivial, List.nodup_singleton _⟩
    | pe e => exact ⟨trivial, List.nodup_singleton _⟩
    | cl e b =>
      refine ⟨⟨trivial, trivial, trivial⟩,
        List.nodup_cons.mpr ⟨by simp, List.nodup_cons.mpr ⟨by simp, List.nodup_singleton _⟩⟩⟩
  · intro u v hne
    cases u <;> cases v <;> simp [bptGraph, bptAdj, P] at hne ⊢
    · exact hne
    · exact hne
    · exact eq_comm
    · exact eq_comm
    · by_contra h
      exact hne (by by_contra hc; exact h (Or.inl hc)) (by by_contra hc; exact h (Or.inr hc))

/-! ### Part 4: Faithfulness of the BPT reduction `G₁ ≅ G₂ ↔ bptGraph G₁ ≅ bptGraph G₂` -/

private def mapPaddedVertex {n₁ n₂ : Nat} (f : Fin n₁ → Fin n₂) :
    PaddedVertex n₁ → PaddedVertex n₂
  | .orig v => .orig (f v)
  | .leaf v i => .leaf (f v) i

private def mapPaddedEdge {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (f : Fin n₁ → Fin n₂) (hf_inj : ∀ u v, f u = f v → u = v)
    (hf_adj : ∀ u v, G₁.adj u v ↔ G₂.adj (f u) (f v)) :
    PaddedEdge G₁ → PaddedEdge G₂
  | .leafEdge v i => .leafEdge (f v) i
  | .origEdge u v hlt hadj =>
    if h : (f u).val < (f v).val then
      .origEdge (f u) (f v) h ((hf_adj u v).mp hadj)
    else
      have hne : f u ≠ f v := fun heq => Nat.ne_of_lt hlt (congrArg Fin.val (hf_inj u v heq))
      have hgt : (f v).val < (f u).val := by
        have hne_val : (f u).val ≠ (f v).val := fun hv => hne (Fin.ext hv)
        omega
      .origEdge (f v) (f u) hgt (G₂.symm _ _ ((hf_adj u v).mp hadj))

private def mapEdgeBit {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)}
    (f : Fin n₁ → Fin n₂) : PaddedEdge G₁ → Bool → Bool
  | .leafEdge _ _, b => b
  | .origEdge u v _ _, b => if (f u).val < (f v).val then b else !b

private lemma paddedEnd_map {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (f : Fin n₁ → Fin n₂) (hf_inj : ∀ u v, f u = f v → u = v)
    (hf_adj : ∀ u v, G₁.adj u v ↔ G₂.adj (f u) (f v))
    (e : PaddedEdge G₁) (b : Bool) :
    paddedEnd (mapPaddedEdge f hf_inj hf_adj e) (mapEdgeBit f e b) =
      mapPaddedVertex f (paddedEnd e b) := by
  cases e with
  | leafEdge v i => cases b <;> rfl
  | origEdge u v hlt hadj =>
    simp only [mapPaddedEdge, mapEdgeBit]
    split <;> cases b <;> rfl

private def mapReductionVertex {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (f : Fin n₁ → Fin n₂) (hf_inj : ∀ u v, f u = f v → u = v)
    (hf_adj : ∀ u v, G₁.adj u v ↔ G₂.adj (f u) (f v)) :
    ReductionVertex G₁ → ReductionVertex G₂
  | .pv x => .pv (mapPaddedVertex f x)
  | .pe e => .pe (mapPaddedEdge f hf_inj hf_adj e)
  | .cl e b => .cl (mapPaddedEdge f hf_inj hf_adj e) (mapEdgeBit f e b)

private lemma mapPaddedEdge_comp {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (f : Fin n₁ → Fin n₂) (g : Fin n₂ → Fin n₁)
    (hgf : ∀ v, g (f v) = v) (_hfg : ∀ w, f (g w) = w)
    (hf_adj : ∀ u v, G₁.adj u v ↔ G₂.adj (f u) (f v))
    (hg_adj : ∀ u v, G₂.adj u v ↔ G₁.adj (g u) (g v))
    (hf_inj : ∀ u v, f u = f v → u = v) (hg_inj : ∀ u v, g u = g v → u = v)
    (e : PaddedEdge G₁) :
    mapPaddedEdge g hg_inj hg_adj (mapPaddedEdge f hf_inj hf_adj e) = e := by
  cases e with
  | leafEdge v i => simp [mapPaddedEdge, hgf]
  | origEdge u v hlt hadj =>
    by_cases h : (f u).val < (f v).val
    · simp only [mapPaddedEdge, dif_pos h, hgf, dif_pos hlt]
    · have hnot : ¬ (v.val < u.val) := by omega
      simp only [mapPaddedEdge, dif_neg h, hgf, dif_neg hnot]

private lemma mapEdgeBit_comp {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (f : Fin n₁ → Fin n₂) (g : Fin n₂ → Fin n₁)
    (hgf : ∀ v, g (f v) = v)
    (hf_adj : ∀ u v, G₁.adj u v ↔ G₂.adj (f u) (f v))
    (hf_inj : ∀ u v, f u = f v → u = v)
    (e : PaddedEdge G₁) (b : Bool) :
    mapEdgeBit g (mapPaddedEdge f hf_inj hf_adj e) (mapEdgeBit f e b) = b := by
  cases e with
  | leafEdge v i => rfl
  | origEdge u v hlt hadj =>
    by_cases h : (f u).val < (f v).val
    · simp only [mapPaddedEdge, mapEdgeBit, dif_pos h, if_pos h, hgf, if_pos hlt]
    · have hnot : ¬ (v.val < u.val) := by omega
      simp only [mapPaddedEdge, mapEdgeBit, dif_neg h, if_neg h, hgf, if_neg hnot, Bool.not_not]

private lemma graphIso_to_bptIso {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (h : GraphIso G₁ G₂) : GraphIso (bptGraph G₁) (bptGraph G₂) := by
  rcases h with ⟨f, g, hgf, hfg, hf_adj⟩
  have hf_inj : ∀ u v, f u = f v → u = v := fun u v heq => by rw [← hgf u, ← hgf v, heq]
  have hg_inj : ∀ u v, g u = g v → u = v := fun u v heq => by rw [← hfg u, ← hfg v, heq]
  have hg_adj : ∀ u v, G₂.adj u v ↔ G₁.adj (g u) (g v) := fun u v => by
    have := hf_adj (g u) (g v)
    rw [hfg u, hfg v] at this
    exact this.symm
  let F := mapReductionVertex f hf_inj hf_adj
  let H := mapReductionVertex g hg_inj hg_adj
  have hHF : ∀ v, H (F v) = v := by
    intro v
    cases v with
    | pv x => cases x <;> simp [F, H, mapReductionVertex, mapPaddedVertex, hgf]
    | pe e => simp [F, H, mapReductionVertex, mapPaddedEdge_comp f g hgf hfg hf_adj hg_adj hf_inj hg_inj]
    | cl e b =>
      simp only [F, H, mapReductionVertex]
      rw [mapPaddedEdge_comp f g hgf hfg hf_adj hg_adj hf_inj hg_inj,
          mapEdgeBit_comp f g hgf hf_adj hf_inj]
  have hFH : ∀ w, F (H w) = w := by
    intro w
    cases w with
    | pv x => cases x <;> simp [F, H, mapReductionVertex, mapPaddedVertex, hfg]
    | pe e => simp [F, H, mapReductionVertex, mapPaddedEdge_comp g f hfg hgf hg_adj hf_adj hg_inj hf_inj]
    | cl e b =>
      simp only [F, H, mapReductionVertex]
      rw [mapPaddedEdge_comp g f hfg hgf hg_adj hf_adj hg_inj hf_inj,
          mapEdgeBit_comp g f hfg hg_adj hg_inj]
  have hF_inj : ∀ u v, F u = F v → u = v := fun u v heq => by rw [← hHF u, ← hHF v, heq]
  have hmv_inj : ∀ x y, mapPaddedVertex f x = mapPaddedVertex f y → x = y := by
    intro x y heq
    have := hF_inj (.pv x) (.pv y) (congrArg ReductionVertex.pv heq)
    exact ReductionVertex.pv.inj this
  have hme_inj : ∀ e1 e2, mapPaddedEdge f hf_inj hf_adj e1 = mapPaddedEdge f hf_inj hf_adj e2 → e1 = e2 := by
    intro e1 e2 heq
    have := hF_inj (.pe e1) (.pe e2) (congrArg ReductionVertex.pe heq)
    exact ReductionVertex.pe.inj this
  refine ⟨F, H, hHF, hFH, fun u v => ?_⟩
  cases u <;> cases v <;> simp only [bptGraph, bptAdj, F, mapReductionVertex]
  · rw [paddedEnd_map]
    exact ⟨fun h => congrArg (mapPaddedVertex f) h, hmv_inj _ _⟩
  · exact ⟨fun h => congrArg (mapPaddedEdge f hf_inj hf_adj) h, hme_inj _ _⟩
  · rw [paddedEnd_map]
    exact ⟨fun h => congrArg (mapPaddedVertex f) h, hmv_inj _ _⟩
  · exact ⟨fun h => congrArg (mapPaddedEdge f hf_inj hf_adj) h, hme_inj _ _⟩
  · rename_i e1 b1 e2 b2
    constructor
    · intro hne
      by_contra hall
      have h1 : mapPaddedEdge f hf_inj hf_adj e1 = mapPaddedEdge f hf_inj hf_adj e2 := by
        by_contra hc; exact hall (Or.inl hc)
      have h2 : mapEdgeBit f e1 b1 = mapEdgeBit f e2 b2 := by
        by_contra hc; exact hall (Or.inr hc)
      have he : e1 = e2 := hme_inj e1 e2 h1
      subst he
      have hb : b1 = b2 := by
        have := congrArg (mapEdgeBit g (mapPaddedEdge f hf_inj hf_adj e1)) h2
        rwa [mapEdgeBit_comp f g hgf hf_adj hf_inj, mapEdgeBit_comp f g hgf hf_adj hf_inj] at this
      rcases hne with hne | hne
      · exact hne rfl
      · exact hne hb
    · intro hne
      by_contra hall
      have h1 : e1 = e2 := by by_contra hc; exact hall (Or.inl hc)
      have h2 : b1 = b2 := by by_contra hc; exact hall (Or.inr hc)
      subst h1; subst h2
      rcases hne with hne | hne
      · exact hne rfl
      · exact hne rfl

private lemma bptIso_preserves_cl {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (F : ReductionVertex G₁ → ReductionVertex G₂)
    (hF_inj : ∀ u v, F u = F v → u = v)
    (hF_adj : ∀ u v, bptAdj G₁ u v ↔ bptAdj G₂ (F u) (F v))
    (e : PaddedEdge G₁) (b : Bool) :
    ∃ e' b', F (.cl e b) = .cl e' b' := by
  have h1 : bptAdj G₂ (F (.cl e b)) (F (.pv (paddedEnd e b))) := (hF_adj _ _).mp rfl
  have h2 : bptAdj G₂ (F (.cl e b)) (F (.pe e)) := (hF_adj _ _).mp rfl
  have h12 : ¬ bptAdj G₂ (F (.pv (paddedEnd e b))) (F (.pe e)) := fun h =>
    (hF_adj _ _).mpr h
  have hne_pv_pe : F (.pv (paddedEnd e b)) ≠ F (.pe e) := fun h => by
    have := hF_inj _ _ h
    cases this
  cases hF : F (.cl e b) with
  | cl e' b' => exact ⟨e', b', rfl⟩
  | pv x =>
    rw [hF] at h1 h2
    cases hA : F (.pv (paddedEnd e b)) <;> rw [hA] at h1 h12 hne_pv_pe <;> try exact False.elim h1
    cases hB : F (.pe e) <;> rw [hB] at h2 h12 hne_pv_pe <;> try exact False.elim h2
    rename_i e1 b1 e2 b2
    have hne : e1 ≠ e2 ∨ b1 ≠ b2 := by
      by_contra hall
      have he : e1 = e2 := by by_contra hc; exact hall (Or.inl hc)
      have hb : b1 = b2 := by by_contra hc; exact hall (Or.inr hc)
      subst he; subst hb
      exact hne_pv_pe rfl
    exact False.elim (h12 hne)
  | pe e0 =>
    rw [hF] at h1 h2
    cases hA : F (.pv (paddedEnd e b)) <;> rw [hA] at h1 h12 hne_pv_pe <;> try exact False.elim h1
    cases hB : F (.pe e) <;> rw [hB] at h2 h12 hne_pv_pe <;> try exact False.elim h2
    rename_i e1 b1 e2 b2
    have hne : e1 ≠ e2 ∨ b1 ≠ b2 := by
      by_contra hall
      have he : e1 = e2 := by by_contra hc; exact hall (Or.inl hc)
      have hb : b1 = b2 := by by_contra hc; exact hall (Or.inr hc)
      subst he; subst hb
      exact hne_pv_pe rfl
    exact False.elim (h12 hne)

private lemma bptIso_preserves_orig {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (F : ReductionVertex G₁ → ReductionVertex G₂)
    (H : ReductionVertex G₂ → ReductionVertex G₁)
    (hHF : ∀ v, H (F v) = v) (hFH : ∀ w, F (H w) = w)
    (hF_adj : ∀ u v, bptAdj G₁ u v ↔ bptAdj G₂ (F u) (F v))
    (v : Fin n₁) :
    ∃ w : Fin n₂, F (.pv (.orig v)) = .pv (.orig w) := by
  have hF_inj : ∀ u v, F u = F v → u = v := fun u v heq => by rw [← hHF u, ← hHF v, heq]
  have hH_inj : ∀ u v, H u = H v → u = v := fun u v heq => by rw [← hFH u, ← hFH v, heq]
  have hH_adj : ∀ u v, bptAdj G₂ u v ↔ bptAdj G₁ (H u) (H v) := fun u v => by
    have := hF_adj (H u) (H v)
    rw [hFH u, hFH v] at this
    exact this.symm
  cases hF : F (.pv (.orig v)) with
  | cl e' b' =>
    rcases bptIso_preserves_cl H hH_inj hH_adj e' b' with ⟨e1, b1, hHcl⟩
    have h1 : H (F (.pv (.orig v))) = .cl e1 b1 := by rw [hF, hHcl]
    rw [hHF] at h1
    cases h1
  | pe e' =>
    -- .pv (.orig v) has 3 distinct neighbors, but .pe e' has only 2!
    have h0 : bptAdj G₂ (.pe e') (F (.cl (.leafEdge v 0) false)) := by
      rw [← hF]; exact (hF_adj _ _).mp rfl
    have h1 : bptAdj G₂ (.pe e') (F (.cl (.leafEdge v 1) false)) := by
      rw [← hF]; exact (hF_adj _ _).mp rfl
    have h2 : bptAdj G₂ (.pe e') (F (.cl (.leafEdge v 2) false)) := by
      rw [← hF]; exact (hF_adj _ _).mp rfl
    rcases bptIso_preserves_cl F hF_inj hF_adj (.leafEdge v 0) false with ⟨e0, b0, he0⟩
    rcases bptIso_preserves_cl F hF_inj hF_adj (.leafEdge v 1) false with ⟨e1, b1, he1⟩
    rcases bptIso_preserves_cl F hF_inj hF_adj (.leafEdge v 2) false with ⟨e2, b2, he2⟩
    rw [he0] at h0; rw [he1] at h1; rw [he2] at h2
    simp only [bptAdj] at h0 h1 h2
    subst h0; subst h1; subst h2
    have hne01 : b0 ≠ b1 := fun hb => by
      have := hF_inj _ _ (he0.trans (by rw [hb]; exact he1.symm))
      cases this
    have hne02 : b0 ≠ b2 := fun hb => by
      have := hF_inj _ _ (he0.trans (by rw [hb]; exact he2.symm))
      cases this
    have hne12 : b1 ≠ b2 := fun hb => by
      have := hF_inj _ _ (he1.trans (by rw [hb]; exact he2.symm))
      cases this
    cases b0 <;> cases b1 <;> cases b2 <;> first | exact (hne01 rfl).elim | exact (hne02 rfl).elim | exact (hne12 rfl).elim
  | pv x =>
    cases x with
    | orig w => exact ⟨w, rfl⟩
    | leaf w i =>
      have h0 : bptAdj G₂ (.pv (.leaf w i)) (F (.cl (.leafEdge v 0) false)) := by
        rw [← hF]; exact (hF_adj _ _).mp rfl
      have h1 : bptAdj G₂ (.pv (.leaf w i)) (F (.cl (.leafEdge v 1) false)) := by
        rw [← hF]; exact (hF_adj _ _).mp rfl
      rcases bptIso_preserves_cl F hF_inj hF_adj (.leafEdge v 0) false with ⟨e0, b0, he0⟩
      rcases bptIso_preserves_cl F hF_inj hF_adj (.leafEdge v 1) false with ⟨e1, b1, he1⟩
      rw [he0] at h0; rw [he1] at h1
      simp only [bptAdj] at h0 h1
      have huniq : ∀ (e : PaddedEdge G₂) (b : Bool), PaddedVertex.leaf w i = paddedEnd e b →
          e = .leafEdge w i ∧ b = true := by
        intro e b heq
        cases e with
        | origEdge _ _ _ _ => cases b <;> cases heq
        | leafEdge w' i' =>
          cases b with
          | false => cases heq
          | true => cases heq; exact ⟨rfl, rfl⟩
      rcases huniq e0 b0 h0 with ⟨rfl, rfl⟩
      rcases huniq e1 b1 h1 with ⟨rfl, rfl⟩
      have := hF_inj _ _ (he0.trans he1.symm)
      cases this

private lemma orig_adj_iff {n : Nat} (G : SimpleGraph (Fin n)) (u v : Fin n) :
    G.adj u v ↔
      u ≠ v ∧
      ∃ (e : PaddedEdge G) (c1 c2 : ReductionVertex G),
        c1 ≠ c2 ∧ bptAdj G (.pe e) c1 ∧ bptAdj G (.pe e) c2 ∧
        bptAdj G (.pv (.orig u)) c1 ∧ bptAdj G (.pv (.orig v)) c2 := by
  constructor
  · intro hadj
    have hne : u ≠ v := fun h => G.loopless u (h ▸ hadj)
    refine ⟨hne, ?_⟩
    by_cases hlt : u.val < v.val
    · exact ⟨.origEdge u v hlt hadj, .cl (.origEdge u v hlt hadj) false,
        .cl (.origEdge u v hlt hadj) true, (fun h => by cases h), rfl, rfl, rfl, rfl⟩
    · have hgt : v.val < u.val := by
        have hne_val : u.val ≠ v.val := fun h => hne (Fin.ext h)
        omega
      exact ⟨.origEdge v u hgt (G.symm u v hadj), .cl (.origEdge v u hgt (G.symm u v hadj)) true,
        .cl (.origEdge v u hgt (G.symm u v hadj)) false, (fun h => by cases h), rfl, rfl, rfl, rfl⟩
  · rintro ⟨_, e, c1, c2, hne, he1, he2, hu1, hv2⟩
    cases c1 <;> try exact False.elim he1
    cases c2 <;> try exact False.elim he2
    rename_i e1 b1 e2 b2
    simp only [bptAdj] at he1 he2 hu1 hv2
    subst he1; subst he2
    have hb_ne : b1 ≠ b2 := fun hb => hne (by rw [hb])
    cases e2 with
    | leafEdge w i =>
      cases b1 <;> cases b2
      · exact (hb_ne rfl).elim
      · cases hv2
      · cases hu1
      · exact (hb_ne rfl).elim
    | origEdge a b hlt hadj =>
      cases b1 <;> cases b2
      · exact (hb_ne rfl).elim
      · cases hu1; cases hv2; exact hadj
      · cases hu1; cases hv2; exact G.symm v u hadj
      · exact (hb_ne rfl).elim

private lemma bptIso_to_graphIso {n₁ n₂ : Nat} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    (h : GraphIso (bptGraph G₁) (bptGraph G₂)) : GraphIso G₁ G₂ := by
  rcases h with ⟨F, H, hHF, hFH, hF_adj⟩
  have hF_inj : ∀ u v, F u = F v → u = v := fun u v heq => by rw [← hHF u, ← hHF v, heq]
  have hH_inj : ∀ u v, H u = H v → u = v := fun u v heq => by rw [← hFH u, ← hFH v, heq]
  have hH_adj : ∀ u v, bptAdj G₂ u v ↔ bptAdj G₁ (H u) (H v) := fun u v => by
    have := hF_adj (H u) (H v)
    rw [hFH u, hFH v] at this
    exact this.symm
  have hf_ex : ∀ v : Fin n₁, ∃ w : Fin n₂, F (.pv (.orig v)) = .pv (.orig w) :=
    bptIso_preserves_orig F H hHF hFH hF_adj
  have hg_ex : ∀ w : Fin n₂, ∃ v : Fin n₁, H (.pv (.orig w)) = .pv (.orig v) :=
    bptIso_preserves_orig H F hFH hHF hH_adj
  choose f hf using hf_ex
  choose g hg using hg_ex
  have hgf : ∀ v, g (f v) = v := by
    intro v
    have h1 : H (F (.pv (.orig v))) = .pv (.orig (g (f v))) := by rw [hf v, hg (f v)]
    rw [hHF] at h1
    exact PaddedVertex.orig.inj (ReductionVertex.pv.inj h1.symm)
  have hfg : ∀ w, f (g w) = w := by
    intro w
    have h1 : F (H (.pv (.orig w))) = .pv (.orig (f (g w))) := by rw [hg w, hf (g w)]
    rw [hFH] at h1
    exact PaddedVertex.orig.inj (ReductionVertex.pv.inj h1.symm)
  have hF_pe : ∀ e : PaddedEdge G₁, ∃ e' : PaddedEdge G₂, F (.pe e) = .pe e' := by
    intro e
    cases hFe : F (.pe e) with
    | pe e' => exact ⟨e', rfl⟩
    | cl e' b' =>
      rcases bptIso_preserves_cl H hH_inj hH_adj e' b' with ⟨e1, b1, hHcl⟩
      have h1 : H (F (.pe e)) = .cl e1 b1 := by rw [hFe, hHcl]
      rw [hHF] at h1
      cases h1
    | pv x =>
      cases x with
      | orig w =>
        have h1 : H (F (.pe e)) = .pv (.orig (g w)) := by rw [hFe, hg w]
        rw [hHF] at h1
        cases h1
      | leaf w i =>
        -- .pe e has 2 distinct neighbors, but .pv (.leaf w i) has only 1!
        have h0 : bptAdj G₂ (.pv (.leaf w i)) (F (.cl e false)) := by
          rw [← hFe]; exact (hF_adj _ _).mp rfl
        have h1 : bptAdj G₂ (.pv (.leaf w i)) (F (.cl e true)) := by
          rw [← hFe]; exact (hF_adj _ _).mp rfl
        rcases bptIso_preserves_cl F hF_inj hF_adj e false with ⟨e0, b0, he0⟩
        rcases bptIso_preserves_cl F hF_inj hF_adj e true with ⟨e1, b1, he1⟩
        rw [he0] at h0; rw [he1] at h1
        simp only [bptAdj] at h0 h1
        have huniq : ∀ (e' : PaddedEdge G₂) (b' : Bool), PaddedVertex.leaf w i = paddedEnd e' b' →
            e' = .leafEdge w i ∧ b' = true := by
          intro e' b' heq
          cases e' with
          | origEdge _ _ _ _ => cases b' <;> cases heq
          | leafEdge w' i' =>
            cases b' with
            | false => cases heq
            | true => cases heq; exact ⟨rfl, rfl⟩
        rcases huniq e0 b0 h0 with ⟨rfl, rfl⟩
        rcases huniq e1 b1 h1 with ⟨rfl, rfl⟩
        have := hF_inj _ _ (he0.trans he1.symm)
        cases this
  have hH_pe : ∀ e : PaddedEdge G₂, ∃ e' : PaddedEdge G₁, H (.pe e) = .pe e' := by
    intro e
    cases hHe : H (.pe e) with
    | pe e' => exact ⟨e', rfl⟩
    | cl e' b' =>
      rcases bptIso_preserves_cl F hF_inj hF_adj e' b' with ⟨e1, b1, hFcl⟩
      have h1 : F (H (.pe e)) = .cl e1 b1 := by rw [hHe, hFcl]
      rw [hFH] at h1
      cases h1
    | pv x =>
      cases x with
      | orig v =>
        have h1 : F (H (.pe e)) = .pv (.orig (f v)) := by rw [hHe, hf v]
        rw [hFH] at h1
        cases h1
      | leaf v i =>
        have h0 : bptAdj G₁ (.pv (.leaf v i)) (H (.cl e false)) := by
          rw [← hHe]; exact (hH_adj _ _).mp rfl
        have h1 : bptAdj G₁ (.pv (.leaf v i)) (H (.cl e true)) := by
          rw [← hHe]; exact (hH_adj _ _).mp rfl
        rcases bptIso_preserves_cl H hH_inj hH_adj e false with ⟨e0, b0, he0⟩
        rcases bptIso_preserves_cl H hH_inj hH_adj e true with ⟨e1, b1, he1⟩
        rw [he0] at h0; rw [he1] at h1
        simp only [bptAdj] at h0 h1
        have huniq : ∀ (e' : PaddedEdge G₁) (b' : Bool), PaddedVertex.leaf v i = paddedEnd e' b' →
            e' = .leafEdge v i ∧ b' = true := by
          intro e' b' heq
          cases e' with
          | origEdge _ _ _ _ => cases b' <;> cases heq
          | leafEdge v' i' =>
            cases b' with
            | false => cases heq
            | true => cases heq; exact ⟨rfl, rfl⟩
        rcases huniq e0 b0 h0 with ⟨rfl, rfl⟩
        rcases huniq e1 b1 h1 with ⟨rfl, rfl⟩
        have := hH_inj _ _ (he0.trans he1.symm)
        cases this
  refine ⟨f, g, hgf, hfg, fun u v => ?_⟩
  rw [orig_adj_iff G₁ u v, orig_adj_iff G₂ (f u) (f v)]
  constructor
  · rintro ⟨hne, e, c1, c2, hcne, he1, he2, hu1, hv2⟩
    rcases hF_pe e with ⟨e', hFe'⟩
    refine ⟨fun h => hne (by rw [← hgf u, ← hgf v, h]), e', F c1, F c2,
      fun h => hcne (hF_inj c1 c2 h), ?_, ?_, ?_, ?_⟩
    · rw [← hFe']; exact (hF_adj _ _).mp he1
    · rw [← hFe']; exact (hF_adj _ _).mp he2
    · rw [← hf u]; exact (hF_adj _ _).mp hu1
    · rw [← hf v]; exact (hF_adj _ _).mp hv2
  · rintro ⟨hne, e', c1, c2, hcne, he1, he2, hu1, hv2⟩
    rcases hH_pe e' with ⟨e, hHe⟩
    refine ⟨fun h => hne (congrArg f h), e, H c1, H c2,
      fun h => hcne (hH_inj c1 c2 h), ?_, ?_, ?_, ?_⟩
    · rw [← hHe]; exact (hH_adj _ _).mp he1
    · rw [← hHe]; exact (hH_adj _ _).mp he2
    · have h1 : H (.pv (.orig (f u))) = .pv (.orig u) := by rw [← hf u, hHF]
      rw [← h1]; exact (hH_adj _ _).mp hu1
    · have h2 : H (.pv (.orig (f v))) = .pv (.orig v) := by rw [← hf v, hHF]
      rw [← h2]; exact (hH_adj _ _).mp hv2

theorem OMA.solution : type_of% @OMA.S_mo_228130.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro V G ⟨W, D, P, ⟨hT, _⟩, hP, hAdj⟩
    exact ⟨W, D, P, hT, hP, hAdj⟩
  · exact ⟨k22_isUnrootedDPG, k22_not_rootedDPG⟩
  · exact bpt_isUnrootedDPG
  · intro n₁ n₂ G₁ G₂
    exact ⟨graphIso_to_bptIso, bptIso_to_graphIso⟩
