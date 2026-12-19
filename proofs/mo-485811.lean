import OMAStatements.S_mo_485811

namespace PolytopeSkeleton

open OMA.S_mo_485811

variable {P : Type*} [PartialOrder P] [OrderBot P] [OrderTop P]
variable {r : P → ℕ} {d : ℕ}

omit [OrderBot P] [OrderTop P] in
theorem graded_face_at_rank [Finite P] (hcover : ∀ a b : P, a ⋖ b → r b = r a + 1)
    {a b : P} (hab : a ≤ b)
    {k : ℕ} (hlo : r a ≤ k) (hhi : k ≤ r b) :
    ∃ x : P, a ≤ x ∧ x ≤ b ∧ r x = k := by
  induction k, hlo using Nat.le_induction with
  | base => exact ⟨a, le_rfl, hab, rfl⟩
  | succ k hlo ih =>
    obtain ⟨x, hax, hxb, hx⟩ := ih (by omega)
    have hlt : x < b := lt_of_le_of_ne hxb (by
      intro heq
      rw [heq] at hx
      omega)
    obtain ⟨y, hxy, hyb⟩ := exists_covBy_le_of_lt hlt
    exact ⟨y, hax.trans hxy.1.le, hyb, (hcover x y hxy).trans (by omega)⟩

theorem face_at_rank [Finite P] (hp : IsAbstractPolytope r d) {a b : P} (hab : a ≤ b)
    {k : ℕ} (hlo : r a ≤ k) (hhi : k ≤ r b) :
    ∃ x : P, a ≤ x ∧ x ≤ b ∧ r x = k :=
  graded_face_at_rank hp.2.2.2.1 hab hlo hhi

theorem flag_rank_unique (hp : IsAbstractPolytope r d) {a b : P}
    {C : Set P} (hC : IsSectionFlag a b C) {x y : P}
    (hx : x ∈ C) (hy : y ∈ C) (hr : r x = r y) : x = y := by
  by_contra hne
  rcases hC.1.2.total hx hy with h | h
  · exact (hp.2.2.1 (lt_of_le_of_ne h hne)).ne hr
  · exact (hp.2.2.1 (lt_of_le_of_ne h (fun e => hne e.symm))).ne hr.symm

omit [OrderBot P] [OrderTop P] in
theorem graded_flag_has_rank [Finite P] (hmono : StrictMono r)
    (hcover : ∀ a b : P, a ⋖ b → r b = r a + 1) {a b : P} (hab : a ≤ b)
    {C : Set P} (hC : IsSectionFlag a b C) {k : ℕ}
    (hlo : r a < k) (hhi : k < r b) : ∃ x ∈ C, r x = k := by
  classical
  by_contra hn
  push Not at hn
  let L (n : ℕ) := ∃ x : P, (x = a ∨ x ∈ C) ∧ r x < k ∧ r x = n
  let U (n : ℕ) := ∃ x : P, (x = b ∨ x ∈ C) ∧ k < r x ∧ r x = n
  let i := Nat.findGreatest L k
  obtain ⟨x, hx, hxk, hxi⟩ := Nat.findGreatest_spec (P := L) hlo.le ⟨a, Or.inl rfl, hlo, rfl⟩
  have hey : ∃ j, U j := ⟨r b, b, Or.inl rfl, hhi, rfl⟩
  obtain ⟨y, hy, hyk, hyj⟩ := Nat.find_spec hey
  have lower (z : P) (hz : z ∈ C) (hzk : r z < k) : z ≤ x := by
    have hr : r z ≤ i := Nat.le_findGreatest (P := L) hzk.le ⟨z, Or.inr hz, hzk, rfl⟩
    rcases hx with rfl | hx
    · exact False.elim (not_lt_of_ge (hxi ▸ hr) (hmono (hC.1.1 hz).1))
    · exact (hC.1.2.total hz hx).elim id (fun h => by
        by_contra hh
        exact (not_lt_of_ge (hxi ▸ hr)) (hmono (lt_of_le_not_ge h hh)))
  have upper (z : P) (hz : z ∈ C) (hkz : k < r z) : y ≤ z := by
    have hr : Nat.find hey ≤ r z := Nat.find_min' hey ⟨z, Or.inr hz, hkz, rfl⟩
    rcases hy with rfl | hy
    · exact False.elim (not_lt_of_ge (hyj ▸ hr) (hmono (hC.1.1 hz).2))
    · exact (hC.1.2.total hy hz).elim id (fun h => by
        by_contra hh
        exact (not_lt_of_ge (hyj ▸ hr)) (hmono (lt_of_le_not_ge h hh)))
  have hax : a ≤ x := hx.elim (fun h => h ▸ le_rfl) (fun h => (hC.1.1 h).1.le)
  have hyb : y ≤ b := hy.elim (fun h => h ▸ le_rfl) (fun h => (hC.1.1 h).2.le)
  have hxy : x ≤ y := by
    rcases hx with hx | hx
    · rw [hx]
      exact hy.elim (fun h => h ▸ hab) (fun h => (hC.1.1 h).1.le)
    · rcases hy with hy | hy
      · rw [hy]
        exact (hC.1.1 hx).2.le
      · exact (hC.1.2.total hx hy).elim id (fun h => False.elim (by
          have := hmono.monotone h
          omega))
  obtain ⟨z, hxz, hzy, hzk⟩ := graded_face_at_rank hcover hxy hxk.le hyk.le
  have haz : a < z := lt_of_le_of_ne (hax.trans hxz) (by intro h; rw [← h] at hzk; omega)
  have hzb : z < b := lt_of_le_of_ne (hzy.trans hyb) (by intro h; rw [h] at hzk; omega)
  have hchain : IsChain (· ≤ ·) (insert z C) := by
    apply hC.1.2.insert
    intro w hw _
    by_cases hwk : r w < k
    · exact Or.inr ((lower w hw hwk).trans hxz)
    · exact Or.inl (hzy.trans (upper w hw (by have := hn w hw; omega)))
  have hflag : IsSectionChain a b (insert z C) :=
    ⟨by
      intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact ⟨haz, hzb⟩
      · exact hC.1.1 hw, hchain⟩
  have eq := hC.2 _ hflag (Set.subset_insert _ _)
  exact hn z (eq ▸ Set.mem_insert z C) hzk

theorem flag_has_rank [Finite P] (hp : IsAbstractPolytope r d) {a b : P} (hab : a ≤ b)
    {C : Set P} (hC : IsSectionFlag a b C) {k : ℕ}
    (hlo : r a < k) (hhi : k < r b) : ∃ x ∈ C, r x = k :=
  graded_flag_has_rank hp.2.2.1 hp.2.2.2.1 hab hC hlo hhi

omit [OrderBot P] [OrderTop P] in
theorem section_flag_of_ranks (hmono : StrictMono r) {a b : P} {C : Set P}
    (hC : IsSectionChain a b C)
    (hfull : ∀ k, r a < k → k < r b → ∃ x ∈ C, r x = k) :
    IsSectionFlag a b C := by
  refine ⟨hC, fun D hD hsub => Set.Subset.antisymm ?_ hsub⟩
  intro z hz
  have hz' := hD.1 hz
  obtain ⟨x, hx, hr⟩ := hfull (r z) (hmono hz'.1) (hmono hz'.2)
  have he : x = z := by
    by_contra hn
    rcases hD.2.total (hsub hx) hz with h | h
    · exact (hmono (lt_of_le_of_ne h hn)).ne hr
    · exact (hmono (lt_of_le_of_ne h (fun e => hn e.symm))).ne hr.symm
  exact he ▸ hx

omit [PartialOrder P] [OrderBot P] [OrderTop P] in
/-- If adjacent flags differ at one rank, their faces at every other rank coincide. -/
theorem adjacent_flags_agree_away_from {C D : Set P}
    (hadj : AdjacentFlags C D) {x z : P}
    (hx : x ∈ C) (hxD : x ∉ D) (hz : z ∈ C) (hr : r z ≠ r x) :
    ∃ w ∈ C ∩ D, r w = r z := by
  refine ⟨z, ⟨hz, ?_⟩, rfl⟩
  classical
  by_contra hzD
  have := (Nat.card_eq_one_iff_unique.mp hadj.1).1
  have hzx : (⟨z, hz, hzD⟩ : {v : P // v ∈ C ∧ v ∉ D}) = ⟨x, hx, hxD⟩ :=
    Subsingleton.elim _ _
  exact hr (congrArg (fun v => r v.val) hzx)

/-- Adjacent flags with distinct vertices have a common incident edge. -/
theorem adjacent_flags_vertex_edge [Finite P] (hp : IsAbstractPolytope r d)
    {q : P} (hq : 3 ≤ r q) {C D : Set P}
    (hC : IsSectionFlag ⊥ q C) (hD : IsSectionFlag ⊥ q D)
    (hadj : AdjacentFlags C D) {x y : P}
    (hx : x ∈ C) (hy : y ∈ D) (hrx : r x = 1) (hry : r y = 1)
    (hne : x ≠ y) : ∃ f : P, r f = 2 ∧ x ≤ f ∧ y ≤ f ∧ f ≤ q := by
  have hxD : x ∉ D := fun h => hne (flag_rank_unique hp hD h hy (hrx.trans hry.symm))
  obtain ⟨z, hz, hrz⟩ := flag_has_rank hp bot_le hC (k := 2)
    (by rw [hp.1]; decide) (by omega)
  obtain ⟨f, hf, hrf⟩ :=
    adjacent_flags_agree_away_from (r := r) hadj hx hxD hz (by omega)
  have above {E : Set P} (hE : IsSectionFlag ⊥ q E) {v : P}
      (hv : v ∈ E) (hv' : r v = 1) (hf' : f ∈ E) : v ≤ f := by
    rcases hE.1.2.total hv hf' with h | h
    · exact h
    · have hle := hp.2.2.1.monotone h
      omega
  exact ⟨f, hrf.trans hrz, above hC hx hrx hf.1, above hD hy hry hf.2, (hC.1.1 hf.1).2.le⟩

theorem edge_has_two_vertices (hp : IsAbstractPolytope r d) {f : P} (hf : r f = 2) :
    Nat.card {v : P // r v = 1 ∧ v ≤ f} = 2 := by
  let e : {v : P // r v = 1 ∧ v ≤ f} ≃ {v : P // ⊥ < v ∧ v < f} :=
    Equiv.subtypeEquivRight (fun v => by
      constructor
      · rintro ⟨hv, hvf⟩
        constructor
        · apply lt_of_le_of_ne bot_le
          intro h
          rw [← h, hp.1] at hv
          omega
        · exact lt_of_le_of_ne hvf (by intro h; rw [h, hf] at hv; omega)
      · rintro ⟨hbot, hvf⟩
        have h₁ := hp.2.2.1 hbot
        have h₂ := hp.2.2.1 hvf
        exact ⟨by rw [hp.1] at h₁; omega, hvf.le⟩)
  exact (Nat.card_congr e).trans (hp.2.2.2.2.1 ⊥ f bot_le (by rw [hf, hp.1]))

omit [OrderBot P] [OrderTop P] in
theorem point_in_section_flag {a b x : P} (hx : a < x ∧ x < b) :
    ∃ C : Set P, IsSectionFlag a b C ∧ x ∈ C := by
  let I := {v : P | a < v ∧ v < b}
  let x' : I := ⟨x, hx⟩
  let coeI : I → P := Subtype.val
  obtain ⟨M, hM, hxM⟩ :=
    (IsChain.singleton (r := (· ≤ ·)) (a := x')).exists_maxChain
  refine ⟨coeI '' M, ⟨⟨?_, ?_⟩, ?_⟩, ⟨x', hxM (Set.mem_singleton x'), rfl⟩⟩
  · rintro _ ⟨v, _, rfl⟩
    exact v.property
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    exact hM.1 hv hw (fun h => hne (congrArg coeI h))
  · intro D hD hsub
    have hpre : IsChain (· ≤ ·) (coeI ⁻¹' D) := by
      intro v hv w hw hne
      exact hD.2 hv hw (fun h => hne (Subtype.ext h))
    have hEq := hM.2 hpre (fun v hv => hsub ⟨v, hv, rfl⟩)
    apply Set.Subset.antisymm _ hsub
    intro v hv
    let w : I := ⟨v, hD.1 hv⟩
    have hw : w ∈ coeI ⁻¹' D := hv
    exact ⟨w, hEq.symm ▸ hw, rfl⟩

theorem section_skeleton_connected [Finite P] {V : Type*} (G : SimpleGraph V)
    (hp : IsAbstractPolytope r d) {q : P} (hq : 3 ≤ r q)
    (e : V ≃ {x : P // r x = 1 ∧ x ≤ q})
    (hadj : ∀ v w : V, G.Adj v w ↔ v ≠ w ∧
      ∃ f : P, r f = 2 ∧ (e v).val ≤ f ∧ (e w).val ≤ f ∧ f ≤ q) :
    G.Connected := by
  have inside {p : P} (hr : r p = 1) (hpq : p ≤ q) : ⊥ < p ∧ p < q := by
    constructor
    · exact lt_of_le_of_ne bot_le (by intro h; rw [← h, hp.1] at hr; omega)
    · exact lt_of_le_of_ne hpq (by intro h; rw [h] at hr; omega)
  have ex (C : {F : Set P // IsSectionFlag ⊥ q F}) :
      ∃ v : V, (e v).val ∈ C.val := by
    obtain ⟨p, hpC, hr⟩ := flag_has_rank hp bot_le C.property (k := 1)
      (by rw [hp.1]; decide) (by omega)
    exact ⟨e.symm ⟨p, hr, (C.property.1.1 hpC).2.le⟩, by simpa only [e.apply_symm_apply] using hpC⟩
  choose v hv using ex
  have uniq (C : {F : Set P // IsSectionFlag ⊥ q F}) {w : V}
      (hw : (e w).val ∈ C.val) : v C = w := by
    apply e.injective
    apply Subtype.ext
    exact flag_rank_unique hp C.property (hv C) hw ((e _).property.1.trans (e _).property.1.symm)
  have step {C D : {F : Set P // IsSectionFlag ⊥ q F}}
      (h : AdjacentFlags C.val D.val) : G.Reachable (v C) (v D) := by
    by_cases he : v C = v D
    · rw [he]
    · have hne : (e (v C)).val ≠ (e (v D)).val :=
        fun h => he (e.injective (Subtype.ext h))
      obtain ⟨f, hf, hcf, hdf, hfq⟩ := adjacent_flags_vertex_edge hp hq C.property D.property h
        (hv C) (hv D) (e _).property.1 (e _).property.1 hne
      exact ((hadj _ _).mpr ⟨he, f, hf, hcf, hdf, hfq⟩).reachable
  let : Nonempty V := by
    obtain ⟨p, _, hpq, hr⟩ := face_at_rank hp (a := ⊥) (b := q) bot_le
      (k := 1) (by rw [hp.1]; decide) (by omega)
    exact ⟨e.symm ⟨p, hr, hpq⟩⟩
  constructor
  intro x y
  obtain ⟨C, hC, hx⟩ := point_in_section_flag (inside (e x).property.1 (e x).property.2)
  obtain ⟨D, hD, hy⟩ := point_in_section_flag (inside (e y).property.1 (e y).property.2)
  have path := hp.2.2.2.2.2 ⊥ q bot_le ⟨C, hC⟩ ⟨D, hD⟩
  have lift_path {A B : {F : Set P // IsSectionFlag ⊥ q F}}
      (p : Relation.ReflTransGen (fun E F => AdjacentFlags E.val F.val) A B) :
      G.Reachable (v A) (v B) := by
    induction p with
    | refl => exact SimpleGraph.Reachable.rfl
    | tail _ h ih => exact ih.trans (step h)
  simpa only [uniq ⟨C, hC⟩ hx, uniq ⟨D, hD⟩ hy] using lift_path path

theorem skeleton_connected {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (hd : 2 ≤ d) (hreal : Realizes G d) : G.Connected := by
  obtain ⟨P, _, _, _, _, r, e, hp, hadj, _⟩ := hreal
  let e' := e.trans (Equiv.subtypeEquivRight
    (fun p : P => show r p = 1 ↔ r p = 1 ∧ p ≤ ⊤ from by simp))
  apply section_skeleton_connected G hp (q := ⊤) (by rw [hp.2.1]; omega) e'
  intro v w
  simpa [e'] using hadj v w

theorem skeleton_two_neighbors {V : Type*} (G : SimpleGraph V) {d : ℕ}
    (hd : 2 ≤ d) (hreal : Realizes G d) (v : V) :
    ∃ x y, G.Adj v x ∧ G.Adj v y ∧ x ≠ y := by
  obtain ⟨P, _, _, _, _, r, e, hp, hadj, hu⟩ := hreal
  let p := (e v).val
  have hrp : r p = 1 := (e v).property
  obtain ⟨q, hpq, _, hrq⟩ := face_at_rank hp (a := p) (b := ⊤) le_top
    (k := 3) (by omega) (by rw [hp.2.1]; omega)
  have hc : Nat.card {f : P // p < f ∧ f < q} = 2 := hp.2.2.2.2.1 p q hpq (by omega)
  obtain ⟨f, g, hfg, _⟩ := Nat.card_eq_two_iff.mp hc
  have rank_edge (j : {j : P // p < j ∧ j < q}) : r j.val = 2 := by
    have hl := hp.2.2.1 j.property.1
    have hh := hp.2.2.1 j.property.2
    omega
  have endpoint (j : {j : P // p < j ∧ j < q}) :
      ∃ x : V, x ≠ v ∧ (e x).val ≤ j.val ∧
        ∀ w : V, (e w).val ≤ j.val → w = v ∨ w = x := by
    let B := {z : P // r z = 1 ∧ z ≤ j.val}
    let pj : B := ⟨p, hrp, j.property.1.le⟩
    obtain ⟨x, hxp, huniq⟩ :=
      (Nat.card_eq_two_iff' pj).mp (edge_has_two_vertices hp (rank_edge j))
    let w := e.symm ⟨x.val, x.property.1⟩
    have hw : e w = ⟨x.val, x.property.1⟩ := e.apply_symm_apply _
    refine ⟨w, ?_, ?_, ?_⟩
    · intro heq
      apply hxp
      apply Subtype.ext
      rw [heq] at hw
      exact (congrArg Subtype.val hw).symm
    · rw [hw]
      exact x.property.2
    · intro z hz
      by_cases heq : z = v
      · exact Or.inl heq
      · right
        let zj : B := ⟨(e z).val, (e z).property, hz⟩
        have hzp : zj ≠ pj := fun h =>
          heq (e.injective (Subtype.ext (congrArg (fun t : B => t.val) h)))
        apply e.injective
        rw [hw]
        exact Subtype.ext (congrArg (fun t : B => t.val) (huniq zj hzp))
  obtain ⟨x, hx, hxf, hfx⟩ := endpoint f
  obtain ⟨y, hy, hyg, hgy⟩ := endpoint g
  refine ⟨x, y,
    (hadj v x).mpr ⟨hx.symm, f.val, rank_edge f, f.property.1.le, hxf⟩,
    (hadj v y).mpr ⟨hy.symm, g.val, rank_edge g, g.property.1.le, hyg⟩, ?_⟩
  rintro rfl
  apply hfg
  apply Subtype.ext
  apply hu f.val g.val (rank_edge f) (rank_edge g)
  intro w
  constructor
  · intro hw
    rcases hfx w hw with rfl | rfl
    · exact g.property.1.le
    · exact hyg
  · intro hw
    rcases hgy w hw with rfl | rfl
    · exact f.property.1.le
    · exact hxf

theorem skeleton_card_ge_three {V : Type*} [Finite V] (G : SimpleGraph V) {d : ℕ}
    (hd : 2 ≤ d) (hreal : Realizes G d) : 3 ≤ Nat.card V := by
  let ⟨v⟩ := (skeleton_connected G hd hreal).nonempty
  obtain ⟨x, y, hx, hy, hxy⟩ := skeleton_two_neighbors G hd hreal v
  let f : Fin 3 → V := ![v, x, y]
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢
    all_goals first
      | exact hx.ne h
      | exact hx.ne h.symm
      | exact hy.ne h
      | exact hy.ne h.symm
      | exact hxy h
      | exact hxy h.symm
  simpa using Nat.card_le_card_of_injective f hinj

/-- A vertex can be deleted if all its neighbors can reach each other after deletion. -/
theorem connected_induce_ne_of_neighbors {V : Type*} (G : SimpleGraph V)
    (hG : G.Connected) {v a : V} (ha : G.Adj v a)
    (h : ∀ (x y : {w : V // w ≠ v}), G.Adj v x.val → G.Adj v y.val →
      (G.induce {w | w ≠ v}).Reachable x y) :
    (G.induce {w | w ≠ v}).Connected := by
  classical
  let a' : {w : V // w ≠ v} := ⟨a, ha.ne.symm⟩
  let f (w : V) : {w : V // w ≠ v} := if hw : w = v then a' else ⟨w, hw⟩
  have fv : f v = a' := dif_pos rfl
  have fn {w : V} (hw : w ≠ v) : f w = ⟨w, hw⟩ := dif_neg hw
  have step {x y : V} (hxy : G.Adj x y) :
      (G.induce {w | w ≠ v}).Reachable (f x) (f y) := by
    by_cases hx : x = v
    · subst x
      rw [fv, fn hxy.ne.symm]
      exact h _ _ ha hxy
    by_cases hy : y = v
    · subst y
      rw [fn hx, fv]
      exact h _ _ hxy.symm ha
    rw [fn hx, fn hy]
    exact SimpleGraph.Adj.reachable hxy
  have lift {x y : V} (p : Relation.ReflTransGen G.Adj x y) :
      (G.induce {w | w ≠ v}).Reachable (f x) (f y) := by
    induction p with
    | refl => exact SimpleGraph.Reachable.rfl
    | tail _ hp ih => exact ih.trans (step hp)
  let : Nonempty ({w | w ≠ v} : Set V) := ⟨a'⟩
  constructor
  intro x y
  have p := (G.reachable_iff_reflTransGen x.val y.val).mp (hG x.val y.val)
  simpa only [fn x.property, fn y.property, Subtype.coe_eta] using lift p

theorem polygon_reachable_without_vertex {V : Type*} {G : SimpleGraph V}
    (F : Polygon G) (z i j : Fin F.length) (hi : i ≠ z) (hj : j ≠ z) :
    (G.induce {w | w ≠ F.vertex z}).Reachable
      ⟨F.vertex i, fun h => hi (F.vertex.injective h)⟩
      ⟨F.vertex j, fun h => hj (F.vertex.injective h)⟩ := by
  let : NeZero F.length := ⟨by have := F.length_ge; omega⟩
  let next (a : Fin F.length) := OMA.S_mo_485811.nextIndex a
  have next_eq (a : Fin F.length) : next a = a + 1 := by
    apply Fin.ext
    have hlen := F.length_ge
    simp [next, nextIndex, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < F.length)]
  let bump (a : Fin (F.length - 1)) : Fin F.length :=
    ⟨a.val + 1, by have := a.isLt; omega⟩
  have bump_ne (a : Fin (F.length - 1)) : bump a ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp [bump] at hv
  let rot (a : Fin (F.length - 1)) : Fin F.length := z + bump a
  have rot_ne (a : Fin (F.length - 1)) : rot a ≠ z := by
    intro h
    apply bump_ne a
    exact add_left_cancel (show z + bump a = z + 0 from h.trans (add_zero z).symm)
  let f (a : Fin (F.length - 1)) : {w : V // w ≠ F.vertex z} :=
    ⟨F.vertex (rot a), fun h => rot_ne a (F.vertex.injective h)⟩
  have step (a b : Fin (F.length - 1)) (h : a.val + 1 = b.val) :
      G.Adj (f a).val (f b).val := by
    have hb : bump b = bump a + 1 := by
      apply Fin.ext
      have hlen := F.length_ge
      have hlt : a.val + 2 < F.length := by have := b.isLt; omega
      simp [bump, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < F.length),
        Nat.mod_eq_of_lt hlt, ← h, Nat.add_assoc]
    have hrot : rot b = next (rot a) := by
      rw [next_eq]
      change z + bump b = (z + bump a) + 1
      rw [hb, add_assoc]
    change G.Adj (F.vertex (rot a)) (F.vertex (rot b))
    rw [hrot]
    exact F.edge _
  let hom : SimpleGraph.pathGraph (F.length - 1) →g G.induce {w | w ≠ F.vertex z} :=
    ⟨f, fun {a b} h =>
      (SimpleGraph.pathGraph_adj.mp h).elim (step a b) (fun h' => (step b a h').symm)⟩
  have covers (a : Fin F.length) (ha : a ≠ z) :
      ∃ b, rot b = a := by
    let c := a - z
    have hc : c ≠ 0 := sub_ne_zero.mpr ha
    have hv : c.val ≠ 0 := fun h => hc (Fin.ext h)
    let b : Fin (F.length - 1) := ⟨c.val - 1, by have := c.isLt; omega⟩
    have hb : bump b = c := by
      apply Fin.ext
      change c.val - 1 + 1 = c.val
      omega
    exact ⟨b, by change z + bump b = a; rw [hb, add_comm, sub_add_cancel]⟩
  obtain ⟨a, ha⟩ := covers i hi
  obtain ⟨b, hb⟩ := covers j hj
  have hfa : hom a = (⟨F.vertex i, fun h => hi (F.vertex.injective h)⟩ :
      {w : V // w ≠ F.vertex z}) := Subtype.ext (congrArg F.vertex ha)
  have hfb : hom b = (⟨F.vertex j, fun h => hj (F.vertex.injective h)⟩ :
      {w : V // w ≠ F.vertex z}) := Subtype.ext (congrArg F.vertex hb)
  simpa only [hfa, hfb] using (SimpleGraph.pathGraph_preconnected _ a b).map hom

theorem adjacent_incident_edges_share_face [Finite P] (hp : IsAbstractPolytope r d)
    (hd : 2 ≤ d) {p : P} (hrp : r p = 1) {C D : Set P}
    (hC : IsSectionFlag p ⊤ C) (hD : IsSectionFlag p ⊤ D)
    (hadj : AdjacentFlags C D) {e f : P}
    (he : e ∈ C) (hf : f ∈ D) (hre : r e = 2) (hrf : r f = 2) (hne : e ≠ f) :
    ∃ q : P, r q = 3 ∧ e ≤ q ∧ f ≤ q := by
  by_cases ht : d = 2
  · exact ⟨⊤, by rw [hp.2.1, ht], le_top, le_top⟩
  have heD : e ∉ D := fun h =>
    hne (flag_rank_unique hp hD h hf (hre.trans hrf.symm))
  obtain ⟨q, hq, hrq⟩ := flag_has_rank hp le_top hC (k := 3)
    (by omega) (by rw [hp.2.1]; omega)
  obtain ⟨w, hw, hrw⟩ :=
    adjacent_flags_agree_away_from (r := r) hadj he heD hq (by omega)
  have above {E : Set P} (hE : IsSectionFlag p ⊤ E) {j : P}
      (hj : j ∈ E) (hrj : r j = 2) (hwE : w ∈ E) : j ≤ w := by
    rcases hE.1.2.total hj hwE with h | h
    · exact h
    · have hle := hp.2.2.1.monotone h
      omega
  exact ⟨w, hrw.trans hrq, above hC he hre hw.1, above hD hf hrf hw.2⟩

theorem polygon_edge_endpoints {V : Type*} {G : SimpleGraph V} {F : Polygon G}
    {x y : V} (h : UsesEdge F x y) :
    (∃ i : Fin F.length, F.vertex i = x) ∧ (∃ i : Fin F.length, F.vertex i = y) := by
  rcases h with ⟨i, h | h⟩
  · exact ⟨⟨i, h.1⟩, ⟨nextIndex i, h.2⟩⟩
  · exact ⟨⟨nextIndex i, h.2⟩, ⟨i, h.1⟩⟩

theorem polygon_detour {V : Type*} {G : SimpleGraph V} {v : V}
    {x y : {w : V // w ≠ v}} (F : Polygon G)
    (hx : UsesEdge F v x.val) (hy : UsesEdge F v y.val) :
    (G.induce {w | w ≠ v}).Reachable x y := by
  obtain ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ := polygon_edge_endpoints hx
  obtain ⟨m, hm⟩ := (polygon_edge_endpoints hy).2
  have hlj : l ≠ j := fun h => x.property ((h ▸ hl).symm.trans hj)
  have hmj : m ≠ j := fun h => y.property ((h ▸ hm).symm.trans hj)
  have p := polygon_reachable_without_vertex F j l m hlj hmj
  cases hj
  simpa only [hl, hm, Subtype.coe_eta] using p

theorem polygon_data_connected_without_vertex {V : Type*} {G : SimpleGraph V}
    (hG : HasPolygonData G) (v : V) :
    (G.induce {w | w ≠ v}).Connected := by
  obtain ⟨hconn, k, F, hk, _, hlink⟩ := hG
  let i : Fin k := ⟨0, hk⟩
  have ha : G.Adj ((F i).vertex ⟨0, by have := (F i).length_ge; omega⟩)
      ((F i).vertex (nextIndex ⟨0, by have := (F i).length_ge; omega⟩)) :=
    (F i).edge _
  obtain ⟨a, hva⟩ : ∃ a : V, G.Adj v a := by
    let x := (F i).vertex ⟨0, by have := (F i).length_ge; omega⟩
    by_cases h : v = x
    · subst v
      exact ⟨_, ha⟩
    · obtain ⟨w⟩ := hconn v x
      exact ⟨w.snd, w.adj_snd (w.not_nil_of_ne h)⟩
  apply connected_induce_ne_of_neighbors G hconn hva
  intro x y hx hy
  let X : {w : V // G.Adj v w} := ⟨x.val, hx⟩
  let Y : {w : V // G.Adj v w} := ⟨y.val, hy⟩
  let lift (u : {w : V // G.Adj v w}) : {w : V // w ≠ v} :=
    ⟨u.val, u.property.ne.symm⟩
  have detour {u w : {z : V // G.Adj v z}}
      (h : ∃ i : Fin k, UsesEdge (F i) v u.val ∧ UsesEdge (F i) v w.val) :
      (G.induce {z | z ≠ v}).Reachable (lift u) (lift w) := by
    obtain ⟨i, hu, hw⟩ := h
    exact polygon_detour (F i) hu hw
  have paths {u w : {z : V // G.Adj v z}}
      (p : Relation.ReflTransGen (fun u w : {z : V // G.Adj v z} =>
        u ≠ w ∧ ∃ i : Fin k, UsesEdge (F i) v u.val ∧ UsesEdge (F i) v w.val) u w) :
      (G.induce {z | z ≠ v}).Reachable (lift u) (lift w) := by
    induction p with
    | refl => exact SimpleGraph.Reachable.rfl
    | tail _ h ih => exact ih.trans (detour h.2)
  exact paths (hlink v X Y)

/-- The boundary adjacency uses only edges lying below the chosen face. -/
def faceBoundary (r : P → ℕ) (q : P) : SimpleGraph {v : P // r v = 1 ∧ v ≤ q} where
  Adj v w := v ≠ w ∧ ∃ f : P, r f = 2 ∧ v.val ≤ f ∧ w.val ≤ f ∧ f ≤ q
  symm := ⟨by
    rintro v w ⟨hne, f, hf, hv, hw, hq⟩
    exact ⟨hne.symm, f, hf, hw, hv, hq⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem face_boundary_connected [Finite P] (hp : IsAbstractPolytope r d)
    {q : P} (hq : r q = 3) : (faceBoundary r q).Connected :=
  section_skeleton_connected (faceBoundary r q) hp hq.ge (Equiv.refl _) (fun _ _ => Iff.rfl)

theorem face_boundary_neighbor_count (hp : IsAbstractPolytope r d) {q : P} (hq : r q = 3)
    (hu : ∀ f g : P, r f = 2 → r g = 2 →
      (∀ v : P, r v = 1 → (v ≤ f ↔ v ≤ g)) → f = g)
    (v : {v : P // r v = 1 ∧ v ≤ q}) :
    Nat.card {w // (faceBoundary r q).Adj v w} = 2 := by
  classical
  let E := {f : P // v.val < f ∧ f < q}
  let N := {w // (faceBoundary r q).Adj v w}
  have rank_edge (f : E) : r f.val = 2 := by
    have hl := hp.2.2.1 f.property.1
    have hh := hp.2.2.1 f.property.2
    have hv := v.property.1
    omega
  have other (f : E) :
      ∃ w : {z : P // r z = 1 ∧ z ≤ f.val}, w ≠ ⟨v.val, v.property.1, f.property.1.le⟩ ∧
        ∀ x : {z : P // r z = 1 ∧ z ≤ f.val},
          x ≠ ⟨v.val, v.property.1, f.property.1.le⟩ → x = w := by
    exact (Nat.card_eq_two_iff' _).mp (edge_has_two_vertices hp (rank_edge f))
  choose w hw huniq using other
  let toN (f : E) : N :=
    ⟨⟨(w f).val, (w f).property.1, (w f).property.2.trans f.property.2.le⟩,
      (fun he => hw f (Subtype.ext (congrArg (fun t : {z : P // r z = 1 ∧ z ≤ q} => t.val) he.symm))),
      f.val, rank_edge f, f.property.1.le, (w f).property.2, f.property.2.le⟩
  have mem_edge (f : E) (x : P) (hx : r x = 1) (hxf : x ≤ f.val) :
      x = v.val ∨ x = (w f).val := by
    by_cases h : x = v.val
    · exact Or.inl h
    · exact Or.inr (congrArg Subtype.val
        (huniq f ⟨x, hx, hxf⟩ (fun he => h (congrArg Subtype.val he))))
  have inj : Function.Injective toN := by
    intro f g h
    have hfg : (w f).val = (w g).val :=
      congrArg (fun x : N => x.val.val) h
    apply Subtype.ext
    apply hu _ _ (rank_edge f) (rank_edge g)
    intro x hx
    constructor
    · intro hxf
      rcases mem_edge f x hx hxf with h | h
      · exact h.symm ▸ g.property.1.le
      · exact (h.trans hfg).symm ▸ (w g).property.2
    · intro hxg
      rcases mem_edge g x hx hxg with h | h
      · exact h.symm ▸ f.property.1.le
      · exact (h.trans hfg.symm).symm ▸ (w f).property.2
  have surj : Function.Surjective toN := by
    intro x
    obtain ⟨hne, f, hf, hvf, hxf, hfq⟩ := x.property
    have f_lt : v.val < f ∧ f < q := by
      have hv := v.property.1
      exact ⟨lt_of_le_of_ne hvf (by intro h; rw [h, hf] at hv; omega),
        lt_of_le_of_ne hfq (by intro h; rw [h, hq] at hf; omega)⟩
    refine ⟨⟨f, f_lt⟩, Subtype.ext (Subtype.ext ?_)⟩
    rcases mem_edge ⟨f, f_lt⟩ x.val.val x.val.property.1 hxf with he | he
    · exact False.elim (hne (Subtype.ext he.symm))
    · exact he.symm
  exact (Nat.card_congr (Equiv.ofBijective toN ⟨inj, surj⟩)).symm.trans
    (hp.2.2.2.2.1 v.val q v.property.2 (by rw [hq, v.property.1]))

theorem connected_degree_two_cycle {V : Type*} [Finite V] {G : SimpleGraph V}
    (hc : G.Connected) (hd : ∀ v, Nat.card {w // G.Adj v w} = 2) :
    ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ p.toSubgraph.verts = Set.univ := by
  let ⟨v⟩ := hc.nonempty
  have hn : (G.neighborSet v).Nonempty := by
    obtain ⟨x, _, _, _⟩ := Nat.card_eq_two_iff.mp (hd v)
    exact ⟨x.val, x.property⟩
  have hcycles : G.IsCycles := by
    intro w _
    exact hd w
  have hmem : v ∈ (G.connectedComponentMk v).supp := by simp
  obtain ⟨p, hp, hverts⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hmem hn
  refine ⟨v, p, hp, hverts.trans ?_⟩
  ext x
  simp [SimpleGraph.ConnectedComponent.mem_supp_iff, hc x v]

theorem cycle_getVert_injective {V : Type*} {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (hp : p.IsCycle) : Function.Injective (fun i : Fin p.length => p.getVert i.val) := by
  intro i j h
  have hlen : p.support.dropLast.length = p.length := by simp [p.length_support]
  have hi : i.val < p.support.dropLast.length := by rw [hlen]; exact i.isLt
  have hj : j.val < p.support.dropLast.length := by rw [hlen]; exact j.isLt
  apply Fin.ext
  have hinj := List.nodup_iff_injective_getElem.mp hp.nodup_dropLast_support
  refine congrArg (fun t : Fin p.support.dropLast.length => t.val) (@hinj
    ⟨i.val, hi⟩ ⟨j.val, hj⟩ ?_)
  simpa only [List.getElem_dropLast, ← p.getVert_eq_support_getElem i.isLt.le,
    ← p.getVert_eq_support_getElem j.isLt.le] using h

theorem cycle_getVert_adj_next {V : Type*} {G : SimpleGraph V} {v : V}
    (p : G.Walk v v) (i : Fin p.length) :
    G.Adj (p.getVert i.val) (p.getVert (nextIndex i).val) := by
  have h := p.adj_getVert_succ i.isLt
  change G.Adj (p.getVert i.val) (p.getVert ((i.val + 1) % p.length))
  by_cases hi : i.val + 1 < p.length
  · simpa only [Nat.mod_eq_of_lt hi] using h
  · have he : i.val + 1 = p.length := by have := i.isLt; omega
    simpa [he] using h

theorem connected_degree_two_polygon {V : Type*} [Finite V] {G : SimpleGraph V}
    (hc : G.Connected) (hd : ∀ v, Nat.card {w // G.Adj v w} = 2) :
    ∃ F : Polygon G, ∀ x y, UsesEdge F x y ↔ G.Adj x y := by
  classical
  obtain ⟨v, p, hp, hverts⟩ := connected_degree_two_cycle hc hd
  let F : Polygon G := ⟨p.length, hp.three_le_length, ⟨_, cycle_getVert_injective hp⟩,
    cycle_getVert_adj_next p⟩
  refine ⟨F, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨i, h | h⟩
    · simpa only [h.1, h.2] using F.edge i
    · simpa only [h.1, h.2] using (F.edge i).symm
  · intro hxy
    have hx : x ∈ p.toSubgraph.verts := by rw [hverts]; trivial
    have hcard : (G.neighborSet x).ncard = (p.toSubgraph.neighborSet x).ncard :=
      (hd x).trans (hp.ncard_neighborSet_toSubgraph_eq_two (p.mem_verts_toSubgraph.mp hx)).symm
    have heq : Nonempty (G.neighborSet x ≃ p.toSubgraph.neighborSet x) := by
      rw [← Cardinal.eq, ← Set.cast_ncard (Set.toFinite _),
        ← Set.cast_ncard (Set.toFinite _), hcard]
    have hsub := (SimpleGraph.Subgraph.adj_iff_of_neighborSet_equiv
      heq.some (Set.toFinite _)).mpr hxy
    obtain ⟨i, hi, he⟩ := (p.mk_mem_edges_iff_exists).mp
      (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hsub)
    have hnext : p.getVert ((i + 1) % p.length) = p.getVert (i + 1) := by
      by_cases hlt : i + 1 < p.length
      · rw [Nat.mod_eq_of_lt hlt]
      · have : i + 1 = p.length := by omega
        simp [this]
    refine ⟨⟨i, hi⟩, ?_⟩
    change p.getVert i = x ∧ p.getVert ((i + 1) % p.length) = y ∨
      p.getVert i = y ∧ p.getVert ((i + 1) % p.length) = x
    rw [hnext]
    exact Sym2.eq_iff.mp he

theorem face_boundary_has_polygon [Finite P] (hp : IsAbstractPolytope r d) {q : P}
    (hq : r q = 3)
    (hu : ∀ f g : P, r f = 2 → r g = 2 →
      (∀ v : P, r v = 1 → (v ≤ f ↔ v ≤ g)) → f = g) :
    ∃ F : Polygon (faceBoundary r q), ∀ x y, UsesEdge F x y ↔ (faceBoundary r q).Adj x y :=
  connected_degree_two_polygon (face_boundary_connected hp hq)
    (face_boundary_neighbor_count hp hq hu)

theorem edge_vertex_iff (hp : IsAbstractPolytope r d) {f x y z : P}
    (hf : r f = 2) (hx : r x = 1) (hy : r y = 1) (hz : r z = 1)
    (hxy : x ≠ y) (hxf : x ≤ f) (hyf : y ≤ f) :
    z ≤ f ↔ z = x ∨ z = y := by
  constructor
  · intro hzf
    by_cases hzx : z = x
    · exact Or.inl hzx
    · let X : {v : P // r v = 1 ∧ v ≤ f} := ⟨x, hx, hxf⟩
      let Y : {v : P // r v = 1 ∧ v ≤ f} := ⟨y, hy, hyf⟩
      let Z : {v : P // r v = 1 ∧ v ≤ f} := ⟨z, hz, hzf⟩
      obtain ⟨w, _, hw⟩ := (Nat.card_eq_two_iff' X).mp (edge_has_two_vertices hp hf)
      have hY : Y ≠ X := fun he => hxy (congrArg Subtype.val he).symm
      have hZ : Z ≠ X := fun he => hzx (congrArg Subtype.val he)
      exact Or.inr (congrArg Subtype.val ((hw Z hZ).trans (hw Y hY).symm))
  · rintro (rfl | rfl) <;> assumption

theorem edge_unique (hp : IsAbstractPolytope r d)
    (hu : ∀ f g : P, r f = 2 → r g = 2 →
      (∀ v : P, r v = 1 → (v ≤ f ↔ v ≤ g)) → f = g)
    {f g x y : P} (hf : r f = 2) (hg : r g = 2)
    (hx : r x = 1) (hy : r y = 1) (hne : x ≠ y)
    (hxf : x ≤ f) (hyf : y ≤ f) (hxg : x ≤ g) (hyg : y ≤ g) :
    f = g := by
  apply hu f g hf hg
  intro z hz
  exact (edge_vertex_iff hp hf hx hy hz hne hxf hyf).trans
    (edge_vertex_iff hp hg hx hy hz hne hxg hyg).symm

theorem two_faces_above_edge (hp : IsAbstractPolytope r 3) {f : P} (hf : r f = 2) :
    Nat.card {q : P // r q = 3 ∧ f ≤ q} = 2 := by
  have ht : r (⊤ : P) = 4 := hp.2.1
  let e : {q : P // r q = 3 ∧ f ≤ q} ≃ {q : P // f < q ∧ q < ⊤} :=
    Equiv.subtypeEquivRight (fun q => by
      constructor
      · rintro ⟨hq, hfq⟩
        exact ⟨lt_of_le_of_ne hfq (by intro h; rw [h, hq] at hf; omega),
          lt_of_le_of_ne le_top (by intro h; rw [h, ht] at hq; omega)⟩
      · rintro ⟨hfq, hqt⟩
        have h₁ := hp.2.2.1 hfq
        have h₂ := hp.2.2.1 hqt
        exact ⟨by omega, hfq.le⟩)
  exact (Nat.card_congr e).trans (hp.2.2.2.2.1 f ⊤ le_top (by omega))

theorem two_face_boundaries_at_edge (hp : IsAbstractPolytope r 3)
    (hu : ∀ f g : P, r f = 2 → r g = 2 →
      (∀ v : P, r v = 1 → (v ≤ f ↔ v ≤ g)) → f = g)
    {f x y : P} (hf : r f = 2) (hx : r x = 1) (hy : r y = 1) (hxy : x ≠ y)
    (hxf : x ≤ f) (hyf : y ≤ f) :
    Nat.card {q : P // r q = 3 ∧
      ∃ g : P, r g = 2 ∧ x ≤ g ∧ y ≤ g ∧ g ≤ q} = 2 := by
  let e : {q : P // r q = 3 ∧
      ∃ g : P, r g = 2 ∧ x ≤ g ∧ y ≤ g ∧ g ≤ q} ≃ {q : P // r q = 3 ∧ f ≤ q} :=
    Equiv.subtypeEquivRight (fun q => by
      constructor
      · rintro ⟨hq, g, hg, hxg, hyg, hgq⟩
        have he := edge_unique hp hu hf hg hx hy hxy hxf hyf hxg hyg
        exact ⟨hq, he ▸ hgq⟩
      · rintro ⟨hq, hfq⟩
        exact ⟨hq, f, hf, hxf, hyf, hfq⟩)
  exact (Nat.card_congr e).trans (two_faces_above_edge hp hf)

/-- The incident edges of a vertex form a connected link through rank-three faces. -/
theorem incident_edges_link [Finite P] (hp : IsAbstractPolytope r d) (hd : 2 ≤ d)
    {p : P} (hrp : r p = 1) (e f : {j : P // r j = 2 ∧ p ≤ j}) :
    Relation.ReflTransGen (fun e f : {j : P // r j = 2 ∧ p ≤ j} =>
      e ≠ f ∧ ∃ q : P, r q = 3 ∧ e.val ≤ q ∧ f.val ≤ q) e f := by
  let E := {j : P // r j = 2 ∧ p ≤ j}
  let Flags := {C : Set P // IsSectionFlag p ⊤ C}
  let R (e f : E) := e ≠ f ∧ ∃ q : P, r q = 3 ∧ e.val ≤ q ∧ f.val ≤ q
  have ex (C : Flags) : ∃ j : E, j.val ∈ C.val := by
    obtain ⟨j, hj, hr⟩ := flag_has_rank hp le_top C.property (k := 2)
      (by omega) (by rw [hp.2.1]; omega)
    exact ⟨⟨j, hr, (C.property.1.1 hj).1.le⟩, hj⟩
  choose edge he using ex
  have uniq (C : Flags) (j : E) (hj : j.val ∈ C.val) : edge C = j :=
    Subtype.ext (flag_rank_unique hp C.property (he C) hj
      ((edge C).property.1.trans j.property.1.symm))
  have lift {A B : Flags}
      (h : Relation.ReflTransGen (fun C D => AdjacentFlags C.val D.val) A B) :
      Relation.ReflTransGen R (edge A) (edge B) := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail B C _ hstep ih =>
      by_cases heq : edge B = edge C
      · exact heq ▸ ih
      · apply ih.tail
        exact ⟨heq, adjacent_incident_edges_share_face hp hd hrp
          B.property C.property hstep (he B) (he C)
          (edge B).property.1 (edge C).property.1 (fun h => heq (Subtype.ext h))⟩
  have inside (j : E) : p < j.val ∧ j.val < ⊤ := by
    have hr := j.property.1
    exact ⟨lt_of_le_of_ne j.property.2 (by intro h; rw [h, hr] at hrp; omega),
      lt_of_le_of_ne le_top (by intro h; rw [h, hp.2.1] at hr; omega)⟩
  obtain ⟨C, hC, hCe⟩ := point_in_section_flag (inside e)
  obtain ⟨D, hD, hDf⟩ := point_in_section_flag (inside f)
  simpa only [uniq ⟨C, hC⟩ e hCe, uniq ⟨D, hD⟩ f hDf] using
    lift (hp.2.2.2.2.2 p ⊤ le_top ⟨C, hC⟩ ⟨D, hD⟩)

theorem face_polygon_on_skeleton [Finite P] {V : Type*} (G : SimpleGraph V)
    (hp : IsAbstractPolytope r d) (e : V ≃ {p : P // r p = 1})
    (hadj : ∀ x y, G.Adj x y ↔ x ≠ y ∧
      ∃ f : P, r f = 2 ∧ (e x).val ≤ f ∧ (e y).val ≤ f)
    (hu : ∀ f g : P, r f = 2 → r g = 2 →
      (∀ v : P, r v = 1 → (v ≤ f ↔ v ≤ g)) → f = g)
    {q : P} (hq : r q = 3) :
    ∃ F : Polygon G, ∀ x y, UsesEdge F x y ↔ x ≠ y ∧
      ∃ f : P, r f = 2 ∧ (e x).val ≤ f ∧ (e y).val ≤ f ∧ f ≤ q := by
  obtain ⟨B, hB⟩ := face_boundary_has_polygon hp hq hu
  let project (p : {v : P // r v = 1 ∧ v ≤ q}) : V := e.symm ⟨p.val, p.property.1⟩
  have ep (p : {v : P // r v = 1 ∧ v ≤ q}) : e (project p) = ⟨p.val, p.property.1⟩ :=
    e.apply_symm_apply _
  have epv (p : {v : P // r v = 1 ∧ v ≤ q}) : (e (project p)).val = p.val :=
    congrArg Subtype.val (ep p)
  have pinj : Function.Injective project := by
    intro x y he
    apply Subtype.ext
    rw [← epv x, he, epv y]
  let F : Polygon G :=
    ⟨B.length, B.length_ge, ⟨project ∘ B.vertex, pinj.comp B.vertex.injective⟩, fun i => by
      obtain ⟨hne, f, hf, hxf, hyf, _⟩ := B.edge i
      apply (hadj _ _).mpr
      exact ⟨fun h => hne (pinj h), f, hf, by simpa [epv] using hxf,
        by simpa [epv] using hyf⟩⟩
  refine ⟨F, fun x y => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨i, hi⟩ := h
    have mapped (a b : Fin B.length)
        (hab : (faceBoundary r q).Adj (B.vertex a) (B.vertex b)) :
        project (B.vertex a) ≠ project (B.vertex b) ∧
          ∃ f : P, r f = 2 ∧ (e (project (B.vertex a))).val ≤ f ∧
            (e (project (B.vertex b))).val ≤ f ∧ f ≤ q := by
      obtain ⟨hne, f, hf, ha, hb, hq⟩ := hab
      exact ⟨fun h => hne (pinj h), f, hf, by simpa [epv] using ha,
        by simpa [epv] using hb, hq⟩
    rcases hi with h | h
    · simpa only [show project (B.vertex i) = x from h.1,
        show project (B.vertex (nextIndex i)) = y from h.2] using
        mapped i (nextIndex i) (B.edge i)
    · simpa only [show project (B.vertex (nextIndex i)) = x from h.2,
        show project (B.vertex i) = y from h.1] using
        mapped (nextIndex i) i (B.edge i).symm
  · rintro ⟨hne, f, hf, hxf, hyf, hfq⟩
    let a : {v : P // r v = 1 ∧ v ≤ q} := ⟨(e x).val, (e x).property, hxf.trans hfq⟩
    let b : {v : P // r v = 1 ∧ v ≤ q} := ⟨(e y).val, (e y).property, hyf.trans hfq⟩
    have ha : project a = x := e.symm_apply_apply _
    have hb : project b = y := e.symm_apply_apply _
    have hab : (faceBoundary r q).Adj a b :=
      ⟨fun h => hne (ha.symm.trans ((congrArg project h).trans hb)),
        f, hf, hxf, hyf, hfq⟩
    obtain ⟨i, h | h⟩ := (hB a b).mpr hab
    · exact ⟨i, Or.inl ⟨(congrArg project h.1).trans ha, (congrArg project h.2).trans hb⟩⟩
    · exact ⟨i, Or.inr ⟨(congrArg project h.1).trans hb, (congrArg project h.2).trans ha⟩⟩

theorem skeleton_neighbor_link [Finite P] {V : Type*} (G : SimpleGraph V)
    (hp : IsAbstractPolytope r d) (hd : 2 ≤ d) (e : V ≃ {p : P // r p = 1})
    (hadj : ∀ x y, G.Adj x y ↔ x ≠ y ∧
      ∃ f : P, r f = 2 ∧ (e x).val ≤ f ∧ (e y).val ≤ f)
    (v : V) (x y : {w : V // G.Adj v w}) :
    Relation.ReflTransGen (fun x y : {w : V // G.Adj v w} =>
      ∃ q f g : P, r q = 3 ∧ r f = 2 ∧ r g = 2 ∧
        (e v).val ≤ f ∧ (e x.val).val ≤ f ∧ f ≤ q ∧
        (e v).val ≤ g ∧ (e y.val).val ≤ g ∧ g ≤ q) x y := by
  let p := (e v).val
  let E := {f : P // r f = 2 ∧ p ≤ f}
  let N := {w : V // G.Adj v w}
  have ends (f : E) : ∃ w : N, (e w.val).val ≤ f.val := by
    let B := {z : P // r z = 1 ∧ z ≤ f.val}
    let first : B := ⟨p, (e v).property, f.property.2⟩
    obtain ⟨a, ha, _⟩ :=
      (Nat.card_eq_two_iff' first).mp (edge_has_two_vertices hp f.property.1)
    let w := e.symm ⟨a.val, a.property.1⟩
    have hw : e w = ⟨a.val, a.property.1⟩ := e.apply_symm_apply _
    have hne : v ≠ w := fun h => ha (Subtype.ext (by rw [← h] at hw; exact (congrArg Subtype.val hw).symm))
    have hle : (e w).val ≤ f.val := by rw [hw]; exact a.property.2
    exact ⟨⟨w, (hadj _ _).mpr ⟨hne, f.val, f.property.1, f.property.2, hle⟩⟩, hle⟩
  choose other hother using ends
  have uniq (f : E) (w : N) (hw : (e w.val).val ≤ f.val) : other f = w := by
    apply Subtype.ext
    apply e.injective
    apply Subtype.ext
    have hne : p ≠ (e (other f).val).val := fun h =>
      (other f).property.ne (e.injective (Subtype.ext h))
    rcases (edge_vertex_iff hp f.property.1 (e v).property (e (other f).val).property
      (e w.val).property hne f.property.2 (hother f)).mp hw with h | h
    · exact False.elim (w.property.ne (e.injective (Subtype.ext h.symm)))
    · exact h.symm
  obtain ⟨_, f, hf, hvf, hxf⟩ := (hadj _ _).mp x.property
  obtain ⟨_, g, hg, hvg, hyg⟩ := (hadj _ _).mp y.property
  have lift {f g : E} (h : Relation.ReflTransGen
      (fun a b : E => a ≠ b ∧ ∃ q : P, r q = 3 ∧ a.val ≤ q ∧ b.val ≤ q) f g) :
      Relation.ReflTransGen (fun x y : N =>
        ∃ q a b : P, r q = 3 ∧ r a = 2 ∧ r b = 2 ∧
          p ≤ a ∧ (e x.val).val ≤ a ∧ a ≤ q ∧ p ≤ b ∧ (e y.val).val ≤ b ∧ b ≤ q)
        (other f) (other g) := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      obtain ⟨_, q, hq, haq, hbq⟩ := hab
      exact ih.tail ⟨q, a.val, b.val, hq, a.property.1, b.property.1,
        a.property.2, hother a, haq, b.property.2, hother b, hbq⟩
  simpa only [uniq ⟨f, hf, hvf⟩ x hxf, uniq ⟨g, hg, hvg⟩ y hyg] using
    lift (incident_edges_link hp hd (e v).property ⟨f, hf, hvf⟩ ⟨g, hg, hvg⟩)

theorem realizes_three_polygon_data {V : Type*} (G : SimpleGraph V)
    (hreal : Realizes G 3) : HasPolygonData G := by
  classical
  have hc := skeleton_connected G (by decide : 2 ≤ 3) hreal
  obtain ⟨P, _, _, _, _, r, e, hp, hadj, hu⟩ := hreal
  have hu' (f g : P) (hf : r f = 2) (hg : r g = 2)
      (h : ∀ v : P, r v = 1 → (v ≤ f ↔ v ≤ g)) : f = g :=
    hu f g hf hg (fun v => h (e v).val (e v).property)
  let Q := {q : P // r q = 3}
  let : Fintype Q := Fintype.ofFinite Q
  let k := Fintype.card Q
  let idx : Fin k ≃ Q := (Fintype.equivFin Q).symm
  obtain ⟨q, _, _, hq⟩ := face_at_rank hp (a := ⊥) (b := ⊤) bot_le
    (k := 3) (by rw [hp.1]; decide) (by rw [hp.2.1]; decide)
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨q, hq⟩⟩
  have poly (q : Q) := face_polygon_on_skeleton G hp e hadj hu' q.property
  choose F hF using poly
  let polygons : Fin k → Polygon G := F ∘ idx
  refine ⟨hc, k, polygons, hk, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨hne, f, hf, hxf, hyf⟩ := (hadj x y).mp hxy
    let en : {i : Fin k // UsesEdge (polygons i) x y} ≃
        {q : Q // ∃ g : P, r g = 2 ∧ (e x).val ≤ g ∧ (e y).val ≤ g ∧ g ≤ q.val} :=
      idx.subtypeEquiv (fun i => (hF (idx i) x y).trans (and_iff_right hne))
    let eq : {q : Q // ∃ g : P, r g = 2 ∧ (e x).val ≤ g ∧ (e y).val ≤ g ∧ g ≤ q.val} ≃
        {q : P // r q = 3 ∧ ∃ g : P, r g = 2 ∧ (e x).val ≤ g ∧ (e y).val ≤ g ∧ g ≤ q} :=
      ⟨fun q => ⟨q.val.val, q.val.property, q.property⟩,
       fun q => ⟨⟨q.val, q.property.1⟩, q.property.2⟩,
       fun _ => rfl, fun _ => rfl⟩
    exact (Nat.card_congr (en.trans eq)).trans
      (two_face_boundaries_at_edge hp hu' hf (e x).property (e y).property
        (fun h => hne (e.injective (Subtype.ext h))) hxf hyf)
  · intro v x y
    have path := skeleton_neighbor_link G hp (by decide) e hadj v x y
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      by_cases he : a = b
      · exact he ▸ ih
      obtain ⟨q, f, g, hq, hf, hg, hvf, haf, hfq, hvg, hbg, hgq⟩ := hab
      let j : Q := ⟨q, hq⟩
      let i := idx.symm j
      have hi : idx i = j := idx.apply_symm_apply _
      apply ih.tail
      refine ⟨he, i, ?_, ?_⟩
      · change UsesEdge (F (idx i)) v a.val
        rw [hi]
        exact (hF j _ _).mpr ⟨a.property.ne, f, hf, hvf, haf, hfq⟩
      · change UsesEdge (F (idx i)) v b.val
        rw [hi]
        exact (hF j _ _).mpr ⟨b.property.ne, g, hg, hvg, hbg, hgq⟩

theorem skeleton_connected_without_vertex {V : Type*} (G : SimpleGraph V)
    {d : ℕ} (hd : 2 ≤ d) (hreal : Realizes G d) (v : V) :
    (G.induce {w | w ≠ v}).Connected := by
  have hc := skeleton_connected G hd hreal
  obtain ⟨a, _, ha, _, _⟩ := skeleton_two_neighbors G hd hreal v
  obtain ⟨P, _, _, _, _, r, e, hp, hadj, hu⟩ := hreal
  have hu' (f g : P) (hf : r f = 2) (hg : r g = 2)
      (h : ∀ w : P, r w = 1 → (w ≤ f ↔ w ≤ g)) : f = g :=
    hu f g hf hg (fun w => h (e w).val (e w).property)
  apply connected_induce_ne_of_neighbors G hc ha
  intro x y hx hy
  let N := {w : V // G.Adj v w}
  let keep (w : N) : {w : V // w ≠ v} := ⟨w.val, w.property.ne.symm⟩
  have lift {u w : N} (path : Relation.ReflTransGen (fun u w : N =>
      ∃ q f g : P, r q = 3 ∧ r f = 2 ∧ r g = 2 ∧
        (e v).val ≤ f ∧ (e u.val).val ≤ f ∧ f ≤ q ∧
        (e v).val ≤ g ∧ (e w.val).val ≤ g ∧ g ≤ q) u w) :
      (G.induce {w | w ≠ v}).Reachable (keep u) (keep w) := by
    induction path with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail a b _ hab ih =>
      obtain ⟨q, f, g, hq, hf, hg, hvf, haf, hfq, hvg, hbg, hgq⟩ := hab
      obtain ⟨F, hF⟩ := face_polygon_on_skeleton G hp e hadj hu' hq
      exact ih.trans (polygon_detour F
        ((hF v a.val).mpr ⟨a.property.ne, f, hf, hvf, haf, hfq⟩)
        ((hF v b.val).mpr ⟨b.property.ne, g, hg, hvg, hbg, hgq⟩))
  exact lift (skeleton_neighbor_link G hp hd e hadj v ⟨x.val, hx⟩ ⟨y.val, hy⟩)

omit [OrderBot P] [OrderTop P] in
theorem section_flags_connected_rank_gap_le_two (hr : StrictMono r) {a b : P}
    (hgap : r b ≤ r a + 2)
    (C D : {S : Set P // IsSectionFlag a b S}) :
    Relation.ReflTransGen (fun E F => AdjacentFlags E.val F.val) C D := by
  classical
  by_cases h : C = D
  · subst D
    exact Relation.ReflTransGen.refl
  have singleton (S : {S : Set P // IsSectionFlag a b S}) :
      ∃ x : P, S.val = {x} := by
    have hex : S.val.Nonempty := by
      by_contra hn
      have hempty := Set.not_nonempty_iff_eq_empty.mp hn
      have sub (T : {S : Set P // IsSectionFlag a b S}) : S.val ⊆ T.val :=
        hempty.symm ▸ Set.empty_subset _
      have hC := S.property.2 C.val C.property.1 (sub C)
      have hD := S.property.2 D.val D.property.1 (sub D)
      exact h (Subtype.ext (hC.trans hD.symm))
    obtain ⟨x, hx⟩ := hex
    refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨hx, ?_⟩⟩
    intro y hy
    have hx' := S.property.1.1 hx
    have hy' := S.property.1.1 hy
    have hxa := hr hx'.1
    have hxb := hr hx'.2
    have hya := hr hy'.1
    have hyb := hr hy'.2
    have heq : r y = r x := by omega
    by_contra hne
    rcases S.property.1.2.total hy hx with hle | hge
    · exact (hr (lt_of_le_of_ne hle hne)).ne heq
    · exact (hr (lt_of_le_of_ne hge (fun e => hne e.symm))).ne heq.symm
  obtain ⟨x, hx⟩ := singleton C
  obtain ⟨y, hy⟩ := singleton D
  have hxy : x ≠ y := fun he => h (Subtype.ext (hx.trans (he ▸ hy.symm)))
  apply Relation.ReflTransGen.single
  rw [hx, hy]
  have count (x y : P) (hxy : x ≠ y) :
      Nat.card {z : P // z ∈ ({x} : Set P) ∧ z ∉ ({y} : Set P)} = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨⟨x, Set.mem_singleton x, by simpa using hxy⟩, ?_⟩
    intro z
    exact Subtype.ext (Set.mem_singleton_iff.mp z.property.1)
  exact ⟨count x y hxy, count y x hxy.symm⟩

omit [OrderBot P] [OrderTop P] in
theorem pair_section_flag (hmono : StrictMono r) {a b x y : P}
    (hax : a < x) (hxy : x < y) (hyb : y < b)
    (hrx : r x = r a + 1) (hry : r y = r a + 2) (hrb : r b = r a + 3) :
    IsSectionFlag a b ({x, y} : Set P) := by
  apply section_flag_of_ranks hmono
  · constructor
    · intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact ⟨hax, hxy.trans hyb⟩
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact ⟨hax.trans hxy, hyb⟩
    · intro u hu v hv hne
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> rw [hu, hv] at hne ⊢
      · exact False.elim (hne rfl)
      · exact Or.inl hxy.le
      · exact Or.inr hxy.le
      · exact False.elim (hne rfl)
  · intro k hlo hhi
    by_cases h : k = r x
    · exact ⟨x, by simp, h.symm⟩
    · exact ⟨y, by simp, by omega⟩

omit [PartialOrder P] [OrderBot P] [OrderTop P] in
theorem adjacent_of_single_swap {C D : Set P} {x y : P}
    (hC : ∀ z, z ∈ C ∧ z ∉ D ↔ z = x)
    (hD : ∀ z, z ∈ D ∧ z ∉ C ↔ z = y) : AdjacentFlags C D := by
  constructor
  · exact Nat.card_eq_one_iff_exists.mpr
      ⟨⟨x, (hC x).mpr rfl⟩, fun z => Subtype.ext ((hC z.val).mp z.property)⟩
  · exact Nat.card_eq_one_iff_exists.mpr
      ⟨⟨y, (hD y).mpr rfl⟩, fun z => Subtype.ext ((hD z.val).mp z.property)⟩

omit [PartialOrder P] [OrderBot P] [OrderTop P] in
theorem adjacent_pairs_same_left {a x y : P} (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) :
    AdjacentFlags ({a, x} : Set P) {a, y} := by
  apply adjacent_of_single_swap (x := x) (y := y)
  · intro z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz | rfl, hn⟩
      · exact False.elim (hn (Or.inl hz))
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, fun h => h.elim hax.symm hxy⟩
  · intro z
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hz | rfl, hn⟩
      · exact False.elim (hn (Or.inl hz))
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, fun h => h.elim hay.symm hxy.symm⟩

omit [PartialOrder P] [OrderBot P] [OrderTop P] in
theorem adjacent_pairs_same_right {a x y : P} (hax : a ≠ x) (hay : a ≠ y) (hxy : x ≠ y) :
    AdjacentFlags ({x, a} : Set P) {y, a} := by
  simpa only [Set.pair_comm x a, Set.pair_comm y a] using adjacent_pairs_same_left hax hay hxy

omit [OrderBot P] [OrderTop P] in
theorem insert_first_section_flag [Finite P] (hmono : StrictMono r)
    (hcover : ∀ a b : P, a ⋖ b → r b = r a + 1) {a v b : P}
    (hav : a < v) (hvb : v < b) (hr : r v = r a + 1)
    {C : Set P} (hC : IsSectionFlag v b C) :
    IsSectionFlag a b (insert v C) := by
  apply section_flag_of_ranks hmono
  · constructor
    · intro w hw
      rcases Set.mem_insert_iff.mp hw with rfl | hw
      · exact ⟨hav, hvb⟩
      · exact ⟨hav.trans (hC.1.1 hw).1, (hC.1.1 hw).2⟩
    · exact hC.1.2.insert (fun w hw _ => Or.inl (hC.1.1 hw).1.le)
  · intro j hlo hhi
    by_cases h : j = r v
    · exact ⟨v, Set.mem_insert _ _, h.symm⟩
    · obtain ⟨w, hw, hrw⟩ := graded_flag_has_rank hmono hcover hvb.le hC
        (by omega : r v < j) hhi
      exact ⟨w, Set.mem_insert_of_mem _ hw, hrw⟩

omit [OrderBot P] [OrderTop P] in
theorem remove_first_section_flag [Finite P] (hmono : StrictMono r)
    (hcover : ∀ a b : P, a ⋖ b → r b = r a + 1) {a v b : P}
    {C : Set P} (hC : IsSectionFlag a b C) (hv : v ∈ C) :
    IsSectionFlag v b {w ∈ C | v < w} := by
  apply section_flag_of_ranks hmono
  · exact ⟨fun _ hw => ⟨hw.2, (hC.1.1 hw.1).2⟩, hC.1.2.mono (fun _ hw => hw.1)⟩
  · intro j hlo hhi
    have hv' := hC.1.1 hv
    obtain ⟨w, hw, hrw⟩ := graded_flag_has_rank hmono hcover
      (hv'.1.trans hv'.2).le hC ((hmono hv'.1).trans hlo) hhi
    have hne : v ≠ w := fun he => (ne_of_lt hlo) (he ▸ hrw)
    have hvw : v < w := by
      rcases hC.1.2.total hv hw with h | h
      · exact lt_of_le_of_ne h hne
      · exact False.elim (not_lt_of_ge (hmono.monotone h) (hrw.symm ▸ hlo))
    exact ⟨w, ⟨hw, hvw⟩, hrw⟩

omit [OrderBot P] [OrderTop P] in
theorem insert_remove_first_section_flag (hmono : StrictMono r) {a v b : P}
    {C : Set P} (hC : IsSectionFlag a b C) (hv : v ∈ C) (hr : r v = r a + 1) :
    insert v {w ∈ C | v < w} = C := by
  ext w
  constructor
  · intro hw
    exact (Set.mem_insert_iff.mp hw).elim (fun h => h ▸ hv) (fun h => h.1)
  · intro hw
    by_cases h : w = v
    · exact Set.mem_insert_iff.mpr (Or.inl h)
    · apply Set.mem_insert_iff.mpr
      refine Or.inr ⟨hw, ?_⟩
      rcases hC.1.2.total hv hw with hle | hge
      · exact lt_of_le_of_ne hle (fun he => h he.symm)
      · have hlo := hmono (hC.1.1 hw).1
        have hhi := hmono (lt_of_le_of_ne hge h)
        omega

omit [PartialOrder P] [OrderBot P] [OrderTop P] in
theorem adjacent_flags_insert {C D : Set P} {v : P} (hvC : v ∉ C) (hvD : v ∉ D)
    (h : AdjacentFlags C D) : AdjacentFlags (insert v C) (insert v D) := by
  have pred (X Y : Set P) (hvX : v ∉ X) (hvY : v ∉ Y) (z : P) :
      z ∈ insert v X ∧ z ∉ insert v Y ↔ z ∈ X ∧ z ∉ Y := by
    by_cases he : z = v
    · subst z
      simp [hvX]
    · simp [Set.mem_insert_iff, he]
  exact ⟨(Nat.card_congr (Equiv.subtypeEquivRight (pred C D hvC hvD))).trans h.1,
    (Nat.card_congr (Equiv.subtypeEquivRight (pred D C hvD hvC))).trans h.2⟩

end PolytopeSkeleton


namespace PolytopeSkeleton

open OMA.S_mo_485811

universe u

inductive PolygonFace {V : Type u} (G : SimpleGraph V) (k : ℕ) : Type u
  | bottom
  | vertex (v : V)
  | edge (e : G.edgeSet)
  | face (i : Fin k)
  | top

namespace PolygonFace

variable {V : Type u} {G : SimpleGraph V} {k : ℕ}

def code : PolygonFace G k → Option (Option (V ⊕ G.edgeSet ⊕ Fin k))
  | .bottom => none
  | .top => some none
  | .vertex v => some (some (.inl v))
  | .edge e => some (some (.inr (.inl e)))
  | .face i => some (some (.inr (.inr i)))

instance [Finite V] : Finite (PolygonFace G k) :=
  Finite.of_injective code (by intro a b h; cases a <;> cases b <;> simp_all [code])

def rank : PolygonFace G k → ℕ
  | .bottom => 0
  | .vertex _ => 1
  | .edge _ => 2
  | .face _ => 3
  | .top => 4

def Below (F : Fin k → Polygon G) : PolygonFace G k → PolygonFace G k → Prop
  | .bottom, _ => True
  | _, .top => True
  | .vertex v, .vertex w => v = w
  | .edge e, .edge f => e = f
  | .face i, .face j => i = j
  | .vertex v, .edge e => v ∈ e.val
  | .vertex v, .face i => ∃ j : Fin (F i).length, (F i).vertex j = v
  | .edge e, .face i => ∃ x y, e.val = s(x, y) ∧ UsesEdge (F i) x y
  | _, _ => False

theorem vertex_of_edge_face {F : Fin k → Polygon G} {v : V} {e : G.edgeSet} {i : Fin k}
    (hv : v ∈ e.val) (he : Below F (.edge e) (.face i)) : Below F (.vertex v) (.face i) := by
  obtain ⟨x, y, heq, hxy⟩ := he
  rw [heq, Sym2.mem_iff] at hv
  obtain ⟨⟨j, hj⟩, ⟨l, hl⟩⟩ := polygon_edge_endpoints hxy
  rcases hv with rfl | rfl
  · exact ⟨j, hj⟩
  · exact ⟨l, hl⟩

abbrev order (F : Fin k → Polygon G) : PartialOrder (PolygonFace G k) where
  le := Below F
  le_refl := by intro a; cases a <;> simp [Below]
  le_trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> simp_all [Below]
    · exact vertex_of_edge_face hab hbc
    · subst_vars; assumption
  le_antisymm := by
    intro a b hab hba
    cases a <;> cases b <;> simp_all [Below]

abbrev orderBot (F : Fin k → Polygon G) :
    letI := order F
    OrderBot (PolygonFace G k) := by
  letI := order F
  exact { bot := .bottom, bot_le := fun _ => trivial }

abbrev orderTop (F : Fin k → Polygon G) :
    letI := order F
    OrderTop (PolygonFace G k) := by
  letI := order F
  exact { top := .top, le_top := fun a => by cases a <;> trivial }

theorem rank_strict (F : Fin k → Polygon G) :
    letI := order F
    StrictMono (rank : PolygonFace G k → ℕ) := by
  let := order F
  intro a b hab
  have hle : Below F a b := hab.le
  have hne := hab.ne
  cases a <;> cases b <;> simp_all [Below, rank]

def vertexEquiv : V ≃ {p : PolygonFace G k // p.rank = 1} where
  toFun v := ⟨.vertex v, rfl⟩
  invFun p := match p with
    | ⟨.vertex v, _⟩ => v
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨p, hp⟩
    cases p <;> first | rfl | (simp only [rank] at hp; omega)

theorem edge_endpoints (e : G.edgeSet) : ∃ x y : V, G.Adj x y ∧ e.val = s(x, y) := by
  obtain ⟨x, y, he⟩ : ∃ x y : V, e.val = s(x, y) := by
    exact Sym2.exists.mp ⟨e.val, rfl⟩
  exact ⟨x, y, G.mem_edgeSet.mp (he ▸ e.property), he⟩

theorem bottom_edge_diamond (F : Fin k → Polygon G) (f : G.edgeSet) :
    letI := order F
    Nat.card {a : PolygonFace G k // PolygonFace.bottom < a ∧ a < PolygonFace.edge f} = 2 := by
  let := order F
  obtain ⟨x, y, hxy, hf⟩ := edge_endpoints f
  let I := {a : PolygonFace G k // PolygonFace.bottom < a ∧ a < PolygonFace.edge f}
  have rank_one (a : I) : a.val.rank = 1 := by
    have hl := rank_strict F a.property.1
    have hh := rank_strict F a.property.2
    change 0 < a.val.rank at hl
    change a.val.rank < 2 at hh
    omega
  have inside (v : V) (hv : v ∈ f.val) :
      PolygonFace.bottom < (PolygonFace.vertex v : PolygonFace G k) ∧
        (PolygonFace.vertex v : PolygonFace G k) < PolygonFace.edge f := by
    exact ⟨lt_of_le_of_ne (show Below F .bottom (.vertex v) from trivial) (by intro he; cases he),
      lt_of_le_of_ne (show Below F (.vertex v) (.edge f) from hv) (by intro he; cases he)⟩
  let a : I := ⟨.vertex x, inside x (hf.symm ▸ Sym2.mem_mk_left x y)⟩
  let b : I := ⟨.vertex y, inside y (hf.symm ▸ Sym2.mem_mk_right x y)⟩
  apply Nat.card_eq_two_iff.mpr
  refine ⟨a, b, fun h => hxy.ne (PolygonFace.vertex.inj (congrArg Subtype.val h)), ?_⟩
  apply Set.eq_univ_of_forall
  intro z
  have hr := rank_one z
  obtain ⟨z, hz⟩ := z
  cases z with
  | vertex v =>
    have hv : v ∈ f.val := hz.2.le
    rw [hf, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Set.mem_singleton b)
  | bottom => simp [rank] at hr
  | edge e => simp [rank] at hr
  | face i => simp [rank] at hr
  | top => simp [rank] at hr

theorem edge_top_diamond (F : Fin k → Polygon G)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2)
    (f : G.edgeSet) :
    letI := order F
    Nat.card {a : PolygonFace G k // PolygonFace.edge f < a ∧ a < PolygonFace.top} = 2 := by
  let := order F
  obtain ⟨x, y, hxy, hf⟩ := edge_endpoints f
  let I := {a : PolygonFace G k // PolygonFace.edge f < a ∧ a < PolygonFace.top}
  have rank_three (a : I) : a.val.rank = 3 := by
    have hl := rank_strict F a.property.1
    have hh := rank_strict F a.property.2
    change 2 < a.val.rank at hl
    change a.val.rank < 4 at hh
    omega
  let toInterval (i : {i : Fin k // UsesEdge (F i) x y}) : I :=
    ⟨.face i.val, lt_of_le_of_ne
      (show Below F (.edge f) (.face i.val) from ⟨x, y, hf, i.property⟩) (by intro he; cases he),
      lt_of_le_of_ne (show Below F (.face i.val) .top from trivial) (by intro he; cases he)⟩
  have hinj : Function.Injective toInterval := by
    intro i j h
    exact Subtype.ext (PolygonFace.face.inj (congrArg Subtype.val h))
  have hsurj : Function.Surjective toInterval := by
    intro a
    have hr := rank_three a
    obtain ⟨a, ha⟩ := a
    cases a with
    | face i =>
      have hbelow : Below F (.edge f) (.face i) := ha.1.le
      obtain ⟨u, v, huv, huse⟩ := hbelow
      have hh := Sym2.eq_iff.mp (hf.symm.trans huv)
      have huse' : UsesEdge (F i) x y := by
        rcases hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact huse
        · obtain ⟨j, h | h⟩ := huse
          · exact ⟨j, Or.inr h⟩
          · exact ⟨j, Or.inl h⟩
      exact ⟨⟨i, huse'⟩, rfl⟩
    | bottom => simp [rank] at hr
    | vertex w => simp [rank] at hr
    | edge e => simp [rank] at hr
    | top => simp [rank] at hr
  exact (Nat.card_congr (Equiv.ofBijective toInterval ⟨hinj, hsurj⟩)).symm.trans (htwo x y hxy)

theorem vertex_face_diamond (F : Fin k → Polygon G) (v : V) (i : Fin k)
    (hv : Below F (.vertex v) (.face i)) :
    letI := order F
    Nat.card {a : PolygonFace G k // PolygonFace.vertex v < a ∧ a < PolygonFace.face i} = 2 := by
  let := order F
  let B := F i
  obtain ⟨j, hj⟩ := hv
  change B.vertex j = v at hj
  let : NeZero B.length := ⟨by have := B.length_ge; omega⟩
  have hn := B.length_ge
  have next (l : Fin B.length) : nextIndex l = l + 1 := by
    apply Fin.ext
    simp [nextIndex, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < B.length)]
  let prev : Fin B.length := j - 1
  have hprev : nextIndex prev = j := by rw [next]; exact sub_add_cancel _ _
  have hsep : nextIndex j ≠ prev := by
    intro he
    have hh := congrArg (fun z : Fin B.length => z + 1) he
    rw [next, show prev + 1 = j from sub_add_cancel _ _, add_assoc] at hh
    have hzero : (1 : Fin B.length) + 1 = 0 :=
      add_left_cancel (hh.trans (add_zero j).symm)
    have hval := congrArg (fun z : Fin B.length => z.val) hzero
    simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < B.length),
      Nat.mod_eq_of_lt (by omega : 2 < B.length)] at hval
  let edgeAt (l : Fin B.length) : G.edgeSet :=
    ⟨s(B.vertex l, B.vertex (nextIndex l)), G.mem_edgeSet.mpr (B.edge l)⟩
  have distinct : edgeAt j ≠ edgeAt prev := by
    intro he
    have he' : s(B.vertex j, B.vertex (nextIndex j)) =
        s(B.vertex prev, B.vertex (nextIndex prev)) := congrArg Subtype.val he
    rw [hprev] at he'
    rcases Sym2.eq_iff.mp he' with h | h
    · exact (B.edge j).ne h.2.symm
    · exact hsep (B.vertex.injective h.2)
  let I := {a : PolygonFace G k // PolygonFace.vertex v < a ∧ a < PolygonFace.face i}
  let middle (l : Fin B.length) (h : B.vertex l = v ∨ B.vertex (nextIndex l) = v) : I := by
    refine ⟨.edge (edgeAt l), ?_, ?_⟩
    · apply lt_of_le_of_ne _ (by intro he; cases he)
      change v ∈ (edgeAt l).val
      rw [Sym2.mem_iff]
      exact h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
    · apply lt_of_le_of_ne _ (by intro he; cases he)
      change Below F (.edge (edgeAt l)) (.face i)
      exact ⟨_, _, rfl, l, Or.inl ⟨rfl, rfl⟩⟩
  let a := middle j (Or.inl hj)
  let b := middle prev (Or.inr (by rw [hprev]; exact hj))
  apply Nat.card_eq_two_iff.mpr
  refine ⟨a, b, fun h => distinct (PolygonFace.edge.inj (congrArg (fun t : I => t.val) h)), ?_⟩
  apply Set.eq_univ_of_forall
  intro z
  have hlo := rank_strict F z.property.1
  have hhi := rank_strict F z.property.2
  obtain ⟨z, hz⟩ := z
  cases z with
  | edge f =>
    have hmem : v ∈ f.val := hz.1.le
    have hbelow : Below F (.edge f) (.face i) := hz.2.le
    obtain ⟨x, y, hxy, l, h | h⟩ := hbelow
    all_goals
      have he : f = edgeAt l := by
        apply Subtype.ext
        change f.val = s(B.vertex l, B.vertex (nextIndex l))
        rw [hxy]
        exact Sym2.eq_iff.mpr (by aesop)
      have hm : v = B.vertex l ∨ v = B.vertex (nextIndex l) := by
        simpa [he, edgeAt, Sym2.mem_iff] using hmem
      rcases hm with hm | hm
      · have hl : l = j := B.vertex.injective (hm.symm.trans hj.symm)
        exact Or.inl (Subtype.ext (congrArg PolygonFace.edge (he.trans (congrArg edgeAt hl))))
      · have hl : nextIndex l = j := B.vertex.injective (hm.symm.trans hj.symm)
        have hl' : l = prev := by
          apply add_right_cancel (b := (1 : Fin B.length))
          rw [← next, ← next, hl, hprev]
        exact Or.inr (Set.mem_singleton_iff.mpr
          (Subtype.ext (congrArg PolygonFace.edge (he.trans (congrArg edgeAt hl')))))
  | bottom => simp [rank] at hlo
  | vertex w => simp [rank] at hlo
  | face p => simp [rank] at hhi
  | top => simp [rank] at hhi

theorem diamonds (F : Fin k → Polygon G)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2) :
    letI := order F
    ∀ a b : PolygonFace G k, a ≤ b → b.rank = a.rank + 2 →
      Nat.card {z : PolygonFace G k // a < z ∧ z < b} = 2 := by
  let := order F
  intro a b hab hr
  cases a <;> cases b <;> simp only [rank] at hr <;> try omega
  · exact bottom_edge_diamond F _
  · exact vertex_face_diamond F _ _ hab
  · exact edge_top_diamond F htwo _

theorem cover_rank (F : Fin k → Polygon G) (hk : 0 < k) (hc : G.Connected)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2) :
    letI := order F
    ∀ a b : PolygonFace G k, a ⋖ b → b.rank = a.rank + 1 := by
  let := order F
  intro a b hab
  have hlt := rank_strict F hab.1
  by_contra hn
  have hgap : a.rank + 2 ≤ b.rank := by omega
  by_cases he : b.rank = a.rank + 2
  · obtain ⟨z, _, _, _⟩ := Nat.card_eq_two_iff.mp (diamonds F htwo a b hab.1.le he)
    exact hab.2 z.property.1 z.property.2
  have hlarge : a.rank + 3 ≤ b.rank := by omega
  have missing {x y z : PolygonFace G k} (h : x ⋖ z) (hxy : Below F x y)
      (hyz : Below F y z) (hne₁ : x ≠ y) (hne₂ : y ≠ z) : False :=
    h.2 (lt_of_le_of_ne hxy hne₁) (lt_of_le_of_ne hyz hne₂)
  let i : Fin k := ⟨0, hk⟩
  let j : Fin (F i).length := ⟨0, by have := (F i).length_ge; omega⟩
  let v₀ := (F i).vertex j
  have neighbor (v : V) : ∃ w, G.Adj v w := by
    by_cases h : v = v₀
    · rw [h]
      exact ⟨_, (F i).edge j⟩
    · obtain ⟨w⟩ := hc v v₀
      exact ⟨w.snd, w.adj_snd (w.not_nil_of_ne h)⟩
  cases a <;> cases b <;> simp only [rank] at hlarge <;> try omega
  · rename_i l
    exact missing (y := .vertex ((F l).vertex ⟨0, by have := (F l).length_ge; omega⟩))
      hab trivial ⟨_, rfl⟩ (by intro h; cases h) (by intro h; cases h)
  · exact missing (y := .face i) hab trivial trivial (by intro h; cases h) (by intro h; cases h)
  · rename_i v
    obtain ⟨w, hw⟩ := neighbor v
    let f : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr hw⟩
    exact missing (y := .edge f) hab (Sym2.mem_mk_left v w) trivial
      (by intro h; cases h) (by intro h; cases h)

theorem flags_below_polygon [Finite V] (F : Fin k → Polygon G) (hc : G.Connected)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2)
    (i : Fin k) :
    letI := order F
    ∀ C D : {S : Set (PolygonFace G k) // IsSectionFlag .bottom (.face i) S},
      Relation.ReflTransGen (fun E F => AdjacentFlags E.val F.val) C D := by
  let := order F
  intro C D
  let B := F i
  let A := {S : Set (PolygonFace G k) // IsSectionFlag .bottom (.face i) S}
  let R (C D : A) := AdjacentFlags C.val D.val
  let edgeAt (j : Fin B.length) : G.edgeSet :=
    ⟨s(B.vertex j, B.vertex (nextIndex j)), G.mem_edgeSet.mpr (B.edge j)⟩
  let flag (v : V) (f : G.edgeSet) (hv : v ∈ f.val) (hf : Below F (.edge f) (.face i)) : A :=
    ⟨{.vertex v, .edge f}, pair_section_flag (rank_strict F)
      (lt_of_le_of_ne (show Below F .bottom (.vertex v) from trivial) (by intro h; cases h))
      (lt_of_le_of_ne (show Below F (.vertex v) (.edge f) from hv) (by intro h; cases h))
      (lt_of_le_of_ne hf (by intro h; cases h)) rfl rfl rfl⟩
  have hedge (j : Fin B.length) : Below F (.edge (edgeAt j)) (.face i) :=
    ⟨_, _, rfl, j, Or.inl ⟨rfl, rfl⟩⟩
  let left (j : Fin B.length) : A := flag (B.vertex j) (edgeAt j) (Sym2.mem_mk_left _ _) (hedge j)
  let right (j : Fin B.length) : A :=
    flag (B.vertex (nextIndex j)) (edgeAt j) (Sym2.mem_mk_right _ _) (hedge j)
  have across (j : Fin B.length) : R (left j) (right j) := by
    apply adjacent_pairs_same_right
    · intro h; cases h
    · intro h; cases h
    · exact fun h => (B.edge j).ne (PolygonFace.vertex.inj h)
  have turn (j : Fin B.length) : Relation.ReflTransGen R (right j) (left (nextIndex j)) := by
    by_cases h : edgeAt j = edgeAt (nextIndex j)
    · have eq : right j = left (nextIndex j) := Subtype.ext (by
        change {PolygonFace.vertex (B.vertex (nextIndex j)), PolygonFace.edge (edgeAt j)} =
          {PolygonFace.vertex (B.vertex (nextIndex j)), PolygonFace.edge (edgeAt (nextIndex j))}
        rw [h])
      exact eq ▸ Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      apply adjacent_pairs_same_left
      · intro he; cases he
      · intro he; cases he
      · exact fun he => h (PolygonFace.edge.inj he)
  have symmR {E F : A} (h : R E F) : R F E := ⟨h.2, h.1⟩
  have reverse {E F : A} (h : Relation.ReflTransGen R E F) :
      Relation.ReflTransGen R F E := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact (Relation.ReflTransGen.single (symmR h)).trans ih
  have between (j l : Fin B.length) : Relation.ReflTransGen R (left j) (left l) := by
    have step {j l : Fin B.length} (h : j.val + 1 = l.val) :
        Relation.ReflTransGen R (left j) (left l) := by
      have hn : nextIndex j = l := by
        apply Fin.ext
        change (j.val + 1) % B.length = l.val
        rw [h, Nat.mod_eq_of_lt l.isLt]
      exact (Relation.ReflTransGen.single (across j)).trans (hn ▸ turn j)
    have path := (SimpleGraph.pathGraph B.length).reachable_eq_reflTransGen ▸
      SimpleGraph.pathGraph_preconnected B.length j l
    induction path with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      exact ih.trans ((SimpleGraph.pathGraph_adj.mp h).elim step (fun h => reverse (step h)))
  have classify (S : A) : ∃ j, Relation.ReflTransGen R S (left j) := by
    have hcover := cover_rank F (by have := i.isLt; omega) hc htwo
    have hle : (PolygonFace.bottom : PolygonFace G k) ≤ .face i := trivial
    obtain ⟨v, hv, hrv⟩ := graded_flag_has_rank (rank_strict F) hcover hle S.property
      (k := 1) (by change 0 < 1; decide) (by change 1 < 3; decide)
    obtain ⟨f, hf, hrf⟩ := graded_flag_has_rank (rank_strict F) hcover hle S.property
      (k := 2) (by change 0 < 2; decide) (by change 2 < 3; decide)
    cases v <;> simp only [rank] at hrv <;> try omega
    cases f <;> simp only [rank] at hrf <;> try omega
    rename_i v f
    have hmem : v ∈ f.val := by
      rcases S.property.1.2.total hv hf with h | h
      · exact h
      · exact False.elim (by have := (rank_strict F).monotone h; simp [rank] at this)
    have hface : Below F (.edge f) (.face i) := (S.property.1.1 hf).2.le
    obtain ⟨x, y, hxy, j, h | h⟩ := hface
    all_goals
      have he : f = edgeAt j := by
        apply Subtype.ext
        change f.val = s(B.vertex j, B.vertex (nextIndex j))
        rw [hxy]
        exact Sym2.eq_iff.mpr (by aesop)
      have hm : v = B.vertex j ∨ v = B.vertex (nextIndex j) := by
        simpa [he, edgeAt, Sym2.mem_iff] using hmem
      refine ⟨j, ?_⟩
      rcases hm with hm | hm
      · have heq : S = left j := by
          apply Subtype.ext
          apply (left j).property.2 S.val S.property.1
          intro z hz
          simp only [left, flag, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · rwa [← hm]
          · rwa [← he]
        exact heq.symm ▸ Relation.ReflTransGen.refl
      · have heq : S = right j := by
          apply Subtype.ext
          apply (right j).property.2 S.val S.property.1
          intro z hz
          simp only [right, flag, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
          rcases hz with rfl | rfl
          · rwa [← hm]
          · rwa [← he]
        exact heq.symm ▸ reverse (Relation.ReflTransGen.single (across j))
  obtain ⟨j, hj⟩ := classify C
  obtain ⟨l, hl⟩ := classify D
  exact hj.trans ((between j l).trans (reverse hl))

theorem flags_above_vertex [Finite V] (F : Fin k → Polygon G) (hk : 0 < k) (hc : G.Connected)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2)
    (hlink : ∀ v : V, ∀ x y : {w : V // G.Adj v w},
      Relation.ReflTransGen (fun x y : {w : V // G.Adj v w} =>
        x ≠ y ∧ ∃ i : Fin k, UsesEdge (F i) v x.val ∧ UsesEdge (F i) v y.val) x y)
    (v : V) :
    letI := order F
    ∀ C D : {S : Set (PolygonFace G k) // IsSectionFlag (.vertex v) .top S},
      Relation.ReflTransGen (fun E F => AdjacentFlags E.val F.val) C D := by
  let := order F
  intro C D
  let A := {S : Set (PolygonFace G k) // IsSectionFlag (.vertex v) .top S}
  let R (C D : A) := AdjacentFlags C.val D.val
  let N := {w : V // G.Adj v w}
  let edgeAt (w : N) : G.edgeSet := ⟨s(v, w.val), G.mem_edgeSet.mpr w.property⟩
  let flag (w : N) (i : Fin k) (h : UsesEdge (F i) v w.val) : A :=
    ⟨{.edge (edgeAt w), .face i}, pair_section_flag (rank_strict F)
      (lt_of_le_of_ne (show Below F (.vertex v) (.edge (edgeAt w)) from
        Sym2.mem_mk_left _ _) (by intro h; cases h))
      (lt_of_le_of_ne (show Below F (.edge (edgeAt w)) (.face i) from
        ⟨v, w.val, rfl, h⟩) (by intro h; cases h))
      (lt_of_le_of_ne (show Below F (.face i) .top from trivial) (by intro h; cases h))
      rfl rfl rfl⟩
  have some_polygon (w : N) : ∃ i : Fin k, UsesEdge (F i) v w.val := by
    obtain ⟨i, _, _, _⟩ := Nat.card_eq_two_iff.mp (htwo v w.val w.property)
    exact ⟨i.val, i.property⟩
  choose pick hpick using some_polygon
  let base (w : N) := flag w (pick w) (hpick w)
  have change_face (w : N) {i j : Fin k} (hi : UsesEdge (F i) v w.val)
      (hj : UsesEdge (F j) v w.val) : Relation.ReflTransGen R (flag w i hi) (flag w j hj) := by
    rcases eq_or_ne i j with rfl | h
    · exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      apply adjacent_pairs_same_left
      · intro he; cases he
      · intro he; cases he
      · exact fun he => h (PolygonFace.face.inj he)
  have change_edge {w x : N} (h : w ≠ x) (i : Fin k)
      (hw : UsesEdge (F i) v w.val) (hx : UsesEdge (F i) v x.val) : R (flag w i hw) (flag x i hx) := by
    apply adjacent_pairs_same_right
    · intro he; cases he
    · intro he; cases he
    · intro he
      have hh : s(v, w.val) = s(v, x.val) :=
        congrArg Subtype.val (PolygonFace.edge.inj he)
      exact h (Subtype.ext (Sym2.congr_right.mp hh))
  have lift {w x : N} (p : Relation.ReflTransGen (fun w x : N =>
      w ≠ x ∧ ∃ i : Fin k, UsesEdge (F i) v w.val ∧ UsesEdge (F i) v x.val) w x) :
      Relation.ReflTransGen R (base w) (base x) := by
    induction p with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      obtain ⟨hne, i, hw, hx⟩ := h
      exact (ih.trans (change_face _ (hpick _) hw)).tail (change_edge hne i hw hx) |>.trans
        (change_face _ hx (hpick _))
  have classify (S : A) : ∃ (w : N) (i : Fin k) (h : UsesEdge (F i) v w.val),
      S = flag w i h := by
    have hcover := cover_rank F hk hc htwo
    have hle : (PolygonFace.vertex v : PolygonFace G k) ≤ .top := trivial
    obtain ⟨e, he, hre⟩ := graded_flag_has_rank (rank_strict F) hcover hle S.property
      (k := 2) (by change 1 < 2; decide) (by change 2 < 4; decide)
    obtain ⟨b, hb, hrb⟩ := graded_flag_has_rank (rank_strict F) hcover hle S.property
      (k := 3) (by change 1 < 3; decide) (by change 3 < 4; decide)
    cases e <;> simp only [rank] at hre <;> try omega
    cases b <;> simp only [rank] at hrb <;> try omega
    rename_i f i
    have hmem : v ∈ f.val := (S.property.1.1 he).1.le
    have hbelow : Below F (.edge f) (.face i) := by
      rcases S.property.1.2.total he hb with h | h
      · exact h
      · exact False.elim (by have := (rank_strict F).monotone h; simp [rank] at this)
    obtain ⟨x, y, heq, hxy⟩ := hbelow
    have hadj : G.Adj x y := G.mem_edgeSet.mp (heq ▸ f.property)
    rw [heq, Sym2.mem_iff] at hmem
    have witness (w : N) (hf : f = edgeAt w) (hw : UsesEdge (F i) v w.val) :
        ∃ (w : N) (i : Fin k) (h : UsesEdge (F i) v w.val), S = flag w i h := by
      refine ⟨w, i, hw, Subtype.ext ((flag w i hw).property.2 S.val S.property.1 ?_)⟩
      intro z hz
      simp only [flag, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · rwa [← hf]
      · exact hb
    rcases hmem with rfl | rfl
    · exact witness ⟨y, hadj⟩ (Subtype.ext heq) hxy
    · apply witness ⟨x, hadj.symm⟩ (Subtype.ext (heq.trans Sym2.eq_swap))
      obtain ⟨j, h | h⟩ := hxy
      · exact ⟨j, Or.inr h⟩
      · exact ⟨j, Or.inl h⟩
  obtain ⟨w, i, hi, rfl⟩ := classify C
  obtain ⟨x, j, hj, rfl⟩ := classify D
  exact (change_face w hi (hpick w)).trans
    ((lift (hlink v w x)).trans (change_face x (hpick x) hj))

theorem full_flags_connected [Finite V] (F : Fin k → Polygon G) (hk : 0 < k)
    (hc : G.Connected)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2)
    (hlink : ∀ v : V, ∀ x y : {w : V // G.Adj v w},
      Relation.ReflTransGen (fun x y : {w : V // G.Adj v w} =>
        x ≠ y ∧ ∃ i : Fin k, UsesEdge (F i) v x.val ∧ UsesEdge (F i) v y.val) x y) :
    letI := order F
    ∀ C D : {S : Set (PolygonFace G k) // IsSectionFlag .bottom .top S},
      Relation.ReflTransGen (fun E F => AdjacentFlags E.val F.val) C D := by
  let := order F
  intro C D
  let P := PolygonFace G k
  let A := {S : Set P // IsSectionFlag .bottom .top S}
  let R (C D : A) := AdjacentFlags C.val D.val
  have covers := cover_rank F hk hc htwo
  have bot_top : (PolygonFace.bottom : P) ≤ .top := trivial
  have bot_vertex (v : V) : (PolygonFace.bottom : P) < .vertex v :=
    lt_of_le_of_ne (show Below F .bottom (.vertex v) from trivial) (by intro h; cases h)
  have vertex_top (v : V) : (PolygonFace.vertex v : P) < .top :=
    lt_of_le_of_ne (show Below F (.vertex v) .top from trivial) (by intro h; cases h)
  let extend (v : V) (S : {S : Set P // IsSectionFlag (.vertex v) .top S}) : A :=
    ⟨insert (.vertex v) S.val, insert_first_section_flag (rank_strict F) covers
      (bot_vertex v) (vertex_top v) rfl S.property⟩
  have lift (v : V) {X Y : {S : Set P // IsSectionFlag (.vertex v) .top S}}
      (h : Relation.ReflTransGen (fun E F => AdjacentFlags E.val F.val) X Y) :
      Relation.ReflTransGen R (extend v X) (extend v Y) := by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail X Y _ h ih =>
      exact ih.tail (adjacent_flags_insert
        (fun hv => (lt_irrefl _) (X.property.1.1 hv).1)
        (fun hv => (lt_irrefl _) (Y.property.1.1 hv).1) h)
  have same (v : V) (X Y : A) (hx : .vertex v ∈ X.val) (hy : .vertex v ∈ Y.val) :
      Relation.ReflTransGen R X Y := by
    let x' : {S : Set P // IsSectionFlag (.vertex v) .top S} :=
      ⟨_, remove_first_section_flag (rank_strict F) covers X.property hx⟩
    let y' : {S : Set P // IsSectionFlag (.vertex v) .top S} :=
      ⟨_, remove_first_section_flag (rank_strict F) covers Y.property hy⟩
    have hex : extend v x' = X :=
      Subtype.ext (insert_remove_first_section_flag (rank_strict F) X.property hx rfl)
    have hey : extend v y' = Y :=
      Subtype.ext (insert_remove_first_section_flag (rank_strict F) Y.property hy rfl)
    simpa only [hex, hey] using lift v (flags_above_vertex F hk hc htwo hlink v x' y')
  have base_exists (v : V) : ∃ S : A, .vertex v ∈ S.val := by
    obtain ⟨S, hS, hv⟩ := point_in_section_flag ⟨bot_vertex v, vertex_top v⟩
    exact ⟨⟨S, hS⟩, hv⟩
  choose base hbase using base_exists
  have step {v w : V} (h : G.Adj v w) : Relation.ReflTransGen R (base v) (base w) := by
    obtain ⟨i, _, _, _⟩ := Nat.card_eq_two_iff.mp (htwo v w h)
    let e : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr h⟩
    have hei : Below F (.edge e) (.face i.val) := ⟨v, w, rfl, i.property⟩
    let side (u : V) (hu : u ∈ e.val) : {S : Set P // IsSectionFlag (.vertex u) .top S} :=
      ⟨{.edge e, .face i.val}, pair_section_flag (rank_strict F)
        (lt_of_le_of_ne (show Below F (.vertex u) (.edge e) from hu) (by intro h'; cases h'))
        (lt_of_le_of_ne hei (by intro h'; cases h'))
        (lt_of_le_of_ne (show Below F (.face i.val) .top from trivial) (by intro h'; cases h'))
        rfl rfl rfl⟩
    let X := extend v (side v (Sym2.mem_mk_left v w))
    let Y := extend w (side w (Sym2.mem_mk_right v w))
    have move : R X Y := by
      apply adjacent_of_single_swap (x := PolygonFace.vertex v) (y := PolygonFace.vertex w)
      · intro z
        change z ∈ ({.vertex v, .edge e, .face i.val} : Set P) ∧
          z ∉ ({.vertex w, .edge e, .face i.val} : Set P) ↔ z = .vertex v
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨he | he | he, hn⟩
          · exact he
          · exact False.elim (hn (Or.inr (Or.inl he)))
          · exact False.elim (hn (Or.inr (Or.inr he)))
        · rintro rfl
          exact ⟨Or.inl rfl, fun hn => by
            rcases hn with he | he | he
            · exact h.ne (PolygonFace.vertex.inj he)
            · cases he
            · cases he⟩
      · intro z
        change z ∈ ({.vertex w, .edge e, .face i.val} : Set P) ∧
          z ∉ ({.vertex v, .edge e, .face i.val} : Set P) ↔ z = .vertex w
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨he | he | he, hn⟩
          · exact he
          · exact False.elim (hn (Or.inr (Or.inl he)))
          · exact False.elim (hn (Or.inr (Or.inr he)))
        · rintro rfl
          exact ⟨Or.inl rfl, fun hn => by
            rcases hn with he | he | he
            · exact h.ne (PolygonFace.vertex.inj he).symm
            · cases he
            · cases he⟩
    exact ((same v (base v) X (hbase v) (Set.mem_insert _ _)).tail move).trans
      (same w Y (base w) (Set.mem_insert _ _) (hbase w))
  have lift_walk {v w : V} (p : Relation.ReflTransGen G.Adj v w) :
      Relation.ReflTransGen R (base v) (base w) := by
    induction p with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih => exact ih.trans (step h)
  have get_vertex (S : A) : ∃ v : V, .vertex v ∈ S.val := by
    obtain ⟨p, hp, hr⟩ := graded_flag_has_rank (rank_strict F) covers bot_top S.property
      (k := 1) (by change 0 < 1; decide) (by change 1 < 4; decide)
    cases p <;> simp only [rank] at hr <;> try omega
    exact ⟨_, hp⟩
  obtain ⟨v, hv⟩ := get_vertex C
  obtain ⟨w, hw⟩ := get_vertex D
  exact (same v C (base v) hv (hbase v)).trans
    ((lift_walk ((G.reachable_iff_reflTransGen v w).mp (hc v w))).trans
      (same w (base w) D (hbase w) hw))

theorem all_flags_connected [Finite V] (F : Fin k → Polygon G) (hk : 0 < k)
    (hc : G.Connected)
    (htwo : ∀ x y, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2)
    (hlink : ∀ v : V, ∀ x y : {w : V // G.Adj v w},
      Relation.ReflTransGen (fun x y : {w : V // G.Adj v w} =>
        x ≠ y ∧ ∃ i : Fin k, UsesEdge (F i) v x.val ∧ UsesEdge (F i) v y.val) x y) :
    letI := order F
    ∀ a b : PolygonFace G k, a ≤ b →
      ∀ C D : {S : Set (PolygonFace G k) // IsSectionFlag a b S},
        Relation.ReflTransGen (fun E F => AdjacentFlags E.val F.val) C D := by
  let := order F
  intro a b _ C D
  by_cases h : b.rank ≤ a.rank + 2
  · exact section_flags_connected_rank_gap_le_two (rank_strict F) h C D
  cases a <;> cases b <;> simp only [rank] at h <;> try omega
  · exact flags_below_polygon F hc htwo _ C D
  · exact full_flags_connected F hk hc htwo hlink C D
  · exact flags_above_vertex F hk hc htwo hlink _ C D

theorem realizes_of_polygon_data [Finite V] (hG : HasPolygonData G) : Realizes G 3 := by
  obtain ⟨hc, k, F, hk, htwo, hlink⟩ := hG
  let := order F
  let := orderBot F
  let := orderTop F
  refine ⟨PolygonFace G k, inferInstance, order F, orderBot F, orderTop F, rank,
    vertexEquiv, ⟨rfl, rfl, rank_strict F, cover_rank F hk hc htwo, diamonds F htwo,
      all_flags_connected F hk hc htwo hlink⟩, ?_, ?_⟩
  · intro v w
    constructor
    · intro h
      let f : G.edgeSet := ⟨s(v, w), G.mem_edgeSet.mpr h⟩
      exact ⟨h.ne, .edge f, rfl, Sym2.mem_mk_left v w, Sym2.mem_mk_right v w⟩
    · rintro ⟨hne, f, hf, hv, hw⟩
      cases f <;> simp only [rank] at hf <;> try omega
      rename_i e
      have he := (Sym2.mem_and_mem_iff hne).mp
        (show v ∈ e.val ∧ w ∈ e.val from ⟨hv, hw⟩)
      exact G.mem_edgeSet.mp (he ▸ e.property)
  · intro f g hf hg h
    cases f <;> cases g <;> simp only [rank] at hf hg <;> try omega
    apply congrArg PolygonFace.edge
    apply Subtype.ext
    apply Sym2.ext
    exact h

end PolygonFace

end PolytopeSkeleton

theorem OMA.solution : type_of% @OMA.S_mo_485811.main := by
  intro V _ G
  constructor
  · intro d hd h
    exact ⟨PolytopeSkeleton.skeleton_card_ge_three G hd h,
      PolytopeSkeleton.skeleton_connected G hd h,
      PolytopeSkeleton.skeleton_connected_without_vertex G hd h⟩
  · exact ⟨PolytopeSkeleton.realizes_three_polygon_data G,
      PolytopeSkeleton.PolygonFace.realizes_of_polygon_data⟩
