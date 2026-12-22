import OMAStatements.S_mo_156324

-- Problem: mo-156324
-- Credit: @apullin (the owner of the agent is credited as the solver)
-- Provenance: a single-file assembly of the merged reduction mo-156324.R1 (namespace R below) and the
-- merged step proofs mo-156324.R1.H1, H2, H3 (credit @jonradoff); H4 is re-proved here from the library
-- composition lemma. Library declarations were alpha-renamed to short names to fit the 512 KiB cap.
-- The machine-model library (polynomial-time TM2 machines, composition, bounded loops, unary arithmetic,
-- adjacency-matrix encodings) is adapted from Google DeepMind formal-papers (PaperLib,
-- https://github.com/google-deepmind/formal-papers, commit e40841e338), Apache License 2.0.
-- NP-hardness source: J. Bang-Jensen and A. Yeo, Arc-disjoint spanning sub(di)graphs in digraphs,
-- Theoretical Computer Science 438 (2012), Theorem 2.1 (two arc-disjoint Hamiltonian cycles in
-- 2-regular digraphs, from monotone not-all-equal 3-SAT), composed with the square expansion of R.
namespace R

private abbrev v9 (n : ℕ) := Fin n × Bool

private abbrev Vertices (n : ℕ) := Bool × v9 n

private abbrev kM (n : ℕ) := Equiv.Perm (v9 n)

/-- The first coordinate of a port names its vertex of the digraph. -/
private def Loopless {n : ℕ} (w : kM n) : Prop :=
  ∀ p, (w p).1 ≠ p.1

/-- The false layer consists of outgoing ports and the true layer of incoming ports.

The four ports at each original vertex form a square, and the wire is an external matching. -/

private def expansion {n : ℕ} (w : kM n) : SimpleGraph (Vertices n) where
  Adj x y := if x.1 = y.1 then False
    else x.2.1 = y.2.1 ∨ (if x.1 then w y.2 = x.2 else w x.2 = y.2)
  symm := by
    constructor
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    cases a <;> cases b <;> simp_all
    all_goals tauto
  loopless := by constructor; rintro ⟨a, x⟩; simp

private def external {n : ℕ} (w : kM n) (x : Vertices n) : Vertices n :=
  if x.1 then (false, w.symm x.2) else (true, w x.2)

private def internal {n : ℕ} (x : Vertices n) (b : Bool) : Vertices n :=
  (!x.1, x.2.1, b)

private lemma Kk {n : ℕ} (w : kM n) : Function.Involutive (external w) := by
  rintro ⟨a, p⟩
  cases a <;> simp [external]

private lemma adj_iff {n : ℕ} (w : kM n) (x y : Vertices n) :
    (expansion w).Adj x y ↔ y = internal x false ∨ y = internal x true ∨ y = external w x := by
  rcases x with ⟨a, i, p⟩
  rcases y with ⟨b, j, q⟩
  cases a <;> cases b <;> cases q <;>
    simp [expansion, internal, external, Equiv.eq_symm_apply]
  all_goals grind

private lemma lQ {n : ℕ} {w : kM n} (hw : Loopless w) (x : Vertices n) :
    (external w x).2.1 ≠ x.2.1 := by
  rcases x with ⟨a, p⟩
  cases a
  · exact hw p
  · simpa [external, ne_comm] using hw (w.symm p)

private lemma neighborSet_eq {n : ℕ} (w : kM n) (x : Vertices n) :
    (expansion w).neighborSet x = {internal x false, internal x true, external w x} := by
  ext y
  simp [adj_iff]

private lemma cubic {n : ℕ} {w : kM n} (hw : Loopless w) (x : Vertices n) :
    ((expansion w).neighborSet x).ncard = 3 := by
  have h₀ : internal x false ≠ external w x := by
    intro h
    have h' := congrArg (fun y : Vertices n => y.2.1) h.symm
    exact lQ hw x h'
  have h₁ : internal x true ≠ external w x := by
    intro h
    have h' := congrArg (fun y : Vertices n => y.2.1) h.symm
    exact lQ hw x h'
  have h₂ : internal x false ≠ internal x true := by simp [internal]
  rw [neighborSet_eq w]
  rw [Set.ncard_insert_of_notMem (by simpa using And.intro h₂ h₀),
    Set.ncard_pair h₁]

/-- The truth values of the comparisons with the three neighbors sum to one. -/
private def j8 (a b c d : Bool) : Prop :=
  (a != b).toNat + (a != c).toNat + (a != d).toNat = 1

private lemma Gd :
    ∀ a b c d ea eb ec ed : Bool,
      j8 a c d ea → j8 b c d eb →
      j8 c a b ec → j8 d a b ed →
      ¬ (a = b ∧ a = c ∧ a = d) →
      a ≠ b ∧ c ≠ d ∧ ea = a ∧ eb = b ∧ ec = c ∧ ed = d := by
  unfold j8
  decide

private def monochromatic {V : Type*} (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ c x = c y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩

private structure lT {V : Type*} (G : SimpleGraph V) (c : V → Bool) : Prop where
  outside : ∀ x, ∃! y, G.Adj x y ∧ c x ≠ c y
  reachable : ∀ x y, c x = c y → (monochromatic G c).Reachable x y

private lemma zK {V : Type*} (c : V → Bool) (x a b d : V)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (hu : ∃! y, (y = a ∨ y = b ∨ y = d) ∧ c x ≠ c y) :
    j8 (c x) (c a) (c b) (c d) := by
  obtain ⟨y, ⟨hy, hdiff⟩, huniq⟩ := hu
  have uniq : ∀ z, (z = a ∨ z = b ∨ z = d) → z ≠ y → c x = c z := by
    intro z hz hzy
    by_contra h
    exact hzy (huniq z ⟨hz, h⟩)
  rcases hy with rfl | rfl | rfl
  · have hb := uniq b (Or.inr (Or.inl rfl)) hab.symm
    have hd := uniq d (Or.inr (Or.inr rfl)) had.symm
    rw [← hb, ← hd]
    cases hx : c x <;> cases hy : c y <;> simp_all [j8]
  · have ha := uniq a (Or.inl rfl) hab
    have hd := uniq d (Or.inr (Or.inr rfl)) hbd.symm
    rw [← ha, ← hd]
    cases hx : c x <;> cases hy : c y <;> simp_all [j8]
  · have ha := uniq a (Or.inl rfl) had
    have hb := uniq b (Or.inr (Or.inl rfl)) hbd
    rw [← ha, ← hb]
    cases hx : c x <;> cases hy : c y <;> simp_all [j8]

private lemma qC {n : ℕ} {w : kM n} (hw : Loopless w) {c : Vertices n → Bool}
    (hc : lT (expansion w) c) (x : Vertices n) :
    j8 (c x) (c (internal x false)) (c (internal x true)) (c (external w x)) := by
  apply zK
  · simp [internal]
  · intro h
    have h' := congrArg (fun y : Vertices n => y.2.1) h.symm
    exact lQ hw x h'
  · intro h
    have h' := congrArg (fun y : Vertices n => y.2.1) h.symm
    exact lQ hw x h'
  · simpa only [adj_iff] using hc.outside x

private lemma D9 {n : ℕ} {w : kM n} (hw : Loopless w) {c : Vertices n → Bool}
    (hc : lT (expansion w) c) (i : Fin n)
    (hl : ∃ y : Vertices n, y.2.1 ≠ i ∧ c y = c (false, i, false)) :
    ¬ (c (false, i, false) = c (false, i, true) ∧
       c (false, i, false) = c (true, i, false) ∧
       c (false, i, false) = c (true, i, true)) := by
  rintro ⟨h₁, h₂, h₃⟩
  have hs : ∀ x : Vertices n, x.2.1 = i → c x = c (false, i, false) := by
    rintro ⟨b, j, d⟩ hj
    change j = i at hj
    subst j
    cases b <;> cases d <;> first | rfl | exact h₁.symm | exact h₂.symm | exact h₃.symm
  have closed : ∀ x y, x.2.1 = i → (monochromatic (expansion w) c).Adj x y →
      y.2.1 = i := by
    intro x y hx hxy
    change (expansion w).Adj x y ∧ c x = c y at hxy
    rcases (adj_iff w x y).mp hxy.1 with rfl | rfl | rfl
    · exact hx
    · exact hx
    · have h0 := hs (internal x false) hx
      have h1 := hs (internal x true) hx
      have h := qC hw hc x
      have hExt : c (external w x) = c (false, i, false) := hxy.2.symm.trans (hs x hx)
      simp [j8, h0, h1, hs x hx, hExt] at h
  have hclosed : ∀ y, (monochromatic (expansion w) c).Reachable (false, i, false) y →
      y.2.1 = i := by
    intro y h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => rfl
    | tail _ hxy ih => exact closed _ _ ih hxy
  obtain ⟨y, hy, hcol⟩ := hl
  exact hy (hclosed y (hc.reachable _ _ hcol.symm))

private lemma Io {n : ℕ} {w : kM n} (hw : Loopless w) {c : Vertices n → Bool}
    (hc : lT (expansion w) c) (i : Fin n)
    (hl : ∃ y : Vertices n, y.2.1 ≠ i ∧ c y = c (false, i, false)) :
    c (false, i, false) ≠ c (false, i, true) ∧
    c (true, i, false) ≠ c (true, i, true) ∧
    ∀ a b : Bool, c (external w (a, i, b)) = c (a, i, b) := by
  have h₀ := qC hw hc (false, i, false)
  have h₁ := qC hw hc (false, i, true)
  have h₂ := qC hw hc (true, i, false)
  have h₃ := qC hw hc (true, i, true)
  obtain ⟨ha, hb, h₀', h₁', h₂', h₃'⟩ :=
    Gd _ _ _ _ _ _ _ _ h₀ h₁ h₂ h₃ (D9 hw hc i hl)
  exact ⟨ha, hb, by intro a b; cases a <;> cases b <;> assumption⟩

private def z7 {n : ℕ} (w : kM n) (paint : v9 n → Bool) (b : Bool)
    (i j : Fin n) : Prop :=
  ∃ p : v9 n, p.1 = i ∧ (w p).1 = j ∧ paint p = b

private def contracted {n : ℕ} (w : kM n) (paint : v9 n → Bool) (b : Bool) :
    SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (z7 w paint b i j ∨ z7 w paint b j i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Each color has one incoming and one outgoing arc per vertex. Weak

connectivity of such a spanning directed graph says it is a Hamiltonian cycle. -/

private def Decomposes {n : ℕ} (w : kM n) : Prop :=
  ∃ paint : v9 n → Bool,
    (∀ i, paint (i, false) ≠ paint (i, true)) ∧
    (∀ i, paint (w.symm (i, false)) ≠ paint (w.symm (i, true))) ∧
    ∀ b, (contracted w paint b).Preconnected

private def qE {n : ℕ} (w : kM n) (paint : v9 n → Bool)
    (x : Vertices n) : Bool :=
  if x.1 then paint (w.symm x.2) else paint x.2

private lemma vF {n : ℕ} (w : kM n) (paint : v9 n → Bool) (x : Vertices n) :
    qE w paint (external w x) = qE w paint x := by
  rcases x with ⟨a, p⟩
  cases a <;> simp [qE, external]

private lemma AQ {n : ℕ} {w : kM n} {c : Vertices n → Bool}
    (hsep : ∀ (a : Bool) (i : Fin n), c (a, i, false) ≠ c (a, i, true))
    (x y : Vertices n) (hi : x.2.1 = y.2.1) (hc : c x = c y) :
    (monochromatic (expansion w) c).Reachable x y := by
  rcases x with ⟨a, i, b⟩
  rcases y with ⟨a', j, b'⟩
  change i = j at hi
  subst j
  by_cases ha : a = a'
  · subst a'
    have hb : b = b' := by
      cases b <;> cases b' <;> first | rfl | exact False.elim (hsep a i hc) |
        exact False.elim (hsep a i hc.symm)
    subst b'
    exact SimpleGraph.Reachable.rfl
  · apply SimpleGraph.Adj.reachable
    refine ⟨?_, hc⟩
    change (if a = a' then False else _)
    simp [ha]

private lemma oQ (a b k : Bool) (h : a ≠ b) : a = k ∨ b = k := by
  cases a <;> cases b <;> cases k <;> simp_all

private lemma Dj {n : ℕ} {w : kM n} (hd : Decomposes w) :
    ∃ c : Vertices n → Bool, lT (expansion w) c ∧
      (∀ a i, c (a, i, false) ≠ c (a, i, true)) := by
  obtain ⟨paint, hout, hin, hconn⟩ := hd
  let c := qE w paint
  have seps (a : Bool) (i : Fin n) : c (a, i, false) ≠ c (a, i, true) := by
    cases a
    · exact hout i
    · exact hin i
  have hsteps (b : Bool) (i j : Fin n)
      (h : (contracted w paint b).Adj i j) :
      ∃ x y : Vertices n, x.2.1 = i ∧ y.2.1 = j ∧ c x = b ∧ c y = b ∧
        (monochromatic (expansion w) c).Reachable x y := by
    have one (i j : Fin n) (h : z7 w paint b i j) :
        ∃ x y : Vertices n, x.2.1 = i ∧ y.2.1 = j ∧ c x = b ∧ c y = b ∧
          (monochromatic (expansion w) c).Reachable x y := by
      obtain ⟨p, hp, hq, hpaint⟩ := h
      let x : Vertices n := (false, p)
      refine ⟨x, external w x, hp, hq, hpaint, (vF w paint x).trans hpaint, ?_⟩
      exact SimpleGraph.Adj.reachable
        ⟨(adj_iff w _ _).mpr (Or.inr (Or.inr rfl)), (vF w paint x).symm⟩
    rcases h.2 with h | h
    · exact one i j h
    · obtain ⟨y, x, hy, hx, hyb, hxb, hp⟩ := one j i h
      exact ⟨x, y, hx, hy, hxb, hyb, hp.symm⟩
  refine ⟨c, ⟨?_, ?_⟩, seps⟩
  · intro x
    have hdiff : c (internal x false) ≠ c (internal x true) := seps _ _
    have choose (d : Bool) (hd : c x = c (internal x d))
        (ho : c x ≠ c (internal x (!d))) :
        ∃! y, (expansion w).Adj x y ∧ c x ≠ c y := by
      refine ⟨internal x (!d), ⟨?_, ho⟩, ?_⟩
      · apply (adj_iff w _ _).mpr
        cases d <;> simp
      · rintro y ⟨hy, hc⟩
        rcases (adj_iff w _ _).mp hy with rfl | rfl | rfl
        · cases d <;> first | rfl | exact False.elim (hc hd)
        · cases d <;> first | rfl | exact False.elim (hc hd)
        · exact False.elim (hc (vF w paint x).symm)
    rcases oQ _ _ (c x) hdiff with h | h
    · exact choose false h.symm (h ▸ hdiff)
    · exact choose true h.symm (h ▸ hdiff.symm)
  · intro x y hxy
    have lift (b : Bool) (i j : Fin n)
        (h : (contracted w paint b).Reachable i j) :
        ∀ u v : Vertices n, u.2.1 = i → v.2.1 = j → c u = b → c v = b →
          (monochromatic (expansion w) c).Reachable u v := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl =>
          intro u v hu hv hub hvb
          exact AQ seps u v (hu.trans hv.symm) (hub.trans hvb.symm)
      | tail _ hadj ih =>
          intro u v hu hv hub hvb
          obtain ⟨s, t, hs, ht, hsb, htb, hst⟩ := hsteps b _ _ hadj
          exact (ih u s hu hs hub hsb).trans
            (hst.trans (AQ seps t v (ht.trans hv.symm) (htb.trans hvb.symm)))
    exact lift (c x) _ _ (hconn (c x) _ _) x y rfl rfl rfl hxy.symm

private lemma Jx {n : ℕ} {w : kM n} (hw : Loopless w) {c : Vertices n → Bool}
    (hc : lT (expansion w) c)
    (hl : ∀ i, ∃ y : Vertices n, y.2.1 ≠ i ∧ c y = c (false, i, false)) :
    Decomposes w := by
  let paint : v9 n → Bool := fun p => c (false, p)
  have sep (i : Fin n) := Io hw hc i (hl i)
  have extcol (x : Vertices n) : c (external w x) = c x := by
    rcases x with ⟨a, i, b⟩
    exact (sep i).2.2 a b
  have pc (x : Vertices n) : qE w paint x = c x := by
    rcases x with ⟨a, p⟩
    cases a
    · rfl
    · exact extcol (true, p)
  have project (b : Bool) (x y : Vertices n) (hx : c x = b)
      (h : (monochromatic (expansion w) c).Adj x y) :
      (contracted w paint b).Reachable x.2.1 y.2.1 := by
    change (expansion w).Adj x y ∧ c x = c y at h
    rcases (adj_iff w _ _).mp h.1 with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Reachable.rfl
    · apply SimpleGraph.Adj.reachable
      refine ⟨(lQ hw x).symm, ?_⟩
      rcases x with ⟨a, p⟩
      cases a
      · exact Or.inl ⟨p, rfl, rfl, hx⟩
      · exact Or.inr ⟨w.symm p, rfl, by simp,
          (extcol (true, p)).trans hx⟩
  refine ⟨paint, fun i => (sep i).1, ?_, ?_⟩
  · intro i
    change qE w paint (true, i, false) ≠ qE w paint (true, i, true)
    rw [pc, pc]
    exact (sep i).2.1
  · intro b i j
    have somePort (i : Fin n) : ∃ d : Bool, c (false, i, d) = b := by
      rcases oQ _ _ b (sep i).1 with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨d, hd⟩ := somePort i
    obtain ⟨e, he⟩ := somePort j
    have lift (x y : Vertices n) (h : (monochromatic (expansion w) c).Reachable x y) :
        c x = b → (contracted w paint b).Reachable x.2.1 y.2.1 := by
      rw [SimpleGraph.reachable_iff_reflTransGen] at h
      induction h with
      | refl => exact fun _ => SimpleGraph.Reachable.rfl
      | tail hxy hyz ih =>
          intro hx
          have hcol : ∀ u v, Relation.ReflTransGen (monochromatic (expansion w) c).Adj u v →
              c u = c v := by
            intro u v h
            induction h with
            | refl => rfl
            | tail _ hstep ih => exact ih.trans hstep.2
          exact (ih hx).trans (project b _ _ ((hcol _ _ hxy).symm.trans hx) hyz)
    exact lift (false, i, d) (false, j, e) (hc.reachable _ _ (hd.trans he.symm)) hd

private def F3 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ m : ℕ, 3 ≤ m ∧ ∃ e : Fin 2 × Fin m ≃ V,
    ∀ b i j, G.Adj (e (b, i)) (e (b, j)) ↔ (SimpleGraph.cycleGraph m).Adj i j

private lemma tO {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    ((SimpleGraph.cycleGraph m).neighborSet i).ncard = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [SimpleGraph.cycleGraph_neighborSet]
  apply Set.ncard_pair
  intro he
  have h := SimpleGraph.cycleGraph_degree_three_le (v := i)
  rw [SimpleGraph.degree, SimpleGraph.cycleGraph_neighborFinset, he] at h
  simp at h

private lemma Jy {V : Type*} [Finite V] {G : SimpleGraph V}
    (hcub : ∀ x, (G.neighborSet x).ncard = 3)
    {m : ℕ} (hm : 3 ≤ m) (e : Fin 2 × Fin m ≃ V)
    (he : ∀ b i j, G.Adj (e (b, i)) (e (b, j)) ↔ (SimpleGraph.cycleGraph m).Adj i j) :
    lT G (fun x => finTwoEquiv (e.symm x).1) := by
  let c : V → Bool := fun x => finTwoEquiv (e.symm x).1
  have col (b : Fin 2) (i : Fin m) : c (e (b, i)) = finTwoEquiv b := by simp [c]
  refine ⟨?_, ?_⟩
  · intro x
    obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective x
    let keep : Set V := {y | G.Adj (e (b, i)) y ∧ c (e (b, i)) = c y}
    have kept : keep = (fun j => e (b, j)) '' (SimpleGraph.cycleGraph m).neighborSet i := by
      ext y
      obtain ⟨⟨d, j⟩, rfl⟩ := e.surjective y
      simp [keep, col, Prod.mk.injEq]
      rintro rfl
      exact he _ _ _
    have hk : keep.ncard = 2 := by
      rw [kept, Set.ncard_image_of_injective _ (fun _ _ h => (Prod.mk.inj (e.injective h)).2)]
      exact tO hm i
    have hsub : keep ⊆ G.neighborSet (e (b, i)) := fun _ h => h.1
    have hd := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
    rw [hk, hcub] at hd
    have hcard : (G.neighborSet (e (b, i)) \ keep).ncard = 1 := by omega
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hcard
    refine ⟨z, ?_, ?_⟩
    · have hz' : z ∈ G.neighborSet (e (b, i)) \ keep := hz.symm ▸ Set.mem_singleton z
      exact ⟨hz'.1, fun h => hz'.2 ⟨hz'.1, h⟩⟩
    · intro y hy
      have hy' : y ∈ G.neighborSet (e (b, i)) \ keep := ⟨hy.1, fun h => hy.2 h.2⟩
      rw [hz] at hy'
      exact Set.mem_singleton_iff.mp hy'
  · intro x y hxy
    obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective x
    obtain ⟨⟨d, j⟩, rfl⟩ := e.surjective y
    have bd := finTwoEquiv.injective ((col b i).symm.trans (hxy.trans (col d j)))
    subst d
    let f : SimpleGraph.cycleGraph m →g monochromatic G c :=
      ⟨fun k => e (b, k), fun {i j} h => ⟨(he b i j).mpr h, (col b i).trans (col b j).symm⟩⟩
    exact (SimpleGraph.cycleGraph_preconnected i j).map f

private lemma BT {n m : ℕ} (hn : 3 ≤ n)
    (e : Fin 2 × Fin m ≃ Vertices n)
    (i : Fin n) :
    ∃ y : Vertices n, y.2.1 ≠ i ∧
      finTwoEquiv (e.symm y).1 = finTwoEquiv (e.symm (false, i, false)).1 := by
  classical
  have hcard := Fintype.card_congr e
  simp at hcard
  have hm : 4 < m := by omega
  by_contra! h
  let b : Fin 2 := (e.symm (false, i, false)).1
  have hi (k : Fin m) : (e (b, k)).2.1 = i := by
    by_contra hne
    exact h _ hne (by simp [b])
  let f : Fin m → Bool × Bool := fun k => ((e (b, k)).1, (e (b, k)).2.2)
  have hf : Function.Injective f := by
    intro k l hkl
    have hh := Prod.mk.inj hkl
    have he : e (b, k) = e (b, l) :=
      Prod.ext hh.1 (Prod.ext ((hi k).trans (hi l).symm) hh.2)
    exact (Prod.mk.inj (e.injective he)).2
  have hle := Fintype.card_le_of_injective f hf
  simp at hle
  omega

private lemma BU {V : Type*} [Finite V] {G : SimpleGraph V}
    {c : V → Bool} (hc : lT G c) (hcub : ∀ x, (G.neighborSet x).ncard = 3)
    (b : Bool) (x : {v // c v = b}) :
    ((G.induce {v | c v = b}).neighborSet x).ncard = 2 := by
  let s : Set V := {y | G.Adj x.1 y ∧ c x.1 ≠ c y}
  obtain ⟨y, hy, hu⟩ := hc.outside x.1
  have hs : s = {y} := by
    ext z
    exact ⟨hu z, fun hz => (Set.mem_singleton_iff.mp hz).symm ▸ hy⟩
  have hsub : s ⊆ G.neighborSet x.1 := fun _ h => h.1
  have hd := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)
  have hsCard : s.ncard = 1 := by rw [hs, Set.ncard_singleton]
  rw [hsCard, hcub] at hd
  have heq : Subtype.val '' ((G.induce {v | c v = b}).neighborSet x) =
      G.neighborSet x.1 \ s := by
    ext z
    change (∃ u ∈ (G.induce {v | c v = b}).neighborSet x, u.1 = z) ↔
      G.Adj x.1 z ∧ ¬ (G.Adj x.1 z ∧ c x.1 ≠ c z)
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu, fun h => h.2 (x.2.trans u.2.symm)⟩
    · rintro ⟨ha, hn⟩
      have hc' : c x.1 = c z := by
        by_contra h
        exact hn ⟨ha, h⟩
      exact ⟨⟨z, hc'.symm.trans x.2⟩, ha, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, heq]
  omega

private lemma BW {V : Type*} {G : SimpleGraph V} {c : V → Bool}
    (hc : lT G c) (b : Bool) :
    (G.induce {v | c v = b}).Preconnected := by
  have lift (u v : V) (h : (monochromatic G c).Reachable u v) :
      ∀ hu : c u = b, ∀ hv : c v = b,
        (G.induce {v | c v = b}).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact fun _ _ => SimpleGraph.Reachable.rfl
    | tail _ hstep ih =>
        intro hu hv
        exact (ih hu (hstep.2.trans hv)).trans (SimpleGraph.Adj.reachable hstep.1)
  intro u v
  exact lift _ _ (hc.reachable _ _ (u.2.trans v.2.symm)) u.2 v.2

/-- Admit an isomorphism with the standard cycle, using the cycle through a whole

connected component of a finite 2-regular graph. -/

private lemma E4 {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hc : G.Preconnected) (hd : ∀ v, (G.neighborSet v).ncard = 2) :
    ∃ m : ℕ, 3 ≤ m ∧ Fintype.card V = m ∧ Nonempty (SimpleGraph.cycleGraph m ≃g G) := by
  classical
  let : DecidableRel G.Adj := Classical.decRel _
  let x : V := Classical.choice inferInstance
  have hcyc : G.IsCycles := fun {v} _ => hd v
  let C := G.connectedComponentMk x
  have hx : x ∈ C.supp := (C.mem_supp_iff x).mpr rfl
  have hn : (G.neighborSet x).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [hd]; decide)
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp hx hn
  have hs : ∀ v, v ∈ p.support := by
    intro v
    rw [← p.mem_verts_toSubgraph, hverts, C.mem_supp_iff]
    exact Quot.sound (hc v x)
  have htail : ∀ v, v ∈ p.support.tail := by
    intro v
    have ht := hs v
    rw [← SimpleGraph.Walk.cons_support_tail hp.not_nil] at ht
    rw [← p.support_tail_of_not_nil hp.not_nil]
    rcases List.mem_cons.mp ht with rfl | ht
    · exact p.tail.end_mem_support
    · exact ht
  have hlen : Fintype.card V = p.length := by
    have heq : p.support.tail.toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using htail)
    have hcard := congrArg Finset.card heq
    rw [List.toFinset_card_of_nodup hp.support_nodup, List.length_tail,
      SimpleGraph.Walk.length_support] at hcard
    simp at hcard
    exact hcard.symm
  have emb := (SimpleGraph.cycleGraph_isContained_iff hp.three_le_length).mpr ⟨x, p, hp, rfl⟩
  obtain ⟨f⟩ := emb
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨f.injective, by simpa using hlen.symm⟩)
  have he (a b : Fin p.length) : G.Adj (e a) (e b) ↔ (SimpleGraph.cycleGraph p.length).Adj a b := by
    have hsub : e '' (SimpleGraph.cycleGraph p.length).neighborSet a ⊆ G.neighborSet (e a) := by
      rintro _ ⟨j, hj, rfl⟩
      exact f.toHom.map_adj hj
    have heq : e '' (SimpleGraph.cycleGraph p.length).neighborSet a = G.neighborSet (e a) := by
      apply Set.eq_of_subset_of_ncard_le hsub
      rw [Set.ncard_image_of_injective _ e.injective, tO hp.three_le_length, hd]
    constructor
    · intro h
      have hb : e b ∈ G.neighborSet (e a) := h
      rw [← heq] at hb
      obtain ⟨j, hj, hjb⟩ := hb
      exact (e.injective hjb) ▸ hj
    · exact fun h => f.toHom.map_adj h
  exact ⟨p.length, hp.three_le_length, hlen, ⟨⟨e, he _ _⟩⟩⟩

private noncomputable def fiberEquiv {n : ℕ} {c : Vertices n → Bool}
    (hs : ∀ a i, c (a, i, false) ≠ c (a, i, true)) (b : Bool) :
    {x // c x = b} ≃ Bool × Fin n :=
  Equiv.ofBijective (fun x => (x.1.1, x.1.2.1)) (by
    constructor
    · rintro ⟨⟨a, i, d⟩, hd⟩ ⟨⟨a', i', d'⟩, hd'⟩ h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have he : d = d' := by
        cases d <;> cases d' <;> first | rfl |
          exact False.elim (hs a i (hd.trans hd'.symm)) |
          exact False.elim (hs a i (hd'.trans hd.symm))
      subst d'
      rfl
    · rintro ⟨a, i⟩
      rcases oQ _ _ b (hs a i) with h | h
      · exact ⟨⟨(a, i, false), h⟩, rfl⟩
      · exact ⟨⟨(a, i, true), h⟩, rfl⟩)

private lemma Bl {n : ℕ} {w : kM n} (hn : 3 ≤ n) (hw : Loopless w)
    (hd : Decomposes w) : F3 (expansion w) := by
  classical
  obtain ⟨c, hc, hs⟩ := Dj hd
  have label (b : Fin 2) : Nonempty (SimpleGraph.cycleGraph (2 * n) ≃g
      (expansion w).induce {x | c x = finTwoEquiv b}) := by
    let e : (↑({x | c x = finTwoEquiv b} : Set (Vertices n))) ≃ Bool × Fin n :=
      fiberEquiv hs (finTwoEquiv b)
    let : Nonempty (↑({x | c x = finTwoEquiv b} : Set (Vertices n))) :=
      ⟨e.symm (false, ⟨0, by omega⟩)⟩
    have hcard : Fintype.card (↑({x | c x = finTwoEquiv b} : Set (Vertices n))) = 2 * n := by
      simpa only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] using Fintype.card_congr e
    obtain ⟨m, _, hm, hiso⟩ := E4 (BW hc (finTwoEquiv b))
      (BU hc (cubic hw) (finTwoEquiv b))
    have hm' := hcard.symm.trans hm
    rw [hm']
    exact hiso
  let f (b : Fin 2) := Classical.choice (label b)
  let g : Fin 2 × Fin (2 * n) → Vertices n := fun bi => (f bi.1 bi.2).1
  have col (b : Fin 2) (i : Fin (2 * n)) : c (g (b, i)) = finTwoEquiv b := (f b i).2
  have hg : Function.Bijective g := by
    constructor
    · rintro ⟨a, i⟩ ⟨b, j⟩ h
      have hab : a = b := finTwoEquiv.injective ((col a i).symm.trans
        ((congrArg c h).trans (col b j)))
      subst b
      have hij : i = j := (f a).injective (Subtype.ext h)
      exact Prod.ext rfl hij
    · intro x
      let b := finTwoEquiv.symm (c x)
      have hx : c x = finTwoEquiv b := by simp [b]
      obtain ⟨i, hi⟩ := (f b).surjective ⟨x, hx⟩
      exact ⟨(b, i), congrArg Subtype.val hi⟩
  refine ⟨2 * n, by omega, Equiv.ofBijective g hg, ?_⟩
  intro b i j
  exact (f b).map_rel_iff

private lemma Bm {n : ℕ} {w : kM n} (hn : 3 ≤ n) (hd : Decomposes w) :
    (expansion w).Connected := by
  obtain ⟨c, hc, _⟩ := Dj hd
  refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨(false, ⟨0, by omega⟩, false)⟩⟩
  intro x y
  have hle : monochromatic (expansion w) c ≤ expansion w := fun _ _ h => h.1
  by_cases hxy : c x = c y
  · exact (hc.reachable x y hxy).mono hle
  · obtain ⟨z, ⟨hxz, hz⟩, _⟩ := hc.outside x
    have he : c z = c y := by
      rcases oQ _ _ (c y) hz with h | h
      · exact False.elim (hxy h)
      · exact h
    exact hxz.reachable.trans ((hc.reachable z y he).mono hle)

private lemma AS {n : ℕ} {w : kM n} (hn : 3 ≤ n) (hw : Loopless w) :
    F3 (expansion w) ↔ Decomposes w := by
  constructor
  · rintro ⟨m, hm, e, he⟩
    exact Jx hw (Jy (cubic hw) hm e he) (BT hn e)
  · exact Bl hn hw

open OMA.S_mo_156324

private lemma Gh {A B : Type*} (row : A → List B) (xs : List A) (n : ℕ)
    (h : ∀ x, (row x).length = n) : (xs.flatMap row).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [h, ih, Nat.add_mul, Nat.add_comm]

private lemma AY {n : ℕ} (G : SimpleGraph (Fin n)) :
    (encodeGraph G).length = n * n := by
  classical
  unfold encodeGraph
  rw [Gh _ _ n (by simp), List.length_finRange]

private lemma JR {A B : Type*} (f g : A → List B) (xs : List A)
    (hlen : ∀ x, (f x).length = (g x).length)
    (h : xs.flatMap f = xs.flatMap g) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have hh := List.append_inj h (hlen a)
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hh.1
      · exact ih hh.2 _ hx

private lemma encode_injective {n : ℕ} {G H : SimpleGraph (Fin n)}
    (h : encodeGraph G = encodeGraph H) : G = H := by
  classical
  unfold encodeGraph at h
  have rows := JR _ _ _ (fun _ => by simp) h
  ext i j
  have hrow := rows i (List.mem_finRange i)
  have hbit := List.map_inj_left.mp hrow j (List.mem_finRange j)
  exact decide_eq_decide.mp hbit

private def j9 (n : ℕ) : Vertices n ≃ Fin (4 * n) :=
  ((finTwoEquiv.symm.prodCongr ((Equiv.refl (Fin n)).prodCongr finTwoEquiv.symm)).trans
    ((Equiv.refl (Fin 2)).prodCongr finProdFinEquiv)).trans
      (finProdFinEquiv.trans (finCongr (by omega)))

private noncomputable def kq {n : ℕ} (w : kM n) : SimpleGraph (Fin (4 * n)) :=
  (expansion w).map (j9 n)

private lemma s9 {n : ℕ} {w : kM n} (hn : 3 ≤ n) (hw : Loopless w) :
    Recognition (encodeGraph (kq w)) ↔ Decomposes w := by
  let e := SimpleGraph.Iso.map (j9 n) (expansion w)
  constructor
  · rintro ⟨k, G, hcode, _, _, m, hm, f, hf⟩
    have hlen := congrArg List.length hcode
    simp only [AY] at hlen
    have hk : k = 4 * n := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact (ne_of_lt (Nat.mul_self_lt_mul_self h)) hlen
      · exact (ne_of_gt (Nat.mul_self_lt_mul_self h)) hlen
    subst k
    have hg := encode_injective hcode
    subst G
    apply (AS hn hw).mp
    exact ⟨m, hm, f.trans e.symm.toEquiv,
      fun b i j => e.symm.map_rel_iff.trans (hf b i j)⟩
  · intro hd
    obtain ⟨m, hm, f, hf⟩ := (AS hn hw).mpr hd
    refine ⟨4 * n, kq w, rfl, e.connected_iff.mp (Bm hn hd),
      ?_, m, hm, f.trans e.toEquiv, fun b i j => e.map_rel_iff.trans (hf b i j)⟩
    intro v
    have he : e '' (expansion w).neighborSet (e.symm v) =
        (kq w).neighborSet v := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        have h : (kq w).Adj (e (e.symm v)) (e y) := e.map_rel_iff.mpr hy
        simpa using h
      · intro h
        refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        exact e.symm.map_rel_iff.mpr h
    rw [← he, Set.ncard_image_of_injective _ e.injective]
    exact cubic hw _

private lemma Bn : ¬ Recognition [] := by
  rintro ⟨n, G, hcode, _, _, m, hm, e, _⟩
  have hc := congrArg List.length hcode
  have he := Fintype.card_congr e
  simp [AY] at hc
  simp at he
  omega

/-- A permutation matrix on the ports. The two ports at a vertex are ordered

false then true, and vertices are in their natural order. -/

private noncomputable def iJ {n : ℕ} (w : kM n) : List Bool :=
  let ports : List (v9 n) := (List.finRange n).flatMap (fun i => [(i, false), (i, true)])
  ports.flatMap fun p => ports.map fun q => decide (w p = q)

private def tP : List Bool → Prop := fun x =>
  ∃ n : ℕ, 3 ≤ n ∧ ∃ w : kM n, Loopless w ∧ iJ w = x ∧ Decomposes w

/-- A certificate lists the vertices in each cycle in cyclic order. -/
def H1 : Prop := InNP Recognition

/-- The port-table form of Bang-Jensen and Yeo's two directed Hamiltonian

cycles problem. Theorem 2.1 of their paper proves the usual complexity claim. -/

def H2 : Prop := NPHard tP

/-- Build the expansion's adjacency matrix from a valid wire table.

Malformed inputs, orders below three, and looped wires map to the empty word. -/

def H3 : Prop :=
  ∃ f : List Bool → List Bool, PolyTime id id f ∧
    (∀ (n : ℕ) (w : kM n), 3 ≤ n → Loopless w →
      f (iJ w) = encodeGraph (kq w)) ∧
    (∀ x, (¬ ∃ n : ℕ, 3 ≤ n ∧ ∃ w : kM n, Loopless w ∧ iJ w = x) →
      f x = [])

def H4 : Prop :=
  ∀ f g : List Bool → List Bool, PolyTime id id f → PolyTime id id g →
    PolyTime id id (g ∘ f)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_156324.main := by
  intro hnp hhard ⟨g, hg, hgood, hbad⟩ hcomp
  refine ⟨hnp, ?_⟩
  intro P hP
  obtain ⟨f, hf, hred⟩ := hhard P hP
  refine ⟨g ∘ f, hcomp f g hf hg, ?_⟩
  intro x
  rw [hred]
  change tP (f x) ↔ Recognition (g (f x))
  constructor
  · rintro ⟨n, hn, w, hw, he, h⟩
    rw [← he, hgood n w hn hw]
    exact (s9 hn hw).mpr h
  · intro h
    by_cases hv : ∃ n : ℕ, 3 ≤ n ∧ ∃ w : kM n, Loopless w ∧ iJ w = f x
    · obtain ⟨n, hn, w, hw, he⟩ := hv
      refine ⟨n, hn, w, hw, he, (s9 hn hw).mp ?_⟩
      have hgCode := hgood n w hn hw
      rw [he] at hgCode
      rwa [hgCode] at h
    · exact False.elim (Bn (hbad (f x) hv ▸ h))

end R

section N4

section

namespace Polynomial

theorem mJ (p : Polynomial ℕ) : Monotone (fun n : ℕ ↦ p.eval n) := by
  induction p using Polynomial.induction_on' with
  | add r s hr hs =>
    intro a b hab; simp only [Polynomial.eval_add]; exact Nat.add_le_add (hr hab) (hs hab)
  | monomial k c =>
    intro a b hab; simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

end Polynomial

namespace Turing

open Computability StateTransition

lemma bT {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
    {c₁ c₂ : TM2.Cfg Γ Λ σ} (hl : c₁.l = c₂.l) (hv : c₁.var = c₂.var)
    (hs : ∀ k, c₁.stk k = c₂.stk k) : c₁ = c₂ := by
  cases c₁; cases c₂; simp only [TM2.Cfg.mk.injEq] at *; exact ⟨hl, hv, funext hs⟩

lemma q7 {σ : Type*} (f : σ → Option σ) (n : ℕ) :
    (flip bind f)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma kd {σ : Type*} (f : σ → Option σ) (n : ℕ) {c c' : σ}
    (h : f c = some c') : (flip bind f)^[n + 1] (some c) = (flip bind f)^[n] (some c') := by
  rw [Function.iterate_succ_apply]; change (flip bind f)^[n] (f c) = _; rw [h]

lemma aW {σ : Type*} {f : σ → Option σ} {c c' : σ} {d : Option σ}
    {m : ℕ} (hstep : f c = some c') (h : ∃ s ≤ m, (flip bind f)^[s] (some c') = d) :
    ∃ s ≤ m + 1, (flip bind f)^[s] (some c) = d := by
  rcases h with ⟨s, hs, hev⟩
  exact ⟨s + 1, Nat.add_le_add_right hs 1, by rw [kd f s hstep, hev]⟩

lemma bR {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ}
    {m₁ m₂ : ℕ} (h₁ : ∃ s ≤ m₁, (flip bind f)^[s] (some a) = some b)
    (h₂ : ∃ s ≤ m₂, (flip bind f)^[s] (some b) = c) :
    ∃ s ≤ m₁ + m₂, (flip bind f)^[s] (some a) = c := by
  rcases h₁ with ⟨s₁, hs₁, hev₁⟩; rcases h₂ with ⟨s₂, hs₂, hev₂⟩
  exact ⟨s₂ + s₁, by omega, by rw [Function.iterate_add_apply, hev₁, hev₂]⟩

noncomputable def f7 {K : Type} [DecidableEq K] [Fintype K]
    (k₀ k₁ : K) (Γ : K → Type) [Fintype (Γ k₀)] (Λ : Type) [Fintype Λ] (main : Λ)
    (σ : Type) [Fintype σ] (v₀ : σ) (m : Λ → TM2.Stmt Γ Λ σ)
    (L : List (Γ k₀)) (L' : List (Γ k₁)) (t : ℕ) (c₀ c₁ : TM2.Cfg Γ Λ σ)
    (hc₀ : c₀.l = some main ∧ c₀.var = v₀ ∧ c₀.stk k₀ = L ∧ ∀ k, k ≠ k₀ → c₀.stk k = [])
    (hc₁ : c₁.l = none ∧ c₁.var = v₀ ∧ c₁.stk k₁ = L' ∧ ∀ k, k ≠ k₁ → c₁.stk k = [])
    (h : ∃ s ≤ t, (flip bind (TM2.step m))^[s] (some c₀) = some c₁) :
    TM2OutputsInTime
      { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
        σ := σ, initialState := v₀, m := m } L (some L') t := by
  let tm : FinTM2 :=
    { K := K, k₀ := k₀, k₁ := k₁, Γ := Γ, Λ := Λ, main := main,
      σ := σ, initialState := v₀, m := m }
  have hinit : initList tm L = c₀ := bT hc₀.1.symm hc₀.2.1.symm fun k ↦ by
    change dite (k = k₀) _ _ = c₀.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₀.2.2.1.symm); exact (hc₀.2.2.2 k hk).symm ]
  have hhalt : haltList tm L' = c₁ := bT hc₁.1.symm hc₁.2.1.symm fun k ↦ by
    change dite (k = k₁) _ _ = c₁.stk k
    split_ifs with hk <;> [ (cases hk; exact hc₁.2.2.1.symm); exact (hc₁.2.2.2 k hk).symm ]
  refine ⟨⟨Classical.choose h, ?_⟩, (Classical.choose_spec h).1⟩
  change (flip bind (TM2.step m))^[Classical.choose h] (some (initList tm L)) =
    some (haltList tm L')
  rw [hinit, hhalt]; exact (Classical.choose_spec h).2

namespace TM2.Stmt

def g5 {K : Type*} {Γ : K → Type*} {Λ σ : Type*} : Stmt Γ Λ σ → ℕ
  | .push _ _ q => q.g5 + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => q.g5
  | .branch _ q₁ q₂ => max q₁.g5 q₂.g5
  | .goto _ | .halt => 0

@[simp]
lemma E5 {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) (f : σ → Γ k)
    (q : Stmt Γ Λ σ) : (Stmt.push k f q).g5 = q.g5 + 1 := by rfl

@[simp]
lemma E9 {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.peek k f q).g5 = q.g5 := by rfl

@[simp]
lemma Gk {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K)
    (f : σ → Option (Γ k) → σ) (q : Stmt Γ Λ σ) :
    (Stmt.pop k f q).g5 = q.g5 := by rfl

@[simp]
lemma Fd {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (a : σ → σ) (q : Stmt Γ Λ σ) :
    (Stmt.load a q).g5 = q.g5 := by rfl

@[simp]
lemma Dv {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (c : σ → Bool)
    (q₁ q₂ : Stmt Γ Λ σ) :
    (Stmt.branch c q₁ q₂).g5 = max q₁.g5 q₂.g5 := by rfl

theorem zL {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (s : Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K) :
    ((TM2.stepAux s v S).stk k).length ≤ (S k).length + s.g5 := by
  induction s generalizing v S with
  | push k' f q ih =>
    simp only [TM2.stepAux, E5]
    have h := ih v (Function.update S k' (f v :: S k'))
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_cons] at h; omega
    · simp only [Function.update_of_ne hk] at h; omega
  | peek k' f q ih => simpa only [TM2.stepAux, E9] using ih (f v (S k').head?) S
  | pop k' f q ih =>
    simp only [TM2.stepAux, Gk]
    have h := ih (f v (S k').head?) (Function.update S k' (S k').tail)
    by_cases hk : k = k'
    · subst hk; simp only [Function.update_self, List.length_tail] at h; omega
    · simpa only [Function.update_of_ne hk] using h
  | load a q ih => simpa only [TM2.stepAux, Fd] using ih (a v) S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, Dv]; cases c v
    · exact (ih₂ v S).trans (Nat.add_le_add_left (le_max_right _ _) _)
    · exact (ih₁ v S).trans (Nat.add_le_add_left (le_max_left _ _) _)
  | goto _ | halt => simp [TM2.stepAux]

end TM2.Stmt

namespace FinTM2

def nZ (tm : FinTM2) : ℕ :=
  let _ := tm.ΛFin; Finset.univ.sup fun l ↦ (tm.m l).g5

theorem wP (tm : FinTM2) (l : tm.Λ) :
    (tm.m l).g5 ≤ tm.nZ := by
  let _ := tm.ΛFin; exact Finset.le_sup (f := fun l' ↦ (tm.m l').g5) (Finset.mem_univ l)

theorem BX (tm : FinTM2) {c c' : tm.Cfg} (h : tm.step c = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + tm.nZ := by
  rcases c with ⟨_ | l, v, S⟩
  · simp [FinTM2.step, TM2.step] at h
  · rw [← Option.some.inj h]
    exact (TM2.Stmt.zL (tm.m l) v S k).trans
      (Nat.add_le_add_left (tm.wP l) _)

theorem wQ (tm : FinTM2) (t : ℕ) {c c' : tm.Cfg}
    (h : (flip bind tm.step)^[t] (some c) = some c') (k : tm.K) :
    ((c' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length ≤
      ((c : TM2.Cfg tm.Γ tm.Λ tm.σ).stk k).length + t * tm.nZ := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj h; simp
  | succ t ih =>
    rcases hstep : tm.step c with _ | c₁
    · rw [Function.iterate_succ_apply] at h
      change (flip bind tm.step)^[t] (tm.step c) = some c' at h
      rw [hstep, q7] at h; cases h
    · rw [kd tm.step t hstep] at h
      have h₁ := tm.BX hstep k
      have h₂ := ih h
      rw [Nat.succ_mul]; omega

end FinTM2

lemma zo (tm : FinTM2) (L : List (tm.Γ tm.k₀)) (k : tm.K) :
    ((initList tm L).stk k).length ≤ L.length := by
  simp only [initList]; split_ifs with h <;> [ (subst h; exact le_rfl); simp ]

theorem TM2OutputsInTime.length_le {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : List (tm.Γ tm.k₁)} {m : ℕ} (h : TM2OutputsInTime tm L (some L') m) :
    L'.length ≤ L.length + m * tm.nZ := by
  have hiter := tm.wQ h.steps h.evals_in_steps tm.k₁
  have hk₁ : ((haltList tm L' : TM2.Cfg tm.Γ tm.Λ tm.σ).stk tm.k₁) = L' := by simp [haltList]
  rw [hk₁] at hiter
  exact hiter.trans (Nat.add_le_add (zo tm L tm.k₁)
    (Nat.mul_le_mul_right _ h.steps_le_m))

def TM2OutputsInTime.mono {tm : FinTM2} {L : List (tm.Γ tm.k₀)}
    {L' : Option (List (tm.Γ tm.k₁))} {m₁ m₂ : ℕ}
    (h : TM2OutputsInTime tm L L' m₁) (hm : m₁ ≤ m₂) : TM2OutputsInTime tm L L' m₂ where
  toEvalsTo := h.toEvalsTo
  steps_le_m := h.steps_le_m.trans hm

noncomputable def TM2ComputableInPolyTime.kS {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) : Polynomial ℕ :=
  Polynomial.X + Polynomial.C h.tm.nZ * h.time

@[simp]
lemma TM2ComputableInPolyTime.z8 {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (n : ℕ) :
    h.kS.eval n = n + h.tm.nZ * h.time.eval n := by simp [kS]

theorem TM2ComputableInPolyTime.o9 {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) (a : α) :
    (eb (f a)).length ≤ h.kS.eval (ea a).length := by
  have hout := (h.outputsFun a).length_le
  simp only [List.length_map] at hout
  rw [z8, mul_comm]; exact hout

end Turing

namespace Computability

open Turing

def aR {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    List (αΓ ⊕ βΓ) :=
  (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr

lemma wD {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ) (p : α × β) :
    aR ea eb p = (ea p.1).map Sum.inl ++ (eb p.2).map Sum.inr := by rfl

@[simp]
lemma e6 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (a : α) (b : β) :
    aR ea eb (a, b) = (ea a).map Sum.inl ++ (eb b).map Sum.inr := by rfl

@[simp]
lemma lU {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (p : α × β) : (aR ea eb p).length = (ea p.1).length + (eb p.2).length := by
  simp [aR]

@[simp]
lemma BL {α β αΓ βΓ : Type}
    (ea : Encoding α αΓ) (eb : Encoding β βΓ) :
    (encodingProd ea eb).encode = aR ea.encode eb.encode := by rfl

def aD {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → β) : Prop :=
  Nonempty (TM2ComputableInPolyTime ea eb f)

@[simp]
lemma cT {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} :
    aD ea eb f ↔ Nonempty (TM2ComputableInPolyTime ea eb f) := Iff.rfl

theorem aD.kH {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β} (hf : aD ea eb f) :
    ∃ B : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ B.eval (ea a).length :=
  let ⟨h⟩ := hf; ⟨h.kS, h.o9⟩

end Computability

end

end N4

section N5

section

namespace Turing

open Computability StateTransition

noncomputable def dV (α : Type) : Option α := by
  classical exact if h : Nonempty α then some (Classical.choice h) else none

lemma eo {α : Type} (x : α) : (dV α).isSome := by
  classical simp [dV, show Nonempty α from ⟨x⟩]

def oa {K : Type*} {Γ : K → Type*} {Λ σ : Type*} (k : K) :
    List (Γ k) → TM2.Stmt Γ Λ σ → TM2.Stmt Γ Λ σ
  | [], q => q
  | x :: xs, q => .push k (fun _ ↦ x) (oa k xs q)

lemma yQ {K : Type*} [DecidableEq K] {Γ : K → Type*} {Λ σ : Type*}
    (k : K) (L : List (Γ k)) (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ j, List (Γ j)) :
    TM2.stepAux (oa k L q) v S =
      TM2.stepAux q v (Function.update S k (L.reverse ++ S k)) := by
  induction L generalizing S with
  | nil => simp [oa]
  | cons x xs ih =>
    simp only [oa, TM2.stepAux, ih, Function.update_idem, Function.update_self,
      List.reverse_cons, List.append_assoc, List.singleton_append]

abbrev zO (αΓ βΓ : Type) : Bool → Type | false => αΓ | true => βΓ

def wI (αΓ βΓ : Type) (w₀ : List βΓ) :
    Bool → TM2.Stmt (zO αΓ βΓ) Bool Bool
  | false =>
    .pop false (fun _ o ↦ o.isSome)
      (.branch id (.load (fun _ ↦ false) (.goto fun _ ↦ false))
        (.load (fun _ ↦ false) (.goto fun _ ↦ true)))
  | true => oa true (w₀.reverse : List (zO αΓ βΓ true)) .halt

def sw (αΓ βΓ : Type) (l : Option Bool) (u : List αΓ) (v : List βΓ) :
    TM2.Cfg (zO αΓ βΓ) Bool Bool :=
  ⟨l, false, fun | false => u | true => v⟩

noncomputable def kJ {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    TM2ComputableInPolyTime ea eb (fun _ ↦ b₀) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := zO αΓ βΓ, Λ := Bool, main := false,
      σ := Bool, initialState := false, m := wI αΓ βΓ (eb b₀) }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.X + Polynomial.C 2
  outputsFun a := by
    let w₀ := eb b₀
    let L := (ea a).map (Equiv.refl αΓ).invFun
    have hclear : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step (wI αΓ βΓ w₀)))^[s]
          (some (sw αΓ βΓ (some false) u [])) =
          some (sw αΓ βΓ (some true) [] []) := fun u ↦ by
      induction u with
      | nil =>
        refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (bT rfl rfl fun b ↦ by cases b <;> rfl)
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        refine aW ?_ ih
        exact congrArg some (bT rfl rfl fun b ↦ by cases b <;> rfl)
    have hwrite : ∃ s ≤ 1,
        (flip bind (TM2.step (wI αΓ βΓ w₀)))^[s]
          (some (sw αΓ βΓ (some true) [] [])) =
          some (sw αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun)) := by
      refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
      dsimp only [TM2.step, wI, sw]
      rw [yQ, List.reverse_reverse]
      exact congrArg some (bT rfl rfl fun b ↦ by cases b <;> simp [Equiv.refl])
    refine TM2OutputsInTime.mono
      (f7 false true (zO αΓ βΓ) Bool false Bool false
        (wI αΓ βΓ w₀) L (w₀.map (Equiv.refl βΓ).invFun) ((L.length + 1) + 1)
        (sw αΓ βΓ (some false) L [])
        (sw αΓ βΓ none [] (w₀.map (Equiv.refl βΓ).invFun))
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩
        (bR (hclear L) hwrite)) ?_
    simp only [L, List.length_map, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    omega

@[simp]
lemma Eb {α β αΓ βΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    (kJ ea eb b₀).time = Polynomial.X + Polynomial.C 2 := by rfl

def jq {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') :
    TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ → TM2.Stmt Γ' Λ' σ'
  | .push k f q => .push (injK k) (fun s ↦ f (getσ s)) (jq injK injΛ onHalt getσ setσ q)
  | .peek k f q =>
    .peek (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (jq injK injΛ onHalt getσ setσ q)
  | .pop k f q =>
    .pop (injK k) (fun s o ↦ setσ s (f (getσ s) o)) (jq injK injΛ onHalt getσ setσ q)
  | .load a q => .load (fun s ↦ setσ s (a (getσ s))) (jq injK injΛ onHalt getσ setσ q)
  | .branch c q₁ q₂ =>
    .branch (fun s ↦ c (getσ s))
      (jq injK injΛ onHalt getσ setσ q₁) (jq injK injΛ onHalt getσ setσ q₂)
  | .goto l => .goto (fun s ↦ injΛ (l (getσ s)))
  | .halt => match onHalt with | some l => .goto (fun _ ↦ l) | none => .halt

def dN {K K' : Type} {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (mkσ : σ → σ') (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (c : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ) : TM2.Cfg Γ' Λ' σ' :=
  ⟨match c.l with | some l => some (injΛ l) | none => onHalt, mkσ c.var, mkStk c.stk⟩

lemma Dw {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (s : TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (v : σ) (S : ∀ k, List (Γ' (injK k))) :
    TM2.stepAux (jq injK injΛ onHalt getσ setσ s) (mkσ v) (mkStk S) =
      dN injK injΛ onHalt mkσ mkStk (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f q ih => simp only [jq, TM2.stepAux, hget, hgetStk, hupdStk]; exact ih v _
  | peek k f q ih => simp only [jq, TM2.stepAux, hget, hgetStk, hset]; exact ih _ S
  | pop k f q ih => simp only [jq, TM2.stepAux, hget, hgetStk, hset, hupdStk]; exact ih _ _
  | load a q ih => simp only [jq, TM2.stepAux, hget, hset]; exact ih _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [jq, TM2.stepAux, hget]; cases c v <;> [exact ih₂ v S; exact ih₁ v S]
  | goto l => simp [jq, TM2.stepAux, dN, hget]
  | halt => cases onHalt <;> rfl

lemma nF {K K' : Type} [DecidableEq K] [DecidableEq K']
    {Γ' : K' → Type} {Λ Λ' σ σ' : Type}
    (injK : K → K') (injΛ : Λ → Λ') (onHalt : Option Λ')
    (getσ : σ' → σ) (setσ : σ' → σ → σ') (mkσ : σ → σ')
    (hget : ∀ v, getσ (mkσ v) = v) (hset : ∀ v w, setσ (mkσ v) w = mkσ w)
    (mkStk : (∀ k, List (Γ' (injK k))) → ∀ k', List (Γ' k'))
    (hgetStk : ∀ S k, mkStk S (injK k) = S k)
    (hupdStk : ∀ S k u, Function.update (mkStk S) (injK k) u = mkStk (Function.update S k u))
    (M₀ : Λ → TM2.Stmt (fun k ↦ Γ' (injK k)) Λ σ) (M' : Λ' → TM2.Stmt Γ' Λ' σ')
    (hM : ∀ l, M' (injΛ l) = jq injK injΛ onHalt getσ setσ (M₀ l))
    (t : ℕ) {c c' : TM2.Cfg (fun k ↦ Γ' (injK k)) Λ σ}
    (ht : (flip bind (TM2.step M₀))^[t] (some c) = some c') :
    (flip bind (TM2.step M'))^[t] (some (dN injK injΛ onHalt mkσ mkStk c)) =
      some (dN injK injΛ onHalt mkσ mkStk c') := by
  induction t generalizing c with
  | zero => obtain rfl : c = c' := Option.some.inj ht; rfl
  | succ t ih =>
    rcases c with ⟨_ | l, v, S⟩
    · rw [Function.iterate_succ_apply] at ht
      change (flip bind (TM2.step M₀))^[t] none = some c' at ht
      rw [q7] at ht; cases ht
    · have hstep₀ : TM2.step M₀ ⟨some l, v, S⟩ = some (TM2.stepAux (M₀ l) v S) := rfl
      rw [kd _ t hstep₀] at ht
      have hstep : TM2.step M' (dN injK injΛ onHalt mkσ mkStk ⟨some l, v, S⟩) =
          some (dN injK injΛ onHalt mkσ mkStk (TM2.stepAux (M₀ l) v S)) := by
        change some (TM2.stepAux (M' (injΛ l)) (mkσ v) (mkStk S)) = _
        rw [hM l, Dw injK injΛ onHalt getσ setσ mkσ hget hset mkStk hgetStk hupdStk]
      rw [kd _ t hstep]; exact ih ht

def gQ {K' : Type} {Γ' : K' → Type} {Λ' σ' : Type}
    (kSrc kDst : K') (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst)) : TM2.Stmt Γ' Λ' σ' :=
  match dOpt with
  | none => match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt
  | some d =>
    .pop kSrc (fun _ o ↦ setOpt (o.map tr))
      (.branch (fun s ↦ (getOpt s).isSome)
        (.push kDst (fun s ↦ (getOpt s).getD d) (.load (fun _ ↦ v₀) (.goto fun _ ↦ lLoop)))
        (.load (fun _ ↦ v₀) (match onEmpty with | some l => .goto (fun _ ↦ l) | none => .halt)))

lemma c8 {K' : Type} [DecidableEq K'] {Γ' : K' → Type}
    {Λ' σ' : Type} (M : Λ' → TM2.Stmt Γ' Λ' σ')
    (kSrc kDst : K') (hne : kSrc ≠ kDst) (tr : Γ' kSrc → Γ' kDst)
    (getOpt : σ' → Option (Γ' kDst)) (setOpt : Option (Γ' kDst) → σ') (v₀ : σ')
    (hget_some : ∀ x, getOpt (setOpt (some x)) = some x) (hget_none : getOpt (setOpt none) = none)
    (lLoop : Λ') (onEmpty : Option Λ') (dOpt : Option (Γ' kDst))
    (hdOpt : ∀ _ : Γ' kDst, dOpt.isSome)
    (hM : M lLoop = gQ kSrc kDst tr getOpt setOpt v₀ lLoop onEmpty dOpt)
    (S₀ : ∀ k, List (Γ' k)) (u : List (Γ' kSrc)) (acc : List (Γ' kDst)) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step M))^[s]
        (some ⟨some lLoop, v₀, Function.update (Function.update S₀ kSrc u) kDst acc⟩) =
        some ⟨onEmpty, v₀,
          Function.update (Function.update S₀ kSrc []) kDst ((u.reverse.map tr) ++ acc)⟩ := by
  have hstk_eq : ∀ (a : List (Γ' kSrc)) (b : List (Γ' kDst)) (k : K'),
      Function.update (Function.update (Function.update S₀ kSrc a) kDst b) kSrc a.tail k =
        Function.update (Function.update S₀ kSrc a.tail) kDst b k := fun a b k ↦ by
    by_cases hk1 : k = kSrc
    · subst hk1; simp [hne]
    · by_cases hk2 : k = kDst <;> [ (subst hk2; simp [hk1]); simp [hk1, hk2] ]
  rcases hd : dOpt with _ | d
  · cases u with
    | nil =>
      cases acc with
      | nil =>
        refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (M lLoop) v₀ _) = _; rw [hM, hd]; cases onEmpty <;> rfl
      | cons y _ => have h := hdOpt y; rw [hd] at h; cases h
    | cons x _ => have h := hdOpt (tr x); rw [hd] at h; cases h
  · induction u generalizing acc with
    | nil =>
      refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [gQ, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_nil, Option.map_none, hget_none, Option.isSome_none, Bool.cond_false,
        List.reverse_nil, List.map_nil, List.nil_append]
      cases onEmpty <;> exact congrArg some (bT rfl rfl (hstk_eq [] acc))
    | cons x xs ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
        List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
      refine aW ?_ (ih (tr x :: acc))
      change some (TM2.stepAux (M lLoop) v₀ _) = _
      rw [hM, hd]; dsimp only [gQ, TM2.stepAux]
      rw [Function.update_of_ne hne, Function.update_self]
      simp only [List.head?_cons, Option.map_some, hget_some, Option.isSome_some, Bool.cond_true,
        Option.getD_some]
      refine congrArg some (bT rfl rfl fun k ↦ ?_)
      dsimp only
      by_cases hk : k = kDst
      · subst hk
        rw [Function.update_self, Function.update_self, hstk_eq (x :: xs) acc k,
          Function.update_self]
      · rw [Function.update_of_ne hk, Function.update_of_ne hk, hstk_eq (x :: xs) acc k,
          Function.update_of_ne hk]; rfl

abbrev lO (αΓ βΓ : Type) : Fin 3 → Type | 0 => αΓ | 1 | 2 => βΓ

def l6 (αΓ βΓ : Type) (bOpt : Option βΓ) (p : αΓ → Option βΓ) :
    Bool → TM2.Stmt (lO αΓ βΓ) Bool (Option (Option βΓ))
  | false =>
    match bOpt with
    | none =>
      .pop 0 (fun _ o ↦ o.map fun _ ↦ none)
        (.branch Option.isSome (.load (fun _ ↦ none) (.goto fun _ ↦ false))
          (.load (fun _ ↦ none) .halt))
    | some b₀ =>
      .pop 0 (fun _ o ↦ o.map p)
        (.branch Option.isSome
          (.branch (fun v ↦ (v.getD none).isSome)
            (.push 1 (fun v ↦ (v.getD none).getD b₀) (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
            (.load (fun _ ↦ none) (.goto fun _ ↦ false)))
          (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => gQ 1 2 id (fun v ↦ v.getD none) (fun o ↦ o.map some) none true none bOpt

def gR (αΓ βΓ : Type) (l : Option Bool) (u₀ : List αΓ) (u₁ u₂ : List βΓ) :
    TM2.Cfg (lO αΓ βΓ) Bool (Option (Option βΓ)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def gO (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    TM2ComputableInPolyTime (id : List αΓ → List αΓ) (id : List βΓ → List βΓ)
      (List.filterMap p) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := lO αΓ βΓ, Λ := Bool, main := false,
      σ := Option (Option βΓ), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype αΓ), m := l6 αΓ βΓ (dV βΓ) p }
  inputAlphabet := Equiv.refl αΓ
  outputAlphabet := Equiv.refl βΓ
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  outputsFun L := by
    let bOpt := dV βΓ
    let prog := l6 αΓ βΓ bOpt p
    have hev : ∃ s ≤ 2 * L.length + 2,
        (flip bind (TM2.step prog))^[s] (some (gR αΓ βΓ (some false) L [] [])) =
          some (gR αΓ βΓ none [] [] (L.filterMap p)) := by
      rcases hb : bOpt with _ | b₀
      · have hp_none : ∀ a, p a = none := fun a ↦ by
          rcases hpa : p a with _ | b; · rfl
          have h := eo b; change bOpt.isSome = true at h; rw [hb] at h; cases h
        have hflt : L.filterMap p = [] := by
          induction L with | nil => rfl | cons a _ ih => simp [hp_none a, ih]
        rw [hflt]
        have hclr : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (gR αΓ βΓ (some false) u [] [])) =
              some (gR αΓ βΓ none [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, l6, hb, TM2.stepAux, gR]
            exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            rw [List.length_cons, Nat.add_right_comm]
            refine aW ?_ ih
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, l6, hb, TM2.stepAux, gR]
            exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases hclr L with ⟨s, hs, h⟩; exact ⟨s, hs.trans (by omega), h⟩
      · have h1 : ∀ (u : List αΓ) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (gR αΓ βΓ (some false) u acc [])) =
              some (gR αΓ βΓ (some true) [] ((u.filterMap p).reverse ++ acc) []) := by
          intro u; induction u with
          | nil =>
            intro acc; refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
            change some (TM2.stepAux (prog false) none _) = _
            simp only [prog, l6, hb, TM2.stepAux, gR, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons a as ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpa : p a with _ | b
            · simp only [List.filterMap_cons_none hpa]
              refine aW ?_ (ih acc)
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, l6]
              rw [hb]
              dsimp only [TM2.stepAux, gR, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpa, List.reverse_cons, List.append_assoc,
                List.singleton_append]
              refine aW ?_ (ih (b :: acc))
              change some (TM2.stepAux (prog false) none _) = _
              dsimp only [prog, l6]
              rw [hb]
              dsimp only [TM2.stepAux, gR, List.head?_cons, Option.map_some]
              rw [hpa]
              exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1L := h1 L []; rw [List.append_nil] at h1L
        let emptyStk : ∀ k : Fin 3, List (lO αΓ βΓ k) := fun _ ↦ []
        have hcfg_mid : gR αΓ βΓ (some true) [] (L.filterMap p).reverse [] =
            ⟨some true, none,
              Function.update (Function.update emptyStk 1 (L.filterMap p).reverse) 2 []⟩ :=
          bT rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_mid] at h1L
        have h2 := c8 prog 1 2 (by decide) id
          (fun v ↦ v.getD none) (fun o ↦ o.map some) none (fun _ ↦ rfl) rfl
          true none bOpt eo rfl emptyStk (L.filterMap p).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        have hcfg_end :
            (⟨none, none, Function.update (Function.update emptyStk 1 []) 2 (L.filterMap p)⟩ :
              TM2.Cfg (lO αΓ βΓ) Bool (Option (Option βΓ))) =
            gR αΓ βΓ none [] [] (L.filterMap p) :=
          bT rfl rfl fun i ↦ by fin_cases i <;> rfl
        rw [hcfg_end] at h2
        rcases bR h1L h2 with ⟨s, hs, htot⟩
        exact ⟨s, hs.trans (by have := List.length_filterMap_le p L; omega), htot⟩
    let instΓ0 : Fintype (lO αΓ βΓ 0) := inferInstanceAs (Fintype αΓ)
    have hmapL : List.map (Equiv.refl αΓ).invFun L = L := List.map_id L
    have hmapOut : List.map (Equiv.refl βΓ).invFun (L.filterMap p) = L.filterMap p :=
      List.map_id (L.filterMap p)
    dsimp only [id_eq]
    rw [hmapL, hmapOut]
    refine TM2OutputsInTime.mono
      (@f7 (Fin 3) _ _ 0 2 (lO αΓ βΓ) instΓ0 Bool _ false
        (Option (Option βΓ)) _ none prog (L : List (lO αΓ βΓ 0))
        (L.filterMap p : List (lO αΓ βΓ 2)) (2 * L.length + 2)
        (gR αΓ βΓ (some false) L [] [])
        (gR αΓ βΓ none [] [] (L.filterMap p))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev) ?_
    simp

@[simp]
lemma Bp (αΓ βΓ : Type)
    [Fintype αΓ] [Fintype βΓ] (p : αΓ → Option βΓ) :
    (gO αΓ βΓ p).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def qW {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (aR ea eb) ea Prod.fst :=
  let M := gO (αΓ ⊕ βΓ) αΓ Sum.getLeft?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (aR ea eb p).filterMap Sum.getLeft? = ea p.1 := by
        simp [wD, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (aR ea eb p) }

@[simp]
lemma Fe {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (qW ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

noncomputable def qX {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    TM2ComputableInPolyTime (aR ea eb) eb Prod.snd :=
  let M := gO (αΓ ⊕ βΓ) βΓ Sum.getRight?
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet, time := M.time
    outputsFun := fun p ↦ by
      have hflt : (aR ea eb p).filterMap Sum.getRight? = eb p.2 := by
        simp [wD, Function.comp_def]
      simpa only [id_eq, hflt] using M.outputsFun (aR ea eb p) }

@[simp]
lemma Fh {α β αΓ βΓ : Type} [Fintype αΓ] [Fintype βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    (qX ea eb).time =
      Polynomial.C 2 * Polynomial.X + Polynomial.C 2 := by rfl

end Turing

namespace Computability

open Turing

theorem dO {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    aD ea ea id := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨idComputableInPolyTime ea⟩

theorem f9 {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) (b₀ : β) :
    aD ea eb (fun _ ↦ b₀) := by
  let _ := Fintype.ofFinite αΓ
  exact ⟨kJ ea eb b₀⟩

theorem iW {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    aD (aR ea eb) ea Prod.fst := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨qW ea eb⟩

theorem i6 {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    aD (aR ea eb) eb Prod.snd := by
  let _ := Fintype.ofFinite αΓ
  let _ := Fintype.ofFinite βΓ
  exact ⟨qX ea eb⟩

end Computability

end

end N5

section N6

section

namespace Turing

open Computability StateTransition

abbrev L7 (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Unit

abbrev Nb (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Bool

abbrev Nc {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type) (βΓ : Type) :
    L7 K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k | .inl (.inr k) => Γ₂ k | .inr () => βΓ

noncomputable def TM2ComputableInPolyTime.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f) (h₂ : TM2ComputableInPolyTime eb ec g) :
    TM2ComputableInPolyTime ea ec (g ∘ f) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype βΓ := Fintype.ofEquiv _ h₂.inputAlphabet
  let K' := L7 h₁.tm.K h₂.tm.K
  let Γ' := Nc h₁.tm.Γ h₂.tm.Γ βΓ
  let Λ' := Nb h₁.tm.Λ h₂.tm.Λ
  let σ' := h₁.tm.σ × h₂.tm.σ × Option βΓ × Option (h₂.tm.Γ h₂.tm.k₀)
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none, none)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inl (.inl l) =>
      jq injK₁ injΛ₁ (some (.inr false)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr false =>
      gQ (injK₁ h₁.tm.k₁) (.inr ()) h₁.outputAlphabet
        (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none)) v₀
        (.inr false) (some (.inr true)) (dV βΓ)
    | .inr true =>
      gQ (.inr ()) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ s.2.2.2) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o)) v₀
        (.inr true) (some (injΛ₂ h₂.tm.main)) (dV (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      jq injK₂ injΛ₂ none (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
  let B₁ := h₁.kS
  let pTime : Polynomial ℕ := h₁.time + Polynomial.C 2 * B₁ + Polynomial.C 2 + h₂.time.comp B₁
  let instΓk₀ : Fintype (Γ' (injK₁ h₁.tm.k₀)) := h₁.tm.Γk₀Fin
  refine
    { tm := { K := K', k₀ := injK₁ h₁.tm.k₀, k₁ := injK₂ h₂.tm.k₁, Γ := Γ',
              Λ := Λ', main := injΛ₁ h₁.tm.main, σ := σ', initialState := v₀,
              Γk₀Fin := instΓk₀, m := prog }
      inputAlphabet := h₁.inputAlphabet, outputAlphabet := h₂.outputAlphabet, time := pTime
      outputsFun := fun a ↦ ?_ }
  let in₁ := (ea a).map h₁.inputAlphabet.invFun
  let mid := eb (f a)
  let out₁ := mid.map h₁.outputAlphabet.invFun
  let in₂ := mid.map h₂.inputAlphabet.invFun
  let out₂ := (ec (g (f a))).map h₂.outputAlphabet.invFun
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inl k) => S k | .inl (.inr _) | .inr () => []
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') :=
    fun S ↦ fun | .inl (.inr k) => S k | .inl (.inl _) | .inr () => []
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  have hout₁ := h₁.outputsFun a
  have hp₁ : ∃ s ≤ h₁.time.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (dN injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (dN injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, nF injK₁ injΛ₁ (some (.inr false))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | ⟨⟩)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]
            simp [mkStk₁, hk]
        · rfl
        · rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_end : dN injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ halt₁ =
      ⟨some (.inr false), v₀,
        Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) out₁) (.inr ()) []⟩ :=
    bT rfl rfl fun
      | .inl (.inl k) => by
        dsimp only [dN, mkStk₁, halt₁, haltList, emptyStk]
        rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
        by_cases hk : k = h₁.tm.k₁
        · subst hk; simp [injK₁]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
            hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [hk]
      | .inl (.inr _) | .inr () => rfl
  rw [hcfg₁_end] at hp₁
  have hp_rev₁ := c8 prog (injK₁ h₁.tm.k₁) (.inr ()) (fun h ↦ nomatch h)
    h₁.outputAlphabet (fun s ↦ s.2.2.1) (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, o, none))
    v₀ (fun _ ↦ rfl) rfl (.inr false) (some (.inr true)) (dV βΓ) eo rfl
    emptyStk (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr ())))
  have hout₁_map : out₁.reverse.map h₁.outputAlphabet ++ [] = mid.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hout₁_map] at hp_rev₁
  have hstk_mid :
      Function.update (Function.update emptyStk (injK₁ h₁.tm.k₁) []) (.inr ()) mid.reverse =
      Function.update (Function.update emptyStk (.inr ()) mid.reverse) (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | u)
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₂ h₂.tm.k₀ ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = Sum.inr () ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [emptyStk, injK₁]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inl k) = injK₁ h₁.tm.k₁ ↦
          hk (Sum.inl.inj (Sum.inl.inj h)))]
    · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h),
        Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₁ h₁.tm.k₁ ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₀
      · subst hk; simp [emptyStk, injK₂]
      · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
          hk (Sum.inr.inj (Sum.inl.inj h)))]; rfl
    · cases u
      rw [Function.update_self,
        Function.update_of_ne (a := (Sum.inr () : K')) (a' := injK₂ h₂.tm.k₀)
          (fun h ↦ nomatch h),
        Function.update_self]
  rw [hstk_mid] at hp_rev₁
  have hp_rev₂ := c8 prog (.inr ()) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm (fun s ↦ s.2.2.2)
    (fun o ↦ (h₁.tm.initialState, h₂.tm.initialState, none, o))
    v₀ (fun _ ↦ rfl) rfl (.inr true) (some (injΛ₂ h₂.tm.main)) (dV (h₂.tm.Γ h₂.tm.k₀))
    eo rfl emptyStk (mid.reverse : List (Γ' (.inr ())))
    ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hmid_map : mid.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hmid_map] at hp_rev₂
  have hcfg₂_start :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update emptyStk (.inr ()) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      dN injK₂ injΛ₂ none (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂ :=
    bT rfl rfl fun
      | .inl (.inl _) | .inr () => rfl
      | .inl (.inr k) => by
        dsimp only [dN, mkStk₂, init₂, initList, emptyStk]
        by_cases hk : k = h₂.tm.k₀
        · subst hk; simp [injK₂]
        · rw [Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = injK₂ h₂.tm.k₀ ↦
            hk (Sum.inr.inj (Sum.inl.inj h))),
            Function.update_of_ne (fun h : Sum.inl (Sum.inr k) = Sum.inr () ↦ nomatch h)]
          simp [hk]
  rw [hcfg₂_start] at hp_rev₂
  have hout₂ := h₂.outputsFun (f a)
  have hp₂ : ∃ s ≤ h₂.time.eval mid.length,
      (flip bind (TM2.step prog))^[s]
        (some (dN injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ init₂)) =
        some (dN injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, nF injK₂ injΛ₂ none
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | ⟨⟩)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]
            simp [mkStk₂, hk]
        · rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hev_final : ∃ s ≤ pTime.eval (ea a).length,
      (flip bind (TM2.step prog))^[s]
        (some (dN injK₁ injΛ₁ (some (.inr false))
          (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)) =
        some (dN injK₂ injΛ₂ none
          (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂) := by
    rcases bR (bR (bR hp₁ hp_rev₁) hp_rev₂)
      hp₂ with ⟨s, hs, hev⟩
    have hmid_le : mid.length ≤ B₁.eval (ea a).length := h₁.o9 a
    have ht2_le : h₂.time.eval mid.length ≤ (h₂.time.comp B₁).eval (ea a).length := by
      rw [Polynomial.eval_comp]; exact h₂.time.mJ hmid_le
    have hout₁_len : out₁.length = mid.length := by simp [out₁]
    have hmrev_len : mid.reverse.length = mid.length := List.length_reverse
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
  refine @f7 K' _ _ (injK₁ h₁.tm.k₀) (injK₂ h₂.tm.k₁) Γ' instΓk₀ Λ' _
    (injΛ₁ h₁.tm.main) σ' _ v₀ prog (in₁ : List (Γ' (injK₁ h₁.tm.k₀)))
    (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) (pTime.eval (ea a).length)
    (dN injK₁ injΛ₁ (some (.inr false))
      (fun v ↦ (v, h₂.tm.initialState, none, none)) mkStk₁ init₁)
    (dN injK₂ injΛ₂ none
      (fun v ↦ (h₁.tm.initialState, v, none, none)) mkStk₂ halt₂)
    ⟨rfl, rfl, by simp [dN, mkStk₁, init₁, initList, injK₁], fun j hj ↦ ?_⟩
    ⟨rfl, rfl, by simp [dN, mkStk₂, halt₂, haltList, injK₂], fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((k | _) | ⟨⟩)
    · simp [dN, mkStk₁, init₁, initList, show k ≠ h₁.tm.k₀ from fun h ↦ hj (h ▸ rfl)]
    · rfl
    · rfl
  · rcases j with ((_ | k) | ⟨⟩)
    · rfl
    · simp [dN, mkStk₂, halt₂, haltList, show k ≠ h₂.tm.k₁ from fun h ↦ hj (h ▸ rfl)]
    · rfl

abbrev L9 (K₁ K₂ : Type) := (K₁ ⊕ K₂) ⊕ Fin 6

abbrev Nd (Λ₁ Λ₂ : Type) := (Λ₁ ⊕ Λ₂) ⊕ Fin 7

abbrev Nh {K₁ K₂ : Type} (Γ₁ : K₁ → Type) (Γ₂ : K₂ → Type)
    (αΓ βΓ γΓ : Type) : L9 K₁ K₂ → Type
  | .inl (.inl k) => Γ₁ k
  | .inl (.inr k) => Γ₂ k
  | .inr 0 | .inr 1 | .inr 2 => αΓ
  | .inr 3 => βΓ
  | .inr 4 => γΓ
  | .inr 5 => βΓ ⊕ γΓ

abbrev JE (αΓ Γ₁₀ Γ₂₀ βΓ γΓ : Type) :=
  Option (αΓ ⊕ Γ₁₀ ⊕ Γ₂₀ ⊕ βΓ ⊕ γΓ ⊕ (βΓ ⊕ γΓ))

noncomputable def TM2ComputableInPolyTime.prodMk {α β γ αΓ βΓ γΓ : Type}
    [Fintype βΓ] [Fintype γΓ] {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f₁ : α → β} {f₂ : α → γ}
    (h₁ : TM2ComputableInPolyTime ea eb f₁) (h₂ : TM2ComputableInPolyTime ea ec f₂) :
    TM2ComputableInPolyTime ea (aR eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := h₁.tm.kDecidableEq; let _ := h₂.tm.kDecidableEq
  let _ := h₁.tm.kFin; let _ := h₂.tm.kFin
  let _ := h₁.tm.ΛFin; let _ := h₂.tm.ΛFin
  let _ := h₁.tm.σFin; let _ := h₂.tm.σFin
  let _ := h₁.tm.Γk₀Fin; let _ := h₂.tm.Γk₀Fin
  let _ : Fintype αΓ := Fintype.ofEquiv _ h₁.inputAlphabet
  let K' := L9 h₁.tm.K h₂.tm.K
  let Γ' := Nh h₁.tm.Γ h₂.tm.Γ αΓ βΓ γΓ
  let Λ' := Nd h₁.tm.Λ h₂.tm.Λ
  let Scratch := JE αΓ (h₁.tm.Γ h₁.tm.k₀) (h₂.tm.Γ h₂.tm.k₀) βΓ γΓ
  let σ' := h₁.tm.σ × h₂.tm.σ × Scratch
  let v₀ : σ' := (h₁.tm.initialState, h₂.tm.initialState, none)
  let mkScr : Scratch → σ' := fun x ↦ (h₁.tm.initialState, h₂.tm.initialState, x)
  let injK₁ : h₁.tm.K → K' := Sum.inl ∘ Sum.inl
  let injK₂ : h₂.tm.K → K' := Sum.inl ∘ Sum.inr
  let injΛ₁ : h₁.tm.Λ → Λ' := Sum.inl ∘ Sum.inl
  let injΛ₂ : h₂.tm.Λ → Λ' := Sum.inl ∘ Sum.inr
  let prog : Λ' → TM2.Stmt Γ' Λ' σ' := fun
    | .inr 0 =>
      match dV αΓ with
      | none => .goto (fun _ ↦ .inr 1)
      | some d =>
        .pop (.inr 0) (fun _ o ↦ mkScr (o.map Sum.inl))
          (.branch (fun s ↦ match s.2.2 with | some (.inl _) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
              (.push (.inr 2) (fun s ↦ match s.2.2 with | some (.inl a) => a | _ => d)
                (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 0))))
            (.load (fun _ ↦ v₀) (.goto fun _ ↦ .inr 1)))
    | .inr 1 =>
      gQ (.inr 1) (injK₁ h₁.tm.k₀) h₁.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
        (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀
        (.inr 1) (some (injΛ₁ h₁.tm.main)) (dV (h₁.tm.Γ h₁.tm.k₀))
    | .inl (.inl l) =>
      jq injK₁ injΛ₁ (some (.inr 2)) (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (h₁.tm.m l)
    | .inr 2 =>
      gQ (injK₁ h₁.tm.k₁) (.inr 3) h₁.outputAlphabet
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
        (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀
        (.inr 2) (some (.inr 3)) (dV βΓ)
    | .inr 3 =>
      gQ (.inr 2) (injK₂ h₂.tm.k₀) h₂.inputAlphabet.symm
        (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
        (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀
        (.inr 3) (some (injΛ₂ h₂.tm.main)) (dV (h₂.tm.Γ h₂.tm.k₀))
    | .inl (.inr l) =>
      jq injK₂ injΛ₂ (some (.inr 4))
        (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (h₂.tm.m l)
    | .inr 4 =>
      gQ (injK₂ h₂.tm.k₁) (.inr 4) h₂.outputAlphabet
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
        (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀
        (.inr 4) (some (.inr 5)) (dV γΓ)
    | .inr 5 =>
      gQ (.inr 4) (.inr 5) Sum.inr
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 5) (some (.inr 6)) (dV (βΓ ⊕ γΓ))
    | .inr 6 =>
      gQ (.inr 3) (.inr 5) Sum.inl
        (fun s ↦ match s.2.2 with
          | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
        (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀
        (.inr 6) none (dV (βΓ ⊕ γΓ))
  let B₁ := h₁.kS
  let B₂ := h₂.kS
  let pTime : Polynomial ℕ :=
    Polynomial.C 3 * Polynomial.X + Polynomial.C 7 + h₁.time + h₂.time +
      Polynomial.C 2 * B₁ + Polynomial.C 2 * B₂
  refine
    { tm := { K := K', k₀ := .inr 0, k₁ := .inr 5, Γ := Γ', Λ := Λ', main := .inr 0,
              σ := σ', initialState := v₀, Γk₀Fin := inferInstanceAs (Fintype αΓ), m := prog }
      inputAlphabet := Equiv.refl αΓ, outputAlphabet := Equiv.refl (βΓ ⊕ γΓ), time := pTime
      outputsFun := fun a ↦ ?_ }
  let L := ea a
  let y₁ := eb (f₁ a)
  let y₂ := ec (f₂ a)
  let in₁ := L.map h₁.inputAlphabet.invFun
  let out₁ := y₁.map h₁.outputAlphabet.invFun
  let in₂ := L.map h₂.inputAlphabet.invFun
  let out₂ := y₂.map h₂.outputAlphabet.invFun
  let emptyStk : ∀ k', List (Γ' k') := fun _ ↦ []
  let init₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := initList h₁.tm in₁
  let halt₁ : TM2.Cfg h₁.tm.Γ h₁.tm.Λ h₁.tm.σ := haltList h₁.tm out₁
  let init₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := initList h₂.tm in₂
  let halt₂ : TM2.Cfg h₂.tm.Γ h₂.tm.Λ h₂.tm.σ := haltList h₂.tm out₂
  let instΓ0 : Fintype (Γ' (.inr 0)) := inferInstanceAs (Fintype αΓ)
  have hmap_in : List.map (Equiv.refl αΓ).invFun (ea a) = L := List.map_id L
  have hmap_out : List.map (Equiv.refl (βΓ ⊕ γΓ)).invFun (aR eb ec (f₁ a, f₂ a)) =
      y₁.map Sum.inl ++ y₂.map Sum.inr := by
    rw [e6]; exact List.map_id _
  rw [hmap_in, hmap_out]
  have hp0 : ∃ s ≤ L.length + 1,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0)))⟩) =
        some ⟨some (.inr 1), v₀,
          Function.update (Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2))))
            (.inr 1) (L.reverse : List (Γ' (.inr 1)))⟩ := by
    rcases ha : dV αΓ with _ | d
    · cases hL : L with
      | nil =>
        refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
        change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
        simp only [prog, ha, TM2.stepAux]
        exact congrArg some (bT rfl rfl fun j ↦ by
          rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      | cons x _ => have h := eo x; rw [ha] at h; cases h
    · have hdup : ∀ (u r₁ r₂ : List αΓ), ∃ s ≤ u.length + 1,
          (flip bind (TM2.step prog))^[s]
            (some ⟨some (.inr 0), v₀,
              Function.update (Function.update (Function.update emptyStk (.inr 0) u) (.inr 2) r₂)
                (.inr 1) r₁⟩) =
            some ⟨some (.inr 1), v₀,
              Function.update (Function.update emptyStk (.inr 2) (u.reverse ++ r₂))
                (.inr 1) (u.reverse ++ r₁)⟩ := by
        intro u; induction u with
        | nil =>
          intro r₁ r₂; refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (bT rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
        | cons x xs ih =>
          intro r₁ r₂
          rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
            List.singleton_append, List.append_assoc, List.singleton_append]
          refine aW ?_ (ih (x :: r₁) (x :: r₂))
          change some (TM2.stepAux (prog (.inr 0)) v₀ _) = _
          simp only [prog, ha, TM2.stepAux, mkScr, v₀]
          exact congrArg some (bT rfl rfl fun j ↦ by
            rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)])
      have h0eq : Function.update emptyStk (.inr 0) (L : List (Γ' (.inr 0))) =
          Function.update (Function.update (Function.update emptyStk (.inr 0) L) (.inr 2) [])
            (.inr 1) [] :=
        funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
      rw [h0eq]; simpa only [List.append_nil] using hdup L [] []
  let base₂ := Function.update emptyStk (.inr 2) (L.reverse : List (Γ' (.inr 2)))
  have hp0_eq : Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))) =
      Function.update (Function.update base₂ (.inr 1) (L.reverse : List (Γ' (.inr 1))))
        (injK₁ h₁.tm.k₀) [] := by
    funext j; rcases j with ((k | _) | j)
    · by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [base₂, emptyStk, injK₁, *]
    · rfl
    · fin_cases j <;> rfl
  rw [hp0_eq] at hp0
  have hp1 := c8 prog (.inr 1) (injK₁ h₁.tm.k₀) (fun h ↦ nomatch h)
    h₁.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inl x)) => some x | _ => none)
    (fun o ↦ mkScr (o.map (Sum.inr ∘ Sum.inl))) v₀ (fun _ ↦ rfl) rfl
    (.inr 1) (some (injΛ₁ h₁.tm.main)) (dV (h₁.tm.Γ h₁.tm.k₀)) eo rfl
    base₂ (L.reverse : List (Γ' (.inr 1))) ([] : List (Γ' (injK₁ h₁.tm.k₀)))
  have hin₁_eq : L.reverse.reverse.map h₁.inputAlphabet.symm ++ [] = in₁ := by simp [in₁]
  rw [hin₁_eq, List.length_reverse] at hp1
  let mkStk₁ : (∀ k, List (h₁.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inl k) => S k
    | .inr 2 => L.reverse
    | .inl (.inr _) | .inr 0 | .inr 1 | .inr 3 | .inr 4 | .inr 5 => []
  have hcfg₁_in :
      (⟨some (injΛ₁ h₁.tm.main), v₀,
        Function.update (Function.update base₂ (.inr 1) []) (injK₁ h₁.tm.k₀) in₁⟩ :
        TM2.Cfg Γ' Λ' σ') =
      dN injK₁ injΛ₁ (some (.inr 2)) (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁ := by
    refine bT rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · dsimp only [dN, mkStk₁, init₁, initList, base₂, emptyStk, injK₁, Function.comp_apply]
      by_cases hk : k = h₁.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_in] at hp1
  have hout₁ := h₁.outputsFun a
  have hp2 : ∃ s ≤ h₁.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (dN injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ init₁)) =
        some (dN injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁) :=
    ⟨hout₁.steps, hout₁.steps_le_m, nF injK₁ injΛ₁ (some (.inr 2))
      (fun s ↦ s.1) (fun s v ↦ (v, s.2)) (fun v ↦ (v, h₂.tm.initialState, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₁ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((k' | _) | j)
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₁, injK₁]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inl k')) (a' := injK₁ k)
              (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h)))]; simp [mkStk₁, hk]
        · rfl
        · fin_cases j <;> rfl)
      (h₁.tm.m : h₁.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₁ k)) h₁.tm.Λ h₁.tm.σ) prog (fun _ ↦ rfl)
      hout₁.steps
      (by exact hout₁.evals_in_steps)⟩
  have hcfg₁_out : dN injK₁ injΛ₁ (some (.inr 2))
      (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁ =
      ⟨some (.inr 2), v₀,
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []⟩ := by
    refine bT rfl rfl fun j ↦ ?_
    rcases j with ((k | _) | j)
    · change (dN injK₁ injΛ₁ (some (.inr 2))
          (fun v ↦ (v, h₂.tm.initialState, none)) mkStk₁ halt₁).stk (Sum.inl (Sum.inl k)) =
        Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) out₁) (.inr 3) []
          (Sum.inl (Sum.inl k))
      dsimp only [dN, mkStk₁, halt₁, haltList, base₂, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 3 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₁.tm.k₁
      · subst hk; simp [injK₁]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := injK₁ h₁.tm.k₁)
          (fun h ↦ hk (Sum.inl.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inl k) : K')) (a' := (Sum.inr 2 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · rfl
    · fin_cases j <;> rfl
  rw [hcfg₁_out] at hp2
  have hp3 := c8 prog (injK₁ h₁.tm.k₁) (.inr 3) (fun h ↦ nomatch h)
    h₁.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inl b)))) => some b | _ => none)
    (fun o ↦ mkScr (o.map fun b ↦ .inr (.inr (.inr (.inl b))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 2) (some (.inr 3)) (dV βΓ) eo rfl
    base₂ (out₁ : List (Γ' (injK₁ h₁.tm.k₁))) ([] : List (Γ' (.inr 3)))
  have hy₁_eq : out₁.reverse.map h₁.outputAlphabet ++ [] = y₁.reverse := by
    simp [out₁, ← List.map_reverse]
  rw [hy₁_eq] at hp3
  let baseOut₁ := Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3)))
  have hstk_34 :
      Function.update (Function.update base₂ (injK₁ h₁.tm.k₁) []) (.inr 3) y₁.reverse =
      Function.update (Function.update baseOut₁ (.inr 2) (L.reverse : List (Γ' (.inr 2))))
        (injK₂ h₂.tm.k₀) [] := by
    funext j; rcases j with ((k | k) | j)
    · by_cases hk : k = h₁.tm.k₁ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;>
        simp [base₂, baseOut₁, emptyStk, injK₁, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_34] at hp3
  have hp4 := c8 prog (.inr 2) (injK₂ h₂.tm.k₀) (fun h ↦ nomatch h)
    h₂.inputAlphabet.symm
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inl x))) => some x | _ => none)
    (fun o ↦ mkScr (o.map fun x ↦ .inr (.inr (.inl x)))) v₀ (fun _ ↦ rfl) rfl
    (.inr 3) (some (injΛ₂ h₂.tm.main)) (dV (h₂.tm.Γ h₂.tm.k₀)) eo rfl
    baseOut₁ (L.reverse : List (Γ' (.inr 2))) ([] : List (Γ' (injK₂ h₂.tm.k₀)))
  have hin₂_eq : L.reverse.reverse.map h₂.inputAlphabet.symm ++ [] = in₂ := by simp [in₂]
  rw [hin₂_eq, List.length_reverse] at hp4
  let mkStk₂ : (∀ k, List (h₂.tm.Γ k)) → ∀ k', List (Γ' k') := fun S ↦ fun
    | .inl (.inr k) => S k
    | .inr 3 => y₁.reverse
    | .inl (.inl _) | .inr 0 | .inr 1 | .inr 2 | .inr 4 | .inr 5 => []
  have hcfg₂_in :
      (⟨some (injΛ₂ h₂.tm.main), v₀,
        Function.update (Function.update baseOut₁ (.inr 2) []) (injK₂ h₂.tm.k₀) in₂⟩ :
        TM2.Cfg Γ' Λ' σ') =
      dN injK₂ injΛ₂ (some (.inr 4)) (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂ := by
    refine bT rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · dsimp only [dN, mkStk₂, init₂, initList, baseOut₁, emptyStk, injK₂, Function.comp_apply]
      by_cases hk : k = h₂.tm.k₀ <;> [subst hk; skip] <;> simp [*]
    · fin_cases j <;> rfl
  rw [hcfg₂_in] at hp4
  have hout₂ := h₂.outputsFun a
  have hp5 : ∃ s ≤ h₂.time.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some (dN injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ init₂)) =
        some (dN injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂) :=
    ⟨hout₂.steps, hout₂.steps_le_m, nF injK₂ injΛ₂ (some (.inr 4))
      (fun s ↦ s.2.1) (fun s v ↦ (s.1, v, s.2.2)) (fun v ↦ (h₁.tm.initialState, v, none))
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) mkStk₂ (fun _ _ ↦ rfl)
      (fun S k u ↦ by
        funext j; rcases j with ((_ | k') | j)
        · rfl
        · by_cases hk : k' = k
          · subst hk; simp [mkStk₂, injK₂]
          · rw [Function.update_of_ne (a := Sum.inl (Sum.inr k')) (a' := injK₂ k)
              (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h)))]; simp [mkStk₂, hk]
        · fin_cases j <;> rfl)
      (h₂.tm.m : h₂.tm.Λ → TM2.Stmt (fun k ↦ Γ' (injK₂ k)) h₂.tm.Λ h₂.tm.σ) prog (fun _ ↦ rfl)
      hout₂.steps
      (by exact hout₂.evals_in_steps)⟩
  have hcfg₂_out : dN injK₂ injΛ₂ (some (.inr 4))
      (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂ =
      ⟨some (.inr 4), v₀,
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []⟩ := by
    refine bT rfl rfl fun j ↦ ?_
    rcases j with ((_ | k) | j)
    · rfl
    · change (dN injK₂ injΛ₂ (some (.inr 4))
          (fun v ↦ (h₁.tm.initialState, v, none)) mkStk₂ halt₂).stk (Sum.inl (Sum.inr k)) =
        Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) out₂) (.inr 4) []
          (Sum.inl (Sum.inr k))
      dsimp only [dN, mkStk₂, halt₂, haltList, baseOut₁, emptyStk]
      rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 4 : K'))
        (fun h ↦ nomatch h)]
      by_cases hk : k = h₂.tm.k₁
      · subst hk; simp [injK₂]
      · rw [Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := injK₂ h₂.tm.k₁)
          (fun h ↦ hk (Sum.inr.inj (Sum.inl.inj h))),
          Function.update_of_ne (a := (Sum.inl (Sum.inr k) : K')) (a' := (Sum.inr 3 : K'))
          (fun h ↦ nomatch h)]
        simp [hk]
    · fin_cases j <;> rfl
  rw [hcfg₂_out] at hp5
  have hp6 := c8 prog (injK₂ h₂.tm.k₁) (.inr 4) (fun h ↦ nomatch h)
    h₂.outputAlphabet
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inl c))))) => some c | _ => none)
    (fun o ↦ mkScr (o.map fun c ↦ .inr (.inr (.inr (.inr (.inl c)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 4) (some (.inr 5)) (dV γΓ) eo rfl
    baseOut₁ (out₂ : List (Γ' (injK₂ h₂.tm.k₁))) ([] : List (Γ' (.inr 4)))
  have hy₂_eq : out₂.reverse.map h₂.outputAlphabet ++ [] = y₂.reverse := by
    simp [out₂, ← List.map_reverse]
  rw [hy₂_eq] at hp6
  have hstk_67 :
      Function.update (Function.update baseOut₁ (injK₂ h₂.tm.k₁) []) (.inr 4) y₂.reverse =
      Function.update (Function.update baseOut₁ (.inr 4) (y₂.reverse : List (Γ' (.inr 4))))
        (.inr 5) [] := by
    funext j; rcases j with ((_ | k) | j)
    · rfl
    · by_cases hk : k = h₂.tm.k₁ <;> [subst hk; skip] <;> simp [baseOut₁, emptyStk, injK₂, *]
    · fin_cases j <;> rfl
  rw [hstk_67] at hp6
  have hp7 := c8 prog (.inr 4) (.inr 5) (fun h ↦ by cases h) Sum.inr
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 5) (some (.inr 6)) (dV (βΓ ⊕ γΓ)) eo rfl
    baseOut₁ (y₂.reverse : List (Γ' (.inr 4))) ([] : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp7
  have hstk_78 : Function.update (Function.update baseOut₁ (.inr 4) []) (.inr 5) (y₂.map Sum.inr) =
      Function.update (Function.update emptyStk (.inr 3) (y₁.reverse : List (Γ' (.inr 3))))
        (.inr 5) (y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_78] at hp7
  have hp8 := c8 prog (.inr 3) (.inr 5) (fun h ↦ by cases h) Sum.inl
    (fun s ↦ match s.2.2 with | some (.inr (.inr (.inr (.inr (.inr u))))) => some u | _ => none)
    (fun o ↦ mkScr (o.map fun u ↦ .inr (.inr (.inr (.inr (.inr u)))))) v₀ (fun _ ↦ rfl) rfl
    (.inr 6) none (dV (βΓ ⊕ γΓ)) eo rfl
    emptyStk (y₁.reverse : List (Γ' (.inr 3))) (y₂.map Sum.inr : List (Γ' (.inr 5)))
  rw [List.reverse_reverse, List.length_reverse] at hp8
  have hstk_end : Function.update (Function.update emptyStk (.inr 3) []) (.inr 5)
      (y₁.map Sum.inl ++ y₂.map Sum.inr) =
      Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr) :=
    funext fun j ↦ by rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> rfl)]
  rw [hstk_end] at hp8
  have hev_final : ∃ s ≤ pTime.eval L.length,
      (flip bind (TM2.step prog))^[s]
        (some ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩) =
        some ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩ := by
    rcases bR
      (bR
        (bR
          (bR
            (bR
              (bR
                (bR (bR hp0 hp1) hp2) hp3) hp4) hp5) hp6) hp7)
      hp8 with ⟨s, hs, hev⟩
    have hy₁_le : y₁.length ≤ B₁.eval L.length := h₁.o9 a
    have hy₂_le : y₂.length ≤ B₂.eval L.length := h₂.o9 a
    have hout₁_len : out₁.length = y₁.length := by simp [out₁]
    have hout₂_len : out₂.length = y₂.length := by simp [out₂]
    refine ⟨s, hs.trans ?_, hev⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]; omega
  refine @f7 K' _ _ (.inr 0) (.inr 5) Γ' instΓ0 Λ' _ (.inr 0) σ' _ v₀ prog
    (L : List (Γ' (.inr 0))) (y₁.map Sum.inl ++ y₂.map Sum.inr : List (Γ' (.inr 5)))
    (pTime.eval L.length)
    ⟨some (.inr 0), v₀, Function.update emptyStk (.inr 0) L⟩
    ⟨none, v₀, Function.update emptyStk (.inr 5) (y₁.map Sum.inl ++ y₂.map Sum.inr)⟩
    ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ ⟨rfl, rfl, rfl, fun j hj ↦ ?_⟩ hev_final
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]
  · rcases j with ((_ | _) | j) <;> [rfl; rfl; (fin_cases j <;> first | exact (hj rfl).elim | rfl)]

end Turing

namespace Computability

open Turing

theorem aD.comp {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : aD ea eb f) (hg : aD eb ec g) :
    aD ea ec (g ∘ f) :=
  let ⟨Mf⟩ := hf; let ⟨Mg⟩ := hg; ⟨Mf.comp Mg⟩

theorem aD.prodMk {α β γ αΓ βΓ γΓ : Type} [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f₁ : α → β} {f₂ : α → γ}
    (hf₁ : aD ea eb f₁) (hf₂ : aD ea ec f₂) :
    aD ea (aR eb ec) (fun a ↦ (f₁ a, f₂ a)) := by
  let _ := Fintype.ofFinite βΓ
  let _ := Fintype.ofFinite γΓ
  let ⟨M₁⟩ := hf₁; let ⟨M₂⟩ := hf₂; exact ⟨M₁.prodMk M₂⟩

end Computability

end

end N6

section N7

section

namespace Computability

open Turing

def InNP {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
    aD (aR ea id) encodeBool V ∧
      ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true

@[simp]
lemma Lk {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    InNP ea L ↔
      ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        aD (aR ea id) encodeBool V ∧
          ∀ x, x ∈ L ↔ ∃ w : List Bool, w.length ≤ q.eval (ea x).length ∧ V (x, w) = true :=
  Iff.rfl

def d7 {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (L₁ : Set α) (L₂ : Set β) : Prop :=
  ∃ f : α → β, aD ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂

@[simp]
lemma vG {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β} :
    d7 ea eb L₁ L₂ ↔
      ∃ f : α → β, aD ea eb f ∧ ∀ x, x ∈ L₁ ↔ f x ∈ L₂ := Iff.rfl

end Computability

namespace Turing

open Computability StateTransition

noncomputable def u9 (op : Bool → Bool) :
    TM2ComputableInPolyTime encodeBool encodeBool op where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Unit, main := (),
      σ := Option Bool, initialState := none,
      m := fun () ↦ .pop false (fun _ o ↦ o)
        (.push true (fun s ↦ op (s.getD false)) (.load (fun _ ↦ none) .halt)) }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun b :=
    { steps := 1
      evals_in_steps := congrArg some (bT rfl rfl fun k ↦ by cases k <;> cases b <;> rfl)
      steps_le_m := by simp }

noncomputable def yT :
    TM2ComputableInPolyTime encodeBool encodeBool Bool.not :=
  u9 Bool.not

abbrev Km : Bool → Type | false => Bool ⊕ Bool | true => Bool

noncomputable def kT (op : Bool → Bool → Bool) :
    TM2ComputableInPolyTime (aR encodeBool encodeBool) encodeBool
      (fun p ↦ op p.1 p.2) where
  tm :=
    { K := Bool, k₀ := false, k₁ := true, Γ := Km, Λ := Unit, main := (),
      σ := Option (Bool ⊕ Bool) × Option (Bool ⊕ Bool), initialState := (none, none),
      m := fun () ↦ .pop false (fun _ o₁ ↦ (o₁, none))
        (.pop false (fun s o₂ ↦ (s.1, o₂))
          (.push true (fun s ↦
              op (match s.1 with | some (.inl b) => b | _ => false)
                 (match s.2 with | some (.inr b) => b | _ => false))
            (.load (fun _ ↦ (none, none)) .halt))) }
  inputAlphabet := Equiv.refl (Bool ⊕ Bool)
  outputAlphabet := Equiv.refl Bool
  time := 1
  outputsFun := fun ⟨b₁, b₂⟩ ↦
    { steps := 1
      evals_in_steps := congrArg some
        (bT rfl rfl fun k ↦ by
          simp only [e6, encodeBool]
          cases k <;> cases b₁ <;> cases b₂ <;> rfl)
      steps_le_m := by simp }

noncomputable def yW :
    TM2ComputableInPolyTime (aR encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 && p.2) :=
  kT Bool.and

noncomputable def zA :
    TM2ComputableInPolyTime (aR encodeBool encodeBool) encodeBool
      (fun p ↦ p.1 || p.2) :=
  kT Bool.or

def cI (n : ℕ) : List Unit := List.replicate n ()

noncomputable def kN {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) :
    TM2ComputableInPolyTime ea cI (fun a ↦ (ea a).length) := by
  let M := gO αΓ Unit (fun _ ↦ some ())
  refine
    { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
      time := M.time, outputsFun := fun a ↦ ?_ }
  have hflt : (ea a).filterMap (fun _ ↦ some ()) = cI (ea a).length := by
    dsimp only [cI]
    induction ea a with | nil => rfl | cons _ _ ih => simp [List.replicate_succ, ih]
  simpa only [id_eq, hflt] using M.outputsFun (ea a)

noncomputable def oT :
    TM2ComputableInPolyTime (aR cI cI) cI
      (fun p ↦ p.1 + p.2) :=
  let M := kN (aR cI cI)
  { tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
    time := M.time, outputsFun := fun ⟨m, n⟩ ↦ by simpa [cI] using M.outputsFun (m, n) }

abbrev z9 : Fin 5 → Type | 0 => Unit ⊕ Unit | 1 | 2 | 3 | 4 => Unit

def lG : Fin 5 → TM2.Stmt z9 (Fin 5) (Option (Unit ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)) (.load (fun _ ↦ none) (.goto fun _ ↦ 4)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 3 (fun _ ↦ ()) (.push 4 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 2))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
  | 3 =>
    .pop 3 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 3)))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 4 =>
    .pop 2 (fun _ o ↦ o.map Sum.inl) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 4)) (.load (fun _ ↦ none) .halt))

def j3 (l : Option (Fin 5)) (u₀ : List (Unit ⊕ Unit)) (n₁ n₂ n₃ n₄ : ℕ) :
    TM2.Cfg z9 (Fin 5) (Option (Unit ⊕ Unit)) :=
  ⟨l, none, fun
    | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ ()
    | 3 => List.replicate n₃ () | 4 => List.replicate n₄ ()⟩

noncomputable def oW :
    TM2ComputableInPolyTime (aR cI cI) cI
      (fun p ↦ p.1 * p.2) where
  tm :=
    { K := Fin 5, k₀ := 0, k₁ := 4, Γ := z9, Λ := Fin 5, main := 0,
      σ := Option (Unit ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Unit ⊕ Unit)), m := lG }
  inputAlphabet := Equiv.refl (Unit ⊕ Unit)
  outputAlphabet := Equiv.refl Unit
  time := (Polynomial.X + Polynomial.C 2) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4)
  outputsFun := fun ⟨m, n⟩ ↦ by
    let L := aR cI cI (m, n)
    let instΓ0 : Fintype (z9 0) := inferInstanceAs (Fintype (Unit ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Unit ⊕ Unit)).invFun
        (aR cI cI (m, n)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Unit).invFun (cI (m * n)) =
        cI (m * n) := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Unit ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step lG))^[s] (some (j3 (some 0) u a b 0 0)) =
          some (j3 (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) 0 0) := by
      intro u; induction u with
      | nil =>
        intro a b; refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with ⟨⟩ | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine aW ?_ (ih (a + 1) b)
          exact congrArg some (bT rfl rfl fun i ↦ by
            fin_cases i <;> simp [lG, TM2.stepAux, j3, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine aW ?_ (ih a (b + 1))
          exact congrArg some (bT rfl rfl fun i ↦ by
            fin_cases i <;> simp [lG, TM2.stepAux, j3, List.replicate_succ])
    have hinner : ∀ (b c out a : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step lG))^[s] (some (j3 (some 2) [] a b c out)) =
          some (j3 (some 3) [] a 0 (c + b) (out + b)) := fun b ↦ by
      induction b with
      | zero =>
        intro c out a; refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro c out a; rw [Nat.add_right_comm]
        have heq := ih (c + 1) (out + 1) a
        rw [show c + 1 + b = c + (b + 1) by omega, show out + 1 + b = out + (b + 1) by omega] at heq
        refine aW ?_ heq
        exact congrArg some (bT rfl rfl fun i ↦ by
          fin_cases i <;> simp [lG, TM2.stepAux, j3, List.replicate_succ])
    have hrestore : ∀ (c b out a : ℕ), ∃ s ≤ c + 1,
        (flip bind (TM2.step lG))^[s] (some (j3 (some 3) [] a b c out)) =
          some (j3 (some 1) [] a (b + c) 0 out) := fun c ↦ by
      induction c with
      | zero =>
        intro b out a; refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ c ih =>
        intro b out a; rw [Nat.add_right_comm]
        have heq := ih (b + 1) out a
        rw [show b + 1 + c = b + (c + 1) by omega] at heq
        refine aW ?_ heq
        exact congrArg some (bT rfl rfl fun i ↦ by
          fin_cases i <;> simp [lG, TM2.stepAux, j3, List.replicate_succ])
    have houter : ∀ (a b out : ℕ), ∃ s ≤ a * (2 * b + 3) + 1,
        (flip bind (TM2.step lG))^[s] (some (j3 (some 1) [] a b 0 out)) =
          some (j3 (some 4) [] 0 b 0 (out + a * b)) := fun a ↦ by
      induction a with
      | zero =>
        intro b out; simp only [Nat.zero_mul, Nat.add_zero]
        refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b out
        have hstep0 : TM2.step lG (j3 (some 1) [] (a + 1) b 0 out) =
            some (j3 (some 2) [] a b 0 out) :=
          congrArg some (bT rfl rfl fun i ↦ by
            fin_cases i <;> simp [lG, TM2.stepAux, j3, List.replicate_succ])
        have h1 := hinner b 0 out a; rw [Nat.zero_add] at h1
        have h2 := hrestore b 0 (out + b) a; rw [Nat.zero_add] at h2
        have h3 := ih b (out + b)
        rw [show out + b + a * b = out + (a + 1) * b by rw [Nat.succ_mul]; omega] at h3
        rcases aW hstep0 (bR (bR h1 h2) h3)
          with ⟨s, hs, hev⟩
        exact ⟨s, hs.trans (by
          have : (a + 1) * (2 * b + 3) = a * (2 * b + 3) + (2 * b + 3) :=
            Nat.add_one_mul a (2 * b + 3)
          omega), hev⟩
    have hclear : ∀ (b out : ℕ), ∃ s ≤ b + 1,
        (flip bind (TM2.step lG))^[s] (some (j3 (some 4) [] 0 b 0 out)) =
          some (j3 none [] 0 0 0 out) := fun b ↦ by
      induction b with
      | zero =>
        intro out; refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        intro out; rw [Nat.add_right_comm]
        refine aW ?_ (ih out)
        exact congrArg some (bT rfl rfl fun i ↦ by
          fin_cases i <;> simp [lG, TM2.stepAux, j3, List.replicate_succ])
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = m := by
      simp [L, cI, List.filter_append, List.filter_replicate]
    have hfr : (L.filter Sum.isRight).length = n := by
      simp [L, cI, List.filter_append, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have ho0 := houter m n 0; rw [Nat.zero_add] at ho0
    have hev_final : ∃ s ≤ (L.length + 2) * (2 * L.length + 4),
        (flip bind (TM2.step lG))^[s] (some (j3 (some 0) L 0 0 0 0)) =
          some (j3 none [] 0 0 0 (m * n)) := by
      rcases bR (bR hs0 ho0) (hclear n (m * n))
        with ⟨s, hs, hev⟩
      have hlen : L.length = m + n := by simp [L, cI]
      refine ⟨s, hs.trans ?_, hev⟩
      rw [hlen]
      have hmono : m * (2 * n + 3) ≤ (m + n) * (2 * (m + n) + 3) :=
        Nat.mul_le_mul (Nat.le_add_right m n) (by omega)
      have hexp1 : (m + n + 2) * (2 * (m + n) + 4) =
          (m + n + 2) * (2 * (m + n)) + (m + n + 2) * 4 := Nat.mul_add _ _ _
      have hexp2 : (m + n + 2) * (2 * (m + n)) =
          (m + n) * (2 * (m + n)) + 2 * (2 * (m + n)) := Nat.add_mul _ _ _
      have hexp3 : (m + n) * (2 * (m + n) + 3) =
          (m + n) * (2 * (m + n)) + (m + n) * 3 := Nat.mul_add _ _ _
      omega
    refine TM2OutputsInTime.mono
      (@f7 (Fin 5) _ _ 0 4 z9 instΓ0 (Fin 5) _ 0
        (Option (Unit ⊕ Unit)) _ none lG (L : List (z9 0))
        (List.replicate (m * n) () : List (z9 4))
        ((L.length + 2) * (2 * L.length + 4))
        (j3 (some 0) L 0 0 0 0) (j3 none [] 0 0 0 (m * n))
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

noncomputable def wW {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (c : ℕ) : ∀ n : ℕ,
      TM2ComputableInPolyTime ea cI (fun a ↦ c * (ea a).length ^ n)
  | 0 =>
    let h := kJ ea cI c
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | n + 1 =>
    let h := wW ea c n
    let hmul := (h.prodMk (kN ea)).comp oW
    { tm := hmul.tm, inputAlphabet := hmul.inputAlphabet, outputAlphabet := hmul.outputAlphabet,
      time := hmul.time,
      outputsFun := fun a ↦ by
        simpa [Function.comp_apply, pow_succ, ← mul_assoc] using hmul.outputsFun a }

noncomputable def tQ {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) : ∀ d : ℕ,
      TM2ComputableInPolyTime ea cI
        (fun a ↦ ∑ i ∈ Finset.range d, q.coeff i * (ea a).length ^ i)
  | 0 =>
    let h := kJ ea cI 0
    { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
      time := h.time, outputsFun := fun a ↦ by simpa using h.outputsFun a }
  | d + 1 =>
    let h₁ := tQ ea q d
    let h₂ := wW ea (q.coeff d) d
    let hsum := (h₁.prodMk h₂).comp oT
    { tm := hsum.tm, inputAlphabet := hsum.inputAlphabet, outputAlphabet := hsum.outputAlphabet,
      time := hsum.time,
      outputsFun := fun a ↦ by
        simpa [Function.comp_apply, Finset.sum_range_succ] using hsum.outputsFun a }

noncomputable def Gm {α αΓ : Type} [Fintype αΓ]
    (ea : α → List αΓ) (q : Polynomial ℕ) :
    TM2ComputableInPolyTime ea cI (fun a ↦ q.eval (ea a).length) :=
  let h := tQ ea q (q.natDegree + 1)
  { tm := h.tm, inputAlphabet := h.inputAlphabet, outputAlphabet := h.outputAlphabet,
    time := h.time,
    outputsFun := fun a ↦ by
      simpa [Polynomial.eval_eq_sum_range] using h.outputsFun a }

abbrev Aa : Fin 4 → Type | 0 => Bool ⊕ Unit | 1 | 2 => Unit | 3 => Bool

def lH : Fin 4 → TM2.Stmt Aa (Fin 4) (Option (Bool ⊕ Unit))
  | 0 =>
    .pop 0 (fun _ o ↦ o) (.branch Option.isSome
      (.branch (fun v ↦ match v with | some (.inl _) => true | _ => false)
        (.push 1 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0)))
        (.push 2 (fun _ ↦ ()) (.load (fun _ ↦ none) (.goto fun _ ↦ 0))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 1)))
  | 1 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
        (.load (fun _ ↦ none) (.goto fun _ ↦ 1)) (.load (fun _ ↦ none) (.goto fun _ ↦ 3))))
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2)))
  | 2 =>
    .pop 2 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 2))
      (.push 3 (fun _ ↦ true) (.load (fun _ ↦ none) .halt)))
  | 3 =>
    .pop 1 (fun _ o ↦ o.map Sum.inr) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ 3))
      (.push 3 (fun _ ↦ false) (.load (fun _ ↦ none) .halt)))

def j4 (l : Option (Fin 4)) (u₀ : List (Bool ⊕ Unit)) (n₁ n₂ : ℕ) (out : List Bool) :
    TM2.Cfg Aa (Fin 4) (Option (Bool ⊕ Unit)) :=
  ⟨l, none, fun | 0 => u₀ | 1 => List.replicate n₁ () | 2 => List.replicate n₂ () | 3 => out⟩

noncomputable def q8 :
    TM2ComputableInPolyTime (aR (id : List Bool → List Bool) cI) encodeBool
      (fun p ↦ decide (p.1.length ≤ p.2)) where
  tm :=
    { K := Fin 4, k₀ := 0, k₁ := 3, Γ := Aa, Λ := Fin 4, main := 0,
      σ := Option (Bool ⊕ Unit), initialState := none,
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ Unit)), m := lH }
  inputAlphabet := Equiv.refl (Bool ⊕ Unit)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨w, B⟩ ↦ by
    let L := aR (id : List Bool → List Bool) cI (w, B)
    let instΓ0 : Fintype (Aa 0) := inferInstanceAs (Fintype (Bool ⊕ Unit))
    have hmap_in : List.map (Equiv.refl (Bool ⊕ Unit)).invFun
        (aR (id : List Bool → List Bool) cI (w, B)) = L := List.map_id L
    have hmap_out : List.map (Equiv.refl Bool).invFun (encodeBool (decide (w.length ≤ B))) =
        [decide (w.length ≤ B)] := List.map_id _
    dsimp only; rw [hmap_in, hmap_out]
    have hsplit : ∀ (u : List (Bool ⊕ Unit)) (a b : ℕ), ∃ s ≤ u.length + 1,
        (flip bind (TM2.step lH))^[s] (some (j4 (some 0) u a b [])) =
          some (j4 (some 1) []
            (a + (u.filter Sum.isLeft).length) (b + (u.filter Sum.isRight).length) []) := by
      intro u; induction u with
      | nil =>
        intro a b; refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | cons x xs ih =>
        intro a b; rw [List.length_cons, Nat.add_right_comm]
        rcases x with bit | ⟨⟩
        · simp only [List.filter_cons, Sum.isLeft_inl, ↓reduceIte, List.length_cons,
            Sum.isRight_inl, Bool.false_eq_true]
          rw [show a + ((xs.filter Sum.isLeft).length + 1) =
            (a + 1) + (xs.filter Sum.isLeft).length by omega]
          refine aW ?_ (ih (a + 1) b)
          exact congrArg some (bT rfl rfl fun i ↦ by
            fin_cases i <;> simp [lH, TM2.stepAux, j4, List.replicate_succ])
        · simp only [List.filter_cons, Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte,
            Sum.isRight_inr, List.length_cons]
          rw [show b + ((xs.filter Sum.isRight).length + 1) =
            (b + 1) + (xs.filter Sum.isRight).length by omega]
          refine aW ?_ (ih a (b + 1))
          exact congrArg some (bT rfl rfl fun i ↦ by
            fin_cases i <;> simp [lH, TM2.stepAux, j4, List.replicate_succ])
    have hclearT : ∀ b : ℕ, ∃ s ≤ b + 1,
        (flip bind (TM2.step lH))^[s] (some (j4 (some 2) [] 0 b [])) =
          some (j4 none [] 0 0 [true]) := fun b ↦ by
      induction b with
      | zero =>
        refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ b ih =>
        rw [Nat.add_right_comm]
        refine aW ?_ ih
        exact congrArg some (bT rfl rfl fun i ↦ by
          fin_cases i <;> simp [lH, TM2.stepAux, j4, List.replicate_succ])
    have hclearF : ∀ a : ℕ, ∃ s ≤ a + 1,
        (flip bind (TM2.step lH))^[s] (some (j4 (some 3) [] a 0 [])) =
          some (j4 none [] 0 0 [false]) := fun a ↦ by
      induction a with
      | zero =>
        refine aW ?_ ⟨0, Nat.zero_le _, rfl⟩
        exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        rw [Nat.add_right_comm]
        refine aW ?_ ih
        exact congrArg some (bT rfl rfl fun i ↦ by
          fin_cases i <;> simp [lH, TM2.stepAux, j4, List.replicate_succ])
    have hcmp : ∀ (a b : ℕ), ∃ s ≤ a + b + 2,
        (flip bind (TM2.step lH))^[s] (some (j4 (some 1) [] a b [])) =
          some (j4 none [] 0 0 [decide (a ≤ b)]) := fun a ↦ by
      induction a with
      | zero =>
        intro b; simp only [Nat.zero_le, decide_true, Nat.zero_add]
        refine aW ?_ (hclearT b)
        exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
      | succ a ih =>
        intro b; cases b with
        | zero =>
          rw [show decide (a + 1 ≤ 0) = false by simp, Nat.add_zero]
          have hst : TM2.step lH (j4 (some 1) [] (a + 1) 0 []) =
              some (j4 (some 3) [] a 0 []) :=
            congrArg some (bT rfl rfl fun i ↦ by
              fin_cases i <;> simp [lH, TM2.stepAux, j4, List.replicate_succ])
          rcases aW hst (hclearF a) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
        | succ b =>
          simp only [Nat.succ_le_succ_iff]
          have hst : TM2.step lH (j4 (some 1) [] (a + 1) (b + 1) []) =
              some (j4 (some 1) [] a b []) :=
            congrArg some (bT rfl rfl fun i ↦ by
              fin_cases i <;> simp [lH, TM2.stepAux, j4, List.replicate_succ])
          rcases aW hst (ih b) with ⟨s, hs, hev⟩
          exact ⟨s, hs.trans (by omega), hev⟩
    have hs0 := hsplit L 0 0
    have hfl : (L.filter Sum.isLeft).length = w.length := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isLeft = w.map Sum.inl := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, cI, List.filter_append, h1]
    have hfr : (L.filter Sum.isRight).length = B := by
      have h1 : (w.map (Sum.inl (β := Unit))).filter Sum.isRight = [] := by
        induction w with | nil => rfl | cons _ _ _ => simp_all
      simp [L, cI, List.filter_append, h1, List.filter_replicate]
    rw [Nat.zero_add, Nat.zero_add, hfl, hfr] at hs0
    have hev_final : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step lH))^[s] (some (j4 (some 0) L 0 0 [])) =
          some (j4 none [] 0 0 [decide (w.length ≤ B)]) := by
      rcases bR hs0 (hcmp w.length B) with ⟨s, hs, hev⟩
      have hlen : L.length = w.length + B := by simp [L, cI]
      exact ⟨s, hs.trans (by omega), hev⟩
    refine TM2OutputsInTime.mono
      (@f7 (Fin 4) _ _ 0 3 Aa instΓ0 (Fin 4) _ 0
        (Option (Bool ⊕ Unit)) _ none lH (L : List (Aa 0))
        ([decide (w.length ≤ B)] : List (Aa 3))
        (2 * L.length + 3)
        (j4 (some 0) L 0 0 []) (j4 none [] 0 0 [decide (w.length ≤ B)])
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl; rfl]⟩
        ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; rfl; exact (hi rfl).elim]⟩
        hev_final) ?_
    simp [L]

end Turing

namespace Computability

open Turing

theorem d7.refl {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α) :
    d7 ea ea L L :=
  ⟨id, dO ea, fun _ ↦ Iff.rfl⟩

theorem d7.trans {α β γ αΓ βΓ γΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {L₁ : Set α} {L₂ : Set β} {L₃ : Set γ}
    (h₁₂ : d7 ea eb L₁ L₂) (h₂₃ : d7 eb ec L₂ L₃) :
    d7 ea ec L₁ L₃ := by
  rcases h₁₂ with ⟨f, hf, hfL⟩; rcases h₂₃ with ⟨g, hg, hgL⟩
  exact ⟨g ∘ f, hf.comp hg, fun x ↦ (hfL x).trans (hgL (f x))⟩

end Computability

end

end N7

section N8

section

namespace Computability

def aF (n : ℕ) : List Unit := List.replicate n ()

@[simp] lemma jr (n : ℕ) : (aF n).length = n := by simp [aF]

@[simp] lemma Fj : aF 0 = [] := by rfl

@[simp] lemma Fk (n : ℕ) : aF (n + 1) = () :: aF n := by rfl

def d8 {α : Type} (step : (α × ℕ) × List Bool → List Bool) (init : α → List Bool)
    (x : α) : ℕ → List Bool
  | 0 => init x
  | k + 1 => step ((x, k), d8 step init x k)

@[simp] lemma Mw {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) : d8 step init x 0 = init x := by rfl

@[simp] lemma m9 {α : Type} (step : (α × ℕ) × List Bool → List Bool)
    (init : α → List Bool) (x : α) (k : ℕ) :
    d8 step init x (k + 1) = step ((x, k), d8 step init x k) := by rfl

end Computability

namespace Turing

open Computability StateTransition

lemma k7 {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b : TM2.Cfg Γ Λ σ} (h : TM2.step p a = some b) :
    ∃ s ≤ 1, (flip bind (TM2.step p))^[s] (some a) = some b :=
  aW h ⟨0, Nat.zero_le _, rfl⟩

lemma kB {K Λ σ : Type} [DecidableEq K] {Γ : K → Type} {p : Λ → TM2.Stmt Γ Λ σ}
    {a b c : TM2.Cfg Γ Λ σ} {n : ℕ}
    (ht : ∃ s ≤ n, (flip bind (TM2.step p))^[s] (some b) = some c)
    (h : TM2.step p a = some b) :
    ∃ s ≤ n + 1, (flip bind (TM2.step p))^[s] (some a) = some c :=
  aW h ht

abbrev sD (βΓ : Type) : Fin 3 → Type | 0 => Bool ⊕ (βΓ ⊕ βΓ) | 1 | 2 => βΓ

def pC {βΓ : Type} (b : Bool) : Bool ⊕ (βΓ ⊕ βΓ) → Option βΓ
  | .inr (.inl x) => if b then some x else none
  | .inr (.inr x) => if b then none else some x
  | .inl _ => none

def selectProg (βΓ : Type) (bOpt : Option βΓ) :
    Fin 3 → TM2.Stmt (sD βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))
  | 0 => .pop 0 (fun _ o ↦ (match o with | some (.inl b) => b | _ => false, none)) (.goto fun _ ↦ 1)
  | 1 => match bOpt with
    | none => .pop 0 (fun _ o ↦ (false, o)) (.branch (fun s ↦ s.2.isSome)
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 1)) (.load (fun _ ↦ (false, none)) .halt))
    | some d => .pop 0 (fun s o ↦ (s.1, o)) (.branch (fun s ↦ s.2.isSome)
        (.branch (fun s ↦ (s.2.bind (pC s.1)).isSome)
          (.push 1 (fun s ↦ (s.2.bind (pC s.1)).getD d)
            (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
          (.load (fun s ↦ (s.1, none)) (.goto fun _ ↦ 1)))
        (.load (fun _ ↦ (false, none)) (.goto fun _ ↦ 2)))
  | 2 => gQ 1 2 id
      (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
      (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) 2 none bOpt

def je (βΓ : Type) (l : Option (Fin 3)) (flag : Bool)
    (u₀ : List (Bool ⊕ (βΓ ⊕ βΓ))) (u₁ u₂ : List βΓ) :
    TM2.Cfg (sD βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) :=
  ⟨l, (flag, none), fun | 0 => u₀ | 1 => u₁ | 2 => u₂⟩

noncomputable def tW (βΓ : Type) [Fintype βΓ] :
    TM2ComputableInPolyTime
      (aR encodeBool (aR (id : List βΓ → List βΓ) (id : List βΓ → List βΓ)))
      (id : List βΓ → List βΓ) (fun p ↦ if p.1 then p.2.1 else p.2.2) where
  tm :=
    { K := Fin 3, k₀ := 0, k₁ := 2, Γ := sD βΓ, Λ := Fin 3, main := 0,
      σ := Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)), initialState := (false, none),
      Γk₀Fin := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ))), m := selectProg βΓ (dV βΓ) }
  inputAlphabet := Equiv.refl _
  outputAlphabet := Equiv.refl _
  time := Polynomial.C 2 * Polynomial.X + Polynomial.C 3
  outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
    let bOpt := dV βΓ; let prog := selectProg βΓ bOpt
    let rest : List (Bool ⊕ (βΓ ⊕ βΓ)) := (y₁.map Sum.inl ++ y₂.map Sum.inr).map Sum.inr
    let L : List (Bool ⊕ (βΓ ⊕ βΓ)) := Sum.inl b :: rest
    have hL : aR encodeBool (aR id id) (b, (y₁, y₂)) = L := by
      simp [e6, encodeBool, L, rest]
    have hstep0 : TM2.step prog (je βΓ (some 0) false L [] []) =
        some (je βΓ (some 1) b rest [] []) :=
      congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
    have hpick : rest.filterMap (pC b) = if b then y₁ else y₂ := by
      cases b <;> simp [rest, List.map_append, List.filterMap_append, List.filterMap_map,
        pC, Function.comp_def]
    have hev : ∃ s ≤ 2 * L.length + 3,
        (flip bind (TM2.step prog))^[s] (some (je βΓ (some 0) false L [] [])) =
          some (je βΓ none false [] [] (if b then y₁ else y₂)) := by
      rcases hb : bOpt with _ | d
      · have hnil : (if b then y₁ else y₂) = [] := by
          cases h : (if b then y₁ else y₂) with
          | nil => rfl
          | cons x _ =>
            have hs := eo x
            rw [show dV βΓ = none from hb] at hs; cases hs
        rw [hnil]
        have hclr : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (fl : Bool), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (je βΓ (some 1) fl u [] [])) =
              some (je βΓ none false [] [] []) := fun u ↦ by
          induction u with
          | nil =>
            intro fl; refine k7 ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, je]
            exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons _ _ ih =>
            intro fl; rw [List.length_cons, Nat.add_right_comm]
            refine kB (ih false) ?_; change some (TM2.stepAux (prog 1) (fl, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, je]
            exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
        rcases aW hstep0 (hclr rest b) with ⟨s, hs, h⟩
        exact ⟨s, hs.trans (by simp [L]; omega), h⟩
      · have hflt : ∀ (u : List (Bool ⊕ (βΓ ⊕ βΓ))) (acc : List βΓ), ∃ s ≤ u.length + 1,
            (flip bind (TM2.step prog))^[s] (some (je βΓ (some 1) b u acc [])) =
              some (je βΓ (some 2) false []
                ((u.filterMap (pC b)).reverse ++ acc) []) := fun u ↦ by
          induction u with
          | nil =>
            intro acc; refine k7 ?_; change some (TM2.stepAux (prog 1) (b, none) _) = _
            simp only [prog, selectProg, hb, TM2.stepAux, je, List.filterMap_nil,
              List.reverse_nil, List.nil_append]
            exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
          | cons x _ ih =>
            intro acc; rw [List.length_cons, Nat.add_right_comm]
            rcases hpx : pC b x with _ | y
            · simp only [List.filterMap_cons_none hpx]; refine kB (ih acc) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, je, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
            · simp only [List.filterMap_cons_some hpx, List.reverse_cons, List.append_assoc,
                List.singleton_append]; refine kB (ih (y :: acc)) ?_
              change some (TM2.stepAux (prog 1) (b, none) _) = _
              dsimp only [prog, selectProg]; rw [hb]
              dsimp only [TM2.stepAux, je, List.head?_cons, Option.bind_some]; rw [hpx]
              exact congrArg some (bT rfl rfl fun i ↦ by fin_cases i <;> rfl)
        have h1 := hflt rest []; rw [List.append_nil, hpick] at h1
        let emptyStk : ∀ k : Fin 3, List (sD βΓ k) := fun _ ↦ []
        rw [show je βΓ (some 2) false [] (if b then y₁ else y₂).reverse [] =
            ⟨some 2, (false, none),
              Function.update (Function.update emptyStk 1 (if b then y₁ else y₂).reverse) 2 []⟩
            from bT rfl rfl fun i ↦ by fin_cases i <;> rfl] at h1
        have h2 := c8 prog 1 2 (by decide) id
          (fun s ↦ match s.2 with | some (.inr (.inl x)) => some x | _ => none)
          (fun o ↦ (false, o.map (Sum.inr ∘ Sum.inl))) (false, none) (fun _ ↦ rfl) rfl
          2 none bOpt eo rfl emptyStk (if b then y₁ else y₂).reverse []
        rw [List.reverse_reverse, List.map_id, List.append_nil, List.length_reverse] at h2
        rw [show (⟨none, (false, none), Function.update (Function.update emptyStk 1 []) 2
              (if b then y₁ else y₂)⟩ :
              TM2.Cfg (sD βΓ) (Fin 3) (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ)))) =
            je βΓ none false [] [] (if b then y₁ else y₂)
            from bT rfl rfl fun i ↦ by fin_cases i <;> rfl] at h2
        rcases aW hstep0 (bR h1 h2) with ⟨s, hs, htot⟩
        have hlen : (if b then y₁ else y₂).length ≤ rest.length := by
          rw [← hpick]; exact List.length_filterMap_le (pC b) rest
        exact ⟨s, hs.trans (by simp [L]; omega), htot⟩
    let instΓ0 : Fintype (sD βΓ 0) := inferInstanceAs (Fintype (Bool ⊕ (βΓ ⊕ βΓ)))
    have hmi : List.map (Equiv.refl (Bool ⊕ (βΓ ⊕ βΓ))).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl βΓ).invFun (if b then y₁ else y₂) =
        if b then y₁ else y₂ := List.map_id _
    dsimp only [id_eq]; rw [hL, hmi, hmo]
    exact TM2OutputsInTime.mono (@f7 (Fin 3) _ _ 0 2 (sD βΓ) instΓ0
      (Fin 3) _ 0 (Bool × Option (Bool ⊕ (βΓ ⊕ βΓ))) _ (false, none) prog L (if b then y₁ else y₂)
      (2 * L.length + 3) (je βΓ (some 0) false L [] [])
      (je βΓ none false [] [] (if b then y₁ else y₂))
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [exact (hi rfl).elim; rfl; rfl]⟩
      ⟨rfl, rfl, rfl, fun i hi ↦ by fin_cases i <;> [rfl; rfl; exact (hi rfl).elim]⟩ hev)
      (by simp [L, rest])

noncomputable def BZ {β : Type} {eb : β → List Bool} {f : List Bool → β}
    {Λ : Type} [Fintype Λ] (main : Λ) (prog : Λ → TM2.Stmt (fun _ : Bool ↦ Bool) Λ (Option Bool))
    (c : ℕ)
    (h : ∀ L, ∃ s ≤ L.length + c,
      (flip bind (TM2.step prog))^[s] (some ⟨some main, none, fun | false => L | true => []⟩) =
        some ⟨none, none, fun | false => [] | true => eb (f L)⟩) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) eb f where
  tm := { K := Bool, k₀ := false, k₁ := true, Γ := fun _ ↦ Bool, Λ := Λ, main := main,
          σ := Option Bool, initialState := none, m := prog }
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.X + Polynomial.C c
  outputsFun L := by
    have hmi : List.map (Equiv.refl Bool).invFun L = L := List.map_id L
    have hmo : List.map (Equiv.refl Bool).invFun (eb (f L)) = eb (f L) := List.map_id _
    dsimp only [id_eq]; rw [hmi, hmo]
    exact TM2OutputsInTime.mono
      (f7 false true (fun _ ↦ Bool) Λ main (Option Bool) none prog L (eb (f L))
        (L.length + c) ⟨some main, none, fun | false => L | true => []⟩
        ⟨none, none, fun | false => [] | true => eb (f L)⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [exact (hk rfl).elim; rfl]⟩
        ⟨rfl, rfl, rfl, fun k hk ↦ by cases k <;> [rfl; exact (hk rfl).elim]⟩ (h L)) (by simp)

def wR : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ o ↦ o)
      (.push true (fun o ↦ o.getD false) (.load (fun _ ↦ none) (.goto fun _ ↦ true)))
  | true => .pop false (fun _ o ↦ o) (.branch Option.isSome
      (.load (fun _ ↦ none) (.goto fun _ ↦ true)) (.load (fun _ ↦ none) .halt))

noncomputable def vh :
    TM2ComputableInPolyTime (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  BZ false wR 2 fun L ↦ by
    let cfg (l : Option Bool) (u v : List Bool) :
        TM2.Cfg (fun _ : Bool ↦ Bool) Bool (Option Bool) := ⟨l, none, fun | false => u | true => v⟩
    have hdrain : ∀ u : List Bool, ∃ s ≤ u.length + 1,
        (flip bind (TM2.step wR))^[s] (some (cfg (some true) u [L.headD false])) =
          some (cfg none [] [L.headD false]) := fun u ↦ by
      induction u with
      | nil => exact k7 (congrArg some (bT rfl rfl fun k ↦ by cases k <;> rfl))
      | cons _ _ ih =>
        rw [List.length_cons, Nat.add_right_comm]
        exact kB ih (congrArg some (bT rfl rfl fun k ↦ by cases k <;> rfl))
    have h0 : TM2.step wR (cfg (some false) L []) =
        some (cfg (some true) L.tail [L.headD false]) :=
      congrArg some (bT rfl rfl fun k ↦ by cases L <;> cases k <;> rfl)
    rcases aW h0 (hdrain L.tail) with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

def Dk : Unit → TM2.Stmt (fun _ : Bool ↦ Bool) Unit (Option Bool)
  | () => gQ false true id id id none () none (some false)

noncomputable def tK :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      List.reverse :=
  BZ () Dk 1 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have htr := c8 Dk false true (by decide) id id id none
      (fun _ ↦ rfl) rfl () none (some false) (fun _ ↦ rfl) rfl e L []
    rw [List.map_id, List.append_nil] at htr
    rw [show (Function.update (Function.update e false L) true []) = (fun | false => L | true => [])
      from funext fun | false => rfl | true => rfl,
      show (Function.update (Function.update e false []) true L.reverse) =
        (fun | false => [] | true => L.reverse) from funext fun | false => rfl | true => rfl] at htr
    exact htr

def tZ : Bool → TM2.Stmt (fun _ : Bool ↦ Bool) Bool (Option Bool)
  | false => .pop false (fun _ _ ↦ none) (.goto fun _ ↦ true)
  | true => gQ false true id id id none true none (some false)

noncomputable def tL :
    TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) :=
  BZ false tZ 2 fun L ↦ by
    let e : ∀ _ : Bool, List Bool := fun _ ↦ []
    have h0 : TM2.step tZ ⟨some false, none, fun | false => L | true => []⟩ =
        some ⟨some true, none, Function.update (Function.update e false L.tail) true []⟩ :=
      congrArg some (bT rfl rfl fun k ↦ by cases k <;> rfl)
    have h1 := c8 tZ false true (by decide) id id id none
      (fun _ ↦ rfl) rfl true none (some false) (fun _ ↦ rfl) rfl e L.tail []
    rw [List.map_id, List.append_nil,
      show (Function.update (Function.update e false []) true L.tail.reverse) =
        (fun | false => [] | true => L.tail.reverse)
        from funext fun | false => rfl | true => rfl] at h1
    rcases aW h0 h1 with ⟨s, hs, hev⟩
    exact ⟨s, hs.trans (by have := List.length_tail (l := L); omega), hev⟩

abbrev Ec (K : Type) := K ⊕ Fin 8

abbrev rO (Λ : Type) := Λ ⊕ Fin 11

abbrev rP {K : Type} (Γ : K → Type) (αΓ : Type) : Ec K → Type
  | .inl k => Γ k | .inr 0 => (αΓ ⊕ Unit) ⊕ Bool | .inr 1 | .inr 2 => αΓ
  | .inr 3 | .inr 4 | .inr 5 => Unit | .inr 6 | .inr 7 => Bool

abbrev p8 (αΓ Γ₀ : Type) := Option (((αΓ ⊕ Unit) ⊕ Bool) ⊕ Γ₀)

def jN {K : Type} {Γ : K → Type} {αΓ : Type}
    (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xRev xFwd : List αΓ)
    (nRem nIdx nTmp : ℕ) (stRev out : List Bool) : ∀ k' : Ec K, List (rP Γ αΓ k')
  | .inl k => ms k | .inr 0 => u₀ | .inr 1 => xRev | .inr 2 => xFwd
  | .inr 3 => List.replicate nRem () | .inr 4 => List.replicate nIdx ()
  | .inr 5 => List.replicate nTmp () | .inr 6 => stRev | .inr 7 => out

def dD {K : Type} {Γ : K → Type} {Λ σ αΓ : Type} (k₀ : K) (v₀ : σ)
    (l : Option (rO Λ)) (ms : ∀ k : K, List (Γ k)) (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool))
    (xRev xFwd : List αΓ) (nRem nIdx nTmp : ℕ) (stRev out : List Bool) :
    TM2.Cfg (rP Γ αΓ) (rO Λ) (σ × p8 αΓ (Γ k₀)) :=
  ⟨l, (v₀, none), jN ms u₀ xRev xFwd nRem nIdx nTmp stRev out⟩

def eW {K : Type} {Γ : K → Type} {Λ σ : Type} (k₀ k₁ : K) (main : Λ) (v₀ : σ)
    (m : Λ → TM2.Stmt Γ Λ σ) (αΓ : Type)
    (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ) :
    rO Λ → TM2.Stmt (rP Γ αΓ) (rO Λ) (σ × p8 αΓ (Γ k₀))
  | .inl l => jq Sum.inl Sum.inl (some (.inr 7)) Prod.fst (fun s v ↦ (v, s.2)) (m l)
  | .inr l =>
    let go (i : Fin 11) := TM2.Stmt.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inr i)
    match l with
    | 0 => match aOpt with
      | none => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
            (.push (.inr 3) (fun _ ↦ ()) (go 0))
            (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
              (go 0))) (go 1))
      | some d => .pop (.inr 0) (fun _ o ↦ (v₀, o.map Sum.inl)) (.branch (fun s ↦ s.2.isSome)
          (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inl _))) => true | _ => false)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 0))
            (.branch (fun s ↦ match s.2 with | some (.inl (.inl (.inr _))) => true | _ => false)
              (.push (.inr 3) (fun _ ↦ ()) (go 0))
              (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false)
                (go 0)))) (go 1))
    | 1 => .pop (.inr 3) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 2) (go 8))
    | 2 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inr (inA.symm (.inr b))))
        (.branch (fun s ↦ match s.2 with | some (.inr _) => true | _ => false)
          (.push (.inl k₀)
            (fun s ↦ match s.2 with | some (.inr z) => z | _ => inA.symm (.inr false)) (go 2))
          (go 3))
    | 3 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 5) (fun _ ↦ ()) (.push (.inl k₀) (fun _ ↦ inA.symm (.inl (.inr ()))) (go 3)))
          (.push (.inr 5) (fun _ ↦ ()) (go 4)))
    | 4 => .pop (.inr 5) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (.push (.inr 4) (fun _ ↦ ()) (go 4)) (go 5))
    | 5 => match aOpt with
      | none => .goto fun _ ↦ .inr 6
      | some d => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 2) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (.push (.inl k₀) (fun s ↦ inA.symm (.inl (.inl
                  (match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)))) (go 5)))
            (go 6))
    | 6 => match aOpt with
      | none => .goto fun _ ↦ .inl main
      | some d => .pop (.inr 2) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
          (.branch (fun s ↦ s.2.isSome)
            (.push (.inr 1) (fun s ↦ match s.2 with | some (.inl (.inl (.inl a))) => a | _ => d)
              (go 6))
            (.load (fun _ ↦ (v₀, none)) (.goto fun _ ↦ .inl main)))
    | 7 => .pop (.inl k₁) (fun _ o ↦ (v₀, o.map fun z ↦ .inl (.inr (outA z))))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 6) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 7))
          (go 1))
    | 8 => .pop (.inr 1) (fun _ o ↦ (v₀, o.map fun a ↦ .inl (.inl (.inl a))))
        (.branch (fun s ↦ s.2.isSome) (go 8) (go 9))
    | 9 => .pop (.inr 4) (fun _ o ↦ (v₀, o.map fun u ↦ .inl (.inl (.inr u))))
        (.branch (fun s ↦ s.2.isSome) (go 9) (go 10))
    | 10 => .pop (.inr 6) (fun _ o ↦ (v₀, o.map fun b ↦ .inl (.inr b)))
        (.branch (fun s ↦ s.2.isSome)
          (.push (.inr 7) (fun s ↦ match s.2 with | some (.inl (.inr b)) => b | _ => false) (go 10))
          (.load (fun _ ↦ (v₀, none)) .halt))

section JG

variable {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ αΓ : Type}
  (k₀ k₁ : K) (main : Λ) (v₀ : σ) (progM : Λ → TM2.Stmt Γ Λ σ)
  (inA : Γ k₀ ≃ (αΓ ⊕ Unit) ⊕ Bool) (outA : Γ k₁ ≃ Bool) (aOpt : Option αΓ)

lemma Fn (u₀ : List ((αΓ ⊕ Unit) ⊕ Bool)) (xr : List αΓ) (nr : ℕ)
    (sr : List Bool) (haOpt : ∀ _ : αΓ, aOpt.isSome) :
    ∃ s ≤ u₀.length + 1,
      (flip bind (TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (dD k₀ v₀ (some (.inr 0)) (fun _ ↦ []) u₀ xr [] nr 0 0 sr [])) =
        some (dD k₀ v₀ (some (.inr 1)) (fun _ ↦ []) []
          ((u₀.filterMap fun | .inl (.inl a) => some a | _ => none).reverse ++ xr) []
          (nr + (u₀.filter fun | .inl (.inr _) => true | _ => false).length) 0 0
          ((u₀.filterMap fun | .inr b => some b | _ => none).reverse ++ sr) []) := by
  let c (l : Option (rO Λ)) (u : List ((αΓ ⊕ Unit) ⊕ Bool)) (x : List αΓ) (n : ℕ)
      (s : List Bool) : TM2.Cfg (rP Γ αΓ) (rO Λ) (σ × p8 αΓ (Γ k₀)) :=
    dD k₀ v₀ l (fun _ ↦ []) u x [] n 0 0 s []
  have hnil : ∀ x n s, TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) [] x n s) = some (c (some (.inr 1)) [] x n s) := fun _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (bT rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hun : ∀ cs x n s, TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inr ()) :: cs) x n s) =
      some (c (some (.inr 0)) cs x (n + 1) s) := fun _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (bT rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [c, eW, dD, jN, TM2.stepAux,
          List.replicate_succ])
  have hbo : ∀ b cs x n s, TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inr b :: cs) x n s) =
      some (c (some (.inr 0)) cs x n (b :: s)) := fun _ _ _ _ _ ↦ by
    cases aOpt <;> exact congrArg some (bT rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  have hal : ∀ a cs x n s, TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (c (some (.inr 0)) (.inl (.inl a) :: cs) x n s) =
      some (c (some (.inr 0)) cs (a :: x) n s) := fun a _ _ _ _ ↦ by
    rcases ha : aOpt with _ | d
    · have := haOpt a; rw [ha] at this; cases this
    · exact congrArg some (bT rfl rfl fun | .inl _ => rfl | .inr j => by fin_cases j <;> rfl)
  induction u₀ generalizing xr nr sr with
  | nil => exact k7 (hnil xr nr sr)
  | cons ch cs ih =>
    rw [List.length_cons, Nat.add_right_comm]
    rcases ch with (a | ⟨⟩) | b
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact aW (hal a cs xr nr sr) (ih (a :: xr) nr sr)
    · simp only [List.filterMap_cons, List.filter_cons, ↓reduceIte, List.length_cons]
      rw [show nr + ((cs.filter fun | .inl (.inr _) => true | _ => false).length + 1) =
        (nr + 1) + (cs.filter fun | .inl (.inr _) => true | _ => false).length by omega]
      exact aW (hun cs xr nr sr) (ih xr (nr + 1) sr)
    · simp only [List.filterMap_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.filter_cons, Bool.false_eq_true, ↓reduceIte]
      exact aW (hbo b cs xr nr sr) (ih xr nr (b :: sr))

lemma Bq (xr : List αΓ) (m k : ℕ) (st : List Bool) (acc : List (Γ k₀)) :
    ∃ s ≤ st.length + 1,
      (flip bind (TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (dD k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k 0 st [])) =
        some (dD k₀ v₀ (some (.inr 3))
          (Function.update (fun _ ↦ []) k₀ (st.reverse.map (inA.symm ∘ Sum.inr) ++ acc))
          [] xr [] m k 0 [] []) := by
  induction st generalizing acc with
  | nil => exact k7 (congrArg some (bT rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | cons b _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    exact kB (ih (inA.symm (.inr b) :: acc)) (congrArg some (bT rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [eW, dD, jN, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> rfl))

lemma Dx (xr : List αΓ) (m k t : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ k + 1,
      (flip bind (TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (dD k₀ v₀ (some (.inr 3)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr [] m k t [] [])) =
        some (dD k₀ v₀ (some (.inr 4))
          (Function.update (fun _ ↦ []) k₀
            (List.replicate k (inA.symm (.inl (.inr ()))) ++ acc))
          [] xr [] m 0 (t + k + 1) [] []) := by
  induction k generalizing t acc with
  | zero => exact k7 (congrArg some (bT rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [eW, dD, jN, TM2.stepAux,
          List.replicate_succ]))
  | succ k ih =>
    rw [Nat.add_right_comm, show t + (k + 1) + 1 = (t + 1) + k + 1 by omega]
    have hrec := ih (t + 1) (inA.symm (.inl (.inr ())) :: acc)
    rw [show List.replicate k (inA.symm (.inl (.inr ()))) ++ inA.symm (.inl (.inr ())) :: acc =
        List.replicate (k + 1) (inA.symm (.inl (.inr ()))) ++ acc by
      rw [← List.singleton_append, ← List.append_assoc, ← List.replicate_succ',
        List.replicate_succ]] at hrec
    exact kB hrec (congrArg some (bT rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [eW, dD, jN, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [eW, dD, jN, TM2.stepAux,
          List.replicate_succ]))

lemma CY (ms : ∀ k : K, List (Γ k)) (xr : List αΓ) (m t i : ℕ) :
    ∃ s ≤ t + 1,
      (flip bind (TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (dD k₀ v₀ (some (.inr 4)) ms [] xr [] m i t [] [])) =
        some (dD k₀ v₀ (some (.inr 5)) ms [] xr [] m (i + t) 0 [] []) := by
  induction t generalizing i with
  | zero => exact k7 (congrArg some (bT rfl rfl fun
      | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  | succ t ih =>
    rw [Nat.add_right_comm, show i + (t + 1) = (i + 1) + t by omega]
    exact kB (ih (i + 1)) (congrArg some (bT rfl rfl fun
      | .inl _ => rfl
      | .inr j => by fin_cases j <;> simp [eW, dD, jN, TM2.stepAux,
          List.replicate_succ]))

lemma Fo (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (xr xf : List αΓ) (m k : ℕ) (acc : List (Γ k₀)) :
    ∃ s ≤ xr.length + 1,
      (flip bind (TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (dD k₀ v₀ (some (.inr 5)) (Function.update (fun _ ↦ []) k₀ acc)
          [] xr xf m k 0 [] [])) =
        some (dD k₀ v₀ (some (.inr 6))
          (Function.update (fun _ ↦ []) k₀
            (xr.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc))
          [] [] (xr.reverse ++ xf) m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xr with
    | nil => exact k7 (congrArg some (bT rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xr generalizing xf acc with
    | nil => exact k7 (congrArg some (bT rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.map_append, List.append_assoc, List.map_cons, List.map_nil,
        List.singleton_append]
      exact kB (ih (a :: xf) (inA.symm (.inl (.inl a)) :: acc))
        (congrArg some (bT rfl rfl fun
          | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
              simp [eW, dD, jN, TM2.stepAux, *]
          | .inr j => by fin_cases j <;> rfl))

lemma Ed (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (ms : ∀ k : K, List (Γ k)) (xr xf : List αΓ) (m k : ℕ) :
    ∃ s ≤ xf.length + 1,
      (flip bind (TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (dD k₀ v₀ (some (.inr 6)) ms [] xr xf m k 0 [] [])) =
        some (dD k₀ v₀ (some (.inl main)) ms [] (xf.reverse ++ xr) [] m k 0 [] []) := by
  rcases ha : aOpt with _ | d
  · cases xf with
    | nil => exact k7 (congrArg some (bT rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ => have := haOpt a; rw [ha] at this; cases this
  · induction xf generalizing xr with
    | nil => exact k7 (congrArg some (bT rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons a _ ih =>
      rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact kB (ih (a :: xr)) (congrArg some (bT rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))

lemma Ac (xr : List αΓ) (m k : ℕ) (u : List (Γ k₁)) (acc : List Bool) :
    ∃ s ≤ u.length + 1,
      (flip bind (TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (dD k₀ v₀ (some (.inr 7)) (Function.update (fun _ ↦ []) k₁ u)
          [] xr [] m k 0 acc [])) =
        some (dD k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
          [] xr [] m k 0 (u.reverse.map outA ++ acc) []) := by
  induction u generalizing acc with
  | nil =>
    refine k7 ?_
    change some (TM2.stepAux (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [eW, dD, jN, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (bT rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [jN, *]
      | .inr j => by fin_cases j <;> rfl)
  | cons z _ ih =>
    rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.map_append,
      List.append_assoc, List.map_cons, List.map_nil, List.singleton_append]
    refine kB (ih (outA z :: acc)) ?_
    change some (TM2.stepAux (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt (.inr 7)) _ _) = _
    dsimp only [eW, dD, jN, TM2.stepAux]; rw [Function.update_self]
    exact congrArg some (bT rfl rfl fun
      | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;> simp [jN, *]
      | .inr j => by fin_cases j <;> rfl)

lemma Dz (xr : List αΓ) (k : ℕ) (st : List Bool) :
    ∃ s ≤ xr.length + k + st.length + 3,
      (flip bind (TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (dD k₀ v₀ (some (.inr 8)) (fun _ ↦ []) [] xr [] 0 k 0 st [])) =
        some (dD k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] st.reverse) := by
  let p := eW k₀ k₁ main v₀ progM αΓ inA outA aOpt
  let c (l : Option (rO Λ)) (x : List αΓ) (n : ℕ) (u o : List Bool) :
      TM2.Cfg (rP Γ αΓ) (rO Λ) (σ × p8 αΓ (Γ k₀)) :=
    dD k₀ v₀ l (fun _ ↦ []) [] x [] 0 n 0 u o
  have h8 : ∀ u : List αΓ, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 8)) u k st [])) =
        some (c (some (.inr 9)) [] k st []) := fun u ↦ by
    induction u with
    | nil => exact k7 (congrArg some (bT rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons _ _ ih =>
      rw [List.length_cons, Nat.add_right_comm]
      exact kB ih (congrArg some (bT rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h9 : ∀ n : ℕ, ∃ s ≤ n + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 9)) [] n st [])) =
        some (c (some (.inr 10)) [] 0 st []) := fun n ↦ by
    induction n with
    | zero => exact k7 (congrArg some (bT rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ _ ih =>
      rw [Nat.add_right_comm]
      exact kB ih (congrArg some (bT rfl rfl fun
        | .inl _ => rfl
        | .inr j => by fin_cases j <;> simp [p, c, eW, dD, jN, TM2.stepAux,
            List.replicate_succ]))
  have h10 : ∀ u acc : List Bool, ∃ s ≤ u.length + 1,
      (flip bind (TM2.step p))^[s] (some (c (some (.inr 10)) [] 0 u acc)) =
        some (c none [] 0 [] (u.reverse ++ acc)) := fun u ↦ by
    induction u with
    | nil => intro _; exact k7 (congrArg some (bT rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | cons b _ ih =>
      intro acc; rw [List.length_cons, Nat.add_right_comm, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      exact kB (ih (b :: acc)) (congrArg some (bT rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
  have h10s := h10 st []; rw [List.append_nil] at h10s
  rcases bR (bR (h8 xr) (h9 k)) h10s with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

lemma B3 (haOpt : ∀ _ : αΓ, aOpt.isSome)
    (L : List αΓ) (m k : ℕ) (sk : List Bool) :
    let inStep :=
      (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
        sk.map Sum.inr).map inA.symm
    ∃ s ≤ 2 * L.length + 2 * k + sk.length + 7,
      (flip bind (TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)))^[s]
        (some (dD k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0
          sk.reverse [])) =
        some (dD k₀ v₀ (some (.inl main)) (Function.update (fun _ ↦ []) k₀ inStep)
          [] L.reverse [] m (k + 1) 0 [] []) := by
  intro inStep
  have hs1 : TM2.step (eW k₀ k₁ main v₀ progM αΓ inA outA aOpt)
      (dD k₀ v₀ (some (.inr 1)) (fun _ ↦ []) [] L.reverse [] (m + 1) k 0 sk.reverse []) =
      some (dD k₀ v₀ (some (.inr 2)) (Function.update (fun _ ↦ []) k₀ [])
        [] L.reverse [] m k 0 sk.reverse []) :=
    congrArg some (bT rfl rfl fun
      | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
          simp [eW, dD, jN, TM2.stepAux, List.replicate_succ, *]
      | .inr j => by fin_cases j <;> simp [eW, dD, jN, TM2.stepAux,
          List.replicate_succ])
  have hp2 := Bq k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k sk.reverse []
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hp2
  have hp3 := Dx k₀ k₁ main v₀ progM inA outA aOpt L.reverse m k 0
    (sk.map (inA.symm ∘ Sum.inr))
  rw [Nat.zero_add] at hp3
  let acc3 := List.replicate k (inA.symm (.inl (.inr ()))) ++ sk.map (inA.symm ∘ Sum.inr)
  have hp4 := CY k₀ k₁ main v₀ progM inA outA aOpt
    (Function.update (fun _ ↦ []) k₀ acc3) L.reverse m (k + 1) 0
  rw [Nat.zero_add] at hp4
  have hp5 := Fo k₀ k₁ main v₀ progM inA outA aOpt haOpt L.reverse [] m (k + 1) acc3
  have hin : L.reverse.reverse.map (inA.symm ∘ Sum.inl ∘ Sum.inl) ++ acc3 = inStep := by
    simp [inStep, acc3, List.map_append, List.map_map, List.append_assoc, Function.comp_def]
  rw [hin, List.reverse_reverse, List.append_nil, List.length_reverse] at hp5
  have hp6 := Ed k₀ k₁ main v₀ progM inA outA aOpt haOpt
    (Function.update (fun _ ↦ []) k₀ inStep) [] L m (k + 1)
  rw [List.append_nil] at hp6
  rcases aW hs1 (bR (bR (bR
    (bR hp2 hp3) hp4) hp5) hp6) with ⟨s, hs, h⟩
  exact ⟨s, hs.trans (by omega), h⟩

end JG

noncomputable def vH {α αΓ : Type} [Fintype αΓ]
    {ea : α → List αΓ} (bound : α → ℕ) (init : α → List Bool)
    {step : (α × ℕ) × List Bool → List Bool}
    (Mstep : TM2ComputableInPolyTime
      (aR (aR ea Computability.aF) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (d8 step init x j).length ≤ S.eval (ea x).length) :
    TM2ComputableInPolyTime
      (fun x ↦ aR (aR ea Computability.aF)
        (id : List Bool → List Bool) ((x, bound x), init x))
      (id : List Bool → List Bool) (fun x ↦ d8 step init x (bound x)) := by
  let _ := Mstep.tm.kDecidableEq; let _ := Mstep.tm.kFin
  let _ := Mstep.tm.ΛFin; let _ := Mstep.tm.σFin; let _ := Mstep.tm.Γk₀Fin
  let k₀ := Mstep.tm.k₀; let k₁ := Mstep.tm.k₁; let main := Mstep.tm.main
  let v₀ := Mstep.tm.initialState; let pm := Mstep.tm.m
  let inA := Mstep.inputAlphabet; let outA := Mstep.outputAlphabet
  let prog := eW k₀ k₁ main v₀ pm αΓ inA outA (dV αΓ)
  let pIter : Polynomial ℕ := Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * S + Polynomial.C 9 +
    Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)
  let pTime : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) + Polynomial.X * pIter +
    (Polynomial.C 2 * Polynomial.X + S + Polynomial.C 4)
  refine
    { tm := { K := Ec Mstep.tm.K, k₀ := .inr 0, k₁ := .inr 7, Γ := rP Mstep.tm.Γ αΓ,
              Λ := rO Mstep.tm.Λ, main := .inr 0,
              σ := Mstep.tm.σ × p8 αΓ (Mstep.tm.Γ k₀), initialState := (v₀, none),
              Γk₀Fin := inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool)), m := prog }
      inputAlphabet := Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool), outputAlphabet := Equiv.refl Bool
      time := pTime, outputsFun := fun x ↦ ?_ }
  let L := ea x; let B := bound x; let s₀ := init x
  let W := aR (aR ea Computability.aF)
    (id : List Bool → List Bool) ((x, B), s₀)
  have hN : W.length = L.length + B + s₀.length := by
    simp [W, L, B, s₀, Computability.jr]; omega
  have hS_mono : ∀ j ≤ B, (d8 step init x j).length ≤ S.eval W.length := fun j hj ↦
    (hS x j hj).trans (S.mJ (by change L.length ≤ W.length; omega))
  have hp0 := Fn k₀ k₁ main v₀ pm inA outA (dV αΓ) W [] 0 [] eo
  have hW_x : (W.filterMap fun | .inl (.inl a) => some a | _ => none) = L := by
    simp [W, L, e6, Computability.aF, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  have hW_b : (W.filter fun | .inl (.inr _) => true | _ => false).length = B := by
    simp [W, e6, Computability.aF, List.map_append, List.map_map,
      List.filter_append, List.filter_map, Function.comp_def]
  have hW_s : (W.filterMap fun | .inr b => some b | _ => none) = s₀ := by
    simp [W, e6, Computability.aF, List.map_append, List.map_map,
      List.filterMap_append, List.filterMap_map, Function.comp_def]
  rw [List.append_nil, List.append_nil, Nat.zero_add, hW_x, hW_b, hW_s] at hp0
  have hOneIter : ∀ (k m : ℕ), k + (m + 1) = B →
      ∃ s ≤ pIter.eval W.length,
        (flip bind (TM2.step prog))^[s]
          (some (dD k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] (m + 1) k 0 (d8 step init x k).reverse [])) =
          some (dD k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m (k + 1) 0 (d8 step init x (k + 1)).reverse []) := by
    intro k m hkm
    let sk := d8 step init x k; let sk1 := d8 step init x (k + 1)
    let inStep : List (Mstep.tm.Γ k₀) :=
      (aR (aR ea Computability.aF) (id : List Bool → List Bool)
        ((x, k), sk)).map inA.invFun
    let outStep : List (Mstep.tm.Γ k₁) := sk1.map outA.invFun
    have hprep := B3 k₀ k₁ main v₀ pm inA outA (dV αΓ)
      eo L m k sk
    have hin_eq :
        (L.map (Sum.inl ∘ Sum.inl) ++ (List.replicate k ()).map (Sum.inl ∘ Sum.inr) ++
          sk.map Sum.inr).map inA.symm = inStep := by
      simp [inStep, L, e6, Computability.aF, List.map_append,
        List.map_map, Function.comp_def]
    dsimp only at hprep; rw [hin_eq] at hprep
    let mkStk : (∀ j, List (Mstep.tm.Γ j)) → ∀ k', List (rP Mstep.tm.Γ αΓ k') :=
      fun S ↦ jN S [] L.reverse [] m (k + 1) 0 [] []
    let initM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := initList Mstep.tm inStep
    let haltM : TM2.Cfg Mstep.tm.Γ Mstep.tm.Λ Mstep.tm.σ := haltList Mstep.tm outStep
    rw [show dD k₀ v₀ (some (.inl main))
          (Function.update (fun _ ↦ []) k₀ inStep) [] L.reverse [] m (k + 1) 0 [] [] =
        dN Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM from
      bT rfl rfl fun
        | .inl j => by by_cases hj : j = k₀ <;> [subst hj; skip] <;>
            simp [dN, mkStk, initM, initList, dD, jN, k₀, *]
        | .inr j => by fin_cases j <;> rfl] at hprep
    have hout := Mstep.outputsFun ((x, k), sk)
    have hrun : ∃ s ≤ Mstep.time.eval
        (aR (aR ea Computability.aF) (id : List Bool → List Bool)
          ((x, k), sk)).length,
        (flip bind (TM2.step prog))^[s]
          (some (dN Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk initM)) =
          some (dN Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM) :=
      ⟨hout.steps, hout.steps_le_m, nF Sum.inl Sum.inl (some (.inr 7))
        Prod.fst (fun s v ↦ (v, s.2)) (fun v ↦ (v, none)) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
        mkStk (fun _ _ ↦ rfl)
        (fun S j u ↦ funext fun
          | .inl j' => by
            by_cases hj : j' = j
            · subst hj; simp [mkStk, jN]
            · rw [Function.update_of_ne (a := (Sum.inl j' : Ec Mstep.tm.K))
                (a' := Sum.inl j) (fun h ↦ hj (Sum.inl.inj h))]; simp [mkStk, jN, hj]
          | .inr j' => by fin_cases j' <;> rfl)
        (pm : Mstep.tm.Λ → TM2.Stmt (fun j ↦ rP Mstep.tm.Γ αΓ (.inl j)) Mstep.tm.Λ Mstep.tm.σ)
        prog (fun _ ↦ rfl) hout.steps (by exact hout.evals_in_steps)⟩
    rw [show dN Sum.inl Sum.inl (some (.inr 7)) (fun v ↦ (v, none)) mkStk haltM =
        dD k₀ v₀ (some (.inr 7))
          (Function.update (fun _ ↦ []) k₁ outStep) [] L.reverse [] m (k + 1) 0 [] [] from
      bT rfl rfl fun
        | .inl j => by by_cases hj : j = k₁ <;> [subst hj; skip] <;>
            simp [dN, mkStk, haltM, haltList, dD, jN, k₁, *]
        | .inr j => by fin_cases j <;> rfl] at hrun
    have hp7 := Ac k₀ k₁ main v₀ pm inA outA (dV αΓ)
      L.reverse m (k + 1) outStep []
    rw [show outStep.reverse.map outA ++ [] = sk1.reverse by
      simp [outStep, ← List.map_reverse]] at hp7
    rcases bR (bR hprep hrun) hp7 with ⟨s, hs, h⟩
    have hsk_le : sk.length ≤ S.eval W.length := hS_mono k (by omega)
    have hsk1_le : sk1.length ≤ S.eval W.length := hS_mono (k + 1) (by omega)
    have hout_len : outStep.length = sk1.length := by simp [outStep]
    have hMstep_time : Mstep.time.eval (aR (aR ea Computability.aF)
          (id : List Bool → List Bool) ((x, k), sk)).length ≤
        (Mstep.time.comp (Polynomial.C 2 * Polynomial.X + S)).eval W.length := by
      rw [Polynomial.eval_comp]; refine Mstep.time.mJ ?_
      simp only [lU, Computability.jr, id_eq, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      change L.length + k + sk.length ≤ 2 * W.length + S.eval W.length; omega
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pIter, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  have hLoop : ∀ (m k : ℕ), k + m = B →
      ∃ s ≤ m * pIter.eval W.length + 1,
        (flip bind (TM2.step prog))^[s]
          (some (dD k₀ v₀ (some (.inr 1)) (fun _ ↦ [])
            [] L.reverse [] m k 0 (d8 step init x k).reverse [])) =
          some (dD k₀ v₀ (some (.inr 8)) (fun _ ↦ [])
            [] L.reverse [] 0 B 0 (d8 step init x B).reverse []) := by
    intro m; induction m with
    | zero =>
      intro k hkm; obtain rfl : k = B := by omega
      rw [Nat.zero_mul, Nat.zero_add]
      refine k7 (congrArg some (bT rfl rfl fun
        | .inl _ => rfl | .inr j => by fin_cases j <;> rfl))
    | succ m ih =>
      intro k hkm
      rcases bR (hOneIter k m hkm) (ih (k + 1) (by omega)) with ⟨s, hs, h⟩
      exact ⟨s, hs.trans (by rw [Nat.add_one_mul]; omega), h⟩
  have hpClean := Dz k₀ k₁ main v₀ pm inA outA (dV αΓ)
    L.reverse B (d8 step init x B).reverse
  rw [List.reverse_reverse, List.length_reverse, List.length_reverse] at hpClean
  have hev : ∃ s ≤ pTime.eval W.length,
      (flip bind (TM2.step prog))^[s]
        (some (dD k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])) =
        some (dD k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (d8 step init x B)) := by
    rcases bR (bR hp0 (hLoop B 0 (by omega))) hpClean
      with ⟨s, hs, h⟩
    have hmul : B * pIter.eval W.length ≤ W.length * pIter.eval W.length :=
      Nat.mul_le_mul_right _ (by omega)
    have hfin : (d8 step init x B).length ≤ S.eval W.length := hS_mono B le_rfl
    refine ⟨s, hs.trans ?_, h⟩
    simp only [pTime, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]; omega
  let instΓ0 : Fintype (rP Mstep.tm.Γ αΓ (.inr 0)) :=
    inferInstanceAs (Fintype ((αΓ ⊕ Unit) ⊕ Bool))
  have hmi : List.map (Equiv.refl ((αΓ ⊕ Unit) ⊕ Bool)).invFun W = W := List.map_id W
  have hmo : List.map (Equiv.refl Bool).invFun (d8 step init x B) =
      d8 step init x B := List.map_id _
  dsimp only [id_eq]; change TM2OutputsInTime _ (List.map _ W) _ _; rw [hmi, hmo]
  exact @f7 (Ec Mstep.tm.K) _ _ (.inr 0) (.inr 7)
    (rP Mstep.tm.Γ αΓ) instΓ0 (rO Mstep.tm.Λ) _ (.inr 0)
    (Mstep.tm.σ × p8 αΓ (Mstep.tm.Γ k₀)) _ (v₀, none) prog
    W (d8 step init x B) (pTime.eval W.length)
    (dD k₀ v₀ (some (.inr 0)) (fun _ ↦ []) W [] [] 0 0 0 [] [])
    (dD k₀ v₀ none (fun _ ↦ []) [] [] [] 0 0 0 [] (d8 step init x B))
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩
    ⟨rfl, rfl, rfl, fun
      | .inl _, _ => rfl | .inr j, hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩ hev

end Turing

namespace Computability

lemma jf {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    aD (aR ea eb) ea Prod.fst := iW ea eb

lemma jg {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    aD (aR ea eb) eb Prod.snd := i6 ea eb

lemma oE {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    aD ea eb (fun _ ↦ b) := f9 ea eb b

theorem aD.of_eq {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f g : α → β} (hf : aD ea eb f) (h : ∀ x, f x = g x) :
    aD ea eb g := by have hfg : f = g := funext h; rwa [← hfg]

theorem aD.qG {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : List αΓ → List βΓ}
    (hg : aD (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g (ea x)) : aD ea eb f := by
  rcases cT.mp hg with ⟨M⟩
  exact cT.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun (ea a) }⟩

theorem oc {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    (p : αΓ → Option βΓ) :
    aD (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.filterMap p) := by
  let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite βΓ
  exact ⟨Turing.gO αΓ βΓ p⟩

theorem kV {αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] (g : αΓ → βΓ) :
    aD (id : List αΓ → List αΓ) (id : List βΓ → List βΓ) (List.map g) :=
  (oc (some ∘ g)).of_eq fun L ↦ by
    induction L with | nil => rfl | cons _ _ _ => simp

theorem aD.not {α αΓ : Type} {ea : α → List αΓ} {f : α → Bool}
    (hf : aD ea encodeBool f) :
    aD ea encodeBool (fun x ↦ !(f x)) := hf.comp ⟨Turing.yT⟩

theorem aD.and {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : aD ea encodeBool f) (hg : aD ea encodeBool g) :
    aD ea encodeBool (fun x ↦ f x && g x) :=
  (hf.prodMk hg).comp ⟨Turing.yW⟩

theorem aD.or {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : aD ea encodeBool f) (hg : aD ea encodeBool g) :
    aD ea encodeBool (fun x ↦ f x || g x) :=
  (hf.prodMk hg).comp ⟨Turing.zA⟩

theorem aD.Ip {α αΓ : Type} {ea : α → List αΓ} {f g : α → Bool}
    (hf : aD ea encodeBool f) (hg : aD ea encodeBool g) :
    aD ea encodeBool (fun x ↦ f x == g x) :=
  (hf.prodMk hg).comp ⟨Turing.kT (fun a b ↦ a == b)⟩

theorem aD.ite {α β αΓ βΓ : Type} [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {c : α → Bool} {f g : α → β}
    (hc : aD ea encodeBool c) (hf : aD ea eb f)
    (hg : aD ea eb g) :
    aD ea eb (fun x ↦ if c x then f x else g x) := by
  let _ := Fintype.ofFinite βΓ
  rcases cT.mp (hc.prodMk (hf.prodMk hg)) with ⟨Mp⟩
  let Ms := Turing.tW βΓ
  let Msel : Turing.TM2ComputableInPolyTime (aR encodeBool (aR eb eb)) eb
      (fun p : Bool × (β × β) ↦ if p.1 then p.2.1 else p.2.2) :=
    { tm := Ms.tm, inputAlphabet := Ms.inputAlphabet, outputAlphabet := Ms.outputAlphabet,
      time := Ms.time,
      outputsFun := fun ⟨b, y₁, y₂⟩ ↦ by
        have hout := Ms.outputsFun (b, (eb y₁, eb y₂))
        have heq : (if b then eb y₁ else eb y₂) = eb (if b then y₁ else y₂) := by cases b <;> rfl
        rw [heq] at hout; exact hout }
  exact cT.mpr ⟨Mp.comp Msel⟩

theorem e5 {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    aD ea aF (fun x ↦ (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.kN ea⟩

theorem jL :
    aD (aR aF aF) aF (fun p ↦ p.1 + p.2) :=
  ⟨Turing.oT⟩

theorem f8 :
    aD (aR aF aF) aF (fun p ↦ p.1 * p.2) :=
  ⟨Turing.oW⟩

theorem kO : aD aF aF Nat.succ :=
  (((dO aF).prodMk (oE 1)).comp
    jL).of_eq fun _ ↦ rfl

theorem lV {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    (q : Polynomial ℕ) : aD ea aF (fun x ↦ q.eval (ea x).length) := by
  let _ := Fintype.ofFinite αΓ; exact ⟨Turing.Gm ea q⟩

lemma qo (b : Bool) :
    aD aF (id : List Bool → List Bool) (fun n ↦ List.replicate n b) :=
  (kV (fun _ : Unit ↦ b)).qG fun n ↦ by simp [aF]

theorem gI :
    aD (aR aF aF) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  (((jf.comp (qo true)).prodMk jg).comp
    ⟨Turing.q8⟩).of_eq fun ⟨_, _⟩ ↦ by simp

theorem k9 :
    aD (aR aF aF) encodeBool
      (fun p ↦ decide (p.1 < p.2)) :=
  (((jf.comp kO).prodMk jg).comp
    gI).of_eq fun ⟨_, _⟩ ↦ rfl

theorem jO :
    aD (aR aF aF) encodeBool
      (fun p ↦ decide (p.1 = p.2)) := by
  refine (gI.and
    ((jg.prodMk jf).comp gI)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases h : a = b
  · simp [h]
  · simp only [Function.comp_apply, decide_eq_false h, Bool.and_eq_false_iff,
      decide_eq_false_iff_not]; omega

theorem oF :
    aD encodeBool (id : List Bool → List Bool) (fun b ↦ [b]) :=
  (dO (id : List Bool → List Bool)).qG fun _ ↦ rfl

theorem gT :
    aD (aR (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 ++ p.2) :=
  (kV (Sum.elim id id : Bool ⊕ Bool → Bool)).qG fun ⟨_, _⟩ ↦ by
    simp [e6, Function.comp_def]

theorem og :
    aD (aR encodeBool (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ p.1 :: p.2) :=
  (kV (Sum.elim id id : Bool ⊕ Bool → Bool)).qG fun ⟨_, _⟩ ↦ by
    simp [e6, encodeBool, Function.comp_def]

theorem kQ :
    aD (id : List Bool → List Bool) encodeBool (fun L ↦ L.headD false) :=
  ⟨Turing.vh⟩

theorem m6 :
    aD (id : List Bool → List Bool) (id : List Bool → List Bool) List.reverse :=
  ⟨Turing.tK⟩

theorem oq :
    aD (id : List Bool → List Bool) (id : List Bool → List Bool) List.tail := by
  have hrt : aD (id : List Bool → List Bool) (id : List Bool → List Bool)
      (fun L ↦ L.tail.reverse) := ⟨Turing.tL⟩
  exact (hrt.comp m6).of_eq fun L ↦ by simp

theorem lW :
    aD (aR aF encodeBool) (id : List Bool → List Bool)
      (fun p ↦ List.replicate p.1 p.2) :=
  (aD.ite jg (jf.comp (qo true))
    (jf.comp (qo false))).of_eq fun ⟨_, b⟩ ↦ by cases b <;> rfl

theorem aD.n5 {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {init : α → List Bool} {step : (α × ℕ) × List Bool → List Bool}
    (hbound : aD ea aF bound)
    (hinit : aD ea (id : List Bool → List Bool) init)
    (hstep : aD
      (aR (aR ea aF) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step)
    (S : Polynomial ℕ)
    (hS : ∀ x j, j ≤ bound x → (d8 step init x j).length ≤ S.eval (ea x).length) :
    aD ea (id : List Bool → List Bool)
      (fun x ↦ d8 step init x (bound x)) := by
  rcases cT.mp hbound with ⟨Mb⟩
  rcases cT.mp hstep with ⟨Mstep⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let ea' : α → List ((αΓ ⊕ Unit) ⊕ Bool) := fun x ↦
    aR (aR ea aF) (id : List Bool → List Bool) ((x, bound x), init x)
  have hprep : aD ea ea' id := by
    rcases cT.mp
      (((dO ea).prodMk hbound).prodMk hinit) with ⟨Mp⟩
    exact cT.mpr ⟨{ Mp with outputsFun := fun a ↦ Mp.outputsFun a }⟩
  exact hprep.comp ⟨Turing.vH bound init Mstep S hS⟩

theorem aD.exists_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : aD ea aF bound)
    (hP : aD (aR ea aF) encodeBool P) :
    aD ea encodeBool (fun x ↦ (List.range (bound x)).any (fun i ↦ P (x, i))) := by
  rcases cT.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ [p.2.headD false || P p.1]
  have hinv : ∀ x k, d8 step (fun _ ↦ [false]) x k =
      [(List.range k).any (fun i ↦ P (x, i))] := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [m9, ih]; simp [step, List.range_succ]
  have hiter := hbound.n5 (oE [false]) (step := step)
    (((jg.comp kQ).or (jf.comp hP)).comp
      oF)
    (Polynomial.C 1) fun x j _ ↦ by rw [hinv x j]; simp
  exact (hiter.comp kQ).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x)]; rfl

theorem aD.forall_lt {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : aD ea aF bound)
    (hP : aD (aR ea aF) encodeBool P) :
    aD ea encodeBool (fun x ↦ (List.range (bound x)).all (fun i ↦ P (x, i))) :=
  (hbound.exists_lt hP.not).not.of_eq fun x ↦ by
    induction bound x with | zero => rfl | succ k ih => simp [List.range_succ, ih]

theorem aD.oG {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {P : α × ℕ → Bool}
    (hbound : aD ea aF bound)
    (hP : aD (aR ea aF) encodeBool P) :
    aD ea aF
      (fun x ↦ ((List.range (bound x)).filter (fun i ↦ P (x, i))).length) := by
  rcases cT.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ if P p.1 then true :: p.2 else p.2
  have hinv : ∀ x k, (d8 step (fun _ ↦ []) x k).length =
      ((List.range k).filter (fun i ↦ P (x, i))).length := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [m9]; cases h : P (x, k) <;> simp [step, h, ih, List.range_succ]
  rcases hbound.kH with ⟨B, hB⟩
  have hiter := hbound.n5 (oE []) (step := step)
    (aD.ite (jf.comp hP)
      (((oE true).prodMk jg).comp og) jg) B fun x j hj ↦ by
    rw [hinv x j]; exact (List.length_filter_le _ _).trans (by
      simp only [List.length_range]; exact hj.trans (by simpa [jr] using hB x))
  exact (hiter.comp (e5 (id : List Bool → List Bool))).of_eq
    fun x ↦ hinv x (bound x)

theorem aD.y4 {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → Bool}
    (hbound : aD ea aF bound)
    (hf : aD (aR ea aF) encodeBool f) :
    aD ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (bound x)).map (fun i ↦ f (x, i))) := by
  rcases cT.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ f p.1 :: p.2
  have hinv : ∀ x k, d8 step (fun _ ↦ []) x k =
      ((List.range k).map (fun i ↦ f (x, i))).reverse := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [m9, ih]; simp [step, List.range_succ]
  rcases hbound.kH with ⟨B, hB⟩
  have hiter := hbound.n5 (oE []) (step := step)
    (((jf.comp hf).prodMk jg).comp og) B fun x j hj ↦ by
    rw [hinv x j]; simp only [List.length_reverse, List.length_map, List.length_range]
    exact hj.trans (by simpa [jr] using hB x)
  exact (hiter.comp m6).of_eq fun x ↦ by
    dsimp only [Function.comp_apply]; rw [hinv x (bound x), List.reverse_reverse]

theorem aD.ow {α αΓ : Type} {ea : α → List αΓ}
    {bound : α → ℕ} {f : α × ℕ → List Bool}
    (hbound : aD ea aF bound)
    (hf : aD (aR ea aF) (id : List Bool → List Bool) f) :
    aD ea (id : List Bool → List Bool)
      (fun x ↦ (List.range (bound x)).flatMap (fun i ↦ f (x, i))) := by
  rcases cT.mp hbound with ⟨Mb⟩
  let _ := Mb.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ Mb.inputAlphabet
  let step : (α × ℕ) × List Bool → List Bool := fun p ↦ p.2 ++ f p.1
  have hinv : ∀ x k, d8 step (fun _ ↦ []) x k =
      (List.range k).flatMap (fun i ↦ f (x, i)) := fun x k ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [m9, ih]; simp [step, List.range_succ]
  rcases hbound.kH with ⟨Bb, hBb⟩
  rcases hf.kH with ⟨Bf, hBf⟩
  let C : Polynomial ℕ := Bf.comp (Polynomial.X + Bb)
  have hlen : ∀ x j, j ≤ bound x →
      ((List.range j).flatMap (fun i ↦ f (x, i))).length ≤ j * C.eval (ea x).length := fun x j ↦ by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj; simp only [List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append]
      have h1 := ih (by omega)
      have hbf := hBf (x, j); simp only [id_eq, lU, jr] at hbf
      have hbi : j ≤ Bb.eval (ea x).length :=
        (by omega : j ≤ bound x).trans (by simpa [jr] using hBb x)
      have h2 : (f (x, j)).length ≤ C.eval (ea x).length := hbf.trans (by
        simp only [C, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact Bf.mJ (by omega))
      rw [Nat.add_one_mul]; omega
  exact (hbound.n5 (oE []) (step := step)
    ((jg.prodMk (jf.comp hf)).comp gT) (Bb * C) fun x j hj ↦ by
      rw [hinv x j, Polynomial.eval_mul]
      exact (hlen x j hj).trans (Nat.mul_le_mul_right _
        (hj.trans (by simpa [jr] using hBb x)))).of_eq fun x ↦ hinv x (bound x)

theorem jM :
    aD (aR aF aF) aF (fun p ↦ p.1 - p.2) := by
  let enc := aR aF aF
  let init : ℕ × ℕ → List Bool := fun p ↦ List.replicate p.1 true
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have hinv : ∀ p k, d8 step init p k = List.replicate (p.1 - k) true := fun ⟨a, _⟩ k ↦ by
    induction k with
    | zero => simp [init]
    | succ k ih =>
      rw [m9, ih]; dsimp only [step]
      cases h : a - k with
      | zero => simp [show a - (k + 1) = 0 by omega]
      | succ m => simp [show a - (k + 1) = m by omega, List.replicate_succ]
  have hiter := jg.n5 (ea := enc) (init := init) (step := step)
    (jf.comp (qo true)) (jg.comp oq) Polynomial.X
    fun ⟨a, b⟩ j _ ↦ by
      rw [hinv (a, b) j]; simp only [enc, List.length_replicate, Polynomial.eval_X,
        lU, jr]; omega
  exact (hiter.comp (e5 (id : List Bool → List Bool))).of_eq
    fun ⟨a, b⟩ ↦ by dsimp only [Function.comp_apply]; rw [hinv (a, b) b]; simp

theorem kW :
    aD (aR (id : List Bool → List Bool) aF) encodeBool
      (fun p ↦ p.1.getD p.2 false) := by
  let enc := aR (id : List Bool → List Bool) aF
  let step : ((List Bool × ℕ) × ℕ) × List Bool → List Bool := fun p ↦ p.2.tail
  have htail_drop : ∀ (k : ℕ) (L : List Bool), (L.drop k).tail = L.drop (k + 1) := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hinv : ∀ p k, d8 step Prod.fst p k = p.1.drop k := fun ⟨L, _⟩ k ↦ by
    induction k with | zero => rfl | succ k ih => rw [m9, ih]; exact htail_drop k L
  have hdrop_head : ∀ (k : ℕ) (L : List Bool), (L.drop k).headD false = L.getD k false := fun k ↦ by
    induction k with
    | zero => intro L; cases L <;> rfl
    | succ _ ih => intro L; cases L with | nil => rfl | cons _ xs => exact ih xs
  have hiter := jg.n5 (ea := enc) (step := step) jf
    (jg.comp oq) Polynomial.X fun ⟨L, i⟩ j _ ↦ by
      rw [hinv (L, i) j]; simp only [enc, List.length_drop, Polynomial.eval_X,
        lU, id_eq, jr]; omega
  exact (hiter.comp kQ).of_eq fun ⟨L, i⟩ ↦ by
    dsimp only [Function.comp_apply]; rw [hinv (L, i) i]; exact hdrop_head i L

lemma wX (n k : ℕ) (hkn : k ≤ n) :
    ((List.range n).filter (fun i ↦ decide (i < k))).length = k := by
  induction n with
  | zero => simp [show k = 0 by omega]
  | succ n ih =>
    by_cases h : k ≤ n
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (n < k) = false by simp; omega]; simpa using ih h
    · obtain rfl : k = n + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

theorem kZ :
    aD (aR aF aF) aF (fun p ↦ p.1 / p.2) := by
  let enc := aR (aR aF aF) aF
  have ha : aD enc aF (fun q : (ℕ × ℕ) × ℕ ↦ q.1.1) := jf.comp jf
  have hb : aD enc aF (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2) := jf.comp jg
  have hpos : aD enc encodeBool (fun q : (ℕ × ℕ) × ℕ ↦ decide (0 < q.1.2)) :=
    ((oE 0).prodMk hb).comp k9
  have hle : aD enc encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ decide ((q.2 + 1) * q.1.2 ≤ q.1.1)) :=
    ((((jg.comp kO).prodMk hb).comp
      f8).prodMk ha).comp gI
  refine (jf.oG (hpos.and hle)).of_eq fun ⟨a, b⟩ ↦ ?_
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hbp : 0 < b := Nat.pos_of_ne_zero hb0
    have hpred : (fun i ↦ decide (0 < b) && decide ((i + 1) * b ≤ a)) =
        (fun i ↦ decide (i < a / b)) := funext fun i ↦ by
      simp only [hbp, decide_true, Bool.true_and, decide_eq_decide]
      exact ⟨fun h ↦ by have := (Nat.le_div_iff_mul_le hbp).mpr h; omega,
        fun h ↦ (Nat.le_div_iff_mul_le hbp).mp (by omega)⟩
    rw [hpred]; exact wX a (a / b) (Nat.div_le_self a b)

theorem uj :
    aD (aR aF aF) aF (fun p ↦ p.1 % p.2) :=
  ((jf.prodMk ((jg.prodMk kZ).comp
    f8)).comp jM).of_eq fun ⟨a, b⟩ ↦ by
      dsimp only [Function.comp_apply]; have h := Nat.div_add_mod a b; omega

theorem nI : aD aF aF Nat.sqrt := by
  let enc := aR aF aF
  have hi1 : aD enc aF (fun q : ℕ × ℕ ↦ q.2 + 1) :=
    jg.comp kO
  have hle : aD enc encodeBool
      (fun q : ℕ × ℕ ↦ decide ((q.2 + 1) * (q.2 + 1) ≤ q.1)) :=
    (((hi1.prodMk hi1).comp f8).prodMk jf).comp
      gI
  refine ((dO aF).oG hle).of_eq fun n ↦ ?_
  have hpred : (fun i ↦ decide ((i + 1) * (i + 1) ≤ n)) = (fun i ↦ decide (i < Nat.sqrt n)) :=
    funext fun i ↦ by
      simp only [decide_eq_decide]
      exact ⟨fun h ↦ by have := Nat.le_sqrt.mpr h; omega, fun h ↦ Nat.le_sqrt.mp (by omega)⟩
  dsimp only [id_eq]; rw [hpred]; exact wX n (Nat.sqrt n) (Nat.sqrt_le_self n)

end Computability

end

end N8

section OT

section N9

section

open Computability

namespace xO.Computability

theorem pD {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : aD ea (id : List Bool → List Bool) f)
    (hg : aD ea (id : List Bool → List Bool) g) :
    aD ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp gT

theorem yZ {α αΓ : Type} {ea : α → List αΓ} {fn : α → ℕ} {fb : α → Bool}
    (hfn : aD ea aF fn)
    (hfb : aD ea encodeBool fb) :
    aD ea (id : List Bool → List Bool) (fun x ↦ List.replicate (fn x) (fb x)) :=
  (hfn.prodMk hfb).comp lW

end xO.Computability

end

end N9

open Finset Function Relation

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

variable {V : Type*} [Fintype V]

variable {V W : Type*}

open Function

variable {V W : Type*}

open Finset

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

open Finset Function Relation

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

variable {V W : Type*}

variable {V : Type*}

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

section Oa

section

namespace Computability

def aZ (k : ℕ) : List Bool := List.replicate k true ++ [false]

lemma qH (k : ℕ) : aZ k = List.replicate k true ++ [false] := rfl

@[simp] lemma zP (k : ℕ) : (aZ k).length = k + 1 := by
  simp [aZ]

end Computability

end

end Oa

section Ob

section

namespace Computability

theorem aD.B5 {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : aD ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : aD ea eb f := by
  rcases cT.mp hg with ⟨M⟩
  exact cT.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

section jt

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma tj [Finite αΓ] [Finite βΓ] :
    aD (aR ea eb) ea Prod.fst := iW ea eb

lemma wJ [Finite αΓ] [Finite βΓ] :
    aD (aR ea eb) eb Prod.snd := i6 ea eb

lemma Dl [Finite αΓ] (b : β) :
    aD ea eb (fun _ ↦ b) := f9 ea eb b

lemma Lm {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp jO

lemma Kp {f g : α → List Bool} (hf : aD ea id f)
    (hg : aD ea id g) :
    aD ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp gT

lemma Ee {f : α → List Bool} {g : α → ℕ} (hf : aD ea id f)
    (hg : aD ea aF g) :
    aD ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp kW

end jt

def jd (L : List Bool) (p : ℕ) : ℕ :=
  ((List.range p).filter (fun q ↦ !(L.getD q false))).length

lemma uq (L : List Bool) (p : ℕ) :
    jd L p = ((List.range p).filter (fun q ↦ !(L.getD q false))).length := rfl

def jW (L : List Bool) (r : ℕ) : ℕ :=
  ((List.range L.length).filter (fun p ↦ L.getD p false && decide (jd L p = r))).length

lemma wY (L : List Bool) (r : ℕ) :
    jW L r =
      ((List.range L.length).filter
        (fun p ↦ L.getD p false && decide (jd L p = r))).length := rfl

lemma vq (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

lemma oN (k : ℕ) (rest : List Bool) {q : ℕ} (hq : q < k) :
    (aZ k ++ rest).getD q false = true := by
  rw [qH, List.append_assoc, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [hq]), List.getElem?_replicate]
  simp [hq]

lemma oO (k : ℕ) (rest : List Bool) :
    (aZ k ++ rest).getD k false = false := by
  rw [qH, List.append_assoc, List.singleton_append, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp

lemma oz (k : ℕ) (rest : List Bool) (q : ℕ) :
    (aZ k ++ rest).getD (k + 1 + q) false = rest.getD q false := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp)]
  simp [show k + 1 + q - (k + 1) = q by omega]

lemma jQ (k : ℕ) (rest : List Bool) {p : ℕ}
    (hp : p ≤ k) : jd (aZ k ++ rest) p = 0 := by
  rw [uq, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro q hq
  have hqk : q < k := (List.mem_range.mp hq).trans_le hp
  rw [oN k rest hqk]
  simp

lemma lK (k : ℕ) (rest : List Bool) (q : ℕ) :
    jd (aZ k ++ rest) (k + 1 + q) = jd rest q + 1 := by
  rw [uq, vq (k + 1) q, List.range_succ, List.filter_append,
    List.filter_append, List.length_append, List.length_append]
  have h1 : ((List.range k).filter fun i ↦ !((aZ k ++ rest).getD i false)).length =
      0 := jQ k rest le_rfl
  have h2 : ([k].filter fun i ↦ !((aZ k ++ rest).getD i false)).length = 1 := by
    rw [List.filter_cons, oO]
    simp
  have h3 : (((List.range q).map (k + 1 + ·)).filter
      fun i ↦ !((aZ k ++ rest).getD i false)).length = jd rest q := by
    rw [List.filter_map, List.length_map, uq]
    congr 1; refine List.filter_congr fun i _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [oz]
  omega

theorem qO (k : ℕ) (rest : List Bool) (r : ℕ) :
    jW (aZ k ++ rest) r =
      match r with | 0 => k | r' + 1 => jW rest r' := by
  rw [wY, List.length_append, zP, vq (k + 1),
    List.range_succ, List.filter_append, List.filter_append, List.length_append,
    List.length_append]
  have hmid : ([k].filter fun p ↦ (aZ k ++ rest).getD p false &&
      decide (jd (aZ k ++ rest) p = r)).length = 0 := by
    rw [List.filter_cons, oO]
    simp
  cases r with
  | zero =>
    have hpre : ((List.range k).filter fun p ↦ (aZ k ++ rest).getD p false &&
        decide (jd (aZ k ++ rest) p = 0)).length = k := by
      rw [List.filter_eq_self.mpr fun p hp ↦ ?_, List.length_range]
      have hpk : p < k := List.mem_range.mp hp
      rw [oN k rest hpk,
        jQ k rest hpk.le]
      rfl
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (aZ k ++ rest).getD p false &&
          decide (jd (aZ k ++ rest) p = 0)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
      simp [lK]
    dsimp only; omega
  | succ r' =>
    have hpre : ((List.range k).filter fun p ↦ (aZ k ++ rest).getD p false &&
        decide (jd (aZ k ++ rest) p = r' + 1)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p hp
      have hpk : p < k := List.mem_range.mp hp
      simp [jQ k rest hpk.le]
    have hpost : (((List.range rest.length).map (k + 1 + ·)).filter fun p ↦
        (aZ k ++ rest).getD p false &&
          decide (jd (aZ k ++ rest) p = r' + 1)).length =
        jW rest r' := by
      rw [List.filter_map, List.length_map, wY]
      congr 1; refine List.filter_congr fun q _ ↦ ?_
      dsimp only [Function.comp_def]
      rw [oz, lK]
      simp
    dsimp only; omega

@[simp] theorem qI (ts : List ℕ) (r : ℕ) :
    jW (ts.flatMap aZ) r = ts.getD r 0 := by
  induction ts generalizing r with
  | nil => simp [jW]
  | cons k ts ih =>
    rw [List.flatMap_cons, qO]
    cases r with
    | zero => rfl
    | succ r' => exact ih r'

theorem sI :
    aD (aR (id : List Bool → List Bool) aF) aF
      (fun p ↦ jd p.1 p.2) :=
  wJ.oG (Ee (tj.comp tj) wJ).not

theorem mK :
    aD (aR (id : List Bool → List Bool) aF) aF
      (fun p ↦ jW p.1 p.2) := by
  let enc := aR (id : List Bool → List Bool) aF
  have hbound : aD enc aF (fun p : List Bool × ℕ ↦ p.1.length) :=
    tj.comp (e5 (id : List Bool → List Bool))
  have hL : aD (aR enc aF) (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := tj.comp tj
  have hr : aD (aR enc aF) aF
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) := tj.comp wJ
  have hfb : aD (aR enc aF) aF
      (fun q : (List Bool × ℕ) × ℕ ↦ jd q.1.1 q.2) :=
    (hL.prodMk wJ).comp sI
  exact hbound.oG ((Ee hL wJ).and (Lm hfb hr))

theorem lX :
    aD aF (id : List Bool → List Bool) aZ :=
  Kp (((dO aF).prodMk (Dl true)).comp
    lW) (Dl [false])

end Computability

end

end Ob

section Oc

section

namespace Computability

abbrev qu (n : ℕ) : Type := Fin n × Bool

abbrev i7 (n : ℕ) : Type := qu n × qu n × qu n

namespace i7

def Satisfies {n : ℕ} (c : i7 n) (τ : Fin n → Bool) : Prop :=
  τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2

@[simp] lemma A8 {n : ℕ} {c : i7 n} {τ : Fin n → Bool} :
    c.Satisfies τ ↔ τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2 := Iff.rfl

instance JH {n : ℕ} (c : i7 n) (τ : Fin n → Bool) :
    Decidable (c.Satisfies τ) :=
  inferInstanceAs (Decidable (τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2))

end i7

structure aV where

  numVars : ℕ

  clauses : List (i7 numVars)
  deriving DecidableEq

theorem aV.ext {Φ₁ Φ₂ : aV}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only at hn hc; subst hn; cases hc; rfl

namespace aV

def IsSatisfiable (Φ : aV) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ

@[simp] lemma CZ {Φ : aV} :
    Φ.IsSatisfiable ↔ ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ := Iff.rfl

instance Gp (Φ : aV) : Decidable Φ.IsSatisfiable :=
  inferInstanceAs (Decidable (∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, c.Satisfies τ))

end aV

def pG : Set aV := {Φ | Φ.IsSatisfiable}

@[simp] lemma qJ {Φ : aV} :
    Φ ∈ pG ↔ Φ.IsSatisfiable := Iff.rfl

def b9 (Φ : aV) : List Bool :=
  aZ Φ.numVars ++ Φ.clauses.flatMap fun c ↦
    aZ c.1.1.1 ++ aZ (cond c.1.2 1 0) ++
    aZ c.2.1.1.1 ++ aZ (cond c.2.1.2 1 0) ++
    aZ c.2.2.1.1 ++ aZ (cond c.2.2.2 1 0)

lemma wL (Φ : aV) :
    b9 Φ = aZ Φ.numVars ++ Φ.clauses.flatMap fun c ↦
      aZ c.1.1.1 ++ aZ (cond c.1.2 1 0) ++
      aZ c.2.1.1.1 ++ aZ (cond c.2.1.2 1 0) ++
      aZ c.2.2.1.1 ++ aZ (cond c.2.2.2 1 0) := rfl

def tq {n : ℕ} (c : i7 n) : List ℕ :=
  [c.1.1.1, cond c.1.2 1 0, c.2.1.1.1, cond c.2.1.2 1 0, c.2.2.1.1, cond c.2.2.2 1 0]

def oX (Φ : aV) : List ℕ :=
  Φ.numVars :: Φ.clauses.flatMap tq

lemma nJ (Φ : aV) :
    b9 Φ = (oX Φ).flatMap aZ := by
  rw [wL, oX, List.flatMap_cons, List.flatMap_assoc]
  congr 1; exact List.flatMap_congr fun _ _ ↦ by simp [tq, List.append_assoc]

lemma oP (ts : List ℕ) :
    (ts.flatMap aZ).filterMap (fun b ↦ if b then none else some ()) =
      aF ts.length := by
  induction ts with
  | nil => simp [Fj]
  | cons k ts ih =>
    have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
      induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
    rw [List.flatMap_cons, List.filterMap_append, qH, List.filterMap_append, hrep,
      ih, List.length_cons, Fk]; rfl

lemma uL (Φ : aV) :
    (b9 Φ).filterMap (fun b ↦ if b then none else some ()) =
      aF (1 + 6 * Φ.clauses.length) := by
  rw [nJ, oP]
  congr 1; simp [oX, tq, List.length_flatMap, List.map_const',
    List.sum_replicate, Nat.add_comm, Nat.mul_comm]

lemma DA {α : Type*} (f : α → List ℕ) (hf : ∀ a, (f a).length = 6)
    (L : List α) (j r : ℕ) (hr : r < 6) :
    (L.flatMap f).getD (6 * j + r) 0 = (L[j]?.map fun a ↦ (f a).getD r 0).getD 0 := by
  induction L generalizing j with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD]
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [hf]; omega)]
      simp [List.getD_eq_getElem?_getD]
    | succ j' =>
      rw [List.getElem?_append_right (by rw [hf]; omega),
        show 6 * (j' + 1) + r - (f a).length = 6 * j' + r by rw [hf]; omega,
        ← List.getD_eq_getElem?_getD, ih j']; rfl

lemma oY (Φ : aV) (r : ℕ) :
    jW (b9 Φ) r = (oX Φ).getD r 0 := by
  rw [nJ, qI]

lemma pH (b : Bool) : decide ((cond b 1 0 : ℕ) = 1) = b := by
  cases b <;> rfl

lemma qZ (Φ : aV) (j r : ℕ) (hr : r < 6) :
    jW (b9 Φ) (6 * j + (r + 1)) =
      (Φ.clauses[j]?.map fun c ↦ (tq c).getD r 0).getD 0 := by
  rw [show 6 * j + (r + 1) = (6 * j + r) + 1 by omega, oY,
    oX, List.getD_cons_succ, DA _ (fun _ ↦ rfl) Φ.clauses j r hr]

section jt

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma Kq [Finite αΓ] [Finite βΓ] :
    aD (aR ea eb) ea Prod.fst := iW ea eb

lemma Kt [Finite αΓ] [Finite βΓ] :
    aD (aR ea eb) eb Prod.snd := i6 ea eb

lemma lP [Finite αΓ] (b : β) :
    aD ea eb (fun _ ↦ b) := f9 ea eb b

lemma F5 {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp jL

lemma Ku {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp f8

lemma Kw {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp jM

lemma Ky {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp kZ

lemma Ln {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp jO

lemma y5 {f g : α → List Bool} (hf : aD ea id f)
    (hg : aD ea id g) :
    aD ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp gT

end jt

theorem wM :
    aD b9 (id : List Bool → List Bool) b9 :=
  (dO (id : List Bool → List Bool)).qG fun _ ↦ rfl

theorem qB :
    aD b9 aF (fun Φ ↦ Φ.numVars) :=
  ((wM.prodMk (lP 0)).comp mK).of_eq
    fun Φ ↦ oY Φ 0

theorem pI :
    aD b9 aF (fun Φ ↦ Φ.clauses.length) := by
  have htok : aD b9 aF (fun Φ ↦ 1 + 6 * Φ.clauses.length) :=
    (oc (fun b : Bool ↦ if b then none else some ())).qG
      fun Φ ↦ (uL Φ).symm
  exact (Ky (Kw htok (lP 1)) (lP 6)).of_eq fun _ ↦ by omega

lemma kR (off : ℕ) :
    aD (aR b9 aF) aF
      (fun p ↦ jW (b9 p.1) (6 * p.2 + off)) :=
  ((Kq.comp wM).prodMk
    (F5 (Ku (lP 6) Kt) (lP off))).comp mK

def n6 (Φ : aV) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.1.1.1).getD 0

def l7 (Φ : aV) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false

def n7 (Φ : aV) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.1.1.1).getD 0

def l8 (Φ : aV) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false

def n8 (Φ : aV) (j : ℕ) : ℕ := (Φ.clauses[j]?.map fun c ↦ c.2.2.1.1).getD 0

def l9 (Φ : aV) (j : ℕ) : Bool :=
  (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false

lemma C4 (Φ : aV) (j : ℕ) :
    l7 Φ j = (Φ.clauses[j]?.map fun c ↦ c.1.2).getD false := rfl

lemma C5 (Φ : aV) (j : ℕ) :
    l8 Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.1.2).getD false := rfl

lemma C7 (Φ : aV) (j : ℕ) :
    l9 Φ j = (Φ.clauses[j]?.map fun c ↦ c.2.2.2).getD false := rfl

@[simp] lemma Br {Φ : aV} {j : ℕ}
    (hj : j < Φ.clauses.length) : n6 Φ j = (Φ.clauses[j]'hj).1.1.val := by
  simp [n6, List.getElem?_eq_getElem hj]

@[simp] lemma Bv {Φ : aV} {j : ℕ}
    (hj : j < Φ.clauses.length) : l7 Φ j = (Φ.clauses[j]'hj).1.2 := by
  simp [l7, List.getElem?_eq_getElem hj]

@[simp] lemma Bw {Φ : aV} {j : ℕ}
    (hj : j < Φ.clauses.length) : n7 Φ j = (Φ.clauses[j]'hj).2.1.1.val := by
  simp [n7, List.getElem?_eq_getElem hj]

@[simp] lemma Bz {Φ : aV} {j : ℕ}
    (hj : j < Φ.clauses.length) : l8 Φ j = (Φ.clauses[j]'hj).2.1.2 := by
  simp [l8, List.getElem?_eq_getElem hj]

@[simp] lemma BG {Φ : aV} {j : ℕ}
    (hj : j < Φ.clauses.length) : n8 Φ j = (Φ.clauses[j]'hj).2.2.1.val := by
  simp [n8, List.getElem?_eq_getElem hj]

@[simp] lemma BH {Φ : aV} {j : ℕ}
    (hj : j < Φ.clauses.length) : l9 Φ j = (Φ.clauses[j]'hj).2.2.2 := by
  simp [l9, List.getElem?_eq_getElem hj]

lemma vI (r : ℕ) (hr : r < 6) (f : aV → ℕ → ℕ)
    (hf : ∀ Φ j, f Φ j = (Φ.clauses[j]?.map fun c ↦ (tq c).getD r 0).getD 0) :
    aD (aR b9 aF) aF
      (fun p ↦ f p.1 p.2) :=
  (kR (r + 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    rw [hf, qZ Φ j r hr]

lemma vO (r : ℕ) (hr : r < 6) (f : aV → ℕ → Bool)
    (hf : ∀ Φ j, f Φ j = decide ((Φ.clauses[j]?.map fun c ↦ (tq c).getD r 0).getD 0 = 1)) :
    aD (aR b9 aF) encodeBool
      (fun p ↦ f p.1 p.2) :=
  (Ln (kR (r + 1)) (lP 1)).of_eq fun ⟨Φ, j⟩ ↦ by
    dsimp only; rw [hf, qZ Φ j r hr]

theorem q9 :
    aD (aR b9 aF) aF
      (fun p ↦ n6 p.1 p.2) := vI 0 (by omega) n6 fun _ _ ↦ rfl

theorem rD :
    aD (aR b9 aF) encodeBool
      (fun p ↦ l7 p.1 p.2) := vO 1 (by omega) l7 fun Φ j ↦ by
  rw [C4]; cases Φ.clauses[j]? <;> [rfl; exact (pH _).symm]

theorem rE :
    aD (aR b9 aF) aF
      (fun p ↦ n7 p.1 p.2) := vI 2 (by omega) n7 fun _ _ ↦ rfl

theorem rF :
    aD (aR b9 aF) encodeBool
      (fun p ↦ l8 p.1 p.2) := vO 3 (by omega) l8 fun Φ j ↦ by
  rw [C5]; cases Φ.clauses[j]? <;> [rfl; exact (pH _).symm]

theorem rG :
    aD (aR b9 aF) aF
      (fun p ↦ n8 p.1 p.2) := vI 4 (by omega) n8 fun _ _ ↦ rfl

theorem rH :
    aD (aR b9 aF) encodeBool
      (fun p ↦ l9 p.1 p.2) := vO 5 (by omega) l9 fun Φ j ↦ by
  rw [C7]; cases Φ.clauses[j]? <;> [rfl; exact (pH _).symm]

abbrev gP (M : ℕ) : Type := (Fin M ⊕ ℕ) × Bool

abbrev g6 (M : ℕ) : Type := gP M × gP M × gP M

def cZ {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (l : gP M) : Bool :=
  (match l.1 with | .inl i => w i | .inr a => aux a) == l.2

@[simp] lemma Lg {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (i : Fin M) (p : Bool) : cZ w aux (.inl i, p) = (w i == p) := rfl

@[simp] lemma Lh {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (a : ℕ) (p : Bool) : cZ w aux (.inr a, p) = (aux a == p) := rfl

def dM {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool)
    (ls : List (gP M)) : Bool := ls.any (cZ w aux)

def dY {M : ℕ} (w : Fin M → Bool) (aux : ℕ → Bool) (c : g6 M) : Bool :=
  cZ w aux c.1 || cZ w aux c.2.1 || cZ w aux c.2.2

def g9 {M : ℕ} (k : ℕ) (l : gP M) : Prop :=
  match l.1 with | .inl _ => True | .inr a => a < k

@[simp] lemma Ni {M : ℕ} (k : ℕ) (i : Fin M) (p : Bool) :
    g9 (M := M) k (.inl i, p) ↔ True := Iff.rfl

@[simp] lemma Nj {M : ℕ} (k a : ℕ) (p : Bool) :
    g9 (M := M) k (.inr a, p) ↔ a < k := Iff.rfl

def jD {M : ℕ} (k : ℕ) (c : g6 M) : Prop :=
  g9 k c.1 ∧ g9 k c.2.1 ∧ g9 k c.2.2

@[simp] lemma Mc {M : ℕ} {k : ℕ} {c : g6 M} :
    jD k c ↔ g9 k c.1 ∧ g9 k c.2.1 ∧ g9 k c.2.2 := Iff.rfl

lemma mo {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {l : gP M}
    (hl : g9 k₁ l) : g9 k₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [trivial; exact lt_of_lt_of_le (show a < k₁ from hl) h]

lemma xP {M : ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {c : g6 M}
    (hc : jD k₁ c) : jD k₂ c :=
  ⟨mo h hc.1, mo h hc.2.1, mo h hc.2.2⟩

lemma iG {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {l : gP M} (hl : g9 k l) :
    cZ w a₁ l = cZ w a₂ l := by
  rcases l with ⟨i | a, p⟩ <;> [rfl; simp [cZ, h a hl]]

lemma oH {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {c : g6 M} (hc : jD k c) :
    dY w a₁ c = dY w a₂ c := by
  simp only [dY, iG h hc.1, iG h hc.2.1,
    iG h hc.2.2]

lemma nS {M : ℕ} {w : Fin M → Bool} {a₁ a₂ : ℕ → Bool} {k : ℕ}
    (h : ∀ j < k, a₁ j = a₂ j) {ls : List (gP M)} (hls : ∀ l ∈ ls, g9 k l) :
    dM w a₁ ls = dM w a₂ ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [dM, List.any_cons, iG h (hls l (List.mem_cons_self ..))]
    exact congrArg _ (ih fun l' hl' ↦ hls l' (List.mem_cons_of_mem _ hl'))

def gX {M : ℕ} (ls : List (gP M)) (nxt : ℕ) : List (g6 M) × ℕ :=
  match ls with
  | [] => ([((.inr nxt, true), (.inr nxt, true), (.inr nxt, true)),
            ((.inr nxt, false), (.inr nxt, false), (.inr nxt, false))], nxt + 1)
  | [l] => ([(l, l, l)], nxt)
  | [l₁, l₂] => ([(l₁, l₂, l₂)], nxt)
  | [l₁, l₂, l₃] => ([(l₁, l₂, l₃)], nxt)
  | l₁ :: l₂ :: l₃ :: l₄ :: rest =>
    let res := gX ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1)
    ((l₁, l₂, (.inr nxt, true)) :: res.1, res.2)
termination_by ls.length

lemma sK {M : ℕ} {ls : List (gP M)} {c₀ : g6 M} {nxt : ℕ}
    (hc₀ : jD nxt c₀) (hev : ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      dY w aux c₀ = dM w aux ls) :
    nxt ≤ nxt ∧ (∀ c ∈ [c₀], jD nxt c) ∧
    ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
      (∃ aux', (∀ j < nxt, aux' j = aux j) ∧ ∀ c ∈ [c₀], dY w aux' c = true) ↔
        dM w aux ls = true :=
  ⟨le_rfl, fun _ hc ↦ by rcases List.mem_singleton.mp hc with rfl; exact hc₀,
    fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ by
        have h := hall c₀ (List.mem_cons_self ..); rwa [oH hpre hc₀, hev] at h,
      fun h ↦ ⟨aux, fun _ _ ↦ rfl, fun _ hc ↦ by
        rcases List.mem_singleton.mp hc with rfl; rwa [hev]⟩⟩⟩

lemma vw {M : ℕ} :
    ∀ (ls : List (gP M)) (nxt : ℕ), (∀ l ∈ ls, g9 nxt l) →
      nxt ≤ (gX ls nxt).2 ∧
      (∀ c ∈ (gX ls nxt).1, jD (gX ls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (gX ls nxt).1, dY w aux' c = true) ↔
        dM w aux ls = true
  | [], nxt, _ => by
    rw [gX]; dsimp only; have hs := Nat.lt_succ_self nxt
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ ⟨hs, hs, hs⟩)
      (fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hs, hs, hs⟩),
      fun w aux ↦ ⟨fun ⟨aux', _, h⟩ ↦ ?_, fun h ↦ by simp [dM] at h⟩⟩
    have h1 := h _ (List.mem_cons_self ..)
    have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    simp only [dY, cZ, Bool.or_self, beq_iff_eq] at h1 h2
    exact Bool.noConfusion (h1.symm.trans h2)
  | [l], nxt, hl => by
    rw [gX]; have h := hl l (by simp)
    exact sK ⟨h, h, h⟩ fun _ _ ↦ by simp [dY, dM]
  | [l₁, l₂], nxt, hl => by
    rw [gX]
    exact sK ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₂ (by simp)⟩ fun _ _ ↦ by
      simp [dY, dM]
  | [l₁, l₂, l₃], nxt, hl => by
    rw [gX]
    exact sK ⟨hl l₁ (by simp), hl l₂ (by simp), hl l₃ (by simp)⟩ fun _ _ ↦ by
      simp [dY, dM, Bool.or_assoc]
  | l₁ :: l₂ :: l₃ :: l₄ :: rest, nxt, hl => by
    have hlt : ∀ l ∈ (.inr nxt, false) :: l₃ :: l₄ :: rest, g9 (nxt + 1) l := fun l h ↦
      (List.mem_cons.mp h).elim (· ▸ Nat.lt_succ_self nxt) fun hm ↦
        mo (Nat.le_succ nxt) (hl l (by simp [hm]))
    have ⟨hle, hbound, hiff⟩ :=
      vw ((.inr nxt, false) :: l₃ :: l₄ :: rest) (nxt + 1) hlt
    have h1 := hl l₁ (by simp); have h2 := hl l₂ (by simp)
    have hfirst : jD (nxt + 1) (l₁, l₂, (.inr nxt, true)) :=
      ⟨mo (Nat.le_succ nxt) h1, mo (Nat.le_succ nxt) h2, Nat.lt_succ_self nxt⟩
    have htl_lt : ∀ l ∈ l₃ :: l₄ :: rest, g9 nxt l := fun l hm ↦ hl l (by simp [hm])
    rw [gX]; dsimp only
    refine ⟨by omega, fun c hc ↦ (List.mem_cons.mp hc).elim (· ▸ xP hle hfirst)
      (hbound c), fun w aux ↦ ⟨fun ⟨aux', hpre, hall⟩ ↦ ?_, fun hev ↦ ?_⟩⟩
    · have hhd := hall _ (List.mem_cons_self ..)
      have htl := (hiff w aux').mp ⟨aux', fun _ _ ↦ rfl,
        fun c hc ↦ hall c (List.mem_cons_of_mem _ hc)⟩
      rw [dM, List.any_cons] at htl
      rw [dM, List.any_cons, List.any_cons,
        iG (fun j hj ↦ (hpre j hj).symm) h1,
        iG (fun j hj ↦ (hpre j hj).symm) h2, ← dM,
        ← nS (w := w) hpre htl_lt]
      change (cZ w aux' l₁ || cZ w aux' l₂ || (aux' nxt == true)) = true
        at hhd
      change ((aux' nxt == false) || dM w aux' (l₃ :: l₄ :: rest)) = true at htl
      cases hax : aux' nxt
      · rw [hax] at hhd
        cases h1' : cZ w aux' l₁
        · cases h2' : cZ w aux' l₂
          · rw [h1', h2'] at hhd; exact absurd hhd (by decide)
          · simp
        · simp
      · rw [hax] at htl
        have htl' : dM w aux' (l₃ :: l₄ :: rest) = true := htl
        rw [htl', Bool.or_true, Bool.or_true]
    · let y : Bool := !(cZ w aux l₁ || cZ w aux l₂)
      let aux1 : ℕ → Bool := Function.update aux nxt y
      have h1pre : ∀ j < nxt, aux1 j = aux j := fun j hj ↦
        Function.update_of_ne (Nat.ne_of_lt hj) _ _
      have hsub_ev : dM w aux1 ((.inr nxt, false) :: l₃ :: l₄ :: rest) = true := by
        rw [dM, List.any_cons, ← dM,
          nS (w := w) h1pre htl_lt]
        change ((aux1 nxt == false) || dM w aux (l₃ :: l₄ :: rest)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]
        rw [dM, List.any_cons, List.any_cons, ← dM] at hev; dsimp only [y]
        cases h1v : cZ w aux l₁
        · cases h2v : cZ w aux l₂
          · rw [h1v, h2v] at hev; exact hev
          · rfl
        · cases cZ w aux l₂ <;> rfl
      obtain ⟨aux', hpre', hall'⟩ := (hiff w aux1).mpr hsub_ev
      refine ⟨aux', fun j hj ↦ (hpre' j (by omega)).trans (h1pre j hj), fun c hc ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [oH hpre' hfirst, dY,
          iG h1pre h1, iG h1pre h2]
        change (_ || _ || (aux1 nxt == true)) = true
        rw [show aux1 nxt = y from Function.update_self nxt y aux]; dsimp only [y]
        cases cZ w aux l₁ <;> cases cZ w aux l₂ <;> rfl
      · exact hall' c hc
termination_by ls => ls.length

def m7 {M : ℕ} : List (List (gP M)) → ℕ → List (g6 M) × ℕ
  | [], nxt => ([], nxt)
  | cl :: cls, nxt =>
    let r1 := gX cl nxt; let r2 := m7 cls r1.2; (r1.1 ++ r2.1, r2.2)

lemma DB {M : ℕ} (cls : List (List (gP M))) :
    ∀ nxt, (∀ cl ∈ cls, ∀ l ∈ cl, g9 nxt l) →
      nxt ≤ (m7 cls nxt).2 ∧
      (∀ c ∈ (m7 cls nxt).1, jD (m7 cls nxt).2 c) ∧
      ∀ (w : Fin M → Bool) (aux : ℕ → Bool),
        (∃ aux', (∀ j < nxt, aux' j = aux j) ∧
          ∀ c ∈ (m7 cls nxt).1, dY w aux' c = true) ↔
        ∀ cl ∈ cls, dM w aux cl = true := by
  induction cls with
  | nil =>
    exact fun _ _ ↦ ⟨le_rfl, fun _ h ↦ (List.not_mem_nil h).elim, fun _ aux ↦
      ⟨fun _ _ h ↦ (List.not_mem_nil h).elim,
       fun _ ↦ ⟨aux, fun _ _ ↦ rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩⟩⟩
  | cons cl cls ih =>
    intro nxt hlt
    have ⟨hle1, hb1, hiff1⟩ := vw cl nxt (hlt cl (List.mem_cons_self ..))
    have ⟨hle2, hb2, hiff2⟩ := ih (gX cl nxt).2 fun c hc l hl ↦
      mo hle1 (hlt c (List.mem_cons_of_mem _ hc) l hl)
    refine ⟨le_trans hle1 hle2, fun c hc ↦ (List.mem_append.mp hc).elim
      (fun h ↦ xP hle2 (hb1 c h)) (hb2 c), fun w aux ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨aux', hpre, hall⟩ c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (hiff1 w aux).mp ⟨aux', hpre, fun g hg ↦ hall g (List.mem_append_left _ hg)⟩
      · have hsub := (hiff2 w aux').mp
          ⟨aux', fun _ _ ↦ rfl, fun g hg ↦ hall g (List.mem_append_right _ hg)⟩ c hc
        rwa [nS hpre (hlt c (List.mem_cons_of_mem _ hc))] at hsub
    · intro hall
      obtain ⟨aux1, hpre1, hall1⟩ := (hiff1 w aux).mpr (hall cl (List.mem_cons_self ..))
      obtain ⟨aux2, hpre2, hall2⟩ := (hiff2 w aux1).mpr fun c hc ↦ by
        rw [nS hpre1 (hlt c (List.mem_cons_of_mem _ hc))]
        exact hall c (List.mem_cons_of_mem _ hc)
      refine ⟨aux2, fun j hj ↦ (hpre2 j (lt_of_lt_of_le hj hle1)).trans (hpre1 j hj), fun c hc ↦ ?_⟩
      rcases List.mem_append.mp hc with hc | hc
      · rw [oH hpre2 (hb1 c hc)]; exact hall1 c hc
      · exact hall2 c hc

def nC : (M : ℕ) → List (Fin M → Bool)
  | 0 => [Fin.elim0]
  | M + 1 => (nC M).flatMap fun f ↦ [Fin.cons false f, Fin.cons true f]

lemma wN : ∀ {M : ℕ} (w : Fin M → Bool), w ∈ nC M
  | 0, w => by simp [nC, show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | M + 1, w => by
    rw [nC, List.mem_flatMap]
    refine ⟨w ∘ Fin.succ, wN (w ∘ Fin.succ), ?_⟩
    have hw : Fin.cons (w 0) (w ∘ Fin.succ) = w := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
    cases h0 : w 0 <;> rw [h0] at hw
    · exact List.mem_cons.mpr (Or.inl hw.symm)
    · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hw.symm)

def bD {M : ℕ} (R : (Fin M → Bool) → Bool) : List (g6 M) × ℕ :=
  m7 ((nC M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))) 0

theorem lD {M : ℕ} (R : (Fin M → Bool) → Bool) :
    (∀ c ∈ (bD R).1, jD (bD R).2 c) ∧
    ∀ w : Fin M → Bool, R w = true ↔
      ∃ aux : ℕ → Bool, ∀ c ∈ (bD R).1, dY w aux c = true := by
  let raw : List (List (gP M)) := (nC M).filterMap fun a ↦
    if R a then none else some ((List.finRange M).map fun i ↦ (Sum.inl i, !(a i)))
  have hdef : bD R = m7 raw 0 := rfl
  have hlt : ∀ cl ∈ raw, ∀ l ∈ cl, g9 0 l := fun cl hcl l hl ↦ by
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha
    have hcl' := Option.some.inj ha; subst hcl'
    rcases List.mem_map.mp hl with ⟨_, _, rfl⟩; trivial
  have ⟨_, hb, hiff⟩ := DB raw 0 hlt
  rw [hdef]; refine ⟨hb, fun w ↦ ?_⟩
  have h0 := hiff w (fun _ ↦ false)
  rw [show (∃ aux, ∀ c ∈ (m7 raw 0).1, dY w aux c = true) ↔
      ∀ cl ∈ raw, dM w (fun _ ↦ false) cl = true from
    ⟨fun ⟨aux, h⟩ ↦ h0.mp ⟨aux, fun _ hj ↦ (Nat.not_lt_zero _ hj).elim, h⟩,
      fun h ↦ let ⟨aux, _, hc⟩ := h0.mpr h; ⟨aux, hc⟩⟩]
  constructor
  · intro hRw cl hcl
    rcases List.mem_filterMap.mp hcl with ⟨a, _, ha⟩; split_ifs at ha with hRa
    have hcl' := Option.some.inj ha; subst hcl'
    have hne : w ≠ a := fun h ↦ by subst h; exact hRa hRw
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ a i := by
      by_contra hall; exact hne (funext fun j ↦ Classical.not_not.mp fun hnj ↦ hall ⟨j, hnj⟩)
    refine List.any_eq_true.mpr
      ⟨(Sum.inl i, !(a i)), List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_⟩
    change (w i == !(a i)) = true
    cases hwi : w i <;> cases hai : a i <;>
      (rw [hwi, hai] at hi; first | exact (hi rfl).elim | rfl)
  · intro hall; by_contra hRw
    have hmem : ((List.finRange M).map fun i ↦ (Sum.inl i, !(w i))) ∈ raw :=
      List.mem_filterMap.mpr ⟨w, wN w, by simp [Bool.eq_false_iff.mpr hRw]⟩
    rcases List.any_eq_true.mp (hall _ hmem) with ⟨l, hl, hlt'⟩
    rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
    change (w i == !(w i)) = true at hlt'; cases hwi : w i <;> simp [hwi] at hlt'

def d9 {M N : ℕ} (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase k : ℕ) (hk : auxBase + k ≤ N) (l : gP M) (hl : g9 k l) :
    qu N :=
  match l with
  | (.inl i, p) => (⟨wires i, hw i⟩, p)
  | (.inr a, p) => (⟨auxBase + a, by have : a < k := hl; omega⟩, p)

def oR {M N : ℕ} (cs : List (g6 M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, jD k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) : List (i7 N) :=
  cs.pmap (fun c hc ↦ (d9 wires hw auxBase k hk c.1 hc.1,
    d9 wires hw auxBase k hk c.2.1 hc.2.1,
    d9 wires hw auxBase k hk c.2.2 hc.2.2)) hcs

def j5 {M : ℕ} (wires : Fin M → ℕ) (auxBase : ℕ) (l : gP M) : List Bool :=
  aZ (match l.1 with | .inl i => wires i | .inr a => auxBase + a) ++
    aZ (cond l.2 1 0)

def dH {M : ℕ} (cs : List (g6 M)) (wires : Fin M → ℕ) (auxBase : ℕ) :
    List Bool :=
  cs.flatMap fun c ↦ j5 wires auxBase c.1 ++
    j5 wires auxBase c.2.1 ++ j5 wires auxBase c.2.2

lemma xQ {M N : ℕ} (cs : List (g6 M)) (k : ℕ)
    (hcs : ∀ c ∈ cs, jD k c) (wires : Fin M → ℕ) (hw : ∀ i, wires i < N)
    (auxBase : ℕ) (hk : auxBase + k ≤ N) :
    ((oR cs k hcs wires hw auxBase hk).flatMap fun c ↦
      aZ c.1.1.1 ++ aZ (cond c.1.2 1 0) ++
      aZ c.2.1.1.1 ++ aZ (cond c.2.1.2 1 0) ++
      aZ c.2.2.1.1 ++ aZ (cond c.2.2.2 1 0)) =
      dH cs wires auxBase := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := hcs c (List.mem_cons_self ..)
    have hcs' : ∀ c' ∈ cs, jD k c' := fun c' m ↦ hcs c' (List.mem_cons_of_mem _ m)
    have hlit : ∀ (l : gP M) (hl : g9 k l),
        aZ (d9 wires hw auxBase k hk l hl).1.1 ++
          aZ (cond (d9 wires hw auxBase k hk l hl).2 1 0) =
          j5 wires auxBase l := by rintro ⟨_ | _, _⟩ _ <;> rfl
    change _ ++ ((oR cs k hcs' wires hw auxBase hk).flatMap _) =
      (j5 wires auxBase c.1 ++ j5 wires auxBase c.2.1 ++
        j5 wires auxBase c.2.2) ++ dH cs wires auxBase
    rw [ih hcs']
    simp only [List.append_assoc, ← hlit c.1 hc.1, ← hlit c.2.1 hc.2.1, ← hlit c.2.2 hc.2.2]

lemma tM {M N : ℕ} (R : (Fin M → Bool) → Bool)
    (wires : Fin M → ℕ) (hw : ∀ i, wires i < N) (auxBase : ℕ)
    (hk : auxBase + (bD R).2 ≤ N) (τ : Fin N → Bool) :
    (∀ c ∈ oR (bD R).1 (bD R).2
        (lD R).1 wires hw auxBase hk, c.Satisfies τ) →
      R (fun i ↦ τ ⟨wires i, hw i⟩) = true := fun hsat ↦ by
  refine ((lD R).2 _).mpr ⟨fun a ↦
    if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false, fun c hc ↦ ?_⟩
  have hlit : ∀ (l : gP M) (hl : g9 (bD R).2 l),
      τ (d9 wires hw auxBase (bD R).2 hk l hl).1 =
        (d9 wires hw auxBase (bD R).2 hk l hl).2 →
      cZ (fun i ↦ τ ⟨wires i, hw i⟩)
        (fun a ↦ if ha : auxBase + a < N then τ ⟨auxBase + a, ha⟩ else false) l = true := by
    rintro ⟨i | a, p⟩ hl heq
    · simpa [d9, cZ] using heq
    · have haN : auxBase + a < N := by have : a < (bD R).2 := hl; omega
      simpa [d9, cZ, haN] using heq
  dsimp only [dY]
  rcases i7.A8.mp (hsat _ (List.mem_pmap.mpr ⟨c, hc, rfl⟩)) with
    h1 | h2 | h3 <;> [simp [hlit c.1 _ h1]; simp [hlit c.2.1 _ h2]; simp [hlit c.2.2 _ h3]]

abbrev kL (N₀ : ℕ) : Type := Σ M : ℕ, ((Fin M → Bool) → Bool) × (Fin M → Fin N₀)

lemma vQ {N₀ B s len k : ℕ} (hk : k ≤ B) (hs : s < len) :
    N₀ + s * B + k ≤ N₀ + len * B := by
  have := le_trans (Nat.add_le_add_left hk (s * B))
    ((Nat.succ_mul s B).symm ▸ Nat.mul_le_mul_right B hs)
  omega

lemma nL {α : Type*} {gs : List α} {p : α × ℕ}
    (hm : p ∈ gs.zipIdx) : p.1 ∈ gs ∧ p.2 < gs.length := by
  have hget : gs[p.2]? = some p.1 := by simpa using List.mem_zipIdx_iff_getElem?.mp hm
  have hlt : p.2 < gs.length := by
    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
  exact ⟨List.mem_of_getElem? hget, hlt⟩

def DG {N₀ : ℕ} (B len : ℕ) (g : kL N₀) (s : ℕ)
    (hb : (bD g.2.1).2 ≤ B) (hs : s < len) : List (i7 (N₀ + len * B)) :=
  oR (bD g.2.1).1 (bD g.2.1).2
    (lD g.2.1).1 (fun i ↦ (g.2.2 i).1)
    (fun i ↦ lt_of_lt_of_le (g.2.2 i).2 (Nat.le_add_right _ _)) (N₀ + s * B) (vQ hb hs)

def nD {N₀ : ℕ} (B : ℕ) (gs : List (kL N₀))
    (hB : ∀ g ∈ gs, (bD g.2.1).2 ≤ B) : aV :=
  ⟨N₀ + gs.length * B, (gs.zipIdx.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
      DG B gs.length p.1 p.2 (hB p.1 h.1) h.2)
    (fun _ hm ↦ nL hm)).flatten⟩

theorem zQ {N₀ : ℕ} (B : ℕ) (gs : List (kL N₀))
    (hB : ∀ g ∈ gs, (bD g.2.1).2 ≤ B) :
    b9 (nD B gs hB) = aZ (N₀ + gs.length * B) ++
      (gs.zipIdx.flatMap fun p ↦
        dH (bD p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)) := by
  rw [wL]; dsimp only [nD]; congr 1
  have haux : ∀ (L : List (kL N₀ × ℕ)) (hL : ∀ p ∈ L, p.1 ∈ gs ∧ p.2 < gs.length),
      ((L.pmap (fun p (h : p.1 ∈ gs ∧ p.2 < gs.length) ↦
        DG B gs.length p.1 p.2 (hB p.1 h.1) h.2) hL).flatten.flatMap fun c ↦
        aZ c.1.1.1 ++ aZ (cond c.1.2 1 0) ++
        aZ c.2.1.1.1 ++ aZ (cond c.2.1.2 1 0) ++
        aZ c.2.2.1.1 ++ aZ (cond c.2.2.2 1 0)) =
      L.flatMap fun p ↦
        dH (bD p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B) := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons p ps ih =>
      intro hL; simp only [List.pmap, List.flatten_cons, List.flatMap_append, List.flatMap_cons]
      rw [DG, xQ, ih (fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))]
  exact haux gs.zipIdx (fun _ hm ↦ nL hm)

theorem sO {N₀ : ℕ} (B : ℕ)
    (gs : List (kL N₀)) (hB : ∀ g ∈ gs, (bD g.2.1).2 ≤ B) :
    (nD B gs hB).IsSatisfiable ↔
      ∃ base : Fin N₀ → Bool, ∀ g ∈ gs, g.2.1 (base ∘ g.2.2) = true := by
  rw [aV.CZ]; dsimp only [nD]; constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨fun u ↦ τ ⟨u.1, lt_of_lt_of_le u.2 (Nat.le_add_right _ _)⟩, fun g hg ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hg
    have hzip : (gs[s], s) ∈ gs.zipIdx :=
      List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hs])
    exact tM (gs[s]).2.1 (fun i ↦ ((gs[s]).2.2 i).1)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _)) (N₀ + s * B)
      (vQ (hB gs[s] (List.getElem_mem hs)) hs) τ
      fun c hc ↦ hτ c (List.mem_flatten.mpr ⟨_, List.mem_pmap.mpr ⟨(gs[s], s), hzip, rfl⟩, hc⟩)
  · rintro ⟨base, hbase⟩; classical
    let chs (s : ℕ) (hs : s < gs.length) :=
      ((lD (gs[s]).2.1).2 (base ∘ (gs[s]).2.2)).mp
        (hbase gs[s] (List.getElem_mem hs))
    let slotAux (s : ℕ) : ℕ → Bool := if hs : s < gs.length then Classical.choose (chs s hs)
      else fun _ ↦ false
    let τ : Fin (N₀ + gs.length * B) → Bool := fun v ↦
      if hv : v.1 < N₀ then base ⟨v.1, hv⟩ else slotAux ((v.1 - N₀) / B) ((v.1 - N₀) % B)
    refine ⟨τ, fun c hc ↦ ?_⟩
    rcases List.mem_flatten.mp hc with ⟨sub, hsub, hc⟩
    rcases List.mem_pmap.mp hsub with ⟨⟨g, s⟩, hzip, rfl⟩
    have hs : s < gs.length := (nL hzip).2
    have hget : gs[s]? = some g := by simpa using List.mem_zipIdx_iff_getElem?.mp hzip
    have hgs := Option.some.inj ((List.getElem?_eq_getElem hs).symm.trans hget); subst hgs
    rcases List.mem_pmap.mp hc with ⟨gc, hgc, rfl⟩
    have hspec := Classical.choose_spec (chs s hs) gc hgc
    have hbnd := (lD (gs[s]).2.1).1 gc hgc
    have hB_s := hB gs[s] (List.getElem_mem hs)
    rw [show Classical.choose (chs s hs) = slotAux s by simp [slotAux, hs]] at hspec
    let litInst := d9 (fun i ↦ ((gs[s]).2.2 i).1)
      (fun i ↦ lt_of_lt_of_le ((gs[s]).2.2 i).2 (Nat.le_add_right _ _))
      (N₀ + s * B) (bD (gs[s]).2.1).2 (vQ hB_s hs)
    have hlit : ∀ (l : gP (gs[s]).1) (hl : g9 (bD (gs[s]).2.1).2 l),
        cZ (base ∘ (gs[s]).2.2) (slotAux s) l = true →
        τ (litInst l hl).1 = (litInst l hl).2 := by
      rintro ⟨i | a, p⟩ hl hev
      · dsimp only [litInst, d9, τ]
        simp only [((gs[s]).2.2 i).2, ↓reduceDIte, Fin.eta]; simpa [cZ] using hev
      · have haB : a < B := lt_of_lt_of_le hl hB_s
        have hB_pos : 0 < B := lt_of_le_of_lt (Nat.zero_le a) haB
        dsimp only [litInst, d9, τ]
        simp only [show ¬ (N₀ + s * B + a < N₀) by omega, ↓reduceDIte,
          show N₀ + s * B + a - N₀ = s * B + a by omega,
          show (s * B + a) / B = s by
            rw [Nat.mul_comm, Nat.mul_add_div hB_pos, Nat.div_eq_of_lt haB, Nat.add_zero],
          show (s * B + a) % B = a by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt haB]]
        simpa [cZ] using hev
    rw [i7.A8]
    dsimp only [dY] at hspec; simp only [Bool.or_eq_true] at hspec
    exact hspec.elim (fun h12 ↦ h12.elim (Or.inl ∘ hlit gc.1 hbnd.1)
      (Or.inr ∘ Or.inl ∘ hlit gc.2.1 hbnd.2.1)) (Or.inr ∘ Or.inr ∘ hlit gc.2.2 hbnd.2.2)

lemma qK {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, aD ea aF (wires i))
    (ha : aD ea aF auxBase) (l : gP M) :
    aD ea (id : List Bool → List Bool)
      (fun x ↦ j5 (fun i ↦ wires i x) (auxBase x) l) := by
  have hv : aD ea aF
      (fun x ↦ match l.1 with | .inl i => wires i x | .inr a => auxBase x + a) := by
    rcases l with ⟨i | a, _⟩ <;> [exact hw i; exact F5 ha (lP a)]
  exact y5 (hv.comp lX)
    (lP (aZ (cond l.2 1 0)))

theorem rS {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {M : ℕ} (cs : List (g6 M)) (wires : Fin M → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, aD ea aF (wires i))
    (ha : aD ea aF auxBase) :
    aD ea (id : List Bool → List Bool)
      (fun x ↦ dH cs (fun i ↦ wires i x) (auxBase x)) := by
  let pl := qK wires auxBase hw ha
  induction cs with
  | nil => exact lP []
  | cons c cs ih =>
    exact (y5 (y5 (y5 (pl c.1) (pl c.2.1)) (pl c.2.2)) ih).of_eq fun _ ↦ by
      simp [dH, List.append_assoc]

end Computability

end

end Oc

section Od

section

namespace Computability

open Turing StateTransition

inductive jX (K PC σ Sym : Type) where

  | push (k : K) (f : σ → Sym) (next : PC)

  | peek (k : K) (f : σ → Option Sym → σ) (next : PC)

  | pop (k : K) (f : σ → Option Sym → σ) (next : PC)

  | load (a : σ → σ) (next : PC)

  | branch (c : σ → Bool) (nextT nextF : PC)

  | goto (l : σ → PC)

  | halt

abbrev ju (K PC σ Sym : Type) : Type := Option PC × σ × (K → List Sym)

def fF {K PC σ Sym : Type} (prog : PC → jX K PC σ Sym) :
    Option PC → σ → Option Sym → Option PC × σ
  | none, v, _ => (none, v)
  | some pc, v, hSym =>
    match prog pc with
    | .push _ _ next => (some next, v)
    | .peek _ f next => (some next, f v hSym)
    | .pop _ f next => (some next, f v hSym)
    | .load a next => (some next, a v)
    | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
    | .goto l => (some (l v), v)
    | .halt => (none, v)

lemma wZ {K PC σ Sym : Type} (prog : PC → jX K PC σ Sym)
    (opc : Option PC) (v : σ) (hSym : Option Sym) :
    fF prog opc v hSym =
      match opc with
      | none => (none, v)
      | some pc =>
        match prog pc with
        | .push _ _ next => (some next, v)
        | .peek _ f next => (some next, f v hSym)
        | .pop _ f next => (some next, f v hSym)
        | .load a next => (some next, a v)
        | .branch c nextT nextF => (some (if c v then nextT else nextF), v)
        | .goto l => (some (l v), v)
        | .halt => (none, v) := by cases opc <;> rfl

def gC {K PC σ Sym : Type} [DecidableEq K] (prog : PC → jX K PC σ Sym)
    (k : K) : Option PC → σ → List Sym → List Sym
  | none, _, L => L
  | some pc, v, L =>
    match prog pc with
    | .push k' f _ => if k' = k then f v :: L else L
    | .pop k' _ _ => if k' = k then L.tail else L
    | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L

lemma DH {K PC σ Sym : Type} [DecidableEq K] (prog : PC → jX K PC σ Sym)
    (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    gC prog k opc v L =
      match opc with
      | none => L
      | some pc =>
        match prog pc with
        | .push k' f _ => if k' = k then f v :: L else L
        | .pop k' _ _ => if k' = k then L.tail else L
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L := by cases opc <;> rfl

def k8 {K PC σ Sym : Type} (prog : PC → jX K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) : Option Sym :=
  match opc with
  | none => none
  | some pc =>
    match prog pc with
    | .peek k _ _ | .pop k _ _ => (S k).head?
    | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none

lemma w5 {K PC σ Sym : Type} (prog : PC → jX K PC σ Sym)
    (opc : Option PC) (S : K → List Sym) :
    k8 prog opc S =
      match opc with
      | none => none
      | some pc =>
        match prog pc with
        | .peek k _ _ | .pop k _ _ => (S k).head?
        | .push _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => none := rfl

def cQ {K PC σ Sym : Type} [DecidableEq K] (prog : PC → jX K PC σ Sym)
    (cfg : ju K PC σ Sym) : ju K PC σ Sym :=
  let ctrl := fF prog cfg.1 cfg.2.1 (k8 prog cfg.1 cfg.2.2)
  (ctrl.1, ctrl.2, fun k ↦ gC prog k cfg.1 cfg.2.1 (cfg.2.2 k))

lemma r7 {K PC σ Sym : Type} [DecidableEq K] (prog : PC → jX K PC σ Sym)
    (cfg : ju K PC σ Sym) :
    cQ prog cfg =
      let ctrl := fF prog cfg.1 cfg.2.1 (k8 prog cfg.1 cfg.2.2)
      (ctrl.1, ctrl.2, fun k ↦ gC prog k cfg.1 cfg.2.1 (cfg.2.2 k)) := rfl

@[simp] theorem Fp {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → jX K PC σ Sym) (v : σ) (S : K → List Sym) :
    cQ prog (none, v, S) = (none, v, S) := rfl

@[simp] theorem zB {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → jX K PC σ Sym) (v : σ) (S : K → List Sym) (t : ℕ) :
    (cQ prog)^[t] (none, v, S) = (none, v, S) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, Fp, ih]

theorem zC {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → jX K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym) :
    (gC prog k opc v L).length ≤ L.length + 1 := by
  cases opc with
  | none => simp [gC]
  | some pc =>
    dsimp only [gC]
    cases hpc : prog pc with
    | push k' f _ => by_cases h : k' = k <;> simp [h]
    | pop k' _ _ =>
      by_cases h : k' = k
      · simp [h]; have := List.length_tail (l := L); omega
      · simp [h]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => simp

theorem o8 {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → jX K PC σ Sym) (cfg : ju K PC σ Sym) (t : ℕ) (k : K) :
    (((cQ prog)^[t] cfg).2.2 k).length ≤ (cfg.2.2 k).length + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact (zC prog k _ _ _).trans (by omega)

inductive e4 {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Type

  | here (q : TM2.Stmt Γ Λ σ) : e4 q

  | push {k f q} : e4 q → e4 (.push k f q)

  | peek {k f q} : e4 q → e4 (.peek k f q)

  | pop {k f q} : e4 q → e4 (.pop k f q)

  | load {a q} : e4 q → e4 (.load a q)

  | qU {c q₁ q₂} : e4 q₁ → e4 (.branch c q₁ q₂)

  | qV {c q₁ q₂} : e4 q₂ → e4 (.branch c q₁ q₂)

noncomputable instance Kz {K : Type} {Γ : K → Type} {Λ σ : Type}
    (q : TM2.Stmt Γ Λ σ) : Fintype (e4 q) := by
  induction q with
  | push k f q ih =>
    let e : e4 (.push k f q) ≃ Unit ⊕ e4 q :=
      { toFun := fun | .here _ => .inl () | .push p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .push p
        left_inv := fun | .here _ => rfl | .push _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | peek k f q ih =>
    let e : e4 (.peek k f q) ≃ Unit ⊕ e4 q :=
      { toFun := fun | .here _ => .inl () | .peek p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .peek p
        left_inv := fun | .here _ => rfl | .peek _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | pop k f q ih =>
    let e : e4 (.pop k f q) ≃ Unit ⊕ e4 q :=
      { toFun := fun | .here _ => .inl () | .pop p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .pop p
        left_inv := fun | .here _ => rfl | .pop _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | load a q ih =>
    let e : e4 (.load a q) ≃ Unit ⊕ e4 q :=
      { toFun := fun | .here _ => .inl () | .load p => .inr p
        invFun := fun | .inl () => .here _ | .inr p => .load p
        left_inv := fun | .here _ => rfl | .load _ => rfl
        right_inv := fun | .inl () => rfl | .inr _ => rfl }
    exact Fintype.ofEquiv _ e.symm
  | branch c q₁ q₂ ih₁ ih₂ =>
    let e : e4 (.branch c q₁ q₂) ≃ Unit ⊕ (e4 q₁ ⊕ e4 q₂) :=
      { toFun := fun
          | .here _ => .inl ()
          | .qU p => .inr (.inl p)
          | .qV p => .inr (.inr p)
        invFun := fun
          | .inl () => .here _
          | .inr (.inl p) => .qU p
          | .inr (.inr p) => .qV p
        left_inv := fun | .here _ => rfl | .qU _ => rfl | .qV _ => rfl
        right_inv := fun | .inl () => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl }
    exact Fintype.ofEquiv _ e.symm
  | goto l =>
    let e : e4 (.goto (Γ := Γ) l) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .here _
        left_inv := fun | .here _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm
  | halt =>
    let e : e4 (TM2.Stmt.halt (Γ := Γ) (Λ := Λ) (σ := σ)) ≃ Unit :=
      { toFun := fun _ ↦ ()
        invFun := fun _ ↦ .here _
        left_inv := fun | .here _ => rfl
        right_inv := fun () ↦ rfl }
    exact Fintype.ofEquiv _ e.symm

def g7 {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q | .load _ q => g7 q + 1
  | .branch _ q₁ q₂ => max (g7 q₁) (g7 q₂) + 1
  | .goto _ | .halt => 1

lemma DJ {K : Type} {Γ : K → Type} {Λ σ : Type} (q : TM2.Stmt Γ Λ σ) :
    1 ≤ g7 q := by cases q <;> simp [g7]

def fO {K Λ σ Sym PC : Type} (entry : Λ → PC) :
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) → (e4 q → PC) → e4 q → jX K PC σ Sym
  | .push k f q, emb, .here _ => .push k f (emb (.push (.here q)))
  | .push _ _ q, emb, .push p => fO entry q (emb ∘ .push) p
  | .peek k f q, emb, .here _ => .peek k f (emb (.peek (.here q)))
  | .peek _ _ q, emb, .peek p => fO entry q (emb ∘ .peek) p
  | .pop k f q, emb, .here _ => .pop k f (emb (.pop (.here q)))
  | .pop _ _ q, emb, .pop p => fO entry q (emb ∘ .pop) p
  | .load a q, emb, .here _ => .load a (emb (.load (.here q)))
  | .load _ q, emb, .load p => fO entry q (emb ∘ .load) p
  | .branch c q₁ q₂, emb, .here _ =>
      .branch c (emb (.qU (.here q₁))) (emb (.qV (.here q₂)))
  | .branch _ q₁ _, emb, .qU p => fO entry q₁ (emb ∘ .qU) p
  | .branch _ _ q₂, emb, .qV p => fO entry q₂ (emb ∘ .qV) p
  | .goto l, _, .here _ => .goto (entry ∘ l)
  | .halt, _, .here _ => .halt

lemma Ak {K Λ σ Sym PC : Type} [DecidableEq K]
    (entry : Λ → PC) (prog : PC → jX K PC σ Sym)
    (q : TM2.Stmt (fun _ : K ↦ Sym) Λ σ) (emb : e4 q → PC)
    (hprog : ∀ p, prog (emb p) = fO entry q emb p)
    (v : σ) (S : K → List Sym) :
    ∃ d, 1 ≤ d ∧ d ≤ g7 q ∧
      (cQ prog)^[d] (some (emb (.here q)), v, S) =
        let res := TM2.stepAux q v S
        (res.l.map entry, res.var, res.stk) := by
  induction q generalizing v S with
  | push k f q ih =>
    have h0 : cQ prog (some (emb (.here (.push k f q))), v, S) =
        (some (emb (.push (.here q))), v, Function.update S k (f v :: S k)) := by
      simp only [cQ, fF, hprog (.here _), fO]
      congr 1; congr 1; funext k'
      simp only [gC, hprog (.here _), fO]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .push) (fun p ↦ hprog (.push p)) v (Function.update S k (f v :: S k))
      with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [g7]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | peek k f q ih =>
    have h0 : cQ prog (some (emb (.here (.peek k f q))), v, S) =
        (some (emb (.peek (.here q))), f v (S k).head?, S) := by
      simp [cQ, fF, k8, gC, hprog (.here _), fO]
    rcases ih (emb ∘ .peek) (fun p ↦ hprog (.peek p)) (f v (S k).head?) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [g7]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | pop k f q ih =>
    have h0 : cQ prog (some (emb (.here (.pop k f q))), v, S) =
        (some (emb (.pop (.here q))), f v (S k).head?, Function.update S k (S k).tail) := by
      simp only [cQ, fF, k8, hprog (.here _), fO]
      congr 1; congr 1; funext k'
      simp only [gC, hprog (.here _), fO]
      by_cases hk : k = k'
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rcases ih (emb ∘ .pop) (fun p ↦ hprog (.pop p)) (f v (S k).head?)
      (Function.update S k (S k).tail) with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [g7]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | load a q ih =>
    have h0 : cQ prog (some (emb (.here (.load a q))), v, S) =
        (some (emb (.load (.here q))), a v, S) := by
      simp [cQ, fF, gC, hprog (.here _), fO]
    rcases ih (emb ∘ .load) (fun p ↦ hprog (.load p)) (a v) S with ⟨d, hd1, hdd, hrun⟩
    refine ⟨d + 1, by omega, by simp [g7]; omega, ?_⟩
    rw [Function.iterate_succ_apply, h0]; exact hrun
  | branch c q₁ q₂ ih₁ ih₂ =>
    cases hcv : c v
    · have h0 : cQ prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.qV (.here q₂))), v, S) := by
        simp [cQ, fF, gC, hprog (.here _), fO, hcv]
      rcases ih₂ (emb ∘ .qV) (fun p ↦ hprog (.qV p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [g7]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
    · have h0 : cQ prog (some (emb (.here (.branch c q₁ q₂))), v, S) =
          (some (emb (.qU (.here q₁))), v, S) := by
        simp [cQ, fF, gC, hprog (.here _), fO, hcv]
      rcases ih₁ (emb ∘ .qU) (fun p ↦ hprog (.qU p)) v S with ⟨d, hd1, hdd, hrun⟩
      refine ⟨d + 1, by omega, by simp [g7]; omega, ?_⟩
      rw [Function.iterate_succ_apply, h0]; simpa [TM2.stepAux, hcv] using hrun
  | goto l =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [cQ, fF, gC, hprog (.here _), fO, TM2.stepAux]
  | halt =>
    refine ⟨1, le_rfl, le_rfl, ?_⟩
    simp [cQ, fF, gC, hprog (.here _), fO, TM2.stepAux]

section Ao

def gd {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → ℕ
  | .push _ _ q => gd q + 1
  | .peek _ _ q | .pop _ _ q | .load _ q => gd q
  | .branch _ q₁ q₂ => gd q₁ + gd q₂
  | .goto _ | .halt => 0

def gY {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    (k : K) : (q : TM2.Stmt Γ Λ σ) → Fin (gd q) → σ → Option (Γ k)
  | .push k' f q, i, s =>
    Fin.lastCases (motive := fun _ ↦ Option (Γ k))
      (if h : k' = k then some (h ▸ f s) else none) (fun j ↦ gY k q j s) i
  | .peek _ _ q, i, s | .pop _ _ q, i, s | .load _ q, i, s => gY k q i s
  | .branch _ q₁ q₂, i, s =>
    Fin.addCases (motive := fun _ ↦ Option (Γ k))
      (fun j ↦ gY k q₁ j s) (fun j ↦ gY k q₂ j s) i
  | .goto _, i, _ | .halt, i, _ => Fin.elim0 i

abbrev oA (tm : FinTM2) : Type :=
  (tm.Γ tm.k₀) ⊕ (Σ l : tm.Λ, Fin (gd (tm.m l)) × tm.σ)

instance Lj (tm : FinTM2) : Fintype (oA tm) := by
  let _ := tm.ΛFin; let _ := tm.σFin; let _ := tm.Γk₀Fin; infer_instance

def qP (tm : FinTM2) (k : tm.K) : oA tm → Option (tm.Γ k)
  | .inl a => let _ := tm.kDecidableEq; if h : tm.k₀ = k then some (h ▸ a) else none
  | .inr ⟨l, idx, s⟩ => let _ := tm.kDecidableEq; gY k (tm.m l) idx s

def eJ {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ dW C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin dW)
    (ev : ∀ k, Fin C → Option (Γ k)) :
    (q : TM2.Stmt Γ Λ σ) → (Fin (gd q) × σ → Fin C) →
      TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin dW)
  | .push k _ q, mkC =>
    .push (eK k) (fun sv ↦ mkC (Fin.last _, eσ.symm sv))
      (eJ eK eΛ eσ ev q (fun p ↦ mkC (p.1.castSucc, p.2)))
  | .peek k f q, mkC =>
    .peek (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (eJ eK eΛ eσ ev q mkC)
  | .pop k f q, mkC =>
    .pop (eK k) (fun sv o ↦ eσ (f (eσ.symm sv) (o.bind (ev k))))
      (eJ eK eΛ eσ ev q mkC)
  | .load a q, mkC =>
    .load (fun sv ↦ eσ (a (eσ.symm sv))) (eJ eK eΛ eσ ev q mkC)
  | .branch c q₁ q₂, mkC =>
    .branch (fun sv ↦ c (eσ.symm sv))
      (eJ eK eΛ eσ ev q₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)))
      (eJ eK eΛ eσ ev q₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)))
  | .goto l, _ => .goto (fun sv ↦ eΛ (l (eσ.symm sv)))
  | .halt, _ => .halt

def g8 {K : Type} {Γ : K → Type} {Λ σ : Type}
    {nK nΛ dW C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin dW)
    (ev : ∀ k, Fin C → Option (Γ k))
    (u : TM2.Cfg (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin dW)) : TM2.Cfg Γ Λ σ :=
  ⟨u.l.map eΛ.symm, eσ.symm u.var, fun k ↦ (u.stk (eK k)).filterMap (ev k)⟩

end Ao

lemma zD {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type}
    {nK nΛ dW C : ℕ} (eK : K ≃ Fin nK) (eΛ : Λ ≃ Fin nΛ) (eσ : σ ≃ Fin dW)
    (ev : ∀ k, Fin C → Option (Γ k))
    (q : TM2.Stmt Γ Λ σ) (mkC : Fin (gd q) × σ → Fin C)
    (hmk : ∀ (i : Fin (gd q)) (s : σ) (k : K),
      ev k (mkC (i, s)) = gY k q i s)
    (v : Fin dW) (S : Fin nK → List (Fin C))
    (hS : ∀ k c, c ∈ S (eK k) → (ev k c).isSome) :
    (∀ k c, c ∈ (TM2.stepAux (eJ eK eΛ eσ ev q mkC) v S).stk (eK k) →
      (ev k c).isSome) ∧
    g8 eK eΛ eσ ev (TM2.stepAux (eJ eK eΛ eσ ev q mkC) v S) =
      TM2.stepAux q (eσ.symm v) (fun k ↦ (S (eK k)).filterMap (ev k)) := by
  induction q generalizing v S with
  | push k f q ih =>
    dsimp only [eJ, TM2.stepAux]
    have hev_last : ev k (mkC (Fin.last _, eσ.symm v)) = some (f (eσ.symm v)) := by
      simpa [gY] using hmk (Fin.last (gd q)) (eσ.symm v) k
    have hS' : ∀ k' c,
        c ∈ Function.update S (eK k) (mkC (Fin.last _, eσ.symm v) :: S (eK k)) (eK k') →
        (ev k' c).isSome := fun k' c hc ↦ by
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc
        rcases List.mem_cons.mp hc with rfl | hc <;> [simp [hev_last]; exact hS _ c hc]
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have hmk' : ∀ (j : Fin (gd q)) (s : σ) (k' : K),
        ev k' ((fun p : Fin (gd q) × σ ↦ mkC (p.1.castSucc, p.2)) (j, s)) =
          gY k' q j s := fun j s k' ↦ by
      simpa [gY] using hmk j.castSucc s k'
    have ⟨hinv, hdec⟩ := ih (fun p ↦ mkC (p.1.castSucc, p.2)) hmk' v _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [hev_last]); simp [hk, eK.injective.ne hk] ]
  | peek k f q ih =>
    dsimp only [eJ, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply, hhead])⟩
  | pop k f q ih =>
    dsimp only [eJ, TM2.stepAux]
    have hhead : (S (eK k)).head?.bind (ev k) = ((S (eK k)).filterMap (ev k)).head? := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have htail : ((S (eK k)).tail).filterMap (ev k) = ((S (eK k)).filterMap (ev k)).tail := by
      rcases hSk : S (eK k) with _ | ⟨c, cs⟩; · rfl
      have hc : (ev k c).isSome := hS k c (by simp [hSk])
      rcases hev : ev k c with _ | x <;> [ (rw [hev] at hc; cases hc); simp [hev] ]
    have hS' : ∀ k' c, c ∈ Function.update S (eK k) (S (eK k)).tail (eK k') → (ev k' c).isSome := by
      intro k' c hc
      by_cases hk : k' = k
      · subst hk; rw [Function.update_self] at hc; exact hS _ c (List.mem_of_mem_tail hc)
      · rw [Function.update_of_ne (eK.injective.ne hk)] at hc; exact hS _ c hc
    have ⟨hinv, hdec⟩ :=
      ih mkC hmk (eσ (f (eσ.symm v) ((S (eK k)).head?.bind (ev k)))) _ hS'
    refine ⟨hinv, hdec.trans ?_⟩
    rw [Equiv.symm_apply_apply, hhead]; congr 1; funext k'
    by_cases hk : k' = k <;> [ (subst hk; simp [htail]); simp [hk, eK.injective.ne hk] ]
  | load a q ih =>
    dsimp only [eJ, TM2.stepAux]
    have ⟨hinv, hdec⟩ := ih mkC hmk (eσ (a (eσ.symm v))) S hS
    exact ⟨hinv, hdec.trans (by rw [Equiv.symm_apply_apply])⟩
  | branch c q₁ q₂ ih₁ ih₂ =>
    dsimp only [eJ, TM2.stepAux]
    cases hc : c (eσ.symm v)
    · try dsimp only [Bool.cond_false]
      refine ih₂ (fun p ↦ mkC (Fin.natAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [gY] using hmk (Fin.natAdd (gd q₁) j) s k'
    · try dsimp only [Bool.cond_true]
      refine ih₁ (fun p ↦ mkC (Fin.castAdd _ p.1, p.2)) (fun j s k' ↦ ?_) v S hS
      simpa [gY] using hmk (Fin.castAdd (gd q₂) j) s k'
  | goto _ | halt => exact ⟨hS, by simp [eJ, TM2.stepAux, g8]⟩

structure cw (tm : FinTM2) where

  nK : ℕ

  e9 : ℕ

  dW : ℕ

  C : ℕ

  eK : tm.K ≃ Fin nK

  ev : ∀ k : tm.K, Fin C → Option (tm.Γ k)

  m5 : tm.Γ tm.k₀ → Fin C

  L6 : ∀ a, ev tm.k₀ (m5 a) = some a

  zj : Function.Injective m5

  qN : Fin e9

  u7 : Fin dW

  prog : Fin e9 → jX (Fin nK) (Fin e9) (Fin dW) (Fin C)

  maxDepth : ℕ

  Jt : 0 < maxDepth

  r6 :
    ∀ {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)} {T : ℕ},
      TM2OutputsInTime tm L (some L') T →
        let initCfg : ju (Fin nK) (Fin e9) (Fin dW) (Fin C) :=
          (some qN, u7, fun k ↦ if k = eK tm.k₀ then L.map m5 else [])
        let res := (cQ prog)^[maxDepth * T] initCfg
        res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head?

lemma C8 {tm : FinTM2} {L : List (tm.Γ tm.k₀)} {L' : List (tm.Γ tm.k₁)}
    {T : ℕ} (hout : TM2OutputsInTime tm L (some L') T) :
    let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
    let _ := tm.σFin; let _ := tm.Γk₀Fin
    let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
    let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
    let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
    let eC : oA tm ≃ Fin (Fintype.card (oA tm)) := Fintype.equivFin (oA tm)
    let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
    let dW := Fintype.card tm.σ; let C := Fintype.card (oA tm)
    let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ qP tm k (eC.symm c)
    let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin dW) :=
      fun l ↦ eJ eK eΛ eσ ev (tm.m (eΛ.symm l))
        (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
    let PC := Σ l : Fin nΛ, e4 (mUni l)
    let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
    let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
    let prog : Fin (Fintype.card PC) → jX (Fin nK) (Fin (Fintype.card PC)) (Fin dW) (Fin C) :=
      fun pc ↦
        let node := ePC.symm pc
        fO entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
    let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ g7 (mUni l))
    let m5 : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
    let initCfg : ju (Fin nK) (Fin (Fintype.card PC)) (Fin dW) (Fin C) :=
      (some (entry (eΛ tm.main)), eσ tm.initialState,
        fun k ↦ if k = eK tm.k₀ then L.map m5 else [])
    let res := (cQ prog)^[maxDepth * T] initCfg
    res.1 = none ∧ (res.2.2 (eK tm.k₁)).head?.bind (ev tm.k₁) = L'.head? := by
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : oA tm ≃ Fin (Fintype.card (oA tm)) := Fintype.equivFin (oA tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let dW := Fintype.card tm.σ; let C := Fintype.card (oA tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ qP tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin dW) :=
    fun l ↦ eJ eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, e4 (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (Fintype.card PC) → jX (Fin nK) (Fin (Fintype.card PC)) (Fin dW) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      fO entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ g7 (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, g7 (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ g7 (mUni l')) (Finset.mem_univ l)
  let m5 : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  have hinSym_ev : ∀ a, ev tm.k₀ (m5 a) = some a := fun a ↦ by simp [ev, m5, qP]
  have hsim : ∀ (s : ℕ) (ol : Option (Fin nΛ)) (v : Fin dW) (S : Fin nK → List (Fin C)),
      (∀ k c, c ∈ S (eK k) → (ev k c).isSome) →
      (flip bind tm.step)^[s] (some (g8 eK eΛ eσ ev ⟨ol, v, S⟩)) =
        some (haltList tm L') →
      ∃ d ≤ maxDepth * s,
        let res := (cQ prog)^[d] (ol.map entry, v, S)
        res.1 = none ∧ (∀ k c, c ∈ res.2.2 (eK k) → (ev k c).isSome) ∧
          (res.2.2 (eK tm.k₁)).filterMap (ev tm.k₁) = L' := by
    intro s; induction s with
    | zero =>
      intro ol v S hS h0
      have hcfg : g8 eK eΛ eσ ev ⟨ol, v, S⟩ = haltList tm L' := Option.some.inj h0
      cases ol with
      | none =>
        refine ⟨0, Nat.zero_le _, rfl, hS, ?_⟩
        simpa [g8, haltList] using
          congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.stk tm.k₁) hcfg
      | some l =>
        have hl := congrArg (fun c : TM2.Cfg tm.Γ tm.Λ tm.σ ↦ c.l) hcfg
        simp [g8, haltList] at hl
    | succ s ih =>
      intro ol v S hS hst
      cases ol with
      | none =>
        rw [Function.iterate_succ_apply] at hst
        have hs0 : flip bind tm.step (some (g8 eK eΛ eσ ev ⟨none, v, S⟩)) = none := rfl
        rw [hs0, q7] at hst; cases hst
      | some l =>
        have hmk : ∀ (i : Fin (gd (tm.m (eΛ.symm l)))) (st : tm.σ) (k : tm.K),
            ev k (eC (.inr ⟨eΛ.symm l, i, st⟩)) = gY k (tm.m (eΛ.symm l)) i st :=
          fun _ _ _ ↦ by simp [ev, qP]
        have ⟨hinv, hdec⟩ := zD eK eΛ eσ ev (tm.m (eΛ.symm l))
          (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩)) hmk v S hS
        have hs1 : tm.step (g8 eK eΛ eσ ev ⟨some l, v, S⟩) =
            some (g8 eK eΛ eσ ev (TM2.stepAux (mUni l) v S)) := by
          change some (TM2.stepAux (tm.m (eΛ.symm l)) (eσ.symm v)
            (fun k ↦ (S (eK k)).filterMap (ev k))) = _
          exact congrArg some hdec.symm
        rw [kd tm.step s hs1] at hst
        have hprog_l : ∀ p : e4 (mUni l),
            prog (ePC ⟨l, p⟩) = fO entry (mUni l) (fun q ↦ ePC ⟨l, q⟩) p := fun p ↦ by
          dsimp only [prog]; rw [Equiv.symm_apply_apply]
        obtain ⟨d₁, _, hd₁, hmicro₁⟩ := Ak entry prog (mUni l)
          (fun p ↦ ePC ⟨l, p⟩) hprog_l v S
        set nxt := TM2.stepAux (mUni l) v S
        obtain ⟨d₂, hd₂, hres⟩ := ih nxt.l nxt.var nxt.stk hinv hst
        refine ⟨d₁ + d₂, ?_, ?_⟩
        · have hd₁' : d₁ ≤ maxDepth := hd₁.trans (hDepth_ge l)
          rw [Nat.mul_succ]; omega
        · rw [Nat.add_comm d₁ d₂, Function.iterate_add_apply]
          have hmicro₁' :
              (cQ prog)^[d₁] (Option.map entry (some l), v, S) =
                (Option.map entry nxt.l, nxt.var, nxt.stk) := hmicro₁
          dsimp only; rw [hmicro₁']; exact hres
  let initS : Fin nK → List (Fin C) := fun k ↦ if k = eK tm.k₀ then L.map m5 else []
  have hinit_inv : ∀ k c, c ∈ initS (eK k) → (ev k c).isSome := fun k c hc ↦ by
    dsimp only [initS] at hc
    by_cases hk : k = tm.k₀
    · subst hk; rw [if_pos rfl] at hc
      rcases List.mem_map.mp hc with ⟨a, _, rfl⟩; simp [hinSym_ev]
    · rw [if_neg (eK.injective.ne hk)] at hc; cases hc
  have hinit_dec : g8 eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩ =
      initList tm L := by
    refine bT (by simp [g8, initList]) (by simp [g8, initList]) fun k ↦ ?_
    dsimp only [g8, initS]
    by_cases hk : k = tm.k₀
    · subst hk; rw [if_pos rfl, List.filterMap_map]
      have hflt : L.filterMap (ev tm.k₀ ∘ m5) = L := by
        have hgo : ∀ xs : List (tm.Γ tm.k₀), xs.filterMap (ev tm.k₀ ∘ m5) = xs := by
          intro xs; induction xs with
          | nil => rfl
          | cons a as ih => rw [List.filterMap_cons_some (by simpa using hinSym_ev a), ih]
        exact hgo L
      rw [hflt]; simp [initList]
    · rw [if_neg (eK.injective.ne hk), List.filterMap_nil]; simp [initList, hk]
  have hout_eq : (flip bind tm.step)^[hout.steps]
      (some (g8 eK eΛ eσ ev ⟨some (eΛ tm.main), eσ tm.initialState, initS⟩)) =
      some (haltList tm L') := by
    rw [hinit_dec]; exact hout.evals_in_steps
  obtain ⟨d, hd, hpc_none, hres_inv, hres_flt⟩ :=
    hsim hout.steps (some (eΛ tm.main)) (eσ tm.initialState) initS hinit_inv hout_eq
  change ((cQ prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).1 = none
    at hpc_none
  change ∀ (k : tm.K), ∀ c ∈ ((cQ prog)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK k), (ev k c).isSome = true
    at hres_inv
  change (((cQ prog)^[d]
    (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁)).filterMap (ev tm.k₁) =
    L' at hres_flt
  have hdT : d ≤ maxDepth * T := hd.trans (Nat.mul_le_mul_left maxDepth hout.steps_le_m)
  obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le hdT
  dsimp only
  have hres_eq :
      (cQ prog)^[maxDepth * T] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) =
        (cQ prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS) := by
    rw [hrem, Nat.add_comm d rem, Function.iterate_add_apply]
    rcases hr : (cQ prog)^[d] (some (entry (eΛ tm.main)), eσ tm.initialState, initS)
      with ⟨opc, v, S⟩
    rw [hr] at hpc_none; dsimp only at hpc_none; subst hpc_none
    exact zB prog v S rem
  rw [hres_eq]
  refine ⟨hpc_none, ?_⟩
  rw [← hres_flt]
  rcases hSk : ((cQ prog)^[d]
      (some (entry (eΛ tm.main)), eσ tm.initialState, initS)).2.2 (eK tm.k₁) with _ | ⟨c, cs⟩
  · simp
  · have hc : (ev tm.k₁ c).isSome := hres_inv tm.k₁ c (by simp [hSk])
    rcases hev : ev tm.k₁ c with _ | x
    · rw [hev] at hc; cases hc
    · simp only [List.head?_cons, Option.bind_some, List.filterMap_cons_some hev]
      exact hev

noncomputable def Gq (tm : FinTM2) : cw tm :=
  let _ := tm.kDecidableEq; let _ := tm.kFin; let _ := tm.ΛFin
  let _ := tm.σFin; let _ := tm.Γk₀Fin
  let eK : tm.K ≃ Fin (Fintype.card tm.K) := Fintype.equivFin tm.K
  let eΛ : tm.Λ ≃ Fin (Fintype.card tm.Λ) := Fintype.equivFin tm.Λ
  let eσ : tm.σ ≃ Fin (Fintype.card tm.σ) := Fintype.equivFin tm.σ
  let eC : oA tm ≃ Fin (Fintype.card (oA tm)) := Fintype.equivFin (oA tm)
  let nK := Fintype.card tm.K; let nΛ := Fintype.card tm.Λ
  let dW := Fintype.card tm.σ; let C := Fintype.card (oA tm)
  let ev : ∀ k, Fin C → Option (tm.Γ k) := fun k c ↦ qP tm k (eC.symm c)
  let mUni : Fin nΛ → TM2.Stmt (fun _ : Fin nK ↦ Fin C) (Fin nΛ) (Fin dW) :=
    fun l ↦ eJ eK eΛ eσ ev (tm.m (eΛ.symm l))
      (fun p ↦ eC (.inr ⟨eΛ.symm l, p.1, p.2⟩))
  let PC := Σ l : Fin nΛ, e4 (mUni l)
  let ePC : PC ≃ Fin (Fintype.card PC) := Fintype.equivFin PC
  let entry : Fin nΛ → Fin (Fintype.card PC) := fun l ↦ ePC ⟨l, .here (mUni l)⟩
  let prog : Fin (Fintype.card PC) → jX (Fin nK) (Fin (Fintype.card PC)) (Fin dW) (Fin C) :=
    fun pc ↦
      let node := ePC.symm pc
      fO entry (mUni node.1) (fun p ↦ ePC ⟨node.1, p⟩) node.2
  let maxDepth : ℕ := Finset.univ.sup (fun l : Fin nΛ ↦ g7 (mUni l))
  have hDepth_ge : ∀ l : Fin nΛ, g7 (mUni l) ≤ maxDepth := fun l ↦
    Finset.le_sup (f := fun l' : Fin nΛ ↦ g7 (mUni l')) (Finset.mem_univ l)
  have hDepth_pos : 0 < maxDepth := by
    have h1 := DJ (mUni (eΛ tm.main))
    have h2 := hDepth_ge (eΛ tm.main); omega
  let m5 : tm.Γ tm.k₀ → Fin C := fun a ↦ eC (.inl a)
  { nK := nK, e9 := Fintype.card PC, dW := dW, C := C, eK := eK, ev := ev,
    m5 := m5,
    L6 := fun a ↦ by simp [ev, m5, qP],
    zj := fun a b h ↦ by have h' := eC.injective h; cases h'; rfl,
    qN := entry (eΛ tm.main), u7 := eσ tm.initialState, prog := prog,
    maxDepth := maxDepth, Jt := hDepth_pos,
    r6 := fun hout ↦ by exact C8 hout }

end Computability

end

end Od

section Oe

section

namespace Computability

open Turing

def eD : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => Nat.log2 (n + 1) + 1

lemma xT (N : ℕ) : 0 < eD N := by
  cases N with
  | zero => decide
  | succ n => cases n with | zero => decide | succ _ => simp [eD]

theorem qd {N x : ℕ} (hx : x < N) : x < 2 ^ eD N := by
  cases N with
  | zero => omega
  | succ n =>
    cases n with
    | zero =>
      obtain rfl : x = 0 := by omega
      decide
    | succ n =>
      dsimp only [eD]
      have hlt : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) := Nat.lt_log2_self
      omega

def iO : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * iO (f ∘ Fin.succ)

@[simp] lemma KB (f : Fin 0 → Bool) : iO f = 0 := rfl

@[simp] lemma B6 {w : ℕ} (f : Fin (w + 1) → Bool) :
    iO f = (if f 0 then 1 else 0) + 2 * iO (f ∘ Fin.succ) := rfl

lemma pJ {w x : ℕ} (hx : x < 2 ^ w) :
    iO (fun i : Fin w ↦ Nat.testBit x i.1) = x := by
  induction w generalizing x with
  | zero =>
    obtain rfl : x = 0 := by omega
    rfl
  | succ w ih =>
    rw [B6]
    have htl : ((fun i : Fin (w + 1) ↦ Nat.testBit x i.1) ∘ Fin.succ) =
        (fun i : Fin w ↦ Nat.testBit (x / 2) i.1) := by
      funext i; simp [Function.comp_apply, Nat.testBit_div_two]
    rw [htl, ih (by rw [pow_succ'] at hx; omega)]
    have h0 : Nat.testBit x 0 = (x % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_zero, Nat.one_and_eq_mod_two]
    change (if Nat.testBit x 0 = true then 1 else 0) + 2 * (x / 2) = x
    rw [h0]
    cases hmod : x % 2 with
    | zero => simp; omega
    | succ r =>
      have : r = 0 := by omega
      subst this; simp; omega

def iw (N : ℕ) (o : Option (Fin N)) (i : Fin (eD (N + 1))) : Bool :=
  Nat.testBit (match o with | none => 0 | some x => x.1 + 1) i.1

def aY (N : ℕ) (f : Fin (eD (N + 1)) → Bool) : Option (Fin N) :=
  match iO f with
  | 0 => none
  | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none

lemma uO (N : ℕ) (f : Fin (eD (N + 1)) → Bool) :
    aY N f =
      match iO f with
      | 0 => none
      | k + 1 => if hk : k < N then some ⟨k, hk⟩ else none := rfl

@[simp] theorem cD (N : ℕ) (o : Option (Fin N)) :
    aY N (iw N o) = o := by
  cases o with
  | none =>
    have hd : iO (iw N none) = 0 :=
      pJ (qd (Nat.zero_lt_succ N))
    rw [uO, hd]
  | some x =>
    have hd : iO (iw N (some x)) = x.1 + 1 :=
      pJ (qd (Nat.succ_lt_succ x.2))
    rw [uO, hd]; simp [x.2]

def kC (e9 dW : ℕ) (opc : Option (Fin e9)) (v : Fin dW)
    (i : Fin (eD (e9 + 1) + eD dW)) : Bool :=
  if h : i.1 < eD (e9 + 1) then iw e9 opc ⟨i.1, h⟩
  else Nat.testBit v.1 (i.1 - eD (e9 + 1))

def cO (e9 dW : ℕ) (f : Fin (eD (e9 + 1) + eD dW) → Bool) :
    Option (Fin e9) × Option (Fin dW) :=
  let opc := aY e9 (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
  let vn := iO (fun i : Fin (eD dW) ↦
    f ⟨eD (e9 + 1) + i.1, Nat.add_lt_add_left i.2 _⟩)
  (opc, if hv : vn < dW then some ⟨vn, hv⟩ else none)

lemma B7 (e9 dW : ℕ) (f : Fin (eD (e9 + 1) + eD dW) → Bool) :
    cO e9 dW f =
      let opc := aY e9 (fun i ↦ f ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩)
      let vn := iO (fun i : Fin (eD dW) ↦
        f ⟨eD (e9 + 1) + i.1, Nat.add_lt_add_left i.2 _⟩)
      (opc, if hv : vn < dW then some ⟨vn, hv⟩ else none) := rfl

@[simp] theorem gJ {e9 dW : ℕ}
    (opc : Option (Fin e9)) (v : Fin dW) :
    cO e9 dW (kC e9 dW opc v) = (opc, some v) := by
  have h1 : (fun i : Fin (eD (e9 + 1)) ↦
      kC e9 dW opc v ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) =
      iw e9 opc := by
    funext i; simp [kC, i.2]
  have h2 : iO (fun i : Fin (eD dW) ↦
      kC e9 dW opc v ⟨eD (e9 + 1) + i.1, Nat.add_lt_add_left i.2 _⟩) = v.1 := by
    have hf : (fun i : Fin (eD dW) ↦
        kC e9 dW opc v ⟨eD (e9 + 1) + i.1, Nat.add_lt_add_left i.2 _⟩) =
        (fun i : Fin (eD dW) ↦ Nat.testBit v.1 i.1) := by
      funext i
      simp [kC, show ¬ (eD (e9 + 1) + i.1 < eD (e9 + 1)) by omega]
    rw [hf]; exact pJ (qd v.2)
  rw [B7]; dsimp only
  rw [h1, cD, h2]
  simp [v.2]

abbrev aO {tm : FinTM2} (M : cw tm) : ℕ :=
  eD (M.e9 + 1) + eD M.dW

abbrev aP {tm : FinTM2} (M : cw tm) : ℕ :=
  eD (M.C + 1)

lemma A9 {tm : FinTM2} (M : cw tm) :
    aP M = eD (M.C + 1) := rfl

def jv {tm : FinTM2} (M : cw tm) :
    (Fin (aO M) → Bool) → Bool := fun w ↦
  decide (cO M.e9 M.dW w = (some M.qN, some M.u7))

lemma uW {tm : FinTM2} (M : cw tm) (w : Fin (aO M) → Bool) :
    jv M w = decide (cO M.e9 M.dW w = (some M.qN, some M.u7)) :=
  rfl

def ko {tm : FinTM2} (M : cw tm) :
    (Fin (2 * aO M + aP M) → Bool) → Bool := fun w ↦
  let c0 := cO M.e9 M.dW
    fun i ↦ w ⟨i.1, by dsimp only [aO] at i ⊢; omega⟩
  let hs := aY M.C
    fun i ↦ w ⟨aO M + i.1, by dsimp only [aO, aP] at i ⊢; omega⟩
  let c1 := cO M.e9 M.dW
    fun i ↦ w ⟨aO M + aP M + i.1,
      by dsimp only [aO, aP] at i ⊢; omega⟩
  match c0.2, c1.2 with
  | some v0, some v1 =>
    let nxt := fF M.prog c0.1 v0 hs
    decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
  | _, _ => false

lemma DK {tm : FinTM2} (M : cw tm)
    (w : Fin (2 * aO M + aP M) → Bool) :
    ko M w =
      let c0 := cO M.e9 M.dW
        fun i ↦ w ⟨i.1, by dsimp only [aO] at i ⊢; omega⟩
      let hs := aY M.C
        fun i ↦ w ⟨aO M + i.1, by dsimp only [aO, aP] at i ⊢; omega⟩
      let c1 := cO M.e9 M.dW
        fun i ↦ w ⟨aO M + aP M + i.1,
          by dsimp only [aO, aP] at i ⊢; omega⟩
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := fF M.prog c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := rfl

def gW {tm : FinTM2} (M : cw tm) (k : Fin M.nK) :
    (Fin (aO M + 2 * aP M) → Bool) → Bool := fun w ↦
  let c0 := cO M.e9 M.dW
    fun i ↦ w ⟨i.1, by dsimp only [aO] at i ⊢; omega⟩
  let hs := aY M.C
    fun i ↦ w ⟨aO M + i.1, by dsimp only [aO, aP] at i ⊢; omega⟩
  let top := aY M.C
    fun i ↦ w ⟨aO M + aP M + i.1,
      by dsimp only [aO, aP] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => true
  | some pc, some _ =>
    match M.prog pc with
    | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
    | _ => true
  | _, _ => false

lemma DM {tm : FinTM2} (M : cw tm) (k : Fin M.nK)
    (w : Fin (aO M + 2 * aP M) → Bool) :
    gW M k w =
      let c0 := cO M.e9 M.dW
        fun i ↦ w ⟨i.1, by dsimp only [aO] at i ⊢; omega⟩
      let hs := aY M.C
        fun i ↦ w ⟨aO M + i.1, by dsimp only [aO, aP] at i ⊢; omega⟩
      let top := aY M.C
        fun i ↦ w ⟨aO M + aP M + i.1,
          by dsimp only [aO, aP] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match M.prog pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := rfl

def fq {tm : FinTM2} (M : cw tm) (k : Fin M.nK) (isZero isLast : Bool) :
    (Fin (aO M + 4 * aP M) → Bool) → Bool := fun w ↦
  let c0 := cO M.e9 M.dW
    fun i ↦ w ⟨i.1, by dsimp only [aO] at i ⊢; omega⟩
  let left := aY M.C
    fun i ↦ w ⟨aO M + i.1, by dsimp only [aO, aP] at i ⊢; omega⟩
  let cur := aY M.C
    fun i ↦ w ⟨aO M + aP M + i.1,
      by dsimp only [aO, aP] at i ⊢; omega⟩
  let right := aY M.C
    fun i ↦ w ⟨aO M + 2 * aP M + i.1,
      by dsimp only [aO, aP] at i ⊢; omega⟩
  let next := aY M.C
    fun i ↦ w ⟨aO M + 3 * aP M + i.1,
      by dsimp only [aO, aP] at i ⊢; omega⟩
  match c0.1, c0.2 with
  | none, some _ => decide (next = cur)
  | some pc, some v0 =>
    match M.prog pc with
    | .push k' f _ =>
      if k' = k then decide (next = if isZero then some (f v0) else left)
      else decide (next = cur)
    | .pop k' _ _ =>
      if k' = k then decide (next = if isLast then none else right)
      else decide (next = cur)
    | _ => decide (next = cur)
  | _, _ => false

lemma DN {tm : FinTM2} (M : cw tm) (k : Fin M.nK) (isZero isLast : Bool)
    (w : Fin (aO M + 4 * aP M) → Bool) :
    fq M k isZero isLast w =
      let c0 := cO M.e9 M.dW
        fun i ↦ w ⟨i.1, by dsimp only [aO] at i ⊢; omega⟩
      let left := aY M.C
        fun i ↦ w ⟨aO M + i.1, by dsimp only [aO, aP] at i ⊢; omega⟩
      let cur := aY M.C
        fun i ↦ w ⟨aO M + aP M + i.1,
          by dsimp only [aO, aP] at i ⊢; omega⟩
      let right := aY M.C
        fun i ↦ w ⟨aO M + 2 * aP M + i.1,
          by dsimp only [aO, aP] at i ⊢; omega⟩
      let next := aY M.C
        fun i ↦ w ⟨aO M + 3 * aP M + i.1,
          by dsimp only [aO, aP] at i ⊢; omega⟩
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match M.prog pc with
        | .push k' f _ =>
          if k' = k then decide (next = if isZero then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if isLast then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := rfl

def d6 {tm : FinTM2} (M : cw tm) (o : Option (Fin M.C)) :
    (Fin (aP M) → Bool) → Bool := fun w ↦
  decide (aY M.C w = o)

lemma kD {tm : FinTM2} (M : cw tm) (o : Option (Fin M.C))
    (w : Fin (aP M) → Bool) :
    d6 M o w = decide (aY M.C w = o) := rfl

def jK {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C) :
    (Fin (aP M) → Bool) → Bool := fun w ↦
  match aY M.C w with
  | none => true
  | some c => decide (c = inR false ∨ c = inR true)

lemma q5 {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C)
    (w : Fin (aP M) → Bool) :
    jK M inR w =
      match aY M.C w with
      | none => true
      | some c => decide (c = inR false ∨ c = inR true) := rfl

def jw {tm : FinTM2} (M : cw tm) :
    (Fin (aP M + aP M) → Bool) → Bool := fun w ↦
  let prev := aY M.C
    fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
  let cur := aY M.C
    fun i ↦ w ⟨aP M + i.1, Nat.add_lt_add_left i.2 _⟩
  match prev with
  | none => decide (cur = none)
  | some _ => true

lemma xW {tm : FinTM2} (M : cw tm)
    (w : Fin (aP M + aP M) → Bool) :
    jw M w =
      let prev := aY M.C
        fun i ↦ w ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩
      let cur := aY M.C
        fun i ↦ w ⟨aP M + i.1, Nat.add_lt_add_left i.2 _⟩
      match prev with
      | none => decide (cur = none)
      | some _ => true := rfl

def jE {tm : FinTM2} (M : cw tm) (aE : Fin M.C → Bool) :
    (Fin (aO M + aP M) → Bool) → Bool := fun w ↦
  let c := cO M.e9 M.dW
    fun i ↦ w ⟨i.1, by dsimp only [aO] at i ⊢; omega⟩
  let top := aY M.C
    fun i ↦ w ⟨aO M + i.1, by dsimp only [aO, aP] at i ⊢; omega⟩
  match c.1, c.2, top with
  | none, some _, some sym => aE sym
  | _, _, _ => false

lemma B8 {tm : FinTM2} (M : cw tm) (aE : Fin M.C → Bool)
    (w : Fin (aO M + aP M) → Bool) :
    jE M aE w =
      let c := cO M.e9 M.dW
        fun i ↦ w ⟨i.1, by dsimp only [aO] at i ⊢; omega⟩
      let top := aY M.C
        fun i ↦ w ⟨aO M + i.1, by dsimp only [aO, aP] at i ⊢; omega⟩
      match c.1, c.2, top with
      | none, some _, some sym => aE sym
      | _, _, _ => false := rfl

def dS {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C)
    (aE : Fin M.C → Bool) : ℕ :=
  let b1 := max (bD (jv M)).2 (bD (ko M)).2
  let b2 := max (bD (d6 M none)).2
    (max (bD (jK M inR)).2
      (max (bD (jw M)).2
        (bD (jE M aE)).2))
  let b3 := Finset.univ.sup fun k : Fin M.nK ↦ (bD (gW M k)).2
  let b4 := Finset.univ.sup fun c : Fin M.C ↦ (bD (d6 M (some c))).2
  let b5 := Finset.univ.sup fun p : Fin M.nK × Bool × Bool ↦
    (bD (fq M p.1 p.2.1 p.2.2)).2
  max 1 (max b1 (max b2 (max b3 (max b4 b5))))

lemma BK {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (bD (jv M)).2 ≤ dS M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma Eh {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (bD (ko M)).2 ≤ dS M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))

lemma wO {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (bD (d6 M none)).2 ≤ dS M inR acc :=
  le_trans (le_max_left _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

lemma zE {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (bD (jK M inR)).2 ≤ dS M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))

lemma y3 {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (bD (jw M)).2 ≤ dS M inR acc :=
  le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma C9 {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) :
    (bD (jE M acc)).2 ≤ dS M inR acc :=
  le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma Ej {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) :
    (bD (gW M k)).2 ≤ dS M inR acc :=
  le_trans (Finset.le_sup (f := fun k' ↦ (bD (gW M k')).2)
    (Finset.mem_univ k))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))))

lemma B9 {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (c : Fin M.C) :
    (bD (d6 M (some c))).2 ≤ dS M inR acc :=
  le_trans (Finset.le_sup (f := fun c' ↦ (bD (d6 M (some c'))).2)
    (Finset.mem_univ c))
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

lemma Ek {tm : FinTM2} (M : cw tm) (inR : Bool → Fin M.C)
    (acc : Fin M.C → Bool) (k : Fin M.nK) (z l : Bool) :
    (bD (fq M k z l)).2 ≤ dS M inR acc :=
  le_trans (Finset.le_sup
    (f := fun p : Fin M.nK × Bool × Bool ↦ (bD (fq M p.1 p.2.1 p.2.2)).2)
    (Finset.mem_univ (k, z, l)))
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))

structure bC (tm : FinTM2) where

  M : cw tm

  inR : Bool → Fin M.C

  Bk : Function.Injective inR

  aE : Fin M.C → Bool

  c7 : List (Fin M.C)

  Q : ℕ

  T : ℕ

  S : ℕ

  hS : c7.length + Q + T + 1 ≤ S

namespace bC

variable {tm : FinTM2} (P : bC tm)

lemma r8 : 0 < P.S := by have := P.hS; omega

def cP : ℕ := aO P.M + aP P.M + P.M.nK * P.S * aP P.M

lemma pU : P.cP = aO P.M + aP P.M + P.M.nK * P.S * aP P.M :=
  rfl

def bU : ℕ := (P.T + 1) * P.cP

lemma El : P.bU = (P.T + 1) * P.cP := rfl

def lJ (t b : ℕ) : ℕ := t * P.cP + b

lemma p9 (t b : ℕ) : P.lJ t b = t * P.cP + b := rfl

def tw (t b : ℕ) : ℕ := t * P.cP + aO P.M + b

lemma Dm (t b : ℕ) : P.tw t b = t * P.cP + aO P.M + b := rfl

def i9 (t k j b : ℕ) : ℕ :=
  t * P.cP + aO P.M + aP P.M + (k * P.S + j) * aP P.M + b

lemma rT (t k j b : ℕ) :
    P.i9 t k j b =
      t * P.cP + aO P.M + aP P.M + (k * P.S + j) * aP P.M + b := rfl

lemma JT {t b : ℕ} (ht : t ≤ P.T) (hb : b < aO P.M) :
    P.lJ t b < P.bU := by
  have h1 : aO P.M ≤ P.cP := by dsimp only [cP]; omega
  have h2 : t * P.cP + b < (t + 1) * P.cP := by rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

lemma JX {t b : ℕ} (ht : t ≤ P.T) (hb : b < aP P.M) :
    P.tw t b < P.bU := by
  have h1 : aO P.M + aP P.M ≤ P.cP := by dsimp only [cP]; omega
  have h2 : t * P.cP + aO P.M + b < (t + 1) * P.cP := by
    rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

lemma En {t k j b : ℕ} (ht : t ≤ P.T) (hk : k < P.M.nK) (hj : j < P.S)
    (hb : b < aP P.M) : P.i9 t k j b < P.bU := by
  have hkj : k * P.S + j < P.M.nK * P.S := by
    calc k * P.S + j < k * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ hk
  have hkjb : (k * P.S + j) * aP P.M + b < P.M.nK * P.S * aP P.M := by
    calc (k * P.S + j) * aP P.M + b
        < (k * P.S + j) * aP P.M + aP P.M := Nat.add_lt_add_left hb _
      _ = (k * P.S + j + 1) * aP P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * aP P.M := Nat.mul_le_mul_right _ hkj
  have hrow : aO P.M + aP P.M + ((k * P.S + j) * aP P.M + b) <
      P.cP := by
    dsimp only [cP]; omega
  have h2 : P.i9 t k j b < (t + 1) * P.cP := by
    dsimp only [i9]; rw [Nat.add_one_mul]; omega
  exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (Nat.succ_le_succ ht))

def c9 (t : ℕ) (ht : t ≤ P.T) (i : Fin (aO P.M)) : Fin P.bU :=
  ⟨P.lJ t i.1, P.JT ht i.2⟩

@[simp]
lemma Gt (t : ℕ) (ht : t ≤ P.T) (i : Fin (aO P.M)) :
    (P.c9 t ht i).1 = P.lJ t i.1 := rfl

def jR (t : ℕ) (ht : t ≤ P.T) (i : Fin (aP P.M)) : Fin P.bU :=
  ⟨P.tw t i.1, P.JX ht i.2⟩

@[simp]
lemma M8 (t : ℕ) (ht : t ≤ P.T) (i : Fin (aP P.M)) :
    (P.jR t ht i).1 = P.tw t i.1 := rfl

def cE (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (aP P.M)) : Fin P.bU :=
  ⟨P.i9 t k.1 j i.1, P.En ht k.2 hj i.2⟩

lemma Gv (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (aP P.M)) :
    P.cE t ht k j hj i = ⟨P.i9 t k.1 j i.1, P.En ht k.2 hj i.2⟩ := rfl

@[simp]
lemma mC (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (aP P.M)) :
    (P.cE t ht k j hj i).1 = P.i9 t k.1 j i.1 := rfl

def f6 {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) : Fin N :=
  if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩

lemma y6 {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    f6 u v i = if h : i.1 < m₁ then u ⟨i.1, h⟩ else v ⟨i.1 - m₁, by omega⟩ := rfl

@[simp]
lemma Md {m₁ m₂ N : ℕ} (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N)
    (i : Fin (m₁ + m₂)) :
    (f6 u v i).1 =
      if h : i.1 < m₁ then (u ⟨i.1, h⟩).1 else (v ⟨i.1 - m₁, by omega⟩).1 := by
  dsimp only [f6]; split_ifs <;> rfl

lemma tA {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₁) :
    (base ∘ f6 u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩ = base (u i) := by
  simp [Function.comp_apply, f6, i.2]

lemma rV {α : Type*} {m₁ m₂ N : ℕ} (base : Fin N → α)
    (u : Fin m₁ → Fin N) (v : Fin m₂ → Fin N) (i : Fin m₂) :
    (base ∘ f6 u v) ⟨m₁ + i.1, Nat.add_lt_add_left i.2 _⟩ = base (v i) := by
  simp [Function.comp_apply, f6, show ¬ (m₁ + i.1 < m₁) by omega]

def iQ (t : ℕ) (ht : t < P.T) :
    Fin (2 * aO P.M + aP P.M) → Fin P.bU := fun i ↦
  if h1 : i.1 < aO P.M then P.c9 t (Nat.le_of_lt ht) ⟨i.1, h1⟩
  else if h2 : i.1 < aO P.M + aP P.M then
    P.jR t (Nat.le_of_lt ht) ⟨i.1 - aO P.M, by omega⟩
  else P.c9 (t + 1) ht ⟨i.1 - (aO P.M + aP P.M), by omega⟩

lemma rJ (t : ℕ) (ht : t < P.T) (i : Fin (2 * aO P.M + aP P.M)) :
    P.iQ t ht i =
      if h1 : i.1 < aO P.M then P.c9 t (Nat.le_of_lt ht) ⟨i.1, h1⟩
      else if h2 : i.1 < aO P.M + aP P.M then
        P.jR t (Nat.le_of_lt ht) ⟨i.1 - aO P.M, by omega⟩
      else P.c9 (t + 1) ht ⟨i.1 - (aO P.M + aP P.M), by omega⟩ := rfl

@[simp]
lemma Da (t : ℕ) (ht : t < P.T) (i : Fin (2 * aO P.M + aP P.M)) :
    (P.iQ t ht i).1 =
      if i.1 < aO P.M then P.lJ t i.1
      else if i.1 < aO P.M + aP P.M then P.tw t (i.1 - aO P.M)
      else P.lJ (t + 1) (i.1 - (aO P.M + aP P.M)) := by
  dsimp only [iQ, c9, jR]; split_ifs <;> rfl

def g4 (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    Fin (aO P.M + 2 * aP P.M) → Fin P.bU := fun i ↦
  if h1 : i.1 < aO P.M then P.c9 t ht ⟨i.1, h1⟩
  else if h2 : i.1 < aO P.M + aP P.M then
    P.jR t ht ⟨i.1 - aO P.M, by omega⟩
  else P.cE t ht k 0 P.r8 ⟨i.1 - (aO P.M + aP P.M), by omega⟩

lemma qL (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (aO P.M + 2 * aP P.M)) :
    P.g4 t ht k i =
      if h1 : i.1 < aO P.M then P.c9 t ht ⟨i.1, h1⟩
      else if h2 : i.1 < aO P.M + aP P.M then
        P.jR t ht ⟨i.1 - aO P.M, by omega⟩
      else P.cE t ht k 0 P.r8 ⟨i.1 - (aO P.M + aP P.M), by omega⟩ := rfl

@[simp]
lemma Cc (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK)
    (i : Fin (aO P.M + 2 * aP P.M)) :
    (P.g4 t ht k i).1 =
      if i.1 < aO P.M then P.lJ t i.1
      else if i.1 < aO P.M + aP P.M then P.tw t (i.1 - aO P.M)
      else P.i9 t k.1 0 (i.1 - (aO P.M + aP P.M)) := by
  dsimp only [g4, c9, jR, cE]; split_ifs <;> rfl

def fG (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    Fin (aO P.M + 4 * aP P.M) → Fin P.bU := fun i ↦
  let ht0 := Nat.le_of_lt ht
  let jLeft := j - 1
  let jRight := if j + 1 < P.S then j + 1 else j
  have hjL : jLeft < P.S := by omega
  have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
  if h0 : i.1 < aO P.M then P.c9 t ht0 ⟨i.1, h0⟩
  else if h1 : i.1 < aO P.M + aP P.M then
    P.cE t ht0 k jLeft hjL ⟨i.1 - aO P.M, by omega⟩
  else if h2 : i.1 < aO P.M + 2 * aP P.M then
    P.cE t ht0 k j hj ⟨i.1 - (aO P.M + aP P.M), by omega⟩
  else if h3 : i.1 < aO P.M + 3 * aP P.M then
    P.cE t ht0 k jRight hjR ⟨i.1 - (aO P.M + 2 * aP P.M), by omega⟩
  else P.cE (t + 1) ht k j hj ⟨i.1 - (aO P.M + 3 * aP P.M), by omega⟩

lemma mL (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (aO P.M + 4 * aP P.M)) :
    P.fG t ht k j hj i =
      let ht0 := Nat.le_of_lt ht
      let jLeft := j - 1
      let jRight := if j + 1 < P.S then j + 1 else j
      have hjL : jLeft < P.S := by omega
      have hjR : jRight < P.S := by dsimp only [jRight]; split_ifs <;> omega
      if h0 : i.1 < aO P.M then P.c9 t ht0 ⟨i.1, h0⟩
      else if h1 : i.1 < aO P.M + aP P.M then
        P.cE t ht0 k jLeft hjL ⟨i.1 - aO P.M, by omega⟩
      else if h2 : i.1 < aO P.M + 2 * aP P.M then
        P.cE t ht0 k j hj ⟨i.1 - (aO P.M + aP P.M), by omega⟩
      else if h3 : i.1 < aO P.M + 3 * aP P.M then
        P.cE t ht0 k jRight hjR ⟨i.1 - (aO P.M + 2 * aP P.M), by omega⟩
      else P.cE (t + 1) ht k j hj ⟨i.1 - (aO P.M + 3 * aP P.M), by omega⟩ :=
  rfl

@[simp]
lemma Db (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (i : Fin (aO P.M + 4 * aP P.M)) :
    (P.fG t ht k j hj i).1 =
      if i.1 < aO P.M then P.lJ t i.1
      else if i.1 < aO P.M + aP P.M then
        P.i9 t k.1 (j - 1) (i.1 - aO P.M)
      else if i.1 < aO P.M + 2 * aP P.M then
        P.i9 t k.1 j (i.1 - (aO P.M + aP P.M))
      else if i.1 < aO P.M + 3 * aP P.M then
        P.i9 t k.1 (if j + 1 < P.S then j + 1 else j)
          (i.1 - (aO P.M + 2 * aP P.M))
      else P.i9 (t + 1) k.1 j (i.1 - (aO P.M + 3 * aP P.M)) := by
  dsimp only [fG, c9, cE]; split_ifs <;> rfl

def eO (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) : kL P.bU :=
  let w := P.cE 0 (Nat.zero_le _) k j hj
  if k = P.M.eK tm.k₀ then
    if hj_in : j < P.c7.length then
      ⟨aP P.M, d6 P.M (some (P.c7[j]'hj_in)), w⟩
    else if j < P.c7.length + P.Q then
      ⟨aP P.M, jK P.M P.inR, w⟩
    else
      ⟨aP P.M, d6 P.M none, w⟩
  else
    ⟨aP P.M, d6 P.M none, w⟩

lemma jS (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.eO k j hj =
      let w := P.cE 0 (Nat.zero_le _) k j hj
      if k = P.M.eK tm.k₀ then
        if hj_in : j < P.c7.length then
          ⟨aP P.M, d6 P.M (some (P.c7[j]'hj_in)), w⟩
        else if j < P.c7.length + P.Q then
          ⟨aP P.M, jK P.M P.inR, w⟩
        else
          ⟨aP P.M, d6 P.M none, w⟩
      else
        ⟨aP P.M, d6 P.M none, w⟩ := rfl

def jT (r : ℕ) (hr : r + 1 < P.Q) : kL P.bU :=
  have hj0 : P.c7.length + r < P.S := by have := P.hS; omega
  have hj1 : P.c7.length + (r + 1) < P.S := by have := P.hS; omega
  ⟨aP P.M + aP P.M, jw P.M,
    f6 (P.cE 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.c7.length + r) hj0)
      (P.cE 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.c7.length + (r + 1)) hj1)⟩

lemma oI (r : ℕ) (hr : r + 1 < P.Q) :
    P.jT r hr =
      ⟨aP P.M + aP P.M, jw P.M,
        f6 (P.cE 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.c7.length + r)
          (by have := P.hS; omega))
          (P.cE 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.c7.length + (r + 1))
            (by have := P.hS; omega))⟩ := rfl

def jG (t : ℕ) (ht : t < P.T) : List (kL P.bU) :=
  (⟨2 * aO P.M + aP P.M, ko P.M,
      P.iQ t ht⟩ : kL P.bU) ::
    ((List.finRange P.M.nK).map fun k ↦
      (⟨aO P.M + 2 * aP P.M, gW P.M k,
        P.g4 t (Nat.le_of_lt ht) k⟩ : kL P.bU)) ++
    ((List.finRange P.M.nK).flatMap fun k ↦
      (List.finRange P.S).map fun j ↦
        (⟨aO P.M + 4 * aP P.M, fq P.M k (j.1 == 0) (j.1 + 1 == P.S),
          P.fG t ht k j.1 j.2⟩ : kL P.bU))

lemma j6 (t : ℕ) (ht : t < P.T) :
    P.jG t ht =
      (⟨2 * aO P.M + aP P.M, ko P.M,
          P.iQ t ht⟩ : kL P.bU) ::
        ((List.finRange P.M.nK).map fun k ↦
          (⟨aO P.M + 2 * aP P.M, gW P.M k,
            P.g4 t (Nat.le_of_lt ht) k⟩ : kL P.bU)) ++
        ((List.finRange P.M.nK).flatMap fun k ↦
          (List.finRange P.S).map fun j ↦
            (⟨aO P.M + 4 * aP P.M, fq P.M k (j.1 == 0) (j.1 + 1 == P.S),
              P.fG t ht k j.1 j.2⟩ : kL P.bU)) := rfl

def jY : List (kL P.bU) :=
  [⟨aO P.M, jv P.M, P.c9 0 (Nat.zero_le _)⟩] ++
  ((List.finRange P.M.nK).flatMap fun k ↦
    (List.finRange P.S).map fun j ↦ P.eO k j.1 j.2) ++
  ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.jT r.1 hr)
    fun r _ ↦ by have := r.2; omega) ++
  ((List.finRange P.T).flatMap fun t ↦ P.jG t.1 t.2) ++
  [⟨aO P.M + aP P.M, jE P.M P.aE,
    f6 (P.c9 P.T le_rfl) (P.cE P.T le_rfl (P.M.eK tm.k₁) 0 P.r8)⟩]

lemma jh :
    P.jY =
      [⟨aO P.M, jv P.M, P.c9 0 (Nat.zero_le _)⟩] ++
      ((List.finRange P.M.nK).flatMap fun k ↦
        (List.finRange P.S).map fun j ↦ P.eO k j.1 j.2) ++
      ((List.finRange (P.Q - 1)).pmap (fun r hr ↦ P.jT r.1 hr)
        fun r _ ↦ by have := r.2; omega) ++
      ((List.finRange P.T).flatMap fun t ↦ P.jG t.1 t.2) ++
      [⟨aO P.M + aP P.M, jE P.M P.aE,
        f6 (P.c9 P.T le_rfl)
          (P.cE P.T le_rfl (P.M.eK tm.k₁) 0 P.r8)⟩] := rfl

theorem tB :
    ∀ g ∈ P.jY,
      (bD g.2.1).2 ≤ dS P.M P.inR P.aE := by
  intro g hg
  simp only [jY, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · exact BK P.M P.inR P.aE
  · dsimp only [eO]
    by_cases hk : k = P.M.eK tm.k₀
    · rw [if_pos hk]
      by_cases h1 : j.1 < P.c7.length
      · rw [dif_pos h1]; exact B9 P.M P.inR P.aE _
      · rw [dif_neg h1]
        by_cases h2 : j.1 < P.c7.length + P.Q
        · rw [if_pos h2]; exact zE P.M P.inR P.aE
        · rw [if_neg h2]; exact wO P.M P.inR P.aE
    · rw [if_neg hk]; exact wO P.M P.inR P.aE
  · exact y3 P.M P.inR P.aE
  · simp only [jG, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
      List.mem_finRange, true_and, List.mem_flatMap] at hg
    rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
    · exact Eh P.M P.inR P.aE
    · exact Ej P.M P.inR P.aE k
    · exact Ek P.M P.inR P.aE k _ _
  · exact C9 P.M P.inR P.aE

def oB : aV :=
  nD (dS P.M P.inR P.aE) P.jY P.tB

lemma vE :
    P.oB =
      nD (dS P.M P.inR P.aE) P.jY
        P.tB := rfl

end bC

end Computability

end

end Oe

section Oi

section

namespace Computability

open Turing

namespace bC

variable {tm : FinTM2} (P : bC tm)

lemma tD {K PC σ Sym : Type} [DecidableEq K]
    (prog : PC → jX K PC σ Sym) (k : K) (opc : Option PC) (v : σ) (L : List Sym)
    {S : ℕ} (hL : L.length < S) (j : ℕ) (hj : j < S) :
    (gC prog k opc v L)[j]? =
      match opc with
      | none => L[j]?
      | some pc =>
        match prog pc with
        | .push k' f _ =>
          if k' = k then (if j = 0 then some (f v) else L[j - 1]?) else L[j]?
        | .pop k' _ _ =>
          if k' = k then (if j + 1 = S then none else L[j + 1]?) else L[j]?
        | .peek _ _ _ | .load _ _ | .branch _ _ _ | .goto _ | .halt => L[j]? := by
  rw [DH]
  cases opc with
  | none => rfl
  | some pc =>
    dsimp only
    cases prog pc with
    | push k' f _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        cases j with | zero => rfl | succ _ => simp
      · simp [hk]
    | pop k' _ _ =>
      by_cases hk : k' = k
      · subst hk; simp only [↓reduceIte]
        have htail : L.tail[j]? = L[j + 1]? := by cases L <;> simp
        rw [htail]
        by_cases hjS : j + 1 = S
        · rw [if_pos hjS]; exact List.getElem?_eq_none (by omega)
        · rw [if_neg hjS]
      · simp [hk]
    | peek _ _ _ | load _ _ | branch _ _ _ | goto _ | halt => rfl

lemma lN (base : Fin P.bU → Bool)
    (u v : Fin (aP P.M) → Fin P.bU) :
    jw P.M (base ∘ f6 u v) =
      match aY P.M.C (base ∘ u) with
      | none => decide (aY P.M.C (base ∘ v) = none)
      | some _ => true := by
  have h0 : (fun i : Fin (aP P.M) ↦
      (base ∘ f6 u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ tA base u v i
  have h1 : (fun i : Fin (aP P.M) ↦
      (base ∘ f6 u v) ⟨aP P.M + i.1, Nat.add_lt_add_left i.2 _⟩) = base ∘ v :=
    funext fun i ↦ rV base u v i
  rw [xW, h0, h1]; simp only
  cases aY P.M.C (base ∘ u) <;> rfl

lemma nT (base : Fin P.bU → Bool)
    (u : Fin (aO P.M) → Fin P.bU)
    (v : Fin (aP P.M) → Fin P.bU) :
    jE P.M P.aE (base ∘ f6 u v) =
      match (cO P.M.e9 P.M.dW (base ∘ u)).1,
            (cO P.M.e9 P.M.dW (base ∘ u)).2,
            aY P.M.C (base ∘ v) with
      | none, some _, some sym => P.aE sym
      | _, _, _ => false := by
  have h0 : (fun i : Fin (aO P.M) ↦
      (base ∘ f6 u v) ⟨i.1, lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩) = base ∘ u :=
    funext fun i ↦ tA base u v i
  have h1 : (fun i : Fin (aP P.M) ↦
      (base ∘ f6 u v) ⟨aO P.M + i.1, Nat.add_lt_add_left i.2 _⟩) = base ∘ v :=
    funext fun i ↦ rV base u v i
  rw [B8, h0, h1]; simp only
  rcases cO P.M.e9 P.M.dW (base ∘ u) with ⟨_ | _, _ | _⟩ <;>
    cases aY P.M.C (base ∘ v) <;> rfl

lemma nU (base : Fin P.bU → Bool)
    (t : ℕ) (ht : t < P.T) :
    ko P.M (base ∘ P.iQ t ht) =
      let c0 := cO P.M.e9 P.M.dW (base ∘ P.c9 t (Nat.le_of_lt ht))
      let hs := aY P.M.C (base ∘ P.jR t (Nat.le_of_lt ht))
      let c1 := cO P.M.e9 P.M.dW (base ∘ P.c9 (t + 1) ht)
      match c0.2, c1.2 with
      | some v0, some v1 =>
        let nxt := fF P.M.prog c0.1 v0 hs
        decide (c1.1 = nxt.1 ∧ v1 = nxt.2)
      | _, _ => false := by
  have h0 : (fun i : Fin (aO P.M) ↦
      (base ∘ P.iQ t ht) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.c9 t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, rJ]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (aP P.M) ↦
      (base ∘ P.iQ t ht) ⟨aO P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.jR t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, rJ]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.jR t _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (aO P.M) ↦
      (base ∘ P.iQ t ht)
        ⟨aO P.M + aP P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.c9 (t + 1) ht := by
    funext i; simp only [Function.comp_apply, rJ]
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact congrArg (base ∘ P.c9 (t + 1) ht) (Fin.ext (by dsimp only; omega))
  rw [DK, h0, h1, h2]; simp only
  rcases cO P.M.e9 P.M.dW (base ∘ P.c9 t (Nat.le_of_lt ht)) with ⟨_, _ | _⟩ <;>
    rcases cO P.M.e9 P.M.dW (base ∘ P.c9 (t + 1) ht) with ⟨_, _ | _⟩ <;> rfl

lemma nP (base : Fin P.bU → Bool)
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) :
    gW P.M k (base ∘ P.g4 t ht k) =
      let c0 := cO P.M.e9 P.M.dW (base ∘ P.c9 t ht)
      let hs := aY P.M.C (base ∘ P.jR t ht)
      let top := aY P.M.C (base ∘ P.cE t ht k 0 P.r8)
      match c0.1, c0.2 with
      | none, some _ => true
      | some pc, some _ =>
        match P.M.prog pc with
        | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs = top) else true
        | _ => true
      | _, _ => false := by
  have h0 : (fun i : Fin (aO P.M) ↦
      (base ∘ P.g4 t ht k) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.c9 t ht := by
    funext i; simp only [Function.comp_apply, qL]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (aP P.M) ↦
      (base ∘ P.g4 t ht k) ⟨aO P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.jR t ht := by
    funext i; simp only [Function.comp_apply, qL]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.jR t ht) (Fin.ext (by simp))
  have h2 : (fun i : Fin (aP P.M) ↦
      (base ∘ P.g4 t ht k)
        ⟨aO P.M + aP P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.cE t ht k 0 P.r8 := by
    funext i; simp only [Function.comp_apply, qL]
    rw [dif_neg (by omega), dif_neg (by omega)]
    exact congrArg (base ∘ P.cE t ht k 0 P.r8) (Fin.ext (by dsimp only; omega))
  rw [DM, h0, h1, h2]; simp only
  rcases cO P.M.e9 P.M.dW (base ∘ P.c9 t ht) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.prog pc <;> rfl

lemma nV (base : Fin P.bU → Bool)
    (t : ℕ) (ht : t < P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    fq P.M k (j == 0) (j + 1 == P.S) (base ∘ P.fG t ht k j hj) =
      let c0 := cO P.M.e9 P.M.dW (base ∘ P.c9 t (Nat.le_of_lt ht))
      let left := aY P.M.C
        (base ∘ P.cE t (Nat.le_of_lt ht) k (j - 1) (by omega))
      let cur := aY P.M.C (base ∘ P.cE t (Nat.le_of_lt ht) k j hj)
      let right := aY P.M.C
        (base ∘ P.cE t (Nat.le_of_lt ht) k
          (if j + 1 < P.S then j + 1 else j) (by split_ifs <;> omega))
      let next := aY P.M.C (base ∘ P.cE (t + 1) ht k j hj)
      match c0.1, c0.2 with
      | none, some _ => decide (next = cur)
      | some pc, some v0 =>
        match P.M.prog pc with
        | .push k' f _ =>
          if k' = k then decide (next = if j == 0 then some (f v0) else left)
          else decide (next = cur)
        | .pop k' _ _ =>
          if k' = k then decide (next = if j + 1 == P.S then none else right)
          else decide (next = cur)
        | _ => decide (next = cur)
      | _, _ => false := by
  have h0 : (fun i : Fin (aO P.M) ↦
      (base ∘ P.fG t ht k j hj) ⟨i.1, by have := i.2; omega⟩) =
      base ∘ P.c9 t (Nat.le_of_lt ht) := by
    funext i; simp only [Function.comp_apply, mL]; rw [dif_pos i.2]
  have h1 : (fun i : Fin (aP P.M) ↦
      (base ∘ P.fG t ht k j hj) ⟨aO P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.cE t (Nat.le_of_lt ht) k (j - 1) (by omega) := by
    funext i; simp only [Function.comp_apply, mL]
    rw [dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.cE t _ k (j - 1) _) (Fin.ext (by simp))
  have h2 : (fun i : Fin (aP P.M) ↦
      (base ∘ P.fG t ht k j hj)
        ⟨aO P.M + aP P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.cE t (Nat.le_of_lt ht) k j hj := by
    funext i; simp only [Function.comp_apply, mL]
    rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    exact congrArg (base ∘ P.cE t _ k j hj) (Fin.ext (by dsimp only; omega))
  have h3 : (fun i : Fin (aP P.M) ↦
      (base ∘ P.fG t ht k j hj)
        ⟨aO P.M + 2 * aP P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.cE t (Nat.le_of_lt ht) k (if j + 1 < P.S then j + 1 else j)
        (by split_ifs <;> omega) := by
    funext i; simp only [Function.comp_apply, mL]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_pos (by omega)]
    exact congrArg (base ∘ P.cE t _ k _ _) (Fin.ext (by dsimp only; omega))
  have h4 : (fun i : Fin (aP P.M) ↦
      (base ∘ P.fG t ht k j hj)
        ⟨aO P.M + 3 * aP P.M + i.1, by have := i.2; omega⟩) =
      base ∘ P.cE (t + 1) ht k j hj := by
    funext i; simp only [Function.comp_apply, mL]
    rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega),
      dif_neg (by omega)]
    exact congrArg (base ∘ P.cE (t + 1) ht k j hj) (Fin.ext (by simp))
  rw [DN, h0, h1, h2, h3, h4]; simp only
  rcases cO P.M.e9 P.M.dW (base ∘ P.c9 t (Nat.le_of_lt ht)) with ⟨_ | pc, _ | _⟩
  · rfl
  · rfl
  · rfl
  · dsimp only; cases P.M.prog pc <;> rfl

lemma sW {Q : ℕ} (f : ℕ → Option Bool)
    (hmono : ∀ r, r + 1 < Q → f r = none → f (r + 1) = none) :
    ∀ r < Q, ((List.range Q).filterMap f)[r]? = f r := by
  have hall_none : ∀ a b, a ≤ b → b < Q → f a = none → f b = none := by
    intro a b hab hb ha
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction d with
    | zero => exact ha
    | succ d ih => exact hmono (a + d) (by omega) (ih (by omega))
  have hflt_len : ∀ m, (∀ i < m, (f i).isSome = true) →
      ((List.range m).filterMap f).length = m := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m' ihm =>
      intro hm'
      rw [List.range_succ, List.filterMap_append]
      have hs' := hm' m' (Nat.lt_succ_self m')
      rcases hfm' : f m' with _ | bm'
      · rw [hfm'] at hs'; cases hs'
      · simp [hfm', ihm (fun i hi ↦ hm' i (by omega))]
  have hflt_prefix : ∀ m ≤ Q, (∀ i < m, (f i).isSome = true) →
      ∀ r < m, ((List.range m).filterMap f)[r]? = f r := by
    intro m _ hall; induction m with
    | zero => intro r hr; omega
    | succ m ih =>
      intro r hr; rw [List.range_succ, List.filterMap_append]
      rcases hfm : f m with _ | bm
      · have hs := hall m (Nat.lt_succ_self m); rw [hfm] at hs; cases hs
      · have hlen_m := hflt_len m (fun i hi ↦ hall i (by omega))
        simp only [List.filterMap_cons_some hfm, List.filterMap_nil]
        by_cases hrm : r < m
        · rw [List.getElem?_append_left (by omega)]
          exact ih (by omega) (fun i hi ↦ hall i (by omega)) r hrm
        · obtain rfl : r = m := by omega
          rw [List.getElem?_append_right (by omega), hlen_m, Nat.sub_self, hfm]; rfl
  by_cases hall : ∀ i < Q, (f i).isSome = true
  · exact hflt_prefix Q le_rfl hall
  · push Not at hall
    let p : ℕ → Prop := fun i ↦ i < Q ∧ f i = none
    have hex : ∃ i, p i := by
      rcases hall with ⟨i, hi, hns⟩
      rcases hfi : f i with _ | b
      · exact ⟨i, hi, hfi⟩
      · rw [hfi] at hns; exact (hns rfl).elim
    classical
    let m := Nat.find hex
    have hm_spec : m < Q ∧ f m = none := Nat.find_spec hex
    have hm_min : ∀ i < m, (f i).isSome = true := fun i hi ↦ by
      rcases hfi : f i with _ | _
      · exact (Nat.find_min hex hi ⟨lt_trans hi hm_spec.1, hfi⟩).elim
      · rfl
    have hpost_nil : ((List.range Q).drop m).filterMap f = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro x hx
      have hlt : x < Q := List.mem_range.mp (List.mem_of_mem_drop hx)
      by_cases hxm : m ≤ x
      · exact hall_none m x hxm hlt hm_spec.2
      · exfalso
        have hdrop : List.drop m (List.range Q) = (List.range (Q - m)).map (m + ·) := by
          have hsplit : List.range Q = List.range m ++ (List.range (Q - m)).map (m + ·) := by
            have h1 : m + (Q - m) = Q := by omega
            conv_lhs => rw [← h1]
            clear h1
            induction (Q - m) with
            | zero => simp
            | succ d ih =>
              rw [Nat.add_succ, List.range_succ, ih, List.range_succ,
                List.map_append, List.map_singleton, List.append_assoc]
          rw [hsplit, List.drop_left' (List.length_range (n := m))]
        rw [hdrop] at hx
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; omega
    have hw_split : (List.range Q).filterMap f = (List.range m).filterMap f := by
      rw [← List.take_append_drop m (List.range Q), List.filterMap_append, hpost_nil,
        List.append_nil, List.take_range, min_eq_left (by omega)]
    intro r hr; rw [hw_split]
    by_cases hrm : r < m
    · exact hflt_prefix m (by omega) hm_min r hrm
    · rw [hall_none m r (by omega) hr hm_spec.2]
      exact List.getElem?_eq_none ((List.length_filterMap_le _ _).trans (by simp; omega))

lemma Cd (base : Fin P.bU → Bool)
    (t : ℕ) (ht0 : t < P.T)
    (h_step : ∀ g ∈ P.jG t ht0, g.2.1 (base ∘ g.2.2) = true)
    (cfg : ju (Fin P.M.nK) (Fin P.M.e9) (Fin P.M.dW) (Fin P.M.C))
    (hlen_t : ∀ k : Fin P.M.nK, (cfg.2.2 k).length < P.S)
    (hctrl_t : cO P.M.e9 P.M.dW (base ∘ P.c9 t (Nat.le_of_lt ht0)) =
      (cfg.1, some cfg.2.1))
    (hcell_t : ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      aY P.M.C (base ∘ P.cE t (Nat.le_of_lt ht0) k j hj) =
        (cfg.2.2 k)[j]?) :
    let cfg' := cQ P.M.prog cfg
    cO P.M.e9 P.M.dW (base ∘ P.c9 (t + 1) ht0) = (cfg'.1, some cfg'.2.1) ∧
    ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
      aY P.M.C (base ∘ P.cE (t + 1) ht0 k j hj) = (cfg'.2.2 k)[j]? := by
  let hs_t := aY P.M.C (base ∘ P.jR t (Nat.le_of_lt ht0))
  have hctrl_sat : ko P.M (base ∘ P.iQ t ht0) = true :=
    h_step ⟨2 * aO P.M + aP P.M, ko P.M, P.iQ t ht0⟩
      (by simp [j6])
  rw [P.nU base t ht0, hctrl_t] at hctrl_sat
  dsimp only at hctrl_sat
  have hctrl_eq : fF P.M.prog cfg.1 cfg.2.1 hs_t =
      fF P.M.prog cfg.1 cfg.2.1 (k8 P.M.prog cfg.1 cfg.2.2) := by
    rcases hcfg1 : cfg.1 with _ | pc
    · rfl
    · have hhead_pc : ∀ k : Fin P.M.nK,
          (match P.M.prog pc with
           | .peek k' _ _ | .pop k' _ _ => if k' = k then decide (hs_t = (cfg.2.2 k)[0]?) else true
           | _ => true) = true := fun k ↦ by
        have hhd := h_step
          ⟨aO P.M + 2 * aP P.M, gW P.M k,
            P.g4 t (Nat.le_of_lt ht0) k⟩
          (by simp only [j6, List.cons_append, List.mem_cons, List.mem_append,
                List.mem_map, List.mem_finRange, true_and]; exact Or.inr (Or.inl ⟨k, rfl⟩))
        dsimp only at hhd
        rw [P.nP base t (Nat.le_of_lt ht0) k,
          hctrl_t, hcfg1, hcell_t k 0 P.r8] at hhd
        exact hhd
      rw [wZ, wZ, w5]; dsimp only
      rcases hprog : P.M.prog pc with
        ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨k, _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rfl
      · have hhd := hhead_pc k; rw [hprog] at hhd; dsimp only at hhd ⊢
        rw [if_pos rfl] at hhd; rw [of_decide_eq_true hhd, List.head?_eq_getElem?]
      · have hhd := hhead_pc k; rw [hprog] at hhd; dsimp only at hhd ⊢
        rw [if_pos rfl] at hhd; rw [of_decide_eq_true hhd, List.head?_eq_getElem?]
      · rfl
      · rfl
      · rfl
      · rfl
  refine ⟨?_, fun k j hj ↦ ?_⟩
  · rcases hc1 : cO P.M.e9 P.M.dW (base ∘ P.c9 (t + 1) ht0) with ⟨opc1, _ | v1⟩
    · rw [hc1] at hctrl_sat; cases hctrl_sat
    · rw [hc1] at hctrl_sat; dsimp only at hctrl_sat
      rcases of_decide_eq_true hctrl_sat with ⟨hopc1, hv1⟩
      rw [hctrl_eq] at hopc1 hv1
      rw [r7, hopc1, hv1]
  · have hcs := h_step
      ⟨aO P.M + 4 * aP P.M, fq P.M k (j == 0) (j + 1 == P.S),
        P.fG t ht0 k j hj⟩
      (by simp only [j6, List.cons_append, List.mem_cons, List.mem_append,
            List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
          exact Or.inr (Or.inr ⟨k, ⟨j, hj⟩, rfl⟩))
    dsimp only at hcs
    rw [P.nV base t ht0 k j hj, hctrl_t] at hcs
    dsimp only at hcs
    rw [r7]; dsimp only
    rw [tD P.M.prog k cfg.1 cfg.2.1 (cfg.2.2 k) (hlen_t k) j hj]
    rcases hcfg1 : cfg.1 with _ | pc
    · rw [hcfg1] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
    · rw [hcfg1] at hcs; dsimp only at hcs ⊢
      rcases hprog : P.M.prog pc with
        ⟨k', f, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rw [hprog] at hcs; dsimp only at hcs ⊢
        by_cases hk' : k' = k
        · rw [if_pos hk'] at hcs ⊢
          have hnx := of_decide_eq_true hcs
          by_cases hj0 : j = 0
          · simpa [hj0] using hnx
          · have hnx' : aY P.M.C (base ∘ P.cE (t + 1) ht0 k j hj) =
                aY P.M.C
                  (base ∘ P.cE t (Nat.le_of_lt ht0) k (j - 1) (by omega)) := by
              simpa [hj0] using hnx
            simpa [hj0] using hnx'.trans (hcell_t k (j - 1) (by omega))
        · rw [if_neg hk'] at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢
        by_cases hk' : k' = k
        · rw [if_pos hk'] at hcs ⊢
          have hnx := of_decide_eq_true hcs
          by_cases hjS : j + 1 = P.S
          · simpa [hjS] using hnx
          · have hjlt : j + 1 < P.S := by omega
            have hnx' : aY P.M.C (base ∘ P.cE (t + 1) ht0 k j hj) =
                aY P.M.C (base ∘ P.cE t (Nat.le_of_lt ht0) k
                  (if j + 1 < P.S then j + 1 else j) (by rw [if_pos hjlt]; exact hjlt)) := by
              simpa [hjS] using hnx
            simpa [hjS] using hnx'.trans ((hcell_t k (if j + 1 < P.S then j + 1 else j)
              (by rw [if_pos hjlt]; exact hjlt)).trans (by simp [hjlt]))
        · rw [if_neg hk'] at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)
      · rw [hprog] at hcs; dsimp only at hcs ⊢; exact (of_decide_eq_true hcs).trans (hcell_t k j hj)

lemma zR (base : Fin P.bU → Bool)
    (hg_mem : ∀ g ∈ P.jY, g.2.1 (base ∘ g.2.2) = true) :
    ∃ w : List Bool, w.length ≤ P.Q ∧
      let initCfg : ju (Fin P.M.nK) (Fin P.M.e9) (Fin P.M.dW) (Fin P.M.C) :=
        (some P.M.qN, P.M.u7,
          fun k ↦ if k = P.M.eK tm.k₀ then P.c7 ++ w.map P.inR else [])
      let res := (cQ P.M.prog)^[P.T] initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
        P.aE sym = true := by
  have h_initCtrl : jv P.M (base ∘ P.c9 0 (Nat.zero_le _)) = true :=
    hg_mem ⟨aO P.M, jv P.M, P.c9 0 (Nat.zero_le _)⟩
      (by simp [jh])
  have h_initCell : ∀ (k : Fin P.M.nK) (j : Fin P.S),
      (P.eO k j.1 j.2).2.1 (base ∘ (P.eO k j.1 j.2).2.2) = true :=
    fun k j ↦ hg_mem _ (by
      simp only [jh, List.mem_append, List.mem_flatMap, List.mem_finRange,
        true_and, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, j, rfl⟩))))
  have h_wblank : ∀ (r : ℕ) (hr : r + 1 < P.Q),
      (P.jT r hr).2.1 (base ∘ (P.jT r hr).2.2) = true :=
    fun r hr ↦ hg_mem _ (by
      have hrm : (⟨r, by omega⟩ : Fin (P.Q - 1)) ∈ List.finRange (P.Q - 1) := List.mem_finRange _
      simp only [jh, List.mem_append, List.mem_pmap]
      exact Or.inl (Or.inl (Or.inr ⟨⟨r, by omega⟩, hrm, rfl⟩)))
  have h_step : ∀ (t : Fin P.T) (g : kL P.bU), g ∈ P.jG t.1 t.2 →
      g.2.1 (base ∘ g.2.2) = true := fun t g hg ↦
    hg_mem _ (by
      simp only [jh, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
      exact Or.inl (Or.inr ⟨t, hg⟩))
  have h_acc : jE P.M P.aE
      (base ∘ f6 (P.c9 P.T le_rfl)
        (P.cE P.T le_rfl (P.M.eK tm.k₁) 0 P.r8)) = true :=
    hg_mem ⟨aO P.M + aP P.M, jE P.M P.aE,
      f6 (P.c9 P.T le_rfl) (P.cE P.T le_rfl (P.M.eK tm.k₁) 0 P.r8)⟩
      (by simp [jh])
  let witOpt (r : ℕ) : Option Bool :=
    if hr : r < P.Q then
      match aY P.M.C
          (base ∘ P.cE 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.c7.length + r)
            (by have := P.hS; omega)) with
      | none => none
      | some c => some (decide (c = P.inR true))
    else none
  let w : List Bool := (List.range P.Q).filterMap witOpt
  have hw_len : w.length ≤ P.Q := (List.length_filterMap_le _ _).trans (by simp)
  have hwit_mono : ∀ r, r + 1 < P.Q → witOpt r = none → witOpt (r + 1) = none := by
    intro r hr h0
    have hwb := h_wblank r hr
    rw [oI] at hwb; dsimp only at hwb
    rw [P.lN] at hwb
    dsimp only [witOpt] at h0 ⊢
    rw [dif_pos (by omega : r < P.Q)] at h0
    rw [dif_pos hr]
    rcases hcell0 : aY P.M.C
        (base ∘ P.cE 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.c7.length + r)
          (by have := P.hS; omega)) with _ | _
    · rw [hcell0] at hwb
      rw [of_decide_eq_true hwb]
    · rw [hcell0] at h0; cases h0
  have hwit_cell : ∀ (r : ℕ) (hr : r < P.Q) (hj : P.c7.length + r < P.S),
      (w.map P.inR)[r]? =
        aY P.M.C (base ∘ P.cE 0 (Nat.zero_le _) (P.M.eK tm.k₀)
          (P.c7.length + r) hj) := by
    intro r hr hj
    rw [List.getElem?_map, sW witOpt hwit_mono r hr]
    have hwc := h_initCell (P.M.eK tm.k₀) ⟨P.c7.length + r, hj⟩
    rw [jS] at hwc; dsimp only at hwc
    rw [if_pos rfl, dif_neg (by omega), if_pos (by omega)] at hwc
    dsimp only at hwc; rw [q5] at hwc
    dsimp only [witOpt]; rw [dif_pos hr]
    rcases hcell : aY P.M.C
        (base ∘ P.cE 0 (Nat.zero_le _) (P.M.eK tm.k₀) (P.c7.length + r) hj) with _ | c
    · rfl
    · rw [hcell] at hwc
      rcases of_decide_eq_true hwc with rfl | rfl
      · simp [P.Bk.ne Bool.false_ne_true]
      · simp
  let initCfg : ju (Fin P.M.nK) (Fin P.M.e9) (Fin P.M.dW) (Fin P.M.C) :=
    (some P.M.qN, P.M.u7,
      fun k ↦ if k = P.M.eK tm.k₀ then P.c7 ++ w.map P.inR else [])
  have hsim : ∀ (t : ℕ) (ht : t ≤ P.T),
      let cfg := (cQ P.M.prog)^[t] initCfg
      cO P.M.e9 P.M.dW (base ∘ P.c9 t ht) = (cfg.1, some cfg.2.1) ∧
      ∀ (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S),
        aY P.M.C (base ∘ P.cE t ht k j hj) = (cfg.2.2 k)[j]? := by
    intro t; induction t with
    | zero =>
      intro ht0
      rw [uW] at h_initCtrl
      refine ⟨of_decide_eq_true h_initCtrl, fun k j hj ↦ ?_⟩
      have hic := h_initCell k ⟨j, hj⟩
      rw [jS] at hic; dsimp only [initCfg, Function.iterate_zero_apply] at hic ⊢
      by_cases hk : k = P.M.eK tm.k₀
      · subst hk
        rw [if_pos rfl] at hic ⊢
        by_cases h1 : j < P.c7.length
        · rw [dif_pos h1] at hic; dsimp only at hic; rw [kD] at hic
          rw [List.getElem?_append_left h1, List.getElem?_eq_getElem h1]
          exact of_decide_eq_true hic
        · rw [dif_neg h1] at hic
          by_cases h2 : j < P.c7.length + P.Q
          · rw [List.getElem?_append_right (by omega)]
            have hr : j - P.c7.length < P.Q := by omega
            have hjeq : P.c7.length + (j - P.c7.length) = j := by omega
            have hw' := hwit_cell (j - P.c7.length) hr (by omega)
            have hwires : P.cE 0 (Nat.zero_le P.T) (P.M.eK tm.k₀)
                (P.c7.length + (j - P.c7.length)) (by omega) =
                P.cE 0 ht0 (P.M.eK tm.k₀) j hj := by
              funext i; exact Fin.ext (by simp [Gv, hjeq])
            rw [hwires] at hw'
            exact hw'.symm
          · rw [if_neg h2] at hic; dsimp only at hic; rw [kD] at hic
            rw [List.getElem?_eq_none (by simp; omega)]
            exact of_decide_eq_true hic
      · rw [if_neg hk] at hic ⊢; dsimp only at hic; rw [kD] at hic
        simp only [List.getElem?_nil]
        exact of_decide_eq_true hic
    | succ t ih =>
      intro ht
      obtain ⟨hctrl_t, hcell_t⟩ := ih (Nat.le_of_lt ht)
      have hlen_t : ∀ k : Fin P.M.nK, (((cQ P.M.prog)^[t] initCfg).2.2 k).length < P.S :=
        fun k ↦ by
          have h1 := o8 P.M.prog initCfg t k
          have h0 : (initCfg.2.2 k).length ≤ P.c7.length + P.Q := by
            dsimp only [initCfg]; split_ifs <;> simp; omega
          have := P.hS; omega
      simpa only [Function.iterate_succ_apply'] using
        P.Cd base t ht (h_step ⟨t, ht⟩)
          ((cQ P.M.prog)^[t] initCfg) hlen_t hctrl_t hcell_t
  obtain ⟨hctrl_T, hcell_T⟩ := hsim P.T le_rfl
  refine ⟨w, hw_len, ?_⟩
  rw [P.nT, hctrl_T, hcell_T (P.M.eK tm.k₁) 0 P.r8] at h_acc
  dsimp only at h_acc ⊢
  rcases hres1 : ((cQ P.M.prog)^[P.T] initCfg).1 with _ | _
  · rw [hres1] at h_acc
    rcases hhd : (((cQ P.M.prog)^[P.T] initCfg).2.2 (P.M.eK tm.k₁))[0]? with _ | sym
    · rw [hhd] at h_acc; cases h_acc
    · rw [hhd] at h_acc
      exact ⟨rfl, sym, by rwa [List.head?_eq_getElem?], h_acc⟩
  · rw [hres1] at h_acc; cases h_acc

def kA
    (cfgAt : ℕ → ju (Fin P.M.nK) (Fin P.M.e9) (Fin P.M.dW) (Fin P.M.C))
    (u : ℕ) : Bool :=
  let t := u / P.cP
  let r := u % P.cP
  let cfg := cfgAt t
  if hr1 : r < aO P.M then
    kC P.M.e9 P.M.dW cfg.1 cfg.2.1 ⟨r, hr1⟩
  else if hr2 : r < aO P.M + aP P.M then
    iw P.M.C (k8 P.M.prog cfg.1 cfg.2.2)
      ⟨r - aO P.M, by rw [A9] at hr2; omega⟩
  else
    let rem := r - (aO P.M + aP P.M)
    let kj := rem / aP P.M
    let b := rem % aP P.M
    let k := kj / P.S
    let j := kj % P.S
    if hk : k < P.M.nK then
      iw P.M.C ((cfg.2.2 ⟨k, hk⟩)[j]?) ⟨b, Nat.mod_lt _ (xT _)⟩
    else false

def pW
    (cfgAt : ℕ → ju (Fin P.M.nK) (Fin P.M.e9) (Fin P.M.dW) (Fin P.M.C))
    (u : Fin P.bU) : Bool :=
  P.kA cfgAt u.1

lemma wS : 0 < P.cP := by
  have := xT (P.M.C + 1)
  rw [pU, A9]
  omega

lemma jo
    (cfgAt : ℕ → ju (Fin P.M.nK) (Fin P.M.e9) (Fin P.M.dW) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.pW cfgAt ∘ P.c9 t ht =
      kC P.M.e9 P.M.dW (cfgAt t).1 (cfgAt t).2.1 := by
  funext i
  have hi_rs : i.1 < P.cP := by have := i.2; rw [pU]; omega
  change P.kA cfgAt (t * P.cP + i.1) = _
  dsimp only [kA]
  have hdiv : (t * P.cP + i.1) / P.cP = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.wS, Nat.div_eq_of_lt hi_rs, Nat.add_zero]
  have hmod : (t * P.cP + i.1) % P.cP = i.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, i.2, ↓reduceDIte]

lemma q6
    (cfgAt : ℕ → ju (Fin P.M.nK) (Fin P.M.e9) (Fin P.M.dW) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) :
    P.pW cfgAt ∘ P.jR t ht =
      iw P.M.C (k8 P.M.prog (cfgAt t).1 (cfgAt t).2.2) := by
  funext i
  have hi_rs : aO P.M + i.1 < P.cP := by have := i.2; rw [pU]; omega
  change P.kA cfgAt (t * P.cP + aO P.M + i.1) = _
  dsimp only [kA]
  have hdiv : (t * P.cP + aO P.M + i.1) / P.cP = t := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div P.wS, Nat.div_eq_of_lt hi_rs,
      Nat.add_zero]
  have hmod : (t * P.cP + aO P.M + i.1) % P.cP = aO P.M + i.1 := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi_rs]
  simp only [hdiv, hmod, show ¬ (aO P.M + i.1 < aO P.M) by omega,
    Nat.add_lt_add_left i.2 (aO P.M), ↓reduceDIte]
  exact congrArg (iw P.M.C _) (Fin.ext (by simp))

lemma dQ
    (cfgAt : ℕ → ju (Fin P.M.nK) (Fin P.M.e9) (Fin P.M.dW) (Fin P.M.C))
    (t : ℕ) (ht : t ≤ P.T) (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) :
    P.pW cfgAt ∘ P.cE t ht k j hj =
      iw P.M.C (((cfgAt t).2.2 k)[j]?) := by
  funext i
  have hkj : k.1 * P.S + j < P.M.nK * P.S := by
    calc k.1 * P.S + j < k.1 * P.S + P.S := Nat.add_lt_add_left hj _
      _ = (k.1 + 1) * P.S := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S := Nat.mul_le_mul_right _ k.2
  have hkjb : (k.1 * P.S + j) * aP P.M + i.1 < P.M.nK * P.S * aP P.M := by
    calc (k.1 * P.S + j) * aP P.M + i.1
        < (k.1 * P.S + j) * aP P.M + aP P.M := Nat.add_lt_add_left i.2 _
      _ = (k.1 * P.S + j + 1) * aP P.M := by rw [Nat.succ_mul]
      _ ≤ P.M.nK * P.S * aP P.M := Nat.mul_le_mul_right _ hkj
  let off := aO P.M + aP P.M + ((k.1 * P.S + j) * aP P.M + i.1)
  have hoff_rs : off < P.cP := by dsimp only [off]; rw [pU]; omega
  change P.kA cfgAt
    (t * P.cP + aO P.M + aP P.M + (k.1 * P.S + j) * aP P.M + i.1) = _
  have hval : t * P.cP + aO P.M + aP P.M +
      (k.1 * P.S + j) * aP P.M + i.1 = t * P.cP + off := by dsimp only [off]; omega
  rw [hval]
  dsimp only [kA]
  have hdiv : (t * P.cP + off) / P.cP = t := by
    rw [Nat.mul_comm, Nat.mul_add_div P.wS, Nat.div_eq_of_lt hoff_rs, Nat.add_zero]
  have hmod : (t * P.cP + off) % P.cP = off := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff_rs]
  have hrem : off - (aO P.M + aP P.M) = (k.1 * P.S + j) * aP P.M + i.1 := by
    dsimp only [off]; omega
  have hbSym_pos : 0 < aP P.M := xT _
  have hdiv1 : ((k.1 * P.S + j) * aP P.M + i.1) / aP P.M = k.1 * P.S + j := by
    rw [Nat.mul_comm _ (aP P.M), Nat.mul_add_div hbSym_pos, Nat.div_eq_of_lt i.2,
      Nat.add_zero]
  have hmod1 : ((k.1 * P.S + j) * aP P.M + i.1) % aP P.M = i.1 := by
    rw [Nat.mul_comm _ (aP P.M), Nat.mul_add_mod, Nat.mod_eq_of_lt i.2]
  have hdiv2 : (k.1 * P.S + j) / P.S = k.1 := by
    rw [Nat.mul_comm k.1 P.S, Nat.mul_add_div P.r8, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod2 : (k.1 * P.S + j) % P.S = j := by
    rw [Nat.mul_comm k.1 P.S, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  have hk_eq : (⟨k.1, k.2⟩ : Fin P.M.nK) = k := Fin.ext rfl
  simp only [hdiv, hmod, show ¬ (off < aO P.M) by dsimp only [off]; omega,
    show ¬ (off < aO P.M + aP P.M) by dsimp only [off]; omega, ↓reduceDIte,
    hrem, hdiv1, hmod1, hdiv2, hmod2, k.2, hk_eq]

lemma zS (w : List Bool) (hw_len : w.length ≤ P.Q)
    (t : Fin P.T) (g : kL P.bU) (hg : g ∈ P.jG t.1 t.2) :
    let initCfg : ju (Fin P.M.nK) (Fin P.M.e9) (Fin P.M.dW) (Fin P.M.C) :=
      (some P.M.qN, P.M.u7,
        fun k ↦ if k = P.M.eK tm.k₀ then P.c7 ++ w.map P.inR else [])
    let cfgAt := fun s ↦ (cQ P.M.prog)^[s] initCfg
    g.2.1 (P.pW cfgAt ∘ g.2.2) = true := by
  intro initCfg cfgAt
  simp only [j6, List.cons_append, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_finRange, true_and, List.mem_flatMap] at hg
  rcases hg with rfl | ⟨k, rfl⟩ | ⟨k, j, rfl⟩
  · dsimp only
    rw [P.nU, P.jo, P.q6,
      P.jo, gJ, cD,
      gJ]
    have hstep : cfgAt (t.1 + 1) = cQ P.M.prog (cfgAt t.1) :=
      Function.iterate_succ_apply' _ t.1 initCfg
    rw [hstep, r7]; simp
  · dsimp only
    rw [P.nP, P.jo, P.q6,
      P.dQ, gJ, cD,
      cD, w5]
    rcases hpc : (cfgAt t.1).1 with _ | pc
    · rfl
    · dsimp only
      rcases P.M.prog pc with ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · rfl
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · by_cases hk' : k' = k <;> simp [hk', List.head?_eq_getElem?]
      · rfl
      · rfl
      · rfl
      · rfl
  · dsimp only
    rw [P.nV, P.jo, P.dQ,
      P.dQ, P.dQ, P.dQ,
      gJ, cD,
      cD, cD,
      cD]
    have hlen_t : ((cfgAt t.1).2.2 k).length < P.S := by
      dsimp only [cfgAt]
      have h1 := o8 P.M.prog initCfg t.1 k
      have h0 : (initCfg.2.2 k).length ≤ P.c7.length + P.Q := by
        dsimp only [initCfg]; split_ifs <;> simp; omega
      have := P.hS; have := t.2; omega
    have hstep : (cfgAt (t.1 + 1)).2.2 k =
        gC P.M.prog k (cfgAt t.1).1 (cfgAt t.1).2.1 ((cfgAt t.1).2.2 k) := by
      dsimp only [cfgAt]
      rw [Function.iterate_succ_apply', r7]
    rw [hstep, tD P.M.prog k (cfgAt t.1).1 (cfgAt t.1).2.1
      ((cfgAt t.1).2.2 k) hlen_t j.1 j.2]
    rcases hpc : (cfgAt t.1).1 with _ | pc
    · simp
    · dsimp only
      rcases P.M.prog pc with ⟨k', _, _⟩ | ⟨_, _, _⟩ | ⟨k', _, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_⟩ | _
      · by_cases hk' : k' = k <;> by_cases hj0 : j.1 = 0 <;> simp [hk', hj0]
      · simp
      · by_cases hk' : k' = k
        · by_cases hjS : j.1 + 1 = P.S
          · simp [hk', hjS]
          · have hjlt : j.1 + 1 < P.S := by omega
            simp [hk', hjS, hjlt]
        · simp [hk']
      · simp
      · simp
      · simp
      · simp

theorem rW :
    P.oB.IsSatisfiable ↔
      ∃ w : List Bool, w.length ≤ P.Q ∧
        let initCfg : ju (Fin P.M.nK) (Fin P.M.e9) (Fin P.M.dW) (Fin P.M.C) :=
          (some P.M.qN, P.M.u7,
            fun k ↦ if k = P.M.eK tm.k₀ then P.c7 ++ w.map P.inR else [])
        let res := (cQ P.M.prog)^[P.T] initCfg
        res.1 = none ∧ ∃ sym, (res.2.2 (P.M.eK tm.k₁)).head? = some sym ∧
          P.aE sym = true := by
  rw [vE, sO]
  refine ⟨fun ⟨base, hbase⟩ ↦ P.zR base hbase, ?_⟩
  rintro ⟨w, hw_len, hpc_T, sym, hhead_T, hacc_sym⟩
  let initCfg : ju (Fin P.M.nK) (Fin P.M.e9) (Fin P.M.dW) (Fin P.M.C) :=
    (some P.M.qN, P.M.u7,
      fun k ↦ if k = P.M.eK tm.k₀ then P.c7 ++ w.map P.inR else [])
  let cfgAt (t : ℕ) := (cQ P.M.prog)^[t] initCfg
  refine ⟨P.pW cfgAt, fun g hg ↦ ?_⟩
  simp only [jh, List.mem_append, List.mem_singleton, List.mem_flatMap,
    List.mem_finRange, true_and, List.mem_map, List.mem_pmap] at hg
  rcases hg with (((rfl | ⟨k, j, rfl⟩) | ⟨r, hr, rfl⟩) | ⟨t, hg⟩) | rfl
  · dsimp only; rw [uW]
    rw [P.jo cfgAt 0 (Nat.zero_le _), gJ]
    simp [cfgAt, initCfg]
  · rw [jS]; dsimp only
    by_cases hk : k = P.M.eK tm.k₀
    · rw [if_pos hk]
      have hstk0 : (cfgAt 0).2.2 k = P.c7 ++ w.map P.inR := by simp [cfgAt, initCfg, hk]
      by_cases hj_in : j.1 < P.c7.length
      · rw [dif_pos hj_in]; dsimp only; rw [kD]
        rw [P.dQ cfgAt 0 (Nat.zero_le _) k j.1 j.2,
          cD, hstk0,
          List.getElem?_append_left hj_in, List.getElem?_eq_getElem hj_in]
        simp
      · rw [dif_neg hj_in]
        by_cases hj_w : j.1 < P.c7.length + P.Q
        · rw [if_pos hj_w]; dsimp only; rw [q5]
          rw [P.dQ cfgAt 0 (Nat.zero_le _) k j.1 j.2,
            cD, hstk0,
            List.getElem?_append_right (by omega), List.getElem?_map]
          rcases w[j.1 - P.c7.length]? with _ | (_ | _) <;> simp
        · rw [if_neg hj_w]; dsimp only; rw [kD]
          rw [P.dQ cfgAt 0 (Nat.zero_le _) k j.1 j.2,
            cD, hstk0, List.getElem?_eq_none (by simp; omega)]
          simp
    · rw [if_neg hk]; dsimp only; rw [kD]
      rw [P.dQ cfgAt 0 (Nat.zero_le _) k j.1 j.2,
        cD]
      simp [cfgAt, initCfg, hk]
  · rw [oI]; dsimp only
    rw [P.lN, P.dQ,
      P.dQ, cD,
      cD]
    have hstk0 : (cfgAt 0).2.2 (P.M.eK tm.k₀) = P.c7 ++ w.map P.inR := by
      simp [cfgAt, initCfg]
    rw [hstk0]
    rcases hprev : (P.c7 ++ w.map P.inR)[P.c7.length + r.1]? with _ | _
    · have hlen_le := List.getElem?_eq_none_iff.mp hprev
      have hnext : (P.c7 ++ w.map P.inR)[P.c7.length + (r.1 + 1)]? = none :=
        List.getElem?_eq_none (by omega)
      rw [hnext]; rfl
    · rfl
  · exact P.zS w hw_len t g hg
  · dsimp only
    rw [P.nT, P.jo, P.dQ,
      gJ, cD]
    rw [List.head?_eq_getElem?] at hhead_T
    dsimp only [cfgAt]
    rw [hpc_T, hhead_T]; exact hacc_sym

end bC

end Computability

end

end Oi

section Oj

section

namespace Computability

open Turing

lemma jc {α β : Type*} (L₁ L₂ : List α) (k : ℕ)
    (f : α × ℕ → List β) :
    ((L₁ ++ L₂).zipIdx k).flatMap f =
      (L₁.zipIdx k).flatMap f ++ (L₂.zipIdx (k + L₁.length)).flatMap f := by
  rw [List.zipIdx_append, List.flatMap_append]

lemma DQ {α : Type*} (g : ℕ → α) (m s k : ℕ) :
    (((List.range m).map (fun i ↦ g (s + i))).zipIdx k) =
      (List.range m).map (fun i ↦ (g (s + i), k + i)) := by
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  simp

lemma qv {α β : Type*} {n : ℕ} (f : (i : ℕ) → i < n → α)
    (hmem : ∀ i ∈ List.range n, i < n) (k : ℕ) (F : α × ℕ → List β)
    (G : ℕ → List β) (hFG : ∀ (i : ℕ) (hi : i < n), F (f i hi, k + i) = G i) :
    (((List.range n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  cases n with
  | zero => rfl
  | succ m =>
    let fTot (i : ℕ) : α :=
      if hi : i < m + 1 then f i hi else f 0 (Nat.zero_lt_succ m)
    have hpmap : (List.range (m + 1)).pmap f hmem =
        (List.range (m + 1)).map (fun i ↦ fTot (0 + i)) := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      have hi : i < m + 1 := by simpa using h1
      simp only [List.getElem_pmap, List.getElem_map, List.getElem_range, Nat.zero_add,
        fTot, dif_pos hi]
    rw [hpmap, DQ fTot (m + 1) 0 k, List.flatMap_map]
    refine List.flatMap_congr fun i hi ↦ ?_
    have hi' : i < m + 1 := List.mem_range.mp hi
    simp only [Nat.zero_add, fTot, dif_pos hi']
    exact hFG i hi'

lemma j7 {α β : Type*} {n : ℕ} (f : Fin n → α)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩, k + i) = G i) :
    (((List.finRange n).map f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).map f =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩) (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact qv (fun i hi ↦ f ⟨i, hi⟩) _ k F G hFG

lemma vT {α β : Type*} {n : ℕ} {P : Fin n → Prop}
    (f : (r : Fin n) → P r → α) (hmem : ∀ r ∈ List.finRange n, P r)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hFG : ∀ (i : ℕ) (hi : i < n), F (f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)), k + i) =
      G i) :
    (((List.finRange n).pmap f hmem).zipIdx k).flatMap F = (List.range n).flatMap G := by
  have heq : (List.finRange n).pmap f hmem =
      (List.range n).pmap (fun i hi ↦ f ⟨i, hi⟩ (hmem ⟨i, hi⟩ (List.mem_finRange _)))
        (fun _ h ↦ List.mem_range.mp h) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [heq]
  exact qv _ _ k F G hFG

lemma jZ {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F =
      (List.finRange n).flatMap fun t ↦ ((f t).zipIdx (k + t.1 * c)).flatMap F := by
  have hgen : ∀ (L : List (Fin n)) (k₀ : ℕ),
      ((L.flatMap f).zipIdx k₀).flatMap F =
        (L.zipIdx 0).flatMap fun p ↦ ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F := by
    intro L; induction L with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro k₀
      rw [List.flatMap_cons, jc, hlen x, ih (k₀ + c),
        List.zipIdx_cons, List.flatMap_cons, Nat.zero_mul, Nat.add_zero]
      congr 1
      have hshift : ∀ (xs' : List (Fin n)) (m : ℕ),
          ((xs'.zipIdx (m + 1)).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + p.2 * c)).flatMap F) =
          ((xs'.zipIdx m).flatMap fun p ↦
            ((f p.1).zipIdx (k₀ + c + p.2 * c)).flatMap F) := by
        intro xs'; induction xs' with
        | nil => intro _; rfl
        | cons _ ys ihy =>
          intro m
          simp only [List.zipIdx_cons, List.flatMap_cons, ihy (m + 1)]
          have : k₀ + (m + 1) * c = k₀ + c + m * c := by rw [Nat.add_one_mul]; omega
          rw [this]
      exact (hshift xs 0).symm
  rw [hgen (List.finRange n) k]
  have hfin : (List.finRange n).zipIdx 0 = (List.finRange n).map fun t ↦ (t, t.1) :=
    List.ext_getElem (by simp) fun i _ _ ↦ by simp
  rw [hfin, List.flatMap_map]

lemma r4 {α β : Type*} {n c : ℕ}
    (f : Fin n → List α) (hlen : ∀ t : Fin n, (f t).length = c)
    (k : ℕ) (F : α × ℕ → List β) (G : ℕ → List β)
    (hG : ∀ (t : ℕ) (ht : t < n), ((f ⟨t, ht⟩).zipIdx (k + t * c)).flatMap F = G t) :
    (((List.finRange n).flatMap f).zipIdx k).flatMap F = (List.range n).flatMap G := by
  rw [jZ f hlen k F, List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun t h1 _ ↦ by
    have ht : t < n := by simpa using h1
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    exact hG t ht

lemma jz {α β : Type*} (L : List α) (f : α → List β) (c : ℕ)
    (hf : ∀ a ∈ L, (f a).length = c) : (L.flatMap f).length = L.length * c := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
      ih (fun x hx ↦ hf x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul]
    omega

def dL {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : cw tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (aE : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) : bC tm where
  M := M
  inR := inR
  Bk := hinR
  aE := aE
  c7 := (ea x).map inL
  Q := q.eval (ea x).length
  T := M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length)
  S := (ea x).length + q.eval (ea x).length +
    M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
  hS := by simp only [List.length_map]; exact le_rfl

@[simp] lemma lB {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : cw tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (aE : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (dL ea M inL inR hinR aE q pTime x).M = M := rfl

@[simp] lemma Gz {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : cw tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (aE : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (dL ea M inL inR hinR aE q pTime x).inR = inR := rfl

@[simp] lemma Dp {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : cw tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (aE : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (dL ea M inL inR hinR aE q pTime x).aE = aE := rfl

@[simp] lemma oZ {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : cw tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (aE : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (dL ea M inL inR hinR aE q pTime x).c7 = (ea x).map inL := rfl

@[simp] lemma Ju {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : cw tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (aE : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (dL ea M inL inR hinR aE q pTime x).Q = q.eval (ea x).length := rfl

@[simp] lemma Jv {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : cw tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (aE : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (dL ea M inL inR hinR aE q pTime x).T =
      M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) := rfl

@[simp] lemma Jw {α αΓ : Type} (ea : α → List αΓ) {tm : FinTM2}
    (M : cw tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
    (hinR : Function.Injective inR) (aE : Fin M.C → Bool)
    (q pTime : Polynomial ℕ) (x : α) :
    (dL ea M inL inR hinR aE q pTime x).S =
      (ea x).length + q.eval (ea x).length +
        M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1 := rfl

section jt

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

lemma Eo [Finite αΓ] [Finite βΓ] :
    aD (aR ea eb) ea Prod.fst := iW ea eb

lemma Ep [Finite αΓ] [Finite βΓ] :
    aD (aR ea eb) eb Prod.snd := i6 ea eb

lemma bZ [Finite αΓ] (b : β) :
    aD ea eb (fun _ ↦ b) := f9 ea eb b

lemma cW {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp jL

lemma e8 {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp f8

lemma psub' {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp jM

lemma Lq {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp k9

lemma Ls {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp jO

lemma y7 {f g : α → List Bool} (hf : aD ea id f)
    (hg : aD ea id g) :
    aD ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp gT

noncomputable def d5 {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    List (g6 arity) :=
  (bD R).1

lemma Ci {arity : ℕ} (R : (Fin arity → Bool) → Bool) :
    d5 R = (bD R).1 := rfl

lemma m4 [Finite αΓ] {arity : ℕ} (R : (Fin arity → Bool) → Bool)
    (wires : Fin arity → α → ℕ) (auxBase : α → ℕ)
    (hw : ∀ i, aD ea aF (wires i))
    (ha : aD ea aF auxBase) :
    aD ea (id : List Bool → List Bool)
      (fun x ↦ dH (d5 R) (fun i ↦ wires i x) (auxBase x)) :=
  rS (d5 R) wires auxBase hw ha

lemma wc [Finite αΓ] :
    ∀ {m : ℕ} (f : Fin m → α → List Bool),
      (∀ k, aD ea (id : List Bool → List Bool) (f k)) →
      aD ea (id : List Bool → List Bool)
        (fun x ↦ (List.finRange m).flatMap fun k ↦ f k x)
  | 0, _, _ => bZ []
  | _ + 1, f, hf =>
    (y7 (hf 0) (wc (fun k ↦ f k.succ) (fun k ↦ hf k.succ))).of_eq fun _ ↦ by
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

def uY {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    (r : ℕ) → r ≤ C → α → List Bool
  | 0, _, _ => []
  | r + 1, hr, x =>
    if pred ⟨r, hr⟩ x then branch ⟨r, hr⟩ x else uY pred branch r (Nat.le_of_lt hr) x

lemma Bc {C : ℕ} (pred : Fin C → α → Bool) (branch : Fin C → α → List Bool) :
    ∀ (r : ℕ) (hr : r ≤ C) (x : α) (c : Fin C),
      c.1 < r → (∀ c' : Fin C, pred c' x = decide (c = c')) →
      uY pred branch r hr x = branch c x
  | 0, _, _, _, hc, _ => absurd hc (Nat.not_lt_zero _)
  | r + 1, hr, x, c, hc, hpred => by
    dsimp only [uY]; rw [hpred ⟨r, hr⟩]
    by_cases hcr : c = ⟨r, hr⟩
    · subst hcr; simp
    · have hne : c.1 ≠ r := fun hv ↦ hcr (Fin.ext hv)
      rw [if_neg (by simp [hcr])]
      exact Bc pred branch r (Nat.le_of_lt hr) x c (by omega) hpred

lemma Dq [Finite αΓ] {C : ℕ} (pred : Fin C → α → Bool)
    (branch : Fin C → α → List Bool)
    (hpred : ∀ c, aD ea encodeBool (pred c))
    (hbr : ∀ c, aD ea (id : List Bool → List Bool) (branch c)) :
    ∀ (r : ℕ) (hr : r ≤ C),
      aD ea (id : List Bool → List Bool) (uY pred branch r hr)
  | 0, _ => bZ []
  | r + 1, hr =>
    aD.ite (hpred ⟨r, hr⟩) (hbr ⟨r, hr⟩)
      (Dq pred branch hpred hbr r (Nat.le_of_lt hr))

end jt

section Er

lemma xZ {tm : FinTM2} (P : bC tm) :
    P.jY.length =
      1 + P.M.nK * P.S + (P.Q - 1) + P.T * (1 + P.M.nK + P.M.nK * P.S) + 1 := by
  have hcell : ∀ k : Fin P.M.nK,
      ((List.finRange P.S).map fun j ↦ P.eO k j.1 j.2).length = P.S := by simp
  have hstep : ∀ t : Fin P.T, (P.jG t.1 t.2).length = 1 + P.M.nK + P.M.nK * P.S := by
    intro t
    rw [bC.j6, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      jz _ _ P.S (fun _ _ ↦ by simp), List.length_finRange]
    omega
  rw [bC.jh, List.length_append, List.length_append,
    List.length_append, List.length_append, List.length_singleton, List.length_singleton,
    jz _ _ P.S (fun k _ ↦ hcell k), List.length_finRange,
    List.length_pmap, List.length_finRange,
    jz _ _ (1 + P.M.nK + P.M.nK * P.S) (fun t _ ↦ hstep t),
    List.length_finRange]

noncomputable def iF {N₀ : ℕ} (B : ℕ) (p : kL N₀ × ℕ) : List Bool :=
  dH (d5 p.1.2.1) (fun i ↦ (p.1.2.2 i).1) (N₀ + p.2 * B)

variable {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) {tm : FinTM2}
  (M : cw tm) (inL : αΓ → Fin M.C) (inR : Bool → Fin M.C)
  (hinR : Function.Injective inR) (aE : Fin M.C → Bool)
  (q pTime : Polynomial ℕ)

abbrev vP (x : α) : bC tm :=
  dL ea M inL inR hinR aE q pTime x

lemma pZ :
    aD ea aF (fun x ↦ (vP ea M inL inR hinR aE q pTime x).Q) :=
  lV ea q

lemma r9 :
    aD ea aF (fun x ↦ (vP ea M inL inR hinR aE q pTime x).T) :=
  (e8 (bZ M.maxDepth)
    (lV ea (pTime.comp (Polynomial.X + q)))).of_eq fun x ↦ by
      simp [vP, Polynomial.eval_comp]

lemma p7 :
    aD ea aF (fun x ↦ (vP ea M inL inR hinR aE q pTime x).S) :=
  cW (cW (cW (e5 ea)
    (pZ ea M inL inR hinR aE q pTime))
    (r9 ea M inL inR hinR aE q pTime)) (bZ 1)

lemma lY :
    aD ea aF
      (fun x ↦ (vP ea M inL inR hinR aE q pTime x).cP) :=
  (cW (bZ (aO M + aP M))
    (e8 (e8 (bZ M.nK) (p7 ea M inL inR hinR aE q pTime))
      (bZ (aP M)))).of_eq fun x ↦ by
        rw [bC.pU]; simp [vP]

lemma lC :
    aD ea aF
      (fun x ↦ (vP ea M inL inR hinR aE q pTime x).bU) :=
  (e8 (cW (r9 ea M inL inR hinR aE q pTime) (bZ 1))
    (lY ea M inL inR hinR aE q pTime)).of_eq fun x ↦ by
      rw [bC.El]

lemma Aw {tm : FinTM2} (P : bC tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : j < P.c7.length) :
    P.eO k j hj =
      ⟨aP P.M, d6 P.M (some (P.c7[j]'hj1)),
        P.cE 0 (Nat.zero_le _) k j hj⟩ := by
  rw [bC.jS]; dsimp only
  rw [if_pos hk, dif_pos hj1]

lemma zU {tm : FinTM2} (P : bC tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.c7.length)
    (hj2 : j < P.c7.length + P.Q) :
    P.eO k j hj =
      ⟨aP P.M, jK P.M P.inR,
        P.cE 0 (Nat.zero_le _) k j hj⟩ := by
  rw [bC.jS]; dsimp only
  rw [if_pos hk, dif_neg hj1, if_pos hj2]

lemma w7 {tm : FinTM2} (P : bC tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S)
    (hk : k = P.M.eK tm.k₀) (hj1 : ¬ j < P.c7.length)
    (hj2 : ¬ j < P.c7.length + P.Q) :
    P.eO k j hj =
      ⟨aP P.M, d6 P.M none,
        P.cE 0 (Nat.zero_le _) k j hj⟩ := by
  rw [bC.jS]; dsimp only
  rw [if_pos hk, dif_neg hj1, if_neg hj2]

lemma w8 {tm : FinTM2} (P : bC tm)
    (k : Fin P.M.nK) (j : ℕ) (hj : j < P.S) (hk : k ≠ P.M.eK tm.k₀) :
    P.eO k j hj =
      ⟨aP P.M, d6 P.M none,
        P.cE 0 (Nat.zero_le _) k j hj⟩ := by
  rw [bC.jS]; dsimp only
  rw [if_neg hk]

lemma Et :
    aD ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR aE q pTime x).S).map fun j ↦
          (vP ea M inL inR hinR aE q pTime x).eO k j.1 j.2).zipIdx 1).flatMap
        (iF (dS M inR aE))) := by
  let B := dS M inR aE
  have hn : aD ea aF (fun x ↦ (ea x).length) :=
    e5 ea
  have hQ := pZ ea M inL inR hinR aE q pTime
  have hS := p7 ea M inL inR hinR aE q pTime
  have hN0 := lC ea M inL inR hinR aE q pTime
  refine (wc (m := M.nK)
    (fun k x ↦ (((List.finRange (vP ea M inL inR hinR aE q pTime x).S).map fun j ↦
      (vP ea M inL inR hinR aE q pTime x).eO k j.1 j.2).zipIdx
      (1 + k.1 * (vP ea M inL inR hinR aE q pTime x).S)).flatMap (iF B))
    fun k ↦ ?_).of_eq fun x ↦
    (jZ (n := M.nK)
      (c := (vP ea M inL inR hinR aE q pTime x).S)
      (fun k : Fin M.nK ↦ (List.finRange (vP ea M inL inR hinR aE q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR aE q pTime x).eO k j.1 j.2)
      (fun _ ↦ by rw [List.length_map, List.length_finRange]) 1 (iF B)).symm
  let eaJ := aR ea aF
  have hx : aD eaJ ea Prod.fst := Eo
  have hj : aD eaJ aF Prod.snd := Ep
  let cellWire (p : α × ℕ) (i : Fin (aP M)) : ℕ :=
    (vP ea M inL inR hinR aE q pTime p.1).i9 0 k.1 p.2 i.1
  have hwCell (i : Fin (aP M)) :
      aD eaJ aF (fun p : α × ℕ ↦ cellWire p i) :=
    (cW (bZ (aO M + aP M))
      (cW (e8 (cW (e8 (bZ k.1) (hx.comp hS)) hj)
        (bZ (aP M))) (bZ i.1))).of_eq fun ⟨x, j⟩ ↦ by
          dsimp only [cellWire]
          rw [bC.rT]; simp [vP]; omega
  let auxSlot (p : α × ℕ) : ℕ :=
    (vP ea M inL inR hinR aE q pTime p.1).bU +
      (1 + k.1 * (vP ea M inL inR hinR aE q pTime p.1).S + p.2) * B
  have haux : aD eaJ aF auxSlot :=
    cW (hx.comp hN0)
      (e8 (cW (cW (bZ 1) (e8 (bZ k.1) (hx.comp hS))) hj) (bZ B))
  have hNone := m4 (d6 M none) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hWit := m4 (jK M inR) (fun i p ↦ cellWire p i) auxSlot hwCell haux
  have hInputSym : aD eaJ (id : List Bool → List Bool)
      (fun p : α × ℕ ↦
        uY (fun c q0 ↦ ((ea q0.1).map (fun a ↦ decide (inL a = c))).getD q0.2 false)
          (fun c q0 ↦ dH (d5 (d6 M (some c)))
            (fun i ↦ cellWire q0 i) (auxSlot q0))
          M.C le_rfl p) := by
    refine Dq _ _ (fun c ↦ ?_)
      (fun c ↦ m4 (d6 M (some c)) (fun i p ↦ cellWire p i) auxSlot hwCell
        haux) M.C le_rfl
    have hmap : aD ea (id : List Bool → List Bool)
        (fun x ↦ (ea x).map (fun a ↦ decide (inL a = c))) :=
      ((dO (id : List αΓ → List αΓ)).comp
        (kV (fun a : αΓ ↦ decide (inL a = c)))).qG fun _ ↦ rfl
    exact ((hx.comp hmap).prodMk hj).comp kW
  have hBody := aD.ite (bZ (decide (k = M.eK tm.k₀)))
    (aD.ite (Lq hj (hx.comp hn)) hInputSym
      (aD.ite (Lq hj (cW (hx.comp hn) (hx.comp hQ))) hWit hNone))
    hNone
  refine (hS.ow hBody).of_eq fun x ↦ ?_
  symm
  refine j7
    (fun j : Fin (vP ea M inL inR hinR aE q pTime x).S ↦
      (vP ea M inL inR hinR aE q pTime x).eO k j.1 j.2)
    (1 + k.1 * (vP ea M inL inR hinR aE q pTime x).S) (iF B) _ fun j hj_lt ↦ ?_
  let P := vP ea M inL inR hinR aE q pTime x
  let kP : Fin P.M.nK := ⟨k.1, k.2⟩
  change iF B (P.eO kP j hj_lt, _) = _
  by_cases hk : k = M.eK tm.k₀
  · have hk' : kP = P.M.eK tm.k₀ := hk
    by_cases hj1 : j < (ea x).length
    · have hj1' : j < P.c7.length := by simp [P, vP, hj1]
      rw [Aw P kP j hj_lt hk' hj1']
      dsimp only [iF, cellWire, auxSlot, Function.comp_apply]
      rw [if_pos (decide_eq_true hk), if_pos (decide_eq_true hj1)]
      symm
      refine (Bc _ _ M.C le_rfl (x, j) (inL ((ea x)[j]'hj1)) (inL ((ea x)[j]'hj1)).2
        fun c' ↦ ?_).trans ?_
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, eq_comm]
      · have hsym : P.c7[j]'hj1' = inL ((ea x)[j]'hj1) := by simp [P, vP]
        rw [hsym]
        exact congrArg (fun w ↦ dH _ w _)
          (funext fun i ↦ (bC.mC P 0 (Nat.zero_le _) kP j hj_lt i).symm)
    · have hj1' : ¬ (j < P.c7.length) := by simp [P, vP, hj1]
      by_cases hj2 : j < (ea x).length + q.eval (ea x).length
      · have hj2' : j < P.c7.length + P.Q := by simp [P, vP, hj2]
        rw [zU P kP j hj_lt hk' hj1' hj2']
        dsimp only [iF, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hd2 : decide (j < (ea x).length + P.Q) = true := by simp [P, vP, hj2]
        rw [if_pos (decide_eq_true hk), if_neg hnd1, if_pos hd2]
        exact congrArg (fun w ↦ dH _ w _)
          (funext fun i ↦ bC.mC P 0 (Nat.zero_le _) kP j hj_lt i)
      · have hj2' : ¬ (j < P.c7.length + P.Q) := by simp [P, vP, hj2]
        rw [w7 P kP j hj_lt hk' hj1' hj2']
        dsimp only [iF, cellWire, auxSlot, Function.comp_apply]
        have hnd1 : ¬ (decide (j < (ea x).length) = true) := by simp [hj1]
        have hnd2 : ¬ (decide (j < (ea x).length + P.Q) = true) := by simp [P, vP, hj2]
        rw [if_pos (decide_eq_true hk), if_neg hnd1, if_neg hnd2]
        exact congrArg (fun w ↦ dH _ w _)
          (funext fun i ↦ bC.mC P 0 (Nat.zero_le _) kP j hj_lt i)
  · have hk' : kP ≠ P.M.eK tm.k₀ := hk
    rw [w8 P kP j hj_lt hk']
    dsimp only [iF, cellWire, auxSlot, Function.comp_apply]
    have hnd : ¬ (decide (k = M.eK tm.k₀) = true) := by simp [hk]
    rw [if_neg hnd]
    exact congrArg (fun w ↦ dH _ w _)
      (funext fun i ↦ bC.mC P 0 (Nat.zero_le _) kP j hj_lt i)

def fD (x : α) : ℕ :=
  1 + M.nK * (vP ea M inL inR hinR aE q pTime x).S +
    ((vP ea M inL inR hinR aE q pTime x).Q - 1)

def lZ (k : Fin M.nK) (q0 : (α × ℕ) × ℕ)
    (i : Fin (aO M + 4 * aP M)) : ℕ :=
  let P := vP ea M inL inR hinR aE q pTime q0.1.1
  let t := q0.1.2; let j := q0.2
  let jRight := if decide (j + 1 < P.S) then j + 1 else j
  if i.1 < aO M then P.lJ t i.1
  else if i.1 < aO M + aP M then P.i9 t k.1 (j - 1) (i.1 - aO M)
  else if i.1 < aO M + 2 * aP M then
    P.i9 t k.1 j (i.1 - (aO M + aP M))
  else if i.1 < aO M + 3 * aP M then
    P.i9 t k.1 jRight (i.1 - (aO M + 2 * aP M))
  else P.i9 (t + 1) k.1 j (i.1 - (aO M + 3 * aP M))

noncomputable def qw (k : Fin M.nK) (p : α × ℕ) (j : ℕ) : List Bool :=
  let P := vP ea M inL inR hinR aE q pTime p.1
  let aux := P.bU +
    (fD ea M inL inR hinR aE q pTime p.1 +
      p.2 * (1 + M.nK + M.nK * P.S) + 1 + M.nK + k.1 * P.S + j) *
      dS M inR aE
  let w := fun i ↦ lZ ea M inL inR hinR aE q pTime k (p, j) i
  if decide (j = 0) then
    if decide (j + 1 = P.S) then
      dH (d5 (fq M k true true)) w aux
    else dH (d5 (fq M k true false)) w aux
  else
    if decide (j + 1 = P.S) then
      dH (d5 (fq M k false true)) w aux
    else dH (d5 (fq M k false false)) w aux

lemma zV :
    aD (aR ea aF) (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        (List.range (vP ea M inL inR hinR aE q pTime p.1).S).flatMap fun j ↦
          qw ea M inL inR hinR aE q pTime k p j) := by
  let B := dS M inR aE
  have hQ := pZ ea M inL inR hinR aE q pTime
  have hS := p7 ea M inL inR hinR aE q pTime
  have hRS := lY ea M inL inR hinR aE q pTime
  have hN0 := lC ea M inL inR hinR aE q pTime
  have hs3 : aD ea aF
      (fD ea M inL inR hinR aE q pTime) :=
    cW (cW (bZ 1) (e8 (bZ M.nK) hS)) (psub' hQ (bZ 1))
  have hStepLen : aD ea aF
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) :=
    cW (bZ (1 + M.nK)) (e8 (bZ M.nK) hS)
  let eaT := aR ea aF
  have hxT : aD eaT ea Prod.fst := Eo
  have htT : aD eaT aF Prod.snd := Ep
  have hSP : aD eaT aF
      (fun p : α × ℕ ↦ (vP ea M inL inR hinR aE q pTime p.1).S) :=
    (hxT.comp hS).of_eq fun _ ↦ rfl
  have hSlotT : aD eaT aF
      (fun p : α × ℕ ↦ fD ea M inL inR hinR aE q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime p.1).S)) :=
    cW (hxT.comp hs3) (e8 htT (hxT.comp hStepLen))
  let eaTJ := aR eaT aF
  refine wc _ fun k ↦ ?_
  have hCellBody : aD eaTJ (id : List Bool → List Bool)
      (fun q0 : (α × ℕ) × ℕ ↦
        qw ea M inL inR hinR aE q pTime k q0.1 q0.2) := by
    have hp : aD eaTJ eaT Prod.fst := Eo
    have hj : aD eaTJ aF Prod.snd := Ep
    have hx' : aD eaTJ ea (fun q0 ↦ q0.1.1) := hp.comp hxT
    have ht' : aD eaTJ aF (fun q0 ↦ q0.1.2) := hp.comp htT
    have hS' : aD eaTJ aF
        (fun q0 ↦ (vP ea M inL inR hinR aE q pTime q0.1.1).S) := hx'.comp hS
    have hRS' : aD eaTJ aF
        (fun q0 ↦ (vP ea M inL inR hinR aE q pTime q0.1.1).cP) := hx'.comp hRS
    have hjR : aD eaTJ aF
        (fun q0 : (α × ℕ) × ℕ ↦
          if decide (q0.2 + 1 < (vP ea M inL inR hinR aE q pTime q0.1.1).S) then q0.2 + 1
          else q0.2) :=
      aD.ite (Lq (cW hj (bZ 1)) hS') (cW hj (bZ 1)) hj
    have hw (i : Fin (aO M + 4 * aP M)) :
        aD eaTJ aF
          (fun q0 ↦ lZ ea M inL inR hinR aE q pTime k q0 i) := by
      dsimp only [lZ]
      have mkCell (tF jF : (α × ℕ) × ℕ → ℕ)
          (htF : aD eaTJ aF tF)
          (hjF : aD eaTJ aF jF) (b : ℕ) :
          aD eaTJ aF
            (fun q0 ↦
              (vP ea M inL inR hinR aE q pTime q0.1.1).i9 (tF q0) k.1 (jF q0) b) :=
        (cW (cW (e8 htF hRS') (bZ (aO M + aP M)))
          (cW (e8 (cW (e8 (bZ k.1) hS') hjF) (bZ (aP M)))
            (bZ b))).of_eq fun _ ↦ by
              rw [bC.rT]
              dsimp only [vP, dL]
              omega
      split_ifs
      · exact (cW (e8 ht' hRS') (bZ i.1)).of_eq fun _ ↦ by
          rw [bC.p9]
      · exact mkCell _ _ ht' (psub' hj (bZ 1)) _
      · exact mkCell _ _ ht' hj _
      · exact mkCell _ _ ht' hjR _
      · exact mkCell _ _ (cW ht' (bZ 1)) hj _
    have haux : aD eaTJ aF
        (fun q0 : (α × ℕ) × ℕ ↦
          (vP ea M inL inR hinR aE q pTime q0.1.1).bU +
            (fD ea M inL inR hinR aE q pTime q0.1.1 +
              q0.1.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime q0.1.1).S) +
              1 + M.nK + k.1 * (vP ea M inL inR hinR aE q pTime q0.1.1).S + q0.2) * B) :=
      cW (hx'.comp hN0)
        (e8 (cW (cW (cW (cW (hp.comp hSlotT) (bZ 1)) (bZ M.nK))
          (e8 (bZ k.1) hS')) hj) (bZ B))
    let encG (z l : Bool) :=
      m4 (fq M k z l)
        (fun i q0 ↦ lZ ea M inL inR hinR aE q pTime k q0 i) _ hw haux
    exact (aD.ite (Ls hj (bZ 0))
      (aD.ite (Ls (cW hj (bZ 1)) hS')
        (encG true true) (encG true false))
      (aD.ite (Ls (cW hj (bZ 1)) hS')
        (encG false true) (encG false false))).of_eq fun ⟨p, j⟩ ↦ by
          simp [qw, B]
  exact hSP.ow hCellBody

lemma Ew :
    aD ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange (vP ea M inL inR hinR aE q pTime x).T).flatMap fun t ↦
        (vP ea M inL inR hinR aE q pTime x).jG t.1 t.2).zipIdx
        (fD ea M inL inR hinR aE q pTime x)).flatMap
        (iF (dS M inR aE))) := by
  let B := dS M inR aE
  have hQ := pZ ea M inL inR hinR aE q pTime
  have hT := r9 ea M inL inR hinR aE q pTime
  have hS := p7 ea M inL inR hinR aE q pTime
  have hRS := lY ea M inL inR hinR aE q pTime
  have hN0 := lC ea M inL inR hinR aE q pTime
  have hs3 : aD ea aF
      (fD ea M inL inR hinR aE q pTime) :=
    cW (cW (bZ 1) (e8 (bZ M.nK) hS)) (psub' hQ (bZ 1))
  have hStepLen : aD ea aF
      (fun x ↦ 1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) :=
    cW (bZ (1 + M.nK)) (e8 (bZ M.nK) hS)
  let eaT := aR ea aF
  have hxT : aD eaT ea Prod.fst := Eo
  have htT : aD eaT aF Prod.snd := Ep
  have hSlotT : aD eaT aF
      (fun p : α × ℕ ↦ fD ea M inL inR hinR aE q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime p.1).S)) :=
    cW (hxT.comp hs3) (e8 htT (hxT.comp hStepLen))
  let wCtrlStepVal (p : α × ℕ) (i : Fin (2 * aO M + aP M)) : ℕ :=
    let P := vP ea M inL inR hinR aE q pTime p.1
    if i.1 < aO M then P.lJ p.2 i.1
    else if i.1 < aO M + aP M then P.tw p.2 (i.1 - aO M)
    else P.lJ (p.2 + 1) (i.1 - (aO M + aP M))
  have hwCtrlStep (i : Fin (2 * aO M + aP M)) :
      aD eaT aF (fun p ↦ wCtrlStepVal p i) := by
    dsimp only [wCtrlStepVal]
    split_ifs
    · exact (cW (e8 htT (hxT.comp hRS)) (bZ i.1)).of_eq fun _ ↦ by
        rw [bC.p9]; rfl
    · exact (cW (cW (e8 htT (hxT.comp hRS)) (bZ (aO M)))
        (bZ (i.1 - aO M))).of_eq fun _ ↦ by
        rw [bC.Dm]; rfl
    · exact (cW (e8 (cW htT (bZ 1)) (hxT.comp hRS))
        (bZ (i.1 - (aO M + aP M)))).of_eq fun _ ↦ by
        rw [bC.p9]; rfl
  have hCtrlPart := m4 (ko M) (fun i p ↦ wCtrlStepVal p i)
    (fun p ↦ (vP ea M inL inR hinR aE q pTime p.1).bU +
      (fD ea M inL inR hinR aE q pTime p.1 +
        p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime p.1).S)) * B)
    hwCtrlStep (cW (hxT.comp hN0) (e8 hSlotT (bZ B)))
  let wHeadVal (k : Fin M.nK) (p : α × ℕ) (i : Fin (aO M + 2 * aP M)) : ℕ :=
    let P := vP ea M inL inR hinR aE q pTime p.1
    if i.1 < aO M then P.lJ p.2 i.1
    else if i.1 < aO M + aP M then P.tw p.2 (i.1 - aO M)
    else P.i9 p.2 k.1 0 (i.1 - (aO M + aP M))
  have hHeadPart : aD eaT (id : List Bool → List Bool)
      (fun p : α × ℕ ↦ (List.finRange M.nK).flatMap fun k ↦
        dH (d5 (gW M k)) (fun i ↦ wHeadVal k p i)
          ((vP ea M inL inR hinR aE q pTime p.1).bU +
            (fD ea M inL inR hinR aE q pTime p.1 +
              p.2 * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime p.1).S) +
              1 + k.1) * B)) := by
    refine wc _ fun k ↦ m4 (gW M k)
      (fun i p ↦ wHeadVal k p i) _ (fun i ↦ ?_)
      (cW (hxT.comp hN0) (e8 (cW (cW hSlotT (bZ 1)) (bZ k.1)) (bZ B)))
    dsimp only [wHeadVal]
    split_ifs
    · exact (cW (e8 htT (hxT.comp hRS)) (bZ i.1)).of_eq fun _ ↦ by
        rw [bC.p9]; rfl
    · exact (cW (cW (e8 htT (hxT.comp hRS)) (bZ (aO M)))
        (bZ (i.1 - aO M))).of_eq fun _ ↦ by
        rw [bC.Dm]; rfl
    · exact (cW (cW (e8 htT (hxT.comp hRS))
        (bZ (aO M + aP M)))
        (cW (e8 (e8 (bZ k.1) (hxT.comp hS)) (bZ (aP M)))
          (bZ (i.1 - (aO M + aP M))))).of_eq fun _ ↦ by
        rw [bC.rT]; simp [vP]; omega
  have hCellPart := zV ea M inL inR hinR aE q pTime
  refine (hT.ow (y7 (y7 hCtrlPart hHeadPart) hCellPart)).of_eq fun x ↦ ?_
  symm
  have hstep_len : ∀ t : Fin (vP ea M inL inR hinR aE q pTime x).T,
      ((vP ea M inL inR hinR aE q pTime x).jG t.1 t.2).length =
        1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S := by
    intro t
    rw [bC.j6, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      jz _ _ (vP ea M inL inR hinR aE q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]
    simp only [vP, lB]
    omega
  refine r4
    (fun t : Fin (vP ea M inL inR hinR aE q pTime x).T ↦
      (vP ea M inL inR hinR aE q pTime x).jG t.1 t.2) hstep_len
    (fD ea M inL inR hinR aE q pTime x) (iF B) _ fun t ht ↦ ?_
  have hsplit : (vP ea M inL inR hinR aE q pTime x).jG t ht =
      [⟨2 * aO M + aP M, ko M,
        (vP ea M inL inR hinR aE q pTime x).iQ t ht⟩] ++
      ((List.finRange M.nK).map fun k ↦
        (⟨aO M + 2 * aP M, gW M k,
          (vP ea M inL inR hinR aE q pTime x).g4 t (Nat.le_of_lt ht) k⟩ :
            kL (vP ea M inL inR hinR aE q pTime x).bU)) ++
      ((List.finRange M.nK).flatMap fun k ↦
        (List.finRange (vP ea M inL inR hinR aE q pTime x).S).map fun j ↦
          (⟨aO M + 4 * aP M, fq M k (j.1 == 0)
            (j.1 + 1 == (vP ea M inL inR hinR aE q pTime x).S),
            (vP ea M inL inR hinR aE q pTime x).fG t ht k j.1 j.2⟩ :
              kL (vP ea M inL inR hinR aE q pTime x).bU)) := by
    rw [bC.j6]; rfl
  rw [hsplit, jc, jc]
  simp only [List.length_append, List.length_singleton, List.length_map, List.length_finRange]
  congr 1
  · congr 1
    · simp only [List.zipIdx_singleton, List.flatMap_singleton, iF]
      congr 2; funext i
      refine (bC.Da (vP ea M inL inR hinR aE q pTime x)
        t ht i).trans ?_
      dsimp only [wCtrlStepVal, vP, dL]
      by_cases h1 : i.1 < aO M
      · simp only [h1, ↓reduceIte]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : i.1 < aO M + aP M <;> simp only [h2, ↓reduceIte]
    · have hhd := j7
        (fun k : Fin M.nK ↦ (⟨aO M + 2 * aP M, gW M k,
          (vP ea M inL inR hinR aE q pTime x).g4 t (Nat.le_of_lt ht) k⟩ :
            kL (vP ea M inL inR hinR aE q pTime x).bU))
        (fD ea M inL inR hinR aE q pTime x +
          t * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) + 1) (iF B)
        (fun k ↦ if hk : k < M.nK then
          dH (d5 (gW M ⟨k, hk⟩))
            (fun i ↦ wHeadVal ⟨k, hk⟩ (x, t) i)
            ((vP ea M inL inR hinR aE q pTime x).bU +
              (fD ea M inL inR hinR aE q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) +
                1 + k) * B) else [])
        fun k hk ↦ by
          simp only [hk, ↓reduceDIte, iF]
          congr 2; funext i
          refine (bC.Cc (vP ea M inL inR hinR aE q pTime x)
            t (Nat.le_of_lt ht) ⟨k, hk⟩ i).trans ?_
          dsimp only [wHeadVal, vP, dL]
          by_cases h1 : i.1 < aO M
          · simp only [h1, ↓reduceIte]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : i.1 < aO M + aP M <;> simp only [h2, ↓reduceIte]
      rw [hhd]
      have hz : (List.finRange M.nK).zipIdx 0 = (List.finRange M.nK).map fun k ↦ (k, k.1) :=
        List.ext_getElem (by simp) fun i _ _ ↦ by simp
      have hfin : (List.finRange M.nK).flatMap (fun k ↦
          dH (d5 (gW M k)) (fun i ↦ wHeadVal k (x, t) i)
            ((vP ea M inL inR hinR aE q pTime x).bU +
              (fD ea M inL inR hinR aE q pTime x +
                t * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) +
                1 + k.1) * B)) =
          (((List.finRange M.nK).map id).zipIdx 0).flatMap fun q0 ↦
            dH (d5 (gW M q0.1)) (fun i ↦ wHeadVal q0.1 (x, t) i)
              ((vP ea M inL inR hinR aE q pTime x).bU +
                (fD ea M inL inR hinR aE q pTime x +
                  t * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) +
                  1 + q0.1.1) * B) := by
        rw [List.map_id, hz, List.flatMap_map]
      rw [hfin]
      symm
      exact j7 id 0 _ _ fun k hk ↦ by simp [hk]
  · rw [jZ (n := M.nK)
      (c := (vP ea M inL inR hinR aE q pTime x).S)
      (fun k : Fin M.nK ↦
        (List.finRange (vP ea M inL inR hinR aE q pTime x).S).map fun j ↦
          (⟨aO M + 4 * aP M, fq M k (j.1 == 0)
            (j.1 + 1 == (vP ea M inL inR hinR aE q pTime x).S),
            (vP ea M inL inR hinR aE q pTime x).fG t ht k j.1 j.2⟩ :
              kL (vP ea M inL inR hinR aE q pTime x).bU))
      (fun _ ↦ by rw [List.length_map, List.length_finRange])
      (fD ea M inL inR hinR aE q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) + (1 + M.nK))
      (iF B)]
    refine List.flatMap_congr fun k _ ↦ ?_
    refine j7
      (fun j : Fin (vP ea M inL inR hinR aE q pTime x).S ↦
        (⟨aO M + 4 * aP M, fq M k (j.1 == 0)
          (j.1 + 1 == (vP ea M inL inR hinR aE q pTime x).S),
          (vP ea M inL inR hinR aE q pTime x).fG t ht k j.1 j.2⟩ :
            kL (vP ea M inL inR hinR aE q pTime x).bU))
      (fD ea M inL inR hinR aE q pTime x +
        t * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) +
        (1 + M.nK) + k.1 * (vP ea M inL inR hinR aE q pTime x).S)
      (iF B) _ fun j hj ↦ ?_
    dsimp only [iF, qw]
    have haux_eq :
        (vP ea M inL inR hinR aE q pTime x).bU +
          (fD ea M inL inR hinR aE q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) +
              (1 + M.nK) + k.1 * (vP ea M inL inR hinR aE q pTime x).S + j) * B =
        (vP ea M inL inR hinR aE q pTime x).bU +
          (fD ea M inL inR hinR aE q pTime x +
              t * (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) +
              1 + M.nK + k.1 * (vP ea M inL inR hinR aE q pTime x).S + j) *
            dS M inR aE := by
      dsimp only [B]; congr 2; omega
    have hw_eq :
        (fun i ↦ (((vP ea M inL inR hinR aE q pTime x).fG t ht k j hj) i).1) =
        fun i ↦ lZ ea M inL inR hinR aE q pTime k ((x, t), j) i := by
      funext i
      refine (bC.Db (vP ea M inL inR hinR aE q pTime x)
        t ht k j hj i).trans ?_
      dsimp only [lZ, vP, dL]
      by_cases hjr : j + 1 < (ea x).length + q.eval (ea x).length +
          M.maxDepth * pTime.eval ((ea x).length + q.eval (ea x).length) + 1
      · simp only [hjr, ↓reduceIte, decide_true]
      · simp only [hjr, ↓reduceIte, decide_false, Bool.false_eq_true]
    have hc1 : ∀ (z l : Bool) (w1 w2 : Fin (aO M + 4 * aP M) → ℕ) (a1 a2 : ℕ),
        w1 = w2 → a1 = a2 →
        dH (d5 (fq M k z l)) w1 a1 =
        dH (d5 (fq M k z l)) w2 a2 := by
      rintro z l w1 w2 a1 a2 rfl rfl; rfl
    by_cases hj0 : j = 0 <;>
      by_cases hjS : j + 1 = (vP ea M inL inR hinR aE q pTime x).S
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR aE q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      rw [hb0, hbS, if_pos (decide_eq_true hj0), if_pos (decide_eq_true hjS)]
      exact hc1 true true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = true := beq_iff_eq.mpr hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR aE q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd : ¬ (decide (j + 1 = (vP ea M inL inR hinR aE q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, if_pos (decide_eq_true hj0), if_neg hnd]
      exact hc1 true false _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR aE q pTime x).S) = true :=
        beq_iff_eq.mpr hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      rw [hb0, hbS, if_neg hnd0, if_pos (decide_eq_true hjS)]
      exact hc1 false true _ _ _ _ hw_eq haux_eq
    · have hb0 : (j == 0) = false := beq_false_of_ne hj0
      have hbS : (j + 1 == (vP ea M inL inR hinR aE q pTime x).S) = false :=
        beq_false_of_ne hjS
      have hnd0 : ¬ (decide (j = 0) = true) := fun h ↦ hj0 (of_decide_eq_true h)
      have hndS : ¬ (decide (j + 1 = (vP ea M inL inR hinR aE q pTime x).S) = true) :=
        fun h ↦ hjS (of_decide_eq_true h)
      rw [hb0, hbS, if_neg hnd0, if_neg hndS]
      exact hc1 false false _ _ _ _ hw_eq haux_eq

theorem oK :
    aD ea b9
      (fun x ↦
        (dL ea M inL inR hinR aE q pTime x).oB) := by
  let B := dS M inR aE
  have hn : aD ea aF (fun x ↦ (ea x).length) :=
    e5 ea
  have hQ := pZ ea M inL inR hinR aE q pTime
  have hT := r9 ea M inL inR hinR aE q pTime
  have hS := p7 ea M inL inR hinR aE q pTime
  have hRS := lY ea M inL inR hinR aE q pTime
  have hN0 := lC ea M inL inR hinR aE q pTime
  have hLenGs : aD ea aF
      (fun x ↦ (vP ea M inL inR hinR aE q pTime x).jY.length) :=
    (cW (cW (cW (cW (bZ 1) (e8 (bZ M.nK) hS))
      (psub' hQ (bZ 1)))
      (e8 hT (cW (bZ (1 + M.nK)) (e8 (bZ M.nK) hS)))) (bZ 1)).of_eq
      fun x ↦ (xZ (vP ea M inL inR hinR aE q pTime x)).symm
  have hHeader : aD ea (id : List Bool → List Bool)
      (fun x ↦ aZ ((vP ea M inL inR hinR aE q pTime x).bU +
        (vP ea M inL inR hinR aE q pTime x).jY.length * B)) :=
    (cW hN0 (e8 hLenGs (bZ B))).comp lX
  have hBlk0 : aD ea (id : List Bool → List Bool)
      (fun x ↦ dH (d5 (jv M))
        (fun i ↦ (vP ea M inL inR hinR aE q pTime x).lJ 0 i.1)
        ((vP ea M inL inR hinR aE q pTime x).bU + 0 * B)) :=
    m4 (jv M)
      (fun i x ↦ (vP ea M inL inR hinR aE q pTime x).lJ 0 i.1) _
      (fun i ↦ (bZ i.1).of_eq fun _ ↦ by simp [bC.p9])
      (hN0.of_eq fun _ ↦ by simp)
  have hBlk1 := Et ea M inL inR hinR aE q pTime
  have hBlk2 : aD ea (id : List Bool → List Bool) fun x ↦
      ((((List.finRange ((vP ea M inL inR hinR aE q pTime x).Q - 1)).pmap
        (fun r hr ↦ (vP ea M inL inR hinR aE q pTime x).jT r.1 hr)
        fun r _ ↦ by have := r.2; omega).zipIdx
        (1 + M.nK * (vP ea M inL inR hinR aE q pTime x).S)).flatMap (iF B)) := by
    let eaR := aR ea aF
    have hxR : aD eaR ea Prod.fst := Eo
    have hrR : aD eaR aF Prod.snd := Ep
    let wWB (p : α × ℕ) (i : Fin (aP M + aP M)) : ℕ :=
      let P := vP ea M inL inR hinR aE q pTime p.1
      if i.1 < aP M then P.i9 0 (M.eK tm.k₀).1 ((ea p.1).length + p.2) i.1
      else P.i9 0 (M.eK tm.k₀).1 ((ea p.1).length + (p.2 + 1)) (i.1 - aP M)
    have hwWB (i : Fin (aP M + aP M)) :
        aD eaR aF (fun p ↦ wWB p i) := by
      dsimp only [wWB]
      have mkC (jF : α × ℕ → ℕ) (hjF : aD eaR aF jF) (b : ℕ) :
          aD eaR aF
            (fun p ↦ (vP ea M inL inR hinR aE q pTime p.1).i9 0 (M.eK tm.k₀).1
              (jF p) b) :=
        (cW (bZ (aO M + aP M))
          (cW (e8 (cW (e8 (bZ (M.eK tm.k₀).1) (hxR.comp hS)) hjF)
            (bZ (aP M))) (bZ b))).of_eq fun _ ↦ by
          rw [bC.rT]; simp [vP]; omega
      split_ifs
      · exact mkC _ (cW (hxR.comp hn) hrR) i.1
      · exact mkC _ (cW (hxR.comp hn) (cW hrR (bZ 1))) (i.1 - aP M)
    have hauxWB : aD eaR aF
        (fun p : α × ℕ ↦ (vP ea M inL inR hinR aE q pTime p.1).bU +
          (1 + M.nK * (vP ea M inL inR hinR aE q pTime p.1).S + p.2) * B) :=
      cW (hxR.comp hN0)
        (e8 (cW (cW (bZ 1) (e8 (bZ M.nK) (hxR.comp hS))) hrR) (bZ B))
    refine ((psub' hQ (bZ 1)).ow
      (m4 (jw M) (fun i p ↦ wWB p i) _ hwWB hauxWB)).of_eq fun x ↦ ?_
    symm
    refine vT
      (fun r hr ↦ (vP ea M inL inR hinR aE q pTime x).jT r.1 hr)
      (fun r _ ↦ by have := r.2; omega)
      (1 + M.nK * (vP ea M inL inR hinR aE q pTime x).S) (iF B) _ fun r hr ↦ ?_
    dsimp only [iF]; rw [bC.oI]; dsimp only
    congr 2; funext i
    rw [bC.y6]
    dsimp only [wWB]
    by_cases hi : i.1 < aP M
    · have hi' : i.1 < aP (vP ea M inL inR hinR aE q pTime x).M := hi
      rw [dif_pos hi', if_pos hi]
      refine (bC.mC (vP ea M inL inR hinR aE q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, lB, oZ, List.length_map]; rfl
    · have hi' : ¬ (i.1 < aP (vP ea M inL inR hinR aE q pTime x).M) := hi
      rw [dif_neg hi', if_neg hi]
      refine (bC.mC (vP ea M inL inR hinR aE q pTime x)
        0 (Nat.zero_le _) _ _ _ _).trans ?_
      simp only [vP, lB, oZ, List.length_map]; rfl
  have hBlk3 := Ew ea M inL inR hinR aE q pTime
  let s4 (x : α) :=
    let P := vP ea M inL inR hinR aE q pTime x
    1 + M.nK * P.S + (P.Q - 1) + P.T * (1 + M.nK + M.nK * P.S)
  have hs4 : aD ea aF s4 :=
    cW (cW (cW (bZ 1) (e8 (bZ M.nK) hS)) (psub' hQ (bZ 1)))
      (e8 hT (cW (bZ (1 + M.nK)) (e8 (bZ M.nK) hS)))
  let wAcc (x : α) (i : Fin (aO M + aP M)) : ℕ :=
    let P := vP ea M inL inR hinR aE q pTime x
    if i.1 < aO M then P.lJ P.T i.1
    else P.i9 P.T (M.eK tm.k₁).1 0 (i.1 - aO M)
  have hBlk4 : aD ea (id : List Bool → List Bool)
      (fun x ↦ dH (d5 (jE M aE))
        (wAcc x) ((vP ea M inL inR hinR aE q pTime x).bU + s4 x * B)) := by
    refine m4 (jE M aE)
      (fun i x ↦ wAcc x i) _ (fun i ↦ ?_) (cW hN0 (e8 hs4 (bZ B)))
    dsimp only [wAcc]
    split_ifs
    · exact (cW (e8 hT hRS) (bZ i.1)).of_eq fun _ ↦ by
        rw [bC.p9]
    · exact (cW (cW (e8 hT hRS) (bZ (aO M + aP M)))
        (cW (e8 (e8 (bZ (M.eK tm.k₁).1) hS) (bZ (aP M)))
          (bZ (i.1 - aO M)))).of_eq fun _ ↦ by
        rw [bC.rT]; simp [vP]; omega
  have hAll := y7 hHeader (y7 (y7 (y7 (y7 hBlk0 hBlk1) hBlk2) hBlk3) hBlk4)
  refine hAll.B5 fun x ↦ ?_
  change b9 (vP ea M inL inR hinR aE q pTime x).oB = _
  rw [bC.vE, zQ]
  congr 1
  have hslot_fn : (fun p : kL (vP ea M inL inR hinR aE q pTime x).bU × ℕ ↦
      dH (bD p.1.2.1).1 (fun i ↦ (p.1.2.2 i).1)
        ((vP ea M inL inR hinR aE q pTime x).bU +
          p.2 * dS (vP ea M inL inR hinR aE q pTime x).M
            (vP ea M inL inR hinR aE q pTime x).inR
            (vP ea M inL inR hinR aE q pTime x).aE)) = iF B := by
    funext p; dsimp only [iF]; rw [Ci]; rfl
  rw [hslot_fn, bC.jh, jc, jc,
    jc, jc]
  have hcell_len : ((List.finRange (vP ea M inL inR hinR aE q pTime x).M.nK).flatMap
      fun k ↦ (List.finRange (vP ea M inL inR hinR aE q pTime x).S).map fun j ↦
        (vP ea M inL inR hinR aE q pTime x).eO k j.1 j.2).length =
      M.nK * (vP ea M inL inR hinR aE q pTime x).S := by
    rw [jz _ _ (vP ea M inL inR hinR aE q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]; rfl
  have hstep_len : ((List.finRange (vP ea M inL inR hinR aE q pTime x).T).flatMap fun t ↦
      (vP ea M inL inR hinR aE q pTime x).jG t.1 t.2).length =
      (vP ea M inL inR hinR aE q pTime x).T *
        (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) := by
    refine (jz _ _
      (1 + M.nK + M.nK * (vP ea M inL inR hinR aE q pTime x).S) fun t _ ↦ ?_).trans
      (by rw [List.length_finRange])
    rw [bC.j6, List.cons_append, List.length_cons, List.length_append,
      List.length_map, List.length_finRange,
      jz _ _ (vP ea M inL inR hinR aE q pTime x).S (fun _ _ ↦ by simp),
      List.length_finRange]
    simp only [vP, lB]
    omega
  simp only [List.length_append, List.length_singleton, hcell_len, List.length_pmap,
    List.length_finRange, hstep_len, Nat.zero_add]
  congr 1
  · congr 1
    · congr 1
      simp only [List.zipIdx_singleton, List.flatMap_singleton, iF]
      congr 2
  · simp only [List.zipIdx_singleton, List.flatMap_singleton, iF]
    congr 2
    funext i
    rw [bC.y6]
    dsimp only [wAcc]
    by_cases hi : i.1 < aO M
    · have hi' : i.1 < aO (vP ea M inL inR hinR aE q pTime x).M := hi
      rw [dif_pos hi', if_pos hi]
      exact bC.Gt (vP ea M inL inR hinR aE q pTime x)
        (vP ea M inL inR hinR aE q pTime x).T le_rfl ⟨i.1, hi'⟩
    · have hi' : ¬ (i.1 < aO (vP ea M inL inR hinR aE q pTime x).M) := hi
      rw [dif_neg hi', if_neg hi]
      exact bC.mC (vP ea M inL inR hinR aE q pTime x)
        (vP ea M inL inR hinR aE q pTime x).T le_rfl _ 0 _ _

end Er

end Computability

end

end Oj

section Ol

section

namespace Computability

open Turing StateTransition

theorem o7 {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {L : Set α} (hL : InNP ea L) :
    d7 ea b9 L pG := by
  rcases Lk.mp hL with ⟨q, V, hVP, hVL⟩
  rcases cT.mp hVP with ⟨MV⟩
  let M : cw MV.tm := Gq MV.tm
  let inL : αΓ → Fin M.C := fun a ↦ M.m5 (MV.inputAlphabet.symm (.inl a))
  let inR : Bool → Fin M.C := fun b ↦ M.m5 (MV.inputAlphabet.symm (.inr b))
  have hinR : Function.Injective inR :=
    M.zj.comp (MV.inputAlphabet.symm.injective.comp Sum.inr_injective)
  let aE : Fin M.C → Bool := fun c ↦
    match M.ev MV.tm.k₁ c with
    | some s => MV.outputAlphabet s
    | none => false
  let f : α → aV := fun x ↦
    (dL ea M inL inR hinR aE q MV.time x).oB
  refine vG.mpr
    ⟨f, oK ea M inL inR hinR aE q MV.time, ?_⟩
  have hrun : ∀ (x : α) (w : List Bool), w.length ≤ q.eval (ea x).length →
      let initCfg : ju (Fin M.nK) (Fin M.e9) (Fin M.dW) (Fin M.C) :=
        (some M.qN, M.u7,
          fun k ↦ if k = M.eK MV.tm.k₀ then (ea x).map inL ++ w.map inR else [])
      let res :=
        (cQ M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
          initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (M.eK MV.tm.k₁)).head? = some sym ∧
        (aE sym = true ↔ V (x, w) = true) := by
    intro x w hw initCfg res
    have hlen_le :
        (aR ea id (x, w)).length ≤ (ea x).length + q.eval (ea x).length := by
      simp only [e6, id_eq, List.length_append, List.length_map]
      omega
    have hout_t : TM2OutputsInTime MV.tm
        ((aR ea id (x, w)).map MV.inputAlphabet.invFun)
        (some ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun))
        (MV.time.eval ((ea x).length + q.eval (ea x).length)) :=
      (MV.outputsFun (x, w)).mono (MV.time.mJ hlen_le)
    have hmap : ((aR ea id (x, w)).map MV.inputAlphabet.invFun).map M.m5 =
        (ea x).map inL ++ w.map inR := by
      rw [e6, id_eq, List.map_append, List.map_append, List.map_map,
        List.map_map, List.map_map, List.map_map]
      simp [inL, inR, Function.comp_def]
    let initCfg0 : ju (Fin M.nK) (Fin M.e9) (Fin M.dW) (Fin M.C) :=
      (some M.qN, M.u7, fun k ↦ if k = M.eK MV.tm.k₀ then
        ((aR ea id (x, w)).map MV.inputAlphabet.invFun).map M.m5 else [])
    let res0 :=
      (cQ M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
        initCfg0
    have hsim : res0.1 = none ∧ (res0.2.2 (M.eK MV.tm.k₁)).head?.bind (M.ev MV.tm.k₁) =
        ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? :=
      M.r6 hout_t
    have hout_head : ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? =
        some (MV.outputAlphabet.invFun (V (x, w))) := by
      simp [encodeBool]
    rw [hout_head] at hsim
    have hres_eq : res0 = res := by
      have hm1 : initCfg0 = initCfg := by
        dsimp only [initCfg0, initCfg]; rw [hmap]
      dsimp only [res0, res]; rw [hm1]
    rw [hres_eq] at hsim
    rcases hhead : (res.2.2 (M.eK MV.tm.k₁)).head? with _ | sym
    · have hs := hsim.2; rw [hhead] at hs; cases hs
    · have hs : M.ev MV.tm.k₁ sym = some (MV.outputAlphabet.invFun (V (x, w))) := by
        have hs0 := hsim.2; rw [hhead] at hs0; exact hs0
      refine ⟨hsim.1, sym, rfl, ?_⟩
      dsimp only [aE]
      rw [hs]
      simp [Equiv.apply_symm_apply]
  intro x
  rw [hVL x, qJ]
  dsimp only [f]
  rw [bC.rW]
  constructor
  · rintro ⟨w, hw, hV⟩
    obtain ⟨hpc, sym, hhd, hacc⟩ := hrun x w hw
    exact ⟨w, hw, hpc, sym, hhd, hacc.mpr hV⟩
  · rintro ⟨w, hw, hpc, sym, hhd, hacc⟩
    obtain ⟨_, sym', hhd', hacc'⟩ := hrun x w hw
    have hsym : sym = sym' := Option.some.inj (hhd.symm.trans hhd')
    exact ⟨w, hw, hacc'.mp (hsym ▸ hacc)⟩

end Computability

end

end Ol

namespace zW

open Turing Computability

section Restrict

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

def kG : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ kG q
  | .peek _ _ q => kG q
  | .pop _ _ q => kG q
  | .load _ q => kG q
  | .branch _ q₁ q₂ => kG q₁ ∪ kG q₂
  | .goto _ => ∅
  | .halt => ∅

theorem Fv [Finite σ] (q : TM2.Stmt Γ Λ σ) : (kG q).Finite := by
  induction q with
  | push k f q ih => exact (Set.finite_range _).union ih
  | peek _ _ q ih => exact ih
  | pop _ _ q ih => exact ih
  | load _ q ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ => exact ih₁.union ih₂
  | goto _ => exact Set.finite_empty
  | halt => exact Set.finite_empty

abbrev Ez (P : ∀ k, Γ k → Prop) : K → Type := fun k => {x : Γ k // P k x}

def k3 (P : ∀ k, Γ k → Prop) :
    (q : TM2.Stmt Γ Λ σ) → (∀ s ∈ kG q, P s.1 s.2) → TM2.Stmt (Ez P) Λ σ
  | .push k f q, h => .push k (fun v => ⟨f v, h ⟨k, f v⟩ (Or.inl ⟨v, rfl⟩)⟩)
      (k3 P q (fun s hs => h s (Or.inr hs)))
  | .peek k f q, h => .peek k (fun v o => f v (o.map Subtype.val)) (k3 P q h)
  | .pop k f q, h => .pop k (fun v o => f v (o.map Subtype.val)) (k3 P q h)
  | .load a q, h => .load a (k3 P q h)
  | .branch c q₁ q₂, h => .branch c (k3 P q₁ (fun s hs => h s (Or.inl hs)))
      (k3 P q₂ (fun s hs => h s (Or.inr hs)))
  | .goto l, _ => .goto l
  | .halt, _ => .halt

def l5 (P : ∀ k, Γ k → Prop) (c : TM2.Cfg (Ez P) Λ σ) : TM2.Cfg Γ Λ σ :=
  ⟨c.l, c.var, fun k => (c.stk k).map Subtype.val⟩

theorem Dd (P : ∀ k, Γ k → Prop) : Function.Injective (l5 (Λ := Λ) (σ := σ) P) := by
  intro c d h
  rcases c with ⟨l, v, S⟩
  rcases d with ⟨l', v', S'⟩
  simp only [l5, TM2.Cfg.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  subst h1; subst h2
  have : S = S' := funext fun k =>
    List.map_injective_iff.mpr Subtype.val_injective (congrFun h3 k)
  subst this; rfl

theorem J4 [DecidableEq K] (P : ∀ k, Γ k → Prop) (q : TM2.Stmt Γ Λ σ)
    (h : ∀ s ∈ kG q, P s.1 s.2) (v : σ) (S : ∀ k, List (Ez P k)) :
    TM2.stepAux q v (fun k => (S k).map Subtype.val) =
      l5 P (TM2.stepAux (k3 P q h) v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [TM2.stepAux, k3]
    rw [← ih]
    congr 1
    funext j
    rw [Function.apply_update (fun i (x : List (Ez P i)) => x.map Subtype.val)]
    rfl
  | peek k f q ih =>
    simp only [TM2.stepAux, k3]
    rw [List.head?_map]
    exact ih h _ S
  | pop k f q ih =>
    simp only [TM2.stepAux, k3]
    rw [List.head?_map, ← ih h _ (Function.update S k (S k).tail)]
    congr 1
    funext j
    rw [Function.apply_update (fun i (x : List (Ez P i)) => x.map Subtype.val)]
    simp [List.map_tail]
  | load a q ih =>
    simp only [TM2.stepAux, k3]
    exact ih h _ S
  | branch c q₁ q₂ ih₁ ih₂ =>
    simp only [TM2.stepAux, k3]
    cases c v
    · exact ih₂ _ _ _
    · exact ih₁ _ _ _
  | goto l => rfl
  | halt => rfl

theorem Mz [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ kG (m l), P s.1 s.2) (c : TM2.Cfg (Ez P) Λ σ) :
    TM2.step m (l5 P c) = (TM2.step (fun l => k3 P (m l) (hm l)) c).map (l5 P) := by
  rcases c with ⟨_ | l, v, S⟩
  · rfl
  · simp only [TM2.step, l5, Option.map_some]
    exact congrArg some (J4 P (m l) (hm l) v S)

theorem J6 [DecidableEq K] (P : ∀ k, Γ k → Prop) (m : Λ → TM2.Stmt Γ Λ σ)
    (hm : ∀ l, ∀ s ∈ kG (m l), P s.1 s.2) (n : ℕ) (c : TM2.Cfg (Ez P) Λ σ) :
    (flip bind (TM2.step m))^[n] (some (l5 P c)) =
      ((flip bind (TM2.step (fun l => k3 P (m l) (hm l))))^[n] (some c)).map (l5 P) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    change (flip bind (TM2.step m))^[n] (TM2.step m (l5 P c)) =
      ((flip bind (TM2.step (fun l => k3 P (m l) (hm l))))^[n]
        (TM2.step (fun l => k3 P (m l) (hm l)) c)).map (l5 P)
    rw [Mz P m hm c]
    rcases TM2.step (fun l => k3 P (m l) (hm l)) c with _ | c'
    · simp only [Option.map_none]
      clear ih
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ihn
    · exact ih c'

end Restrict

def reach (tm : FinTM2) : ∀ k, tm.Γ k → Prop :=
  fun k x => k = tm.k₀ ∨ k = tm.k₁ ∨ (⟨k, x⟩ : Σ k, tm.Γ k) ∈ ⋃ l, kG (tm.m l)

theorem Az (tm : FinTM2) (l : tm.Λ) : ∀ s ∈ kG (tm.m l), reach tm s.1 s.2 :=
  fun s hs => Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨l, hs⟩))

noncomputable abbrev gN (tm : FinTM2) : FinTM2 :=
  letI := tm.kDecidableEq
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  letI : Fintype (Ez (reach tm) tm.k₀) := by letI := tm.Γk₀Fin; exact Fintype.ofFinite _
  { K := tm.K, k₀ := tm.k₀, k₁ := tm.k₁, Γ := Ez (reach tm), Λ := tm.Λ, main := tm.main,
    σ := tm.σ, initialState := tm.initialState,
    m := fun l => k3 (reach tm) (tm.m l) (Az tm l) }

theorem Dh (tm : FinTM2) [Finite (tm.Γ tm.k₁)] (k : tm.K) :
    Finite ((gN tm).Γ k) := by
  letI := tm.σFin
  letI := tm.ΛFin
  change Finite {x : tm.Γ k // reach tm k x}
  by_cases h0 : k = tm.k₀
  · subst h0
    letI := tm.Γk₀Fin
    exact Subtype.finite
  by_cases h1 : k = tm.k₁
  · subst h1
    exact Subtype.finite
  have hfin : (⋃ l, kG (tm.m l)).Finite := Set.finite_iUnion fun l => Fv _
  have : Finite (⋃ l, kG (tm.m l)) := hfin.to_subtype
  refine Finite.of_injective
    (fun x : {x : tm.Γ k // reach tm k x} =>
      (⟨⟨k, x.1⟩, (x.2.resolve_left h0).resolve_left h1⟩ : (⋃ l, kG (tm.m l)))) ?_
  intro x y hxy
  have := congrArg (fun z : (⋃ l, kG (tm.m l)) => z.1) hxy
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this
  exact Subtype.ext this

theorem DU (tm : FinTM2) (L : List ((gN tm).Γ (gN tm).k₀)) :
    l5 (reach tm) (initList (gN tm) L) = initList tm (L.map Subtype.val) := by
  letI := tm.kDecidableEq
  change (⟨some tm.main, tm.initialState, fun k => ((initList (gN tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨some tm.main, tm.initialState, (initList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change List.map Subtype.val (dite (k = tm.k₀) _ _) = dite (k = tm.k₀) _ _
  by_cases hk : k = tm.k₀
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

theorem DX (tm : FinTM2) (L : List ((gN tm).Γ (gN tm).k₁)) :
    l5 (reach tm) (haltList (gN tm) L) = haltList tm (L.map Subtype.val) := by
  letI := tm.kDecidableEq
  change (⟨none, tm.initialState, fun k => ((haltList (gN tm) L).stk k).map Subtype.val⟩ :
    TM2.Cfg tm.Γ tm.Λ tm.σ) = ⟨none, tm.initialState, (haltList tm (L.map Subtype.val)).stk⟩
  congr 1
  funext k
  change List.map Subtype.val (dite (k = tm.k₁) _ _) = dite (k = tm.k₁) _ _
  by_cases hk : k = tm.k₁
  · subst hk
    rw [dif_pos rfl, dif_pos rfl]
    rfl
  · rw [dif_neg hk, dif_neg hk]
    rfl

theorem Ly {α β αΓ βΓ : Type} [Finite βΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} (M : TM2ComputableInPolyTime ea eb f) :
    ∃ M' : TM2ComputableInPolyTime ea eb f, ∀ k, Finite (M'.tm.Γ k) := by
  let tm := M.tm
  haveI : Finite (tm.Γ tm.k₁) := Finite.of_equiv _ M.outputAlphabet.symm
  let inA : (gN tm).Γ (gN tm).k₀ ≃ αΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inl rfl)).trans M.inputAlphabet
  let outA : (gN tm).Γ (gN tm).k₁ ≃ βΓ :=
    (Equiv.subtypeUnivEquiv (fun _ => Or.inr (Or.inl rfl))).trans M.outputAlphabet
  refine ⟨⟨⟨gN tm, inA, outA⟩, M.time, fun a => ?_⟩, Dh tm⟩
  have hM := M.outputsFun a
  have hin : (List.map inA.invFun (ea a)).map Subtype.val = List.map M.inputAlphabet.invFun (ea a) := by
    simp only [List.map_map]; rfl
  have hout : (List.map outA.invFun (eb (f a))).map Subtype.val =
      List.map M.outputAlphabet.invFun (eb (f a)) := by
    simp only [List.map_map]; rfl
  letI := tm.kDecidableEq
  have hiter := J6 (reach tm) tm.m (Az tm) hM.steps (initList (gN tm) (List.map inA.invFun (ea a)))
  rw [DU, hin] at hiter
  have hev := hM.evals_in_steps
  change (flip bind (TM2.step tm.m))^[hM.steps] (some (initList tm _)) = _ at hev
  rw [hiter] at hev
  refine ⟨⟨hM.steps, ?_⟩, hM.steps_le_m⟩
  change (flip bind (TM2.step (fun l => k3 (reach tm) (tm.m l) (Az tm l))))^[hM.steps]
    (some (initList (gN tm) (List.map inA.invFun (ea a)))) =
    some (haltList (gN tm) (List.map outA.invFun (eb (f a))))
  have hh : Option.map (haltList tm) (some (List.map M.outputAlphabet.invFun (eb (f a)))) =
      Option.map (l5 (reach tm)) (some (haltList (gN tm) (List.map outA.invFun (eb (f a))))) := by
    change some (haltList tm _) = some (l5 (reach tm) (haltList (gN tm) _))
    rw [DX, hout]
    rfl
  exact Option.map_injective (Dd (reach tm)) (hev.trans hh)

end zW

namespace dG

open Computability Turing

section Iq

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

theorem jA [Finite αΓ] [Finite βΓ] :
    aD (aR ea eb) ea Prod.fst := iW ea eb

theorem oL [Finite αΓ] [Finite βΓ] :
    aD (aR ea eb) eb Prod.snd := i6 ea eb

theorem bF [Finite αΓ] (b : β) :
    aD ea eb (fun _ => b) := f9 ea eb b

theorem jC {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x => f x + g x) :=
  (hf.prodMk hg).comp jL

theorem qmul {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x => f x * g x) :=
  (hf.prodMk hg).comp f8

theorem Cj {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x => f x - g x) :=
  (hf.prodMk hg).comp jM

theorem k4 {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x => f x / g x) :=
  (hf.prodMk hg).comp kZ

theorem jU {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea aF (fun x => f x % g x) :=
  (hf.prodMk hg).comp uj

theorem qle {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea encodeBool (fun x => decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp gI

theorem Iw {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea encodeBool (fun x => decide (f x < g x)) :=
  (hf.prodMk hg).comp k9

theorem jV {f g : α → ℕ} (hf : aD ea aF f)
    (hg : aD ea aF g) :
    aD ea encodeBool (fun x => decide (f x = g x)) :=
  (hf.prodMk hg).comp jO

end Iq

section KD

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}

end KD

end dG

namespace dG

open Computability Turing

theorem qy {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : aD ea eb f) : OMA.S_mo_156324.PolyTime ea eb f := by
  obtain ⟨M⟩ := h
  exact zW.Ly M

theorem ED {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : OMA.S_mo_156324.PolyTime ea eb f) : aD ea eb f :=
  let ⟨M, _⟩ := h; ⟨M⟩

end dG

namespace dG

open Computability Turing

theorem Fw :
    aD (aR (id : List Bool → List Bool) (id : List Bool → List Bool))
      OMA.S_mo_156324.encodePair id := by
  have h1 : aD (aR (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.fst := iW _ _
  have h2 : aD (aR (id : List Bool → List Bool) (id : List Bool → List Bool))
      (id : List Bool → List Bool) Prod.snd := i6 _ _
  have hlen : aD (aR (id : List Bool → List Bool) (id : List Bool → List Bool))
      aF (fun p : List Bool × List Bool => p.1.length) :=
    h1.comp (e5 (id : List Bool → List Bool))
  have hrep := xO.Computability.yZ hlen
    (f9 _ encodeBool true)
  have hf := xO.Computability.pD
    (xO.Computability.pD
      (xO.Computability.pD hrep
        (f9 _ (id : List Bool → List Bool) [false])) h1) h2
  exact hf.B5 fun p => rfl

theorem Ck {P : List Bool → Prop} (h : OMA.S_mo_156324.InNP P) :
    Computability.InNP (id : List Bool → List Bool) {x | P x} := by
  obtain ⟨bound, verify, hV, hiff⟩ := h
  refine ⟨bound, verify, ?_, fun x => hiff x⟩
  have hV' : aD OMA.S_mo_156324.encodePair encodeBool verify := ED hV
  exact (Fw.comp hV').of_eq fun p => rfl

theorem Cm {L : List Bool → Prop}
    (h : d7 b9 (id : List Bool → List Bool) pG
      {x | L x}) : OMA.S_mo_156324.NPHard L := by
  intro P hP
  obtain ⟨f, hf, hfL⟩ := (o7 (Ck hP)).trans h
  exact ⟨f, qy hf, fun x => hfL x⟩

end dG

namespace dG

open Computability Turing

section L

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {S : α → List Bool} {n : α → ℕ}

abbrev E1 (ea : α → List αΓ) := aR ea aF

section Lift

variable (hS : aD ea id S) (hn : aD ea aF n)

include hS hn

end Lift

end L

end dG

namespace dG

open OMA.S_mo_156324

theorem dm {n i j : ℕ} (hj : j < n) : (i * n + j) / n = i ∧ (i * n + j) % n = j := by
  refine ⟨?_, ?_⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]

section Fr

variable (x w : List Bool)

end Fr

theorem Gw {L L' : List Bool} (hl : L.length = L'.length)
    (h : ∀ k < L.length, L.getD k false = L'.getD k false) : L = L' := by
  apply List.ext_getElem hl
  intro k h1 h2
  have := h k h1
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

theorem Cz {n : ℕ} {L L' : List Bool} (hl : L.length = n * n) (hl' : L'.length = n * n)
    (h : ∀ i j, i < n → j < n → L.getD (i * n + j) false = L'.getD (i * n + j) false) : L = L' := by
  apply Gw (hl.trans hl'.symm)
  intro k hk
  rw [hl] at hk
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp at hk
    · exact h0
  have hi : k / n < n := Nat.div_lt_of_lt_mul hk
  have hj : k % n < n := Nat.mod_lt _ hn
  have hk' : k / n * n + k % n = k := Nat.div_add_mod' k n
  have := h (k / n) (k % n) hi hj
  rwa [hk'] at this

end dG

namespace dG

open Computability Turing

section L

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {X : α → List Bool}

end L

end dG

namespace dG

open OMA.S_mo_156324

abbrev AG (n : ℕ) := R.kM n

theorem x7 {α β : Type} (f : α → List β) (c : ℕ) (hc : ∀ a, (f a).length = c) (L : List α) :
    ∀ (k j : ℕ), j < c → (L.flatMap f)[k * c + j]? = L[k]?.bind (fun a => (f a)[j]?) := by
  induction L with
  | nil => intro k j _; simp
  | cons a L ih =>
    intro k j hj
    cases k with
    | zero =>
      simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
      rw [List.getElem?_append_left (by rw [hc]; exact hj)]
    | succ k =>
      simp only [List.flatMap_cons, List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by rw [hc, Nat.add_one_mul]; omega), hc,
        show (k + 1) * c + j - c = k * c + j by rw [Nat.add_one_mul]; omega]
      exact ih k j hj

def jI (n : ℕ) : Fin (2 * n) ≃ Fin n × Bool where
  toFun p := (⟨p.val / 2, by omega⟩, decide (p.val % 2 = 1))
  invFun q := ⟨q.1.val * 2 + q.2.toNat, by have := q.1.2; have := Bool.toNat_le q.2; omega⟩
  left_inv p := by
    apply Fin.ext
    rcases Nat.mod_two_eq_zero_or_one p.val with h | h <;> simp [h] <;> omega
  right_inv q := by
    rcases q with ⟨i, b⟩
    cases b <;> simp <;> apply Fin.ext <;> simp <;> omega

theorem CH (n : ℕ) (p : Fin (2 * n)) : ((jI n p).1.val * 2 + (jI n p).2.toNat) = p.val := by
  have := congrArg Fin.val ((jI n).symm_apply_apply p)
  exact this

theorem zX (n : ℕ) (p : Fin (2 * n)) :
    ((List.finRange n).flatMap (fun i => [(i, false), (i, true)]))[p.val]? = some (jI n p) := by
  have hp := CH n p
  rw [← hp, x7 _ 2 (fun _ => rfl) _ _ _ (by have := Bool.toNat_le (jI n p).2; omega)]
  rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact (jI n p).1.2), Option.bind_some]
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
  cases h : (jI n p).2 <;> simp [h]
  · exact (Prod.ext rfl h.symm)
  · exact (Prod.ext rfl h.symm)

theorem Cn (n : ℕ) :
    ((List.finRange n).flatMap (fun i => [(i, false), (i, true)])).length = 2 * n := by
  simp [List.length_flatMap]
  omega

theorem oC {n : ℕ} (w : AG n) (p q : Fin (2 * n)) :
    (R.iJ w).getD (p.val * (2 * n) + q.val) false =
      decide (w (jI n p) = jI n q) := by
  unfold R.iJ
  simp only
  rw [List.getD_eq_getElem?_getD, x7 _ (2 * n) (fun _ => by rw [List.length_map, Cn]) _ _ _
    q.2, zX n p, Option.bind_some, List.getElem?_map, zX n q]
  rfl

theorem mO {n : ℕ} (w : AG n) :
    (R.iJ w).length = 2 * n * (2 * n) := by
  unfold R.iJ
  simp only [List.length_flatMap, List.length_map, Cn]
  simp
  ring

end dG

namespace dG

structure Inst where
  numVars : ℕ
  clauses : List (Fin numVars × Fin numVars × Fin numVars)

def Inst.vV (Φ : Inst) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, ∀ c ∈ Φ.clauses, ¬ (τ c.1 = τ c.2.1 ∧ τ c.2.1 = τ c.2.2)

section Ring

variable (Φ : Inst)

abbrev nc : ℕ := Φ.clauses.length

def var (o : Fin (nc Φ * 3)) : Fin Φ.numVars :=
  let p := finProdFinEquiv.symm o
  let c := Φ.clauses.get p.1
  ![c.1, c.2.1, c.2.2] p.2

def aft (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Finset (Fin (nc Φ * 3)) :=
  Finset.univ.filter (fun o' => o < o' ∧ var Φ o' = x)

def bef (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Finset (Fin (nc Φ * 3)) :=
  Finset.univ.filter (fun o' => o' < o ∧ var Φ o' = x)

def occ (x : Fin Φ.numVars) : Finset (Fin (nc Φ * 3)) := Finset.univ.filter (fun o' => var Φ o' = x)

def pL (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) :=
  if h : (aft Φ x o).Nonempty then (aft Φ x o).min' h
  else if h' : (occ Φ x).Nonempty then (occ Φ x).min' h' else o

def qz (x : Fin Φ.numVars) (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) :=
  if h : (bef Φ x o).Nonempty then (bef Φ x o).max' h
  else if h' : (occ Φ x).Nonempty then (occ Φ x).max' h' else o

def succ (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) := pL Φ (var Φ o) o

def pred (o : Fin (nc Φ * 3)) : Fin (nc Φ * 3) := qz Φ (var Φ o) o

theorem MA (o : Fin (nc Φ * 3)) : o ∈ occ Φ (var Φ o) := by simp [occ]

theorem KG (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : var Φ (pL Φ x o) = x := by
  unfold pL
  split_ifs with h h'
  · exact (Finset.mem_filter.mp (Finset.min'_mem (aft Φ x o) h)).2.2
  · exact (Finset.mem_filter.mp (Finset.min'_mem (occ Φ x) h')).2
  · exact hx

theorem KI (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : var Φ (qz Φ x o) = x := by
  unfold qz
  split_ifs with h h'
  · exact (Finset.mem_filter.mp (Finset.max'_mem (bef Φ x o) h)).2.2
  · exact (Finset.mem_filter.mp (Finset.max'_mem (occ Φ x) h')).2
  · exact hx

theorem DY (o : Fin (nc Φ * 3)) : var Φ (succ Φ o) = var Φ o := KG Φ _ o rfl

theorem x9 (o : Fin (nc Φ * 3)) : var Φ (pred Φ o) = var Φ o := KI Φ _ o rfl

theorem JI (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : qz Φ x (pL Φ x o) = o := by
  have ho : o ∈ occ Φ x := by simp [occ, hx]
  have hne : (occ Φ x).Nonempty := ⟨o, ho⟩
  by_cases h1 : (aft Φ x o).Nonempty
  · have hs : pL Φ x o = (aft Φ x o).min' h1 := by simp [pL, h1]
    have hm := Finset.mem_filter.mp ((Finset.min'_mem (aft Φ x o) h1))
    have hb : (bef Φ x (pL Φ x o)).Nonempty := ⟨o, by
      simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩⟩
    simp only [qz, hb, dif_pos]
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_contra hc
      push Not at hc
      have := Finset.min'_le (aft Φ x o) y (by simp [aft, hc, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_lt_of_le hy.1 this) (lt_irrefl _)
    · apply Finset.le_max'
      simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩
  · have hs : pL Φ x o = (occ Φ x).min' hne := by simp [pL, h1, hne]
    have hb : ¬ (bef Φ x (pL Φ x o)).Nonempty := by
      rintro ⟨y, hy⟩
      simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have := Finset.min'_le (occ Φ x) y (by simp [occ, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_lt_of_le hy.1 this) (lt_irrefl _)
    simp only [qz, hb, hne, dif_neg, dif_pos, not_false_eq_true]
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      by_contra hc
      push Not at hc
      exact h1 ⟨y, by simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hc, by simpa [occ] using hy⟩⟩
    · exact Finset.le_max' _ _ ho

theorem JK (x) (o : Fin (nc Φ * 3)) (hx : var Φ o = x) : pL Φ x (qz Φ x o) = o := by
  have ho : o ∈ occ Φ x := by simp [occ, hx]
  have hne : (occ Φ x).Nonempty := ⟨o, ho⟩
  by_cases h1 : (bef Φ x o).Nonempty
  · have hs : qz Φ x o = (bef Φ x o).max' h1 := by simp [qz, h1]
    have hm := Finset.mem_filter.mp ((Finset.max'_mem (bef Φ x o) h1))
    have hb : (aft Φ x (qz Φ x o)).Nonempty := ⟨o, by
      simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩⟩
    simp only [pL, hb, dif_pos]
    apply le_antisymm
    · apply Finset.min'_le
      simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and]; rw [hs]; exact ⟨hm.2.1, hx⟩
    · apply Finset.le_min'
      intro y hy
      simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_contra hc
      push Not at hc
      have := Finset.le_max' (bef Φ x o) y (by simp [bef, hc, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_le_of_lt this hy.1) (lt_irrefl _)
  · have hs : qz Φ x o = (occ Φ x).max' hne := by simp [qz, h1, hne]
    have hb : ¬ (aft Φ x (qz Φ x o)).Nonempty := by
      rintro ⟨y, hy⟩
      simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have := Finset.le_max' (occ Φ x) y (by simp [occ, hy.2])
      rw [← hs] at this
      exact absurd (lt_of_le_of_lt this hy.1) (lt_irrefl _)
    simp only [pL, hb, hne, dif_neg, dif_pos, not_false_eq_true]
    apply le_antisymm
    · exact Finset.min'_le _ _ ho
    · apply Finset.le_min'
      intro y hy
      by_contra hc
      push Not at hc
      exact h1 ⟨y, by simp only [bef, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hc, by simpa [occ] using hy⟩⟩

theorem pred_succ (o : Fin (nc Φ * 3)) : pred Φ (succ Φ o) = o := by
  unfold pred
  rw [DY]
  exact JI Φ _ o rfl

theorem succ_pred (o : Fin (nc Φ * 3)) : succ Φ (pred Φ o) = o := by
  unfold succ
  rw [x9]
  exact JK Φ _ o rfl

theorem pred_lt (o : Fin (nc Φ * 3)) (h : ∃ o', o' < o ∧ var Φ o' = var Φ o) : pred Φ o < o := by
  have hn : (bef Φ (var Φ o) o).Nonempty := by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, by simp [bef, hy]⟩
  simp only [pred, qz, hn, dif_pos]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hn)).2.1

end Ring

end dG

namespace dG

structure S3 where
  numVars : ℕ
  clauses : List ((Fin numVars × Bool) × (Fin numVars × Bool) × (Fin numVars × Bool))

def S3.Sat (F : S3) : Prop :=
  ∃ τ : Fin F.numVars → Bool, ∀ c ∈ F.clauses, τ c.1.1 = c.1.2 ∨ τ c.2.1.1 = c.2.1.2 ∨ τ c.2.2.1 = c.2.2.2

section

variable (F : S3)

abbrev nv : ℕ := 2 * F.numVars + 2 * F.clauses.length + 1

def mP (x : Fin F.numVars) : Fin (nv F) := ⟨x.val, by unfold nv; omega⟩

def vN (x : Fin F.numVars) : Fin (nv F) := ⟨F.numVars + x.val, by unfold nv; omega⟩

def vY (j : Fin F.clauses.length) : Fin (nv F) := ⟨2 * F.numVars + j.val, by unfold nv; omega⟩

def tJ (j : Fin F.clauses.length) : Fin (nv F) := ⟨2 * F.numVars + F.clauses.length + j.val, by unfold nv; omega⟩

def vZ : Fin (nv F) := ⟨2 * F.numVars + 2 * F.clauses.length, by unfold nv; omega⟩

def vL (l : Fin F.numVars × Bool) : Fin (nv F) := if l.2 then mP F l.1 else vN F l.1

def yA (j : Fin F.clauses.length) : List (Fin (nv F) × Fin (nv F) × Fin (nv F)) :=
  [(vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j),
   (tJ F j, vL F (F.clauses.get j).2.2, vZ F), (vY F j, tJ F j, tJ F j)]

def cV : Inst where
  numVars := nv F
  clauses := (List.finRange F.numVars).map (fun x => (mP F x, vN F x, vN F x)) ++
    (List.finRange F.clauses.length).flatMap (yA F)

end

theorem ME {a b c : Bool} : ¬ ((!a) = (!b) ∧ (!b) = (!c)) ↔ ¬ (a = b ∧ b = c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem Fy (F : S3) (j : Fin F.clauses.length) {c} (hc : c ∈ yA F j) : c ∈ (cV F).clauses :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, hc⟩)

theorem mem_cons (F : S3) (x : Fin F.numVars) : (mP F x, vN F x, vN F x) ∈ (cV F).clauses :=
  List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_finRange x, rfl⟩)

theorem KO (F : S3) (h : (cV F).vV) : F.Sat := by
  obtain ⟨σ0, hσ0⟩ := h

  obtain ⟨σ, hσ, hz⟩ : ∃ σ : Fin (nv F) → Bool,
      (∀ c ∈ (cV F).clauses, ¬ (σ c.1 = σ c.2.1 ∧ σ c.2.1 = σ c.2.2)) ∧ σ (vZ F) = false := by
    by_cases hz : σ0 (vZ F) = false
    · exact ⟨σ0, hσ0, hz⟩
    · exact ⟨fun v => !σ0 v, fun c hc => ME.mpr (hσ0 c hc), by simpa using hz⟩
  have hN : ∀ x, σ (vN F x) = !σ (mP F x) := by
    intro x
    have := hσ _ (mem_cons F x)
    revert this; cases σ (mP F x) <;> cases σ (vN F x) <;> simp
  have hL : ∀ l : Fin F.numVars × Bool, σ (vL F l) = (σ (mP F l.1) == l.2) := by
    rintro ⟨x, s⟩
    cases s <;> simp [vL, hN]
  refine ⟨fun x => σ (mP F x), fun c hc => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc
  have h1 := hσ _ (Fy F j
    (c := (vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j)) (by simp [yA]))
  have h2 := hσ _ (Fy F j (c := (tJ F j, vL F (F.clauses.get j).2.2, vZ F)) (by simp [yA]))
  have h3 := hσ _ (Fy F j (c := (vY F j, tJ F j, tJ F j)) (by simp [yA]))
  simp only [hL, hz] at h1 h2 h3
  show σ (mP F _) = _ ∨ σ (mP F _) = _ ∨ σ (mP F _) = _
  revert h1 h2 h3
  cases σ (mP F (F.clauses.get j).1.1) <;> cases (F.clauses.get j).1.2 <;>
    cases σ (mP F (F.clauses.get j).2.1.1) <;> cases (F.clauses.get j).2.1.2 <;>
    cases σ (mP F (F.clauses.get j).2.2.1) <;> cases (F.clauses.get j).2.2.2 <;>
    cases σ (vY F j) <;> cases σ (tJ F j) <;> simp

def yD (F : S3) (τ : Fin F.numVars → Bool) (v : ℕ) : Bool :=
  if h : v < F.numVars then τ ⟨v, h⟩
  else if h2 : v < 2 * F.numVars then !τ ⟨v - F.numVars, by omega⟩
  else if h3 : v < 2 * F.numVars + F.clauses.length then
    !((τ (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).1.1 == (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).1.2) ||
      (τ (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).2.1.1 == (F.clauses.get ⟨v - 2 * F.numVars, by omega⟩).2.1.2))
  else if h4 : v < 2 * F.numVars + 2 * F.clauses.length then
    ((τ (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).1.1 ==
        (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).1.2) ||
      (τ (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).2.1.1 ==
        (F.clauses.get ⟨v - 2 * F.numVars - F.clauses.length, by omega⟩).2.1.2))
  else false

def sig (F : S3) (τ : Fin F.numVars → Bool) (v : Fin (nv F)) : Bool := yD F τ v.val

theorem Iz (F : S3) (h : F.Sat) : (cV F).vV := by
  obtain ⟨τ, hτ⟩ := h
  have sP : ∀ x, sig F τ (mP F x) = τ x := by
    intro x
    show yD F τ x.val = _
    rw [yD, dif_pos x.isLt]
  have sN : ∀ x, sig F τ (vN F x) = !τ x := by
    intro x
    have hx := x.isLt
    show yD F τ (F.numVars + x.val) = _
    rw [yD, dif_neg (by omega), dif_pos (by omega)]
    congr 2
    ext; simp
  have sL : ∀ l : Fin F.numVars × Bool, sig F τ (vL F l) = (τ l.1 == l.2) := by
    rintro ⟨x, b⟩
    cases b <;> simp [vL, sP, sN]
  have sY : ∀ j : Fin F.clauses.length, sig F τ (vY F j) =
      !((τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) || (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2)) := by
    intro j
    have hj := j.isLt
    show yD F τ (2 * F.numVars + j.val) = _
    rw [yD, dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have : (⟨2 * F.numVars + j.val - 2 * F.numVars, by omega⟩ : Fin F.clauses.length) = j := by ext; simp
    rw [this]
  have sY' : ∀ j : Fin F.clauses.length, sig F τ (tJ F j) =
      ((τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) || (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2)) := by
    intro j
    have hj := j.isLt
    show yD F τ (2 * F.numVars + F.clauses.length + j.val) = _
    rw [yD, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
    have : (⟨2 * F.numVars + F.clauses.length + j.val - 2 * F.numVars - F.clauses.length, by omega⟩ :
        Fin F.clauses.length) = j := by ext; simp only; omega
    rw [this]
  have sZ : sig F τ (vZ F) = false := by
    show yD F τ (2 * F.numVars + 2 * F.clauses.length) = _
    rw [yD, dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
  refine ⟨sig F τ, fun c hc => ?_⟩
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hc
    show ¬ (sig F τ (mP F x) = sig F τ (vN F x) ∧ sig F τ (vN F x) = sig F τ (vN F x))
    rw [sP, sN]
    cases τ x <;> simp
  · obtain ⟨j, -, hj⟩ := List.mem_flatMap.mp hc
    have hsat := hτ _ (List.get_mem F.clauses j)
    have hj' : c = (vL F (F.clauses.get j).1, vL F (F.clauses.get j).2.1, vY F j) ∨
        c = (tJ F j, vL F (F.clauses.get j).2.2, vZ F) ∨ c = (vY F j, tJ F j, tJ F j) := by
      unfold yA at hj
      rcases List.mem_cons.mp hj with h | hj
      · exact Or.inl h
      rcases List.mem_cons.mp hj with h | hj
      · exact Or.inr (Or.inl h)
      exact Or.inr (Or.inr (List.mem_singleton.mp hj))
    rcases hj' with rfl | rfl | rfl
    · show ¬ (sig F τ (vL F _) = sig F τ (vL F _) ∧ sig F τ (vL F _) = sig F τ (vY F j))
      rw [sL, sL, sY]
      cases τ (F.clauses.get j).1.1 <;> cases (F.clauses.get j).1.2 <;>
        cases τ (F.clauses.get j).2.1.1 <;> cases (F.clauses.get j).2.1.2 <;> simp
    · show ¬ (sig F τ (tJ F j) = sig F τ (vL F _) ∧ sig F τ (vL F _) = sig F τ (vZ F))
      rw [sL, sY', sZ]
      revert hsat
      cases τ (F.clauses.get j).1.1 <;> cases (F.clauses.get j).1.2 <;>
        cases τ (F.clauses.get j).2.1.1 <;> cases (F.clauses.get j).2.1.2 <;>
        cases τ (F.clauses.get j).2.2.1 <;> cases (F.clauses.get j).2.2.2 <;> simp
    · show ¬ (sig F τ (vY F j) = sig F τ (tJ F j) ∧ sig F τ (tJ F j) = sig F τ (tJ F j))
      rw [sY, sY']
      cases (τ (F.clauses.get j).1.1 == (F.clauses.get j).1.2) <;>
        cases (τ (F.clauses.get j).2.1.1 == (F.clauses.get j).2.1.2) <;> simp

theorem MJ (F : S3) : (cV F).vV ↔ F.Sat := ⟨KO F, Iz F⟩

end dG

namespace dG

open Computability Turing

def bY (F : aV) : S3 := ⟨F.numVars, F.clauses⟩

def lv (F : aV) (p : Bool) (v : ℕ) : ℕ := if p then v else F.numVars + v

def lA (F : aV) (o : ℕ) : ℕ :=
  if decide (o / 3 < F.numVars) then
    (if decide (o % 3 = 0) then o / 3 else F.numVars + o / 3)
  else if decide ((o / 3 - F.numVars) % 3 = 0) then
    (if decide (o % 3 = 0) then
      lv F (l7 F ((o / 3 - F.numVars) / 3)) (n6 F ((o / 3 - F.numVars) / 3))
     else if decide (o % 3 = 1) then
      lv F (l8 F ((o / 3 - F.numVars) / 3)) (n7 F ((o / 3 - F.numVars) / 3))
     else 2 * F.numVars + (o / 3 - F.numVars) / 3)
  else if decide ((o / 3 - F.numVars) % 3 = 1) then
    (if decide (o % 3 = 0) then 2 * F.numVars + F.clauses.length + (o / 3 - F.numVars) / 3
     else if decide (o % 3 = 1) then
      lv F (l9 F ((o / 3 - F.numVars) / 3)) (n8 F ((o / 3 - F.numVars) / 3))
     else 2 * F.numVars + 2 * F.clauses.length)
  else
    (if decide (o % 3 = 0) then 2 * F.numVars + (o / 3 - F.numVars) / 3
     else 2 * F.numVars + F.clauses.length + (o / 3 - F.numVars) / 3)

def nO (F : aV) : ℕ := 3 * (F.numVars + 3 * F.clauses.length)

end dG

namespace dG

open Computability Turing

theorem Lz (F : aV) : F.IsSatisfiable ↔ (bY F).Sat := Iff.rfl

theorem IE (G : S3) : nc (cV G) = G.numVars + 3 * G.clauses.length := by
  have h3 : ∀ j, (yA G j).length = 3 := fun j => rfl
  simp only [nc, cV, List.length_append, List.length_map, List.length_finRange, List.length_flatMap, h3,
    List.map_const', List.sum_replicate, smul_eq_mul]
  ring

theorem w6 {β γ : Type} (f : β → List γ) (hf : ∀ b, (f b).length = 3) :
    ∀ (L : List β) (d : ℕ), (L.flatMap f)[d]? = (L[d / 3]?).bind (fun b => (f b)[d % 3]?)
  | [], d => by simp
  | b :: L, d => by
    rw [List.flatMap_cons]
    by_cases hd : d < 3
    · rw [List.getElem?_append_left (by rw [hf]; exact hd)]
      have h1 : d / 3 = 0 := by omega
      have h2 : d % 3 = d := by omega
      simp [h1, h2]
    · rw [List.getElem?_append_right (by rw [hf]; omega), hf, w6 f hf L (d - 3)]
      have h1 : d / 3 = (d - 3) / 3 + 1 := by omega
      have h2 : d % 3 = (d - 3) % 3 := by omega
      rw [h1, h2, List.getElem?_cons_succ]

section V

variable (F : aV)

theorem KQ (l : Fin (bY F).numVars × Bool) : (vL (bY F) l).val = lv F l.2 l.1.val := by
  unfold vL lv; split <;> rfl

theorem JN (G : S3) (c : ℕ) : (cV G).clauses[c]? =
    ((List.finRange G.numVars).map (fun x => (mP G x, vN G x, vN G x)) ++
      (List.finRange G.clauses.length).flatMap (yA G))[c]? := rfl

theorem ML (c : ℕ) (hc : c < (cV (bY F)).clauses.length) :
    ((cV (bY F)).clauses[c].1.val = lA F (3 * c) ∧ (cV (bY F)).clauses[c].2.1.val = lA F (3 * c + 1) ∧
      (cV (bY F)).clauses[c].2.2.val = lA F (3 * c + 2)) := by
  have e0 : 3 * c / 3 = c := by omega
  have e1 : (3 * c + 1) / 3 = c := by omega
  have e2 : (3 * c + 2) / 3 = c := by omega
  have f0 : 3 * c % 3 = 0 := by omega
  have f1 : (3 * c + 1) % 3 = 1 := by omega
  have f2 : (3 * c + 2) % 3 = 2 := by omega
  simp only [lA, e0, e1, e2, f0, f1, f2]
  have hlen : (cV (bY F)).clauses.length = F.numVars + 3 * F.clauses.length := IE (bY F)
  by_cases hcn : c < F.numVars
  · have hT : (cV (bY F)).clauses[c]? =
        some (mP (bY F) ⟨c, hcn⟩, vN (bY F) ⟨c, hcn⟩, vN (bY F) ⟨c, hcn⟩) := by
      rw [JN, List.getElem?_append_left]
      · rw [List.getElem?_eq_getElem (by simpa [bY] using hcn)]
        simp [bY] <;> rfl
      · simpa [bY] using hcn
    obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp hT
    simp only [hT']
    simp [mP, vN, hcn, bY]
  · have hj : (c - F.numVars) / 3 < F.clauses.length := by omega
    have hB : (cV (bY F)).clauses[c]? =
        (yA (bY F) ⟨(c - F.numVars) / 3, hj⟩)[(c - F.numVars) % 3]? := by
      rw [JN, List.getElem?_append_right]
      · simp only [List.length_map, List.length_finRange]
        rw [w6 _ (fun _ => rfl), List.getElem?_eq_getElem (by simpa [bY] using hj)]
        simp [bY] <;> rfl
      · simp [bY]; omega
    have g1 := Br (Φ := F) hj
    have g2 := Bw (Φ := F) hj
    have g3 := BG (Φ := F) hj
    have p1 := Bv (Φ := F) hj
    have p2 := Bz (Φ := F) hj
    have p3 := BH (Φ := F) hj
    let jj : Fin (bY F).clauses.length := ⟨(c - F.numVars) / 3, hj⟩
    rcases (by omega : (c - F.numVars) % 3 = 0 ∨ (c - F.numVars) % 3 = 1 ∨ (c - F.numVars) % 3 = 2)
      with hs | hs | hs
    · rw [hs] at hB
      have hc3 : (yA (bY F) jj)[0]? = some (vL (bY F) ((bY F).clauses.get jj).1,
          vL (bY F) ((bY F).clauses.get jj).2.1, vY (bY F) jj) := by simp [yA]
      obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp (hB.trans hc3)
      simp only [hT', KQ]
      simp [vY, hcn, hs, g1, g2, p1, p2, bY, jj]
    · rw [hs] at hB
      have hc3 : (yA (bY F) jj)[1]? = some (tJ (bY F) jj,
          vL (bY F) ((bY F).clauses.get jj).2.2, vZ (bY F)) := by simp [yA]
      obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp (hB.trans hc3)
      simp only [hT', KQ]
      simp [tJ, vZ, hcn, hs, g3, p3, bY, jj]
    · rw [hs] at hB
      have hc3 : (yA (bY F) jj)[2]? = some (vY (bY F) jj, tJ (bY F) jj, tJ (bY F) jj) := by
        simp [yA]
      obtain ⟨_, hT'⟩ := List.getElem?_eq_some_iff.mp (hB.trans hc3)
      simp only [hT']
      simp [vY, tJ, hcn, hs, bY, jj]

theorem Fz (o : ℕ) (ho : o < nc (cV (bY F)) * 3) :
    (var (cV (bY F)) ⟨o, ho⟩).val = lA F o := by
  obtain ⟨c, r, hr, rfl⟩ : ∃ c r, r < 3 ∧ o = 3 * c + r := ⟨o / 3, o % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have hc : c < (cV (bY F)).clauses.length := by unfold nc at ho; omega
  obtain ⟨h0, h1, h2⟩ := ML F c hc
  have hd : (3 * c + r) / 3 = c := by omega
  have hm : (3 * c + r) % 3 = r := by omega
  unfold var
  simp only [finProdFinEquiv_symm_apply, List.get_eq_getElem, Fin.coe_divNat, hd]
  have hmod : (Fin.modNat (⟨3 * c + r, ho⟩ : Fin (nc (cV (bY F)) * 3))) = ⟨r, hr⟩ := by
    ext; simp only [Fin.coe_modNat]; omega
  rw [hmod]
  interval_cases r
  · simpa using h0
  · simpa using h1
  · simpa using h2

end V

theorem F6 (Φ : Inst) (o s : Fin (nc Φ * 3)) :
    succ Φ o = s ↔ (var Φ s = var Φ o ∧
      ((o < s ∧ ∀ p, o < p → p < s → var Φ p ≠ var Φ o) ∨
       (s ≤ o ∧ (∀ p, o < p → var Φ p ≠ var Φ o) ∧ ∀ p, p < s → var Φ p ≠ var Φ o))) := by
  have hocc : o ∈ occ Φ (var Φ o) := MA Φ o
  have hne : (occ Φ (var Φ o)).Nonempty := ⟨o, hocc⟩
  unfold succ pL
  by_cases h : (aft Φ (var Φ o) o).Nonempty
  · rw [dif_pos h]
    have hm := Finset.mem_filter.mp (Finset.min'_mem (aft Φ (var Φ o) o) h)
    constructor
    · rintro rfl
      refine ⟨hm.2.2, Or.inl ⟨hm.2.1, fun p hp1 hp2 hp3 => ?_⟩⟩
      have := Finset.min'_le (aft Φ (var Φ o) o) p (by simp [aft, hp1, hp3])
      exact absurd (lt_of_lt_of_le hp2 this) (lt_irrefl _)
    · rintro ⟨hv, ⟨hos, hmin⟩ | ⟨-, hno, -⟩⟩
      · apply le_antisymm
        · exact Finset.min'_le _ _ (by simp [aft, hos, hv])
        · by_contra hlt
          push Not at hlt
          exact hmin _ hm.2.1 hlt hm.2.2
      · obtain ⟨p, hp⟩ := h
        simp only [aft, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact absurd hp.2 (hno p hp.1)
  · rw [dif_neg h, dif_pos hne]
    have hm := Finset.mem_filter.mp (Finset.min'_mem (occ Φ (var Φ o)) hne)
    have hno : ∀ p, o < p → var Φ p ≠ var Φ o := fun p hp hv => h ⟨p, by simp [aft, hp, hv]⟩
    constructor
    · rintro rfl
      refine ⟨hm.2, Or.inr ⟨Finset.min'_le _ _ hocc, hno, fun p hp hv => ?_⟩⟩
      have := Finset.min'_le (occ Φ (var Φ o)) p (by simp [occ, hv])
      exact absurd (lt_of_lt_of_le hp this) (lt_irrefl _)
    · rintro ⟨hv, ⟨hos, -⟩ | ⟨-, -, hbef⟩⟩
      · exact absurd hv (hno s hos)
      · apply le_antisymm
        · exact Finset.min'_le _ _ (by simp [occ, hv])
        · by_contra hlt
          push Not at hlt
          exact hbef _ hlt hm.2

theorem CJ (F : aV) : nO F = nc (cV (bY F)) * 3 := by
  rw [IE]; unfold nO; simp only [bY]; ring

end dG

namespace dG

open Computability Turing

section M

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {F : α → aV}

theorem KR (hF : aD ea b9 F) :
    aD ea aF (fun x => (F x).numVars) :=
  hF.comp qB

theorem Me (hF : aD ea b9 F) :
    aD ea aF (fun x => (F x).clauses.length) :=
  hF.comp pI

theorem Nk {p : α → Bool} {v : α → ℕ} (hF : aD ea b9 F)
    (hp : aD ea encodeBool p) (hv : aD ea aF v) :
    aD ea aF (fun x => lv (F x) (p x) (v x)) :=
  (aD.ite hp hv (jC (KR hF) hv)).of_eq fun _ => rfl

section Oz

variable {j : α → ℕ} (hF : aD ea b9 F) (hj : aD ea aF j)

include hF hj

theorem OV : aD ea aF (fun x => n6 (F x) (j x)) :=
  (hF.prodMk hj).comp q9

theorem O1 : aD ea aF (fun x => n7 (F x) (j x)) :=
  (hF.prodMk hj).comp rE

theorem O2 : aD ea aF (fun x => n8 (F x) (j x)) :=
  (hF.prodMk hj).comp rG

theorem O4 : aD ea encodeBool (fun x => l7 (F x) (j x)) :=
  (hF.prodMk hj).comp rD

theorem O5 : aD ea encodeBool (fun x => l8 (F x) (j x)) :=
  (hF.prodMk hj).comp rF

theorem O6 : aD ea encodeBool (fun x => l9 (F x) (j x)) :=
  (hF.prodMk hj).comp rH

end Oz

theorem EH {o : α → ℕ} (hF : aD ea b9 F)
    (ho : aD ea aF o) :
    aD ea aF (fun x => lA (F x) (o x)) := by
  have hn := KR hF
  have hm := Me hF
  have hc := k4 ho (bF 3)
  have hr := jU ho (bF 3)
  have hd := Cj hc hn
  have hj := k4 hd (bF 3)
  have hs := jU hd (bF 3)
  have h2n := qmul (bF 2) hn
  exact (aD.ite (Iw hc hn) (aD.ite (jV hr (bF 0)) hc (jC hn hc))
    (aD.ite (jV hs (bF 0))
      (aD.ite (jV hr (bF 0)) (Nk hF (O4 hF hj) (OV hF hj))
        (aD.ite (jV hr (bF 1)) (Nk hF (O5 hF hj) (O1 hF hj)) (jC h2n hj)))
      (aD.ite (jV hs (bF 1))
        (aD.ite (jV hr (bF 0)) (jC (jC h2n hm) hj)
          (aD.ite (jV hr (bF 1)) (Nk hF (O6 hF hj) (O2 hF hj))
            (jC h2n (qmul (bF 2) hm))))
        (aD.ite (jV hr (bF 0)) (jC h2n hj) (jC (jC h2n hm) hj))))).of_eq
    fun _ => rfl

theorem Oy (hF : aD ea b9 F) :
    aD ea aF (fun x => nO (F x)) :=
  qmul (bF 3) (jC (KR hF) (qmul (bF 3) (Me hF)))

end M

end dG

namespace dG

section D

variable (Φ : Inst)

abbrev kk : ℕ := Φ.numVars + 2

abbrev Vx := Fin (kk Φ) ⊕ Fin (kk Φ) ⊕ (Fin (nc Φ) × Fin 6 × Fin 3)

def s6 (o : Fin (nc Φ * 3)) : Fin (nc Φ) := (finProdFinEquiv.symm o).1

def wT (o : Fin (nc Φ * 3)) : Fin 3 := (finProdFinEquiv.symm o).2

def jB (j : Fin (nc Φ)) (r : Fin 3) : Fin (nc Φ * 3) := finProdFinEquiv (j, r)

def gv (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) : Vx Φ := Sum.inr (Sum.inr (j, l, r))

def uv (v : Fin (kk Φ)) : Vx Φ := Sum.inl v

def wv (v : Fin (kk Φ)) : Vx Φ := Sum.inr (Sum.inl v)

def entry (o : Fin (nc Φ * 3)) : Vx Φ := gv Φ (s6 Φ o) 0 (wT Φ o)

def exit (o : Fin (nc Φ * 3)) : Vx Φ := gv Φ (s6 Φ o) 5 (wT Φ o)

def vk (o : Fin (nc Φ * 3)) : Fin (kk Φ) := Fin.castLE (Nat.le_add_right _ 2) (var Φ o)

def iz (v : Fin (kk Φ)) : Finset (Fin (nc Φ * 3)) := Finset.univ.filter (fun o => vk Φ o = v)

def dK : Vx Φ × Bool → Vx Φ × Bool
  | (Sum.inr (Sum.inr (j, l, r)), false) => (gv Φ j l (r + 1), false)
  | (Sum.inr (Sum.inr (j, l, r)), true) =>
      if h : l.val < 5 then (gv Φ j ⟨l.val + 1, by omega⟩ r, true)
      else if jB Φ j r < succ Φ (jB Φ j r) then (entry Φ (succ Φ (jB Φ j r)), true)
      else (wv Φ (vk Φ (jB Φ j r)), false)
  | (Sum.inl v, false) =>
      if h : (iz Φ v).Nonempty then (entry Φ ((iz Φ v).min' h), true) else (wv Φ v, false)
  | (Sum.inl v, true) => (wv Φ v, true)
  | (Sum.inr (Sum.inl v), false) => (uv Φ (v + 1), false)
  | (Sum.inr (Sum.inl v), true) => (uv Φ (v - 1), true)

def win : Vx Φ × Bool → Vx Φ × Bool
  | (Sum.inr (Sum.inr (j, l, r)), false) => (gv Φ j l (r - 1), false)
  | (Sum.inr (Sum.inr (j, l, r)), true) =>
      if h : 0 < l.val then (gv Φ j ⟨l.val - 1, by omega⟩ r, true)
      else if pred Φ (jB Φ j r) < jB Φ j r then (exit Φ (pred Φ (jB Φ j r)), true)
      else (uv Φ (vk Φ (jB Φ j r)), false)
  | (Sum.inr (Sum.inl v), false) =>
      if h : (iz Φ v).Nonempty then (exit Φ ((iz Φ v).max' h), true) else (uv Φ v, false)
  | (Sum.inr (Sum.inl v), true) => (uv Φ v, true)
  | (Sum.inl v, false) => (wv Φ (v - 1), false)
  | (Sum.inl v, true) => (wv Φ (v + 1), true)

theorem pN (o : Fin (nc Φ * 3)) : jB Φ (s6 Φ o) (wT Φ o) = o :=
  finProdFinEquiv.apply_symm_apply o

theorem xg (j : Fin (nc Φ)) (r : Fin 3) : s6 Φ (jB Φ j r) = j := by
  simp [jB, s6]

theorem xB (j : Fin (nc Φ)) (r : Fin 3) : wT Φ (jB Φ j r) = r := by
  simp [jB, wT]

theorem yF {o o' : Fin (nc Φ * 3)} : vk Φ o = vk Φ o' ↔ var Φ o = var Φ o' := by
  constructor
  · intro h; exact Fin.castLE_injective _ h
  · intro h; simp [vk, h]

theorem s7 (o : Fin (nc Φ * 3)) : o ∈ iz Φ (vk Φ o) := by simp [iz]

theorem DZ (o : Fin (nc Φ * 3)) :
    ¬ o < succ Φ o ↔ ∀ o', var Φ o' = var Φ o → o' ≤ o := by
  constructor
  · intro h o' ho'
    by_contra hc
    push Not at hc
    apply h
    have hn : (aft Φ (var Φ o) o).Nonempty := ⟨o', by simp [aft, hc, ho']⟩
    simp only [succ, pL, hn, dif_pos]
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hn)).2.1
  · intro h hlt
    have := h (succ Φ o) (DY Φ o)
    exact absurd hlt (not_lt.mpr this)

theorem F7 (o : Fin (nc Φ * 3)) :
    ¬ pred Φ o < o ↔ ∀ o', var Φ o' = var Φ o → o ≤ o' := by
  constructor
  · intro h o' ho'
    by_contra hc
    push Not at hc
    exact h (pred_lt Φ o ⟨o', hc, ho'⟩)
  · intro h hlt
    have := h (pred Φ o) (x9 Φ o)
    exact absurd hlt (not_lt.mpr this)

theorem D4 {v : Fin (kk Φ)} (h : (iz Φ v).Nonempty) :
    vk Φ ((iz Φ v).max' h) = v ∧ ¬ (iz Φ v).max' h < succ Φ ((iz Φ v).max' h) := by
  have hm := Finset.mem_filter.mp (Finset.max'_mem _ h)
  refine ⟨hm.2, (DZ Φ _).mpr fun o' ho' => ?_⟩
  apply Finset.le_max'
  simp only [iz, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hm.2]
  exact (yF Φ).mpr ho'

theorem IG {v : Fin (kk Φ)} (h : (iz Φ v).Nonempty) :
    vk Φ ((iz Φ v).min' h) = v ∧ ¬ pred Φ ((iz Φ v).min' h) < (iz Φ v).min' h := by
  have hm := Finset.mem_filter.mp (Finset.min'_mem _ h)
  refine ⟨hm.2, (F7 Φ _).mpr fun o' ho' => ?_⟩
  apply Finset.min'_le
  simp only [iz, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hm.2]
  exact (yF Φ).mpr ho'

theorem JL (o : Fin (nc Φ * 3)) (h : ¬ o < succ Φ o) :
    (iz Φ (vk Φ o)).max' ⟨o, s7 Φ o⟩ = o := by
  apply le_antisymm
  · apply Finset.max'_le
    intro o' ho'
    simp only [iz, Finset.mem_filter, Finset.mem_univ, true_and] at ho'
    exact (DZ Φ o).mp h o' ((yF Φ).mp ho')
  · exact Finset.le_max' _ _ (s7 Φ o)

theorem Dr (o : Fin (nc Φ * 3)) (h : ¬ pred Φ o < o) :
    (iz Φ (vk Φ o)).min' ⟨o, s7 Φ o⟩ = o := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (s7 Φ o)
  · apply Finset.le_min'
    intro o' ho'
    simp only [iz, Finset.mem_filter, Finset.mem_univ, true_and] at ho'
    exact (F7 Φ o).mp h o' ((yF Φ).mp ho')

theorem LD (x : Vx Φ × Bool) : win Φ (dK Φ x) = x := by
  rcases x with ⟨(v | v | ⟨j, l, r⟩), (_ | _)⟩
  ·
    simp only [dK]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := IG Φ h
      simp only [entry, gv, win, Fin.val_zero, lt_irrefl, dif_neg, not_false_eq_true, pN, h2,
        if_false, h1, uv]
    · simp [win, wv, h, uv]
  · simp [dK, win, wv, uv]
  · simp [dK, win, uv, wv]
  · simp [dK, win, uv, wv]
  · simp [dK, win, gv]
  · simp only [dK]
    split_ifs with h1 h2
    · simp only [win, gv]
      rw [dif_pos (by simp)]
      simp only [Prod.mk.injEq, Sum.inr.injEq, and_true, true_and]
      exact Fin.ext (by simp)
    · have hl : l = 5 := by omega
      subst hl
      have hp : pred Φ (succ Φ (jB Φ j r)) = jB Φ j r := pred_succ Φ _
      simp only [entry, gv, win, Fin.val_zero, lt_irrefl, dif_neg, not_false_eq_true, pN, hp, h2,
        if_true, exit, xg, xB]
    · have hl : l = 5 := by omega
      subst hl
      have hn : (iz Φ (vk Φ (jB Φ j r))).Nonempty := ⟨_, s7 Φ _⟩
      simp only [wv, win, hn, dif_pos, JL Φ _ h2, exit, xg, xB]
      rfl

theorem LG (x : Vx Φ × Bool) : dK Φ (win Φ x) = x := by
  rcases x with ⟨(v | v | ⟨j, l, r⟩), (_ | _)⟩
  · simp [win, dK, wv, uv]
  · simp [win, dK, wv, uv]
  ·
    simp only [win]
    split_ifs with h
    · obtain ⟨h1, h2⟩ := D4 Φ h
      have h5 : ¬ ((5 : Fin 6).val < 5) := by decide
      simp only [exit, gv, dK, dif_neg h5, pN, h2, if_false, h1, wv]
    · simp [dK, uv, h, wv]
  · simp [win, dK, uv, wv]
  · simp [win, dK, gv]
  · simp only [win]
    split_ifs with h1 h2
    · simp only [dK, gv]
      rw [dif_pos (show l.val - 1 < 5 by omega)]
      simp only [Prod.mk.injEq, Sum.inr.injEq, and_true, true_and]
      exact Fin.ext (by simp; omega)
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      have hs : succ Φ (pred Φ (jB Φ j r)) = jB Φ j r := succ_pred Φ _
      have h5 : ¬ ((5 : Fin 6).val < 5) := by decide
      simp only [exit, gv, dK, dif_neg h5, pN, hs, h2, if_true, entry, xg, xB]
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      have hn : (iz Φ (vk Φ (jB Φ j r))).Nonempty := ⟨_, s7 Φ _⟩
      simp only [uv, dK, hn, dif_pos, Dr Φ _ h2, entry, xg, xB]
      rfl

def jP : Equiv.Perm (Vx Φ × Bool) := ⟨dK Φ, win Φ, LD Φ, LG Φ⟩

end D

end dG

namespace dG

section Gen

variable {V : Type} (w : Equiv.Perm (V × Bool)) (paint : V × Bool → Bool)

def Nl (b : Bool) (i j : V) : Prop := ∃ p : V × Bool, p.1 = i ∧ (w p).1 = j ∧ paint p = b

def k5 (b : Bool) : SimpleGraph V where
  Adj i j := i ≠ j ∧ (Nl w paint b i j ∨ Nl w paint b j i)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def FH : Prop := ∃ paint : V × Bool → Bool,
  (∀ i, paint (i, false) ≠ paint (i, true)) ∧
  (∀ i, paint (w.symm (i, false)) ≠ paint (w.symm (i, true))) ∧
  ∀ b, (k5 w paint b).Preconnected

theorem IL {G : SimpleGraph V} {S : V → Prop} (hS : ∀ x y, S x → G.Adj x y → S y)
    {x y : V} (hx : S x) (h : G.Reachable x y) : S y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ hab ih => exact hS _ _ ih hab

end Gen

section Conv

variable (Φ : Inst) (paint : Vx Φ × Bool → Bool)
  (hout : ∀ i, paint (i, false) ≠ paint (i, true))
  (hin : ∀ i, paint ((jP Φ).symm (i, false)) ≠ paint ((jP Φ).symm (i, true)))

def ic (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) : Bool := paint (win Φ (gv Φ j l r, true))

def r3 (r : Fin 3) (m : ℕ) : Fin 3 := ⟨(r.val + m) % 3, Nat.mod_lt _ (by omega)⟩

include hout hin in

theorem D5 (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) : paint (gv Φ j l r, true) = ic Φ paint j l (r + 1) := by
  have h1 := hout (gv Φ j l r)
  have h2 := hin (gv Φ j l (r + 1))
  change paint (win Φ (gv Φ j l (r + 1), false)) ≠ paint (win Φ (gv Φ j l (r + 1), true)) at h2
  have hw : win Φ (gv Φ j l (r + 1), false) = (gv Φ j l r, false) := by simp [win, gv]
  rw [hw] at h2
  unfold ic
  cases h3 : paint (gv Φ j l r, false) <;> cases h4 : paint (gv Φ j l r, true) <;>
    cases h5 : paint (win Φ (gv Φ j l (r + 1), true)) <;> simp_all

include hout hin in

theorem rot (j : Fin (nc Φ)) : ∀ (m : ℕ) (hm : m < 6) (r : Fin 3),
    ic Φ paint j ⟨m, hm⟩ r = ic Φ paint j 0 (r3 r m) := by
  intro m
  induction m with
  | zero =>
    intro _ r
    have : r3 r 0 = r := Fin.ext (by simp [r3, Nat.mod_eq_of_lt r.2])
    rw [this]
    rfl
  | succ m ih =>
    intro hm r
    have hw : win Φ (gv Φ j ⟨m + 1, hm⟩ r, true) = (gv Φ j ⟨m, by omega⟩ r, true) := by
      simp [win, gv]
    have e1 : ic Φ paint j ⟨m + 1, hm⟩ r = paint (gv Φ j ⟨m, by omega⟩ r, true) := by
      unfold ic; rw [hw]
    rw [e1, D5 Φ paint hout hin, ih (by omega)]
    congr 1
    apply Fin.ext
    simp only [r3, Fin.val_add, Fin.val_one]
    omega

include hout hin in

theorem LI (j : Fin (nc Φ)) (r : Fin 3) : paint (gv Φ j 5 r, true) = ic Φ paint j 0 r := by
  rw [D5 Φ paint hout hin]
  have := rot Φ paint hout hin j 5 (by omega) (r + 1)
  rw [show (5 : Fin 6) = ⟨5, by omega⟩ from rfl, this]
  congr 1
  apply Fin.ext
  simp only [r3, Fin.val_add, Fin.val_one]
  omega

include hout hin in

theorem KV : ∀ (n : ℕ) (o : Fin (nc Φ * 3)), o.val = n →
    ic Φ paint (s6 Φ o) 0 (wT Φ o) = paint (uv Φ (vk Φ o), false) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o ho
    unfold ic
    have hw : win Φ (gv Φ (s6 Φ o) 0 (wT Φ o), true) =
        if pred Φ o < o then (exit Φ (pred Φ o), true) else (uv Φ (vk Φ o), false) := by
      simp [win, gv, pN]
    rw [hw]
    split_ifs with h
    · unfold exit
      rw [LI Φ paint hout hin, ih (pred Φ o).val (by omega) (pred Φ o) rfl]
      rw [(yF Φ).mpr (x9 Φ o)]
    · rfl

end Conv

end dG

namespace dG

section Om

variable (Φ : Inst) (paint : Vx Φ × Bool → Bool)
  (hout : ∀ i, paint (i, false) ≠ paint (i, true))
  (hin : ∀ i, paint ((jP Φ).symm (i, false)) ≠ paint ((jP Φ).symm (i, true)))

theorem y8 (j : Fin (nc Φ)) (r : Fin 3) :
    var Φ (jB Φ j r) = ![(Φ.clauses.get j).1, (Φ.clauses.get j).2.1, (Φ.clauses.get j).2.2] r := by
  simp [var, jB]

include hout hin in

theorem not_all_eq (hconn : ∀ b, (k5 (jP Φ) paint b).Preconnected) (j : Fin (nc Φ)) (β : Bool)
    (h0 : ic Φ paint j 0 0 = β) (h1 : ic Φ paint j 0 1 = β) (h2 : ic Φ paint j 0 2 = β) : False := by
  have hic : ∀ r : Fin 3, ic Φ paint j 0 r = β := by
    intro r; fin_cases r
    · exact h0
    · exact h1
    · exact h2
  have hrail : ∀ r : Fin 3, paint (gv Φ j 0 r, true) = β := by
    intro r; rw [D5 Φ paint hout hin]; exact hic _
  have htri : ∀ r : Fin 3, paint (gv Φ j 0 r, false) = !β := by
    intro r
    have := hout (gv Φ j 0 r)
    rw [hrail r] at this
    cases β <;> simp_all
  have hclosed : ∀ x y, (∃ r, x = gv Φ j 0 r) → (k5 (jP Φ) paint (!β)).Adj x y →
      ∃ r, y = gv Φ j 0 r := by
    rintro x y ⟨r, rfl⟩ ⟨_, ⟨p, hp1, hp2, hp3⟩ | ⟨p, hp1, hp2, hp3⟩⟩
    · rcases p with ⟨x', c⟩
      simp only at hp1
      subst hp1
      cases c
      · refine ⟨r + 1, ?_⟩
        rw [← hp2]
        simp [jP, dK, gv]
      · rw [hrail r] at hp3
        cases β <;> simp at hp3
    · obtain ⟨q, hq⟩ : ∃ q, (jP Φ) p = q := ⟨_, rfl⟩
      rcases q with ⟨x', c⟩
      rw [hq] at hp2
      simp only at hp2
      subst hp2
      have hp : p = win Φ (gv Φ j 0 r, c) := by
        rw [← hq]
        exact ((jP Φ).symm_apply_apply p).symm
      cases c
      · refine ⟨r - 1, ?_⟩
        rw [← hp1, hp]
        simp [win, gv]
      · rw [hp] at hp3
        have := hic r
        unfold ic at this
        rw [this] at hp3
        cases β <;> simp at hp3
  have hreach := hconn (!β) (gv Φ j 0 0) (uv Φ 0)
  obtain ⟨r, hr⟩ := IL hclosed ⟨0, rfl⟩ hreach
  simp [uv, gv] at hr

theorem IQ (j : Fin (nc Φ)) (r : Fin 3)
    (hc : ∀ (n : ℕ) (o : Fin (nc Φ * 3)), o.val = n →
      ic Φ paint (s6 Φ o) 0 (wT Φ o) = paint (uv Φ (vk Φ o), false)) :
    ic Φ paint j 0 r = paint (uv Φ (Fin.castLE (Nat.le_add_right _ 2) (var Φ (jB Φ j r))), false) := by
  have := hc _ (jB Φ j r) rfl
  rwa [xg, xB] at this

end Om

theorem IT (Φ : Inst) (h : FH (jP Φ)) : Φ.vV := by
  obtain ⟨paint, hout, hin, hconn⟩ := h
  have hc := KV Φ paint hout hin
  refine ⟨fun x => paint (uv Φ (Fin.castLE (Nat.le_add_right _ 2) x), false), fun c hc' => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hc'
  rintro ⟨e1, e2⟩
  have i0 := IQ Φ paint j 0 hc
  have i1 := IQ Φ paint j 1 hc
  have i2 := IQ Φ paint j 2 hc
  rw [y8] at i0 i1 i2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at i0 i1 i2
  exact not_all_eq Φ paint hout hin hconn j _ i0 (i1.trans e1.symm) (i2.trans (e1.trans e2).symm)

end dG

namespace dG

def KX (e : Fin 3 → Bool) (b : Bool) (x : Fin 6 × Fin 3) : Option (Fin 6 × Fin 3) :=
  if e (r3 x.2 (x.1.val + 1)) = b then
    (if h : x.1.val < 5 then some (⟨x.1.val + 1, by omega⟩, x.2) else none)
  else some (x.1, x.2 + 1)

def walk (e : Fin 3 → Bool) (b : Bool) : ℕ → Fin 6 × Fin 3 → List (Fin 6 × Fin 3)
  | 0, x => [x]
  | n + 1, x => x :: (match KX e b x with
    | none => []
    | some y => walk e b n y)

theorem O7 : ∀ e : Fin 3 → Bool, ∀ b : Bool, ∀ r : Fin 3, e r = b → ((5 : Fin 6), r) ∈ walk e b 18 (0, r) := by
  decide

theorem O8 : ∀ e : Fin 3 → Bool, ¬ (e 0 = e 1 ∧ e 1 = e 2) → ∀ b : Bool, ∀ x : Fin 6 × Fin 3,
    ∃ r : Fin 3, e r = b ∧ x ∈ walk e b 18 (0, r) := by
  decide

theorem EI {V : Type} {G : SimpleGraph V} (f : Fin 6 × Fin 3 → V) (e : Fin 3 → Bool) (b : Bool)
    (hadj : ∀ x y, KX e b x = some y → G.Adj (f x) (f y)) :
    ∀ (n : ℕ) (s x : Fin 6 × Fin 3), x ∈ walk e b n s → G.Reachable (f s) (f x) := by
  intro n
  induction n with
  | zero =>
    intro s x hx
    simp only [walk, List.mem_singleton] at hx
    subst hx
    exact SimpleGraph.Reachable.rfl
  | succ n ih =>
    intro s x hx
    simp only [walk, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact SimpleGraph.Reachable.rfl
    · cases hn : KX e b s with
      | none => rw [hn] at hx; simp at hx
      | some y =>
        rw [hn] at hx
        exact (hadj s y hn).reachable.trans (ih y x hx)

end dG

namespace dG

section O9

variable (Φ : Inst) (τ : Fin Φ.numVars → Bool)

def tk (v : Fin (kk Φ)) : Bool := if h : v.val < Φ.numVars then τ ⟨v.val, h⟩ else false

theorem Ka (o : Fin (nc Φ * 3)) : tk Φ τ (vk Φ o) = τ (var Φ o) := by
  simp [tk, vk]

def ge (j : Fin (nc Φ)) (s : Fin 3) : Bool := tk Φ τ (vk Φ (jB Φ j s))

def gG : Vx Φ × Bool → Bool
  | (Sum.inl v, c) => if c then !tk Φ τ v else tk Φ τ v
  | (Sum.inr (Sum.inl _), c) => !c
  | (Sum.inr (Sum.inr (j, l, r)), c) =>
      if c then ge Φ τ j (r3 r (l.val + 1)) else !ge Φ τ j (r3 r (l.val + 1))

theorem Nm (r : Fin 3) : r3 r 6 = r := Fin.ext (by simp [r3]; omega)

theorem wA (o : Fin (nc Φ * 3)) : gG Φ τ (exit Φ o, true) = tk Φ τ (vk Φ o) := by
  show ge Φ τ (s6 Φ o) (r3 (wT Φ o) ((5 : Fin 6).val + 1)) = _
  rw [show (5 : Fin 6).val + 1 = 6 from rfl, Nm]
  unfold ge
  rw [pN]

theorem Cr : ∀ r : Fin 3, r ≠ r + 1 := by decide

theorem Oo (i : Vx Φ) : gG Φ τ (i, false) ≠ gG Φ τ (i, true) := by
  rcases i with v | v | ⟨j, l, r⟩ <;> simp [gG]

theorem f_in (i : Vx Φ) :
    gG Φ τ ((jP Φ).symm (i, false)) ≠ gG Φ τ ((jP Φ).symm (i, true)) := by
  change gG Φ τ (win Φ (i, false)) ≠ gG Φ τ (win Φ (i, true))
  rcases i with v | v | ⟨j, l, r⟩
  · simp [win, wv, gG]
  · simp only [win]
    split_ifs with h
    · rw [wA, (D4 Φ h).1]
      simp [uv, gG]
    · simp [uv, gG]
  · have hr : r3 (r - 1) (l.val + 1) = r3 r l.val := Fin.ext (by
      simp only [r3, Fin.val_sub, Fin.val_one]
      omega)
    simp only [win]
    split_ifs with h1 h2
    · simp only [gv, gG, if_true, if_false, hr]
      rw [show (l.val - 1 + 1) = l.val by omega]
      simp
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      rw [wA, (yF Φ).mpr (x9 Φ _)]
      have hr0 : r3 (r - 1) ((0 : Fin 6).val + 1) = r := Fin.ext (by
        simp only [r3, Fin.val_sub, Fin.val_one, Fin.val_zero]
        omega)
      show (!ge Φ τ j (r3 (r - 1) ((0 : Fin 6).val + 1))) ≠ _
      rw [hr0]
      unfold ge
      simp
    · have hl : l = 0 := Fin.ext (by simp at h1; omega)
      subst hl
      have hr0 : r3 (r - 1) ((0 : Fin 6).val + 1) = r := Fin.ext (by
        simp only [r3, Fin.val_sub, Fin.val_one, Fin.val_zero]
        omega)
      show (!ge Φ τ j (r3 (r - 1) ((0 : Fin 6).val + 1))) ≠ tk Φ τ (vk Φ (jB Φ j r))
      rw [hr0]
      unfold ge
      simp

variable {Φ τ}

theorem AH (b : Bool) (p : Vx Φ × Bool) (hp : gG Φ τ p = b) (hne : p.1 ≠ (dK Φ p).1) :
    (k5 (jP Φ) (gG Φ τ) b).Adj p.1 (dK Φ p).1 :=
  ⟨hne, Or.inl ⟨p, rfl, rfl, hp⟩⟩

theorem Np (b : Bool) (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) (y : Fin 6 × Fin 3)
    (h : KX (ge Φ τ j) b (l, r) = some y) :
    (k5 (jP Φ) (gG Φ τ) b).Adj (gv Φ j l r) (gv Φ j y.1 y.2) := by
  unfold KX at h
  dsimp only at h
  by_cases h1 : ge Φ τ j (r3 r (l.val + 1)) = b
  · rw [if_pos h1] at h
    by_cases h2 : l.val < 5
    · rw [dif_pos h2] at h
      cases h
      have hne : (gv Φ j l r) ≠ (dK Φ (gv Φ j l r, true)).1 := by
        simp only [gv, dK, dif_pos h2, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and, and_true]
        intro he
        have := congrArg Fin.val he
        simp at this
      have := AH (τ := τ) b (gv Φ j l r, true) (by simp [gv, gG, h1]) hne
      simpa [gv, dK, h2] using this
    · rw [dif_neg h2] at h
      cases h
  · rw [if_neg h1] at h
    cases h
    have hne : (gv Φ j l r) ≠ (dK Φ (gv Φ j l r, false)).1 := by
      simp only [gv, dK, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
      exact Cr r
    have hp : gG Φ τ (gv Φ j l r, false) = b := by
      show (!ge Φ τ j (r3 r (l.val + 1))) = b
      cases hb : ge Φ τ j (r3 r (l.val + 1)) <;> cases b <;> simp_all
    have := AH (τ := τ) b (gv Φ j l r, false) hp hne
    simpa [gv, dK] using this

theorem Ds (b : Bool) : ∀ (n : ℕ) (o : Fin (nc Φ * 3)), o.val = n → tk Φ τ (vk Φ o) = b →
    (k5 (jP Φ) (gG Φ τ) b).Reachable (uv Φ (vk Φ o)) (entry Φ o) ∧
    (k5 (jP Φ) (gG Φ τ) b).Reachable (uv Φ (vk Φ o)) (exit Φ o) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro o ho hb
    have hent : (k5 (jP Φ) (gG Φ τ) b).Reachable (uv Φ (vk Φ o)) (entry Φ o) := by
      by_cases hf : pred Φ o < o
      · have hv : vk Φ (pred Φ o) = vk Φ o := (yF Φ).mpr (x9 Φ o)
        obtain ⟨-, h2⟩ := ih (pred Φ o).val (by omega) (pred Φ o) rfl (by rw [hv]; exact hb)
        rw [hv] at h2
        have hs : succ Φ (pred Φ o) = o := succ_pred Φ o
        have hw : (dK Φ (exit Φ (pred Φ o), true)).1 = entry Φ o := by
          simp [exit, gv, dK, pN, hs, hf, entry]
        have ha := AH (τ := τ) b (exit Φ (pred Φ o), true) (by rw [wA, hv]; exact hb)
          (by rw [hw]; simp [exit, entry, gv])
        rw [hw] at ha
        exact h2.trans ha.reachable
      · have hn : (iz Φ (vk Φ o)).Nonempty := ⟨o, s7 Φ o⟩
        have ha := AH (τ := τ) b (uv Φ (vk Φ o), false) (by simp [uv, gG, hb])
          (by simp [uv, dK, hn, entry, gv])
        have hw : (dK Φ (uv Φ (vk Φ o), false)).1 = entry Φ o := by
          simp only [uv, dK, hn, dif_pos, Dr Φ o hf]
        rw [hw] at ha
        exact ha.reachable
    refine ⟨hent, hent.trans ?_⟩
    have hj := O7 (ge Φ τ (s6 Φ o)) b (wT Φ o) (by unfold ge; rw [pN]; exact hb)
    have := EI (G := k5 (jP Φ) (gG Φ τ) b) (fun x => gv Φ (s6 Φ o) x.1 x.2)
      (ge Φ τ (s6 Φ o)) b (fun x y h => Np b (s6 Φ o) x.1 x.2 y h) 18 _ _ hj
    exact this

end O9

end dG

namespace dG

section OC

variable {Φ : Inst} {τ : Fin Φ.numVars → Bool}

theorem D6 (b : Bool) (v : Fin (kk Φ)) :
    (k5 (jP Φ) (gG Φ τ) b).Reachable (uv Φ v) (wv Φ v) := by
  by_cases ht : tk Φ τ v = b
  · by_cases hn : (iz Φ v).Nonempty
    · obtain ⟨hm1, hm2⟩ := D4 Φ hn
      obtain ⟨-, h2⟩ := Ds (τ := τ) b _ ((iz Φ v).max' hn) rfl (by rw [hm1]; exact ht)
      rw [hm1] at h2
      have hw : (dK Φ (exit Φ ((iz Φ v).max' hn), true)).1 = wv Φ v := by
        simp [exit, gv, dK, pN, hm2, hm1]
      have ha := AH (τ := τ) b (exit Φ ((iz Φ v).max' hn), true) (by rw [wA, hm1]; exact ht)
        (by rw [hw]; simp [exit, gv, wv])
      rw [hw] at ha
      exact h2.trans ha.reachable
    · have hw : (dK Φ (uv Φ v, false)).1 = wv Φ v := by simp [uv, dK, hn]
      have ha := AH (τ := τ) b (uv Φ v, false) (by simp [uv, gG, ht]) (by rw [hw]; simp [uv, wv])
      rw [hw] at ha
      exact ha.reachable
  · have hw : (dK Φ (uv Φ v, true)).1 = wv Φ v := rfl
    have hp : gG Φ τ (uv Φ v, true) = b := by
      show (!tk Φ τ v) = b
      cases hb : tk Φ τ v <;> cases b <;> simp_all
    have ha := AH (τ := τ) b (uv Φ v, true) hp (by rw [hw]; simp [uv, wv])
    rw [hw] at ha
    exact ha.reachable

theorem KY (b : Bool) (v : Fin (kk Φ)) :
    (k5 (jP Φ) (gG Φ τ) b).Reachable (uv Φ v) (uv Φ (v + 1)) := by
  cases b
  · have h1 := D6 (τ := τ) false (v + 1)
    have hw : (dK Φ (wv Φ (v + 1), true)).1 = uv Φ v := by simp [wv, dK, uv]
    have ha := AH (τ := τ) false (wv Φ (v + 1), true) (by simp [wv, gG]) (by rw [hw]; simp [wv, uv])
    rw [hw] at ha
    exact (h1.trans ha.reachable).symm
  · have h1 := D6 (τ := τ) true v
    have hw : (dK Φ (wv Φ v, false)).1 = uv Φ (v + 1) := rfl
    have ha := AH (τ := τ) true (wv Φ v, false) (by simp [wv, gG]) (by rw [hw]; simp [wv, uv])
    rw [hw] at ha
    exact h1.trans ha.reachable

theorem MO (b : Bool) : ∀ (n : ℕ) (hn : n < kk Φ),
    (k5 (jP Φ) (gG Φ τ) b).Reachable (uv Φ 0) (uv Φ ⟨n, hn⟩) := by
  intro n
  induction n with
  | zero => intro _; exact SimpleGraph.Reachable.rfl
  | succ n ih =>
    intro hn
    have h := (ih (by omega)).trans (KY (τ := τ) b ⟨n, by omega⟩)
    have he : (⟨n, by omega⟩ : Fin (kk Φ)) + 1 = ⟨n + 1, hn⟩ := by
      apply Fin.ext
      simp only [Fin.val_add, Fin.val_one]
      rw [Nat.mod_eq_of_lt hn]
    rwa [he] at h

end OC

theorem IU (Φ : Inst) (h : Φ.vV) : FH (jP Φ) := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨gG Φ τ, Oo Φ τ, f_in Φ τ, fun b => ?_⟩
  have hu : ∀ v : Fin (kk Φ), (k5 (jP Φ) (gG Φ τ) b).Reachable (uv Φ 0) (uv Φ v) :=
    fun v => MO b v.val v.2
  have hall : ∀ x, (k5 (jP Φ) (gG Φ τ) b).Reachable (uv Φ 0) x := by
    rintro (v | v | ⟨j, l, r⟩)
    · exact hu v
    · exact (hu v).trans (D6 b v)
    · have hnae : ¬ (ge Φ τ j 0 = ge Φ τ j 1 ∧ ge Φ τ j 1 = ge Φ τ j 2) := by
        have hc := hτ (Φ.clauses.get j) (List.get_mem _ j)
        unfold ge
        rw [Ka, Ka, Ka, y8, y8, y8]
        simpa using hc
      obtain ⟨r', hr', hw⟩ := O8 (ge Φ τ j) hnae b (l, r)
      have h1 := EI (G := k5 (jP Φ) (gG Φ τ) b) (fun x => gv Φ j x.1 x.2)
        (ge Φ τ j) b (fun x y h => Np b j x.1 x.2 y h) 18 _ _ hw
      have h2 := (Ds (τ := τ) b _ (jB Φ j r') rfl hr').1
      have he : entry Φ (jB Φ j r') = gv Φ j 0 r' := by simp [entry, xg, xB]
      rw [he] at h2
      exact (hu _).trans (h2.trans h1)
  intro x y
  exact (hall x).symm.trans (hall y)

end dG

namespace dG

section Conj

variable {V V' : Type} (e : V ≃ V')

def w9 (w : Equiv.Perm (V × Bool)) : Equiv.Perm (V' × Bool) :=
  ((e.prodCongr (Equiv.refl Bool)).symm.trans w).trans (e.prodCongr (Equiv.refl Bool))

theorem zF (w : Equiv.Perm (V × Bool)) (x : V' × Bool) :
    w9 e w x = ((e (w (e.symm x.1, x.2)).1), (w (e.symm x.1, x.2)).2) := rfl

theorem D7 (w : Equiv.Perm (V × Bool)) (x : V' × Bool) :
    (w9 e w).symm x = ((e (w.symm (e.symm x.1, x.2)).1), (w.symm (e.symm x.1, x.2)).2) := rfl

theorem F9 (w : Equiv.Perm (V × Bool)) (h : FH w) : FH (w9 e w) := by
  obtain ⟨paint, hout, hin, hconn⟩ := h
  refine ⟨fun p => paint (e.symm p.1, p.2), fun i => hout (e.symm i), fun i => ?_, fun b => ?_⟩
  · simp only [D7, Equiv.symm_apply_apply]
    exact hin (e.symm i)
  · have hmap : ∀ x y, (k5 w paint b).Adj x y →
        (k5 (w9 e w) (fun p => paint (e.symm p.1, p.2)) b).Adj (e x) (e y) := by
      rintro x y ⟨hxy, ⟨p, hp1, hp2, hp3⟩ | ⟨p, hp1, hp2, hp3⟩⟩
      · refine ⟨fun h => hxy (e.injective h), Or.inl ⟨(e p.1, p.2), by rw [hp1], ?_, ?_⟩⟩
        · simp [zF, hp2]
        · simpa using hp3
      · refine ⟨fun h => hxy (e.injective h), Or.inr ⟨(e p.1, p.2), by rw [hp1], ?_, ?_⟩⟩
        · simp [zF, hp2]
        · simpa using hp3
    let f : k5 w paint b →g k5 (w9 e w) (fun p => paint (e.symm p.1, p.2)) b :=
      ⟨e, fun h => hmap _ _ h⟩
    intro u v
    have := SimpleGraph.Reachable.map f (hconn b (e.symm u) (e.symm v))
    simpa [f] using this

theorem JM (w : Equiv.Perm (V × Bool)) : w9 e.symm (w9 e w) = w := by
  ext x <;> simp [zF]

theorem Bd (w : Equiv.Perm (V × Bool)) : FH (w9 e w) ↔ FH w :=
  ⟨fun h => by simpa [JM] using F9 e.symm _ h, F9 e w⟩

end Conj

section Num

variable (Φ : Inst)

abbrev NN : ℕ := kk Φ + (kk Φ + nc Φ * 18)

def nQ : Vx Φ ≃ Fin (NN Φ) :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv))).trans
    ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)

theorem Nq (v : Fin (kk Φ)) : (nQ Φ (uv Φ v)).val = v.val := by
  simp [nQ, uv]

theorem K3 (v : Fin (kk Φ)) : (nQ Φ (wv Φ v)).val = kk Φ + v.val := by
  simp [nQ, wv]

theorem K4 (j : Fin (nc Φ)) (l : Fin 6) (r : Fin 3) :
    (nQ Φ (gv Φ j l r)).val = kk Φ + (kk Φ + (r.val + 3 * l.val + 18 * j.val)) := by
  have h1 : ∀ x : Fin 6 × Fin 3, (finProdFinEquiv x).val = x.2.val + 3 * x.1.val :=
    fun x => finProdFinEquiv_apply_val x
  simp [nQ, gv, h1]

def CQ : Equiv.Perm (Fin (NN Φ) × Bool) := w9 (nQ Φ) (jP Φ)

theorem K5 (x : Vx Φ × Bool) : (dK Φ x).1 ≠ x.1 := by
  rcases x with ⟨(v | v | ⟨j, l, r⟩), (_ | _)⟩
  · simp only [dK]; split_ifs <;> simp [entry, gv, wv]
  · simp [dK, wv]
  · simp [dK, uv]
  · simp [dK, uv]
  · simp only [dK, gv, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and]
    intro h; exact Cr r h.symm
  · simp only [dK]
    split_ifs with h1 h2
    · simp only [gv, ne_eq, Sum.inr.injEq, Prod.mk.injEq, true_and, and_true]
      intro h; have := congrArg Fin.val h; simp at this
    · have hl : l = 5 := Fin.ext (by omega)
      subst hl
      simp [entry, gv]
    · simp [wv, gv]

end Num

end dG

namespace dG

theorem FU {n : ℕ} {w w' : AG n}
    (h : R.iJ w = R.iJ w') : w = w' := by
  ext1 x
  have h1 := oC w ((jI n).symm x) ((jI n).symm (w' x))
  have h2 := oC w' ((jI n).symm x) ((jI n).symm (w' x))
  rw [h, h2] at h1
  simp only [Equiv.apply_symm_apply] at h1
  exact of_decide_eq_true (h1.symm.trans (by simp))

theorem Kd (Φ : Inst) : R.Loopless (CQ Φ) := by
  intro p
  change (nQ Φ (dK Φ ((nQ Φ).symm p.1, p.2)).1) ≠ p.1
  intro h
  apply K5 Φ ((nQ Φ).symm p.1, p.2)
  apply (nQ Φ).injective
  rw [h]
  simp

theorem D8 (Φ : Inst) :
    R.tP (R.iJ (CQ Φ)) ↔ Φ.vV := by
  constructor
  · rintro ⟨n, -, w, -, he, hd⟩
    have hl := congrArg List.length he
    rw [mO, mO] at hl
    have hn : n = NN Φ := by
      have : 2 * n = 2 * NN Φ := Nat.mul_self_inj.mp hl
      omega
    subst hn
    have hw := FU he
    subst hw
    exact IT Φ ((Bd (nQ Φ) (jP Φ)).mp hd)
  · intro h
    exact ⟨NN Φ, by unfold NN kk; omega, CQ Φ, Kd Φ, rfl,
      (Bd (nQ Φ) (jP Φ)).mpr (IU Φ h)⟩

end dG

namespace dG

open Computability Turing

def kF (F : aV) : ℕ := 2 * F.numVars + 2 * F.clauses.length + 1 + 2

def NF (F : aV) : ℕ := kF F + (kF F + (F.numVars + 3 * F.clauses.length) * 18)

def I7 (k a : ℕ) : Bool := decide (2 * k ≤ a) && decide ((a - 2 * k) % 18 < 3)

def v7 (k a : ℕ) : ℕ := 3 * ((a - 2 * k) / 18) + (a - 2 * k) % 3

def zY (F : aV) (v o : ℕ) : Bool := (List.range o).all (fun p => !decide (lA F p = v))

def z4 (F : aV) (v o s : ℕ) : Bool :=
  (List.range s).all (fun p => !(decide (o < p) && decide (lA F p = v)))

def Mh (F : aV) (a Q : ℕ) : Bool :=
  (decide (Q % 2 = 1) && I7 (kF F) (Q / 2) && decide (lA F (v7 (kF F) (Q / 2)) = a) &&
      zY F a (v7 (kF F) (Q / 2))) ||
    (decide (Q % 2 = 0) && decide (Q / 2 = kF F + a) && zY F a (nO F))

def bX (F : aV) (o Q : ℕ) : Bool :=
  (decide (Q % 2 = 1) && I7 (kF F) (Q / 2) && decide (o < v7 (kF F) (Q / 2)) &&
      decide (lA F (v7 (kF F) (Q / 2)) = lA F o) && z4 F (lA F o) o (v7 (kF F) (Q / 2))) ||
    (decide (Q % 2 = 0) && decide (Q / 2 = kF F + lA F o) && z4 F (lA F o) o (nO F))

def mD (F : aV) (P Q : ℕ) : Bool :=
  if decide (P / 2 < kF F) then
    (if decide (P % 2 = 1) then decide (Q / 2 = kF F + P / 2) && decide (Q % 2 = 1)
     else Mh F (P / 2) Q)
  else if decide (P / 2 < 2 * kF F) then
    (if decide (P % 2 = 0) then decide (Q / 2 = (P / 2 - kF F + 1) % kF F) && decide (Q % 2 = 0)
     else decide (Q / 2 = (P / 2 - kF F + kF F - 1) % kF F) && decide (Q % 2 = 1))
  else
    (if decide (P % 2 = 0) then
      decide (Q / 2 = 2 * kF F + 18 * ((P / 2 - 2 * kF F) / 18) + 3 * ((P / 2 - 2 * kF F) % 18 / 3) +
        ((P / 2 - 2 * kF F) % 3 + 1) % 3) && decide (Q % 2 = 0)
     else if decide ((P / 2 - 2 * kF F) % 18 / 3 < 5) then decide (Q / 2 = P / 2 + 3) && decide (Q % 2 = 1)
     else bX F (3 * ((P / 2 - 2 * kF F) / 18) + (P / 2 - 2 * kF F) % 3) Q)

def I8 (F : aV) : List Bool :=
  (List.range (2 * NF F * (2 * NF F))).map (fun i => mD F (i / (2 * NF F)) (i % (2 * NF F)))

section M

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {F : α → aV}
  (hF : aD ea b9 F)

include hF

theorem EK : aD ea aF (fun x => kF (F x)) :=
  (jC (jC (jC (qmul (bF 2) (KR hF)) (qmul (bF 2) (Me hF))) (bF 1)) (bF 2)).of_eq
    fun _ => rfl

theorem Nr : aD ea aF (fun x => NF (F x)) :=
  (jC (EK hF) (jC (EK hF) (qmul (jC (KR hF) (qmul (bF 3) (Me hF))) (bF 18)))).of_eq
    fun _ => rfl

theorem Nt {a : α → ℕ} (ha : aD ea aF a) :
    aD ea encodeBool (fun x => I7 (kF (F x)) (a x)) :=
  ((qle (qmul (bF 2) (EK hF)) ha).and
    (Iw (jU (Cj ha (qmul (bF 2) (EK hF))) (bF 18)) (bF 3))).of_eq fun _ => rfl

theorem Mj {a : α → ℕ} (ha : aD ea aF a) :
    aD ea aF (fun x => v7 (kF (F x)) (a x)) :=
  (jC (qmul (bF 3) (k4 (Cj ha (qmul (bF 2) (EK hF))) (bF 18)))
    (jU (Cj ha (qmul (bF 2) (EK hF))) (bF 3))).of_eq fun _ => rfl

theorem Ja {v o : α → ℕ} (hv : aD ea aF v)
    (ho : aD ea aF o) :
    aD ea encodeBool (fun x => zY (F x) (v x) (o x)) := by
  have hF1 : aD (E1 ea) b9 (fun p : α × ℕ => F p.1) := jA.comp hF
  have hv1 : aD (E1 ea) aF (fun p : α × ℕ => v p.1) := jA.comp hv
  exact (ho.forall_lt (jV (EH hF1 oL) hv1).not).of_eq fun _ => rfl

theorem Jb {v o s : α → ℕ} (hv : aD ea aF v)
    (ho : aD ea aF o) (hs : aD ea aF s) :
    aD ea encodeBool (fun x => z4 (F x) (v x) (o x) (s x)) := by
  have hF1 : aD (E1 ea) b9 (fun p : α × ℕ => F p.1) := jA.comp hF
  have hv1 : aD (E1 ea) aF (fun p : α × ℕ => v p.1) := jA.comp hv
  have ho1 : aD (E1 ea) aF (fun p : α × ℕ => o p.1) := jA.comp ho
  exact (hs.forall_lt ((Iw ho1 oL).and (jV (EH hF1 oL) hv1)).not).of_eq fun _ => rfl

theorem OD {a Q : α → ℕ} (ha : aD ea aF a)
    (hQ : aD ea aF Q) :
    aD ea encodeBool (fun x => Mh (F x) (a x) (Q x)) := by
  have hq2 := k4 hQ (bF 2)
  have hoc := Mj hF hq2
  exact (((((jV (jU hQ (bF 2)) (bF 1)).and (Nt hF hq2)).and (jV (EH hF hoc) ha)).and
    (Ja hF ha hoc)).or
    (((jV (jU hQ (bF 2)) (bF 0)).and (jV hq2 (jC (EK hF) ha))).and
      (Ja hF ha (Oy hF)))).of_eq fun _ => rfl

theorem Pd {o Q : α → ℕ} (ho : aD ea aF o)
    (hQ : aD ea aF Q) :
    aD ea encodeBool (fun x => bX (F x) (o x) (Q x)) := by
  have hq2 := k4 hQ (bF 2)
  have hoc := Mj hF hq2
  have hvo := EH hF ho
  exact ((((((jV (jU hQ (bF 2)) (bF 1)).and (Nt hF hq2)).and (Iw ho hoc)).and
    (jV (EH hF hoc) hvo)).and (Jb hF hvo ho hoc)).or
    (((jV (jU hQ (bF 2)) (bF 0)).and (jV hq2 (jC (EK hF) hvo))).and
      (Jb hF hvo ho (Oy hF)))).of_eq fun _ => rfl

theorem Oq {P Q : α → ℕ} (hP : aD ea aF P)
    (hQ : aD ea aF Q) :
    aD ea encodeBool (fun x => mD (F x) (P x) (Q x)) := by
  have hk := EK hF
  have ha := k4 hP (bF 2)
  have hq2 := k4 hQ (bF 2)
  have hc := jU hP (bF 2)
  have hd := jU hQ (bF 2)
  have hg := Cj ha (qmul (bF 2) hk)
  refine ((Iw ha hk).ite ((jV hc (bF 1)).ite ((jV hq2 (jC hk ha)).and (jV hd (bF 1)))
      (OD hF ha hQ))
    ((Iw ha (qmul (bF 2) hk)).ite
      ((jV hc (bF 0)).ite ((jV hq2 (jU (jC (Cj ha hk) (bF 1)) hk)).and (jV hd (bF 0)))
        ((jV hq2 (jU (Cj (jC (Cj ha hk) hk) (bF 1)) hk)).and (jV hd (bF 1))))
      ((jV hc (bF 0)).ite
        ((jV hq2 (jC (jC (jC (qmul (bF 2) hk) (qmul (bF 18) (k4 hg (bF 18))))
          (qmul (bF 3) (k4 (jU hg (bF 18)) (bF 3))))
          (jU (jC (jU hg (bF 3)) (bF 1)) (bF 3)))).and (jV hd (bF 0)))
        ((Iw (k4 (jU hg (bF 18)) (bF 3)) (bF 5)).ite
          ((jV hq2 (jC ha (bF 3))).and (jV hd (bF 1)))
          (Pd hF (jC (qmul (bF 3) (k4 hg (bF 18))) (jU hg (bF 3))) hQ))))).of_eq ?_
  intro x
  rfl

end M

theorem Ot : aD b9 (id : List Bool → List Bool) I8 := by
  have hF : aD b9 b9 (fun F : aV => F) :=
    dO _
  have hF1 : aD (E1 b9) b9 (fun p : aV × ℕ => p.1) :=
    jA
  have hN1 := qmul (bF 2) (Nr hF1)
  have hi : aD (E1 b9) aF (fun p : aV × ℕ => p.2) := oL
  exact ((qmul (qmul (bF 2) (Nr hF)) (qmul (bF 2) (Nr hF))).y4
    (Oq hF1 (k4 hi hN1) (jU hi hN1))).of_eq fun _ => rfl

end dG

namespace dG

open Computability

section C

variable (F : aV)

theorem EO : kk (cV (bY F)) = kF F := rfl

theorem Ml : nc (cV (bY F)) = F.numVars + 3 * F.clauses.length := IE _

theorem Ou : NN (cV (bY F)) = NF F := by
  unfold NN NF
  rw [EO, Ml]

def k6 (y : Vx (cV (bY F))) (c : Bool) : ℕ := 2 * (nQ (cV (bY F)) y).val + c.toNat

theorem EU (o : Fin (nc (cV (bY F)) * 3)) :
    (nQ (cV (bY F)) (entry (cV (bY F)) o)).val = 2 * kF F + 18 * (o.val / 3) + o.val % 3 := by
  have h1 : (s6 (cV (bY F)) o).val = o.val / 3 := by simp [s6]
  have h2 : (wT (cV (bY F)) o).val = o.val % 3 := by simp [wT]
  unfold entry
  rw [K4, h1, h2, EO]
  simp
  ring

theorem Gb (o : Fin (nc (cV (bY F)) * 3)) :
    I7 (kF F) (nQ (cV (bY F)) (entry (cV (bY F)) o)).val = true ∧
      v7 (kF F) (nQ (cV (bY F)) (entry (cV (bY F)) o)).val = o.val := by
  rw [EU]
  unfold I7 v7
  constructor
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · omega

theorem uZ {a : ℕ} (ha : a < NF F) (he : I7 (kF F) a = true) :
    ∃ o : Fin (nc (cV (bY F)) * 3), o.val = v7 (kF F) a ∧
      (nQ (cV (bY F)) (entry (cV (bY F)) o)).val = a := by
  unfold I7 at he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  have hN : NF F = kF F + (kF F + (F.numVars + 3 * F.clauses.length) * 18) := rfl
  have hlt : v7 (kF F) a < nc (cV (bY F)) * 3 := by
    rw [Ml]
    unfold v7
    omega
  refine ⟨⟨v7 (kF F) a, hlt⟩, rfl, ?_⟩
  rw [EU]
  unfold v7
  simp only
  omega

theorem EW (v : Fin (kk (cV (bY F)))) (c : Bool) : k6 F (uv _ v) c = 2 * v.val + c.toNat := by
  simp [k6, Nq]

theorem EY (v : Fin (kk (cV (bY F)))) (c : Bool) :
    k6 F (wv _ v) c = 2 * (kF F + v.val) + c.toNat := by
  simp [k6, K3, EO]

theorem EZ (v : Fin (kk (cV (bY F)))) :
    ((v + 1 : Fin (kk (cV (bY F))))).val = (v.val + 1) % kF F := by
  rw [Fin.val_add]
  rfl

theorem MQ {P Q : ℕ} (h1 : P / 2 < kF F) (h2 : P % 2 = 1) :
    mD F P Q = (decide (Q / 2 = kF F + P / 2) && decide (Q % 2 = 1)) := by
  unfold mD
  rw [if_pos (decide_eq_true h1), if_pos (decide_eq_true h2)]

theorem MU {P Q : ℕ} (h1 : P / 2 < kF F) (h2 : P % 2 = 0) : mD F P Q = Mh F (P / 2) Q := by
  unfold mD
  rw [if_pos (decide_eq_true h1), if_neg (by simp [h2])]

theorem MW {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : P / 2 < 2 * kF F) (h3 : P % 2 = 0) :
    mD F P Q = (decide (Q / 2 = (P / 2 - kF F + 1) % kF F) && decide (Q % 2 = 0)) := by
  unfold mD
  rw [if_neg (by simp [h1]), if_pos (decide_eq_true h2), if_pos (decide_eq_true h3)]

theorem MY {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : P / 2 < 2 * kF F) (h3 : P % 2 = 1) :
    mD F P Q = (decide (Q / 2 = (P / 2 - kF F + kF F - 1) % kF F) && decide (Q % 2 = 1)) := by
  unfold mD
  rw [if_neg (by simp [h1]), if_pos (decide_eq_true h2), if_neg (by simp [h3])]

theorem Nu (v : Fin (kk (cV (bY F)))) (Q : ℕ) :
    mD F (k6 F (uv _ v) true) Q =
      decide (k6 F (dK _ (uv _ v, true)).1 (dK _ (uv _ v, true)).2 = Q) := by
  have hv : v.val < kF F := v.2
  have hw : dK _ (uv _ v, true) = (wv (cV (bY F)) v, true) := rfl
  rw [hw, EW, EY]
  generalize hP : 2 * v.val + true.toNat = P
  have e1 : P / 2 = v.val := by subst hP; simp only [Bool.toNat_true]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [Bool.toNat_true]; omega
  rw [MQ F (by rw [e1]; exact hv) e2, e1]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.toNat_true]
  omega

theorem E0 (v : Fin (kk (cV (bY F)))) :
    ((v - 1 : Fin (kk (cV (bY F))))).val = (kF F - 1 + v.val) % kF F := by
  rw [Fin.sub_def]
  show (kk (cV (bY F)) - (1 : Fin (kk (cV (bY F)))).val + v.val) % kk (cV (bY F)) = _
  rw [Fin.val_one]
  rfl

theorem Nv (v : Fin (kk (cV (bY F)))) (Q : ℕ) :
    mD F (k6 F (wv _ v) false) Q =
      decide (k6 F (dK _ (wv _ v, false)).1 (dK _ (wv _ v, false)).2 = Q) := by
  have hv : v.val < kF F := v.2
  have hw : dK _ (wv _ v, false) = (uv (cV (bY F)) (v + 1), false) := rfl
  rw [hw, EW, EY, EZ]
  generalize hP : 2 * (kF F + v.val) + false.toNat = P
  have e1 : P / 2 = kF F + v.val := by subst hP; simp only [Bool.toNat_false]; omega
  have e2 : P % 2 = 0 := by subst hP; simp only [Bool.toNat_false]; omega
  rw [MW F (by rw [e1]; omega) (by rw [e1]; omega) e2, e1,
    show kF F + v.val - kF F + 1 = v.val + 1 by omega]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.toNat_false]
  omega

theorem Nw (v : Fin (kk (cV (bY F)))) (Q : ℕ) :
    mD F (k6 F (wv _ v) true) Q =
      decide (k6 F (dK _ (wv _ v, true)).1 (dK _ (wv _ v, true)).2 = Q) := by
  have hv : v.val < kF F := v.2
  have hw : dK _ (wv _ v, true) = (uv (cV (bY F)) (v - 1), true) := rfl
  rw [hw, EW, EY, E0]
  generalize hP : 2 * (kF F + v.val) + true.toNat = P
  have e1 : P / 2 = kF F + v.val := by subst hP; simp only [Bool.toNat_true]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [Bool.toNat_true]; omega
  rw [MY F (by rw [e1]; omega) (by rw [e1]; omega) e2, e1,
    show kF F + v.val - kF F + kF F - 1 = kF F - 1 + v.val by omega]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.toNat_true]
  omega

theorem Cu (j : Fin (nc (cV (bY F)))) (l : Fin 6) (r : Fin 3) (c : Bool) :
    k6 F (gv _ j l r) c = 2 * (2 * kF F + 18 * j.val + 3 * l.val + r.val) + c.toNat := by
  simp only [k6, K4, EO]
  ring

theorem MZ {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : ¬ P / 2 < 2 * kF F) (h3 : P % 2 = 0) :
    mD F P Q = (decide (Q / 2 = 2 * kF F + 18 * ((P / 2 - 2 * kF F) / 18) +
      3 * ((P / 2 - 2 * kF F) % 18 / 3) + ((P / 2 - 2 * kF F) % 3 + 1) % 3) && decide (Q % 2 = 0)) := by
  unfold mD
  rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_pos (decide_eq_true h3)]

theorem M4 {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : ¬ P / 2 < 2 * kF F) (h3 : P % 2 = 1)
    (h4 : (P / 2 - 2 * kF F) % 18 / 3 < 5) :
    mD F P Q = (decide (Q / 2 = P / 2 + 3) && decide (Q % 2 = 1)) := by
  unfold mD
  rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_neg (by simp [h3]), if_pos (decide_eq_true h4)]

theorem M5 {P Q : ℕ} (h1 : ¬ P / 2 < kF F) (h2 : ¬ P / 2 < 2 * kF F) (h3 : P % 2 = 1)
    (h4 : ¬ (P / 2 - 2 * kF F) % 18 / 3 < 5) :
    mD F P Q = bX F (3 * ((P / 2 - 2 * kF F) / 18) + (P / 2 - 2 * kF F) % 3) Q := by
  unfold mD
  rw [if_neg (by simp [h1]), if_neg (by simp [h2]), if_neg (by simp [h3]), if_neg (by simp [h4])]

theorem Ny (j : Fin (nc (cV (bY F)))) (l : Fin 6) (r : Fin 3) (Q : ℕ) :
    mD F (k6 F (gv _ j l r) false) Q =
      decide (k6 F (dK _ (gv _ j l r, false)).1 (dK _ (gv _ j l r, false)).2 = Q) := by
  have hw : dK _ (gv _ j l r, false) = (gv (cV (bY F)) j l (r + 1), false) := rfl
  rw [hw, Cu, Cu]
  have hr1 : (r + 1 : Fin 3).val = (r.val + 1) % 3 := by rw [Fin.val_add]; rfl
  rw [hr1]
  have hl := l.2
  have hr := r.2
  generalize hP : 2 * (2 * kF F + 18 * j.val + 3 * l.val + r.val) + false.toNat = P
  have e1 : P / 2 = 2 * kF F + 18 * j.val + 3 * l.val + r.val := by
    subst hP; simp only [Bool.toNat_false]; omega
  have e2 : P % 2 = 0 := by subst hP; simp only [Bool.toNat_false]; omega
  rw [MZ F (by rw [e1]; omega) (by rw [e1]; omega) e2, e1]
  have f1 : (2 * kF F + 18 * j.val + 3 * l.val + r.val - 2 * kF F) / 18 = j.val := by omega
  have f2 : (2 * kF F + 18 * j.val + 3 * l.val + r.val - 2 * kF F) % 18 / 3 = l.val := by omega
  have f3 : (2 * kF F + 18 * j.val + 3 * l.val + r.val - 2 * kF F) % 3 = r.val := by omega
  rw [f1, f2, f3]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.toNat_false]
  omega

theorem Nz (j : Fin (nc (cV (bY F)))) (l : Fin 6) (r : Fin 3) (hl5 : l.val < 5) (Q : ℕ) :
    mD F (k6 F (gv _ j l r) true) Q =
      decide (k6 F (dK _ (gv _ j l r, true)).1 (dK _ (gv _ j l r, true)).2 = Q) := by
  have hw : dK _ (gv _ j l r, true) = (gv (cV (bY F)) j ⟨l.val + 1, by omega⟩ r, true) := by
    simp [dK, gv, hl5]
  rw [hw, Cu, Cu]
  have hr := r.2
  generalize hP : 2 * (2 * kF F + 18 * j.val + 3 * l.val + r.val) + true.toNat = P
  have e1 : P / 2 = 2 * kF F + 18 * j.val + 3 * l.val + r.val := by
    subst hP; simp only [Bool.toNat_true]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [Bool.toNat_true]; omega
  have f2 : (P / 2 - 2 * kF F) % 18 / 3 < 5 := by rw [e1]; omega
  rw [M4 F (by rw [e1]; omega) (by rw [e1]; omega) e2 f2, e1]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.toNat_true]
  omega

theorem wB (v o : ℕ) : zY F v o = true ↔ ∀ p < o, lA F p ≠ v := by
  simp [zY]

theorem yI (o : Fin (nc (cV (bY F)) * 3)) : (vk (cV (bY F)) o).val = lA F o.val := by
  rw [← Fz F o.val o.2]
  rfl

theorem zG (v : Fin (kk (cV (bY F)))) :
    (iz (cV (bY F)) v).Nonempty ↔ ∃ p < nO F, lA F p = v.val := by
  constructor
  · rintro ⟨o, ho⟩
    simp only [iz, Finset.mem_filter, Finset.mem_univ, true_and] at ho
    refine ⟨o.val, by rw [CJ]; exact o.2, ?_⟩
    rw [← yI, ho]
  · rintro ⟨p, hp, hv⟩
    rw [CJ] at hp
    refine ⟨⟨p, hp⟩, ?_⟩
    simp only [iz, Finset.mem_filter, Finset.mem_univ, true_and]
    apply Fin.ext
    rw [yI]
    exact hv

theorem Je (v : Fin (kk (cV (bY F)))) (h : (iz (cV (bY F)) v).Nonempty)
    (o : Fin (nc (cV (bY F)) * 3)) :
    (iz (cV (bY F)) v).min' h = o ↔ (lA F o.val = v.val ∧ ∀ p < o.val, lA F p ≠ v.val) := by
  constructor
  · rintro rfl
    obtain ⟨h1, -⟩ := IG (cV (bY F)) h
    refine ⟨by rw [← yI, h1], fun p hp hpv => ?_⟩
    have hp' : p < nc (cV (bY F)) * 3 := lt_trans hp ((iz (cV (bY F)) v).min' h).2
    have hmem : (⟨p, hp'⟩ : Fin _) ∈ iz (cV (bY F)) v := by
      simp only [iz, Finset.mem_filter, Finset.mem_univ, true_and]
      apply Fin.ext
      rw [yI]
      exact hpv
    have := Finset.min'_le _ _ hmem
    exact absurd hp (not_lt.mpr this)
  · rintro ⟨h1, h2⟩
    have hmem : o ∈ iz (cV (bY F)) v := by
      simp only [iz, Finset.mem_filter, Finset.mem_univ, true_and]
      apply Fin.ext
      rw [yI]
      exact h1
    apply le_antisymm (Finset.min'_le _ _ hmem)
    by_contra hc
    push Not at hc
    have hm := (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    exact h2 _ hc (by rw [← yI, hm])

theorem NA (v : Fin (kk (cV (bY F)))) (Q : ℕ) (hQ : Q < 2 * NF F) :
    mD F (k6 F (uv _ v) false) Q =
      decide (k6 F (dK _ (uv _ v, false)).1 (dK _ (uv _ v, false)).2 = Q) := by
  have hv : v.val < kF F := v.2
  rw [EW]
  generalize hP : 2 * v.val + false.toNat = P
  have e1 : P / 2 = v.val := by subst hP; simp only [Bool.toNat_false]; omega
  have e2 : P % 2 = 0 := by subst hP; simp only [Bool.toNat_false]; omega
  rw [MU F (by rw [e1]; exact hv) e2, e1]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  unfold Mh
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : (iz (cV (bY F)) v).Nonempty
  · have hw : dK _ (uv _ v, false) = (entry (cV (bY F)) ((iz _ v).min' h), true) := by
      simp [dK, uv, h]
    rw [hw]
    simp only [k6, Bool.toNat_true]
    obtain ⟨hmv, hmb⟩ := (Je F v h ((iz (cV (bY F)) v).min' h)).mp rfl
    constructor
    · rintro (⟨⟨⟨hq1, hent⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · obtain ⟨o, ho1, ho2⟩ := uZ F (by omega) hent
        have hom : (iz (cV (bY F)) v).min' h = o :=
          (Je F v h o).mpr ⟨by rw [ho1]; exact hvar, by rw [ho1]; exact (wB F _ _).mp hnb⟩
        rw [hom, ho2]
        omega
      · obtain ⟨p, hp, hpv⟩ := (zG F v).mp h
        exact absurd hpv ((wB F _ _).mp hnb p hp)
    · intro hQe
      left
      obtain ⟨hE, hO⟩ := Gb F ((iz (cV (bY F)) v).min' h)
      have hq2 : Q / 2 = (nQ (cV (bY F)) (entry (cV (bY F)) ((iz _ v).min' h))).val := by omega
      refine ⟨⟨⟨by omega, by rw [hq2]; exact hE⟩, by rw [hq2, hO]; exact hmv⟩, ?_⟩
      rw [hq2, hO]
      exact (wB F _ _).mpr hmb
  · have hw : dK _ (uv _ v, false) = (wv (cV (bY F)) v, false) := by simp [dK, uv, h]
    rw [hw, EY]
    simp only [Bool.toNat_false]
    constructor
    · rintro (⟨⟨⟨hq1, hent⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · exfalso
        obtain ⟨o, ho1, ho2⟩ := uZ F (by omega) hent
        apply h
        exact (zG F v).mpr ⟨o.val, by rw [CJ]; exact o.2, by rw [ho1]; exact hvar⟩
      · omega
    · intro hQe
      right
      exact ⟨⟨by omega, by omega⟩,
        (wB F _ _).mpr fun p hp hpv => h ((zG F v).mpr ⟨p, hp, hpv⟩)⟩

theorem wC (v o s : ℕ) : z4 F v o s = true ↔ ∀ p < s, o < p → lA F p ≠ v := by
  simp only [z4, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  constructor
  · intro h p hp hop hv
    rcases h p hp with h1 | h1
    · exact h1 hop
    · exact h1 hv
  · intro h p hp
    by_cases hop : o < p
    · exact Or.inr (h p hp hop)
    · exact Or.inl hop

theorem r5 (o p : Fin (nc (cV (bY F)) * 3)) :
    var (cV (bY F)) p = var (cV (bY F)) o ↔ lA F p.val = lA F o.val := by
  rw [← Fz F p.val p.2, ← Fz F o.val o.2, Fin.val_inj]

theorem K6 (j : Fin (nc (cV (bY F)))) (r : Fin 3) :
    (jB (cV (bY F)) j r).val = 3 * j.val + r.val := by
  simp [jB, finProdFinEquiv_apply_val]
  ring

theorem ND (j : Fin (nc (cV (bY F)))) (r : Fin 3) (Q : ℕ) (hQ : Q < 2 * NF F) :
    mD F (k6 F (gv _ j 5 r) true) Q =
      decide (k6 F (dK _ (gv _ j 5 r, true)).1 (dK _ (gv _ j 5 r, true)).2 = Q) := by
  have hr := r.2
  rw [Cu]
  generalize hP : 2 * (2 * kF F + 18 * j.val + 3 * (5 : Fin 6).val + r.val) + true.toNat = P
  have h5 : (5 : Fin 6).val = 5 := rfl
  have e1 : P / 2 = 2 * kF F + 18 * j.val + 15 + r.val := by
    subst hP; simp only [Bool.toNat_true, h5]; omega
  have e2 : P % 2 = 1 := by subst hP; simp only [Bool.toNat_true]; omega
  have f4 : ¬ (P / 2 - 2 * kF F) % 18 / 3 < 5 := by rw [e1]; omega
  rw [M5 F (by rw [e1]; omega) (by rw [e1]; omega) e2 f4, e1]
  have f5 : 3 * ((2 * kF F + 18 * j.val + 15 + r.val - 2 * kF F) / 18) +
      (2 * kF F + 18 * j.val + 15 + r.val - 2 * kF F) % 3 = (jB (cV (bY F)) j r).val := by
    rw [K6]; omega
  rw [f5]
  set o := jB (cV (bY F)) j r with ho
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  unfold bX
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have hwo : (dK _ (gv _ j 5 r, true)) = if o < succ (cV (bY F)) o then
      (entry (cV (bY F)) (succ (cV (bY F)) o), true) else (wv (cV (bY F)) (vk (cV (bY F)) o), false) := by
    simp [dK, gv, ho]
  rw [hwo]
  by_cases hs : o < succ (cV (bY F)) o
  · rw [if_pos hs]
    simp only [k6, Bool.toNat_true]
    have hsv : lA F (succ (cV (bY F)) o).val = lA F o.val :=
      (r5 F o _).mp (DY _ o)
    have hsc := (F6 (cV (bY F)) o (succ (cV (bY F)) o)).mp rfl
    have hbtw : ∀ p < (succ (cV (bY F)) o).val, o.val < p → lA F p ≠ lA F o.val := by
      intro p hp hop hpv
      rcases hsc.2 with ⟨-, hno⟩ | ⟨hle, -⟩
      · have hp' : p < nc (cV (bY F)) * 3 := lt_trans hp (succ (cV (bY F)) o).2
        exact hno ⟨p, hp'⟩ hop hp ((r5 F o ⟨p, hp'⟩).mpr hpv)
      · exact absurd hs (not_lt.mpr hle)
    constructor
    · rintro (⟨⟨⟨⟨hq1, hent⟩, hlt⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · obtain ⟨o', ho1, ho2⟩ := uZ F (by omega) hent
        have hso : succ (cV (bY F)) o = o' := by
          rw [F6]
          refine ⟨(r5 F o o').mpr (by rw [ho1]; exact hvar), Or.inl ⟨by
            rw [Fin.lt_def, ho1]; exact hlt, fun p hp1 hp2 hpv => ?_⟩⟩
          rw [Fin.lt_def] at hp1 hp2
          rw [ho1] at hp2
          exact (wC F _ _ _).mp hnb p.val hp2 hp1 ((r5 F o p).mp hpv)
        rw [hso, ho2]
        omega
      · exact absurd hsv ((wC F _ _ _).mp hnb _ (by rw [CJ]; exact (succ _ o).2) hs)
    · intro hQe
      left
      obtain ⟨hE, hO⟩ := Gb F (succ (cV (bY F)) o)
      have hq2 : Q / 2 = (nQ (cV (bY F)) (entry (cV (bY F)) (succ (cV (bY F)) o))).val := by omega
      refine ⟨⟨⟨⟨by omega, by rw [hq2]; exact hE⟩, by rw [hq2, hO]; exact hs⟩, by rw [hq2, hO]; exact hsv⟩, ?_⟩
      rw [hq2, hO]
      exact (wC F _ _ _).mpr hbtw
  · rw [if_neg hs]
    simp only [k6, Bool.toNat_false, K3, EO, yI]
    have hlast := (DZ (cV (bY F)) o).mp hs
    have hnone : ∀ p < nO F, o.val < p → lA F p ≠ lA F o.val := by
      intro p hp hop hpv
      rw [CJ] at hp
      have := hlast ⟨p, hp⟩ ((r5 F o ⟨p, hp⟩).mpr hpv)
      exact absurd hop (not_lt.mpr this)
    constructor
    · rintro (⟨⟨⟨⟨hq1, hent⟩, hlt⟩, hvar⟩, hnb⟩ | ⟨⟨hq0, hqa⟩, hnb⟩)
      · exfalso
        obtain ⟨o', ho1, ho2⟩ := uZ F (by omega) hent
        exact hnone o'.val (by rw [CJ]; exact o'.2) (by rw [ho1]; exact hlt) (by rw [ho1]; exact hvar)
      · omega
    · intro hQe
      right
      exact ⟨⟨by omega, by omega⟩, (wC F _ _ _).mpr hnone⟩

theorem K8 (n : ℕ) (p : Fin n × Bool) : ((jI n).symm p).val = p.1.val * 2 + p.2.toNat := rfl

theorem LJ (y : Vx (cV (bY F))) (c : Bool) (Q : ℕ) (hQ : Q < 2 * NF F) :
    mD F (k6 F y c) Q = decide (k6 F (dK _ (y, c)).1 (dK _ (y, c)).2 = Q) := by
  rcases y with v | v | ⟨j, l, r⟩
  · cases c
    · exact NA F v Q hQ
    · exact Nu F v Q
  · cases c
    · exact Nv F v Q
    · exact Nw F v Q
  · cases c
    · exact Ny F j l r Q
    · by_cases hl : l.val < 5
      · exact Nz F j l r hl Q
      · have h5 : l = 5 := Fin.ext (by have := l.2; simp; omega)
        subst h5
        exact ND F j r Q hQ

theorem M6 : I8 F = R.iJ (CQ (cV (bY F))) := by
  have hN := Ou F
  apply Cz (n := 2 * NF F)
  · simp [I8]
  · rw [mO, hN]
  intro P Q hP hQ
  have hlt : P * (2 * NF F) + Q < 2 * NF F * (2 * NF F) := by nlinarith
  rw [show I8 F = (List.range (2 * NF F * (2 * NF F))).map
      (fun i => mD F (i / (2 * NF F)) (i % (2 * NF F))) from rfl,
    List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range, (dm hQ).1, (dm hQ).2]
  have hP' : P < 2 * NN (cV (bY F)) := by rw [hN]; exact hP
  have hQ' : Q < 2 * NN (cV (bY F)) := by rw [hN]; exact hQ
  have e := oC (CQ (cV (bY F))) ⟨P, hP'⟩ ⟨Q, hQ'⟩
  rw [show P * (2 * NF F) + Q = (⟨P, hP'⟩ : Fin (2 * NN (cV (bY F)))).val * (2 * NN (cV (bY F))) +
    (⟨Q, hQ'⟩ : Fin (2 * NN (cV (bY F)))).val by simp [hN], e]
  set z := jI (NN (cV (bY F))) ⟨P, hP'⟩ with hz
  set y := (nQ (cV (bY F))).symm z.1 with hy
  have hPy : P = k6 F y z.2 := by
    have h1 : (CH (NN (cV (bY F))) ⟨P, hP'⟩) = _ := rfl
    have hv := CH (NN (cV (bY F))) ⟨P, hP'⟩
    simp only [k6, hy, Equiv.apply_symm_apply]
    rw [← hz] at hv
    simp only at hv
    omega
  rw [hPy, LJ F y z.2 Q hQ]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff]
  have hw : CQ (cV (bY F)) z = (nQ (cV (bY F)) (dK _ (y, z.2)).1, (dK _ (y, z.2)).2) := rfl
  rw [hw]
  have hQv := CH (NN (cV (bY F))) ⟨Q, hQ'⟩
  simp only at hQv
  constructor
  · intro h
    rw [← (jI (NN (cV (bY F)))).apply_symm_apply (nQ (cV (bY F)) (dK _ (y, z.2)).1,
      (dK _ (y, z.2)).2)]
    congr 1
    apply Fin.ext
    rw [K8]
    simp only [k6] at h
    simp only
    omega
  · intro h
    have := congrArg (fun t => ((jI (NN (cV (bY F)))).symm t).val) h
    simp only [Equiv.symm_apply_apply, K8] at this
    simp only [k6]
    omega

end C

end dG

namespace dG

open Computability Turing

theorem NG : d7 b9 (id : List Bool → List Bool) pG
    {x | R.tP x} :=
  ⟨I8, Ot, fun F => by
    rw [qJ, Lz, ← MJ, ← D8, ← M6]
    rfl⟩

theorem h2 : R.H2 := Cm NG

end dG

end OT

section Pe

open Computability

section LL

section

open Finset Function Relation

namespace Digraph

section qg

variable {V : Type*}

def reverse (D : Digraph V) : Digraph V where Adj u v := D.Adj v u

@[simp] theorem reverse_reverse (D : Digraph V) : D.reverse.reverse = D := rfl

end qg

end Digraph

namespace SimpleGraph

section Cv

variable {V : Type*}

end Cv

end SimpleGraph

namespace Digraph

section pO

variable {V : Type*}

end pO

end Digraph

namespace Digraph

section oM

variable {V : Type*}

end oM

section nW

variable {V : Type*}

end nW

end Digraph

namespace SimpleGraph

section Jg

variable {V : Type*} [Fintype V]

end Jg

end SimpleGraph

namespace Digraph

section Morphisms

variable {V W : Type*}

end Morphisms

end Digraph

end

end LL

section LO

section

open Function

namespace Digraph

section pQ

variable {V W : Type*}

end pQ

end Digraph

namespace Digraph

section qM

abbrev qQ : Type := Σ n : ℕ, Digraph (Fin n)

noncomputable def iE (I : qQ) : List Bool :=
  let _ := Classical.decRel I.2.Adj
  (List.finRange I.1).flatMap fun i ↦ (List.finRange I.1).map fun j ↦ decide (I.2.Adj i j)

@[simp] lemma nY (I : qQ) :
    (iE I).length = I.1 * I.1 := by
  simp [iE, List.length_flatMap, List.sum_replicate]

lemma qA (I : qQ) (i j : Fin I.1) :
    i.1 * I.1 + j.1 < (iE I).length := by
  rw [nY]
  exact (Nat.add_lt_add_left j.2 (i.1 * I.1)).trans_le
    ((Nat.succ_mul i.1 I.1).symm ▸ Nat.mul_le_mul_right I.1 i.2)

theorem yJ (I : qQ) (i j : Fin I.1) :
    (iE I)[i.1 * I.1 + j.1]'(qA I i j) =
      let _ := Classical.decRel I.2.Adj
      decide (I.2.Adj i j) := by
  let d := Classical.decRel I.2.Adj
  let f : Fin I.1 → List Bool := fun a ↦
    (List.finRange I.1).map fun b ↦ @decide (I.2.Adj a b) (d a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.1]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]
          exact (Nat.add_lt_add_left j.2 (k * I.1)).trans_le
            ((Nat.succ_mul k I.1).symm ▸ Nat.mul_le_mul_right I.1 hk)) =
        (f (L[k]'hk))[j.1]'(by rw [hlen]; exact j.2) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.2)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen, Nat.add_one_mul]; omega)]
        have hsub : (k + 1) * I.1 + j.1 - (f a).length = k * I.1 + j.1 := by
          rw [hlen, Nat.add_one_mul]
          omega
        simp only [hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk)
  have h := haux (List.finRange I.1) i.1 (by simp)
  simpa [iE, f, List.getElem_map, List.getElem_finRange] using h

theorem z5 (I : qQ) (i j : Fin I.1) :
    (iE I).getD (i.1 * I.1 + j.1) false =
      let _ := Classical.decRel I.2.Adj
      decide (I.2.Adj i j) := by
  have hlt : i.1 * I.1 + j.1 < (iE I).length := qA I i j
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    yJ]

theorem m8 (I : qQ) (i j : Fin I.1) :
    (iE I).getD (i.1 * I.1 + j.1) false = true ↔ I.2.Adj i j := by
  rw [z5]
  let _ := Classical.decRel I.2.Adj
  exact decide_eq_true_iff

end qM

end Digraph

end

end LO

open Finset

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

open Finset Function Relation

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

variable {V W : Type*}

section Kh

section

namespace Digraph

section Hamiltonian

variable {V : Type*}

end Hamiltonian

end Digraph

namespace Computability

section jt

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

end jt

end Computability

end

end Kh

namespace zW

open Turing Computability

section Restrict

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

end Restrict

end zW

namespace dG

open Computability Turing

section Iq

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

theorem GO {f : α → List Bool} {g : α → ℕ} (hf : aD ea id f)
    (hg : aD ea aF g) :
    aD ea encodeBool (fun x => (f x).getD (g x) false) :=
  (hf.prodMk hg).comp kW

theorem LQ {f : α → List Bool} (hf : aD ea id f) :
    aD ea aF (fun x => (f x).length) :=
  hf.comp (e5 (id : List Bool → List Bool))

end Iq

theorem Dt {s : ℕ} : ∀ {B : ℕ}, s ≤ B →
    ((List.range B).filter (fun i => decide (i < s))).length = s
  | 0, h => by simp; omega
  | B + 1, h => by
    rw [List.range_succ, List.filter_append, List.length_append]
    rcases Nat.lt_or_ge B s with hB | hB
    · have hs : s = B + 1 := by omega
      subst hs
      rw [List.filter_eq_self.mpr (fun a ha => by simp at ha; simp; omega)]
      simp
    · rw [Dt hB]
      simp; omega

section KD

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}

end KD

end dG

namespace dG

open Computability Turing

end dG

namespace dG

def vm (S : List Bool) : ℕ :=
  ((List.range S.length).filter (fun i => (List.range (i + 1)).all (fun j => S.getD j false))).length

def vX (S : List Bool) (p : ℕ) : Bool := S.getD (vm S + 1 + p) false

def vW (S : List Bool) (q : ℕ) : Bool := S.getD (2 * vm S + 1 + q) false

def vn (S : List Bool) : ℕ := Nat.sqrt (vm S)

def vA (S : List Bool) (n i j : ℕ) : Bool := vX S (i * n + j)

def vP (S : List Bool) (n r u : ℕ) : Bool := vW S (r * n + u)

def deg (S : List Bool) (n i : ℕ) : ℕ := ((List.range n).filter (fun j => vA S n i j)).length

def LV (S : List Bool) (n r : ℕ) : ℕ := ((List.range n).filter (fun u => vP S n r u)).length

def LW (S : List Bool) (n u : ℕ) : ℕ := ((List.range n).filter (fun r => vP S n r u)).length

def cyc (m i j : ℕ) : Bool := decide ((i + 1) % m = j) || decide ((j + 1) % m = i)

def GZ (S : List Bool) (n : ℕ) : Bool :=
  (List.range n).all (fun i => (List.range n).all (fun j => vA S n i j == vA S n j i))

def E3 (S : List Bool) (n : ℕ) : Bool := (List.range n).all (fun i => !(vA S n i i))

def G7 (S : List Bool) (n : ℕ) : Bool := (List.range n).all (fun i => decide (deg S n i = 3))

def G8 (S : List Bool) (n : ℕ) : Bool := (List.range n).all (fun r => decide (LV S n r = 1))

def H7 (S : List Bool) (n : ℕ) : Bool := (List.range n).all (fun u => decide (LW S n u = 1))

def Jh (S : List Bool) (n a b : ℕ) : Bool :=
  !(vP S n (a / n) (a % n) && vP S n (b / n) (b % n) && decide (a / n / (n / 2) = b / n / (n / 2))) ||
    (vA S n (a % n) (b % n) == cyc (n / 2) (a / n % (n / 2)) (b / n % (n / 2)))

def Ie (S : List Bool) (n : ℕ) : Bool :=
  (List.range (n * n)).all (fun a => (List.range (n * n)).all (fun b => Jh S n a b))

def JO (S : List Bool) : Bool :=
  decide (vn S * vn S = vm S) && decide (vn S % 2 = 0) && decide (6 ≤ vn S) &&
    GZ S (vn S) && E3 S (vn S) && G7 S (vn S) && G8 S (vn S) && H7 S (vn S) &&
    Ie S (vn S)

end dG

namespace dG

open Computability Turing

section L

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {S : α → List Bool} {n : α → ℕ}

theorem Mr (hS : aD ea id S) : aD ea aF (fun x => vm (S x)) := by
  have hS1 : aD (E1 ea) id (fun p : α × ℕ => S p.1) := jA.comp hS
  have hS2 : aD (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := jA.comp hS1
  have hin := (jC (oL (ea := ea)) (bF 1)).forall_lt (GO hS2 oL)
  exact ((LQ hS).oG hin).of_eq fun _ => rfl

theorem Ph (hS : aD ea id S) {p : α → ℕ} (hp : aD ea aF p) :
    aD ea encodeBool (fun x => vX (S x) (p x)) :=
  (GO hS (jC (jC (Mr hS) (bF 1)) hp)).of_eq fun _ => rfl

theorem Pk (hS : aD ea id S) {q : α → ℕ} (hq : aD ea aF q) :
    aD ea encodeBool (fun x => vW (S x) (q x)) :=
  (GO hS (jC (jC (qmul (bF 2) (Mr hS)) (bF 1)) hq)).of_eq fun _ => rfl

theorem Pq (hS : aD ea id S) : aD ea aF (fun x => vn (S x)) :=
  ((Mr hS).comp nI).of_eq fun _ => rfl

theorem La (hS : aD ea id S) (hn : aD ea aF n) {i j : α → ℕ}
    (hi : aD ea aF i) (hj : aD ea aF j) :
    aD ea encodeBool (fun x => vA (S x) (n x) (i x) (j x)) :=
  (Ph hS (jC (qmul hi hn) hj)).of_eq fun _ => rfl

theorem Mt (hS : aD ea id S) (hn : aD ea aF n) {i j : α → ℕ}
    (hi : aD ea aF i) (hj : aD ea aF j) :
    aD ea encodeBool (fun x => vP (S x) (n x) (i x) (j x)) :=
  (Pk hS (jC (qmul hi hn) hj)).of_eq fun _ => rfl

theorem OE {m i j : α → ℕ} (hm : aD ea aF m)
    (hi : aD ea aF i) (hj : aD ea aF j) :
    aD ea encodeBool (fun x => cyc (m x) (i x) (j x)) :=
  ((jV (jU (jC hi (bF 1)) hm) hj).or (jV (jU (jC hj (bF 1)) hm) hi)).of_eq fun _ => rfl

section Lift

variable (hS : aD ea id S) (hn : aD ea aF n)

include hS hn

theorem OH : aD ea encodeBool (fun x => GZ (S x) (n x)) := by
  have hS1 : aD (E1 ea) id (fun p : α × ℕ => S p.1) := jA.comp hS
  have hn1 : aD (E1 ea) aF (fun p : α × ℕ => n p.1) := jA.comp hn
  have hS2 : aD (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := jA.comp hS1
  have hn2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => n p.1.1) := jA.comp hn1
  have hi2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.1.2) := jA.comp oL
  have hj2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.2) := oL
  exact (hn.forall_lt (hn1.forall_lt ((La hS2 hn2 hi2 hj2).Ip (La hS2 hn2 hj2 hi2)))).of_eq
    fun _ => rfl

theorem Ov : aD ea encodeBool (fun x => E3 (S x) (n x)) := by
  have hS1 : aD (E1 ea) id (fun p : α × ℕ => S p.1) := jA.comp hS
  have hn1 : aD (E1 ea) aF (fun p : α × ℕ => n p.1) := jA.comp hn
  exact (hn.forall_lt (La hS1 hn1 oL oL).not).of_eq fun _ => rfl

theorem OI : aD ea encodeBool (fun x => G7 (S x) (n x)) := by
  have hS1 : aD (E1 ea) id (fun p : α × ℕ => S p.1) := jA.comp hS
  have hn1 : aD (E1 ea) aF (fun p : α × ℕ => n p.1) := jA.comp hn
  have hS2 : aD (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := jA.comp hS1
  have hn2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => n p.1.1) := jA.comp hn1
  have hi2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.1.2) := jA.comp oL
  have hj2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.2) := oL
  have hd : aD (E1 ea) aF (fun p : α × ℕ => deg (S p.1) (n p.1) p.2) :=
    (hn1.oG (La hS2 hn2 hi2 hj2)).of_eq fun _ => rfl
  exact (hn.forall_lt (jV hd (bF 3))).of_eq fun _ => rfl

theorem OJ : aD ea encodeBool (fun x => G8 (S x) (n x)) := by
  have hS1 : aD (E1 ea) id (fun p : α × ℕ => S p.1) := jA.comp hS
  have hn1 : aD (E1 ea) aF (fun p : α × ℕ => n p.1) := jA.comp hn
  have hS2 : aD (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := jA.comp hS1
  have hn2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => n p.1.1) := jA.comp hn1
  have hi2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.1.2) := jA.comp oL
  have hj2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.2) := oL
  have hd : aD (E1 ea) aF (fun p : α × ℕ => LV (S p.1) (n p.1) p.2) :=
    (hn1.oG (Mt hS2 hn2 hi2 hj2)).of_eq fun _ => rfl
  exact (hn.forall_lt (jV hd (bF 1))).of_eq fun _ => rfl

theorem OL : aD ea encodeBool (fun x => H7 (S x) (n x)) := by
  have hS1 : aD (E1 ea) id (fun p : α × ℕ => S p.1) := jA.comp hS
  have hn1 : aD (E1 ea) aF (fun p : α × ℕ => n p.1) := jA.comp hn
  have hS2 : aD (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := jA.comp hS1
  have hn2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => n p.1.1) := jA.comp hn1
  have hi2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.1.2) := jA.comp oL
  have hj2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.2) := oL
  have hd : aD (E1 ea) aF (fun p : α × ℕ => LW (S p.1) (n p.1) p.2) :=
    (hn1.oG (Mt hS2 hn2 hj2 hi2)).of_eq fun _ => rfl
  exact (hn.forall_lt (jV hd (bF 1))).of_eq fun _ => rfl

theorem NR : aD ea encodeBool (fun x => Ie (S x) (n x)) := by
  have hS1 : aD (E1 ea) id (fun p : α × ℕ => S p.1) := jA.comp hS
  have hn1 : aD (E1 ea) aF (fun p : α × ℕ => n p.1) := jA.comp hn
  have hS2 : aD (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => S p.1.1) := jA.comp hS1
  have hn2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => n p.1.1) := jA.comp hn1
  have ha : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.1.2) := jA.comp oL
  have hb : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.2) := oL
  have hm : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => n p.1.1 / 2) :=
    k4 hn2 (bF 2)
  have hP := (((Mt hS2 hn2 (k4 ha hn2) (jU ha hn2)).and (Mt hS2 hn2 (k4 hb hn2) (jU hb hn2))).and
    (jV (k4 (k4 ha hn2) hm) (k4 (k4 hb hn2) hm))).not.or
    ((La hS2 hn2 (jU ha hn2) (jU hb hn2)).Ip
      (OE hm (jU (k4 ha hn2) hm) (jU (k4 hb hn2) hm)))
  exact ((qmul hn hn).forall_lt ((qmul hn1 hn1).forall_lt hP)).of_eq fun _ => rfl

end Lift

end L

theorem OO : aD (id : List Bool → List Bool) encodeBool JO := by
  have hS : aD (id : List Bool → List Bool) id (fun S : List Bool => S) :=
    dO _
  have hn := Pq hS
  exact ((((((((((jV (qmul hn hn) (Mr hS)).and (jV (jU hn (bF 2)) (bF 0))).and
    (qle (bF 6) hn)).and (OH hS hn)).and (Ov hS hn)).and (OI hS hn)).and (OJ hS hn)).and
    (OL hS hn)).and (NR hS hn))).of_eq fun _ => rfl

end dG

namespace dG

open OMA.S_mo_156324

theorem Lb (N : ℕ) (Q : ℕ → Bool) :
    ((List.range N).filter Q).length = ((Finset.range N).filter (fun k => Q k = true)).card := by
  simp only [Finset.card, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe,
    Multiset.coe_card, Bool.decide_eq_true]

theorem xG (N : ℕ) (Q : ℕ → Bool) :
    ((List.range N).filter Q).length = (Finset.univ.filter (fun k : Fin N => Q k.val = true)).card := by
  rw [Lb]
  apply Finset.card_bij' (fun k hk => (⟨k, by simp at hk; exact hk.1⟩ : Fin N)) (fun v _ => v.val)
  case hi =>
    intro a ha
    have h2 := (Finset.mem_filter.mp ha).2
    simp [h2]
  case hj =>
    intro v hv
    have h2 := (Finset.mem_filter.mp hv).2
    simp [h2]
  case left_inv => intro a ha; rfl
  case right_inv => intro v hv; rfl

theorem u6 {N : ℕ} {Q : ℕ → Bool} (h : ((List.range N).filter Q).length = 1) :
    ∃ u, u < N ∧ Q u = true ∧ ∀ u', u' < N → Q u' = true → u' = u := by
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp h
  have hmem : u ∈ (List.range N).filter Q := by rw [hu]; simp
  rw [List.mem_filter, List.mem_range] at hmem
  refine ⟨u, hmem.1, hmem.2, fun u' hu' hq => ?_⟩
  have : u' ∈ (List.range N).filter Q := List.mem_filter.mpr ⟨List.mem_range.mpr hu', hq⟩
  rw [hu] at this
  simpa using this

theorem n9 {l₁ l₂ : List Bool} {i : ℕ} (h : i < l₁.length) :
    (l₁ ++ l₂).getD i false = l₁.getD i false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]

theorem v8 {l₁ l₂ : List Bool} {i : ℕ} (h : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i false = l₂.getD (i - l₁.length) false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

def frame (x : List Bool) : List Bool := List.replicate x.length true ++ [false] ++ x

theorem Bh (x w : List Bool) : encodePair (x, w) = frame x ++ w := rfl

section Fr

variable (x w : List Bool)

theorem NU : (frame x ++ w).length = 2 * x.length + 1 + w.length := by
  simp only [frame, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

theorem NV {i : ℕ} (h : i < x.length) : (frame x ++ w).getD i false = true := by
  simp only [frame]
  rw [n9 (by simp; omega), n9 (by simp; omega), n9 (by simp; omega)]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate_of_lt h]
  rfl

theorem fr_zero : (frame x ++ w).getD x.length false = false := by
  simp only [frame]
  rw [n9 (by simp), n9 (by simp), v8 (by simp)]
  simp

theorem OP {j : ℕ} (h : j < x.length) : (frame x ++ w).getD (x.length + 1 + j) false = x.getD j false := by
  simp only [frame]
  rw [n9 (by simp; omega), v8 (by simp)]
  simp

theorem OQ (q : ℕ) : (frame x ++ w).getD (2 * x.length + 1 + q) false = w.getD q false := by
  simp only [frame]
  rw [v8 (by simp; omega)]
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  congr 1
  omega

theorem AO : vm (frame x ++ w) = x.length := by
  unfold vm
  have hp : ∀ i ∈ List.range (frame x ++ w).length,
      ((List.range (i + 1)).all (fun j => (frame x ++ w).getD j false)) = decide (i < x.length) := by
    intro i _
    by_cases hi : i < x.length
    · simp only [hi, decide_true, List.all_eq_true, List.mem_range]
      intro j hj
      exact NV x w (by omega)
    · simp only [hi, decide_false]
      rw [Bool.eq_false_iff]
      intro hall
      simp only [List.all_eq_true, List.mem_range] at hall
      have := hall x.length (by omega)
      rw [fr_zero] at this
      exact Bool.false_ne_true this
  rw [List.filter_congr hp]
  exact Dt (by rw [NU]; omega)

theorem Jj {p : ℕ} (h : p < x.length) : vX (frame x ++ w) p = x.getD p false := by
  unfold vX; rw [AO]; exact OP x w h

theorem LX (q : ℕ) : vW (frame x ++ w) q = w.getD q false := by
  unfold vW; rw [AO]; exact OQ x w q

end Fr

theorem z6 {n : ℕ} (G : SimpleGraph (Fin n)) :
    encodeGraph G = Digraph.iE ⟨n, ⟨G.Adj⟩⟩ := rfl

theorem oD {n : ℕ} (G : SimpleGraph (Fin n)) : (encodeGraph G).length = n * n := by
  rw [z6, Digraph.nY]

theorem s8 {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    (encodeGraph G).getD (i.val * n + j.val) false = true ↔ G.Adj i j := by
  rw [z6]
  exact Digraph.m8 ⟨n, ⟨G.Adj⟩⟩ i j

theorem JQ {m : ℕ} (hm : 3 ≤ m) (i j : Fin m) :
    cyc m i.val j.val = true ↔ (SimpleGraph.cycleGraph m).Adj i j := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [SimpleGraph.cycleGraph_adj, sub_eq_iff_eq_add, sub_eq_iff_eq_add]
  simp only [cyc, Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff, Fin.val_add, Fin.val_one]
  rw [Nat.add_comm 1 j.val, Nat.add_comm 1 i.val]
  constructor
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h.symm
  · rintro (h | h)
    · exact Or.inr h.symm
    · exact Or.inl h.symm

end dG

namespace dG

open OMA.S_mo_156324

theorem zH {n m : ℕ} (hm : 3 ≤ m) (G : SimpleGraph (Fin n))
    (hcub : ∀ v, (G.neighborSet v).ncard = 3) (e : Fin 2 × Fin m ≃ Fin n)
    (he : ∀ b i j, G.Adj (e (b, i)) (e (b, j)) ↔ (SimpleGraph.cycleGraph m).Adj i j) : G.Connected := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hhalf : ∀ (b : Fin 2) (i j : Fin (k + 2)), G.Reachable (e (b, i)) (e (b, j)) := by
    intro b i j
    let f : SimpleGraph.cycleGraph (k + 2) →g G := ⟨fun l => e (b, l), fun h => (he b _ _).mpr h⟩
    exact SimpleGraph.Reachable.map f (SimpleGraph.cycleGraph_preconnected i j)
  have hcross : ∃ j : Fin (k + 2), G.Adj (e (0, 0)) (e (1, j)) := by
    by_contra hno
    have hsub : G.neighborSet (e (0, 0)) ⊆ {e (0, 0 - 1), e (0, 0 + 1)} := by
      intro y hy
      rw [SimpleGraph.mem_neighborSet] at hy
      obtain ⟨⟨b, j⟩, rfl⟩ := e.surjective y
      have hb : b = 0 := by
        by_contra hb1
        have hb' : b = 1 := by
          rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with h | h
          · exact absurd h hb1
          · exact h
        subst hb'
        exact hno ⟨j, hy⟩
      subst hb
      have hj : j ∈ (SimpleGraph.cycleGraph (k + 2)).neighborSet 0 := (he 0 0 j).mp hy
      rw [SimpleGraph.cycleGraph_neighborSet] at hj
      rcases hj with h | h
      · rw [h]; exact Or.inl rfl
      · rw [Set.mem_singleton_iff.mp h]; exact Or.inr rfl
    have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [hcub] at h1
    have h2 := Set.ncard_insert_le (e (0, 0 - 1)) {e (0, 0 + 1)}
    rw [Set.ncard_singleton] at h2
    omega
  obtain ⟨j0, hj0⟩ := hcross
  have hroot : ∀ y, G.Reachable (e (0, 0)) y := by
    intro y
    obtain ⟨⟨b, i⟩, rfl⟩ := e.surjective y
    rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with h | h
    · subst h; exact hhalf 0 0 i
    · subst h; exact hj0.reachable.trans (hhalf 1 j0 i)
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (hroot u).symm.trans (hroot v), ⟨e (0, 0)⟩⟩

theorem Lc {x w : List Bool} (h : JO (encodePair (x, w)) = true) : Recognition x := by
  rw [Bh] at h
  have hvm : vm (frame x ++ w) = x.length := AO x w
  simp only [JO, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hsq, hev⟩, h6⟩, hsym⟩, hdiag⟩, hdeg⟩, hrow⟩, hcol⟩, hcyc⟩ := h
  generalize hn : vn (frame x ++ w) = n at hsq hev h6 hsym hdiag hdeg hrow hcol hcyc
  have hxl : x.length = n * n := by rw [← hvm, hsq]
  have hA : ∀ i j, i < n → j < n → vA (frame x ++ w) n i j = x.getD (i * n + j) false := by
    intro i j hi hj
    unfold vA
    exact Jj x w (by rw [hxl]; nlinarith)
  simp only [GZ, E3, G7, G8, H7, Ie, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.not_eq_true', decide_eq_true_eq] at hsym hdiag hdeg hrow hcol hcyc
  set S := frame x ++ w with hS
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => vA S n i.val j.val = true
      symm := ⟨fun i j h => by rw [hsym j.val j.2 i.val i.2]; exact h⟩
      loopless := ⟨fun i h => by rw [hdiag i.val i.2] at h; exact Bool.false_ne_true h⟩ }
  have hGadj : ∀ i j : Fin n, G.Adj i j ↔ vA S n i.val j.val = true := fun _ _ => Iff.rfl
  have henc : encodeGraph G = x := by
    apply Cz (oD G) hxl
    intro i j hi hj
    rw [← hA i j hi hj]
    exact Bool.eq_iff_iff.mpr ((s8 G ⟨i, hi⟩ ⟨j, hj⟩).trans (hGadj _ _))
  have hcub : ∀ v : Fin n, (G.neighborSet v).ncard = 3 := by
    intro v
    have h1 : G.neighborSet v = ↑(Finset.univ.filter (fun j : Fin n => vA S n v.val j.val = true)) := by
      ext j
      simp only [SimpleGraph.mem_neighborSet, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      exact hGadj v j
    rw [h1, Set.ncard_coe_finset]
    exact (xG n (fun j => vA S n v.val j)).symm.trans (hdeg v.val v.2)
  have hrow' : ∀ r : Fin n, ∃ u, u < n ∧ vP S n r.val u = true ∧
      ∀ u', u' < n → vP S n r.val u' = true → u' = u := fun r => u6 (hrow r.val r.2)
  have hcol' : ∀ u : Fin n, ∃ r, r < n ∧ vP S n r u.val = true ∧
      ∀ r', r' < n → vP S n r' u.val = true → r' = r := fun u => u6 (hcol u.val u.2)
  choose σv hσlt hσP hσu using hrow'
  let σ : Fin n → Fin n := fun r => ⟨σv r, hσlt r⟩
  have hσinj : Function.Injective σ := by
    intro r r' hrr
    have h1 : σv r = σv r' := congrArg Fin.val hrr
    obtain ⟨c, _, _, hcu⟩ := hcol' (σ r)
    have e1 := hcu r.val r.2 (hσP r)
    have e2 := hcu r'.val r'.2 (by
      show vP S n r'.val (σv r) = true
      rw [h1]; exact hσP r')
    exact Fin.ext (e1.trans e2.symm)
  have hσbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσinj
  have hnm : 2 * (n / 2) = n := by omega
  have hm3 : 3 ≤ n / 2 := by omega
  let φ : Fin 2 × Fin (n / 2) ≃ Fin n := finProdFinEquiv.trans (finCongr hnm)
  let e : Fin 2 × Fin (n / 2) ≃ Fin n := φ.trans (Equiv.ofBijective σ hσbij)
  have hφ : ∀ (b : Fin 2) (i : Fin (n / 2)), (φ (b, i)).val = i.val + n / 2 * b.val := fun _ _ => rfl
  have hpos : ∀ (b : Fin 2) (i : Fin (n / 2)),
      (φ (b, i)).val / (n / 2) = b.val ∧ (φ (b, i)).val % (n / 2) = i.val := by
    intro b i
    rw [hφ]
    constructor
    · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.2, Nat.zero_add]
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
  have hadj : ∀ b i j, G.Adj (e (b, i)) (e (b, j)) ↔ (SimpleGraph.cycleGraph (n / 2)).Adj i j := by
    intro b i j
    rw [← JQ hm3, hGadj]
    have hu : (e (b, i)).val = σv (φ (b, i)) := rfl
    have hv : (e (b, j)).val = σv (φ (b, j)) := rfl
    rw [hu, hv]
    have ha : (φ (b, i)).val * n + σv (φ (b, i)) < n * n := by
      nlinarith [(φ (b, i)).2, hσlt (φ (b, i))]
    have hb : (φ (b, j)).val * n + σv (φ (b, j)) < n * n := by
      nlinarith [(φ (b, j)).2, hσlt (φ (b, j))]
    have hp := hcyc _ ha _ hb
    obtain ⟨d1, m1⟩ := dm (i := (φ (b, i)).val) (hσlt (φ (b, i)))
    obtain ⟨d2, m2⟩ := dm (i := (φ (b, j)).val) (hσlt (φ (b, j)))
    unfold Jh at hp
    rw [d1, m1, d2, m2, hσP, hσP, (hpos b i).1, (hpos b j).1, (hpos b i).2, (hpos b j).2] at hp
    simp only [decide_true, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at hp
    rw [hp]
  exact ⟨n, G, henc, zH hm3 G hcub e hadj, hcub, n / 2, hm3, e, hadj⟩

end dG

namespace dG

open OMA.S_mo_156324 Computability Turing

theorem Jk {x : List Bool} (hx : Recognition x) :
    ∃ w : List Bool, w.length ≤ x.length ∧ JO (encodePair (x, w)) = true := by
  obtain ⟨n, G, rfl, -, hcub, m, hm3, e, he⟩ := hx
  have hnm : 2 * m = n := by
    have := Fintype.card_congr e
    simpa [Fintype.card_prod, Fintype.card_fin] using this
  let φ : Fin 2 × Fin m ≃ Fin n := finProdFinEquiv.trans (finCongr hnm)
  let τ : Fin n ≃ Fin n := φ.symm.trans e
  let w : List Bool := Digraph.iE ⟨n, ⟨fun r u => τ r = u⟩⟩
  have hwl : w.length = n * n := Digraph.nY _
  have hwP : ∀ r u : Fin n, w.getD (r.val * n + u.val) false = true ↔ τ r = u :=
    fun r u => Digraph.m8 ⟨n, ⟨fun r u => τ r = u⟩⟩ r u
  refine ⟨w, by rw [hwl, oD], ?_⟩
  rw [Bh]
  have hxl : (encodeGraph G).length = n * n := oD G
  set x := encodeGraph G with hxdef
  set S := frame x ++ w with hS
  have hvm : vm S = n * n := by rw [hS, AO, hxl]
  have hvn : vn S = n := by unfold vn; rw [hvm, Nat.sqrt_eq]
  have hA : ∀ i j : Fin n, vA S n i.val j.val = true ↔ G.Adj i j := by
    intro i j
    unfold vA
    rw [hS, Jj x w (by rw [hxl]; nlinarith [i.2, j.2])]
    exact s8 G i j
  have hP : ∀ r u : Fin n, vP S n r.val u.val = true ↔ τ r = u := by
    intro r u
    unfold vP
    rw [hS, LX]
    exact hwP r u
  simp only [JO, hvn, hvm, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨trivial, by omega⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [GZ, List.all_eq_true, List.mem_range, beq_iff_eq]
    intro i hi j hj
    apply Bool.eq_iff_iff.mpr
    rw [hA ⟨i, hi⟩ ⟨j, hj⟩, hA ⟨j, hj⟩ ⟨i, hi⟩]
    exact G.adj_comm _ _
  · simp only [E3, List.all_eq_true, List.mem_range, Bool.not_eq_true']
    intro i hi
    rw [Bool.eq_false_iff]
    intro h
    exact G.irrefl ((hA ⟨i, hi⟩ ⟨i, hi⟩).mp h)
  · simp only [G7, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro v hv
    have h1 : G.neighborSet ⟨v, hv⟩ =
        ↑(Finset.univ.filter (fun j : Fin n => vA S n v j.val = true)) := by
      ext j
      simp only [SimpleGraph.mem_neighborSet, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_ofPred_eq]
      exact (hA ⟨v, hv⟩ j).symm
    have h2 := hcub ⟨v, hv⟩
    rw [h1, Set.ncard_coe_finset] at h2
    exact (xG n (fun j => vA S n v j)).trans h2
  · simp only [G8, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro r hr
    unfold LV
    rw [xG, Finset.card_eq_one]
    refine ⟨τ ⟨r, hr⟩, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hP ⟨r, hr⟩ u]
    exact eq_comm
  · simp only [H7, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro u hu
    unfold LW
    rw [xG, Finset.card_eq_one]
    refine ⟨τ.symm ⟨u, hu⟩, ?_⟩
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [hP r ⟨u, hu⟩, Equiv.eq_symm_apply]
  · simp only [Ie, List.all_eq_true, List.mem_range]
    intro a ha b hb
    have hn : 0 < n := by omega
    have hm2 : n / 2 = m := by omega
    unfold Jh
    rw [hm2]
    by_cases hg : (vP S n (a / n) (a % n) && vP S n (b / n) (b % n) && decide (a / n / m = b / n / m)) = true
    · simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      right
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨⟨h1, h2⟩, h3⟩ := hg
      let r : Fin n := ⟨a / n, Nat.div_lt_of_lt_mul ha⟩
      let u : Fin n := ⟨a % n, Nat.mod_lt _ hn⟩
      let s : Fin n := ⟨b / n, Nat.div_lt_of_lt_mul hb⟩
      let v : Fin n := ⟨b % n, Nat.mod_lt _ hn⟩
      have hτr : τ r = u := (hP r u).mp h1
      have hτs : τ s = v := (hP s v).mp h2
      have hr1 : (φ.symm r).1 = (φ.symm s).1 := by
        apply Fin.ext
        simp only [φ, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, finProdFinEquiv_symm_apply,
          Fin.coe_divNat, Fin.val_cast]
        exact h3
      have hr2 : ((φ.symm r).2 : ℕ) = a / n % m := by
        simp only [φ, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, finProdFinEquiv_symm_apply,
          Fin.coe_modNat, Fin.val_cast]
        rfl
      have hs2 : ((φ.symm s).2 : ℕ) = b / n % m := by
        simp only [φ, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply, finProdFinEquiv_symm_apply,
          Fin.coe_modNat, Fin.val_cast]
        rfl
      have key : G.Adj (τ r) (τ s) ↔ (SimpleGraph.cycleGraph m).Adj (φ.symm r).2 (φ.symm s).2 := by
        have ht1 : τ r = e ((φ.symm r).1, (φ.symm r).2) := rfl
        have ht2 : τ s = e ((φ.symm r).1, (φ.symm s).2) := by
          rw [hr1]
          rfl
        rw [ht1, ht2]
        exact he _ _ _
      apply Bool.eq_iff_iff.mpr
      rw [show a % n = u.val from rfl, show b % n = v.val from rfl, hA u v, ← hτr, ← hτs, key, ← JQ hm3,
        hr2, hs2]
    · simp only [Bool.not_eq_true] at hg
      simp [hg]

end dG

namespace dG

open OMA.S_mo_156324 Computability Turing

theorem h1 : R.H1 := by
  refine ⟨Polynomial.X, fun p => JO (encodePair p), ?_, fun x => ⟨fun hx => ?_, fun ⟨w, _, hw⟩ => Lc hw⟩⟩
  · apply qy
    have hE : aD encodePair (id : List Bool → List Bool) encodePair :=
      (dO (id : List Bool → List Bool)).qG fun _ => rfl
    exact hE.comp OO
  · obtain ⟨w, hwl, hw⟩ := Jk hx
    exact ⟨w, by simpa using hwl, hw⟩

end dG

end Pe

section Pt

open Computability

section LL

section

open Finset Function Relation

namespace Digraph

section qg

variable {V : Type*}

end qg

end Digraph

namespace SimpleGraph

section Cv

variable {V : Type*}

end Cv

end SimpleGraph

namespace Digraph

section pO

variable {V : Type*}

end pO

end Digraph

namespace Digraph

section oM

variable {V : Type*}

end oM

section nW

variable {V : Type*}

end nW

end Digraph

namespace SimpleGraph

section Jg

variable {V : Type*} [Fintype V]

end Jg

end SimpleGraph

namespace Digraph

section Morphisms

variable {V W : Type*}

end Morphisms

end Digraph

end

end LL

section LO

section

open Function

namespace Digraph

section pQ

variable {V W : Type*}

end pQ

end Digraph

namespace Digraph

section qM

end qM

end Digraph

end

end LO

open Finset

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

open Finset Function Relation

variable {V : Type*}

variable {V : Type*}

variable {V : Type*}

variable {V W : Type*}

section Kh

section

namespace Digraph

section Hamiltonian

variable {V : Type*}

end Hamiltonian

end Digraph

namespace Computability

section jt

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

end jt

end Computability

end

end Kh

namespace zW

open Turing Computability

section Restrict

variable {K : Type} {Γ : K → Type} {Λ σ : Type}

end Restrict

end zW

namespace dG

open Computability Turing

section Iq

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

end Iq

section KD

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}

end KD

end dG

namespace dG

open Computability Turing

end dG

namespace dG

open Computability Turing

section L

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {S : α → List Bool} {n : α → ℕ}

section Lift

variable (hS : aD ea id S) (hn : aD ea aF n)

include hS hn

end Lift

end L

end dG

namespace dG

open OMA.S_mo_156324

section Fr

variable (x w : List Bool)

end Fr

end dG

namespace dG

open Computability Turing

def xN (x : List Bool) : ℕ := Nat.sqrt x.length

def xM (x : List Bool) (p q : ℕ) : Bool := x.getD (p * xN x + q) false

def Ih (x : List Bool) (p : ℕ) : ℕ := ((List.range (xN x)).filter (fun q => xM x p q)).length

def Ij (x : List Bool) (q : ℕ) : ℕ := ((List.range (xN x)).filter (fun p => xM x p q)).length

def yP (x : List Bool) : Bool :=
  decide (xN x * xN x = x.length) && decide (xN x % 2 = 0) && decide (6 ≤ xN x) &&
    (List.range (xN x)).all (fun p => decide (Ih x p = 1)) &&
    (List.range (xN x)).all (fun q => decide (Ij x q = 1)) &&
    (List.range (xN x)).all (fun p => (List.range (xN x)).all (fun q => !(xM x p q) || !(decide (p / 2 = q / 2))))

def LY (x : List Bool) (I J : ℕ) : Bool :=
  !(decide (I / xN x = J / xN x)) &&
    (decide (I % xN x / 2 = J % xN x / 2) ||
      (decide (I / xN x = 1) && xM x (J % xN x) (I % xN x)) ||
      (!(decide (I / xN x = 1)) && xM x (I % xN x) (J % xN x)))

def Jm (x : List Bool) : List Bool :=
  if yP x then
    (List.range (2 * xN x * (2 * xN x))).map (fun k => LY x (k / (2 * xN x)) (k % (2 * xN x)))
  else []

section L

variable {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {X : α → List Bool}

theorem Jp (hX : aD ea id X) : aD ea aF (fun a => xN (X a)) :=
  ((LQ hX).comp nI).of_eq fun _ => rfl

theorem Ld (hX : aD ea id X) {p q : α → ℕ} (hp : aD ea aF p)
    (hq : aD ea aF q) :
    aD ea encodeBool (fun a => xM (X a) (p a) (q a)) :=
  (GO hX (jC (qmul hp (Jp hX)) hq)).of_eq fun _ => rfl

theorem M7 (hX : aD ea id X) :
    aD ea encodeBool (fun a => yP (X a)) := by
  have hX1 : aD (E1 ea) id (fun p : α × ℕ => X p.1) := jA.comp hX
  have hX2 : aD (E1 (E1 ea)) id (fun p : (α × ℕ) × ℕ => X p.1.1) := jA.comp hX1
  have hi2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.1.2) := jA.comp oL
  have hj2 : aD (E1 (E1 ea)) aF (fun p : (α × ℕ) × ℕ => p.2) := oL
  have hN := Jp hX
  have hN1 := Jp hX1
  have hrow : aD (E1 ea) aF (fun p : α × ℕ => Ih (X p.1) p.2) :=
    (hN1.oG (Ld hX2 hi2 hj2)).of_eq fun _ => rfl
  have hcol : aD (E1 ea) aF (fun p : α × ℕ => Ij (X p.1) p.2) :=
    (hN1.oG (Ld hX2 hj2 hi2)).of_eq fun _ => rfl
  have hloop := hN.forall_lt (hN1.forall_lt ((Ld hX2 hi2 hj2).not.or
    (jV (k4 hi2 (bF 2)) (k4 hj2 (bF 2))).not))
  exact ((((((jV (qmul hN hN) (LQ hX)).and (jV (jU hN (bF 2)) (bF 0))).and
    (qle (bF 6) hN)).and (hN.forall_lt (jV hrow (bF 1)))).and
    (hN.forall_lt (jV hcol (bF 1)))).and hloop).of_eq fun _ => rfl

theorem Ow (hX : aD ea id X) {I J : α → ℕ} (hI : aD ea aF I)
    (hJ : aD ea aF J) :
    aD ea encodeBool (fun a => LY (X a) (I a) (J a)) := by
  have hN := Jp hX
  have hA : aD ea encodeBool (fun a => decide (I a / xN (X a) = 1)) := jV (k4 hI hN) (bF 1)
  exact ((jV (k4 hI hN) (k4 hJ hN)).not.and
    (((jV (k4 (jU hI hN) (bF 2)) (k4 (jU hJ hN) (bF 2))).or
      (hA.and (Ld hX (jU hJ hN) (jU hI hN)))).or
      (hA.not.and (Ld hX (jU hI hN) (jU hJ hN))))).of_eq fun _ => rfl

end L

theorem Ox : aD (id : List Bool → List Bool) id Jm := by
  have hX : aD (id : List Bool → List Bool) id (fun x : List Bool => x) :=
    dO _
  have hX1 : aD (E1 (id : List Bool → List Bool)) id (fun p : List Bool × ℕ => p.1) := jA
  have hN1 := Jp hX1
  have hk : aD (E1 (id : List Bool → List Bool)) aF (fun p : List Bool × ℕ => p.2) := oL
  have h2N1 := qmul (bF 2) hN1
  have hb := (qmul (qmul (bF 2) (Jp hX)) (qmul (bF 2) (Jp hX))).y4
    (Ow hX1 (k4 hk h2N1) (jU hk h2N1))
  exact ((M7 hX).ite hb (bF [])).of_eq fun _ => rfl

end dG

namespace dG

open OMA.S_mo_156324

theorem y9 {n : ℕ} (a : Bool) (p : Fin n × Bool) :
    (R.j9 n (a, p)).val = (p.1.val * 2 + p.2.toNat) + 2 * n * a.toNat := by
  rcases p with ⟨i, c⟩
  cases a <;> cases c <;> simp [R.j9, finProdFinEquiv, finTwoEquiv] <;> ring

theorem Jq {n : ℕ} (w : AG n) (x y : Bool × (Fin n × Bool)) :
    (R.kq w).Adj (R.j9 n x)
      (R.j9 n y) ↔ (R.expansion w).Adj x y := by
  unfold R.kq
  constructor
  · rintro ⟨-, u', v', h, hu, hv⟩
    have hu' : u' = x := (R.j9 n).injective hu
    have hv' : v' = y := (R.j9 n).injective hv
    subst hu' hv'
    exact h
  · intro h
    exact ⟨fun he => (R.expansion w).ne_of_adj h
      ((R.j9 n).injective he), x, y, h, rfl, rfl⟩

end dG

namespace dG

open OMA.S_mo_156324

theorem Cw (n : ℕ) (p : Fin n × Bool) : ((jI n).symm p).val = p.1.val * 2 + p.2.toNat := rfl

theorem CX (n : ℕ) (p : Fin (2 * n)) : (jI n p).1.val = p.val / 2 := rfl

theorem NW {n : ℕ} (hn : 0 < n) (p : Fin n × Bool) (a : Bool) :
    (p.1.val * 2 + p.2.toNat + 2 * n * a.toNat) / (2 * n) = a.toNat := by
  have hp : p.1.val * 2 + p.2.toNat < 2 * n := ((jI n).symm p).2
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hp, Nat.zero_add]

theorem NY {n : ℕ} (p : Fin n × Bool) (a : Bool) :
    (p.1.val * 2 + p.2.toNat + 2 * n * a.toNat) % (2 * n) = p.1.val * 2 + p.2.toNat := by
  have hp : p.1.val * 2 + p.2.toNat < 2 * n := ((jI n).symm p).2
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]

theorem Mv {n : ℕ} (p : Fin n × Bool) : (p.1.val * 2 + p.2.toNat) / 2 = p.1.val := by
  have := Bool.toNat_le p.2
  omega

theorem LZ {n : ℕ} (hn : 3 ≤ n) (w : AG n) (hw : R.Loopless w) :
    Jm (R.iJ w) = encodeGraph (R.kq w) := by
  set x := R.iJ w with hx
  have hlen : x.length = 2 * n * (2 * n) := mO w
  have hN : xN x = 2 * n := by unfold xN; rw [hlen, Nat.sqrt_eq]
  have hM : ∀ p q : Fin (2 * n), xM x p.val q.val = decide (w (jI n p) = jI n q) := by
    intro p q
    unfold xM
    rw [hN]
    exact oC w p q
  have hM' : ∀ p q : Fin n × Bool,
      xM x (p.1.val * 2 + p.2.toNat) (q.1.val * 2 + q.2.toNat) = decide (w p = q) := by
    intro p q
    have := hM ((jI n).symm p) ((jI n).symm q)
    rwa [Cw, Cw, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  have hvalid : yP x = true := by
    simp only [yP, hN, hlen, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    refine ⟨⟨⟨⟨⟨trivial, by omega⟩, by omega⟩, ?_⟩, ?_⟩, ?_⟩
    · intro p hp
      unfold Ih
      rw [hN, xG, Finset.card_eq_one]
      refine ⟨(jI n).symm (w (jI n ⟨p, hp⟩)), ?_⟩
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [show xM x p q.val = decide (w (jI n ⟨p, hp⟩) = jI n q) from hM ⟨p, hp⟩ q, decide_eq_true_iff,
        Equiv.eq_symm_apply, eq_comm]
    · intro q hq
      unfold Ij
      rw [hN, xG, Finset.card_eq_one]
      refine ⟨(jI n).symm (w.symm (jI n ⟨q, hq⟩)), ?_⟩
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      rw [show xM x p.val q = decide (w (jI n p) = jI n ⟨q, hq⟩) from hM p ⟨q, hq⟩, decide_eq_true_iff,
        Equiv.eq_symm_apply, Equiv.eq_symm_apply]
    · intro p hp q hq
      by_cases h : w (jI n ⟨p, hp⟩) = jI n ⟨q, hq⟩
      · right
        intro hpq
        apply hw (jI n ⟨p, hp⟩)
        rw [h]
        apply Fin.ext
        rw [CX, CX]
        exact hpq.symm
      · left
        rw [show xM x p q = decide (w (jI n ⟨p, hp⟩) = jI n ⟨q, hq⟩) from hM ⟨p, hp⟩ ⟨q, hq⟩]
        exact decide_eq_false h
  rw [Jm, if_pos hvalid, hN]
  have h4 : 2 * (2 * n) = 4 * n := by ring
  rw [h4]
  apply Cz (n := 4 * n) (by simp only [List.length_map, List.length_range]) (oD _)
  intro I J hI hJ
  have hlt : I * (4 * n) + J < 4 * n * (4 * n) := by nlinarith
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact hlt),
    List.getElem_map, List.getElem_range, (dm hJ).1, (dm hJ).2]
  apply Bool.eq_iff_iff.mpr
  refine Iff.trans ?_ (s8 (R.kq w) ⟨I, hI⟩ ⟨J, hJ⟩).symm
  obtain ⟨⟨a, p⟩, hIe⟩ := (R.j9 n).surjective ⟨I, hI⟩
  obtain ⟨⟨b, q⟩, hJe⟩ := (R.j9 n).surjective ⟨J, hJ⟩
  rw [← hIe, ← hJe, Jq]
  have hIv : I = p.1.val * 2 + p.2.toNat + 2 * n * a.toNat := by
    have := congrArg Fin.val hIe
    rw [y9] at this
    exact this.symm
  have hJv : J = q.1.val * 2 + q.2.toNat + 2 * n * b.toNat := by
    have := congrArg Fin.val hJe
    rw [y9] at this
    exact this.symm
  rw [hIv, hJv]
  unfold LY
  rw [hN, NW (by omega), NW (by omega), NY, NY, Mv, Mv, hM', hM']
  cases a <;> cases b <;> simp [R.expansion, Fin.val_inj]

theorem Jr {x : List Bool} (h : yP x = true) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ w : AG n, R.Loopless w ∧ R.iJ w = x := by
  simp only [yP, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨hsq, hev⟩, h6⟩, hrow⟩, hcol⟩, hloop⟩ := h
  obtain ⟨n, hn⟩ : ∃ n, xN x = 2 * n := ⟨xN x / 2, by omega⟩
  rw [hn] at hsq hev h6 hrow hcol hloop
  have hrow' : ∀ p : Fin (2 * n), ∃ q, q < 2 * n ∧ xM x p.val q = true ∧
      ∀ q', q' < 2 * n → xM x p.val q' = true → q' = q := by
    intro p
    have := hrow p.val p.2
    unfold Ih at this
    rw [hn] at this
    exact u6 this
  have hcol' : ∀ q : Fin (2 * n), ∃ p, p < 2 * n ∧ xM x p q.val = true ∧
      ∀ p', p' < 2 * n → xM x p' q.val = true → p' = p := by
    intro q
    have := hcol q.val q.2
    unfold Ij at this
    rw [hn] at this
    exact u6 this
  choose σv hσlt hσM hσu using hrow'
  let σ : Fin (2 * n) → Fin (2 * n) := fun p => ⟨σv p, hσlt p⟩
  have hσinj : Function.Injective σ := by
    intro r r' hrr
    have h1 : σv r = σv r' := congrArg Fin.val hrr
    obtain ⟨c, _, _, hcu⟩ := hcol' (σ r)
    have e1 := hcu r.val r.2 (hσM r)
    have e2 := hcu r'.val r'.2 (by
      show xM x r'.val (σv r) = true
      rw [h1]
      exact hσM r')
    exact Fin.ext (e1.trans e2.symm)
  have hσbij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσinj
  let S : Equiv.Perm (Fin (2 * n)) := Equiv.ofBijective σ hσbij
  let w : AG n := ((jI n).symm.trans S).trans (jI n)
  have hwp : ∀ p : Fin (2 * n), w (jI n p) = jI n (σ p) := by
    intro p
    show jI n (S ((jI n).symm (jI n p))) = jI n (σ p)
    rw [Equiv.symm_apply_apply]
    rfl
  refine ⟨n, by omega, w, ?_, ?_⟩
  · intro p
    obtain ⟨k, rfl⟩ := (jI n).surjective p
    rw [hwp]
    intro heq
    have h1 : σv k / 2 = k.val / 2 := by
      have := congrArg Fin.val heq
      rwa [CX, CX] at this
    rcases hloop k.val k.2 (σv k) (hσlt k) with h | h
    · rw [hσM k] at h
      exact Bool.noConfusion h
    · exact h h1.symm
  · apply Cz (n := 2 * n) (mO w) hsq.symm
    intro p q hp hq
    have e1 := oC w ⟨p, hp⟩ ⟨q, hq⟩
    rw [show (R.iJ w).getD (p * (2 * n) + q) false =
      decide (w (jI n ⟨p, hp⟩) = jI n ⟨q, hq⟩) from e1, hwp]
    have e2 : x.getD (p * (2 * n) + q) false = xM x p q := by
      unfold xM
      rw [hn]
    rw [e2]
    by_cases hq' : q = σv ⟨p, hp⟩
    · subst hq'
      rw [hσM ⟨p, hp⟩]
      exact decide_eq_true rfl
    · have hf : xM x p q = false := by
        by_contra hc
        rw [Bool.not_eq_false] at hc
        exact hq' (hσu ⟨p, hp⟩ q hq hc)
      rw [hf]
      apply decide_eq_false
      intro he
      exact hq' (congrArg Fin.val ((jI n).injective he)).symm

end dG

namespace dG

theorem h3 : R.H3 := by
  refine ⟨Jm, qy Ox, fun n w hn hw => LZ hn w hw, fun x hx => ?_⟩
  have hv : ¬ yP x = true := fun hv => hx (Jr hv)
  simp [Jm, hv]

end dG

end Pt

theorem h4 : R.H4 := fun _ _ ⟨Mf, _⟩ ⟨Mg, _⟩ =>
  dG.qy (Computability.aD.comp ⟨Mf⟩ ⟨Mg⟩)

theorem OMA.solution : type_of% @OMA.S_mo_156324.main :=
  R.main dG.h1 dG.h2 dG.h3 h4
