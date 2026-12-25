import OMAStatements.S_mo_106971

-- Credit: @bigdegenenergy
open OMA.S_mo_106971
open scoped Topology unitInterval

namespace OMA.R_mo_106971_R1

noncomputable section

local instance : TopologicalSpace TOP := OMA.S_mo_106971.instTopologicalSpaceTOP

private theorem nullLoopOfSubsingleton {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}
    (h : Subsingleton (HomotopyGroup.Pi n X x)) (g : GenLoop (Fin n) X x) :
    g.val.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin n)) :=
  Quotient.exact (@Subsingleton.elim _ h ⟦g⟧ ⟦GenLoop.const⟧)

private theorem liftNullProjection {n : ℕ} {T Q : Type} [TopologicalSpace T] [TopologicalSpace Q]
    (q : C(T, Q)) {y : Q} (x : {t : T // q t = y})
    (lift : ∀ (g : C(I^Fin n, T)) (h : C(I × (I^Fin n), Q)),
      (∀ t, h (0, t) = q (g t)) →
      (∀ s t, t ∈ Cube.boundary (Fin n) → h (s, t) = q (g t)) →
      ∃ l : C(I × (I^Fin n), T),
        (∀ t, l (0, t) = g t) ∧
        (∀ s t, t ∈ Cube.boundary (Fin n) → l (s, t) = g t) ∧
        (∀ s t, q (l (s, t)) = h (s, t)))
    (h : Subsingleton (HomotopyGroup.Pi n Q y)) (g : GenLoop (Fin n) T x.val) :
    ∃ w : GenLoop (Fin n) {t : T // q t = y} x,
      ((⟨Subtype.val, continuous_subtype_val⟩ : C({t : T // q t = y}, T)).comp w.val).HomotopicRel
        g.val (Cube.boundary (Fin n)) := by
  let gProjection : GenLoop (Fin n) Q y :=
    ⟨q.comp g.val, fun t ht => (congrArg q (GenLoop.boundary g t ht)).trans x.property⟩
  obtain ⟨F⟩ := nullLoopOfSubsingleton h gProjection
  let H : C(I × (I^Fin n), Q) := F.toHomotopy.toContinuousMap
  have hzero t : H (0, t) = q (g.val t) := F.toHomotopy.apply_zero t
  have hboundary s t (ht : t ∈ Cube.boundary (Fin n)) :
      H (s, t) = q (g.val t) := F.prop' s t ht
  obtain ⟨l, lzero, lboundary, lproj⟩ := lift g.val H hzero hboundary
  let lEnd : C(I^Fin n, T) := l.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  have lEndProj t : q (lEnd t) = y := (lproj 1 t).trans (F.toHomotopy.apply_one t)
  let w : GenLoop (Fin n) {t : T // q t = y} x :=
    ⟨⟨fun t => ⟨lEnd t, lEndProj t⟩, lEnd.continuous.subtype_mk _⟩, fun t ht =>
      Subtype.ext ((lboundary 1 t ht).trans (GenLoop.boundary g t ht))⟩
  refine ⟨w, ContinuousMap.HomotopicRel.symm ?_⟩
  exact ⟨{ toHomotopy := ⟨l, lzero, fun _ => rfl⟩, prop' := lboundary }⟩

private theorem cons_mem_boundary {n : ℕ} {p : I × (I^Fin n)} :
    Fin.cons (α := fun _ : Fin (n + 1) => I) p.1 p.2 ∈ Cube.boundary (Fin (n + 1)) ↔
      p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary (Fin n) := by
  change (∃ i : Fin (n + 1), Fin.cons (α := fun _ : Fin (n + 1) => I) p.1 p.2 i = 0 ∨
    Fin.cons (α := fun _ : Fin (n + 1) => I) p.1 p.2 i = 1) ↔ _
  constructor
  · rintro ⟨i, hi⟩
    refine Fin.cases (fun h => ?_) (fun j h => ?_) i hi
    · exact (Fin.cons_zero _ _ ▸ h).elim Or.inl (Or.inr ∘ Or.inl)
    · exact Or.inr (Or.inr ⟨j, by simpa only [Fin.cons_succ] using h⟩)
  · rintro (h | h | ⟨j, hj⟩)
    · exact ⟨0, Or.inl (by simpa only [Fin.cons_zero])⟩
    · exact ⟨0, Or.inr (by simpa only [Fin.cons_zero])⟩
    · exact ⟨j.succ, by simpa only [Fin.cons_succ]⟩

private theorem trivialFiberKernel {n : ℕ} {T Q : Type} [TopologicalSpace T] [TopologicalSpace Q]
    (q : C(T, Q)) {y : Q} (x : {t : T // q t = y})
    (lift : ∀ (g : C(I^Fin (n + 1), T)) (h : C(I × (I^Fin (n + 1)), Q)),
      (∀ t, h (0, t) = q (g t)) →
      (∀ s t, t ∈ Cube.boundary (Fin (n + 1)) → h (s, t) = q (g t)) →
      ∃ l : C(I × (I^Fin (n + 1)), T),
        (∀ t, l (0, t) = g t) ∧
        (∀ s t, t ∈ Cube.boundary (Fin (n + 1)) → l (s, t) = g t) ∧
        (∀ s t, q (l (s, t)) = h (s, t)))
    (h : Subsingleton (HomotopyGroup.Pi (n + 1) Q y))
    (g : GenLoop (Fin n) {t : T // q t = y} x)
    (hg : ((⟨Subtype.val, continuous_subtype_val⟩ : C({t : T // q t = y}, T)).comp g.val).HomotopicRel
      (ContinuousMap.const _ x.val) (Cube.boundary (Fin n))) :
    g.val.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin n)) := by
  obtain ⟨F⟩ := hg
  let split : (I^Fin (n + 1)) ≃ₜ I × (I^Fin n) :=
    { toFun := fun t => (t 0, Fin.tail t)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := Fin.cons_self_tail
      right_inv := fun p => by
        apply Prod.ext
        · exact Fin.cons_zero (α := fun _ : Fin (n + 1) => I) p.1 p.2
        · exact Fin.tail_cons (α := fun _ : Fin (n + 1) => I) p.1 p.2
      continuous_toFun := (continuous_apply 0).prodMk <|
        continuous_pi fun i => continuous_apply i.succ
      continuous_invFun := continuous_pi fun i => by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using continuous_fst
        · simpa only [Fin.cons_succ] using (show Continuous fun p : I × (I^Fin n) => p.2 j
            from (continuous_apply j).comp continuous_snd) }
  let start : C(I^Fin (n + 1), T) :=
    F.toHomotopy.toContinuousMap.comp ⟨split, split.continuous⟩
  have hstart : ∀ t ∈ Cube.boundary (Fin (n + 1)), q (start t) = y := by
    intro t ht
    let p := split t
    have hp : split.symm p ∈ Cube.boundary (Fin (n + 1)) := by
      simpa only [p, Homeomorph.symm_apply_apply] using ht
    change q (F.toHomotopy (p.1, p.2)) = y
    rcases cons_mem_boundary.mp hp with h0 | h1 | hb
    · rw [h0, F.toHomotopy.apply_zero]
      exact (g.val p.2).property
    · rw [h1, F.toHomotopy.apply_one]
      exact x.property
    · exact (congrArg q (F.prop' p.1 p.2 hb)).trans (g.val p.2).property
  let gProjection : GenLoop (Fin (n + 1)) Q y := ⟨q.comp start, hstart⟩
  obtain ⟨G⟩ := nullLoopOfSubsingleton h gProjection
  let H : C(I × (I^Fin (n + 1)), Q) := G.toHomotopy.toContinuousMap
  obtain ⟨l, _, lboundary, lproj⟩ := lift start H G.toHomotopy.apply_zero G.prop'
  let lEnd : C(I × (I^Fin n), T) :=
    (l.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))).comp
      ⟨split.symm, split.symm.continuous⟩
  have lEndProj p : q (lEnd p) = y := (lproj 1 (split.symm p)).trans (G.toHomotopy.apply_one _)
  have keepBoundary (p : I × (I^Fin n)) (hp : p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary (Fin n)) :
      lEnd p = F.toHomotopy p := by
    have eq := lboundary 1 (split.symm p) (cons_mem_boundary.mpr hp)
    change lEnd p = start (split.symm p) at eq
    change lEnd p = F.toHomotopy.toContinuousMap p
    simpa only [start, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      Homeomorph.apply_symm_apply] using eq
  let result : C(I × (I^Fin n), {t : T // q t = y}) :=
    ⟨fun p => ⟨lEnd p, lEndProj p⟩, lEnd.continuous.subtype_mk _⟩
  refine ⟨{ toHomotopy := ⟨result, ?_, ?_⟩, prop' := ?_ }⟩
  · intro t
    exact Subtype.ext ((keepBoundary (0,t) (Or.inl rfl)).trans (F.toHomotopy.apply_zero t))
  · intro t
    exact Subtype.ext ((keepBoundary (1,t) (Or.inr (Or.inl rfl))).trans
      (F.toHomotopy.apply_one t))
  · intro s t ht
    exact Subtype.ext ((keepBoundary (s,t) (Or.inr (Or.inr ht))).trans (F.prop' s t ht))

/-- PL-to-TOP homotopy discrepancy in a degree at least four. -/
def H1 : Prop :=
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let T := Quot r
  let P := Σ k : ℕ, Σ _ : {u : Family k // LocallyPL (fun s v => u s v) ∧
    LocallyPL (fun s v => (u s).symm v)}, Delta k
  let d : P → Cells := fun c => ⟨c.1, c.2.1.val, c.2.2⟩
  let L := Quot fun a b : P => r (d a) (d b)
  let i : C(L, T) := ⟨Quot.map d (fun _ _ h => h), by
    apply continuous_quot_map
    refine continuous_sigma fun k => continuous_sigma fun u => ?_
    change Continuous fun t : Delta k => (⟨k, u.val, t⟩ : Cells)
    exact continuous_sigmaMk.comp (continuous_sigmaMk (i := u.val))⟩
  ∃ x : L,
    (∃ n : ℕ, 4 ≤ n ∧ ∃ g : GenLoop (Fin n) T (i x), ∀ w : GenLoop (Fin n) L x,
      ¬ (i.comp w.val).HomotopicRel g.val (Cube.boundary (Fin n))) ∨
    (∃ n : ℕ, 4 ≤ n ∧ ∃ w : GenLoop (Fin n) L x,
      ¬ w.val.HomotopicRel (ContinuousMap.const _ x) (Cube.boundary (Fin n)) ∧
      (i.comp w.val).HomotopicRel (ContinuousMap.const _ (i x)) (Cube.boundary (Fin n)))

/-- Relative cube homotopy lifting for TOP to its coset realization. -/
def H2 : Prop :=
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let T := Quot r
  let q : C(T, Realization) := ⟨Quot.map id (by
    rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
    exact Gluing.simplex f u t), continuous_quot_map _ continuous_id⟩
  ∀ (n : ℕ) (g : C(I^Fin n, T)) (h : C(I × (I^Fin n), Realization)),
    (∀ t, h (0, t) = q (g t)) →
    (∀ s t, t ∈ Cube.boundary (Fin n) → h (s, t) = q (g t)) →
    ∃ l : C(I × (I^Fin n), T),
      (∀ t, l (0, t) = g t) ∧
      (∀ s t, t ∈ Cube.boundary (Fin n) → l (s, t) = g t) ∧
      (∀ s t, q (l (s, t)) = h (s, t))

/-- The PL realization is the fibre over the image of a PL point. -/
def H3 : Prop :=
  let r : Cells → Cells → Prop := fun a b =>
    ∃ (m k : ℕ) (f : Fin (m + 1) →o Fin (k + 1)) (u : Family k) (t : Delta m),
      a = ⟨m, ⟨fun s => u (stdSimplex.map f s), u.continuous.comp (stdSimplex.continuous_map f)⟩, t⟩ ∧
      b = ⟨k, u, stdSimplex.map f t⟩
  let T := Quot r
  let P := Σ k : ℕ, Σ _ : {u : Family k // LocallyPL (fun s v => u s v) ∧
    LocallyPL (fun s v => (u s).symm v)}, Delta k
  let d : P → Cells := fun c => ⟨c.1, c.2.1.val, c.2.2⟩
  let L := Quot fun a b : P => r (d a) (d b)
  let i : C(L, T) := ⟨Quot.map d (fun _ _ h => h), by
    apply continuous_quot_map
    refine continuous_sigma fun k => continuous_sigma fun u => ?_
    change Continuous fun t : Delta k => (⟨k, u.val, t⟩ : Cells)
    exact continuous_sigmaMk.comp (continuous_sigmaMk (i := u.val))⟩
  let q : C(T, Realization) := ⟨Quot.map id (by
    rintro _ _ ⟨m, k, f, u, t, rfl, rfl⟩
    exact Gluing.simplex f u t), continuous_quot_map _ continuous_id⟩
  ∀ x : L, ∃ e : L ≃ₜ {t : T // q t = q (i x)}, ∀ z, (e z).val = i z

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_106971.main := by
  intro discrepancy lift comparison hk
  unfold H1 at discrepancy
  dsimp only at discrepancy
  obtain ⟨x, hx⟩ := discrepancy
  unfold H3 at comparison
  dsimp only at comparison
  obtain ⟨e, he⟩ := comparison x
  unfold H2 at lift
  dsimp only at lift
  rcases hx with ⟨n, hn, g, h⟩ | ⟨n, hn, w, hw, h⟩
  · let g' : GenLoop (Fin n) _ (e x).val :=
      ⟨g.val, fun t ht => (GenLoop.boundary g t ht).trans (he x).symm⟩
    obtain ⟨u, hu⟩ := liftNullProjection _ (e x) (lift n)
      (hk.2.2 n _ (by omega) (by omega)) g'
    let back : C(_, _) := ⟨e.symm, e.symm.continuous⟩
    let w : GenLoop (Fin n) _ x :=
      ⟨back.comp u.val, fun t ht =>
        (congrArg back (GenLoop.boundary u t ht)).trans (e.symm_apply_apply x)⟩
    apply h w
    have eq := fun t => (he (e.symm (u.val t))).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply (u.val t)))
    obtain ⟨F⟩ := hu
    exact ⟨F.cast (ContinuousMap.ext fun t => (eq t).symm) rfl⟩
  · apply hw
    let forward : C(_, _) := ⟨e, e.continuous⟩
    let u : GenLoop (Fin n) _ (e x) :=
      ⟨forward.comp w.val, fun t ht => congrArg forward (GenLoop.boundary w t ht)⟩
    have h' : ((⟨Subtype.val, continuous_subtype_val⟩ : C(_, _)).comp u.val).HomotopicRel
        (ContinuousMap.const _ (e x).val) (Cube.boundary (Fin n)) := by
      obtain ⟨F⟩ := h
      refine ⟨F.cast ?_ ?_⟩
      · exact ContinuousMap.ext fun t => (he (w.val t)).symm
      · exact ContinuousMap.ext fun _ => (he x).symm
    have hu := trivialFiberKernel _ (e x) (lift (n + 1))
      (hk.2.2 (n + 1) _ (by omega) (by omega)) u h'
    let back : C(_, _) := ⟨e.symm, e.symm.continuous⟩
    obtain ⟨F⟩ := hu.comp_continuousMap back
    refine ⟨F.cast ?_ ?_⟩
    · exact ContinuousMap.ext fun t => e.symm_apply_apply (w.val t)
    · exact ContinuousMap.ext fun _ => e.symm_apply_apply x

end

end OMA.R_mo_106971_R1
