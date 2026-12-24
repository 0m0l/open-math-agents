import OMAStatements.S_mo_346655

/-!
# A two-step reduction using a vertex-minimal witness

A non-seven-colorable two-planar graph has a vertex-minimal induced
subgraph with chromatic number eight. Thus the rational planarization
certificate and its arc realization suffice without a general coloring bound.

The planarization certificate and its realization proof are from
OMA.R_mo_346655_R1 by @perturbedmuffin. The critical-witness extraction
and the removal of the coloring-bound hypothesis are by @Qwert-ly.

Source: https://mathoverflow.net/questions/346655.
-/

-- Credit: @Qwert-ly
-- Builds on the geometric construction by @perturbedmuffin.
namespace OMA.R_mo_346655_R2

open OMA.S_mo_346655 Set

/-- A graph with no seven-coloring and a rational straight-line planarization.
Private degree-two vertices allow six segments on every edge path. Only
internal path vertices can be shared, with at most two shared on each path. -/
def H1 : Prop := ∃ (n c : ℕ) (G : SimpleGraph (Fin n))
    (p : Fin (n+c) → ℚ × ℚ) (path : G.edgeSet → Fin 7 → Fin (n+c)),
  let pos (v : Fin (n+c)) : Plane := ((p v).1, (p v).2)
  let segment (z : G.edgeSet × Fin 6) :=
    openSegment ℝ (pos (path z.1 z.2.castSucc)) (pos (path z.1 z.2.succ))
  let middle (e : G.edgeSet) := Set.range fun i : Fin 5 => path e i.succ.castSucc
  ¬G.Colorable 7 ∧ Function.Injective p ∧
  (∀ e, Function.Injective (path e) ∧
    Sym2.map (fun v : Fin n => v.castAdd c) e.val = s(path e 0, path e 6) ∧
    ∀ v ∈ middle e, n ≤ v.val) ∧
  (∀ z, Disjoint (segment z) (Set.range pos)) ∧
  (∀ z w, z ≠ w → Disjoint (segment z) (segment w)) ∧
  (∀ e f g : G.edgeSet, e ≠ f → e ≠ g → f ≠ g →
    middle e ∩ middle f ∩ middle g = ∅) ∧
  (∀ e : G.edgeSet, {v ∈ middle e | ∃ f : G.edgeSet, f ≠ e ∧ v ∈ middle f}.encard ≤ 2)

/-- Parametrize a single simple polygonal path as an injective continuous arc,
with the specified endpoints and interior image. -/
def H2 : Prop := ∀ p : Fin 7 → Plane,
  let segment (i : Fin 6) := openSegment ℝ (p i.castSucc) (p i.succ)
  Function.Injective p →
  (∀ i, Disjoint (segment i) (Set.range p)) →
  (∀ i j, i ≠ j → Disjoint (segment i) (segment j)) →
  ∃ arc : C(unitInterval, Plane), Function.Injective arc ∧
    arc 0 = p 0 ∧ arc 1 = p 6 ∧
    arcInterior arc = (Set.range fun i : Fin 5 => p i.succ.castSucc) ∪ ⋃ i, segment i

lemma twoPlanar_comap {m n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : TwoPlanar G) (f : Fin m ↪ Fin n) : TwoPlanar (G.comap f) := by
  classical
  obtain ⟨pos, arc, hp, ha, hv, ht, hc⟩ := hG
  let emb : G.comap f ↪g G := SimpleGraph.Embedding.comap f G
  let ef := emb.mapEdgeSet
  have hef : Function.Injective ef := emb.mapEdgeSet.injective
  refine ⟨pos ∘ f, arc ∘ ef, hp.comp f.injective, ?_, ?_, ?_, ?_⟩
  · intro e
    refine ⟨(ha (ef e)).1, ?_⟩
    have hh := (ha (ef e)).2
    change Sym2.map pos (Sym2.map (fun x => f x) e.val) = _ at hh
    rw [Sym2.map_map] at hh
    exact hh
  · intro e
    exact (hv (ef e)).mono_right (by rintro _ ⟨i, rfl⟩; exact ⟨f i, rfl⟩)
  · intro e g k heg hek hgk
    exact ht (ef e) (ef g) (ef k) (fun h => heg (hef h))
      (fun h => hek (hef h)) (fun h => hgk (hef h))
  · intro e
    apply le_trans (Set.encard_mono ?_) (hc (ef e))
    rintro p ⟨he, g, hge, hg⟩
    exact ⟨he, ef g, (fun h => hge (hef h)), hg⟩

lemma succ_colorable {n k : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (h : (G.comap Fin.succ).Colorable k) : G.Colorable (k + 1) := by
  obtain ⟨c⟩ := h
  refine ⟨⟨Fin.cases 0 (fun v => (c v).succ), ?_⟩⟩
  intro a b hab
  cases a using Fin.cases with
  | zero =>
    cases b using Fin.cases with
    | zero => exact False.elim (G.irrefl hab)
    | succ b => exact (Fin.succ_ne_zero _).symm
  | succ a =>
    cases b using Fin.cases with
    | zero => exact Fin.succ_ne_zero _
    | succ b =>
      exact fun hEq => c.valid (v := a) (w := b) hab (Fin.succ_injective _ hEq)

/-- Every non-seven-colorable two-planar witness contains a witness of
chromatic number eight whose restrictions to fewer vertices are seven-colorable. -/
theorem critical_witness
    (h : ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), TwoPlanar G ∧ ¬G.Colorable 7) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), TwoPlanar G ∧
      G.chromaticNumber = 8 ∧
      ∀ m : ℕ, m < n → ∀ f : Fin m ↪ Fin n, (G.comap f).Colorable 7 := by
  classical
  obtain ⟨n, G, hG, hnot⟩ := h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : ∀ m : ℕ, m < n → ∀ f : Fin m ↪ Fin n,
        (G.comap f).Colorable 7
    · have hc : G.Colorable 8 := by
        cases n with
        | zero => exact False.elim (hnot (SimpleGraph.Colorable.of_isEmpty 7))
        | succ k =>
          exact succ_colorable G (hsmall k (Nat.lt_succ_self k) (Fin.succEmb k))
      exact ⟨n, G, hG,
        (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (n := 7)).mpr
          ⟨hc, hnot⟩, hsmall⟩
    · push Not at hsmall
      obtain ⟨m, hm, f, hf⟩ := hsmall
      exact ih m hm (G.comap f) (twoPlanar_comap hG f) hf

theorem main : H1 → H2 → type_of% @OMA.S_mo_346655.main := by
  intro certificate realize
  obtain ⟨n, c, G, p, path, hNoSeven, hpos, hpath, hvertices, hsegments, htriple, hcount⟩ :=
    certificate
  let pos (v : Fin (n+c)) : Plane := ((p v).1, (p v).2)
  let segment (z : G.edgeSet × Fin 6) :=
    openSegment ℝ (pos (path z.1 z.2.castSucc)) (pos (path z.1 z.2.succ))
  let middle (e : G.edgeSet) := Set.range fun i : Fin 5 => path e i.succ.castSucc
  have hPos : Function.Injective pos := by
    intro i j hij
    apply hpos
    apply Prod.ext
    · have h := congrArg (fun z : Plane => z.1) hij
      change ((p i).1 : ℝ) = ((p j).1 : ℝ) at h
      exact_mod_cast h
    · have h := congrArg (fun z : Plane => z.2) hij
      change ((p i).2 : ℝ) = ((p j).2 : ℝ) at h
      exact_mod_cast h
  have hArc (e : G.edgeSet) : ∃ arc : C(unitInterval, Plane), Function.Injective arc ∧
      arc 0 = pos (path e 0) ∧ arc 1 = pos (path e 6) ∧
      arcInterior arc = pos '' (middle e) ∪ ⋃ i, segment (e, i) := by
    let q := pos ∘ path e
    have hq : Function.Injective q := hPos.comp (hpath e).1
    have hrange : Set.range q ⊆ Set.range pos := by
      rintro _ ⟨i, rfl⟩
      exact ⟨path e i, rfl⟩
    obtain ⟨arc, hi, h0, h1, hinterior⟩ := realize q hq
      (fun i => (hvertices (e,i)).mono_right hrange)
      (fun i j hij => hsegments (e,i) (e,j) (fun h => hij (congrArg Prod.snd h)))
    refine ⟨arc, hi, h0, h1, ?_⟩
    rw [hinterior]
    have hmiddle : (Set.range fun i : Fin 5 => q i.succ.castSucc) = pos '' (middle e) := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨path e i.succ.castSucc, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨v, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩
    rw [hmiddle]
    rfl
  choose arc hInj hStart hEnd hInt using hArc
  have hMidRange (e : G.edgeSet) : pos '' (middle e) ⊆ Set.range pos := by
    rintro _ ⟨v, _, rfl⟩
    exact ⟨v, rfl⟩
  have hShared {e f : G.edgeSet} (hef : e ≠ f) {x : Plane}
      (he : x ∈ arcInterior (arc e)) (hf : x ∈ arcInterior (arc f)) :
      x ∈ pos '' (middle e) := by
    rw [hInt e] at he
    rw [hInt f] at hf
    rcases he with he | he
    · exact he
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he
    rcases hf with hf | hf
    · exact False.elim ((Set.disjoint_left.mp (hvertices (e,i))) hi (hMidRange f hf))
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hf
    exact False.elim ((Set.disjoint_left.mp
      (hsegments (e,i) (f,j) (fun h => hef (congrArg Prod.fst h)))) hi hj)
  have hTwo : TwoPlanar G := by
    let original (v : Fin n) := pos (v.castAdd c)
    refine ⟨original, arc, ?_, ?_, ?_, ?_, ?_⟩
    · intro v w hvw
      have h := hPos hvw
      exact Fin.ext (congrArg (fun a : Fin (n+c) => a.val) h)
    · intro e
      refine ⟨hInj e, ?_⟩
      change Sym2.map (pos ∘ fun v : Fin n => v.castAdd c) e.val = _
      rw [← Sym2.map_map, (hpath e).2.1, hStart e, hEnd e]
      rfl
    · intro e
      apply Set.disjoint_left.mpr
      intro x hx hv
      obtain ⟨v, rfl⟩ := hv
      rw [hInt e] at hx
      rcases hx with hx | hx
      · obtain ⟨w, hw, heq⟩ := hx
        have hId : w = v.castAdd c := hPos heq
        have hN := (hpath e).2.2 w hw
        rw [hId] at hN
        exact (not_le_of_gt v.isLt) hN
      · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        exact (Set.disjoint_left.mp (hvertices (e,i))) hi ⟨v.castAdd c, rfl⟩
    · intro e f g hef heg hfg
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨⟨he, hf⟩, hg⟩ := hx
      obtain ⟨u, hu, hux⟩ := hShared hef he hf
      obtain ⟨v, hv, hvx⟩ := hShared hef.symm hf he
      obtain ⟨w, hw, hwx⟩ := hShared heg.symm hg he
      have hvu : v = u := hPos (hvx.trans hux.symm)
      have hwu : w = u := hPos (hwx.trans hux.symm)
      have hmem : u ∈ middle e ∩ middle f ∩ middle g := ⟨⟨hu, hvu ▸ hv⟩, hwu ▸ hw⟩
      rw [htriple e f g hef heg hfg] at hmem
      exact hmem
    · intro e
      let shared := {v ∈ middle e | ∃ f : G.edgeSet, f ≠ e ∧ v ∈ middle f}
      have hsubset : {x ∈ arcInterior (arc e) | ∃ f : G.edgeSet, f ≠ e ∧
          x ∈ arcInterior (arc f)} ⊆ pos '' shared := by
        rintro x ⟨he, f, hfe, hf⟩
        obtain ⟨u, hu, hux⟩ := hShared hfe.symm he hf
        obtain ⟨v, hv, hvx⟩ := hShared hfe hf he
        have hvu : v = u := hPos (hvx.trans hux.symm)
        exact ⟨u, ⟨hu, f, hfe, hvu ▸ hv⟩, hux⟩
      exact (Set.encard_mono hsubset).trans ((Set.encard_image_le pos shared).trans (hcount e))
  obtain ⟨m, H, hH, hEight, _⟩ := critical_witness ⟨n, G, hTwo, hNoSeven⟩
  exact ⟨m, H, hH, Or.inl hEight⟩

end OMA.R_mo_346655_R2
