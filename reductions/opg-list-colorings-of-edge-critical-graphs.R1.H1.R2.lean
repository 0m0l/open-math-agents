import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R1

-- Reduction opg-list-colorings-of-edge-critical-graphs.R1.H1.R2 of step opg-list-colorings-of-edge-critical-graphs.R1.H1
-- Credit: @NotAnonymous33

/-!
Reserve three colors for two alternating classes and one deleted edge.
The remaining classes can be renamed unless Hall yields a forbidden
rectangle with at least four columns. After a successful renaming a
minimal obstruction among the reserved edges has degree two and nearby
lists coincide. This gives a degree bound at both ends of every edge
for which some deletion coloring has no such rectangle.
-/

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R2

open OMA.S_opg_list_colorings_of_edge_critical_graphs
open Finset
open scoped Classical

/-- Every list is repeated locally, with multiplicity at least the
opposite vertex's degree deficiency plus two. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
    ∀ P : Finset ℕ, P = univ.biUnion (fun e : G.edgeSet => L e.val) →
    P.card < G.edgeFinset.card → P.card = G.maxDegree + 1 →
    (∀ a ∈ P, ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
      a ∈ L s(u,v) ∧ a ∈ L s(u,w)) →
    (4 ≤ G.maxDegree ∧ ∀ u v : V, G.Adj u v →
      G.maxDegree+2 ≤ G.degree u +
        (G.edgeFinset.filter fun x => v ∈ x ∧ L x = L s(u,v)).card) →
    (∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e)

/-- An edge that violates the local bound forces a large rectangle
of missing colors in every ordinary coloring after deletion. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
    ∀ P : Finset ℕ, P = univ.biUnion (fun e : G.edgeSet => L e.val) →
    P.card < G.edgeFinset.card → P.card = G.maxDegree + 1 →
    (∀ a ∈ P, ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ v ≠ w ∧
      a ∈ L s(u,v) ∧ a ∈ L s(u,w)) →
    (∃ u v : V, ∃ e ∈ G.edgeSet, e = s(u,v) ∧
      G.degree u + (G.edgeFinset.filter fun x => v ∈ x ∧ L x = L e).card < G.maxDegree+2 ∧
      ∀ c : Sym2 V → Fin G.maxDegree, IsProperEdgeColoring (G.deleteEdges {e}) c →
        ∃ S : Finset (Fin G.maxDegree), ∃ T ⊆ P, S.card + 2 ≤ G.maxDegree ∧
          4 ≤ T.card ∧ G.maxDegree+1 < S.card + T.card ∧
          ∀ i ∈ S, ∀ a ∈ T, ∃ x ∈ G.edgeSet, x ≠ e ∧ c x = i ∧ a ∉ L x) →
    (∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e)

section Part0

variable {W : Type} [DecidableEq W]
  {R : W → W → Prop} [DecidableRel R]

/-- Every list obstruction contains a minimal one. Its list sizes are
bounded by the corresponding degrees within the obstruction. -/
theorem minimal (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (S : Finset W) (L : W → Finset ℕ) (bad : ¬ (∃ c : W → ℕ, (∀ x ∈ S, c x ∈ L x) ∧
      ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y)) :
    ∃ T ⊆ S, (¬ (∃ c : W → ℕ, (∀ x ∈ T, c x ∈ L x) ∧
      ∀ x ∈ T, ∀ y ∈ T, R x y → c x ≠ c y)) ∧
      (∀ U ⊂ T, (∃ c : W → ℕ, (∀ x ∈ U, c x ∈ L x) ∧
      ∀ x ∈ U, ∀ y ∈ U, R x y → c x ≠ c y)) ∧
      ∀ x ∈ T, (L x).card ≤ (T.filter (R x)).card := by
  let B := S.powerset.filter fun T => ¬ (∃ c : W → ℕ, (∀ x ∈ T, c x ∈ L x) ∧
      ∀ x ∈ T, ∀ y ∈ T, R x y → c x ≠ c y)
  obtain ⟨T,ht,small⟩ := exists_min_image B card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),bad⟩⟩
  obtain ⟨sub,no⟩ := mem_filter.mp ht
  have ts := mem_powerset.mp sub
  have good : ∀ U ⊂ T, (∃ c : W → ℕ, (∀ x ∈ U, c x ∈ L x) ∧
      ∀ x ∈ U, ∀ y ∈ U, R x y → c x ≠ c y) := by
    intro U hu
    by_contra h
    exact (card_lt_card hu).not_ge (small U (mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans hu.1 ts),h⟩))
  refine ⟨T,ts,no,good,?_⟩
  intro x hx
  by_contra! low
  obtain ⟨c,m,p⟩ := good (T.erase x) (erase_ssubset hx)
  obtain ⟨a,ha,free⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (show ((T.filter (R x)).image c).card ≤ _ from card_image_le) low)
  apply no
  refine ⟨fun w => if w = x then a else c w,?_,?_⟩
  · intro w hw
    by_cases h : w = x
    · subst w
      simpa using ha
    · simpa only [if_neg h] using m w (mem_erase.mpr ⟨h,hw⟩)
  · intro u hu v hv uv
    by_cases ux : u = x
    · subst u
      have vx : v ≠ x := by rintro rfl; exact irr _ uv
      simp only [if_neg vx]
      exact fun eq => free (mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,uv⟩,eq.symm⟩)
    · by_cases vx : v = x
      · subst v
        simp only [if_neg ux]
        exact fun eq => free (mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,sym _ _ uv⟩,eq⟩)
      · simp only [if_neg ux,if_neg vx]
        exact p u (mem_erase.mpr ⟨ux,hu⟩) v (mem_erase.mpr ⟨vx,hv⟩) uv

end Part0

section Part1

variable {W : Type} [Fintype W] [DecidableEq W]
  {R : W → W → Prop} [DecidableRel R]

/-- A finite family with degree two except possibly at x cannot have
degree one there. -/
theorem no_tip (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (B : Finset W) (x : W) (hx : x ∈ B)
    (deg : ∀ y ∈ B, y ≠ x → (B.filter (R y)).card = 2) :
    (B.filter (R x)).card ≠ 1 := by
  let G : SimpleGraph W := ⟨fun u v => u ∈ B ∧ v ∈ B ∧ R u v,
    ⟨fun u v h => ⟨h.2.1,h.1,sym _ _ h.2.2⟩⟩,⟨fun v h => irr v h.2.2⟩⟩
  have eq (v : W) (hv : v ∈ B) : G.degree v = (B.filter (R v)).card := by
    rw [← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    rw [G.mem_neighborFinset,mem_filter]
    exact ⟨fun h => h.2,fun h => ⟨hv,h⟩⟩
  intro h
  obtain ⟨y,yx,odd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x
    (by rw [eq x hx,h]; exact ⟨0,rfl⟩)
  have yb : y ∈ B := by
    by_contra outside
    have e : G.neighborFinset y = ∅ := eq_empty_of_forall_notMem fun w hw =>
      outside ((G.mem_neighborFinset y w).mp hw).1
    rw [← G.card_neighborFinset_eq_degree,e,card_empty] at odd
    obtain ⟨k,hk⟩ := odd
    omega
  rw [eq y yb,deg y yb yx] at odd
  obtain ⟨k,hk⟩ := odd
  omega

end Part1

section Part2

variable {W : Type} [Fintype W] [DecidableEq W]
  {R : W → W → Prop} [DecidableRel R]

/-- Prescribe a color a at x in a minimal obstruction of degree at most
two. After deleting x there is a new obstruction T. Its vertices have
degree two in T ∪ {x}, so it reaches both neighbors of x. -/
theorem force (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (S : Finset W) (L : W → Finset ℕ) (bad : ¬ (∃ c : W → ℕ, (∀ x ∈ S, c x ∈ L x) ∧
      ∀ x ∈ S, ∀ y ∈ S, R x y → c x ≠ c y))
    (good : ∀ U ⊂ S, (∃ c : W → ℕ, (∀ x ∈ U, c x ∈ L x) ∧
      ∀ x ∈ U, ∀ y ∈ U, R x y → c x ≠ c y))
    (size : ∀ x ∈ S, (L x).card = 2)
    (deg : ∀ x ∈ S, (S.filter (R x)).card = 2)
    {x y : W} (hx : x ∈ S) (hy : y ∈ S) (xy : R x y) :
    L x ⊆ L y := by
  intro a ha
  let B := S.erase x
  let M (w : W) := if R x w then (L w).erase a else L w
  have stuck : ¬ (∃ c : W → ℕ, (∀ x ∈ B, c x ∈ M x) ∧
      ∀ x ∈ B, ∀ y ∈ B, R x y → c x ≠ c y) := by
    rintro ⟨c,mem,pr⟩
    have ok (u : W) (hu : u ∈ B) : c u ∈ L u ∧ (R x u → c u ≠ a) := by
      have h := mem u hu
      by_cases ru : R x u
      · rw [show M u = (L u).erase a from if_pos ru] at h
        exact ⟨(mem_erase.mp h).2,fun _ => (mem_erase.mp h).1⟩
      · rw [show M u = L u from if_neg ru] at h
        exact ⟨h,fun t => (ru t).elim⟩
    apply bad
    refine ⟨fun w => if w = x then a else c w,?_,?_⟩
    · intro u hu
      by_cases h : u = x
      · subst u; simpa using ha
      · simpa only [if_neg h] using (ok u (mem_erase.mpr ⟨h,hu⟩)).1
    · intro u hu v hv uv
      by_cases ux : u = x
      · subst u
        have vx : v ≠ x := by rintro rfl; exact irr _ uv
        simpa [vx] using ((ok v (mem_erase.mpr ⟨vx,hv⟩)).2 uv).symm
      by_cases vx : v = x
      · subst v
        simpa [ux] using (ok u (mem_erase.mpr ⟨ux,hu⟩)).2 (sym _ _ uv)
      simpa only [if_neg ux,if_neg vx] using
        pr u (mem_erase.mpr ⟨ux,hu⟩) v (mem_erase.mpr ⟨vx,hv⟩) uv
  obtain ⟨T,tb,no,_,lo⟩ := minimal sym irr B M stuck
  have ts : T ⊆ S := Subset.trans tb (erase_subset _ _)
  have xt : x ∉ T := fun h => (mem_erase.mp (tb h)).1 rfl
  have is : insert x T ⊆ S := insert_subset hx ts
  have hits : (T.filter (R x)).Nonempty := by
    by_contra empty
    have e : T ⊂ S := ⟨ts,fun sub => xt (sub hx)⟩
    obtain ⟨c,mem,pr⟩ := good T e
    apply no
    refine ⟨c,fun w hw => ?_,pr⟩
    have miss : ¬R x w := fun r => empty ⟨w,mem_filter.mpr ⟨hw,r⟩⟩
    simpa [M,miss] using mem w hw
  have reg (u : W) (hu : u ∈ T) :
      ((insert x T).filter (R u)).card = 2 ∧ (R x u → a ∈ L u) := by
    have upper := (card_le_card (filter_subset_filter (R u) is)).trans_eq (deg _ (ts hu))
    have lower := lo u hu
    have sz := size u (ts hu)
    rw [filter_insert]
    rw [filter_insert] at upper
    by_cases r : R x u
    · rw [if_pos (sym _ _ r),card_insert_of_notMem (fun h => xt (mem_filter.mp h).1)] at upper ⊢
      rw [show M u = (L u).erase a from if_pos r] at lower
      by_cases h : a ∈ L u
      · rw [card_erase_of_mem h] at lower
        exact ⟨by omega,fun _ => h⟩
      rw [erase_eq_of_notMem h] at lower
      omega
    · have nr : ¬R u x := fun h => r (sym _ _ h)
      rw [if_neg nr] at upper ⊢
      rw [show M u = L u from if_neg r] at lower
      exact ⟨by omega,fun h => (r h).elim⟩
  have all : T.filter (R x) = S.filter (R x) := by
    have h := no_tip sym irr (insert x T) x (mem_insert_self _ _)
      (fun u hu ux => (reg u ((mem_insert.mp hu).resolve_left ux)).1)
    rw [filter_insert,if_neg (irr x)] at h
    have pos := card_pos.mpr hits
    apply eq_of_subset_of_card_le (filter_subset_filter _ ts)
    rw [deg x hx]
    omega
  have yt : y ∈ T := (mem_filter.mp (show y ∈ T.filter (R x) by
    rw [all]; exact mem_filter.mpr ⟨hy,xy⟩)).1
  exact (reg y yt).2 xy

end Part2

section Part3

variable {W : Type} [Fintype W] [DecidableEq W]
  {R : W → W → Prop} [DecidableRel R]

/-- The obstruction must contain the exceptional point. Every one of
its neighbors in D lies in the obstruction with the same list. -/
theorem core (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (D : Finset W) (L : W → Finset ℕ) (sz : ∀ x ∈ D, 2 ≤ (L x).card)
    (cap : ∀ x ∈ D, (D.filter (R x)).card ≤ 2)
    (e : W) (b : W → Bool)
    (bip : ∀ x ∈ D, x ≠ e → ∀ y ∈ D, y ≠ e → R x y → b x ≠ b y)
    (bad : ¬ (∃ c : W → ℕ, (∀ x ∈ D, c x ∈ L x) ∧
      ∀ x ∈ D, ∀ y ∈ D, R x y → c x ≠ c y)) :
    ∃ S ⊆ D, e ∈ S ∧ ∀ x ∈ S, (L x).card = 2 ∧ (D.filter (R x)).card = 2 ∧
        ∀ y ∈ D, R x y → y ∈ S ∧ L x = L y := by
  obtain ⟨S,sd,no,good,lo⟩ := minimal sym irr D L bad
  have full (x : W) (hx : x ∈ S) :
      (L x).card = 2 ∧ (S.filter (R x)).card = 2 ∧
      S.filter (R x) = D.filter (R x) := by
    have sub := filter_subset_filter (R x) sd
    have i := card_le_card sub
    have j := cap x (sd hx)
    have k := lo x hx
    have l := sz x (sd hx)
    exact ⟨by omega,by omega,eq_of_subset_of_card_le sub (by omega)⟩
  have tight := fun x hx => (full x hx).1
  have reg := fun x hx => (full x hx).2.1
  have eq (x : W) (hx : x ∈ S) (y : W) (hy : y ∈ D) (r : R x y) :
      y ∈ S ∧ L x = L y := by
    have u : y ∈ S.filter (R x) := by rw [(full x hx).2.2]; exact mem_filter.mpr ⟨hy,r⟩
    have ys := (mem_filter.mp u).1
    exact ⟨ys,eq_of_subset_of_card_le (force sym irr S L no good tight reg hx ys r)
      (by rw [tight x hx,tight y ys])⟩
  refine ⟨S,sd,?_,fun x hx => ⟨tight x hx,?_,eq x hx⟩⟩
  · by_contra miss
    have two (l : Finset ℕ) : ∃ a d : ℕ, 2 ≤ l.card → a ∈ l ∧ d ∈ l ∧ a ≠ d := by
      by_cases h : 2 ≤ l.card
      · obtain ⟨a,d,ha,hd,ne⟩ := one_lt_card_iff.mp h
        exact ⟨a,d,fun _ => ⟨ha,hd,ne⟩⟩
      exact ⟨0,0,fun t => (h t).elim⟩
    choose a d ad using two
    apply no
    refine ⟨fun x => if b x then a (L x) else d (L x),?_,?_⟩
    · intro x hx
      obtain ⟨i,j,_⟩ := ad (L x) (sz x (sd hx))
      cases hb : b x <;> simp [hb,i,j]
    · intro x hx y hy r
      have h := bip x (sd hx) (fun t => miss (t ▸ hx)) y (sd hy) (fun t => miss (t ▸ hy)) r
      have ne := (ad (L y) (sz y (sd hy))).2.2
      have leq := (eq x hx y (sd hy) r).2
      cases i : b x <;> cases j : b y <;> simp [i,j,leq,ne,ne.symm] at h ⊢
  · rw [← (full x hx).2.2]
    exact reg _ hx

end Part3

section Part4

variable {W : Type} [Fintype W] [DecidableEq W]
  {R : W → W → Prop} [DecidableRel R]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/opg-strong-colorability.R2.lean#L7-L49 (via LTS Wiki)
private theorem injection_iff_forbidden_rectangles
    {V C : Type} [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset V) (bad : V → C → Prop) [∀ v c, Decidable (bad v c)] :
    (∃ f : ↥B → C, Function.Injective f ∧ ∀ v : ↥B, ¬bad v (f v)) ↔
    ∀ S ⊆ B, ∀ T : Finset C, (∀ v ∈ S, ∀ c ∈ T, bad v c) →
      S.card + T.card ≤ Fintype.card C := by
  classical
  let allowed : ↥B → Finset C := fun v => univ.filter fun c => ¬bad v c
  have hHall := Finset.all_card_le_biUnion_card_iff_existsInjective' allowed
  constructor
  · rintro ⟨f, hf, ha⟩ S hSB T hbad
    let g : ↥S → C := fun v => f ⟨v, hSB v.property⟩
    have hg : Function.Injective g := fun a b hab =>
      Subtype.ext (congrArg (fun v : ↥B => v.val) (hf hab))
    have hm : (univ.image g : Finset C) ⊆ Tᶜ := by
      intro c hc
      obtain ⟨v, _, rfl⟩ := mem_image.mp hc
      exact mem_compl.mpr fun ht => ha ⟨v, hSB v.property⟩ (hbad v v.property _ ht)
    have h := card_le_card hm
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe, card_compl] at h
    have hT := card_le_univ T
    omega
  · intro h
    obtain ⟨f, hf, ha⟩ := hHall.mp (by
      intro S
      let T := (S.biUnion allowed)ᶜ
      let i : ↥B ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
      have hs : S.map i ⊆ B := by
        intro v hv
        obtain ⟨x, _, rfl⟩ := mem_map.mp hv
        exact x.property
      have hbad : ∀ v ∈ S.map i, ∀ c ∈ T, bad v c := by
        intro v hv c hc
        obtain ⟨x, hx, rfl⟩ := mem_map.mp hv
        by_contra hn
        exact mem_compl.mp hc (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hn⟩⟩)
      have hh := h (S.map i) hs T hbad
      rw [card_map] at hh
      dsimp [T] at hh
      rw [card_compl] at hh
      have hT := card_le_univ (S.biUnion allowed)
      omega)
    exact ⟨f, hf, fun v => (mem_filter.mp (ha v)).2⟩

/-- Attempt to rename all of the color classes outside D, reserving
three colors for D. If coloring fails, either Hall exhibits a rectangle
with at least four columns, or D contains an obstruction with identical
lists on neighboring members and the marked point e belongs to it. -/
theorem reserve (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬ R x x)
    (E D : Finset W) (L : W → Finset ℕ) (P : Finset ℕ)
    (k : ℕ) (pal : P.card = k+1) (sz : ∀ x ∈ E, (L x).card = k)
    (sub : D ⊆ E) (cap : ∀ x ∈ D, (D.filter (R x)).card ≤ 2)
    (e : W) (b : W → Bool)
    (bip : ∀ x ∈ D, x ≠ e → ∀ y ∈ D, y ≠ e → R x y → b x ≠ b y)
    (B : Finset (Fin k)) (rows : B.card + 2 = k) (c : W → Fin k)
    (useB : ∀ x ∈ E, x ∉ D → c x ∈ B)
    (pr : ∀ x ∈ E, x ∉ D → ∀ y ∈ E, y ∉ D → R x y → c x ≠ c y)
    (bad : ¬ (∃ c : W → ℕ, (∀ x ∈ E, c x ∈ L x) ∧
      ∀ x ∈ E, ∀ y ∈ E, R x y → c x ≠ c y)) :
    (∃ S ⊆ B, ∃ T ⊆ P, 4 ≤ T.card ∧ k+1 < S.card + T.card ∧
      ∀ i ∈ S, ∀ a ∈ T, ∃ x ∈ E, x ∉ D ∧ c x = i ∧ a ∉ L x) ∨
    (∃ A ⊆ D, e ∈ A ∧ ∀ x ∈ A, (D.filter (R x)).card = 2 ∧
      ∀ y ∈ D, R x y → y ∈ A ∧ L x = L y) := by
  let forbidden (i : Fin k) (a : ↥P) := ∃ x ∈ E, x ∉ D ∧ c x = i ∧ a.val ∉ L x
  by_cases h : ∀ S ⊆ B, ∀ T : Finset (↥P), (∀ i ∈ S, ∀ a ∈ T, forbidden i a) →
      S.card + T.card ≤ Fintype.card (↥P)
  · right
    obtain ⟨f,inj,ok⟩ := (injection_iff_forbidden_rectangles B forbidden).mpr h
    let g (i : ↥B) : ℕ := (f i).val
    let U := univ.image g
    let M (x : W) := L x \ U
    have gi : Function.Injective g := fun _ _ he => inj (Subtype.ext he)
    have uc : U.card = B.card := by
      unfold U
      rw [card_image_of_injective _ gi,card_univ,Fintype.card_coe]
    have ms (x : W) (hx : x ∈ D) : 2 ≤ (M x).card := by
      have z := le_card_sdiff U (L x)
      rw [sz _ (sub hx),uc] at z
      exact (show 2 ≤ k-B.card by omega).trans z
    let d (x : W) := if h : c x ∈ B then g ⟨c x,h⟩ else 0
    have out (x : W) (hx : x ∈ E) (dx : x ∉ D) : d x ∈ U ∧ d x ∈ L x := by
      have hb := useB x hx dx
      rw [show d x = g ⟨c x,hb⟩ from dif_pos hb]
      exact ⟨mem_image_of_mem g (mem_univ _),Classical.byContradiction (fun hn => ok ⟨c x,hb⟩ ⟨x,hx,dx,rfl,hn⟩)⟩
    have stuck : ¬ (∃ c : W → ℕ, (∀ x ∈ D, c x ∈ M x) ∧
      ∀ x ∈ D, ∀ y ∈ D, R x y → c x ≠ c y) := by
      rintro ⟨z,m,p⟩
      apply bad
      refine ⟨fun x => if x ∈ D then z x else d x,?_,?_⟩
      · intro x hx
        by_cases dx : x ∈ D
        · simpa only [if_pos dx] using (mem_sdiff.mp (m x dx)).1
        · simpa only [if_neg dx] using (out x hx dx).2
      intro x hx y hy r
      by_cases dx : x ∈ D <;> by_cases dy : y ∈ D
      · simpa only [if_pos dx,if_pos dy] using p x dx y dy r
      · simp only [if_pos dx,if_neg dy]
        exact fun t => (mem_sdiff.mp (m x dx)).2 (t.symm ▸ (out y hy dy).1)
      · simp only [if_neg dx,if_pos dy]
        exact fun t => (mem_sdiff.mp (m y dy)).2 (t ▸ (out x hx dx).1)
      · simp only [if_neg dx,if_neg dy,d,dif_pos (useB x hx dx),dif_pos (useB y hy dy)]
        exact fun t => pr x hx dx y hy dy r (congrArg Subtype.val (gi t))
    obtain ⟨A,ad,ea,full⟩ := core sym irr D M ms cap e b bip stuck
    have recov (x : W) (hx : x ∈ A) : L x = M x ∪ U := by
      apply eq_of_subset_of_card_le
      · intro a ha
        by_cases au : a ∈ U
        · exact mem_union_right _ au
        exact mem_union_left _ (mem_sdiff.mpr ⟨ha,au⟩)
      apply (card_union_le _ _).trans
      rw [(full x hx).1,uc,sz x (sub (ad hx))]
      omega
    refine ⟨A,ad,ea,fun x hx => ⟨(full x hx).2.1,fun y hy r => ?_⟩⟩
    obtain ⟨ay,equal⟩ := (full x hx).2.2 y hy r
    exact ⟨ay,by rw [recov x hx,recov y ay,equal]⟩
  · left
    push Not at h
    obtain ⟨S,sb,T,ht,big⟩ := h
    let i : (↥P) ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
    have tp : T.map i ⊆ P := by
      intro a ha
      obtain ⟨v,_,rfl⟩ := mem_map.mp ha
      exact v.property
    rw [Fintype.card_coe,pal] at big
    have s := card_le_card sb
    refine ⟨S,sb,T.map i,tp,by rw [card_map]; omega,by rw [card_map]; omega,?_⟩
    intro j hj a ha
    obtain ⟨v,hv,rfl⟩ := mem_map.mp ha
    exact ht j hj v hv

end Part4

section Part5
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma across {D : Finset (Sym2 V)}
    (lim : ∀ u : V, (D.filter fun x => u ∈ x).card ≤ 2)
    (u : V) (e : Sym2 V) (he : e ∈ D) (hu : u ∈ e) :
    ((D.filter fun x => u ∈ x).erase e).card ≤ 1 := by
  have h := card_erase_add_one (show e ∈ D.filter (fun x => u ∈ x) from
    mem_filter.mpr ⟨he,hu⟩)
  have i := lim u
  omega

omit [Fintype V] in
lemma line_cap {D : Finset (Sym2 V)}
    (lim : ∀ u : V, (D.filter fun x => u ∈ x).card ≤ 2)
    (R : Sym2 V → Sym2 V → Prop) [DecidableRel R]
    (rel : ∀ x y, R x y ↔ x ≠ y ∧ ∃ w, w ∈ x ∧ w ∈ y) :
    ∀ e ∈ D, (D.filter (R e)).card ≤ 2 := by
  intro e
  induction e using Sym2.inductionOn with
  | _ u v =>
    intro he
    let e := s(u,v)
    let F (t : V) := (D.filter fun x => t ∈ x).erase e
    have sub : D.filter (R e) ⊆ F u ∪ F v := by
      intro x hx
      obtain ⟨xd,h⟩ := mem_filter.mp hx
      obtain ⟨ne,w,we,wx⟩ := (rel _ _).mp h
      rcases Sym2.mem_iff.mp we with rfl | rfl
      · exact mem_union_left _ (mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨xd,wx⟩⟩)
      · exact mem_union_right _ (mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨xd,wx⟩⟩)
    have i : (F u).card ≤ 1 := across lim u e he (Sym2.mem_mk_left _ _)
    have j : (F v).card ≤ 1 := across lim v e he (Sym2.mem_mk_right _ _)
    exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add i j)

omit [Fintype V] in
lemma hit_side {D : Finset (Sym2 V)}
    (lim : ∀ u : V, (D.filter fun x => u ∈ x).card ≤ 2)
    (R : Sym2 V → Sym2 V → Prop) [DecidableRel R]
    (rel : ∀ x y, R x y ↔ x ≠ y ∧ ∃ w, w ∈ x ∧ w ∈ y)
    (e : Sym2 V) (he : e ∈ D) (full : (D.filter (R e)).card = 2)
    (u : V) (ue : u ∈ e) : ∃ x ∈ D, R e x ∧ u ∈ x := by
  obtain ⟨v,ev⟩ := Sym2.mem_iff_exists.mp ue
  have ve : v ∈ e := ev.symm ▸ Sym2.mem_mk_right u v
  have lt := (across lim v e he ve).trans_lt (show 1 < (D.filter (R e)).card by omega)
  obtain ⟨x,hx,no⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨xd,r⟩ := mem_filter.mp hx
  obtain ⟨ne,w,we,wx⟩ := (rel _ _).mp r
  refine ⟨x,xd,r,?_⟩
  rw [ev] at we
  rcases Sym2.mem_iff.mp we with h|h
  · exact h ▸ wx
  · exact (no (mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨xd,h ▸ wx⟩⟩)).elim

end Part5

section Part6
variable {V : Type} [Fintype V] [DecidableEq V]

/-- For any pair of missing colors, either there is a large forbidden
rectangle on the other color classes, or the color missing at u occurs
at v on an edge whose list is identical to that of uv. -/
theorem repeat_at_other (E : Finset (Sym2 V)) (e : Sym2 V) (u v : V) (eq : e = s(u,v))
    (L : Sym2 V → Finset ℕ) (P : Finset ℕ) (k : ℕ)
    (hp : P.card = k+1) (sz : ∀ x ∈ E, (L x).card = k)
    (c : Sym2 V → Fin k) (pr : (∀ x ∈ E, x ≠ e → ∀ y ∈ E, y ≠ e → x ≠ y →
      ∀ w : V, w ∈ x → w ∈ y → c x ≠ c y))
    (i j : Fin k) (ne : i ≠ j)
    (mi : ∀ x ∈ E, x ≠ e → u ∈ x → c x ≠ i)
    (mj : ∀ x ∈ E, x ≠ e → v ∈ x → c x ≠ j)
    (clear : (∀ S : Finset (Fin k), ∀ T ⊆ P, S.card + 2 ≤ k → 4 ≤ T.card →
      (∀ i ∈ S, ∀ a ∈ T, ∃ x ∈ E, x ≠ e ∧ c x = i ∧ a ∉ L x) →
      S.card + T.card ≤ k+1)) (bad : (¬ ∃ g : Sym2 V → ℕ, (∀ x ∈ E, g x ∈ L x) ∧
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y ∧ (∃ w, w ∈ x ∧ w ∈ y) → g x ≠ g y)) :
    ∃ x ∈ E, x ≠ e ∧ v ∈ x ∧ L x = L e ∧ c x = i := by
  let R (x y : Sym2 V) := x ≠ y ∧ ∃ w, w ∈ x ∧ w ∈ y
  have sym (x y : Sym2 V) (h : R x y) : R y x := by
    obtain ⟨n,w,hx,hy⟩ := h
    exact ⟨n.symm,w,hy,hx⟩
  let D := E.filter fun x => x = e ∨ c x ∈ ({i,j} : Finset (Fin k))
  have de : D ⊆ E := filter_subset _ _
  have lim (w : V) : (D.filter fun x => w ∈ x).card ≤ 2 := by
    let m := if w = u then i else j
    have free (h : w ∈ e) (x : Sym2 V) (hx : x ∈ E) (n : x ≠ e) (wx : w ∈ x) : c x ≠ m := by
      by_cases a : w = u
      · rw [show m=i from if_pos a]
        exact mi x hx n (a ▸ wx)
      rw [eq] at h
      have b := (Sym2.mem_iff.mp h).resolve_left a
      rw [show m=j from if_neg a]
      exact mj x hx n (b ▸ wx)
    let f (x : Sym2 V) := if x = e then m else c x
    rw [← card_pair ne]
    apply card_le_card_of_injOn f
    · intro x hx
      obtain ⟨xd,_⟩ := mem_filter.mp hx
      by_cases n : x = e
      · by_cases h : w = u <;> simp [f,n,m,h]
      · simpa [f,n] using (mem_filter.mp xd).2.resolve_left n
    · intro x hx y hy he
      obtain ⟨xd,wx⟩ := mem_filter.mp hx
      obtain ⟨yd,wy⟩ := mem_filter.mp hy
      by_cases nx : x = e
      · subst x
        by_contra ny
        exact free wx y (de yd) (Ne.symm ny) wy (by simpa [f,Ne.symm ny] using he.symm)
      by_cases ny : y = e
      · subst y
        exact (free wy x (de xd) nx wx (by simpa [f,nx] using he)).elim
      by_contra n
      exact pr x (de xd) nx y (de yd) ny n w wx wy (by simpa [f,nx,ny] using he)
  let B := (univ.erase i).erase j
  have bc : B.card+2=k := by
    have h := card_erase_add_one (show j ∈ univ.erase i from
      mem_erase.mpr ⟨ne.symm,mem_univ _⟩)
    have a := card_erase_add_one (mem_univ i)
    rw [card_univ,Fintype.card_fin] at a
    unfold B
    omega
  have outside (x : Sym2 V) (hx : x ∈ E) (h : x ∉ D) :
      x ≠ e ∧ c x ∈ B := by
    have miss : ¬(x = e ∨ c x ∈ ({i,j} : Finset (Fin k))) :=
      fun t => h (mem_filter.mpr ⟨hx,t⟩)
    simpa [B,not_or, and_comm, and_left_comm, and_assoc] using miss
  let b (x : Sym2 V) := decide (c x = i)
  have bip : ∀ x ∈ D, x ≠ e → ∀ y ∈ D, y ≠ e → R x y → b x ≠ b y := by
    intro x hx nx y hy ny r
    obtain ⟨n,w,wx,wy⟩ := r
    have diff := pr _ (de hx) nx _ (de hy) ny n w wx wy
    have l := (mem_filter.mp hx).2.resolve_left nx
    have r' := (mem_filter.mp hy).2.resolve_left ny
    simp only [mem_insert,mem_singleton] at l r'
    rcases l with h|h <;> rcases r' with h'|h' <;> simp [b,h,h',ne.symm] at diff ⊢
  have p : ∀ x ∈ E, x ∉ D → ∀ y ∈ E, y ∉ D → R x y → c x ≠ c y := by
    rintro x hx dx y hy dy ⟨n,w,wx,wy⟩
    exact pr _ hx (outside _ hx dx).1 _ hy (outside _ hy dy).1 n w wx wy
  rcases reserve (R:=R) sym (fun _ h => h.1 rfl) E D L P k hp sz de
      (line_cap lim R (fun _ _ => Iff.rfl)) e b bip B bc c (fun _ hx dx => (outside _ hx dx).2)
      p bad with rect|locked
  · obtain ⟨S,sb,T,tp,ht,lt,all⟩ := rect
    apply (lt.not_ge (clear S T tp (by have := card_le_card sb; omega) ht ?_)).elim
    intro a ha z hz
    obtain ⟨x,hx,dx,m,t⟩ := all a ha z hz
    exact ⟨x,hx,(outside _ hx dx).1,m,t⟩
  · obtain ⟨A,ad,ea,h⟩ := locked
    have ve : v ∈ e := by rw [eq]; exact Sym2.mem_mk_right _ _
    obtain ⟨x,hx,r,vx⟩ := hit_side lim R (fun _ _ => Iff.rfl) _ (ad ea) (h e ea).1 v ve
    have n := r.1.symm
    have one := (mem_filter.mp hx).2.resolve_left n
    simp only [mem_insert,mem_singleton] at one
    exact ⟨x,de hx,n,vx,((h e ea).2 x hx r).2.symm,one.resolve_right (mj x (de hx) n vx)⟩

end Part6

section Part7
variable {V : Type} [Fintype V] [DecidableEq V]

/-- In the absence of a rectangle, the number of edges at v with
the list of uv pays for all colors missing at u and for uv itself. -/
theorem star_count (E : Finset (Sym2 V)) (e : Sym2 V) (he : e ∈ E)
    (u v : V) (eq : e = s(u,v))
    (L : Sym2 V → Finset ℕ) (P : Finset ℕ) (k : ℕ)
    (hp : P.card = k+1) (sz : ∀ x ∈ E, (L x).card = k)
    (lim : ∀ u : V, (E.filter fun x => u ∈ x).card ≤ k)
    (no : (¬∃ g : Sym2 V → Fin k, ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ w : V, w ∈ x → w ∈ y → g x ≠ g y))
    (c : Sym2 V → Fin k) (pr : (∀ x ∈ E, x ≠ e → ∀ y ∈ E, y ≠ e → x ≠ y →
      ∀ w : V, w ∈ x → w ∈ y → c x ≠ c y))
    (bad : (¬ ∃ g : Sym2 V → ℕ, (∀ x ∈ E, g x ∈ L x) ∧
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y ∧ (∃ w, w ∈ x ∧ w ∈ y) → g x ≠ g y)) :
    (∃ S : Finset (Fin k), ∃ T ⊆ P, S.card + 2 ≤ k ∧ 4 ≤ T.card ∧ k+1 < S.card + T.card ∧
      ∀ i ∈ S, ∀ a ∈ T, ∃ x ∈ E, x ≠ e ∧ c x = i ∧ a ∉ L x) ∨
    k+2 ≤ (E.filter fun x => u ∈ x).card + (E.filter fun x => v ∈ x ∧ L x = L e).card := by
  by_cases h : (∀ S : Finset (Fin k), ∀ T ⊆ P, S.card + 2 ≤ k → 4 ≤ T.card →
      (∀ i ∈ S, ∀ a ∈ T, ∃ x ∈ E, x ≠ e ∧ c x = i ∧ a ∉ L x) →
      S.card + T.card ≤ k+1)
  · right
    have ue : u ∈ e := by rw [eq]; exact Sym2.mem_mk_left _ _
    have ve : v ∈ e := by rw [eq]; exact Sym2.mem_mk_right _ _
    let F (w : V) := (E.filter fun x => w ∈ x).erase e
    let Q (w : V) := univ \ (F w).image c
    have cnt (w : V) (we : w ∈ e) :
        k+1 ≤ (Q w).card + (E.filter fun x => w ∈ x).card := by
      have l := card_erase_add_one (mem_filter.mpr ⟨he,we⟩ :
        e ∈ (E.filter fun x => w ∈ x))
      have r := card_sdiff_add_card_eq_card (subset_univ ((F w).image c))
      rw [card_univ,Fintype.card_fin] at r
      have p : ((F w).image c).card ≤ (F w).card := card_image_le
      unfold Q
      unfold F at r p ⊢
      omega
    have free (w : V) (i : Fin k) (hi : i ∈ Q w) :
        ∀ x ∈ E, x ≠ e → w ∈ x → c x ≠ i := by
      intro x hx n wx t
      exact (mem_sdiff.mp hi).2 (mem_image.mpr
        ⟨x,mem_erase.mpr ⟨n,mem_filter.mpr ⟨hx,wx⟩⟩,t⟩)
    have qv : (Q v).Nonempty := card_pos.mp (by have := cnt v ve; have := lim v; omega)
    obtain ⟨j,hj⟩ := qv
    let A := E.filter fun x => v ∈ x ∧ L x = L e
    have sub : Q u ⊆ (A.erase e).image c := by
      intro i hi
      have ne : i ≠ j := by
        rintro rfl
        have safe (x : Sym2 V) (hx : x ∈ E) (n : x ≠ e) (w : V) (we : w ∈ e) (wx : w ∈ x) :
            c x ≠ i := by
          rw [eq] at we
          rcases Sym2.mem_iff.mp we with rfl | rfl
          · exact free _ _ hi x hx n wx
          · exact free _ _ hj x hx n wx
        apply no
        refine ⟨fun x => if x = e then i else c x,?_⟩
        intro x hx y hy n w wx wy
        by_cases nx : x = e
        · subst x
          simpa [Ne.symm n] using (safe y hy n.symm w wx wy).symm
        by_cases ny : y = e
        · subst y
          simpa [nx] using safe x hx n w wy wx
        simpa [nx,ny] using pr x hx nx y hy ny n w wx wy
      obtain ⟨x,hx,n,vx,t,z⟩ := repeat_at_other E e u v eq L P k hp sz c pr
        i j ne (free _ _ hi) (free _ _ hj) h bad
      exact mem_image.mpr ⟨x,mem_erase.mpr ⟨n,mem_filter.mpr ⟨hx,vx,t⟩⟩,z⟩
    have b : (Q u).card ≤ (A.erase e).card := (card_le_card sub).trans card_image_le
    have a := card_erase_add_one (show e ∈ A from mem_filter.mpr ⟨he,ve,rfl⟩)
    have i := cnt u ue
    unfold A at a b
    omega
  · left
    push Not at h
    obtain ⟨S,T,tp,sc,sz,all,gt⟩ := h
    exact ⟨S,T,tp,sc,sz,gt,all⟩

end Part7

section Part8
variable {V : Type} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- In a critical system two distinct lists anywhere imply two
distinct lists on incident edges. Otherwise the colorings obtained
by deleting the two edges could be spliced along list classes. -/
theorem adjacent_change (E : Finset (Sym2 V)) (L : Sym2 V → Finset ℕ) (k : ℕ)
    (no : (¬∃ g : Sym2 V → Fin k, ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ w : V, w ∈ x → w ∈ y → g x ≠ g y))
    (crit : ∀ e ∈ E, ∃ c : Sym2 V → Fin k, (∀ x ∈ E, x ≠ e → ∀ y ∈ E, y ≠ e → x ≠ y →
      ∀ w : V, w ∈ x → w ∈ y → c x ≠ c y))
    (diff : ∃ x ∈ E, ∃ y ∈ E, L x ≠ L y) :
    ∃ w : V, ∃ x ∈ E, ∃ y ∈ E, w ∈ x ∧ w ∈ y ∧ L x ≠ L y := by
  by_contra! same
  obtain ⟨a,ha,b,hb,ne⟩ := diff
  obtain ⟨f,hf⟩ := crit a ha
  obtain ⟨g,hg⟩ := crit b hb
  apply no
  refine ⟨fun x => if L x = L a then g x else f x,?_⟩
  intro x hx y hy n w wx wy
  have eq := same w x hx y hy wx wy
  by_cases t : L x = L a
  · have h1 : x ≠ b := fun u => ne (t.symm.trans (congrArg L u))
    have h2 : y ≠ b := fun u => ne (t.symm.trans (eq.trans (congrArg L u)))
    simpa only [if_pos t,if_pos (eq.symm.trans t)] using hg x hx h1 y hy h2 n w wx wy
  · have h1 : x ≠ a := fun u => t (congrArg L u)
    have u : L y ≠ L a := fun p => t (eq.trans p)
    have h2 : y ≠ a := fun z => u (congrArg L z)
    simpa only [if_neg t,if_neg u] using hf x hx h1 y hy h2 n w wx wy

/-- A necessary condition for an obstruction. The two alternatives
are disjoint. In the second one every coloring after deletion must
contain the indicated forbidden rectangle. -/
theorem dichotomy (E : Finset (Sym2 V)) (L : Sym2 V → Finset ℕ)
    (P : Finset ℕ) (k : ℕ) (hp : P.card = k+1) (sz : ∀ x ∈ E, (L x).card = k)
    (lim : ∀ u : V, (E.filter fun x => u ∈ x).card ≤ k)
    (no : (¬∃ g : Sym2 V → Fin k, ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∀ w : V, w ∈ x → w ∈ y → g x ≠ g y))
    (crit : ∀ e ∈ E, ∃ c : Sym2 V → Fin k, (∀ x ∈ E, x ≠ e → ∀ y ∈ E, y ≠ e → x ≠ y →
      ∀ w : V, w ∈ x → w ∈ y → c x ≠ c y))
    (diff : ∃ x ∈ E, ∃ y ∈ E, L x ≠ L y)
    (bad : (¬ ∃ g : Sym2 V → ℕ, (∀ x ∈ E, g x ∈ L x) ∧
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y ∧ (∃ w, w ∈ x ∧ w ∈ y) → g x ≠ g y)) :
    (4 ≤ k ∧ ∀ u v : V, s(u,v) ∈ E →
      k+2 ≤ (E.filter fun x => u ∈ x).card + (E.filter fun x => v ∈ x ∧ L x = L s(u,v)).card) ∨
    (∃ u v : V, ∃ e ∈ E, e = s(u,v) ∧
      (E.filter fun x => u ∈ x).card + (E.filter fun x => v ∈ x ∧ L x = L e).card < k+2 ∧
      ∀ c : Sym2 V → Fin k, (∀ x ∈ E, x ≠ e → ∀ y ∈ E, y ≠ e → x ≠ y →
      ∀ w : V, w ∈ x → w ∈ y → c x ≠ c y) → (∃ S : Finset (Fin k), ∃ T ⊆ P, S.card + 2 ≤ k ∧ 4 ≤ T.card ∧ k+1 < S.card + T.card ∧
      ∀ i ∈ S, ∀ a ∈ T, ∃ x ∈ E, x ≠ e ∧ c x = i ∧ a ∉ L x)) := by
  by_cases big : ∀ u v : V, s(u,v) ∈ E →
      k+2 ≤ (E.filter fun x => u ∈ x).card + (E.filter fun x => v ∈ x ∧ L x = L s(u,v)).card
  · refine Or.inl ⟨?_,big⟩
    obtain ⟨v,x,hx,y,hy,vx,vy,n⟩ := adjacent_change E L k no crit diff
    let H (z : Sym2 V) := E.filter fun w => v ∈ w ∧ L w = L z
    have low (z : Sym2 V) (hz : z ∈ E) (vz : v ∈ z) : 2 ≤ (H z).card := by
      obtain ⟨u,eq⟩ := Sym2.mem_iff_exists.mp vz
      rw [Sym2.eq_swap] at eq
      subst z
      have h := big u v hz
      have d := lim u
      unfold H
      omega
    have dis : Disjoint (H x) (H y) := by
      refine disjoint_left.mpr fun z zx zy => ?_
      exact n ((mem_filter.mp zx).2.2.symm.trans (mem_filter.mp zy).2.2)
    have sub : H x ∪ H y ⊆ E.filter (fun w => v ∈ w) := by
      intro z hz
      rcases mem_union.mp hz with m|m <;>
        exact mem_filter.mpr ⟨(mem_filter.mp m).1,(mem_filter.mp m).2.1⟩
    have h := (card_le_card sub).trans (lim v)
    rw [card_union_of_disjoint dis] at h
    exact (Nat.add_le_add (low x hx vx) (low y hy vy)).trans h
  · push Not at big
    obtain ⟨u,v,he,h⟩ := big
    refine Or.inr ⟨u,v,s(u,v),he,rfl,h,?_⟩
    intro c pr
    exact (star_count E _ he u v rfl L P k hp sz lim no c pr bad).resolve_right h.not_ge

end Part8

section Part9
variable {V : Type} [Fintype V] [DecidableEq V]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/opg-list-colorings-of-edge-critical-graphs.R1.lean#L336-L343 (via LTS Wiki)
omit [Fintype V] [DecidableEq V] in
private theorem conflict_ne_eta {u v w : V} (hne : v ≠ w) :
    s(u,v) ≠ (s(u,w) : Sym2 V) := by
  intro he
  rcases (Sym2.mk_eq_mk_iff (p := (u,v)) (q := (u,w))).1 he with h | h
  · exact hne (congrArg Prod.snd h)
  · have h₁ : u = w := congrArg Prod.fst h
    have h₂ : v = u := congrArg Prod.snd h
    exact hne (h₂.trans h₁)

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem incident_count (w : V) :
    (G.edgeFinset.filter fun x => w ∈ x).card = G.degree w := by
  have eq : G.edgeFinset.filter (fun x => w ∈ x) = G.incidenceFinset w := by
    ext x
    rw [mem_filter,SimpleGraph.mem_edgeFinset,G.mem_incidenceFinset]
    rfl
  rw [eq,G.card_incidenceFinset_eq_degree]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem on_edges {α : Type} (g : Sym2 V → α)
    (h : ∀ x ∈ G.edgeSet, ∀ y ∈ G.edgeSet, x ≠ y → ∀ w : V, w ∈ x → w ∈ y → g x ≠ g y) :
    IsProperEdgeColoring G g := by
  intro u v w uv uw n
  exact h s(u,v) uv s(u,w) uw (conflict_ne_eta n) u
    (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)

omit [DecidableEq V] in
theorem off (e : Sym2 V) (c : Sym2 V → Fin G.maxDegree)
    (pr : IsProperEdgeColoring (G.deleteEdges {e}) c) :
    ∀ x ∈ G.edgeFinset, x ≠ e → ∀ y ∈ G.edgeFinset, y ≠ e → x ≠ y →
      ∀ w : V, w ∈ x → w ∈ y → c x ≠ c y := by
  intro x hx nx y hy ny n w wx wy
  obtain ⟨u,rfl⟩ := Sym2.mem_iff_exists.mp wx
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp wy
  have uv : u ≠ v := by rintro rfl; exact n rfl
  exact pr w u v (SimpleGraph.deleteEdges_adj.mpr ⟨SimpleGraph.mem_edgeFinset.mp hx,nx⟩)
    (SimpleGraph.deleteEdges_adj.mpr ⟨SimpleGraph.mem_edgeFinset.mp hy,ny⟩) uv

/-- Necessary conditions for a bad assignment with one extra color. -/
theorem obstructions (no : ¬ EdgeColorable G G.maxDegree)
    (crit : ∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree)
    (L : Sym2 V → Finset ℕ) (sz : ∀ e ∈ G.edgeSet, (L e).card = G.maxDegree)
    (P : Finset ℕ) (hp : P.card = G.maxDegree + 1)
    (cover : ∀ a ∈ P, ∃ e ∈ G.edgeSet, a ∈ L e)
    (bad : ¬ (∃ c : Sym2 V → ℕ, IsProperEdgeColoring G c ∧ ∀ e ∈ G.edgeSet, c e ∈ L e)) :
    (4 ≤ G.maxDegree ∧ ∀ u v : V, G.Adj u v →
      G.maxDegree+2 ≤ G.degree u +
        (G.edgeFinset.filter fun x => v ∈ x ∧ L x = L s(u,v)).card) ∨
    (∃ u v : V, ∃ e ∈ G.edgeSet, e = s(u,v) ∧
      G.degree u + (G.edgeFinset.filter fun x => v ∈ x ∧ L x = L e).card < G.maxDegree+2 ∧
      ∀ c : Sym2 V → Fin G.maxDegree, IsProperEdgeColoring (G.deleteEdges {e}) c →
        ∃ S : Finset (Fin G.maxDegree), ∃ T ⊆ P, S.card + 2 ≤ G.maxDegree ∧
          4 ≤ T.card ∧ G.maxDegree+1 < S.card + T.card ∧
          ∀ i ∈ S, ∀ a ∈ T, ∃ x ∈ G.edgeSet, x ≠ e ∧ c x = i ∧ a ∉ L x) := by
  have diff : ∃ x ∈ G.edgeFinset, ∃ y ∈ G.edgeFinset, L x ≠ L y := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨x,hx,_⟩ := cover a ha
    obtain ⟨b,hb,n⟩ := exists_mem_notMem_of_card_lt_card
      (show (L x).card < P.card by rw [sz x hx,hp]; omega)
    obtain ⟨y,hy,t⟩ := cover b hb
    exact ⟨x,SimpleGraph.mem_edgeFinset.mpr hx,y,SimpleGraph.mem_edgeFinset.mpr hy,
      fun eq => n (eq.symm ▸ t)⟩
  have cap (w : V) : (G.edgeFinset.filter fun x => w ∈ x).card ≤ G.maxDegree := by
    rw [incident_count]
    exact G.degree_le_maxDegree w
  have un : ¬∃ g : Sym2 V → Fin G.maxDegree, ∀ x ∈ G.edgeFinset, ∀ y ∈ G.edgeFinset,
      x ≠ y → ∀ w : V, w ∈ x → w ∈ y → g x ≠ g y := by
    rintro ⟨g,hg⟩
    exact no ⟨g,on_edges G g (fun x hx y hy => hg _ (SimpleGraph.mem_edgeFinset.mpr hx)
      _ (SimpleGraph.mem_edgeFinset.mpr hy))⟩
  have del (e : Sym2 V) (he : e ∈ G.edgeFinset) := crit e (SimpleGraph.mem_edgeFinset.mp he)
  have obs := dichotomy G.edgeFinset L P G.maxDegree hp
    (fun x hx => sz x (SimpleGraph.mem_edgeFinset.mp hx)) cap un
    (fun e he => (del e he).elim fun c hc => ⟨c,off G e c hc⟩) diff
    (fun ⟨g,m,p⟩ => bad ⟨g,on_edges G g (fun x hx y hy n w wx wy =>
        p x (SimpleGraph.mem_edgeFinset.mpr hx) y (SimpleGraph.mem_edgeFinset.mpr hy)
          ⟨n,w,wx,wy⟩),fun x hx => m x (SimpleGraph.mem_edgeFinset.mpr hx)⟩)
  rcases obs with ⟨four,high⟩ | ⟨u,v,e,he,eq,low,rows⟩
  · left
    refine ⟨four,fun u v uv => ?_⟩
    rw [← incident_count]
    exact high _ _ (SimpleGraph.mem_edgeFinset.mpr uv)
  · right
    rw [incident_count] at low
    refine ⟨u,v,e,SimpleGraph.mem_edgeFinset.mp he,eq,low,?_⟩
    intro c hc
    obtain ⟨S,T,st,cap',ht,big,hit⟩ := rows c (off G _ _ hc)
    refine ⟨S,T,st,cap',ht,big,?_⟩
    intro i hi a ha
    obtain ⟨x,hx,m⟩ := hit i hi a ha
    exact ⟨x,SimpleGraph.mem_edgeFinset.mp hx,m⟩

end Part9

theorem main : H1 → H2 → OMA.R_opg_list_colorings_of_edge_critical_graphs_R1.H1 := by
  intro first second V _ _ G _ no crit L sz small hp pair
  let P := univ.biUnion (fun e : G.edgeSet => L e.val)
  have cover (a : ℕ) (ha : a ∈ P) : ∃ e ∈ G.edgeSet, a ∈ L e := by
    obtain ⟨e,_,m⟩ := mem_biUnion.mp ha
    exact ⟨e.val,e.property,m⟩
  by_contra bad
  rcases obstructions G no crit L sz P hp cover bad with dense|rect
  · exact bad (first V G no crit L sz P rfl small hp pair dense)
  · exact bad (second V G no crit L sz P rfl small hp pair rect)

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R1_H1_R2
