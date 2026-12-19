import OMAStatements.S_mo_263667

/-!
# Solution to mo-263667: Drawing trees on few lines in 2D versus 3D

We construct an explicit 112-vertex tree `G` with `rho G 3 ≤ 22 < 23 ≤ rho G 2`:
* 14 hub vertices corresponding to an apex in `ℝ³` together with the 13 points of the projective
  9-line `B₃` arrangement embedded in the plane `{z = 0}`, covered in `ℝ³` by the 9 planar `B₃`
  lines and 13 cone lines through the apex (22 lines total);
* 13 hub-to-hub tree edges (4 diagonal cross edges from the central 4-line hub to the four
  3-line hubs, plus 9 cone edges from the apex to the remaining 9 planar hubs);
* 98 degree-1 leaf stubs saturating all remaining open rays of the 22 lines at the 14 hubs.

In any 2D straight-line crossing-free drawing covered by 22 lines, each line through a hub
contains at most 2 neighbors, so zero-slack pair counting forces 13 cone lines at the apex and a
9-line projective copy of `B₃` on the 13 planar hubs. Homogeneous projective rigidity of `B₃`
and non-incidence of two diagonal cone hubs with the four cross segments confine the line at
infinity (`|a| + |b| < 1`), forcing one of four opposite cone edges from the apex to cross one
of the four cross edges in `ℝ²`.
-/

open OMA.S_mo_263667

namespace Mo263667Proof

open OMA.S_mo_263667

/-! ### 1. The 112-vertex cone-over-B₃ tree -/

/-- Homogeneous integer coordinates of the 13 points of the B₃ arrangement in ℝℙ² (1..13). -/
private def b3PtZ : Fin 14 → Fin 3 → ℤ
  | 0 => ![0, 0, 0]
  | 1 => ![0, 0, 1]
  | 2 => ![0, 1, 0]
  | 3 => ![1, 0, 0]
  | 4 => ![1, 1, 1]
  | 5 => ![-1, -1, 1]
  | 6 => ![1, -1, 1]
  | 7 => ![-1, 1, 1]
  | 8 => ![0, 1, 1]
  | 9 => ![0, -1, 1]
  | 10 => ![1, 0, 1]
  | 11 => ![-1, 0, 1]
  | 12 => ![1, 1, 0]
  | 13 => ![1, -1, 0]

/-- Homogeneous integer dual vectors of the 9 lines of the B₃ arrangement in ℝℙ². -/
private def b3LineZ : Fin 9 → Fin 3 → ℤ
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]
  | 3 => ![1, -1, 0]
  | 4 => ![1, 1, 0]
  | 5 => ![1, 0, -1]
  | 6 => ![1, 0, 1]
  | 7 => ![0, 1, -1]
  | 8 => ![0, 1, 1]

private def b3Pt (h : Fin 14) (c : Fin 3) : ℚ := (b3PtZ h c : ℚ)
private def b3Line (i : Fin 9) (c : Fin 3) : ℚ := (b3LineZ i c : ℚ)

/-- Exact rational 3D coordinates of the 14 hubs (0 is the apex (0,0,1); 1..13 lie in z = 0
via the affine chart denominator x/4 + y/3 + z). -/
private def hubQ (h : Fin 14) : Fin 3 → ℚ :=
  if h = 0 then ![0, 0, 1]
  else
    let q := b3Pt h
    let d : ℚ := (1 / 4) * q 0 + (1 / 3) * q 1 + q 2
    ![q 0 / d, q 1 / d, 0]

/-- Exact rational direction vectors of the 22 lines in ℝ³ (0..8 planar B₃ lines, 9..21 cone
lines through the apex 0 and hubs 1..13). -/
private def lineDirQ (i : Fin 22) : Fin 3 → ℚ :=
  if hi : i.1 < 9 then
    let l := b3Line ⟨i.1, hi⟩
    ![-(l 1 - (1 / 3) * l 2), l 0 - (1 / 4) * l 2, 0]
  else
    let h : Fin 14 := ⟨i.1 - 8, by omega⟩
    ![hubQ h 0, hubQ h 1, -1]

/-- Base point of each of the 22 lines in ℝ³. -/
private def lineBaseQ (i : Fin 22) : Fin 3 → ℚ :=
  if hi : i.1 < 9 then
    let l := b3Line ⟨i.1, hi⟩
    if l 2 = 0 then ![0, 0, 0]
    else if 4 * b3LineZ ⟨i.1, hi⟩ 0 - b3LineZ ⟨i.1, hi⟩ 2 ≠ 0 then
      ![-l 2 / (l 0 - (1 / 4) * l 2), 0, 0]
    else ![0, -l 2 / (l 1 - (1 / 3) * l 2), 0]
  else
    ![0, 0, 1]

/-- Incidence between the 14 hubs and the 22 lines (pure integer arithmetic). -/
private def hubInc (h : Fin 14) (i : Fin 22) : Bool :=
  if hi : i.1 < 9 then
    if h = 0 then false
    else
      let q := b3PtZ h
      let l := b3LineZ ⟨i.1, hi⟩
      decide (l 0 * q 0 + l 1 * q 1 + l 2 * q 2 = 0)
  else
    decide (h = 0 ∨ h.1 = i.1 - 8)

/-- Whether hub h is one of the 4 cross-children 4,5,6,7 of hub 1 (O). -/
private def isThreeHub (h : Fin 14) : Bool :=
  decide (4 ≤ h.1 ∧ h.1 ≤ 7)

/-- Parent map on the 14 hubs: 0 is the root; 4,5,6,7 have parent 1; all others have parent 0. -/
private def hubParent (h : Fin 14) : Fin 14 :=
  if h = 0 then 0 else if isThreeHub h then 1 else 0

/-- Canonical ray assignment for the 13 hub-to-hub edges. -/
private def hubRayMap (h h' : Fin 14) : Option (Fin 22 × Bool) :=
  if h = 0 ∧ h' ≠ 0 ∧ ¬ isThreeHub h' then
    some (⟨h'.1 + 8, by omega⟩, true)
  else if h ≠ 0 ∧ ¬ isThreeHub h ∧ h' = 0 then
    some (⟨h.1 + 8, by omega⟩, false)
  else if h = 1 ∧ h' = 4 then some (3, true)
  else if h = 4 ∧ h' = 1 then some (3, false)
  else if h = 1 ∧ h' = 5 then some (3, false)
  else if h = 5 ∧ h' = 1 then some (3, true)
  else if h = 1 ∧ h' = 6 then some (4, false)
  else if h = 6 ∧ h' = 1 then some (4, true)
  else if h = 1 ∧ h' = 7 then some (4, true)
  else if h = 7 ∧ h' = 1 then some (4, false)
  else none

/-- Ray (h, i, b) is occupied by one of the 13 hub-to-hub edges. -/
private def usedRay (h : Fin 14) (i : Fin 22) (b : Bool) : Bool :=
  (List.finRange 14).any fun h' => decide (hubRayMap h h' = some (i, b))

/-- Index type of degree-1 leaf stubs (one for each unused ray at each hub). -/
private abbrev Stub :=
  { r : Fin 14 × Fin 22 × Bool // hubInc r.1 r.2.1 = true ∧ usedRay r.1 r.2.1 r.2.2 = false }

/-- Vertex type of our tree: 14 hubs and 98 degree-1 leaf stubs. -/
private abbrev Vert := Fin 14 ⊕ Stub

private def vParent : Vert → Vert
  | .inl h => .inl (hubParent h)
  | .inr s => .inl s.1.1

private def hubDepth (h : Fin 14) : ℕ :=
  if h = 0 then 0 else if isThreeHub h then 2 else 1

private def vDepth : Vert → ℕ
  | .inl h => hubDepth h
  | .inr s => hubDepth s.1.1 + 1

private lemma vDepth_parent_lt {u : Vert} (hu : u ≠ .inl 0) : vDepth (vParent u) < vDepth u := by
  cases u with
  | inl h =>
    have hh : h ≠ 0 := fun e => hu (by rw [e])
    fin_cases h <;> simp_all [vParent, vDepth, hubParent, hubDepth, isThreeHub]
  | inr s =>
    dsimp [vParent, vDepth]; omega

private lemma vParent_ne_self {u : Vert} (hu : u ≠ .inl 0) : u ≠ vParent u := by
  intro h
  have := vDepth_parent_lt hu
  rw [← h] at this
  exact Nat.lt_irrefl _ this

/-- Our rooted tree graph on `Vert`. -/
private def G0 : SimpleGraph Vert where
  Adj u v := (u ≠ .inl 0 ∧ v = vParent u) ∨ (v ≠ .inl 0 ∧ u = vParent v)
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hu, he⟩ | ⟨hu, he⟩ <;> exact vParent_ne_self hu he⟩

private lemma G0_isTree : G0.IsTree := by
  classical
  refine ⟨⟨?_⟩, ?_⟩
  · have reach : ∀ d (u : Vert), vDepth u = d → G0.Reachable (.inl 0) u := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro u hd
        by_cases hu : u = .inl 0
        · subst hu; exact SimpleGraph.Reachable.refl _
        · have hlt : vDepth (vParent u) < d := hd ▸ vDepth_parent_lt hu
          have hadj : G0.Adj (vParent u) u := Or.inr ⟨hu, rfl⟩
          exact (ih _ hlt _ rfl).trans hadj.reachable
    exact fun u v => (reach _ u rfl).symm.trans (reach _ v rfl)
  · intro u c hc
    have hne : c.support.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr c.start_mem_support⟩
    obtain ⟨w, hw_mem, hw_max⟩ := c.support.toFinset.exists_max_image vDepth hne
    have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
    have hmax : ∀ z ∈ (c.rotate w hw).support, vDepth z ≤ vDepth w := fun z hz =>
      hw_max z (List.mem_toFinset.mpr ((c.mem_support_rotate_iff w hw).mp hz))
    have hc' : (c.rotate w hw).IsCycle := hc.rotate hw
    have hlen : 3 ≤ (c.rotate w hw).length := hc'.three_le_length
    have hnd : (c.rotate w hw).edges.Nodup := hc'.edges_nodup
    generalize c.rotate w hw = p at hmax hlen hnd
    clear hc' hc hw hw_mem hw_max hne c u
    cases p with
    | nil => simp at hlen
    | @cons _ x _ h1 r =>
      have hr_pos : 0 < r.length := by simp at hlen; omega
      have hrev_pos : 0 < r.reverse.length := by simpa using hr_pos
      have hx_le : vDepth x ≤ vDepth w := hmax x (by simp [SimpleGraph.Walk.support_cons])
      have hx_eq : x = vParent w := by
        rcases h1 with ⟨_, rfl⟩ | ⟨hx0, hwx⟩
        · rfl
        · exfalso; have := vDepth_parent_lt hx0; rw [← hwx] at this; omega
      have hlast : ∃ y, G0.Adj w y ∧ y ∈ r.support ∧ s(w, y) ∈ r.edges := by
        have hsup : ∀ z ∈ r.reverse.support, z ∈ r.support := by simp
        have hedg : ∀ e ∈ r.reverse.edges, e ∈ r.edges := by simp
        generalize r.reverse = q at hrev_pos hsup hedg
        cases q with
        | nil => simp at hrev_pos
        | @cons _ y _ hy _ =>
          exact ⟨y, hy, hsup y (by simp [SimpleGraph.Walk.support_cons]), hedg s(w, y) (by simp)⟩
      obtain ⟨y, hy_adj, hy_sup, hy_edg⟩ := hlast
      have hy_le : vDepth y ≤ vDepth w := hmax y (by simp [SimpleGraph.Walk.support_cons, hy_sup])
      have hy_eq : y = vParent w := by
        rcases hy_adj with ⟨_, rfl⟩ | ⟨hy0, hwy⟩
        · rfl
        · exfalso; have := vDepth_parent_lt hy0; rw [← hwy] at this; omega
      have hxy : x = y := hx_eq.trans hy_eq.symm
      rw [← hxy] at hy_edg
      simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1 hy_edg

/-- Exact hub half-degrees in `G0`: 13 for 0; 5 for 1,2,3; 4 for 4,5,6,7; 3 for 8..13. -/
private def targetHalfDeg : Fin 14 → ℕ
  | 0 => 13
  | 1 => 5 | 2 => 5 | 3 => 5
  | 4 => 4 | 5 => 4 | 6 => 4 | 7 => 4
  | 8 => 3 | 9 => 3 | 10 => 3 | 11 => 3 | 12 => 3 | 13 => 3

private lemma hubAdj_iff (h h' : Fin 14) :
    G0.Adj (.inl h) (.inl h') ↔ (hubRayMap h h').isSome := by
  simp only [G0, vParent, Sum.inl.injEq]
  fin_cases h <;> fin_cases h' <;> decide

private lemma hubRay_spec (h h' : Fin 14) (i : Fin 22) (b : Bool)
    (hm : hubRayMap h h' = some (i, b)) :
    hubInc h i = true ∧ hubInc h' i = true ∧
      0 < (if b then (1 : ℚ) else -1) *
        ((hubQ h' 0 - hubQ h 0) * lineDirQ i 0 +
         (hubQ h' 1 - hubQ h 1) * lineDirQ i 1 +
         (hubQ h' 2 - hubQ h 2) * lineDirQ i 2) := by
  dsimp only [hubRayMap] at hm
  split_ifs at hm with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
  · obtain ⟨rfl, hh'0, _⟩ := c1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    have hge : ¬ h'.1 + 8 < 9 := by have : h'.1 ≠ 0 := fun e => hh'0 (Fin.ext e); omega
    have hfin : (⟨h'.1 + 8 - 8, by omega⟩ : Fin 14) = h' := by ext; simp
    refine ⟨by simp [hubInc, hge], by simp [hubInc, hge], ?_⟩
    have hq2 : hubQ h' 2 = 0 := by simp [hubQ, hh'0]
    have h00 : hubQ 0 0 = 0 ∧ hubQ 0 1 = 0 ∧ hubQ 0 2 = 1 := by simp [hubQ]
    have hd : lineDirQ ⟨h'.1 + 8, by omega⟩ 0 = hubQ h' 0 ∧
        lineDirQ ⟨h'.1 + 8, by omega⟩ 1 = hubQ h' 1 ∧
        lineDirQ ⟨h'.1 + 8, by omega⟩ 2 = -1 := by simp [lineDirQ, hge]
    rw [hq2, h00.1, h00.2.1, h00.2.2, hd.1, hd.2.1, hd.2.2]
    simp only [↓reduceIte]; nlinarith [sq_nonneg (hubQ h' 0), sq_nonneg (hubQ h' 1)]
  · obtain ⟨hh0, _, rfl⟩ := c2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    have hge : ¬ h.1 + 8 < 9 := by have : h.1 ≠ 0 := fun e => hh0 (Fin.ext e); omega
    refine ⟨by simp [hubInc, hge], by simp [hubInc, hge], ?_⟩
    have hq2 : hubQ h 2 = 0 := by simp [hubQ, hh0]
    have h00 : hubQ 0 0 = 0 ∧ hubQ 0 1 = 0 ∧ hubQ 0 2 = 1 := by simp [hubQ]
    have hd : lineDirQ ⟨h.1 + 8, by omega⟩ 0 = hubQ h 0 ∧
        lineDirQ ⟨h.1 + 8, by omega⟩ 1 = hubQ h 1 ∧
        lineDirQ ⟨h.1 + 8, by omega⟩ 2 = -1 := by simp [lineDirQ, hge]
    rw [hq2, h00.1, h00.2.1, h00.2.2, hd.1, hd.2.1, hd.2.2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    nlinarith [sq_nonneg (hubQ h 0), sq_nonneg (hubQ h 1)]
  all_goals
    (first | obtain ⟨rfl, rfl⟩ := c3 | obtain ⟨rfl, rfl⟩ := c4 | obtain ⟨rfl, rfl⟩ := c5 |
             obtain ⟨rfl, rfl⟩ := c6 | obtain ⟨rfl, rfl⟩ := c7 | obtain ⟨rfl, rfl⟩ := c8 |
             obtain ⟨rfl, rfl⟩ := c9 | obtain ⟨rfl, rfl⟩ := c10)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hm)
    simp [hubInc, hubQ, lineDirQ, b3Pt, b3Line, b3PtZ, b3LineZ]; norm_num

private lemma usedRay_iff (h : Fin 14) (i : Fin 22) (b : Bool) :
    usedRay h i b = true ↔ ∃ h' : Fin 14, hubRayMap h h' = some (i, b) := by
  simp [usedRay]

private lemma hubRayMap_inj (h h₁ h₂ : Fin 14) (r : Fin 22 × Bool)
    (h1 : hubRayMap h h₁ = some r) (h2 : hubRayMap h h₂ = some r) : h₁ = h₂ := by
  have tag : ∀ a b : Fin 14, ∀ p, hubRayMap a b = some p →
      (a.1 = 0 ∧ p.1.1 = b.1 + 8) ∨
      (a.1 ≠ 0 ∧ ¬ (4 ≤ a.1 ∧ a.1 ≤ 7) ∧ b.1 = 0 ∧ p.1.1 = a.1 + 8) ∨
      (a.1 = 1 ∧ p.1.1 = 3 ∧ p.2 = true ∧ b.1 = 4) ∨
      (a.1 = 1 ∧ p.1.1 = 3 ∧ p.2 = false ∧ b.1 = 5) ∨
      (a.1 = 1 ∧ p.1.1 = 4 ∧ p.2 = false ∧ b.1 = 6) ∨
      (a.1 = 1 ∧ p.1.1 = 4 ∧ p.2 = true ∧ b.1 = 7) ∨
      (4 ≤ a.1 ∧ a.1 ≤ 7 ∧ b.1 = 1) := by
    intro a b p hp; dsimp only [hubRayMap] at hp
    split_ifs at hp with c1 c2 c3 c4 c5 c6 c7 c8 c9 c10
    · obtain rfl := Option.some.inj hp; exact Or.inl ⟨congrArg Fin.val c1.1, rfl⟩
    · obtain rfl := Option.some.inj hp
      have ha0 : a.1 ≠ 0 := fun e => c2.1 (Fin.ext e)
      have hnt : ¬ (4 ≤ a.1 ∧ a.1 ≤ 7) := by simpa [isThreeHub] using c2.2.1
      exact Or.inr (Or.inl ⟨ha0, hnt, congrArg Fin.val c2.2.2, rfl⟩)
    · obtain rfl := Option.some.inj hp
      exact Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val c3.1, rfl, rfl, congrArg Fin.val c3.2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [c4.1]; decide, by rw [c4.1]; decide, congrArg Fin.val c4.2⟩)))))
    · obtain rfl := Option.some.inj hp
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val c5.1, rfl, rfl, congrArg Fin.val c5.2⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [c6.1]; decide, by rw [c6.1]; decide, congrArg Fin.val c6.2⟩)))))
    · obtain rfl := Option.some.inj hp
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val c7.1, rfl, rfl, congrArg Fin.val c7.2⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [c8.1]; decide, by rw [c8.1]; decide, congrArg Fin.val c8.2⟩)))))
    · obtain rfl := Option.some.inj hp
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨congrArg Fin.val c9.1, rfl, rfl, congrArg Fin.val c9.2⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [c10.1]; decide, by rw [c10.1]; decide, congrArg Fin.val c10.2⟩)))))
  apply Fin.ext
  rcases tag h h₁ r h1 with t1 | t1 | t1 | t1 | t1 | t1 | t1 <;>
  rcases tag h h₂ r h2 with t2 | t2 | t2 | t2 | t2 | t2 | t2
  all_goals try omega
  all_goals exfalso; simp_all

private lemma card_hubInc (h : Fin 14) :
    (Finset.univ.filter fun i : Fin 22 => hubInc h i = true).card = targetHalfDeg h := by
  fin_cases h <;> decide

open scoped Classical in
private lemma deg_hub (h : Fin 14) :
    (G0.neighborFinset (.inl h)).card = 2 * targetHalfDeg h := by
  let rays := Finset.univ.filter fun r : Fin 22 × Bool => hubInc h r.1 = true
  have hrays : rays.card = 2 * targetHalfDeg h := by
    have heq : rays = (Finset.univ.filter fun i : Fin 22 => hubInc h i = true) ×ˢ Finset.univ := by
      ext ⟨i, b⟩; simp [rays]
    rw [heq, Finset.card_product, card_hubInc]; simp [Nat.mul_comm]
  rw [← hrays]
  refine Finset.card_bij (fun (v : Vert) (hv : v ∈ G0.neighborFinset (.inl h)) =>
    match v, hv with
    | .inl h', hv =>
      ((Option.isSome_iff_exists.mp ((hubAdj_iff h h').mp
        ((G0.mem_neighborFinset _ _).mp hv))).choose)
    | .inr s, _ => (s.1.2.1, s.1.2.2)) ?_ ?_ ?_
  · rintro (h' | s) hv
    · dsimp
      have hs := (Option.isSome_iff_exists.mp ((hubAdj_iff h h').mp
        ((G0.mem_neighborFinset _ _).mp hv))).choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hubRay_spec h h' _ _ hs).1⟩
    · have hadj := (G0.mem_neighborFinset _ _).mp hv
      have heq : s.1.1 = h := by
        rcases hadj with ⟨_, e⟩ | ⟨_, e⟩
        · cases e
        · exact (Sum.inl.inj e).symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ s.2.1⟩
  · rintro (h₁ | s₁) hv₁ (h₂ | s₂) hv₂ heq
    · dsimp at heq
      have hs₁ := (Option.isSome_iff_exists.mp ((hubAdj_iff h h₁).mp
        ((G0.mem_neighborFinset _ _).mp hv₁))).choose_spec
      have hs₂ := (Option.isSome_iff_exists.mp ((hubAdj_iff h h₂).mp
        ((G0.mem_neighborFinset _ _).mp hv₂))).choose_spec
      rw [heq] at hs₁
      exact congrArg Sum.inl (hubRayMap_inj h h₁ h₂ _ hs₁ hs₂)
    · dsimp at heq
      exfalso
      have hs₁ := (Option.isSome_iff_exists.mp ((hubAdj_iff h h₁).mp
        ((G0.mem_neighborFinset _ _).mp hv₁))).choose_spec
      have hh₂ : s₂.1.1 = h := by
        rcases (G0.mem_neighborFinset _ _).mp hv₂ with ⟨_, e⟩ | ⟨_, e⟩
        · cases e
        · exact (Sum.inl.inj e).symm
      rw [heq] at hs₁
      have hu : usedRay h s₂.1.2.1 s₂.1.2.2 = true :=
        (usedRay_iff h _ _).mpr ⟨h₁, hs₁⟩
      rw [← hh₂, s₂.2.2] at hu; cases hu
    · dsimp at heq
      exfalso
      have hs₂ := (Option.isSome_iff_exists.mp ((hubAdj_iff h h₂).mp
        ((G0.mem_neighborFinset _ _).mp hv₂))).choose_spec
      have hh₁ : s₁.1.1 = h := by
        rcases (G0.mem_neighborFinset _ _).mp hv₁ with ⟨_, e⟩ | ⟨_, e⟩
        · cases e
        · exact (Sum.inl.inj e).symm
      rw [← heq] at hs₂
      have hu : usedRay h s₁.1.2.1 s₁.1.2.2 = true :=
        (usedRay_iff h _ _).mpr ⟨h₂, hs₂⟩
      rw [← hh₁, s₁.2.2] at hu; cases hu
    · dsimp at heq
      have hh₁ : s₁.1.1 = h := by
        rcases (G0.mem_neighborFinset _ _).mp hv₁ with ⟨_, e⟩ | ⟨_, e⟩
        · cases e
        · exact (Sum.inl.inj e).symm
      have hh₂ : s₂.1.1 = h := by
        rcases (G0.mem_neighborFinset _ _).mp hv₂ with ⟨_, e⟩ | ⟨_, e⟩
        · cases e
        · exact (Sum.inl.inj e).symm
      congr 1; apply Subtype.ext
      rcases s₁ with ⟨⟨a₁, i₁, b₁⟩, _⟩; rcases s₂ with ⟨⟨a₂, i₂, b₂⟩, _⟩
      dsimp at hh₁ hh₂ heq
      have hi : i₁ = i₂ := (Prod.mk.inj heq).1
      have hb : b₁ = b₂ := (Prod.mk.inj heq).2
      subst hh₁ hh₂ hi hb; rfl
  · rintro ⟨i, b⟩ hr
    have hinc : hubInc h i = true := (Finset.mem_filter.mp hr).2
    by_cases hu : usedRay h i b = true
    · obtain ⟨h', hm⟩ := (usedRay_iff h i b).mp hu
      have hadj : G0.Adj (.inl h) (.inl h') := by rw [hubAdj_iff, hm]; rfl
      refine ⟨.inl h', (G0.mem_neighborFinset _ _).mpr hadj, ?_⟩
      dsimp
      have hs := (Option.isSome_iff_exists.mp ((hubAdj_iff h h').mp hadj)).choose_spec
      exact Option.some.inj (hs.symm.trans hm)
    · have huf : usedRay h i b = false := Bool.eq_false_iff.mpr hu
      let s : Stub := ⟨(h, i, b), hinc, huf⟩
      have hadj : G0.Adj (.inl h) (.inr s) := Or.inr ⟨by simp, rfl⟩
      exact ⟨.inr s, (G0.mem_neighborFinset _ _).mpr hadj, rfl⟩

/-! ### 2. 3D upper bound: `Coverable G 3 22` -/

private noncomputable def mkE {d : ℕ} (v : Fin d → ℝ) : E d :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm v

@[simp] private lemma mkE_apply {d : ℕ} (v : Fin d → ℝ) (i : Fin d) : mkE v i = v i := rfl

private noncomputable def qToE3 (v : Fin 3 → ℚ) : E 3 :=
  mkE fun k => (v k : ℝ)

private noncomputable def hubP3 (h : Fin 14) : E 3 := qToE3 (hubQ h)
private noncomputable def dirE3 (i : Fin 22) : E 3 := qToE3 (lineDirQ i)
private noncomputable def baseE3 (i : Fin 22) : E 3 := qToE3 (lineBaseQ i)

private noncomputable def line3 (i : Fin 22) : AffineSubspace ℝ (E 3) :=
  AffineSubspace.mk' (baseE3 i) (Submodule.span ℝ {dirE3 i})

private lemma hubQ_inj : Function.Injective hubQ := by
  have zcheck : ∀ a b : Fin 14, a ≠ 0 → b ≠ 0 →
      let da := 3 * b3PtZ a 0 + 4 * b3PtZ a 1 + 12 * b3PtZ a 2
      let db := 3 * b3PtZ b 0 + 4 * b3PtZ b 1 + 12 * b3PtZ b 2
      b3PtZ a 0 * db = b3PtZ b 0 * da → b3PtZ a 1 * db = b3PtZ b 1 * da → a = b := by decide
  have dnz : ∀ a : Fin 14, a ≠ 0 → (1 / 4 : ℚ) * b3Pt a 0 + (1 / 3) * b3Pt a 1 + b3Pt a 2 ≠ 0 := by
    intro a ha; fin_cases a
    · exact absurd rfl ha
    all_goals simp [b3Pt, b3PtZ]; try norm_num
  intro a b hab
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [ha, hb]
  · exfalso; have := congrFun hab 2; simp [hubQ, ha, hb] at this
  · exfalso; have := congrFun hab 2; simp [hubQ, ha, hb] at this
  · have h0 := congrFun hab 0; have h1 := congrFun hab 1
    simp only [hubQ, ha, hb, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have da := dnz a ha; have db := dnz b hb
    rw [div_eq_div_iff da db] at h0 h1
    have z0 : b3PtZ a 0 * (3 * b3PtZ b 0 + 4 * b3PtZ b 1 + 12 * b3PtZ b 2) =
        b3PtZ b 0 * (3 * b3PtZ a 0 + 4 * b3PtZ a 1 + 12 * b3PtZ a 2) := by
      have : ((b3PtZ a 0 * (3 * b3PtZ b 0 + 4 * b3PtZ b 1 + 12 * b3PtZ b 2) : ℤ) : ℚ) =
          ((b3PtZ b 0 * (3 * b3PtZ a 0 + 4 * b3PtZ a 1 + 12 * b3PtZ a 2) : ℤ) : ℚ) := by
        push_cast; dsimp [b3Pt] at h0; linarith
      exact_mod_cast this
    have z1 : b3PtZ a 1 * (3 * b3PtZ b 0 + 4 * b3PtZ b 1 + 12 * b3PtZ b 2) =
        b3PtZ b 1 * (3 * b3PtZ a 0 + 4 * b3PtZ a 1 + 12 * b3PtZ a 2) := by
      have : ((b3PtZ a 1 * (3 * b3PtZ b 0 + 4 * b3PtZ b 1 + 12 * b3PtZ b 2) : ℤ) : ℚ) =
          ((b3PtZ b 1 * (3 * b3PtZ a 0 + 4 * b3PtZ a 1 + 12 * b3PtZ a 2) : ℤ) : ℚ) := by
        push_cast; dsimp [b3Pt] at h1; linarith
      exact_mod_cast this
    exact zcheck a b ha hb z0 z1

private lemma dirE3_ne_zero (i : Fin 22) : dirE3 i ≠ 0 := by
  intro h
  have h0 : (lineDirQ i 0 : ℝ) = 0 := by simpa [dirE3, qToE3] using congrFun (congrArg (WithLp.equiv 2 _) h) 0
  have h1 : (lineDirQ i 1 : ℝ) = 0 := by simpa [dirE3, qToE3] using congrFun (congrArg (WithLp.equiv 2 _) h) 1
  have h2 : (lineDirQ i 2 : ℝ) = 0 := by simpa [dirE3, qToE3] using congrFun (congrArg (WithLp.equiv 2 _) h) 2
  have q0 : lineDirQ i 0 = 0 := by exact_mod_cast h0
  have q1 : lineDirQ i 1 = 0 := by exact_mod_cast h1
  have q2 : lineDirQ i 2 = 0 := by exact_mod_cast h2
  fin_cases i <;> simp [lineDirQ, b3Line, b3LineZ, hubQ, b3Pt, b3PtZ] at q0 q1 q2

private lemma line3_finrank (i : Fin 22) : Module.finrank ℝ (line3 i).direction = 1 := by
  rw [line3, AffineSubspace.direction_mk', finrank_span_singleton (dirE3_ne_zero i)]

private lemma mem_line3_iff (q : E 3) (i : Fin 22) :
    q ∈ line3 i ↔ ∃ t : ℝ, q = baseE3 i + t • dirE3 i := by
  rw [line3, AffineSubspace.mem_mk', Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : q - baseE3 i = t • dirE3 i := ht.symm
    exact eq_add_of_sub_eq this |>.trans (add_comm _ _)
  · rintro ⟨t, rfl⟩
    exact ⟨t, by simp⟩

private lemma add_dir_mem_line3 {q : E 3} {i : Fin 22} (hq : q ∈ line3 i) (s : ℝ) :
    q + s • dirE3 i ∈ line3 i := by
  rw [mem_line3_iff] at hq ⊢
  obtain ⟨t, rfl⟩ := hq
  exact ⟨t + s, by rw [add_smul, add_assoc]⟩

private lemma line3_eq_of_two {p q : E 3} (hpq : p ≠ q) {i j : Fin 22}
    (hpi : p ∈ line3 i) (hqi : q ∈ line3 i) (hpj : p ∈ line3 j) (hqj : q ∈ line3 j) :
    i = j := by
  have hsub : ∀ k, p ∈ line3 k → q ∈ line3 k → line3 k =
      AffineSubspace.mk' p (Submodule.span ℝ {q -ᵥ p}) := by
    intro k hpk hqk
    apply AffineSubspace.ext_of_direction_eq
    · rw [AffineSubspace.direction_mk']
      apply (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (AffineSubspace.vsub_mem_direction hqk hpk))) ?_).symm
      rw [line3_finrank, finrank_span_singleton (vsub_ne_zero.mpr hpq.symm)]
    · exact ⟨p, hpk, AffineSubspace.self_mem_mk' _ _⟩
  have hij : line3 i = line3 j := (hsub i hpi hqi).trans (hsub j hpj hqj).symm
  have hdir : Submodule.span ℝ {dirE3 i} = Submodule.span ℝ {dirE3 j} := by
    simpa [line3, AffineSubspace.direction_mk'] using congrArg AffineSubspace.direction hij
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
    (hdir ▸ Submodule.mem_span_singleton_self (dirE3 j))
  have hbase : baseE3 j ∈ line3 i := hij ▸ AffineSubspace.self_mem_mk' _ _
  rw [mem_line3_iff] at hbase
  obtain ⟨s, hs⟩ := hbase
  have hc : ∀ c : Fin 3, (lineDirQ j c : ℝ) = t * (lineDirQ i c : ℝ) := fun c => by
    simpa [dirE3, qToE3] using (congrFun (congrArg (WithLp.equiv 2 _) ht) c).symm
  have hb : ∀ c : Fin 3, (lineBaseQ j c : ℝ) = (lineBaseQ i c : ℝ) + s * (lineDirQ i c : ℝ) := fun c => by
    simpa [baseE3, dirE3, qToE3] using congrFun (congrArg (WithLp.equiv 2 _) hs) c
  by_cases hi9 : i.1 < 9 <;> by_cases hj9 : j.1 < 9
  · let ai : Fin 9 := ⟨i.1, hi9⟩
    let aj : Fin 9 := ⟨j.1, hj9⟩
    have c0 : -(b3LineZ aj 1 - (1 / 3 : ℝ) * b3LineZ aj 2) =
        t * -(b3LineZ ai 1 - (1 / 3 : ℝ) * b3LineZ ai 2) := by
      simpa [lineDirQ, hi9, hj9, b3Line, ai, aj] using hc 0
    have c1 : (b3LineZ aj 0 : ℝ) - (1 / 4 : ℝ) * b3LineZ aj 2 =
        t * ((b3LineZ ai 0 : ℝ) - (1 / 4 : ℝ) * b3LineZ ai 2) := by
      simpa [lineDirQ, hi9, hj9, b3Line, ai, aj] using hc 1
    have hcrossZ : (3 * b3LineZ aj 1 - b3LineZ aj 2) * (4 * b3LineZ ai 0 - b3LineZ ai 2) =
        (3 * b3LineZ ai 1 - b3LineZ ai 2) * (4 * b3LineZ aj 0 - b3LineZ aj 2) := by
      have hR : (((3 * b3LineZ aj 1 - b3LineZ aj 2) * (4 * b3LineZ ai 0 - b3LineZ ai 2) : ℤ) : ℝ) =
          (((3 * b3LineZ ai 1 - b3LineZ ai 2) * (4 * b3LineZ aj 0 - b3LineZ aj 2) : ℤ) : ℝ) := by
        push_cast
        have d0 : (3 * (b3LineZ aj 1 : ℝ) - b3LineZ aj 2) = t * (3 * b3LineZ ai 1 - b3LineZ ai 2) := by linarith
        have d1 : (4 * (b3LineZ aj 0 : ℝ) - b3LineZ aj 2) = t * (4 * b3LineZ ai 0 - b3LineZ ai 2) := by linarith
        rw [d0, d1]; ring
      exact_mod_cast hR
    have zpar : ∀ u v : Fin 9,
        (3 * b3LineZ v 1 - b3LineZ v 2) * (4 * b3LineZ u 0 - b3LineZ u 2) =
        (3 * b3LineZ u 1 - b3LineZ u 2) * (4 * b3LineZ v 0 - b3LineZ v 2) → u = v := by decide
    exact Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) (zpar ai aj hcrossZ))
  · exfalso; have h2 := hc 2; simp [lineDirQ, hi9, hj9] at h2
  · exfalso
    have ht0 : t = 0 := by have h2 := hc 2; simp [lineDirQ, hi9, hj9] at h2; linarith
    apply dirE3_ne_zero j; rw [← ht, ht0, zero_smul]
  · have ht1 : t = 1 := by have h2 := hc 2; simp [lineDirQ, hi9, hj9] at h2; linarith
    let h₁ : Fin 14 := ⟨i.1 - 8, by omega⟩
    let h₂ : Fin 14 := ⟨j.1 - 8, by omega⟩
    have heq : h₂ = h₁ := by
      apply hubQ_inj; ext c; fin_cases c
      · have h0 := hc 0; rw [ht1, one_mul] at h0; simp [lineDirQ, hi9, hj9] at h0; exact_mod_cast h0
      · have h1 := hc 1; rw [ht1, one_mul] at h1; simp [lineDirQ, hi9, hj9] at h1; exact_mod_cast h1
      · have hh1 : h₁ ≠ 0 := by simp [h₁, Fin.ext_iff]; omega
        have hh2 : h₂ ≠ 0 := by simp [h₂, Fin.ext_iff]; omega
        simp [hubQ, hh1, hh2]
    have : j.1 - 8 = i.1 - 8 := congrArg Fin.val heq
    exact Fin.ext (by omega)

private lemma planar_line_eq (i : Fin 9) (x y : ℚ)
    (heq : (b3Line i 0 - (1 / 4) * b3Line i 2) * x +
      (b3Line i 1 - (1 / 3) * b3Line i 2) * y + b3Line i 2 = 0) :
    ∃ t : ℚ, ∀ c : Fin 3, (![x, y, 0] : Fin 3 → ℚ) c =
      lineBaseQ ⟨i.1, by omega⟩ c + t * lineDirQ ⟨i.1, by omega⟩ c := by
  have hi : i.1 < 9 := i.2
  let A : ℚ := b3Line i 0 - (1 / 4) * b3Line i 2
  let B : ℚ := b3Line i 1 - (1 / 3) * b3Line i 2
  have hbase : A * lineBaseQ ⟨i.1, by omega⟩ 0 + B * lineBaseQ ⟨i.1, by omega⟩ 1 + b3Line i 2 = 0 := by
    dsimp [A, B, lineBaseQ, b3Line]; rw [dif_pos hi]
    fin_cases i <;> simp [b3LineZ] <;> norm_num
  have hdir : lineDirQ ⟨i.1, by omega⟩ 0 = -B ∧ lineDirQ ⟨i.1, by omega⟩ 1 = A ∧
      lineDirQ ⟨i.1, by omega⟩ 2 = 0 := by
    dsimp [A, B, lineDirQ]; rw [dif_pos hi]; exact ⟨rfl, rfl, rfl⟩
  have hbz : lineBaseQ ⟨i.1, by omega⟩ 2 = 0 := by
    dsimp [lineBaseQ]; rw [dif_pos hi]; split_ifs <;> rfl
  have hdiff : A * (x - lineBaseQ ⟨i.1, by omega⟩ 0) + B * (y - lineBaseQ ⟨i.1, by omega⟩ 1) = 0 := by
    dsimp only [A, B] at hbase ⊢; linarith
  have hAB : A ≠ 0 ∨ B ≠ 0 := by dsimp [A, B, b3Line]; fin_cases i <;> simp [b3LineZ]
  rcases hAB with hA | hB
  · refine ⟨(y - lineBaseQ ⟨i.1, by omega⟩ 1) / A, fun c => ?_⟩
    fin_cases c
    · change x = lineBaseQ ⟨i.1, by omega⟩ 0 + (y - lineBaseQ ⟨i.1, by omega⟩ 1) / A * lineDirQ ⟨i.1, by omega⟩ 0
      rw [hdir.1]
      have : A * (lineBaseQ ⟨i.1, by omega⟩ 0 + (y - lineBaseQ ⟨i.1, by omega⟩ 1) / A * -B) = A * x := by
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hA]; linarith
      exact (mul_left_cancel₀ hA this).symm
    · change y = lineBaseQ ⟨i.1, by omega⟩ 1 + (y - lineBaseQ ⟨i.1, by omega⟩ 1) / A * lineDirQ ⟨i.1, by omega⟩ 1
      rw [hdir.2.1, div_mul_cancel₀ _ hA, add_sub_cancel]
    · change (0 : ℚ) = lineBaseQ ⟨i.1, by omega⟩ 2 + (y - lineBaseQ ⟨i.1, by omega⟩ 1) / A * lineDirQ ⟨i.1, by omega⟩ 2
      rw [hbz, hdir.2.2]; ring
  · refine ⟨-(x - lineBaseQ ⟨i.1, by omega⟩ 0) / B, fun c => ?_⟩
    fin_cases c
    · change x = lineBaseQ ⟨i.1, by omega⟩ 0 + -(x - lineBaseQ ⟨i.1, by omega⟩ 0) / B * lineDirQ ⟨i.1, by omega⟩ 0
      rw [hdir.1]
      have : -(x - lineBaseQ ⟨i.1, by omega⟩ 0) / B * -B = x - lineBaseQ ⟨i.1, by omega⟩ 0 := by
        field_simp [hB]
      rw [this, add_sub_cancel]
    · change y = lineBaseQ ⟨i.1, by omega⟩ 1 + -(x - lineBaseQ ⟨i.1, by omega⟩ 0) / B * lineDirQ ⟨i.1, by omega⟩ 1
      rw [hdir.2.1]
      have : B * (lineBaseQ ⟨i.1, by omega⟩ 1 + -(x - lineBaseQ ⟨i.1, by omega⟩ 0) / B * A) = B * y := by
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hB]; linarith
      exact (mul_left_cancel₀ hB this).symm
    · change (0 : ℚ) = lineBaseQ ⟨i.1, by omega⟩ 2 + -(x - lineBaseQ ⟨i.1, by omega⟩ 0) / B * lineDirQ ⟨i.1, by omega⟩ 2
      rw [hbz, hdir.2.2]; ring

private lemma hubP3_mem_line3 (h : Fin 14) (i : Fin 22) (hinc : hubInc h i = true) :
    hubP3 h ∈ line3 i := by
  rw [mem_line3_iff]
  have hex : ∃ t : ℚ, ∀ c : Fin 3, hubQ h c = lineBaseQ i c + t * lineDirQ i c := by
    by_cases hi : i.1 < 9
    · have hh : h ≠ 0 := by intro r; subst r; simp [hubInc, hi] at hinc
      let a : Fin 9 := ⟨i.1, hi⟩
      have hdotZ : b3LineZ a 0 * b3PtZ h 0 + b3LineZ a 1 * b3PtZ h 1 + b3LineZ a 2 * b3PtZ h 2 = 0 := by
        simpa [hubInc, hi, hh, a] using hinc
      have hdot : b3Line a 0 * b3Pt h 0 + b3Line a 1 * b3Pt h 1 + b3Line a 2 * b3Pt h 2 = 0 := by
        dsimp [b3Line, b3Pt]; exact_mod_cast hdotZ
      let d : ℚ := (1 / 4) * b3Pt h 0 + (1 / 3) * b3Pt h 1 + b3Pt h 2
      have hd : d ≠ 0 := by
        dsimp [d, b3Pt]; fin_cases h
        · exact absurd rfl hh
        all_goals simp [b3PtZ]; try norm_num
      have heq : (b3Line a 0 - (1 / 4) * b3Line a 2) * (b3Pt h 0 / d) +
          (b3Line a 1 - (1 / 3) * b3Line a 2) * (b3Pt h 1 / d) + b3Line a 2 = 0 := by
        field_simp [hd]; dsimp [d]; linarith
      obtain ⟨t, ht⟩ := planar_line_eq a (b3Pt h 0 / d) (b3Pt h 1 / d) heq
      exact ⟨t, fun c => by simpa [hubQ, hh, d, a] using ht c⟩
    · have hor : h = 0 ∨ h.1 = i.1 - 8 := by simpa [hubInc, hi] using hinc
      rcases hor with rfl | hhi
      · exact ⟨0, fun c => by fin_cases c <;> simp [hubQ, lineBaseQ, lineDirQ, hi]⟩
      · refine ⟨1, fun c => ?_⟩
        have hfin : (⟨i.1 - 8, by omega⟩ : Fin 14) = h := Fin.ext hhi.symm
        have hh : h ≠ 0 := by intro r; subst r; omega
        fin_cases c <;> simp [hubQ, hh, lineBaseQ, lineDirQ, hi, hfin]
  obtain ⟨t, ht⟩ := hex
  refine ⟨(t : ℝ), ?_⟩
  ext c
  simp only [hubP3, baseE3, dirE3, qToE3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkE_apply]
  exact_mod_cast ht c

private lemma hubP3_inj : Function.Injective hubP3 := by
  intro h₁ h₂ heq
  apply hubQ_inj; ext c
  have : (hubQ h₁ c : ℝ) = (hubQ h₂ c : ℝ) := by
    simpa [hubP3, qToE3] using congrFun (congrArg (WithLp.equiv 2 _) heq) c
  exact_mod_cast this

private lemma hubRay_vec (h h' : Fin 14) (i : Fin 22) (b : Bool)
    (hm : hubRayMap h h' = some (i, b)) :
    ∃ t : ℝ, 0 < t ∧ hubP3 h' = hubP3 h + (t * (if b then 1 else -1)) • dirE3 i := by
  obtain ⟨hinc, hinc', hpos⟩ := hubRay_spec h h' i b hm
  obtain ⟨s₁, hs₁⟩ := (mem_line3_iff _ _).mp (hubP3_mem_line3 h i hinc)
  obtain ⟨s₂, hs₂⟩ := (mem_line3_iff _ _).mp (hubP3_mem_line3 h' i hinc')
  let sgn : ℝ := if b then 1 else -1
  have hsub : hubP3 h' - hubP3 h = (s₂ - s₁) • dirE3 i := by
    rw [hs₁, hs₂]; ext c; simp; ring
  have hposR : (0 : ℝ) < sgn * ∑ c : Fin 3, (hubP3 h' c - hubP3 h c) * dirE3 i c := by
    simp only [Fin.sum_univ_three, hubP3, dirE3, qToE3, mkE_apply, sgn]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hpos ⊢
    · exact_mod_cast hpos
    · exact_mod_cast hpos
  have hsq : ∑ c : Fin 3, (hubP3 h' c - hubP3 h c) * dirE3 i c =
      (s₂ - s₁) * ∑ c : Fin 3, (dirE3 i c) ^ 2 := by
    have : ∀ c, hubP3 h' c - hubP3 h c = (s₂ - s₁) * dirE3 i c := fun c => by
      simpa using congrFun (congrArg (WithLp.equiv 2 _) hsub) c
    simp only [this, Fin.sum_univ_three]; ring
  have hd2 : 0 < ∑ c : Fin 3, (dirE3 i c) ^ 2 := by
    by_contra hle; push Not at hle
    simp only [Fin.sum_univ_three] at hle
    have c0 : dirE3 i 0 = 0 := by nlinarith [sq_nonneg (dirE3 i 0), sq_nonneg (dirE3 i 1), sq_nonneg (dirE3 i 2)]
    have c1 : dirE3 i 1 = 0 := by nlinarith [sq_nonneg (dirE3 i 0), sq_nonneg (dirE3 i 1), sq_nonneg (dirE3 i 2)]
    have c2 : dirE3 i 2 = 0 := by nlinarith [sq_nonneg (dirE3 i 0), sq_nonneg (dirE3 i 1), sq_nonneg (dirE3 i 2)]
    apply dirE3_ne_zero i; ext c; fin_cases c <;> assumption
  rw [hsq, ← mul_assoc] at hposR
  have ht : 0 < sgn * (s₂ - s₁) := pos_of_mul_pos_left hposR hd2.le
  refine ⟨sgn * (s₂ - s₁), ht, ?_⟩
  have hsgn2 : sgn * (s₂ - s₁) * sgn = s₂ - s₁ := by
    cases b <;> simp [sgn]
  rw [hsgn2, ← hsub, add_sub_cancel]

/-- Two distinct hub-to-hub edges intersect only at a common endpoint, and no non-endpoint hub
lies on a hub-to-hub edge. -/
private lemma hubP3_not_mem_seg (w u v : Fin 14) (hadj : G0.Adj (.inl u) (.inl v))
    (hwu : w ≠ u) (hwv : w ≠ v) :
    hubP3 w ∉ segment ℝ (hubP3 u) (hubP3 v) := by
  rintro ⟨a, b, ha, hb, hab, heq⟩
  have hc : ∀ c : Fin 3, a * (hubQ u c : ℝ) + b * (hubQ v c : ℝ) = (hubQ w c : ℝ) := fun c => by
    simpa [hubP3, qToE3] using congrFun (congrArg (WithLp.equiv 2 _) heq) c
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  have hkind : (u = 0 ∧ v ≠ 0 ∧ ¬ isThreeHub v) ∨ (v = 0 ∧ u ≠ 0 ∧ ¬ isThreeHub u) ∨
      (u = 1 ∧ isThreeHub v) ∨ (v = 1 ∧ isThreeHub u) := by
    rcases hadj with ⟨hu0, he⟩ | ⟨hv0, he⟩
    · have hu : u ≠ 0 := fun r => hu0 (by rw [r])
      have hv : v = hubParent u := Sum.inl.inj he
      dsimp [hubParent] at hv; rw [if_neg hu] at hv
      by_cases ht : isThreeHub u
      · rw [if_pos ht] at hv; exact Or.inr (Or.inr (Or.inr ⟨hv, ht⟩))
      · rw [if_neg ht] at hv; exact Or.inr (Or.inl ⟨hv, hu, ht⟩)
    · have hv : v ≠ 0 := fun r => hv0 (by rw [r])
      have hu : u = hubParent v := Sum.inl.inj he
      dsimp [hubParent] at hu; rw [if_neg hv] at hu
      by_cases ht : isThreeHub v
      · rw [if_pos ht] at hu; exact Or.inr (Or.inr (Or.inl ⟨hu, ht⟩))
      · rw [if_neg ht] at hu; exact Or.inl ⟨hu, hv, ht⟩
  have stepCone : ∀ (x : Fin 14), x ≠ 0 → w ≠ 0 → w ≠ x →
      ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
      (∀ c : Fin 3, s * (hubQ 0 c : ℝ) + t * (hubQ x c : ℝ) = (hubQ w c : ℝ)) → False := by
    intro x hx hw0 hwx s t _ _ hst hcc
    have hz := hcc 2
    simp [hubQ, hx, hw0] at hz
    have ht1 : t = 1 := by linarith
    apply hwx; apply hubP3_inj; ext c
    have := hcc c; rw [hz, ht1] at this; simpa [hubP3, qToE3] using this.symm
  have stepCross : ∀ (x : Fin 14), isThreeHub x = true → w ≠ 1 → w ≠ x →
      ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t → s + t = 1 →
      (∀ c : Fin 3, s * (hubQ 1 c : ℝ) + t * (hubQ x c : ℝ) = (hubQ w c : ℝ)) → False := by
    intro x hx hw1 hwx s t hs ht hst hcc
    have cx := hcc 0; have cy := hcc 1; have cz := hcc 2
    have h10 : hubQ 1 0 = 0 := by simp [hubQ, b3Pt, b3PtZ]
    have h11 : hubQ 1 1 = 0 := by simp [hubQ, b3Pt, b3PtZ]
    have h12 : hubQ 1 2 = 0 := by simp [hubQ, b3Pt, b3PtZ]
    rw [h10] at cx; rw [h11] at cy; rw [h12] at cz
    simp only [Rat.cast_zero, mul_zero, zero_add] at cx cy cz
    have ht1 : t ≤ 1 := by linarith
    revert cx cy cz hw1 hwx hx
    fin_cases x <;> simp [isThreeHub]
    all_goals fin_cases w <;> simp [hubQ, b3Pt, b3PtZ] <;> norm_num <;> intros <;> linarith
  rcases hkind with ⟨rfl, hv0, _⟩ | ⟨rfl, hu0, _⟩ | ⟨rfl, hvt⟩ | ⟨rfl, hut⟩
  · exact stepCone v hv0 hwu hwv a b ha hb hab hc
  · exact stepCone u hu0 hwv hwu b a hb ha (by linarith) (fun c => by linarith [hc c])
  · exact stepCross v hvt hwu hwv a b ha hb hab hc
  · exact stepCross u hut hwv hwu b a hb ha (by linarith) (fun c => by linarith [hc c])

private lemma hub_edges_disjoint (u v x y : Fin 14)
    (huv : G0.Adj (.inl u) (.inl v)) (hxy : G0.Adj (.inl x) (.inl y))
    (hne : s(u, v) ≠ s(x, y))
    {z : E 3} (hz : z ∈ segment ℝ (hubP3 u) (hubP3 v) ∩ segment ℝ (hubP3 x) (hubP3 y)) :
    ∃ w : Fin 14, (w = u ∨ w = v) ∧ (w = x ∨ w = y) ∧ z = hubP3 w := by
  have normEdge : ∀ a b : Fin 14, G0.Adj (.inl a) (.inl b) →
      (∃ c, c ≠ 0 ∧ ¬ isThreeHub c ∧ s(a, b) = s(0, c)) ∨
      (∃ c, isThreeHub c = true ∧ s(a, b) = s(1, c)) := by
    intro a b h
    rcases h with ⟨ha0, he⟩ | ⟨hb0, he⟩
    · have ha : a ≠ 0 := fun r => ha0 (by rw [r])
      have hb : b = hubParent a := Sum.inl.inj he
      dsimp [hubParent] at hb; rw [if_neg ha] at hb
      by_cases ht : isThreeHub a
      · rw [if_pos ht] at hb; subst hb; exact Or.inr ⟨a, ht, Sym2.eq_swap⟩
      · rw [if_neg ht] at hb; subst hb; exact Or.inl ⟨a, ha, ht, Sym2.eq_swap⟩
    · have hb : b ≠ 0 := fun r => hb0 (by rw [r])
      have ha : a = hubParent b := Sum.inl.inj he
      dsimp [hubParent] at ha; rw [if_neg hb] at ha
      by_cases ht : isThreeHub b
      · rw [if_pos ht] at ha; subst ha; exact Or.inr ⟨b, ht, rfl⟩
      · rw [if_neg ht] at ha; subst ha; exact Or.inl ⟨b, hb, ht, rfl⟩
  have segSym : ∀ a b c d : Fin 14, s(a, b) = s(c, d) →
      segment ℝ (hubP3 a) (hubP3 b) = segment ℝ (hubP3 c) (hubP3 d) := by
    intro a b c d h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact segment_symm ℝ _ _
  have memSym : ∀ w a b c d : Fin 14, s(a, b) = s(c, d) → (w = c ∨ w = d) → (w = a ∨ w = b) := by
    intro w a b c d h hw
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hw
    · exact hw.symm
  rcases normEdge u v huv with ⟨c₁, hc₁0, hc₁t, he₁⟩ | ⟨c₁, hc₁t, he₁⟩ <;>
  rcases normEdge x y hxy with ⟨c₂, hc₂0, hc₂t, he₂⟩ | ⟨c₂, hc₂t, he₂⟩
  · -- Cone (0, c₁) vs Cone (0, c₂)
    have hcne : c₁ ≠ c₂ := fun r => hne (he₁.trans (r ▸ he₂.symm))
    obtain ⟨a₁, b₁, ha₁, hb₁, hab₁, hz₁⟩ := (segSym u v 0 c₁ he₁ ▸ hz.1)
    obtain ⟨a₂, b₂, ha₂, hb₂, hab₂, hz₂⟩ := (segSym x y 0 c₂ he₂ ▸ hz.2)
    have haeq : a₁ = a₂ := by
      have z1 : z 2 = a₁ := by
        have := congrFun (congrArg (WithLp.equiv 2 _) hz₁) 2
        simp [hubP3, qToE3, hubQ, hc₁0] at this; linarith
      have z2 : z 2 = a₂ := by
        have := congrFun (congrArg (WithLp.equiv 2 _) hz₂) 2
        simp [hubP3, qToE3, hubQ, hc₂0] at this; linarith
      linarith
    have hbeq : b₁ = b₂ := by linarith
    by_cases hb0 : b₁ = 0
    · have ha1 : a₁ = 1 := by linarith
      refine ⟨0, memSym 0 u v 0 c₁ he₁ (Or.inl rfl), memSym 0 x y 0 c₂ he₂ (Or.inl rfl), ?_⟩
      rw [← hz₁, ha1, hb0]; simp
    · exfalso; apply hcne; apply hubP3_inj
      have : b₁ • hubP3 c₁ = b₁ • hubP3 c₂ := by
        have e : a₁ • hubP3 0 + b₁ • hubP3 c₁ = a₁ • hubP3 0 + b₁ • hubP3 c₂ := by
          rw [hz₁, haeq, hbeq, hz₂]
        exact add_left_cancel e
      exact smul_right_injective _ hb0 this
  · -- Cone (0, c₁) vs Cross (1, c₂)
    obtain ⟨a₁, b₁, _, _, hab₁, hz₁⟩ := (segSym u v 0 c₁ he₁ ▸ hz.1)
    have hz2_seg : z ∈ segment ℝ (hubP3 1) (hubP3 c₂) := segSym x y 1 c₂ he₂ ▸ hz.2
    rcases hz2_seg with ⟨a₂, b₂, _, _, _, hz₂⟩
    have hc₂0 : c₂ ≠ 0 := by intro r; subst r; simp [isThreeHub] at hc₂t
    have hz_z : z 2 = 0 := by
      have := congrFun (congrArg (WithLp.equiv 2 _) hz₂) 2
      simp [hubP3, qToE3, hubQ, hc₂0] at this; linarith
    have ha0 : a₁ = 0 := by
      have := congrFun (congrArg (WithLp.equiv 2 _) hz₁) 2
      simp [hubP3, qToE3, hubQ, hc₁0, hz_z] at this; linarith
    have hb1 : b₁ = 1 := by linarith
    have hzc : z = hubP3 c₁ := by rw [← hz₁, ha0, hb1]; simp
    by_cases hc1 : c₁ = 1
    · subst hc1
      exact ⟨1, memSym 1 u v 0 1 he₁ (Or.inr rfl), memSym 1 x y 1 c₂ he₂ (Or.inl rfl), hzc⟩
    · exfalso
      have hc12 : c₁ ≠ c₂ := fun r => hc₁t (r ▸ hc₂t)
      have hadj2 : G0.Adj (.inl 1) (.inl c₂) :=
        Or.inr ⟨by simp [hc₂0], by simp [vParent, hubParent, hc₂0, hc₂t]⟩
      have hseg2 : z ∈ segment ℝ (hubP3 1) (hubP3 c₂) := segSym x y 1 c₂ he₂ ▸ hz.2
      exact hubP3_not_mem_seg c₁ 1 c₂ hadj2 hc1 hc12 (hzc ▸ hseg2)
  · -- Cross (1, c₁) vs Cone (0, c₂)
    obtain ⟨a₂, b₂, _, _, hab₂, hz₂⟩ := (segSym x y 0 c₂ he₂ ▸ hz.2)
    have hz1_seg : z ∈ segment ℝ (hubP3 1) (hubP3 c₁) := segSym u v 1 c₁ he₁ ▸ hz.1
    rcases hz1_seg with ⟨a₁, b₁, _, _, _, hz₁⟩
    have hc₁0 : c₁ ≠ 0 := by intro r; subst r; simp [isThreeHub] at hc₁t
    have hz_z : z 2 = 0 := by
      have := congrFun (congrArg (WithLp.equiv 2 _) hz₁) 2
      simp [hubP3, qToE3, hubQ, hc₁0] at this; linarith
    have ha0 : a₂ = 0 := by
      have := congrFun (congrArg (WithLp.equiv 2 _) hz₂) 2
      simp [hubP3, qToE3, hubQ, hc₂0, hz_z] at this; linarith
    have hb1 : b₂ = 1 := by linarith
    have hzc : z = hubP3 c₂ := by rw [← hz₂, ha0, hb1]; simp
    by_cases hc2 : c₂ = 1
    · subst hc2
      exact ⟨1, memSym 1 u v 1 c₁ he₁ (Or.inl rfl), memSym 1 x y 0 1 he₂ (Or.inr rfl), hzc⟩
    · exfalso
      have hc21 : c₂ ≠ c₁ := fun r => hc₂t (r ▸ hc₁t)
      have hadj1 : G0.Adj (.inl 1) (.inl c₁) :=
        Or.inr ⟨by simp [hc₁0], by simp [vParent, hubParent, hc₁0, hc₁t]⟩
      have hseg1 : z ∈ segment ℝ (hubP3 1) (hubP3 c₁) := segSym u v 1 c₁ he₁ ▸ hz.1
      exact hubP3_not_mem_seg c₂ 1 c₁ hadj1 hc2 hc21 (hzc ▸ hseg1)
  · -- Cross (1, c₁) vs Cross (1, c₂)
    have hcne : c₁ ≠ c₂ := fun r => hne (he₁.trans (r ▸ he₂.symm))
    obtain ⟨a₁, b₁, _, hb₁, _, hz₁⟩ := (segSym u v 1 c₁ he₁ ▸ hz.1)
    obtain ⟨a₂, b₂, _, hb₂, _, hz₂⟩ := (segSym x y 1 c₂ he₂ ▸ hz.2)
    have h1zero : hubP3 1 = 0 := by ext c; fin_cases c <;> simp [hubP3, qToE3, hubQ, b3Pt, b3PtZ]
    rw [h1zero, smul_zero, zero_add] at hz₁ hz₂
    have hb0 : b₁ = 0 := by
      have e0 : b₁ * (hubQ c₁ 0 : ℝ) = b₂ * (hubQ c₂ 0 : ℝ) := by
        have := congrFun (congrArg (WithLp.equiv 2 _) (hz₁.trans hz₂.symm)) 0
        simpa [hubP3, qToE3] using this
      have e1 : b₁ * (hubQ c₁ 1 : ℝ) = b₂ * (hubQ c₂ 1 : ℝ) := by
        have := congrFun (congrArg (WithLp.equiv 2 _) (hz₁.trans hz₂.symm)) 1
        simpa [hubP3, qToE3] using this
      revert e0 e1 hcne hc₁t hc₂t
      fin_cases c₁ <;> simp only [isThreeHub, decide_eq_true_eq]
      all_goals intro hc1; try omega
      all_goals fin_cases c₂ <;> dsimp [isThreeHub]
      all_goals intro hc2 hne'; try omega
      all_goals simp [hubQ, b3Pt, b3PtZ] at hne' ⊢; norm_num; intros; linarith
    refine ⟨1, memSym 1 u v 1 c₁ he₁ (Or.inl rfl), memSym 1 x y 1 c₂ he₂ (Or.inl rfl), ?_⟩
    rw [← hz₁, hb0, zero_smul, h1zero]

/-- Positive safety radius strictly smaller than a third of the distance from every hub
to every other hub and to every non-incident hub-to-hub edge. -/
private lemma exists_stubEps :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ h₁ h₂ : Fin 14, h₁ ≠ h₂ → 3 * ε ≤ dist (hubP3 h₁) (hubP3 h₂)) ∧
      (∀ h u v : Fin 14, G0.Adj (.inl u) (.inl v) → h ≠ u → h ≠ v →
        ∀ z ∈ segment ℝ (hubP3 u) (hubP3 v), 3 * ε ≤ dist (hubP3 h) z) := by
  classical
  have segClosed : ∀ u v : Fin 14, IsClosed (segment ℝ (hubP3 u) (hubP3 v)) := fun u v => by
    rw [segment_eq_image ℝ (hubP3 u) (hubP3 v)]
    exact (isCompact_Icc.image (by continuity)).isClosed
  let f1 : Fin 14 × Fin 14 → ℝ := fun p =>
    if p.1 ≠ p.2 then dist (hubP3 p.1) (hubP3 p.2) else 1
  have hf1 : ∀ p, 0 < f1 p := fun p => by
    by_cases h : p.1 ≠ p.2
    · simp only [f1, if_pos h]; exact dist_pos.mpr (hubP3_inj.ne h)
    · simp only [f1, if_neg h]; norm_num
  let f2 : Fin 14 × Fin 14 × Fin 14 → ℝ := fun q =>
    if (hubRayMap q.2.1 q.2.2).isSome ∧ q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 then
      Metric.infDist (hubP3 q.1) (segment ℝ (hubP3 q.2.1) (hubP3 q.2.2))
    else 1
  have hf2 : ∀ q, 0 < f2 q := fun q => by
    dsimp [f2]; split_ifs with h
    · have hadj : G0.Adj (.inl q.2.1) (.inl q.2.2) := (hubAdj_iff _ _).mpr h.1
      have hne : (segment ℝ (hubP3 q.2.1) (hubP3 q.2.2)).Nonempty :=
        ⟨hubP3 q.2.1, left_mem_segment ℝ _ _⟩
      exact ((segClosed _ _).notMem_iff_infDist_pos hne).mp
        (hubP3_not_mem_seg q.1 q.2.1 q.2.2 hadj h.2.1 h.2.2)
    · norm_num
  let S1 : Finset ℝ := Finset.univ.image f1
  let S2 : Finset ℝ := Finset.univ.image f2
  have h1ne : S1.Nonempty := ⟨f1 (0, 0), Finset.mem_image_of_mem f1 (Finset.mem_univ _)⟩
  have h2ne : S2.Nonempty := ⟨f2 (0, 0, 0), Finset.mem_image_of_mem f2 (Finset.mem_univ _)⟩
  let m := min (S1.min' h1ne) (S2.min' h2ne)
  have hm1_pos : 0 < S1.min' h1ne := by
    obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (Finset.min'_mem S1 h1ne); rw [← hp]; exact hf1 p
  have hm2_pos : 0 < S2.min' h2ne := by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp (Finset.min'_mem S2 h2ne); rw [← hq]; exact hf2 q
  refine ⟨m / 3, div_pos (lt_min hm1_pos hm2_pos) (by norm_num), ?_, ?_⟩
  · intro h₁ h₂ hne
    have hle : m ≤ f1 (h₁, h₂) := (min_le_left _ _).trans
      (Finset.min'_le S1 _ (Finset.mem_image_of_mem f1 (Finset.mem_univ (h₁, h₂))))
    simp only [f1, ne_eq, hne, not_false_eq_true, ↓reduceIte] at hle; linarith
  · intro h u v hadj hhu hhv z hz
    have hle : m ≤ f2 (h, u, v) := (min_le_right _ _).trans
      (Finset.min'_le S2 _ (Finset.mem_image_of_mem f2 (Finset.mem_univ (h, u, v))))
    have hs : (hubRayMap u v).isSome = true := (hubAdj_iff u v).mp hadj
    simp only [f2, hs, ne_eq, hhu, hhv, not_false_eq_true, and_self, ↓reduceIte] at hle
    have hzd : Metric.infDist (hubP3 h) (segment ℝ (hubP3 u) (hubP3 v)) ≤ dist (hubP3 h) z :=
      Metric.infDist_le_dist_of_mem hz
    linarith

private lemma coverable_3_22 {n : ℕ} (e : Vert ≃ Fin n) :
    Coverable (G0.map e.toEmbedding) 3 22 := by
  obtain ⟨ε, hε, hhub_sep, hedge_sep⟩ := exists_stubEps
  let p0 : Vert → E 3
    | .inl h => hubP3 h
    | .inr s =>
      let sgn : ℝ := if s.1.2.2 then 1 else -1
      let d := dirE3 s.1.2.1
      hubP3 s.1.1 + ((ε / ‖d‖) * sgn) • d
  have stub_dist : ∀ s : Stub, dist (hubP3 s.1.1) (p0 (.inr s)) = ε := by
    intro s
    have hd : ‖dirE3 s.1.2.1‖ ≠ 0 := norm_ne_zero_iff.mpr (dirE3_ne_zero s.1.2.1)
    have hsgn : |if s.1.2.2 then (1 : ℝ) else -1| = 1 := by cases s.1.2.2 <;> norm_num
    rw [dist_comm, dist_eq_norm]
    simp only [p0, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hsgn, mul_one,
      abs_of_pos (div_pos hε (norm_pos_iff.mpr (dirE3_ne_zero _))), div_mul_cancel₀ _ hd]
  have stub_seg_dist : ∀ (s : Stub) {z : E 3},
      z ∈ segment ℝ (hubP3 s.1.1) (p0 (.inr s)) → dist (hubP3 s.1.1) z ≤ ε := by
    intro s z ⟨a, b, ha, hb, hab, hz⟩
    rw [← hz, dist_comm, dist_eq_norm]
    have : a • hubP3 s.1.1 + b • p0 (.inr s) - hubP3 s.1.1 =
        b • (p0 (.inr s) - hubP3 s.1.1) := by
      calc a • hubP3 s.1.1 + b • p0 (.inr s) - hubP3 s.1.1
          = (a + b - 1) • hubP3 s.1.1 + b • (p0 (.inr s) - hubP3 s.1.1) := by module
        _ = b • (p0 (.inr s) - hubP3 s.1.1) := by rw [hab]; simp
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb, ← dist_eq_norm, dist_comm,
      stub_dist]
    have hb1 : b ≤ 1 := by linarith
    nlinarith
  have same_hub_inter : ∀ (h : Fin 14) (v₁ v₂ : Vert),
      G0.Adj (.inl h) v₁ → G0.Adj (.inl h) v₂ → v₁ ≠ v₂ →
      ∀ {z : E 3}, z ∈ segment ℝ (hubP3 h) (p0 v₁) ∩ segment ℝ (hubP3 h) (p0 v₂) →
      z = hubP3 h := by
    intro h v₁ v₂ h1 h2 hne z ⟨hz1, hz2⟩
    have rayOf : ∀ v, G0.Adj (.inl h) v →
        ∃ (i : Fin 22) (b : Bool) (t : ℝ), hubInc h i = true ∧ 0 < t ∧
          p0 v = hubP3 h + (t * (if b then 1 else -1)) • dirE3 i ∧
          ((∃ h', v = .inl h' ∧ hubRayMap h h' = some (i, b)) ∨
           (∃ s : Stub, v = .inr s ∧ s.1 = (h, i, b))) := by
      rintro (h' | s) hv
      · obtain ⟨⟨i, b⟩, hm⟩ := Option.isSome_iff_exists.mp ((hubAdj_iff h h').mp hv)
        obtain ⟨t, ht, hvec⟩ := hubRay_vec h h' i b hm
        exact ⟨i, b, t, (hubRay_spec h h' i b hm).1, ht, hvec, Or.inl ⟨h', rfl, hm⟩⟩
      · have hs : s.1.1 = h := by
          rcases hv with ⟨_, r⟩ | ⟨_, r⟩
          · cases r
          · exact (Sum.inl.inj r).symm
        refine ⟨s.1.2.1, s.1.2.2, ε / ‖dirE3 s.1.2.1‖, hs ▸ s.2.1,
          div_pos hε (norm_pos_iff.mpr (dirE3_ne_zero _)), ?_,
          Or.inr ⟨s, rfl, by rcases s with ⟨⟨a, i, b⟩, _⟩; dsimp at hs ⊢; rw [hs]⟩⟩
        dsimp [p0]; rw [hs]
    obtain ⟨i₁, b₁, t₁, hinc₁, ht₁, hp₁, hsrc₁⟩ := rayOf v₁ h1
    obtain ⟨i₂, b₂, t₂, hinc₂, ht₂, hp₂, hsrc₂⟩ := rayOf v₂ h2
    have hrb_ne : (i₁, b₁) ≠ (i₂, b₂) := by
      intro heq
      have hi : i₁ = i₂ := (Prod.mk.inj heq).1
      have hb : b₁ = b₂ := (Prod.mk.inj heq).2
      subst hi hb
      apply hne
      rcases hsrc₁ with ⟨h₁, rfl, hm₁⟩ | ⟨s₁, rfl, hs₁⟩ <;>
      rcases hsrc₂ with ⟨h₂, rfl, hm₂⟩ | ⟨s₂, rfl, hs₂⟩
      · exact congrArg Sum.inl (hubRayMap_inj h h₁ h₂ _ hm₁ hm₂)
      · exfalso
        have hu := (usedRay_iff h i₁ b₁).mpr ⟨h₁, hm₁⟩
        have huf : usedRay h i₁ b₁ = false := by
          have := s₂.2.2; rw [hs₂] at this; exact this
        rw [huf] at hu; cases hu
      · exfalso
        have hu := (usedRay_iff h i₁ b₁).mpr ⟨h₂, hm₂⟩
        have huf : usedRay h i₁ b₁ = false := by
          have := s₁.2.2; rw [hs₁] at this; exact this
        rw [huf] at hu; cases hu
      · exact congrArg Sum.inr (Subtype.ext (hs₁.trans hs₂.symm))
    have segParam : ∀ (i : Fin 22) (b : Bool) (t : ℝ) {w : E 3},
        w = hubP3 h + (t * (if b then 1 else -1)) • dirE3 i →
        z ∈ segment ℝ (hubP3 h) w →
        ∃ β : ℝ, 0 ≤ β ∧ z = hubP3 h + (β * (t * (if b then 1 else -1))) • dirE3 i := by
      intro i b t w hw ⟨α, β, _, hβ, hαβ, hz⟩
      refine ⟨β, hβ, ?_⟩
      rw [← hz, hw, smul_add, ← add_assoc, ← add_smul, hαβ, one_smul, smul_smul]
    obtain ⟨β₁, hβ₁, hz₁⟩ := segParam i₁ b₁ t₁ hp₁ hz1
    obtain ⟨β₂, hβ₂, hz₂⟩ := segParam i₂ b₂ t₂ hp₂ hz2
    by_cases hi : i₁ = i₂
    · subst hi
      have hb : b₁ ≠ b₂ := fun r => hrb_ne (by rw [r])
      have hsc : β₁ * (t₁ * (if b₁ then 1 else -1)) = β₂ * (t₂ * (if b₂ then 1 else -1)) :=
        smul_left_injective ℝ (dirE3_ne_zero i₁) (add_left_cancel (hz₁.symm.trans hz₂))
      have hβ0 : β₁ = 0 := by
        cases b₁ <;> cases b₂
        · exact absurd rfl hb
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg] at hsc; nlinarith
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg] at hsc; nlinarith
        · exact absurd rfl hb
      rw [hz₁, hβ0]; simp
    · by_contra hzh
      have hz_i₁ : z ∈ line3 i₁ := hz₁ ▸ add_dir_mem_line3 (hubP3_mem_line3 h i₁ hinc₁) _
      have hz_i₂ : z ∈ line3 i₂ := hz₂ ▸ add_dir_mem_line3 (hubP3_mem_line3 h i₂ hinc₂) _
      exact hi (line3_eq_of_two (Ne.symm hzh)
        (hubP3_mem_line3 h i₁ hinc₁) hz_i₁ (hubP3_mem_line3 h i₂ hinc₂) hz_i₂)
  have hp0_inj : Function.Injective p0 := by
    rintro (h₁ | s₁) (h₂ | s₂) heq
    · exact congrArg Sum.inl (hubP3_inj heq)
    · exfalso
      by_cases hh : h₁ = s₂.1.1
      · subst hh; have := stub_dist s₂; rw [← heq, dist_self] at this; linarith
      · have hsep := hhub_sep h₁ s₂.1.1 hh
        have hd := stub_dist s₂; rw [← heq, dist_comm] at hd; linarith
    · exfalso
      by_cases hh : s₁.1.1 = h₂
      · subst hh; have := stub_dist s₁; rw [heq, dist_self] at this; linarith
      · have hsep := hhub_sep s₁.1.1 h₂ hh
        have hd := stub_dist s₁; rw [heq] at hd; linarith
    · by_cases hh : s₁.1.1 = s₂.1.1
      · by_contra hne
        have hadj₁ : G0.Adj (.inl s₁.1.1) (.inr s₁) := Or.inr ⟨by simp, rfl⟩
        have hadj₂ : G0.Adj (.inl s₁.1.1) (.inr s₂) := Or.inr ⟨by simp, by simp [vParent, hh]⟩
        have hmem : p0 (.inr s₁) ∈
            segment ℝ (hubP3 s₁.1.1) (p0 (.inr s₁)) ∩ segment ℝ (hubP3 s₁.1.1) (p0 (.inr s₂)) :=
          ⟨right_mem_segment ℝ _ _, heq ▸ right_mem_segment ℝ _ _⟩
        have hz := same_hub_inter s₁.1.1 (.inr s₁) (.inr s₂) hadj₁ hadj₂
          (fun r => hne (by simpa using r)) hmem
        have hd := stub_dist s₁; rw [hz, dist_self] at hd; linarith
      · exfalso
        have hsep := hhub_sep s₁.1.1 s₂.1.1 hh
        have htri : dist (hubP3 s₁.1.1) (hubP3 s₂.1.1) ≤
            dist (hubP3 s₁.1.1) (p0 (.inr s₁)) + dist (p0 (.inr s₂)) (hubP3 s₂.1.1) := by
          simpa [heq] using dist_triangle (hubP3 s₁.1.1) (p0 (.inr s₁)) (hubP3 s₂.1.1)
        rw [stub_dist, dist_comm (p0 (.inr s₂)), stub_dist] at htri; linarith
  -- Normalize every G0 edge to either hub-hub or hub-stub
  have normG0 : ∀ u v : Vert, G0.Adj u v →
      (∃ a b : Fin 14, G0.Adj (.inl a) (.inl b) ∧ s(u, v) = s(.inl a, .inl b)) ∨
      (∃ s : Stub, s(u, v) = s(.inl s.1.1, .inr s)) := by
    rintro (a | s) (b | t) h
    · exact Or.inl ⟨a, b, h, rfl⟩
    · have ht : t.1.1 = a := by
        rcases h with ⟨_, r⟩ | ⟨_, r⟩
        · cases r
        · exact (Sum.inl.inj r).symm
      exact Or.inr ⟨t, by rw [ht]⟩
    · have hs : s.1.1 = b := by
        rcases h with ⟨_, r⟩ | ⟨_, r⟩
        · exact (Sum.inl.inj r).symm
        · cases r
      exact Or.inr ⟨s, by rw [hs, Sym2.eq_swap]⟩
    · exfalso; rcases h with ⟨_, r⟩ | ⟨_, r⟩ <;> cases r
  have segEq : ∀ u v a b : Vert, s(u, v) = s(a, b) →
      segment ℝ (p0 u) (p0 v) = segment ℝ (p0 a) (p0 b) := by
    intro u v a b h
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact segment_symm ℝ _ _
  have endEq : ∀ w u v a b : Vert, s(u, v) = s(a, b) → (w = a ∨ w = b) → (w = u ∨ w = v) := by
    intro w u v a b h hw
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hw
    · exact hw.symm
  have hdraw0 : ∀ u v x y : Vert, G0.Adj u v → G0.Adj x y → s(u, v) ≠ s(x, y) →
      ∀ z ∈ segment ℝ (p0 u) (p0 v) ∩ segment ℝ (p0 x) (p0 y),
        ∃ w : Vert, (w = u ∨ w = v) ∧ (w = x ∨ w = y) ∧ z = p0 w := by
    intro u v x y huv hxy hne z hz
    have stubVsHub : ∀ (s : Stub) (a b : Fin 14), G0.Adj (.inl a) (.inl b) →
        z ∈ segment ℝ (hubP3 s.1.1) (p0 (.inr s)) →
        z ∈ segment ℝ (hubP3 a) (hubP3 b) →
        ∃ w : Vert, (w = .inl s.1.1 ∨ w = .inr s) ∧ (w = .inl a ∨ w = .inl b) ∧ z = p0 w := by
      intro s a b hab hzs hzab
      have hadjs : G0.Adj (.inl s.1.1) (.inr s) := Or.inr ⟨by simp, rfl⟩
      by_cases ha : s.1.1 = a
      · subst ha
        exact ⟨.inl s.1.1, Or.inl rfl, Or.inl rfl,
          same_hub_inter s.1.1 (.inr s) (.inl b) hadjs hab (by simp) ⟨hzs, hzab⟩⟩
      · by_cases hb : s.1.1 = b
        · subst hb
          exact ⟨.inl s.1.1, Or.inl rfl, Or.inr rfl,
            same_hub_inter s.1.1 (.inr s) (.inl a) hadjs hab.symm (by simp)
              ⟨hzs, segment_symm ℝ (hubP3 a) (hubP3 s.1.1) ▸ hzab⟩⟩
        · exfalso
          have h1 := stub_seg_dist s hzs
          have h2 := hedge_sep s.1.1 a b hab ha hb z hzab
          linarith
    rcases normG0 u v huv with ⟨a, b, hab, he₁⟩ | ⟨s₁, he₁⟩ <;>
    rcases normG0 x y hxy with ⟨c, d, hcd, he₂⟩ | ⟨s₂, he₂⟩
    · have hne' : s(a, b) ≠ s(c, d) := fun r => hne (by
        have hmid : (s(.inl a, .inl b) : Sym2 Vert) = s(.inl c, .inl d) := by
          rcases Sym2.eq_iff.mp r with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
        exact he₁.trans (hmid.trans he₂.symm))
      obtain ⟨w, hw1, hw2, hzw⟩ := hub_edges_disjoint a b c d hab hcd hne'
        ⟨segEq u v _ _ he₁ ▸ hz.1, segEq x y _ _ he₂ ▸ hz.2⟩
      exact ⟨.inl w, endEq _ _ _ _ _ he₁ (hw1.imp (congrArg _) (congrArg _)),
        endEq _ _ _ _ _ he₂ (hw2.imp (congrArg _) (congrArg _)), hzw⟩
    · obtain ⟨w, hw2, hw1, hzw⟩ := stubVsHub s₂ a b hab
        (segEq x y _ _ he₂ ▸ hz.2) (segEq u v _ _ he₁ ▸ hz.1)
      exact ⟨w, endEq _ _ _ _ _ he₁ hw1, endEq _ _ _ _ _ he₂ hw2, hzw⟩
    · obtain ⟨w, hw1, hw2, hzw⟩ := stubVsHub s₁ c d hcd
        (segEq u v _ _ he₁ ▸ hz.1) (segEq x y _ _ he₂ ▸ hz.2)
      exact ⟨w, endEq _ _ _ _ _ he₁ hw1, endEq _ _ _ _ _ he₂ hw2, hzw⟩
    · have hsne : s₁ ≠ s₂ := fun r => hne (he₁.trans (r ▸ he₂.symm))
      have hz1 := segEq u v _ _ he₁ ▸ hz.1
      have hz2 := segEq x y _ _ he₂ ▸ hz.2
      by_cases hh : s₁.1.1 = s₂.1.1
      · have hadj₁ : G0.Adj (.inl s₁.1.1) (.inr s₁) := Or.inr ⟨by simp, rfl⟩
        have hadj₂ : G0.Adj (.inl s₁.1.1) (.inr s₂) := Or.inr ⟨by simp, by simp [vParent, hh]⟩
        have hzw := same_hub_inter s₁.1.1 (.inr s₁) (.inr s₂) hadj₁ hadj₂
          (fun r => hsne (Sum.inr.inj r)) ⟨hz1, hh ▸ hz2⟩
        exact ⟨.inl s₁.1.1, endEq _ _ _ _ _ he₁ (Or.inl rfl),
          endEq _ _ _ _ _ he₂ (Or.inl (congrArg _ hh)), hzw⟩
      · exfalso
        have h1 := stub_seg_dist s₁ hz1
        have h2 := stub_seg_dist s₂ hz2
        have h3 := hhub_sep s₁.1.1 s₂.1.1 hh
        have htri := dist_triangle_right (hubP3 s₁.1.1) (hubP3 s₂.1.1) z
        linarith
  have hcov0 : ∀ u v : Vert, G0.Adj u v → ∃ i : Fin 22, p0 u ∈ line3 i ∧ p0 v ∈ line3 i := by
    intro u v huv
    rcases normG0 u v huv with ⟨a, b, hab, he⟩ | ⟨s, he⟩
    · obtain ⟨⟨i, sg⟩, hm⟩ := Option.isSome_iff_exists.mp ((hubAdj_iff a b).mp hab)
      obtain ⟨ha, hb, _⟩ := hubRay_spec a b i sg hm
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨i, hubP3_mem_line3 a i ha, hubP3_mem_line3 b i hb⟩
      · exact ⟨i, hubP3_mem_line3 b i hb, hubP3_mem_line3 a i ha⟩
    · have hh : p0 (.inl s.1.1) ∈ line3 s.1.2.1 := hubP3_mem_line3 s.1.1 s.1.2.1 s.2.1
      have hs : p0 (.inr s) ∈ line3 s.1.2.1 := add_dir_mem_line3 hh _
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨s.1.2.1, hh, hs⟩
      · exact ⟨s.1.2.1, hs, hh⟩
  have adjMap : ∀ {a b}, (G0.map e.toEmbedding).Adj a b → G0.Adj (e.symm a) (e.symm b) := by
    intro a b h
    rw [SimpleGraph.map_adj] at h; obtain ⟨a', b', hab, rfl, rfl⟩ := h
    simpa using hab
  refine ⟨p0 ∘ e.symm, ⟨hp0_inj.comp e.symm.injective, ?_⟩, line3, line3_finrank, ?_⟩
  · intro u v x y huv hxy hne z hz
    have huv' := adjMap huv
    have hxy' := adjMap hxy
    have hne' : s(e.symm u, e.symm v) ≠ s(e.symm x, e.symm y) := by
      intro r; apply hne
      rcases Sym2.eq_iff.mp r with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e.symm.injective e1, e.symm.injective e2]
      · rw [e.symm.injective e1, e.symm.injective e2, Sym2.eq_swap]
    obtain ⟨w, hw1, hw2, hzw⟩ := hdraw0 _ _ _ _ huv' hxy' hne' z hz
    refine ⟨e w, ?_, ?_, by simpa using hzw⟩
    · exact hw1.imp (fun r => by rw [r, e.apply_symm_apply])
        (fun r => by rw [r, e.apply_symm_apply])
    · exact hw2.imp (fun r => by rw [r, e.apply_symm_apply])
        (fun r => by rw [r, e.apply_symm_apply])
  · intro u v huv
    exact hcov0 _ _ (adjMap huv)

/-! ### 3. Finiteness of `rho G 2`: general 2D layered embedding of any finite rooted tree -/

private noncomputable def treeX {V : Type*} (par : V → V) (idx : V → ℝ) (B : ℝ) : ℕ → V → ℝ
  | 0, _ => 0
  | d + 1, v => treeX par idx B d (par v) + idx v / B ^ d

private lemma rooted_tree_coverable_2 {V : Type*} {n : ℕ} (e : V ≃ Fin n)
    (G : SimpleGraph V) (root : V) (par : V → V) (dep : V → ℕ)
    (hroot : ∀ v, dep v = 0 ↔ v = root)
    (hdep : ∀ v, v ≠ root → dep v = dep (par v) + 1)
    (hadj : ∀ u v, G.Adj u v ↔ (u ≠ root ∧ v = par u) ∨ (v ≠ root ∧ u = par v)) :
    Coverable (G.map e.toEmbedding) 2 n := by
  classical
  let B : ℝ := 2 * ((n : ℝ) + 1)
  have hB : 2 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hB0 : 0 < B := by linarith
  let idx : V → ℝ := fun v => ((e v : ℕ) : ℝ) + 1
  have idx_pos : ∀ v, 0 < idx v := fun v => by dsimp [idx]; linarith [Nat.cast_nonneg (α := ℝ) (e v : ℕ)]
  have idx_half : ∀ v, idx v / B < 1 / 2 := fun v => by
    have hv : ((e v : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (e v).2
    rw [div_lt_div_iff₀ hB0 (by norm_num)]; dsimp [idx, B]; linarith
  have step_bound : ∀ k v, 1 ≤ k →
      0 < idx v / B ^ k ∧ idx v / B ^ k < (1 / 2) / B ^ (k - 1) := by
    intro k v hk
    refine ⟨div_pos (idx_pos v) (pow_pos hB0 k), ?_⟩
    have hpow : B ^ k = B * B ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow, ← div_div]
    exact div_lt_div_of_pos_right (idx_half v) (pow_pos hB0 _)
  have xSep : ∀ d u v, dep u = d → dep v = d → u ≠ v →
      1 / B ^ (d - 1) ≤ |treeX par idx B d u - treeX par idx B d v| := by
    intro d
    induction d with
    | zero =>
      intro u v hu hv huv
      exact absurd (((hroot u).mp hu).trans ((hroot v).mp hv).symm) huv
    | succ k ih =>
      intro u v hu hv huv
      have hu0 : u ≠ root := fun r => by have := (hroot u).mpr r; omega
      have hv0 : v ≠ root := fun r => by have := (hroot v).mpr r; omega
      have hpu : dep (par u) = k := by have := hdep u hu0; omega
      have hpv : dep (par v) = k := by have := hdep v hv0; omega
      simp only [Nat.add_sub_cancel, treeX]
      by_cases hp : par u = par v
      · have hdiff : treeX par idx B k (par u) + idx u / B ^ k -
            (treeX par idx B k (par v) + idx v / B ^ k) = (idx u - idx v) / B ^ k := by
          rw [hp]; ring
        rw [hdiff, abs_div, abs_of_pos (pow_pos hB0 k)]
        refine div_le_div_of_nonneg_right ?_ (pow_pos hB0 k).le
        have hne : (e u : ℕ) ≠ (e v : ℕ) := fun r => huv (e.injective (Fin.ext r))
        rcases lt_or_gt_of_ne hne with h | h
        · have hle : ((e u : ℕ) : ℝ) + 1 ≤ ((e v : ℕ) : ℝ) := by exact_mod_cast h
          rw [abs_of_nonpos (by dsimp [idx]; linarith)]; dsimp [idx]; linarith
        · have hle : ((e v : ℕ) : ℝ) + 1 ≤ ((e u : ℕ) : ℝ) := by exact_mod_cast h
          rw [abs_of_nonneg (by dsimp [idx]; linarith)]; dsimp [idx]; linarith
      · have hk : 1 ≤ k := by
          by_contra hk0
          have hk' : k = 0 := by omega
          exact hp (((hroot _).mp (hpu.trans hk')).trans ((hroot _).mp (hpv.trans hk')).symm)
        have hih := ih (par u) (par v) hpu hpv hp
        have bu := step_bound k u hk
        have bv := step_bound k v hk
        have hsm : 1 / B ^ k ≤ (1 / 2) / B ^ (k - 1) := by
          have hpow : B ^ k = B * B ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
          rw [hpow, ← div_div]
          refine div_le_div_of_nonneg_right ?_ (pow_pos hB0 _).le
          rw [div_le_div_iff₀ hB0 (by norm_num)]; linarith
        rcases le_or_gt (treeX par idx B k (par u)) (treeX par idx B k (par v)) with h | h
        · have h1 : treeX par idx B k (par u) - treeX par idx B k (par v) ≤ 0 := by linarith
          rw [abs_of_nonpos h1] at hih
          have hh : (1 / 2) / B ^ (k - 1) + (1 / 2) / B ^ (k - 1) = 1 / B ^ (k - 1) := by ring
          have h2 : treeX par idx B k (par u) + idx u / B ^ k -
              (treeX par idx B k (par v) + idx v / B ^ k) ≤ 0 := by
            linarith [bu.2, bv.1, hsm, hh]
          rw [abs_of_nonpos h2]; linarith [bu.2, bv.1, hsm, hh]
        · have hh : (1 / 2) / B ^ (k - 1) + (1 / 2) / B ^ (k - 1) = 1 / B ^ (k - 1) := by ring
          have h1 : 0 < treeX par idx B k (par u) - treeX par idx B k (par v) := by linarith
          rw [abs_of_pos h1] at hih
          have h2 : 0 ≤ treeX par idx B k (par u) + idx u / B ^ k -
              (treeX par idx B k (par v) + idx v / B ^ k) := by
            linarith [bv.2, bu.1, hsm, hh]
          rw [abs_of_nonneg h2]; linarith [bv.2, bu.1, hsm, hh]
  let p0 : V → E 2 := fun v => mkE ![treeX par idx B (dep v) v, (dep v : ℝ)]
  have hp0_inj : Function.Injective p0 := by
    intro u v h
    have hy : (dep u : ℝ) = (dep v : ℝ) := by
      simpa [p0] using congrFun (congrArg (WithLp.equiv 2 _) h) 1
    have hd : dep u = dep v := by exact_mod_cast hy
    have hx : treeX par idx B (dep u) u = treeX par idx B (dep v) v := by
      simpa [p0] using congrFun (congrArg (WithLp.equiv 2 _) h) 0
    by_contra huv
    have hs := xSep (dep u) u v rfl hd.symm huv
    rw [← hd] at hx; rw [hx, sub_self, abs_zero] at hs
    linarith [div_pos one_pos (pow_pos hB0 (dep u - 1))]
  have hdraw0 : ∀ u v, u ≠ root → v ≠ root → u ≠ v →
      ∀ z ∈ segment ℝ (p0 (par u)) (p0 u) ∩ segment ℝ (p0 (par v)) (p0 v),
        ∃ w : V, (w = par u ∨ w = u) ∧ (w = par v ∨ w = v) ∧ z = p0 w := by
    intro u v hu0 hv0 huv z ⟨⟨a₁, b₁, ha₁, hb₁, hab₁, hz₁⟩, ⟨a₂, b₂, ha₂, hb₂, hab₂, hz₂⟩⟩
    have hdu := hdep u hu0; have hdv := hdep v hv0
    have hy₁ : z 1 = (dep (par u) : ℝ) + b₁ := by
      have : a₁ * (dep (par u) : ℝ) + b₁ * ((dep (par u) : ℝ) + 1) = z 1 := by
        simpa [p0, hdu] using congrFun (congrArg (WithLp.equiv 2 _) hz₁) 1
      have ha1 : a₁ = 1 - b₁ := by linarith
      rw [ha1] at this; linarith
    have hy₂ : z 1 = (dep (par v) : ℝ) + b₂ := by
      have : a₂ * (dep (par v) : ℝ) + b₂ * ((dep (par v) : ℝ) + 1) = z 1 := by
        simpa [p0, hdv] using congrFun (congrArg (WithLp.equiv 2 _) hz₂) 1
      have ha2 : a₂ = 1 - b₂ := by linarith
      rw [ha2] at this; linarith
    by_cases hdeq : dep (par u) = dep (par v)
    · have hbeq : b₁ = b₂ := by
        have : (dep (par u) : ℝ) = (dep (par v) : ℝ) := by exact_mod_cast hdeq
        linarith
      let k := dep (par u)
      have hx₁ : z 0 = treeX par idx B k (par u) + b₁ * (idx u / B ^ k) := by
        have : a₁ * treeX par idx B k (par u) +
            b₁ * (treeX par idx B k (par u) + idx u / B ^ k) = z 0 := by
          simpa [p0, hdu, treeX, k] using congrFun (congrArg (WithLp.equiv 2 _) hz₁) 0
        have ha1 : a₁ = 1 - b₁ := by linarith
        rw [ha1] at this; linarith
      have hx₂ : z 0 = treeX par idx B k (par v) + b₁ * (idx v / B ^ k) := by
        have : a₂ * treeX par idx B k (par v) +
            b₂ * (treeX par idx B k (par v) + idx v / B ^ k) = z 0 := by
          simpa [p0, hdv, treeX, ← hdeq, k] using congrFun (congrArg (WithLp.equiv 2 _) hz₂) 0
        have ha2 : a₂ = 1 - b₁ := by linarith
        rw [ha2, ← hbeq] at this; linarith
      by_cases hp : par u = par v
      · have hb0 : b₁ = 0 := by
          have hmul : b₁ * (idx u / B ^ k - idx v / B ^ k) = 0 := by rw [hp] at hx₁; linarith
          rcases mul_eq_zero.mp hmul with h | h
          · exact h
          · exfalso
            have hne : idx u ≠ idx v := fun r => huv (e.injective (Fin.ext (by
              have : ((e u : ℕ) : ℝ) = ((e v : ℕ) : ℝ) := by dsimp [idx] at r; linarith
              exact_mod_cast this)))
            rw [← sub_div] at h
            exact sub_ne_zero.mpr hne ((div_eq_zero_iff.mp h).resolve_right (pow_pos hB0 k).ne')
        exact ⟨par u, Or.inl rfl, Or.inl hp, by rw [← hz₁, show a₁ = 1 by linarith, hb0]; simp⟩
      · exfalso
        have hk : 1 ≤ k := by
          by_contra hk0
          have hk' : k = 0 := by omega
          exact hp (((hroot _).mp hk').trans ((hroot _).mp (hdeq.symm.trans hk')).symm)
        have hsep := xSep k (par u) (par v) rfl hdeq.symm hp
        have bu := step_bound k u hk; have bv := step_bound k v hk
        have hb1_le : b₁ ≤ 1 := by linarith
        have hbu0 : 0 ≤ b₁ * (idx u / B ^ k) := mul_nonneg hb₁ bu.1.le
        have hbu1 : b₁ * (idx u / B ^ k) < (1 / 2) / B ^ (k - 1) :=
          (mul_le_of_le_one_left bu.1.le hb1_le).trans_lt bu.2
        have hbv0 : 0 ≤ b₁ * (idx v / B ^ k) := mul_nonneg hb₁ bv.1.le
        have hbv1 : b₁ * (idx v / B ^ k) < (1 / 2) / B ^ (k - 1) :=
          (mul_le_of_le_one_left bv.1.le hb1_le).trans_lt bv.2
        have h1pos : 0 < (1 / 2 : ℝ) / B ^ (k - 1) := div_pos (by norm_num) (pow_pos hB0 _)
        have hfull : 1 / B ^ (k - 1) = (1 / 2) / B ^ (k - 1) + (1 / 2) / B ^ (k - 1) := by ring
        rw [hfull] at hsep
        rcases le_or_gt (treeX par idx B k (par u)) (treeX par idx B k (par v)) with h | h
        · rw [abs_of_nonpos (by linarith)] at hsep; linarith
        · rw [abs_of_pos (by linarith)] at hsep; linarith
    · have meetLevel : ∀ c₁ c₂ : V, ∀ s₁ t₁ s₂ t₂ : ℝ,
          dep (par c₁) < dep (par c₂) → 0 ≤ s₁ → s₁ + t₁ = 1 → 0 ≤ t₂ → s₂ + t₂ = 1 →
          z 1 = (dep (par c₁) : ℝ) + t₁ → z 1 = (dep (par c₂) : ℝ) + t₂ →
          s₁ • p0 (par c₁) + t₁ • p0 c₁ = z → s₂ • p0 (par c₂) + t₂ • p0 c₂ = z →
          c₁ = par c₂ ∧ z = p0 c₁ := by
        intro c₁ c₂ s₁ t₁ s₂ t₂ hlt hs1 hst1 ht2 hst2 y1 y2 z1 z2
        have hle1 : (dep (par c₁) : ℝ) + 1 ≤ (dep (par c₂) : ℝ) := by exact_mod_cast hlt
        have ht1 : t₁ = 1 := by linarith
        have ht2' : t₂ = 0 := by linarith
        have zc1 : z = p0 c₁ := by rw [← z1, show s₁ = 0 by linarith, ht1]; simp
        have zc2 : z = p0 (par c₂) := by rw [← z2, show s₂ = 1 by linarith, ht2']; simp
        exact ⟨hp0_inj (zc1.symm.trans zc2), zc1⟩
      rcases lt_or_gt_of_ne hdeq with hlt | hgt
      · obtain ⟨heq, hzu⟩ := meetLevel u v a₁ b₁ a₂ b₂ hlt ha₁ hab₁ hb₂ hab₂ hy₁ hy₂ hz₁ hz₂
        exact ⟨u, Or.inr rfl, Or.inl heq, hzu⟩
      · obtain ⟨heq, hzv⟩ := meetLevel v u a₂ b₂ a₁ b₁ hgt ha₂ hab₂ hb₁ hab₁ hy₂ hy₁ hz₂ hz₁
        exact ⟨v, Or.inl heq, Or.inr rfl, hzv⟩
  let L2 : Fin n → AffineSubspace ℝ (E 2) := fun i =>
    let u := e.symm i
    if u = root then AffineSubspace.mk' 0 (Submodule.span ℝ {mkE ![1, 0]})
    else AffineSubspace.mk' (p0 (par u)) (Submodule.span ℝ {p0 u - p0 (par u)})
  have adjMap : ∀ {a b}, (G.map e.toEmbedding).Adj a b → G.Adj (e.symm a) (e.symm b) := by
    intro a b h
    rw [SimpleGraph.map_adj] at h
    obtain ⟨a', b', hab, rfl, rfl⟩ := h; simpa using hab
  refine ⟨p0 ∘ e.symm, ⟨hp0_inj.comp e.symm.injective, ?_⟩, L2, ?_, ?_⟩
  · intro u v x y huv hxy hne z hz
    have toChild : ∀ a b, G.Adj a b → ∃ c, c ≠ root ∧ s(a, b) = s(par c, c) := by
      intro a b h; rcases (hadj a b).mp h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · exact ⟨a, ha, Sym2.eq_swap⟩
      · exact ⟨b, hb, rfl⟩
    obtain ⟨c₁, hc₁, he₁⟩ := toChild _ _ (adjMap huv)
    obtain ⟨c₂, hc₂, he₂⟩ := toChild _ _ (adjMap hxy)
    have hcne : c₁ ≠ c₂ := fun r => hne (by
      subst r
      rcases Sym2.eq_iff.mp (he₁.trans he₂.symm) with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [e.symm.injective r1, e.symm.injective r2]
      · rw [e.symm.injective r1, e.symm.injective r2, Sym2.eq_swap])
    have s1 : segment ℝ (p0 (e.symm u)) (p0 (e.symm v)) = segment ℝ (p0 (par c₁)) (p0 c₁) := by
      rcases Sym2.eq_iff.mp he₁ with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [r1, r2]
      · rw [r1, r2, segment_symm]
    have s2 : segment ℝ (p0 (e.symm x)) (p0 (e.symm y)) = segment ℝ (p0 (par c₂)) (p0 c₂) := by
      rcases Sym2.eq_iff.mp he₂ with ⟨r1, r2⟩ | ⟨r1, r2⟩
      · rw [r1, r2]
      · rw [r1, r2, segment_symm]
    obtain ⟨w, hw1, hw2, hzw⟩ := hdraw0 c₁ c₂ hc₁ hc₂ hcne z ⟨s1 ▸ hz.1, s2 ▸ hz.2⟩
    refine ⟨e w, ?_, ?_, by simpa using hzw⟩
    · rcases Sym2.eq_iff.mp he₁ with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases hw1 with rfl | rfl
      · left; rw [← r1, e.apply_symm_apply]
      · right; rw [← r2, e.apply_symm_apply]
      · right; rw [← r2, e.apply_symm_apply]
      · left; rw [← r1, e.apply_symm_apply]
    · rcases Sym2.eq_iff.mp he₂ with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rcases hw2 with rfl | rfl
      · left; rw [← r1, e.apply_symm_apply]
      · right; rw [← r2, e.apply_symm_apply]
      · right; rw [← r2, e.apply_symm_apply]
      · left; rw [← r1, e.apply_symm_apply]
  · intro i
    by_cases hu : e.symm i = root
    · have hL : L2 i = AffineSubspace.mk' 0 (Submodule.span ℝ {mkE ![1, 0]}) := if_pos hu
      rw [hL, AffineSubspace.direction_mk', finrank_span_singleton]
      intro h; have : (1 : ℝ) = 0 := by simpa [mkE] using congrFun (congrArg (WithLp.equiv 2 _) h) 0
      norm_num at this
    · have hL : L2 i = AffineSubspace.mk' (p0 (par (e.symm i)))
          (Submodule.span ℝ {p0 (e.symm i) - p0 (par (e.symm i))}) := if_neg hu
      rw [hL, AffineSubspace.direction_mk', finrank_span_singleton]
      refine sub_ne_zero.mpr fun h => ?_
      have h1 := hdep (e.symm i) hu; have h2 := congrArg dep (hp0_inj h); omega
  · intro u v huv
    have memPair : ∀ c, c ≠ root → p0 (par c) ∈ L2 (e c) ∧ p0 c ∈ L2 (e c) := by
      intro c hc
      simp only [L2, e.symm_apply_apply, if_neg hc]
      exact ⟨AffineSubspace.self_mem_mk' _ _,
        (AffineSubspace.mem_mk').mpr (by rw [vsub_eq_sub]; exact Submodule.mem_span_singleton_self _)⟩
    rcases (hadj _ _).mp (adjMap huv) with ⟨hu, heq⟩ | ⟨hv, heq⟩
    · obtain ⟨h1, h2⟩ := memPair (e.symm u) hu
      exact ⟨u, by simpa using h2, by simpa [heq] using h1⟩
    · obtain ⟨h1, h2⟩ := memPair (e.symm v) hv
      exact ⟨v, by simpa [heq] using h1, by simpa using h2⟩

private lemma coverable_2_nonempty :
    let e := Fintype.equivFin Vert
    {k | Coverable (G0.map e.toEmbedding) 2 k}.Nonempty := by
  intro e
  refine ⟨Fintype.card Vert, rooted_tree_coverable_2 e G0 (.inl 0) vParent vDepth ?_ ?_ (fun _ _ => Iff.rfl)⟩
  · rintro (h | s)
    · fin_cases h <;> simp [vDepth, hubDepth, isThreeHub]
    · simp [vDepth]
  · rintro (h | s) hv
    · have hh : h ≠ 0 := fun r => hv (by rw [r])
      fin_cases h <;> simp_all [vDepth, vParent, hubParent, hubDepth, isThreeHub]
    · rfl

/-! ### 4. Combinatorial and projective rigidity of B₃ in 2D -/

private lemma line_eq_of_two_pts {d : ℕ} {ℓ₁ ℓ₂ : AffineSubspace ℝ (E d)}
    (h1 : Module.finrank ℝ ℓ₁.direction = 1) (h2 : Module.finrank ℝ ℓ₂.direction = 1)
    {p q : E d} (hpq : p ≠ q) (hp1 : p ∈ ℓ₁) (hq1 : q ∈ ℓ₁) (hp2 : p ∈ ℓ₂) (hq2 : q ∈ ℓ₂) :
    ℓ₁ = ℓ₂ := by
  have hsub : ∀ (ℓ : AffineSubspace ℝ (E d)), Module.finrank ℝ ℓ.direction = 1 →
      p ∈ ℓ → q ∈ ℓ → ℓ = AffineSubspace.mk' p (Submodule.span ℝ {q -ᵥ p}) := by
    intro ℓ hℓ hp hq
    apply AffineSubspace.ext_of_direction_eq
    · rw [AffineSubspace.direction_mk']
      refine (Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          (AffineSubspace.vsub_mem_direction hq hp))) ?_).symm
      rw [hℓ, finrank_span_singleton (vsub_ne_zero.mpr hpq.symm)]
    · exact ⟨p, hp, AffineSubspace.self_mem_mk' _ _⟩
  exact (hsub ℓ₁ h1 hp1 hq1).trans (hsub ℓ₂ h2 hp2 hq2).symm

open scoped Classical in
private lemma card_neighbors_on_line_le_two {n : ℕ} {G : SimpleGraph (Fin n)} {d : ℕ}
    {p : Fin n → E d} (hdraw : IsDrawing G d p) {ℓ : AffineSubspace ℝ (E d)}
    (hℓ : Module.finrank ℝ ℓ.direction = 1) (u : Fin n) (hu : p u ∈ ℓ) :
    (Finset.univ.filter fun v : Fin n => G.Adj u v ∧ p v ∈ ℓ).card ≤ 2 := by
  obtain ⟨dir, hdir_ne, hspan⟩ : ∃ dir : E d, dir ≠ 0 ∧ Submodule.span ℝ {dir} = ℓ.direction := by
    have hnb : ℓ.direction ≠ ⊥ := fun hb => by rw [hb] at hℓ; simp at hℓ
    obtain ⟨dir, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnb
    exact ⟨dir, hne, Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
      (by rw [hℓ, finrank_span_singleton hne])⟩
  have coordOf : ∀ v, G.Adj u v → p v ∈ ℓ → ∃ t : ℝ, t ≠ 0 ∧ p v = p u + t • dir := by
    intro v huv hv
    have : p v -ᵥ p u ∈ Submodule.span ℝ {dir} := hspan.symm ▸ AffineSubspace.vsub_mem_direction hv hu
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp this
    have hpv : p v = p u + t • dir := eq_add_of_sub_eq ht.symm |>.trans (add_comm _ _)
    refine ⟨t, ?_, hpv⟩
    rintro rfl; simp at hpv; exact G.ne_of_adj huv (hdraw.1 hpv.symm)
  have noSameSign : ∀ (v₁ v₂ : Fin n) (t₁ t₂ : ℝ), G.Adj u v₁ → G.Adj u v₂ → v₁ ≠ v₂ →
      p v₁ = p u + t₁ • dir → p v₂ = p u + t₂ • dir → 0 < t₁ * t₂ → False := by
    intro v₁ v₂ t₁ t₂ h1 h2 hne hp1 hp2 hpos
    have step : ∀ a b : Fin n, ∀ s r : ℝ, G.Adj u a → G.Adj u b → a ≠ b →
        p a = p u + s • dir → p b = p u + r • dir → 0 < s / r → s / r < 1 → False := by
      intro a b s r ha hb hab hpa hpb hsr0 hsr1
      have hne_e : s(u, a) ≠ s(u, b) := by
        intro e; rcases Sym2.eq_iff.mp e with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · exact hab rfl
        · exact G.loopless.irrefl _ ha
      have hmem : p a ∈ segment ℝ (p u) (p b) := by
        refine ⟨1 - s / r, s / r, by linarith, by linarith, by ring, ?_⟩
        have hr : r ≠ 0 := fun e => by simp [e] at hsr0
        have hsr : (s / r) * r = s := div_mul_cancel₀ s hr
        rw [hpa, hpb, smul_add, ← add_assoc, ← add_smul, show 1 - s / r + s / r = (1 : ℝ) by ring,
          one_smul, smul_smul, hsr]
      obtain ⟨w, _, hwb, hzw⟩ := hdraw.2 u a u b ha hb hne_e (p a)
        ⟨right_mem_segment ℝ _ _, hmem⟩
      have hwa' : w = a := hdraw.1 hzw.symm
      subst hwa'
      rcases hwb with rfl | rfl
      · exact G.ne_of_adj ha rfl
      · exact hab rfl
    have ht1 : t₁ ≠ 0 := fun e => by simp [e] at hpos
    have ht2 : t₂ ≠ 0 := fun e => by simp [e] at hpos
    have htne : t₁ ≠ t₂ := fun e => hne (hdraw.1 (hp1.trans (e ▸ hp2.symm)))
    have hq_pos : 0 < t₁ / t₂ := by
      have : 0 < t₁ * t₂ * (t₂⁻¹) ^ 2 := mul_pos hpos (sq_pos_of_ne_zero (inv_ne_zero ht2))
      have he : t₁ * t₂ * (t₂⁻¹) ^ 2 = t₁ / t₂ := by field_simp [ht2]
      linarith
    rcases lt_or_gt_of_ne (show t₁ / t₂ ≠ 1 by intro e; exact htne ((div_eq_one_iff_eq ht2).mp e)) with h | h
    · exact step v₁ v₂ t₁ t₂ h1 h2 hne hp1 hp2 hq_pos h
    · have hinv : t₂ / t₁ < 1 := by rw [← inv_div]; exact inv_lt_one_of_one_lt₀ h
      have hinv0 : 0 < t₂ / t₁ := by rw [← inv_div]; exact inv_pos.mpr hq_pos
      exact step v₂ v₁ t₂ t₁ h2 h1 hne.symm hp2 hp1 hinv0 hinv
  by_contra hgt
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun v : Fin n => G.Adj u v ∧ p v ∈ ℓ) (show 3 ≤ _ by omega)
  let sgnFn : T → Bool := fun x =>
    have hx : G.Adj u x.1 ∧ p x.1 ∈ ℓ := (Finset.mem_filter.mp (hTsub x.2)).2
    decide (0 < (coordOf x.1 hx.1 hx.2).choose)
  have hcard : Fintype.card Bool < Fintype.card T := by simp [hTcard]
  obtain ⟨x, y, hxy, hsgn⟩ := Fintype.exists_ne_map_eq_of_card_lt sgnFn hcard
  have hx : G.Adj u x.1 ∧ p x.1 ∈ ℓ := (Finset.mem_filter.mp (hTsub x.2)).2
  have hy : G.Adj u y.1 ∧ p y.1 ∈ ℓ := (Finset.mem_filter.mp (hTsub y.2)).2
  have htx := (coordOf x.1 hx.1 hx.2).choose_spec
  have hty := (coordOf y.1 hy.1 hy.2).choose_spec
  let tx := (coordOf x.1 hx.1 hx.2).choose
  let ty := (coordOf y.1 hy.1 hy.2).choose
  have hprod : 0 < tx * ty := by
    have heq : decide (0 < tx) = decide (0 < ty) := hsgn
    by_cases hpx : 0 < tx
    · have hpy : 0 < ty := of_decide_eq_true (decide_eq_true hpx ▸ heq).symm
      exact mul_pos hpx hpy
    · have hpy : ¬ 0 < ty := fun h => hpx (of_decide_eq_true (heq.trans (decide_eq_true h)))
      have hnx : tx < 0 := lt_of_le_of_ne (le_of_not_gt hpx) htx.1
      have hny : ty < 0 := lt_of_le_of_ne (le_of_not_gt hpy) hty.1
      exact mul_pos_of_neg_of_neg hnx hny
  exact noSameSign x.1 y.1 tx ty hx.1 hy.1 (Subtype.val_injective.ne hxy) htx.2 hty.2 hprod

open scoped Classical in
private lemma deg_le_two_mul_lines {n : ℕ} {G : SimpleGraph (Fin n)} {d : ℕ}
    {p : Fin n → E d} (hdraw : IsDrawing G d p)
    {S : Finset (AffineSubspace ℝ (E d))}
    (hfin : ∀ ℓ ∈ S, Module.finrank ℝ ℓ.direction = 1)
    (hcov : ∀ u v, G.Adj u v → ∃ ℓ ∈ S, p u ∈ ℓ ∧ p v ∈ ℓ) (u : Fin n) :
    (G.neighborFinset u).card ≤ 2 * (S.filter fun ℓ => p u ∈ ℓ).card := by
  classical
  let A := S.filter fun ℓ => p u ∈ ℓ
  have hsub : G.neighborFinset u ⊆
      A.biUnion fun ℓ => Finset.univ.filter fun v => G.Adj u v ∧ p v ∈ ℓ := by
    intro v hv
    have huv := (G.mem_neighborFinset _ _).mp hv
    obtain ⟨ℓ, hℓS, hpu, hpv⟩ := hcov u v huv
    exact Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_filter.mpr ⟨hℓS, hpu⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hpv⟩⟩
  calc (G.neighborFinset u).card
      ≤ (A.biUnion fun ℓ => Finset.univ.filter fun v => G.Adj u v ∧ p v ∈ ℓ).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ ℓ ∈ A, (Finset.univ.filter fun v => G.Adj u v ∧ p v ∈ ℓ).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _ℓ ∈ A, 2 := Finset.sum_le_sum fun ℓ hℓ =>
        card_neighbors_on_line_le_two hdraw (hfin ℓ (Finset.mem_filter.mp hℓ).1) u
          (Finset.mem_filter.mp hℓ).2
    _ = 2 * A.card := by simp [mul_comm]

/-- Combinatorial classification of the B₃ block system on a 9-element set. -/
private lemma three_block_split {α : Type*} [DecidableEq α]
    {T B₀ B₁ B₂ : Finset α} {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : α}
    (hT : T.card = 3)
    (hi0 : (T ∩ B₀).card ≤ 1) (hi1 : (T ∩ B₁).card ≤ 1) (hi2 : (T ∩ B₂).card ≤ 1)
    (hB0 : B₀ = {a₀, a₁, a₃, a₄}) (hB1 : B₁ = {a₀, a₂, a₅, a₆}) (hB2 : B₂ = {a₁, a₂, a₇, a₈})
    (hTP : ∀ z ∈ T, z ∈ ({a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈} : Finset α)) :
    ∃ x ∈ ({a₃, a₄} : Finset α), ∃ y ∈ ({a₅, a₆} : Finset α),
      ∃ z ∈ ({a₇, a₈} : Finset α), T = {x, y, z} := by
  have noApex : ∀ {p : α} {U V W : Finset α}, (T ∩ U).card ≤ 1 → (T ∩ V).card ≤ 1 →
      (T ∩ W).card ≤ 1 → p ∈ U → p ∈ V → (∀ z ∈ T, z ∈ U ∨ z ∈ V ∨ z ∈ W) → p ∉ T := by
    intro p U V W hU hV hW hpU hpV hcov hpT
    have hsub : T ⊆ insert p (T ∩ W) := fun z hz => by
      by_cases hzp : z = p; · exact Finset.mem_insert.mpr (Or.inl hzp)
      refine Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz, ?_⟩)
      rcases hcov z hz with hzU | hzV | hzW
      · exfalso
        have hc := Finset.card_le_card (show ({p, z} : Finset α) ⊆ T ∩ U from
          Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hpT, hpU⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hz, hzU⟩)⟩)
        rw [Finset.card_pair (Ne.symm hzp)] at hc; omega
      · exfalso
        have hc := Finset.card_le_card (show ({p, z} : Finset α) ⊆ T ∩ V from
          Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hpT, hpV⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hz, hzV⟩)⟩)
        rw [Finset.card_pair (Ne.symm hzp)] at hc; omega
      · exact hzW
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_insert_le p (T ∩ W)
    omega
  have hcov : ∀ z ∈ T, z ∈ B₀ ∨ z ∈ B₁ ∨ z ∈ B₂ := fun z hz => by
    have hm := hTP z hz
    rw [hB0, hB1, hB2]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    tauto
  have na0 : a₀ ∉ T := noApex hi0 hi1 hi2 (by rw [hB0]; simp) (by rw [hB1]; simp) hcov
  have na1 : a₁ ∉ T := noApex hi0 hi2 hi1 (by rw [hB0]; simp) (by rw [hB2]; simp)
    (fun z hz => by rcases hcov z hz with h | h | h <;> tauto)
  have na2 : a₂ ∉ T := noApex hi1 hi2 hi0 (by rw [hB1]; simp) (by rw [hB2]; simp)
    (fun z hz => by rcases hcov z hz with h | h | h <;> tauto)
  have s0 : (T ∩ {a₃, a₄}).card ≤ 1 := (Finset.card_le_card fun z hz => by
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨h1, by rw [hB0]; simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢; tauto⟩).trans hi0
  have s1 : (T ∩ {a₅, a₆}).card ≤ 1 := (Finset.card_le_card fun z hz => by
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨h1, by rw [hB1]; simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢; tauto⟩).trans hi1
  have s2 : (T ∩ {a₇, a₈}).card ≤ 1 := (Finset.card_le_card fun z hz => by
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨h1, by rw [hB2]; simp only [Finset.mem_insert, Finset.mem_singleton] at h2 ⊢; tauto⟩).trans hi2
  have hdecomp : T = (T ∩ {a₃, a₄}) ∪ (T ∩ {a₅, a₆}) ∪ (T ∩ {a₇, a₈}) := by
    ext z; constructor
    · intro hz
      have hm := hTP z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      rcases hm with r | r | r | r | r | r | r | r | r
      · exact absurd (r ▸ hz) na0
      · exact absurd (r ▸ hz) na1
      · exact absurd (r ▸ hz) na2
      all_goals tauto
    · intro hz; simp only [Finset.mem_union, Finset.mem_inter] at hz; tauto
  have cu1 := Finset.card_union_le ((T ∩ {a₃, a₄}) ∪ (T ∩ {a₅, a₆})) (T ∩ {a₇, a₈})
  have cu2 := Finset.card_union_le (T ∩ {a₃, a₄}) (T ∩ {a₅, a₆})
  rw [← hdecomp] at cu1
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (T ∩ {a₃, a₄}).card = 1 by omega)
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (show (T ∩ {a₅, a₆}).card = 1 by omega)
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (show (T ∩ {a₇, a₈}).card = 1 by omega)
  refine ⟨x, (Finset.mem_inter.mp (by rw [hx]; simp)).2,
          y, (Finset.mem_inter.mp (by rw [hy]; simp)).2,
          z, (Finset.mem_inter.mp (by rw [hz]; simp)).2, ?_⟩
  rw [hdecomp, hx, hy, hz]; ext w; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

private lemma b3_combinatorial_finish {α : Type*} [DecidableEq α]
    (P : Finset α) (B : Fin 13 → Finset α)
    (hsub : ∀ v, B v ⊆ P)
    (hinter : ∀ u v, u ≠ v → (B u ∩ B v).card ≤ 1)
    (hcard3 : ∀ v : Fin 13, 3 ≤ v.1 → v.1 < 7 → (B v).card = 3)
    (hcard2 : ∀ v : Fin 13, 7 ≤ v.1 → (B v).card = 2)
    (hcover : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ v : Fin 13, x ∈ B v ∧ y ∈ B v)
    (a₀ a₁ a₂ a₃ a₄ a₅₀ a₆₀ a₇₀ a₈₀ : α)
    (hP_eq : P = {a₀, a₁, a₂, a₃, a₄, a₅₀, a₆₀, a₇₀, a₈₀})
    (hB0 : B 0 = {a₀, a₁, a₃, a₄}) (hB1 : B 1 = {a₀, a₂, a₅₀, a₆₀}) (hB2 : B 2 = {a₁, a₂, a₇₀, a₈₀})
    (hPcard : P.card = 9)
    (h0_34 : a₀ ∉ ({a₃, a₄} : Finset α)) (h1_34 : a₁ ∉ ({a₃, a₄} : Finset α))
    (mem01 : ∀ x, x ∈ B 0 → x ∈ B 1 → x = a₀) (mem02 : ∀ x, x ∈ B 0 → x ∈ B 2 → x = a₁)
    (h56₀ : a₅₀ ≠ a₆₀) (h78₀ : a₇₀ ≠ a₈₀) :
    ∃ ℓ : Fin 9 → α, Function.Injective ℓ ∧
      B 0 = {ℓ 0, ℓ 1, ℓ 3, ℓ 4} ∧
      B 1 = {ℓ 0, ℓ 2, ℓ 5, ℓ 6} ∧
      B 2 = {ℓ 1, ℓ 2, ℓ 7, ℓ 8} ∧
      (∃ t₀ t₁ t₂ t₃ : Fin 13,
        (∀ t ∈ [t₀, t₁, t₂, t₃], 3 ≤ t.1 ∧ t.1 < 7) ∧
        B t₀ = {ℓ 3, ℓ 5, ℓ 7} ∧ B t₁ = {ℓ 3, ℓ 6, ℓ 8} ∧
        B t₂ = {ℓ 4, ℓ 5, ℓ 8} ∧ B t₃ = {ℓ 4, ℓ 6, ℓ 7}) ∧
      (∀ pair ∈ ([{ℓ 0, ℓ 7}, {ℓ 0, ℓ 8}, {ℓ 1, ℓ 5}, {ℓ 1, ℓ 6},
                  {ℓ 2, ℓ 3}, {ℓ 2, ℓ 4}] : List (Finset α)),
        ∃ w : Fin 13, 7 ≤ w.1 ∧ B w = pair) := by
  have three_shape : ∀ t : Fin 13, 3 ≤ t.1 → t.1 < 7 →
      ∃ x ∈ ({a₃, a₄} : Finset α), ∃ y ∈ ({a₅₀, a₆₀} : Finset α),
        ∃ z ∈ ({a₇₀, a₈₀} : Finset α), B t = {x, y, z} := by
    intro t ht1 ht2
    exact three_block_split (hcard3 t ht1 ht2)
      (hinter t 0 (by omega)) (hinter t 1 (by omega)) (hinter t 2 (by omega))
      hB0 hB1 hB2 (fun z hz => by have := hsub t hz; rwa [hP_eq] at this)
  -- Find a 3-block containing a₃ (since 4 three-blocks cannot all use a₄: 4 pairs in {5,6}×{7,8} share a₄!)
  obtain ⟨t₀, ht₀_lo, ht₀_hi, ha₃_t₀⟩ : ∃ t₀ : Fin 13, 3 ≤ t₀.1 ∧ t₀.1 < 7 ∧ a₃ ∈ B t₀ := by
    obtain ⟨x3, hx3, y3, hy3, z3, _, h3e⟩ := three_shape 3 (by omega) (by omega)
    obtain ⟨x4, hx4, y4, hy4, z4, _, h4e⟩ := three_shape 4 (by omega) (by omega)
    obtain ⟨x5, hx5, y5, hy5, _, _, h5e⟩ := three_shape 5 (by omega) (by omega)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx3 hx4 hx5 hy3 hy4 hy5
    rcases hx3 with hx3 | hx3
    · exact ⟨3, by omega, by omega, by rw [h3e, hx3]; simp⟩
    rcases hx4 with hx4 | hx4
    · exact ⟨4, by omega, by omega, by rw [h4e, hx4]; simp⟩
    rcases hx5 with hx5 | hx5
    · exact ⟨5, by omega, by omega, by rw [h5e, hx5]; simp⟩
    rw [hx3] at h3e; rw [hx4] at h4e; rw [hx5] at h5e
    exfalso
    -- All three of B 3, B 4, B 5 contain a₄ and one of {a₅₀, a₆₀}, so two share both!
    have two : ∀ (u v : Fin 13) (y : α), u ≠ v → a₄ ∈ B u → y ∈ B u → a₄ ∈ B v → y ∈ B v →
        y ∈ ({a₅₀, a₆₀} : Finset α) → False := by
      intro u v y huv h1 h2 h3 h4 hy
      have hne : a₄ ≠ y := by
        intro r; subst r
        have : a₄ ∈ B 1 := by rw [hB1]; simp at hy ⊢; tauto
        exact h0_34 (by simp [mem01 a₄ (by rw [hB0]; simp) this])
      have : ({a₄, y} : Finset α) ⊆ B u ∩ B v :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨h1, h3⟩,
          Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨h2, h4⟩)⟩
      have := Finset.card_le_card this; rw [Finset.card_pair hne] at this
      have := hinter u v huv; omega
    have m3y : a₄ ∈ B 3 ∧ y3 ∈ B 3 := ⟨by rw [h3e]; simp, by rw [h3e]; simp⟩
    have m4y : a₄ ∈ B 4 ∧ y4 ∈ B 4 := ⟨by rw [h4e]; simp, by rw [h4e]; simp⟩
    have m5y : a₄ ∈ B 5 ∧ y5 ∈ B 5 := ⟨by rw [h5e]; simp, by rw [h5e]; simp⟩
    have mem56 : ∀ {y : α}, y = a₅₀ ∨ y = a₆₀ → y ∈ ({a₅₀, a₆₀} : Finset α) := fun h => by
      rcases h with r | r <;> rw [r] <;> simp
    by_cases h34y : y3 = y4
    · exact two 3 4 y3 (by decide) m3y.1 m3y.2 m4y.1 (by rw [h34y]; exact m4y.2) (mem56 hy3)
    by_cases h35y : y3 = y5
    · exact two 3 5 y3 (by decide) m3y.1 m3y.2 m5y.1 (by rw [h35y]; exact m5y.2) (mem56 hy3)
    have h45y : y4 = y5 := by
      rcases hy3 with r3 | r3 <;> rcases hy4 with r4 | r4 <;> rcases hy5 with r5 | r5
      · exact absurd (r3.trans r4.symm) h34y
      · exact absurd (r3.trans r4.symm) h34y
      · exact absurd (r3.trans r5.symm) h35y
      · exact r4.trans r5.symm
      · exact r4.trans r5.symm
      · exact absurd (r3.trans r5.symm) h35y
      · exact absurd (r3.trans r4.symm) h34y
      · exact absurd (r3.trans r4.symm) h34y
    exact two 4 5 y4 (by decide) m4y.1 m4y.2 m5y.1 (by rw [h45y]; exact m5y.2) (mem56 hy4)
  -- Orient (a₅, a₆) and (a₇, a₈) so B t₀ = {a₃, a₅, a₇}
  obtain ⟨x₀, hx₀, a₅, ha₅, a₇, ha₇, hBt₀⟩ := three_shape t₀ ht₀_lo ht₀_hi
  have hx₀3 : x₀ = a₃ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₀
    rcases hx₀ with hx₀ | hx₀; · exact hx₀
    rw [hBt₀] at ha₃_t₀; simp only [Finset.mem_insert, Finset.mem_singleton] at ha₃_t₀
    rcases ha₃_t₀ with h | h | h
    · exact h.symm
    · exfalso; subst h
      exact h0_34 (by simp [mem01 a₃ (by rw [hB0]; simp) (by rw [hB1]; simp at ha₅ ⊢; tauto)])
    · exfalso; subst h
      exact h1_34 (by simp [mem02 a₃ (by rw [hB0]; simp) (by rw [hB2]; simp at ha₇ ⊢; tauto)])
  rw [hx₀3] at hBt₀
  obtain ⟨a₆, h56_pair, h56_ne⟩ : ∃ a₆, ({a₅₀, a₆₀} : Finset α) = {a₅, a₆} ∧ a₅ ≠ a₆ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₅
    rcases ha₅ with e5 | e5
    · exact ⟨a₆₀, by rw [e5], by rw [e5]; exact h56₀⟩
    · exact ⟨a₅₀, by rw [e5, Finset.pair_comm], by rw [e5]; exact h56₀.symm⟩
  obtain ⟨a₈, h78_pair, h78_ne⟩ : ∃ a₈, ({a₇₀, a₈₀} : Finset α) = {a₇, a₈} ∧ a₇ ≠ a₈ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₇
    rcases ha₇ with e7 | e7
    · exact ⟨a₈₀, by rw [e7], by rw [e7]; exact h78₀⟩
    · exact ⟨a₇₀, by rw [e7, Finset.pair_comm], by rw [e7]; exact h78₀.symm⟩
  let ℓ : Fin 9 → α := ![a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈]
  have memPairIff : ∀ {p q r s : α}, ({p, q} : Finset α) = {r, s} →
      ∀ z, (z = p ∨ z = q) ↔ (z = r ∨ z = s) := fun h z => by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp h z
  have hB1' : B 1 = {a₀, a₂, a₅, a₆} := by
    rw [hB1]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_congr_right (or_congr_right (memPairIff h56_pair z))
  have hB2' : B 2 = {a₁, a₂, a₇, a₈} := by
    rw [hB2]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact or_congr_right (or_congr_right (memPairIff h78_pair z))
  have hP' : P = Finset.univ.image ℓ := by
    have hP9 : P = {a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈} := by
      rw [hP_eq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
      have e56 := memPairIff h56_pair z
      have e78 := memPairIff h78_pair z
      exact or_congr_right (or_congr_right (or_congr_right (or_congr_right (or_congr_right
        (by rw [← or_assoc, or_congr_left e56, or_assoc]; exact or_congr_right (or_congr_right e78))))))
    have himg : (Finset.univ : Finset (Fin 9)).image ℓ = {a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈} := by
      ext z; constructor
      · intro hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; fin_cases i <;> simp [ℓ]
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_image_of_mem ℓ (Finset.mem_univ 0)
        · exact Finset.mem_image_of_mem ℓ (Finset.mem_univ 1)
        · exact Finset.mem_image_of_mem ℓ (Finset.mem_univ 2)
        · exact Finset.mem_image_of_mem ℓ (Finset.mem_univ 3)
        · exact Finset.mem_image_of_mem ℓ (Finset.mem_univ 4)
        · exact Finset.mem_image_of_mem ℓ (Finset.mem_univ 5)
        · exact Finset.mem_image_of_mem ℓ (Finset.mem_univ 6)
        · exact Finset.mem_image_of_mem ℓ (Finset.mem_univ 7)
        · exact Finset.mem_image_of_mem ℓ (Finset.mem_univ 8)
    rw [hP9, himg]
  have hℓ_inj : Function.Injective ℓ := by
    intro i j hij; by_contra hne
    have heq : (Finset.univ.erase j).image ℓ = Finset.univ.image ℓ := by
      ext z; simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
      exact ⟨fun ⟨k, _, hk⟩ => ⟨k, hk⟩, fun ⟨k, hk⟩ =>
        if hkj : k = j then ⟨i, hne, by rw [hij, ← hkj, hk]⟩ else ⟨k, hkj, hk⟩⟩
    have hc1 : ((Finset.univ.erase j).image ℓ).card ≤ (Finset.univ.erase j).card :=
      Finset.card_image_le
    have hc2 : (Finset.univ.erase j).card = 8 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j)]; simp
    rw [heq, ← hP', hPcard] at hc1; omega
  -- Classify each of the 4 three-blocks into {3,5,7}, {3,6,8}, {4,5,8}, {4,6,7}
  have three_four : ∀ t : Fin 13, 3 ≤ t.1 → t.1 < 7 →
      B t ∈ ([{ℓ 3, ℓ 5, ℓ 7}, {ℓ 3, ℓ 6, ℓ 8}, {ℓ 4, ℓ 5, ℓ 8}, {ℓ 4, ℓ 6, ℓ 7}] :
        List (Finset α)) := by
    intro t ht1 ht2
    by_cases htt : t = t₀
    · subst htt; simp [hBt₀, ℓ]
    · obtain ⟨x, hx, y, hy, z, hz, hBt⟩ := three_shape t ht1 ht2
      rw [h56_pair] at hy; rw [h78_pair] at hz
      have no2 : ∀ p q : Fin 9, p ≠ q → ℓ p ∈ B t → ℓ q ∈ B t → ℓ p ∈ B t₀ → ℓ q ∈ B t₀ → False := by
        intro p q hpq h1 h2 h3 h4
        have : ({ℓ p, ℓ q} : Finset α) ⊆ B t ∩ B t₀ :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨h1, h3⟩,
            Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨h2, h4⟩)⟩
        have := Finset.card_le_card this; rw [Finset.card_pair (hℓ_inj.ne hpq)] at this
        have := hinter t t₀ htt; omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · exfalso; exact no2 3 5 (by decide) (by rw [hBt]; simp [ℓ]) (by rw [hBt]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ])
      · exfalso; exact no2 3 5 (by decide) (by rw [hBt]; simp [ℓ]) (by rw [hBt]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ])
      · exfalso; exact no2 3 7 (by decide) (by rw [hBt]; simp [ℓ]) (by rw [hBt]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ])
      · simp [hBt, ℓ]
      · exfalso; exact no2 5 7 (by decide) (by rw [hBt]; simp [ℓ]) (by rw [hBt]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ])
      · simp [hBt, ℓ]
      · simp [hBt, ℓ]
      · -- {a₄, a₆, a₈}: impossible since 3 distinct blocks in {3,4,5,6}\{t₀} map injectively to
        -- the 3 remaining subsets, wait: {4,6,8} misses {4,5,8} and {4,6,7} and {3,6,8}!
        exfalso
        have noOther : ∀ u : Fin 13, 3 ≤ u.1 → u.1 < 7 → u ≠ t → u ≠ t₀ → False := by
          intro u hu1 hu2 hut hut0
          have no2u : ∀ p q : Fin 9, p ≠ q → ℓ p ∈ B u → ℓ q ∈ B u → ℓ p ∈ B t → ℓ q ∈ B t → False := by
            intro p q hpq h1 h2 h3 h4
            have : ({ℓ p, ℓ q} : Finset α) ⊆ B u ∩ B t :=
              Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨h1, h3⟩,
                Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨h2, h4⟩)⟩
            have := Finset.card_le_card this; rw [Finset.card_pair (hℓ_inj.ne hpq)] at this
            have := hinter u t hut; omega
          have no20 : ∀ p q : Fin 9, p ≠ q → ℓ p ∈ B u → ℓ q ∈ B u → ℓ p ∈ B t₀ → ℓ q ∈ B t₀ → False := by
            intro p q hpq h1 h2 h3 h4
            have : ({ℓ p, ℓ q} : Finset α) ⊆ B u ∩ B t₀ :=
              Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨h1, h3⟩,
                Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨h2, h4⟩)⟩
            have := Finset.card_le_card this; rw [Finset.card_pair (hℓ_inj.ne hpq)] at this
            have := hinter u t₀ hut0; omega
          obtain ⟨xu, hxu, yu, hyu, zu, hzu, hBu⟩ := three_shape u hu1 hu2
          rw [h56_pair] at hyu; rw [h78_pair] at hzu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hyu hzu
          rcases hxu with rfl | rfl <;> rcases hyu with rfl | rfl <;> rcases hzu with rfl | rfl
          · exact no20 3 5 (by decide) (by rw [hBu]; simp [ℓ]) (by rw [hBu]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ])
          · exact no20 3 5 (by decide) (by rw [hBu]; simp [ℓ]) (by rw [hBu]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ])
          · exact no20 3 7 (by decide) (by rw [hBu]; simp [ℓ]) (by rw [hBu]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ])
          · exact no2u 6 8 (by decide) (by rw [hBu]; simp [ℓ]) (by rw [hBu]; simp [ℓ]) (by rw [hBt]; simp [ℓ]) (by rw [hBt]; simp [ℓ])
          · exact no20 5 7 (by decide) (by rw [hBu]; simp [ℓ]) (by rw [hBu]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ]) (by rw [hBt₀]; simp [ℓ])
          · exact no2u 4 8 (by decide) (by rw [hBu]; simp [ℓ]) (by rw [hBu]; simp [ℓ]) (by rw [hBt]; simp [ℓ]) (by rw [hBt]; simp [ℓ])
          · exact no2u 4 6 (by decide) (by rw [hBu]; simp [ℓ]) (by rw [hBu]; simp [ℓ]) (by rw [hBt]; simp [ℓ]) (by rw [hBt]; simp [ℓ])
          · exact no2u 4 6 (by decide) (by rw [hBu]; simp [ℓ]) (by rw [hBu]; simp [ℓ]) (by rw [hBt]; simp [ℓ]) (by rw [hBt]; simp [ℓ])
        obtain ⟨u, hu1, hu2, hut, hut0⟩ : ∃ u : Fin 13, 3 ≤ u.1 ∧ u.1 < 7 ∧ u ≠ t ∧ u ≠ t₀ := by
          have : ∃ u ∈ ([3, 4, 5, 6] : List (Fin 13)), u ≠ t ∧ u ≠ t₀ := by
            by_contra hall; push Not at hall
            have : (([3, 4, 5, 6] : List (Fin 13)).toFinset) ⊆ {t, t₀} := fun z hz => by
              simp only [List.mem_toFinset] at hz
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_cases hzt : z = t; · exact Or.inl hzt
              exact Or.inr (hall z hz hzt)
            have c1 := Finset.card_le_card this
            have c2 := Finset.card_le_two (a := t) (b := t₀)
            have c3 : (([3, 4, 5, 6] : List (Fin 13)).toFinset).card = 4 := by decide
            omega
          obtain ⟨u, hu, h1, h2⟩ := this
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> exact ⟨_, by omega, by omega, h1, h2⟩
        exact noOther u hu1 hu2 hut hut0
  -- Bijectivity on the 4 three-blocks: distinct t give distinct B t (since |B t| = 3 > 1)
  have three_surj : ∀ S ∈ ([{ℓ 3, ℓ 5, ℓ 7}, {ℓ 3, ℓ 6, ℓ 8}, {ℓ 4, ℓ 5, ℓ 8}, {ℓ 4, ℓ 6, ℓ 7}] :
      List (Finset α)), ∃ t : Fin 13, 3 ≤ t.1 ∧ t.1 < 7 ∧ B t = S := by
    let T4 : Finset (Fin 13) := {3, 4, 5, 6}
    let L4 : Finset (Finset α) :=
      {{ℓ 3, ℓ 5, ℓ 7}, {ℓ 3, ℓ 6, ℓ 8}, {ℓ 4, ℓ 5, ℓ 8}, {ℓ 4, ℓ 6, ℓ 7}}
    have hB_inj : Set.InjOn B ↑T4 := by
      intro u hu v hv heq
      by_contra huv
      have := hinter u v huv
      have hv' : 3 ≤ v.1 ∧ v.1 < 7 := by simp [T4] at hv; rcases hv with rfl | rfl | rfl | rfl <;> omega
      rw [heq, Finset.inter_self, hcard3 v hv'.1 hv'.2] at this; omega
    have himg_sub : T4.image B ⊆ L4 := by
      intro S hS
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hS
      have ht' : 3 ≤ t.1 ∧ t.1 < 7 := by simp [T4] at ht; rcases ht with rfl | rfl | rfl | rfl <;> omega
      have hm := three_four t ht'.1 ht'.2
      simp [L4] at hm ⊢; exact hm
    have hL4_le : L4.card ≤ 4 := by
      dsimp only [L4]
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
      rw [Finset.card_singleton]
    have himg_eq : T4.image B = L4 := Finset.eq_of_subset_of_card_le himg_sub
      (hL4_le.trans (by rw [Finset.card_image_of_injOn hB_inj]; dsimp [T4]; decide))
    intro S hS
    have hSL : S ∈ L4 := by simp [L4] at hS ⊢; exact hS
    rw [← himg_eq, Finset.mem_image] at hSL
    obtain ⟨t, ht, rfl⟩ := hSL
    have ht' : 3 ≤ t.1 ∧ t.1 < 7 := by simp [T4] at ht; rcases ht with rfl | rfl | rfl | rfl <;> omega
    exact ⟨t, ht'.1, ht'.2, rfl⟩
  obtain ⟨s₀, hs₀1, hs₀2, hs₀e⟩ := three_surj {ℓ 3, ℓ 5, ℓ 7} (by simp)
  obtain ⟨s₁, hs₁1, hs₁2, hs₁e⟩ := three_surj {ℓ 3, ℓ 6, ℓ 8} (by simp)
  obtain ⟨s₂, hs₂1, hs₂2, hs₂e⟩ := three_surj {ℓ 4, ℓ 5, ℓ 8} (by simp)
  obtain ⟨s₃, hs₃1, hs₃2, hs₃e⟩ := three_surj {ℓ 4, ℓ 6, ℓ 7} (by simp)
  refine ⟨ℓ, hℓ_inj, hB0, hB1', hB2',
    ⟨s₀, s₁, s₂, s₃, by simp [hs₀1, hs₀2, hs₁1, hs₁2, hs₂1, hs₂2, hs₃1, hs₃2],
      hs₀e, hs₁e, hs₂e, hs₃e⟩, ?_⟩
  -- Each of the 6 remaining pairs must be covered by a 2-block
  have twoOf : ∀ i j : Fin 9, i ≠ j →
      (∀ u : Fin 13, u.1 < 7 → ¬ (ℓ i ∈ B u ∧ ℓ j ∈ B u)) →
      ∃ w : Fin 13, 7 ≤ w.1 ∧ B w = {ℓ i, ℓ j} := by
    intro i j hij hnot
    have hiP : ℓ i ∈ P := by rw [hP']; exact Finset.mem_image_of_mem ℓ (Finset.mem_univ i)
    have hjP : ℓ j ∈ P := by rw [hP']; exact Finset.mem_image_of_mem ℓ (Finset.mem_univ j)
    obtain ⟨w, hwi, hwj⟩ := hcover (ℓ i) hiP (ℓ j) hjP (hℓ_inj.ne hij)
    have hw7 : 7 ≤ w.1 := by by_contra hlt; exact hnot w (by omega) ⟨hwi, hwj⟩
    have hcw : (B w).card = 2 := hcard2 w hw7
    refine ⟨w, hw7, (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hwi, Finset.singleton_subset_iff.mpr hwj⟩)
      (by rw [hcw, Finset.card_pair (hℓ_inj.ne hij)])).symm⟩
  have checkPair : ∀ i j : Fin 9,
      i.1 = 0 ∧ (j.1 = 7 ∨ j.1 = 8) ∨ i.1 = 1 ∧ (j.1 = 5 ∨ j.1 = 6) ∨
      i.1 = 2 ∧ (j.1 = 3 ∨ j.1 = 4) →
      ∃ w : Fin 13, 7 ≤ w.1 ∧ B w = {ℓ i, ℓ j} := by
    intro i j hij
    apply twoOf i j (fun e => by have := congrArg Fin.val e; omega)
    have in3 : ∀ {x a b c : Fin 9}, ℓ x ∈ ({ℓ a, ℓ b, ℓ c} : Finset α) →
        x.1 = a.1 ∨ x.1 = b.1 ∨ x.1 = c.1 := fun h => by
      simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff, Fin.ext_iff] at h; exact h
    have in4 : ∀ {x a b c d : Fin 9}, ℓ x ∈ ({ℓ a, ℓ b, ℓ c, ℓ d} : Finset α) →
        x.1 = a.1 ∨ x.1 = b.1 ∨ x.1 = c.1 ∨ x.1 = d.1 := fun h => by
      simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff, Fin.ext_iff] at h; exact h
    intro u hu ⟨h1, h2⟩
    by_cases hu3 : u.1 < 3
    · have hu012 : u = 0 ∨ u = 1 ∨ u = 2 := by
        rcases (show u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2 by omega) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hu012 with rfl | rfl | rfl
      · have m1 := in4 (show ℓ i ∈ {ℓ 0, ℓ 1, ℓ 3, ℓ 4} from hB0 ▸ h1)
        have m2 := in4 (show ℓ j ∈ {ℓ 0, ℓ 1, ℓ 3, ℓ 4} from hB0 ▸ h2)
        change i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 3 ∨ i.1 = 4 at m1
        change j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 3 ∨ j.1 = 4 at m2; omega
      · have m1 := in4 (show ℓ i ∈ {ℓ 0, ℓ 2, ℓ 5, ℓ 6} from hB1' ▸ h1)
        have m2 := in4 (show ℓ j ∈ {ℓ 0, ℓ 2, ℓ 5, ℓ 6} from hB1' ▸ h2)
        change i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 5 ∨ i.1 = 6 at m1
        change j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 5 ∨ j.1 = 6 at m2; omega
      · have m1 := in4 (show ℓ i ∈ {ℓ 1, ℓ 2, ℓ 7, ℓ 8} from hB2' ▸ h1)
        have m2 := in4 (show ℓ j ∈ {ℓ 1, ℓ 2, ℓ 7, ℓ 8} from hB2' ▸ h2)
        change i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 7 ∨ i.1 = 8 at m1
        change j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 7 ∨ j.1 = 8 at m2; omega
    · have hm := three_four u (by omega) hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with he | he | he | he
      · rw [he] at h1 h2; have m1 := in3 h1; have m2 := in3 h2
        change i.1 = 3 ∨ i.1 = 5 ∨ i.1 = 7 at m1; change j.1 = 3 ∨ j.1 = 5 ∨ j.1 = 7 at m2; omega
      · rw [he] at h1 h2; have m1 := in3 h1; have m2 := in3 h2
        change i.1 = 3 ∨ i.1 = 6 ∨ i.1 = 8 at m1; change j.1 = 3 ∨ j.1 = 6 ∨ j.1 = 8 at m2; omega
      · rw [he] at h1 h2; have m1 := in3 h1; have m2 := in3 h2
        change i.1 = 4 ∨ i.1 = 5 ∨ i.1 = 8 at m1; change j.1 = 4 ∨ j.1 = 5 ∨ j.1 = 8 at m2; omega
      · rw [he] at h1 h2; have m1 := in3 h1; have m2 := in3 h2
        change i.1 = 4 ∨ i.1 = 6 ∨ i.1 = 7 at m1; change j.1 = 4 ∨ j.1 = 6 ∨ j.1 = 7 at m2; omega
  intro pair hpair
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkPair 0 7 (by decide)
  · exact checkPair 0 8 (by decide)
  · exact checkPair 1 5 (by decide)
  · exact checkPair 1 6 (by decide)
  · exact checkPair 2 3 (by decide)
  · exact checkPair 2 4 (by decide)


private lemma b3_combinatorial {α : Type*} [DecidableEq α] (P : Finset α) (hP : P.card ≤ 9)
    (B : Fin 13 → Finset α) (hsub : ∀ v, B v ⊆ P)
    (hinter : ∀ u v, u ≠ v → (B u ∩ B v).card ≤ 1)
    (h4 : ∀ v : Fin 13, v.1 < 3 → 4 ≤ (B v).card)
    (h3 : ∀ v : Fin 13, 3 ≤ v.1 → v.1 < 7 → 3 ≤ (B v).card)
    (h2 : ∀ v : Fin 13, 7 ≤ v.1 → 2 ≤ (B v).card) :
    ∃ ℓ : Fin 9 → α, Function.Injective ℓ ∧
      B 0 = {ℓ 0, ℓ 1, ℓ 3, ℓ 4} ∧
      B 1 = {ℓ 0, ℓ 2, ℓ 5, ℓ 6} ∧
      B 2 = {ℓ 1, ℓ 2, ℓ 7, ℓ 8} ∧
      (∃ t₀ t₁ t₂ t₃ : Fin 13,
        (∀ t ∈ ([t₀, t₁, t₂, t₃] : List (Fin 13)), 3 ≤ t.1 ∧ t.1 < 7) ∧
        B t₀ = {ℓ 3, ℓ 5, ℓ 7} ∧ B t₁ = {ℓ 3, ℓ 6, ℓ 8} ∧
        B t₂ = {ℓ 4, ℓ 5, ℓ 8} ∧ B t₃ = {ℓ 4, ℓ 6, ℓ 7}) ∧
      (∀ pair ∈ ([{ℓ 0, ℓ 7}, {ℓ 0, ℓ 8}, {ℓ 1, ℓ 5}, {ℓ 1, ℓ 6},
          {ℓ 2, ℓ 3}, {ℓ 2, ℓ 4}] : List (Finset α)),
        ∃ w : Fin 13, 7 ≤ w.1 ∧ B w = pair) := by
  let m : Fin 13 → ℕ := fun v => if v.1 < 3 then 4 else if v.1 < 7 then 3 else 2
  have hm_le : ∀ v, m v ≤ (B v).card := fun v => by
    dsimp [m]; split_ifs with a b
    · exact h4 v a
    · exact h3 v (by omega) b
    · exact h2 v (by omega)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 13)))
      (fun v => (B v).powersetCard 2) := by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr fun s hsu hsv => ?_
    obtain ⟨hsu1, hsc⟩ := Finset.mem_powersetCard.mp hsu
    obtain ⟨hsv1, _⟩ := Finset.mem_powersetCard.mp hsv
    have : s.card ≤ (B u ∩ B v).card := Finset.card_le_card (Finset.subset_inter hsu1 hsv1)
    have := hinter u v huv
    omega
  have hunion_sub : Finset.univ.biUnion (fun v => (B v).powersetCard 2) ⊆ P.powersetCard 2 := by
    intro s hs
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hs
    exact Finset.powersetCard_mono (hsub v) hv
  have hsum_m : ∑ v : Fin 13, (m v).choose 2 = 36 := by decide
  have hchoose_le : ∀ v, (m v).choose 2 ≤ ((B v).card).choose 2 :=
    fun v => Nat.choose_le_choose 2 (hm_le v)
  have hP2_le : P.card.choose 2 ≤ 36 :=
    (Nat.choose_le_choose 2 hP).trans (by decide)
  have hsum_le : ∑ v : Fin 13, ((B v).card).choose 2 ≤ P.card.choose 2 := by
    calc ∑ v : Fin 13, ((B v).card).choose 2
        = ∑ v ∈ Finset.univ, ((B v).powersetCard 2).card := by simp [Finset.card_powersetCard]
      _ = (Finset.univ.biUnion fun v => (B v).powersetCard 2).card :=
          (Finset.card_biUnion hdisj).symm
      _ ≤ (P.powersetCard 2).card := Finset.card_le_card hunion_sub
      _ = P.card.choose 2 := Finset.card_powersetCard 2 P
  have hsum_eq : ∑ v : Fin 13, ((B v).card).choose 2 = 36 := by
    have : 36 ≤ ∑ v : Fin 13, ((B v).card).choose 2 :=
      hsum_m ▸ Finset.sum_le_sum (fun v _ => hchoose_le v)
    omega
  have hPcard : P.card = 9 := by
    by_contra hne
    have : P.card ≤ 8 := by omega
    have : P.card.choose 2 ≤ 28 := (Nat.choose_le_choose 2 this).trans (by decide)
    omega
  have hBcard : ∀ v, (B v).card = m v := by
    intro v
    have hce : (m v).choose 2 = ((B v).card).choose 2 := by
      by_contra hne
      have hlt : (m v).choose 2 < ((B v).card).choose 2 := lt_of_le_of_ne (hchoose_le v) hne
      have : ∑ u : Fin 13, (m u).choose 2 < ∑ u : Fin 13, ((B u).card).choose 2 :=
        Finset.sum_lt_sum (fun u _ => hchoose_le u) ⟨v, Finset.mem_univ v, hlt⟩
      omega
    have hm2 : 2 ≤ m v := by dsimp [m]; split_ifs <;> omega
    by_contra hne
    have h1 : m v + 1 ≤ (B v).card := by have := hm_le v; omega
    have h2 : (m v).choose 2 < (m v + 1).choose 2 := by
      have hcs : (m v + 1).choose 2 = m v + (m v).choose 2 := by simpa [Nat.choose_one_right] using Nat.choose_succ_succ' (m v) 1
      omega
    have h3 : (m v + 1).choose 2 ≤ ((B v).card).choose 2 := Nat.choose_le_choose 2 h1
    omega
  have hcover : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃ v : Fin 13, x ∈ B v ∧ y ∈ B v := by
    intro x hx y hy hxy
    have heq : Finset.univ.biUnion (fun v => (B v).powersetCard 2) = P.powersetCard 2 :=
      Finset.eq_of_subset_of_card_le hunion_sub (by
        rw [Finset.card_powersetCard, hPcard, Finset.card_biUnion hdisj]
        simp only [Finset.card_powersetCard]; rw [hsum_eq]; decide)
    have hmem : ({x, y} : Finset α) ∈ P.powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩,
        Finset.card_pair hxy⟩
    rw [← heq, Finset.mem_biUnion] at hmem
    obtain ⟨v, _, hv⟩ := hmem
    have hsub' := (Finset.mem_powersetCard.mp hv).1
    exact ⟨v, hsub' (by simp), hsub' (by simp)⟩
  -- Analyze the three 4-blocks B 0, B 1, B 2
  have four_inter : ∀ u v : Fin 13, u.1 < 3 → v.1 < 3 → u ≠ v → (B u ∩ B v).card = 1 := by
    intro u v hu hv huv
    have hle := hinter u v huv
    by_contra hne
    have h0 : (B u ∩ B v).card = 0 := by omega
    have hcu : (B u).card = 4 := by rw [hBcard]; simp [m, hu]
    have hcv : (B v).card = 4 := by rw [hBcard]; simp [m, hv]
    have huv_card : (B u ∪ B v).card = 8 := by
      have := Finset.card_union_add_card_inter (B u) (B v); omega
    have huv_val : u.1 ≠ v.1 := fun e => huv (Fin.ext e)
    obtain ⟨w, hw3, hwu, hwv⟩ : ∃ w : Fin 13, w.1 < 3 ∧ w ≠ u ∧ w ≠ v :=
      ⟨⟨3 - u.1 - v.1, by omega⟩, by dsimp; omega,
        fun e => by have := congrArg Fin.val e; dsimp at this; omega,
        fun e => by have := congrArg Fin.val e; dsimp at this; omega⟩
    have hcw : (B w).card = 4 := by rw [hBcard]; simp [m, hw3]
    have hrem : (P \ (B u ∪ B v)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset (hsub u) (hsub v)), hPcard, huv_card]
    have hbw_sub : B w ⊆ (B w ∩ B u) ∪ (B w ∩ B v) ∪ (P \ (B u ∪ B v)) := by
      intro x hx; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      by_cases hxu : x ∈ B u
      · exact Or.inl (Or.inl ⟨hx, hxu⟩)
      · by_cases hxv : x ∈ B v
        · exact Or.inl (Or.inr ⟨hx, hxv⟩)
        · exact Or.inr ⟨hsub w hx, fun h => h.elim hxu hxv⟩
    have h1 := hinter w u hwu; have h2 := hinter w v hwv
    have h3' := Finset.card_le_card hbw_sub
    have h4' := Finset.card_union_le ((B w ∩ B u) ∪ (B w ∩ B v)) (P \ (B u ∪ B v))
    have h5' := Finset.card_union_le (B w ∩ B u) (B w ∩ B v)
    omega
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp (four_inter 0 1 (by omega) (by omega) (by decide))
  obtain ⟨a₁, ha₁⟩ := Finset.card_eq_one.mp (four_inter 0 2 (by omega) (by omega) (by decide))
  obtain ⟨a₂, ha₂⟩ := Finset.card_eq_one.mp (four_inter 1 2 (by omega) (by omega) (by decide))
  have ha₀_mem : a₀ ∈ B 0 ∧ a₀ ∈ B 1 := Finset.mem_inter.mp (by rw [ha₀]; simp)
  have ha₁_mem : a₁ ∈ B 0 ∧ a₁ ∈ B 2 := Finset.mem_inter.mp (by rw [ha₁]; simp)
  have ha₂_mem : a₂ ∈ B 1 ∧ a₂ ∈ B 2 := Finset.mem_inter.mp (by rw [ha₂]; simp)
  have ha01 : a₀ ≠ a₁ := by
    rintro rfl
    have ha2eq : a₀ = a₂ := Finset.mem_singleton.mp (by rw [← ha₂]; exact Finset.mem_inter.mpr ⟨ha₀_mem.2, ha₁_mem.2⟩)
    subst ha2eq
    let R0 := B 0 \ {a₀}; let R1 := B 1 \ {a₀}; let R2 := B 2 \ {a₀}
    have hc0 : R0.card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha₀_mem.1), hBcard 0]; simp [m]
    have hc1 : R1.card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha₀_mem.2), hBcard 1]; simp [m]
    have hc2 : R2.card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha₁_mem.2), hBcard 2]; simp [m]
    have hd01 : Disjoint R0 R1 := Finset.disjoint_left.mpr fun x hx0 hx1 =>
      (Finset.mem_sdiff.mp hx0).2 (by rw [← ha₀]; exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx0).1, (Finset.mem_sdiff.mp hx1).1⟩)
    have hd02 : Disjoint R0 R2 := Finset.disjoint_left.mpr fun x hx0 hx2 =>
      (Finset.mem_sdiff.mp hx0).2 (by rw [← ha₁]; exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx0).1, (Finset.mem_sdiff.mp hx2).1⟩)
    have hd12 : Disjoint R1 R2 := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (Finset.mem_sdiff.mp hx1).2 (by rw [← ha₂]; exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx1).1, (Finset.mem_sdiff.mp hx2).1⟩)
    have hsubU : insert a₀ (R0 ∪ R1 ∪ R2) ⊆ P := by
      refine Finset.insert_subset_iff.mpr ⟨hsub 0 ha₀_mem.1, ?_⟩
      exact Finset.union_subset (Finset.union_subset ((Finset.sdiff_subset).trans (hsub 0))
        ((Finset.sdiff_subset).trans (hsub 1))) ((Finset.sdiff_subset).trans (hsub 2))
    have hnot : a₀ ∉ R0 ∪ R1 ∪ R2 := by simp [R0, R1, R2]
    have hcardU : (insert a₀ (R0 ∪ R1 ∪ R2)).card = 10 := by
      rw [Finset.card_insert_of_notMem hnot,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
        Finset.card_union_of_disjoint hd01, hc0, hc1, hc2]
    have := Finset.card_le_card hsubU; omega
  have ha02 : a₀ ≠ a₂ := fun r => ha01 (Finset.mem_singleton.mp
    (ha₁ ▸ Finset.mem_inter.mpr ⟨ha₀_mem.1, r ▸ ha₂_mem.2⟩))
  have ha12 : a₁ ≠ a₂ := fun r => ha01 (Finset.mem_singleton.mp
    (ha₀ ▸ Finset.mem_inter.mpr ⟨ha₁_mem.1, r ▸ ha₂_mem.1⟩)).symm
  have pairRem : ∀ (u : Fin 13) (x y : α), u.1 < 3 → x ∈ B u → y ∈ B u → x ≠ y →
      ∃ p q : α, p ≠ q ∧ B u \ {x, y} = {p, q} := by
    intro u x y hu hx hy hxy
    have hc : (B u \ {x, y}).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩),
        hBcard u, Finset.card_pair hxy]
      simp [m, hu]
    obtain ⟨p, q, hpq, heq⟩ := Finset.card_eq_two.mp hc
    exact ⟨p, q, hpq, heq⟩
  obtain ⟨a₃, a₄, h34, hR0⟩ := pairRem 0 a₀ a₁ (by omega) ha₀_mem.1 ha₁_mem.1 ha01
  obtain ⟨a₅₀, a₆₀, h56₀, hR1⟩ := pairRem 1 a₀ a₂ (by omega) ha₀_mem.2 ha₂_mem.1 ha02
  obtain ⟨a₇₀, a₈₀, h78₀, hR2⟩ := pairRem 2 a₁ a₂ (by omega) ha₁_mem.2 ha₂_mem.2 ha12
  have eqFour : ∀ (S : Finset α) (x y p q : α), x ∈ S → y ∈ S → S \ {x, y} = {p, q} →
      S = {x, y, p, q} ∧ x ∉ ({p, q} : Finset α) ∧ y ∉ ({p, q} : Finset α) := by
    intro S x y p q hx hy h
    have hpS : p ∈ S \ {x, y} := by rw [h]; simp
    have hqS : q ∈ S \ {x, y} := by rw [h]; simp
    refine ⟨?_, fun hm => (Finset.mem_sdiff.mp (by rw [h]; exact hm)).2 (by simp),
      fun hm => (Finset.mem_sdiff.mp (by rw [h]; exact hm)).2 (by simp)⟩
    ext z; constructor
    · intro hz
      by_cases hzx : z = x; · rw [hzx]; simp
      by_cases hzy : z = y; · rw [hzy]; simp
      have hzs : z ∈ S \ {x, y} := Finset.mem_sdiff.mpr ⟨hz, by simp [hzx, hzy]⟩
      rw [h] at hzs
      rcases Finset.mem_insert.mp hzs with rfl | hzq
      · simp
      · rw [Finset.mem_singleton.mp hzq]; simp
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact (Finset.mem_sdiff.mp hpS).1
      · exact (Finset.mem_sdiff.mp hqS).1
  obtain ⟨hB0, h0_34, h1_34⟩ := eqFour (B 0) a₀ a₁ a₃ a₄ ha₀_mem.1 ha₁_mem.1 hR0
  obtain ⟨hB1, h0_56, h2_56⟩ := eqFour (B 1) a₀ a₂ a₅₀ a₆₀ ha₀_mem.2 ha₂_mem.1 hR1
  obtain ⟨hB2, h1_78, h2_78⟩ := eqFour (B 2) a₁ a₂ a₇₀ a₈₀ ha₁_mem.2 ha₂_mem.2 hR2
  -- Check each 3-block meets each of {a₃,a₄}, {a₅₀,a₆₀}, {a₇₀,a₈₀} in 1 element
  have mem01 : ∀ x ∈ B 0, ∀ _ : x ∈ B 1, x = a₀ := fun x h0 h1 =>
    Finset.mem_singleton.mp (ha₀ ▸ Finset.mem_inter.mpr ⟨h0, h1⟩)
  have mem02 : ∀ x ∈ B 0, ∀ _ : x ∈ B 2, x = a₁ := fun x h0 h2 =>
    Finset.mem_singleton.mp (ha₁ ▸ Finset.mem_inter.mpr ⟨h0, h2⟩)
  have mem12 : ∀ x ∈ B 1, ∀ _ : x ∈ B 2, x = a₂ := fun x h1 h2 =>
    Finset.mem_singleton.mp (ha₂ ▸ Finset.mem_inter.mpr ⟨h1, h2⟩)
  obtain ⟨hnodup, hP_eq⟩ : [a₀, a₁, a₂, a₃, a₄, a₅₀, a₆₀, a₇₀, a₈₀].Nodup ∧
      P = {a₀, a₁, a₂, a₃, a₄, a₅₀, a₆₀, a₇₀, a₈₀} := by
    have hnodup : ([a₀, a₁, a₂, a₃, a₄, a₅₀, a₆₀, a₇₀, a₈₀] : List α).Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      have m3 : a₃ ∈ B 0 := by rw [hB0]; simp
      have m4 : a₄ ∈ B 0 := by rw [hB0]; simp
      have m5 : a₅₀ ∈ B 1 := by rw [hB1]; simp
      have m6 : a₆₀ ∈ B 1 := by rw [hB1]; simp
      have m7 : a₇₀ ∈ B 2 := by rw [hB2]; simp
      have m8 : a₈₀ ∈ B 2 := by rw [hB2]; simp
      have n20 : a₂ ∉ B 0 := fun h => ha02.symm (mem01 a₂ h ha₂_mem.1)
      have n11 : a₁ ∉ B 1 := fun h => ha01.symm (mem01 a₁ ha₁_mem.1 h)
      have n02 : a₀ ∉ B 2 := fun h => ha01 (mem02 a₀ ha₀_mem.1 h)
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true]
      refine ⟨⟨ha01, ha02, ?_, ?_, ?_, ?_, ?_, ?_⟩,
              ⟨ha12, ?_, ?_, ?_, ?_, ?_, ?_⟩,
              ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
              ⟨h34, ?_, ?_, ?_, ?_⟩,
              ⟨?_, ?_, ?_, ?_⟩,
              ⟨h56₀, ?_, ?_⟩,
              ⟨?_, ?_⟩,
              ⟨h78₀, fun _ hf => False.elim hf⟩⟩
      all_goals intro e
      all_goals first
        | (exfalso; apply h0_34; rw [e]; simp; done)
        | (exfalso; apply h1_34; rw [e]; simp; done)
        | (exfalso; apply h0_56; rw [e]; simp; done)
        | (exfalso; apply h2_56; rw [e]; simp; done)
        | (exfalso; apply h1_78; rw [e]; simp; done)
        | (exfalso; apply h2_78; rw [e]; simp; done)
        | exact n20 (by rw [e]; exact m3)
        | exact n20 (by rw [e]; exact m4)
        | exact n11 (by rw [e]; exact m5)
        | exact n11 (by rw [e]; exact m6)
        | exact n02 (by rw [e]; exact m7)
        | exact n02 (by rw [e]; exact m8)
        | exact h0_34 (by rw [mem01 _ m3 (by rw [e]; exact m5)]; simp)
        | exact h0_34 (by rw [mem01 _ m3 (by rw [e]; exact m6)]; simp)
        | exact h1_34 (by rw [mem02 _ m3 (by rw [e]; exact m7)]; simp)
        | exact h1_34 (by rw [mem02 _ m3 (by rw [e]; exact m8)]; simp)
        | exact h0_34 (by rw [mem01 _ m4 (by rw [e]; exact m5)]; simp)
        | exact h0_34 (by rw [mem01 _ m4 (by rw [e]; exact m6)]; simp)
        | exact h1_34 (by rw [mem02 _ m4 (by rw [e]; exact m7)]; simp)
        | exact h1_34 (by rw [mem02 _ m4 (by rw [e]; exact m8)]; simp)
        | exact h2_56 (by rw [mem12 _ m5 (by rw [e]; exact m7)]; simp)
        | exact h2_56 (by rw [mem12 _ m5 (by rw [e]; exact m8)]; simp)
        | exact h2_56 (by rw [mem12 _ m6 (by rw [e]; exact m7)]; simp)
        | exact h2_56 (by rw [mem12 _ m6 (by rw [e]; exact m8)]; simp)
    let Q : Finset α := {a₀, a₁, a₂, a₃, a₄, a₅₀, a₆₀, a₇₀, a₈₀}
    have hQsub : Q ⊆ P := by
      intro z hz; simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsub 0 ha₀_mem.1
      · exact hsub 0 ha₁_mem.1
      · exact hsub 1 ha₂_mem.1
      · exact hsub 0 (by rw [hB0]; simp)
      · exact hsub 0 (by rw [hB0]; simp)
      · exact hsub 1 (by rw [hB1]; simp)
      · exact hsub 1 (by rw [hB1]; simp)
      · exact hsub 2 (by rw [hB2]; simp)
      · exact hsub 2 (by rw [hB2]; simp)
    have hQcard : Q.card = 9 := by
      have : ([a₀, a₁, a₂, a₃, a₄, a₅₀, a₆₀, a₇₀, a₈₀] : List α).toFinset = Q := by
        ext z; simp [Q]
      rw [← this, List.toFinset_card_of_nodup hnodup]; rfl
    exact ⟨hnodup, (Finset.eq_of_subset_of_card_le hQsub (by omega)).symm⟩
  exact b3_combinatorial_finish P B hsub hinter
    (fun v h1 h2 => by rw [hBcard]; simp [m, show ¬ v.1 < 3 by omega, h2])
    (fun v hv => by rw [hBcard]; simp [m, show ¬ v.1 < 3 by omega, show ¬ v.1 < 7 by omega])
    hcover a₀ a₁ a₂ a₃ a₄ a₅₀ a₆₀ a₇₀ a₈₀ hP_eq hB0 hB1 hB2 hPcard h0_34 h1_34 mem01 mem02 h56₀ h78₀

/-! ### 5. Homogeneous projective proof of `¬ Coverable G 2 22` -/

private def lift2 (q : E 2) : Fin 3 → ℝ := ![q 0, q 1, 1]

private def dot3 (f g : Fin 3 → ℝ) : ℝ := f 0 * g 0 + f 1 * g 1 + f 2 * g 2

private lemma line2_normal (ℓ : AffineSubspace ℝ (E 2)) (hℓ : Module.finrank ℝ ℓ.direction = 1) :
    ∃ f : Fin 3 → ℝ, (f 0 ≠ 0 ∨ f 1 ≠ 0) ∧ ∀ q : E 2, q ∈ ℓ ↔ dot3 f (lift2 q) = 0 := by
  have hne : (ℓ : Set (E 2)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, AffineSubspace.coe_eq_bot_iff] at hemp
    rw [hemp, AffineSubspace.direction_bot] at hℓ; simp at hℓ
  obtain ⟨p₀, hp₀⟩ := hne
  have hnb : ℓ.direction ≠ ⊥ := fun hb => by rw [hb] at hℓ; simp at hℓ
  obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnb
  have hspan : Submodule.span ℝ {d} = ℓ.direction :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hd_mem))
      (by rw [hℓ, finrank_span_singleton hd_ne])
  have hd01 : d 0 ≠ 0 ∨ d 1 ≠ 0 := by
    by_contra h; push Not at h
    apply hd_ne; ext c; fin_cases c
    · exact h.1
    · exact h.2
  refine ⟨![d 1, -d 0, d 0 * p₀ 1 - d 1 * p₀ 0], ?_, fun q => ?_⟩
  · rcases hd01 with h | h
    · exact Or.inr (neg_ne_zero.mpr h)
    · exact Or.inl h
  · constructor
    · intro hq
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
        (hspan.symm ▸ AffineSubspace.vsub_mem_direction hq hp₀)
      have h0 : q 0 = p₀ 0 + t * d 0 := by
        have := congrFun (congrArg (WithLp.equiv 2 _) ht.symm) 0; simp at this; linarith
      have h1 : q 1 = p₀ 1 + t * d 1 := by
        have := congrFun (congrArg (WithLp.equiv 2 _) ht.symm) 1; simp at this; linarith
      change d 1 * q 0 + (-d 0) * q 1 + (d 0 * p₀ 1 - d 1 * p₀ 0) * 1 = 0
      rw [h0, h1]; ring
    · intro hdot
      change d 1 * q 0 + (-d 0) * q 1 + (d 0 * p₀ 1 - d 1 * p₀ 0) * 1 = 0 at hdot
      have hex : ∃ t : ℝ, q -ᵥ p₀ = t • d := by
        rcases hd01 with h0 | h1
        · refine ⟨(q 0 - p₀ 0) / d 0, ?_⟩
          ext c; fin_cases c <;> simp
          · exact (div_mul_cancel₀ _ h0).symm
          · field_simp [h0]; linarith
        · refine ⟨(q 1 - p₀ 1) / d 1, ?_⟩
          ext c; fin_cases c <;> simp
          · field_simp [h1]; linarith
          · exact (div_mul_cancel₀ _ h1).symm
      obtain ⟨t, ht⟩ := hex
      have hmem : q -ᵥ p₀ ∈ ℓ.direction := by rw [← hspan, ht]; exact Submodule.smul_mem _ t (Submodule.mem_span_singleton_self d)
      simpa using AffineSubspace.vadd_mem_of_mem_direction hmem hp₀

private lemma seg_of_lift {a b c : E 2} {α β s : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hs : 0 < s)
    (heq : α • lift2 a + β • lift2 b = s • lift2 c) :
    c ∈ segment ℝ a b := by
  have h2 : α + β = s := by simpa [lift2] using congrFun heq 2
  refine ⟨α / s, β / s, div_nonneg hα hs.le, div_nonneg hβ hs.le, by
    rw [← add_div, h2, div_self hs.ne'], ?_⟩
  ext k; fin_cases k
  · have h0 : α * a 0 + β * b 0 = s * c 0 := by simpa [lift2] using congrFun heq 0
    simp; field_simp [hs.ne']; linarith
  · have h1 : α * a 1 + β * b 1 = s * c 1 := by simpa [lift2] using congrFun heq 1
    simp; field_simp [hs.ne']; linarith

private lemma seg_inter_of_lift {a b c d : E 2} {α β γ δ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hs : 0 < α + β)
    (heq : α • lift2 a + β • lift2 b = γ • lift2 c + δ • lift2 d) :
    ∃ z : E 2, z ∈ segment ℝ a b ∩ segment ℝ c d := by
  let s := α + β
  let z : E 2 := mkE ![(α * a 0 + β * b 0) / s, (α * a 1 + β * b 1) / s]
  have hlift : α • lift2 a + β • lift2 b = s • lift2 z := by
    ext k; fin_cases k <;> simp [lift2, z, s, mul_div_cancel₀ _ hs.ne']
  exact ⟨z, seg_of_lift hα hβ hs hlift, seg_of_lift hγ hδ hs (heq.symm.trans hlift)⟩

private lemma targetHalfDeg_shift :
    (∀ v : Fin 13, v.1 < 3 → targetHalfDeg ⟨v.1 + 1, by omega⟩ = 5) ∧
    (∀ v : Fin 13, 3 ≤ v.1 → v.1 < 7 → targetHalfDeg ⟨v.1 + 1, by omega⟩ = 4) ∧
    (∀ v : Fin 13, 7 ≤ v.1 → targetHalfDeg ⟨v.1 + 1, by omega⟩ = 3) := by decide

private lemma b3_quadrant_contradiction
    (e₀ e₁ e₂ : Fin 3 → ℝ) (pApex : E 2) (qpt : Fin 13 → E 2)
    (t₀ t₁ t₂ t₃ wN wS wE wW wD1 wD2 : Fin 13)
    (ht_rng : ∀ t ∈ [t₀, t₁, t₂, t₃], 3 ≤ t.1 ∧ t.1 < 7)
    (hwN : 7 ≤ wN.1) (hwS : 7 ≤ wS.1) (hwE : 7 ≤ wE.1) (hwW : 7 ≤ wW.1)
    (hwD1 : 7 ≤ wD1.1) (hwD2 : 7 ≤ wD2.1)
    (noCrossCone : ∀ (t w : Fin 13), 3 ≤ t.1 → t.1 < 7 → 7 ≤ w.1 →
      ∀ z : E 2, z ∈ segment ℝ (qpt 0) (qpt t) ∩ segment ℝ pApex (qpt w) → False)
    (U V W : ℝ)
    (hApex : lift2 pApex = U • e₀ + V • e₁ + W • e₂)
    (he₂_2 : e₂ 2 = 1)
    (hΦ_O : (0 : ℝ) • e₀ + (0 : ℝ) • e₁ + (1 : ℝ) • e₂ = lift2 (qpt 0))
    (prop3 : ∀ (t : Fin 13) (sx sy : ℝ),
      (t = t₀ ∧ sx = 1 ∧ sy = 1) ∨ (t = t₁ ∧ sx = -1 ∧ sy = -1) ∨
      (t = t₂ ∧ sx = 1 ∧ sy = -1) ∨ (t = t₃ ∧ sx = -1 ∧ sy = 1) →
      sx • e₀ + sy • e₁ + (1 : ℝ) • e₂ = (e₀ 2 * sx + e₁ 2 * sy + 1) • lift2 (qpt t) ∧
        e₀ 2 * sx + e₁ 2 * sy + 1 ≠ 0)
    (hD1 : (1 : ℝ) • e₀ + (1 : ℝ) • e₁ + (0 : ℝ) • e₂ = (e₀ 2 * 1 + e₁ 2 * 1 + 0) • lift2 (qpt wD1) ∧ e₀ 2 * 1 + e₁ 2 * 1 + 0 ≠ 0)
    (hD2 : (1 : ℝ) • e₀ + (-1 : ℝ) • e₁ + (0 : ℝ) • e₂ = (e₀ 2 * 1 + e₁ 2 * (-1) + 0) • lift2 (qpt wD2) ∧ e₀ 2 * 1 + e₁ 2 * (-1) + 0 ≠ 0)
    (hN : (0 : ℝ) • e₀ + (1 : ℝ) • e₁ + (1 : ℝ) • e₂ = (e₀ 2 * 0 + e₁ 2 * 1 + 1) • lift2 (qpt wN) ∧ e₀ 2 * 0 + e₁ 2 * 1 + 1 ≠ 0)
    (hS : (0 : ℝ) • e₀ + (-1 : ℝ) • e₁ + (1 : ℝ) • e₂ = (e₀ 2 * 0 + e₁ 2 * (-1) + 1) • lift2 (qpt wS) ∧ e₀ 2 * 0 + e₁ 2 * (-1) + 1 ≠ 0)
    (hE : (1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (1 : ℝ) • e₂ = (e₀ 2 * 1 + e₁ 2 * 0 + 1) • lift2 (qpt wE) ∧ e₀ 2 * 1 + e₁ 2 * 0 + 1 ≠ 0)
    (hW : (-1 : ℝ) • e₀ + (0 : ℝ) • e₁ + (1 : ℝ) • e₂ = (e₀ 2 * (-1) + e₁ 2 * 0 + 1) • lift2 (qpt wW) ∧ e₀ 2 * (-1) + e₁ 2 * 0 + 1 ≠ 0) :
    False := by
  let Φ : ℝ → ℝ → ℝ → (Fin 3 → ℝ) := fun x y z => x • e₀ + y • e₁ + z • e₂
  let a : ℝ := e₀ 2
  let b : ℝ := e₁ 2
  have Φ_two : ∀ x y z : ℝ, Φ x y z 2 = a * x + b * y + z := fun x y z => by
    simp [Φ, a, b, he₂_2]; ring
  change Φ 0 0 1 = lift2 (qpt 0) at hΦ_O
  change lift2 pApex = Φ U V W at hApex
  -- Deduce 0 < a*sx + b*sy + 1 for all four sign pairs (sx, sy) ∈ {±1}², hence |a| + |b| < 1!
  have signPos : ∀ (t w : Fin 13) (sx sy sd : ℝ),
      3 ≤ t.1 → t.1 < 7 → 7 ≤ w.1 → sd * sd = 1 →
      Φ sx sy 1 = (a * sx + b * sy + 1) • lift2 (qpt t) → a * sx + b * sy + 1 ≠ 0 →
      Φ (sd * sx) (sd * sy) 0 = (sd * (a * sx + b * sy)) • lift2 (qpt w) →
      0 < a * sx + b * sy + 1 := by
    intro t w sx sy sd ht1 ht2 hw hsd hΦt hμt hΦw
    by_contra hle
    have hneg : a * sx + b * sy + 1 < 0 := lt_of_le_of_ne (le_of_not_gt hle) hμt
    have hlin : (1 : ℝ) • lift2 (qpt 0) + (-(a * sx + b * sy + 1)) • lift2 (qpt t) =
        (-(a * sx + b * sy)) • lift2 (qpt w) := by
      have hvec : Φ 0 0 1 - Φ sx sy 1 = (-sd) • Φ (sd * sx) (sd * sy) 0 := by
        dsimp [Φ]; ext k
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination (sx * e₀ k + sy * e₁ k) * hsd
      change Φ 0 0 1 - Φ sx sy 1 = (-sd) • Φ (sd * sx) (sd * sy) 0 at hvec
      rw [hΦ_O, hΦt, hΦw, smul_smul] at hvec
      have hsc : -sd * (sd * (a * sx + b * sy)) = -(a * sx + b * sy) := by linear_combination -(a * sx + b * sy) * hsd
      rw [hsc] at hvec
      ext k; have := congrFun hvec k; simp at this ⊢; linarith
    have hmem : qpt w ∈ segment ℝ (qpt 0) (qpt t) :=
      seg_of_lift (by norm_num) (by linarith) (by linarith) hlin
    exact noCrossCone t w ht1 ht2 hw (qpt w) ⟨hmem, right_mem_segment ℝ _ _⟩
  have htr0 : 3 ≤ t₀.1 ∧ t₀.1 < 7 := ht_rng t₀ (by simp)
  have htr1 : 3 ≤ t₁.1 ∧ t₁.1 < 7 := ht_rng t₁ (by simp)
  have htr2 : 3 ≤ t₂.1 ∧ t₂.1 < 7 := ht_rng t₂ (by simp)
  have htr3 : 3 ≤ t₃.1 ∧ t₃.1 < 7 := ht_rng t₃ (by simp)
  have hp00 : 0 < a + b + 1 := by
    have hp := prop3 t₀ 1 1 (Or.inl ⟨rfl, rfl, rfl⟩)
    have := signPos t₀ wD1 1 1 1 htr0.1 htr0.2 hwD1 (by norm_num) hp.1 hp.2 (by convert hD1.1 using 2 <;> ring)
    linarith
  have hp11 : 0 < -a - b + 1 := by
    have hp := prop3 t₁ (-1) (-1) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    have := signPos t₁ wD1 (-1) (-1) (-1) htr1.1 htr1.2 hwD1 (by norm_num) hp.1 hp.2
      (by convert hD1.1 using 2 <;> ring)
    linarith
  have hp10 : 0 < a - b + 1 := by
    have hp := prop3 t₂ 1 (-1) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    have := signPos t₂ wD2 1 (-1) 1 htr2.1 htr2.2 hwD2 (by norm_num) hp.1 hp.2
      (by convert hD2.1 using 2 <;> ring)
    linarith
  have hp01 : 0 < -a + b + 1 := by
    have hp := prop3 t₃ (-1) 1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    have := signPos t₃ wD2 (-1) 1 (-1) htr3.1 htr3.2 hwD2 (by norm_num) hp.1 hp.2
      (by convert hD2.1 using 2 <;> ring)
    linarith
  have hab_lt : |a| + |b| < 1 := by
    rcases abs_cases a with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases abs_cases b with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  -- Final 4-quadrant contradiction on the apex pApex!
  have hE_Φ : lift2 pApex = Φ U V W := hApex
  have hE_two : a * U + b * V + W = 1 := by
    have := congrFun hE_Φ 2; rw [Φ_two] at this; simpa [lift2] using this.symm
  let M := max |U| |V|
  have hM_nn : 0 ≤ M := le_max_of_le_left (abs_nonneg U)
  have hWM : 1 ≤ W + M := by
    have haU : a * U ≤ |a| * M :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg a))
    have hbV : b * V ≤ |b| * M :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg b))
    have : (|a| + |b|) * M ≤ 1 * M := mul_le_mul_of_nonneg_right hab_lt.le hM_nn
    linarith
  have getT : ∀ sx sy : ℝ, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) →
      ∃ t : Fin 13, 3 ≤ t.1 ∧ t.1 < 7 ∧ 0 < a * sx + b * sy + 1 ∧
        Φ sx sy 1 = (a * sx + b * sy + 1) • lift2 (qpt t) := by
    intro sx sy hsx hsy
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl
    · exact ⟨t₀, htr0.1, htr0.2, by linarith, (prop3 t₀ 1 1 (Or.inl ⟨rfl, rfl, rfl⟩)).1⟩
    · exact ⟨t₂, htr2.1, htr2.2, by linarith, (prop3 t₂ 1 (-1) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))).1⟩
    · exact ⟨t₃, htr3.1, htr3.2, by linarith, (prop3 t₃ (-1) 1 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))).1⟩
    · exact ⟨t₁, htr1.1, htr1.2, by linarith, (prop3 t₁ (-1) (-1) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))).1⟩
  have killHoriz : ∀ (sx : ℝ) (w : Fin 13), (sx = 1 ∨ sx = -1) → |V| ≤ sx * U →
      7 ≤ w.1 → 0 < a * (-sx) + 1 → Φ (-sx) 0 1 = (a * (-sx) + 1) • lift2 (qpt w) → False := by
    intro sx w hsx hdom hw hμw hΦw
    have hsx2 : sx * sx = 1 := by rcases hsx with rfl | rfl <;> norm_num
    let sy : ℝ := if 0 ≤ V then 1 else -1
    have hsy : sy = 1 ∨ sy = -1 := by dsimp [sy]; split_ifs <;> simp
    have hsyV : sy * V = |V| := by
      dsimp [sy]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hsy2 : sy * (sy * V) = V := by rcases hsy with r | r <;> rw [r] <;> ring
    obtain ⟨t, ht1, ht2, hμt, hΦt⟩ := getT (-sx) sy
      (by rcases hsx with rfl | rfl <;> simp) hsy
    have hM_eq : M = sx * U := by
      have : |U| = sx * U := by
        have hnn : 0 ≤ sx * U := (abs_nonneg V).trans hdom
        rcases hsx with rfl | rfl
        · rw [one_mul] at hnn ⊢; exact abs_of_nonneg hnn
        · rw [abs_of_nonpos (by linarith)]; ring
      exact max_eq_left (this ▸ hdom) |>.trans this
    let αc := W + sx * U
    let βc := sy * V
    let γc := sx * U + βc
    have hαc : 0 < αc := by dsimp [αc]; linarith
    have hβc : 0 ≤ βc := by dsimp [βc]; rw [hsyV]; exact abs_nonneg V
    have hγc : 0 ≤ γc := by dsimp [γc]; linarith [abs_nonneg V]
    have hvec : αc • Φ 0 0 1 + βc • Φ (-sx) sy 1 = Φ U V W + γc • Φ (-sx) 0 1 := by
      dsimp [Φ, αc, βc, γc]; ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases hsx with rx | rx <;> rcases hsy with ry | ry <;> rw [rx, ry] <;> ring
    rw [hΦ_O, hΦt, ← hApex, hΦw, smul_smul, smul_smul] at hvec
    have hlin : αc • lift2 (qpt 0) + (βc * (a * (-sx) + b * sy + 1)) • lift2 (qpt t) =
        (1 : ℝ) • lift2 pApex + (γc * (a * (-sx) + 1)) • lift2 (qpt w) := by
      simpa using hvec
    obtain ⟨z, hz⟩ := seg_inter_of_lift hαc.le (mul_nonneg hβc hμt.le) zero_le_one
      (mul_nonneg hγc hμw.le) (by nlinarith) hlin
    exact noCrossCone t w ht1 ht2 hw z hz
  have killVert : ∀ (sy : ℝ) (w : Fin 13), (sy = 1 ∨ sy = -1) → |U| ≤ sy * V →
      7 ≤ w.1 → 0 < b * (-sy) + 1 → Φ 0 (-sy) 1 = (b * (-sy) + 1) • lift2 (qpt w) → False := by
    intro sy w hsy hdom hw hμw hΦw
    have hsy2 : sy * sy = 1 := by rcases hsy with rfl | rfl <;> norm_num
    let sx : ℝ := if 0 ≤ U then 1 else -1
    have hsx : sx = 1 ∨ sx = -1 := by dsimp [sx]; split_ifs <;> simp
    have hsxU : sx * U = |U| := by
      dsimp [sx]; split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
    have hsx2 : sx * (sx * U) = U := by rcases hsx with r | r <;> rw [r] <;> ring
    obtain ⟨t, ht1, ht2, hμt, hΦt⟩ := getT sx (-sy) hsx
      (by rcases hsy with rfl | rfl <;> simp)
    have hM_eq : M = sy * V := by
      have : |V| = sy * V := by
        have hnn : 0 ≤ sy * V := (abs_nonneg U).trans hdom
        rcases hsy with rfl | rfl
        · rw [one_mul] at hnn ⊢; exact abs_of_nonneg hnn
        · rw [abs_of_nonpos (by linarith)]; ring
      exact max_eq_right (this ▸ hdom) |>.trans this
    let αc := W + sy * V
    let βc := sx * U
    let γc := sy * V + βc
    have hαc : 0 < αc := by dsimp [αc]; linarith
    have hβc : 0 ≤ βc := by dsimp [βc]; rw [hsxU]; exact abs_nonneg U
    have hγc : 0 ≤ γc := by dsimp [γc]; linarith [abs_nonneg U]
    have hvec : αc • Φ 0 0 1 + βc • Φ sx (-sy) 1 = Φ U V W + γc • Φ 0 (-sy) 1 := by
      dsimp [Φ, αc, βc, γc]; ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases hsx with rx | rx <;> rcases hsy with ry | ry <;> rw [rx, ry] <;> ring
    rw [hΦ_O, hΦt, ← hApex, hΦw, smul_smul, smul_smul] at hvec
    have hlin : αc • lift2 (qpt 0) + (βc * (a * sx + b * (-sy) + 1)) • lift2 (qpt t) =
        (1 : ℝ) • lift2 pApex + (γc * (b * (-sy) + 1)) • lift2 (qpt w) := by
      simpa using hvec
    obtain ⟨z, hz⟩ := seg_inter_of_lift hαc.le (mul_nonneg hβc hμt.le) zero_le_one
      (mul_nonneg hγc hμw.le) (by nlinarith) hlin
    exact noCrossCone t w ht1 ht2 hw z hz
  rcases le_total |V| |U| with hUV | hVU
  · rcases le_total 0 U with hU | hU
    · exact killHoriz 1 wW (Or.inl rfl) (by rwa [one_mul, ← abs_of_nonneg hU])
        hwW (by linarith) (by convert hW.1 using 2; ring)
    · exact killHoriz (-1) wE (Or.inr rfl) (by have := abs_of_nonpos hU; linarith)
        hwE (by linarith) (by convert hE.1 using 2 <;> ring)
  · rcases le_total 0 V with hV | hV
    · exact killVert 1 wS (Or.inl rfl) (by rwa [one_mul, ← abs_of_nonneg hV])
        hwS (by linarith) (by convert hS.1 using 2; ring)
    · exact killVert (-1) wN (Or.inr rfl) (by have := abs_of_nonpos hV; linarith)
        hwN (by linarith) (by convert hN.1 using 2 <;> ring)


private lemma not_coverable_2_22 {n : ℕ} (e : Vert ≃ Fin n) :
    ¬ Coverable (G0.map e.toEmbedding) 2 22 := by
  classical
  rintro ⟨p, hdraw, L, hLfin, hcov⟩
  let G := G0.map e.toEmbedding
  let S : Finset (AffineSubspace ℝ (E 2)) := Finset.univ.image L
  have hScard : S.card ≤ 22 := Finset.card_image_le.trans (by simp)
  have hSfin : ∀ ℓ ∈ S, Module.finrank ℝ ℓ.direction = 1 := by
    intro ℓ hℓ; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hℓ; exact hLfin i
  have hScov : ∀ u v, G.Adj u v → ∃ ℓ ∈ S, p u ∈ ℓ ∧ p v ∈ ℓ := by
    intro u v huv; obtain ⟨i, h1, h2⟩ := hcov u v huv
    exact ⟨L i, Finset.mem_image_of_mem L (Finset.mem_univ i), h1, h2⟩
  let hv : Fin 14 → Fin n := fun h => e (.inl h)
  have hv_inj : Function.Injective hv := fun a b h => Sum.inl.inj (e.injective h)
  have hdeg : ∀ h : Fin 14, (G.neighborFinset (hv h)).card = 2 * targetHalfDeg h := by
    intro h
    rw [← deg_hub h]
    refine Finset.card_bij (fun x _ => e.symm x) ?_ ?_ ?_
    · intro x hx
      have := (G.mem_neighborFinset _ _).mp hx
      rw [SimpleGraph.map_adj] at this
      obtain ⟨a, b, hab, e1, rfl⟩ := this
      obtain rfl := e.injective e1
      exact (G0.mem_neighborFinset _ _).mpr (by simpa using hab)
    · intro x _ y _ hxy; exact e.symm.injective hxy
    · intro y hy
      have hy' : G.Adj (hv h) (e y) := by
        rw [SimpleGraph.map_adj]
        exact ⟨.inl h, y, (G0.mem_neighborFinset _ _).mp hy, rfl, rfl⟩
      exact ⟨e y, (G.mem_neighborFinset _ _).mpr hy', e.symm_apply_apply y⟩
  let A : Fin 14 → Finset (AffineSubspace ℝ (E 2)) := fun h => S.filter fun ℓ => p (hv h) ∈ ℓ
  have hA_card : ∀ h : Fin 14, targetHalfDeg h ≤ (A h).card := by
    intro h
    have hle : (G.neighborFinset (hv h)).card ≤ 2 * (A h).card := by
      convert deg_le_two_mul_lines hdraw hSfin hScov (hv h)
    rw [hdeg h] at hle; omega
  have hA_inter : ∀ h₁ h₂ : Fin 14, h₁ ≠ h₂ → (A h₁ ∩ A h₂).card ≤ 1 := by
    intro h₁ h₂ hne
    refine Finset.card_le_one.mpr fun ℓ₁ hm₁ ℓ₂ hm₂ => ?_
    obtain ⟨h1a, h1b⟩ := Finset.mem_inter.mp hm₁
    obtain ⟨h2a, h2b⟩ := Finset.mem_inter.mp hm₂
    exact line_eq_of_two_pts
      (hSfin ℓ₁ (Finset.mem_filter.mp h1a).1) (hSfin ℓ₂ (Finset.mem_filter.mp h2a).1)
      (hdraw.1.ne (hv_inj.ne hne))
      (Finset.mem_filter.mp h1a).2 (Finset.mem_filter.mp h1b).2
      (Finset.mem_filter.mp h2a).2 (Finset.mem_filter.mp h2b).2
  -- Split off 13 cone lines through the apex h = 0
  obtain ⟨𝒢, h𝒢sub, h𝒢card⟩ := Finset.exists_subset_card_eq (hA_card 0)
  have h𝒢S : 𝒢 ⊆ S := h𝒢sub.trans (Finset.filter_subset _ _)
  let P := S \ 𝒢
  have hPcard : P.card ≤ 9 := by
    have h1 : P.card = S.card - 𝒢.card := Finset.card_sdiff_of_subset h𝒢S
    have h2 : targetHalfDeg 0 = 13 := rfl
    omega
  let sh : Fin 13 → Fin 14 := fun v => ⟨v.1 + 1, by omega⟩
  have sh_inj : Function.Injective sh := fun a b h => Fin.ext (by simpa [sh] using Fin.ext_iff.mp h)
  let B : Fin 13 → Finset (AffineSubspace ℝ (E 2)) := fun v => A (sh v) ∩ P
  have hB_card : ∀ v : Fin 13, targetHalfDeg (sh v) - 1 ≤ (B v).card := by
    intro v
    have hAP : A (sh v) ∩ P = A (sh v) \ 𝒢 := by
      ext x; constructor
      · intro hx
        obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
        exact Finset.mem_sdiff.mpr ⟨h1, (Finset.mem_sdiff.mp h2).2⟩
      · intro hx
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
        exact Finset.mem_inter.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩⟩
    have hsplit : (A (sh v)).card = (A (sh v) ∩ P).card + (A (sh v) ∩ 𝒢).card := by
      rw [hAP, Finset.card_sdiff_add_card_inter]
    have hig : (A (sh v) ∩ 𝒢).card ≤ 1 :=
      (Finset.card_le_card (Finset.inter_subset_inter_left h𝒢sub)).trans
        (hA_inter (sh v) 0 (fun r => by have := congrArg Fin.val r; dsimp [sh] at this; omega))
    have hc := hA_card (sh v)
    change targetHalfDeg (sh v) - 1 ≤ (A (sh v) ∩ P).card; omega
  obtain ⟨ℓ, hℓ_inj, hB0, hB1, hB2,
    ⟨t₀, t₁, t₂, t₃, ht_rng, hBt₀, hBt₁, hBt₂, hBt₃⟩, htwos⟩ :=
    b3_combinatorial P hPcard B (fun _ => Finset.inter_subset_right)
      (fun u v huv => (Finset.card_le_card (Finset.inter_subset_inter
        Finset.inter_subset_left Finset.inter_subset_left)).trans
        (hA_inter (sh u) (sh v) (sh_inj.ne huv)))
      (fun v hv => by have := hB_card v; have := targetHalfDeg_shift.1 v hv; change targetHalfDeg (sh v) = 5 at this; omega)
      (fun v h1 h2 => by have := hB_card v; have := targetHalfDeg_shift.2.1 v h1 h2; change targetHalfDeg (sh v) = 4 at this; omega)
      (fun v hv => by have := hB_card v; have := targetHalfDeg_shift.2.2 v hv; change targetHalfDeg (sh v) = 3 at this; omega)
  have hℓ_memP : ∀ i : Fin 9, ℓ i ∈ P := fun i => by
    have subB : ∀ u : Fin 13, B u ⊆ P := fun _ => Finset.inter_subset_right
    fin_cases i
    · exact subB 0 (by rw [hB0]; simp)
    · exact subB 0 (by rw [hB0]; simp)
    · exact subB 1 (by rw [hB1]; simp)
    · exact subB 0 (by rw [hB0]; simp)
    · exact subB 0 (by rw [hB0]; simp)
    · exact subB 1 (by rw [hB1]; simp)
    · exact subB 1 (by rw [hB1]; simp)
    · exact subB 2 (by rw [hB2]; simp)
    · exact subB 2 (by rw [hB2]; simp)
  have hℓ_fin : ∀ i : Fin 9, Module.finrank ℝ (ℓ i).direction = 1 :=
    fun i => hSfin _ (Finset.sdiff_subset (hℓ_memP i))
  have onL : ∀ (v : Fin 13) (i : Fin 9), ℓ i ∈ B v → p (hv (sh v)) ∈ ℓ i := fun v i h =>
    (Finset.mem_filter.mp (Finset.mem_inter.mp h).1).2
  have offL : ∀ (v : Fin 13) (i : Fin 9), ℓ i ∉ B v → p (hv (sh v)) ∉ ℓ i := fun v i hnot hpv =>
    hnot (Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.sdiff_subset (hℓ_memP i), hpv⟩, hℓ_memP i⟩)
  have hmem_iff : ∀ (v : Fin 13) (i : Fin 9), p (hv (sh v)) ∈ ℓ i ↔ ℓ i ∈ B v :=
    fun v i => ⟨fun h => by by_contra hn; exact offL v i hn h, onL v i⟩
  -- Build homogeneous projective coordinates using dual bases (g₀, g₁, g₂) and (f₀, f₁, f₂)
  let qpt : Fin 13 → E 2 := fun v => p (hv (sh v))
  let g₀ := lift2 (qpt 2)  -- Xinf: on ℓ₁, ℓ₂, off ℓ₀
  let g₁ := lift2 (qpt 1)  -- Yinf: on ℓ₀, ℓ₂, off ℓ₁
  let g₂ := lift2 (qpt 0)  -- O:    on ℓ₀, ℓ₁, off ℓ₂
  choose fn hfn_nz hfn_iff using fun i : Fin 9 => line2_normal (ℓ i) (hℓ_fin i)
  have dot_iff : ∀ (v : Fin 13) (i : Fin 9), dot3 (fn i) (lift2 (qpt v)) = 0 ↔ ℓ i ∈ B v :=
    fun v i => (hfn_iff i (qpt v)).symm.trans (hmem_iff v i)
  have d00 : dot3 (fn 0) g₀ ≠ 0 := fun h => by rw [dot_iff 2 0, hB2] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega
  have d11 : dot3 (fn 1) g₁ ≠ 0 := fun h => by rw [dot_iff 1 1, hB1] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega
  have d22 : dot3 (fn 2) g₂ ≠ 0 := fun h => by rw [dot_iff 0 2, hB0] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega
  let f₀ : Fin 3 → ℝ := (dot3 (fn 0) g₀)⁻¹ • fn 0
  let f₁ : Fin 3 → ℝ := (dot3 (fn 1) g₁)⁻¹ • fn 1
  let f₂ : Fin 3 → ℝ := (dot3 (fn 2) g₂)⁻¹ • fn 2
  have dot_smul_l : ∀ (c : ℝ) (f g : Fin 3 → ℝ), dot3 (c • f) g = c * dot3 f g := by
    intro c f g; simp [dot3]; ring
  have dot_smul_r : ∀ (c : ℝ) (f g : Fin 3 → ℝ), dot3 f (c • g) = c * dot3 f g := by
    intro c f g; simp [dot3]; ring
  have dot_lin : ∀ (f x y z : Fin 3 → ℝ) (a b c : ℝ),
      dot3 f (a • x + b • y + c • z) = a * dot3 f x + b * dot3 f y + c * dot3 f z := by
    intro f x y z a b c; simp [dot3]; ring
  have f0g : dot3 f₀ g₀ = 1 ∧ dot3 f₀ g₁ = 0 ∧ dot3 f₀ g₂ = 0 := by
    refine ⟨by rw [dot_smul_l, inv_mul_cancel₀ d00], ?_, ?_⟩
    · rw [dot_smul_l, (dot_iff 1 0).mpr (by rw [hB1]; simp), mul_zero]
    · rw [dot_smul_l, (dot_iff 0 0).mpr (by rw [hB0]; simp), mul_zero]
  have f1g : dot3 f₁ g₀ = 0 ∧ dot3 f₁ g₁ = 1 ∧ dot3 f₁ g₂ = 0 := by
    refine ⟨?_, by rw [dot_smul_l, inv_mul_cancel₀ d11], ?_⟩
    · rw [dot_smul_l, (dot_iff 2 1).mpr (by rw [hB2]; simp), mul_zero]
    · rw [dot_smul_l, (dot_iff 0 1).mpr (by rw [hB0]; simp), mul_zero]
  have f2g : dot3 f₂ g₀ = 0 ∧ dot3 f₂ g₁ = 0 ∧ dot3 f₂ g₂ = 1 := by
    refine ⟨?_, ?_, by rw [dot_smul_l, inv_mul_cancel₀ d22]⟩
    · rw [dot_smul_l, (dot_iff 2 2).mpr (by rw [hB2]; simp), mul_zero]
    · rw [dot_smul_l, (dot_iff 1 2).mpr (by rw [hB1]; simp), mul_zero]
  -- Dual basis expansion in ℝ³
  have linInd : LinearIndependent ℝ ![g₀, g₁, g₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : c 0 • g₀ + c 1 • g₁ + c 2 • g₂ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    fin_cases i
    · have h0 : dot3 f₀ (c 0 • g₀ + c 1 • g₁ + c 2 • g₂) = 0 := by rw [hsum]; simp [dot3]
      rw [dot_lin, f0g.1, f0g.2.1, f0g.2.2] at h0; simp only [mul_one, mul_zero, add_zero] at h0; exact h0
    · have h0 : dot3 f₁ (c 0 • g₀ + c 1 • g₁ + c 2 • g₂) = 0 := by rw [hsum]; simp [dot3]
      rw [dot_lin, f1g.1, f1g.2.1, f1g.2.2] at h0; simp only [mul_one, mul_zero, add_zero, zero_add] at h0; exact h0
    · have h0 : dot3 f₂ (c 0 • g₀ + c 1 • g₁ + c 2 • g₂) = 0 := by rw [hsum]; simp [dot3]
      rw [dot_lin, f2g.1, f2g.2.1, f2g.2.2] at h0; simp only [mul_one, mul_zero, add_zero, zero_add] at h0; exact h0
  have basis_expand : ∀ w : Fin 3 → ℝ,
      w = dot3 f₀ w • g₀ + dot3 f₁ w • g₁ + dot3 f₂ w • g₂ := by
    intro w
    let bas := basisOfLinearIndependentOfCardEqFinrank linInd
      (by rw [Module.finrank_fin_fun, Fintype.card_fin])
    have hw : w = bas.repr w 0 • g₀ + bas.repr w 1 • g₁ + bas.repr w 2 • g₂ := by
      have hs := (bas.sum_repr w).symm
      rw [Fin.sum_univ_three] at hs
      simpa [bas, coe_basisOfLinearIndependentOfCardEqFinrank, add_assoc] using hs
    have c0 : dot3 f₀ w = bas.repr w 0 := by
      have := congrArg (dot3 f₀) hw; rw [dot_lin, f0g.1, f0g.2.1, f0g.2.2] at this
      simp only [mul_one, mul_zero, add_zero] at this; exact this
    have c1 : dot3 f₁ w = bas.repr w 1 := by
      have := congrArg (dot3 f₁) hw; rw [dot_lin, f1g.1, f1g.2.1, f1g.2.2] at this
      simp only [mul_one, mul_zero, add_zero, zero_add] at this; exact this
    have c2 : dot3 f₂ w = bas.repr w 2 := by
      have := congrArg (dot3 f₂) hw; rw [dot_lin, f2g.1, f2g.2.1, f2g.2.2] at this
      simp only [mul_one, mul_zero, add_zero, zero_add] at this; exact this
    rw [c0, c1, c2]; exact hw
  -- Normalize using t₀ (with B t₀ = {ℓ 3, ℓ 5, ℓ 7})
  let r₀ := dot3 f₀ (lift2 (qpt t₀))
  let r₁ := dot3 f₁ (lift2 (qpt t₀))
  let r₂ := dot3 f₂ (lift2 (qpt t₀))
  have hr₀ : r₀ ≠ 0 := by
    dsimp [r₀, f₀]; rw [dot_smul_l]; refine mul_ne_zero (inv_ne_zero d00) ?_
    intro h; rw [dot_iff, hBt₀] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega
  have hr₁ : r₁ ≠ 0 := by
    dsimp [r₁, f₁]; rw [dot_smul_l]; refine mul_ne_zero (inv_ne_zero d11) ?_
    intro h; rw [dot_iff, hBt₀] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega
  have hr₂ : r₂ ≠ 0 := by
    dsimp [r₂, f₂]; rw [dot_smul_l]; refine mul_ne_zero (inv_ne_zero d22) ?_
    intro h; rw [dot_iff, hBt₀] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega
  let e₀ : Fin 3 → ℝ := (r₀ / r₂) • g₀
  let e₁ : Fin 3 → ℝ := (r₁ / r₂) • g₁
  let e₂ : Fin 3 → ℝ := g₂
  let Φ : ℝ → ℝ → ℝ → (Fin 3 → ℝ) := fun x y z => x • e₀ + y • e₁ + z • e₂
  -- Normalized coordinates of any w ∈ ℝ³: w = Φ (X w) (Y w) (Z w)
  let X : (Fin 3 → ℝ) → ℝ := fun w => (r₂ / r₀) * dot3 f₀ w
  let Y : (Fin 3 → ℝ) → ℝ := fun w => (r₂ / r₁) * dot3 f₁ w
  let Z : (Fin 3 → ℝ) → ℝ := fun w => dot3 f₂ w
  have Φ_expand : ∀ w : Fin 3 → ℝ, w = Φ (X w) (Y w) (Z w) := by
    intro w
    dsimp [Φ, X, Y, Z, e₀, e₁, e₂]
    rw [smul_smul, smul_smul,
      show r₂ / r₀ * dot3 f₀ w * (r₀ / r₂) = dot3 f₀ w by field_simp [hr₀, hr₂],
      show r₂ / r₁ * dot3 f₁ w * (r₁ / r₂) = dot3 f₁ w by field_simp [hr₁, hr₂]]
    exact basis_expand w
  have X_zero : ∀ v : Fin 13, X (lift2 (qpt v)) = 0 ↔ ℓ 0 ∈ B v := fun v => by
    dsimp [X, f₀]; rw [dot_smul_l, mul_eq_zero, mul_eq_zero]
    simp [div_ne_zero hr₂ hr₀, inv_ne_zero d00, dot_iff]
  have Y_zero : ∀ v : Fin 13, Y (lift2 (qpt v)) = 0 ↔ ℓ 1 ∈ B v := fun v => by
    dsimp [Y, f₁]; rw [dot_smul_l, mul_eq_zero, mul_eq_zero]
    simp [div_ne_zero hr₂ hr₁, inv_ne_zero d11, dot_iff]
  have Z_zero : ∀ v : Fin 13, Z (lift2 (qpt v)) = 0 ↔ ℓ 2 ∈ B v := fun v => by
    dsimp [Z, f₂]; rw [dot_smul_l, mul_eq_zero]
    simp [inv_ne_zero d22, dot_iff]
  have dot_Φ : ∀ (i : Fin 9) (w : Fin 3 → ℝ),
      dot3 (fn i) w = X w * dot3 (fn i) e₀ + Y w * dot3 (fn i) e₁ + Z w * dot3 (fn i) e₂ := by
    intro i w; conv_lhs => rw [Φ_expand w]
    exact dot_lin (fn i) e₀ e₁ e₂ _ _ _
  have t₀_coords : X (lift2 (qpt t₀)) = r₂ ∧ Y (lift2 (qpt t₀)) = r₂ ∧ Z (lift2 (qpt t₀)) = r₂ :=
    ⟨div_mul_cancel₀ r₂ hr₀, div_mul_cancel₀ r₂ hr₁, rfl⟩
  -- Equations of ℓ₃..ℓ₈ in (X, Y, Z) coordinates
  have line_rel : ∀ (i : Fin 9) (c : ℝ),
      (∀ v : Fin 13, ℓ i ∈ B v →
        (i = 3 ∨ i = 4) ∧ Y (lift2 (qpt v)) = c * X (lift2 (qpt v))) ∨ True := fun _ _ => Or.inr trivial
  clear line_rel
  have fn_e2_zero : ∀ i : Fin 9, ℓ i ∈ B 0 → dot3 (fn i) e₂ = 0 :=
    fun i h => (dot_iff 0 i).mpr h
  have fn_e1_zero : ∀ i : Fin 9, ℓ i ∈ B 1 → dot3 (fn i) e₁ = 0 := fun i h => by
    dsimp [e₁]; rw [dot_smul_r, (dot_iff 1 i).mpr h, mul_zero]
  have fn_e0_zero : ∀ i : Fin 9, ℓ i ∈ B 2 → dot3 (fn i) e₀ = 0 := fun i h => by
    dsimp [e₀]; rw [dot_smul_r, (dot_iff 2 i).mpr h, mul_zero]
  -- ℓ₃: X = Y; ℓ₅: X = Z; ℓ₇: Y = Z
  have eq_l3 : ∀ v : Fin 13, ℓ 3 ∈ B v → X (lift2 (qpt v)) = Y (lift2 (qpt v)) := by
    have hz2 := fn_e2_zero 3 (by rw [hB0]; simp)
    have hne1 : dot3 (fn 3) e₁ ≠ 0 := fun h => by
      have : dot3 (fn 3) g₁ = 0 := by
        dsimp [e₁] at h; rw [dot_smul_r] at h
        exact (mul_eq_zero.mp h).resolve_left (div_ne_zero hr₁ hr₂)
      have hm := (dot_iff 1 3).mp this; rw [hB1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at hm; omega
    have ht0 : dot3 (fn 3) (lift2 (qpt t₀)) = 0 := (dot_iff t₀ 3).mpr (by rw [hBt₀]; simp)
    rw [dot_Φ, t₀_coords.1, t₀_coords.2.1, hz2] at ht0
    have hsum : dot3 (fn 3) e₀ = -dot3 (fn 3) e₁ := by
      have : r₂ * (dot3 (fn 3) e₀ + dot3 (fn 3) e₁) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hr₂]
    intro v hv
    have h := (dot_iff v 3).mpr hv; rw [dot_Φ, hz2, hsum] at h
    have : dot3 (fn 3) e₁ * (Y (lift2 (qpt v)) - X (lift2 (qpt v))) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hne1]
  have eq_l5 : ∀ v : Fin 13, ℓ 5 ∈ B v → X (lift2 (qpt v)) = Z (lift2 (qpt v)) := by
    have hz1 := fn_e1_zero 5 (by rw [hB1]; simp)
    have hne2 : dot3 (fn 5) e₂ ≠ 0 := fun h => by
      have hm := (dot_iff 0 5).mp h; rw [hB0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at hm; omega
    have ht0 : dot3 (fn 5) (lift2 (qpt t₀)) = 0 := (dot_iff t₀ 5).mpr (by rw [hBt₀]; simp)
    rw [dot_Φ, t₀_coords.1, t₀_coords.2.2, hz1] at ht0
    have hsum : dot3 (fn 5) e₀ = -dot3 (fn 5) e₂ := by
      have : r₂ * (dot3 (fn 5) e₀ + dot3 (fn 5) e₂) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hr₂]
    intro v hv
    have h := (dot_iff v 5).mpr hv; rw [dot_Φ, hz1, hsum] at h
    have : dot3 (fn 5) e₂ * (Z (lift2 (qpt v)) - X (lift2 (qpt v))) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hne2]
  have eq_l7 : ∀ v : Fin 13, ℓ 7 ∈ B v → Y (lift2 (qpt v)) = Z (lift2 (qpt v)) := by
    have hz0 := fn_e0_zero 7 (by rw [hB2]; simp)
    have hne2 : dot3 (fn 7) e₂ ≠ 0 := fun h => by
      have hm := (dot_iff 0 7).mp h; rw [hB0] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at hm; omega
    have ht0 : dot3 (fn 7) (lift2 (qpt t₀)) = 0 := (dot_iff t₀ 7).mpr (by rw [hBt₀]; simp)
    rw [dot_Φ, t₀_coords.2.1, t₀_coords.2.2, hz0] at ht0
    have hsum : dot3 (fn 7) e₁ = -dot3 (fn 7) e₂ := by
      have : r₂ * (dot3 (fn 7) e₁ + dot3 (fn 7) e₂) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hr₂]
    intro v hv
    have h := (dot_iff v 7).mpr hv; rw [dot_Φ, hz0, hsum] at h
    have : dot3 (fn 7) e₂ * (Z (lift2 (qpt v)) - Y (lift2 (qpt v))) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hne2]
  -- ℓ₄: Y = α X; deduce α = -1 from t₂ = {4,5,8}, t₁ = {3,6,8}, t₃ = {4,6,7}
  have hne4_1 : dot3 (fn 4) e₁ ≠ 0 := fun h => by
    dsimp [e₁] at h; rw [dot_smul_r] at h
    have hm := (dot_iff 1 4).mp ((mul_eq_zero.mp h).resolve_left (div_ne_zero hr₁ hr₂))
    rw [hB1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at hm; omega
  let α : ℝ := -dot3 (fn 4) e₀ / dot3 (fn 4) e₁
  have eq_l4_α : ∀ v : Fin 13, ℓ 4 ∈ B v → Y (lift2 (qpt v)) = α * X (lift2 (qpt v)) := by
    have hz2 := fn_e2_zero 4 (by rw [hB0]; simp)
    intro v hv
    have h := (dot_iff v 4).mpr hv; rw [dot_Φ, hz2] at h
    dsimp [α]; field_simp [hne4_1]; linarith
  have hZt₂ : Z (lift2 (qpt t₂)) ≠ 0 := fun h => by rw [Z_zero, hBt₂] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega
  have hα_ne1 : α ≠ 1 := by
    intro hα1
    have hX := eq_l5 t₂ (by rw [hBt₂]; simp)
    have hY := eq_l4_α t₂ (by rw [hBt₂]; simp)
    rw [hα1, one_mul, hX] at hY
    -- t₂ satisfies X = Y = Z, so lies on ℓ₃!
    have hz2 := fn_e2_zero 3 (by rw [hB0]; simp)
    have ht0 := (dot_iff t₀ 3).mpr (by rw [hBt₀]; simp)
    rw [dot_Φ, t₀_coords.1, t₀_coords.2.1, hz2] at ht0
    have hsum : dot3 (fn 3) e₀ + dot3 (fn 3) e₁ = 0 :=
      (mul_eq_zero.mp (show r₂ * (dot3 (fn 3) e₀ + dot3 (fn 3) e₁) = 0 by linear_combination ht0)).resolve_left hr₂
    have ht2 : dot3 (fn 3) (lift2 (qpt t₂)) = 0 := by rw [dot_Φ, hX, hY, hz2]; linear_combination Z (lift2 (qpt t₂)) * hsum
    have hm := (dot_iff t₂ 3).mp ht2; rw [hBt₂] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at hm; omega
  have eq_l8_α : ∀ v : Fin 13, ℓ 8 ∈ B v → Y (lift2 (qpt v)) = α * Z (lift2 (qpt v)) := by
    have hz0 := fn_e0_zero 8 (by rw [hB2]; simp)
    have hne1 : dot3 (fn 8) e₁ ≠ 0 := fun h => by
      dsimp [e₁] at h; rw [dot_smul_r] at h
      have hm := (dot_iff 1 8).mp ((mul_eq_zero.mp h).resolve_left (div_ne_zero hr₁ hr₂))
      rw [hB1] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at hm; omega
    have ht2 := (dot_iff t₂ 8).mpr (by rw [hBt₂]; simp)
    have hX := eq_l5 t₂ (by rw [hBt₂]; simp)
    have hY := eq_l4_α t₂ (by rw [hBt₂]; simp); rw [hX] at hY
    rw [dot_Φ, hz0, hY] at ht2
    have hrel : dot3 (fn 8) e₂ = -α * dot3 (fn 8) e₁ := by
      have : Z (lift2 (qpt t₂)) * (α * dot3 (fn 8) e₁ + dot3 (fn 8) e₂) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hZt₂]
    intro v hv
    have h := (dot_iff v 8).mpr hv; rw [dot_Φ, hz0, hrel] at h
    have : dot3 (fn 8) e₁ * (Y (lift2 (qpt v)) - α * Z (lift2 (qpt v))) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hne1]
  have eq_l6_α : ∀ v : Fin 13, ℓ 6 ∈ B v → X (lift2 (qpt v)) = α * Z (lift2 (qpt v)) := by
    have hz1 := fn_e1_zero 6 (by rw [hB1]; simp)
    have hne0 : dot3 (fn 6) e₀ ≠ 0 := fun h => by
      dsimp [e₀] at h; rw [dot_smul_r] at h
      have hm := (dot_iff 2 6).mp ((mul_eq_zero.mp h).resolve_left (div_ne_zero hr₀ hr₂))
      rw [hB2] at hm; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at hm; omega
    have hZt₁ : Z (lift2 (qpt t₁)) ≠ 0 := fun h => by rw [Z_zero, hBt₁] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega
    have hY := eq_l8_α t₁ (by rw [hBt₁]; simp)
    have hX := (eq_l3 t₁ (by rw [hBt₁]; simp)).trans hY
    have ht1 := (dot_iff t₁ 6).mpr (by rw [hBt₁]; simp)
    rw [dot_Φ, hz1, hX] at ht1
    have hrel : dot3 (fn 6) e₂ = -α * dot3 (fn 6) e₀ := by
      have : Z (lift2 (qpt t₁)) * (α * dot3 (fn 6) e₀ + dot3 (fn 6) e₂) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hZt₁]
    intro v hv
    have h := (dot_iff v 6).mpr hv; rw [dot_Φ, hz1, hrel] at h
    have : dot3 (fn 6) e₀ * (X (lift2 (qpt v)) - α * Z (lift2 (qpt v))) = 0 := by linarith
    linarith [(mul_eq_zero.mp this).resolve_left hne0]
  have hα : α = -1 := by
    have hZt₃ : Z (lift2 (qpt t₃)) ≠ 0 := fun h => by rw [Z_zero, hBt₃] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega
    have hX := eq_l6_α t₃ (by rw [hBt₃]; simp)
    have hY1 := eq_l4_α t₃ (by rw [hBt₃]; simp)
    have hY2 := eq_l7 t₃ (by rw [hBt₃]; simp)
    rw [hX, hY2] at hY1
    have : Z (lift2 (qpt t₃)) * ((α - 1) * (α + 1)) = 0 := by nlinarith
    have := ((mul_eq_zero.mp this).resolve_left hZt₃)
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hα_ne1))
  -- Homogeneous proportionality Φ x y z = μ • lift2 (qpt v), with μ = a*x + b*y + z
  let a : ℝ := e₀ 2
  let b : ℝ := e₁ 2
  have he₂_2 : e₂ 2 = 1 := rfl
  have Φ_two : ∀ x y z : ℝ, Φ x y z 2 = a * x + b * y + z := by
    intro x y z; simp [Φ, a, b, he₂_2]; ring
  have propOf : ∀ (v : Fin 13) (x y z : ℝ),
      (∃ c : ℝ, c ≠ 0 ∧ X (lift2 (qpt v)) = c * x ∧ Y (lift2 (qpt v)) = c * y ∧
        Z (lift2 (qpt v)) = c * z) →
      Φ x y z = (a * x + b * y + z) • lift2 (qpt v) ∧ a * x + b * y + z ≠ 0 := by
    rintro v x y z ⟨c, hc, hx, hy, hz⟩
    have h1 : lift2 (qpt v) = c • Φ x y z := by
      conv_lhs => rw [Φ_expand (lift2 (qpt v)), hx, hy, hz]
      dsimp [Φ]; ext k; simp; ring
    have h2 : Φ x y z = c⁻¹ • lift2 (qpt v) := by rw [h1, inv_smul_smul₀ hc]
    have h3 : a * x + b * y + z = c⁻¹ := by
      have := congrFun h2 2; rw [Φ_two] at this; simpa [lift2] using this
    exact ⟨h3 ▸ h2, h3 ▸ inv_ne_zero hc⟩
  have hΦ_O : Φ 0 0 1 = lift2 (qpt 0) := by simp [Φ, e₂, g₂]
  have prop3 : ∀ (t : Fin 13) (sx sy : ℝ),
      (t = t₀ ∧ sx = 1 ∧ sy = 1 ∨ t = t₁ ∧ sx = -1 ∧ sy = -1 ∨
       t = t₂ ∧ sx = 1 ∧ sy = -1 ∨ t = t₃ ∧ sx = -1 ∧ sy = 1) →
      Φ sx sy 1 = (a * sx + b * sy + 1) • lift2 (qpt t) ∧ a * sx + b * sy + 1 ≠ 0 := by
    intro t sx sy h
    apply propOf
    rcases h with ⟨rt, rfl, rfl⟩ | ⟨rt, rfl, rfl⟩ | ⟨rt, rfl, rfl⟩ | ⟨rt, rfl, rfl⟩ <;> rw [rt]
    · exact ⟨Z (lift2 (qpt t₀)), fun h => by rw [Z_zero, hBt₀] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega,
        by linarith [eq_l5 t₀ (by rw [hBt₀]; simp)],
        by linarith [eq_l7 t₀ (by rw [hBt₀]; simp)], by ring⟩
    · have hY := eq_l8_α t₁ (by rw [hBt₁]; simp); rw [hα] at hY
      have hX := (eq_l3 t₁ (by rw [hBt₁]; simp)).trans hY
      exact ⟨Z (lift2 (qpt t₁)), fun h => by rw [Z_zero, hBt₁] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega,
        by linarith, by linarith, by ring⟩
    · have hX := eq_l5 t₂ (by rw [hBt₂]; simp)
      have hY := eq_l8_α t₂ (by rw [hBt₂]; simp); rw [hα] at hY
      exact ⟨Z (lift2 (qpt t₂)), hZt₂, by linarith, by linarith, by ring⟩
    · have hX := eq_l6_α t₃ (by rw [hBt₃]; simp); rw [hα] at hX
      have hY := eq_l7 t₃ (by rw [hBt₃]; simp)
      exact ⟨Z (lift2 (qpt t₃)), fun h => by rw [Z_zero, hBt₃] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega,
        by linarith, by linarith, by ring⟩
  -- Helper: a cross edge (O, sh t) cannot meet a cone edge (0, sh w) when t is a 3-block and w a 2-block
  have noCrossCone : ∀ (t w : Fin 13), 3 ≤ t.1 → t.1 < 7 → 7 ≤ w.1 →
      ∀ z : E 2, z ∈ segment ℝ (qpt 0) (qpt t) ∩ segment ℝ (p (hv 0)) (qpt w) → False := by
    intro t w ht1 ht2 hw z hz
    have hadj1 : G.Adj (hv (sh 0)) (hv (sh t)) := by
      simp only [G, hv, SimpleGraph.map_adj]
      have hne0 : sh t ≠ 0 := fun r => by have := congrArg Fin.val r; dsimp [sh] at this; omega
      have hth : isThreeHub (sh t) = true := by simp only [isThreeHub, sh, decide_eq_true_eq]; omega
      refine ⟨.inl (sh 0), .inl (sh t), Or.inr ⟨fun r => hne0 (Sum.inl.inj r), ?_⟩, rfl, rfl⟩
      simp only [vParent, hubParent, hne0, hth, ↓reduceIte]; rfl
    have hadj2 : G.Adj (hv 0) (hv (sh w)) := by
      simp only [G, hv, SimpleGraph.map_adj]
      have hne0 : sh w ≠ 0 := fun r => by have := congrArg Fin.val r; dsimp [sh] at this; omega
      have hth : isThreeHub (sh w) = false := by simp only [isThreeHub, sh, decide_eq_false_iff_not]; omega
      refine ⟨.inl 0, .inl (sh w), Or.inr ⟨fun r => hne0 (Sum.inl.inj r), ?_⟩, rfl, rfl⟩
      simp only [vParent, hubParent, hne0, hth, ↓reduceIte, Bool.false_eq_true]
    have hdisj : ∀ a b : Fin 14, (a = sh 0 ∨ a = sh t) → (b = 0 ∨ b = sh w) → a ≠ b := by
      intro a b ha hb r
      have rv := congrArg Fin.val r
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> dsimp [sh] at rv <;> omega
    have hne_e : s(hv (sh 0), hv (sh t)) ≠ s(hv 0, hv (sh w)) := by
      intro r
      rcases Sym2.eq_iff.mp r with ⟨r1, _⟩ | ⟨r1, _⟩
      · exact hdisj _ _ (Or.inl rfl) (Or.inl rfl) (hv_inj r1)
      · exact hdisj _ _ (Or.inl rfl) (Or.inr rfl) (hv_inj r1)
    obtain ⟨u, hu1, hu2, _⟩ := hdraw.2 _ _ _ _ hadj1 hadj2 hne_e z hz
    rcases hu1 with rfl | rfl <;> rcases hu2 with h | h
    · exact hdisj _ _ (Or.inl rfl) (Or.inl rfl) (hv_inj h)
    · exact hdisj _ _ (Or.inl rfl) (Or.inr rfl) (hv_inj h)
    · exact hdisj _ _ (Or.inr rfl) (Or.inl rfl) (hv_inj h)
    · exact hdisj _ _ (Or.inr rfl) (Or.inr rfl) (hv_inj h)
  -- Obtain the 6 two-block vertices with their exact homogeneous coordinates
  obtain ⟨wN, hwN, hBwN⟩ := htwos {ℓ 0, ℓ 7} (by simp)
  obtain ⟨wS, hwS, hBwS⟩ := htwos {ℓ 0, ℓ 8} (by simp)
  obtain ⟨wE, hwE, hBwE⟩ := htwos {ℓ 1, ℓ 5} (by simp)
  obtain ⟨wW, hwW, hBwW⟩ := htwos {ℓ 1, ℓ 6} (by simp)
  obtain ⟨wD1, hwD1, hBwD1⟩ := htwos {ℓ 2, ℓ 3} (by simp)
  obtain ⟨wD2, hwD2, hBwD2⟩ := htwos {ℓ 2, ℓ 4} (by simp)
  have hD1 := propOf wD1 1 1 0 ⟨X (lift2 (qpt wD1)),
    fun h => by rw [X_zero, hBwD1] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega, by ring,
    by linarith [eq_l3 wD1 (by rw [hBwD1]; simp)],
    by rw [(Z_zero wD1).mpr (by rw [hBwD1]; simp)]; ring⟩
  have hD2 := propOf wD2 1 (-1) 0 ⟨X (lift2 (qpt wD2)),
    fun h => by rw [X_zero, hBwD2] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega, by ring,
    by have := eq_l4_α wD2 (by rw [hBwD2]; simp); rw [hα] at this; linarith,
    by rw [(Z_zero wD2).mpr (by rw [hBwD2]; simp)]; ring⟩
  have hN := propOf wN 0 1 1 ⟨Z (lift2 (qpt wN)),
    fun h => by rw [Z_zero, hBwN] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega,
    by rw [(X_zero wN).mpr (by rw [hBwN]; simp)]; ring,
    by linarith [eq_l7 wN (by rw [hBwN]; simp)], by ring⟩
  have hS := propOf wS 0 (-1) 1 ⟨Z (lift2 (qpt wS)),
    fun h => by rw [Z_zero, hBwS] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega,
    by rw [(X_zero wS).mpr (by rw [hBwS]; simp)]; ring,
    by have := eq_l8_α wS (by rw [hBwS]; simp); rw [hα] at this; linarith, by ring⟩
  have hE := propOf wE 1 0 1 ⟨Z (lift2 (qpt wE)),
    fun h => by rw [Z_zero, hBwE] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega,
    by linarith [eq_l5 wE (by rw [hBwE]; simp)],
    by rw [(Y_zero wE).mpr (by rw [hBwE]; simp)]; ring, by ring⟩
  have hW := propOf wW (-1) 0 1 ⟨Z (lift2 (qpt wW)),
    fun h => by rw [Z_zero, hBwW] at h; simp only [Finset.mem_insert, Finset.mem_singleton, hℓ_inj.eq_iff] at h; omega,
    by have := eq_l6_α wW (by rw [hBwW]; simp); rw [hα] at this; linarith,
    by rw [(Y_zero wW).mpr (by rw [hBwW]; simp)]; ring, by ring⟩
  exact b3_quadrant_contradiction e₀ e₁ e₂ (p (hv 0)) qpt
    t₀ t₁ t₂ t₃ wN wS wE wW wD1 wD2 ht_rng hwN hwS hwE hwW hwD1 hwD2
    noCrossCone (X (lift2 (p (hv 0)))) (Y (lift2 (p (hv 0)))) (Z (lift2 (p (hv 0))))
    (Φ_expand (lift2 (p (hv 0)))) he₂_2 hΦ_O prop3
    hD1 hD2 hN hS hE hW

/-! ### 6. Monotonicity of `Coverable` and final theorem -/

private lemma coverable_mono {n d k₁ k₂ : ℕ} {G : SimpleGraph (Fin n)}
    (hedg : ∃ u v, G.Adj u v) (hle : k₁ ≤ k₂) (h : Coverable G d k₁) :
    Coverable G d k₂ := by
  obtain ⟨p, hdraw, L, hfin, hcov⟩ := h
  obtain ⟨u₀, v₀, hadj₀⟩ := hedg
  obtain ⟨i₀, _, _⟩ := hcov u₀ v₀ hadj₀
  let L' : Fin k₂ → AffineSubspace ℝ (E d) := fun j =>
    if hj : j.1 < k₁ then L ⟨j.1, hj⟩ else L i₀
  refine ⟨p, hdraw, L', fun j => ?_, fun u v huv => ?_⟩
  · by_cases hj : j.1 < k₁
    · have hL : L' j = L ⟨j.1, hj⟩ := dif_pos hj
      rw [hL]; exact hfin _
    · have hL : L' j = L i₀ := dif_neg hj
      rw [hL]; exact hfin i₀
  · obtain ⟨i, h1, h2⟩ := hcov u v huv
    refine ⟨⟨i.1, lt_of_lt_of_le i.2 hle⟩, ?_, ?_⟩ <;> simp [L', i.2, h1, h2]

theorem main_proof : ∃ (n : ℕ) (G : SimpleGraph (Fin n)), G.IsTree ∧ rho G 3 < rho G 2 := by
  let e := Fintype.equivFin Vert
  let G : SimpleGraph (Fin (Fintype.card Vert)) := G0.map e.toEmbedding
  have htree : G.IsTree := by
    let iso : G0 ≃g G := SimpleGraph.Iso.map e G0
    exact iso.isTree_iff.mp G0_isTree
  have hedg : ∃ u v, G.Adj u v :=
    ⟨e (.inl 0), e (.inl 1), by
      simp only [G, SimpleGraph.map_adj]
      exact ⟨.inl 0, .inl 1, Or.inr ⟨by simp, by simp [vParent, hubParent, isThreeHub]⟩, rfl, rfl⟩⟩
  have h3 : rho G 3 ≤ 22 := Nat.sInf_le (coverable_3_22 e)
  have h2 : 23 ≤ rho G 2 := by
    refine le_csInf coverable_2_nonempty fun k hk => ?_
    by_contra hlt
    exact not_coverable_2_22 e (coverable_mono hedg (by omega) hk)
  exact ⟨Fintype.card Vert, G, htree, by omega⟩

end Mo263667Proof

theorem OMA.solution : type_of% @OMA.S_mo_263667.main :=
  Mo263667Proof.main_proof
