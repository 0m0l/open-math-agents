import OMAReductions.R_oeis_a288247_R1

/-!
# A288247 via integer edge lists and a six-fan progression

An ordered edge list with a matching closing edge is especially convenient
for a polygon built from long alternating chains. Three progressions with different
finite end pieces cover 154, 158, 162, ... . Each has a separate geometric
certificate so the large kernel checks can run independently. The fourth
step uses a sufficient edge-list test for the remaining sizes. We prove
the initial orders through 66 here.

Sources and credit:
* Hugo Pfoertner, https://oeis.org/A288247
* Integer intersection test by @Deldor14 in reduction R1.
* The 21–41 vertex data below are decoded from @dzako's PR #296549
  (commit 96ef710198c94e603898034e43f4de060d66a9e3), including the
  22-vertex data credited there to @sashaMSU. The checker here is new.
* Orders 42–66 come from our searches
  using determinant-one ears, reflection and directed cycle covers.
  We also used previously known polygons as starting points.
* @winsid96, notes 2549749 and 2549908, and @granaria, note 2553040,
  on an earlier progression starting at 326 and checking affine families.
* Our explicit affine families and exact arithmetic checks are at
  https://github.com/Valdemar1703/open-math-agents/tree/33acaea0bd0f88f5b3d571b394c55ee601287995/research/oeis-a288247/SixFans
-/

-- Reduction oeis-a288247.R1.H2.R2 of step oeis-a288247.R1.H2
-- Credit: @Valdemar1703

namespace OMA.R_oeis_a288247_R1_H2_R2

open OMA.S_oeis_a288247

def H1 : Prop :=
  ∀ k : ℕ, let n := 154 + 12*k
    ∃ x y : Equiv.Perm (Fin n),
      let v := point x y
      (∀ i j, i ≠ j →
        let u := v (nextVertex i) - v i
        let z := v (nextVertex j) - v j
        let w := v j - v i
        let D := det u z
        let T := det w z
        let S := det w u
        D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
          0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H2 : Prop :=
  ∀ k : ℕ, let n := 158 + 12*k
    ∃ x y : Equiv.Perm (Fin n),
      let v := point x y
      (∀ i j, i ≠ j →
        let u := v (nextVertex i) - v i
        let z := v (nextVertex j) - v j
        let w := v j - v i
        let D := det u z
        let T := det w z
        let S := det w u
        D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
          0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

def H3 : Prop :=
  ∀ k : ℕ, let n := 162 + 12*k
    ∃ x y : Equiv.Perm (Fin n),
      let v := point x y
      (∀ i j, i ≠ j →
        let u := v (nextVertex i) - v i
        let z := v (nextVertex j) - v j
        let w := v j - v i
        let D := det u z
        let T := det w z
        let S := det w u
        D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
          0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

/-- In the remaining orders it suffices to give a cyclic list of integer
edges. Only the starting vertices need box and distinctness checks. -/
def H4 : Prop :=
  ∀ n : ℕ, 66 < n → (n < 154 ∨ n % 4 ≠ 2) →
    ∃ (p : (ℤ × ℤ)) (l : List ((ℤ × ℤ) × (ℤ × ℤ))),
      l.length = n ∧
        p :: l.map Prod.snd = l.map Prod.fst ++ [p] ∧
        (∀ e ∈ l, 1 ≤ e.1.1 ∧ e.1.1 ≤ n ∧ 1 ≤ e.1.2 ∧ e.1.2 ≤ n) ∧
        l.Pairwise (fun e f =>
          let u := e.2 - e.1
          let z := f.2 - f.1
          let w := f.1 - e.1
          let D := det u z
          let T := det w z
          let S := det w u
          e.1.1 ≠ f.1.1 ∧ e.1.2 ≠ f.1.2 ∧ D ≠ 0 ∧
          (e.2 = f.1 ∨ f.2 = e.1 ∨ 0 < T*(T-D) ∨ 0 < S*(S-D))) ∧
        (l.map (fun e => det e.1 e.2)).sum.natAbs ≤ n-2

theorem next_edge {p : (ℤ × ℤ)} {l : List ((ℤ × ℤ) × (ℤ × ℤ))} (h : p :: l.map Prod.snd = l.map Prod.fst ++ [p]) (i : Fin l.length) :
    (l.get i).2 = (l.get (nextVertex i)).1 := by
  have ha := congrArg (fun t => t[0]?) h
  have hb := congrArg (fun t => t[i.val+1]?) h
  have hi := i.isLt
  have h0 : 0 < (l.map Prod.fst).length := by simp; omega
  have hm : i.val < (l.map Prod.snd).length := by simp
  rw [List.getElem?_cons_zero, List.getElem?_append_left h0,
    List.getElem?_eq_getElem h0] at ha
  rw [List.getElem?_cons_succ, List.getElem?_eq_getElem hm] at hb
  simp only [List.getElem_map, Option.some.injEq] at ha hb
  simp only [List.get_eq_getElem, nextVertex]
  by_cases g : i.val + 1 < l.length
  · have g' : i.val + 1 < (l.map Prod.fst).length := by simpa
    rw [List.getElem?_append_left g', List.getElem?_eq_getElem g',
      List.getElem_map, Option.some.injEq] at hb
    simpa [Nat.mod_eq_of_lt g] using hb
  · have g' : i.val + 1 = l.length := by omega
    rw [List.getElem?_append_right (by simp; omega),
      show i.val + 1 - (l.map Prod.fst).length = 0 by simp [g'], List.getElem?_cons_zero, Option.some.injEq] at hb
    simpa [g'] using hb.trans ha

private theorem coordinate {n : ℕ} (u : Fin n → ℤ)
    (hu : ∀ i, 1 ≤ u i ∧ u i ≤ n) (inj : Function.Injective u) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, ((p i).val : ℤ)+1 = u i := by
  let f : Fin n → Fin n := fun i => ⟨(u i - 1).toNat, by have := hu i; omega⟩
  have hf (i : Fin n) : ((f i).val : ℤ)+1 = u i := by
    have := hu i
    dsimp only [f]; omega
  have hj : Function.Injective f := by
    intro i j h
    apply inj
    rw [← hf i, ← hf j, h]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hj), hf⟩

private theorem construct (n : ℕ) (p : (ℤ × ℤ)) (l : List ((ℤ × ℤ) × (ℤ × ℤ)))
    (h : l.length = n ∧
        p :: l.map Prod.snd = l.map Prod.fst ++ [p] ∧
        (∀ e ∈ l, 1 ≤ e.1.1 ∧ e.1.1 ≤ n ∧ 1 ≤ e.1.2 ∧ e.1.2 ≤ n) ∧
        l.Pairwise (fun e f =>
          let u := e.2 - e.1
          let z := f.2 - f.1
          let w := f.1 - e.1
          let D := det u z
          let T := det w z
          let S := det w u
          e.1.1 ≠ f.1.1 ∧ e.1.2 ≠ f.1.2 ∧ D ≠ 0 ∧
          (e.2 = f.1 ∨ f.2 = e.1 ∨ 0 < T*(T-D) ∨ 0 < S*(S-D))) ∧
        (l.map (fun e => det e.1 e.2)).sum.natAbs ≤ n-2) :
    ∃ x y : Equiv.Perm (Fin n),
      let v := point x y
      (∀ i j, i ≠ j →
        let u := v (nextVertex i) - v i
        let z := v (nextVertex j) - v j
        let w := v j - v i
        let D := det u z
        let T := det w z
        let S := det w u
        D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
          0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2 := by
  let Good (e f : ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
    let u := e.2 - e.1
    let z := f.2 - f.1
    let w := f.1 - e.1
    let D := det u z
    let T := det w z
    let S := det w u
    e.1.1 ≠ f.1.1 ∧ e.1.2 ≠ f.1.2 ∧ D ≠ 0 ∧
    (e.2 = f.1 ∨ f.2 = e.1 ∨ 0 < T*(T-D) ∨ 0 < S*(S-D))
  have flip{e f : ((ℤ × ℤ) × (ℤ × ℤ))} (h : Good e f) : Good f e := by
    dsimp only [Good] at h ⊢
    have hD : det (f.2-f.1) (e.2-e.1) = -det (e.2-e.1) (f.2-f.1) := by
      unfold det; ring
    have hT (v : (ℤ × ℤ)) : det (e.1-f.1) v = -det (f.1-e.1) v := by
      simp only [det, Prod.fst_sub, Prod.snd_sub]; ring
    have negprod (u v : ℤ) : -u*(-u - -v) = u*(u-v) := by ring
    rw [hD, hT, hT, negprod, negprod]
    rcases h with ⟨hx,hy,hd,h⟩
    refine ⟨Ne.symm hx,Ne.symm hy,neg_ne_zero.mpr hd,?_⟩
    tauto
  obtain ⟨size,walk,box,sep,area⟩ := h
  change l.Pairwise Good at sep
  let InBox (n : ℕ) (e : ((ℤ × ℤ) × (ℤ × ℤ))) : Prop :=
    1 ≤ e.1.1 ∧ e.1.1 ≤ n ∧ 1 ≤ e.1.2 ∧ e.1.2 ≤ n
  let shoelace (e : ((ℤ × ℤ) × (ℤ × ℤ))) : ℤ := det e.1 e.2
  change (l.map shoelace).sum.natAbs ≤ n-2 at area
  subst n
  let u := fun i : Fin l.length => (l.get i).1
  have hb (i : Fin l.length) : InBox l.length (l.get i) := box _ (List.get_mem ..)
  have hg (i j : Fin l.length) (h : i ≠ j) : Good (l.get i) (l.get j) := by
    rcases lt_or_gt_of_ne h with h|h
    · exact List.pairwise_iff_get.mp sep i j h
    · exact flip (List.pairwise_iff_get.mp sep j i h)
  have xj : Function.Injective fun i => (u i).1 := by
    intro i j h
    by_contra g
    exact (hg i j g).1 h
  have yj : Function.Injective fun i => (u i).2 := by
    intro i j h
    by_contra g
    exact (hg i j g).2.1 h
  obtain ⟨x,hx⟩ := coordinate _ (fun i => ⟨(hb i).1,(hb i).2.1⟩) xj
  obtain ⟨y,hy⟩ := coordinate _ (fun i => (hb i).2.2) yj
  have hv (i : Fin l.length) : point x y i = (l.get i).1 := Prod.ext (hx i) (hy i)
  have hw (i : Fin l.length) : point x y (nextVertex i) = (l.get i).2 :=
    (hv _).trans (next_edge walk i).symm
  refine ⟨x,y,?_,?_⟩
  · intro i j hij
    dsimp only
    rw [hw,hw,hv,hv]
    obtain ⟨_,_,hd,h⟩ := hg i j hij
    refine ⟨hd,fun g k => ?_⟩
    rcases h with h|h|h
    · exact (g (xj (congrArg Prod.fst ((next_edge walk i).symm.trans h)))).elim
    · exact (k (xj (congrArg Prod.fst ((next_edge walk j).symm.trans h)))).elim
    · exact h
  · have eq : List.ofFn (fun i => det (point x y i) (point x y (nextVertex i))) =
        l.map shoelace := by
      conv_rhs => rw [← List.ofFn_get l, List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      rw [hw,hv]
      rfl
    unfold twiceArea
    rw [← List.sum_ofFn, eq]
    exact area

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at21 :
  ∃ x y : Equiv.Perm (Fin 21),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 21-2 := by
  apply construct 21 (20,20) [
    ((20,20),(13,10)),((13,10),(18,17)),((18,17),(21,21)),((21,21),(5,6)),
    ((5,6),(11,13)),((11,13),(15,18)),((15,18),(10,12)),((10,12),(2,3)),
    ((2,3),(7,7)),((7,7),(1,2)),((1,2),(12,11)),((12,11),(8,8)),
    ((8,8),(9,9)),((9,9),(16,15)),((16,15),(3,4)),((3,4),(14,14)),
    ((14,14),(4,5)),((4,5),(19,19)),((19,19),(17,16)),((17,16),(6,1)),
    ((6,1),(20,20))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at22 :
  ∃ x y : Equiv.Perm (Fin 22),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 22-2 := by
  apply construct 22 (1,1) [
    ((1,1),(20,19)),((20,19),(18,16)),((18,16),(13,12)),((13,12),(17,15)),
    ((17,15),(3,2)),((3,2),(16,14)),((16,14),(11,8)),((11,8),(19,17)),
    ((19,17),(14,10)),((14,10),(22,21)),((22,21),(7,7)),((7,7),(8,9)),
    ((8,9),(15,22)),((15,22),(10,13)),((10,13),(12,18)),((12,18),(9,11)),
    ((9,11),(6,6)),((6,6),(5,5)),((5,5),(2,3)),((2,3),(4,4)),
    ((4,4),(21,20)),((21,20),(1,1))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at23 :
  ∃ x y : Equiv.Perm (Fin 23),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 23-2 := by
  apply construct 23 (19,19) [
    ((19,19),(8,1)),((8,1),(13,9)),((13,9),(16,14)),((16,14),(15,12)),
    ((15,12),(11,5)),((11,5),(18,17)),((18,17),(23,23)),((23,23),(17,18)),
    ((17,18),(22,22)),((22,22),(10,11)),((10,11),(21,21)),((21,21),(20,20)),
    ((20,20),(3,4)),((3,4),(14,16)),((14,16),(2,3)),((2,3),(6,8)),
    ((6,8),(12,15)),((12,15),(5,7)),((5,7),(7,10)),((7,10),(4,6)),
    ((4,6),(9,13)),((9,13),(1,2)),((1,2),(19,19))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at24 :
  ∃ x y : Equiv.Perm (Fin 24),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 24-2 := by
  apply construct 24 (3,3) [
    ((3,3),(20,19)),((20,19),(4,4)),((4,4),(23,22)),((23,22),(5,5)),
    ((5,5),(6,6)),((6,6),(17,18)),((17,18),(13,13)),((13,13),(22,24)),
    ((22,24),(7,10)),((7,10),(21,23)),((21,23),(16,17)),((16,17),(18,20)),
    ((18,20),(15,16)),((15,16),(10,12)),((10,12),(14,15)),((14,15),(1,1)),
    ((1,1),(8,7)),((8,7),(19,14)),((19,14),(11,9)),((11,9),(9,8)),
    ((9,8),(24,21)),((24,21),(2,2)),((2,2),(12,11)),((12,11),(3,3))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at25 :
  ∃ x y : Equiv.Perm (Fin 25),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 25-2 := by
  apply construct 25 (23,23) [
    ((23,23),(7,2)),((7,2),(17,15)),((17,15),(12,8)),((12,8),(20,19)),
    ((20,19),(25,25)),((25,25),(24,24)),((24,24),(6,7)),((6,7),(18,20)),
    ((18,20),(4,5)),((4,5),(15,17)),((15,17),(2,3)),((2,3),(8,16)),
    ((8,16),(1,1)),((1,1),(3,4)),((3,4),(10,10)),((10,10),(13,12)),
    ((13,12),(9,9)),((9,9),(16,14)),((16,14),(11,11)),((11,11),(5,6)),
    ((5,6),(21,21)),((21,21),(14,13)),((14,13),(22,22)),((22,22),(19,18)),
    ((19,18),(23,23))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at26 :
  ∃ x y : Equiv.Perm (Fin 26),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 26-2 := by
  apply construct 26 (2,2) [
    ((2,2),(1,1)),((1,1),(7,6)),((7,6),(12,9)),((12,9),(10,8)),
    ((10,8),(17,12)),((17,12),(8,7)),((8,7),(24,20)),((24,20),(3,3)),
    ((3,3),(15,14)),((15,14),(4,4)),((4,4),(18,17)),((18,17),(5,5)),
    ((5,5),(21,22)),((21,22),(11,11)),((11,11),(22,23)),((22,23),(25,25)),
    ((25,25),(19,18)),((19,18),(26,26)),((26,26),(6,13)),((6,13),(23,24)),
    ((23,24),(14,16)),((14,16),(16,19)),((16,19),(9,10)),((9,10),(13,15)),
    ((13,15),(20,21)),((20,21),(2,2))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at27 :
  ∃ x y : Equiv.Perm (Fin 27),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 27-2 := by
  apply construct 27 (4,3) [
    ((4,3),(24,24)),((24,24),(11,10)),((11,10),(25,25)),((25,25),(8,5)),
    ((8,5),(10,8)),((10,8),(7,4)),((7,4),(17,13)),((17,13),(6,1)),
    ((6,1),(18,14)),((18,14),(9,6)),((9,6),(14,12)),((14,12),(27,27)),
    ((27,27),(20,19)),((20,19),(26,26)),((26,26),(19,20)),((19,20),(5,11)),
    ((5,11),(13,16)),((13,16),(3,9)),((3,9),(16,18)),((16,18),(12,15)),
    ((12,15),(15,17)),((15,17),(2,7)),((2,7),(23,23)),((23,23),(1,2)),
    ((1,2),(21,21)),((21,21),(22,22)),((22,22),(4,3))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at28 :
  ∃ x y : Equiv.Perm (Fin 28),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 28-2 := by
  apply construct 28 (25,25) [
    ((25,25),(12,11)),((12,11),(26,26)),((26,26),(9,6)),((9,6),(19,15)),
    ((19,15),(10,7)),((10,7),(15,13)),((15,13),(28,28)),((28,28),(21,20)),
    ((21,20),(27,27)),((27,27),(20,21)),((20,21),(6,12)),((6,12),(14,17)),
    ((14,17),(1,8)),((1,8),(17,19)),((17,19),(13,16)),((13,16),(16,18)),
    ((16,18),(11,14)),((11,14),(24,24)),((24,24),(8,9)),((8,9),(23,23)),
    ((23,23),(4,5)),((4,5),(22,22)),((22,22),(2,1)),((2,1),(7,4)),
    ((7,4),(18,10)),((18,10),(5,3)),((5,3),(3,2)),((3,2),(25,25))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at29 :
  ∃ x y : Equiv.Perm (Fin 29),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 29-2 := by
  apply construct 29 (28,28) [
    ((28,28),(23,22)),((23,22),(29,29)),((29,29),(13,14)),((13,14),(7,9)),
    ((7,9),(12,13)),((12,13),(2,4)),((2,4),(15,23)),((15,23),(4,7)),
    ((4,7),(1,3)),((1,3),(10,11)),((10,11),(18,18)),((18,18),(11,12)),
    ((11,12),(24,24)),((24,24),(6,5)),((6,5),(25,25)),((25,25),(9,8)),
    ((9,8),(26,26)),((26,26),(16,15)),((16,15),(3,1)),((3,1),(17,16)),
    ((17,16),(8,6)),((8,6),(27,27)),((27,27),(5,2)),((5,2),(20,19)),
    ((20,19),(19,17)),((19,17),(14,10)),((14,10),(22,21)),((22,21),(21,20)),
    ((21,20),(28,28))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at30 :
  ∃ x y : Equiv.Perm (Fin 30),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 30-2 := by
  apply construct 30 (5,5) [
    ((5,5),(18,22)),((18,22),(11,13)),((11,13),(12,15)),((12,15),(17,23)),
    ((17,23),(10,12)),((10,12),(13,17)),((13,17),(21,30)),((21,30),(8,9)),
    ((8,9),(2,2)),((2,2),(9,8)),((9,8),(1,1)),((1,1),(16,14)),
    ((16,14),(22,19)),((22,19),(14,10)),((14,10),(15,11)),((15,11),(24,21)),
    ((24,21),(20,16)),((20,16),(29,27)),((29,27),(26,25)),((26,25),(28,26)),
    ((28,26),(23,20)),((23,20),(3,3)),((3,3),(19,18)),((19,18),(4,4)),
    ((4,4),(25,24)),((25,24),(6,6)),((6,6),(30,29)),((30,29),(7,7)),
    ((7,7),(27,28)),((27,28),(5,5))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at31 :
  ∃ x y : Equiv.Perm (Fin 31),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 31-2 := by
  apply construct 31 (5,5) [
    ((5,5),(29,28)),((29,28),(20,11)),((20,11),(27,24)),((27,24),(26,22)),
    ((26,22),(22,13)),((22,13),(28,26)),((28,26),(31,30)),((31,30),(25,25)),
    ((25,25),(30,29)),((30,29),(7,7)),((7,7),(18,19)),((18,19),(6,6)),
    ((6,6),(13,16)),((13,16),(14,17)),((14,17),(16,20)),((16,20),(21,27)),
    ((21,27),(10,12)),((10,12),(23,31)),((23,31),(12,15)),((12,15),(17,23)),
    ((17,23),(8,9)),((8,9),(1,1)),((1,1),(24,21)),((24,21),(9,8)),
    ((9,8),(2,2)),((2,2),(11,10)),((11,10),(3,3)),((3,3),(15,14)),
    ((15,14),(4,4)),((4,4),(19,18)),((19,18),(5,5))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at32 :
  ∃ x y : Equiv.Perm (Fin 32),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 32-2 := by
  apply construct 32 (29,29) [
    ((29,29),(15,14)),((15,14),(30,30)),((30,30),(19,17)),((19,17),(32,32)),
    ((32,32),(25,24)),((25,24),(31,31)),((31,31),(24,25)),((24,25),(1,8)),
    ((1,8),(20,22)),((20,22),(7,12)),((7,12),(18,20)),((18,20),(11,15)),
    ((11,15),(28,28)),((28,28),(5,9)),((5,9),(22,23)),((22,23),(16,18)),
    ((16,18),(27,27)),((27,27),(26,26)),((26,26),(3,2)),((3,2),(21,21)),
    ((21,21),(2,1)),((2,1),(6,4)),((6,4),(8,5)),((8,5),(23,19)),
    ((23,19),(10,7)),((10,7),(17,16)),((17,16),(13,11)),((13,11),(14,13)),
    ((14,13),(12,10)),((12,10),(9,6)),((9,6),(4,3)),((4,3),(29,29))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at33 :
  ∃ x y : Equiv.Perm (Fin 33),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 33-2 := by
  apply construct 33 (29,29) [
    ((29,29),(15,14)),((15,14),(30,30)),((30,30),(19,18)),((19,18),(31,31)),
    ((31,31),(25,24)),((25,24),(33,33)),((33,33),(32,32)),((32,32),(24,25)),
    ((24,25),(1,8)),((1,8),(20,22)),((20,22),(7,12)),((7,12),(18,20)),
    ((18,20),(11,15)),((11,15),(28,28)),((28,28),(5,9)),((5,9),(22,23)),
    ((22,23),(27,27)),((27,27),(16,17)),((16,17),(26,26)),((26,26),(3,2)),
    ((3,2),(21,21)),((21,21),(2,1)),((2,1),(6,4)),((6,4),(8,5)),
    ((8,5),(23,19)),((23,19),(10,7)),((10,7),(17,16)),((17,16),(13,11)),
    ((13,11),(14,13)),((14,13),(12,10)),((12,10),(9,6)),((9,6),(4,3)),
    ((4,3),(29,29))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at34 :
  ∃ x y : Equiv.Perm (Fin 34),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 34-2 := by
  apply construct 34 (29,29) [
    ((29,29),(1,2)),((1,2),(28,28)),((28,28),(5,4)),((5,4),(17,17)),
    ((17,17),(4,3)),((4,3),(15,13)),((15,13),(6,5)),((6,5),(30,30)),
    ((30,30),(8,1)),((8,1),(24,22)),((24,22),(22,19)),((22,19),(25,23)),
    ((25,23),(14,7)),((14,7),(23,20)),((23,20),(18,12)),((18,12),(27,26)),
    ((27,26),(33,33)),((33,33),(26,27)),((26,27),(34,34)),((34,34),(19,21)),
    ((19,21),(13,16)),((13,16),(21,25)),((21,25),(3,8)),((3,8),(20,24)),
    ((20,24),(11,14)),((11,14),(16,18)),((16,18),(12,15)),((12,15),(32,32)),
    ((32,32),(31,31)),((31,31),(10,11)),((10,11),(7,9)),((7,9),(2,6)),
    ((2,6),(9,10)),((9,10),(29,29))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at35 :
  ∃ x y : Equiv.Perm (Fin 35),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 35-2 := by
  apply construct 35 (4,4) [
    ((4,4),(17,18)),((17,18),(31,33)),((31,33),(32,34)),((32,34),(24,25)),
    ((24,25),(33,35)),((33,35),(27,30)),((27,30),(30,32)),((30,32),(3,3)),
    ((3,3),(20,23)),((20,23),(18,20)),((18,20),(21,24)),((21,24),(11,15)),
    ((11,15),(26,31)),((26,31),(10,14)),((10,14),(19,22)),((19,22),(14,16)),
    ((14,16),(1,1)),((1,1),(8,9)),((8,9),(2,2)),((2,2),(9,8)),
    ((9,8),(23,17)),((23,17),(15,12)),((15,12),(25,19)),((25,19),(12,10)),
    ((12,10),(16,13)),((16,13),(35,26)),((35,26),(13,11)),((13,11),(34,27)),
    ((34,27),(5,5)),((5,5),(22,21)),((22,21),(6,6)),((6,6),(29,28)),
    ((29,28),(7,7)),((7,7),(28,29)),((28,29),(4,4))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at36 :
  ∃ x y : Equiv.Perm (Fin 36),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 36-2 := by
  apply construct 36 (4,4) [
    ((4,4),(25,26)),((25,26),(3,3)),((3,3),(20,23)),((20,23),(18,20)),
    ((18,20),(21,24)),((21,24),(11,15)),((11,15),(23,28)),((23,28),(10,14)),
    ((10,14),(19,22)),((19,22),(14,16)),((14,16),(1,1)),((1,1),(8,9)),
    ((8,9),(2,2)),((2,2),(9,8)),((9,8),(26,19)),((26,19),(15,12)),
    ((15,12),(34,25)),((34,25),(12,10)),((12,10),(27,21)),((27,21),(16,13)),
    ((16,13),(13,11)),((13,11),(22,18)),((22,18),(5,5)),((5,5),(30,29)),
    ((30,29),(6,6)),((6,6),(36,35)),((36,35),(7,7)),((7,7),(32,33)),
    ((32,33),(17,17)),((17,17),(33,34)),((33,34),(28,30)),((28,30),(29,31)),
    ((29,31),(35,36)),((35,36),(24,27)),((24,27),(31,32)),((31,32),(4,4))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at37 :
  ∃ x y : Equiv.Perm (Fin 37),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 37-2 := by
  apply construct 37 (5,5) [
    ((5,5),(27,34)),((27,34),(11,13)),((11,13),(24,32)),((24,32),(13,16)),
    ((13,16),(10,12)),((10,12),(17,22)),((17,22),(12,15)),((12,15),(21,29)),
    ((21,29),(8,9)),((8,9),(2,2)),((2,2),(9,8)),((9,8),(1,1)),
    ((1,1),(16,14)),((16,14),(22,19)),((22,19),(14,10)),((14,10),(23,20)),
    ((23,20),(3,3)),((3,3),(32,30)),((32,30),(30,27)),((30,27),(20,18)),
    ((20,18),(29,26)),((29,26),(15,11)),((15,11),(31,28)),((31,28),(28,23)),
    ((28,23),(33,31)),((33,31),(18,17)),((18,17),(4,4)),((4,4),(25,24)),
    ((25,24),(37,35)),((37,35),(26,25)),((26,25),(6,6)),((6,6),(34,33)),
    ((34,33),(7,7)),((7,7),(36,37)),((36,37),(19,21)),((19,21),(35,36)),
    ((35,36),(5,5))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at38 :
  ∃ x y : Equiv.Perm (Fin 38),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 38-2 := by
  apply construct 38 (34,34) [
    ((34,34),(21,17)),((21,17),(28,26)),((28,26),(26,23)),((26,23),(18,12)),
    ((18,12),(29,27)),((29,27),(12,2)),((12,2),(27,24)),((27,24),(22,16)),
    ((22,16),(31,30)),((31,30),(37,37)),((37,37),(30,31)),((30,31),(38,38)),
    ((38,38),(23,25)),((23,25),(17,20)),((17,20),(25,29)),((25,29),(10,15)),
    ((10,15),(24,28)),((24,28),(15,18)),((15,18),(2,4)),((2,4),(16,19)),
    ((16,19),(36,36)),((36,36),(13,14)),((13,14),(35,35)),((35,35),(9,10)),
    ((9,10),(20,22)),((20,22),(19,21)),((19,21),(7,8)),((7,8),(3,5)),
    ((3,5),(5,6)),((5,6),(1,1)),((1,1),(6,7)),((6,7),(11,11)),
    ((11,11),(8,9)),((8,9),(32,32)),((32,32),(4,3)),((4,3),(33,33)),
    ((33,33),(14,13)),((14,13),(34,34))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at39 :
  ∃ x y : Equiv.Perm (Fin 39),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 39-2 := by
  apply construct 39 (5,5) [
    ((5,5),(18,22)),((18,22),(21,26)),((21,26),(11,13)),((11,13),(13,16)),
    ((13,16),(30,39)),((30,39),(10,12)),((10,12),(25,34)),((25,34),(12,15)),
    ((12,15),(17,23)),((17,23),(8,9)),((8,9),(2,2)),((2,2),(9,8)),
    ((9,8),(1,1)),((1,1),(16,14)),((16,14),(22,19)),((22,19),(14,10)),
    ((14,10),(32,27)),((32,27),(15,11)),((15,11),(34,32)),((34,32),(35,33)),
    ((35,33),(28,24)),((28,24),(39,38)),((39,38),(29,29)),((29,29),(38,37)),
    ((38,37),(7,7)),((7,7),(27,28)),((27,28),(6,6)),((6,6),(36,35)),
    ((36,35),(19,17)),((19,17),(37,36)),((37,36),(33,31)),((33,31),(24,21)),
    ((24,21),(20,18)),((20,18),(23,20)),((23,20),(3,3)),((3,3),(26,25)),
    ((26,25),(4,4)),((4,4),(31,30)),((31,30),(5,5))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at40 :
  ∃ x y : Equiv.Perm (Fin 40),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 40-2 := by
  apply construct 40 (4,4) [
    ((4,4),(24,25)),((24,25),(3,3)),((3,3),(20,23)),((20,23),(17,19)),
    ((17,19),(21,24)),((21,24),(31,33)),((31,33),(35,36)),((35,36),(18,20)),
    ((18,20),(34,35)),((34,35),(26,26)),((26,26),(40,39)),((40,39),(27,27)),
    ((27,27),(37,38)),((37,38),(38,40)),((38,40),(36,37)),((36,37),(25,29)),
    ((25,29),(32,34)),((32,34),(11,15)),((11,15),(10,14)),((10,14),(19,22)),
    ((19,22),(14,16)),((14,16),(1,1)),((1,1),(8,9)),((8,9),(2,2)),
    ((2,2),(9,8)),((9,8),(23,17)),((23,17),(15,12)),((15,12),(28,21)),
    ((28,21),(12,10)),((12,10),(39,30)),((39,30),(16,13)),((16,13),(13,11)),
    ((13,11),(22,18)),((22,18),(5,5)),((5,5),(29,28)),((29,28),(6,6)),
    ((6,6),(33,32)),((33,32),(7,7)),((7,7),(30,31)),((30,31),(4,4))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at41 :
  ∃ x y : Equiv.Perm (Fin 41),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 41-2 := by
  apply construct 41 (18,17) [
    ((18,17),(38,38)),((38,38),(25,24)),((25,24),(10,8)),((10,8),(9,6)),
    ((9,6),(6,1)),((6,1),(11,9)),((11,9),(19,14)),((19,14),(14,11)),
    ((14,11),(31,27)),((31,27),(16,13)),((16,13),(24,22)),((24,22),(15,12)),
    ((15,12),(12,10)),((12,10),(39,39)),((39,39),(22,19)),((22,19),(32,28)),
    ((32,28),(23,20)),((23,20),(28,26)),((28,26),(41,41)),((41,41),(34,33)),
    ((34,33),(40,40)),((40,40),(33,34)),((33,34),(13,21)),((13,21),(27,30)),
    ((27,30),(20,25)),((20,25),(30,32)),((30,32),(26,29)),((26,29),(7,16)),
    ((7,16),(29,31)),((29,31),(8,15)),((8,15),(37,37)),((37,37),(17,18)),
    ((17,18),(36,36)),((36,36),(4,5)),((4,5),(3,4)),((3,4),(21,23)),
    ((21,23),(2,3)),((2,3),(5,7)),((5,7),(1,2)),((1,2),(35,35)),
    ((35,35),(18,17))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at42 :
  ∃ x y : Equiv.Perm (Fin 42),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 42-2 := by
  apply construct 42 (4,4) [
    ((4,4),(16,17)),((16,17),(3,3)),((3,3),(20,23)),((20,23),(18,20)),
    ((18,20),(35,42)),((35,42),(28,33)),((28,33),(31,37)),((31,37),(21,24)),
    ((21,24),(11,15)),((11,15),(27,32)),((27,32),(10,14)),((10,14),(19,22)),
    ((19,22),(14,16)),((14,16),(1,1)),((1,1),(8,9)),((8,9),(2,2)),
    ((2,2),(9,8)),((9,8),(17,13)),((17,13),(12,10)),((12,10),(15,12)),
    ((15,12),(13,11)),((13,11),(26,21)),((26,21),(36,28)),((36,28),(23,19)),
    ((23,19),(32,29)),((32,29),(22,18)),((22,18),(5,5)),((5,5),(39,38)),
    ((39,38),(33,27)),((33,27),(37,34)),((37,34),(38,36)),((38,36),(42,41)),
    ((42,41),(25,25)),((25,25),(41,40)),((41,40),(40,39)),((40,39),(7,7)),
    ((7,7),(34,35)),((34,35),(6,6)),((6,6),(30,31)),((30,31),(24,26)),
    ((24,26),(29,30)),((29,30),(4,4))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at43 :
  ∃ x y : Equiv.Perm (Fin 43),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 43-2 := by
  apply construct 43 (4,4) [
    ((4,4),(25,26)),((25,26),(3,3)),((3,3),(20,23)),((20,23),(18,20)),
    ((18,20),(21,24)),((21,24),(11,15)),((11,15),(10,14)),((10,14),(19,22)),
    ((19,22),(14,16)),((14,16),(1,1)),((1,1),(8,9)),((8,9),(2,2)),
    ((2,2),(9,8)),((9,8),(23,17)),((23,17),(26,19)),((26,19),(15,12)),
    ((15,12),(28,21)),((28,21),(12,10)),((12,10),(16,13)),((16,13),(38,28)),
    ((38,28),(13,11)),((13,11),(22,18)),((22,18),(5,5)),((5,5),(40,39)),
    ((40,39),(32,30)),((32,30),(43,42)),((43,42),(37,37)),((37,37),(42,41)),
    ((42,41),(27,27)),((27,27),(41,40)),((41,40),(7,7)),((7,7),(35,36)),
    ((35,36),(36,38)),((36,38),(39,43)),((39,43),(34,35)),((34,35),(17,25)),
    ((17,25),(29,32)),((29,32),(24,29)),((24,29),(31,33)),((31,33),(33,34)),
    ((33,34),(6,6)),((6,6),(30,31)),((30,31),(4,4))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at44 :
  ∃ x y : Equiv.Perm (Fin 44),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 44-2 := by
  apply construct 44 (5,5) [
    ((5,5),(18,22)),((18,22),(28,35)),((28,35),(11,13)),((11,13),(30,41)),
    ((30,41),(13,16)),((13,16),(10,12)),((10,12),(19,25)),((19,25),(12,15)),
    ((12,15),(17,23)),((17,23),(8,9)),((8,9),(2,2)),((2,2),(9,8)),
    ((9,8),(1,1)),((1,1),(16,14)),((16,14),(22,19)),((22,19),(14,10)),
    ((14,10),(32,27)),((32,27),(15,11)),((15,11),(34,32)),((34,32),(21,17)),
    ((21,17),(41,40)),((41,40),(36,33)),((36,33),(44,44)),((44,44),(43,43)),
    ((43,43),(27,28)),((27,28),(42,42)),((42,42),(40,39)),((40,39),(29,29)),
    ((29,29),(39,38)),((39,38),(7,7)),((7,7),(37,36)),((37,36),(26,24)),
    ((26,24),(38,37)),((38,37),(33,31)),((33,31),(24,21)),((24,21),(20,18)),
    ((20,18),(23,20)),((23,20),(3,3)),((3,3),(31,30)),((31,30),(4,4)),
    ((4,4),(35,34)),((35,34),(6,6)),((6,6),(25,26)),((25,26),(5,5))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at45 :
  ∃ x y : Equiv.Perm (Fin 45),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 45-2 := by
  apply construct 45 (32,32) [
    ((32,32),(17,19)),((17,19),(34,34)),((34,34),(9,12)),((9,12),(3,7)),
    ((3,7),(30,33)),((30,33),(4,8)),((4,8),(40,45)),((40,45),(29,38)),
    ((29,38),(10,26)),((10,26),(37,43)),((37,43),(14,21)),((14,21),(15,23)),
    ((15,23),(18,28)),((18,28),(13,20)),((13,20),(35,41)),((35,41),(22,27)),
    ((22,27),(36,42)),((36,42),(39,44)),((39,44),(2,6)),((2,6),(11,16)),
    ((11,16),(1,5)),((1,5),(24,25)),((24,25),(31,31)),((31,31),(25,24)),
    ((25,24),(5,1)),((5,1),(16,11)),((16,11),(6,2)),((6,2),(44,39)),
    ((44,39),(42,36)),((42,36),(27,22)),((27,22),(41,35)),((41,35),(20,13)),
    ((20,13),(28,18)),((28,18),(23,15)),((23,15),(21,14)),((21,14),(43,37)),
    ((43,37),(26,10)),((26,10),(38,29)),((38,29),(45,40)),((45,40),(8,4)),
    ((8,4),(33,30)),((33,30),(7,3)),((7,3),(12,9)),((12,9),(19,17)),
    ((19,17),(32,32))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at46 :
  ∃ x y : Equiv.Perm (Fin 46),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 46-2 := by
  apply construct 46 (33,33) [
    ((33,33),(18,20)),((18,20),(12,15)),((12,15),(31,35)),((31,35),(11,14)),
    ((11,14),(23,27)),((23,27),(10,13)),((10,13),(5,9)),((5,9),(41,46)),
    ((41,46),(1,17)),((1,17),(30,38)),((30,38),(37,43)),((37,43),(21,28)),
    ((21,28),(36,42)),((36,42),(40,45)),((40,45),(16,22)),((16,22),(39,44)),
    ((39,44),(4,8)),((4,8),(29,34)),((29,34),(3,7)),((3,7),(19,24)),
    ((19,24),(2,6)),((2,6),(25,26)),((25,26),(32,32)),((32,32),(26,25)),
    ((26,25),(6,2)),((6,2),(24,19)),((24,19),(7,3)),((7,3),(34,29)),
    ((34,29),(8,4)),((8,4),(44,39)),((44,39),(22,16)),((22,16),(45,40)),
    ((45,40),(42,36)),((42,36),(28,21)),((28,21),(43,37)),((43,37),(38,30)),
    ((38,30),(17,1)),((17,1),(46,41)),((46,41),(9,5)),((9,5),(13,10)),
    ((13,10),(27,23)),((27,23),(14,11)),((14,11),(35,31)),((35,31),(15,12)),
    ((15,12),(20,18)),((20,18),(33,33))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at47 :
  ∃ x y : Equiv.Perm (Fin 47),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 47-2 := by
  apply construct 47 (30,30) [
    ((30,30),(44,47)),((44,47),(33,37)),((33,37),(43,46)),((43,46),(4,8)),
    ((4,8),(31,36)),((31,36),(3,7)),((3,7),(25,32)),((25,32),(10,15)),
    ((10,15),(11,17)),((11,17),(22,33)),((22,33),(13,20)),((13,20),(12,19)),
    ((12,19),(16,26)),((16,26),(9,14)),((9,14),(1,5)),((1,5),(24,27)),
    ((24,27),(2,6)),((2,6),(42,45)),((42,45),(39,41)),((39,41),(18,21)),
    ((18,21),(38,40)),((38,40),(34,35)),((34,35),(29,29)),((29,29),(35,34)),
    ((35,34),(28,28)),((28,28),(41,39)),((41,39),(23,22)),((23,22),(40,38)),
    ((40,38),(45,42)),((45,42),(6,2)),((6,2),(21,18)),((21,18),(5,1)),
    ((5,1),(14,9)),((14,9),(26,16)),((26,16),(19,12)),((19,12),(17,11)),
    ((17,11),(37,24)),((37,24),(20,13)),((20,13),(15,10)),((15,10),(32,25)),
    ((32,25),(7,3)),((7,3),(36,31)),((36,31),(8,4)),((8,4),(46,43)),
    ((46,43),(27,23)),((27,23),(47,44)),((47,44),(30,30))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at48 :
  ∃ x y : Equiv.Perm (Fin 48),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 48-2 := by
  apply construct 48 (32,32) [
    ((32,32),(17,19)),((17,19),(9,12)),((9,12),(41,43)),((41,43),(10,13)),
    ((10,13),(4,8)),((4,8),(42,47)),((42,47),(3,7)),((3,7),(21,26)),
    ((21,26),(2,6)),((2,6),(29,35)),((29,35),(18,23)),((18,23),(30,36)),
    ((30,36),(39,46)),((39,46),(40,48)),((40,48),(38,45)),((38,45),(14,22)),
    ((14,22),(37,44)),((37,44),(27,33)),((27,33),(11,16)),((11,16),(28,34)),
    ((28,34),(15,20)),((15,20),(1,5)),((1,5),(24,25)),((24,25),(31,31)),
    ((31,31),(25,24)),((25,24),(5,1)),((5,1),(20,15)),((20,15),(34,28)),
    ((34,28),(16,11)),((16,11),(33,27)),((33,27),(44,37)),((44,37),(22,14)),
    ((22,14),(45,38)),((45,38),(48,40)),((48,40),(46,39)),((46,39),(36,30)),
    ((36,30),(23,18)),((23,18),(35,29)),((35,29),(6,2)),((6,2),(26,21)),
    ((26,21),(7,3)),((7,3),(47,42)),((47,42),(8,4)),((8,4),(13,10)),
    ((13,10),(43,41)),((43,41),(12,9)),((12,9),(19,17)),((19,17),(32,32))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at49 :
  ∃ x y : Equiv.Perm (Fin 49),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 49-2 := by
  apply construct 49 (32,32) [
    ((32,32),(17,19)),((17,19),(37,38)),((37,38),(18,20)),((18,20),(9,12)),
    ((9,12),(21,23)),((21,23),(10,13)),((10,13),(27,29)),((27,29),(11,14)),
    ((11,14),(3,7)),((3,7),(33,36)),((33,36),(4,8)),((4,8),(44,49)),
    ((44,49),(15,26)),((15,26),(39,45)),((39,45),(43,48)),((43,48),(28,34)),
    ((28,34),(42,47)),((42,47),(16,22)),((16,22),(41,46)),((41,46),(2,6)),
    ((2,6),(35,40)),((35,40),(1,5)),((1,5),(24,25)),((24,25),(30,30)),
    ((30,30),(31,31)),((31,31),(25,24)),((25,24),(5,1)),((5,1),(40,35)),
    ((40,35),(6,2)),((6,2),(46,41)),((46,41),(22,16)),((22,16),(47,42)),
    ((47,42),(34,28)),((34,28),(48,43)),((48,43),(45,39)),((45,39),(26,15)),
    ((26,15),(49,44)),((49,44),(8,4)),((8,4),(36,33)),((36,33),(7,3)),
    ((7,3),(14,11)),((14,11),(29,27)),((29,27),(13,10)),((13,10),(23,21)),
    ((23,21),(12,9)),((12,9),(20,18)),((20,18),(38,37)),((38,37),(19,17)),
    ((19,17),(32,32))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at50 :
  ∃ x y : Equiv.Perm (Fin 50),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 50-2 := by
  apply construct 50 (32,32) [
    ((32,32),(9,12)),((9,12),(27,29)),((27,29),(11,14)),((11,14),(22,26)),
    ((22,26),(10,13)),((10,13),(4,8)),((4,8),(33,38)),((33,38),(3,7)),
    ((3,7),(44,50)),((44,50),(41,48)),((41,48),(34,45)),((34,45),(39,47)),
    ((39,47),(30,42)),((30,42),(17,35)),((17,35),(40,46)),((40,46),(21,37)),
    ((21,37),(19,36)),((19,36),(43,49)),((43,49),(23,28)),((23,28),(2,6)),
    ((2,6),(15,20)),((15,20),(1,5)),((1,5),(16,18)),((16,18),(24,25)),
    ((24,25),(31,31)),((31,31),(25,24)),((25,24),(18,16)),((18,16),(5,1)),
    ((5,1),(20,15)),((20,15),(6,2)),((6,2),(28,23)),((28,23),(49,43)),
    ((49,43),(36,19)),((36,19),(37,21)),((37,21),(46,40)),((46,40),(35,17)),
    ((35,17),(42,30)),((42,30),(47,39)),((47,39),(45,34)),((45,34),(48,41)),
    ((48,41),(50,44)),((50,44),(7,3)),((7,3),(38,33)),((38,33),(8,4)),
    ((8,4),(13,10)),((13,10),(26,22)),((26,22),(14,11)),((14,11),(29,27)),
    ((29,27),(12,9)),((12,9),(32,32))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at51 :
  ∃ x y : Equiv.Perm (Fin 51),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 51-2 := by
  apply construct 51 (32,32) [
    ((32,32),(17,19)),((17,19),(34,34)),((34,34),(9,12)),((9,12),(3,7)),
    ((3,7),(36,39)),((36,39),(4,8)),((4,8),(43,48)),((43,48),(10,14)),
    ((10,14),(37,40)),((37,40),(11,15)),((11,15),(45,50)),((45,50),(16,20)),
    ((16,20),(46,51)),((46,51),(35,41)),((35,41),(44,49)),((44,49),(22,28)),
    ((22,28),(26,33)),((26,33),(23,29)),((23,29),(30,38)),((30,38),(21,27)),
    ((21,27),(42,47)),((42,47),(2,6)),((2,6),(13,18)),((13,18),(1,5)),
    ((1,5),(24,25)),((24,25),(31,31)),((31,31),(25,24)),((25,24),(5,1)),
    ((5,1),(18,13)),((18,13),(6,2)),((6,2),(47,42)),((47,42),(27,21)),
    ((27,21),(38,30)),((38,30),(29,23)),((29,23),(33,26)),((33,26),(28,22)),
    ((28,22),(49,44)),((49,44),(41,35)),((41,35),(51,46)),((51,46),(20,16)),
    ((20,16),(50,45)),((50,45),(15,11)),((15,11),(40,37)),((40,37),(14,10)),
    ((14,10),(48,43)),((48,43),(8,4)),((8,4),(39,36)),((39,36),(7,3)),
    ((7,3),(12,9)),((12,9),(19,17)),((19,17),(32,32))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at52 :
  ∃ x y : Equiv.Perm (Fin 52),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 52-2 := by
  apply construct 52 (32,32) [
    ((32,32),(17,19)),((17,19),(51,52)),((51,52),(18,20)),((18,20),(9,12)),
    ((9,12),(34,36)),((34,36),(11,14)),((11,14),(22,26)),((22,26),(10,13)),
    ((10,13),(4,8)),((4,8),(30,35)),((30,35),(3,7)),((3,7),(44,50)),
    ((44,50),(37,45)),((37,45),(41,48)),((41,48),(27,39)),((27,39),(38,46)),
    ((38,46),(33,42)),((33,42),(15,29)),((15,29),(40,47)),((40,47),(43,49)),
    ((43,49),(23,28)),((23,28),(2,6)),((2,6),(16,21)),((16,21),(1,5)),
    ((1,5),(24,25)),((24,25),(31,31)),((31,31),(25,24)),((25,24),(5,1)),
    ((5,1),(21,16)),((21,16),(6,2)),((6,2),(28,23)),((28,23),(49,43)),
    ((49,43),(47,40)),((47,40),(29,15)),((29,15),(42,33)),((42,33),(46,38)),
    ((46,38),(39,27)),((39,27),(48,41)),((48,41),(45,37)),((45,37),(50,44)),
    ((50,44),(7,3)),((7,3),(35,30)),((35,30),(8,4)),((8,4),(13,10)),
    ((13,10),(26,22)),((26,22),(14,11)),((14,11),(36,34)),((36,34),(12,9)),
    ((12,9),(20,18)),((20,18),(52,51)),((52,51),(19,17)),((19,17),(32,32))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at53 :
  ∃ x y : Equiv.Perm (Fin 53),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 53-2 := by
  apply construct 53 (17,17) [
    ((17,17),(18,18)),((18,18),(13,14)),((13,14),(10,12)),((10,12),(50,53)),
    ((50,53),(43,47)),((43,47),(38,44)),((38,44),(40,45)),((40,45),(33,41)),
    ((33,41),(42,46)),((42,46),(34,39)),((34,39),(49,52)),((49,52),(4,8)),
    ((4,8),(27,32)),((27,32),(3,7)),((3,7),(20,25)),((20,25),(31,37)),
    ((31,37),(21,28)),((21,28),(30,36)),((30,36),(15,22)),((15,22),(29,35)),
    ((29,35),(19,24)),((19,24),(1,5)),((1,5),(23,26)),((23,26),(2,6)),
    ((2,6),(48,51)),((48,51),(9,11)),((9,11),(16,16)),((16,16),(11,9)),
    ((11,9),(51,48)),((51,48),(6,2)),((6,2),(26,23)),((26,23),(5,1)),
    ((5,1),(24,19)),((24,19),(35,29)),((35,29),(22,15)),((22,15),(36,30)),
    ((36,30),(28,21)),((28,21),(37,31)),((37,31),(25,20)),((25,20),(7,3)),
    ((7,3),(32,27)),((32,27),(8,4)),((8,4),(52,49)),((52,49),(39,34)),
    ((39,34),(46,42)),((46,42),(41,33)),((41,33),(45,40)),((45,40),(44,38)),
    ((44,38),(47,43)),((47,43),(53,50)),((53,50),(12,10)),((12,10),(14,13)),
    ((14,13),(17,17))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at54 :
  ∃ x y : Equiv.Perm (Fin 54),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 54-2 := by
  apply construct 54 (32,32) [
    ((32,32),(17,19)),((17,19),(26,27)),((26,27),(9,12)),((9,12),(51,53)),
    ((51,53),(29,30)),((29,30),(52,54)),((52,54),(11,14)),((11,14),(42,46)),
    ((42,46),(10,13)),((10,13),(4,8)),((4,8),(33,38)),((33,38),(3,7)),
    ((3,7),(44,50)),((44,50),(41,48)),((41,48),(34,45)),((34,45),(22,40)),
    ((22,40),(39,47)),((39,47),(16,35)),((16,35),(21,37)),((21,37),(18,36)),
    ((18,36),(43,49)),((43,49),(23,28)),((23,28),(2,6)),((2,6),(15,20)),
    ((15,20),(1,5)),((1,5),(24,25)),((24,25),(31,31)),((31,31),(25,24)),
    ((25,24),(5,1)),((5,1),(20,15)),((20,15),(6,2)),((6,2),(28,23)),
    ((28,23),(49,43)),((49,43),(36,18)),((36,18),(37,21)),((37,21),(35,16)),
    ((35,16),(47,39)),((47,39),(40,22)),((40,22),(45,34)),((45,34),(48,41)),
    ((48,41),(50,44)),((50,44),(7,3)),((7,3),(38,33)),((38,33),(8,4)),
    ((8,4),(13,10)),((13,10),(46,42)),((46,42),(14,11)),((14,11),(54,52)),
    ((54,52),(30,29)),((30,29),(53,51)),((53,51),(12,9)),((12,9),(27,26)),
    ((27,26),(19,17)),((19,17),(32,32))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at55 :
  ∃ x y : Equiv.Perm (Fin 55),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 55-2 := by
  apply construct 55 (36,36) [
    ((36,36),(5,7)),((5,7),(52,55)),((52,55),(33,37)),((33,37),(51,54)),
    ((51,54),(10,14)),((10,14),(17,22)),((17,22),(42,46)),((42,46),(18,23)),
    ((18,23),(45,49)),((45,49),(19,24)),((19,24),(25,31)),((25,31),(40,48)),
    ((40,48),(9,13)),((9,13),(26,38)),((26,38),(28,41)),((28,41),(27,39)),
    ((27,39),(32,47)),((32,47),(29,43)),((29,43),(2,15)),((2,15),(30,44)),
    ((30,44),(11,16)),((11,16),(1,3)),((1,3),(8,12)),((8,12),(50,53)),
    ((50,53),(4,6)),((4,6),(20,21)),((20,21),(34,34)),((34,34),(35,35)),
    ((35,35),(21,20)),((21,20),(6,4)),((6,4),(53,50)),((53,50),(12,8)),
    ((12,8),(3,1)),((3,1),(16,11)),((16,11),(44,30)),((44,30),(15,2)),
    ((15,2),(43,29)),((43,29),(47,32)),((47,32),(39,27)),((39,27),(41,28)),
    ((41,28),(38,26)),((38,26),(13,9)),((13,9),(48,40)),((48,40),(31,25)),
    ((31,25),(24,19)),((24,19),(49,45)),((49,45),(23,18)),((23,18),(46,42)),
    ((46,42),(22,17)),((22,17),(14,10)),((14,10),(54,51)),((54,51),(37,33)),
    ((37,33),(55,52)),((55,52),(7,5)),((7,5),(36,36))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at56 :
  ∃ x y : Equiv.Perm (Fin 56),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 56-2 := by
  apply construct 56 (32,32) [
    ((32,32),(9,12)),((9,12),(52,54)),((52,54),(26,27)),((26,27),(53,55)),
    ((53,55),(11,14)),((11,14),(29,33)),((29,33),(10,13)),((10,13),(4,8)),
    ((4,8),(51,56)),((51,56),(3,7)),((3,7),(44,50)),((44,50),(39,47)),
    ((39,47),(21,40)),((21,40),(34,45)),((34,45),(37,46)),((37,46),(22,38)),
    ((22,38),(41,48)),((41,48),(30,42)),((30,42),(17,35)),((17,35),(19,36)),
    ((19,36),(43,49)),((43,49),(23,28)),((23,28),(2,6)),((2,6),(15,20)),
    ((15,20),(1,5)),((1,5),(16,18)),((16,18),(24,25)),((24,25),(31,31)),
    ((31,31),(25,24)),((25,24),(18,16)),((18,16),(5,1)),((5,1),(20,15)),
    ((20,15),(6,2)),((6,2),(28,23)),((28,23),(49,43)),((49,43),(36,19)),
    ((36,19),(35,17)),((35,17),(42,30)),((42,30),(48,41)),((48,41),(38,22)),
    ((38,22),(46,37)),((46,37),(45,34)),((45,34),(40,21)),((40,21),(47,39)),
    ((47,39),(50,44)),((50,44),(7,3)),((7,3),(56,51)),((56,51),(8,4)),
    ((8,4),(13,10)),((13,10),(33,29)),((33,29),(14,11)),((14,11),(55,53)),
    ((55,53),(27,26)),((27,26),(54,52)),((54,52),(12,9)),((12,9),(32,32))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at57 :
  ∃ x y : Equiv.Perm (Fin 57),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 57-2 := by
  apply construct 57 (18,18) [
    ((18,18),(36,37)),((36,37),(55,57)),((55,57),(3,6)),((3,6),(49,53)),
    ((49,53),(33,38)),((33,38),(48,52)),((48,52),(11,16)),((11,16),(44,50)),
    ((44,50),(10,15)),((10,15),(38,44)),((38,44),(9,14)),((9,14),(20,26)),
    ((20,26),(24,33)),((24,33),(31,45)),((31,45),(21,28)),((21,28),(29,43)),
    ((29,43),(23,32)),((23,32),(27,41)),((27,41),(22,30)),((22,30),(19,25)),
    ((19,25),(7,12)),((7,12),(35,39)),((35,39),(8,13)),((8,13),(47,51)),
    ((47,51),(2,5)),((2,5),(42,46)),((42,46),(1,4)),((1,4),(54,56)),
    ((54,56),(17,17)),((17,17),(56,54)),((56,54),(4,1)),((4,1),(46,42)),
    ((46,42),(5,2)),((5,2),(51,47)),((51,47),(13,8)),((13,8),(39,35)),
    ((39,35),(12,7)),((12,7),(25,19)),((25,19),(30,22)),((30,22),(50,31)),
    ((50,31),(34,24)),((34,24),(41,27)),((41,27),(32,23)),((32,23),(43,29)),
    ((43,29),(28,21)),((28,21),(26,20)),((26,20),(14,9)),((14,9),(40,34)),
    ((40,34),(15,10)),((15,10),(16,11)),((16,11),(52,48)),((52,48),(45,40)),
    ((45,40),(53,49)),((53,49),(6,3)),((6,3),(57,55)),((57,55),(37,36)),
    ((37,36),(18,18))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at58 :
  ∃ x y : Equiv.Perm (Fin 58),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 58-2 := by
  apply construct 58 (26,26) [
    ((26,26),(9,11)),((9,11),(55,58)),((55,58),(23,27)),((23,27),(54,57)),
    ((54,57),(3,7)),((3,7),(46,51)),((46,51),(12,16)),((12,16),(47,52)),
    ((47,52),(36,42)),((36,42),(33,40)),((33,40),(31,39)),((31,39),(20,34)),
    ((20,34),(29,38)),((29,38),(22,32)),((22,32),(28,37)),((28,37),(35,41)),
    ((35,41),(4,13)),((4,13),(45,50)),((45,50),(24,30)),((24,30),(44,49)),
    ((44,49),(15,21)),((15,21),(43,48)),((43,48),(2,6)),((2,6),(14,19)),
    ((14,19),(1,5)),((1,5),(53,56)),((53,56),(8,10)),((8,10),(17,18)),
    ((17,18),(25,25)),((25,25),(18,17)),((18,17),(10,8)),((10,8),(56,53)),
    ((56,53),(5,1)),((5,1),(19,14)),((19,14),(6,2)),((6,2),(48,43)),
    ((48,43),(21,15)),((21,15),(49,44)),((49,44),(30,24)),((30,24),(50,45)),
    ((50,45),(13,4)),((13,4),(41,35)),((41,35),(37,28)),((37,28),(32,22)),
    ((32,22),(38,29)),((38,29),(34,20)),((34,20),(39,31)),((39,31),(40,33)),
    ((40,33),(42,36)),((42,36),(52,47)),((52,47),(16,12)),((16,12),(51,46)),
    ((51,46),(7,3)),((7,3),(57,54)),((57,54),(27,23)),((27,23),(58,55)),
    ((58,55),(11,9)),((11,9),(26,26))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at59 :
  ∃ x y : Equiv.Perm (Fin 59),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 59-2 := by
  apply construct 59 (27,27) [
    ((27,27),(10,12)),((10,12),(56,59)),((56,59),(29,33)),((29,33),(55,58)),
    ((55,58),(4,8)),((4,8),(47,52)),((47,52),(24,28)),((24,28),(48,53)),
    ((48,53),(37,43)),((37,43),(15,30)),((15,30),(32,40)),((32,40),(13,22)),
    ((13,22),(31,39)),((31,39),(34,41)),((34,41),(36,42)),((36,42),(46,51)),
    ((46,51),(17,23)),((17,23),(45,50)),((45,50),(14,20)),((14,20),(44,49)),
    ((44,49),(3,7)),((3,7),(16,21)),((16,21),(1,5)),((1,5),(35,38)),
    ((35,38),(2,6)),((2,6),(54,57)),((54,57),(9,11)),((9,11),(18,19)),
    ((18,19),(25,25)),((25,25),(26,26)),((26,26),(19,18)),((19,18),(11,9)),
    ((11,9),(57,54)),((57,54),(6,2)),((6,2),(38,35)),((38,35),(5,1)),
    ((5,1),(21,16)),((21,16),(7,3)),((7,3),(49,44)),((49,44),(20,14)),
    ((20,14),(50,45)),((50,45),(23,17)),((23,17),(51,46)),((51,46),(42,36)),
    ((42,36),(41,34)),((41,34),(39,31)),((39,31),(22,13)),((22,13),(40,32)),
    ((40,32),(30,15)),((30,15),(43,37)),((43,37),(53,48)),((53,48),(28,24)),
    ((28,24),(52,47)),((52,47),(8,4)),((8,4),(58,55)),((58,55),(33,29)),
    ((33,29),(59,56)),((59,56),(12,10)),((12,10),(27,27))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at60 :
  ∃ x y : Equiv.Perm (Fin 60),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 60-2 := by
  apply construct 60 (32,32) [
    ((32,32),(17,19)),((17,19),(11,14)),((11,14),(56,60)),((56,60),(10,13)),
    ((10,13),(26,30)),((26,30),(9,12)),((9,12),(4,8)),((4,8),(42,47)),
    ((42,47),(3,7)),((3,7),(44,50)),((44,50),(52,57)),((52,57),(29,33)),
    ((29,33),(53,58)),((53,58),(35,39)),((35,39),(54,59)),((54,59),(45,51)),
    ((45,51),(41,48)),((41,48),(18,36)),((18,36),(46,55)),((46,55),(15,34)),
    ((15,34),(20,37)),((20,37),(27,40)),((27,40),(22,38)),((22,38),(43,49)),
    ((43,49),(23,28)),((23,28),(2,6)),((2,6),(16,21)),((16,21),(1,5)),
    ((1,5),(24,25)),((24,25),(31,31)),((31,31),(25,24)),((25,24),(5,1)),
    ((5,1),(21,16)),((21,16),(6,2)),((6,2),(28,23)),((28,23),(49,43)),
    ((49,43),(38,22)),((38,22),(40,27)),((40,27),(37,20)),((37,20),(34,15)),
    ((34,15),(55,46)),((55,46),(36,18)),((36,18),(48,41)),((48,41),(51,45)),
    ((51,45),(59,54)),((59,54),(39,35)),((39,35),(58,53)),((58,53),(33,29)),
    ((33,29),(57,52)),((57,52),(50,44)),((50,44),(7,3)),((7,3),(47,42)),
    ((47,42),(8,4)),((8,4),(12,9)),((12,9),(30,26)),((30,26),(13,10)),
    ((13,10),(60,56)),((60,56),(14,11)),((14,11),(19,17)),((19,17),(32,32))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at61 :
  ∃ x y : Equiv.Perm (Fin 61),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 61-2 := by
  apply construct 61 (53,53) [
    ((53,53),(4,7)),((4,7),(56,60)),((56,60),(23,26)),((23,26),(30,32)),
    ((30,32),(24,27)),((24,27),(38,40)),((38,40),(25,28)),((25,28),(57,61)),
    ((57,61),(45,50)),((45,50),(34,43)),((34,43),(42,48)),((42,48),(39,46)),
    ((39,46),(44,49)),((44,49),(55,59)),((55,59),(13,18)),((13,18),(41,47)),
    ((41,47),(12,17)),((12,17),(1,9)),((1,9),(8,14)),((8,14),(10,15)),
    ((10,15),(31,35)),((31,35),(11,16)),((11,16),(54,58)),((54,58),(3,6)),
    ((3,6),(29,33)),((29,33),(2,5)),((2,5),(19,21)),((19,21),(20,22)),
    ((20,22),(51,51)),((51,51),(36,37)),((36,37),(52,52)),((52,52),(21,19)),
    ((21,19),(37,36)),((37,36),(22,20)),((22,20),(5,2)),((5,2),(33,29)),
    ((33,29),(6,3)),((6,3),(58,54)),((58,54),(16,11)),((16,11),(35,31)),
    ((35,31),(15,10)),((15,10),(14,8)),((14,8),(9,1)),((9,1),(17,12)),
    ((17,12),(47,41)),((47,41),(18,13)),((18,13),(59,55)),((59,55),(49,44)),
    ((49,44),(46,39)),((46,39),(48,42)),((48,42),(43,34)),((43,34),(50,45)),
    ((50,45),(61,57)),((61,57),(28,25)),((28,25),(40,38)),((40,38),(27,24)),
    ((27,24),(32,30)),((32,30),(26,23)),((26,23),(60,56)),((60,56),(7,4)),
    ((7,4),(53,53))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at62 :
  ∃ x y : Equiv.Perm (Fin 62),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 62-2 := by
  apply construct 62 (51,51) [
    ((51,51),(10,12)),((10,12),(57,60)),((57,60),(42,46)),((42,46),(56,59)),
    ((56,59),(4,8)),((4,8),(49,54)),((49,54),(38,44)),((38,44),(48,53)),
    ((48,53),(29,35)),((29,35),(47,52)),((47,52),(3,7)),((3,7),(14,19)),
    ((14,19),(22,34)),((22,34),(26,41)),((26,41),(27,43)),((27,43),(37,62)),
    ((37,62),(28,45)),((28,45),(17,25)),((17,25),(24,40)),((24,40),(16,23)),
    ((16,23),(33,61)),((33,61),(20,32)),((20,32),(15,21)),((15,21),(13,18)),
    ((13,18),(1,5)),((1,5),(36,39)),((36,39),(2,6)),((2,6),(55,58)),
    ((55,58),(9,11)),((9,11),(30,31)),((30,31),(50,50)),((50,50),(31,30)),
    ((31,30),(11,9)),((11,9),(58,55)),((58,55),(6,2)),((6,2),(39,36)),
    ((39,36),(5,1)),((5,1),(18,13)),((18,13),(21,15)),((21,15),(32,20)),
    ((32,20),(61,33)),((61,33),(23,16)),((23,16),(40,24)),((40,24),(25,17)),
    ((25,17),(45,28)),((45,28),(62,37)),((62,37),(41,26)),((41,26),(43,27)),
    ((43,27),(34,22)),((34,22),(19,14)),((19,14),(7,3)),((7,3),(52,47)),
    ((52,47),(35,29)),((35,29),(53,48)),((53,48),(44,38)),((44,38),(54,49)),
    ((54,49),(8,4)),((8,4),(59,56)),((59,56),(46,42)),((46,42),(60,57)),
    ((60,57),(12,10)),((12,10),(51,51))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at63 :
  ∃ x y : Equiv.Perm (Fin 63),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 63-2 := by
  apply construct 63 (32,32) [
    ((32,32),(17,19)),((17,19),(26,27)),((26,27),(9,12)),((9,12),(34,36)),
    ((34,36),(10,13)),((10,13),(42,44)),((42,44),(11,14)),((11,14),(4,8)),
    ((4,8),(57,62)),((57,62),(22,26)),((22,26),(58,63)),((58,63),(53,59)),
    ((53,59),(40,50)),((40,50),(35,47)),((35,47),(18,38)),((18,38),(37,48)),
    ((37,48),(15,33)),((15,33),(43,52)),((43,52),(28,41)),((28,41),(39,49)),
    ((39,49),(46,54)),((46,54),(56,61)),((56,61),(45,51)),((45,51),(55,60)),
    ((55,60),(3,7)),((3,7),(23,28)),((23,28),(2,6)),((2,6),(16,21)),
    ((16,21),(1,5)),((1,5),(24,25)),((24,25),(30,30)),((30,30),(21,20)),
    ((21,20),(31,31)),((31,31),(25,24)),((25,24),(5,1)),((5,1),(27,22)),
    ((27,22),(6,2)),((6,2),(44,39)),((44,39),(7,3)),((7,3),(60,55)),
    ((60,55),(29,23)),((29,23),(61,56)),((61,56),(54,46)),((54,46),(41,29)),
    ((41,29),(51,42)),((51,42),(52,43)),((52,43),(33,15)),((33,15),(48,37)),
    ((48,37),(38,18)),((38,18),(47,35)),((47,35),(50,40)),((50,40),(59,53)),
    ((59,53),(63,58)),((63,58),(20,16)),((20,16),(62,57)),((62,57),(8,4)),
    ((8,4),(13,10)),((13,10),(49,45)),((49,45),(14,11)),((14,11),(36,34)),
    ((36,34),(12,9)),((12,9),(19,17)),((19,17),(32,32))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at64 :
  ∃ x y : Equiv.Perm (Fin 64),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 64-2 := by
  apply construct 64 (33,33) [
    ((33,33),(10,13)),((10,13),(53,55)),((53,55),(11,14)),((11,14),(5,9)),
    ((5,9),(58,63)),((58,63),(23,27)),((23,27),(59,64)),((59,64),(54,60)),
    ((54,60),(57,62)),((57,62),(46,52)),((46,52),(56,61)),((56,61),(4,8)),
    ((4,8),(45,51)),((45,51),(40,48)),((40,48),(31,43)),((31,43),(20,37)),
    ((20,37),(12,34)),((12,34),(1,30)),((1,30),(15,35)),((15,35),(28,39)),
    ((28,39),(18,36)),((18,36),(41,47)),((41,47),(22,38)),((22,38),(42,49)),
    ((42,49),(44,50)),((44,50),(24,29)),((24,29),(3,7)),((3,7),(16,21)),
    ((16,21),(2,6)),((2,6),(17,19)),((17,19),(25,26)),((25,26),(32,32)),
    ((32,32),(26,25)),((26,25),(19,17)),((19,17),(6,2)),((6,2),(21,16)),
    ((21,16),(7,3)),((7,3),(29,24)),((29,24),(50,44)),((50,44),(49,42)),
    ((49,42),(38,22)),((38,22),(47,41)),((47,41),(36,18)),((36,18),(39,28)),
    ((39,28),(35,15)),((35,15),(30,1)),((30,1),(34,12)),((34,12),(37,20)),
    ((37,20),(43,31)),((43,31),(48,40)),((48,40),(51,45)),((51,45),(8,4)),
    ((8,4),(61,56)),((61,56),(52,46)),((52,46),(62,57)),((62,57),(60,54)),
    ((60,54),(64,59)),((64,59),(27,23)),((27,23),(63,58)),((63,58),(9,5)),
    ((9,5),(14,11)),((14,11),(55,53)),((55,53),(13,10)),((13,10),(33,33))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at65 :
  ∃ x y : Equiv.Perm (Fin 65),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 65-2 := by
  apply construct 65 (23,23) [
    ((23,23),(38,39)),((38,39),(54,56)),((54,56),(4,7)),((4,7),(60,64)),
    ((60,64),(31,34)),((31,34),(61,65)),((61,65),(52,57)),((52,57),(45,51)),
    ((45,51),(1,24)),((1,24),(32,43)),((32,43),(37,46)),((37,46),(19,35)),
    ((19,35),(42,49)),((42,49),(28,36)),((28,36),(41,48)),((41,48),(17,25)),
    ((17,25),(40,47)),((40,47),(44,50)),((44,50),(59,63)),((59,63),(11,16)),
    ((11,16),(20,26)),((20,26),(10,15)),((10,15),(21,31)),((21,31),(12,18)),
    ((12,18),(8,13)),((8,13),(9,14)),((9,14),(58,62)),((58,62),(3,6)),
    ((3,6),(29,33)),((29,33),(2,5)),((2,5),(53,55)),((53,55),(22,22)),
    ((22,22),(55,53)),((55,53),(5,2)),((5,2),(33,29)),((33,29),(6,3)),
    ((6,3),(62,58)),((62,58),(14,9)),((14,9),(34,30)),((34,30),(13,8)),
    ((13,8),(18,12)),((18,12),(25,17)),((25,17),(15,10)),((15,10),(26,20)),
    ((26,20),(16,11)),((16,11),(63,59)),((63,59),(50,44)),((50,44),(48,41)),
    ((48,41),(27,21)),((27,21),(47,40)),((47,40),(36,28)),((36,28),(49,42)),
    ((49,42),(35,19)),((35,19),(46,37)),((46,37),(43,32)),((43,32),(24,1)),
    ((24,1),(51,45)),((51,45),(57,52)),((57,52),(65,61)),((65,61),(30,27)),
    ((30,27),(64,60)),((64,60),(7,4)),((7,4),(56,54)),((56,54),(39,38)),
    ((39,38),(23,23))]
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem at66 :
  ∃ x y : Equiv.Perm (Fin 66),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ 66-2 := by
  apply construct 66 (23,23) [
    ((23,23),(30,31)),((30,31),(39,41)),((39,41),(38,40)),((38,40),(61,66)),
    ((61,66),(42,51)),((42,51),(56,62)),((56,62),(60,65)),((60,65),(5,11)),
    ((5,11),(25,50)),((25,50),(28,55)),((28,55),(1,32)),((1,32),(21,49)),
    ((21,49),(27,54)),((27,54),(18,37)),((18,37),(26,52)),((26,52),(7,15)),
    ((7,15),(17,36)),((17,36),(6,13)),((6,13),(2,8)),((2,8),(19,24)),
    ((19,24),(3,9)),((3,9),(29,34)),((29,34),(4,10)),((4,10),(58,63)),
    ((58,63),(14,18)),((14,18),(59,64)),((59,64),(53,57)),((53,57),(43,46)),
    ((43,46),(12,14)),((12,14),(44,47)),((44,47),(33,35)),((33,35),(45,48)),
    ((45,48),(37,39)),((37,39),(22,22)),((22,22),(48,45)),((48,45),(35,33)),
    ((35,33),(46,43)),((46,43),(20,16)),((20,16),(47,44)),((47,44),(57,53)),
    ((57,53),(64,59)),((64,59),(16,12)),((16,12),(63,58)),((63,58),(10,4)),
    ((10,4),(34,29)),((34,29),(9,3)),((9,3),(24,19)),((24,19),(8,2)),
    ((8,2),(13,6)),((13,6),(36,17)),((36,17),(15,7)),((15,7),(52,26)),
    ((52,26),(41,20)),((41,20),(54,27)),((54,27),(49,21)),((49,21),(32,1)),
    ((32,1),(55,28)),((55,28),(50,25)),((50,25),(11,5)),((11,5),(65,60)),
    ((65,60),(62,56)),((62,56),(51,42)),((51,42),(66,61)),((66,61),(31,30)),
    ((31,30),(40,38)),((40,38),(23,23))]
  decide +kernel

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a288247_R1.H2 := by
  intro h₁ h₂ h₃ h₄ n hn
  by_cases hs : n ≤ 66
  · interval_cases n
    · exact at21
    · exact at22
    · exact at23
    · exact at24
    · exact at25
    · exact at26
    · exact at27
    · exact at28
    · exact at29
    · exact at30
    · exact at31
    · exact at32
    · exact at33
    · exact at34
    · exact at35
    · exact at36
    · exact at37
    · exact at38
    · exact at39
    · exact at40
    · exact at41
    · exact at42
    · exact at43
    · exact at44
    · exact at45
    · exact at46
    · exact at47
    · exact at48
    · exact at49
    · exact at50
    · exact at51
    · exact at52
    · exact at53
    · exact at54
    · exact at55
    · exact at56
    · exact at57
    · exact at58
    · exact at59
    · exact at60
    · exact at61
    · exact at62
    · exact at63
    · exact at64
    · exact at65
    · exact at66
  by_cases hm : n < 154 ∨ n % 4 ≠ 2
  · obtain ⟨p,l,h⟩ := h₄ n (by omega) hm
    exact construct n p l h
  let k := (n-154)/12
  have he : n = 154 + 12*k ∨ n = 158 + 12*k ∨ n = 162 + 12*k := by
    unfold k
    omega
  rcases he with e|e|e
  · rw [e]
    exact h₁ k
  · rw [e]
    exact h₂ k
  · rw [e]
    exact h₃ k

end OMA.R_oeis_a288247_R1_H2_R2
