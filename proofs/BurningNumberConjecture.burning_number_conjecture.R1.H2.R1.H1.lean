import OMAReductions.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1
import Mathlib

/-!
A tree on at most `k²` vertices and of diameter at most `2k` burns in `k` rounds
for `k ≥ 2`. Root it at a midpoint of a diameter. If the outermost level has
fewer than `k` vertices, burn the root and then those vertices individually.
Otherwise the first `k-1` non-root levels contain fewer than `k(k-1)` vertices.

The counting lemma selects one ancestor at each of `h` levels whenever their
combined size is less than `h(h+1)`. If deleting any first-level branch failed,
sum the lower bounds for the remaining levels over the deleted branches.
Each later vertex is counted in every branch deletion except its own.
The selected ancestors reach the last two levels in time, and the first fire
covers the interior.

This proves the bounded-diameter step of OMA reduction #231310 for the
Bonato–Janssen–Roshanbin burning number conjecture.
-/

namespace OMA.TreeLayers
open Finset SimpleGraph BurningNumberConjecture

private def layerCost {V L : Type*} [DecidableEq V] (a : L → ℕ → V) (U : Finset L) (h : ℕ) :=
  ∑ j ∈ range h, (U.image (fun x => a x j)).card

private theorem count_step (b s h : ℕ) (hb : 1 < b)
    (hs : b * (h*(h+1)) + s ≤ b*s) : (h+1)*(h+2) ≤ b+s := by
  zify at *
  by_contra! hn
  have sq : 0 ≤ ((b : ℤ)-h-1)*((b : ℤ)-h-2) := by
    by_cases le : (b : ℤ) ≤ h+1
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith [mul_pos (show (0 : ℤ) < b-1 by omega)
    (show (0 : ℤ) < ((h:ℤ)+1)*(h+2)-(b+s) by omega)]

theorem small_layer_selection {V L : Type*} [Nonempty V] [DecidableEq V] (h : ℕ)
    (a : L → ℕ → V) (U : Finset L)
    (coherent : ∀ x ∈ U, ∀ y ∈ U, ∀ i j, i ≤ j → j < h →
      a x j = a y j → a x i = a y i)
    (small : layerCost a U h < h*(h+1)) :
    ∃ c : ℕ → V, ∀ x ∈ U, ∃ i < h, a x i = c i := by
  classical
  induction h generalizing U a with
  | zero => simp [layerCost] at small
  | succ h ih =>
    let B := U.image (fun x => a x 0)
    let f (x : L) (j : ℕ) := a x (j+1)
    let keep (b : V) := U.filter (fun x => a x 0 ≠ b)
    let part (b : V) := U.filter (fun x => a x 0 = b)
    have memb {x} (hx : x ∈ U) : a x 0 ∈ B := mem_image_of_mem _ hx
    have splitCost : layerCost a U (h+1) = B.card + layerCost f U h := by
      simpa only [layerCost,B,f,add_comm] using
        (Finset.sum_range_succ' (fun j => (U.image (fun x => a x j)).card) h)
    by_cases hb : B.card ≤ 1
    · by_cases ex : U.Nonempty
      · obtain ⟨x,hx⟩ := ex
        exact ⟨fun _ => a x 0,fun y hy => ⟨0,by omega,card_le_one.mp hb _ (memb hy) _ (memb hx)⟩⟩
      · exact ⟨fun _ => Classical.arbitrary V,fun x hx => (ex ⟨x,hx⟩).elim⟩
    have partition (j) (hj : j < h) :
        (U.image (fun x => f x j)).card =
          ∑ b ∈ B, ((part b).image (fun x => f x j)).card := by
      have e : U.image (fun x => f x j) = B.biUnion (fun b => (part b).image (fun x => f x j)) := by
        ext v
        constructor
        · rintro hv
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
          exact mem_biUnion.mpr ⟨_,memb hx,mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)⟩
        · intro hv
          obtain ⟨b,_,hv⟩ := mem_biUnion.mp hv
          obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
          exact mem_image_of_mem _ (mem_filter.mp hx).1
      rw [e,card_biUnion]
      intro b _ d _ ne
      apply Finset.disjoint_left.mpr
      intro v hv hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨y,hy,e⟩ := mem_image.mp hw
      have eq := coherent y (mem_filter.mp hy).1 x (mem_filter.mp hx).1 0 (j+1) (by omega) (by omega) e
      exact ne ((mem_filter.mp hx).2.symm.trans (eq.symm.trans (mem_filter.mp hy).2))
    have each (b : V) : layerCost f (keep b) h + layerCost f (part b) h = layerCost f U h := by
      unfold layerCost
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have e : (keep b).image (fun x => f x j) ∪ (part b).image (fun x => f x j) =
          U.image (fun x => f x j) := by
        rw [← image_union]
        congr 1
        ext x
        simp [keep,part]
        tauto
      rw [← e,card_union_of_disjoint]
      apply Finset.disjoint_left.mpr
      intro v hv hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
      obtain ⟨y,hy,e⟩ := mem_image.mp hw
      exact (mem_filter.mp hx).2 <| (coherent y (mem_filter.mp hy).1 x (mem_filter.mp hx).1
        0 (j+1) (by omega) (by have := mem_range.mp hj; omega) e).symm.trans (mem_filter.mp hy).2
    have mass : ∑ b ∈ B, layerCost f (part b) h = layerCost f U h := by
      unfold layerCost
      rw [sum_comm]
      exact sum_congr rfl (fun j hj => (partition j (mem_range.mp hj)).symm)
    have good : ∃ b ∈ B, ∃ c : ℕ → V, ∀ x ∈ keep b, ∃ i < h, f x i = c i := by
      by_contra! none
      have big (b) (hb : b ∈ B) : h*(h+1) ≤ layerCost f (keep b) h := by
        by_contra! tiny
        obtain ⟨c,hc⟩ := ih f (keep b) (fun x hx y hy i j le endJ eq =>
          coherent x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (i+1) (j+1)
            (by omega) (by omega) eq) tiny
        obtain ⟨x,hx,bad⟩ := none b hb c
        obtain ⟨i,hi,eq⟩ := hc x hx
        exact bad i hi eq
      have sumIneq := Finset.sum_le_sum (s := B) (fun b hb => Nat.add_le_add_right (big b hb) (layerCost f (part b) h))
      simp_rw [each] at sumIneq
      rw [sum_add_distrib, mass] at sumIneq
      simp only [sum_const,Nat.nsmul_eq_mul] at sumIneq
      have step := count_step _ _ h (Nat.lt_of_not_ge hb) sumIneq
      rw [splitCost] at small
      exact (Nat.not_lt_of_ge step) small
    obtain ⟨b,_,c,hc⟩ := good
    refine ⟨fun i => Nat.casesOn i b c,?_⟩
    intro x hx
    by_cases eq : a x 0 = b
    · exact ⟨0,by omega,eq⟩
    · obtain ⟨i,hi,hit⟩ := hc x (mem_filter.mpr ⟨hx,eq⟩)
      exact ⟨i+1,by omega,hit⟩


variable {V : Type} {G : SimpleGraph V}

theorem at_depth {d x : V} (tr : G.IsTree) (p : G.Walk d x)
    (geo : p.length = G.dist d x) {i : ℕ} (hi : i ≤ p.length) :
    G.dist d (p.getVert i) = i ∧ G.dist (p.getVert i) x = p.length - i := by
  have hlo := G.dist_le (p.take i)
  rw [Walk.take_length, inf_eq_left.mpr hi] at hlo
  have hhi := G.dist_le (p.drop i)
  rw [Walk.drop_length] at hhi
  have tri := tr.connected.dist_triangle (u := d) (v := p.getVert i) (w := x)
  omega

theorem shared_segment {d x y : V} (tr : G.IsTree) (p : G.Walk d x) (q : G.Walk d y)
    (hp : p.IsPath) (hq : q.IsPath) {i j : ℕ} (hij : i ≤ j)
    (eq : p.getVert j = q.getVert j) : p.getVert i = q.getVert i := by
  let t := (q.take j).copy rfl eq.symm
  have ht : t.IsPath := (Walk.isPath_copy _ _ _).mpr (hq.take j)
  have he : p.take j = t := Subtype.mk.inj <|
    (tr.isAcyclic.subsingleton_path d _).elim ⟨_,hp.take j⟩ ⟨_,ht⟩
  have := congrArg (fun v : G.Walk d (p.getVert j) => v.getVert i) he
  simpa only [t, Walk.getVert_copy, Walk.take_getVert, inf_eq_right.mpr hij] using this


theorem on_geodesic {x a z : V} (tr : G.IsTree) (p : G.Walk x a)
    (geo : p.length = G.dist x a) (mem : z ∈ p.support) :
    G.dist x z + G.dist z a = G.dist x a := by
  obtain ⟨i,eq,le⟩ := Walk.mem_support_iff_exists_getVert.mp mem
  have atI := at_depth tr p geo le
  rw [eq] at atI
  omega


theorem center_of_diameter [Fintype V] (tr : G.IsTree) {k : ℕ} (diam : G.diam ≤ 2*k) :
    ∃ c, ∀ x, G.dist c x ≤ k := by
  classical
  let _ : Nonempty V := tr.connected.nonempty
  obtain ⟨a,b,hdiam⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp,geo⟩ := tr.connected.exists_path_of_dist a b
  let i := G.diam / 2
  let c := p.getVert i
  have idx : i ≤ p.length := by dsimp only [i]; omega
  obtain ⟨lc,rc⟩ := at_depth tr p geo idx
  change G.dist a c = i at lc
  change G.dist c b = p.length-i at rc
  refine ⟨c,fun x => ?_⟩
  obtain ⟨pa,_,ga⟩ := tr.connected.exists_path_of_dist x a
  obtain ⟨pb,_,gb⟩ := tr.connected.exists_path_of_dist x b
  let via := pa.reverse.append pb
  have eq : via.bypass = p := Subtype.mk.inj <|
    (tr.isAcyclic.subsingleton_path a b).elim ⟨_,via.bypass_isPath⟩ ⟨_,hp⟩
  have mem : c ∈ via.support := via.support_bypass_subset_support (eq ▸ p.getVert_mem_support i)
  have sub : c ∈ pa.support ∨ c ∈ pb.support := by
    by_contra! hn
    change c ∈ (pa.reverse.append pb).support at mem
    rw [Walk.support_append,List.mem_append] at mem
    rcases mem with ha | hb
    · exact hn.1 (by simpa using ha)
    · exact hn.2 (List.tail_subset _ hb)
  have bound (v w : V) : G.dist v w ≤ G.diam :=
    G.dist_le_diam ((G.connected_iff_ediam_ne_top).mp tr.connected)
  rw [(show G.dist c x = G.dist x c from G.dist_comm)]
  rcases sub with ea | eb
  · have q := on_geodesic tr pa ga ea
    rw [(show G.dist c a = G.dist a c from G.dist_comm),lc] at q
    have := bound x a
    dsimp only [i] at *
    omega
  · have q := on_geodesic tr pb gb eb
    rw [rc] at q
    have := bound x b
    dsimp only [i] at *
    omega


theorem burn_few_last [Fintype V] (tr : G.IsTree) (root : V) {h : ℕ}
    (height : ∀ v, G.dist root v ≤ h+1)
    (few : (univ.filter (fun v => G.dist root v = h+1)).card ≤ h) :
    burningNumber G ≤ h+1 := by
  classical
  let F := univ.filter (fun v => G.dist root v = h+1)
  have cnt : Fintype.card ↥F ≤ Fintype.card (Fin h) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact few
  obtain ⟨idx⟩ := Function.Embedding.nonempty_of_card_le cnt
  let fire (i : Fin h) := if good : ∃ x : ↥F, idx x = i then good.choose.val else root
  have assign (x : ↥F) : fire (idx x) = x.val := by
    have hb : ∃ y : ↥F, idx y = idx x := ⟨x,rfl⟩
    simpa only [fire,dif_pos hb] using congrArg Subtype.val (idx.injective hb.choose_spec)
  let plan : Fin (h+1) → V := Fin.cons root fire
  apply Nat.sInf_le (s := {k | ∃ f : Fin k → V, IsBurningSequence G f})
  refine ⟨plan,fun x => ?_⟩
  by_cases hx : G.dist root x ≤ h
  · exact ⟨0,tr.connected _ _,by simpa [plan] using Nat.lt_succ_of_le hx⟩
  · have deg : G.dist root x = h+1 := by have := height x; omega
    let y : ↥F := ⟨x,by simp [F,deg]⟩
    refine ⟨(idx y).succ,tr.connected _ _,?_⟩
    rw [show plan (idx y).succ = x by simpa [plan] using assign y]
    simpa only [SimpleGraph.dist_self,zero_add] using (idx y).succ.isLt

theorem burn_rooted [Fintype V] (tr : G.IsTree) (root : V) {h : ℕ} (pos : 1 ≤ h)
    (height : ∀ v, G.dist root v ≤ h+1) (size : Fintype.card V ≤ (h+1)^2) :
    burningNumber G ≤ h+1 := by
  classical
  let _ : Nonempty V := ⟨root⟩
  let F := univ.filter (fun v => G.dist root v = h+1)
  by_cases few : F.card ≤ h
  · exact burn_few_last tr root height few
  let U := univ.filter (fun v => G.dist root v = h)
  choose path ispath geo using tr.connected.exists_path_of_dist root
  let a (x : V) (j : ℕ) := (path x).getVert (j+1)
  let lev (j : ℕ) := U.image (fun x => a x j)
  have depth {x j} (hx : x ∈ U) (hj : j < h) :
      G.dist root (a x j) = j+1 ∧ G.dist (a x j) x = h-(j+1) := by
    have e : (path x).length = h := (geo x).trans (mem_filter.mp hx).2
    simpa only [a,e] using at_depth tr (path x) (geo x) (i := j+1) (by omega)
  have memdepth {z j} (hz : z ∈ lev j) (hj : j < h) : G.dist root z = j+1 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (depth hx hj).1
  let layers := (range h).biUnion lev
  have total : layers.card = layerCost a U h := by
    apply card_biUnion
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro z zi zj
    have ei := memdepth zi (mem_range.mp hi)
    have ej := memdepth zj (mem_range.mp hj)
    omega
  have disj : Disjoint layers (insert root F) := by
    apply Finset.disjoint_left.mpr
    intro z hz other
    obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
    have lt := mem_range.mp hj
    have eql := memdepth hz lt
    rcases mem_insert.mp other with rfl | memF
    · simp at eql
    · have far := (mem_filter.mp memF).2
      omega
  have missing : root ∉ F := by simp [F]
  have budget := Finset.card_le_univ (layers ∪ insert root F)
  rw [card_union_of_disjoint disj,card_insert_of_notMem missing,total] at budget
  have bound : layerCost a U h < h*(h+1) := by nlinarith
  obtain ⟨c,hit⟩ := small_layer_selection h a U (fun x _ y _ i j le _ eq =>
    shared_segment tr _ _ (ispath x) (ispath y) (Nat.add_le_add_right le 1) eq) bound
  let fire (i : Fin (h+1)) := if c i.val ∈ lev i.val then c i.val else root
  have first : G.dist root (fire 0) ≤ 1 := by
    by_cases e : c 0 ∈ lev 0
    · simpa [fire,e] using (memdepth e pos).le
    · simp [fire,e]
  have serves {u : V} (hu : u ∈ U) : ∃ i : Fin (h+1), G.dist (fire i) u + i.val ≤ h-1 := by
    obtain ⟨i,hi,eq⟩ := hit u hu
    have m : c i ∈ lev i := eq ▸ mem_image_of_mem _ hu
    have dist := (depth hu hi).2
    refine ⟨⟨i,by omega⟩,?_⟩
    change G.dist (if c i ∈ lev i then c i else root) u + i ≤ h-1
    rw [if_pos m, ← eq]
    omega
  apply Nat.sInf_le (s := {k | ∃ f : Fin k → V, IsBurningSequence G f})
  refine ⟨fire,fun v => ?_⟩
  by_cases short : G.dist root v < h
  · refine ⟨0,tr.connected _ _,?_⟩
    have tri := tr.connected.dist_triangle (u := fire 0) (v := root) (w := v)
    rw [(show G.dist (fire 0) root = G.dist root (fire 0) from G.dist_comm)] at tri
    change G.dist (fire 0) v + 0 < h+1
    omega
  · let u := (path v).getVert h
    have len := geo v
    have hv := height v
    have ⟨du,uv⟩ := at_depth tr (path v) len (i := h) (by omega)
    change G.dist root u = h at du
    change G.dist u v = (path v).length - h at uv
    obtain ⟨i,cover⟩ := serves (u := u) (mem_filter.mpr ⟨mem_univ _,du⟩)
    have tri := tr.connected.dist_triangle (u := fire i) (v := u) (w := v)
    exact ⟨i,tr.connected _ _,by omega⟩

theorem bounded_diameter [Fintype V] (tr : G.IsTree) {k : ℕ} (hk : 2 ≤ k)
    (size : Fintype.card V ≤ k^2) (diam : G.diam ≤ 2*k) : burningNumber G ≤ k := by
  obtain ⟨root,height⟩ := center_of_diameter tr diam
  cases k with
  | zero => omega
  | succ h => exact burn_rooted tr root (by omega) height size

end OMA.TreeLayers

theorem OMA.solution : OMA.R_BurningNumberConjecture_burning_number_conjecture_R1_H2_R1.H1 := by
  intro k V _ T tr size hk _ _ diam
  exact OMA.TreeLayers.bounded_diameter tr (by omega) size.le diam
