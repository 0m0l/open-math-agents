import OMAReductions.R_arxiv_1804_10336_R1

-- Credit: @mattdax (AI-assisted).
-- Straight-line data adapted from Clancy et al., arXiv:1804.10336v2, Figure 5.
-- The finite incidence and crossing assertions are independently recomputed in the kernel.
namespace CubicCert
abbrev V := Fin 30
abbrev E := Fin 45
abbrev P := ℤ × ℤ
def point (v : V) : P := (#[(9988,1016), (7984,8996), (10987,10011), (1008,8010), (6004,7993), (7986,8011), (1981,7004), (3007,7018), (4980,7008), (5997,6994), (2017,5986), (4000,5981), (4981,5981), (6014,5980), (4004,2993), (6007,4981), (5013,3994), (6008,3011), (8015,2994), (3002,1994), (4994,2009), (7998,1981), (7006,4015), (986,991), (4020,998), (10987,1), (12,7), (8012,992), (6999,9998), (17,10011)] : Array P)[v.val]!
def edge (e : E) : V × V := (#[(0,9), (0,25), (0,27), (1,2), (1,5), (1,6), (2,25), (2,28), (3,4), (3,23), (3,29), (4,5), (4,8), (5,18), (6,7), (6,10), (7,13), (7,19), (8,9), (8,12), (9,13), (10,11), (10,26), (11,12), (11,14), (12,16), (13,15), (14,17), (14,24), (15,17), (15,22), (16,20), (16,22), (17,18), (18,21), (19,20), (19,23), (20,21), (21,27), (22,28), (23,24), (24,25), (26,27), (26,29), (28,29)] : Array (V × V))[e.val]!
def pairs : List (E × E) := [(0,13), (0,39), (5,8), (5,39), (9,22), (11,39), (16,19), (17,21), (27,31), (28,35), (29,32), (41,42)]

def det (a b : P) : ℤ := a.1 * b.2 - a.2 * b.1
def src (i : E) : P := point (edge i).1
def dir (i : E) : P := point (edge i).2 - src i
def interior (num den : ℤ) : Prop := (0 < num ∧ num < den) ∨ (den < num ∧ num < 0)
instance (n d : ℤ) : Decidable (interior n d) := inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))
def crosses (i j : E) : Prop :=
 let x := src j - src i
 let d := det (dir i) (dir j)
 interior (det x (dir j)) d ∧ interior (det x (dir i)) d
instance (i j : E) : Decidable (crosses i j) := inferInstanceAs (Decidable (_ ∧ _))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem crossTable : ∀ i j : E, i < j → (crosses i j ↔ (i,j) ∈ pairs) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem transv : ∀ i j : E, i < j → det (dir i) (dir j) ≠ 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem clearVertex : ∀ i : E, ∀ v : V, v ≠ (edge i).1 → v ≠ (edge i).2 →
 det (dir i) (point v - src i) ≠ 0 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem nonzero : ∀ i : E, dir i ≠ (0,0) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem uniquePts : ∀ i j : V, point i = point j → i = j := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem uniqueEdges : ∀ i j : E, edge i = edge j → i = j := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem edgeOrder : ∀ i : E, (edge i).1 < (edge i).2 := by decide +kernel
theorem pairCount : pairs.length = 12 := by rfl
def G : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ i : E, edge i = (min u v, max u v)
  symm := ⟨fun u v h => ⟨Ne.symm h.1, by simpa [min_comm v u, max_comm v u] using h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ∃ i : E, edge i = (min u v, max u v)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem reg : G.IsRegularOfDegree 3 := by
  change ∀ v : V, G.degree v = 3
  decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem conn : G.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, ?_⟩
  have h0 : G.Reachable 0 0 := .refl _
  have h9 : G.Reachable 0 9 := h0.trans (SimpleGraph.Adj.reachable (show G.Adj 0 9 by decide +kernel))
  have h25 : G.Reachable 0 25 := h0.trans (SimpleGraph.Adj.reachable (show G.Adj 0 25 by decide +kernel))
  have h27 : G.Reachable 0 27 := h0.trans (SimpleGraph.Adj.reachable (show G.Adj 0 27 by decide +kernel))
  have h8 : G.Reachable 0 8 := h9.trans (SimpleGraph.Adj.reachable (show G.Adj 9 8 by decide +kernel))
  have h13 : G.Reachable 0 13 := h9.trans (SimpleGraph.Adj.reachable (show G.Adj 9 13 by decide +kernel))
  have h2 : G.Reachable 0 2 := h25.trans (SimpleGraph.Adj.reachable (show G.Adj 25 2 by decide +kernel))
  have h24 : G.Reachable 0 24 := h25.trans (SimpleGraph.Adj.reachable (show G.Adj 25 24 by decide +kernel))
  have h21 : G.Reachable 0 21 := h27.trans (SimpleGraph.Adj.reachable (show G.Adj 27 21 by decide +kernel))
  have h26 : G.Reachable 0 26 := h27.trans (SimpleGraph.Adj.reachable (show G.Adj 27 26 by decide +kernel))
  have h4 : G.Reachable 0 4 := h8.trans (SimpleGraph.Adj.reachable (show G.Adj 8 4 by decide +kernel))
  have h12 : G.Reachable 0 12 := h8.trans (SimpleGraph.Adj.reachable (show G.Adj 8 12 by decide +kernel))
  have h7 : G.Reachable 0 7 := h13.trans (SimpleGraph.Adj.reachable (show G.Adj 13 7 by decide +kernel))
  have h15 : G.Reachable 0 15 := h13.trans (SimpleGraph.Adj.reachable (show G.Adj 13 15 by decide +kernel))
  have h1 : G.Reachable 0 1 := h2.trans (SimpleGraph.Adj.reachable (show G.Adj 2 1 by decide +kernel))
  have h28 : G.Reachable 0 28 := h2.trans (SimpleGraph.Adj.reachable (show G.Adj 2 28 by decide +kernel))
  have h14 : G.Reachable 0 14 := h24.trans (SimpleGraph.Adj.reachable (show G.Adj 24 14 by decide +kernel))
  have h23 : G.Reachable 0 23 := h24.trans (SimpleGraph.Adj.reachable (show G.Adj 24 23 by decide +kernel))
  have h18 : G.Reachable 0 18 := h21.trans (SimpleGraph.Adj.reachable (show G.Adj 21 18 by decide +kernel))
  have h20 : G.Reachable 0 20 := h21.trans (SimpleGraph.Adj.reachable (show G.Adj 21 20 by decide +kernel))
  have h10 : G.Reachable 0 10 := h26.trans (SimpleGraph.Adj.reachable (show G.Adj 26 10 by decide +kernel))
  have h29 : G.Reachable 0 29 := h26.trans (SimpleGraph.Adj.reachable (show G.Adj 26 29 by decide +kernel))
  have h3 : G.Reachable 0 3 := h4.trans (SimpleGraph.Adj.reachable (show G.Adj 4 3 by decide +kernel))
  have h5 : G.Reachable 0 5 := h4.trans (SimpleGraph.Adj.reachable (show G.Adj 4 5 by decide +kernel))
  have h11 : G.Reachable 0 11 := h12.trans (SimpleGraph.Adj.reachable (show G.Adj 12 11 by decide +kernel))
  have h16 : G.Reachable 0 16 := h12.trans (SimpleGraph.Adj.reachable (show G.Adj 12 16 by decide +kernel))
  have h6 : G.Reachable 0 6 := h7.trans (SimpleGraph.Adj.reachable (show G.Adj 7 6 by decide +kernel))
  have h19 : G.Reachable 0 19 := h7.trans (SimpleGraph.Adj.reachable (show G.Adj 7 19 by decide +kernel))
  have h17 : G.Reachable 0 17 := h15.trans (SimpleGraph.Adj.reachable (show G.Adj 15 17 by decide +kernel))
  have h22 : G.Reachable 0 22 := h15.trans (SimpleGraph.Adj.reachable (show G.Adj 15 22 by decide +kernel))
  intro v
  fin_cases v <;> assumption
end CubicCert
namespace CubicGeometry
abbrev P := ℤ × ℤ
def det (a b : P) : ℤ := a.1*b.2-a.2*b.1
noncomputable def pos (p : P) : ℝ × ℝ := ((p.1 : ℝ),(p.2 : ℝ))
noncomputable def run (p v : P) (t : ℝ) : ℝ × ℝ := ((p.1 : ℝ) + t*(v.1 : ℝ), (p.2 : ℝ) + t*(v.2 : ℝ))

theorem subfst (a b : P) : (a-b).1 = a.1-b.1 := rfl
theorem subsnd (a b : P) : (a-b).2 = a.2-b.2 := rfl

theorem indexed (p q : P) (t : unitInterval) :
 Path.segment (pos p) (pos q) t = run p (q-p) (t:ℝ) := by
  change AffineMap.lineMap (pos p) (pos q) (t:ℝ) = _
  rw [AffineMap.lineMap_apply_module']
  apply Prod.ext <;> dsimp [pos,run] <;> push_cast <;> ring

theorem cramer (p v q w : P) (t u : ℝ) (h : run p v t = run q w u) :
    t * (det v w : ℝ) = (det (q-p) w : ℝ) ∧
    u * (det v w : ℝ) = (det (q-p) v : ℝ) := by
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  dsimp [run] at hx hy
  constructor
  · simp only [det,subfst,subsnd,Int.cast_sub,Int.cast_mul]
    linear_combination (w.2 : ℝ) * hx - (w.1 : ℝ) * hy
  · simp only [det,subfst,subsnd,Int.cast_sub,Int.cast_mul]
    linear_combination (v.2 : ℝ) * hx - (v.1 : ℝ) * hy

theorem avoids (p v q : P) (h : det v (q-p) ≠ 0) (t : ℝ) : run p v t ≠ pos q := by
  intro eq
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  dsimp [pos,run] at hx hy
  apply h
  apply Int.cast_injective (α := ℝ)
  simp only [det,subfst,subsnd,Int.cast_sub,Int.cast_mul,Int.cast_zero]
  linear_combination (v.2 : ℝ) * hx - (v.1 : ℝ) * hy

theorem strictNum {t : ℝ} {n d : ℤ} (h0 : 0 < t) (h1 : t < 1) (hd : d ≠ 0)
    (h : t*(d:ℝ) = n) : (0 < n ∧ n < d) ∨ (d < n ∧ n < 0) := by
  rcases lt_or_gt_of_ne hd with hdn | hdp
  · right
    have hd' : (d:ℝ) < 0 := by exact_mod_cast hdn
    have hlt := mul_lt_mul_of_neg_right h1 hd'
    have hgt := mul_lt_mul_of_neg_right h0 hd'
    rw [h,one_mul] at hlt; rw [h,zero_mul] at hgt
    exact ⟨by exact_mod_cast hlt, by exact_mod_cast hgt⟩
  · left
    have hd' : 0 < (d:ℝ) := by exact_mod_cast hdp
    have hlt := mul_lt_mul_of_pos_right h1 hd'
    have hgt := mul_lt_mul_of_pos_right h0 hd'
    rw [h,one_mul] at hlt; rw [h,zero_mul] at hgt
    exact ⟨by exact_mod_cast hgt, by exact_mod_cast hlt⟩
end CubicGeometry

namespace CubicCert
open OMA.S_arxiv_1804_10336
private def edgeOf (i : E) : DrawingEdge G := ⟨edge i, edgeOrder i, (edgeOrder i).ne, i, by
  rw [min_eq_left (edgeOrder i).le, max_eq_right (edgeOrder i).le]⟩
private theorem edgeOnto (e : DrawingEdge G) : ∃ i, edgeOf i = e := by
  obtain ⟨i,hi⟩ := e.2.2.2
  refine ⟨i,Subtype.ext ?_⟩
  simpa [edgeOf,min_eq_left e.2.1.le, max_eq_right e.2.1.le] using hi
private theorem edgeInj : Function.Injective edgeOf := by
  intro i j h
  exact uniqueEdges i j (congrArg Subtype.val h)
private noncomputable def ei : E ≃ DrawingEdge G := Equiv.ofBijective edgeOf ⟨edgeInj,edgeOnto⟩
private noncomputable def vpos : V ↪ ℝ × ℝ where
  toFun v := CubicGeometry.pos (point v)
  inj' := by
    intro i j hij
    apply uniquePts
    apply Prod.ext
    · have hx : ((point i).1 : ℝ) = ((point j).1 : ℝ) := congrArg Prod.fst hij
      exact_mod_cast hx
    · have hy : ((point i).2 : ℝ) = ((point j).2 : ℝ) := congrArg Prod.snd hij
      exact_mod_cast hy
private noncomputable def arc (e : DrawingEdge G) : Path (vpos e.val.1) (vpos e.val.2) :=
  Path.segment _ _
private theorem arcVal (i : E) (t : unitInterval) :
    arc (ei i) t = CubicGeometry.run (src i) (dir i) t := CubicGeometry.indexed _ _ _
private noncomputable def ot (i j : E) : ℝ := (det (src j-src i) (dir j) : ℝ) / (det (dir i) (dir j):ℝ)
private noncomputable def label (ij : E × E) : Set (DrawingEdge G) × (ℝ × ℝ) :=
  ({ei ij.1,ei ij.2}, CubicGeometry.run (src ij.1) (dir ij.1) (ot ij.1 ij.2))
private noncomputable def ints : Finset (Set (DrawingEdge G) × (ℝ × ℝ)) :=
  by classical exact pairs.toFinset.image label
private theorem pairHit {i j : E} (hij : i<j) {t u : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) (hu : u ∈ Set.Ioo (0 : unitInterval) 1)
    (h : arc (ei i) t = arc (ei j) u) : (({ei i,ei j} : Set (DrawingEdge G)),arc (ei i) t) ∈ ints := by
  classical
  rw [arcVal,arcVal] at h
  have hh := CubicGeometry.cramer _ _ _ _ _ _ h
  have hD := transv i j hij
  have mem := (crossTable i j hij).1 ⟨CubicGeometry.strictNum ht.1 ht.2 hD hh.1,
                                         CubicGeometry.strictNum hu.1 hu.2 hD hh.2⟩
  have hD' : (det (dir i) (dir j) : ℝ) ≠ 0 := by exact_mod_cast hD
  have hval : (t:ℝ) = ot i j := (eq_div_iff hD').2 hh.1
  apply Finset.mem_image.mpr
  refine ⟨(i,j),List.mem_toFinset.mpr mem,?_⟩
  simp only [label,arcVal,hval]
private theorem drawing : drawsWithAtMost G 12 := by
  classical
  refine ⟨vpos,arc,fun e => Path.segment_injective_of_ne <| vpos.injective.ne e.2.1.ne,?_,ints,?_,?_⟩
  · intro e t ht v
    obtain ⟨i,rfl⟩ := ei.surjective e
    by_cases hs : v = (edge i).1
    · subst v
      intro h
      have hz := (arc (ei i)).source
      exact ht.1.ne ((Path.segment_injective_of_ne (vpos.injective.ne (edgeOrder i).ne)) (hz.trans h.symm))
    by_cases he : v = (edge i).2
    · subst v
      intro h
      have hz := (arc (ei i)).target
      exact ht.2.ne ((Path.segment_injective_of_ne (vpos.injective.ne (edgeOrder i).ne)) (h.trans hz.symm))
    rw [arcVal]
    exact CubicGeometry.avoids _ _ _ (clearVertex i v hs he) _
  · exact (Finset.card_image_le).trans <| (List.toFinset_card_le pairs).trans_eq pairCount
  · intro e f hef t ht u hu heq
    obtain ⟨i,rfl⟩ := ei.surjective e
    obtain ⟨j,rfl⟩ := ei.surjective f
    rcases lt_or_gt_of_ne (fun h => hef (congrArg ei h)) with hij | hji
    · exact pairHit hij ht hu heq
    · simpa only [Set.pair_comm (ei j) (ei i), ← heq] using pairHit hji hu ht heq.symm
private theorem reg_any (F F' : ∀ v : V, Fintype (G.neighborSet v))
    (h : @SimpleGraph.IsRegularOfDegree V G F 3) :
    @SimpleGraph.IsRegularOfDegree V G F' 3 := by
  have heq : F = F' := Subsingleton.elim F F'
  cases heq
  exact h
end CubicCert

theorem OMA.solution : OMA.R_arxiv_1804_10336_R1.H1 := by
  exact ⟨CubicCert.G, fun _ _ => Iff.rfl, CubicCert.conn, CubicCert.reg_any _ _ CubicCert.reg, CubicCert.drawing⟩
