import OMAReductions.R_erdos_580_R1

-- Step erdos-580.R1.H1: hypothesis H1 of reduction erdos-580.R1
-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/aist-loebl-komlos-sos-conjecture.R1.H3.R1.H1.lean (by @longvvy, via LTS Wiki)

/-!
Diameter-at-most-5 case of Erdos Problem 580 (Loebl's conjecture), following Piguet and Stein
(2008, arXiv:0712.3382, Theorem 2). The core diameter-5 embedding machinery (`DiameterFive`) is
adapted from `proofs/aist-loebl-komlos-sos-conjecture.R1.H3.R1.H1.lean` (credit: @longvvy),
bridged to `OMA.S_erdos_580.numHighDegree` and `SimpleGraph.IsContained`, with small-order cases
`m = 0` and `m = 1` handled explicitly.
-/

namespace DiameterFive

open SimpleGraph Finset

section Host

variable {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def into (s : Finset (Fin n)) (x : Fin n) : ℕ := (s.filter (G.Adj x)).card

lemma transpose (s t : Finset (Fin n)) :
    ∑ x ∈ s, into G t x = ∑ y ∈ t, into G s y := by
  simp only [into, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by
    by_cases h : G.Adj x y
    · simp [h, h.symm]
    · simp [h, mt Adj.symm h]

lemma splitDegree (s : Finset (Fin n)) (P : Fin n → Prop) [DecidablePred P] (x : Fin n) :
    into G (s.filter P) x + into G (s.filter fun y => ¬ P y) x = into G s x := by
  unfold into
  rw [filter_comm P, filter_comm (fun y => ¬ P y)]
  exact card_filter_add_card_filter_not ..

lemma into_univ (x : Fin n) : into G univ x = G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  exact congrArg Finset.card (by ext; simp)

lemma into_mono {s t : Finset (Fin n)} (h : s ⊆ t) (x : Fin n) :
    into G s x ≤ into G t x := card_le_card (filter_subset_filter _ h)

lemma into_pos {s : Finset (Fin n)} {x : Fin n} (h : 0 < into G s x) :
    ∃ y ∈ s, G.Adj x y := by
  obtain ⟨y, hy⟩ := card_pos.mp h
  exact ⟨y, mem_filter.mp hy⟩

/- Either both ends are large, with a quarter and a half of k large
neighbors respectively, or the first end can also use small neighbors
that themselves have at least half of k large neighbors. -/
set_option maxHeartbeats 800000 in
lemma hostEdge (hk : 0 < k) (hn : 0 < n) (L : Finset (Fin n))
    (hsize : n ≤ 2 * L.card) (hl : ∀ x, x ∈ L ↔ k ≤ G.degree x) :
    (∃ u ∈ L, ∃ v ∈ L, G.Adj u v ∧ k ≤ 4 * into G L u ∧ k ≤ 2 * into G L v) ∨
    (∃ (R : Finset (Fin n)), L ⊆ R ∧ (∀ x ∈ R, x ∉ L → k ≤ 2 * into G L x) ∧
      ∃ u ∈ L, ∃ v ∈ R, v ∉ L ∧ G.Adj u v ∧ k ≤ 2 * into G R u) := by
  classical
  by_contra h
  obtain ⟨h₁, h₂⟩ := not_or.mp h
  let S := univ.filter fun x : Fin n => x ∉ L
  let P := fun x => k ≤ 2 * into G L x
  let B := L.filter P
  let C := S.filter P
  let D := S.filter fun x => ¬ P x
  let R := L ∪ C
  have rprop : ∀ x ∈ R, x ∉ L → k ≤ 2 * into G L x := by
    intro x hx hx'
    exact (mem_filter.mp ((mem_union.mp hx).resolve_left hx')).2
  have split (x : Fin n) : into G L x + into G C x + into G D x = G.degree x := by
    rw [add_assoc, show into G C x + into G D x = into G S x from splitDegree G S P x]
    have e := splitDegree G univ (fun y => y ∈ L) x
    rw [show univ.filter (fun y => y ∈ L) = L by ext; simp, into_univ] at e
    exact e
  have plus (x : Fin n) : into G R x = into G L x + into G C x := by
    have hd : Disjoint L C := disjoint_left.mpr fun y hy hc =>
      (mem_filter.mp (mem_filter.mp hc).1).2 hy
    unfold into R
    rw [filter_union, card_union_of_disjoint (hd.mono (filter_subset ..) (filter_subset ..))]
  have bounds (x : Fin n) (hx : x ∈ L) :
      (0 < into G B x → 4 * into G L x < k) ∧
      (0 < into G C x → 2 * (into G L x + into G C x) < k) := by
    constructor
    · intro hp
      obtain ⟨y, hy, xy⟩ := into_pos G hp
      obtain ⟨yl, yp⟩ := mem_filter.mp hy
      exact lt_of_not_ge fun he => h₁ ⟨x, hx, y, yl, xy, he, yp⟩
    · intro hp
      obtain ⟨y, hy, xy⟩ := into_pos G hp
      rw [← plus]
      exact lt_of_not_ge fun he => h₂ ⟨R, subset_union_left, rprop, x, hx, y,
        mem_union_right _ hy, (mem_filter.mp (mem_filter.mp hy).1).2, xy, he⟩
  -- A vertex outside B sends strictly more than k plus its B-degree
  -- to the small class, counting edges to D twice and edges to C once.
  have localBound (x : Fin n) (hx : x ∈ L) :
      k + into G B x ≤ 2 * into G D x + into G C x + (if P x then into G L x else 0) ∧
      (¬ P x → k + into G B x < 2 * into G D x + into G C x) := by
    have hd := (hl x).mp hx
    have hs := split x
    obtain ⟨hb, hc⟩ := bounds x hx
    have hm : into G B x ≤ into G L x := into_mono G (filter_subset ..) x
    by_cases hp : P x
    · rw [if_pos hp]
      refine ⟨?_, fun hnp => False.elim (hnp hp)⟩
      unfold P at hp
      omega
    · rw [if_neg hp]
      unfold P at hp
      constructor <;> omega
  have witness : ∃ x ∈ L, ¬ P x := by
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < L.card by omega)
    by_cases hp : P x
    · have he : 0 < into G L x := by unfold P at hp; omega
      obtain ⟨y, hy, xy⟩ := into_pos G he
      refine ⟨y, hy, fun hyp => h₁ ⟨y, hy, x, hx, xy.symm, ?_, hp⟩⟩
      unfold P at hyp
      omega
    · exact ⟨x, hx, hp⟩
  have strict :
      ∑ x ∈ L, (k + into G B x) <
      ∑ x ∈ L, (2 * into G D x + into G C x + if P x then into G L x else 0) := by
    refine sum_lt_sum (fun x hx => (localBound x hx).1) ?_
    obtain ⟨x, hx, hp⟩ := witness
    exact ⟨x, hx, by rw [if_neg hp, add_zero]; exact (localBound x hx).2 hp⟩
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib,
    ← mul_sum, ← sum_filter, transpose G L B, transpose G L D, transpose G L C] at strict
  change L.card * k + ∑ x ∈ B, into G L x <
    2 * (∑ x ∈ D, into G L x) + (∑ x ∈ C, into G L x) + ∑ x ∈ B, into G L x at strict
  have dBound : 2 * (∑ x ∈ D, into G L x) ≤ D.card * k := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => le_of_not_ge (show ¬ k ≤ 2 * into G L x from (mem_filter.mp hx).2)
  have cBound : (∑ x ∈ C, into G L x) ≤ C.card * k := by
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun x hx => ?_
    have low : ¬ k ≤ G.degree x := mt (hl x).mpr (mem_filter.mp (mem_filter.mp hx).1).2
    have := split x
    omega
  have cs : C.card + D.card = S.card := card_filter_add_card_filter_not ..
  have ls : L.card + S.card = n := by
    have he : (univ.filter (fun x => x ∈ L)).card + S.card = (univ : Finset (Fin n)).card :=
      card_filter_add_card_filter_not ..
    rw [show univ.filter (fun x => x ∈ L) = L by ext; simp, card_univ, Fintype.card_fin] at he
    exact he
  have total := Nat.mul_le_mul_right k (show C.card + D.card ≤ L.card by omega)
  rw [add_mul] at total
  omega

end Host

section Tree

variable {α : Type} {T : SimpleGraph α}

lemma descend (ht : T.IsTree) {x a : α} (h : 0 < T.dist x a) :
    ∃ y, T.Adj x y ∧ T.dist x a = T.dist y a + 1 := by
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist x a
  cases p with
  | nil => simp at h
  | @cons _ y _ e q =>
    have le := dist_le q
    have tr := ht.connected.dist_triangle (u := x) (v := y) (w := a)
    rw [dist_eq_one_iff_adj.mpr e] at tr
    rw [Walk.length_cons] at hp
    exact ⟨y, e, by omega⟩

lemma uniqueStep (ht : T.IsTree) {a x y z : α} (e : T.Adj x y) (f : T.Adj x z)
    (hy : T.dist x a = T.dist y a + 1) (hz : T.dist x a = T.dist z a + 1) : y = z := by
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist y a
  obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist z a
  have h₁ := (p.cons e).isPath_of_length_eq_dist (by rw [Walk.length_cons, hp, hy])
  have h₂ := (q.cons f).isPath_of_length_eq_dist (by rw [Walk.length_cons, hq, hz])
  have eq := (ht.existsUnique_path x a).unique h₁ h₂
  simpa only [Walk.snd_cons] using congrArg Walk.snd eq

lemma step (ht : T.IsTree) (r : α) {x y : α} (h : T.Adj x y) :
    T.dist x r = T.dist y r + 1 ∨ T.dist y r = T.dist x r + 1 := by
  rw [dist_comm (u := x), dist_comm (u := y) (v := r)]
  exact ht.dist_eq_dist_add_one_of_adj r h

/-- Opposite sides of an edge. The path to y must move away from x at each step. -/
lemma across (ht : T.IsTree) {a b x y : α} (ab : T.Adj a b)
    (hx : T.dist b x = T.dist a x + 1) (hy : T.dist a y = T.dist b y + 1) :
    T.dist y x = T.dist a x + T.dist a y := by
  by_cases h : T.dist b y = 0
  · have e := ht.connected.dist_eq_zero_iff.mp h
    subst y
    omega
  obtain ⟨c, bc, hc⟩ := descend ht (Nat.pos_of_ne_zero h)
  have cx : T.dist c x = T.dist b x + 1 := by
    refine (step ht x bc).resolve_left fun bad => ?_
    have eq := uniqueStep ht ab.symm bc hx bad
    subst c
    omega
  have ih := across ht bc cx hc
  omega
termination_by T.dist a y
decreasing_by omega

lemma central [Fintype α] [Nontrivial α] (ht : T.IsTree) (bound : ∀ x y : α, T.dist x y ≤ 5) :
    ∃ a b, T.Adj a b ∧ ∀ x, T.dist x a ≤ 2 ∨ T.dist x b ≤ 2 := by
  classical
  have ex : ∃ r : ℕ, ∃ a, ∀ x, T.dist a x ≤ r :=
    ⟨5, Classical.arbitrary α, fun _ => bound _ _⟩
  let r := Nat.find ex
  obtain ⟨a, ha⟩ := Nat.find_spec ex
  change ∀ x, T.dist a x ≤ r at ha
  have minimal (c : α) (d : ℕ) (h : ∀ x, T.dist c x ≤ d) : r ≤ d :=
    Nat.find_min' ex ⟨c, h⟩
  obtain ⟨z, hz⟩ := exists_ne a
  have rp : 0 < r := (ht.connected.pos_dist_of_ne hz.symm).trans_le (ha z)
  have far : ∃ y, T.dist a y = r := by
    by_contra! h
    have hh := minimal a (r - 1) fun x => by have := h x; have := ha x; omega
    omega
  obtain ⟨y, hy⟩ := far
  obtain ⟨b, ab, by'⟩ := descend ht (show 0 < T.dist a y by omega)
  have side (x : α) (hx : T.dist b x = T.dist a x + 1) : T.dist a x + r ≤ 5 := by
    have := across ht ab hx by'
    have := bound y x
    omega
  have small : r ≤ 3 := by
    by_contra! bad
    have hh := minimal b (r - 1) fun x => by
      have := ha x
      rcases step ht x ab with h | h
      · omega
      · have := side x h
        omega
    omega
  refine ⟨a, b, ab, fun x => ?_⟩
  rw [dist_comm (u := x), dist_comm (u := x) (v := b)]
  have := ha x
  rcases step ht x ab with h | h
  · omega
  · have := side x h
    omega

/- Orient every noncentral edge towards the central pair. Both distances
decrease along such an edge, so exchanging the two roots keeps the same map. -/
structure Axis (T : SimpleGraph α) where
  a : α
  b : α
  p : α → α
  ab : T.Adj a b
  pa : p a = b
  pb : p b = a
  radius : ∀ x, T.dist x a ≤ 2 ∨ T.dist x b ≤ 2
  down : ∀ x, x ≠ a → x ≠ b →
    T.Adj x (p x) ∧ T.dist x a = T.dist (p x) a + 1 ∧ T.dist x b = T.dist (p x) b + 1

lemma makeAxis (ht : T.IsTree) {a b : α} (ab : T.Adj a b)
    (rad : ∀ x, T.dist x a ≤ 2 ∨ T.dist x b ≤ 2) : Nonempty (Axis T) := by
  classical
  have toward {u v x : α} (uv : T.Adj u v) (xu : x ≠ u)
      (h : T.dist x v = T.dist x u + 1) :
      ∃ y, T.Adj x y ∧ T.dist x u = T.dist y u + 1 ∧ T.dist x v = T.dist y v + 1 := by
    obtain ⟨y, xy, hy⟩ := descend ht (ht.connected.pos_dist_of_ne xu)
    have := ht.dist_eq_dist_add_one_of_adj y uv
    have := step ht v xy
    exact ⟨y, xy, hy, by omega⟩
  have ex (x : α) : ∃ y, (x = a → y = b) ∧ (x = b → y = a) ∧
      (x ≠ a → x ≠ b → T.Adj x y ∧ T.dist x a = T.dist y a + 1 ∧
        T.dist x b = T.dist y b + 1) := by
    by_cases ha : x = a
    · subst x
      exact ⟨b, by simp [ab.ne]⟩
    by_cases hb : x = b
    · subst x
      exact ⟨a, by simp [ha]⟩
    rcases ht.dist_eq_dist_add_one_of_adj x ab with h | h
    · obtain ⟨y, e, h₁, h₂⟩ := toward ab.symm hb h
      exact ⟨y, by simp [ha, hb, e, h₁, h₂]⟩
    · obtain ⟨y, e, h₁, h₂⟩ := toward ab ha h
      exact ⟨y, by simp [ha, hb, e, h₁, h₂]⟩
  choose p hp using ex
  exact ⟨a, b, p, ab, (hp a).1 rfl, (hp b).2.1 rfl, rad, fun x => (hp x).2.2⟩

namespace Axis

variable (F : Axis T)

def flip : Axis T where
  a := F.b
  b := F.a
  p := F.p
  ab := F.ab.symm
  pa := F.pb
  pb := F.pa
  radius x := (F.radius x).symm
  down x hx hy := ⟨(F.down x hy hx).1, (F.down x hy hx).2.symm⟩

lemma edge (ht : T.IsTree) {x y : α} (xy : T.Adj x y) : F.p x = y ∨ F.p y = x := by
  have toward (z : α) (hz : z ≠ F.a) :
      T.Adj z (F.p z) ∧ T.dist z F.a = T.dist (F.p z) F.a + 1 := by
    by_cases hb : z = F.b
    · rw [hb, F.pb, dist_self, dist_eq_one_iff_adj.mpr F.ab.symm]
      exact ⟨F.ab.symm, rfl⟩
    exact ⟨(F.down z hz hb).1, (F.down z hz hb).2.1⟩
  rcases step ht F.a xy with h | h
  · obtain ⟨e, he⟩ := toward x (fun hx => by rw [hx, dist_self] at h; omega)
    exact .inl (uniqueStep ht e xy he h)
  · obtain ⟨e, he⟩ := toward y (fun hy => by rw [hy, dist_self] at h; omega)
    exact .inr (uniqueStep ht e xy.symm he h)

variable [Fintype α]

noncomputable def layer (i : ℕ) : Finset α := univ.filter fun x => T.dist x F.a = i ∧ T.dist x F.b = i + 1

lemma mem {i : ℕ} {x : α} : x ∈ F.layer i ↔ T.dist x F.a = i ∧ T.dist x F.b = i + 1 := by
  simp [layer]

lemma outside {i : ℕ} {x : α} (hi : 0 < i) (hx : x ∈ F.layer i) : x ≠ F.a ∧ x ≠ F.b := by
  obtain ⟨ha, hb⟩ := F.mem.mp hx
  constructor
  · intro h
    rw [h, dist_self] at ha
    omega
  · intro h
    rw [h, dist_self] at hb
    omega

lemma separate {i j : ℕ} {x : α} (hx : x ∈ F.layer i) (hy : x ∈ F.flip.layer j) : False := by
  obtain ⟨ha, hb⟩ := F.mem.mp hx
  obtain ⟨hc, hd⟩ := F.flip.mem.mp hy
  simp only [flip] at hc hd
  omega

lemma different {x : α} (hx : x ∈ F.layer 1) (hy : x ∈ F.layer 2) : False :=
  absurd ((F.mem.mp hx).1.symm.trans (F.mem.mp hy).1) (by decide)

lemma parent₁ (ht : T.IsTree) {x : α} (hx : x ∈ F.layer 1) : F.p x = F.a := by
  obtain ⟨ha, hb⟩ := F.outside (by decide) hx
  have h := (F.down x ha hb).2.1
  have := (F.mem.mp hx).1
  exact ht.connected.dist_eq_zero_iff.mp (by omega)

lemma parent₂ {x : α} (hx : x ∈ F.layer 2) : F.p x ∈ F.layer 1 := by
  obtain ⟨ha, hb⟩ := F.outside (by decide) hx
  obtain ⟨_, h₁, h₂⟩ := F.down x ha hb
  obtain ⟨h₃, h₄⟩ := F.mem.mp hx
  exact F.mem.mpr ⟨by omega, by omega⟩

variable [DecidableEq α]

noncomputable def hubs : Finset α := (F.layer 2).image F.p

lemma inner : F.hubs ⊆ F.layer 1 := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  exact F.parent₂ hy

lemma hub_le : F.hubs.card ≤ (F.layer 2).card := card_image_le

omit [DecidableEq α] in
lemma locate (ht : T.IsTree) (x : α) (ha : x ≠ F.a) (hb : x ≠ F.b) :
    x ∈ F.layer 1 ∨ x ∈ F.layer 2 ∨ x ∈ F.flip.layer 1 ∨ x ∈ F.flip.layer 2 := by
  have := ht.connected.pos_dist_of_ne ha
  have := ht.connected.pos_dist_of_ne hb
  have := ht.dist_eq_dist_add_one_of_adj x F.ab
  have := F.radius x
  simp only [mem, flip]
  omega

lemma budget {k : ℕ} (hcard : Fintype.card α = k + 1) :
    (F.layer 1).card + (F.layer 2).card + ((F.flip.layer 1).card + (F.flip.layer 2).card) < k := by
  let side (E : Axis T) := E.layer 1 ∪ E.layer 2
  have size (E : Axis T) : (E.layer 1).card + (E.layer 2).card = (side E).card :=
    (card_union_of_disjoint (disjoint_left.mpr fun _ => E.different)).symm
  have sep : Disjoint (side F) (side F.flip) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_union.mp hx with h | h <;> rcases mem_union.mp hy with g | g <;>
      exact F.separate h g
  have out (E : Axis T) (x : α) (hx : x ∈ side E) : x ≠ E.a ∧ x ≠ E.b := by
    rcases mem_union.mp hx with h | h <;> exact E.outside (by decide) h
  have sub : side F ∪ side F.flip ⊆ univ \ {F.a, F.b} := by
    intro x hx
    simp only [mem_sdiff, mem_univ, mem_insert, mem_singleton, not_or, true_and]
    rcases mem_union.mp hx with h | h
    · exact out F x h
    · exact (out F.flip x h).symm
  have le := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _), card_pair F.ab.ne, card_univ, hcard] at le
  rw [size, size, ← card_union_of_disjoint sep]
  have lower : 2 ≤ k + 1 := by
    have h := card_le_univ ({F.a, F.b} : Finset α)
    rwa [card_pair F.ab.ne, hcard] at h
  omega

end Axis

end Tree

section Placement

variable {α : Type} [DecidableEq α] {n k : ℕ} {G : SimpleGraph (Fin n)}
  [DecidableRel G.Adj] {p : α → α} {s : Finset α} {f : α → Fin n}

/-- The occupied domain is closed under taking parents. -/
structure Placed (G : SimpleGraph (Fin n)) (p : α → α) (s : Finset α) (f : α → Fin n) : Prop where
  inj : Set.InjOn f ↑s
  closed : ∀ x ∈ s, p x ∈ s
  link : ∀ x ∈ s, G.Adj (f (p x)) (f x)

omit [DecidableEq α] in
/-- Count the occupied vertices in the allowed set. If the parent is
counted too, it cannot block a neighbor of itself. -/
lemma room (R : Finset (Fin n)) (y : Fin n) (hy : y ∈ s.image f) (q : ℕ)
    (h : (s.image f ∩ R).card + q ≤ into G R y + if y ∈ R then 1 else 0) :
    q ≤ (R.filter (G.Adj y) \ s.image f).card := by
  rw [card_sdiff]
  unfold into at h
  have sub : s.image f ∩ R.filter (G.Adj y) ⊆ (s.image f ∩ R).erase y := by
    intro z hz
    obtain ⟨hz', hz''⟩ := mem_inter.mp hz
    obtain ⟨zr, yz⟩ := mem_filter.mp hz''
    exact mem_erase.mpr ⟨yz.ne.symm, mem_inter.mpr ⟨hz', zr⟩⟩
  have le := card_le_card sub
  by_cases hr : y ∈ R
  · rw [if_pos hr] at h
    have hm := mem_inter.mpr ⟨hy, hr⟩
    have := card_pos.mpr ⟨y, hm⟩
    rw [card_erase_of_mem hm] at le
    omega
  · rw [if_neg hr] at h
    have := card_le_card (erase_subset y (s.image f ∩ R))
    omega

/-- Give each new vertex a distinct unused neighbor of its parent. -/
lemma Placed.extend (hf : Placed G p s f) (t : Finset α) (R : Finset (Fin n))
    (out : ∀ x ∈ t, x ∉ s) (par : ∀ x ∈ t, p x ∈ s)
    (space : ∀ x ∈ t, t.card ≤ (R.filter (G.Adj (f (p x))) \ s.image f).card) :
    ∃ g, Placed G p (s ∪ t) g ∧ (∀ x ∈ s, g x = f x) ∧ ∀ x ∈ t, g x ∈ R := by
  induction t using Finset.induction_on with
  | empty => exact ⟨f, by simpa, fun _ _ => rfl, by simp⟩
  | @insert x t hx ih =>
    have xt := mem_insert_self x t
    have xs := out x xt
    have xp := par x xt
    have sub : t ⊆ insert x t := subset_insert ..
    obtain ⟨g, hg, old, new⟩ := ih (fun z hz => out z (sub hz)) (fun z hz => par z (sub hz))
      (fun z hz => (card_le_card sub).trans (space z (sub hz)))
    have lt : (t.image g).card < (R.filter (G.Adj (f (p x))) \ s.image f).card := by
      have le := space x xt
      rw [card_insert_of_notMem hx] at le
      exact lt_of_le_of_lt card_image_le (by omega)
    obtain ⟨y, hy, fresh⟩ := exists_mem_notMem_of_card_lt_card lt
    obtain ⟨yr, ys⟩ := mem_sdiff.mp hy
    obtain ⟨yr', adj⟩ := mem_filter.mp yr
    let j := fun z => if z = x then y else g z
    have jx : j x = y := if_pos rfl
    have other (z) (hz : z ∈ s ∪ t) : j z = g z := by
      refine if_neg fun e => ?_
      subst z
      exact (mem_union.mp hz).elim xs hx
    rw [union_insert]
    refine ⟨j, ⟨?_, ?_, ?_⟩, fun z hz => (other z (mem_union_left _ hz)).trans (old z hz), ?_⟩
    · rw [coe_insert, Set.injOn_insert (show x ∉ (↑(s ∪ t) : Set α) by simp [xs, hx])]
      constructor
      · intro z hz w hw eq
        apply hg.inj hz hw
        rwa [other z hz, other w hw] at eq
      · rintro ⟨z, hz, eq⟩
        rw [other z hz, jx] at eq
        rcases mem_union.mp hz with h | h
        · exact ys (mem_image.mpr ⟨z, h, (old z h).symm.trans eq⟩)
        · exact fresh (mem_image.mpr ⟨z, h, eq⟩)
    · intro z hz
      apply mem_insert_of_mem
      rcases mem_insert.mp hz with rfl | h
      · exact mem_union_left _ xp
      · exact hg.closed z h
    · intro z hz
      rcases mem_insert.mp hz with rfl | h
      · rw [jx, other _ (mem_union_left _ xp), old _ xp]
        exact adj
      · rw [other _ (hg.closed z h), other z h]
        exact hg.link z h
    · intro z hz
      rcases mem_insert.mp hz with rfl | h
      · rwa [jx]
      · rw [other z (mem_union_right _ h)]
        exact new z h

variable [Fintype α] {T : SimpleGraph α} {F : Axis T}

lemma complete (ht : T.IsTree) (hc : Fintype.card α = k + 1)
    {L : Finset (Fin n)} (large : ∀ y ∈ L, k ≤ G.degree y)
    (hf : Placed G F.p s f) (ha : F.a ∈ s) (hb : F.b ∈ s)
    (left : ∀ x ∈ F.layer 1, x ∉ s → f F.a ∈ L)
    (right : ∀ x ∈ F.flip.layer 1, x ∉ s → f F.b ∈ L)
    (left₂ : ∀ x ∈ F.layer 2, x ∉ s → F.p x ∈ s ∧ f (F.p x) ∈ L)
    (right₂ : ∀ x ∈ F.flip.layer 2, x ∉ s → F.p x ∈ s ∧ f (F.p x) ∈ L) :
    Nonempty (T.Copy G) := by
  let t := univ \ s
  have ready (x) (hx : x ∈ t) : F.p x ∈ s ∧ f (F.p x) ∈ L := by
    have h := (mem_sdiff.mp hx).2
    rcases F.locate ht x (fun e => h (e.symm ▸ ha)) (fun e => h (e.symm ▸ hb)) with
      h₁ | h₂ | h₃ | h₄
    · rw [F.parent₁ ht h₁]
      exact ⟨ha, left x h₁ h⟩
    · exact left₂ x h₂ h
    · rw [show F.p x = F.b from F.flip.parent₁ ht h₃]
      exact ⟨hb, right x h₃ h⟩
    · exact right₂ x h₄ h
  have supply (x) (hx : x ∈ t) :
      t.card ≤ (univ.filter (G.Adj (f (F.p x))) \ s.image f).card := by
    obtain ⟨hp, hl⟩ := ready x hx
    apply room _ _ (mem_image_of_mem f hp)
    rw [inter_univ, into_univ, if_pos (mem_univ _)]
    have hh : t.card + s.card = k + 1 := by
      rw [show t = univ \ s from rfl, card_sdiff_add_card_eq_card (subset_univ s), card_univ, hc]
    have le : (s.image f).card ≤ s.card := card_image_le
    have := large _ hl
    omega
  obtain ⟨g, hg, _, _⟩ := hf.extend t univ (fun _ h => (mem_sdiff.mp h).2)
    (fun x h => (ready x h).1) supply
  rw [show s ∪ t = univ from union_sdiff_of_subset (subset_univ s)] at hg
  refine ⟨⟨⟨g, ?_⟩, fun x y h => hg.inj (mem_univ x) (mem_univ y) h⟩⟩
  intro x y xy
  rcases F.edge ht xy with h | h
  · simpa only [h] using (hg.link x (mem_univ x)).symm
  · simpa only [h] using hg.link y (mem_univ y)

end Placement

section Embeddings

variable {α : Type} [Fintype α] [DecidableEq α] {T : SimpleGraph α}
  {n k : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
  {L R : Finset (Fin n)} {u v : Fin n}

namespace Axis

variable (F : Axis T)

noncomputable def core : Finset α := {F.a, F.b} ∪ F.hubs

lemma a_core : F.a ∈ F.core := by simp [core]

lemma b_core : F.b ∈ F.core := by simp [core]

lemma hub_core : F.hubs ⊆ F.core := subset_union_right

lemma opposite {x : α} (hx : x ∈ F.flip.layer 1) : x ∉ F.core := by
  obtain ⟨hb, ha⟩ := F.flip.outside (by decide) hx
  intro h
  rcases mem_union.mp h with h | h
  · exact (mem_insert.mp h).elim ha fun e => hb (mem_singleton.mp e)
  · exact F.separate (F.inner h) hx

lemma outer {x : α} (hx : x ∈ F.layer 2) : x ∉ F.core := by
  obtain ⟨ha, hb⟩ := F.outside (by decide) hx
  intro h
  rcases mem_union.mp h with h | h
  · exact (mem_insert.mp h).elim ha fun e => hb (mem_singleton.mp e)
  · exact F.different (F.inner h) hx

/-- Place the two roots and the hubs on the first side. -/
lemma start (ht : T.IsTree) (uv : G.Adj u v) (hu : u ∈ R)
    (enough : F.hubs.card < into G R u) :
    ∃ f, Placed G F.p F.core f ∧ f F.a = u ∧ f F.b = v ∧ ∀ x ∈ F.hubs, f x ∈ R := by
  let s : Finset α := {F.a, F.b}
  let j := fun x => if x = F.a then u else v
  have ja : j F.a = u := if_pos rfl
  have jb : j F.b = v := if_neg F.ab.ne.symm
  have hj : Placed G F.p s j := by
    constructor
    · intro x hx y hy eq
      change x ∈ s at hx
      change y ∈ s at hy
      simp only [s, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · rw [ja, jb] at eq
        exact (uv.ne eq).elim
      · rw [jb, ja] at eq
        exact (uv.ne.symm eq).elim
      · rfl
    · intro x hx
      simp only [s, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [s, F.pa, F.pb]
    · intro x hx
      simp only [s, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · rw [F.pa, ja, jb]
        exact uv.symm
      · rw [F.pb, ja, jb]
        exact uv
  have ha : F.a ∈ s := by simp [s]
  have hb : F.b ∈ s := by simp [s]
  have out (x) (hx : x ∈ F.hubs) : x ∉ s := by
    obtain ⟨h₁, h₂⟩ := F.outside (by decide) (F.inner hx)
    simp [s, h₁, h₂]
  have par (x) (hx : x ∈ F.hubs) : F.p x ∈ s := by rwa [F.parent₁ ht (F.inner hx)]
  have supply (x) (hx : x ∈ F.hubs) :
      F.hubs.card ≤ (R.filter (G.Adj (j (F.p x))) \ s.image j).card := by
    apply room _ _ (mem_image_of_mem j (par x hx))
    rw [F.parent₁ ht (F.inner hx), ja, if_pos hu]
    have le : (s.image j ∩ R).card ≤ 2 :=
      (card_le_card inter_subset_left).trans (card_image_le.trans (card_pair F.ab.ne).le)
    omega
  obtain ⟨f, hf, old, new⟩ := hj.extend F.hubs R out par supply
  exact ⟨f, hf, (old _ ha).trans ja, (old _ hb).trans jb, new⟩

/-- Large endpoints. Orient the smaller hub set towards u. -/
lemma both (ht : T.IsTree) (hc : Fintype.card α = k + 1) (large : ∀ y ∈ L, k ≤ G.degree y)
    (uv : G.Adj u v) (hu : u ∈ L) (hv : v ∈ L)
    (one : F.hubs.card < into G L u)
    (two : F.hubs.card + F.flip.hubs.card < into G L v) : Nonempty (T.Copy G) := by
  obtain ⟨f, hf, fa, fb, fh⟩ := F.start ht uv hu one
  have par (x) (hx : x ∈ F.flip.hubs) : F.p x = F.b := F.flip.parent₁ ht (F.flip.inner hx)
  have supply (x) (hx : x ∈ F.flip.hubs) :
      F.flip.hubs.card ≤ (L.filter (G.Adj (f (F.p x))) \ F.core.image f).card := by
    rw [par x hx]
    apply room _ _ (mem_image_of_mem f F.b_core)
    rw [fb, if_pos hv]
    have sz : F.core.card ≤ 2 + F.hubs.card := by
      unfold core
      exact (card_union_le ..).trans (by rw [card_pair F.ab.ne])
    have le : (F.core.image f ∩ L).card ≤ 2 + F.hubs.card :=
      (card_le_card inter_subset_left).trans (card_image_le.trans sz)
    omega
  obtain ⟨g, hg, old, new⟩ := hf.extend F.flip.hubs L
    (fun _ h => F.opposite (F.flip.inner h))
    (fun x h => by rw [par x h]; exact F.b_core) supply
  refine complete (F := F) ht hc large hg (mem_union_left _ F.a_core)
    (mem_union_left _ F.b_core) ?_ ?_ ?_ ?_
  · intro x _ _
    rwa [old _ F.a_core, fa]
  · intro x _ _
    rwa [old _ F.b_core, fb]
  · intro x hx _
    have h : F.p x ∈ F.hubs := mem_image_of_mem F.p hx
    exact ⟨mem_union_left _ (F.hub_core h), by rw [old _ (F.hub_core h)]; exact fh _ h⟩
  · intro x hx _
    have h : F.p x ∈ F.flip.hubs := mem_image_of_mem F.p hx
    exact ⟨mem_union_right _ h, new _ h⟩

/- Mixed endpoints. Charge each first-side hub placed in L to one of
its children. The remaining children whose parents are outside L are
placed at once, together with the whole first layer on the other side. -/
set_option maxHeartbeats 600000 in
lemma mixed (ht : T.IsTree) (hc : Fintype.card α = k + 1) (large : ∀ y ∈ L, k ≤ G.degree y)
    (uv : G.Adj u v) (hu : u ∈ L) (hv : v ∈ R) (small : v ∉ L)
    (sub : L ⊆ R) (rich : ∀ y ∈ R, y ∉ L → k ≤ 2 * into G L y)
    (many : k ≤ 2 * into G R u)
    (budget : 2 * ((F.layer 2).card + (F.flip.layer 1).card) < k) :
    Nonempty (T.Copy G) := by
  have := F.hub_le
  obtain ⟨f, hf, fa, fb, fh⟩ := F.start ht uv (sub hu) (by omega)
  let P := fun x => f (F.p x) ∈ L
  let W := (F.layer 2).filter P
  let Z := (F.layer 2).filter fun x => ¬ P x
  let t := F.flip.layer 1 ∪ Z
  have charge : (F.core.image f ∩ L).card ≤ 1 + W.card := by
    have inc : F.core.image f ∩ L ⊆ insert u (W.image (fun x => f (F.p x))) := by
      intro y hy
      obtain ⟨hy, yl⟩ := mem_inter.mp hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      rcases mem_union.mp hx with h | h
      · simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · exact mem_insert.mpr (.inl fa)
        · exact False.elim (small (fb ▸ yl))
      · obtain ⟨z, hz, rfl⟩ := mem_image.mp h
        exact mem_insert_of_mem (mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, yl⟩, rfl⟩)
    have le := (card_le_card inc).trans (card_insert_le ..)
    have hle : (W.image (fun x => f (F.p x))).card ≤ W.card := card_image_le
    omega
  have out (x) (hx : x ∈ t) : x ∉ F.core := by
    rcases mem_union.mp hx with h | h
    · exact F.opposite h
    · exact F.outer (mem_filter.mp h).1
  have par (x) (hx : x ∈ t) : F.p x ∈ F.core ∧ f (F.p x) ∈ R ∧ f (F.p x) ∉ L := by
    rcases mem_union.mp hx with h | h
    · rw [show F.p x = F.b from F.flip.parent₁ ht h, fb]
      exact ⟨F.b_core, hv, small⟩
    · obtain ⟨hx', bad⟩ := mem_filter.mp h
      have hh : F.p x ∈ F.hubs := mem_image_of_mem F.p hx'
      exact ⟨F.hub_core hh, fh _ hh, bad⟩
  have supply (x) (hx : x ∈ t) :
      t.card ≤ (L.filter (G.Adj (f (F.p x))) \ F.core.image f).card := by
    obtain ⟨hp, hr, hl⟩ := par x hx
    apply room _ _ (mem_image_of_mem f hp)
    rw [if_neg hl]
    have hdeg := rich _ hr hl
    have split : W.card + Z.card = (F.layer 2).card := card_filter_add_card_filter_not ..
    have ts : t.card ≤ (F.flip.layer 1).card + Z.card := card_union_le ..
    omega
  obtain ⟨g, hg, old, new⟩ := hf.extend t L out (fun x h => (par x h).1) supply
  refine complete (F := F) ht hc large hg (mem_union_left _ F.a_core)
    (mem_union_left _ F.b_core) ?_ ?_ ?_ ?_
  · intro x _ _
    rwa [old _ F.a_core, fa]
  · intro x hx h
    exact False.elim (h (mem_union_right _ (mem_union_left _ hx)))
  · intro x hx h
    have hp := F.hub_core (show F.p x ∈ F.hubs from mem_image_of_mem F.p hx)
    refine ⟨mem_union_left _ hp, ?_⟩
    rw [old _ hp]
    by_contra bad
    have hz : x ∈ Z := mem_filter.mpr ⟨hx, bad⟩
    exact h (mem_union_right _ (mem_union_right _ hz))
  · intro x hx _
    have hp : F.p x ∈ t := mem_union_left _ (F.flip.parent₂ hx)
    exact ⟨mem_union_right _ hp, new _ hp⟩

include F in
lemma embed (ht : T.IsTree) (hc : Fintype.card α = k + 1)
    (hk : 0 < k) (hn : 0 < n) (hsize : n ≤ 2 * L.card)
    (hl : ∀ x, x ∈ L ↔ k ≤ G.degree x) : Nonempty (T.Copy G) := by
  have large : ∀ y ∈ L, k ≤ G.degree y := fun y h => (hl y).mp h
  have budget := F.budget hc
  rcases hostEdge G hk hn L hsize hl with
    ⟨u, hu, v, hv, uv, h₁, h₂⟩ | ⟨R, sub, rich, u, hu, v, hv, small, uv, many⟩
  · have := card_le_card F.inner
    have := card_le_card F.flip.inner
    have := F.hub_le
    have := F.flip.hub_le
    by_cases low : F.hubs.card ≤ F.flip.hubs.card
    · exact F.both ht hc large uv hu hv (by omega) (by omega)
    · exact F.flip.both ht hc large uv hu hv (by omega)
        (show F.flip.hubs.card + F.hubs.card < into G L v by omega)
  · by_cases low : 2 * ((F.layer 2).card + (F.flip.layer 1).card) < k
    · exact F.mixed ht hc large uv hu hv small sub rich many low
    · exact F.flip.mixed ht hc large uv hu hv small sub rich many
        (show 2 * ((F.flip.layer 2).card + (F.layer 1).card) < k by omega)

end Axis

end Embeddings

end DiameterFive

theorem OMA.solution : OMA.R_erdos_580_R1.H1 := by
  classical
  intro n G hG m hm T hT hdiam
  rcases m with _ | m'
  · exact Fin.elim0 hT.connected.nonempty.some
  · rcases m' with _ | k'
    · have hn : 0 < n := by
        have h1 : (1 : ℚ) ≤ (n : ℚ) / 2 := by simpa using hm
        have h2 : (2 : ℚ) ≤ (n : ℚ) := by linarith
        have h3 : 2 ≤ n := by exact_mod_cast h2
        omega
      refine ⟨⟨⟨fun _ => ⟨0, hn⟩, ?_⟩, ?_⟩⟩
      · intro u v huv
        exact absurd (Fin.ext (by omega) : u = v) (T.ne_of_adj huv)
      · intro u v _
        exact Fin.ext (by omega)
    · set k : ℕ := k' + 1
      have hk : 0 < k := Nat.succ_pos k'
      have h2m : 2 * (k + 1) ≤ n := by
        have hq : ((2 * (k + 1) : ℕ) : ℚ) ≤ (n : ℚ) := by
          push_cast at hm ⊢
          linarith
        exact_mod_cast hq
      have hn : 0 < n := by omega
      let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n => k ≤ G.degree v
      let S : Set (Fin n) := {v : Fin n | ((n : ℚ) / 2) ≤ ((G.neighborSet v).ncard : ℚ)}
      have hsub : S ⊆ (L : Set (Fin n)) := by
        intro v hv
        simp only [Finset.mem_coe, L, Finset.mem_filter, Finset.mem_univ, true_and]
        have hnc : (G.neighborSet v).ncard = G.degree v := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset]
          congr 1
          ext w
          simp
        have hv' : ((n : ℚ) / 2) ≤ (G.degree v : ℚ) := by
          simpa [S, hnc] using hv
        have hkn : (k : ℚ) ≤ (n : ℚ) / 2 := by
          have : ((2 * k : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show 2 * k ≤ n by omega)
          push_cast at this
          linarith
        exact_mod_cast (hkn.trans hv')
      have hnum_le : OMA.S_erdos_580.numHighDegree G ≤ L.card := by
        change S.ncard ≤ L.card
        calc S.ncard ≤ (L : Set (Fin n)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = L.card := Set.ncard_coe_finset L
      have hsize : n ≤ 2 * L.card := by
        have h1 : (n : ℚ) ≤ 2 * (OMA.S_erdos_580.numHighDegree G : ℚ) := by linarith
        have h2 : n ≤ 2 * OMA.S_erdos_580.numHighDegree G := by exact_mod_cast h1
        omega
      have : Nontrivial (Fin (k + 1)) := ⟨0, ⟨1, by omega⟩, by
        intro e
        have := congrArg Fin.val e
        simp at this⟩
      obtain ⟨a, b, ab, rad⟩ := DiameterFive.central hT hdiam
      obtain ⟨F⟩ := DiameterFive.makeAxis hT ab rad
      exact F.embed hT (Fintype.card_fin _) hk hn hsize (fun x => by simp [L, k])
