import OMAReductions.R_mo_106746_R1

/-! A rotation certificate and a local obstruction to a triangular embedding.
At a vertex of the line graph of K₅, the link is a triangular prism. A
Hamiltonian cycle in that link has two edges between the two triangles. In
a triangular embedding, the twenty such corners would come in triples.
-/

namespace JohnsonFiveTwo
open OMA.S_mo_106746
open Finset Equiv Equiv.Perm

private abbrev G := johnson 5 2
private abbrev D := Fin 10 × Fin 6

private instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a.val ∩ b.val).card + 1 = 2))

private def vertexSet : Fin 10 → Finset (Fin 5) := ![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}]
private theorem vertexSet_card : ∀ u, (vertexSet u).card = 2 := by decide
private def vertex (u : Fin 10) : Vertex 5 2 := ⟨vertexSet u, vertexSet_card u⟩
private def neighbor : Fin 10 → Fin 6 → Fin 10 := ![![1, 2, 3, 4, 5, 6], ![0, 2, 3, 4, 7, 8], ![0, 1, 3, 5, 7, 9], ![0, 1, 2, 6, 8, 9], ![0, 5, 6, 1, 7, 8], ![0, 4, 6, 2, 7, 9], ![0, 4, 5, 3, 8, 9], ![1, 4, 8, 2, 5, 9], ![1, 4, 7, 3, 6, 9], ![2, 5, 7, 3, 6, 8]]
private def reverseIndex : Fin 10 → Fin 6 → Fin 6 := ![![0, 0, 0, 0, 0, 0], ![0, 1, 1, 3, 0, 0], ![1, 1, 2, 3, 3, 0], ![2, 2, 2, 3, 3, 3], ![3, 1, 1, 3, 1, 1], ![4, 1, 2, 3, 4, 1], ![5, 2, 2, 3, 4, 4], ![4, 4, 2, 4, 4, 2], ![5, 5, 2, 4, 4, 5], ![5, 5, 5, 5, 5, 5]]
private def sampleIndex : Fin 10 → Fin 6 → Fin 6 := ![![2, 0, 5, 4, 1, 3], ![1, 5, 0, 4, 2, 3], ![3, 0, 4, 2, 5, 1], ![1, 2, 4, 0, 5, 3], ![2, 0, 4, 5, 3, 1], ![1, 2, 5, 0, 3, 4], ![3, 0, 4, 5, 1, 2], ![1, 2, 4, 0, 5, 3], ![5, 0, 4, 2, 1, 3], ![2, 4, 1, 5, 3, 0]]
private def samplePrev : Fin 10 → Fin 6 → Fin 6 := ![![1, 4, 0, 5, 3, 2], ![2, 0, 4, 5, 3, 1], ![1, 5, 3, 0, 2, 4], ![3, 0, 1, 5, 2, 4], ![1, 5, 0, 4, 2, 3], ![3, 0, 1, 4, 5, 2], ![1, 4, 5, 0, 2, 3], ![3, 0, 1, 5, 2, 4], ![1, 4, 3, 5, 2, 0], ![5, 2, 0, 4, 1, 3]]
private def sampleLabel : Fin 10 → Fin 6 → Fin 18 := ![![0, 1, 2, 3, 4, 5], ![2, 0, 6, 7, 8, 9], ![0, 9, 10, 1, 6, 11], ![5, 2, 6, 12, 10, 13], ![4, 14, 3, 8, 15, 7], ![1, 4, 14, 10, 16, 17], ![3, 15, 17, 5, 14, 12], ![6, 8, 15, 11, 10, 16], ![7, 14, 10, 13, 15, 9], ![9, 16, 11, 12, 17, 13]]
private def sampleRep : Fin 18 → D := ![(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 5), (3, 3), (3, 5), (4, 1), (4, 4), (5, 4), (5, 5)]

private theorem adj_neighbor : ∀ d : D, G.Adj (vertex d.1) (vertex (neighbor d.1 d.2)) := by decide

private def dart (d : D) : G.Dart := ⟨(vertex d.1, vertex (neighbor d.1 d.2)), adj_neighbor d⟩

set_option maxHeartbeats 1600000 in
private theorem vertex_injective : ∀ u v : Fin 10, vertex u = vertex v → u = v := by decide

set_option maxHeartbeats 1600000 in
private theorem neighbor_injective : ∀ (u : Fin 10) (i j : Fin 6),
    neighbor u i = neighbor u j → i = j := by decide

private theorem dart_injective : Function.Injective dart := by
  rintro ⟨u,i⟩ ⟨v,j⟩ h
  have hu : u = v := vertex_injective _ _ (congrArg (fun d : G.Dart => d.fst) h)
  subst v
  exact Prod.ext rfl (neighbor_injective _ _ _ (vertex_injective _ _ (congrArg (fun d : G.Dart => d.snd) h)))

private theorem vertex_surjective : ∀ a : Vertex 5 2, ∃ u : Fin 10, vertex u = a := by decide

private theorem neighbor_surjective : ∀ u v : Fin 10, G.Adj (vertex u) (vertex v) →
    ∃ i : Fin 6, neighbor u i = v := by decide

private theorem dart_surjective : Function.Surjective dart := by
  intro d
  obtain ⟨u, hu⟩ := vertex_surjective d.fst
  obtain ⟨v, hv⟩ := vertex_surjective d.snd
  have ha := d.adj
  rw [← hu, ← hv] at ha
  obtain ⟨i, hi⟩ := neighbor_surjective u v ha
  refine ⟨(u,i), SimpleGraph.Dart.ext _ _ ?_⟩
  exact Prod.ext hu (by simpa only [dart, hi] using hv)

private noncomputable def dartEquiv : D ≃ G.Dart :=
  Equiv.ofBijective dart ⟨dart_injective, dart_surjective⟩

private theorem cardV : Nat.card (Vertex 5 2) = 10 := by
  rw [← Nat.card_congr (Equiv.ofBijective vertex ⟨vertex_injective, vertex_surjective⟩), Nat.card_fin]
private theorem cardD : Nat.card G.Dart = 60 := by
  rw [← Nat.card_congr dartEquiv, Nat.card_prod, Nat.card_fin, Nat.card_fin]

private def reflect (d : D) : D := (neighbor d.1 d.2, reverseIndex d.1 d.2)
private theorem reflect_invol : ∀ d : D, reflect (reflect d) = d := by decide +kernel
private def flip : Equiv.Perm D := Function.Involutive.toPerm reflect reflect_invol
private theorem dart_flip (d : D) : dart (flip d) = (dart d).symm := by
  apply SimpleGraph.Dart.ext
  exact Prod.ext rfl (congrArg (fun x : D => vertex x.1) (reflect_invol d))

private def rotate (x : D) : D := (x.1, sampleIndex x.1 x.2)
private def unrotate (x : D) : D := (x.1, samplePrev x.1 x.2)
private theorem rotate_left : ∀ x : D, unrotate (rotate x) = x := by decide +kernel
private theorem rotate_right : ∀ x : D, rotate (unrotate x) = x := by decide +kernel
private def sample : Equiv.Perm D := ⟨rotate, unrotate, rotate_left, rotate_right⟩

private def label (x : D) : Fin 18 := sampleLabel x.1 x.2

private theorem label_face : ∀ x : D, label ((sample * flip) x) = label x := by decide +kernel
private theorem label_rep : ∀ j : Fin 18, label (sampleRep j) = j := by decide
set_option maxHeartbeats 1600000 in
private theorem to_rep : ∀ x : D, ∃ n : Fin 5, ((sample * flip) ^ n.val) x = sampleRep (label x) := by
  decide

private theorem sample_star : ∀ x : D, ∃ n : Fin 6, (sample ^ n.val) (x.1, 0) = x := by decide

private theorem sample_fst : ∀ x : D, (sample x).1 = x.1 := fun _ => rfl

private theorem sameCycle_congr {α β : Type} (e : α ≃ β) (p : Equiv.Perm α) (x y : α) :
    p.SameCycle x y ↔ (e.permCongr p).SameCycle (e x) (e y) := by
  change (∃ i : ℤ, (p ^ i) x = y) ↔ _
  have he (i : ℤ) : (e.permCongr p ^ i) (e x) = e ((p ^ i) x) := by
    change (e.permCongrHom p ^ i) (e x) = _
    rw [← map_zpow]
    simp [Equiv.permCongrHom, Equiv.permCongr_apply]
  change _ ↔ ∃ i : ℤ, (e.permCongr p ^ i) (e x) = e y
  simp only [he, e.injective.eq_iff]

private theorem star_agrees (x y : D) : (dartEquiv x).fst = (dartEquiv y).fst ↔ x.1 = y.1 :=
  ⟨vertex_injective _ _, congrArg vertex⟩

private theorem reverse_conj : dartEquiv.permCongr flip = reverseDart G := by
  apply Equiv.ext
  intro d
  obtain ⟨x, rfl⟩ := dartEquiv.surjective d
  rw [Equiv.permCongr_apply, dartEquiv.symm_apply_apply]
  exact dart_flip x

private abbrev Orbit {α : Type} (p : Equiv.Perm α) := Quotient (SameCycle.setoid p)
private def orbit {α : Type} (p : Equiv.Perm α) (x : α) : Orbit p := Quotient.mk _ x

private theorem orbit_eq {α : Type} (p : Equiv.Perm α) {x y : α} :
    orbit p x = orbit p y ↔ p.SameCycle x y := Quotient.eq

private theorem orbit_step {α : Type} (p : Equiv.Perm α) (x : α) : orbit p (p x) = orbit p x :=
  (orbit_eq p).mpr ((SameCycle.refl p _).apply_left)

private theorem sample_rotation : isRotation G (dartEquiv.permCongr sample) := by
  intro d e
  obtain ⟨x,rfl⟩ := dartEquiv.surjective d
  obtain ⟨y,rfl⟩ := dartEquiv.surjective e
  rw [← sameCycle_congr, star_agrees]
  constructor
  · intro h
    obtain ⟨n, -, -, hn⟩ := h.exists_pow_eq sample
    have hl (k : ℕ) : ((sample ^ k) x).1 = x.1 := by
      induction k with
      | zero => rfl
      | succ k ih => simpa [pow_succ', mul_apply, sample_fst] using ih
    rw [← hn, hl]
  · intro h
    obtain ⟨i, hi⟩ := sample_star x
    obtain ⟨j, hj⟩ := sample_star y
    rw [← h] at hj
    exact (show sample.SameCycle (x.1, 0) x from ⟨(i.val : ℤ), by simpa using hi⟩).symm.trans
      ⟨(j.val : ℤ), by simpa using hj⟩

private theorem sample_class : ∀ x y : D, (sample * flip).SameCycle x y ↔ label x = label y := by
  intro x y
  let p := sample * flip
  constructor
  · intro h
    obtain ⟨n, -, -, hn⟩ := h.exists_pow_eq p
    have hh (k : ℕ) : label ((p ^ k) x) = label x := by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', mul_apply, label_face, ih]
    exact (hh n).symm.trans (congrArg label hn)
  · intro h
    obtain ⟨i, hi⟩ := to_rep x
    obtain ⟨j, hj⟩ := to_rep y
    rw [← h] at hj
    exact (show p.SameCycle x (sampleRep (label x)) from ⟨(i.val : ℤ), by simpa using hi⟩).trans
      (show p.SameCycle y (sampleRep (label x)) from ⟨(j.val : ℤ), by simpa using hj⟩).symm

private theorem sample_faces : faces G (dartEquiv.permCongr sample) = 18 := by
  let p := sample * flip
  have hconj : dartEquiv.permCongr p = dartEquiv.permCongr sample * reverseDart G := by
    rw [← reverse_conj]
    exact map_mul dartEquiv.permCongrHom sample flip
  let f : Orbit p → Fin 18 := Quotient.lift label (fun x y h => (sample_class x y).mp h)
  have hb : Function.Bijective f := by
    constructor
    · intro a b
      refine Quotient.inductionOn₂ a b ?_
      intro x y h
      exact (orbit_eq p).mpr ((sample_class x y).mpr h)
    · intro j
      exact ⟨orbit p (sampleRep j), label_rep j⟩
  let e : Orbit p ≃ Orbit (dartEquiv.permCongr p) := Quotient.congr dartEquiv (sameCycle_congr dartEquiv p)
  unfold faces
  rw [← hconj, ← Nat.card_congr e, Nat.card_congr (Equiv.ofBijective f hb), Nat.card_fin]

open Classical in
private noncomputable def fiber {α : Type} (p : Equiv.Perm α) (s : Finset α) (q : Orbit p) : Finset α :=
  s.filter (fun x => orbit p x = q)

private theorem mem_fiber {α : Type} {p : Equiv.Perm α} {s : Finset α} {q : Orbit p} {x : α} :
    x ∈ fiber p s q ↔ x ∈ s ∧ orbit p x = q := by
  simp [fiber]

private theorem orbit_pow {α : Type} (p : Equiv.Perm α) (a : α) (n : ℕ) : orbit p ((p ^ n) a) = orbit p a :=
  (orbit_eq p).mpr ((SameCycle.refl p _).pow_left)

private theorem orbit_surj {α : Type} (p : Equiv.Perm α) : Function.Surjective (orbit p) := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  exact ⟨x, rfl⟩

private theorem univ_sum_fiber {α : Type} [Fintype α] (p : Equiv.Perm α) [Fintype (Orbit p)] :
    (∑ q : Orbit p, (fiber p univ q).card) = Fintype.card α := by
  classical
  simpa only [fiber, card_univ] using
    (card_eq_sum_card_fiberwise (f := orbit p) (s := (univ : Finset α))
      (t := (univ : Finset (Orbit p))) (fun _ _ => mem_univ _)).symm

private theorem fiber_three {α : Type} (p : Equiv.Perm α) (s : Finset α)
    (hs : ∀ x ∈ s, p x ∈ s) (h1 : ∀ x, p x ≠ x) (h2 : ∀ x, p (p x) ≠ x)
    {x : α} (hx : x ∈ s) : 3 ≤ (fiber p s (orbit p x)).card := by
  classical
  have h21 : p (p x) ≠ p x := fun h => h1 x (p.injective h)
  have sub : ({p (p x), p x, x} : Finset α) ⊆ fiber p s (orbit p x) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact mem_fiber.mpr ⟨hs _ (hs _ hx), (orbit_step p _).trans (orbit_step p _)⟩
    · exact mem_fiber.mpr ⟨hs _ hx, orbit_step p _⟩
    · exact mem_fiber.mpr ⟨hx, rfl⟩
  have h := card_le_card sub
  simpa [h21, h2 x, h1 x, card_insert_of_notMem] using h

private theorem third_of_fiber_three {α : Type} [Fintype α] (p : Equiv.Perm α)
    (h1 : ∀ x, p x ≠ x) (h2 : ∀ x, p (p x) ≠ x) {x : α}
    (hc : (fiber p univ (orbit p x)).card = 3) : p (p (p x)) = x := by
  classical
  by_contra ht
  have h32 : p (p (p x)) ≠ p (p x) := fun h => h1 x (p.injective (p.injective h))
  have h31 : p (p (p x)) ≠ p x := fun h => h2 x (p.injective h)
  have h21 : p (p x) ≠ p x := fun h => h1 x (p.injective h)
  have sub : ({p (p (p x)), p (p x), p x, x} : Finset α) ⊆ fiber p univ (orbit p x) := by
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact mem_fiber.mpr ⟨mem_univ _, (orbit_step p _).trans ((orbit_step p _).trans (orbit_step p _))⟩
    · exact mem_fiber.mpr ⟨mem_univ _, (orbit_step p _).trans (orbit_step p _)⟩
    · exact mem_fiber.mpr ⟨mem_univ _, orbit_step p _⟩
    · exact mem_fiber.mpr ⟨mem_univ _, rfl⟩
  have h := card_le_card sub
  simp [h32, h31, ht, h21, h2 x, h1 x, hc, card_insert_of_notMem] at h

private theorem fiber_of_period_three {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α)
    (s : Finset α) (hs : ∀ x ∈ s, p x ∈ s)
    (h1 : ∀ x, p x ≠ x) (h2 : ∀ x, p (p x) ≠ x)
    (h3 : ∀ x, p (p (p x)) = x) {x : α} (hx : x ∈ s) :
    (fiber p s (orbit p x)).card = 3 := by
  classical
  have upper : fiber p s (orbit p x) ⊆ {p (p x), p x, x} := by
    intro y hy
    have hor := (orbit_eq p).mp (mem_fiber.mp hy).2
    obtain ⟨n, -, -, hn⟩ := hor.symm.exists_pow_eq p
    have hp : p ^ 3 = 1 := by
      ext a
      simpa [pow_succ', mul_apply] using h3 a
    have hh : (p ^ n) x = (p ^ (n % 3)) x := by
      conv_lhs => rw [← Nat.mod_add_div n 3, pow_add, pow_mul, hp, one_pow, mul_one]
    rw [hh] at hn
    have hm : n % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases h : n % 3 <;> simp_all [pow_succ', mul_apply]
  have hu := card_le_card upper
  have h21 : p (p x) ≠ p x := fun h => h1 x (p.injective h)
  have hu' : (fiber p s (orbit p x)).card ≤ 3 := by simpa [h21, h2 x, h1 x, card_insert_of_notMem] using hu
  exact le_antisymm hu' (fiber_three p s hs h1 h2 hx)

private def block (i : Fin 6) : ℕ := i.val / 3
private def crossing (x y : D) : Prop := block x.2 ≠ block y.2

-- At a corner, the two K₅ edges adjacent to the center edge are themselves
-- adjacent only when they use the same end or have the same other end.
set_option maxHeartbeats 3000000 in
private theorem link_condition : ∀ (u : Fin 10) (i j k : Fin 6),
    neighbor (neighbor u i) k = neighbor u j →
    block i = block j ∨ i.val % 3 = j.val % 3 := by decide

set_option maxHeartbeats 3000000 in
private theorem triangle_corner : ∀ (x : D) (j k : Fin 6),
    let y : D := (neighbor x.1 x.2, j)
    let z : D := (neighbor y.1 y.2, k)
    neighbor z.1 z.2 = x.1 → (crossing (flip x) y ↔ crossing (flip y) z) := by
  simp only [crossing]
  decide +kernel

-- A six-cycle in the triangular prism has exactly two matching edges.
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem local_count : ∀ r : Equiv.Perm (Fin 6),
    (∀ i : Fin 6, r.SameCycle 0 i) →
    (∀ i : Fin 6, block i = block (r i) ∨ i.val % 3 = (r i).val % 3) →
    ((univ : Finset (Fin 6)).filter (fun i => block i ≠ block (r i))).card = 2 := by decide

private def arcEnd (d : D) : Fin 10 := neighbor d.1 d.2

private theorem flip_start (d : D) : (flip d).1 = arcEnd d := rfl
private theorem flip_end (d : D) : arcEnd (flip d) = d.1 :=
  congrArg Prod.fst (reflect_invol d)
private theorem flip_flip (d : D) : flip (flip d) = d := reflect_invol d

private theorem rot_preserves (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (x : D) : (r x).1 = x.1 :=
  (hr _ _).mp (by simpa only [sameCycle_apply_left] using (SameCycle.refl r x))

private theorem rot_ne (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (x : D) : r x ≠ x := by
  intro h
  have hz : r.SameCycle x (x.1, x.2 + 1) := (hr _ _).mpr rfl
  have he : x = (x.1, x.2 + 1) := hz.eq_of_left h
  have bad : ∀ i : Fin 6, i ≠ i + 1 := by decide
  exact bad x.2 (congrArg Prod.snd he)

private def localRot (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (u : Fin 10) : Equiv.Perm (Fin 6) where
  toFun i := (r (u,i)).2
  invFun j := (r.symm (u,j)).2
  left_inv i := by
    change (r.symm (u, (r (u,i)).2)).2 = i
    rw [show (u, (r (u,i)).2) = r (u,i) from Prod.ext (rot_preserves r hr (u,i)).symm rfl,
      r.symm_apply_apply]
  right_inv j := by
    change (r (u, (r.symm (u,j)).2)).2 = j
    have h := rot_preserves r hr (r.symm (u,j))
    rw [r.apply_symm_apply] at h
    rw [show (u, (r.symm (u,j)).2) = r.symm (u,j) from Prod.ext h rfl, r.apply_symm_apply]

private theorem local_cycle (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (u : Fin 10) (i : Fin 6) :
    (localRot r hr u).SameCycle 0 i := by
  obtain ⟨n, -, -, hn⟩ := ((hr (u,0) (u,i)).mpr rfl).exists_pow_eq r
  let p := localRot r hr u
  have bridge (k : ℕ) : (u, (p ^ k) 0) = (r ^ k) (u,0) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', mul_apply, mul_apply, ← ih]
      exact Prod.ext (rot_preserves r hr (u, (p ^ k) 0)).symm rfl
  exact ⟨(n : ℤ), by simpa using congrArg Prod.snd ((bridge n).trans hn)⟩

private theorem ends_ne : ∀ d : D, arcEnd d ≠ d.1 := by decide

private theorem face_start (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (d : D) : ((r * flip) d).1 = arcEnd d :=
  rot_preserves r hr (flip d)

private theorem no_monogon (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (d : D) : (r * flip) d ≠ d := by
  intro h
  exact ends_ne d ((face_start r hr d).symm.trans (congrArg Prod.fst h))

private theorem no_digon (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) (d : D) :
    (r * flip) ((r * flip) d) ≠ d := by
  intro h
  let e := (r * flip) d
  have he : e.1 = (flip d).1 := face_start r hr d
  have he' : arcEnd e = arcEnd (flip d) := by
    rw [← face_start r hr e, h, flip_end]
  have heq : e = flip d := by
    apply dart_injective
    apply SimpleGraph.Dart.ext
    exact Prod.ext (congrArg vertex he) (congrArg vertex he')
  exact rot_ne r hr (flip d) heq

private theorem triangle_allowed (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1)
    (ht : ∀ x, (r * flip) ((r * flip) ((r * flip) x)) = x)
    (u : Fin 10) (i : Fin 6) :
    block i = block (localRot r hr u i) ∨ i.val % 3 = (localRot r hr u i).val % 3 := by
  let p := r * flip
  let d : D := (u,i)
  let e := p (flip d)
  let g := p e
  have he : e = r d := by simp [e, p, mul_apply, flip_flip]
  have he₁ : e.1 = u := by rw [he, rot_preserves r hr]
  have hg₁ : g.1 = arcEnd e := face_start r hr e
  have hg₂ : arcEnd g = (flip d).1 := (face_start r hr g).symm.trans (congrArg Prod.fst (ht (flip d)))
  have hag : neighbor (arcEnd e) g.2 = neighbor u i := by
    rw [← hg₁]
    exact hg₂
  have hae : arcEnd e = neighbor u (localRot r hr u i) := by
    change neighbor e.1 e.2 = _
    rw [he₁, he]
    rfl
  have h := link_condition u (localRot r hr u i) i g.2 (hae ▸ hag)
  exact h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)

open Classical in
private noncomputable def crossingSet (r : Equiv.Perm D) : Finset D :=
  univ.filter (fun x => crossing x (r x))

open Classical in
private theorem crossing_count (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1)
    (ht : ∀ x, (r * flip) ((r * flip) ((r * flip) x)) = x) :
    (crossingSet r).card = 20 := by
  have h := card_eq_sum_card_fiberwise (s := crossingSet r) (t := (univ : Finset (Fin 10)))
     (f := Prod.fst) (fun _ _ => mem_univ _)
  have hh (u : Fin 10) : ((crossingSet r).filter (fun x => x.1 = u)).card = 2 := by
    rw [← local_count (localRot r hr u) (local_cycle r hr u) (triangle_allowed r hr ht u)]
    apply card_bij (fun d _ => d.2)
    · intro d hd
      obtain ⟨hc, h⟩ := mem_filter.mp hd
      have hc' := (mem_filter.mp hc).2
      obtain ⟨v,i⟩ := d
      change v = u at h
      subst v
      exact mem_filter.mpr ⟨mem_univ _, hc'⟩
    · intro a ha b hb hab
      exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    · intro i hi
      refine ⟨(u,i), ?_, rfl⟩
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩, rfl⟩
  rw [h, sum_congr rfl (fun u _ => hh u)]
  simp

open Classical in
private noncomputable def special (r : Equiv.Perm D) : Finset D :=
  univ.filter (fun x => crossing (flip x) ((r * flip) x))

private theorem special_count (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1)
    (ht : ∀ x, (r * flip) ((r * flip) ((r * flip) x)) = x) :
    (special r).card = 20 := by
  classical
  rw [← crossing_count r hr ht]
  apply card_bij (fun d _ => flip d)
  · intro d hd
    simpa [special, crossingSet, mul_apply] using hd
  · intro a ha b hb hab
    exact flip.injective hab
  · intro d hd
    refine ⟨flip d, ?_, flip_flip _⟩
    simpa [special, crossingSet, mul_apply, flip_flip] using hd

private theorem special_closed (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1)
    (ht : ∀ x, (r * flip) ((r * flip) ((r * flip) x)) = x) :
    ∀ x ∈ special r, (r * flip) x ∈ special r := by
  let p := r * flip
  intro x hx
  simp only [special, mem_filter, mem_univ, true_and] at hx ⊢
  have hy : (p x).1 = arcEnd x := face_start r hr x
  have hz : (p (p x)).1 = arcEnd (p x) := face_start r hr (p x)
  have hh : arcEnd (p (p x)) = x.1 :=
    (face_start r hr (p (p x))).symm.trans (congrArg Prod.fst (ht x))
  have h := triangle_corner x (p x).2 (p (p x)).2
  rw [show (neighbor x.1 x.2, (p x).2) = p x from Prod.ext hy.symm rfl] at h
  change arcEnd (arcEnd (p x), (p (p x)).2) = x.1 →
    (crossing (flip x) (p x) ↔ crossing (flip (p x)) (arcEnd (p x), (p (p x)).2)) at h
  rw [show (arcEnd (p x), (p (p x)).2) = p (p x) from Prod.ext hz.symm rfl] at h
  exact (h hh).mp hx

private theorem not_all_triangular (r : Equiv.Perm D)
    (hr : ∀ x y, r.SameCycle x y ↔ x.1 = y.1) : Nat.card (Orbit (r * flip)) < 20 := by
  classical
  let p := r * flip
  let _ : Fintype (Orbit p) := Fintype.ofFinite _
  have hsum : (∑ q : Orbit p, (fiber p univ q).card) = 60 := by
    rw [univ_sum_fiber]
    decide
  have h1 : ∀ x : D, p x ≠ x := no_monogon r hr
  have h2 : ∀ x : D, p (p x) ≠ x := no_digon r hr
  have hmin (q : Orbit p) : 3 ≤ (fiber p univ q).card := by
    obtain ⟨x, rfl⟩ := orbit_surj p q
    exact fiber_three p univ (fun _ _ => mem_univ _) h1 h2 (mem_univ x)
  have hc : (∑ _q : Orbit p, 3) = 3 * Fintype.card (Orbit p) := by simp [Nat.mul_comm]
  have hle : (∑ _q : Orbit p, 3) ≤ ∑ q : Orbit p, (fiber p univ q).card :=
    sum_le_sum (fun q _ => hmin q)
  rw [hc, hsum] at hle
  change Nat.card (Orbit p) < 20
  rw [Nat.card_eq_fintype_card]
  by_contra! hlarge
  have h20 : Fintype.card (Orbit p) = 20 := by omega
  have heq : (∑ _q : Orbit p, 3) = ∑ q : Orbit p, (fiber p univ q).card := by
    rw [hc, h20, hsum]
  have hfib (q : Orbit p) : (fiber p univ q).card = 3 :=
    ((sum_eq_sum_iff_of_le (fun q _ => hmin q)).mp heq q (mem_univ q)).symm
  have ht (x : D) : p (p (p x)) = x := third_of_fiber_three p h1 h2 (hfib (orbit p x))
  let s := special r
  have hs : s.card = 20 := special_count r hr ht
  have hf (q : Orbit p) (hq : q ∈ s.image (orbit p)) : (fiber p s q).card = 3 := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    exact fiber_of_period_three p s (special_closed r hr ht) h1 h2 ht hx
  have : s.card = 3 * (s.image (orbit p)).card := by
    calc
      s.card = ∑ q ∈ s.image (orbit p), (fiber p s q).card := by
        simpa only [fiber] using (card_eq_sum_card_image (f := orbit p) (s := s))
      _ = ∑ _q ∈ s.image (orbit p), 3 := sum_congr rfl hf
      _ = 3 * (s.image (orbit p)).card := by simp [Nat.mul_comm]
  omega

private theorem below_two_impossible (r : Equiv.Perm G.Dart) (hr : isRotation G r) :
    faces G r < 20 := by
  let a := dartEquiv.permCongr.symm r
  have ha : dartEquiv.permCongr a = r := dartEquiv.permCongr.apply_symm_apply r
  have har (x y : D) : a.SameCycle x y ↔ x.1 = y.1 :=
    (sameCycle_congr dartEquiv a x y).trans (ha ▸ (hr _ _).trans (star_agrees x y))
  let p := a * flip
  let e : Orbit p ≃ Orbit (dartEquiv.permCongr p) := Quotient.congr dartEquiv (sameCycle_congr dartEquiv p)
  have hm : dartEquiv.permCongr p = r * reverseDart G := by
    rw [← ha, ← reverse_conj]
    exact map_mul dartEquiv.permCongrHom a flip
  unfold faces
  rw [← hm, ← Nat.card_congr e]
  exact not_all_triangular a har

private theorem genus_exact : genus 5 2 = 2 := by
  unfold genus orientableGenus
  rw [if_neg (by rw [cardD]; decide)]
  let A := {g : ℕ | ∃ r : Equiv.Perm G.Dart, isRotation G r ∧
      2 + Nat.card G.Dart / 2 = 2*g + Nat.card (Vertex 5 2) + faces G r}
  change sInf A = 2
  have h2 : 2 ∈ A := by
    refine ⟨dartEquiv.permCongr sample, sample_rotation, ?_⟩
    rw [cardD, cardV, sample_faces]
  have hle := Nat.sInf_le h2
  obtain ⟨r, hr, hχ⟩ := Nat.sInf_mem (show A.Nonempty from ⟨2,h2⟩)
  have hf := below_two_impossible r hr
  rw [cardD, cardV] at hχ
  omega

end JohnsonFiveTwo

theorem OMA.solution : OMA.R_mo_106746_R1.H1 := by
  exact JohnsonFiveTwo.genus_exact
