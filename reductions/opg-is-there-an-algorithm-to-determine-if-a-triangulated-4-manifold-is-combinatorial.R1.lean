import OMAStatements.S_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial
import Mathlib

/-!
# Vertex budgets for recognition of the combinatorial four-sphere

A bound on the number of simultaneous vertices need not bound the names of
those vertices. We prove that a path with at most b vertices per complex
can be realized on the fixed alphabet below b, with no extra vertex.

For a move the two supports are nested. On the side indexed by at least
two deleted vertices, every vertex of the local simplex is visible.
Compress both ends together and use bounded relabellings to join consecutive
moves. The remaining questions are a recursive space bound on positive
instances and a uniform decision procedure for the finite graph.
-/

namespace OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1

open OMA.S_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial

/-- A recursive upper bound on peak vertex count, with no bound on vertex names
or number of moves. Only positive instances require such a path. -/
def H1 : Prop :=
  ∃ b : ℕ → ℕ, Computable b ∧ ∀ L : List (List ℕ),
    IsComb4Manifold (decode L) → CombEquiv 4 (decode L) (sphere 4) →
      ((decode L).biUnion id).card ≤ b L.length ∧
      Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
        (A.biUnion id).card ≤ b L.length ∧ (B.biUnion id).card ≤ b L.length ∧
          (PachnerMove 4 A B ∨ Relabel A B)) (decode L) (sphere 4)

/-- Uniform finite graph search, allowing the endpoints to be renamed into the alphabet. -/
def H2 : Prop :=
  ∃ test : List (List ℕ) × ℕ → Bool, Computable test ∧
    ∀ (L : List (List ℕ)) (b : ℕ), test (L, b) = true ↔
      ∃ i j : Equiv.Perm ℕ,
        (∀ x ∈ ((decode L).image (Finset.map i.toEmbedding)).biUnion id, x < b) ∧
        (∀ x ∈ ((sphere 4).image (Finset.map j.toEmbedding)).biUnion id, x < b) ∧
        Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
          (∀ x ∈ A.biUnion id, x < b) ∧ (∀ x ∈ B.biUnion id, x < b) ∧
            (PachnerMove 4 A B ∨ Relabel A B))
          ((decode L).image (Finset.map i.toEmbedding)) ((sphere 4).image (Finset.map j.toEmbedding))

lemma mem_vertices {x : ℕ} {K : Finset (Finset ℕ)} :
    x ∈ K.biUnion id ↔ ∃ f ∈ K, x ∈ f := by
  simp

lemma compress (s : Finset ℕ) :
    ∃ e : Equiv.Perm ℕ, ∀ x ∈ s, e x < s.card := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.trans (Equiv.swap (e a) s.card), ?_⟩
    intro x hx
    rw [Finset.card_insert_of_notMem ha, Equiv.trans_apply]
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rw [Equiv.swap_apply_left]
      exact Nat.lt_succ_self _
    · have hxa : e x ≠ e a := e.injective.ne (ne_of_mem_of_not_mem hx ha)
      rw [Equiv.swap_apply_of_ne_of_ne hxa (he x hx).ne]
      exact Nat.lt_succ_of_lt (he x hx)

lemma fits {K : Finset (Finset ℕ)} {s : Finset ℕ} {b : ℕ} (hs : K.biUnion id ⊆ s)
    (e : Equiv.Perm ℕ) (he : ∀ x ∈ s, e x < b) :
    (∀ x ∈ (K.image (Finset.map e.toEmbedding)).biUnion id, x < b) := by
  intro x hx
  obtain ⟨f, hf, hx⟩ := mem_vertices.mp hx
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
  exact he y (hs (mem_vertices.mpr ⟨g, hg, hy⟩))

lemma representative {b : ℕ} {K : Finset (Finset ℕ)} (h : (K.biUnion id).card ≤ b) :
    ∃ e : Equiv.Perm ℕ, (∀ x ∈ (K.image (Finset.map e.toEmbedding)).biUnion id, x < b) := by
  obtain ⟨e, he⟩ := compress (K.biUnion id)
  exact ⟨e, fits (Finset.Subset.refl _) e fun x hx => lt_of_lt_of_le (he x hx) h⟩

lemma rename_twice (e f : ℕ ↪ ℕ) (K : Finset (Finset ℕ)) :
    (K.image (Finset.map e)).image (Finset.map f) = K.image (Finset.map (e.trans f)) := by
  simp only [Finset.image_image, Function.comp_def, Finset.map_map]

lemma transport_label {K L : Finset (Finset ℕ)} (i j : Equiv.Perm ℕ) (h : Relabel K L) :
    Relabel (K.image (Finset.map i.toEmbedding)) (L.image (Finset.map j.toEmbedding)) := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨i.symm.toEmbedding.trans (e.trans j.toEmbedding), ?_⟩
  rw [rename_twice, rename_twice]
  congr 2
  ext x
  simp

lemma rename_boundary (e : ℕ ↪ ℕ) (a s : Finset ℕ) :
    (a.image (fun x => s.erase x)).image (Finset.map e) =
      (a.map e).image (fun x => (s.map e).erase x) := by
  rw [Finset.image_image, Finset.map_eq_image e a, Finset.image_image]
  simp only [Function.comp_def, Finset.map_erase]

lemma transport_move {K L : Finset (Finset ℕ)} (e : ℕ ↪ ℕ) (h : PachnerMove 4 K L) :
    PachnerMove 4 (K.image (Finset.map e)) (L.image (Finset.map e)) := by
  obtain ⟨a, c, ha, hc, hd, hn, hf, hm, rfl⟩ := h
  refine ⟨a.map e, c.map e, ha.map, hc.map, (Finset.disjoint_map e).mpr hd,
    by simpa only [Finset.card_map] using hn, ?_, ?_, ?_⟩
  · simp only [Finset.filter_image, Finset.map_subset_map, hf,
      rename_boundary, Finset.map_union]
  · intro f hmem
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hmem
    exact fun hsub => hm g hg (Finset.map_subset_map.mp hsub)
  · simp only [Finset.image_union, Finset.filter_image, Finset.map_subset_map,
      rename_boundary, Finset.map_union]


lemma visible {a s : Finset ℕ} {K : Finset (Finset ℕ)} (ha : 1 < a.card)
    (hK : a.image (fun y => s.erase y) ⊆ K) : s ⊆ K.biUnion id := by
  obtain ⟨y, hy, z, hz, hne⟩ := Finset.one_lt_card.mp ha
  intro x hx
  apply mem_vertices.mpr
  by_cases h : x = y
  · subst x
    exact ⟨_, hK (Finset.mem_image_of_mem _ hz), Finset.mem_erase.mpr ⟨hne, hx⟩⟩
  · exact ⟨_, hK (Finset.mem_image_of_mem _ hy), Finset.mem_erase.mpr ⟨h, hx⟩⟩

/-- One side contains every vertex that appears on either side of the move. -/
lemma nested {K L : Finset (Finset ℕ)} (h : PachnerMove 4 K L) :
    K.biUnion id ⊆ L.biUnion id ∨ L.biUnion id ⊆ K.biUnion id := by
  obtain ⟨a, c, -, -, -, hn, hf, -, rfl⟩ := h
  by_cases ha : 1 < a.card
  · left
    intro x hx
    obtain ⟨f, hK, hx⟩ := mem_vertices.mp hx
    by_cases hs : a ⊆ f
    · have hmem := Finset.mem_filter.mpr ⟨hK, hs⟩
      rw [hf] at hmem
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hmem
      exact visible ha Finset.subset_union_right (Finset.mem_of_mem_erase hx)
    · exact mem_vertices.mpr ⟨f, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hK, hs⟩), hx⟩
  · right
    have hc : 1 < c.card := by omega
    have hu : a ∪ c ⊆ K.biUnion id := visible hc (hf ▸ Finset.filter_subset _ K)
    intro x hx
    obtain ⟨f, hf', hx⟩ := mem_vertices.mp hx
    rcases Finset.mem_union.mp hf' with h | h
    · exact mem_vertices.mpr ⟨f, (Finset.mem_filter.mp h).1, hx⟩
    · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h
      exact hu (Finset.mem_of_mem_erase hx)

lemma jointly {K L : Finset (Finset ℕ)} {b : ℕ} (hK : (K.biUnion id).card ≤ b) (hL : (L.biUnion id).card ≤ b)
    (h : PachnerMove 4 K L) :
    ∃ e : Equiv.Perm ℕ, (∀ x ∈ (K.image (Finset.map e.toEmbedding)).biUnion id, x < b) ∧
      (∀ x ∈ (L.image (Finset.map e.toEmbedding)).biUnion id, x < b) := by
  have hu : (K.biUnion id ∪ L.biUnion id).card ≤ b := by
    rcases nested h with hkl | hlk
    · rw [Finset.union_eq_right.mpr hkl]
      exact hL
    · rw [Finset.union_eq_left.mpr hlk]
      exact hK
  obtain ⟨e, he⟩ := compress (K.biUnion id ∪ L.biUnion id)
  have he' := fun x hx => lt_of_lt_of_le (he x hx) hu
  exact ⟨e, fits Finset.subset_union_left e he', fits Finset.subset_union_right e he'⟩

lemma change_names {b : ℕ} {K : Finset (Finset ℕ)} {i j : Equiv.Perm ℕ}
    (hi : (∀ x ∈ (K.image (Finset.map i.toEmbedding)).biUnion id, x < b))
    (hj : (∀ x ∈ (K.image (Finset.map j.toEmbedding)).biUnion id, x < b)) :
    Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
          (∀ x ∈ A.biUnion id, x < b) ∧ (∀ x ∈ B.biUnion id, x < b) ∧
            (PachnerMove 4 A B ∨ Relabel A B)) (K.image (Finset.map i.toEmbedding)) (K.image (Finset.map j.toEmbedding)) :=
  .rel _ _ ⟨hi, hj, Or.inr (transport_label i j ⟨Function.Embedding.refl ℕ, by
    have h : Finset.map (Function.Embedding.refl ℕ) = id := by
      funext f
      simp
    rw [h, Finset.image_id]⟩)⟩

/-- Arbitrary bounded representatives of the two endpoints work. The invariant on
vertex counts supplies a bounded representative at each intermediate complex. -/
lemma lift_path {b : ℕ} {K L : Finset (Finset ℕ)}
    (h : Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
    (A.biUnion id).card ≤ b ∧ (B.biUnion id).card ≤ b ∧
      (PachnerMove 4 A B ∨ Relabel A B)) K L) :
    ((K.biUnion id).card ≤ b ↔ (L.biUnion id).card ≤ b) ∧
    ∀ i j : Equiv.Perm ℕ, (K.biUnion id).card ≤ b →
      (∀ x ∈ (K.image (Finset.map i.toEmbedding)).biUnion id, x < b) →
      (∀ x ∈ (L.image (Finset.map j.toEmbedding)).biUnion id, x < b) →
      Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
          (∀ x ∈ A.biUnion id, x < b) ∧ (∀ x ∈ B.biUnion id, x < b) ∧
            (PachnerMove 4 A B ∨ Relabel A B))
        (K.image (Finset.map i.toEmbedding)) (L.image (Finset.map j.toEmbedding)) := by
  induction h with
  | rel K L h =>
    obtain ⟨hK, hL, hm⟩ := h
    refine ⟨iff_of_true hK hL, ?_⟩
    intro i j _ hi hj
    rcases hm with h | h
    · obtain ⟨e, heK, heL⟩ := jointly hK hL h
      exact .trans _ _ _ (change_names hi heK) (.trans _ _ _
        (.rel _ _ ⟨heK, heL, Or.inl (transport_move e.toEmbedding h)⟩) (change_names heL hj))
    · exact .rel _ _ ⟨hi, hj, Or.inr (transport_label i j h)⟩
  | refl K => exact ⟨Iff.rfl, fun _ _ _ hi hj => change_names hi hj⟩
  | symm K L _ ih =>
    exact ⟨ih.1.symm, fun i j hL hi hj => .symm _ _ (ih.2 j i (ih.1.mpr hL) hj hi)⟩
  | trans K M L _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, ?_⟩
    intro i j hK hi hj
    have hM := ih₁.1.mp hK
    obtain ⟨e, he⟩ := representative hM
    exact .trans _ _ _ (ih₁.2 i e hK hi he) (ih₂.2 e j hM he hj)

lemma forget_bound {b : ℕ} {K L : Finset (Finset ℕ)}
    (h : Relation.EqvGen (fun A B : Finset (Finset ℕ) =>
          (∀ x ∈ A.biUnion id, x < b) ∧ (∀ x ∈ B.biUnion id, x < b) ∧
            (PachnerMove 4 A B ∨ Relabel A B)) K L) :
    CombEquiv 4 K L := by
  induction h with
  | rel _ _ h => exact .rel _ _ h.2.2
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma renamed (K : Finset (Finset ℕ)) (i : Equiv.Perm ℕ) : CombEquiv 4 K (K.image (Finset.map i.toEmbedding)) :=
  .rel _ _ (Or.inr ⟨i.toEmbedding, rfl⟩)

theorem main : H1 → H2 → type_of% @OMA.S_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial.main := by
  rintro ⟨b, hb, hbound⟩ ⟨test, ht, htest⟩
  refine ⟨fun L => test (L, b L.length), ht.comp
    (Computable.id.pair (hb.comp Primrec.list_length.to_comp)), ?_⟩
  intro L hL
  rw [htest]
  constructor
  · rintro ⟨i, j, -, -, h⟩
    exact .trans _ _ _ (renamed _ i) (.trans _ _ _ (forget_bound h) (.symm _ _ (renamed _ j)))
  · intro h
    obtain ⟨hk, hp⟩ := hbound L hL h
    obtain ⟨hs, hpath⟩ := lift_path hp
    obtain ⟨i, hi⟩ := representative hk
    obtain ⟨j, hj⟩ := representative (hs.mp hk)
    exact ⟨i, j, hi, hj, hpath i j hk hi hj⟩

end OMA.R_opg_is_there_an_algorithm_to_determine_if_a_triangulated_4_manifold_is_combinatorial_R1
