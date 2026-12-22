import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H1_R2

/-
Complete unique-decagon-support case of the Erdos-Gyarfas conjecture.
This reuses the checked factor matching and first-return geometry of our
earlier unique-dodecagon theorem, whose numerical mechanism is credited to
Jonas Jakob Gebendorfer. The new period-three turns and bounded 2/3/4 gate
are proved here. No vertex transitivity or no-C16 assumption is required.
Only actual C10 supports are counted; rotations and reversals are identical.
-/
-- Source: CycleFactor.lean
/- Coordinates for a spanning family of equal-length cycles with unique supports.
This is a structural lemma, not an Erdős 64 conclusion. -/
namespace CycleFactor
open SimpleGraph Function
open scoped Classical

variable {V : Type*} [Fintype V]

noncomputable def support {n : Nat} {G : SimpleGraph V} (C : (cycleGraph n).Copy G) : Finset V :=
  Finset.univ.image C

noncomputable def supports (n : Nat) (G : SimpleGraph V) : Finset (Finset V) :=
  Finset.univ.image (fun C : (cycleGraph n).Copy G => support C)

abbrev Factor (n : Nat) (G : SimpleGraph V) := {S : Finset V // S ∈ supports n G}

omit [Fintype V] in
lemma mem_support {n : Nat} {G : SimpleGraph V} (C : (cycleGraph n).Copy G) (v : V) :
    v ∈ support C ↔ v ∈ Set.range C := by
  simp only [support, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]

lemma mem_supports {n : Nat} {G : SimpleGraph V} (S : Finset V) :
    S ∈ supports n G ↔ ∃ C : (cycleGraph n).Copy G, support C = S := by
  simp only [supports, Finset.mem_image, Finset.mem_univ, true_and]

noncomputable def representative {n : Nat} {G : SimpleGraph V} (F : Factor n G) :
    (cycleGraph n).Copy G := Classical.choose ((mem_supports F.val).mp F.property)

lemma representative_support {n : Nat} {G : SimpleGraph V} (F : Factor n G) :
    support (representative F) = F.val :=
  Classical.choose_spec ((mem_supports F.val).mp F.property)

noncomputable def vertex {n : Nat} {G : SimpleGraph V} (p : Factor n G × Fin n) : V :=
  representative p.1 p.2

/-- Different cycle supports are disjoint whenever supports through a vertex are unique. -/
theorem factor_disjoint {n : Nat} {G : SimpleGraph V}
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D)
    (F H : Factor n G) (different : F ≠ H) : Disjoint F.val H.val := by
  apply Finset.disjoint_left.mpr
  intro v hvF hvH
  have same := unique (representative F) (representative H) v
    ((mem_support _ v).mp ((representative_support F).symm ▸ hvF))
    ((mem_support _ v).mp ((representative_support H).symm ▸ hvH))
  have supportsSame : F.val = H.val := by
    rw [← representative_support F, ← representative_support H]
    ext w
    exact (mem_support _ w).trans ((Set.ext_iff.mp same w).trans (mem_support _ w).symm)
  exact different (Subtype.ext supportsSame)

theorem vertex_injective {n : Nat} {G : SimpleGraph V}
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    Injective (vertex (n := n) (G := G)) := by
  rintro ⟨F, i⟩ ⟨H, j⟩ eq
  change representative F i = representative H j at eq
  have hvF : representative F i ∈ F.val := by
    rw [← representative_support F]; exact (mem_support _ _).mpr ⟨i, rfl⟩
  have hvH : representative H j ∈ H.val := by
    rw [← representative_support H]; exact (mem_support _ _).mpr ⟨j, rfl⟩
  have same : F = H := by
    by_contra diff
    exact Finset.disjoint_left.mp (factor_disjoint unique F H diff) hvF (eq.symm ▸ hvH)
  subst H
  have indices : i = j := (representative F).injective eq
  subst j
  rfl

theorem vertex_surjective {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C) :
    Surjective (vertex (n := n) (G := G)) := by
  intro v
  obtain ⟨C, hv⟩ := cover v
  let F : Factor n G := ⟨support C, (mem_supports _).mpr ⟨C, rfl⟩⟩
  have member : v ∈ support (representative F) := by
    rw [representative_support]; exact (mem_support C v).mpr hv
  obtain ⟨i, hi⟩ := (mem_support _ v).mp member
  exact ⟨(F, i), hi⟩

/-- Explicit product coordinates for the finite cycle factor. -/
noncomputable def coordinates {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C)
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    (Factor n G × Fin n) ≃ V :=
  Equiv.ofBijective vertex ⟨vertex_injective unique, vertex_surjective cover⟩

theorem card_eq {n : Nat} {G : SimpleGraph V}
    (cover : ∀ v : V, ∃ C : (cycleGraph n).Copy G, v ∈ Set.range C)
    (unique : ∀ (C D : (cycleGraph n).Copy G) (v : V),
      v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D) :
    Fintype.card V = n * Fintype.card (Factor n G) := by
  have h := Fintype.card_congr (coordinates cover unique)
  simpa [Fintype.card_prod, mul_comm] using h.symm

end CycleFactor

-- Source: DecagonFactorMatching.lean
/- The external perfect matching of a cubic graph partitioned into its
unique ten-cycle supports. This is a structural presentation, not a
dyadic-cycle conclusion. The cubic enumeration and short-path argument
follow the checked round-four factor modules, specialized to length ten.
The girth adapter uses only no odd cycle and no C4, C6 or C8. -/

namespace DecagonFactorMatching

open SimpleGraph Function Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

abbrev Cycle (G : SimpleGraph V) := (cycleGraph 10).Copy G
abbrev Cover (G : SimpleGraph V) := ∀ v : V, ∃ C : DecagonFactorMatching.Cycle G, v ∈ Set.range C
abbrev Unique (G : SimpleGraph V) := ∀ (C D : DecagonFactorMatching.Cycle G) (v : V),
  v ∈ Set.range C → v ∈ Set.range D → Set.range C = Set.range D

def GirthTen (G : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 3 ≤ n → n < 10 → ¬ cycleGraph n ⊑ G

theorem girth_of_forbidden
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (four : ¬ cycleGraph 4 ⊑ G) (six : ¬ cycleGraph 6 ⊑ G)
    (eight : ¬ cycleGraph 8 ⊑ G) : GirthTen G := by
  intro n three bound
  interval_cases n
  · exact odd 1 (by omega)
  · exact four
  · exact odd 2 (by omega)
  · exact six
  · exact odd 3 (by omega)
  · exact eight
  · exact odd 4 (by omega)

private def distance (i j : Fin 10) : ℕ := min (j - i).val (i - j).val
private def forward (i j : Fin 10) : List (Fin 10) :=
  List.ofFn fun k : Fin ((j - i).val + 1) => i + ⟨k.val % 10, Nat.mod_lt _ (by decide)⟩
private def arc (i j : Fin 10) : List (Fin 10) :=
  if (j - i).val ≤ 5 then forward i j else (forward j i).reverse

private theorem distance_bound : ∀ i j : Fin 10, distance i j ≤ 5 := by decide
private theorem arc_length : ∀ i j : Fin 10, (arc i j).length = distance i j + 1 := by decide
private theorem arc_head : ∀ i j : Fin 10, (arc i j).head? = some i := by decide
private theorem arc_last : ∀ i j : Fin 10, (arc i j).getLast? = some j := by decide
private theorem arc_nodup : ∀ i j : Fin 10, (arc i j).Nodup := by decide
private theorem arc_chain : ∀ i j : Fin 10, (arc i j).IsChain (cycleGraph 10).Adj := by decide

private theorem arc_path (C : DecagonFactorMatching.Cycle G) (i j : Fin 10) :
    ∃ p : G.Walk (C i) (C j), p.length = distance i j ∧ p.IsPath := by
  let A : List V := (arc i j).map C
  have live : A ≠ [] := by
    intro eq
    have bad := congrArg List.length eq
    simp only [A, List.length_map, arc_length, List.length_nil] at bad
    omega
  have head : A.head? = some (C i) := by simp only [A, List.head?_map, arc_head, Option.map_some]
  have last : A.getLast? = some (C j) := by
    simp only [A, List.getLast?_map, arc_last, Option.map_some]
  have hHead : A.head live = C i :=
    Option.some.inj ((List.head?_eq_some_head live).symm.trans head)
  have hLast : A.getLast live = C j :=
    Option.some.inj ((List.getLast?_eq_some_getLast live).symm.trans last)
  have chain : A.IsChain G.Adj := List.isChain_map_of_isChain C
    (fun _ _ h => C.toHom.map_rel' h) (arc_chain i j)
  let p := SimpleGraph.Walk.ofSupport A live chain
  refine ⟨p.copy hHead hLast, ?_, ?_⟩
  · simp only [SimpleGraph.Walk.length_copy, p, SimpleGraph.Walk.length_ofSupport,
      A, List.length_map, arc_length, Nat.add_sub_cancel]
  · rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def]
    simp only [p, SimpleGraph.Walk.support_ofSupport]
    exact (arc_nodup i j).map C.injective

/-- Every ten-cycle is induced under the girth-ten premise. -/
theorem copy_adj_index (girth : GirthTen G) (C : DecagonFactorMatching.Cycle G) (i j : Fin 10)
    (edge : G.Adj (C i) (C j)) : (cycleGraph 10).Adj i j := by
  obtain ⟨p, length, path⟩ := arc_path C i j
  have singlePath : edge.toWalk.IsPath := by
    simp [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.isPath_def, G.ne_of_adj edge]
  have equal : p = edge.toWalk := by
    by_contra different
    obtain ⟨w, _, _, c, hc, bound⟩ := path.exists_isCycle_length_le_add_of_ne singlePath different
    have limit := distance_bound i j
    have one : edge.toWalk.length = 1 := rfl
    exact girth c.length hc.three_le_length (by omega)
      ((cycleGraph_isContained_iff hc.three_le_length).mpr ⟨w, c, hc, rfl⟩)
  have same := congrArg SimpleGraph.Walk.length equal
  have one : edge.toWalk.length = 1 := rfl
  rw [length, one] at same
  have finite : ∀ i j : Fin 10, distance i j = 1 → (cycleGraph 10).Adj i j := by decide
  exact finite i j same

private theorem next_adj (C : DecagonFactorMatching.Cycle G) (i : Fin 10) : G.Adj (C i) (C (i + 1)) := by
  have finite : ∀ i : Fin 10, (cycleGraph 10).Adj i (i + 1) := by decide
  exact C.toHom.map_rel' (finite i)

private theorem previous_adj (C : DecagonFactorMatching.Cycle G) (i : Fin 10) : G.Adj (C i) (C (i + 9)) := by
  have finite : ∀ i : Fin 10, (cycleGraph 10).Adj i (i + 9) := by decide
  exact C.toHom.map_rel' (finite i)

section Finite

variable [Fintype V]

noncomputable def locate (cover : Cover G) (unique : Unique G) (x : V) : CycleFactor.Factor 10 G × Fin 10 :=
  (CycleFactor.coordinates cover unique).symm x

noncomputable def factorOf (cover : Cover G) (unique : Unique G) (x : V) : CycleFactor.Factor 10 G :=
  (locate cover unique x).1

theorem vertex_locate (cover : Cover G) (unique : Unique G) (x : V) :
    CycleFactor.vertex (locate cover unique x) = x :=
  (CycleFactor.coordinates cover unique).apply_symm_apply x

theorem locate_vertex (cover : Cover G) (unique : Unique G) (p : CycleFactor.Factor 10 G × Fin 10) :
    locate cover unique (CycleFactor.vertex p) = p :=
  (CycleFactor.coordinates cover unique).symm_apply_apply p

theorem factorOf_vertex (cover : Cover G) (unique : Unique G) (F : CycleFactor.Factor 10 G) (i : Fin 10) :
    factorOf cover unique (CycleFactor.vertex (F, i)) = F :=
  congrArg Prod.fst (locate_vertex cover unique (F, i))

theorem mem_factor_iff (cover : Cover G) (unique : Unique G) (x : V) (F : CycleFactor.Factor 10 G) :
    x ∈ F.val ↔ factorOf cover unique x = F := by
  constructor
  · intro member
    have inRepresentative : x ∈ CycleFactor.support (CycleFactor.representative F) :=
      (CycleFactor.representative_support F).symm ▸ member
    obtain ⟨i, value⟩ := (CycleFactor.mem_support _ x).mp inRepresentative
    exact (congrArg (factorOf cover unique) value).symm.trans (factorOf_vertex cover unique F i)
  · intro same
    let p := locate cover unique x
    have member : x ∈ p.1.val := by
      rw [← CycleFactor.representative_support p.1]
      exact (CycleFactor.mem_support _ x).mpr ⟨p.2, vertex_locate cover unique x⟩
    exact same ▸ member

section Cubic

variable [DecidableRel G.Adj]

private theorem cubic_neighbors (degree : ∀ v, G.degree v = 3) {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∀ w, G.Adj v w → w = a ∨ w = b ∨ w = c := by
  have subset : ({a, b, c} : Finset V) ⊆ G.neighborFinset v := by
    intro w member
    rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using member :
      w = a ∨ w = b ∨ w = c) with rfl | rfl | rfl
    all_goals exact (G.mem_neighborFinset _ _).mpr (by assumption)
  have card : ({a, b, c} : Finset V).card = 3 := by simp [hab, hac, hbc]
  have same : ({a, b, c} : Finset V) = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le subset (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, degree, card])
  intro w edge
  have member : w ∈ ({a, b, c} : Finset V) := by rw [same]; exact (G.mem_neighborFinset _ _).mpr edge
  simpa only [Finset.mem_insert, Finset.mem_singleton] using member

theorem exists_unique_outside_copy (girth : GirthTen G) (degree : ∀ v, G.degree v = 3)
    (C : DecagonFactorMatching.Cycle G) (i : Fin 10) : ∃! w : V, G.Adj (C i) w ∧ ∀ j, w ≠ C j := by
  have different : C (i + 1) ≠ C (i + 9) := by
    intro same
    have finite : ∀ i : Fin 10, i + 1 ≠ i + 9 := by decide
    exact finite i (C.injective same)
  let S := ((G.neighborFinset (C i)).erase (C (i + 1))).erase (C (i + 9))
  have nextMember : C (i + 1) ∈ G.neighborFinset (C i) := (G.mem_neighborFinset _ _).mpr (next_adj C i)
  have prevMember : C (i + 9) ∈ (G.neighborFinset (C i)).erase (C (i + 1)) :=
    Finset.mem_erase.mpr ⟨different.symm, (G.mem_neighborFinset _ _).mpr (previous_adj C i)⟩
  have card : S.card = 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem prevMember, Finset.card_erase_of_mem nextMember,
      SimpleGraph.card_neighborFinset_eq_degree, degree]
  obtain ⟨w, singleton⟩ := Finset.card_eq_one.mp card
  have member : w ∈ S := by rw [singleton]; simp
  have outer := Finset.mem_erase.mp member
  have inner := Finset.mem_erase.mp outer.2
  have edge : G.Adj (C i) w := (G.mem_neighborFinset _ _).mp inner.2
  have outside : ∀ j, w ≠ C j := by
    intro j value
    have adjacency : (cycleGraph 10).Adj i j := copy_adj_index girth C i j (value ▸ edge)
    have finite : ∀ i j : Fin 10, (cycleGraph 10).Adj i j → j = i + 1 ∨ j = i + 9 := by decide
    rcases finite i j adjacency with next | prev
    · exact inner.1 (value.trans (congrArg C next))
    · exact outer.1 (value.trans (congrArg C prev))
  refine ⟨w, ⟨edge, outside⟩, ?_⟩
  intro z properties
  rcases cubic_neighbors degree (next_adj C i) (previous_adj C i) edge different
      (outside _).symm (outside _).symm z properties.1 with next | prev | same
  · exact False.elim (properties.2 _ next)
  · exact False.elim (properties.2 _ prev)
  · exact same

theorem exists_unique_external (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) (x : V) :
    ∃! y : V, G.Adj x y ∧ factorOf cover unique y ≠ factorOf cover unique x := by
  let p := locate cover unique x
  let C := CycleFactor.representative p.1
  have value : C p.2 = x := vertex_locate cover unique x
  obtain ⟨w, ⟨edge, outside⟩, sole⟩ := exists_unique_outside_copy girth degree C p.2
  have factorW : factorOf cover unique w ≠ p.1 := by
    intro same
    have member : w ∈ p.1.val := (mem_factor_iff cover unique w p.1).mpr same
    have inCopy : w ∈ CycleFactor.support C := (CycleFactor.representative_support p.1).symm ▸ member
    obtain ⟨j, eq⟩ := (CycleFactor.mem_support _ w).mp inCopy
    exact outside j eq.symm
  refine ⟨w, ⟨(congrArg (fun v => G.Adj v w) value).mp edge, factorW⟩, ?_⟩
  intro z properties
  apply sole z
  refine ⟨(congrArg (fun v => G.Adj v z) value).mpr properties.1, ?_⟩
  intro j same
  have factorZ : factorOf cover unique z = p.1 :=
    (congrArg (factorOf cover unique) same).trans (factorOf_vertex cover unique p.1 j)
  exact properties.2 factorZ

noncomputable def external (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) (x : V) : V :=
  (exists_unique_external cover unique girth degree x).choose

theorem external_adj (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) (x : V) :
    G.Adj x (external cover unique girth degree x) :=
  (exists_unique_external cover unique girth degree x).choose_spec.1.1

theorem external_factor_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) (x : V) :
    factorOf cover unique (external cover unique girth degree x) ≠ factorOf cover unique x :=
  (exists_unique_external cover unique girth degree x).choose_spec.1.2

theorem external_eq (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) {x y : V}
    (edge : G.Adj x y) (different : factorOf cover unique y ≠ factorOf cover unique x) :
    external cover unique girth degree x = y :=
  ((exists_unique_external cover unique girth degree x).choose_spec.2 y ⟨edge, different⟩).symm

theorem external_involutive (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) :
    Function.Involutive (external cover unique girth degree) := by
  intro x
  exact external_eq cover unique girth degree (external_adj cover unique girth degree x).symm
    (external_factor_ne cover unique girth degree x).symm

theorem external_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) (x : V) :
    external cover unique girth degree x ≠ x :=
  (G.ne_of_adj (external_adj cover unique girth degree x)).symm

noncomputable def matching (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) : Equiv.Perm V where
  toFun := external cover unique girth degree
  invFun := external cover unique girth degree
  left_inv := external_involutive cover unique girth degree
  right_inv := external_involutive cover unique girth degree

theorem matching_involutive (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) :
    Function.Involutive (matching cover unique girth degree) :=
  external_involutive cover unique girth degree

theorem matching_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) (x : V) :
    matching cover unique girth degree x ≠ x := external_ne cover unique girth degree x

theorem matching_factor_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) (x : V) :
    factorOf cover unique (matching cover unique girth degree x) ≠ factorOf cover unique x :=
  external_factor_ne cover unique girth degree x

theorem neighbors_iff (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3)
    (F : CycleFactor.Factor 10 G) (i : Fin 10) (y : V) :
    G.Adj (CycleFactor.vertex (F, i)) y ↔
      y = CycleFactor.vertex (F, i + 1) ∨ y = CycleFactor.vertex (F, i + 9) ∨
      y = matching cover unique girth degree (CycleFactor.vertex (F, i)) := by
  let C := CycleFactor.representative F
  have different : C (i + 1) ≠ C (i + 9) := by
    intro same
    have finite : ∀ i : Fin 10, i + 1 ≠ i + 9 := by decide
    exact finite i (C.injective same)
  have nextExternal : C (i + 1) ≠ external cover unique girth degree (C i) := by
    intro same
    have change := external_factor_ne cover unique girth degree (C i)
    apply change
    rw [← same]
    exact (factorOf_vertex cover unique F (i + 1)).trans (factorOf_vertex cover unique F i).symm
  have prevExternal : C (i + 9) ≠ external cover unique girth degree (C i) := by
    intro same
    have change := external_factor_ne cover unique girth degree (C i)
    apply change
    rw [← same]
    exact (factorOf_vertex cover unique F (i + 9)).trans (factorOf_vertex cover unique F i).symm
  constructor
  · intro edge
    exact cubic_neighbors degree (next_adj C i) (previous_adj C i)
      (external_adj cover unique girth degree (C i)) different nextExternal prevExternal y edge
  · rintro (rfl | rfl | rfl)
    · exact next_adj C i
    · exact previous_adj C i
    · exact external_adj cover unique girth degree (C i)

noncomputable def coordinateMatching (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) :
    Equiv.Perm (CycleFactor.Factor 10 G × Fin 10) :=
  (CycleFactor.coordinates cover unique).trans
    ((matching cover unique girth degree).trans (CycleFactor.coordinates cover unique).symm)

theorem coordinateMatching_vertex (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3)
    (p : CycleFactor.Factor 10 G × Fin 10) :
    CycleFactor.vertex (coordinateMatching cover unique girth degree p) =
      matching cover unique girth degree (CycleFactor.vertex p) :=
  (CycleFactor.coordinates cover unique).apply_symm_apply _

theorem coordinateMatching_involutive (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) :
    Function.Involutive (coordinateMatching cover unique girth degree) := by
  intro p
  apply CycleFactor.vertex_injective unique
  rw [coordinateMatching_vertex, coordinateMatching_vertex]
  exact matching_involutive cover unique girth degree (CycleFactor.vertex p)

theorem coordinateMatching_factor_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3)
    (p : CycleFactor.Factor 10 G × Fin 10) :
    (coordinateMatching cover unique girth degree p).1 ≠ p.1 := by
  have different := matching_factor_ne cover unique girth degree (CycleFactor.vertex p)
  rw [← coordinateMatching_vertex cover unique girth degree p] at different
  have left := factorOf_vertex cover unique
    (coordinateMatching cover unique girth degree p).1 (coordinateMatching cover unique girth degree p).2
  have right := factorOf_vertex cover unique p.1 p.2
  exact fun same => different (left.trans (same.trans right.symm))

theorem coordinateMatching_ne (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3)
    (p : CycleFactor.Factor 10 G × Fin 10) : coordinateMatching cover unique girth degree p ≠ p := by
  intro same
  exact coordinateMatching_factor_ne cover unique girth degree p (congrArg Prod.fst same)

theorem coordinate_neighbors_iff (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3)
    (p q : CycleFactor.Factor 10 G × Fin 10) :
    G.Adj (CycleFactor.vertex p) (CycleFactor.vertex q) ↔
      q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 + 9) ∨ q = coordinateMatching cover unique girth degree p := by
  have neighbors := neighbors_iff cover unique girth degree p.1 p.2 (CycleFactor.vertex q)
  constructor
  · intro edge
    rcases neighbors.mp edge with next | previous | matching
    · exact Or.inl (CycleFactor.vertex_injective unique next)
    · exact Or.inr (Or.inl (CycleFactor.vertex_injective unique previous))
    · exact Or.inr (Or.inr (CycleFactor.vertex_injective unique
        (matching.trans (coordinateMatching_vertex cover unique girth degree p).symm)))
  · intro cases
    apply neighbors.mpr
    rcases cases with next | previous | matching
    · exact Or.inl (congrArg CycleFactor.vertex next)
    · exact Or.inr (Or.inl (congrArg CycleFactor.vertex previous))
    · exact Or.inr (Or.inr ((congrArg CycleFactor.vertex matching).trans
        (coordinateMatching_vertex cover unique girth degree p)))

/-- The actual graph has ten-cycle coordinates and a factor-changing perfect matching. -/
theorem matching_presentation (cover : Cover G) (unique : Unique G)
    (girth : GirthTen G) (degree : ∀ v, G.degree v = 3) :
    ∃ M : Equiv.Perm (CycleFactor.Factor 10 G × Fin 10),
      Function.Involutive M ∧ (∀ p, M p ≠ p) ∧ (∀ p, (M p).1 ≠ p.1) ∧
      (∀ p q, G.Adj (CycleFactor.vertex p) (CycleFactor.vertex q) ↔
        q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 + 9) ∨ q = M p) :=
  ⟨coordinateMatching cover unique girth degree, coordinateMatching_involutive cover unique girth degree,
    coordinateMatching_ne cover unique girth degree, coordinateMatching_factor_ne cover unique girth degree,
    coordinate_neighbors_iff cover unique girth degree⟩

end Cubic
end Finite
end DecagonFactorMatching

-- Source: DecagonRingLift.lean
/-
Simple lifts of rings of vertex-disjoint decagon factors.
The cyclic-list primitive follows the R4 cycle_of_ring construction, as retained in
the checked DecagonConnections helpers. No first-return or q=1 theorem is asserted here.
-/

namespace DecagonRingLift
open SimpleGraph Function
open Fin.NatCast

def distance (p q : Fin 10) : ℕ := min (q - p).val (p - q).val

def forward (p q : Fin 10) : List (Fin 10) :=
  List.ofFn fun k : Fin ((q - p).val + 1) => p + (k.val : Fin 10)

def arc (p q : Fin 10) (long : Bool) : List (Fin 10) :=
  if (q - p).val ≤ 5 then
    if long then (forward q p).reverse else forward p q
  else if long then forward p q else (forward q p).reverse

def arcLength (p q : Fin 10) (long : Bool) : ℕ :=
  if long then 10 - distance p q else distance p q

theorem distance_pos : ∀ p q : Fin 10, p ≠ q → 1 ≤ distance p q := by decide
theorem distance_le_five : ∀ p q : Fin 10, distance p q ≤ 5 := by decide
theorem arc_nonempty : ∀ p q : Fin 10, ∀ long, arc p q long ≠ [] := by decide
theorem arc_head : ∀ p q : Fin 10, ∀ long, (arc p q long).head? = some p := by decide
theorem arc_last : ∀ p q : Fin 10, ∀ long, (arc p q long).getLast? = some q := by decide
theorem arc_nodup : ∀ p q : Fin 10, ∀ long, (arc p q long).Nodup := by decide
theorem arc_chain : ∀ p q : Fin 10, ∀ long,
    (arc p q long).IsChain (cycleGraph 10).Adj := by decide
theorem arc_length : ∀ p q : Fin 10, p ≠ q → ∀ long,
    (arc p q long).length = arcLength p q long + 1 := by decide
theorem arc_mem_entry : ∀ p q : Fin 10, ∀ long, p ∈ arc p q long := by decide
theorem arc_mem_exit : ∀ p q : Fin 10, ∀ long, q ∈ arc p q long := by decide

/-- An injective circular adjacency list gives a cycle copy with exactly that vertex range. -/
theorem cycle_of_circular_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i + 1)) := by
    have val : (i + 1 : Fin l.length).val = (i.val + 1) % l.length := by
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    by_cases inside : i.val + 1 < l.length
    · have eq : (i + 1 : Fin l.length).val = i.val + 1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem, eq] using path.getElem i.val inside
    · have last : i.val = l.length - 1 := by omega
      have start : (i + 1 : Fin l.length).val = 0 := by
        rw [val, show i.val + 1 = l.length by omega, Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem, last, start, List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i - j = 1 ∨ j - i = 1 := by
      simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm

private theorem flatten_head {V : Type*} {n : ℕ} (B : Fin (n + 1) → List V)
    (hB : B 0 ≠ []) : (List.ofFn B).flatten.head? = (B 0).head? := by
  rw [List.ofFn_succ, List.flatten_cons, List.head?_append_of_ne_nil _ hB]

private theorem flatten_last {V : Type*} {n : ℕ} (B : Fin (n + 1) → List V)
    (hB : B (Fin.last n) ≠ []) :
    (List.ofFn B).flatten.getLast? = (B (Fin.last n)).getLast? := by
  rw [List.ofFn_succ_last, List.flatten_append]
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [List.getLast?_append_of_ne_nil _ hB]

/-- Nonempty, disjoint path blocks with cyclic endpoint edges form a simple cycle.
The range statement retains every selected sector vertex for later mixed-cycle arguments. -/
theorem cycle_of_circular_blocks {V : Type*} (G : SimpleGraph V) {n : ℕ} (hn : 0 < n)
    (B : Fin n → List V) (P Q : Fin n → V)
    (hB : ∀ i, B i ≠ []) (hN : ∀ i, (B i).Nodup)
    (hD : ∀ i j, i ≠ j → List.Disjoint (B i) (B j))
    (hC : ∀ i, (B i).IsChain G.Adj)
    (hP : ∀ i, (B i).head? = some (P i))
    (hQ : ∀ i, (B i).getLast? = some (Q i))
    (hcross : ∀ i, G.Adj (Q i) (P (finRotate n i)))
    (hlarge : 3 ≤ (List.ofFn B).flatten.length) :
    ∃ C : (cycleGraph (List.ofFn B).flatten.length).Copy G,
      ∀ v, v ∈ Set.range C ↔ ∃ i, v ∈ B i := by
  cases n with
  | zero => omega
  | succ n =>
    let L := (List.ofFn B).flatten
    have hnodup : L.Nodup := by
      apply List.nodup_flatten.mpr
      constructor
      · intro l hl
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
        exact hN i
      · apply List.pairwise_ofFn.mpr
        intro i j hij
        exact hD i j (ne_of_lt hij)
    have hchain : L.IsChain G.Adj := by
      apply (List.isChain_flatten ?_).mpr
      · constructor
        · intro l hl
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          exact hC i
        · apply List.isChain_ofFn.mpr
          intro i hi x hx y hy
          rw [hQ ⟨i, by omega⟩] at hx
          rw [hP ⟨i + 1, hi⟩] at hy
          simp only [Option.mem_def, Option.some.injEq] at hx hy
          subst x
          subst y
          have hnxt : finRotate (n + 1) ⟨i, by omega⟩ = ⟨i + 1, hi⟩ := by
            apply Fin.ext
            simp only [finRotate_apply, Fin.val_add, Fin.val_one']
            rw [Nat.mod_eq_of_lt (by omega : 1 < n + 1), Nat.mod_eq_of_lt hi]
          simpa only [hnxt] using hcross ⟨i, by omega⟩
      · intro hmem
        obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
        exact hB i hi
    have hhead : L.head? = some (P 0) := (flatten_head B (hB 0)).trans (hP 0)
    have hlast : L.getLast? = some (Q (Fin.last n)) :=
      (flatten_last B (hB (Fin.last n))).trans (hQ (Fin.last n))
    have hclose (h : L ≠ []) : G.Adj (L.getLast h) (L.head h) := by
      have hq : L.getLast h = Q (Fin.last n) :=
        Option.some.inj ((List.getLast?_eq_some_getLast h).symm.trans hlast)
      have hp : L.head h = P 0 :=
        Option.some.inj ((List.head?_eq_some_head h).symm.trans hhead)
      rw [hq, hp]
      simpa only [finRotate_apply, Fin.last_add_one] using hcross (Fin.last n)
    obtain ⟨C, hRange⟩ := cycle_of_circular_list G L hlarge hnodup hchain hclose
    refine ⟨C, ?_⟩
    intro v
    rw [hRange]
    change v ∈ (List.ofFn B).flatten ↔ ∃ i, v ∈ B i
    simp only [List.mem_flatten, List.mem_ofFn]
    constructor
    · rintro ⟨l, ⟨i, rfl⟩, hv⟩
      exact ⟨i, hv⟩
    · rintro ⟨i, hv⟩
      exact ⟨B i, ⟨i, rfl⟩, hv⟩

/-- Any choice of the two arcs in every factor of an injective matching ring gives
an actual simple cycle. The copy contains every entry and has exactly the sector range.
No matching involution law is needed once the displayed cyclic matching edges are given. -/
theorem exists_cycle_of_factor_ring {F V : Type*} (G : SimpleGraph V)
    (vertex : F × Fin 10 ↪ V) (M : Equiv.Perm (F × Fin 10))
    (hfactor : ∀ s i j, (cycleGraph 10).Adj i j →
      G.Adj (vertex (s, i)) (vertex (s, j)))
    (hmatching : ∀ z, G.Adj (vertex z) (vertex (M z)))
    (r : ℕ) (hr : 3 ≤ r) (f : Fin r ↪ F) (p q : Fin r → Fin 10)
    (hport : ∀ i, p i ≠ q i)
    (hglue : ∀ i, M (f i, q i) = (f (finRotate r i), p (finRotate r i)))
    (long : Fin r → Bool) :
    ∃ C : (cycleGraph (r + ∑ i, arcLength (p i) (q i) (long i))).Copy G,
      (∀ i, vertex (f i, p i) ∈ Set.range C) ∧
      (∀ v, v ∈ Set.range C ↔
        ∃ i, ∃ k ∈ arc (p i) (q i) (long i), v = vertex (f i, k)) := by
  let B : Fin r → List V := fun i =>
    (arc (p i) (q i) (long i)).map (fun k => vertex (f i, k))
  have hB : ∀ i, B i ≠ [] := by
    intro i he
    have hlen := congrArg List.length he
    simp only [B, List.length_map, List.length_nil] at hlen
    exact arc_nonempty (p i) (q i) (long i) (List.length_eq_zero_iff.mp hlen)
  have hN : ∀ i, (B i).Nodup := by
    intro i
    apply (arc_nodup (p i) (q i) (long i)).map
    intro a b h
    exact congrArg Prod.snd (vertex.injective h)
  have hD : ∀ i j, i ≠ j → List.Disjoint (B i) (B j) := by
    intro i j hne
    apply List.disjoint_left.mpr
    intro v hi hj
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hi
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hj
    exact hne (f.injective (congrArg Prod.fst (vertex.injective (ha.trans hb.symm))))
  have hC : ∀ i, (B i).IsChain G.Adj := by
    intro i
    exact List.isChain_map_of_isChain (fun k => vertex (f i, k))
      (fun a b h => hfactor (f i) a b h) (arc_chain (p i) (q i) (long i))
  have hP : ∀ i, (B i).head? = some (vertex (f i, p i)) := by
    intro i
    simp only [B, List.head?_map, arc_head, Option.map_some]
  have hQ : ∀ i, (B i).getLast? = some (vertex (f i, q i)) := by
    intro i
    simp only [B, List.getLast?_map, arc_last, Option.map_some]
  have hcross : ∀ i, G.Adj (vertex (f i, q i))
      (vertex (f (finRotate r i), p (finRotate r i))) := by
    intro i
    simpa only [hglue i] using hmatching (f i, q i)
  have hlength : (List.ofFn B).flatten.length = r + ∑ i, arcLength (p i) (q i) (long i) := by
    simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn]
    have hlen : ∀ i, (B i).length = arcLength (p i) (q i) (long i) + 1 := by
      intro i
      simpa only [B, List.length_map] using arc_length (p i) (q i) (hport i) (long i)
    change (∑ i, (B i).length) = _
    simp_rw [hlen]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    omega
  have hlarge : 3 ≤ (List.ofFn B).flatten.length := by rw [hlength]; omega
  have h := cycle_of_circular_blocks G (by omega : 0 < r) B
    (fun i => vertex (f i, p i)) (fun i => vertex (f i, q i))
    hB hN hD hC hP hQ hcross hlarge
  rw [hlength] at h
  obtain ⟨C, hRange⟩ := h
  refine ⟨C, ?_, ?_⟩
  · intro i
    apply (hRange _).mpr
    refine ⟨i, ?_⟩
    exact List.mem_map.mpr ⟨p i, arc_mem_entry (p i) (q i) (long i), rfl⟩
  · intro v
    rw [hRange]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨k, hk, he⟩ := List.mem_map.mp hi
      exact ⟨i, k, hk, he.symm⟩
    · rintro ⟨i, k, hk, rfl⟩
      exact ⟨i, List.mem_map.mpr ⟨k, hk, rfl⟩⟩

end DecagonRingLift

-- Source: DecagonPortRigidity.lean
/- Parallel ports between different ten-cycle factors are antipodal.
The exact two-connection cycle construction is adapted from round-four
DecagonConnections, retaining its round-three cyclic-list/R4 attribution. -/
namespace DecagonPortRigidity
open SimpleGraph Function Finset DecagonFactorMatching
open scoped Classical

def distance (i j : Fin 10) : ℕ := min (j - i).val (i - j).val

def forward (i j : Fin 10) : List (Fin 10) :=
  List.ofFn fun k : Fin ((j - i).val + 1) => i + ⟨k.val % 10, Nat.mod_lt _ (by decide)⟩

def arc (i j : Fin 10) : List (Fin 10) :=
  if (j - i).val ≤ 5 then forward i j else (forward j i).reverse

theorem distance_pos : ∀ i j : Fin 10, i ≠ j → 1 ≤ distance i j := by decide
theorem distance_le_five : ∀ i j : Fin 10, distance i j ≤ 5 := by decide
theorem distance_symm : ∀ i j : Fin 10, distance i j = distance j i := by decide

theorem arc_length : ∀ i j : Fin 10, (arc i j).length = distance i j + 1 := by decide
theorem arc_nonempty : ∀ i j : Fin 10, arc i j ≠ [] := by decide
theorem arc_head : ∀ i j : Fin 10, (arc i j).head? = some i := by decide
theorem arc_last : ∀ i j : Fin 10, (arc i j).getLast? = some j := by decide
theorem arc_nodup : ∀ i j : Fin 10, (arc i j).Nodup := by decide
theorem arc_chain : ∀ i j : Fin 10, (arc i j).IsChain (cycleGraph 10).Adj := by decide

private theorem cycle_of_list {V : Type*} (G : SimpleGraph V) (l : List V)
    (large : 3 ≤ l.length) (distinct : l.Nodup) (path : l.IsChain G.Adj)
    (close : ∀ h : l ≠ [], G.Adj (l.getLast h) (l.head h)) :
    ∃ C : (cycleGraph l.length).Copy G, ∀ v, v ∈ Set.range C ↔ v ∈ l := by
  let : NeZero l.length := ⟨by omega⟩
  have pos : 1 < l.length := by omega
  have next (i : Fin l.length) : G.Adj (l.get i) (l.get (i+1)) := by
    have val : (i+1 : Fin l.length).val = (i.val+1) % l.length := by
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt pos]
    by_cases inside : i.val+1 < l.length
    · have eq : (i+1 : Fin l.length).val = i.val+1 := val.trans (Nat.mod_eq_of_lt inside)
      simpa only [List.get_eq_getElem,eq] using path.getElem i.val inside
    · have last : i.val=l.length-1 := by omega
      have start : (i+1 : Fin l.length).val = 0 := by
        rw [val,show i.val+1=l.length by omega,Nat.mod_self]
      have h := close (List.length_pos_iff.mp (by omega))
      simpa only [List.get_eq_getElem,last,start,List.head_eq_getElem,
        List.getLast_eq_getElem] using h
  have map : ∀ i j : Fin l.length, (cycleGraph l.length).Adj i j → G.Adj (l.get i) (l.get j) := by
    intro i j adj
    have diff : i-j=1 ∨ j-i=1 := by
      simpa only [Fin.ext_iff,Fin.val_one',Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
    rcases diff with h | h
    · have eq : i=j+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using (next j).symm
    · have eq : j=i+1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
      simpa only [eq] using next i
  refine ⟨⟨⟨l.get, fun {i j} h => map i j h⟩, distinct.injective_get⟩, ?_⟩
  intro v
  change (∃ i : Fin l.length, l.get i = v) ↔ v ∈ l
  exact List.mem_iff_get.symm

theorem two_connection_cycle {V : Type*} {G : SimpleGraph V} (C D : DecagonFactorMatching.Cycle G)
    (disjoint : ∀ i j, C i ≠ D j) (i k j l : Fin 10) (different : i ≠ k)
    (first : G.Adj (C i) (D j)) (second : G.Adj (C k) (D l)) :
    ∃ E : (cycleGraph (distance i k + distance j l + 2)).Copy G,
      C i ∈ Set.range E ∧ D j ∈ Set.range E := by
  let A : List V := (arc i k).map C
  let B : List V := (arc l j).map D
  have aLive : A ≠ [] := by
    intro eq
    have bad := congrArg List.length eq
    simp only [A, List.length_map, arc_length, List.length_nil] at bad
    omega
  have bLive : B ≠ [] := by
    intro eq
    have bad := congrArg List.length eq
    simp only [B, List.length_map, arc_length, List.length_nil] at bad
    omega
  have aHead : A.head? = some (C i) := by simp only [A, List.head?_map, arc_head, Option.map_some]
  have aLast : A.getLast? = some (C k) := by
    simp only [A, List.getLast?_map, arc_last, Option.map_some]
  have bHead : B.head? = some (D l) := by simp only [B, List.head?_map, arc_head, Option.map_some]
  have bLast : B.getLast? = some (D j) := by
    simp only [B, List.getLast?_map, arc_last, Option.map_some]
  have length : (A ++ B).length = distance i k + distance j l + 2 := by
    simp only [A, B, List.length_append, List.length_map, arc_length, distance_symm l j]
    omega
  have distinct : (A ++ B).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(arc_nodup i k).map C.injective, (arc_nodup l j).map D.injective, ?_⟩
    intro x memberA y memberB same
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp memberA
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp memberB
    exact disjoint a b same
  have aChain : A.IsChain G.Adj := List.isChain_map_of_isChain C
    (fun _ _ h => C.toHom.map_rel' h) (arc_chain i k)
  have bChain : B.IsChain G.Adj := List.isChain_map_of_isChain D
    (fun _ _ h => D.toHom.map_rel' h) (arc_chain l j)
  have chain : (A ++ B).IsChain G.Adj := aChain.append bChain (by
    intro x hx y hy
    rw [aLast] at hx
    rw [bHead] at hy
    simp only [Option.mem_def, Option.some.injEq] at hx hy
    subst x
    subst y
    exact second)
  have head : (A ++ B).head? = some (C i) := by
    rw [List.head?_append_of_ne_nil A aLive]
    exact aHead
  have last : (A ++ B).getLast? = some (D j) := by
    rw [List.getLast?_append_of_ne_nil A bLive]
    exact bLast
  have close (h : A ++ B ≠ []) : G.Adj ((A ++ B).getLast h) ((A ++ B).head h) := by
    have hLast : (A ++ B).getLast h = D j :=
      Option.some.inj ((List.getLast?_eq_some_getLast h).symm.trans last)
    have hHead : (A ++ B).head h = C i :=
      Option.some.inj ((List.head?_eq_some_head h).symm.trans head)
    rw [hLast, hHead]
    exact first.symm
  have large : 3 ≤ (A ++ B).length := by
    rw [length]
    have positive := distance_pos i k different
    omega
  obtain ⟨E, range⟩ := cycle_of_list G (A ++ B) large distinct chain close
  rw [← length]
  refine ⟨E, (range _).mpr ?_, (range _).mpr ?_⟩
  · exact List.mem_append_left _ (List.mem_of_mem_head? (by rw [aHead]; rfl))
  · exact List.mem_append_right _ (List.mem_of_mem_getLast? (by rw [bLast]; rfl))


theorem two_connections_antipodal {V : Type*} {G : SimpleGraph V}
    (girth : GirthTen G) (unique : Unique G)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (C D : DecagonFactorMatching.Cycle G) (disjoint : ∀ i j, C i ≠ D j)
    (i k j l : Fin 10) (different : i ≠ k)
    (first : G.Adj (C i) (D j)) (second : G.Adj (C k) (D l)) :
    k = i + 5 ∧ l = j + 5 := by
  have cycle := two_connection_cycle C D disjoint i k j l different first second
  have positive := distance_pos i k different
  have leftBound := distance_le_five i k
  have rightBound := distance_le_five j l
  have lower : 10 ≤ distance i k + distance j l + 2 := by
    by_contra bad
    obtain ⟨E, _, _⟩ := cycle
    exact girth _ (by omega) (by omega) ⟨E⟩
  have notTen : distance i k + distance j l + 2 ≠ 10 := by
    intro eq
    have lifted : ∃ E : DecagonFactorMatching.Cycle G, C i ∈ Set.range E ∧ D j ∈ Set.range E :=
      Eq.mp (congrArg (fun n => ∃ E : (cycleGraph n).Copy G,
        C i ∈ Set.range E ∧ D j ∈ Set.range E) eq) cycle
    obtain ⟨E, inC, inD⟩ := lifted
    have same := unique E C (C i) inC ⟨i, rfl⟩
    have point : D j ∈ Set.range C := same ▸ inD
    obtain ⟨a, eq⟩ := point
    exact disjoint a j eq
  have notEleven : distance i k + distance j l + 2 ≠ 11 := by
    intro eq
    have lifted : cycleGraph 11 ⊑ G := by
      obtain ⟨E, _, _⟩ := cycle
      exact eq ▸ ⟨E⟩
    exact odd 5 (by omega) lifted
  have leftFive : distance i k = 5 := by omega
  have rightFive : distance j l = 5 := by omega
  have finite : ∀ i j : Fin 10, distance i j = 5 → j = i + 5 := by decide
  exact ⟨finite i k leftFive, finite j l rightFive⟩

section Coordinates
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
theorem representatives_disjoint (unique : Unique G) (F H : CycleFactor.Factor 10 G)
    (different : F ≠ H) : ∀ i j, CycleFactor.representative F i ≠ CycleFactor.representative H j := by
  intro i j same
  have inF : CycleFactor.representative F i ∈ F.val := by
    rw [← CycleFactor.representative_support F]
    exact (CycleFactor.mem_support _ _).mpr ⟨i, rfl⟩
  have inH : CycleFactor.representative H j ∈ H.val := by
    rw [← CycleFactor.representative_support H]
    exact (CycleFactor.mem_support _ _).mpr ⟨j, rfl⟩
  exact Finset.disjoint_left.mp (CycleFactor.factor_disjoint unique F H different) inF (same.symm ▸ inH)

theorem coordinate_parallel (cover : Cover G) (unique : Unique G) (girth : GirthTen G)
    (degree : ∀ v, G.degree v = 3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (F H : CycleFactor.Factor 10 G) (p a q b : Fin 10)
    (first : coordinateMatching cover unique girth degree (F, p) = (H, q))
    (second : coordinateMatching cover unique girth degree (F, a) = (H, b))
    (different : p ≠ a) : a = p + 5 ∧ b = q + 5 := by
  have differentFactors : F ≠ H := by
    intro same
    apply coordinateMatching_factor_ne cover unique girth degree (F, p)
    exact (congrArg Prod.fst first).trans same.symm
  have edgeFirst : G.Adj (CycleFactor.vertex (F, p)) (CycleFactor.vertex (H, q)) :=
    (coordinate_neighbors_iff cover unique girth degree (F, p) (H, q)).mpr
      (Or.inr (Or.inr first.symm))
  have edgeSecond : G.Adj (CycleFactor.vertex (F, a)) (CycleFactor.vertex (H, b)) :=
    (coordinate_neighbors_iff cover unique girth degree (F, a) (H, b)).mpr
      (Or.inr (Or.inr second.symm))
  exact two_connections_antipodal girth unique odd (CycleFactor.representative F)
    (CycleFactor.representative H) (representatives_disjoint unique F H differentFactors)
    p a q b different edgeFirst edgeSecond

end Coordinates
end DecagonPortRigidity

-- Source: DecagonFirstReturn.lean
/- A first return to a decagon factor using periodic turns one, two and three.
The closing turn is unrestricted. This is a structural ring theorem. -/
namespace DecagonFirstReturn
open Function
open scoped Classical

variable {H : Type*}

def turn (t : ℕ) : Fin 10 :=
  if t % 3 = 0 then 1 else if t % 3 = 1 then 2 else 3

theorem turn_cases (t : ℕ) : turn t = 1 ∨ turn t = 2 ∨ turn t = 3 := by
  by_cases zero : t % 3 = 0
  · exact Or.inl (by simp only [turn, if_pos zero])
  · by_cases one : t % 3 = 1
    · exact Or.inr (Or.inl (by simp only [turn, if_neg zero, if_pos one]))
    · exact Or.inr (Or.inr (by simp only [turn, if_neg zero, if_neg one]))

theorem port_ne_turn (p : Fin 10) (t : ℕ) : p ≠ p + turn t := by
  have finite : ∀ p : Fin 10, p ≠ p + 1 ∧ p ≠ p + 2 ∧ p ≠ p + 3 := by decide
  rcases turn_cases t with one | two | three
  · simpa only [one] using (finite p).1
  · simpa only [two] using (finite p).2.1
  · simpa only [three] using (finite p).2.2

theorem turn_ne_five (t : ℕ) : turn t ≠ 5 := by
  rcases turn_cases t with one | two | three
  · rw [one]; decide
  · rw [two]; decide
  · rw [three]; decide

def Parallel (M : Equiv.Perm (H × Fin 10)) : Prop :=
  ∀ (F J : H) (p a q b : Fin 10), M (F, p) = (J, q) → M (F, a) = (J, b) →
    p ≠ a → a = p + 5 ∧ b = q + 5

def walk (M : Equiv.Perm (H × Fin 10)) (z : H × Fin 10) : ℕ → H × Fin 10
  | 0 => z
  | t + 1 => M ((walk M z t).1, (walk M z t).2 + turn t)

theorem walk_succ (M : Equiv.Perm (H × Fin 10)) (z : H × Fin 10) (t : ℕ) :
    walk M z (t + 1) = M ((walk M z t).1, (walk M z t).2 + turn t) := rfl

theorem walk_back (M : Equiv.Perm (H × Fin 10)) (involutive : Function.Involutive M)
    (z : H × Fin 10) (t : ℕ) :
    M (walk M z (t + 1)) = ((walk M z t).1, (walk M z t).2 + turn t) := by
  rw [walk_succ]
  exact involutive _

theorem next_factor_ne (M : Equiv.Perm (H × Fin 10))
    (factorChange : ∀ p, (M p).1 ≠ p.1) (z : H × Fin 10) (t : ℕ) :
    (walk M z (t + 1)).1 ≠ (walk M z t).1 :=
  factorChange ((walk M z t).1, (walk M z t).2 + turn t)

theorem two_step_factor_ne (M : Equiv.Perm (H × Fin 10))
    (involutive : Function.Involutive M) (parallel : Parallel M)
    (z : H × Fin 10) (t : ℕ) : (walk M z (t + 2)).1 ≠ (walk M z t).1 := by
  intro repeated
  have back : M ((walk M z (t + 1)).1, (walk M z (t + 1)).2) =
      ((walk M z t).1, (walk M z t).2 + turn t) := walk_back M involutive z t
  have forth : M ((walk M z (t + 1)).1, (walk M z (t + 1)).2 + turn (t + 1)) =
      ((walk M z t).1, (walk M z (t + 2)).2) := by
    change walk M z (t + 2) = ((walk M z t).1, (walk M z (t + 2)).2)
    exact Prod.ext repeated rfl
  have antipodal := (parallel _ _ _ _ _ _ back forth
    (port_ne_turn (walk M z (t + 1)).2 (t + 1))).1
  have same : turn (t + 1) = 5 := add_left_cancel antipodal
  exact turn_ne_five (t + 1) same

theorem exists_repeat [Fintype H] (M : Equiv.Perm (H × Fin 10)) (z : H × Fin 10) :
    ∃ b : ℕ, ∃ a : ℕ, a < b ∧ (walk M z a).1 = (walk M z b).1 := by
  let f : Fin (Fintype.card H + 1) → H := fun i => (walk M z i.val).1
  have collision : ¬ Injective f := Fintype.not_injective_of_card_lt f (by simp)
  change ¬ ∀ i j, f i = f j → i = j at collision
  push Not at collision
  obtain ⟨i, j, same, different⟩ := collision
  have values : i.val ≠ j.val := fun eq => different (Fin.ext eq)
  rcases lt_or_gt_of_ne values with less | greater
  · exact ⟨j.val, i.val, less, same⟩
  · exact ⟨i.val, j.val, greater, same.symm⟩

/-- The ring uses `finRotate` so its statement needs no external `NeZero` instance. -/
theorem exists_ring [Fintype H] (M : Equiv.Perm (H × Fin 10))
    (involutive : Function.Involutive M) (factorChange : ∀ p, (M p).1 ≠ p.1)
    (parallel : Parallel M) (z : H × Fin 10) :
    ∃ r : ℕ, 3 ≤ r ∧ ∃ phase : ℕ, ∃ f : Fin r ↪ H, ∃ p q : Fin r → Fin 10,
      (∀ i, p i ≠ q i) ∧
      (∀ i, M (f i, q i) = (f (finRotate r i), p (finRotate r i))) ∧
      (∀ i, i.val ≠ 0 → q i = p i + turn (phase + i.val)) := by
  have repeats := exists_repeat M z
  let b := Nat.find repeats
  obtain ⟨a, earlier, close⟩ := Nat.find_spec repeats
  change a < b at earlier
  change (walk M z a).1 = (walk M z b).1 at close
  have earlyInjective : ∀ u v : ℕ, u < b → v < b →
      (walk M z u).1 = (walk M z v).1 → u = v := by
    intro u v hu hv same
    rcases lt_trichotomy u v with less | equal | greater
    · exact False.elim (Nat.find_min repeats hv ⟨u, less, same⟩)
    · exact equal
    · exact False.elim (Nat.find_min repeats hu ⟨v, greater, same.symm⟩)
  have size : 3 ≤ b - a := by
    by_contra bad
    have cases : b = a + 1 ∨ b = a + 2 := by omega
    rcases cases with one | two
    · rw [one] at close
      exact next_factor_ne M factorChange z a close.symm
    · rw [two] at close
      exact two_step_factor_ne M involutive parallel z a close.symm
  let r := b - a
  have length : a + r = b := by omega
  let f : Fin r ↪ H := {
    toFun := fun i => (walk M z (a + i.val)).1
    inj' := by
      intro i j same
      have indices := earlyInjective (a + i.val) (a + j.val) (by have := i.isLt; omega)
        (by have := j.isLt; omega) same
      exact Fin.ext (by omega) }
  let p : Fin r → Fin 10 := fun i => if i.val = 0 then (walk M z b).2 else (walk M z (a + i.val)).2
  let q : Fin r → Fin 10 := fun i => (walk M z (a + i.val)).2 + turn (a + i.val)
  have closingDifferent : (walk M z b).2 ≠ (walk M z a).2 + turn a := by
    intro same
    have state : walk M z b = ((walk M z a).1, (walk M z a).2 + turn a) :=
      Prod.ext close.symm same
    have mapped := congrArg M state
    have back := walk_back M involutive z (b - 1)
    rw [show b - 1 + 1 = b by omega] at back
    rw [back, ← walk_succ] at mapped
    have factors := congrArg Prod.fst mapped
    have indices := earlyInjective (b - 1) (a + 1) (by omega) (by omega) factors
    omega
  have ports : ∀ i, p i ≠ q i := by
    intro i
    by_cases zero : i.val = 0
    · simpa only [p, q, zero, Nat.add_zero, ↓reduceIte] using closingDifferent
    · simpa only [p, q, if_neg zero] using port_ne_turn (walk M z (a + i.val)).2 (a + i.val)
  let : NeZero r := ⟨by omega⟩
  have stepValue (i : Fin r) : (finRotate r i).val = (i.val + 1) % r := by
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < r)]
  have glue : ∀ i, M (f i, q i) = (f (finRotate r i), p (finRotate r i)) := by
    intro i
    by_cases inside : i.val + 1 < r
    · have nextValue : (finRotate r i).val = i.val + 1 :=
        (stepValue i).trans (Nat.mod_eq_of_lt inside)
      have nextNonzero : (finRotate r i).val ≠ 0 := by omega
      change M ((walk M z (a + i.val)).1, (walk M z (a + i.val)).2 + turn (a + i.val)) = _
      rw [← walk_succ]
      change walk M z (a + i.val + 1) =
        ((walk M z (a + (finRotate r i).val)).1,
          if (finRotate r i).val = 0 then (walk M z b).2 else (walk M z (a + (finRotate r i).val)).2)
      rw [if_neg nextNonzero, nextValue, Nat.add_assoc]
    · have last : i.val + 1 = r := by have := i.isLt; omega
      have nextValue : (finRotate r i).val = 0 := by rw [stepValue, last, Nat.mod_self]
      change M ((walk M z (a + i.val)).1, (walk M z (a + i.val)).2 + turn (a + i.val)) = _
      rw [← walk_succ]
      change walk M z (a + i.val + 1) =
        ((walk M z (a + (finRotate r i).val)).1,
          if (finRotate r i).val = 0 then (walk M z b).2 else (walk M z (a + (finRotate r i).val)).2)
      rw [show a + i.val + 1 = b by omega, nextValue, Nat.add_zero, if_pos rfl]
      exact Prod.ext close.symm rfl
  refine ⟨r, size, a, f, p, q, ports, glue, ?_⟩
  intro i nonzero
  simp only [p, q, if_neg nonzero]

section Actual
open SimpleGraph DecagonFactorMatching
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The first-return ring is derived from the actual unique-support graph assumptions. -/
theorem exists_actual_ring (cover : Cover G) (unique : Unique G) (girth : GirthTen G)
    (degree : ∀ v, G.degree v = 3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G) (x : V) :
    ∃ r : ℕ, 3 ≤ r ∧ ∃ phase : ℕ, ∃ f : Fin r ↪ CycleFactor.Factor 10 G,
      ∃ p q : Fin r → Fin 10,
        (∀ i, p i ≠ q i) ∧
        (∀ i, coordinateMatching cover unique girth degree (f i, q i) =
          (f (finRotate r i), p (finRotate r i))) ∧
        (∀ i, i.val ≠ 0 → q i = p i + turn (phase + i.val)) := by
  apply exists_ring (coordinateMatching cover unique girth degree)
    (coordinateMatching_involutive cover unique girth degree)
    (coordinateMatching_factor_ne cover unique girth degree)
  · exact DecagonPortRigidity.coordinate_parallel cover unique girth degree odd
  · exact locate cover unique x

end Actual
end DecagonFirstReturn

-- Source: DecagonRingContradiction.lean
/- A cycle meeting two distinct factors cannot be a distinguished decagon.
Uniqueness excludes a mixed C10; girth excludes the smaller lengths.
No hypothesis forbidding C10 is used. Together these facts give the strict
length bound required by the numerical gate for a simple mixed-ring lift. -/

namespace DecagonRingContradiction
open SimpleGraph Function

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem no_ten_copy_through_distinct_factors (unique : DecagonFactorMatching.Unique G)
    (F H : CycleFactor.Factor 10 G) (hne : F ≠ H) (i j : Fin 10)
    (C : (cycleGraph 10).Copy G)
    (hF : CycleFactor.vertex (F, i) ∈ Set.range C)
    (hH : CycleFactor.vertex (H, j) ∈ Set.range C) : False := by
  have hs := unique C (CycleFactor.representative F) (CycleFactor.vertex (F, i))
    hF ⟨i, rfl⟩
  have hh : CycleFactor.vertex (H, j) ∈ Set.range (CycleFactor.representative F) := hs ▸ hH
  obtain ⟨k, hk⟩ := hh
  have he : (F, k) = (H, j) := CycleFactor.vertex_injective unique hk
  exact hne (congrArg Prod.fst he)

/-- Any simple cycle of length at least three meeting two factor supports has length >10. -/
theorem length_gt_ten_of_factor_entries (unique : DecagonFactorMatching.Unique G)
    (girth : DecagonFactorMatching.GirthTen G) {P : ℕ} (hP : 3 ≤ P)
    (C : (cycleGraph P).Copy G)
    (F H : CycleFactor.Factor 10 G) (hne : F ≠ H) (i j : Fin 10)
    (hF : CycleFactor.vertex (F, i) ∈ Set.range C)
    (hH : CycleFactor.vertex (H, j) ∈ Set.range C) : 10 < P := by
  by_contra h
  by_cases he : P = 10
  · subst P
    exact no_ten_copy_through_distinct_factors unique F H hne i j C hF hH
  · exact girth P hP (by omega) ⟨C⟩

variable [DecidableRel G.Adj]

theorem actual_matching_adj (cover : DecagonFactorMatching.Cover G) (unique : DecagonFactorMatching.Unique G)
    (girth : DecagonFactorMatching.GirthTen G) (degree : ∀ v, G.degree v = 3)
    (z : CycleFactor.Factor 10 G × Fin 10) :
    G.Adj (CycleFactor.vertex z)
      (CycleFactor.vertex (DecagonFactorMatching.coordinateMatching cover unique girth degree z)) := by
  rw [DecagonFactorMatching.coordinateMatching_vertex]
  exact DecagonFactorMatching.external_adj cover unique girth degree _

/-- The actual coordinate matching lifts every arc choice to a mixed simple cycle of length >10.
All entry vertices and the exact sector range remain available to later adapters. -/
theorem exists_mixed_cycle_of_actual_ring (cover : DecagonFactorMatching.Cover G)
    (unique : DecagonFactorMatching.Unique G) (girth : DecagonFactorMatching.GirthTen G)
    (degree : ∀ v, G.degree v = 3)
    (r : ℕ) (hr : 3 ≤ r) (f : Fin r ↪ CycleFactor.Factor 10 G)
    (p q : Fin r → Fin 10) (hport : ∀ i, p i ≠ q i)
    (hglue : ∀ i, DecagonFactorMatching.coordinateMatching cover unique girth degree (f i, q i) =
      (f (finRotate r i), p (finRotate r i)))
    (long : Fin r → Bool) :
    ∃ C : (cycleGraph (r + ∑ i, DecagonRingLift.arcLength (p i) (q i) (long i))).Copy G,
      10 < r + ∑ i, DecagonRingLift.arcLength (p i) (q i) (long i) ∧
      (∀ i, CycleFactor.vertex (f i, p i) ∈ Set.range C) ∧
      (∀ v, v ∈ Set.range C ↔ ∃ i,
        ∃ k ∈ DecagonRingLift.arc (p i) (q i) (long i), v = CycleFactor.vertex (f i, k)) := by
  let vertex : CycleFactor.Factor 10 G × Fin 10 ↪ V :=
    ⟨CycleFactor.vertex, CycleFactor.vertex_injective unique⟩
  have hfactor : ∀ s i j, (cycleGraph 10).Adj i j →
      G.Adj (vertex (s, i)) (vertex (s, j)) := by
    intro s i j h
    exact (CycleFactor.representative s).toHom.map_rel' h
  obtain ⟨C, hEntry, hRange⟩ := DecagonRingLift.exists_cycle_of_factor_ring G vertex
    (DecagonFactorMatching.coordinateMatching cover unique girth degree) hfactor
    (actual_matching_adj cover unique girth degree) r hr f p q hport hglue long
  have hne : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ := by
    intro h
    have he := congrArg Fin.val (f.injective h)
    change (0 : ℕ) = 1 at he
    omega
  have hlen := length_gt_ten_of_factor_entries unique girth (by omega) C
    (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) hne (p ⟨0, by omega⟩) (p ⟨1, by omega⟩)
    (hEntry ⟨0, by omega⟩) (hEntry ⟨1, by omega⟩)
  exact ⟨C, hlen, hEntry, hRange⟩

end DecagonRingContradiction

-- Source: Decagon234.lean
/- A proposed arithmetic gate for first returns in unique-decagon factors.
This file asserts no graph existence or cycle theorem. -/

namespace Decagon234

def Bounded (a b d n : ℕ) : Prop :=
  ∃ x ≤ a, ∃ y ≤ b, ∃ z ≤ d, n = 2*x + 3*y + 4*z

theorem bounded_mono {a b d a' b' d' n : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hd : d ≤ d')
    (h : Bounded a b d n) : Bounded a' b' d' n := by
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := h
  exact ⟨x,hx.trans ha,y,hy.trans hb,z,hz.trans hd,he⟩

private theorem base_table : ∀ n : Fin 6,
    ∃ x : Fin 2, ∃ y : Fin 2, ∃ z : Fin 2,
      n.val + 2 = 2*x.val + 3*y.val + 4*z.val := by decide

/-- With at least one of each defect, only the two extreme unit gaps remain. -/
theorem bounded_interval (a b d n : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d)
    (hn : 2 ≤ n) (hn' : n + 2 ≤ 2*a+3*b+4*d) : Bounded a b d n := by
  have main : ∀ s : ℕ, ∀ a b d n : ℕ, a+b+d=s → 1≤a → 1≤b → 1≤d →
      2≤n → n+2≤2*a+3*b+4*d → Bounded a b d n := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b d n hs ha hb hd hn hn'
      by_cases hda : 2 ≤ a
      · by_cases hprev : n+2 ≤ 2*(a-1)+3*b+4*d
        · exact bounded_mono (by omega) le_rfl le_rfl
            (ih ((a-1)+b+d) (by omega) (a-1) b d n rfl (by omega) hb hd hn hprev)
        · obtain ⟨x,hx,y,hy,z,hz,he⟩ :=
            ih ((a-1)+b+d) (by omega) (a-1) b d (n-2) rfl (by omega) hb hd
              (by omega) (by omega)
          exact ⟨x+1,by omega,y,hy,z,hz,by omega⟩
      · have ha1 : a=1 := by omega
        subst a
        by_cases hdb : 2 ≤ b
        · by_cases hprev : n+2 ≤ 2+3*(b-1)+4*d
          · exact bounded_mono le_rfl (by omega) le_rfl
              (ih (1+(b-1)+d) (by omega) 1 (b-1) d n rfl (by omega) (by omega) hd hn hprev)
          · obtain ⟨x,hx,y,hy,z,hz,he⟩ :=
              ih (1+(b-1)+d) (by omega) 1 (b-1) d (n-3) rfl (by omega) (by omega) hd
                (by omega) (by omega)
            exact ⟨x,hx,y+1,by omega,z,hz,by omega⟩
        · have hb1 : b=1 := by omega
          subst b
          by_cases hdd : 2 ≤ d
          · by_cases hprev : n+2 ≤ 2+3+4*(d-1)
            · exact bounded_mono le_rfl le_rfl (by omega)
                (ih (1+1+(d-1)) (by omega) 1 1 (d-1) n rfl (by omega) (by omega)
                  (by omega) hn hprev)
            · obtain ⟨x,hx,y,hy,z,hz,he⟩ :=
                ih (1+1+(d-1)) (by omega) 1 1 (d-1) (n-4) rfl (by omega) (by omega)
                  (by omega) (by omega) (by omega)
              exact ⟨x,hx,y,hy,z+1,by omega,by omega⟩
          · have hd1 : d=1 := by omega
            subst d
            obtain ⟨x,y,z,he⟩ := base_table ⟨n-2,by omega⟩
            change n-2+2 = 2*x.val+3*y.val+4*z.val at he
            exact ⟨x.val,by omega,y.val,by omega,z.val,by omega,by omega⟩
  exact main (a+b+d) a b d n rfl ha hb hd hn hn'

/-- A power of two lies in every positive half-open doubling interval. -/
theorem dyadic_in_doubling_interval (n : ℕ) (hn : 0<n) :
    ∃ k : ℕ, n ≤ 2^k ∧ 2^k < 2*n := by
  by_cases hn1 : n=1
  · subst n; exact ⟨0,by decide,by decide⟩
  let k := Nat.clog 2 n
  have hk : 0<k := Nat.clog_pos (by decide) (by omega)
  have hlo : n≤2^k := Nat.le_pow_clog (by decide) n
  have hp : 2^(k-1)<n := Nat.pow_pred_clog_lt_self (by decide) (by omega)
  refine ⟨k,hlo,?_⟩
  have he : k=(k-1)+1 := by omega
  calc
    2^k = 2^(k-1)*2 := by rw [he,pow_succ,Nat.add_sub_cancel]
    _ < 2*n := by omega

def Lift (r a b d c P : ℕ) : Prop :=
  ∃ x≤a, ∃ y≤b, ∃ z≤d, ∃ e : Bool,
    P = 6*r-(2*a+3*b+4*d+c)+2*(2*x+3*y+4*z+(if e then c else 0))

/-- An unrestricted closing defect is harmless for a long balanced 2/3/4 block. -/
theorem large_gate (r a b d c : ℕ) (hr : 8≤r)
    (habd : a+b+d+1=r) (ha : 1≤a) (hb : 1≤b) (hd : 1≤d)
    (hD : 3*r-4 ≤ 2*a+3*b+4*d) (hc : c≤4)
    (heven : Even (6*r-(2*a+3*b+4*d+c))) :
    ∃ k : ℕ, 4≤k ∧ Lift r a b d c (2^k) := by
  let D := 2*a+3*b+4*d
  let m := 6*r-(D+c)
  have hDupper : D+c ≤ 6*r := by dsimp [D]; omega
  have hm : 6*r = m+(D+c) := by dsimp [m]; omega
  have hmlo : 2*r ≤ m := by dsimp [D] at *; omega
  obtain ⟨k,hlo,hhi⟩ := dyadic_in_doubling_interval (m+4) (by omega)
  have hk : 4≤k := by
    by_contra hn
    have hkp : k≤3 := by omega
    have hp := Nat.pow_le_pow_right (by decide : 0<2) hkp
    norm_num at hp
    omega
  have hpow2 : ∃ t : ℕ, 2^k=2*t := by
    refine ⟨2^(k-1),?_⟩
    have he : k=(k-1)+1 := by omega
    have hh := congrArg (fun n : ℕ => 2^n) he
    rw [pow_succ] at hh
    omega
  obtain ⟨t,ht⟩ := hpow2
  obtain ⟨u,hu⟩ := heven
  change m = u+u at hu
  have hbound : m+12≤2*D := by dsimp [D] at *; omega
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := bounded_interval a b d (t-u) ha hb hd
    (by omega) (by dsimp [D] at *; omega)
  refine ⟨k,hk,x,hx,y,hy,z,hz,false,?_⟩
  simp only [Bool.false_eq_true,if_false]
  dsimp [m,D] at *
  omega

def Balanced (a b d : ℕ) : Prop :=
  a≤b+1 ∧ b≤a+1 ∧ a≤d+1 ∧ d≤a+1 ∧ b≤d+1 ∧ d≤b+1

def SmallLift (r a b d c P : ℕ) : Prop :=
  ∃ x : Fin 3, x.val≤a ∧ ∃ y : Fin 3, y.val≤b ∧ ∃ z : Fin 3, z.val≤d ∧ ∃ e : Bool,
    P = 6*r-(2*a+3*b+4*d+c)+2*(2*x.val+3*y.val+4*z.val+(if e then c else 0))

instance (r a b d c P : ℕ) : Decidable (SmallLift r a b d c P) := by
  unfold SmallLift
  infer_instance

theorem SmallLift.to_lift {r a b d c P : ℕ} (h : SmallLift r a b d c P) :
    Lift r a b d c P := by
  obtain ⟨x,hx,y,hy,z,hz,e,he⟩ := h
  exact ⟨x.val,hx,y.val,hy,z.val,hz,e,he⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Every balanced small-return count and every closing defect is checked in the kernel. -/
theorem small_ledger : ∀ rr : Fin 5, ∀ a b d : Fin 3, ∀ c : Fin 5,
    let r := rr.val+3
    a.val+b.val+d.val+1=r →
    a.val≤b.val+1 → b.val≤a.val+1 →
    a.val≤d.val+1 → d.val≤a.val+1 →
    b.val≤d.val+1 → d.val≤b.val+1 →
    (6*r-(2*a.val+3*b.val+4*d.val+c.val))%2=0 →
      6*r-(2*a.val+3*b.val+4*d.val+c.val)≤10 ∨
      SmallLift r a.val b.val d.val c.val 16 ∨ SmallLift r a.val b.val d.val c.val 32 := by
  decide

/-- Complete numerical gate for balanced period-three decagon returns.
The left alternative contradicts the separate girth/unique-support mixed-cycle bound. -/
theorem numerical_gate (r a b d c : ℕ) (hr : 3≤r)
    (habd : a+b+d+1=r) (hbal : Balanced a b d) (hc : c≤4)
    (heven : Even (6*r-(2*a+3*b+4*d+c))) :
    6*r-(2*a+3*b+4*d+c)≤10 ∨ ∃ k : ℕ, 4≤k ∧ Lift r a b d c (2^k) := by
  obtain ⟨hab,hba,had,hda,hbd,hdb⟩ := hbal
  by_cases hlarge : 8≤r
  · right
    exact large_gate r a b d c hlarge habd (by omega) (by omega) (by omega)
      (by omega) hc heven
  · have ha : a<3 := by omega
    have hb : b<3 := by omega
    have hd : d<3 := by omega
    have hh := small_ledger ⟨r-3,by omega⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨d,hd⟩ ⟨c,by omega⟩
    dsimp only at hh
    rw [Nat.sub_add_cancel hr] at hh
    rcases hh habd hab hba had hda hbd hdb (Nat.even_iff.mp heven) with hshort | h16 | h32
    · exact Or.inl hshort
    · exact Or.inr ⟨4,by decide,by simpa using h16.to_lift⟩
    · exact Or.inr ⟨5,by decide,by simpa using h32.to_lift⟩


end Decagon234

-- Source: DecagonSectorCounts.lean
namespace DecagonSectorCounts
open Finset

def sectors (r phase residue : ℕ) : Finset (Fin r) :=
  univ.filter fun i => i.val ≠ 0 ∧ (phase+i.val)%3=residue

lemma sectors_disjoint (r phase j k : ℕ) (hne : j≠k) :
    Disjoint (sectors r phase j) (sectors r phase k) := by
  apply disjoint_left.mpr
  intro i hi hj
  simp only [sectors,mem_filter,mem_univ,true_and] at hi hj
  omega

lemma zero_not_mem (r phase residue : ℕ) [NeZero r] :
    (0 : Fin r) ∉ sectors r phase residue := by simp [sectors]

lemma sectors_union (r phase : ℕ) [NeZero r] :
    sectors r phase 2 ∪ sectors r phase 1 ∪ sectors r phase 0 = univ.erase 0 := by
  ext i
  have hz : i ≠ (0 : Fin r) ↔ i.val ≠ 0 := by
    constructor
    · intro hi he
      apply hi
      exact Fin.ext (by simpa only [Fin.val_zero] using he)
    · intro hi he
      exact hi (by simpa only [Fin.val_zero] using congrArg (fun k : Fin r => k.val) he)
  simp only [mem_union,sectors,mem_filter,mem_univ,true_and,mem_erase,and_true,hz]
  have hm := Nat.mod_lt (phase+i.val) (by decide : 0<3)
  omega

lemma counts_add (r phase : ℕ) [NeZero r] :
    (sectors r phase 2).card+(sectors r phase 1).card+(sectors r phase 0).card+1=r := by
  have hc := congrArg Finset.card (sectors_union r phase)
  rw [card_union_of_disjoint (disjoint_union_left.mpr
        ⟨sectors_disjoint r phase 2 0 (by decide),sectors_disjoint r phase 1 0 (by decide)⟩),
      card_union_of_disjoint (sectors_disjoint r phase 2 1 (by decide)),
      card_erase_of_mem (mem_univ (0 : Fin r)),card_univ,Fintype.card_fin] at hc
  have hr := NeZero.pos r
  omega

/-- Each residue occurs either q or q+1 times in an interval of length 3q+s. -/
lemma count_bounds (r phase residue : ℕ) [NeZero r] (hres : residue<3) :
    (r-1)/3 ≤ (sectors r phase residue).card ∧
      (sectors r phase residue).card ≤ (r-1)/3+1 := by
  let S := sectors r phase residue
  let q := (r-1)/3
  have hr := NeZero.pos r
  have hoff : ∃ e : Fin 3, (phase+(e.val+1))%3=residue := by
    refine ⟨⟨(residue+3-(phase+1)%3)%3,Nat.mod_lt _ (by decide)⟩,?_⟩
    dsimp only
    omega
  obtain ⟨e,he⟩ := hoff
  let low : Fin q → {i : Fin r // i∈S} := fun j =>
    ⟨⟨3*j.val+e.val+1,by dsimp [q] at *; omega⟩,by
      simp only [S,sectors,mem_filter,mem_univ,true_and]
      constructor
      · omega
      · omega⟩
  have lowInj : Function.Injective low := by
    intro i j hij
    have hval := congrArg (fun k : {i : Fin r // i∈S} => k.val.val) hij
    dsimp only [low] at hval
    exact Fin.ext (by omega)
  have hlo := Fintype.card_le_of_injective low lowInj
  have lower : q≤S.card := by simpa only [Fintype.card_fin,Fintype.card_coe] using hlo
  let high : {i : Fin r // i∈S} → Fin (q+1) := fun i =>
    ⟨(i.val.val-1)/3,by
      have hival := i.val.isLt
      have himem := i.property
      simp only [S,sectors,mem_filter,mem_univ,true_and] at himem
      dsimp [q]
      omega⟩
  have highInj : Function.Injective high := by
    intro i j hij
    have hval := congrArg Fin.val hij
    have hi := i.property
    have hj := j.property
    simp only [S,sectors,mem_filter,mem_univ,true_and] at hi hj
    dsimp only [high] at hval
    apply Subtype.ext
    apply Fin.ext
    omega
  have hhi := Fintype.card_le_of_injective high highInj
  have upper : S.card≤q+1 := by simpa only [Fintype.card_fin,Fintype.card_coe] using hhi
  exact ⟨lower,upper⟩

lemma counts_balanced (r phase : ℕ) [NeZero r] :
    Decagon234.Balanced (sectors r phase 2).card (sectors r phase 1).card
      (sectors r phase 0).card := by
  have h2 := count_bounds r phase 2 (by decide)
  have h1 := count_bounds r phase 1 (by decide)
  have h0 := count_bounds r phase 0 (by decide)
  unfold Decagon234.Balanced
  omega

lemma sum_partition (r phase : ℕ) [NeZero r] (f : Fin r → ℕ) :
    ∑ i, f i = f 0+(∑ i∈sectors r phase 2,f i)+(∑ i∈sectors r phase 1,f i)+
      ∑ i∈sectors r phase 0,f i := by
  have hsplit : (univ : Finset (Fin r)) =
      insert 0 (sectors r phase 2 ∪ sectors r phase 1 ∪ sectors r phase 0) := by
    rw [sectors_union,insert_erase (mem_univ (0 : Fin r))]
  rw [hsplit,sum_insert (by simp [zero_not_mem]),
      sum_union (disjoint_union_left.mpr
        ⟨sectors_disjoint r phase 2 0 (by decide),sectors_disjoint r phase 1 0 (by decide)⟩),
      sum_union (sectors_disjoint r phase 2 1 (by decide))]
  omega

end DecagonSectorCounts

-- Source: DecagonFiniteSelections.lean
namespace DecagonFiniteSelections
open Finset

/-- Independent bounded selections from two disjoint sector classes, plus
an independent Boolean choice at a distinguished closing sector. -/
theorem exists_choice_two {I : Type*} (A B : Finset I) (z : I)
    (hzA : z ∉ A) (hzB : z ∉ B) (hAB : Disjoint A B)
    (x y : ℕ) (hx : x ≤ A.card) (hy : y ≤ B.card) (closing : Bool) :
    ∃ choice : I → Bool, choice z = closing ∧
      (A.filter fun i => choice i = true).card = x ∧
      (B.filter fun i => choice i = true).card = y := by
  classical
  obtain ⟨X, hXA, hX⟩ := exists_subset_card_eq hx
  obtain ⟨Y, hYB, hY⟩ := exists_subset_card_eq hy
  let choice : I → Bool := fun i => if i = z then closing else decide (i ∈ X ∨ i ∈ Y)
  have hAX : A.filter (fun i => choice i = true) = X := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiA, hiC⟩ := mem_filter.mp hi
      have hiz : i ≠ z := fun he => hzA (he ▸ hiA)
      have hiXY : i ∈ X ∨ i ∈ Y := by simpa only [choice, if_neg hiz, decide_eq_true_eq] using hiC
      rcases hiXY with hiX | hiY
      · exact hiX
      · exact False.elim (disjoint_left.mp hAB hiA (hYB hiY))
    · intro hiX
      have hiA := hXA hiX
      have hiz : i ≠ z := fun he => hzA (he ▸ hiA)
      exact mem_filter.mpr ⟨hiA, by simp [choice, hiz, hiX]⟩
  have hBY : B.filter (fun i => choice i = true) = Y := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiB, hiC⟩ := mem_filter.mp hi
      have hiz : i ≠ z := fun he => hzB (he ▸ hiB)
      have hiXY : i ∈ X ∨ i ∈ Y := by simpa only [choice, if_neg hiz, decide_eq_true_eq] using hiC
      rcases hiXY with hiX | hiY
      · exact False.elim (disjoint_left.mp hAB (hXA hiX) hiB)
      · exact hiY
    · intro hiY
      have hiB := hYB hiY
      have hiz : i ≠ z := fun he => hzB (he ▸ hiB)
      exact mem_filter.mpr ⟨hiB, by simp [choice, hiz, hiY]⟩
  refine ⟨choice, by simp [choice], ?_, ?_⟩
  · simpa only [hAX] using hX
  · simpa only [hBY] using hY

/-- Three disjoint defect classes can be selected independently, together with
one independent closing choice. -/
theorem exists_choice {I : Type*} (A B C : Finset I) (z : I)
    (hzA : z∉A) (hzB : z∉B) (hzC : z∉C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (x y w : ℕ) (hx : x≤A.card) (hy : y≤B.card) (hw : w≤C.card) (closing : Bool) :
    ∃ choice : I → Bool, choice z=closing ∧
      (A.filter fun i => choice i=true).card=x ∧
      (B.filter fun i => choice i=true).card=y ∧
      (C.filter fun i => choice i=true).card=w := by
  classical
  obtain ⟨old,hclose,hx',hy'⟩ := exists_choice_two A B z hzA hzB hAB x y hx hy closing
  obtain ⟨Z,hZC,hZ⟩ := exists_subset_card_eq hw
  let choice : I → Bool := fun i => if i∈C then decide (i∈Z) else old i
  have hA : A.filter (fun i => choice i=true) = A.filter (fun i => old i=true) := by
    apply filter_congr
    intro i hi
    have hn : i∉C := fun hc => disjoint_left.mp hAC hi hc
    simp only [choice,if_neg hn]
  have hB : B.filter (fun i => choice i=true) = B.filter (fun i => old i=true) := by
    apply filter_congr
    intro i hi
    have hn : i∉C := fun hc => disjoint_left.mp hBC hi hc
    simp only [choice,if_neg hn]
  have hC : C.filter (fun i => choice i=true) = Z := by
    ext i
    constructor
    · intro hi
      obtain ⟨hiC,hic⟩ := mem_filter.mp hi
      simpa only [choice,if_pos hiC,decide_eq_true_eq] using hic
    · intro hiZ
      have hiC := hZC hiZ
      exact mem_filter.mpr ⟨hiC,by simp [choice,hiC,hiZ]⟩
  exact ⟨choice,by simpa only [choice,if_neg hzC] using hclose,
    hA ▸ hx',hB ▸ hy',hC ▸ hZ⟩

end DecagonFiniteSelections

-- Source: DecagonRingLength.lean
/- Exact lengths and independent arc selections for decagon-factor rings.
The period-three choice of turns is new to this decagon arithmetic port.
The first-return assembly follows the verified round-four dodecagon proof. -/

namespace DecagonRingLength
open Finset DecagonRingLift

def defect (p q : Fin 10) : ℕ := 5-distance p q
def baseLength {r : ℕ} (p q : Fin r → Fin 10) : ℕ := r+∑i,distance (p i) (q i)
def liftLength {r : ℕ} (p q : Fin r → Fin 10) (choice : Fin r → Bool) : ℕ :=
  r+∑i,arcLength (p i) (q i) (choice i)

lemma distance_one : ∀p : Fin 10,distance p (p+1)=1 := by decide
lemma distance_two : ∀p : Fin 10,distance p (p+2)=2 := by decide
lemma distance_three : ∀p : Fin 10,distance p (p+3)=3 := by decide
lemma arc_formula : ∀p q : Fin 10,∀choice : Bool,
    arcLength p q choice=distance p q+2*(if choice then defect p q else 0) := by decide

lemma defect_two {r phase : ℕ} (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    {i : Fin r} (hi : i∈DecagonSectorCounts.sectors r phase 2) : defect (p i) (q i)=2 := by
  obtain ⟨hn,hp⟩ := (mem_filter.mp hi).2
  have hp0 : (phase+i.val)%3≠0 := by omega
  have hp1 : (phase+i.val)%3≠1 := by omega
  rw [control i hn,DecagonFirstReturn.turn,if_neg hp0,if_neg hp1,defect,distance_three]

lemma defect_three {r phase : ℕ} (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    {i : Fin r} (hi : i∈DecagonSectorCounts.sectors r phase 1) : defect (p i) (q i)=3 := by
  obtain ⟨hn,hp⟩ := (mem_filter.mp hi).2
  have hp0 : (phase+i.val)%3≠0 := by omega
  rw [control i hn,DecagonFirstReturn.turn,if_neg hp0,if_pos hp,defect,distance_two]

lemma defect_four {r phase : ℕ} (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    {i : Fin r} (hi : i∈DecagonSectorCounts.sectors r phase 0) : defect (p i) (q i)=4 := by
  obtain ⟨hn,hp⟩ := (mem_filter.mp hi).2
  rw [control i hn,DecagonFirstReturn.turn,if_pos hp,defect,distance_one]

lemma closing_bound {r : ℕ} [NeZero r] (p q : Fin r → Fin 10) (ports : ∀i,p i≠q i) :
    defect (p 0) (q 0)≤4 := by
  have hp := distance_pos (p 0) (q 0) (ports 0)
  unfold defect
  omega

lemma defect_sum {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val)) :
    (∑i,defect (p i) (q i))=
      2*(DecagonSectorCounts.sectors r phase 2).card+
      3*(DecagonSectorCounts.sectors r phase 1).card+
      4*(DecagonSectorCounts.sectors r phase 0).card+defect (p 0) (q 0) := by
  rw [DecagonSectorCounts.sum_partition r phase]
  have htwo : (∑i∈DecagonSectorCounts.sectors r phase 2,defect (p i) (q i))=
      2*(DecagonSectorCounts.sectors r phase 2).card := by
    calc _=∑_i∈DecagonSectorCounts.sectors r phase 2,2 :=
        sum_congr rfl (fun i hi => defect_two p q control hi)
      _=_ := by simp [mul_comm]
  have hthree : (∑i∈DecagonSectorCounts.sectors r phase 1,defect (p i) (q i))=
      3*(DecagonSectorCounts.sectors r phase 1).card := by
    calc _=∑_i∈DecagonSectorCounts.sectors r phase 1,3 :=
        sum_congr rfl (fun i hi => defect_three p q control hi)
      _=_ := by simp [mul_comm]
  have hfour : (∑i∈DecagonSectorCounts.sectors r phase 0,defect (p i) (q i))=
      4*(DecagonSectorCounts.sectors r phase 0).card := by
    calc _=∑_i∈DecagonSectorCounts.sectors r phase 0,4 :=
        sum_congr rfl (fun i hi => defect_four p q control hi)
      _=_ := by simp [mul_comm]
  omega

lemma base_formula {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val)) :
    baseLength p q=6*r-(2*(DecagonSectorCounts.sectors r phase 2).card+
      3*(DecagonSectorCounts.sectors r phase 1).card+
      4*(DecagonSectorCounts.sectors r phase 0).card+defect (p 0) (q 0)) := by
  have hp : ∀i,distance (p i) (q i)+defect (p i) (q i)=5 := by
    intro i
    unfold defect
    have hd := distance_le_five (p i) (q i)
    omega
  have hs : (∑i,distance (p i) (q i))+(∑i,defect (p i) (q i))=5*r := by
    rw [←sum_add_distrib]
    simp only [hp,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm]
  have hd := defect_sum p q control
  unfold baseLength
  omega

private lemma selected_const {I : Type*} [DecidableEq I] (A : Finset I)
    (f : I → ℕ) (choice : I → Bool) (k : ℕ) (hf : ∀i∈A,f i=k) :
    (∑i∈A,if choice i then f i else 0)=k*(A.filter fun i => choice i=true).card := by
  calc
    _=(∑i∈A,if choice i then k else 0) := by
      apply sum_congr rfl
      intro i hi
      rw [hf i hi]
    _=_ := by simp [Finset.sum_ite,mul_comm]

lemma selected_defect_sum {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    (choice : Fin r → Bool) :
    (∑i,if choice i then defect (p i) (q i) else 0)=
      2*((DecagonSectorCounts.sectors r phase 2).filter fun i => choice i=true).card+
      3*((DecagonSectorCounts.sectors r phase 1).filter fun i => choice i=true).card+
      4*((DecagonSectorCounts.sectors r phase 0).filter fun i => choice i=true).card+
      (if choice 0 then defect (p 0) (q 0) else 0) := by
  rw [DecagonSectorCounts.sum_partition r phase]
  have htwo := selected_const (DecagonSectorCounts.sectors r phase 2)
    (fun i => defect (p i) (q i)) choice 2 (fun _ hi => defect_two p q control hi)
  have hthree := selected_const (DecagonSectorCounts.sectors r phase 1)
    (fun i => defect (p i) (q i)) choice 3 (fun _ hi => defect_three p q control hi)
  have hfour := selected_const (DecagonSectorCounts.sectors r phase 0)
    (fun i => defect (p i) (q i)) choice 4 (fun _ hi => defect_four p q control hi)
  omega

lemma choice_formula {r phase : ℕ} [NeZero r] (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    (choice : Fin r → Bool) :
    liftLength p q choice=baseLength p q+
      2*(2*((DecagonSectorCounts.sectors r phase 2).filter fun i => choice i=true).card+
        3*((DecagonSectorCounts.sectors r phase 1).filter fun i => choice i=true).card+
        4*((DecagonSectorCounts.sectors r phase 0).filter fun i => choice i=true).card+
        (if choice 0 then defect (p 0) (q 0) else 0)) := by
  have hs : (∑i,arcLength (p i) (q i) (choice i))=
      (∑i,distance (p i) (q i))+2*(∑i,if choice i then defect (p i) (q i) else 0) := by
    simp_rw [arc_formula]
    rw [sum_add_distrib,←mul_sum]
  unfold liftLength baseLength
  rw [hs,selected_defect_sum p q control choice]
  omega

/-- Every bounded arithmetic lift has actual independent arc choices on the ring. -/
theorem realize_numerical_lift {r phase P : ℕ} [NeZero r] (p q : Fin r → Fin 10)
    (control : ∀i,i.val≠0 → q i=p i+DecagonFirstReturn.turn (phase+i.val))
    (hnum : Decagon234.Lift r (DecagonSectorCounts.sectors r phase 2).card
      (DecagonSectorCounts.sectors r phase 1).card (DecagonSectorCounts.sectors r phase 0).card
      (defect (p 0) (q 0)) P) : ∃choice : Fin r → Bool,liftLength p q choice=P := by
  obtain ⟨x,hx,y,hy,z,hz,e,he⟩ := hnum
  obtain ⟨choice,hclose,htwo,hthree,hfour⟩ := DecagonFiniteSelections.exists_choice
    (DecagonSectorCounts.sectors r phase 2) (DecagonSectorCounts.sectors r phase 1)
    (DecagonSectorCounts.sectors r phase 0) (0 : Fin r)
    (DecagonSectorCounts.zero_not_mem r phase 2) (DecagonSectorCounts.zero_not_mem r phase 1)
    (DecagonSectorCounts.zero_not_mem r phase 0)
    (DecagonSectorCounts.sectors_disjoint r phase 2 1 (by decide))
    (DecagonSectorCounts.sectors_disjoint r phase 2 0 (by decide))
    (DecagonSectorCounts.sectors_disjoint r phase 1 0 (by decide)) x y z hx hy hz e
  refine ⟨choice,?_⟩
  rw [choice_formula p q control choice,htwo,hthree,hfour,hclose,base_formula p q control]
  exact he.symm

end DecagonRingLength

-- Source: DecagonQ1Dyadic.lean
/- Unique decagon supports force a power-of-two cycle.
The factor matching and first-return mechanism extend the earlier checked
unique-dodecagon argument, which credits Jonas Jakob Gebendorfer.
The period-three turn schedule and bounded 2/3/4 arithmetic close this case. -/

namespace DecagonQ1Dyadic
open SimpleGraph DecagonFactorMatching

lemma even_of_copy {V : Type*} {G : SimpleGraph V}
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G)
    {P : ℕ} (hP : 3 ≤ P) (C : (cycleGraph P).Copy G) : Even P := by
  by_contra hn
  obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hn
  have heq : P = 2*t+1 := by omega
  apply odd t (by omega)
  exact heq ▸ (show cycleGraph P ⊑ G from ⟨C⟩)

/-- The full finite cubic unique-decagon-support case. -/
theorem exists_dyadic_cycle {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (cover : Cover G) (unique : Unique G) (girth : GirthTen G)
    (degree : ∀ v, G.degree v = 3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G) (x : V) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G := by
  obtain ⟨r, hr, phase, f, p, q, hport, hglue, hcontrol⟩ :=
    DecagonFirstReturn.exists_actual_ring cover unique girth degree odd x
  let : NeZero r := ⟨by omega⟩
  let a := (DecagonSectorCounts.sectors r phase 2).card
  let b := (DecagonSectorCounts.sectors r phase 1).card
  let d := (DecagonSectorCounts.sectors r phase 0).card
  let c := DecagonRingLength.defect (p 0) (q 0)
  let m := 6*r-(2*a+3*b+4*d+c)
  have hbase : DecagonRingLength.baseLength p q = m :=
    DecagonRingLength.base_formula p q hcontrol
  have habd : a+b+d+1=r := DecagonSectorCounts.counts_add r phase
  have hbal : Decagon234.Balanced a b d := DecagonSectorCounts.counts_balanced r phase
  have hc : c ≤ 4 := DecagonRingLength.closing_bound p q hport
  obtain ⟨C0, hbig0, _, _⟩ :=
    DecagonRingContradiction.exists_mixed_cycle_of_actual_ring
      cover unique girth degree r hr f p q hport hglue (fun _ => false)
  have hfalse : (r + ∑ i, DecagonRingLift.arcLength (p i) (q i) false) = m := by
    calc
      _ = DecagonRingLength.baseLength p q := by
        simp [DecagonRingLength.baseLength, DecagonRingLift.arcLength]
      _ = m := hbase
  have hmBig : 10 < m := hfalse ▸ hbig0
  have hpar : Even m := hfalse ▸ even_of_copy odd (by omega) C0
  rcases Decagon234.numerical_gate r a b d c hr habd hbal hc hpar with hshort | hdyadic
  · change m ≤ 10 at hshort
    omega
  · obtain ⟨k, hk, hnum⟩ := hdyadic
    obtain ⟨choice, hchoice⟩ := DecagonRingLength.realize_numerical_lift p q hcontrol hnum
    obtain ⟨C, _, _, _⟩ :=
      DecagonRingContradiction.exists_mixed_cycle_of_actual_ring
        cover unique girth degree r hr f p q hport hglue choice
    refine ⟨k, by omega, ?_⟩
    have hC : cycleGraph (DecagonRingLength.liftLength p q choice) ⊑ G := ⟨C⟩
    exact hchoice ▸ hC

/-- Explicit short-cycle version, with no assumption excluding C10 itself. -/
theorem exists_dyadic_of_forbidden {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (cover : Cover G) (unique : Unique G) (degree : ∀ v, G.degree v = 3)
    (odd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2*m+1) ⊑ G)
    (four : ¬ cycleGraph 4 ⊑ G) (six : ¬ cycleGraph 6 ⊑ G)
    (eight : ¬ cycleGraph 8 ⊑ G) (x : V) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ G :=
  exists_dyadic_cycle cover unique (girth_of_forbidden odd four six eight) degree odd x

end DecagonQ1Dyadic

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1_H1_R2.H1 := by
  intro V G _ _ x cover unique degree odd four six eight
  exact DecagonQ1Dyadic.exists_dyadic_of_forbidden
    cover unique degree odd four six eight x
