import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1
import Mathlib

-- Step AlspachConjecture.alspach_conjecture.variants.even.R1.H1.R1.H4: hypothesis H4 of reduction AlspachConjecture.alspach_conjecture.variants.even.R1.H1.R1
-- Credit: @fufuminiuno-create
-- H4 := ∀ (n : ℕ), Even n → 10 ≤ n →     ∀ (m : Multiset ℕ), (∀ x ∈ m, 3 ≤ x ∧ x ≤ n) → (∀ x ∈ m, Even x) →       m.sum = n.choose 2 - n / 2 →       ∃ L : List (List (Fin n)),         ((∀ l ∈ L, 3 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip (l.rotate 1), p.1.val / 2 ≠ p.2.val / 2) ∧           (L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)).Nodup ∧           ∀ a b : Fin n, a.val / 2 ≠ b.val / 2 →             s(a, b) ∈ L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)) ∧         ((L.map List.length : List ℕ) : Multiset ℕ) = m

/-
Even cycles in the even-order case of Alspach's conjecture.

Mathematical background: Bryant, Horsley and Pettersson (arXiv:1204.3709),
and the cycle merging lemma in Bryant, Horsley, Maenhaut and Smith
(arXiv:1508.00645, Lemma 3.3). Both switching operations used here are
proved below, including their effects on the untouched cycle lengths.

Proof outline. First reduce to full-length cycles, squares, hexagons and
at most one further length. On half as many cells use Walecki tours,
lifting each cell to a pair of vertices. A reserved path or ladder packs
the exceptional block. Spare tiles yield individual squares or pairs of
hexagons. Zero, one or two supported squares restore the prescribed lengths.
An edge packing of the required size leaves a perfect matching. Finally
conjugate that matching to the prescribed pairs and read the cyclic lists.

Lean credits, with source links at the adapted sections:
ANaka, even.R2.H3.R2.H2.R1.H4 (3459d1e1979), switching and equalisation.
Ali Uyar, even.R2.H3.R2.H2.R1.H3 (71068546bd6), joining and cycle machinery.
@circular-reference-101, even.R1.H1.R1.H1, conjugacy of matchings.
The first construction is strengthened to protect a second square.
The joining proof is adapted from triangles to squares using seven vertices.
-/

section
-- Credit: ANaka, switching proof adapted below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d45b0952157856984a89313df866b3454619617d/proofs/AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H2.R1.H4.lean
namespace A
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
abbrev Ὓ := Multiset
abbrev ὜ := Finset
abbrev Ὕ := List
abbrev ὞ := Sym2
abbrev Ὗ := Option
abbrev ὠ := Bool
abbrev ὡ := DecidableEq
abbrev ὢ := Fintype
abbrev ὣ := SimpleGraph
abbrev ὤ := completeGraph
abbrev ὥ : type_of% @SimpleGraph.Cycle := @SimpleGraph.Cycle
abbrev ὦ : type_of% @SimpleGraph.Cycle.length := @SimpleGraph.Cycle.length
abbrev ὧ : type_of% @Equiv.Perm := @Equiv.Perm
abbrev Ὠ : type_of% @Function.Involutive := @Function.Involutive
abbrev Ὡ : type_of% @Relation.EqvGen := @Relation.EqvGen
abbrev Ὢ : type_of% @Prod.fst := @Prod.fst
abbrev Ὣ : type_of% @congrArg := @congrArg
abbrev Ὤ : type_of% @Sum.elim := @Sum.elim
abbrev Ὥ : type_of% @Fin.last := @Fin.last
abbrev Ὦ : type_of% @Fin.cast := @Fin.cast
abbrev Ὧ : type_of% @finRotate := @finRotate
abbrev ὰ : type_of% @Function.Embedding.inr := @Function.Embedding.inr
lemma ά : type_of% @Sym2.eq_swap := @Sym2.eq_swap
lemma ὲ : type_of% @Sym2.ind := @Sym2.ind
lemma έ : type_of% @Equiv.swap_apply_of_ne_of_ne := @Equiv.swap_apply_of_ne_of_ne
lemma ὴ : type_of% @Multiset.nodup_iff_count_eq_one := @Multiset.nodup_iff_count_eq_one
lemma ή : type_of% @Multiset.nodup_iff_count_le_one := @Multiset.nodup_iff_count_le_one
lemma ὶ : type_of% @Multiset.map_congr := @Multiset.map_congr
lemma ί : type_of% @Multiset.induction_on := @Multiset.induction_on
lemma ὸ : type_of% @List.nodup_append := @List.nodup_append
lemma ό : type_of% @List.nodup_map_iff := @List.nodup_map_iff
lemma ὺ : type_of% @List.mem_of_mem_tail := @List.mem_of_mem_tail
lemma ύ : type_of% @List.toFinset_card_of_nodup := @List.toFinset_card_of_nodup
lemma ὼ : type_of% @List.exists_cons_of_ne_nil := @List.exists_cons_of_ne_nil
lemma ώ : type_of% @List.mem_cons_of_mem := @List.mem_cons_of_mem
lemma ὾ : type_of% @List.map_eq_cons_iff := @List.map_eq_cons_iff
lemma ὿ : type_of% @Finset.sum_insert := @Finset.sum_insert
lemma ᾀ : type_of% @Finset.sum_add_distrib := @Finset.sum_add_distrib
lemma ᾁ : type_of% @Finset.sum_filter := @Finset.sum_filter
lemma ᾂ : type_of% @Finset.inter_subset_right := @Finset.inter_subset_right
lemma ᾃ : type_of% @Finset.inter_subset_left := @Finset.inter_subset_left
lemma ᾄ : type_of% @Finset.induction := @Finset.induction
lemma ᾅ : type_of% @List.nodup_cons := @List.nodup_cons
lemma ᾆ : type_of% @List.mem_toFinset := @List.mem_toFinset
lemma ᾇ : type_of% @List.mem_map := @List.mem_map
lemma ᾈ : type_of% @List.mem_cons := @List.mem_cons
lemma ᾉ : type_of% @List.mem_flatMap := @List.mem_flatMap
lemma ᾊ : type_of% @List.all_eq_true := @List.all_eq_true
lemma ᾋ : type_of% @SimpleGraph.mem_edgeFinset := @SimpleGraph.mem_edgeFinset
lemma ᾌ : type_of% @Multiset.count_eq_zero := @Multiset.count_eq_zero
lemma ᾍ : type_of% @Multiset.map_add := @Multiset.map_add
lemma ᾎ : type_of% @Multiset.count_add := @Multiset.count_add
lemma ᾏ : type_of% @Multiset.singleton_add := @Multiset.singleton_add
lemma ᾐ : type_of% @Bool.and_eq_true := @Bool.and_eq_true
lemma ᾑ : type_of% @Function.comp_def := @Function.comp_def
lemma ᾒ : type_of% @List.map_map := @List.map_map
lemma ᾓ : type_of% @List.map_cons := @List.map_cons
lemma ᾔ : type_of% @decide_eq_true_eq := @decide_eq_true_eq
abbrev ᾕ := Fin
section
variable {V : Type*} [ὡ V]
abbrev Ì (V : Type*) := Ὓ (ὥ (ὤ V))
def Â (P : Ì V) : Ὓ (὞ V) := P.bind λ C => (C.edges : Ὓ (὞ V))
abbrev î (V : Type*) [ὢ V] [ὡ V] : Ὓ (὞ V) := (ὤ V).edgeFinset.val
def ĵ (M : Ὓ (὞ V)) : Prop :=
  ∃ mate : V → V, Ὠ mate ∧ (∀ a, mate a ≠ a) ∧
    ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0
def ἓ (A B : Ὓ (὞ V)) : Prop := ∃ M, ĵ M ∧ A + M = B
def Æ (V : Type*) [ὢ V] [ὡ V] : Set (Ὓ (὞ V)) := {A | ἓ A (î V)}
lemma Ģ [ὢ V] {A : Ὓ (὞ V)} (h : A ∈ Æ V) : A ≤ î V := by
  obtain ⟨M,_,h⟩ := h; exact h ▸ Multiset.le_add_right ..
end
def û {V : Type*} (b : Ὕ (V × V)) : Ὕ V :=
  b.flatMap λ p => [p.1, p.2]
section
variable {V : Type*} [ὢ V] (G : ὣ V) [DecidableRel G.Adj]
lemma Ŝ (H : G.Connected) (A : ∀ v, G.degree v ≤ 2)
    (x : V) (K : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  let j := Finset.univ.filter (λ v => G.degree v = 1)
  have M := H.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at M
  have B := Finset.sum_le_sum (s := Finset.univ) (λ v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := A v <;> omega)
  rw [ᾀ, G.sum_degrees_eq_twice_card_edges] at B
  have hend : j.card ≤ 2 := by
    simp [j] at B ⊢
    omega
  obtain ⟨y, J, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [K])
  have E : G.degree y = 1 := by have := A y; omega
  have D : x ∈ j := by simp [j, K]
  have he := Finset.card_erase_of_mem D
  have ὆ := Finset.card_le_one.mp (by omega : (j.erase x).card ≤ 1)
  refine ⟨y, ⟨J, E⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact ὆ z (by simp [j, hz, hz1]) y (by simp [j, J, E])
lemma Ŷ (D : ∀ v, G.degree v ≤ 2) (x : V) (J : G.degree x = 1) :
    ∃! y, y ≠ x ∧ G.Reachable x y ∧ G.degree y = 1 := by
  let C := G.connectedComponentMk x
  let : ὢ C := Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    have L : G.neighborSet v.val ⊆ C.supp := by
      intro w K
      exact (ConnectedComponent.sound (show G.Adj v.val w from K).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v := v) L using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let B : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨E, H⟩, unique⟩ := Ŝ C.toSimpleGraph C.connected_toSimpleGraph
    (λ v => (deg v).trans_le (D _)) B ((deg B).trans J)
  refine ⟨y.val, ⟨λ e => E (Subtype.ext e), C.reachable_of_mem_supp B.property y.property,
    (deg y).symm.trans H⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact Ὣ Subtype.val (unique z' ⟨λ e => hz (Ὣ Subtype.val e), (deg z').trans hz1⟩)
end
section
variable {V : Type*}
def À (a : V) : Ὕ V → V → Ὓ (὞ V)
  | [], b => {s(a,b)}
  | x :: c, b => s(a,x) ::ₘ À x c b
lemma á (a b c : V) (f j : Ὕ V) :
    À a (f ++ b :: j) c = À a f b + À b j c := by
  induction f generalizing a with
  | nil => simp [À]
  | cons x f k => simp [À, k]
lemma ĥ (a b : V) (f : Ὕ V) :
    À a f.reverse b = À b f a := by
  induction f generalizing a b with
  | nil => simp [À, ά]
  | cons x f j =>
    rw [List.reverse_cons, á, j, À, À, add_comm, ᾏ]
    congr 1
    exact ά
lemma ϱ (a b : V) (d : Ὕ V) :
    (List.zipWith (s(·,·)) (a :: (d ++ [b])) (d ++ [b]) : Ὕ (὞ V)) =
      (match d with
        | [] => [s(a,b)]
        | x :: g => s(a,x) :: List.zipWith (s(·,·)) (x :: (g ++ [b])) (g ++ [b])) := by
  cases d <;> rfl
lemma ŝ (a b : V) (j : Ὕ V) :
    (↑(List.zipWith (s(·,·)) (a :: (j ++ [b])) (j ++ [b])) : Ὓ (὞ V)) =
      À a j b := by
  induction j generalizing a with
  | nil => rfl
  | cons x j k => rw [ϱ]; exact Ὣ (s(a,x) ::ₘ ·) (k x)
lemma ã (u : V) (B : Ὕ V) (G : (u :: B).Nodup) (K : 2 ≤ B.length) :
    ∃ C : ὥ (ὤ V), C.length = B.length + 1 ∧
      (C.edges : Ὓ (὞ V)) = À u B u := by
  have J : (B ++ [u]).Nodup := by
    simp [ὸ]
    exact ⟨(ᾅ.mp G).2, λ _ h e => (ᾅ.mp G).1 (e ▸ h)⟩
  have E : (u :: (B ++ [u])).IsChain (ὤ V).Adj := by
    cases B with
    | nil => simp at K
    | cons x B =>
      apply List.isChain_cons_cons.mpr
      exact ⟨λ e => (ᾅ.mp G).1 (ᾈ.mpr (Or.inl e)), J.isChain⟩
  let p := Walk.ofSupport (u :: (B ++ [u])) (by simp) E
  let q : (ὤ V).Walk u u := p.copy rfl (by simp)
  have D : q.support = u :: (B ++ [u]) := by rw [show q.support = p.support from Walk.support_copy .., Walk.support_ofSupport]
  have F : q.length = B.length + 1 := by
    have h := q.length_support
    rw [D] at h
    simp at h
    omega
  have H : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      D, List.tail_cons]
    exact J
  refine ⟨⟨u, q, H⟩, F, ?_⟩
  change (q.edges : Ὓ (὞ V)) = _
  rw [Walk.edges_eq_zipWith_support, D, List.tail_cons, ŝ]
lemma í [ὡ V] (C : ὥ (ὤ V)) (u : V)
    (B : u ∈ C.walk.support) :
    ∃ j : Ὕ V, (u :: j).Nodup ∧ 2 ≤ j.length ∧
      C.length = j.length + 1 ∧ (C.edges : Ὓ (὞ V)) = À u j u ∧
      ∀ x, x ∈ u :: j ↔ x ∈ C.walk.support := by
  let p := C.walk.rotate u B
  have h := C.isCycle.rotate B
  change p.IsCycle at h
  let j := p.tail.support.dropLast
  have A : p.support = u :: (j ++ [u]) := by
    rw [← p.cons_tail_support, ← p.support_tail_of_not_nil h.not_nil, ← p.tail.dropLast_support_concat]
  have D := h.nodup_dropLast_support
  rw [A, ← List.cons_append, List.dropLast_concat] at D
  have E : C.length = j.length + 1 := by
    have e := p.length_support
    rw [A] at e
    change C.walk.length = _
    simpa [p, Nat.add_assoc] using e.symm
  have F := C.isCycle.three_le_length
  change 3 ≤ C.length at F
  refine ⟨j, D, by omega, E, ?_, ?_⟩
  · change (C.walk.edges : Ὓ (὞ V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u B).perm]
    change (p.edges : Ὓ (὞ V)) = _
    rw [Walk.edges_eq_zipWith_support, A, List.tail_cons, ŝ]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u B]
    change _ ↔ x ∈ p.support
    simp [A, or_comm]
lemma ΢ (u v : V) (A B : Ὕ V) (h : (u :: (A ++ v :: B)).Nodup)
    (H : 2 ≤ (A ++ v :: B).length) (i j : ὠ) :
    ∃ C : ὥ (ὤ V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : Ὓ (὞ V)) =
        (if i then À v A u else À u A v) +
        (if j then À u B v else À v B u) := by
  let k (z : ὠ) (E : Ὕ V) := if z then E.reverse else E
  have D (z : ὠ) (E : Ὕ V) : (k z E).Perm E := by
    cases z <;> simp [k]
  have G := (D i A).append ((D j B).cons v)
  obtain ⟨C, F, J⟩ := ã u _ (((G.cons u).nodup_iff).mpr h)
    (G.length_eq.symm ▸ H)
  refine ⟨C, F.trans (Ὣ (· + 1) G.length_eq), ?_⟩
  rw [J, á]
  cases i <;> cases j <;> simp [k, ĥ]
end
section
variable {V : Type*} [ὡ V]
def Å (u v x : V) : Prop := x ≠ u ∧ x ≠ v
instance (u v x : V) : Decidable (Å u v x) := inferInstanceAs (Decidable (_ ∧ _))
def Ã (u v x : V) (E : Ὓ (὞ V)) : ℕ :=
  if Å u v x then E.count s(u,x) + E.count s(v,x) else 0
lemma å (u v x : V) (E F : Ὓ (὞ V)) :
    Ã u v x (E + F) = Ã u v x E + Ã u v x F := by
  by_cases h : Å u v x <;> simp [Ã, h]
  omega
lemma ĺ {u v a x : V} (j : u ≠ v)
    (q : a = u ∨ a = v) (k : Å u v x) (t : V) :
    Ã u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases q with rfl | rfl <;> unfold Å at k <;>
    simp [Ã, Å, count_singleton, j, Ne.symm j] <;> grind
lemma ŉ {u v a b : V}
    (h : (Å u v a ∧ Å u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    Ã u v t {s(a,b)} = 0 := by
  simp [Ã, Å, count_singleton]
  unfold Å at h
  grind
def Ă (x : V) : Ὕ V → Ὓ (὞ V)
  | [] => 0
  | y :: a => s(x,y) ::ₘ Ă y a
omit [ὡ V] in
lemma Ś (a b x : V) (f : Ὕ V) :
    À a (x :: f) b =
      {s(a,x)} + {s(b,(x :: f).getLast (by simp))} + Ă x f := by
  induction f generalizing a x with
  | nil => simp [À, Ă, ά]
  | cons y f j =>
    rw [À, j x y]
    simp [Ă, add_comm]
structure Ľ (u v : V) (S : Set V) (f : ὞ V → ὞ V) : Prop where
  Ὀ (a b : V) : ((Å u v a ∧ Å u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  Ὁ (a x : V) : (a = u ∨ a = v) → Å u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  Ὂ (a x : V) : (a = u ∨ a = v) → Å u v x →
    x ∉ S → f s(a,x) = s(a,x)
lemma Γ {u v x : V} {S : Set V} {f : ὞ V → ὞ V}
    (k : Ľ u v S f) (j : Ὕ V) (h : ∀ t ∈ x :: j, Å u v t) :
    (Ă x j).map f = Ă x j := by
  induction j generalizing x with
  | nil => simp [Ă]
  | cons y j q =>
    simp only [Ă, map_cons]
    rw [k.Ὀ x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      q (λ t A => h t (ώ _ A))]
lemma Ψ {u v x : V} (t : V) (f : Ὕ V)
    (h : ∀ k ∈ x :: f, Å u v k) : Ã u v t (Ă x f) = 0 := by
  induction f generalizing x with
  | nil => simp [Ă, Ã]
  | cons y f j =>
    rw [Ă, ← ᾏ, å,
      ŉ (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      j (λ k q => h k (ώ _ q)), zero_add]
def į (S : Set V) (a : Ὕ (V × V)) : Prop :=
  ∀ p ∈ a, p.1 ∈ S ↔ p.2 ∈ S
lemma ŵ {u v : V} (D : u ≠ v) (a b : V) (G : a = u ∨ a = v)
    (F : b = u ∨ b = v) (A : Ὕ V) (j : ∀ t ∈ A, Å u v t) :
    ∃ ps : Ὕ (V × V),
      (∀ t, (û ps).count t = Ã u v t (À a A b)) ∧
      ∀ (S : Set V) (f : ὞ V → ὞ V), Ľ u v S f → į S ps →
        ∃ i : ὠ, (À a A b).map f =
          if i then À (Equiv.swap u v a) A (Equiv.swap u v b) else À a A b := by
  cases A with
  | nil =>
    refine ⟨[], λ t => ?_, λ S f k _ => ⟨false, ?_⟩⟩
    · simp [À, û, ŉ (Or.inr ⟨G, F⟩)]
    · simp [À, k.Ὀ a b (Or.inr ⟨G, F⟩)]
  | cons x H =>
    let y := (x :: H).getLast (by simp)
    have K := j x (by simp)
    have J := j y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [Ś, å, å, ĺ D G K,
        ĺ D F J, Ψ t H j]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [û, y]
    · intro S f k M
      have C : x ∈ S ↔ y ∈ S := M (x,y) (by simp)
      by_cases z : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, Ś, ᾍ, map_singleton]
        rw [k.Ὁ a x G K z, k.Ὁ b y F J (C.mp z),
          Γ k H j]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, Ś, ᾍ, map_singleton]
        rw [k.Ὂ a x G K z, k.Ὂ b y F J (λ h => z (C.mpr h)),
          Γ k H j]
def ι (u v : V) (C : ὥ (ὤ V)) (b : Ὕ (V × V)) : Prop :=
  (∀ t, (û b).count t = Ã u v t (C.edges : Ὓ (὞ V))) ∧
  ∀ (S : Set V) (f : ὞ V → ὞ V), Ľ u v S f → į S b →
    ∃ C' : ὥ (ὤ V), C'.length = C.length ∧
      (C'.edges : Ὓ (὞ V)) = (C.edges : Ὓ (὞ V)).map f
lemma Ġ {u v a b : V} (J : u ≠ v)
    (ὖ : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : ὥ (ὤ V))
    (ᾞ : a ∈ C.walk.support) : ∃ M, ι u v C M := by
  have U : a = u ∨ a = v := by tauto
  have ᾙ : b = u ∨ b = v := by tauto
  have G : Equiv.swap u v a = b := by rcases ὖ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have H : Equiv.swap u v b = a := by rcases ὖ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨T, N, ᾘ, P, K, _⟩ := í C a ᾞ
  by_cases D : b ∈ T
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp D
    have R : ∀ t ∈ A, Å u v t := by
      simp [ὸ] at N
      unfold Å
      grind
    have Q : ∀ t ∈ B, Å u v t := by
      simp [ὸ] at N
      unfold Å
      grind
    obtain ⟨M, X, W⟩ := ŵ J a b U ᾙ A R
    obtain ⟨ᾛ, ᾜ, ᾚ⟩ := ŵ J b a ᾙ U B Q
    rw [á] at K
    refine ⟨M ++ ᾛ, ?_, ?_⟩
    · intro t
      rw [K, å, ← X, ← ᾜ]
      simp [û]
    · intro S f F comp
      obtain ⟨i, Z⟩ := W S f F (λ p h => comp p (List.mem_append_left _ h))
      obtain ⟨j, ᾝ⟩ := ᾚ S f F (λ p h => comp p (List.mem_append_right _ h))
      obtain ⟨ᾗ, Y, ᾖ⟩ := ΢ a b A B N ᾘ i j
      refine ⟨ᾗ, Y.trans P.symm, ?_⟩
      rw [K, ᾍ, Z, ᾝ, G, H, ᾖ]
  · have ext : ∀ t ∈ T, Å u v t := by
      have := (ᾅ.mp N).1
      unfold Å
      grind
    obtain ⟨M, X, W⟩ := ŵ J a a U U T ext
    refine ⟨M, λ t => K ▸ X t, ?_⟩
    intro S f F comp
    obtain ⟨i, Z⟩ := W S f F comp
    rw [K, Z, G]
    cases i with
    | false => exact ⟨C, rfl, K⟩
    | true =>
      obtain ⟨ᾗ, Y, ᾖ⟩ := ã b T
        (ᾅ.mpr ⟨D, (ᾅ.mp N).2⟩) ᾘ
      exact ⟨ᾗ, Y.trans P.symm, ᾖ⟩
lemma ϧ {u v : V} (z : u ≠ v) (C : ὥ (ὤ V)) :
    ∃ ps, ι u v C ps := by
  by_cases B : u ∈ C.walk.support
  · exact Ġ z (Or.inl ⟨rfl,rfl⟩) C B
  by_cases A : v ∈ C.walk.support
  · exact Ġ z (Or.inr ⟨rfl,rfl⟩) C A
  have j (a b : V) (h : s(a,b) ∈ C.edges) : Å u v a ∧ Å u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold Å
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := λ h => (j _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := λ h => (j _ _ h).1.2 rfl
    simp [û, Ã, h₁, h₂]
  · intro S f q _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Ὓ (὞ V))]
    apply ὶ rfl
    intro e D
    induction e using ὲ with
    | h a b => exact (q.Ὀ _ _ (Or.inl (j _ _ D))).symm
end
section
def ě {V D : Type*} (q : D → V) (k : D → D)
    (inv : Ὠ k) (z : ∀ d, k d ≠ d) : ὣ (V ⊕ D) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl x, .inr d | .inr d, .inl x => q d = x
    | .inr c, .inr d => k c = d
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change k a = b at h
    subst b
    exact inv a
  loopless := by
    constructor
    rintro (_ | d)
    · exact id
    · exact z d
lemma ϛ {V D : Type*} [ὢ V] [ὢ D] [ὡ V]
    (k : D → V) (B : D → D) (inv : Ὠ B)
    (E : ∀ d, B d ≠ d)
    (count : V → ℕ) (N : ∀ v, count v = (Finset.univ.filter (k · = v)).card)
    (C : ∀ v, count v ≤ 2) (w : V) (L : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, k d ∈ S ↔ k (B d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let G := ě k B inv E
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (k · = v)).map (ὰ) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, ě]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← N]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (k d), Sum.inr (B d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, ě, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have P : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (C x)
    · exact (right d).le
  obtain ⟨y, ⟨H, M, J⟩, unique⟩ := Ŷ G P (.inl w) ((left w).trans L)
  cases y with
  | inr d => simp [right] at J
  | inl z =>
    refine ⟨z, λ h => H (Ὣ Sum.inl h), (left z).symm.trans J,
      {x | G.Reachable (.inl w) (.inl x)}, ?_, ?_⟩
    · intro d
      have h₁ : G.Adj (.inl (k d)) (.inr d) := rfl
      have h₂ : G.Adj (.inr d) (.inr (B d)) := rfl
      have h₃ : G.Adj (.inr (B d)) (.inl (k (B d))) := rfl
      have h := (h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h), (·.trans h.symm)⟩
    · intro x K
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨λ q => e (Sum.inl.inj q), h,
              (left x).trans K⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact M
def Ϥ {V : Type*} (b : Ὕ (V × V)) (d : ᾕ b.length × ὠ) : V :=
  if d.2 then b[d.1].1 else b[d.1].2
lemma ϲ {V : Type*} [ὡ V] (j : Ὕ (V × V)) (v : V) :
    (Finset.univ.filter (λ d => Ϥ j d = v)).card = (û j).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction j with
  | nil => simp [û]
  | cons p k q =>
    erw [Fin.sum_univ_succ (n := k.length) (λ x => ∑ y : ὠ, if Ϥ (p :: k) (x, y) = v then 1 else 0)]
    simp only [Ϥ, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at q ⊢
    rw [q]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [û, h₁, h₂] <;> omega
lemma Ÿ {V : Type*} [ὢ V] [ὡ V] (j : Ὕ (V × V))
    (q : ∀ x, (û j).count x ≤ 2) (w : V) (B : (û j).count w = 1) :
    ∃ z, z ≠ w ∧ (û j).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ j, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (û j).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let k (d : ᾕ j.length × ὠ) := (d.1, !d.2)
  obtain ⟨z, v, A, S, D, C⟩ := ϛ (Ϥ j) k
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [k]) _ (λ x => (ϲ j x).symm)
    q w B
  refine ⟨z, v, A, S, ?_, C⟩
  intro p h
  obtain ⟨i, G, rfl⟩ := List.getElem_of_mem h
  exact D (⟨i, G⟩, true)
variable {V : Type*} [ὡ V]
noncomputable def Ô (u v : V) (S : Set V) (e : ὞ V) : ὞ V := by
  exact if ∃ x ∈ e, Å u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e

def Inside {V : Type*} (U : Set V) (E : Multiset (Sym2 V)) : Prop :=
  ∀ e ∈ E, ∀ x ∈ e, x ∈ U
def Mark {V : Type*} (U : Set V) (P : Ì V) : Prop :=
  ∃ C ∈ P, C.length = 4 ∧ Inside U C.edges
def Carries {V : Type*} (u v : V) (P Q : Ì V) : Prop :=
  ∀ U : Set V, u ∈ U → v ∈ U → Mark U P → Mark U Q
def Stable {V : Type*} (u v : V) (f : Sym2 V → Sym2 V) : Prop :=
  ∀ U : Set V, u ∈ U → v ∈ U → ∀ E, Inside U E → Inside U (E.map f)
lemma stableTurn {V : Type*} [DecidableEq V] (u v : V) (S : Set V) :
    Stable u v (Ô u v S) := by
  intro U hu hv E hin e he a ha
  obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp he
  unfold Ô at ha
  split at ha
  · obtain ⟨b,hb,rfl⟩ := Sym2.mem_map.mp ha
    by_cases h : b = u
    · simpa [h] using hv
    by_cases k : b = v
    · simpa [k] using hu
    rw [Equiv.swap_apply_of_ne_of_ne h k]
    exact hin g hg b hb
  · exact hin g hg a ha
lemma ϟ {u v : V} (A : u ≠ v) (P : Ì V) :
    ∃ k : Ὕ (V × V), (∀ x, (û k).count x = Ã u v x (Â P)) ∧
      ∀ (S : Set V) (f : ὞ V → ὞ V), Ľ u v S f → į S k →
        ∃ z : Ì V, z.map ὦ = P.map ὦ ∧ (Stable u v f → Carries u v P z) ∧
          Â z = (Â P).map f := by
  induction P using ί with
  | empty => exact ⟨[], by simp [û, Ã, Â], λ _ _ _ _ => ⟨0, by simp, fun _ _ _ _ h => h, by simp [Â]⟩⟩
  | cons C P K =>
    obtain ⟨k, N, J⟩ := ϧ A C
    obtain ⟨G, M, H⟩ := K
    refine ⟨k ++ G, ?_, ?_⟩
    · intro x
      simp only [Â, cons_bind, å, ← N, show Ã u v x
        (P.bind λ c => (c.edges : Ὓ (὞ V))) = (û G).count x from (M x).symm]
      simp [û]
    · intro S f j comp
      obtain ⟨Q, D, F⟩ := J S f j (λ p h => comp p (List.mem_append_left _ h))
      obtain ⟨z, B, rem, E⟩ := H S f j (λ p h => comp p (List.mem_append_right _ h))
      refine ⟨Q ::ₘ z, by simp [D, B], ?_, by
        simp only [Â, cons_bind, ᾍ] at *
        rw [F, E]⟩

      rintro stable U hu hv ⟨X,hX,lX,inX⟩
      rcases Multiset.mem_cons.mp hX with rfl|hX
      · refine ⟨Q,Multiset.mem_cons_self .., D.trans lX,?_⟩
        rw [F]
        exact stable U hu hv _ inX
      · obtain ⟨Y,hY,lY,inY⟩ := rem stable U hu hv ⟨X,hX,lX,inX⟩
        exact ⟨Y,Multiset.mem_cons.mpr (Or.inr hY),lY,inY⟩
lemma é (u v : V) (S : Set V) : Ľ u v S (Ô u v S) := by
  constructor
  · intro a b h
    rcases h with ⟨d, q⟩ | ⟨d, q⟩
    · simp [Ô, έ d.1 d.2, έ q.1 q.2]
    · rcases d with rfl | rfl <;> rcases q with rfl | rfl <;> simp [Ô, Å]
  · intro a x d j A
    rw [Ô, if_pos ⟨x, Sym2.mem_mk_right .., j, A⟩, Sym2.map_mk,
      έ j.1 j.2]
  · intro a x d j A
    rw [Ô, if_neg]
    rintro ⟨t, C, z, B⟩
    rcases Sym2.mem_iff.mp C with rfl | rfl
    · rcases d with rfl | rfl <;> simp [Å] at z
    · exact A B
lemma ś (u v : V) (S : Set V) :
    Ὠ (Ô u v S) := by
  let g := Equiv.swap u v
  have k (x : V) : Å u v (g x) ↔ Å u v x := by
    by_cases e : x = u
    · simp [g, e, Å]
    by_cases D : x = v
    · simp [g, D, Å]
    simp [g, έ e D]
  intro e
  let z (e : ὞ V) := ∃ x ∈ e, Å u v x ∧ x ∈ S
  have G : z (e.map g) ↔ z e := by
    constructor
    · rintro ⟨x, B, A, C⟩
      obtain ⟨y, F, rfl⟩ := Sym2.mem_map.mp B
      have h := (k y).mp A
      exact ⟨y, F, h, by simpa [g, έ h.1 h.2] using C⟩
    · rintro ⟨x, B, A, C⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, B, έ A.1 A.2⟩, A, C⟩
  by_cases h : z e
  · have j : Ô u v S e = e.map g := if_pos h
    rw [j, Ô, if_pos (G.mpr h)]
    induction e using ὲ with
    | h a b => simp [g]
  · have j : Ô u v S e = e := if_neg h
    rw [j, j]
lemma ĳ {u v : V} (S : Set V) (E : Ὓ (὞ V)) (e : ὞ V) :
    (E.map (Ô u v S)).count e = E.count (Ô u v S e) := by
  let f := Ô u v S
  have inv := ś u v S
  exact (Ὣ (λ k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))
lemma Ζ {u v : V} (E : Ὓ (὞ V)) (G : E.Nodup)
    (S T : Set V) (A : ∀ x, Ã u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (Ô u v S) = E.map (Ô u v T) := by
  let D := é u v S
  let C := é u v T
  have k (a x : V) (j : a = u ∨ a = v) (z : Å u v x) :
      E.count (Ô u v S s(a,x)) = E.count (Ô u v T s(a,x)) := by
    by_cases e : Ã u v x E = 1
    · by_cases h : x ∈ S
      · rw [D.Ὁ _ _ j z h, C.Ὁ _ _ j z ((A x e).mp h)]
      · rw [D.Ὂ _ _ j z h, C.Ὂ _ _ j z (λ K => h ((A x e).mpr K))]
    · have h₁ := ή.mp G s(u,x)
      have h₂ := ή.mp G s(v,x)
      simp [Ã, z] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases J : x ∈ S <;> by_cases H : x ∈ T <;>
        simp only [D.Ὁ _ _ j z, C.Ὁ _ _ j z, D.Ὂ _ _ j z,
          C.Ὂ _ _ j z, J, H, not_false_eq_true] <;>
        rcases j with rfl | rfl <;> simp_all
  ext e
  rw [ĳ, ĳ]
  induction e using ὲ with
  | h a b =>
    by_cases j : Å u v a <;> by_cases F : Å u v b
    · rw [D.Ὀ _ _ (Or.inl ⟨j,F⟩), C.Ὀ _ _ (Or.inl ⟨j,F⟩)]
    · rw [ά (a := a)]
      exact k b a (by unfold Å at F; tauto) j
    · exact k a b (by unfold Å at j; tauto) F
    · have B : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold Å at *; tauto
      rw [D.Ὀ _ _ (Or.inr B), C.Ὀ _ _ (Or.inr B)]
end
section
variable {V : Type*} [ὢ V] [ὡ V]
lemma ė (a b : V) :
    (î V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [î, h]
  · rw [if_neg h]
    exact ὴ.mp (ὤ V).edgeFinset.nodup _ (ᾋ.mpr h)
lemma ϵ (u v : V) (S : Set V) : (î V).map (Ô u v S) = î V := by
  apply Multiset.ext.mpr
  intro e
  rw [ĳ]
  induction e using ὲ with
  | h a b =>
    rw [Ô]
    split
    · simp [Sym2.map_mk, ė]
    · rfl
end
section
variable {V : Type*} [ὡ V]
lemma ν (u v : V) (M : Ὓ (὞ V)) (j : V → V)
    (inv : Ὠ j) (F : ∀ a, j a ≠ a)
    (B : ∀ a b, M.count s(a,b) = if j a = b then 1 else 0) :
    ∃ H : Ὕ (V × V), (∀ t, (û H).count t = Ã u v t M) ∧
      ∀ S, į S H →
        M.map (Ô u v S) = M ∨ M.map (Ô u v S) = M.map (Sym2.map (Equiv.swap u v)) := by
  let H : Ὕ (V × V) := if j u = v then [] else [(j u,j v)]
  have symm : j u = v ↔ j v = u := ⟨λ h => h ▸ inv u, λ h => h ▸ inv v⟩
  refine ⟨H,?_,?_⟩
  · intro t
    by_cases h : j u = v
    · simp [H,h,û,Ã,B,symm.mp h,Å]
      grind
    · have h' := mt symm.mpr h
      by_cases U : Å u v t
      · by_cases T : j u = t <;> by_cases R : j v = t <;> simp [H,h,û,Ã,U,B,T,R,U.2]
      · unfold Å at U
        have T := F u
        have R := F v
        rcases (show t = u ∨ t = v by tauto) with rfl|rfl <;>
          simp [H,h,û,Ã,Å,h',T,R]
  · intro S comp
    have K : j u ≠ v → (j u ∈ S ↔ j v ∈ S) := by
      intro h
      exact comp (j u,j v) (by simp [H,h])
    let L := j u ∈ S ∧ j u ≠ v
    let z : V ≃ V := if L then Equiv.swap u v else Equiv.refl V
    have G (a x : V) (D : a = u ∨ a = v) (Q : Å u v x) (N : s(a,x) ∈ M) :
        Ô u v S s(a,x) = s(z a,z x) := by
      have W := count_pos.mpr N
      rw [B] at W
      have m : j a = x := by split at W <;> simp_all
      have h : j u ≠ v := by rcases D with rfl|rfl <;> grind [Å]
      have J : x ∈ S ↔ L := by
        rcases D with rfl|rfl <;> subst x <;> simp [L,h,K h]
      have Z : z x = x := by
        dsimp [z]; split <;> simp [έ Q.1 Q.2]
      rw [Z]
      by_cases C : L
      · rw [(é u v S).Ὁ a x D Q (J.mpr C)]
        simp [z,C]
      · rw [(é u v S).Ὂ a x D Q (mt J.mp C)]
        simp [z,C]
    have A : M.map (Ô u v S) = M.map (Sym2.map z) := by
      apply ὶ rfl
      intro e N
      induction e using ὲ with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases D : Å u v a <;> by_cases P : Å u v b
        · rw [(é ..).Ὀ _ _ (.inl ⟨D,P⟩)]
          dsimp [z]; split <;> simp [έ D.1 D.2,
            έ P.1 P.2]
        · rw [ά (a := a)] at N ⊢
          rw [ά (a := z a)]
          exact G b a (by unfold Å at P; tauto) D N
        · exact G a b (by unfold Å at D; tauto) P N
        · have Y : a = u ∨ a = v := by unfold Å at D; tauto
          have X : b = u ∨ b = v := by unfold Å at P; tauto
          rw [(é ..).Ὀ _ _ (.inr ⟨Y,X⟩)]
          have ne : a ≠ b := by
            rintro rfl
            have := count_pos.mpr N
            simp [B,F] at this
          by_cases C : L <;> rcases Y with rfl|rfl <;> rcases X with rfl|rfl <;>
            simp_all [z]
    by_cases h : L
    · exact Or.inr (by simpa [z,h] using A)
    · exact Or.inl (by simpa [z,h] using A)
lemma ĕ [ὢ V] {u v : V} (R : u ≠ v) (P : Ì V)
    (M : Ὓ (὞ V)) (k : V → V) (inv : Ὠ k)
    (D : ∀ a, k a ≠ a) (G : ∀ a b, M.count s(a,b) = if k a = b then 1 else 0)
    (J : (Â P + M).Nodup) (w : V) (Y : Ã u v w (Â P + M) = 1) :
    ∃ z, z ≠ w ∧ Ã u v z (Â P + M) = 1 ∧ ∃ Q N,
      Q.map ὦ = P.map ὦ ∧ Carries u v P Q ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      Â Q + N = (Â P + M).map (Ô u v {w,z}) := by
  obtain ⟨U,ᾗ,A⟩ := ϟ R P
  obtain ⟨T,ᾖ,x⟩ := ν u v M k inv D G
  have j (t) : (û (U ++ T)).count t = Ã u v t (Â P + M) := by
    rw [å, ← ᾗ, ← ᾖ]
    simp [û]
  have B (t) : (û (U ++ T)).count t ≤ 2 := by
    rw [j,Ã]
    have h₁ := ή.mp J s(u,t)
    have h₂ := ή.mp J s(v,t)
    split <;> omega
  obtain ⟨z,W,X,S,comp,F⟩ := Ÿ _ B w ((j w).trans Y)
  obtain ⟨Q,H,carr,eq⟩ := A S _ (é ..)
    (λ p K => comp p (List.mem_append_left _ K))
  refine ⟨z,W,(j z).symm.trans X,Q,M.map (Ô u v S),
    H,carr (stableTurn u v S),
    x S (λ p K => comp p (List.mem_append_right _ K)),?_⟩
  rw [eq, ← ᾍ]
  apply Ζ _ J
  intro t Z
  simpa using F t ((j t).trans Z)
lemma ž {M : Ὓ (὞ V)} (h : ĵ M) (g : V ≃ V) :
    ĵ (M.map (Sym2.map g)) := by
  obtain ⟨m,d,z,A⟩ := h
  refine ⟨λ x => g (m (g.symm x)),λ x => by simp [d _],
    λ x h => z (g.symm x) (g.eq_symm_apply.mpr h),?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := g.surjective a
  obtain ⟨b,rfl⟩ := g.surjective b
  rw [← Sym2.map_mk g a b, count_map_eq_count' _ M (Sym2.map.injective g.injective),A]
  simp
variable [ὢ V]
lemma Ϙ {u v : V} (C : u ≠ v) (P : Ì V) (E : Ὓ (὞ V))
    (full : Â P + E ∈ Æ V) (w : V) (H : Ã u v w E = 1) :
    ∃ z, z ≠ w ∧ Ã u v z E = 1 ∧ ∃ P' : Ì V,
      P'.map ὦ = P.map ὦ ∧ Carries u v P P' ∧ Â P' + E.map (Ô u v {w,z}) ∈ Æ V := by
  obtain ⟨M,⟨m,inv,j,k⟩,cov⟩ := full
  have full : (Â P + M) + E = î V := by convert cov using 1; abel
  have D := Multiset.nodup_of_le (show Â P + M ≤ î V by
    rw [← full]; exact Multiset.le_add_right ..) (ὤ V).edgeFinset.nodup
  have A (x) : Ã u v x E = 1 ↔ Ã u v x (Â P + M) = 1 := by
    by_cases B : Å u v x
    · have h := Ὣ (Ã u v x) full
      rw [å] at h
      have ht : Ã u v x (î V) = 2 := by
        simp [Ã,B,ė,Ne.symm B.1,Ne.symm B.2]
      omega
    · simp [Ã,B]
  obtain ⟨z,G,L,Q,N,K,carr,J,eq⟩ := ĕ C P M m inv j k D w ((A w).mp H)
  refine ⟨z,G,(A z).mpr L,Q,K,carr,N,?_,?_⟩
  · rcases J with rfl|rfl
    · exact ⟨m,inv,j,k⟩
    · exact ž ⟨m,inv,j,k⟩ _
  · calc _ = (Â Q + N) + E.map (Ô u v {w,z}) := by abel
         _ = _ := by rw [eq,← ᾍ,full,ϵ]
end
abbrev Ø {n : ℕ} (P : Ì (ᾕ n)) := Â P ∈ Æ (ᾕ n)
abbrev Õ (n : ℕ) (m : Ὓ ℕ) : Prop :=
  ∃ C : Ὓ (ὥ (ὤ (ᾕ n))),
    Ø C ∧ lengths C = m
abbrev Ë (n : ℕ) := ὥ (ὤ (ᾕ n))
def Á {n : ℕ} (c : Ë n) : ὜ (ᾕ n) :=
  c.walk.support.tail.toFinset
@[simp] theorem ϕ {n : ℕ} (c : Ë n) : (Á c).card = c.length := by
  rw [Á, ύ c.isCycle.support_nodup,
    List.length_tail, c.walk.length_support, Nat.add_sub_cancel]
  rfl
lemma œ {n : ℕ} (a b : Ë n) :
    a.length + b.length ≤ n + ((Á a) ∩ (Á b)).card := by
  have h := Finset.card_union_add_card_inter (Á a) (Á b)
  have j := Finset.card_le_univ (Á a ∪ Á b)
  simp only [Fintype.card_fin, ϕ] at j h
  omega
lemma Í {n : ℕ} (P : Ì (ᾕ n)) :
    Ø P ↔ Â P ∈ Æ (ᾕ n) := Iff.rfl
def Ü {V : Type*} [ὡ V] (u v w z : V) : ὞ V → ὞ V :=
  Sym2.lift ⟨λ a b =>
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    λ a b => by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), ά]
      · rw [if_neg h, if_neg (by tauto), ά]⟩
lemma ä {V W : Type*} (f : V → W) (a b : V) (j : Ὕ V) :
    (À a j b).map (Sym2.map f) = À (f a) (j.map f) (f b) := by
  induction j generalizing a with
  | nil => simp [À]
  | cons x j k => simp [À, k]
lemma ĭ {V W : Type*} [ὡ V] [ὡ W] (f : V ↪ W)
    (u v w z : V) (E : Ὓ (὞ V)) :
    (E.map (Sym2.map f)).map (Ü (f u) (f v) (f w) (f z)) =
      (E.map (Ü u v w z)).map (Sym2.map f) := by
  have A (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases C : x = u <;> by_cases B : x = v <;> simp [Equiv.swap_apply_def, C, B, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply ὶ rfl
  intro e _
  induction e using ὲ with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, Ü, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [A]
section
variable {V W : Type*} [ὡ V] [ὡ W]
lemma ď (f : V ↪ W) (u v x : V) (E : Ὓ (὞ V)) :
    Ã (f u) (f v) (f x) (E.map (Sym2.map f)) = Ã u v x E := by
  have k : Å (f u) (f v) (f x) ↔ Å u v x := by
    simp [Å]
  unfold Ã
  simp only [k]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))
omit [ὡ V] in
lemma Ć (f : V ↪ W) (u v : V) (x : W) (j : x ∉ Set.range f)
    (E : Ὓ (὞ V)) :
    Ã (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have d (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, A⟩ := Multiset.mem_map.mp h
    have w : x ∈ e.map f := A ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp w
    exact j ⟨b,e⟩
  simp [Ã, count_eq_zero_of_notMem (d u), count_eq_zero_of_notMem (d v)]
lemma ό {u v w z : V} (hw : Å u v w) (hz : Å u v z) :
    Ô u v {w,z} = Ü u v w z := by
  funext e
  induction e using ὲ with
  | h a b =>
    simp only [Ô, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      Ü, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind
lemma Ā {u v a b : V} (k : Ὕ V) (A : Å u v a)
    (D : Å u v b) (C : ∀ t ∈ k, Å u v t) :
    (∀ x, Ã u v x (À a k b) = 0) ∧
      ∀ S : Set V, (À a k b).map (Ô u v S) = À a k b := by
  have q (i j : V) (H : Å u v i) (G : Å u v j) (x : V) :
      Ã u v x {s(i,j)} = 0 := by
    simp [Ã, Å, count_singleton]
    unfold Å at H G
    grind
  induction k generalizing a with
  | nil =>
    exact ⟨q _ _ A D, λ S => by simp [À, (é u v S).Ὀ a b (Or.inl ⟨A,D⟩)]⟩
  | cons c cs E =>
    have B := C c (by simp)
    obtain ⟨h₁, h₂⟩ := E B (λ t F => C t (ώ _ F))
    refine ⟨λ x => ?_, λ S => ?_⟩
    · rw [À, ← ᾏ, å, q _ _ A B, h₁, zero_add]
    · rw [À, map_cons, (é u v S).Ὀ _ _ (Or.inl ⟨A,B⟩), h₂]
lemma Đ [ὢ W] (f : V ↪ W) (u v w : V) (C : u ≠ v)
    (E : Ὓ (὞ V)) (H : Ã u v w E = 1) (D : Ὓ (὞ W))
    (clear : ∀ t, Ã (f u) (f v) t D = 0)
    (Ὀ : ∀ S, D.map (Ô (f u) (f v) S) = D)
    (P : Ì W) (full : Â P + (E.map (Sym2.map f) + D) ∈ Æ W) :
    ∃ z, z ≠ w ∧ Ã u v z E = 1 ∧ ∃ B : Ì W,
      B.map ὦ = P.map ὦ ∧ Carries (f u) (f v) P B ∧
      Â B + ((E.map (Ü u v w z)).map (Sym2.map f) + D) ∈ Æ W := by
  have h (t : V) : Ã (f u) (f v) (f t) (E.map (Sym2.map f) + D) = Ã u v t E := by
    rw [å, clear, ď, Nat.add_zero]
  obtain ⟨x, A, G, B, K, carr, L⟩ := Ϙ (λ e => C (f.injective e)) P _ full (f w)
    ((h w).trans H)
  have k : x ∈ Set.range f := by
    by_contra off
    rw [å, clear, Ć f u v x off E] at G
    omega
  obtain ⟨z, rfl⟩ := k
  have F := (h z).symm.trans G
  have q (t : V) (J : Ã u v t E = 1) : Å (f u) (f v) (f t) := by
    have base : Å u v t := by
      by_contra bad
      simp [Ã, bad] at J
    exact ⟨λ e => base.1 (f.injective e), λ e => base.2 (f.injective e)⟩
  refine ⟨z, λ e => A (Ὣ f e), F, B, K, carr, ?_⟩
  rwa [Multiset.map_add, Ὀ, ό (q w H) (q z F), ĭ] at L
end

end A
end

section
namespace A
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
lemma Ħ {s : ℕ} (R : Ὓ (ᾕ s) → Prop)
    (C : ∀ (i j : ᾕ s) X, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ X) → R (j ::ₘ X))
    (X Y : Ὓ (ᾕ s)) (Q : X.card = Y.card) (H : R X) : R Y := by
  have A (i j : ᾕ s) (Z) (M : i.val ≤ j.val) :
      R (i ::ₘ Z) ↔ R (j ::ₘ Z) := by
    obtain ⟨k,N⟩ := j
    induction k with
    | zero =>
      have eq : i = ⟨0,N⟩ := Fin.ext (by simpa using M)
      rw [eq]
    | succ k L =>
      by_cases e : i = ⟨k+1,N⟩
      · rw [e]
      · have ne : i.val ≠ k+1 := λ h => e (Fin.ext h)
        have J : k < s := by omega
        have lt : i.val ≤ k := by change i.val ≤ k+1 at M; omega
        exact (L J lt).trans ⟨C ⟨k,J⟩ _ _ (.inl rfl),C _ ⟨k,J⟩ _ (.inr rfl)⟩
  have G (i j : ᾕ s) (Z) : R (i ::ₘ Z) → R (j ::ₘ Z) := by
    rcases le_total i.val j.val with h|h
    · exact (A i j Z h).mp
    · exact (A j i Z h).mpr
  have B (U W K : Ὓ (ᾕ s)) (D : U.card = W.card) :
      R (U + K) → R (W + K) := by
    induction U using ί generalizing W K with
    | empty =>
      have eq : W = 0 := card_eq_zero.mp (by simpa using D.symm)
      simp [eq]
    | cons i U L =>
      obtain ⟨j,S⟩ := card_pos_iff_exists_mem.mp (show 0 < W.card by simp at D; omega)
      obtain ⟨W,rfl⟩ := exists_cons_of_mem S
      intro h
      have h' := G i j (U + K) (by simpa using h)
      have E := L W (j ::ₘ K) (by simpa using D) (by simpa using h')
      simpa using E
  exact add_zero Y ▸ B X Y 0 Q (by simpa using H)
lemma Ę {s : ℕ} (G : Prop) (R : Ὓ (ᾕ s) → Prop)
    (x : ὜ (ᾕ s)) (D J : ᾕ s) (N : D ∈ x) (Q : J ∉ x)
    (X : Ὓ (ᾕ s)) (base q : ℕ)
    (lo : base ≤ q) (hi : q ≤ base + X.card) (E : R X)
    (὚ : ∀ (i j : ᾕ s) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (A : ∀ Z, R Z → base + (Z.filter (· ∈ x)).card = q → G) : G := by
  by_contra h
  let H := q - base
  let Y := replicate H D + replicate (X.card - H) J
  have le : H ≤ X.card := by dsimp [H]; omega
  have L : X.card = Y.card := by simp [Y]; omega
  apply h
  apply A Y (Ħ R
    (λ i j Z adj M => (὚ i j Z adj M).resolve_left h) X Y L E)
  have C (k : ℕ) : ((replicate k D).filter (· ∈ x)).card = k := by
    induction k with
    | zero => simp
    | succ k K => simp [replicate_succ,N,K]
  have B (k : ℕ) : ((replicate k J).filter (· ∈ x)).card = 0 := by
    induction k with
    | zero => simp
    | succ k K => simp [replicate_succ,Q,K]
  simp [Y,C,B,H]
  omega
section
open Matrix
variable {V R : Type*} [ὡ V] [ὢ V] [CommRing R] [IsDomain R]
def ð (i : V) (x : Ὗ V) : R := if some i = x then 1 else 0
omit [IsDomain R] in
lemma ψ (f : V → R) (x : Ὗ V) :
    ∑ i, f i * ð i x = x.elim 0 f := by
  cases x with
  | none => simp [ð]
  | some x => simp [ð,mul_ite]
def Ě (w : Ὗ V → R) (x y : V ⊕ V → Ὗ V) :
    Matrix (V ⊕ V) (V ⊕ V) R :=
  λ Ὃ e => match Ὃ with
    | .inl i => ð i (x e) - ð i (y e)
    | .inr i => ð i (x e) * w (y e) - ð i (y e) * w (x e)
lemma ű (w : Ὗ V → R) (x y : V ⊕ V → Ὗ V)
    (j : ∃ i, w (some i) ≠ w none) : (Ě w x y).det = 0 := by
  let a (i : V) := w none * (w none - w (some i))
  let b (i : V) := w (some i) - w none
  let k : V ⊕ V → R := Ὤ a b
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨k,?_,?_⟩
  · obtain ⟨i,A⟩ := j
    intro eq
    exact A (sub_eq_zero.mp (congrFun eq (Sum.inr i)))
  · funext e
    change ∑ i, k i * Ě w x y i e = 0
    rw [Fintype.sum_sum_type]
    change (∑ i, a i * (ð i (x e) - ð i (y e))) +
      (∑ i, b i * (ð i (x e) * w (y e) - ð i (y e) * w (x e))) = 0
    simp only [mul_sub,Finset.sum_sub_distrib,←mul_assoc,←Finset.sum_mul,ψ]
    cases hx : x e <;> cases hy : y e <;> simp [a,b] <;> ring
def Î (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) :
    Matrix (V ⊕ V) (V ⊕ V) R := λ e Ὃ =>
  match Ὃ with
  | .inl i => if e ∈ S then 0 else ð i (x e) - ð i (y e)
  | .inr i => if e ∈ S then ð i (x e) - ð i (y e) else 0
omit [ὢ V] [IsDomain R] in
lemma Ŧ {K : Type*} [CommRing K] (f : R →+* K)
    (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) :
    (Î x y S : Matrix _ _ R).map f = Î x y S := by
  ext e Ὃ
  cases Ὃ with
  | inl i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,Î,ð,h,l,r]
  | inr i =>
    by_cases h : e ∈ S <;> by_cases l : some i = x e <;> by_cases r : some i = y e <;>
      simp [Matrix.map_apply,Î,ð,h,l,r]
omit [IsDomain R] in
lemma õ (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V))
    (f : V ⊕ V → R) (e : V ⊕ V) :
    (Î x y S).mulVec f e = if e ∈ S then
      (x e).elim 0 (f ∘ Sum.inr) - (y e).elim 0 (f ∘ Sum.inr) else
      (x e).elim 0 (f ∘ Sum.inl) - (y e).elim 0 (f ∘ Sum.inl) := by
  change (∑ i, Î x y S e i * f i) = _
  rw [Fintype.sum_sum_type]
  by_cases h : e ∈ S <;>
    simp [Î,h,Function.comp_def,sub_mul,Finset.sum_sub_distrib] <;>
    simp only [mul_comm (ð _ _),ψ]
lemma ı (w : Ὗ V → R) (x y : V ⊕ V → Ὗ V)
    (B : ∃ i, w (some i) ≠ w none) :
    ∑ S : ὜ (V ⊕ V), (∏ e ∈ S, (w (x e) * w (y e))) *
      (Î x y S : Matrix _ _ R).det = 0 := by
  let j : Matrix (V ⊕ V) (V ⊕ V) R := Î x y ∅
  let k : Matrix (V ⊕ V) (V ⊕ V) R := λ e i =>
    (w (x e) * w (y e)) * Î x y Finset.univ e i
  let E : V ⊕ V → R := Ὤ (λ _ => 1) (λ i => w (some i))
  have D : (k + j).transpose = Matrix.diagonal E * Ě w x y := by
    ext Ὃ e
    rw [Matrix.diagonal_mul]
    cases Ὃ with
    | inl i =>
      change k e (.inl i) + j e (.inl i) = 1 * (ð i (x e) - ð i (y e))
      simp [k,j,Î]
    | inr i =>
      change k e (.inr i) + j e (.inr i) = w (some i) *
        (ð i (x e) * w (y e) - ð i (y e) * w (x e))
      simp only [k,j,Î,Finset.mem_univ,Finset.notMem_empty,
        ite_true,ite_false,add_zero]
      unfold ð
      split_ifs <;> grind
  have z : (k + j).det = 0 := by
    rw [←Matrix.det_transpose,D,Matrix.det_mul,ű _ _ _ B,mul_zero]
  have C := (Matrix.detRowAlternating (n := V ⊕ V) (R := R)).toMultilinearMap.map_add_univ k j
  change (k + j).det = ∑ S : ὜ (V ⊕ V), Matrix.det (S.piecewise k j) at C
  rw [←z,C]
  apply Finset.sum_congr rfl
  intro S _
  let g (e : V ⊕ V) := if e ∈ S then w (x e) * w (y e) else 1
  have eq : S.piecewise k j =
      Matrix.diagonal g * (Î x y S : Matrix _ _ R) := by
    ext e Ὃ
    rw [Matrix.diagonal_mul]
    by_cases h : e ∈ S <;> cases Ὃ <;>
      simp [Finset.piecewise,k,j,g,Î,h]
  rw [eq,Matrix.det_mul,Matrix.det_diagonal]
  congr 1
  simp [g,Finset.prod_ite_mem]
end
section
open Matrix MvPolynomial
variable {V : Type*} [ὢ V] [ὡ V]
noncomputable def Ç (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) : Ὗ V →₀ ℕ :=
  ∑ e ∈ S, (Finsupp.single (x e) 1 + Finsupp.single (y e) 1)
lemma ò (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) :
    ∑ v, Ç x y S v = 2 * S.card := by
  induction S using ᾄ with
  | empty => simp [Ç]
  | insert e S j ih =>
    simp only [Ç,὿ j,Finsupp.add_apply,
      ᾀ,Finsupp.single_apply,Finset.sum_ite_eq,Finset.mem_univ,
      ite_true,Finset.card_insert_of_notMem j] at *
    omega
omit [ὢ V] in
lemma ώ (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) (a : ℤ) :
    (∏ e ∈ S, (X (x e) * X (y e) : MvPolynomial (Ὗ V) ℤ)) * C a =
      monomial (Ç x y S) a := by
  induction S using ᾄ with
  | empty => simp [Ç]
  | insert e S f j =>
    rw [Finset.prod_insert f,mul_assoc,j]
    simp [X,monomial_mul,Ç,὿ f]
lemma ă [Nonempty V] (x y : V ⊕ V → Ὗ V)
    (S : ὜ (V ⊕ V)) (A : (Î x y S : Matrix _ _ ℤ).det ≠ 0) :
    ∃ T : ὜ (V ⊕ V), T ≠ S ∧ Ç x y T = Ç x y S ∧
      (Î x y T : Matrix _ _ ℤ).det ≠ 0 := by
  let P := MvPolynomial (Ὗ V) ℤ
  have z := ı (X : Ὗ V → P) x y
    (show ∃ i : V, (X (some i) : P) ≠ X none from
      ⟨Classical.arbitrary V,by exact X_injective.ne (by simp)⟩)
  have eq (T : ὜ (V ⊕ V)) :
      (Î x y T : Matrix _ _ P).det = C (Î x y T : Matrix _ _ ℤ).det := by
    rw [RingHom.map_det]
    exact Ὣ Matrix.det (Ŧ C x y T).symm
  simp only [eq,ώ] at z
  let d := Ç x y S
  have B := Ὣ (coeff d) z
  simp only [coeff_sum,coeff_zero,coeff_monomial] at B
  by_contra! unique
  apply A
  have k : (∑ T : ὜ (V ⊕ V), if Ç x y T = d then
      (Î x y T : Matrix _ _ ℤ).det else 0) =
      (Î x y S : Matrix _ _ ℤ).det := by
    rw [Finset.sum_eq_single S]
    · simp [d]
    · intro T _ ne
      split_ifs with h
      · exact unique T ne h
      · rfl
    · simp
  simpa [←k,eq_comm] using B
def Ó (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) : Prop :=
  ∀ v, Ὡ (λ a b => ∃ e ∈ S, x e = a ∧ y e = b) none v
omit [ὢ V] [ὡ V] in
lemma Ą (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) :
    Ó x y S ↔ ∀ f : V → ℤ,
      (∀ e ∈ S, (x e).elim 0 f = (y e).elim 0 f) → ∀ i, f i = 0 := by
  constructor
  · intro B f C i
    have D (u v) (h : Ὡ (λ a b => ∃ e ∈ S, x e = a ∧ y e = b) u v) :
        u.elim 0 f = v.elim 0 f := by
      induction h with
      | rel _ _ h => obtain ⟨e,H,rfl,rfl⟩ := h; exact C e H
      | refl => rfl
      | symm _ _ _ F => exact F.symm
      | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
    exact (D _ _ (B (some i))).symm
  · intro j
    let rel := Ὡ (λ a b => ∃ e ∈ S, x e = a ∧ y e = b)
    let f (v : V) : ℤ := if rel none (some v) then 0 else 1
    have k (t : Ὗ V) : t.elim 0 f = if rel none t then 0 else 1 := by
      cases t with
      | none => simp [rel,Relation.EqvGen.refl]
      | some => rfl
    have eq (e) (h : e ∈ S) : rel none (x e) ↔ rel none (y e) := by
      have A : rel (x e) (y e) := .rel _ _ ⟨e,h,rfl,rfl⟩
      exact ⟨λ a => .trans _ _ _ a A,λ a => .trans _ _ _ a (.symm _ _ A)⟩
    have zero := j f (λ e h => by rw [k,k,eq e h])
    intro v
    cases v with
    | none => exact .refl _
    | some v =>
      by_contra h
      have := zero v
      simp [f,show ¬rel none (some v) from h] at this
lemma ú (x y : V ⊕ V → Ὗ V) (S : ὜ (V ⊕ V)) :
    (Î x y S : Matrix _ _ ℤ).det ≠ 0 ↔
      Ó x y S ∧ Ó x y Sᶜ := by
  rw [Ą,Ą,ne_eq,←Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro j
    constructor
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := Ὤ (λ _ => 0) f
      apply j
      refine ⟨g,λ z => nz (congrFun z (Sum.inr i)),?_⟩
      funext e
      rw [õ]
      by_cases k : e ∈ S
      · exact (if_pos k).trans (sub_eq_zero.mpr (h e k))
      · rw [if_neg k]; cases x e <;> cases y e <;> simp [g]
    · intro f h i
      by_contra nz
      let g : V ⊕ V → ℤ := Ὤ f (λ _ => 0)
      apply j
      refine ⟨g,λ z => nz (congrFun z (Sum.inl i)),?_⟩
      funext e
      rw [õ]
      by_cases k : e ∈ S
      · rw [if_pos k]; cases x e <;> cases y e <;> simp [g]
      · exact (if_neg k).trans (sub_eq_zero.mpr (h e (by simpa using k)))
  · rintro ⟨B,C⟩ ⟨g,ne,eq⟩
    apply ne
    have A (e) := (õ x y S g e).symm.trans (congrFun eq e)
    funext i
    cases i with
    | inr i => exact B (g ∘ Sum.inr) (λ e h => sub_eq_zero.mp ((if_pos h).symm.trans (A e))) i
    | inl i => exact C (g ∘ Sum.inl) (λ e h =>
        sub_eq_zero.mp ((if_neg (Finset.mem_compl.mp h)).symm.trans (A e))) i
lemma ĝ [Nonempty V] (x y : V ⊕ V → Ὗ V)
    (S : ὜ (V ⊕ V)) (h : Ó x y S) (j : Ó x y Sᶜ) :
    ∃ T : ὜ (V ⊕ V), T ≠ S ∧ Ç x y T = Ç x y S ∧
      Ó x y T ∧ Ó x y Tᶜ := by
  obtain ⟨T,ne,f,q⟩ := ă x y S
    ((ú x y S).mpr ⟨h,j⟩)
  exact ⟨T,ne,f,(ú x y T).mp q⟩
lemma ř {s : ℕ} [Nonempty (ᾕ s)]
    (A B : ᾕ (s+1) ≃ Ὗ (ᾕ s)) :
    let left : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) :=
      Ὤ (λ i => A i.castSucc) (λ i => B i.castSucc)
    let right : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) :=
      Ὤ (λ i => A i.succ) (λ i => B i.succ)
    let k := Finset.univ.map (ὰ (α := ᾕ s) (β := ᾕ s))
    ∃ T : ὜ (ᾕ s ⊕ ᾕ s), T ≠ k ∧
      Ç left right T = Ç left right k ∧
      Ó left right T ∧ Ó left right Tᶜ ∧
      (∃ i : ᾕ s, Sum.inr i ∉ T) ∧ (∃ j : ᾕ s, Sum.inl j ∈ T) := by
  intro left right k
  suffices both : Ó left right k ∧ Ó left right kᶜ by
    obtain ⟨T,ne,d,D,C⟩ := ĝ left right k both.1 both.2
    have card : T.card = k.card := by
      have h := ò left right T
      rw [d,ò] at h
      omega
    refine ⟨T,ne,d,D,C,?_,?_⟩
    · by_contra! all
      apply ne
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le _ card.le
      intro e H
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp H
      exact all i
    · by_contra! none
      apply ne
      apply Finset.eq_of_subset_of_card_le _ card.ge
      rintro (i|i) hi
      · exact False.elim (none i hi)
      · simp [k]
  constructor
  all_goals rw [Ą]; intro f H i
  · have G (j : ᾕ s) : (B j.castSucc).elim 0 f = (B j.succ).elim 0 f :=
      H (.inr j) (by simp [k])
    have all (j : ᾕ (s+1)) : (B 0).elim 0 f = (B j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j J => exact J.trans (G j)
    simpa using (all (B.symm (some i))).symm.trans (all (B.symm none))
  · have G (j : ᾕ s) : (A j.castSucc).elim 0 f = (A j.succ).elim 0 f :=
      H (.inl j) (by simp [k])
    have all (j : ᾕ (s+1)) : (A 0).elim 0 f = (A j).elim 0 f := by
      induction j using Fin.induction with
      | zero => rfl
      | succ j J => exact J.trans (G j)
    simpa using (all (A.symm (some i))).symm.trans (all (A.symm none))
end
section
variable {V : Type*} [ὢ V] [ὡ V]
def Û (E : Ὓ (὞ V)) : Ὓ V := E.bind Sym2.toMultiset
end
lemma Ŏ {V : Type*} [ὢ V] [ὡ V]
    (G : ὣ V) [DecidableRel G.Adj] (deg : G.IsCycles) (v : V)
    (E : (G.neighborSet v).Nonempty) (B : ∀ a b, G.Adj a b → G.Reachable v a) :
    ∃ C : ὥ (ὤ V), C.length = G.edgeFinset.card ∧
      (C.edges : Ὓ (὞ V)) = G.edgeFinset.val := by
  let K := G.connectedComponentMk v
  obtain ⟨p,J,verts⟩ := deg.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := K) (v := v) rfl E
  have mem (e : ὞ V) : e ∈ p.edges ↔ e ∈ G.edgeFinset := by
    constructor
    · exact λ h => ᾋ.mpr (p.edges_subset_edgeSet h)
    · intro h
      induction e using ὲ with
      | h a b =>
        have adj := ᾋ.mp h
        have L : a ∈ p.toSubgraph.verts := by
          rw [verts]
          exact ConnectedComponent.sound (B a b adj).symm
        have := (J.adj_toSubgraph_iff_of_isCycles deg L b).mpr adj
        exact p.mem_edges_toSubgraph.mp this
  have edges : (p.edges : Ὓ (὞ V)) = G.edgeFinset.val := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ p.edges
    · exact (ὴ.mp (show (p.edges : Ὓ (὞ V)).Nodup from J.isTrail.edges_nodup) _ h).trans
        (ὴ.mp G.edgeFinset.nodup _ ((mem e).mp h)).symm
    · exact (ᾌ.mpr h).trans (ᾌ.mpr (λ Y => h ((mem e).mpr Y))).symm
  have sub (e) (U : e ∈ p.edges) : e ∈ (ὤ V).edgeSet := by
    induction e using ὲ with
    | h a b => exact (show G.Adj a b from p.edges_subset_edgeSet U).ne
  let q := p.transfer (ὤ V) sub
  have X : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    have H := Walk.isCycle_iff_isPath_tail_and_le_length.mp J
    refine ⟨?_,by simpa [q] using H.2⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by simp [q]; have := J.three_le_length; omega))]
    simpa [q] using J.support_nodup
  refine ⟨⟨v,q,X⟩,?_,?_⟩
  · have Q := Ὣ Multiset.card edges
    change q.length = _
    simpa [q] using Q
  · change (q.edges : Ὓ (὞ V)) = _
    simpa [q] using edges
lemma ũ {V : Type*} [ὡ V] [ὢ V]
    (E : Ὓ (὞ V)) (simple : ∀ z, s(z,z) ∉ E) (x : V) :
    (∑ y, E.count s(x,y)) = (Û E).count x := by
  induction E using ί with
  | empty => simp [Û]
  | cons e E B =>
    induction e using ὲ with
    | h a b =>
      have ne : a ≠ b := by rintro rfl; exact simple a (by simp)
      have tail (z : V) : s(z,z) ∉ E := λ h => simple z (by simp [h])
      have j : Û (s(a,b) ::ₘ E) = a ::ₘ b ::ₘ Û E := by
        rw [Û,cons_bind]
        change ({a,b} : Ὓ V) + E.bind Sym2.toMultiset = _
        simp [Û]
      simp only [count_cons,ᾀ,B tail,j]
      by_cases k : x = a
      · subst x
        have eq (y : V) : s(a,y) = s(a,b) ↔ y = b := by simp [ne]
        simp [eq,ne]
      by_cases A : x = b
      · subst x
        have eq (y : V) : s(b,y) = s(a,b) ↔ y = a := by simp [k]
        simp [eq,k]
      · have eq (y : V) : s(x,y) ≠ s(a,b) := by simp [k,A]
        simp [eq,k,A]
lemma ż {V : Type*} [ὡ V] [ὢ V]
    (E : Ὓ (὞ V)) (P : E.Nodup) (simple : ∀ z, s(z,z) ∉ E)
    (H : ∀ x ∈ Û E, (Û E).count x = 2)
    (v w : V) (K : s(v,w) ∈ E)
    (D : ∀ x y, s(x,y) ∈ E → Relation.ReflTransGen (λ a b => s(a,b) ∈ E) v x) :
    ∃ C : ὥ (ὤ V), C.length = E.card ∧ (C.edges : Ὓ _) = E := by
  let G : ὣ V := {
    Adj := λ a b => s(a,b) ∈ E
    symm := ⟨λ a b h => ά ▸ h⟩
    loopless := ⟨simple⟩ }
  have mem (e : ὞ V) : e ∈ G.edgeFinset ↔ e ∈ E := by
    induction e using ὲ with
    | h a b => exact mem_edgeFinset
  have edges : G.edgeFinset.val = E := by
    apply Multiset.ext.mpr
    intro e
    by_cases h : e ∈ E
    · exact (ὴ.mp G.edgeFinset.nodup e ((mem e).mpr h)).trans
        (ὴ.mp P e h).symm
    · exact (ᾌ.mpr (λ X => h ((mem e).mp X))).trans (ᾌ.mpr h).symm
  have deg : G.IsCycles := by
    intro x J
    obtain ⟨a,Y⟩ := J
    have W : x ∈ Û E := mem_bind.mpr
      ⟨s(x,a),Y,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
    have B : G.neighborFinset x = Finset.univ.filter (λ y => s(x,y) ∈ E) := by
      ext y; simp only [mem_neighborFinset,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
    have count (y : V) : E.count s(x,y) = if s(x,y) ∈ E then 1 else 0 := by
      split_ifs with h
      · exact ὴ.mp P _ h
      · exact ᾌ.mpr h
    have eq := ũ E simple x
    simp_rw [count] at eq
    rw [←Finset.card_filter,←B,H x W] at eq
    rw [Set.ncard_eq_toFinset_card,←eq]
    congr 1
    ext y; simp
  have L (x y : V) (h : G.Adj x y) : G.Reachable v x := by
    have Q := D x y h
    clear h
    induction Q with
    | refl => exact .rfl
    | tail _ last U => exact U.trans (show G.Adj _ _ from last).reachable
  obtain ⟨C,l,e⟩ := Ŏ G deg v ⟨w,K⟩ L
  exact ⟨C,l.trans (Ὣ Multiset.card edges),e.trans edges⟩
section
variable {V D : Type*} [ὡ V] [ὡ D]
def Þ (S : ὜ D) (a b : D → V) (L : D → Ὕ V) :=
  ∑ e ∈ S, À (a e) (L e) (b e)
def Ö (S : ὜ D) (a b : D → V) : Ὓ V :=
  ∑ e ∈ S, ({a e,b e} : Ὓ V)
def à (S : ὜ D) (L : D → Ὕ V) : Ὓ V :=
  ∑ e ∈ S, (L e : Ὓ V)
omit [ὡ V] [ὡ D] in
lemma Ź (a b : V) (L : Ὕ V) :
    Û (À a L b) = a ::ₘ b ::ₘ ((L : Ὓ V) + L) := by
  induction L generalizing a with
  | nil => simp [À,Û]; rfl
  | cons t L j =>
    change Û (s(a,t) ::ₘ À t L b) = _
    rw [Û,cons_bind]
    change ({a,t} : Ὓ V) + Û (À t L b) = _
    rw [j,show ({a,t} : Ὓ V) = {a} + {t} from (ᾏ ..).symm]
    simp only [←Multiset.cons_coe,←ᾏ]; abel
omit [ὡ V] in
lemma Ŋ (S : ὜ D) (a b : D → V) (L : D → Ὕ V) :
    Û (Þ S a b L) = Ö S a b + à S L + à S L := by
  induction S using ᾄ with
  | empty => simp [Þ,Ö,à,Û]
  | insert t S k j =>
    simp only [Þ,Ö,à,὿ k] at j ⊢
    rw [show ∀ E F : Ὓ (὞ V), Û (E+F) = Û E + Û F
      from λ E F => add_bind E F Sym2.toMultiset,Ź,j]
    rw [show ({a t,b t} : Ὓ V) = {a t} + {b t} from (ᾏ ..).symm]
    simp only [←ᾏ]; abel
omit [ὡ V] [ὡ D] in
lemma Ů (E : Ὓ (὞ V)) (a b : V) (L : Ὕ V)
    (sub : ∀ e ∈ À a L b, e ∈ E) :
    ∀ t ∈ a :: (L ++ [b]), Relation.ReflTransGen (λ i j => s(i,j) ∈ E) a t := by
  induction L generalizing a with
  | nil =>
    intro t k
    simp at k
    rcases k with rfl|rfl
    · exact .refl
    · exact .single (sub _ (by simp [À]))
  | cons w L q =>
    intro t k
    rcases ᾈ.mp k with rfl|h
    · exact .refl
    · exact (.single (sub _ (by simp [À])) : Relation.ReflTransGen _ a w).trans
        (q w (λ e v => sub e (by simp [À,v])) t h)
omit [ὡ V] [ὡ D] in
lemma Ρ (a b t u : V) (L : Ὕ V) (h : s(t,u) ∈ À a L b) :
    t ∈ a :: (L ++ [b]) := by
  induction L generalizing a with
  | nil => simp [À] at h ⊢; grind
  | cons w L f =>
    rcases Multiset.mem_cons.mp h with eq|tail
    · simp at eq ⊢; grind
    · exact ώ _ (f w tail)
omit [ὡ V] in
lemma ἃ (S : ὜ D) (a b : D → V) (L : D → Ὕ V) :
    (Þ S a b L).card = ∑ e ∈ S, ((L e).length+1) := by
  have j (x y : V) (K : Ὕ V) : (À x K y).card = K.length + 1 := by
    induction K generalizing x with
    | nil => simp [À]
    | cons v K k => simp [À,k]
  change (Þ S a b L).card = _
  induction S using ᾄ with
  | empty => simp [Þ]
  | insert i S q k =>
    unfold Þ at k ⊢
    rw [὿ q,card_add,j,k,὿ q]
lemma Ĭ [ὢ V] (S : ὜ D) (a b : D → V) (L : D → Ὕ V)
    (ᾙ : (Þ S a b L).Nodup) (A : ∀ z, s(z,z) ∉ Þ S a b L)
    (deg : ∀ z ∈ Ö S a b, (Ö S a b).count z = 2)
    (q : (à S L).Nodup) (X : Disjoint (Ö S a b) (à S L))
    (e₀ : D) (W : e₀ ∈ S)
    (Y : ∀ e ∈ S, Ὡ (λ u v => ∃ i ∈ S, a i = u ∧ b i = v) (a e₀) (a e)) :
    ∃ C : ὥ (ὤ V), (C.edges : Ὓ _) = Þ S a b L ∧
      C.length = ∑ e ∈ S, ((L e).length+1) := by
  let E := Þ S a b L
  let Q := Relation.ReflTransGen (λ i j => s(i,j) ∈ E)
  have sub (i) (K : i ∈ S) (k) (ᾛ : k ∈ À (a i) (L i) (b i)) : k ∈ E :=
    Multiset.mem_of_le (Finset.single_le_sum (f := λ i => À (a i) (L i) (b i))
      (λ _ _ => zero_le _) K) ᾛ
  have symm (u v : V) (h : Q u v) : Q v u := by
    induction h with
    | refl => exact .refl
    | tail prev last P => exact (.single (ά ▸ last) : Q _ _).trans P
  have U (u v : V) (h : Ὡ (λ u v => ∃ i ∈ S, a i = u ∧ b i = v) u v) :
      Q u v := by
    induction h with
    | rel _ _ h =>
      obtain ⟨i,K,rfl,rfl⟩ := h
      exact Ů E _ _ _ (sub i K) _ (by simp)
    | refl => exact .refl
    | symm _ _ _ P => exact symm _ _ P
    | trans _ _ _ _ _ P ᾗ => exact P.trans ᾗ
  have H (x y : V) (h : s(x,y) ∈ E) : Q (a e₀) x := by
    have J (ᾖ : ὜ D) (m : s(x,y) ∈ Þ ᾖ a b L) :
        ∃ i ∈ ᾖ, s(x,y) ∈ À (a i) (L i) (b i) := by
      induction ᾖ using ᾄ with
      | empty => simp [Þ] at m
      | insert i ᾖ K P =>
        simp only [Þ,὿ K,mem_add] at m
        rcases m with h|h
        · exact ⟨i,Finset.mem_insert_self ..,h⟩
        · obtain ⟨j,ᾜ,ᾗ⟩ := P h
          exact ⟨j,Finset.mem_insert_of_mem ᾜ,ᾗ⟩
    obtain ⟨i,K,h⟩ := J S h
    exact (U _ _ (Y i K)).trans
      (Ů _ _ _ _ (sub i K) _ (Ρ _ _ _ _ _ h))
  have B (t : V) (h : t ∈ Û E) : (Û E).count t = 2 := by
    change t ∈ Û (Þ S a b L) at h
    rw [Ŋ] at h
    change (Û (Þ S a b L)).count t = _
    rw [Ŋ,ᾎ,ᾎ]
    by_cases Z : t ∈ Ö S a b
    · have ᾘ : t ∉ à S L := Multiset.disjoint_left.mp X Z
      simp [deg _ Z,ᾌ.mpr ᾘ]
    · have mem : t ∈ à S L := by simpa [Z] using h
      simp [ᾌ.mpr Z,ὴ.mp q _ mem]
  have first : ∃ w, s(a e₀,w) ∈ E := by
    cases h : L e₀ with
    | nil => exact ⟨b e₀,sub _ W _ (by simp [h,À])⟩
    | cons t ts => exact ⟨t,sub _ W _ (by simp [h,À])⟩
  obtain ⟨w,ᾚ⟩ := first
  obtain ⟨C,l,e⟩ := ż E ᾙ A B _ _ ᾚ H
  refine ⟨C,e,l.trans ?_⟩
  exact ἃ S a b L
end
lemma ζ {V : Type*} (L : Ὕ V) (h : 2 ≤ L.length) :
    ∃ q M p, L = q :: (M ++ [p]) := by
  obtain ⟨q,W,rfl⟩ := ὼ (show L ≠ [] by rintro rfl; simp at h)
  obtain ⟨p,M,e⟩ := ὼ (show W.reverse ≠ [] by simp; rintro rfl; simp at h)
  exact ⟨q,M.reverse,p,by simpa using Ὣ (λ w => q :: w.reverse) e⟩
lemma Ż {V} (u p : V) (L : Ὕ V) :
    À u (L ++ [p]) u = À p (u :: L) p := by
  rw [á u p u L [],À,À,←singleton_add,add_comm]
lemma ἄ {V} (x y u v : V) (L : Ὕ V) (f : s(u,v) ∈ À x L y) :
    u ∈ x :: (L ++ [y]) := by
  induction L generalizing x with
  | nil => simp [À] at f ⊢; grind
  | cons t L j =>
    rcases Multiset.mem_cons.mp f with h|h
    · simp at h ⊢; grind
    · exact ώ _ (j _ h)
lemma ϳ {n} (C : ὥ (ὤ (ᾕ n))) (u v : ᾕ n)
    (D : s(u,v) ∈ C.edges) :
    ∃ q M, (u :: v :: (M ++ [q])).Nodup ∧
      (C.edges : Ὓ (὞ (ᾕ n))) = À u (v :: (M ++ [q])) u ∧
      C.length = M.length + 3 := by
  obtain ⟨L,B,E,A,edges,_⟩ := í C u (C.walk.fst_mem_support_of_mem_edges D)
  obtain ⟨i,M,j,rfl⟩ := ζ L E
  have mem : s(u,v) ∈ À u (i :: (M ++ [j])) u := edges ▸ D
  rw [À,á i j u M []] at mem
  have ne : u ≠ i ∧ u ≠ j ∧ u ∉ M := by simp [List.nodup_cons] at B; grind
  have choose : v = i ∨ v = j := by
    rcases Multiset.mem_cons.mp mem with eq|h
    · simp at eq; grind
    · rcases mem_add.mp h with h|h
      · have := ἄ _ _ _ _ _ h
        simp_all
      · simp [À] at h; grind
  rcases choose with rfl|rfl
  · exact ⟨j,M,B,edges,by simp at A; omega⟩
  · refine ⟨i,M.reverse,?_,?_,by simp at A ⊢; omega⟩
    · simp [List.nodup_cons,ὸ] at B ⊢; grind
    · rw [edges]
      simpa [List.reverse_cons,List.append_assoc] using (ĥ u u (i :: (M ++ [v]))).symm
def æ {s : ℕ} (T : ὜ (ᾕ s ⊕ ᾕ s)) (b : ᾕ s → ᾕ s ⊕ ᾕ s) :
    ὜ (ᾕ (s+1)) := (Finset.univ.filter (λ i => b i ∈ T)).image Fin.castSucc
lemma Ő {s : ℕ} [Nonempty (ᾕ s)]
    (A B : ᾕ (s+1) ≃ Ὗ (ᾕ s)) (k H : Ὓ (ᾕ (s+1)))
    (gap : k.card+2 ≤ H.card) (G : Prop) (R : Ὓ (ᾕ (s+1)) → Prop)
    (J : R H)
    (὚ : ∀ (i j : ᾕ (s+1)) Z, (i.val + 1 = j.val ∨ j.val + 1 = i.val) →
      R (i ::ₘ Z) → G ∨ R (j ::ₘ Z))
    (C :
      let l : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) :=
        Ὤ (λ i => A i.castSucc) (λ i => B i.castSucc)
      let r : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) :=
        Ὤ (λ i => A i.succ) (λ i => B i.succ)
      let E := Finset.univ.map (ὰ (α := ᾕ s) (β := ᾕ s))
      ∀ T : ὜ (ᾕ s ⊕ ᾕ s), Ç l r T = Ç l r E →
        Ó l r T → Ó l r Tᶜ → ∀ Z, R Z →
        (k.filter (· ∈ æ T Sum.inl)).card +
          (Z.filter (· ∈ insert (Ὥ s) (æ T Sum.inr))).card = k.card+1 → G) : G := by
  obtain ⟨T,_,deg,c₁,c₂,⟨j,K⟩,_⟩ := ř A B
  have D : j.castSucc ∉ insert (Ὥ s) (æ T Sum.inr) := by
    intro h
    rcases Finset.mem_insert.mp h with e|h
    · have eq := Ὣ Fin.val e
      have := j.isLt
      simp at eq
      omega
    · obtain ⟨i,Q,eq⟩ := Finset.mem_image.mp h
      have e : i = j := Fin.ext (Ὣ (λ z : ᾕ (s+1) => z.val) eq)
      exact K (e ▸ (Finset.mem_filter.mp Q).2)
  have bound : (k.filter (· ∈ æ T Sum.inl)).card ≤ k.card :=
    Multiset.card_le_card (Multiset.filter_le ..)
  exact Ę G R _ (Ὥ s) j.castSucc (Finset.mem_insert_self ..)
    D H _ (k.card+1) (by omega) (by omega) J ὚ (C T deg c₁ c₂)
lemma ϖ {D V : Type*} [ὡ D] [ὡ V]
    (S : ὜ D) (x y : D → V) (v : V) :
    (Ö S x y).count v =
      ∑ e ∈ S, ((if v = x e then 1 else 0) + (if v = y e then 1 else 0)) := by
  induction S using ᾄ with
  | empty => simp [Ö]
  | insert e S k j =>
    unfold Ö at j ⊢
    rw [὿ k,὿ k,ᾎ,j]
    congr 1
    change count v (x e ::ₘ {y e}) = _
    simp [count_cons,count_singleton,add_comm]
lemma Μ {V W : Type*} [ὡ V] [ὡ W]
    (x y : V ⊕ V → Ὗ V) (j : Ὗ V → W) (S T : ὜ (V ⊕ V))
    (B : Ç x y S = Ç x y T) :
    Ö S (j ∘ x) (j ∘ y) = Ö T (j ∘ x) (j ∘ y) := by
  have z : Ö S x y = Ö T x y := by
    ext v
    have A (U : ὜ (V ⊕ V)) : Ç x y U v = (Ö U x y).count v := by
      rw [ϖ]
      induction U using ᾄ with
      | empty => simp [Ç]
      | insert e U D C =>
        unfold Ç at C ⊢
        rw [὿ D,὿ D,Finsupp.add_apply,C,Finsupp.add_apply]
        simp only [Finsupp.single_apply,eq_comm]
    exact (A S).symm.trans ((Ὣ (λ f : Ὗ V →₀ ℕ => f v) B).trans (A T))
  have k (U : ὜ (V ⊕ V)) : (Ö U x y).map j =
      Ö U (j ∘ x) (j ∘ y) := by
    induction U using ᾄ with
    | empty => simp [Ö]
    | insert e U D C =>
      unfold Ö at C ⊢
      simp only [὿ D,map_add,C]
      rfl
  rw [←k,←k,z]
section
variable {V : Type*}
def Ä (B : Ὕ (V × Ὕ V)) := B.flatMap (λ p => p.1 :: p.2)
lemma ϙ [ὡ V] (J : ὜ V) (k : Ὕ V) :
    ∃ (L : Ὕ V) (B : Ὕ (V × Ὕ V)), k = L ++ Ä B ∧
      (∀ x ∈ L, x ∉ J) ∧ ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J := by
  induction k with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons x k z =>
    obtain ⟨L,B,rfl,j,ὃ⟩ := z
    by_cases q : x ∈ J
    · exact ⟨[],(x,L)::B,rfl,by simp,by simpa using And.intro (And.intro q j) ὃ⟩
    · exact ⟨x::L,B,rfl,by simpa using And.intro q j,ὃ⟩
lemma Λ {B : Ὕ (V × Ὕ V)} (g : (Ä B).Nodup) :
    (B.map Ὢ).Nodup := by
  induction B with
  | nil => simp
  | cons p B j =>
    simp only [Ä,List.flatMap_cons,List.cons_append,ᾅ,
      ὸ,List.mem_append,not_or] at g
    simp only [ᾓ,ᾅ,ᾇ,not_exists]
    refine ⟨?_,j g.2.2.1⟩
    rintro t ⟨ht,eq⟩
    exact g.1.2 (ᾉ.mpr ⟨t,ht,by simp [eq]⟩)
lemma ċ (B : Ὕ (V × Ὕ V)) :
    (B.flatMap Prod.snd).Sublist (Ä B) := by
  induction B with
  | nil => exact .slnil
  | cons p B g =>
    exact List.Sublist.cons _ (g.append_left p.2)
lemma ϯ (B : Ὕ (V × Ὕ V)) :
    (Ä B).length = B.length + (B.map (λ p => p.2.length)).sum := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    simp only [Ä,List.flatMap_cons,List.length_append,List.length_cons,ᾓ,
      List.sum_cons] at *
    omega
lemma ο [ὡ V] (J : ὜ V) (B : Ὕ (V × Ὕ V))
    (ὄ : ∀ p ∈ B, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J) (x : V) :
    x ∈ B.map Ὢ ↔ x ∈ Ä B ∧ x ∈ J := by
  simp only [ᾇ,Ä,ᾉ,ᾈ]
  constructor
  · rintro ⟨p,h,rfl⟩
    exact ⟨⟨p,h,Or.inl rfl⟩,(ὄ p h).1⟩
  · rintro ⟨⟨p,h,eq|mem⟩,hx⟩
    · exact ⟨p,h,eq.symm⟩
    · exact False.elim ((ὄ p h).2 _ mem hx)
lemma Ň {n} (C : Ë n) (x : ᾕ n) :
    x ∈ Á C ↔ x ∈ C.walk.support := by
  simp only [Á,ᾆ]
  constructor
  · exact ὺ
  · intro h
    rw [← C.walk.cons_tail_support,ᾈ] at h
    rcases h with rfl|h
    · rw [← C.walk.support_tail_of_not_nil C.isCycle.not_nil]
      exact C.walk.tail.end_mem_support
    · exact h
structure Ê {n : ℕ} (C : Ë n) (J : ὜ (ᾕ n)) where
  first : ᾕ n
  ἦ : Ὕ (ᾕ n)
  ὃ : Ὕ (ᾕ n × Ὕ (ᾕ n))
  ἧ : first ∈ J
  ὄ : ∀ p ∈ (first,ἦ) :: ὃ, p.1 ∈ J ∧ ∀ x ∈ p.2, x ∉ J
  simple : (first :: (ἦ ++ Ä ὃ)).Nodup
  Ἠ : ∀ x, x ∈ first :: (ἦ ++ Ä ὃ) ↔ x ∈ Á C
  Ἡ : (C.edges : Ὓ _) = À first (ἦ ++ Ä ὃ) first
  length_eq : C.length = (ἦ ++ Ä ὃ).length + 1
lemma Ď {n} (C : Ë n) {J : ὜ (ᾕ n)} (sub : J ⊆ Á C)
    {x} (w : x ∈ J) : ∃ D : Ê C J, D.first = x := by
  obtain ⟨z,E,_,q,edges,k⟩ := í C x ((Ň C x).mp (sub w))
  obtain ⟨L,B,rfl,j,ὄ⟩ := ϙ J z
  exact ⟨⟨x,L,B,w,by simpa using And.intro (And.intro w j) ὄ,E,
    λ v => (k v).trans (Ň C v).symm,edges,q⟩,rfl⟩
lemma Υ (p : V × Ὕ V) (B : Ὕ (V × Ὕ V)) (z : V) :
    À p.1 (p.2 ++ Ä B) z = ∑ i : ᾕ (p::B).length,
      À ((p::B).get i).1 ((p::B).get i).2 (((p::B)[i.val+1]?).elim z Ὢ) := by
  induction B generalizing p with
  | nil => simp [Ä]
  | cons q B j =>
    conv_rhs => change ∑ i : ᾕ ((q :: B).length+1), _
    rw [Fin.sum_univ_succ]
    change À p.1 (p.2 ++ q.1 :: (q.2 ++ Ä B)) z = _
    rw [á,j q]
    rfl
namespace Ê
variable {n} {C : Ë n} {J : ὜ (ᾕ n)} (D : Ê C J)
def ἥ := (D.first,D.ἦ) :: D.ὃ
def ὎ := D.ἥ.flatMap Prod.snd
lemma ὏ : D.὎.Nodup :=
  D.simple.sublist (ċ D.ἥ)
lemma ὐ (x) (f : x ∈ D.὎) : x ∈ Á C ∧ x ∉ J := by
  obtain ⟨p,g,d⟩ := ᾉ.mp f
  exact ⟨(D.Ἠ x).mp ((ċ D.ἥ).subset f),
    (D.ὄ p g).2 x d⟩
lemma ὑ : (C.edges : Ὓ _) = ∑ i : ᾕ D.ἥ.length,
    À (D.ἥ.get i).1 (D.ἥ.get i).2
      ((D.ἥ[i.val+1]?).elim D.first Ὢ) :=
  D.Ἡ.trans (Υ (D.first,D.ἦ) D.ὃ D.first)
lemma ὒ (sub : J ⊆ Á C) : (D.ἥ.map Ὢ).toFinset = J := by
  ext x
  rw [ᾆ,ο J D.ἥ D.ὄ]
  change (x ∈ D.first :: (D.ἦ ++ Ä D.ὃ) ∧ _) ↔ _
  rw [D.Ἠ]
  exact ⟨And.right,λ h => ⟨sub h,h⟩⟩
lemma ὓ (sub : J ⊆ Á C) : D.ἥ.length = J.card := by
  have f := Ὣ Finset.card (D.ὒ sub)
  simpa only [ύ (Λ (B := D.ἥ) D.simple),List.length_map] using f
def ὔ : Ὓ (ᾕ D.ἥ.length) :=
  Finset.univ.val.bind (λ i => replicate (D.ἥ.get i).2.length i)
lemma ὕ : C.length = D.ἥ.length + D.ὔ.card := by
  have j := ϯ D.ἥ
  have k : D.ὔ.card = (D.ἥ.map (λ p => p.2.length)).sum := by
    simp only [ὔ,card_bind,ᾑ,card_replicate]
    change ∑ i : ᾕ D.ἥ.length, (D.ἥ.get i).2.length = _
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) (by simp)
  rw [k,←j]
  simpa [ἥ,Ä] using D.length_eq
noncomputable def ὖ (sub : J ⊆ Á C) : ᾕ D.ἥ.length ≃ J := by
  let f : ᾕ D.ἥ.length → J := λ i =>
    ⟨(D.ἥ.get i).1,(D.ὄ _ (D.ἥ.get_mem i)).1⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    have k := (Λ (B := D.ἥ) D.simple).injective_get
    have eq := Ὣ Subtype.val h
    have H := k (a₁ := i.cast ((List.length_map Ὢ).symm)) (a₂ := j.cast ((List.length_map Ὢ).symm))
    have eq' := H (by simpa [List.get_eq_getElem] using (show (D.ἥ.get i).1 = (D.ἥ.get j).1 from eq))
    exact Fin.ext (Ὣ (λ t : ᾕ (D.ἥ.map Ὢ).length => t.val) eq')
  · intro x
    obtain ⟨x,h⟩ := x
    rw [← D.ὒ sub,ᾆ,ᾇ] at h
    obtain ⟨p,h,e⟩ := h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact ⟨i,Subtype.ext e⟩
end Ê
lemma Ū {n} {A B : Ë n}
    (D : Ê A (Á A ∩ Á B))
    (E : Ê B (Á A ∩ Á B)) :
    (D.὎ ++ E.὎).Nodup := by
  rw [ὸ]
  refine ⟨D.὏,E.὏,?_⟩
  rintro x hx y hy rfl
  have h := D.ὐ x hx
  exact h.2 (Finset.mem_inter.mpr ⟨h.1,(E.ὐ x hy).1⟩)
lemma Ũ {n} (A B : Ë n)
    (K : 2 ≤ (Á A ∩ Á B).card) (gap : A.length + 2 ≤ B.length) :
    let J := Á A ∩ Á B
    ∃ (s : ℕ) (_ : Nonempty (ᾕ s)) (D : Ê A J) (E : Ê B J)
      (d : D.ἥ.length = s+1) (e : E.ἥ.length = s+1)
      (k : Ὗ (ᾕ s) ≃ J)
      (H G : ᾕ (s+1) ≃ Ὗ (ᾕ s)),
      (∀ i, (k (H (Ὦ d i))).val = (D.ἥ.get i).1) ∧
      (∀ i, (k (G (Ὦ e i))).val = (E.ἥ.get i).1) ∧
      (D.ὔ.map (Ὦ d)).card + 2 ≤ (E.ὔ.map (Ὦ e)).card := by
  let J := Á A ∩ Á B
  change 2 ≤ J.card at K
  let s := J.card - 1
  have j : J.card = s+1 := by dsimp [s]; omega
  obtain ⟨x,L⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
  obtain ⟨D,_⟩ := Ď A (J := J) ᾃ L
  obtain ⟨E,_⟩ := Ď B (J := J) ᾂ L
  have d := (D.ὓ ᾃ).trans j
  have e := (E.ὓ ᾂ).trans j
  let w : J ≃ Ὗ (ᾕ s) := (Fintype.equivFinOfCardEq (by simpa using j)).trans (finSuccEquiv s)
  let H := ((finCongr d.symm).trans (D.ὖ ᾃ)).trans w
  let G := ((finCongr e.symm).trans (E.ὖ ᾂ)).trans w
  refine ⟨s,⟨⟨0,by omega⟩⟩,D,E,d,e,w.symm,H,G,?_,?_,?_⟩
  · intro i; simp [H,Ê.ὖ]
  · intro i; simp [G,Ê.ὖ]
  · simp only [card_map]
    have := D.ὕ
    have := E.ὕ
    omega
end
def â {n} (e : ὧ (ᾕ n)) (C : Ë n) : Ë n :=
  let f := (Iso.completeGraph e).toHom
  ⟨e C.base, C.walk.map f, C.isCycle.map (f := f) e.injective⟩
lemma ğ {n} (e : ὧ (ᾕ n)) (C : Ë n) :
    (â e C).edges = C.edges.map (Sym2.map e) := by
  apply Walk.edges_map
lemma č {n} (e : ὧ (ᾕ n)) (C : Ë n) :
    (â e C).walk.support = C.walk.support.map e := by
  apply Walk.support_map
lemma Ĕ {n} (e : ὧ (ᾕ n)) (C : Ë n) :
    (â e C).length = C.length := by
  apply Walk.length_map
section
variable {V : Type*}
lemma ϰ (S : Ὕ (V × Ὕ V)) :
    (Ä S).Perm (S.map Ὢ ++ S.flatMap Prod.snd) := by
  induction S with
  | nil => rfl
  | cons p S j =>
    simp only [Ä,List.flatMap_cons,List.cons_append,ᾓ] at j ⊢
    apply List.Perm.cons
    exact (j.append_left p.2).trans (by
      rw [←List.append_assoc,←List.append_assoc]
      exact List.perm_append_comm.append_right _)
lemma ϊ {n} {C : Ë n} {J B : ὜ (ᾕ n)} (D : Ê C J)
    (S : Ὕ (ᾕ n × Ὕ (ᾕ n))) (k : Ä S = Ä D.ἥ)
    (z : (S.map Ὢ).toFinset = B) :
    ∃ E : Ê C B, E.ἥ = S := by
  have simple : (Ä S).Nodup := k ▸ D.simple
  have A := ὸ.mp ((ϰ S).nodup_iff.mp simple)
  have ὄ (p) (G : p ∈ S) : p.1 ∈ B ∧ ∀ x ∈ p.2, x ∉ B := by
    constructor
    · rw [←z]; exact ᾆ.mpr (ᾇ.mpr ⟨p,G,rfl⟩)
    · intro x H h
      rw [←z,ᾆ] at h
      exact A.2.2 x h x (ᾉ.mpr ⟨p,G,H⟩) rfl
  cases S with
  | nil => change [] = D.first :: _ at k; cases k
  | cons p S =>
    have eq : p.1 :: (p.2 ++ Ä S) = D.first :: (D.ἦ ++ Ä D.ὃ) := k
    obtain ⟨first,tail⟩ := List.cons.inj eq
    refine ⟨⟨p.1,p.2,S,(ὄ _ (List.mem_cons_self ..)).1,ὄ,simple,?_,?_,?_⟩,?_⟩
    · intro x; rw [eq]; exact D.Ἠ x
    · rw [first,tail]; exact D.Ἡ
    · rw [tail]; exact D.length_eq
    · cases p; rfl
def ā {V W : Type*} (f : V → W) (p : V × Ὕ V) := (f p.1,p.2.map f)
lemma Ŵ {V W : Type*} (f : V → W) (S : Ὕ (V × Ὕ V)) :
    Ä (S.map (ā f)) = (Ä S).map f := by
  induction S with
  | nil => rfl
  | cons p S g =>
    simp only [Ä,ᾓ,List.flatMap_cons,List.map_append,ᾓ,
      List.cons_append,ā] at g ⊢
    rw [g]
lemma Ō {n} {C : Ë n} {J : ὜ (ᾕ n)} (D : Ê C J)
    (e : ὧ (ᾕ n)) :
    ∃ E : Ê (â e C) (J.map e.toEmbedding),
      E.ἥ = D.ἥ.map (ā e) := by
  let R := D.ὃ.map (ā e)
  have tail : D.ἦ.map e ++ Ä R = (D.ἦ ++ Ä D.ὃ).map e := by
    rw [List.map_append,←Ŵ]
  have z (x : ᾕ n) :
      x ∈ Á (â e C) ↔ e.symm x ∈ Á C := by
    change x ∈ (â e C).walk.support.tail.toFinset ↔ _
    rw [č,←List.map_tail]
    simp only [Á,ᾆ,ᾇ]
    constructor
    · rintro ⟨y,A,rfl⟩; simpa using A
    · intro h; exact ⟨e.symm x,h,e.apply_symm_apply x⟩
  have ὄ (p) (K : p ∈ D.ἥ.map (ā e)) :
      p.1 ∈ J.map e.toEmbedding ∧ ∀ x ∈ p.2, x ∉ J.map e.toEmbedding := by
    obtain ⟨q,H,rfl⟩ := ᾇ.mp K
    have h := D.ὄ q H
    refine ⟨Finset.mem_map.mpr ⟨_,h.1,rfl⟩,?_⟩
    intro x B P
    obtain ⟨y,A,rfl⟩ := ᾇ.mp B
    obtain ⟨w,G,N⟩ := Finset.mem_map.mp P
    exact (h.2 y A) (e.injective N ▸ G)
  refine ⟨⟨e D.first,D.ἦ.map e,R,Finset.mem_map.mpr ⟨_,D.ἧ,rfl⟩,ὄ,?_,?_,?_,?_⟩,rfl⟩
  · rw [tail]; exact D.simple.map e.injective
  · intro x; rw [tail,z,←D.Ἠ]
    change x ∈ (D.first :: (D.ἦ ++ Ä D.ὃ)).map e ↔ _
    rw [ᾇ]
    constructor
    · rintro ⟨y,A,rfl⟩; simpa using A
    · intro h; exact ⟨_,h,e.apply_symm_apply x⟩
  · rw [ğ,←Multiset.map_coe,D.Ἡ,ä,tail]
  · rw [Ĕ,tail,List.length_map,D.length_eq]
end
section
variable {V : Type*}
def È : ℕ → Ὕ (V × Ὕ V) → Ὓ ℕ
  | _, [] => 0
  | k, p :: S => replicate p.2.length k + È (k+1) S
lemma Χ (k : ℕ) (X Y : Ὕ (V × Ὕ V)) :
    È k (X ++ Y) = È k X + È (k+X.length) Y := by
  induction X generalizing k with
  | nil => simp [È]
  | cons p X f => simp [È,f,add_assoc,add_comm 1]
lemma Ŕ (k : ℕ) (X Y : Ὕ (V × Ὕ V)) (p u v : V) (L M : Ὕ V) :
    let j := X ++ (p,L) :: (u,v::M) :: Y
    let q := X ++ (p,L++[u]) :: (v,M) :: Y
    (k+X.length) ::ₘ È k j = (k+X.length+1) ::ₘ È k q := by
  intro j q
  simp [j,q,Χ,È,replicate_succ,←singleton_add,
    add_comm,add_assoc,add_left_comm]
lemma ň (k : ℕ) (S : Ὕ (V × Ὕ V)) (i : ℕ) (A : i < S.length) :
    (È k S).count (k+i) = S[i].2.length := by
  have q (j m : ℕ) (h : j < m) (R : Ὕ (V × Ὕ V)) :
      (È m R).count j = 0 := by
    induction R generalizing m with
    | nil => simp [È]
    | cons p R x => simp [È,count_replicate,show m ≠ j by omega,x (m+1) (by omega)]
  induction S generalizing k i with
  | nil => simp at A
  | cons p S x =>
    cases i with
    | zero => simp [È,q k (k+1) (by omega)]
    | succ i =>
      have lt : i < S.length := by simpa using A
      have ne : k ≠ k+1+i := by omega
      simpa [È,count_replicate,ne,show k+(i+1) = k+1+i by omega] using
        (show (È (k+1) S).count (k+1+i) = S[i].2.length from x (k+1) i lt)
lemma Α {W : Type*} (f : V → W) (k : ℕ) (S : Ὕ (V × Ὕ V)) :
    È k (S.map (λ p => (f p.1,p.2.map f))) = È k S := by
  induction S generalizing k with
  | nil => rfl
  | cons p S j => simp [È,j]
end
section
variable {V : Type*}
lemma ů {v : V} {S : Ὕ (V × Ὕ V)} (h : v ∈ S.map Ὢ) :
    v ∈ Ä S := by
  obtain ⟨p,d,rfl⟩ := ᾇ.mp h
  exact ᾉ.mpr ⟨p,d,by simp⟩
lemma θ {S : Ὕ (V × Ὕ V)} {X Y : Ὕ (V × Ὕ V)}
    {p u v : V} {L M : Ὕ V} (old : S = X ++ (p,L) :: (u,v::M) :: Y)
    (C : (Ä S).Nodup) [ὡ V] :
    ((X ++ (p,L++[u]) :: (v,M) :: Y).map Ὢ) =
      (S.map Ὢ).map (Equiv.swap u v) := by
  subst S
  simp only [Ä,List.flatMap_append,List.flatMap_cons,List.cons_append,
    ὸ,ᾅ,ᾈ,List.mem_append] at C
  have z (x) (B : x ∈ X.map Ὢ) : Equiv.swap u v x = x := by
    have h := ů B
    change x ∈ X.flatMap _ at h
    apply έ <;> grind
  have k (x) (B : x ∈ Y.map Ὢ) : Equiv.swap u v x = x := by
    have h := ů B
    change x ∈ Y.flatMap _ at h
    apply έ <;> grind
  have j {A : Ὕ V} (h : ∀ x ∈ A, Equiv.swap u v x = x) :
      A.map (Equiv.swap u v) = A := by
    conv_rhs => rw [← List.map_id A]
    exact List.map_congr_left h
  have D : Equiv.swap u v p = p := by apply έ <;> grind
  simp only [List.map_append,ᾓ,Equiv.swap_apply_left,
    j z,j k,D]
lemma ġ {V : Type*} (x y z : V) (X Y : Ὕ V) :
    s(x,y) ∈ À z (X ++ x :: y :: Y) z := by
  rw [á z x z X (y::Y)]
  simp [À]
end
lemma Ĉ {n} (A : Ë n) (v : ᾕ n) :
    v ∈ Á A ↔ v ∈ A.walk.support := by
  simp only [Á,ᾆ]
  constructor
  · exact ὺ
  · intro h
    rw [← A.walk.cons_tail_support,ᾈ] at h
    rcases h with rfl|h
    · rw [← A.walk.support_tail_of_not_nil A.isCycle.not_nil]
      exact A.walk.tail.end_mem_support
    · exact h
lemma ù {n} {A : Ë n} {J c : ὜ (ᾕ n)}
    (h : J = c) (D : Ê A J) : (h ▸ D : Ê A c).ἥ = D.ἥ := by
  subst c; rfl
lemma υ {n} (A B : Ë n) (u v : ᾕ n)
    (D : u ∈ Á B) (C : v ∈ Á B) :
    (Á A ∩ Á B).map (Equiv.swap u v).toEmbedding =
      Á (â (Equiv.swap u v) A) ∩ Á B := by
  let e := Equiv.swap u v
  have j (x) : e x ∈ Á B ↔ x ∈ Á B := by
    by_cases h : x = u
    · subst x; simp [e,D,C]
    by_cases G : x = v
    · subst x; simp [e,D,C]
    simp [e,έ h G]
  ext x
  simp only [Finset.mem_map,Finset.mem_inter,Equiv.coe_toEmbedding]
  rw [Ĉ (â _ A),č,ᾇ]
  constructor
  · rintro ⟨x,⟨z,k⟩,rfl⟩
    exact ⟨⟨x,(Ĉ A x).mp z,rfl⟩,(j x).mpr k⟩
  · rintro ⟨⟨x,z,rfl⟩,k⟩
    exact ⟨x,⟨(Ĉ A x).mpr z,(j x).mp k⟩,rfl⟩
section
variable {s : ℕ}
def É {D : Type*} [ὡ D] (T : ὜ D) (h : ὠ) : ὜ (D ⊕ ὠ) :=
  insert (.inr h) (T.map Function.Embedding.inl)
lemma Φ {D : Type*} [ὢ D] [ὡ D] (T : ὜ D) :
    Finset.univ \ É T true = É Tᶜ false := by
  ext i; cases i with
  | inl e => simp [É]
  | inr b => cases b <;> simp [É]
lemma Ι {D V : Type*} [ὡ D] [ὡ V]
    (T : ὜ D) (b : ὠ) (l r : D ⊕ ὠ → V) :
    Ö (É T b) l r =
      {l (.inr b),r (.inr b)} + Ö T (l ∘ Sum.inl) (r ∘ Sum.inl) := by
  simp [Ö,É,Finset.sum_map]
lemma İ {V : Type*} [ὡ V]
    (x y : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s)) (f : Ὗ (ᾕ s) → V)
    (A C : ὠ → Ὗ (ᾕ s)) (T : ὜ (ᾕ s ⊕ ᾕ s)) (b : ὠ)
    (h : Ó x y T) :
    let l := f ∘ Ὤ x A
    let r := f ∘ Ὤ y C
    ∃ e₀ ∈ É T b, ∀ e ∈ É T b,
      Ὡ (λ u v => ∃ i ∈ É T b, l i = u ∧ r i = v) (l e₀) (l e) := by
  intro l r
  let rel := λ u v => ∃ i ∈ É T b, l i = u ∧ r i = v
  have g (a d) (q : Ὡ (λ u v => ∃ i ∈ T, x i = u ∧ y i = v) a d) :
      Ὡ rel (f a) (f d) := by
    induction q with
    | rel u v k =>
      obtain ⟨i,mem,rfl,rfl⟩ := k
      exact .rel _ _ ⟨.inl i,by simp [É,mem],rfl,rfl⟩
    | refl => exact .refl _
    | symm _ _ _ z => exact .symm _ _ z
    | trans _ _ _ _ _ z B => exact .trans _ _ _ z B
  refine ⟨.inr b,Finset.mem_insert_self ..,λ e _ => ?_⟩
  exact .trans _ _ _ (.symm _ _ (g _ _ (h (A b)))) (g _ _ (h (Ὤ x A e)))
end
section
variable {s : ℕ}
abbrev ţ (s : ℕ) := (ᾕ s ⊕ ᾕ s) ⊕ ὠ
def ë {α : Type*} (A B : ᾕ (s+1) → α) : ţ s → α
  | .inl (.inl i) => A i.castSucc
  | .inl (.inr i) => B i.castSucc
  | .inr false => A (Ὥ s)
  | .inr true => B (Ὥ s)
lemma Ē {α : Type*} [AddCommMonoid α] (A B : ᾕ (s+1) → α) :
    (∑ e, ë A B e) = (∑ i, A i) + ∑ i, B i := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_bool,
    Fin.sum_univ_castSucc A,Fin.sum_univ_castSucc B]
  simp only [ë]
  abel
lemma Ϩ (T : ὜ (ᾕ s ⊕ ᾕ s)) (R B : ᾕ (s+1) → ℕ) :
    ∑ e ∈ É T true, ë R B e =
      (∑ i ∈ æ T Sum.inl, R i) +
        ∑ i ∈ insert (Ὥ s) (æ T Sum.inr), B i := by
  have z : Ὥ s ∉ æ T Sum.inr := by
    rintro h
    obtain ⟨i,_,e⟩ := Finset.mem_image.mp h
    exact Fin.castSucc_ne_last i e
  rw [὿ z]
  have k : (Sum.inr true : ţ s) ∉ T.map Function.Embedding.inl := by simp
  simp only [æ,Finset.sum_image (λ a _ b _ h => Fin.castSucc_injective _ h),
    É,὿ k,Finset.sum_map,Function.Embedding.inl_apply,
    ᾁ]
  have split : (∑ e ∈ T, ë R B (.inl e)) =
      (∑ i : ᾕ s, if Sum.inl i ∈ T then R i.castSucc else 0) +
       ∑ i : ᾕ s, if Sum.inr i ∈ T then B i.castSucc else 0 := by
    rw [←ᾁ,←ᾁ]
    have eq : T = (Finset.univ.filter (λ e : ᾕ s ⊕ ᾕ s => e ∈ T)) := by ext; simp
    conv_lhs => rw [eq,ᾁ,Fintype.sum_sum_type]
    simp [ᾁ,ë]
  rw [split]
  change B _ + _ = _
  abel
lemma ĸ (T : ὜ (ᾕ s ⊕ ᾕ s))
    (k j : Ὓ (ᾕ (s+1))) :
    ∑ e ∈ É T true, ë (λ i => k.count i) (λ i => j.count i) e =
      (k.filter (· ∈ æ T Sum.inl)).card +
      (j.filter (· ∈ insert (Ὥ s) (æ T Sum.inr))).card := by
  rw [Ϩ]
  have count (U : ὜ (ᾕ (s+1))) (Z : Ὓ (ᾕ (s+1))) :
      ∑ i ∈ U, Z.count i = (Z.filter (· ∈ U)).card := by
    induction Z using ί with
    | empty => simp
    | cons v Z q =>
      by_cases h : v ∈ U <;> simp [count_cons,ᾀ,q,h]
  rw [count,count]
end
section
variable {s : ℕ} {V : Type*} [ὡ V] [ὢ V]
lemma ϶ {α β : Type*} (f : α → β) (A B : ᾕ (s+1) → α) (e : ţ s) :
    f (ë A B e) = ë (f ∘ A) (f ∘ B) e := by
  rcases e with (i|i)|b
  · rfl
  · rfl
  · cases b <;> rfl
lemma ἁ {α : Type*} [AddCommMonoid α] (B : ᾕ (s+1) → α) (A : ᾕ (s+1) → α) :
    ∑ e ∈ É (Finset.univ.map (ὰ (α := ᾕ s) (β := ᾕ s))) true,
      ë A B e = ∑ i, B i := by
  let T := Finset.univ.map (ὰ (α := ᾕ s) (β := ᾕ s))
  have j : (Sum.inr true : ţ s) ∉ T.map Function.Embedding.inl := by simp
  change ∑ e ∈ É T true, _ = _
  rw [É,὿ j,Finset.sum_map,Fin.sum_univ_castSucc B]
  unfold T
  rw [Finset.sum_map]
  simp [ë,add_comm]
end
namespace Ê
variable {n s : ℕ} {C : Ë n} {J : ὜ (ᾕ n)} (D : Ê C J)
def Ὃ (h : D.ἥ.length = s+1) (i : ᾕ (s+1)) : ᾕ n × Ὕ (ᾕ n) :=
  D.ἥ.get (Ὦ h.symm i)
lemma Ἴ (h : D.ἥ.length = s+1) : List.ofFn (D.Ὃ h) = D.ἥ := by
  apply List.ext_getElem (by simp [h])
  intro i hi hi'
  rw [List.getElem_ofFn]; rfl
lemma Ἵ (h : D.ἥ.length = s+1) :
    (C.edges : Ὓ _) = ∑ i, À (D.Ὃ h i).1 (D.Ὃ h i).2
      (D.Ὃ h (Ὧ (s+1) i)).1 := by
  rw [D.ὑ,← (finCongr h.symm).sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  induction i using Fin.lastCases with
  | last =>
    rw [finRotate_last]
    have none : D.ἥ[s+1]? = none := List.getElem?_eq_none (by omega)
    change (D.ἥ[s+1]?).elim D.first Ὢ = _
    rw [none]
    rfl
  | cast i =>
    rw [show Ὧ (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
    change (D.ἥ[i.val+1]?).elim D.first Ὢ = _
    rw [List.getElem?_eq_getElem (by have := i.isLt; omega)]
    rfl
lemma Ἶ (h : D.ἥ.length = s+1) :
    ∑ i : ᾕ (s+1), ((D.Ὃ h i).2 : Ὓ (ᾕ n)) = (D.὎ : Ὓ (ᾕ n)) := by
  let Ă := λ p : ᾕ n × Ὕ (ᾕ n) => (p.2 : Ὓ (ᾕ n))
  have j (S : Ὕ (ᾕ n × Ὕ (ᾕ n))) :
      (S.map Ă).sum = (S.flatMap Prod.snd : Ὓ (ᾕ n)) := by
    induction S with
    | nil => rfl
    | cons p S k => simp [Ă] at k ⊢; rw [k]; rfl
  calc _ = ((List.ofFn (D.Ὃ h)).map Ă).sum := by rw [List.map_ofFn,List.sum_ofFn]; rfl
       _ = _ := by rw [D.Ἴ h,j]; rfl
lemma Ἷ {V : Type*} (S : Ὕ (V × Ὕ V)) (k : ℕ) :
    È k S = ∑ i : ᾕ S.length, replicate (S.get i).2.length (k+i.val) := by
  induction S generalizing k with
  | nil => simp [È]
  | cons p S j =>
    change _ = ∑ i : ᾕ (S.length+1), _
    rw [Fin.sum_univ_succ]
    simp only [È,j,Fin.val_zero,add_zero,List.get_eq_getElem,
      List.getElem_cons_zero,Fin.val_succ,List.getElem_cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1; omega
lemma ὀ (h : D.ἥ.length = s+1) :
    È 0 D.ἥ = (D.ὔ.map (Ὦ h)).map Fin.val := by
  rw [Ἷ,Multiset.map_map]
  simp only [ὔ,Multiset.map_bind,Multiset.map_replicate,zero_add,Function.comp_apply,Fin.val_cast]
  rfl
lemma ὁ (h : D.ἥ.length = s+1) (sub : J ⊆ Á C) :
    (∑ i, ({(D.Ὃ h i).1,(D.Ὃ h (Ὧ _ i)).1} : Ὓ (ᾕ n))) = J.val+J.val := by
  let F := (finCongr h.symm).trans (D.ὖ sub)
  have first : (∑ i, ({(D.Ὃ h i).1} : Ὓ (ᾕ n))) = J.val := by
    change ∑ i, ({(F i).val} : Ὓ (ᾕ n)) = J.val
    rw [F.sum_comp (λ j : J => ({j.val} : Ὓ (ᾕ n))),Finset.sum_coe_sort]
    induction J using ᾄ with
    | empty => simp
    | insert v J k ih => simp [k]
  have pair (i) : ({(D.Ὃ h i).1,(D.Ὃ h (Ὧ _ i)).1} : Ὓ (ᾕ n)) =
      {(D.Ὃ h i).1} + {(D.Ὃ h (Ὧ _ i)).1} := (singleton_add ..).symm
  simp only [pair,ᾀ,Equiv.sum_comp (Ὧ (s+1)) (λ i => ({(D.Ὃ h i).1} : Ὓ _)),first]
lemma ὂ (h : D.ἥ.length = s+1)
    (Z : Ὓ (ᾕ (s+1))) (eq : È 0 D.ἥ = Z.map Fin.val) (i : ᾕ (s+1)) :
    (D.Ὃ h i).2.length = Z.count i := by
  have c := ň 0 D.ἥ i.val (by have := i.isLt; omega)
  rw [eq,zero_add,count_map_eq_count' Fin.val Z Fin.val_injective] at c
  exact c.symm
end Ê
lemma Β {n s : ℕ} {U V : Ë n} {I J : ὜ (ᾕ n)}
    (D : Ê U I) (E : Ê V J) (d : D.ἥ.length = s+1)
    (e : E.ἥ.length = s+1) (f : ὧ (ᾕ n))
    (h : E.ἥ.map Ὢ = (D.ἥ.map Ὢ).map f) (i : ᾕ (s+1)) :
    (E.Ὃ e i).1 = f (D.Ὃ d i).1 := by
  have eq := Ὣ (λ l : Ὕ (ᾕ n) => l[i.val]?) h
  simpa [Ê.Ὃ,List.get_eq_getElem,
    List.getElem?_eq_getElem (show i.val < D.ἥ.length by omega),
    List.getElem?_eq_getElem (show i.val < E.ἥ.length by omega)] using eq

end A
end

section
namespace A
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def Packet (zone : Set V) (keep : Prop) (P : Ì V) (E : Multiset (Sym2 V)) : Prop :=
  Â P + E ∈ Æ V ∧ (keep → Mark zone P) ∧ Inside zone E

abbrev PairOK (zone : Set V) (keep : Prop) (P : Ì V) (A B : Cycle (completeGraph V)) :=
  Packet zone keep P ((A.edges : Multiset (Sym2 V)) + (B.edges : Multiset (Sym2 V)))

def Found (zone : Set V) (keep : Prop) (a b : ℕ) (r : Multiset ℕ) : Prop :=
  ∃ (C D : Cycle (completeGraph V)) (Q : Ì V),
    PairOK zone keep Q C D ∧ C.length = a ∧ D.length = b ∧ Q.map ὦ = r

lemma packet_switch {W : Type*} [DecidableEq W] (f : W ↪ V) (u v w : W) (C : u ≠ v)
    (E : Ὓ (὞ W)) (H : Ã u v w E = 1) (D : Ὓ (὞ V))
    (clear : ∀ t, Ã (f u) (f v) t D = 0)
    (noTouch : ∀ S, D.map (Ô (f u) (f v) S) = D)
    (P : Ì V) {zone : Set V} {keep : Prop}
    (hu : f u ∈ zone) (hv : f v ∈ zone)
    (full : Packet zone keep P (E.map (Sym2.map f) + D)) :
    ∃ z, z ≠ w ∧ Ã u v z E = 1 ∧ ∃ B : Ì V,
      B.map ὦ = P.map ὦ ∧
      Packet zone keep B ((E.map (Ü u v w z)).map (Sym2.map f) + D) := by
  obtain ⟨z,hz,he,B,l,carr,F⟩ := Đ f u v w C E H D clear noTouch P full.1
  refine ⟨z,hz,he,B,l,F,fun h => carr zone hu hv (full.2.1 h),?_⟩
  rw [← ĭ]
  intro e h a ha
  rcases Multiset.mem_add.mp h with h|h
  · obtain ⟨g,hg,rfl⟩ := Multiset.mem_map.mp h
    have m := full.2.2 g (Multiset.mem_add.mpr (Or.inl hg))
    induction g using Sym2.ind with
    | h x y =>
      simp only [Ü, Sym2.lift_mk] at ha
      split at ha
      · have t (i : V) (hi : i ∈ s(x,y)) : Equiv.swap (f u) (f v) i ∈ zone := by
          by_cases hiu : i = f u
          · simpa [hiu] using hv
          by_cases hiv : i = f v
          · simpa [hiv] using hu
          rw [Equiv.swap_apply_of_ne_of_ne hiu hiv]
          exact m i hi
        rcases Sym2.mem_iff.mp ha with rfl|rfl
        · exact t _ (Sym2.mem_mk_left ..)
        · exact t _ (Sym2.mem_mk_right ..)
      · exact m _ ha
  · exact full.2.2 e (Multiset.mem_add.mpr (Or.inr h)) _ ha
end A
end

section
namespace A
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
abbrev Ĥ : Ὓ (὞ (ᾕ 6)) :=
  À 2 [0] 3 + À 4 [0,1] 5
lemma Ų {n : ℕ} (f : ᾕ 6 ↪ ᾕ n) (A B : Ὕ (ᾕ n))
    (J : (f 2 :: f 0 :: f 3 :: A).Nodup) (q : f 1 ∉ A)
    (E : (f 4 :: f 0 :: f 1 :: f 5 :: B).Nodup)
    (P : Ì (ᾕ n)) {zone : Set (Fin n)} {keep : Prop} (h₀ : f 0 ∈ zone) (h₁ : f 1 ∈ zone)
    (full : Packet zone keep P (Ĥ.map (Sym2.map f) +
      (À (f 3) A (f 2) + À (f 5) B (f 4)))) :
    Found zone keep (A.length+4) (B.length+3) (P.map ὦ) ∨
    (∃ Q : Ì (ᾕ n), Q.map ὦ = P.map ὦ ∧
      Packet zone keep Q ((À (2 : ᾕ 6) [1] 3 + À 4 [0,1] 5).map (Sym2.map f) +
        (À (f 3) A (f 2) + À (f 5) B (f 4)))) := by
  have W : f 0 ∉ A := λ h => (ᾅ.mp (ᾅ.mp J).2).1 (by simp [h])
  have V : f 0 ∉ B := λ h => (ᾅ.mp (ᾅ.mp E).2).1 (by simp [h])
  have hb' : f 1 ∉ B := λ h => (ᾅ.mp (ᾅ.mp (ᾅ.mp E).2).2).1 (by simp [h])
  have ext (i : ᾕ 6) (h₁ : i ≠ 0) (h₂ : i ≠ 1) : Å (f 0) (f 1) (f i) :=
    ⟨λ e => h₁ (f.injective e),λ e => h₂ (f.injective e)⟩
  obtain ⟨a₀,a₁⟩ := Ā A (ext 3 (by decide) (by decide))
    (ext 2 (by decide) (by decide)) (λ t G => ⟨λ e => W (e ▸ G),λ e => q (e ▸ G)⟩)
  obtain ⟨b₀,b₁⟩ := Ā B (ext 5 (by decide) (by decide))
    (ext 4 (by decide) (by decide)) (λ t G => ⟨λ e => V (e ▸ G),λ e => hb' (e ▸ G)⟩)
  obtain ⟨z,M,T,Q,K,H⟩ := packet_switch f 0 1 2 (by decide) Ĥ (by decide) _
    (λ t => by rw [å,a₀,b₀,zero_add])
    (λ S => by rw [ᾍ,a₁,b₁]) P h₀ h₁ full
  have k : ∀ i : ᾕ 6, i ≠ 2 → Ã 0 1 i Ĥ = 1 → i=3 ∨ i=4 ∨ i=5 := by decide
  rcases k z M T with h|h
  · subst z
    right
    exact ⟨Q,K,(show Ĥ.map (Ü 0 1 2 3) = À 2 [1] 3 + À 4 [0,1] 5 by decide) ▸ H⟩
  · left
    obtain ⟨s,R,U⟩ : ∃ s : ᾕ 6, (s=0 ∨ s=1) ∧ Ĥ.map (Ü 0 1 2 z) =
        À 2 [1,0] 3 + À 4 [s] 5 := by
      rcases h with rfl|rfl
      · exact ⟨1,Or.inr rfl,by decide⟩
      · exact ⟨0,Or.inl rfl,by decide⟩
    have n₁ : (f 2 :: f 1 :: f 0 :: f 3 :: A).Nodup := by
      simp_all [List.nodup_cons]
    have n₂ : (f 4 :: f s :: f 5 :: B).Nodup := by
      rcases R with rfl|rfl <;> simp_all [List.nodup_cons]
    obtain ⟨C,Y,ᾖ⟩ := ã (f 2) (f 1 :: f 0 :: f 3 :: A) n₁ (by simp)
    obtain ⟨D,X,Z⟩ := ã (f 4) (f s :: f 5 :: B) n₂ (by simp)
    refine ⟨C,D,Q,?_,by simp [Y],by simp [X],K⟩
    · rw [U,ᾍ,ä,ä] at H
      unfold PairOK
      rw [ᾖ,Z,show À (f 2) (f 1 :: f 0 :: f 3 :: A) (f 2) =
        À (f 2) [f 1,f 0] (f 3) + À (f 3) A (f 2) from á (f 2) (f 3) (f 2) [f 1,f 0] A,
        show À (f 4) (f s :: f 5 :: B) (f 4) =
        À (f 4) [f s] (f 5) + À (f 5) B (f 4) from á (f 4) (f 5) (f 4) [f s] B]
      simp only [ᾓ,List.map_nil] at H
      convert H using 1
      abel

lemma π {n : ℕ} (p u q b v w : ᾕ n) (A B : Ὕ (ᾕ n))
    (V : (p :: u :: q :: A).Nodup) (U : (b :: u :: v :: w :: B).Nodup)
    (M : v ∉ p :: u :: q :: A) (P : Ì (ᾕ n)) {zone : Set (Fin n)} {keep : Prop} (hu : u ∈ zone) (hv : v ∈ zone)
    (full : Packet zone keep P (À p (u :: q :: A) p + À b (u :: v :: w :: B) b)) :
    Found zone keep (A.length+4) (B.length+3) (P.map ὦ) ∨
    (∃ Q : Ì (ᾕ n), Q.map ὦ = P.map ὦ ∧
      Packet zone keep Q (À p (v :: q :: A) p + À b (u :: v :: w :: B) b)) := by
  have ndB' : (b :: u :: w :: B).Nodup := by simp_all [List.nodup_cons]
  have E (T : Ὕ (ᾕ n)) (Y : (p :: T).Nodup) (X : T.length = A.length + 3)
      (edges : À p T p + À b (u :: w :: B) b =
        À p (u :: q :: A) p + À b (u :: v :: w :: B) b) :
      Found zone keep (A.length+4) (B.length+3) (P.map ὦ) := by
    obtain ⟨C,ᾖ,ᾙ⟩ := ã p T Y (by omega)
    obtain ⟨D,Z,ᾘ⟩ := ã b (u :: w :: B) ndB' (by simp)
    refine ⟨C,D,P,?_,by omega,by simp [Z],rfl⟩
    unfold PairOK
    rw [ᾙ,ᾘ]
    rw [edges]; exact full
  by_cases wp : w = p
  · subst w
    left
    apply E (v :: u :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [À,← ᾏ]
    rw [show s(p,v) = s(v,p) from ά,show s(v,u) = s(u,v) from ά,
      show s(p,u) = s(u,p) from ά]
    abel
  by_cases wq : w = q
  · subst w
    left
    apply E (u :: v :: q :: A) (by simp_all [List.nodup_cons]; grind) (by simp)
    simp only [À,← ᾏ]
    abel
  have k (t) (ᾗ : t = p ∨ t = q) : b ≠ t := by
    intro eq
    have R := ή.mp (ὤ (ᾕ n)).edgeFinset.nodup s(b,u)
    change (î _).count s(b,u) ≤ 1 at R
    have W := le_iff_count.mp (Ģ full.1) s(b,u)
    change _ ≤ (î (ᾕ n)).count s(b,u) at W
    rw [ᾎ,ᾎ] at W
    have h₁ : s(b,u) ∈ À p (u :: q :: A) p := by
      rcases ᾗ with rfl|rfl <;> simp [eq,À,ά]
    have h₂ : s(b,u) ∈ À b (u :: v :: w :: B) b := by simp [À]
    have := count_pos.mpr h₁
    have := count_pos.mpr h₂
    omega
  have H : [u,v,p,q,b,w].Nodup := by
    have := k p (Or.inl rfl)
    have := k q (Or.inr rfl)
    simp [List.nodup_cons] at *; grind
  let f : ᾕ 6 ↪ ᾕ n := ⟨[u,v,p,q,b,w].get,H.injective_get⟩
  have J (t) : À p (t :: q :: A) p = À p [t] q + À q A p :=
    á p q p [t] A
  have G : À b (u :: v :: w :: B) b = À b [u,v] w + À w B b :=
    á b w b [u,v] B
  rw [J,G] at full
  have K : Packet zone keep P ((À (2 : ᾕ 6) [0] 3 + À 4 [0,1] 5).map (Sym2.map f) +
      (À (f 3) A (f 2) + À (f 5) B (f 4))) := by
    rw [ᾍ,ä,ä]
    change Packet zone keep P ((À p [u] q + À b [u,v] w) + (À q A p + À w B b))
    convert full using 1; abel
  obtain done|⟨Q,lQ,hQ⟩ := Ų f A B V (by simpa [f] using
    (show v ∉ A from λ h => M (by simp [h]))) U P hu hv K
  · exact Or.inl done
  · refine Or.inr ⟨Q,lQ,?_⟩
    rw [ᾍ,ä,ä] at hQ
    change Packet zone keep Q ((À p [v] q + À b [u,v] w) + (À q A p + À w B b)) at hQ
    rw [J,G]
    convert hQ using 1; abel

end A
end

section
namespace A
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
section
variable {V D : Type*} [ὡ V] [ὡ D]
lemma Ł [ὢ V] (S T : ὜ D) (sub : T ⊆ S)
    (a b : D → V) (L : D → Ὕ V) (J : Ὓ V) (Z : J.Nodup)
    (H : Ö S a b = (J+J)+(J+J)) (G : Ö T a b = J+J)
    (Y : (à S L).Nodup) (R : Disjoint J (à S L))
    {zone : Set V} {keep : Prop} (P : Ì V) (full : Packet zone keep P (Þ S a b L))
    (q : ∀ U ∈ [T,S \ T], ∃ e₀ ∈ U, ∀ e ∈ U,
      Ὡ (λ u v => ∃ i ∈ U, a i = u ∧ b i = v) (a e₀) (a e)) :
    Found zone keep (∑ e ∈ T, ((L e).length+1)) (∑ e ∈ S \ T, ((L e).length+1)) (P.map ὦ) := by
  have E : Ö (S \ T) a b = J+J := by
    apply add_right_cancel (b := Ö T a b)
    change (∑ i ∈ S \ T, ({a i,b i} : Ὓ V)) + _ = _
    rw [show Ö T a b = ∑ i ∈ T, ({a i,b i} : Ὓ V) by rfl,Finset.sum_sdiff sub]
    exact H.trans (Ὣ ((J+J)+·) G.symm)
  have k (U : ὜ D) (mem : U ∈ [T,S \ T]) (le : U ⊆ S)
      (count : Ö U a b = J+J) :
      ∃ C : ὥ (ὤ V), (C.edges : Ὓ _) = Þ U a b L ∧
        C.length = ∑ i ∈ U, ((L i).length+1) := by
    have ᾗ : Þ U a b L ≤ î V := by
      apply le_trans _ (Ģ full.1)
      exact (Finset.sum_le_sum_of_subset_of_nonneg le (λ _ _ _ => zero_le _)).trans
        (Multiset.le_add_left ..)
    have ᾖ : à U L ≤ à S L :=
      Finset.sum_le_sum_of_subset_of_nonneg le (λ _ _ _ => zero_le _)
    have W {α} [ὡ α] {A B : Ὓ α} (ᾝ : A ≤ B) (h : B.Nodup) : A.Nodup :=
      ή.mpr (λ e => (le_iff_count.mp ᾝ e).trans (ή.mp h e))
    obtain ⟨e,ᾚ,Q⟩ := q U mem
    apply Ĭ U a b L (W ᾗ (ὤ V).edgeFinset.nodup) _ _
      (W ᾖ Y) _ e ᾚ Q
    · intro z h; exact (show z ≠ z from ᾋ.mp (mem_of_le ᾗ h)) rfl
    · intro z X
      rw [count] at X ⊢
      have h := ὴ.mp Z z ((mem_add.mp X).elim id id)
      simp [h]
    · apply Multiset.disjoint_left.mpr
      intro z X K
      rw [count] at X
      exact Multiset.disjoint_left.mp R ((mem_add.mp X).elim id id) (mem_of_le ᾖ K)
  obtain ⟨A,ᾜ,ᾙ⟩ := k T (by simp) sub G
  obtain ⟨B,ᾛ,ᾘ⟩ := k (S \ T) (by simp) Finset.sdiff_subset E
  refine ⟨A,B,P,?_,ᾙ,ᾘ,rfl⟩
  unfold PairOK
  rw [ᾜ,ᾛ]
  rw [show Þ S a b L = Þ (S \ T) a b L + Þ T a b L from
    (Finset.sum_sdiff sub).symm] at full
  convert full using 1
  abel
end
section
variable {s : ℕ}
lemma ō {V : Type*} [ὢ V] [ὡ V]
    (x y : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s)) (f : Ὗ (ᾕ s) → V)
    (S R : ὠ → Ὗ (ᾕ s)) (T k : ὜ (ᾕ s ⊕ ᾕ s))
    (degree : Ç x y T = Ç x y k)
    (H : Ó x y T) (A : Ó x y Tᶜ)
    (L : (ᾕ s ⊕ ᾕ s) ⊕ ὠ → Ὕ V) (J : Ὓ V) (Q : J.Nodup)
    {zone : Set V} {keep : Prop} (P : Ì V) :
    let l := f ∘ Ὤ x S
    let r := f ∘ Ὤ y R
    let U := É T true
    Ö Finset.univ l r = (J+J)+(J+J) →
    Ö (É k true) l r = J+J →
    (à Finset.univ L).Nodup → Disjoint J (à Finset.univ L) →
    Packet zone keep P (Þ Finset.univ l r L) →
    Found zone keep (∑ e ∈ U, ((L e).length+1)) (∑ e ∈ É Tᶜ false, ((L e).length+1)) (P.map ὦ) := by
  intro l r U z K M E full
  have q : Ö U l r = J+J := by
    rw [←K,Ι,Ι]
    exact Ὣ (_ + ·) (Μ x y f T k degree)
  have G : Finset.univ \ U = É Tᶜ false := Φ T
  rw [←G]
  apply Ł Finset.univ U (Finset.subset_univ _) l r L J Q
    z q M E P full
  intro W h
  simp [G] at h
  rcases h with rfl|rfl
  · exact İ x y f S R T true H
  · exact İ x y f S R Tᶜ false A
end
section
variable {s : ℕ} {V : Type*} [ὡ V] [ὢ V]
lemma μ (A B : ᾕ (s+1) ≃ Ὗ (ᾕ s)) (f : Ὗ (ᾕ s) → V)
    (Q K : Ὓ (ᾕ (s+1))) (R S : ᾕ (s+1) → Ὕ V)
    (Y : ∀ i, (R i).length = Q.count i) (X : ∀ i, (S i).length = K.count i)
    (J : Ὓ V) (ᾦ : J.Nodup)
    (ᾫ : (∑ i, ({f (A i),f (A (Ὧ _ i))} : Ὓ V)) = J+J)
    (ᾩ : (∑ i, ({f (B i),f (B (Ὧ _ i))} : Ὓ V)) = J+J)
    (ᾠ : ((∑ i, (R i : Ὓ V)) + ∑ i, (S i : Ὓ V)).Nodup)
    (ᾡ : Disjoint J ((∑ i, (R i : Ὓ V)) + ∑ i, (S i : Ὓ V)))
    {zone : Set V} {keep : Prop} (P : Ì V)
    (full : Packet zone keep P ((∑ i, À (f (A i)) (R i) (f (A (Ὧ _ i)))) +
      ∑ i, À (f (B i)) (S i) (f (B (Ὧ _ i))))) :
    let x : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) := Ὤ (λ i => A i.castSucc) (λ i => B i.castSucc)
    let y : ᾕ s ⊕ ᾕ s → Ὗ (ᾕ s) := Ὤ (λ i => A i.succ) (λ i => B i.succ)
    let G := Finset.univ.map (ὰ (α := ᾕ s) (β := ᾕ s))
    ∀ T, Ç x y T = Ç x y G →
      Ó x y T → Ó x y Tᶜ →
      (Q.filter (· ∈ æ T Sum.inl)).card +
        (K.filter (· ∈ insert (Ὥ s) (æ T Sum.inr))).card = Q.card+1 →
      Found zone keep ((s+1)+Q.card+1) ((s+1)+K.card-1) (P.map ὦ) := by
  intro x y G T degree ᾣ ᾟ ᾚ
  let ᾨ := λ b : ὠ => if b then B (Ὥ s) else A (Ὥ s)
  let ᾧ := λ b : ὠ => if b then B 0 else A 0
  let l := f ∘ Ὤ x ᾨ
  let r := f ∘ Ὤ y ᾧ
  let L := ë R S
  let ᾗ := λ i => ({f (A i),f (A (Ὧ _ i))} : Ὓ V)
  let ᾖ := λ i => ({f (B i),f (B (Ὧ _ i))} : Ὓ V)
  have H {α} (g : V → Ὕ V → V → α) (i : ţ s) :
      g (l i) (L i) (r i) = ë (λ i => g (f (A i)) (R i) (f (A (Ὧ _ i))))
        (λ i => g (f (B i)) (S i) (f (B (Ὧ _ i)))) i := by
    rcases i with (i|i)|b
    · change _ = g _ _ (f (A (Ὧ _ i.castSucc)))
      rw [show Ὧ (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · change _ = g _ _ (f (B (Ὧ _ i.castSucc)))
      rw [show Ὧ (s+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]; rfl
    · cases b <;> simp [l,r,x,y,ᾨ,ᾧ,L,ë]
  have ᾝ (i) : ({l i,r i} : Ὓ V) = ë ᾗ ᾖ i :=
    H (λ a _ b => ({a,b} : Ὓ V)) i
  have ᾘ : Ö Finset.univ l r = (J+J)+(J+J) := by
    simp only [Ö,ᾝ,Ē,ᾫ,ᾩ,ᾗ,ᾖ]
  have W : Ö (É G true) l r = J+J := by
    simp only [Ö,ᾝ,G,ἁ]; exact ᾩ
  have ᾜ : à Finset.univ L = (∑ i, (R i : Ὓ V)) + ∑ i, (S i : Ὓ V) := by
    simp only [à,L,϶ (λ q : Ὕ V => (q : Ὓ V)),Ē,ᾑ]
  have ᾙ : Packet zone keep P (Þ Finset.univ l r L) := by
    simp only [Þ,H À,Ē]; exact full
  have outcome := ō (zone := zone) (keep := keep) x y f ᾨ ᾧ T G degree ᾣ ᾟ
    L J ᾦ P ᾘ W (ᾜ ▸ ᾠ) (ᾜ ▸ ᾡ) ᾙ
  have ᾞ : (É T true).card = s+1 := by
    have h := ò x y T
    rw [degree,ò] at h
    simp [G] at h
    simp [É,h]
  have ᾛ (i) : (L i).length = ë (λ i => Q.count i) (λ i => K.count i) i := by
    rcases i with (i|i)|b
    · exact Y _
    · exact X _
    · cases b
      · exact Y _
      · exact X _
  have U (Z : Ὓ (ᾕ (s+1))) : (∑ i, Z.count i) = Z.card :=
    Multiset.sum_count_eq_card (λ i _ => Finset.mem_univ i)
  have first : (∑ e ∈ É T true, ((L e).length+1)) = (s+1)+Q.card+1 := by
    simp only [ᾀ,ᾛ,ĸ,ᾚ,Finset.sum_const,
      nsmul_eq_mul,mul_one,ᾞ,Nat.cast_id]
    omega
  have all : (∑ e, ((L e).length+1)) = (s+1+Q.card)+(s+1+K.card) := by
    simp only [ᾀ,ᾛ,Ē,Finset.sum_const,Finset.card_univ,
      Fintype.card_sum,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,mul_one,
      U,ţ,Nat.cast_id]
    omega
  have ᾥ : Finset.univ \ É T true = É Tᶜ false := by
    ext i; rcases i with i|b
    · simp [É]
    · cases b <;> simp [É]
  have ᾤ := Finset.sum_sdiff (s₁ := É T true) (s₂ := Finset.univ)
    (f := λ e => (L e).length+1) (Finset.subset_univ _)
  rw [ᾥ,first,all] at ᾤ
  simpa only [first,show (∑ e ∈ É Tᶜ false, ((L e).length+1)) = (s+1)+K.card-1 by omega] using outcome
end

end A
end

section
namespace A
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
lemma ő {n} (P : Ì (ᾕ n)) (A B : ὥ (ὤ (ᾕ n)))
    {zone : Set (Fin n)} {keep : Prop} (full : PairOK zone keep P A B) (u v : ᾕ n)
    (ᾘ : u ∈ A.walk.support) (ᾗ : v ∉ A.walk.support)
    (R : s(u,v) ∈ B.edges) (lb : 4 ≤ B.length) :
    Found zone keep (A.length+1) (B.length-1) (P.map ὦ) ∨
    (∃ Q : Ì (ᾕ n), Q.map ὦ = P.map ὦ ∧
      Packet zone keep Q ((A.edges : Ὓ (὞ (ᾕ n))).map (Sym2.map (Equiv.swap u v)) +
        (B.edges : Ὓ (὞ (ᾕ n))))) := by
  obtain ⟨L,Y,X,U,edges,K⟩ := í A u ᾘ
  obtain ⟨q,M,p,rfl⟩ := ζ L X
  obtain ⟨b,W,Z,ᾙ,D⟩ := ϳ B u v R
  obtain ⟨w,N,rfl⟩ := ὼ (show W ≠ [] by rintro rfl; simp at D; omega)
  have V : (A.edges : Ὓ _) = À p (u :: q :: M) p := by
    rw [edges]; exact Ż u p (q :: M)
  have eb' : (B.edges : Ὓ _) = À b (u :: v :: w :: N) b := by
    rw [ᾙ]; exact Ż u b (v :: w :: N)
  have H : (p :: u :: q :: M).Nodup := (List.perm_append_singleton p (u :: q :: M)).nodup_iff.mp Y
  have T : (b :: u :: v :: w :: N).Nodup := (List.perm_append_singleton b (u :: v :: w :: N)).nodup_iff.mp Z
  have j : v ∉ p :: u :: q :: M := by
    have h := mt (K v).1 ᾗ
    simp at h ⊢; grind
  have hu := full.2.2 s(u,v) (Multiset.mem_add.mpr (Or.inr R)) u (Sym2.mem_mk_left ..)
  have hv := full.2.2 s(u,v) (Multiset.mem_add.mpr (Or.inr R)) v (Sym2.mem_mk_right ..)
  have Ὃ : Packet zone keep P (À p (u :: q :: M) p + À b (u :: v :: w :: N) b) := by
    unfold PairOK at full
    rwa [V,eb'] at full
  obtain c|⟨Q,lQ,hQ⟩ := π p u q b v w M N H T j P hu hv Ὃ
  · left
    have ᾖ : A.length+1 = M.length+4 := by simp at U; omega
    have lb' : B.length-1 = N.length+3 := by simp at D; omega
    simpa [ᾖ,lb'] using c
  · right
    refine ⟨Q,lQ,?_⟩
    have G (t : ᾕ n) (h : t ∈ p :: q :: M) : Equiv.swap u v t = t := by
      apply έ <;> simp [List.nodup_cons] at H j h <;> grind
    have J : M.map (Equiv.swap u v) = M := by
      conv_rhs => rw [←List.map_id M]
      exact List.map_congr_left (λ t h => G t (by simp [h]))
    rw [V,eb',ä]
    simpa [G p (by simp),G q (by simp),J] using hQ

lemma ē {n} (P : Ì (ᾕ n)) (A B : Ë n) {zone : Set (Fin n)} {keep : Prop}
    (H : PairOK zone keep P A B) (u v : ᾕ n)
    (G : u ∈ A.walk.support) (D : v ∉ A.walk.support)
    (j : s(u,v) ∈ B.edges) (z : 4 ≤ B.length) :
    Found zone keep (A.length+1) (B.length-1) (lengths P) ∨
    ∃ Q : Ì (ᾕ n), lengths Q = lengths P ∧
      PairOK zone keep Q (â (Equiv.swap u v) A) B := by
  obtain win | ⟨Q,h,full⟩ := ő P A B H u v G D j z
  · exact Or.inl win
  · refine Or.inr ⟨Q,h,?_⟩
    simpa only [PairOK,ğ,← Multiset.map_coe] using full
section
variable {V : Type*}
lemma Ϛ {n} (P : Ì (ᾕ n)) (A B : Ë n)
    {zone : Set (Fin n)} {keep : Prop} (S : PairOK zone keep P A B) (R : 4 ≤ B.length)
    {J : ὜ (ᾕ n)} (D : Ê B J)
    (X Y : Ὕ (ᾕ n × Ὕ (ᾕ n))) (p u v : ᾕ n) (L M : Ὕ (ᾕ n))
    (Ὃ : D.ἥ = X ++ (p,L) :: (u,v::M) :: Y)
    (H : u ∈ A.walk.support) (C : v ∉ A.walk.support) :
    let z := X ++ (p,L++[u]) :: (v,M) :: Y
    Ä z = Ä D.ἥ ∧
    z.map Ὢ = (D.ἥ.map Ὢ).map (Equiv.swap u v) ∧
    (Found zone keep (A.length+1) (B.length-1) (lengths P) ∨
      ∃ Q : Ì (ᾕ n), lengths Q = lengths P ∧
        PairOK zone keep Q (â (Equiv.swap u v) A) B) := by
  intro z
  refine ⟨?_,θ Ὃ D.simple,?_⟩
  · simp [z,Ὃ,Ä,List.append_assoc]
  apply ē P A B S u v H C _ R
  have N := Ὣ Ä Ὃ
  let K := Ä X ++ p :: L
  let G := M ++ Ä Y
  have split : D.first :: (D.ἦ ++ Ä D.ὃ) = K ++ u :: v :: G := by
    simpa [K,G,Ê.ἥ,Ä,List.append_assoc] using N
  obtain ⟨q,W,eq⟩ := ὼ (show K ≠ [] by simp [K])
  rw [eq] at split
  have tail := (List.cons.inj split).2
  change s(u,v) ∈ (B.edges : Ὓ (὞ (ᾕ n)))
  rw [D.Ἡ,tail]
  exact ġ u v D.first W G
lemma ŷ {n} (P : Ì (ᾕ n)) (A B : Ë n)
    {zone : Set (Fin n)} {keep : Prop} (T : PairOK zone keep P A B) (R : 4 ≤ B.length)
    {J : ὜ (ᾕ n)} (D : Ê B J)
    (X Y : Ὕ (ᾕ n × Ὕ (ᾕ n))) (p u v : ᾕ n) (L M : Ὕ (ᾕ n))
    (Ὃ : D.ἥ = X ++ (p,L++[v]) :: (u,M) :: Y)
    (K : u ∈ A.walk.support) (G : v ∉ A.walk.support) :
    let z := X ++ (p,L) :: (v,u::M) :: Y
    Ä z = Ä D.ἥ ∧
    z.map Ὢ = (D.ἥ.map Ὢ).map (Equiv.swap u v) ∧
    (Found zone keep (A.length+1) (B.length-1) (lengths P) ∨
      ∃ Q : Ì (ᾕ n), lengths Q = lengths P ∧
        PairOK zone keep Q (â (Equiv.swap u v) A) B) := by
  intro z
  have C : Ä z = Ä D.ἥ := by
    simp [z,Ὃ,Ä,List.append_assoc]
  refine ⟨C,?_,?_⟩
  · have eq := θ (S := z) (X := X) (Y := Y) (p := p) (u := v) (v := u)
      (L := L) (M := M) rfl (C ▸ D.simple)
    rw [←Ὃ,Equiv.swap_comm v u] at eq
    rw [eq,ᾒ]
    simp
  apply ē P A B T u v K G _ R
  let N := Ä X ++ p :: L
  let H := M ++ Ä Y
  have split : D.first :: (D.ἦ ++ Ä D.ὃ) = N ++ v :: u :: H := by
    simpa [z,N,H,Ê.ἥ,Ä,List.append_assoc] using C.symm
  obtain ⟨q,W,eq⟩ := ὼ (show N ≠ [] by simp [N])
  rw [eq] at split
  change s(u,v) ∈ (B.edges : Ὓ (὞ (ᾕ n)))
  rw [D.Ἡ,(List.cons.inj split).2,ά]
  exact ġ v u D.first W H
end
section
structure ö {n : ℕ} (zone : Set (Fin n)) (keep : Prop) (H K : Ὕ (ᾕ n)) (a b : ℕ) (r red blue : Ὓ ℕ) where
  ὆ : Ë n
  ὇ : Ë n
  ἱ : Ì (ᾕ n)
  full : PairOK zone keep ἱ ὆ ὇
  Ἢ : ὆.length = a
  Ἣ : ὇.length = b
  Ἤ : lengths ἱ = r
  D : Ê ὆ (Á ὆ ∩ Á ὇)
  E : Ê ὇ (Á ὆ ∩ Á ὇)
  labels : ὧ (ᾕ n)
  Ἥ : D.ἥ.map Ὢ = H.map labels
  Ἦ : E.ἥ.map Ὢ = K.map labels
  Ἧ : È 0 D.ἥ = red
  ἰ : È 0 E.ἥ = blue
namespace ö
variable {n a b} {zone : Set (Fin n)} {keep : Prop} {H K : Ὕ (ᾕ n)} {r red blue : Ὓ ℕ}
variable (W : ö zone keep H K a b r red blue)
lemma ὗ (u v : ᾕ n) (S : Ὕ (ᾕ n × Ὕ (ᾕ n)))
    (M : u ∈ Á W.὇) (L : v ∈ Á W.὇)
    (A : Ä S = Ä W.E.ἥ)
    (j : S.map Ὢ = (W.E.ἥ.map Ὢ).map (Equiv.swap u v))
    (Q : Ì (ᾕ n)) (C : lengths Q = lengths W.ἱ)
    (P : PairOK zone keep Q (â (Equiv.swap u v) W.὆) W.὇) :
    Nonempty (ö zone keep H K a b r red (È 0 S)) := by
  let e := Equiv.swap u v
  let J := Á W.὆ ∩ Á W.὇
  have z := υ W.὆ W.὇ u v M L
  have k : (S.map Ὢ).toFinset = J.map e.toEmbedding := by
    have B : (W.E.ἥ.map Ὢ).toFinset = J := W.E.ὒ ᾂ
    rw [j,←B]
    ext x
    simp only [ᾆ,ᾇ,Finset.mem_map,Equiv.coe_toEmbedding]
    rfl
  obtain ⟨D,d⟩ := Ō W.D e
  obtain ⟨E,G⟩ := ϊ W.E S A k
  change J.map e.toEmbedding = _ at z
  refine ⟨⟨_,_,Q,P,(Ĕ e _).trans W.Ἢ,W.Ἣ,C.trans W.Ἤ,
    z ▸ D,z ▸ E,W.labels.trans e,?_,?_,?_,by rw [ù,G]⟩⟩
  · rw [ù,d,ᾒ]
    change W.D.ἥ.map (e ∘ Ὢ) = _
    rw [←ᾒ,W.Ἥ,ᾒ]
    rfl
  · rw [ù,G,j,W.Ἦ,ᾒ]; rfl
  · rw [ù,d]; exact (Α e 0 W.D.ἥ).trans W.Ἧ
lemma ὘ (q : ᾕ n × Ὕ (ᾕ n)) (mem : q ∈ W.E.ἥ) :
    (q.1 ∈ W.὆.walk.support ∧ q.1 ∈ Á W.὇) ∧
      ∀ v ∈ q.2, v ∉ W.὆.walk.support ∧ v ∈ Á W.὇ := by
  have h := W.E.ὄ q mem
  have m := Finset.mem_inter.mp h.1
  refine ⟨⟨(Ĉ ..).mp m.1,m.2⟩,?_⟩
  intro v g
  have d := (W.E.Ἠ v).mp (show v ∈ Ä W.E.ἥ from
    ᾉ.mpr ⟨q,mem,by simp [g]⟩)
  exact ⟨λ j => (h.2 v g) (Finset.mem_inter.mpr ⟨(Ĉ ..).mpr j,d⟩),d⟩
lemma Ὑ {α : Type*} (S : Ὕ α) (i : ℕ) (j : i+1 < S.length) :
    ∃ X p q Y, S = X ++ p :: q :: Y ∧ X.length = i := by
  refine ⟨S.take i,S[i],S[i+1],S.drop (i+2),?_,by simp; omega⟩
  calc S = S.take i ++ S.drop i := (List.take_append_drop i S).symm
       _ = _ := by rw [List.drop_eq_getElem_cons (show i < S.length by omega), List.drop_eq_getElem_cons j]
lemma ὚ {i j : ℕ} {Z : Ὓ ℕ} (W : ö zone keep H K a b r red (i ::ₘ Z))
    (adj : i+1=j ∨ j+1=i) (hi : i < K.length) (hj : j < K.length) (lb : 4 ≤ b) :
    Found zone keep (a+1) (b-1) r ∨ Nonempty (ö zone keep H K a b r red (j ::ₘ Z)) := by
  have lenB := W.Ἣ
  have size : W.E.ἥ.length = K.length := by simpa using Ὣ List.length W.Ἦ
  have ᾗ := ň 0 W.E.ἥ i (by omega)
  simp only [zero_add,W.ἰ,count_cons_self] at ᾗ
  have pos : 0 < W.E.ἥ[i].2.length := by omega
  have Ὄ (u v) (ᾙ : u ∈ Á W.὇) (ᾘ : v ∈ Á W.὇)
      (S : Ὕ (ᾕ n × Ὕ (ᾕ n))) (A : Ä S = Ä W.E.ἥ)
      (k : S.map Ὢ = (W.E.ἥ.map Ὢ).map (Equiv.swap u v))
      (C : i ::ₘ È 0 S = j ::ₘ È 0 W.E.ἥ)
      (D : Found zone keep (W.὆.length+1) (W.὇.length-1) (lengths W.ἱ) ∨
        ∃ Q, lengths Q = lengths W.ἱ ∧
          PairOK zone keep Q (â (Equiv.swap u v) W.὆) W.὇) :
      Found zone keep (a+1) (b-1) r ∨ Nonempty (ö zone keep H K a b r red (j ::ₘ Z)) := by
    rcases D with U|⟨Q,ᾖ,ᾚ⟩
    · exact Or.inl (by simpa [W.Ἢ,W.Ἣ,W.Ἤ] using U)
    rw [W.ἰ,cons_swap j i,cons_inj_right] at C
    rw [←C]
    exact Or.inr (W.ὗ u v S ᾙ ᾘ A k Q ᾖ ᾚ)
  rcases adj with rfl|rfl
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,Ὃ,sx⟩ := Ὑ W.E.ἥ i (by omega)
    have P : 0 < L.length := by
      simpa [Ὃ,←sx,List.getElem_append_right] using pos
    obtain ⟨v,V,eq⟩ := ὼ (show L.reverse ≠ [] by simp; rintro rfl; simp at P)
    have leq : L = V.reverse ++ [v] := by simpa using Ὣ List.reverse eq
    subst L
    have T := (W.὘ (u,M) (by simp [Ὃ])).1
    have R := (W.὘ (p,V.reverse ++ [v]) (by simp [Ὃ])).2 v (by simp)
    obtain ⟨A,k,G⟩ := ŷ W.ἱ W.὆ W.὇ W.full
      (by omega) W.E X Y p u v V.reverse M Ὃ T.1 R.1
    apply Ὄ u v T.2 R.2 _ A k _ G
    simpa [zero_add,sx,Ὃ] using Ŕ 0 X Y p v u V.reverse M
  · obtain ⟨X,⟨p,L⟩,⟨u,M⟩,Y,Ὃ,sx⟩ := Ὑ W.E.ἥ j (by omega)
    have J : 0 < M.length := by simpa [Ὃ,←sx,List.getElem_append_right] using pos
    obtain ⟨v,M,rfl⟩ := ὼ (show M ≠ [] by rintro rfl; simp at J)
    have T := (W.὘ (u,v::M) (by simp [Ὃ])).1
    have R := (W.὘ (u,v::M) (by simp [Ὃ])).2 v (by simp)
    obtain ⟨A,k,G⟩ := Ϛ W.ἱ W.὆ W.὇ W.full
      (by omega) W.E X Y p u v L M Ὃ T.1 R.1
    apply Ὄ u v T.2 R.2 _ A k _ G
    simpa [zero_add,sx,Ὃ] using (Ŕ 0 X Y p u v L M).symm
end ö
end
lemma equalise_cycles {n} (P : Ì (ᾕ n)) (A B : Ë n)
    {zone : Set (Fin n)} {keep : Prop} (ᾥ : PairOK zone keep P A B) (ᾟ : A.length+2 ≤ B.length)
    (ᾞ : 2 ≤ (Á A ∩ Á B).card) :
    Found zone keep (A.length+1) (B.length-1) (lengths P) := by
  obtain ⟨s,inst,D,E,d,e,ᾖ,ᾡ,ᾠ,ᾨ,ᾧ,ᾙ⟩ := Ũ A B ᾞ ᾟ
  let G := D.ὔ.map (Ὦ d)
  let V := E.ὔ.map (Ὦ e)
  let H := D.ἥ.map Ὢ
  let K := E.ἥ.map Ὢ
  let R := λ Z : Ὓ (ᾕ (s+1)) => Nonempty
    (ö zone keep H K A.length B.length (lengths P) (G.map Fin.val) (Z.map Fin.val))
  have X : R V := ⟨⟨A,B,P,ᾥ,rfl,rfl,rfl,D,E,Equiv.refl _,by simp [H],by simp [K],
    D.ὀ d,E.ὀ e⟩⟩
  apply Ő ᾡ ᾠ G V ᾙ _ R X
  · intro i j Z adj ᾦ
    obtain ⟨W⟩ : Nonempty (ö zone keep H K A.length B.length (lengths P) (G.map Fin.val)
        (i.val ::ₘ Z.map Fin.val)) := by simpa [R] using ᾦ
    have ᾗ : 4 ≤ B.length := by have := A.isCycle.three_le_length; change 3 ≤ A.length at this; omega
    simpa [R] using W.὚ adj (by simpa only [K,List.length_map,e] using i.isLt)
      (by simpa only [K,List.length_map,e] using j.isLt) ᾗ
  · intro x y initial T degree ᾚ Y Z ⟨W⟩ S
    let J := Á W.὆ ∩ Á W.὇
    have d' : W.D.ἥ.length = s+1 := by simpa [H,d] using Ὣ List.length W.Ἥ
    have e' : W.E.ἥ.length = s+1 := by simpa [K,e] using Ὣ List.length W.Ἦ
    let f := λ i => W.labels (ᾖ i).val
    have ᾤ (i) : f (ᾡ i) = (W.D.Ὃ d' i).1 := by
      rw [Β D W.D d d' W.labels W.Ἥ]
      exact Ὣ W.labels (by simpa [Ê.Ὃ] using ᾨ (Ὦ d.symm i))
    have ᾣ (i) : f (ᾠ i) = (W.E.Ὃ e' i).1 := by
      rw [Β E W.E e e' W.labels W.Ἦ]
      exact Ὣ W.labels (by simpa [Ê.Ὃ] using ᾧ (Ὦ e.symm i))
    let ᾛ := λ i => (W.D.Ὃ d' i).2
    let ᾜ := λ i => (W.E.Ὃ e' i).2
    have U : (∑ i, (ᾛ i : Ὓ (ᾕ n))) + ∑ i, (ᾜ i : Ὓ (ᾕ n)) =
        ((W.D.὎ ++ W.E.὎ : Ὕ _) : Ὓ _) := by
      rw [W.D.Ἶ d',W.E.Ἶ e']; rfl
    have ᾘ : Disjoint J.val ((∑ i, (ᾛ i : Ὓ (ᾕ n))) + ∑ i, (ᾜ i : Ὓ (ᾕ n))) := by
      rw [U]
      apply Multiset.disjoint_left.mpr
      intro z ᾢ mem
      rcases List.mem_append.mp (show z ∈ W.D.὎ ++ W.E.὎ from mem) with h|h
      · exact (W.D.ὐ z h).2 ᾢ
      · exact (W.E.ὐ z h).2 ᾢ
    have Q := W.full
    have outcome := μ (zone := zone) (keep := keep) ᾡ ᾠ f G Z ᾛ ᾜ
      (W.D.ὂ d' G W.Ἧ) (W.E.ὂ e' Z W.ἰ)
      J.val J.nodup (by simpa only [ᾤ] using W.D.ὁ d' ᾃ)
      (by simpa only [ᾣ] using W.E.ὁ e' ᾂ)
      (U ▸ Ū W.D W.E) ᾘ W.ἱ (by
        simp only [ᾤ,ᾣ,ᾛ,ᾜ,←W.D.Ἵ d',←W.E.Ἵ e']
        exact Q)
      T degree ᾚ Y S
    have a : A.length = (s+1)+G.card := by simpa [G,d] using D.ὕ
    have b : B.length = (s+1)+Z.card := by
      have count := Ὣ Multiset.card W.ἰ
      have sum := W.E.ὕ
      have bl := W.Ἣ
      rw [W.E.ὀ e'] at count
      simp only [card_map] at count
      omega
    rw [a,b,←W.Ἤ]; exact outcome

end A
end

section
/- Support-preserving interpolation and two restorations on a common set of vertices. -/
namespace A
open SimpleGraph Multiset AlspachConjecture
open scoped Classical
variable {n : ℕ} {P : Ì (Fin n)} {A B : Ë n} {U : Finset (Fin n)} {k : Prop}

lemma inside_iff (A : Ë n) (U : Finset (Fin n)) :
    Inside (U : Set (Fin n)) A.edges ↔ Á A ⊆ U := by
  constructor
  · intro h x hx
    obtain ⟨e,he,hx⟩ := (Walk.mem_support_iff_exists_mem_edges_of_not_nil
      A.isCycle.not_nil).mp ((Ĉ A x).mp hx)
    exact h e he x hx
  · intro h e he x hx
    exact h ((Ĉ A x).mpr (Walk.mem_support_of_mem_edges he hx))

lemma describe :
    PairOK (U : Set (Fin n)) k P A B ↔
    Ø (A ::ₘ B ::ₘ P) ∧ (k → Mark U P) ∧ Á A ⊆ U ∧ Á B ⊆ U := by
  unfold PairOK Packet
  rw [← inside_iff, ← inside_iff]
  have eq : Â (A ::ₘ B ::ₘ P) = Â P +
      ((A.edges : Multiset (Sym2 (Fin n))) + (B.edges : Multiset (Sym2 (Fin n)))) := by
    simp only [Â,cons_bind]
    abel
  unfold Ø
  rw [eq]
  simp only [Inside, Multiset.mem_add, or_imp, forall_and]

lemma interpolate (t : ℕ) (f : PairOK (U : Set (Fin n)) k P A B)
    (gap : A.length + 2*t ≤ B.length) (hit : U.card+2 ≤ A.length+B.length) :
    Found (U : Set (Fin n)) k (A.length+t) (B.length-t) (lengths P) := by
  induction t generalizing A B P with
  | zero => exact ⟨A,B,P,f,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨_,_,a,b⟩ := describe.mp f
    have m := Finset.card_le_card (Finset.union_subset a b)
    have h := Finset.card_union_add_card_inter (Á A) (Á B)
    rw [ϕ,ϕ] at h
    obtain ⟨X,Y,Q,p,hx,hy,hq⟩ := equalise_cycles P A B f (by omega) (by omega)
    have res := ih p (by omega) (by omega)
    have eq : lengths Q = lengths P := hq
    rwa [show X.length+t=A.length+t.succ by omega,
      show Y.length-t=B.length-t.succ by omega,eq] at res

lemma restoreOne (f : Ø (A ::ₘ B ::ₘ P)) (a : A.length=4) (b : 8 ≤ B.length)
    (hs : Á A ⊆ U) (hl : Á B ⊆ U) (sz : U.card ≤ B.length+2)
    (track : k → Mark U P) :
    ∃ (C D : Ë n) (Q : Ì (Fin n)), Ø (C ::ₘ D ::ₘ Q) ∧
      C.length = 6 ∧ D.length = B.length-2 ∧ lengths Q = lengths P ∧
      Á C ⊆ U ∧ Á D ⊆ U ∧ (k → Mark U Q) := by
  obtain ⟨C,D,Q,h,c,d,q⟩ :=
    interpolate 2 (describe.mpr ⟨f,track,hs,hl⟩) (by omega) (by omega)
  obtain ⟨F,K,X,Y⟩ := describe.mp h
  exact ⟨C,D,Q,F,by omega,d,q,X,Y,K⟩

lemma twoSquares {S : Ë n} (f : Ø (A ::ₘ B ::ₘ S ::ₘ P))
    (a : A.length=4) (s : S.length=4) (b : 10 ≤ B.length)
    (x : Á A ⊆ Á B) (y : Á S ⊆ Á B) :
    ∃ (C D E : Ë n) (Q : Ì (Fin n)), Ø (C ::ₘ D ::ₘ E ::ₘ Q) ∧
      C.length = 6 ∧ D.length = 6 ∧ E.length = B.length-4 ∧ lengths Q = lengths P ∧
      Á D ⊆ Á B ∧ Á E ⊆ Á B := by
  have mark : True → Mark (Á B) (S ::ₘ P) :=
    fun _ => ⟨S,Multiset.mem_cons_self ..,s,(inside_iff ..).mpr y⟩
  obtain ⟨C,D,Q,f1,c,d,q,_,hd,hq⟩ :=
    restoreOne f a (by omega) x (Finset.Subset.refl _) (by simp) mark
  obtain ⟨T,t,ht,st⟩ := hq trivial
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem t
  have eq : lengths R = lengths P := by
    simp only [lengths,Multiset.map_cons,s,ht,Multiset.cons_inj_right] at q
    exact q
  have g : Ø (T ::ₘ D ::ₘ C ::ₘ R) := by
    rw [cons_swap T D,cons_swap T C,cons_swap D C]
    exact f1
  obtain ⟨X,Y,Z,g1,hx,hy,hz,sx,sy,_⟩ :=
    restoreOne g ht (by omega) ((inside_iff ..).mp st) hd
      (by rw [ϕ]; omega) (fun h : False => h.elim)
  have six : 6 ∈ lengths Z := by rw [hz]; simp [lengths,c]
  obtain ⟨J,mj,lj⟩ := Multiset.mem_map.mp six
  obtain ⟨W,rfl⟩ := Multiset.exists_cons_of_mem mj
  refine ⟨J,X,Y,W,?_,lj,hx,by omega,?_,sx,sy⟩
  · rw [cons_swap J X,cons_swap J Y]
    exact g1
  · simp only [lengths,Multiset.map_cons,c,lj,Multiset.cons_inj_right] at hz
    exact hz.trans eq

end A
end

section
-- Credit: Ali Uyar, joining proof adapted below.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d45b0952157856984a89313df866b3454619617d/proofs/AlspachConjecture.alspach_conjecture.variants.even.R2.H3.R2.H2.R1.H3.lean
/- Joining a square and a longer cycle in a packing off a perfect matching. -/
namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset
variable {V : Type*} [DecidableEq V]
abbrev Family (V : Type*) := Multiset (Cycle (completeGraph V))

def covered (P : Family V) : Multiset (Sym2 V) :=
  P.bind fun C => (C.edges : Multiset (Sym2 V))
abbrev allEdges (V : Type*) [Fintype V] [DecidableEq V] : Multiset (Sym2 V) :=
  (completeGraph V).edgeFinset.val

def PerfectEdges (M : Multiset (Sym2 V)) : Prop :=
  ∃ mate : V → V, Function.Involutive mate ∧ (∀ a, mate a ≠ a) ∧
    ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0

def FullOff (A B : Multiset (Sym2 V)) : Prop := ∃ M, PerfectEdges M ∧ A + M = B

theorem FullOff.le {A B : Multiset (Sym2 V)} (h : FullOff A B) : A ≤ B := by
  obtain ⟨M,_,rfl⟩ := h
  exact Multiset.le_add_right ..
def offMatch (V : Type*) [Fintype V] [DecidableEq V] : Set (Multiset (Sym2 V)) :=
  {A | FullOff A (allEdges V)}
end EvenJoinProof.AlspachSwitch
namespace EvenJoinProof.AlspachSwitch

def pins {V : Type*} (pairs : List (V × V)) : List V :=
  pairs.flatMap fun p => [p.1, p.2]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem connected_other_end (con : G.Connected) (bound : ∀ v, G.degree v ≤ 2)
    (x : V) (hx : G.degree x = 1) : ∃! y, y ≠ x ∧ G.degree y = 1 := by
  classical
  let ends := Finset.univ.filter (fun v => G.degree v = 1)
  have hL := con.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← G.edgeFinset_card] at hL
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ =>
    show G.degree v + (if G.degree v = 1 then 1 else 0) ≤ 2 by
      split_ifs with h <;> have := bound v <;> omega)
  rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges] at hsum
  have hend : ends.card ≤ 2 := by
    simp [ends] at hsum ⊢
    omega
  obtain ⟨y, hy, k, hodd⟩ := G.exists_ne_odd_degree_of_exists_odd_degree x (by simp [hx])
  have hy1 : G.degree y = 1 := by have := bound y; omega
  have hxmem : x ∈ ends := by simp [ends, hx]
  have he := Finset.card_erase_of_mem hxmem
  have small := Finset.card_le_one.mp (by omega : (ends.erase x).card ≤ 1)
  refine ⟨y, ⟨hy, hy1⟩, ?_⟩
  rintro z ⟨hz, hz1⟩
  exact small z (by simp [ends, hz, hz1]) y (by simp [ends, hy, hy1])

theorem unique_other_end (bound : ∀ v, G.degree v ≤ 2) (x : V) (hx : G.degree x = 1) :
    ∃! y, y ≠ x ∧ G.Reachable x y ∧ G.degree y = 1 := by
  classical
  let C := G.connectedComponentMk x
  let : Fintype C := Subtype.fintype _
  have deg (v : C) : C.toSimpleGraph.degree v = G.degree v.val := by
    have hs : G.neighborSet v.val ⊆ C.supp := by
      intro w hw
      exact (ConnectedComponent.sound (show G.Adj v.val w from hw).reachable.symm).trans v.property
    convert! degree_induce_of_neighborSet_subset (v := v) hs using 1
    unfold SimpleGraph.degree
    congr 1
    ext w
    simp only [mem_neighborFinset]
    rfl
  let start : C := ⟨x, rfl⟩
  obtain ⟨y, ⟨hne, hy⟩, unique⟩ := connected_other_end C.toSimpleGraph C.connected_toSimpleGraph
    (fun v => (deg v).trans_le (bound _)) start ((deg start).trans hx)
  refine ⟨y.val, ⟨fun e => hne (Subtype.ext e), C.reachable_of_mem_supp start.property y.property,
    (deg y).symm.trans hy⟩, ?_⟩
  rintro z ⟨hz, hr, hz1⟩
  let z' : C := ⟨z, ConnectedComponent.sound hr.symm⟩
  exact congrArg Subtype.val (unique z' ⟨fun e => hz (congrArg Subtype.val e), (deg z').trans hz1⟩)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*}

def route (a : V) : List V → V → Multiset (Sym2 V)
  | [], b => {s(a,b)}
  | x :: xs, b => s(a,x) ::ₘ route x xs b

theorem route_split (a b c : V) (xs ys : List V) :
    route a (xs ++ b :: ys) c = route a xs b + route b ys c := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem route_reverse (a b : V) (xs : List V) :
    route a xs.reverse b = route b xs a := by
  induction xs generalizing a b with
  | nil => simp [route, Sym2.eq_swap]
  | cons x xs ih =>
    rw [List.reverse_cons, route_split, ih, route, route, add_comm, singleton_add]
    congr 1
    exact Sym2.eq_swap

theorem zip_route (a b : V) (xs : List V) :
    (List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b]) : List (Sym2 V)) =
      (match xs with
        | [] => [s(a,b)]
        | x :: ys => s(a,x) :: List.zipWith (s(·,·)) (x :: (ys ++ [b])) (ys ++ [b])) := by
  cases xs <;> rfl

theorem coe_zip_route (a b : V) (xs : List V) :
    (↑(List.zipWith (s(·,·)) (a :: (xs ++ [b])) (xs ++ [b])) : Multiset (Sym2 V)) =
      route a xs b := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [zip_route]; exact congrArg (s(a,x) ::ₘ ·) (ih x)

theorem realize_polygon (u : V) (xs : List V) (hs : (u :: xs).Nodup) (hl : 2 ≤ xs.length) :
    ∃ C : Cycle (completeGraph V), C.length = xs.length + 1 ∧
      (C.edges : Multiset (Sym2 V)) = route u xs u := by
  have ht : (xs ++ [u]).Nodup := by
    simp [List.nodup_append]
    exact ⟨(List.nodup_cons.mp hs).2, fun _ h e => (List.nodup_cons.mp hs).1 (e ▸ h)⟩
  have chain : (u :: (xs ++ [u])).IsChain (completeGraph V).Adj := by
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      apply List.isChain_cons_cons.mpr
      exact ⟨fun e => (List.nodup_cons.mp hs).1 (List.mem_cons.mpr (Or.inl e)), ht.isChain⟩
  let p := Walk.ofSupport (u :: (xs ++ [u])) (by simp) chain
  let q : (completeGraph V).Walk u u := p.copy rfl (by simp)
  have hsup : q.support = u :: (xs ++ [u]) := by rw [show q.support = p.support from Walk.support_copy .., Walk.support_ofSupport]
  have hlen : q.length = xs.length + 1 := by
    have h := q.length_support
    rw [hsup] at h
    simp at h
    omega
  have cyc : q.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    refine ⟨?_, by omega⟩
    rw [Walk.isPath_def, q.support_tail_of_not_nil (Walk.not_nil_iff_lt_length.mpr (by omega)),
      hsup, List.tail_cons]
    exact ht
  refine ⟨⟨u, q, cyc⟩, hlen, ?_⟩
  change (q.edges : Multiset (Sym2 V)) = _
  rw [Walk.edges_eq_zipWith_support, hsup, List.tail_cons, coe_zip_route]

theorem read_polygon [DecidableEq V] (C : Cycle (completeGraph V)) (u : V)
    (hu : u ∈ C.walk.support) :
    ∃ xs : List V, (u :: xs).Nodup ∧ 2 ≤ xs.length ∧
      C.length = xs.length + 1 ∧ (C.edges : Multiset (Sym2 V)) = route u xs u ∧
      ∀ x, x ∈ u :: xs ↔ x ∈ C.walk.support := by
  let p := C.walk.rotate u hu
  have h := C.isCycle.rotate hu
  change p.IsCycle at h
  let xs := p.tail.support.dropLast
  have eqs : p.support = u :: (xs ++ [u]) := by
    rw [← p.cons_tail_support, ← p.support_tail_of_not_nil h.not_nil, ← p.tail.dropLast_support_concat]
  have hn := h.nodup_dropLast_support
  rw [eqs, ← List.cons_append, List.dropLast_concat] at hn
  have hl : C.length = xs.length + 1 := by
    have e := p.length_support
    rw [eqs] at e
    change C.walk.length = _
    simpa [p, Nat.add_assoc] using e.symm
  have h3 := C.isCycle.three_le_length
  change 3 ≤ C.length at h3
  refine ⟨xs, hn, by omega, hl, ?_, ?_⟩
  · change (C.walk.edges : Multiset (Sym2 V)) = _
    rw [← Multiset.coe_eq_coe.mpr (C.walk.rotate_edges u hu).perm]
    change (p.edges : Multiset (Sym2 V)) = _
    rw [Walk.edges_eq_zipWith_support, eqs, List.tail_cons, coe_zip_route]
  · intro x
    rw [← C.walk.mem_support_rotate_iff u hu]
    change _ ↔ x ∈ p.support
    simp [eqs, or_comm]

theorem switch_two_arcs (u v : V) (A B : List V) (h : (u :: (A ++ v :: B)).Nodup)
    (hl : 2 ≤ (A ++ v :: B).length) (i j : Bool) :
    ∃ C : Cycle (completeGraph V), C.length = (A ++ v :: B).length + 1 ∧
      (C.edges : Multiset (Sym2 V)) =
        (if i then route v A u else route u A v) +
        (if j then route u B v else route v B u) := by
  let orient (flag : Bool) (xs : List V) := if flag then xs.reverse else xs
  have perm (flag : Bool) (xs : List V) : (orient flag xs).Perm xs := by
    cases flag <;> simp [orient]
  have hp := (perm i A).append ((perm j B).cons v)
  obtain ⟨C, hlen, he⟩ := realize_polygon u _ (((hp.cons u).nodup_iff).mpr h)
    (hp.length_eq.symm ▸ hl)
  refine ⟨C, hlen.trans (congrArg (· + 1) hp.length_eq), ?_⟩
  rw [he, route_split]
  cases i <;> cases j <;> simp [orient, route_reverse]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

def Outside (u v x : V) : Prop := x ≠ u ∧ x ≠ v

instance (u v x : V) : Decidable (Outside u v x) := inferInstanceAs (Decidable (_ ∧ _))

def incidence (u v x : V) (E : Multiset (Sym2 V)) : ℕ :=
  if Outside u v x then E.count s(u,x) + E.count s(v,x) else 0

theorem incidence_add (u v x : V) (E F : Multiset (Sym2 V)) :
    incidence u v x (E + F) = incidence u v x E + incidence u v x F := by
  by_cases h : Outside u v x <;> simp [incidence, h]
  omega

theorem incidence_cross {u v a x : V} (hne : u ≠ v)
    (ha : a = u ∨ a = v) (hx : Outside u v x) (t : V) :
    incidence u v t {s(a,x)} = if x = t then 1 else 0 := by
  rcases ha with rfl | rfl <;> unfold Outside at hx <;>
    simp [incidence, Outside, count_singleton, hne, Ne.symm hne] <;> grind

theorem incidence_same {u v a b : V}
    (h : (Outside u v a ∧ Outside u v b) ∨
      ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) (t : V) :
    incidence u v t {s(a,b)} = 0 := by
  simp [incidence, Outside, count_singleton]
  unfold Outside at h
  grind

def inner (x : V) : List V → Multiset (Sym2 V)
  | [] => 0
  | y :: ys => s(x,y) ::ₘ inner y ys

omit [DecidableEq V] in
theorem ends_inner (a b x : V) (ys : List V) :
    route a (x :: ys) b =
      {s(a,x)} + {s(b,(x :: ys).getLast (by simp))} + inner x ys := by
  induction ys generalizing a x with
  | nil => simp [route, inner, Sym2.eq_swap]
  | cons y ys ih =>
    rw [route, ih x y]
    simp [inner, add_comm]

structure EdgeRule (u v : V) (S : Set V) (f : Sym2 V → Sym2 V) : Prop where
  fixed (a b : V) : ((Outside u v a ∧ Outside u v b) ∨
    ((a = u ∨ a = v) ∧ (b = u ∨ b = v))) → f s(a,b) = s(a,b)
  flip (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∈ S → f s(a,x) = s(Equiv.swap u v a,x)
  keep (a x : V) : (a = u ∨ a = v) → Outside u v x →
    x ∉ S → f s(a,x) = s(a,x)

theorem inner_fixed {u v x : V} {S : Set V} {f : Sym2 V → Sym2 V}
    (rule : EdgeRule u v S f) (ys : List V) (h : ∀ t ∈ x :: ys, Outside u v t) :
    (inner x ys).map f = inner x ys := by
  induction ys generalizing x with
  | nil => simp [inner]
  | cons y ys ih =>
    simp only [inner, map_cons]
    rw [rule.fixed x y (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem inner_incidence {u v x : V} (t : V) (ys : List V)
    (h : ∀ k ∈ x :: ys, Outside u v k) : incidence u v t (inner x ys) = 0 := by
  induction ys generalizing x with
  | nil => simp [inner, incidence]
  | cons y ys ih =>
    rw [inner, ← singleton_add, incidence_add,
      incidence_same (Or.inl ⟨h _ (by simp), h _ (by simp)⟩),
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), zero_add]

def compatible (S : Set V) (ps : List (V × V)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ S ↔ p.2 ∈ S

theorem arc_pairs {u v : V} (hne : u ≠ v) (a b : V) (ha : a = u ∨ a = v)
    (hb : b = u ∨ b = v) (xs : List V) (outside : ∀ t ∈ xs, Outside u v t) :
    ∃ ps : List (V × V),
      (∀ t, (pins ps).count t = incidence u v t (route a xs b)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ i : Bool, (route a xs b).map f =
          if i then route (Equiv.swap u v a) xs (Equiv.swap u v b) else route a xs b := by
  cases xs with
  | nil =>
    refine ⟨[], fun t => ?_, fun S f rule _ => ⟨false, ?_⟩⟩
    · simp [route, pins, incidence_same (Or.inr ⟨ha, hb⟩)]
    · simp [route, rule.fixed a b (Or.inr ⟨ha, hb⟩)]
  | cons x ys =>
    let y := (x :: ys).getLast (by simp)
    have hx := outside x (by simp)
    have hy := outside y (List.getLast_mem _)
    refine ⟨[(x,y)], ?_, ?_⟩
    · intro t
      rw [ends_inner, incidence_add, incidence_add, incidence_cross hne ha hx,
        incidence_cross hne hb hy, inner_incidence t ys outside]
      by_cases e : x = t <;> by_cases e' : y = t <;> simp_all [pins, y]
    · intro S f rule hp
      have hxy : x ∈ S ↔ y ∈ S := hp (x,y) (by simp)
      by_cases sel : x ∈ S
      · refine ⟨true, ?_⟩
        simp only [if_true, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.flip a x ha hx sel, rule.flip b y hb hy (hxy.mp sel),
          inner_fixed rule ys outside]
      · refine ⟨false, ?_⟩
        simp only [Bool.false_eq_true, if_false, ends_inner, Multiset.map_add, map_singleton]
        rw [rule.keep a x ha hx sel, rule.keep b y hb hy (fun h => sel (hxy.mpr h)),
          inner_fixed rule ys outside]

def CyclePairs (u v : V) (C : Cycle (completeGraph V)) (ps : List (V × V)) : Prop :=
  (∀ t, (pins ps).count t = incidence u v t (C.edges : Multiset (Sym2 V))) ∧
  ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
    ∃ C' : Cycle (completeGraph V), C'.length = C.length ∧
      (C'.edges : Multiset (Sym2 V)) = (C.edges : Multiset (Sym2 V)).map f

theorem cycle_pairs_rooted {u v a b : V} (hne : u ≠ v)
    (order : (a = u ∧ b = v) ∨ (a = v ∧ b = u)) (C : Cycle (completeGraph V))
    (ha : a ∈ C.walk.support) : ∃ ps, CyclePairs u v C ps := by
  have pa : a = u ∨ a = v := by tauto
  have pb : b = u ∨ b = v := by tauto
  have swapA : Equiv.swap u v a = b := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  have swapB : Equiv.swap u v b = a := by rcases order with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
  obtain ⟨xs, nd, sz, len, ed, _⟩ := read_polygon C a ha
  by_cases present : b ∈ xs
  · obtain ⟨A, B, rfl⟩ := List.mem_iff_append.mp present
    have extA : ∀ t ∈ A, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    have extB : ∀ t ∈ B, Outside u v t := by
      simp [List.nodup_append] at nd
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a b pa pb A extA
    obtain ⟨qs, hq, sq⟩ := arc_pairs hne b a pb pa B extB
    rw [route_split] at ed
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro t
      rw [ed, incidence_add, ← hp, ← hq]
      simp [pins]
    · intro S f rule comp
      obtain ⟨i, hi⟩ := sp S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨j, hj⟩ := sq S f rule (fun p h => comp p (List.mem_append_right _ h))
      obtain ⟨C', hl, he⟩ := switch_two_arcs a b A B nd sz i j
      refine ⟨C', hl.trans len.symm, ?_⟩
      rw [ed, Multiset.map_add, hi, hj, swapA, swapB, he]
  · have ext : ∀ t ∈ xs, Outside u v t := by
      have := (List.nodup_cons.mp nd).1
      unfold Outside
      grind
    obtain ⟨ps, hp, sp⟩ := arc_pairs hne a a pa pa xs ext
    refine ⟨ps, fun t => ed ▸ hp t, ?_⟩
    intro S f rule comp
    obtain ⟨i, hi⟩ := sp S f rule comp
    rw [ed, hi, swapA]
    cases i with
    | false => exact ⟨C, rfl, ed⟩
    | true =>
      obtain ⟨C', hl, he⟩ := realize_polygon b xs
        (List.nodup_cons.mpr ⟨present, (List.nodup_cons.mp nd).2⟩) sz
      exact ⟨C', hl.trans len.symm, he⟩

theorem cycle_pairs {u v : V} (hne : u ≠ v) (C : Cycle (completeGraph V)) :
    ∃ ps, CyclePairs u v C ps := by
  by_cases hu : u ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inl ⟨rfl,rfl⟩) C hu
  by_cases hv : v ∈ C.walk.support
  · exact cycle_pairs_rooted hne (Or.inr ⟨rfl,rfl⟩) C hv
  have outside (a b : V) (h : s(a,b) ∈ C.edges) : Outside u v a ∧ Outside u v b := by
    have := C.walk.fst_mem_support_of_mem_edges h
    have := C.walk.snd_mem_support_of_mem_edges h
    unfold Outside
    grind
  refine ⟨[], ?_, ?_⟩
  · intro t
    have h₁ : s(u,t) ∉ C.edges := fun h => (outside _ _ h).1.1 rfl
    have h₂ : s(v,t) ∉ C.edges := fun h => (outside _ _ h).1.2 rfl
    simp [pins, incidence, h₁, h₂]
  · intro S f rule _
    refine ⟨C, rfl, ?_⟩
    conv_lhs => rw [← Multiset.map_id (C.edges : Multiset (Sym2 V))]
    apply Multiset.map_congr rfl
    intro e he
    induction e using Sym2.ind with
    | h a b => exact (rule.fixed _ _ (Or.inl (outside _ _ he))).symm

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph

def incidenceGraph {V D : Type*} (label : D → V) (mate : D → D)
    (inv : Function.Involutive mate) (free : ∀ d, mate d ≠ d) : SimpleGraph (V ⊕ D) where
  Adj a b := match a, b with
    | .inl _, .inl _ => False
    | .inl x, .inr d | .inr d, .inl x => label d = x
    | .inr c, .inr d => mate c = d
  symm := by
    constructor
    rintro (_ | a) (_ | b) h <;> try exact h
    change mate a = b at h
    subst b
    exact inv a
  loopless := by
    constructor
    rintro (_ | d)
    · exact id
    · exact free d

theorem select_pairs {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V]
    (label : D → V) (mate : D → D) (inv : Function.Involutive mate)
    (free : ∀ d, mate d ≠ d)
    (count : V → ℕ) (hc : ∀ v, count v = (Finset.univ.filter (label · = v)).card)
    (bound : ∀ v, count v ≤ 2) (w : V) (hw : count w = 1) :
    ∃ z : V, z ≠ w ∧ count z = 1 ∧ ∃ S : Set V,
      (∀ d, label d ∈ S ↔ label (mate d) ∈ S) ∧
      ∀ x, count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  classical
  let G := incidenceGraph label mate inv free
  have left (v : V) : G.degree (.inl v) = count v := by
    have h : G.neighborFinset (.inl v) =
        (Finset.univ.filter (label · = v)).map (Function.Embedding.inr) := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph]
    rw [← G.card_neighborFinset_eq_degree, h, Finset.card_map, ← hc]
  have right (d : D) : G.degree (.inr d) = 2 := by
    have h : G.neighborFinset (.inr d) = {Sum.inl (label d), Sum.inr (mate d)} := by
      ext x
      cases x <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [G, incidenceGraph, eq_comm]
    rw [← G.card_neighborFinset_eq_degree, h]
    simp
  have hb : ∀ v, G.degree v ≤ 2 := by
    rintro (x | d)
    · exact (left x).trans_le (bound x)
    · exact (right d).le
  obtain ⟨y, ⟨hne, hr, hy⟩, unique⟩ := unique_other_end G hb (.inl w) ((left w).trans hw)
  cases y with
  | inr d => simp [right] at hy
  | inl z =>
    refine ⟨z, fun h => hne (congrArg Sum.inl h), (left z).symm.trans hy,
      {x | G.Reachable (.inl w) (.inl x)}, ?_, ?_⟩
    · intro d
      have h₁ : G.Adj (.inl (label d)) (.inr d) := rfl
      have h₂ : G.Adj (.inr d) (.inr (mate d)) := rfl
      have h₃ : G.Adj (.inr (mate d)) (.inl (label (mate d))) := rfl
      have h := (h₁.reachable.trans h₂.reachable).trans h₃.reachable
      exact ⟨(·.trans h), (·.trans h.symm)⟩
    · intro x hx
      constructor
      · intro h
        by_cases e : x = w
        · exact Or.inl e
        · exact Or.inr (Sum.inl.inj (unique (.inl x) ⟨fun q => e (Sum.inl.inj q), h,
              (left x).trans hx⟩))
      · rintro (rfl | rfl)
        · exact Reachable.rfl
        · exact hr

def pinAt {V : Type*} (pairs : List (V × V)) (d : Fin pairs.length × Bool) : V :=
  if d.2 then pairs[d.1].1 else pairs[d.1].2

theorem pin_fiber {V : Type*} [DecidableEq V] (pairs : List (V × V)) (v : V) :
    (Finset.univ.filter (fun d => pinAt pairs d = v)).card = (pins pairs).count v := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  induction pairs with
  | nil => simp [pins]
  | cons p ps ih =>
    erw [Fin.sum_univ_succ (n := ps.length) (fun x => ∑ y : Bool, if pinAt (p :: ps) (x, y) = v then 1 else 0)]
    simp only [pinAt, Fin.getElem_fin, List.getElem_cons_succ, Fin.val_succ,
      Fin.val_zero, List.getElem_cons_zero] at ih ⊢
    rw [ih]
    by_cases h₁ : p.1 = v <;> by_cases h₂ : p.2 = v <;>
      simp [pins, h₁, h₂] <;> omega

theorem select_from_list {V : Type*} [Fintype V] [DecidableEq V] (pairs : List (V × V))
    (bound : ∀ x, (pins pairs).count x ≤ 2) (w : V) (hw : (pins pairs).count w = 1) :
    ∃ z, z ≠ w ∧ (pins pairs).count z = 1 ∧ ∃ S : Set V,
      (∀ p ∈ pairs, p.1 ∈ S ↔ p.2 ∈ S) ∧
      ∀ x, (pins pairs).count x = 1 → (x ∈ S ↔ x = w ∨ x = z) := by
  let mate (d : Fin pairs.length × Bool) := (d.1, !d.2)
  obtain ⟨z, hne, hz, S, hp, hs⟩ := select_pairs (pinAt pairs) mate
    (by rintro ⟨i,b⟩; cases b <;> rfl)
    (by rintro ⟨i,b⟩; cases b <;> simp [mate]) _ (fun x => (pin_fiber pairs x).symm)
    bound w hw
  refine ⟨z, hne, hz, S, ?_, hs⟩
  intro p h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact hp (⟨i, hi⟩, true)

open Multiset

variable {V : Type*} [DecidableEq V]

theorem family_pairs {u v : V} (hne : u ≠ v) (P : Family V) :
    ∃ ps : List (V × V), (∀ x, (pins ps).count x = incidence u v x (covered P)) ∧
      ∀ (S : Set V) (f : Sym2 V → Sym2 V), EdgeRule u v S f → compatible S ps →
        ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
          covered P' = (covered P).map f := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[], by simp [pins, incidence, covered], fun _ _ _ _ => ⟨0, by simp, by simp [covered]⟩⟩
  | cons C P ih =>
    obtain ⟨ps, hc, sc⟩ := cycle_pairs hne C
    obtain ⟨qs, hp, sp⟩ := ih
    refine ⟨ps ++ qs, ?_, ?_⟩
    · intro x
      simp only [covered, cons_bind, incidence_add, ← hc, show incidence u v x
        (P.bind fun c => (c.edges : Multiset (Sym2 V))) = (pins qs).count x from (hp x).symm]
      simp [pins]
    · intro S f rule comp
      obtain ⟨C', hC', eC'⟩ := sc S f rule (fun p h => comp p (List.mem_append_left _ h))
      obtain ⟨P', hP', eP'⟩ := sp S f rule (fun p h => comp p (List.mem_append_right _ h))
      exact ⟨C' ::ₘ P', by simp [hC', hP'], by
        simp only [covered, cons_bind, Multiset.map_add] at *
        rw [eC', eP']⟩

noncomputable def edgeSwap (u v : V) (S : Set V) (e : Sym2 V) : Sym2 V := by
  classical
  exact if ∃ x ∈ e, Outside u v x ∧ x ∈ S then e.map (Equiv.swap u v) else e

theorem edgeSwap_rule (u v : V) (S : Set V) : EdgeRule u v S (edgeSwap u v S) := by
  classical
  constructor
  · intro a b h
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [edgeSwap, Equiv.swap_apply_of_ne_of_ne ha.1 ha.2, Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [edgeSwap, Outside]
  · intro a x ha hx hs
    rw [edgeSwap, if_pos ⟨x, Sym2.mem_mk_right .., hx, hs⟩, Sym2.map_mk,
      Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
  · intro a x ha hx hs
    rw [edgeSwap, if_neg]
    rintro ⟨t, ht, ht', st⟩
    rcases Sym2.mem_iff.mp ht with rfl | rfl
    · rcases ha with rfl | rfl <;> simp [Outside] at ht'
    · exact hs st

theorem edgeSwap_involutive (u v : V) (S : Set V) :
    Function.Involutive (edgeSwap u v S) := by
  classical
  let g := Equiv.swap u v
  have outside (x : V) : Outside u v (g x) ↔ Outside u v x := by
    by_cases e : x = u
    · simp [g, e, Outside]
    by_cases e' : x = v
    · simp [g, e', Outside]
    simp [g, Equiv.swap_apply_of_ne_of_ne e e']
  intro e
  let sel (e : Sym2 V) := ∃ x ∈ e, Outside u v x ∧ x ∈ S
  have he : sel (e.map g) ↔ sel e := by
    constructor
    · rintro ⟨x, hx, ho, hs⟩
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hx
      have h := (outside y).mp ho
      exact ⟨y, hy, h, by simpa [g, Equiv.swap_apply_of_ne_of_ne h.1 h.2] using hs⟩
    · rintro ⟨x, hx, ho, hs⟩
      exact ⟨x, Sym2.mem_map.mpr ⟨x, hx, Equiv.swap_apply_of_ne_of_ne ho.1 ho.2⟩, ho, hs⟩
  by_cases h : sel e
  · have step : edgeSwap u v S e = e.map g := if_pos h
    rw [step, edgeSwap, if_pos (he.mpr h)]
    induction e using Sym2.ind with
    | h a b => simp [g]
  · have step : edgeSwap u v S e = e := if_neg h
    rw [step, step]

theorem switch_count {u v : V} (S : Set V) (E : Multiset (Sym2 V)) (e : Sym2 V) :
    (E.map (edgeSwap u v S)).count e = E.count (edgeSwap u v S e) := by
  let f := edgeSwap u v S
  have inv := edgeSwap_involutive u v S
  exact (congrArg (fun k => (E.map f).count k) (inv e)).symm.trans
    (count_map_eq_count' f E inv.injective (f e))

theorem equal_swap_image {u v : V} (E : Multiset (Sym2 V)) (hE : E.Nodup)
    (S T : Set V) (same : ∀ x, incidence u v x E = 1 → (x ∈ S ↔ x ∈ T)) :
    E.map (edgeSwap u v S) = E.map (edgeSwap u v T) := by
  classical
  let rS := edgeSwap_rule u v S
  let rT := edgeSwap_rule u v T
  have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) :
      E.count (edgeSwap u v S s(a,x)) = E.count (edgeSwap u v T s(a,x)) := by
    by_cases e : incidence u v x E = 1
    · by_cases h : x ∈ S
      · rw [rS.flip _ _ ha hx h, rT.flip _ _ ha hx ((same x e).mp h)]
      · rw [rS.keep _ _ ha hx h, rT.keep _ _ ha hx (fun h' => h ((same x e).mpr h'))]
    · have h₁ := nodup_iff_count_le_one.mp hE s(u,x)
      have h₂ := nodup_iff_count_le_one.mp hE s(v,x)
      simp [incidence, hx] at e
      have eq : E.count s(u,x) = E.count s(v,x) := by omega
      by_cases hs : x ∈ S <;> by_cases ht : x ∈ T <;>
        simp only [rS.flip _ _ ha hx, rT.flip _ _ ha hx, rS.keep _ _ ha hx,
          rT.keep _ _ ha hx, hs, ht, not_false_eq_true] <;>
        rcases ha with rfl | rfl <;> simp_all
  ext e
  rw [switch_count, switch_count]
  induction e using Sym2.ind with
  | h a b =>
    by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
    · rw [rS.fixed _ _ (Or.inl ⟨ha,hb⟩), rT.fixed _ _ (Or.inl ⟨ha,hb⟩)]
    · rw [Sym2.eq_swap (a := a)]
      exact cross b a (by unfold Outside at hb; tauto) ha
    · exact cross a b (by unfold Outside at ha; tauto) hb
    · have both : (a = u ∨ a = v) ∧ (b = u ∨ b = v) := by unfold Outside at *; tauto
      rw [rS.fixed _ _ (Or.inr both), rT.fixed _ _ (Or.inr both)]

theorem packing_switch [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (w : V) (hw : incidence u v w (covered P) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, (covered P').Nodup ∧ P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  obtain ⟨ps, hc, hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc, incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  obtain ⟨z, hzw, hz, S, comp, ends⟩ := select_from_list ps bound w ((hc w).trans hw)
  obtain ⟨P', hl, he⟩ := hp S _ (edgeSwap_rule u v S) comp
  refine ⟨z, hzw, (hc z).symm.trans hz, P', ?_, hl, he.trans ?_⟩
  · rw [he, nodup_map_iff_of_injective (edgeSwap_involutive u v S).injective]
    exact pack
  · apply equal_swap_image _ pack
    intro x hx
    simpa using ends x ((hc x).trans hx)

theorem packing_switch_avoiding [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (pack : (covered P).Nodup) (O F : Finset V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O, incidence u v x (covered P) = 1) :
    ∃ w ∈ O, ∃ z ∉ F, z ≠ w ∧ incidence u v z (covered P) = 1 ∧
      ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {w,z}) := by
  classical
  obtain ⟨ps,hc,hp⟩ := family_pairs hne P
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc,incidence]
    have h₁ := nodup_iff_count_le_one.mp pack s(u,x)
    have h₂ := nodup_iff_count_le_one.mp pack s(v,x)
    split <;> omega
  choose mate ne hm sel comp ends using
    (fun x : O => select_from_list ps bound x ((hc x).trans (odd x x.property)))
  have flip (x : O) (z : V) (S : Set V) (c : compatible S ps)
      (h : ∀ t, (pins ps).count t = 1 → (t ∈ S ↔ t = x.val ∨ t = z)) :
      ∃ P' : Family V, P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered P' = (covered P).map (edgeSwap u v {x.val,z}) := by
    obtain ⟨P',lP,eP⟩ := hp S _ (edgeSwap_rule ..) c
    refine ⟨P',lP,eP.trans (equal_swap_image _ pack _ _ ?_)⟩
    intro t ht
    simpa using h t ((hc t).trans ht)
  by_cases h : ∃ x, mate x ∉ F
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,x.property,mate x,hx,ne x,(hc _).symm.trans (hm x),flip x _ _ (comp x) (ends x)⟩
  push Not at h
  have collision : ¬ Function.Injective (fun x : O => (⟨mate x,h x⟩ : F)) := by
    intro inj
    have := Fintype.card_le_of_injective _ inj
    simp at this
    omega
  simp only [Function.Injective,Subtype.ext_iff] at collision
  push Not at collision
  obtain ⟨x,y,same,distinct⟩ := collision
  have outside := Finset.disjoint_left.mp sep y.property
  refine ⟨x,x.property,y,outside,Ne.symm distinct,odd y y.property,?_⟩
  let S := {t : V | ¬ (t ∈ sel x ↔ t ∈ sel y)}
  apply flip x y S
  · intro p hmem
    change (¬ (_ ↔ _)) ↔ (¬ (_ ↔ _))
    rw [comp x p hmem,comp y p hmem]
  · intro t ht
    change (¬ (_ ↔ _)) ↔ _
    rw [ends x _ ht,ends y _ ht]
    have mx := ne x
    have my := ne y
    grind

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem full_count (a b : V) :
    (allEdges V).count s(a,b) = if a = b then 0 else 1 := by
  by_cases h : a = b
  · simp [allEdges, h]
  · rw [if_neg h]
    exact nodup_iff_count_eq_one.mp (completeGraph V).edgeFinset.nodup _ (mem_edgeFinset.mpr h)

theorem full_swap (u v : V) (S : Set V) : (allEdges V).map (edgeSwap u v S) = allEdges V := by
  classical
  apply Multiset.ext.mpr
  intro e
  rw [switch_count]
  induction e using Sym2.ind with
  | h a b =>
    rw [edgeSwap]
    split
    · simp [Sym2.map_mk, full_count]
    · rfl

end EvenJoinProof.AlspachSwitch
namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset
variable {V : Type*} [DecidableEq V]
theorem matching_pairs (u v : V) (M : Multiset (Sym2 V)) (mate : V → V)
    (inv : Function.Involutive mate) (free : ∀ a, mate a ≠ a)
    (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0) :
    ∃ ps : List (V × V), (∀ t, (pins ps).count t = incidence u v t M) ∧
      ∀ S, compatible S ps →
        M.map (edgeSwap u v S) = M ∨ M.map (edgeSwap u v S) = M.map (Sym2.map (Equiv.swap u v)) := by
  classical
  let ps : List (V × V) := if mate u = v then [] else [(mate u,mate v)]
  have symm : mate u = v ↔ mate v = u := ⟨fun h => h ▸ inv u, fun h => h ▸ inv v⟩
  refine ⟨ps,?_,?_⟩
  · intro t
    by_cases h : mate u = v
    · simp [ps,h,pins,incidence,edge,symm.mp h,Outside]
      grind
    · have h' := mt symm.mpr h
      by_cases ht : Outside u v t
      · by_cases hu : mate u = t <;> by_cases hv : mate v = t <;> simp [ps,h,pins,incidence,ht,edge,hu,hv,ht.2]
      · unfold Outside at ht
        have hu := free u
        have hv := free v
        rcases (show t = u ∨ t = v by tauto) with rfl|rfl <;>
          simp [ps,h,pins,incidence,Outside,h',hu,hv]
  · intro S comp
    have agree : mate u ≠ v → (mate u ∈ S ↔ mate v ∈ S) := by
      intro h
      exact comp (mate u,mate v) (by simp [ps,h])
    let on := mate u ∈ S ∧ mate u ≠ v
    let perm : V ≃ V := if on then Equiv.swap u v else Equiv.refl V
    have cross (a x : V) (ha : a = u ∨ a = v) (hx : Outside u v x) (hm : s(a,x) ∈ M) :
        edgeSwap u v S s(a,x) = s(perm a,perm x) := by
      have hc := count_pos.mpr hm
      rw [edge] at hc
      have m : mate a = x := by split at hc <;> simp_all
      have h : mate u ≠ v := by rcases ha with rfl|rfl <;> grind [Outside]
      have iffS : x ∈ S ↔ on := by
        rcases ha with rfl|rfl <;> subst x <;> simp [on,h,agree h]
      have px : perm x = x := by
        dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2]
      rw [px]
      by_cases hon : on
      · rw [(edgeSwap_rule u v S).flip a x ha hx (iffS.mpr hon)]
        simp [perm,hon]
      · rw [(edgeSwap_rule u v S).keep a x ha hx (mt iffS.mp hon)]
        simp [perm,hon]
    have mapped : M.map (edgeSwap u v S) = M.map (Sym2.map perm) := by
      apply Multiset.map_congr rfl
      intro e hm
      induction e using Sym2.ind with
      | h a b =>
        rw [Sym2.map_mk]
        by_cases ha : Outside u v a <;> by_cases hb : Outside u v b
        · rw [(edgeSwap_rule ..).fixed _ _ (.inl ⟨ha,hb⟩)]
          dsimp [perm]; split <;> simp [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2,
            Equiv.swap_apply_of_ne_of_ne hb.1 hb.2]
        · rw [Sym2.eq_swap (a := a)] at hm ⊢
          rw [Sym2.eq_swap (a := perm a)]
          exact cross b a (by unfold Outside at hb; tauto) ha hm
        · exact cross a b (by unfold Outside at ha; tauto) hb hm
        · have aa : a = u ∨ a = v := by unfold Outside at ha; tauto
          have bb : b = u ∨ b = v := by unfold Outside at hb; tauto
          rw [(edgeSwap_rule ..).fixed _ _ (.inr ⟨aa,bb⟩)]
          have ne : a ≠ b := by
            rintro rfl
            have := count_pos.mpr hm
            simp [edge,free] at this
          by_cases hon : on <;> rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;>
            simp_all [perm]
    by_cases h : on
    · exact Or.inr (by simpa [perm,h] using mapped)
    · exact Or.inl (by simpa [perm,h] using mapped)

theorem packing_switch_with_matching [Fintype V] {u v : V} (hne : u ≠ v) (P : Family V)
    (M : Multiset (Sym2 V)) (mate : V → V) (inv : Function.Involutive mate)
    (free : ∀ a, mate a ≠ a) (edge : ∀ a b, M.count s(a,b) = if mate a = b then 1 else 0)
    (nd : (covered P + M).Nodup) (w : V) (hw : incidence u v w (covered P + M) = 1) :
    ∃ z, z ≠ w ∧ incidence u v z (covered P + M) = 1 ∧ ∃ Q N,
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      (N = M ∨ N = M.map (Sym2.map (Equiv.swap u v))) ∧
      covered Q + N = (covered P + M).map (edgeSwap u v {w,z}) := by
  obtain ⟨cs,hc,changeC⟩ := family_pairs hne P
  obtain ⟨ms,hm,changeM⟩ := matching_pairs u v M mate inv free edge
  have counts (t) : (pins (cs ++ ms)).count t = incidence u v t (covered P + M) := by
    rw [incidence_add, ← hc, ← hm]
    simp [pins]
  have bound (t) : (pins (cs ++ ms)).count t ≤ 2 := by
    rw [counts,incidence]
    have h₁ := nodup_iff_count_le_one.mp nd s(u,t)
    have h₂ := nodup_iff_count_le_one.mp nd s(v,t)
    split <;> omega
  obtain ⟨z,zw,hz,S,comp,ends⟩ := select_from_list _ bound w ((counts w).trans hw)
  obtain ⟨Q,rel,eq⟩ := changeC S _ (edgeSwap_rule ..)
    (fun p hp => comp p (List.mem_append_left _ hp))
  refine ⟨z,zw,(counts z).symm.trans hz,Q,M.map (edgeSwap u v S),
    rel,
    changeM S (fun p hp => comp p (List.mem_append_right _ hp)),?_⟩
  rw [eq, ← Multiset.map_add]
  apply equal_swap_image _ nd
  intro t ht
  simpa using ends t ((counts t).trans ht)

theorem perfectEdges_map {M : Multiset (Sym2 V)} (h : PerfectEdges M) (g : V ≃ V) :
    PerfectEdges (M.map (Sym2.map g)) := by
  obtain ⟨m,hi,hf,he⟩ := h
  refine ⟨fun x => g (m (g.symm x)),fun x => by simp [hi _],
    fun x h => hf (g.symm x) (g.eq_symm_apply.mpr h),?_⟩
  intro a b
  obtain ⟨a,rfl⟩ := g.surjective a
  obtain ⟨b,rfl⟩ := g.surjective b
  rw [← Sym2.map_mk g a b, count_map_eq_count' _ M (Sym2.map.injective g.injective),he]
  simp

variable [Fintype V]
theorem switch_leave {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E ∈ offMatch V) (w : V) (hw : incidence u v w E = 1) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered P' + E.map (edgeSwap u v {w,z}) ∈ offMatch V := by
  obtain ⟨M,⟨m,inv,free,edge⟩,cov⟩ := full
  have full : (covered P + M) + E = allEdges V := by convert cov using 1; ac_rfl
  have nd := Multiset.nodup_of_le (show covered P + M ≤ allEdges V by
    rw [← full]; exact Multiset.le_add_right ..) (completeGraph V).edgeFinset.nodup
  have diff (x) : incidence u v x E = 1 ↔ incidence u v x (covered P + M) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) full
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence,hx,full_count,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [incidence,hx]
  obtain ⟨z,hz,hi,Q,N,hl,hn,eq⟩ := packing_switch_with_matching hne P M m inv free edge nd w ((diff w).mp hw)
  refine ⟨z,hz,(diff z).mpr hi,Q,hl,N,?_,?_⟩
  · rcases hn with rfl|rfl
    · exact ⟨m,inv,free,edge⟩
    · exact perfectEdges_map ⟨m,inv,free,edge⟩ _
  · calc _ = (covered Q + N) + E.map (edgeSwap u v {w,z}) := by ac_rfl
         _ = _ := by rw [eq,← Multiset.map_add,full,full_swap]
end EvenJoinProof.AlspachSwitch
namespace EvenJoinProof.AlspachTransfer

open SimpleGraph AlspachConjecture Multiset EvenJoinProof.AlspachSwitch

abbrev Decomposes {n : ℕ} (P : Family (Fin n)) := covered P ∈ offMatch (Fin n)

abbrev Realizes (n : ℕ) (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle (completeGraph (Fin n))),
    Decomposes C ∧ lengths C = m

abbrev KCycle (n : ℕ) := Cycle (completeGraph (Fin n))
abbrev JoinStatement := ∀ n, Even n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
  3 ≤ a → 4+a ≤ b → b < n → 4+a+b ≤ n+1 → Realizes n (4 ::ₘ a ::ₘ b ::ₘ r) →
  Realizes n ((4+a) ::ₘ b ::ₘ r)
end EvenJoinProof.AlspachTransfer
namespace EvenJoinProof.AlspachSwitch
open EvenJoinProof.AlspachTransfer
theorem decomposes_iff_covered {n : ℕ} (P : Family (Fin n)) :
    Decomposes P ↔ covered P ∈ offMatch (Fin n) := Iff.rfl
end EvenJoinProof.AlspachSwitch
namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset
variable {V : Type*} [DecidableEq V] [Fintype V]
theorem switch_leave_avoiding {u v : V} (hne : u ≠ v) (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E ∈ offMatch V) (O F : Finset V) (cut : F.card < O.card)
    (sep : Disjoint O F) (odd : ∀ x ∈ O, incidence u v x E = 1) :
    ∃ w ∈ O, ∃ z ∉ F, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family V,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + E.map (edgeSwap u v {w,z}) ∈ offMatch V := by
  classical
  obtain ⟨M,hm,eq⟩ := full
  obtain ⟨m,mi,mf,me⟩ := hm
  have cov : (covered P + M) + E = allEdges V := by convert eq using 1; ac_rfl
  have nd := Multiset.nodup_of_le (show covered P + M ≤ allEdges V by
    rw [← cov]; exact Multiset.le_add_right ..) (completeGraph V).edgeFinset.nodup
  have diff (x) : incidence u v x E = 1 ↔ incidence u v x (covered P + M) = 1 := by
    by_cases hx : Outside u v x
    · have h := congrArg (incidence u v x) cov
      rw [incidence_add] at h
      have ht : incidence u v x (allEdges V) = 2 := by
        simp [incidence,hx,full_count,Ne.symm hx.1,Ne.symm hx.2]
      omega
    · simp [incidence,hx]
  obtain ⟨cs,cnt,cShift⟩ := family_pairs hne P
  obtain ⟨ms,mc,mShift⟩ := matching_pairs u v M m mi mf me
  let ps := cs ++ ms
  have hc (t : V) : (pins ps).count t = incidence u v t (covered P + M) := by
    simp [ps,pins,incidence_add,←cnt,←mc]
  have bound (x : V) : (pins ps).count x ≤ 2 := by
    rw [hc,incidence]
    have h₁ := nodup_iff_count_le_one.mp nd s(u,x)
    have h₂ := nodup_iff_count_le_one.mp nd s(v,x)
    split <;> omega
  choose mate ne hm sel comp ends using
    (fun x : O => select_from_list ps bound x ((hc x).trans ((diff x).mp (odd x x.property))))
  have flip (x : O) (z : V) (S : Set V) (c : compatible S ps)
      (h : ∀ t, (pins ps).count t = 1 → (t ∈ S ↔ t = x.val ∨ t = z)) :
      ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
        covered Q + E.map (edgeSwap u v {x.val,z}) ∈ offMatch V := by
    obtain ⟨Q,lQ,eQ⟩ := cShift S _ (edgeSwap_rule ..) (fun p hp => c p (List.mem_append_left _ hp))
    let N := M.map (edgeSwap u v S)
    have kn := mShift S (fun p hp => c p (List.mem_append_right _ hp))
    have hn : PerfectEdges N := by
      rcases kn with he|he
      · change PerfectEdges (M.map (edgeSwap u v S))
        rw [he]
        exact ⟨m,mi,mf,me⟩
      · change PerfectEdges (M.map (edgeSwap u v S))
        rw [he]
        exact perfectEdges_map ⟨m,mi,mf,me⟩ _
    refine ⟨Q,lQ,N,hn,?_⟩
    have ee : covered Q + N = (covered P + M).map (edgeSwap u v {x.val,z}) := by
      rw [eQ,←Multiset.map_add]
      apply equal_swap_image _ nd
      intro t ht
      simpa using h t ((hc t).trans ht)
    calc _ = (covered Q + N) + E.map (edgeSwap u v {x.val,z}) := by ac_rfl
         _ = _ := by rw [ee,←Multiset.map_add,cov,full_swap]
  by_cases h : ∃ x, mate x ∉ F
  · obtain ⟨x,hx⟩ := h
    exact ⟨x,x.property,mate x,hx,ne x,(diff _).mpr ((hc _).symm.trans (hm x)),flip x _ _ (comp x) (ends x)⟩
  push Not at h
  have collision : ¬ Function.Injective (fun x : O => (⟨mate x,h x⟩ : F)) := by
    intro inj
    have := Fintype.card_le_of_injective _ inj
    simp at this
    omega
  simp only [Function.Injective,Subtype.ext_iff] at collision
  push Not at collision
  obtain ⟨x,y,same,distinct⟩ := collision
  have outside := Finset.disjoint_left.mp sep y.property
  refine ⟨x,x.property,y,outside,Ne.symm distinct,odd y y.property,?_⟩
  let S := {t : V | ¬ (t ∈ sel x ↔ t ∈ sel y)}
  apply flip x y S
  · intro p hmem
    change (¬ (_ ↔ _)) ↔ (¬ (_ ↔ _))
    rw [comp x p hmem,comp y p hmem]
  · intro t ht
    change (¬ (_ ↔ _)) ↔ _
    rw [ends x _ ht,ends y _ ht]
    have mx := ne x
    have my := ne y
    grind

end EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset AlspachConjecture

open Classical in
def EvenJoinProof.EvenRealizes (n : ℕ) (m : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    ∃ C : Multiset (Cycle (completeGraph (Fin n) \ J.spanningCoe)),
      IsCycleDecomposition (completeGraph (Fin n) \ J.spanningCoe) C ∧ lengths C = m

def EvenJoinProof.EvenJoinCycles : Prop :=
  ∀ (n : ℕ), Even n → 15 ≤ n → ∀ (r : Multiset ℕ) (a b : ℕ),
    3 ≤ a → 3 + a ≤ b → b < n → 3 + a + b ≤ n + 1 →
    EvenJoinProof.EvenRealizes n (3 ::ₘ a ::ₘ b ::ₘ r) →
    EvenJoinProof.EvenRealizes n ((3 + a) ::ₘ b ::ₘ r)

namespace EvenJoinProof.AlspachSwitch
variable {V : Type*} {G H : SimpleGraph V}
open Classical in
noncomputable def coverage (C : Multiset (Cycle G)) (e : Sym2 V) : ℕ :=
  (C.filter fun c => e ∈ c.edges).card

theorem change_decomposition_instances {f₁ f₂ : Fintype V} {d₁ d₂ : DecidableEq V}
    {r₁ r₂ : DecidableRel G.Adj} {C : Multiset (Cycle G)}
    (h : @IsCycleDecomposition V f₁ d₁ G r₁ C) : @IsCycleDecomposition V f₂ d₂ G r₂ C := by
  have hf : f₂ = f₁ := Subsingleton.elim _ _
  have hd : d₂ = d₁ := Subsingleton.elim _ _
  have hr : r₂ = r₁ := Subsingleton.elim _ _
  subst f₂ d₂ r₂
  exact h

theorem decomposition_iff_coverage [Fintype V] [dv : DecidableEq V] [DecidableRel G.Adj]
    (C : Multiset (Cycle G)) : IsCycleDecomposition G C ↔
      ∀ e ∈ G.edgeFinset, coverage C e = 1 := by
  have h : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  rfl

open Classical in
theorem coverage_cons (c : Cycle G) (C : Multiset (Cycle G)) (e : Sym2 V) :
    coverage (c ::ₘ C) e = (if e ∈ c.edges then 1 else 0) + coverage C e := by
  classical
  by_cases h : e ∈ c.edges <;> simp [coverage, h, Nat.add_comm]

theorem transfer_family (C : Multiset (Cycle G))
    (hs : ∀ c ∈ C, ∀ e ∈ c.edges, e ∈ H.edgeSet) :
    ∃ D : Multiset (Cycle H), lengths D = lengths C ∧ ∀ e, coverage D e = coverage C e := by
  classical
  let pull (c : {c // c ∈ C}) : Cycle H :=
    ⟨c.val.base, c.val.walk.transfer H (hs _ c.property), c.val.isCycle.transfer _⟩
  have he (c : {c // c ∈ C}) : (pull c).edges = c.val.edges := Walk.edges_transfer ..
  have hl (c : {c // c ∈ C}) : (pull c).length = c.val.length := Walk.length_transfer ..
  refine ⟨C.attach.map pull, ?_, ?_⟩
  · unfold lengths
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun c _ => hl c).trans (C.attach_map_val' _)
  · intro e
    unfold coverage
    rw [Multiset.filter_map, Multiset.card_map]
    conv_rhs => rw [← C.attach_map_val, Multiset.filter_map, Multiset.card_map]
    exact congrArg Multiset.card (Multiset.filter_congr (fun c _ => by simp [he]))

theorem edge_of_positive_coverage {C : Multiset (Cycle G)} {e : Sym2 V} (hc : 0 < coverage C e) :
    e ∈ G.edgeSet := by
  classical
  obtain ⟨c,hc⟩ := Multiset.card_pos_iff_exists_mem.mp hc
  exact c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc).2

open Classical in
theorem realize_packing [Fintype V] [dv : DecidableEq V] [DecidableRel H.Adj]
    (C : Multiset (Cycle G)) (hc : ∀ e, coverage C e = if e ∈ H.edgeSet then 1 else 0) :
    ∃ D : Multiset (Cycle H), IsCycleDecomposition H D ∧ lengths D = lengths C := by
  classical
  have hdec : dv = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst dv
  have hs (c) (hm : c ∈ C) (e) (he : e ∈ c.edges) : e ∈ H.edgeSet := by
    by_contra hn
    have hx : 0 < coverage C e := Multiset.card_pos_iff_exists_mem.mpr
      ⟨c,Multiset.mem_filter.mpr ⟨hm,he⟩⟩
    simp [hc,hn] at hx
  obtain ⟨D,hl,hd⟩ := transfer_family C hs
  refine ⟨D,(decomposition_iff_coverage _).mpr (fun e he => ?_),hl⟩
  rw [hd,hc,if_pos (mem_edgeFinset.mp he)]

variable [Fintype V] [DecidableEq V]
open Classical in
theorem perfect_matching_edges (I : (completeGraph V).Subgraph) (hI : I.IsPerfectMatching) :
    PerfectEdges I.spanningCoe.edgeFinset.val := by
  classical
  let m (x : V) := (Subgraph.isPerfectMatching_iff.mp hI x).choose
  have adj (x) : I.Adj x (m x) := (Subgraph.isPerfectMatching_iff.mp hI x).choose_spec.1
  have inv (x) : m (m x) = x := hI.1.eq_of_adj_left (adj _) (adj x).symm
  refine ⟨m,inv,fun x => (I.adj_sub (adj x)).symm,?_⟩
  intro a b
  by_cases h : m a = b
  · rw [if_pos h]
    exact nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
      (mem_edgeFinset.mpr (h ▸ adj a))
  · rw [if_neg h,count_eq_zero]
    intro he
    exact h (hI.1.eq_of_adj_left (adj a) (mem_edgeFinset.mp he))

omit [Fintype V] in
theorem count_covered_eq_coverage (C : Family V) (e : Sym2 V) :
    (covered C).count e = coverage C e := by
  classical
  induction C using Multiset.induction_on with
  | empty => simp [covered,coverage]
  | cons c C ih =>
    rw [show covered (c ::ₘ C) = (c.edges : Multiset _) + covered C from cons_bind ..,
      count_add, ih,coverage_cons]
    by_cases h : e ∈ c.edges
    · rw [if_pos h, nodup_iff_count_eq_one.mp (show (c.edges : Multiset (Sym2 V)).Nodup from c.isCycle.isTrail.edges_nodup) _ h]
    · rw [if_neg h, count_eq_zero_of_notMem h]

open Classical in
theorem realizes_off_matching (I : (completeGraph V).Subgraph) (P : Family V)
    (full : covered P + I.spanningCoe.edgeFinset.val = allEdges V) :
    ∃ D : Multiset (SimpleGraph.Cycle (completeGraph V \ I.spanningCoe)),
      IsCycleDecomposition _ D ∧ lengths D = lengths P := by
  classical
  apply realize_packing P
  intro e
  have h := congrArg (count e) full
  rw [count_add,count_covered_eq_coverage] at h
  induction e using Sym2.ind with
  | h a b =>
    rw [full_count] at h
    by_cases hi : I.Adj a b
    · have one := nodup_iff_count_eq_one.mp I.spanningCoe.edgeFinset.nodup _
        (mem_edgeFinset.mpr hi : s(a,b) ∈ I.spanningCoe.edgeFinset)
      change coverage P s(a,b) = if a ≠ b ∧ ¬ I.Adj a b then 1 else 0
      rw [if_neg (fun hh => hh.2 hi)]
      rw [one,if_neg (I.adj_sub hi)] at h
      omega
    · have zero := count_eq_zero_of_notMem (show s(a,b) ∉ I.spanningCoe.edgeFinset.val from
        fun hm => hi (mem_edgeFinset.mp hm))
      change coverage P s(a,b) = if a ≠ b ∧ ¬ I.Adj a b then 1 else 0
      rw [zero,add_zero] at h
      by_cases eq : a = b <;> simpa [eq,hi] using h

open Classical in
theorem matching_complement_edges (I : (completeGraph V).Subgraph) :
    (completeGraph V \ I.spanningCoe).edgeFinset.val + I.spanningCoe.edgeFinset.val = allEdges V := by
  classical
  have cnt (s : Finset (Sym2 V)) (e : Sym2 V) : s.val.count e = if e ∈ s then 1 else 0 := by
    by_cases h : e ∈ s
    · exact (nodup_iff_count_eq_one.mp s.nodup _ h).trans (if_pos h).symm
    · rw [if_neg h,count_eq_zero]; exact h
  apply Multiset.ext.mpr
  intro e
  induction e using Sym2.ind with
  | h a b =>
    rw [count_add,full_count]
    simp only [cnt,mem_edgeFinset,mem_edgeSet]
    change (if a ≠ b ∧ ¬ I.Adj a b then 1 else 0) + (if I.Adj a b then 1 else 0) =
      if a = b then 0 else 1
    have ne : I.Adj a b → a ≠ b := fun h => I.adj_sub h
    split_ifs <;> grind

open Classical in
theorem packing_from_decomposition {G : SimpleGraph V} [DecidableRel G.Adj]
    (M : Multiset (Sym2 V)) (model : G.edgeFinset.val + M = allEdges V)
    {D : Multiset (SimpleGraph.Cycle G)} (hd : IsCycleDecomposition G D) :
    ∃ P : Family V, lengths P = lengths D ∧ covered P + M = allEdges V := by
  classical
  obtain ⟨P,lp,cov⟩ := transfer_family (H := completeGraph V) D (fun c _ e he =>
    (SimpleGraph.edgeSet_mono (show G ≤ completeGraph V from le_top)) (c.walk.edges_subset_edgeSet he))
  refine ⟨P,lp,?_⟩
  suffices eq : covered P = G.edgeFinset.val by rw [eq,model]
  apply Multiset.ext.mpr
  intro e
  rw [count_covered_eq_coverage,cov]
  by_cases h : e ∈ G.edgeFinset
  · exact ((decomposition_iff_coverage _).mp hd e h).trans
      (nodup_iff_count_eq_one.mp G.edgeFinset.nodup _ h).symm
  · rw [count_eq_zero_of_notMem h]
    by_contra! pos
    exact h (mem_edgeFinset.mpr (edge_of_positive_coverage (by omega : 0 < coverage D e)))

def matchingFrom {V : Type*} (m : V → V) (hi : Function.Involutive m) (hf : ∀ x, m x ≠ x) :
    (completeGraph V).Subgraph where
  verts := Set.univ
  Adj x y := m x = y
  symm := ⟨by rintro x _ rfl; exact hi x⟩
  adj_sub := fun {x _} h e => hf x (h.trans e.symm)
  edge_vert := fun _ => Set.mem_univ _

theorem matchingFrom_perfect {V : Type*} (m : V → V) (hi : Function.Involutive m)
    (hf : ∀ x, m x ≠ x) : (matchingFrom m hi hf).IsPerfectMatching :=
  Subgraph.isPerfectMatching_iff.mpr (fun x => ⟨m x,rfl,fun _ h => Eq.symm h⟩)

theorem evenRealizes_iff {n : ℕ} {m : Multiset ℕ} :
    EvenJoinProof.EvenRealizes n m ↔ EvenJoinProof.AlspachTransfer.Realizes n m := by
  classical
  constructor
  · rintro ⟨J,hJ,C,hd,hl⟩
    let G := completeGraph (Fin n) \ J.spanningCoe
    have same (a b : Fintype G.edgeSet) : (@SimpleGraph.edgeFinset _ G a).val = (@SimpleGraph.edgeFinset _ G b).val :=
      congrArg (fun i => (@SimpleGraph.edgeFinset _ G i).val) (Subsingleton.elim a b)
    obtain ⟨P,lp,cov⟩ := packing_from_decomposition J.spanningCoe.edgeFinset.val
      ((congrArg (· + _) (same _ _)).trans (matching_complement_edges J)) hd
    exact ⟨P,⟨_,perfect_matching_edges J hJ,cov⟩,lp.trans hl⟩
  · rintro ⟨P,⟨M,⟨mate,hi,hf,he⟩,cov⟩,hl⟩
    let J := matchingFrom mate hi hf
    have eq : J.spanningCoe.edgeFinset.val = M := by
      apply Multiset.ext.mpr
      intro e
      induction e using Sym2.ind with
      | h x y =>
        have mem : s(x,y) ∈ J.spanningCoe.edgeFinset.val ↔ mate x = y := by
          change s(x,y) ∈ J.spanningCoe.edgeFinset ↔ J.spanningCoe.Adj x y
          exact mem_edgeFinset
        rw [he]
        split_ifs with h
        · exact nodup_iff_count_eq_one.mp J.spanningCoe.edgeFinset.nodup _ (mem.mpr h)
        · exact count_eq_zero.mpr (mt mem.mp h)
    obtain ⟨C,dec,len⟩ := realizes_off_matching J P (eq.symm ▸ cov)
    exact ⟨J,matchingFrom_perfect ..,C,dec,len.trans hl⟩
end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset
theorem off_card {n : ℕ} {E : Multiset (Sym2 (Fin n))} (h : E ∈ offMatch (Fin n)) :
    E.card = (allEdges (Fin n)).card - n / 2 := by
  classical
  obtain ⟨M,⟨mate,mi,mf,he⟩,full⟩ := h
  let J := matchingFrom mate mi mf
  have eq : J.spanningCoe.edgeFinset.val = M := by
    apply Multiset.ext.mpr
    intro e
    induction e using Sym2.ind with
    | h x y =>
      have mem : s(x,y) ∈ J.spanningCoe.edgeFinset.val ↔ mate x = y := by
        change s(x,y) ∈ J.spanningCoe.edgeFinset ↔ J.spanningCoe.Adj x y
        exact mem_edgeFinset
      rw [he]
      split_ifs with h
      · exact nodup_iff_count_eq_one.mp J.spanningCoe.edgeFinset.nodup _ (mem.mpr h)
      · exact count_eq_zero.mpr (mt mem.mp h)
  have degree (x) : J.spanningCoe.degree x = 1 := by
    have eq' : J.spanningCoe.neighborFinset x = {mate x} := by
      ext z; simp only [mem_neighborFinset,Finset.mem_singleton]; exact eq_comm
    rw [← card_neighborFinset_eq_degree,eq',Finset.card_singleton]
  have k := J.spanningCoe.sum_degrees_eq_twice_card_edges
  simp only [degree,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at k
  change n = 2 * J.spanningCoe.edgeFinset.val.card at k
  rw [eq] at k
  have size := congrArg Multiset.card full
  rw [card_add] at size
  omega
end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset

def pairSwitch {V : Type*} [DecidableEq V] (u v w z : V) : Sym2 V → Sym2 V :=
  Sym2.lift ⟨fun a b =>
    if a = w ∨ a = z ∨ b = w ∨ b = z then s(Equiv.swap u v a, Equiv.swap u v b) else s(a,b),
    fun a b => by
      dsimp only
      by_cases h : a = w ∨ a = z ∨ b = w ∨ b = z
      · rw [if_pos h, if_pos (by tauto), Sym2.eq_swap]
      · rw [if_neg h, if_neg (by tauto), Sym2.eq_swap]⟩

theorem map_route {V W : Type*} (f : V → W) (a b : V) (xs : List V) :
    (route a xs b).map (Sym2.map f) = route (f a) (xs.map f) (f b) := by
  induction xs generalizing a with
  | nil => simp [route]
  | cons x xs ih => simp [route, ih]

theorem pairSwitch_embed {V W : Type*} [DecidableEq V] [DecidableEq W] (f : V ↪ W)
    (u v w z : V) (E : Multiset (Sym2 V)) :
    (E.map (Sym2.map f)).map (pairSwitch (f u) (f v) (f w) (f z)) =
      (E.map (pairSwitch u v w z)).map (Sym2.map f) := by
  have natural (x : V) : (Equiv.swap (f u) (f v)) (f x) = f (Equiv.swap u v x) := by
    by_cases hx : x = u <;> by_cases hy : x = v <;> simp [Equiv.swap_apply_def, hx, hy, f.injective.eq_iff]
  simp only [Multiset.map_map]
  apply Multiset.map_congr rfl
  intro e _
  induction e using Sym2.ind with
  | h a b =>
    simp only [Function.comp_apply, Sym2.map_mk, pairSwitch, Sym2.lift_mk,
      f.injective.eq_iff]
    split <;> simp [natural]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem incidence_embed (f : V ↪ W) (u v x : V) (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) (f x) (E.map (Sym2.map f)) = incidence u v x E := by
  have out : Outside (f u) (f v) (f x) ↔ Outside u v x := by
    simp [Outside]
  unfold incidence
  simp only [out]
  split <;> try rfl
  exact congrArg₂ (· + ·)
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(u,x))
    (count_map_eq_count' _ E (Sym2.map.injective f.injective) s(v,x))

omit [DecidableEq V] in
theorem no_incidence_off_image (f : V ↪ W) (u v : V) (x : W) (hx : x ∉ Set.range f)
    (E : Multiset (Sym2 V)) :
    incidence (f u) (f v) x (E.map (Sym2.map f)) = 0 := by
  have no (a : V) : s(f a,x) ∉ E.map (Sym2.map f) := by
    rintro h
    obtain ⟨e, _, he⟩ := Multiset.mem_map.mp h
    have hm : x ∈ e.map f := he ▸ Sym2.mem_mk_right ..
    obtain ⟨b, _, e⟩ := Sym2.mem_map.mp hm
    exact hx ⟨b,e⟩
  simp [incidence, count_eq_zero_of_notMem (no u), count_eq_zero_of_notMem (no v)]

theorem pairSwitch_eq {u v w z : V} (hw : Outside u v w) (hz : Outside u v z) :
    edgeSwap u v {w,z} = pairSwitch u v w z := by
  funext e
  induction e using Sym2.ind with
  | h a b =>
    simp only [edgeSwap, Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      pairSwitch, Sym2.lift_mk, Sym2.map_mk]
    split <;> split <;> first | rfl | grind

theorem route_avoids_poles {u v a b : V} (xs : List V) (ha : Outside u v a)
    (hb : Outside u v b) (hx : ∀ t ∈ xs, Outside u v t) :
    (∀ x, incidence u v x (route a xs b) = 0) ∧
      ∀ S : Set V, (route a xs b).map (edgeSwap u v S) = route a xs b := by
  have one (i j : V) (hi : Outside u v i) (hj : Outside u v j) (x : V) :
      incidence u v x {s(i,j)} = 0 := by
    simp [incidence, Outside, count_singleton]
    unfold Outside at hi hj
    grind
  induction xs generalizing a with
  | nil =>
    exact ⟨one _ _ ha hb, fun S => by simp [route, (edgeSwap_rule u v S).fixed a b (Or.inl ⟨ha,hb⟩)]⟩
  | cons c cs ih =>
    have hc := hx c (by simp)
    obtain ⟨h₁, h₂⟩ := ih hc (fun t ht => hx t (List.mem_cons_of_mem _ ht))
    refine ⟨fun x => ?_, fun S => ?_⟩
    · rw [route, ← singleton_add, incidence_add, one _ _ ha hc, h₁, zero_add]
    · rw [route, map_cons, (edgeSwap_rule u v S).fixed _ _ (Or.inl ⟨ha,hc⟩), h₂]

theorem embedded_switch [Fintype W] (f : V ↪ W) (u v w : V) (hne : u ≠ v)
    (E : Multiset (Sym2 V)) (hw : incidence u v w E = 1) (D : Multiset (Sym2 W))
    (clear : ∀ t, incidence (f u) (f v) t D = 0)
    (fixed : ∀ S, D.map (edgeSwap (f u) (f v) S) = D)
    (P : Family W) (full : covered P + (E.map (Sym2.map f) + D) ∈ offMatch W) :
    ∃ z, z ≠ w ∧ incidence u v z E = 1 ∧ ∃ P' : Family W,
      P'.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered P' + ((E.map (pairSwitch u v w z)).map (Sym2.map f) + D) ∈ offMatch W := by
  have h (t : V) : incidence (f u) (f v) (f t) (E.map (Sym2.map f) + D) = incidence u v t E := by
    rw [incidence_add, clear, incidence_embed, Nat.add_zero]
  obtain ⟨x, hne', hx, P', hl, hf⟩ := switch_leave (fun e => hne (f.injective e)) P _ full (f w)
    ((h w).trans hw)
  have inside : x ∈ Set.range f := by
    by_contra off
    rw [incidence_add, clear, no_incidence_off_image f u v x off E] at hx
    omega
  obtain ⟨z, rfl⟩ := inside
  have hz := (h z).symm.trans hx
  have out (t : V) (ht : incidence u v t E = 1) : Outside (f u) (f v) (f t) := by
    have base : Outside u v t := by
      by_contra bad
      simp [incidence, bad] at ht
    exact ⟨fun e => base.1 (f.injective e), fun e => base.2 (f.injective e)⟩
  refine ⟨z, fun e => hne' (congrArg f e), hz, P', hl, ?_⟩
  rwa [Multiset.map_add, fixed, pairSwitch_eq (out w hw) (out z hz), pairSwitch_embed] at hf

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph

def fourPins : Multiset (Sym2 (Fin 6)) := {s(0,2)}+{s(0,3)}+{s(1,4)}+{s(1,5)}

def rootOf {V : Type*} (c : V) (L : List V) : Multiset (Sym2 V) :=
  match L with
  | [] => 0
  | a :: A => route a A c

theorem arm_eq {V : Type*} (x c : V) (L : List V) :
    route x L c = {s(x,L.headD c)} + rootOf c L := by
  cases L <;> simp [rootOf,route]

theorem roots_fixed {V : Type*} [DecidableEq V] (u v c : V) (L : List V)
    (h : Outside u v c) (privateL : ∀ y ∈ L, Outside u v y) :
    (∀ y, incidence u v y (rootOf c L) = 0) ∧
    ∀ S, (rootOf c L).map (edgeSwap u v S) = rootOf c L := by
  cases L with
  | nil => simp [rootOf,incidence]
  | cons y ys =>
    exact route_avoids_poles ys (privateL y (by simp)) h
      (fun z hz => privateL _ (by simp [hz]))

theorem switch_rooted_arms {V : Type*} [DecidableEq V] [Fintype V]
    (f : Fin 6 ↪ V) (ci ck cj ch : V) (I K J H : List V)
    (centers : ∀ z ∈ [ci,ck,cj,ch], Outside (f 0) (f 1) z)
    (priv : ∀ y ∈ I++K++J++H, Outside (f 0) (f 1) y)
    (pins : I.headD ci = f 2 ∧ K.headD ck = f 3 ∧ J.headD cj = f 4 ∧ H.headD ch = f 5)
    (tail : Multiset (Sym2 V)) (clear : ∀ y, incidence (f 0) (f 1) y tail = 0)
    (fixed : ∀ S, tail.map (edgeSwap (f 0) (f 1) S) = tail)
    (P : Family V)
    (full : covered P + (route (f 0) I ci + route (f 0) K ck + route (f 1) J cj +
      route (f 1) H ch + tail) ∈ offMatch V) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
    ((covered Q + (route (f 1) I ci + route (f 1) K ck + route (f 1) J cj + route (f 1) H ch + tail) ∈ offMatch V) ∨
     (covered Q + (route (f 0) I ci + route (f 1) K ck + route (f 0) J cj + route (f 1) H ch + tail) ∈ offMatch V) ∨
     (covered Q + (route (f 0) I ci + route (f 1) K ck + route (f 1) J cj + route (f 0) H ch + tail) ∈ offMatch V)) := by
  classical
  let u := f 0
  let v := f 1
  let core := fourPins.map (Sym2.map f)
  let D := rootOf ci I + rootOf ck K + rootOf cj J + rootOf ch H + tail
  change ∀ y, incidence u v y tail = 0 at clear
  change ∀ S, tail.map (edgeSwap u v S) = tail at fixed
  obtain ⟨i,fi⟩ := roots_fixed u v ci I (centers _ (by simp)) (fun y h => priv y (by simp [h]))
  obtain ⟨k,fk⟩ := roots_fixed u v ck K (centers _ (by simp)) (fun y h => priv y (by simp [h]))
  obtain ⟨j,fj⟩ := roots_fixed u v cj J (centers _ (by simp)) (fun y h => priv y (by simp [h]))
  obtain ⟨h,fh⟩ := roots_fixed u v ch H (centers _ (by simp)) (fun y h => priv y (by simp [h]))
  obtain ⟨pi,pk,pj,ph⟩ := pins
  have old : covered P + (core + D) ∈ offMatch V := by
    convert full using 1; rw [arm_eq,arm_eq (f 0) ck K,arm_eq (f 1) cj J,arm_eq (f 1) ch H,pi,pk,pj,ph]
    simp only [core,fourPins,Multiset.map_add,Multiset.map_singleton,Sym2.map_mk,D]
    ac_rfl
  obtain ⟨z,ne,hit,Q,len,sw⟩ := embedded_switch f 0 1 3 (by decide) fourPins (by decide)
    D (fun y => by change incidence u v y D = 0; simp [D,incidence_add,i,k,j,h,clear]) (fun S => by change D.map (edgeSwap u v S) = D; simp [D,Multiset.map_add,fi,fk,fj,fh,fixed]) P old
  have options : z=2 ∨ z=4 ∨ z=5 := by
    have check : ∀ w : Fin 6, w ≠ 3 → incidence 0 1 w fourPins = 1 → w=2 ∨ w=4 ∨ w=5 := by decide
    exact check z ne hit
  have build (a b d e : Fin 6) (eq : fourPins.map (pairSwitch 0 1 3 z) =
      {s(a,2)}+{s(b,3)}+{s(d,4)}+{s(e,5)}) :
      covered Q + (route (f a) I ci + route (f b) K ck + route (f d) J cj + route (f e) H ch + tail) ∈ offMatch V := by
    rw [eq] at sw
    convert sw using 1; rw [arm_eq,arm_eq (f b) ck K,arm_eq (f d) cj J,arm_eq (f e) ch H,pi,pk,pj,ph]
    simp only [D,Multiset.map_add,Multiset.map_singleton,Sym2.map_mk]
    ac_rfl
  refine ⟨Q,len,?_⟩
  rcases options with rfl|rfl|rfl
  · exact Or.inl (build 1 1 1 1 (by decide))
  · exact Or.inr (Or.inl (build 0 1 0 1 (by decide)))
  · exact Or.inr (Or.inr (build 0 1 1 0 (by decide)))

theorem switch_four_arms {V : Type*} [DecidableEq V] [Fintype V]
    (f : Fin 6 ↪ V) (c : V) (I K J H : List V)
    (center : Outside (f 0) (f 1) c)
    (priv : ∀ y ∈ I++K++J++H, Outside (f 0) (f 1) y)
    (pins : I.headD c = f 2 ∧ K.headD c = f 3 ∧ J.headD c = f 4 ∧ H.headD c = f 5)
    (P : Family V)
    (full : covered P + (route (f 0) I c + route (f 0) K c + route (f 1) J c +
      route (f 1) H c) ∈ offMatch V) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
    ((covered Q + (route (f 1) I c + route (f 1) K c + route (f 1) J c + route (f 1) H c) ∈ offMatch V) ∨
     (covered Q + (route (f 0) I c + route (f 1) K c + route (f 0) J c + route (f 1) H c) ∈ offMatch V) ∨
     (covered Q + (route (f 0) I c + route (f 1) K c + route (f 1) J c + route (f 0) H c) ∈ offMatch V)) := by
  have roots : ∀ z ∈ [c,c,c,c], Outside (f 0) (f 1) z := by simpa using center
  simpa using switch_rooted_arms f c c c c I K J H roots priv pins 0
    (by simp [incidence]) (by simp) P (by simpa using full)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def JunctionShape {n : ℕ} (loop : Bool) (r : Multiset ℕ) (p q e f : ℕ) : Prop :=
  ∃ (P : Family (Fin n)) (u v : Fin n) (X Y E F : List (Fin n)), lengths P = r ∧
    (({u} + {v} + X + Y + E + F : Multiset (Fin n))).Nodup ∧
    X.length+1=p ∧ Y.length+1=q ∧ E.length+1=e ∧ F.length+1=f ∧
    covered P + (route u X (if loop then u else v) + route (if loop then v else u) Y v +
      (route u E v + route u F v)) ∈ offMatch (Fin n)

theorem read_two_routes {n} (u v : Fin n) (W E : List (Fin n))
    (nd : ({u}+{v}+W+E : Multiset (Fin n)).Nodup) (sz : 3 ≤ W.length+E.length+2) :
    ∃ C : KCycle n, C.length = W.length+E.length+2 ∧
      (C.edges : Multiset _) = route u W v + route u E v := by
  have good : (u :: (W ++ v :: E.reverse)).Nodup := by
    change ((u :: (W ++ v :: E.reverse) : List (Fin n)) : Multiset (Fin n)).Nodup
    convert nd using 1
    simp only [←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_reverse,←singleton_add]; ac_rfl
  obtain ⟨C,len,eq⟩ := realize_polygon u (W ++ v :: E.reverse) good (by simp; omega)
  exact ⟨C,by simp at len; omega,by rw [eq,route_split,route_reverse]⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def cutWord {V} (I : List V) (x : V) (K : List V) := I.reverse ++ x :: K

theorem cut_route {V} (u v x : V) (I K : List V) :
    route u (cutWord I x K) v = route x I u + route x K v := by
  rw [cutWord,route_split,route_reverse]

theorem cut_at {V} (W : List V) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (sz : W.length+1=a+b) :
    ∃ I x K, W = cutWord I x K ∧ I.length+1=a ∧ K.length+1=b := by
  have h : a-1 < W.length := by omega
  refine ⟨(W.take (a-1)).reverse,W[a-1],W.drop (a-1+1),?_,?_,?_⟩
  · simp only [cutWord,List.reverse_reverse]
    rw [←List.drop_eq_getElem_cons h]
    exact (List.take_append_drop ..).symm
  · simp; omega
  · simp; omega

theorem coe_cut {V} (I K : List V) (x : V) :
    (cutWord I x K : Multiset V) = I + {x} + K := by
  simp only [cutWord,←Multiset.coe_add,Multiset.coe_reverse,←Multiset.cons_coe,←singleton_add]; ac_rfl

theorem headD_member {V} (c : V) (W : List V) :
    W.headD c ∈ W ∨ W.headD c = c ∧ W.length = 0 := by
  cases W <;> simp

theorem distinct_heads {V} (u v : V) (X Y : List V)
    (apart : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y) (noX : v ∉ X) (noY : u ∉ Y)
    (ok : u ≠ v ∨ X.length ≠ 0 ∨ Y.length ≠ 0) : X.headD u ≠ Y.headD v := by
  have h := headD_member u X; have k := headD_member v Y; grind

theorem outside_head {V} (x u : V) (X : List V) (ne : x ≠ u) (no : x ∉ X) :
    x ≠ X.headD u := by have h := headD_member u X; grind

theorem cut_pins {V} (loop : Bool) (u v x y : V) (I K J H : List V)
    (names : (u :: v :: x :: y :: (I++K++J++H)).Nodup)
    (ok : loop = true ∨ ((I.length≠0 ∨ J.length≠0) ∧ (K.length≠0 ∨ H.length≠0)))
    (loops : loop = false ∨ ((I.length≠0 ∨ K.length≠0) ∧ (J.length≠0 ∨ H.length≠0))) :
    [x,y,I.headD u,K.headD (if loop then u else v),J.headD (if loop then v else u),H.headD v].Nodup := by
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons,not_or] at names
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,not_or,and_true]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  all_goals cases loop <;> simp only [Bool.false_eq_true,if_false,if_true] at *
  all_goals first | (apply outside_head <;> grind) | (apply distinct_heads <;> grind) | grind

set_option maxHeartbeats 1200000 in

theorem cut_junction_shape {n m t a b c d e f : ℕ} (loop : Bool) (r : Multiset ℕ)
    (pa : 0<a) (pb : 0<b) (pc : 0<c) (pd : 0<d)
    (pinOK : loop = true ∨ ((a≠1 ∨ c≠1) ∧ (b≠1 ∨ d≠1)))
    (loopOK : loop = false ∨ (3 ≤ a+b ∧ 3 ≤ c+d))
    (small : e+a+d=t) (large : f+b+c=m) (lt' : 6 ≤ t) (tm : t ≤ m)
    (h : JunctionShape (n := n) loop r (a+b) (c+d) e f) :
    Realizes n (t ::ₘ m ::ₘ r) ∨ JunctionShape (n := n) (!loop) r (a+c) (b+d) e f := by
  classical
  obtain ⟨P,u,v,X,Y,E,F,len,nd,lX,lY,lE,lF,full⟩ := h
  obtain ⟨I,x,K,rfl,li,lk⟩ := cut_at X a b pa pb lX
  obtain ⟨J,y,H,rfl,lj,lh⟩ := cut_at Y c d pc pd lY
  let k := if loop then u else v
  let j := if loop then v else u
  let Verts : Multiset (Fin n) := {u}+{v}+(I+{x}+K)+(J+{y}+H)+E+F
  have unique : Verts.Nodup := by simpa only [Verts,coe_cut] using nd
  have sublist (W R : Multiset (Fin n)) (eq : W+R=Verts) : W.Nodup :=
    Multiset.nodup_of_le (eq ▸ Multiset.le_add_right W R) unique
  have names : (u :: v :: x :: y :: (I++K++J++H++E++F)).Nodup := by
    change (((u :: v :: x :: y :: (I++K++J++H++E++F)) : List (Fin n)) : Multiset (Fin n)).Nodup
    convert unique using 1
    simp only [Verts,←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons,not_or] at names
  have pins : [x,y,I.headD u,K.headD k,J.headD j,H.headD v].Nodup := by
    apply cut_pins loop u v x y I K J H
    · apply List.nodup_cons.mpr
      have h : (u :: v :: x :: y :: (I++K++J++H)).Nodup := by
        change (((u :: v :: x :: y :: (I++K++J++H)) : List (Fin n)) : Multiset (Fin n)).Nodup
        apply sublist _ (E+F)
        simp only [Verts,←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
      exact List.nodup_cons.mp h
    · rcases pinOK with l|h
      · exact .inl l
      · exact .inr (by omega)
    · rcases loopOK with l|h
      · exact .inl l
      · exact .inr (by omega)
  let g : Fin 6 ↪ Fin n := ⟨[x,y,I.headD u,K.headD k,J.headD j,H.headD v].get,pins.injective_get⟩
  have uvRoots : ∀ z ∈ [u,k,j,v], Outside x y z := by
    cases loop <;> simp [k,j,Outside] <;> grind
  have outs : ∀ z ∈ I++K++J++H++E++F, Outside x y z := by
    simp only [List.mem_append,Outside]; grind
  have ol (w) (hw : w = u ∨ w = v) : Outside x y w := by rcases hw with rfl|rfl <;> grind [Outside]
  obtain ⟨ce,fe⟩ := route_avoids_poles E (ol _ (.inl rfl)) (ol _ (.inr rfl)) (fun z h => outs z (by simp [h]))
  obtain ⟨cf,ff⟩ := route_avoids_poles F (ol _ (.inl rfl)) (ol _ (.inr rfl)) (fun z h => outs z (by simp [h]))
  obtain ⟨Q,lQ,out⟩ := switch_rooted_arms g u k j v I K J H uvRoots
    (fun z h => outs z (by simp only [List.mem_append] at h ⊢; tauto)) ⟨rfl,rfl,rfl,rfl⟩
    (route u E v + route u F v) (fun w => by change incidence x y w _ = 0; simp [incidence_add,ce,cf])
    (fun S => by change Multiset.map (edgeSwap x y S) _ = _; simp [map_add,fe,ff]) P (by
      rw [cut_route,cut_route] at full; convert full using 1; dsimp [k,j,g]; ac_rfl)
  have lQr : lengths Q = r := lQ.trans len
  have finish (w z : Fin n) (hw : w=x ∨ w=y) (hz : z=x ∨ z=y)
      (pack : covered Q + (route w I u + route z K k + route z J j + route w H v +
        (route u E v + route u F v)) ∈ offMatch (Fin n)) : Realizes n (t ::ₘ m ::ₘ r) := by
    have ndW : ({u}+{v}+cutWord I w H+E : Multiset (Fin n)).Nodup := by
      rcases hw with rfl|rfl
      · apply sublist _ ({y}+K+J+F); simp only [coe_cut,Verts]; ac_rfl
      · apply sublist _ ({x}+K+J+F); simp only [coe_cut,Verts]; ac_rfl
    have ndZ : ({k}+{j}+cutWord K z J+F : Multiset (Fin n)).Nodup := by
      cases loop <;> rcases hz with rfl|rfl
      all_goals first
        | (apply sublist _ ({y}+I+H+E); simp only [coe_cut,Verts,k,j,if_false,if_true,Bool.false_eq_true]; ac_rfl)
        | (apply sublist _ ({x}+I+H+E); simp only [coe_cut,Verts,k,j,if_false,if_true,Bool.false_eq_true]; ac_rfl)
    have wlen : (cutWord I w H).length+E.length+2=t := by simp [cutWord]; omega
    have zlen : (cutWord K z J).length+F.length+2=m := by simp [cutWord]; omega
    obtain ⟨A,la,ea⟩ := read_two_routes u v _ E ndW (by omega)
    let rem := if loop then F else F.reverse
    have ndR : ({k}+{j}+cutWord K z J+rem : Multiset (Fin n)).Nodup := by
      cases loop <;> simpa [rem] using ndZ
    have rl : rem.length=F.length := by cases loop <;> simp [rem]
    have rt : route k rem j = route u F v := by cases loop <;> simp [k,j,rem,route_reverse]
    obtain ⟨B,lb,eb⟩ := read_two_routes k j _ rem ndR (by omega)
    refine ⟨A ::ₘ B ::ₘ Q,(decomposes_iff_covered _).mpr ?_,?_⟩
    · convert pack using 1; simp only [covered,cons_bind,ea,eb,rt,cut_route]; ac_rfl
    · simp only [lengths,map_cons] at lQr ⊢; rw [la,wlen,lb,rl,zlen,lQr]
  rcases out with h|h|h
  · exact .inl (finish y y (.inr rfl) (.inr rfl) h)
  · right
    refine ⟨Q,u,v,cutWord I x J,cutWord K y H,E,F,lQr,?_,?_,?_,lE,lF,?_⟩
    · convert unique using 1; simp only [coe_cut,Verts]; ac_rfl
    · simp [cutWord]; omega
    · simp [cutWord]; omega
    · rw [cut_route,cut_route]
      cases loop <;> convert h using 1 <;> dsimp [k,j,g] <;> ac_rfl
  · exact .inl (finish x y (.inl rfl) (.inr rfl) h)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [Fintype V] [DecidableEq V]

def leaveEnds (E : Multiset (Sym2 V)) : Multiset V := E.bind Sym2.toMultiset

omit [Fintype V] [DecidableEq V] in
theorem ends_cons (a b : V) (E : Multiset (Sym2 V)) :
    leaveEnds (s(a,b) ::ₘ E) = a ::ₘ b ::ₘ leaveEnds E := by
  rw [leaveEnds, cons_bind]
  change ({a,b} : Multiset V) + E.bind Sym2.toMultiset = _
  simp [leaveEnds]

omit [Fintype V] [DecidableEq V] in
theorem ends_card (E : Multiset (Sym2 V)) : (leaveEnds E).card = 2 * E.card := by
  induction E using Multiset.induction_on with
  | empty => simp [leaveEnds]
  | cons e E ih =>
    induction e using Sym2.ind with
    | h a b => rw [ends_cons]; simp; omega

omit [Fintype V] in
theorem end_count (E : Multiset (Sym2 V)) (v : V) :
    0 < (leaveEnds E).count v ↔ ∃ w, s(v,w) ∈ E := by
  rw [count_pos, leaveEnds, mem_bind]
  constructor
  · rintro ⟨e,he,hv⟩
    obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toMultiset.mp hv)
    exact ⟨w,he⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,hw,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩

theorem spread_to_isolate_map (P : Family V) (E : Multiset (Sym2 V))
    (full : covered P + E ∈ offMatch V) (u v : V)
    (hu : 0 < (leaveEnds E).count u) (hv : (leaveEnds E).count v = 0) :
    ∃ Q F, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = E.card ∧
      u ::ₘ u ::ₘ leaveEnds F = v ::ₘ v ::ₘ leaveEnds E ∧
      ∃ S : Set V, F = E.map (edgeSwap u v S) := by
  classical
  have ne : u ≠ v := by rintro rfl; omega
  have sub : E ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le full)
  have nd : E.Nodup := nodup_iff_count_le_one.mpr (fun e =>
    (le_iff_count.mp sub e).trans (nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e))
  have no (t : V) : s(v,t) ∉ E := fun h => by
    have := (end_count E v).2 ⟨t,h⟩
    omega
  have ext (w : V) (hw : s(u,w) ∈ E) : Outside u v w := by
    constructor
    · rintro rfl
      have hl := mem_of_le sub hw
      exact ((mem_edgeFinset.mp hl) : _ ≠ _) rfl
    · rintro rfl
      exact no u (Sym2.eq_swap ▸ hw)
  obtain ⟨w,hw⟩ := (end_count E u).mp hu
  have hits (t : V) (h : s(u,t) ∈ E) : incidence u v t E = 1 := by
    simp [incidence, ext t h, count_eq_zero.mpr (no t), nodup_iff_count_eq_one.mp nd _ h]
  obtain ⟨z,zw,hz,Q,lQ,eqQ⟩ := switch_leave ne P E full w (hits w hw)
  have uz : s(u,z) ∈ E := by
    by_contra h
    simp [incidence, count_eq_zero.mpr h, count_eq_zero.mpr (no z)] at hz
  obtain ⟨D,hD⟩ := exists_cons_of_mem hw
  have diff : s(u,z) ≠ s(u,w) := by simp [zw, (ext w hw).1.symm]
  obtain ⟨R,hR⟩ := exists_cons_of_mem ((mem_cons.mp (hD ▸ uz)).resolve_left diff)
  rw [hR] at hD
  let f := edgeSwap u v ({w,z} : Set V)
  have fixed : R.map f = R := by
    convert Multiset.map_congr (f := f) (g := id) (s := R) rfl ?_ using 1
    · simp
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : s(a,b) ∈ E := hD ▸ (by simp [he])
      have nonv (a b : V) (h : s(a,b) ∈ E) : a ≠ v := by
        rintro rfl
        exact no b h
      have keep (x : V) (hx : s(u,x) ∈ R) : f s(u,x) = s(u,x) := by
        apply (edgeSwap_rule ..).keep _ _ (Or.inl rfl) (ext x (hD ▸ (by simp [hx])))
        have nd' := hD ▸ nd
        simp only [nodup_cons] at nd'
        rintro (rfl|rfl) <;> simp_all
      by_cases aU : a = u
      · subst a; exact keep b he
      by_cases bU : b = u
      · subst b
        rw [Sym2.eq_swap] at he ⊢
        exact keep a he
      exact (edgeSwap_rule ..).fixed _ _ (.inl ⟨⟨aU,nonv a b hab⟩,
        bU,nonv b a (Sym2.eq_swap ▸ hab)⟩)
  have move (x : V) (h : s(u,x) ∈ E) (sel : x ∈ ({w,z} : Set V)) :
      f s(u,x) = s(v,x) := by
    simpa [f] using (edgeSwap_rule u v ({w,z} : Set V)).flip u x (Or.inl rfl) (ext x h) sel
  refine ⟨Q,E.map f,lQ,eqQ,by simp,?_,⟨_,rfl⟩⟩
  rw [hD,map_cons,map_cons,move w hw (by simp),move z uz (by simp),fixed]
  simp only [ends_cons]
  simp only [← singleton_add]
  ac_rfl

omit [Fintype V] in

theorem spread_degree_bound (F : Multiset (Sym2 V))
    (size : F.card ≤ (leaveEnds F).toFinset.card + 1)
    (ev : ∀ x, (leaveEnds F).count x % 2 = 0) :
    (∀ x, (leaveEnds F).count x ≤ 4) ∧
    ∀ x y, 2 < (leaveEnds F).count x → 2 < (leaveEnds F).count y → x = y := by
  classical
  let S := (leaveEnds F).toFinset
  let d := fun x => (leaveEnds F).count x
  have low (x) (hx : x ∈ S) : 2 ≤ d x := by
    have hp := count_pos.mpr (mem_toFinset.mp hx)
    have := ev x
    dsimp [d]; omega
  have bound (T : Finset V) (sub : T ⊆ S) :
      (∑ x ∈ T, d x) + 2 * (S.card - T.card) ≤ 2 * F.card := by
    have h := Finset.sum_le_sum (s := S \ T)
      (fun x hx => low x (Finset.mem_sdiff.mp hx).1)
    have sum := Finset.sum_sdiff sub (f := d)
    have total : ∑ x ∈ S, d x = 2 * F.card := (toFinset_sum_count_eq _).trans (ends_card F)
    rw [total] at sum
    simp [Finset.card_sdiff_of_subset sub] at h
    omega
  change F.card ≤ S.card + 1 at size
  constructor
  · intro x
    by_cases hx : x ∈ S
    · have h := bound {x} (by simpa using hx)
      simp [d] at h; omega
    · have h : (leaveEnds F).count x = 0 := count_eq_zero.mpr (by simpa [S] using hx)
      omega
  · intro x y hx hy
    by_contra ne
    have mx : x ∈ S := mem_toFinset.mpr (count_pos.mp (by omega))
    have my : y ∈ S := mem_toFinset.mpr (count_pos.mp (by omega))
    have sub : ({x,y} : Finset V) ⊆ S := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro mx my
    have h := bound {x,y} sub
    simp [ne,d] at h
    have := ev x
    have := ev y
    omega

omit [Fintype V] [DecidableEq V] in
theorem route_ends (x y : V) (L : List V) :
    leaveEnds (route x L y) = x ::ₘ y ::ₘ ((L : Multiset V) + L) := by
  induction L generalizing x with
  | nil => simp [route,leaveEnds]; rfl
  | cons z L ih =>
    rw [route,ends_cons,ih]
    simp only [←Multiset.cons_coe,←singleton_add]; ac_rfl

omit [Fintype V] in
theorem cycle_degrees (C : Cycle (completeGraph V)) :
    (C.edges : Multiset (Sym2 V)).card = C.length ∧
    ∀ x, (leaveEnds C.edges).count x = if x ∈ C.walk.support then 2 else 0 := by
  classical
  obtain ⟨L,nd,_,len,e,hits⟩ := read_polygon C C.base C.walk.start_mem_support
  have ends : leaveEnds C.edges = ((C.base :: L : List V) : Multiset V) +
      ((C.base :: L : List V) : Multiset V) := by
    rw [e,route_ends]
    simp only [←Multiset.cons_coe,←singleton_add]; ac_rfl
  constructor
  · change C.walk.edges.length = C.walk.length
    exact C.walk.length_edges
  · intro x
    rw [ends,count_add]
    simp only [←hits x]
    by_cases hx : x ∈ C.base :: L
    · have h := nodup_iff_count_eq_one.mp (show (((C.base :: L : List V) : Multiset V)).Nodup from nd) x hx
      simp [hx,h]
    · simp [hx]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem edges_avoid_poles (u v : V) (D : Multiset (Sym2 V)) (hu : u ∉ leaveEnds D) (hv : v ∉ leaveEnds D) :
    (∀ w, incidence u v w D=0) ∧ ∀ S, D.map (edgeSwap u v S) = D := by
  have touches {x y : V} (h : s(x,y) ∈ D) : x ∈ leaveEnds D :=
    mem_bind.mpr ⟨_,h,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
  have clear (w : V) : s(u,w) ∉ D ∧ s(v,w) ∉ D := ⟨fun h => hu (touches h),fun h => hv (touches h)⟩
  refine ⟨fun w => by simp [incidence,(clear w).1,(clear w).2],?_⟩
  intro S
  convert Multiset.map_congr (f := edgeSwap u v S) (g := id) (s := D) rfl ?_ using 1
  · simp
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    have ha := touches he
    have hb := touches (Sym2.eq_swap ▸ he)
    exact (edgeSwap_rule ..).fixed a b (.inl ⟨⟨fun e => hu (e ▸ ha),fun e => hv (e ▸ ha)⟩,
      ⟨fun e => hu (e ▸ hb),fun e => hv (e ▸ hb)⟩⟩)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

theorem switch_cut_loops {V : Type*} [DecidableEq V] [Fintype V]
    (P : Family V) (u v : V) (X Y : List V) (tail : Multiset (Sym2 V))
    (nd : (u::v::(X++Y)).Nodup) (avoid : ∀ z ∈ X++Y, z ∉ leaveEnds tail)
    (pack : covered P+(route u X u+route v Y v+tail) ∈ offMatch V)
    (a b c d : ℕ) (pos : 0<a ∧ 0<b ∧ 0<c ∧ 0<d) (p3 : 3≤a+b) (q3 : 3≤c+d)
    (p : X.length+1=a+b) (q : Y.length+1=c+d) :
    ∃ (Q : Family V) (I K J H : List V) (x y : V), Q.map SimpleGraph.Cycle.length=P.map SimpleGraph.Cycle.length ∧
      X=cutWord I x K ∧ Y=cutWord J y H ∧ I.length+1=a ∧ K.length+1=b ∧ J.length+1=c ∧ H.length+1=d ∧
      ((covered Q+(route y I u+route y K u+route y J v+route y H v+tail) ∈ offMatch V) ∨
       (covered Q+(route x I u+route y K u+route x J v+route y H v+tail) ∈ offMatch V) ∨
       (covered Q+(route x I u+route y K u+route y J v+route x H v+tail) ∈ offMatch V)) := by
  classical
  obtain ⟨I,x,K,rfl,il,kl⟩ := cut_at X a b pos.1 pos.2.1 p
  obtain ⟨J,y,H,rfl,jl,hl⟩ := cut_at Y c d pos.2.2.1 pos.2.2.2 q
  have order : (u::v::x::y::(I++K++J++H)).Nodup := by
    change (((u::v::x::y::(I++K++J++H)):List V) : Multiset V).Nodup
    convert (show (((u::v::(cutWord I x K ++ cutWord J y H)):List V):Multiset V).Nodup from nd) using 1
    simp only [←Multiset.cons_coe,←Multiset.coe_add,coe_cut,←singleton_add]; ac_rfl
  have pins := cut_pins true u v x y I K J H order (.inl rfl) (.inr (by omega))
  let g : Fin 6 ↪ V := ⟨[x,y,I.headD u,K.headD u,J.headD v,H.headD v].get,pins.injective_get⟩
  obtain ⟨clear,fixed⟩ := edges_avoid_poles x y tail (avoid x (by simp [cutWord])) (avoid y (by simp [cutWord]))
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at order
  obtain ⟨Q,len,out⟩ := switch_rooted_arms g u u v v I K J H
    (show ∀ z ∈ [u,u,v,v], Outside x y z by simp [Outside]; grind)
    (show ∀ z ∈ I++K++J++H, Outside x y z by simp only [List.mem_append,Outside]; grind)
    ⟨rfl,rfl,rfl,rfl⟩ tail clear fixed P (by rw [cut_route,cut_route] at pack; convert pack using 1; dsimp [g]; ac_rfl)
  exact ⟨Q,I,K,J,H,x,y,len,rfl,rfl,il,kl,jl,hl,out⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

def joinedWord {V} (I : List V) (x : V) (J : List V) (v : V) (H : List V) (y : V) (K : List V) :=
  I.reverse ++ x :: (J ++ v :: (H.reverse ++ y :: K))

theorem joined_route {V} (u v x y : V) (I K J H : List V) :
    route u (joinedWord I x J v H y K) u =
      route x I u + route x J v + route y H v + route y K u := by
  rw [joinedWord,route_split,route_split,route_split,route_reverse,route_reverse]; ac_rfl

theorem joined_vertices {V} (I : List V) (x : V) (J : List V) (v : V) (H : List V) (y : V) (K : List V) :
    (joinedWord I x J v H y K : Multiset V) = (I : Multiset V)+{x}+J+{v}+H+{y}+K := by
  simp only [joinedWord,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl

theorem absorb_marked_loop {V} [DecidableEq V] [Fintype V] (P : Family V) (u v : V) (X Y : List V)
    (tail : Multiset (Sym2 V)) (nd : (u::v::(X++Y)).Nodup) (avoid : ∀ z ∈ X++Y, z ∉ leaveEnds tail)
    (pack : covered P+(route u X u+route v Y v+tail) ∈ offMatch V)
    (i j : ℕ) (ip : 0 < i) (jp : 0 < j) (cut : X.length+1=i+j) (xl : 2 ≤ X.length) (yl : 2 ≤ Y.length) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length=P.map SimpleGraph.Cycle.length ∧
      ((∃ W : List V, (W : Multiset V)=(X : Multiset V)+{v}+Y ∧ covered Q+(route u W u+tail) ∈ offMatch V) ∨
       (∃ (y : V) (I K W : List V), I.length+1=i ∧ K.length+1=j ∧ W.length=Y.length ∧
         ({y}+(I : Multiset V)+K+W : Multiset V) ≤ (X : Multiset V)+{v}+Y ∧
         covered Q+(route y W y+(route y I u+route y K u)+tail) ∈ offMatch V)) := by
  classical
  obtain ⟨Q,I,K,J,H,x,y,len,hX,hY,li,lk,lj,lh,out⟩ := switch_cut_loops P u v X Y tail nd avoid pack
    i j 1 Y.length ⟨ip,jp,by omega,by omega⟩ (by omega) (by omega) cut (by omega)
  rw [hX,hY]
  refine ⟨Q,len,?_⟩
  rcases out with row|row|row
  · right
    refine ⟨y,I,K,J++v::H.reverse,li,lk,by simp [cutWord],?_,?_⟩
    · apply le_of_le_of_eq (Multiset.le_add_right _ ({x} : Multiset V))
      simp only [coe_cut,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
    · convert row using 1; rw [route_split,route_reverse]; ac_rfl
  · left
    exact ⟨joinedWord I x J v H y K,by simp only [joined_vertices,coe_cut]; ac_rfl,
      by convert row using 1; rw [joined_route]; ac_rfl⟩
  · left
    exact ⟨joinedWord I x H v J y K,by simp only [joined_vertices,coe_cut]; ac_rfl,
      by convert row using 1; rw [joined_route]; ac_rfl⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V]

def leavePath (E : Multiset (Sym2 V)) := Relation.EqvGen (fun a b : V => s(a,b) ∈ E)

theorem adjacent_switch_components (u v : V) (S : Set V) (E : Multiset (Sym2 V))
    (link : s(u,v) ∈ E) (a b : V) :
    leavePath E a b ↔ leavePath (E.map (edgeSwap u v S)) a b := by
  classical
  let f := edgeSwap u v S
  have uv : f s(u,v) = s(u,v) := (edgeSwap_rule ..).fixed _ _ (.inr ⟨.inl rfl,.inr rfl⟩)
  have go (K : Multiset (Sym2 V)) (h : s(u,v) ∈ K) {i j : V} (walk : leavePath K i j) :
      leavePath (K.map f) i j := by
    have line : leavePath (K.map f) u v := .rel _ _ (mem_map.mpr ⟨_,h,uv⟩)
    have same (x : V) : leavePath (K.map f) x (Equiv.swap u v x) := by
      by_cases hx : x = u
      · subst x; simpa using line
      by_cases vx : x = v
      · subst x; rw [Equiv.swap_apply_right]; exact .symm _ _ line
      rw [Equiv.swap_apply_of_ne_of_ne hx vx]; exact .refl _
    induction walk with
    | rel x y mem =>
      have im : f s(x,y) ∈ K.map f := mem_map.mpr ⟨_,mem,rfl⟩
      change edgeSwap u v S s(x,y) ∈ K.map f at im
      rw [edgeSwap] at im
      split at im
      · rw [Sym2.map_mk] at im
        exact .trans _ _ _ (same x) (.trans _ _ _ (.rel _ _ im) (.symm _ _ (same y)))
      · exact .rel _ _ im
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  refine ⟨go E link,fun h => ?_⟩
  have back := go (E.map f) (mem_map.mpr ⟨_,link,uv⟩) h
  have inv : f ∘ f = id := funext (edgeSwap_involutive u v S)
  simpa only [Multiset.map_map,inv,Multiset.map_id] using back

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V] [Fintype V]

def leaveNeighbors (E : Multiset (Sym2 V)) (x : V) : Finset V :=
  Finset.univ.filter (fun y => s(x,y) ∈ E)

theorem leaveNeighbors_card (E : Multiset (Sym2 V)) (u : V)
    (nd : E.Nodup) (loopless : ∀ x, s(x,x) ∉ E) :
    (leaveNeighbors E u).card = (leaveEnds E).count u := by
  induction E using Multiset.induction_on with
  | empty => simp [leaveNeighbors,leaveEnds]
  | cons e E ih =>
    induction e using Sym2.ind with
    | h a b =>
      have ne : a ≠ b := by rintro rfl; exact loopless a (by simp)
      have no := (nodup_cons.mp nd).1
      have prev := ih (nodup_cons.mp nd).2 (fun x h => loopless x (by simp [h]))
      have ends : leaveEnds (s(a,b) ::ₘ E) = a ::ₘ b ::ₘ leaveEnds E := by
        rw [leaveEnds,cons_bind]
        change ({a,b} : Multiset V) + E.bind Sym2.toMultiset = _
        simp [leaveEnds]
      by_cases ha : u = a
      · subst u
        have eq : leaveNeighbors (s(a,b) ::ₘ E) a = insert b (leaveNeighbors E a) := by
          ext; simp [leaveNeighbors,ne]
        rw [eq,Finset.card_insert_of_notMem (by simpa [leaveNeighbors] using no),prev,ends]
        simp [ne]
      by_cases hb : u = b
      · subst u
        have eq : leaveNeighbors (s(a,b) ::ₘ E) b = insert a (leaveNeighbors E b) := by
          ext; simp [leaveNeighbors,ne.symm]
        have free : a ∉ leaveNeighbors E b := by simpa [leaveNeighbors,Sym2.eq_swap (a := b) (b := a)] using no
        rw [eq,Finset.card_insert_of_notMem free,prev,ends]
        simp [ne.symm]
      · have eq : leaveNeighbors (s(a,b) ::ₘ E) u = leaveNeighbors E u := by
          ext; simp [leaveNeighbors,ha,hb]
        rw [eq,prev,ends]; simp [ha,hb]

theorem transfer_incident_pair (P : Family V) (E : Multiset (Sym2 V))
    (pack : covered P + E ∈ offMatch V) (u v : V)
    (gap : (leaveEnds E).count v < (leaveEnds E).count u) :
    ∃ (Q : Family V) (R : Multiset (Sym2 V)) (w z : V), w ≠ z ∧ Outside u v w ∧ Outside u v z ∧
      E = s(u,w) ::ₘ s(u,z) ::ₘ R ∧
      Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + (s(v,w) ::ₘ s(v,z) ::ₘ R) ∈ offMatch V ∧
      E.map (edgeSwap u v ({w,z} : Set V)) = s(v,w) ::ₘ s(v,z) ::ₘ R := by
  classical
  have sub : E ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le pack)
  have nd := nodup_iff_count_le_one.mpr (fun e =>
    (le_iff_count.mp sub e).trans (nodup_iff_count_le_one.mp (completeGraph V).edgeFinset.nodup e))
  have simple (t : V) : s(t,t) ∉ E := fun h => (show t ≠ t from mem_edgeFinset.mp (mem_of_le sub h)) rfl
  have ne : u ≠ v := by rintro rfl; omega
  let U := (leaveNeighbors E u).erase v
  let W := (leaveNeighbors E v).erase u
  let O := U \ W
  let N := W \ U
  have cardU : U.card = (leaveEnds E).count u - (if s(u,v) ∈ E then 1 else 0) := by
    by_cases h : s(u,v) ∈ E
    · rw [if_pos h,Finset.card_erase_of_mem (by simpa [leaveNeighbors] using h),leaveNeighbors_card _ _ nd simple]
    · simp [U,Finset.erase_eq_of_notMem (show v ∉ leaveNeighbors E u by simpa [leaveNeighbors] using h),
        h,leaveNeighbors_card _ _ nd simple]
  have cardW : W.card = (leaveEnds E).count v - (if s(u,v) ∈ E then 1 else 0) := by
    by_cases h : s(u,v) ∈ E
    · rw [if_pos h,Finset.card_erase_of_mem (by simpa [leaveNeighbors,Sym2.eq_swap (a := v) (b := u)] using h),
        leaveNeighbors_card _ _ nd simple]
    · simp [W,Finset.erase_eq_of_notMem (show u ∉ leaveNeighbors E v by
        simpa [leaveNeighbors,Sym2.eq_swap (a := v) (b := u)] using h),h,leaveNeighbors_card _ _ nd simple]
  have gap' : N.card < O.card := by
    have h := Finset.card_sdiff_add_card_inter U W
    have h' := Finset.card_sdiff_add_card_inter W U
    rw [Finset.inter_comm] at h'
    dsimp only [N,O]
    by_cases uv : s(u,v) ∈ E
    · have vm : u ∈ leaveNeighbors E v := by simpa [leaveNeighbors,Sym2.eq_swap (a := v) (b := u)] using uv
      have pos := Finset.card_pos.mpr ⟨_,vm⟩
      rw [leaveNeighbors_card _ _ nd simple] at pos
      simp only [if_pos uv] at cardU cardW; omega
    · simp only [if_neg uv] at cardU cardW; omega
  have outside (t : V) (mem : t ∈ O) : Outside u v t ∧ s(u,t) ∈ E ∧ s(v,t) ∉ E := by
    simp [O,U,W,leaveNeighbors] at mem
    have nu : t ≠ u := by rintro rfl; exact simple _ mem.1.2
    exact ⟨⟨nu,mem.1.1⟩,mem.1.2,by tauto⟩
  have one (t : V) (mem : t ∈ O) : incidence u v t E = 1 := by
    obtain ⟨out,yes,no⟩ := outside t mem
    simp [incidence,out,nodup_iff_count_eq_one.mp nd _ yes,count_eq_zero.mpr no]
  obtain ⟨w,mw,z,nz,zw,iz,Q,len,full⟩ := switch_leave_avoiding ne P E pack O N gap'
    (by apply Finset.disjoint_left.mpr; intro x hx hy; exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
    one
  have mz : z ∈ O := by
    by_cases out : Outside u v z
    · have h := iz; rw [incidence,if_pos out] at h
      dsimp [Outside] at out
      simp [O,N,U,W,leaveNeighbors,out] at nz ⊢
      by_cases a : s(u,z) ∈ E <;> by_cases b : s(v,z) ∈ E <;>
        simp_all
    · simp [incidence,out] at iz
  obtain ⟨ow,uw,vw⟩ := outside w mw
  obtain ⟨oz,uz,vz⟩ := outside z mz
  obtain ⟨D,hD⟩ := exists_cons_of_mem uw
  have diff : s(u,z) ≠ s(u,w) := by simp [zw,ow.1.symm]
  obtain ⟨R,hR⟩ := exists_cons_of_mem ((mem_cons.mp (hD ▸ uz)).resolve_left diff)
  rw [hR] at hD
  let g := edgeSwap u v ({w,z} : Set V)
  have fixed : R.map g = R := by
    convert Multiset.map_congr (f := g) (g := id) (s := R) rfl ?_ using 1
    · simp
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      have memE : s(a,b) ∈ E := hD ▸ (by simp [he])
      have nd' := hD ▸ nd
      simp only [nodup_cons,mem_cons,not_or] at nd'
      have no (x y : V) (h : s(x,y) ∈ R) (pole : x = u ∨ x = v) : y ≠ w ∧ y ≠ z := by
        have hE : s(x,y) ∈ E := hD ▸ (by simp [h])
        rcases pole with rfl|rfl
        · constructor <;> rintro rfl <;> tauto
        · constructor <;> rintro rfl <;> tauto
      by_cases ap : a = u ∨ a = v
      · by_cases bp : b = u ∨ b = v
        · exact (edgeSwap_rule ..).fixed _ _ (.inr ⟨ap,bp⟩)
        · exact (edgeSwap_rule ..).keep _ _ ap (by simpa [Outside,not_or] using bp)
            (by simpa using no a b he ap)
      · by_cases bp : b = u ∨ b = v
        · rw [Sym2.eq_swap] at he ⊢
          exact (edgeSwap_rule ..).keep _ _ bp (by simpa [Outside,not_or] using ap)
            (by simpa using no b a he bp)
        · exact (edgeSwap_rule ..).fixed _ _ (.inl ⟨by simpa [Outside,not_or] using ap,by simpa [Outside,not_or] using bp⟩)
  have gw : g s(u,w) = s(v,w) := by simpa [g] using (edgeSwap_rule u v ({w,z} : Set V)).flip u w (.inl rfl) ow (by simp)
  have gz : g s(u,z) = s(v,z) := by simpa [g] using (edgeSwap_rule u v ({w,z} : Set V)).flip u z (.inl rfl) oz (by simp)
  have mapped : E.map g = s(v,w) ::ₘ s(v,z) ::ₘ R := by rw [hD,map_cons,map_cons,gw,gz,fixed]
  exact ⟨Q,R,w,z,zw.symm,ow,oz,hD,len,mapped ▸ full,mapped⟩

theorem spread_to_neighbor (P : Family V) (E : Multiset (Sym2 V))
    (pack : covered P + E ∈ offMatch V) (u v : V) (uv : s(u,v) ∈ E)
    (gap : (leaveEnds E).count v < (leaveEnds E).count u) :
    ∃ Q F, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = E.card ∧
      u ::ₘ u ::ₘ leaveEnds F = v ::ₘ v ::ₘ leaveEnds E ∧
      ∀ x y, leavePath E x y ↔ leavePath F x y := by
  obtain ⟨Q,R,w,z,_,_,_,eq,len,full,mapped⟩ := transfer_incident_pair P E pack u v gap
  refine ⟨Q,_,len,full,by rw [←mapped,card_map],?_,?_⟩
  · rw [eq]
    simp only [leaveEnds,cons_bind]
    change u ::ₘ u ::ₘ (({v,w} : Multiset V) + ({v,z} + _)) = v ::ₘ v ::ₘ (({u,w} : Multiset V) + ({u,z} + _))
    have pair (a b : V) : ({a,b} : Multiset V) = {a} + {b} := (singleton_add ..).symm
    simp only [pair,←singleton_add]; ac_rfl
  · rw [←mapped]; exact adjacent_switch_components u v _ E uv

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem even_has_cycle (G : SimpleGraph V) [DecidableRel G.Adj] (a b : V) (edge : G.Adj a b)
    (even : ∀ x, G.degree x % 2 = 0) : ∃ (v : V) (w : G.Walk v v), w.IsCycle := by
  classical
  by_contra! none
  have ac : G.IsAcyclic := fun _ w => none _ w
  have nonempty : Nonempty V := ⟨a⟩
  obtain ⟨x,y,w,path,longest⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have len := longest a b edge.toWalk edge.isPath_toWalk
  have pos : ¬w.Nil := Walk.not_nil_iff_lt_length.mpr (by simp at len; omega)
  have one : G.degree x = 1 := by
    rw [degree_eq_one_iff_existsUnique_adj]
    refine ⟨w.snd,w.adj_snd pos,fun u adj => ac.eq_snd_of_adj_start path adj ?_⟩
    by_contra missing
    have p' := path.cons (h := adj.symm) missing
    have h := longest _ _ _ p'
    simp at h
  have := even x; omega

theorem partition_even_leave (E : Multiset (Sym2 V)) (sub : E ≤ allEdges V)
    (par : ∀ x, (leaveEnds E).count x % 2 = 0) : ∃ C : Family V, covered C = E := by
  classical
  by_cases zero : E = 0
  · exact ⟨0,by simp [zero,covered]⟩
  have nd := nodup_of_le sub (completeGraph V).edgeFinset.nodup
  have loopless (t : V) : s(t,t) ∉ E := fun h => (show t ≠ t from mem_edgeFinset.mp (mem_of_le sub h)) rfl
  let G : SimpleGraph V := {
    Adj := fun a b => s(a,b) ∈ E
    symm := ⟨fun a b h => Sym2.eq_swap ▸ h⟩
    loopless := ⟨loopless⟩ }
  have even (x : V) : G.degree x % 2 = 0 := by
    have eq : G.neighborFinset x = leaveNeighbors E x := by
      ext y; simp only [mem_neighborFinset,leaveNeighbors,Finset.mem_filter,Finset.mem_univ,true_and]; rfl
    rw [←card_neighborFinset_eq_degree,eq,leaveNeighbors_card _ _ nd loopless]; exact par x
  obtain ⟨e,me⟩ := exists_mem_of_ne_zero zero
  obtain ⟨v,w,cycle⟩ : ∃ (v : V) (w : G.Walk v v), w.IsCycle := by
    induction e using Sym2.ind with
    | h a b => exact even_has_cycle G a b me even
  let f : G →g completeGraph V := ⟨id,fun h => G.ne_of_adj h⟩
  let A : Cycle (completeGraph V) := ⟨v,w.map f,cycle.map (f := f) Function.injective_id⟩
  have edgeEq : A.edges = w.edges := by
    change (w.map f).edges = w.edges
    rw [Walk.edges_map]; change w.edges.map (Sym2.map id) = _
    simp
  have le : (A.edges : Multiset (Sym2 V)) ≤ E := by
    apply le_iff_count.mpr
    intro t
    by_cases mem : t ∈ A.edges
    · have included : t ∈ E := by
        have ht := w.edges_subset_edgeSet (edgeEq ▸ mem)
        induction t using Sym2.ind with
        | h x y => exact ht
      have one := nodup_iff_count_eq_one.mp (show (A.edges : Multiset (Sym2 V)).Nodup from A.isCycle.isTrail.edges_nodup) t mem
      rw [one]; exact count_pos.mpr included
    · rw [count_eq_zero.mpr mem]; exact Nat.zero_le _
  let F := E - (A.edges : Multiset (Sym2 V))
  have sum : F + (A.edges : Multiset _) = E := tsub_add_cancel_of_le le
  have pF (t : V) : (leaveEnds F).count t % 2 = 0 := by
    have h := par t
    rw [←sum,leaveEnds,add_bind,count_add] at h
    change ((leaveEnds F).count t + (leaveEnds A.edges).count t) % 2 = 0 at h
    rw [(cycle_degrees A).2] at h
    split_ifs at h <;> omega
  obtain ⟨C,hC⟩ := partition_even_leave F ((tsub_le_self : F ≤ E).trans sub) pF
  refine ⟨A ::ₘ C,?_⟩
  change (A ::ₘ C).bind _ = E
  rw [cons_bind,←sum,add_comm]; exact congrArg (· + (A.edges : Multiset (Sym2 V))) hC
termination_by E.card
decreasing_by
  change F.card < E.card
  have pos := A.isCycle.three_le_length
  change 3 ≤ A.length at pos
  have h := congrArg Multiset.card sum
  rw [card_add,(cycle_degrees A).1] at h; omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [Fintype V] in
theorem ends_covered_cons (A : Cycle (completeGraph V)) (R : Family V) (t : V) :
    (leaveEnds (covered (A ::ₘ R))).count t =
      (if t ∈ A.walk.support then 2 else 0) + (leaveEnds (covered R)).count t := by
  change count t (((A ::ₘ R).bind _).bind _) = _
  rw [cons_bind,add_bind,count_add]
  rw [←(cycle_degrees A).2 t]; rfl

omit [Fintype V] in
theorem take_active (C : Family V) (z : V) (active : 0 < (leaveEnds (covered C)).count z) :
    ∃ A R, C = A ::ₘ R ∧ z ∈ A.walk.support := by
  induction C using Multiset.induction_on with
  | empty => simp [covered,leaveEnds] at active
  | cons A C ih =>
    by_cases h : z ∈ A.walk.support
    · exact ⟨A,C,rfl,h⟩
    rw [ends_covered_cons,if_neg h,zero_add] at active
    obtain ⟨B,Q,eq,mem⟩ := ih active
    exact ⟨B,A ::ₘ Q,by rw [eq,cons_swap],mem⟩

theorem one_junction_cycles (E : Multiset (Sym2 V)) (sub : E ≤ allEdges V) (z : V)
    (high : (leaveEnds E).count z = 4)
    (other : ∀ x, x ≠ z → (leaveEnds E).count x = 0 ∨ (leaveEnds E).count x = 2) :
    ∃ (A B : Cycle (completeGraph V)) (R : Family V),
      covered (A ::ₘ B ::ₘ R) = E ∧ z ∈ A.walk.support ∧ z ∈ B.walk.support ∧
      (∀ x, x ∈ A.walk.support → x ∈ B.walk.support → x=z) ∧
      (∀ x, x ∈ A.walk.support ∨ x ∈ B.walk.support → (leaveEnds (covered R)).count x = 0) ∧
      (∀ x, (leaveEnds (covered R)).count x ≤ 2) := by
  classical
  obtain ⟨C,eq⟩ := partition_even_leave E sub (fun x => by
    by_cases h : x=z
    · subst x; omega
    · rcases other x h with a|a <;> omega)
  obtain ⟨A,P,rfl,za⟩ := take_active C z (by rw [eq]; omega)
  have second := congrArg (fun F => (leaveEnds F).count z) eq
  change (leaveEnds (covered (A ::ₘ P))).count z = _ at second
  rw [ends_covered_cons,if_pos za,high] at second
  obtain ⟨B,R,rfl,zb⟩ := take_active P z (by omega)
  have counts (x : V) := congrArg (fun F => (leaveEnds F).count x) eq
  have deg (x : V) : (if x ∈ A.walk.support then 2 else 0) +
      ((if x ∈ B.walk.support then 2 else 0) + (leaveEnds (covered R)).count x) =
        (leaveEnds E).count x := by simpa only [ends_covered_cons] using counts x
  have atZ := deg z
  rw [if_pos za,if_pos zb,high] at atZ
  refine ⟨A,B,R,eq,za,zb,?_,?_,?_⟩
  · intro x a b
    by_contra ne
    have row := deg x; rw [if_pos a,if_pos b] at row
    rcases other x ne with h|h <;> omega
  · intro x h
    by_cases ne : x=z
    · subst x; omega
    have row := deg x
    rcases h with a|b
    · rw [if_pos a] at row; rcases other x ne with h|h <;> omega
    · rw [if_pos b] at row; rcases other x ne with h|h <;> omega
  · intro x
    by_cases ne : x=z
    · subst x; omega
    have row := deg x
    rcases other x ne with h|h <;> omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in

theorem leavePath_add_link (E : Multiset (Sym2 V)) (u v x y : V) :
    leavePath (s(u,v) ::ₘ E) x y ↔
      leavePath E x y ∨ (leavePath E x u ∧ leavePath E v y) ∨
        (leavePath E x v ∧ leavePath E u y) := by
  let r := leavePath E
  have refl (a : V) : r a a := .refl _
  have symm {a b : V} : r a b → r b a := Relation.EqvGen.symm _ _
  have trans {a b c : V} : r a b → r b c → r a c := Relation.EqvGen.trans _ _ _
  constructor
  · intro h
    change r x y ∨ (r x u ∧ r v y) ∨ (r x v ∧ r u y)
    induction h with
    | rel a b step =>
      rcases mem_cons.mp step with e|mem
      · simp at e; rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [refl]
      · exact Or.inl (.rel _ _ mem)
    | refl => exact Or.inl (refl _)
    | symm a b _ ih =>
      rcases ih with h|⟨h,k⟩|⟨h,k⟩
      · exact Or.inl (symm h)
      · exact Or.inr (Or.inr ⟨symm k,symm h⟩)
      · exact Or.inr (Or.inl ⟨symm k,symm h⟩)
    | trans a b c _ _ ih jh =>
      rcases ih with h|⟨h,k⟩|⟨h,k⟩ <;> rcases jh with j|⟨j,l⟩|⟨j,l⟩
      · exact Or.inl (trans h j)
      · exact Or.inr (Or.inl ⟨trans h j,l⟩)
      · exact Or.inr (Or.inr ⟨trans h j,l⟩)
      · exact Or.inr (Or.inl ⟨h,trans k j⟩)
      · exact Or.inr (Or.inl ⟨h,l⟩)
      · exact Or.inl (trans h l)
      · exact Or.inr (Or.inr ⟨h,trans k j⟩)
      · exact Or.inl (trans h l)
      · exact Or.inr (Or.inr ⟨h,l⟩)
  · have lift {a b : V} (h : r a b) : leavePath (s(u,v) ::ₘ E) a b := by
      induction h with
      | rel _ _ mem => exact .rel _ _ (mem_cons_of_mem mem)
      | refl => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
    have link : leavePath (s(u,v) ::ₘ E) u v := .rel _ _ (mem_cons_self ..)
    rintro (h|⟨h,k⟩|⟨h,k⟩)
    · exact lift h
    · exact .trans _ _ _ (lift h) (.trans _ _ _ link (lift k))
    · exact .trans _ _ _ (lift h) (.trans _ _ _ (.symm _ _ link) (lift k))

theorem switch_preserves_linked_components (E : Multiset (Sym2 V)) (u v : V) (S : Set V) (x y : V) :
    leavePath (s(u,v) ::ₘ E) x y ↔ leavePath (s(u,v) ::ₘ E.map (edgeSwap u v S)) x y := by
  have uv := (edgeSwap_rule u v S).fixed u v (.inr ⟨.inl rfl,.inr rfl⟩)
  simpa only [map_cons,uv] using adjacent_switch_components u v S (s(u,v) ::ₘ E)
    (mem_cons_self ..) x y

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset

variable {V : Type*} [DecidableEq V]

def CoversLeave (E : Multiset (Sym2 V)) (R : Finset V) : Prop :=
  ∀ x, ∃ y ∈ R, leavePath E x y

theorem isolated_path (E : Multiset (Sym2 V)) (v x : V)
    (iso : (leaveEnds E).count v = 0) (path : leavePath E v x) : x = v := by
  have step (a b : V) (h : s(a,b) ∈ E) : a ≠ v := by
    rintro rfl
    have mem : a ∈ leaveEnds E :=
      mem_bind.mpr ⟨_,h,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
    exact (count_pos.mpr mem).ne' iso
  have lift {a b} (h : leavePath E a b) : a = v ↔ b = v := by
    induction h with
    | rel a b edge => exact iff_of_false (step a b edge) (step b a (Sym2.eq_swap ▸ edge))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  exact (lift path).mp rfl

theorem cover_remove_link (E : Multiset (Sym2 V)) (u v : V) (R : Finset V)
    (cover : CoversLeave (s(u,v) ::ₘ E) R) :
    ∃ R' : Finset V, R'.card ≤ R.card+1 ∧ CoversLeave E R' := by
  obtain ⟨z,hz,uz⟩ := cover u
  have either : leavePath E u z ∨ leavePath E v z := by
    rcases (leavePath_add_link E u v u z).mp uz with h|⟨_,h⟩|⟨_,h⟩
    · exact .inl h
    · exact .inr h
    · exact .inl h
  rcases either with h|h
  · refine ⟨insert v R,Finset.card_insert_le ..,fun x => ?_⟩
    obtain ⟨y,hy,p⟩ := cover x
    rcases (leavePath_add_link E u v x y).mp p with q|⟨q,_⟩|⟨q,_⟩
    · exact ⟨y,Finset.mem_insert_of_mem hy,q⟩
    · exact ⟨z,Finset.mem_insert_of_mem hz,.trans _ _ _ q h⟩
    · exact ⟨v,Finset.mem_insert_self ..,q⟩
  · refine ⟨insert u R,Finset.card_insert_le ..,fun x => ?_⟩
    obtain ⟨y,hy,p⟩ := cover x
    rcases (leavePath_add_link E u v x y).mp p with q|⟨q,_⟩|⟨q,_⟩
    · exact ⟨y,Finset.mem_insert_of_mem hy,q⟩
    · exact ⟨u,Finset.mem_insert_self ..,q⟩
    · exact ⟨z,Finset.mem_insert_of_mem hz,.trans _ _ _ q h⟩

theorem cover_switch_isolate (E : Multiset (Sym2 V)) (u v : V) (S : Set V)
    (ne : u ≠ v) (iso : (leaveEnds E).count v = 0)
    (R : Finset V) (cover : CoversLeave E R) :
    ∃ R' : Finset V, R'.card ≤ R.card ∧ CoversLeave (E.map (edgeSwap u v S)) R' := by
  obtain ⟨i,hi,vi⟩ := cover v
  have hv : v ∈ R := isolated_path E v i iso vi ▸ hi
  obtain ⟨z,hz,uz⟩ := cover u
  have nz : z ≠ v := by
    intro zeq
    exact ne (isolated_path E v u iso (zeq ▸ Relation.EqvGen.symm _ _ uz))
  have linked : CoversLeave (s(u,v) ::ₘ E.map (edgeSwap u v S)) (R.erase v) := by
    intro x
    obtain ⟨y,hy,p⟩ := cover x
    by_cases h : y = v
    · subst y
      have eq := isolated_path E v x iso (.symm _ _ p)
      subst x
      exact ⟨z,Finset.mem_erase.mpr ⟨nz,hz⟩,(switch_preserves_linked_components ..).mp
        ((leavePath_add_link ..).mpr (.inr (.inr ⟨.refl _,uz⟩)))⟩
    · exact ⟨y,Finset.mem_erase.mpr ⟨h,hy⟩,(switch_preserves_linked_components ..).mp
        ((leavePath_add_link ..).mpr (.inl p))⟩
  obtain ⟨R',bound,c⟩ := cover_remove_link _ u v _ linked
  exact ⟨R',by have := Finset.card_erase_add_one hv; omega,c⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open SimpleGraph Multiset

theorem split_six_junction {V : Type*} [DecidableEq V] [Fintype V]
    (P : Family V) (E : Multiset (Sym2 V)) (pack : covered P + E ∈ offMatch V)
    (z : V) (high : (leaveEnds E).count z = 6)
    (others : ∀ x, x ≠ z → (leaveEnds E).count x = 0 ∨ (leaveEnds E).count x = 2) :
    ∃ (Q : Family V) (F : Multiset (Sym2 V)) (v : V), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = E.card ∧ z ≠ v ∧
      (leaveEnds F).count z = 4 ∧ (leaveEnds F).count v = 4 ∧
      (∀ x, x ≠ z → x ≠ v → (leaveEnds F).count x = (leaveEnds E).count x) ∧
      ∀ x y, leavePath E x y ↔ leavePath F x y := by
  have mem : z ∈ leaveEnds E := count_pos.mp (by omega)
  obtain ⟨e,he,ze⟩ := mem_bind.mp mem
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toMultiset.mp ze)
  have sub : E ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le pack)
  have ne : z ≠ v := mem_edgeFinset.mp (mem_of_le sub he)
  have vm : v ∈ leaveEnds E := mem_bind.mpr ⟨s(z,v),he,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_right ..)⟩
  have low := (others v ne.symm).resolve_left (Nat.ne_of_gt (count_pos.mpr vm))
  obtain ⟨Q,F,len,full,sz,shift,path⟩ := spread_to_neighbor P E pack z v he (by omega)
  have counts (x : V) := congrArg (count x) shift
  refine ⟨Q,F,v,len,full,sz,ne,?_,?_,?_,path⟩
  · have h := counts z; simp [ne,high] at h; omega
  · have h := counts v; simp [ne.symm,low] at h; omega
  · intro x xz xv; simpa [xz,xv] using counts x

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
theorem leaveEnds_handshaking (E : Multiset (Sym2 V)) : (leaveEnds E).card = 2 * E.card := by
  induction E using Multiset.induction_on with
  | empty => simp [leaveEnds]
  | cons e E ih =>
    induction e using Sym2.ind with
    | h x y =>
      change ((s(x,y) ::ₘ E).bind Sym2.toMultiset).card = _
      rw [cons_bind,card_add]
      change 2 + (leaveEnds E).card = _
      simp only [card_cons]; omega

theorem excess_two_degrees (E : Multiset (Sym2 V))
    (excess : E.card = (leaveEnds E).toFinset.card + 2)
    (even : ∀ x, (leaveEnds E).count x % 2 = 0) :
    (∃ u, (leaveEnds E).count u = 6 ∧
      ∀ x, x ≠ u → (leaveEnds E).count x = 0 ∨ (leaveEnds E).count x = 2) ∨
    (∃ u v, u ≠ v ∧ (leaveEnds E).count u = 4 ∧ (leaveEnds E).count v = 4 ∧
      ∀ x, x ≠ u → x ≠ v → (leaveEnds E).count x = 0 ∨ (leaveEnds E).count x = 2) := by
  classical
  let D := leaveEnds E
  let S := D.toFinset
  let X := D - (S.val + S.val)
  have sc (x : V) : S.val.count x = if x ∈ S then 1 else 0 := by
    split_ifs with h
    · exact nodup_iff_count_eq_one.mp S.nodup _ h
    · exact count_eq_zero.mpr h
  have le : S.val + S.val ≤ D := by
    apply le_iff_count.mpr
    intro x
    rw [count_add, sc]
    split_ifs with h
    · have pos := count_pos.mpr (mem_toFinset.mp h)
      have ev := even x
      change D.count x % 2 = 0 at ev
      omega
    · omega
  have sum : X + (S.val + S.val) = D := tsub_add_cancel_of_le le
  have card : X.card = 4 := by
    have h := congrArg Multiset.card sum
    simp only [card_add] at h
    change X.card + (S.card + S.card) = D.card at h
    have hs := leaveEnds_handshaking E
    change D.card = 2 * E.card at hs
    change E.card = S.card + 2 at excess
    omega
  have counts (x : V) : X.count x + (S.val.count x + S.val.count x) = D.count x := by
    simpa only [count_add] using congrArg (count x) sum
  have evenX (x : V) : X.count x % 2 = 0 := by
    have h := counts x
    have e := even x
    change D.count x % 2 = 0 at e
    omega
  have active (x : V) (h : x ∈ X) : x ∈ S :=
    mem_toFinset.mpr (mem_of_le (tsub_le_self : X ≤ D) h)
  have low (x : V) (h : X.count x = 0) : D.count x = 0 ∨ D.count x = 2 := by
    have eq := counts x; rw [sc] at eq; split_ifs at eq <;> omega
  obtain ⟨u,hu⟩ := exists_mem_of_ne_zero (show X ≠ 0 by intro h; simp [h] at card)
  have pu := count_pos.mpr hu
  have eu := evenX u
  have cu := counts u
  rw [sc,if_pos (active u hu)] at cu
  have bu := count_le_card u X
  have pair {x y : V} (ne : x ≠ y) : X.count x + X.count y ≤ X.card := by
    by_cases hx : x ∈ X
    · by_cases hy : y ∈ X
      · have sub : ({x,y} : Finset V) ⊆ X.toFinset := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_toFinset] using And.intro hx hy
        have b := Finset.sum_le_sum_of_subset_of_nonneg sub (f := fun i => X.count i)
          (fun i _ _ => Nat.zero_le _)
        simpa [ne,toFinset_sum_count_eq] using b
      · simpa [count_eq_zero.mpr hy] using count_le_card x X
    · simpa [count_eq_zero.mpr hx] using count_le_card y X
  by_cases four : X.count u = 4
  · left
    refine ⟨u,by change D.count u = 6; omega,fun x ne => low x ?_⟩
    have h := pair ne
    omega
  · have two : X.count u = 2 := by omega
    have exists_v : ∃ v ∈ X, v ≠ u := by
      by_contra! h
      have eq := eq_replicate_of_mem h
      have hc := congrArg (count u) eq
      simp [card,two] at hc
    obtain ⟨v,hv,vu⟩ := exists_v
    have pv := count_pos.mpr hv
    have ev := evenX v
    have bv := pair vu
    have cv := counts v
    rw [sc,if_pos (active v hv)] at cv
    right
    refine ⟨u,v,vu.symm,by change D.count u = 4; omega,by change D.count v = 4; omega,
      fun x xu xv => low x ?_⟩
    by_cases hx : x ∈ X
    swap
    · exact count_eq_zero.mpr hx
    have sub : ({x,u,v} : Finset V) ⊆ X.toFinset := by simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_toFinset] using And.intro hx (And.intro hu hv)
    have bound := Finset.sum_le_sum_of_subset_of_nonneg sub
      (f := fun i => X.count i) (fun i _ _ => Nat.zero_le _)
    rw [toFinset_sum_count_eq] at bound
    simp [xu,xv,vu.symm] at bound
    omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

def ActiveConnected (E : Multiset (Sym2 V)) : Prop :=
  ∀ x ∈ leaveEnds E, ∀ y ∈ leaveEnds E, leavePath E x y

theorem split_excess_witness (P : Family V) (E : Multiset (Sym2 V)) (pack : covered P + E ∈ offMatch V)
    (room : E.card ≤ Fintype.card V + 1) (excess : (leaveEnds E).toFinset.card + 2 ≤ E.card)
    (even : ∀ x, (leaveEnds E).count x % 2 = 0) (R : Finset V) (cover : CoversLeave E R) :
    ∃ Q F R', Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered Q + F ∈ offMatch V ∧
      F.card = E.card ∧ (leaveEnds F).toFinset.card = (leaveEnds E).toFinset.card + 1 ∧
      (∀ x, (leaveEnds F).count x % 2 = 0) ∧ R'.card ≤ R.card ∧ CoversLeave F R' ∧
      (ActiveConnected F → ActiveConnected E) ∧
      ∃ u v S, u ∈ leaveEnds E ∧ v ∉ leaveEnds E ∧ F = E.map (edgeSwap u v S) ∧
        2 ≤ (leaveEnds F).count u ∧ 2 ≤ (leaveEnds F).count v ∧
        (leaveEnds F).toFinset = insert v (leaveEnds E).toFinset := by
  classical
  let A := (leaveEnds E).toFinset
  have high : ∃ u, 2 < (leaveEnds E).count u := by
    by_contra! h
    have b := Finset.sum_le_sum (s := A) (fun x _ => h x)
    change (∑ x ∈ (leaveEnds E).toFinset, _) ≤ _ at b
    rw [toFinset_sum_count_eq,leaveEnds_handshaking] at b
    simp only [Finset.sum_const,smul_eq_mul] at b
    change A.card + 2 ≤ E.card at excess
    omega
  obtain ⟨u,hu⟩ := high
  obtain ⟨v,hv⟩ : ∃ v : V, v ∉ A := by
    by_contra! h
    have eq : A = Finset.univ := Finset.eq_univ_of_forall h
    change A.card+2 ≤ E.card at excess
    rw [eq,Finset.card_univ] at excess
    omega
  have zero : (leaveEnds E).count v = 0 := count_eq_zero.mpr (by simpa [A] using hv)
  have ne : u ≠ v := by rintro rfl; omega
  obtain ⟨Q,F,len,full,sz,shift,S,mapF⟩ := spread_to_isolate_map P E pack u v (by omega) zero
  have counts (x : V) := congrArg (count x) shift
  have active (x : V) : x ∈ (leaveEnds F).toFinset ↔ x = v ∨ x ∈ A := by
    have h := counts x
    simp only [A,mem_toFinset,← count_pos] at *
    by_cases xu : x = u
    · subst x; simp [ne] at h ⊢; omega
    by_cases xv : x = v
    · subst x; simp [xu,zero] at h ⊢; omega
    · simp [xu,xv] at h ⊢; omega
  have support : (leaveEnds F).toFinset = insert v A := by ext x; simpa using active x
  obtain ⟨T,bt,ct⟩ := cover_switch_isolate E u v S ne zero R cover
  refine ⟨Q,F,T,len,full,sz,by rw [support,Finset.card_insert_of_notMem hv],?_,bt,mapF ▸ ct,?_,?_⟩
  · intro x; have h := counts x; have := even x
    simp only [count_cons] at h; split_ifs at h <;> omega
  · intro connected x hx y hy
    have lift (z : V) (hz : z ∈ leaveEnds E) : z ∈ leaveEnds F :=
      mem_toFinset.mp ((active z).mpr (Or.inr (mem_toFinset.mpr hz)))
    have path := connected x (lift x hx) y (lift y hy)
    rw [mapF] at path
    have linked := (switch_preserves_linked_components E u v S x y).mpr
      ((leavePath_add_link ..).mpr (Or.inl path))
    rcases (leavePath_add_link ..).mp linked with p|⟨_,p⟩|⟨p,_⟩
    · exact p
    · have yv := isolated_path E v y zero p
      exact False.elim (hv (yv ▸ mem_toFinset.mpr hy))
    · have xv := isolated_path E v x zero (.symm _ _ p)
      exact False.elim (hv (xv ▸ mem_toFinset.mpr hx))

  · refine ⟨u,v,S,count_pos.mp (by omega),by simpa [A] using hv,mapF,?_,?_,support⟩
    · have h := counts u; have := even u; simp [ne] at h; omega
    · have h := counts v; simp [ne.symm,zero] at h; omega

theorem split_excess (P : Family V) (E : Multiset (Sym2 V)) (pack : covered P + E ∈ offMatch V)
    (room : E.card ≤ Fintype.card V + 1) (excess : (leaveEnds E).toFinset.card + 2 ≤ E.card)
    (even : ∀ x, (leaveEnds E).count x % 2 = 0) (R : Finset V) (cover : CoversLeave E R) :
    ∃ Q F R', Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered Q + F ∈ offMatch V ∧
      F.card = E.card ∧ (leaveEnds F).toFinset.card = (leaveEnds E).toFinset.card + 1 ∧
      (∀ x, (leaveEnds F).count x % 2 = 0) ∧ R'.card ≤ R.card ∧ CoversLeave F R' ∧
      (ActiveConnected F → ActiveConnected E) := by
  obtain ⟨Q,F,R',len,full,sz,sup,ev,bd,c,back,_⟩ :=
    split_excess_witness P E pack room excess even R cover
  exact ⟨Q,F,R',len,full,sz,sup,ev,bd,c,back⟩

theorem stop_before_odd_petals (P : Family V) (E : Multiset (Sym2 V))
    (pack : covered P + E ∈ offMatch V) (room : E.card ≤ Fintype.card V + 1)
    (positive : (leaveEnds E).toFinset.card < E.card)
    (start : ActiveConnected E → (leaveEnds E).toFinset.card + 2 ≤ E.card)
    (even : ∀ x, (leaveEnds E).count x % 2 = 0) (R : Finset V) (cover : CoversLeave E R) :
    ∃ Q F R', Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧ covered Q + F ∈ offMatch V ∧
      F.card = E.card ∧ (∀ x, (leaveEnds F).count x % 2 = 0) ∧
      R'.card ≤ R.card ∧ CoversLeave F R' ∧
      ((¬ ActiveConnected F ∧ F.card = (leaveEnds F).toFinset.card+1) ∨
        (ActiveConnected F ∧ F.card = (leaveEnds F).toFinset.card+2)) := by
  classical
  by_cases one : E.card = (leaveEnds E).toFinset.card+1
  · exact ⟨P,E,R,rfl,pack,rfl,even,le_rfl,cover,Or.inl ⟨fun h => by have := start h; omega,one⟩⟩
  by_cases two : ActiveConnected E ∧ E.card = (leaveEnds E).toFinset.card+2
  · exact ⟨P,E,R,rfl,pack,rfl,even,le_rfl,cover,Or.inr two⟩
  obtain ⟨Q,F,T,len,full,sz,sup,ev,b,c,back⟩ := split_excess P E pack room (by omega) even R cover
  have next (h : ActiveConnected F) : (leaveEnds F).toFinset.card + 2 ≤ F.card := by
    have neq : E.card ≠ (leaveEnds E).toFinset.card+2 := fun e => two ⟨back h,e⟩
    omega
  obtain ⟨Q',F',T',len',pack',sz',ev',b',c',done⟩ := stop_before_odd_petals Q F full (by omega)
    (by omega) next ev T c
  exact ⟨Q',F',T',len'.trans len,pack',sz'.trans sz,ev',b'.trans b,c',done⟩
termination_by E.card - (leaveEnds E).toFinset.card
decreasing_by omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V] [Fintype V]

theorem active_component_cover (F : Multiset (Sym2 V)) (R : Finset V) (cover : CoversLeave F R) :
    ∃ T : Finset V, T ⊆ (leaveEnds F).toFinset ∧
      T.card + (Fintype.card V - (leaveEnds F).toFinset.card) = R.card ∧
      ∀ x ∈ leaveEnds F, ∃ y ∈ T, leavePath F x y := by
  classical
  let S := (leaveEnds F).toFinset
  have iso (x : V) (h : x ∉ S) : (leaveEnds F).count x = 0 :=
    count_eq_zero.mpr (by simpa [S] using h)
  have incl : Sᶜ ⊆ R := by
    intro x hx
    obtain ⟨y,hy,p⟩ := cover x
    exact isolated_path F x y (iso x (Finset.mem_compl.mp hx)) p ▸ hy
  refine ⟨R \ Sᶜ,?_,?_,?_⟩
  · exact fun x hx => by simpa [S] using (Finset.mem_sdiff.mp hx).2
  · have h := Finset.card_sdiff_add_card_eq_card incl
    simpa only [Finset.card_compl] using h
  · intro x hx
    obtain ⟨y,hy,p⟩ := cover x
    have h : y ∈ S := by
      by_contra h
      have eq := isolated_path F y x (iso y h) (.symm _ _ p)
      exact h (eq ▸ mem_toFinset.mpr hx)
    exact ⟨y,Finset.mem_sdiff.mpr ⟨hy,by simpa using h⟩,p⟩

theorem normalize_two_junctions (P : Family V) (E : Multiset (Sym2 V))
    (pack : covered P + E ∈ offMatch V) (even : ∀ x, (leaveEnds E).count x % 2 = 0)
    (conn : ActiveConnected E) (excess : E.card = (leaveEnds E).toFinset.card+2) :
    ∃ Q F u v, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = E.card ∧ ActiveConnected F ∧ u ≠ v ∧
      (leaveEnds F).count u = 4 ∧ (leaveEnds F).count v = 4 ∧
      ∀ x, x ≠ u → x ≠ v → (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2 := by
  rcases excess_two_degrees E excess even with ⟨u,six,rest⟩|⟨u,v,ne,du,dv,rest⟩
  · obtain ⟨Q,F,v,len,full,sz,ne,du,dv,others,path⟩ := split_six_junction P E pack u six rest
    have lift (x : V) (hx : x ∈ leaveEnds F) : x ∈ leaveEnds E := by
      by_cases xu : x = u
      · subst x; exact count_pos.mp (by omega)
      by_cases xv : x = v
      · subst x
        by_contra h
        have iso := count_eq_zero.mpr h
        have mem := count_pos.mp (show 0 < (leaveEnds F).count v by omega)
        obtain ⟨e,he,ve⟩ := mem_bind.mp (show v ∈ (leaveEnds F) from mem)
        obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toMultiset.mp ve)
        have sub : F ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le full)
        have vw : v ≠ w := mem_edgeFinset.mp (mem_of_le sub he)
        exact vw (isolated_path E v w iso ((path v w).mpr (.rel _ _ he))).symm
      · apply count_pos.mp
        rw [← others x xu xv]
        exact count_pos.mpr hx
    exact ⟨Q,F,u,v,len,full,sz,fun x hx y hy => (path x y).mp (conn x (lift x hx) y (lift y hy)),
      ne,du,dv,fun x xu xv => by rw [others x xu xv]; exact rest x xu⟩
  · exact ⟨P,E,u,v,rfl,pack,rfl,conn,ne,du,dv,rest⟩

theorem terminal_leaves (P : Family V) (E : Multiset (Sym2 V)) (pack : covered P + E ∈ offMatch V)
    (a b : ℕ) (size : E.card = 3+a+b) (room : E.card ≤ Fintype.card V + 1)
    (blt : b < Fintype.card V) (positive : (leaveEnds E).toFinset.card < E.card)
    (start : ActiveConnected E → (leaveEnds E).toFinset.card+2 ≤ E.card)
    (even : ∀ x, (leaveEnds E).count x % 2 = 0)
    (R : Finset V) (bound : R.card ≤ Fintype.card V - b) (cover : CoversLeave E R) :
    ∃ Q F, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = 3+a+b ∧
      ((¬ ActiveConnected F ∧ (∃ T : Finset V, T.card ≤ a+2 ∧
        ∀ x ∈ leaveEnds F, ∃ y ∈ T, leavePath F x y) ∧ ∃ z, (leaveEnds F).count z = 4 ∧
        ∀ x, x ≠ z → (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2) ∨
       (ActiveConnected F ∧ ∃ u v, u ≠ v ∧ (leaveEnds F).count u = 4 ∧ (leaveEnds F).count v = 4 ∧
        ∀ x, x ≠ u → x ≠ v → (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2)) := by
  classical
  obtain ⟨Q,F,R',len,full,sz,ev,bd,c,term⟩ :=
    stop_before_odd_petals P E pack room positive start even R cover
  rcases term with ⟨disc,one⟩|⟨conn,two⟩
  · obtain ⟨T,_,card,reps⟩ := active_component_cover F R' c
    have small := Finset.card_le_univ (leaveEnds F).toFinset
    obtain ⟨du,unique⟩ := spread_degree_bound F one.le ev
    have someHigh : ∃ z, 2 < (leaveEnds F).count z := by
      by_contra! h
      have inequality := Finset.sum_le_sum (s := (leaveEnds F).toFinset) (fun x _ => h x)
      rw [toFinset_sum_count_eq,leaveEnds_handshaking] at inequality
      simp at inequality; omega
    obtain ⟨z,hz⟩ := someHigh
    refine ⟨Q,F,len,full,sz.trans size,Or.inl ⟨disc,⟨T,by omega,reps⟩,z,?_,?_⟩⟩
    · have := du z; have := ev z; omega
    · intro x ne
      have le : ¬ 2 < (leaveEnds F).count x := fun h => ne (unique x z h hz)
      have := ev x; omega
  · obtain ⟨Q',F',u,v,l,p,k,c',ne,du,dv,rest⟩ := normalize_two_junctions Q F full ev conn two
    exact ⟨Q',F',l.trans len,p,k.trans (sz.trans size),Or.inr ⟨c',u,v,ne,du,dv,rest⟩⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem route_paths (E : Multiset (Sym2 V)) (a b : V) (L : List V)
    (sub : ∀ e ∈ route a L b, e ∈ E) (x : V) (hx : x ∈ a :: (L ++ [b])) :
    leavePath E a x := by
  induction L generalizing a with
  | nil =>
    simp at hx
    rcases hx with rfl|rfl
    · exact .refl _
    · exact .rel _ _ (sub _ (by simp [route]))
  | cons z L ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact .refl _
    · exact .trans _ _ _ (.rel _ _ (sub _ (by simp [route]))) (ih z (fun e he => sub e (by simp [route,he])) h)

omit [Fintype V] in
theorem path_in_cycle (E : Multiset (Sym2 V)) (A : SimpleGraph.Cycle (completeGraph V))
    (sub : (A.edges : Multiset _) ≤ E) (z x : V) (hz : z ∈ A.walk.support) (hx : x ∈ A.walk.support) :
    leavePath E z x := by
  obtain ⟨W,_,_,_,ed,mem⟩ := read_polygon A z hz
  exact route_paths E z z W (fun e he => mem_of_le sub (ed ▸ he)) x (by
    have h := (mem x).mpr hx
    simp only [List.mem_cons,List.mem_append] at h ⊢
    tauto)

omit [Fintype V] in
theorem disconnected_junction_not_two_cycles (E : Multiset (Sym2 V)) (z : V)
    (high : (leaveEnds E).count z = 4) (disc : ¬ ActiveConnected E) :
    ¬ ∃ A B : SimpleGraph.Cycle (completeGraph V), (A.edges : Multiset _) + (B.edges : Multiset _) = E := by
  rintro ⟨A,B,rfl⟩
  have counts (x : V) : (leaveEnds ((A.edges : Multiset _) + (B.edges : Multiset _))).count x =
      (if x ∈ A.walk.support then 2 else 0) + (if x ∈ B.walk.support then 2 else 0) := by
    simp only [leaveEnds,add_bind,count_add]
    exact congrArg₂ (· + ·) ((cycle_degrees A).2 x) ((cycle_degrees B).2 x)
  rw [counts] at high
  have both : z ∈ A.walk.support ∧ z ∈ B.walk.support := by split_ifs at high <;> simp_all
  apply disc
  have path (x : V) (hx : x ∈ leaveEnds ((A.edges : Multiset _) + (B.edges : Multiset _))) :
      leavePath ((A.edges : Multiset _) + (B.edges : Multiset _)) z x := by
    have h := count_pos.mpr hx
    rw [counts] at h
    by_cases ha : x ∈ A.walk.support
    · exact path_in_cycle _ A (Multiset.le_add_right ..) z x both.1 ha
    · have hb : x ∈ B.walk.support := by split_ifs at h <;> simp_all
      exact path_in_cycle _ B (Multiset.le_add_left ..) z x both.2 hb
  exact fun x hx y hy => .trans _ _ _ (.symm _ _ (path x hx)) (path y hy)

theorem cover_cycle_with_outside_edge (E : Multiset (Sym2 V)) (B : SimpleGraph.Cycle (completeGraph V))
    (sub : (B.edges : Multiset _) ≤ E) (x y : V) (outside : x ∉ B.walk.support)
    (edge : s(x,y) ∈ E) (ne : y ≠ x) :
    ∃ R : Finset V, R.card ≤ Fintype.card V - B.length ∧ CoversLeave E R := by
  classical
  obtain ⟨W,nd,_,len,ed,mem⟩ := read_polygon B B.base B.walk.start_mem_support
  let S := (B.base :: W).toFinset
  have base : B.base ∈ S := by simp [S]
  have sx : x ∉ S := by simpa [S,←mem x] using outside
  have xc : x ∈ Sᶜ := Finset.mem_compl.mpr sx
  have reach (z : V) (h : z ∈ S) : leavePath E z B.base := by
    apply Relation.EqvGen.symm
    exact route_paths E B.base B.base W (fun e he => mem_of_le sub (ed ▸ he)) z (by
      simp only [S,List.mem_toFinset,List.mem_cons] at h
      simp; tauto)
  let R := insert B.base (Sᶜ.erase x)
  have sc : S.card = B.length := by rw [len]; simpa [S] using List.toFinset_card_of_nodup nd
  have sz : (Sᶜ.erase x).card + 1 = Fintype.card V - B.length := by
    simpa [Finset.card_compl,sc] using Finset.card_erase_add_one xc
  refine ⟨R,(Finset.card_insert_le ..).trans sz.le,?_⟩
  intro w
  by_cases ws : w ∈ S
  · exact ⟨B.base,Finset.mem_insert_self ..,reach w ws⟩
  by_cases wx : w = x
  · subst w
    by_cases ys : y ∈ S
    · exact ⟨B.base,Finset.mem_insert_self ..,.trans _ _ _ (.rel _ _ edge) (reach y ys)⟩
    · exact ⟨y,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨ne,Finset.mem_compl.mpr ys⟩),.rel _ _ edge⟩
  · exact ⟨w,Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨wx,Finset.mem_compl.mpr ws⟩),.refl _⟩

theorem spanning_split_connected (E F : Multiset (Sym2 V)) (sub : F ≤ allEdges V)
    (B : SimpleGraph.Cycle (completeGraph V)) (inE : (B.edges : Multiset _) ≤ E)
    (u v : V) (uB : u ∈ B.walk.support) (vB : v ∉ B.walk.support)
    (S : Set V) (image : F = E.map (edgeSwap u v S))
    (active : ∀ x ∈ leaveEnds F, x = v ∨ x ∈ B.walk.support)
    (du : 2 ≤ (leaveEnds F).count u) (dv : 2 ≤ (leaveEnds F).count v) :
    ActiveConnected F := by
  classical
  obtain ⟨W,nd,sz,_,ed,mem⟩ := read_polygon B u uB
  obtain ⟨a,K,rfl⟩ := List.exists_cons_of_ne_nil (show W ≠ [] by rintro rfl; simp at sz)
  obtain ⟨b,L,hL⟩ := List.exists_cons_of_ne_nil (show K.reverse ≠ [] by simp; rintro rfl; simp at sz)
  have keq : K = L.reverse ++ [b] := by simpa using congrArg List.reverse hL
  subst K
  let I := L.reverse
  change (u :: a :: (I ++ [b])).Nodup at nd
  have free (z : V) (h : z ∈ a :: (I ++ [b])) : Outside u v z :=
    ⟨fun eq => (List.nodup_cons.mp nd).1 (eq ▸ h),
     fun eq => vB (eq ▸ (mem z).mp (List.mem_cons_of_mem u h))⟩
  have inside : route a I b ≤ E := by
    apply le_trans _ inE
    rw [ed]
    change route a I b ≤ route u (a :: (I ++ [b])) u
    rw [route,route_split a b u I []]
    exact (le_add_of_nonneg_right (zero_le _)).trans (le_cons_self ..)
  have fixed := (route_avoids_poles I (free a (by simp)) (free b (by simp))
    (fun z h => free z (by simp [h]))).2 S
  have inF (e) (h : e ∈ route a I b) : e ∈ F := by
    rw [image]
    exact mem_of_le (map_le_map inside) (show e ∈ (route a I b).map (edgeSwap u v S) by rwa [fixed])
  have path (z : V) (h : z ∈ B.walk.support) (ne : z ≠ u) : leavePath F a z := by
    exact route_paths F a b I inF z ((List.mem_cons.mp ((mem z).mpr h)).resolve_left ne)
  have ndF : F.Nodup := Multiset.nodup_of_le sub (completeGraph V).edgeFinset.nodup
  have simple (x : V) : s(x,x) ∉ F := fun h => (mem_edgeFinset.mp (mem_of_le sub h) : x ≠ x) rfl
  have attach (x y : V) (deg : 2 ≤ (leaveEnds F).count x) (poles : (x=u ∧ y=v) ∨ (x=v ∧ y=u)) :
      leavePath F a x := by
    obtain ⟨w,hw,wy⟩ : ∃ w ∈ leaveNeighbors F x, w ≠ y := by
      by_contra! none
      have subset : leaveNeighbors F x ⊆ {y} := by intro w hw; simp [none w hw]
      have bd := Finset.card_le_card subset
      rw [leaveNeighbors_card F x ndF simple,Finset.card_singleton] at bd
      omega
    have edge : s(x,w) ∈ F := (Finset.mem_filter.mp hw).2
    have wx : w ≠ x := by rintro rfl; exact simple _ edge
    obtain ⟨wu,wv⟩ : w ≠ u ∧ w ≠ v := by rcases poles with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> tauto
    have wm : w ∈ leaveEnds F := mem_bind.mpr ⟨_,edge,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_right ..)⟩
    exact .trans _ _ _ (path w ((active w wm).resolve_left wv) wu) (.symm _ _ (.rel _ _ edge))
  have reach (x : V) (hx : x ∈ leaveEnds F) : leavePath F a x := by
    by_cases hu : x = u
    · subst x; exact attach u v du (.inl ⟨rfl,rfl⟩)
    by_cases hv : x = v
    · subst x; exact attach v u dv (.inr ⟨rfl,rfl⟩)
    exact path x ((active x hx).resolve_left hv) hu
  exact fun x hx y hy => .trans _ _ _ (.symm _ _ (reach x hx)) (reach y hy)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V]

def spareVertices (C : Family V) : Multiset V :=
  C.bind (fun A => A.walk.support.toFinset.val)

theorem spare_degrees (C : Family V) (x : V) :
    (leaveEnds (covered C)).count x = 2*(spareVertices C).count x := by
  induction C using Multiset.induction_on with
  | empty => simp [covered,leaveEnds,spareVertices]
  | cons A C ih =>
    rw [ends_covered_cons,ih]
    simp only [spareVertices,cons_bind,count_add]
    by_cases h : x ∈ A.walk.support
    · rw [if_pos h,nodup_iff_count_eq_one.mp A.walk.support.toFinset.nodup x (by simpa using h)]
      simp; omega
    · rw [if_neg h,count_eq_zero.mpr (show x ∉ A.walk.support.toFinset.val by simpa using h)]
      omega

theorem uses_mem (C : Family V) (x : V) :
    x ∈ spareVertices C ↔ ∃ A ∈ C, x ∈ A.walk.support := by simp [spareVertices]

theorem distinct_representatives (C : Family V) (T : Finset V)
    (nd : (spareVertices C).Nodup)
    (rep : ∀ A ∈ C, ∃ y ∈ T, y ∈ A.walk.support) : C.card ≤ T.card := by
  induction C using Multiset.induction_on generalizing T with
  | empty => simp
  | cons A C ih =>
    have row : spareVertices (A ::ₘ C) = A.walk.support.toFinset.val + spareVertices C := cons_bind ..
    rw [row,nodup_add] at nd
    obtain ⟨z,hz,za⟩ := rep A (mem_cons_self ..)
    have zc : z ∉ spareVertices C := Multiset.disjoint_left.mp nd.2.2 (by simpa using za)
    have small := ih (T.erase z) nd.2.1 (by
      intro B hb
      obtain ⟨y,hy,yb⟩ := rep B (mem_cons_of_mem hb)
      have ne : y ≠ z := by rintro rfl; exact zc ((uses_mem C y).mpr ⟨B,hb,yb⟩)
      exact ⟨y,Finset.mem_erase.mpr ⟨ne,hy⟩,yb⟩)
    rw [card_cons]; have := Finset.card_erase_add_one hz; omega

omit [DecidableEq V] in
theorem path_stays_in_edges (A R : Multiset (Sym2 V)) (D : Multiset (Sym2 V)) (eq : A+R=D)
    (off : ∀ x ∈ leaveEnds A, x ∉ leaveEnds R) {x y : V} (p : leavePath D x y) :
    x ∈ leaveEnds A ↔ y ∈ leaveEnds A := by
  have touch (Q : Multiset (Sym2 V)) (u v : V) (uv : s(u,v) ∈ Q) : u ∈ leaveEnds Q :=
    mem_bind.mpr ⟨_,uv,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
  induction p with
  | rel a b h =>
    rw [←eq,mem_add] at h
    rcases h with l|r
    · exact iff_of_true (touch _ _ _ l) (touch _ _ _ (Sym2.eq_swap ▸ l))
    · exact iff_of_false (fun h => off _ h (touch _ _ _ r)) (fun h => off _ h (touch _ _ _ (Sym2.eq_swap ▸ r)))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem detached_cycles_bound (A B : SimpleGraph.Cycle (completeGraph V)) (C : Family V)
    (D : Multiset (Sym2 V)) (eq : covered (A ::ₘ B ::ₘ C) = D)
    (empty : ∀ x, x ∈ A.walk.support ∨ x ∈ B.walk.support → (leaveEnds (covered C)).count x=0)
    (low : ∀ x, (leaveEnds (covered C)).count x ≤ 2)
    (T : Finset V) (cover : ∀ x ∈ leaveEnds D, ∃ y ∈ T, leavePath D x y) :
    C.card+1 ≤ T.card := by
  classical
  let U := (A.edges : Multiset (Sym2 V)) + (B.edges : Multiset (Sym2 V))
  have sum : U + covered C = D := by simpa only [U,covered,cons_bind,add_assoc] using eq
  have active (x : V) : x ∈ leaveEnds U ↔ x ∈ A.walk.support ∨ x ∈ B.walk.support := by
    rw [←count_pos]
    have counts : (leaveEnds U).count x = (leaveEnds A.edges).count x + (leaveEnds B.edges).count x := add_rfl x
    rw [counts,(cycle_degrees A).2,(cycle_degrees B).2]; split_ifs <;> simp_all
  have off (x : V) (hx : x ∈ leaveEnds U) : x ∉ leaveEnds (covered C) :=
    count_eq_zero.mp (empty x ((active x).mp hx))
  have inD {x : V} (h : x ∈ leaveEnds U ∨ x ∈ leaveEnds (covered C)) : x ∈ leaveEnds D := by
    simpa only [←sum,leaveEnds,add_bind,mem_add] using h
  have ba := (active A.base).mpr (.inl A.walk.start_mem_support)
  obtain ⟨z,hz,pz⟩ := cover A.base (inD (.inl ba))
  have zu := (path_stays_in_edges U _ D sum off pz).mp ba
  have nd : (spareVertices C).Nodup := nodup_iff_count_le_one.mpr (fun x => by
    have h := low x; rw [spare_degrees] at h; omega)
  have count := distinct_representatives C (T.erase z) nd (by
    intro K hk
    let R := C.erase K
    have decomp : covered (K ::ₘ R) = covered C := by rw [show K ::ₘ R=C from cons_erase hk]
    have rest : (K.edges : Multiset (Sym2 V)) + covered R = covered C := by simpa only [covered,cons_bind] using decomp
    have full : (K.edges : Multiset (Sym2 V)) + (U + covered R) = D := by rw [←sum,←rest]; ac_rfl
    have mc (x : V) : x ∈ leaveEnds K.edges ↔ x ∈ K.walk.support := by
      rw [←count_pos,(cycle_degrees K).2]; split_ifs <;> simp_all
    have clear (x : V) (hx : x ∈ leaveEnds K.edges) : x ∉ leaveEnds (U+covered R) := by
      have inc : x ∈ leaveEnds (covered C) := by rw [←rest,leaveEnds,add_bind]; exact mem_add.mpr (.inl hx)
      have noU : x ∉ leaveEnds U := fun h => off x h inc
      have lim := low x
      rw [←decomp,ends_covered_cons,if_pos ((mc x).mp hx)] at lim
      have noR := count_eq_zero.mp (show (leaveEnds (covered R)).count x=0 by omega)
      simpa only [leaveEnds,add_bind,mem_add,not_or] using And.intro noU noR
    have base := (mc K.base).mpr K.walk.start_mem_support
    obtain ⟨y,hy,path⟩ := cover K.base (by rw [←full,leaveEnds,add_bind]; exact mem_add.mpr (.inl base))
    have mem := (path_stays_in_edges _ _ _ full clear path).mp base
    have ne : y ≠ z := by
      rintro rfl; apply clear y mem; rw [leaveEnds,add_bind]; exact mem_add.mpr (.inl zu)
    exact ⟨y,Finset.mem_erase.mpr ⟨ne,hy⟩,(mc y).mp mem⟩)
  have := Finset.card_erase_add_one hz; omega
where
  add_rfl (x : V) : (leaveEnds ((A.edges : Multiset (Sym2 V)) + (B.edges : Multiset (Sym2 V)))).count x =
      (leaveEnds A.edges).count x + (leaveEnds B.edges).count x := by simp only [leaveEnds,add_bind,count_add]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem cycle_support_card (C : SimpleGraph.Cycle (completeGraph V)) :
    C.walk.support.toFinset.card = C.length := by
  obtain ⟨W,nd,_,len,_,mem⟩ := read_polygon C C.base C.walk.start_mem_support
  have eq : C.walk.support.toFinset = (C.base :: W).toFinset :=
    Finset.ext (fun x => by simpa using (mem x).symm)
  rw [eq,List.toFinset_card_of_nodup nd,len]; simp

omit [Fintype V] in
theorem meeting_start_excess (T A B : SimpleGraph.Cycle (completeGraph V)) (z : V)
    (zt : z ∈ T.walk.support) (za : z ∈ A.walk.support)
    (E : Multiset (Sym2 V))
    (edges : E = (T.edges : Multiset _) + (A.edges : Multiset _) + (B.edges : Multiset _)) :
    (leaveEnds E).toFinset.card < E.card ∧
    (ActiveConnected E → (leaveEnds E).toFinset.card+2 ≤ E.card) ∧
    (∀ x, (leaveEnds E).count x % 2 = 0) ∧
    (∀ x, x ∈ leaveEnds E ↔ x ∈ T.walk.support ∨ x ∈ A.walk.support ∨ x ∈ B.walk.support) := by
  classical
  have counts (x : V) : (leaveEnds E).count x = (if x ∈ T.walk.support then 2 else 0) +
      (if x ∈ A.walk.support then 2 else 0) + (if x ∈ B.walk.support then 2 else 0) := by
    rw [edges,leaveEnds,add_bind,add_bind,count_add,count_add]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) ((cycle_degrees T).2 x) ((cycle_degrees A).2 x))
      ((cycle_degrees B).2 x)
  have act (x : V) : x ∈ leaveEnds E ↔ x ∈ T.walk.support ∨ x ∈ A.walk.support ∨ x ∈ B.walk.support := by
    rw [← count_pos,counts]; split_ifs <;> simp_all
  let X := T.walk.support.toFinset
  let Y := A.walk.support.toFinset
  let Z := B.walk.support.toFinset
  have eq : (leaveEnds E).toFinset = (X ∪ Y) ∪ Z := by
    ext x; simpa [X,Y,Z,or_assoc] using act x
  have size : E.card = X.card + Y.card + Z.card := by
    simp only [edges,card_add,(cycle_degrees T).1,(cycle_degrees A).1,(cycle_degrees B).1,
      X,Y,Z,cycle_support_card]
  have first := Finset.card_union_add_card_inter X Y
  have second := Finset.card_union_add_card_inter (X ∪ Y) Z
  have hit : 0 < (X ∩ Y).card := Finset.card_pos.mpr ⟨z,by simp [X,Y,zt,za]⟩
  refine ⟨by rw [eq]; omega,?_,fun x => by rw [counts]; split_ifs <;> decide,act⟩
  intro connected
  suffices 0 < ((X ∪ Y) ∩ Z).card by rw [eq]; omega
  by_contra! h
  have no (x : V) (hx : x ∈ T.walk.support ∨ x ∈ A.walk.support) : x ∉ B.walk.support := by
    intro b
    have nz : 0 < ((X ∪ Y) ∩ Z).card := Finset.card_pos.mpr ⟨x,by simp [X,Y,Z,hx,b]⟩
    omega
  have step (x y : V) (hxy : s(x,y) ∈ E) : x ∈ B.walk.support ↔ y ∈ B.walk.support := by
    rw [edges,mem_add,mem_add] at hxy
    rcases hxy with (he|he)|he
    · exact iff_of_false (no x (.inl (T.walk.fst_mem_support_of_mem_edges he)))
        (no y (.inl (T.walk.snd_mem_support_of_mem_edges he)))
    · exact iff_of_false (no x (.inr (A.walk.fst_mem_support_of_mem_edges he)))
        (no y (.inr (A.walk.snd_mem_support_of_mem_edges he)))
    · exact iff_of_true (B.walk.fst_mem_support_of_mem_edges he) (B.walk.snd_mem_support_of_mem_edges he)
  have lift {x y : V} (p : leavePath E x y) : x ∈ B.walk.support ↔ y ∈ B.walk.support := by
    induction p with
    | rel a b edge => exact step a b edge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih jh => exact ih.trans jh
  have b := B.walk.start_mem_support
  exact no z (.inl zt) ((lift (connected B.base ((act _).mpr (.inr (.inr b))) z
    ((act _).mpr (.inl zt)))).mp b)

end EvenJoinProof.AlspachSwitch
end

section
/- Four-cycle join. The excess argument uses the same terminal size with parameter A.length+1. -/
namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset AlspachConjecture
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem prepare_meeting_join (P : Family V) (T A B : SimpleGraph.Cycle (completeGraph V))
    (ht : T.length = 4) (ha : 3 ≤ A.length)
    (z : V) (zt : z ∈ T.walk.support) (za : z ∈ A.walk.support)
    (E : Multiset (Sym2 V))
    (edges : E = (T.edges : Multiset _) + (A.edges : Multiset _) + (B.edges : Multiset _))
    (pack : covered P + E ∈ offMatch V) (room : E.card ≤ Fintype.card V + 1) :
    ∃ Q F R, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + F ∈ offMatch V ∧ F.card = 4+A.length+B.length ∧
      (leaveEnds F).toFinset.card < F.card ∧
      (ActiveConnected F → (leaveEnds F).toFinset.card+2 ≤ F.card) ∧
      (∀ x, (leaveEnds F).count x % 2 = 0) ∧ R.card ≤ Fintype.card V-B.length ∧ CoversLeave F R := by
  classical
  obtain ⟨pos,start,even,act⟩ := meeting_start_excess T A B z zt za E edges
  have size : E.card = 4+A.length+B.length := by
    simp only [edges,card_add,(cycle_degrees T).1,(cycle_degrees A).1,(cycle_degrees B).1,ht]
  have sub : (B.edges : Multiset _) ≤ E := by rw [edges]; exact Multiset.le_add_left ..
  by_cases extra : ∃ x ∈ leaveEnds E, x ∉ B.walk.support
  · obtain ⟨x,hx,outside⟩ := extra
    obtain ⟨e,he,xe⟩ := mem_bind.mp hx
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp (Sym2.mem_toMultiset.mp xe)
    have all : E ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le pack)
    have xy : x ≠ y := mem_edgeFinset.mp (mem_of_le all he)
    obtain ⟨R,bd,c⟩ := cover_cycle_with_outside_edge E B sub x y outside he xy.symm
    exact ⟨P,E,R,rfl,pack,size,pos,start,even,bd,c⟩
  push Not at extra
  have eqS : (leaveEnds E).toFinset = B.walk.support.toFinset := by
    ext x
    simpa only [mem_toFinset,List.mem_toFinset] using
      (Iff.intro (extra x) (fun h => (act x).mpr (.inr (.inr h))))
  have card : (leaveEnds E).toFinset.card = B.length := by rw [eqS,cycle_support_card]
  obtain ⟨Q,F,_,len,full,sz,sup,ev,_,_,_,u,v,S,hu,hv,image,du,dv,fs⟩ :=
    split_excess_witness P E pack room (by omega) even Finset.univ
      (fun x => ⟨x,Finset.mem_univ _,.refl _⟩)
  have subF : F ≤ allEdges V := (Multiset.le_add_left _ _).trans (FullOff.le full)
  have conn : ActiveConnected F := spanning_split_connected E F subF B sub u v (extra _ hu)
    (fun h => hv ((act v).mpr (.inr (.inr h)))) S image (fun x hx => by
      have h : x ∈ (leaveEnds F).toFinset := mem_toFinset.mpr hx
      rw [fs,Finset.mem_insert] at h
      exact h.imp_right (fun h => extra _ (mem_toFinset.mp h))) du dv
  let U := (leaveEnds F).toFinset
  let R := insert u Uᶜ
  have activeU : u ∈ leaveEnds F := count_pos.mp (by omega)
  refine ⟨Q,F,R,len,full,sz.trans size,by omega,fun _ => by omega,ev,?_,?_⟩
  · have bd := Finset.card_insert_le u Uᶜ
    rw [Finset.card_compl] at bd
    have maxCard := Finset.card_le_univ U
    change U.card = (leaveEnds E).toFinset.card+1 at sup
    change (insert u Uᶜ).card ≤ _
    omega
  · intro x
    by_cases hx : x ∈ leaveEnds F
    · exact ⟨u,Finset.mem_insert_self ..,conn x hx u activeU⟩
    · exact ⟨x,Finset.mem_insert_of_mem (Finset.mem_compl.mpr (by simpa [U] using hx)),.refl _⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph

private def joinCore (p q : Fin 7) := route p [2,6,3] p + route 5 [q] 4

theorem join_or_relocate {n} (f : Fin 7 ↪ Fin n) (q : Fin 7) (hq : q=0 ∨ q=1)
    (T : List (Fin n)) (nd : T.Nodup) (fresh : ∀ i, f i ∉ T) (P : Family (Fin n))
    (full : covered P + ((joinCore 0 q).map (Sym2.map f) + route (f 4) T (f 5)) ∈ offMatch (Fin n)) :
    (∃ C : Family (Fin n), covered C ∈ offMatch (Fin n) ∧
      C.map SimpleGraph.Cycle.length = (T.length+7) ::ₘ P.map SimpleGraph.Cycle.length) ∨
    (∃ Q : Family (Fin n), Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      covered Q + ((joinCore 1 q).map (Sym2.map f) + route (f 4) T (f 5)) ∈ offMatch (Fin n)) := by
  have outside (i : Fin 7) (h₀ : i ≠ 0) (h₁ : i ≠ 1) : Outside (f 0) (f 1) (f i) :=
    ⟨fun e => h₀ (f.injective e),fun e => h₁ (f.injective e)⟩
  obtain ⟨clear,fixed⟩ := route_avoids_poles T (outside 4 (by decide) (by decide))
    (outside 5 (by decide) (by decide)) (fun t ht => ⟨fun e => fresh 0 (e ▸ ht),fun e => fresh 1 (e ▸ ht)⟩)
  obtain ⟨z,hz,hi,Q,lQ,hQ⟩ := embedded_switch f 0 1 2 (by decide) (joinCore 0 q)
    (by rcases hq with rfl|rfl <;> decide) _ clear fixed P full
  by_cases same : z=3
  · right
    have e : (joinCore 0 q).map (pairSwitch 0 1 2 z) = joinCore 1 q := by
      subst z; rcases hq with rfl|rfl <;> decide
    exact ⟨Q,lQ,e ▸ hQ⟩
  · left
    have possibilities : ∀ q z : Fin 7, (q=0 ∨ q=1) → z ≠ 2 → z ≠ 3 →
        incidence 0 1 z (joinCore 0 q) = 1 →
        (joinCore 0 q).map (pairSwitch 0 1 2 z) = route 5 [0,3,6,2,1] 4 ∨
        (joinCore 0 q).map (pairSwitch 0 1 2 z) = route 5 [1,2,6,3,0] 4 := by decide
    obtain ⟨A,ha,hs,he⟩ : ∃ A : List (Fin 7), (5 :: (A ++ [4])).Nodup ∧ A.length = 5 ∧
        (joinCore 0 q).map (pairSwitch 0 1 2 z) = route 5 A 4 := by
      rcases possibilities q z hq hz same hi with h|h
      · exact ⟨[0,3,6,2,1],by decide,rfl,h⟩
      · exact ⟨[1,2,6,3,0],by decide,rfl,h⟩
    have hn : ((5 :: (A ++ [4])).map f ++ T).Nodup :=
      List.nodup_append.mpr ⟨(List.nodup_map_iff f.injective).mpr ha,nd,
        fun x hx _ ht eq => by
          obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
          exact fresh i (eq ▸ ht)⟩
    obtain ⟨C,hC,eC⟩ := realize_polygon (f 5) (A.map f ++ f 4 :: T) (by simpa using hn) (by simp [hs]; omega)
    refine ⟨C ::ₘ Q,?_,?_⟩
    · rw [he,map_route] at hQ
      simp only [covered,cons_bind] at hQ ⊢
      rw [eC,route_split]
      rw [add_comm]; exact hQ
    · simp [hC,lQ,hs]; omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachTransfer

open AlspachConjecture SimpleGraph Multiset EvenJoinProof.AlspachSwitch

theorem arrange_join {n} (P : Multiset (KCycle n)) (T A : KCycle n)
    (hd : Decomposes (T ::ₘ A ::ₘ P)) (ht : T.length = 4) :
    Realizes n ((4+A.length) ::ₘ lengths P) ∨
    ∃ T' Q, Decomposes (T' ::ₘ A ::ₘ Q) ∧ T'.length = 4 ∧ lengths Q = lengths P ∧
      ∃ z, z ∈ T'.walk.support ∧ z ∈ A.walk.support := by
  by_cases meeting : ∃ z, z ∈ T.walk.support ∧ z ∈ A.walk.support
  · exact Or.inr ⟨T,P,hd,ht,rfl,meeting⟩
  let u := T.base
  let y := A.base
  obtain ⟨D,ndT,_,lt',et,vt⟩ := read_polygon T u T.walk.start_mem_support
  obtain ⟨p,m,q,rfl⟩ : ∃ p m q, D=[p,m,q] := by
    have d3 : D.length = 3 := by omega
    match D with
    | [p,m,q] => exact ⟨p,m,q,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at d3
  obtain ⟨S,ndA,sz,len,ed,va⟩ := read_polygon A y A.walk.start_mem_support
  obtain ⟨i,W,rfl⟩ := List.exists_cons_of_ne_nil (show S ≠ [] by rintro rfl; simp at sz)
  obtain ⟨j,L,hL⟩ := List.exists_cons_of_ne_nil (show W.reverse ≠ [] by simp; rintro rfl; simp at sz)
  have ew : W = L.reverse ++ [j] := by simpa using congrArg List.reverse hL
  subst W
  let R := L.reverse
  have no (k : Fin n) (hk : k ∈ [u,p,m,q]) (hA : k ∈ y :: (i :: (R ++ [j]))) : False :=
    meeting ⟨k,(vt k).mp hk,(va k).mp hA⟩
  have names : [u,y,p,q,i,j,m].Nodup := by
    simp [List.nodup_cons] at ndT ndA ⊢
    simp [R] at no
    grind
  let f : Fin 7 ↪ Fin n := ⟨[u,y,p,q,i,j,m].get,names.injective_get⟩
  have rt : R.Nodup := by simp [List.nodup_cons,List.nodup_append,R] at ndA ⊢; tauto
  have free : ∀ k, f k ∉ R := by
    have nt (k : Fin n) (hk : k ∈ [u,p,m,q]) : k ∉ R := fun h => no _ hk (by simp [h])
    have nA : ∀ k ∈ [y,i,j], k ∉ R := by
      simp [List.nodup_cons,List.nodup_append,R] at ndA ⊢
      grind
    intro k
    have fk : f k ∈ [u,y,p,q,i,j,m] := List.get_mem [u,y,p,q,i,j,m] k
    simp at fk
    grind
  have ea : (A.edges : Multiset _) = route j [y] i + route i R j := by
    rw [ed]
    change route y (i :: (R ++ [j])) y = _
    simp only [route,route_split i j y R [],← singleton_add]
    ac_rfl
  have full := (decomposes_iff_covered _).mp hd
  have input : covered P + ((route (0 : Fin 7) [2,6,3] 0 + route 5 [1] 4).map (Sym2.map f) +
      route (f 4) R (f 5)) ∈ offMatch (Fin n) := by
    rw [Multiset.map_add,map_route,map_route]
    simp only [covered,cons_bind] at full ⊢
    rw [et,ea] at full
    change _ + ((route u [p,m,q] u + route j [y] i) + route i R j) ∈ offMatch _
    convert full using 1
    ac_rfl
  have la : A.length = R.length + 3 := by simp [R] at len ⊢; omega
  obtain h|⟨Q,lQ,moved⟩ := join_or_relocate f 1 (Or.inr rfl) R rt free P input
  · obtain ⟨C,e,l⟩ := h
    exact Or.inl ⟨C,(decomposes_iff_covered _).mpr e,by simpa [la,lengths,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using l⟩
  · obtain ⟨T',lT,eT⟩ := realize_polygon y [p,m,q] (show [y,p,m,q].Nodup by
      simp [List.nodup_cons] at names ⊢; grind) (by simp)
    refine Or.inr ⟨T',Q,(decomposes_iff_covered _).mpr ?_,by simpa using lT,lQ,y,?_,A.walk.start_mem_support⟩
    · change covered Q + ((route (1:Fin 7) [2,6,3] 1 + route 5 [1] 4).map (Sym2.map f) + route i R j) ∈ offMatch _ at moved
      rw [Multiset.map_add,map_route,map_route] at moved
      simp only [covered,cons_bind] at moved ⊢
      rw [eT,ea]
      change _ + ((route y [p,m,q] y + route j [y] i) + route i R j) ∈ offMatch _ at moved
      convert moved using 1
      ac_rfl
    · apply T'.walk.fst_mem_support_of_mem_edges (u := p)
      change s(y,p) ∈ (T'.edges : Multiset (Sym2 (Fin n)))
      simp [eT,route]

theorem join_of_meeting {n}
    (meet : ∀ (Q : Multiset (KCycle n)) (T A : KCycle n) (b : ℕ),
      Decomposes (T ::ₘ A ::ₘ Q) → T.length = 4 → 4+A.length ≤ b → b < n →
      4+A.length+b ≤ n+1 → b ∈ lengths Q →
      (∃ z, z ∈ T.walk.support ∧ z ∈ A.walk.support) →
      Realizes n ((4+A.length) ::ₘ lengths Q)) (r : Multiset ℕ) (a b : ℕ)
    (hab : 4+a ≤ b) (hn : b < n) (room : 4+a+b ≤ n+1)
    (src : Realizes n (4 ::ₘ a ::ₘ b ::ₘ r)) : Realizes n ((4+a) ::ₘ b ::ₘ r) := by
  classical
  obtain ⟨C,hd,lc⟩ := src
  obtain ⟨T,hT,lt',rest⟩ := (map_eq_cons SimpleGraph.Cycle.length C _ _).mpr lc
  obtain ⟨A,hA,la,tail⟩ := (map_eq_cons SimpleGraph.Cycle.length (C.erase T) _ _).mpr rest
  let P := (C.erase T).erase A
  have lp : lengths P = b ::ₘ r := tail
  have dec : Decomposes (T ::ₘ A ::ₘ P) := by
    simpa only [P,cons_erase hA,cons_erase hT] using hd
  obtain yes|⟨T',Q,d,lT,lQ,v⟩ := arrange_join P T A dec lt'
  · simpa [lp,la] using yes
  · have row : lengths Q = b ::ₘ r := lQ.trans lp
    obtain h := meet Q T' A b d lT (by simpa [la] using hab) hn
      (by simpa [la] using room) (row ▸ mem_cons_self ..) v
    simpa [row,la] using h

end EvenJoinProof.AlspachTransfer

namespace EvenJoinProof.AlspachTransfer
open EvenJoinProof.AlspachSwitch AlspachConjecture SimpleGraph Multiset

def OneJunctionCompletion : Prop :=
  ∀ {n m t : ℕ} (Q : Family (Fin n)) (F : Multiset (Sym2 (Fin n))) (z : Fin n),
    covered Q + F ∈ offMatch (Fin n) → F.card = m+t → 6 ≤ t → t ≤ m →
    F.card ≤ n+1 → ¬ ActiveConnected F → (∃ R : Finset (Fin n), R.card < t ∧
      ∀ x ∈ leaveEnds F, ∃ y ∈ R, leavePath F x y) →
    (leaveEnds F).count z = 4 →
    (∀ x, x ≠ z → (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2) →
    (¬ ∃ A B : KCycle n, (A.edges : Multiset _) + (B.edges : Multiset _) = F) →
    Realizes n (t ::ₘ m ::ₘ lengths Q)

def TwoJunctionCompletion : Prop :=
  ∀ {n m t : ℕ} (Q : Family (Fin n)) (F : Multiset (Sym2 (Fin n))) (u v : Fin n),
    covered Q + F ∈ offMatch (Fin n) → F.card = m+t → 6 ≤ t → t ≤ m →
    F.card ≤ n+1 → ActiveConnected F → u ≠ v →
    (leaveEnds F).count u = 4 → (leaveEnds F).count v = 4 →
    (∀ x, x ≠ u → x ≠ v → (leaveEnds F).count x = 0 ∨ (leaveEnds F).count x = 2) →
    Realizes n (t ::ₘ m ::ₘ lengths Q)

theorem join_of_terminal_completions (one : OneJunctionCompletion) (two : TwoJunctionCompletion) :
    EvenJoinProof.AlspachTransfer.JoinStatement := by
  classical
  intro n _ _ r a b _ order bn room src
  apply join_of_meeting _ r a b order bn room src
  intro Q T A b hd ht ord ltBound rm bmem meeting
  obtain ⟨z,zt,za⟩ := meeting
  obtain ⟨B,memB,hB⟩ := Multiset.mem_map.mp bmem
  let P := Q.erase B
  let E := (T.edges : Multiset (Sym2 (Fin n))) + (A.edges : Multiset _) + (B.edges : Multiset _)
  have full : covered (T ::ₘ A ::ₘ B ::ₘ P) ∈ offMatch (Fin n) := by
    simpa only [P,cons_erase memB] using (decomposes_iff_covered _).mp hd
  have pack : covered P + E ∈ offMatch (Fin n) := by
    convert full using 1; simp only [covered,cons_bind,E]; ac_rfl
  have size : E.card = 4+A.length+B.length := by simp only [E,card_add,
    (cycle_degrees T).1,(cycle_degrees A).1,(cycle_degrees B).1,ht]
  change B.length = b at hB
  have lenA : 3 ≤ A.length := A.isCycle.three_le_length
  obtain ⟨P',F,R,ls,fp,fs,pos,st,ev,cap,c⟩ := prepare_meeting_join P T A B ht lenA z zt za E rfl pack
    (by simpa only [size,Fintype.card_fin,hB] using rm)
  obtain ⟨Q',D,l,d,sz,terminal⟩ := terminal_leaves P' F fp (A.length+1) B.length (by omega)
    (by simpa only [fs,Fintype.card_fin,hB] using rm) (by simpa only [Fintype.card_fin,hB] using ltBound)
    pos st ev R cap c
  have names : lengths Q = B.length ::ₘ lengths Q' := by
    have l' : lengths Q' = lengths P := l.trans ls
    rw [l']; simpa only [lengths,P,map_cons] using congrArg (Multiset.map SimpleGraph.Cycle.length) (cons_erase memB).symm
  rw [names]
  rcases terminal with dis|con
  · obtain ⟨disc,⟨S,bd,cv⟩,u,du,other⟩ := dis
    exact one Q' D u d (by omega) (by omega) (by omega) (by omega) disc ⟨S,by omega,cv⟩ du other
      (disconnected_junction_not_two_cycles D u du disc)
  · obtain ⟨conn,u,v,ne,du,dv,other⟩ := con
    exact two Q' D u v d (by omega) (by omega) (by omega) (by omega) conn ne du dv other

end EvenJoinProof.AlspachTransfer
end

section
open SimpleGraph Multiset AlspachConjecture

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachTransfer

structure ChainLink (V : Type*) where
  root : V
  red : List V
  blue : List V

def chainStart {V : Type*} (v : V) : List (ChainLink V) → V
  | [] => v
  | row::_ => row.root

def chainLinks {V : Type*} (v : V) : List (ChainLink V) → Multiset (Sym2 V)
  | [] => 0
  | row::rows =>
    route row.root row.red (chainStart v rows) + route row.root row.blue (chainStart v rows) + chainLinks v rows

def chainVertices {V : Type*} : List (ChainLink V) → Multiset V
  | [] => 0
  | row::rows => {row.root} + (row.red : Multiset V) + (row.blue : Multiset V) + chainVertices rows

def ChainPacking {n : ℕ} (r : Multiset ℕ) (v : Fin n) (rows : List (ChainLink (Fin n)))
    (X Y : List (Fin n)) (C : Family (Fin n)) : Prop :=
  ∃ P : Family (Fin n), lengths P = r ∧ 2 ≤ X.length ∧ 2 ≤ Y.length ∧
    ({v} + chainVertices rows + X + Y + spareVertices C).Nodup ∧
    covered P + (route (chainStart v rows) X (chainStart v rows) + route v Y v +
      chainLinks v rows + covered C) ∈ offMatch (Fin n)

theorem read_disconnected_chain {n t : ℕ} (Q : Family (Fin n)) (D : Multiset (Sym2 (Fin n))) (z : Fin n)
    (pack : covered Q + D ∈ offMatch (Fin n)) (disc : ¬ ActiveConnected D)
    (du : (leaveEnds D).count z = 4) (other : ∀ x, x ≠ z → (leaveEnds D).count x = 0 ∨ (leaveEnds D).count x = 2)
    (cover : ∃ T : Finset (Fin n), T.card < t ∧ ∀ x ∈ leaveEnds D, ∃ y ∈ T, leavePath D x y) :
    ∃ X Y C, ChainPacking (lengths Q) z [] X Y C ∧ C ≠ 0 ∧ C.card+2 ≤ t ∧
      D.card = (X.length+1)+(Y.length+1)+(lengths C).sum := by
  have sub : D ≤ allEdges (Fin n) := (Multiset.le_add_left _ _).trans (FullOff.le pack)
  obtain ⟨A,B,C,eq,za,zb,only,off,low⟩ := one_junction_cycles D sub z du other
  obtain ⟨X,nX,sX,lX,eX,hX⟩ := read_polygon A z za
  obtain ⟨Y,nY,sY,lY,eY,hY⟩ := read_polygon B z zb
  have sum : (A.edges : Multiset (Sym2 (Fin n))) + (B.edges : Multiset _) + covered C = D := by
    simpa only [covered,cons_bind,add_assoc] using eq
  have nonempty : C ≠ 0 := by
    rintro rfl
    exact disconnected_junction_not_two_cycles D z du disc ⟨A,B,by simpa only [covered,zero_bind,add_zero] using sum⟩
  obtain ⟨T,bt,ct⟩ := cover
  have bound := detached_cycles_bound A B C D eq off low T ct
  have nxy : (z :: (X++Y)).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨by simp only [List.mem_append,not_or]; exact ⟨(List.nodup_cons.mp nX).1,(List.nodup_cons.mp nY).1⟩,?_⟩
    apply List.nodup_append.mpr
    refine ⟨(List.nodup_cons.mp nX).2,(List.nodup_cons.mp nY).2,?_⟩
    intro i hi j hj h; subst j
    have iz := only i ((hX _).mp (List.mem_cons_of_mem _ hi)) ((hY _).mp (List.mem_cons_of_mem _ hj))
    exact (List.nodup_cons.mp nX).1 (iz ▸ hi)
  have nc : (spareVertices C).Nodup := nodup_iff_count_le_one.mpr (fun x => by
    have h := low x; rw [spare_degrees] at h; omega)
  have core : ({z}+(X : Multiset (Fin n))+Y : Multiset (Fin n)).Nodup := by
    change (((z :: (X++Y) : List (Fin n)) : Multiset (Fin n))).Nodup at nxy
    simpa only [←Multiset.cons_coe,←Multiset.coe_add,←singleton_add,add_assoc] using nxy
  have sep : Disjoint ({z}+(X : Multiset (Fin n))+Y : Multiset (Fin n)) (spareVertices C) := by
    apply Multiset.disjoint_left.mpr
    intro x hx hs
    have pos := count_pos.mpr hs
    have zero : (leaveEnds (covered C)).count x=0 := by
      apply off x
      simp only [mem_add,mem_singleton,Multiset.mem_coe] at hx
      rcases hx with (rfl|hx)|hy
      · exact .inl za
      · exact .inl ((hX _).mp (List.mem_cons_of_mem _ hx))
      · exact .inr ((hY _).mp (List.mem_cons_of_mem _ hy))
    rw [spare_degrees] at zero; omega
  have card (R : Family (Fin n)) : (covered R).card = (lengths R).sum := by
    induction R using Multiset.induction_on with
    | empty => simp [covered,lengths]
    | cons A R ih =>
      change ((A ::ₘ R).bind _).card = ((A ::ₘ R).map _).sum
      rw [cons_bind,card_add,(cycle_degrees A).1,map_cons,sum_cons]
      exact congrArg (A.length+·) ih
  refine ⟨X,Y,C,⟨Q,rfl,sX,sY,?_,?_⟩,nonempty,by omega,?_⟩
  · simpa only [chainVertices,add_zero] using (nodup_add.mpr ⟨core,nc,sep⟩)
  · simpa only [chainStart,chainLinks,add_zero,←eX,←eY,sum] using pack
  · have h := congrArg Multiset.card sum
    simpa only [card_add,(cycle_degrees A).1,(cycle_degrees B).1,lX,lY,card] using h.symm

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachTransfer

theorem chainStart_mem {V} (v : V) (rows : List (ChainLink V)) :
    chainStart v rows ∈ {v} + chainVertices rows := by
  cases rows <;> simp [chainStart,chainVertices]

theorem chain_links_support {V} [DecidableEq V] (v x : V) (rows : List (ChainLink V))
    (off : x ∉ {v}+chainVertices rows) : x ∉ leaveEnds (chainLinks v rows) := by
  induction rows with
  | nil => simp [chainLinks,leaveEnds]
  | cons l R ih =>
    have sep : x≠v ∧ x≠l.root ∧ x∉l.red ∧ x∉l.blue ∧ x∉chainVertices R := by
      simpa [chainVertices,not_or,and_assoc] using off
    have nr : x ∉ {v}+chainVertices R := by simp [sep]
    have nz : x ≠ chainStart v R := by rintro rfl; exact nr (chainStart_mem ..)
    have routeOff (X : List V) (hx : x ∉ X) : x ∉ leaveEnds (route l.root X (chainStart v R)) := by
      rw [route_ends]; simp [sep.2.1,nz,hx]
    have red := routeOff l.red sep.2.2.1
    have blue := routeOff l.blue sep.2.2.2.1
    simpa only [chainLinks,leaveEnds,add_bind,mem_add,not_or] using And.intro (And.intro red blue) (ih nr)

theorem spare_word {n} (S : KCycle n) (C : Family (Fin n)) :
    ∃ y b J c, spareVertices (S ::ₘ C) = ({y}+(b::(J++[c]) : List (Fin n)) : Multiset (Fin n)) + spareVertices C ∧
      (S.edges : Multiset (Sym2 (Fin n))) = route y (b::(J++[c])) y ∧ S.length=J.length+3 := by
  obtain ⟨W,nd,sz,len,eq,mem⟩ := read_polygon S S.base S.walk.start_mem_support
  obtain ⟨b,K,rfl⟩ := List.exists_cons_of_ne_nil (show W ≠ [] by rintro rfl; simp at sz)
  obtain ⟨c,L,lc⟩ := List.exists_cons_of_ne_nil (show K.reverse≠[] by simp; rintro rfl; simp at sz)
  have k : K=L.reverse++[c] := by simpa using congrArg List.reverse lc
  subst K
  have sets : S.walk.support.toFinset=(S.base::b::(L.reverse++[c])).toFinset :=
    Finset.ext (fun x => by simpa only [List.mem_toFinset] using (mem x).symm)
  refine ⟨S.base,b,L.reverse,c,?_,eq,by simp at len ⊢; omega⟩
  rw [spareVertices,cons_bind,sets,List.toFinset_val,nd.dedup]
  simp only [spareVertices,←Multiset.cons_coe,singleton_add]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

theorem absorb_with_lengths {n} {r : Multiset ℕ} {v : Fin n} {rows : List (ChainLink (Fin n))}
    {X Y : List (Fin n)} {S : KCycle n} {C : Family (Fin n)}
    (source : ChainPacking r v rows X Y (S ::ₘ C))
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (sizes : X.length+1=i+j) :
    (∃ W, W.length+1=X.length+1+S.length ∧ ChainPacking r v rows W Y C) ∨
    (∃ row W, row.red.length+1=i ∧ row.blue.length+1=j ∧ W.length+1=S.length ∧ ChainPacking r v (row::rows) W Y C) := by
  classical
  obtain ⟨P,len,xl,yl,nd,full⟩ := source
  obtain ⟨y,b,J,c,vs,edges,ls⟩ := spare_word S C
  let Z := b::(J++[c])
  let u := chainStart v rows
  let R : Multiset (Fin n) := {v}+chainVertices rows
  let kept := R+Y+spareVertices C
  let moved := (X : Multiset (Fin n))+{y}+Z
  have unique : (kept+moved).Nodup := by
    rw [vs] at nd
    convert nd using 1; unfold kept moved R Z; ac_rfl
  obtain ⟨rest,eq⟩ := exists_cons_of_mem (show u ∈ kept by
    have h := chainStart_mem v rows
    exact mem_add.mpr (.inl (mem_add.mpr (.inl h))))
  have named : (u::y::(X++Z)).Nodup := by
    change (((u::y::(X++Z)):List (Fin n)):Multiset (Fin n)).Nodup
    apply Multiset.nodup_of_le (Multiset.le_add_right _ rest)
    convert unique using 1; simp only [eq,moved,←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
  let tail := route v Y v + chainLinks v rows + covered C
  have avoid (w : Fin n) (hw : w ∈ X++Z) : w ∉ leaveEnds tail := by
    have wm : w ∈ moved := by simp at hw; simp [moved]; tauto
    have no : w ∉ kept := fun h => Multiset.disjoint_left.mp (nodup_add.mp unique).2.2 h wm
    have sep : w ∉ R ∧ w ∉ Y ∧ w ∉ spareVertices C := by simpa [kept,not_or,and_assoc] using no
    have nv : w ≠ v := fun e => sep.1 (by simp [R,e])
    have noLoop : w ∉ leaveEnds (route v Y v) := by rw [route_ends]; simp [nv,sep.2.1]
    have nc : w ∉ leaveEnds (covered C) := count_eq_zero.mp (by rw [spare_degrees,count_eq_zero.mpr sep.2.2])
    simpa only [tail,leaveEnds,add_bind,mem_add,not_or] using And.intro (And.intro noLoop (chain_links_support v w rows sep.1)) nc
  obtain ⟨Q,lQ,out⟩ := absorb_marked_loop P u y X Z tail named avoid (by
    convert full using 1; simp only [u,Z,tail,covered,cons_bind,edges]; ac_rfl) i j hi hj sizes xl (by simp [Z])
  rcases out with ⟨W,e,win⟩|⟨x,I,K,W,li,lk,lw,sub,win⟩
  · have card := congrArg Multiset.card e
    simp only [card_add,coe_card,card_singleton] at card
    have zlen : Z.length+1=S.length := by simp [Z,ls]
    refine .inl ⟨W,by omega,Q,lQ.trans len,by omega,yl,?_,?_⟩
    · convert unique using 1; rw [e]; unfold kept moved R; ac_rfl
    · convert win using 1; unfold tail u; ac_rfl
  · refine .inr ⟨⟨x,I,K⟩,W,li,lk,by simp [lw,Z,ls],Q,lQ.trans len,by simp [lw,Z],yl,?_,?_⟩
    · apply Multiset.nodup_of_le _ unique
      calc _ = kept + ({x}+(I : Multiset (Fin n))+K+W) := by unfold kept R; simp only [chainVertices]; ac_rfl
           _ ≤ _ := add_le_add le_rfl sub
    · convert win using 1; simp only [chainLinks,chainStart,u,tail]; ac_rfl

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

def chainColorWord {V} (pick : ChainLink V → List V) (rows : List (ChainLink V)) : List V :=
  rows.flatMap (fun row => row.root :: pick row)

theorem chain_words_sub {V} (rows : List (ChainLink V)) :
    ((chainColorWord ChainLink.red rows : List V) : Multiset V) ≤ chainVertices rows ∧
    ((chainColorWord ChainLink.blue rows : List V) : Multiset V) ≤ chainVertices rows := by
  induction rows with
  | nil => simp [chainColorWord,chainVertices]
  | cons row rest ih =>
    simp only [chainColorWord,List.flatMap_cons,←Multiset.coe_add,←Multiset.cons_coe,←singleton_add,chainVertices]
    change _ + ((chainColorWord ChainLink.red rest : List V) : Multiset V) ≤ _ ∧
           _ + ((chainColorWord ChainLink.blue rest : List V) : Multiset V) ≤ _
    constructor
    · exact add_le_add (Multiset.le_add_right _ _) ih.1
    · exact add_le_add (by rw [add_right_comm]; exact Multiset.le_add_right _ _) ih.2

theorem chain_corridor {V} (v : V) (rows : List (ChainLink V)) (nonempty : rows ≠ []) :
    ∃ E F : List V, chainColorWord ChainLink.red rows = chainStart v rows :: E ∧
      chainColorWord ChainLink.blue rows = chainStart v rows :: F ∧
      chainLinks v rows = route (chainStart v rows) E v + route (chainStart v rows) F v := by
  induction rows with
  | nil => contradiction
  | cons row rest ih =>
    cases rest with
    | nil => exact ⟨row.red,row.blue,by simp [chainColorWord,chainStart],by simp [chainColorWord,chainStart],
        by simp [chainLinks,chainStart]⟩
    | cons next tail =>
      obtain ⟨E,F,red,blue,sub⟩ := ih (by simp)
      refine ⟨row.red++next.root::E,row.blue++next.root::F,?_,?_,?_⟩
      · change row.root :: (row.red ++ chainColorWord ChainLink.red (next::tail)) = _
        rw [red]; rfl
      · change row.root :: (row.blue ++ chainColorWord ChainLink.blue (next::tail)) = _
        rw [blue]; rfl
      · change _ + chainLinks v (next :: tail) = _
        rw [sub,route_split,route_split]
        dsimp only [chainStart]; ac_rfl

private theorem chainCorridor_route_size {V} (u v : V) (X : List V) : (route u X v).card = X.length+1 := by
  induction X generalizing u with
  | nil => simp [route]
  | cons a X ih => simp [route,ih]

theorem chain_edge_size {V} (v : V) (rows : List (ChainLink V)) :
    (chainLinks v rows).card = (chainColorWord ChainLink.red rows).length +
      (chainColorWord ChainLink.blue rows).length := by
  by_cases h : rows=[]
  · subst rows; simp [chainLinks,chainColorWord]
  · obtain ⟨R,B,a,b,d⟩ := chain_corridor v rows h
    simp only [a,b,d,card_add,chainCorridor_route_size,List.length_cons]

theorem chain_vertex_size {V} (rows : List (ChainLink V)) :
    (chainVertices rows).card + rows.length = (chainColorWord ChainLink.red rows).length +
      (chainColorWord ChainLink.blue rows).length := by
  induction rows with
  | nil => simp [chainVertices,chainColorWord]
  | cons a R ih =>
    simp only [chainVertices,chainColorWord,List.flatMap_cons,List.length_append,List.length_cons,
      card_add,card_singleton,coe_card] at ih ⊢
    omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset

theorem end_loop_cuts (p q e f t m : ℕ) (lp : 3 ≤ p) (lq : 3 ≤ q)
    (total : p+q+e+f=t+m) (small : e+2 ≤ t) (large : f+2 ≤ m) :
    ∃ a b c d, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a+b=p ∧ c+d=q ∧ e+a+d=t ∧ f+b+c=m := by
  let a := max 1 (t-e-(q-1))
  let d := t-e-a
  exact ⟨a,p-a,q-d,d,by dsimp [a,d]; omega⟩

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachTransfer

theorem close_end_loops {n m t : ℕ} (P : Family (Fin n)) (u v : Fin n) (X Y E F : List (Fin n))
    (ndE : ({u}+{v}+X+Y+E : Multiset (Fin n)).Nodup)
    (ndF : ({u}+{v}+X+Y+F : Multiset (Fin n)).Nodup)
    (p3 : 2 ≤ X.length) (q3 : 2 ≤ Y.length) (ht : 6 ≤ t) (order : t ≤ m)
    (capE : E.length+3 ≤ t) (capF : F.length+3 ≤ m)
    (total : (X.length+1)+(Y.length+1)+(E.length+1)+(F.length+1)=t+m)
    (full : covered P+(route u X u+route v Y v+(route u E v+route u F v)) ∈ offMatch (Fin n)) :
    Realizes n (t ::ₘ m ::ₘ lengths P) ∨
      ∃ (Q : Family (Fin n)) (Z W : List (Fin n)), lengths Q=lengths P ∧
        (Z : Multiset (Fin n))+W=(X : Multiset (Fin n))+Y ∧
        covered Q+(route u Z v+route u W v+(route u E v+route u F v)) ∈ offMatch (Fin n) := by
  classical
  obtain ⟨a,b,c,d,pa,pb,pc,pd,ab,cd,small,large⟩ := end_loop_cuts (X.length+1) (Y.length+1)
    (E.length+1) (F.length+1) t m (by omega) (by omega) total (by omega) (by omega)
  have named : (u::v::(X++Y)).Nodup := by
    change (((u::v::(X++Y)):List (Fin n)):Multiset (Fin n)).Nodup
    apply Multiset.nodup_of_le (Multiset.le_add_right _ (E : Multiset (Fin n)))
    convert ndE using 1; simp only [←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
  have no (D : List (Fin n)) (nd : ({u}+{v}+X+Y+D : Multiset (Fin n)).Nodup)
      (w : Fin n) (mem : w ∈ X++Y) : w ∉ leaveEnds (route u D v) := by
    have h : w ∈ {u}+{v}+(X : Multiset (Fin n))+(Y : Multiset (Fin n)) := by
      simp at mem ⊢; tauto
    have hd := Multiset.disjoint_left.mp (nodup_add.mp nd).2.2 h
    have hdu : w ≠ u := fun eq => (List.nodup_cons.mp named).1 (List.mem_cons_of_mem v (eq ▸ mem))
    have hdv : w ≠ v := fun eq => (List.nodup_cons.mp (List.nodup_cons.mp named).2).1 (eq ▸ mem)
    have hd' : w ∉ D := hd
    rw [route_ends]; simp [hdu,hdv,hd']
  obtain ⟨Q,I,K,J,H,x,y,len,hX,hY,li,lk,lj,lh,out⟩ := switch_cut_loops P u v X Y _ named
    (fun w h => by simpa only [leaveEnds,add_bind,mem_add,not_or] using ⟨no E ndE w h,no F ndF w h⟩)
    full a b c d ⟨pa,pb,pc,pd⟩ (by omega) (by omega) ab.symm cd.symm
  subst X; subst Y
  have complete (w z : Fin n) (ww : w=x ∨ w=y) (zz : z=x ∨ z=y)
      (row : covered Q+(route w I u+route z K u+route z J v+route w H v+(route u E v+route u F v)) ∈ offMatch (Fin n)) :
      Realizes n (t ::ₘ m ::ₘ lengths P) := by
    have nd1 : ({u}+{v}+cutWord I w H+E : Multiset (Fin n)).Nodup := by
      rcases ww with rfl|rfl
      all_goals first
        | (apply Multiset.nodup_of_le (Multiset.le_add_right _ ({y}+K+J : Multiset (Fin n))); convert ndE using 1; simp only [coe_cut]; ac_rfl)
        | (apply Multiset.nodup_of_le (Multiset.le_add_right _ ({x}+K+J : Multiset (Fin n))); convert ndE using 1; simp only [coe_cut]; ac_rfl)
    have nd2 : ({u}+{v}+cutWord K z J+F : Multiset (Fin n)).Nodup := by
      rcases zz with rfl|rfl
      all_goals first
        | (apply Multiset.nodup_of_le (Multiset.le_add_right _ ({y}+I+H : Multiset (Fin n))); convert ndF using 1; simp only [coe_cut]; ac_rfl)
        | (apply Multiset.nodup_of_le (Multiset.le_add_right _ ({x}+I+H : Multiset (Fin n))); convert ndF using 1; simp only [coe_cut]; ac_rfl)
    have ss : (cutWord I w H).length+E.length+2=t := by simp [cutWord]; omega
    have ls : (cutWord K z J).length+F.length+2=m := by simp [cutWord]; omega
    obtain ⟨A,la,ea⟩ := read_two_routes u v _ E nd1 (by omega)
    obtain ⟨B,lb,eb⟩ := read_two_routes u v _ F nd2 (by omega)
    refine ⟨A ::ₘ B ::ₘ Q,(decomposes_iff_covered _).mpr ?_,?_⟩
    · convert row using 1; simp only [covered,cons_bind,ea,eb,cut_route]; ac_rfl
    · simp only [lengths,map_cons]; rw [la,lb,ss,ls,len]
  rcases out with h|h|h
  · exact .inl (complete y y (.inr rfl) (.inr rfl) h)
  · refine .inr ⟨Q,cutWord I x J,cutWord K y H,len,?_,?_⟩
    · simp only [coe_cut]; ac_rfl
    · convert h using 1; rw [cut_route,cut_route]; ac_rfl
  · exact .inl (complete x y (.inl rfl) (.inr rfl) h)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset

def armLengths (p q e f : ℕ) : Multiset ℕ := {p} + {q} + {e} + {f}

structure JunctionMoves (m t : ℕ) (G : Prop) (T : Multiset ℕ → Prop) (L : ℕ → ℕ → ℕ → ℕ → Prop) : Prop where
  readout : ∀ p q e f, T (armLengths p q e f) → p+q=t → e+f=m → G
  slide : ∀ p q e f, 2 ≤ e → T (armLengths p q e f) →
    T (armLengths (p+1) q (e-1) f) ∨ T (armLengths p (q+1) (e-1) f) ∨ T (armLengths p q (e-1) (f+1))
  slideLoop : ∀ p q e f, 2 ≤ e → L p q e f →
    L (p+1) q (e-1) f ∨ L p q (e-1) (f+1)
  swapLoops : ∀ p q e f, L p q e f → L q p e f
  swapLinks : ∀ p q e f, L p q e f → L p q f e
  cutPaths : ∀ a b c d e f, 0 < a → 0 < b → 0 < c → 0 < d →
    (a ≠ 1 ∨ c ≠ 1) → (b ≠ 1 ∨ d ≠ 1) → e+a+d=t → f+b+c=m →
    T (armLengths (a+b) (c+d) e f) → G ∨ L (a+c) (b+d) e f
  cutLoops : ∀ a b c d e f, 0 < a → 0 < b → 0 < c → 0 < d →
    e+a+d=t → f+b+c=m → L (a+b) (c+d) e f → G ∨ T (armLengths (a+c) (b+d) e f)

variable {m t : ℕ} {G : Prop} {T : Multiset ℕ → Prop} {L : ℕ → ℕ → ℕ → ℕ → Prop}

private theorem interpolate_pair (M : JunctionMoves m t G T L) (p q e f : ℕ)
    (H : T (armLengths p q e f)) (pos : 0 < p ∧ 0 < q ∧ 0 < e ∧ 0 < f)
    (total : p+q+e+f=t+m) (small : p+q ≤ t) (cross : t ≤ p+e) : G := by
  by_cases done : p+q=t
  · exact M.readout _ _ _ _ H done (by omega)
  by_cases fin : p+e=t
  · apply M.readout p e q f _ fin (by omega)
    convert H using 1; unfold armLengths; ac_rfl
  rcases M.slide p q e f (by omega) H with h|h|h
  · exact interpolate_pair M _ _ _ _ h (by omega) (by omega) (by omega) (by omega)
  · exact interpolate_pair M _ _ _ _ h (by omega) (by omega) (by omega) (by omega)
  · exact interpolate_pair M _ _ _ _ h (by omega) (by omega) (by omega) (by omega)
termination_by (t-(p+q),p+e-t)
decreasing_by all_goals decreasing_trivial

private theorem small_pair (M : JunctionMoves m t G T L) (order : t ≤ m) (p q e f : ℕ)
    (H : T (armLengths p q e f)) (pos : 0 < p ∧ 0 < q ∧ 0 < e ∧ 0 < f)
    (total : p+q+e+f=t+m) (small : p+q ≤ t) : G := by
  by_cases cross : t ≤ p+e
  · exact interpolate_pair M _ _ _ _ H pos total small cross
  apply interpolate_pair M q p f e _ (by omega) (by omega) (by omega) (by omega)
  convert H using 1; unfold armLengths; ac_rfl

private theorem unit_link (M : JunctionMoves m t G T L) (lo : 6 ≤ t) (order : t ≤ m)
    (p q f : ℕ) (H : T (armLengths p q 1 f)) (pos : 0 < p ∧ 0 < q ∧ 0 < f)
    (total : p+q+1+f=t+m) : G := by
  by_cases short : 1+q ≤ t
  · apply small_pair M order 1 q p f _ (by omega) (by omega) short
    convert H using 1; unfold armLengths; ac_rfl
  by_cases small : 1+p ≤ t
  · apply small_pair M order 1 p q f _ (by omega) (by omega) small
    convert H using 1; unfold armLengths; ac_rfl
  let c := q-(t-2)
  let b := p-1
  have TH : T (armLengths (1+b) (c+(t-2)) 1 f) := by
    rwa [show 1+b=p by dsimp [b]; omega,show c+(t-2)=q by dsimp [c]; omega]
  rcases M.cutPaths 1 b c (t-2) 1 f (by omega) (by dsimp [b]; omega) (by dsimp [c]; omega)
      (by omega) (by dsimp [c]; omega) (by omega) (by omega) (by dsimp [b,c]; omega) TH with g|loops
  · exact g
  let s := 1+c
  let l := b+(t-2)
  let d := min (t-2) (s-1)
  let i := t-1-d
  have bounds : 3 ≤ s ∧ t ≤ l ∧ 1 ≤ d ∧ d < s ∧ 1 ≤ i ∧ i < l ∧ i+(s-d) < q := by
    dsimp [s,l,d,i,c,b]; omega
  have LH : L (i+(l-i)) ((s-d)+d) 1 f := by
    rw [show i+(l-i)=l by omega,show (s-d)+d=s by omega]
    exact M.swapLoops _ _ _ _ loops
  rcases M.cutLoops i (l-i) (s-d) d 1 f (by omega) (by omega) (by omega) (by omega)
    (by dsimp [i]; omega) (by dsimp [s,l,i,b,c] at *; omega) LH with g|next
  · exact g
  · apply unit_link M lo order (l-i+d) (i+(s-d)) f _ (by omega) (by dsimp [s,l,b,c] at *; omega)
    convert next using 1; unfold armLengths; ac_rfl
termination_by q
decreasing_by omega

theorem finish_four_paths (M : JunctionMoves m t G T L) (lo : 6 ≤ t) (order : t ≤ m)
    (p q e f : ℕ) (H : T (armLengths p q e f)) (pos : 0 < p ∧ 0 < q ∧ 0 < e ∧ 0 < f)
    (total : p+q+e+f=t+m) : G := by
  by_cases one : e=1
  · subst e; exact unit_link M lo order p q f H (by omega) total
  rcases M.slide p q e f (by omega) H with h|h|h
  all_goals exact finish_four_paths M lo order _ _ _ _ h (by omega) (by omega)
termination_by e
decreasing_by all_goals omega

private theorem fit_second_link (M : JunctionMoves m t G T L) (lo : 6 ≤ t) (order : t ≤ m)
    (p q e f : ℕ) (H : L p q e f) (pos : 3 ≤ p ∧ 3 ≤ q ∧ 0 < e ∧ 0 < f)
    (total : p+q+e+f=t+m) (first : e+2 ≤ t) : G := by
  by_cases fit : f+2 ≤ m
  · let i := max 1 (t-e-(q-1))
    let d := t-e-i
    have bounds : 0 < i ∧ i < p ∧ 0 < d ∧ d < q := by dsimp [d,i]; omega
    have LH : L (i+(p-i)) ((q-d)+d) e f := by
      rwa [show i+(p-i)=p by omega,show (q-d)+d=q by omega]
    rcases M.cutLoops i (p-i) (q-d) d e f (by omega) (by omega) (by omega) (by omega)
        (by dsimp [d,i]; omega) (by dsimp [d,i]; omega) LH with g|paths
    · exact g
    · exact finish_four_paths M lo order _ _ _ _ paths (by omega) (by omega)
  rcases M.slideLoop p q f e (by omega) (M.swapLinks _ _ _ _ H) with h|h
  all_goals exact fit_second_link M lo order _ _ _ _ (M.swapLinks _ _ _ _ h) (by omega) (by omega) (by omega)
termination_by f
decreasing_by all_goals omega

theorem finish_two_loops (M : JunctionMoves m t G T L) (lo : 6 ≤ t) (order : t ≤ m)
    (p q e f : ℕ) (H : L p q e f) (pos : 3 ≤ p ∧ 3 ≤ q ∧ 0 < e ∧ 0 < f)
    (total : p+q+e+f=t+m) : G := by
  by_cases fit : e+2 ≤ t
  · exact fit_second_link M lo order p q e f H pos total fit
  rcases M.slideLoop p q e f (by omega) H with h|h
  all_goals exact finish_two_loops M lo order _ _ _ _ h (by omega) (by omega)
termination_by e
decreasing_by all_goals omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def ParallelPaths {n : ℕ} (r sizes : Multiset ℕ) : Prop :=
  ∃ (P : Family (Fin n)) (u v : Fin n) (Z : Multiset (List (Fin n))), lengths P=r ∧
    ({u}+{v}+Z.bind (fun s => (s : Multiset (Fin n)))).Nodup ∧
    Z.map (fun s => s.length+1)=sizes ∧ covered P + Z.bind (fun s => route u s v) ∈ offMatch (Fin n)

theorem parallel_iff_shape {n p q e f} {r : Multiset ℕ} :
    ParallelPaths (n := n) r (armLengths p q e f) ↔ JunctionShape (n := n) false r p q e f := by
  constructor
  · rintro ⟨P,u,v,Z,len,nd,sz,full⟩
    let size := fun s : List (Fin n) => s.length+1
    have eq : Z.map size = p ::ₘ q ::ₘ e ::ₘ f ::ₘ 0 := by
      convert sz using 1; simp only [armLengths,←singleton_add,add_zero]; ac_rfl
    classical
    obtain ⟨X,hX,sX,r₁⟩ := (map_eq_cons size Z _ _).mpr eq
    obtain ⟨Y,hY,sY,r₂⟩ := (map_eq_cons size _ _ _).mpr r₁
    obtain ⟨E,hE,sE,r₃⟩ := (map_eq_cons size _ _ _).mpr r₂
    obtain ⟨F,hF,sF,r₄⟩ := (map_eq_cons size _ _ _).mpr r₃
    have z : (((Z.erase X).erase Y).erase E).erase F = 0 := map_eq_zero.mp r₄
    have all : X ::ₘ Y ::ₘ E ::ₘ F ::ₘ 0 = Z := by
      rw [←z,cons_erase hF,cons_erase hE,cons_erase hY,cons_erase hX]
    rw [←all] at nd full
    simp only [cons_bind,zero_bind,add_zero] at nd full
    refine ⟨P,u,v,X,Y,E,F,len,?_,sX,sY,sE,sF,?_⟩
    · convert nd using 1; ac_rfl
    · convert full using 1; simp only [Bool.false_eq_true,if_false]; ac_rfl
  · rintro ⟨P,u,v,X,Y,E,F,len,nd,sX,sY,sE,sF,full⟩
    refine ⟨P,u,v,X ::ₘ Y ::ₘ E ::ₘ F ::ₘ 0,len,?_,?_,?_⟩
    · simp only [cons_bind,zero_bind,add_zero]; convert nd using 1; ac_rfl
    · simp only [map_cons,map_zero,sX,sY,sE,sF]; simp only [armLengths,←singleton_add,add_zero]; ac_rfl
    · simp only [cons_bind,zero_bind,add_zero]
      convert full using 1; simp only [Bool.false_eq_true,if_false]; ac_rfl

theorem read_parallel {n p q e f t m} {r : Multiset ℕ}
    (H : ParallelPaths (n := n) r (armLengths p q e f))
    (small : p+q=t) (large : e+f=m) (ht : 3 ≤ t) (hm : 3 ≤ m) :
    Realizes n (t ::ₘ m ::ₘ r) := by
  obtain ⟨P,u,v,X,Y,E,F,len,nd,sX,sY,sE,sF,full⟩ := parallel_iff_shape.mp H
  obtain ⟨A,la,ea⟩ := read_two_routes u v X Y (Multiset.nodup_of_le
    ((Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)) nd) (by omega)
  have nEF : ({u}+{v}+E+F : Multiset (Fin n)).Nodup := by
    apply Multiset.nodup_of_le (Multiset.le_add_right _ ((X : Multiset (Fin n))+(Y : Multiset (Fin n))))
    convert nd using 1; ac_rfl
  obtain ⟨B,lb,eb⟩ := read_two_routes u v E F nEF (by omega)
  refine ⟨A ::ₘ B ::ₘ P,(decomposes_iff_covered _).mpr ?_,?_⟩
  · convert full using 1; simp only [covered,cons_bind,ea,eb,Bool.false_eq_true,if_false]; ac_rfl
  · simp only [lengths,map_cons] at len ⊢; rw [len,show A.length=t by omega,show B.length=m by omega]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V] [Fintype V]

def pins3 (u x y z : V) : Multiset (Sym2 V) := {s(u,x)}+{s(u,y)}+{s(u,z)}

theorem slide_three_pins (P : Family V) (u v x y z : V) (tail : Multiset (Sym2 V))
    (pack : covered P + (pins3 u x y z + tail) ∈ offMatch V)
    (tail_u : ∀ t, s(u,t) ∈ tail → t=v)
    (gap : (leaveEnds (pins3 u x y z+tail)).count v < (leaveEnds (pins3 u x y z+tail)).count u) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      ((covered Q + ({s(u,x)}+{s(v,y)}+{s(v,z)}+tail) ∈ offMatch V) ∨
       (covered Q + ({s(v,x)}+{s(u,y)}+{s(v,z)}+tail) ∈ offMatch V) ∨
       (covered Q + ({s(v,x)}+{s(v,y)}+{s(u,z)}+tail) ∈ offMatch V)) := by
  classical
  obtain ⟨Q,R,w,s,ws,ow,os,hD,len,full,_⟩ := transfer_incident_pair P _ pack u v gap
  have options (i : V) (out : Outside u v i) (h : s(u,i) ∈ pins3 u x y z+tail) :
      i=x ∨ i=y ∨ i=z := by
    rcases mem_add.mp h with h|h
    · simpa [pins3,or_assoc,out.1] using h
    · exact False.elim (out.2 (tail_u i h))
  have wopt := options w ow (hD ▸ mem_cons_self ..)
  have sopt := options s os (hD ▸ mem_cons_of_mem (mem_cons_self ..))
  have rest (i : V) (eq : pins3 u x y z = {s(u,w)}+{s(u,s)}+{s(u,i)}) : R = {s(u,i)}+tail := by
    rw [eq] at hD
    apply add_left_cancel (a := ({s(u,w)}+{s(u,s)} : Multiset (Sym2 V)))
    rw [← add_assoc,hD,←singleton_add,←singleton_add]; ac_rfl
  refine ⟨Q,len,?_⟩
  rcases wopt with rfl|rfl|rfl <;> rcases sopt with rfl|rfl|rfl
  all_goals first
    | contradiction
    | (left; rw [rest x (by unfold pins3; ac_rfl),←singleton_add,←singleton_add] at full; convert full using 1; ac_rfl)
    | (right; left; rw [rest y (by unfold pins3; ac_rfl),←singleton_add,←singleton_add] at full; convert full using 1; ac_rfl)
    | (right; right; rw [rest z (by unfold pins3; ac_rfl),←singleton_add,←singleton_add] at full; convert full using 1; ac_rfl)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

variable {V : Type*} [DecidableEq V]

theorem count_route (u v w : V) (X : List V) :
    (leaveEnds (route u X v)).count w =
      (if w=u then 1 else 0)+(if w=v then 1 else 0)+2*(X : Multiset V).count w := by
  rw [route_ends]; simp only [count_cons,count_add]; split_ifs <;> omega

theorem root_free (w t : V) (X : List V) (ne : w ≠ t) (off : w ∉ X) :
    (leaveEnds (rootOf t X)).count w = 0 := by
  cases X with
  | nil => simp [rootOf,leaveEnds]
  | cons a A =>
    simp only [List.mem_cons,not_or] at off
    rw [rootOf,count_route]
    simp [off.1,off.2,ne]

theorem slide_with_tail [Fintype V] (P : Family V) (u x i j k : V) (D : Multiset (Sym2 V))
    (ne : u ≠ x) (off : x ≠ i ∧ x ≠ j ∧ x ≠ k)
    (du : (leaveEnds D).count u=0) (dx : (leaveEnds D).count x=1)
    (pack : covered P + (pins3 u i j k + ({s(u,x)} + D)) ∈ offMatch V) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length = P.map SimpleGraph.Cycle.length ∧
      ((covered Q + ({s(u,i)}+{s(x,j)}+{s(x,k)}+({s(u,x)}+D)) ∈ offMatch V) ∨
       (covered Q + ({s(x,i)}+{s(u,j)}+{s(x,k)}+({s(u,x)}+D)) ∈ offMatch V) ∨
       (covered Q + ({s(x,i)}+{s(x,j)}+{s(u,k)}+({s(u,x)}+D)) ∈ offMatch V)) := by
  apply slide_three_pins P u x i j k _ pack
  · intro t h
    rcases mem_add.mp h with eq|m
    · simp at eq; grind
    · have mem : u ∈ leaveEnds D := mem_bind.mpr ⟨_,m,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
      exact False.elim ((count_pos.mpr mem).ne' du)
  · have pin (w a b : V) : (leaveEnds ({s(a,b)} : Multiset (Sym2 V))).count w =
        (if w=a then 1 else 0)+(if w=b then 1 else 0) := by
      simpa [route] using count_route a b w []
    have add (w : V) (A B : Multiset (Sym2 V)) :
        (leaveEnds (A+B)).count w = (leaveEnds A).count w + (leaveEnds B).count w := by
      simp [leaveEnds,add_bind]
    simp only [pins3,add,pin,ne,ne.symm,off.1,off.2.1,off.2.2,if_false,if_true,du,dx]
    omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

theorem slide_four_paths {n p q e f : ℕ} (r : Multiset ℕ) (lo : 2 ≤ e)
    (H : JunctionShape (n := n) false r p q e f) :
    JunctionShape (n := n) false r (p+1) q (e-1) f ∨ JunctionShape (n := n) false r p (q+1) (e-1) f ∨
      JunctionShape (n := n) false r p q (e-1) (f+1) := by
  classical
  obtain ⟨P,u,v,X,Y,E,F,lp,nd,lX,lY,lE,lF,pack⟩ := H
  obtain ⟨x,D,rfl⟩ := List.exists_cons_of_ne_nil (show E ≠ [] by rintro rfl; simp at lE; omega)
  let U : Multiset (Fin n) := {u}+{v}+X+Y+(x :: D : List (Fin n))+F
  have ndU : U.Nodup := nd
  have fresh : (u :: v :: x :: (X++Y++D++F)).Nodup := by
    change (((u :: v :: x :: (X++Y++D++F)) : List (Fin n)) : Multiset (Fin n)).Nodup
    convert ndU using 1; simp only [U,←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at fresh
  have ux : u ≠ x := by tauto
  have off (A : List (Fin n)) (no : x ∉ A) : x ≠ A.headD v := by
    cases A with
    | nil => simpa using (show x ≠ v by grind)
    | cons a L => simp at no ⊢; tauto
  let tail := rootOf v X + rootOf v Y + rootOf v F + route x D v
  have add (w : Fin n) (A B : Multiset (Sym2 (Fin n))) :
      (leaveEnds (A+B)).count w = (leaveEnds A).count w + (leaveEnds B).count w := by simp [leaveEnds,add_bind]
  have dt (w : Fin n) (wne : w ≠ v) (wX : w ∉ X) (wY : w ∉ Y) (wF : w ∉ F) (wD : w ∉ D) :
      (leaveEnds tail).count w = if w=x then 1 else 0 := by
    simp [tail,add,root_free w v X wne wX,root_free w v Y wne wY,root_free w v F wne wF,
      count_route,wD,wne]
  have row : covered P + (pins3 u (X.headD v) (Y.headD v) (F.headD v) + ({s(u,x)}+tail)) ∈ offMatch (Fin n) := by
    convert pack using 1; simp only [Bool.false_eq_true,if_false,route,←singleton_add]
    rw [arm_eq u v X,arm_eq u v Y,arm_eq u v F]
    unfold pins3 tail; ac_rfl
  obtain ⟨Q,lQ,h|h|h⟩ := slide_with_tail P u x _ _ _ tail ux
    ⟨off X (by tauto),off Y (by tauto),off F (by tauto)⟩
    (by rw [dt u (by tauto) (by tauto) (by tauto) (by tauto) (by tauto),if_neg ux])
    (by rw [dt x (by grind) (by tauto) (by tauto) (by tauto) (by tauto),if_pos rfl]) row
  · left
    refine ⟨Q,x,v,u::X,Y,D,F,lQ.trans lp,?_,by simp [←lX],lY,by simp at lE; omega,lF,?_⟩
    · convert ndU using 1; simp only [U,←Multiset.cons_coe,←singleton_add]; ac_rfl
    · convert h using 1; simp only [Bool.false_eq_true,if_false,route,←singleton_add]
      rw [arm_eq u v X,arm_eq x v Y,arm_eq x v F,Sym2.eq_swap (a := x) (b := u)]
      unfold tail; ac_rfl
  · right; left
    refine ⟨Q,x,v,X,u::Y,D,F,lQ.trans lp,?_,lX,by simp [←lY],by simp at lE; omega,lF,?_⟩
    · convert ndU using 1; simp only [U,←Multiset.cons_coe,←singleton_add]; ac_rfl
    · convert h using 1; simp only [Bool.false_eq_true,if_false,route,←singleton_add]
      rw [arm_eq x v X,arm_eq u v Y,arm_eq x v F,Sym2.eq_swap (a := x) (b := u)]
      unfold tail; ac_rfl
  · right; right
    refine ⟨Q,x,v,X,Y,D,u::F,lQ.trans lp,?_,lX,lY,by simp at lE; omega,by simp [←lF],?_⟩
    · convert ndU using 1; simp only [U,←Multiset.cons_coe,←singleton_add]; ac_rfl
    · convert h using 1; simp only [Bool.false_eq_true,if_false,route,←singleton_add]
      rw [arm_eq x v X,arm_eq x v Y,arm_eq u v F,Sym2.eq_swap (a := x) (b := u)]
      unfold tail; ac_rfl

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

private theorem cons_step {V} (u a v : V) (I : List V) :
    route u (a::I) v = {s(u,a)}+route a I v := by rw [route,singleton_add]

private theorem loop_tips {V} (u a b : V) (I : List V) :
    route u (a :: (I++[b])) u = {s(u,a)}+{s(u,b)}+route a I b := by
  rw [route,route_split a b u I [],route,←singleton_add,Sym2.eq_swap (a := b) (b := u)]; ac_rfl

theorem slide_two_loops {n p q e f : ℕ} (r : Multiset ℕ) (p3 : 3 ≤ p) (lo : 2 ≤ e)
    (H : JunctionShape (n := n) true r p q e f) :
    JunctionShape (n := n) true r (p+1) q (e-1) f ∨ JunctionShape (n := n) true r p q (e-1) (f+1) := by
  classical
  obtain ⟨P,u,v,X,Y,E,F,lp,nd,lX,lY,lE,lF,pack⟩ := H
  obtain ⟨x,D,rfl⟩ := List.exists_cons_of_ne_nil (show E ≠ [] by rintro rfl; simp at lE; omega)
  obtain ⟨a,K,rfl⟩ := List.exists_cons_of_ne_nil (show X ≠ [] by rintro rfl; simp at lX; omega)
  obtain ⟨b,M,hM⟩ := List.exists_cons_of_ne_nil (show K.reverse ≠ [] by simp; rintro rfl; simp at lX; omega)
  have eqK : K = M.reverse ++ [b] := by simpa using congrArg List.reverse hM
  subst K
  let I := M.reverse
  let U : Multiset (Fin n) := {u}+{v}+(a::(I++[b]) : List (Fin n))+Y+(x::D : List (Fin n))+F
  have ndU : U.Nodup := nd
  have fresh : (u :: v :: x :: a :: b :: (I++Y++D++F)).Nodup := by
    change (((u :: v :: x :: a :: b :: (I++Y++D++F)) : List (Fin n)) : Multiset (Fin n)).Nodup
    convert ndU using 1
    simp only [U,←Multiset.cons_coe,←Multiset.coe_add,←singleton_add]; ac_rfl
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at fresh
  let tail := route a I b + route v Y v + rootOf v F + route x D v
  have add (w : Fin n) (A B : Multiset (Sym2 (Fin n))) :
      (leaveEnds (A+B)).count w = (leaveEnds A).count w + (leaveEnds B).count w := by simp [leaveEnds,add_bind]
  have dt (w : Fin n) (wne : w ≠ v) (wa : w≠a) (wb : w≠b) (wI : w ∉ I) (wY : w ∉ Y)
      (wF : w ∉ F) (wD : w ∉ D) : (leaveEnds tail).count w = if w=x then 1 else 0 := by
    simp [tail,add,root_free w v F wne wF,count_route,wD,wne,wI,wa,wb,wY]
  have row : covered P + (pins3 u a b (F.headD v) + ({s(u,x)}+tail)) ∈ offMatch (Fin n) := by
    convert pack using 1; simp only [if_true,cons_step u x v D]
    rw [loop_tips,arm_eq u v F]
    unfold pins3 tail I; ac_rfl
  have helper (L : List (Fin n)) (off : x ∉ L) (ne : x ≠ v) : x ≠ L.headD v := by
    cases L with
    | nil => exact ne
    | cons b B => simp at off ⊢; tauto
  have no : x ≠ F.headD v := helper _ (by tauto) (by grind)
  obtain ⟨Q,lQ,h|h|h⟩ := slide_with_tail P u x _ _ _ tail (by tauto) ⟨by tauto,by tauto,no⟩
    (by rw [dt u (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto),if_neg (by tauto)])
    (by rw [dt x (by grind) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto),if_pos rfl]) row
  · left
    refine ⟨Q,x,v,u::a::(I++[b]),Y,D,F,lQ.trans lp,?_,by simp [I] at lX ⊢; omega,lY,by simp at lE; omega,lF,?_⟩
    · convert ndU using 1; simp only [U,←Multiset.cons_coe,←singleton_add]; ac_rfl
    · convert h using 1
      simp only [if_true,cons_step x u x,cons_step u a x]
      rw [route_split a b x I [],show route b [] x = {s(b,x)} from rfl,arm_eq x v F,Sym2.eq_swap (a := b) (b := x),Sym2.eq_swap (a := x) (b := u)]
      unfold tail; ac_rfl
  · left
    refine ⟨Q,x,v,a::(I++[b,u]),Y,D,F,lQ.trans lp,?_,by simp [I] at lX ⊢; omega,lY,by simp at lE; omega,lF,?_⟩
    · convert ndU using 1
      simp only [U,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    · convert h using 1
      simp only [if_true,cons_step x a x]
      rw [route_split a b x I [u],cons_step b u x [],show route u [] x = {s(u,x)} from rfl,arm_eq x v F,Sym2.eq_swap (a := b) (b := u)]
      unfold tail; ac_rfl
  · right
    refine ⟨Q,x,v,a::(I++[b]),Y,D,u::F,lQ.trans lp,?_,lX,lY,by simp at lE; omega,by simp [←lF],?_⟩
    · convert ndU using 1; simp only [U,←Multiset.cons_coe,←singleton_add]; ac_rfl
    · convert h using 1; simp only [if_true,cons_step x u v F]
      rw [loop_tips,arm_eq u v F,Sym2.eq_swap (a := x) (b := u)]
      unfold tail; ac_rfl

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset

variable {V : Type*} [DecidableEq V] [Fintype V]

omit [DecidableEq V] [Fintype V] in
private theorem endpoint_mem {a b : V} {E : Multiset (Sym2 V)} (h : s(a,b) ∈ E) :
    a ∈ leaveEnds E := mem_bind.mpr ⟨_,h,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩

omit [DecidableEq V] [Fintype V] in
private theorem saturated_component (D R : Multiset (Sym2 V))
    (connected : ActiveConnected (D+R)) (u : V) (active : u ∈ leaveEnds D)
    (off : ∀ x ∈ leaveEnds D, x ∉ leaveEnds R) : R = 0 := by
  by_contra nz
  obtain ⟨e,he⟩ := exists_mem_of_ne_zero nz
  induction e using Sym2.ind with
  | h x y =>
    have touch := endpoint_mem he
    have active' {z : V} : z ∈ leaveEnds D ∨ z ∈ leaveEnds R → z ∈ leaveEnds (D+R) := by
      simpa only [leaveEnds,add_bind,mem_add] using (id : _ → _)
    have path := connected u (active' (.inl active)) x (active' (.inr touch))
    have lift {a b} (h : leavePath (D+R) a b) : a ∈ leaveEnds D ↔ b ∈ leaveEnds D := by
      induction h with
      | rel a b m =>
        rcases mem_add.mp m with d|r
        · exact iff_of_true (endpoint_mem d) (endpoint_mem (Sym2.eq_swap ▸ d))
        · exact iff_of_false (fun h => off _ h (endpoint_mem r)) (fun h => off _ h (endpoint_mem (Sym2.eq_swap ▸ r)))
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jh => exact ih.trans jh
    exact off x ((lift path).mp active) touch

theorem two_junction_cycle_partition (E : Multiset (Sym2 V)) (sub : E ≤ allEdges V)
    (conn : ActiveConnected E) (u v : V) (_ne : u ≠ v)
    (du : (leaveEnds E).count u=4) (dv : (leaveEnds E).count v=4)
    (other : ∀ x, x ≠ u → x ≠ v → (leaveEnds E).count x=0 ∨ (leaveEnds E).count x=2) :
    (∃ A B : SimpleGraph.Cycle (completeGraph V), (A.edges : Multiset _) + (B.edges : Multiset _) = E ∧
      u ∈ A.walk.support ∧ u ∈ B.walk.support ∧ v ∈ A.walk.support ∧ v ∈ B.walk.support) ∨
    (∃ A B C : SimpleGraph.Cycle (completeGraph V),
      (A.edges : Multiset _) + (B.edges : Multiset _) + (C.edges : Multiset _) = E ∧
      u ∈ A.walk.support ∧ v ∈ A.walk.support ∧ u ∈ B.walk.support ∧ v ∉ B.walk.support ∧
      v ∈ C.walk.support ∧ u ∉ C.walk.support) := by
  classical
  have ev (x : V) : (leaveEnds E).count x % 2 = 0 := by
    by_cases a : x=u
    · subst x; omega
    by_cases b : x=v
    · subst x; omega
    have := other x a b; omega
  obtain ⟨cycles,full⟩ := partition_even_leave E sub ev
  obtain ⟨A,P,rfl,ua⟩ := take_active cycles u (by rw [full]; omega)
  have h := congrArg (fun F => (leaveEnds F).count u) full
  simp only [ends_covered_cons,if_pos ua] at h
  obtain ⟨B,R,rfl,ub⟩ := take_active P u (by omega)
  let D := (A.edges : Multiset (Sym2 V)) + (B.edges : Multiset _)
  have eq : D + covered R = E := by
    simpa only [D,covered,cons_bind,add_assoc] using full
  have dd (x : V) : (leaveEnds D).count x = (if x ∈ A.walk.support then 2 else 0) +
      (if x ∈ B.walk.support then 2 else 0) := by
    simp only [D,leaveEnds,add_bind,count_add]
    exact congrArg₂ (· + ·) ((cycle_degrees A).2 x) ((cycle_degrees B).2 x)
  have counts (x : V) : (leaveEnds D).count x + (leaveEnds (covered R)).count x = (leaveEnds E).count x := by
    simpa only [leaveEnds,add_bind,count_add] using congrArg (fun F => (leaveEnds F).count x) eq
  have au : u ∈ leaveEnds D := count_pos.mp (by rw [dd]; simp [ua,ub])
  have zd : (leaveEnds (covered R)).count u = 0 := by
    have row := counts u; rw [dd,if_pos ua,if_pos ub] at row; omega
  have complete (vv : v ∈ leaveEnds D → (leaveEnds (covered R)).count v=0) : covered R = 0 := by
    apply saturated_component D _ (eq ▸ conn) u au
    intro x hx
    apply count_eq_zero.mp
    by_cases xu : x=u
    · simpa [xu] using zd
    by_cases xv : x=v
    · subst x; exact vv hx
    have pos := count_pos.mpr hx
    have row := counts x
    have limit := other x xu xv
    rw [dd] at row pos; split_ifs at pos row <;> omega
  have cross {J K : SimpleGraph.Cycle (completeGraph V)} (uj : u ∈ J.walk.support) (uk : u ∈ K.walk.support)
      (vj : v ∈ J.walk.support) (vk : v ∉ K.walk.support)
      (equ : (J.edges : Multiset _) + (K.edges : Multiset _) + covered R = E) :
      ∃ C : SimpleGraph.Cycle (completeGraph V),
        (J.edges : Multiset _) + (K.edges : Multiset _) + (C.edges : Multiset _) = E ∧
        v ∈ C.walk.support ∧ u ∉ C.walk.support := by
    have cnt (x : V) : ((if x ∈ J.walk.support then 2 else 0) + (if x ∈ K.walk.support then 2 else 0)) +
        (leaveEnds (covered R)).count x = (leaveEnds E).count x := by
      have row := congrArg (fun F => (leaveEnds F).count x) equ
      simp only [leaveEnds,add_bind,count_add] at row
      rw [←(cycle_degrees J).2,←(cycle_degrees K).2]
      exact row
    have row := cnt v
    simp only [if_pos vj,if_neg vk] at row
    obtain ⟨C,S,rfl,vc⟩ := take_active R v (by omega)
    let D' := (J.edges : Multiset _) + (K.edges : Multiset _) + (C.edges : Multiset (Sym2 V))
    have eq' : D' + covered S = E := by simpa only [D',covered,cons_bind,add_assoc] using equ
    have deg (x : V) : (leaveEnds D').count x = (if x ∈ J.walk.support then 2 else 0) +
        (if x ∈ K.walk.support then 2 else 0) + (if x ∈ C.walk.support then 2 else 0) := by
      simp only [D',leaveEnds,add_bind,count_add]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) ((cycle_degrees J).2 x) ((cycle_degrees K).2 x)) ((cycle_degrees C).2 x)
    have ecount (x : V) : (leaveEnds D').count x + (leaveEnds (covered S)).count x = (leaveEnds E).count x := by
      simpa only [leaveEnds,add_bind,count_add] using congrArg (fun F => (leaveEnds F).count x) eq'
    have no := saturated_component D' (covered S) (eq' ▸ conn) u
      (count_pos.mp (by rw [deg]; simp [uj,uk])) (by
        intro x hx
        apply count_eq_zero.mp
        have h := ecount x
        by_cases xu : x=u
        · subst x; rw [deg,if_pos uj,if_pos uk] at h; omega
        by_cases xv : x=v
        · subst x; rw [deg,if_pos vj,if_neg vk,if_pos vc] at h; omega
        have small := other x xu xv
        have active := count_pos.mpr hx
        rw [deg] at active h; split_ifs at active h <;> omega)
    refine ⟨C,by simpa only [no,add_zero,D'] using eq',vc,?_⟩
    intro hC; have hu := ecount u; rw [deg,if_pos uj,if_pos uk,if_pos hC] at hu; omega
  by_cases va : v ∈ A.walk.support
  · by_cases vb : v ∈ B.walk.support
    · have zero := complete (fun _ => by have h := counts v; rw [dd,if_pos va,if_pos vb] at h; omega)
      exact Or.inl ⟨A,B,by simpa only [zero,add_zero,D] using eq,ua,ub,va,vb⟩
    · obtain ⟨C,c,vc,uc⟩ := cross ua ub va vb eq
      exact Or.inr ⟨A,B,C,c,ua,va,ub,vb,vc,uc⟩
  · by_cases vb : v ∈ B.walk.support
    · obtain ⟨C,c,vc,uc⟩ := cross ub ua vb va (by simpa only [D,add_comm (A.edges : Multiset (Sym2 V)) (B.edges : Multiset (Sym2 V))] using eq)
      exact Or.inr ⟨B,A,C,c,ub,vb,ua,va,vc,uc⟩
    · have zdv : (leaveEnds D).count v = 0 := by simp [dd,va,vb]
      have zero := complete (fun h => by have := count_pos.mpr h; omega)
      have h := counts v; rw [zdv,zero,show leaveEnds (0 : Multiset (Sym2 V)) = 0 from rfl,count_zero,dv] at h; omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

private theorem split_cycle_paths {n : ℕ} (A : KCycle n) (u v : Fin n) (ne : u ≠ v)
    (ua : u ∈ A.walk.support) (va : v ∈ A.walk.support) :
    ∃ I J, (A.edges : Multiset _) = route u I v + route u J v := by
  obtain ⟨W,_,_,_,eq,m⟩ := read_polygon A u ua
  have vw := (List.mem_cons.mp ((m v).mpr va)).resolve_left ne.symm
  obtain ⟨I,R,rfl⟩ := List.append_of_mem vw
  exact ⟨I,R.reverse,by rw [eq,route_split,route_reverse]⟩

private theorem arm_counts {n : ℕ} (u v x : Fin n) (I : List (Fin n)) :
    (leaveEnds (route u I v)).count x =
      (if x=u then 1 else 0)+(if x=v then 1 else 0)+2*(I : Multiset (Fin n)).count x := by
  rw [route_ends]
  simp only [count_cons,count_add]
  split_ifs <;> omega

private theorem read_junction_words {n : ℕ} (P : Family (Fin n)) (D : Multiset (Sym2 (Fin n)))
    (pack : covered P+D ∈ offMatch (Fin n)) (u v : Fin n) (ne : u ≠ v)
    (du : (leaveEnds D).count u=4) (dv : (leaveEnds D).count v=4)
    (other : ∀ x, x ≠ u → x ≠ v → (leaveEnds D).count x=0 ∨ (leaveEnds D).count x=2)
    (loop : Bool) (X Y E F : List (Fin n))
    (eq : D = route u X (if loop then u else v) + route (if loop then v else u) Y v +
      (route u E v + route u F v)) :
    JunctionShape loop (lengths P) (X.length+1) (Y.length+1) (E.length+1) (F.length+1) (n := n) := by
  refine ⟨P,u,v,X,Y,E,F,rfl,?_,rfl,rfl,rfl,rfl,eq ▸ pack⟩
  apply nodup_iff_count_le_one.mpr
  intro x
  have d : (leaveEnds D).count x =
      ((leaveEnds (route u X (if loop then u else v))).count x +
        (leaveEnds (route (if loop then v else u) Y v)).count x) +
      ((leaveEnds (route u E v)).count x + (leaveEnds (route u F v)).count x) := by
    simp only [eq,leaveEnds,add_bind,count_add]
  simp only [count_add,count_singleton]
  simp only [arm_counts] at d
  by_cases xu : x=u
  · subst x; cases loop <;> simp [ne] at d ⊢ <;> omega
  by_cases xv : x=v
  · subst x; cases loop <;> simp [ne.symm] at d ⊢ <;> omega
  · have := other x xu xv
    cases loop <;> simp [xu,xv] at d ⊢ <;> omega

theorem read_two_junctions {n : ℕ} (P : Family (Fin n)) (D : Multiset (Sym2 (Fin n)))
    (pack : covered P+D ∈ offMatch (Fin n)) (u v : Fin n) (ne : u ≠ v)
    (conn : ActiveConnected D) (du : (leaveEnds D).count u=4) (dv : (leaveEnds D).count v=4)
    (other : ∀ x, x ≠ u → x ≠ v → (leaveEnds D).count x=0 ∨ (leaveEnds D).count x=2) :
    ∃ loop p q e f, JunctionShape (n := n) loop (lengths P) p q e f ∧
      (loop=true → 3 ≤ p ∧ 3 ≤ q) := by
  have sub : D ≤ allEdges (Fin n) := (Multiset.le_add_left _ _).trans (FullOff.le pack)
  rcases two_junction_cycle_partition D sub conn u v ne du dv other with
    ⟨A,B,eq,ua,ub,va,vb⟩|⟨A,B,C,eq,ua,va,ub,_,vc,_⟩
  · obtain ⟨I,J,a⟩ := split_cycle_paths A u v ne ua va
    obtain ⟨E,F,b⟩ := split_cycle_paths B u v ne ub vb
    exact ⟨false,_,_,_,_,read_junction_words P D pack u v ne du dv other false I J E F
      (by simpa only [a,b,Bool.false_eq_true,if_false] using eq.symm),by simp⟩
  · obtain ⟨E,F,a⟩ := split_cycle_paths A u v ne ua va
    obtain ⟨I,_,il,_,b,_⟩ := read_polygon B u ub
    obtain ⟨J,_,jl,_,c,_⟩ := read_polygon C v vc
    refine ⟨true,_,_,_,_,read_junction_words P D pack u v ne du dv other true I J E F ?_,by omega⟩
    rw [←eq,a,b,c]; simp only [if_true]; ac_rfl

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

private theorem flip_loops {n p q e f : ℕ} {r : Multiset ℕ}
    (H : JunctionShape (n := n) true r p q e f) : JunctionShape (n := n) true r q p e f := by
  obtain ⟨P,u,v,X,Y,E,F,l,nd,lX,lY,lE,lF,full⟩ := H
  refine ⟨P,v,u,Y,X,E.reverse,F.reverse,l,?_,lY,lX,by simpa using lE,by simpa using lF,?_⟩
  · convert nd using 1; simp only [Multiset.coe_reverse]; ac_rfl
  · convert full using 1; simp only [if_true,route_reverse]; ac_rfl

private theorem flip_links {n p q e f : ℕ} {r : Multiset ℕ}
    (H : JunctionShape (n := n) true r p q e f) : JunctionShape (n := n) true r p q f e := by
  obtain ⟨P,u,v,X,Y,E,F,l,nd,lX,lY,lE,lF,full⟩ := H
  refine ⟨P,u,v,X,Y,F,E,l,?_,lX,lY,lF,lE,?_⟩
  · convert nd using 1; ac_rfl
  · convert full using 1; ac_rfl

private theorem junction_moves {n m t : ℕ} (r : Multiset ℕ) (ht : 6 ≤ t) (order : t ≤ m) :
    JunctionMoves m t (Realizes n (t ::ₘ m ::ₘ r)) (ParallelPaths (n := n) r)
      (fun p q e f => 3 ≤ p ∧ 3 ≤ q ∧ JunctionShape (n := n) true r p q e f) := by
  constructor
  · intro p q e f h small large; exact read_parallel h small large (by omega) (by omega)
  · intro p q e f lo h
    rcases slide_four_paths r lo (parallel_iff_shape.mp h) with x|x|x
    · exact .inl (parallel_iff_shape.mpr x)
    · exact .inr (.inl (parallel_iff_shape.mpr x))
    · exact .inr (.inr (parallel_iff_shape.mpr x))
  · rintro p q e f lo ⟨pl,ql,h⟩
    rcases slide_two_loops r pl lo h with x|x
    · exact .inl ⟨by omega,ql,x⟩
    · exact .inr ⟨pl,ql,x⟩
  · rintro p q e f ⟨pl,ql,h⟩; exact ⟨ql,pl,flip_loops h⟩
  · rintro p q e f ⟨pl,ql,h⟩; exact ⟨pl,ql,flip_links h⟩
  · intro a b c d e f pa pb pc pd c1 c2 small large h
    rcases cut_junction_shape false r pa pb pc pd (.inr ⟨c1,c2⟩) (.inl rfl) small large ht order
      (parallel_iff_shape.mp h) with win|next
    · exact .inl win
    · exact .inr ⟨by omega,by omega,next⟩
  · rintro a b c d e f pa pb pc pd small large ⟨pl,ql,h⟩
    rcases cut_junction_shape true r pa pb pc pd (.inl rfl) (.inr ⟨pl,ql⟩) small large ht order h with win|next
    · exact .inl win
    · exact .inr (parallel_iff_shape.mpr next)

theorem complete_parallel_shape {n m t p q e f : ℕ} {r : Multiset ℕ} (ht : 6 ≤ t) (order : t ≤ m)
    (H : JunctionShape (n := n) false r p q e f) (total : p+q+e+f=t+m) :
    Realizes n (t ::ₘ m ::ₘ r) := by
  have pos : 0<p ∧ 0<q ∧ 0<e ∧ 0<f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,lx,ly,le,lf,_⟩ := H
    omega
  exact finish_four_paths (junction_moves r ht order) ht order p q e f (parallel_iff_shape.mpr H) pos total

private theorem route_count_edges {V} (u v : V) (X : List V) : (route u X v).card = X.length+1 := by
  induction X generalizing u with
  | nil => simp [route]
  | cons a X ih => simp [route,ih]

theorem two_junction_completion : TwoJunctionCompletion := by
  intro n m t P D u v pack size ht order _ conn ne du dv other
  obtain ⟨loop,p,q,e,f,h,lo⟩ := read_two_junctions P D pack u v ne conn du dv other
  -- The readout uses the original leave. The new packing witnessed by a
  -- shape may differ, but its length list fixes its total edge count.
  have hsize : p+q+e+f=t+m := by
    obtain ⟨Q,i,j,X,Y,E,F,len,_,lx,ly,le,lf,full⟩ := h
    have card_covered (C : Family (Fin n)) : (covered C).card = (lengths C).sum := by
      induction C using Multiset.induction_on with
      | empty => simp [covered,lengths]
      | cons A C ih =>
        change ((A ::ₘ C).bind _).card = ((A ::ₘ C).map _).sum
        rw [cons_bind,card_add,(cycle_degrees A).1,map_cons,sum_cons]
        exact congrArg (A.length+·) ih
    have equal := (off_card full).trans (off_card pack).symm
    simp only [card_add,route_count_edges,card_covered,len] at equal
    omega
  have pos : 0<p ∧ 0<q ∧ 0<e ∧ 0<f := by
    obtain ⟨_,_,_,_,_,_,_,_,_,lx,ly,le,lf,_⟩ := h
    omega
  have moves := junction_moves (n := n) (lengths P) ht order
  cases loop
  · exact finish_four_paths moves ht order p q e f (parallel_iff_shape.mpr h) pos hsize
  · obtain ⟨pl,ql⟩ := lo rfl
    exact finish_two_loops moves ht order p q e f ⟨pl,ql,h⟩ (by omega) hsize

end EvenJoinProof.AlspachSwitch

theorem EvenJoinProof.AlspachTransfer.join_of_one_junction (one : EvenJoinProof.AlspachTransfer.OneJunctionCompletion) :
    EvenJoinProof.AlspachTransfer.JoinStatement :=
  EvenJoinProof.AlspachTransfer.join_of_terminal_completions one EvenJoinProof.AlspachSwitch.two_junction_completion

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def MarkedRing {n : ℕ} (r : Multiset ℕ) (v : Fin n) (rows : List (ChainLink (Fin n))) (Z W : List (Fin n)) : Prop :=
  ∃ P : Family (Fin n), lengths P=r ∧ ({v}+chainVertices rows+Z+W).Nodup ∧
    covered P+(route (chainStart v rows) Z v+route (chainStart v rows) W v+chainLinks v rows) ∈ offMatch (Fin n)

theorem close_fitting_chain {n t m : ℕ} {r : Multiset ℕ} (v : Fin n) (rows : List (ChainLink (Fin n)))
    (X Y : List (Fin n)) (src : ChainPacking r v rows X Y 0) (ne : rows ≠ [])
    (total : (X.length+1)+(Y.length+1)+(chainColorWord ChainLink.red rows).length+
      (chainColorWord ChainLink.blue rows).length=t+m)
    (fitR : (chainColorWord ChainLink.red rows).length+2 ≤ t)
    (fitB : (chainColorWord ChainLink.blue rows).length+2 ≤ m)
    (ht : 6 ≤ t) (order : t ≤ m) :
    Realizes n (t ::ₘ m ::ₘ r) ∨ ∃ Z W : List (Fin n), MarkedRing r v rows Z W ∧
      Z.length+W.length=X.length+Y.length := by
  classical
  obtain ⟨P,len,px,py,nd,pack⟩ := src
  simp only [spareVertices,zero_bind,add_zero] at nd
  obtain ⟨E,F,red,blue,links⟩ := chain_corridor v rows ne
  let u := chainStart v rows
  have bounds (I : List (Fin n)) (h : ((u::I : List _) : Multiset (Fin n)) ≤ chainVertices rows) :
      ({u}+{v}+X+Y+I : Multiset (Fin n)).Nodup := by
    apply Multiset.nodup_of_le _ nd
    calc {u}+{v}+X+Y+I = {v} + ((u::I : List _) : Multiset (Fin n)) + X + Y := by
            rw [←Multiset.cons_coe,←singleton_add]; ac_rfl
         _ ≤ _ := by gcongr
  have pair := chain_words_sub rows
  rw [red,blue] at pair
  rw [red,blue] at total; rw [red] at fitR; rw [blue] at fitB
  simp only [List.length_cons] at total fitR fitB
  have full : covered P+(route u X u+route v Y v+(route u E v+route u F v)) ∈ offMatch (Fin n) := by
    simpa only [links,covered,zero_bind,add_zero,u] using pack
  obtain win|⟨Q,Z,W,lQ,vertices,out⟩ := close_end_loops P u v X Y E F (bounds E pair.1) (bounds F pair.2)
    px py ht order (by omega) (by omega) total full
  · exact .inl (len ▸ win)
  · refine .inr ⟨Z,W,⟨Q,lQ.trans len,?_,by simpa only [links,u] using out⟩,?_⟩
    · rw [add_assoc _ (Z : Multiset (Fin n)) (W : Multiset (Fin n)),vertices,←add_assoc]; exact nd
    · simpa only [card_add,coe_card] using congrArg Multiset.card vertices

theorem read_base_ring {n t m : ℕ} {r : Multiset ℕ} (v : Fin n) (row : ChainLink (Fin n))
    (Z W : List (Fin n)) (src : MarkedRing r v [row] Z W)
    (total : (Z.length+1)+(W.length+1)+(row.red.length+1)+(row.blue.length+1)=t+m)
    (ht : 6 ≤ t) (order : t ≤ m) : Realizes n (t ::ₘ m ::ₘ r) := by
  obtain ⟨P,len,nd,pack⟩ := src
  have shape : JunctionShape (n := n) false r (Z.length+1) (W.length+1) (row.red.length+1) (row.blue.length+1) := by
    refine ⟨P,row.root,v,Z,W,row.red,row.blue,len,?_,rfl,rfl,rfl,rfl,?_⟩
    · simp only [chainVertices,add_zero] at nd
      convert nd using 1; ac_rfl
    · simpa only [chainStart,chainLinks,add_zero,Bool.false_eq_true,if_false] using pack
  exact complete_parallel_shape ht order shape total

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

private def splitPins : Multiset (Sym2 (Fin 6)) := {s(0,2)}+{s(0,3)}+{s(0,4)}+{s(0,5)}

theorem split_ring_arms {V} [DecidableEq V] [Fintype V] (P : Family V) (u x v w : V)
    (A B C D : List V) (tail : Multiset (Sym2 V))
    (ux : u≠x) (rv : Outside u x v) (rw' : Outside u x w)
    (fresh : ∀ z ∈ A++B++C++D, Outside u x z)
    (ru : u ∉ leaveEnds tail) (rx : x ∉ leaveEnds tail)
    (pack : covered P+(route u A v+route u B v+route u C w+route u D w+tail) ∈ offMatch V) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length=P.map SimpleGraph.Cycle.length ∧
      ((covered Q+(route x A v+route x B v+route u C w+route u D w+tail) ∈ offMatch V) ∨
       (covered Q+(route x A v+route u B v+route x C w+route u D w+tail) ∈ offMatch V) ∨
       (covered Q+(route x A v+route u B v+route u C w+route x D w+tail) ∈ offMatch V)) := by
  classical
  let p := A.headD v
  let q := B.headD v
  let r := C.headD w
  let s := D.headD w
  let core : Multiset (Sym2 V) := {s(u,p)}+{s(u,q)}+{s(u,r)}+{s(u,s)}
  let rest := rootOf v A+rootOf v B+rootOf w C+rootOf w D+tail
  have total : covered P+(core+rest) ∈ offMatch V := by
    convert pack using 1; rw [arm_eq u v A,arm_eq u v B,arm_eq u w C,arm_eq u w D]; unfold core rest p q r s; ac_rfl
  have sub : core ≤ allEdges V := ((Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _)).trans (FullOff.le total)
  have nd := Multiset.nodup_of_le sub (completeGraph V).edgeFinset.nodup
  have pair : [p,q,r,s].Nodup := by
    have no : [s(u,p),s(u,q),s(u,r),s(u,s)].Nodup := by
      change (([s(u,p),s(u,q),s(u,r),s(u,s)] : List (Sym2 V)) : Multiset (Sym2 V)).Nodup
      convert nd using 1
      simp only [core,←Multiset.cons_coe,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    exact List.Nodup.of_map (fun z => s(u,z)) no
  have head (L : List V) (t : V) (ot : Outside u x t) (ol : ∀ z ∈ L, Outside u x z) :
      Outside u x (L.headD t) := by cases L with | nil => exact ot | cons z Z => exact ol z (by simp)
  have pp := head A v rv (fun z h => fresh z (by simp [h]))
  have pq := head B v rv (fun z h => fresh z (by simp [h]))
  have pr := head C w rw' (fun z h => fresh z (by simp [h]))
  have ps := head D w rw' (fun z h => fresh z (by simp [h]))
  have names : [u,x,p,q,r,s].Nodup := by
    change Outside u x p at pp; change Outside u x q at pq
    change Outside u x r at pr; change Outside u x s at ps
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,not_or,and_true,Outside] at *; tauto
  let g : Fin 6 ↪ V := ⟨[u,x,p,q,r,s].get,names.injective_get⟩
  have roots (t : V) (L : List V) (ot : Outside u x t) (ol : ∀ z ∈ L, Outside u x z) :
      (∀ z, incidence u x z (rootOf t L)=0) ∧ ∀ S, (rootOf t L).map (edgeSwap u x S)=rootOf t L := by
    cases L with
    | nil => simp [rootOf,incidence]
    | cons z L => exact route_avoids_poles L (ol z (by simp)) ot (fun i h => ol i (by simp [h]))
  obtain ⟨a₁,a₂⟩ := roots v A rv (fun z h => fresh z (by simp [h]))
  obtain ⟨b₁,b₂⟩ := roots v B rv (fun z h => fresh z (by simp [h]))
  obtain ⟨c₁,c₂⟩ := roots w C rw' (fun z h => fresh z (by simp [h]))
  obtain ⟨d₁,d₂⟩ := roots w D rw' (fun z h => fresh z (by simp [h]))
  obtain ⟨t₁,t₂⟩ := edges_avoid_poles u x tail ru rx
  have initial : splitPins.map (Sym2.map g)=core := by
    simp only [splitPins,Multiset.map_add,map_singleton,Sym2.map_mk]; rfl
  obtain ⟨z,ne,hit,Q,len,sw⟩ := embedded_switch g 0 1 2 (by decide) splitPins (by decide) rest
    (fun z => by change incidence u x z rest=0; simp [rest,incidence_add,a₁,b₁,c₁,d₁,t₁])
    (fun S => by change rest.map (edgeSwap u x S)=rest; simp [rest,Multiset.map_add,a₂,b₂,c₂,d₂,t₂])
    P (by rwa [initial])
  have possible : z=3 ∨ z=4 ∨ z=5 := by
    have h : ∀ i : Fin 6, i≠2 → incidence 0 1 i splitPins=1 → i=3 ∨ i=4 ∨ i=5 := by decide
    exact h z ne hit
  have put (i j k l : Fin 6) (eq : splitPins.map (pairSwitch 0 1 2 z) =
      {s(i,2)}+{s(j,3)}+{s(k,4)}+{s(l,5)}) :
      covered Q+(route (g i) A v+route (g j) B v+route (g k) C w+route (g l) D w+tail) ∈ offMatch V := by
    rw [eq] at sw
    convert sw using 1; rw [arm_eq (g i) v A,arm_eq (g j) v B,arm_eq (g k) w C,arm_eq (g l) w D]
    simp only [Multiset.map_add,map_singleton,Sym2.map_mk,rest]
    have g2 : g 2=A.headD v := rfl
    have g3 : g 3=B.headD v := rfl
    have g4 : g 4=C.headD w := rfl
    have g5 : g 5=D.headD w := rfl
    rw [g2,g3,g4,g5]; ac_rfl
  refine ⟨Q,len,?_⟩
  rcases possible with rfl|rfl|rfl
  · exact .inl (put 1 1 0 0 (by decide))
  · exact .inr (.inl (put 1 0 1 0 (by decide)))
  · exact .inr (.inr (put 1 0 0 1 (by decide)))

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

theorem split_marked_ring {n : ℕ} {r : Multiset ℕ} (v : Fin n) (row : ChainLink (Fin n))
    (rows : List (ChainLink (Fin n))) (Z W : List (Fin n))
    (src : MarkedRing r v (row::rows) Z W)
    (room : (Z.length+1)+(W.length+1)+(chainColorWord ChainLink.red (row::rows)).length+
      (chainColorWord ChainLink.blue (row::rows)).length ≤ n+1) (long : rows ≠ []) :
    (∃ X Y, ChainPacking r v rows X Y 0) ∨ (∃ A B, MarkedRing r v rows A B) := by
  classical
  obtain ⟨P,len,nd,pack⟩ := src
  let u := row.root
  let w := chainStart v rows
  let U : Multiset (Fin n) := {v}+chainVertices (row::rows)+Z+W
  have ndU : U.Nodup := nd
  have size : U.card < n := by
    have eq := chain_vertex_size (row::rows)
    have pos : 0 < rows.length := List.length_pos_iff.mpr long
    simp only [List.length_cons] at eq
    simp only [U,card_add,coe_card,card_singleton]; omega
  obtain ⟨x,hx⟩ : ∃ x : Fin n, x ∉ U := by
    by_contra! all
    have eq : U.toFinset=Finset.univ := Finset.eq_univ_of_forall (fun z => mem_toFinset.mpr (all z))
    have card := congrArg Finset.card eq
    simp [toFinset_card_of_nodup ndU] at card; omega
  let Verts := ({v}+chainVertices rows : Multiset (Fin n))
  let priv := (Z : Multiset (Fin n))+W+row.red+row.blue
  have eU : U = {u}+(Verts+priv) := by unfold U u Verts priv; rw [chainVertices]; ac_rfl
  have clearU : u ∉ Verts+priv := by
    rw [eU,singleton_add,nodup_cons] at ndU; exact ndU.1
  have clearX : x ∉ {u}+(Verts+priv) := eU ▸ hx
  have wm : w ∈ Verts := chainStart_mem v rows
  have vm : v ∈ Verts := by simp [Verts]
  have ux : u ≠ x := by intro eq; exact clearX (by simp [eq])
  have outside (t : Fin n) (h : t ∈ Verts+priv) : Outside u x t :=
    ⟨fun e => clearU (e ▸ h),fun e => clearX (mem_add.mpr (.inr (e ▸ h)))⟩
  have avoidU : u ∉ leaveEnds (chainLinks v rows) :=
    chain_links_support _ _ _ (fun h => clearU (mem_add.mpr (.inl h)))
  have avoidX : x ∉ leaveEnds (chainLinks v rows) :=
    chain_links_support _ _ _ (fun h => clearX (mem_add.mpr (.inr (mem_add.mpr (.inl h)))))
  obtain ⟨Q,lQ,out⟩ := split_ring_arms P u x v w Z W row.red row.blue _ ux
    (outside _ (mem_add.mpr (.inl vm))) (outside _ (mem_add.mpr (.inl wm)))
    (fun z h => outside z (mem_add.mpr (.inr (by simpa [priv] using h)))) avoidU avoidX (by
      convert pack using 1; simp only [chainStart,chainLinks,u,w]; ac_rfl)
  have fresh : (U+{x}).Nodup := by rw [add_comm,singleton_add,nodup_cons]; exact ⟨hx,nd⟩
  have localLen (K L : List (Fin n)) (i j : Fin n) (iNe : i ≠ j)
      (h : route i K j + route i L j ≤ allEdges (Fin n)) : 2 ≤ (cutWord K i L).length := by
    by_contra! small
    have kl : K=[] ∧ L=[] := by
      simp [cutWord] at small
      exact ⟨List.length_eq_zero_iff.mp (by omega),List.length_eq_zero_iff.mp (by omega)⟩
    obtain ⟨rfl,rfl⟩ := kl
    have nd' := Multiset.nodup_of_le h (completeGraph (Fin n)).edgeFinset.nodup
    simp [route] at nd'
  have sub : route u Z v+route u W v+chainLinks v (row::rows) ≤ allEdges (Fin n) :=
    (Multiset.le_add_left _ _).trans (FullOff.le pack)
  rcases out with h|h|h
  · left
    let X := cutWord row.red u row.blue
    let Y := cutWord Z x W
    have n1 : 2 ≤ X.length := localLen _ _ u w (outside _ (mem_add.mpr (.inl wm))).1.symm (by
      apply le_trans _ sub
      change _ ≤ _ + (_ + _)
      exact (Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _))
    have n2 : 2 ≤ Y.length := by
      have h := localLen Z W u v (outside _ (mem_add.mpr (.inl vm))).1.symm ((Multiset.le_add_right _ _).trans sub)
      simpa [Y,cutWord] using h
    refine ⟨X,Y,Q,lQ.trans len,n1,n2,?_,?_⟩
    · simp only [spareVertices,zero_bind,add_zero,X,Y,coe_cut]
      convert fresh using 1; simp only [U,chainVertices,u]; ac_rfl
    · convert h using 1; simp only [X,Y,covered,zero_bind,add_zero,cut_route,w]; ac_rfl
  · right; refine ⟨cutWord row.red x Z,cutWord row.blue u W,Q,lQ.trans len,?_,?_⟩
    · convert fresh using 1; simp only [U,chainVertices,coe_cut,u]; ac_rfl
    · convert h using 1; rw [cut_route,cut_route]; unfold w; ac_rfl
  · right; refine ⟨cutWord row.blue x Z,cutWord row.red u W,Q,lQ.trans len,?_,?_⟩
    · convert fresh using 1; simp only [U,chainVertices,coe_cut,u]; ac_rfl
    · convert h using 1; rw [cut_route,cut_route]; unfold w; ac_rfl

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

theorem flower_length_recurrence (m t : ℕ) (ht : 6 ≤ t) (order : t ≤ m)
    (G : Prop) (F : ℕ → Prop)
    (read : F m → G) (read' : F t → G)
    (exchange : ∀ p, F p → F (m+t-p))
    (step : ∀ p i, F p → 3 ≤ p → p < m → 0 < i → i < p → i < t →
      G ∨ F (m-p+2*i)) (p : ℕ) (hp : F p) (lo : 3 ≤ p) (hi : p ≤ m)
    (parity : m % 2 = 1 ∨ t % 2 = 1 ∨ p % 2 = 0) : G := by
  have grow (k : ℕ) (fk : F k) (lk : 3 ≤ k) (hk : k ≤ m) (eq : k % 2 = m % 2) : G := by
    induction d : m-k using Nat.strong_induction_on generalizing k with
    | h d ih =>
      by_cases done : k = m
      · exact read (done ▸ fk)
      obtain yes|next := step k 1 fk lk (by omega) (by omega) (by omega) (by omega)
      · exact yes
      obtain yes|end' := step (m-k+2*1) 2 next (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact yes
      · have k2 : m-(m-k+2*1)+2*2 = k+2 := by omega
        rw [k2] at end'
        exact ih (m-(k+2)) (by omega) (k+2) end' (by omega) (by omega) (by omega) rfl
  by_cases same : p % 2 = m % 2
  · exact grow p hp lo hi same
  have less : p < m := by omega
  by_cases odd : m % 2 = 1
  · obtain yes|next := step p 1 hp lo less (by omega) (by omega) (by omega)
    · exact yes
    · exact grow _ next (by omega) (by omega) (by omega)
  have ot : t % 2 = 1 := by omega
  by_cases done : p = t
  · exact read' (done ▸ hp)
  let i := min p t - 1
  obtain yes|next := step p i hp lo less (by dsimp [i]; omega) (by dsimp [i]; omega)
    (by dsimp [i]; omega)
  · exact yes
  · apply grow _ (exchange _ next) <;> dsimp [i] <;> omega

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch

open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def TwoPetals {n : ℕ} (r : Multiset ℕ) (p q : ℕ) : Prop :=
  ∃ (P : Family (Fin n)) (c : Fin n) (A B : List (Fin n)), lengths P = r ∧
    (c :: (A++B)).Nodup ∧ A.length+1 = p ∧ B.length+1 = q ∧
    covered P + (route c A c + route c B c) ∈ offMatch (Fin n)

private theorem petals_flip {n} {r : Multiset ℕ} {p q} (h : TwoPetals (n := n) r p q) :
    TwoPetals (n := n) r q p := by
  obtain ⟨P,c,A,B,len,nd,sa,sb,full⟩ := h
  exact ⟨P,c,B,A,len,(List.perm_append_comm.cons c).nodup_iff.mp nd,sb,sa,by rwa [add_comm (route c B c)]⟩

private theorem read_petals {n} {r : Multiset ℕ} {p q : ℕ} (h : TwoPetals (n := n) r p q)
    (hp : 3 ≤ p) (hq : 3 ≤ q) : Realizes n (p ::ₘ q ::ₘ r) := by
  obtain ⟨P,c,A,B,len,nd,sa,sb,full⟩ := h
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,not_or] at nd
  obtain ⟨C,lc,ec⟩ := realize_polygon c A (List.nodup_cons.mpr ⟨nd.1.1,nd.2.1⟩) (by omega)
  obtain ⟨D,ld,ed⟩ := realize_polygon c B (List.nodup_cons.mpr ⟨nd.1.2,nd.2.2.1⟩) (by omega)
  refine ⟨C ::ₘ D ::ₘ P,(decomposes_iff_covered _).mpr ?_,by simp [lengths] at len ⊢; simp [lc,ld,sa,sb,len]⟩
  simp only [covered,cons_bind] at full ⊢; rw [ec,ed]; convert full using 1; ac_rfl

private def petal {V} (L : List V) (v : V) (R : List V) := L.reverse ++ v :: R

private theorem petal_route {V} (L R : List V) (c v : V) :
    route c (petal L v R) c = route v L c + route v R c := by
  rw [petal,route_split,route_reverse]

private theorem split_petal {V} (A : List V) (i : ℕ) (one : 0 < i) (bound : i ≤ A.length) :
    ∃ (I : List V) (u : V) (K : List V), A = petal I u K ∧ I.length+1 = i ∧ K.length+i = A.length := by
  let k := i-1
  have lt : k < A.length := by dsimp [k]; omega
  refine ⟨(A.take k).reverse,A[k],A.drop (k+1),?_,?_,?_⟩
  · rw [petal,List.reverse_reverse,←List.drop_eq_getElem_cons lt,List.take_append_drop]
  · simp [k]; omega
  · simp [k]; omega

private theorem head_cases {V} (c : V) (L : List V) :
    L.headD c ∈ L ∨ L.headD c = c ∧ L.length = 0 := by
  cases L <;> simp

private theorem reflection {n m t p i} (r : Multiset ℕ) (ht : 6 ≤ t)
    (lp : 3 ≤ p) (pm : p < m) (pt : p ≠ t) (one : 0 < i) (ip : i < p) (it : i < t)
    (src : TwoPetals (n := n) r p (m+t-p)) :
    Realizes n (m ::ₘ t ::ₘ r) ∨ TwoPetals (n := n) r (m-p+2*i) (m+t-(m-p+2*i)) := by
  classical
  obtain ⟨P,c,A,B,len,nd,pa,qb,full⟩ := src
  obtain ⟨I,u,K,ha,li,lk⟩ := split_petal A i one (by omega)
  obtain ⟨J,v,H,hb,lj,lh⟩ := split_petal B (m-p+i) (by omega) (by omega)
  have armSizes : I.length+1=i ∧ K.length+1=p-i ∧ J.length+1=m-p+i ∧ H.length+1=t-i := by omega
  rw [ha,hb,petal_route,petal_route] at full
  rw [ha,hb] at nd
  let verticesAll : Multiset (Fin n) := ↑(c :: (petal I u K ++ petal J v H))
  have validSub (Z R : List (Fin n)) (eq : (Z : Multiset (Fin n)) + R = verticesAll) :
      Z.Nodup := by
    change (Z : Multiset (Fin n)).Nodup
    apply Multiset.nodup_of_le (t := verticesAll) _ (show verticesAll.Nodup from nd)
    rw [←eq]; exact Multiset.le_add_right _ _

  simp only [petal,List.nodup_cons,List.nodup_append,List.nodup_reverse,List.mem_append,
    List.mem_cons,List.mem_reverse,not_or] at nd
  have disjointHeads {X Y : List (Fin n)}
      (noX : c ∉ X) (noY : c ∉ Y) (sep : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y)
      (size : X.length ≠ 0 ∨ Y.length ≠ 0) : X.headD c ≠ Y.headD c := by
    have hx := head_cases c X; have hy := head_cases c Y
    grind
  have rootFree {x : Fin n} {X : List (Fin n)} (xc : x ≠ c) (off : x ∉ X) : x ≠ X.headD c := by
    have := head_cases c X; grind
  have names : [u,v,I.headD c,K.headD c,J.headD c,H.headD c].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,not_false_eq_true,not_or,and_true]
    refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
    all_goals first | (apply rootFree <;> grind) | (apply disjointHeads <;> first | omega | grind) | grind
  let f : Fin 6 ↪ Fin n := ⟨[u,v,I.headD c,K.headD c,J.headD c,H.headD c].get,names.injective_get⟩
  obtain ⟨Q,lQ,out⟩ := switch_four_arms f c I K J H
    (show Outside u v c by unfold Outside; grind)
    (show ∀ y ∈ I++K++J++H, Outside u v y by simp only [List.mem_append,Outside]; grind)
    (by exact ⟨rfl,rfl,rfl,rfl⟩) P (by convert full using 1; ac_rfl)
  have endlen : lengths Q = r := lQ.trans len
  have finish (w x : Fin n) (wu : w=u ∨ w=v) (xu : x=u ∨ x=v)
      (h : covered Q + (route w I c + route x K c + route x J c + route w H c) ∈ offMatch (Fin n)) :
      Realizes n (m ::ₘ t ::ₘ r) := by
    have nK : (c :: petal K x J).Nodup := by
      rcases xu with rfl|rfl
      · apply validSub _ (I++v::H); simp only [verticesAll,petal,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
      · apply validSub _ (I++u::H); simp only [verticesAll,petal,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
    have nI : (c :: petal I w H).Nodup := by
      rcases wu with rfl|rfl
      · apply validSub _ (K++v::J); simp only [verticesAll,petal,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
      · apply validSub _ (K++u::J); simp only [verticesAll,petal,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
    have sk : (petal K x J).length+1=m := by simp [petal]; omega
    have si : (petal I w H).length+1=t := by simp [petal]; omega
    obtain ⟨C,sc,ec⟩ := realize_polygon c _ nK (by omega)
    obtain ⟨D,sd,ed⟩ := realize_polygon c _ nI (by omega)
    refine ⟨C ::ₘ D ::ₘ Q,(decomposes_iff_covered _).mpr ?_,?_⟩
    · simp only [covered,cons_bind] at h ⊢
      rw [ec,ed,petal_route,petal_route]; convert h using 1; ac_rfl
    · simp [lengths] at endlen ⊢; simp [sc,sd,sk,si,endlen]
  rcases out with h|h|h
  · exact Or.inl (finish v v (.inr rfl) (.inr rfl) h)
  · right
    refine ⟨Q,c,petal I u J,petal K v H,endlen,?_,?_,?_,?_⟩
    · apply validSub _ []; rw [Multiset.coe_nil,add_zero]; simp only [verticesAll,petal,←Multiset.coe_add,←Multiset.cons_coe,Multiset.coe_reverse,←singleton_add]; ac_rfl
    · simp [petal]; omega
    · simp [petal]; omega
    · rw [petal_route,petal_route]; convert h using 1; congr 1; change _ = route u I c + route v K c + route u J c + route v H c; ac_rfl
  · exact Or.inl (finish u v (.inl rfl) (.inr rfl) h)

theorem prescribed_flower {n m t p : ℕ} (r : Multiset ℕ) (ht : 6 ≤ t) (tm : t ≤ m)
    (lo : 3 ≤ p) (hi : p ≤ m) (ok : m%2 = 1 ∨ t%2 = 1 ∨ p%2 = 0)
    (h : TwoPetals (n := n) r p (m+t-p)) : Realizes n (m ::ₘ t ::ₘ r) := by
  apply flower_length_recurrence m t ht tm _ (fun k => TwoPetals (n := n) r k (m+t-k)) _ _ _ _ p h lo hi ok
  · intro H; exact read_petals (by simpa using H) (by omega) (by omega)
  · intro H; have out := read_petals H (by omega) (by omega)
    simpa [cons_swap t m] using out
  · intro k H; obtain ⟨P,c,A,B,l,nd,la,lb,e⟩ := H
    by_cases bound : k ≤ m+t
    · have eq : m+t-(m+t-k) = k := by omega
      rw [eq]; exact petals_flip ⟨P,c,A,B,l,nd,la,lb,e⟩
    · omega
  · intro k i H lk km oi ik it
    by_cases done : k=t
    · subst k; left
      have out := read_petals H (by omega) (by omega)
      simpa [cons_swap t m] using out
    · exact reflection r ht lk km done oi ik it H

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

theorem packed_cycle_count {n : ℕ} (P : Family (Fin n)) : (covered P).card=(lengths P).sum := by
  induction P using Multiset.induction_on with
  | empty => simp [covered,lengths]
  | cons A P ih =>
    change ((A ::ₘ P).bind _).card = ((A ::ₘ P).map _).sum
    rw [cons_bind,card_add,(cycle_degrees A).1,map_cons,sum_cons]
    exact congrArg (A.length+·) ih

private theorem finishChain_route_size {V} (u v : V) (I : List V) : (route u I v).card=I.length+1 := by
  induction I generalizing u with
  | nil => simp [route]
  | cons a I ih => simp [route,ih]

theorem chain_packing_size {n t m : ℕ} {r : Multiset ℕ} {v : Fin n} {rows : List (ChainLink (Fin n))}
    {X Y : List (Fin n)} {C : Family (Fin n)} (src : ChainPacking r v rows X Y C)
    (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m) :
    (X.length+1)+(Y.length+1)+(chainColorWord ChainLink.red rows).length+
      (chainColorWord ChainLink.blue rows).length+(lengths C).sum=t+m := by
  obtain ⟨P,len,_,_,_,full⟩ := src
  have z := off_card full
  simp only [card_add,packed_cycle_count,len,all,finishChain_route_size,chain_edge_size] at z
  omega

theorem ring_packing_size {n t m : ℕ} {r : Multiset ℕ} {v : Fin n} {rows : List (ChainLink (Fin n))}
    {Z W : List (Fin n)} (src : MarkedRing r v rows Z W) (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m) :
    (Z.length+1)+(W.length+1)+(chainColorWord ChainLink.red rows).length+
      (chainColorWord ChainLink.blue rows).length=t+m := by
  obtain ⟨P,len,_,full⟩ := src
  have z := off_card full
  simp only [card_add,packed_cycle_count,len,all,finishChain_route_size,chain_edge_size] at z
  omega

theorem finish_marked_ring {n t m : ℕ} {r : Multiset ℕ} (v : Fin n) (rows : List (ChainLink (Fin n)))
    (Z W : List (Fin n)) (src : MarkedRing r v rows Z W) (ne : rows ≠ [])
    (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m) (room : t+m ≤ n+1) (ht : 6 ≤ t) (order : t ≤ m)
    (red : (chainColorWord ChainLink.red rows).length+2 ≤ t)
    (blue : (chainColorWord ChainLink.blue rows).length+2 ≤ m) : Realizes n (t ::ₘ m ::ₘ r) := by
  cases rows with
  | nil => contradiction
  | cons row rows =>
    have size := ring_packing_size src all
    by_cases single : rows=[]
    · subst rows
      exact read_base_ring v row Z W src (by simpa [chainColorWord,Nat.add_assoc] using size) ht order
    have red' : (chainColorWord ChainLink.red rows).length+2 ≤ t := by
      change (row.root :: (row.red++chainColorWord ChainLink.red rows)).length+2 ≤ t at red
      simp at red; omega
    have blue' : (chainColorWord ChainLink.blue rows).length+2 ≤ m := by
      change (row.root :: (row.blue++chainColorWord ChainLink.blue rows)).length+2 ≤ m at blue
      simp at blue; omega
    obtain ⟨X,Y,c⟩|⟨A,B,next⟩ := split_marked_ring v row rows Z W src (by omega) single
    · have total := chain_packing_size c all
      obtain done|⟨A,B,next,_⟩ := close_fitting_chain v rows X Y c single (by simpa [lengths] using total) red' blue' ht order
      · exact done
      · exact finish_marked_ring v rows A B next single all room ht order red' blue'
    · exact finish_marked_ring v rows A B next single all room ht order red' blue'
termination_by rows.length

theorem finish_fitting_chain {n t m : ℕ} {r : Multiset ℕ} (v : Fin n) (rows : List (ChainLink (Fin n)))
    (X Y : List (Fin n)) (src : ChainPacking r v rows X Y 0) (ne : rows ≠ [])
    (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m) (room : t+m ≤ n+1) (ht : 6 ≤ t) (order : t ≤ m)
    (red : (chainColorWord ChainLink.red rows).length+2 ≤ t)
    (blue : (chainColorWord ChainLink.blue rows).length+2 ≤ m) : Realizes n (t ::ₘ m ::ₘ r) := by
  obtain done|⟨A,B,ring,_⟩ := close_fitting_chain v rows X Y src ne
    (by simpa [lengths] using chain_packing_size src all) red blue ht order
  · exact done
  · exact finish_marked_ring v rows A B ring ne all room ht order red blue

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

def LastChainCompletion {n : ℕ} (r : Multiset ℕ) (t m : ℕ) : Prop :=
  ∀ v X Y (S : KCycle n), ChainPacking r v [] X Y {S} → Realizes n (t ::ₘ m ::ₘ r)

theorem lengths_sum_lower {n : ℕ} (C : Family (Fin n)) : 3*C.card ≤ (lengths C).sum := by
  induction C using Multiset.induction_on with
  | empty => simp [lengths]
  | cons A C ih =>
    have lo : 3 ≤ A.length := A.isCycle.three_le_length
    change 3*(A ::ₘ C).card ≤ ((A ::ₘ C).map SimpleGraph.Cycle.length).sum
    rw [card_cons,map_cons,sum_cons]; change 3*C.card ≤ (C.map SimpleGraph.Cycle.length).sum at ih; omega

private theorem choose_end_cut (t m R B x y s k a : ℕ) (lo : 3 ≤ x ∧ 3 ≤ y ∧ 3 ≤ s ∧ 3*k ≤ a)
    (total : x+y+R+B+(s+a)=t+m) (red : R+(k+1)+2 ≤ t) (blue : B+(k+1)+2 ≤ m) :
    ∃ i j, 0 < i ∧ 0 < j ∧ x=i+j ∧ (i+R)+k+2 ≤ t ∧ (j+B)+k+2 ≤ m := by
  let i := max 1 (x-(m-B-k-2))
  exact ⟨i,x-i,by dsimp [i]; omega⟩

theorem finish_detached_chain {n t m : ℕ} {r : Multiset ℕ}
    (last : LastChainCompletion (n := n) r t m) (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m)
    (room : t+m ≤ n+1) (ht : 6 ≤ t) (order : t ≤ m)
    (v : Fin n) (rows : List (ChainLink (Fin n))) (X Y : List (Fin n)) (C : Family (Fin n))
    (src : ChainPacking r v rows X Y C) (active : rows≠[] ∨ C≠0)
    (red : (chainColorWord ChainLink.red rows).length+C.card+2 ≤ t)
    (blue : (chainColorWord ChainLink.blue rows).length+C.card+2 ≤ m) :
    Realizes n (t ::ₘ m ::ₘ r) := by
  classical
  by_cases empty : C=0
  · subst C
    exact finish_fitting_chain v rows X Y src (active.resolve_right (by simp)) all room ht order
      (by simpa using red) (by simpa using blue)
  obtain ⟨S,hs⟩ := exists_mem_of_ne_zero empty
  let P := C.erase S
  have head : S ::ₘ P=C := cons_erase hs
  have input : ChainPacking r v rows X Y (S ::ₘ P) := head ▸ src
  by_cases done : rows=[] ∧ P=0
  · obtain ⟨e,hp⟩ := done
    subst rows; rw [hp] at input; exact last v X Y S (by simpa using input)
  have total := chain_packing_size input all
  have px : 2 ≤ X.length := by obtain ⟨_,_,h,_⟩ := src; exact h
  have py : 2 ≤ Y.length := by obtain ⟨_,_,_,h,_⟩ := src; exact h
  have ls : 3 ≤ S.length := S.isCycle.three_le_length
  have card : C.card=P.card+1 := by rw [←head,card_cons]
  have sum : (lengths (S ::ₘ P)).sum=S.length+(lengths P).sum := by simp [lengths]
  rw [sum] at total
  obtain ⟨i,j,hi,hj,ij,fr,fb⟩ := choose_end_cut t m _ _ _ _ _ _ _
    ⟨by omega,by omega,ls,lengths_sum_lower P⟩ total (by omega) (by omega)
  obtain ⟨W,_,h⟩|⟨row,W,li,lj,_,h⟩ := absorb_with_lengths input i j hi hj ij
  · exact finish_detached_chain last all room ht order v rows W Y P h (by tauto) (by omega) (by omega)
  · have rr : (chainColorWord ChainLink.red (row::rows)).length =
        i+(chainColorWord ChainLink.red rows).length := by
      change (row.root :: (row.red++chainColorWord ChainLink.red rows)).length = _; simp; omega
    have bb : (chainColorWord ChainLink.blue (row::rows)).length =
        j+(chainColorWord ChainLink.blue rows).length := by
      change (row.root :: (row.blue++chainColorWord ChainLink.blue rows)).length = _; simp; omega
    exact finish_detached_chain last all room ht order v (row::rows) W Y P h (.inl (by simp)) (by rw [rr]; exact fr) (by rw [bb]; exact fb)
termination_by C.card
decreasing_by all_goals change P.card < C.card; omega

theorem one_junction_of_last
    (last : ∀ {n t m : ℕ} (r : Multiset ℕ), (allEdges (Fin n)).card - n / 2 =r.sum+t+m →
      t+m ≤ n+1 → 6 ≤ t → t ≤ m → LastChainCompletion (n := n) r t m) :
    OneJunctionCompletion := by
  intro n m t Q D z pack size ht order room disc cover du other _
  obtain ⟨X,Y,C,h,nonempty,budget,_⟩ := read_disconnected_chain Q D z pack disc du other cover
  have all := (off_card pack).symm
  simp only [card_add,packed_cycle_count,size] at all
  have exactSize : (allEdges (Fin n)).card - n / 2 =(lengths Q).sum+t+m := by omega
  exact finish_detached_chain (last (lengths Q) exactSize (by omega) ht order) exactSize (by omega) ht order
    z [] X Y C h (.inr nonempty) (by simpa [chainColorWord] using budget) (by simpa [chainColorWord] using (le_trans budget order))

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph

def fourStubs {V} (a b c d p q r s : V) : Multiset (Sym2 V) := {s(a,p)}+{s(b,q)}+{s(c,r)}+{s(d,s)}

theorem four_stub_transfer {V} [DecidableEq V] [Fintype V] (P : Family V) (u v p q r s : V)
    (K : Multiset (Sym2 V)) (du : (leaveEnds K).count u=0) (dv : (leaveEnds K).count v=2)
    (away : v≠u ∧ v≠p ∧ v≠q ∧ v≠r ∧ v≠s)
    (pack : covered P+(fourStubs u u u u p q r s+K) ∈ offMatch V) :
    ∃ Q : Family V, Q.map SimpleGraph.Cycle.length=P.map SimpleGraph.Cycle.length ∧
      let ok := fun a b c d => covered Q+(fourStubs a b c d p q r s+K) ∈ offMatch V
      ok v v u u ∨ ok u u v v ∨ ok v u v u ∨ ok v u u v ∨ ok u v v u ∨ ok u v u v := by
  classical
  let E := fourStubs u u u u p q r s+K
  have add (w : V) (A B : Multiset (Sym2 V)) :
      (leaveEnds (A+B)).count w=(leaveEnds A).count w+(leaveEnds B).count w := by simp only [leaveEnds,add_bind,count_add]
  have one (x a b : V) : (leaveEnds ({s(a,b)} : Multiset (Sym2 V))).count x =
      (if x=a then 1 else 0)+(if x=b then 1 else 0) := by
    simpa [route] using count_route a b x []
  obtain ⟨Q,R,w,z,wz,_,_,eq,len,done,_⟩ := transfer_incident_pair P E pack u v (by
    simp only [E,fourStubs,add,one,away.1,away.2.1,away.2.2.1,away.2.2.2.1,away.2.2.2.2,if_false,if_true,dv,du]; omega)
  have options {i : V} (h : s(u,i) ∈ E) : i=p ∨ i=q ∨ i=r ∨ i=s := by
    rcases mem_add.mp h with h|h
    · simp [fourStubs] at h; grind
    · have mem : u ∈ leaveEnds K := mem_bind.mpr ⟨_,h,Sym2.mem_toMultiset.mpr (Sym2.mem_mk_left ..)⟩
      exact False.elim ((count_pos.mpr mem).ne' du)
  have wopt := options (eq ▸ mem_cons_self ..)
  have zopt := options (eq ▸ mem_cons_of_mem (mem_cons_self ..))
  have finish (a b c d : V) (rest : Multiset (Sym2 V))
      (old : E={s(u,w)}+{s(u,z)}+rest) (new : fourStubs a b c d p q r s+K={s(v,w)}+{s(v,z)}+rest) :
      covered Q+(fourStubs a b c d p q r s+K) ∈ offMatch V := by
    have er : R=rest := by
      apply add_left_cancel (a := ({s(u,w)}+{s(u,z)} : Multiset (Sym2 V)))
      rw [←old,eq,←singleton_add,←singleton_add]; ac_rfl
    rw [new,←er]; simpa only [←singleton_add,add_assoc] using done
  refine ⟨Q,len,?_⟩
  dsimp only
  rcases wopt with hw|hw|hw|hw <;> rcases zopt with hz|hz|hz|hz <;> subst w <;> subst z
  all_goals first
    | contradiction
    | (left; apply finish _ _ _ _ ({s(u,r)}+{s(u,s)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)
    | (right; left; apply finish _ _ _ _ ({s(u,p)}+{s(u,q)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)
    | (right; right; left; apply finish _ _ _ _ ({s(u,q)}+{s(u,s)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)
    | (right; right; right; left; apply finish _ _ _ _ ({s(u,q)}+{s(u,r)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)
    | (right; right; right; right; left; apply finish _ _ _ _ ({s(u,p)}+{s(u,s)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)
    | (right; right; right; right; right; apply finish _ _ _ _ ({s(u,p)}+{s(u,r)}+K) <;> simp only [E,fourStubs] <;> ac_rfl)

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachTransfer

private theorem tips {V} (X : List V) (h : 2 ≤ X.length) : ∃ a I b, X=a::(I++[b]) := by
  obtain ⟨a,K,rfl⟩ := List.exists_cons_of_ne_nil (show X≠[] by rintro rfl; simp at h)
  obtain ⟨b,J,hJ⟩ := List.exists_cons_of_ne_nil (show K.reverse≠[] by simp; rintro rfl; simp at h)
  exact ⟨a,J.reverse,b,by simpa using congrArg (fun L => a::L.reverse) hJ⟩

private theorem loop_edges {V} (u a b : V) (I : List V) :
    route u (a::(I++[b])) u = {s(u,a)}+{s(u,b)}+route a I b := by
  rw [route,route_split a b u I [],route,←singleton_add,Sym2.eq_swap (a := b) (b := u)]; ac_rfl

private theorem detached_polygon {n} (u : Fin n) (Y : List (Fin n)) (nd : (u::Y).Nodup)
    (lo : 2 ≤ Y.length) : ∃ B : KCycle n, (B.edges : Multiset _) = route u Y u ∧
      spareVertices ({B} : Family (Fin n))={u}+(Y : Multiset (Fin n)) := by
  obtain ⟨B,_,edges⟩ := realize_polygon u Y nd lo
  refine ⟨B,edges,Multiset.ext.mpr (fun x => ?_)⟩
  have count := spare_degrees ({B} : Family (Fin n)) x
  have only : covered ({B} : Family (Fin n))=route u Y u := by simpa [covered] using edges
  rw [only,count_route] at count
  rw [count_add]; by_cases h : x=u <;> simp [h] at count ⊢ <;> omega

theorem repair_last_even {n} {r : Multiset ℕ} (u : Fin n) (X Y : List (Fin n)) (S : KCycle n)
    (src : ChainPacking r u [] X Y {S}) (even : S.length%2=0) :
    (∃ (v : Fin n) (A Z : List (Fin n)), ChainPacking r v [] A Z 0 ∧ (Z.length+1)%2=0) ∨
    (∃ (v : Fin n) (A Z : List (Fin n)) (B : KCycle n), ChainPacking r v [] A Z {B} ∧ (Z.length+1)%2=0) := by
  classical
  obtain ⟨P,len,xlo,ylo,nd,full⟩ := src
  obtain ⟨a,I,b,rfl⟩ := tips X xlo
  obtain ⟨c,J,d,rfl⟩ := tips Y ylo
  obtain ⟨v,e,L,f,sv,se,sl⟩ := spare_word S 0
  let X := a::(I++[b])
  let Y := c::(J++[d])
  let Z := e::(L++[f])
  have sv' : spareVertices ({S} : Family (Fin n))={v}+(Z : Multiset (Fin n)) := by
    simpa [Z,spareVertices] using sv
  let U : Multiset (Fin n) := {u}+X+Y+({v}+(Z : Multiset (Fin n)))
  have unique : U.Nodup := by simpa only [chainVertices,add_zero,sv',U,X,Y] using nd
  have z2 : 2 ≤ Z.length := by simp [Z]
  have zev : (Z.length+1)%2=0 := by simp [Z] at sl ⊢; omega
  have names : (u::v::a::b::c::d::(I++J++Z)).Nodup := by
    change (((u::v::a::b::c::d::(I++J++Z)):List (Fin n)):Multiset (Fin n)).Nodup
    convert unique using 1
    simp only [U,X,Y,←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at names
  let K := route a I b+route c J d+route v Z v
  have counts (w : Fin n) (wa : w≠a) (wb : w≠b) (wc : w≠c) (wd : w≠d)
      (wI : w∉I) (wJ : w∉J) (wZ : w∉Z) :
      (leaveEnds K).count w = if w=v then 2 else 0 := by
    have add (A B : Multiset (Sym2 (Fin n))) : (leaveEnds (A+B)).count w=(leaveEnds A).count w+(leaveEnds B).count w := by
      simp only [leaveEnds,add_bind,count_add]
    simp [K,add,count_route,wa,wb,wc,wd,wI,wJ,wZ]; split_ifs <;> omega
  have only : covered ({S} : Family (Fin n))=route v Z v := by simpa [covered,Z] using se
  obtain ⟨Q,lQ,res⟩ := four_stub_transfer P u v a b c d K
    (by rw [counts u (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto),if_neg (by tauto)])
    (by rw [counts v (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) (by tauto),if_pos rfl])
    (by grind) (by convert full using 1; simp only [chainStart,chainLinks,add_zero,only,loop_edges,K,fourStubs]; ac_rfl)
  have makeSpare (A B : List (Fin n)) (a2 : 2 ≤ A.length) (b2 : 2 ≤ B.length)
      (verts : (A : Multiset (Fin n))+B=(X : Multiset (Fin n))+Y)
      (repack : covered Q+(route v A v+route u B u+route v Z v) ∈ offMatch (Fin n)) :
      ∃ (v : Fin n) (A Z : List (Fin n)) (B : KCycle n), ChainPacking r v [] A Z {B} ∧ (Z.length+1)%2=0 := by
    have eq : {v}+(A : Multiset (Fin n))+Z+({u}+(B : Multiset (Fin n)))=U := by
      calc _ = {u}+((A : Multiset (Fin n))+B)+({v}+(Z : Multiset (Fin n))) := by ac_rfl
           _ = U := by rw [verts]; unfold U; ac_rfl
    have sub : {u}+(B : Multiset (Fin n)) ≤ U := eq ▸ Multiset.le_add_left _ _
    have nb : (u::B).Nodup := by
      change ((u :: B : List (Fin n)) : Multiset (Fin n)).Nodup
      rw [←Multiset.cons_coe,←singleton_add]; exact Multiset.nodup_of_le sub unique
    obtain ⟨T,et,vt⟩ := detached_polygon u B nb b2
    refine ⟨v,A,Z,T,⟨Q,lQ.trans len,a2,z2,by simpa only [chainVertices,add_zero,vt,eq] using unique,?_⟩,zev⟩
    convert repack using 1; simp only [chainStart,chainLinks,add_zero,covered,singleton_bind,et]; ac_rfl
  have joined (p q h k : Fin n) (A B : List (Fin n))
      (verts : (p::(A++[q]) : List (Fin n))+(h::(B++[k]) : Multiset (Fin n))=(X : Multiset (Fin n))+Y)
      (paths : route p A q+route h B k=route a I b+route c J d)
      (repack : covered Q+(fourStubs v u u v p q h k+K) ∈ offMatch (Fin n)) :
      ∃ (v : Fin n) (A Z : List (Fin n)), ChainPacking r v [] A Z 0 ∧ (Z.length+1)%2=0 := by
    let W := p :: (A++q::u::h::(B++[k]))
    have word : (W : Multiset (Fin n)) = {u}+((X : Multiset (Fin n))+Y) := by
      rw [←verts]; simp only [W,←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    refine ⟨v,W,Z,⟨Q,lQ.trans len,by simp [W]; omega,z2,?_,?_⟩,zev⟩
    · simp only [chainVertices,add_zero,spareVertices,zero_bind,word]
      convert unique using 1; unfold U; ac_rfl
    · convert repack using 1; simp only [chainStart,chainLinks,covered,zero_bind,add_zero]
      unfold W; rw [route,route_split p q v A (u::h::(B++[k])),route,route,route,route_split h k v B [],route]
      unfold K fourStubs; rw [←paths]
      rw [show route v Z v = {s(v,e)}+route e (L++[f]) v by rw [show Z=e::(L++[f]) from rfl,route,singleton_add]]
      simp only [←singleton_add]; rw [Sym2.eq_swap (a := q) (b := u),Sym2.eq_swap (a := k) (b := v)]; ac_rfl
  rcases res with h|h|h|h|h|h
  · apply Or.inr; apply makeSpare X Y xlo ylo rfl
    convert h using 1; simp only [X,Y,loop_edges,fourStubs,K]; ac_rfl
  · apply Or.inr; apply makeSpare Y X ylo xlo (add_comm ..)
    convert h using 1; simp only [X,Y,loop_edges,fourStubs,K]; ac_rfl
  · left; apply joined a b d c I J.reverse _ _ (by convert h using 1; unfold fourStubs; ac_rfl)
    · simp only [X,Y,←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_reverse,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    · rw [route_reverse]
  · exact Or.inl (joined a b c d I J rfl rfl h)
  · left; apply joined b a d c I.reverse J.reverse _ _ (by convert h using 1; unfold fourStubs; ac_rfl)
    · simp only [X,Y,←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_reverse,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    · rw [route_reverse,route_reverse]
  · left; apply joined b a c d I.reverse J _ _ (by convert h using 1; unfold fourStubs; ac_rfl)
    · simp only [X,Y,←Multiset.cons_coe,←Multiset.coe_add,Multiset.coe_reverse,Multiset.coe_nil,←singleton_add,add_zero]; ac_rfl
    · rw [route_reverse]

end EvenJoinProof.AlspachSwitch

namespace EvenJoinProof.AlspachSwitch
open Multiset SimpleGraph AlspachConjecture EvenJoinProof.AlspachTransfer

private theorem finish_flower_chain {n m t : ℕ} {r : Multiset ℕ} (u : Fin n) (X Y : List (Fin n))
    (src : ChainPacking r u [] X Y 0) (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m)
    (ht : 6 ≤ t) (order : t ≤ m) (safe : t%2=1 ∨ m%2=1 ∨ (Y.length+1)%2=0) :
    Realizes n (t ::ₘ m ::ₘ r) := by
  have sizes : (X.length+1)+(Y.length+1)=t+m := by
    simpa only [chainColorWord,List.flatMap_nil,List.length_nil,add_zero,lengths,map_zero,sum_zero] using chain_packing_size src all
  obtain ⟨P,len,lx,ly,nd,full⟩ := src
  have petal : TwoPetals (n := n) r (X.length+1) (Y.length+1) := by
    refine ⟨P,u,X,Y,len,?_,rfl,rfl,?_⟩
    · change (((u::(X++Y)):List (Fin n)):Multiset (Fin n)).Nodup
      simpa only [chainVertices,spareVertices,zero_bind,add_zero,←Multiset.cons_coe,←Multiset.coe_add,
        ←singleton_add,add_assoc] using nd
    · simpa only [chainStart,chainLinks,covered,zero_bind,add_zero] using full
  have swapped : TwoPetals (n := n) r (Y.length+1) (X.length+1) := by
    obtain ⟨Q,v,A,B,l,good,a,b,e⟩ := petal
    exact ⟨Q,v,B,A,l,(List.perm_append_comm.cons v).nodup_iff.mp good,b,a,by rw [add_comm (route v B v)]; exact e⟩
  have read {p q : ℕ} (W : TwoPetals (n := n) r p q) (lo : 3 ≤ p) (sum : p+q=t+m)
      (bound : p ≤ m) (par : m%2=1 ∨ t%2=1 ∨ p%2=0) : Realizes n (t ::ₘ m ::ₘ r) := by
    have src' : TwoPetals (n := n) r p (m+t-p) := by rwa [show m+t-p=q by omega]
    have win := prescribed_flower r ht order lo bound par src'
    simpa only [cons_swap m t] using win
  by_cases p : X.length ≤ Y.length
  · exact read petal (by omega) sizes (by omega) (by omega)
  · exact read swapped (by omega) (by omega) (by omega) (by omega)

private theorem finish_last_safe {n t m : ℕ} {r : Multiset ℕ} (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m)
    (room : t+m ≤ n+1) (ht : 6 ≤ t) (order : t ≤ m) (u : Fin n) (X Y : List (Fin n)) (S : KCycle n)
    (src : ChainPacking r u [] X Y {S}) (safe : t%2=1 ∨ m%2=1 ∨ (Y.length+1)%2=0) :
    Realizes n (t ::ₘ m ::ₘ r) := by
  have total : X.length+1+(Y.length+1)+S.length=t+m := by simpa [chainColorWord,lengths] using chain_packing_size src all
  have bounds : 2 ≤ X.length ∧ 2 ≤ Y.length := by
    obtain ⟨_,_,xlo,ylo,_,_⟩ := src
    exact ⟨xlo,ylo⟩
  have sl : 3 ≤ S.length := S.isCycle.three_le_length
  let i := max 1 (X.length+1-(m-2))
  let j := X.length+1-i
  have lim : 0 < i ∧ 0 < j ∧ X.length+1=i+j ∧ i+2 ≤ t ∧ j+2 ≤ m := by dsimp [i,j]; omega
  have source : ChainPacking r u [] X Y (S ::ₘ 0) := by simpa using src
  rcases absorb_with_lengths source i j lim.1 lim.2.1 lim.2.2.1 with ⟨W,_,h⟩|⟨row,W,li,lj,_,h⟩
  · exact finish_flower_chain u W Y h all ht order safe
  · apply finish_fitting_chain u [row] W Y h (by simp) all room ht order
    · simp [chainColorWord] at *; omega
    · simp [chainColorWord] at *; omega

theorem last_chain_complete {n t m : ℕ} (r : Multiset ℕ) (all : (allEdges (Fin n)).card - n / 2 =r.sum+t+m)
    (room : t+m ≤ n+1) (ht : 6 ≤ t) (order : t ≤ m) : LastChainCompletion (n := n) r t m := by
  intro u X Y S src
  by_cases safe : t%2=1 ∨ m%2=1 ∨ (Y.length+1)%2=0
  · exact finish_last_safe all room ht order u X Y S src safe
  by_cases other : (X.length+1)%2=0
  · have swap : ChainPacking r u [] Y X {S} := by
      obtain ⟨P,len,xl,yl,nd,pack⟩ := src
      refine ⟨P,len,yl,xl,?_,?_⟩
      · convert nd using 1; ac_rfl
      · convert pack using 1; simp only [chainStart]; ac_rfl
    exact finish_last_safe all room ht order u Y X S swap (.inr (.inr other))
  have total : X.length+1+(Y.length+1)+S.length=t+m := by simpa [chainColorWord,lengths] using chain_packing_size src all
  rcases repair_last_even u X Y S src (by omega) with ⟨v,A,Z,h,e⟩|⟨v,A,Z,B,h,e⟩
  · exact finish_flower_chain v A Z h all ht order (.inr (.inr e))
  · exact finish_last_safe all room ht order v A Z B h (.inr (.inr e))

theorem join_cycles : EvenJoinProof.AlspachTransfer.JoinStatement :=
  join_of_one_junction (one_junction_of_last last_chain_complete)

end EvenJoinProof.AlspachSwitch
end

section
/- Numerical constraints for the path and ladder plans. -/
namespace EvenCounts

def PathPlan (r k q b t u v : Nat) : Prop :=
  t ≤ 2 ∧ k + t < r ∧ t + v ≤ b ∧ t ≤ u ∧ u ≤ q + t ∧
  2*u + 3*v + 2 = k+t ∧ (b-t-v) % 2 = 0

def LadderPlan (r k q b t u v : Nat) : Prop :=
  t ≤ 2 ∧ k + t < r ∧ t + v ≤ b ∧ u ≤ q ∧
  2*u + 3*v + k + t = r ∧ (b-t-v) % 2 = 0

theorem splitCounts (X q b : Nat) (hx : 1 ≤ X) (hb : 1 ≤ b)
    (hs : X + 5 ≤ 2*q + 3*b) :
    ∃ t u v : Nat, t ≤ 2 ∧ t+v ≤ b ∧ u ≤ q ∧ 2*u + 3*v + t = X := by
  by_cases h : X / 3 + X % 3 ≤ b
  · exact ⟨X % 3, 0, X / 3, by omega⟩
  · let j := min b (X / 3)
    let v := j - (X-j)%2
    have hmin : j = b ∨ j = X / 3 := by unfold j; omega
    have hj : j ≤ b ∧ j ≤ X / 3 := by unfold j; omega
    refine ⟨0,(X-3*v)/2,v,?_⟩
    unfold v
    rcases hmin with h1|h1 <;> omega

theorem plans (r k q b d : Nat) (hr : 5 ≤ r) (hk : 3 ≤ k) (hk' : k+3 ≤ r)
    (hb : 1 ≤ b) (hd : 2 ≤ d) (hs : 2*q+3*b+k = d*r) :
    (d*r % 2 = 0 → ∃ t u v, PathPlan r k q b t u v) ∧
    (d*r % 2 = r % 2 → ∃ t u v, LadderPlan r k q b t u v) := by
  have h2 : 2*r ≤ d*r := Nat.mul_le_mul_right r hd
  constructor
  · intro he
    obtain ⟨t,u,v,ht,hb',hu,h⟩ :=
      splitCounts (k-2) q b (by omega) hb (by omega)
    exact ⟨t,u+t,v,by unfold PathPlan; omega⟩
  · intro he
    obtain ⟨t,u,v,ht,hb',hu,h⟩ :=
      splitCounts (r-k) q b (by omega) hb (by omega)
    exact ⟨t,u,v,by unfold LadderPlan; omega⟩

theorem largePair (r a b : Nat) (ha : 6 ≤ a) (hab : a ≤ b)
    (hb : b + 2 ≤ 2*r) (he : (a+b)%2 = 0) (hs : 2*r+2 ≤ a+b) :
    ∃ x y : Nat, 4 ≤ x ∧ x ≤ a ∧ b ≤ y ∧ y ≤ 2*r ∧ x+y = a+b ∧
      x%2 = 0 ∧ y%2 = 0 ∧ (x=4 ∨ y=2*r) := by
  by_cases h : a+b = 2*r+2
  · exact ⟨4,2*r-2,by omega⟩
  · exact ⟨a+b-2*r,2*r,by omega⟩

end EvenCounts

namespace EvenCounts

def Good (n : Nat) (L : List Nat) : Prop :=
  ∀ x ∈ L, 4 ≤ x ∧ x ≤ n ∧ x%2 = 0

def cost (n x : Nat) : Nat := if x=4 ∨ x=n then 0 else x-3

def weight (n : Nat) (L : List Nat) := (L.map (cost n)).sum

/-- Every ordered pair of nontrivial lengths in the core has the smaller one
equal to 6, and the pair fits in n vertices. -/
def Core (n : Nat) (L : List Nat) : Prop :=
  ∀ (a b : Nat) (R : List Nat), L.Perm (a::b::R) →
    6 ≤ a → a ≤ b → b < n → a=6 ∧ a+b ≤ n

private theorem permSum {A B : List Nat} (p : A.Perm B) : A.sum = B.sum := by
  induction p with
  | nil => rfl
  | cons x h ih => simp [ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans h h' ih ih' => exact ih.trans ih'

theorem reduceLists (r : Nat) (hr : 5 ≤ r) (P : List Nat → Prop)
    (perm : ∀ {L M : List Nat}, L.Perm M → P M → P L)
    (base : ∀ L, Good (2*r) L → L.sum = 2*r*(r-1) → Core (2*r) L → P L)
    (balance : ∀ (x a b y : Nat) (R : List Nat),
      4 ≤ x → x ≤ a → a ≤ b → b ≤ y → y ≤ 2*r →
      x%2=0 → a%2=0 → b%2=0 → y%2=0 →
      x+y=a+b → 2*r < x+y → P (x::y::R) → P (a::b::R))
    (merge : ∀ (a b : Nat) (R : List Nat),
      8 ≤ a → a ≤ b → a+b ≤ 2*r → a%2=0 → b%2=0 →
      P (4::(a-4)::b::R) → P (a::b::R))
    (L : List Nat) (good : Good (2*r) L) (total : L.sum=2*r*(r-1)) : P L := by
  classical
  suffices aux : ∀ w : Nat, ∀ T : List Nat, weight (2*r) T = w →
      Good (2*r) T → T.sum=2*r*(r-1) → P T from aux _ L rfl good total
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro T wt gt st
    by_cases h : Core (2*r) T
    · exact base T gt st h
    unfold Core at h
    simp only [Classical.not_forall] at h
    obtain ⟨a,b,R,hp,ha,hab,hb,hbad⟩ := h
    apply perm hp
    have ea := gt a (hp.mem_iff.mpr (by simp))
    have eb := gt b (hp.mem_iff.mpr (by simp))
    have gr : Good (2*r) R := fun x hx => gt x (hp.mem_iff.mpr (by simp [hx]))
    have ss := permSum hp
    simp only [List.sum_cons] at ss
    have ww := permSum (hp.map (cost (2*r)))
    unfold weight at wt
    simp only [List.map_cons,List.sum_cons] at ww
    have ca : cost (2*r) a = a-3 := by unfold cost; split <;> omega
    have cb : cost (2*r) b = b-3 := by unfold cost; split <;> omega
    by_cases hs : 2*r < a+b
    · obtain ⟨x,y,hx,hxa,hby,hy,hxy,ex,ey,edge⟩ :=
        largePair r a b ha hab (by omega) (by omega) (by omega)
      refine balance x a b y R hx hxa hab hby hy ex ea.2.2 eb.2.2 ey hxy (by omega) ?_
      refine ih (weight (2*r) (x::y::R)) ?_ _ rfl ?_ ?_
      · simp only [weight,List.map_cons,List.sum_cons]
        rw [ca,cb] at ww
        unfold cost at ww wt ⊢
        split <;> split <;> omega
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl|rfl|hz
        · omega
        · omega
        · exact gr _ hz
      · simp only [List.sum_cons]; omega
    · have ha8 : 8 ≤ a := by omega
      refine merge a b R ha8 hab (by omega) ea.2.2 eb.2.2 ?_
      refine ih (weight (2*r) (4::(a-4)::b::R)) ?_ _ rfl ?_ ?_
      · simp only [weight,List.map_cons,List.sum_cons,cb]
        rw [ca,cb] at ww
        unfold cost at ww wt ⊢
        split <;> split <;> omega
      · intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl|rfl|rfl|hz
        · omega
        · omega
        · omega
        · exact gr _ hz
      · simp only [List.sum_cons]; omega

end EvenCounts
end

section
/- The two transfer obligations of the numeric reduction. -/
namespace A
open SimpleGraph Multiset AlspachConjecture

theorem balance {n x a b y : ℕ} (r : Multiset ℕ) (xa : x ≤ a) (ab : a ≤ b)
    (sum : x+y=a+b) (big : n+2 ≤ x+y) (src : Õ n (x ::ₘ y ::ₘ r)) :
    Õ n (a ::ₘ b ::ₘ r) := by
  classical
  obtain ⟨C,hd,lc⟩ := src
  obtain ⟨T,hT,hx,rest⟩ := (map_eq_cons SimpleGraph.Cycle.length C _ _).mpr lc
  obtain ⟨W,hW,hy,tail⟩ := (map_eq_cons SimpleGraph.Cycle.length (C.erase T) _ _).mpr rest
  let P := (C.erase T).erase W
  have f : Ø (T ::ₘ W ::ₘ P) := by simpa only [P,cons_erase hW,cons_erase hT] using hd
  let U := (Finset.univ : Finset (Fin n))
  have z : PairOK (U : Set (Fin n)) False P T W :=
    describe.mpr ⟨f,False.elim,Finset.subset_univ _,Finset.subset_univ _⟩
  have huge : U.card + 2 ≤ T.length + W.length := by simpa [U,hx,hy] using big
  obtain ⟨A,B,Q,g,u,v,l⟩ := interpolate (a-x) z (by omega) huge
  have la : A.length = a := by omega
  have lb : B.length = b := by omega
  have lp : lengths P = r := tail
  refine ⟨A ::ₘ B ::ₘ Q,(describe.mp g).1,?_⟩
  exact (show lengths (A ::ₘ B ::ₘ Q) = A.length ::ₘ B.length ::ₘ lengths Q from
    by simp [lengths]).trans (by rw [la,lb,show lengths Q = lengths P from l,lp])

theorem mergeFour {n a b : ℕ} (hn : Even n) (r : Multiset ℕ) (ha : 8 ≤ a) (hab : a ≤ b)
    (room : a+b ≤ n) (src : Õ n (4 ::ₘ (a-4) ::ₘ b ::ₘ r)) : Õ n (a ::ₘ b ::ₘ r) := by
  have h : Õ n ((4+(a-4)) ::ₘ b ::ₘ r) :=
    EvenJoinProof.AlspachSwitch.join_cycles n hn (by omega) r (a-4) b
      (by omega) (by omega) (by omega) (by omega) src
  rwa [show 4+(a-4)=a by omega] at h

def CoreCases (r : ℕ) : Prop :=
  ∀ L, EvenCounts.Good (2*r) L → L.sum = 2*r*(r-1) →
    EvenCounts.Core (2*r) L → Õ (2*r) (L : Multiset ℕ)

theorem reduce (r : ℕ) (hr : 5 ≤ r) (base : CoreCases r) (L : List ℕ)
    (good : EvenCounts.Good (2*r) L) (total : L.sum = 2*r*(r-1)) :
    Õ (2*r) (L : Multiset ℕ) := by
  apply EvenCounts.reduceLists r hr (fun M => Õ (2*r) M) _ base _ _ L good total
  · intro I J p h
    rwa [Multiset.coe_eq_coe.mpr p]
  · intro x a b y R hx xa ab by' yn ex ea eb ey sum big src
    exact balance (n:=2*r) (x:=x) (y:=y) (a:=a) (b:=b) R xa ab sum (by omega) src
  · intro a b R ha ab le _ _ src
    exact mergeFour (n:=2*r) (a:=a) (b:=b) (even_two_mul r) R ha ab le src

end A
end

section
/- From a free matching to the fixed pairs and list certificate. -/
namespace PairCycles
def Realizes (n : ℕ) (m : Multiset ℕ) : Prop :=
  ∃ L : List (List (Fin n)),
    ((∀ l ∈ L, 3 ≤ l.length ∧ l.Nodup ∧ ∀ p ∈ l.zip (l.rotate 1), p.1.val / 2 ≠ p.2.val / 2) ∧
      (L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)).Nodup ∧
      ∀ a b : Fin n, a.val / 2 ≠ b.val / 2 →
        s(a, b) ∈ L.flatMap fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2)) ∧
      ((L.map List.length : List ℕ) : Multiset ℕ) = m
end PairCycles
namespace FinalPairs
open SimpleGraph Equiv AlspachConjecture EvenJoinProof.AlspachSwitch
-- Source: @circular-reference-101, https://github.com/lefttosolve2/open-math-agents/blob/d45b0952157856984a89313df866b3454619617d/proofs/AlspachConjecture.alspach_conjecture.variants.even.R1.H1.R1.H1.lean
theorem cycleType_inv {n : ℕ} (hn : 0 < n) (σ : Perm (Fin n)) (hinv : ∀ x, σ (σ x) = x)
    (hfix : ∀ x, σ x ≠ x) : σ.cycleType = Multiset.replicate (n / 2) 2 := by
  have h2 : σ ^ 2 = 1 := by
    ext x
    simp [sq, Perm.mul_apply, hinv]
  have hne : σ ≠ 1 := fun h => hfix ⟨0, hn⟩ (by rw [h]; rfl)
  have ho : orderOf σ = 2 := orderOf_eq_prime h2 hne
  obtain ⟨k, hk⟩ := Perm.cycleType_prime_order (ho ▸ Nat.prime_two)
  have hs := Perm.sum_cycleType σ
  have hsupp : σ.support = Finset.univ :=
    Finset.eq_univ_of_forall (fun x => Perm.mem_support.mpr (hfix x))
  rw [hk, ho, hsupp, Multiset.sum_replicate, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hs
  rw [hk, ho]
  congr 1
  omega

/-- The standard pairing `2i ↔ 2i+1` on `Fin n`, `n` even. -/
def sfun {n : ℕ} (hn : Even n) (k : Fin n) : Fin n :=
  ⟨if k.val % 2 = 0 then k.val + 1 else k.val - 1, by
    obtain ⟨j, hj⟩ := hn
    have := k.isLt
    split_ifs <;> omega⟩

theorem sfun_val {n : ℕ} (hn : Even n) (k : Fin n) :
    (sfun hn k).val = if k.val % 2 = 0 then k.val + 1 else k.val - 1 := rfl

theorem sfun_inv {n : ℕ} (hn : Even n) (k : Fin n) : sfun hn (sfun hn k) = k := by
  apply Fin.ext
  rw [sfun_val, sfun_val]
  split_ifs <;> omega

theorem sfun_ne {n : ℕ} (hn : Even n) (k : Fin n) : sfun hn k ≠ k := by
  intro h
  have := congrArg Fin.val h
  rw [sfun_val] at this
  split_ifs at this <;> omega

/-- The cocktail-party graph. -/
def cocktail (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := a.val / 2 ≠ b.val / 2
  symm := ⟨fun _ _ h e => h e.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

theorem cocktail_adj_iff {n : ℕ} (hn : Even n) (a b : Fin n) :
    (cocktail n).Adj a b ↔ a ≠ b ∧ b ≠ sfun hn a := by
  show a.val / 2 ≠ b.val / 2 ↔ _
  simp only [ne_eq, Fin.ext_iff, sfun_val]
  split_ifs <;> omega
variable {n : ℕ}

lemma conjugate (hn : Even n) (f : Fin n → Fin n)
    (hfinv : Function.Involutive f) (hffix : ∀ x, f x ≠ x) :
    ∃ c : Perm (Fin n), ∀ x, f (c x) = c (sfun hn x) := by
  let fp : Perm (Fin n) := Function.Involutive.toPerm f hfinv
  let sp : Perm (Fin n) := Function.Involutive.toPerm (sfun hn) (sfun_inv hn)
  obtain ⟨c, hc⟩ : ∃ c : Perm (Fin n), c * sp * c⁻¹ = fp := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      exact ⟨1, Subsingleton.elim _ _⟩
    · apply isConj_iff.mp
      rw [Perm.isConj_iff_cycleType_eq,
        cycleType_inv hpos sp (sfun_inv hn) (sfun_ne hn),
        cycleType_inv hpos fp hfinv hffix]
  refine ⟨c,fun x => ?_⟩
  have h := congrArg (fun g : Perm (Fin n) => g (c x)) hc
  change fp (c x) = c (sp x)
  simpa [Perm.mul_apply] using h.symm

def polygon (l : List (Fin n)) := (l.zip (l.rotate 1)).map fun p => s(p.1,p.2)

lemma polygon_route (u : Fin n) (xs : List (Fin n)) :
    (polygon (u::xs) : Multiset (Sym2 (Fin n))) = route u xs u := by
  have aux (v : Fin n) (l : List (Fin n)) :
      (((v :: l).zip (l ++ [u])).map (fun p => s(p.1,p.2)) :
          Multiset (Sym2 (Fin n))) = route v l u := by
    induction l generalizing v with
    | nil => simp [route]
    | cons a l ih => simp only [List.cons_append,List.zip_cons_cons,List.map_cons,← Multiset.cons_coe,route,ih]
  simpa only [polygon,List.rotate_cons_succ,List.rotate_zero] using aux u xs

lemma read_family (c : Perm (Fin n)) (P : A.Ì (Fin n)) :
    ∃ L : List (List (Fin n)), (∀ l ∈ L, 3 ≤ l.length ∧ l.Nodup) ∧
      ((L.flatMap polygon : List (Sym2 (Fin n))) : Multiset _) =
        (A.Â P).map (Sym2.map c) ∧
      ((L.map List.length : List ℕ) : Multiset ℕ) = lengths P := by
  induction P using Multiset.induction_on with
  | empty => exact ⟨[],by simp,by simp [A.Â],by simp [lengths]⟩
  | cons C P ih =>
    obtain ⟨L,hL,eL,tL⟩ := ih
    obtain ⟨T,nd,lo,len,ed,_⟩ := read_polygon C C.base C.walk.start_mem_support
    refine ⟨((C.base::T).map c)::L,?_,?_,?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl|h
      · exact ⟨by simp; omega,(List.nodup_map_iff c.injective).mpr nd⟩
      · exact hL l h
    · simp only [List.flatMap_cons,List.map_cons,← Multiset.coe_add,polygon_route,
        A.Â,Multiset.cons_bind,Multiset.map_add,ed,map_route] at eL ⊢
      rw [eL]
    · simp [lengths,len,← Multiset.cons_coe] at tL ⊢
      exact tL

theorem toCertificate (hn : Even n) {m : Multiset ℕ} (h : A.Õ n m) :
    PairCycles.Realizes n m := by
  obtain ⟨P,hP,rfl⟩ := h
  have nd := Multiset.nodup_of_le (A.Ģ hP) (completeGraph (Fin n)).edgeFinset.nodup
  obtain ⟨M,⟨f,inv,fix,hM⟩,full⟩ := hP
  obtain ⟨c,hc⟩ := conjugate hn f inv fix
  obtain ⟨L,hL,he,hl⟩ := read_family c.symm P
  have mem (x y : Fin n) : s(x,y) ∈ L.flatMap polygon ↔ x.val/2 ≠ y.val/2 := by
    change s(x,y) ∈ (↑(L.flatMap polygon) : Multiset (Sym2 (Fin n))) ↔ (cocktail n).Adj x y
    rw [he,cocktail_adj_iff hn]
    have e := Multiset.count_map_eq_count' (Sym2.map c.symm) (A.Â P)
      (Sym2.map.injective c.symm.injective) s(c x,c y)
    simp only [Sym2.map_mk,Equiv.symm_apply_apply] at e
    rw [← Multiset.count_pos,e]
    have v := congrArg (Multiset.count s(c x,c y)) full
    rw [Multiset.count_add,hM,hc,A.ė] at v
    simp only [c.injective.eq_iff] at v
    by_cases xy : x = y
    · subst y
      have zero : (A.Â P).count s(c x,c x) = 0 := by rw [if_pos rfl] at v; omega
      simp [zero]
    by_cases q : sfun hn x = y
    · simp [q,xy] at v ⊢
      omega
    · simp [q,xy,Ne.symm q] at v ⊢
      omega
  refine ⟨L,⟨?_,?_,fun a b => (mem a b).mpr⟩,hl⟩
  · intro l h
    refine ⟨(hL l h).1,(hL l h).2,?_⟩
    intro p hp
    exact (mem p.1 p.2).mp (List.mem_flatMap.mpr ⟨l,h,List.mem_map.mpr ⟨p,hp,rfl⟩⟩)
  · have mnd := nd.map (Sym2.map.injective c.symm.injective)
    rw [← he] at mnd
    exact mnd
end FinalPairs
end

section
/- A packing which fills the even-order budget leaves an involution. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
abbrev Edges (V : Type) := Multiset (Sym2 V)
variable {V : Type}
def Packs (E : Edges V) (m : Multiset ℕ) : Prop :=
  ∃ P : Family V, covered P ≤ E ∧ lengths P = m

lemma empty (E : Edges V) : Packs E 0 := ⟨0,by simp [covered],by simp [lengths]⟩
lemma add {E F : Edges V} {m k : Multiset ℕ} (h : Packs E m) (g : Packs F k) :
    Packs (E+F) (m+k) := by
  obtain ⟨C,h,rfl⟩ := h
  obtain ⟨D,g,rfl⟩ := g
  exact ⟨C+D,by simpa only [covered,add_bind] using add_le_add h g,by simp [lengths]⟩
lemma mono {E F : Edges V} {m : Multiset ℕ} (h : Packs E m) (g : E ≤ F) :
    Packs F m := by
  obtain ⟨C,h,rfl⟩ := h
  exact ⟨C,h.trans g,rfl⟩

lemma packCycle {u : V} {l : List V} (nd : (u::l).Nodup) (size : 2 ≤ l.length) :
    Packs (route u l u) {l.length+1} := by
  obtain ⟨C,h,e⟩ := realize_polygon u l nd size
  exact ⟨{C},by simp [covered,e],by simp [lengths,h]⟩

lemma fullsize (n : ℕ) : (allEdges (Fin n)).card = n.choose 2 := by
  simp only [allEdges, Finset.card_val, completeGraph_eq_top,card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]

lemma perfect_ends [Fintype V] [DecidableEq V] {M : Edges V} (le : M ≤ allEdges V)
    (h : ∀ x, (leaveEnds M).count x = 1) : PerfectEdges M := by
  have nd := Multiset.nodup_of_le le (completeGraph V).edgeFinset.nodup
  have loop (x : V) : s(x,x) ∉ M := fun hx => (show x ≠ x from mem_edgeFinset.mp (mem_of_le le hx)) rfl
  have q (x : V) := (leaveNeighbors_card M x nd loop).trans (h x)
  choose m hm using fun x => Finset.card_eq_one.mp (q x)
  have mem (x y : V) : s(x,y) ∈ M ↔ m x = y := by
    have t : y ∈ leaveNeighbors M x ↔ m x = y := by simp [hm,eq_comm]
    simpa [leaveNeighbors] using t
  have adj (x) := (mem x (m x)).mpr rfl
  refine ⟨m,fun x => (mem _ _).mp (Sym2.eq_swap ▸ adj x),
    fun x z => loop x ((mem _ _).mpr z),fun x y => ?_⟩
  split_ifs with e
  · exact nodup_iff_count_eq_one.mp nd _ ((mem _ _).mpr e)
  · exact count_eq_zero.mpr (mt (mem _ _).mp e)

lemma complete {n : ℕ} (he : Even n) (P : Family (Fin n)) (le : covered P ≤ allEdges (Fin n))
    (total : (lengths P).sum = n.choose 2 - n/2) : A.Ø P := by
  obtain ⟨M,eq⟩ := exists_add_of_le le
  have sub : M ≤ allEdges (Fin n) := by rw [eq]; exact Multiset.le_add_left ..
  have pos (x : Fin n) : 0 < (leaveEnds M).count x := by
    have size : (leaveEnds (allEdges (Fin n))).count x = n-1 := by
      rw [← leaveNeighbors_card _ _ (completeGraph (Fin n)).edgeFinset.nodup (by simp [allEdges])]
      have e : leaveNeighbors (allEdges (Fin n)) x = Finset.univ.erase x := by
        ext y
        simp [leaveNeighbors,allEdges,ne_comm]
      rw [e,Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ,Fintype.card_fin]
    rw [eq,leaveEnds,add_bind,count_add] at size
    change (leaveEnds (covered P)).count x + (leaveEnds M).count x = n-1 at size
    rw [spare_degrees] at size
    have hx := x.isLt
    have := Nat.even_iff.mp he
    omega
  have tot := congrArg Multiset.card eq
  rw [fullsize,card_add,packed_cycle_count,total] at tot
  have c : (leaveEnds M).card ≤ n := by rw [leaveEnds_handshaking]; omega
  have d : (Finset.univ : Finset (Fin n)).val ≤ leaveEnds M := by
    apply le_iff_count.mpr
    intro x
    rw [nodup_iff_count_eq_one.mp Finset.univ.nodup x (Finset.mem_univ x)]
    exact pos x
  have same : (Finset.univ : Finset (Fin n)).val = leaveEnds M :=
    eq_of_le_of_card_le d (by simpa using c)
  refine ⟨M,perfect_ends sub ?_,eq.symm⟩
  intro x
  rw [← same]
  exact nodup_iff_count_eq_one.mp Finset.univ.nodup x (Finset.mem_univ x)

theorem ready {n : ℕ} (he : Even n) {m : Multiset ℕ} (sum : m.sum = n.choose 2 - n/2)
    (h : Packs (allEdges (Fin n)) m) : A.Õ n m := by
  obtain ⟨P,le,rfl⟩ := h
  exact ⟨P,complete he P le sum,rfl⟩

lemma total_formula (r : ℕ) (hr : 1 ≤ r) :
    (2*r).choose 2 - (2*r)/2 = 2*r*(r-1) := by
  rw [Nat.choose_two_right,show 2*r*(2*r-1) = 2*(2*r*(r-1)+r) from by
    rw [show 2*r-1=2*(r-1)+1 by omega]; ring]
  omega

theorem h4_of_core (base : ∀ r, 5 ≤ r → A.CoreCases r)
    (n : ℕ) (he : Even n) (hn : 10 ≤ n) (m : Multiset ℕ)
    (bounds : ∀ x ∈ m, 3 ≤ x ∧ x ≤ n) (ev : ∀ x ∈ m, Even x)
    (sum : m.sum = n.choose 2 - n/2) : PairCycles.Realizes n m := by
  obtain ⟨r,e⟩ := he
  rw [← two_mul] at e
  subst n
  apply FinalPairs.toCertificate (even_two_mul r)
  rw [← Multiset.coe_toList m]
  apply A.reduce r (by omega) (base r (by omega))
  · intro x hx
    have hy := Multiset.mem_toList.mp hx
    have := bounds x hy
    have := Nat.even_iff.mp (ev x hy)
    omega
  · rw [Multiset.sum_toList,sum,total_formula _ (by omega)]
end Lift
end

section
/- Two parallel rows of distinct vertices, with short caps. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {V : Type}
abbrev Cell (V : Type) := V × V
def bar (a : Cell V) : Edges V := {s(a.1,a.2)}
def link (a b : Cell V) : Edges V := {s(a.1,b.1),s(a.2,b.2)}
def tile (a b : Cell V) : Edges V := link a b + link a b.swap
def verts (L : List (Cell V)) := L.flatMap (fun p => [p.1,p.2])
def Clean (L : List (Cell V)) := (verts L).Nodup

def path {X : Type} {B : Type} [AddCommMonoid B] (g : X → X → B) (a : X) :
    List X → X → B
  | [], b => g a b
  | x::l, b => g a x + path g x l b

lemma path_add {X B : Type} [AddCommMonoid B] (g : X → X → B)
    (a b c : X) (xs ys : List X) :
    path g a (xs ++ b::ys) c = path g a xs b + path g b ys c := by
  induction xs generalizing a with
  | nil => simp [path]
  | cons x l ih => simp [path,ih,add_assoc]

lemma link_path (a b : Cell V) (xs : List (Cell V)) :
    path link a xs b =
      route a.1 (xs.map Prod.fst) b.1 + route a.2 (xs.map Prod.snd) b.2 := by
  induction xs generalizing a with
  | nil => simp [path,link,route]
  | cons x l ih =>
    simp only [List.map_cons,path,ih,route,link,← singleton_add]
    ac_rfl

lemma reverse_route (a b : V) (xs : List V) :
    route b xs.reverse a = route a xs b := route_reverse ..

lemma verts_bag (xs : List (Cell V)) :
    (verts xs : Multiset V) = (xs.map Prod.fst : Multiset V) + (xs.map Prod.snd : Multiset V) := by
  induction xs with
  | nil => simp [verts]
  | cons x l ih =>
    change (↑(x.1 :: x.2 :: verts l) : Multiset V) = _
    simp only [List.map_cons,← Multiset.cons_coe,ih,← singleton_add]
    ac_rfl

lemma rails (a b : Cell V) (xs : List (Cell V)) (X Y : List V)
    (clean : (verts (a :: (xs ++ [b])) ++ X ++ Y).Nodup) :
    ∃ C : Cycle (completeGraph V), C.length = 2*(xs.length+2)+X.length+Y.length ∧
      (C.edges : Edges V) = path link a xs b + route b.1 X b.2 + route a.2 Y a.1 ∧
      ∀ v, v ∈ C.walk.support ↔ v ∈ verts (a :: (xs ++ [b])) ++ X ++ Y := by
  let L := xs.map Prod.fst ++ b.1 :: (X ++ b.2 :: ((xs.map Prod.snd).reverse ++ a.2 :: Y))
  have eq : (↑(a.1 :: L) : Multiset V) = ↑(verts (a :: (xs ++ [b])) ++ X ++ Y) := by
    simp only [L,← Multiset.cons_coe,← Multiset.coe_add,verts_bag,List.map_cons,
      List.map_append,List.map_nil,Multiset.coe_reverse,← singleton_add,Multiset.coe_nil,add_zero]
    ac_rfl
  have nd : (a.1 :: L).Nodup := (Multiset.coe_eq_coe.mp eq).nodup_iff.mpr clean
  have len : L.length = 2*xs.length+3+X.length+Y.length := by simp [L]; omega
  obtain ⟨C,c,e⟩ := realize_polygon a.1 L nd (by omega)
  have cov : (C.edges : Edges V) = path link a xs b + route b.1 X b.2 + route a.2 Y a.1 := by
    rw [e,link_path]
    unfold L
    rw [route_split,route_split,route_split,route_reverse]
    ac_rfl
  refine ⟨C,by omega,cov,?_⟩
  intro v
  have x := (cycle_degrees C).2 v
  rw [e,route_ends] at x
  have mem : v ∈ a.1::L ↔ v ∈ verts (a :: (xs ++ [b])) ++ X ++ Y :=
    (Multiset.coe_eq_coe.mp eq).mem_iff
  rw [← mem]
  have q : v ∈ (a.1 ::ₘ a.1 ::ₘ ((L : Multiset V) + L)) ↔ v ∈ a.1 :: L := by simp
  rw [← q,← count_pos,x]
  split <;> simp_all only [Nat.zero_lt_succ, Nat.lt_irrefl]

def row (a b : Cell V) (xs : List (Cell V)) : Edges V :=
  path link a xs b + bar b + bar a

lemma rail_cycle (a b : Cell V) (xs : List (Cell V))
    (clean : Clean (a :: (xs ++ [b]))) :
    ∃ C : Cycle (completeGraph V), C.length = 2*(xs.length+2) ∧
      (C.edges : Edges V) = row a b xs ∧
      ∀ v, v ∈ C.walk.support ↔ v ∈ verts (a :: (xs ++ [b])) := by
  obtain ⟨C,c,e,t⟩ := rails a b xs [] [] (by simpa [Clean] using clean)
  refine ⟨C,by simpa using c,?_,by simpa using t⟩
  rw [e,route,route,Sym2.eq_swap (a := a.2) (b := a.1)]
  rfl

def bars (xs : List (Cell V)) : Edges V := (xs.map bar).sum
def strip : List (Cell V) → Edges V
  | [] => 0
  | [_] => 0
  | a::b::xs => link a b + strip (b::xs)
def ladder (xs : List (Cell V)) := bars xs + strip xs

lemma clean_append {xs ys : List (Cell V)} (h : Clean (xs ++ ys)) :
    Clean xs ∧ Clean ys := by
  simp only [Clean,verts,List.flatMap_append,List.nodup_append] at h
  exact ⟨h.1,h.2.1⟩

lemma strip_append (xs ys : List (Cell V)) :
    strip xs + strip ys ≤ strip (xs ++ ys) := by
  induction xs with
  | nil => simp [strip]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [strip]
      | cons b l => simp only [List.cons_append,List.nil_append,strip,zero_add]; exact Multiset.le_add_left ..
    | cons b l =>
      rw [List.cons_append,List.cons_append,strip,strip,add_assoc]
      exact add_le_add_right ih _

lemma ladder_append (xs ys : List (Cell V)) :
    ladder xs + ladder ys ≤ ladder (xs ++ ys) := by
  have eq : bars (xs ++ ys) = bars xs + bars ys := by simp [bars]
  rw [ladder,ladder,ladder,eq,add_add_add_comm]
  exact add_le_add_right (strip_append xs ys) _
end Lift
end

section
/- Ladder blocks of arbitrary prescribed sizes. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {V : Type}

lemma strip_path (a b : Cell V) (xs : List (Cell V)) :
    strip (a :: (xs ++ [b])) = path link a xs b := by
  induction xs generalizing a with
  | nil => simp [strip,path]
  | cons x l ih => rw [List.cons_append,strip,path,ih]

lemma row_le (a b : Cell V) (xs : List (Cell V)) :
    row a b xs + bars xs = ladder (a :: (xs ++ [b])) := by
  simp only [ladder,strip_path,bars,List.map_cons,List.map_append,List.sum_cons,List.sum_append,
    List.map_nil,List.sum_nil,add_zero,row]
  ac_rfl

lemma ends {X : Type} {L : List X} (h : 2 ≤ L.length) : ∃ a b xs, L = a::(xs ++ [b]) := by
  obtain ⟨a,xs,b,rfl⟩ := A.ζ L h
  exact ⟨a,b,xs,rfl⟩

lemma block {L : List (Cell V)} (h : Clean L) (hl : 2 ≤ L.length) :
    ∃ C : Cycle (completeGraph V), C.length = 2*L.length ∧
      (C.edges : Edges V) ≤ ladder L ∧
      ∀ v, v ∈ C.walk.support ↔ v ∈ verts L := by
  obtain ⟨a,b,xs,rfl⟩ := ends hl
  obtain ⟨C,s,e,v⟩ := rail_cycle a b xs h
  exact ⟨C,by simpa [Nat.add_assoc] using s,by rw [e,← row_le]; exact Multiset.le_add_right ..,v⟩

lemma blocks (L : List (Cell V)) (h : Clean L) (m : Multiset ℕ) (good : ∀ k ∈ m, 2 ≤ k)
    (size : m.sum ≤ L.length) : Packs (ladder L) (m.map (2*·)) := by
  induction m using Multiset.induction_on generalizing L with
  | empty => simpa using empty (ladder L)
  | cons k m ih =>
    rw [sum_cons] at size
    have hk := good k (mem_cons_self ..)
    let A := L.take k
    let B := L.drop k
    have split : A ++ B = L := List.take_append_drop ..
    have ha : A.length = k := by simp [A,show k ≤ L.length by omega]
    have hb : m.sum ≤ B.length := by simp only [B,List.length_drop]; omega
    obtain ⟨a,b⟩ := clean_append (xs:=A) (ys:=B) (by rw [split]; exact h)
    obtain ⟨C,c,e,_⟩ := block a (by omega)
    have p : Packs (ladder A) {2*k} := ⟨{C},by simpa [covered] using e,by simp [lengths,c,ha]⟩
    have q := ih B b (fun x hx => good x (Multiset.mem_cons.mpr (.inr hx))) hb
    rw [map_cons,←singleton_add]
    exact mono (add p q) (split ▸ ladder_append A B)

def tiles : List (Cell V) → Edges V
  | [] => 0
  | [_] => 0
  | a::b::xs => tile a b + tiles (b::xs)
def zig : List (Cell V) → List (Cell V)
  | [] => []
  | a::xs => a :: (zig xs).map Prod.swap

lemma strip_swap (L : List (Cell V)) : strip (L.map Prod.swap) = strip L := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      rw [List.map_cons,List.map_cons,strip,strip]
      rw [List.map_cons] at ih
      rw [ih]
      exact congrArg (· + strip (b :: l)) (Multiset.cons_swap s(a.2,b.2) s(a.1,b.1) 0)

lemma swap_verts (L : List (Cell V)) :
    (verts (L.map Prod.swap) : Multiset V) = (verts L : Multiset V) := by
  rw [verts_bag,verts_bag,List.map_map,List.map_map,add_comm]
  rfl

lemma zig_verts (L : List (Cell V)) :
    (verts (zig L) : Multiset V) = (verts L : Multiset V) := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    rw [zig]
    change (↑(a.1::a.2::verts ((zig l).map Prod.swap)) : Multiset V) = ↑(a.1::a.2::verts l)
    rw [←cons_coe,←cons_coe,swap_verts,ih]
    rfl

lemma zig_bars (L : List (Cell V)) : bars (zig L) = bars L := by
  have sw (t : List (Cell V)) : bars (t.map Prod.swap) = bars t := by
    simp only [bars,List.map_map]
    have e : (bar ∘ Prod.swap : Cell V → Edges V) = bar := by
      funext p
      simp [bar,Sym2.eq_swap]
    rw [e]
  induction L with
  | nil => rfl
  | cons a l ih =>
    change bar a + bars ((zig l).map Prod.swap) = bar a + bars l
    rw [sw,ih]

lemma zig_len (L : List (Cell V)) : (zig L).length = L.length := by
  induction L with
  | nil => rfl
  | cons a l ih => simp [zig,ih]

lemma split_tiles (L : List (Cell V)) : tiles L = strip L + strip (zig L) := by
  induction L with
  | nil => simp [tiles,strip,zig]
  | cons a l ih =>
    cases l with
    | nil => simp [tiles,strip,zig]
    | cons b l =>
      have eq : strip (zig (a::b::l)) = link a b.swap + strip (zig (b::l)) := by
        rw [zig,←strip_swap (zig (b::l)),zig,List.map_cons,strip]
      rw [tiles,strip,eq,ih,tile]
      ac_rfl

lemma inner_ladder (a b : Cell V) (L : List (Cell V)) :
    row a b L + ladder (zig L) ≤ bars (a :: (L ++ [b])) + tiles (a :: (L ++ [b])) := by
  have sub : strip (zig L) ≤ strip (zig (a::(L++[b]))) := by
    have mono1 (x : Cell V) (xs : List (Cell V)) :
        strip (zig xs) ≤ strip (zig (x::xs)) := by
      rw [zig,← strip_swap (zig xs)]
      generalize (zig xs).map Prod.swap = ls
      cases ls with
      | nil => simp [strip]
      | cons y ys => rw [strip]; exact Multiset.le_add_left ..
    have mono2 (xs : List (Cell V)) : strip (zig xs) ≤ strip (zig (xs ++ [b])) := by
      induction xs with
      | nil => simp [zig,strip]
      | cons x xs ih =>
        cases xs with
        | nil => simp [zig,strip]
        | cons y ys =>
          have eq (t : List (Cell V)) :
              strip (zig (x::y::t)) = link x y.swap + strip (zig (y::t)) := by
            rw [zig,←strip_swap (zig (y::t)),zig,List.map_cons,strip]
          rw [List.cons_append,List.cons_append,eq,eq]
          exact add_le_add_right ih _
    exact (mono2 L).trans (mono1 _ _)
  rw [split_tiles,←add_assoc,←show ladder (a::(L++[b])) =
      bars (a::(L++[b])) + strip (a::(L++[b])) from rfl,←row_le,
      ladder,zig_bars,←add_assoc]
  exact add_le_add_right sub _
end Lift
end

section
/- Bridge between the geometric construction and support-preserving interpolation. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {n : ℕ}
abbrev Bag := Multiset ℕ
def Stage (E : Edges (Fin n)) (k t : ℕ) (m : Bag) : Prop :=
  ∃ (B : A.Ë n) (P : Family (Fin n)),
    B.length = 2*(k+t) ∧ covered (B ::ₘ P) ≤ E ∧
    lengths P = replicate t 4 + m ∧ ∀ C ∈ P, A.Á C ⊆ A.Á B

lemma peel {V : Type} {P : Family V} {a : ℕ} {m : Bag} (h : lengths P = a ::ₘ m) :
    ∃ C Q, P = C ::ₘ Q ∧ C.length = a ∧ lengths Q = m := by
  classical
  obtain ⟨C,hC,l,t⟩ := (map_eq_cons SimpleGraph.Cycle.length P _ _).mpr h
  exact ⟨C,P.erase C,(cons_erase hC).symm,l,t⟩

lemma play {k t : ℕ} (hk : 3 ≤ k) (ht : t ≤ 2)
    (B : A.Ë n) (P Q : Family (Fin n)) {m : Bag}
    (d : A.Ø (B ::ₘ (P+Q))) (len : B.length=2*(k+t))
    (lp : lengths P = replicate t 4 + m)
    (inside : ∀ C ∈ P, A.Á C ⊆ A.Á B) :
    A.Õ n ((2*k) ::ₘ (replicate t 6 + m + lengths Q)) := by
  interval_cases t
  · exact ⟨_,d,by simpa [lengths,len] using congrArg (fun z : Bag => 2*k ::ₘ (z + lengths Q)) lp⟩
  · obtain ⟨C,R,rfl,l,r⟩ := peel (a:=4) (m:=m) (by simpa [replicate_succ] using lp)
    simp only [cons_add] at d
    rw [cons_swap B C] at d
    obtain ⟨X,Y,Z,e,hx,hy,hz,_⟩ := A.restoreOne d l (by omega)
      (inside _ (mem_cons_self ..)) (Finset.Subset.refl _) (by simp) (fun h : False => h.elim)
    have eq : lengths Z = m + lengths Q := by rw [hz,← r]; simp [lengths]
    exact ⟨_,e,by simp only [lengths,map_cons,hx,show Y.length = 2*k by omega] at eq ⊢
                  rw [eq]; simp [replicate_succ,cons_swap (2*k) 6]⟩
  · obtain ⟨C,R,rfl,l,r⟩ := peel (a:=4) (m:=4 ::ₘ m) (by simpa [replicate_succ] using lp)
    obtain ⟨S,R,rfl,s,r⟩ := peel r
    simp only [cons_add] at d
    rw [cons_swap B C] at d
    obtain ⟨X,Y,T,Z,e,hx,hy,hT,hz,_⟩ := A.twoSquares d l s (by omega)
      (inside _ (mem_cons_self ..)) (inside _ (mem_cons.mpr (.inr (mem_cons_self ..))))
    have eq : lengths Z = m + lengths Q := by rw [hz,← r]; simp [lengths]
    refine ⟨_,e,?_⟩
    simp only [lengths,map_cons,hx,hy,show T.length = 2*k by omega] at eq ⊢
    rw [eq]; simp only [replicate_succ,replicate_zero,cons_add,zero_add]
    rw [cons_swap (2*k) 6,cons_swap (2*k) 6]

lemma finish {k t : ℕ} {m l : Bag} {E F : Edges (Fin n)}
    (he : Even n) (hk : 3 ≤ k) (ht : t ≤ 2)
    (s : Stage E k t m) (p : Packs F l) (sub : E+F ≤ allEdges (Fin n))
    (sum : ((2*k) ::ₘ (replicate t 6 + m + l)).sum = n.choose 2 - n/2) :
    A.Õ n ((2*k) ::ₘ (replicate t 6 + m + l)) := by
  obtain ⟨B,P,len,le,lp,inB⟩ := s
  obtain ⟨Q,hQ,rfl⟩ := p
  have h : covered (B ::ₘ (P+Q)) ≤ allEdges (Fin n) := by
    apply le_trans _ sub
    rw [←cons_add]
    simpa only [covered,add_bind] using add_le_add le hQ
  apply play hk ht B P Q _ len lp inB
  apply complete he _ h
  unfold lengths at lp sum ⊢
  rw [map_cons,map_add,lp,len]
  simp only [sum_cons,sum_add,sum_replicate,smul_eq_mul] at sum ⊢
  omega

lemma add_inside {V : Type} {U : Set V} {E F : Edges V} (x : A.Inside U E) (y : A.Inside U F) :
    A.Inside U (E+F) := by
  intro e h
  exact (mem_add.mp h).elim (x e) (y e)

lemma in_ladder {V : Type} {U : Set V} (L : List (Cell V)) (h : ∀ x ∈ verts L, x ∈ U) :
    A.Inside U (ladder L) := by
  induction L with
  | nil => simp [A.Inside,ladder,bars,strip]
  | cons a l ih =>
    have ha : A.Inside U (bar a) := by
      intro e m x hx
      rw [mem_singleton.mp m] at hx
      exact h _ (by simp [verts,bar] at *; grind)
    have tail := ih (fun x hx => h x (by simp [verts] at hx ⊢; exact .inr (.inr hx)))
    cases l with
    | nil => simpa [ladder,bars,strip] using ha
    | cons b l =>
      have hab : A.Inside U (link a b) := by
        intro e m x hx
        have f : e = s(a.1,b.1) ∨ e = s(a.2,b.2) := by simpa [link] using m
        apply h
        rcases f with rfl|rfl <;> simp [verts] at hx ⊢ <;> grind
      have eq : ladder (a::b::l) = bar a + link a b + ladder (b::l) := by
        simp only [ladder,bars,List.map_cons,List.sum_cons,strip]; ac_rfl
      rw [eq]
      exact add_inside (add_inside ha hab) tail

lemma stage_of_pack {E F : Edges (Fin n)} {k t : ℕ} {m : Bag} (B : A.Ë n)
    (len : B.length = 2*(k+t)) (p : Packs F (replicate t 4 + m))
    (sub : (B.edges : Edges (Fin n)) + F ≤ E)
    (inside : A.Inside (A.Á B) F) : Stage E k t m := by
  obtain ⟨P,le,l⟩ := p
  refine ⟨B,P,len,?_,l,?_⟩
  · simp only [covered,cons_bind] at le ⊢
    exact (add_le_add_right le _).trans sub
  intro C hc
  apply (A.inside_iff ..).mp
  intro e he
  exact inside _ (mem_of_le le (mem_bind.mpr ⟨C,hc,he⟩))
end Lift
end

section
/- Geometric realization of the path plan and the ladder plan. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {n : ℕ} {V : Type}

def small (q b : ℕ) : Bag := replicate q 4 + replicate b 6
def layer (a b : Cell V) (L : List (Cell V)) :=
  bars (a :: (L ++ [b])) + tiles (a :: (L ++ [b]))

lemma little (L : List (Cell V)) (h : Clean L) (u v : ℕ) (size : 2*u+3*v ≤ L.length) :
    Packs (ladder L) (small u v) := by
  let z : Bag := replicate u 2 + replicate v 3
  have good : ∀ k ∈ z, 2 ≤ k := by
    intro k hk
    rcases mem_add.mp hk with h|h <;> rw [eq_of_mem_replicate h] <;> decide
  have len : z.sum ≤ L.length := by simpa [z, Nat.mul_comm] using size
  simpa [small,z] using blocks L h z good len

theorem stageP (a b : Cell (Fin n)) (L : List (Cell (Fin n)))
    (h : Clean (a :: (L ++ [b]))) {u v k t : ℕ}
    (len : L.length+2=k+t) (size : 2*u+3*v ≤ L.length) (tq : t ≤ u) :
    Stage (layer a b L) k t (small (u-t) v) := by
  obtain ⟨C,c,e,hits⟩ := rail_cycle a b L h
  have nd : Clean L := by
    have x : (verts L).Nodup := by
      simp only [Clean,verts,List.flatMap_cons,List.flatMap_append,List.nodup_append] at h
      exact h.2.1.1
    exact x
  have hz : Clean (zig L) := (Multiset.coe_eq_coe.mp (zig_verts L)).nodup_iff.mpr nd
  have p := little (zig L) hz u v (by rwa [zig_len])
  apply stage_of_pack (F:=ladder (zig L)) C (by omega)
  · rw [small,←add_assoc,← replicate_add,Nat.add_sub_of_le tq]
    exact p
  · rw [e]
    exact inner_ladder a b L
  apply in_ladder
  intro x hx
  have hy := (Multiset.coe_eq_coe.mp (zig_verts L)).mem_iff.mp hx
  apply (A.Ĉ C x).mpr
  apply (hits x).mpr
  simp [verts] at hy ⊢
  exact Or.inr (.inr (.inl hy))

lemma stageL {A B : List (Cell (Fin n))} {F : Edges (Fin n)}
    {u v k t : ℕ} (hk : 3 ≤ k)
    (h : Clean (A ++ B)) (size : A.length=k+t) (room : 2*u+3*v ≤ B.length)
    (p : Packs F (replicate t 4)) (sf : _root_.A.Inside {x | x ∈ verts A} F) :
    ∃ E D : Edges (Fin n), E + D ≤ ladder (A ++ B) + F ∧ Stage E k t 0 ∧ Packs D (small u v) := by
  obtain ⟨ha,hb⟩ := clean_append h
  obtain ⟨C,c,le,hits⟩ := block ha (by omega)
  refine ⟨ladder A + F,ladder B,?_,?_,little B hb u v room⟩
  · rw [add_right_comm]
    exact add_le_add_left (ladder_append A B) F
  apply stage_of_pack (F:=F) C (by omega) (by simpa using p) (add_le_add_left le F)
  intro e he x hx
  exact (_root_.A.Ĉ C x).mpr ((hits x).mpr (sf _ he _ hx))

lemma tile_eq (a b : Cell V) :
    tile a b = route a.1 [b.1,a.2,b.2] a.1 := by
  simp only [tile,link,route,Prod.fst_swap,Prod.snd_swap]
  rw [Sym2.eq_swap (a:=b.1) (b:=a.2),Sym2.eq_swap (a:=b.2) (b:=a.1)]
  change ({s(a.1,b.1)} + {s(a.2,b.2)} : Edges V) + ({s(a.1,b.2)} + {s(a.2,b.1)}) =
    {s(a.1,b.1)} + ({s(a.2,b.1)} + ({s(a.2,b.2)} + {s(a.1,b.2)}))
  ac_rfl

lemma square (a b : Cell V) (h : Clean [a,b]) : Packs (tile a b) {4} := by
  rw [tile_eq]
  apply packCycle (u:=a.1) (l:=[b.1,a.2,b.2]) _ (by simp)
  simp [Clean,verts,List.nodup_cons] at h ⊢
  grind

lemma square_in {a b : Cell V} {U : Set V}
    (ha : a.1 ∈ U ∧ a.2 ∈ U) (hb : b.1 ∈ U ∧ b.2 ∈ U) : A.Inside U (tile a b) := by
  intro e he x hx
  simp [tile,link] at he
  rcases he with rfl|rfl|rfl|rfl <;> simp at hx <;> grind

end Lift
end

section
/- Each edge between cells represents four edges between the two pairs. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {V X : Type}

structure Board (X V : Type) where
  p : X → Cell V
  l : Function.Injective fun x => (p x).1
  r : Function.Injective fun x => (p x).2
  sep : ∀ x y, (p x).1 ≠ (p y).2

lemma tile_symm (a b : Cell V) : tile a b = tile b a := by
  rw [tile_eq,tile_eq]
  simp only [route,← singleton_add]
  rw [Sym2.eq_swap (a:=b.1) (b:=a.1),Sym2.eq_swap (a:=a.1) (b:=b.2),
    Sym2.eq_swap (a:=b.2) (b:=a.2),Sym2.eq_swap (a:=a.2) (b:=b.1)]
  ac_rfl

namespace Board
variable (w : Board X V)
def plane (e : Sym2 X) : Edges V :=
  Sym2.lift ⟨fun a b => tile (w.p a) (w.p b),fun a b => tile_symm ..⟩ e
def spread (E : Edges X) := E.bind w.plane

lemma spread_add (E F : Edges X) : w.spread (E+F) = w.spread E + w.spread F := add_bind ..
lemma spread_single (x y : X) : w.spread {s(x,y)} = tile (w.p x) (w.p y) := by
  simp [spread,plane]

lemma board_clean (L : List X) (h : L.Nodup) : Clean (L.map w.p) := by
  unfold Clean
  have e : (verts (L.map w.p)).Perm ((L.map (fun i => (w.p i).1)) ++ L.map (fun i => (w.p i).2)) := by
    apply Multiset.coe_eq_coe.mp
    rw [verts_bag,←coe_add,List.map_map,List.map_map]
    rfl
  rw [e.nodup_iff]
  refine List.nodup_append.mpr ⟨(List.nodup_map_iff w.l).mpr h,(List.nodup_map_iff w.r).mpr h,?_⟩
  intro x hx y hy e
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
  exact w.sep a b e

lemma separate {a b : X} (h : a ≠ b) :
    (w.p a).1 ≠ (w.p b).1 ∧ (w.p a).2 ≠ (w.p b).2 ∧
    (w.p a).1 ≠ (w.p b).2 ∧ (w.p a).2 ≠ (w.p b).1 :=
  ⟨mt (@w.l a b) h,mt (@w.r a b) h,w.sep a b,(w.sep b a).symm⟩

lemma single (a b : X) (ne : a ≠ b) : Packs (w.spread {s(a,b)}) {4} := by
  rw [spread_single]
  exact square _ _ (w.board_clean [a,b] (by simp [ne]))

lemma double (a b c d : X)
    (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (ac : a ≠ c) (bd : b ≠ d) :
    Packs (tile (w.p a) (w.p b) + tile (w.p b) (w.p c) + tile (w.p c) (w.p d))
      ({6}+{6}) := by
  let A := w.p a
  let B := w.p b
  let C := w.p c
  let D := w.p d
  have ab' := w.separate ab
  have ac' := w.separate ac
  have bc' := w.separate bc
  have bd' := w.separate bd
  have cd' := w.separate cd
  have x : [A.1,B.1,C.1,D.2,C.2,B.2].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,A,B,C,D]
    have := w.sep a d
    have := w.sep c c
    have := w.sep b b
    grind
  have y : [A.2,B.1,C.2,D.1,C.1,B.2].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,A,B,C,D]
    have := w.sep d a
    have := w.sep c c
    have := w.sep b b
    grind
  have eq : tile A B + tile B C + tile C D =
      route A.1 [B.1,C.1,D.2,C.2,B.2] A.1 + route A.2 [B.1,C.2,D.1,C.1,B.2] A.2 := by
    rw [tile_eq,tile_eq,tile_eq]
    simp only [route,← singleton_add]
    rw [Sym2.eq_swap (a:=B.1) (b:=A.2),Sym2.eq_swap (a:=A.2) (b:=B.2),
      Sym2.eq_swap (a:=C.1) (b:=B.2),Sym2.eq_swap (a:=C.2) (b:=B.1),
      Sym2.eq_swap (a:=C.1) (b:=D.1),Sym2.eq_swap (a:=D.1) (b:=C.2),
      Sym2.eq_swap (a:=C.2) (b:=D.2),Sym2.eq_swap (a:=D.2) (b:=C.1),
      Sym2.eq_swap (a:=C.2) (b:=B.2)]
    ac_rfl
  rw [eq]
  exact Lift.add (packCycle x (by simp)) (packCycle y (by simp))

lemma all_squares (E : Edges X) (simple : ∀ x, s(x,x) ∉ E) :
    Packs (w.spread E) (replicate E.card 4) := by
  induction E using Multiset.induction_on with
  | empty => simpa using empty (w.spread 0)
  | cons e E ih =>
    induction e using Sym2.ind with
    | h x y =>
      have ne : x ≠ y := by rintro rfl; exact simple x (by simp)
      have recP := ih (fun i hi => simple i (mem_cons.mpr (.inr hi)))
      rw [card_cons,replicate_succ,←singleton_add,←singleton_add,spread_add]
      exact Lift.add (w.single x y ne) recP

def Flex (E : Edges X) : Prop :=
  ∀ q z, q + 3*z = E.card → Packs (w.spread E) (small q (2*z))

theorem trail (a b : X) (L : List X)
    (nd : (route a L b).Nodup) (simple : ∀ i, s(i,i) ∉ route a L b) :
    w.Flex (route a L b) := by
  intro q z
  induction z generalizing a L with
  | zero =>
    intro h
    simpa [small,show q = (route a L b).card by omega] using w.all_squares _ simple
  | succ z ih =>
    intro h
    match L with
    | [] => simp [route] at h; omega
    | [_] => simp [route] at h; omega
    | [x,y] =>
      have eq : route a [x,y] b = ({s(a,x)} + {s(x,y)} + {s(y,b)} : Edges X) := by
        simp [route,add_assoc]
      simp only [route,card_cons,card_singleton] at h
      have ne : a ≠ x ∧ x ≠ y ∧ y ≠ b := by
        have := simple a
        have := simple x
        have := simple y
        simp [route] at *
        grind
      have extra : a ≠ y ∧ x ≠ b := by
        simp [route] at nd
        grind
      rw [eq,spread_add,spread_add,spread_single,spread_single,spread_single]
      simpa [small,show q=0 by omega,show z=0 by omega,replicate_succ] using
        w.double a x y b ne.1 ne.2.1 ne.2.2 extra.1 extra.2
    | x::y::d::t =>
      have eq : route a (x::y::d::t) b = ({s(a,x)} + {s(x,y)} + {s(y,d)} : Edges X) + route d t b := by
        simp [route,add_assoc]
      have ne : a ≠ x ∧ x ≠ y ∧ y ≠ d := by
        have := simple a
        have := simple x
        have := simple y
        simp [route] at *
        grind
      have extra : a ≠ y ∧ x ≠ d := by
        simp [route] at nd
        grind
      rw [eq] at nd simple h ⊢
      have next := ih d t (nodup_add.mp nd).2.1
        (fun i hi => simple i (mem_add.mpr (.inr hi))) (by simp at h; omega)
      rw [spread_add,spread_add,spread_add,spread_single,spread_single,spread_single]
      have comb := Lift.add (w.double a x y d ne.1 ne.2.1 ne.2.2 extra.1 extra.2) next
      rw [show 2*z.succ = 2+2*z by omega,small,replicate_add,add_left_comm]
      simpa [small,replicate_succ] using comb
end Board
end Lift
end

section
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {X V : Type}

def Valid (E : Edges V) : Prop := E.Nodup ∧ ∀ i, s(i,i) ∉ E
lemma Valid.zero : Valid (0 : Edges V) := by simp [Valid]
lemma Valid.sub {E F : Edges V} (h : Valid F) (le : E ≤ F) : Valid E :=
  ⟨nodup_of_le le h.1,fun i hi => h.2 i (mem_of_le le hi)⟩
lemma Valid.combine {E F : Edges V} (h : Valid E) (g : Valid F)
    (dis : ∀ e ∈ E, e ∉ F) : Valid (E+F) :=
  ⟨nodup_add.mpr ⟨h.1,g.1,Multiset.disjoint_left.mpr (fun {_} he => dis _ he)⟩,
    fun i hi => (mem_add.mp hi).elim (h.2 i) (g.2 i)⟩
lemma Valid.le [Fintype V] [DecidableEq V] {E : Edges V} (h : Valid E) : E ≤ allEdges V := by
  apply le_iff_count.mpr
  intro e
  by_cases he : e ∈ E
  · rw [nodup_iff_count_eq_one.mp h.1 _ he]
    apply count_pos.mpr
    induction e using Sym2.ind with
    | h x y =>
      exact mem_edgeFinset.mpr (show x ≠ y from by rintro rfl; exact h.2 x he)
  · simp [count_eq_zero.mpr he]

lemma validPolygon {u : V} {l : List V} (nd : (u::l).Nodup) (size : 2 ≤ l.length) :
    Valid (route u l u) := by
  obtain ⟨C,_,e⟩ := realize_polygon u l nd size
  rw [←e]
  refine ⟨C.isCycle.isTrail.edges_nodup,?_⟩
  intro x hx
  exact (show x ≠ x from C.walk.adj_of_mem_edges hx) rfl

lemma validUnion {m : Multiset X} (nd : m.Nodup) (g : X → Edges V)
    (each : ∀ i ∈ m, Valid (g i))
    (dis : ∀ i ∈ m, ∀ j ∈ m, ∀ e ∈ g i, e ∈ g j → i=j) :
    Valid (m.bind g) := by
  induction m using Multiset.induction_on with
  | empty => simpa using (Valid.zero (V:=V))
  | cons i m ih =>
    have sub : ∀ j ∈ m, j ∈ i ::ₘ m := fun _ h => mem_cons.mpr (.inr h)
    obtain ⟨notin,nd⟩ := nodup_cons.mp nd
    rw [cons_bind]
    apply (each i (mem_cons_self ..)).combine
      (ih nd (fun j h => each j (sub _ h)) (fun j h k f => dis j (sub _ h) k (sub _ f)))
    intro e he hx
    obtain ⟨j,hj,q⟩ := mem_bind.mp hx
    exact notin ((dis i (mem_cons_self ..) j (sub _ hj) e he q).symm ▸ hj)

namespace Board
variable (w : Board X V)
noncomputable def down [Nonempty X] (v : V) : X :=
  if h : ∃ i, v=(w.p i).1 ∨ v=(w.p i).2 then h.choose else Classical.arbitrary X
lemma project [Nonempty X] (i : X) (v : V) (e : v=(w.p i).1 ∨ v=(w.p i).2) :
    w.down v = i := by
  have h : ∃ j, v=(w.p j).1 ∨ v=(w.p j).2 := ⟨_,e⟩
  unfold down
  rw [dif_pos h]
  have f := h.choose_spec
  rcases f with f|f <;> rcases e with e|e
  · exact w.l (f.symm.trans e)
  · exact (w.sep _ _ (f.symm.trans e)).elim
  · exact (w.sep _ _ (e.symm.trans f)).elim
  · exact w.r (f.symm.trans e)

lemma projection [Nonempty X] (i : Sym2 X) (e : Sym2 V) (h : e ∈ w.plane i) :
    e.map w.down = i := by
  induction i using Sym2.ind with
  | h x y =>
    change e ∈ tile (w.p x) (w.p y) at h
    simp [tile,link] at h
    rcases h with rfl|rfl|rfl|rfl <;> rw [Sym2.map_pair_eq] <;>
      congr 1 <;> apply w.project <;> simp
lemma lift_valid [Nonempty X] (E : Edges X) (ve : Valid E) :
    Valid (w.spread E) := by
  apply validUnion ve.1
  · intro i hi
    induction i using Sym2.ind with
    | h x y =>
      have ne : x ≠ y := by rintro rfl; exact ve.2 x hi
      have h := w.board_clean [x,y] (by simp [ne])
      change Valid (tile (w.p x) (w.p y))
      rw [tile_eq]
      apply validPolygon _ (by simp)
      simp [Clean,verts,List.nodup_cons] at h ⊢
      grind
  intro i _ j _ e hi hj
  exact (w.projection i e hi).symm.trans (w.projection j e hj)

theorem host [Nonempty X] [Fintype V] [DecidableEq V] (L : List X) (nd : L.Nodup)
    (E : Edges X) (ve : Valid E) :
    bars (L.map w.p) + w.spread E ≤ allEdges V := by
  have b : bars (L.map w.p) = (L : Multiset X).bind (fun i => bar (w.p i)) := by
    induction L with
    | nil => simp [bars]
    | cons x L ih =>
      simpa [bars,← Multiset.cons_coe,cons_bind] using
        congrArg (fun z : Edges V => bar (w.p x) + z) (ih (List.nodup_cons.mp nd).2)
  have pr (i : X) (e : Sym2 V) (h : e ∈ bar (w.p i)) : e.map w.down = s(i,i) := by
    rw [mem_singleton.mp h,Sym2.map_pair_eq,w.project i _ (.inl rfl),w.project i _ (.inr rfl)]
  rw [b]
  apply Valid.le
  refine Valid.combine (validUnion (show (L : Multiset X).Nodup from nd) _ ?_ ?_) (w.lift_valid E ve) ?_
  · intro i hi
    have := w.sep i i
    simp [Valid,bar]
    grind
  · intro i _ j _ e hi hj
    have t := (pr _ _ hi).symm.trans (pr _ _ hj)
    simpa using t
  intro e he hx
  obtain ⟨i,_,hi⟩ := mem_bind.mp he
  obtain ⟨j,hj,he⟩ := mem_bind.mp hx
  exact ve.2 i (by rwa [←pr i e hi,w.projection j e he])
end Board
end Lift
end

section
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch EvenCounts
open scoped Classical
variable {r h k q b t u v : ℕ}
abbrev Ground (r : ℕ) := allEdges (Fin (2*r))
abbrev World (r : ℕ) := Edges (Fin (2*r))
def hams (r h : ℕ) : Bag := replicate h (2*r)
def goal (r h k q b : ℕ) : Bag := (2*k) ::ₘ (small q b + hams r h)
def Rest (r h c : ℕ) (F : World r) : Prop :=
  ∀ a z, 2*(a+3*z)=c → Packs F (small a (2*z) + hams r h)
def PForm (r h : ℕ) : Prop :=
  ∀ K, 2 ≤ K → K ≤ r → ∃ (L : List (Cell (Fin (2*r)))) (F : World r),
    L.length=K ∧ Clean L ∧ bars L + tiles L + F ≤ Ground r ∧
    Rest r h (r*(r-1)-r*h-2*(K-1)) F
def LForm (r h : ℕ) : Prop :=
  ∀ K t, 2 ≤ K → K ≤ r → t ≤ 2 → (0 < t → 3+t ≤ K ∧ K < r ∧ 6 < r ∧ h+4 ≤ r) →
    ∃ (L : List (Cell (Fin (2*r)))) (F E : World r), L.length=r ∧ Clean L ∧
    ladder L + E + F ≤ Ground r ∧ Packs E (replicate t 4) ∧
    A.Inside {x | x ∈ verts (L.take K)} E ∧ Rest r h (r*(r-1)-r*(h+1)-2*t) F

lemma goalSum (hr : 5 ≤ r) (s : k+2*q+3*b+r*h=r*(r-1)) :
    (goal r h k q b).sum=(2*r).choose 2 - (2*r)/2 := by
  rw [total_formula _ (by omega)]
  simp only [goal,small,hams,sum_cons,sum_add,sum_replicate,smul_eq_mul]
  rw [show h*(2*r)=2*(r*h) by ring,show 2*r*(r-1)=2*(r*(r-1)) by ring]
  omega

lemma finish' {m l : Bag} {E F : World r} (hk : 2 ≤ k) (kt : 0<t → 3 ≤ k)
    (ht : t ≤ 2) (s : Stage E k t m) (p : Packs F l) (sub : E+F ≤ Ground r)
    (sum : ((2*k) ::ₘ (replicate t 6 + m + l)).sum = (2*r).choose 2 - (2*r)/2) :
    A.Õ (2*r) ((2*k) ::ₘ (replicate t 6 + m + l)) := by
  by_cases e : 0<t
  · exact finish (even_two_mul _) (kt e) ht s p sub sum
  have : t=0 := by omega
  subst t
  obtain ⟨C,P,c,le,lP,_⟩ := s
  apply ready (even_two_mul _) sum
  rw [replicate_zero,zero_add,←cons_add]
  apply mono _ sub
  apply Lift.add _ p
  exact ⟨_,le,by simpa [lengths,c] using congrArg (fun z : Bag => 2*k ::ₘ z) lP⟩

lemma solveP (hr : 5 ≤ r) (s : k+2*q+3*b+r*h=r*(r-1))
    (hk : 2 ≤ k) (kt : 0<t → 3 ≤ k) (plan : PathPlan r k q b t u v)
    (host : PForm r h) : A.Õ (2*r) (goal r h k q b) := by
  unfold PathPlan at plan
  obtain ⟨L,F,len,cl,sub,g⟩ := host (k+t) (by omega) (by omega)
  obtain ⟨a,d,L,rfl⟩ := ends (L:=L) (by omega)
  simp only [List.length_cons,List.length_append,List.length_nil] at len
  have st := stageP a d L (u:=u) (v:=v) (k:=k) (t:=t) cl (by omega) (by omega) (by omega)
  have out := g (q+t-u) ((b-t-v)/2) (by omega)
  have eq : goal r h k q b = (2*k) ::ₘ
      (replicate t 6 + small (u-t) v + (small (q+t-u) (2*((b-t-v)/2)) + hams r h)) := by
    unfold goal small
    nth_rw 1 [show q = u-t+(q+t-u) by omega]
    nth_rw 1 [show b = t+v+2*((b-t-v)/2) by omega]
    simp only [replicate_add]
    congr 1
    ac_rfl
  rw [eq]
  exact finish' hk kt (by omega) st out sub (eq ▸ goalSum hr s)

lemma solveL (hr : 5 ≤ r) (s : k+2*q+3*b+r*h=r*(r-1))
    (hk : 2 ≤ k) (kt : 0<t → 3 ≤ k ∧ 6 < r ∧ k+t<r ∧ h+4 ≤ r)
    (ht : t ≤ 2) (tb : t+v ≤ b) (hu : u ≤ q)
    (len : 2*u+3*v+k+t=r) (even : (b-t-v)%2=0)
    (host : LForm r h) : A.Õ (2*r) (goal r h k q b) := by
  obtain ⟨L,F,E,n,cl,sub,p,inE,g⟩ := host (k+t) t (by omega) (by omega) ht (by intro; specialize kt (by omega); omega)
  have out := g (q-u) ((b-t-v)/2) (by rw [Nat.mul_add r h 1,Nat.mul_one]; omega)
  by_cases sk : k=2
  · have e : t=0 := by by_contra h; specialize kt (by omega); omega
    subst t k
    have z := little L cl (u+1) v (by omega)
    have le : ladder L + F ≤ Ground r := le_trans (add_le_add_left (Multiset.le_add_right ..) _) sub
    apply ready (even_two_mul _) (goalSum hr s)
    apply mono _ le
    have eq : goal r h 2 q b = small (u+1) v + (small (q-u) (2*((b-0-v)/2)) + hams r h) := by
      unfold goal small
      nth_rw 1 [show q = u+(q-u) by omega]
      nth_rw 1 [show b=v+2*((b-0-v)/2) by omega]
      simp only [replicate_add,replicate_succ,replicate_zero,←singleton_add,add_zero]
      change ({4} : Bag) + _ = _
      ac_rfl
    rw [eq]
    exact Lift.add z out
  have split := L.take_append_drop (k+t)
  obtain ⟨X,Y,le,st,m⟩ := stageL (A:=L.take (k+t)) (B:=L.drop (k+t)) (u:=u) (v:=v) (k:=k)
    (by omega) (by rwa [split]) (by simp [n,show k+t ≤ r by omega])
    (by simp only [List.length_drop]; omega) p inE
  rw [split] at le
  have sub' : X+(Y+F) ≤ Ground r := by rw [←add_assoc]; exact (add_le_add_left le _).trans sub
  have eq : goal r h k q b = (2*k) ::ₘ
      (replicate t 6 + 0 + (small u v + (small (q-u) (2*((b-t-v)/2)) + hams r h))) := by
    unfold goal small
    nth_rw 1 [show q = u+(q-u) by omega]
    nth_rw 1 [show b=t+v+2*((b-t-v)/2) by omega]
    simp only [replicate_add,add_zero]
    congr 1
    ac_rfl
  rw [eq]
  exact finish' hk (fun h => (kt h).1) ht st (Lift.add m out) sub' (eq ▸ goalSum hr s)
end Lift
end

section
/- From arbitrary lists to a precise request for a path or ladder. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch EvenCounts
open scoped Classical
variable {r h k q b : ℕ}
def Offers (r : ℕ) : Prop :=
  ∀ h, h+2 ≤ r →
    (PForm r h ∧ (r*(r-1-h))%2=0 ∧ h+3 ≤ r) ∨
    (LForm r h ∧ (r*(r-1-h))%2=r%2 ∧ (h+2=r ∨ h+4 ≤ r))

lemma dispatch (hr : 5 ≤ r) (o : Offers r)
    (s : k+2*q+3*b+r*h=r*(r-1)) (hk : 2 ≤ k) (kr : k < r ∨ h+2=r ∧ k=r)
    (single : b=0 ∨ (3 ≤ k ∧ k+3 ≤ r)) :
    A.Õ (2*r) (goal r h k q b) := by
  have he : h+2 ≤ r := by
    by_contra h'
    have := Nat.mul_le_mul_left r (show r-1 ≤ h by omega)
    omega
  have size : 2*q+3*b+k = (r-1-h)*r := by
    rw [Nat.mul_comm (r-1-h) r, Nat.mul_sub]; omega
  rcases o h he with ⟨p,E,x⟩|⟨l,E,x⟩
  · rw [Nat.mul_comm r] at E
    by_cases hb : b=0
    · subst b
      have := Nat.mul_le_mul_right r (show 2 ≤ r-1-h by omega)
      exact solveP (u:=(k-2)/2) (v:=0) (t:=0) hr s hk (by omega) (by unfold PathPlan; omega) p
    obtain ⟨t,u,v,plan⟩ := (plans r k q b _ hr (by omega) (by omega) (by omega) (by omega) size).1 E
    exact solveP hr s hk (by omega) plan p
  rw [Nat.mul_comm r] at E
  rcases x with x|x
  · rw [show r-1-h=1 by omega, one_mul] at size
    exact solveL (t:=0) (u:=q) (v:=b) hr s hk (by omega) (by omega) (by omega)
      le_rfl (by omega) (by omega) l
  by_cases hb : b=0
  · subst b
    have := Nat.mul_le_mul_right r (show 2 ≤ r-1-h by omega)
    exact solveL (t:=0) (u:=(r-k)/2) (v:=0) hr s hk (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) l
  by_cases six : r ≤ 6
  · exact solveL (t:=0) (u:=0) (v:=1) hr s hk (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) l
  obtain ⟨t,u,v,plan⟩ := (plans r k q b _ hr (by omega) (by omega) (by omega) (by omega) size).2 E
  unfold LadderPlan at plan
  exact solveL (t:=t) (u:=u) (v:=v) hr s hk (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) l

lemma three (m : Bag) (good : ∀ x ∈ m, x=4 ∨ x=6 ∨ x=2*r) :
    ∃ q b h, m=small q b + hams r h := by
  induction m using Multiset.induction_on with
  | empty => exact ⟨0,0,0,by simp [small,hams]⟩
  | cons i m ih =>
    obtain ⟨q,b,h,e⟩ := ih (fun x hx => good x (mem_cons.mpr (.inr hx)))
    rcases good i (mem_cons_self ..) with rfl|rfl|rfl
    · exact ⟨q+1,b,h,by simp [e,small,hams,replicate_succ]⟩
    · exact ⟨q,b+1,h,by simp [e,small,hams,replicate_succ]⟩
    · exact ⟨q,b,h+1,by simp [e,small,hams,replicate_succ]⟩

lemma core (hr : 5 ≤ r) (o : Offers r) : A.CoreCases r := by
  intro L good total c
  let m : Bag := L
  have tot : m.sum = 2*r*(r-1) := by simpa [m] using total
  have bound : ∀ x ∈ m, 4 ≤ x ∧ x ≤ 2*r ∧ x%2=0 := good
  have pair (x y : ℕ) (hx : x ∈ m) (hy : y ∈ m.erase x)
      (x6 : 6 ≤ x) (y6 : 6 ≤ y) (xn : x<2*r) (yn : y<2*r) :
      (x=6 ∨ y=6) ∧ x+y ≤ 2*r := by
    let l := ((m.erase x).erase y).toList
    have p : L.Perm (x::y::l) := Multiset.coe_eq_coe.mp (by
      change m = _
      rw [←cons_coe,←cons_coe,coe_toList,cons_erase hy,cons_erase hx])
    rcases le_total x y with h|h
    · specialize c x y _ p x6 h yn; omega
    · specialize c y x _ (p.trans (List.Perm.swap ..)) y6 h xn; omega
  have applyGoal (h k q b : ℕ) (e : m=goal r h k q b) (hk : 2 ≤ k)
      (kr : k<r ∨ h+2=r ∧ k=r) (bs : b=0 ∨ 3 ≤ k ∧ k+3≤r) : A.Õ (2*r) m := by
    rw [e] at tot ⊢
    simp only [goal,small,hams,sum_cons,sum_add,sum_replicate,smul_eq_mul] at tot
    rw [show h*(2*r)=2*(r*h) by ring,show 2*r*(r-1)=2*(r*(r-1)) by ring] at tot
    exact dispatch hr o (by omega) hk kr bs
  change A.Õ (2*r) m
  by_cases large : ∃ x ∈ m, 8 ≤ x ∧ x<2*r
  · obtain ⟨x,hx,x8,xn⟩ := large
    have bx := bound x hx
    obtain ⟨q,b,h,e⟩ := three (r:=r) (m.erase x) (by
      intro y hy
      have := bound y (mem_of_mem_erase hy)
      by_contra bad
      have := pair x y hx hy (by omega) (by omega) xn (by omega)
      omega)
    refine applyGoal h (x/2) q b ?_ (by omega) (by omega) ?_
    · rw [goal,←e,show 2*(x/2)=x by omega,cons_erase hx]
    by_cases hb : b=0
    · exact .inl hb
    have := pair x 6 hx (by rw [e]; cases b with
      | zero => contradiction
      | succ b => simp [small,replicate_succ]) (by omega) (by omega) xn (by omega)
    omega
  obtain ⟨q,b,h,e⟩ := three (r:=r) m (by
    intro x hx
    have := bound x hx
    by_contra bad
    exact large ⟨x,hx,by omega⟩)
  cases b with
  | succ b =>
    have e' : m = goal r h 3 q b := by simp [goal,e,small,replicate_succ]
    apply applyGoal h 3 q b e' (by omega) (by omega)
    cases b with
    | zero => exact .inl rfl
    | succ b =>
      have f : ∃ t, m=6 ::ₘ 6 ::ₘ t := by simp [e',goal,small,replicate_succ]
      obtain ⟨t,eq⟩ := f
      have := pair 6 6 (by rw [eq]; simp) (by rw [eq,erase_cons_head]; simp)
        le_rfl le_rfl (by omega) (by omega)
      omega
  | zero =>
    cases q with
    | succ q =>
      exact applyGoal h 2 q 0 (by simp [goal,e,small,replicate_succ]) (by omega) (by omega) (.inl rfl)
    | zero =>
      have eq : m = hams r h := by simpa [small] using e
      rw [eq,hams,sum_replicate,smul_eq_mul,Nat.mul_comm] at tot
      have he := Nat.eq_of_mul_eq_mul_left (show 0<2*r by omega) tot
      exact applyGoal (h-1) r 0 0 (by
        simp only [eq,goal,hams,small,replicate_zero,zero_add]
        rw [←replicate_succ, Nat.sub_add_cancel (show 1 ≤ h by omega)]) (by omega) (by omega) (.inl rfl)
end Lift
end

section
/- An unused Hamilton tour supplies the entire path plan. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {r h : ℕ} {X V : Type}

lemma cardRoute (x y : X) (l : List X) : (route x l y).card = l.length+1 := by
  induction l generalizing x <;> simp [route, *]

def Chain (x : X) (E : Edges X) := E=0 ∨ ∃ l, E=route x l x
lemma Chain.extend {x : X} {E : Edges X} (c : Chain x E) (a : X) (l : List X) :
    ∃ L, route a l x + E = route a L x := by
  rcases c with rfl|⟨q,rfl⟩
  · exact ⟨l,add_zero _⟩
  exact ⟨l++x::q,(route_split ..).symm⟩

namespace Board
variable (w : Board X V)
lemma noTiles : w.spread 0 = 0 := by simp [spread]
lemma flexZero : w.Flex 0 := by
  intro q z h
  simp at h
  simpa [small,h.1,h.2] using empty (w.spread 0)

lemma flexAdd {C E : Edges X} (c : w.Flex C) (e : w.Flex E) (three : C.card%3=0) :
    w.Flex (C+E) := by
  intro q z s
  rw [card_add] at s
  let i := min z (C.card/3)
  have hi : i=min z (C.card/3) := rfl
  have a := c (C.card-3*i) i (by omega)
  have b := e (E.card-3*(z-i)) (z-i) (by omega)
  rw [spread_add,show q=C.card-3*i+(E.card-3*(z-i)) by omega,small,
    show 2*z=2*i+2*(z-i) by omega,replicate_add,replicate_add,add_add_add_comm]
  exact Lift.add a b

lemma tiles_chain (a b : X) (xs : List X) :
    tiles ((a::(xs++[b])).map w.p) = w.spread (route a xs b) := by
  induction xs generalizing a with
  | nil => simp [tiles,route,spread_single]
  | cons x l ih =>
    rw [List.cons_append,List.map_cons,List.map_cons,tiles,route,←singleton_add,spread_add,spread_single]
    specialize ih x
    rw [List.map_cons] at ih
    rw [ih]

variable (w' : Board X (Fin (2*r)))
def Supply (w : Board X (Fin (2*r))) (D : Edges X) (H : World r) (h : ℕ) : Prop :=
  w.Flex D ∧ D.card%3=0 ∧ Packs H (hams r h)
lemma supply {D E : Edges X} {H : World r} (s : w'.Supply D H h)
    (f : w'.Flex E) : Rest r h (2*(D.card+E.card)) (w'.spread (D+E)+H) := by
  intro a z eq
  exact Lift.add (w'.flexAdd s.1 f s.2.1 a z (by rw [card_add]; omega)) s.2.2

theorem fromPath (a : X) (xs : List X) (C D : Edges X) (H : World r)
    (nd : (a::xs).Nodup) (len : xs.length+1=r) (c : Chain a C)
    (s : w'.Supply D H h)
    (valid : Valid (route a xs a + C))
    (bound : bars ((a::xs).map w'.p) + w'.spread (route a xs a + (D+C)) + H ≤ Ground r)
    (size : 2*(D.card+C.card+r)+r*h = r*(r-1)) : PForm r h := by
  intro K lo hi
  let u := xs.take (K-2)
  have ux : u.length=K-2 := by simp [u,show K-2 ≤ xs.length by omega]
  obtain ⟨b,l,e⟩ : ∃ b l, xs=u++b::l := by
    have t : 0 < (xs.drop (K-2)).length := by rw [List.length_drop]; omega
    cases f : xs.drop (K-2) with
    | nil => rw [f] at t; simp at t
    | cons b l => exact ⟨b,l,by rw [←f]; exact (List.take_append_drop ..).symm⟩
  let L := a::(u++[b])
  have split : a::xs = L++l := by rw [e]; simp [L]
  have part : route a xs a = route a u b + route b l a := by rw [e,route_split]
  rw [split] at nd bound
  have cl := w'.board_clean L (List.nodup_append.mp nd).1
  obtain ⟨y,ey⟩ := c.extend b l
  rw [part,add_assoc,ey] at valid
  have vv := valid.sub (Multiset.le_add_left ..)
  have rest := w'.supply s (w'.trail b a y vv.1 vv.2)
  have eq : r*(r-1)-r*h-2*(K-1)=2*(D.card+(route b y a).card) := by
    rw [←ey,card_add,cardRoute]
    have := congrArg List.length e
    simp at this
    omega
  refine ⟨L.map w'.p,_,by simp [L]; omega,cl,?_,eq.symm ▸ rest⟩
  have bars_le : bars (L.map w'.p) ≤ bars ((L++l).map w'.p) := by
    simp only [bars,List.map_append,List.sum_append]
    exact Multiset.le_add_right ..
  rw [part,show route a u b + route b l a + (D+C) = route a u b + (D+route b y a) by
    rw [←ey]; ac_rfl, spread_add] at bound
  change bars (L.map w'.p) + tiles ((a::(u++[b])).map w'.p) + _ ≤ _
  rw [tiles_chain,←add_assoc,add_assoc _ (w'.spread (route a u b))]
  exact le_trans (add_le_add_left (add_le_add_left bars_le _) _) bound
end Board
end Lift
end

section
/- A ladder whose first few cells meet the beginning of a spare trail. -/
namespace Lift.Board
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {r h : ℕ} {X V : Type}
def InBlock (w : Board X V) (L : List (Cell V)) (i : X) : Prop :=
  (w.p i).1 ∈ verts L ∧ (w.p i).2 ∈ verts L
def Corner (w : Board X V) (L : List (Cell V)) (a : X) (C : Edges X) : Prop :=
  ∃ y z l, C = route a (y::z::l) a ∧
    (∀ K, 3 ≤ K → w.InBlock (L.take K) a ∧ w.InBlock (L.take K) y) ∧
    ∀ K, 5 ≤ K → w.InBlock (L.take K) z

variable (w : Board X V)
lemma reserve {L : List (Cell V)} {a : X} {C : Edges X} (c : Chain a C) (v : Valid C)
    (K t : ℕ) (ht : t ≤ 2) (pos : 0<t → 3+t ≤ K ∧ w.Corner L a C) :
    ∃ F T, C=F+T ∧ F.card=t ∧ w.Flex T ∧ Packs (w.spread F) (replicate t 4) ∧
      A.Inside {x | x ∈ verts (L.take K)} (w.spread F) := by
  by_cases e : t=0
  · subst t
    refine ⟨0,C,(zero_add _).symm,rfl,?_,by simpa using empty _,by simp [A.Inside,noTiles]⟩
    rcases c with rfl|⟨l,rfl⟩
    · exact w.flexZero
    exact w.trail _ _ _ v.1 v.2
  obtain ⟨low,y,z,l,rfl,p,q⟩ := pos (by omega)
  obtain ⟨x1,x2⟩ := p K (by omega)
  suffices h : ∃ F T, route a (y::z::l) a=F+T ∧ F.card=t ∧
      (∃ i m, T=route i m a) ∧ A.Inside {x | x ∈ verts (L.take K)} (w.spread F) by
    obtain ⟨F,T,eq,len,⟨i,m,rfl⟩,support⟩ := h
    rw [eq] at v
    have vt := v.sub (Multiset.le_add_left ..)
    exact ⟨F,_,eq,len,w.trail _ _ _ vt.1 vt.2,
      by rw [←len]; exact w.all_squares F (v.sub (Multiset.le_add_right ..)).2,support⟩
  have f : A.Inside {x | x ∈ verts (L.take K)} (w.spread {s(a,y)}) := by
    rw [spread_single]
    exact square_in x1 x2
  by_cases one : t=1
  · exact ⟨{s(a,y)},route y (z::l) a,by simp [route,cons_swap],by simp [one],⟨_,_,rfl⟩,f⟩
  refine ⟨{s(a,y)}+{s(y,z)},route z l a,by simp [route,add_assoc],
    by simp; omega,⟨_,_,rfl⟩,?_⟩
  rw [spread_add]
  apply add_inside f
  rw [spread_single]
  exact square_in x2 (q K (by omega))

variable (w' : Board X (Fin (2*r)))
theorem fromLadder (a : X) (L : List (Cell (Fin (2*r)))) (C D : Edges X) (H : World r)
    (cl : Clean L) (len : L.length=r) (c : Chain a C)
    (s : w'.Supply D H h) (valid : Valid C)
    (corner : 6<r → h+4≤r → w'.Corner L a C)
    (bound : ladder L + w'.spread (D+C) + H ≤ Ground r)
    (size : 2*(D.card+C.card)+r*(h+1) = r*(r-1)) : LForm r h := by
  intro K t lo hi ht pos
  obtain ⟨F,T,rfl,n,flex,p,ins⟩ := w'.reserve (L:=L) c valid K t ht (fun e =>
    ⟨(pos e).1,corner (pos e).2.2.1 (pos e).2.2.2⟩)
  have eq : r*(r-1)-r*(h+1)-2*t=2*(D.card+T.card) := by rw [card_add] at size; omega
  rw [eq]
  refine ⟨L,_,_,len,cl,?_,p,ins,w'.supply s flex⟩
  rw [add_left_comm D F,spread_add] at bound
  simpa only [add_assoc] using bound
end Lift.Board
end

section
/- A perfect matching at each internal link defines two continuous rails. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {V X : Type}

def fan (a : Cell V) (x : V) := route a.1 [x] a.2
lemma fan_swap (a : Cell V) (x : V) : fan a.swap x=fan a x := by
  exact route_reverse a.2 a.1 [x]
lemma fan_tile (a b : Cell V) : fan a b.1 + fan a b.2 = tile a b := by
  simp only [fan,route,tile,link,Prod.snd_swap,Prod.fst_swap,←singleton_add]
  rw [Sym2.eq_swap (a:=b.1) (b:=a.2),Sym2.eq_swap (a:=b.2) (b:=a.2)]
  change _ = (({s(a.1,b.1)} + {s(a.2,b.2)}) + ({s(a.1,b.2)} + {s(a.2,b.1)}) : Edges V)
  ac_rfl

def Strand (a b : Cell V) (xs : List (Cell V)) (E : Edges V) : Prop :=
  ∃ d ys, (d=b ∨ d=b.swap) ∧ (verts ys : Multiset V)=(verts xs : Multiset V) ∧ path link a ys d=E

lemma swap_path (a b : Cell V) (xs : List (Cell V)) :
    path link a.swap (xs.map Prod.swap) b.swap = path link a xs b := by
  simpa only [strip_path,List.map_cons,List.map_append,List.map_nil] using strip_swap (a::(xs++[b]))

lemma strandStep (a b x : Cell V) (xs : List (Cell V)) (E F : Edges V)
    (e : E = link a x ∨ E = link a x.swap)
    (g : Strand x b xs F) : Strand a b (x::xs) (E+F) := by
  obtain ⟨d,ys,o,v,rfl⟩ := g
  rcases e with rfl|rfl
  · exact ⟨d,x::ys,o,by
      change (↑(x.1::x.2::verts ys) : Multiset V) = ↑(x.1::x.2::verts xs)
      rw [←cons_coe,←cons_coe,←cons_coe,←cons_coe,v],rfl⟩
  refine ⟨d.swap,x.swap::ys.map Prod.swap,by rcases o with rfl|rfl <;> simp,?_,?_⟩
  · change (↑(x.2::x.1::verts (ys.map Prod.swap)) : Multiset V) = ↑(x.1::x.2::verts xs)
    simp only [←cons_coe,swap_verts,v,cons_swap]
  rw [path,swap_path]

lemma strandCycle (a b : Cell V) (xs : List (Cell V)) (E : Edges V)
    (s : Strand a b xs E) (x y : V)
    (nd : (verts (a::(xs++[b])) ++ [x] ++ [y]).Nodup) :
    Packs (E + fan b x + fan a y) {2*(xs.length+2)+2} := by
  obtain ⟨d,ys,o,v,rfl⟩ := s
  have len := congrArg Multiset.card v
  simp [verts_bag] at len
  have nd' : (verts (a::(ys++[d])) ++ [x] ++ [y]).Nodup := by
    apply (Multiset.coe_eq_coe.mp (show (↑(verts (a::(ys++[d])) ++ [x] ++ [y]) : Multiset V) =
        ↑(verts (a::(xs++[b])) ++ [x] ++ [y]) from ?_)).nodup_iff.mpr nd
    change (↑(a.1::a.2::verts (ys++[d]) ++ [x] ++ [y]) : Multiset V) =
      ↑(a.1::a.2::verts (xs++[b]) ++ [x] ++ [y])
    have app (zs : List (Cell V)) (p : Cell V) : verts (zs++[p]) = verts zs ++ [p.1,p.2] := by simp [verts]
    rcases o with rfl|rfl <;> simp only [←coe_add,←cons_coe,app,v,Prod.fst_swap,Prod.snd_swap,cons_swap]
  obtain ⟨C,l,e,_⟩ := rails a d ys [x] [y] nd'
  have f : fan d x = fan b x := by rcases o with rfl|rfl <;> simp [fan_swap]
  refine ⟨{C},?_,by simp [lengths,l]; omega⟩
  rw [←f]
  have rev : route a.2 [y] a.1 = fan a y := fan_swap ..
  simp only [covered,singleton_bind,e,rev]
  exact le_rfl

lemma plainStrand (a b : Cell V) (xs : List (Cell V)) :
    Strand a b xs (path link a xs b) := ⟨b,xs,.inl rfl,rfl,rfl⟩

lemma crossStrand (a b : Cell V) (xs : List (Cell V)) :
    Strand a b xs (strip (zig (a::(xs++[b])))) := by
  induction xs generalizing a with
  | nil => exact ⟨b.swap,[],.inr rfl,rfl,by simp [zig,strip,path]⟩
  | cons x l ih =>
    have eq : strip (zig (a::((x::l)++[b]))) =
        link a x.swap + strip (zig (x::(l++[b]))) := by
      rw [List.cons_append,zig,←strip_swap (zig (x::(l++[b]))),zig,List.map_cons,strip]
    rw [eq]
    exact strandStep _ _ _ _ _ _ (.inr rfl) (ih x)

lemma doubleCap (a b p : Cell V) (xs : List (Cell V))
    (cl : Clean (p::a::(xs++[b]))) :
    Packs (tile p a + tiles (a::(xs++[b])) + tile b p)
      (replicate 2 (2*(xs.length+3))) := by
  have h : (verts (a::(xs++[b])) ++ [p.1] ++ [p.2]).Nodup ∧
      (verts (a::(xs++[b])) ++ [p.2] ++ [p.1]).Nodup := by
    have h : (↑(p.1::p.2::verts (a::(xs++[b]))) : Multiset V).Nodup := cl
    simp only [←coe_nodup,←coe_add,←cons_coe,←singleton_add,coe_nil,add_zero] at *
    constructor <;> convert h using 1 <;> ac_rfl
  have f := strandCycle a b xs _ (plainStrand ..) p.1 p.2 h.1
  have g := strandCycle a b xs _ (crossStrand ..) p.2 p.1 h.2
  rw [tile_symm p a,←fan_tile,←fan_tile,split_tiles,strip_path]
  convert Lift.add f g using 1
  · ac_rfl
  simp [replicate_succ,show 2*(xs.length+3)=2*(xs.length+2)+2 by omega]
end Lift
end

section
/- A twisted link at the end of the path joins the two rails. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {V X : Type} {r : ℕ}

lemma twist (a b : Cell V) (xs : List (Cell V)) (c : Clean (a::(xs++[b]))) :
    Packs (strip (a::(xs++[b])) + link b a.swap) {2*(xs.length+2)} := by
  let L := xs.map Prod.fst ++ b.1::a.2::(xs.map Prod.snd ++ [b.2])
  have e : (↑(a.1::L) : Multiset V)=↑(verts (a::(xs++[b]))) := by
    rw [verts_bag]
    simp only [L,List.map_cons,List.map_append,List.map_nil,←coe_add,←cons_coe,←singleton_add,coe_nil,add_zero]
    ac_rfl
  have d := (Multiset.coe_eq_coe.mp e).nodup_iff.mpr c
  have len : L.length=2*xs.length+3 := by simp [L]; omega
  have eq : route a.1 L a.1 = strip (a::(xs++[b])) + link b a.swap := by
    rw [strip_path,link_path]
    unfold L
    rw [route_split,route,route_split _ b.2 a.1 _ []]
    change _ = _ + (({s(b.1,a.2)}+{s(b.2,a.1)}) : Edges V)
    rw [←singleton_add,route]
    ac_rfl
  simpa [eq,show L.length+1=2*(xs.length+2) by omega] using packCycle d (by omega)

lemma zig_take (L : List (Cell V)) (k : ℕ) : (zig L).take k = zig (L.take k) := by
  induction L generalizing k with
  | nil => simp [zig]
  | cons a l ih => cases k <;> simp [zig,←List.map_take,ih]

namespace Board
variable (w : Board X (Fin (2*r)))
lemma paired (a : X) (l : List X) (nd : (a::l).Nodup) (len : l.length+1=r) (hr : 5 ≤ r) :
    Packs (w.spread (route a l a)) (hams r 2) := by
  obtain ⟨x,y,t,rfl⟩ := ends (L:=l) (by omega)
  simp at len
  have c := w.board_clean _ nd
  simp only [List.map_cons,List.map_append,List.map_nil] at c
  rw [route,←singleton_add,route_split _ _ a t [],spread_add,spread_single,spread_add,
    ←tiles_chain,route,spread_single,←add_assoc]
  simpa only [hams,List.length_map,List.map_cons,List.map_append,List.map_nil,
    show t.length+3=r by omega] using doubleCap _ _ _ _ c

lemma singleL (a : X) (l : List X) (nd : (a::l).Nodup) (len : l.length+1=r) (hr : 5 ≤ r) :
    ∃ H, Packs H (hams r 1) ∧ strip (zig ((a::l).map w.p)) + H ≤ w.spread (route a l a) := by
  obtain ⟨i,y,t,e⟩ := ends (L:=a::l) (by simp; omega)
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  let x := a
  have c := w.board_clean _ nd
  simp only [List.map_cons,List.map_append,List.map_nil] at c
  simp at len
  refine ⟨strip ((a::(t++[y])).map w.p)+link (w.p y) (w.p a).swap,?_,?_⟩
  · simpa [hams,replicate_succ,show t.length+2=r by omega] using twist _ _ _ c
  rw [route_split _ _ _ t [],spread_add,←tiles_chain,route,spread_single,tile,
    split_tiles]
  conv_lhs => rw [←add_assoc,add_comm (strip (zig _))]
  exact add_le_add le_rfl (Multiset.le_add_left ..)

lemma corners (L : List X) (i : X) (k : ℕ) (mem : i ∈ L.take k) :
    w.InBlock ((zig (L.map w.p)).take k) i := by
  rw [zig_take,←List.map_take]
  have e (x) := (Multiset.coe_eq_coe.mp (zig_verts ((L.take k).map w.p))).mem_iff (a:=x)
  unfold InBlock
  rw [e,e]
  have p := List.mem_map_of_mem (f:=w.p) mem
  exact ⟨List.mem_flatMap.mpr ⟨_,p,by simp⟩,List.mem_flatMap.mpr ⟨_,p,by simp⟩⟩
end Board
end Lift
end

section
/- Allocate a list of Hamilton tours to paired lifts or a single trail. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {r h : ℕ} {X : Type}
def Tour (r : ℕ) (a : X) (l : List X) : Prop := (a::l).Nodup ∧ l.length+1=r
def tours (a : X) (ls : List (List X)) : Edges X := (ls.map (fun l => route a l a)).sum

lemma chainAdd {a : X} {D E : Edges X} (d : Chain a D) (e : Chain a E) : Chain a (D+E) := by
  rcases d with rfl|⟨l,rfl⟩
  · rwa [zero_add]
  exact Or.inr (e.extend _ l)

lemma chainTours (a : X) (ls : List (List X)) : Chain a (tours a ls) := by
  induction ls with
  | nil => exact .inl rfl
  | cons l ls ih => exact chainAdd (.inr ⟨l,rfl⟩) ih

lemma countTours (a : X) (ls : List (List X)) (hl : ∀ l ∈ ls, Tour r a l) :
    (tours a ls).card = r*ls.length := by
  induction ls with
  | nil => simp [tours]
  | cons l ls ih =>
    change (route a l a + tours a ls).card=_
    rw [card_add,cardRoute,(hl l (by simp)).2,ih (by intros; apply hl; simp_all),List.length_cons,Nat.mul_succ,add_comm]

namespace Board
variable (w : Board X (Fin (2*r)))
lemma liftTours (a : X) (ls : List (List X)) (hl : ∀ l ∈ ls, Tour r a l) (hr : 5≤r) :
    Packs (w.spread (tours a ls)) (hams r (2*ls.length)) := by
  induction ls with
  | nil => simpa [hams] using empty (w.spread (tours a []))
  | cons l ls ih =>
    have t := hl l (by simp)
    change Packs (w.spread (route a l a + tours a ls)) _
    rw [spread_add,List.length_cons, Nat.mul_succ,add_comm _ 2,hams,replicate_add]
    exact Lift.add (w.paired a l t.1 t.2 hr) (ih (by intros; apply hl; simp_all))

def Prefix (a : X) (l : List X) (C : Edges X) : Prop :=
  ∃ y z t, C = route a (y::z::t) a ∧ y ∈ (a::l).take 3 ∧ z ∈ (a::l).take 5

lemma prefixCorner {a : X} {l : List X} {C : Edges X} (p : Prefix a l C) :
    w.Corner (zig ((a::l).map w.p)) a C := by
  obtain ⟨y,z,t,rfl,hy,hz⟩ := p
  refine ⟨y,z,t,rfl,fun k hk => ⟨w.corners _ _ _ ?_, w.corners _ _ _ ?_⟩,fun k hk => w.corners _ _ _ ?_⟩
  · cases k <;> simp_all
  · exact List.mem_of_mem_take (l:=List.take k (a::l)) (i:=3) (by rw [List.take_take,min_eq_left hk]; exact hy)
  · exact List.mem_of_mem_take (l:=List.take k (a::l)) (i:=5) (by rw [List.take_take,min_eq_left hk]; exact hz)

lemma splitTours (a : X) (l : List X) (ls : List (List X)) (hl : ∀ m ∈ ls, Tour r a m)
    (hr : 5≤r) (j : ℕ) (hj : j ≤ ls.length)
    (head : j<ls.length → ∃ y ys, ls=y::ys ∧ Prefix a l (route a y a)) :
    ∃ C B, tours a ls=C+B ∧ C.card=r*(ls.length-j) ∧ Chain a C ∧
      (j<ls.length → Prefix a l C) ∧ Packs (w.spread B) (hams r (2*j)) := by
  let t := ls.length-j
  let front := ls.take t
  let back := ls.drop t
  have size : back.length=j := by simp only [back,List.length_drop,t]; omega
  have count : front.length=t := by simp [front,t]
  have f : ∀ x ∈ front, Tour r a x := fun x hx => hl x (List.mem_of_mem_take hx)
  have g : ∀ x ∈ back, Tour r a x := fun x hx => hl x (List.mem_of_mem_drop hx)
  refine ⟨tours a front,tours a back,?_,by rw [countTours _ _ f,count],chainTours ..,?_,?_⟩
  · have e : front ++ back = ls := List.take_append_drop ..
    calc
      _ = tours a (front++back) := by rw [e]
      _ = _ := by simp [tours]
  · intro left
    obtain ⟨y,ys,hy,u,v,m,q,s,z⟩ := head left
    have eq : front=y::ys.take (t-1) := by
      unfold front
      rw [hy]
      cases h : t with
      | zero => unfold t at h; omega
      | succ t => simp
    rw [eq]
    change Prefix a l (route a y a + tours a (ys.take (t-1)))
    rw [q]
    rcases chainTours a (ys.take (t-1)) with e|⟨L,e⟩
    · exact ⟨u,v,m,by rw [e,add_zero],s,z⟩
    exact ⟨u,v,m++a::L,by rw [e]; exact (route_split a a a (u::v::m) L).symm,s,z⟩
  · simpa only [size] using w.liftTours a back g hr

lemma ordinary [Nonempty X] (hr : 5≤r) (a : X) (l : List X) (C D B : Edges X)
    (tour : Tour r a l) (c : Chain a C) (p : Packs (w.spread B) (hams r h))
    (d : w.Flex D) (three : D.card%3=0)
    (valid : Valid (route a l a + (D+C) + B))
    (size : 2*(D.card+C.card+r)+r*h = r*(r-1)) :
    PForm r h ∧ ((6<r → h+5≤r → Prefix a l C) → LForm r (h+1)) := by
  have bd := w.host (a::l) tour.1 _ valid
  rw [spread_add,←add_assoc] at bd
  have v : Valid (route a l a+C) := by
    apply valid.sub
    exact le_trans (add_le_add_right (Multiset.le_add_left ..) _) (Multiset.le_add_right ..)
  refine ⟨w.fromPath a l C D _ tour.1 tour.2 c ⟨d,three,p⟩ v bd size,?_⟩
  intro hc
  obtain ⟨H,q,le⟩ := w.singleL a l tour.1 tour.2 hr
  have aux := w.board_clean _ tour.1
  have pack : Packs (H+w.spread B) (hams r (h+1)) := by
    rw [hams,add_comm h 1,replicate_add]
    exact Lift.add q p
  apply w.fromLadder a (zig ((a::l).map w.p)) C D _
    ((Multiset.coe_eq_coe.mp (zig_verts _)).nodup_iff.mpr aux)
    (by simpa only [zig_len,List.length_map,List.length_cons] using tour.2)
    c (h:=h+1) ⟨d,three,pack⟩ (v.sub (Multiset.le_add_left ..))
  · exact fun x y => w.prefixCorner (hc x (by omega))
  · rw [ladder,zig_bars]
    rw [spread_add] at bd
    apply le_trans _ bd
    rw [show ∀ i j k t m : World r, i+j+k+(t+m)=i+(j+t+k)+m by intros; ac_rfl]
    exact add_le_add_left (add_le_add_right (add_le_add_left le _) _) _
  rw [Nat.mul_add r (h+1),Nat.mul_add r h,Nat.mul_one]
  omega
end Board
end Lift
end

section
/- Walecki tours on n finite cells and one point at infinity, classified by sums. -/
namespace Lift.Wheel
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {n i j : ℕ}
abbrev Point (n : ℕ) := Fin (n+1)
def top (n : ℕ) : Point n := Fin.last n
def raw (n x y : ℕ) := if x=n then 2*y else if y=n then 2*x else x+y
def reduce (n a : ℕ) := if a=0 then n else if n<a then a-n else a
def tint (x y : Point n) := reduce n (raw n x.val y.val)
def color (e : Sym2 (Point n)) : ℕ :=
  Sym2.lift ⟨tint,by intro x y; unfold tint raw; split_ifs <;> congr 1 <;> omega⟩ e
lemma pair (a b : Point n) : color s(a,b) = tint a b := rfl
def step (n i j : ℕ) :=
  if j%2=0 then i+j/2 else if (j+1)/2 ≤ i then i-(j+1)/2 else n+i-(j+1)/2
def pos (n i j : ℕ) : Point n := ⟨min (step n i j) n, by omega⟩
def line (n i : ℕ) := (List.range n).map (pos n i)
def lap (n i : ℕ) := route (top n) (line n i) (top n)
def Usable (n i : ℕ) := 1 ≤ i ∧ 2*i ≤ n

lemma finite (u : Usable n i) (h : j<n) : step n i j < n := by
  unfold step; unfold Usable at u
  split_ifs <;> omega

lemma val (u : Usable n i) (h : j<n) : (pos n i j).val = step n i j :=
  min_eq_left (finite u h).le

lemma tour (u : Usable n i) : Tour (n+1) (top n) (line n i) := by
  refine ⟨List.nodup_cons.mpr ⟨?_,?_⟩,by simp [line]⟩
  · intro h
    obtain ⟨j,hj,e⟩ := List.mem_map.mp h
    have q := congrArg Fin.val e
    rw [val u (List.mem_range.mp hj)] at q
    exact (finite u (List.mem_range.mp hj)).ne q
  apply List.Nodup.map_on _ List.nodup_range
  intro j hj k hk e
  rw [List.mem_range] at hj hk
  have q := congrArg Fin.val e
  rw [val u hj,val u hk] at q
  unfold step at q
  split_ifs at q <;> omega

lemma first (u : Usable n i) : color s(top n,pos n i 0)=2*i := by
  rw [pair,tint,val u (by unfold Usable at u;omega)]
  unfold top raw reduce step
  simp only [Fin.val_last,↓reduceIte]
  unfold Usable at u
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
lemma middle (u : Usable n i) (h : j+1<n) :
    color s(pos n i j,pos n i (j+1)) = if j%2=0 then 2*i-1 else 2*i := by
  have a := finite u (show j<n by omega)
  have b := finite u h
  rw [pair,tint, val u (by omega),val u h,raw,if_neg a.ne,if_neg b.ne]
  unfold step at *
  unfold Usable at u
  split_ifs at * <;> unfold reduce <;> split_ifs <;> omega

lemma last (u : Usable n i) :
    color s(pos n i (n-1),top n) = if n%2=0 then 2*i else 2*i-1 := by
  have z := finite u (show n-1<n by unfold Usable at u; omega)
  rw [pair,tint,val u (by omega),raw,if_neg z.ne,if_pos (show (top n).val=n by rfl)]
  unfold step reduce
  unfold Usable at u
  split_ifs <;> omega

lemma route_all {X : Type} (a b : X) (f : ℕ → X) (N : ℕ)
    (p : Sym2 X → Prop) (lo : 0<N) (one : p s(a,f 0)) (endp : p s(f (N-1),b))
    (mid : ∀ j, j+1<N → p s(f j,f (j+1))) :
    ∀ e ∈ route a ((List.range N).map f) b, p e := by
  induction N generalizing b with
  | zero => omega
  | succ N ih =>
    rw [List.range_succ,List.map_append,List.map_singleton,route_split _ _ _ _ [],route]
    intro e he
    rcases mem_add.mp he with l|r
    · cases N with
      | zero => simp [route] at l; rwa [l]
      | succ n => exact ih _ (by omega) (mid n (by omega)) (fun j h => mid j (by omega)) e l
    rw [mem_singleton.mp r]
    exact endp

lemma colors (u : Usable n i) (e) (m : e ∈ lap n i) :
    color e=2*i-1 ∨ color e=2*i := by
  apply route_all (top n) (top n) (pos n i) n (fun e => color e=2*i-1 ∨ color e=2*i)
    (by unfold Usable at u;omega) (.inr (first u)) _ _ _ m
  · rw [last u]; split <;> simp
  intro j hj
  rw [middle u hj]; split <;> simp

lemma valid (h : 4 ≤ n) (u : Usable n i) : Valid (lap n i) :=
  validPolygon (tour u).1 (by simp [line]; omega)
end Lift.Wheel
end

section
/- Disjointness and the two common initial corners of consecutive Walecki tours. -/
namespace Lift.Wheel
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {n i j : ℕ}

def group (n : ℕ) (S : List ℕ) := tours (top n) (S.map (line n))

lemma splitGroup (i : ℕ) (s : List ℕ) : group n (i::s) = lap n i + group n s := rfl
lemma members {s : List ℕ} {e} (h : e ∈ group n s) :
    ∃ i ∈ s, e ∈ lap n i := by
  induction s with
  | nil => simp [group,tours] at h
  | cons i s ih =>
    rcases mem_add.mp h with he|he
    · exact ⟨i,by simp,he⟩
    obtain ⟨j,m,w⟩ := ih he
    exact ⟨j,by simp [m],w⟩

lemma groups (hr : 4 ≤ n) (s : List ℕ) (nd : s.Nodup) (ok : ∀ i ∈ s, Usable n i) :
    Valid (group n s) := by
  induction s with
  | nil => simpa [group,tours] using (Valid.zero (V:=Point n))
  | cons i s ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have u := ok i (by simp)
    have small : ∀ j ∈ s, Usable n j := fun j hj => ok j (by simp [hj])
    apply (valid hr u).combine (ih nd small)
    intro e m f
    obtain ⟨j,hj,z⟩ := members f
    have := colors u e m
    have := colors (small j hj) e z
    have : i=j := by omega
    exact no (this ▸ hj)

lemma allTours {s : List ℕ} (ok : ∀ i ∈ s, Usable n i) :
    ∀ l ∈ s.map (line n), Tour (n+1) (top n) l := by
  intro l h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact tour (ok i hi)

lemma beginLine (hr : 4 ≤ n) (i : ℕ) :
    ∃ l, line n i = pos n i 0::pos n i 1::pos n i 2::pos n i 3::l := by
  have q : List.range n = [0,1,2,3] ++ List.range' 4 (n-4) := by
    calc
      _ = List.range' 0 (4+(n-4)) := by rw [Nat.add_sub_of_le hr,List.range_eq_range']
      _ = _ := by rw [←List.range'_append]; rfl
  rw [line,q]
  exact ⟨_,rfl⟩

lemma initial (hr : 4 ≤ n) : Board.Prefix (top n) (line n 2) (lap n 1) := by
  obtain ⟨l,e⟩ := beginLine hr 1
  obtain ⟨m,g⟩ := beginLine hr 2
  rw [lap,e,g]
  exact ⟨_,_,_,rfl,by simp [pos,step],by simp [pos,step]⟩

def board (n : ℕ) : Board (Point n) (Fin (2*(n+1))) where
  p i := (⟨2*i.val,by omega⟩,⟨2*i.val+1,by omega⟩)
  l := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
  r := by intro i j h; apply Fin.ext; have := congrArg Fin.val h; simp at this; omega
  sep := by intro i j h; have := congrArg Fin.val h; simp at this; omega

def rest (n : ℕ) := 1::List.range' 3 (n/2-2)

lemma restSize (hr : 4 ≤ n) : (rest n).length=n/2-1 := by simp [rest]; omega
lemma restOk (hr : 4 ≤ n) : ∀ i ∈ 2::rest n, Usable n i := by
  simp only [rest,List.mem_cons,List.mem_range',Usable]
  intro i hi
  rcases hi with rfl|rfl|⟨x,hx,rfl⟩ <;> omega
lemma restNd (n : ℕ) : (2::rest n).Nodup := by simp [rest,List.mem_range',List.nodup_range']; constructor <;> intros <;> omega

theorem regular (hr : 4≤n) (j : ℕ) (hj : j ≤ n/2-1)
    (D : Edges (Point n)) (f : (board n).Flex D) (three : D.card%3=0)
    (valid : Valid (group n (2::rest n) + D))
    (size : 2*D.card + (n+1)*(2*(n/2)) = (n+1)*n) :
    PForm (n+1) (2*j) ∧ LForm (n+1) (2*j+1) := by
  let w := board n
  let a := top n
  let l := line n 2
  let ls := (rest n).map (line n)
  have len : ls.length=n/2-1 := by simpa [ls] using restSize hr
  obtain ⟨C,B,eq,num,c,corner,p⟩ := w.splitTours a l ls
    (allTours (fun i hi => restOk hr i (by simp [hi]))) (by omega) j (by omega)
    (fun _ => ⟨line n 1,_,rfl,initial hr⟩)
  have vv : Valid (route a l a + (D+C) + B) := by
    change Valid (route a l a + tours a ls + D) at valid
    rw [eq] at valid
    convert valid using 1
    ac_rfl
  have size' : 2*(D.card+C.card+(n+1))+(n+1)*(2*j) = (n+1)*(n+1-1) := by
    rw [num,len,show n+1-1=n by omega,←size]
    rw [show 2*(n/2) = 2*((n/2-1-j)+1+j) by omega]
    ring
  obtain ⟨p1,p2⟩ := w.ordinary (by omega) a l C D B (tour (by unfold Usable; omega)) c p f three vv size'
  exact ⟨p1,p2 (fun _ h => corner (by omega))⟩
end Lift.Wheel
end

section
/- Full even-length theorem on orders two modulo four. -/
namespace Lift.Wheel
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
theorem oddOffers (r : ℕ) (hr : 5≤r) (odd : r%2=1) : Offers r := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  intro h bound
  have hn : 4 ≤ n := by omega
  have v := groups hn (2::rest n) (restNd n) (restOk hn)
  obtain ⟨p,l⟩ := regular hn (h/2) (by omega) 0 (board n).flexZero (by simp)
    (by simpa using v) (by simp [show 2*(n/2)=n by omega])
  rw [Nat.mul_mod,odd]
  by_cases ev : h%2=0
  · left
    rw [show 2*(h/2)=h by omega] at p
    exact ⟨p,by omega⟩
  right
  rw [show 2*(h/2)+1=h by omega] at l
  exact ⟨l,by omega⟩

end Lift.Wheel
end

section
/- Pair the outgoing arcs of a tour at opposite ends of each matching edge. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {V X : Type}
lemma arcMap (a b : X) (l : List X) (nd : (a::l).Nodup) :
    ∃ f : X → X, route a l b = (↑(a::l) : Multiset X).map (fun i => s(i,f i)) := by
  induction l generalizing a with
  | nil => exact ⟨fun _ => b,rfl⟩
  | cons x l ih =>
    obtain ⟨no,h⟩ := List.nodup_cons.mp nd
    obtain ⟨f,eq⟩ := ih x h
    let g := fun i => if i=a then x else f i
    refine ⟨g,?_⟩
    rw [route,←cons_coe,map_cons,eq]
    have e : (↑(x::l) : Multiset X).map (fun i => s(i,g i)) =
        (↑(x::l) : Multiset X).map (fun i => s(i,f i)) := by
      apply Multiset.map_congr rfl
      intro i hi
      have ne : i ≠ a := by rintro rfl; exact no hi
      simp [g,ne]
    rw [e]; simp [g]

def withArcs (M : Edges X) (f : X → X) : Edges X :=
  M + (leaveEnds M).map (fun i => s(i,f i))
lemma withArcs_add (M N : Edges X) (f : X → X) :
    withArcs (M+N) f = withArcs M f + withArcs N f := by
  simp only [withArcs,leaveEnds,add_bind,map_add]
  ac_rfl

namespace Board
variable (w : Board X V)
lemma arcFlex (M : Edges X) (f : X → X) (v : Valid (withArcs M f)) :
    w.Flex (withArcs M f) ∧ (withArcs M f).card=3*M.card := by
  induction M using Multiset.induction_on with
  | empty => simpa [withArcs,leaveEnds] using w.flexZero
  | cons e M ih =>
    induction e using Sym2.ind with
    | h x y =>
      have eq : withArcs {s(x,y)} f = route (f x) [x,y] (f y) := by
        simp only [withArcs,leaveEnds,singleton_bind,show s(x,y).toMultiset=x ::ₘ {y} from rfl,map_cons,route]
        rw [Sym2.eq_swap (a:=f x) (b:=x)]
        simp [cons_swap]
      have part : withArcs (s(x,y) ::ₘ M) f = route (f x) [x,y] (f y) + withArcs M f := by
        rw [←singleton_add,withArcs_add,eq]
      rw [part] at v ⊢
      have a := v.sub (Multiset.le_add_right ..)
      obtain ⟨b,h⟩ := ih (v.sub (Multiset.le_add_left ..))
      refine ⟨w.flexAdd (w.trail _ _ _ a.1 a.2) b (by simp [cardRoute]),?_⟩
      rw [card_add,cardRoute,h,card_cons]; simp; omega

theorem matching (M : Edges X) (a : X) (l : List X) (nd : (a::l).Nodup)
    (ends : leaveEnds M=↑(a::l)) (v : Valid (M+route a l a)) :
    w.Flex (M+route a l a) ∧ (M+route a l a).card%3=0 := by
  obtain ⟨f,e⟩ := arcMap a a l nd
  have eq : withArcs M f=M+route a l a := by rw [withArcs,ends,e]
  rw [←eq] at v ⊢
  obtain ⟨p,h⟩ := w.arcFlex M f v
  exact ⟨p,by omega⟩
end Board
end Lift
end

section
/- The complement of the even-order quotient tours is a perfect matching. -/
namespace Lift.Wheel
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {n i : ℕ}

lemma visits (u : Usable n i) :
    (↑(top n::line n i) : Multiset (Point n)) = Finset.univ.val := by
  apply eq_of_le_of_card_le
  · apply le_iff_count.mpr
    intro x
    rw [nodup_iff_count_eq_one.mp Finset.univ.nodup _ (Finset.mem_univ x)]
    exact nodup_iff_count_le_one.mp (show (↑(top n::line n i) : Multiset (Point n)).Nodup from
      (tour u).1) _
  simp [Point,line]

lemma tourDeg (S : List ℕ) (ok : ∀ i ∈ S, Usable n i) (x : Point n) :
    (leaveEnds (group n S)).count x = 2*S.length := by
  induction S with
  | nil => simp [leaveEnds,group,tours]
  | cons i s ih =>
    have u := ok i (by simp)
    have e : leaveEnds (lap n i) = (Finset.univ.val : Multiset (Point n)) + Finset.univ.val := by
      rw [lap,route_ends,←visits u]
      simp only [←cons_coe,←singleton_add]; ac_rfl
    rw [splitGroup,show ∀ A B : Edges (Point n), leaveEnds (A+B)=leaveEnds A + leaveEnds B from
      fun _ _ => add_bind ..,count_add,e,count_add,
      nodup_iff_count_eq_one.mp Finset.univ.nodup _ (Finset.mem_univ x),
      ih (by intros; apply ok; simp_all),List.length_cons]
    omega

lemma spare (hr : 4≤n) (S : List ℕ) (ok : ∀ i ∈ S, Usable n i) (nd : S.Nodup)
    (size : 2*S.length+1=n) :
    ∃ M : Edges (Point n), Valid (M+group n S) ∧ leaveEnds M=Finset.univ.val ∧
      2*M.card=n+1 := by
  have v := groups hr S nd ok
  obtain ⟨M,eq⟩ := exists_add_of_le v.le
  have vv : Valid (allEdges (Point n)) := ⟨(completeGraph _).edgeFinset.nodup,by simp [allEdges]⟩
  have one : leaveEnds M=Finset.univ.val := by
    ext x
    rw [nodup_iff_count_eq_one.mp Finset.univ.nodup _ (Finset.mem_univ x)]
    have deg : (leaveEnds (allEdges (Point n))).count x = n := by
      rw [← leaveNeighbors_card _ _ (completeGraph _).edgeFinset.nodup (by simp [allEdges])]
      have e : leaveNeighbors (allEdges (Point n)) x = Finset.univ.erase x := by
        ext y
        simp [leaveNeighbors,allEdges,ne_comm]
      rw [e,Finset.card_erase_of_mem (Finset.mem_univ x),Finset.card_univ,Fintype.card_fin]
      rfl
    rw [eq,leaveEnds,add_bind,count_add] at deg
    have q := tourDeg S ok x
    unfold leaveEnds at q ⊢
    omega
  exact ⟨M,by rw [add_comm,←eq]; exact vv,one,by rw [←leaveEnds_handshaking,one]; simp [Point]⟩
end Lift.Wheel
end

section
/- Even quotient order, requests for zero or one full lift. -/
namespace Lift.Wheel
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {n i : ℕ}

lemma lowIndex (hr : 5 ≤ n) (odd : n%2=1) :
    ∃ (i : ℕ) (S : List ℕ), (i::2::S).Nodup ∧ (∀ j ∈ i::2::S, Usable n j) ∧
      2*S.length+5=n ∧ (6≤n → ∃ s, S=1::s) := by
  by_cases x : 6 ≤ n
  · refine ⟨n/2,1::List.range' 3 (n/2-3),?_,?_,by simp;omega,fun _ => ⟨_,rfl⟩⟩
    · simp [List.mem_range',List.nodup_range']
      grind
    simp only [List.mem_cons,List.mem_range',Usable]
    intro j hj
    rcases hj with rfl|rfl|rfl|⟨k,hk,rfl⟩ <;> omega
  refine ⟨1,[],by simp,?_,by simp;omega,by omega⟩
  simp [Usable];omega

theorem low (hr : 5≤n) (odd : n%2=1) : PForm (n+1) 0 ∧ LForm (n+1) 1 := by
  obtain ⟨i,S,nd,ok,len,head⟩ := lowIndex hr odd
  have u := ok i (by simp)
  have z := ok 2 (by simp)
  obtain ⟨M,v,e,c⟩ := spare (by omega) _ ok nd (by simp; omega)
  let D := M + lap n i
  let C := group n S
  let w := board n
  let a := top n
  let l := line n 2
  have eq : M + group n (i::2::S) = D + (route a l a + C) := by
    rw [splitGroup,splitGroup,←add_assoc];rfl
  rw [eq] at v
  have vd : Valid D := v.sub (Multiset.le_add_right ..)
  obtain ⟨f,three⟩ := w.matching M _ _ (tour u).1 (e.trans (visits u).symm) vd
  have p : Packs (w.spread 0) (hams (n+1) 0) := by simpa [hams] using empty (w.spread 0)
  have vv : Valid (route a l a+(D+C)+0) := by rw [add_zero,add_left_comm];exact v
  have size : 2*(D.card+C.card+(n+1))+(n+1)*0=(n+1)*(n+1-1) := by
    have gc : C.card=(n+1)*S.length := by
      simpa [C,group] using countTours (top n) (S.map (line n)) (r:=n+1)
        (allTours (fun j hj => ok j (by simp [hj])))
    rw [gc,show D.card=M.card+(n+1) by rw [show D=M+lap n i by rfl,card_add,lap,cardRoute,(tour u).2],
      show n+1-1=n by omega]
    calc
      _ = 2*M.card+(n+1)*(2*S.length+4) := by ring
      _ = (n+1)*(2*S.length+5) := by rw [c]; ring
      _ = _ := by rw [len]
  obtain ⟨p1,p2⟩ := w.ordinary (by omega) a l C D 0 (tour z) (chainTours ..) p f three vv size
  refine ⟨p1,p2 (fun h _ => ?_)⟩
  obtain ⟨s,hs⟩ := head (by omega)
  obtain ⟨x,y,t,g,hx,hy⟩ := initial (n:=n) (by omega)
  unfold C
  rw [hs,splitGroup,g]
  rcases chainTours (top n) (s.map (line n)) with m|⟨L,m⟩
  · change group n s=0 at m
    exact ⟨x,y,t,by rw [m,add_zero],hx,hy⟩
  change group n s=_ at m
  exact ⟨x,y,t++a::L,by rw [m]; exact (route_split a a a (x::y::t) L).symm,hx,hy⟩
end Lift.Wheel
end

section
/- Three special tours sharing the last three sum classes. -/
namespace Lift.Wheel
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {n j : ℕ}
def fld (n k : ℕ) : Point n := ⟨min k n,by omega⟩
def A (n : ℕ) := fld n (n-1)
def B (n : ℕ) := fld n (n/2)
def Z (n : ℕ) := fld n 0
def leap (n : ℕ) (d : Bool) (j : ℕ) :=
  if d then (if j%2=0 then j else n-(j+1))
  else (if j%2=0 then j/2 else n-(j+1)/2)
def pt (n : ℕ) (d : Bool) (j : ℕ) := fld n (leap n d j)
def alt (n : ℕ) (d : Bool) := (List.range n).map (pt n d)
def stop (n : ℕ) (d : Bool) := if d then A n else B n

lemma leap_lt (d : Bool) (h : j<n) (odd : n%2=1) : leap n d j < n := by
  unfold leap
  split_ifs <;> omega
lemma ptval (d : Bool) (h : j<n) (odd : n%2=1) : (pt n d j).val=leap n d j :=
  min_eq_left (leap_lt d h odd).le
lemma altTour (d : Bool) (odd : n%2=1) : Tour (n+1) (top n) (alt n d) := by
  refine ⟨List.nodup_cons.mpr ⟨?_,?_⟩, by simp [alt]⟩
  · intro h
    obtain ⟨j,hj,e⟩ := List.mem_map.mp h
    have q := congrArg Fin.val e
    rw [ptval d (List.mem_range.mp hj) odd] at q
    exact (leap_lt d (List.mem_range.mp hj) odd).ne q
  apply List.Nodup.map_on _ List.nodup_range
  intro j hj k hk e
  rw [List.mem_range] at hj hk
  have q := congrArg Fin.val e
  rw [ptval d hj odd,ptval d hk odd] at q
  unfold leap at q
  split_ifs at q <;> omega

lemma altColor (h : 5 ≤ n) (odd : n%2=1) (d : Bool) (e)
    (he : e ∈ route (top n) (alt n d) (top n)) :
    color e=n ∨ color e=(if d then n-2 else n-1) := by
  apply route_all (top n) (top n) (pt n d) n
    (fun e => color e=n ∨ color e=(if d then n-2 else n-1)) (by omega) _ _ _ _ he
  · left
    rw [pair,tint,ptval d (by omega) odd]
    cases d <;> simp [raw,top,leap,reduce]
  · right
    rw [pair,tint,ptval d (by omega) odd,raw,if_neg (leap_lt d (by omega) odd).ne,if_pos (show (top n).val=n by rfl)]
    unfold leap reduce; split_ifs <;> omega
  intro j hj
  rw [pair,tint,ptval d (by omega) odd,ptval d hj odd,raw,
    if_neg (leap_lt d (by omega) odd).ne,if_neg (leap_lt d hj odd).ne]
  unfold leap reduce; split_ifs <;> omega

lemma extro (n : ℕ) (f : ℕ → Point n) (h : 5 ≤ n) :
    ∃ t, (List.range n).map f=f 0::(t++[f (n-1)]) := by
  have e : List.range n=List.range (n-1) ++ [n-1] := by
    rw [←List.range_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤n by omega)]
  have a : List.range (n-1)=0::List.range' 1 (n-2) := by
    rw [List.range_eq_range',show n-1=n-2+1 by omega]
    rfl
  rw [e,a,List.map_append,List.map_cons,List.map_singleton]
  exact ⟨_,rfl⟩

def Rod (n : ℕ) (x y : Point n) (l : List (Point n)) := Tour (n+1) (top n) (x::(l++[y]))

lemma altRod (h : 5≤n) (odd : n%2=1) (d : Bool) :
    ∃ t, Rod n (Z n) (stop n d) t ∧
      ∀ e ∈ route (Z n) t (stop n d), color e=n ∨ color e=(if d then n-2 else n-1) := by
  have x : pt n d 0=Z n := by cases d <;> rfl
  have y : pt n d (n-1)=stop n d := by
    cases d <;> simp [pt,leap,stop,show (n-1)%2=0 by omega,A,B,show (n-1)/2=n/2 by omega]
  obtain ⟨t,g⟩ := extro n (pt n d) h
  rw [x,y] at g
  refine ⟨t,by rw [Rod,←g];exact altTour d odd,?_⟩
  intro e he
  apply altColor h odd d
  rw [alt,g,route,route_split _ _ (top n) t []]
  exact mem_cons.mpr (.inr (mem_add.mpr (.inl he)))

lemma mainRod (h : 5≤n) (odd : n%2=1) :
    ∃ t, line n (n/2)=B n::(t++[A n]) ∧ Rod n (B n) (A n) t ∧
      ∀ e ∈ route (B n) t (A n), color e=n-2 ∨ color e=n-1 := by
  have u : Usable n (n/2) := by unfold Usable;omega
  have x : pos n (n/2) 0=B n := by simp [pos,step,B,fld]
  have y : pos n (n/2) (n-1)=A n := by
    simp [pos,step,show (n-1)%2=0 by omega,A,fld,show n/2+(n-1)/2=n-1 by omega]
  obtain ⟨t,g⟩ := extro n (pos n (n/2)) h
  rw [x,y] at g
  refine ⟨t,g,by rw [Rod,←g];exact tour u,?_⟩
  intro e he
  have := colors u e (by
    rw [lap,line,g,route,route_split _ _ (top n) t []]
    exact mem_cons.mpr (.inr (mem_add.mpr (.inl he))))
  omega
end Lift.Wheel
end

section
/- Use opposite halves of every shared tile. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {V X : Type}

lemma subsetValid {E F : Edges V} (h : Valid E) (sub : ∀ e ∈ E, e ∈ F) : E ≤ F := by
  apply le_iff_count.mpr
  intro e
  by_cases he : e ∈ E
  · rw [nodup_iff_count_eq_one.mp h.1 _ he]
    exact count_pos.mpr (sub _ he)
  simp [count_eq_zero.mpr he]
lemma link_flip (a b : Cell V) : link a b = link b a := by
  simp only [link,Sym2.eq_swap (a:=a.1) (b:=b.1),Sym2.eq_swap (a:=a.2) (b:=b.2)]
lemma link_both (a b : Cell V) : link a.swap b.swap=link a b := by simp [link]; exact cons_swap _ _ 0
lemma link_move (a b : Cell V) : link a.swap b=link a b.swap := by simpa using link_both a b.swap

namespace Board
variable (w : Board X V)
def face (d : Bool) (e : Sym2 X) : Edges V :=
  Sym2.lift ⟨fun x y => if d then link (w.p x) (w.p y).swap else link (w.p x) (w.p y),by
    intro a b
    cases d
    · exact link_flip ..
    exact (link_flip _ _).trans (link_move _ _)⟩ e
def half (d : Bool) (E : Edges X) := E.bind (w.face d)
lemma halfAdd (d : Bool) (E F : Edges X) :
    w.half d (E+F)=w.half d E+w.half d F := add_bind ..
lemma halfMono (d : Bool) (E F : Edges X) (le : E ≤ F) : w.half d E ≤ w.half d F := by
  obtain ⟨K,rfl⟩ := exists_add_of_le le
  rw [halfAdd];exact Multiset.le_add_right ..
lemma both (E : Edges X) : w.half false E + w.half true E = w.spread E := by
  induction E using Multiset.induction_on with
  | empty => simp [half,spread]
  | cons e E ih =>
    induction e using Sym2.ind with
    | h x y =>
      rw [←singleton_add,halfAdd,halfAdd,spread_add,add_add_add_comm,ih]
      simp [half,face,spread_single,tile]

lemma plainPath (x y : X) (l : List X) :
    w.half false (route x l y) = path link (w.p x) (l.map w.p) (w.p y) := by
  induction l generalizing x with
  | nil => simp [route,half,face,path]
  | cons i l ih =>
    rw [route,←singleton_add,halfAdd,ih]
    simp [half,face,path]
lemma otherPath (x y : X) (l : List X) :
    Strand (w.p x) (w.p y) (l.map w.p) (w.half true (route x l y)) := by
  have e := w.both (route x l y)
  rw [←tiles_chain,split_tiles,List.map_cons,List.map_append,List.map_cons,List.map_nil,strip_path,plainPath] at e
  rw [add_left_cancel e]
  exact crossStrand ..

lemma mixed (x y : X) (l : List X) (p : Sym2 X → Prop) :
    Strand (w.p x) (w.p y) (l.map w.p)
      (w.half false ((route x l y).filter p)+w.half true ((route x l y).filter (fun e => ¬p e))) := by
  induction l generalizing x with
  | nil =>
    rw [route,show ({s(x,y)} : Edges X)=s(x,y)::ₘ 0 by rfl,filter_cons,filter_cons]
    by_cases e : p s(x,y)
    · simp [route,half,e,face];exact ⟨_,[],.inl rfl,rfl,rfl⟩
    simp [route,half,e,face];exact ⟨_,[],.inr rfl,rfl,rfl⟩
  | cons i l ih =>
    rw [List.map_cons,route,filter_cons,filter_cons]
    by_cases e : p s(x,i)
    · simp only [e,if_true,not_true_eq_false,if_false]
      rw [zero_add,halfAdd,add_assoc]
      apply strandStep _ _ _ _ _ _ _ (ih i)
      left;simp [half,face]
    simp only [e,if_false,not_false_eq_true,if_true]
    rw [zero_add,halfAdd,add_left_comm]
    apply strandStep _ _ _ _ _ _ _ (ih i)
    right;simp [half,face]

lemma pieces {E F G T : Edges X}
    (p : Sym2 X → Prop)
    (l : E+G.filter p ≤ T) (r : F+G.filter (fun e => ¬ p e) ≤ T) :
    w.half false E + w.half true F +
      (w.half false (G.filter p)+w.half true (G.filter (fun e => ¬p e))) ≤ w.spread T := by
  rw [add_add_add_comm,←halfAdd,←halfAdd,←both]
  exact add_le_add (w.halfMono _ _ _ l) (w.halfMono _ _ _ r)
end Board
end Lift
end

section
/- Separate the three caps from the ordinary tours and internal links. -/
namespace Lift.Wheel
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {n : ℕ} {x y : Point n} {l : List (Point n)}
lemma rodValid (d : Rod n x y l) :
    Valid (route x l y) ∧ ∀ e ∈ route x l y, top n ∉ e := by
  have nd := d.1
  constructor
  · have v := validPolygon nd (by simp)
    rw [route,←singleton_add,route_split _ _ _ l []] at v
    exact (v.sub (Multiset.le_add_left ..)).sub (Multiset.le_add_right ..)
  intro e m f
  have t : top n ∈ leaveEnds (route x l y) := mem_bind.mpr ⟨e,m,Sym2.mem_toMultiset.mpr f⟩
  rw [route_ends] at t
  apply (List.nodup_cons.mp nd).1
  simp at t ⊢
  grind

def upper (n : ℕ) : Edges (Point n) :=
  (allEdges (Point n)).filter (fun e => top n ∉ e ∧ n-2 ≤ color e)
def caps (n : ℕ) : Edges (Point n) :=
  {s(top n,B n)} + {s(top n,A n)} + {s(top n,Z n)}
def special (n : ℕ) := upper n + caps n

lemma allValid (n : ℕ) : Valid (allEdges (Point n)) :=
  ⟨(completeGraph _).edgeFinset.nodup,by simp [allEdges]⟩
lemma upperValid (n : ℕ) : Valid (upper n) := (allValid n).sub (filter_le _ _)

lemma capsValid (h : 5≤n) : Valid (caps n) := by
  have f : top n ≠ A n ∧ top n ≠ B n ∧ top n ≠ Z n ∧ B n ≠ A n ∧ B n ≠ Z n ∧ A n ≠ Z n := by
    simp [top,A,B,Z,fld,Fin.ext_iff];omega
  unfold caps
  rw [add_assoc]
  simp only [Valid, singleton_add,nodup_cons,nodup_singleton,mem_cons,mem_singleton,Sym2.eq_iff]
  grind

lemma capsColor (h : 5≤n) (odd : n%2=1) (e) (m : e ∈ caps n) :
    top n ∈ e ∧ n-2 ≤ color e := by
  simp only [caps,mem_add,mem_singleton] at m
  rcases m with (rfl|rfl)|rfl <;> constructor
  all_goals first | exact Sym2.mem_mk_left .. | skip
  all_goals rw [pair,tint]; simp only [raw,top,Fin.val_last,↓reduceIte,B,A,Z,fld]; unfold reduce; split_ifs <;> omega

lemma specialValid (h : 5≤n) (odd : n%2=1) :
    Valid (special n) ∧ ∀ e ∈ special n, n-2≤color e := by
  constructor
  · apply (upperValid n).combine (capsValid h)
    intro e a b
    exact (mem_filter.mp a).2.1 (capsColor h odd e b).1
  intro e m
  exact (mem_add.mp m).elim (fun a => (mem_filter.mp a).2.2) (fun b => (capsColor h odd e b).2)

lemma patch {a b c d : Point n} {s t : List (Point n)} (p : Sym2 (Point n) → Prop) [DecidablePred p]
    (f : Rod n a b s) (g : Rod n c d t)
    (fx : ∀ e ∈ route a s b, n-2≤color e)
    (gx : ∀ e ∈ route c t d, n-2≤color e)
    (dis : ∀ e ∈ route a s b, e ∈ route c t d → ¬p e) :
    route a s b + (route c t d).filter p ≤ upper n := by
  obtain ⟨v,v'⟩ := rodValid f
  obtain ⟨w,w'⟩ := rodValid g
  apply subsetValid (v.combine (w.sub (filter_le _ _)) ?_)
  · intro e he
    apply mem_filter.mpr
    rcases mem_add.mp he with h|h
    · exact ⟨mem_of_le v.le h,v' e h,fx e h⟩
    have y := (mem_filter.mp h).1
    exact ⟨mem_of_le w.le y,w' e y,gx e y⟩
  intro e he hh
  exact dis e he (mem_filter.mp hh).1 (mem_filter.mp hh).2

def center {n : ℕ} (e : Sym2 (Point n)) := color e=n
noncomputable def mixedEdges (n : ℕ) (E : Edges (Point n)) :=
  (board n).half false (E.filter center) + (board n).half true (E.filter (fun e => ¬center e))
lemma tileParts {s t u : List (Point n)}
    (f : Rod n (B n) (A n) s) (g : Rod n (Z n) (A n) t) (j : Rod n (Z n) (B n) u)
    (h : 5 ≤ n)
    (x : ∀ e ∈ route (B n) s (A n), color e=n-2 ∨ color e=n-1)
    (y : ∀ e ∈ route (Z n) t (A n), color e=n ∨ color e=n-2)
    (z : ∀ e ∈ route (Z n) u (B n), color e=n ∨ color e=n-1) :
    (board n).half false (route (B n) s (A n)) + (board n).half true (route (Z n) t (A n)) +
      mixedEdges n (route (Z n) u (B n)) ≤ (board n).spread (upper n) := by
  apply Board.pieces _ center
  · apply patch center f j (fun e m => by have := x e m; omega) (fun e m => by have := z e m; omega)
    intro e m _; unfold center; have := x e m; omega
  apply patch (fun e => ¬center e) g j (fun e m => by have := y e m; omega) (fun e m => by have := z e m; omega)
  intro e m p; unfold center; have := y e m; have := z e p;omega
end Lift.Wheel
end

section
/- Two ways to close a strand at the doubled infinity cell. -/
namespace Lift
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {V : Type} {r : ℕ} {a b p : Cell V} {E : Edges V}
def Either (a b : Cell V) := a=b ∨ a=b.swap
lemma either_tile (e : Either a b) (x : Cell V) : tile a x = tile b x := by
  rcases e with rfl|rfl
  · rfl
  rw [tile_symm,tile_symm b, tile,tile, Prod.swap_swap,add_comm]
lemma either_vert (e : Either a b) (xs : List (Cell V)) :
    (↑(verts (a::xs)) : Multiset V)=↑(verts (b::xs)) := by
  rcases e with rfl|rfl
  · rfl
  change (↑(b.2::b.1::verts xs) : Multiset V)=↑(b.1::b.2::verts xs)
  simp only [←cons_coe,cons_swap]

def Braced (r : ℕ) (p a b : Cell V) (E : Edges V) :=
  ∃ xs, Clean (p::a::(xs++[b])) ∧ xs.length+3=r ∧ Strand a b xs E

lemma Braced.swap (q : Braced r p a b E) : Braced r p.swap a b E := by
  obtain ⟨l,h,len,s⟩ := q
  exact ⟨l,(Multiset.coe_eq_coe.mp (either_vert (show Either p.swap p from .inr rfl) _)).nodup_iff.mpr h,len,s⟩

lemma Braced.star (q : Braced r p a b E) :
    Packs (E + fan b p.1 + fan a p.2) (hams r 1) := by
  obtain ⟨xs,h,len,s⟩ := q
  have nd : (verts (a::(xs++[b])) ++ [p.1] ++ [p.2]).Nodup := by
    have z : (↑(p.1::p.2::verts (a::(xs++[b]))) : Multiset V).Nodup := h
    simp only [←coe_nodup,←coe_add,←cons_coe,←singleton_add,coe_nil,add_zero] at z ⊢
    convert z using 1
    ac_rfl
  simpa [hams,replicate_succ,show 2*(xs.length+2)+2=2*r by omega] using strandCycle a b xs E s p.1 p.2 nd

lemma Braced.knot (q : Braced r p a b E) :
    ∃ (F : Edges V) (t : Cell V), Either t p ∧ F + link t b = tile p b ∧
      Packs (link p a + E + F) (hams r 1) := by
  obtain ⟨xs,h,len,⟨d,ys,o,v,rfl⟩⟩ := q
  have eq : (↑(verts (p::a::(ys++[d]))) : Multiset V) = ↑(verts (p::a::(xs++[b]))) := by
    have app (zs : List (Cell V)) (j : Cell V) : verts (zs++[j]) = verts zs ++ [j.1,j.2] := by simp [verts]
    change (↑(p.1::p.2::a.1::a.2::verts (ys++[d])) : Multiset V) =
      ↑(p.1::p.2::a.1::a.2::verts (xs++[b]))
    rcases o with rfl|rfl <;> simp only [←cons_coe,app,←coe_add,v,Prod.fst_swap,Prod.snd_swap,cons_swap]
  have e := congrArg Multiset.card v
  simp [verts_bag] at e
  have z : Packs (link p a + path link a ys d + link d p.swap) (hams r 1) := by
    have t := twist p d (a::ys) ((Multiset.coe_eq_coe.mp eq).nodup_iff.mpr h)
    rw [List.cons_append,strip,strip_path] at t
    simpa [hams,replicate_succ,show ys.length+1+2=r by omega] using t
  rcases o with rfl|rfl
  · exact ⟨_,p,.inl rfl,by rw [link_flip d p.swap,link_move,add_comm]; rfl,z⟩
  exact ⟨_,p.swap,.inr rfl,by rw [link_both,link_flip b p,link_move];rfl,z⟩

lemma triStars {s t u : Cell V} {F G : Edges V} (i : Braced r p s t E)
    (j : Braced r p u t F) (k : Braced r p u s G) :
    Packs (E+F+G+(tile p s + tile p t + tile p u)) (hams r 3) := by
  have h := Lift.add (Lift.add i.star j.swap.star) k.star
  simp only [Prod.fst_swap,Prod.snd_swap] at h
  rw [tile_symm p s,tile_symm p t,tile_symm p u,←fan_tile,←fan_tile,←fan_tile]
  convert h using 1
  · ac_rfl
  simp [hams,replicate_succ]

lemma triKnot {s t u : Cell V} {F G : Edges V} (E : Edges V)
    (j : Braced r p u t F) (k : Braced r p u s G) :
    ∃ H q, Either q p ∧ Packs H (hams r 2) ∧
      link q s + E + H ≤ E+F+G+(tile p s + tile p t + tile p u) := by
  obtain ⟨f,v,_,e,x⟩ := j.knot
  obtain ⟨g,q,w,d,y⟩ := k.swap.knot
  have b : Either q p := by rcases w with rfl|rfl <;> simp [Either]
  rw [either_tile (show Either p.swap p from .inr rfl)] at d
  refine ⟨link p u + F + f + (link p.swap u + G + g),q,b,?_,?_⟩
  · simpa [hams,replicate_succ] using Lift.add x y
  rw [←e,←d,tile,←link_move p u]
  apply le_trans (b:=(link q s + E + (link p u + F + f + (link p.swap u + G + g))) + link v t) (Multiset.le_add_right ..)
  apply le_of_eq; ac_rfl
end Lift
end

section
/- Three special factors give three Hamilton cycles, or two plus a ladder. -/
namespace Lift.Wheel
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {n : ℕ} {x y : Point n} {l : List (Point n)}
abbrev cell (n : ℕ) := (board n).p

lemma brace (d : Rod n x y l) {E : World (n+1)}
    (s : Strand (cell n x) (cell n y) (l.map (cell n)) E) :
    Braced (n+1) (cell n (top n)) (cell n x) (cell n y) E := by
  refine ⟨l.map (cell n),?_,?_,s⟩
  · simpa only [cell,List.map_cons,List.map_append,List.map_nil] using (board n).board_clean _ d.1
  have e := d.2
  simp at e ⊢;omega

theorem triad (h : 5≤n) (odd : n%2=1) :
    Packs ((board n).spread (special n)) (hams (n+1) 3) ∧
    ∃ H q, Either q (cell n (top n)) ∧ Packs H (hams (n+1) 2) ∧
      strip (q::(line n (n/2)).map (cell n)) + H ≤ (board n).spread (special n) := by
  obtain ⟨s,e,f,x⟩ := mainRod h odd
  obtain ⟨t,g,y⟩ := altRod h odd true
  obtain ⟨u,j,z⟩ := altRod h odd false
  have parts := tileParts f g j h x y z
  let w := board n
  let p := cell n (top n)
  let b := cell n (B n)
  let a := cell n (A n)
  let c := cell n (Z n)
  let E := w.half false (route (B n) s (A n))
  let F := w.half true (route (Z n) t (A n))
  let G := mixedEdges n (route (Z n) u (B n))
  have ab : Braced (n+1) p b a E := by
    apply brace f
    unfold E; rw [Board.plainPath]
    exact plainStrand ..
  have ac : Braced (n+1) p c a F := brace g (w.otherPath ..)
  have bc : Braced (n+1) p c b G := brace j (w.mixed _ _ _ center)
  have le : E+F+G+(tile p b+tile p a+tile p c) ≤ w.spread (special n) := by
    rw [special,caps,w.spread_add,w.spread_add,w.spread_add,w.spread_single,w.spread_single,w.spread_single]
    exact add_le_add parts le_rfl
  refine ⟨mono (triStars ab ac bc) le,?_⟩
  obtain ⟨H,q,o,hp,sub⟩ := triKnot E ac bc
  refine ⟨H,q,o,hp,?_⟩
  rw [e,List.map_cons,List.map_append,List.map_singleton,strip,strip_path]
  unfold E at sub le
  rw [Board.plainPath] at sub le
  exact sub.trans le
end Lift.Wheel
end

section
/- Remaining tours after the three special factors. -/
namespace Lift.Wheel
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {n : ℕ}

def prev (n : ℕ) := (n/2-1)::List.range' 1 (n/2-2)
lemma prevLen (h : 5≤n) : (prev n).length=n/2-1 := by simp [prev]; omega
lemma prevOk (h : 5≤n) (i) (hi : i ∈ prev n) : 1 ≤ i ∧ i<n/2 := by
  simp only [prev,List.mem_cons,List.mem_range'] at hi
  rcases hi with rfl|⟨k,hk,rfl⟩ <;> omega

lemma prevValid (h : 5≤n) (odd : n%2=1) : Valid (group n (prev n)+special n) := by
  have ok (i) (hi : i ∈ prev n) : Usable n i := by have := prevOk h i hi;unfold Usable;omega
  have nd : (prev n).Nodup := by
    simp [prev,List.mem_range',List.nodup_range'];intros;omega
  apply (groups (by omega) _ nd ok).combine (specialValid h odd).1
  intro e a b
  obtain ⟨i,hi,m⟩ := members a
  have := (specialValid h odd).2 e b
  have := colors (ok i hi) e m
  have := prevOk h i hi
  omega

lemma prevStart (h : 5≤n) : Board.Prefix (top n) (line n (n/2)) (lap n (n/2-1)) := by
  obtain ⟨l,e⟩ := beginLine (n:=n) (by omega) (n/2-1)
  obtain ⟨m,g⟩ := beginLine (n:=n) (by omega) (n/2)
  have x : pos n (n/2-1) 0=pos n (n/2) 1 := by
    simp [pos,step,show 1≤n/2 by omega]
  have y : pos n (n/2-1) 1=pos n (n/2) 3 := by
    simp [pos,step,show 2≤n/2 by omega,show 1≤n/2-1 by omega,Nat.sub_sub]
  rw [lap,e,g,x,y]
  exact ⟨_,_,_,rfl,by simp,by simp⟩

lemma corner' {q : Cell (Fin (2*(n+1)))} {l : List (Point n)} {C : Edges (Point n)}
    (e : Either q (cell n (top n))) (p : Board.Prefix (top n) l C) :
    (board n).Corner (q::l.map (cell n)) (top n) C := by
  have pos (i : Point n) (k : ℕ) (m : i ∈ (top n::l).take k) :
      (board n).InBlock ((q::l.map (cell n)).take k) i := by
    cases k with
    | zero => simp at m
    | succ k =>
      rw [List.take_succ_cons,←List.map_take]
      unfold Board.InBlock
      have f (x) := (Multiset.coe_eq_coe.mp (either_vert e ((l.take k).map (cell n)))).mem_iff (a:=x)
      rw [f,f]
      rw [List.take_succ_cons] at m
      have z : cell n i ∈ cell n (top n)::(l.take k).map (cell n) :=
        List.mem_map_of_mem (f:=cell n) m
      exact ⟨List.mem_flatMap.mpr ⟨_,z,by simp [cell]⟩,List.mem_flatMap.mpr ⟨_,z,by simp [cell]⟩⟩
  obtain ⟨y,z,t,rfl,hy,hz⟩ := p
  refine ⟨y,z,t,rfl,fun k hk => ⟨pos _ _ ?_,pos _ _ ?_⟩,fun k hk => pos _ _ ?_⟩
  · cases k <;> simp_all
  · exact List.mem_of_mem_take (i:=3) (by rw [List.take_take,min_eq_left hk];exact hy)
  exact List.mem_of_mem_take (i:=5) (by rw [List.take_take,min_eq_left hk];exact hz)

lemma bars' {V : Type} {q p : Cell V} (e : Either q p) (l : List (Cell V)) :
    bars (q::l) = bars (p::l) := by
  rcases e with rfl|rfl
  · rfl
  simp [bars,bar,Sym2.eq_swap]

lemma appendHams {r : ℕ} {E F : World r} {h k : ℕ} (p : Packs E (hams r h))
    (q : Packs F (hams r k)) : Packs (E+F) (hams r (h+k)) := by
  rw [hams,replicate_add]
  exact Lift.add p q
end Lift.Wheel
end

section
/- Allocate all Hamilton requests at even quotient order. -/
namespace Lift.Wheel
open SimpleGraph Multiset AlspachConjecture EvenJoinProof.AlspachSwitch
open scoped Classical
variable {n : ℕ}

lemma prevTours (h : 5≤n) : ∀ l ∈ (prev n).map (line n), Tour (n+1) (top n) l := by
  apply allTours
  intro i hi
  have := prevOk h i hi
  unfold Usable;omega

theorem highL (h : 5≤n) (odd : n%2=1) (j : ℕ) (hj : j≤n/2-1) :
    LForm (n+1) (2+2*j) := by
  let w := board n
  let a := top n
  let l := line n (n/2)
  let ls := (prev n).map (line n)
  have len : ls.length=n/2-1 := by simpa [ls] using prevLen h
  obtain ⟨C,T,eq,num,c,corner,p⟩ := w.splitTours a l ls (prevTours h) (by omega) j (by omega)
    (fun _ => ⟨line n (n/2-1),_,rfl,prevStart h⟩)
  obtain ⟨H,q,e,hp,sub⟩ := (triad h odd).2
  let L := q::l.map w.p
  have z : Tour (n+1) a l := tour (by unfold Usable;omega)
  have cl : Clean L :=
    (Multiset.coe_eq_coe.mp (either_vert e (l.map w.p))).nodup_iff.mpr (w.board_clean _ z.1)
  have size : 2*((0 : Edges (Point n)).card+C.card)+(n+1)*(2+2*j+1) = (n+1)*(n+1-1) := by
    rw [card_zero,num,len,show n+1-1=n by omega]
    calc
      _ = (n+1)*(2*(n/2-1-j)+2+2*j+1) := by ring
      _ = _ := by rw [show 2*(n/2-1-j)+2+2*j+1=n by omega]
  have valid := prevValid h odd
  change group n (prev n) = C+T at eq
  rw [eq] at valid
  have vc := (valid.sub (Multiset.le_add_right ..)).sub (Multiset.le_add_right ..)
  have bound := w.host (a::l) z.1 _ valid
  rw [Board.spread_add,Board.spread_add,List.map_cons] at bound
  refine w.fromLadder a L C 0 (H+w.spread T) cl (by simp [L,z.2]) c
    ⟨w.flexZero,by simp,appendHams hp p⟩ vc
    (fun _ hh => corner' e (corner (by omega))) ?_ size
  rw [zero_add,ladder,show L=q::l.map w.p from rfl,bars' e]
  apply le_trans _ bound
  change bars (w.p a::l.map w.p) + strip L + w.spread C + (H+w.spread T) ≤ _
  have le : strip L + H ≤ w.spread (special n) := sub
  rw [show ∀ i k x y z : World (n+1), i+k+x+(y+z) = i+(x+z+(k+y)) by intros;ac_rfl]
  exact add_le_add_right (add_le_add_right le _) _

theorem highP (h : 5≤n) (odd : n%2=1) (j : ℕ) (hj : j≤n/2-2) :
    PForm (n+1) (3+2*j) := by
  let w := board n
  let a := top n
  let l := line n (n/2-1)
  let ls := (List.range' 1 (n/2-2)).map (line n)
  have z : Tour (n+1) a l := tour (by unfold Usable;omega)
  have ok : ∀ u ∈ ls, Tour (n+1) a u :=
    fun u hu => prevTours h u (List.mem_cons.mpr (.inr hu))
  have len : ls.length=n/2-2 := by simp [ls]
  let C := tours a (ls.drop j)
  let T := tours a (ls.take j)
  have eq : group n (prev n)=route a l a+(C+T) := by
    change route a l a + tours a ls=_
    rw [add_comm C T]
    have split : tours a ls=T+C := by
      calc
        _ = tours a (ls.take j ++ ls.drop j) := by rw [List.take_append_drop]
        _ = _ := by simp [tours,T,C]
    rw [split]
  have sizeC : C.card=(n+1)*(n/2-2-j) := by
    unfold C
    rw [countTours (r:=n+1) _ _ (fun u hu => ok u (List.mem_of_mem_drop hu)),List.length_drop,len]
  have p : Packs (w.spread T) (hams (n+1) (2*j)) := by
    have t := w.liftTours a (ls.take j) (fun u hu => ok u (List.mem_of_mem_take hu)) (by omega)
    rwa [List.length_take,len,min_eq_left hj] at t
  have size : 2*((0 : Edges (Point n)).card+C.card+(n+1))+(n+1)*(3+2*j) = (n+1)*(n+1-1) := by
    rw [card_zero,sizeC,show n+1-1=n by omega]
    calc
      _ = (n+1)*(2*(n/2-2-j)+5+2*j) := by ring
      _ = _ := by rw [show 2*(n/2-2-j)+5+2*j=n by omega]
  have valid := prevValid h odd
  rw [eq,←add_assoc] at valid
  have vc := (valid.sub (Multiset.le_add_right ..)).sub (Multiset.le_add_right ..)
  have bound := w.host (a::l) z.1 _ valid
  rw [Board.spread_add,Board.spread_add] at bound
  refine w.fromPath a l C 0 (w.spread (special n)+w.spread T) z.1 z.2 (chainTours ..)
    ⟨w.flexZero,by simp,appendHams (triad h odd).1 p⟩ vc ?_ size
  rw [zero_add,add_assoc,add_comm (w.spread (special n)),←add_assoc (w.spread _)]
  exact bound

end Lift.Wheel
end

section
/- Parity dispatch and the full certificate theorem. -/
namespace Lift.Wheel
theorem offers (r : ℕ) (hr : 5≤r) : Offers r := by
  by_cases odd : r%2=1
  · exact oddOffers r hr odd
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
  have h : 5≤n := by omega
  have e : n%2=1 := by omega
  intro k hk
  rw [Nat.mul_mod,show (n+1)%2=0 by omega,zero_mul]
  by_cases lo : k≤1
  · interval_cases k
    · exact .inl ⟨(low h e).1,by omega⟩
    exact .inr ⟨(low h e).2,by omega⟩
  by_cases par : k%2=0
  · have l := highL h e ((k-2)/2) (by omega)
    rw [show 2+2*((k-2)/2)=k by omega] at l
    exact .inr ⟨l,by omega⟩
  have p := highP h e ((k-3)/2) (by omega)
  rw [show 3+2*((k-3)/2)=k by omega] at p
  exact .inl ⟨p,by omega⟩

theorem allLengths (n : ℕ) (he : Even n) (hn : 10 ≤ n) (m : Multiset ℕ)
    (bounds : ∀ x ∈ m, 3 ≤ x ∧ x ≤ n) (ev : ∀ x ∈ m, Even x)
    (sum : m.sum = n.choose 2 - n/2) : PairCycles.Realizes n m :=
  h4_of_core (fun r hr => core hr (offers r hr)) n he hn m bounds ev sum
end Lift.Wheel
end

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1.H4 := by
  exact Lift.Wheel.allLengths
