import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @vincentkoc

/-!
# Short covers for two odd cycles on at most eighteen vertices

For lengths (7,9), (7,11), and (9,9), three matching edges often give three
circuits, completed by one parity-correcting even edge set. This uses the
two-cycle construction of Hägglund and Markström (2013, Theorem 4.1), as
adapted for the preceding OMA profiles in PR 256087. On a nine-cycle it also
suffices to use the crossing positions 0, 1 and 4 after rotation.

The exceptional crossing pattern consists of the five positions 0, 2, 4, 6, 8.
When it occurs on both cycles, triangle-freeness determines all four internal
chords. For the 120 possible bijections between crossing positions, two
explicit even sets cover all 27 edges with total size 36. Every finite witness
is checked by the kernel on the actual edge sets.

The original two-cycle reduction and its proposed split into these three pairs
are due to @sovrana (Open Math Agents PRs 251193 and 254920). The indexing
also uses the cycle lemmas of OMA PR 254130. For computational prior work on
small snarks see Brinkmann, Goedgebeur, Hägglund and Markström (2013),
"Generation and properties of snarks", Corollary 7.3.
-/

section
/-! Completing a partial cover of a cubic graph with the unused edges. -/
open Finset SimpleGraph
namespace NineCycleCover

def incidence {V : Type*} [DecidableEq V] (S : Finset (Sym2 V)) (v : V) : ℕ :=
  (S.filter (v ∈ ·)).card

def Cover {V : Type*} [DecidableEq V] (E : Finset (Sym2 V)) : Prop :=
  ∃ rows : List (Finset (Sym2 V)),
    (∀ S∈rows,S⊆E ∧ ∀ v,Even (incidence S v)) ∧
    (∀ e∈E,∃ S∈rows,e∈S) ∧ 5*(rows.map Finset.card).sum≤7*E.card

structure PartialCover {V : Type*} [DecidableEq V] (B T : Finset (Sym2 V))
    (rows : List (Finset (Sym2 V))) (q : ℕ) : Prop where
  rows_ok : ∀ S∈rows,S⊆B ∧ ∀v,Even (incidence S v)
  covered : ∀ e∈B,∃ S∈rows,e∈S
  thin : T⊆B
  parity : ∀ v,Even (incidence T v + (3-incidence B v))
  budget : 5*((rows.map Finset.card).sum+(T.card+(q-B.card)))≤7*q

theorem fill {V : Type*} [DecidableEq V] {E B T : Finset (Sym2 V)}
    {rows : List (Finset (Sym2 V))} (h : PartialCover B T rows E.card)
    (sub : B⊆E) (cubic : ∀ v,incidence E v=3) : Cover E := by
  classical
  have dj : Disjoint T (E \ B) := Finset.disjoint_left.mpr (fun _ ht he => (mem_sdiff.mp he).2 (h.thin ht))
  let S := T ∪ (E \ B)
  have card : S.card=T.card+(E.card-B.card) := by
    rw [show S=T∪(E\B) by rfl,card_union_of_disjoint dj,card_sdiff_of_subset sub]
  have valid : S⊆E ∧ ∀v,Even (incidence S v) := by
    refine ⟨Finset.union_subset (h.thin.trans sub) sdiff_subset,?_⟩
    intro v
    have df : Disjoint (T.filter (v ∈ ·)) ((E\B).filter (v ∈ ·)) := dj.mono (filter_subset ..) (filter_subset ..)
    have fb : B.filter (v ∈ ·) ⊆ E.filter (v ∈ ·) := by
      intro x hx; exact mem_filter.mpr ⟨sub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
    have cut : (E\B).filter (v ∈ ·) = E.filter (v ∈ ·) \ B.filter (v ∈ ·) := by
      ext e; simp only [mem_filter,mem_sdiff]; tauto
    rw [incidence,show S=T∪(E\B) by rfl,filter_union,card_union_of_disjoint df,cut,
      card_sdiff_of_subset fb]
    have hp := h.parity v
    rw [← cubic v] at hp
    exact hp
  refine ⟨S::rows,?_,?_,?_⟩
  · intro D hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact valid
    · exact ⟨(h.rows_ok D hd).1.trans sub,(h.rows_ok D hd).2⟩
  · intro e he
    by_cases hb : e∈B
    · obtain ⟨D,hd,he⟩ := h.covered e hb
      exact ⟨D,List.mem_cons_of_mem _ hd,he⟩
    · exact ⟨S,List.mem_cons_self ..,mem_union_right _ (mem_sdiff.mpr ⟨he,hb⟩)⟩
  · simp only [List.map_cons,List.sum_cons,card]
    have hb := h.budget
    omega

end NineCycleCover
end

section
/-! A matching pairs all vertices on the same side that are not cut endpoints. -/
open Finset
namespace NineCycleCover

theorem even_closed {V : Type*} [DecidableEq V] (f : V → V) (inv : Function.Involutive f)
    (fixed : ∀x,f x≠x) (s : Finset V) (closed : ∀ x∈s,f x∈s) : Even s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx⟩ := hs
      have hfx : f x∈s.erase x := mem_erase.mpr ⟨fixed x,closed x hx⟩
      let t := (s.erase x).erase (f x)
      have ht : t⊂s := (erase_subset ..).trans_ssubset (erase_ssubset hx)
      have hcard : t.card+2=s.card := by
        have h := Finset.card_erase_add_one hfx
        have j := Finset.card_erase_add_one hx
        dsimp [t]; omega
      have hclosed : ∀ y∈t,f y∈t := by
        intro y hy
        simp only [t,mem_erase] at hy ⊢
        exact ⟨fun h => hy.2.1 (inv.injective h),fun h => hy.1 ((inv y).symm.trans (congrArg f h)),
          closed y hy.2.2⟩
      obtain ⟨k,hk⟩ := ih t ht hclosed
      exact ⟨k+1,by omega⟩
    · simpa [Finset.not_nonempty_iff_eq_empty.mp hs]

theorem run_of_five : ∀ X : Finset (Fin 7), 5≤X.card → ∃ i:Fin 7,i∈X ∧ i+1∈X ∧ i+2∈X := by
  decide +kernel

end NineCycleCover
end

section
/-! Three cross edges, their six cycle arcs, and the row completed by the unused matching. -/

open Finset
namespace NineCycleCover

abbrev Vertex (a b : ℕ) := Fin a ⊕ Fin b

def marks (a b : ℕ) := ((List.finRange a).map Sum.inl : List (Vertex a b)) ++
    (List.finRange b).map Sum.inr

theorem mem_marks (v : Vertex a b) : v∈marks a b := by cases v <;> simp [marks]

def next {a b : ℕ} [NeZero a] [NeZero b] : Vertex a b → Vertex a b :=
  Sum.map (·+1) (·+1)

def baseList (a b : ℕ) [NeZero a] [NeZero b] (t : Fin a) (j k : Fin b) : List (Sym2 (Vertex a b)) :=
  ((marks a b).map fun v => s(v,next v)) ++
    [s(.inl 0,.inr 0),s(.inl 1,.inr j),s(.inl t,.inr k)]

def select {U : Type*} [DecidableEq U] (es : List U) (mask : ℕ) : Finset U :=
  ((es.zipIdx.filter fun p => mask.testBit p.2).map Prod.fst).toFinset

def row {U : Type*} [DecidableEq U] (es : List U) (w s : ℕ) :=
  select es ((w >>> (22*s)) % (2^22))

def checkArc (a b : ℕ) [NeZero a] [NeZero b] (t : Fin a) (j k : Fin b) (w : ℕ) : Bool :=
  let es := baseList a b t j k
  let B := es.toFinset
  let rs := ([0,1,2] : List ℕ).map (row es w)
  let T := row es w 3
  let q := 3*(a+b)/2
  (rs.all fun S => decide (S⊆B) && ((marks a b).all fun v => decide (Even (incidence S v)))) &&
    (es.all fun e => rs.any fun S => decide (e∈S)) && decide (T⊆B) &&
    ((marks a b).all fun v => decide (Even (incidence T v+(3-incidence B v)))) &&
    decide (5*((rs.map Finset.card).sum + (T.card + (q-B.card)))≤7*q)

def HasArc (a b : ℕ) [NeZero a] [NeZero b] (t : Fin a) (j k : Fin b) : Prop :=
  ∃ T rs,PartialCover (baseList a b t j k).toFinset T rs (3*(a+b)/2)

theorem has_of_check {a b : ℕ} [NeZero a] [NeZero b] {t : Fin a} {j k : Fin b}
    {w : ℕ} (h : checkArc a b t j k w=true) : HasArc a b t j k := by
  simp only [checkArc,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨valid,cover⟩,thin⟩,parity⟩,budget⟩ := h
  refine ⟨_,_,⟨?_,?_,thin,?_,budget⟩⟩
  · intro S hS
    exact ⟨(valid S hS).1,fun v => (valid S hS).2 v (mem_marks v)⟩
  · intro e he
    exact cover e (List.mem_toFinset.mp he)
  · intro v
    exact parity v (mem_marks v)

end NineCycleCover
end

section
/-! Transport the three-spoke certificate to any cubic simple graph containing its labelled edges. -/
open Finset SimpleGraph
namespace NineCycleCover

theorem incidence_map {U V : Type*} [DecidableEq U] [DecidableEq V] (e : U≃V)
    (S : Finset (Sym2 U)) (v : U) : incidence (S.map e.toEmbedding.sym2Map) (e v)=incidence S v := by
  have hm (z : Sym2 U) : e v ∈ e.toEmbedding.sym2Map z ↔ v∈z := by
    change e v ∈ Sym2.map e z ↔ v∈z
    simp [Sym2.mem_map]
  simp [incidence,Finset.filter_map,hm]

theorem fill_equiv {U V : Type*} [DecidableEq U] [DecidableEq V] (e : U≃V)
    (E : Finset (Sym2 V)) {B T : Finset (Sym2 U)} {rs : List (Finset (Sym2 U))}
    (h : PartialCover B T rs E.card) (sub : B.map e.toEmbedding.sym2Map⊆E)
    (cubic : ∀ v,incidence E v=3) : Cover E := by
  classical
  let lift := fun S : Finset (Sym2 U) => S.map e.toEmbedding.sym2Map
  apply fill (B:=lift B) (T:=lift T) (rows:=rs.map lift) _ sub cubic
  constructor
  · intro S hS
    obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hS
    refine ⟨map_subset_map.mpr (h.rows_ok D hD).1,?_⟩
    intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    exact (incidence_map e D w).symm ▸ (h.rows_ok D hD).2 w
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := mem_map.mp hf
    obtain ⟨D,hD,gd⟩ := h.covered g hg
    exact ⟨lift D,List.mem_map.mpr ⟨D,hD,rfl⟩,mem_map.mpr ⟨g,gd,rfl⟩⟩
  · exact map_subset_map.mpr h.thin
  · intro v
    obtain ⟨w,rfl⟩ := e.surjective v
    simpa only [lift,incidence_map] using h.parity w
  · simpa [lift,List.map_map,Function.comp_def] using h.budget

theorem from_layout {a b : ℕ} [NeZero a] [NeZero b] {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Vertex a b ≃ V) (t : Fin a) (j k : Fin b)
    (ok : HasArc a b t j k) (deg : ∀ v,G.degree v=3) (cycle : ∀i,G.Adj (e i) (e (next i)))
    (s0 : G.Adj (e (.inl 0)) (e (.inr 0))) (s1 : G.Adj (e (.inl 1)) (e (.inr j)))
    (s2 : G.Adj (e (.inl t)) (e (.inr k))) : Cover G.edgeFinset := by
  classical
  have count : Fintype.card V=a+b := by simpa [Vertex] using (Fintype.card_congr e).symm
  have handshake := G.sum_degrees_eq_twice_card_edges
  simp [count,deg] at handshake
  have budget : 3*(a+b)/2=G.edgeFinset.card := by omega
  obtain ⟨T,rs,h⟩ := ok
  rw [budget] at h
  apply fill_equiv e _ h
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    rcases List.mem_append.mp (List.mem_toFinset.mp hu) with h|h
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact mem_edgeFinset.mpr (cycle v)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl
      · exact mem_edgeFinset.mpr s0
      · exact mem_edgeFinset.mpr s1
      · exact mem_edgeFinset.mpr s2
  · intro v
    rw [incidence,←G.incidenceFinset_eq_filter v,G.card_incidenceFinset_eq_degree,deg]

end NineCycleCover
end

section
/-! Rotate both cycles to place three consecutive crossing endpoints at their standard indices. -/
open SimpleGraph
namespace NineCycleCover

def Cross {a b : ℕ} (e : Vertex a b ≃ V) (mate : V → V) (i : Fin a) :=
  ∃ j : Fin b,mate (e (.inl i)) = e (.inr j)

theorem three_spokes {a b : ℕ} [NeZero a] [NeZero b] {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Vertex a b ≃ V) (mate : V→V)
    (t : Fin a) (hcase : ∀ j k : Fin b,j≠0 → k≠0 → k≠j → HasArc a b t j k)
    (inv : Function.Involutive mate) (matchEdge : ∀v,G.Adj v (mate v))
    (cycle : ∀ v,G.Adj (e v) (e (next v))) (deg : ∀v,G.degree v=3) (i : Fin a)
    (ne : i+1≠i ∧ i+t≠i ∧ i+t≠i+1) (cross : Cross e mate i ∧ Cross e mate (i+1) ∧ Cross e mate (i+t)) :
    Cover G.edgeFinset := by
  obtain ⟨⟨j₀,h₀⟩,⟨j₁,h₁⟩,⟨j₂,h₂⟩⟩ := cross
  have diff {x y : Fin a} {s t : Fin b} (nx : x≠y)
      (xs : mate (e (.inl x))=e (.inr s)) (yt : mate (e (.inl y))=e (.inr t)) : s≠t := by
    intro eq; subst t
    exact nx (Sum.inl.inj (e.injective (inv.injective (xs.trans yt.symm))))
  have n₁ := diff ne.1 h₁ h₀
  have n₂ := diff ne.2.1 h₂ h₀
  have n₃ := diff ne.2.2 h₂ h₁
  let rot := (Equiv.addLeft i).sumCongr (Equiv.addLeft j₀)
  let e' := rot.trans e
  have ce (v) : G.Adj (e' v) (e' (next v)) := by
    cases v with
    | inl x => simpa [e',rot,next,add_assoc] using cycle (.inl (i+x))
    | inr x => simpa [e',rot,next,add_assoc] using cycle (.inr (j₀+x))
  apply from_layout G e' t (j₁-j₀) (j₂-j₀)
    (hcase _ _ (sub_ne_zero.mpr n₁) (sub_ne_zero.mpr n₂) (fun eq => n₃ (sub_left_inj.mp eq))) deg ce
  · have h := matchEdge (e (.inl i)); rw [h₀] at h
    simpa [e',rot] using h
  · have h := matchEdge (e (.inl (i+1))); rw [h₁] at h
    simpa [e',rot,add_comm j₀ (j₁-j₀)] using h
  · have h := matchEdge (e (.inl (i+t))); rw [h₂] at h
    simpa [e',rot,add_comm j₀ (j₂-j₀)] using h

end NineCycleCover
end

section
/-! The cyclic cut on one seven-cycle forces a run of three crossing edges. -/
open Finset SimpleGraph
namespace NineCycleCover

def leftSide {a b : ℕ} (e : Vertex a b ≃ V) : Set V := Set.range (fun i : Fin a => e (.inl i))

def cutSet {V : Type*} (G : SimpleGraph V) (L : Set V) : Set (Sym2 V) :=
  {z | ∃ x y,z=s(x,y) ∧ x∈L ∧ y∉L ∧ G.Adj x y}

theorem cross_of_outside {a b : ℕ} {e : Vertex a b ≃ V} {mate : V→V} {i : Fin a}
    (out : mate (e (.inl i))∉leftSide e) : Cross e mate i := by
  obtain ⟨u|j,h⟩ := e.surjective (mate (e (.inl i)))
  · exact (out ⟨u,h⟩).elim
  · exact ⟨j,h.symm⟩

theorem even_inside {a b : ℕ} {V : Type} [DecidableEq V] (e : Vertex a b≃V)
    (mate : V→V) (inv : Function.Involutive mate) (fixed : ∀v,mate v≠v)
    (X : Finset (Fin a)) (hx : ∀ i,i∈X ↔ Cross e mate i) : Even (a-X.card) := by
  classical
  let Y := (univ : Finset (Fin a)) \ X
  let f : Fin a → V := fun i => e (.inl i)
  have fi : Function.Injective f := fun i j h => Sum.inl.inj (e.injective h)
  have hc : ∀v∈Y.image f,mate v∈Y.image f := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨j|j,h⟩ := e.surjective (mate (f i))
    · have hrev : mate (f j)=f i := (congrArg mate h).trans (inv _)
      have n : j∉X := by
        intro hj
        obtain ⟨k,hk⟩ := (hx j).mp hj
        have clash := e.injective (hrev.symm.trans hk)
        cases clash
      exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,n⟩,h⟩
    · exact ((mem_sdiff.mp hi).2 ((hx i).mpr ⟨j,h.symm⟩)).elim
  have h := even_closed mate inv fixed _ hc
  simpa [Y,Finset.card_image_of_injective _ fi,Finset.card_sdiff_of_subset (subset_univ X)] using h

theorem third_neighbor {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x a b c y : V} (dg : G.degree x=3)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (ha : G.Adj x a) (hb : G.Adj x b) (hc : G.Adj x c)
    (hy : G.Adj x y) (ya : y≠a) (yb : y≠b) : y=c := by
  have sub : ({a,b,c}:Finset V)⊆G.neighborFinset x := by
    intro z hz; simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> simpa using ‹G.Adj x _›
  have eq := eq_of_subset_of_card_le sub (by simp [ab,ac,bc,dg])
  have m : y∈({a,b,c}:Finset V) := eq.symm ▸ ((G.mem_neighborFinset x y).mpr hy)
  simpa [ya,yb] using m


open Classical in
theorem crossing_lower {m n : ℕ} [NeZero m] [NeZero n] {V : Type} [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel G.Adj]
    (e : Vertex m n ≃ V) (mate : V→V) (inv : Function.Involutive mate) (fixed : ∀v,mate v≠v)
    (outside : ∀v,¬F.Adj v (mate v)) (incl : F≤G) (matchEdge : ∀v,G.Adj v (mate v))
    (leftStep : ∀ i : Fin m,F.Adj (e (.inl i)) (e (.inl (i+1)))) (deg : ∀v,G.degree v=3)
    (nums : ∀i : Fin m,i+1≠i-1) (odd : Odd m) (cut : 4≤(cutSet G (leftSide e)).ncard) :
    5 ≤ (univ.filter (Cross e mate)).card := by
  classical
  let X := univ.filter (Cross e mate)
  have hx (i : Fin m) : i∈X ↔ Cross e mate i := by simp [X]
  let edge := fun i : Fin m => s(e (.inl i),mate (e (.inl i)))
  have sub : cutSet G (leftSide e) ⊆ (↑(X.image edge) : Set (Sym2 V)) := by
    rintro z ⟨x,y,rfl,⟨i,rfl⟩,yn,hy⟩
    have hp : F.Adj (e (.inl i)) (e (.inl (i-1))) := by simpa using (leftStep (i-1)).symm
    have np : e (.inl (i+1))≠e (.inl (i-1)) := fun h => nums i (Sum.inl.inj (e.injective h))
    have h := third_neighbor G (deg _) np
      (fun h => outside _ (h ▸ leftStep i)) (fun h => outside _ (h ▸ hp))
      (incl (leftStep i)) (incl hp) (matchEdge _) hy
      (fun h => yn ⟨i+1,h.symm⟩) (fun h => yn ⟨i-1,h.symm⟩)
    subst y
    exact mem_image.mpr ⟨i,(hx i).mpr (cross_of_outside yn),rfl⟩
  have lower : 4≤X.card := calc
    4≤(cutSet G (leftSide e)).ncard := cut
    _≤(↑(X.image edge) : Set (Sym2 V)).ncard := Set.ncard_le_ncard sub
    _=(X.image edge).card := Set.ncard_coe_finset _
    _≤X.card := card_image_le
  obtain ⟨d,hd⟩ := even_inside e mate inv fixed X hx
  obtain ⟨k,hk⟩ := odd
  have upper : X.card ≤ m := (Finset.card_le_univ X).trans_eq (Fintype.card_fin m)
  change 5≤X.card
  omega
end NineCycleCover
end

section
/-! Index both components of the 2-factor. Based on the cycle-index proof in OMA PR 254130. -/
open SimpleGraph
namespace NineCycleCover

variable {V : Type*} {F : SimpleGraph V} {a b : V} {n : ℕ}

def cycleIndex (p : F.Walk a a) (hp : p.IsCycle) (hlen : p.length = n) : Fin n ↪ V where
  toFun i := p.getVert i.val
  inj' := by
    intro i j h
    apply Fin.ext
    exact hp.getVert_injOn' (by change i.val ≤ p.length - 1; omega)
      (by change j.val ≤ p.length - 1; omega) h

theorem range_cycleIndex (p : F.Walk a a) (hp : p.IsCycle) (hlen : p.length = n) :
    Set.range (cycleIndex p hp hlen) = p.toSubgraph.verts := by
  ext x
  rw [p.mem_verts_toSubgraph]
  constructor
  · rintro ⟨i, rfl⟩
    exact p.getVert_mem_support i.val
  · intro hx
    obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    by_cases he : i = p.length
    · have h0 : 0 < n := by have := hp.three_le_length; omega
      refine ⟨⟨0, h0⟩, ?_⟩
      change p.getVert 0 = x
      simpa [he] using hi
    · exact ⟨⟨i, by omega⟩, hi⟩

theorem cycleIndex_step [NeZero n] (p : F.Walk a a) (hp : p.IsCycle)
    (hlen : p.length = n) (i : Fin n) :
    F.Adj (cycleIndex p hp hlen i) (cycleIndex p hp hlen (i+1)) := by
  have hn : 1 < n := by have := hp.three_le_length; omega
  have hv : ((1 : Fin n) : ℕ) = 1 := Nat.mod_eq_of_lt hn
  have hs := p.adj_getVert_succ (i := i.val) (by omega)
  change F.Adj (p.getVert i.val) (p.getVert (i+1 : Fin n).val)
  rw [Fin.val_add, hv]
  by_cases hb : i.val + 1 < n
  · rwa [Nat.mod_eq_of_lt hb]
  · have he : i.val + 1 = p.length := by omega
    rw [he, p.getVert_length] at hs
    simpa [he, ← hlen] using hs

theorem twoCycleEquiv {m : ℕ} (p : F.Walk a a) (q : F.Walk b b) (hp : p.IsCycle) (hq : q.IsCycle)
    (lp : p.length = m) (lq : q.length = n)
    (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (hc : ∀ v, v ∈ p.toSubgraph.verts ∨ v ∈ q.toSubgraph.verts) :
    ∃ e : (Fin m ⊕ Fin n) ≃ V,
      (∀ i, e (.inl i) = cycleIndex p hp lp i) ∧
      (∀ i, e (.inr i) = cycleIndex q hq lq i) := by
  let f := Sum.elim (cycleIndex p hp lp) (cycleIndex q hq lq)
  rw [← range_cycleIndex p hp lp, ← range_cycleIndex q hq lq] at hd hc
  have hi : Function.Injective f := by
    intro i j h
    cases i <;> cases j
    · exact congrArg Sum.inl ((cycleIndex p hp lp).injective h)
    · exact False.elim (Set.disjoint_left.mp hd ⟨_, rfl⟩ ⟨_, h.symm⟩)
    · exact False.elim (Set.disjoint_left.mp hd ⟨_, h.symm⟩ ⟨_, rfl⟩)
    · exact congrArg Sum.inr ((cycleIndex q hq lq).injective h)
  have hs : Function.Surjective f := by
    intro x
    rcases hc x with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i, rfl⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun _ => rfl, fun _ => rfl⟩

def ringAdjacent {m : ℕ} [NeZero m] (i j : Fin m) : Prop := j = i+1 ∨ i = j+1

theorem five_diameter : ∀ i j : Fin 5, i = j ∨ ringAdjacent i j ∨
    ∃ k : Fin 5, ringAdjacent i k ∧ ringAdjacent j k := by
  unfold ringAdjacent
  decide

theorem adjacent_of_ringAdjacent {m : ℕ} [NeZero m] (f : Fin m → V)
    (step : ∀ i, F.Adj (f i) (f (i+1))) {i j : Fin m} (h : ringAdjacent i j) :
    F.Adj (f i) (f j) := by
  rcases h with rfl | rfl
  · exact step _
  · exact (step _).symm

theorem five_cycle_mates_outside {G : SimpleGraph V} (mate : V → V) (f : Fin 5 → V)
    (step : ∀ i, F.Adj (f i) (f (i+1))) (hFG : F ≤ G)
    (noLoop : ∀ v, mate v ≠ v) (outside : ∀ v, ¬ F.Adj v (mate v))
    (matching : ∀ v, G.Adj v (mate v)) (ht : G.CliqueFree 3) :
    ∀ i j, mate (f i) ≠ f j := by
  classical
  intro i j he
  obtain rfl | hj | ⟨k, hk, hk'⟩ := five_diameter i j
  · exact noLoop _ he
  · exact outside _ (he ▸ adjacent_of_ringAdjacent f step hj)
  · have h := matching (f i)
    rw [he] at h
    exact ht _ (is3Clique_triple_iff.mpr ⟨h, hFG (adjacent_of_ringAdjacent f step hk),
      hFG (adjacent_of_ringAdjacent f step hk')⟩)

end NineCycleCover
end

section
namespace NineCycleCover
def witness7_9_2 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 1589673539365453600850049, 1627452480235607869816961, 1551894634524087760912513, 1703010398004704836780161, 1400779015158624401162369, 2005242069081092704632961, 796316537696770962161793,
  0, 1589673539365181407362561, 0, 3185833415078991162966401, 1570784095951966714397057, 3110275605396259483091329, 1419668476586503354646913, 2808044366665332763591041, 815205999124649915646337,
  0, 1627452480235337823812609, 3185833415078722190703617, 0, 1533005155081810297947009, 1684120918562427373814657, 1381889535716346938196865, 1986352589638815241667457, 777427058254493499196289,
  0, 1551894634523822009874433, 1570784095951702037100545, 1533005155081547768133633, 0, 3072496646511704557160321, 1457447381427862752135041, 2770265407780777837660033, 852984903966009313134465,
  0, 1703010398004447675674625, 3110275605396003395727361, 1684120918562173433933825, 3072496646511454912245761, 0, 1306331617947237086334849, 1910794671869705389805441, 701869140485383647334273,
  0, 1400779015158384419921921, 1419668476586264447148033, 1381889535716110178181121, 1457447381427630287085569, 1306331617947013211217921, 0, 2619149572242558133936001, 1004100523331446903086977,
  0, 2005242069080887083122689, 2808044366665128215822337, 1986352589638612841381889, 2770265407780579732340737, 1910794671869515874418689, 2619149572242385798414337, 0, 399637469408944239886209,
  0, 796316537696634060111873, 815205999124514087337985, 777427058254359818371073, 852984903965879927275521, 701869140485262851407873, 1004100523331343287025665, 399637469408874983555073, 0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_9_2_0 : ∀ k : Fin 9, (0:Fin 9)≠0 → k≠0 → k≠0 → checkArc 7 9 2 0 k (witness7_9_2[0+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_9_2_1 : ∀ k : Fin 9, (0:Fin 9)≠1 → k≠0 → k≠1 → checkArc 7 9 2 1 k (witness7_9_2[9+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_9_2_2 : ∀ k : Fin 9, (0:Fin 9)≠2 → k≠0 → k≠2 → checkArc 7 9 2 2 k (witness7_9_2[18+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_9_2_3 : ∀ k : Fin 9, (0:Fin 9)≠3 → k≠0 → k≠3 → checkArc 7 9 2 3 k (witness7_9_2[27+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_9_2_4 : ∀ k : Fin 9, (0:Fin 9)≠4 → k≠0 → k≠4 → checkArc 7 9 2 4 k (witness7_9_2[36+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_9_2_5 : ∀ k : Fin 9, (0:Fin 9)≠5 → k≠0 → k≠5 → checkArc 7 9 2 5 k (witness7_9_2[45+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_9_2_6 : ∀ k : Fin 9, (0:Fin 9)≠6 → k≠0 → k≠6 → checkArc 7 9 2 6 k (witness7_9_2[54+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_9_2_7 : ∀ k : Fin 9, (0:Fin 9)≠7 → k≠0 → k≠7 → checkArc 7 9 2 7 k (witness7_9_2[63+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_9_2_8 : ∀ k : Fin 9, (0:Fin 9)≠8 → k≠0 → k≠8 → checkArc 7 9 2 8 k (witness7_9_2[72+k.val]!)=true := by decide +kernel
theorem has7_9_2 (j k : Fin 9) (hj : j≠0) (hk : k≠0) (hjk : k≠j) : HasArc 7 9 2 j k := by
  apply has_of_check (w:=witness7_9_2[j.val*9+k.val]!)
  fin_cases j
  · exact check7_9_2_0 k (Ne.symm hj) hk hjk
  · exact check7_9_2_1 k (Ne.symm hj) hk hjk
  · exact check7_9_2_2 k (Ne.symm hj) hk hjk
  · exact check7_9_2_3 k (Ne.symm hj) hk hjk
  · exact check7_9_2_4 k (Ne.symm hj) hk hjk
  · exact check7_9_2_5 k (Ne.symm hj) hk hjk
  · exact check7_9_2_6 k (Ne.symm hj) hk hjk
  · exact check7_9_2_7 k (Ne.symm hj) hk hjk
  · exact check7_9_2_8 k (Ne.symm hj) hk hjk
def witness7_11_2 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 6425397570416001025835137, 6463176511286155294802049, 6387618665574635185897601, 6538734429055252261765249, 6236503046209171826147457, 6840966100131640129618049, 5632040568747318387146881, 8049892784437191601029249, 3214190658899904631144577,
  0, 6425397570414904198823425, 0, 12857260724588055286776193, 6406508127002514139382145, 12781702914905323606901121, 6255392507637050779632001, 12479471676174396887400833, 5650930030175197340631425, 11270546721250690009399681, 3233080120327783584629121,
  0, 6463176511285060615273473, 12857260724586961680989185, 0, 6368729186132357722932097, 6519844949612974798799745, 6217613566766894363181953, 6822076620689362666652545, 5613151089305040924181377, 8031003304994914138063745, 3195301179457627168179073,
  0, 6387618665573544801335297, 6406508127001424828561409, 6368729186131270559594497, 0, 12743923956020768680970113, 6293171412478410177120129, 12441692717289841961469825, 5688708935016556738119553, 11232767762366135083468673, 3270859025169142982117249,
  0, 6538734429054170467135489, 12781702914904242886012929, 6519844949611896225394689, 12743923956019694402531329, 0, 6142055648997784511319937, 6746518702920252814790529, 5537593171535931072319361, 7955445387225804286201729, 3119743261688517316317057,
  0, 6236503046208107211382785, 6255392507635987238608897, 6217613566765832969641985, 6293171412477353078546433, 6142055648996736002678785, 0, 12290576881751622257745793, 5839824554381994328072065, 11081651926827915379744641, 3421974644534580572069761,
  0, 6840966100130609874583553, 12479471676173367706107905, 6822076620688335632842753, 12441692717288819222626305, 6746518702919238665879553, 12290576881750625288699905, 0, 5235361500459491664871297, 7653213716149364878753665, 2817511590612077908868993,
  0, 5632040568746356851572737, 5650930030174236878798849, 5613151089304082609831937, 5688708935015602718736385, 5537593171534985642868737, 5839824554381066078486529, 5235361500458597775015937, 0, 10477188584675036564848513, 4026437121996330931879809,
  0, 8049892784436367504375809, 11270546721249866986487809, 8031003304994093262635009, 11232767762365318503006209, 7955445387224996295671809, 11081651926827124569079809, 7653213716148608427819009, 10477188584674348833374209, 0, 1608584906306320279076737,
  0, 3214190658899355412332545, 3233080120327235439558657, 3195301179457081170591745, 3270859025168601279496193, 3119743261687984203628545, 3421974644534064639246337, 2817511590611596335775745, 4026437121995918078246913, 1608584906306044864364545, 0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_11_2_0 : ∀ k : Fin 11, (0:Fin 11)≠0 → k≠0 → k≠0 → checkArc 7 11 2 0 k (witness7_11_2[0+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_11_2_1 : ∀ k : Fin 11, (0:Fin 11)≠1 → k≠0 → k≠1 → checkArc 7 11 2 1 k (witness7_11_2[11+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_11_2_2 : ∀ k : Fin 11, (0:Fin 11)≠2 → k≠0 → k≠2 → checkArc 7 11 2 2 k (witness7_11_2[22+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_11_2_3 : ∀ k : Fin 11, (0:Fin 11)≠3 → k≠0 → k≠3 → checkArc 7 11 2 3 k (witness7_11_2[33+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_11_2_4 : ∀ k : Fin 11, (0:Fin 11)≠4 → k≠0 → k≠4 → checkArc 7 11 2 4 k (witness7_11_2[44+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_11_2_5 : ∀ k : Fin 11, (0:Fin 11)≠5 → k≠0 → k≠5 → checkArc 7 11 2 5 k (witness7_11_2[55+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_11_2_6 : ∀ k : Fin 11, (0:Fin 11)≠6 → k≠0 → k≠6 → checkArc 7 11 2 6 k (witness7_11_2[66+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_11_2_7 : ∀ k : Fin 11, (0:Fin 11)≠7 → k≠0 → k≠7 → checkArc 7 11 2 7 k (witness7_11_2[77+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_11_2_8 : ∀ k : Fin 11, (0:Fin 11)≠8 → k≠0 → k≠8 → checkArc 7 11 2 8 k (witness7_11_2[88+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_11_2_9 : ∀ k : Fin 11, (0:Fin 11)≠9 → k≠0 → k≠9 → checkArc 7 11 2 9 k (witness7_11_2[99+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check7_11_2_10 : ∀ k : Fin 11, (0:Fin 11)≠10 → k≠0 → k≠10 → checkArc 7 11 2 10 k (witness7_11_2[110+k.val]!)=true := by decide +kernel
theorem has7_11_2 (j k : Fin 11) (hj : j≠0) (hk : k≠0) (hjk : k≠j) : HasArc 7 11 2 j k := by
  apply has_of_check (w:=witness7_11_2[j.val*11+k.val]!)
  fin_cases j
  · exact check7_11_2_0 k (Ne.symm hj) hk hjk
  · exact check7_11_2_1 k (Ne.symm hj) hk hjk
  · exact check7_11_2_2 k (Ne.symm hj) hk hjk
  · exact check7_11_2_3 k (Ne.symm hj) hk hjk
  · exact check7_11_2_4 k (Ne.symm hj) hk hjk
  · exact check7_11_2_5 k (Ne.symm hj) hk hjk
  · exact check7_11_2_6 k (Ne.symm hj) hk hjk
  · exact check7_11_2_7 k (Ne.symm hj) hk hjk
  · exact check7_11_2_8 k (Ne.symm hj) hk hjk
  · exact check7_11_2_9 k (Ne.symm hj) hk hjk
  · exact check7_11_2_10 k (Ne.symm hj) hk hjk
def witness9_9_2 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 6359284453166620043117057, 6510400216647237118984705, 6208168833801156683366913, 6812631887723624986837505, 5603706356339303244366337, 8021558572029176458248705, 3185856446491889488364033,
  0, 6359284453165531269167105, 0, 12743923956020770291582465, 6283726679512672497305089, 12441692717289843572082177, 5679264202050819058304513, 11232767762366136694081025, 3261414292203405302302209,
  0, 6510400216646156934967297, 12743923956019694402531329, 0, 6132610916032046831504897, 6737073969954515134975489, 5528148438570193392504321, 7946000654260066606386689, 3110298528722779636502017,
  0, 6208168833800093679214593, 6283726679511613788119041, 6132610916030996712251393, 0, 12290576881751623868358145, 5830379821416256648257025, 11081651926827916990356993, 3412529911568842892254721,
  0, 6812631887722596342415361, 12441692717288819222626305, 6737073969953499375452161, 12290576881750625288699905, 0, 5225916767493753985056257, 7643768983183627198938625, 2808066857646340229053953,
  0, 5603706356338343319404545, 5679264202049863428308993, 5528148438569246352441345, 5830379821415326788059137, 5225916767492858484588545, 0, 10477188584675038175460865, 4016992389030593252064769,
  0, 8021558572028353972207617, 11232767762365318503006209, 7946000654259257005244417, 11081651926827124569079809, 7643768983182869137391617, 10477188584674348833374209, 0, 1599140173340582599261697,
  0, 3185856446491341880164353, 3261414292202861989068801, 3110298528722244913201153, 3412529911568325348818945, 2808066857645857045348353, 4016992389030178787819521, 1599140173340305573937153, 0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_2_0 : ∀ k : Fin 9, (0:Fin 9)≠0 → k≠0 → k≠0 → checkArc 9 9 2 0 k (witness9_9_2[0+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_2_1 : ∀ k : Fin 9, (0:Fin 9)≠1 → k≠0 → k≠1 → checkArc 9 9 2 1 k (witness9_9_2[9+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_2_2 : ∀ k : Fin 9, (0:Fin 9)≠2 → k≠0 → k≠2 → checkArc 9 9 2 2 k (witness9_9_2[18+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_2_3 : ∀ k : Fin 9, (0:Fin 9)≠3 → k≠0 → k≠3 → checkArc 9 9 2 3 k (witness9_9_2[27+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_2_4 : ∀ k : Fin 9, (0:Fin 9)≠4 → k≠0 → k≠4 → checkArc 9 9 2 4 k (witness9_9_2[36+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_2_5 : ∀ k : Fin 9, (0:Fin 9)≠5 → k≠0 → k≠5 → checkArc 9 9 2 5 k (witness9_9_2[45+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_2_6 : ∀ k : Fin 9, (0:Fin 9)≠6 → k≠0 → k≠6 → checkArc 9 9 2 6 k (witness9_9_2[54+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_2_7 : ∀ k : Fin 9, (0:Fin 9)≠7 → k≠0 → k≠7 → checkArc 9 9 2 7 k (witness9_9_2[63+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_2_8 : ∀ k : Fin 9, (0:Fin 9)≠8 → k≠0 → k≠8 → checkArc 9 9 2 8 k (witness9_9_2[72+k.val]!)=true := by decide +kernel
theorem has9_9_2 (j k : Fin 9) (hj : j≠0) (hk : k≠0) (hjk : k≠j) : HasArc 9 9 2 j k := by
  apply has_of_check (w:=witness9_9_2[j.val*9+k.val]!)
  fin_cases j
  · exact check9_9_2_0 k (Ne.symm hj) hk hjk
  · exact check9_9_2_1 k (Ne.symm hj) hk hjk
  · exact check9_9_2_2 k (Ne.symm hj) hk hjk
  · exact check9_9_2_3 k (Ne.symm hj) hk hjk
  · exact check9_9_2_4 k (Ne.symm hj) hk hjk
  · exact check9_9_2_5 k (Ne.symm hj) hk hjk
  · exact check9_9_2_6 k (Ne.symm hj) hk hjk
  · exact check9_9_2_7 k (Ne.symm hj) hk hjk
  · exact check9_9_2_8 k (Ne.symm hj) hk hjk
def witness9_9_4 : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 6358989305472546872492545, 6510105068953163948360193, 6207873686107083512742401, 6812336740029551816212993, 5603411208645230073741825, 8021263424335103287624193, 3185561298797816317739521,
  0, 6358989305471458098542593, 0, 12743628808326697120957953, 6283431531818599326680577, 12441397569595770401457665, 5678969054356745887680001, 11232472614672063523456513, 3261119144509332131677697,
  0, 6510105068952083764342785, 12743628808325621231906817, 0, 6132315768337973660880385, 6736778822260441964350977, 5527853290876120221879809, 7945705506565993435762177, 3110003381028706465877505,
  0, 6207873686106020508590081, 6283431531817540617494529, 6132315768336923541626881, 0, 12290281734057550697733633, 5830084673722183477632513, 11081356779133843819732481, 3412234763874769721630209,
  0, 6812336740028523171790849, 12441397569594746052001793, 6736778822259426204827649, 12290281734056552118075393, 0, 5225621619799680814431745, 7643473835489554028314113, 2807771709952267058429441,
  0, 5603411208644270148780033, 5678969054355790257684481, 5527853290875173181816833, 5830084673721253617434625, 5225621619798785313964033, 0, 10476893436980965004836353, 4016697241336520081440257,
  0, 8021263424334280801583105, 11232472614671245332381697, 7945705506565183834619905, 11081356779133051398455297, 7643473835488795966767105, 10476893436980275662749697, 0, 1598845025646509428637185,
  0, 3185561298797268709539841, 3261119144508788818444289, 3110003381028171742576641, 3412234763874252178194433, 2807771709951783874723841, 4016697241336105617195009, 1598845025646232403312641, 0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_4_0 : ∀ k : Fin 9, (0:Fin 9)≠0 → k≠0 → k≠0 → checkArc 9 9 4 0 k (witness9_9_4[0+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_4_1 : ∀ k : Fin 9, (0:Fin 9)≠1 → k≠0 → k≠1 → checkArc 9 9 4 1 k (witness9_9_4[9+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_4_2 : ∀ k : Fin 9, (0:Fin 9)≠2 → k≠0 → k≠2 → checkArc 9 9 4 2 k (witness9_9_4[18+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_4_3 : ∀ k : Fin 9, (0:Fin 9)≠3 → k≠0 → k≠3 → checkArc 9 9 4 3 k (witness9_9_4[27+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_4_4 : ∀ k : Fin 9, (0:Fin 9)≠4 → k≠0 → k≠4 → checkArc 9 9 4 4 k (witness9_9_4[36+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_4_5 : ∀ k : Fin 9, (0:Fin 9)≠5 → k≠0 → k≠5 → checkArc 9 9 4 5 k (witness9_9_4[45+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_4_6 : ∀ k : Fin 9, (0:Fin 9)≠6 → k≠0 → k≠6 → checkArc 9 9 4 6 k (witness9_9_4[54+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_4_7 : ∀ k : Fin 9, (0:Fin 9)≠7 → k≠0 → k≠7 → checkArc 9 9 4 7 k (witness9_9_4[63+k.val]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem check9_9_4_8 : ∀ k : Fin 9, (0:Fin 9)≠8 → k≠0 → k≠8 → checkArc 9 9 4 8 k (witness9_9_4[72+k.val]!)=true := by decide +kernel
theorem has9_9_4 (j k : Fin 9) (hj : j≠0) (hk : k≠0) (hjk : k≠j) : HasArc 9 9 4 j k := by
  apply has_of_check (w:=witness9_9_4[j.val*9+k.val]!)
  fin_cases j
  · exact check9_9_4_0 k (Ne.symm hj) hk hjk
  · exact check9_9_4_1 k (Ne.symm hj) hk hjk
  · exact check9_9_4_2 k (Ne.symm hj) hk hjk
  · exact check9_9_4_3 k (Ne.symm hj) hk hjk
  · exact check9_9_4_4 k (Ne.symm hj) hk hjk
  · exact check9_9_4_5 k (Ne.symm hj) hk hjk
  · exact check9_9_4_6 k (Ne.symm hj) hk hjk
  · exact check9_9_4_7 k (Ne.symm hj) hk hjk
  · exact check9_9_4_8 k (Ne.symm hj) hk hjk
end NineCycleCover
end

section
open Finset
namespace NineCycleCover

def slot (i : Fin 5) : Fin 9 := ⟨2*i.val,by omega⟩

theorem slot_injective : Function.Injective slot := by
  intro i j h
  have := congrArg Fin.val h
  apply Fin.ext
  simp only [slot] at this
  omega

def Exceptional (i : Fin 9) := ∃ u : Fin 5, i=slot u

instance (i : Fin 9) : Decidable (Exceptional i) := inferInstanceAs (Decidable (∃u : Fin 5,i=slot u))

def Pattern (X : Finset (Fin 9)) :=
  (∃i : Fin 9, i∈X ∧ i+1∈X ∧ (i+2∈X ∨ i+4∈X)) ∨
  ∃i : Fin 9,∀j : Fin 9,i+j∈X ↔ Exceptional j

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
theorem nine_pattern : ∀ X : Finset (Fin 9),5≤X.card → Pattern X := by
  unfold Pattern
  decide +kernel

theorem forbid_two {V : Type} {G : SimpleGraph V} (tri : G.CliqueFree 3) (f : Fin 9 → V)
    (step : ∀i,G.Adj (f i) (f (i+1))) (i : Fin 9) : ¬G.Adj (f i) (f (i+2)) := by
  classical
  intro h
  apply tri _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨h,step i,?_⟩)
  simpa [show (2:Fin 9)=1+1 by decide,add_assoc] using (step (i+1)).symm

theorem exceptional_chords {V : Type} (G : SimpleGraph V) (tri : G.CliqueFree 3)
    (e : Vertex 9 9 ≃ V) (mate : V→V) (inv : Function.Involutive mate)
    (fixed : ∀v,mate v≠v) (ma : ∀v,G.Adj v (mate v)) (step : ∀i,G.Adj (e (.inl i)) (e (.inl (i+1))))
    (pat : ∀i,Cross e mate i ↔ Exceptional i) :
    G.Adj (e (.inl 1)) (e (.inl 5)) ∧ G.Adj (e (.inl 3)) (e (.inl 7)) := by
  let f := fun i : Fin 9 => e (.inl i)
  have pick (i : Fin 9) (hi : ¬Exceptional i) : ∃j : Fin 9, ¬Exceptional j ∧ j≠i ∧ G.Adj (f i) (f j) := by
    obtain ⟨j|j,h⟩ := e.surjective (mate (f i))
    · have rev : mate (f j)=f i := (congrArg mate h).trans (inv _)
      refine ⟨j,?_,?_,?_⟩
      · rintro hj
        obtain ⟨k,hk⟩ := (pat _).mpr hj
        have eq := e.injective (rev.symm.trans hk)
        cases eq
      · rintro rfl
        exact fixed _ h.symm
      · have hh : mate (f i)=f j := h.symm
        rw [← hh]
        exact ma _
    · exact (hi ((pat _).mp ⟨j,h.symm⟩)).elim
  have no2 := forbid_two tri f step
  have forced : ∀ i j : Fin 9, (i=5 ∨ i=3) → ¬Exceptional j → j≠i → j≠i+2 → i≠j+2 →
      (i=5 → j=1) ∧ (i=3 → j=7) := by decide
  have one (i : Fin 9) (hi : i=5 ∨ i=3) (hn : ¬Exceptional i) :
      (i=5 → G.Adj (f i) (f 1)) ∧ (i=3 → G.Adj (f i) (f 7)) := by
    obtain ⟨j,non,ne,adj⟩ := pick i hn
    obtain ⟨h,k⟩ := forced i j hi non ne (fun eq => no2 i (eq ▸ adj))
      (fun eq => no2 j (eq ▸ adj.symm))
    exact ⟨fun eq => h eq ▸ adj,fun eq => k eq ▸ adj⟩
  exact ⟨((one 5 (.inl rfl) (by decide)).1 rfl).symm,(one 3 (.inr rfl) (by decide)).2 rfl⟩

end NineCycleCover
end

section
/-! The exceptional pair of nine-cycles as two identical five-terminal subgraphs. -/
open Finset SimpleGraph
namespace NineCycleCover

abbrev Ports := Fin 5 → Fin 5

def badEdges (p : Ports) : List (Sym2 (Vertex 9 9)) :=
  ((marks 9 9).map fun v => s(v,next v)) ++
  [s(.inl 1,.inl 5),s(.inl 3,.inl 7),s(.inr 1,.inr 5),s(.inr 3,.inr 7)] ++
  ((List.finRange 5).map fun i => s(.inl (slot i),.inr (slot (p i))))

def portCode (p : Ports) := ((((p 0).val*5+(p 1).val)*5+(p 2).val)*5+(p 3).val)*5+(p 4).val

def checkBad (p : Ports) (w : ℕ) : Bool :=
  let es := badEdges p
  let B := es.toFinset
  let rs := [select es (w % 2^27),select es (w >>> 27)]
  (rs.all fun S => decide (S⊆B) && ((marks 9 9).all fun v => decide (Even (incidence S v)))) &&
    (es.all fun e => rs.any fun S => decide (e∈S)) &&
    ((marks 9 9).all fun v => decide (incidence B v=3)) &&
    decide (5*((rs.map Finset.card).sum+(27-B.card))≤7*27)

theorem bad_partial (p : Ports) (w : ℕ) (h : checkBad p w=true) :
    ∃ rows,PartialCover (badEdges p).toFinset ∅ rows 27 := by
  simp only [checkBad,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨valid,cover⟩,cubic⟩,budget⟩ := h
  refine ⟨[select (badEdges p) (w % 2^27),select (badEdges p) (w >>> 27)],⟨?_,?_,empty_subset _,?_,?_⟩⟩
  · intro S hS
    exact ⟨(valid S hS).1,fun v => (valid S hS).2 v (mem_marks v)⟩
  · intro e he
    exact cover e (List.mem_toFinset.mp he)
  · intro v
    rw [cubic v (mem_marks v)]
    simp [incidence]
  · simpa using budget

theorem bad_on_graph {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Vertex 9 9 ≃ V) (p : Ports) (valid : ∃rows,PartialCover (badEdges p).toFinset ∅ rows 27)
    (cubic : ∀v,G.degree v=3) (cycles : ∀i,G.Adj (e i) (e (next i)))
    (l1 : G.Adj (e (.inl 1)) (e (.inl 5))) (l3 : G.Adj (e (.inl 3)) (e (.inl 7)))
    (r1 : G.Adj (e (.inr 1)) (e (.inr 5))) (r3 : G.Adj (e (.inr 3)) (e (.inr 7)))
    (sp : ∀i,G.Adj (e (.inl (slot i))) (e (.inr (slot (p i))))) : Cover G.edgeFinset := by
  classical
  obtain ⟨rows,H⟩ := valid
  have count : Fintype.card V=18 := by simpa [Vertex] using (Fintype.card_congr e).symm
  have handshake := G.sum_degrees_eq_twice_card_edges
  simp [count,cubic] at handshake
  have hb : 27=G.edgeFinset.card := by omega
  rw [hb] at H
  apply fill_equiv e _ H
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    rcases List.mem_append.mp (List.mem_toFinset.mp hu) with h|h
    · rcases List.mem_append.mp h with c|c
      · obtain ⟨v,_,rfl⟩ := List.mem_map.mp c
        exact mem_edgeFinset.mpr (cycles v)
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at c
        rcases c with rfl|rfl|rfl|rfl <;> apply mem_edgeFinset.mpr <;> assumption
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact mem_edgeFinset.mpr (sp i)
  · intro v
    rw [incidence,←G.incidenceFinset_eq_filter v,G.card_incidenceFinset_eq_degree,cubic]

end NineCycleCover
end

section
namespace NineCycleCover
def colourTable : Array ℕ := #[
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17439743360849322, 0, 0, 0, 15390787369915754, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17439743360849322, 0, 0, 0, 0, 0, 0, 0, 8705784203891933, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17439743410918587, 0, 0, 0, 17439743410918587, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17439743360849322, 0, 0, 0, 16551866548573546, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 17439743360849322, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16551866548573546, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 17439743410918587, 0, 0, 0, 0, 0, 0, 0, 17439743410918587, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17439743360849322, 0, 0, 0, 0, 0, 0, 0, 3586467066467670, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 17439743360849322, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15390787369915754, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 17439743410918587, 0, 0, 0, 17439743410918587, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13138989728879958, 0, 0, 0, 6999343886161258, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 15425967203767638, 0, 0, 0, 0, 0, 0, 0, 15425967203767638, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 8705784203891933, 0, 0, 0, 13138989728879958, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15390787336361386, 0, 0, 0, 16841587862492522, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13138989720458586, 0, 0, 0, 0, 0, 0, 0, 16841587862492522, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16841587879269722, 0, 0, 0, 16841587879269722, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15680508650280362, 0, 0, 0, 15680508683834730, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 16551866565317978, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16551866548573546, 0, 0, 0, 0,
  0, 0, 0, 13428711034410330, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8995505517843677, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15680508650280362, 0, 0, 0, 0, 0, 0, 0, 15680508683834730, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15390787336361386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15390787369915754, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 13428711034410330, 0, 0, 0, 0, 0, 0, 0, 8995505517843677, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15715688517686614, 0, 0, 0, 15715688517686614, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13428711042798934, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15425967203767638, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 13428711042798934, 0, 0, 0, 0, 0, 0, 0, 13138989728879958, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17150022046930346, 0, 0, 0, 16841587862492522, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 17150022046930346, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16841587862492522, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 16841587879269722, 0, 0, 0, 0, 0, 0, 0, 16841587879269722, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15680508650280362, 0, 0, 0, 15680508683834730, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 17150022046930346, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17150022096966843, 0, 0, 0, 0,
  0, 0, 0, 13428711034410330, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8995505517843677, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 15680508650280362, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15680508683834730, 0, 0, 0,
  0, 0, 0, 0, 17150022046930346, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3586467066467670, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 13428711034410330, 0, 0, 0, 8995505517843677, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 15715688517686614, 0, 0, 0, 0, 0, 0, 0, 15715688517686614, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 13428711042798934, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6999343886161258, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 13428711042798934, 0, 0, 0, 17150022096966843, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3023517251458389, 0, 0, 0, 0, 0, 0, 0, 16841587862492522, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 15390787336361386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16841587862492522, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 16841587879269722, 0, 0, 0, 16841587879269722, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15680508650280362, 0, 0, 0, 0, 0, 0, 0, 15680508683834730, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 15390787336361386, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15390787369915754, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 13428711034410330, 0, 0, 0, 0, 0, 0, 0, 8995505517843677, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 15680508650280362, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15680508683834730, 0, 0, 0,
  0, 0, 0, 0, 3023517251458389, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16551866548573546, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 13428711034410330, 0, 0, 0, 8995505517843677, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 15715688517686614, 0, 0, 0, 15715688517686614, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 13428711042798934, 0, 0, 0, 0, 0, 0, 0, 13138989728879958, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 13428711042798934, 0, 0, 0, 15425967203767638, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11502934890042794, 0, 0, 0, 8705784217032021, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 15425967207961941, 0, 0, 0, 0, 0, 0, 0, 15425967207961941, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 8705784217032021, 0, 0, 0, 13138989720458586, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15715688521880917, 0, 0, 0, 15715688521880917, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 15425967207961941, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8995505530950997, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 8705784217032021, 0, 0, 0, 0, 0, 0, 0, 8995505530950997, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 15715688521880917, 0, 0, 0, 0, 0, 0, 0, 15715688521880917, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 11502934890042794, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8995505530950997, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 16551866565317978, 0, 0, 0, 8995505530950997, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 15715688521880917, 0, 0, 0, 15715688521880917, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 8705784217032021, 0, 0, 0, 0, 0, 0, 0, 8995505530950997, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 15425967207961941, 0, 0, 0, 8995505530950997, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem colours_0 : ∀ b c d e : Fin 5, ([0,b,c,d,e] : List (Fin 5)).Nodup →
    checkBad ![0,b,c,d,e] (colourTable[portCode ![0,b,c,d,e]]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem colours_1 : ∀ b c d e : Fin 5, ([1,b,c,d,e] : List (Fin 5)).Nodup →
    checkBad ![1,b,c,d,e] (colourTable[portCode ![1,b,c,d,e]]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem colours_2 : ∀ b c d e : Fin 5, ([2,b,c,d,e] : List (Fin 5)).Nodup →
    checkBad ![2,b,c,d,e] (colourTable[portCode ![2,b,c,d,e]]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem colours_3 : ∀ b c d e : Fin 5, ([3,b,c,d,e] : List (Fin 5)).Nodup →
    checkBad ![3,b,c,d,e] (colourTable[portCode ![3,b,c,d,e]]!)=true := by decide +kernel
set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem colours_4 : ∀ b c d e : Fin 5, ([4,b,c,d,e] : List (Fin 5)).Nodup →
    checkBad ![4,b,c,d,e] (colourTable[portCode ![4,b,c,d,e]]!)=true := by decide +kernel
theorem all_colours (p : Ports) (hi : Function.Injective p) :
    ∃rows,PartialCover (badEdges p).toFinset ∅ rows 27 := by
  have eq : p=![p 0,p 1,p 2,p 3,p 4] := by ext i; fin_cases i <;> rfl
  have nd : ([p 0,p 1,p 2,p 3,p 4] : List (Fin 5)).Nodup := by simp [hi.eq_iff]
  apply bad_partial p (colourTable[portCode p]!)
  rw [eq]
  generalize p 0=a at *
  fin_cases a
  · exact colours_0 _ _ _ _ nd
  · exact colours_1 _ _ _ _ nd
  · exact colours_2 _ _ _ _ nd
  · exact colours_3 _ _ _ _ nd
  · exact colours_4 _ _ _ _ nd
end NineCycleCover
end

section
open Finset SimpleGraph
namespace NineCycleCover

def flip {a b : ℕ} (e : Vertex a b ≃ V) : Vertex b a ≃ V :=
  (Equiv.sumComm _ _).trans e

def turn {a b : ℕ} [NeZero a] [NeZero b] (e : Vertex a b ≃ V) (i : Fin a) (j : Fin b) :=
  ((Equiv.addLeft i).sumCongr (Equiv.addLeft j)).trans e

theorem cross_turn {a b : ℕ} [NeZero a] [NeZero b] (e : Vertex a b ≃ V) (mate : V→V)
    (i : Fin a) (j : Fin b) (x : Fin a) : Cross (turn e i j) mate x ↔ Cross e mate (i+x) := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨j+w,h⟩
  · rintro ⟨w,h⟩
    refine ⟨w-j,?_⟩
    change mate (e (.inl (i+x)))=e (.inr (j+(w-j)))
    simpa [add_comm j (w-j)] using h

theorem cycle_turn {G : SimpleGraph V} (e : Vertex 9 9 ≃ V) (i j : Fin 9)
    (cycle : ∀x,G.Adj (e x) (e (next x))) : ∀x,G.Adj (turn e i j x) (turn e i j (next x)) := by
  rintro (x|x)
  · simpa [turn,next,add_assoc] using cycle (.inl (i+x))
  · simpa [turn,next,add_assoc] using cycle (.inr (j+x))

theorem joined {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Vertex 9 9 ≃ V) (mate : V→V) (inv : Function.Involutive mate)
    (fixed : ∀v,mate v≠v) (ma : ∀v,G.Adj v (mate v)) (tri : G.CliqueFree 3)
    (cyc : ∀v,G.Adj (e v) (e (next v))) (deg : ∀v,G.degree v=3)
    (left : ∀i,Cross e mate i ↔ Exceptional i) (right : ∀i,Cross (flip e) mate i ↔ Exceptional i) :
    Cover G.edgeFinset := by
  have across (i : Fin 5) : ∃j : Fin 5,mate (e (.inl (slot i)))=e (.inr (slot j)) := by
    obtain ⟨j,h⟩ := (left _).mpr ⟨i,rfl⟩
    have rev : mate (e (.inr j))=e (.inl (slot i)) := (congrArg mate h.symm).trans (inv _)
    obtain ⟨u,hu⟩ := (right j).mp ⟨slot i,rev⟩
    exact ⟨u,h.trans (congrArg (fun k => e (.inr k)) hu)⟩
  choose p hp using across
  have inj : Function.Injective p := by
    intro i j h
    have eq := (hp i).trans ((congrArg (fun k => e (.inr (slot k))) h).trans (hp j).symm)
    exact slot_injective (Sum.inl.inj (e.injective (inv.injective eq)))
  obtain ⟨l₁,l₃⟩ := exceptional_chords G tri e mate inv fixed ma (fun i => cyc (.inl i)) left
  obtain ⟨r₁,r₃⟩ := exceptional_chords G tri (flip e) mate inv fixed ma (fun i => cyc (.inr i)) right
  exact bad_on_graph G e p (all_colours p inj) deg cyc l₁ l₃ r₁ r₃
    (fun i => by rw [←hp i]; exact ma _)

open Classical in
theorem nine_side {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Vertex 9 9 ≃ V) (mate : V→V) (inv : Function.Involutive mate)
    (ma : ∀v,G.Adj v (mate v)) (cyc : ∀v,G.Adj (e v) (e (next v)))
    (deg : ∀v,G.degree v=3) (lower : 5≤(univ.filter (Cross e mate)).card) :
    Cover G.edgeFinset ∨ ∃i : Fin 9,∀j,Cross e mate (i+j) ↔ Exceptional j := by
  have pat := nine_pattern (univ.filter (Cross e mate)) lower
  unfold Pattern at pat
  simp only [mem_filter,mem_univ,true_and] at pat
  rcases pat with ⟨i,ci,cj,ck|ck⟩|exc
  · left
    apply three_spokes G e mate 2 has9_9_2 inv ma cyc deg i _ ⟨ci,cj,ck⟩
    exact (by decide : ∀i : Fin 9,i+1≠i ∧ i+2≠i ∧ i+2≠i+1) i
  · left
    apply three_spokes G e mate 4 has9_9_4 inv ma cyc deg i _ ⟨ci,cj,ck⟩
    exact (by decide : ∀i : Fin 9,i+1≠i ∧ i+4≠i ∧ i+4≠i+1) i
  · exact .inr exc

open Classical in
theorem nine_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Vertex 9 9 ≃ V) (mate : V→V) (inv : Function.Involutive mate)
    (fixed : ∀v,mate v≠v) (ma : ∀v,G.Adj v (mate v)) (tri : G.CliqueFree 3)
    (cyc : ∀v,G.Adj (e v) (e (next v))) (deg : ∀v,G.degree v=3)
    (left : 5≤(univ.filter (Cross e mate)).card) (right : 5≤(univ.filter (Cross (flip e) mate)).card) :
    Cover G.edgeFinset := by
  have rev : ∀v,G.Adj (flip e v) (flip e (next v)) := by
    rintro (v|v)
    · exact cyc (.inr v)
    · exact cyc (.inl v)
  obtain ok|⟨i,hi⟩ := nine_side G e mate inv ma cyc deg left
  · exact ok
  obtain ok|⟨j,hj⟩ := nine_side G (flip e) mate inv ma rev deg right
  · exact ok
  have swap : flip (turn e i j)=turn (flip e) j i := by ext (x|x) <;> rfl
  apply joined G (turn e i j) mate inv fixed ma tri (cycle_turn e i j cyc) deg
  · exact fun x => (cross_turn e mate i j x).trans (hi x)
  · rw [swap]
    exact fun x => (cross_turn (flip e) mate j i x).trans (hj x)

end NineCycleCover
end

section
/-! Recover consecutive spokes from the two cycles and apply their finite certificates. -/
open Finset SimpleGraph
namespace NineCycleCover

def HasCycleIn {V : Type} (G : SimpleGraph V) (L : Set V) :=
  ∃ x,∃ p : G.Walk x x,p.IsCycle ∧ p.toSubgraph.verts⊆L

private theorem distinct7 : ∀ i : Fin 7, i+1≠i-1 := by decide
private theorem distinct9 : ∀ i : Fin 9, i+1≠i-1 := by decide
private theorem offsets7 : ∀ i : Fin 7, i+1≠i ∧ i+2≠i ∧ i+2≠i+1 := by decide

open Classical in
theorem from_cycles {m n : ℕ} [NeZero m] [NeZero n]
    (lengths : (m=7 ∧ n=9) ∨ (m=7 ∧ n=11) ∨ (m=9 ∧ n=9))
    {V : Type} [Fintype V] [DecidableEq V] {G F : SimpleGraph V} [DecidableRel G.Adj]
    {u v : V} (p : F.Walk u u) (q : F.Walk v v) (hp : p.IsCycle) (hq : q.IsCycle)
    (lp : p.length=m) (lq : q.length=n) (hd : Disjoint p.toSubgraph.verts q.toSubgraph.verts)
    (covers : ∀v,v∈p.toSubgraph.verts ∨ v∈q.toSubgraph.verts)
    (mate : V→V) (inv : Function.Involutive mate) (fixed : ∀v,mate v≠v)
    (outside : ∀v,¬F.Adj v (mate v)) (edge : ∀ x y,G.Adj x y ↔ F.Adj x y ∨ mate x=y)
    (tri : G.CliqueFree 3) (deg : ∀v,G.degree v=3)
    (cuts : ∀ L,HasCycleIn G L → HasCycleIn G Lᶜ → 4≤(cutSet G L).ncard) : Cover G.edgeFinset := by
  obtain ⟨e,l,r⟩ := twoCycleEquiv p q hp hq lp lq hd covers
  have incl : F≤G := fun _ _ h => (edge _ _).2 (.inl h)
  have ma : ∀v,G.Adj v (mate v) := fun _ => (edge _ _).2 (.inr rfl)
  have ls (i : Fin m) : F.Adj (e (.inl i)) (e (.inl (i+1))) := by simpa only [l] using cycleIndex_step p hp lp i
  have rs (i : Fin n) : F.Adj (e (.inr i)) (e (.inr (i+1))) := by simpa only [r] using cycleIndex_step q hq lq i
  have side : leftSide e=p.toSubgraph.verts := by
    simp only [leftSide,l]
    exact range_cycleIndex p hp lp
  have verts {z : V} (w : F.Walk z z) : (w.mapLe incl).toSubgraph.verts=w.toSubgraph.verts := by
    ext y
    simp only [Walk.mem_verts_toSubgraph,Walk.support_mapLe_eq_support]
  have lower : 4≤(cutSet G (leftSide e)).ncard := by
    apply cuts
    · exact ⟨u,p.mapLe incl,(Walk.isCycle_mapLe incl).mpr hp,by rw [verts,side]⟩
    · refine ⟨v,q.mapLe incl,(Walk.isCycle_mapLe incl).mpr hq,?_⟩
      rw [verts,side]
      exact fun x hx h => Set.disjoint_left.mp hd h hx
  have sideR : leftSide (flip e)=q.toSubgraph.verts := by
    change Set.range (fun j : Fin n => e (.inr j))=q.toSubgraph.verts
    simp only [r]
    exact range_cycleIndex q hq lq
  have lowerR : 4≤(cutSet G (leftSide (flip e))).ncard := by
    apply cuts
    · exact ⟨v,q.mapLe incl,(Walk.isCycle_mapLe incl).mpr hq,by rw [verts,sideR]⟩
    · refine ⟨u,p.mapLe incl,(Walk.isCycle_mapLe incl).mpr hp,?_⟩
      rw [verts,sideR]
      exact fun x hx h => Set.disjoint_left.mp hd hx h
  have cyc : ∀w,G.Adj (e w) (e (next w)) := by
    rintro (i|j)
    · exact incl (ls i)
    · exact incl (rs j)
  rcases lengths with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h := crossing_lower G F e mate inv fixed outside incl ma ls deg distinct7 (by decide) lower
    obtain ⟨i,hi,hj,hk⟩ := run_of_five _ h
    apply three_spokes G e mate 2 has7_9_2 inv ma cyc deg i _ _
    · exact offsets7 i
    · exact ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,(mem_filter.mp hk).2⟩
  · have h := crossing_lower G F e mate inv fixed outside incl ma ls deg distinct7 (by decide) lower
    obtain ⟨i,hi,hj,hk⟩ := run_of_five _ h
    apply three_spokes G e mate 2 has7_11_2 inv ma cyc deg i _ _
    · exact offsets7 i
    · exact ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,(mem_filter.mp hk).2⟩
  · apply nine_pair G e mate inv fixed ma tri cyc deg
    · exact crossing_lower G F e mate inv fixed outside incl ma ls deg distinct9 (by decide) lower
    · exact crossing_lower G F (flip e) mate inv fixed outside incl ma rs deg distinct9 (by decide) lowerR

theorem original :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro V _ _ G F _ mate rs cycles sep covers _ inv loop outside edge tri deg cut _ lens
  cases rs with
  | nil => simp at lens
  | cons p rs =>
    cases rs with
    | nil => simp at lens
    | cons q rest =>
      cases rest with
      | cons r tail => simp at lens
      | nil =>
        have hp := cycles p (by simp)
        have hq := cycles q (by simp)
        have hd := (List.pairwise_cons.mp sep).1 q (by simp)
        have hc (v : V) : v∈p.2.toSubgraph.verts ∨ v∈q.2.toSubgraph.verts := by
          obtain ⟨r,hr,hv⟩ := covers v
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
          rcases hr with rfl|rfl
          · exact Or.inl hv
          · exact Or.inr hv
        simp at lens
        rcases lens with ⟨lp,lq⟩|⟨lp,lq⟩|⟨lp,lq⟩
        · exact from_cycles (.inl ⟨rfl,rfl⟩) _ _ hp hq lp lq hd hc mate inv loop outside edge tri deg cut
        · exact from_cycles (.inr (.inl ⟨rfl,rfl⟩)) _ _ hp hq lp lq hd hc mate inv loop outside edge tri deg cut
        · exact from_cycles (.inr (.inr ⟨rfl,rfl⟩)) _ _ hp hq lp lq hd hc mate inv loop outside edge tri deg cut

end NineCycleCover
end

theorem OMA.solution : OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := NineCycleCover.original
