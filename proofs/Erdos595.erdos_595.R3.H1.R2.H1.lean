import OMAReductions.R_Erdos595_erdos_595_R3_H1_R2
import Mathlib

/-!
# Shift-window amplification for Erdős problem 595

Finite edge Ramsey graphs provide an unbanned color. Ordered shift graphs and
monochromatic induced copies transfer that color to a Cartesian product.
-/

-- The finite partite construction is from the merged proof of
-- `proofs/Erdos596.erdos_596.variants.K4_K3_finite_ramsey.lean`.
namespace OMA.R595Folkman

open Finset

private theorem triangle_ramsey_succ (n : ℕ) : ∃ m : ℕ, ∀ C : Fin m × Fin m → Fin (n+1),
    ∃ a b c : Fin m, a < b ∧ b < c ∧ C (a,b) = C (a,c) ∧ C (a,b) = C (b,c) := by
  classical
  induction n with
  | zero =>
    have same (i j : Fin 1) : i = j := Fin.ext (by omega)
    exact ⟨3,fun C => ⟨0,1,2,by decide,by decide,same _ _,same _ _⟩⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    let N := (n+2)*m
    refine ⟨N+1,?_⟩
    intro C
    let row (i : Fin N) := C (0,i.succ)
    obtain ⟨q,_,hq⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := (univ : Finset (Fin N))) (t := (univ : Finset (Fin (n+2)))) (f := row)
      (fun _ _ => mem_univ _) univ_nonempty (show _ * m ≤ _ by simp [N])
    obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hq
    let f (i : Fin m) : Fin (N+1) := (T.orderEmbOfFin hcard i).succ
    have hf : StrictMono f := fun _ _ h => Fin.succ_lt_succ_iff.mpr ((T.orderEmbOfFin hcard).strictMono h)
    have from_zero (i : Fin m) : C (0,f i) = q :=
      (mem_filter.mp (hT (T.orderEmbOfFin_mem hcard i))).2
    by_cases hex : ∃ i j : Fin m, i < j ∧ C (f i,f j) = q
    · obtain ⟨i,j,hij,he⟩ := hex
      exact ⟨0,f i,f j,Fin.succ_pos _,hf hij,(from_zero i).trans (from_zero j).symm,(from_zero i).trans he.symm⟩
    · let U := (univ : Finset (Fin (n+2))).erase q
      have hU : U.card = n+1 := by simp [U]
      let lower (d : Fin (n+2)) : Fin (n+1) :=
        if h : d ∈ U then U.equivFinOfCardEq hU ⟨d,h⟩ else 0
      have allowed {i j : Fin m} (h : i < j) : C (f i,f j) ∈ U :=
        mem_erase_of_ne_of_mem (fun eq => hex ⟨i,j,h,eq⟩) (mem_univ _)
      have decode {d e : Fin (n+2)} (hd : d ∈ U) (he : e ∈ U) (eq : lower d = lower e) : d = e := by
        simpa [lower,hd,he] using eq
      obtain ⟨a,b,c,hab,hbc,h1,h2⟩ := hm fun ij => lower (C (f ij.1,f ij.2))
      exact ⟨f a,f b,f c,hf hab,hf hbc,decode (allowed hab) (allowed (hab.trans hbc)) h1,
        decode (allowed hab) (allowed hbc) h2⟩

theorem triangle_ramsey {n : ℕ} (hn : 0 < n) : ∃ m : ℕ, ∀ C : Fin m × Fin m → Fin n,
    ∃ a b c : Fin m, a < b ∧ b < c ∧ C (a,b) = C (a,c) ∧ C (a,b) = C (b,c) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact triangle_ramsey_succ n

end OMA.R595Folkman

/- The Nešetřil–Rödl partite construction for Folkman's edge-triangle theorem. -/

namespace OMA.R595Folkman
open SimpleGraph Combinatorics
open scoped Classical

/-- A finite multipartite graph with no four pairwise adjacent vertices. -/
structure System (P : Type) where
  V : Type
  finite : Finite V
  G : SimpleGraph V
  part : V → P
  proper : ∀ {x y}, G.Adj x y → part x ≠ part y
  four : ∀ f : Fin 4 → V, ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j)

private instance {P : Type} (S : System P) : Finite S.V := S.finite

variable {P : Type} [DecidableEq P] (S : System P) (a b : P)

private abbrev Alphabet := {e : S.V × S.V //
  S.part e.1 = a ∧ S.part e.2 = b ∧ S.G.Adj e.1 e.2}

private abbrev Lines (ι : Type) := Line (Alphabet S a b) ι

private instance linesFinite {ι : Type} [Finite ι] : Finite (Lines S a b ι) :=
  Finite.of_injective Line.idxFun (fun _ _ h => Line.ext h)

/-- Inside the two distinguished parts, a vertex is a word. Outside them, each
line has its own disjoint copy of the remaining vertices. -/
private abbrev Vertex (ι : Type) := (Bool × (ι → S.V)) ⊕ (Lines S a b ι × S.V)

variable {S a b} {ι : Type}

private def part : Vertex S a b ι → P
  | .inl (left, _) => if left then a else b
  | .inr (_, v) => S.part v

private def tag : Vertex S a b ι → Option (Lines S a b ι)
  | .inl _ => none
  | .inr (l, _) => some l

private def fits (l : Lines S a b ι) (x : Vertex S a b ι) :=
  tag x = none ∨ tag x = some l

private noncomputable def readAt (l : Lines S a b ι) : Vertex S a b ι → S.V
  | .inl (_, w) => w l.proper.choose
  | .inr (_, v) => v

private def liftedGraph : SimpleGraph (Vertex S a b ι) where
  Adj x y := part x ≠ part y ∧ (∃ l, fits l x ∧ fits l y) ∧
    ∀ l, fits l x → fits l y → S.G.Adj (readAt l x) (readAt l y)
  symm := ⟨fun _ _ ⟨hne, ⟨l, hx, hy⟩, h⟩ =>
    ⟨hne.symm, ⟨l, hy, hx⟩, fun k hk ht => (h k ht hk).symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def liftSystem (S : System P) (a b : P) (ι : Type) [Finite ι]
    (l₀ : Lines S a b ι) : System P where
  V := Vertex S a b ι
  finite := inferInstance
  G := liftedGraph
  part := part
  proper := fun h => h.1
  four := by
    intro f hf
    obtain ⟨l, hl⟩ : ∃ l : Lines S a b ι, ∀ i, fits l (f i) := by
      by_cases htag : ∃ i l, tag (f i) = some l
      · obtain ⟨i,l,hi⟩ := htag
        refine ⟨l, fun j => ?_⟩
        by_cases hij : i = j
        · subst j; exact Or.inr hi
        obtain ⟨k,hki,hkj⟩ := (hf i j hij).2.1
        have heq : k = l := by simpa [fits,hi,eq_comm] using hki
        exact heq ▸ hkj
      · refine ⟨l₀, fun i => Or.inl ?_⟩
        cases h : tag (f i) with
        | none => rfl
        | some l => exact (htag ⟨i,l,h⟩).elim
    exact S.four (fun i => readAt l (f i)) (fun i j hij =>
      (hf i j hij).2.2 l (hl i) (hl j))

private def place (l : Lines S a b ι) (v : S.V) : Vertex S a b ι :=
  if S.part v = a then .inl (true, l.map (fun e => e.val.1) v)
  else if S.part v = b then .inl (false, l.map (fun e => e.val.2) v)
  else .inr (l,v)

private lemma part_place (l : Lines S a b ι) (v : S.V) : part (place l v) = S.part v := by
  by_cases ha : S.part v = a <;> by_cases hb : S.part v = b <;> simp_all [place, part]

private lemma fits_place (l : Lines S a b ι) (v : S.V) : fits l (place l v) := by
  by_cases ha : S.part v = a <;> by_cases hb : S.part v = b <;> simp_all [fits,tag,place]

private lemma read_place (l : Lines S a b ι) (v : S.V) : readAt l (place l v) = v := by
  unfold place
  split
  · simp [readAt, Line.map, l.proper.choose_spec]
  split
  · simp [readAt, Line.map, l.proper.choose_spec]
  · rfl

private lemma place_adj (hab : a ≠ b) (l : Lines S a b ι) {v w : S.V}
    (h : S.G.Adj v w) : liftedGraph.Adj (place l v) (place l w) := by
  refine ⟨by simpa only [part_place] using S.proper h,
    ⟨l,fits_place l v,fits_place l w⟩, ?_⟩
  intro k hv hw
  by_cases hkl : k = l
  · subst k; simpa only [read_place] using h
  have special (x : S.V) (hx : fits k (place l x)) : S.part x = a ∨ S.part x = b := by
    by_contra! hn
    simp [fits,tag,place,hn.1,hn.2,Ne.symm hkl] at hx
  have hvw := S.proper h
  rcases special v hv with hva | hvb <;> rcases special w hw with hwa | hwb
  · exact (hvw (hva.trans hwa.symm)).elim
  · cases hi : l.idxFun k.proper.choose with
    | none => simpa [readAt,place,hva,hwb,Ne.symm hab,Line.map,hi] using h
    | some e => simpa [readAt,place,hva,hwb,Ne.symm hab,Line.map,hi] using e.2.2.2
  · cases hi : l.idxFun k.proper.choose with
    | none => simpa [readAt,place,hvb,hwa,Ne.symm hab,Line.map,hi] using h
    | some e => simpa [readAt,place,hvb,hwa,Ne.symm hab,Line.map,hi] using e.2.2.2.symm
  · exact (hvw (hvb.trans hwb.symm)).elim


private def Preserves (S T : System P) (f : S.V → T.V) : Prop :=
  (∀ x, T.part (f x) = S.part x) ∧ ∀ {x y}, S.G.Adj x y → T.G.Adj (f x) (f y)

/-- A Hales–Jewett line makes every edge between a specified ordered pair
of parts have the same color in one copy of the original system. -/
private theorem focus (S : System P) (a b : P) {n : ℕ} (hn : 0 < n) :
    ∃ T : System P, ∀ C : T.V → T.V → Fin n, ∃ f : S.V → T.V,
      Preserves S T f ∧ ∃ d, ∀ x y, S.part x = a → S.part y = b → S.G.Adj x y →
        C (f x) (f y) = d := by
  classical
  let zero : Fin n := ⟨0, hn⟩
  by_cases hab : a = b
  · refine ⟨S, fun _ => ⟨id, ⟨fun _ => rfl, fun h => h⟩, zero, ?_⟩⟩
    intro x y hx hy hadj
    exact (S.proper hadj (hx.trans (hab.trans hy.symm))).elim
  obtain ⟨ι, hι, lines⟩ := Line.exists_mono_in_high_dimension (Alphabet S a b) (Fin n)
  let l₀ := (lines (fun _ => zero)).choose
  let T := liftSystem S a b ι l₀
  refine ⟨T, fun C => ?_⟩
  let words (w : ι → Alphabet S a b) : Fin n :=
    C (.inl (true, fun i => (w i).val.1)) (.inl (false, fun i => (w i).val.2))
  obtain ⟨l, d, hd⟩ := lines words
  refine ⟨place l, ⟨part_place l, place_adj hab l⟩, d, ?_⟩
  intro x y hx hy hxy
  let e : Alphabet S a b := ⟨(x,y),hx,hy,hxy⟩
  have hleft : (l.map (fun e : Alphabet S a b => e.val.1)) x =
      (fun i => (l e i).val.1) := Line.map_apply _ l e
  have hright : (l.map (fun e : Alphabet S a b => e.val.2)) y =
      (fun i => (l e i).val.2) := Line.map_apply _ l e
  simpa only [place,hx,hy,if_true,if_pos,Ne.symm hab,if_false,hleft,hright,words] using hd e

private theorem canonical (S : System P) {n : ℕ} (hn : 0 < n) (pairs : Finset (P × P)) :
    ∃ T : System P, ∀ C : T.V → T.V → Fin n, ∃ f : S.V → T.V,
      Preserves S T f ∧ ∃ d : P × P → Fin n, ∀ x y, S.G.Adj x y →
        (S.part x, S.part y) ∈ pairs → C (f x) (f y) = d (S.part x, S.part y) := by
  classical
  induction pairs using Finset.induction_on with
  | empty =>
    exact ⟨S,fun _ => ⟨id, ⟨fun _ => rfl, fun h => h⟩, fun _ => ⟨0,hn⟩,
      fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩⟩
  | @insert p pairs _ ih =>
    obtain ⟨U,hu⟩ := ih
    obtain ⟨T,ht⟩ := focus U p.1 p.2 hn
    refine ⟨T,fun C => ?_⟩
    obtain ⟨g,hg,col,hcol⟩ := ht C
    obtain ⟨f,hf,d,hd⟩ := hu (fun x y => C (g x) (g y))
    refine ⟨g ∘ f, ⟨fun x => (hg.1 _).trans (hf.1 x), fun h => hg.2 (hf.2 h)⟩,
      fun q => if q = p then col else d q, ?_⟩
    intro x y hxy hp
    change C (g (f x)) (g (f y)) = if (S.part x,S.part y) = p then col else d _
    by_cases he : (S.part x, S.part y) = p
    · rw [if_pos he]
      exact hcol _ _ ((hf.1 _).trans (congrArg Prod.fst he))
        ((hf.1 _).trans (congrArg Prod.snd he)) (hf.2 hxy)
    · rw [if_neg he]
      exact hd _ _ hxy ((Finset.mem_insert.mp hp).resolve_left he)


/-- One isolated triangle over each triple of distinct template vertices.
Repeated parts simply suppress the corresponding edge. -/
private def seeds (P : Type) [Finite P] : System P where
  V := (Fin 3 → P) × Fin 3
  finite := inferInstance
  part := fun (t,i) => t i
  G := {
    Adj := fun (t,i) (u,j) => t = u ∧ t i ≠ u j
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩ }
  proper := fun h => h.2
  four := by
    intro f hf
    have inj : Function.Injective (fun i => (f i).2) := by
      intro i j hij
      by_contra hne
      obtain ⟨ht,hv⟩ := hf i j hne
      exact hv (congr ht hij)
    have h := Fintype.card_le_of_injective _ inj
    simp at h


private theorem finiteFolkman (n : ℕ) (hn : 0 < n) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), G.CliqueFree 4 ∧
      ∀ c : V → V → Fin n, ∃ a b d : V,
        G.Adj a b ∧ G.Adj a d ∧ G.Adj b d ∧ c a b = c a d ∧ c a b = c b d := by
  classical
  obtain ⟨m, hm⟩ := triangle_ramsey hn
  let S := seeds (Fin m)
  obtain ⟨T, ht⟩ := canonical S hn Finset.univ
  refine ⟨T.V, T.finite, T.G, ?_, ?_⟩
  · rw [cliqueFree_iff]
    exact ⟨fun f => T.four f (fun _ _ hij => f.toHom.map_rel hij)⟩
  intro c
  obtain ⟨f, hf, d, hd⟩ := ht c
  obtain ⟨x, y, z, hxy, hyz, e1, e2⟩ := hm d
  let t : Fin 3 → Fin m := ![x, y, z]
  let a : S.V := (t, 0)
  let b : S.V := (t, 1)
  let e : S.V := (t, 2)
  have ab : S.G.Adj a b := ⟨rfl, hxy.ne⟩
  have ae : S.G.Adj a e := ⟨rfl, (hxy.trans hyz).ne⟩
  have be : S.G.Adj b e := ⟨rfl, hyz.ne⟩
  refine ⟨f a, f b, f e, hf.2 ab, hf.2 ae, hf.2 be, ?_, ?_⟩
  · exact (hd a b ab (Finset.mem_univ _)).trans (e1.trans (hd a e ae (Finset.mem_univ _)).symm)
  · exact (hd a b ab (Finset.mem_univ _)).trans (e2.trans (hd b e be (Finset.mem_univ _)).symm)

end OMA.R595Folkman

namespace OMA.R595Shift

open SimpleGraph Cardinal Ordinal

private theorem cliqueFreeOfPairwise {A : Type} {G : SimpleGraph A} {n : ℕ}
    (h : ∀ f : Fin n → A, ¬ ∀ i j, i ≠ j → G.Adj (f i) (f j)) : G.CliqueFree n := by
  rw [cliqueFree_iff]
  exact ⟨fun f => h f (fun _ _ hij => f.toHom.map_rel hij)⟩

private theorem pairwiseImpossible {A : Type} {G : SimpleGraph A} {n : ℕ}
    (h : G.CliqueFree n) (f : Fin n → A) (hf : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    False := by
  rw [cliqueFree_iff] at h
  exact h.false ⟨⟨f, fun hij => hf _ _ hij⟩,
    fun _ _ he => not_not.mp fun hn => (hf _ _ hn).ne he⟩

private theorem fourEdgesImpossible {A : Type} {G : SimpleGraph A} (hG : G.CliqueFree 4)
    {a b d e : A} (hab : G.Adj a b) (had : G.Adj a d) (hae : G.Adj a e)
    (hbd : G.Adj b d) (hbe : G.Adj b e) (hde : G.Adj d e) : False := by
  apply pairwiseImpossible hG ![a, b, d, e]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact hab | exact had | exact hae | exact hbd | exact hbe | exact hde
    | exact hab.symm | exact had.symm | exact hae.symm
    | exact hbd.symm | exact hbe.symm | exact hde.symm

private abbrev WellOrderOf (A : Type) := (Cardinal.mk A).ord.ToType

private noncomputable def wellOrderEquiv (A : Type) : A ≃ WellOrderOf A :=
  (Cardinal.eq.mp (by rw [Cardinal.mk_toType, Cardinal.card_ord])).some

/-- The Erdős–Rado end-homogeneous sequence argument. The least choices made
below a terminal point are determined by the colors with that point last. -/
private theorem endHomogeneous {A C : Type} [LinearOrder A] [WellFoundedLT A] (n : ℕ) :
    ∃ (B : Type) (_ : LinearOrder B) (_ : WellFoundedLT B),
      ∀ c : (Fin (n + 1) → B) → C, ∃ (e : A ↪o B) (z : B),
        ∀ (t : Fin n → A) (a : A), (∀ i, t i < a) →
          c (Fin.snoc (e ∘ t) (e a)) = c (Fin.snoc (e ∘ t) z) := by
  classical
  let Code := A × ((Fin n → A) → C)
  let B := WellOrderOf (Set Code)
  refine ⟨B, inferInstance, inferInstance, ?_⟩
  intro c
  let wf : WellFounded ((· < ·) : B → B → Prop) := wellFounded_lt
  let wa : WellFounded ((· < ·) : A → A → Prop) := wellFounded_lt
  let candidates (z : B) (a : A) (s : ∀ i, i < a → B) : Set B :=
    {x | (∀ i (hi : i < a), s i hi < x) ∧
      ∀ (t : Fin n → A) (ht : ∀ i, t i < a),
        c (Fin.snoc (fun i => s (t i) (ht i)) x) =
          c (Fin.snoc (fun i => s (t i) (ht i)) z)}
  let next (z : B) (a : A) (s : ∀ i, i < a → B) : B :=
    if h : (candidates z a s).Nonempty then wf.min _ h else z
  let seq (z : B) : A → B := wa.fix (next z)
  have step (z : B) (a : A) :
      seq z a = next z a (fun i _ => seq z i) :=
    wa.fix_eq (next z) a
  let good (z : B) (a : A) : Set B := candidates z a (fun i _ => seq z i)
  have target_le (z : B) (a : A) (h : ∀ i < a, seq z i ≠ z) : seq z a ≤ z := by
    induction a using wa.induction with
    | h a ih =>
      have hz : z ∈ good z a :=
        ⟨fun i hi => lt_of_le_of_ne (ih i hi fun j hj => h j (hj.trans hi)) (h i hi),
          fun _ _ => rfl⟩
      rw [step]
      simpa only [next, ← show good z a = candidates z a (fun i _ => seq z i) from rfl,
        dif_pos (show (good z a).Nonempty from ⟨z, hz⟩)] using wf.min_le hz
  have good_spec (z : B) (a : A) (h : ∀ i < a, seq z i ≠ z) : seq z a ∈ good z a := by
    have hz : z ∈ good z a :=
      ⟨fun i hi => lt_of_le_of_ne (target_le z i fun j hj => h j (hj.trans hi)) (h i hi),
        fun _ _ => rfl⟩
    rw [step]
    change (if hw : (good z a).Nonempty then wf.min _ hw else z) ∈ good z a
    rw [dif_pos (show (good z a).Nonempty from ⟨z, hz⟩)]
    exact wf.min_mem _ _
  have unhit : ∃ z, ∀ a, seq z a ≠ z := by
    by_contra! h
    let stop (z : B) : A := wa.min {a | seq z a = z} (h z)
    have hstop (z : B) : seq z (stop z) = z := wa.min_mem _ (h z)
    have hbefore (z : B) (i : A) (hi : i < stop z) : seq z i ≠ z :=
      wa.notMem_of_lt_min (s := {a | seq z a = z}) (hs := h z) hi
    let tag (z : B) : Code := (stop z, fun t => c (Fin.snoc (seq z ∘ t) z))
    have tag_inj : Function.Injective tag := by
      intro x y he
      have stops : stop x = stop y := congrArg Prod.fst he
      have profiles (t : Fin n → A) :
          c (Fin.snoc (seq x ∘ t) x) = c (Fin.snoc (seq y ∘ t) y) :=
        congrFun (congrArg Prod.snd he) t
      have same (a : A) (ha : a ≤ stop x) : seq x a = seq y a := by
        induction a using wa.induction with
        | h a ih =>
          have earlier (i : A) (hi : i < a) : seq x i = seq y i :=
            ih i hi (hi.le.trans ha)
          have sets : good x a = good y a := by
            ext b
            change ((∀ i, i < a → seq x i < b) ∧
              ∀ t : Fin n → A, (∀ i, t i < a) →
                c (Fin.snoc (seq x ∘ t) b) = c (Fin.snoc (seq x ∘ t) x)) ↔
              ((∀ i, i < a → seq y i < b) ∧
              ∀ t : Fin n → A, (∀ i, t i < a) →
                c (Fin.snoc (seq y ∘ t) b) = c (Fin.snoc (seq y ∘ t) y))
            constructor
            · rintro ⟨hlt, hp⟩
              exact ⟨fun i hi => earlier i hi ▸ hlt i hi, fun t ht => by
                have hcomp : seq x ∘ t = seq y ∘ t := funext fun i => earlier _ (ht i)
                exact (congrArg (fun s => c (Fin.snoc s b)) hcomp).symm.trans
                  ((hp t ht).trans (profiles t))⟩
            · rintro ⟨hlt, hp⟩
              exact ⟨fun i hi => (earlier i hi).symm ▸ hlt i hi, fun t ht => by
                have hcomp : seq x ∘ t = seq y ∘ t := funext fun i => earlier _ (ht i)
                exact (congrArg (fun s => c (Fin.snoc s b)) hcomp).trans
                  ((hp t ht).trans (profiles t).symm)⟩
          have hx := good_spec x a (fun i hi => hbefore x i (hi.trans_le ha))
          have hne : (good x a).Nonempty := ⟨_, hx⟩
          have hne' : (good y a).Nonempty := sets ▸ hne
          rw [step x a, step y a]
          change (if hw : (good x a).Nonempty then wf.min _ hw else x) =
            (if hw : (good y a).Nonempty then wf.min _ hw else y)
          simp only [dif_pos hne, dif_pos hne']
          congr 1
      calc
        x = seq x (stop x) := (hstop x).symm
        _ = seq y (stop x) := same _ le_rfl
        _ = y := stops.symm ▸ hstop y
    have hle : Cardinal.mk (Set Code) ≤ Cardinal.mk Code :=
      Cardinal.mk_le_of_injective (tag_inj.comp (wellOrderEquiv (Set Code)).injective)
    rw [Cardinal.mk_set] at hle
    exact (Cardinal.cantor _).not_ge hle
  obtain ⟨z, hz⟩ := unhit
  have spec (a : A) := good_spec z a (fun i _ => hz i)
  exact ⟨OrderEmbedding.ofStrictMono (seq z) (fun _ a h => (spec a).1 _ h), z,
    fun t a ht => (spec a).2 t ht⟩

private theorem homogeneous {A C : Type} [LinearOrder A] [WellFoundedLT A] (n : ℕ) :
    ∃ (B : Type) (_ : LinearOrder B) (_ : WellFoundedLT B),
      ∀ c : (Fin n → B) → C, ∃ e : A ↪o B, ∀ s t : Fin n → A,
        StrictMono s → StrictMono t → c (e ∘ s) = c (e ∘ t) := by
  induction n with
  | zero =>
    let e : A ↪o A := OrderEmbedding.ofStrictMono id strictMono_id
    exact ⟨A, inferInstance, inferInstance, fun c => ⟨e,
      fun s t _ _ => congrArg c (Subsingleton.elim (e ∘ s) _)⟩⟩
  | succ n ih =>
    obtain ⟨B, _, _, hB⟩ := ih
    obtain ⟨D, _, _, hD⟩ := endHomogeneous (A := B) (C := C) n
    refine ⟨D, inferInstance, inferInstance, fun c => ?_⟩
    obtain ⟨g, z, hg⟩ := hD c
    obtain ⟨e, he⟩ := hB (fun t => c (Fin.snoc (g ∘ t) z))
    refine ⟨e.trans g, fun s t hs ht => ?_⟩
    have reduce (u : Fin (n + 1) → A) (hu : StrictMono u) :
        c (e.trans g ∘ u) = c (Fin.snoc (g ∘ (e ∘ Fin.init u)) z) := by
      rw [← hg (e ∘ Fin.init u) (e (u (Fin.last n))) (fun i =>
        e.strictMono (hu (Fin.castSucc_lt_last i)))]
      congr 1
      rw [← Fin.snoc_init_self (e.trans g ∘ u)]
      rfl
    rw [reduce s hs, reduce t ht]
    exact he (Fin.init s) (Fin.init t) (fun _ _ h => hs (Fin.castSucc_lt_castSucc_iff.mpr h))
      (fun _ _ h => ht (Fin.castSucc_lt_castSucc_iff.mpr h))

private abbrev OrderedPair (A : Type) [LT A] := {p : A × A // p.1 < p.2}

private def Shifts {A : Type} [LT A] (p q : OrderedPair A) : Prop := p.val.2 = q.val.1

private theorem shifts_lt {A : Type} [Preorder A] {p q : OrderedPair A} (h : Shifts p q) :
    p.val.1 < q.val.1 := h ▸ p.property

private def shiftGraph (A : Type) [Preorder A] : SimpleGraph (OrderedPair A) where
  Adj p q := Shifts p q ∨ Shifts q p
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun _ h => (lt_irrefl _) (shifts_lt (h.elim id id))⟩

private theorem shiftGraph_free (A : Type) [LinearOrder A] : (shiftGraph A).CliqueFree 3 := by
  apply cliqueFreeOfPairwise
  intro f hf
  let p := f 0
  let q := f 1
  let r := f 2
  have pq : Shifts p q ∨ Shifts q p := hf 0 1 (by decide)
  have pr : Shifts p r ∨ Shifts r p := hf 0 2 (by decide)
  have qr : Shifts q r ∨ Shifts r q := hf 1 2 (by decide)
  have forks {x y z : OrderedPair A} (hxy : Shifts x y) (hxz : Shifts x z)
      (hyz : Shifts y z) : False :=
    (shifts_lt hyz).ne (hxy.symm.trans hxz)
  have cycle {x y z : OrderedPair A} (hxy : Shifts x y) (hyz : Shifts y z)
      (hzx : Shifts z x) : False :=
    ((shifts_lt hxy).trans (shifts_lt hyz)).asymm (shifts_lt hzx)
  rcases pq with pq | pq <;> rcases pr with pr | pr <;> rcases qr with qr | qr
  · exact forks pq pr qr
  · exact forks pr pq qr
  · exact cycle pq qr pr
  · exact forks pr qr pq
  · exact forks pq qr pr
  · exact cycle pq pr qr
  · exact forks qr pq pr
  · exact forks qr pr pq

private abbrev Window (A : Type) [LT A] (n : ℕ) := Fin n → OrderedPair A

private def InInterval {n : ℕ} (a b k : Fin n) : Prop := a ≤ k ∧ k < b

private def StepAlong {A : Type} [LT A] {n : ℕ} (a b : Fin n)
    (u v : Window A n) : Prop :=
  ∀ k, (InInterval a b k → Shifts (u k) (v k)) ∧ (¬ InInterval a b k → u k = v k)

private theorem step_le {A : Type} [LinearOrder A] {n : ℕ}
    {a b k : Fin n} {u v : Window A n} (h : StepAlong a b u v) :
    (u k).val.1 ≤ (v k).val.1 := by
  by_cases hk : InInterval a b k
  · exact (shifts_lt ((h k).1 hk)).le
  · rw [(h k).2 hk]

private theorem step_lt_iff {A : Type} [LinearOrder A] {n : ℕ}
    {a b k : Fin n} {u v : Window A n} (h : StepAlong a b u v) :
    (u k).val.1 < (v k).val.1 ↔ InInterval a b k := by
  by_cases hk : InInterval a b k
  · exact ⟨fun _ => hk, fun _ => shifts_lt ((h k).1 hk)⟩
  · simp [hk, (h k).2 hk]

private theorem join_intervals {n : ℕ} {a b c d e f : Fin n}
    (hab : a < b) (hcd : c < d) (hef : e < f)
    (hunion : ∀ k, InInterval e f k ↔ InInterval a b k ∨ InInterval c d k)
    (hdisj : ∀ k, InInterval a b k → ¬ InInterval c d k) :
    (b = c ∧ e = a ∧ f = d) ∨ (d = a ∧ e = c ∧ f = b) := by
  have ordered {a b c d : Fin n} (hab : a < b) (hcd : c < d) (hac : a ≤ c)
      (hu : ∀ k, InInterval e f k ↔ InInterval a b k ∨ InInterval c d k)
      (hd : ∀ k, InInterval a b k → ¬ InInterval c d k) : b = c ∧ e = a ∧ f = d := by
    have e_mem := (hu e).mp ⟨le_rfl, hef⟩
    have a_mem := (hu a).mpr (Or.inl ⟨le_rfl, hab⟩)
    have c_mem := (hu c).mpr (Or.inr ⟨le_rfl, hcd⟩)
    have b_mem := hu b
    have d_mem := hu d
    have f_mem := hu f
    have disjoint_c : ¬ InInterval a b c := fun h => hd c h ⟨le_rfl, hcd⟩
    simp only [InInterval] at e_mem a_mem c_mem b_mem d_mem f_mem disjoint_c
    omega
  rcases le_total a c with hac | hca
  · exact Or.inl (ordered hab hcd hac hunion hdisj)
  · exact Or.inr (ordered hcd hab hca (fun k => (hunion k).trans or_comm)
      (fun k h2 h1 => hdisj k h1 h2))

private theorem step_comp {A : Type} [LinearOrder A] {n : ℕ}
    {a b c d e f : Fin n} {u v w : Window A n}
    (hab : a < b) (hcd : c < d) (hef : e < f)
    (h1 : StepAlong a b u v) (h2 : StepAlong c d v w) (h3 : StepAlong e f u w) :
    (b = c ∧ e = a ∧ f = d) ∨ (d = a ∧ e = c ∧ f = b) := by
  apply join_intervals hab hcd hef
  · intro k
    rw [← step_lt_iff h1, ← step_lt_iff h2, ← step_lt_iff h3]
    have h12 := step_le (k := k) h1
    have h23 := step_le (k := k) h2
    exact ⟨fun h => by
      by_cases hlt : (u k).val.1 < (v k).val.1
      · exact Or.inl hlt
      · exact Or.inr ((h12.antisymm (le_of_not_gt hlt)) ▸ h),
      fun h => h.elim (fun h => h.trans_le h23) (fun h => h12.trans_lt h)⟩
  · intro k hk hk'
    have hlt : (u k).val.1 < (w k).val.1 :=
      (shifts_lt ((h1 k).1 hk)).trans_le (step_le h2)
    have hx : (u k).val.2 = (v k).val.1 := (h1 k).1 hk
    have hy : (v k).val.2 = (w k).val.1 := (h2 k).1 hk'
    have hz : (u k).val.2 = (w k).val.1 := (h3 k).1 ((step_lt_iff h3).mp hlt)
    exact (v k).property.ne (hx.symm.trans (hz.trans hy.symm))

private def Window.key {A : Type} [LT A] {n : ℕ} (u : Window A n) : Lex (Fin n → A) :=
  toLex fun k => (u k).val.1

private theorem key_lt {A : Type} [LinearOrder A] {n : ℕ} {a b : Fin n} {u v : Window A n}
    (hab : a < b) (h : StepAlong a b u v) : u.key < v.key := by
  refine ⟨a, fun k hk => ?_, shifts_lt ((h a).1 ⟨le_rfl, hab⟩)⟩
  exact congrArg (fun p : OrderedPair A => p.val.1) ((h k).2 fun hp => hk.not_ge hp.1)

private def windowGraph (A : Type) [LinearOrder A] {n : ℕ} (F : SimpleGraph (Fin n)) :
    SimpleGraph (Window A n) where
  Adj u v := (∃ a b, a < b ∧ F.Adj a b ∧ StepAlong a b u v) ∨
    (∃ a b, a < b ∧ F.Adj a b ∧ StepAlong a b v u)
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by
    intro u h
    obtain ⟨a, b, hab, _, hstep⟩ := h.elim id id
    exact (lt_irrefl u.key) (key_lt hab hstep)⟩

private theorem windowGraph_free {A : Type} [LinearOrder A] {n : ℕ}
    {F : SimpleGraph (Fin n)} (hF : F.CliqueFree 4) : (windowGraph A F).CliqueFree 4 := by
  classical
  apply cliqueFreeOfPairwise
  intro f hf
  have hkey : Function.Injective (Window.key ∘ f) := by
    intro i j he
    by_contra hij
    rcases hf i j hij with ⟨_, _, hlt, _, hs⟩ | ⟨_, _, hlt, _, hs⟩
    · exact (key_lt hlt hs).ne he
    · exact (key_lt hlt hs).ne he.symm
  let S := Finset.univ.image (Window.key ∘ f)
  have hS : S.card = 4 := by simp [S, Finset.card_image_of_injective _ hkey]
  let e := S.orderEmbOfFin hS
  have hex (i : Fin 4) : ∃ j : Fin 4, (f j).key = e i := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hS i)
    exact ⟨j, hj⟩
  choose g hg using hex
  have forward (i j : Fin 4) (h : i < j) : ∃ a b, a < b ∧ F.Adj a b ∧
      StepAlong a b (f (g i)) (f (g j)) := by
    have hk : (f (g i)).key < (f (g j)).key := by rw [hg, hg]; exact e.strictMono h
    exact (hf (g i) (g j) fun he => hk.ne (congrArg (Window.key ∘ f) he)).resolve_right
      (fun ⟨_, _, hlt, _, hs⟩ => hk.asymm (key_lt hlt hs))
  obtain ⟨a, b, hab, e01, h01⟩ := forward 0 1 (by decide)
  obtain ⟨c, d, hcd, e12, h12⟩ := forward 1 2 (by decide)
  obtain ⟨p, q, hpq, e23, h23⟩ := forward 2 3 (by decide)
  obtain ⟨a₂, b₂, h2, e02, h02⟩ := forward 0 2 (by decide)
  obtain ⟨a₃, b₃, h3, e13, h13⟩ := forward 1 3 (by decide)
  obtain ⟨a₄, b₄, h4, e03, h03⟩ := forward 0 3 (by decide)
  have join02 := step_comp hab hcd h2 h01 h12 h02
  have join13 := step_comp hcd hpq h3 h12 h23 h13
  have join03 := step_comp h2 hpq h4 h02 h23 h03
  have chain :
      (b = c ∧ d = p ∧ a₂ = a ∧ b₂ = d ∧ a₃ = b ∧ b₃ = q ∧ a₄ = a ∧ b₄ = q) ∨
      (d = a ∧ q = c ∧ a₂ = c ∧ b₂ = b ∧ a₃ = p ∧ b₃ = a ∧ a₄ = p ∧ b₄ = b) := by
    omega
  rcases chain with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact fourEdgesImpossible hF e01 e02 e03 e12 e13 e23
  · exact fourEdgesImpossible hF e01.symm e02.symm e03.symm e12.symm e13.symm e23.symm

private noncomputable def ordinalAbove {o : Ordinal} {J : Type} (hJ : Cardinal.mk J < o.cof)
    (f : J → o.ToType) : o.ToType :=
  let g (i : J) := Ordinal.ToType.mk.symm (f i)
  Ordinal.ToType.mk
    ⟨⨆ i, (g i).val + 1, Ordinal.iSup_add_one_lt_of_lt_cof hJ (fun i => (g i).property)⟩

private theorem lt_ordinalAbove {o : Ordinal} {J : Type} (hJ : Cardinal.mk J < o.cof)
    (f : J → o.ToType) (i : J) : f i < ordinalAbove hJ f := by
  let g (i : J) := Ordinal.ToType.mk.symm (f i)
  let a : Set.Iio o :=
    ⟨⨆ i, (g i).val + 1, Ordinal.iSup_add_one_lt_of_lt_cof hJ (fun i => (g i).property)⟩
  have h : g i < a := Ordinal.lt_iSup_add_one (fun i => (g i).val) i
  simpa only [a, g, ordinalAbove, OrderIso.apply_symm_apply] using Ordinal.ToType.mk.strictMono h

private abbrev Node (L D : Type) := WType (fun p : L × Set D => p.2)

private def Node.level {L D : Type} (x : Node L D) : L := x.toSigma.1.1

private def Node.slots {L D : Type} (x : Node L D) : Set D := x.toSigma.1.2

private def Node.child {L D : Type} (x : Node L D) (s : x.slots) : Node L D := x.toSigma.2 s

private def Node.lowerEdge {L D : Type} (x y : Node L D) : Prop :=
  ∃ k : y.slots, y.child k = x

private def Node.edge {L D : Type} (x y : Node L D) : Prop := x.lowerEdge y ∨ y.lowerEdge x

/-- Each vertex has a bounded set of earlier neighbors which spans no triangle. -/
private def Node.Valid {L D : Type} [LT L] (x : Node L D) : Prop :=
  (∀ k, (x.child k).level < x.level) ∧
  ∀ a b d : x.slots, (x.child a).edge (x.child b) →
    (x.child a).edge (x.child d) → ¬ (x.child b).edge (x.child d)

private abbrev Vertex (L D : Type) [LT L] := {x : Node L D // x.Valid}

private def Vertex.level {L D : Type} [LT L] (x : Vertex L D) : L := x.val.level

private theorem lowerEdge_lt {L D : Type} [LT L] {x y : Vertex L D}
    (h : x.val.lowerEdge y.val) : x.level < y.level := by
  obtain ⟨k, hk⟩ := h
  have hl := y.property.1 k
  rw [hk] at hl
  exact hl

private def vertexGraph (L D : Type) [Preorder L] : SimpleGraph (Vertex L D) where
  Adj x y := x.val.edge y.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x h => (lt_irrefl x.level) (lowerEdge_lt (h.elim id id))⟩

private theorem adj_lowerEdge {L D : Type} [LinearOrder L] {x y : Vertex L D}
    (hxy : x.level < y.level) (h : (vertexGraph L D).Adj x y) : x.val.lowerEdge y.val :=
  (show x.val.lowerEdge y.val ∨ y.val.lowerEdge x.val from h).resolve_right
    (fun h => hxy.asymm (lowerEdge_lt h))

private theorem vertexGraph_free (L D : Type) [LinearOrder L] : (vertexGraph L D).CliqueFree 4 := by
  classical
  apply cliqueFreeOfPairwise
  intro f hf
  obtain ⟨m, _, hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4))
    (Vertex.level ∘ f) Finset.univ_nonempty
  let e := Fin.succAboveEmb m
  have upper (i : Fin 3) : (f (e i)).val.lowerEdge (f m).val := by
    have h := hf (e i) m (Fin.succAbove_ne m i)
    exact (show (f (e i)).val.lowerEdge (f m).val ∨ (f m).val.lowerEdge (f (e i)).val from h)
      |>.resolve_right (fun h => (lowerEdge_lt h).not_ge (hm _ (Finset.mem_univ _)))
  choose k hk using upper
  have adj (i j : Fin 3) (hij : i ≠ j) : ((f m).val.child (k i)).edge ((f m).val.child (k j)) := by
    rw [hk i, hk j]
    exact hf _ _ (e.injective.ne hij)
  exact (f m).property.2 (k 0) (k 1) (k 2) (adj 0 1 (by decide)) (adj 0 2 (by decide))
    (adj 1 2 (by decide))

private structure InitialCopy {A X L : Type} [LinearOrder A] [LinearOrder L]
    (G : SimpleGraph A) (H : SimpleGraph X) (level : X → L) (χ : X → ℕ) (d : L) (r : ℕ) where
  stop : A
  f : Set.Iio stop → X
  lower : ∀ a, d ≤ level (f a)
  hue : ∀ a, χ (f a) = r
  increasing : StrictMono (level ∘ f)
  adj : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a.val b.val
  noNext : ∀ y, d ≤ level y → χ y = r →
    (∀ a, level (f a) < level y) →
    (∀ a, H.Adj (f a) y ↔ G.Adj a.val stop) → False

private theorem initialCopy_exists {A X L : Type} [LinearOrder A] [WellFoundedLT A] [LinearOrder L]
    (G : SimpleGraph A) (H : SimpleGraph X) (level : X → L) (χ : X → ℕ) (d : L) (r : ℕ)
    (h : ¬ ∃ (e : A ↪ X) (r : ℕ), (∀ a, χ (e a) = r) ∧
      ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b) :
    Nonempty (InitialCopy G H level χ d r) := by
  classical
  let wf : WellFounded ((· < ·) : A → A → Prop) := wellFounded_lt
  let fits (a : A) (s : ∀ b, b < a → Option X) (x : X) : Prop :=
    d ≤ level x ∧ χ x = r ∧ ∀ b (hb : b < a), ∃ y,
      s b hb = some y ∧ level y < level x ∧ (H.Adj y x ↔ G.Adj b a)
  let pick (a : A) (s : ∀ b, b < a → Option X) : Option X :=
    if h : ∃ x, fits a s x then some h.choose else none
  let seq : A → Option X := wf.fix pick
  have step (a : A) : seq a = pick a (fun b _ => seq b) := wf.fix_eq pick a
  have spec (a : A) (x : X) (he : seq a = some x) : fits a (fun b _ => seq b) x := by
    rw [step a] at he
    by_cases h : ∃ y, fits a (fun b _ => seq b) y
    · have hxy : h.choose = x := by simpa only [pick, dif_pos h, Option.some.injEq] using he
      exact hxy ▸ h.choose_spec
    · simp [pick, h] at he
  have matchPair {a b : A} {x y : X} (ha : seq a = some x) (hb : seq b = some y) (hab : a < b) :
      level x < level y ∧ (H.Adj x y ↔ G.Adj a b) := by
    obtain ⟨z, hz, hlt, hrel⟩ := (spec b y hb).2.2 a hab
    obtain rfl : x = z := Option.some.inj (ha.symm.trans hz)
    exact ⟨hlt, hrel⟩
  have matchAll {a b : A} {x y : X} (ha : seq a = some x) (hb : seq b = some y) :
      H.Adj x y ↔ G.Adj a b := by
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact (matchPair ha hb hab).2
    · obtain rfl : x = y := Option.some.inj (ha.symm.trans hb)
      simp
    · rw [H.adj_comm, G.adj_comm]
      exact (matchPair hb ha hab).2
  have someValue (a : A) (ha : seq a ≠ none) : ∃ x, seq a = some x := by
    cases he : seq a with
    | none => exact (ha he).elim
    | some x => exact ⟨x, rfl⟩
  have missing : ∃ a, seq a = none := by
    by_contra! hnone
    choose f hf using fun a => someValue a (hnone a)
    have hmono : StrictMono (level ∘ f) := fun a b hab => (matchPair (hf a) (hf b) hab).1
    have hinj : Function.Injective f := fun _ _ he => hmono.injective (congrArg level he)
    exact h ⟨⟨f, hinj⟩, r, fun a => (spec a _ (hf a)).2.1, fun a b => matchAll (hf a) (hf b)⟩
  let t := wf.min {a | seq a = none} missing
  have ht : seq t = none := wf.min_mem _ missing
  have before (a : Set.Iio t) : seq a.val ≠ none :=
    wf.notMem_of_lt_min (s := {a | seq a = none}) (hs := missing) a.property
  choose f hf using fun a => someValue a.val (before a)
  refine ⟨⟨t, f, fun a => (spec a.val _ (hf a)).1, fun a => (spec a.val _ (hf a)).2.1,
    fun a b hab => (matchPair (hf a) (hf b) hab).1,
    fun a b => matchAll (hf a) (hf b), ?_⟩⟩
  intro y hlow hhue hlt hrel
  have hy : ∃ x, fits t (fun b _ => seq b) x :=
    ⟨y, hlow, hhue, fun b hb => ⟨f ⟨b, hb⟩, hf ⟨b, hb⟩, hlt ⟨b, hb⟩, hrel ⟨b, hb⟩⟩⟩
  rw [step t] at ht
  simp [pick, hy] at ht

/-- The finite-clique case of the Hajnal–Komjáth vertex partition construction.
The largest vertex of a clique sees it within just one of the partial copies. -/
private theorem vertexRamsey {A : Type} [LinearOrder A] [WellFoundedLT A]
    (G : SimpleGraph A) (hG : G.CliqueFree 4) :
    ∃ (X : Type) (H : SimpleGraph X), H.CliqueFree 4 ∧
      ∀ χ : X → ℕ, ∃ (e : A ↪ X) (r : ℕ), (∀ a, χ (e a) = r) ∧
        ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b := by
  classical
  let D := ℕ × A
  let K := ℕ × A × D
  let κ := ℵ₀ ⊔ (Cardinal.mk K ⊔ (Cardinal.mk D ⊔ Cardinal.mk A))
  let J := (Order.succ κ).ord.ToType
  let o := (Order.succ (Order.succ κ)).ord
  let L := o.ToType
  have hκ : ℵ₀ ≤ κ := le_sup_left
  have hsize : o.cof = Order.succ (Order.succ κ) :=
    (Cardinal.isRegular_succ (hκ.trans (Order.le_succ κ))).cof_ord
  have hκ_lt : κ < o.cof := by rw [hsize]; exact (Order.lt_succ κ).trans (Order.lt_succ _)
  have hcK : Cardinal.mk K ≤ κ := le_sup_left.trans le_sup_right
  have hcD : Cardinal.mk D < o.cof :=
    (le_sup_left.trans (le_sup_right.trans le_sup_right)).trans_lt hκ_lt
  have hcA : Cardinal.mk A ≤ κ := le_sup_right.trans (le_sup_right.trans le_sup_right)
  have hcNat : Cardinal.mk ℕ < o.cof := by rw [Cardinal.mk_nat]; exact hκ.trans_lt hκ_lt
  have hJ : Cardinal.mk J = Order.succ κ := by rw [Cardinal.mk_toType, Cardinal.card_ord]
  have hcJ : Cardinal.mk J < o.cof := by rw [hJ, hsize]; exact Order.lt_succ _
  have smallA (a : A) : Cardinal.mk (Set.Iio a) < o.cof :=
    ((Cardinal.mk_subtype_le _).trans hcA).trans_lt hκ_lt
  let X := Vertex L D
  let H := vertexGraph L D
  refine ⟨X, H, vertexGraph_free L D, ?_⟩
  intro χ
  by_contra absent
  let Partial (d : L) (r : ℕ) := InitialCopy G H Vertex.level χ d r
  have part (d : L) (r : ℕ) : Nonempty (Partial d r) :=
    initialCopy_exists G H Vertex.level χ d r absent
  have hzero : (0 : Ordinal) < o := by
    by_contra! h
    have hz : o = 0 := le_antisymm h bot_le
    simp [hz] at hcNat
  let zero : L := Ordinal.ToType.mk ⟨0, hzero⟩
  let dead (r : ℕ) : Prop := ∃ d : L, ∀ x : X, d ≤ x.level → χ x ≠ r
  let cutoff (r : ℕ) : L := if h : dead r then h.choose else zero
  let start := ordinalAbove hcNat cutoff
  have absentAt (r : ℕ) (h : dead r) (x : X) (hx : start ≤ x.level) : χ x ≠ r := by
    have hc : cutoff r = h.choose := dif_pos h
    exact h.choose_spec x ((hc ▸ (lt_ordinalAbove hcNat cutoff r).le).trans hx)
  let Good (b d : L) (r : ℕ) : Prop :=
    ∃ p : Partial d r, ∀ a x, b ≤ (x : X).level → x.level < d → ¬ H.Adj x (p.f a)
  have lowerPart (d e : L) (hstart : start ≤ d) (hde : d ≤ e) (r : ℕ) (p : Partial e r) :
      ∃ q : Partial d r, q.stop = p.stop ∧
        ∀ (a : Set.Iio q.stop) (b : Set.Iio p.stop), a.val = b.val → q.f a = p.f b := by
    let q : Partial d r := {
      stop := p.stop
      f := p.f
      lower := fun a => hde.trans (p.lower a)
      hue := p.hue
      increasing := p.increasing
      adj := p.adj
      noNext := by
        intro y hlo hhue hlt hrel
        by_cases h : e ≤ y.level
        · exact p.noNext y h hhue hlt hrel
        by_cases hp : Nonempty (Set.Iio p.stop)
        · exact h ((p.lower hp.some).trans (hlt hp.some).le)
        · by_cases hr : dead r
          · exact absentAt r hr y (hstart.trans hlo) hhue
          · have hy : ∃ x : X, e ≤ x.level ∧ χ x = r := by
              by_contra! h'
              exact hr ⟨e, h'⟩
            obtain ⟨x, hx, hc⟩ := hy
            exact p.noNext x hx hc (fun a => (hp ⟨a⟩).elim) (fun a => (hp ⟨a⟩).elim) }
    exact ⟨q, rfl, fun _ _ he => congrArg p.f (Subtype.ext he)⟩
  have goodBase : ∃ b : L, start ≤ b ∧ ∀ d : L, b ≤ d → ∀ r, Good b d r := by
    by_contra! h
    let bad (b : L) (hb : start ≤ b) := h b hb
    let step (j : J) (prev : ∀ i, i < j → L × L × ℕ) : L × L × ℕ :=
      let bounds (i : Set.Iio j) := (prev i.val i.property).2.1
      let hsmall := (Cardinal.mk_subtype_le (fun i : J => i < j)).trans_lt hcJ
      let b := max start (ordinalAbove hsmall bounds)
      let w := bad b (le_max_left _ _)
      (b, w.choose, w.choose_spec.2.choose)
    let intervals : J → L × L × ℕ := wellFounded_lt.fix step
    have unfoldStep (j : J) :
        intervals j = step j (fun i _ => intervals i) := wellFounded_lt.fix_eq step j
    have specs (j : J) : start ≤ (intervals j).1 ∧ (intervals j).1 ≤ (intervals j).2.1 ∧
        ¬ Good (intervals j).1 (intervals j).2.1 (intervals j).2.2 := by
      rw [unfoldStep]
      exact ⟨le_max_left _ _, (bad _ (le_max_left _ _)).choose_spec.1,
        (bad _ (le_max_left _ _)).choose_spec.2.choose_spec⟩
    have separated {i j : J} (hij : i < j) : (intervals i).2.1 < (intervals j).1 := by
      conv_rhs => rw [unfoldStep]
      exact (lt_ordinalAbove _ (fun k : Set.Iio j => (intervals k.val).2.1) ⟨i, hij⟩).trans_le
        (le_max_right _ _)
    let top := ordinalAbove hcJ (fun j => (intervals j).2.1)
    have ht (i : J) : (intervals i).2.1 < top :=
      lt_ordinalAbove hcJ (fun j => (intervals j).2.1) i
    let p (r : ℕ) : Partial top r := (part top r).some
    let Codes := Σ r : ℕ, Σ a : Set.Iio (p r).stop, ((p r).f a).val.slots
    let reaches (s : Codes) : L := (((p s.1).f s.2.1).val.child s.2.2).level
    have hit (i : J) :
        ∃ s : Codes, (intervals i).1 ≤ reaches s ∧ reaches s < (intervals i).2.1 := by
      let b := (intervals i).1
      let d := (intervals i).2.1
      let r := (intervals i).2.2
      have hbad : ¬ Good b d r := (specs i).2.2
      obtain ⟨q, hstop, hq⟩ := lowerPart d top ((specs i).1.trans (specs i).2.1) (ht i).le r (p r)
      have collide : ∃ a : Set.Iio q.stop, ∃ x : X, b ≤ x.level ∧ x.level < d ∧ H.Adj x (q.f a) := by
        by_contra! h'
        apply hbad
        refine ⟨q, fun a x hx1 hx2 hxy => ?_⟩
        exact h' a x hx1 hx2 hxy
      obtain ⟨a, x, hx1, hx2, hxa⟩ := collide
      let a' : Set.Iio (p r).stop := ⟨a.val, hstop ▸ a.property⟩
      rw [hq a a' rfl] at hxa
      have below : x.level < ((p r).f a').level := hx2.trans_le ((ht i).le.trans ((p r).lower a'))
      obtain ⟨k, hk⟩ := adj_lowerEdge below hxa
      refine ⟨⟨r, a', k⟩, ?_⟩
      change b ≤ (((p r).f a').val.child k).level ∧ (((p r).f a').val.child k).level < d
      rw [hk]
      exact ⟨hx1, hx2⟩
    choose code hcode using hit
    have codeInj : Function.Injective code := by
      intro i j he
      have hsep {i j : J} (hlt : i < j) (he : code i = code j) : False := by
        exact ((hcode i).2.trans ((separated hlt).trans_le (hcode j).1)).ne
          (congrArg reaches he)
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hsep hij he).elim
      · exact hij
      · exact (hsep hij he.symm).elim
    let flatten (s : Codes) : K := (s.1, s.2.1.val, s.2.2.val)
    have flatInj : Function.Injective flatten := by
      rintro ⟨r, a, k⟩ ⟨s, b, j⟩ h
      have hrs : r = s := congrArg Prod.fst h
      subst s
      have hab : a = b := Subtype.ext (congrArg (fun t : K => t.2.1) h)
      subst b
      have hkj : k = j := Subtype.ext (congrArg (fun t : K => t.2.2) h)
      subst j
      rfl
    have hc := (Cardinal.mk_le_of_injective (flatInj.comp codeInj)).trans hcK
    rw [hJ] at hc
    exact (Order.lt_succ κ).not_ge hc
  obtain ⟨base, _, hgood⟩ := goodBase
  let pick (r : ℕ) (d : Set.Ici base) : Partial d.val r := (hgood d.val d.property r).choose
  let next (r : ℕ) (d : Set.Ici base) : Set.Ici base :=
    let p := pick r d
    ⟨max d.val (ordinalAbove (smallA p.stop) fun a => (p.f a).level), by
      apply le_trans (show base ≤ d.val from d.property)
      exact le_max_left _ _⟩
  let threshold : ℕ → Set.Ici base := Nat.rec ⟨base, show base ≤ base from le_rfl⟩ next
  let p (r : ℕ) : Partial (threshold r).val r := pick r (threshold r)
  have later (r : ℕ) (a : Set.Iio (p r).stop) : ((p r).f a).level < (threshold (r+1)).val :=
    (lt_ordinalAbove _ (fun a => ((p r).f a).level) a).trans_le (le_max_right _ _)
  have thresholds : Monotone (fun r => (threshold r).val) :=
    monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  have separate {r s : ℕ} (hrs : r ≠ s)
      (a : Set.Iio (p r).stop) (b : Set.Iio (p s).stop) : ¬ H.Adj ((p r).f a) ((p s).f b) := by
    have hlt : ∀ {r s : ℕ}, r < s → ∀ a : Set.Iio (p r).stop, ∀ b : Set.Iio (p s).stop,
        ¬ H.Adj ((p r).f a) ((p s).f b) := by
      intro r s hrs a b
      have ha := (later r a).trans_le (thresholds (Nat.succ_le_of_lt hrs))
      exact (hgood (threshold s).val (threshold s).property s).choose_spec
        b ((p r).f a) ((threshold r).property.trans ((p r).lower a)) ha
    rcases lt_trichotomy r s with h | h | h
    · exact hlt h a b
    · exact (hrs h).elim
    · exact fun hxy => hlt h b a hxy.symm
  let bounds (k : D) : L :=
    if h : k.2 < (p k.1).stop then ((p k.1).f ⟨k.2, h⟩).level else base
  let high := max (ordinalAbove hcD bounds) (ordinalAbove hcNat fun r => (threshold r).val)
  have older (r : ℕ) (a : Set.Iio (p r).stop) : ((p r).f a).level < high := by
    apply lt_of_lt_of_le _ (le_max_left _ _)
    have ha : a.val < (p r).stop := a.property
    simpa only [bounds, Prod.fst, Prod.snd, dif_pos ha] using
      lt_ordinalAbove hcD bounds (r, a.val)
  let slots : Set D := {k | k.2 < (p k.1).stop ∧ G.Adj k.2 (p k.1).stop}
  let source (k : slots) : X := (p k.val.1).f ⟨k.val.2, k.property.1⟩
  let root : Node L D := WType.mk (high, slots) fun k => (source k).val
  have legal : root.Valid := by
    refine ⟨fun k => older k.val.1 ⟨k.val.2, k.property.1⟩, ?_⟩
    intro k l j hkl hkj hlj
    have h₁ : k.val.1 = l.val.1 := by
      by_contra hn
      exact separate hn ⟨_, k.property.1⟩ ⟨_, l.property.1⟩ hkl
    have h₂ : k.val.1 = j.val.1 := by
      by_contra hn
      exact separate hn ⟨_, k.property.1⟩ ⟨_, j.property.1⟩ hkj
    obtain ⟨⟨r, a⟩, ha, ea⟩ := k
    obtain ⟨⟨s, b⟩, hb, eb⟩ := l
    obtain ⟨⟨t, d⟩, hd, ed⟩ := j
    change r = s at h₁
    change r = t at h₂
    subst s t
    exact fourEdgesImpossible hG
      (((p r).adj ⟨a, ha⟩ ⟨b, hb⟩).mp hkl)
      (((p r).adj ⟨a, ha⟩ ⟨d, hd⟩).mp hkj) ea
      (((p r).adj ⟨b, hb⟩ ⟨d, hd⟩).mp hlj) eb ed
  let x : X := ⟨root, legal⟩
  let r := χ x
  apply (p r).noNext x
  · exact (lt_ordinalAbove hcNat (fun r => (threshold r).val) r).le.trans (le_max_right _ _)
  · rfl
  · exact older r
  · intro a
    constructor
    · intro he
      obtain ⟨k, hk⟩ := adj_lowerEdge (older r a) he
      have hx : (p k.val.1).f ⟨k.val.2, k.property.1⟩ = (p r).f a := Subtype.ext hk
      have hr : k.val.1 = r := ((p k.val.1).hue _).symm.trans
        ((congrArg χ hx).trans ((p r).hue a))
      obtain ⟨⟨s, a₀⟩, ha₀, e₀⟩ := k
      change s = r at hr
      subst s
      have heq : (⟨a₀, ha₀⟩ : Set.Iio (p r).stop) = a :=
        (p r).increasing.injective (congrArg Vertex.level hx)
      exact (congrArg Subtype.val heq) ▸ e₀
    · intro ha
      exact Or.inl ⟨⟨(r, a.val), a.property, ha⟩, rfl⟩

private theorem box_free {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
    (hG : G.CliqueFree 4) (hH : H.CliqueFree 4) : (G □ H).CliqueFree 4 := by
  apply cliqueFreeOfPairwise
  intro f hf
  have main {A B : Type} {G : SimpleGraph A} {H : SimpleGraph B}
      (hG : G.CliqueFree 4) (f : Fin 4 → A × B) (hf : ∀ i j, i ≠ j → (G □ H).Adj (f i) (f j))
      (h01 : G.Adj (f 0).1 (f 1).1) (he : (f 0).2 = (f 1).2) : False := by
    have same (i : Fin 4) : (f i).2 = (f 0).2 := by
      by_cases hi : i = 0
      · simp [hi]
      by_cases hj : i = 1
      · simpa [hj] using he.symm
      by_contra hn
      rcases boxProd_adj.mp (hf i 0 hi) with h | h
      · exact hn h.2
      rcases boxProd_adj.mp (hf i 1 hj) with h' | h'
      · exact hn (h'.2.trans he.symm)
      · exact h01.ne (h.2.symm.trans h'.2)
    apply pairwiseImpossible hG (fun i => (f i).1)
    intro i j hij
    rcases boxProd_adj.mp (hf i j hij) with h | h
    · exact h.1
    · exact (h.1.ne ((same i).trans (same j).symm)).elim
  rcases boxProd_adj.mp (hf 0 1 (by decide)) with h | h
  · exact main hG f hf h.1 h.2
  · exact main hH (fun i => (f i).swap)
      (fun i j hij => (boxProdComm G H).map_adj_iff.mpr (hf i j hij)) h.1 h.2

private def disjointGraph {K : Type} {V : K → Type} (G : ∀ k, SimpleGraph (V k)) :
    SimpleGraph (Sigma V) where
  Adj p q := ∃ (k : K) (x y : V k), p = ⟨k, x⟩ ∧ q = ⟨k, y⟩ ∧ (G k).Adj x y
  symm := ⟨by
    rintro p q ⟨k, x, y, hp, hq, hxy⟩
    exact ⟨k, y, x, hq, hp, hxy.symm⟩⟩
  loopless := ⟨by
    rintro p ⟨k, x, y, rfl, he, hxy⟩
    exact hxy.ne (eq_of_heq (Sigma.mk.inj_iff.mp he).2)⟩

private theorem disjoint_adj {K : Type} {V : K → Type} (G : ∀ k, SimpleGraph (V k))
    (k : K) (x y : V k) : (disjointGraph G).Adj ⟨k, x⟩ ⟨k, y⟩ ↔ (G k).Adj x y := by
  constructor
  · rintro ⟨j, a, b, h₁, h₂, hab⟩
    have he := (Sigma.mk.inj_iff.mp h₁).1
    subst j
    have ha := eq_of_heq (Sigma.mk.inj_iff.mp h₁).2
    have hb := eq_of_heq (Sigma.mk.inj_iff.mp h₂).2
    rwa [ha, hb]
  · exact fun h => ⟨k, x, y, rfl, rfl, h⟩

private theorem disjoint_free {K : Type} {V : K → Type} (G : ∀ k, SimpleGraph (V k))
    (hG : ∀ k, (G k).CliqueFree 4) : (disjointGraph G).CliqueFree 4 := by
  classical
  apply cliqueFreeOfPairwise
  intro f hf
  let k := (f 0).1
  have liesIn (i : Fin 4) : ∃ a : V k, f i = ⟨k, a⟩ := by
    by_cases h : i = 0
    · subst i
      exact ⟨(f 0).2, rfl⟩
    · obtain ⟨j, x, y, h0, hi, _⟩ := hf 0 i (Ne.symm h)
      have hj : k = j := congrArg Sigma.fst h0
      subst j
      exact ⟨y, hi⟩
  choose g hg using liesIn
  apply pairwiseImpossible (hG k) g
  intro i j hij
  have hh := hf i j hij
  rw [hg i, hg j] at hh
  exact (disjoint_adj G k _ _).mp hh

private theorem finiteTemplate (k : ℕ) (hk : 0 < k) :
    ∃ (n : ℕ) (F : SimpleGraph (Fin n)), F.CliqueFree 4 ∧
      ∀ c : Fin n → Fin n → Fin k, ∃ a b d : Fin n,
        F.Adj a b ∧ F.Adj a d ∧ F.Adj b d ∧ c a b = c a d ∧ c a b = c b d := by
  classical
  obtain ⟨X, hX, G, hG, hr⟩ := OMA.R595Folkman.finiteFolkman k hk
  let _ : Fintype X := Fintype.ofFinite X
  let e := Fintype.equivFin X
  refine ⟨Fintype.card X, G.comap e.symm, ?_, ?_⟩
  · exact cliqueFreeOfPairwise (fun f hf => pairwiseImpossible hG (e.symm ∘ f) hf)
  · intro c
    obtain ⟨a, b, d, hab, had, hbd, e₁, e₂⟩ := hr (fun a b => c (e a) (e b))
    refine ⟨e a, e b, e d, ?_, ?_, ?_, e₁, e₂⟩
    all_goals simpa [SimpleGraph.comap_adj] using ‹G.Adj _ _›

private theorem threeStrict {A : Type} [Preorder A] {a b d : A} (h₁ : a < b) (h₂ : b < d) :
    StrictMono (![a, b, d] : Fin 3 → A) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> first | exact h₁ | exact h₂

private def layoutWindow {A : Type} [LinearOrder A] {n : ℕ} (p : Fin n → Fin 3 → A)
    (hp : ∀ i, StrictMono (p i)) (i : Fin n) : Window A n :=
  fun k => if k < i then ⟨(p k 1, p k 2), hp k (by decide)⟩
    else ⟨(p k 0, p k 1), hp k (by decide)⟩

private theorem layoutStep {A : Type} [LinearOrder A] {n : ℕ} (p : Fin n → Fin 3 → A)
    (hp : ∀ i, StrictMono (p i)) {a b : Fin n} (hab : a < b) :
    StepAlong a b (layoutWindow p hp a) (layoutWindow p hp b) := by
  intro k
  constructor
  · rintro ⟨h₁, h₂⟩
    simp [layoutWindow, h₁.not_gt, h₂, Shifts]
  · intro hout
    have he : k < a ↔ k < b := ⟨fun h => h.trans hab, fun h => by
      by_contra! h'
      exact hout ⟨h', h⟩⟩
    simp only [layoutWindow, he]

private abbrev LayoutIndex (n : ℕ) (A : Type) := Fin n ×ₗ A

private theorem homogeneousLayout (n : ℕ) (A C : Type) [LinearOrder A] [WellFoundedLT A] :
    ∃ (B : Type) (_ : LinearOrder B) (_ : WellFoundedLT B),
      ∀ c : (Fin n → Fin 3 → B) → C, ∃ e : LayoutIndex n A ↪o B,
        ∀ p q : Fin n → Fin 3 → A, (∀ k, StrictMono (p k)) → (∀ k, StrictMono (q k)) →
          c (fun k j => e (toLex (k, p k j))) = c (fun k j => e (toLex (k, q k j))) := by
  classical
  let J := LayoutIndex n (Fin 3)
  let N := Fintype.card J
  let iso : Fin N ≃o J := Fintype.orderIsoFinOfCardEq J rfl
  obtain ⟨B, _, _, hB⟩ := homogeneous (A := LayoutIndex n A) (C := C) N
  refine ⟨B, inferInstance, inferInstance, ?_⟩
  intro c
  obtain ⟨e, he⟩ := hB (fun v => c fun k j => v (iso.symm (toLex (k, j))))
  refine ⟨e, ?_⟩
  intro p q hp hq
  let pack (u : Fin n → Fin 3 → A) (j : J) : LayoutIndex n A :=
    toLex ((ofLex j).1, u (ofLex j).1 (ofLex j).2)
  have monoPack (u : Fin n → Fin 3 → A) (hu : ∀ k, StrictMono (u k)) : StrictMono (pack u) := by
    intro x y h
    obtain h | ⟨h, r⟩ := Prod.Lex.lt_iff.mp h
    · exact Prod.Lex.lt_iff.mpr (Or.inl h)
    · apply Prod.Lex.lt_iff.mpr
      refine Or.inr ⟨h, ?_⟩
      change u (ofLex x).1 (ofLex x).2 < u (ofLex y).1 (ofLex y).2
      rw [← h]
      exact hu _ r
  have heq := he (pack p ∘ iso) (pack q ∘ iso) ((monoPack p hp).comp iso.strictMono)
    ((monoPack q hq).comp iso.strictMono)
  simpa only [Function.comp_apply, OrderIso.apply_symm_apply, pack, ofLex_toLex] using heq

private theorem shiftHard {V : ℕ → Type} (m : ℕ)
    (f : OrderedPair (WellOrderOf (Set (Set (Sigma fun n => V n → ℕ)))) → (V m → ℕ)) :
    ∃ p q, Shifts p q ∧ f p = f q := by
  classical
  let Tags := Sigma fun n => V n → ℕ
  let A := WellOrderOf (Set (Set Tags))
  by_contra! h
  let S (a : A) : Set Tags := {t | ∃ (b : A) (hab : a < b), t = ⟨m, f ⟨(a, b), hab⟩⟩}
  have distinct {a b : A} (hab : a < b) : S a ≠ S b := by
    intro he
    have hmem : (⟨m, f ⟨(a, b), hab⟩⟩ : Tags) ∈ S b := he ▸ ⟨b, hab, rfl⟩
    obtain ⟨d, hbd, hc⟩ := hmem
    exact h ⟨(a, b), hab⟩ ⟨(b, d), hbd⟩ rfl (eq_of_heq (Sigma.mk.inj_iff.mp hc).2)
  have hS : Function.Injective S := by
    intro a b he
    rcases lt_trichotomy a b with h | h | h
    · exact (distinct h he).elim
    · exact h
    · exact (distinct h he.symm).elim
  have hi : Cardinal.mk (Set (Set Tags)) ≤ Cardinal.mk (Set Tags) :=
    Cardinal.mk_le_of_injective (hS.comp (wellOrderEquiv (Set (Set Tags))).injective)
  rw [Cardinal.mk_set] at hi
  exact (Cardinal.cantor _).not_ge hi

private def anchor {T : Type} (z : T) (i : Fin 3) : ℕ ×ₗ T := toLex (i.val, z)

private theorem anchorMono {T : Type} [LinearOrder T] (z : T) :
    StrictMono (anchor z) := fun _ _ h => Prod.Lex.lt_iff.mpr (Or.inl h)

private def column {A C : Type} [LinearOrder A] [LinearOrder C] {n : ℕ}
    (e : LayoutIndex n A ↪o C) (k : Fin n) (a : A) : C := e (toLex (k, a))

private theorem columnMono {A C : Type} [LinearOrder A] [LinearOrder C] {n : ℕ}
    (e : LayoutIndex n A ↪o C) (k : Fin n) : StrictMono (column e k) :=
  fun _ _ h => e.strictMono (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h⟩))

private def embeddedLayout {A C : Type} [LinearOrder A] [LinearOrder C] {n : ℕ}
    (e : LayoutIndex n A ↪o C) (p : Fin n → Fin 3 → A)
    (hp : ∀ i, StrictMono (p i)) (i : Fin n) : Window C n :=
  layoutWindow (fun k j => column e k (p k j)) (fun k => (columnMono e k).comp (hp k)) i

private theorem shiftSection {A T : Type} [LinearOrder A] [LinearOrder T] {n : ℕ}
    (F : SimpleGraph (Fin n)) (e : LayoutIndex n (ℕ ×ₗ T) ↪o A) (z : T)
    {a b : Fin n} (hab : a < b) (hF : F.Adj a b) :
    ∃ j : OrderedPair T ↪ Window A n,
      (∀ p q, (windowGraph A F).Adj (j p) (j q) ↔ (shiftGraph T).Adj p q) ∧
      (∀ p, ∃ (t : Fin n → Fin 3 → ℕ ×ₗ T) (ht : ∀ k, StrictMono (t k)),
        embeddedLayout e t ht a = j p) ∧
      (∀ p q, Shifts p q → ∃ (t : Fin n → Fin 3 → ℕ ×ₗ T) (ht : ∀ k, StrictMono (t k)),
        embeddedLayout e t ht a = j p ∧ embeddedLayout e t ht b = j q) := by
  classical
  let base t : ℕ ×ₗ T := toLex (0, t)
  have baseMono : StrictMono base := fun _ _ h => Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, h⟩)
  let point (k : Fin n) (t : T) := column e k (base t)
  have pointMono (k : Fin n) : StrictMono (point k) := (columnMono e k).comp baseMono
  let initial := embeddedLayout e (fun _ => anchor z) (fun _ => anchorMono z) a
  let jfun (p : OrderedPair T) : Window A n :=
    fun k => if InInterval a b k then
      ⟨(point k p.val.1, point k p.val.2), pointMono k p.property⟩
      else initial k
  have ha : InInterval a b a := ⟨le_rfl, hab⟩
  have hj : Function.Injective jfun := by
    intro p q h
    have he := congrFun h a
    simp only [jfun, if_pos ha] at he
    apply Subtype.ext
    apply Prod.ext
    · exact (pointMono a).injective (congrArg (fun u : OrderedPair A => u.val.1) he)
    · exact (pointMono a).injective (congrArg (fun u : OrderedPair A => u.val.2) he)
  let mixed (t : Fin 3 → ℕ ×ₗ T) (k : Fin n) : Fin 3 → ℕ ×ₗ T :=
    if InInterval a b k then t else anchor z
  have mixedMono (t : Fin 3 → ℕ ×ₗ T) (ht : StrictMono t) (k : Fin n) :
      StrictMono (mixed t k) := by
    by_cases hk : InInterval a b k
    · simpa [mixed, hk] using ht
    · simpa [mixed, hk] using anchorMono z
  have left (t : Fin 3 → ℕ ×ₗ T) (ht : StrictMono t) (p : OrderedPair T)
      (h0 : t 0 = base p.val.1) (h1 : t 1 = base p.val.2) :
      embeddedLayout e (mixed t) (mixedMono t ht) a = jfun p := by
    funext k
    by_cases hk : InInterval a b k
    · simp [embeddedLayout, layoutWindow, mixed, jfun, hk, hk.1.not_gt, h0, h1, point]
    · simp [embeddedLayout, layoutWindow, mixed, jfun, hk, initial]
  have right (t : Fin 3 → ℕ ×ₗ T) (ht : StrictMono t) (p : OrderedPair T)
      (h1 : t 1 = base p.val.1) (h2 : t 2 = base p.val.2) :
      embeddedLayout e (mixed t) (mixedMono t ht) b = jfun p := by
    funext k
    by_cases hk : InInterval a b k
    · simp [embeddedLayout, layoutWindow, mixed, jfun, hk, hk.2, h1, h2, point]
    · have hlt : k < b ↔ k < a := ⟨fun h => by
        by_contra! h'
        exact hk ⟨h', h⟩, fun h => h.trans hab⟩
      simp [embeddedLayout, layoutWindow, mixed, jfun, hk, hlt, initial]
  refine ⟨⟨jfun, hj⟩, ?_, ?_, ?_⟩
  · have coordinates (p q : OrderedPair T) (k : Fin n) :
        Shifts (jfun p k) (jfun q k) ↔ InInterval a b k ∧ Shifts p q := by
      by_cases hk : InInterval a b k
      · simp only [jfun, if_pos hk, Shifts, hk, true_and]
        exact (pointMono k).injective.eq_iff
      · simp only [jfun, if_neg hk, Shifts, hk, false_and, iff_false]
        exact (initial k).property.ne.symm
    have forward {p q : OrderedPair T} :
        (∃ i j, i < j ∧ F.Adj i j ∧ StepAlong i j (jfun p) (jfun q)) ↔ Shifts p q := by
      constructor
      · rintro ⟨i, j, hij, _, hstep⟩
        exact ((coordinates p q i).mp ((hstep i).1 ⟨le_rfl, hij⟩)).2
      · intro hpq
        refine ⟨a, b, hab, hF, fun k => ⟨fun hk => (coordinates p q k).mpr ⟨hk, hpq⟩, ?_⟩⟩
        intro hk
        simp [jfun, hk]
    intro p q
    exact or_congr forward forward
  · intro p
    have hp : base p.val.2 < toLex (1, z) :=
      Prod.Lex.lt_iff.mpr (Or.inl (show (0 : ℕ) < 1 by decide))
    let t := ![base p.val.1, base p.val.2, toLex (1, z)]
    have ht := threeStrict (baseMono p.property) hp
    exact ⟨mixed t, mixedMono t ht, left t ht p rfl rfl⟩
  · intro p q hpq
    have hlt : p.val.2 < q.val.2 := hpq.symm ▸ q.property
    let t := ![base p.val.1, base p.val.2, base q.val.2]
    have ht := threeStrict (baseMono p.property) (baseMono hlt)
    exact ⟨mixed t, mixedMono t ht, left t ht p rfl rfl, right t ht q (congrArg base hpq) rfl⟩

private theorem amplification : OMA.R_Erdos595_erdos_595_R3_H1_R2.H1 := by
  classical
  intro ban V G hG
  let V₁ : Option ℕ → Type := fun
    | none => Unit
    | some n => V n
  let G₁ (n : Option ℕ) : SimpleGraph (V₁ n) :=
    match n with
    | none => ⊥
    | some i => G i
  have hG₁ (n : Option ℕ) : (G₁ n).CliqueFree 4 := by
    cases n
    · exact cliqueFree_bot (by decide)
    · exact hG _
  let Y := Sigma V₁
  let extra : Y := ⟨none, ()⟩
  let incl (n : ℕ) : V n ↪ Y := ⟨fun x => ⟨some n, x⟩, fun _ _ h =>
    eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
  let wy := wellOrderEquiv Y
  let Q : SimpleGraph (WellOrderOf Y) := (disjointGraph G₁).comap wy.symm
  have hQ : Q.CliqueFree 4 := cliqueFreeOfPairwise fun f hf =>
    pairwiseImpossible (disjoint_free G₁ hG₁) (wy.symm ∘ f) hf
  obtain ⟨X, J, hJ, hRamsey⟩ := vertexRamsey Q hQ
  obtain ⟨n, F, hF, folkman⟩ := finiteTemplate (ban.card + 1) (by omega)
  let Tags := Sigma fun i => V i → ℕ
  let T := WellOrderOf (Set (Set Tags))
  let z : T := wellOrderEquiv (Set (Set Tags)) ∅
  let Profile := (Fin n → Fin n → X → ℕ) × (Fin n → X → X → ℕ)
  obtain ⟨B, _, _, hB⟩ := homogeneousLayout n (ℕ ×ₗ T) Profile
  let Z := windowGraph B F
  let H := Z □ J
  refine ⟨Window B n × X, H, box_free (windowGraph_free hF) hJ, ?_⟩
  intro c hsym htf
  let profiles (t : Fin n → Fin 3 → B) : Profile :=
    if ht : ∀ i, StrictMono (t i) then
      (fun a b x => c (layoutWindow t ht a, x) (layoutWindow t ht b, x),
        fun a x y => c (layoutWindow t ht a, x) (layoutWindow t ht a, y))
    else (fun _ _ _ => 0, fun _ _ _ => 0)
  obtain ⟨e, he⟩ := hB profiles
  let initial (a : Fin n) := embeddedLayout e (fun _ => anchor z) (fun _ => anchorMono z) a
  let horiz (a b : Fin n) (x : X) := c (initial a, x) (initial b, x)
  let vert (a : Fin n) (x y : X) := c (initial a, x) (initial a, y)
  have layouts (t : Fin n → Fin 3 → ℕ ×ₗ T) (ht : ∀ i, StrictMono (t i)) :
      ((fun a b x => c (embeddedLayout e t ht a, x) (embeddedLayout e t ht b, x)),
        fun a x y => c (embeddedLayout e t ht a, x) (embeddedLayout e t ht a, y)) =
      (horiz, vert) := by
    have hmono (k : Fin n) : StrictMono (fun j => e (toLex (k, t k j))) :=
      (columnMono e k).comp (ht k)
    have hinit (k : Fin n) : StrictMono (fun j => e (toLex (k, anchor z j))) :=
      (columnMono e k).comp (anchorMono z)
    simpa only [profiles, dif_pos hmono, dif_pos hinit, horiz, vert, initial, embeddedLayout, column]
      using he t (fun _ => anchor z) ht (fun _ => anchorMono z)
  have template (a b : Fin n) (hab : F.Adj a b) : Z.Adj (initial a) (initial b) := by
    rcases lt_or_gt_of_ne hab.ne with h | h
    · exact Or.inl ⟨a, b, h, hab, layoutStep _ _ h⟩
    · exact Or.inr ⟨b, a, h, hab.symm, layoutStep _ _ h⟩
  have horizontalAdj (x : X) {a b : Fin n} (hab : F.Adj a b) :
      H.Adj (initial a, x) (initial b, x) := Or.inl ⟨template a b hab, rfl⟩
  let encodeB (m : ℕ) : Fin (ban.card + 1) :=
    if hm : m ∈ ban then ((ban.equivFinOfCardEq rfl) ⟨m, hm⟩).castSucc else Fin.last ban.card
  have bannedInj {i j : ℕ} (hi : i ∈ ban) (hj : j ∈ ban) (h : encodeB i = encodeB j) : i = j := by
    have he : (ban.equivFinOfCardEq rfl) ⟨i, hi⟩ = (ban.equivFinOfCardEq rfl) ⟨j, hj⟩ := by
      apply Fin.ext
      simpa only [encodeB, dif_pos hi, dif_pos hj, Fin.val_castSucc] using congrArg Fin.val h
    exact congrArg Subtype.val ((ban.equivFinOfCardEq rfl).injective he)
  have unbanned (x : X) : ∃ a b : Fin n, a < b ∧ F.Adj a b ∧ horiz a b x ∉ ban := by
    have someEdge : ∃ a b : Fin n, F.Adj a b ∧ horiz a b x ∉ ban := by
      by_contra! all
      obtain ⟨a, b, d, hab, had, hbd, h₁, h₂⟩ := folkman fun a b => encodeB (horiz a b x)
      exact htf (initial a, x) (initial b, x) (initial d, x)
        (horizontalAdj x hab) (horizontalAdj x had) (horizontalAdj x hbd)
        ⟨bannedInj (all a b hab) (all a d had) h₁, bannedInj (all a b hab) (all b d hbd) h₂⟩
    obtain ⟨a, b, hab, hne⟩ := someEdge
    rcases lt_or_gt_of_ne hab.ne with hlt | hlt
    · exact ⟨a, b, hlt, hab, hne⟩
    · refine ⟨b, a, hlt, hab.symm, fun h => hne ?_⟩
      simpa only [horiz, hsym (initial b, x) (initial a, x)] using h
  choose firstRole secondRole roleOrder roleEdge roleColor using unbanned
  let tag (x : X) : Fin n × Fin n × ℕ :=
    (firstRole x, secondRole x, horiz (firstRole x) (secondRole x) x)
  obtain ⟨ev, r, hr, hq⟩ := hRamsey (fun x => Encodable.encode (tag x))
  let x₀ := ev (wy extra)
  let a := firstRole x₀
  let b := secondRole x₀
  let m := horiz a b x₀
  have hm : m ∉ ban := roleColor x₀
  have htAll (y : Y) : tag (ev (wy y)) = tag x₀ :=
    Encodable.encode_injective ((hr (wy y)).trans (hr (wy extra)).symm)
  let vcopy := (incl m).trans (wy.toEmbedding.trans ev)
  have vAdj (x y : V m) : J.Adj (vcopy x) (vcopy y) ↔ (G m).Adj x y := by
    change J.Adj (ev (wy (incl m x))) (ev (wy (incl m y))) ↔ (G m).Adj x y
    rw [hq]
    change (disjointGraph G₁).Adj (wy.symm (wy (incl m x))) (wy.symm (wy (incl m y))) ↔ _
    rw [wy.symm_apply_apply, wy.symm_apply_apply]
    exact disjoint_adj G₁ (some m) x y
  have sameColor (x : V m) : horiz a b (vcopy x) = m := by
    have h := htAll (incl m x)
    have h₁ : firstRole (vcopy x) = a := congrArg Prod.fst h
    have h₂ : secondRole (vcopy x) = b := congrArg (fun t => t.2.1) h
    have h₃ : horiz (firstRole (vcopy x)) (secondRole (vcopy x)) (vcopy x) = m :=
      congrArg (fun t => t.2.2) h
    rwa [h₁, h₂] at h₃
  obtain ⟨j, hsection, oneLayout, edgeLayout⟩ := shiftSection F e z (roleOrder x₀) (roleEdge x₀)
  let old (x y : V m) := vert a (vcopy x) (vcopy y)
  let emb := j.prodMap vcopy
  refine ⟨m, hm, OrderedPair T, shiftGraph T, Shifts, old, emb, shiftGraph_free T,
    fun _ _ h => Or.inl h, shiftHard m, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    exact hsym _ _
  · intro x y z hxy hxz hyz
    have v (x y : V m) (hxy : (G m).Adj x y) :
        H.Adj (initial a, vcopy x) (initial a, vcopy y) :=
      Or.inr ⟨(vAdj x y).mpr hxy, rfl⟩
    exact htf _ _ _ (v x y hxy) (v x z hxz) (v y z hyz)
  · intro p q
    change (Z □ J).Adj (j p.1, vcopy p.2) (j q.1, vcopy q.2) ↔ _
    rw [boxProd_adj, hsection, vAdj, vcopy.injective.eq_iff, j.injective.eq_iff]
    exact or_congr Iff.rfl and_comm
  · intro p q hpq x
    obtain ⟨t, ht, h₁, h₂⟩ := edgeLayout p q hpq
    have hc := congrFun (congrFun (congrFun (congrArg Prod.fst (layouts t ht)) a) b) (vcopy x)
    change c (embeddedLayout e t ht a, vcopy x) (embeddedLayout e t ht b, vcopy x) =
      horiz a b (vcopy x) at hc
    rw [h₁, h₂] at hc
    exact hc.trans (sameColor x)
  · intro u x y _
    obtain ⟨t, ht, h⟩ := oneLayout u
    have hc := congrFun (congrFun (congrFun (congrArg Prod.snd (layouts t ht)) a) (vcopy x)) (vcopy y)
    change c (embeddedLayout e t ht a, vcopy x) (embeddedLayout e t ht a, vcopy y) = old x y at hc
    rwa [h] at hc

end OMA.R595Shift

theorem OMA.solution : OMA.R_Erdos595_erdos_595_R3_H1_R2.H1 := by
  exact OMA.R595Shift.amplification
