import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2

/-!
An alternating tree with a sources and b sinks can be mapped into the host
injectively on each part. First peel the host to minimum degree 2k - 3.
The nonloop arcs on this set outnumber (k - 2) times its size. Take two
copies of the set and delete sources of outdegree below b and sinks of
indegree below a. The excess over (b - 1) times the left size plus
(a - 1) times the right size stays positive. Leaf extension in the
remaining relation produces the two injections.

The only obstruction left for alternating trees is a common image of a
source and a sink. The path between them maps to an odd closed walk.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R2

open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open Finset SimpleGraph

section Density

variable {V : Type} {p : ℕ}

private theorem greedy (G : SimpleGraph V) [DecidableRel G.Adj] (hp : 0 < p)
    (small : ∀ U : Finset V, U.Nonempty → ∃ u ∈ U, (U.filter (G.Adj u)).card < p)
    (S : Finset V) :
    ∃ c : V → Fin p, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨u, hu, hd⟩ := small S hs
      obtain ⟨f, hf⟩ := ih _ (erase_ssubset hu)
      obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
        (show ((S.filter (G.Adj u)).image f).card < (univ : Finset (Fin p)).card by
          rw [card_univ, Fintype.card_fin]
          exact card_image_le.trans_lt hd)
      have avoid (y : V) (hy : y ∈ S) (h : G.Adj u y) : a ≠ f y :=
        fun e => ha (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy,h⟩, e.symm⟩)
      refine ⟨fun y => if y = u then a else f y, ?_⟩
      intro x hx y hy h
      by_cases ex : x = u
      · subst x
        simpa [h.ne.symm] using avoid y hy h
      by_cases ey : y = u
      · subst y
        simpa [ex] using (avoid x hx h.symm).symm
      simpa [ex,ey] using hf x (mem_erase.mpr ⟨ex,hx⟩) y (mem_erase.mpr ⟨ey,hy⟩) h
    · exact ⟨fun _ => ⟨0,hp⟩, fun x hx => (hs ⟨x,hx⟩).elim⟩

end Density

section Peeling

variable {V : Type} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]

private def mass (A B : Finset V) : ℕ := ∑ x ∈ A, (B.filter (R x)).card

omit [DecidableEq V] in
private theorem transpose_mass (A B : Finset V) :
    mass R A B = ∑ y ∈ B, (A.filter (fun x => R x y)).card := by
  have cnt (S : Finset V) (p : V → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ x ∈ S, if p x then 1 else 0 := by
    simp
  simp only [mass, cnt]
  rw [Finset.sum_comm]

private theorem prune (a b : ℕ) (A B : Finset V)
    (h : b * A.card + a * B.card < mass R A B) :
    ∃ X Y : Finset V, X.Nonempty ∧ Y.Nonempty ∧
      (∀ x ∈ X, b < (Y.filter (R x)).card) ∧
      (∀ y ∈ Y, a < (X.filter (fun x => R x y)).card) := by
  by_cases hx : ∀ x ∈ A, b < (B.filter (R x)).card
  · by_cases hy : ∀ y ∈ B, a < (A.filter (fun x => R x y)).card
    · refine ⟨A, B, ?_, ?_, hx, hy⟩
      · by_contra! e
        simp [e, mass] at h
      · by_contra! e
        simp [e, mass] at h
    · push Not at hy
      obtain ⟨y, hy, hd⟩ := hy
      apply prune a b A (B.erase y)
      rw [transpose_mass] at h ⊢
      rw [← sum_erase_add _ _ hy] at h
      have e := card_erase_add_one hy
      have m := congrArg (a * ·) e
      rw [Nat.mul_add, Nat.mul_one] at m
      omega
  · push Not at hx
    obtain ⟨x, hx, hd⟩ := hx
    apply prune a b (A.erase x) B
    unfold mass at h ⊢
    rw [← sum_erase_add _ _ hx] at h
    have e := card_erase_add_one hx
    have m := congrArg (b * ·) e
    rw [Nat.mul_add, Nat.mul_one] at m
    omega
termination_by A.card + B.card
decreasing_by
  all_goals first | have := card_erase_lt_of_mem hy; omega | have := card_erase_lt_of_mem hx; omega

end Peeling

private theorem leaf {W : Type} [Fintype W] (G : SimpleGraph W)
    (hG : G.IsAcyclic) (U : Finset W) (hne : U.Nonempty) :
    ∃ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, G.Adj x y → G.Adj x z → y = z := by
  classical
  by_contra! h
  have grow (n : ℕ) : ∃ x y, ∃ p : G.Walk x y, p.IsPath ∧ p.length = n ∧ x ∈ U := by
    induction n with
    | zero =>
      obtain ⟨x,hx⟩ := hne
      exact ⟨x,x,.nil,by simp,rfl,hx⟩
    | succ n ih =>
      obtain ⟨x,y,p,hp,he,hx⟩ := ih
      obtain ⟨a,ha,b,hb,ea,eb,ne⟩ := h x hx
      have free : ∃ z ∈ U, G.Adj z x ∧ s(z,x) ∉ p.edges := by
        cases p with
        | nil => exact ⟨a,ha,ea.symm,by simp⟩
        | @cons _ t _ e q =>
          have nx := (Walk.cons_isPath_iff e q).mp hp |>.2
          have unused (z : W) (hz : z ≠ t) : s(z,x) ∉ (Walk.cons e q).edges := by
            rw [Walk.edges_cons, List.mem_cons, Sym2.eq_iff]
            rintro ((⟨h1,h2⟩|⟨hzt,_⟩)|hm)
            · exact hz (h1.trans h2)
            · exact hz hzt
            · exact nx (Walk.mem_support_of_mem_edges hm (by simp))
          by_cases ht : a = t
          · exact ⟨b,hb,eb.symm,unused b (by exact fun heq => ne (ht.trans heq.symm))⟩
          · exact ⟨a,ha,ea.symm,unused a ht⟩
      obtain ⟨z,hz,ez,hn⟩ := free
      exact ⟨z,y,.cons ez p,(hG.isPath_iff_isTrail _).mpr (hp.isTrail.cons ez hn),
        by rw [Walk.length_cons,he],hz⟩
  obtain ⟨_,_,_,hp,he,_⟩ := grow (Fintype.card W)
  exact (Nat.ne_of_lt hp.length_lt) he

section Extension

variable {k : ℕ} {V : Type} [DecidableEq V]

private def side (c : Fin k → Bool) (x : Fin k) :=
  univ.filter fun y => c y = c x

/-- Each already placed neighbor leaves enough choices to avoid the entire
previously used part of the new vertex's class. -/
private theorem place (G : SimpleGraph (Fin k)) (hg : G.IsAcyclic)
    (c : Fin k → Bool) (L : Fin k → Finset V)
    (P : Fin k → Fin k → V → V → Prop)
    (sym : ∀ x y u v, P x y u v → P y x v u)
    (size : ∀ x, (side c x).card ≤ (L x).card)
    (room : ∀ x y, G.Adj x y → ∀ v ∈ L y,
      ∃ F : Finset V, (side c x).card ≤ F.card ∧ ∀ u ∈ F, u ∈ L x ∧ P x y u v)
    (S : Finset (Fin k)) :
    ∃ f : Fin k → V, (∀ x ∈ S, f x ∈ L x) ∧
      (∀ x ∈ S, ∀ y ∈ S, c x = c y → f x = f y → x = y) ∧
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → P x y (f x) (f y) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨x,hx,uniq⟩ := leaf G hg S hS
      obtain ⟨f,hf,hi,he⟩ := ih _ (erase_ssubset hx)
      obtain ⟨F,hF,hgood⟩ : ∃ F : Finset V, (side c x).card ≤ F.card ∧
          ∀ u ∈ F, u ∈ L x ∧ ∀ y ∈ S, G.Adj x y → P x y u (f y) := by
        by_cases h : ∃ y ∈ S, G.Adj x y
        · obtain ⟨y,hy,ey⟩ := h
          obtain ⟨F,hF,ok⟩ := room x y ey (f y) (hf y (mem_erase.mpr ⟨ey.ne.symm,hy⟩))
          refine ⟨F,hF,fun u hu => ⟨(ok u hu).1,?_⟩⟩
          intro z hz ez
          rw [uniq z hz y hy ez ey]
          exact (ok u hu).2
        · exact ⟨L x,size x,fun u hu => ⟨hu,fun y hy e => (h ⟨y,hy,e⟩).elim⟩⟩
      have less : (((side c x).erase x).image f).card < F.card :=
        card_image_le.trans_lt ((card_erase_lt_of_mem (by simp [side])).trans_le hF)
      obtain ⟨u,hu,havoid⟩ := exists_mem_notMem_of_card_lt_card less
      have diff (y : Fin k) (hy : y ≠ x) (hc : c y = c x) : f y ≠ u :=
        fun e => havoid (mem_image.mpr ⟨y,mem_erase.mpr ⟨hy,by simp [side,hc]⟩,e⟩)
      refine ⟨fun y => if y = x then u else f y, ?_, ?_, ?_⟩
      · intro y hy
        dsimp only
        split
        · subst y
          exact (hgood u hu).1
        · exact hf y (mem_erase.mpr ⟨by assumption,hy⟩)
      · intro y hy z hz hc eq
        dsimp only at eq
        split at eq <;> split at eq
        · exact by grind
        · subst y
          exact (diff z (by assumption) hc.symm eq.symm).elim
        · subst z
          exact (diff y (by assumption) hc eq).elim
        · exact hi y (mem_erase.mpr ⟨by assumption,hy⟩) z (mem_erase.mpr ⟨by assumption,hz⟩) hc eq
      · intro y hy z hz e
        by_cases ey : y = x
        · subst y
          simpa [e.ne.symm] using (hgood u hu).2 z hz e
        by_cases ez : z = x
        · subst z
          simpa [ey] using sym _ _ _ _ ((hgood u hu).2 y hy e.symm)
        simpa [ey,ez] using he y (mem_erase.mpr ⟨ey,hy⟩) z (mem_erase.mpr ⟨ez,hz⟩) e
    · have empty := not_nonempty_iff_eq_empty.mp hS
      have pick (x : Fin k) : (L x).Nonempty :=
        card_pos.mp (lt_of_lt_of_le (card_pos.mpr ⟨x,by simp [side]⟩) (size x))
      exact ⟨fun x => (pick x).choose, by simp [empty]⟩

end Extension

private def arc {V : Type} (D : Digraph V) (x y : V) : Prop := x ≠ y ∧ D.Adj x y

open Classical in
private theorem core {k : ℕ} (hk : 4 ≤ k) {V : Type} [Fintype V] (D : Digraph V)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (a b : ℕ) (hab : a + b = k - 2) :
    ∃ X Y : Finset V, X.Nonempty ∧ Y.Nonempty ∧
      (∀ x ∈ X, b < (Y.filter (arc D x)).card) ∧
      (∀ y ∈ Y, a < (X.filter (fun x => arc D x y)).card) := by
  classical
  let G := fromRel D.Adj
  let p := 2*k-3
  obtain ⟨U,hU,hmin⟩ : ∃ U : Finset V, U.Nonempty ∧
      ∀ u ∈ U, p ≤ (U.filter (G.Adj u)).card := by
    by_contra! h
    obtain ⟨c,hc'⟩ := greedy G (by unfold p; omega : 0 < p) h univ
    have low : G.chromaticNumber ≤ (p : ℕ∞) :=
      chromaticNumber_le_iff_colorable.mpr
        ⟨Coloring.mk c (fun {x y} => hc' x (mem_univ _) y (mem_univ _))⟩
    have bad : 2*k-2 ≤ p := by exact_mod_cast hc.trans low
    unfold p at bad
    omega
  apply prune (arc D) a b U U
  have deg : p * U.card ≤ mass (arc D) U U + mass (arc D) U U := by
    conv_rhs => rhs; rw [transpose_mass]
    unfold mass
    have eq : p * U.card = ∑ _x ∈ U, p := by simp [mul_comm]
    rw [← sum_add_distrib, eq]
    apply sum_le_sum
    intro x hx
    refine (hmin x hx).trans ?_
    have sub : U.filter (G.Adj x) ⊆ U.filter (arc D x) ∪ U.filter (fun y => arc D y x) := by
      intro y hy
      obtain ⟨hy,e⟩ := mem_filter.mp hy
      obtain ⟨ne,h|h⟩ := (fromRel_adj _ _ _).mp e
      · exact mem_union_left _ (mem_filter.mpr ⟨hy,ne,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hy,ne.symm,h⟩)
    exact (card_le_card sub).trans (card_union_le _ _)
  have eq : p = b+a+(b+a)+1 := by unfold p; omega
  rw [eq, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.add_mul] at deg
  have := hU.card_pos
  omega

private def Alternates {k : ℕ} (T : Digraph (Fin k)) (c : Fin k → Bool) : Prop :=
  (∃ x, c x = true) ∧ (∃ x, c x = false) ∧
    ∀ x y, T.Adj x y → c x = true ∧ c y = false

private theorem map_parts {k : ℕ} (hk : 4 ≤ k) {V : Type} [Fintype V] (D : Digraph V)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (T : Digraph (Fin k)) (ht : IsOrientedTree T)
    (c : Fin k → Bool) (hc' : Alternates T c) :
    ∃ f : Fin k → V, (∀ x y, c x = c y → f x = f y → x = y) ∧
      ∀ x y, T.Adj x y → arc D (f x) (f y) := by
  classical
  obtain ⟨⟨s,hs⟩,⟨t,ht'⟩,col⟩ := hc'
  let A := univ.filter fun x => c x = true
  let B := univ.filter fun x => c x = false
  have ha : 0 < A.card := card_pos.mpr ⟨s,by simp [A,hs]⟩
  have hb : 0 < B.card := card_pos.mpr ⟨t,by simp [B,ht']⟩
  have tot : A.card + B.card = k := by
    simpa [A,B] using card_filter_add_card_filter_not
      (s := univ) (fun x => c x = true)
  obtain ⟨X,Y,⟨u,hu⟩,⟨v,hv⟩,outD,inD⟩ :=
    core hk D hc (A.card-1) (B.card-1) (by omega)
  let L := fun x => if c x = true then X else Y
  let P := fun x y i j => (T.Adj x y → arc D i j) ∧ (T.Adj y x → arc D j i)
  have size (x : Fin k) : (side c x).card ≤ (L x).card := by
    cases h : c x
    · have d := (outD u hu).trans_le (card_filter_le _ _)
      simpa [side,L,B,h] using (show B.card ≤ Y.card by omega)
    · have d := (inD v hv).trans_le (card_filter_le _ _)
      simpa [side,L,A,h] using (show A.card ≤ X.card by omega)
  have room (x y : Fin k) (e : (fromRel T.Adj).Adj x y) (w : V) (hw : w ∈ L y) :
      ∃ F : Finset V, (side c x).card ≤ F.card ∧ ∀ z ∈ F, z ∈ L x ∧ P x y z w := by
    rcases ((fromRel_adj _ _ _).mp e).2 with h | h
    · obtain ⟨ex,ey⟩ := col x y h
      have d := inD w (by simpa [L,ey] using hw)
      refine ⟨X.filter (fun z => arc D z w), ?_, ?_⟩
      · simpa [side,A,ex] using
          (show A.card ≤ (X.filter (fun z => arc D z w)).card by omega)
      · intro z hz
        obtain ⟨hz,ez⟩ := mem_filter.mp hz
        exact ⟨by simpa [L,ex] using hz,fun _ => ez,fun h' => (ht.1 x y h h').elim⟩
    · obtain ⟨ey,ex⟩ := col y x h
      have d := outD w (by simpa [L,ey] using hw)
      refine ⟨Y.filter (arc D w), ?_, ?_⟩
      · simpa [side,B,ex] using
          (show B.card ≤ (Y.filter (arc D w)).card by omega)
      · intro z hz
        obtain ⟨hz,ez⟩ := mem_filter.mp hz
        exact ⟨by simpa [L,ex] using hz,fun h' => (ht.1 y x h h').elim,fun _ => ez⟩
  obtain ⟨f,_,hi,he⟩ := place _ ht.2.isAcyclic c L P
    (fun _ _ _ _ h => ⟨h.2,h.1⟩) size room univ
  refine ⟨f,fun x y => hi x (mem_univ _) y (mem_univ _),?_⟩
  intro x y h
  have ne : x ≠ y := by
    rintro rfl
    exact ht.1 x x h h
  exact (he x (mem_univ _) y (mem_univ _) ((fromRel_adj _ _ _).mpr ⟨ne,Or.inl h⟩)).1 h

/-- Any two Boolean proper colorings of a connected graph induce the same
partition. Applied to the pullback, this detects a nonbipartite image. -/
private theorem overlap_obstruction {k : ℕ} {V : Type} {T : Digraph (Fin k)}
    (ht : IsOrientedTree T) {c : Fin k → Bool} (hc : Alternates T c)
    {f : Fin k → V} (e : ∃ x y, c x ≠ c y ∧ f x = f y) :
    ∀ d : V → Bool, ∃ x y, T.Adj x y ∧ d (f x) = d (f y) := by
  intro d
  by_contra! h
  have same (x y : Fin k) (p : (fromRel T.Adj).Walk x y) :
      c x = c y ↔ d (f x) = d (f y) := by
    induction p with
    | nil => simp
    | @cons i j l hij _ ih =>
      have pair : c i ≠ c j ∧ d (f i) ≠ d (f j) := by
        rcases ((fromRel_adj _ _ _).mp hij).2 with a | a
        · obtain ⟨hi,hj⟩ := hc.2.2 i j a
          exact ⟨by simp [hi,hj],h i j a⟩
        · obtain ⟨hj,hi⟩ := hc.2.2 j i a
          exact ⟨by simp [hi,hj],(h j i a).symm⟩
      have flip (a b z : Bool) (ne : a ≠ b) : a = z ↔ ¬ b = z := by
        cases a <;> cases b <;> cases z <;> simp_all
      rw [flip _ _ _ pair.1, flip _ _ _ pair.2, ih]
  obtain ⟨x,y,ne,eq⟩ := e
  obtain ⟨p⟩ := ht.2.connected.preconnected x y
  exact ne ((same x y p).mpr (congrArg d eq))

/-- Trees without a partition into sources and sinks. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
    (¬ ∃ c, Alternates T c) → ContainsSubdigraph D T

/-- Alternating trees whose two parts can be mapped injectively with
overlapping images and nonbipartite union of the mapped arcs. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
    ∀ c, Alternates T c → ∀ f : Fin k → V,
    (∀ x y, c x = c y → f x = f y → x = y) →
    (∀ x y, T.Adj x y → f x ≠ f y ∧ D.Adj (f x) (f y)) →
    (∃ x y, c x ≠ c y ∧ f x = f y) →
    (∀ d : V → Bool, ∃ x y, T.Adj x y ∧ d (f x) = d (f y)) → ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2.H2 := by
  intro mixed overlap k hk V _ D hc T ht
  by_cases h : ∃ c, Alternates T c
  · obtain ⟨c,hc'⟩ := h
    obtain ⟨f,hi,he⟩ := map_parts hk D hc T ht c hc'
    by_cases e : ∃ x y, c x ≠ c y ∧ f x = f y
    · exact overlap k hk V D hc T ht c hc' f hi he e (overlap_obstruction ht hc' e)
    refine ⟨f,?_,fun x y hxy => (he x y hxy).2⟩
    intro x y eq
    exact hi x y (by by_contra ne; exact e ⟨x,y,ne,eq⟩) eq
  · exact mixed k hk V D hc T ht h

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R2
