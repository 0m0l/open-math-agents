import OMAReductions.R_arxiv_1908_05879_R1
import Mathlib

/-!
# Local counting of forbidden landmark changes

Credit: @qtyan0721 with OpenAI Codex. Statement by @faddat, parent step
by @dynamicwebpaige. The chain counting idea is related to notes
#2901595 and #2932755. Here the tests are arbitrary vertex pairs.
No marked diameter, parity convention or prior horizontal reduction is used.

For a fixed test, take adjustable vertices with distinct larger distances
and unequal distances. A collision determines ALL these bits from the rest.
This applies even to candidates which turn some previously blank bits on.
Counting collisions for all subsets of a patch of marked vertices gives
a logarithmic bound on every set with at most one neutral position and
at most two occurrences of any larger distance, for each nonconstant test.

H1 is pure tree geometry, independent of markings. It asks for a cover
by at most 2L-3 such sets (maximal paths with no interior branching).
H2 retains only the short-record regime and the local counting inequalities.
-/
-- Credit: @qtyan0721
-- uses note #2901595
-- uses note #2932755

namespace OMA.R_arxiv_1908_05879_R1_H2_R2
open OMA.S_arxiv_1908_05879 Finset

/-- For a tree with L leaves, cover by at most 2L-3 paths. Only the
two numerical properties of distances on the paths are requested. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.IsTree → 1 < Fintype.card V →
    ∃ (m : ℕ) (C : Fin m → Finset V),
      m + 3 ≤ 2 * {v : V | (G.neighborSet v).ncard = 1}.ncard ∧
      (∀ w : V, ∃ i, w ∈ C i) ∧
      ∀ i (x y : V), (∃ w ∈ C i, G.dist x w ≠ G.dist y w) →
        ((C i).filter fun w => G.dist x w = G.dist y w).card ≤ 1 ∧
        ∀ d : ℕ, ((C i).filter fun w => max (G.dist x w) (G.dist y w) = d).card ≤ 2

/-- The numerical residual. The last condition applies to ANY marked patch
K. Each nonneutral pair can be given its own set of pivot positions. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsTree →
    ((∃ v : V, 4 ≤ (G.neighborSet v).ncard) ∨
      2 ≤ {v : V | 3 ≤ (G.neighborSet v).ncard}.ncard) →
    ∀ (W : Finset V), IsMResolving G W →
    (∃ k : ℕ, 2 ^ (k/2) ≤ Fintype.card V * (Fintype.card V - 1) + 1 ∧
      W.card ≤ (2 * {v : V | (G.neighborSet v).ncard = 1}.ncard - 3) * k) →
    (∀ (K : Finset V), K ⊆ W →
      ∀ J : V × V → Finset V, (∀ x y : V,
        J (x,y) ⊆ K ∧ (∀ w ∈ J (x,y), G.dist x w ≠ G.dist y w) ∧
        Set.InjOn (fun w => max (G.dist x w) (G.dist y w)) ↑(J (x,y))) →
      2 ^ K.card ≤ 1 + ∑ p ∈ (univ : Finset V).offDiag.filter
        (fun p => ∃ w ∈ K, G.dist p.1 w ≠ G.dist p.2 w), 2 ^ (K.card - (J p).card)) →
    W.card + G.diam ≤ Fintype.card V + 1 ∨
      ∃ U : Finset V, IsMResolving G U ∧ U.card < W.card

variable {V : Type} {G : SimpleGraph V} [DecidableEq V]

lemma remove_common {S T : Finset V} (sub : T ⊆ S) (x : V) :
    S.val.map (G.dist x) =
    (S \ T).val.map (G.dist x) + T.val.map (G.dist x) := by
  rw [← Multiset.map_add]
  have dec : (S \ T).val + T.val = S.val :=
    Multiset.sub_add_cancel (Finset.val_le_iff.mpr sub)
  rw [dec]

/-- Two disjoint differences giving the same balance in every bin cannot
have a strictly largest unequal endpoint. -/
lemma no_largest (x y : V) (A B : Finset V)
    (eq : A.val.map (G.dist x) + B.val.map (G.dist y) =
          A.val.map (G.dist y) + B.val.map (G.dist x))
    (w : V) (ha : w ∈ A) (hb : w ∉ B) (lt : G.dist y w < G.dist x w)
    (top : ∀ v ∈ A ∪ B, v ≠ w → max (G.dist x v) (G.dist y v) < G.dist x w) :
    False := by
  have h : G.dist x w ∈ A.val.map (G.dist x) + B.val.map (G.dist y) :=
    Multiset.mem_add.mpr (Or.inl (Multiset.mem_map.mpr ⟨w,ha,rfl⟩))
  rw [eq] at h
  rcases Multiset.mem_add.mp h with h|h
  · obtain ⟨v,hv,e⟩ := Multiset.mem_map.mp h
    by_cases a : v = w
    · subst v
      exact lt.ne e
    · exact (max_lt_iff.mp (top v (mem_union.mpr (.inl hv)) a)).2.ne e
  · obtain ⟨v,hv,e⟩ := Multiset.mem_map.mp h
    have n : v ≠ w := fun f => hb (f ▸ (show v ∈ B from hv))
    exact (max_lt_iff.mp (top v (mem_union.mpr (.inr hv)) n)).1.ne e

/-- Outside the pivot set, a partial word has at most one completion
that causes this test to collide. -/
theorem collision_inj (x y : V) (J : Finset V)
    (nz : ∀ w ∈ J, G.dist x w ≠ G.dist y w)
    (inj : Set.InjOn (fun w => max (G.dist x w) (G.dist y w)) ↑J)
    (S T : Finset V) (hS : S.val.map (G.dist x) = S.val.map (G.dist y))
    (hT : T.val.map (G.dist x) = T.val.map (G.dist y))
    (out : S \ J = T \ J) : S = T := by
  let U := S ∩ T
  let A := S \ U
  let B := T \ U
  have split : Disjoint A B := by
    simp [Finset.disjoint_left,A,B,U]
    grind
  have sub : A ∪ B ⊆ J := by
    intro w hw
    have e := Finset.ext_iff.mp out w
    simp only [A,B,U,mem_union,mem_sdiff,mem_inter] at hw e
    tauto
  rw [remove_common (G := G) (show U ⊆ S from inter_subset_left) x,
      remove_common (G := G) (show U ⊆ S from inter_subset_left) y] at hS
  rw [remove_common (G := G) (show U ⊆ T from inter_subset_right) x,
      remove_common (G := G) (show U ⊆ T from inter_subset_right) y] at hT
  have eq : A.val.map (G.dist x) + B.val.map (G.dist y) =
      A.val.map (G.dist y) + B.val.map (G.dist x) := by
    refine add_right_cancel (show _ + U.val.map (G.dist x) = _ + U.val.map (G.dist x) from ?_)
    dsimp only [A,B]
    rw [add_right_comm,hS,add_right_comm,add_assoc,← hT,← add_assoc]
  by_contra h
  have ne : (A ∪ B).Nonempty := by
    by_contra! e
    have := Finset.ext_iff.mp e
    apply h
    ext w
    specialize this w
    simp only [A,B,U,mem_union,mem_sdiff,mem_inter,notMem_empty] at this
    tauto
  obtain ⟨w,hw,hmax⟩ := exists_max_image (A ∪ B)
    (fun v => max (G.dist x v) (G.dist y v)) ne
  have top (v : V) (hv : v ∈ A ∪ B) (n : v ≠ w) :
      max (G.dist x v) (G.dist y v) < max (G.dist x w) (G.dist y w) :=
    lt_of_le_of_ne (hmax v hv) (fun e => n (inj (sub hv) (sub hw) e))
  have d := nz w (sub hw)
  rcases lt_or_gt_of_ne d with l|l
  · simp only [max_comm (G.dist x _),max_eq_left l.le] at top
    rcases mem_union.mp hw with a|b
    · exact no_largest y x A B eq.symm w a (disjoint_left.mp split a) l top
    · rw [union_comm] at top
      exact no_largest y x B A (by rw [add_comm,eq,add_comm]) w b
        (disjoint_left.mp split.symm b) l top
  · simp only [max_eq_left l.le] at top
    rcases mem_union.mp hw with a|b
    · exact no_largest x y A B eq w a (disjoint_left.mp split a) l top
    · rw [union_comm] at top
      exact no_largest x y B A (by rw [add_comm,← eq,add_comm]) w b
        (disjoint_left.mp split.symm b) l top


/-- Counting version, valid for an arbitrary family of candidate words,
including exchanges and insertions. Only tests in P need be considered. -/
theorem projection_count (F : Finset (Finset V)) (P : Finset (V × V))
    (J : V × V → Finset V)
    (tests : ∀ S ∈ F, ∃ p ∈ P, S.val.map (G.dist p.1) = S.val.map (G.dist p.2))
    (piv : ∀ p ∈ P, (∀ w ∈ J p, G.dist p.1 w ≠ G.dist p.2 w) ∧
        Set.InjOn (fun w => max (G.dist p.1 w) (G.dist p.2 w)) ↑(J p)) :
    F.card ≤ ∑ p ∈ P, (F.image (fun S => S \ J p)).card := by
  classical
  let B := fun p : V × V => F.filter (fun S =>
    S.val.map (G.dist p.1) = S.val.map (G.dist p.2))
  have sub : F ⊆ P.biUnion B := by
    intro S hS
    obtain ⟨p,hp,e⟩ := tests S hS
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hS,e⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  refine sum_le_sum fun p hp => ?_
  refine card_le_card_of_injOn (fun S => S \ J p) ?_ ?_
  · intro S h
    exact mem_image.mpr ⟨S,(mem_filter.mp h).1,rfl⟩
  · intro S hs T ht e
    exact collision_inj _ _ _ (piv p hp).1 (piv p hp).2 S T
      (mem_filter.mp hs).2 (mem_filter.mp ht).2 e

/-- Every proper subword of K in a minimum resolver must lose a test
which is nonneutral on K. A test with j pivots loses at most 2^(k-j)
subwords, regardless of how large the rest of the tree is. -/
theorem patch [Fintype V] (W : Finset V) (hw : IsMResolving G W)
    (least : ∀ S : Finset V, IsMResolving G S → W.card ≤ S.card)
    (K : Finset V) (sub : K ⊆ W) (J : V × V → Finset V)
    (piv : ∀ x y : V, J (x,y) ⊆ K ∧ (∀ w ∈ J (x,y), G.dist x w ≠ G.dist y w) ∧
       Set.InjOn (fun w => max (G.dist x w) (G.dist y w)) ↑(J (x,y))) :
    2 ^ K.card ≤ 1 + ∑ p ∈ (univ : Finset V).offDiag.filter
      (fun p => ∃ w ∈ K, G.dist p.1 w ≠ G.dist p.2 w), 2 ^ (K.card - (J p).card) := by
  classical
  let P := (univ : Finset V).offDiag.filter
    (fun p => ∃ w ∈ K, G.dist p.1 w ≠ G.dist p.2 w)
  let F := (K.powerset.erase K).image (fun U => W \ K ∪ U)
  have fs : F.card + 1 = 2 ^ K.card := by
    have h : Set.InjOn (fun U => W \ K ∪ U) ↑(K.powerset.erase K) := by
      intro S hs T ht e
      have a := mem_powerset.mp (mem_erase.mp hs).2
      have b := mem_powerset.mp (mem_erase.mp ht).2
      ext z
      have i := Finset.ext_iff.mp e z
      simp only [mem_union,mem_sdiff] at i
      exact ⟨fun zS => (i.mp (.inr zS)).resolve_left (fun t => t.2 (a zS)),
        fun zT => (i.mpr (.inr zT)).resolve_left (fun t => t.2 (b zT))⟩
    unfold F
    rw [card_image_of_injOn h,card_erase_add_one (mem_powerset.mpr (Subset.rfl : K ⊆ K)),card_powerset]
  have bad : ∀ S ∈ F, ∃ p ∈ P, S.val.map (G.dist p.1) = S.val.map (G.dist p.2) := by
    intro S hS
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hS
    have un := (mem_erase.mp hU).1
    have uk := mem_powerset.mp (mem_erase.mp hU).2
    let S := W \ K ∪ U
    have sw : S ⊆ W := union_subset sdiff_subset (uk.trans sub)
    have lt : S ⊂ W := by
      refine ⟨sw,fun h => un (Subset.antisymm uk ?_)⟩
      intro w hw'
      exact (mem_union.mp (h (sub hw'))).resolve_left (fun t => (mem_sdiff.mp t).2 hw')
    have nr : ¬ IsMResolving G S := fun s => (card_lt_card lt).not_ge (least _ s)
    unfold IsMResolving at nr
    push Not at nr
    obtain ⟨x,y,ne,e⟩ := nr
    refine ⟨(x,y),mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,ne⟩,?_⟩,e⟩
    by_contra! nn
    have common : (W \ S).val.map (G.dist x) = (W \ S).val.map (G.dist y) := by
      refine Multiset.map_congr rfl fun z hz => nn z ?_
      have d := mem_sdiff.mp (show z ∈ W \ S from hz)
      exact Classical.byContradiction fun n => d.2 (mem_union.mpr (.inl (mem_sdiff.mpr ⟨d.1,n⟩)))
    apply hw x y ne
    rw [remove_common (G := G) sw x,remove_common (G := G) sw y,e,common]
  rw [← fs,add_comm]
  refine Nat.add_le_add_left ?_ 1
  apply (projection_count F P J bad (fun p _ => (piv p.1 p.2).2)).trans
  refine sum_le_sum fun p _ => ?_
  have upper : F.image (fun S => S \ J p) ⊆
      (K \ J p).powerset.image (fun R => ((W \ K) \ J p) ∪ R) := by
    intro S h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp h
    obtain ⟨U,hU,rfl⟩ := mem_image.mp hT
    refine mem_image.mpr ⟨U \ J p,mem_powerset.mpr
      (sdiff_subset_sdiff (mem_powerset.mp (mem_erase.mp hU).2) (Subset.rfl)),?_⟩
    ext v
    simp only [mem_sdiff,mem_union]
    tauto
  apply (card_le_card upper).trans
  apply card_image_le.trans
  rw [card_powerset,card_sdiff_of_subset (piv p.1 p.2).1]


/-- Extract one column per occupied nonneutral bin. -/
lemma pivots (K : Finset V) (x y : V)
    (bound : (∃ w ∈ K, G.dist x w ≠ G.dist y w) →
      (K.filter fun w => G.dist x w = G.dist y w).card ≤ 1 ∧
      ∀ d : ℕ, (K.filter fun w => max (G.dist x w) (G.dist y w) = d).card ≤ 2) :
    ∃ J : Finset V, (J ⊆ K ∧ (∀ w ∈ J, G.dist x w ≠ G.dist y w) ∧
       Set.InjOn (fun w => max (G.dist x w) (G.dist y w)) ↑J) ∧
      ((∃ w ∈ K, G.dist x w ≠ G.dist y w) → K.card / 2 ≤ J.card) := by
  classical
  let f := fun w => max (G.dist x w) (G.dist y w)
  let A := K.filter (fun w => G.dist x w ≠ G.dist y w)
  let I := A.image f
  have pick (d : ↥I) : ∃ w ∈ A, f w = d.val := mem_image.mp d.property
  choose g hg he using pick
  let J := I.attach.image g
  have jp (w : V) (hw : w ∈ J) : w ∈ A := by
    obtain ⟨d,_,rfl⟩ := mem_image.mp hw
    exact hg d
  refine ⟨J,⟨fun w h => (mem_filter.mp (jp w h)).1,
    fun w h => (mem_filter.mp (jp w h)).2,?_⟩,?_⟩
  · intro w hw v hv e
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    exact congrArg g (Subtype.ext ((he a).symm.trans (e.trans (he b))))
  · intro live
    obtain ⟨rare,two⟩ := bound live
    have ic : I.card ≤ J.card := by
      have h : I ⊆ J.image f := by
        intro d hd
        exact mem_image.mpr ⟨g ⟨d,hd⟩,mem_image.mpr
          ⟨⟨d,hd⟩,mem_attach _ _,rfl⟩,he ⟨d,hd⟩⟩
      exact (card_le_card h).trans card_image_le
    have ac : A.card ≤ 2 * I.card := by
      apply card_le_mul_card_image_of_maps_to (f := f) (fun a ha => mem_image_of_mem f ha)
      intro d _
      apply le_trans _ (two d)
      exact card_le_card fun v hv => mem_filter.mpr
        ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
    have cover : K ⊆ A ∪ K.filter (fun w => G.dist x w = G.dist y w) := by
      intro v hv
      by_cases e : G.dist x v = G.dist y v
      · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hv,e⟩))
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hv,e⟩))
    have total := (card_le_card cover).trans (card_union_le _ _)
    omega

/-- Local sparsity on a strip. No decomposition or tree hypothesis is
needed for the estimate itself. -/
theorem strip [Fintype V] (W : Finset V) (hw : IsMResolving G W)
    (least : ∀ S : Finset V, IsMResolving G S → W.card ≤ S.card)
    (C : Finset V)
    (shape : ∀ x y : V, (∃ w ∈ C, G.dist x w ≠ G.dist y w) →
      (C.filter fun w => G.dist x w = G.dist y w).card ≤ 1 ∧
      ∀ d : ℕ, (C.filter fun w => max (G.dist x w) (G.dist y w) = d).card ≤ 2) :
    2 ^ ((W ∩ C).card / 2) ≤ Fintype.card V * (Fintype.card V - 1) + 1 := by
  classical
  let K := W ∩ C
  have shape' (x y : V) (e : ∃ w ∈ K, G.dist x w ≠ G.dist y w) :
      (K.filter fun w => G.dist x w = G.dist y w).card ≤ 1 ∧
      ∀ d : ℕ, (K.filter fun w => max (G.dist x w) (G.dist y w) = d).card ≤ 2 := by
    obtain ⟨w,hw',n⟩ := e
    obtain ⟨rare,two⟩ := shape x y ⟨w,(mem_inter.mp hw').2,n⟩
    exact ⟨(card_le_card (filter_subset_filter _ (show K ⊆ C from inter_subset_right))).trans rare,
      fun d => (card_le_card (filter_subset_filter _ (show K ⊆ C from inter_subset_right))).trans (two d)⟩
  choose J ok big using fun x y => pivots K x y (shape' x y)
  let P := (univ : Finset V).offDiag.filter
    (fun p => ∃ w ∈ K, G.dist p.1 w ≠ G.dist p.2 w)
  have bound := patch W hw least K inter_subset_left (fun p => J p.1 p.2) ok
  let N := Fintype.card V
  let a := K.card / 2
  let b := K.card - a
  have pc : P.card ≤ N * (N-1) := by
    apply (card_filter_le _ _).trans
    rw [offDiag_card,card_univ,Nat.mul_sub,Nat.mul_one]
  have estimate : ∑ p ∈ P, 2 ^ (K.card - (J p.1 p.2).card) ≤ N * (N-1) * 2 ^ b := by
    calc
      _ ≤ ∑ _p ∈ P, 2 ^ b := by
        refine sum_le_sum fun p hp => Nat.pow_le_pow_right (by decide) ?_
        exact Nat.sub_le_sub_left (big p.1 p.2 (mem_filter.mp hp).2) _
      _ = P.card * 2 ^ b := by rw [sum_const,smul_eq_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ pc
  have bp : 0 < 2 ^ b := Nat.pow_pos (by decide)
  apply Nat.le_of_mul_le_mul_right _ bp
  change 2 ^ a * 2 ^ b ≤ (N * (N-1) + 1) * 2 ^ b
  have ab : a + b = K.card := Nat.add_sub_of_le (Nat.div_le_self _ _)
  rw [← pow_add,ab,Nat.add_mul,one_mul]
  exact bound.trans ((Nat.add_le_add bp estimate).trans (le_of_eq (Nat.add_comm _ _)))


theorem main : H1 → H2 → OMA.R_arxiv_1908_05879_R1.H2 := by
  classical
  intro geometry short T inst G tr branch initial
  let F := (univ : Finset (Finset T)).filter fun U => IsMResolving G U
  have mem (U : Finset T) : U ∈ F ↔ IsMResolving G U := by simp [F]
  obtain ⟨S,hS⟩ := initial
  obtain ⟨W,hW,lo⟩ := F.exists_min_image Finset.card ⟨S,(mem S).mpr hS⟩
  have hw := (mem W).mp hW
  have least (U : Finset T) (h : IsMResolving G U) := lo U ((mem U).mpr h)
  have n : 1 < Fintype.card T := by
    rw [← Nat.card_eq_fintype_card]
    rcases branch with ⟨v,hv⟩|h
    · have := Set.ncard_le_card (G.neighborSet v)
      omega
    · exact h.trans (Set.ncard_le_card _)
  obtain ⟨m,C,mc,cov,shape⟩ := geometry T G tr n
  have ex : (univ : Finset (Fin m)).Nonempty := by
    obtain ⟨v⟩ := tr.connected.nonempty
    obtain ⟨i,_⟩ := cov v
    exact ⟨i,mem_univ _⟩
  obtain ⟨i,_,greatest⟩ := univ.exists_max_image (fun i => (W ∩ C i).card) ex
  let k := (W ∩ C i).card
  have key := strip W hw least (C i) (shape i)
  have sub : W ⊆ univ.biUnion (fun j => W ∩ C j) := by
    intro v hv
    obtain ⟨j,hj⟩ := cov v
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_inter.mpr ⟨hv,hj⟩⟩
  have count : W.card ≤ m * k := by
    apply (card_le_card sub).trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _j : Fin m, k := sum_le_sum greatest
      _ = m * k := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have cap := count.trans (Nat.mul_le_mul_right k (Nat.le_sub_of_add_le mc))
  rcases short T G tr branch W hw ⟨k,key,cap⟩ (patch W hw least) with h|⟨U,hu,b⟩
  · exact ⟨W,hw,h⟩
  · exact (b.not_ge (least U hu)).elim

end OMA.R_arxiv_1908_05879_R1_H2_R2
