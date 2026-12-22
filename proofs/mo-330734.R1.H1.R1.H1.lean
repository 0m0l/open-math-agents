import OMAReductions.R_mo_330734_R1_H1_R1
import Mathlib

/- Credit: Astra 6.3 Medium.
   Source: https://mathoverflow.net/questions/330734
   For m=3 use two inequivalent pentagon colorings when there are
   at most three nonedges. For m=4 and m=5 use balanced colorings
   combined with triple packing. The key local obstruction is that
   a vertex involved only in the triples from its own neighbor pairs
   has a closed neighborhood with no outgoing edges. This rules out
   exceptional supports of size m, and counting missing pairs bounds
   the number of larger exceptions by one.
   The general balanced-color and triple-packing lemmas are shared
   with my companion proof mo-330734.R1.H1.R1.H2. -/

open Finset SimpleGraph OMA.S_mo_330734
open scoped Classical

private lemma linears {α : Type} [DecidableEq α] (U : Finset α)
    (F : Finset (Finset α)) (m : ℕ) (hm : 2 ≤ m)
    (h : ∀ E ∈ F, E ⊆ U ∧ m ≤ E.card)
    (lin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) :
    F.card * m ≤ U.card * ((U.card-1)/(m-1)) := by
  have bound (x) (hx : x ∈ U) :
      (F.filter (x ∈ ·)).card ≤ (U.card-1)/(m-1) := by
    let H := F.filter (x ∈ ·)
    have dis : (H : Set (Finset α)).PairwiseDisjoint (fun E => E.erase x) := by
      intro E hE D hD ne
      obtain ⟨e,xe⟩ := mem_filter.mp hE
      obtain ⟨d,xd⟩ := mem_filter.mp hD
      refine disjoint_left.mpr fun a ha hd => (mem_erase.mp ha).1 ?_
      exact card_le_one.mp (lin E e D d ne) a
        (mem_inter.mpr ⟨mem_of_mem_erase ha,mem_of_mem_erase hd⟩) x (mem_inter.mpr ⟨xe,xd⟩)
    have sub : (H.biUnion fun E => E.erase x) ⊆ U.erase x := by
      intro y hy
      obtain ⟨E,he,hy⟩ := mem_biUnion.mp hy
      exact mem_erase.mpr ⟨(mem_erase.mp hy).1,(h E (mem_filter.mp he).1).1 (mem_of_mem_erase hy)⟩
    apply (Nat.le_div_iff_mul_le (by omega : 0 < m-1)).mpr
    rw [← card_erase_of_mem hx]
    refine le_trans ?_ (card_le_card sub)
    rw [card_biUnion dis, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun E he => ?_
    rw [card_erase_of_mem (mem_filter.mp he).2]
    exact Nat.sub_le_sub_right (h E (mem_filter.mp he).1).2 _
  have dbl : (∑ E ∈ F, E.card) = ∑ x ∈ U, (F.filter (x ∈ ·)).card := by
    conv_rhs => simp only [card_eq_sum_ones,sum_filter]
    rw [sum_comm (s := U)]
    refine sum_congr rfl fun E he => ?_
    rw [sum_ite_mem,inter_eq_right.mpr (h E he).1,sum_const,smul_eq_mul,mul_one]
  rw [← smul_eq_mul,← sum_const,← smul_eq_mul,← sum_const]
  exact (sum_le_sum fun E he => (h E he).2).trans (dbl ▸ sum_le_sum bound)

private lemma randColor {α : Type} [DecidableEq α] (U : Finset α)
    (F : Finset (Finset α)) (m k : ℕ)
    (h : ∀ E ∈ F, E ⊆ U ∧ m ≤ E.card) (hk : m ≤ k) (hku : k+m ≤ U.card)
    (bound : F.card * (k.choose m + (U.card-k).choose m) < U.card.choose m) :
    ∃ c : α → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y := by
  let bad (E : Finset α) :=
    (U \ E).powersetCard k ∪ (((U \ E).powersetCard (k-m)).image fun A => A ∪ E)
  choose B hb hc using fun E (he : E ∈ F) => exists_subset_card_eq (h E he).2
  let T := F.attach.biUnion fun E => bad (B E E.property)
  have cap : T.card ≤ F.card * ((U.card-m).choose k + (U.card-m).choose (k-m)) := by
    refine card_biUnion_le.trans ?_
    conv_rhs => lhs; rw [← card_attach]
    rw [← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun E he => ?_
    have sub := (hb E E.property).trans (h E E.property).1
    exact (card_union_le _ _).trans (Nat.add_le_add
      (by rw [card_powersetCard, card_sdiff_of_subset sub,hc])
      (card_image_le.trans (by rw [card_powersetCard, card_sdiff_of_subset sub,hc])))
  have enough : T.card < (U.powersetCard k).card := by
    rw [card_powersetCard]
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (U.card.choose m))
    refine (Nat.mul_le_mul_right _ cap).trans_lt ?_
    have first := Nat.choose_mul (n := U.card) (k := k) hk
    have second := Nat.choose_mul (n := U.card) (k := U.card-k) (show m ≤ U.card-k by omega)
    rw [Nat.choose_symm (show k ≤ U.card by omega),
      show U.card-k-m = U.card-m-k by omega,
      Nat.choose_symm (show k ≤ U.card-m by omega)] at second
    rw [Nat.mul_assoc, Nat.add_mul, Nat.mul_comm _ (U.card.choose m),
      ← second, Nat.mul_comm _ (U.card.choose m), ← first]
    exact (show F.card * (U.card.choose k * (U.card-k).choose m + U.card.choose k * k.choose m) =
        F.card * (k.choose m+(U.card-k).choose m) * U.card.choose k by ring).trans_lt
        ((Nat.mul_lt_mul_of_pos_right bound (Nat.choose_pos (by omega))).trans_eq (Nat.mul_comm ..))
  obtain ⟨A,hA,ht⟩ := exists_mem_notMem_of_card_lt_card enough
  obtain ⟨au,ac⟩ := mem_powersetCard.mp hA
  refine ⟨fun x => decide (x ∈ A),fun E he => ?_⟩
  let D := B E he
  have nh : A ∉ bad D := fun ha => ht (mem_biUnion.mpr ⟨⟨E,he⟩,mem_attach ..,ha⟩)
  have meet : ∃ x ∈ D, x ∈ A := by
    by_contra! no
    exact nh (mem_union_left _ (mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr
      ⟨au hx,fun hD => no x hD hx⟩,ac⟩))
  have miss : ∃ x ∈ D, x ∉ A := by
    by_contra! no
    have da : D ⊆ A := fun x hx => no x hx
    refine nh (mem_union_right _ (mem_image.mpr ⟨A \ D,mem_powersetCard.mpr ⟨?_,?_⟩,sdiff_union_of_subset da⟩))
    · exact sdiff_subset_sdiff au (Subset.refl _)
    · rw [card_sdiff_of_subset da,ac,show D.card=m from hc E he]
  obtain ⟨x,hx,xA⟩ := meet
  obtain ⟨y,hy,yA⟩ := miss
  exact ⟨x,hb E he hx,y,hb E he hy,by simp [xA,yA]⟩

section
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def nbr (S : Finset V) (x : V) := S.filter (G.Adj x)

private lemma edgeSub (S : Finset V) : inducedEdges G S ⊆ G.edgeFinset := filter_subset ..

private lemma incCard (S : Finset V) {x : V} (hx : x ∈ S) :
    ((inducedEdges G S).filter (x ∈ ·)).card = (nbr G S x).card := by
  symm
  refine card_bij (fun y _ => s(x,y)) ?_ ?_ ?_
  · intro y hy
    obtain ⟨ys,adj⟩ := mem_filter.mp hy
    simp [inducedEdges,adj,Sym2.mem_iff,hx,ys]
  · intro a ha b hb hab
    simp at hab; grind
  · intro e he
    obtain ⟨⟨edge,sub⟩,mem⟩ := (show (e ∈ G.edgeFinset ∧ ∀ v ∈ e, v ∈ S) ∧ x ∈ e by
      simpa only [inducedEdges,mem_filter] using he)
    obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp mem
    exact ⟨y,mem_filter.mpr ⟨sub y (by simp),mem_edgeFinset.mp edge⟩,rfl⟩

private lemma degSum (S : Finset V) :
    ∑ x ∈ S, (nbr G S x).card = 2 * (inducedEdges G S).card := by
  calc
    _ = ∑ x ∈ S, ((inducedEdges G S).filter (x ∈ ·)).card :=
      sum_congr rfl fun _ hx => (incCard G S hx).symm
    _ = ∑ e ∈ inducedEdges G S, (S.filter (· ∈ e)).card := by
      simp only [card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    _ = _ := by
      rw [mul_comm,← smul_eq_mul,← sum_const]
      refine sum_congr rfl fun e he => ?_
      obtain ⟨edge,sub⟩ := mem_filter.mp he
      have eq : S.filter (· ∈ e) = e.toFinset := by
        ext a
        exact mem_filter.trans ((and_iff_right_of_imp (sub a)).trans Sym2.mem_toFinset.symm)
      rw [eq]
      exact e.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp edge))

private lemma edgeCover (S U : Finset V) :
    (inducedEdges G S).card ≤ (inducedEdges G (S ∩ U)).card +
        ∑ x ∈ S \ U, (nbr G S x).card := by
  let B (x : V) := (inducedEdges G S).filter (x ∈ ·)
  have sub : inducedEdges G S ⊆ (inducedEdges G (S ∩ U)) ∪ ((S \ U).biUnion B) := by
    intro e he
    by_cases h : ∀ v ∈ e, v ∈ U
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp he).1,fun v hv =>
        mem_inter.mpr ⟨(mem_filter.mp he).2 v hv,h v hv⟩⟩)
    push Not at h
    obtain ⟨x,xe,xu⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨(mem_filter.mp he).2 x xe,xu⟩,
      mem_filter.mpr ⟨he,xe⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum fun x hx => (incCard G S (mem_sdiff.mp hx).1).le)) _))

private def tri (S : Finset V) :=
  (S.powersetCard 3).filter fun T => 2 ≤ (inducedEdges G T).card

private lemma triN (S : Finset V) {x : V} (hx : x ∈ S) :
    (nbr G S x).card.choose 2 ≤ ((tri G S).filter (x ∈ ·)).card := by
  rw [← card_powersetCard]
  have xn (p) (hp : p ∈ (nbr G S x).powersetCard 2) : x ∉ p := by
    exact fun h => ((mem_filter.mp ((mem_powersetCard.mp hp).1 h)).2 : G.Adj x x).ne rfl
  refine card_le_card_of_injOn (insert x) ?_ ?_
  · intro p hp
    obtain ⟨sub,cp⟩ := mem_powersetCard.mp hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hx (sub.trans (filter_subset ..)),by rw [card_insert_of_notMem (xn p hp),cp]⟩,?_⟩,
      mem_insert_self ..⟩
    have inc : p ⊆ nbr G (insert x p) x :=
      fun y hy => mem_filter.mpr ⟨mem_insert_of_mem hy,(mem_filter.mp (sub hy)).2⟩
    exact cp.ge.trans ((card_le_card inc).trans ((incCard G _ (mem_insert_self ..)).ge.trans
      (card_filter_le ..)))
  · intro p hp q hq eq
    simpa [xn p hp,xn q hq] using congrArg (fun z : Finset V => z.erase x) eq

private lemma monotoneE {S U : Finset V} (h : S ⊆ U) :
    inducedEdges G S ⊆ inducedEdges G U := by
  intro e he
  exact mem_filter.mpr ⟨(mem_filter.mp he).1,fun v hv => h ((mem_filter.mp he).2 v hv)⟩

private def holes (S : Finset V) := inducedEdges (⊤ : SimpleGraph V) S \ G.edgeFinset

private lemma holeCount (S : Finset V) :
    (holes G S).card + (inducedEdges G S).card = S.card.choose 2 := by
  have incl : inducedEdges G S ⊆ inducedEdges (⊤ : SimpleGraph V) S := by
    intro e he
    exact mem_filter.mpr ⟨mem_edgeFinset.mpr (edgeSet_mono (le_top : G ≤ ⊤)
      (mem_edgeFinset.mp (mem_filter.mp he).1)),(mem_filter.mp he).2⟩
  have eq : holes G S = inducedEdges (⊤ : SimpleGraph V) S \ inducedEdges G S := by
    ext e
    simp only [holes,inducedEdges,mem_sdiff,mem_filter]
    tauto
  rw [eq,card_sdiff_of_subset incl,Nat.sub_add_cancel (card_le_card incl)]
  have hs := degSum (⊤ : SimpleGraph V) S
  have hn : ∑ x ∈ S, (nbr (⊤ : SimpleGraph V) S x).card = S.card * (S.card-1) := by
    rw [← smul_eq_mul,← sum_const]
    refine sum_congr rfl fun x hx => ?_
    have hx' : nbr (⊤ : SimpleGraph V) S x = S.erase x := by
      ext y; simp [nbr, and_comm,ne_comm]
    rw [hx',card_erase_of_mem hx]
  rw [Nat.choose_two_right,← hn,hs]; omega

private lemma holesMono {S U : Finset V} (h : S ⊆ U) : holes G S ⊆ holes G U :=
  sdiff_subset_sdiff (monotoneE _ h) (Subset.refl _)

private lemma triCap (S : Finset V) (bad : (tri G S).card ≤ 3) (x) (hx : x ∈ S) :
    (nbr G S x).card ≤ 3 := by
  by_contra! h
  exact (by decide : ¬Nat.choose 4 2 ≤ 3)
    ((Nat.choose_le_choose 2 h).trans ((triN G S hx).trans ((card_filter_le ..).trans bad)))

private lemma closedN (S : Finset V) (x) (hx : x ∈ S)
    (sat : ((tri G S).filter (x ∈ ·)).card ≤ (nbr G S x).card.choose 2) :
    ∀ y ∈ nbr G S x, nbr G S y ⊆ insert x (nbr G S x) := by
  let P := (nbr G S x).powersetCard 2
  have xn (p) (hp : p ∈ P) : x ∉ p :=
    fun h => ((mem_filter.mp ((mem_powersetCard.mp hp).1 h)).2 : G.Adj x x).ne rfl
  have incl : P.image (insert x) ⊆ (tri G S).filter (x ∈ ·) := by
    intro T ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨sub,cp⟩ := mem_powersetCard.mp hp
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hx (sub.trans (filter_subset ..)),by rw [card_insert_of_notMem (xn p hp),cp]⟩,?_⟩,
      mem_insert_self ..⟩
    have inc : p ⊆ nbr G (insert x p) x :=
      fun y hy => mem_filter.mpr ⟨mem_insert_of_mem hy,(mem_filter.mp (sub hy)).2⟩
    exact cp.ge.trans ((card_le_card inc).trans ((incCard G _ (mem_insert_self ..)).ge.trans
      (card_filter_le ..)))
  have eq := eq_of_subset_of_card_le incl (by
    rw [card_image_of_injOn,show P = (nbr G S x).powersetCard 2 from rfl,card_powersetCard]
    · exact sat
    · intro p hp q hq he
      simpa [xn p hp,xn q hq] using congrArg (fun z : Finset V => z.erase x) he)
  intro y hy z hz
  obtain ⟨ys,xy⟩ := mem_filter.mp hy
  obtain ⟨zs,yz⟩ := mem_filter.mp hz
  by_cases zx : z = x
  · simp [zx]
  have c : ({x,y,z} : Finset V).card = 3 := by simp [xy.ne,yz.ne,Ne.symm zx]
  have m : {x,y,z} ∈ (tri G S).filter (x ∈ ·) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨by intro a ha; simp at ha; grind,c⟩,?_⟩,by simp⟩
    have sub : ({x,z} : Finset V) ⊆ nbr G {x,y,z} y := by
      intro a ha; simp at ha; rcases ha with rfl|rfl <;> simp [nbr,xy.symm,yz]
    have i := incCard G ({x,y,z} : Finset V) (show y ∈ ({x,y,z} : Finset V) by simp)
    have b := (card_le_card sub).trans (i.ge.trans (card_filter_le ..))
    simpa [Ne.symm zx] using b
  rw [← eq] at m
  obtain ⟨p,hp,hq⟩ := mem_image.mp m
  have hzp : z ∈ insert x p := by rw [hq]; simp
  exact insert_subset (mem_insert_self ..)
    ((mem_powersetCard.mp hp).1.trans (subset_insert ..)) hzp

private lemma triSmall (S : Finset V) (sz : S.card = 4 ∨ S.card = 5)
    (many : S.card ≤ (inducedEdges G S).card) (bad : (tri G S).card + 2 ≤ S.card) :
    False := by
  have hi : (tri G S).card ≤ 3 := by omega
  by_cases high : ∃ x ∈ S, (nbr G S x).card = 3
  · obtain ⟨x,hx,dx⟩ := high
    have sat : ((tri G S).filter (x ∈ ·)).card ≤ (nbr G S x).card.choose 2 :=
      (card_filter_le ..).trans (hi.trans (by rw [dx]; decide))
    let N := nbr G S x
    have sub : N ⊆ S := filter_subset ..
    have nN : x ∉ N := by simp [N,nbr]
    have nx := triN G S hx
    rw [dx] at nx
    have eq := eq_of_subset_of_card_le (filter_subset ..) (hi.trans nx)
    have nc : N.card = 3 := dx
    have eN : (inducedEdges G N).card ≤ 1 := by
      by_contra! e
      have nt : N ∈ tri G S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub,nc⟩,e⟩
      rw [← eq] at nt
      exact nN (mem_filter.mp nt).2
    have c := closedN G S x hx sat
    have outside (z) (hz : z ∈ S \ N) (ne : z ≠ x) : (nbr G S z).card = 0 := by
      have hm : x ∉ N := nN
      have out : z ∈ S \ insert x N := mem_sdiff.mpr
        ⟨(mem_sdiff.mp hz).1,by simp [ne,(mem_sdiff.mp hz).2]⟩
      have lone : (S \ insert x N).card ≤ 1 := by
        rw [card_sdiff_of_subset (insert_subset hx sub),card_insert_of_notMem hm,nc];omega
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr fun w hw => ?_
      obtain ⟨ws,zw⟩ := mem_filter.mp hw
      by_cases wn : w ∈ insert x N
      · rcases mem_insert.mp wn with rfl|win
        · exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,zw.symm⟩)
        · exact (mem_sdiff.mp out).2 (c w win (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,zw.symm⟩))
      exact zw.ne (card_le_one.mp lone z out w (mem_sdiff.mpr ⟨ws,wn⟩))
    have cover := edgeCover G S N
    rw [inter_eq_right.mpr sub, sum_eq_single_of_mem x (mem_sdiff.mpr ⟨hx,nN⟩) outside,dx] at cover
    have : 3 ≤ (tri G S).card := nx.trans (card_filter_le ..)
    omega
  push Not at high
  have low (x) (hx : x ∈ S) : (nbr G S x).card ≤ 2 := by
    have := triCap G S hi x hx; specialize high x hx; omega
  have all (x) (hx : x ∈ S) : (nbr G S x).card = 2 := by
    by_contra ne
    have lt := sum_lt_sum low ⟨x,hx,lt_of_le_of_ne (low x hx) ne⟩
    rw [degSum,sum_const,smul_eq_mul] at lt
    omega
  have ex : ∃ x ∈ S, ((tri G S).filter (x ∈ ·)).card ≤ 1 := by
    by_contra! no
    have h := sum_le_sum fun x (hx : x ∈ S) =>
      (show 2 ≤ ((tri G S).filter (x ∈ ·)).card from no x hx)
    have swap : ∑ x ∈ S, ((tri G S).filter (x ∈ ·)).card = ∑ T ∈ tri G S, T.card := by
      conv_lhs => simp only [card_eq_sum_ones,sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun T ht => ?_
      rw [sum_ite_mem,inter_eq_right.mpr (mem_powersetCard.mp (mem_filter.mp ht).1).1,
        sum_const,smul_eq_mul,mul_one]
    rw [swap,sum_const,smul_eq_mul,sum_congr rfl (fun T (ht : T ∈ tri G S) =>
      (mem_powersetCard.mp (mem_filter.mp ht).1).2),sum_const,smul_eq_mul] at h
    omega
  obtain ⟨x,hx,hg⟩ := ex
  have c := closedN G S x hx (by rw [all x hx]; exact hg)
  let N := insert x (nbr G S x)
  have sub : N ⊆ S := insert_subset hx (filter_subset ..)
  have nc : N.card = 3 := by
    unfold N
    rw [card_insert_of_notMem (by simp [nbr]),all x hx]
  have cc := card_sdiff_of_subset sub
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (S \ N).card by omega)
  have zs := (mem_sdiff.mp hz).1
  have inc : insert z (nbr G S z) ⊆ S \ N := by
    refine insert_subset hz fun w hw => ?_
    obtain ⟨ws,zw⟩ := mem_filter.mp hw
    refine mem_sdiff.mpr ⟨ws,fun h => (mem_sdiff.mp hz).2 ?_⟩
    rcases mem_insert.mp h with rfl|win
    · exact mem_insert_of_mem (mem_filter.mpr ⟨zs,zw.symm⟩)
    · exact c w win (mem_filter.mpr ⟨zs,zw.symm⟩)
  have u := card_le_card inc
  rw [card_insert_of_notMem (by simp [nbr]),all z zs] at u
  omega

private lemma highBound (S : Finset V) (bad : (tri G S).card ≤ 3) :
    (inducedEdges G S).card ≤ S.card ∨ S.card ≤ 3 := by
  by_cases easy : ∀ x ∈ S, (nbr G S x).card ≤ 2
  · have h := sum_le_sum easy
    rw [degSum,sum_const,smul_eq_mul] at h
    omega
  push Not at easy
  obtain ⟨x,hx,high⟩ := easy
  have h3 := triN G S hx
  have eq3 : (nbr G S x).card = 3 := by
    have h4 := h3.trans ((card_filter_le ..).trans bad)
    by_contra ne
    have : 4 ≤ (nbr G S x).card := by omega
    exact (by decide : ¬Nat.choose 4 2 ≤ 3) ((Nat.choose_le_choose 2 this).trans h4)
  rw [eq3] at h3
  have eq : (tri G S).filter (x ∈ ·) = tri G S :=
    eq_of_subset_of_card_le (filter_subset ..) (bad.trans (by exact h3))
  let R := S.erase x
  have low (y) (hy : y ∈ R) : (nbr G R y).card ≤ 1 := by
    by_contra! many
    have h := (Nat.choose_le_choose 2 (show 2 ≤ (nbr G R y).card by omega)).trans (triN G R hy)
    obtain ⟨T,hT⟩ := card_pos.mp ((by decide : 0 < Nat.choose 2 2).trans_le h)
    obtain ⟨⟨sub,sz⟩,edges⟩ := (show (T ⊆ R ∧ T.card = 3) ∧ 2 ≤ (inducedEdges G T).card by
      simpa only [tri,mem_filter, mem_powersetCard] using (mem_filter.mp hT).1)
    have tin : T ∈ tri G S := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨sub.trans (erase_subset ..),sz⟩,edges⟩
    rw [← eq] at tin
    exact notMem_erase _ _ (sub (mem_filter.mp tin).2)
  have ds := sum_le_sum low
  rw [degSum,sum_const,smul_eq_mul,mul_one,show R.card = S.card-1 from card_erase_of_mem hx] at ds
  have cr := edgeCover G S R
  rw [inter_eq_right.mpr (show R ⊆ S from erase_subset ..),
    show S \ R = {x} by ext y; simp [R]; grind,sum_singleton,eq3] at cr
  omega

private lemma lowSupport (m : ℕ) (range : m = 4 ∨ m = 5)
    (cap : (holes G univ).card ≤ 5*m-14) (S U : Finset V)
    (big : m ≤ (inducedEdges G S).card) (bad : (tri G S).card < m-1)
    (joint : (inducedEdges G (S ∩ U)).card ≤ 1) :
    (m = 4 ∧ 6 ≤ (holes G S).card ∧ (S ∩ U).card ≤ 3) ∨
    (m = 5 ∧ 9 ≤ (holes G S).card ∧ (S ∩ U).card ≤ 4) := by
  have h3 : (tri G S).card ≤ 3 := by omega
  have bound := (card_le_card (holesMono G (subset_univ S))).trans cap
  have hc := holeCount G S
  have lo : 4 ≤ S.card := by
    by_contra! q
    have c := (Nat.choose_le_choose 2 (show S.card ≤ 3 by omega)).trans
      (show Nat.choose 3 2 ≤ 3 by decide)
    omega
  have up := highBound G S h3
  have hi : S.card ≤ 6 := by
    by_contra! ne
    rw [Nat.choose_two_right] at hc
    have : 6 * S.card ≤ S.card * (S.card-1) := Nat.mul_le_mul_left S.card (show 6 ≤ S.card-1 by omega)
      |>.trans_eq' (Nat.mul_comm ..)
    omega
  have cr := edgeCover G S U
  have deg (x) (hx : x ∈ S \ U) : (nbr G S x).card ≤ m-2 := by
    have ha := triCap G S h3 x (mem_sdiff.mp hx).1
    by_contra! q
    have hb := triN G S (mem_sdiff.mp hx).1
    rw [show (nbr G S x).card = 3 by omega] at hb
    have : 3 ≤ (tri G S).card := hb.trans (card_filter_le ..)
    omega
  have cs := sum_le_sum deg
  rw [sum_const,smul_eq_mul,card_sdiff,inter_comm U S] at cs
  have sm : 5 ≤ S.card → S.card = 5 → S.card ≤ (inducedEdges G S).card → False := fun _ h he => triSmall G S (Or.inr h) he (by omega)
  have small : m = 4 → (S.card = 4 ∨ S.card = 5) → S.card ≤ (inducedEdges G S).card → False := fun _ h he =>
    triSmall G S h he (by omega)
  rcases range with rfl|rfl <;> interval_cases S.card <;> norm_num [Nat.choose_two_right] at * <;> omega
private lemma atMostOne (m : ℕ) (range : m = 4 ∨ m = 5) (cap : (holes G univ).card ≤ 5*m-14) (S U : Finset V)
    (big : m ≤ (inducedEdges G S).card) (bad : (tri G S).card < m-1)
    (big' : m ≤ (inducedEdges G U).card) (bad' : (tri G U).card < m-1)
    (joint : (inducedEdges G S ∩ inducedEdges G U).card ≤ 1) : False := by
  have h := (card_le_card (subset_inter (monotoneE G inter_subset_left)
    (monotoneE G inter_subset_right) :
    inducedEdges G (S ∩ U) ⊆ inducedEdges G S ∩ inducedEdges G U)).trans joint
  have a := lowSupport G m range cap S U big bad h
  have b := lowSupport G m range cap U S big' bad' (by rwa [inter_comm])
  rw [inter_comm U S] at b
  have c := (card_le_card (union_subset (holesMono G (subset_univ S))
    (holesMono G (subset_univ U)))).trans cap
  have s : holes G S ∩ holes G U ⊆ holes G (S ∩ U) := by
    intro e he
    obtain ⟨es,eu⟩ := mem_inter.mp he
    obtain ⟨es,edge⟩ := mem_sdiff.mp es
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp es).1,fun v hv =>
      mem_inter.mpr ⟨(mem_filter.mp es).2 v hv,(mem_filter.mp (mem_sdiff.mp eu).1).2 v hv⟩⟩,edge⟩
  have i := card_le_card s
  have hc := holeCount G (S ∩ U)
  have add := card_union_add_card_inter (holes G S) (holes G U)
  by_cases tiny : (S ∩ U).card ≤ 3
  · have h3 := (Nat.choose_le_choose 2 tiny).trans (show Nat.choose 3 2 ≤ 3 by decide)
    omega
  · have h4 := (Nat.choose_le_choose 2 (show (S ∩ U).card ≤ 4 by omega)).trans
      (show Nat.choose 4 2 ≤ 6 by decide)
    omega

private lemma dense (m : ℕ) (range : m = 4 ∨ m = 5) (cap : (holes G univ).card ≤ 5*m-14)
    (F : Finset (Finset (Sym2 V))) (family : ∀ E ∈ F, m ≤ E.card ∧ ∃ S, E = inducedEdges G S)
    (lin : ∀ E ∈ F, ∀ D ∈ F, E ≠ D → (E ∩ D).card ≤ 1) :
    F.card ≤ (Fintype.card V).choose 3 / (m-1) + (if (holes G univ).card ≤ 5 then 0 else 1) := by
  choose! S eq using fun E (he : E ∈ F) => (family E he).2
  have size (E) (he : E ∈ F) : m ≤ (inducedEdges G (S E)).card := by
    rw [← eq E he]; exact (family E he).1
  let good (E : Finset (Sym2 V)) := m-1 ≤ (tri G (S E)).card
  have few : (F.filter fun E => ¬good E).card ≤ 1 := by
    refine card_le_one.mpr fun E he D hd => ?_
    obtain ⟨he,be⟩ := mem_filter.mp he
    obtain ⟨hd,bd⟩ := mem_filter.mp hd
    by_contra ne
    exact atMostOne G m range cap (S E) (S D) (size E he) (lt_of_not_ge be)
      (size D hd) (lt_of_not_ge bd)
      (by rw [← eq E he,← eq D hd]; exact lin E he D hd ne)
  let J := F.filter good
  have dis : (J : Set (Finset (Sym2 V))).PairwiseDisjoint (fun E => tri G (S E)) := by
    intro E he D hd ne
    have le := lin E (mem_filter.mp he).1 D (mem_filter.mp hd).1 ne
    rw [eq E (mem_filter.mp he).1,eq D (mem_filter.mp hd).1] at le
    refine disjoint_left.mpr fun T te td => ?_
    have sub := subset_inter (monotoneE G (mem_powersetCard.mp (mem_filter.mp te).1).1)
      (monotoneE G (mem_powersetCard.mp (mem_filter.mp td).1).1)
    exact (by decide : ¬(2 : ℕ) ≤ 1) ((mem_filter.mp te).2.trans ((card_le_card sub).trans le))
  have all : (J.biUnion fun E => tri G (S E)) ⊆ (univ : Finset V).powersetCard 3 := by
    intro T ht
    obtain ⟨E,he,ht⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp (mem_filter.mp ht).1).2⟩
  have n := card_le_card all
  rw [card_biUnion dis,card_powersetCard,card_univ] at n
  have nj : J.card * (m-1) ≤ (Fintype.card V).choose 3 := by
    rw [← smul_eq_mul,← sum_const]
    exact (sum_le_sum fun E he => (mem_filter.mp he).2).trans n
  have eqc := card_filter_add_card_filter_not (s := F) good
  unfold J at nj
  have fin := (Nat.le_div_iff_mul_le (by omega : 0 < m-1)).mpr nj
  split
  · rename_i h
    have ab : (F.filter fun E => ¬good E).card = 0 := by
      apply card_eq_zero.mpr
      refine eq_empty_iff_forall_notMem.mpr fun E he => ?_
      obtain ⟨he,be⟩ := mem_filter.mp he
      have ll := lowSupport G m range cap (S E) ∅ (size E he) (lt_of_not_ge be)
        (by rw [inter_empty]; have h0 := holeCount G ∅; rw [card_empty,show Nat.choose 0 2 = 0 by decide] at h0; omega)
      have u := card_le_card (holesMono G (subset_univ (S E)))
      omega
    omega
  · omega
end

private def pentA : Finset (Sym2 (Fin 5)) :=
  {s(0,1),s(1,2),s(2,3),s(3,4),s(4,0)}
private def pentB : Finset (Sym2 (Fin 5)) :=
  {s(0,2),s(2,1),s(1,3),s(3,4),s(4,0)}
private def block5 (A : Finset (Sym2 (Fin 5))) (S : Finset (Fin 5)) (b : Bool) :=
  (inducedEdges (⊤ : SimpleGraph (Fin 5)) S).filter fun e => decide (e ∈ A) = b

set_option maxHeartbeats 2000000 in
private theorem pentTest : ∀ S ∈ (univ : Finset (Fin 5)).powerset, ∀ a : Bool,
    3 ≤ (block5 pentA S a).card → ∀ T ∈ (univ : Finset (Fin 5)).powerset, ∀ b : Bool,
    3 ≤ (block5 pentB T b).card → 4 ≤ (block5 pentA S (!a) ∪ block5 pentB T (!b)).card := by
  decide +kernel

private lemma pentColor (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (cap : (holes G univ).card ≤ 3)
    (F : Finset (Finset (Sym2 (Fin 5)))) (family : ∀ E ∈ F, 3 ≤ E.card ∧ ∃ S, E = inducedEdges G S) :
    ∃ c : Sym2 (Fin 5) → Bool, ∀ E ∈ F, ∃ x ∈ E, ∃ y ∈ E, c x ≠ c y := by
  by_contra! no
  have witness (A : Finset (Sym2 (Fin 5))) :
      ∃ S a, 3 ≤ (block5 A S a).card ∧ block5 A S (!a) ⊆ holes G univ := by
    obtain ⟨E,he,mono⟩ := no (fun e => decide (e ∈ A))
    obtain ⟨big,S,rfl⟩ := family E he
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (inducedEdges G S).card by omega)
    refine ⟨S,decide (x ∈ A),big.trans (card_le_card ?_),?_⟩
    · intro y hy
      unfold block5
      simp only [inducedEdges,mem_filter] at hy ⊢
      exact ⟨⟨mem_edgeFinset.mpr (edgeSet_mono (le_top : G ≤ ⊤)
        (mem_edgeFinset.mp hy.1)),hy.2⟩,mono y (by simpa only [inducedEdges,mem_filter]) x hx⟩
    · intro y hy
      unfold block5 at hy
      simp only [inducedEdges,mem_filter] at hy
      refine mem_sdiff.mpr ⟨monotoneE _ (subset_univ S) (by simpa only [inducedEdges,mem_filter] using hy.1),fun gy => ?_⟩
      have h := mono y (by simpa only [inducedEdges,mem_filter] using And.intro gy hy.1.2) x hx
      exact (Bool.not_eq_self _).mp (hy.2.symm.trans h)
  obtain ⟨S,a,ha,sa⟩ := witness pentA
  obtain ⟨T,b,hb,sb⟩ := witness pentB
  have le := (pentTest S (mem_powerset.mpr (subset_univ _)) a ha T
    (mem_powerset.mpr (subset_univ _)) b hb).trans (card_le_card (union_subset sa sb))
  omega

private def capSmall (m t : ℕ) : ℕ :=
  if 4 ≤ m ∧ (2*m-1).choose 2 ≤ t + (5*m-14)
  then ((2*m-1).choose 3)/(m-1)+(if (2*m-1).choose 2 - t ≤ 5 then 0 else 1)
  else t*((t-1)/(m-1))/m

private def enough (m t : ℕ) : Prop :=
    capSmall m t * ((t/2).descFactorial m + (t-t/2).descFactorial m) < t.descFactorial m
private instance (m t : ℕ) : Decidable (enough m t) := by unfold enough; infer_instance
private lemma num3 : enough 3 6 := by decide +kernel
private lemma num4 : ∀ e : Fin 22, 8 ≤ e.val → enough 4 e.val := by decide +kernel
private lemma num5 : ∀ e : Fin 37, 10 ≤ e.val → enough 5 e.val := by decide +kernel
private lemma numerics {m t f : ℕ} (hm : 3 ≤ m) (hu : m ≤ 5) (ht : 2*m ≤ t)
    (htu : t ≤ (2*m-1).choose 2) (hs : m = 3 → t ≤ 6) (hf : f ≤ capSmall m t) :
    f * ((t/2).choose m + (t-t/2).choose m) < t.choose m := by
  have b : enough m t := by
    interval_cases m
    · rw [show t = 6 by specialize hs rfl; omega]; exact num3
    · exact num4 ⟨t,by norm_num [Nat.choose_two_right] at htu; omega⟩ ht
    · exact num5 ⟨t,by norm_num [Nat.choose_two_right] at htu; omega⟩ ht
  unfold enough at b
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at b
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le m.factorial)
  rw [← Nat.mul_assoc, Nat.mul_comm m.factorial, Nat.mul_assoc,Nat.mul_add]
  exact (Nat.mul_le_mul_right _ hf).trans_lt b

theorem OMA.solution : OMA.R_mo_330734_R1_H1_R1.H1 := by
  intro m hm hu G _ hG F _ family _ _ lin _ pairs
  have ht : 2*m ≤ G.edgeFinset.card := by
    by_contra! small
    have h := pairs.trans (Nat.choose_le_choose 2 (show G.edgeFinset.card ≤ 2*m-1 by omega))
    interval_cases m <;> norm_num [Nat.choose_two_right] at h
  have htu : G.edgeFinset.card ≤ (2*m-1).choose 2 := by
    simpa using (card_edgeFinset_le_card_choose_two (G := G))
  have ins : ∀ E ∈ F, E ⊆ G.edgeFinset ∧ m ≤ E.card := by
    intro E he
    obtain ⟨big,S,rfl⟩ := family E he
    exact ⟨edgeSub G S,big⟩
  have hs := holeCount G univ
  have eq : inducedEdges G univ = G.edgeFinset := by ext e; simp [inducedEdges]
  rw [eq,card_univ,Fintype.card_fin] at hs
  by_cases pent : m = 3 ∧ 7 ≤ G.edgeFinset.card
  · obtain ⟨rfl,h7⟩ := pent
    have three : (holes G univ).card ≤ 3 := by
      norm_num [Nat.choose_two_right] at hs
      omega
    exact pentColor G three F family
  refine randColor G.edgeFinset F m (G.edgeFinset.card/2) ins (by omega) (by omega)
    (numerics hm hu ht htu (by omega) ?_)
  unfold capSmall
  split
  · rename_i h
    have d := dense G m (by omega) (by omega) F family lin
    rw [Fintype.card_fin,show (holes G univ).card = (2*m-1).choose 2 - G.edgeFinset.card by omega] at d
    exact d
  · exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (linears _ _ m (by omega) ins lin)
