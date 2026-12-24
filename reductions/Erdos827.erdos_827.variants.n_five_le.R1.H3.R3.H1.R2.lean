import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R2 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1
-- Credit: @winsid96

/- Two large stars or survival after every pair of deletions

This reduction of the double-dense case of Erdős 827 uses a count by
radius. Mark all four-sets with a tie. Select one witness for every mark
and for every five-set which contains no mark. For each color, charge 50
per selected four-set and 8 per selected five-set. The shadow bound in
the parent forces some color to cost more than 182 per triple.

Deleting a vertex with m incident triples costs at most
(4m+38)m + 50(t-m), where t is the size of this color class. The key
point is that a crossing four-set excludes all crossing five-sets with
the same outside triple. Keeping the maximum degree as an additional
parameter in the induction yields t ≥ 53. Two further deletion estimates
give the two geometric cases below, all for the very same radius.

The imported reduction supplies OMA.DenseMany.exchange, restrict_below,
link_budget, edge_fiber and shadow_budget, and the radius coloring.
The finite envelope is checked by the kernel in budget_exists. -/

namespace OMA.StarDeletion827
open Finset OMA.DenseMany
open scoped Classical
variable {α : Type*} [DecidableEq α]

/- The charge is 8 per uncovered five-set and 50 per marked four-set.
   For 0 ≤ t ≤ 52, pack a small upper envelope in 14-bit fields.
   Entry t is the maximum of min((12m+39)t, (4m+38)m + 50(t-m) + budget(t-m,m))
   over 1 ≤ m ≤ min(t,36) for which that minimum exceeds (4m+38)t,
   taking zero for an empty maximum. The kernel checks every inequality below. -/
set_option maxHeartbeats 2000000 in
lemma budget_exists : ∃ budget : ℕ → ℕ → ℕ,
  (∀ {t m n : ℕ}, m ≤ n → budget t m ≤ budget t n) ∧
  (∀ t m : ℕ, t ≤ 52 → m ≤ 36 → budget t m ≤ 182*t ∧
    (0 < m → m ≤ t → (12*m+39)*t ≤ budget t m ∨
      (4*m+38)*m + 50*(t-m) + budget (t-m) m ≤ budget t m)) ∧
  (∀ t : ℕ, t ≤ 23 → budget t 36 ≤ 132*t) ∧
  (∀ t m : ℕ, t ≤ 14 → m ≤ 19 → 24 ≤ t + m →
    (4*m+38)*m + 50*t + budget t 36 ≤ 132*(t+m)) := by
  let budget (t m : ℕ) : ℕ :=
    max ((13342845405041901191779779802929321021717292976722818193762478077723481164938169144307573489548986902573880487500677675168966748250722512785157219530328378605803102102114577352299924243967924817933354974270739056009540534272 >>> (14*t)) % 16384)
      ((4 * min m t + 38) * t)
  refine ⟨budget,?_,?_,?_,?_⟩
  · intro t m n h
    unfold budget
    apply max_le_max le_rfl
    apply Nat.mul_le_mul_right
    omega
  · intro t m ht hm
    have check : ∀ i : Fin 53, ∀ k : Fin 37, budget i.val k.val ≤ 182*i.val ∧
        (0 < k.val → k.val ≤ i.val → (12*k.val+39)*i.val ≤ budget i.val k.val ∨
        (4*k.val+38)*k.val + 50*(i.val-k.val) + budget (i.val-k.val) k.val ≤
          budget i.val k.val) := by decide +kernel
    exact check ⟨t,by omega⟩ ⟨m,by omega⟩
  · intro t h
    have chk : ∀ i : Fin 24, budget i.val 36 ≤ 132*i.val := by decide +kernel
    exact chk ⟨t,by omega⟩
  · intro t m ht hm
    have chk : ∀ i : Fin 15, ∀ j : Fin 20, 24 ≤ i.val + j.val →
        (4*j.val+38)*j.val + 50*i.val + budget i.val 36 ≤ 132*(i.val+j.val) := by
      decide +kernel
    exact chk ⟨t,by omega⟩ ⟨m,by omega⟩

lemma below_two (X K U : Finset α) (ux : U ⊆ X) (ku : K ⊆ U) (hk : K.card ≤ 1) :
    (((X.powersetCard 2).filter (K ⊆ ·)).filter (· ⊆ U)).card =
     (U.card - K.card).choose (2-K.card) := by
  rw [Finset.filter_comm, restrict_below _ _ ux, card_filter_powersetCard_subset _ _ _ ku (by omega)]


section Counts
variable {X : Finset α} {T D E : Finset (Finset α)} {p q : Finset α → Finset α}
/- F T D E records the data for a color or for the part remaining after
deletions. The characterization below keeps all six conditions explicit. -/
variable {F : Finset (Finset α) → Finset (Finset α) → Finset (Finset α) → Prop}
  (spec : ∀ T D E, F T D E ↔
  T ⊆ X.powersetCard 3 ∧
    (∀ B ∈ X.powersetCard 2, (T.filter (B ⊆ ·)).card ≤ 2) ∧
    (∀ Y ∈ D, Y.card = 4) ∧ (∀ Y ∈ E, Y.card = 5) ∧
    (∀ Y ∈ D ∪ E, p Y ∈ T ∧ q Y ∈ T ∧ p Y ≠ q Y ∧ p Y ∪ q Y = Y) ∧
    (∀ Z ∈ D, ∀ Y ∈ E, ¬ Z ⊆ Y))
include spec

lemma restrict (f : F T D E) {U A G : Finset (Finset α)}
    (ut : U ⊆ T) (ad : A ⊆ D) (ge : G ⊆ E)
    (inc : ∀ Y ∈ A ∪ G, p Y ∈ U ∧ q Y ∈ U) : F U A G := by
  obtain ⟨triples,cap,four,five,pairs,avoid⟩ := (spec _ _ _).mp f
  apply (spec _ _ _).mpr
  exact ⟨ut.trans triples,
    fun B hb => (card_le_card (filter_subset_filter _ ut)).trans (cap B hb),
    fun Y h => four Y (ad h), fun Y h => five Y (ge h),
    fun Y h => ⟨(inc Y h).1, (inc Y h).2, (pairs Y (union_subset_union ad ge h)).2.2⟩,
    fun Z h Y k => avoid Z (ad h) Y (ge k)⟩

lemma common (f : F T D E) (Y) (hy : Y ∈ D ∪ E) :
    p Y ∩ q Y ⊆ X ∧ (p Y ∩ q Y).card + Y.card = 6 := by
  obtain ⟨triples,_,_,_,pairs,_⟩ := (spec _ _ _).mp f
  obtain ⟨hp,hq,_,u⟩ := pairs Y hy
  obtain ⟨px,sp⟩ := mem_powersetCard.mp (triples hp)
  have sq := (mem_powersetCard.mp (triples hq)).2
  refine ⟨inter_subset_left.trans px, ?_⟩
  have eq := card_union_add_card_inter (p Y) (q Y)
  rw [u, sp, sq] at eq
  omega

lemma local_count (f : F T D E) (B : Finset α)
    (k : ℕ) (lim : (T.filter (B ⊆ ·)).card ≤ k+1) :
    2*((D ∪ E).filter fun Y => B ⊆ p Y ∩ q Y).card ≤ (T.filter (B ⊆ ·)).card * k := by
  obtain ⟨_,_,_,_,pairs,_⟩ := (spec _ _ _).mp f
  apply link_budget _ (fun _ => (0 : ℝ)) _ p q k
  · intro Y hy
    obtain ⟨h,b⟩ := mem_filter.mp hy
    obtain ⟨hp,hq,ne,u⟩ := pairs Y h
    exact ⟨mem_filter.mpr ⟨hp,b.trans inter_subset_left⟩,
      mem_filter.mpr ⟨hq,b.trans inter_subset_right⟩, ne, rfl, u⟩
  · intro r
    exact (card_le_card (filter_subset _ _)).trans lim

lemma disj (f : F T D E) : Disjoint D E := by
  obtain ⟨_,_,four,five,_,_⟩ := (spec _ _ _).mp f
  exact disjoint_left.mpr fun Y h k => by have := four Y h; have := five Y k; omega

lemma pinned (f : F T D E) (K : Finset α) (hk : K.card ≤ 1)
    (pin : ∀ U ∈ T, K ⊆ U) :
    2*D.card ≤ (3 - K.card)*T.card := by
  obtain ⟨triples,cap,four,_,pairs,_⟩ := (spec _ _ _).mp f
  let L := (X.powersetCard 2).filter (K ⊆ ·)
  have each (B) (hb : B ∈ L) :
      2*(D.filter fun Y => B ⊆ p Y ∩ q Y).card ≤ (T.filter (B ⊆ ·)).card := by
    have le := local_count spec f B 1 (cap B (mem_filter.mp hb).1)
    rw [mul_one] at le
    exact le_trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _
      (show D ⊆ D ∪ E from subset_union_left)))) le
  have lo (Y) (hy : Y ∈ D) : (L.filter (· ⊆ p Y ∩ q Y)).card = 1 := by
    have h : Y ∈ D ∪ E := mem_union_left _ hy
    obtain ⟨hp,hq,_,_⟩ := pairs Y h
    obtain ⟨ix,eq⟩ := common spec f Y h
    rw [four Y hy] at eq
    unfold L
    rw [below_two X K _ ix (subset_inter (pin _ hp) (pin _ hq)) hk,
      show (p Y ∩ q Y).card = 2 by omega, Nat.choose_self]
  have hi (U) (hu : U ∈ T) : (L.filter (· ⊆ U)).card = 3 - K.card := by
    obtain ⟨ux,sz⟩ := mem_powersetCard.mp (triples hu)
    unfold L
    rw [below_two X K _ ux (pin _ hu) hk, sz]
    generalize K.card = n at *
    interval_cases n <;> decide
  have s := sum_le_sum each
  rw [←mul_sum,exchange L D (fun B Y => B ⊆ p Y ∩ q Y),exchange L T (fun B U => B ⊆ U),
    sum_congr rfl lo,sum_congr rfl hi] at s
  simpa only [sum_const, Nat.nsmul_eq_mul, mul_one, mul_comm T.card] using s

lemma star_cost (f : F T D E) (a : α) (ha : ∀ U ∈ T, a ∈ U) :
    8*E.card + 50*D.card ≤ (4*T.card+38)*T.card := by
  have e := pinned spec f {a} (by simp) (fun U h => singleton_subset_iff.mpr (ha U h))
  rw [card_singleton] at e
  have pairs := local_count spec f ∅ (T.card-1) (by simp; omega)
  simp only [empty_subset,Finset.filter_true,card_union_of_disjoint (disj spec f)] at pairs
  by_cases ht : T.card = 0
  · rw [ht] at pairs e ⊢
    omega
  have eq : T.card * (T.card-1) + T.card = T.card*T.card := by
    simpa only [mul_add,mul_one] using congrArg (T.card * ·) (Nat.sub_add_cancel (by omega : 1 ≤ T.card))
  rw [add_mul, mul_assoc]
  omega

/-- Sum the link counts over every point. Each selected four-set has two
common vertices and each selected five-set has one. -/
lemma vertex_cost (f : F T D E) (m : ℕ) (hm : 0 < m)
    (deg : ∀ a ∈ X, (T.filter (a ∈ ·)).card ≤ m) :
    8*E.card + 50*D.card ≤ (12*m+39)*T.card := by
  obtain ⟨triples,_,four,five,_,_⟩ := (spec _ _ _).mp f
  have one (a) (ha : a ∈ X) :
      2*((D ∪ E).filter fun Y => a ∈ p Y ∩ q Y).card ≤ (T.filter (a ∈ ·)).card * (m-1) := by
    simpa only [singleton_subset_iff] using local_count spec f {a} (m-1) (by
      simpa only [singleton_subset_iff, Nat.sub_add_cancel hm] using deg a ha)
  have cnt {U : Finset α} (hu : U ⊆ X) : (X.filter (· ∈ U)).card = U.card := by
    exact congrArg card (show X.filter (· ∈ U) = U by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨hu h,h⟩⟩)
  have lo (Y) (hy : Y ∈ D) : (X.filter (· ∈ p Y ∩ q Y)).card = 2 := by
    obtain ⟨ix,eq⟩ := common spec f Y (mem_union_left _ hy)
    rw [cnt ix]
    have := four Y hy
    omega
  have hi (Y) (hy : Y ∈ E) : (X.filter (· ∈ p Y ∩ q Y)).card = 1 := by
    obtain ⟨ix,eq⟩ := common spec f Y (mem_union_right _ hy)
    rw [cnt ix]
    have := five Y hy
    omega
  have tri (U) (hu : U ∈ T) : (X.filter (· ∈ U)).card = 3 := by
    obtain ⟨ux,sz⟩ := mem_powersetCard.mp (triples hu)
    exact (cnt ux).trans sz
  have b := sum_le_sum one
  rw [←mul_sum, ←sum_mul, exchange X (D ∪ E) (fun a Y => a ∈ p Y ∩ q Y),
    exchange X T (fun a U => a ∈ U), sum_union (disj spec f), sum_congr rfl lo, sum_congr rfl hi,
    sum_congr rfl tri] at b
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one,mul_comm T.card 3, mul_assoc] at b
  have e := pinned spec f ∅ (by simp) (fun _ _ => empty_subset _)
  rw [card_empty, Nat.sub_zero] at e
  have eq : T.card * (m-1) + T.card = m*T.card := by
    rw [mul_comm m]
    simpa only [mul_add,mul_one] using congrArg (T.card * ·) (Nat.sub_add_cancel (by omega : 1 ≤ m))
  rw [add_mul, mul_assoc]
  omega

lemma at_most (f : F T D E) (hX : X.card = 37)
    (a : α) (ha : a ∈ X) : (T.filter (a ∈ ·)).card ≤ 36 := by
  obtain ⟨triples,cap,_,_,_,_⟩ := (spec _ _ _).mp f
  let A := T.filter (a ∈ ·)
  let L := (X.powersetCard 2).filter ({a} ⊆ ·)
  have sz : L.card = 36 := by
    unfold L
    rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),
      hX,card_singleton]
    decide
  have lim (B) (hb : B ∈ L) : (A.filter (B ⊆ ·)).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (show A ⊆ T from filter_subset _ _))).trans
      (cap B (mem_filter.mp hb).1)
  have each (U) (hu : U ∈ A) : (L.filter (· ⊆ U)).card = 2 := by
    obtain ⟨hu,au⟩ := mem_filter.mp hu
    obtain ⟨ux,s⟩ := mem_powersetCard.mp (triples hu)
    unfold L
    rw [below_two X {a} U ux (singleton_subset_iff.mpr au) (by simp), s, card_singleton]
    decide
  have b := sum_le_sum lim
  rw [exchange L A (fun B U => B ⊆ U), sum_congr rfl each, sum_const, sum_const,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, sz] at b
  change A.card ≤ 36
  omega

/-- A crossing pair has just one triple U outside the star at a.
If a marked four-set uses U, it equals insert a U and rules out all crossing
five-sets using U. Otherwise there are at most two choices of the other
triple for each of the three possible intersection points in U. -/
lemma cross_cost (f : F T D E) (a : α) (ha : a ∈ X)
    (H G : Finset (Finset α)) (hd : H ⊆ D) (ge : G ⊆ E)
    (wit : ∀ Y ∈ H ∪ G, ∃ U ∈ T.filter (a ∉ ·), ∃ V ∈ T, a ∈ V ∧ U ∪ V = Y) :
    8*G.card + 50*H.card ≤ 50*(T.filter (a ∉ ·)).card := by
  obtain ⟨triples,cap,four,five,_,avoid⟩ := (spec _ _ _).mp f
  classical
  let B := T.filter (a ∉ ·)
  let R (U Y : Finset α) := ∃ V ∈ T, a ∈ V ∧ U ∪ V = Y
  have contain (U Y) (h : R U Y) : insert a U ⊆ Y := by
    obtain ⟨V,_,av,rfl⟩ := h
    exact insert_subset (mem_union_right _ av) subset_union_left
  have lim (U) (hu : U ∈ B) :
      8*(G.filter (R U)).card + 50*(H.filter (R U)).card ≤ 50 := by
    obtain ⟨ut,na⟩ := mem_filter.mp hu
    obtain ⟨ux,su⟩ := mem_powersetCard.mp (triples ut)
    have four (Y) (hy : Y ∈ H.filter (R U)) : insert a U = Y := by
      obtain ⟨yh,rel⟩ := mem_filter.mp hy
      apply eq_of_subset_of_card_le (contain _ _ rel)
      rw [card_insert_of_notMem na, su, four Y (hd yh)]
    by_cases h : (H.filter (R U)).Nonempty
    · obtain ⟨Z,hz⟩ := h
      have one : (H.filter (R U)).card ≤ 1 :=
        card_le_one.mpr fun Y hy W hw => (four Y hy).symm.trans (four W hw)
      have ng : G.filter (R U) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro Y hy
        obtain ⟨yg,rel⟩ := mem_filter.mp hy
        apply avoid Z (hd (mem_filter.mp hz).1) Y (ge yg)
        rw [←four Z hz]
        exact contain _ _ rel
      rw [ng,card_empty]
      omega
    · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
      let C (x : α) := (T.filter ({a,x} ⊆ ·)).image (U ∪ ·)
      have small (x) (hx : x ∈ U) : (C x).card ≤ 2 := by
        have ax : a ≠ x := by rintro rfl; contradiction
        apply card_image_le.trans
        exact cap {a,x} (mem_powersetCard.mpr
          ⟨insert_subset ha (singleton_subset_iff.mpr (ux hx)),by simp [ax]⟩)
      have sub : G.filter (R U) ⊆ U.biUnion C := by
        intro Y hy
        obtain ⟨yg,V,hv,av,un⟩ := mem_filter.mp hy
        have sv := (mem_powersetCard.mp (triples hv)).2
        have eq := card_union_add_card_inter U V
        rw [un,five Y (ge yg),su,sv] at eq
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (U ∩ V).card by omega)
        obtain ⟨xu,xv⟩ := mem_inter.mp hx
        exact mem_biUnion.mpr ⟨x,xu,mem_image.mpr ⟨V,mem_filter.mpr
          ⟨hv,insert_subset av (singleton_subset_iff.mpr xv)⟩,un⟩⟩
      have high := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum small))
      rw [sum_const,Nat.nsmul_eq_mul,su] at high
      omega
  have cover (A : Finset (Finset α)) (ha : A ⊆ H ∪ G) :
      A.card ≤ ∑ U ∈ B, (A.filter (R U)).card := by
    rw [exchange B A R]
    calc
      A.card = ∑ _Y ∈ A, (1:ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro Y hy
        obtain ⟨U,hu,r⟩ := wit Y (ha hy)
        exact card_pos.mpr ⟨U, mem_filter.mpr ⟨hu,r⟩⟩
  have b := sum_le_sum lim
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_const,Nat.nsmul_eq_mul,mul_comm B.card] at b
  exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left 8 (cover G subset_union_right))
    (Nat.mul_le_mul_left 50 (cover H subset_union_left))) b

lemma remove (f : F T D E) (a : α) (ha : a ∈ X) :
    ∃ D' E', F (T.filter (a ∉ ·)) D' E' ∧
      8*E.card + 50*D.card ≤ (4*(T.filter (a ∈ ·)).card+38)*(T.filter (a ∈ ·)).card +
        50*(T.filter (a ∉ ·)).card + (8*E'.card + 50*D'.card) := by
  obtain ⟨_,_,_,_,pairs,_⟩ := (spec _ _ _).mp f
  let both (Y : Finset α) := a ∈ p Y ∩ q Y
  let either (Y : Finset α) := a ∈ p Y ∪ q Y
  let other (F : Finset (Finset α)) := F.filter (fun Y => ¬ both Y)
  let mixed (F : Finset (Finset α)) := (other F).filter either
  let rest (F : Finset (Finset α)) := (other F).filter fun Y => ¬ either Y
  have cnt (F) : (F.filter both).card + ((mixed F).card + (rest F).card) = F.card := by
    unfold mixed rest
    rw [card_filter_add_card_filter_not]
    exact card_filter_add_card_filter_not both
  have star : F (T.filter (a ∈ ·)) (D.filter both) (E.filter both) := by
    apply restrict spec f (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
    intro Y hy
    rw [← filter_union] at hy
    obtain ⟨h,b⟩ := mem_filter.mp hy
    obtain ⟨hp,hq,_,_⟩ := pairs Y h
    exact ⟨mem_filter.mpr ⟨hp,(mem_inter.mp b).1⟩,mem_filter.mpr ⟨hq,(mem_inter.mp b).2⟩⟩
  have tail : F (T.filter (a ∉ ·)) (rest D) (rest E) := by
    apply restrict spec f (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
    intro Y hy
    simp only [←filter_union] at hy
    obtain ⟨h,n⟩ := mem_filter.mp hy
    obtain ⟨hp,hq,_,_⟩ := pairs Y (mem_filter.mp h).1
    exact ⟨mem_filter.mpr ⟨hp,fun j => n (mem_union_left _ j)⟩,
      mem_filter.mpr ⟨hq,fun j => n (mem_union_right _ j)⟩⟩
  have cross : 8*(mixed E).card + 50*(mixed D).card ≤ 50*(T.filter (a ∉ ·)).card := by
    apply cross_cost spec f a ha _ _ ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
    intro Y hy
    simp only [←filter_union] at hy
    obtain ⟨h,yes⟩ := mem_filter.mp hy
    obtain ⟨h,no⟩ := mem_filter.mp h
    obtain ⟨hp,hq,_,un⟩ := pairs Y h
    rcases mem_union.mp yes with ap|aq
    · exact ⟨q Y,mem_filter.mpr ⟨hq,fun aq => no (mem_inter.mpr ⟨ap,aq⟩)⟩,
        p Y,hp,ap,(union_comm _ _).trans un⟩
    · exact ⟨p Y,mem_filter.mpr ⟨hp,fun ap => no (mem_inter.mpr ⟨ap,aq⟩)⟩,q Y,hq,aq,un⟩
  refine ⟨rest D,rest E,tail,?_⟩
  have := star_cost spec star a (fun _ h => (mem_filter.mp h).2)
  have := cnt D
  have := cnt E
  omega

/-- Induct on the triples of a single color, retaining the previous upper bound
on the maximum degree when the densest star is removed. -/
lemma cost (budget : ℕ → ℕ → ℕ)
    (budget_mono : ∀ {t m n : ℕ}, m ≤ n → budget t m ≤ budget t n)
    (table : ∀ t m : ℕ, t ≤ 52 → m ≤ 36 → budget t m ≤ 182*t ∧
      (0 < m → m ≤ t → (12*m+39)*t ≤ budget t m ∨
        (4*m+38)*m + 50*(t-m) + budget (t-m) m ≤ budget t m))
    (f : F T D E) (hX : X.card = 37) (ht : T.card ≤ 52)
    (k : ℕ) (hk : k ≤ 36) (deg : ∀ x ∈ X, (T.filter (x ∈ ·)).card ≤ k) :
    8*E.card + 50*D.card ≤ budget T.card k := by
  induction T using Finset.strongInductionOn generalizing D E k with
  | _ T ih =>
    obtain ⟨triples,_,_,_,pairs,_⟩ := (spec _ _ _).mp f
    by_cases non : T.Nonempty
    · obtain ⟨a,ha,best⟩ := exists_max_image X (fun x => (T.filter (x ∈ ·)).card)
        (card_pos.mp (by omega))
      let A := T.filter (a ∈ ·)
      let B := T.filter (a ∉ ·)
      have hmax : ∀ x ∈ X, (T.filter (x ∈ ·)).card ≤ A.card := best
      have pos : 0 < A.card := by
        obtain ⟨U,hu⟩ := non
        obtain ⟨ux,su⟩ := mem_powersetCard.mp (triples hu)
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
        exact lt_of_lt_of_le (card_pos.mpr ⟨U,mem_filter.mpr ⟨hu,hx⟩⟩) (hmax x (ux hx))
      have le : A.card ≤ k := deg a ha
      have eq : A.card + B.card = T.card := card_filter_add_card_filter_not (fun U => a ∈ U)
      apply le_trans _ (budget_mono le)
      rcases (table T.card A.card ht (le.trans hk)).2 pos (by omega) with low|step
      · exact (vertex_cost spec f A.card pos hmax).trans low
      · obtain ⟨D',E',tail,s⟩ := remove spec f a ha
        have bt : B ⊆ T := filter_subset _ _
        have proper : B ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨bt,fun same => by
          have : B.card = T.card := congrArg card same
          omega⟩
        have bd (x) (hx : x ∈ X) : (B.filter (x ∈ ·)).card ≤ A.card :=
          (card_le_card (filter_subset_filter _ bt)).trans (hmax x hx)
        have recCost := ih B proper tail (by omega) A.card (le.trans hk) bd
        rw [show T.card - A.card = B.card by omega] at step
        exact s.trans ((Nat.add_le_add_left recCost _).trans step)
    · have empty : D ∪ E = ∅ := eq_empty_iff_forall_notMem.mpr
        (fun Y hy => non ⟨p Y,(pairs Y hy).1⟩)
      have each := Finset.union_eq_empty.mp empty
      rw [each.1,each.2,card_empty]
      exact Nat.zero_le _


lemma scarce (f : F T D E) (hX : X.card = 37) (deg : ∀ x ∈ X, (T.filter (x ∈ ·)).card ≤ 4) :
    T.card ≤ 49 := by
  obtain ⟨triples,_,_,_,_,_⟩ := (spec _ _ _).mp f
  have each (U) (hu : U ∈ T) : (X.filter (· ∈ U)).card = 3 := by
    obtain ⟨ux,su⟩ := mem_powersetCard.mp (triples hu)
    rw [show X.filter (· ∈ U) = U by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨ux h,h⟩⟩,su]
  have d := sum_le_sum deg
  rw [exchange X T (fun x U => x ∈ U),sum_congr rfl each,sum_const,sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,hX] at d
  omega

/-- Any one deletion leaves a charge strictly larger than 132 per triple. -/
lemma first_deletion (f : F T D E) (hX : X.card = 37)
    (high : 182*T.card < 8*E.card + 50*D.card) (a : α) (ha : a ∈ X) :
    let B := T.filter (a ∉ ·)
    (∃ D' E', F B D' E' ∧ 132*B.card < 8*E'.card + 50*D'.card) ∧
      24 ≤ B.card ∧ ∃ b ∈ X, b ≠ a ∧ 8 ≤ (B.filter (b ∈ ·)).card := by
  obtain ⟨budget,mono,table,tail_table,_⟩ := budget_exists
  let B := T.filter (a ∉ ·)
  let A := T.filter (a ∈ ·)
  obtain ⟨D',E',tail,step⟩ := remove spec f a ha
  have ma : A.card ≤ 36 := at_most spec f hX a ha
  have bound : (4*A.card+38)*A.card ≤ 182*A.card := Nat.mul_le_mul_right _ (by omega)
  have parts : A.card + B.card = T.card := card_filter_add_card_filter_not (fun U => a ∈ U)
  have more : 132*B.card < 8*E'.card + 50*D'.card := by
    change 8*E.card + 50*D.card ≤ (4*A.card+38)*A.card + 50*B.card +
      (8*E'.card + 50*D'.card) at step
    omega
  refine ⟨⟨D',E',tail,more⟩,?_,?_⟩
  · by_contra! few
    change B.card < 24 at few
    exact more.not_ge ((cost spec budget mono table tail hX (by omega : B.card ≤ 52) 36 le_rfl
      (at_most spec tail hX)).trans (tail_table B.card (by omega)))
  · by_contra! sparse
    have deg (b) (hb : b ∈ X) : (B.filter (b ∈ ·)).card ≤ 7 := by
      by_cases ne : b = a
      · subst b
        have emp : B.filter (a ∈ ·) = ∅ := eq_empty_iff_forall_notMem.mpr (by
          intro U hu
          obtain ⟨hB,h⟩ := mem_filter.mp hu
          exact (mem_filter.mp hB).2 h)
        rw [emp,card_empty]
        decide
      · have h : (B.filter (b ∈ ·)).card < 8 := sparse b hb ne
        omega
    exact more.not_ge ((vertex_cost spec tail 7 (by decide) deg).trans
      (Nat.mul_le_mul_right _ (by decide)))

/-- The second star has at most 19 triples. Either it is small enough
to leave part of the first surviving star, or the cost slack it produces
forces a third star. -/
lemma second_deletion (f : F T D E) (hX : X.card = 37)
    (high : 132*T.card < 8*E.card + 50*D.card) (ht : 24 ≤ T.card)
    (star : ∃ x ∈ X, 8 ≤ (T.filter (x ∈ ·)).card)
    (b : α) (hb : b ∈ X) (small : (T.filter (b ∈ ·)).card ≤ 19) :
    let C := T.filter (b ∉ ·)
    15 ≤ C.card ∧ ∃ x ∈ X, 5 ≤ (C.filter (x ∈ ·)).card := by
  obtain ⟨budget,mono,table,_,two⟩ := budget_exists
  let B := T.filter (b ∈ ·)
  let C := T.filter (b ∉ ·)
  have eq : C.card + B.card = T.card := by
    rw [add_comm]
    exact card_filter_add_card_filter_not (fun U => b ∈ U)
  have mb : B.card ≤ 19 := small
  obtain ⟨D',E',tail,step⟩ := remove spec f b hb
  have price : 132*(C.card+B.card) <
      (4*B.card+38)*B.card + 50*C.card + (8*E'.card+50*D'.card) := by
    rw [eq]
    exact high.trans_le step
  constructor
  · by_contra! few
    change C.card < 15 at few
    have u := cost spec budget mono table tail hX (by omega : C.card ≤ 52) 36 le_rfl
      (at_most spec tail hX)
    have z := two C.card B.card (by omega) mb (by omega)
    exact price.not_ge ((Nat.add_le_add_left u _).trans z)
  · by_contra! sparse
    have deg (x) (hx : x ∈ X) : (C.filter (x ∈ ·)).card ≤ 4 := Nat.le_of_lt_succ (sparse x hx)
    have count : C.card ≤ 49 := scarce spec tail hX deg
    have low : 4 ≤ B.card := by
      obtain ⟨x,hx,s⟩ := star
      have sub : T.filter (x ∈ ·) ⊆ B ∪ C.filter (x ∈ ·) := by
        intro U hu
        obtain ⟨ut,xu⟩ := mem_filter.mp hu
        by_cases g : b ∈ U
        · exact mem_union_left _ (mem_filter.mpr ⟨ut,g⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ut,g⟩,xu⟩)
      have h := (s.trans (card_le_card sub)).trans (card_union_le _ _)
      have := deg x hx
      omega
    have gap (m : ℕ) (lo : 4 ≤ m) (hi : m ≤ 19) :
        (4*m+38)*m + 312 ≤ 132*m := by interval_cases m <;> decide
    have g := gap B.card low mb
    have v : 8*E'.card + 50*D'.card ≤ 87*C.card := vertex_cost spec tail 4 (by decide) deg
    omega

lemma heavy (f : F T D E) (hX : X.card = 37)
    (high : 182*T.card < 8*E.card + 50*D.card) :
    53 ≤ T.card ∧ (∃ a ∈ X, 12 ≤ (T.filter (a ∈ ·)).card) ∧
      (∀ a ∈ X, 24 ≤ (T.filter (a ∉ ·)).card ∧
        ∃ b ∈ X, b ≠ a ∧ 8 ≤ ((T.filter (a ∉ ·)).filter (b ∈ ·)).card) ∧
      ((∃ a ∈ X, ∃ b ∈ X, b ≠ a ∧ 20 ≤ (T.filter (a ∈ ·)).card ∧
          20 ≤ ((T.filter (a ∉ ·)).filter (b ∈ ·)).card) ∨
       (∀ a ∈ X, ∀ b ∈ X, b ≠ a → let C := T.filter (fun U => a ∉ U ∧ b ∉ U)
         15 ≤ C.card ∧ ∃ x ∈ X, 5 ≤ (C.filter (x ∈ ·)).card)) := by
  obtain ⟨budget,mono,table,_,_⟩ := budget_exists
  have once := first_deletion spec f hX high
  refine ⟨?_,?_,fun a ha => (once a ha).2,?_⟩
  · by_contra! few
    have u := cost spec budget mono table f hX (by omega) 36 le_rfl (at_most spec f hX)
    exact high.not_ge (u.trans (table T.card 36 (by omega) le_rfl).1)
  · by_contra! sparse
    exact high.not_ge ((vertex_cost spec f 11 (by decide) (fun x hx => by
      have := sparse x hx
      omega)).trans (Nat.mul_le_mul_right _ (by decide)))
  refine or_iff_not_imp_left.mpr ?_
  intro no
  have ordered (a) (ha : a ∈ X) (b) (hb : b ∈ X) (ne : b ≠ a)
      (le : (T.filter (b ∈ ·)).card ≤ (T.filter (a ∈ ·)).card) :
      let C := T.filter (fun U => a ∉ U ∧ b ∉ U)
      15 ≤ C.card ∧ ∃ x ∈ X, 5 ≤ (C.filter (x ∈ ·)).card := by
    let B := T.filter (a ∉ ·)
    obtain ⟨⟨D',E',tail,h⟩,sz,x,hx,_,deg⟩ := once a ha
    have small : (B.filter (b ∈ ·)).card ≤ 19 := by
      by_contra! big
      have ba : (B.filter (b ∈ ·)).card ≤ (T.filter (a ∈ ·)).card :=
        (card_le_card (filter_subset_filter _ (show B ⊆ T from filter_subset _ _))).trans le
      exact no ⟨a,ha,b,hb,ne,big.trans_le ba,big⟩
    have step := second_deletion spec tail hX h sz ⟨x,hx,deg⟩ b hb small
    simpa only [filter_filter] using step
  intro a ha b hb ne
  rcases le_total (T.filter (b ∈ ·)).card (T.filter (a ∈ ·)).card with h|h
  · exact ordered a ha b hb ne h
  · have symm := ordered b hb a ha ne.symm h
    have flip : T.filter (fun U => b ∉ U ∧ a ∉ U) = T.filter (fun U => a ∉ U ∧ b ∉ U) := by
      apply filter_congr
      exact fun _ _ => and_comm
    rw [flip] at symm
    exact symm

end Counts

-- Adapted from https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H2.lean#L231-L300 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos827.erdos_827.variants.n_five_le.R1.H2.lean#L324-L349 (via LTS Wiki)
theorem rainbow_five (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    (small : ∀ r, let T := (X.powersetCard 3).filter (fun U => c U = r)
      ¬ (53 ≤ T.card ∧ (∃ a ∈ X, 12 ≤ (T.filter (a ∈ ·)).card) ∧
      (∀ a ∈ X, 24 ≤ (T.filter (a ∉ ·)).card ∧
        ∃ b ∈ X, b ≠ a ∧ 8 ≤ ((T.filter (a ∉ ·)).filter (b ∈ ·)).card) ∧
      ((∃ a ∈ X, ∃ b ∈ X, b ≠ a ∧ 20 ≤ (T.filter (a ∈ ·)).card ∧
          20 ≤ ((T.filter (a ∉ ·)).filter (b ∈ ·)).card) ∨
       (∀ a ∈ X, ∀ b ∈ X, b ≠ a → let C := T.filter (fun U => a ∉ U ∧ b ∉ U)
         15 ≤ C.card ∧ ∃ x ∈ X, 5 ≤ (C.filter (x ∈ ·)).card)))) :
    ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  classical
  by_contra! no
  let bad (Y : Finset α) := ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))
  let D := (X.powersetCard 4).filter bad
  let E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D,d⊆Y
  let F := D∪E
  have fd : D ⊆ F := subset_union_left
  have fe : E ⊆ F := subset_union_right
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have eX : E ⊆ X.powersetCard 5 := filter_subset _ _
  have points {Y : Finset α} (hY : Y ∈ F) : Y⊆X := by
    rcases mem_union.mp hY with h|h
    · exact (mem_powersetCard.mp (dX h)).1
    · exact (mem_powersetCard.mp (eX h)).1
  have pick (Y : Finset α) (hY : Y∈F) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        p≠q ∧ c p=c q ∧ p∪q=Y := by
    have hb : bad Y := by
      rcases mem_union.mp hY with h|h
      · exact (mem_filter.mp h).2
      · exact no Y (points hY) (mem_powersetCard.mp (eX h)).2
    change ¬ Set.InjOn _ _ at hb
    simp only [Set.InjOn,not_forall] at hb
    push Not at hb
    obtain ⟨p,hp,q,hq,col,ne⟩ := hb
    obtain ⟨py,sp⟩ := mem_powersetCard.mp hp
    obtain ⟨qy,sq⟩ := mem_powersetCard.mp hq
    have un : p∪q ⊆ Y := union_subset py qy
    have more : 3 < (p∪q).card := by
      by_contra! le
      have ep := eq_of_subset_of_card_le (subset_union_left (s₂ := q)) (show (p∪q).card ≤ p.card by omega)
      have eq := eq_of_subset_of_card_le (subset_union_right (s₁ := p)) (show (p∪q).card ≤ q.card by omega)
      exact ne (ep.trans eq.symm)
    refine ⟨p,q,mem_powersetCard.mpr ⟨py.trans (points hY),sp⟩,
      mem_powersetCard.mpr ⟨qy.trans (points hY),sq⟩,ne,col,?_⟩
    apply eq_of_subset_of_card_le un
    rcases mem_union.mp hY with hd|he
    · rw [(mem_powersetCard.mp (dX hd)).2]; omega
    · have sz := (mem_powersetCard.mp (eX he)).2
      by_contra! lt
      have su : (p∪q).card=4 := by omega
      apply (mem_filter.mp he).2
      refine ⟨p∪q,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans (points hY),su⟩,?_⟩,un⟩
      intro injective
      exact ne (injective (mem_powersetCard.mpr ⟨subset_union_left,sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right,sq⟩) col)
  choose! p q pair using pick
  let I (Y : Finset α) := p Y ∩ q Y
  have iX (Y) (hy : Y∈F) : I Y ⊆ X :=
    inter_subset_left.trans (mem_powersetCard.mp (pair Y hy).1).1
  have ic (Y) (hy : Y∈F) : Y.card+(I Y).card=6 := by
    obtain ⟨hp,hq,_,_,un⟩ := pair Y hy
    simpa only [I,un,(mem_powersetCard.mp hp).2,(mem_powersetCard.mp hq).2] using card_union_add_card_inter (p Y) (q Y)
  let S (B : Finset α) := (X.powersetCard 3).filter (B⊆·)
  let L (B : Finset α) := F.filter fun Y => B⊆I Y
  have bound (B : Finset α) (k : ℕ) (lim : ∀ r, ((S B).filter fun T => c T=r).card ≤ k+1) :
      2*(L B).card ≤ (S B).card*k := by
    apply link_budget (S B) c (L B) p q k _ lim
    intro Y hy
    obtain ⟨yf,bi⟩ := mem_filter.mp hy
    obtain ⟨hp,hq,ne,col,un⟩ := pair Y yf
    exact ⟨mem_filter.mpr ⟨hp,bi.trans inter_subset_left⟩,mem_filter.mpr ⟨hq,bi.trans inter_subset_right⟩,ne,col,un⟩
  have per (B) (hB : B ∈ X.powersetCard 2) : (L B).card ≤ 17 := by
    obtain ⟨bx,sb⟩ := mem_powersetCard.mp hB
    have b := bound B 1 (fun r => edge_fiber X B c r sb (edges B bx sb r))
    have s : (S B).card=35 := by
      dsimp only [S]; rw [card_filter_powersetCard_subset _ _ _ bx (by omega),sb,hX]; decide
    omega
  have dBound : D.card ≤ 11322 := by
    have sub (Y) (h : Y∈D) : I Y ∈ X.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨iX Y (fd h),?_⟩
      have := ic Y (fd h); have := (mem_powersetCard.mp (dX h)).2; omega
    have inequality : D.card ≤ ∑ B ∈ X.powersetCard 2, (L B).card := by
      calc D.card = ∑ Y ∈ D, (1:ℕ) := by simp
           _ ≤ ∑ Y ∈ D, ((X.powersetCard 2).filter (·⊆I Y)).card := sum_le_sum (fun Y h =>
                  card_pos.mpr ⟨I Y,mem_filter.mpr ⟨sub Y h,Subset.rfl⟩⟩)
           _ ≤ _ := by
             rw [exchange D (X.powersetCard 2) (fun Y B => B ⊆ I Y)]
             exact sum_le_sum fun B _ => card_le_card (filter_subset_filter _ fd)
    have b := sum_le_sum per
    rw [sum_const,Nat.nsmul_eq_mul,card_powersetCard,hX] at b
    rw [show Nat.choose 37 2 = 666 by decide] at b
    omega
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D,d⊆Y)
  change _ + E.card = _ at parts
  rw [card_powersetCard,hX] at parts
  rw [show Nat.choose 37 5 = 435897 by decide] at parts
  let P := X.powersetCard 3
  let R := P.image c
  let d (Y : Finset α) := c (p Y)
  let Selected (T D E : Finset (Finset α)) : Prop :=
    T ⊆ X.powersetCard 3 ∧
    (∀ B ∈ X.powersetCard 2, (T.filter (B ⊆ ·)).card ≤ 2) ∧
    (∀ Y ∈ D, Y.card = 4) ∧ (∀ Y ∈ E, Y.card = 5) ∧
    (∀ Y ∈ D ∪ E, p Y ∈ T ∧ q Y ∈ T ∧ p Y ≠ q Y ∧ p Y ∪ q Y = Y) ∧
    (∀ Z ∈ D, ∀ Y ∈ E, ¬ Z ⊆ Y)
  have spec : ∀ T D E, Selected T D E ↔
    T ⊆ X.powersetCard 3 ∧
    (∀ B ∈ X.powersetCard 2, (T.filter (B ⊆ ·)).card ≤ 2) ∧
    (∀ Y ∈ D, Y.card = 4) ∧ (∀ Y ∈ E, Y.card = 5) ∧
    (∀ Y ∈ D ∪ E, p Y ∈ T ∧ q Y ∈ T ∧ p Y ≠ q Y ∧ p Y ∪ q Y = Y) ∧
    (∀ Z ∈ D, ∀ Y ∈ E, ¬ Z ⊆ Y) := fun _ _ _ => Iff.rfl
  have cost (r) (_hr : r ∈ R) :
      8*(E.filter fun Y => d Y = r).card + 50*(D.filter fun Y => d Y = r).card ≤
        182*(P.filter fun U => c U = r).card := by
    have fr : Selected (P.filter fun U => c U = r) (D.filter fun Y => d Y = r)
        (E.filter fun Y => d Y = r) := by
      refine ⟨filter_subset _ _,?_,?_,?_,?_,?_⟩
      · intro B hb
        obtain ⟨bx,sb⟩ := mem_powersetCard.mp hb
        rw [Finset.filter_comm]
        exact edge_fiber X B c r sb (edges B bx sb r)
      · exact fun _ h => (mem_powersetCard.mp (dX (mem_filter.mp h).1)).2
      · exact fun _ h => (mem_powersetCard.mp (eX (mem_filter.mp h).1)).2
      · intro Y hy
        rw [←filter_union] at hy
        obtain ⟨yf,yp⟩ := mem_filter.mp hy
        obtain ⟨hp,hq,ne,col,un⟩ := pair Y yf
        exact ⟨mem_filter.mpr ⟨hp,yp⟩,mem_filter.mpr ⟨hq,col.symm.trans yp⟩,ne,un⟩
      · intro Z hz Y hy zsub
        exact (mem_filter.mp (mem_filter.mp hy).1).2 ⟨Z,(mem_filter.mp hz).1,zsub⟩
    by_contra! high
    exact small r (heavy spec fr hX high)
  have mp : Set.MapsTo c (P : Set (Finset α)) (R : Set ℝ) :=
    fun _ h => mem_image_of_mem c h
  have md : Set.MapsTo d (D : Set (Finset α)) (R : Set ℝ) :=
    fun Y h => mp (pair Y (fd h)).1
  have me : Set.MapsTo d (E : Set (Finset α)) (R : Set ℝ) :=
    fun Y h => mp (pair Y (fe h)).1
  have total := sum_le_sum cost
  have pc : P.card = 7770 := by unfold P; rw [card_powersetCard,hX]; decide
  rw [sum_add_distrib, ←mul_sum, ←mul_sum, ←mul_sum, ←card_eq_sum_card_fiberwise me,
    ←card_eq_sum_card_fiberwise md, ←card_eq_sum_card_fiberwise mp, pc] at total
  omega

end OMA.StarDeletion827

namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R2
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- One radius has two stars on disjoint families of at least 20 triangles each.
The second family avoids the first center point. -/
def H1 : Prop :=
  ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∀ r : ℝ, let T := (X.powersetCard 3).filter (fun U => OnCircleOfRadius U r)
    53 ≤ T.card →
    (∃ a ∈ X, 12 ≤ (T.filter (a ∈ ·)).card) →
    (∀ a ∈ X, 24 ≤ (T.filter (a ∉ ·)).card ∧
      ∃ b ∈ X, b ≠ a ∧ 8 ≤ ((T.filter (a ∉ ·)).filter (b ∈ ·)).card) →
    (∃ a ∈ X, ∃ b ∈ X, b ≠ a ∧ 20 ≤ (T.filter (a ∈ ·)).card ∧
      20 ≤ ((T.filter (a ∉ ·)).filter (b ∈ ·)).card) →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- In the absence of two such stars, every deletion of two points preserves
at least 15 triangles of that radius, with at least five through one point. -/
def H2 : Prop :=
  ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  23310 ≤ ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
    (((X.powersetCard 3).filter (fun U => a ∈ U ∧
      ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 12) →
  (∃ a ∈ X, ∃ r s : ℝ, r ≠ s ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) r)).card ∧
    13 ≤ (((X.erase a).powersetCard 2).filter (fun B => OnCircleOfRadius (insert a B) s)).card) →
  ∀ r : ℝ, let T := (X.powersetCard 3).filter (fun U => OnCircleOfRadius U r)
    53 ≤ T.card →
    (∃ a ∈ X, 12 ≤ (T.filter (a ∈ ·)).card) →
    (∀ a ∈ X, 24 ≤ (T.filter (a ∉ ·)).card ∧
      ∃ b ∈ X, b ≠ a ∧ 8 ≤ ((T.filter (a ∉ ·)).filter (b ∈ ·)).card) →
    ¬ (∃ a ∈ X, ∃ b ∈ X, b ≠ a ∧ 20 ≤ (T.filter (a ∈ ·)).card ∧
      20 ≤ ((T.filter (a ∉ ·)).filter (b ∈ ·)).card) →
    (∀ a ∈ X, ∀ b ∈ X, b ≠ a → let C := T.filter (fun U => a ∉ U ∧ b ∉ U)
      15 ≤ C.card ∧ ∃ x ∈ X, 5 ≤ (C.filter (x ∈ ·)).card) →
    ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3.H1 := by
  intro concentrated spread X hX gp excess dense
  obtain ⟨c,hc,edges⟩ := Erdos827RefinedGeo.radius_coloring X gp
  by_contra bad
  have small (r : ℝ) :
      let T := (X.powersetCard 3).filter (fun U => c U = r)
      ¬ (53 ≤ T.card ∧ (∃ a ∈ X, 12 ≤ (T.filter (a ∈ ·)).card) ∧
      (∀ a ∈ X, 24 ≤ (T.filter (a ∉ ·)).card ∧
        ∃ b ∈ X, b ≠ a ∧ 8 ≤ ((T.filter (a ∉ ·)).filter (b ∈ ·)).card) ∧
      ((∃ a ∈ X, ∃ b ∈ X, b ≠ a ∧ 20 ≤ (T.filter (a ∈ ·)).card ∧
          20 ≤ ((T.filter (a ∉ ·)).filter (b ∈ ·)).card) ∨
       (∀ a ∈ X, ∀ b ∈ X, b ≠ a → let C := T.filter (fun U => a ∉ U ∧ b ∉ U)
         15 ≤ C.card ∧ ∃ x ∈ X, 5 ≤ (C.filter (x ∈ ·)).card))) := by
    have eq : ((X.powersetCard 3).filter fun U => c U = r) =
        ((X.powersetCard 3).filter fun U => OnCircleOfRadius U r) := by
      apply filter_congr
      intro U hu
      obtain ⟨ux,su⟩ := mem_powersetCard.mp hu
      exact hc U ux su r
    simp only [eq]
    rintro ⟨size,star,one,either⟩
    apply bad
    let T := (X.powersetCard 3).filter (fun U => OnCircleOfRadius U r)
    by_cases rich : (∃ a ∈ X, ∃ b ∈ X, b ≠ a ∧ 20 ≤ (T.filter (a ∈ ·)).card ∧
      20 ≤ ((T.filter (a ∉ ·)).filter (b ∈ ·)).card)
    · exact concentrated X hX gp excess dense r size star one rich
    · exact spread X hX gp excess dense r size star one rich (either.resolve_left rich)
  obtain ⟨Y,yx,y5,inj⟩ := OMA.StarDeletion827.rainbow_five X c hX edges small
  apply bad
  refine ⟨Y,yx,y5,?_⟩
  intro T ty U uy t3 u3 ne r ht hu
  have eq := ((hc T (ty.trans yx) t3 r).mpr ht).trans ((hc U (uy.trans yx) u3 r).mpr hu).symm
  exact ne (inj (mem_powersetCard.mpr ⟨ty,t3⟩) (mem_powersetCard.mpr ⟨uy,u3⟩) eq)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R2
