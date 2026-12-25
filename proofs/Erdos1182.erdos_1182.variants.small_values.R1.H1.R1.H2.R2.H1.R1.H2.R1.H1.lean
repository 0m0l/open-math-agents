import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1

-- Credit: @wholien
/-! A triangle-free graph on thirteen vertices contains the seven-slot template
in its complement. We work around a maximum independent set. -/
open Finset OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1
open scoped Classical

namespace SevenTree
abbrev V := Fin 13
variable {C : SimpleGraph V} {I : Finset V}

def Good (C : SimpleGraph V) (I : Finset V) := ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y

def Fits (C : SimpleGraph V) := ∃ e : Fin 7 ↪ V, ∀ i j, i ≠ j →
  (8757838336 : ℕ).testBit ((min i j).val * 7 + (max i j).val) = false → ¬ C.Adj (e i) (e j)

-- The permitted edges form the path b-x-y-z-c with a leaf d at y, and an isolate a.
set_option maxHeartbeats 1500000 in
lemma slots (a b x y z c d : V) (hd : [a,b,x,y,z,c,d].Nodup)
    (h : ¬ C.Adj a b ∧ ¬ C.Adj a x ∧ ¬ C.Adj a y ∧ ¬ C.Adj a z ∧ ¬ C.Adj a c ∧ ¬ C.Adj a d ∧
      ¬ C.Adj b y ∧ ¬ C.Adj b z ∧ ¬ C.Adj b c ∧ ¬ C.Adj b d ∧
      ¬ C.Adj x z ∧ ¬ C.Adj x c ∧ ¬ C.Adj x d ∧ ¬ C.Adj y c ∧ ¬ C.Adj z d ∧ ¬ C.Adj c d) : Fits C := by
  let f : Fin 7 → V := ![a,b,x,y,z,c,d]
  simp at hd
  have inj : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f] <;> grind
  have forward (i j : Fin 7) (lt : i < j)
      (hm : (8757838336 : ℕ).testBit (i.val * 7 + j.val) = false) : ¬ C.Adj (f i) (f j) := by
    fin_cases i <;> fin_cases j <;> first | exact (absurd lt (by decide)) | exact (absurd hm (by decide)) | simp [f]; grind
  refine ⟨⟨f,inj⟩, fun i j hij hm => ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hm
    exact forward i j hlt hm
  · rw [min_eq_right hlt.le, max_eq_left hlt.le] at hm
    exact fun e => forward j i hlt hm e.symm

lemma add_free {v : V} (hi : Good C I) (h : ∀ z ∈ I, ¬ C.Adj v z) : Good C (insert v I) := by
  unfold Good at *
  grind [SimpleGraph.adj_comm, SimpleGraph.irrefl]

lemma edge_out (hmax : ∀ J, Good C J → J.card ≤ I.card) (hc : I.card ≤ 6) :
    ∃ x ∈ Iᶜ, ∃ y ∈ Iᶜ, C.Adj x y := by
  by_contra! h
  have hh := hmax Iᶜ h
  rw [card_compl, Fintype.card_fin] at hh
  omega

lemma six (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 6)
    (hmax : ∀ J, Good C J → J.card ≤ 6) : Fits C := by
  obtain ⟨x,hx,y,hy,hxy⟩ := edge_out (I := I) (by rw [hc]; exact hmax) hc.le
  have hex : ∃ v ∉ I, 3 ≤ (I.filter fun z => ¬ C.Adj v z).card := by
    have sub : I.filter (C.Adj x) ⊆ I.filter (fun z => ¬ C.Adj y z) := by
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp hz).1, not_adj_of_cliqueFree_three ht hxy (mem_filter.mp hz).2⟩
    by_cases h : 3 ≤ (I.filter (C.Adj x)).card
    · exact ⟨y, mem_compl.mp hy, h.trans (card_le_card sub)⟩
    · refine ⟨x, mem_compl.mp hx, ?_⟩
      have := card_filter_add_card_filter_not (s := I) (C.Adj x)
      omega
  obtain ⟨v,hv,hv3⟩ := hex
  obtain ⟨A,ha,hA⟩ := exists_subset_card_eq hv3
  have hB : (I \ A).card = 3 := by rw [card_sdiff_of_subset (ha.trans (filter_subset _ _)), hc, hA]
  obtain ⟨a,b,c,_,_,_,he⟩ := card_eq_three.mp hA
  obtain ⟨x,y,z,_,_,_,hf⟩ := card_eq_three.mp hB
  subst A
  simp only [insert_subset_iff, singleton_subset_iff, mem_filter] at ha
  have hsub := (show {x,y,z} ⊆ I \ {a,b,c} by rw [hf])
  simp only [insert_subset_iff, singleton_subset_iff, mem_sdiff, mem_insert, mem_singleton] at hsub
  unfold Good at hi
  apply slots a b x v y c z
  · simp; grind
  · grind [SimpleGraph.adj_comm]

noncomputable def nb (C : SimpleGraph V) (I : Finset V) (x : V) := I.filter (C.Adj x)

lemma meet {x y : V} (ht : C.CliqueFree 3) (he : C.Adj x y) :
    Disjoint (nb C I x) (nb C I y) := by
  apply disjoint_left.mpr
  intro v hv hw
  exact not_adj_of_cliqueFree_three ht he (mem_filter.mp hv).2 (mem_filter.mp hw).2

lemma touches {x : V} (hi : Good C I) (hm : ∀ J, Good C J → J.card ≤ I.card) (hx : x ∉ I) :
    1 ≤ (nb C I x).card := by
  by_contra! h
  have he : ∀ z ∈ I, ¬ C.Adj x z := by
    intro z hz e
    exact (not_lt.mpr (one_le_card.mpr ⟨z,mem_filter.mpr ⟨hz,e⟩⟩ : 1 ≤ (nb C I x).card)) h
  have := hm _ (add_free hi he)
  rw [card_insert_of_notMem hx] at this
  omega

lemma two_left {a b c : V} (hc : I.card = 5) (ha : a ∈ I) (hb : b ∈ I) (hc' : c ∈ I)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ d ∈ I, ∃ e ∈ I, d ≠ e ∧ d ∉ ({a,b,c} : Finset V) ∧ e ∉ ({a,b,c} : Finset V) := by
  have hs : ({a,b,c} : Finset V) ⊆ I := by grind
  have ht : (I \ {a,b,c}).card = 2 := by
    rw [card_sdiff_of_subset hs, hc]; simp [hab,hac,hbc]
  obtain ⟨d,e,hde,h⟩ := card_eq_two.mp ht
  have hd : d ∈ I \ {a,b,c} := by rw [h]; simp
  have he : e ∈ I \ {a,b,c} := by rw [h]; simp
  exact ⟨d,(mem_sdiff.mp hd).1,e,(mem_sdiff.mp he).1,hde,(mem_sdiff.mp hd).2,(mem_sdiff.mp he).2⟩

lemma pad {A B : Finset V} {t : V} (hc : I.card = 5) (hA : A ⊆ I) (ht : t ∈ A)
    (ha : A.card ≤ 2) (hb : B.card ≤ 2) (h : ∀ z ∈ A, z ∈ B → z = t) :
    ∃ b ∈ I, b ≠ t ∧ b ∉ B ∧ A ⊆ {t,b} := by
  by_cases he : ∃ b ∈ A, b ≠ t
  · obtain ⟨b,hb',hne⟩ := he
    have hs : ({t,b} : Finset V) ⊆ A := by grind
    have eq := eq_of_subset_of_card_le hs (by simpa [hne.symm] using ha)
    exact ⟨b,hA hb',hne,fun he => hne (h _ hb' he),eq.ge⟩
  · obtain ⟨b,bi,bn⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert t B).card < I.card from lt_of_le_of_lt (card_insert_le _ _) (by omega))
    exact ⟨b,bi,by grind,by grind,by grind⟩

-- Two small traces sharing just one vertex fit on opposite arms of the path.
lemma overlap {x z t : V} (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (hx : x ∉ I) (hz : z ∉ I) (hne : x ≠ z)
    (hx2 : (nb C I x).card ≤ 2) (hz2 : (nb C I z).card ≤ 2)
    (tx : t ∈ nb C I x) (tz : t ∈ nb C I z)
    (uniq : ∀ w ∈ nb C I x, w ∈ nb C I z → w = t) : Fits C := by
  have xz : ¬ C.Adj x z := fun e => disjoint_left.mp (meet ht e) tx tz
  obtain ⟨b,bi,bt,bn,bs⟩ := pad hc (filter_subset _ _) tx hx2 hz2 uniq
  have hbt : ({t,b} : Finset V).card ≤ 2 := by simp [bt.symm]
  obtain ⟨c,ci,ct,cn,cs⟩ := pad (A := nb C I z) hc (filter_subset _ _) tz hz2 hbt (by grind)
  obtain ⟨a,ai,d,di,ad,an,dn⟩ := two_left hc (mem_filter.mp tx).1 bi ci bt.symm ct.symm (by grind)
  have ti := (mem_filter.mp tx).1
  have bx (w) (hw : w ∈ I) (e : C.Adj x w) := bs (mem_filter.mpr ⟨hw,e⟩)
  have cz (w) (hw : w ∈ I) (e : C.Adj z w) := cs (mem_filter.mpr ⟨hw,e⟩)
  unfold Good at hi
  apply slots a b x t z c d
  · simp; grind
  · grind [SimpleGraph.adj_comm]

lemma single {x y : V} (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (hx : x ∉ I) (hy : y ∉ I) (hne : x ≠ y)
    (hx1 : (nb C I x).card = 1) (hy2 : (nb C I y).card ≤ 2) : Fits C := by
  obtain ⟨b,hb⟩ := card_eq_one.mp hx1
  have bx : b ∈ nb C I x := by simp [hb]
  by_cases hby : b ∈ nb C I y
  · exact overlap ht hi hc hx hy hne (by omega) hy2 bx hby (by simp [hb])
  have bi := (mem_filter.mp bx).1
  have sub : nb C I y ⊆ I.erase b := by
    intro w hw
    exact mem_erase.mpr ⟨by grind, (mem_filter.mp hw).1⟩
  obtain ⟨B,hB,hs,hcB⟩ := exists_subsuperset_card_eq sub hy2 (by rw [card_erase_of_mem bi]; omega)
  obtain ⟨z,d,zd,he⟩ := card_eq_two.mp hcB
  subst B
  simp only [insert_subset_iff, singleton_subset_iff, mem_erase] at hs
  obtain ⟨a,ai,c,ci,ac,an,cn⟩ := two_left hc bi hs.1.2 hs.2.2 hs.1.1.symm hs.2.1.symm zd
  have ex (w) (hw : w ∈ I) (e : C.Adj x w) : w = b := by
    have : w ∈ nb C I x := mem_filter.mpr ⟨hw,e⟩
    simpa [hb] using this
  have ey (w) (hw : w ∈ I) (e : C.Adj y w) := hB (mem_filter.mpr ⟨hw,e⟩)
  unfold Good at hi
  apply slots a b x y z c d
  · simp; grind
  · grind [SimpleGraph.adj_comm]

lemma trace_sub (C : SimpleGraph V) (I : Finset V) (x : V) : nb C I x ⊆ I := filter_subset _ _

lemma joint {x y : V} (ht : C.CliqueFree 3) (he : C.Adj x y) :
    (nb C I x).card + (nb C I y).card ≤ I.card := by
  rw [← card_union_of_disjoint (meet ht he)]
  exact card_le_card (union_subset (trace_sub _ _ _) (trace_sub _ _ _))

-- At least three exterior vertices have traces of size at most two:
-- all vertices with larger traces are mutually nonadjacent.
lemma low_count (ht : C.CliqueFree 3) (hc : I.card = 5) (hm : ∀ J, Good C J → J.card ≤ 5) :
    3 ≤ (Iᶜ.filter fun x => (nb C I x).card ≤ 2).card := by
  have hg : Good C (Iᶜ.filter fun x => ¬ (nb C I x).card ≤ 2) := by
    intro x hx y hy e
    have := joint (I := I) ht e
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    omega
  have := hm _ hg
  have := card_filter_add_card_filter_not (s := Iᶜ) (fun x => (nb C I x).card ≤ 2)
  rw [card_compl, Fintype.card_fin, hc] at this
  omega

lemma lower (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (hm : ∀ J, Good C J → J.card ≤ 5) (bad : ¬ Fits C) {x : V} (hx : x ∉ I) :
    2 ≤ (nb C I x).card := by
  have h := touches hi (by rw [hc]; exact hm) hx
  by_contra! hlt
  obtain ⟨y,hy,hn⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_lt_of_le (show ({x} : Finset V).card < 3 by simp) (low_count ht hc hm))
  exact bad (single ht hi hc hx (mem_compl.mp (mem_filter.mp hy).1) (by grind) (by omega) (mem_filter.mp hy).2)

lemma same_or_disjoint (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (bad : ¬ Fits C) {x y : V} (hx : x ∉ I) (hy : y ∉ I)
    (ax : (nb C I x).card = 2) (ay : (nb C I y).card = 2) (ne : nb C I x ≠ nb C I y) :
    Disjoint (nb C I x) (nb C I y) := by
  apply disjoint_left.mpr
  intro t tx ty
  apply bad (overlap ht hi hc hx hy (by grind) ax.le ay.le tx ty ?_)
  intro w wx wy
  by_contra hwt
  have c : ({w,t} : Finset V).card = 2 := by simp [hwt]
  exact ne ((eq_of_subset_of_card_le (show ({w,t} : Finset V) ⊆ nb C I x by grind) (by omega)).symm.trans
    (eq_of_subset_of_card_le (show ({w,t} : Finset V) ⊆ nb C I y by grind) (by omega)))

lemma twins (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (hm : ∀ J, Good C J → J.card ≤ 5) (bad : ¬ Fits C) :
    ∃ x ∉ I, ∃ y ∉ I, x ≠ y ∧ nb C I x = nb C I y ∧ (nb C I x).card = 2 := by
  let L := Iᶜ.filter fun x => (nb C I x).card ≤ 2
  have out (x) (hx : x ∈ L) : x ∉ I := mem_compl.mp (mem_filter.mp hx).1
  have size (x) (hx : x ∈ L) : (nb C I x).card = 2 :=
    le_antisymm (mem_filter.mp hx).2 (lower ht hi hc hm bad (out x hx))
  by_contra! hn
  have dis (x) (hx : x ∈ L) (y) (hy : y ∈ L) (h : x ≠ y) : Disjoint (nb C I x) (nb C I y) :=
    same_or_disjoint ht hi hc bad (out x hx) (out y hy) (size x hx) (size y hy)
      (fun eq => hn x (out x hx) y (out y hy) h eq (size x hx))
  have hsum := card_biUnion (s := L) (t := nb C I) dis
  have hs : L.biUnion (nb C I) ⊆ I := by
    intro t h
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
    exact trace_sub _ _ _ hx
  have hle := card_le_card hs
  rw [hsum, sum_congr rfl size, sum_const, smul_eq_mul] at hle
  have hl : 3 ≤ L.card := low_count ht hc hm
  omega

-- Swap the twins for their two shared neighbors. Every other vertex must
-- still see two members of the resulting independent set.
lemma five (ht : C.CliqueFree 3) (hi : Good C I) (hc : I.card = 5)
    (hm : ∀ J, Good C J → J.card ≤ 5) : Fits C := by
  by_contra bad
  obtain ⟨x,hx,y,hy,ne,eq,sz⟩ := twins ht hi hc hm bad
  let A := nb C I x
  let B := I \ A
  have bs : B.card = 3 := by rw [show B = I \ A from rfl, card_sdiff_of_subset (trace_sub _ _ _), hc, sz]
  have free (v) (hv : nb C I v = A) (z) (hz : z ∈ B) : ¬ C.Adj v z := by
    intro e
    exact (mem_sdiff.mp hz).2 (hv ▸ (show z ∈ nb C I v from mem_filter.mpr ⟨(mem_sdiff.mp hz).1,e⟩))
  have apart {v w} (hv : nb C I v = A) (hw : nb C I w = A) : ¬ C.Adj v w := by
    intro e
    have h := meet (I := I) ht e
    rw [hv,hw,disjoint_self] at h
    have : A.card = 0 := card_eq_zero.mpr h
    exact absurd (this.symm.trans sz) (by decide)
  let J := insert x (insert y B)
  have hj : Good C J := by
    apply add_free (add_free (fun _ h _ k => hi _ (mem_sdiff.mp h).1 _ (mem_sdiff.mp k).1) (free y eq.symm))
    simpa [B] using And.intro (apart (v := x) rfl eq.symm) (free x rfl)
  have jc : J.card = 5 := by simp [J,card_insert_of_notMem, ne, show x ∉ B by simp [B,hx], show y ∉ B by simp [B,hy],bs]
  let K := insert x (insert y I)
  have kc : K.card = 7 := by simp [K,ne,hx,hy,hc]
  have out (v) (hv : v ∈ Kᶜ) : v ∉ I ∧ v ∉ J := by simp [K] at hv; simp [J,B,hv]
  have left (v) (hv : v ∈ Kᶜ) : 2 ≤ (nb C B v).card := by
    by_cases h : Disjoint (nb C I v) A
    · apply (lower ht hi hc hm bad (out v hv).1).trans
      apply card_le_card
      intro t ht'
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp ht').1,disjoint_left.mp h ht'⟩,(mem_filter.mp ht').2⟩
    · have no (w) (hw : nb C I w = A) : ¬ C.Adj v w := fun e => h (hw ▸ meet (I := I) ht e)
      apply (lower ht hj jc hm bad (out v hv).2).trans
      apply card_le_card
      simp [nb,J,filter_insert,no x rfl,no y eq.symm]
  have good : Good C Kᶜ := by
    intro v hv w hw e
    have := joint (I := B) ht e
    have := left v hv
    have := left w hw
    omega
  have := hm _ good
  rw [card_compl,Fintype.card_fin,kc] at this
  omega

-- Otherwise every pair at distance two has degrees four and a unique
-- common neighbor. Its second neighborhoods would need too many vertices.
lemma pair (ht : C.CliqueFree 3) (hm : ∀ J, Good C J → J.card ≤ 4) :
    ∃ a v : V, a ≠ v ∧ ¬ C.Adj a v ∧ (C.neighborFinset a ∪ C.neighborFinset v).card ≤ 6 := by
  let N := C.neighborFinset
  have bound (a) : (N a).card ≤ 4 := hm _ (neighbor_indep ht a)
  by_contra! no
  have big (a) : 3 ≤ (N a).card := by
    obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
      (show (insert a (N a)).card < (univ : Finset V).card by
        have := card_insert_le a (N a); have := bound a; simp [V]; omega)
    simp [N] at hv
    have h : 6 < (N a ∪ N v).card := no a v (Ne.symm hv.1) hv.2
    have := card_union_le (N a) (N v)
    have := bound v
    omega
  have shared (a v w) (hv : v ∈ N a) (hw : w ∈ N a) (ne : v ≠ w) :
      (N v).card = 4 ∧ N v ∩ N w = {a} := by
    have h : 6 < (N v ∪ N w).card := no v w ne (neighbor_indep ht a v hv w hw)
    have sub : ({a} : Finset V) ⊆ N v ∩ N w := by
      simp [N,SimpleGraph.adj_comm] at hv hw ⊢; grind
    have l := card_le_card sub
    rw [card_singleton] at l
    have := card_union_add_card_inter (N v) (N w)
    have := bound v
    have := bound w
    exact ⟨by omega,(eq_of_subset_of_card_le sub (by rw [card_singleton]; omega)).symm⟩
  have deg (v) : (N v).card = 4 := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (N v).card by have := big v; omega)
    obtain ⟨w,hw,hn⟩ := exists_mem_notMem_of_card_lt_card
      (show ({v} : Finset V).card < (N a).card by rw [card_singleton]; have := big a; omega)
    exact (shared a v w ((C.mem_neighborFinset a v).mpr ((C.mem_neighborFinset v a).mp ha).symm) hw (by grind)).1
  let a : V := 0
  let T := fun v => (N v).erase a
  have dis (v) (hv : v ∈ N a) (w) (hw : w ∈ N a) (ne : v ≠ w) : Disjoint (T v) (T w) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have h : z ∈ N v ∩ N w := mem_inter.mpr ⟨mem_of_mem_erase hz,mem_of_mem_erase hz'⟩
    rw [(shared a v w hv hw ne).2,mem_singleton] at h
    exact (mem_erase.mp hz).1 h
  have size (v) (hv : v ∈ N a) : (T v).card = 3 := by
    have ha : a ∈ N v := (C.mem_neighborFinset v a).mpr ((C.mem_neighborFinset a v).mp hv).symm
    simp [T,card_erase_of_mem ha,deg]
  have sub : (N a).biUnion T ⊆ (N a)ᶜ := by
    intro z hz
    obtain ⟨v,hv,hz⟩ := mem_biUnion.mp hz
    exact mem_compl.mpr fun h => neighbor_indep ht a v hv z h ((C.mem_neighborFinset v z).mp (mem_of_mem_erase hz))
  have h := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul,card_compl,deg,Fintype.card_fin] at h
  omega

-- Five common nonneighbors have neither a triangle nor an independent
-- triple. Delete a neighbor of x (if possible) to leave a four-vertex path.
set_option maxHeartbeats 1200000 in
lemma path (ht : C.CliqueFree 3) (hc : I.card = 5) (x : V)
    (small : ∀ J ⊆ I, Good C J → J.card ≤ 2) :
    ∃ b ∈ I, ∃ u ∈ I, ∃ t ∈ I, ∃ d ∈ I, [b,u,t,d].Nodup ∧
      ¬ C.Adj b t ∧ ¬ C.Adj b d ∧ ¬ C.Adj u d ∧ ¬ C.Adj x b ∧ ¬ C.Adj x u ∧ ¬ C.Adj x d := by
  have triple (r p q : V) (hr : r ∈ I) (hp : p ∈ I) (hq : q ∈ I) (rp : r ≠ p)
      (rq : r ≠ q) (pq : p ≠ q) (e : ¬ C.Adj r p) (f : ¬ C.Adj r q) : C.Adj p q := by
    by_contra g
    have h := small {r,p,q} (by grind) (by unfold Good; grind [SimpleGraph.adj_comm,SimpleGraph.irrefl])
    simp [rp,rq,pq] at h
  obtain ⟨r,hr,rx⟩ : ∃ r ∈ I, ∀ z ∈ I, C.Adj x z → C.Adj x r := by
    by_cases ex : ∃ z ∈ I, C.Adj x z
    · obtain ⟨r,hr,e⟩ := ex; exact ⟨r,hr,fun _ _ _ => e⟩
    obtain ⟨r,hr⟩ := card_pos.mp (show 0 < I.card by omega)
    exact ⟨r,hr,by grind⟩
  have bound := small (nb C I r) (trace_sub _ _ _) (fun _ h _ k =>
    not_adj_of_cliqueFree_three ht (mem_filter.mp h).2 (mem_filter.mp k).2)
  have h2 : 1 < ((I.erase r) \ nb C I r).card := by
    have sub : nb C I r ⊆ I.erase r := fun _ h => mem_erase.mpr ⟨(mem_filter.mp h).2.ne', (mem_filter.mp h).1⟩
    rw [card_sdiff_of_subset sub,card_erase_of_mem hr]; omega
  obtain ⟨p,q,hp,hq,pq⟩ := one_lt_card_iff.mp h2
  simp only [mem_sdiff,mem_erase,nb,mem_filter] at hp hq
  have ep := triple r p q hr hp.1.2 hq.1.2 hp.1.1.symm hq.1.1.symm pq (by grind) (by grind)
  obtain ⟨u,t,hu,ht',ut,xu,eu⟩ : ∃ u t, u ∈ I ∧ t ∈ I ∧ u ≠ t ∧ ¬ C.Adj x u ∧
      (r ≠ u ∧ r ≠ t ∧ ¬ C.Adj r u ∧ ¬ C.Adj r t ∧ C.Adj u t) := by
    by_cases xp : C.Adj x p
    · have := not_adj_of_cliqueFree_three ht xp.symm ep
      exact ⟨q,p,by grind [SimpleGraph.adj_comm]⟩
    exact ⟨p,q,by grind⟩
  obtain ⟨b,hb,d,hd,bd,bn,dn⟩ := two_left hc hr hu ht' eu.1 eu.2.1 ut
  simp at bn dn
  have forced (z) (hz : z ∈ I) (zr : z ≠ r) (zu : z ≠ u) (zt : z ≠ t) : C.Adj r z := by
    by_contra h
    exact not_adj_of_cliqueFree_three ht (triple r z u hr hz hu zr.symm eu.1 zu h eu.2.2.1)
      (triple r z t hr hz ht' zr.symm eu.2.1 zt h eu.2.2.2.1) eu.2.2.2.2
  have rb := forced b hb (by grind) (by grind) (by grind)
  have rd := forced d hd (by grind) (by grind) (by grind)
  have xb : ¬ C.Adj x b := fun e => not_adj_of_cliqueFree_three ht (rx b hb e) e rb
  have xd : ¬ C.Adj x d := fun e => not_adj_of_cliqueFree_three ht (rx d hd e) e rd
  have ebd := not_adj_of_cliqueFree_three ht rb rd
  by_cases bt : C.Adj b t
  · have bu := not_adj_of_cliqueFree_three ht bt.symm eu.2.2.2.2.symm
    have ud : C.Adj u d := by
      by_contra h
      exact ebd (triple u b d hu hb hd (by grind) (by grind) bd (fun e => bu e.symm) h)
    have dt := not_adj_of_cliqueFree_three ht ud eu.2.2.2.2
    exact ⟨d,hd,u,hu,t,ht',b,hb,by simp; grind [SimpleGraph.adj_comm]⟩
  have td : C.Adj t d := by
    by_contra h
    exact ebd (triple t b d ht' hb hd (by grind) (by grind) bd (by grind [SimpleGraph.adj_comm]) h)
  have ud := not_adj_of_cliqueFree_three ht eu.2.2.2.2.symm td
  exact ⟨b,hb,u,hu,t,ht',d,hd,by simp; grind⟩

lemma four (ht : C.CliqueFree 3) (hm : ∀ J, Good C J → J.card ≤ 4) : Fits C := by
  obtain ⟨a,v,av,e,h⟩ := pair ht hm
  let U := C.neighborFinset a ∪ C.neighborFinset v
  have many : 5 ≤ (insert a (insert v U))ᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    have := card_insert_le a (insert v U)
    have := card_insert_le v U
    change U.card ≤ 6 at h
    omega
  obtain ⟨S,hs,sc⟩ := exists_subset_card_eq many
  have ok (z) (hz : z ∈ S) : z ≠ a ∧ z ≠ v ∧ ¬ C.Adj a z ∧ ¬ C.Adj v z := by
    simpa [U] using hs hz
  have small (J) (hj : J ⊆ S) (gj : Good C J) : J.card ≤ 2 := by
    have va : v ∉ J := fun h => (ok v (hj h)).2.1 rfl
    have aa : a ∉ insert v J := by simp [av,show a ∉ J from fun h => (ok a (hj h)).1 rfl]
    have g := add_free gj (v := v) (fun z hz => (ok z (hj hz)).2.2.2)
    have l := hm _ (add_free g (v := a) (by simp [e]; exact fun z hz => (ok z (hj hz)).2.2.1))
    rw [card_insert_of_notMem aa,card_insert_of_notMem va] at l
    omega
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert a (insert v (S ∪ C.neighborFinset a))).card < (univ : Finset V).card by
      have := card_insert_le a (insert v (S ∪ C.neighborFinset a))
      have := card_insert_le v (S ∪ C.neighborFinset a)
      have := card_union_le S (C.neighborFinset a)
      have := hm _ (neighbor_indep ht a)
      rw [card_univ,Fintype.card_fin]; omega)
  simp at hx
  obtain ⟨b,hb,u,hu,t,ht',d,hd,nd,edges⟩ := path ht sc x small
  simp at nd
  apply slots a b u t x v d
  · simp; grind
  · grind [SimpleGraph.adj_comm]

end SevenTree

open SevenTree

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro C ht
  change Fits C
  by_cases h7 : ∃ J, Good C J ∧ 7 ≤ J.card
  · obtain ⟨J,hj,s⟩ := h7
    exact emb_of_finset (mask := 8757838336) C J s hj
  push Not at h7
  by_cases h6 : ∃ J, Good C J ∧ 6 ≤ J.card
  · obtain ⟨J,hj,s⟩ := h6
    exact six ht hj (by have := h7 J hj; omega) (fun K hk => Nat.le_of_lt_succ (h7 K hk))
  push Not at h6
  by_cases h5 : ∃ J, Good C J ∧ 5 ≤ J.card
  · obtain ⟨J,hj,s⟩ := h5
    exact five ht hj (by have := h6 J hj; omega) (fun K hk => Nat.le_of_lt_succ (h6 K hk))
  push Not at h5
  exact four ht (fun K hk => Nat.le_of_lt_succ (h5 K hk))
