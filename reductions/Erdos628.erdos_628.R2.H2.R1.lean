import OMAReductions.R_Erdos628_erdos_628_R2

/- Erdős 628. Critical induced sets at complementary thresholds.
   Credit: @rafajero.
   Reduction of Erdos628.erdos_628.R2.H2. For either orientation the proof forces
   a nonedge exchange between complementary extremal sets, including a vertex
   outside both critical witnesses. The numerical input is the critical-graph
   bound derived from Gallai in our earlier Burr work. It uses the R2.H1 proof
   by @YevhenDiachenko0, PR 257698. This leaves the structural obstruction open.
   Source of the chromatic rank laws: @aptimass, R2.
   The rank part works for every monotone subadditive function bounded by cardinality. -/

namespace OMA.R_Erdos628_erdos_628_R2_H2_R1

section
open Finset
open OMA.R_Erdos628_erdos_628_R2

variable {V : Type} [DecidableEq V] {r : Finset V → ℕ} {W A B : Finset V} {a b : ℕ}

theorem flipSide
    (ns : ∀ S ⊆ W, a ≤ r S → r (W \ S) < b) :
    ∀ S ⊆ W, b ≤ r S → r (W \ S) < a := by
  intro S sub hs
  by_contra! bad
  have h := ns (W \ S) sdiff_subset bad
  rw [Finset.sdiff_sdiff_eq_self sub] at h
  exact (not_lt.mpr hs) h

theorem rankCore (small : ∀ S, r S ≤ S.card)
    (un : ∀ S T, r (S ∪ T) ≤ r S + r T)
    (hi : a ≤ r A) :
    ∃ C ⊆ A, r C = a ∧ ∀ x ∈ C, r (C.erase x) < a := by
  let F := A.powerset.filter fun C => a ≤ r C
  obtain ⟨C, hC, hm⟩ := exists_min_image F Finset.card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hi⟩⟩
  obtain ⟨s,h⟩ := mem_filter.mp hC
  have sc := mem_powerset.mp s
  have crit : ∀ x ∈ C, r (C.erase x) < a := by
    intro x hx
    by_contra! hn
    exact (not_le.mpr (card_lt_card (erase_ssubset hx))) (hm (C.erase x)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset x C).trans sc),hn⟩))
  refine ⟨C, sc, le_antisymm ?_ h, crit⟩
  by_cases hc : C.Nonempty
  · obtain ⟨x,hx⟩ := hc
    have u := un {x} (C.erase x)
    rw [singleton_union, insert_erase hx] at u
    have l := small {x}
    rw [card_singleton] at l
    have := crit x hx
    omega
  · have := small C
    rw [not_nonempty_iff_eq_empty.mp hc,card_empty] at this
    rw [not_nonempty_iff_eq_empty.mp hc]
    omega

theorem criticalComplement
    (small : ∀ S, r S ≤ S.card)
    (un : ∀ S T, r (S ∪ T) ≤ r S + r T)
    (bal : a + b = r W + 1) (hb : 0 < b)
    (ns : ∀ S ⊆ W, a ≤ r S → r (W \ S) < b)
    (sub : A ⊆ W) (lo : r A < a) (full : ∀ x ∈ W \ A, a ≤ r (insert x A)) :
    r A + 1 = a ∧ r (W \ A) = b ∧ ∀ x ∈ W \ A, r ((W \ A).erase x) < b := by
  have s := un A (W \ A)
  rw [union_sdiff_of_subset sub] at s
  have crit : ∀ x ∈ W \ A, r ((W \ A).erase x) < b := by
    intro x hx
    rw [← sdiff_insert]
    exact ns _ (insert_subset (mem_sdiff.mp hx).1 sub) (full x hx)
  have hcard := small (W \ A)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (W \ A).card by omega)
  have u := un {x} ((W \ A).erase x)
  rw [singleton_union, insert_erase hx] at u
  have p := small {x}
  rw [card_singleton] at p
  have := crit x hx
  exact ⟨by omega, by omega, crit⟩

theorem swapCritical
    (small : ∀ S, r S ≤ S.card)
    (un : ∀ S T, r (S ∪ T) ≤ r S + r T)
    (mono : ∀ ⦃S T⦄, S ⊆ T → r S ≤ r T)
    (bal : a + b = r W + 1)
    (ns : ∀ S ⊆ W, a ≤ r S → r (W \ S) < b)
    (sub : B ⊆ W) (rb : r B = b)
    (crit : ∀ v ∈ B, r (B.erase v) < b) (v : V) (hv : v ∈ B) :
    ∃ C ⊆ W, r C = a ∧ (∀ x ∈ C, r (C.erase x) < a) ∧ C ∩ B = {v} := by
  have low := flipSide ns B sub rb.ge
  have k := un (W \ B.erase v) (B.erase v)
  rw [sdiff_union_of_subset ((erase_subset v B).trans sub)] at k
  have cv := crit v hv
  obtain ⟨C,sc,e,h⟩ := rankCore small un (show a ≤ r (W \ B.erase v) by omega)
  have vC : v ∈ C := by
    by_contra hn
    have l : C ⊆ W \ B := by
      intro x hx
      obtain ⟨hw, he⟩ := mem_sdiff.mp (sc hx)
      exact mem_sdiff.mpr ⟨hw,fun hB => he (mem_erase.mpr ⟨fun eq => hn (eq ▸ hx), hB⟩)⟩
    have := mono l
    omega
  refine ⟨C, sc.trans sdiff_subset, e, h, ?_⟩
  ext x
  simp only [mem_inter, mem_singleton]
  constructor
  · rintro ⟨hx,hb⟩
    by_contra hn
    exact (mem_sdiff.mp (sc hx)).2 (mem_erase.mpr ⟨hn,hb⟩)
  · rintro rfl
    exact ⟨vC,hv⟩
end

section
open Finset
variable {V : Type} [DecidableEq V] {W : Finset V}

/-- A nonconstant predicate on a fixed level of the Boolean lattice changes
along an exchange on any connected graph of permitted moves. -/
theorem levelExchange (R : V → V → Prop) (sym : ∀ x y, R x y → R y x)
    (conn : ∀ B ⊆ W, B.Nonempty → (W \ B).Nonempty →
      ∃ x ∈ W \ B, ∃ y ∈ B, R x y)
    (P : Finset V → Prop) (m : ℕ)
    (good : ∃ A ⊆ W, A.card = m ∧ P A)
    (bad : ∃ T ⊆ W, T.card = m ∧ ¬ P T) :
    ∃ A ⊆ W, A.card = m ∧ P A ∧ ∃ x ∈ A, ∃ y ∈ W \ A,
      R x y ∧ ¬ P (insert y (A.erase x)) := by
  classical
  by_contra fail
  let E := fun x y : V => ∀ S ⊆ W, x ∉ S → y ∉ S → S.card + 1 = m →
    (P (insert x S) ↔ P (insert y S))
  have trans {x y z : V} (hy : y ∈ W) (hx : x ∈ W) (hz : z ∈ W)
      (h : E x y) (g : E y z) : E x z := by
    intro S sub nx nz sz
    by_cases xy : x = y
    · subst x
      exact g S sub nx nz sz
    by_cases yz : y = z
    · subst z
      exact h S sub nx nz sz
    by_cases xz : x = z
    · rw [xz]
    by_cases ys : y ∈ S
    · have sn := (erase_subset y S).trans sub
      have cs := card_erase_of_mem ys
      have pos := card_pos.mpr (show S.Nonempty from ⟨y,ys⟩)
      have l := g (insert x (S.erase y)) (insert_subset hx sn)
        (by simp [Ne.symm xy]) (by simp [Ne.symm xz, nz])
        (by rw [card_insert_of_notMem (by simp [nx])]; omega)
      have r := h (insert z (S.erase y)) (insert_subset hz sn)
        (by simp [xz,nx]) (by simp [yz])
        (by rw [card_insert_of_notMem (by simp [nz])]; omega)
      rw [insert_comm y x,insert_erase ys,insert_comm z x] at l
      rw [insert_comm y z,insert_erase ys] at r
      exact l.trans r
    · exact (h S sub nx ys sz).trans (g S sub ys nz sz)
  have move {x y : V} (hx : x ∈ W) (hy : y ∈ W) (r : R x y) (S : Finset V)
      (sub : S ⊆ W) (nx : x ∉ S) (ny : y ∉ S) (sz : S.card + 1 = m) :
      P (insert x S) → P (insert y S) := by
    intro p
    by_cases eq : x = y
    · rwa [← eq]
    by_contra bad'
    apply fail
    refine ⟨insert x S,insert_subset hx sub, (card_insert_of_notMem nx).trans sz, p,
      x, mem_insert_self _ _, y, mem_sdiff.mpr ⟨hy, by simp [Ne.symm eq,ny]⟩,r,?_⟩
    rwa [erase_insert nx]
  have related {x y : V} (hx : x ∈ W) (hy : y ∈ W) (r : R x y) : E x y := by
    intro S sub nx ny sz
    exact ⟨move hx hy r S sub nx ny sz,move hy hx (sym _ _ r) S sub ny nx sz⟩
  have allE (x : V) (hx : x ∈ W) (z : V) (hz : z ∈ W) : E x z := by
    let B := W.filter (E x)
    have sub : B ⊆ W := filter_subset _ _
    have mem : x ∈ B := mem_filter.mpr ⟨hx,fun _ _ _ _ _ => Iff.rfl⟩
    by_contra hn
    have no : z ∉ B := fun h => hn (mem_filter.mp h).2
    obtain ⟨p,hp,q,hq,r⟩ := conn B sub ⟨x,mem⟩ ⟨z,mem_sdiff.mpr ⟨hz,no⟩⟩
    obtain ⟨hw,nb⟩ := mem_sdiff.mp hp
    exact nb (mem_filter.mpr ⟨hw,trans (sub hq) hx hw (mem_filter.mp hq).2
      (related (sub hq) hw (sym _ _ r))⟩)
  obtain ⟨T,tw,ct,no⟩ := bad
  obtain ⟨U,uw,cu,pu⟩ := good
  let F := W.powerset.filter fun A => A.card = m ∧ P A
  obtain ⟨A,hA,minA⟩ := exists_min_image F (fun A => (A \ T).card)
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr uw,cu,pu⟩⟩
  obtain ⟨s,ca,pa⟩ := mem_filter.mp hA
  have aw := mem_powerset.mp s
  have ne : A ≠ T := fun e => no (e ▸ pa)
  obtain ⟨x,hx,nx⟩ := Finset.not_subset.mp (show ¬ A ⊆ T from fun h =>
    ne (eq_of_subset_of_card_le h (by omega)))
  obtain ⟨y,hy,ny⟩ := Finset.not_subset.mp (show ¬ T ⊆ A from fun h =>
    ne (eq_of_subset_of_card_le h (by omega)).symm)
  have pos := card_pos.mpr (show A.Nonempty from ⟨x,hx⟩)
  have c : (A.erase x).card + 1 = m := by rw [card_erase_of_mem hx]; omega
  have ea := (erase_subset x A).trans aw
  have na : y ∉ A.erase x := fun h => ny (mem_erase.mp h).2
  have l := allE x (aw hx) y (tw hy) _ ea (notMem_erase _ _) na c
  rw [insert_erase hx] at l
  have h := minA (insert y (A.erase x)) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset (tw hy) ea), (card_insert_of_notMem na).trans c,l.mp pa⟩)
  have eq : insert y (A.erase x) \ T = (A \ T).erase x := by
    ext z
    simp only [mem_sdiff,mem_insert,mem_erase]
    grind
  rw [eq] at h
  exact (not_le.mpr (card_lt_card (erase_ssubset (mem_sdiff.mpr ⟨hx,nx⟩)))) h
end

section
open Finset OMA.R_Erdos628_erdos_628_R2
variable {V : Type} {W : Finset V} {a b : ℕ}

theorem rankSmall (G : SimpleGraph V) (r : Finset V → ℕ)
    (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧
      (S.image c).card = n} (r S)) (S : Finset V) : r S ≤ S.card := by
  obtain ⟨_,_,e⟩ := (minimum S).1
  rw [← e]
  exact card_image_le

theorem pairLow [DecidableEq V] (G : SimpleGraph V) (r : Finset V → ℕ)
    (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧
      (S.image c).card = n} (r S)) (x y : V) (h : ¬ G.Adj x y) : r {x,y} ≤ 1 := by
  have hc : ∀ p ∈ ({x,y} : Finset V), ∀ q ∈ ({x,y} : Finset V), G.Adj p q →
      (fun _ : V => (0 : ℕ)) p ≠ (fun _ : V => (0 : ℕ)) q := by
    intro p hp q hq e
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl
    · exact (e.ne rfl).elim
    · exact (h e).elim
    · exact (h e.symm).elim
    · exact (e.ne rfl).elim
  have l : r {x,y} ≤ (({x,y} : Finset V).image (fun _ => (0 : ℕ))).card :=
    (minimum _).2 ⟨_,hc,rfl⟩
  simpa using l

theorem apexLower [DecidableEq V] (G : SimpleGraph V) (r : Finset V → ℕ)
    (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧
      (S.image c).card = n} (r S)) (x : V) (S : Finset V) (h : ∀ y ∈ S, G.Adj x y) :
    r S + 1 ≤ r (insert x S) := by
  obtain ⟨c,hc,e⟩ := (minimum (insert x S)).1
  have nx : c x ∉ S.image c := by
    intro hx
    obtain ⟨y,hy,eq⟩ := mem_image.mp hx
    exact hc _ (mem_insert_self _ _) _ (mem_insert_of_mem hy) (h y hy) eq.symm
  have ls : r S ≤ (S.image c).card := (minimum _).2
    ⟨c, fun p hp q hq => hc p (mem_insert_of_mem hp) q (mem_insert_of_mem hq),rfl⟩
  rw [image_insert,card_insert_of_notMem nx] at e
  omega

theorem isolateLow [DecidableEq V] (G : SimpleGraph V) (r : Finset V → ℕ)
    (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧
      (S.image c).card = n} (r S)) {t : ℕ} (ht : 2 ≤ t) (x : V) (S : Finset V)
    (anti : ∀ y ∈ S, ¬ G.Adj x y) (lo : r S < t) : r (insert x S) < t := by
  classical
  by_cases h : S.Nonempty
  · obtain ⟨z,hz⟩ := h
    obtain ⟨c,hc,e⟩ := (minimum S).1
    let f := fun p => if p = x then c z else c p
    have ok : ∀ p ∈ insert x S, ∀ q ∈ insert x S, G.Adj p q → f p ≠ f q := by
      intro p hp q hq hpq
      have px : p ≠ x := by
        rintro rfl
        exact anti q ((mem_insert.mp hq).resolve_left hpq.ne.symm) hpq
      have qx : q ≠ x := by
        rintro rfl
        exact anti p ((mem_insert.mp hp).resolve_left hpq.ne) hpq.symm
      simpa only [f,if_neg px,if_neg qx] using
        hc p ((mem_insert.mp hp).resolve_left px) q ((mem_insert.mp hq).resolve_left qx) hpq
    have sub : (insert x S).image f ⊆ S.image c := by
      intro w hw
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
      by_cases px : p = x
      · simpa only [f,if_pos px] using mem_image_of_mem c hz
      · simpa only [f,if_neg px] using mem_image_of_mem c ((mem_insert.mp hp).resolve_left px)
    exact lt_of_le_of_lt ((minimum _).2 ⟨f,ok,rfl⟩)
      (lt_of_le_of_lt (card_le_card sub) (e ▸ lo : (S.image c).card < t))
  · rw [not_nonempty_iff_eq_empty.mp h]
    have := rankSmall G r minimum {x}
    rw [card_singleton] at this
    change r {x} < t
    omega

/-- The maximum order of an induced subgraph of rank below a is a mixed level:
at this same order some induced subgraph already has rank at least a.
The hypotheses on the two thresholds are symmetric. -/
theorem mixedLevel [DecidableEq V] [Fintype V] (G : SimpleGraph V) (r : Finset V → ℕ)
    (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧
      (S.image c).card = n} (r S))
    (bal : a + b = r W + 1) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (ns : ∀ S ⊆ W, a ≤ r S → r (W \ S) < b)
    (x y : V) (hx : x ∈ W) (hy : y ∈ W) (ne : x ≠ y) (non : ¬ G.Adj x y)
    (m : ℕ) (mw : m < W.card) (mx : ∀ S ⊆ W, r S < a → S.card ≤ m) :
    ∃ T ⊆ W, T.card = m ∧ ¬ r T < a := by
  classical
  obtain ⟨_,un,_⟩ := join_facts G r minimum
  by_contra! same
  let N := W.filter (G.Adj x)
  have nx : x ∉ N := fun h => G.irrefl (mem_filter.mp h).2
  have ny : y ∉ N := fun h => non (mem_filter.mp h).2
  have pos : 1 ≤ m := by
    have s := rankSmall G r minimum {x}
    rw [card_singleton] at s
    simpa using mx {x} (singleton_subset_iff.mpr hx) (by omega)
  by_cases many : m - 1 ≤ N.card
  · obtain ⟨S,hS,cs⟩ := exists_subset_card_eq many
    have sw := hS.trans (show N ⊆ W from filter_subset _ _)
    have xs : x ∉ S := fun h => nx (hS h)
    have ys : y ∉ S := fun h => ny (hS h)
    have c := same (insert x S) (insert_subset hx sw) (by rw [card_insert_of_notMem xs]; omega)
    have p := apexLower G r minimum x S (fun u hu => (mem_filter.mp (hS hu)).2)
    have h := un {x,y} S
    have e : ({x,y} : Finset V) ∪ S = insert x (insert y S) := by ext; simp
    rw [e] at h
    have := pairLow G r minimum x y non
    have t := mx (insert x (insert y S)) (insert_subset hx (insert_subset hy sw)) (by omega)
    rw [card_insert_of_notMem (by simp [ne,xs]),card_insert_of_notMem ys] at t
    omega
  · have sub : N ⊆ W.erase x := fun v hv => mem_erase.mpr
      ⟨fun eq => nx (eq ▸ hv),(mem_filter.mp hv).1⟩
    have s := card_sdiff_add_card_eq_card sub
    rw [card_erase_of_mem hx] at s
    obtain ⟨P,hP,cp⟩ := exists_subset_card_eq
      (show m - N.card ≤ (W.erase x \ N).card by omega)
    let T := N ∪ P
    have nt : T ⊆ W.erase x := union_subset sub (hP.trans sdiff_subset)
    have tw := nt.trans (erase_subset x W)
    have ct : T.card = m := by
      have dis : Disjoint N P := disjoint_left.mpr fun _ hn hp => (mem_sdiff.mp (hP hp)).2 hn
      unfold T
      rw [card_union_of_disjoint dis]
      omega
    have rlow := same T tw ct
    have h := un T (W \ T)
    rw [union_sdiff_of_subset tw] at h
    have xt : x ∉ T := fun hx' => notMem_erase _ _ (nt hx')
    have high : a ≤ r (insert x T) := by
      by_contra! l
      have size := mx _ (insert_subset hx tw) l
      rw [card_insert_of_notMem xt] at size
      omega
    have l := ns _ (insert_subset hx tw) high
    rw [sdiff_insert] at l
    have anti : ∀ v ∈ (W \ T).erase x, ¬ G.Adj x v := by
      intro v hv e
      obtain ⟨hw,ht⟩ := mem_sdiff.mp (mem_erase.mp hv).2
      exact ht (mem_union_left _ (mem_filter.mpr ⟨hw,e⟩))
    have k := isolateLow G r minimum hb x _ anti l
    rw [insert_erase (mem_sdiff.mpr ⟨hx,xt⟩)] at k
    omega
end

section
open Finset OMA.R_Erdos628_erdos_628_R2
variable {V : Type} [DecidableEq V] [Fintype V] {W B : Finset V}

/-- If a critical graph admits no complete join, then every vertex misses
an induced subgraph of chromatic rank at least two, even after excluding itself. -/
theorem antiRank (G : SimpleGraph V) (r : Finset V → ℕ)
    (minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧
      (S.image c).card = n} (r S))
    (crit : ∀ v ∈ W, r (W.erase v) < r W)
    (nj : ∀ D ⊆ W, D.Nonempty → (W \ D).Nonempty →
      ¬ (∀ p ∈ W \ D, ∀ q ∈ D, G.Adj p q))
    (size : 2 ≤ W.card)
    (u : V) (hu : u ∈ W) (sub : B ⊆ W) (ub : ∀ x ∈ B, u ≠ x → G.Adj u x) :
    2 ≤ r (W \ B) := by
  classical
  obtain ⟨mono,un,_⟩ := join_facts G r minimum
  have hw : (W \ {u}).Nonempty := by
    rw [sdiff_singleton_eq_erase]
    exact card_pos.mp (by rw [card_erase_of_mem hu]; omega)
  have h := nj {u} (singleton_subset_iff.mpr hu) (singleton_nonempty u) hw
  simp only [mem_singleton,forall_eq,not_forall] at h
  obtain ⟨y,hy,ny⟩ := h
  obtain ⟨yw,yn⟩ := mem_sdiff.mp hy
  have yu : y ≠ u := fun e => yn (mem_singleton.mpr e)
  let N := W.filter (G.Adj u)
  have nsub : insert u N ⊆ W.erase y := by
    apply insert_subset (mem_erase.mpr ⟨yu.symm,hu⟩)
    intro z hz
    obtain ⟨zw,uz⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨fun e => ny (e ▸ uz.symm),zw⟩
  have nlow := lt_of_le_of_lt (mono nsub) (crit y yw)
  have apex := apexLower G r minimum u N (fun _ hh => (mem_filter.mp hh).2)
  have p := un N (W \ N)
  rw [union_sdiff_of_subset (show N ⊆ W from filter_subset _ _)] at p
  have dsub : (W \ N).erase u ⊆ W \ B := by
    intro z hz
    obtain ⟨zu,hz'⟩ := mem_erase.mp hz
    obtain ⟨zw,nz⟩ := mem_sdiff.mp hz'
    exact mem_sdiff.mpr ⟨zw, fun bz => nz (mem_filter.mpr ⟨sub bz,ub z bz zu.symm⟩)⟩
  have anti : ∀ z ∈ (W \ N).erase u, ¬ G.Adj u z := by
    intro z hz e
    obtain ⟨zw,nz⟩ := mem_sdiff.mp (mem_erase.mp hz).2
    exact nz (mem_filter.mpr ⟨zw,e⟩)
  by_contra! lo
  have low := isolateLow G r minimum (le_refl 2) u _ anti (lt_of_le_of_lt (mono dsub) lo)
  have nu : u ∉ N := fun h' => G.irrefl (mem_filter.mp h').2
  rw [insert_erase (mem_sdiff.mpr ⟨hu,nu⟩)] at low
  omega
end

open Finset OMA.R_Erdos628_erdos_628_R2

/-- The size bound needed only for the smaller induced critical graphs.
It follows from Gallai's theorem by decomposing complete joins. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (B : Finset V),
    let r := fun S : Finset V => (G.induce (S : Set V)).chromaticNumber.toNat
    (∀ v ∈ B, r (B.erase v) < r B) →
    ∃ U ⊆ B, (∀ u ∈ U, ∀ v ∈ B, u ≠ v → G.Adj u v) ∧
      5 * r B ≤ 3 * B.card + 2 * U.card

/-- Only graphs admitting the following configuration in both orientations remain.
B has minimum order for demand j. The complementary maximum shore X can exchange
a vertex z with a nonneighbor v across the cut and switch the winning side.
The smaller core C avoids z and meets B only in v. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (W : Finset V),
    let r := fun S : Finset V => (G.induce (S : Set V)).chromaticNumber.toNat
    (∀ v ∈ W, r (W.erase v) < r W) →
    (∀ D ⊆ W, D.Nonempty → (W \ D).Nonempty →
      ¬ (∀ p ∈ W \ D, ∀ q ∈ D, G.Adj p q)) →
    2 * r W ≤ W.card + 1 →
    (∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < r W) →
    ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a + b = r W + 1 →
    (∀ i j : ℕ, ((i = a ∧ j = b) ∨ (i = b ∧ j = a)) →
      ∃ X ⊆ W, let B := W \ X
        r X + 1 = i ∧ (∀ T ⊆ W, r T < i → T.card ≤ X.card) ∧
        r B = j ∧ (∀ T ⊆ W, j ≤ r T → B.card ≤ T.card) ∧
        (∀ t ∈ B, r (B.erase t) < j) ∧
        (∀ t ∈ B, ∃ D ⊆ W, r D = i ∧ (∀ u ∈ D, r (D.erase u) < i) ∧ D ∩ B = {t}) ∧
        (∃ U ⊆ B, (∀ u ∈ U, ∀ w ∈ B, u ≠ w → G.Adj u w) ∧
          5 * j ≤ 3 * B.card + 2 * U.card ∧ (i = 2 → U = ∅)) ∧
        ∃ z ∈ X, ∃ v ∈ B, ¬ G.Adj z v ∧
          r (X.erase z) + 1 = i ∧ r (insert v (X.erase z)) = i ∧
          r (insert z (B.erase v)) + 1 = j ∧
          ∃ C ⊆ W, r C = i ∧ (∀ u ∈ C, r (C.erase u) < i) ∧
            C ∩ B = {v} ∧ z ∉ C ∧ r (W \ C) + 1 = j) →
      ∃ S ⊆ W, a ≤ r S ∧ b ≤ r (W \ S)

theorem witnessed (bound : H1) (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W : Finset V)
    (r : Finset V → ℕ) (defr : r = fun S : Finset V => (G.induce (S : Set V)).chromaticNumber.toNat)
    (crit : ∀ v ∈ W, r (W.erase v) < r W)
    (nj : ∀ D ⊆ W, D.Nonempty → (W \ D).Nonempty →
      ¬ (∀ p ∈ W \ D, ∀ q ∈ D, G.Adj p q))
    (gap : ∀ Q ⊆ W, G.IsClique (Q : Set V) → Q.card < r W)
    (i j : ℕ) (hi : 2 ≤ i) (hj : 2 ≤ j) (bal : i + j = r W + 1)
    (ns : ∀ S ⊆ W, i ≤ r S → r (W \ S) < j) :
      ∃ X ⊆ W, let B := W \ X
        r X + 1 = i ∧ (∀ T ⊆ W, r T < i → T.card ≤ X.card) ∧
        r B = j ∧ (∀ T ⊆ W, j ≤ r T → B.card ≤ T.card) ∧
        (∀ t ∈ B, r (B.erase t) < j) ∧
        (∀ t ∈ B, ∃ D ⊆ W, r D = i ∧ (∀ u ∈ D, r (D.erase u) < i) ∧ D ∩ B = {t}) ∧
        (∃ U ⊆ B, (∀ u ∈ U, ∀ w ∈ B, u ≠ w → G.Adj u w) ∧
          5 * j ≤ 3 * B.card + 2 * U.card ∧ (i = 2 → U = ∅)) ∧
        ∃ z ∈ X, ∃ v ∈ B, ¬ G.Adj z v ∧
          r (X.erase z) + 1 = i ∧ r (insert v (X.erase z)) = i ∧
          r (insert z (B.erase v)) + 1 = j ∧
          ∃ C ⊆ W, r C = i ∧ (∀ u ∈ C, r (C.erase u) < i) ∧
            C ∩ B = {v} ∧ z ∉ C ∧ r (W \ C) + 1 = j := by
  classical
  have minimum : ∀ S, IsLeast {n | ∃ c : V → ℕ, (∀ p ∈ S, ∀ q ∈ S, G.Adj p q → c p ≠ c q) ∧
      (S.image c).card = n} (r S) := by rw [defr]; exact color_minimum G
  have small := rankSmall G r minimum
  obtain ⟨mono,un,_⟩ := join_facts G r minimum
  have notCl : ¬ G.IsClique (W : Set V) := fun h =>
    (not_lt.mpr (small W)) (gap W Subset.rfl h)
  change ¬ (∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → x ≠ y → G.Adj x y) at notCl
  simp only [not_forall] at notCl
  obtain ⟨x,hx,y,hy,ne,nxy⟩ := notCl
  have zero := small ∅
  rw [card_empty] at zero
  let F := W.powerset.filter fun S => r S < i
  obtain ⟨P,hP,mp⟩ := exists_max_image F Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by omega⟩⟩
  obtain ⟨sp,lp⟩ := mem_filter.mp hP
  have pw := mem_powerset.mp sp
  have lt : P.card < W.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨pw,fun eq => by rw [eq] at lp; omega⟩)
  have mx : ∀ T ⊆ W, r T < i → T.card ≤ P.card :=
    fun T h l => mp T (mem_filter.mpr ⟨mem_powerset.mpr h,l⟩)
  have bad := mixedLevel G r minimum bal hi hj ns x y hx hy ne nxy P.card lt mx
  have conn : ∀ D ⊆ W, D.Nonempty → (W \ D).Nonempty →
      ∃ p ∈ W \ D, ∃ q ∈ D, ¬ G.Adj p q := by
    intro D sub nd nw
    have h := nj D sub nd nw
    simp only [not_forall] at h
    obtain ⟨p,hp,q,hq,hpq⟩ := h
    exact ⟨p,hp,q,hq,hpq⟩
  obtain ⟨X,xw,cs,lo,z,hz,v,hv,non,raised⟩ := levelExchange (fun u t => ¬ G.Adj u t)
    (fun _ _ h e => h e.symm) conn (fun S => r S < i) P.card ⟨P,pw,rfl,lp⟩ bad
  let B := W \ X
  have bw : B ⊆ W := sdiff_subset
  have co : W \ B = X := Finset.sdiff_sdiff_eq_self xw
  have mxX : ∀ T ⊆ W, r T < i → T.card ≤ X.card := by rw [cs]; exact mx
  have maximal : ∀ t ∈ W \ X, i ≤ r (insert t X) := by
    intro t ht
    by_contra! h
    have := mxX _ (insert_subset (mem_sdiff.mp ht).1 xw) h
    rw [card_insert_of_notMem (mem_sdiff.mp ht).2] at this
    omega
  obtain ⟨rx,rb,cb⟩ := criticalComplement small un bal (by omega) ns xw lo maximal
  have minB : ∀ T ⊆ W, j ≤ r T → B.card ≤ T.card := by
    intro T tw ht
    have mm := mxX _ sdiff_subset (flipSide ns _ tw ht)
    have eq := card_sdiff_add_card_eq_card tw
    have eq' : B.card + X.card = W.card := card_sdiff_add_card_eq_card xw
    omega
  refine ⟨X,xw,rx,mxX,rb,minB,cb,swapCritical small un (fun _ _ h => mono h) bal ns bw rb cb,?_,z,hz,v,hv,non,?_⟩
  · have bd : ∀ v ∈ B, r (B.erase v) < r B := by rw [show r B = j from rb]; exact cb
    have ub := bound V G B
    change (∀ v ∈ B, (G.induce (B.erase v : Set V)).chromaticNumber.toNat <
      (G.induce (B : Set V)).chromaticNumber.toNat) → _ at ub
    rw [defr] at bd
    obtain ⟨U,su,ua,num⟩ := ub bd
    have ej : (G.induce (B : Set V)).chromaticNumber.toNat = j := by
      rw [defr] at rb; exact rb
    dsimp only at num
    rw [ej] at num
    refine ⟨U,su,ua,num,?_⟩
    intro h
    by_contra he
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr he
    have k := small W
    have l := antiRank G r minimum crit nj (by omega) u (bw (su hu)) bw (ua u hu)
    rw [co] at l
    omega
  · let S := insert v (X.erase z)
    have sw : S ⊆ W := insert_subset (mem_sdiff.mp hv).1 ((erase_subset z X).trans xw)
    have sc : W \ S = insert z (B.erase v) := by
      unfold S B
      rw [sdiff_insert,sdiff_erase (xw hz)]
      have vz : v ≠ z := fun e => (mem_sdiff.mp hv).2 (e ▸ hz)
      ext w
      simp only [mem_insert,mem_erase]
      grind
    have l : i ≤ r S := le_of_not_gt raised
    have s := un {v} (X.erase z)
    rw [singleton_union] at s
    have p := small {v}
    rw [card_singleton] at p
    have q := mono (erase_subset z X)
    have rs : r S = i := by unfold S at l ⊢; omega
    have n := ns _ sw l
    have u := un S (W \ S)
    rw [union_sdiff_of_subset sw] at u
    rw [sc] at n u
    have ez : r (insert z (B.erase v)) + 1 = j := by omega
    refine ⟨by unfold S at rs; omega, rs, ez, ?_⟩
    obtain ⟨C,csub,rc,cc⟩ := rankCore small un l
    have nc : z ∉ C := by
      intro h
      have eq := (mem_insert.mp (csub h)).resolve_right (notMem_erase _ _)
      exact (mem_sdiff.mp hv).2 (eq ▸ hz)
    have vc : v ∈ C := by
      by_contra h
      have ss : C ⊆ X := fun t ht => (mem_erase.mp
        ((mem_insert.mp (csub ht)).resolve_left (fun e => h (e ▸ ht)))).2
      have := mono ss
      omega
    have cw := csub.trans sw
    have cv : C ∩ B = {v} := by
      ext t
      simp only [mem_inter,mem_singleton]
      constructor
      · rintro ⟨ht,hb⟩
        exact (mem_insert.mp (csub ht)).resolve_right (fun h =>
          (mem_sdiff.mp hb).2 (mem_erase.mp h).2)
      · rintro rfl
        exact ⟨vc,hv⟩
    have uu := un C (W \ C)
    rw [union_sdiff_of_subset cw] at uu
    have lc := ns C cw rc.ge
    exact ⟨C,cw,rc,cc,cv,nc,by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos628_erdos_628_R2.H2 := by
  intro bound residual V _ _ G W r crit nj size gap a b ha hb bal
  by_contra fail
  have ns : ∀ S ⊆ W, a ≤ r S → r (W \ S) < b := by
    intro S sw hi
    exact lt_of_not_ge (fun h => fail ⟨S,sw,hi,h⟩)
  apply fail
  apply residual V G W crit nj size gap a b ha hb bal
  intro i j orient
  rcases orient with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact witnessed bound V G W r rfl crit nj gap i j ha hb bal ns
  · exact witnessed bound V G W r rfl crit nj gap i j hb ha ((Nat.add_comm _ _).trans bal) (flipSide ns)

end OMA.R_Erdos628_erdos_628_R2_H2_R1
