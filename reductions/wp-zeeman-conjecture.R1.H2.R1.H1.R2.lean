import OMAReductions.R_wp_zeeman_conjecture_R1_H2_R1

/-!
For a triangle family T with every used edge in at least two triangles,
the odd-incidence edges form a mod-two cycle. Coning that cycle to *any*
vertex must use a missing triangle if T has independent boundaries and
satisfies the Euler bound. Counting the missing apexes rules out seven
or fewer vertices without enumerating complexes.
-/

namespace OMA.R_wp_zeeman_conjecture_R1_H2_R1_H1_R2
open OMA.S_wp_zeeman_conjecture Finset

variable {α : Type} [DecidableEq α]

lemma incidence (E T : Finset (Finset α)) :
    ∑ e ∈ E, (T.filter (fun t => e ⊆ t)).card =
      ∑ t ∈ T, (E.filter (fun e => e ⊆ t)).card := by
  calc
    _ = ∑ e ∈ E, ∑ t ∈ T, if e ⊆ t then (1:ℕ) else 0 := by simp only [sum_boole,Nat.cast_id]
    _ = _ := by rw [sum_comm]; simp only [sum_boole,Nat.cast_id]

lemma parity (E : Finset (Finset α)) (d : Finset α → ℕ) :
    (E.filter (fun e => d e % 2 = 1)).card % 2 = (∑ e ∈ E, d e) % 2 := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha,filter_insert]
    by_cases h : d a % 2 = 1
    · rw [if_pos h,card_insert_of_notMem (fun he => ha (mem_filter.mp he).1)]
      omega
    · rw [if_neg h]
      omega

lemma edges_eq {E : Finset (Finset α)} {t : Finset α}
    (he : ∀ e ∈ E, e.card = 2) (hc : ∀ e ⊆ t, e.card = 2 → e ∈ E) :
    E.filter (fun e => e ⊆ t) = t.powersetCard 2 := by
  ext e
  rw [mem_filter,mem_powersetCard]
  exact ⟨fun h => ⟨h.2,he e h.1⟩,fun h => ⟨hc e h.1 h.2,h.1⟩⟩

lemma parity_link (E T : Finset (Finset α)) (he : ∀ e ∈ E, e.card = 2)
    (ht : ∀ t ∈ T, t.card = 3) (hc : ∀ t ∈ T, ∀ e ⊆ t, e.card = 2 → e ∈ E) :
    let O := E.filter (fun e => (T.filter (fun t => e ⊆ t)).card % 2 = 1)
    ∀ x : α, (O.filter (fun e => x ∈ e)).card % 2 = 0 := by
  intro O x
  let F := E.filter (fun e => x ∈ e)
  let d (e : Finset α) := (T.filter (fun t => e ⊆ t)).card
  have hf : O.filter (fun e => x ∈ e) = F.filter (fun e => d e % 2 = 1) := by
    ext e
    simp only [O,F,d,mem_filter]
    tauto
  rw [hf,parity]
  dsimp only [d]
  rw [incidence]
  apply Nat.mod_eq_zero_of_dvd
  apply dvd_sum
  intro t h
  have hh : F.filter (fun e => e ⊆ t) =
      (t.powersetCard 2).filter (fun e => x ∈ e) := by
    rw [← edges_eq he (hc t h)]
    ext e
    simp only [F,mem_filter]
    tauto
  rw [hh]
  have split := card_filter_add_card_filter_not (s := t.powersetCard 2) (fun e => x ∈ e)
  have comp : (t.powersetCard 2).filter (fun e => x ∉ e) = (t.erase x).powersetCard 2 := by
    ext e
    simp only [mem_filter,mem_powersetCard,subset_erase]
    tauto
  rw [comp,card_powersetCard,card_powersetCard,ht t h] at split
  by_cases hx : x ∈ t
  · rw [card_erase_of_mem hx,ht t h] at split
    norm_num at split
    omega
  · rw [erase_eq_of_notMem hx,ht t h] at split
    omega

/-- The cone on an even-degree edge family has precisely that mod-two
boundary. Edges containing the apex do not create triangles. -/
lemma cone_parity (O : Finset (Finset α)) (hO : ∀ e ∈ O, e.card = 2)
    (even : ∀ x : α, (O.filter (fun e => x ∈ e)).card % 2 = 0)
    (g : α) (e : Finset α) (he : e.card = 2) :
    let D := O.filter (fun f => g ∉ f)
    let U := D.image (insert g)
    (U.filter (fun t => e ⊆ t)).card % 2 = if e ∈ O then 1 else 0 := by
  intro D U
  have inj : Set.InjOn (insert g) (D : Set (Finset α)) := by
    intro a ha b hb h
    have hg := congrArg (fun t : Finset α => t.erase g) h
    simpa only [erase_insert (mem_filter.mp ha).2,erase_insert (mem_filter.mp hb).2] using hg
  have hh : (U.filter (fun t => e ⊆ t)).card =
      (D.filter (fun f => e ⊆ insert g f)).card := by
    dsimp only [U]
    rw [filter_image]
    exact card_image_of_injOn (fun _ ha _ hb => inj (mem_filter.mp ha).1 (mem_filter.mp hb).1)
  rw [hh]
  have same (f : Finset α) (hf : f ∈ O) (h : e ⊆ f) : f = e :=
    (eq_of_subset_of_card_le h (by rw [hO f hf,he])).symm
  by_cases hg : g ∈ e
  · obtain ⟨x,hx⟩ := card_eq_one.mp (show (e.erase g).card = 1 by rw [card_erase_of_mem hg,he])
    have ex : e = {g,x} := by rw [← hx,insert_erase hg]
    have xg : x ≠ g := by
      intro h
      subst x
      simp [ex] at he
    have h₁ : D.filter (fun f => e ⊆ insert g f) =
        (O.filter (fun f => x ∈ f)).filter (fun f => g ∉ f) := by
      ext f
      simp only [D,mem_filter,ex,insert_subset_iff,singleton_subset_iff,mem_insert,xg]; tauto
    have h₂ : (O.filter (fun f => x ∈ f)).filter (fun f => g ∈ f) =
        O.filter (fun f => f = e) := by
      ext f
      simp only [mem_filter]
      constructor
      · rintro ⟨⟨hf,hx⟩,hg⟩
        exact ⟨hf,same f hf (by simp [ex,insert_subset_iff,hg,hx])⟩
      · rintro ⟨hf,rfl⟩
        exact ⟨⟨hf,by simp [ex]⟩,hg⟩
    have split := card_filter_add_card_filter_not (s := O.filter (fun f => x ∈ f))
      (fun f => g ∈ f)
    rw [h₂,filter_eq'] at split
    rw [h₁]
    have := even x
    by_cases ho : e ∈ O
    · simp [ho] at split ⊢
      omega
    · simp [ho] at split ⊢
      omega
  · have eq : D.filter (fun f => e ⊆ insert g f) = O.filter (fun f => f = e) := by
      ext f
      simp only [D,mem_filter]
      constructor
      · rintro ⟨⟨hf,_⟩,hs⟩
        refine ⟨hf,same f hf ?_⟩
        intro x hx
        exact (mem_insert.mp (hs hx)).resolve_left (fun h => hg (h ▸ hx))
      · rintro ⟨hf,rfl⟩
        exact ⟨⟨hf,hg⟩,subset_insert ..⟩
    rw [eq,filter_eq']
    by_cases ho : e ∈ O <;> simp [ho]

/-- For every edge, its possible apexes partition into faces and missing faces. -/
lemma missing_count (V : Finset α) (T : Finset (Finset α))
    (ht : ∀ t ∈ T, t ⊆ V ∧ t.card = 3) {e : Finset α} (hs : e ⊆ V) (he : e.card = 2) :
    ((V \ e).filter (fun g => insert g e ∉ T)).card +
      (T.filter (fun t => e ⊆ t)).card = V.card - 2 := by
  have eq : ((V \ e).filter (fun g => insert g e ∈ T)).card =
      (T.filter (fun t => e ⊆ t)).card := by
    refine card_bij (fun g _ => insert g e) ?_ ?_ ?_
    · intro g hg
      exact mem_filter.mpr ⟨(mem_filter.mp hg).2,subset_insert ..⟩
    · intro a ha b _ h
      have hh : a ∈ insert b e := h ▸ mem_insert_self a e
      exact (mem_insert.mp hh).resolve_right (mem_sdiff.mp (mem_filter.mp ha).1).2
    · intro t h
      obtain ⟨hT,hsub⟩ := mem_filter.mp h
      obtain ⟨hV,h3⟩ := ht t hT
      obtain ⟨g,hg,hge⟩ : ∃ g ∈ t, g ∉ e := by
        by_contra! hall
        have hle := card_le_card (show t ⊆ e from fun _ h => hall _ h)
        omega
      have hgt : insert g e = t := eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hg,hsub⟩)
        (by rw [card_insert_of_notMem hge]; omega)
      exact ⟨g,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hV hg,hge⟩,hgt.symm ▸ hT⟩,hgt⟩
  rw [← eq,add_comm,card_filter_add_card_filter_not,card_sdiff_of_subset hs,he]

lemma missing_apex (F : Set (Finset α)) (T E : Finset (Finset α))
    (he : ∀ e ∈ E, e.card = 2) (ht : ∀ t ∈ T, t.card = 3)
    (hc : ∀ t ∈ T, ∀ e ⊆ t, e.card = 2 → e ∈ E)
    (uniq : (∀ U : Finset (Finset α), (∀ t ∈ U, t ∈ F ∧ t.card = 3) →
      (∀ e : Finset α, e.card = 2 → (U.filter (fun t => e ⊆ t)).card % 2 =
        (T.filter (fun t => e ⊆ t)).card % 2) → U = T)) :
    let O := E.filter (fun e => (T.filter (fun t => e ⊆ t)).card % 2 = 1)
    O.card < T.card → ∀ g : α, ∃ e ∈ O, g ∉ e ∧ insert g e ∉ F := by
  intro O small g
  by_contra! bad
  let D := O.filter (fun e => g ∉ e)
  let U := D.image (insert g)
  have us : ∀ t ∈ U, t ∈ F ∧ t.card = 3 := by
    intro t hh
    obtain ⟨e,h,rfl⟩ := mem_image.mp hh
    obtain ⟨hoe,hge⟩ := mem_filter.mp h
    exact ⟨bad e hoe hge,by rw [card_insert_of_notMem hge,he e (mem_filter.mp hoe).1]⟩
  have eq : U = T := by
    apply uniq U us
    intro e h
    have ev := parity_link E T he ht hc
    have hO : ∀ f ∈ O, f.card = 2 := fun f hf => he f (mem_filter.mp hf).1
    have hp : (U.filter (fun t => e ⊆ t)).card % 2 = if e ∈ O then 1 else 0 :=
      cone_parity O hO ev g e h
    rw [hp]
    by_cases hh : e ∈ O
    · rw [if_pos hh,(mem_filter.mp hh).2]
    · rw [if_neg hh]
      have hn : (T.filter (fun t => e ⊆ t)).card % 2 ≠ 1 :=
        fun h1 => by
          have pos : 0 < (T.filter (fun t => e ⊆ t)).card := by omega
          obtain ⟨t,ht⟩ := card_pos.mp pos
          obtain ⟨ht,hsub⟩ := mem_filter.mp ht
          exact hh (mem_filter.mpr ⟨hc t ht e hsub h,h1⟩)
      omega
  have hl : U.card ≤ O.card := card_image_le.trans (card_filter_le ..)
  rw [eq] at hl
  omega

lemma three_odd (O : Finset (Finset α)) (hne : O.Nonempty)
    (he : ∀ e ∈ O, e.card = 2)
    (even : ∀ x : α, (O.filter (fun e => x ∈ e)).card % 2 = 0) :
    3 ≤ O.card := by
  obtain ⟨e,h⟩ := hne
  by_contra! small
  have one : (O.erase e).card ≤ 1 := by rw [card_erase_of_mem h]; omega
  have nextEdge (x : α) (hx : x ∈ e) : ∃ f ∈ O.erase e, x ∈ f := by
    by_contra! hn
    have eq : O.filter (fun f => x ∈ f) = {e} := by
      ext f
      rw [mem_filter,mem_singleton]
      refine ⟨fun hh => ?_,fun hh => hh.symm ▸ (show e ∈ O ∧ x ∈ e from ⟨h,hx⟩)⟩
      by_contra hne
      exact hn f (mem_erase.mpr ⟨hne,hh.1⟩) hh.2
    have := even x
    simp [eq] at this
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [he _ h]; decide)
  obtain ⟨f,hf,_⟩ := nextEdge x hx
  have hs : e ⊆ f := by
    intro y hy
    obtain ⟨g,hg,hyg⟩ := nextEdge y hy
    exact (card_le_one.mp one g hg f hf) ▸ hyg
  exact (mem_erase.mp hf).1 (eq_of_subset_of_card_le hs
    (by rw [he f (mem_of_mem_erase hf),he e h])).symm

/-- The Euler bound and double counting force a dense subcomplex on at
least eight vertices. The last inequality records the missing-apex bound. -/
lemma dense (F : Set (Finset α)) (V : Finset α) (E T : Finset (Finset α))
    (hF : ∀ t ∈ T, t ∈ F)
    (hne : T.Nonempty)
    (he : ∀ e ∈ E, e ⊆ V ∧ e.card = 2)
    (ht : ∀ t ∈ T, t ⊆ V ∧ t.card = 3)
    (hc : ∀ t ∈ T, ∀ e ⊆ t, e.card = 2 → e ∈ E)
    (thick : ∀ e ∈ E, 2 ≤ (T.filter (fun t => e ⊆ t)).card)
    (euler : T.card + V.card ≤ E.card + 1)
    (uniq : (∀ U : Finset (Finset α), (∀ t ∈ U, t ∈ F ∧ t.card = 3) →
      (∀ e : Finset α, e.card = 2 → (U.filter (fun t => e ⊆ t)).card % 2 =
        (T.filter (fun t => e ⊆ t)).card % 2) → U = T)) :
    let O := E.filter (fun e => (T.filter (fun t => e ⊆ t)).card % 2 = 1)
    8 ≤ V.card ∧ 3 * V.card ≤ E.card ∧ 2 * V.card + 1 ≤ T.card ∧
    3 ≤ O.card ∧ 2 * E.card + O.card ≤ 3 * T.card ∧
    V.card ≤ O.card * (V.card - 5) ∧
    ∀ g : α, ∃ e ∈ O, g ∉ e ∧ insert g e ∉ F := by
  intro O
  let d (e : Finset α) := (T.filter (fun t => e ⊆ t)).card
  have edges (e : Finset α) (h : e ∈ E) := (he e h).2
  have tri (t : Finset α) (h : t ∈ T) := (ht t h).2
  obtain ⟨t,h⟩ := hne
  have low : 3 ≤ V.card := (tri t h) ▸ card_le_card (ht t h).1
  have ids : (∑ e ∈ E, d e) = 3 * T.card := by
    dsimp only [d]
    rw [incidence]
    calc
      _ = ∑ _t ∈ T, (3 : ℕ) := by
        apply sum_congr rfl
        intro t ht
        rw [edges_eq edges (hc t ht),card_powersetCard,tri t ht]
        decide
      _ = _ := by simp [mul_comm]
  have side : 2*E.card + O.card ≤ 3*T.card := by
    have loc (e) (hh : e ∈ E) : 2 + (if d e % 2 = 1 then 1 else 0) ≤ d e := by
      have : 2 ≤ d e := thick e hh
      split <;> omega
    have total := sum_le_sum loc
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm,← sum_filter,sum_const,
      smul_eq_mul,mul_one,ids] at total
    exact total
  have os : O.card < T.card := by omega
  have miss := missing_apex F T E edges tri hc uniq os
  have nonempty : O.Nonempty := by obtain ⟨e,hh,_⟩ := miss (Classical.choose
    (show V.Nonempty from card_pos.mp (by omega))); exact ⟨e,hh⟩
  have olow : 3 ≤ O.card := three_odd O nonempty
    (fun e hh => edges e (mem_filter.mp hh).1) (parity_link E T edges tri hc)
  let M (e : Finset α) := (V \ e).filter (fun g => insert g e ∉ T)
  have cover : V ⊆ O.biUnion M := by
    intro g hg
    obtain ⟨e,hh,hg',hm⟩ := miss g
    exact mem_biUnion.mpr ⟨e,hh,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hg,hg'⟩,fun ht => hm (hF _ ht)⟩⟩
  have bound : V.card ≤ O.card * (V.card-5) := by
    calc
      _ ≤ (O.biUnion M).card := card_le_card cover
      _ ≤ ∑ e ∈ O, (M e).card := card_biUnion_le
      _ ≤ ∑ _e ∈ O, (V.card-5) := by
        apply sum_le_sum
        intro e hh
        obtain ⟨hi,ho⟩ := mem_filter.mp hh
        have hsize : (M e).card + d e = V.card - 2 := missing_count V T ht (he e hi).1 (he e hi).2
        have hg : 2 ≤ d e := thick e hi
        change d e % 2 = 1 at ho
        omega
      _ = _ := by simp
  have eight : 8 ≤ V.card := by
    by_contra! hsmall
    have sub : E ⊆ V.powersetCard 2 := fun e hh => mem_powersetCard.mpr (he e hh)
    have high := card_le_card sub
    rw [card_powersetCard,Nat.choose_two_right] at high
    have hp : 7 ≤ V.card := by
      by_contra! hn
      interval_cases V.card <;> norm_num at high <;> omega
    have hv : V.card = 7 := by omega
    rw [hv] at high bound
    norm_num at high bound
    omega
  exact ⟨eight,by omega,by omega,olow,side,bound,miss⟩

/-- Choosing as few triangles as possible forces connectivity by shared
edges. This is a minimization over finite subfamilies only. -/
lemma connected_witness [Fintype α] (F : Set (Finset α))
    (hex : ∃ T : Finset (Finset α), T.Nonempty ∧ (∀ t ∈ T, t ∈ F ∧ t.card = 3) ∧
      (∀ e ∈ T.biUnion (fun t => t.powersetCard 2), 2 ≤ (T.filter (fun t => e ⊆ t)).card)) :
    ∃ T : Finset (Finset α), T.Nonempty ∧ (∀ t ∈ T, t ∈ F ∧ t.card = 3) ∧
      (∀ e ∈ T.biUnion (fun t => t.powersetCard 2), 2 ≤ (T.filter (fun t => e ⊆ t)).card) ∧
      (∀ U ⊆ T, U.Nonempty → U ≠ T →
      ∃ e ∈ U.biUnion (fun t => t.powersetCard 2), ∃ t ∈ T, t ∉ U ∧ e ⊆ t) := by
  classical
  let good (T : Finset (Finset α)) := T.Nonempty ∧ (∀ t ∈ T, t ∈ F ∧ t.card = 3) ∧
    (∀ e ∈ T.biUnion (fun t => t.powersetCard 2), 2 ≤ (T.filter (fun t => e ⊆ t)).card)
  let C := univ.filter good
  have hc : C.Nonempty := by
    obtain ⟨T,hT⟩ := hex
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,hT⟩⟩
  obtain ⟨T,hT,least⟩ := exists_min_image C Finset.card hc
  obtain ⟨ne,faces,thick⟩ := (mem_filter.mp hT).2
  refine ⟨T,ne,faces,thick,?_⟩
  intro U sub nu nt
  by_contra! h
  have gu : good U := by
    refine ⟨nu,fun t ht => faces t (sub ht),?_⟩
    intro e he
    have heT : e ∈ T.biUnion (fun t => t.powersetCard 2) := by
      obtain ⟨t,ht,hh⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨t,sub ht,hh⟩
    refine (thick e heT).trans (card_le_card ?_)
    intro t ht
    obtain ⟨ht,hs⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨by by_contra hn; exact h e he t ht hn hs,hs⟩
  have le := least U (mem_filter.mpr ⟨mem_univ _,gu⟩)
  exact nt (eq_of_subset_of_card_le sub le)

/-- Combinatorial obstruction: some nonempty triangle family has every
edge used at least twice. No prism construction is involved. -/
def H1 : Prop := ∀ (n : ℕ) (K : Complex n), 4 ≤ n → n ≤ 14 →
    (∀ s ∈ K.faces, s.card ≤ 3) → (∃ s ∈ K.faces, s.card = 3) →
    ContractibleSpace ↥(realization K) →
    (¬ ∃ (P₀ : Complex n) (v₀ : Fin n),
      Relation.ReflTransGen ElementaryCollapse K P₀ ∧ P₀.faces = {{v₀}}) →
    ∃ T : Finset (Finset (Fin n)), T.Nonempty ∧
      (∀ t ∈ T, t ∈ K.faces ∧ t.card = 3) ∧
      (∀ e ∈ T.biUnion (fun t => t.powersetCard 2), 2 ≤ (T.filter (fun t => e ⊆ t)).card)

/-- The homological input for edge-connected triangle families. Their
Euler characteristic is at most one and their mod-two boundary determines
them uniquely among all triangle families of K. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Complex n) (T : Finset (Finset (Fin n))), n ≤ 14 →
    (∀ s ∈ K.faces, s.card ≤ 3) → ContractibleSpace ↥(realization K) →
    T.Nonempty → (∀ t ∈ T, t ∈ K.faces ∧ t.card = 3) →
    (∀ U ⊆ T, U.Nonempty → U ≠ T →
      ∃ e ∈ U.biUnion (fun t => t.powersetCard 2), ∃ t ∈ T, t ∉ U ∧ e ⊆ t) →
    let V := T.biUnion (fun t => t)
    let E := T.biUnion (fun t => t.powersetCard 2)
    T.card + V.card ≤ E.card + 1 ∧
    (∀ U : Finset (Finset (Fin n)), (∀ t ∈ U, t ∈ K.faces ∧ t.card = 3) →
      (∀ e : Finset (Fin n), e.card = 2 → (U.filter (fun t => e ⊆ t)).card % 2 =
        (T.filter (fun t => e ⊆ t)).card % 2) → U = T)

/-- The geometric case only for complexes containing a dense, connected
triangle family with a missing triangle over its odd boundary at every apex. -/
def H3 : Prop := ∀ (n : ℕ) (K : Complex n), 8 ≤ n → n ≤ 14 →
    (∀ s ∈ K.faces, s.card ≤ 3) → (∃ s ∈ K.faces, s.card = 3) →
    ContractibleSpace ↥(realization K) →
    (¬ ∃ (P₀ : Complex n) (v₀ : Fin n),
      Relation.ReflTransGen ElementaryCollapse K P₀ ∧ P₀.faces = {{v₀}}) →
    ∀ T : Finset (Finset (Fin n)), T.Nonempty →
    (∀ t ∈ T, t ∈ K.faces ∧ t.card = 3) →
    (∀ U ⊆ T, U.Nonempty → U ≠ T →
      ∃ e ∈ U.biUnion (fun t => t.powersetCard 2), ∃ t ∈ T, t ∉ U ∧ e ⊆ t) →
    let V := T.biUnion (fun t => t)
    let E := T.biUnion (fun t => t.powersetCard 2)
    let O := E.filter (fun e => (T.filter (fun t => e ⊆ t)).card % 2 = 1)
    (∀ e ∈ E, 2 ≤ (T.filter (fun t => e ⊆ t)).card) →
    8 ≤ V.card → 3 * V.card ≤ E.card → 2 * V.card + 1 ≤ T.card →
    T.card + V.card ≤ E.card + 1 → 3 ≤ O.card →
    2 * E.card + O.card ≤ 3 * T.card → V.card ≤ O.card * (V.card-5) →
    (∀ g : Fin n, ∃ e ∈ O, g ∉ e ∧ insert g e ∉ K.faces) →
    ∃ (m : ℕ) (L P : Complex m) (e : ↥(realization L) ≃ₜ ↥(prism K)) (v : Fin m),
      PiecewiseAffine (realization L) (fun x => (e x).val) ∧
      PiecewiseAffine (prism K) (fun y => (e.symm y).val) ∧
      Relation.ReflTransGen ElementaryCollapse L P ∧ P.faces = {{v}}

theorem main : H1 → H2 → H3 → OMA.R_wp_zeeman_conjecture_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ n K h4 h14 hd ht hc hn
  obtain ⟨T,ne,faces,thick,conn⟩ :=
    connected_witness K.faces (h₁ n K h4 h14 hd ht hc hn)
  obtain ⟨eu,uniq⟩ := h₂ n K T h14 hd hc ne faces conn
  let V := T.biUnion (fun t => t)
  let E := T.biUnion (fun t => t.powersetCard 2)
  have hT (t : Finset (Fin n)) (h : t ∈ T) : t ⊆ V ∧ t.card = 3 :=
    ⟨fun _ hx => mem_biUnion.mpr ⟨t,h,hx⟩,(faces t h).2⟩
  have hE (e : Finset (Fin n)) (h : e ∈ E) : e ⊆ V ∧ e.card = 2 := by
    obtain ⟨t,ht,hsub⟩ := mem_biUnion.mp h
    obtain ⟨hs,h2⟩ := mem_powersetCard.mp hsub
    exact ⟨hs.trans (hT t ht).1,h2⟩
  have allE (t) (h : t ∈ T) (e : Finset (Fin n)) (hs : e ⊆ t) (he : e.card = 2) :
      e ∈ E := mem_biUnion.mpr ⟨t,h,mem_powersetCard.mpr ⟨hs,he⟩⟩
  obtain ⟨h8,edges,tri,odd,excess,bound,miss⟩ :=
    dense K.faces V E T (fun t h => (faces t h).1) ne hE hT allE thick eu uniq
  have h8n : 8 ≤ n := h8.trans (by simpa using card_le_univ V)
  exact h₃ n K h8n h14 hd ht hc hn T ne faces conn thick h8 edges tri eu odd excess bound miss

end OMA.R_wp_zeeman_conjecture_R1_H2_R1_H1_R2
