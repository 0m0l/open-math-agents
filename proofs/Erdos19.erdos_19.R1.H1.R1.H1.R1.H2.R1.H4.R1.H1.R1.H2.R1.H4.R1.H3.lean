import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

/-! Color a peeled core with pair degree at most six by absorbing a suitable pair subset into the eight large-block colors. -/
open private E19H1H2H4.Setup E19H1H2H4.Core E19H1H2H4.PairDegree
  E19H1H2H4.L3 E19H1H2H4.Colorable E19H1H2H4.ProperCol
  E19H1H2H4.Setup.size E19H1H2H4.Setup.linear E19H1H2H4.Setup.covers E19H1H2H4.Setup.five_lower
  E19H1H2H4.Core.subset E19H1H2H4.Core.contains_large E19H1H2H4.Core.peeled
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1

namespace E19SixPairs

open Finset
open scoped Classical

private abbrev V := Fin 12
private abbrev B := Finset V
private abbrev S := Finset B
private abbrev I := Fin 8
private abbrev Entry := B × I
private abbrev Assign := Finset Entry
private abbrev Pairs (M : S) : S := M.filter fun e => e.card = 2
private abbrev Triples := E19H1H2H4.L3
private abbrev Paint (M : S) (k : ℕ) := (Triples M) → Fin k
private abbrev Proper {M : S} {k : ℕ} (c : Paint M k) := E19H1H2H4.ProperCol (Triples M) k c
private abbrev deg (E : S) (x : V) := (E.filter fun e => x ∈ e).card
private abbrev pd (M : S) := deg (Pairs M)
private abbrev td (M : S) := deg (Triples M)
private def Valid {M : S} (c : Paint M 8) (A : Assign) : Prop :=
  (∀ p ∈ A, p.1 ∈ Pairs M ∧ ∀ T, c T = p.2 → Disjoint T.1 p.1) ∧
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ (p.2 = q.2 → Disjoint p.1 q.1)

private def ti {M : S} (x : V) := (Triples M).attach.filter fun T => x ∈ T.1
private def ai (A : Assign) (x : V) := A.filter fun p => x ∈ p.1
private def ac (A : Assign) (x : V) := (ai A x).card
private def tc {M : S} (c : Paint M 8) (x : V) := (ti (M := M) x).image c
private def pc (A : Assign) (x : V) := (ai A x).image Prod.snd
private def used {M : S} (c : Paint M 8) (A : Assign) (x : V) := tc c x ∪ pc A x

private lemma mem_tc {M : S} {c : Paint M 8} {x : V} {i : I} :
    i ∈ tc c x ↔ ∃ T, x ∈ T.1 ∧ c T = i := by
  simp [tc, ti]

private lemma mem_pc {A : Assign} {x : V} {i : I} :
    i ∈ pc A x ↔ ∃ p ∈ A, x ∈ p.1 ∧ p.2 = i := by
  simp [pc, ai, and_assoc]

private lemma ti_card {M : S} (x : V) : (ti (M := M) x).card = td M x := by
  refine card_bij (fun T _ => T.1) ?_ ?_ ?_
  · intro T hT
    exact mem_filter.mpr ⟨T.2, (mem_filter.mp hT).2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro b hb
    exact ⟨⟨b, (mem_filter.mp hb).1⟩, mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp hb).2⟩, rfl⟩

private lemma used_card {M : S} {c : Paint M 8} {A : Assign} (hc : Proper c)
    (hA : Valid c A) (x : V) : (used c A x).card = td M x + ac A x := by
  have ht : (tc c x).card = td M x := by
    rw [tc, card_image_of_injOn, ti_card]
    intro a ha b hb he
    by_contra hn
    exact hc a b hn ⟨x, mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩⟩ he
  have hp : (pc A x).card = ac A x := by
    unfold pc
    exact (card_image_of_injOn (by
      intro a ha b hb he
      by_contra hn
      exact disjoint_left.mp ((hA.2 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hn).2 he)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2)).trans rfl
  rw [used, card_union_of_disjoint, ht, hp]
  rw [disjoint_left]
  intro i hi hj
  obtain ⟨T, hxT, hTi⟩ := mem_tc.mp hi
  obtain ⟨p, hp, hxp, hpi⟩ := mem_pc.mp hj
  exact disjoint_left.mp ((hA.1 p hp).2 T (hTi.trans hpi.symm)) hxT hxp

private lemma valid_sub {M : S} {c : Paint M 8} {A D : Assign}
    (hA : Valid c A) (h : D ⊆ A) : Valid c D :=
  ⟨fun p hp => hA.1 p (h hp), fun p hp q hq => hA.2 p (h hp) q (h hq)⟩

private lemma valid_ins {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    {e : B} {i : I} (he : e ∈ Pairs M) (hn : e ∉ A.image Prod.fst)
    (hf : ∀ x ∈ e, i ∉ used c A x) : Valid c (insert (e,i) A) := by
  constructor
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · refine ⟨he, fun T hT => disjoint_left.mpr ?_⟩
      intro x hx hxe
      exact hf x hxe (mem_union_left _ (mem_tc.mpr ⟨T, hx, hT⟩))
    · exact hA.1 p hp
  · intro p hp q hq hpq
    have hnew (p : Entry) (hp : p ∈ A) : e ≠ p.1 ∧ (i = p.2 → Disjoint e p.1) := by
      refine ⟨fun eq => hn (mem_image.mpr ⟨p, hp, eq.symm⟩), fun eq => disjoint_left.mpr ?_⟩
      intro x hx hxp
      exact hf x hx (mem_union_right _ (mem_pc.mpr ⟨p, hp, hxp, eq.symm⟩))
    rcases mem_insert.mp hp with rfl | hp <;> rcases mem_insert.mp hq with rfl | hq
    · exact (hpq rfl).elim
    · exact hnew q hq
    · exact ⟨(hnew p hp).1.symm, fun eq => ((hnew p hp).2 eq.symm).symm⟩
    · exact hA.2 p hp q hq hpq

private lemma used_sub {M : S} {c : Paint M 8} {A D : Assign} (h : D ⊆ A) (x : V) :
    used c D x ⊆ used c A x :=
  union_subset_union (Subset.refl _) (image_subset_image (filter_subset_filter _ h))

private lemma erase_free {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) {x : V} (hx : x ∈ p.1) :
    p.2 ∉ used c (A.erase p) x := by
  intro hi
  rcases mem_union.mp hi with ht | ha
  · obtain ⟨T, hTx, hT⟩ := mem_tc.mp ht
    exact disjoint_left.mp ((hA.1 p hp).2 T hT) hTx hx
  · obtain ⟨q, hq, hqx, hqi⟩ := mem_pc.mp ha
    obtain ⟨hn, hq⟩ := mem_erase.mp hq
    exact disjoint_left.mp ((hA.2 q hq p hp hn).2 hqi) hqx hx

private lemma fresh_erase {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A)
    {p : Entry} (hp : p ∈ A) : p.1 ∉ (A.erase p).image Prod.fst := by
  rintro hi
  obtain ⟨q,hq,he⟩ := mem_image.mp hi
  exact (hA.2 q (mem_erase.mp hq).2 p hp (mem_erase.mp hq).1).1 he

private lemma erase_card_inc {A : Assign} {p : Entry} (hp : p ∈ A) (x : V) :
    ac (A.erase p) x + (if x ∈ p.1 then 1 else 0) = ac A x := by
  change ((A.erase p).filter _).card + _ = _
  rw [filter_erase]
  split_ifs with hx
  · have h := card_erase_add_one (mem_filter.mpr ⟨hp, hx⟩ : p ∈ ai A x)
    exact h
  · change ((ai A x).erase p).card + 0 = (ai A x).card
    rw [erase_eq_of_notMem (show p ∉ ai A x by simp [ai, hx]), add_zero]

private lemma insert_card_inc {A : Assign} {p : Entry} (hp : p ∉ A) (x : V) :
    ac (insert p A) x = ac A x + (if x ∈ p.1 then 1 else 0) := by
  unfold ac ai
  rw [filter_insert]
  split_ifs with hx
  · rw [card_insert_of_notMem (fun h => hp (mem_filter.mp h).1)]
  · rw [add_zero]

private lemma ends {e : B} (he : e.card = 2) {x : V} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x,y} := by
  obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, by ext z; simp [or_comm]⟩

private lemma pair_comm (x y : V) : ({x,y} : B) = {y,x} := by
  ext z; simp [or_comm]

private def nb (E : S) (x : V) : B := univ.filter fun y => ({x,y} : B) ∈ E

private lemma mem_nb {E : S} {x y : V} : y ∈ nb E x ↔ ({x,y} : B) ∈ E := by
  simp [nb]

private lemma nb_card {E : S} (h2 : ∀ e ∈ E, e.card = 2) (x : V) :
    (nb E x).card = deg E x := by
  refine card_bij (fun y _ => ({x,y} : B)) ?_ ?_ ?_
  · intro y hy
    exact mem_filter.mpr ⟨mem_nb.mp hy, by simp⟩
  · intro y hy z _ heq
    have hyn : y ≠ x := by
      intro h; subst y
      simpa using h2 _ (mem_nb.mp hy)
    have hyz : y ∈ ({x,z} : B) := heq ▸ (by simp : y ∈ ({x,y} : B))
    exact (show y = x ∨ y = z by simpa using hyz).resolve_left hyn
  · intro e he
    obtain ⟨y, _, hy⟩ := ends (h2 e (mem_filter.mp he).1) (mem_filter.mp he).2
    exact ⟨y, mem_nb.mpr (hy ▸ (mem_filter.mp he).1), hy.symm⟩

private lemma not_self_nb {M : S} (x : V) : x ∉ nb (Pairs M) x := by
  intro h
  have := (mem_filter.mp (mem_nb.mp h)).2
  simpa using this

private lemma mem_pair_ne {M : S} {x y : V} (h : ({x,y} : B) ∈ Pairs M) : x ≠ y := by
  intro he
  subst y
  exact not_self_nb x (mem_nb.mpr h)

private lemma pair2 {M : S} {e : B} (h : e ∈ Pairs M) : e.card = 2 :=
  (mem_filter.mp h).2



private lemma split_deg {P A : S} (hA : A ⊆ P) (x : V) :
    deg (P \ A) x + deg A x = deg P x := by
  have h := card_sdiff_add_card_eq_card (filter_subset_filter (fun e => x ∈ e) hA)
  have he : (P \ A).filter (fun e => x ∈ e) =
      P.filter (fun e => x ∈ e) \ A.filter (fun e => x ∈ e) := by
    ext e
    simp only [mem_filter, mem_sdiff]
    tauto
  unfold deg
  rwa [he]

private lemma erase_deg {A : S} {e : B} (he : e ∈ A) (x : V) :
    deg (A.erase e) x + (if x ∈ e then 1 else 0) = deg A x := by
  unfold deg
  rw [filter_erase]
  split_ifs with h
  · exact card_erase_add_one (mem_filter.mpr ⟨he, h⟩)
  · rw [erase_eq_of_notMem (by simp [h]), add_zero]

private lemma insert_deg {A : S} {e : B} (he : e ∉ A) (x : V) :
    deg (insert e A) x = deg A x + (if x ∈ e then 1 else 0) := by
  unfold deg
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (fun h => he (mem_filter.mp h).1)]
  · rw [add_zero]

private lemma swap_deg {A : S} {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (he : ({x,y} : B) ∉ A) (hf : ({y,z} : B) ∈ A) (w : V) :
    deg (insert ({x,y} : B) (A.erase {y,z})) w + (if w = z then 1 else 0) =
      deg A w + (if w = x then 1 else 0) := by
  have h := insert_deg (A := A.erase {y,z}) (fun hh => he (mem_of_mem_erase hh)) w
  have hh := erase_deg hf w
  rw [h]
  by_cases h₁ : w = x
  · subst w
    simp [hxy, hxz] at hh ⊢
    omega
  by_cases h₂ : w = y
  · subst w
    simp [h₁, hyz] at hh ⊢
    omega
  by_cases h₃ : w = z
  · subst w
    simp [h₁, h₂] at hh ⊢
    omega
  simp [h₁, h₂, h₃] at hh ⊢
  omega

private lemma nb_symm {P : S} {x y : V} : y ∈ nb P x ↔ x ∈ nb P y := by
  rw [mem_nb, mem_nb, pair_comm x y]

private lemma sum_nb_swap (P : S) (X Y : B) :
    ∑ x ∈ X, (nb P x ∩ Y).card = ∑ y ∈ Y, (nb P y ∩ X).card := by
  have h (x : V) (U : B) :
      (U ∩ nb P x).card = ∑ y ∈ U, if y ∈ nb P x then 1 else 0 := by
    rw [← sum_filter]
    have he : U.filter (fun y => y ∈ nb P x) = U ∩ nb P x := by ext y; simp
    rw [he]
    simp
  -- symmetry
  simp_rw [inter_comm (nb P _) _, h]
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => sum_congr rfl (fun x _ => by simp [nb_symm (x := x) (y := y)]))

private def overflow (P A : S) (x : V) := deg P x - deg A x - 4
private def loss (P A : S) := ∑ x : V, overflow P A x
private def Cap (P : S) (l : V → ℕ) (A : S) : Prop := A ⊆ P ∧ ∀ x, l x + deg A x ≤ 5

private lemma best_cap {P : S} {l : V → ℕ} (hl : ∀ x, l x ≤ 5) :
    ∃ A, Cap P l A ∧ (∀ D, Cap P l D → loss P A ≤ loss P D) ∧
      ∀ D, Cap P l D → loss P D = loss P A → A.card ≤ D.card := by
  let C := P.powerset.filter (Cap P l)
  have hm (D : S) : D ∈ C ↔ Cap P l D := by
    simp [C, Cap]
  obtain ⟨D, hD, hmin⟩ := exists_min_image C (loss P)
    ⟨∅, (hm _).mpr ⟨empty_subset _, by simpa [deg] using hl⟩⟩
  obtain ⟨A, hA, hcard⟩ := exists_min_image (C.filter fun A => loss P A = loss P D) card
    ⟨D, mem_filter.mpr ⟨hD,rfl⟩⟩
  obtain ⟨ha, he⟩ := mem_filter.mp hA
  exact ⟨A, (hm _).mp ha, fun E hE => he.symm ▸ hmin E ((hm _).mpr hE),
    fun E hE hh => hcard E (mem_filter.mpr ⟨(hm _).mpr hE, hh.trans he⟩)⟩

private lemma loss_mono_strict {P A D : S} {u : V}
    (hu : overflow P D u < overflow P A u)
    (hle : ∀ x, overflow P D x ≤ overflow P A x) :
    loss P D < loss P A := by
  unfold loss
  exact sum_lt_sum (fun x _ => hle x) ⟨u, mem_univ _, hu⟩

private lemma loss_swap {P A D : S} {u v : V} (huv : u ≠ v)
    (h : ∀ x, deg D x + (if x = v then 1 else 0) =
      deg A x + (if x = u then 1 else 0)) :
    loss P D + overflow P A u + overflow P A v =
      loss P A + overflow P D u + overflow P D v := by
  let T := ((univ : B).erase u).erase v
  have hv : v ∈ (univ : B).erase u := by simp [huv.symm]
  have split (E : S) :
      (∑ x ∈ T, overflow P E x) + overflow P E v + overflow P E u = loss P E := by
    unfold loss
    rw [show (∑ x ∈ T, overflow P E x) + overflow P E v = _ from sum_erase_add _ _ hv,
      sum_erase_add _ _ (mem_univ u)]
  have he : ∑ x ∈ T, overflow P D x = ∑ x ∈ T, overflow P A x := by
    apply sum_congr rfl
    intro x hx
    have hxv := (mem_erase.mp hx).1
    have hxu := (mem_erase.mp (mem_erase.mp hx).2).1
    have hh := h x
    simp [hxv, hxu] at hh
    simp [overflow, hh]
  have hA := split A
  have hD := split D
  omega

/-- An alternating trace moves one selected pair incidence from its endpoint to the root.
The intermediate points recorded in the trace have full capacity. -/
private inductive Trace (P A : S) (l : V → ℕ) (u : V) : V → B → Prop
  | root : Trace P A l u u ∅
  | step {x y z : V} {Y : B} : Trace P A l u x Y →
      l y + deg A y = 5 → l z + deg A z ≤ 4 →
      y ∉ Y → z ≠ u → ({x,y} : B) ∈ P \ A → ({y,z} : B) ∈ A →
      Trace P A l u z (insert y Y)

private lemma trace_low {P A : S} {l : V → ℕ} {u x : V} {Y : B}
    (hu : l u + deg A u ≤ 4) (hp : Trace P A l u x Y) :
    l x + deg A x ≤ 4 := by
  cases hp
  · exact hu
  · assumption

private lemma trace_right {P A : S} {l : V → ℕ} {u x : V} {Y : B}
    (hp : Trace P A l u x Y) {y : V} (hy : y ∈ Y) :
    l y + deg A y = 5 := by
  induction hp with
  | root => simp at hy
  | step hp hsat _ _ _ _ _ ih =>
    rcases mem_insert.mp hy with rfl | hy
    · exact hsat
    · exact ih hy

private lemma trace_omit {P A : S} {l : V → ℕ} {u x y : V} {Y : B}
    (hp : Trace P A l u x Y) (hy : y ∈ Y) :
    ∃ z Z, Trace P A l u z Z ∧ y ∉ Z ∧ ({z,y} : B) ∈ P \ A := by
  induction hp with
  | root => simp at hy
  | @step a b c Z hp _ _ hf _ hab _ ih =>
    rcases mem_insert.mp hy with rfl | hy
    · exact ⟨a, Z, hp, hf, hab⟩
    · exact ih hy

private lemma trace_rotate {P A : S} {l : V → ℕ} {u x : V} {Y : B}
    (hA : A ⊆ P)
    (hu : l u + deg A u ≤ 4) (hp : Trace P A l u x Y) :
    ∃ D ⊆ P, (∀ w, deg D w + (if w = x then 1 else 0) =
      deg A w + (if w = u then 1 else 0)) ∧
      ∀ e, (∀ a ∈ e, l a + deg A a = 5 → a ∉ Y ∨
        ∀ b ∈ e, l b + deg A b = 5) →
        (e ∈ D ↔ e ∈ A) := by
  induction hp with
  | root => exact ⟨A, hA, fun _ => rfl, fun _ _ => Iff.rfl⟩
  | @step x y z Y hp hsat hlow hy _ he hf ih =>
    obtain ⟨D, hDP, hD, hkeep⟩ := ih
    have hx := trace_low hu hp
    have hxn : x ∉ Y := fun h => by have := trace_right hp h; omega
    have hzn : z ∉ Y := fun h => by have := trace_right hp h; omega
    have heD : ({x,y} : B) ∉ D := fun h =>
      (mem_sdiff.mp he).2 ((hkeep _ (fun a ha _ => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> exact Or.inl (by assumption))).mp h)
    have hfD : ({y,z} : B) ∈ D := (hkeep _ (fun a ha _ => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> exact Or.inl (by assumption))).mpr hf
    have hxy : x ≠ y := by intro h; subst y; omega
    have hyz : y ≠ z := by intro h; subst y; omega
    have hxz : x ≠ z := by
      intro h
      subst z
      exact heD (pair_comm y x ▸ hfD)
    let E := insert ({x,y} : B) (D.erase {y,z})
    refine ⟨E, insert_subset_iff.mpr ⟨(mem_sdiff.mp he).1, (erase_subset _ _).trans hDP⟩,
      ?_, ?_⟩
    · intro w
      have hs := swap_deg hxy hxz hyz heD hfD w
      have hh := hD w
      change deg E w + (if w = z then 1 else 0) =
        deg A w + (if w = u then 1 else 0)
      change deg E w + (if w = z then 1 else 0) = _ at hs
      omega
    · intro e h
      have hne₁ : e ≠ {x,y} := by
        rintro rfl
        rcases h y (by simp) hsat with h | h
        · exact h (mem_insert_self _ _)
        · have := h x (by simp); omega
      have hne₂ : e ≠ {y,z} := by
        rintro rfl
        rcases h y (by simp) hsat with h | h
        · exact h (mem_insert_self _ _)
        · have := h z (by simp); omega
      simpa [E, hne₁, hne₂] using hkeep e (fun a ha hs => (h a ha hs).imp
        (fun hn hay => hn (mem_insert_of_mem hay)) id)

private lemma no_overflow_trace {P A : S} {l : V → ℕ} {u : V}
    (hA : Cap P l A) (h2 : ∀ e ∈ P, e.card = 2)
    (hu : 5 ≤ deg P u - deg A u) (huL : l u + deg A u ≤ 3)
    (hmin : ∀ D, Cap P l D → loss P A ≤ loss P D) :
    ∀ x Y, Trace P A l u x Y →
      4 ≤ deg P x - deg A x := by
  intro x Y hp
  by_cases hx : x = u
  · subst x
    omega
  by_contra! hbad
  obtain ⟨D, hDP, hd, _⟩ := trace_rotate hA.1 (by omega) hp
  have hdCap : Cap P l D := ⟨hDP, fun w => by
    have hh := hd w
    have ha := hA.2 w
    by_cases h : w = u
    · subst w
      simp [(Ne.symm hx)] at hh
      omega
    · simp [h] at hh
      omega⟩
  have h := loss_swap (P := P) (Ne.symm hx) hd
  have hs := hmin D hdCap
  have hd₁ := hd u
  have hd₂ := hd x
  simp [hx, (Ne.symm hx)] at hd₁ hd₂
  simp [overflow] at h
  omega

private lemma trace_closed {P A : S} {l : V → ℕ} {u : V}
    (hA : Cap P l A) (h2 : ∀ e ∈ P, e.card = 2) (hu : 5 ≤ deg P u - deg A u)
    (huL : l u + deg A u ≤ 3)
    (hbudget : ∀ w, l w + deg P w ≤ 8)
    (hmin : ∀ D, Cap P l D → loss P A ≤ loss P D) :
    ∀ x Y, Trace P A l u x Y → ∀ y, ({x,y} : B) ∈ P \ A →
      l y + deg A y = 5 ∧ ∀ z, ({y,z} : B) ∈ A → ∃ Z, Trace P A l u z Z := by
  intro x Y hp y he
  have hux : l u + deg A u ≤ 4 := by omega
  have hxy : x ≠ y := by
    intro h; subst y
    simpa using h2 _ (mem_sdiff.mp he).1
  have hySat : l y + deg A y = 5 := by
    by_contra hns
    have hyc := hA.2 y
    have hx := trace_low hux hp
    have hxn : x ∉ Y := fun h => by have := trace_right hp h; omega
    have hyn : y ∉ Y := fun h => hns (trace_right hp h)
    obtain ⟨D, hDP, hd, hkeep⟩ := trace_rotate hA.1 hux hp
    have hno : ({x,y} : B) ∉ D := fun h =>
      (mem_sdiff.mp he).2 ((hkeep _ (fun a ha _ => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> exact Or.inl (by assumption))).mp h)
    let E := insert ({x,y} : B) D
    have hi (w : V) := insert_deg hno w
    have hE (w : V) : deg E w = deg A w + (if w = u then 1 else 0) +
        (if w = y then 1 else 0) := by
      have hh := hd w
      have hw := hi w
      change deg E w = _ + _ at hw
      by_cases h : w = x
      · subst w; simp [hxy] at hw hh ⊢; omega
      · simp [h] at hw hh; omega
    have heCap : Cap P l E := by
      refine ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp he).1,hDP⟩, fun w => ?_⟩
      rw [hE]
      have hh := hA.2 w
      split_ifs with h₁ h₂ h₂
      · subst w; omega
      · subst w; omega
      · subst w; omega
      · omega
    have hlt : loss P E < loss P A := by
      refine loss_mono_strict (u := u) ?_ (fun w => ?_)
      · unfold overflow; rw [hE]; simp; omega
      · unfold overflow; rw [hE]; omega
    exact (Nat.not_lt_of_ge (hmin E heCap)) hlt
  refine ⟨hySat, fun z hz => ?_⟩
  by_cases hzu : z = u
  · subst z; exact ⟨∅, .root⟩
  obtain ⟨w, W, hw, hwf, hwy⟩ : ∃ w W, Trace P A l u w W ∧
      y ∉ W ∧ ({w,y} : B) ∈ P \ A := by
    by_cases hy : y ∈ Y
    · exact trace_omit hp hy
    · exact ⟨x,Y,hp,hy,he⟩
  have hwL := trace_low hux hw
  have hwy' : w ≠ y := by intro h; subst y; omega
  have hyz : y ≠ z := by
    intro h; subst z; simpa using h2 _ (hA.1 hz)
  have hwz : w ≠ z := by
    intro h; subst z
    exact (mem_sdiff.mp hwy).2 (pair_comm y w ▸ hz)
  have hzLow : l z + deg A z ≤ 4 := by
    by_contra! hbad
    have hzSat := hA.2 z
    obtain ⟨D, hDP, hd, hkeep⟩ := trace_rotate hA.1 hux hw
    have hwn : w ∉ W := fun h => by have := trace_right hw h; omega
    have hnew : ({w,y} : B) ∉ D := fun h =>
      (mem_sdiff.mp hwy).2 ((hkeep _ (fun a ha _ => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl <;> exact Or.inl (by assumption))).mp h)
    have hold : ({y,z} : B) ∈ D := (hkeep _ (fun _ _ _ =>
      Or.inr (fun a ha => by
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> omega))).mpr hz
    let E := insert ({w,y} : B) (D.erase {y,z})
    have hE (p : V) : deg E p + (if p = z then 1 else 0) =
        deg A p + (if p = u then 1 else 0) := by
      have h₁ := swap_deg hwy' hwz hyz hnew hold p
      have h₂ := hd p
      change deg E p + (if p = z then 1 else 0) = _ at h₁
      omega
    have heCap : Cap P l E := by
      refine ⟨insert_subset_iff.mpr ⟨(mem_sdiff.mp hwy).1, (erase_subset _ _).trans hDP⟩, fun p => ?_⟩
      have hh := hE p
      have hcap := hA.2 p
      by_cases h : p = u
      · subst p; simp [(Ne.symm hzu)] at hh; omega
      · simp [h] at hh; omega
    have hmain := loss_swap (P := P) (Ne.symm hzu) hE
    have hmin' := hmin E heCap
    have hh₁ := hE u
    have hh₂ := hE z
    have hb := hbudget z
    simp [hzu, (Ne.symm hzu)] at hh₁ hh₂
    simp [overflow] at hmain
    omega
  exact ⟨insert y W, .step hw hySat hzLow hwf hzu hwy hz⟩

private lemma nb_disjoint {P A : S} (x : V) :
    Disjoint (nb (P \ A) x) (nb A x) := by
  rw [disjoint_left]
  intro y hy hy'
  exact (mem_sdiff.mp (mem_nb.mp hy)).2 (mem_nb.mp hy')

private lemma card_nb_inside_le {P A : S} {y : V} {X : B}
    (hA : nb A y ⊆ X) (h₂ : ∀ e ∈ A, e.card = 2) :
    (nb (P \ A) y ∩ X).card + deg A y ≤ X.card := by
  rw [← nb_card h₂ y, ← card_union_of_disjoint ((nb_disjoint y).mono_left inter_subset_left)]
  exact card_le_card (union_subset inter_subset_right hA)

/- A deficit reaches a set of points that each retain at least four pairs. Counting their
neighbors first restricts the set to two points, then reduces it to a single point whose
residual neighbors would all have large-block degree five. -/
set_option maxHeartbeats 1000000 in
private theorem capacity_cover (P : S) (l : V → ℕ) (F : B)
    (hF : F.card = 5) (h2 : ∀ e ∈ P, e.card = 2)
    (h6 : ∀ x, deg P x ≤ 6)
    (hbudget : ∀ x, deg P x + 2 * l x + (if x ∈ F then 2 else 0) ≤ 11)
    (hout : ∀ x, x ∉ F → ((nb P x) \ F).card + l x ≤ 6)
    (hleaf : ∀ x y, y ∈ nb P x → l y = 5 → x ∉ F ∧ 2 ≤ l x) :
    ∃ A, Cap P l A ∧ (∀ x, deg (P \ A) x ≤ 4) ∧
      ∀ e ∈ A, ∃ x ∈ e, 4 ≤ deg (P \ A) x := by
  have hl (x : V) : l x ≤ 5 := by have := hbudget x; omega
  have h8 (x : V) : l x + deg P x ≤ 8 := by
    have := hbudget x
    have := h6 x
    omega
  obtain ⟨A, hA, hmin, hminimal⟩ := best_cap (P := P) hl
  let R := P \ A
  have hA2 : ∀ e ∈ A, e.card = 2 := fun e he => h2 e (hA.1 he)
  have hR2 : ∀ e ∈ R, e.card = 2 := fun e he => h2 e (mem_sdiff.mp he).1
  have hd (x : V) : deg R x + deg A x = deg P x := split_deg hA.1 x
  have hcover : ∀ x, deg R x ≤ 4 := by
    by_contra! hbad
    obtain ⟨u, hu⟩ := hbad
    have hu' : 5 ≤ deg P u - deg A u := by have := hd u; omega
    have huL : l u + deg A u ≤ 3 := by have := h8 u; have := hd u; omega
    let X := (univ : B).filter (fun x => ∃ Y, Trace P A l u x Y)
    have hXu : u ∈ X := mem_filter.mpr ⟨mem_univ _, ∅, .root⟩
    have hX (x : V) (hx : x ∈ X) : 4 ≤ deg R x := by
      obtain ⟨Y, hY⟩ := (mem_filter.mp hx).2
      have h := no_overflow_trace hA h2 hu' huL hmin x Y hY
      have := hd x
      omega
    let Y := (univ : B).filter (fun y => ∃ x ∈ X, y ∈ nb R x)
    have hY (y : V) (hy : y ∈ Y) : l y + deg A y = 5 ∧ nb A y ⊆ X := by
      obtain ⟨x, hx, hxy⟩ := (mem_filter.mp hy).2
      obtain ⟨Z, hZ⟩ := (mem_filter.mp hx).2
      obtain ⟨hs, hh⟩ := trace_closed hA h2 hu' huL h8 hmin x Z hZ y (mem_nb.mp hxy)
      exact ⟨hs, fun z hz => mem_filter.mpr ⟨mem_univ _, hh z (mem_nb.mp hz)⟩⟩
    have hsub (x : V) (hx : x ∈ X) : nb R x ⊆ Y :=
      fun y hy => mem_filter.mpr ⟨mem_univ _, x, hx, hy⟩
    have hsumR : ∑ x ∈ X, deg R x = ∑ y ∈ Y, (nb R y ∩ X).card := by
      rw [← sum_nb_swap]
      apply sum_congr rfl
      intro x hx
      rw [inter_eq_left.mpr (hsub x hx), nb_card hR2]
    have hsumA : ∑ y ∈ Y, deg A y ≤ ∑ x ∈ X, deg A x := by
      calc
        _ = ∑ y ∈ Y, (nb A y ∩ X).card := sum_congr rfl fun y hy => by
          rw [inter_eq_left.mpr (hY y hy).2, nb_card hA2]
        _ = ∑ x ∈ X, (nb A x ∩ Y).card := (sum_nb_swap A X Y).symm
        _ ≤ _ := sum_le_sum fun x _ => by
          rw [← nb_card hA2 x]
          exact card_le_card inter_subset_left
    have hdegrees : 4 * X.card + 1 ≤ ∑ x ∈ X, deg R x ∧
        (∑ x ∈ X, deg A x) + 1 ≤ 2 * X.card := by
      have hRL : 4 * (X.erase u).card ≤ ∑ x ∈ X.erase u, deg R x := by
        simpa [mul_comm] using (sum_le_sum (s := X.erase u) (f := fun _ => (4 : ℕ))
          (g := fun x => deg R x) fun x hx => hX x (mem_of_mem_erase hx))
      have hAL : (∑ x ∈ X.erase u, deg A x) ≤ 2 * (X.erase u).card := by
        simpa [mul_comm] using (sum_le_sum (s := X.erase u) (g := fun _ => (2 : ℕ))
          (f := fun x => deg A x) fun x hx => by
            have := hX x (mem_of_mem_erase hx)
            have := hd x
            have := h6 x
            omega)
      have hc := card_erase_add_one hXu
      have hSr := sum_erase_add X (fun x => deg R x) hXu
      have hSa := sum_erase_add X (fun x => deg A x) hXu
      have hdu := hd u
      have h6u := h6 u
      constructor <;> omega
    have hboundY (y : V) (hy : y ∈ Y) :
        deg R y + (if y ∈ F then 1 else 0) ≤
          deg A y + (if y ∈ F then 0 else 1) := by
      have := (hY y hy).1
      have := hd y
      have hh := hbudget y
      split_ifs at hh ⊢ <;> omega
    have hY7 : (Y \ F).card ≤ 7 := by
      have h := card_sdiff_add_card_eq_card (subset_univ F)
      rw [card_univ, Fintype.card_fin, hF] at h
      have hh := card_le_card (show Y \ F ⊆ (univ : B) \ F from fun _ hy => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hy).2⟩)
      omega
    have hbound : (∑ y ∈ Y, (nb R y ∩ X).card) ≤ (∑ y ∈ Y, deg A y) + 7 := by
      have hsub (y : V) : (nb R y ∩ X).card ≤ deg R y := by
        rw [← nb_card hR2 y]
        exact card_le_card inter_subset_left
      calc
        _ ≤ ∑ y ∈ Y, (deg A y + if y ∉ F then 1 else 0) := sum_le_sum fun y hy => by
          have h := hboundY y hy
          have hy' := hsub y
          by_cases hyF : y ∈ F <;> simp [hyF] at h ⊢ <;> omega
        _ = (∑ y ∈ Y, deg A y) + (Y \ F).card := by
          rw [sum_add_distrib, ← sum_filter]
          have he : Y.filter (· ∉ F) = Y \ F := by ext y; simp
          simp [he]
        _ ≤ _ := Nat.add_le_add_left hY7 _
    have hX2 : X.card ≤ 2 := by omega
    have hYpos (y : V) (hy : y ∈ Y) : 0 < (nb R y ∩ X).card := by
      obtain ⟨x, hx, hxy⟩ := (mem_filter.mp hy).2
      exact card_pos.mpr ⟨x, mem_inter.mpr ⟨nb_symm.mp hxy, hx⟩⟩
    have hYone (y : V) (hy : y ∈ Y) : (nb R y ∩ X).card ≤ 1 ∧ y ∉ F := by
      have h₁ := card_nb_inside_le (P := P) (hY y hy).2 hA2
      change (nb R y ∩ X).card + deg A y ≤ X.card at h₁
      have h₂ := hboundY y hy
      have h₃ := hYpos y hy
      have hle : (nb R y ∩ X).card ≤ deg R y := by
        rw [← nb_card hR2 y]
        exact card_le_card inter_subset_left
      have hn : y ∉ F := by
        intro h
        simp [h] at h₂
        omega
      simp [hn] at h₂
      exact ⟨by omega, hn⟩
    have hYcard : Y.card ≤ 7 := by
      have he : Y \ F = Y := by
        ext y
        exact ⟨fun h => (mem_sdiff.mp h).1,
          fun h => mem_sdiff.mpr ⟨h, (hYone y h).2⟩⟩
      rwa [he] at hY7
    have hYsum : (∑ y ∈ Y, (nb R y ∩ X).card) ≤ 7 := by
      calc
        _ ≤ ∑ _y ∈ Y, (1 : ℕ) := sum_le_sum fun y hy => (hYone y hy).1
        _ ≤ _ := by simpa using hYcard
    have hX1 : X.card = 1 := by
      have := card_pos.mpr ⟨u,hXu⟩
      omega
    have hYleaf (y : V) (hy : y ∈ Y) : l y = 5 := by
      have h := card_nb_inside_le (P := P) (hY y hy).2 hA2
      have h' := hYpos y hy
      have hs := (hY y hy).1
      change (nb R y ∩ X).card + deg A y ≤ X.card at h
      omega
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (nb R u).card by rw [nb_card hR2]; omega)
    have hleaf' := hleaf u y (mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hy)).1)
      (hYleaf y (hsub u hXu hy))
    have huout := hout u hleaf'.1
    have hle : (nb R u).card ≤ ((nb P u) \ F).card := card_le_card fun y hy =>
      mem_sdiff.mpr ⟨mem_nb.mpr (mem_sdiff.mp (mem_nb.mp hy)).1, (hYone y (hsub u hXu hy)).2⟩
    rw [nb_card hR2] at hle
    omega
  refine ⟨A, hA, hcover, fun e he => ?_⟩
  by_contra! hbad
  let D := A.erase e
  have hsub := (erase_subset e A).trans hA.1
  have hD : Cap P l D := ⟨hsub, fun x => (Nat.add_le_add_left
    (card_le_card (filter_subset_filter _ (erase_subset e A))) _).trans (hA.2 x)⟩
  have hzero (E : S) (hE : ∀ x, deg P x - deg E x ≤ 4) : loss P E = 0 := by
    apply sum_eq_zero
    intro x _
    unfold overflow
    have hh := hE x
    omega
  have hA0 := hzero A (fun x => by have := hd x; have := hcover x; omega)
  have hD0 := hzero D (fun x => by
    have hh := erase_deg he x
    change deg D x + _ = _ at hh
    have hs := hd x
    have hr : deg R x ≤ 4 := hcover x
    by_cases hx : x ∈ e
    · have hb : deg R x < 4 := hbad x hx
      have hd' : deg D x + 1 = deg A x := by simpa [hx] using hh
      omega
    · have hd' : deg D x = deg A x := by simpa [hx] using hh
      omega)
  have h := hminimal D hD (hD0.trans hA0.symm)
  have hc := card_erase_add_one he
  change D.card + 1 = A.card at hc
  omega

private lemma img_sub {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A) :
    A.image Prod.fst ⊆ Pairs M := by
  intro e he
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  exact (hA.1 p hp).1

private lemma ac_eq_deg {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A) (x : V) :
    ac A x = deg (A.image Prod.fst) x := by
  refine card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  · intro p hp q hq h
    by_contra hn
    exact (hA.2 p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 hn).1 h
  · intro e he
    obtain ⟨p, hp, heq⟩ := mem_image.mp (mem_filter.mp he).1
    exact ⟨p, mem_filter.mpr ⟨hp, heq ▸ (mem_filter.mp he).2⟩, heq⟩

private lemma card_img {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A) :
    (A.image Prod.fst).card = A.card := by
  apply card_image_of_injOn
  intro p hp q hq he
  by_contra hn
  exact (hA.2 p hp q hq hn).1 he

private lemma free_both (F G : Finset I) (h : F.card + G.card < 8) :
    ∃ i, i ∉ F ∧ i ∉ G := by
  by_contra! hno
  have he : F ∪ G = univ := eq_univ_of_forall fun i => by
    by_cases hF : i ∈ F
    · exact mem_union_left _ hF
    · exact mem_union_right _ (hno i hF)
  have hh := card_union_le F G
  rw [he, card_univ, Fintype.card_fin] at hh
  omega

private lemma paint_edges {M : S} {c : Paint M 8} (hc : Proper c)
    {A : S} (hA : A ⊆ Pairs M)
    (hl : ∀ x, td M x + deg A x ≤ 5)
    (ht : ∀ e ∈ A, ∃ x ∈ e, td M x + deg A x ≤ 4) :
    ∃ D, Valid c D ∧ D.image Prod.fst = A := by
  suffices h : ∀ E ⊆ A, ∃ D, Valid c D ∧ D.image Prod.fst = E from h A (Subset.refl _)
  intro E
  induction E using Finset.induction_on with
  | empty => intro _; exact ⟨∅, by simp [Valid], by simp⟩
  | @insert e E he ih =>
    intro hsub
    have hE : E ⊆ A := (subset_insert _ _).trans hsub
    have heA := hsub (mem_insert_self _ _)
    obtain ⟨D, hD, hDE⟩ := ih hE
    obtain ⟨x, hx, hxt⟩ := ht e heA
    obtain ⟨y, hy, rfl⟩ := ends (pair2 (hA heA)) hx
    have hcap (z : V) (hz : z ∈ ({x,y} : B)) :
        ac D z + 1 ≤ deg A z := by
      rw [ac_eq_deg hD, hDE, ← show deg (insert ({x,y} : B) E) z = deg E z + 1
        from by rw [insert_deg he]; simp [hz]]
      exact card_le_card (filter_subset_filter _ hsub)
    have hcx := hcap x (by simp)
    have hcy := hcap y (by simp)
    obtain ⟨i, hix, hiy⟩ := free_both (used c D x) (used c D y) (by
      rw [used_card hc hD, used_card hc hD]
      have := hl y
      omega)
    refine ⟨insert (({x,y} : B), i) D, valid_ins hD (hA heA) (hDE.symm ▸ he) ?_,
      by rw [image_insert, hDE]⟩
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

private def rem {M : S} (A : Assign) (x : V) := deg (Pairs M) x - ac A x
private def tight {M : S} (A : Assign) : B := univ.filter fun x => rem (M := M) A x = 4
private def Ready {M : S} (c : Paint M 8) (A : Assign) : Prop :=
  Valid c A ∧ ∀ x, rem (M := M) A x ≤ 4

private lemma rem_eq {M : S} {c : Paint M 8} {A : Assign} (hA : Valid c A) (x : V) :
    rem (M := M) A x = deg (Pairs M \ A.image Prod.fst) x := by
  unfold rem
  rw [ac_eq_deg hA]
  have := split_deg (img_sub hA) x
  omega

private lemma best_paint {M : S} {c : Paint M 8} (h : ∃ A, Ready c A) :
    ∃ A, Ready c A ∧ (∀ D, Ready c D → D.card ≤ A.card) ∧
      (∀ D, Ready c D → D.card = A.card → (tight (M := M) A).card ≤ (tight (M := M) D).card) := by
  let cand := ((Pairs M).product (univ : Finset I)).powerset.filter (Ready c)
  have hm (A : Assign) : A ∈ cand ↔ Ready c A := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_powerset.mpr ?_, h⟩⟩
    exact fun p hp => mem_product.mpr ⟨(h.1.1 p hp).1, mem_univ _⟩
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD, hmax⟩ := exists_max_image cand card ⟨C, (hm _).mpr hC⟩
  let wins := cand.filter fun A => A.card = D.card
  obtain ⟨A, hA, hcard⟩ := exists_min_image wins (fun A => (tight (M := M) A).card)
    ⟨D, mem_filter.mpr ⟨hD,rfl⟩⟩
  have ha := (mem_filter.mp hA).2
  exact ⟨A, (hm _).mp (mem_filter.mp hA).1,
    fun E hE => ha.symm ▸ hmax E ((hm _).mpr hE),
    fun E hE hs => hcard E (mem_filter.mpr ⟨(hm _).mpr hE, hs.trans ha⟩)⟩

private lemma ready_insert {M : S} {c : Paint M 8} {A : Assign} (hA : Ready c A)
    {e : B} {i : I} (he : e ∈ Pairs M) (hf : e ∉ A.image Prod.fst)
    (hfree : ∀ x ∈ e, i ∉ used c A x) : Ready c (insert (e,i) A) := by
  refine ⟨valid_ins hA.1 he hf hfree, fun x => ?_⟩
  have hn : (e,i) ∉ A := fun h => hf (mem_image_of_mem _ h)
  have h := insert_card_inc hn x
  have hr := hA.2 x
  unfold rem at hr ⊢
  omega

private lemma used_full {M : S} {c : Paint M 8} {A : Assign} (hA : Ready c A)
    (hmax : ∀ D, Ready c D → D.card ≤ A.card)
    {x y : V} (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    used c A x ∪ used c A y = univ := by
  apply eq_univ_of_forall
  intro i
  by_contra hn
  have hv := ready_insert hA he hf (i := i) (by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact fun h => hn (mem_union_left _ h)
    · exact fun h => hn (mem_union_right _ h))
  have hm := hmax _ hv
  rw [card_insert_of_notMem (fun h => hf (mem_image_of_mem _ h))] at hm
  omega

private lemma complementary {F G : Finset I} (h : F ∪ G = univ)
    (hF : F.card ≤ 4) (hG : G.card ≤ 4) :
    F.card = 4 ∧ G.card = 4 ∧ G = univ \ F := by
  have hc := card_union_add_card_inter F G
  rw [h, card_univ, Fintype.card_fin] at hc
  have hdis : Disjoint F G := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  refine ⟨by omega, by omega, ?_⟩
  ext i
  constructor
  · intro hi
    exact mem_sdiff.mpr ⟨mem_univ _, fun h => disjoint_left.mp hdis h hi⟩
  · intro hi
    have hu : i ∈ F ∪ G := h.symm ▸ mem_univ i
    exact (mem_union.mp hu).resolve_left (mem_sdiff.mp hi).2

private lemma used_ins {M : S} {c : Paint M 8} {A : Assign} {p : Entry} {x : V} {i : I} :
    i ∈ used c (insert p A) x ↔
      i ∈ used c A x ∨ (x ∈ p.1 ∧ p.2 = i) := by
  simp only [used, mem_union, mem_pc, mem_insert]
  constructor
  · rintro (ht | ⟨q, (rfl | hq), hx, hi⟩)
    · exact Or.inl (Or.inl ht)
    · exact Or.inr ⟨hx, hi⟩
    · exact Or.inl (Or.inr ⟨q,hq,hx,hi⟩)
  · rintro ((ht | ⟨q,hq,hx,hi⟩) | ⟨hx,hi⟩)
    · exact Or.inl ht
    · exact Or.inr ⟨q,Or.inr hq,hx,hi⟩
    · exact Or.inr ⟨p,Or.inl rfl,hx,hi⟩

private lemma add_after_recolor {M : S} {c : Paint M 8} {A : Assign}
    (hA : Ready c A) (hmax : ∀ D, Ready c D → D.card ≤ A.card)
    {x y z : V} {i : I} (hp : (({x,z} : B),i) ∈ A)
    (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst)
    (hiy : i ∉ used c A y) :
    (univ : Finset I) \ used c A x ⊆ used c A z := by
  intro j hj
  by_contra hjz
  have hjx := (mem_sdiff.mp hj).2
  have hix : i ∈ used c A x := mem_union_right _ (mem_pc.mpr ⟨_,hp,by simp,rfl⟩)
  have hij : i ≠ j := fun h => hjx (h ▸ hix)
  have hxy := mem_pair_ne he
  have hyz : y ≠ z := by
    intro h
    subst z
    exact hf (mem_image_of_mem Prod.fst hp)
  let p : Entry := ({x,z},i)
  let q : Entry := ({x,z},j)
  let D := insert q (A.erase p)
  have hp1 := (hA.1.1 p hp).1
  have hq : q ∉ A.erase p := by
    intro h
    have hh : p.1 ∈ (A.erase p).image Prod.fst := mem_image.mpr ⟨q,h,rfl⟩
    exact fresh_erase (p := p) hA.1 hp hh
  have hDval : Valid c D := valid_ins (valid_sub hA.1 (erase_subset _ _)) hp1
    (fresh_erase hA.1 hp) (by
      intro w hw hw'
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hjx (used_sub (erase_subset _ _) _ hw')
      · exact hjz (used_sub (erase_subset _ _) _ hw'))
  have hD : Ready c D := ⟨hDval, fun w => by
    have hi := insert_card_inc hq w
    have her := erase_card_inc hp w
    change ac D w = ac (A.erase p) w + (if w ∈ ({x,z} : B) then 1 else 0) at hi
    change ac (A.erase p) w + (if w ∈ ({x,z} : B) then 1 else 0) = ac A w at her
    have hh := hA.2 w
    unfold rem at hh ⊢
    omega⟩
  have hDF : ({x,y} : B) ∉ D.image Prod.fst := by
    intro hd
    obtain ⟨r, hr, hrE⟩ := mem_image.mp hd
    rcases mem_insert.mp hr with rfl | hr
    · exact hf (mem_image.mpr ⟨p,hp,hrE⟩)
    · exact hf (mem_image.mpr ⟨r,mem_of_mem_erase hr,hrE⟩)
  have hcard : D.card = A.card := by
    unfold D
    rw [card_insert_of_notMem hq, card_erase_add_one hp]
  have hiFree (w : V) (hw : w ∈ ({x,y} : B)) : i ∉ used c D w := by
    intro hi
    rcases used_ins.mp hi with hh | hh
    · simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact erase_free (p := p) hA.1 hp (by simp [p]) hh
      · exact hiy (used_sub (erase_subset _ _) _ hh)
    · exact hij hh.2.symm
  have hv := hmax _ (ready_insert hD he hDF hiFree)
  rw [card_insert_of_notMem (fun h => hDF (mem_image_of_mem _ h)), hcard] at hv
  omega

private lemma swap_ready_degree {A : Assign} {x y z : V} {i : I}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : (({x,z} : B),i) ∈ A) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    let D := insert (({x,y} : B),i) (A.erase (({x,z} : B),i))
    D.card = A.card ∧ ∀ w, ac D w + (if w = z then 1 else 0) =
      ac A w + (if w = y then 1 else 0) := by
  let p : Entry := ({x,z},i)
  let q : Entry := ({x,y},i)
  have hq : q ∉ A.erase p := fun h => hf (mem_image_of_mem _ (mem_of_mem_erase h))
  refine ⟨by rw [card_insert_of_notMem hq, card_erase_add_one hp], fun w => ?_⟩
  have hi := insert_card_inc hq w
  have hh := erase_card_inc hp w
  by_cases h₁ : w = x
  · subst w; simp [p,q,hxy,hxz] at hi hh ⊢; omega
  by_cases h₂ : w = y
  · subst w; simp [p,q,h₁,hyz] at hi hh ⊢; omega
  by_cases h₃ : w = z
  · subst w; simp [p,q,h₁,h₂] at hi hh ⊢; omega
  simp [p,q,h₁,h₂,h₃] at hi hh ⊢
  omega

private lemma comp_comp (U : Finset I) :
    (univ : Finset I) \ (univ \ U) = U := by ext i; simp

private lemma comp_card (U : Finset I) (hU : U.card = 4) :
    ((univ : Finset I) \ U).card = 4 := by
  have h := card_sdiff_add_card_eq_card (subset_univ U)
  rw [card_univ, Fintype.card_fin, hU] at h
  omega

private lemma used_pair_unique {M : S} {c : Paint M 8} {A : Assign}
    (hA : Valid c A) {x x' z : V} {i : I}
    (hxz : x ≠ z) (h : (({x,z} : B),i) ∈ A) (h' : (({x',z} : B),i) ∈ A) :
    x = x' := by
  have he : (({x,z} : B),i) = (({x',z} : B),i) := by
    by_contra hn
    exact disjoint_left.mp ((hA.2 _ h _ h' hn).2 rfl) (by simp : z ∈ ({x,z} : B)) (by simp)
  have hpair := congrArg Prod.fst he
  change ({x,z} : B) = {x',z} at hpair
  have hm : x ∈ ({x',z} : B) := hpair ▸ (by simp)
  exact (show x = x' ∨ x = z by simpa using hm).resolve_right hxz

set_option maxHeartbeats 1200000 in
private lemma witness_of_tight_edge {M : S} {c : Paint M 8} (hc : Proper c) {A : Assign}
    (hA : Ready c A) (hmax : ∀ D, Ready c D → D.card ≤ A.card)
    (hmin : ∀ D, Ready c D → D.card = A.card →
      (tight (M := M) A).card ≤ (tight (M := M) D).card)
    (h8 : ∀ x, td M x + pd M x ≤ 8)
    (hbudget : ∀ x, pd M x + 2 * td M x ≤ 11)
    {x y : V} (hx : rem (M := M) A x = 4) (hy : rem (M := M) A y = 4)
    (he : ({x,y} : B) ∈ Pairs M) (hf : ({x,y} : B) ∉ A.image Prod.fst) :
    ∃ z i, x ≠ z ∧ (({x,z} : B),i) ∈ A ∧ i ∈ used c A x ∧
      rem (M := M) A z = 3 ∧ td M z + pd M z = 8 ∧
      used c A z = insert i (univ \ used c A x) := by
  have hsum (v : V) : (used c A v).card + rem (M := M) A v = td M v + pd M v := by
    rw [used_card hc hA.1]
    have h : deg (Pairs M \ A.image Prod.fst) v + deg (A.image Prod.fst) v = pd M v :=
      split_deg (img_sub hA.1) v
    rw [rem_eq hA.1, ac_eq_deg hA.1]
    omega
  obtain ⟨hxc, hyc, hcomp⟩ := complementary (used_full hA hmax he hf)
    (by have := hsum x; have := h8 x; omega) (by have := hsum y; have := h8 y; omega)
  have hax : 0 < ac A x := by
    have hh := used_card hc hA.1 x
    have hb := hbudget x
    have hsumx := hsum x
    omega
  obtain ⟨p, hp⟩ := card_pos.mp hax
  obtain ⟨hpA, hxp⟩ := mem_filter.mp hp
  obtain ⟨z, hzx, heq⟩ := ends (pair2 (hA.1.1 p hpA).1) hxp
  let i := p.2
  have hp' : (({x,z} : B),i) ∈ A := by simpa [i, ← heq] using hpA
  have hi : i ∈ used c A x := mem_union_right _ (mem_pc.mpr ⟨_,hp',by simp,rfl⟩)
  have hiz : i ∈ used c A z := mem_union_right _ (mem_pc.mpr ⟨_,hp',by simp,rfl⟩)
  have hiy : i ∉ used c A y := by
    rw [hcomp]
    exact fun h => (mem_sdiff.mp h).2 hi
  have hsub : insert i ((univ : Finset I) \ used c A x) ⊆ used c A z :=
    insert_subset_iff.mpr ⟨hiz, add_after_recolor hA hmax hp' he hf hiy⟩
  have hcard : (insert i ((univ : Finset I) \ used c A x)).card = 5 := by
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp h).2 hi), comp_card _ hxc]
  have hzC := card_le_card hsub
  rw [hcard] at hzC
  have hzr : rem (M := M) A z ≤ 3 := by have := hsum z; have := h8 z; omega
  have hxy := mem_pair_ne he
  have hyz : y ≠ z := fun h => hf (by subst z; exact mem_image_of_mem _ hp')
  let D := insert (({x,y} : B), i) (A.erase (({x,z} : B), i))
  obtain ⟨hDC, hDdeg⟩ := swap_ready_degree hxy hzx.symm hyz hp' hf
  change D.card = A.card at hDC
  have hDV : Valid c D := valid_ins (valid_sub hA.1 (erase_subset _ _)) he
    (fun h => hf (image_subset_image (erase_subset _ _) h)) (by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact erase_free hA.1 hp' (by simp)
      · exact fun h => hiy (used_sub (erase_subset _ _) _ h))
  have hrem (w : V) :
      rem (M := M) D w + (if w = y then 1 else 0) =
        rem (M := M) A w + (if w = z then 1 else 0) := by
    have h := hDdeg w
    change ac D w + _ = _ at h
    have h₁ := split_deg (img_sub hA.1) w
    have h₂ := split_deg (img_sub hDV) w
    rw [← ac_eq_deg hA.1] at h₁
    rw [← ac_eq_deg hDV] at h₂
    unfold rem
    omega
  have hDr : Ready c D := ⟨hDV, fun w => by
    have h := hrem w
    have hh := hA.2 w
    by_cases hw : w = z
    · subst w; simp [hyz.symm] at h; omega
    · simp [hw] at h; omega⟩
  have hzeq : rem (M := M) A z = 3 := by
    by_contra hne
    have hsub' : tight (M := M) D ⊆ (tight (M := M) A).erase y := by
      intro w hw
      have hd := (mem_filter.mp hw).2
      have hh := hrem w
      by_cases hwy : w = y
      · subst w; simp [hyz, hy, hd] at hh
      by_cases hwz : w = z
      · subst w; simp [hyz.symm, hd] at hh; omega
      simp [hwy, hwz, hd] at hh
      exact mem_erase.mpr ⟨hwy, mem_filter.mpr ⟨mem_univ _, hh.symm⟩⟩
    have h₁ := card_le_card hsub'
    have h₂ := card_erase_add_one (mem_filter.mpr ⟨mem_univ y, hy⟩ : y ∈ tight (M := M) A)
    change ((tight (M := M) A).erase y).card + 1 = (tight (M := M) A).card at h₂
    have h₃ := hmin D hDr hDC
    omega
  have hzTot := hsum z
  have hzU : (used c A z).card = 5 := by have := h8 z; omega
  exact ⟨z, i, hzx.symm, hp', hi, hzeq, by omega,
    (eq_of_subset_of_card_le hsub (by omega)).symm⟩

private lemma avoid_three {P : S}
    (U : V → Finset I) (hU : ∀ x y, y ∈ nb P x → U y = univ \ U x)
    (x y z : V) (hxy : y ∈ nb P x) (hyz : z ∈ nb P y) :
    z ∉ nb P x := by
  intro hxz
  have hh := hU y z hyz
  rw [hU x y hxy, comp_comp, hU x z hxz] at hh
  by_cases h : (0 : I) ∈ U x
  · exact (mem_sdiff.mp (hh.symm ▸ h : (0 : I) ∈ univ \ U x)).2 h
  · exact h (hh ▸ (mem_sdiff.mpr ⟨mem_univ _,h⟩ : (0 : I) ∈ univ \ U x))

/- Four consecutive points in a residual tight cycle need four distinct exchange endpoints
outside the cycle. All eight points would have to avoid the five-point block. -/
set_option maxHeartbeats 1400000 in
private theorem tight_forest {M : S} (F : B) (hF : F.card = 5)
    (h8 : ∀ x, td M x + pd M x ≤ 8)
    (h7 : ∀ x ∈ F, td M x + pd M x ≤ 7)
    (hbudget : ∀ x, pd M x + 2 * td M x ≤ 11)
    {c : Paint M 8} (hc : Proper c) {A : Assign}
    (hA : Ready c A) (hmax : ∀ D, Ready c D → D.card ≤ A.card)
    (hmin : ∀ D, Ready c D → D.card = A.card →
      (tight (M := M) A).card ≤ (tight (M := M) D).card) :
    ∀ Q ⊆ tight (M := M) A, Q.Nonempty →
      ∃ x ∈ Q, ((Pairs M \ A.image Prod.fst).filter fun e => x ∈ e ∧ e ⊆ Q).card ≤ 1 := by
  intro Q hQ hQne
  by_contra! hbad
  let R := Pairs M \ A.image Prod.fst
  let P := R.filter fun e => e ⊆ Q
  have hP2 : ∀ e ∈ P, e.card = 2 := fun e he =>
    pair2 (mem_sdiff.mp (mem_filter.mp he).1).1
  let U := used c A
  have hsum (v : V) : (U v).card + rem (M := M) A v = td M v + pd M v := by
    change (used c A v).card + _ = _
    rw [used_card hc hA.1]
    have h : deg (Pairs M \ A.image Prod.fst) v + deg (A.image Prod.fst) v = pd M v :=
      split_deg (img_sub hA.1) v
    rw [rem_eq hA.1, ac_eq_deg hA.1]
    omega
  have hPr (x : V) (hx : x ∈ Q) : 2 ≤ (nb P x).card := by
    rw [nb_card hP2]
    have he : P.filter (fun e => x ∈ e) = R.filter (fun e => x ∈ e ∧ e ⊆ Q) := by
      ext e; simp only [P, mem_filter]; tauto
    unfold deg
    rw [he]
    exact hbad x hx
  have hends {x y : V} (h : y ∈ nb P x) : y ∈ Q ∧ x ∈ Q ∧
      ({x,y} : B) ∈ Pairs M ∧ ({x,y} : B) ∉ A.image Prod.fst := by
    obtain ⟨hr, hsub⟩ := mem_filter.mp (mem_nb.mp h)
    exact ⟨hsub (by simp), hsub (by simp), (mem_sdiff.mp hr).1, (mem_sdiff.mp hr).2⟩
  have hT (x : V) (hx : x ∈ Q) : rem (M := M) A x = 4 := (mem_filter.mp (hQ hx)).2
  have hcomp (x y : V) (hxy : y ∈ nb P x) : (U x).card = 4 ∧
      U y = univ \ U x := by
    obtain ⟨hy,hx,he,hf⟩ := hends hxy
    have hsx := hsum x
    have hsy := hsum y
    have hx' := hT x hx
    have hy' := hT y hy
    have hs₁ := h8 x
    have hs₂ := h8 y
    obtain ⟨h₁,_,h₂⟩ := complementary (used_full hA hmax he hf)
      (show (U x).card ≤ 4 by omega) (show (U y).card ≤ 4 by omega)
    exact ⟨h₁,h₂⟩
  obtain ⟨a, ha⟩ := hQne
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (nb P a).card by have := hPr a ha; omega)
  have haB := (hends hb).2.1
  have hbB := (hends hb).1
  have hab := mem_pair_ne (hends hb).2.2.1
  obtain ⟨d, hd, hda⟩ := exists_mem_ne (show 1 < (nb P b).card from hPr b hbB) a
  have hdB := (hends hd).1
  have hbd := mem_pair_ne (hends hd).2.2.1
  obtain ⟨e, he, heb⟩ := exists_mem_ne (show 1 < (nb P d).card from hPr d hdB) b
  have heB := (hends he).1
  have hde := mem_pair_ne (hends he).2.2.1
  have hea : e ≠ a := by
    intro h; subst e
    exact avoid_three U (fun x y h => (hcomp x y h).2) a b d hb hd (nb_symm.mp he)
  let W := Q.filter fun x => U x = U a ∨ U x = univ \ U a
  have hUa : (U a).card = 4 := (hcomp a b hb).1
  have hUb := (hcomp a b hb).2
  have hUd : U d = U a := by rw [(hcomp b d hd).2, hUb, comp_comp]
  have hUe : U e = univ \ U a := by rw [(hcomp d e he).2, hUd]
  have hW4 : 4 ≤ W.card := by
    have hsub : ({a,b,d,e} : B) ⊆ W := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact mem_filter.mpr ⟨ha, Or.inl rfl⟩
      · exact mem_filter.mpr ⟨hbB, Or.inr hUb⟩
      · exact mem_filter.mpr ⟨hdB, Or.inl hUd⟩
      · exact mem_filter.mpr ⟨heB, Or.inr hUe⟩
    have h := card_le_card hsub
    simpa [hab, hda.symm, hea.symm, hbd, heb.symm, hde] using h
  have hWout (x : V) (hx : x ∈ W) : x ∉ F := by
    intro h
    have hxQ := (mem_filter.mp hx).1
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (nb P x).card by have := hPr x hxQ; omega)
    have h₁ := (hcomp x y hy).1
    have h₂ := h7 x h
    have h₃ := hsum x
    have h₄ := hT x hxQ
    omega
  have hwit (x : V) (hx : x ∈ W) :
      ∃ z i, x ≠ z ∧ (({x,z} : B),i) ∈ A ∧ i ∈ U x ∧
        z ∈ (((univ : B) \ F) \ W) ∧ (U z) = insert i (univ \ U x) := by
    have hxQ := (mem_filter.mp hx).1
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (nb P x).card by have := hPr x hxQ; omega)
    obtain ⟨hyQ, _, hep, hf⟩ := hends hy
    obtain ⟨z,i,hxz,hp,hi,hz3,hz8,hu⟩ :=
      witness_of_tight_edge hc hA hmax hmin h8 hbudget (hT x hxQ) (hT y hyQ) hep hf
    have hzF : z ∉ F := fun hh => by have := h7 z hh; omega
    have hzW : z ∉ W := fun hh => by
      have h := hT z (mem_filter.mp hh).1
      omega
    exact ⟨z,i,hxz,hp,hi,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hzF⟩,hzW⟩,hu⟩
  choose z i hneq hp hi hz hcol using hwit
  have hinj (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ W) (hzy : z x hx = z y hy) : x = y := by
    have hUx := (mem_filter.mp hx).2
    have hUy := (mem_filter.mp hy).2
    have hzE := hcol x hx
    have hzE' := hcol y hy
    rw [← hzy] at hzE'
    have hsame : U x = U y := by
      rcases hUx with h | h <;> rcases hUy with hh | hh
      · exact h.trans hh.symm
      · exfalso
        have hsub₁ : (univ : Finset I) \ U x ⊆ U (z x hx) :=
          fun _ h => hzE ▸ mem_insert_of_mem h
        have hsub₂ : (univ : Finset I) \ U y ⊆ U (z x hx) :=
          fun _ h => hzE' ▸ mem_insert_of_mem h
        rw [h] at hsub₁
        rw [hh, comp_comp] at hsub₂
        have hfull : U (z x hx) = univ := eq_univ_of_forall fun j => by
          by_cases hj : j ∈ U a
          · exact hsub₂ hj
          · exact hsub₁ (mem_sdiff.mpr ⟨mem_univ _,hj⟩)
        have hcard := card_insert_le (s := (univ : Finset I) \ U x) (a := i x hx)
        rw [← hzE, hfull, card_univ, Fintype.card_fin, h, comp_card _ hUa] at hcard
        omega
      · exfalso
        have hsub₁ : (univ : Finset I) \ U x ⊆ U (z x hx) :=
          fun _ h => hzE ▸ mem_insert_of_mem h
        have hsub₂ : (univ : Finset I) \ U y ⊆ U (z x hx) :=
          fun _ h => hzE' ▸ mem_insert_of_mem h
        rw [h, comp_comp] at hsub₁
        rw [hh] at hsub₂
        have hfull : U (z x hx) = univ := eq_univ_of_forall fun j => by
          by_cases hj : j ∈ U a
          · exact hsub₁ hj
          · exact hsub₂ (mem_sdiff.mpr ⟨mem_univ _,hj⟩)
        have hcard := card_insert_le (s := (univ : Finset I) \ U x) (a := i x hx)
        rw [← hzE, hfull, card_univ, Fintype.card_fin, h, comp_comp, hUa] at hcard
        omega
      · exact h.trans hh.symm
    have hie : i x hx = i y hy := by
      have hi' : i y hy ∈ U (z x hx) := hzE'.symm ▸ mem_insert_self _ _
      rw [hzE] at hi'
      exact ((mem_insert.mp hi').resolve_right
        (fun h => (mem_sdiff.mp h).2 (hsame.symm ▸ hi y hy))).symm
    exact used_pair_unique hA.1 (hneq x hx) (hp x hx) (hzy.symm ▸ hie.symm ▸ hp y hy)
  let Z (x : V) : V := if hx : x ∈ W then z x hx else x
  have hcard : W.card ≤ ((((univ : B) \ F) \ W)).card := by
    apply card_le_card_of_injOn Z
    · intro x hx
      change x ∈ W at hx
      simpa [Z, hx] using hz x hx
    · intro x hx y hy hh
      change x ∈ W at hx
      change y ∈ W at hy
      exact hinj x hx y hy (by simpa [Z, hx, hy] using hh)
  have hF' := card_sdiff_add_card_eq_card (subset_univ F)
  rw [card_univ, Fintype.card_fin, hF] at hF'
  have hsub : W ⊆ (univ : B) \ F :=
    fun x hx => mem_sdiff.mpr ⟨mem_univ _, hWout x hx⟩
  have hh := card_sdiff_add_card_eq_card hsub
  omega

private lemma L3_eq {L M : S} (hM : E19H1H2H4.Core L M) :
    Triples M = Triples L := by
  ext a
  simp only [Triples, E19H1H2H4.L3, mem_filter]
  exact ⟨fun ⟨ha, hsz⟩ => ⟨(E19H1H2H4.Core.subset hM) ha,hsz⟩,
    fun ⟨ha,hsz⟩ => ⟨(E19H1H2H4.Core.contains_large hM) a ha hsz,hsz⟩⟩

private lemma budget_five {L M : S} (h : E19H1H2H4.Setup L)
    (hM : E19H1H2H4.Core L M) {F : B} (hFL : F ∈ L) (hF : F.card = 5) (x : V) :
    pd M x + 2 * td M x + (if x ∈ F then 2 else 0) ≤ 11 := by
  let T := (Triples L).filter (fun e => x ∈ e)
  have ht : T = L.filter (fun e => 3 ≤ e.card ∧ x ∈ e) := by
    ext e; simp [T, Triples, E19H1H2H4.L3, and_assoc]
  have ht' : td M x = T.card := by unfold td deg; rw [L3_eq hM]
  have hL := E19H4Analytic.deg_L2_add_sum_L3_12 L (E19H1H2H4.Setup.size h) (E19H1H2H4.Setup.linear h) (E19H1H2H4.Setup.covers h) x
  rw [← ht] at hL
  have hsub : pd M x ≤ (L.filter fun e => e.card = 2 ∧ x ∈ e).card := by
    unfold pd deg Pairs
    apply card_le_card
    intro e he
    simp only [mem_filter] at he ⊢
    exact ⟨(E19H1H2H4.Core.subset hM) he.1.1, he.1.2, he.2⟩
  have hsum := sum_le_sum (s := T) (f := fun a => 2 + if a = F then 2 else 0)
    (g := fun a => a.card - 1) (fun a ha => by
      have hs := (mem_filter.mp (mem_filter.mp ha).1).2
      by_cases he : a = F
      · subst a; simp [hF]
      · simp [he]; omega)
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite_eq'] at hsum
  have hmem : F ∈ T ↔ x ∈ F := by simp [T, Triples, E19H1H2H4.L3, hFL, hF]
  have hsum' : 2 * T.card + (if x ∈ F then 2 else 0) ≤ ∑ a ∈ T, (a.card - 1) := by
    by_cases hx : x ∈ F
    · simpa only [if_pos hx, if_pos (hmem.mpr hx), mul_comm] using hsum
    · have hn : F ∉ T := fun hm => hx (hmem.mp hm)
      simpa only [if_neg hx, if_neg hn, mul_comm] using hsum
  rw [ht', Nat.add_assoc]
  exact (Nat.add_le_add hsub hsum').trans_eq hL

private lemma two_points_overlap {a b : B} {x y : V} (hne : x ≠ y)
    (hxa : x ∈ a) (hya : y ∈ a) (hxb : x ∈ b) (hyb : y ∈ b) :
    2 ≤ (a ∩ b).card := by
  have hsub : ({x,y} : B) ⊆ a ∩ b := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_inter.mpr ⟨hxa,hxb⟩
    · exact mem_inter.mpr ⟨hya,hyb⟩
  have h := card_le_card hsub
  rwa [card_pair hne] at h

private lemma outside_budget {L M : S} (h : E19H1H2H4.Setup L)
    (hM : E19H1H2H4.Core L M) {F : B} (hFL : F ∈ L) (hF : F.card = 5)
    (x : V) (hx : x ∉ F) :
    (nb (Pairs M) x \ F).card + td M x ≤ 6 := by
  let T := (Triples M).filter (fun a => x ∈ a)
  let W (a : B) := (a \ F).erase x
  let N := nb (Pairs M) x \ F
  have hnon (a : B) (ha : a ∈ T) : 1 ≤ (W a).card := by
    obtain ⟨ha3, hxa⟩ := mem_filter.mp ha
    obtain ⟨haM, hcard⟩ := mem_filter.mp ha3
    have haF : a ≠ F := fun he => hx (he ▸ hxa)
    have hb := (E19H1H2H4.Setup.linear h) a ((E19H1H2H4.Core.subset hM) haM) F hFL haF
    have h₁ := card_sdiff_add_card_inter a F
    have h₂ := card_erase_add_one (mem_sdiff.mpr ⟨hxa,hx⟩ : x ∈ a \ F)
    change (W a).card + 1 = _ at h₂
    omega
  have hdis : (T : Set B).PairwiseDisjoint W := by
    intro a ha b hb hab
    change Disjoint (W a) (W b)
    rw [disjoint_left]
    intro y hya hyb
    obtain ⟨haM, _⟩ := mem_filter.mp (mem_filter.mp ha).1
    obtain ⟨hbM, _⟩ := mem_filter.mp (mem_filter.mp hb).1
    obtain ⟨hyx, hyA⟩ := mem_erase.mp hya
    have hh := two_points_overlap hyx.symm (mem_filter.mp ha).2 (mem_sdiff.mp hyA).1
      (mem_filter.mp hb).2 (mem_sdiff.mp (mem_erase.mp hyb).2).1
    have hl := (E19H1H2H4.Setup.linear h) a ((E19H1H2H4.Core.subset hM) haM) b ((E19H1H2H4.Core.subset hM) hbM) hab
    omega
  have hdisN : Disjoint N (T.biUnion W) := by
    rw [disjoint_left]
    intro y hy hw
    obtain ⟨ha, haT, hya⟩ := mem_biUnion.mp hw
    obtain ⟨ha₁, hxa⟩ := mem_filter.mp haT
    obtain ⟨haM,h3⟩ := mem_filter.mp ha₁
    have hp := mem_nb.mp (mem_sdiff.mp hy).1
    obtain ⟨heM,h2⟩ := mem_filter.mp hp
    have hne : ({x,y} : B) ≠ ha := fun he => by rw [he] at h2; omega
    have hh := two_points_overlap (mem_pair_ne hp) (by simp : x ∈ ({x,y} : B))
      (by simp : y ∈ ({x,y} : B)) hxa (mem_sdiff.mp (mem_erase.mp hya).2).1
    have hl := (E19H1H2H4.Setup.linear h) _ ((E19H1H2H4.Core.subset hM) heM) _ ((E19H1H2H4.Core.subset hM) haM) hne
    omega
  have hsub : N ∪ T.biUnion W ⊆ ((univ : B) \ F).erase x := by
    intro z hz
    refine mem_erase.mpr ⟨?_, ?_⟩
    · rcases mem_union.mp hz with hz | hz
      · have hz' := (mem_sdiff.mp hz).1
        exact fun he => not_self_nb (M := M) x (he ▸ hz')
      · obtain ⟨a, _, ha⟩ := mem_biUnion.mp hz
        exact (mem_erase.mp ha).1
    · refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      rcases mem_union.mp hz with hz | hz
      · exact (mem_sdiff.mp hz).2
      · obtain ⟨a, _, ha⟩ := mem_biUnion.mp hz
        exact (mem_sdiff.mp (mem_erase.mp ha).2).2
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdisN, card_biUnion hdis] at hle
  have hT := sum_le_sum (s := T) (f := fun _ => (1 : ℕ)) hnon
  rw [sum_const, smul_eq_mul, mul_one] at hT
  change T.card ≤ ∑ a ∈ T, (W a).card at hT
  change N.card + (∑ a ∈ T, (W a).card) ≤ _ at hle
  have hF' := card_sdiff_add_card_eq_card (subset_univ F)
  rw [card_univ, Fintype.card_fin, hF] at hF'
  have hX := card_erase_add_one (mem_sdiff.mpr ⟨mem_univ _,hx⟩ : x ∈ (univ : B) \ F)
  change N.card + T.card ≤ 6
  omega

private lemma deg_all {L M : S} (h : E19H1H2H4.Setup L) (hM : E19H1H2H4.Core L M) (x : V) :
    deg M x = pd M x + td M x := by
  have he : M \ Pairs M = Triples M := by
    ext e
    simp only [Pairs, Triples, E19H1H2H4.L3, mem_sdiff, mem_filter]
    by_cases hm : e ∈ M
    · have := (E19H1H2H4.Setup.size h) e ((E19H1H2H4.Core.subset hM) hm)
      simp [hm]
      omega
    · simp [hm]
  have h' := split_deg (filter_subset (fun e : B => e.card = 2) M) x
  change deg (M \ Pairs M) x + pd M x = _ at h'
  rw [he] at h'
  change td M x + pd M x = deg M x at h'
  omega

private lemma peeled_pair {L M : S} (h : E19H1H2H4.Setup L)
    (hM : E19H1H2H4.Core L M) {x y : V} (he : ({x,y} : B) ∈ Pairs M) :
    14 ≤ pd M x + td M x + (pd M y + td M y) := by
  let F : B := {x,y}
  have hFM : F ∈ M := (mem_filter.mp he).1
  let X := (M.erase F).filter (fun b => x ∈ b)
  let Y := (M.erase F).filter (fun b => y ∈ b)
  have hcount : ((M.erase F).filter (fun b => (F ∩ b).Nonempty)) ⊆ X ∪ Y := by
    intro b hb
    obtain ⟨hbM,hmeet⟩ := mem_filter.mp hb
    obtain ⟨z,hz⟩ := hmeet
    obtain ⟨hzF,hzb⟩ := mem_inter.mp hz
    change z ∈ ({x,y} : B) at hzF
    simp only [mem_insert, mem_singleton] at hzF
    rcases hzF with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hbM,hzb⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hbM,hzb⟩)
  have hX := erase_deg hFM x
  have hY := erase_deg hFM y
  have hU := card_union_le X Y
  let D := (M.erase F).filter (fun b => (F ∩ b).Nonempty)
  have hp : 12 ≤ D.card := (E19H1H2H4.Core.peeled hM) F hFM
  have hle : D.card ≤ (X ∪ Y).card := card_le_card hcount
  change X.card + (if x ∈ F then 1 else 0) = deg M x at hX
  change Y.card + (if y ∈ F then 1 else 0) = deg M y at hY
  rw [if_pos (by simp [F]), deg_all h hM] at hX
  rw [if_pos (by simp [F]), deg_all h hM] at hY
  omega

private lemma fine_color {M : S} (hsize : ∀ a ∈ M, 2 ≤ a.card)
    {c : Paint M 8} (hc : Proper c) {A : Assign} (hA : Ready c A)
    (hforest : ∀ B ⊆ tight (M := M) A, B.Nonempty →
      ∃ x ∈ B, ((Pairs M \ A.image Prod.fst).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    E19H1H2H4.Colorable M 12 := by
  let N (i : I) : S := (A.filter fun p => p.2 = i).image Prod.fst
  have hN (i : I) (e : B) : e ∈ N i ↔ (e,i) ∈ A := by
    constructor
    · intro h
      obtain ⟨⟨f,j⟩, hF, hf⟩ := mem_image.mp
        (show e ∈ (A.filter fun p => p.2 = i).image Prod.fst from h)
      obtain ⟨hp, hj⟩ := mem_filter.mp hF
      change f = e at hf
      change j = i at hj
      subst f
      subst j
      exact hp
    · intro h
      exact mem_image.mpr ⟨(e,i), mem_filter.mpr ⟨h,rfl⟩, rfl⟩
  have heq : univ.biUnion N = A.image Prod.fst := by
    ext e
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
      exact mem_image_of_mem _ ((hN i e).mp hi)
    · intro h
      obtain ⟨⟨e,i⟩, hp, rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨i,mem_univ _,(hN i e).mpr hp⟩
  have hm (x : V) :
      ((M.filter fun e => e.card = 2 ∧ x ∈ e) \ univ.biUnion N).card =
        rem (M := M) A x := by
    rw [heq, rem_eq hA.1]
    unfold deg
    congr 1
    ext e
    simp only [Pairs, mem_sdiff, mem_filter]
    tauto
  apply E19H1H2Analytic.color_of_match_absorb_fournier_12 M hsize 8 (by decide) c N hc
  · intro i e₁ h₁ e₂ h₂ hne
    exact (hA.1.2 _ ((hN i e₁).mp h₁) _ ((hN i e₂).mp h₂)
      (fun he => hne (congrArg Prod.fst he))).2 rfl
  · intro T e he
    exact (hA.1.1 _ ((hN (c T) e).mp he)).2 T rfl
  · intro x
    rw [hm]
    have := hA.2 x
    omega
  · intro B hB hBne
    rw [heq]
    apply hforest B (fun x hx => ?_) hBne
    have h' := (mem_filter.mp (hB hx)).2
    rw [hm] at h'
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩

end E19SixPairs

open scoped Classical in
open Finset E19SixPairs in
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro L M h hM h6 _ hc
  obtain ⟨c, hc⟩ : E19H1H2H4.Colorable (Triples M) 8 := (L3_eq hM).symm ▸ hc
  have h6' (x : V) : pd M x ≤ 6 := by
    simpa [pd, deg, Pairs, E19H1H2H4.PairDegree, filter_filter] using h6 x
  obtain ⟨F, hFm⟩ := card_pos.mp (show 0 < (L.filter fun e => e.card = 5).card from (E19H1H2H4.Setup.five_lower h))
  obtain ⟨hFL,hF⟩ := mem_filter.mp hFm
  have hb (x : V) := budget_five h hM hFL hF x
  have h8 (x : V) : td M x + pd M x ≤ 8 := by
    have := hb x
    have := h6' x
    omega
  have h7 (x : V) (hx : x ∈ F) : td M x + pd M x ≤ 7 := by
    have hh := hb x
    have := h6' x
    simp [hx] at hh
    omega
  have hl (x y : V) (he : y ∈ nb (Pairs M) x) (hy : td M y = 5) :
      x ∉ F ∧ 2 ≤ td M x := by
    have hpy := hb y
    have hpx := h6' x
    have hh := peeled_pair h hM (mem_nb.mp he)
    refine ⟨fun hx => ?_, by omega⟩
    have := h7 x hx
    omega
  obtain ⟨A, hA, hR, hmin⟩ := capacity_cover (Pairs M) (td M) F hF
    (fun _ => pair2) h6' hb (outside_budget h hM hFL hF) hl
  have ht (e : B) (he : e ∈ A) : ∃ x ∈ e, td M x + deg A x ≤ 4 := by
    obtain ⟨x,hx,hval⟩ := hmin e he
    have h' : deg (Pairs M \ A) x + deg A x = pd M x := split_deg hA.1 x
    have h'' := h8 x
    exact ⟨x,hx,by omega⟩
  obtain ⟨D, hD, hDE⟩ := paint_edges hc hA.1 hA.2 ht
  have hrD : Ready c D := ⟨hD, fun x => by rw [rem_eq hD, hDE]; exact hR x⟩
  obtain ⟨E, hE, hmax, hmin⟩ := best_paint ⟨D,hrD⟩
  exact fine_color (fun a ha => (E19H1H2H4.Setup.size h) a ((E19H1H2H4.Core.subset hM) ha)) hc hE
    (tight_forest F hF h8 h7 (fun x => by have := hb x; omega) hc hE hmax hmin)

