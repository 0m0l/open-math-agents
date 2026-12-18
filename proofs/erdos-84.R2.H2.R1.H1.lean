import OMAReductions.R_erdos_84_R2_H2_R1

open Filter Finset SimpleGraph OMA.S_erdos_84
open scoped Classical
noncomputable section
namespace CycleBound

variable {n m t : ℕ}

def grid (A B : Finset ℕ) := (A ×ˢ B).image fun p => p.1 - p.2

def Rich (n t : ℕ) (S : Finset ℕ) :=
  ∃ A B : Finset ℕ, A ⊆ range (2*n+3) ∧ B ⊆ range (2*n+3) ∧
    A.card ≤ t ∧ B.card ≤ t ∧ t*t ≤ (grid A B).card ∧ grid A B ⊆ S

def r (t : ℕ) := t + t*t*t

lemma rectangle {X S : Finset ℕ} (big : r t < X.card)
    (f : ℕ → ℕ) (hf : ∀ x ∈ X, f x < 2*n+3)
    (hx : ∀ x ∈ X, x < 2*n+3)
    (hi : Set.InjOn f X)
    (ok : ∀ x ∈ X, ∀ y ∈ X, y < x → y ≤ f x ∧ f x - y ∈ S) :
    Rich n t S := by
  obtain ⟨B,hB,cB,lo⟩ : ∃ B ⊆ X, B.card = t ∧ ∀ y ∈ B, ∀ x ∈ X \ B, y < x := by
    have aux : ∀ i ≤ X.card, ∃ B ⊆ X, B.card = i ∧ ∀ y ∈ B, ∀ x ∈ X \ B, y < x := by
      intro i
      induction i with
      | zero => exact fun _ => ⟨∅, by simp⟩
      | succ i ih =>
        intro h
        obtain ⟨B,hB,cB,lo⟩ := ih (by omega)
        have ne : (X \ B).Nonempty := card_pos.mp (by rw [card_sdiff_of_subset hB]; omega)
        obtain ⟨a,ha,ha'⟩ := exists_min_image _ id ne
        obtain ⟨ax,ab⟩ := mem_sdiff.mp ha
        refine ⟨insert a B, insert_subset ax hB, by simp [ab,cB], ?_⟩
        intro y hy x hmem
        have h := mem_sdiff.mp hmem
        simp only [mem_insert,not_or] at h
        have h' : x ∈ X \ B := mem_sdiff.mpr ⟨h.1,h.2.2⟩
        rcases mem_insert.mp hy with rfl|hy
        · exact lt_of_le_of_ne (ha' x h') (Ne.symm h.2.1)
        exact lo y hy x h'
    exact aux t (by unfold r at big; omega)
  let D := (X \ B).image f
  have cd : t*t*t < D.card := by
    rw [show D = _ from rfl, card_image_of_injOn (hi.mono (show ↑(X \ B) ⊆ (X : Set ℕ) from
      fun _ h => (mem_sdiff.mp h).1)),card_sdiff_of_subset hB]
    unfold r at big
    omega
  have good : ∀ a ∈ D, ∀ b ∈ B, b ≤ a ∧ a-b ∈ S := by
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact ok x (mem_sdiff.mp hx).1 b (hB hb) (lo b hb x hx)
  have aux : ∀ i ≤ t, ∃ A ⊆ D, A.card ≤ i ∧ (grid A B).card = i*t := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨∅, by simp [grid]⟩
    | succ i ih =>
      intro h
      obtain ⟨A,hA,cA,e⟩ := ih (by omega)
      let U := grid A B
      let F := (U ×ˢ B).image fun p => p.1 + p.2
      have cf : F.card < D.card := by
        apply lt_of_le_of_lt card_image_le
        rw [card_product,cB,show U.card = _ from e]
        exact lt_of_le_of_lt (by gcongr; omega) cd
      obtain ⟨a,ha,na⟩ := Set.not_subset.mp (show ¬ (D : Set ℕ) ⊆ F from
        fun h => (not_le_of_gt cf) (card_le_card h))
      let V := B.image (a - ·)
      have cv : V.card = t := by
        rw [← cB]
        apply card_image_of_injOn
        intro x hx y hy eq
        have := (good a ha x hx).1
        have := (good a ha y hy).1
        dsimp at eq
        omega
      have dis : Disjoint U V := by
        refine disjoint_left.mpr ?_
        intro z hz hv
        obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
        exact na (mem_image.mpr ⟨(a-b,b),mem_product.mpr ⟨hz,hb⟩,
          Nat.sub_add_cancel (good a ha b hb).1⟩)
      refine ⟨insert a A, insert_subset ha hA, (card_insert_le ..).trans (by omega), ?_⟩
      have eq : grid (insert a A) B = U ∪ V := by
        ext z
        simp [U,V,grid, or_and_right, exists_or, or_comm]
      rw [eq,card_union_of_disjoint dis,cv,show U.card = _ from e,Nat.succ_mul]
  obtain ⟨A,hA,cA,e⟩ := aux t le_rfl
  refine ⟨A,B,?_,fun b hb => mem_range.mpr (hx b (hB hb)),cA,cB.le,e.ge,?_⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hA ha)
    exact mem_range.mpr (hf _ (mem_sdiff.mp hx).1)
  intro z hz
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hz
  exact (good a (hA (mem_product.mp hp).1) b (mem_product.mp hp).2).2

def Comp {α : Type} (R : α → α → Prop) (s : Finset α) :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → R x y ∨ R y x

lemma dichotomy {α : Type} (R : α → α → Prop) (tr : ∀ a b c, R a b → R b c → R a c)
    (irr : ∀ a, ¬ R a a) (s : Finset α) (a b : ℕ) (large : a*b < s.card) :
    (∃ u ⊆ s, a < u.card ∧ Comp R u) ∨
    (∃ u ⊆ s, b < u.card ∧ ∀ x ∈ u, ∀ y ∈ u, ¬ R x y) := by
  let P (x : α) (u : Finset α) := Comp R u ∧ ∀ y ∈ u, R y x
  have aux (x : α) : ∃ u ⊆ s, P x u ∧ ∀ v ⊆ s, P x v → v.card ≤ u.card := by
    let T := s.powerset.filter (P x)
    have h : ∅ ∈ T := mem_filter.mpr ⟨by simp,by simp [P,Comp]⟩
    obtain ⟨u,hu,hm⟩ := exists_max_image T card ⟨_,h⟩
    exact ⟨u,mem_powerset.mp (mem_filter.mp hu).1,(mem_filter.mp hu).2,
      fun v hv hp => hm v (mem_filter.mpr ⟨mem_powerset.mpr hv,hp⟩)⟩
  choose u sub prop mx using aux
  have extc (x : α) : Comp R (insert x (u x)) := by
    intro y hy z hz ne
    rcases mem_insert.mp hy with rfl|hy <;> rcases mem_insert.mp hz with rfl|hz
    · contradiction
    · exact .inr ((prop _).2 _ hz)
    · exact .inl ((prop _).2 _ hy)
    exact (prop _).1 y hy z hz ne
  have c (x : α) : (insert x (u x)).card = (u x).card + 1 :=
    card_insert_of_notMem fun h => irr x ((prop x).2 x h)
  by_cases h : ∃ x ∈ s, a ≤ (u x).card
  · obtain ⟨x,hx,he⟩ := h
    exact .inl ⟨_,insert_subset hx (sub x), by rw [c]; omega,extc x⟩
  push Not at h
  obtain ⟨i,_,hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := s) (t := range a) (f := fun x => (u x).card)
    (fun x hx => mem_range.mpr (h x hx)) (n := b) (by simpa using large)
  refine .inr ⟨_,filter_subset _ _,hi,?_⟩
  intro x hx y hy hr
  obtain ⟨xs,xe⟩ := mem_filter.mp hx
  obtain ⟨_,ye⟩ := mem_filter.mp hy
  have hle := mx y _ (insert_subset xs (sub x)) ⟨extc x,by
    intro z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact hr
    exact tr _ _ _ ((prop x).2 z hz) hr⟩
  rw [c] at hle
  omega

variable {G : SimpleGraph (Fin n)} {v : ℕ → Fin n}

structure Base (G : SimpleGraph (Fin n)) (v : ℕ → Fin n) (m : ℕ) : Prop where
  mn : m ≤ n
  three : 3 ≤ m
  inj : ∀ i j, i < n → j < n → v i = v j → i = j
  step : ∀ i, i+1 < m → G.Adj (v i) (v (i+1))
  close : G.Adj (v (m-1)) (v 0)

def Seg (G : SimpleGraph (Fin n)) (v : ℕ → Fin n) (a b l : ℕ) :=
  ∃ p : G.Walk (v a) (v b), p.IsPath ∧ p.length = l ∧
    ∀ x ∈ p.support, ∃ i, a ≤ i ∧ i ≤ b ∧ v i = x

lemma glue {a b c d : Fin n} {p : G.Walk a b} {q : G.Walk c d}
    (hp : p.IsPath) (hq : q.IsPath) (e : G.Adj b c)
    (dis : ∀ x ∈ p.support, x ∉ q.support) : (p.append (.cons e q)).IsPath := by
  rw [Walk.isPath_def,Walk.support_append,Walk.support_cons,List.tail_cons,List.nodup_append]
  exact ⟨(Walk.isPath_def _).mp hp,(Walk.isPath_def _).mp hq,fun x hx y hy eq =>
    dis x hx (eq.symm ▸ hy)⟩

lemma finish {a b : Fin n} {p : G.Walk a b} (hp : p.IsPath) (e : G.Adj b a)
    {l : ℕ} (eq : p.length + 1 = l) (hl : 3 ≤ l) (hn : l ≤ n) : l ∈ cycleSet G := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hn⟩,b,.cons e p,?_,by simpa using eq⟩
  rw [Walk.isCycle_iff_isPath_tail_and_le_length,Walk.tail_cons]
  exact ⟨(Walk.isPath_copy _ _ _).mpr hp,by simp; omega⟩

lemma singleSeg (G : SimpleGraph (Fin n)) (v : ℕ → Fin n) (i : ℕ) : Seg G v i i 0 := by
  refine ⟨.nil,by simp, rfl,?_⟩
  simp only [Walk.support_nil,List.mem_singleton]
  exact fun x h => ⟨i,le_rfl,le_rfl,h.symm⟩

lemma joinSeg (H : Base G v m) {a b c d i j : ℕ} (p : Seg G v a b i)
    (q : Seg G v c d j) (bc : b < c) (dn : d < n) (e : G.Adj (v b) (v c)) :
    Seg G v a d (i+(j+1)) := by
  obtain ⟨p,hp,rfl,sp⟩ := p
  obtain ⟨q,hq,rfl,sq⟩ := q
  refine ⟨p.append (.cons e q),glue hp hq e ?_,by simp,?_⟩
  · intro x hx hx'
    obtain ⟨i,_,hi,rfl⟩ := sp x hx
    obtain ⟨j,hj,hj',eq⟩ := sq _ hx'
    have := H.inj j i (by omega) (by omega) eq
    omega
  · simp only [Walk.support_append,Walk.support_cons,List.tail_cons,List.mem_append]
    intro x hx
    rcases hx with hx|hx
    · obtain ⟨i,h1,h2,e⟩ := sp x hx
      obtain ⟨j,h3,h4,_⟩ := sq _ q.start_mem_support
      exact ⟨i,h1,by omega,e⟩
    obtain ⟨i,h1,h2,e⟩ := sq x hx
    have := sp _ p.start_mem_support
    obtain ⟨j,h3,h4,_⟩ := this
    exact ⟨i,by omega,h2,e⟩

lemma lineSeg (H : Base G v m) {a b : ℕ} (ab : a ≤ b) (bn : b < n)
    (bm : b < m ∨ a = b) : Seg G v a b (b-a) := by
  induction b, ab using Nat.le_induction with
  | base => simpa using singleSeg G v a
  | succ b ab ih =>
    have bm' : b+1 < m := by omega
    convert joinSeg H (ih (by omega) (.inl (by omega))) (singleSeg G v (b+1))
      (by omega) bn (H.step b bm') using 1
    omega

abbrev E := ℕ × ℕ

def Chord (G : SimpleGraph (Fin n)) (v : ℕ → Fin n) (m : ℕ) (e : E) :=
  e.1 < m ∧ e.1+2 ≤ e.2 ∧ e.2 < n ∧ G.Adj (v e.1) (v e.2)

lemma overlap (H : Base G v m) {e f : E} (he : Chord G v m e) (hf : Chord G v m f)
    (ne : e ≠ f) (le : e.1 ≤ f.1) (lt : f.1 < e.2)
    (hr : (e.2 < m ∧ f.2 < m) ∨ e.2 = f.2) :
    f.1-e.1 + (max e.2 f.2 - min e.2 f.2) + 2 ∈ cycleSet G := by
  obtain ⟨ea,eb,ec,ed⟩ := he
  obtain ⟨fa,fb,fc,fd⟩ := hf
  have diff : ¬ (e.1 = f.1 ∧ e.2 = f.2) := fun h => ne (Prod.ext h.1 h.2)
  obtain ⟨p,hp,lp,sp⟩ := lineSeg H le (by omega) (.inl fa)
  obtain ⟨q,hq,lq,sq⟩ : ∃ q : G.Walk (v f.2) (v e.2), q.IsPath ∧
      q.length = max e.2 f.2 - min e.2 f.2 ∧
      ∀ x ∈ q.support, ∃ i, min e.2 f.2 ≤ i ∧ i ≤ max e.2 f.2 ∧ v i = x := by
    rcases le_total f.2 e.2 with h|h
    · rw [max_eq_left h,min_eq_right h]
      exact lineSeg H h ec (by omega)
    rw [max_eq_right h,min_eq_left h]
    obtain ⟨q,hq,lq,sq⟩ := lineSeg H h fc (by omega)
    exact ⟨q.reverse,hq.reverse,by simp [lq],by simpa using sq⟩
  refine finish (glue hp hq fd ?_) ed.symm (by simp; omega) (by omega) (by omega)
  intro x hx hx'
  obtain ⟨i,_,hi,rfl⟩ := sp x hx
  obtain ⟨j,hj,hj',eq⟩ := sq _ hx'
  have := H.inj j i (by omega) (by omega) eq
  omega

def sep (e f : E) := e.2 ≤ f.1 ∧ e.1 < f.1
def save (e : E) := e.2-e.1-1

lemma cut (H : Base G v m) (s : Finset E) (cmp : Comp sep s)
    (a : ℕ) (am : a < m) (hs : ∀ e ∈ s, Chord G v m e ∧ a ≤ e.1 ∧ e.2 < m) :
    ∃ l, Seg G v a (m-1) l ∧ s.card ≤ l ∧ l + (∑ e ∈ s, save e) + a + 1 = m := by
  have mn := H.mn
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      exact ⟨_,lineSeg H (show a ≤ m-1 by omega) (by omega) (.inl (by omega)),
        by simp,by simp; omega⟩
    obtain ⟨e,he,lo⟩ := exists_min_image _ Prod.fst h
    obtain ⟨⟨_,gap,_,adj⟩,ae,em⟩ := hs e he
    have sub := erase_subset e s
    obtain ⟨l,p,cl,eq⟩ := ih (s.erase e) (erase_ssubset he)
      (fun x hx y hy => cmp x (sub hx) y (sub hy)) e.2 em (by
        intro f hf
        have hf' := sub hf
        have := lo f hf'
        have h := cmp f hf' e he (mem_erase.mp hf).1
        unfold sep at h
        exact ⟨(hs f hf').1,by omega,(hs f hf').2.2⟩)
    refine ⟨_,joinSeg H (lineSeg H ae (by omega) (.inl (by omega))) p (by omega)
      (by omega) adj,?_,?_⟩
    · rw [card_erase_of_mem he] at cl
      omega
    rw [← add_sum_erase _ save he]
    unfold save at *
    omega

lemma shortcut (H : Base G v m) (s : Finset E) (cmp : Comp sep s)
    (hs : ∀ e ∈ s, Chord G v m e ∧ e.2 < m) (c : 2 ≤ s.card) :
    (∑ e ∈ s, save e) ≤ m ∧ m - (∑ e ∈ s, save e) ∈ cycleSet G := by
  obtain ⟨l,⟨p,hp,lp,_⟩,cl,eq⟩ := cut H s cmp 0 (by have := H.three; omega)
    (fun e he => ⟨(hs e he).1,Nat.zero_le _,(hs e he).2⟩)
  have := H.mn
  exact ⟨by omega,finish hp H.close (by omega) (by omega) (by omega)⟩

def q (t : ℕ) := t*t+1

lemma progression (mn : m ≤ n) {d : ℕ} (hd : 0 < d) {S : Finset ℕ}
    (h : ∀ i, 2 ≤ i → i ≤ q t → i*d ≤ m ∧ m-i*d ∈ S) (ht : 1 ≤ t) :
    Rich n t S := by
  let f := fun i => m - (i*t+1)*d
  let g := fun j => (j+1)*d
  have bound (i j : ℕ) (hi : i < t) (hj : j < t) :
      (i*t+j+2)*d ≤ m ∧ m-(i*t+j+2)*d ∈ S := by
    have := Nat.mul_le_mul_right t (show i+1 ≤ t by omega)
    rw [Nat.succ_mul] at this
    exact h _ (by omega) (by unfold q; omega)
  have eq (i j : ℕ) : (i*t+j+2)*d = (i*t+1)*d + g j := by unfold g; ring
  refine ⟨(range t).image f,(range t).image g,?_,?_,card_image_le.trans (card_range _).le,
    card_image_le.trans (card_range _).le,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    apply mem_range.mpr
    unfold f
    omega
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have := (bound 0 j ht (mem_range.mp hj)).1
    rw [eq] at this
    exact mem_range.mpr (by omega)
  · let F : E → ℕ := fun p => f p.1 - g p.2
    have key (i j : ℕ) : F (i,j) = m-(i*t+j+2)*d := by
      change m - (i*t+1)*d - g j = _
      rw [eq,Nat.sub_sub]
    have c : ((range t) ×ˢ (range t)).card = t*t := by simp
    rw [← c]
    apply card_le_card_of_injOn F
    · intro p hp
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      exact mem_image.mpr ⟨(f p.1,g p.2),mem_product.mpr
        ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hj⟩,rfl⟩
    rintro ⟨i,j⟩ hp ⟨a,b⟩ hp' e
    simp only [mem_coe,mem_product,mem_range] at hp hp'
    change F (i,j) = F (a,b) at e
    rw [key,key] at e
    have := (bound i j hp.1 hp.2).1
    have := (bound a b hp'.1 hp'.2).1
    have h' : i*t+j+2 = a*t+b+2 := Nat.eq_of_mul_eq_mul_right hd (by omega)
    have hle (x y : ℕ) (hxy : x < y) : x*t+t ≤ y*t := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right t hxy
    rcases lt_trichotomy i a with hia|rfl|hai
    · have := hle _ _ hia
      omega
    · congr 1
      omega
    have := hle _ _ hai
    omega
  intro z hz
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  change a ∈ _ at ha
  change b ∈ _ at hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  have := (bound i j (mem_range.mp hi) (mem_range.mp hj)).2
  rw [eq,← Nat.sub_sub] at this
  exact this

lemma separated (H : Base G v m) {s : Finset E} (cmp : Comp sep s)
    (hs : ∀ e ∈ s, Chord G v m e ∧ e.2 < m) (large : r t * q t < s.card)
    (ht : 1 ≤ t) : Rich n t (cycleSet G) := by
  have mn := H.mn
  by_cases c : r t < (s.image save).card
  · apply rectangle c (m - ·)
    · intro x _
      omega
    · intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      have := (hs e he).2
      unfold save
      omega
    · have le : ∀ x ∈ s.image save, x ≤ m := by
        intro x hx
        obtain ⟨e,he,rfl⟩ := mem_image.mp hx
        have := (hs e he).2
        unfold save
        omega
      intro x hx y hy eq
      have := le x hx
      have := le y hy
      dsimp at eq
      omega
    intro x hx y hy lt
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    have ne : e ≠ f := by rintro rfl; omega
    have sub : ({e,f} : Finset E) ⊆ s := insert_subset he (singleton_subset_iff.mpr hf)
    have z := shortcut H {e,f} (fun x hx y hy => cmp x (sub hx) y (sub hy))
      (fun x hx => hs x (sub hx)) (by simp [ne])
    simp [ne] at z
    exact ⟨by omega,by rw [Nat.sub_sub]; exact z.2⟩
  obtain ⟨d,hd,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := s) (t := s.image save) (f := save) (fun _ he => mem_image_of_mem _ he)
    (n := q t) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (le_of_not_gt c)) large)
  obtain ⟨e,he,rfl⟩ := mem_image.mp hd
  refine progression mn (d := save e) ?_ ?_ ht
  · have := (hs e he).1.2.1
    unfold save
    omega
  intro i hi hi'
  obtain ⟨u,hu,cu⟩ := le_card_iff_exists_subset_card.mp (hi'.trans hc.le)
  have sub := hu.trans (filter_subset _ _)
  have z := shortcut H u (fun x hx y hy => cmp x (sub hx) y (sub hy))
    (fun x hx => hs x (sub hx)) (by omega)
  have eq : ∑ x ∈ u, save x = i * save e := by
    rw [sum_congr (s₂ := u) (g := fun _ => save e) rfl
      (fun x hx => (mem_filter.mp (hu hx)).2),sum_const,smul_eq_mul,cu]
  rwa [eq] at z

def nest (e f : E) := e.1 ≤ f.1 ∧ f.2 ≤ e.2 ∧ e ≠ f

lemma crowded (H : Base G v m) {s : Finset E} (hs : ∀ e ∈ s, Chord G v m e)
    (meet : ∀ e ∈ s, ∀ f ∈ s, f.1 < e.2)
    (right : ∀ e ∈ s, ∀ f ∈ s, (e.2 < m ∧ f.2 < m) ∨ e.2 = f.2)
    (large : r t * r t < s.card) : Rich n t (cycleSet G) := by
  have aux (u : Finset E) (sub : u ⊆ s) (big : r t < u.card) (d : E → ℕ)
      (bd : ∀ e ∈ u, d e ≤ 2*n)
      (dif : ∀ e ∈ u, ∀ f ∈ u, e ≠ f → d f ≤ d e →
        d f < d e ∧ d e + 2 - d f ∈ cycleSet G) : Rich n t (cycleSet G) := by
    have inj : Set.InjOn d u := by
      intro e he f hf eq
      by_contra ne
      exact (dif e he f hf ne eq.ge).1.ne eq.symm
    apply rectangle (X := u.image d) (by rwa [card_image_of_injOn inj]) (· + 2)
    · intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      have := bd e he
      omega
    · intro x hx
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      have := bd e he
      omega
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
    intro x hx y hy lt
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hy
    exact ⟨by omega,(dif e he f hf (by rintro rfl; omega) lt.le).2⟩
  have tr : ∀ a b c, nest a b → nest b c → nest a c := by
    rintro a b c ⟨ab,ba,ne⟩ ⟨bc,cb,_⟩
    refine ⟨ab.trans bc,cb.trans ba,?_⟩
    rintro rfl
    exact ne (Prod.ext (by omega) (by omega))
  have mn := H.mn
  rcases dichotomy nest tr (fun a h => h.2.2 rfl) s _ _ large with
    ⟨u,sub,big,cmp⟩|⟨u,sub,big,anti⟩
  · refine aux u sub big (fun e => e.2-e.1) ?_ ?_
    · intro e he
      have := (hs e (sub he)).2.2.1
      omega
    intro e he f hf ne le
    have a := sub he
    have b := sub hf
    have n : ¬ (e.1 = f.1 ∧ e.2 = f.2) := fun h => ne (Prod.ext h.1 h.2)
    have := meet e a f b
    have := meet f b e a
    have := (hs f b).2.1
    have := (hs e a).2.1
    have c := cmp e he f hf ne
    unfold nest at c
    have h := overlap H (hs e a) (hs f b) ne (by omega) (meet e a f b) (right e a f b)
    exact ⟨by omega,by convert h using 1; omega⟩
  refine aux u sub big (fun e => e.1+e.2) ?_ ?_
  · intro e he
    obtain ⟨h,_,k,_⟩ := hs e (sub he)
    omega
  intro e he f hf ne le
  have a := sub he
  have b := sub hf
  have c := anti e he f hf
  have c' := anti f hf e he
  have h1 : ¬ (e.1 ≤ f.1 ∧ f.2 ≤ e.2) := fun h => c ⟨h.1,h.2,ne⟩
  have h2 : ¬ (f.1 ≤ e.1 ∧ e.2 ≤ f.2) := fun h => c' ⟨h.1,h.2,ne.symm⟩
  have h := overlap H (hs f b) (hs e a) ne.symm (by omega) (meet f b e a) (right f b e a)
  exact ⟨by omega,by convert h using 1; omega⟩

def limit (t : ℕ) := r t * q t * (r t * r t)

lemma inside (H : Base G v m) {s : Finset E} (hs : ∀ e ∈ s, Chord G v m e ∧ e.2 < m)
    (large : limit t < s.card) (ht : 1 ≤ t) : Rich n t (cycleSet G) := by
  rcases dichotomy sep (by unfold sep; intros; omega) (by unfold sep; intros; omega)
      s (r t * q t) (r t * r t) large with ⟨u,sub,big,c⟩|⟨u,sub,big,c⟩
  · exact separated H c (fun e he => hs e (sub he)) big ht
  refine crowded H (fun e he => (hs e (sub he)).1) ?_
    (fun e he f hf => .inl ⟨(hs e (sub he)).2,(hs f (sub hf)).2⟩) big
  intro e he f hf
  have h := c e he f hf
  have := (hs e (sub he)).1.2.1
  unfold sep at h
  omega

def budget (t : ℕ) := limit t + t*(r t*r t + (t+1))

def extra (G : SimpleGraph (Fin n)) (v : ℕ → Fin n) (m : ℕ) :=
  (range n ×ˢ range n).filter fun e =>
    e.1 < e.2 ∧ (e.2 < m → e.1+2 ≤ e.2) ∧ G.Adj (v e.1) (v e.2)

lemma few (H : Base G v m) (near : n ≤ m+t) (ht : 1 ≤ t)
    (poor : ¬ Rich n t (cycleSet G)) : (extra G v m).card ≤ budget t := by
  let s := extra G v m
  have data (e : E) (he : e ∈ s) :
      e.2 < n ∧ e.1 < e.2 ∧ (e.2 < m → e.1+2 ≤ e.2) ∧ G.Adj (v e.1) (v e.2) :=
    ⟨mem_range.mp (mem_product.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩
  let A := s.filter (fun e => e.2 < m)
  let B := s.filter (fun e => ¬ e.2 < m)
  have ca : A.card ≤ limit t := by
    by_contra! h
    apply poor
    refine inside H ?_ h ht
    intro e he
    obtain ⟨hs,hm⟩ := mem_filter.mp he
    obtain ⟨hn,lt,g,adj⟩ := data e hs
    exact ⟨⟨by omega,g hm,hn,adj⟩,hm⟩
  have cb : B.card ≤ t*(r t*r t + (t+1)) := by
    by_contra! h
    obtain ⟨j,hj,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := B) (t := Ico m n) (f := Prod.snd) (by
        intro e he
        obtain ⟨hs,hm⟩ := mem_filter.mp he
        exact mem_Ico.mpr ⟨le_of_not_gt hm,(data e hs).1⟩)
      (n := r t*r t + (t+1)) (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by rw [Nat.card_Ico]; omega)) h)
    let T := B.filter (fun e => e.2 = j)
    have info (e : E) (he : e ∈ T) : e.2 = j ∧ e ∈ s :=
      ⟨(mem_filter.mp he).2,(mem_filter.mp (mem_filter.mp he).1).1⟩
    have small : (T.filter fun e => ¬ e.1+1 < m).card ≤ t+1 := by
      apply le_trans (b := (Ico (m-1) n).card) _ (by rw [Nat.card_Ico]; omega)
      apply card_le_card_of_injOn Prod.fst
      · intro e he
        obtain ⟨hs,hm⟩ := mem_filter.mp he
        obtain ⟨hn,lt,_⟩ := data e (info e hs).2
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      intro e he f hf eq
      exact Prod.ext eq ((info e (mem_filter.mp he).1).1.trans (info f (mem_filter.mp hf).1).1.symm)
    have big : r t*r t < (T.filter fun e => e.1+1 < m).card := by
      have := card_filter_add_card_filter_not (s := T) (fun e => e.1+1 < m)
      change r t*r t + (t+1) < T.card at hc
      omega
    have jm := (mem_Ico.mp hj).1
    apply poor
    refine crowded H ?_ ?_ ?_ big
    · intro e he
      obtain ⟨hs,hm⟩ := mem_filter.mp he
      obtain ⟨ej,es⟩ := info e hs
      obtain ⟨hn,_,_,adj⟩ := data e es
      exact ⟨by omega,by omega,hn,adj⟩
    · intro e he f hf
      have := (info e (mem_filter.mp he).1).1
      have := (mem_filter.mp hf).2
      omega
    intro e he f hf
    exact .inr ((info e (mem_filter.mp he).1).1.trans (info f (mem_filter.mp hf).1).1.symm)
  exact (card_filter_add_card_filter_not (s := s) (fun e => e.2 < m)).symm.le.trans
    (Nat.add_le_add ca cb)

def idx (x : Fin n) (i : ℕ) : Fin n := if h : i < n then ⟨i,h⟩ else x

lemma same {F : SimpleGraph (Fin n)} (e : G ≃g F) : cycleSet G ⊆ cycleSet F := by
  intro l hl
  obtain ⟨h,x,p,hp,eq⟩ := mem_filter.mp hl
  exact mem_filter.mpr ⟨h,e x,p.map e.toHom,Walk.IsCycle.map (f := e.toHom) e.injective hp,
    by rwa [Walk.length_map]⟩

lemma normalized (hm : m ∈ cycleSet G) (x : Fin n) :
    ∃ F : SimpleGraph (Fin n), cycleSet F = cycleSet G ∧ Base F (idx x) m := by
  obtain ⟨h,y,p,hp,eq⟩ := mem_filter.mp hm
  obtain ⟨lo,hi⟩ := mem_Icc.mp h
  let f : Fin m → Fin n := fun i => ⟨i.val,lt_of_lt_of_le i.isLt hi⟩
  let g : Fin m → Fin n := fun i => p.getVert i.val
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f g
    (fun _ _ h => Fin.ext (congrArg (fun z : Fin n => z.val) h)) (by
      intro i j he
      exact Fin.ext (hp.getVert_injOn' (show i.val ≤ p.length-1 by omega)
        (show j.val ≤ p.length-1 by omega) he))
  have val (i : ℕ) (h : i < m) : σ (idx x i) = p.getVert i := by
    rw [idx,dif_pos (lt_of_lt_of_le h hi)]
    exact hσ ⟨i,h⟩
  let e := SimpleGraph.Iso.comap σ G
  refine ⟨G.comap σ,Subset.antisymm (same e) (same e.symm),hi,lo,?_,?_,?_⟩
  · intro i j hi hj he
    simp [idx,hi,hj] at he
    exact he
  · intro i h
    rw [comap_adj,val i (by omega),val _ h]
    exact p.adj_getVert_succ (by omega)
  rw [comap_adj,val (m-1) (by omega),val 0 (by omega),Walk.getVert_zero]
  have z := p.adj_getVert_succ (show m-1 < p.length by omega)
  rwa [show m-1+1 = p.length by omega,Walk.getVert_length] at z

lemma determine {F : SimpleGraph (Fin n)} {x : Fin n}
    (h : Base G (idx x) m) (h' : Base F (idx x) m)
    (eq : extra G (idx x) m = extra F (idx x) m) : G = F := by
  have aux (a b : Fin n) (lt : a.val < b.val) : G.Adj a b ↔ F.Adj a b := by
    have e : (a.val,b.val) ∈ extra G (idx x) m ↔ (a.val,b.val) ∈ extra F (idx x) m := by rw [eq]
    by_cases w : b.val < m → a.val+2 ≤ b.val
    · unfold extra at e
      rw [mem_filter,mem_filter] at e
      have e' : (b.val < m → a.val+2 ≤ b.val) → (G.Adj a b ↔ F.Adj a b) := by
        simpa [lt,idx] using e
      exact e' w
    push Not at w
    have p := h.step a.val (by omega)
    have q := h'.step a.val (by omega)
    rw [show a.val+1=b.val by omega] at p q
    simp [idx] at p q
    exact iff_of_true p q
  apply SimpleGraph.ext
  funext a b
  apply propext
  rcases lt_trichotomy a b with l|rfl|l
  · exact aux _ _ l
  · simp
  exact ⟨fun h => ((aux b a l).mp h.symm).symm,fun h => ((aux b a l).mpr h.symm).symm⟩

def small {α : Type} (U : Finset α) (p : ℕ) := U.powerset.filter fun A => A.card ≤ p

lemma smallBound {α : Type} (U : Finset α) (p d : ℕ) (hu : U.card ≤ 2^d) :
    (small U p).card ≤ 2^((d+1)*p) := by
  let f := fun i => U.powersetCard i
  have sub : small U p ⊆ (range (p+1)).biUnion f := by
    intro A h
    obtain ⟨hA,hc⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨A.card,mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨mem_powerset.mp hA,rfl⟩⟩
  have cp : p+1 ≤ 2^p := Nat.lt_two_pow_self
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ (range (p+1)).card • (2^d)^p := sum_le_card_nsmul _ _ _ (by
      intro i hi
      rw [show f i = _ from rfl,card_powersetCard]
      exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hu _).trans
        (Nat.pow_le_pow_right (by positivity) (Nat.le_of_lt_succ (mem_range.mp hi)))))
    _ ≤ 2^p * (2^d)^p := by rw [smul_eq_mul,card_range]; gcongr
    _ = _ := by rw [← pow_mul,← pow_add]; congr 1; ring

def U (n : ℕ) := Icc 1 n

lemma subsetU (G : SimpleGraph (Fin n)) : cycleSet G ⊆ U n := by
  intro l hl
  obtain ⟨lo,hi⟩ := mem_Icc.mp (mem_filter.mp hl).1
  exact mem_Icc.mpr ⟨by omega,hi⟩

lemma richBound {d : ℕ} (hn : n < 2^d) (ht : t = 10*d)
    (hd : 1 ≤ d) (tn : t*t ≤ n) (L : Finset (Finset ℕ))
    (hL : ∀ S ∈ L, S ⊆ U n ∧ Rich n t S) : L.card ≤ 2^(n-t) := by
  let A := small (range (2*n+3)) t
  let C := (A ×ˢ A).filter fun z => t*t ≤ (grid z.1 z.2).card
  let F := fun z : Finset ℕ × Finset ℕ =>
    (U n).powerset.filter fun S => grid z.1 z.2 ⊆ S
  have sub : L ⊆ C.biUnion F := by
    intro S h
    obtain ⟨su,a,b,ha,hb,ca,cb,big,inc⟩ := hL S h
    exact mem_biUnion.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_powerset.mpr ha,ca⟩,mem_filter.mpr ⟨mem_powerset.mpr hb,cb⟩⟩,big⟩,
      mem_filter.mpr ⟨mem_powerset.mpr su,inc⟩⟩
  have size (z) (hz : z ∈ C) : (F z).card ≤ 2^(n-t*t) := by
    let D := grid z.1 z.2
    have big : t*t ≤ D.card := (mem_filter.mp hz).2
    rcases (F z).eq_empty_or_nonempty with h|⟨S,hS⟩
    · simp [h]
    have su : D ⊆ U n := ((mem_filter.mp hS).2).trans (mem_powerset.mp (mem_filter.mp hS).1)
    apply le_trans (b := ((U n \ D).powerset).card)
    · apply card_le_card_of_injOn (fun X => X \ D)
      · intro X hX
        exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hX).1) (by rfl))
      intro X hX Y hY eq
      have a : D ⊆ X := (mem_filter.mp hX).2
      have b : D ⊆ Y := (mem_filter.mp hY).2
      change X \ D = Y \ D at eq
      rw [← sdiff_union_of_subset a,eq,sdiff_union_of_subset b]
    rw [card_powerset,card_sdiff_of_subset su,U,Nat.card_Icc]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ca : A.card ≤ 2^((d+2+1)*t) := smallBound _ _ _ (by rw [card_range,pow_add]; omega)
  have cc : C.card ≤ 2^((d+2+1)*t) * 2^((d+2+1)*t) :=
    (card_filter_le _ _).trans (by rw [card_product]; gcongr)
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ C.card • 2^(n-t*t) := sum_le_card_nsmul _ _ _ size
    _ ≤ 2^((d+2+1)*t) * 2^((d+2+1)*t) * 2^(n-t*t) := by rw [smul_eq_mul]; gcongr
    _ ≤ _ := by
      rw [← pow_add,← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have : (d+2+1)*t + (d+2+1)*t + t ≤ t*t := by
        nlinarith [Nat.mul_le_mul_right t (show 2*(d+2+1)+1 ≤ t by omega)]
      omega

def cost (d t : ℕ) := d+(d+d+1)*budget t

lemma sparseBound {d : ℕ} (hn : n < 2^d) (ht : 1 ≤ t) (hn' : 0 < n)
    (bound : cost d t + t ≤ n) (L : Finset (Finset ℕ))
    (hL : ∀ S ∈ L, (∃ G : SimpleGraph (Fin n), cycleSet G = S) ∧
      ¬ Rich n t S ∧ ∃ m ∈ S, n ≤ m+t) : L.card ≤ 2^(n-t) := by
  let x : Fin n := ⟨0,hn'⟩
  let A := small (range n ×ˢ range n) (budget t)
  have aux (S : Finset ℕ) (h : S ∈ L) :
      ∃ (m : ℕ) (F : SimpleGraph (Fin n)), cycleSet F = S ∧ Base F (idx x) m ∧
        (m,extra F (idx x) m) ∈ range (n+1) ×ˢ A := by
    obtain ⟨⟨G,rfl⟩,poor,m,hm,near⟩ := hL S h
    obtain ⟨F,eq,H⟩ := normalized hm x
    refine ⟨m,F,eq,H,mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le H.mn),
      mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),few H near ht ?_⟩⟩⟩
    rwa [eq]
  choose! M F h using aux
  have ca : A.card ≤ 2^((d+d+1)*budget t) :=
    smallBound _ _ _ (by rw [card_product,card_range,pow_add]; exact Nat.mul_le_mul hn.le hn.le)
  calc
    _ ≤ (range (n+1) ×ˢ A).card := by
      apply card_le_card_of_injOn (fun S => (M S,extra (F S) (idx x) (M S)))
      · exact fun S hS => (h S hS).2.2
      intro S hS T hT eq
      obtain ⟨e,b,_⟩ := h S hS
      obtain ⟨e',b',_⟩ := h T hT
      obtain ⟨em,ec⟩ := Prod.mk.inj eq
      rw [em] at ec b
      exact e.symm.trans ((congrArg cycleSet (determine b b' ec)).trans e')
    _ ≤ 2^d * 2^((d+d+1)*budget t) := by
      rw [card_product,card_range]
      exact Nat.mul_le_mul hn ca
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold cost at bound; omega)

lemma count {d : ℕ} (hn : n < 2^d) (ht : t = 10*d) (hd : 1 ≤ d)
    (tn : t*t ≤ n) (bound : cost d t + t ≤ n) : numCycleSets n ≤ 3*2^(n-t) := by
  let L := (univ : Finset (SimpleGraph (Fin n))).image cycleSet
  let A := L.filter (Rich n t)
  let B := L.filter fun S => ¬ Rich n t S ∧ ∃ m ∈ S, n ≤ m+t
  let C := (Icc 1 (n-t)).powerset
  have ca : A.card ≤ 2^(n-t) := by
    apply richBound hn ht hd tn
    intro S hS
    obtain ⟨hs,hr⟩ := mem_filter.mp hS
    obtain ⟨G,_,rfl⟩ := mem_image.mp hs
    exact ⟨subsetU G,hr⟩
  have cb : B.card ≤ 2^(n-t) := by
    apply sparseBound hn (by omega) (by omega) bound
    intro S hS
    obtain ⟨hs,hr⟩ := mem_filter.mp hS
    obtain ⟨G,_,rfl⟩ := mem_image.mp hs
    exact ⟨⟨G,rfl⟩,hr⟩
  have cc : C.card = 2^(n-t) := by rw [card_powerset,Nat.card_Icc,Nat.add_sub_cancel]
  have sub : L ⊆ A ∪ B ∪ C := by
    intro S hS
    by_cases hr : Rich n t S
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hS,hr⟩))
    by_cases h : ∃ m ∈ S, n ≤ m+t
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hS,hr,h⟩))
    refine mem_union_right _ (mem_powerset.mpr ?_)
    obtain ⟨G,_,rfl⟩ := mem_image.mp hS
    intro m hm
    have := (mem_Icc.mp (subsetU G hm)).1
    have : ¬ n ≤ m+t := fun le => h ⟨m,hm,le⟩
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  change L.card ≤ _
  have := card_le_card sub
  have := card_union_le (A ∪ B) C
  have := card_union_le A B
  omega

def Poly (f : ℕ → ℕ) := ∃ a : ℕ, ∀ d : ℕ, 10 ≤ d → f d ≤ d^a

lemma padd {f g : ℕ → ℕ} (h : Poly f) (k : Poly g) : Poly (fun d => f d + g d) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  refine ⟨a+b+1,fun d hd => ?_⟩
  have x := (h d hd).trans (Nat.pow_le_pow_right (by omega : 0 < d) (show a ≤ a+b by omega))
  have y := (k d hd).trans (Nat.pow_le_pow_right (by omega : 0 < d) (show b ≤ a+b by omega))
  rw [pow_succ]
  nlinarith

lemma pmul {f g : ℕ → ℕ} (h : Poly f) (k : Poly g) : Poly (fun d => f d * g d) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  exact ⟨a+b,fun d hd => by rw [pow_add]; exact Nat.mul_le_mul (h d hd) (k d hd)⟩

lemma growth : ∀ᶠ d : ℕ in atTop, 2 * (cost d (10*d) + 10*d + (10*d)*(10*d)) ≤ 2^d := by
  have hp : Poly (fun d => 2 * (cost d (10*d) + 10*d + (10*d)*(10*d))) := by
    unfold cost budget limit r q
    have idp : Poly (fun d => d) := ⟨1,fun d _ => (pow_one d).ge⟩
    have cp (c : ℕ) (h : c ≤ 10) : Poly (fun _ => c) :=
      ⟨1,fun d hd => by rw [pow_one]; exact h.trans hd⟩
    repeat' first | apply padd | apply pmul | exact idp | exact cp _ (by decide)
  obtain ⟨a,ha⟩ := hp
  have h := (tendsto_pow_const_div_const_pow_of_one_lt a (by norm_num : (1:ℝ) < 2)
    ).eventually_lt_const (by norm_num : (0:ℝ) < 1)
  filter_upwards [h,eventually_ge_atTop 10] with d hd hd'
  apply (ha d hd').trans
  have hz : (d:ℝ)^a < 2^d := by
    simpa using (div_lt_iff₀ (by positivity : (0:ℝ) < 2^d)).mp hd
  exact_mod_cast hz.le

end CycleBound

open CycleBound

theorem OMA.solution : OMA.R_erdos_84_R2_H2_R1.H1 := by
  intro k
  have hlog : Tendsto (fun n : ℕ => Nat.log 2 n + 1) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (2^b)] with n hn
    exact (Nat.le_log_of_pow_le (by decide : 1 < 2) hn).trans (Nat.le_succ _)
  filter_upwards [hlog.eventually growth,hlog.eventually (eventually_ge_atTop ((k+1)*3)),
    eventually_ge_atTop 1] with n hn hk pos
  let d := Nat.log 2 n + 1
  let t := 10*d
  change (k+1)*3 ≤ d at hk
  change 2 * (cost d t + t + t*t) ≤ 2^d at hn
  have le : 2^d ≤ 2*n := by
    unfold d
    rw [pow_succ]
    have := Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    omega
  have td : d ≤ t := by unfold t; omega
  have hc := count (d := d) (t := t) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
    rfl (by omega) (by omega) (by omega)
  calc
    _ ≤ (k+1)*(3*2^(n-t)) := Nat.mul_le_mul_left _ hc
    _ = (k+1)*3*2^(n-t) := (mul_assoc ..).symm
    _ < 2^t*2^(n-t) := Nat.mul_lt_mul_of_pos_right
      (lt_of_le_of_lt (hk.trans td) Nat.lt_two_pow_self) (by positivity)
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
