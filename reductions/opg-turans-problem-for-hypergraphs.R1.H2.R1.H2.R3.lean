import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H2_R1

/-!
Pass to triples meeting every five-set. Among coverings below the
proposed bound, minimize a vertex degree, then pad away from that
vertex to reach a deficit of one. Deletion leaves triples B and pairs L.
The pairs must hit the four-sets missed by B.

A pair in L has a private four-set. At an endpoint of minimum degree
there is a stronger restriction: the other three points of the private
four-sets cannot have a fixed pair in common. Otherwise moving the
pair lowers the minimum degree. The two cases below separate the
balanced odd-order count from its positive excess.
-/

namespace OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R1_H2_R3

open Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

private def covers (M : Finset (Finset V)) : Prop :=
  ∀ K : Finset V, K.card = 5 → ∃ e ∈ M, e ⊆ K

private def deg (M : Finset (Finset V)) (x : V) := (M.filter fun e => x ∈ e).card

private lemma incidence [Fintype V] (M : Finset (Finset V))
    (h : ∀ e ∈ M, e.card = 3) :
    ∑ x, deg M x = 3 * M.card := by
  simp only [deg, card_filter]
  rw [sum_comm]
  have one (e : Finset V) (he : e ∈ M) : ∑ x : V, (if x ∈ e then 1 else 0 : ℕ) = 3 := by
    simp [h e he]
  rw [sum_congr rfl one, sum_const, smul_eq_mul, mul_comm]

private lemma facts (n : ℕ) (hn : 5 ≤ n) :
    (2*n).choose 3 = n^2*(n-1) + 2*n.choose 3 ∧
    3 * (2*n.choose 3) = 2*n * (n-1).choose 2 ∧
    2*n.choose 3 = (n.choose 3 + (n-1).choose 3) + (n-1).choose 2 ∧
    2*n.choose 3 ≤ (2*n-1).choose 3 := by
  have tri (a : ℕ) : (a-2)*((a-1)*a) = 6*a.choose 3 := by
    simpa [Nat.descFactorial_succ, Nat.factorial] using
      Nat.descFactorial_eq_factorial_mul_choose a 3
  have pair (a : ℕ) : (a-1)*a = 2*a.choose 2 := by
    simpa [Nat.descFactorial_succ, Nat.factorial] using
      Nat.descFactorial_eq_factorial_mul_choose a 2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have a := tri (5+k)
  have b := tri (2*(5+k))
  have c := tri (4+k)
  have d := tri (9+2*k)
  have e := pair (4+k)
  rw [show 5+k-1 = 4+k by omega, show 2*(5+k)-1 = 9+2*k by omega]
  rw [show 5+k-2 = 3+k by omega, show 5+k-1 = 4+k by omega] at a
  rw [show 2*(5+k)-2 = 8+2*k by omega, show 2*(5+k)-1 = 9+2*k by omega] at b
  rw [show 4+k-2 = 2+k by omega, show 4+k-1 = 3+k by omega] at c
  rw [show 9+2*k-2 = 7+2*k by omega, show 9+2*k-1 = 8+2*k by omega] at d
  rw [show 4+k-1 = 3+k by omega] at e
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith [congrArg (fun i => (5+k)*i) e]
  · linarith
  · linarith [Nat.zero_le (k^2), Nat.zero_le (k^3)]

omit [DecidableEq V] in
private lemma small (s : Finset V) (M : Finset (Finset V))
    (hs : ∀ e ∈ M, e ⊆ s) (h : ∀ e ∈ M, e.card = 3)
    (r : ℕ) (hr : M.card ≤ r) (hr' : r ≤ s.card.choose 3) :
    ∃ B, M ⊆ B ∧ B ⊆ s.powersetCard 3 ∧ B.card = r := by
  apply exists_subsuperset_card_eq _ hr
  · rwa [card_powersetCard]
  · exact fun e he => mem_powersetCard.mpr ⟨hs e he,h e he⟩

private lemma minimize [Fintype V] [Nonempty V] (r : ℕ) (M : Finset (Finset V))
    (hu : ∀ e ∈ M, e.card = 3) (hc : covers M) (hr : M.card ≤ r) :
    ∃ (A : Finset (Finset V)) (x : V), (∀ e ∈ A, e.card = 3) ∧ covers A ∧ A.card ≤ r ∧
      ∀ D : Finset (Finset V), (∀ e ∈ D, e.card = 3) → covers D → D.card ≤ r →
        ∀ y, deg A x ≤ deg D y := by
  let T := (univ : Finset (Finset (Finset V) × V)).filter fun t =>
    (∀ e ∈ t.1, e.card = 3) ∧ covers t.1 ∧ t.1.card ≤ r
  obtain ⟨x⟩ := ‹Nonempty V›
  have ht : (M,x) ∈ T := mem_filter.mpr ⟨mem_univ _,hu,hc,hr⟩
  obtain ⟨⟨A,z⟩,ha,hm⟩ := exists_min_image T (fun t => deg t.1 t.2) ⟨_,ht⟩
  obtain ⟨h₁,h₂,h₃⟩ := (mem_filter.mp ha).2
  exact ⟨A,z,h₁,h₂,h₃,fun D u c l y => hm (D,y) (mem_filter.mpr ⟨mem_univ _,u,c,l⟩)⟩

private def hit (s : Finset V) (B L : Finset (Finset V)) : Prop :=
  ∀ K ⊆ s, K.card = 4 → (∀ e ∈ B, ¬ e ⊆ K) → ∃ p ∈ L, p ⊆ K

private lemma splitOff [Fintype V] (x : V) (A : Finset (Finset V))
    (hu : ∀ e ∈ A, e.card = 3) (hc : covers A) :
    let s := univ.erase x
    ∃ B L : Finset (Finset V), B ⊆ s.powersetCard 3 ∧ L ⊆ s.powersetCard 2 ∧
      B.card + L.card = A.card ∧ L.card = deg A x ∧
      (∀ K ⊆ s, K.card = 5 → ∃ e ∈ B, e ⊆ K) ∧ hit s B L := by
  intro s
  let B := A.filter fun e => x ∉ e
  let D := A.filter fun e => x ∈ e
  let L := D.image fun e => e.erase x
  have size : L.card = D.card := by
    apply card_image_iff.mpr
    intro a ha b hb eq
    have ax := (mem_filter.mp ha).2
    have bx := (mem_filter.mp hb).2
    exact (insert_erase ax).symm.trans ((congrArg (insert x) eq).trans (insert_erase bx))
  have sub (K : Finset V) (hk : K ⊆ s) : x ∉ K :=
    fun h => notMem_erase x univ (hk h)
  refine ⟨B,L,?_,?_,?_,size,?_,?_⟩
  · intro e he
    obtain ⟨ha,hx⟩ := mem_filter.mp he
    exact mem_powersetCard.mpr ⟨fun y hy =>
      mem_erase.mpr ⟨fun h => hx (h ▸ hy),mem_univ _⟩,hu e ha⟩
  · intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨ha,hx⟩ := mem_filter.mp he
    refine mem_powersetCard.mpr ⟨fun y hy =>
      mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_univ _⟩,?_⟩
    have := card_erase_add_one hx
    rw [hu e ha] at this
    omega
  · rw [size,add_comm]
    exact card_filter_add_card_filter_not (s := A) (fun e => x ∈ e)
  · intro K hk h5
    obtain ⟨e,he,hs⟩ := hc K h5
    exact ⟨e,mem_filter.mpr ⟨he,fun h => sub K hk (hs h)⟩,hs⟩
  · intro K hk h4 miss
    obtain ⟨e,he,hs⟩ := hc (insert x K) (by rw [card_insert_of_notMem (sub K hk),h4])
    have es : e.erase x ⊆ K :=
      fun y hy => (mem_insert.mp (hs (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
    have hx : x ∈ e := by
      by_contra hn
      rw [erase_eq_of_notMem hn] at es
      exact miss e (mem_filter.mpr ⟨he,hn⟩) es
    exact ⟨e.erase x,mem_image.mpr ⟨e,mem_filter.mpr ⟨he,hx⟩,rfl⟩,es⟩

private lemma liftLink [Fintype V] (x : V) (B L : Finset (Finset V))
    (hb : B ⊆ (univ.erase x).powersetCard 3) (hl : L ⊆ (univ.erase x).powersetCard 2)
    (hc : ∀ K ⊆ univ.erase x, K.card = 5 → ∃ e ∈ B, e ⊆ K)
    (ht : hit (univ.erase x) B L) :
    ∃ D : Finset (Finset V), (∀ e ∈ D, e.card = 3) ∧ covers D ∧
      D.card ≤ B.card + L.card ∧ deg D x ≤ L.card ∧
      ∀ y ∈ univ.erase x, deg D y ≤ deg B y + deg L y := by
  let E := L.image (insert x)
  have nx (e : Finset V) (he : e ∈ B) : x ∉ e :=
    fun h => notMem_erase x univ ((mem_powersetCard.mp (hb he)).1 h)
  refine ⟨B ∪ E,?_,?_,(card_union_le _ _).trans (Nat.add_le_add_left card_image_le _),?_,?_⟩
  · intro e he
    rcases mem_union.mp he with h | h
    · exact (mem_powersetCard.mp (hb h)).2
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    obtain ⟨ps,pc⟩ := mem_powersetCard.mp (hl hp)
    rw [card_insert_of_notMem (fun h => notMem_erase x univ (ps h)),pc]
  · intro K hK
    by_cases h : x ∈ K
    · have ks : K.erase x ⊆ univ.erase x :=
        fun y hy => mem_erase.mpr ⟨(mem_erase.mp hy).1,mem_univ _⟩
      by_cases m : ∃ e ∈ B, e ⊆ K
      · obtain ⟨e,he,hs⟩ := m
        exact ⟨e,mem_union_left _ he,hs⟩
      obtain ⟨p,hp,ps⟩ := ht (K.erase x) ks (by have := card_erase_add_one h; omega)
        (fun e he hs => m ⟨e,he,hs.trans (erase_subset _ _)⟩)
      exact ⟨insert x p,mem_union_right _ (mem_image_of_mem _ hp),
        insert_subset_iff.mpr ⟨h,ps.trans (erase_subset _ _)⟩⟩
    · obtain ⟨e,he,hs⟩ := hc K (fun y hy =>
        mem_erase.mpr ⟨fun he => h (he ▸ hy),mem_univ _⟩) hK
      exact ⟨e,mem_union_left _ he,hs⟩
  · apply le_trans _ (show E.card ≤ L.card from card_image_le)
    apply card_le_card
    intro e he
    obtain ⟨hm,hx⟩ := mem_filter.mp he
    exact (mem_union.mp hm).resolve_left (fun h => nx e h hx)
  · intro y hy
    unfold deg
    rw [filter_union]
    apply (card_union_le _ _).trans
    apply Nat.add_le_add_left
    apply le_trans _ (show ((L.filter fun e => y ∈ e).image (insert x)).card ≤ _ from card_image_le)
    apply card_le_card
    intro e he
    obtain ⟨hm,hy'⟩ := mem_filter.mp he
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,(mem_insert.mp hy').resolve_left (mem_erase.mp hy).1⟩)

private lemma cost (s : Finset V) (B L : Finset (Finset V))
    (hb : B ⊆ s.powersetCard 3) (hl : L ⊆ s.powersetCard 2) (ht : hit s B L) :
    s.card.choose 4 ≤ B.card * (s.card-3) + L.card * (s.card-2).choose 2 := by
  let U (e : Finset V) := (s.powersetCard 4).filter fun K => e ⊆ K
  have count (r : ℕ) (F : Finset (Finset V)) (hf : F ⊆ s.powersetCard r) :
      (F.biUnion U).card ≤ F.card * (s.card-r).choose (4-r) := by
    apply card_biUnion_le.trans
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro e he
    obtain ⟨es,ec⟩ := mem_powersetCard.mp (hf he)
    rw [← ec, ← card_sdiff_of_subset es, ← card_powersetCard]
    apply card_le_card_of_injOn (fun K => K \ e)
    · intro K hk
      obtain ⟨hm,hs⟩ := mem_filter.mp hk
      obtain ⟨ks,kc⟩ := mem_powersetCard.mp hm
      exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff ks (Subset.refl _),
        by rw [card_sdiff_of_subset hs,kc]⟩
    · intro K hk D hd eq
      have a := (mem_filter.mp hk).2
      have b := (mem_filter.mp hd).2
      exact (sdiff_union_of_subset a).symm.trans
        ((congrArg (fun t => t ∪ e) eq).trans (sdiff_union_of_subset b))
  have sub : s.powersetCard 4 ⊆ B.biUnion U ∪ L.biUnion U := by
    intro K hk
    obtain ⟨ks,kc⟩ := mem_powersetCard.mp hk
    by_cases m : ∃ e ∈ B, e ⊆ K
    · obtain ⟨e,he,es⟩ := m
      exact mem_union_left _ (mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨hk,es⟩⟩)
    obtain ⟨p,hp,ps⟩ := ht K ks kc (fun e he es => m ⟨e,he,es⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hk,ps⟩⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (count 3 B hb) (count 2 L hl)))
  simpa using h

private lemma exchange (s : Finset V) (B L : Finset (Finset V))
    (hl : L ⊆ s.powersetCard 2) (ht : hit s B L)
    (opt : ∀ R ⊆ s.powersetCard 2, R.card ≤ L.card → hit s B R →
      L.card ≤ R.card ∧ ∀ y ∈ s, L.card ≤ deg B y + deg R y) :
    (∀ y ∈ s, L.card ≤ deg B y + deg L y) ∧
    ∀ p ∈ L, ∀ T ⊆ s.powersetCard 2, T.card ≤ 1 →
      (T = ∅ ∨ ∃ y ∈ p, deg B y + deg L y = L.card ∧ ∀ q ∈ T, y ∉ q) →
      ∃ K ⊆ s, K.card = 4 ∧ (∀ e ∈ B, ¬ e ⊆ K) ∧
        p ⊆ K ∧ (∀ q ∈ L.erase p, ¬ q ⊆ K) ∧ ∀ q ∈ T, ¬ q ⊆ K := by
  refine ⟨(opt L hl le_rfl ht).2,?_⟩
  intro p hp T hT h1 cond
  let R := L.erase p ∪ T
  have ep := card_erase_add_one hp
  have sub : R ⊆ s.powersetCard 2 := union_subset ((erase_subset _ _).trans hl) hT
  have size : R.card ≤ L.card := (card_union_le _ _).trans (by omega)
  by_contra no
  have hr : hit s B R := by
    intro K ks kc miss
    obtain ⟨a,ha,as⟩ := ht K ks kc miss
    by_contra hn
    have avoid (b : Finset V) (hb : b ∈ R) : ¬ b ⊆ K := fun bs => hn ⟨b,hb,bs⟩
    have eq : a = p := by
      by_contra ne
      exact avoid a (mem_union_left _ (mem_erase.mpr ⟨ne,ha⟩)) as
    subst a
    exact no ⟨K,ks,kc,miss,as,fun b hb => avoid b (mem_union_left _ hb),
      fun b hb => avoid b (mem_union_right _ hb)⟩
  obtain ⟨hsize,hdeg⟩ := opt R sub size hr
  rcases cond with rfl | ⟨y,hy,eq,ny⟩
  · simp [R] at hsize
    omega
  have sy := (mem_powersetCard.mp (hl hp)).1 hy
  have lt : deg R y < deg L y := by
    have hsub : (R.filter fun b => y ∈ b) ⊆ (L.filter fun b => y ∈ b).erase p := by
      intro b hb
      obtain ⟨hbr,yb⟩ := mem_filter.mp hb
      obtain ⟨ne,bl⟩ := mem_erase.mp ((mem_union.mp hbr).resolve_right (fun bt => ny b bt yb))
      exact mem_erase.mpr ⟨ne,mem_filter.mpr ⟨bl,yb⟩⟩
    exact lt_of_le_of_lt (card_le_card hsub) (card_erase_lt_of_mem (mem_filter.mpr ⟨hp,hy⟩))
  have := hdeg y sy
  omega

/-- At the balanced odd count, exclude a transversal one pair below the target. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ s : Finset (Fin (2*n)), s.card = 2*n-1 →
  ∀ B L : Finset (Finset (Fin (2*n))), B ⊆ s.powersetCard 3 → L ⊆ s.powersetCard 2 →
    (∀ K ⊆ s, K.card = 5 → ∃ e ∈ B, e ⊆ K) →
    B.card = n.choose 3 + (n-1).choose 3 →
    B.card + L.card + 1 = 2*n.choose 3 →
    s.card.choose 4 ≤ B.card * (s.card-3) + L.card * (s.card-2).choose 2 →
    (∀ y ∈ s, L.card ≤ (B.filter fun e => y ∈ e).card + (L.filter fun p => y ∈ p).card) →
    (∀ p ∈ L, ∀ T ⊆ s.powersetCard 2, T.card ≤ 1 →
      (T = ∅ ∨ ∃ y ∈ p, (B.filter fun e => y ∈ e).card + (L.filter fun q => y ∈ q).card =
        L.card ∧ ∀ q ∈ T, y ∉ q) →
      ∃ K ⊆ s, K.card = 4 ∧ (∀ e ∈ B, ¬ e ⊆ K) ∧
        p ⊆ K ∧ (∀ q ∈ L.erase p, ¬ q ⊆ K) ∧ ∀ q ∈ T, ¬ q ⊆ K) →
    ∃ K ⊆ s, K.card = 4 ∧ (∀ e ∈ B, ¬ e ⊆ K) ∧ ∀ p ∈ L, ¬ p ⊆ K

/-- Above that count, each extra triple costs one more pair of the link budget. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ s : Finset (Fin (2*n)), s.card = 2*n-1 →
  ∀ B L : Finset (Finset (Fin (2*n))), B ⊆ s.powersetCard 3 → L ⊆ s.powersetCard 2 →
    (∀ K ⊆ s, K.card = 5 → ∃ e ∈ B, e ⊆ K) →
    n.choose 3 + (n-1).choose 3 < B.card →
    B.card + L.card + 1 = 2*n.choose 3 →
    s.card.choose 4 ≤ B.card * (s.card-3) + L.card * (s.card-2).choose 2 →
    (∀ y ∈ s, L.card ≤ (B.filter fun e => y ∈ e).card + (L.filter fun p => y ∈ p).card) →
    (∀ p ∈ L, ∀ T ⊆ s.powersetCard 2, T.card ≤ 1 →
      (T = ∅ ∨ ∃ y ∈ p, (B.filter fun e => y ∈ e).card + (L.filter fun q => y ∈ q).card =
        L.card ∧ ∀ q ∈ T, y ∉ q) →
      ∃ K ⊆ s, K.card = 4 ∧ (∀ e ∈ B, ¬ e ⊆ K) ∧
        p ⊆ K ∧ (∀ q ∈ L.erase p, ¬ q ⊆ K) ∧ ∀ q ∈ T, ¬ q ⊆ K) →
    ∃ K ⊆ s, K.card = 4 ∧ (∀ e ∈ B, ¬ e ⊆ K) ∧ ∀ p ∈ L, ¬ p ⊆ K

theorem main : H1 → H2 → OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R1.H2 := by
  intro tight excess n F hn hu hf
  classical
  let V := Fin (2*n)
  let : Nonempty (Fin (2*n)) := ⟨⟨0,by omega⟩⟩
  obtain ⟨total,avg,pascal,cap⟩ := facts n hn
  by_contra! hbig
  let U : Finset (Finset V) := univ.powersetCard 3
  let M := U \ F
  let r := 2*n.choose 3 - 1
  have fs : F ⊆ U := fun e he => mem_powersetCard.mpr ⟨subset_univ _,hu e he⟩
  have mu : ∀ e ∈ M, e.card = 3 :=
    fun e he => (mem_powersetCard.mp (mem_sdiff.mp he).1).2
  have mc : covers M := by
    intro K hk
    obtain ⟨e,he,ne⟩ := not_subset.mp (hf K hk)
    obtain ⟨es,ec⟩ := mem_powersetCard.mp he
    exact ⟨e,mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,ec⟩,ne⟩,es⟩
  have mr : M.card ≤ r := by
    unfold M r
    rw [card_sdiff_of_subset fs]
    have us : U.card = (2*n).choose 3 := by simp [U,V]
    omega
  obtain ⟨A,x,au,ac,ar,amin⟩ := minimize r M mu mc mr
  have below : deg A x < (n-1).choose 2 := by
    have bound := sum_le_sum (s := univ) (fun y _ => amin A au ac ar y)
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,incidence A au] at bound
    apply lt_of_mul_lt_mul_left' (a := 2*n)
    unfold r at ar
    have pos : 0 < 2*n.choose 3 := Nat.mul_pos (by decide) (Nat.choose_pos (by omega))
    omega
  let s := univ.erase x
  have size : s.card = 2*n-1 := by simp [s,V]
  obtain ⟨C,L,cs,ls,ca,dl,cc,ch⟩ := splitOff x A au ac
  have cl : C.card ≤ r-L.card := by omega
  have lim : r-L.card ≤ s.card.choose 3 := by
    rw [size]
    exact (Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans cap)
  obtain ⟨B,cb,bs,bc⟩ := small s C
    (fun _ h => (mem_powersetCard.mp (cs h)).1)
    (fun _ h => (mem_powersetCard.mp (cs h)).2) _ cl lim
  have cover : ∀ K ⊆ s, K.card = 5 → ∃ e ∈ B, e ⊆ K := by
    intro K ks k5
    obtain ⟨e,he,es⟩ := cc K ks k5
    exact ⟨e,cb he,es⟩
  have ht : hit s B L :=
    fun K ks k4 miss => ch K ks k4 (fun e he => miss e (cb he))
  have opt : ∀ R ⊆ s.powersetCard 2, R.card ≤ L.card → hit s B R →
      L.card ≤ R.card ∧ ∀ y ∈ s, L.card ≤ deg B y + deg R y := by
    intro R rs rl hr
    obtain ⟨D,du,dc,dr,dx,dy⟩ := liftLink x B R bs rs cover hr
    have hmin := amin D du dc (by omega)
    rw [← dl] at hmin
    exact ⟨(hmin x).trans dx,fun y hy => (hmin y).trans (dy y hy)⟩
  obtain ⟨degrees,witness⟩ := exchange s B L ls ht opt
  have count := cost s B L bs ls ht
  have deficit : B.card + L.card + 1 = 2*n.choose 3 := by
    unfold r at bc ar
    omega
  have lb : n.choose 3 + (n-1).choose 3 ≤ B.card := by omega
  have hole : ∃ K ⊆ s, K.card = 4 ∧ (∀ e ∈ B, ¬ e ⊆ K) ∧ ∀ p ∈ L, ¬ p ⊆ K := by
    rcases lb.eq_or_lt with eq | gt
    · exact tight n hn s size B L bs ls cover eq.symm deficit count degrees witness
    · exact excess n hn s size B L bs ls cover gt deficit count degrees witness
  obtain ⟨K,ks,k4,miss,avoid⟩ := hole
  obtain ⟨p,hp,ps⟩ := ht K ks k4 miss
  exact avoid p hp ps

end OMA.R_opg_turans_problem_for_hypergraphs_R1_H2_R1_H2_R3
