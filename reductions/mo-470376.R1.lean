import OMAStatements.S_mo_470376

/-! Moving the edge upwards preserves a finite Hex template. A relabeling
moves the cells cut off by the new edge to unused rows above the board, so
it preserves all turns of the registered finite game. Credit: @ordinarybob. -/

namespace OMA.R_mo_470376_R1

open OMA.S_mo_470376

private theorem mem_growing {x : Cell} {black reached : List Cell} :
    x ∈ grow black reached ↔ x ∈ reached ∨ (x ∈ black ∧ ∃ y ∈ reached, adj x y = true) := by
  by_cases hx : x ∈ reached <;> simp [grow, hx, List.any_eq_true]

private theorem rows_close {x y : Cell} (h : adj x y = true) : y.1 ≤ x.1+1 := by
  simp [adj, Prod.ext_iff] at h
  omega

private noncomputable def lower (cut top : ℤ) (x : Cell) : Cell :=
  (if cut ≤ x.1 then x.1-cut+1 else top+x.1, x.2)

private theorem adj_lower {cut top : ℤ} {x y : Cell} (hx : cut ≤ x.1) (hy : cut ≤ y.1) :
    adj (lower cut top x) (lower cut top y) = adj x y := by
  simp [adj, lower, hx, hy]

private theorem chain_lower {cut top : ℤ} {s : Cell} (hc : 1 ≤ cut) (hs : cut ≤ s.1)
    (black : List Cell) :
    connected black s = true → connected (black.map (lower cut top)) (lower cut top s) = true := by
  let f := lower cut top
  let old (n : ℕ) := (grow black)^[n] [s]
  let new (n : ℕ) := (grow (black.map f))^[n] [f s]
  have ho (n : ℕ) : old (n+1) = grow black (old n) := Function.iterate_succ_apply' _ _ _
  have hn (n : ℕ) : new (n+1) = grow (black.map f) (new n) := Function.iterate_succ_apply' _ _ _
  have inv (n : ℕ) : (∃ y ∈ new n, y.1 = 1) ∨ ∀ x ∈ old n, cut < x.1 ∧ f x ∈ new n := by
    induction n with
    | zero =>
      rcases eq_or_lt_of_le hs with he | he
      · left; exact ⟨f s, by simp [new], by simp [f, lower, he]⟩
      · right
        intro x hx
        have heq : x = s := by simpa [old] using hx
        subst x
        exact ⟨he, by simp [new]⟩
    | succ n ih =>
      rw [ho, hn]
      obtain ⟨y, hy, hey⟩ | ih := ih
      · exact Or.inl ⟨y, mem_growing.mpr (.inl hy), hey⟩
      have lift (x : Cell) (hx : x ∈ grow black (old n)) :
          cut ≤ x.1 ∧ f x ∈ grow (black.map f) (new n) := by
        obtain hx | ⟨hb, y, hy, ha⟩ := mem_growing.mp hx
        · exact ⟨(ih x hx).1.le, mem_growing.mpr (.inl (ih x hx).2)⟩
        have hy' := ih y hy
        have hxy := rows_close ha
        have hx' : cut ≤ x.1 := by omega
        refine ⟨hx', mem_growing.mpr (.inr ⟨List.mem_map.mpr ⟨x, hb, rfl⟩, f y, hy'.2, ?_⟩)⟩
        exact (adj_lower hx' hy'.1.le).trans ha
      by_cases hhit : ∃ x ∈ grow black (old n), x.1 = cut
      · obtain ⟨x, hx, he⟩ := hhit
        exact Or.inl ⟨f x, (lift x hx).2, by simp [f, lower, he]⟩
      · right
        intro x hx
        have hx' := lift x hx
        exact ⟨lt_of_le_of_ne hx'.1 (fun he => hhit ⟨x, hx, he.symm⟩), hx'.2⟩
  unfold connected
  simp only [List.length_map, List.any_eq_true, decide_eq_true_eq]
  intro h
  obtain h' | h' := inv (black.length+1)
  · exact h'
  · obtain ⟨x, hx, he⟩ := h
    have hxx := (h' x hx).1
    omega

private theorem erase_map_on (f : Cell → Cell) {E : List Cell} {a : Cell} (ha : a ∈ E)
    (hinj : ∀ x ∈ E, ∀ y ∈ E, f x = f y → x = y) :
    (E.map f).erase (f a) = (E.erase a).map f := by
  induction E with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases he : x = a
    · subst x; simp
    · have ht : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm he)
      have hn : f x ≠ f a := fun hf => he (hinj x (by simp) a ha hf)
      simp [he, hn, ih ht (fun x hx y hy => hinj x (by simp [hx]) y (by simp [hy]))]

private theorem map_game (f : Cell → Cell) (s : Cell)
    (hconn : ∀ B, connected B s = true → connected (B.map f) (f s) = true)
    (n : ℕ) (E B : List Cell) (turn : Bool)
    (hinj : ∀ x ∈ E, ∀ y ∈ E, f x = f y → x = y) :
    blackWins s n E B turn = true →
    blackWins (f s) n (E.map f) (B.map f) turn = true := by
  induction n generalizing E B turn with
  | zero => exact hconn B
  | succ n ih =>
    by_cases hB : connected B s = true
    · simp [blackWins, hconn B hB]
    by_cases hnew : connected (B.map f) (f s) = true
    · simp [blackWins, hnew]
    by_cases he : E = []
    · simp [blackWins, hB, he]
    have hmap : E.map f ≠ [] := by simpa using he
    have hi (a : Cell) : ∀ x ∈ E.erase a, ∀ y ∈ E.erase a, f x = f y → x = y :=
      fun x hx y hy => hinj x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy)
    cases turn with
    | false =>
      simp only [blackWins, hB, hnew, he, hmap, if_false, Bool.false_eq_true, List.any_eq_true]
      rintro ⟨a, ha, hw⟩
      refine ⟨f a, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
      rw [erase_map_on f ha hinj]
      exact ih _ (a::B) true (hi a) hw
    | true =>
      simp only [blackWins, hB, hnew, he, hmap, Bool.false_eq_true, if_false, if_true, List.all_eq_true]
      intro h b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      rw [erase_map_on f ha hinj]
      exact ih _ B false (hi a) (h a ha)

private theorem row_bound (S : List Cell) : ∃ top : ℤ, ∀ x ∈ S, x.1 ≤ top := by
  induction S with
  | nil => exact ⟨0, by simp⟩
  | cons a as ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨max a.1 t, ?_⟩
    intro z hz
    obtain rfl | h := List.mem_cons.mp hz
    · exact le_max_left _ _
    · exact (ht z h).trans (le_max_right _ _)

private def crosses (r : ℤ) (x y : Cell) : Prop :=
  (x.1 = r ∧ y.1 = r+1 ∧ adj x y = true) ∨
  (y.1 = r ∧ x.1 = r+1 ∧ adj y x = true)

private lemma crosses_symm {r : ℤ} {x y : Cell} (h : crosses r x y) : crosses r y x := h.symm

private lemma crosses_irrefl (r : ℤ) (x : Cell) : ¬ crosses r x x := by
  rintro (⟨h,h',_⟩ | ⟨h,h',_⟩) <;> omega

private lemma cannot_cross {s : Cell} {r : ℤ} (hr : 1 ≤ r) (hs : r + 1 < s.1)
    {B : List Cell} (safe : ∀ x ∈ B, ∀ y ∈ B, ¬ crosses r x y) :
    connected B s = false := by
  let reach (n : ℕ) := (grow B)^[n] [s]
  have inv (n : ℕ) : ∀ x ∈ reach n, r < x.1 ∧ (x = s ∨ x ∈ B) := by
    induction n with
    | zero =>
      intro x hx
      obtain rfl : x = s := by simpa [reach] using hx
      exact ⟨by omega, .inl rfl⟩
    | succ n ih =>
      intro x hx
      have hh : reach (n+1) = grow B (reach n) := Function.iterate_succ_apply' _ _ _
      rw [hh] at hx
      obtain hy | ⟨hx,y,hy,ha⟩ := mem_growing.mp hx
      · exact ih x hy
      obtain ⟨hy',hyB⟩ := ih y hy
      refine ⟨?_, .inr hx⟩
      by_contra! he
      have hd := rows_close ha
      have h1 : x.1 = r := by omega
      have h2 : y.1 = r+1 := by omega
      rcases hyB with rfl | hyB
      · omega
      · exact safe x hx y hyB (.inl ⟨h1,h2,ha⟩)
  apply Bool.eq_false_iff.mpr
  intro h
  unfold connected at h
  obtain ⟨x,hx,he⟩ := List.any_eq_true.mp h
  have hrow : x.1 = 1 := by simpa using he
  have hm := (inv _ x hx).1
  omega

/-- After an opening White move has left only disjoint cross-row edges,
White can reserve the unique still-empty mate of each new black stone. -/
private theorem matching_blocks {r : ℤ} {s : Cell} (hr : 1 ≤ r) (hs : r+1 < s.1)
    (U : List Cell) (matching : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U,
      crosses r x y → crosses r x z → y = z) (fuel : ℕ) :
    ∀ (E B : List Cell), E.Nodup → (∀ x ∈ E, x ∈ U) → (∀ x ∈ B, x ∈ U) →
    (∀ x ∈ B, ∀ y ∈ B, ¬ crosses r x y) →
    (∀ x ∈ B, ∀ y ∈ E, ¬ crosses r x y) → blackWins s fuel E B false ≠ true := by
  classical
  induction fuel using Nat.strong_induction_on with
  | h f ih =>
    intro E B hnd hE hB hBB hBE hwin
    have hn := cannot_cross hr hs hBB
    cases f with
    | zero => simp [blackWins, hn] at hwin
    | succ n =>
      by_cases he : E = []
      · simp [blackWins, hn, he] at hwin
      simp only [blackWins, hn, Bool.false_eq_true, if_false, he, List.any_eq_true] at hwin
      obtain ⟨c,hc,hcwin⟩ := hwin
      let F := E.erase c
      have hF (z : Cell) (hz : z ∈ F) : z ∈ E := List.mem_of_mem_erase hz
      have hBB' : ∀ x ∈ c::B, ∀ y ∈ c::B, ¬ crosses r x y := by
        intro x hx y hy
        rcases List.mem_cons.mp hx with ex | hxB <;> rcases List.mem_cons.mp hy with ey | hyB
        · rw [ex,ey]; exact crosses_irrefl _ _
        · rw [ex]; exact fun h => hBE y hyB c hc (crosses_symm h)
        · rw [ey]; exact hBE x hxB c hc
        · exact hBB x hxB y hyB
      have hn' := cannot_cross hr hs hBB'
      cases n with
      | zero => simp [blackWins,hn'] at hcwin
      | succ n =>
        change blackWins s (n+1) F (c::B) true = true at hcwin
        by_cases hf : F = []
        · simp [blackWins,hn',hf] at hcwin
        simp only [blackWins,hn',Bool.false_eq_true,if_false,hf,if_true,List.all_eq_true] at hcwin
        have pick : ∃ d ∈ F, ∀ y ∈ F.erase d, ¬ crosses r c y := by
          by_cases hp : ∃ d ∈ F, crosses r c d
          · obtain ⟨d,hd,hcd⟩ := hp
            refine ⟨d, hd, ?_⟩
            intro y hy hcy
            have hyF : y ∈ F := List.mem_of_mem_erase hy
            have hyd := matching c (hE _ hc) y (hE _ (hF _ hyF)) d (hE _ (hF _ hd)) hcy hcd
            exact (hnd.erase c).not_mem_erase (hyd ▸ hy)
          · obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil F hf
            exact ⟨d,hd,fun y hy hcy => hp ⟨y,List.mem_of_mem_erase hy,hcy⟩⟩
        obtain ⟨d,hd,hcd⟩ := pick
        apply ih n (by omega) (F.erase d) (c::B) ((hnd.erase c).erase d)
          (fun y hy => hE y (hF y (List.mem_of_mem_erase hy))) _ hBB' _ (hcwin d hd)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hE _ hc
          · exact hB _ hx
        · intro x hx y hy
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hcd _ hy
          · exact hBE _ hx _ (hF _ (List.mem_of_mem_erase hy))

private theorem after_opening {N : ℕ} {S : List Cell} (h : IsEdgeTemplate N S) {r : ℤ}
    (hr : 1 ≤ r) (hs : r+1 < (N:ℤ)) (q : Cell) (hq : q ∈ S) :
    ¬ (∀ x ∈ S.erase q, ∀ y ∈ S.erase q, ∀ z ∈ S.erase q,
       crosses r x y → crosses r x z → y = z) := by
  intro hmatch
  have hw := h.2.2.2
  obtain ⟨n,hn⟩ : ∃ n, S.length = n+1 := Nat.exists_eq_succ_of_ne_zero (by
    intro hz; have he : S = [] := List.length_eq_zero_iff.mp hz; simp [he] at hq)
  have he : S ≠ [] := by intro he; simp [he] at hq
  have hc : connected [] ((N:ℤ),0) = false := cannot_cross hr hs (by simp)
  rw [hn] at hw
  simp only [blackWins,hc,Bool.false_eq_true,if_false,he,if_true,List.all_eq_true] at hw
  apply matching_blocks hr hs _ hmatch n (S.erase q) [] (h.1.erase q)
    (fun _ hx => hx) (by simp) (by simp) (by simp) (hw q hq)

/-- The two-row adjacency graph is the integer line: even positions lie in
the lower row and odd positions in the upper row. -/
private def vertex (r j : ℤ) : Cell := (if j%2 = 0 then r else r+1, j/2)
private def index (r : ℤ) (x : Cell) : ℤ := 2*x.2+x.1-r

private lemma index_vertex (r j : ℤ) : index r (vertex r j) = j := by
  dsimp [index,vertex]; split_ifs <;> omega

private lemma vertex_index (r : ℤ) (x : Cell) (h : x.1 = r ∨ x.1 = r+1) :
    vertex r (index r x) = x := by
  apply Prod.ext
  · dsimp [index,vertex]; split_ifs <;> omega
  · dsimp [index,vertex]; omega

private lemma cross_step {r : ℤ} {x y : Cell} (h : crosses r x y) :
    vertex r (index r y) = y ∧ (index r y = index r x - 1 ∨ index r y = index r x + 1) := by
  rcases h with ⟨hx,hy,ha⟩ | ⟨hy,hx,ha⟩
  · refine ⟨vertex_index _ _ (.inr hy), ?_⟩
    dsimp [index]; simp [adj, Prod.ext_iff] at ha; omega
  · refine ⟨vertex_index _ _ (.inl hy), ?_⟩
    dsimp [index]; simp [adj, Prod.ext_iff] at ha; omega

private def triple (r a : ℤ) (S : List Cell) : Prop :=
  vertex r a ∈ S ∧ vertex r (a+1) ∈ S ∧ vertex r (a+2) ∈ S

private lemma find_triple {N : ℕ} {S : List Cell} (ht : IsEdgeTemplate N S)
    {r : ℤ} (hr : 1 ≤ r) (hs : r+1 < (N:ℤ)) (q : Cell) (hq : q ∈ S) :
    ∃ a, triple r a (S.erase q) := by
  classical
  have h := after_opening ht hr hs q hq
  push Not at h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := h
  obtain ⟨ey,hiy⟩ := cross_step hxy
  obtain ⟨ez,hiz⟩ := cross_step hxz
  have ex := (cross_step (crosses_symm hxy)).1
  have hneq : index r y ≠ index r z := by
    intro he
    exact hyz (ey.symm.trans ((congrArg (vertex r) he).trans ez))
  refine ⟨index r x - 1, ?_⟩
  unfold triple
  rw [show index r x - 1 + 1 = index r x by omega, show index r x - 1 + 2 = index r x + 1 by omega, ex]
  rcases hiy with hl | hr' <;> rcases hiz with hl' | hr''
  · omega
  · exact ⟨hl ▸ ey.symm ▸ hy, hx, hr'' ▸ ez.symm ▸ hz⟩
  · exact ⟨hl' ▸ ez.symm ▸ hz, hx, hr' ▸ ey.symm ▸ hy⟩
  · omega

private def starts (r : ℤ) (S : List Cell) : Finset ℤ :=
  (S.map (index r)).toFinset.filter (fun j => vertex r j ∈ S ∧ vertex r (j+1) ∈ S ∧ vertex r (j+2) ∈ S)

private lemma starts_iff {r a : ℤ} {S : List Cell} : a ∈ starts r S ↔ triple r a S := by
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨vertex r a,h.1,index_vertex _ _⟩),h⟩

private lemma triple_mono {r a : ℤ} {S P : List Cell} (h : triple r a S) (hSP : ∀ z ∈ S, z ∈ P) :
    triple r a P := ⟨hSP _ h.1,hSP _ h.2.1,hSP _ h.2.2⟩

/-- Every winning carrier contains two vertex-disjoint alternating triples
across each pair of consecutive rows strictly between the edge and stone
(including the pair starting at row one). -/
theorem two_disjoint_triples {N : ℕ} {S : List Cell} (ht : IsEdgeTemplate N S)
    {r : ℤ} (hr : 1 ≤ r) (hs : r+1 < (N:ℤ)) :
    ∃ a b : ℤ, a+2 < b ∧ triple r a S ∧ triple r b S := by
  classical
  have hne : S ≠ [] := by
    rintro rfl
    have hw := ht.2.2.2
    have hc : connected [] ((N:ℤ),0) = false := cannot_cross hr hs (by simp)
    simp [blackWins,hc] at hw
  obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil S hne
  obtain ⟨j,hj⟩ := find_triple ht hr hs q hq
  have hJ : (starts r S).Nonempty :=
    ⟨j, starts_iff.mpr (triple_mono hj (fun _ hx => List.mem_of_mem_erase hx))⟩
  let b := (starts r S).max' hJ
  have hb : triple r b S := starts_iff.mp ((starts r S).max'_mem hJ)
  obtain ⟨a,ha⟩ := find_triple ht hr hs (vertex r b) hb.1
  have ha' := triple_mono ha (fun _ hx => List.mem_of_mem_erase hx)
  have hab : a ≤ b := (starts r S).le_max' a (starts_iff.mpr ha')
  refine ⟨a,b,?_,ha',hb⟩
  by_contra! hn
  have hmem : vertex r b ∈ S.erase (vertex r b) := by
    rcases (show b=a ∨ b=a+1 ∨ b=a+2 by omega) with he | he | he
    · simpa [he] using ha.1
    · simpa [he] using ha.2.1
    · simpa [he] using ha.2.2
  exact (ht.1.not_mem_erase hmem)

private theorem extend_game (s : Cell) (n : ℕ) (E A B : List Cell) (turn : Bool)
    (hE : E.Nodup) (hsub : ∀ x ∈ E, x ∈ A) (m : ℕ) (hn : n ≤ m) :
    blackWins s n E B turn = true → blackWins s m A B turn = true := by
  induction n generalizing m E A B turn with
  | zero =>
    intro h
    change connected B s = true at h
    cases m <;> simp [blackWins,h]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hnm : n ≤ m := by omega
      by_cases hconn : connected B s = true
      · simp [blackWins,hconn]
      by_cases hnil : E = []
      · simp [blackWins,hconn,hnil]
      have hA : A ≠ [] := by
        obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil E hnil
        intro he; simpa [he] using hsub x hx
      have erases (x y : Cell) (hxy : x = y ∨ y ∉ E) :
          ∀ c ∈ E.erase x, c ∈ A.erase y := by
        intro c hc
        have hcE : c ∈ E := List.mem_of_mem_erase hc
        have hne : c ≠ y := by
          rintro rfl
          rcases hxy with rfl | hn'
          · exact hE.not_mem_erase hc
          · exact hn' hcE
        simpa [List.mem_erase_of_ne hne] using hsub _ hcE
      cases turn with
      | false =>
        simp only [blackWins,hconn,hnil,hA,Bool.false_eq_true,if_false,List.any_eq_true]
        rintro ⟨x,hx,hw⟩
        exact ⟨x,hsub x hx,ih _ _ (x::B) true (hE.erase x) (erases x x (.inl rfl)) m hnm hw⟩
      | true =>
        simp only [blackWins,hconn,hnil,hA,Bool.false_eq_true,if_false,if_true,List.all_eq_true]
        intro hw y hy
        by_cases hyE : y ∈ E
        · exact ih _ _ B false (hE.erase y) (erases y y (.inl rfl)) m hnm (hw y hyE)
        · obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil E hnil
          exact ih _ _ B false (hE.erase x) (erases x y (.inr hyE)) m hnm (hw x hx)

private lemma vertex_row (r j : ℤ) : (vertex r j).1 = r ∨ (vertex r j).1 = r+1 := by
  dsimp [vertex]; split_ifs <;> simp

private lemma triple_interval {r a : ℤ} {S : List Cell} (h : triple r a S) :
    ∀ i ∈ Finset.Icc a (a+2), vertex r i ∈ S := by
  intro i hi
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
  rcases (show i=a ∨ i=a+1 ∨ i=a+2 by omega) with e | e | e
  · simpa [e] using h.1
  · simpa [e] using h.2.1
  · simpa [e] using h.2.2

/-- Each adjacent pair of intermediate rows contains at least six carrier
cells, for arbitrary (including adaptive) winning strategies. -/
theorem two_row_size {N : ℕ} {S : List Cell} (ht : IsEdgeTemplate N S)
    {r : ℤ} (hr : 1 ≤ r) (hs : r+1 < (N:ℤ)) :
    6 ≤ (S.filter (fun x => decide (x.1 = r ∨ x.1 = r+1))).length := by
  classical
  obtain ⟨a,b,hgap,ha,hb⟩ := two_disjoint_triples ht hr hs
  let A := Finset.Icc a (a+2)
  let B := Finset.Icc b (b+2)
  let F := (S.filter (fun x => decide (x.1 = r ∨ x.1 = r+1))).toFinset
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hu := (Finset.mem_Icc.mp hi).2
    have hl := (Finset.mem_Icc.mp hj).1
    omega
  have hcard : (A ∪ B).card = 6 := by
    rw [Finset.card_union_of_disjoint hdis]
    simp [A,B,Int.card_Icc]
    omega
  have inj : Function.Injective (vertex r) := fun x y h => by
    simpa [index_vertex] using congrArg (index r) h
  let embedding : ℤ ↪ Cell := ⟨vertex r,inj⟩
  have subset : (A ∪ B).map embedding ⊆ F := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hz
    have hmem : vertex r i ∈ S := (Finset.mem_union.mp hi).elim
      (fun h => triple_interval ha i h) (fun h => triple_interval hb i h)
    apply List.mem_toFinset.mpr
    exact List.mem_filter.mpr ⟨hmem,decide_eq_true (vertex_row r i)⟩
  have bound := Finset.card_le_card subset
  rw [Finset.card_map,hcard] at bound
  exact bound.trans (List.toFinset_card_le _)

private def gridLine (lo : ℤ) (len : ℕ) : List ℤ :=
  (List.range len).map (fun i : ℕ => lo + (i:ℤ))

private lemma gridLine_mem {lo x : ℤ} {len : ℕ} :
    x ∈ gridLine lo len ↔ lo ≤ x ∧ x < lo+(len:ℤ) := by
  simp only [gridLine,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; constructor <;> omega
  · rintro ⟨hl,hu⟩; exact ⟨(x-lo).toNat,by omega,by omega⟩

private lemma gridLine_nodup (lo : ℤ) (len : ℕ) : (gridLine lo len).Nodup :=
  List.nodup_range.map (f := fun i : ℕ => lo+(i:ℤ)) (fun i j h => by dsimp at h; omega)

/-- The board includes rows 1 through K and columns -K through K, with the
preplaced black stone removed. The lists are in fixed row-major order. -/
private def board (n K : ℕ) : List Cell :=
  ((gridLine 1 K).product (gridLine (-(K:ℤ)) (2*K+1))).filter (fun x => decide (x ≠ ((n:ℤ),0)))

private lemma board_mem {n K : ℕ} {x : Cell} :
    x ∈ board n K ↔ 1 ≤ x.1 ∧ x.1 ≤ (K:ℤ) ∧ -(K:ℤ) ≤ x.2 ∧ x.2 ≤ (K:ℤ) ∧ x ≠ ((n:ℤ),0) := by
  rcases x with ⟨r,c⟩
  simp [board,gridLine_mem,and_assoc]
  omega

private lemma board_nodup (n K : ℕ) : (board n K).Nodup := by
  apply List.Nodup.filter
  exact (gridLine_nodup _ _).product (gridLine_nodup _ _)

private lemma board_reaches {n K : ℕ} :
    IsEdgeTemplate n (board n K) ↔
    blackWins ((n:ℤ),0) (board n K).length (board n K) [] true = true := by
  constructor
  · exact fun h => h.2.2.2
  · exact fun h => ⟨board_nodup _ _, fun _ hx => (board_mem.mp hx).1,
      fun hx => (board_mem.mp hx).2.2.2.2 rfl, h⟩

private lemma full_board_wins {n : ℕ} {S : List Cell} (h : IsEdgeTemplate n S) :
    ∃ K ≥ n, IsEdgeTemplate n (board n K) := by
  have hbound (A : List Cell) : ∃ k : ℕ, ∀ x ∈ A, x.1 ≤ (k:ℤ) ∧ |x.2| ≤ (k:ℤ) := by
    induction A with
    | nil => exact ⟨0,by simp⟩
    | cons a A ih =>
      obtain ⟨k,hk⟩ := ih
      refine ⟨k+a.1.natAbs+a.2.natAbs,?_⟩
      intro y hy
      obtain rfl | hi := List.mem_cons.mp hy
      · push_cast
        constructor <;> linarith [le_abs_self y.1,abs_nonneg y.1,abs_nonneg y.2, (show (0:ℤ) ≤ k by positivity)]
      · obtain ⟨h1,h2⟩ := hk y hi
        push_cast
        constructor <;> linarith [abs_nonneg a.1,abs_nonneg a.2]
  obtain ⟨k,hk⟩ := hbound S
  let K := k+n
  have hsub : ∀ x ∈ S, x ∈ board n K := by
    intro x hx
    obtain ⟨h1,h2⟩ := hk x hx
    have hab := abs_le.mp h2
    apply board_mem.mpr
    refine ⟨h.2.1 x hx,?_,?_,?_,?_⟩
    · dsimp [K]; omega
    · dsimp [K]; omega
    · dsimp [K]; omega
    · intro he; exact h.2.2.1 (he ▸ hx)
  have hlen : S.length ≤ (board n K).length := (List.subperm_of_subset h.1 hsub).length_le
  exact ⟨K,by dsimp [K]; omega,board_reaches.mpr
    (extend_game _ S.length S (board n K) [] true h.1 hsub _ hlen h.2.2.2)⟩

/-- The first two rows have elementary carriers. -/
private lemma bottom_rows {m : ℕ} (hm : 1 ≤ m) (hm' : m ≤ 2) :
    ∃ S, IsEdgeTemplate m S := by
  interval_cases m
  · exact ⟨[], by refine ⟨by decide, by simp, by decide, by decide⟩⟩
  · exact ⟨[(1,0),(1,1)], by refine ⟨by decide, by simp, by decide, by decide⟩⟩

/-- It suffices to construct templates on an unbounded sequence of rows. -/
def H1 : Prop := ∀ b : ℕ, ∃ K n : ℕ, b ≤ n ∧ n ≤ K ∧
  blackWins ((n:ℤ),0) (board n K).length (board n K) [] true = true

/-- A single winning carrier at a higher row gives one on every lower row. -/
def H2 : Prop := ∀ m n : ℕ, 1 ≤ m → m ≤ n → (∃ S, IsEdgeTemplate n S) →
    ∃ P, IsEdgeTemplate m P

theorem downward_closed : H2 := by
  rintro m n hm hmn ⟨S, hnod, hrows, hseed, hwin⟩
  let s : Cell := ((n:ℤ), 0)
  let cut : ℤ := (n:ℤ) - (m:ℤ) + 1
  have hc : 1 ≤ cut := by dsimp [cut]; omega
  have hs : cut ≤ s.1 := by dsimp [cut,s]; omega
  obtain ⟨top, ht⟩ := row_bound (s::S)
  let f := lower cut top
  have inject : ∀ x ∈ s::S, ∀ y ∈ s::S, f x = f y → x = y := by
    intro x hx y hy he
    have xx := ht x hx
    have yy := ht y hy
    have hrow (z : Cell) (hz : z ∈ s::S) : 1 ≤ z.1 := by
      rcases List.mem_cons.mp hz with rfl | hz
      · dsimp [s]; omega
      · exact hrows _ hz
    have xlo := hrow x hx
    have ylo := hrow y hy
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    change x.2 = y.2 at he2
    refine Prod.ext ?_ he2
    dsimp [f, lower] at he1
    split_ifs at he1 <;> omega
  have hs' : f s = ((m:ℤ), 0) := by
    apply Prod.ext
    · dsimp [f, lower, s, cut]; split_ifs <;> omega
    · rfl
  have hin : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y :=
    fun x hx y hy => inject x (by simp [hx]) y (by simp [hy])
  refine ⟨S.map f, hnod.map_on hin, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hx' := hrows x hx
    have htop := ht s (by simp)
    dsimp [f, lower]; split_ifs <;> dsimp [s] at htop <;> omega
  · intro hy
    obtain ⟨x, hx, he⟩ := List.mem_map.mp hy
    have hxs := inject x (by simp [hx]) s (by simp) (he.trans hs'.symm)
    have hmS : s ∈ S := hxs ▸ hx
    exact hseed hmS
  · rw [List.length_map, ← hs']
    exact map_game f s (chain_lower hc hs) S.length S [] true hin hwin

theorem main : H1 → H2 → type_of% @OMA.S_mo_470376.main := by
  intro hu hd m hm
  obtain ⟨K,n,hn,_,hw⟩ := hu m
  exact hd m n hm hn ⟨board n K, board_reaches.mpr hw⟩

theorem cofinal_boards_iff : H1 ↔ type_of% @OMA.S_mo_470376.main := by
  constructor
  · exact fun h => main h downward_closed
  · intro h b
    let n := b+1
    obtain ⟨S,hS⟩ := h n (by dsimp [n]; omega)
    obtain ⟨K,hn,hW⟩ := full_board_wins hS
    exact ⟨K,n,by dsimp [n]; omega,hn,board_reaches.mp hW⟩

end OMA.R_mo_470376_R1
