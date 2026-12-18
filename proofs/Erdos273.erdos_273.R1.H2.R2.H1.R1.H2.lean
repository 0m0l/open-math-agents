import OMAReductions.R_Erdos273_erdos_273_R1_H2_R2_H1_R1

/- Berge's bicolouring theorem. The induction on retained columns follows
the proof of (83.4) in Schrijver, Combinatorial Optimization, Section 83.2,
as suggested by Ethant35 in the parent reduction. At each stage the rows
of trace size two define a bipartite graph. Use a maximal connected set
with a neighbour outside it to find a removable vertex, then extend the
colouring of the remaining columns to that vertex. -/

open Finset SimpleGraph
open scoped Classical
noncomputable section
namespace BergeColour

def Balanced (F : Finset (Finset ℕ)) : Prop :=
  ∀ G ⊆ F, ∀ U : Finset ℕ, G.card = U.card →
    (∀ e ∈ G, (e ∩ U).card = 2) →
    (∀ d ∈ U, (G.filter fun e => d ∈ e).card = 2) → Even U.card

def pairs (F : Finset (Finset ℕ)) (A : Finset ℕ) : SimpleGraph ℕ where
  Adj x y := x ≠ y ∧ ∃ e ∈ F, e ∩ A = {x,y}
  symm := by
    constructor
    intro x y
    rintro ⟨h,e,he,hp⟩
    exact ⟨h.symm,e,he, by rw [hp, pair_comm]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem mem_left {F : Finset (Finset ℕ)} {A : Finset ℕ} {u v : ℕ} (h : (pairs F A).Adj u v) :
    u ∈ A := by
  obtain ⟨_,e,_,he⟩ := h
  exact (mem_inter.mp (show u ∈ e ∩ A by simp [he])).2


/-- Repetition before the final step splits an odd loop into two shorter loops. -/
private theorem shortLoop_unique {G : SimpleGraph ℕ} {v : ℕ} (w : G.Walk v v)
    (ho : ¬ Even w.length)
    (hs : ∀ u (y : G.Walk u u), y.length < w.length → Even y.length)
    {i j : ℕ} (hij : i < j) (hj : j < w.length) : w.getVert i ≠ w.getVert j := by
  intro he
  have ha : ((w.drop i).take (j-i)).length = j-i := by
    rw [Walk.take_length, Walk.drop_length]
    exact inf_eq_left.mpr (by omega)
  have he' : (w.drop i).getVert (j-i) = w.getVert i := by
    rw [Walk.drop_getVert,Nat.add_sub_of_le hij.le,he]
  let a := ((w.drop i).take (j-i)).copy rfl he'
  let b := (w.take i).append ((w.drop j).copy he.symm rfl)
  have hla : a.length = j-i := by unfold a; rw [Walk.length_copy, ha]
  have hlb : b.length = i+(w.length-j) := by
    unfold b
    rw [Walk.length_append, Walk.length_copy, Walk.drop_length, Walk.take_length,
      inf_eq_left.mpr (show i ≤ w.length by omega)]
  have heven := (hs _ a (by omega)).add (hs _ b (by omega))
  rw [show a.length + b.length = w.length by omega] at heven
  exact ho heven

private theorem shortOddLoop (G : SimpleGraph ℕ) (h : ¬ G.Colorable 2) :
    ∃ (v : ℕ) (w : G.Walk v v), ¬ Even w.length ∧
      ∀ u (y : G.Walk u u), y.length < w.length → Even y.length := by
  rw [two_colorable_iff_forall_loop_even] at h
  have ex : ∃ n : ℕ, ∃ (v : ℕ) (w : G.Walk v v), w.length = n ∧ ¬ Even n := by
    obtain ⟨v,hv⟩ := not_forall.mp h
    obtain ⟨w,hw⟩ := not_forall.mp hv
    exact ⟨w.length,v,w,rfl,hw⟩
  obtain ⟨v,w,hw,ho⟩ := Nat.find_spec ex
  refine ⟨v,w,hw.symm ▸ ho,?_⟩
  intro u y hy
  by_contra hn
  exact Nat.find_min ex (hy.trans_eq hw) ⟨u,y,rfl,hn⟩

/-- Orient a shortest odd closed walk. Its successor map is injective on
its vertices and has no two-cycle. -/
theorem oddCycle (G : SimpleGraph ℕ) (h : ¬ G.Colorable 2) :
    ∃ (U : Finset ℕ) (s : ℕ → ℕ), ¬ Even U.card ∧ (∀ x ∈ U, s x ∈ U) ∧
      (∀ x ∈ U, G.Adj x (s x)) ∧ (∀ x ∈ U, s (s x) ≠ x) ∧ Set.InjOn s (↑U : Set ℕ) := by
  obtain ⟨v,w,ho,hs⟩ := shortOddLoop G h
  have h0 : w.length ≠ 0 := by intro hl; exact ho (by rw [hl]; exact ⟨0,rfl⟩)
  have h1 : w.length ≠ 1 := by
    intro hl
    have e := w.adj_getVert_succ (i := 0) (by omega)
    rw [w.getVert_zero, show 0+1 = w.length from hl.symm,w.getVert_length] at e
    exact e.ne rfl
  have h2 : w.length ≠ 2 := by intro hl; exact ho (by rw [hl]; exact ⟨1,rfl⟩)
  have hl : 3 ≤ w.length := by omega
  have hinj {i j : ℕ} (hi : i < w.length) (hj : j < w.length)
      (he : w.getVert i = w.getVert j) : i = j := by
    rcases lt_trichotomy i j with hij|hij|hij
    · exact (shortLoop_unique w ho hs hij hj he).elim
    · exact hij
    · exact (shortLoop_unique w ho hs hij hi he.symm).elim
  let U := (range w.length).image w.getVert
  have hcard : U.card = w.length := by
    unfold U
    rw [card_image_of_injOn,card_range]
    exact fun i hi j hj => hinj (mem_range.mp hi) (mem_range.mp hj)
  have repr (x : ℕ) (hx : x ∈ U) : ∃ i < w.length, w.getVert i = x := by
    obtain ⟨i,hi,he⟩ := mem_image.mp hx
    exact ⟨i,mem_range.mp hi,he⟩
  let idx (x : ℕ) := if hx : x ∈ U then (repr x hx).choose else 0
  have mem (i : ℕ) (hi : i < w.length) : w.getVert i ∈ U :=
    mem_image_of_mem _ (mem_range.mpr hi)
  have index (i : ℕ) (hi : i < w.length) : idx (w.getVert i) = i := by
    unfold idx
    rw [dif_pos (mem i hi)]
    obtain ⟨hj,he⟩ := (repr _ (mem i hi)).choose_spec
    exact hinj hj hi he
  let nextIdx (i : ℕ) := if i+1 < w.length then i+1 else 0
  have hn (i : ℕ) : nextIdx i < w.length := by unfold nextIdx; split <;> omega
  let s (x : ℕ) := w.getVert (nextIdx (idx x))
  have hs' (i : ℕ) (hi : i < w.length) : s (w.getVert i) = w.getVert (nextIdx i) := by
    unfold s
    rw [index i hi]
  refine ⟨U,s,by rwa [hcard],?_,?_,?_,?_⟩
  · intro x hx
    exact mem _ (hn _)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := repr x hx
    rw [hs' i hi]
    have hadj := w.adj_getVert_succ hi
    unfold nextIdx
    split
    · exact hadj
    · rw [show i+1 = w.length by omega,w.getVert_length] at hadj
      rwa [w.getVert_zero]
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := repr x hx
    rw [hs' i hi,hs' _ (hn i)]
    intro he
    have hh := hinj (hn _) hi he
    unfold nextIdx at hh
    split_ifs at hh <;> omega
  · intro x hx y hy he
    obtain ⟨i,hi,rfl⟩ := repr x hx
    obtain ⟨j,hj,rfl⟩ := repr y hy
    rw [hs' i hi,hs' j hj] at he
    have hh := hinj (hn _) (hn _) he
    apply congrArg w.getVert
    unfold nextIdx at hh
    split_ifs at hh <;> omega


/-- The two-element traces have a bipartite graph. An odd cycle would
give a square submatrix of odd order with row and column sums two. -/
theorem bipartite (F : Finset (Finset ℕ)) (A : Finset ℕ) (h : Balanced F) :
    ∃ g : ℕ → Bool, ∀ x y, (pairs F A).Adj x y → g x ≠ g y := by
  suffices hc : (pairs F A).Colorable 2 by
    let c : (pairs F A).Coloring Bool := hc.toColoring (by simp)
    exact ⟨c,fun _ _ hxy => c.valid hxy⟩
  by_contra hn
  obtain ⟨U,s,ho,hs,hadj,ht,hi⟩ := oddCycle _ hn
  have ha : U ⊆ A := fun x hx => mem_left (hadj x hx)
  have ex (x : ℕ) (hx : x ∈ U) : ∃ e : Finset ℕ, e ∈ F ∧ e ∩ A = {x, s x} := by
    obtain ⟨_,e,he,hp⟩ := hadj x hx
    exact ⟨e,he,hp⟩
  choose! r hr using ex
  have trace (x : ℕ) (hx : x ∈ U) : r x ∩ U = {x, s x} := by
    calc
      _ = (r x ∩ A) ∩ U := by rw [inter_assoc, inter_eq_right.mpr ha]
      _ = _ := by
        rw [(hr x hx).2, inter_eq_left]
        exact insert_subset hx (singleton_subset_iff.mpr (hs x hx))
  have incid (d : ℕ) (hd : d ∈ U) (x : ℕ) (hx : x ∈ U) :
      d ∈ r x ↔ d = x ∨ d = s x := by
    have hh := congrArg (fun e : Finset ℕ => d ∈ e) (trace x hx)
    simpa [hd] using iff_of_eq hh
  have inj : Set.InjOn r (↑U : Set ℕ) := by
    intro x hx y hy he
    by_contra hne
    have he1 : x = s y := ((incid x hx y hy).mp (by
      rw [← he]; exact (incid x hx x hx).mpr (Or.inl rfl))).resolve_left hne
    have he2 : y = s x := ((incid y hy x hx).mp (by
      rw [he]; exact (incid y hy y hy).mpr (Or.inl rfl))).resolve_left (Ne.symm hne)
    exact ht x hx (by rw [← he2, ← he1])
  have sur : U.image s = U :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hs) (card_image_of_injOn hi).ge
  apply ho
  refine h (U.image r) (image_subset_iff.mpr (fun x hx => (hr x hx).1)) U
    (card_image_of_injOn inj) ?_ ?_
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    rw [trace x hx]
    exact card_pair (hadj x hx).ne
  · intro d hd
    obtain ⟨a,ha',had⟩ := mem_image.mp (show d ∈ U.image s by rwa [sur])
    have hne : r d ≠ r a := by
      intro he
      exact (hadj a ha').ne ((inj hd ha' he).symm.trans had.symm)
    have col : ((U.image r).filter fun e => d ∈ e) = {r d, r a} := by
      ext e
      rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨he,hd'⟩
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        rcases (incid d hd x hx).mp hd' with hdx | hsx
        · exact Or.inl (congrArg r hdx.symm)
        · exact Or.inr (congrArg r (hi hx ha' (hsx.symm.trans had.symm)))
      · rintro (rfl | rfl)
        · exact ⟨mem_image_of_mem _ hd,(incid d hd d hd).mpr (Or.inl rfl)⟩
        · exact ⟨mem_image_of_mem _ ha',(incid d hd a ha').mpr (Or.inr had.symm)⟩
    rw [col]
    exact card_pair hne

private theorem bool_compare : ∀ a b c d : Bool,
    a ≠ b → c ≠ d → (a = c ↔ b = d) := by decide

private theorem bool_same : ∀ a b c d : Bool,
    (a = c ↔ b = d) → c = d → a = b := by decide

/-- Grow a connected set while keeping an adjacent vertex outside it.
At a maximal such set, every neighbour of that vertex lies inside. -/
theorem removable (F : Finset (Finset ℕ)) (A : Finset ℕ) (ha : A.Nonempty)
    (g : ℕ → Bool) (hg : ∀ x y, (pairs F A).Adj x y → g x ≠ g y) :
    ∃ u ∈ A, ∀ f : ℕ → Bool,
      (∀ x y, x ≠ u → y ≠ u → (pairs F A).Adj x y → f x ≠ f y) →
      ∀ x y, (pairs F A).Adj u x → (pairs F A).Adj u y → f x = f y := by
  let G := pairs F A
  let linked (B : Finset ℕ) := ∀ h : ℕ → Prop,
    (∀ x ∈ B, ∀ y ∈ B, G.Adj x y → (h x ↔ h y)) →
    ∃ q : Prop, ∀ x ∈ B, h x ↔ q
  let S := A.powerset.filter fun B => linked B ∧
    ∃ u ∈ A, u ∉ B ∧ (B.Nonempty → ∃ x ∈ B, G.Adj u x)
  have hs : S.Nonempty := by
    obtain ⟨a,ha⟩ := ha
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_, a, ha, ?_, ?_⟩⟩
    · exact fun _ _ => ⟨True, by simp⟩
    · simp
    · simp
  obtain ⟨B,hB,hmax⟩ := Finset.exists_max_image S Finset.card hs
  obtain ⟨hsub,hlink,u,hu,hout,hattach⟩ := mem_filter.mp hB
  have hBA := mem_powerset.mp hsub
  have hstep : linked (insert u B) := by
    intro h hh
    obtain ⟨q,hq⟩ := hlink h (fun x hx y hy => hh x (mem_insert_of_mem hx) y
      (mem_insert_of_mem hy))
    refine ⟨h u, ?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    obtain ⟨v,hv,hv'⟩ := hattach ⟨x,hx⟩
    exact (hq x hx).trans ((hq v hv).symm.trans
      (hh v (mem_insert_of_mem hv) u (mem_insert_self _ _) hv'.symm))
  have hall (x : ℕ) (hx : G.Adj u x) : x ∈ B := by
    by_contra hn
    have hh : insert u B ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu hBA), hstep,
        x, mem_left hx.symm, ?_, fun _ => ⟨u,mem_insert_self _ _,hx.symm⟩⟩
      exact fun he => (mem_insert.mp he).elim hx.ne.symm hn
    have hcard := hmax (insert u B) hh
    rw [card_insert_of_notMem hout] at hcard
    omega
  refine ⟨u,hu,?_⟩
  intro f hf x y hx hy
  have hne (z : ℕ) (hz : z ∈ B) : z ≠ u := fun h => hout (h ▸ hz)
  obtain ⟨q,hq⟩ := hlink (fun z => f z = g z) (fun v hv w hw he =>
    bool_compare _ _ _ _ (hf v w (hne v hv) (hne w hw) he) (hg v w he))
  have hxy : g x = g y := by
    have h₁ := hg u x hx
    have h₂ := hg u y hy
    exact bool_same _ _ _ _ (iff_of_false h₁.symm h₂.symm) rfl
  exact bool_same _ _ _ _ ((hq x (hall x hx)).trans (hq y (hall y hy)).symm) hxy



/-- The finite recolouring induction from Schrijver, (83.4). Remove a vertex
whose neighbours are forced to share a colour, and give it the other one.
An edge with at least two remaining vertices already meets both colours. -/
private theorem colour_finite (F : Finset (Finset ℕ)) (h : Balanced F) (A : Finset ℕ) :
    ∃ f : ℕ → Bool, ∀ e ∈ F, ∀ x ∈ e ∩ A, ∀ y ∈ e ∩ A, x ≠ y →
      ∀ t : Bool, ∃ z ∈ e ∩ A, f z = t := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨g,hg⟩ := bipartite F A h
      obtain ⟨u,hu,rem⟩ := removable F A ha g hg
      obtain ⟨f,hf⟩ := ih (A.erase u) (erase_ssubset hu)
      have proper : ∀ x y, x ≠ u → y ≠ u → (pairs F A).Adj x y → f x ≠ f y := by
        intro x y xu yu adj eq
        obtain ⟨ne,e,he,pair⟩ := adj
        have hx : x ∈ e ∩ A := by simp [pair]
        have hy : y ∈ e ∩ A := by simp [pair]
        obtain ⟨z,hz,hcol⟩ := hf e he x
          (mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_erase.mpr ⟨xu,(mem_inter.mp hx).2⟩⟩) y
          (mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_erase.mpr ⟨yu,(mem_inter.mp hy).2⟩⟩) ne (!f y)
        have hz' : z ∈ e ∩ A :=
          mem_inter.mpr ⟨(mem_inter.mp hz).1,(mem_erase.mp (mem_inter.mp hz).2).2⟩
        rw [pair,mem_insert,mem_singleton] at hz'
        rcases hz' with rfl | rfl
        · simp [eq] at hcol
        · simp at hcol
      have same := rem f proper
      obtain ⟨c,hc⟩ : ∃ c : Bool, ∀ v, (pairs F A).Adj u v → f v = c := by
        by_cases hit : ∃ v, (pairs F A).Adj u v
        · obtain ⟨v,hv⟩ := hit
          exact ⟨f v,fun x hx => same x v hx hv⟩
        · exact ⟨false,fun x hx => (hit ⟨x,hx⟩).elim⟩
      refine ⟨fun z => if z = u then !c else f z, ?_⟩
      intro e he x hx y hy ne t
      have keep {v : ℕ} (h : v ∈ e ∩ A) (hn : v ≠ u) : v ∈ e ∩ A.erase u :=
        mem_inter.mpr ⟨(mem_inter.mp h).1,mem_erase.mpr ⟨hn,(mem_inter.mp h).2⟩⟩
      by_cases many : ∃ a ∈ e ∩ A.erase u, ∃ b ∈ e ∩ A.erase u, a ≠ b
      · obtain ⟨a,ha',b,hb,ab⟩ := many
        obtain ⟨z,hz,hcol⟩ := hf e he a ha' b hb ab t
        obtain ⟨ze,za⟩ := mem_inter.mp hz
        obtain ⟨zu,zA⟩ := mem_erase.mp za
        exact ⟨z,mem_inter.mpr ⟨ze,zA⟩,by simp [zu,hcol]⟩
      · have ue : u ∈ e ∩ A := by
          by_contra miss
          exact many ⟨x,keep hx (by rintro rfl; contradiction),
            y,keep hy (by rintro rfl; contradiction),ne⟩
        obtain ⟨v,hv,vu⟩ : ∃ v ∈ e ∩ A, v ≠ u := by
          by_cases xu : x = u
          · exact ⟨y,hy,by rw [←xu]; exact ne.symm⟩
          · exact ⟨x,hx,xu⟩
        have pair : e ∩ A = {u,v} := by
          ext z
          rw [mem_insert,mem_singleton]
          constructor
          · intro hz
            by_cases zu : z = u
            · exact Or.inl zu
            · exact Or.inr (Classical.byContradiction fun zv => many ⟨z,keep hz zu,v,keep hv vu,zv⟩)
          · rintro (rfl | rfl)
            · exact ue
            · exact hv
        have hvc := hc v ⟨vu.symm,e,he,pair⟩
        by_cases tc : t = c
        · exact ⟨v,hv,by simp [vu,hvc,tc]⟩
        · have other : (!c) = t := (show ∀ x y : Bool, x ≠ y → (!y) = x by decide) t c tc
          exact ⟨u,ue,by simp [other]⟩
    · exact ⟨fun _ => false, fun e _ x hx => (ha ⟨x,(mem_inter.mp hx).2⟩).elim⟩

theorem colour (F : Finset (Finset ℕ)) (h : Balanced F) (V : Set ℕ) :
    ∃ f : ℕ → Bool, ∀ e ∈ F, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → x ∈ V → y ∈ V →
      ∀ t : Bool, ∃ z ∈ e, z ∈ V ∧ f z = t := by
  let A := (F.biUnion id).filter (· ∈ V)
  obtain ⟨f,hf⟩ := colour_finite F h A
  refine ⟨f,?_⟩
  intro e he x hx y hy ne xv yv t
  have inside {a : ℕ} (ha : a ∈ e) (av : a ∈ V) : a ∈ e ∩ A :=
    mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_biUnion.mpr ⟨e,he,ha⟩,av⟩⟩
  obtain ⟨z,hz,hcol⟩ := hf e he x (inside hx xv) y (inside hy yv) ne t
  exact ⟨z,(mem_inter.mp hz).1,(mem_filter.mp (mem_inter.mp hz).2).2,hcol⟩

end BergeColour
end

theorem OMA.solution : OMA.R_Erdos273_erdos_273_R1_H2_R2_H1_R1.H2 :=
  BergeColour.colour
