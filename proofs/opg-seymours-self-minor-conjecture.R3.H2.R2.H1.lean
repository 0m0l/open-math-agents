import OMAReductions.R_opg_seymours_self_minor_conjecture_R3_H2_R2

-- Credit: @para1lel


namespace StripBalls
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V}

theorem finite_ball (conn : G.Connected) (lf : ∀ v, (G.neighborSet v).Finite) (o : V) :
    ∀ n : ℕ, {x | G.dist o x ≤ n}.Finite := by
  intro n
  induction n with
  | zero =>
    apply (Set.finite_singleton o).subset
    intro x hx
    exact (conn.dist_eq_zero_iff.mp (Nat.le_zero.mp hx)).symm
  | succ n ih =>
    apply (ih.union (ih.biUnion (fun v _ ↦ lf v))).subset
    intro x hx
    by_cases h : G.dist o x ≤ n
    · exact Or.inl h
    · have hd : G.dist o x = n+1 := by change G.dist o x ≤ n+1 at hx; omega
      obtain ⟨p,hp⟩ := conn.exists_walk_length_eq_dist x o
      rw [G.dist_comm, hd] at hp
      cases p with
      | nil => simp at hp
      | @cons _ y _ he p =>
        have hl : p.length = n := by simpa only [Walk.length_cons, Nat.add_right_cancel_iff] using hp
        apply Or.inr
        apply Set.mem_iUnion₂.mpr
        exact ⟨y,by rw [Set.mem_ofPred_eq,G.dist_comm]; exact (dist_le p).trans hl.le, he.symm⟩

theorem band (o : V) (x y : V) (h : G.Adj x y) :
    G.dist o x ≤ G.dist o y + 1 ∧ G.dist o y ≤ G.dist o x + 1 := by
  rcases h.diff_dist_adj (u := o) with he | he | he <;> omega

end StripBalls

namespace StripSaturation

theorem eventually_saturates {V I : Type*} [Fintype I] (lev : V → ℕ) (r : I → ℕ → V)
    (hfinite : ∀ n, {x | lev x ≤ n}.Finite)
    (hinj : Function.Injective (fun p : I × ℕ => r p.1 p.2))
    (hstep : ∀ i n, lev (r i (n + 1)) ≤ lev (r i n) + 1)
    (hcard : ∃ N, ∀ n ≥ N, {x | lev x = n}.ncard ≤ Fintype.card I) :
    ∃ N, ∃ b : I → ℕ, ∀ n,
      (∀ i, lev (r i (b i + n)) = N + n) ∧
      (∀ x, lev x = N + n → ∃ i, r i (b i + n) = x) := by
  classical
  obtain ⟨N₀, hN₀⟩ := hcard
  let N := max N₀ (Finset.univ.sup fun i => lev (r i 0))
  have hstart (i : I) : lev (r i 0) ≤ N :=
    (Finset.le_sup (f := fun i => lev (r i 0)) (Finset.mem_univ i)).trans (le_max_right ..)
  have unbounded (i : I) (m : ℕ) : ∃ k, m ≤ lev (r i k) := by
    by_contra! h
    let sublevel : Set V := {x | lev x ≤ m}
    have : Finite sublevel := (hfinite m).to_subtype
    let intoSublevel (k : ℕ) : sublevel := ⟨r i k, (h k).le⟩
    have : Finite ℕ := Finite.of_injective intoSublevel fun k l e =>
      congrArg Prod.snd (@hinj (i, k) (i, l) (congrArg Subtype.val e))
    exact Infinite.not_finite this
  let first (i : I) (n : ℕ) := Nat.find (unbounded i (N + n))
  have first_ge (i : I) (n : ℕ) : N + n ≤ lev (r i (first i n)) :=
    Nat.find_spec (unbounded i (N + n))
  have before_first (i : I) (n k : ℕ) (hk : k < first i n) : lev (r i k) < N + n :=
    lt_of_not_ge (Nat.find_min (unbounded i (N + n)) hk)
  have first_at (i : I) (n : ℕ) : lev (r i (first i n)) = N + n := by
    apply le_antisymm _ (first_ge i n)
    cases h : first i n with
    | zero => exact (hstart i).trans (Nat.le_add_right N n)
    | succ k =>
      have hprev := before_first i n k (h ▸ Nat.lt_succ_self k)
      have hnext := hstep i k
      omega
  have covers (n : ℕ) : Set.range (fun i => r i (first i n)) = {x | lev x = N + n} := by
    have hinjAt : Function.Injective (fun i => r i (first i n)) := fun i j e =>
      congrArg Prod.fst (@hinj (i, first i n) (j, first j n) e)
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ ((hfinite (N + n)).subset ?_)
    · rintro x ⟨i, rfl⟩
      exact first_at i n
    · rw [Set.ncard_range_of_injective hinjAt, Nat.card_eq_fintype_card]
      exact hN₀ _ ((le_max_left ..).trans (Nat.le_add_right N n))
    · exact fun _ hx => Eq.le hx
  have unique_hit (i : I) (n k : ℕ) (hk : lev (r i k) = N + n) : k = first i n := by
    obtain ⟨j, hj⟩ := (covers n).symm.subset hk
    have e : (j, first j n) = (i, k) := hinj hj
    have hji : j = i := congrArg Prod.fst e
    subst j
    exact (congrArg Prod.snd e).symm
  have first_succ (i : I) (n : ℕ) : first i (n + 1) = first i n + 1 := by
    have hpos : first i (n + 1) ≠ 0 := by
      intro h
      have hnext := first_at i (n + 1)
      rw [h] at hnext
      have hi := hstart i
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hprev := before_first i (n + 1) k (hk ▸ Nat.lt_succ_self k)
    have hnext := first_at i (n + 1)
    rw [hk] at hnext
    change lev (r i (k + 1)) = N + (n + 1) at hnext
    have hstepk := hstep i k
    have heq := unique_hit i n k (by omega)
    omega
  have first_add (i : I) (n : ℕ) : first i n = first i 0 + n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [first_succ, ih, Nat.add_assoc]
  refine ⟨N, fun i => first i 0, fun n => ⟨?_, ?_⟩⟩
  · intro i
    rw [← first_add]
    exact first_at i n
  · intro x hx
    obtain ⟨i, hi⟩ := (covers n).symm.subset hx
    exact ⟨i, (first_add i n) ▸ hi⟩

end StripSaturation

/-! # Encoding arbitrary horizontal, incoming, and core edges of a strip -/

namespace StripPatterns
variable {C I : Type*}

abbrev Vertex (C I : Type*) := C ⊕ (ℕ × I)

def color (G : SimpleGraph (Vertex C I)) (n : ℕ) : Set (I × I) × Set (I × I) × Set (C × I) :=
  ( {p | G.Adj (.inr (n,p.1)) (.inr (n,p.2))},
    {p | G.Adj (.inr (n-1,p.1)) (.inr (n,p.2))},
    {p | G.Adj (.inl p.1) (.inr (n,p.2))} )

theorem lift_edges {G : SimpleGraph (Vertex C I)} {f : ℕ → ℕ} (hf : StrictMono f)
    (hcolor : ∀ n, color G (f n) = color G n)
    (band : ∀ n m i j, G.Adj (.inr (n,i)) (.inr (m,j)) → n ≤ m+1 ∧ m ≤ n+1)
    (B : Vertex C I → Set (Vertex C I)) (core : ∀ c, Sum.inl c ∈ B (.inl c))
    (rail : ∀ n i j, f n ≤ j → j < f (n+1) → Sum.inr (j,i) ∈ B (.inr (n,i))) :
    ∀ u v, G.Adj u v → ∃ x ∈ B u, ∃ y ∈ B v, G.Adj x y := by
  have head (n : ℕ) (i : I) := rail n i (f n) le_rfl (hf (Nat.lt_succ_self n))
  have coreEdge (c : C) (n : ℕ) (i : I) (h : G.Adj (.inl c) (.inr (n,i))) :
      G.Adj (.inl c) (.inr (f n,i)) :=
    (Set.ext_iff.mp (congrArg (fun p ↦ p.2.2) (hcolor n)) (c,i)).mpr h
  have cross (n : ℕ) (i j : I) (h : G.Adj (.inr (n,i)) (.inr (n+1,j))) :
      ∃ x ∈ B (.inr (n,i)), ∃ y ∈ B (.inr (n+1,j)), G.Adj x y := by
    have hlt : f n < f (n+1) := hf (Nat.lt_succ_self n)
    refine ⟨.inr (f (n+1)-1,i),rail n i _ (by omega) (by omega),_,head (n+1) j,?_⟩
    exact (Set.ext_iff.mp (congrArg (fun p ↦ p.2.1) (hcolor (n+1))) (i,j)).mpr (by simpa [color] using h)
  rintro (c | ⟨n,i⟩) (d | ⟨m,j⟩) h
  · exact ⟨_,core c,_,core d,h⟩
  · exact ⟨_,core c,_,head m j,coreEdge c m j h⟩
  · exact ⟨_,head n i,_,core d,(coreEdge d n i h.symm).symm⟩
  · obtain ⟨hl,hr⟩ := band n m i j h
    rcases lt_trichotomy n m with hn | rfl | hm
    · obtain rfl : m = n+1 := by omega
      exact cross n i j h
    · exact ⟨_,head n i,_,head n j,(Set.ext_iff.mp (congrArg Prod.fst (hcolor n)) (i,j)).mpr h⟩
    · obtain rfl : n = m+1 := by omega
      obtain ⟨y,hy,x,hx,he⟩ := cross m j i h.symm
      exact ⟨x,hx,y,hy,he.symm⟩

end StripPatterns

namespace StripInterpolation

theorem delay {T : Type*} [Finite T] (color : ℕ → T) (gap : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ f 0 = 0 ∧ (∀ n, color (f n) = color n) ∧
      (∀ᶠ n in Filter.atTop, f n + gap n < f (n + 1)) := by
  classical
  let := Fintype.ofFinite T
  have fiber (t : T) : ∃ cutoff : ℕ, ∀ n ≥ cutoff, color n = t →
      ∀ bound : ℕ, ∃ m, bound < m ∧ color m = t := by
    by_cases h : ∀ bound : ℕ, ∃ m, bound < m ∧ color m = t
    · exact ⟨0, fun _ _ _ => h⟩
    · obtain ⟨bound, hbound⟩ := not_forall.mp h
      refine ⟨bound + 1, ?_⟩
      intro n hn hcolor
      exact (hbound ⟨n, by omega, hcolor⟩).elim
  choose cutoff hcutoff using fiber
  let N := Finset.univ.sup cutoff
  have far (n : ℕ) (hn : N ≤ n) (bound : ℕ) :
      ∃ m, bound < m ∧ color m = color n := by
    have hle : cutoff (color n) ≤ N := Finset.le_sup (Finset.mem_univ (color n))
    exact hcutoff (color n) n (hle.trans hn) rfl bound
  choose next hnext using far
  let f : ℕ → ℕ := Nat.rec 0 fun n a =>
    if h : N ≤ n then next (n + 1) (h.trans (Nat.le_succ n)) (a + gap n) else a + 1
  have hstep (n : ℕ) : f (n + 1) =
      if h : N ≤ n then next (n + 1) (h.trans (Nat.le_succ n)) (f n + gap n)
      else f n + 1 := rfl
  have hprefix (n : ℕ) (hn : n ≤ N) : f n = n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hstep, dif_neg (by omega), ih (by omega)]
  have hgap (n : ℕ) (hn : N ≤ n) : f n + gap n < f (n + 1) := by
    rw [hstep, dif_pos hn]
    exact (hnext (n + 1) (hn.trans (Nat.le_succ n)) (f n + gap n)).1
  refine ⟨f, strictMono_nat_of_lt_succ ?_, rfl, ?_, Filter.eventually_atTop.2 ⟨N, hgap⟩⟩
  · intro n
    by_cases hn : N ≤ n
    · exact (Nat.le_add_right _ _).trans_lt (hgap n hn)
    · rw [hstep, dif_neg hn]
      exact Nat.lt_succ_self _
  · intro n
    cases n with
    | zero => rfl
    | succ n =>
      by_cases hn : N ≤ n
      · rw [hstep, dif_pos hn]
        exact (hnext (n + 1) (hn.trans (Nat.le_succ n)) (f n + gap n)).2
      · rw [hprefix (n + 1) (by omega)]

end StripInterpolation

namespace StripIntervals

open OMA.S_opg_seymours_self_minor_conjecture

abbrev V (C I : Type*) := C ⊕ (ℕ × I)

variable {C I : Type*} {f : ℕ → ℕ} {G : SimpleGraph (V C I)}

def branch (f : ℕ → ℕ) : V C I → Set (V C I)
  | .inl c => {Sum.inl c}
  | .inr (n, i) => {x | match x with
    | .inl _ => False
    | .inr (j, k) => k = i ∧ f n ≤ j ∧ j < f (n + 1)}

@[simp] theorem mem_branch_inl {x : V C I} {c : C} :
    x ∈ branch f (.inl c) ↔ x = .inl c := by
  rfl

@[simp] theorem inl_notMem_branch_inr {c : C} {n : ℕ} {i : I} :
    Sum.inl c ∉ branch f (.inr (n, i)) := by
  intro h
  exact h

@[simp] theorem mem_branch_inr {n j : ℕ} {i k : I} :
    Sum.inr (j, k) ∈ branch (C := C) f (.inr (n, i)) ↔
      k = i ∧ f n ≤ j ∧ j < f (n + 1) := by
  rfl

theorem branch_pairwise_disjoint (hf : StrictMono f) :
    Pairwise (fun u v : V C I => Disjoint (branch f u) (branch f v)) := by
  intro u v huv
  apply Set.disjoint_left.mpr
  intro x hu hv
  apply huv
  rcases u with c | ⟨n, i⟩
  · rw [mem_branch_inl.mp hu] at hv
    rcases v with d | ⟨m, k⟩
    · exact mem_branch_inl.mp hv
    · exact (inl_notMem_branch_inr hv).elim
  · rcases v with c | ⟨m, k⟩
    · rw [mem_branch_inl.mp hv] at hu
      exact (inl_notMem_branch_inr hu).elim
    · rcases x with c | ⟨j, l⟩
      · exact (inl_notMem_branch_inr hu).elim
      · obtain ⟨hli, hn, hnextn⟩ := mem_branch_inr.mp hu
        obtain ⟨hlk, hm, hnextm⟩ := mem_branch_inr.mp hv
        have hnm : n = m := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact (not_lt_of_ge ((hf.monotone (Nat.succ_le_of_lt hlt)).trans hm)) hnextn
          · exact (not_lt_of_ge ((hf.monotone (Nat.succ_le_of_lt hgt)).trans hn)) hnextm
        subst m
        rw [← hli, ← hlk]

theorem branch_connected (hf : StrictMono f)
    (hrail : ∀ n i, G.Adj (.inr (n, i)) (.inr (n + 1, i))) (v : V C I) :
    (G.induce (branch f v)).Connected := by
  rw [SimpleGraph.connected_iff]
  rcases v with c | ⟨n, i⟩
  · refine ⟨?_, ⟨⟨.inl c, mem_branch_inl.mpr rfl⟩⟩⟩
    intro x y
    have hxy : x = y :=
      Subtype.ext ((mem_branch_inl.mp x.property).trans (mem_branch_inl.mp y.property).symm)
    rw [hxy]
  · let vertex (j : ℕ) (hj : f n ≤ j) (hj' : j < f (n + 1)) :
        branch (C := C) f (.inr (n, i)) := ⟨.inr (j, i), mem_branch_inr.mpr ⟨rfl, hj, hj'⟩⟩
    let start := vertex (f n) le_rfl (hf (Nat.lt_succ_self n))
    have from_start (j : ℕ) (hj : f n ≤ j) (hj' : j < f (n + 1)) :
        (G.induce (branch f (.inr (n, i)))).Reachable start (vertex j hj hj') := by
      induction j, hj using Nat.le_induction with
      | base => exact SimpleGraph.Reachable.refl _
      | succ j hj ih =>
        refine (ih (Nat.lt_of_succ_lt hj')).trans (SimpleGraph.Adj.reachable ?_)
        exact SimpleGraph.induce_adj.mpr (hrail j i)
    have reachable (x : branch (C := C) f (.inr (n, i))) :
        (G.induce (branch f (.inr (n, i)))).Reachable start x := by
      rcases x with ⟨c | ⟨j, k⟩, hx⟩
      · exact (inl_notMem_branch_inr hx).elim
      · obtain ⟨rfl, hj, hj'⟩ := mem_branch_inr.mp hx
        exact from_start j hj hj'
    exact ⟨fun x y => (reachable x).symm.trans (reachable y), ⟨start⟩⟩

theorem branch_proper [Nonempty I] (hskip : ∃ n, f n + 1 < f (n + 1)) :
    IsProperModel G (branch f) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨n, hn⟩ := hskip
  refine Or.inr (Or.inl ⟨.inr (n, i), .inr (f n, i), ?_, .inr (f n + 1, i), ?_, ?_⟩)
  · exact mem_branch_inr.mpr ⟨rfl, le_rfl, (Nat.lt_succ_self _).trans hn⟩
  · exact mem_branch_inr.mpr ⟨rfl, Nat.le_succ _, hn⟩
  · simp

end StripIntervals

/-! # Nonperiodic strips with arbitrary edges in a finite core -/

open Filter OMA.S_opg_seymours_self_minor_conjecture StripIntervals StripPatterns
namespace StripMinor
variable {C I : Type*} [Nonempty I] {G : SimpleGraph (Vertex C I)}

theorem of_finite_patterns (hc : (Set.range (color G)).Finite)
    (vertical : ∀ n i, G.Adj (.inr (n,i)) (.inr (n+1,i)))
    (band : ∀ n m i j, G.Adj (.inr (n,i)) (.inr (m,j)) → n ≤ m+1 ∧ m ≤ n+1)
    (gap : ℕ → ℕ) : ∃ f : ℕ → ℕ, StrictMono f ∧ f 0 = 0 ∧
      (∀ᶠ n in atTop, f n + gap n < f (n+1)) ∧ IsSelfMinorModel G (branch f) ∧ IsProperModel G (branch f) := by
  have := hc.to_subtype
  let c (n : ℕ) : Set.range (color G) := ⟨_,n,rfl⟩
  obtain ⟨f,hf,h0,hc',hg⟩ := StripInterpolation.delay c (fun n ↦ max 1 (gap n))
  have hcolor (n : ℕ) : color G (f n) = color G n := congrArg Subtype.val (hc' n)
  refine ⟨f,hf,h0,hg.mono (fun n h ↦ (Nat.add_le_add_left (le_max_right _ _) _).trans_lt h),⟨branch_connected hf vertical,
    branch_pairwise_disjoint hf,lift_edges hf hcolor band _ (fun _ ↦ rfl) (fun _ _ _ h h' ↦ ⟨rfl,h,h'⟩)⟩,
    branch_proper ?_⟩
  obtain ⟨n,hn⟩ := hg.exists
  exact ⟨n,(Nat.add_le_add_left (le_max_left _ _) _).trans_lt hn⟩

theorem finite_strip [Finite C] [Finite I]
    (vertical : ∀ n i, G.Adj (.inr (n,i)) (.inr (n+1,i)))
    (band : ∀ n m i j, G.Adj (.inr (n,i)) (.inr (m,j)) → n ≤ m+1 ∧ m ≤ n+1) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  obtain ⟨f,_,_,_,hm,hp⟩ := of_finite_patterns (Set.toFinite _) vertical band id
  exact ⟨branch f,hm,hp⟩

end StripMinor

open OMA.S_opg_seymours_self_minor_conjecture

namespace StripTransport

theorem of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {B : V → Set V} (hB : IsSelfMinorModel G B)
    (hproper : IsProperModel G B) :
    IsSelfMinorModel H (fun w ↦ e '' B (e.symm w)) ∧
      IsProperModel H (fun w ↦ e '' B (e.symm w)) := by
  obtain ⟨hconn, hdisjoint, hedge⟩ := hB
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro w
      exact (e.induce e.injective.injOn.bijOn_image).connected_iff.mp (hconn (e.symm w))
    · intro u v huv
      exact Set.disjoint_image_of_injective e.injective (hdisjoint (e.symm.injective.ne huv))
    · intro u v huv
      obtain ⟨x, hx, y, hy, hxy⟩ := hedge _ _ (e.symm.map_rel_iff.mpr huv)
      exact ⟨e x, Set.mem_image_of_mem _ hx, e y, Set.mem_image_of_mem _ hy,
        e.map_rel_iff.mpr hxy⟩
  · rcases hproper with ⟨w, hw⟩ | ⟨v, hv⟩ | ⟨u, v, x, y, huv, hnonadj, hx, hy, hxy⟩
    · refine Or.inl ⟨e w, ?_⟩
      intro v hv
      exact hw (e.symm v) (e.injective.mem_set_image.mp hv)
    · refine Or.inr (Or.inl ⟨e v, ?_⟩)
      simpa only [RelIso.symm_apply_apply] using hv.image e.injective
    · refine Or.inr (Or.inr ⟨e u, e v, e x, e y, e.injective.ne huv,
        fun ha ↦ hnonadj (e.map_rel_iff.mp ha), ?_, ?_, e.map_rel_iff.mpr hxy⟩)
      · simpa only [RelIso.symm_apply_apply] using Set.mem_image_of_mem e hx
      · simpa only [RelIso.symm_apply_apply] using Set.mem_image_of_mem e hy

theorem of_levels {V I : Type*} [Finite I] [Nonempty I] (G : SimpleGraph V)
    (lev : V → ℕ) (N : ℕ) (R : I → ℕ → V)
    (hcore : {x | lev x < N}.Finite)
    (hlevel : ∀ i n, lev (R i n) = N + n)
    (hrail : Function.Injective (fun p : I × ℕ ↦ R p.1 p.2))
    (hcover : ∀ n x, lev x = N + n → ∃ i, R i n = x)
    (hvertical : ∀ i n, G.Adj (R i n) (R i (n + 1)))
    (hband : ∀ x y, G.Adj x y → lev x ≤ lev y + 1 ∧ lev y ≤ lev x + 1) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  classical
  let C := {x : V // lev x < N}
  let : Finite C := hcore.to_subtype
  let toVertex : StripPatterns.Vertex C I → V
    | .inl c => c.val
    | .inr (n, i) => R i n
  have hinj : Function.Injective toVertex := by
    intro a b hab
    cases a with
    | inl c =>
      cases b with
      | inl d => exact congrArg Sum.inl (Subtype.ext hab)
      | inr p =>
        have heq : lev c.val = lev (R p.2 p.1) := congrArg lev hab
        rw [hlevel] at heq
        have hc := c.property
        omega
    | inr p =>
      cases b with
      | inl c =>
        have heq : lev (R p.2 p.1) = lev c.val := congrArg lev hab
        rw [hlevel] at heq
        have hc := c.property
        omega
      | inr q =>
        have hpq : p.swap = q.swap := hrail hab
        exact congrArg Sum.inr (congrArg Prod.swap hpq)
  have hsurj : Function.Surjective toVertex := by
    intro x
    by_cases hx : lev x < N
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · obtain ⟨i, hi⟩ := hcover (lev x - N) x (Nat.add_sub_of_le (Nat.le_of_not_gt hx)).symm
      exact ⟨.inr (lev x - N, i), hi⟩
  let e := Equiv.ofBijective toVertex ⟨hinj, hsurj⟩
  let H := G.comap e
  let iso : H ≃g G := ⟨e, Iff.rfl⟩
  have vertical (n : ℕ) (i : I) : H.Adj (.inr (n, i)) (.inr (n + 1, i)) := hvertical i n
  have band (n m : ℕ) (i j : I) (h : H.Adj (.inr (n, i)) (.inr (m, j))) :
      n ≤ m + 1 ∧ m ≤ n + 1 := by
    have hb := hband (R i n) (R j m) h
    rw [hlevel, hlevel] at hb
    omega
  obtain ⟨B, hB, hproper⟩ := StripMinor.finite_strip vertical band
  exact ⟨_, of_iso iso hB hproper⟩

end StripTransport

/-! # Self-minors when disjoint rays saturate the eventual sphere width -/

open OMA.S_opg_seymours_self_minor_conjecture
namespace StripSpheres

theorem of_sphere_width {V I : Type*} [Fintype I] [Nonempty I] (G : SimpleGraph V)
    (conn : G.Connected) (lf : ∀ v, (G.neighborSet v).Finite) (o : V) (r : I → ℕ → V)
    (hinj : Function.Injective (fun p : I × ℕ ↦ r p.1 p.2))
    (hpath : ∀ i n, G.Adj (r i n) (r i (n+1)))
    (hwidth : ∃ N, ∀ n ≥ N, {x | G.dist o x = n}.ncard ≤ Fintype.card I) :
    ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B := by
  have finiteBall := StripBalls.finite_ball conn lf o
  have hband := StripBalls.band (G := G) o
  obtain ⟨N,b,h⟩ := StripSaturation.eventually_saturates _ r finiteBall hinj
    (fun i n ↦ (hband _ _ (hpath i n)).2) hwidth
  apply StripTransport.of_levels G (G.dist o) N (fun i n ↦ r i (b i+n))
    ((finiteBall N).subset fun x hx ↦ Nat.le_of_lt hx) (fun i n ↦ (h n).1 i) _ (fun n ↦ (h n).2)
    (fun i n ↦ hpath i (b i+n)) hband
  rintro ⟨i,n⟩ ⟨j,m⟩ he
  have hpair : (i,b i+n) = (j,b j+m) := hinj he
  obtain rfl : i = j := congrArg Prod.fst hpair
  exact Prod.ext rfl (Nat.add_left_cancel (congrArg Prod.snd hpair))

theorem counterexample_spheres {V I : Type*} [Fintype I] [Nonempty I] (G : SimpleGraph V)
    (conn : G.Connected) (lf : ∀ v, (G.neighborSet v).Finite) (o : V) (r : I → ℕ → V)
    (hinj : Function.Injective (fun p : I × ℕ ↦ r p.1 p.2))
    (hpath : ∀ i n, G.Adj (r i n) (r i (n+1)))
    (hnone : ¬ ∃ B, IsSelfMinorModel G B ∧ IsProperModel G B) :
    ∀ N, ∃ n ≥ N, Fintype.card I < {x | G.dist o x = n}.ncard := by
  by_contra! h
  exact hnone (of_sphere_width G conn lf o r hinj hpath h)

end StripSpheres

theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R3_H2_R2.H1 := by
  intro V G conn lf o w hw r hi hv hcard
  have : Nonempty (Fin w) := ⟨⟨0,hw⟩⟩
  exact StripSpheres.of_sphere_width G conn lf o r hi hv (by simpa using hcard)
