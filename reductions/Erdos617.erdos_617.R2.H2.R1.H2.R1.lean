import OMAReductions.R_Erdos617_erdos_617_R2_H2_R1

/-! # Independent set extension on a deficient color class -/

-- Reduction Erdos617.erdos_617.R2.H2.R1.H2.R1 of step Erdos617.erdos_617.R2.H2.R1.H2
-- Credit: @kumagi

namespace OMA.R_Erdos617_erdos_617_R2_H2_R1_H2_R1

open Finset

/- Fix a deficient star color k after excluding solutions in the other colors.
Write A for its non-neighbors. Budget s means we seek s+1 independent vertices.
Initially s = r-1. An independent set with a small closed neighborhood or a
monochromatic r-clique can be removed, lowering s without decreasing |A|-rs.
In the second problem the smaller set U retains a lifting certificate for
all independent sets of size at most s+1, including the empty set. -/

/-- Intact case. Every nonempty independent set expands by a factor strictly
greater than r, and there are no monochromatic r-cliques in A. -/
def H1 : Prop :=
  ∀ r : ℕ, Even r → 4 ≤ r → ∀ (B : Type) [Fintype B] [DecidableEq B],
    Fintype.card B = r^2 → ∀ cb : Sym2 B → Fin r,
    (∀ S : Finset B, S.card = r+1 → ∀ k : Fin r,
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ cb s(u,w) = k) →
    (∀ (k : Fin r) (E : Finset B), (∀ a b d, a ∉ E → b ∉ E → d ∉ E →
        (a = b ∨ cb s(a,b) = k) → (b = d ∨ cb s(b,d) = k) →
        a = d ∨ cb s(a,d) = k) →
      r-1 ≤ (E.card+1).choose 2) →
    ∀ (label : B → Fin r) (k : Fin r), (univ.filter fun x => label x = k).card < r →
    (∀ j : Fin r, j ≠ k → ∀ S : Finset B, S.card = r → (∀ x ∈ S, label x ≠ j) →
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ cb s(u,w) = j) →
    let A := univ.filter fun x => label x ≠ k
    let free := fun (S : Finset B) => ∀ u ∈ S, ∀ w ∈ S, u ≠ w → cb s(u,w) ≠ k
    let expands := fun (U : Finset B) => ∀ I : Finset B, I ⊆ U → I.Nonempty → free I →
      r * I.card < (U.filter fun v => ∃ i ∈ I, v = i ∨ cb s(v,i) = k).card
    let noClique := fun (U : Finset B) => ∀ C : Finset B, C ⊆ U → C.card = r →
      ∃ u ∈ C, ∃ w ∈ C, u ≠ w ∧ cb s(u,w) ≠ k
    expands A → noClique A → ∃ S : Finset B, S ⊆ A ∧ free S ∧ S.card = r

/-- Proper core. When the core itself cannot supply s+1 independent
vertices, seek a solution using at least r-s vertices outside it. -/
def H2 : Prop :=
  ∀ r : ℕ, Even r → 4 ≤ r → ∀ (B : Type) [Fintype B] [DecidableEq B],
    Fintype.card B = r^2 → ∀ cb : Sym2 B → Fin r,
    (∀ S : Finset B, S.card = r+1 → ∀ k : Fin r,
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ cb s(u,w) = k) →
    (∀ (k : Fin r) (E : Finset B), (∀ a b d, a ∉ E → b ∉ E → d ∉ E →
        (a = b ∨ cb s(a,b) = k) → (b = d ∨ cb s(b,d) = k) →
        a = d ∨ cb s(a,d) = k) →
      r-1 ≤ (E.card+1).choose 2) →
    ∀ (label : B → Fin r) (k : Fin r), (univ.filter fun x => label x = k).card < r →
    (∀ j : Fin r, j ≠ k → ∀ S : Finset B, S.card = r → (∀ x ∈ S, label x ≠ j) →
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ cb s(u,w) = j) →
    let A := univ.filter fun x => label x ≠ k
    let free := fun (S : Finset B) => ∀ u ∈ S, ∀ w ∈ S, u ≠ w → cb s(u,w) ≠ k
    let expands := fun (U : Finset B) => ∀ I : Finset B, I ⊆ U → I.Nonempty → free I →
      r * I.card < (U.filter fun v => ∃ i ∈ I, v = i ∨ cb s(v,i) = k).card
    let noClique := fun (U : Finset B) => ∀ C : Finset B, C ⊆ U → C.card = r →
      ∃ u ∈ C, ∃ w ∈ C, u ≠ w ∧ cb s(u,w) ≠ k
    let lifts := fun (s : ℕ) (U : Finset B) => ∀ S : Finset B, S ⊆ U → free S → S.card ≤ s+1 →
      ∃ T : Finset B, T ⊆ A ∧ free T ∧ T ∩ U = S ∧ T.card + s = S.card + (r-1)
    ∀ (s : ℕ) (U : Finset B), 2 ≤ s → s < r-1 → U ⊆ A →
      A.card + r*s ≤ U.card + r*(r-1) → expands U → noClique U → lifts s U →
      (∀ S : Finset B, S ⊆ U → free S → S.card ≤ s) →
      ∃ T : Finset B, T ⊆ A ∧ free T ∧ T.card = r ∧ r-s ≤ (T \ U).card

variable {r : ℕ} {B : Type} [DecidableEq B]

/-- An external vertex uses at most one edge of color k into a full k-clique. -/
lemma contact (cb : Sym2 B → Fin r) (bal : ∀ S : Finset B, S.card = r+1 → ∀ k : Fin r,
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ cb s(u,w) = k)
    (k : Fin r) (C : Finset B) (hc : C.card = r)
    (cl : ∀ u ∈ C, ∀ w ∈ C, u ≠ w → cb s(u,w) = k)
    {x : B} (hx : x ∉ C) : (C.filter fun y => cb s(x,y) = k).card ≤ 1 := by
  classical
  let D := C.filter fun y => cb s(x,y) ≠ k
  have sub : univ.erase k ⊆ D.image (fun y => cb s(x,y)) := by
    intro j hj
    have ne := (mem_erase.mp hj).1
    obtain ⟨u, hu, w, hw, huw, e⟩ :=
      bal (insert x C) (by rw [card_insert_of_notMem hx, hc]) j
    rcases mem_insert.mp hu with rfl | huc <;> rcases mem_insert.mp hw with rfl | hwc
    · exact (huw rfl).elim
    · exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hwc, e ▸ ne⟩, e⟩
    · rw [Sym2.eq_swap] at e
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨huc, e ▸ ne⟩, e⟩
    · exact (ne (e.symm.trans (cl u huc w hwc huw))).elim
  have h := (card_le_card sub).trans card_image_le
  rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin] at h
  have eq := card_filter_add_card_filter_not (s := C) (fun y => cb s(x,y) = k)
  change r-1 ≤ (C.filter fun y => ¬ cb s(x,y) = k).card at h
  omega

lemma free_union (cb : Sym2 B → Fin r) (k : Fin r) (S I : Finset B)
    (hs : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → cb s(u,w) ≠ k)
    (hi : ∀ u ∈ I, ∀ w ∈ I, u ≠ w → cb s(u,w) ≠ k)
    (cross : ∀ u ∈ S, ∀ w ∈ I, cb s(u,w) ≠ k) :
    ∀ u ∈ S ∪ I, ∀ w ∈ S ∪ I, u ≠ w → cb s(u,w) ≠ k := by
  intro u hu w hw ne
  rcases mem_union.mp hu with a|a <;> rcases mem_union.mp hw with b|b
  · exact hs _ a _ b ne
  · exact cross _ a _ b
  · rw [Sym2.eq_swap]
    exact cross _ b _ a
  · exact hi _ a _ b ne

lemma clique_lift (cb : Sym2 B → Fin r) (bal : ∀ S : Finset B, S.card = r+1 → ∀ k : Fin r,
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ cb s(u,w) = k)
    (k : Fin r) (C : Finset B) (hc : C.card = r)
    (cl : ∀ u ∈ C, ∀ w ∈ C, u ≠ w → cb s(u,w) = k)
    (S : Finset B) (dis : Disjoint S C) (hs : S.card < r) :
    ∃ y ∈ C, ∀ x ∈ S, cb s(x,y) ≠ k := by
  classical
  let N (x : B) := C.filter fun y => cb s(x,y) = k
  have small : (S.biUnion N).card < C.card := by
    calc
      _ ≤ ∑ x ∈ S, (N x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ S, 1 := sum_le_sum fun x hx =>
        contact cb bal k C hc cl (disjoint_left.mp dis hx)
      _ < _ := by simpa [hc]
  obtain ⟨y, hy, hn⟩ := exists_mem_notMem_of_card_lt_card small
  exact ⟨y, hy, fun x hx e => hn (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hy, e⟩⟩)⟩

/-- Choose the smallest budget preserving lifting and the initial surplus.
The last parameter excludes solutions already found in the original set. -/
lemma core (hr : 4 ≤ r) (cb : Sym2 B → Fin r) (bal : ∀ S : Finset B, S.card = r+1 → ∀ k : Fin r,
      ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ cb s(u,w) = k)
    (k : Fin r) (A : Finset B) (ha : r*(r-1) < A.card) :
    let free := fun (S : Finset B) => ∀ u ∈ S, ∀ w ∈ S, u ≠ w → cb s(u,w) ≠ k
    let expands := fun (U : Finset B) => ∀ I : Finset B, I ⊆ U → I.Nonempty → free I →
      r * I.card < (U.filter fun v => ∃ i ∈ I, v = i ∨ cb s(v,i) = k).card
    let noClique := fun (U : Finset B) => ∀ C : Finset B, C ⊆ U → C.card = r →
      ∃ u ∈ C, ∃ w ∈ C, u ≠ w ∧ cb s(u,w) ≠ k
    let lifts := fun (s : ℕ) (U : Finset B) => ∀ S : Finset B, S ⊆ U → free S → S.card ≤ s+1 →
      ∃ T : Finset B, T ⊆ A ∧ free T ∧ T ∩ U = S ∧ T.card + s = S.card + (r-1)
    (∀ T : Finset B, T ⊆ A → free T → T.card ≤ r-1) →
    ∃ (s : ℕ) (U : Finset B), 2 ≤ s ∧ s ≤ r-1 ∧ U ⊆ A ∧
      A.card + r*s ≤ U.card + r*(r-1) ∧ expands U ∧ noClique U ∧ lifts s U := by
  classical
  intro free expands noClique lifts bad
  let P (s : ℕ) := ∃ U : Finset B, U ⊆ A ∧ A.card + r*s ≤ U.card + r*(r-1) ∧ lifts s U
  have init : P (r-1) := ⟨A, Subset.rfl, le_rfl,
    fun S hS hf _ => ⟨S, hS, hf, inter_eq_left.mpr hS, rfl⟩⟩
  have ex : ∃ s, P s := ⟨_, init⟩
  let s := Nat.find ex
  have hs : s ≤ r-1 := Nat.find_min' ex init
  obtain ⟨U, hu, size, liftU⟩ := (show P s from Nat.find_spec ex)
  have surplus : r*s < U.card := by omega
  have bound (S : Finset B) (hS : S ⊆ U) (hf : free S) : S.card ≤ s := by
    by_contra! hgt
    obtain ⟨Z, hz, he⟩ := exists_subset_card_eq (show s+1 ≤ S.card by omega)
    have hfree : free Z := fun u a w b => hf u (hz a) w (hz b)
    obtain ⟨T, hT, ht, _, eq⟩ := liftU Z (Subset.trans hz hS) hfree he.le
    have := bad T hT ht
    omega
  have spos : 1 ≤ s := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by omega)
    simpa using bound {x} (singleton_subset_iff.mpr hx) (by simp [free])
  have room : r < U.card := lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left r spos) surplus
  have nc : noClique U := by
    intro C csub hc
    by_contra! cl
    apply Nat.find_min ex (show s-1 < s by omega)
    refine ⟨U \ C, Subset.trans sdiff_subset hu, ?_, ?_⟩
    · rw [card_sdiff_of_subset csub, hc, Nat.mul_sub, mul_one]
      have hmul : r ≤ r*s := by simpa using Nat.mul_le_mul_left r spos
      omega
    intro S hS hf hcard
    have dis : Disjoint S C := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hS h)).2
    obtain ⟨y, hy, cross⟩ := clique_lift cb bal k C hc cl S dis (by omega)
    have hne : y ∉ S := fun h => disjoint_left.mp dis h hy
    have hi : free (S ∪ {y}) :=
      free_union cb k S {y} hf (by simp) (by simpa using cross)
    have hsub : S ∪ {y} ⊆ U :=
      union_subset (Subset.trans hS sdiff_subset) (singleton_subset_iff.mpr (csub hy))
    have eq : (S ∪ {y}).card = S.card + 1 := by simp [hne]
    obtain ⟨T,hT,ht,ss,e⟩ := liftU _ hsub hi (by omega)
    refine ⟨T,hT,ht,?_,by omega⟩
    ext x
    have he := Finset.ext_iff.mp ss x
    simp only [mem_inter, mem_sdiff, mem_union, mem_singleton] at he ⊢
    have hh : x ∈ S → x ∈ U ∧ x ∉ C := fun h => mem_sdiff.mp (hS h)
    grind
  have two : 2 ≤ s := by
    obtain ⟨C,hc,eq⟩ := exists_subset_card_eq room.le
    obtain ⟨u,hu',w,hw,ne,e⟩ := nc C hc eq
    have hpair : free {u,w} := by
      intro a ha b hb hn
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      · contradiction
      · exact e
      · rw [Sym2.eq_swap]; exact e
      · contradiction
    simpa [ne] using bound {u,w} (insert_subset (hc hu') (singleton_subset_iff.mpr (hc hw))) hpair
  refine ⟨s,U,two,hs,hu,size,?_,nc,liftU⟩
  intro I isub ine indep
  let D := U.filter fun v => ∃ i ∈ I, v = i ∨ cb s(v,i) = k
  by_contra! small
  change D.card ≤ r * I.card at small
  have ic := bound I isub indep
  have ip := card_pos.mpr ine
  apply Nat.find_min ex (show s-I.card < s by omega)
  have dsub : D ⊆ U := filter_subset _ _
  refine ⟨U \ D, Subset.trans sdiff_subset hu, ?_, ?_⟩
  · rw [card_sdiff_of_subset dsub, Nat.mul_sub]
    have := Nat.mul_le_mul_left r ic
    omega
  intro S hS hf hcard
  have good (x : B) (hx : x ∈ S) (i : B) (hi : i ∈ I) : ¬ (x = i ∨ cb s(x,i) = k) :=
    fun e => (mem_sdiff.mp (hS hx)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hS hx)).1,i,hi,e⟩)
  have dis : Disjoint S I := disjoint_left.mpr fun x hx hi => good x hx x hi (Or.inl rfl)
  have hf' : free (S ∪ I) := free_union cb k S I hf indep fun x hx i hi e =>
    good x hx i hi (Or.inr e)
  have eq := card_union_of_disjoint dis
  obtain ⟨T,hT,ht,ss,e⟩ := liftU _ (union_subset (Subset.trans hS sdiff_subset) isub) hf' (by omega)
  refine ⟨T,hT,ht,?_,by omega⟩
  ext x
  have he := Finset.ext_iff.mp ss x
  simp only [mem_inter, mem_sdiff, mem_union] at he ⊢
  have hh : x ∈ S → x ∈ U ∧ x ∉ D := fun h => mem_sdiff.mp (hS h)
  have hii : x ∈ I → x ∈ D := fun h => mem_filter.mpr ⟨isub h,x,h,Or.inl rfl⟩
  tauto

theorem main : H1 → H2 → OMA.R_Erdos617_erdos_617_R2_H2_R1.H2 := by
  classical
  intro intact proper r he hr B _ _ hb cb bal gap label small
  obtain ⟨k, hk⟩ := small
  let A := univ.filter fun x => label x ≠ k
  let free := fun (S : Finset B) => ∀ u ∈ S, ∀ w ∈ S, u ≠ w → cb s(u,w) ≠ k
  have ha : r*(r-1) < A.card := by
    have eq := card_filter_add_card_filter_not (s := (univ : Finset B)) (fun x => label x = k)
    rw [card_univ, hb, pow_two] at eq
    change r * (r-1) < (univ.filter fun x => ¬label x = k).card
    rw [Nat.mul_sub,mul_one]
    have hrr : r ≤ r*r := by simpa using Nat.mul_le_mul_left r (show 1 ≤ r by omega)
    omega
  by_contra bad
  have rest (j : Fin r) (_ : j ≠ k) (S : Finset B) (sz : S.card = r)
      (avoid : ∀ x ∈ S, label x ≠ j) : ∃ u ∈ S, ∃ w ∈ S, u ≠ w ∧ cb s(u,w) = j := by
    by_contra! h
    exact bad ⟨S,j,sz,h,avoid⟩
  have no (T : Finset B) (hT : T ⊆ A) (ht : free T) : T.card ≤ r-1 := by
    by_contra! gt
    obtain ⟨S,hS,eq⟩ := exists_subset_card_eq (show r ≤ T.card by omega)
    exact bad ⟨S,k,eq,fun u a w b => ht u (hS a) w (hS b),
      fun _ h => (mem_filter.mp (hT (hS h))).2⟩
  obtain ⟨s,U,lo,hi,sub,size,hx,nc,up⟩ := core hr cb bal k A ha no
  rcases hi.eq_or_lt with e|e
  · subst s
    have eq : U = A := eq_of_subset_of_card_le sub (by omega)
    subst U
    obtain ⟨S,ss,hf,hc⟩ := intact r he hr B hb cb bal gap label k hk rest hx nc
    have := no S ss hf
    omega
  · have bound (S : Finset B) (ss : S ⊆ U) (hf : free S) : S.card ≤ s := by
      by_contra! gt
      obtain ⟨Z,hz,eq⟩ := exists_subset_card_eq (show s+1 ≤ S.card by omega)
      obtain ⟨T,hT,ht,_,et⟩ := up Z (Subset.trans hz ss)
        (fun u a w b => hf u (hz a) w (hz b)) eq.le
      have := no T hT ht
      omega
    obtain ⟨T,hT,ht,eq,_⟩ := proper r he hr B hb cb bal gap label k hk rest
      s U lo e sub size hx nc up bound
    have := no T hT ht
    omega

end OMA.R_Erdos617_erdos_617_R2_H2_R1_H2_R1
