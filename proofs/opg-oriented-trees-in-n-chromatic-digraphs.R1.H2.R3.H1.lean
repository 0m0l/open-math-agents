import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R3
import Mathlib.Tactic.FinCases

/-!
BURR-P01. Opposite signs on the two sides of a double star, @rafajero.
Credit: @Air-crypto, PR #175414, blob 74ac4c5556b4d187dd491e4c7be7987bcd1bfc43,
for the list colouring, degree summation and disjoint choice arguments.
The same-sign hypotheses in that reduction are not assumed here.
-/
namespace BurrExchange
open Finset SimpleGraph
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical
section listColor

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {p : ℕ} (hp : 0 < p) (lists : V → Finset (Fin p))

include hp in
private theorem listColor (S : Finset V)
    (hsmall : ∀ U ⊆ S, U.Nonempty →
        ∃ v ∈ U, (U.filter (G.Adj v)).card < (lists v).card) :
    ∃ c : V → Fin p, (∀ v ∈ S, c v ∈ lists v) ∧
      ∀ v ∈ S, ∀ w ∈ S, G.Adj v w → c v ≠ c w := by
  revert hsmall
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hsmall
    by_cases hS : S.Nonempty
    · obtain ⟨v, hv, hvsmall⟩ := hsmall S Subset.rfl hS
      let R := S.erase v
      have hRS : R ⊆ S := erase_subset _ _
      obtain ⟨c, hc, hproper⟩ := ih R (erase_ssubset hv)
        (fun U hU hne => hsmall U (hU.trans hRS) hne)
      let used := (R.filter (G.Adj v)).image c
      have hused : used.card < (lists v).card :=
        (card_image_le.trans (card_le_card (filter_subset_filter _ hRS))).trans_lt hvsmall
      obtain ⟨a, ha, haven⟩ := exists_mem_notMem_of_card_lt_card hused
      refine ⟨fun w => if w = v then a else c w, ?_, ?_⟩
      · intro w hw
        by_cases hwv : w = v
        · simp [hwv, ha]
        · simpa [hwv] using hc w (mem_erase.mpr ⟨hwv, hw⟩)
      · intro x hx y hy hxy
        by_cases hxv : x = v <;> by_cases hyv : y = v
        · subst x
          subst y
          exact (G.irrefl hxy).elim
        · subst x
          have hyR : y ∈ R := mem_erase.mpr ⟨hyv, hy⟩
          have hax : a ≠ c y := fun h => haven (mem_image.mpr
            ⟨y, mem_filter.mpr ⟨hyR, hxy⟩, h.symm⟩)
          simpa [hyv] using hax
        · subst y
          have hxR : x ∈ R := mem_erase.mpr ⟨hxv, hx⟩
          have hax : c x ≠ a := fun h => haven (mem_image.mpr
            ⟨x, mem_filter.mpr ⟨hxR, hxy.symm⟩, h⟩)
          simpa [hxv] using hax
        · simpa [hxv, hyv] using hproper x (mem_erase.mpr ⟨hxv, hx⟩)
            y (mem_erase.mpr ⟨hyv, hy⟩) hxy
    · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
      subst S
      exact ⟨fun _ => ⟨0, hp⟩, by simp, by simp⟩

end listColor

section oriented

variable {V : Type*} [Fintype V] [DecidableEq V]
  (A : V → V → Prop) [DecidableRel A] (orient : ∀ v w, A v w → ¬ A w v)

private def out (A : V → V → Prop) [DecidableRel A] (S : Finset V) (v : V) : Finset V :=
  S.filter (A v)

omit [Fintype V] in
include orient in
private theorem sum_degrees (S : Finset V) :
    ∑ v ∈ S, (S.filter (fun w => (SimpleGraph.fromRel A).Adj v w)).card =
      2 * ∑ v ∈ S, (out A S v).card := by
  have hlocal (v : V) :
      (S.filter (fun w => (SimpleGraph.fromRel A).Adj v w)).card =
        (out A S v).card + (S.filter fun w => A w v).card := by
    have hEq : S.filter (fun w => (SimpleGraph.fromRel A).Adj v w) =
        out A S v ∪ S.filter (fun w => A w v) := by
      ext w
      simp only [out, mem_filter, mem_union, SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨hw, -, h⟩
        exact h.elim (fun h => Or.inl ⟨hw,h⟩) (fun h => Or.inr ⟨hw,h⟩)
      · rintro (⟨hw, h⟩ | ⟨hw, h⟩)
        · exact ⟨hw, fun e => (orient v w h) (e ▸ h), Or.inl h⟩
        · exact ⟨hw, fun e => (orient w v h) (e ▸ h), Or.inr h⟩
    rw [hEq, card_union_of_disjoint]
    refine disjoint_left.mpr (fun w h₁ h₂ => ?_)
    exact orient v w (mem_filter.mp h₁).2 (mem_filter.mp h₂).2
  simp_rw [hlocal]
  rw [sum_add_distrib, two_mul]
  congr 1
  classical
  simp only [out, card_filter]
  exact sum_comm.trans (by rfl)


end oriented

theorem allocate {V : Type} [DecidableEq V] (L R : Finset V) {r s : ℕ}
    (hL : r ≤ L.card) (hR : s ≤ R.card) (hUnion : r+s ≤ (L ∪ R).card) :
    ∃ X ⊆ L, ∃ Y ⊆ R, X.card = r ∧ Y.card = s ∧ Disjoint X Y := by
  have hchoose : ∃ X ⊆ L, X.card = r ∧ s ≤ (R \ X).card := by
    by_cases hdis : r ≤ (L \ R).card
    · obtain ⟨X, hX, hc⟩ := exists_subset_card_eq hdis
      refine ⟨X, hX.trans sdiff_subset, hc, ?_⟩
      have hRsub : R ⊆ R \ X := by
        intro x hx
        exact mem_sdiff.mpr ⟨hx, fun h => (mem_sdiff.mp (hX h)).2 hx⟩
      exact hR.trans (card_le_card hRsub)
    · have ht : r - (L \ R).card ≤ (L ∩ R).card := by
        have h := card_sdiff_add_card_inter L R
        omega
      obtain ⟨W, hW, hc⟩ := exists_subset_card_eq ht
      have hdisjoint : Disjoint (L \ R) W := disjoint_left.mpr
        (fun x hx hxW => (mem_sdiff.mp hx).2 (mem_inter.mp (hW hxW)).2)
      have hWsub : W ⊆ R := fun _ hx => (mem_inter.mp (hW hx)).2
      refine ⟨(L \ R) ∪ W, union_subset sdiff_subset (fun _ hx => (mem_inter.mp (hW hx)).1),
        by rw [card_union_of_disjoint hdisjoint, hc]; omega, ?_⟩
      have he : R \ ((L \ R) ∪ W) = R \ W := by
        ext x
        simp
        grind
      rw [he, card_sdiff_of_subset hWsub, hc]
      have h := card_sdiff_add_card L R
      omega
  obtain ⟨X, hXL, hX, hXR⟩ := hchoose
  obtain ⟨Y, hY, hc⟩ := exists_subset_card_eq hXR
  exact ⟨X,hXL,Y,hY.trans sdiff_subset,hX,hc,
    disjoint_left.mpr (fun _ ht hyt => (mem_sdiff.mp (hY hyt)).2 ht)⟩

variable {V : Type} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
  (orient : ∀ x y, A x y → ¬ A y x)

private def inc (S : Finset V) (v : V) := S.filter fun w => A w v

private def colours (S : Finset V) (p : ℕ) :=
  ∃ f : V → Fin p, ∀ x ∈ S, ∀ y ∈ S, A x y → f x ≠ f y

include orient in
private theorem core {p : ℕ} (hp : 0 < p)
    (chi : ((p+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    ∃ S : Finset V, S.Nonempty ∧ ¬ colours A S p ∧
      ∀ x ∈ S, p ≤ (inc A S x).card + (out A S x).card := by
  classical
  have no : ¬ colours A univ p := by
    rintro ⟨f,h⟩
    have c : (fromRel A).Colorable p := by
      refine ⟨Coloring.mk f ?_⟩
      intro i j e
      rcases ((fromRel_adj _ _ _).mp e).2 with e|e
      · exact h i (mem_univ _) j (mem_univ _) e
      · exact (h j (mem_univ _) i (mem_univ _) e).symm
    have hnat : p+1 ≤ p := by exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr c)
    omega
  let F := univ.filter (fun S : Finset V => ¬ colours A S p)
  obtain ⟨S,hS,least⟩ := F.exists_min_image Finset.card
    ⟨univ,mem_filter.mpr ⟨mem_univ _,no⟩⟩
  have bad := (mem_filter.mp hS).2
  refine ⟨S,?_,bad,?_⟩
  · by_contra h
    exact bad ⟨fun _ => ⟨0,hp⟩,fun i hi => (h ⟨i,hi⟩).elim⟩
  intro x hx
  by_contra! low
  have smaller : colours A (S.erase x) p := by
    by_contra h
    exact (not_le_of_gt (card_erase_lt_of_mem hx)) (least _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  obtain ⟨f,hf⟩ := smaller
  let used := (inc A S x ∪ out A S x).image f
  have lt : used.card < (univ : Finset (Fin p)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (card_image_le.trans (card_union_le _ _)) low
  obtain ⟨a,_,fresh⟩ := exists_mem_notMem_of_card_lt_card lt
  apply bad
  refine ⟨fun y => if y = x then a else f y,?_⟩
  intro i hi j hj e
  by_cases h : i = x
  · subst i
    by_cases h' : j = x
    · subst j
      exact (orient _ _ e e).elim
    simp only [if_neg h']
    exact fun eq => fresh (mem_image.mpr ⟨j,mem_union.mpr (.inr (mem_filter.mpr ⟨hj,e⟩)),eq.symm⟩)
  simp only [if_neg h]
  by_cases h' : j = x
  · subst j
    rw [if_pos rfl]
    exact fun eq => fresh (mem_image.mpr ⟨i,mem_union.mpr (.inl (mem_filter.mpr ⟨hi,e⟩)),eq⟩)
  rw [if_neg h']
  exact hf i (mem_erase.mpr ⟨h,hi⟩) j (mem_erase.mpr ⟨h',hj⟩) e

omit [Fintype V] in
include orient in
private theorem lowOut {S : Finset V} {r : ℕ} (hr : 0 < r)
    (small : ∀ v ∈ S, (out A S v).card < r) : colours A S (2*r-1) := by
  classical
  let G := fromRel A
  let p := 2*r-1
  obtain ⟨f,_,proper⟩ := listColor G (p := p) (by unfold p; omega) (fun _ => univ) S (by
    intro U hU ne
    by_contra! high
    have l : ∑ v ∈ U, 2*(out A U v).card <
        ∑ v ∈ U, (U.filter (G.Adj v)).card := by
      apply sum_lt_sum_of_nonempty ne
      intro v hv
      have x := high v hv
      rw [card_univ,Fintype.card_fin] at x
      have y := lt_of_le_of_lt (card_le_card (filter_subset_filter (A v) hU)) (small v (hU hv))
      unfold p at x
      unfold out
      omega
    rw [← mul_sum] at l
    exact (ne_of_lt l) (sum_degrees A orient U).symm)
  exact ⟨f,fun x hx y hy e => proper x hx y hy
    ((fromRel_adj _ _ _).mpr ⟨by rintro rfl; exact orient _ _ e e,Or.inl e⟩)⟩

/-- Centres x → y. For mode false the leaves point into x and out of y.
The proof never needs the images initially chosen for the two parents. -/
def Fits (A : V → V → Prop) (r s : ℕ) (anti : Bool) : Prop :=
  ∃ x y : V, x ≠ y ∧ A x y ∧ ∃ X Y : Finset V,
    X.card = r ∧ Y.card = s ∧ Disjoint X Y ∧
    (∀ i ∈ X, i ≠ x ∧ i ≠ y ∧ (if anti then A x i else A i x)) ∧
    (∀ j ∈ Y, j ≠ x ∧ j ≠ y ∧ (if anti then A j y else A y j))

include orient in
omit [Fintype V] in
private theorem through_pair {S : Finset V} {x y : V} {r s : ℕ} (e : A x y)
    (l : r ≤ (inc A S x).card) (h : s ≤ (out A S y).card)
    (big : r+s ≤ (inc A S x).card ∨ r+s ≤ (out A S y).card) :
    Fits A r s false := by
  have u : r+s ≤ (inc A S x ∪ out A S y).card :=
    big.elim (fun b => b.trans (card_le_card subset_union_left))
      (fun b => b.trans (card_le_card subset_union_right))
  obtain ⟨X,hX,Y,hY,c,d,dis⟩ := allocate _ _ l h u
  refine ⟨x,y,by rintro rfl; exact orient _ _ e e,e,X,Y,c,d,dis,?_,?_⟩
  · intro i hi
    have a := (mem_filter.mp (hX hi)).2
    exact ⟨by rintro rfl; exact orient _ _ a a,by rintro rfl; exact orient _ _ e a,a⟩
  · intro i hi
    have a := (mem_filter.mp (hY hi)).2
    exact ⟨by rintro rfl; exact orient _ _ e a,by rintro rfl; exact orient _ _ a a,a⟩

include orient in
/-- Through the centres the chromatic threshold 2k−3 suffices. -/
theorem through {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (chi : ((2*(r+s)+1 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Fits A r s false := by
  classical
  obtain ⟨S,_,bad,deg⟩ := core A orient (p:=2*(r+s)) (by omega) chi
  by_contra avoid
  let L := S.filter fun i => (inc A S i).card < r
  let R := S.filter fun i => (out A S i).card < s
  obtain ⟨f,hf⟩ := lowOut (fun x y => A y x) (fun _ _ e g => orient _ _ e g)
    (S:=L) hr (by
      intro i hi
      exact lt_of_le_of_lt (card_le_card (filter_subset_filter (fun j => A j i)
        (show L ⊆ S from filter_subset _ _))) (mem_filter.mp hi).2)
  obtain ⟨g,hg⟩ := lowOut A orient (S:=R) hs (by
    intro i hi
    exact lt_of_le_of_lt (card_le_card (filter_subset_filter (A i)
      (show R ⊆ S from filter_subset _ _))) (mem_filter.mp hi).2)
  let p := 2*(r+s)
  let h (i : V) : Fin p :=
    if i ∈ L then ⟨(f i).val,by have := (f i).isLt; unfold p; omega⟩
    else if i ∈ R then ⟨2*r-1+(g i).val,by have := (g i).isLt; unfold p; omega⟩
    else if (inc A S i).card ≥ r+s then ⟨p-1,by unfold p; omega⟩
    else ⟨p-2,by unfold p; omega⟩
  apply bad
  refine ⟨h,?_⟩
  intro x hx y hy e eq
  have v := congrArg Fin.val eq
  have fx := (f x).isLt
  have fy := (f y).isLt
  have gx := (g x).isLt
  have gy := (g y).isLt
  have u : x ∈ L → y ∈ L → (f x).val ≠ (f y).val :=
    fun a b t => hf y b x a e (Fin.ext t.symm)
  have w : x ∈ R → y ∈ R → (g x).val ≠ (g y).val :=
    fun a b t => hg x a y b e (Fin.ext t)
  have xy (a : x ∉ L) (b : y ∉ R) :
      (inc A S x).card < r+s ∧ r+s ≤ (inc A S y).card := by
    have il : r ≤ (inc A S x).card := le_of_not_gt (fun t => a (mem_filter.mpr ⟨hx,t⟩))
    have ir : s ≤ (out A S y).card := le_of_not_gt (fun t => b (mem_filter.mpr ⟨hy,t⟩))
    have ltx : (inc A S x).card < r+s := lt_of_not_ge (fun H => avoid (through_pair A orient e il ir (.inl H)))
    have lty : (out A S y).card < r+s := lt_of_not_ge (fun H => avoid (through_pair A orient e il ir (.inr H)))
    have := deg y hy
    omega
  simp only [h] at v
  split_ifs at v <;> simp only at v <;> unfold p at * <;> grind


omit [Fintype V] [DecidableEq V] in
private theorem balance (S : Finset V) :
    (∑ v ∈ S, (inc A S v).card) = ∑ v ∈ S, (out A S v).card := by
  simp only [out,inc,card_filter]
  exact sum_comm.trans (by rfl)

include orient in
/-- In the antidirected case, a high-outdegree tail can serve the whole
union. If all its successors have small indegree, that class is closed and
has more internal out- than in-edges. -/
theorem anti {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    (chi : ((2*(r+s)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Fits A r s true := by
  classical
  obtain ⟨S,ne,_,deg⟩ := core A orient (p:=2*(r+s)+1) (by omega) chi
  let H := S.filter fun i => r+s < (out A S i).card
  have nh : H.Nonempty := by
    by_contra no
    have lt : (∑ v ∈ S, (out A S v).card) < ∑ v ∈ S, (inc A S v).card := by
      apply sum_lt_sum_of_nonempty ne
      intro v hv
      have le : (out A S v).card ≤ r+s :=
        le_of_not_gt (fun h => no ⟨v,mem_filter.mpr ⟨hv,h⟩⟩)
      have := deg v hv
      omega
    exact (ne_of_lt lt) (balance A S).symm
  by_contra none
  have blocked (x) (hx : x ∈ H) (y) (hy : y ∈ S) (e : A x y) : (inc A S y).card ≤ s := by
    by_contra! big
    obtain ⟨xs,high⟩ := mem_filter.mp hx
    have l : r+s ≤ ((out A S x).erase y).card := by
      rw [card_erase_of_mem (show y ∈ out A S x from mem_filter.mpr ⟨hy,e⟩)]
      omega
    have h : s ≤ ((inc A S y).erase x).card := by
      rw [card_erase_of_mem (show x ∈ inc A S y from mem_filter.mpr ⟨xs,e⟩)]
      omega
    obtain ⟨X,hX,Y,hY,c,d,dis⟩ := allocate _ _ (show r ≤ _ from (Nat.le_add_right r s).trans l) h
      (l.trans (card_le_card subset_union_left))
    apply none
    refine ⟨x,y,by rintro rfl; exact orient _ _ e e,e,X,Y,c,d,dis,?_,?_⟩
    · intro i hi
      obtain ⟨neq,a⟩ := mem_erase.mp (hX hi)
      have f := (mem_filter.mp a).2
      exact ⟨by rintro rfl; exact orient _ _ f f,neq,f⟩
    · intro j hj
      obtain ⟨neq,a⟩ := mem_erase.mp (hY hj)
      have f := (mem_filter.mp a).2
      exact ⟨neq,by rintro rfl; exact orient _ _ f f,f⟩
  have lt : (∑ v ∈ H, (inc A H v).card) < ∑ v ∈ H, (out A H v).card := by
    apply sum_lt_sum_of_nonempty nh
    intro x hx
    have high := (mem_filter.mp hx).2
    have o : out A S x ⊆ out A H x := by
      intro y hy
      obtain ⟨ys,e⟩ := mem_filter.mp hy
      have := blocked x hx y ys e
      have := deg y ys
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨ys,by omega⟩,e⟩
    have l : (inc A H x).card ≤ s := by
      by_cases hne : (inc A H x).Nonempty
      · obtain ⟨u,hu⟩ := hne
        obtain ⟨uh,e⟩ := mem_filter.mp hu
        exact (card_le_card (filter_subset_filter (fun v => A v x)
          (show H ⊆ S from filter_subset _ _))).trans (blocked u uh x (mem_filter.mp hx).1 e)
      · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]; omega
    exact lt_of_lt_of_le (by omega) (card_le_card o)
  exact (ne_of_lt lt) (balance A H)

/- Drop loops and one arc from every digon. -/
omit [DecidableEq V] [DecidableRel A] in
theorem choosePair (r s : ℕ) (hr : 0 < r) (hs : 0 < s) (mode : Bool)
    (chi : ((2*(r+s)+1+(if mode then 1 else 0) : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Fits A r s mode := by
  classical
  let i := Fintype.equivFin V
  let B (u v : V) := A u v ∧ u ≠ v ∧ (A v u → i u < i v)
  have ori (u v) (hu : B u v) (hv : B v u) : False :=
    (not_lt_of_ge (hu.2.2 hv.1).le) (hv.2.2 hu.1)
  have he : fromRel B = fromRel A := by
    ext u v
    simp only [fromRel_adj, B]
    constructor
    · rintro ⟨hne,h | h⟩
      · exact ⟨hne,Or.inl h.1⟩
      · exact ⟨hne,Or.inr h.1⟩
    · rintro ⟨hne,h⟩
      by_cases huv : A u v
      · by_cases hvu : A v u
        · rcases lt_or_gt_of_ne (fun e => hne (i.injective e)) with l|l
          · exact ⟨hne,Or.inl ⟨huv,hne,fun _ => l⟩⟩
          · exact ⟨hne,Or.inr ⟨hvu,hne.symm,fun _ => l⟩⟩
        · exact ⟨hne,Or.inl ⟨huv,hne,fun h => False.elim (hvu h)⟩⟩
      · exact ⟨hne,Or.inr ⟨h.resolve_left huv,hne.symm,fun h => False.elim (huv h)⟩⟩
  rw [← he] at chi
  have fit : Fits B r s mode := by
    cases mode
    · exact through B ori hr hs chi
    · exact anti B ori hr hs chi
  obtain ⟨x,y,ne,e,X,Y,a,b,d,hX,hY⟩ := fit
  refine ⟨x,y,ne,e.1,X,Y,a,b,d,?_,?_⟩
  · intro j hj
    obtain ⟨h,k,z⟩ := hX j hj
    exact ⟨h,k,by cases mode <;> exact z.1⟩
  · intro j hj
    obtain ⟨h,k,z⟩ := hY j hj
    exact ⟨h,k,by cases mode <;> exact z.1⟩

abbrev Shape (r s : ℕ) := Fin 2 ⊕ (Fin r ⊕ Fin s)

def shapeAdj {r s : ℕ} (mode : Bool) : Shape r s → Shape r s → Prop
  | .inl i, .inl j => i = 0 ∧ j = 1
  | .inl i, .inr (.inl _) => i = 0 ∧ mode = true
  | .inr (.inl _), .inl i => i = 0 ∧ mode = false
  | .inl i, .inr (.inr _) => i = 1 ∧ mode = false
  | .inr (.inr _), .inl i => i = 1 ∧ mode = true
  | _, _ => False

omit [DecidableEq V] [DecidableRel A] [Fintype V] in
theorem realize {r s : ℕ} {mode : Bool} (h : Fits A r s mode) :
    ∃ f : Shape r s ↪ V, ∀ a b, shapeAdj mode a b → A (f a) (f b) := by
  classical
  obtain ⟨u,v,huv,hab,X,Y,hX,hY,hdis,hL,hR⟩ := h
  let Ex : Fin r ≃ X := (Fintype.equivFinOfCardEq ((Fintype.card_coe X).trans hX)).symm
  let Ey : Fin s ≃ Y := (Fintype.equivFinOfCardEq ((Fintype.card_coe Y).trans hY)).symm
  let f : Shape r s → V :=
    fun x => match x with
      | .inl i => if i = 0 then u else v
      | .inr (.inl i) => (Ex i).val
      | .inr (.inr i) => (Ey i).val
  have he (i : Fin r) (j : Fin s) : (Ex i).val ≠ (Ey j).val := by
    intro heq
    exact (Finset.disjoint_left.mp hdis) (Ex i).property (heq ▸ (Ey j).property)
  refine ⟨⟨f, ?_⟩, ?_⟩
  · rintro (i | (i | i)) (j | (j | j))
    · fin_cases i <;> fin_cases j <;> simp [f, huv, huv.symm]
    · fin_cases i <;> simp [f, (hL _ (Ex j).property).1.symm,
        (hL _ (Ex j).property).2.1.symm]
    · fin_cases i <;> simp [f, (hR _ (Ey j).property).1.symm,
        (hR _ (Ey j).property).2.1.symm]
    · fin_cases j <;> simp [f, (hL _ (Ex i).property).1,
        (hL _ (Ex i).property).2.1]
    · intro hf
      have hi : Ex i = Ex j := Subtype.ext hf
      rw [Ex.injective hi]
    · simp [f, he]
    · fin_cases j <;> simp [f, (hR _ (Ey i).property).1,
        (hR _ (Ey i).property).2.1]
    · simp [f, (he j i).symm]
    · intro hf
      have hi : Ey i = Ey j := Subtype.ext hf
      rw [Ey.injective hi]
  · rintro (i | (i | i)) (j | (j | j)) <;> simp only [shapeAdj]
    · rintro ⟨rfl,rfl⟩
      exact hab
    · rintro ⟨rfl,rfl⟩
      exact (hL _ (Ex j).property).2.2
    · rintro ⟨rfl,rfl⟩
      exact (hR _ (Ey j).property).2.2
    · rintro ⟨rfl,rfl⟩
      exact (hL _ (Ex i).property).2.2
    · simp
    · simp
    · rintro ⟨rfl,rfl⟩
      exact (hR _ (Ey i).property).2.2
    all_goals simp

omit [DecidableEq V] in
/-- Both homogeneous opposite-sign double stars with the Burr definitions.
The first group is incoming for mode=false and outgoing for mode=true. -/
theorem oppositeCase {k r s : ℕ} (D : Digraph V) (T : Digraph (Fin k))
    (hr : 0 < r) (hs : 0 < s) (mode : Bool) (e : Fin k ≃ Shape r s)
    (shape : ∀ i j, T.Adj i j → shapeAdj mode (e i) (e j))
    (chi : ((2*k-3+(if mode then 1 else 0) : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  have hk : k = 2 + (r+s) := by simpa [Shape] using Fintype.card_congr e
  rw [show 2*k-3 = 2*(r+s)+1 by omega] at chi
  obtain ⟨f,hf⟩ := realize D.Adj (choosePair D.Adj r s hr hs mode chi)
  exact ⟨f ∘ e,f.injective.comp e.injective, fun i j a => hf _ _ (shape i j a)⟩

omit [DecidableEq V] [Fintype V] in
/-- Add the two palettes. The colours on the complement need not be
optimal. This lets the application bound an obstruction by a colouring. -/
theorem keep_chi {p q : ℕ} (hp : 0 < p) (D : Digraph V) (W : Set V)
    (chi : ((p+q : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (c : V → Fin q)
    (proper : ∀ i ∉ W, ∀ j ∉ W, i ≠ j → D.Adj i j → c i ≠ c j) :
    (p : ℕ∞) ≤ (fromRel (fun i j : ↥W => D.Adj i.val j.val)).chromaticNumber := by
  classical
  by_contra! small
  let G := fromRel (fun i j : ↥W => D.Adj i.val j.val)
  have ch : G.chromaticNumber < ((p-1 : ℕ) : ℕ∞) + 1 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hp]
    exact small
  obtain ⟨g⟩ := (chromaticNumber_le_iff_colorable (G := G)).mp (Order.le_of_lt_add_one ch)
  let F (x : V) : Fin (p-1+q) :=
    if h : x ∈ W then ⟨(g ⟨x,h⟩).val,by have := (g ⟨x,h⟩).isLt; omega⟩
    else ⟨p-1+(c x).val,by have := (c x).isLt; omega⟩
  have val {i j} (e : (fromRel D.Adj).Adj i j) : F i ≠ F j := by
    intro h
    have eq := congrArg Fin.val h
    obtain ⟨ne,ar⟩ := (fromRel_adj _ _ _).mp e
    by_cases hi : i ∈ W <;> by_cases hj : j ∈ W <;> simp only [F,hi,hj,↓reduceDIte] at eq
    · have a : G.Adj ⟨i,hi⟩ ⟨j,hj⟩ :=
        (fromRel_adj _ _ _).mpr ⟨fun z => ne (congrArg Subtype.val z),ar⟩
      exact g.valid a (Fin.ext eq)
    · have := (g ⟨i,hi⟩).isLt; omega
    · have := (g ⟨j,hj⟩).isLt; omega
    · have he : c i = c j := Fin.ext (by omega)
      exact ar.elim (fun a => proper i hi j hj ne a he) (fun a => proper j hj i hi ne.symm a he.symm)
  have le : p+q ≤ p-1+q := by
    have col : (fromRel D.Adj).Colorable (p-1+q) := ⟨Coloring.mk F val⟩
    exact_mod_cast chi.trans (chromaticNumber_le_iff_colorable.mpr col)
  omega

omit [DecidableEq V] in
/-- Re-embed the entire selected part while preserving every outside image.
The restricted palette covers the vertices that are occupied or incompatible.
No assumption that either centre can be moved in isolation. -/
theorem repair {k r s q : ℕ} (D : Digraph V) (T : Digraph (Fin k))
    (hr : 0 < r) (hs : 0 < s) (mode : Bool)
    (U : Set (Fin k)) (e : ↥U ≃ Shape r s)
    (shape : ∀ i j : ↥U, T.Adj i.val j.val → shapeAdj mode (e i) (e j))
    (f : Fin k → V) (fi : Set.InjOn f Uᶜ)
    (fe : ∀ i ∉ U, ∀ j ∉ U, T.Adj i j → D.Adj (f i) (f j))
    (W : Set V) (fresh : ∀ j ∉ U, f j ∉ W)
    (cross : ∀ i ∈ U, ∀ j ∉ U, ∀ y ∈ W,
      (T.Adj i j → D.Adj y (f j)) ∧ (T.Adj j i → D.Adj (f j) y))
    (c : V → Fin q) (col : ∀ i ∉ W, ∀ j ∉ W, i ≠ j → D.Adj i j → c i ≠ c j)
    (budget : 2*(r+s)+1+(if mode then 1 else 0)+q ≤ 2*k-2)
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ∃ g : Fin k → V, Function.Injective g ∧
      (∀ i j, T.Adj i j → D.Adj (g i) (g j)) ∧ ∀ i ∉ U, g i = f i := by
  classical
  let p := 2*(r+s)+1+(if mode then 1 else 0)
  let B := fun i j : ↥W => D.Adj i.val j.val
  have sc : (p : ℕ∞) ≤ (fromRel B).chromaticNumber :=
    keep_chi (p:=p) (by unfold p; omega) D W (le_trans (by exact_mod_cast budget) chi) c col
  obtain ⟨v,ve⟩ := realize B (choosePair B r s hr hs mode sc)
  let g (i) := if h : i ∈ U then (v (e ⟨i,h⟩)).val else f i
  have gi (i) (hi : i ∈ U) : g i = (v (e ⟨i,hi⟩)).val := dif_pos hi
  have go (i) (hi : i ∉ U) : g i = f i := dif_neg hi
  have mem (i) (hi : i ∈ U) : g i ∈ W := by rw [gi i hi]; exact (v _).property
  have diff (i j) (hi : i ∈ U) (hj : j ∉ U) : g i ≠ g j :=
    fun h => fresh j hj ((h.trans (go j hj)) ▸ mem i hi)
  refine ⟨g,?_,?_,go⟩
  · intro i j eq
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · rw [gi i hi,gi j hj] at eq
      exact congrArg Subtype.val (e.injective (v.injective (Subtype.ext eq)))
    · exact (diff i j hi hj eq).elim
    · exact (diff j i hj hi eq.symm).elim
    · rw [go i hi,go j hj] at eq
      exact fi hi hj eq
  · intro i j a
    by_cases hi : i ∈ U <;> by_cases hj : j ∈ U
    · rw [gi i hi,gi j hj]
      exact ve _ _ (shape ⟨i,hi⟩ ⟨j,hj⟩ a)
    · rw [go j hj]
      exact (cross i hi j hj _ (mem i hi)).1 a
    · rw [go i hi]
      exact (cross j hj i hi _ (mem j hj)).2 a
    · rw [go i hi,go j hj]
      exact fe i hi j hj a


/- Full mixed case. At x → y let r,s be the outgoing leaf counts of
x,y. In the reverse digraph the counts are b,a at y,x respectively. -/
def Side (A : V → V → Prop) (x y : V) (r s : ℕ) (Z : Finset V) : Prop :=
  ∃ X Y : Finset V, X.card = r ∧ Y.card = s ∧ Disjoint X Y ∧ Z = X ∪ Y ∧
    (∀ i ∈ X, i ≠ x ∧ i ≠ y ∧ A x i) ∧
    (∀ j ∈ Y, j ≠ x ∧ j ≠ y ∧ A y j)

def Pack (A : V → V → Prop) (r s b a : ℕ) : Prop :=
  ∃ x y : V, x ≠ y ∧ A x y ∧ ∃ Z W : Finset V,
    Side A x y r s Z ∧ Side (fun i j => A j i) y x b a W ∧ Disjoint Z W

def cost (r s : ℕ) := 2*(r+s) + if s=0 then 1 else 0

omit [Fintype V] [DecidableRel A] in
include orient in
private theorem sideOf {x y : V} {r s : ℕ} (e : A x y) (L R : Finset V)
    (l : r ≤ L.card) (h : s ≤ R.card) (u : r+s ≤ (L ∪ R).card)
    (hl : ∀ i ∈ L, i ≠ y ∧ A x i) (hr : ∀ j ∈ R, A y j) :
    ∃ Z, Side A x y r s Z ∧ Z ⊆ L ∪ R := by
  obtain ⟨X,hX,Y,hY,c,d,dis⟩ := allocate L R l h u
  refine ⟨X ∪ Y,⟨X,Y,c,d,dis,rfl,?_,?_⟩,union_subset_union hX hY⟩
  · intro i hi
    obtain ⟨ne,t⟩ := hl i (hX hi)
    exact ⟨by rintro rfl; exact orient _ _ t t,ne,t⟩
  · intro j hj
    have t := hr j (hY hj)
    exact ⟨by rintro rfl; exact orient _ _ e t,by rintro rfl; exact orient _ _ t t,t⟩

omit [Fintype V] in
include orient in
private theorem noSide (S : Finset V) (r s : ℕ)
    (none : ∀ x ∈ S, ∀ y ∈ S, A x y → ∀ Z, ¬ Side A x y r s Z) :
    colours A S (cost r s) := by
  classical
  by_cases z : s = 0
  · subst s
    have small (x) (hx : x ∈ S) : (out A S x).card < r+1 := by
      by_contra! huge
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (out A S x).card by omega)
      obtain ⟨ys,e⟩ := mem_filter.mp hy
      have c : r+0 ≤ ((out A S x).erase y).card := by rw [card_erase_of_mem hy]; omega
      obtain ⟨Z,hZ,_⟩ := sideOf A orient (r:=r) (s:=0) e ((out A S x).erase y) ∅
        (by omega) (Nat.zero_le _) (c.trans (card_le_card subset_union_left))
        (fun i hi => ⟨(mem_erase.mp hi).1,(mem_filter.mp (mem_erase.mp hi).2).2⟩) (by simp)
      exact none x hx y ys e Z hZ
    rw [show cost r 0 = 2*(r+1)-1 by simp [cost]; omega]
    exact lowOut A orient (by omega) small
  let d := r+s
  have pos : 0 < d := by unfold d; omega
  let L := S.filter fun v => (out A S v).card < d
  have small (v) (hv : v ∈ L) : (out A L v).card < d :=
    lt_of_le_of_lt (card_le_card (filter_subset_filter (A v)
      (show L ⊆ S from filter_subset _ _))) (mem_filter.mp hv).2
  obtain ⟨f,hf⟩ := lowOut A orient pos small
  rw [show cost r s = 2*d by simp [cost,z,d]]
  let h (i : V) : Fin (2*d) := if i ∈ L then ⟨(f i).val,by have := (f i).isLt; omega⟩
    else ⟨2*d-1,by omega⟩
  refine ⟨h,?_⟩
  intro x hx y hy e eq
  have v := congrArg Fin.val eq
  have fx := (f x).isLt
  have fy := (f y).isLt
  by_cases a : x ∈ L <;> by_cases b : y ∈ L <;> simp only [h,a,b,↓reduceIte] at v
  · exact hf x a y b e (Fin.ext v)
  · omega
  · omega
  · have xx : d ≤ (out A S x).card := le_of_not_gt (fun k => a (mem_filter.mpr ⟨hx,k⟩))
    have yy : d ≤ (out A S y).card := le_of_not_gt (fun k => b (mem_filter.mpr ⟨hy,k⟩))
    have xy : y ∈ out A S x := mem_filter.mpr ⟨hy,e⟩
    have l : r ≤ ((out A S x).erase y).card := by rw [card_erase_of_mem xy]; unfold d at *; omega
    obtain ⟨Z,hZ,_⟩ := sideOf A orient (r:=r) (s:=s) e ((out A S x).erase y) (out A S y)
      l ((Nat.le_add_left s r).trans yy) (yy.trans (card_le_card subset_union_right))
      (fun i hi => ⟨(mem_erase.mp hi).1,(mem_filter.mp (mem_erase.mp hi).2).2⟩)
      (fun _ h => (mem_filter.mp h).2)
    exact none x hx y hy e Z hZ

omit [Fintype V] in
include orient in
private theorem finishSide {r s b a : ℕ} {S : Finset V} {x y : V} (e : A x y)
    {Z : Finset V} (side : Side A x y r s Z)
    (hx : r+s+b+a < (inc A S x).card)
    (hy : r+s+b+a < (inc A S y).card) : Pack A r s b a := by
  have zc : Z.card = r+s := by
    obtain ⟨X,Y,u,v,h,t,_⟩ := side
    rw [t,card_union_of_disjoint h,u,v]
  let L := ((inc A S y).erase x) \ Z
  let R := (inc A S x) \ Z
  have ll : b+a ≤ L.card := by
    have k := card_sdiff_add_card ((inc A S y).erase x) Z
    have := card_le_card (show (inc A S y) ⊆ insert x ((inc A S y).erase x) from
      fun i hi => by by_cases eq : i=x; exact mem_insert.mpr (.inl eq); exact mem_insert.mpr (.inr (mem_erase.mpr ⟨eq,hi⟩)))
    have := card_insert_le x ((inc A S y).erase x)
    have := card_le_card (show (inc A S y).erase x ⊆ (inc A S y).erase x ∪ Z from subset_union_left)
    unfold L; omega
  have rr : a ≤ R.card := by
    have := card_sdiff_add_card (inc A S x) Z
    have := card_le_card (show inc A S x ⊆ inc A S x ∪ Z from subset_union_left)
    unfold R; omega
  obtain ⟨W,sw,sub⟩ := sideOf (fun i j => A j i) (fun _ _ t u => orient _ _ t u)
    (x:=y) (y:=x) (r:=b) (s:=a) e L R (by omega) rr (ll.trans (card_le_card subset_union_left))
    (fun _ h => by
      obtain ⟨ne,h'⟩ := mem_erase.mp (mem_sdiff.mp h).1
      exact ⟨ne,(mem_filter.mp h').2⟩)
    (fun _ h => (mem_filter.mp (mem_sdiff.mp h).1).2)
  refine ⟨x,y,by rintro rfl; exact orient _ _ e e,e,Z,W,side,sw,disjoint_left.mpr ?_⟩
  intro i iz iw
  rcases mem_union.mp (sub iw) with h|h <;> exact (mem_sdiff.mp h).2 iz

include orient in
theorem mixed {r s b a : ℕ} (hx : 0 < r+a) (hy : 0 < s+b)
    (chi : ((2*(r+s+b+a)+2 : ℕ) : ℕ∞) ≤ (fromRel A).chromaticNumber) :
    Pack A r s b a := by
  classical
  by_cases exception : s=0 ∧ a=0
  · obtain ⟨rfl,rfl⟩ := exception
    obtain ⟨x,y,ne,e,X,Y,c,d,dis,u,v⟩ :=
      anti A orient (r:=r) (s:=b) (by omega) (by omega) (by simpa using chi)
    refine ⟨x,y,ne,e,X,Y,?_,?_,dis⟩
    · exact ⟨X,∅,c,card_empty,by simp,by simp,u,by simp⟩
    · refine ⟨Y,∅,d,card_empty,by simp,by simp,?_,by simp⟩
      intro i hi
      obtain ⟨p,q,e'⟩ := v i hi
      exact ⟨q,p,e'⟩
  let m := r+s+b+a
  obtain ⟨S,_,bad,deg⟩ := core A orient (p:=2*m+1) (by omega) chi
  let H := S.filter fun x => m < (inc A S x).card
  let K := S \ H
  have high (x) (h : x ∈ K) : m < (out A S x).card := by
    obtain ⟨xs,no⟩ := mem_sdiff.mp h
    have le : (inc A S x).card ≤ m := le_of_not_gt (fun t => no (mem_filter.mpr ⟨xs,t⟩))
    have := deg x xs
    omega
  by_contra no
  obtain ⟨f,hf⟩ := noSide A orient H r s (by
    intro x u y v e Z h
    exact no (finishSide A orient e h (S:=S) (r:=r) (s:=s) (b:=b) (a:=a)
      (mem_filter.mp u).2 (mem_filter.mp v).2))
  obtain ⟨g,hg⟩ := noSide (fun i j => A j i) (fun _ _ u v => orient _ _ u v) K b a (by
    intro y v x u e Z h
    have eq : b+a+r+s = m := by unfold m; omega
    obtain ⟨y',x',ne,arc,W,Z',sw,sz,dis⟩ :=
      finishSide (fun i j => A j i) (fun _ _ t k => orient _ _ t k)
        (S:=S) (x:=y) (y:=x) (r:=b) (s:=a) (b:=r) (a:=s)
        e h (by rw [eq]; exact high y v) (by rw [eq]; exact high x u)
    exact no ⟨x',y',ne.symm,arc,Z',W,sz,sw,dis.symm⟩)
  have budget : cost r s + cost b a ≤ 2*m+1 := by
    unfold cost m
    split_ifs <;> omega
  let paint (i : V) : Fin (2*m+1) :=
    if i ∈ H then ⟨(f i).val,by have := (f i).isLt; omega⟩
    else ⟨cost r s + (g i).val,by have := (g i).isLt; omega⟩
  apply bad
  refine ⟨paint,?_⟩
  intro i hi j hj e t
  have eq := congrArg Fin.val t
  have x := (f i).isLt
  have y := (f j).isLt
  by_cases l : i ∈ H <;> by_cases w : j ∈ H <;> simp only [paint,l,w,↓reduceIte] at eq
  · exact hf i l j w e (Fin.ext eq)
  · omega
  · omega
  · exact hg j (mem_sdiff.mpr ⟨hj,w⟩) i (mem_sdiff.mpr ⟨hi,l⟩) e (Fin.ext (by omega))

abbrev Double (r s b a : ℕ) := Fin 2 ⊕ ((Fin r ⊕ Fin s) ⊕ (Fin b ⊕ Fin a))

/-- Every leaf has its own prescribed direction. The arc between centres
is 0 → 1. Leaf classes, in order, are out of 0, out of 1, into 1, into 0. -/
def Arc {r s b a : ℕ} : Double r s b a → Double r s b a → Prop
  | .inl i, .inl j => i = 0 ∧ j = 1
  | .inl i, .inr (.inl (.inl _)) => i = 0
  | .inl i, .inr (.inl (.inr _)) => i = 1
  | .inr (.inr (.inl _)), .inl j => j = 1
  | .inr (.inr (.inr _)), .inl j => j = 0
  | _, _ => False

omit [DecidableRel A] [Fintype V] in
private theorem sideMap {x y : V} {r s : ℕ} {Z : Finset V} (h : Side A x y r s Z) :
    ∃ f : (Fin r ⊕ Fin s) → V, Function.Injective f ∧
      (∀ i, f i ∈ Z ∧ f i ≠ x ∧ f i ≠ y) ∧
      (∀ i, A x (f (.inl i))) ∧ (∀ j, A y (f (.inr j))) := by
  obtain ⟨X,Y,c,d,dis,rfl,l,h⟩ := h
  let u : Fin r ≃ X := (Fintype.equivFinOfCardEq ((Fintype.card_coe X).trans c)).symm
  let v : Fin s ≃ Y := (Fintype.equivFinOfCardEq ((Fintype.card_coe Y).trans d)).symm
  have ne (i j) : (u i).val ≠ (v j).val := fun t =>
    disjoint_left.mp dis (u i).property (t.symm ▸ (v j).property)
  refine ⟨Sum.elim (fun i => (u i).val) (fun j => (v j).val),?_,?_,
    fun i => (l _ (u i).property).2.2,fun j => (h _ (v j).property).2.2⟩
  · rintro (i|i) (j|j) t
    · exact congrArg Sum.inl (u.injective (Subtype.ext t))
    · exact (ne _ _ t).elim
    · exact (ne _ _ t.symm).elim
    · exact congrArg Sum.inr (v.injective (Subtype.ext t))
  · rintro (i|j)
    · have t := l _ (u i).property
      exact ⟨mem_union.mpr (.inl (u i).property),t.1,t.2.1⟩
    · have t := h _ (v j).property
      exact ⟨mem_union.mpr (.inr (v j).property),t.1,t.2.1⟩

omit [DecidableRel A] [Fintype V] in
theorem realizePack {r s b a : ℕ} (h : Pack A r s b a) :
    ∃ f : Double r s b a → V, Function.Injective f ∧ ∀ i j, Arc i j → A (f i) (f j) := by
  obtain ⟨x,y,ne,e,Z,W,hZ,hW,dis⟩ := h
  obtain ⟨f,fi,uf,fx,fy⟩ := sideMap A hZ
  obtain ⟨g,gi,ug,gy,gx⟩ := sideMap (fun i j => A j i) hW
  let t : Double r s b a → V := Sum.elim (fun i => if i = 0 then x else y) (Sum.elim f g)
  have sep (i j) : f i ≠ g j :=
    fun h => disjoint_left.mp dis (uf i).1 (h.symm ▸ (ug j).1)
  refine ⟨t,?_,?_⟩
  · rintro (i|i|i) (j|j|j)
    · fin_cases i <;> fin_cases j <;> simp [t,ne,ne.symm]
    · fin_cases i <;> simp [t,(uf j).2.1.symm,(uf j).2.2.symm]
    · fin_cases i <;> simp [t,(ug j).2.1.symm,(ug j).2.2.symm]
    · fin_cases j <;> simp [t,(uf i).2.1,(uf i).2.2]
    · exact fun h => congrArg Sum.inr (congrArg Sum.inl (fi h))
    · exact fun h => (sep i j h).elim
    · fin_cases j <;> simp [t,(ug i).2.1,(ug i).2.2]
    · exact fun h => (sep j i h.symm).elim
    · exact fun h => congrArg Sum.inr (congrArg Sum.inr (gi h))
  · rintro (i|(i|i)|(i|i)) (j|(j|j)|(j|j)) <;> simp only [Arc] <;> try exact False.elim
    · rintro ⟨rfl,rfl⟩; exact e
    · rintro rfl; exact fx _
    · rintro rfl; exact fy _
    · rintro rfl; exact gy _
    · rintro rfl; exact gx _

omit [DecidableRel A] [DecidableEq V] in
/-- All orientations of the double star. The direction through the two
centres saves one colour. Zero-sized individual groups are permitted. -/
theorem allShapes (r s b a : ℕ) (hx : 0 < r+a) (hy : 0 < s+b)
    (chi : ((2*(r+s+b+a)+ (if r=0 ∧ b=0 then 1 else 2) : ℕ) : ℕ∞) ≤
      (fromRel A).chromaticNumber) :
    ∃ f : Double r s b a → V, Function.Injective f ∧ ∀ i j, Arc i j → A (f i) (f j) := by
  classical
  let i := Fintype.equivFin V
  let B (u v : V) := A u v ∧ u ≠ v ∧ (A v u → i u < i v)
  have ori (u v) (hu : B u v) (hv : B v u) : False :=
    (not_lt_of_ge (hu.2.2 hv.1).le) (hv.2.2 hu.1)
  have he : fromRel B = fromRel A := by
    ext u v
    simp only [fromRel_adj, B]
    constructor
    · rintro ⟨hne,h | h⟩
      · exact ⟨hne,Or.inl h.1⟩
      · exact ⟨hne,Or.inr h.1⟩
    · rintro ⟨hne,h⟩
      by_cases huv : A u v
      · by_cases hvu : A v u
        · rcases lt_or_gt_of_ne (fun e => hne (i.injective e)) with l|l
          · exact ⟨hne,Or.inl ⟨huv,hne,fun _ => l⟩⟩
          · exact ⟨hne,Or.inr ⟨hvu,hne.symm,fun _ => l⟩⟩
        · exact ⟨hne,Or.inl ⟨huv,hne,fun h => False.elim (hvu h)⟩⟩
      · exact ⟨hne,Or.inr ⟨h.resolve_left huv,hne.symm,fun h => False.elim (huv h)⟩⟩
  rw [← he] at chi
  have pack : Pack B r s b a := by
    by_cases t : r=0 ∧ b=0
    · obtain ⟨rfl,rfl⟩ := t
      have le : ((2*(a+s)+1 : ℕ) : ℕ∞) ≤ (fromRel B).chromaticNumber := by
        rw [show a+s = 0+s+0+a by omega]
        simpa using chi
      obtain ⟨x,y,ne,e,X,Y,c,d,dis,u,v⟩ := through B ori (r:=a) (s:=s)
        (by omega) (by omega) le
      refine ⟨x,y,ne,e,Y,X,?_,?_,dis.symm⟩
      · exact ⟨∅,Y,card_empty,d,by simp,by simp,by simp,v⟩
      · refine ⟨∅,X,card_empty,c,by simp,by simp,by simp,?_⟩
        intro j hj
        obtain ⟨u1,u2,u3⟩ := u j hj
        exact ⟨u2,u1,u3⟩
    · rw [if_neg t] at chi
      exact mixed B ori hx hy chi
  obtain ⟨f,fi,fe⟩ := realizePack B pack
  exact ⟨f,fi,fun i j h => (fe i j h).1⟩

omit [DecidableRel A] [DecidableEq V] in
/-- Burr's exact target restricted to trees labelled by this shape. -/
theorem allDoubleStars {k r s b a : ℕ} (D : Digraph V) (T : Digraph (Fin k))
    (hx : 0 < r+a) (hy : 0 < s+b) (e : Fin k ≃ Double r s b a)
    (arcs : ∀ i j, T.Adj i j → Arc (e i) (e j))
    (chi : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber) :
    ContainsSubdigraph D T := by
  have hk : k = 2 + ((r+s)+(b+a)) := by simpa [Double] using Fintype.card_congr e
  have le : 2*(r+s+b+a)+(if r=0 ∧ b=0 then 1 else 2) ≤ 2*k-2 := by split <;> omega
  obtain ⟨f,fi,fe⟩ := allShapes D.Adj r s b a hx hy (le_trans (by exact_mod_cast le) chi)
  exact ⟨f ∘ e,fi.comp e.injective,fun i j h => fe _ _ (arcs i j h)⟩

end BurrExchange

theorem OMA.solution : OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R3.H1 := by
  intro r s b a hx hy V inst D chi
  obtain ⟨g,gi,ge⟩ := BurrExchange.allShapes D.Adj r s b a hx hy chi
  refine ⟨g,gi,?_⟩
  intro i j h
  apply ge
  rcases i with i|((i|i)|(i|i)) <;> rcases j with j|((j|j)|(j|j)) <;> exact h
