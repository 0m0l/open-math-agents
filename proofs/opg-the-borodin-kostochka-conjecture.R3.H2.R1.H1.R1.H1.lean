import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1

namespace BK

open Finset
open scoped Classical

def OreComposition {M N W : Type} (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
    (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W) : Prop :=
  A.Adj x y ∧ (∃ n ∈ S, B.Adj z n) ∧ (∃ n ∉ S, B.Adj z n) ∧
  (∀ m m', K.Adj (e (.inl m)) (e (.inl m')) ↔ A.Adj m m' ∧ s(m, m') ≠ s(x, y)) ∧
  (∀ n n', K.Adj (e (.inr n)) (e (.inr n')) ↔ B.Adj n n') ∧
  (∀ m n, K.Adj (e (.inl m)) (e (.inr n)) ↔
    B.Adj z n ∧ (m = x ∧ ↑n ∈ S ∨ m = y ∧ ↑n ∉ S))

/-- The least class containing every copy of K₅ and closed under Ore
composition, in the same form as the premise of R3.H1. -/
def FiveOre {U : Type} (J : SimpleGraph U) : Prop :=
  ∀ P : (W : Type) → SimpleGraph W → Prop,
    (∀ (W : Type) (K : SimpleGraph W), Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) → P W K) →
    (∀ (M N W : Type) (A : SimpleGraph M) (B : SimpleGraph N) (K : SimpleGraph W)
      (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
      P M A → P N B → OreComposition A B K x y z S e → P W K) →
    P U J

lemma FiveOre.decomposition {W : Type} {K : SimpleGraph W} (h : FiveOre K) :
    Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5))) ∨
      ∃ (M N : Type) (A : SimpleGraph M) (B : SimpleGraph N)
        (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ W),
        FiveOre A ∧ FiveOre B ∧ OreComposition A B K x y z S e := by
  let P (U : Type) (J : SimpleGraph U) :=
    FiveOre J ∧ (Nonempty (J ≃g (⊤ : SimpleGraph (Fin 5))) ∨
      ∃ (M N : Type) (A : SimpleGraph M) (B : SimpleGraph N)
        (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ U),
        FiveOre A ∧ FiveOre B ∧ OreComposition A B J x y z S e)
  have base (U : Type) (J : SimpleGraph U) (hJ : Nonempty (J ≃g (⊤ : SimpleGraph (Fin 5)))) :
      P U J := ⟨fun Q hQ _ => hQ U J hJ,Or.inl hJ⟩
  have step (M N U : Type) (A : SimpleGraph M) (B : SimpleGraph N) (J : SimpleGraph U)
      (x y : M) (z : N) (S : Set N) (e : M ⊕ {n : N // n ≠ z} ≃ U)
      (ha : P M A) (hb : P N B) (hc : OreComposition A B J x y z S e) :
      P U J :=
    ⟨fun Q hQ hStep =>
      hStep M N U A B J x y z S e (ha.1 Q hQ hStep) (hb.1 Q hQ hStep) hc,
      Or.inr ⟨M,N,A,B,x,y,z,S,e,ha.1,hb.1,hc⟩⟩
  exact (h P base step).2

private lemma degree_through_equiv {M W : Type} [Fintype M] [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj] (e : M ≃ W) (x : W) :
    K.degree x = (univ.filter fun m => K.Adj x (e m)).card := by
  have he : (univ.filter fun m => K.Adj x (e m)).image e = K.neighborFinset x := by
    ext v
    simp only [mem_image,mem_filter,mem_univ,true_and,SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨m,hm,he⟩ => he ▸ hm,fun hv => ⟨e.symm v,by simpa using hv,e.apply_symm_apply v⟩⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← he, card_image_of_injective _ e.injective]

private lemma card_filter_sum {M N : Type} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (p : M ⊕ N → Prop) [DecidablePred p] :
    (univ.filter p).card = ((univ : Finset M).filter (fun a => p (.inl a))).card +
      ((univ : Finset N).filter (fun b => p (.inr b))).card := by
  have he : univ.filter p =
      (((univ : Finset M).filter (fun a => p (.inl a))).map Function.Embedding.inl) ∪
      (((univ : Finset N).filter (fun b => p (.inr b))).map Function.Embedding.inr) := by
    ext x
    cases x <;> simp
  rw [he,card_union_of_disjoint,card_map,card_map]
  apply disjoint_left.mpr
  intro v hv hw
  obtain ⟨a,_,ha⟩ := mem_map.mp hv
  obtain ⟨b,_,hb⟩ := mem_map.mp hw
  cases ha.trans hb.symm

/-- Degrees at the Ore composition endpoints and the split vertex. -/
lemma OreComposition.degree_ends {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e) :
    let L := (B.neighborFinset z).filter (fun n => n ∈ S)
    let R := (B.neighborFinset z).filter (fun n => n ∉ S)
    L.card + R.card = B.degree z ∧
      K.degree (e (.inl x)) = A.degree x - 1 + L.card ∧
      K.degree (e (.inl y)) = A.degree y - 1 + R.card := by
  classical
  obtain ⟨hxy,_,_,hLeft,_,hCross⟩ := h
  let L := (B.neighborFinset z).filter (fun n => n ∈ S)
  let R := (B.neighborFinset z).filter (fun n => n ∉ S)
  have hSum : L.card + R.card = B.degree z :=
    card_filter_add_card_filter_not (fun n => n ∈ S)
  have hxLeft : ((univ : Finset M).filter (fun m => K.Adj (e (.inl x)) (e (.inl m)))).card =
      A.degree x - 1 := by
    have he : ((univ : Finset M).filter (fun m => K.Adj (e (.inl x)) (e (.inl m)))) =
        (A.neighborFinset x).erase y := by
      ext m
      simp only [mem_filter,mem_erase,mem_univ,true_and,hLeft,SimpleGraph.mem_neighborFinset]
      have eq : s(x,m) = s(x,y) ↔ m = y :=
        ⟨fun h => (Sym2.eq_iff.mp h).elim And.right (fun h => False.elim (hxy.ne h.1)),
          fun h => h ▸ rfl⟩
      exact ⟨fun ⟨h,h'⟩ => ⟨fun e => h' (eq.mpr e),h⟩,fun ⟨h,h'⟩ => ⟨h',fun e => h (eq.mp e)⟩⟩
    rw [he,card_erase_of_mem ((A.mem_neighborFinset x y).mpr hxy),SimpleGraph.card_neighborFinset_eq_degree]
  have hyLeft : ((univ : Finset M).filter (fun m => K.Adj (e (.inl y)) (e (.inl m)))).card =
      A.degree y - 1 := by
    have he : ((univ : Finset M).filter (fun m => K.Adj (e (.inl y)) (e (.inl m)))) =
        (A.neighborFinset y).erase x := by
      ext m
      simp only [mem_filter,mem_erase,mem_univ,true_and,hLeft,SimpleGraph.mem_neighborFinset]
      have eq : s(y,m) = s(x,y) ↔ m = x :=
        ⟨fun h => (Sym2.eq_iff.mp h).elim (fun h => False.elim (hxy.ne h.1.symm)) And.right,
          fun h => h ▸ Sym2.eq_swap⟩
      exact ⟨fun ⟨h,h'⟩ => ⟨fun e => h' (eq.mpr e),h⟩,fun ⟨h,h'⟩ => ⟨h',fun e => h (eq.mp e)⟩⟩
    rw [he,card_erase_of_mem ((A.mem_neighborFinset y x).mpr hxy.symm),SimpleGraph.card_neighborFinset_eq_degree]
  have hRight (a : M) (F : Finset N) (p : N → Prop) [DecidablePred p]
      (hF : F = (B.neighborFinset z).filter p)
      (hi : ∀ n : {n : N // n ≠ z}, K.Adj (e (.inl a)) (e (.inr n)) ↔ B.Adj z n.val ∧ p n.val) :
      ((univ : Finset {n : N // n ≠ z}).filter (fun n => K.Adj (e (.inl a)) (e (.inr n)))).card = F.card := by
    let f : {n : N // n ≠ z} ↪ N := Function.Embedding.subtype _
    have he : ((univ : Finset {n : N // n ≠ z}).filter
        (fun n => K.Adj (e (.inl a)) (e (.inr n)))).map f = F := by
      ext n
      rw [hF,mem_filter,SimpleGraph.mem_neighborFinset]
      constructor
      · rintro hn
        obtain ⟨m,hm,rfl⟩ := mem_map.mp hn
        exact (hi m).mp (mem_filter.mp hm).2
      · intro hn
        exact mem_map.mpr ⟨⟨n,hn.1.ne.symm⟩,mem_filter.mpr ⟨mem_univ _,(hi _).mpr hn⟩,rfl⟩
    rw [← he,card_map]
  have hXL := hRight x L (fun n => n ∈ S) rfl (fun n => by simpa [hxy.ne] using hCross x n)
  have hYR := hRight y R (fun n => n ∉ S) rfl (fun n => by simpa [hxy.ne.symm] using hCross y n)
  have hxSum := degree_through_equiv (K := K) e (e (.inl x))
  have hySum := degree_through_equiv (K := K) e (e (.inl y))
  rw [card_filter_sum,hxLeft,hXL] at hxSum
  rw [card_filter_sum,hyLeft,hYR] at hySum
  exact ⟨hSum,hxSum,hySum⟩

/-- In the last Ore composition of Lemma 6.3, minimum degree four in
the factors and maximum degree five in the product force a two–two split.
The old endpoints and split vertex have degree four. -/
lemma OreComposition.two_two_split {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e)
    (hAx : 4 ≤ A.degree x) (hAy : 4 ≤ A.degree y) (hBz : 4 ≤ B.degree z)
    (hKx : K.degree (e (.inl x)) ≤ 5) (hKy : K.degree (e (.inl y)) ≤ 5) :
    let L := (B.neighborFinset z).filter (fun n => n ∈ S)
    let R := (B.neighborFinset z).filter (fun n => n ∉ S)
    A.degree x = 4 ∧ A.degree y = 4 ∧ B.degree z = 4 ∧ L.card = 2 ∧ R.card = 2 ∧
      K.degree (e (.inl x)) = 5 ∧ K.degree (e (.inl y)) = 5 := by
  let L := (B.neighborFinset z).filter (fun n => n ∈ S)
  let R := (B.neighborFinset z).filter (fun n => n ∉ S)
  change A.degree x = 4 ∧ A.degree y = 4 ∧ B.degree z = 4 ∧ L.card = 2 ∧ R.card = 2 ∧
      K.degree (e (.inl x)) = 5 ∧ K.degree (e (.inl y)) = 5
  have ⟨hSum,hxSum,hySum⟩ := h.degree_ends
  change L.card + R.card = B.degree z at hSum
  change K.degree (e (.inl x)) = A.degree x - 1 + L.card at hxSum
  change K.degree (e (.inl y)) = A.degree y - 1 + R.card at hySum
  exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩


/-- Away from the vertices changed by an Ore composition, degrees are
inherited from the corresponding factor. -/
lemma OreComposition.other_degrees {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e) :
    (∀ m, m ≠ x → m ≠ y → K.degree (e (.inl m)) = A.degree m) ∧
      ∀ n : {n : N // n ≠ z}, K.degree (e (.inr n)) = B.degree n.val := by
  classical
  obtain ⟨hxy,_,_,hLeft,hRight,hCross⟩ := h
  constructor
  · intro m hmx hmy
    have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inl m)) (e (.inl a)))) = A.neighborFinset m := by
      ext a
      simp only [mem_filter,mem_univ,true_and,hLeft,SimpleGraph.mem_neighborFinset]
      exact and_iff_left_of_imp fun _ he => (Sym2.eq_iff.mp he).elim
        (fun he => hmx he.1) (fun he => hmy he.1)
    have hr : ((univ : Finset {n : N // n ≠ z}).filter (fun n => K.Adj (e (.inl m)) (e (.inr n)))) = ∅ := by
      ext a
      simp [hCross,hmx,hmy]
    rw [degree_through_equiv (K := K) e,card_filter_sum,hl,hr,card_empty,add_zero,SimpleGraph.card_neighborFinset_eq_degree]
  · intro n
    let f : {n : N // n ≠ z} ↪ N := Function.Embedding.subtype _
    have hr : ((univ : Finset {n : N // n ≠ z}).filter (fun a =>
        K.Adj (e (.inr n)) (e (.inr a)))).map f = (B.neighborFinset n.val).erase z := by
      ext a
      simp only [mem_erase,SimpleGraph.mem_neighborFinset]
      constructor
      · intro h
        obtain ⟨w,hw,rfl⟩ := mem_map.mp h
        exact ⟨w.property,(hRight n w).mp (mem_filter.mp hw).2⟩
      · intro h
        exact mem_map.mpr ⟨⟨a,h.1⟩,mem_filter.mpr ⟨mem_univ _,(hRight n _).mpr h.2⟩,rfl⟩
    rw [degree_through_equiv (K := K) e,card_filter_sum,← card_map f,hr]
    by_cases hn : B.Adj z n.val
    · by_cases hs : n.val ∈ S
      · have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inr n)) (e (.inl a)))) = {x} := by
          ext a
          simp only [mem_filter,mem_univ,true_and,mem_singleton,K.adj_comm (e (.inr n)),hCross,hn,hs,not_true_eq_false,and_false,or_false,and_true]
        rw [hl,card_singleton,card_erase_of_mem ((B.mem_neighborFinset n.val z).mpr hn.symm),
          SimpleGraph.card_neighborFinset_eq_degree]
        have hp : 0 < B.degree n.val :=
          card_pos.mpr ⟨z,(B.mem_neighborFinset n.val z).mpr hn.symm⟩
        omega
      · have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inr n)) (e (.inl a)))) = {y} := by
          ext a
          simp only [mem_filter,mem_univ,true_and,mem_singleton,K.adj_comm (e (.inr n)),hCross,hn,hs,and_false,not_false_eq_true,and_true,false_or]
        rw [hl,card_singleton,card_erase_of_mem ((B.mem_neighborFinset n.val z).mpr hn.symm),
          SimpleGraph.card_neighborFinset_eq_degree]
        have hp : 0 < B.degree n.val :=
          card_pos.mpr ⟨z,(B.mem_neighborFinset n.val z).mpr hn.symm⟩
        omega
    · have hl : ((univ : Finset M).filter (fun a => K.Adj (e (.inr n)) (e (.inl a)))) = ∅ := by
        ext a
        simp [K.adj_comm (e (.inr n)),hCross,hn]
      rw [hl,card_empty,zero_add,erase_eq_of_notMem (fun h => hn ((B.mem_neighborFinset n.val z).mp h).symm),
        SimpleGraph.card_neighborFinset_eq_degree]


/-- The high components of a finite graph are cliques. -/
def HighComponents {M : Type} [Fintype M] (A : SimpleGraph M) [DecidableRel A.Adj] : Prop :=
  ∀ a b c, A.degree a = 5 → A.degree b = 5 → A.degree c = 5 →
    a ≠ c → A.Adj a b → A.Adj b c → A.Adj a c

/-- The hypotheses on maximum degree and high components are inherited
by the factors in the last composition of Lemma 6.3. -/
lemma OreComposition.factors_conditions {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e)
    (hAx : 4 ≤ A.degree x) (hAy : 4 ≤ A.degree y) (hBz : 4 ≤ B.degree z)
    (hMax : ∀ w, K.degree w ≤ 5) (hHigh : HighComponents K) :
    (∀ m, A.degree m ≤ 5) ∧ (∀ n, B.degree n ≤ 5) ∧ HighComponents A ∧ HighComponents B := by
  have ⟨hx,hy,hz,_,_,_,_⟩ := h.two_two_split hAx hAy hBz (hMax _) (hMax _)
  have ⟨hLA,hRB⟩ := h.other_degrees
  have notEndpoints {a : M} (ha : A.degree a = 5) : a ≠ x ∧ a ≠ y :=
    ⟨fun e => by rw [e,hx] at ha; contradiction,fun e => by rw [e,hy] at ha; contradiction⟩
  have notSplit {a : N} (ha : B.degree a = 5) : a ≠ z := fun e => by rw [e,hz] at ha; contradiction
  have eA {a b : M} (ha : A.degree a = 5) :
      K.Adj (e (.inl a)) (e (.inl b)) ↔ A.Adj a b := by
    have hLeft := h.2.2.2.1 a b
    rw [hLeft]
    exact and_iff_left_of_imp fun _ he => (Sym2.eq_iff.mp he).elim
      (fun h => (notEndpoints ha).1 h.1) (fun h => (notEndpoints ha).2 h.1)
  have degA {a : M} (ha : A.degree a = 5) : K.degree (e (.inl a)) = 5 :=
    (hLA a (notEndpoints ha).1 (notEndpoints ha).2).trans ha
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    by_cases e1 : a = x
    · rw [e1,hx]; decide
    by_cases e2 : a = y
    · rw [e2,hy]; decide
    exact (hLA a e1 e2) ▸ hMax _
  · intro a
    by_cases he : a = z
    · rw [he,hz]; decide
    exact (hRB ⟨a,he⟩) ▸ hMax _
  · intro a b c ha hb hc hne hab hbc
    have hne' : e (.inl a) ≠ e (.inl c) := fun h => hne (Sum.inl.inj (e.injective h))
    exact (eA ha).mp (hHigh _ _ _ (degA ha) (degA hb) (degA hc) hne' ((eA ha).mpr hab) ((eA hb).mpr hbc))
  · intro a b c ha hb hc hne hab hbc
    let a' := e (.inr ⟨a,notSplit ha⟩)
    let b' := e (.inr ⟨b,notSplit hb⟩)
    let c' := e (.inr ⟨c,notSplit hc⟩)
    have hn : a' ≠ c' := fun he => hne (congrArg Subtype.val (Sum.inr.inj (e.injective he)))
    have hR := h.2.2.2.2.1
    exact (hR _ _).mp (hHigh a' b' c' ((hRB _).trans ha) ((hRB _).trans hb) ((hRB _).trans hc) hn
      ((hR _ _).mpr hab) ((hR _ _).mpr hbc))


/-- Every finite 5-Ore graph has minimum degree at least four, the
structural input for the last-composition argument in Lemma 6.3. -/
lemma FiveOre.min_degree {M : Type} [Fintype M] {A : SimpleGraph M} [DecidableRel A.Adj]
    (h : FiveOre A) (v : M) : 4 ≤ A.degree v := by
  let P (U : Type) (J : SimpleGraph U) := ∀ [Fintype U] [DecidableRel J.Adj], ∀ w, 4 ≤ J.degree w
  apply h P _ _ v
  · intro W J hIso _ _ w
    obtain ⟨e⟩ := hIso
    have h := e.degree_eq w
    have h4 : ∀ w : Fin 5, 4 ≤ (⊤ : SimpleGraph (Fin 5)).degree w := by decide
    exact h ▸ h4 (e w)
  · intro M N W A B K x y z S e hA hB hComp _ _ w
    classical
    let : Fintype M := Fintype.ofInjective (fun m => e (.inl m))
      (fun _ _ h => Sum.inl.inj (e.injective h))
    let : Fintype {n : N // n ≠ z} := Fintype.ofInjective (fun n => e (.inr n))
      (fun _ _ h => Sum.inr.inj (e.injective h))
    let : Fintype N := Fintype.ofEquiv _ (Equiv.optionSubtypeNe z)
    obtain ⟨_,hx,hy⟩ := hComp.degree_ends
    obtain ⟨hLeft,hRight⟩ := hComp.other_degrees
    let L := (B.neighborFinset z).filter (fun n => n ∈ S)
    let R := (B.neighborFinset z).filter (fun n => n ∉ S)
    change K.degree (e (.inl x)) = A.degree x - 1 + L.card at hx
    change K.degree (e (.inl y)) = A.degree y - 1 + R.card at hy
    have hL : 0 < L.card := by
      obtain ⟨n,hn,ha⟩ := hComp.2.1
      exact card_pos.mpr ⟨n,mem_filter.mpr ⟨(B.mem_neighborFinset z n).mpr ha,hn⟩⟩
    have hR : 0 < R.card := by
      obtain ⟨n,hn,ha⟩ := hComp.2.2.1
      exact card_pos.mpr ⟨n,mem_filter.mpr ⟨(B.mem_neighborFinset z n).mpr ha,hn⟩⟩
    obtain ⟨a,rfl⟩ := e.surjective w
    cases a with
    | inl a =>
      by_cases e1 : a = x
      · subst a
        have hh := hA x
        omega
      by_cases e2 : a = y
      · subst a
        have hh := hA y
        omega
      rw [hLeft a e1 e2]
      exact hA a
    | inr a =>
      rw [hRight a]
      exact hB a.val


/-- Each new high endpoint sees old highs in at most one factor. This is
the cross-factor obstruction in the induction for Lemma 6.3. -/
lemma OreComposition.no_mixed_highs {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e)
    (hAx : 4 ≤ A.degree x) (hAy : 4 ≤ A.degree y) (hBz : 4 ≤ B.degree z)
    (hMax : ∀ w, K.degree w ≤ 5) (hHigh : HighComponents K)
    {a m : M} (ha : a = x ∨ a = y) (hm : A.degree m = 5)
    {n : {n : N // n ≠ z}} (hn : B.degree n.val = 5) :
    ¬ (K.Adj (e (.inl a)) (e (.inl m)) ∧ K.Adj (e (.inl a)) (e (.inr n))) := by
  have ⟨hx,hy,_,_,_,hxK,hyK⟩ := h.two_two_split hAx hAy hBz (hMax _) (hMax _)
  have e₁ : m ≠ x := fun e => by rw [e,hx] at hm; contradiction
  have e₂ : m ≠ y := fun e => by rw [e,hy] at hm; contradiction
  have haK : K.degree (e (.inl a)) = 5 := ha.elim (fun e => e.symm ▸ hxK) (fun e => e.symm ▸ hyK)
  have hmK := (h.other_degrees.1 m e₁ e₂).trans hm
  have hnK := (h.other_degrees.2 n).trans hn
  have hne : e (.inl m) ≠ e (.inr n) := fun h => by cases e.injective h
  rintro ⟨ham,han⟩
  have hadj := hHigh _ _ _ hmK haK hnK hne ham.symm han
  exact ((h.2.2.2.2.2 m n).mp hadj).2.elim (fun hm => e₁ hm.1) (fun hm => e₂ hm.1)



end BK

namespace BK

open Finset

/-- The complete base and the five forms in Lemma 6.3.
Forms 2 and 4 each have two representatives. -/
inductive OreForm
  | complete | o5 | doubleSame | doubleDifferent | exceptional
  | cycleAll | cycleOne | triangle
  deriving DecidableEq, Repr

namespace OreForm

def size : OreForm → Nat
  | .complete => 5
  | .o5 => 9
  | .doubleSame | .doubleDifferent | .exceptional => 13
  | .cycleAll | .cycleOne | .triangle => 17

def highCount : OreForm → Nat
  | .complete => 0
  | .o5 => 2
  | .doubleSame | .doubleDifferent | .exceptional => 4
  | .cycleAll | .cycleOne | .triangle => 6

private def cliqueEdges (vs : List Nat) : List (Nat × Nat) :=
  vs.flatMap fun v => vs.filterMap fun w => if v < w then some (v,w) else none

private def splitEdges (k : Nat) (between : List (Nat × Nat)) (rest : List (List Nat)) :
    List (Nat × Nat) :=
  between ++ (List.range k).flatMap (fun i =>
    let t := (List.range 3).map fun j => 2*k + 3*i + j
    cliqueEdges t ++ t.flatMap (fun v => [(2*i,v),(2*i+1,v)])) ++
  cliqueEdges ((List.range rest.length).map fun r => 5*k+r) ++
  rest.zipIdx.flatMap fun (hs,r) => hs.map fun h => (h,5*k+r)

def edges : OreForm → List (Nat × Nat)
  | .complete => cliqueEdges [0,1,2,3,4]
  | .o5 => splitEdges 1 [] [[0],[0],[1],[1]]
  | .doubleSame => splitEdges 2 [(0,2)] [[0,2],[1,3],[1,3]]
  | .doubleDifferent => splitEdges 2 [(0,2)] [[0,3],[1,2],[1,3]]
  | .exceptional =>
    [(0,2),(1,3),(11,12),(11,0),(12,1)] ++ cliqueEdges [4,5,6] ++
    [(4,0),(4,1),(5,0),(5,1),(6,0),(6,1)] ++ cliqueEdges [7,8,9,10] ++
    [(7,2),(8,2),(9,3),(10,3),(11,2),(11,3),(12,2),(12,3)]
  | .cycleAll => splitEdges 3 [(0,2),(3,4),(5,1)] [[0,3,5],[1,2,4]]
  | .cycleOne => splitEdges 3 [(0,2),(3,4),(5,1)] [[0,2,5],[1,3,4]]
  | .triangle => splitEdges 3 [(0,2),(0,4),(2,4)] [[1,3,5],[1,3,5]]

/-- Bit masks used to evaluate adjacency in the finite checks. -/
private def adjRows : OreForm → Array Nat
  | .complete => #[30, 29, 27, 23, 15]
  | .o5 => #[124, 412, 27, 23, 15, 449, 417, 354, 226]
  | .doubleSame => #[1140, 6256, 1921, 7040, 99, 83, 51, 780, 652, 396, 6149, 5130, 3082]
  | .doubleDifferent => #[1140, 6256, 2945, 6016, 99, 83, 51, 780, 652, 396, 6153, 5126, 3082]
  | .exceptional => #[2164, 4216, 6529, 7682, 99, 83, 51, 1796, 1668, 1416, 904, 4109, 2062]
  | .cycleAll => #[33220, 66016, 69121, 36368, 94216, 61442, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65577, 32790]
  | .cycleOne => #[33220, 66016, 36353, 69136, 94216, 61442, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65573, 32794]
  | .triangle => #[468, 98752, 3601, 101888, 28677, 126976, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65578, 32810]

def adjacent (s : OreForm) (a b : Nat) : Bool :=
  (s.adjRows[a]?.getD 0).testBit b

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private lemma adjacent_iff (s : OreForm) (a b : Fin s.size) :
    s.adjacent a b = true ↔ (a.val,b.val) ∈ s.edges ∨ (b.val,a.val) ∈ s.edges := by
  revert a b
  cases s <;> decide +kernel

def graph (s : OreForm) : SimpleGraph (Fin s.size) where
  Adj a b := s.adjacent a b = true
  symm := ⟨by
    intro a b
    rw [adjacent_iff, adjacent_iff, or_comm]
    exact id⟩
  loopless := ⟨by revert s; intro s; cases s <;> decide +kernel⟩

instance (s : OreForm) : DecidableRel s.graph.Adj :=
  fun a b => inferInstanceAs (Decidable (s.adjacent a b = true))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma degree_graph (s : OreForm) (a : Fin s.size) :
    s.graph.degree a = if a.val < s.highCount then 5 else 4 := by
  revert a
  cases s <;> decide +kernel

lemma complete_adj (a b : Fin (size .complete)) :
    (graph .complete).Adj a b ↔ a ≠ b := by
  revert a b
  decide

end OreForm

namespace OreForm

private def cluster (vertices : List Nat) (edge : Nat → Nat → Bool) : Bool :=
  vertices.all fun a => vertices.all fun b => vertices.all fun c =>
    !(a != c && edge a b && edge b c) || edge a c

private lemma cluster_of_embedding {W : Type} [Fintype W] {K : SimpleGraph W}
    [DecidableRel K.Adj] {vs : List Nat} {edge : Nat → Nat → Bool} {f : Nat → W}
    (h : HighComponents K) (hd : ∀ a ∈ vs, K.degree (f a) = 5)
    (hi : ∀ a ∈ vs, ∀ b ∈ vs, f a = f b → a = b)
    (he : ∀ a ∈ vs, ∀ b ∈ vs, edge a b = true ↔ K.Adj (f a) (f b)) :
    cluster vs edge = true := by
  simp only [cluster, List.all_eq_true]
  intro a ha b hb c hc
  rw [Bool.or_eq_true]
  by_cases e : a = c
  · left
    simp [e]
  by_cases e₁ : edge a b = true
  · by_cases e₂ : edge b c = true
    · right
      exact (he a ha c hc).mpr
        (h _ _ _ (hd a ha) (hd b hb) (hd c hc) (fun hf => e (hi a ha c hc hf))
          ((he a ha b hb).mp e₁) ((he b hb c hc).mp e₂))
    · left
      simp [Bool.eq_false_iff.mpr e₂]
  · left
    simp [Bool.eq_false_iff.mpr e₁]

private def leftEdge (s : OreForm) (x y a b : Nat) : Bool :=
  s.adjacent a b && !((a == x && b == y) || (a == y && b == x))

private def inPart (p q v : Nat) : Bool := v == p || v == q

private def rightEdge (s : OreForm) (z p q a b : Nat) : Bool :=
  if a < s.size then
    if b < s.size then s.adjacent a b
    else s.adjacent z a && (if b == s.size then inPart p q a else !inPart p q a)
  else if b < s.size then
    s.adjacent z b && (if a == s.size then inPart p q b else !inPart p q b)
  else false

/-- Necessary conditions on the edge side of a composition. -/
private def leftOK (s : OreForm) (x y : Nat) : Bool :=
  decide (x < s.size ∧ y < s.size ∧ s.highCount ≤ x ∧ s.highCount ≤ y) &&
  s.adjacent x y && cluster (x :: y :: List.range s.highCount) (leftEdge s x y)

/-- Necessary conditions on the split side of a composition. -/
private def rightOK (s : OreForm) (z p q : Nat) : Bool :=
  decide (z < s.size ∧ p < s.size ∧ q < s.size ∧ s.highCount ≤ z ∧ p ≠ q) &&
  s.adjacent z p && s.adjacent z q &&
  cluster (s.size :: (s.size+1) :: List.range s.highCount) (rightEdge s z p q)

private def leftHit (s : OreForm) (a : Nat) : Bool :=
  (List.range s.highCount).any (s.adjacent a)

private def rightHit (s : OreForm) (z p q : Nat) (part : Bool) : Bool :=
  (List.range s.highCount).any fun a => s.adjacent z a && (inPart p q a == part)

private def noMixed (a b : OreForm) (x y z p q : Nat) : Bool :=
  !(leftHit a x && rightHit b z p q true) && !(leftHit a y && rightHit b z p q false)

private def leftCases (s : OreForm) : List (Nat × Nat) :=
  if s == .complete then [(0,1)] else
  (List.range s.size).flatMap fun x =>
    (List.range s.size).filterMap fun y => if leftOK s x y then some (x,y) else none

private def rightCases (s : OreForm) : List (Nat × Nat × Nat) :=
  if s == .complete then [(0,1,2)] else
  (List.range s.size).flatMap fun z => (List.range s.size).flatMap fun p =>
    (List.range s.size).filterMap fun q => if rightOK s z p q then some (z,p,q) else none

private def leftCaseData : OreForm → List (Nat × Nat)
  | .complete => [(0, 1)]
  | .o5 => [(5, 7), (5, 8), (6, 7), (6, 8), (7, 5), (7, 6), (8, 5), (8, 6)]
  | .doubleSame => []
  | .doubleDifferent => []
  | .exceptional => []
  | .cycleAll => []
  | .cycleOne => []
  | .triangle => []

private def rightCaseData : OreForm → List (Nat × Nat × Nat)
  | .complete => [(0, 1, 2)]
  | .o5 => [(2, 0, 3), (2, 0, 4), (2, 1, 3), (2, 1, 4), (2, 3, 0), (2, 3, 1), (2, 4, 0), (2, 4, 1), (3, 0, 2), (3, 0, 4), (3, 1, 2), (3, 1, 4), (3, 2, 0), (3, 2, 1), (3, 4, 0), (3, 4, 1), (4, 0, 2), (4, 0, 3), (4, 1, 2), (4, 1, 3), (4, 2, 0), (4, 2, 1), (4, 3, 0), (4, 3, 1), (5, 0, 6), (5, 0, 7), (5, 0, 8), (5, 6, 0), (5, 6, 7), (5, 6, 8), (5, 7, 0), (5, 7, 6), (5, 7, 8), (5, 8, 0), (5, 8, 6), (5, 8, 7), (6, 0, 5), (6, 0, 7), (6, 0, 8), (6, 5, 0), (6, 5, 7), (6, 5, 8), (6, 7, 0), (6, 7, 5), (6, 7, 8), (6, 8, 0), (6, 8, 5), (6, 8, 7), (7, 1, 5), (7, 1, 6), (7, 1, 8), (7, 5, 1), (7, 5, 6), (7, 5, 8), (7, 6, 1), (7, 6, 5), (7, 6, 8), (7, 8, 1), (7, 8, 5), (7, 8, 6), (8, 1, 5), (8, 1, 6), (8, 1, 7), (8, 5, 1), (8, 5, 6), (8, 5, 7), (8, 6, 1), (8, 6, 5), (8, 6, 7), (8, 7, 1), (8, 7, 5), (8, 7, 6)]
  | .doubleSame => [(10, 0, 2), (10, 2, 0), (10, 11, 12), (10, 12, 11), (11, 1, 10), (11, 1, 12), (11, 3, 10), (11, 3, 12), (11, 10, 1), (11, 10, 3), (11, 12, 1), (11, 12, 3), (12, 1, 10), (12, 1, 11), (12, 3, 10), (12, 3, 11), (12, 10, 1), (12, 10, 3), (12, 11, 1), (12, 11, 3)]
  | .doubleDifferent => [(12, 1, 10), (12, 1, 11), (12, 3, 10), (12, 3, 11), (12, 10, 1), (12, 10, 3), (12, 11, 1), (12, 11, 3)]
  | .exceptional => []
  | .cycleAll => []
  | .cycleOne => []
  | .triangle => []

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem leftCaseData_eq (s : OreForm) : leftCaseData s = leftCases s := by
  cases s <;> decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem rightCaseData_eq (s : OreForm) : rightCaseData s = rightCases s := by
  cases s <;> decide +kernel

private def unskip (z w : Nat) : Nat := if w < z then w else w+1

private def patchEdge (a b : OreForm) (x y z p q u v : Nat) : Bool :=
  let liftRight := fun w => unskip z (w-a.size)
  let cross := fun i j => b.adjacent z j &&
    ((i == x && inPart p q j) || (i == y && !inPart p q j))
  if u < a.size then
    if v < a.size then leftEdge a x y u v else cross u (liftRight v)
  else if v < a.size then cross v (liftRight u)
  else b.adjacent (liftRight u) (liftRight v)


private structure Witness where
  target : OreForm
  perm : List Nat

/-- Vertex bijections for the surviving compositions. `checkedCases` checks coverage and every bijection. -/
private def witnesses : OreForm → OreForm → List ((Nat × Nat × Nat × Nat × Nat) × Witness)
  | .complete, .complete => [
    ((0,1,0,1,2),⟨.o5, [0, 1, 2, 3, 4, 5, 6, 7, 8]⟩)
  ]
  | .complete, .o5 => [
    ((0,1,2,3,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,2,3,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,2,4,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,2,4,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,2,0,3),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,2,0,4),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,2,1,3),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,2,1,4),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,3,2,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,3,2,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,3,4,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,3,4,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,3,0,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,3,0,4),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,3,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,3,1,4),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,4,2,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,4,2,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,4,3,0),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,4,3,1),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,4,0,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 11, 12, 7, 8, 9, 10]⟩),
    ((0,1,4,0,3),⟨.exceptional, [0, 1, 4, 5, 6, 2, 3, 12, 11, 7, 8, 9, 10]⟩),
    ((0,1,4,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 11, 12, 9, 10, 7, 8]⟩),
    ((0,1,4,1,3),⟨.exceptional, [0, 1, 4, 5, 6, 3, 2, 12, 11, 9, 10, 7, 8]⟩),
    ((0,1,5,6,7),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,5,6,8),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,5,6,0),⟨.doubleSame, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,5,7,6),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,5,7,8),⟨.doubleSame, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,5,7,0),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,5,8,6),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,5,8,7),⟨.doubleSame, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,5,8,0),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,5,0,6),⟨.doubleSame, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,5,0,7),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,5,0,8),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,6,5,7),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,6,5,8),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,6,5,0),⟨.doubleSame, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,6,7,5),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,6,7,8),⟨.doubleSame, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,6,7,0),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,6,8,5),⟨.doubleDifferent, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,6,8,7),⟨.doubleSame, [1, 0, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,6,8,0),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,6,0,5),⟨.doubleSame, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 10, 11, 12]⟩),
    ((0,1,6,0,7),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 10, 12]⟩),
    ((0,1,6,0,8),⟨.doubleDifferent, [0, 1, 4, 5, 6, 2, 3, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,7,5,6),⟨.doubleSame, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,7,5,8),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,7,5,1),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,7,6,5),⟨.doubleSame, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,7,6,8),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,7,6,1),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,7,8,5),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,7,8,6),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,7,8,1),⟨.doubleSame, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,7,1,5),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,7,1,6),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,7,1,8),⟨.doubleSame, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,8,5,6),⟨.doubleSame, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,8,5,7),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,8,5,1),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,8,6,5),⟨.doubleSame, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,8,6,7),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,8,6,1),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,8,7,5),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,8,7,6),⟨.doubleDifferent, [1, 0, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,8,7,1),⟨.doubleSame, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩),
    ((0,1,8,1,5),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 10, 12, 11]⟩),
    ((0,1,8,1,6),⟨.doubleDifferent, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 12, 10, 11]⟩),
    ((0,1,8,1,7),⟨.doubleSame, [0, 1, 4, 5, 6, 3, 2, 7, 8, 9, 11, 12, 10]⟩)
  ]
  | .complete, .doubleSame => [
    ((0,1,10,11,12),⟨.triangle, [1, 0, 6, 7, 8, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,10,12,11),⟨.triangle, [1, 0, 6, 7, 8, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,10,0,2),⟨.triangle, [0, 1, 6, 7, 8, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,10,2,0),⟨.triangle, [0, 1, 6, 7, 8, 2, 3, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,11,10,1),⟨.cycleOne, [1, 0, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,11,10,3),⟨.cycleOne, [1, 0, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,11,12,1),⟨.cycleOne, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,11,12,3),⟨.cycleOne, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,11,1,10),⟨.cycleOne, [1, 0, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,11,1,12),⟨.cycleOne, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,11,3,10),⟨.cycleOne, [1, 0, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,11,3,12),⟨.cycleOne, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,12,10,1),⟨.cycleOne, [1, 0, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,12,10,3),⟨.cycleOne, [1, 0, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,11,1),⟨.cycleOne, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,11,3),⟨.cycleOne, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,12,1,10),⟨.cycleOne, [1, 0, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,12,1,11),⟨.cycleOne, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,3,10),⟨.cycleOne, [1, 0, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,3,11),⟨.cycleOne, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩)
  ]
  | .complete, .doubleDifferent => [
    ((0,1,12,10,1),⟨.cycleAll, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,12,10,3),⟨.cycleOne, [3, 2, 9, 10, 11, 1, 0, 5, 4, 6, 7, 8, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,11,1),⟨.cycleOne, [2, 3, 9, 10, 11, 1, 0, 5, 4, 6, 7, 8, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,11,3),⟨.cycleAll, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩),
    ((0,1,12,1,10),⟨.cycleAll, [0, 1, 6, 7, 8, 3, 2, 4, 5, 9, 10, 11, 12, 13, 14, 15, 16]⟩),
    ((0,1,12,1,11),⟨.cycleOne, [2, 3, 9, 10, 11, 1, 0, 5, 4, 6, 7, 8, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,3,10),⟨.cycleOne, [3, 2, 9, 10, 11, 1, 0, 5, 4, 6, 7, 8, 12, 13, 14, 16, 15]⟩),
    ((0,1,12,3,11),⟨.cycleAll, [0, 1, 6, 7, 8, 4, 5, 3, 2, 12, 13, 14, 9, 10, 11, 16, 15]⟩)
  ]
  | .o5, .complete => [
    ((5,7,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 11, 3, 12, 7, 8, 9, 10]⟩),
    ((5,8,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 11, 12, 3, 7, 8, 9, 10]⟩),
    ((6,7,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 11, 2, 3, 12, 7, 8, 9, 10]⟩),
    ((6,8,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 11, 2, 12, 3, 7, 8, 9, 10]⟩),
    ((7,5,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 11, 3, 12, 9, 10, 7, 8]⟩),
    ((8,5,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 2, 11, 12, 3, 9, 10, 7, 8]⟩),
    ((7,6,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 11, 2, 3, 12, 9, 10, 7, 8]⟩),
    ((8,6,0,1,2),⟨.exceptional, [0, 1, 4, 5, 6, 11, 2, 12, 3, 9, 10, 7, 8]⟩)
  ]
  | _, _ => []

private def witness (a b : OreForm) (x y z p q : Nat) : Option Witness :=
  ((witnesses a b).lookup (x,y,z,p,q))

private def Witness.image (w : Witness) (i : Nat) : Nat := w.perm[i]?.getD 0

private def Witness.valid (w : Witness) (a b : OreForm) (x y z p q : Nat) : Bool :=
  let indices := List.range (a.size + (b.size - 1))
  !(w.target == .complete) && (w.target.size == indices.length) &&
    indices.all (fun i => w.image i < w.target.size) &&
    indices.all (fun i => indices.all (fun j => (i == j) == (w.image i == w.image j))) &&
    indices.all (fun i => indices.all (fun j =>
      patchEdge a b x y z p q i j == w.target.adjacent (w.image i) (w.image j)))

private def checkCases (a b : OreForm) : Bool :=
  (leftCaseData a).all fun (x,y) => (rightCaseData b).all fun (z,p,q) =>
    !noMixed a b x y z p q || ((witness a b x y z p q).any (fun w => w.valid a b x y z p q))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checkedCases (a b : OreForm) : checkCases a b = true := by
  cases a <;> cases b <;> decide +kernel


private lemma leftCases_mem {s : OreForm} {x y : Nat} (h : leftOK s x y = true)
    (hc : s = .complete → x = 0 ∧ y = 1) : (x,y) ∈ leftCases s := by
  by_cases hs : s = .complete
  · obtain ⟨rfl,rfl⟩ := hc hs
    subst s
    decide
  have ⟨hx,hy,_,_⟩ := (by simpa [leftOK] using h :
    ((x < s.size ∧ y < s.size ∧ s.highCount ≤ x ∧ s.highCount ≤ y) ∧
      s.adjacent x y = true) ∧ cluster (x :: y :: List.range s.highCount) (leftEdge s x y) = true).1.1
  simp only [leftCases, beq_iff_eq, if_neg hs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨x,hx,y,hy,by simp [h]⟩

private lemma rightCases_mem {s : OreForm} {z p q : Nat} (h : rightOK s z p q = true)
    (hc : s = .complete → z = 0 ∧ p = 1 ∧ q = 2) : (z,p,q) ∈ rightCases s := by
  by_cases hs : s = .complete
  · obtain ⟨rfl,rfl,rfl⟩ := hc hs
    subst s
    decide
  have ⟨hz,hp,hq,_,_⟩ : z < s.size ∧ p < s.size ∧ q < s.size ∧ s.highCount ≤ z ∧ p ≠ q :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  simp only [rightCases, beq_iff_eq, if_neg hs, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  exact ⟨z,hz,p,hp,q,hq,by simp [h]⟩

private lemma getWitness {a b : OreForm} {x y z p q : Nat}
    (hl : (x,y) ∈ leftCases a) (hr : (z,p,q) ∈ rightCases b)
    (hm : noMixed a b x y z p q = true) :
    ∃ w : Witness, w.valid a b x y z p q = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (checkedCases a b) _
    (leftCaseData_eq a ▸ hl)) _ (rightCaseData_eq b ▸ hr)
  simp only [hm, Bool.not_true, Bool.false_or] at h
  cases hw : witness a b x y z p q with
  | none => simp [hw] at h
  | some w => exact ⟨w, by simpa [hw] using h⟩

private lemma swap_three {V : Type} [DecidableEq V] {a b c x y z : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ f : Equiv.Perm V, f a = x ∧ f b = y ∧ f c = z := by
  let f := Equiv.swap a x
  have fa : f a = x := Equiv.swap_apply_left _ _
  let g := Equiv.swap (f b) y
  have gx : g x = x := Equiv.swap_apply_of_ne_of_ne
    (fun h => hab (f.injective (fa.trans h))) hxy
  have gb : g (f b) = y := Equiv.swap_apply_left _ _
  let e := f.trans g
  have ea : e a = x := by change g (f a) = x; rw [fa,gx]
  have eb : e b = y := gb
  let k := Equiv.swap (e c) z
  refine ⟨e.trans k, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change k (e a) = x
    rw [ea, Equiv.swap_apply_of_ne_of_ne (fun h => hac (e.injective (ea.trans h))) hxz]
  · change k (e b) = y
    rw [eb, Equiv.swap_apply_of_ne_of_ne (fun h => hbc (e.injective (eb.trans h))) hyz]

private lemma swap_two {V : Type} [DecidableEq V] {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ f : Equiv.Perm V, f a = x ∧ f b = y := by
  let f := Equiv.swap a x
  have fa : f a = x := Equiv.swap_apply_left _ _
  let g := Equiv.swap (f b) y
  refine ⟨f.trans g, ?_, Equiv.swap_apply_left _ _⟩
  change g (f a) = x
  rw [fa, Equiv.swap_apply_of_ne_of_ne (fun h => hab (f.injective (fa.trans h))) hxy]

private def completePerm (f : Equiv.Perm (Fin (size .complete))) :
    graph .complete ≃g graph .complete :=
  { toEquiv := f
    map_rel_iff' := by
      intro a b
      change (graph .complete).Adj (f a) (f b) ↔ (graph .complete).Adj a b
      rw [complete_adj,complete_adj]
      exact not_congr f.injective.eq_iff }

private theorem normalizeLeft {V : Type} {J : SimpleGraph V} {s : OreForm}
    (f : J ≃g s.graph) {x y : V} (hxy : x ≠ y) :
    ∃ g : J ≃g s.graph, s = .complete → (g x).val = 0 ∧ (g y).val = 1 := by
  by_cases hs : s = .complete
  · subst s
    obtain ⟨e,hx,hy⟩ := swap_two (x := (0 : Fin 5)) (y := 1)
      (fun h => hxy (f.injective h)) (by decide)
    exact ⟨f.trans (completePerm e), fun _ => ⟨congrArg Fin.val hx,congrArg Fin.val hy⟩⟩
  · exact ⟨f, fun h => (hs h).elim⟩

private theorem normalizeRight {V : Type} {J : SimpleGraph V} {s : OreForm}
    (f : J ≃g s.graph) {z p q : V} (hzp : z ≠ p) (hzq : z ≠ q) (hpq : p ≠ q) :
    ∃ g : J ≃g s.graph, s = .complete → (g z).val = 0 ∧ (g p).val = 1 ∧ (g q).val = 2 := by
  by_cases hs : s = .complete
  · subst s
    obtain ⟨e,hz,hp,hq⟩ := swap_three (x := (0 : Fin 5)) (y := 1) (z := 2)
      (fun h => hzp (f.injective h)) (fun h => hzq (f.injective h)) (fun h => hpq (f.injective h))
      (by decide) (by decide) (by decide)
    exact ⟨f.trans (completePerm e), fun _ =>
      ⟨congrArg Fin.val hz,congrArg Fin.val hp,congrArg Fin.val hq⟩⟩
  · exact ⟨f, fun h => (hs h).elim⟩


private lemma size_pos (s : OreForm) : 0 < s.size := by cases s <;> decide +kernel

private lemma highCount_lt (s : OreForm) : s.highCount < s.size := by cases s <;> decide +kernel

private def rightIndex (a : OreForm) (z v : Nat) : Nat :=
  a.size + (if v < z then v else v-1)

private def patchIndex (a b : OreForm) (z : Fin b.size) :
    (Fin a.size ⊕ {n : Fin b.size // n ≠ z}) ≃ Fin (a.size + (b.size-1)) where
  toFun
    | .inl a' => ⟨a'.val,by have := a'.isLt; omega⟩
    | .inr n => ⟨rightIndex a z.val n.val.val, by
        have hn := n.val.isLt
        have hz := z.isLt
        have hne : n.val.val ≠ z.val := fun h => n.property (Fin.ext h)
        unfold rightIndex
        split <;> omega⟩
  invFun i :=
    if h : i.val < a.size then .inl ⟨i.val,h⟩
    else .inr ⟨⟨if i.val-a.size < z.val then i.val-a.size else i.val-a.size+1, by
      have hi := i.isLt
      split <;> omega⟩, fun he => by
        have he' := congrArg Fin.val he
        dsimp at he'
        split at he' <;> omega⟩
  left_inv := by
    intro i
    cases i with
    | inl v => simp [v.isLt]
    | inr n =>
      have hne : n.val.val ≠ z.val := fun h => n.property (Fin.ext h)
      have h : ¬ rightIndex a z.val n.val.val < a.size := by
        unfold rightIndex
        omega
      dsimp only
      rw [dif_neg h]
      congr 1
      apply Subtype.ext
      apply Fin.ext
      dsimp
      unfold rightIndex
      split <;> split <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    dsimp only
    by_cases h : i.val < a.size
    · rw [dif_pos h]
    · rw [dif_neg h]
      dsimp [rightIndex]
      split <;> first | omega | (split <;> omega)

private lemma patchIndex_left (a b : OreForm) (z : Fin b.size) (m : Fin a.size) :
    (patchIndex a b z (.inl m)).val = m.val := rfl

private lemma patchIndex_right (a b : OreForm) (z : Fin b.size)
    (n : {n : Fin b.size // n ≠ z}) :
    (patchIndex a b z (.inr n)).val = rightIndex a z.val n.val.val := rfl

private lemma lift_right (a : OreForm) {z n : Nat} (hne : n ≠ z) :
    unskip z (rightIndex a z n-a.size) = n := by
  unfold unskip rightIndex
  split <;> split <;> omega

private lemma leftEdge_iff (a : OreForm) (x y u v : Fin a.size) :
    leftEdge a x.val y.val u.val v.val = true ↔
      a.graph.Adj u v ∧ s(u,v) ≠ s(x,y) := by
  simp [leftEdge, graph, Sym2.eq_iff, Fin.ext_iff]
  tauto

private lemma patchEdge_iff {W : Type} {K : SimpleGraph W}
    {a b : OreForm} {x y : Fin a.size} {z p q : Fin b.size}
    {e : Fin a.size ⊕ {n : Fin b.size // n ≠ z} ≃ W}
    (h : OreComposition a.graph b.graph K x y z ({p,q} : Set (Fin b.size)) e)
    (u v : Fin a.size ⊕ {n : Fin b.size // n ≠ z}) :
    patchEdge a b x.val y.val z.val p.val q.val
      (patchIndex a b z u).val (patchIndex a b z v).val = true ↔ K.Adj (e u) (e v) := by
  have hr (n : {n : Fin b.size // n ≠ z}) : ¬ rightIndex a z.val n.val.val < a.size := by
    unfold rightIndex
    omega
  have hLift (n : {n : Fin b.size // n ≠ z}) :
      unskip z.val (rightIndex a z.val n.val.val-a.size) = n.val.val :=
    lift_right a (fun (h : n.val.val = z.val) => n.property (Fin.ext h))
  have hex (m : Fin a.size) (n : {n : Fin b.size // n ≠ z}) :
      (b.adjacent z.val n.val.val &&
      ((m.val == x.val && inPart p.val q.val n.val.val) ||
      (m.val == y.val && !inPart p.val q.val n.val.val))) = true ↔
      K.Adj (e (.inl m)) (e (.inr n)) := by
    rw [h.2.2.2.2.2]
    simp [inPart, graph, Fin.ext_iff, or_assoc]
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      simp only [patchEdge, patchIndex_left, u.isLt, v.isLt, if_true]
      exact (leftEdge_iff a x y u v).trans (h.2.2.2.1 u v).symm
    | inr v =>
      simpa only [patchEdge, patchIndex_left, patchIndex_right, u.isLt, hr v, if_true, if_false,
        hLift] using hex u v
  | inr u =>
    cases v with
    | inl v =>
      rw [K.adj_comm]
      simpa only [patchEdge, patchIndex_left, patchIndex_right, v.isLt, hr u, if_true, if_false,
        hLift] using hex v u
    | inr v =>
      simpa only [patchEdge, patchIndex_right, hr u, hr v, if_false, hLift, graph] using
        (h.2.2.2.2.1 u v).symm

private noncomputable def Witness.iso {W : Type} {K : SimpleGraph W}
    {a b : OreForm} {x y : Fin a.size} {z p q : Fin b.size}
    {e : Fin a.size ⊕ {n : Fin b.size // n ≠ z} ≃ W}
    (h : OreComposition a.graph b.graph K x y z ({p,q} : Set (Fin b.size)) e)
    {w : Witness} (hw : w.valid a b x.val y.val z.val p.val q.val = true) :
    K ≃g w.target.graph := by
  classical
  simp only [Witness.valid, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.length_range] at hw
  obtain ⟨⟨⟨⟨_, hsize⟩, hbounds⟩, hinj⟩, hadj⟩ := hw
  let f (v : Fin (a.size+(b.size-1))) : Fin w.target.size :=
    ⟨w.image v.val, of_decide_eq_true (List.all_eq_true.mp hbounds _ (List.mem_range.mpr v.isLt))⟩
  have hf : Function.Injective f := by
    intro i j h
    have he := List.all_eq_true.mp (List.all_eq_true.mp hinj _ (List.mem_range.mpr i.isLt))
      _ (List.mem_range.mpr j.isLt)
    have hiv : w.image i.val = w.image j.val := congrArg Fin.val h
    exact Fin.ext (by simpa [hiv] using he)
  let equiv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hf, by simpa using hsize.symm⟩)
  let index := e.symm.trans (patchIndex a b z)
  refine {toEquiv := index.trans equiv, map_rel_iff' := ?_}
  intro u v
  let i := index u
  let j := index v
  have ha := List.all_eq_true.mp (List.all_eq_true.mp hadj _ (List.mem_range.mpr i.isLt))
    _ (List.mem_range.mpr j.isLt)
  have he : patchEdge a b x.val y.val z.val p.val q.val i.val j.val =
      w.target.adjacent (w.image i.val) (w.image j.val) := by simpa using ha
  change w.target.adjacent (w.image i.val) (w.image j.val) = true ↔ K.Adj u v
  rw [← he]
  simpa [i,j,index] using patchEdge_iff h (e.symm u) (e.symm v)


private lemma low_of_degree {s : OreForm} {v : Fin s.size} (h : s.graph.degree v = 4) :
    s.highCount ≤ v.val := by
  rw [degree_graph] at h
  split at h <;> omega

private theorem compositionCertified {W : Type} [Fintype W] [DecidableEq W]
    {K : SimpleGraph W} [DecidableRel K.Adj]
    {a b : OreForm} {x y : Fin a.size} {z p q : Fin b.size}
    {e : Fin a.size ⊕ {n : Fin b.size // n ≠ z} ≃ W}
    (h : OreComposition a.graph b.graph K x y z ({p,q} : Set (Fin b.size)) e)
    (hp : b.graph.Adj z p) (hq : b.graph.Adj z q) (hpq : p ≠ q)
    (hMax : ∀ w, K.degree w ≤ 5) (hHigh : HighComponents K)
    (hnl : a = .complete → x.val = 0 ∧ y.val = 1)
    (hnr : b = .complete → z.val = 0 ∧ p.val = 1 ∧ q.val = 2) :
    ∃ s : OreForm, s ≠ .complete ∧ Nonempty (K ≃g s.graph) := by
  have minDegree (s : OreForm) (i : Fin s.size) : 4 ≤ s.graph.degree i := by
    rw [degree_graph]; split <;> decide
  obtain ⟨hdx,hdy,hdz,_,_,hxK,hyK⟩ := h.two_two_split (minDegree a x) (minDegree a y)
    (minDegree b z) (hMax _) (hMax _)
  have hlx := low_of_degree hdx
  have hly := low_of_degree hdy
  have hlz := low_of_degree hdz
  let left (i : Nat) : Fin a.size := ⟨i % a.size, Nat.mod_lt _ (size_pos _)⟩
  have left_val {i : Nat} (hi : i < a.size) : (left i).val = i := Nat.mod_eq_of_lt hi
  let lv := x.val :: y.val :: List.range a.highCount
  have lv_lt {i : Nat} (hi : i ∈ lv) : i < a.size := by
    simp only [lv,List.mem_cons,List.mem_range] at hi
    rcases hi with rfl | rfl | hi
    · exact x.isLt
    · exact y.isLt
    · exact hi.trans (highCount_lt a)
  have left_k {i : Nat} (hi : i ∈ lv) : K.degree (e (.inl (left i))) = 5 := by
    have hi' := left_val (lv_lt hi)
    simp only [lv,List.mem_cons,List.mem_range] at hi
    rcases hi with rfl | rfl | hi
    · rwa [Fin.ext hi']
    · rwa [Fin.ext hi']
    · rw [h.other_degrees.1 _ (fun eq => by rw [eq] at hi'; omega)
        (fun eq => by rw [eq] at hi'; omega), degree_graph, if_pos (by omega)]
  have hLeft : leftOK a x.val y.val = true := by
    simp only [leftOK, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨x.isLt,y.isLt,hlx,hly⟩, h.1⟩, ?_⟩
    apply cluster_of_embedding (f := fun i => e (.inl (left i))) hHigh
    · exact fun _ hi => left_k hi
    · intro i hi j hj hij
      have he := congrArg Fin.val (Sum.inl.inj (e.injective hij))
      rwa [left_val (lv_lt hi),left_val (lv_lt hj)] at he
    · intro i hi j hj
      rw [h.2.2.2.1, ← leftEdge_iff, left_val (lv_lt hi),left_val (lv_lt hj)]
  let right (i : Nat) : Fin a.size ⊕ {n : Fin b.size // n ≠ z} :=
    if hi : i < b.highCount then
      .inr ⟨⟨i,hi.trans (highCount_lt b)⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    else if i = b.size then .inl x else .inl y
  have right_old {i : Nat} (hi : i < b.highCount) :
      ∃ n : {n : Fin b.size // n ≠ z}, n.val.val = i ∧ right i = .inr n := by
    simp only [right, dif_pos hi]
    exact ⟨_,rfl,rfl⟩
  have right_x : right b.size = .inl x := by
    have := highCount_lt b
    simp [right, show ¬ b.size < b.highCount by omega]
  have right_y : right (b.size+1) = .inl y := by
    have := highCount_lt b
    simp [right, show ¬ b.size+1 < b.highCount by omega]
  let rv := b.size :: (b.size+1) :: List.range b.highCount
  have rv_cases {i : Nat} (hi : i ∈ rv) : i = b.size ∨ i = b.size+1 ∨ i < b.highCount := by
    simpa [rv] using hi
  have right_k {i : Nat} (hi : i ∈ rv) : K.degree (e (right i)) = 5 := by
    rcases rv_cases hi with rfl | rfl | hi
    · rwa [right_x]
    · rwa [right_y]
    · obtain ⟨n,hn,he⟩ := right_old hi
      rw [he, h.other_degrees.2, degree_graph, hn, if_pos hi]
  have hxy : x ≠ y := h.1.ne
  have right_inj {i j : Nat} (hi : i ∈ rv) (hj : j ∈ rv) (hh : right i = right j) :
      i = j := by
    rcases rv_cases hi with rfl | rfl | hi <;> rcases rv_cases hj with rfl | rfl | hj
    all_goals try rfl
    all_goals try obtain ⟨n,hn,he⟩ := right_old hi
    all_goals try obtain ⟨m,hm,hf⟩ := right_old hj
    all_goals try rw [he] at hh
    all_goals try rw [hf] at hh
    all_goals simp only [right_x, right_y, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, hxy, hxy.symm] at hh
    rw [← hn, ← hm, hh]
  have noXY : ¬ K.Adj (e (.inl x)) (e (.inl y)) := fun hxy' =>
    (h.2.2.2.1 x y).mp hxy' |>.2 rfl
  have crossX (n : {n : Fin b.size // n ≠ z}) :
      K.Adj (e (.inl x)) (e (.inr n)) ↔
      (b.adjacent z.val n.val.val && inPart p.val q.val n.val.val) = true := by
    rw [h.2.2.2.2.2]
    simp [hxy, graph, inPart, Fin.ext_iff]
  have crossY (n : {n : Fin b.size // n ≠ z}) :
      K.Adj (e (.inl y)) (e (.inr n)) ↔
      (b.adjacent z.val n.val.val && !inPart p.val q.val n.val.val) = true := by
    rw [h.2.2.2.2.2]
    simp [hxy.symm, graph, inPart, Fin.ext_iff]
  have hRight : rightOK b z.val p.val q.val = true := by
    simp only [rightOK, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨z.isLt,p.isLt,q.isLt,hlz,fun he => hpq (Fin.ext he)⟩, hp⟩, hq⟩, ?_⟩
    apply cluster_of_embedding (f := fun i => e (right i)) hHigh
      (fun _ hi => right_k hi) (fun _ hi _ hj he => right_inj hi hj (e.injective he))
    intro i hi j hj
    have hb := highCount_lt b
    have noYX : ¬ K.Adj (e (.inl y)) (e (.inl x)) := fun ha => noXY ha.symm
    rcases rv_cases hi with rfl | rfl | hi <;> rcases rv_cases hj with rfl | rfl | hj
    all_goals try obtain ⟨n,hn,he⟩ := right_old hi
    all_goals try obtain ⟨m,hm,hf⟩ := right_old hj
    all_goals try rw [he]
    all_goals try rw [hf]
    all_goals simp only [right_x,right_y,rightEdge, not_lt.mpr (Nat.le_refl b.size),
      show ¬ b.size+1 < b.size by omega, if_false, show b.size+1 ≠ b.size by omega,
      beq_self_eq_true, beq_iff_eq, if_true, Bool.false_eq_true, SimpleGraph.irrefl, noXY,noYX]
    · simpa [hj.trans hb, hm] using (crossX m).symm
    · simpa [hj.trans hb, hm] using (crossY m).symm
    · rw [K.adj_comm]
      simpa [hi.trans hb, hn] using (crossX n).symm
    · rw [K.adj_comm]
      simpa [hi.trans hb, hn] using (crossY n).symm
    · simpa [hi.trans hb,hj.trans hb,graph,hn,hm] using (h.2.2.2.2.1 n m).symm
  have hMixed : noMixed a b x.val y.val z.val p.val q.val = true := by
    simp only [noMixed, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    constructor
    all_goals
      intro hc
      obtain ⟨hc1,hc2⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨i,hi,hadj⟩ := List.any_eq_true.mp hc1
      obtain ⟨j,hj,hcross⟩ := List.any_eq_true.mp hc2
      have hi' := List.mem_range.mp hi
      have hj' := List.mem_range.mp hj
      let m : Fin a.size := ⟨i,hi'.trans (highCount_lt a)⟩
      obtain ⟨n,hn,_⟩ := right_old hj'
      have hm : a.graph.degree m = 5 := by rw [degree_graph, if_pos hi']
      have hn' : b.graph.degree n.val = 5 := by rw [degree_graph, hn, if_pos hj']
      have hmx : m ≠ x := fun he => by have := congrArg Fin.val he; change i = x.val at this; omega
      have hmy : m ≠ y := fun he => by have := congrArg Fin.val he; change i = y.val at this; omega
      have delX : s(x,m) ≠ s(x,y) := by simp [Sym2.eq_iff, hmx, hmy]
      have delY : s(y,m) ≠ s(x,y) := by simp [Sym2.eq_iff, hmx, hmy]
      have ⟨hjA,hjP⟩ := Bool.and_eq_true_iff.mp hcross
      rw [← hn] at hjA hjP
    · exact h.no_mixed_highs (minDegree a x) (minDegree a y) (minDegree b z) hMax hHigh
        (Or.inl rfl) hm hn'
        ⟨(h.2.2.2.1 _ _).mpr ⟨hadj,delX⟩, (crossX n).mpr (by simp_all)⟩
    · exact h.no_mixed_highs (minDegree a x) (minDegree a y) (minDegree b z) hMax hHigh
        (Or.inr rfl) hm hn'
        ⟨(h.2.2.2.1 _ _).mpr ⟨hadj,delY⟩, (crossY n).mpr (by simp_all)⟩
  obtain ⟨w,hw⟩ := getWitness (leftCases_mem hLeft hnl) (rightCases_mem hRight hnr) hMixed
  refine ⟨w.target, ?_, ⟨w.iso h hw⟩⟩
  intro ht
  simp [Witness.valid,ht] at hw


private theorem compositionForms {M N W : Type} [Fintype M] [Fintype N] [Fintype W]
    [DecidableEq M] [DecidableEq N] [DecidableEq W]
    {A : SimpleGraph M} {B : SimpleGraph N} {K : SimpleGraph W}
    [DecidableRel A.Adj] [DecidableRel B.Adj] [DecidableRel K.Adj]
    {x y : M} {z : N} {S : Set N} {e : M ⊕ {n : N // n ≠ z} ≃ W}
    (h : OreComposition A B K x y z S e) (ha : FiveOre A) (hb : FiveOre B)
    (hMax : ∀ v, K.degree v ≤ 5) (hHigh : HighComponents K)
    {a b : OreForm} (fa : A ≃g a.graph) (fb : B ≃g b.graph) :
    ∃ s : OreForm, s ≠ .complete ∧ Nonempty (K ≃g s.graph) := by
  classical
  obtain ⟨_,_,_,hTwo,_,_,_⟩ := h.two_two_split (ha.min_degree x) (ha.min_degree y)
    (hb.min_degree z) (hMax _) (hMax _)
  obtain ⟨p,q,hpq,hL⟩ := card_eq_two.mp hTwo
  have subset_iff (v : N) : B.Adj z v ∧ v ∈ S ↔ v = p ∨ v = q := by
    have he := congrArg (fun (F : Finset N) => v ∈ F) hL
    simpa using Iff.of_eq he
  have hp := (subset_iff p).mpr (Or.inl rfl)
  have hq := (subset_iff q).mpr (Or.inr rfl)
  obtain ⟨f,hf⟩ := normalizeLeft fa h.1.ne
  obtain ⟨g,hg⟩ := normalizeRight fb hp.1.ne hq.1.ne hpq
  let gSub : {n : N // n ≠ z} ≃ {n : Fin b.size // n ≠ g z} :=
    g.toEquiv.subtypeEquiv (fun n => not_congr g.injective.eq_iff.symm)
  let e' := (Equiv.sumCongr f.toEquiv gSub).symm.trans e
  have gSub_val (n : {n : Fin b.size // n ≠ g z}) : (gSub.symm n).val = g.symm n.val := rfl
  have splitPart (n : N) (hn : B.Adj z n) :
      (g n ∈ ({g p,g q} : Set (Fin b.size))) ↔ n ∈ S := by
    simpa [f.injective.eq_iff,g.injective.eq_iff,hn] using (subset_iff n).symm
  have noPart : ∃ n ∉ ({g p,g q} : Set (Fin b.size)), b.graph.Adj (g z) n := by
    obtain ⟨n,hn,ha⟩ := h.2.2.1
    exact ⟨g n,fun he => hn ((splitPart n ha).mp he),g.map_adj_iff.mpr ha⟩
  have comp : OreComposition a.graph b.graph K (f x) (f y) (g z) ({g p,g q} : Set (Fin b.size)) e' := by
    refine ⟨f.map_adj_iff.mpr h.1, ⟨g p, by simp, g.map_adj_iff.mpr hp.1⟩, noPart, ?_, ?_, ?_⟩
    · intro u v
      obtain ⟨u,rfl⟩ := f.surjective u
      obtain ⟨v,rfl⟩ := f.surjective v
      change K.Adj (e (.inl (f.symm (f u)))) (e (.inl (f.symm (f v)))) ↔ _
      rw [RelIso.symm_apply_apply, RelIso.symm_apply_apply,h.2.2.2.1,f.map_adj_iff]
      simp [Sym2.eq_iff, f.injective.eq_iff]
    · intro u v
      change K.Adj (e (.inr (gSub.symm u))) (e (.inr (gSub.symm v))) ↔ _
      rw [h.2.2.2.2.1,gSub_val,gSub_val]
      exact g.symm.map_adj_iff
    · intro u v
      obtain ⟨u,rfl⟩ := f.surjective u
      change K.Adj (e (.inl (f.symm (f u)))) (e (.inr (gSub.symm v))) ↔ _
      rw [RelIso.symm_apply_apply,h.2.2.2.2.2,gSub_val]
      have hv : b.graph.Adj (g z) v.val ↔ B.Adj z (g.symm v.val) := by
        simpa using (g.map_adj_iff (v := z) (w := g.symm v.val))
      rw [hv]
      apply and_congr_right
      intro hv'
      simpa [f.injective.eq_iff] using
        (show _ ↔ (u = x ∧ g (g.symm v.val) ∈ ({g p,g q} : Set (Fin b.size))) ∨
          (u = y ∧ g (g.symm v.val) ∉ ({g p,g q} : Set (Fin b.size))) from
            or_congr (and_congr_right fun _ => (splitPart _ hv').symm)
              (and_congr_right fun _ => not_congr (splitPart _ hv').symm))
  exact compositionCertified comp (g.map_adj_iff.mpr hp.1) (g.map_adj_iff.mpr hq.1)
    (fun he => hpq (g.injective he)) hMax hHigh hf hg

end OreForm

/-- Lemma 6.3, with the complete base case included for induction. -/
theorem FiveOre.form {W : Type} [Fintype W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hK : FiveOre K) (hMax : ∀ v, K.degree v ≤ 5) (hHigh : HighComponents K) :
    ∃ s : OreForm, Nonempty (K ≃g s.graph) := by
  let P (U : Type) (J : SimpleGraph U) := FiveOre J ∧
    ∀ [Fintype U] [DecidableRel J.Adj], (∀ v, J.degree v ≤ 5) → HighComponents J →
      ∃ s : OreForm, Nonempty (J ≃g s.graph)
  suffices h : P W K from h.2 hMax hHigh
  apply hK P
  · intro U J h
    refine ⟨fun Q hQ _ => hQ U J h, ?_⟩
    intro _ _ _ _
    obtain ⟨e⟩ := h
    let k : (⊤ : SimpleGraph (Fin 5)) ≃g OreForm.graph .complete :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := fun {u v} => OreForm.complete_adj u v }
    exact ⟨.complete, ⟨e.trans k⟩⟩
  · intro M N U A B J x y z S e hA hB hStep
    refine ⟨fun Q hQ hC => hC M N U A B J x y z S e (hA.1 Q hQ hC) (hB.1 Q hQ hC) hStep, ?_⟩
    intro _ _ hMaxJ hHighJ
    classical
    let : Fintype M := Fintype.ofInjective (fun m => e (.inl m))
      (fun _ _ he => Sum.inl.inj (e.injective he))
    let : Fintype {n : N // n ≠ z} := Fintype.ofInjective (fun n => e (.inr n))
      (fun _ _ he => Sum.inr.inj (e.injective he))
    let : Fintype N := Fintype.ofEquiv _ (Equiv.optionSubtypeNe z)
    obtain ⟨hMaxA,hMaxB,hHighA,hHighB⟩ := hStep.factors_conditions (hA.1.min_degree x)
      (hA.1.min_degree y) (hB.1.min_degree z) hMaxJ hHighJ
    obtain ⟨a,⟨fa⟩⟩ := hA.2 hMaxA hHighA
    obtain ⟨b,⟨fb⟩⟩ := hB.2 hMaxB hHighB
    obtain ⟨s,_,hs⟩ := OreForm.compositionForms hStep hA.1 hB.1 hMaxJ hHighJ fa fb
    exact ⟨s,hs⟩

theorem l63 {W : Type} [Fintype W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hK : FiveOre K) (hMax : ∀ v, K.degree v ≤ 5) (hHigh : HighComponents K)
    (hn : ¬ Nonempty (K ≃g (⊤ : SimpleGraph (Fin 5)))) :
    ∃ s : OreForm, s ≠ .complete ∧ Nonempty (K ≃g s.graph) := by
  obtain ⟨s,⟨e⟩⟩ := hK.form hMax hHigh
  refine ⟨s, ?_, ⟨e⟩⟩
  rintro rfl
  apply hn
  exact ⟨e.trans { toEquiv := Equiv.refl _, map_rel_iff' := fun {u v} =>
    (OreForm.complete_adj u v).symm }⟩

end BK

namespace BK

end BK

open BK

set_option maxHeartbeats 1500000 in
/-- Lemma 6.3 with the finite models expressed as adjacency bit masks. -/
theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1.H1 := by
  intro W _ K _ hOre degree high
  have hOre' : FiveOre K := by
    simpa only [FiveOre, OreComposition, and_imp] using hOre
  obtain ⟨form, ⟨iso⟩⟩ := FiveOre.form hOre' degree high
  cases form with
  | complete => exact ⟨#[30, 29, 27, 23, 15], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | o5 => exact ⟨#[124, 412, 27, 23, 15, 449, 417, 354, 226], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | doubleSame => exact ⟨#[1140, 6256, 1921, 7040, 99, 83, 51, 780, 652, 396, 6149, 5130, 3082], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | doubleDifferent => exact ⟨#[1140, 6256, 2945, 6016, 99, 83, 51, 780, 652, 396, 6153, 5126, 3082], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | exceptional => exact ⟨#[2164, 4216, 6529, 7682, 99, 83, 51, 1796, 1668, 1416, 904, 4109, 2062], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | cycleAll => exact ⟨#[33220, 66016, 69121, 36368, 94216, 61442, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65577, 32790], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | cycleOne => exact ⟨#[33220, 66016, 36353, 69136, 94216, 61442, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65573, 32794], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩
  | triangle => exact ⟨#[468, 98752, 3601, 101888, 28677, 126976, 387, 323, 195, 3084, 2572, 1548, 24624, 20528, 12336, 65578, 32810], by decide, iso.toEquiv, fun a b => iso.map_rel_iff.symm⟩

