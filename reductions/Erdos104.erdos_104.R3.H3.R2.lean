import OMAReductions.R_Erdos104_erdos_104_R3
import Mathlib

/-!
# Disjoint paths of two unit circles

Select an ordered contact triple (a,y,z) for each center. Pack the
three ordered pairs (a,y), (a,z), (z,y) disjointly across centers.
The first pairs form a bipartite graph. A second moment counts pairs
of anchors a,b with many common neighbors y. The other two projections
ensure that the five contacts in each path are distinct and that each
additional contact occurs at most once on each side. A second packing
makes all interiors disjoint for each fixed anchor pair.

The remaining geometric question concerns only the point set. Different
anchor pairs can use unrelated families of circles. No minimum incidence
degree or global choice of centers is needed.
-/

namespace OMA.R_Erdos104_erdos_104_R3_H3_R2

open Finset EuclideanGeometry
open scoped Classical

/-- Pack small nonempty sets with bounded point multiplicity. -/
def H1 : Prop :=
  ∀ (I X : Type) [DecidableEq X] (S : Finset I) (F : I → Finset X) (r d : ℕ),
    (∀ i ∈ S, (F i).Nonempty ∧ (F i).card ≤ r) →
    (∀ x, (S.filter fun i => x ∈ F i).card ≤ d) →
    ∃ T ⊆ S, (T : Set I).PairwiseDisjoint F ∧ S.card ≤ T.card * (r * d)

/-- Sparse anchor pairs supporting linearly many internally disjoint paths.
The two circles in a path meet at y, with extra contacts u and v. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ D : ℕ, ∃ N : ℕ, ∀ P : Finset ℝ², N ≤ P.card →
    (∀ x : Fin (D + 1) → ℝ, (∀ i, ∃ p ∈ P, x i = p 0 ∨ x i = p 1) →
      ∃ f : MvPolynomial (Fin (D + 1)) ℚ, f ≠ 0 ∧ MvPolynomial.aeval x f = 0) →
    let contact := fun a y z c : ℝ² =>
      dist a c = 1 ∧ dist y c = 1 ∧ dist z c = 1 ∧
      dist a y < 2 ∧ dist y z < 2 ∧ dist a z < 2
    let rich := fun p : ℝ² × ℝ² => p.1 ≠ p.2 ∧
      ∃ W ⊆ P, δ * P.card ≤ (W.card : ℝ) ∧
        ∃ u v f g : ℝ² → ℝ²,
          (W : Set ℝ²).PairwiseDisjoint (fun y => ({y, u y, v y} : Finset ℝ²)) ∧
          Set.InjOn f W ∧ Set.InjOn g W ∧ Disjoint (f '' W) (g '' W) ∧
          ∀ y ∈ W, u y ∈ P ∧ v y ∈ P ∧
            y ≠ p.1 ∧ y ≠ p.2 ∧ u y ≠ p.1 ∧ u y ≠ p.2 ∧
            v y ≠ p.1 ∧ v y ≠ p.2 ∧ y ≠ u y ∧ y ≠ v y ∧ u y ≠ v y ∧
            contact p.1 y (u y) (f y) ∧ contact p.2 y (v y) (g y)
    (((P ×ˢ P).filter rich).card : ℝ) ≤ δ * (P.card : ℝ)^2

theorem packing : H1 := by
  intro I X _ S F r d hs hd
  let U := S.powerset.filter fun T : Finset I => (T : Set I).PairwiseDisjoint F
  have hu : (∅ : Finset I) ∈ U := by simp [U]
  obtain ⟨T, ht, hmax⟩ := exists_max_image U card ⟨_, hu⟩
  obtain ⟨hts, htF⟩ := mem_filter.mp ht
  have hsub := mem_powerset.mp hts
  refine ⟨T, hsub, htF, ?_⟩
  let B := T.biUnion F
  have cover : S ⊆ B.biUnion (fun x => S.filter fun i => x ∈ F i) := by
    intro i hi
    by_contra hn
    have miss : ∀ j ∈ T, Disjoint (F i) (F j) := by
      intro j hj
      exact disjoint_left.mpr fun x hx hx' => hn
        (mem_biUnion.mpr ⟨x, mem_biUnion.mpr ⟨j, hj, hx'⟩, mem_filter.mpr ⟨hi, hx⟩⟩)
    have hnot : i ∉ T := by
      intro hit
      obtain ⟨x,hx⟩ := (hs i hi).1
      exact disjoint_left.mp (miss i hit) hx hx
    have hm := hmax (insert i T) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset hi hsub), by
        rw [coe_insert, Set.pairwiseDisjoint_insert]
        exact ⟨htF, fun j hj _ => miss j hj⟩⟩)
    rw [card_insert_of_notMem hnot] at hm
    omega
  have hb : B.card ≤ T.card * r := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := T) (fun i hi => (hs i (hsub hi)).2)
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _x ∈ B, d := sum_le_sum fun x _ => hd x
    _ = B.card * d := by simp
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right d hb

private lemma moment {X : Type} [DecidableEq X] (P : Finset X) (E : Finset (X × X))
    (he : E ⊆ P ×ˢ P) :
    (E.card : ℝ)^2 ≤ (P.card : ℝ) *
      ∑ p ∈ P ×ˢ P, ((P.filter fun y => (p.1,y) ∈ E ∧ (p.2,y) ∈ E).card : ℝ) := by
  let d := fun y => ((P.filter fun a => (a,y) ∈ E).card : ℝ)
  have hsum : (E.card : ℝ) = ∑ y ∈ P, d y := by
    have h : E = (P ×ˢ P).filter (· ∈ E) := by ext; simp; grind
    conv => lhs; rw [h, ← sum_boole, sum_product, sum_comm]
    simp [d]
  have hsq : (∑ p ∈ P ×ˢ P, ((P.filter fun y => (p.1,y) ∈ E ∧ (p.2,y) ∈ E).card : ℝ)) =
      ∑ y ∈ P, d y ^ 2 := by
    simp_rw [← sum_boole]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_boole, filter_product (fun a => (a,y) ∈ E) (fun a => (a,y) ∈ E), card_product]
    simp [d, sq]
  rw [hsum, hsq]
  simpa using sum_mul_sq_le_sq_mul_sq P (fun _ => (1 : ℝ)) d

private lemma edge_bound {X : Type} [DecidableEq X] (P : Finset X) (E : Finset (X × X))
    (he : E ⊆ P ×ˢ P) (rich : X × X → Prop) [DecidablePred rich] (δ : ℝ) (hδ : 0 < δ)
    (hn : 1 ≤ δ * P.card)
    (hs : (((P ×ˢ P).filter rich).card : ℝ) ≤ δ * (P.card : ℝ)^2)
    (hfan : ∀ a b : X, a ≠ b →
      9 * δ * P.card ≤ ((P.filter fun y => (a,y) ∈ E ∧ (b,y) ∈ E).card : ℝ) →
      rich (a,b)) :
    (E.card : ℝ)^2 ≤ 11 * δ * (P.card : ℝ)^4 := by
  let R := P ×ˢ P
  let n : ℝ := P.card
  have hn0 : 0 ≤ n := by unfold n; positivity
  let d := fun p : X × X => ((P.filter fun y => (p.1,y) ∈ E ∧ (p.2,y) ∈ E).card : ℝ)
  have hb : ∀ p, d p ≤ n := fun p => Nat.cast_le.mpr (card_filter_le _ _)
  have hdiag : ((R.filter fun p => p.1 = p.2).card : ℝ) ≤ n := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ hp => (mem_product.mp (mem_filter.mp hp).1).1
    · intro p hp q hq heq
      exact Prod.ext heq ((mem_filter.mp hp).2.symm.trans (heq.trans (mem_filter.mp hq).2))
  have hpt : ∀ p, d p ≤ 9 * δ * n + (if rich p then 1 else 0) * n +
      (if p.1 = p.2 then 1 else 0) * n := by
    rintro ⟨a,b⟩
    have h := hb (a,b)
    have hpos : 0 ≤ 9 * δ * n := by positivity
    by_cases heq : a = b
    · simp only [if_pos heq]
      split <;> linarith
    · by_cases hr : rich (a,b)
      · rw [if_pos hr, if_neg heq]
        linarith
      · have hsmall : d (a,b) < 9 * δ * n := lt_of_not_ge fun h' => hr (hfan a b heq h')
        rw [if_neg hr, if_neg heq]
        linarith
  have hs' : ((R.filter rich).card : ℝ) ≤ δ * n^2 := hs
  have htotal : (∑ p ∈ R, d p) ≤ 11 * δ * n^3 := by
    apply (sum_le_sum (s := R) fun p _ => hpt p).trans
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul,
      ← sum_mul, sum_boole, sum_boole]
    have hr : (R.card : ℝ) = n^2 := by simp [R, n, sq]
    rw [hr]
    have hnn : 1 ≤ δ * n := hn
    nlinarith only [mul_le_mul_of_nonneg_right hs' hn0,
      mul_le_mul_of_nonneg_right hdiag hn0, mul_le_mul_of_nonneg_right hnn (sq_nonneg n)]
  apply (moment P E he).trans
  exact (mul_le_mul_of_nonneg_left htotal hn0).trans (by unfold n; exact le_of_eq (by ring))

private lemma small_fibers {X : Type} [DecidableEq X] (S : Finset X) (u v : X → X)
    (hu : Set.InjOn u S) (hv : Set.InjOn v S) (x : X) :
    (S.filter fun y => x ∈ ({y,u y,v y} : Finset X)).card ≤ 3 := by
  have one (f : X → X) (hf : Set.InjOn f S) :
      (S.filter fun y => x = f y).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact hf (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  let A := S.filter fun y => x = y
  let B := S.filter fun y => x = u y
  let C := S.filter fun y => x = v y
  have h : (S.filter fun y => x ∈ ({y,u y,v y} : Finset X)) ⊆ A ∪ B ∪ C := by
    intro y hy
    simp [A,B,C] at hy ⊢
    tauto
  have ha : A.card ≤ 1 := one id (Set.injOn_id _)
  have hb : B.card ≤ 1 := one u hu
  have hc : C.card ≤ 1 := one v hv
  exact (card_le_card h).trans ((card_union_le _ _).trans (by
    have := card_union_le A B
    omega))

private lemma card_three {X : Type} [DecidableEq X] (a b c : X) : ({a,b,c} : Finset X).card ≤ 3 := by
  apply (card_insert_le _ _).trans
  have h := card_insert_le b ({c} : Finset X)
  rw [card_singleton] at h
  omega

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R3.H3 := by
  intro pack sparse η hη D
  let δ := η^2 / 396
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := sparse δ hδ D
  refine ⟨max N ⌈1 / δ⌉₊, ?_⟩
  intro P C hn cap _ tri alg
  have hn' : 1 ≤ δ * P.card := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans hn)))
  choose! A hA Y hY Z hZ ht using tri
  let F := fun c => ({(A c,Y c), (A c,Z c), (Z c,Y c)} : Finset (ℝ² × ℝ²))
  have hf : ∀ p, (C.filter fun c => p ∈ F c).card ≤ 2 := by
    rintro ⟨a,b⟩
    let L := C.filter fun c => (a,b) ∈ F c
    have data : ∀ c ∈ L, a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ dist a c = 1 ∧ dist b c = 1 := by
      intro c hc
      obtain ⟨h, hp⟩ := mem_filter.mp hc
      obtain ⟨h1,h2,h3,ha,hy,hz,_⟩ := ht c h
      simp only [F, mem_insert, mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨hA c h, hY c h, h1, ha, hy⟩
      · exact ⟨hA c h, hZ c h, h3, ha, hz⟩
      · exact ⟨hZ c h, hY c h, h2.symm, hz, hy⟩
    change L.card ≤ 2
    rcases L.eq_empty_or_nonempty with he | ⟨c,hc⟩
    · simp [he]
    obtain ⟨ha,hb,hab,_⟩ := data c hc
    exact (card_le_card fun d hd => mem_filter.mpr
      ⟨(mem_filter.mp hd).1, (data d hd).2.2.2⟩).trans (cap a ha b hb hab)
  obtain ⟨T, sub, dis, size⟩ := pack _ _ C F 3 2
    (fun c _ => ⟨by simp [F], card_three _ _ _⟩) hf
  have unique {c d : ℝ²} (hc : c ∈ T) (hd : d ∈ T) {p : ℝ² × ℝ²}
      (h : p ∈ F c) (k : p ∈ F d) : c = d := by
    by_contra ne
    exact disjoint_left.mp (dis hc hd ne) h k
  let E := T.image fun c => (A c, Y c)
  have ep : E ⊆ P ×ˢ P := by
    intro p hp
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨hA c (sub hc), hY c (sub hc)⟩
  have ec : E.card = T.card := by
    apply card_image_of_injOn
    intro c hc d hd eq
    change (A c, Y c) = (A d, Y d) at eq
    exact unique hc hd (p := (A c,Y c)) (by simp [F]) (by rw [eq]; simp [F])
  let contact := fun a y z c : ℝ² =>
    dist a c = 1 ∧ dist y c = 1 ∧ dist z c = 1 ∧
    dist a y < 2 ∧ dist y z < 2 ∧ dist a z < 2
  let rich := fun p : ℝ² × ℝ² => p.1 ≠ p.2 ∧
    ∃ W ⊆ P, δ * P.card ≤ (W.card : ℝ) ∧
      ∃ u v f g : ℝ² → ℝ²,
        (W : Set ℝ²).PairwiseDisjoint (fun y => ({y, u y, v y} : Finset ℝ²)) ∧
        Set.InjOn f W ∧ Set.InjOn g W ∧ Disjoint (f '' W) (g '' W) ∧
        ∀ y ∈ W, u y ∈ P ∧ v y ∈ P ∧
          y ≠ p.1 ∧ y ≠ p.2 ∧ u y ≠ p.1 ∧ u y ≠ p.2 ∧
          v y ≠ p.1 ∧ v y ≠ p.2 ∧ y ≠ u y ∧ y ≠ v y ∧ u y ≠ v y ∧
          contact p.1 y (u y) (f y) ∧ contact p.2 y (v y) (g y)
  have hs : (((P ×ˢ P).filter rich).card : ℝ) ≤ δ * (P.card : ℝ)^2 :=
    hN P ((le_max_left _ _).trans hn) alg
  have hfan : ∀ a b : ℝ², a ≠ b →
      9 * δ * P.card ≤ ((P.filter fun y => (a,y) ∈ E ∧ (b,y) ∈ E).card : ℝ) →
      rich (a,b) := by
    intro a b hab hmany
    let S := P.filter fun y => (a,y) ∈ E ∧ (b,y) ∈ E
    have lifts : ∀ x : ℝ², (∀ y ∈ S, (x,y) ∈ E) →
        ∃ f : ℝ² → ℝ², ∀ y ∈ S, f y ∈ T ∧ A (f y) = x ∧ Y (f y) = y := by
      intro x hx
      have h : ∀ y ∈ S, ∃ c ∈ T, A c = x ∧ Y c = y := by
        intro y hy
        obtain ⟨c,hc,eq⟩ := mem_image.mp (hx y hy)
        exact ⟨c,hc, Prod.mk.inj eq⟩
      choose! f h1 h2 using h
      exact ⟨f, fun y hy => ⟨h1 y hy, h2 y hy⟩⟩
    obtain ⟨f,hf'⟩ := lifts a fun _ hy => (mem_filter.mp hy).2.1
    obtain ⟨g,hg'⟩ := lifts b fun _ hy => (mem_filter.mp hy).2.2
    have inj (x : ℝ²) (l : ℝ² → ℝ²)
        (hl : ∀ y ∈ S, l y ∈ T ∧ A (l y) = x ∧ Y (l y) = y) :
        Set.InjOn (fun y => Z (l y)) S ∧ Set.InjOn l S := by
      have hi : Set.InjOn l S := by
        intro y hy w hw e
        exact (hl y hy).2.2.symm.trans ((congrArg Y e).trans (hl w hw).2.2)
      refine ⟨?_,hi⟩
      intro y hy w hw e
      change Z (l y) = Z (l w) at e
      apply hi hy hw
      exact unique (hl y hy).1 (hl w hw).1 (p := (x,Z (l y)))
        (by simp [F, (hl y hy).2.1]) (by simp [F, (hl w hw).2.1, e])
    obtain ⟨hu,hf1⟩ := inj a f hf'
    obtain ⟨hv,hg1⟩ := inj b g hg'
    let u := fun y => Z (f y)
    let v := fun y => Z (g y)
    obtain ⟨W, hw, hdis, hsize⟩ := pack _ _ S (fun y => ({y,u y,v y} : Finset ℝ²)) 3 3
      (fun y _ => ⟨by simp, card_three _ _ _⟩) (small_fibers S u v hu hv)
    have hwsize : δ * P.card ≤ (W.card : ℝ) := by
      have h : (S.card : ℝ) ≤ W.card * (3 * 3 : ℝ) := by exact_mod_cast hsize
      change 9 * δ * P.card ≤ (S.card : ℝ) at hmany
      linarith
    have ne : ∀ y ∈ S, ∀ w ∈ S, f y ≠ g w := by
      intro y hy w hw' e
      exact hab ((hf' y hy).2.1.symm.trans ((congrArg A e).trans (hg' w hw').2.1))
    refine ⟨hab, W, hw.trans (filter_subset _ _), hwsize, u, v, f, g,
      hdis, hf1.mono hw, hg1.mono hw, ?_, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨y,hy,rfl⟩ ⟨w,hw',heq⟩
      exact ne y (hw hy) w (hw hw') heq.symm
    intro y hy
    obtain ⟨hc,ha,hyc⟩ := hf' y (hw hy)
    obtain ⟨hd,hb,hyd⟩ := hg' y (hw hy)
    have hfc := ht (f y) (sub hc)
    have hgd := ht (g y) (sub hd)
    rw [ha,hyc] at hfc
    rw [hb,hyd] at hgd
    have diff : ∀ x : ℝ², (x = a ∨ x = u y) → (x = b ∨ x = v y) → False := by
      intro x hx hx'
      apply ne y (hw hy) y (hw hy)
      exact unique hc hd (p := (x,y))
        (by
          rcases hx with e | e <;> rw [e] <;> simp [F,ha,hyc,u])
        (by
          rcases hx' with e | e <;> rw [e] <;> simp [F,hb,hyd,v])
    exact ⟨hZ _ (sub hc), hZ _ (sub hd), hfc.1.symm, hgd.1.symm,
      hfc.2.2.1.symm, fun e => diff _ (.inr rfl) (.inl e),
      fun e => diff _ (.inl e) (.inr rfl), hgd.2.2.1.symm,
      hfc.2.1, hgd.2.1, fun e => diff _ (.inr rfl) (.inr e), hfc.2.2.2, hgd.2.2.2⟩
  have bound := edge_bound P E ep rich δ hδ hn' hs hfan
  rw [ec] at bound
  have hc : (C.card : ℝ) ≤ T.card * (3 * 2 : ℝ) := by exact_mod_cast size
  apply hc.trans
  apply le_of_sq_le_sq _ (by positivity)
  unfold δ at bound
  nlinarith only [bound]

end OMA.R_Erdos104_erdos_104_R3_H3_R2
