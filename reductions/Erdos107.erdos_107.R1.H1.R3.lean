import OMAReductions.R_Erdos107_erdos_107_R1

/-!
# Propagation of a polygon witness across a single order-type mutation

For each target size, connect every ordered real configuration to a configuration
whose increasing triples all turn positively. Adjacent sign words must differ at
exactly one triple, and the transition must be realizable by a vertical movement
of its middle point. The second obligation looks only at a positive endpoint
where every old polygon uses the changed triple. It asks for an alternative
core, nonconvex with the full triple but convex with each pair. An elementary
five-point parity calculation proves that such a core yields a polygon after
the mutation.

The fixed-abscissa path is proved here in `proved_path`. The corollary
`upper_of_competing_core` leaves only the competing-core assertion.

The change of coordinates and conversion of ordered four-point tests back to
convex independence are taken from the registered upper-bound reduction
Erdos107.erdos_107.R1.H1.R1 by @zarnab222-dev. The separating-coordinate
argument there credits Genbox, PR 1086. The four signs of an ordered geometric quadruple change at most once.
Among these possible sign words, even parity characterizes convexity.
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R3
open Finset EuclideanGeometry
open scoped EuclideanGeometry Classical

section

open Finset EuclideanGeometry
open scoped Classical EuclideanGeometry

namespace WallOrder

private theorem planar_coordinates (X : Finset (ℝ^2)) :
    ∃ x y : (ℝ^2) →ₗ[ℝ] ℝ, Set.InjOn x (X : Set (ℝ^2)) ∧
      ∀ p q, x p = x q → y p = y q → p = q := by
  classical
  let bad := (X ×ˢ X).image fun uv : (ℝ^2) × (ℝ^2) =>
    (uv.2 0 - uv.1 0) / (uv.1 1 - uv.2 1)
  obtain ⟨t, ht⟩ := bad.exists_notMem
  let x : (ℝ^2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 0 + t • EuclideanSpace.projₗ 1
  let y : (ℝ^2) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ 1
  have hjoint (p q : ℝ^2) (hx : x p = x q) (hy : y p = y q) : p = q := by
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 = q 1 at hy
    apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 = q 0
      rw [hy] at hx
      exact add_right_cancel hx
    · exact hy
  refine ⟨x, y, ?_, hjoint⟩
  intro p hp q hq hx
  by_cases hy : y p = y q
  · exact hjoint p q hx hy
  · exfalso
    apply ht
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
    change p 0 + t * p 1 = q 0 + t * q 1 at hx
    change p 1 ≠ q 1 at hy
    apply (div_eq_iff (sub_ne_zero.mpr hy)).mpr
    nlinarith only [hx]

private theorem orient_ne_in_image (X : Finset ℝ²)
    (hX : EuclideanGeometry.NonTrilinear (X : Set ℝ²))
    (x y : ℝ² →ₗ[ℝ] ℝ) (hjoint : ∀ p q, x p = x q → y p = y q → p = q) :
    ∀ a ∈ X.image (x.prod y), ∀ b ∈ X.image (x.prod y), ∀ c ∈ X.image (x.prod y),
      a.1 < b.1 → b.1 < c.1 → (b.1 - a.1) * (c.2 - b.2) - (b.2 - a.2) * (c.1 - b.1) ≠ 0 := by
  intro u hu v hv w hw hab hbc he
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hu
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hw
  change x a < x b at hab
  change x b < x c at hbc
  change (x b - x a) * (y c - y b) - (y b - y a) * (x c - x b) = 0 at he
  have hnab : a ≠ b := fun h => hab.ne (congrArg x h)
  have hnbc : b ≠ c := fun h => hbc.ne (congrArg x h)
  have hnac : a ≠ c := fun h => (hab.trans hbc).ne (congrArg x h)
  apply hX ha hb hc hnab hnbc hnac
  let r := (x b - x a) / (x c - x b)
  have hden := sub_ne_zero.mpr hbc.ne'
  have hxb : x b - x a = r * (x c - x b) := by
    dsimp [r]
    rw [div_mul_cancel₀ _ hden]
  have hyb : y b - y a = r * (y c - y b) := by
    dsimp [r]
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hden).2
    linarith only [he]
  have hdiff : b - a = r • (c - b) := by
    apply hjoint
    · simpa only [map_sub, map_smul, smul_eq_mul] using hxb
    · simpa only [map_sub, map_smul, smul_eq_mul] using hyb
  apply (collinear_iff_of_mem (show b ∈ ({a, b, c} : Set ℝ²) by simp)).mpr
  refine ⟨c - b, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl
  · refine ⟨-r, ?_⟩
    change _ = (-r) • (c - b) + b
    rw [neg_smul, ← hdiff]
    abel
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩

private theorem enumerate {N : ℕ} (P : Finset ℝ²) (size : P.card = N)
    (gp : NonTrilinear (P : Set ℝ²)) :
    ∃ (x y : ℝ² →ₗ[ℝ] ℝ) (p : Fin N ↪ ℝ²), (∀ i, p i ∈ P) ∧
      StrictMono (fun i => x (p i)) ∧
      ∀ i j k, i < j → j < k →
        (x (p j)-x (p i))*(y (p k)-y (p i)) -
        (y (p j)-y (p i))*(x (p k)-x (p i)) ≠ 0 := by
  classical
  obtain ⟨x,y,hx,hxy⟩ := planar_coordinates P
  let keys := P.image x
  have num : keys.card = N := (card_image_of_injOn hx).trans size
  let key := keys.orderIsoOfFin num
  have pre (i : Fin N) : ∃ v ∈ P, x v = (key i).val := mem_image.mp (key i).property
  choose pt member rep using pre
  have mono : StrictMono (fun i => x (pt i)) := by
    intro i j lt
    dsimp only
    rw [rep,rep]
    exact key.strictMono lt
  let p : Fin N ↪ ℝ² := ⟨pt, fun i j eq => mono.injective (congrArg x eq)⟩
  refine ⟨x,y,p,member,mono,?_⟩
  intro i j k hij hjk
  have nonzero := orient_ne_in_image P gp x y hxy
    _ (mem_image_of_mem (x.prod y) (member i)) _ (mem_image_of_mem (x.prod y) (member j))
    _ (mem_image_of_mem (x.prod y) (member k)) (mono hij) (mono hjk)
  change (x (p j)-x (p i))*(y (p k)-y (p j)) -
    (y (p j)-y (p i))*(x (p k)-x (p j)) ≠ 0 at nonzero
  intro h
  apply nonzero
  linarith only [h]

end WallOrder

end

section

open EuclideanGeometry
open scoped EuclideanGeometry

namespace WallSigns

private theorem between_sign {u v w a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (eq : c*v=a*u+b*w) (same : 0<u ↔ 0<w) : 0<u ↔ 0<v := by
  by_cases h : 0<u
  · have hw := same.mp h
    have hv : 0<v := by
      by_contra! hv
      linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hv, mul_pos ha h, mul_pos hb hw]
    simp [h,hv]
  · have hw : w ≤ 0 := le_of_not_gt fun hw => h (same.mpr hw)
    have hv : ¬0<v := by
      intro hv
      linarith [mul_pos hc hv, mul_nonpos_of_nonneg_of_nonpos ha.le (le_of_not_gt h),
        mul_nonpos_of_nonneg_of_nonpos hb.le hw]
    simp [h,hv]

/-- In each of the four three-element subsequences of the orientation signs, matching
outside signs force the same middle sign. -/
private theorem signotope {P : Type*} (x y : P → ℝ) (D : P → P → P → ℝ) (deq : ∀ a b c, D a b c = (x b-x a)*(y c-y a) - (y b-y a)*(x c-x a)) (a b c d : P)
    (hab : x a < x b) (hbc : x b < x c) (hcd : x c < x d) :
    let A := 0 < D a b c
    let B := 0 < D a b d
    let C := 0 < D a c d
    let E := 0 < D b c d
    ((A ↔ C) → (A ↔ B)) ∧ ((A ↔ E) → (A ↔ B)) ∧
      ((A ↔ E) → (A ↔ C)) ∧ ((B ↔ E) → (B ↔ C)) := by
  dsimp only
  refine ⟨between_sign (a:=x d-x a) (b:=x b-x a) (c:=x c-x a) (by linarith) (by linarith) (by linarith) ?_,
    between_sign (a:=x d-x b) (b:=x b-x a) (c:=x c-x b) (by linarith) (by linarith) (by linarith) ?_,
    between_sign (a:=x d-x c) (b:=x c-x a) (c:=x c-x b) (by linarith) (by linarith) (by linarith) ?_,
    between_sign (a:=x d-x c) (b:=x d-x a) (c:=x d-x b) (by linarith) (by linarith) (by linarith) ?_⟩
  all_goals simp only [deq]; ring

private theorem boundary_extreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E →ₗ[ℝ] ℝ) (S : Set E) (u v : E) (hne : u ≠ v) (tie : F u = F v)
    (above : ∀ t ∈ S, t ≠ u → t ≠ v → F u < F t) :
    u ∉ convexHull ℝ (S \ {u}) := by
  let T := {t : E | F u < F t ∨ t = v}
  have cv : Convex ℝ T := by
    intro p hp q hq α β hα hβ hsum
    change F u < F p ∨ p = v at hp
    change F u < F q ∨ q = v at hq
    change F u < F (α • p + β • q) ∨ α • p + β • q = v
    rcases eq_or_lt_of_le hα with he | hα'
    · have ht : β=1 := by linarith
      simpa [← he, ht] using hq
    rcases eq_or_lt_of_le hβ with he | hβ'
    · have ht : α=1 := by linarith
      simpa [← he, ht] using hp
    have iden : α*F u + β*F u = F u := by rw [← add_mul,hsum,one_mul]
    simp only [map_add,map_smul,smul_eq_mul]
    rcases hp with hp | rfl <;> rcases hq with hq | rfl
    · exact Or.inl (by linarith [mul_lt_mul_of_pos_left hp hα', mul_lt_mul_of_pos_left hq hβ'])
    · exact Or.inl (by rw [← tie]; linarith [mul_lt_mul_of_pos_left hp hα'])
    · exact Or.inl (by rw [← tie]; linarith [mul_lt_mul_of_pos_left hq hβ'])
    · exact Or.inr (by rw [← add_smul,hsum,one_smul])
  have sub : S \ {u} ⊆ T := by
    intro t ht
    by_cases h : t=v
    · exact Or.inr h
    · exact Or.inl (above t ht.1 ht.2 h)
  intro h
  exact (convexHull_min sub cv h).elim (lt_irrefl _) hne

private theorem edge_extreme {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E →ₗ[ℝ] ℝ) (D : E → E → E → ℝ) (deq : ∀ a b c, D a b c = (x b-x a)*(y c-y a) - (y b-y a)*(x c-x a)) (S : Set E) (u v p q : E)
    (cover : ∀ t ∈ S, t=u ∨ t=v ∨ t=p ∨ t=q) (hne : u≠v)
    (hp : D u v p ≠ 0) (hq : D u v q ≠ 0)
    (same : 0<D u v p ↔ 0<D u v q) :
    u ∉ convexHull ℝ (S \ {u}) ∧ v ∉ convexHull ℝ (S \ {v}) := by
  let L : E →ₗ[ℝ] ℝ := (x v-x u) • y - (y v-y u) • x
  have val (t : E) : L t - L u = D u v t := by simp [L,deq]; ring
  have tie : L u = L v := by have h := val v; simp [deq] at h; linarith
  have oneSide : ∃ F : E →ₗ[ℝ] ℝ, F u = F v ∧ F u < F p ∧ F u < F q := by
    by_cases pos : 0 < D u v p
    · exact ⟨L,tie,by linarith [val p],by linarith [val q, same.mp pos]⟩
    · have hn := lt_of_le_of_ne (le_of_not_gt pos) hp
      have hn' := lt_of_le_of_ne (le_of_not_gt (fun h => pos (same.mpr h))) hq
      refine ⟨-L,by simp [tie], ?_, ?_⟩
      · simp only [LinearMap.neg_apply, neg_lt_neg_iff]
        linarith [val p]
      · simp only [LinearMap.neg_apply, neg_lt_neg_iff]
        linarith [val q]
  obtain ⟨F,he,hp',hq'⟩ := oneSide
  have side (t : E) (ht : t ∈ S) (nu : t≠u) (nv : t≠v) : F u < F t := by
    rcases cover t ht with h | h | h | h
    · exact (nu h).elim
    · exact (nv h).elim
    · simpa only [h] using hp'
    · simpa only [h] using hq'
  exact ⟨boundary_extreme F S u v hne he side, boundary_extreme F S v u hne.symm he.symm
    (fun t ht nv nu => he ▸ side t ht nu nv)⟩

/-- Two supporting lines through the first and last pairs expose all four vertices. -/
private theorem convex_of_signs (x y : ℝ² →ₗ[ℝ] ℝ) (D : ℝ² → ℝ² → ℝ² → ℝ) (deq : ∀ a b c, D a b c = (x b-x a)*(y c-y a) - (y b-y a)*(x c-x a)) (a b c d : ℝ²) (hab : a≠b) (hcd : c≠d)
    (hA : D a b c ≠ 0) (hB : D a b d ≠ 0)
    (hC : D a c d ≠ 0) (hE : D b c d ≠ 0)
    (left : 0<D a b c ↔ 0<D a b d)
    (right : 0<D a c d ↔ 0<D b c d) :
    ConvexIndep ({a,b,c,d} : Set ℝ²) := by
  let S : Set ℝ² := {a,b,c,d}
  have cover (t : ℝ²) (ht : t∈S) : t=a ∨ t=b ∨ t=c ∨ t=d := by simpa [S] using ht
  have ab := edge_extreme x y D deq S a b c d cover hab hA hB left
  have cyc (t : ℝ²) : D c d t = D t c d := by simp only [deq]; ring
  have cd := edge_extreme x y D deq S c d a b (fun t ht => by rcases cover t ht with h|h|h|h <;> tauto)
    hcd (by rwa [cyc]) (by rwa [cyc]) (by simpa only [cyc] using right)
  intro t ht
  rcases cover t ht with rfl|rfl|rfl|rfl
  exacts [ab.1,ab.2,cd.1,cd.2]

end WallSigns

end

section

open EuclideanGeometry Finset
namespace WallHelly

private theorem convexIndep_of_four_large (S : Finset ℝ²) (large : 4 ≤ S.card)
    (four : ∀ Q ⊆ S, Q.card = 4 → ConvexIndep (Q : Set ℝ²)) :
    ConvexIndep (S : Set ℝ²) := by
  classical
  intro p hp hull
  rw [convexHull_eq_union] at hull
  simp only [Set.mem_iUnion,exists_prop] at hull
  obtain ⟨T,sub,indep,contains⟩ := hull
  have bound : T.card ≤ 3 := by
    have h := indep.card_le_finrank_succ
    have d := (vectorSpan ℝ (Set.range ((↑) : T → ℝ²))).finrank_le
    rw [finrank_euclideanSpace_fin] at d
    simp only [Fintype.card_coe] at h
    omega
  have inside : insert p T ⊆ S := insert_subset hp (fun x hx => (sub hx).1)
  obtain ⟨Q,hQ,hQS,size⟩ := exists_subsuperset_card_eq inside
    ((card_insert_le p T).trans (by omega : T.card + 1 ≤ 4)) large
  apply four Q hQS size p (hQ (mem_insert_self ..))
  apply convexHull_mono _ contains
  intro y hy
  exact ⟨hQ (mem_insert_of_mem hy),(sub hy).2⟩

private theorem convexIndep_of_four (S : Finset ℝ²) (gp : NonTrilinear (S : Set ℝ²))
    (four : ∀ Q ⊆ S, Q.card = 4 → ConvexIndep (Q : Set ℝ²)) :
    ConvexIndep (S : Set ℝ²) := by
  classical
  by_cases large : 4 ≤ S.card
  · exact convexIndep_of_four_large S large four
  intro p hp hull
  let T := S.erase p
  have few : T.card ≤ 2 := by dsimp [T]; rw [card_erase_of_mem hp]; omega
  have inHull : p ∈ convexHull ℝ (T : Set ℝ²) := by simpa only [T,coe_erase] using hull
  have outside : p ∉ T := notMem_erase _ _
  by_cases empty : T.card = 0
  · rw [card_eq_zero.mp empty] at inHull
    simp only [coe_empty,convexHull_empty,Set.mem_empty_iff_false] at inHull
  by_cases one : T.card = 1
  · obtain ⟨b,eq⟩ := card_eq_one.mp one
    rw [eq,coe_singleton,convexHull_singleton,Set.mem_singleton_iff] at inHull
    exact outside (by simp [eq,inHull])
  obtain ⟨b,c,bc,eq⟩ := card_eq_two.mp (show T.card = 2 by omega)
  have hb : b ∈ T := by simp [eq]
  have hc : c ∈ T := by simp [eq]
  have pb : p ≠ b := fun e => outside (e ▸ hb)
  have pc : p ≠ c := fun e => outside (e ▸ hc)
  have general := gp hp (mem_of_mem_erase hb) (mem_of_mem_erase hc) pb bc pc
  apply general
  have span : p ∈ affineSpan ℝ ({b,c} : Set ℝ²) := by
    apply convexHull_subset_affineSpan
    simpa only [eq,coe_insert,coe_singleton] using inHull
  exact (collinear_insert_iff_of_mem_affineSpan span).mpr (collinear_pair ℝ b c)

private theorem polygon_of_four {P : Set ℝ²} {n : ℕ} (S : Finset ℝ²) (size : S.card = n)
    (sub : (S : Set ℝ²) ⊆ P) (gp : NonTrilinear P)
    (four : ∀ Q ⊆ S, Q.card = 4 → ConvexIndep (Q : Set ℝ²)) : HasConvexNGon n P :=
  ⟨S,size,sub,convexIndep_of_four S (Set.Triplewise.mono sub gp) four⟩

end WallHelly

end

section

open EuclideanGeometry Finset
namespace WallImage

private theorem polygon_of_ordered_four {N n : ℕ} {P : Set ℝ²} (p : Fin N ↪ ℝ²)
    (T : Finset (Fin N)) (size : T.card = n) (inside : ∀ i ∈ T, p i ∈ P)
    (gp : NonTrilinear P)
    (four : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ∀ d ∈ T, a < b → b < c → c < d →
      ConvexIndep ({p a,p b,p c,p d} : Set ℝ²)) : HasConvexNGon n P := by
  classical
  apply WallHelly.polygon_of_four (T.map p) (by simpa only [card_map] using size) _ gp
  · intro Q sub hQ
    let R := T.filter (fun i => p i ∈ Q)
    have imageR : R.map p = Q := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
        exact (mem_filter.mp hi).2
      · intro hx
        obtain ⟨i,hi,rfl⟩ := mem_map.mp (sub hx)
        exact mem_map.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
    have sizeR : R.card = 4 := (card_map (s := R) p).symm.trans ((congrArg card imageR).trans hQ)
    let e := R.orderEmbOfFin sizeR
    have member (i : Fin 4) : e i ∈ T := (mem_filter.mp (R.orderEmbOfFin_mem sizeR i)).1
    have corners := four _ (member 0) _ (member 1) _ (member 2) _ (member 3)
      (e.strictMono (by decide : (0 : Fin 4)<1)) (e.strictMono (by decide : (1 : Fin 4)<2))
      (e.strictMono (by decide : (2 : Fin 4)<3))
    have listR : R = {e 0,e 1,e 2,e 3} := by
      calc
        R = univ.map e.toEmbedding := (R.map_orderEmbOfFin_univ sizeR).symm
        _ = _ := by
          rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
          simp
    have points : (Q : Set ℝ²) = {p (e 0),p (e 1),p (e 2),p (e 3)} := by
      calc
        (Q : Set ℝ²) = (R.map p : Set ℝ²) := congrArg (fun U : Finset ℝ² => (U : Set ℝ²)) imageR.symm
        _ = (({e 0,e 1,e 2,e 3} : Finset (Fin N)).map p : Set ℝ²) :=
          congrArg (fun U : Finset (Fin N) => (U.map p : Set ℝ²)) listR
        _ = _ := by simp
    exact points.symm ▸ corners
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact inside i hi

end WallImage

end



/-- Each three-set lies in exactly two four-subsets of a five-set. -/
private theorem pentad_even {α : Type*} [DecidableEq α] (g : Finset α→ZMod 2)
    (P : Finset α) (sz : P.card=5) :
    ∑Q∈P.powersetCard 4, ∑U∈Q.powersetCard 3, g U = 0 := by
  classical
  let A:=P.powersetCard 4
  let B:=P.powersetCard 3
  have one (Q : Finset α) (hQ : Q∈A) :
      ∑U∈Q.powersetCard 3,g U = ∑U∈B,if U⊆Q then g U else 0 := by
    have included := (mem_powersetCard.mp hQ).1
    have eq : B.filter (·⊆Q)=Q.powersetCard 3 := by
      ext U
      simp only [B,mem_filter,mem_powersetCard]
      exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.trans included,h.2⟩,h.1⟩⟩
    rw [←sum_filter,eq]
  have twice (U : Finset α) (hu : U∈B) : ∑Q∈A,(if U⊆Q then g U else 0) = 0 := by
    obtain ⟨sub,three⟩ := mem_powersetCard.mp hu
    obtain ⟨a,b,diff,rest⟩ := card_eq_two.mp (show (P\U).card=2 by rw [card_sdiff_of_subset sub,sz,three])
    have am : a∈P\U := rest ▸ (by simp)
    have bm : b∈P\U := rest ▸ (by simp)
    have aa:=mem_sdiff.mp am
    have bb:=mem_sdiff.mp bm
    have forms : A.filter (U⊆·) = {insert a U,insert b U} := by
      ext Q
      simp only [mem_filter,A,mem_powersetCard,mem_insert,mem_singleton]
      constructor
      · rintro ⟨⟨qs,qc⟩,uq⟩
        obtain ⟨z,zs⟩ := card_eq_one.mp (show (Q\U).card=1 by rw [card_sdiff_of_subset uq,qc,three])
        have zm : z∈Q\U := zs ▸ mem_singleton_self z
        have zp : z∈P\U := mem_sdiff.mpr ⟨qs (mem_sdiff.mp zm).1,(mem_sdiff.mp zm).2⟩
        have back := sdiff_union_of_subset uq
        rw [zs,singleton_union] at back
        rcases (show z=a ∨ z=b by simpa [rest] using zp) with rfl|rfl
        · exact Or.inl back.symm
        · exact Or.inr back.symm
      · rintro (rfl|rfl)
        · exact ⟨⟨insert_subset aa.1 sub,by rw [card_insert_of_notMem aa.2,three]⟩,subset_insert ..⟩
        · exact ⟨⟨insert_subset bb.1 sub,by rw [card_insert_of_notMem bb.2,three]⟩,subset_insert ..⟩
    have ne : insert a U≠insert b U := fun h=>diff ((insert_inj aa.2).mp h)
    rw [←sum_filter,forms]
    simp [ne,←two_mul,show (2:ZMod 2)=0 by decide]
  change ∑Q∈A,∑U∈Q.powersetCard 3,g U=0
  calc
    _ = ∑Q∈A,∑U∈B,if U⊆Q then g U else 0 := sum_congr rfl one
    _ = ∑U∈B,∑Q∈A,if U⊆Q then g U else 0 := sum_comm
    _ = 0 := sum_eq_zero twice

/-- Under the old signs, if a nonconvex union has three convex deletion
faces, all its quadruples containing the whole triangle have nonzero parity. -/
private theorem common_defect {α : Type*} [DecidableEq α] (g : Finset α→ZMod 2)
    {T K : Finset α} (three:T.card=3)
    (faces : ∀Q⊆K∪T,Q.card=4 → ¬T⊆Q → ∑U∈Q.powersetCard 3,g U=0)
    (bad : ∃Q⊆K∪T,Q.card=4 ∧ ∑U∈Q.powersetCard 3,g U≠0)
    {Q : Finset α} (inside:Q⊆K∪T) (sz:Q.card=4) (allT:T⊆Q) :
    ∑U∈Q.powersetCard 3,g U≠0 := by
  classical
  let defect (V : Finset α) := ∑U∈V.powersetCard 3,g U
  obtain ⟨W,ws,wsize,wn⟩:=bad
  have tw:T⊆W:=by by_contra h;exact wn (faces _ ws wsize h)
  obtain ⟨a,ae⟩:=card_eq_one.mp (show (W\T).card=1 by rw [card_sdiff_of_subset tw,wsize,three])
  obtain ⟨b,be⟩:=card_eq_one.mp (show (Q\T).card=1 by rw [card_sdiff_of_subset allT,sz,three])
  have am : a∈W\T := ae ▸ mem_singleton_self a
  have bm : b∈Q\T := be ▸ mem_singleton_self b
  have an:=(mem_sdiff.mp am).2
  have bn:=(mem_sdiff.mp bm).2
  have aw:=sdiff_union_of_subset tw
  have bq:=sdiff_union_of_subset allT
  rw [ae,singleton_union] at aw
  rw [be,singleton_union] at bq
  intro zero
  by_cases same:a=b
  · exact wn (by rwa [←aw,same,bq])
  let P:=insert a (insert b T)
  have ps : P⊆K∪T := insert_subset (ws (mem_sdiff.mp am).1)
    (insert_subset (inside (mem_sdiff.mp bm).1) subset_union_right)
  have five : P.card=5 := by simp [P,same,an,bn,three]
  have parity:=pentad_even g P five
  change (∑V∈P.powersetCard 4,defect V)=0 at parity
  have Wsub : W⊆P := by
    rw [←aw]
    exact insert_subset (mem_insert_self ..) (fun _ hx=>mem_insert_of_mem (mem_insert_of_mem hx))
  have mw:W∈P.powersetCard 4:=mem_powersetCard.mpr ⟨Wsub,wsize⟩
  have off (V : Finset α) (mem:V∈P.powersetCard 4) (ne:V≠W) : defect V=0 := by
    obtain ⟨vp,vc⟩:=mem_powersetCard.mp mem
    by_cases contained:T⊆V
    · obtain ⟨c,ce⟩:=card_eq_one.mp (show (V\T).card=1 by rw [card_sdiff_of_subset contained,vc,three])
      have cm : c∈V\T := ce ▸ mem_singleton_self c
      have cp := vp (mem_sdiff.mp cm).1
      have cq:=sdiff_union_of_subset contained
      rw [ce,singleton_union] at cq
      rcases mem_insert.mp cp with ca|xs
      · exact (ne (cq.symm.trans (ca ▸ aw))).elim
      rcases mem_insert.mp xs with cb|seen
      · simpa only [←cq,cb,bq,defect] using zero
      · exact ((mem_sdiff.mp cm).2 seen).elim
    · exact faces _ (vp.trans ps) vc contained
  have only : (∑V∈P.powersetCard 4,defect V)=defect W :=
    sum_eq_single W off (fun absent=>(absent mw).elim)
  exact wn (only.symm.trans parity)

private theorem wall_propagates {α : Type*} [DecidableEq α] (a b : Finset α→ZMod 2)
    {T K : Finset α} (three:T.card=3) (aT:a T=1) (bT:b T=0)
    (same : ∀U:Finset α,U.card=3 → U≠T → a U=b U)
    (faces : ∀E⊆T,E.card=2 → ∀Q⊆K∪E,Q.card=4 → ∑U∈Q.powersetCard 3,a U=0)
    (bad : ¬∀Q⊆K∪T,Q.card=4 → ∑U∈Q.powersetCard 3,a U=0) :
    ∀Q⊆K∪T,Q.card=4 → ∑U∈Q.powersetCard 3,b U=0 := by
  classical
  have clearFace (Q : Finset α) (inside:Q⊆K∪T) (four:Q.card=4) (off:¬T⊆Q) :
      ∑U∈Q.powersetCard 3,a U=0 := by
    have few : (Q∩T).card≤2 := by
      have lo := card_le_card (inter_subset_right (s₁:=Q) (s₂:=T))
      by_contra! large
      have eq := eq_of_subset_of_card_le (inter_subset_right (s₁:=Q) (s₂:=T)) (by omega)
      exact off (fun x hx=>(mem_inter.mp (show x∈Q∩T by rw [eq];exact hx)).1)
    obtain ⟨E,qe,et,sz⟩:=exists_subsuperset_card_eq inter_subset_right few (by omega : 2≤T.card)
    apply faces E et sz Q _ four
    intro x hx
    rcases mem_union.mp (inside hx) with hk|ht
    · exact mem_union_left _ hk
    · exact mem_union_right _ (qe (mem_inter.mpr ⟨hx,ht⟩))
  intro Q qs four
  let V:=Q.powersetCard 3
  by_cases through:T⊆Q
  · push Not at bad
    have corrupt := common_defect a three clearFace bad qs four through
    have hit:T∈V:=mem_powersetCard.mpr ⟨through,three⟩
    have off : ∑U∈V.erase T,a U=∑U∈V.erase T,b U :=
      sum_congr rfl (fun U hu=>same U (mem_powersetCard.mp (mem_erase.mp hu).2).2 (mem_erase.mp hu).1)
    have aSum := sum_erase_add _ a hit
    have bSum := sum_erase_add _ b hit
    have one : ∑U∈V,a U=1 := (by decide : ∀z:ZMod 2,z≠0 → z=1) _ corrupt
    change ∑U∈V,b U=0
    rw [aT,one,off] at aSum
    rw [bT,add_zero] at bSum
    exact bSum ▸ (add_left_injective (1:ZMod 2) (aSum.trans (zero_add _).symm))
  · rw [←clearFace Q qs four through]
    apply sum_congr rfl
    intro U hu
    apply (same U (mem_powersetCard.mp hu).2 _).symm
    exact fun eq=>through (eq ▸ (mem_powersetCard.mp hu).1)

/-- On an increasing quadruple, zero parity forces both endpoint pairs of
orientation signs to agree. This uses the planar one-change law. -/
private theorem four_sides (x y : ℝ² →ₗ[ℝ] ℝ) (D : ℝ²→ℝ²→ℝ²→ℝ)
    (actual : ∀a b c,D a b c=(x b-x a)*(y c-y a)-(y b-y a)*(x c-x a))
    (a b c d : ℝ²) (ab:x a<x b) (bc:x b<x c) (cd:x c<x d) :
    (((if 0<D a b c then 1 else 0) + (if 0<D a b d then 1 else 0) +
      (if 0<D a c d then 1 else 0) + (if 0<D b c d then 1 else 0) : ZMod 2)=0) →
    ((0<D a b c ↔ 0<D a b d) ∧ (0<D a c d ↔ 0<D b c d)) := by
  have law:=@WallSigns.signotope _ x y D actual a b c d ab bc cd
  have finite : ∀A B C E:Bool,
      (((A=C) → (A=B)) ∧ ((A=E) → (A=B)) ∧ ((A=E) → (A=C)) ∧ ((B=E) → (B=C))) →
      ((if A then 1 else 0)+(if B then 1 else 0)+(if C then 1 else 0)+(if E then 1 else 0):ZMod 2)=0 →
      A=B ∧ C=E := by decide +kernel
  have parity := finite (decide (0<D a b c)) (decide (0<D a b d)) (decide (0<D a c d))
    (decide (0<D b c d)) (by simpa only [decide_eq_decide] using law)
  simpa only [decide_eq_true_eq,decide_eq_decide] using parity

private theorem ordered_triple {N : ℕ} {i j k : Fin N} (ij:i<j) (jk:j<k) :
    let s : Finset (Fin N) := {i,j,k}
    ∃ q : s.card=3, s.orderEmbOfFin q 0=i ∧ s.orderEmbOfFin q 1=j ∧ s.orderEmbOfFin q 2=k := by
  classical
  let s : Finset (Fin N) := {i,j,k}
  have size : s.card=3 := by simp [s,ij.ne,jk.ne,(ij.trans jk).ne]
  let e:=s.orderEmbOfFin size
  have mem (v:Fin 3) : e v=i ∨ e v=j ∨ e v=k := by
    have member : e v∈s := s.orderEmbOfFin_mem size v
    simpa only [s,mem_insert,mem_singleton] using member
  have a:=mem 0;have b:=mem 1;have c:=mem 2
  have m₁:=e.strictMono (by decide : (0:Fin 3)<1)
  have m₂:=e.strictMono (by decide : (1:Fin 3)<2)
  refine ⟨size,?_⟩
  change e 0=i ∧ e 1=j ∧ e 2=k
  grind

private theorem size_le_threshold (n : ℕ) (hn:3≤n) : n≤2^(n-2)+1 := by
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [show k+1-2=(k-2)+1 by omega,pow_succ]
    have :=Nat.two_pow_pos (k-2)
    omega

/-- A monotone path from any strictly ordered real placement to an all-positive
word. Each sign change is witnessed by a vertical motion of just the middle
point of the flipped triple, at the same strictly increasing abscissae. -/
def H1 : Prop :=
  ∀n:ℕ, 4≤n →
  let N:=2^(n-2)+1
  ∀x y:Fin N→ℝ,
  let Trip := {S : Finset (Fin N) // S.card=3}
  let det := fun (z:Fin N→ℝ) (s:Trip) =>
    let e:=s.val.orderEmbOfFin s.property
    (x (e 1)-x (e 0))*(z (e 2)-z (e 0))-(z (e 1)-z (e 0))*(x (e 2)-x (e 0))
  let rep := fun (z:Fin N→ℝ) (w:Finset (Fin N)→ZMod 2) =>
    ∀s:Trip, det z s≠0 ∧ w s.val=(if 0<det z s then 1 else 0)
  StrictMono x → (∀s:Trip,det y s≠0) →
  ∃L:ℕ,∃f:ℕ→Finset (Fin N)→ZMod 2, rep y (f 0) ∧ (∀s:Trip,f L s.val=1) ∧
    ∀i,i<L → ∃T:Trip, f i T.val=0 ∧ f (i+1) T.val=1 ∧
      (∀s:Trip,s≠T → f i s.val=f (i+1) s.val) ∧
      ∃u v:Fin N→ℝ, rep u (f i) ∧ rep v (f (i+1)) ∧
        (∀j,j≠T.val.orderEmbOfFin T.property 1 → u j=v j) ∧
        v (T.val.orderEmbOfFin T.property 1)<u (T.val.orderEmbOfFin T.property 1)

/-- On the positive side of a legal wall at the conjectured threshold,
if every polygon contains the flipped triple there is a competing core.
All three deletion faces extend it, while the whole triple fails to do so. -/
def H2 : Prop :=
  ∀n:ℕ, 4≤n →
  let N:=2^(n-2)+1
  ∀x:Fin N→ℝ,
  let Trip := {S : Finset (Fin N) // S.card=3}
  let det := fun (z:Fin N→ℝ) (s:Trip) =>
    let e:=s.val.orderEmbOfFin s.property
    (x (e 1)-x (e 0))*(z (e 2)-z (e 0))-(z (e 1)-z (e 0))*(x (e 2)-x (e 0))
  let rep := fun (z:Fin N→ℝ) (w:Finset (Fin N)→ZMod 2) =>
    ∀s:Trip, det z s≠0 ∧ w s.val=(if 0<det z s then 1 else 0)
  let poly := fun (word:Finset (Fin N)→ZMod 2) (S:Finset (Fin N)) =>
    ∀Q⊆S,Q.card=4 → ∑U∈Q.powersetCard 3,word U=0
  ∀a b:Finset (Fin N)→ZMod 2,∀T:Trip,
  StrictMono x → a T.val=1 → b T.val=0 → (∀s:Trip,s≠T → a s.val=b s.val) →
  (∃u v:Fin N→ℝ,rep u a ∧ rep v b ∧ (∀j,j≠T.val.orderEmbOfFin T.property 1 → u j=v j) ∧
    u (T.val.orderEmbOfFin T.property 1)<v (T.val.orderEmbOfFin T.property 1)) →
  (∃S,S.card=n ∧ poly a S) → (∀S,S.card=n → poly a S → T.val⊆S) →
  ∃K:Finset (Fin N),Disjoint K T.val ∧ K.card=n-3 ∧
    (∀E⊆T.val,E.card=2 → poly a (K∪E)) ∧ ¬poly a (K∪T.val)

open Filter Polynomial
open scoped Topology

/-- The path child is constructive at fixed abscissae. The lift velocities
are given by the integer powers of a sufficiently large common base. -/
theorem proved_path : H1 := by
  classical
  let Triple (n : ℕ) := {s : Finset (Fin n) // s.card=3}
  let lab {n : ℕ} (s : Triple n) (i : Fin 3) : Fin n := s.val.orderEmbOfFin s.property i
  have in_support {n : ℕ} (s : Triple n) (i : Fin 3) : lab s i∈s.val :=
    s.val.orderEmbOfFin_mem s.property i
  have ordered {n : ℕ} (s : Triple n) : lab s 0 < lab s 1 ∧ lab s 1 < lab s 2 :=
    ⟨(s.val.orderEmbOfFin s.property).strictMono (by decide : (0:Fin 3)<1),
     (s.val.orderEmbOfFin s.property).strictMono (by decide : (1:Fin 3)<2)⟩
  have labels {n : ℕ} (s : Triple n) : ({lab s 0,lab s 1,lab s 2}:Finset (Fin n))=s.val := by
    have o:=ordered s
    apply eq_of_subset_of_card_le (insert_subset (in_support s 0)
      (insert_subset (in_support s 1) (singleton_subset_iff.mpr (in_support s 2))))
    rw [s.property]
    simp [o.1.ne,o.2.ne,(o.1.trans o.2).ne]
  let det {n : ℕ} (x y : Fin n→ℝ) (s : Triple n) : ℝ :=
    let i:=lab s 0;let j:=lab s 1;let k:=lab s 2
    (x j-x i)*(y k-y i)-(y j-y i)*(x k-x i)
  let powers {n : ℕ} (b : ℝ) (i : Fin n) := b^i.val
  let velocity {n : ℕ} (x : Fin n→ℝ) (s : Triple n) : ℝ[X] :=
    let i:=lab s 0;let j:=lab s 1;let k:=lab s 2
    monomial i.val (x k-x j) + monomial j.val (x i-x k) + monomial k.val (x j-x i)
  have eval_velocity {n : ℕ} (x : Fin n→ℝ) (s : Triple n) (b : ℝ) :
      (velocity x s).eval b=det x (powers b) s := by
    simp only [velocity,eval_add,eval_monomial,det,powers]
    ring
  have coeff_eq {n : ℕ} (x : Fin n→ℝ) (s : Triple n) (u : Fin n) :
      (velocity x s).coeff u.val=
        (if lab s 0=u then x (lab s 2)-x (lab s 1) else 0)+
        (if lab s 1=u then x (lab s 0)-x (lab s 2) else 0)+
        (if lab s 2=u then x (lab s 1)-x (lab s 0) else 0) := by
    by_cases e₀ : lab s 0=u <;> by_cases e₁ : lab s 1=u <;> by_cases e₂ : lab s 2=u <;>
      simp [velocity,coeff_monomial,Fin.val_inj,e₀,e₁,e₂]
  have coeff_outside {n : ℕ} (x : Fin n→ℝ) (s : Triple n) {u : Fin n} (outside : u∉s.val) :
      (velocity x s).coeff u.val=0 := by
    have ne (j : Fin 3) : lab s j≠u := fun eq=>outside (eq ▸ in_support s j)
    simp [coeff_eq,ne]
  have coeff_inside {n : ℕ} (x : Fin n→ℝ) (hx : StrictMono x) (s : Triple n) {u : Fin n} (mem : u∈s.val) :
      (velocity x s).coeff u.val≠0 := by
    rw [←labels s] at mem
    simp only [mem_insert,mem_singleton] at mem
    obtain ⟨p,q⟩ := ordered s
    have a:=hx p; have b:=hx q; have c:=a.trans b
    rcases mem with e|e|e <;> subst u <;>
      simp [coeff_eq,p.ne,p.ne',q.ne,q.ne',(p.trans q).ne,(p.trans q).ne',
        sub_ne_zero.mpr a.ne',sub_ne_zero.mpr b.ne',sub_ne_zero.mpr c.ne]
  have collision_polynomial {n : ℕ} (x : Fin n→ℝ) (hx : StrictMono x) (a : Triple n→ℝ)
      (nz : ∀t,a t≠0) {s t : Triple n} (diff : s≠t) :
      C (a s)*velocity x t-C (a t)*velocity x s≠0 := by
    classical
    have miss : ¬t.val⊆s.val := by
      intro sub
      exact diff (Subtype.ext (eq_of_subset_of_card_le sub (by rw [s.property,t.property])).symm)
    obtain ⟨u,ut,us⟩:=not_subset.mp miss
    intro zero
    have eq:=congrArg (fun p : ℝ[X]=>p.coeff u.val) zero
    simp only [coeff_sub,coeff_C_mul,coeff_zero,coeff_outside x s us,mul_zero,sub_zero] at eq
    exact (mul_ne_zero (nz s) (coeff_inside x hx t ut)) eq
  have eventually_positive {n : ℕ} (x : Fin n→ℝ) (hx : StrictMono x) (s : Triple n) :
      ∀ᶠ b : ℝ in atTop, 0<det x (powers b) s := by
    let i:=lab s 0;let j:=lab s 1;let k:=lab s 2
    have ij : i<j := (ordered s).1
    have jk : j<k := (ordered s).2
    have one:=sub_pos.mpr (hx ij)
    have two:=sub_pos.mpr (hx jk)
    filter_upwards [eventually_gt_atTop (max 1 ((x k-x i)/(x j-x i)))] with b hb
    have bh : 1<b := (le_max_left ..).trans_lt hb
    have rel := (div_lt_iff₀ one).mp ((le_max_right ..).trans_lt hb)
    have power : b^(j.val+1)≤b^k.val := pow_le_pow_right₀ bh.le (show j.val+1≤k.val from jk)
    have pp : 0<b^j.val := pow_pos (by linarith) _
    have lhs := mul_lt_mul_of_pos_right rel pp
    have rhs := mul_le_mul_of_nonneg_left power one.le
    have extra := mul_pos two (pow_pos (by linarith : 0<b) i.val)
    change 0 < (x j-x i)*(b^k.val-b^i.val)-(b^j.val-b^i.val)*(x k-x i)
    rw [pow_succ] at rhs
    linarith only [lhs,rhs,extra]
  have generic_base {n : ℕ} (x y : Fin n→ℝ) (hx : StrictMono x) (general : ∀s,det x y s≠0) :
      ∃ B : ℕ, 1<B ∧ (∀s,0<det x (powers (B:ℝ)) s) ∧
        ∀s t:Triple n,s≠t → det x y s*det x (powers (B:ℝ)) t≠det x y t*det x (powers (B:ℝ)) s := by
    classical
    have pos : ∀ᶠ b : ℝ in atTop, ∀s : Triple n,0<det x (powers b) s :=
      eventually_all.mpr (eventually_positive x hx)
    have apart : ∀ᶠ b : ℝ in atTop, ∀s t:Triple n,s≠t →
        det x y s*det x (powers b) t≠det x y t*det x (powers b) s := by
      apply eventually_all.mpr
      intro s
      apply eventually_all.mpr
      intro t
      by_cases same:s=t
      · exact Eventually.of_forall (fun _ neq=>False.elim (neq same))
      let p:=C (det x y s)*velocity x t-C (det x y t)*velocity x s
      have nonzero : p≠0 := collision_polynomial x hx (det x y) general same
      obtain ⟨m,bound⟩:=exists_max_root p nonzero
      filter_upwards [eventually_gt_atTop m] with b hb
      intro _ eq
      have z : p.IsRoot b := by
        simp [p,IsRoot,eval_velocity,eq]
      exact hb.not_ge (bound b z)
    obtain ⟨k,after⟩:=eventually_atTop.mp (pos.and apart)
    obtain ⟨B,hB⟩:=exists_nat_gt (max 1 k)
    have hi : 1<(B:ℝ) := (le_max_left ..).trans_lt hB
    exact ⟨B,by exact_mod_cast hi,after (B:ℝ) ((le_max_right ..).trans_lt hB).le⟩
  let lift {n : ℕ} (y : Fin n→ℝ) (B : ℕ) (t : ℝ) (i : Fin n) := y i+t*powers (B:ℝ) i
  have det_lift {n : ℕ} (x y : Fin n→ℝ) (B : ℕ) (t : ℝ) (s : Triple n) :
      det x (lift y B t) s=det x y s+t*det x (powers (B:ℝ)) s := by
    unfold det lift;ring
  have monotone_lift {n : ℕ} (x y : Fin n→ℝ) (hx : StrictMono x) (general : ∀s,det x y s≠0) :
      ∃ (B : ℕ) (wall : Triple n→ℝ) (finish : ℝ), 1<B ∧
        Function.Injective wall ∧ 0<finish ∧ (∀s,wall s<finish) ∧
        (∀s,wall s≠0) ∧ (∀s,0<wall s ↔ det x y s<0) ∧
        (∀s, 0<det x (powers (B:ℝ)) s) ∧
        (∀s t,det x (lift y B t) s=det x (powers (B:ℝ)) s*(t-wall s)) ∧
        (∀s,0<det x (lift y B finish) s) := by
    classical
    obtain ⟨B,big,pos,dist⟩:=generic_base x y hx general
    let v:=fun s=>det x (powers (B:ℝ)) s
    let wall:=fun s=> -det x y s/v s
    have root (s) : v s*wall s= -det x y s := by
      dsimp only [wall]
      exact mul_div_cancel₀ _ (pos s).ne'
    have divide (s t) : det x (lift y B t) s=v s*(t-wall s) := by
      rw [det_lift]
      change det x y s + t*v s = v s*(t-wall s)
      rw [mul_sub (v s) t (wall s),root s]
      ring
    have inj : Function.Injective wall := by
      intro s t eq
      by_contra neq
      exact dist s t neq (by
        change -det x y s/v s= -det x y t/v t at eq
        have cross:= (div_eq_div_iff (pos s).ne' (pos t).ne').mp eq
        linarith only [cross])
    let finish : ℝ := (∑s : Triple n, |wall s|)+1
    have sum_nonneg : 0 ≤ ∑s : Triple n, |wall s| := sum_nonneg (fun s _=>abs_nonneg (wall s))
    have larger (s : Triple n) : wall s<finish := by
      have v₁ := single_le_sum (f:=fun q:Triple n=>|wall q|) (fun q _=>abs_nonneg (wall q)) (mem_univ s)
      have v₂:=le_abs_self (wall s)
      dsimp only [finish]
      linarith
    refine ⟨B,wall,finish,big,inj,by dsimp only [finish];linarith,larger,?_,?_,pos,divide,?_⟩
    · intro s
      exact div_ne_zero (neg_ne_zero.mpr (general s)) (pos s).ne'
    · intro s
      change 0 < -det x y s/v s ↔ _
      rw [div_pos_iff_of_pos_right (pos s),neg_pos]
    · intro s
      rw [divide];exact mul_pos (pos s) (sub_pos.mpr (larger s))
  let Word (n : ℕ) := Triple n → Prop
  let word {n : ℕ} (x y : Fin n → ℝ) : Word n := fun s => 0 < det x y s
  let spike {n : ℕ} (j i : Fin n) : ℝ := if i=j then 1 else 0
  let bump {n : ℕ} (y : Fin n → ℝ) (j : Fin n) (e : ℝ) (i : Fin n) :=
    y i + e * spike j i
  have det_bump {n : ℕ} (x y : Fin n → ℝ) (j : Fin n) (e : ℝ) (s : Triple n) :
      det x (bump y j e) s = det x y s + e * det x (spike j) s := by
    unfold det bump
    ring
  have middle_coeff {n : ℕ} (x : Fin n → ℝ) (s : Triple n) :
      det x (spike (lab s 1)) s = x (lab s 0) - x (lab s 2) := by
    obtain ⟨ij,jk⟩ := ordered s
    simp [det,spike,ij.ne,jk.ne']
  let WallMove {n : ℕ} (x : Fin n → ℝ) (s : Triple n) (w z : Word n) : Prop :=
    ¬w s ∧ z s ∧ (∀q, q≠s → (w q ↔ z q)) ∧
    ∃ (y : Fin n → ℝ) (ε : ℝ), 0<ε ∧
      (∀e, det x (bump y (lab s 1) e) s = e * (x (lab s 0) - x (lab s 2))) ∧
      ∀e, |e|≤ε → ∀q, q≠s → det x (bump y (lab s 1) e) q ≠ 0 ∧
        (0 < det x (bump y (lab s 1) e) q ↔ w q)
  let Step {n : ℕ} (x : Fin n → ℝ) (w z : Word n) := ∃s, WallMove x s w z
  have stable_near {n : ℕ} (x y : Fin n → ℝ) (s : Triple n)
      (nz : ∀q, q≠s → det x y q≠0) :
      ∃ ε : ℝ, 0<ε ∧ ∀e, |e|≤ε → ∀q, q≠s →
        0 < det x y q * det x (bump y (lab s 1) e) q := by
    classical
    have one (q : Triple n) : ∀ᶠ e : ℝ in 𝓝 0, q≠s →
        0 < det x y q * det x (bump y (lab s 1) e) q := by
      by_cases eq : q=s
      · exact Eventually.of_forall (fun _ ne => False.elim (ne eq))
      let a := det x y q
      let v := det x (spike (lab s 1)) q
      have ct : ContinuousAt (fun e : ℝ => a * (a + e*v)) 0 := by fun_prop
      have positive : 0 < a * (a + 0*v) := by
        simpa using mul_self_pos.mpr (nz q eq)
      filter_upwards [ct.eventually (lt_mem_nhds positive)] with e h
      intro _
      simpa only [det_bump] using h
    have allq := eventually_all.mpr one
    obtain ⟨δ,goodδ,ball⟩ := Metric.eventually_nhds_iff.mp allq
    refine ⟨δ/2,by linarith,?_⟩
    intro e he
    apply ball
    rw [Real.dist_eq,sub_zero]
    linarith
  have realize_wall {n : ℕ} (x y : Fin n → ℝ) (B : ℕ) (wall : Triple n → ℝ)
      (inj : Function.Injective wall) (pos : ∀s, 0<det x (powers (B:ℝ)) s)
      (factor : ∀s t, det x (lift y B t) s = det x (powers (B:ℝ)) s * (t-wall s))
      (s : Triple n) : WallMove x s (fun q => wall q < wall s) (fun q => wall q ≤ wall s) := by
    let Y := lift y B (wall s)
    have f (q : Triple n) : det x Y q = det x (powers (B:ℝ)) q * (wall s-wall q) := factor q _
    have nz (q : Triple n) (ne : q≠s) : det x Y q≠0 := by
      rw [f]
      exact mul_ne_zero (pos q).ne' (sub_ne_zero.mpr (fun eq => ne (inj eq.symm)))
    obtain ⟨ε,positive,stable⟩ := stable_near x Y s nz
    refine ⟨lt_irrefl _,le_rfl, fun q ne => ⟨le_of_lt, fun le =>
      lt_of_le_of_ne le (fun eq => ne (inj eq))⟩,Y,ε,positive,?_,?_⟩
    · intro e
      rw [det_bump,f,sub_self,mul_zero,zero_add,middle_coeff]
    · intro e bound q ne
      have same := stable e bound q ne
      have old : 0<det x Y q ↔ wall q<wall s := by
        rw [f,mul_pos_iff_of_pos_left (pos q),sub_pos]
      rcases mul_pos_iff.mp same with ⟨a,b⟩ | ⟨a,b⟩
      · exact ⟨b.ne',iff_of_true b (old.mp a)⟩
      · exact ⟨b.ne,iff_of_false b.not_gt (fun lt => a.not_gt (old.mpr lt))⟩
  let chain {I : Type} (R : I→I→Prop) (a : I) (k : ℕ) (b : I) :=
    ∃f:ℕ→I, f 0=a ∧ f k=b ∧ ∀i,i<k → R (f i) (f (i+1))
  have singleton {I:Type} (R:I→I→Prop) (a:I) : chain R a 0 a := by
    change ∃ f : ℕ → I, f 0=a ∧ f 0=a ∧ ∀i : ℕ,i<0 → R (f i) (f (i+1))
    exact ⟨fun _ : ℕ => a,rfl,rfl,fun i hi=>((Nat.not_lt_zero i) hi).elim⟩
  have append {I:Type} (R:I→I→Prop) {a b c:I} {k:ℕ} (p:chain R a k b) (e:R b c) :
      chain R a (k+1) c := by
    obtain ⟨f,start,last,step⟩ := p
    let g := fun i : ℕ=>if i≤k then f i else c
    refine ⟨g,by simp [g,start],by simp [g],?_⟩
    intro i hi
    by_cases eq:i=k
    · subst i;simpa [g,last] using e
    · have before:i<k:=by omega
      simpa [g,before.le,show i+1≤k by omega] using step i before
  have cross_all {I : Type} [Fintype I] (f : I → ℝ)
      (inj : Function.Injective f) (nz : ∀i, f i≠0) (R : (I→Prop)→(I→Prop)→Prop)
      (cross : ∀s, 0<f s → R (fun q => f q < f s) (fun q => f q ≤ f s)) :
      chain R (fun q => f q<0) ((univ : Finset I).filter (fun q => 0<f q)).card (fun _ => True) := by
    classical
    let state := fun (T : Finset I) (q : I) => f q<0 ∨ q∈T
    have induction_step (T : Finset I) : (∀q∈T, 0<f q) →
        (∀s∈T, ∀q, 0<f q → f q<f s → q∈T) →
        chain R (fun q => f q<0) T.card (state T) := by
      induction T using Finset.strongInductionOn with
      | _ T ih =>
        intro positive initial
        by_cases occupied : T.Nonempty
        · obtain ⟨s,mem,hi⟩:=exists_max_image T f occupied
          have earlier :=  ih (T.erase s) (erase_ssubset mem)
            (fun q m => positive q (mem_erase.mp m).2) (by
              intro t ht q pos lt
              have tm := (mem_erase.mp ht).2
              exact mem_erase.mpr ⟨fun eq => (hi t tm).not_gt (eq ▸ lt), initial t tm q pos lt⟩)
          have before : state (T.erase s) = fun q => f q < f s := by
            funext q
            apply propext
            constructor
            · rintro (neg | inT)
              · exact neg.trans (positive s mem)
              · obtain ⟨ne,m⟩ := mem_erase.mp inT
                exact lt_of_le_of_ne (hi q m) (fun eq => ne (inj eq))
            · intro lt
              rcases lt_or_gt_of_ne (nz q) with neg|pos
              · exact Or.inl neg
              · exact Or.inr (mem_erase.mpr ⟨fun eq => lt.ne (congrArg f eq),initial s mem q pos lt⟩)
          have after : state T = fun q => f q ≤ f s := by
            funext q
            apply propext
            constructor
            · rintro (neg | m)
              · exact (neg.trans (positive s mem)).le
              · exact hi q m
            · intro le
              rcases lt_or_eq_of_le le with lower|equal
              · rcases lt_or_gt_of_ne (nz q) with neg|pos
                · exact Or.inl neg
                · exact Or.inr (initial s mem q pos lower)
              · exact Or.inr ((inj equal).symm ▸ mem)
          rw [before] at earlier
          rw [after,←Finset.card_erase_add_one mem]
          exact append R earlier (cross s (positive s mem))
        · have empty : T=∅ := not_nonempty_iff_eq_empty.mp occupied
          subst T
          simpa [state] using (singleton R (fun q => f q<0))
    let T := (univ : Finset I).filter (fun q => 0<f q)
    have path := induction_step T (fun q m => (mem_filter.mp m).2)
      (fun _ _ _ pos _ => mem_filter.mpr ⟨mem_univ _,pos⟩)
    have last : state T=fun _ => True := by
      funext q
      apply propext
      exact iff_true_intro (by
        rcases lt_or_gt_of_ne (nz q) with neg|pos
        · exact Or.inl neg
        · exact Or.inr (mem_filter.mpr ⟨mem_univ _,pos⟩))
    rwa [last] at path
  have monotone_path {n : ℕ} (x y : Fin n → ℝ) (hx : StrictMono x) (general : ∀s,det x y s≠0) :
      chain (Step x) (word x y) ((univ : Finset (Triple n)).filter (fun q => det x y q<0)).card
        (fun _ => True) := by
    classical
    obtain ⟨B,wall,finish,_,inj,_,_,nz,on,pos,factor,_⟩ := monotone_lift x y hx general
    have path := cross_all wall inj nz (Step x) (fun s _ => ⟨s,realize_wall x y B wall inj pos factor s⟩)
    have start : (fun q => wall q<0)=word x y := by
      funext q
      apply propext
      change wall q<0 ↔ 0<det x y q
      have diff := on q
      rcases lt_or_gt_of_ne (nz q) with neg|positive
      · exact iff_of_true neg (lt_of_le_of_ne (not_lt.mp (fun h => neg.not_gt (diff.mpr h))) (general q).symm)
      · exact iff_of_false positive.not_gt (diff.mp positive).not_gt
    rw [start] at path
    simpa only [on] using path
  let encode {N:ℕ} (a : Word N) (Q : Finset (Fin N)) : ZMod 2 :=
    if h:Q.card=3 then (if a ⟨Q,h⟩ then 1 else 0) else 0
  have encoded {N:ℕ} (a : Word N) (s:Triple N) :
      encode a s.val=(if a s then 1 else 0) := by simp [encode,s.property]
  let Represents {N:ℕ} (x y : Fin N→ℝ) (a:Word N) : Prop :=
    ∀s:Triple N, det x y s≠0 ∧ encode a s.val=(if 0<det x y s then 1 else 0)
  have neighboring {N:ℕ} (x:Fin N→ℝ) (hx:StrictMono x)
      {a b:Word N} (edge:Step x a b) :
      ∃T : Triple N, encode a T.val=0 ∧ encode b T.val=1 ∧
        (∀s:Triple N,s≠T → encode a s.val=encode b s.val) ∧
        ∃u v : Fin N→ℝ, Represents x u a ∧ Represents x v b ∧
          (∀j,j≠T.val.orderEmbOfFin T.property 1 → u j=v j) ∧
          v (T.val.orderEmbOfFin T.property 1) < u (T.val.orderEmbOfFin T.property 1) := by
    obtain ⟨T,before,after,same,y,e,pos,root,rest⟩:=edge
    let u:=bump y (lab T 1) e
    let v:=bump y (lab T 1) (-e)
    have order:=ordered T
    have negative : x (lab T 0)-x (lab T 2)<0 := sub_neg.mpr (hx (order.1.trans order.2))
    have uT : det x u T<0 := by
      dsimp [u]
      rw [root e]
      exact mul_neg_of_pos_of_neg pos negative
    have vT : 0<det x v T := by
      dsimp [v]
      rw [root (-e)]
      exact mul_pos_of_neg_of_neg (neg_neg_of_pos pos) negative
    refine ⟨T,by rw [encoded,if_neg before],by rw [encoded,if_pos after],?_,u,v,?_,?_,?_,?_⟩
    · intro s ne
      rw [encoded,encoded,propext (same s ne)]
    · intro s
      by_cases eq:s=T
      · subst s
        exact ⟨uT.ne,by rw [encoded,if_neg before,if_neg uT.not_gt]⟩
      · have r:=rest e (by rw [abs_of_pos pos]) s eq
        exact ⟨r.1,by rw [encoded,←propext r.2]⟩
    · intro s
      by_cases eq:s=T
      · subst s
        exact ⟨vT.ne',by rw [encoded,if_pos after,if_pos vT]⟩
      · have r:=rest (-e) (by rw [abs_neg,abs_of_pos pos]) s eq
        exact ⟨r.1,by rw [encoded,←propext (same s eq),←propext r.2]⟩
    · intro j ne
      change j≠lab T 1 at ne
      simp [u,v,bump,spike,ne]
    · change v (lab T 1)<u (lab T 1)
      simp [u,v,bump,spike]
      linarith
  intro n _ N x y TripleType dt rep hx general
  have nonzero : ∀s:Triple N,det x y s≠0:=general
  let L:=((univ : Finset (Triple N)).filter (fun q => det x y q<0)).card
  obtain ⟨f,first,last,edges⟩ := monotone_path x y hx nonzero
  refine ⟨L,fun t=>encode (f t),?_,?_,?_⟩
  · intro s
    exact ⟨general s,by change encode (f 0) s.val=_;rw [first,encoded]⟩
  · intro s
    change encode (f L) s.val=1
    rw [last]
    simpa only [if_true] using (encoded (fun _ : Triple N => True) (show Triple N from s))
  · intro t ht
    exact neighboring x hx (edges t ht)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos107_erdos_107_R1.H1 := by
  intro path protect n hn
  classical
  by_cases small:n=3
  · subst n
    simpa only [Erdos107.f_three_eq] using (show 3≤2^(3-2)+1 by decide)
  have large:4≤n:=by omega
  apply Nat.sInf_le
  intro P sz gp
  let N:=2^(n-2)+1
  obtain ⟨x,y,p,mem,mon,nz⟩:=WallOrder.enumerate P sz gp
  let X : Fin N→ℝ:=fun i=>x (p i)
  let Y : Fin N→ℝ:=fun i=>y (p i)
  let D := fun a b c : ℝ² => (x b-x a)*(y c-y a)-(y b-y a)*(x c-x a)
  let Trip := {S : Finset (Fin N) // S.card=3}
  let det := fun (z:Fin N→ℝ) (T:Trip) =>
    let e:=T.val.orderEmbOfFin T.property
    (X (e 1)-X (e 0))*(z (e 2)-z (e 0))-(z (e 1)-z (e 0))*(X (e 2)-X (e 0))
  let rep := fun (z:Fin N→ℝ) (g:Finset (Fin N)→ZMod 2) =>
    ∀T:Trip,det z T≠0 ∧ g T.val=(if 0<det z T then 1 else 0)
  let poly := fun (g : Finset (Fin N)→ZMod 2) (S : Finset (Fin N)) =>
    ∀Q⊆S,Q.card=4 → ∑U∈Q.powersetCard 3,g U=0
  have init : ∀T:Trip,det Y T≠0 := by
    intro T
    let e:=T.val.orderEmbOfFin T.property
    exact nz _ _ _ (e.strictMono (by decide : (0:Fin 3)<1)) (e.strictMono (by decide : (1:Fin 3)<2))
  obtain ⟨L,f,start,last,steps⟩:=path n large X Y mon init
  have sizeN : n≤(univ : Finset (Fin N)).card := by simpa [N] using size_le_threshold n hn
  obtain ⟨S,_,size⟩:=(univ : Finset (Fin N)).exists_subset_card_eq sizeN
  have terminal : ∃S,S.card=n ∧ poly (f L) S := by
    refine ⟨S,size,?_⟩
    intro Q _ qc
    calc
      ∑U∈Q.powersetCard 3,f L U = ∑_U∈Q.powersetCard 3,(1:ZMod 2) :=
        sum_congr rfl (fun U hu=>last ⟨U,(mem_powersetCard.mp hu).2⟩)
      _ = 0 := by simp [qc,show (4:ZMod 2)=0 by decide]
  have previous (t:ℕ) (ht:t<L) (old:∃S,S.card=n ∧ poly (f (t+1)) S) :
      ∃S,S.card=n ∧ poly (f t) S := by
    obtain ⟨T,lo,hi,same,u,v,repU,repV,fixed,down⟩:=steps t ht
    by_cases shared : ∀S,S.card=n → poly (f (t+1)) S → T.val⊆S
    · have wall := protect n large X (f (t+1)) (f t) T mon hi lo
        (fun s ne=>(same s ne).symm) ⟨v,u,repV,repU,fun i h=>(fixed i h).symm,down⟩ old shared
      obtain ⟨K,dis,ks,faces,bad⟩:=wall
      refine ⟨K∪T.val,?_,?_⟩
      · rw [card_union_of_disjoint dis,ks,T.property];omega
      · exact wall_propagates _ _ T.property hi lo
          (fun U hU ne=>(same ⟨U,hU⟩ (fun eq=>ne (congrArg Subtype.val eq))).symm) faces bad
    · push Not at shared
      obtain ⟨W,wc,good,missing⟩:=shared
      refine ⟨W,wc,fun Q qs qc=>?_⟩
      rw [←good Q qs qc]
      apply sum_congr rfl
      intro U hu
      apply same ⟨U,(mem_powersetCard.mp hu).2⟩
      intro eq
      exact missing ((congrArg Subtype.val eq) ▸ (mem_powersetCard.mp hu).1.trans qs)
  have back (k:ℕ) (hk:k≤L) : ∃T,T.card=n ∧ poly (f (L-k)) T := by
    induction k with
    | zero => simpa using terminal
    | succ k ih =>
      have next:=ih (by omega)
      apply previous (L-(k+1)) (by omega)
      simpa only [show L-(k+1)+1=L-k by omega] using next
  obtain ⟨T,tc,fit⟩:=back L le_rfl
  rw [Nat.sub_self] at fit
  have bit (i j k : Fin N) (ij:i<j) (jk:j<k) :
      f 0 {i,j,k} = (if 0<D (p i) (p j) (p k) then 1 else 0) := by
    obtain ⟨card,e0,e1,e2⟩:=ordered_triple ij jk
    have val:=(start ⟨{i,j,k},card⟩).2
    change f 0 {i,j,k}=(if 0<det Y ⟨{i,j,k},card⟩ then 1 else 0) at val
    simpa only [det,e0,e1,e2,X,Y,D] using val
  apply WallImage.polygon_of_ordered_four p T tc (fun i _=>mem i) gp
  intro a ha b hb c hc d hd ab bc cd
  have ac:=ab.trans bc;have bd:=bc.trans cd;have ad:=ab.trans bd
  have setCard : ({a,b,c,d}:Finset (Fin N)).card=4 := by
    simp [ab.ne,ac.ne,ad.ne,bc.ne,bd.ne,cd.ne]
  have sub : ({a,b,c,d}:Finset (Fin N))⊆T :=
    insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr hd)))
  have sum:=fit _ sub setCard
  have n₁ : ({a,b,c}:Finset (Fin N))≠{a,b,d} := fun eq=>by
    have h:c∈({a,b,d}:Finset (Fin N)):=eq ▸ (by simp)
    simp [ac.ne',bc.ne',cd.ne] at h
  have n₂ : ({a,b,c}:Finset (Fin N))≠{a,c,d} := fun eq=>by
    have h:b∈({a,c,d}:Finset (Fin N)):=eq ▸ (by simp)
    simp [ab.ne',bc.ne,bd.ne] at h
  have n₃ : ({a,b,c}:Finset (Fin N))≠{b,c,d} := fun eq=>by
    have h:a∈({b,c,d}:Finset (Fin N)):=eq ▸ (by simp)
    simp [ab.ne,ac.ne,ad.ne] at h
  have n₄ : ({a,b,d}:Finset (Fin N))≠{a,c,d} := fun eq=>by
    have h:b∈({a,c,d}:Finset (Fin N)):=eq ▸ (by simp)
    simp [ab.ne',bc.ne,bd.ne] at h
  have n₅ : ({a,b,d}:Finset (Fin N))≠{b,c,d} := fun eq=>by
    have h:a∈({b,c,d}:Finset (Fin N)):=eq ▸ (by simp)
    simp [ab.ne,ac.ne,ad.ne] at h
  have n₆ : ({a,c,d}:Finset (Fin N))≠{b,c,d} := fun eq=>by
    have h:a∈({b,c,d}:Finset (Fin N)):=eq ▸ (by simp)
    simp [ab.ne,ac.ne,ad.ne] at h
  let F : Finset (Finset (Fin N)) := {{a,b,c},{a,b,d},{a,c,d},{b,c,d}}
  have members : F ⊆ ({a,b,c,d}:Finset (Fin N)).powersetCard 3 := by
    intro U hU
    simp only [F,mem_insert,mem_singleton] at hU
    rcases hU with rfl|rfl|rfl|rfl <;> apply mem_powersetCard.mpr
    all_goals constructor
    all_goals first | exact insert_subset (by simp) (insert_subset (by simp) (singleton_subset_iff.mpr (by simp)))
                    | simp [ab.ne,ac.ne,ad.ne,bc.ne,bd.ne,cd.ne]
  have full : F = ({a,b,c,d}:Finset (Fin N)).powersetCard 3 := by
    apply eq_of_subset_of_card_le members
    rw [card_powersetCard,setCard]
    change 4≤F.card
    simp [F,n₁,n₂,n₃,n₄,n₅,n₆]
  rw [←full] at sum
  change ∑X∈({{a,b,c},{a,b,d},{a,c,d},{b,c,d}} : Finset (Finset (Fin N))),f 0 X=0 at sum
  simp only [sum_insert (show ({a,b,c}:Finset (Fin N))∉{{a,b,d},{a,c,d},{b,c,d}} by simp [n₁,n₂,n₃]),
    sum_insert (show ({a,b,d}:Finset (Fin N))∉{{a,c,d},{b,c,d}} by simp [n₄,n₅]),
    sum_insert (show ({a,c,d}:Finset (Fin N))∉{{b,c,d}} by simp [n₆]),sum_singleton,
    bit a b c ab bc,bit a b d ab bd,bit a c d ac cd,bit b c d bc cd] at sum
  have eval := four_sides x y D (fun _ _ _=>rfl) (p a) (p b) (p c) (p d)
    (mon ab) (mon bc) (mon cd) (by simpa only [add_assoc] using sum)
  exact WallSigns.convex_of_signs x y D (fun _ _ _=>rfl) _ _ _ _ (p.injective.ne ab.ne) (p.injective.ne cd.ne)
    (nz _ _ _ ab bc) (nz _ _ _ ab bd) (nz _ _ _ ac cd) (nz _ _ _ bc cd) eval.1 eval.2


/-- The competing-core assertion alone implies the universal upper bound. -/
theorem upper_of_competing_core (core : H2) : OMA.R_Erdos107_erdos_107_R1.H1 :=
  main proved_path core

end OMA.R_Erdos107_erdos_107_R1_H1_R3
