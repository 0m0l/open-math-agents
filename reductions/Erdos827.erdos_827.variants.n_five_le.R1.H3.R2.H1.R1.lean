import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2
import Mathlib

-- Reduction Erdos827.erdos_827.variants.n_five_le.R1.H3.R2.H1.R1 of step Erdos827.erdos_827.variants.n_five_le.R1.H3.R2.H1
-- Credit: @frazaatif

/-! # Erdős 827, dense case: up to three dense pairs are absorbed by counting

The count is `OMA.DenseOnce.rainbow_five` (merged in `n_five_le.R1.H3.R2`, after Marcus Buffett's
proof of `n_five_le.R1.H2`), with a sharper vertex budget. There each vertex link was bounded by
`2|L{a}| ≤ 11 * 630 = 6930` because every radius class at a vertex has at most twelve triangles.
But the 630 triangles at a vertex cannot all lie in classes of size 0 or 12, since 630 ≡ 6 (mod 12).
A class of size f ≤ 12 contributes f(f-1) = 11f - f(12-f) and f(12-f) ≥ 6·dist(f, 12ℤ); the
distance to 12ℤ is subadditive, so the classes lose at least 6·6 = 36: `2|L{a}| ≤ 6894`.
A dense class (at most 36 triangles, by the fixed-chord bound) adds at most 36·24 = 864, and when
every dense class at a vertex is full the remaining classes still sum to 6 (mod 12).

With at most three dense (vertex, radius) pairs the final count gives
bad five-sets ≤ 23·11322 + 46620 + (37·6894 + 3·864)/2 = 435861 < 435897 = C(37,5).
This covers the two dense radii at one vertex in the target. What remains is four or more dense pairs:
either one vertex carries two of them (H1) or they sit at four distinct vertices (H2). -/

namespace OMA.DenseThrice
variable {α : Type*} [DecidableEq α]
open Finset
open scoped Classical

/-- Integer rounding: classes of size at most twelve summing to `N` lose `6 * dist(N, 12ℤ)`. -/
lemma round_sum {β : Type*} (V : Finset β) (g : β → ℕ) (hg : ∀ x ∈ V, g x ≤ 12) :
    (∑ x ∈ V, g x * (g x - 1)) + 6 * min ((∑ x ∈ V, g x) % 12) (12 - (∑ x ∈ V, g x) % 12)
      ≤ 11 * ∑ x ∈ V, g x := by
  induction V using Finset.induction_on with
  | empty => simp
  | @insert y V hy ih =>
    rw [sum_insert hy, sum_insert hy]
    have h1 := ih (fun x hx => hg x (mem_insert_of_mem hx))
    have h2 := hg y (mem_insert_self y V)
    set s := ∑ x ∈ V, g x
    set t := ∑ x ∈ V, g x * (g x - 1)
    have key : g y * (g y - 1) + 6 * min (g y % 12) (12 - g y % 12) ≤ 11 * g y := by
      interval_cases (g y) <;> simp
    have sub : min ((g y + s) % 12) (12 - (g y + s) % 12) ≤
        min (g y % 12) (12 - g y % 12) + min (s % 12) (12 - s % 12) := by
      rw [Nat.add_mod]
      have a1 : g y % 12 < 12 := Nat.mod_lt _ (by norm_num)
      have a2 : s % 12 < 12 := Nat.mod_lt _ (by norm_num)
      generalize g y % 12 = u at *
      generalize s % 12 = v at *
      interval_cases u <;> interval_cases v <;> simp
    nlinarith [sub, key, h1]

/-- Per-vertex collision budget with `m` dense colors. -/
lemma vertex_sum {β : Type*} (S : Finset β) (c : β → ℝ) (R : Finset ℝ) (hS : S.card = 630)
    (big : ∀ T ∈ S, (S.filter fun U => c U = c T).card ≤ 36)
    (small : ∀ T ∈ S, c T ∉ R → (S.filter fun U => c U = c T).card ≤ 12) :
    ∑ T ∈ S, ((S.filter fun U => c U = c T).card - 1) ≤ 6894 + 864 * R.card := by
  set f : ℝ → ℕ := fun r => (S.filter fun U => c U = r).card with hf
  have fib : ∑ T ∈ S, ((S.filter fun U => c U = c T).card - 1) =
      ∑ r ∈ S.image c, f r * (f r - 1) := by
    rw [← sum_fiberwise_of_maps_to (g := c) (t := S.image c) (fun T hT => mem_image_of_mem c hT)]
    apply sum_congr rfl
    intro r _
    rw [sum_congr rfl (fun T hT => by rw [(mem_filter.mp hT).2]), sum_const, smul_eq_mul]
  have total : ∑ r ∈ S.image c, f r = 630 := by
    rw [← hS, card_eq_sum_card_image c S]
  rw [fib]
  set U := (S.image c).filter (· ∈ R)
  set V := (S.image c).filter (· ∉ R)
  have split (g : ℝ → ℕ) : ∑ r ∈ S.image c, g r = ∑ r ∈ U, g r + ∑ r ∈ V, g r :=
    (sum_filter_add_sum_filter_not _ _ _).symm
  have fU : ∀ r ∈ U, f r ≤ 36 := by
    intro r hr
    obtain ⟨T, hT, rfl⟩ := mem_image.mp (mem_filter.mp hr).1
    exact big T hT
  have fV : ∀ r ∈ V, f r ≤ 12 := by
    intro r hr
    obtain ⟨hr, nr⟩ := mem_filter.mp hr
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hr
    exact small T hT nr
  have Ucard : U.card ≤ R.card := card_le_card_of_injOn id
    (fun r hr => (mem_filter.mp hr).2) (fun _ _ _ _ h => h)
  have hV := round_sum V f fV
  rw [split (fun r => f r * (f r - 1))]
  have tot := total
  rw [split f] at tot
  -- dense classes
  have each : ∀ r ∈ U, f r * (f r - 1) + 59 * (if f r = 36 then 0 else 1) ≤ 11 * f r + 864 := by
    intro r hr
    have := fU r hr
    interval_cases (f r) <;> simp
  have sU := sum_le_sum each
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, ← mul_sum] at sU
  by_cases all : ∀ r ∈ U, f r = 36
  · have u36 : ∑ r ∈ U, f r = 36 * U.card := by
      rw [sum_congr rfl all, sum_const, smul_eq_mul, mul_comm]
    have mod : (∑ r ∈ V, f r) % 12 = 6 := by omega
    rw [mod] at hV
    norm_num at hV
    have := Ucard
    omega
  · push Not at all
    obtain ⟨r, hr, ne⟩ := all
    have pos : 1 ≤ ∑ x ∈ U, (if f x = 36 then 0 else 1) :=
      le_trans (by simp [ne]) (single_le_sum (f := fun x => if f x = 36 then 0 else 1)
        (fun _ _ => Nat.zero_le _) hr)
    have := Ucard
    omega

open OMA.DenseOnce in
theorem rainbow_five3 (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (edges : ∀ B⊆X, B.card=2 → ∀ r, ((X\B).filter (fun z => c (insert z B)=r)).card≤2)
    (Δ : Finset (α × ℝ)) (hΔ : Δ.card ≤ 3)
    (vertices : ∀ a∈X,∀ r, (a, r) ∉ Δ →
      (((X.erase a).powersetCard 2).filter (fun B => c (insert a B)=r)).card≤12):
    ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  classical
  by_contra! no
  let bad (Y : Finset α) := ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))
  let D := (X.powersetCard 4).filter bad
  let E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D,d⊆Y
  let F := D∪E
  have fd : D ⊆ F := subset_union_left
  have fe : E ⊆ F := subset_union_right
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have eX : E ⊆ X.powersetCard 5 := filter_subset _ _
  have points {Y : Finset α} (hY : Y ∈ F) : Y⊆X := by
    rcases mem_union.mp hY with h|h
    · exact (mem_powersetCard.mp (dX h)).1
    · exact (mem_powersetCard.mp (eX h)).1
  have de : Disjoint D E := disjoint_left.mpr fun Y hd he => by
    have four := (mem_powersetCard.mp (dX hd)).2
    have five := (mem_powersetCard.mp (eX he)).2
    omega
  have pick (Y : Finset α) (hY : Y∈F) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        p≠q ∧ c p=c q ∧ p∪q=Y := by
    have hb : bad Y := by
      rcases mem_union.mp hY with h|h
      · exact (mem_filter.mp h).2
      · exact no Y (points hY) (mem_powersetCard.mp (eX h)).2
    change ¬ Set.InjOn _ _ at hb
    simp only [Set.InjOn,not_forall] at hb
    push Not at hb
    obtain ⟨p,hp,q,hq,col,ne⟩ := hb
    obtain ⟨py,sp⟩ := mem_powersetCard.mp hp
    obtain ⟨qy,sq⟩ := mem_powersetCard.mp hq
    have un : p∪q ⊆ Y := union_subset py qy
    have more : 3 < (p∪q).card := by
      by_contra! le
      have ep := eq_of_subset_of_card_le (subset_union_left (s₂ := q)) (show (p∪q).card ≤ p.card by omega)
      have eq := eq_of_subset_of_card_le (subset_union_right (s₁ := p)) (show (p∪q).card ≤ q.card by omega)
      exact ne (ep.trans eq.symm)
    refine ⟨p,q,mem_powersetCard.mpr ⟨py.trans (points hY),sp⟩,
      mem_powersetCard.mpr ⟨qy.trans (points hY),sq⟩,ne,col,?_⟩
    apply eq_of_subset_of_card_le un
    rcases mem_union.mp hY with hd|he
    · rw [(mem_powersetCard.mp (dX hd)).2]; omega
    · have sz := (mem_powersetCard.mp (eX he)).2
      by_contra! lt
      have su : (p∪q).card=4 := by omega
      apply (mem_filter.mp he).2
      refine ⟨p∪q,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans (points hY),su⟩,?_⟩,un⟩
      intro injective
      exact ne (injective (mem_powersetCard.mpr ⟨subset_union_left,sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right,sq⟩) col)
  choose! p q pair using pick
  let I (Y : Finset α) := p Y ∩ q Y
  have iX (Y) (hy : Y∈F) : I Y ⊆ X :=
    inter_subset_left.trans (mem_powersetCard.mp (pair Y hy).1).1
  have ic (Y) (hy : Y∈F) : Y.card+(I Y).card=6 := by
    obtain ⟨hp,hq,_,_,un⟩ := pair Y hy
    simpa only [I,un,(mem_powersetCard.mp hp).2,(mem_powersetCard.mp hq).2] using card_union_add_card_inter (p Y) (q Y)
  let S (B : Finset α) := (X.powersetCard 3).filter (B⊆·)
  let L (B : Finset α) := F.filter fun Y => B⊆I Y
  have bound (B : Finset α) (k : ℕ) (lim : ∀ r, ((S B).filter fun T => c T=r).card ≤ k+1) :
      2*(L B).card ≤ (S B).card*k := by
    apply link_budget (S B) c (L B) p q k _ lim
    intro Y hy
    obtain ⟨yf,bi⟩ := mem_filter.mp hy
    obtain ⟨hp,hq,ne,col,un⟩ := pair Y yf
    exact ⟨mem_filter.mpr ⟨hp,bi.trans inter_subset_left⟩,mem_filter.mpr ⟨hq,bi.trans inter_subset_right⟩,ne,col,un⟩
  have degree (a : α) (ha : a∈X) :
      2*((L {a}).card) ≤ 6894 + 864 * (Δ.filter (fun x => x.1 = a)).card := by
    have k : (S {a}).card=630 := by
      dsimp only [S]; rw [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr ha) (by simp),hX,card_singleton]; decide
    have b := OMA.DenseOnce.link_budget_w (S {a}) c (L {a}) p q
      (fun T => ((S {a}).filter fun U => c U = c T).card - 1)
      (by
        intro Y hy
        obtain ⟨yf,bi⟩ := mem_filter.mp hy
        obtain ⟨hp,hq,ne,col,un⟩ := pair Y yf
        exact ⟨mem_filter.mpr ⟨hp,bi.trans inter_subset_left⟩,
          mem_filter.mpr ⟨hq,bi.trans inter_subset_right⟩,ne,col,un⟩)
      (by
        intro T hT
        have : 0 < ((S {a}).filter fun U => c U = c T).card :=
          card_pos.mpr ⟨T, mem_filter.mpr ⟨hT, rfl⟩⟩
        omega)
    have v := vertex_sum (S {a}) c ((Δ.filter (fun x => x.1 = a)).image Prod.snd) k
      (fun T _ => OMA.DenseOnce.vertex_fiber X c a (c T) 36
        (OMA.DenseOnce.fan_le X c hX edges ha (c T)))
      (fun T _ hn => OMA.DenseOnce.vertex_fiber X c a (c T) 12 (vertices a ha (c T) (by
        intro hm
        exact hn (mem_image.mpr ⟨(a, c T), mem_filter.mpr ⟨hm, rfl⟩, rfl⟩))))
    have ci := card_image_le (s := Δ.filter (fun x => x.1 = a)) (f := Prod.snd)
    nlinarith
  have countV : (∑ a ∈ X, (L {a}).card)=2*D.card+E.card := by
    change (∑ a ∈ X, (F.filter (fun Y => {a}⊆I Y)).card)=_
    rw [exchange X F (fun a Y => {a}⊆I Y)]
    have each (Y) (hy : Y∈F) : (X.filter fun a => {a}⊆I Y).card = (I Y).card := by
      congr 1; ext a
      simp only [mem_filter,singleton_subset_iff]
      exact ⟨And.right,fun ha => ⟨iX Y hy ha,ha⟩⟩
    rw [sum_congr rfl each]
    change (∑ Y ∈ D∪E, (I Y).card)=_
    rw [sum_union de]
    have dcount (Y) (hy : Y∈D) : (I Y).card=2 := by
      have := ic Y (fd hy); have := (mem_powersetCard.mp (dX hy)).2; omega
    have ecount (Y) (hy : Y∈E) : (I Y).card=1 := by
      have := ic Y (fe hy); have := (mem_powersetCard.mp (eX hy)).2; omega
    rw [sum_congr rfl dcount,sum_congr rfl ecount]
    simp [mul_comm]
  have dsum : (∑ a ∈ X, (Δ.filter (fun x => x.1 = a)).card) ≤ Δ.card := by
    rw [OMA.DenseOnce.exchange X Δ (fun a x => x.1 = a)]
    calc (∑ x ∈ Δ, (X.filter fun a => x.1 = a).card) ≤ ∑ x ∈ Δ, 1 :=
          sum_le_sum fun x _ => card_le_one.mpr (fun u hu v hv => by
            rw [← (mem_filter.mp hu).2, ← (mem_filter.mp hv).2])
      _ = Δ.card := by simp
  have many : 2*(2*D.card+E.card) ≤ 37*6894 + 864*Δ.card := by
    rw [← countV, mul_sum]
    calc ∑ a ∈ X, 2*(L {a}).card ≤ ∑ a ∈ X, (6894 + 864*(Δ.filter (fun x => x.1 = a)).card) :=
          sum_le_sum degree
      _ = 37*6894 + 864 * ∑ a ∈ X, (Δ.filter (fun x => x.1 = a)).card := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, hX, mul_sum]
      _ ≤ _ := by omega
  have per (B) (hB : B ∈ X.powersetCard 2) : (L B).card ≤ 17 := by
    obtain ⟨bx,sb⟩ := mem_powersetCard.mp hB
    have b := bound B 1 (fun r => edge_fiber X B c r sb (edges B bx sb r))
    have s : (S B).card=35 := by
      dsimp only [S]; rw [card_filter_powersetCard_subset _ _ _ bx (by omega),sb,hX]; decide
    omega
  have dBound : D.card ≤ 11322 := by
    have sub (Y) (h : Y∈D) : I Y ∈ X.powersetCard 2 := by
      refine mem_powersetCard.mpr ⟨iX Y (fd h),?_⟩
      have := ic Y (fd h); have := (mem_powersetCard.mp (dX h)).2; omega
    have inequality : D.card ≤ ∑ B ∈ X.powersetCard 2, (L B).card := by
      calc D.card = ∑ Y ∈ D, (1:ℕ) := by simp
           _ ≤ ∑ Y ∈ D, ((X.powersetCard 2).filter (·⊆I Y)).card := sum_le_sum (fun Y h =>
                  card_pos.mpr ⟨I Y,mem_filter.mpr ⟨sub Y h,Subset.rfl⟩⟩)
           _ ≤ _ := by
             rw [exchange D (X.powersetCard 2) (fun Y B => B ⊆ I Y)]
             exact sum_le_sum fun B _ => card_le_card (filter_subset_filter _ fd)
    have b := sum_le_sum per
    rw [sum_const,smul_eq_mul,card_powersetCard,hX] at b
    rw [show Nat.choose 37 2 = 666 by decide] at b
    omega
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D,d⊆Y)
  change _ + E.card = _ at parts
  rw [card_powersetCard,hX] at parts
  rw [show Nat.choose 37 5 = 435897 by decide] at parts
  omega

end OMA.DenseThrice


namespace OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1
open Finset EuclideanGeometry Erdos827
open scoped Classical

/-- Four dense (vertex, radius) pairs, two of them at the same vertex. -/
def H1 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ Δ : Finset (ℝ² × ℝ), Δ.card = 4 →
    (∀ x ∈ Δ, x.1 ∈ X ∧ 13 ≤ (((X.erase x.1).powersetCard 2).filter
      (fun B => OnCircleOfRadius (insert x.1 B) x.2)).card) →
    (∃ x ∈ Δ, ∃ y ∈ Δ, x ≠ y ∧ x.1 = y.1) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

/-- Four dense (vertex, radius) pairs at four distinct vertices. -/
def H2 : Prop := ∀ (X : Finset ℝ²), X.card = 37 → InGeneralPosition (X : Set ℝ²) →
  ∀ Δ : Finset (ℝ² × ℝ), Δ.card = 4 →
    (∀ x ∈ Δ, x.1 ∈ X ∧ 13 ≤ (((X.erase x.1).powersetCard 2).filter
      (fun B => OnCircleOfRadius (insert x.1 B) x.2)).card) →
    (∀ x ∈ Δ, ∀ y ∈ Δ, x.1 = y.1 → x = y) →
  ∃ Y ⊆ X, Y.card = 5 ∧ HasDistinctCircumradii Y

theorem main : H1 → H2 → OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2.H1 := by
  intro shared spread X size gp a ha r s _ _ _
  classical
  obtain ⟨c,track,cap⟩ := Erdos827Fan.radius_coloring X gp
  have colors (v : ℝ²) (hv : v ∈ X) (t : ℝ) :
      (((X.erase v).powersetCard 2).filter (fun B => OnCircleOfRadius (insert v B) t)).card =
      (((X.erase v).powersetCard 2).filter (fun B => c (insert v B) = t)).card := by
    congr 1
    apply filter_congr
    intro B h
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp h
    have an : v ∉ B := fun h => notMem_erase v X (sub h)
    exact (track _ (insert_subset hv (sub.trans (erase_subset ..))) (by simp [an,sz]) t).symm
  let dense (x : ℝ² × ℝ) : Prop := 13 ≤ (((X.erase x.1).powersetCard 2).filter
    (fun B => OnCircleOfRadius (insert x.1 B) x.2)).card
  let Δ := (X ×ˢ ((X.powersetCard 3).image c)).filter dense
  by_cases few : Δ.card ≤ 3
  · have sparse : ∀ v ∈ X, ∀ t, (v, t) ∉ Δ →
        (((X.erase v).powersetCard 2).filter (fun B => c (insert v B) = t)).card ≤ 12 := by
      intro v hv t hn
      by_contra! big
      apply hn
      have hd : dense (v, t) := by
        change 13 ≤ _
        rw [colors v hv t]; omega
      obtain ⟨B, hB⟩ := card_pos.mp (show 0 < (((X.erase v).powersetCard 2).filter
        (fun B => c (insert v B) = t)).card by omega)
      obtain ⟨hB, col⟩ := mem_filter.mp hB
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp hB
      have an : v ∉ B := fun h => notMem_erase v X (sub h)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨hv, mem_image.mpr ⟨insert v B, ?_, col⟩⟩, hd⟩
      exact mem_powersetCard.mpr ⟨insert_subset hv (sub.trans (erase_subset ..)), by simp [an, sz]⟩
    obtain ⟨Y,yx,sy,injective⟩ := OMA.DenseThrice.rainbow_five3 X c size cap Δ few sparse
    refine ⟨Y,yx,sy,?_⟩
    intro T ty U uy st su ne t hr hs
    apply ne
    exact injective (mem_powersetCard.mpr ⟨ty,st⟩) (mem_powersetCard.mpr ⟨uy,su⟩)
      (((track T (Subset.trans ty yx) st t).mpr hr).trans
        ((track U (Subset.trans uy yx) su t).mpr hs).symm)
  · push Not at few
    obtain ⟨Δ', sub, four⟩ := exists_subset_card_eq (show 4 ≤ Δ.card by omega)
    have mem : ∀ x ∈ Δ', x.1 ∈ X ∧ dense x := fun x hx =>
      ⟨(mem_product.mp (mem_filter.mp (sub hx)).1).1, (mem_filter.mp (sub hx)).2⟩
    by_cases same : ∃ x ∈ Δ', ∃ y ∈ Δ', x ≠ y ∧ x.1 = y.1
    · exact shared X size gp Δ' four mem same
    · push Not at same
      exact spread X size gp Δ' four mem (fun x hx y hy e => by
        by_contra ne
        exact same x hx y hy ne e)

end OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R2_H1_R1
