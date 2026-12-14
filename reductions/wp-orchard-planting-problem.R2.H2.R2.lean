import OMAReductions.R_wp_orchard_planting_problem_R2

/-!
# Paired projections for the non-collinear orchard upper bound

Credit: Ashir Gruder (@CongressionalInsights) and OpenAI Codex.
The incidence count adapts @bigdegenenergy's parent reduction.
The minimum-altitude argument adapts our OrchardDist and OrchardOrdinary lemmas.

An uncovered neighbour of a point is another input point whose connecting
line does not contain exactly three input points. Every counterexample has
two distinguished points in one of the following configurations.

* Odd size. Both points have no uncovered neighbour. The third point on
  their line has an uncovered neighbour.
* Even size. Each point has the other as its only uncovered neighbour.
* Even size at least twenty. Both points have the same unique uncovered
  neighbour, and no two points are each other's only uncovered neighbour.

The hypotheses count only triples avoiding both distinguished points.
Sending the line joining them to infinity explains the utility of the split.
Each finite point has a partner in each of two directions, with one shared
exception in the third case. The choice of points and the accounting below
are in the original Euclidean plane.
-/

namespace OMA.R_wp_orchard_planting_problem_R2_H2_R2

open OMA.S_wp_orchard_planting_problem
open Finset
open scoped Classical

-- Based on @bigdegenenergy's reduction, https://github.com/lefttosolve2/open-math-agents/pull/252996
private lemma threePointLines_eq_card (P : Finset Plane) :
    threePointLines P =
      ((P.powersetCard 3).filter fun (T : Finset Plane) =>
        Collinear ℝ (T : Set Plane) ∧
          ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T).card := by
  have heq :
      {T : Finset Plane | T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
        ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T} =
      (((P.powersetCard 3).filter fun (T : Finset Plane) =>
        Collinear ℝ (T : Set Plane) ∧
          ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T) : Set (Finset Plane)) := by
    ext T
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
      Set.mem_ofPred_eq, and_assoc]
  rw [threePointLines, heq, Set.ncard_coe_finset]

private lemma collinear_union_of_two_common {T U : Set Plane}
    (hT : Collinear ℝ T) (hU : Collinear ℝ U)
    {a b : Plane} (haT : a ∈ T) (hbT : b ∈ T) (haU : a ∈ U) (hbU : b ∈ U)
    (hab : a ≠ b) : Collinear ℝ (T ∪ U) := by
  have hspan : Collinear ℝ (↑(affineSpan ℝ ({a, b} : Set Plane)) : Set Plane) := by
    rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
      direction_affineSpan]
    exact collinear_pair ℝ a b
  refine hspan.subset fun x hx => ?_
  rcases hx with hxT | hxU
  · exact hT.mem_affineSpan_of_mem_of_ne haT hbT hxT hab
  · exact hU.mem_affineSpan_of_mem_of_ne haU hbU hxU hab

private lemma card_inter_le_one_of_ne {P T₁ T₂ : Finset Plane}
    (hc₁ : T₁.card = 3) (hcol₁ : Collinear ℝ (T₁ : Set Plane))
    (hmax₁ : ∀ p ∈ P, Collinear ℝ (insert p (T₁ : Set Plane)) → p ∈ T₁)
    (hT₂P : T₂ ⊆ P) (hc₂ : T₂.card = 3) (hcol₂ : Collinear ℝ (T₂ : Set Plane))
    (hne : T₁ ≠ T₂) : (T₁ ∩ T₂).card ≤ 1 := by
  by_contra hlt
  have hone : 1 < (T₁ ∩ T₂).card := Nat.lt_of_not_ge hlt
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hone
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.mp hb
  have hcolU : Collinear ℝ ((T₁ : Set Plane) ∪ (T₂ : Set Plane)) :=
    collinear_union_of_two_common hcol₁ hcol₂ ha₁ hb₁ ha₂ hb₂ hab
  have hsub : T₂ ⊆ T₁ := by
    intro x hx
    refine hmax₁ x (hT₂P hx) (hcolU.subset fun y hy => ?_)
    rcases Set.mem_insert_iff.mp hy with rfl | hy₁
    · exact Or.inr hx
    · exact Or.inl hy₁
  have heq : T₂ = T₁ := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact hne heq.symm


-- The disjoint-star count below refines the Johnson bound in the parent file.
private lemma ledger (P : Finset Plane) :
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  (∀ p ∈ P, (miss p).card + 2 * (triples.filter fun T => p ∈ T).card + 1 = P.card) ∧
    (∑ p ∈ P, (miss p).card) + 6 * triples.card + P.card = P.card * P.card := by
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  have htrip {T : Finset Plane} (hT : T ∈ triples) :
      T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
        ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T := by
    simpa only [triples, Finset.mem_filter, Finset.mem_powersetCard, and_assoc] using hT
  have hdeg (p : Plane) (hp : p ∈ P) :
      (miss p).card + 2 * (triples.filter fun T => p ∈ T).card + 1 = P.card := by
    let star := triples.filter fun T => p ∈ T
    have hdisj : (star : Set (Finset Plane)).PairwiseDisjoint (fun T => T.erase p) := by
      intro T₁ hT₁ T₂ hT₂ hne
      obtain ⟨hT₁', hp₁⟩ := Finset.mem_filter.mp hT₁
      obtain ⟨hT₂', hp₂⟩ := Finset.mem_filter.mp hT₂
      obtain ⟨_, hc₁, hcol₁, hmax₁⟩ := htrip hT₁'
      obtain ⟨hT₂P, hc₂, hcol₂, _⟩ := htrip hT₂'
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
      obtain ⟨hqne, hqT₁⟩ := Finset.mem_erase.mp hq₁
      obtain ⟨_, hqT₂⟩ := Finset.mem_erase.mp hq₂
      have hinter := card_inter_le_one_of_ne hc₁ hcol₁ hmax₁ hT₂P hc₂ hcol₂ hne
      have hpair : ({p, q} : Finset Plane) ⊆ T₁ ∩ T₂ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨hp₁, hp₂⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_inter.mpr ⟨hqT₁, hqT₂⟩
      have hcard2 : ({p, q} : Finset Plane).card = 2 := Finset.card_pair hqne.symm
      have hle := Finset.card_le_card hpair
      omega
    have hsub : star.biUnion (fun T => T.erase p) ⊆ P.erase p := by
      intro q hq
      obtain ⟨T, hT, hqT⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hT', _⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTP, _, _, _⟩ := htrip hT'
      obtain ⟨hqne, hqmem⟩ := Finset.mem_erase.mp hqT
      exact Finset.mem_erase.mpr ⟨hqne, hTP hqmem⟩
    have hcardU : (star.biUnion (fun T => T.erase p)).card = 2 * star.card := by
      rw [Finset.card_biUnion hdisj]
      calc
        ∑ T ∈ star, (T.erase p).card = ∑ _ ∈ star, 2 := by
          refine Finset.sum_congr rfl fun T hT => ?_
          obtain ⟨hT', hpT⟩ := Finset.mem_filter.mp hT
          obtain ⟨_, hc, _, _⟩ := htrip hT'
          rw [Finset.card_erase_of_mem hpT, hc]
        _ = 2 * star.card := by simp [Nat.mul_comm]
    have diff : miss p = P.erase p \ star.biUnion (fun T => T.erase p) := by
      ext q
      by_cases e : q = p
      · simp [miss,e]
      · simp [miss,star,e,and_assoc]
    change (miss p).card + 2 * star.card + 1 = P.card
    rw [diff, card_sdiff_of_subset hsub]
    have hle := card_le_card hsub
    rw [card_erase_of_mem hp] at hle ⊢
    have hpos := card_pos.mpr (show P.Nonempty from ⟨p,hp⟩)
    omega
  have hsum :
      3 * triples.card = ∑ p ∈ P, (triples.filter fun T => p ∈ T).card := by
    calc
      3 * triples.card
        = ∑ _ ∈ triples, 3 := by simp [Nat.mul_comm]
      _ = ∑ T ∈ triples, (P.filter fun p => p ∈ T).card := by
            refine Finset.sum_congr rfl fun T hT => ?_
            obtain ⟨hTP, hc, _, _⟩ := htrip hT
            have hfeq : (P.filter fun p => p ∈ T) = T := by
              ext p
              simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hp => hTP hp
            rw [hfeq, hc]
      _ = ∑ T ∈ triples, ∑ p ∈ P, (if p ∈ T then 1 else 0) := by
            simp only [Finset.card_filter]
      _ = ∑ p ∈ P, ∑ T ∈ triples, (if p ∈ T then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ P, (triples.filter fun T => p ∈ T).card := by
            simp only [Finset.card_filter]
  refine ⟨hdeg, ?_⟩
  change (∑ p ∈ P, (miss p).card) + 6 * triples.card + P.card = P.card * P.card
  have total := sum_congr (s₁ := P) rfl hdeg
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← hsum] at total
  simp only [sum_const, smul_eq_mul, mul_one] at total
  omega

private lemma defect_budget {n b d : ℕ} (size : 8 ≤ n)
    (high : n * (n - 3) / 6 + 1 < b) (count : d + 6*b + n = n*n) :
    d + 7 ≤ 2*n ∧ (n = 18 → d ≤ 24) := by
  have e : n * (n-3) + 3*n = n*n := by
    rw [Nat.mul_comm 3 n, ← Nat.left_distrib]
    rw [Nat.sub_add_cancel (by omega)]
  constructor
  · omega
  · rintro rfl
    omega

private lemma many_full (P : Finset Plane) (M : Plane → Finset Plane)
    (evenDeg : ∀ p ∈ P, (M p).card % 2 = 0)
    (budget : (∑ p ∈ P, (M p).card) + 7 ≤ 2 * P.card) :
    4 ≤ (P.filter fun p => M p = ∅).card := by
  let F := P.filter fun p => M p = ∅
  let G := P.filter fun p => M p ≠ ∅
  have sizes : F.card + G.card = P.card :=
    card_filter_add_card_filter_not (fun p => M p = ∅)
  have hs : G.card * 2 ≤ ∑ p ∈ P, (M p).card := by
    calc
      G.card * 2 = ∑ _ ∈ G, (2 : ℕ) := by simp
      _ ≤ ∑ p ∈ G, (M p).card := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h,g⟩ := mem_filter.mp hp
        have e := evenDeg p h
        have f : (M p).card ≠ 0 := fun z => g (card_eq_zero.mp z)
        omega
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  change 4 ≤ F.card
  omega

set_option maxHeartbeats 800000 in
/-- Without an isolated edge, every degree-one vertex maps to a higher
degree vertex. Count the fibres, then use the same map to get a collision. -/
private lemma even_alternative (P : Finset Plane) (M : Plane → Finset Plane)
    (parity : P.card % 2 = 0) (exc : P.card ≠ 16)
    (oddDeg : ∀ p ∈ P, (M p).card % 2 = 1)
    (sym : ∀ p ∈ P, ∀ q ∈ M p, q ∈ P ∧ q ≠ p ∧ p ∈ M q)
    (budget : (∑ p ∈ P, (M p).card) + 7 ≤ 2 * P.card)
    (special : P.card = 18 → (∑ p ∈ P, (M p).card) ≤ 24) :
    (∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ M a = {b} ∧ M b = {a}) ∨
    (20 ≤ P.card ∧ (∀ p ∈ P, ∀ q, M p = {q} → 3 ≤ (M q).card) ∧
      ∃ a ∈ P, ∃ b ∈ P, ∃ t ∈ P, a ≠ b ∧ a ≠ t ∧ b ≠ t ∧ M a = {t} ∧ M b = {t}) := by
  by_cases iso : ∃ a ∈ P, ∃ b ∈ P, a ≠ b ∧ M a = {b} ∧ M b = {a}
  · exact Or.inl iso
  right
  have heavy (a : Plane) (ha : a ∈ P) (b : Plane) (e : M a = {b}) :
      b ∈ P ∧ b ≠ a ∧ a ∈ M b ∧ 3 ≤ (M b).card := by
    obtain ⟨hb,ne,mem⟩ := sym a ha b (by rw [e]; simp)
    refine ⟨hb,ne,mem,?_⟩
    have par := oddDeg b hb
    by_contra h
    obtain ⟨c,hc⟩ := card_eq_one.mp (show (M b).card = 1 by omega)
    have eq := mem_singleton.mp (hc ▸ mem : a ∈ ({c} : Finset Plane))
    exact iso ⟨a,ha,b,hb,ne.symm,e,by rw [eq,hc]⟩
  let L := P.filter fun p => (M p).card = 1
  let H := P.filter fun p => (M p).card ≠ 1
  have sizes : L.card + H.card = P.card :=
    card_filter_add_card_filter_not (fun p => (M p).card = 1)
  have split : (∑ p ∈ L, (M p).card) + (∑ p ∈ H, (M p).card) =
      ∑ p ∈ P, (M p).card :=
    sum_filter_add_sum_filter_not P (fun p => (M p).card = 1) (fun p => (M p).card)
  have sl : (∑ p ∈ L, (M p).card) = L.card := by
    calc
      _ = ∑ _ ∈ L, (1 : ℕ) := sum_congr rfl fun _ hp => (mem_filter.mp hp).2
      _ = _ := by simp
  have sh : H.card * 3 ≤ ∑ p ∈ H, (M p).card := by
    calc
      H.card * 3 = ∑ _ ∈ H, (3 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨h,g⟩ := mem_filter.mp hp
        have e := oddDeg p h
        omega
  have uniques (a : Plane) (ha : a ∈ L) : ∃ b, M a = {b} :=
    card_eq_one.mp (mem_filter.mp ha).2
  choose! f hf using uniques
  have hf' (a : Plane) (ha : a ∈ L) :=
    heavy a (mem_filter.mp ha).1 (f a) (hf a ha)
  have maps : Set.MapsTo f (↑L : Set Plane) (↑H : Set Plane) := by
    intro a ha
    obtain ⟨h,_,_,g⟩ := hf' a ha
    exact mem_filter.mpr ⟨h,by omega⟩
  have sh' : L.card ≤ ∑ p ∈ H, (M p).card := by
    calc
      _ = ∑ p ∈ H, (L.filter fun a => f a = p).card := card_eq_sum_card_fiberwise maps
      _ ≤ _ := by
        refine sum_le_sum fun p _ => card_le_card fun a ha => ?_
        obtain ⟨h,rfl⟩ := mem_filter.mp ha
        exact (hf' a h).2.2.1
  have big : 20 ≤ P.card := by omega
  have more : H.card < L.card := by omega
  obtain ⟨a,ha,b,hb,ne,e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to more maps
  obtain ⟨ht,na,_⟩ := hf' a ha
  have nb := (hf' b hb).2.1
  refine ⟨big,fun p hp q h => (heavy p hp q h).2.2.2, a,(mem_filter.mp ha).1,
    b,(mem_filter.mp hb).1, f a,ht,ne,na.symm,?_,hf a ha,?_⟩
  · exact e.symm ▸ nb.symm
  · rw [e, hf b hb]

private lemma shorter (t u v w d : ℝ) (r : 0 < u) (s : 0 < v) (z : 0 < w)
    (i : u ≤ d) (j : v ≤ d) (i' : u ≤ t^2*d) (j' : v ≤ (1-t)^2*d)
    (k : w ≤ t^2*d) (k' : w ≤ (1-t)^2*d)
    (e : w = (1-t)*u + t*v - t*(1-t)*d) : False := by
  by_cases left : t < 0
  · have h := mul_nonneg_of_nonpos_of_nonpos left.le (sub_nonpos.mpr j)
    linarith only [e,k,h,mul_pos (show 0 < 1-t by linarith) r]
  by_cases right : 1 < t
  · have h := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr right.le) (sub_nonpos.mpr i)
    linarith only [e,k',h,mul_pos (show 0 < t by linarith) s]
  have h := mul_le_mul_of_nonneg_left i' (sub_nonneg.mpr (le_of_not_gt right))
  have g := mul_le_mul_of_nonneg_left j' (le_of_not_gt left)
  linarith only [e,h,g,z]


private lemma flat_parameter (p q r : Plane) (ne : p ≠ q)
    (h : (q 0-p 0)*(r 1-p 1) - (q 1-p 1)*(r 0-p 0) = 0) : r ∈ line[ℝ,p,q] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  by_cases he : q 0 = p 0
  · have hd : q 1 - p 1 ≠ 0 := by
      intro e
      apply ne
      apply PiLp.ext
      intro i
      fin_cases i
      · exact he.symm
      · exact (sub_eq_zero.mp e).symm
    refine ⟨(r 1-p 1)/(q 1-p 1), ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp only [AffineMap.lineMap_apply_module', PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
    · field_simp
      linear_combination h
    · field_simp
      ring
  · have hd := sub_ne_zero.mpr he
    refine ⟨(r 0-p 0)/(q 0-p 0), ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i <;> simp only [AffineMap.lineMap_apply_module', PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one]
    · field_simp
      ring
    · field_simp
      linear_combination -h

set_option maxHeartbeats 1200000 in
/-- An ordinary line within the set of full points. -/
private lemma ordinary (S : Finset Plane) (hS : 1 < S.card)
    (hn : ¬ Collinear ℝ (S : Set Plane)) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∀ c ∈ S, a ≠ c → b ≠ c → ¬ Collinear ℝ {a,b,c} := by
  let br := fun (p q r : Plane) => (q 0-p 0)*(r 1-p 1) - (q 1-p 1)*(r 0-p 0)
  let ds := fun (a b : Plane) => (b 0-a 0)^2+(b 1-a 1)^2
  let alt := fun a b x => (br a b x)^2/ds a b
  have dpos {a b : Plane} (h : a ≠ b) : 0 < ds a b := by
    by_cases e : b 0 = a 0
    · have j : b 1 ≠ a 1 := by
        intro r
        apply h
        apply PiLp.ext
        intro i
        fin_cases i
        · exact e.symm
        · exact r.symm
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr j))
    exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr e)) (sq_nonneg _)
  have n1 {a b x : Plane} (p : br a b x ≠ 0) : a ≠ b ∧ a ≠ x ∧ b ≠ x := by
    refine ⟨?_,?_,?_⟩ <;> rintro rfl <;> apply p <;> unfold br <;> ring
  let T := (S ×ˢ S ×ˢ S).filter (fun u => br u.1 u.2.1 u.2.2 ≠ 0)
  have m (i j k : Plane) : (i,j,k) ∈ T ↔ (i ∈ S ∧ j ∈ S ∧ k ∈ S) ∧ br i j k ≠ 0 := by
    simp [T]
  have full : T.Nonempty := by
    obtain ⟨u,v,hu,hv,ne⟩ := one_lt_card_iff.mp hS
    by_contra h
    have hspan : Collinear ℝ (↑(affineSpan ℝ ({u,v} : Set Plane)) : Set Plane) := by
      rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
        direction_affineSpan]
      exact collinear_pair ℝ u v
    apply hn
    refine hspan.subset fun w hw => flat_parameter u v w ne ?_
    by_contra ht
    exact h ⟨(u,v,w),(m ..).mpr ⟨⟨hu,hv,hw⟩,ht⟩⟩
  obtain ⟨⟨a,b,x⟩,hx',p⟩ := exists_min_image T (fun t => alt t.1 t.2.1 t.2.2) full
  obtain ⟨⟨ha,hb,hx⟩,pos⟩ := (m ..).mp hx'
  have around {i j : Plane} (hi : i ∈ S) (hj : j ∈ S)
      (e : br i j x ≠ 0) (hit : alt i j x = alt a b x) :
      ds i x ≤ ds i j ∧ ds j x ≤ ds i j := by
    have f : br i x j = - br i j x := by unfold br; ring
    have g : br j x i = br i j x := by unfold br; ring
    have u : alt a b x ≤ alt i x j :=
      p (i,x,j) ((m ..).mpr ⟨⟨hi,hx,hj⟩, f.symm ▸ neg_ne_zero.mpr e⟩)
    have v : alt a b x ≤ alt j x i :=
      p (j,x,i) ((m ..).mpr ⟨⟨hj,hx,hi⟩, g.symm ▸ e⟩)
    rw [← hit] at u v
    unfold alt at u v
    rw [f, neg_sq] at u
    rw [g] at v
    have z := sq_pos_of_ne_zero e
    obtain ⟨ij,ix,jx⟩ := n1 e
    exact ⟨le_of_mul_le_mul_left ((div_le_div_iff₀ (dpos ij) (dpos ix)).mp u) z,
      le_of_mul_le_mul_left ((div_le_div_iff₀ (dpos ij) (dpos jx)).mp v) z⟩
  obtain ⟨ab,ax,bx⟩ := n1 pos
  refine ⟨a,ha,b,hb,ab,?_⟩
  intro c hc ac bc col
  have hm : c ∈ line[ℝ,a,b] := col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ab
  obtain ⟨t,rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  have t₀ : t ≠ 0 := by rintro rfl; simp at ac
  have t₁ : t ≠ 1 := by rintro rfl; simp at bc
  let c := AffineMap.lineMap a b t
  have param : br a c x = t*br a b x ∧ br b c x = (t-1)*br a b x ∧
      ds a c = t^2*ds a b ∧ ds b c = (1-t)^2*ds a b ∧
      ds c x = (1-t)*ds a x + t*ds b x - t*(1-t)*ds a b := by
    simp only [br,ds,c,AffineMap.lineMap_apply_module, PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    exact ⟨by ring,by ring,by ring,by ring,by ring⟩
  obtain ⟨f,g,i,j,k⟩ := param
  have v : br a c x ≠ 0 := f.symm ▸ mul_ne_zero t₀ pos
  have w : br b c x ≠ 0 := g.symm ▸ mul_ne_zero (sub_ne_zero.mpr t₁) pos
  have e : alt a c x = alt a b x := by
    unfold alt
    rw [f,i,mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ t₀)
  have r : alt b c x = alt a b x := by
    unfold alt
    rw [g,j,mul_pow,show (1-t)^2=(t-1)^2 by ring]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr t₁))
  obtain ⟨h₁,h₂⟩ := around ha hb pos rfl
  obtain ⟨u,o⟩ := around ha hc v e
  obtain ⟨z,q⟩ := around hb hc w r
  rw [i] at u o
  rw [j] at z q
  exact shorter t _ _ _ _ (dpos ax) (dpos bx) (dpos (n1 v).2.2) h₁ h₂ u z o q k

private lemma nonflat_full (P : Finset Plane) :
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  let S := P.filter fun p => miss p = ∅
  4 ≤ S.card → ¬ Collinear ℝ (S : Set Plane) := by
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  let S := P.filter fun p => miss p = ∅
  change 4 ≤ S.card → ¬ Collinear ℝ (S : Set Plane)
  intro hS flat
  obtain ⟨a,b,ha,hb,ne⟩ := one_lt_card_iff.mp (show 1 < S.card by omega)
  have ma : miss a = ∅ := (mem_filter.mp ha).2
  have bp : b ∈ P := (mem_filter.mp hb).1
  have cover : ∃ T ∈ triples, a ∈ T ∧ b ∈ T := by
    by_contra h
    have bad : b ∈ miss a := mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,bp⟩,h⟩
    rw [ma] at bad
    exact notMem_empty _ bad
  obtain ⟨T,hT,haT,hbT⟩ := cover
  obtain ⟨t,cl,maximal⟩ := mem_filter.mp hT
  have three := (mem_powersetCard.mp t).2
  have both : Collinear ℝ ((S : Set Plane) ∪ (T : Set Plane)) :=
    collinear_union_of_two_common flat cl ha hb haT hbT ne
  have sub : S ⊆ T := by
    intro x hx
    refine maximal x (mem_filter.mp hx).1 (both.subset ?_)
    exact Set.insert_subset (Or.inl hx) Set.subset_union_right
  have := card_le_card sub
  omega

private lemma off_count (C : Finset (Finset Plane)) (a b : Plane) :
    C.card + (C.filter fun T => a ∈ T ∧ b ∈ T).card =
      (C.filter fun T => a ∉ T ∧ b ∉ T).card +
      (C.filter fun T => a ∈ T).card + (C.filter fun T => b ∈ T).card := by
  conv_lhs => lhs; rw [card_eq_sum_ones]
  rw [card_filter, card_filter, card_filter, card_filter, ← sum_add_distrib,
    ← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun T _ => by by_cases u : a ∈ T <;> by_cases v : b ∈ T <;> simp [u,v]

private lemma with_axes (P : Finset Plane) (a b : Plane) (ha : a ∈ P) (hb : b ∈ P)
    (ne : a ≠ b) (j k : ℕ) :
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  (miss a).card + (miss b).card = 2 * j →
  (k = 0 ∨ (k = 1 ∧ b ∉ miss a)) →
  triples.card ≤ (triples.filter fun T => a ∉ T ∧ b ∉ T).card + (P.card - (1+j+k)) := by
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  change (miss a).card + (miss b).card = 2 * j →
    (k = 0 ∨ (k = 1 ∧ b ∉ miss a)) →
    triples.card ≤ (triples.filter fun T => a ∉ T ∧ b ∉ T).card + (P.card - (1+j+k))
  intro m cover
  have u : (miss a).card + 2 * (triples.filter fun T => a ∈ T).card + 1 = P.card :=
    (ledger P).1 a ha
  have v : (miss b).card + 2 * (triples.filter fun T => b ∈ T).card + 1 = P.card :=
    (ledger P).1 b hb
  have q := off_count triples a b
  have e : k ≤ (triples.filter fun T => a ∈ T ∧ b ∈ T).card := by
    rcases cover with rfl | ⟨rfl,o⟩
    · exact Nat.zero_le _
    have some : ∃ T ∈ triples, a ∈ T ∧ b ∈ T := by
      by_contra h
      exact o (mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,hb⟩,h⟩)
    obtain ⟨T,hT,r⟩ := some
    exact card_pos.mpr ⟨T,mem_filter.mpr ⟨hT,r⟩⟩
  omega

/-- Odd cardinalities. Two full points with a non-full third point. -/
def H1 : Prop :=
  ∀ P : Finset Plane, 8 ≤ P.card → P.card % 2 = 1 → P.card ≠ 11 → P.card ≠ 19 →
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → miss a = ∅ → miss b = ∅ →
    (∀ r ∈ P, a ≠ r → b ≠ r → Collinear ℝ {a,b,r} → miss r ≠ ∅) →
    (triples.filter fun T => a ∉ T ∧ b ∉ T).card + (P.card - 2) ≤
      P.card * (P.card - 3) / 6 + 1

/-- Even cardinalities. Two points whose only missing pair is each other. -/
def H2 : Prop :=
  ∀ P : Finset Plane, 8 ≤ P.card → P.card % 2 = 0 → P.card ≠ 16 →
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b → miss a = {b} → miss b = {a} →
    (triples.filter fun T => a ∉ T ∧ b ∉ T).card + (P.card - 2) ≤
      P.card * (P.card - 3) / 6 + 1

/-- Even cardinalities without such an isolated pair. Two points miss just
the same third point, which has at least three uncovered neighbours. -/
def H3 : Prop :=
  ∀ P : Finset Plane, 20 ≤ P.card → P.card % 2 = 0 →
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  (∀ p ∈ P, ∀ q, miss p = {q} → 3 ≤ (miss q).card) →
  ∀ a ∈ P, ∀ b ∈ P, ∀ t ∈ P, a ≠ b → a ≠ t → b ≠ t → miss a = {t} → miss b = {t} →
    (triples.filter fun T => a ∉ T ∧ b ∉ T).card + (P.card - 3) ≤
      P.card * (P.card - 3) / 6 + 1

theorem main : H1 → H2 → H3 → OMA.R_wp_orchard_planting_problem_R2.H2 := by
  intro oddCase isolated shared P size exc11 exc16 exc19 _
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  let miss := fun p : Plane => (P.erase p).filter fun q =>
    ¬ ∃ T ∈ triples, p ∈ T ∧ q ∈ T
  rw [threePointLines_eq_card]
  change triples.card ≤ P.card * (P.card - 3) / 6 + 1
  by_contra! high
  have hdeg : ∀ p ∈ P, (miss p).card + 2 * (triples.filter fun T => p ∈ T).card + 1 = P.card :=
    (ledger P).1
  have count : (∑ p ∈ P, (miss p).card) + 6 * triples.card + P.card = P.card * P.card :=
    (ledger P).2
  obtain ⟨budget,special⟩ := defect_budget size high count
  by_cases odd : P.card % 2 = 1
  · let S := P.filter fun p => miss p = ∅
    have evenDeg (p : Plane) (hp : p ∈ P) : (miss p).card % 2 = 0 := by
      have := hdeg p hp
      omega
    have hS : 4 ≤ S.card := many_full P miss evenDeg budget
    have hn : ¬ Collinear ℝ (S : Set Plane) := nonflat_full P hS
    obtain ⟨a,ha,b,hb,ne,clean⟩ := ordinary S (by omega) hn
    have pa : a ∈ P := (mem_filter.mp ha).1
    have pb : b ∈ P := (mem_filter.mp hb).1
    have ma : miss a = ∅ := (mem_filter.mp ha).2
    have mb : miss b = ∅ := (mem_filter.mp hb).2
    have rest : ∀ r ∈ P, a ≠ r → b ≠ r → Collinear ℝ {a,b,r} → miss r ≠ ∅ :=
      fun r hr ar br c e => clean r (mem_filter.mpr ⟨hr,e⟩) ar br c
    have u := oddCase P size odd exc11 exc19 a pa b pb ne ma mb rest
    have m : (miss a).card + (miss b).card = 2*0 := by simp [ma,mb]
    have v := with_axes P a b pa pb ne 0 1 m
      (Or.inr ⟨rfl,show b ∉ miss a by simp [ma]⟩)
    exact high.not_ge (v.trans u)
  have even : P.card % 2 = 0 := by omega
  have oddDeg (p : Plane) (hp : p ∈ P) : (miss p).card % 2 = 1 := by
    have := hdeg p hp
    omega
  have sym : ∀ p ∈ P, ∀ q ∈ miss p, q ∈ P ∧ q ≠ p ∧ p ∈ miss q := by
    intro p hp q hq
    obtain ⟨e,y⟩ := mem_filter.mp hq
    obtain ⟨ne,g⟩ := mem_erase.mp e
    refine ⟨g,ne,mem_filter.mpr ⟨mem_erase.mpr ⟨ne.symm,hp⟩,?_⟩⟩
    rintro ⟨T,hT,f,i⟩
    exact y ⟨T,hT,i,f⟩
  rcases even_alternative P miss even exc16 oddDeg sym budget special with
    ⟨a,pa,b,pb,ne,ma,mb⟩ | ⟨big,heavy,a,pa,b,pb,t,pt,ne,at',bt,ma,mb⟩
  · have u := isolated P size even exc16 a pa b pb ne ma mb
    have m : (miss a).card + (miss b).card = 2*1 := by simp [ma,mb]
    have v := with_axes P a b pa pb ne 1 0 m (Or.inl rfl)
    exact high.not_ge (v.trans u)
  · have u := shared P big even heavy a pa b pb t pt ne at' bt ma mb
    have m : (miss a).card + (miss b).card = 2*1 := by simp [ma,mb]
    have v := with_axes P a b pa pb ne 1 1 m
      (Or.inr ⟨rfl,show b ∉ miss a by simp [ma,bt]⟩)
    exact high.not_ge (v.trans u)

end OMA.R_wp_orchard_planting_problem_R2_H2_R2
