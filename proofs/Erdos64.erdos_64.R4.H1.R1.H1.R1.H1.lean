-- Credit: @longvvy
import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos64.erdos_64.R4.H1.R1.H1.R1.H1`

Every connected 4-regular `C4`-free graph on `13 ≤ n ≤ 20` vertices contains an 8-cycle.
The proof is completely structural (no computer enumeration), splitting on the number of
disjoint triangles at a vertex `v` (`2`, `1`, or `0` for all `v`) and bounding the
radius-2 balls inside `V \ N[v]`.
-/

namespace OMA.Proof_Erdos64_erdos_64_R4_H1_R1_H1_R1_H1

open SimpleGraph Finset

section GraphSetup

variable {W : Type} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
private lemma no_c4 (hc4 : ¬ cycleGraph 4 ⊑ H)
    {a b c d : W} (hab : H.Adj a b) (hbc : H.Adj b c) (hcd : H.Adj c d) (hda : H.Adj d a) :
    a = c ∨ b = d := by
  by_contra h
  push Not at h
  exact hc4 (OMA.R_Erdos64_erdos_64_R4.square_of_four hab hbc hcd hda h.1 h.2)

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
private lemma copy_eight
    (v0 v1 v2 v3 v4 v5 v6 v7 : W)
    (e01 : H.Adj v0 v1) (e12 : H.Adj v1 v2) (e23 : H.Adj v2 v3) (e34 : H.Adj v3 v4)
    (e45 : H.Adj v4 v5) (e56 : H.Adj v5 v6) (e67 : H.Adj v6 v7) (e70 : H.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List W).Nodup) :
    cycleGraph 8 ⊑ H := by
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring H [v0, v1, v2, v3, v4, v5, v6, v7]
    (by simp) hnd (by simp [e01, e12, e23, e34, e45, e56, e67]) (by simpa using e70)
  simpa using hring

/-- Neighborhood of `x` restricted to a subset `V'`. -/
private def N1 (V' : Finset W) (x : W) : Finset W :=
  H.neighborFinset x ∩ V'

/-- Second neighborhood of `x` inside `V'`. -/
private def N2 (V' : Finset W) (x : W) : Finset W :=
  (N1 H V' x).biUnion (fun y => N1 H V' y) \ insert x (N1 H V' x)

/-- Closed ball of radius 2 around `x` inside `V'`. -/
private def B2 (V' : Finset W) (x : W) : Finset W :=
  insert x (N1 H V' x) ∪ N2 H V' x

private lemma mem_N1 {V' : Finset W} {x y : W} :
    y ∈ N1 H V' x ↔ H.Adj x y ∧ y ∈ V' := by
  simp [N1, mem_neighborFinset]

private lemma mem_N2 {V' : Finset W} {x z : W} :
    z ∈ N2 H V' x ↔ z ∈ V' ∧ z ≠ x ∧ ¬ H.Adj x z ∧ ∃ y ∈ N1 H V' x, H.Adj y z := by
  simp only [N2, mem_sdiff, mem_biUnion, mem_insert, mem_N1]
  constructor
  · rintro ⟨⟨y, ⟨hxy, hyV⟩, hyz, hzV⟩, hnot⟩
    push Not at hnot
    refine ⟨hzV, hnot.1, fun hxz => hnot.2 hxz hzV, y, ⟨hxy, hyV⟩, hyz⟩
  · rintro ⟨hzV, hzx, hnxz, y, ⟨hxy, hyV⟩, hyz⟩
    refine ⟨⟨y, ⟨hxy, hyV⟩, hyz, hzV⟩, ?_⟩
    rintro (rfl | ⟨hxz, _⟩)
    · exact hzx rfl
    · exact hnxz hxz

private lemma N1_subset {V' : Finset W} {x : W} : N1 H V' x ⊆ V' :=
  inter_subset_right

private lemma N2_subset {V' : Finset W} {x : W} : N2 H V' x ⊆ V' := by
  intro z hz
  exact ((mem_N2 H).mp hz).1

private lemma B2_subset {V' : Finset W} {x : W} (hx : x ∈ V') : B2 H V' x ⊆ V' := by
  intro z hz
  simp only [B2, mem_union, mem_insert] at hz
  rcases hz with (rfl | hz) | hz
  · exact hx
  · exact N1_subset H hz
  · exact N2_subset H hz

private lemma card_B2 {V' : Finset W} {x : W} :
    (B2 H V' x).card = 1 + (N1 H V' x).card + (N2 H V' x).card := by
  have hx : x ∉ N1 H V' x := by
    rw [mem_N1]
    exact fun h => H.loopless.irrefl x h.1
  have hdisj : Disjoint (insert x (N1 H V' x)) (N2 H V' x) := by
    rw [N2]
    exact disjoint_sdiff_self_right
  rw [B2, card_union_of_disjoint hdisj, card_insert_of_notMem hx]
  omega

omit [Fintype W] [DecidableEq W] [DecidableRel H.Adj] in
/-- Any two distinct vertices have at most one common neighbor in `H`. -/
private lemma common_nb_unique (hc4 : ¬ cycleGraph 4 ⊑ H)
    {x y a b : W} (hxy : x ≠ y)
    (hxa : H.Adj x a) (hya : H.Adj y a) (hxb : H.Adj x b) (hyb : H.Adj y b) :
    a = b := by
  rcases no_c4 H hc4 hxa hya.symm hyb hxb.symm with h | h
  · exact absurd h hxy
  · exact h

/-- In a `C4`-free graph, any neighbor `y` of `x` has at most 1 neighbor in `N1 x`. -/
private lemma card_N1_inter_N1_le_one (hc4 : ¬ cycleGraph 4 ⊑ H)
    {V' : Finset W} {x y : W} (hy : y ∈ N1 H V' x) :
    (N1 H V' y ∩ N1 H V' x).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [mem_inter, mem_N1, mem_N1] at ha hb
  rw [mem_N1] at hy
  exact common_nb_unique H hc4 hy.1.ne ha.2.1 ha.1.1 hb.2.1 hb.1.1

/-- Decomposition of `N2 x` into pairwise disjoint sets `F y = N1 y \ insert x (N1 x)`. -/
private lemma card_N2_eq_sum (hc4 : ¬ cycleGraph 4 ⊑ H) {V' : Finset W} {x : W} :
    (N2 H V' x).card =
      ∑ y ∈ N1 H V' x, (N1 H V' y \ insert x (N1 H V' x)).card := by
  have heq : N2 H V' x = (N1 H V' x).biUnion (fun y => N1 H V' y \ insert x (N1 H V' x)) := by
    ext z
    simp only [N2, mem_sdiff, mem_biUnion]
    constructor
    · rintro ⟨⟨y, hy, hz⟩, hnot⟩
      exact ⟨y, hy, hz, hnot⟩
    · rintro ⟨y, hy, hz, hnot⟩
      exact ⟨⟨y, hy, hz⟩, hnot⟩
  rw [heq, card_biUnion]
  intro y1 hy1 y2 hy2 hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [mem_sdiff, mem_N1, mem_insert] at hz1 hz2
  rw [Finset.mem_coe, mem_N1] at hy1 hy2
  have hzx : z ≠ x := fun h => hz1.2 (Or.inl h)
  rcases no_c4 H hc4 hy1.1 hz1.1.1 hz2.1.1.symm hy2.1.symm with h | h
  · exact hzx h.symm
  · exact hne h

/-- Lower bound on `|(N1 y) \ insert x (N1 x)|` for `y ∈ N1 x`. -/
private lemma card_fiber_eq {V' : Finset W} {x y : W} (hx : x ∈ V') (hy : y ∈ N1 H V' x) :
    (N1 H V' y \ insert x (N1 H V' x)).card =
      (N1 H V' y).card - (1 + (N1 H V' y ∩ N1 H V' x).card) := by
  have hxy : x ∈ N1 H V' y := (mem_N1 H).mpr ⟨((mem_N1 H).mp hy).1.symm, hx⟩
  have hx_not : x ∉ N1 H V' y ∩ N1 H V' x := by
    simp [mem_N1]
  have hinter : N1 H V' y ∩ insert x (N1 H V' x) = insert x (N1 H V' y ∩ N1 H V' x) := by
    ext w
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨hw, rfl | hw2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hw, hw2⟩
    · rintro (rfl | ⟨hw1, hw2⟩)
      · exact ⟨hxy, Or.inl rfl⟩
      · exact ⟨hw1, Or.inr hw2⟩
  have hs := Finset.card_sdiff_add_card_inter (N1 H V' y) (insert x (N1 H V' x))
  rw [hinter, card_insert_of_notMem hx_not] at hs
  omega

/-- If `N1 x` is independent in `H` and every vertex of `V'` has `≥ 3` neighbors in `V'`,
then `|N2 x| ≥ 6` and `|B2 x| ≥ 10`. -/
private lemma ball2_card_ge_ten_of_indep (hc4 : ¬ cycleGraph 4 ⊑ H)
    {V' : Finset W} (hmin : ∀ w ∈ V', 3 ≤ (N1 H V' w).card)
    {x : W} (hx : x ∈ V')
    (hind : ∀ y1 ∈ N1 H V' x, ∀ y2 ∈ N1 H V' x, ¬ H.Adj y1 y2) :
    6 ≤ (N2 H V' x).card ∧ 10 ≤ (B2 H V' x).card := by
  have hN2 : 2 * (N1 H V' x).card ≤ (N2 H V' x).card := by
    rw [card_N2_eq_sum H hc4]
    calc 2 * (N1 H V' x).card
        = ∑ _y ∈ N1 H V' x, 2 := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ y ∈ N1 H V' x, (N1 H V' y \ insert x (N1 H V' x)).card := by
          apply sum_le_sum
          intro y hy
          rw [card_fiber_eq H hx hy]
          have hempty : N1 H V' y ∩ N1 H V' x = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw
            rw [mem_inter, mem_N1] at hw
            exact hind y hy w hw.2 hw.1.1
          rw [hempty, card_empty]
          have := hmin y (N1_subset H hy)
          omega
  have hx3 := hmin x hx
  have hB2 := card_B2 H (V' := V') (x := x)
  omega

/-- Always `|B2 x| ≥ 8` when `H` is `C4`-free and every vertex in `V'` has `≥ 3` neighbors in `V'`. -/
private lemma ball2_card_ge_eight (hc4 : ¬ cycleGraph 4 ⊑ H)
    {V' : Finset W} (hmin : ∀ w ∈ V', 3 ≤ (N1 H V' w).card)
    {x : W} (hx : x ∈ V') :
    8 ≤ (B2 H V' x).card := by
  have hfiber1 : ∀ y ∈ N1 H V' x, 1 ≤ (N1 H V' y \ insert x (N1 H V' x)).card := by
    intro y hy
    rw [card_fiber_eq H hx hy]
    have h1 := card_N1_inter_N1_le_one H hc4 hy
    have h3 := hmin y (N1_subset H hy)
    omega
  have hfiber2 : ∀ y ∈ N1 H V' x, (∀ w ∈ N1 H V' x, ¬ H.Adj y w) →
      2 ≤ (N1 H V' y \ insert x (N1 H V' x)).card := by
    intro y hy hno
    rw [card_fiber_eq H hx hy]
    have hempty : N1 H V' y ∩ N1 H V' x = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [mem_inter, mem_N1] at hw
      exact hno w hw.2 hw.1.1
    rw [hempty, card_empty]
    have h3 := hmin y (N1_subset H hy)
    omega
  have hx3 := hmin x hx
  have hB2 := card_B2 H (V' := V') (x := x)
  by_cases h4 : 4 ≤ (N1 H V' x).card
  · have hN2 : (N1 H V' x).card ≤ (N2 H V' x).card := by
      rw [card_N2_eq_sum H hc4]
      calc (N1 H V' x).card = ∑ _y ∈ N1 H V' x, 1 := by simp
        _ ≤ ∑ y ∈ N1 H V' x, (N1 H V' y \ insert x (N1 H V' x)).card := sum_le_sum hfiber1
    omega
  · have hcard3 : (N1 H V' x).card = 3 := by omega
    rw [Finset.card_eq_three] at hcard3
    rcases hcard3 with ⟨y1, y2, y3, h12, h13, h23, hset⟩
    have hy1 : y1 ∈ N1 H V' x := by rw [hset]; simp
    have hy2 : y2 ∈ N1 H V' x := by rw [hset]; simp
    have hy3 : y3 ∈ N1 H V' x := by rw [hset]; simp
    have hsum_eq : (N2 H V' x).card =
        (N1 H V' y1 \ insert x (N1 H V' x)).card +
        (N1 H V' y2 \ insert x (N1 H V' x)).card +
        (N1 H V' y3 \ insert x (N1 H V' x)).card := by
      rw [card_N2_eq_sum H hc4, hset]
      rw [sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]
      ring
    have hf1 := hfiber1 y1 hy1
    have hf2 := hfiber1 y2 hy2
    have hf3 := hfiber1 y3 hy3
    have hN2_4 : 4 ≤ (N2 H V' x).card := by
      by_cases e12 : H.Adj y1 y2
      · have hno3 : ∀ w ∈ N1 H V' x, ¬ H.Adj y3 w := by
          intro w hw h3w
          rw [hset] at hw
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with hw | hw | hw
          · rw [hw] at h3w
            have hle := card_N1_inter_N1_le_one H hc4 hy1
            have hsub : ({y2, y3} : Finset W) ⊆ N1 H V' y1 ∩ N1 H V' x := by
              intro t ht
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact mem_inter.mpr ⟨(mem_N1 H).mpr ⟨e12, N1_subset H hy2⟩, hy2⟩
              · exact mem_inter.mpr ⟨(mem_N1 H).mpr ⟨h3w.symm, N1_subset H hy3⟩, hy3⟩
            have hc2 : ({y2, y3} : Finset W).card = 2 := card_pair h23
            have := card_le_card hsub
            omega
          · rw [hw] at h3w
            have hle := card_N1_inter_N1_le_one H hc4 hy2
            have hsub : ({y1, y3} : Finset W) ⊆ N1 H V' y2 ∩ N1 H V' x := by
              intro t ht
              simp only [mem_insert, mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact mem_inter.mpr ⟨(mem_N1 H).mpr ⟨e12.symm, N1_subset H hy1⟩, hy1⟩
              · exact mem_inter.mpr ⟨(mem_N1 H).mpr ⟨h3w.symm, N1_subset H hy3⟩, hy3⟩
            have hc2 : ({y1, y3} : Finset W).card = 2 := card_pair h13
            have := card_le_card hsub
            omega
          · rw [hw] at h3w; exact H.loopless.irrefl y3 h3w
        have hf3' := hfiber2 y3 hy3 hno3
        omega
      · by_cases e13 : H.Adj y1 y3
        · have hno2 : ∀ w ∈ N1 H V' x, ¬ H.Adj y2 w := by
            intro w hw h2w
            rw [hset] at hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with hw | hw | hw
            · rw [hw] at h2w; exact e12 h2w.symm
            · rw [hw] at h2w; exact H.loopless.irrefl y2 h2w
            · rw [hw] at h2w
              have hle := card_N1_inter_N1_le_one H hc4 hy3
              have hsub : ({y1, y2} : Finset W) ⊆ N1 H V' y3 ∩ N1 H V' x := by
                intro t ht
                simp only [mem_insert, mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact mem_inter.mpr ⟨(mem_N1 H).mpr ⟨e13.symm, N1_subset H hy1⟩, hy1⟩
                · exact mem_inter.mpr ⟨(mem_N1 H).mpr ⟨h2w.symm, N1_subset H hy2⟩, hy2⟩
              have hc2 : ({y1, y2} : Finset W).card = 2 := card_pair h12
              have := card_le_card hsub
              omega
          have hf2' := hfiber2 y2 hy2 hno2
          omega
        · have hno1 : ∀ w ∈ N1 H V' x, ¬ H.Adj y1 w := by
            intro w hw h1w
            rw [hset] at hw
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with hw | hw | hw
            · rw [hw] at h1w; exact H.loopless.irrefl y1 h1w
            · rw [hw] at h1w; exact e12 h1w
            · rw [hw] at h1w; exact e13 h1w
          have hf1' := hfiber2 y1 hy1 hno1
          omega
    omega

/-- If `|V'| ≤ 15` and `δ(H[V']) ≥ 3`, then for any `x, z ∈ V'` with `z ∉ B2 x`,
there is either a simple 3-path or a simple 4-path from `x` to `z` inside `V'`. -/
private lemma exists_path34_of_not_mem_ball2 (hc4 : ¬ cycleGraph 4 ⊑ H)
    {V' : Finset W} (hV15 : V'.card ≤ 15) (hmin : ∀ w ∈ V', 3 ≤ (N1 H V' w).card)
    {x z : W} (hx : x ∈ V') (hz : z ∈ V') (hzB2 : z ∉ B2 H V' x) :
    (∃ w1 w2, w1 ∈ V' ∧ w2 ∈ V' ∧
      H.Adj x w1 ∧ H.Adj w1 w2 ∧ H.Adj w2 z ∧
      ([x, w1, w2, z] : List W).Nodup) ∨
    (∃ w1 w2 w3, w1 ∈ V' ∧ w2 ∈ V' ∧ w3 ∈ V' ∧
      H.Adj x w1 ∧ H.Adj w1 w2 ∧ H.Adj w2 w3 ∧ H.Adj w3 z ∧
      ([x, w1, w2, w3, z] : List W).Nodup) := by
  have hzx : z ≠ x := by
    intro h; subst h; exact hzB2 (mem_union_left _ (mem_insert_self _ _))
  have hzn1 : z ∉ N1 H V' x := fun h => hzB2 (mem_union_left _ (mem_insert_of_mem h))
  have hnxz : ¬ H.Adj x z := fun h => hzn1 ((mem_N1 H).mpr ⟨h, hz⟩)
  have hzn2 : z ∉ N2 H V' x := fun h => hzB2 (mem_union_right _ h)
  have hno2 : ∀ y ∈ N1 H V' x, ¬ H.Adj y z := fun y hy hyz =>
    hzn2 ((mem_N2 H).mpr ⟨hz, hzx, hnxz, y, hy, hyz⟩)
  have hnonempty : (B2 H V' x ∩ B2 H V' z).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (B2 H V' x) (B2 H V' z) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have h8x := ball2_card_ge_eight H hc4 hmin hx
    have h8z := ball2_card_ge_eight H hc4 hmin hz
    have hsub : B2 H V' x ∪ B2 H V' z ⊆ V' := union_subset (B2_subset H hx) (B2_subset H hz)
    have hle := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at hle
    omega
  rcases hnonempty with ⟨w, hw⟩
  rw [mem_inter] at hw
  rcases hw with ⟨hwx, hwz⟩
  simp only [B2, mem_union, mem_insert] at hwx hwz
  rcases hwx with (rfl | hwx1) | hwx2
  · -- w = x impossible
    rcases hwz with (h | h) | h
    · exact absurd h.symm hzx
    · exact absurd ((mem_N1 H).mp h).1.symm hnxz
    · rcases ((mem_N2 H).mp h).2.2.2 with ⟨y, hyz, hyx⟩
      exact absurd ((mem_N1 H).mp hyz).1.symm (hno2 y ((mem_N1 H).mpr ⟨hyx.symm, N1_subset H hyz⟩))
  · -- w ∈ N1 x
    rcases hwz with (rfl | hwz1) | hwz2
    · exact absurd hwx1 hzn1
    · exact absurd ((mem_N1 H).mp hwz1).1.symm (hno2 w hwx1)
    · -- w ∈ N1 x, w ∈ N2 z -> 3-path [x, w, b, z]
      rcases ((mem_N2 H).mp hwz2) with ⟨hwV, hwz_ne, _, b, hbz, hbw⟩
      have hxw := ((mem_N1 H).mp hwx1).1
      have hzb := ((mem_N1 H).mp hbz).1
      have hbV := N1_subset H hbz
      have hxb : x ≠ b := by
        rintro rfl; exact hnxz hzb.symm
      left
      refine ⟨w, b, hwV, hbV, hxw, hbw.symm, hzb.symm, ?_⟩
      simp [hxw.ne, hxb, hzx.symm, hbw.symm.ne, hwz_ne, hzb.symm.ne]
  · -- w ∈ N2 x
    rcases hwz with (rfl | hwz1) | hwz2
    · exact absurd hwx2 hzn2
    · -- w ∈ N2 x, w ∈ N1 z -> 3-path [x, a, w, z]
      rcases ((mem_N2 H).mp hwx2) with ⟨hwV, hwx_ne, _, a, hax, haw⟩
      have hxa := ((mem_N1 H).mp hax).1
      have hzw := ((mem_N1 H).mp hwz1).1
      have haV := N1_subset H hax
      have haz : a ≠ z := by
        rintro rfl; exact hnxz hxa
      left
      refine ⟨a, w, haV, hwV, hxa, haw, hzw.symm, ?_⟩
      simp [hxa.ne, hwx_ne.symm, hzx.symm, haw.ne, haz, hzw.symm.ne]
    · -- w ∈ N2 x, w ∈ N2 z -> 4-path [x, a, w, b, z]
      rcases ((mem_N2 H).mp hwx2) with ⟨hwV, hwx_ne, _, a, hax, haw⟩
      rcases ((mem_N2 H).mp hwz2) with ⟨_, hwz_ne, _, b, hbz, hbw⟩
      have hxa := ((mem_N1 H).mp hax).1
      have hzb := ((mem_N1 H).mp hbz).1
      have haV := N1_subset H hax
      have hbV := N1_subset H hbz
      have hxb : x ≠ b := by
        rintro rfl; exact hnxz hzb.symm
      have hab : a ≠ b := by
        rintro rfl; exact hno2 a hax hzb.symm
      have haz : a ≠ z := by
        rintro rfl; exact hnxz hxa
      right
      refine ⟨a, w, b, haV, hwV, hbV, hxa, haw, hbw.symm, hzb.symm, ?_⟩
      simp [hxa.ne, hwx_ne.symm, hxb, hzx.symm, haw.ne, hab, haz, hbw.symm.ne, hwz_ne, hzb.symm.ne]

/- ### Neighborhood setup around a fixed root vertex `v` -/

/-- Vertices outside `N[v]`. -/
private def Vrem (v : W) : Finset W :=
  Finset.univ \ insert v (H.neighborFinset v)

/-- Outer neighborhood `B(u) = N(u) \ N[v]` for `u ∈ N(v)`. -/
private def Bout (v u : W) : Finset W :=
  H.neighborFinset u ∩ Vrem H v

private lemma mem_Vrem {v w : W} : w ∈ Vrem H v ↔ w ≠ v ∧ ¬ H.Adj v w := by
  simp [Vrem, mem_neighborFinset]

private lemma mem_Bout {v u w : W} : w ∈ Bout H v u ↔ H.Adj u w ∧ w ∈ Vrem H v := by
  simp [Bout, mem_neighborFinset]

private lemma card_Vrem (hdeg : ∀ w, H.degree w = 4) (h20 : Fintype.card W ≤ 20) (v : W) :
    (Vrem H v).card ≤ 15 := by
  have hv_not : v ∉ H.neighborFinset v := by simp [mem_neighborFinset]
  have hsub : insert v (H.neighborFinset v) ⊆ Finset.univ := subset_univ _
  rw [Vrem, card_sdiff_of_subset hsub, card_univ, card_insert_of_notMem hv_not,
    card_neighborFinset_eq_degree, hdeg v]
  omega

private lemma Bout_disjoint (hc4 : ¬ cycleGraph 4 ⊑ H) {v u1 u2 : W}
    (hu1 : H.Adj v u1) (hu2 : H.Adj v u2) (hne : u1 ≠ u2) :
    Disjoint (Bout H v u1) (Bout H v u2) := by
  rw [Finset.disjoint_left]
  intro w hw1 hw2
  rw [mem_Bout] at hw1 hw2
  have hwv : w ≠ v := ((mem_Vrem H).mp hw1.2).1
  rcases no_c4 H hc4 hu1 hw1.1 hw2.1.symm hu2.symm with h | h
  · exact hwv h.symm
  · exact hne h

private lemma card_Bout_of_adj (hc4 : ¬ cycleGraph 4 ⊑ H) (hdeg : ∀ w, H.degree w = 4)
    {v u u' : W} (hu : H.Adj v u) (hu' : H.Adj v u') (huu' : H.Adj u u') :
    (Bout H v u).card = 2 := by
  have hcompl : H.neighborFinset u \ Bout H v u = {v, u'} := by
    ext w
    simp only [mem_sdiff, Bout, mem_inter, mem_neighborFinset, mem_Vrem, mem_insert, mem_singleton]
    constructor
    · rintro ⟨huw, hnot⟩
      by_cases hwv : w = v
      · exact Or.inl hwv
      · right
        have hvw : H.Adj v w := by
          by_contra hnvw
          exact hnot ⟨huw, hwv, hnvw⟩
        exact common_nb_unique H hc4 hu.ne hvw huw hu' huu'
    · rintro (rfl | rfl)
      · exact ⟨hu.symm, fun h => h.2.1 rfl⟩
      · exact ⟨huu', fun h => h.2.2 hu'⟩
  have hsub : Bout H v u ⊆ H.neighborFinset u := inter_subset_left
  have h2 : (H.neighborFinset u \ Bout H v u).card = 2 := by
    rw [hcompl, card_pair hu'.ne]
  have h4 : (H.neighborFinset u).card = 4 := by
    rw [card_neighborFinset_eq_degree, hdeg u]
  rw [card_sdiff_of_subset hsub] at h2
  omega

private lemma card_Bout_of_no_nb (hdeg : ∀ w, H.degree w = 4)
    {v u : W} (hu : H.Adj v u) (hno : ∀ u', H.Adj v u' → ¬ H.Adj u u') :
    (Bout H v u).card = 3 := by
  have hcompl : H.neighborFinset u \ Bout H v u = {v} := by
    ext w
    simp only [mem_sdiff, Bout, mem_inter, mem_neighborFinset, mem_Vrem, mem_singleton]
    constructor
    · rintro ⟨huw, hnot⟩
      by_contra hwv
      have hvw : H.Adj v w := by
        by_contra hnvw
        exact hnot ⟨huw, hwv, hnvw⟩
      exact hno w hvw huw
    · rintro rfl
      exact ⟨hu.symm, fun h => h.2.1 rfl⟩
  have hsub : Bout H v u ⊆ H.neighborFinset u := inter_subset_left
  have h1 : (H.neighborFinset u \ Bout H v u).card = 1 := by
    rw [hcompl, card_singleton]
  have h4 : (H.neighborFinset u).card = 4 := by
    rw [card_neighborFinset_eq_degree, hdeg u]
  rw [card_sdiff_of_subset hsub] at h1
  omega

private lemma card_N1_Vrem_ge_three (hc4 : ¬ cycleGraph 4 ⊑ H) (hdeg : ∀ w, H.degree w = 4)
    {v w : W} (hw : w ∈ Vrem H v) :
    3 ≤ (N1 H (Vrem H v) w).card := by
  have hsub : N1 H (Vrem H v) w ⊆ H.neighborFinset w := inter_subset_left
  have hle1 : (H.neighborFinset w \ N1 H (Vrem H v) w).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [mem_sdiff, N1, mem_inter, mem_neighborFinset, mem_Vrem] at ha hb
    have hwa := ha.1
    have hwb := hb.1
    have hwv := ((mem_Vrem H).mp hw).1
    have hnvw := ((mem_Vrem H).mp hw).2
    have hva : H.Adj v a := by
      by_contra h
      have hav : a ≠ v := by rintro rfl; exact hnvw hwa.symm
      exact ha.2 ⟨hwa, hav, h⟩
    have hvb : H.Adj v b := by
      by_contra h
      have hbv : b ≠ v := by rintro rfl; exact hnvw hwb.symm
      exact hb.2 ⟨hwb, hbv, h⟩
    exact common_nb_unique H hc4 hwv.symm hva hwa hvb hwb
  have h4 : (H.neighborFinset w).card = 4 := by
    rw [card_neighborFinset_eq_degree, hdeg w]
  have hsdiff := card_sdiff_of_subset hsub
  omega

private lemma card_N1_Vrem_eq_three_of_mem_Bout (hc4 : ¬ cycleGraph 4 ⊑ H)
    (hdeg : ∀ w, H.degree w = 4) {v u w : W} (hu : H.Adj v u) (hw : w ∈ Bout H v u) :
    (N1 H (Vrem H v) w).card = 3 := by
  have hwV := ((mem_Bout H).mp hw).2
  have huw := ((mem_Bout H).mp hw).1
  have hge3 := card_N1_Vrem_ge_three H hc4 hdeg hwV
  have hu_in : u ∈ H.neighborFinset w \ N1 H (Vrem H v) w := by
    simp only [mem_sdiff, N1, mem_inter, mem_neighborFinset, mem_Vrem]
    exact ⟨huw.symm, fun h => h.2.2 hu⟩
  have hpos : 1 ≤ (H.neighborFinset w \ N1 H (Vrem H v) w).card :=
    Finset.card_pos.mpr ⟨u, hu_in⟩
  have hsub : N1 H (Vrem H v) w ⊆ H.neighborFinset w := inter_subset_left
  have h4 : (H.neighborFinset w).card = 4 := by
    rw [card_neighborFinset_eq_degree, hdeg w]
  have hsdiff := card_sdiff_of_subset hsub
  omega

/- ### Cycle-building helpers from short paths inside `Vrem v` -/

private lemma c8_of_path2 {v u1 u2 u3 u4 x w1 z : W}
    (hv1 : H.Adj v u1) (hv2 : H.Adj v u2) (hv3 : H.Adj v u3) (hv4 : H.Adj v u4)
    (h12 : H.Adj u1 u2) (h34 : H.Adj u3 u4)
    (hnd_u : ([v, u2, u1, u3, u4] : List W).Nodup)
    (hx : x ∈ Bout H v u1) (hz : z ∈ Bout H v u3) (hw1 : w1 ∈ Vrem H v)
    (hxw1 : H.Adj x w1) (hw1z : H.Adj w1 z) (hxz : x ≠ z) :
    cycleGraph 8 ⊑ H := by
  have hxV := ((mem_Bout H).mp hx).2
  have hzV := ((mem_Bout H).mp hz).2
  have hu1x := ((mem_Bout H).mp hx).1
  have hu3z := ((mem_Bout H).mp hz).1
  have hdisj : ∀ a ∈ ([v, u2, u1, u3, u4] : List W), ∀ b ∈ ([x, w1, z] : List W), a ≠ b := by
    intro a ha b hb hab
    subst hab
    have hbV : a ∈ Vrem H v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    rw [mem_Vrem] at hbV
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · exact hbV.1 rfl
    · exact hbV.2 hv2
    · exact hbV.2 hv1
    · exact hbV.2 hv3
    · exact hbV.2 hv4
  have hnd : ([v, u2, u1, x, w1, z, u3, u4] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_u ⊢
    refine ⟨⟨hnd_u.1.1, hnd_u.1.2.1, hdisj v (by simp) x (by simp),
        hdisj v (by simp) w1 (by simp), hdisj v (by simp) z (by simp),
        hnd_u.1.2.2.1, hnd_u.1.2.2.2⟩,
      ⟨hnd_u.2.1.1, hdisj u2 (by simp) x (by simp), hdisj u2 (by simp) w1 (by simp),
        hdisj u2 (by simp) z (by simp), hnd_u.2.1.2.1, hnd_u.2.1.2.2⟩,
      ⟨hdisj u1 (by simp) x (by simp), hdisj u1 (by simp) w1 (by simp),
        hdisj u1 (by simp) z (by simp), hnd_u.2.2.1.1, hnd_u.2.2.1.2⟩,
      ⟨hxw1.ne, hxz, (hdisj u3 (by simp) x (by simp)).symm, (hdisj u4 (by simp) x (by simp)).symm⟩,
      ⟨hw1z.ne, (hdisj u3 (by simp) w1 (by simp)).symm, (hdisj u4 (by simp) w1 (by simp)).symm⟩,
      ⟨(hdisj u3 (by simp) z (by simp)).symm, (hdisj u4 (by simp) z (by simp)).symm⟩,
      hnd_u.2.2.2.1, not_false, List.nodup_nil⟩
  exact copy_eight H v u2 u1 x w1 z u3 u4 hv2 h12.symm hu1x hxw1 hw1z hu3z.symm h34 hv4.symm hnd

private lemma c8_of_path3 {v u1 u2 u3 x w1 w2 z : W}
    (hv1 : H.Adj v u1) (hv2 : H.Adj v u2) (hv3 : H.Adj v u3)
    (h12 : H.Adj u1 u2)
    (hnd_u : ([v, u2, u1, u3] : List W).Nodup)
    (hx : x ∈ Bout H v u1) (hz : z ∈ Bout H v u3)
    (hw1 : w1 ∈ Vrem H v) (hw2 : w2 ∈ Vrem H v)
    (hxw1 : H.Adj x w1) (hw12 : H.Adj w1 w2) (hw2z : H.Adj w2 z)
    (hnd_p : ([x, w1, w2, z] : List W).Nodup) :
    cycleGraph 8 ⊑ H := by
  have hxV := ((mem_Bout H).mp hx).2
  have hzV := ((mem_Bout H).mp hz).2
  have hu1x := ((mem_Bout H).mp hx).1
  have hu3z := ((mem_Bout H).mp hz).1
  have hdisj : ∀ a ∈ ([v, u2, u1, u3] : List W), ∀ b ∈ ([x, w1, w2, z] : List W), a ≠ b := by
    intro a ha b hb hab
    subst hab
    have hbV : a ∈ Vrem H v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> assumption
    rw [mem_Vrem] at hbV
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact hbV.1 rfl
    · exact hbV.2 hv2
    · exact hbV.2 hv1
    · exact hbV.2 hv3
  have hnd : ([v, u2, u1, x, w1, w2, z, u3] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_u hnd_p ⊢
    refine ⟨⟨hnd_u.1.1, hnd_u.1.2.1, hdisj v (by simp) x (by simp),
        hdisj v (by simp) w1 (by simp), hdisj v (by simp) w2 (by simp),
        hdisj v (by simp) z (by simp), hnd_u.1.2.2⟩,
      ⟨hnd_u.2.1.1, hdisj u2 (by simp) x (by simp), hdisj u2 (by simp) w1 (by simp),
        hdisj u2 (by simp) w2 (by simp), hdisj u2 (by simp) z (by simp), hnd_u.2.1.2⟩,
      ⟨hdisj u1 (by simp) x (by simp), hdisj u1 (by simp) w1 (by simp),
        hdisj u1 (by simp) w2 (by simp), hdisj u1 (by simp) z (by simp), hnd_u.2.2.1⟩,
      ⟨hnd_p.1.1, hnd_p.1.2.1, hnd_p.1.2.2, (hdisj u3 (by simp) x (by simp)).symm⟩,
      ⟨hnd_p.2.1.1, hnd_p.2.1.2, (hdisj u3 (by simp) w1 (by simp)).symm⟩,
      ⟨hnd_p.2.2.1, (hdisj u3 (by simp) w2 (by simp)).symm⟩,
      (hdisj u3 (by simp) z (by simp)).symm, not_false, List.nodup_nil⟩
  exact copy_eight H v u2 u1 x w1 w2 z u3 hv2 h12.symm hu1x hxw1 hw12 hw2z hu3z.symm hv3.symm hnd

private lemma c8_of_path4 {v u1 u3 x w1 w2 w3 z : W}
    (hv1 : H.Adj v u1) (hv3 : H.Adj v u3) (h13 : u1 ≠ u3)
    (hx : x ∈ Bout H v u1) (hz : z ∈ Bout H v u3)
    (hw1 : w1 ∈ Vrem H v) (hw2 : w2 ∈ Vrem H v) (hw3 : w3 ∈ Vrem H v)
    (hxw1 : H.Adj x w1) (hw12 : H.Adj w1 w2) (hw23 : H.Adj w2 w3) (hw3z : H.Adj w3 z)
    (hnd_p : ([x, w1, w2, w3, z] : List W).Nodup) :
    cycleGraph 8 ⊑ H := by
  have hxV := ((mem_Bout H).mp hx).2
  have hzV := ((mem_Bout H).mp hz).2
  have hu1x := ((mem_Bout H).mp hx).1
  have hu3z := ((mem_Bout H).mp hz).1
  have hdisj : ∀ a ∈ ([v, u1, u3] : List W), ∀ b ∈ ([x, w1, w2, w3, z] : List W), a ≠ b := by
    intro a ha b hb hab
    subst hab
    have hbV : a ∈ Vrem H v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> assumption
    rw [mem_Vrem] at hbV
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact hbV.1 rfl
    · exact hbV.2 hv1
    · exact hbV.2 hv3
  have hnd : ([v, u1, x, w1, w2, w3, z, u3] : List W).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd_p ⊢
    refine ⟨⟨hv1.ne, hdisj v (by simp) x (by simp), hdisj v (by simp) w1 (by simp),
        hdisj v (by simp) w2 (by simp), hdisj v (by simp) w3 (by simp),
        hdisj v (by simp) z (by simp), hv3.ne⟩,
      ⟨hdisj u1 (by simp) x (by simp), hdisj u1 (by simp) w1 (by simp),
        hdisj u1 (by simp) w2 (by simp), hdisj u1 (by simp) w3 (by simp),
        hdisj u1 (by simp) z (by simp), h13⟩,
      ⟨hnd_p.1.1, hnd_p.1.2.1, hnd_p.1.2.2.1, hnd_p.1.2.2.2,
        (hdisj u3 (by simp) x (by simp)).symm⟩,
      ⟨hnd_p.2.1.1, hnd_p.2.1.2.1, hnd_p.2.1.2.2, (hdisj u3 (by simp) w1 (by simp)).symm⟩,
      ⟨hnd_p.2.2.1.1, hnd_p.2.2.1.2, (hdisj u3 (by simp) w2 (by simp)).symm⟩,
      ⟨hnd_p.2.2.2.1, (hdisj u3 (by simp) w3 (by simp)).symm⟩,
      (hdisj u3 (by simp) z (by simp)).symm, not_false, List.nodup_nil⟩
  exact copy_eight H v u1 x w1 w2 w3 z u3 hv1 hu1x hxw1 hw12 hw23 hw3z hu3z.symm hv3.symm hnd

/- ### Case 1: Some vertex `v` has two disjoint edges in `N(v)` -/

private lemma case_two_triangles
    (hdeg : ∀ w, H.degree w = 4) (hc4 : ¬ cycleGraph 4 ⊑ H) (h20 : Fintype.card W ≤ 20)
    {v u1 u2 u3 u4 : W}
    (hv1 : H.Adj v u1) (hv2 : H.Adj v u2) (hv3 : H.Adj v u3) (hv4 : H.Adj v u4)
    (h12 : H.Adj u1 u2) (h34 : H.Adj u3 u4)
    (h13 : u1 ≠ u3) (h14 : u1 ≠ u4) (h23 : u2 ≠ u3) (h24 : u2 ≠ u4) :
    cycleGraph 8 ⊑ H := by
  set V' := Vrem H v
  have hV15 : V'.card ≤ 15 := card_Vrem H hdeg h20 v
  have hmin : ∀ w ∈ V', 3 ≤ (N1 H V' w).card := fun w hw => card_N1_Vrem_ge_three H hc4 hdeg hw
  have hcB1 : (Bout H v u1).card = 2 := card_Bout_of_adj H hc4 hdeg hv1 hv2 h12
  have hcB3 : (Bout H v u3).card = 2 := card_Bout_of_adj H hc4 hdeg hv3 hv4 h34
  have hcB4 : (Bout H v u4).card = 2 := card_Bout_of_adj H hc4 hdeg hv4 hv3 h34.symm
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Bout H v u1).card)
  have hxV : x ∈ V' := ((mem_Bout H).mp hx).2
  have hdegx : (N1 H V' x).card = 3 := card_N1_Vrem_eq_three_of_mem_Bout H hc4 hdeg hv1 hx
  have hdisj34 : Disjoint (Bout H v u3) (Bout H v u4) :=
    Bout_disjoint H hc4 hv3 hv4 h34.ne
  have hc34 : (Bout H v u3 ∪ Bout H v u4).card = 4 := by
    rw [card_union_of_disjoint hdisj34, hcB3, hcB4]
  have hexz : ∃ z ∈ Bout H v u3 ∪ Bout H v u4, z ∉ N1 H V' x := by
    by_contra hall
    push Not at hall
    have hle := card_le_card (show Bout H v u3 ∪ Bout H v u4 ⊆ N1 H V' x from hall)
    omega
  rcases hexz with ⟨z, hz34, hzn1⟩
  -- Helper handling `z ∈ Bout v ua` when `ua ~ ub` in `N(v)`
  have haux : ∀ {ua ub : W}, H.Adj v ua → H.Adj v ub → H.Adj ua ub →
      u1 ≠ ua → u1 ≠ ub → u2 ≠ ua → u2 ≠ ub → z ∈ Bout H v ua → cycleGraph 8 ⊑ H := by
    intro ua ub hva hvb hab h1a h1b h2a h2b hza
    have hzV : z ∈ V' := ((mem_Bout H).mp hza).2
    have hxz : x ≠ z := by
      intro h; subst h
      exact Finset.disjoint_left.mp (Bout_disjoint H hc4 hv1 hva h1a) hx hza
    by_cases hzB2 : z ∈ B2 H V' x
    · have hzN2 : z ∈ N2 H V' x := by
        simp only [B2, mem_union, mem_insert] at hzB2
        rcases hzB2 with (h | h) | h
        · exact absurd h.symm hxz
        · exact absurd h hzn1
        · exact h
      rcases ((mem_N2 H).mp hzN2).2.2.2 with ⟨w1, hw1x, hw1z⟩
      have hnd_u : ([v, u2, u1, ua, ub] : List W).Nodup := by
        simp [hv2.ne, hv1.ne, hva.ne, hvb.ne, h12.symm.ne, h2a, h2b, h1a, h1b, hab.ne]
      exact c8_of_path2 H hv1 hv2 hva hvb h12 hab hnd_u hx hza (N1_subset H hw1x)
        ((mem_N1 H).mp hw1x).1 hw1z hxz
    · rcases exists_path34_of_not_mem_ball2 H hc4 hV15 hmin hxV hzV hzB2 with
        ⟨w1, w2, hw1, hw2, e1, e2, e3, hnd_p⟩ | ⟨w1, w2, w3, hw1, hw2, hw3, e1, e2, e3, e4, hnd_p⟩
      · have hnd_u : ([v, u2, u1, ua] : List W).Nodup := by
          simp [hv2.ne, hv1.ne, hva.ne, h12.symm.ne, h2a, h1a]
        exact c8_of_path3 H hv1 hv2 hva h12 hnd_u hx hza hw1 hw2 e1 e2 e3 hnd_p
      · exact c8_of_path4 H hv1 hva h1a hx hza hw1 hw2 hw3 e1 e2 e3 e4 hnd_p
  rw [mem_union] at hz34
  rcases hz34 with hz3 | hz4
  · exact haux hv3 hv4 h34 h13 h14 h23 h24 hz3
  · exact haux hv4 hv3 h34.symm h14 h13 h24 h23 hz4

/- ### Case 2: Some vertex `v` has exactly one edge in `N(v)` -/

private lemma case_one_triangle
    (hdeg : ∀ w, H.degree w = 4) (hc4 : ¬ cycleGraph 4 ⊑ H) (h20 : Fintype.card W ≤ 20)
    {v u1 u2 u3 u4 : W}
    (hv1 : H.Adj v u1) (hv2 : H.Adj v u2) (hv3 : H.Adj v u3) (hv4 : H.Adj v u4)
    (h12 : H.Adj u1 u2)
    (h13 : u1 ≠ u3) (h14 : u1 ≠ u4) (h23 : u2 ≠ u3) (h24 : u2 ≠ u4) (h34ne : u3 ≠ u4)
    (hno3 : ∀ u', H.Adj v u' → ¬ H.Adj u3 u')
    (hno4 : ∀ u', H.Adj v u' → ¬ H.Adj u4 u') :
    cycleGraph 8 ⊑ H := by
  by_contra hc8
  set V' := Vrem H v
  have hV15 : V'.card ≤ 15 := card_Vrem H hdeg h20 v
  have hmin : ∀ w ∈ V', 3 ≤ (N1 H V' w).card := fun w hw => card_N1_Vrem_ge_three H hc4 hdeg hw
  have hcB1 : (Bout H v u1).card = 2 := card_Bout_of_adj H hc4 hdeg hv1 hv2 h12
  have hcB3 : (Bout H v u3).card = 3 := card_Bout_of_no_nb H hdeg hv3 hno3
  have hcB4 : (Bout H v u4).card = 3 := card_Bout_of_no_nb H hdeg hv4 hno4
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Bout H v u1).card)
  have hxV : x ∈ V' := ((mem_Bout H).mp hx).2
  have hdegx : (N1 H V' x).card = 3 := card_N1_Vrem_eq_three_of_mem_Bout H hc4 hdeg hv1 hx
  set B34 := Bout H v u3 ∪ Bout H v u4
  have hdisj34 : Disjoint (Bout H v u3) (Bout H v u4) := Bout_disjoint H hc4 hv3 hv4 h34ne
  have hcB34 : B34.card = 6 := by
    rw [card_union_of_disjoint hdisj34, hcB3, hcB4]
  have hB34_deg3 : ∀ z ∈ B34, (N1 H V' z).card = 3 := by
    intro z hz
    rw [mem_union] at hz
    rcases hz with hz3 | hz4
    · exact card_N1_Vrem_eq_three_of_mem_Bout H hc4 hdeg hv3 hz3
    · exact card_N1_Vrem_eq_three_of_mem_Bout H hc4 hdeg hv4 hz4
  have hB34_sub_V' : B34 ⊆ V' := by
    intro z hz
    rw [mem_union] at hz
    rcases hz with hz3 | hz4
    · exact ((mem_Bout H).mp hz3).2
    · exact ((mem_Bout H).mp hz4).2
  have hx_not_B34 : x ∉ B34 := by
    rw [mem_union]; push Not
    exact ⟨Finset.disjoint_left.mp (Bout_disjoint H hc4 hv1 hv3 h13) hx,
           Finset.disjoint_left.mp (Bout_disjoint H hc4 hv1 hv4 h14) hx⟩
  -- No simple 3-path or 4-path in V' from x to B34
  have hno_p3 : ∀ z ∈ B34, ∀ w1 w2, w1 ∈ V' → w2 ∈ V' →
      H.Adj x w1 → H.Adj w1 w2 → H.Adj w2 z → ¬ ([x, w1, w2, z] : List W).Nodup := by
    intro z hz w1 w2 hw1 hw2 e1 e2 e3 hnd
    rw [mem_union] at hz
    rcases hz with hz3 | hz4
    · have hnd_u : ([v, u2, u1, u3] : List W).Nodup := by
        simp [hv2.ne, hv1.ne, hv3.ne, h12.symm.ne, h23, h13]
      exact hc8 (c8_of_path3 H hv1 hv2 hv3 h12 hnd_u hx hz3 hw1 hw2 e1 e2 e3 hnd)
    · have hnd_u : ([v, u2, u1, u4] : List W).Nodup := by
        simp [hv2.ne, hv1.ne, hv4.ne, h12.symm.ne, h24, h14]
      exact hc8 (c8_of_path3 H hv1 hv2 hv4 h12 hnd_u hx hz4 hw1 hw2 e1 e2 e3 hnd)
  have hno_p4 : ∀ z ∈ B34, ∀ w1 w2 w3, w1 ∈ V' → w2 ∈ V' → w3 ∈ V' →
      H.Adj x w1 → H.Adj w1 w2 → H.Adj w2 w3 → H.Adj w3 z →
      ¬ ([x, w1, w2, w3, z] : List W).Nodup := by
    intro z hz w1 w2 w3 hw1 hw2 hw3 e1 e2 e3 e4 hnd
    rw [mem_union] at hz
    rcases hz with hz3 | hz4
    · exact hc8 (c8_of_path4 H hv1 hv3 h13 hx hz3 hw1 hw2 hw3 e1 e2 e3 e4 hnd)
    · exact hc8 (c8_of_path4 H hv1 hv4 h14 hx hz4 hw1 hw2 hw3 e1 e2 e3 e4 hnd)
  -- Therefore B34 ⊆ B2 x
  have hB34_sub_B2 : B34 ⊆ B2 H V' x := by
    intro z hz
    by_contra hzB2
    rcases exists_path34_of_not_mem_ball2 H hc4 hV15 hmin hxV (hB34_sub_V' hz) hzB2 with
      ⟨w1, w2, hw1, hw2, e1, e2, e3, hnd⟩ | ⟨w1, w2, w3, hw1, hw2, hw3, e1, e2, e3, e4, hnd⟩
    · exact hno_p3 z hz w1 w2 hw1 hw2 e1 e2 e3 hnd
    · exact hno_p4 z hz w1 w2 w3 hw1 hw2 hw3 e1 e2 e3 e4 hnd
  set A := B34 ∩ N1 H V' x
  set Z := B34 ∩ N2 H V' x
  set U := V' \ B2 H V' x
  have hAZ_union : A ∪ Z = B34 := by
    ext z
    simp only [A, Z, mem_union, mem_inter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hz
      have hB2 := hB34_sub_B2 hz
      simp only [B2, mem_union, mem_insert] at hB2
      rcases hB2 with (rfl | h1) | h2
      · exact absurd hz hx_not_B34
      · exact Or.inl ⟨hz, h1⟩
      · exact Or.inr ⟨hz, h2⟩
  have hAZ_disj : Disjoint A Z := by
    rw [Finset.disjoint_left]
    intro z hzA hzZ
    have h1 := (mem_inter.mp hzA).2
    have h2 := (mem_inter.mp hzZ).2
    exact ((mem_N2 H).mp h2).2.2.1 ((mem_N1 H).mp h1).1
  have hcAZ : A.card + Z.card = 6 := by
    rw [← card_union_of_disjoint hAZ_disj, hAZ_union, hcB34]
  have hcA_le3 : A.card ≤ 3 := by
    calc A.card ≤ (N1 H V' x).card := card_le_card inter_subset_right
      _ = 3 := hdegx
  -- For each z ∈ Z, define G z = N1 z \ N1 x (size 2), all inside U and pairwise disjoint
  let G : W → Finset W := fun z => N1 H V' z \ N1 H V' x
  have hG_card : ∀ z ∈ Z, (G z).card = 2 := by
    intro z hz
    have hzB34 := (mem_inter.mp hz).1
    have hzN2 := (mem_inter.mp hz).2
    rcases ((mem_N2 H).mp hzN2) with ⟨_, hzx, _, y, hyx, hyz⟩
    have hinter : N1 H V' z ∩ N1 H V' x = {y} := by
      ext w
      simp only [mem_inter, mem_singleton]
      constructor
      · rintro ⟨hwz, hwx⟩
        exact common_nb_unique H hc4 hzx.symm
          ((mem_N1 H).mp hwx).1 ((mem_N1 H).mp hwz).1
          ((mem_N1 H).mp hyx).1 hyz.symm
      · rintro rfl
        exact ⟨(mem_N1 H).mpr ⟨hyz.symm, N1_subset H hyx⟩, hyx⟩
    have hs := Finset.card_sdiff_add_card_inter (N1 H V' z) (N1 H V' x)
    rw [hinter, card_singleton, hB34_deg3 z hzB34] at hs
    change (N1 H V' z \ N1 H V' x).card = 2
    omega
  have hG_sub_U : ∀ z ∈ Z, G z ⊆ U := by
    intro z hz w hw
    have hzB34 := (mem_inter.mp hz).1
    have hzN2 := (mem_inter.mp hz).2
    have hwz := (mem_sdiff.mp hw).1
    have hwn1 := (mem_sdiff.mp hw).2
    have hwV := N1_subset H hwz
    have hzw := ((mem_N1 H).mp hwz).1
    rw [mem_sdiff]
    refine ⟨hwV, ?_⟩
    simp only [B2, mem_union, mem_insert]
    rintro ((rfl | hw1) | hw2)
    · exact ((mem_N2 H).mp hzN2).2.2.1 hzw.symm
    · exact hwn1 hw1
    · rcases ((mem_N2 H).mp hw2) with ⟨_, hwx_ne, _, y, hyx, hyw⟩
      have hxy := ((mem_N1 H).mp hyx).1
      have hzx := ((mem_N2 H).mp hzN2).2.1
      have hyz_ne : y ≠ z := by
        rintro rfl; exact ((mem_N2 H).mp hzN2).2.2.1 hxy
      have hnd : ([x, y, w, z] : List W).Nodup := by
        simp [hxy.ne, hwx_ne.symm, hzx.symm, hyw.ne, hyz_ne, hzw.symm.ne]
      exact hno_p3 z hzB34 y w (N1_subset H hyx) hwV hxy hyw hzw.symm hnd
  have hG_disj : ∀ z1 ∈ Z, ∀ z2 ∈ Z, z1 ≠ z2 → Disjoint (G z1) (G z2) := by
    intro z1 hz1 z2 hz2 hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hz1B := (mem_inter.mp hz1).1
    have hz1N2 := (mem_inter.mp hz1).2
    have hz2N2 := (mem_inter.mp hz2).2
    have hwz1 := (mem_sdiff.mp hw1).1
    have hwn1 := (mem_sdiff.mp hw1).2
    have hwz2 := (mem_sdiff.mp hw2).1
    have hwV := N1_subset H hwz1
    have hz1w := ((mem_N1 H).mp hwz1).1
    have hz2w := ((mem_N1 H).mp hwz2).1
    rcases ((mem_N2 H).mp hz2N2) with ⟨hz2V, hz2x, _, y2, hy2x, hy2z2⟩
    have hxy2 := ((mem_N1 H).mp hy2x).1
    have hz1x := ((mem_N2 H).mp hz1N2).2.1
    have hxw_ne : x ≠ w := by
      rintro rfl; exact ((mem_N2 H).mp hz1N2).2.2.1 hz1w.symm
    have hy2w_ne : y2 ≠ w := by
      rintro rfl; exact hwn1 hy2x
    have hy2z1_ne : y2 ≠ z1 := by
      rintro rfl; exact ((mem_N2 H).mp hz1N2).2.2.1 hxy2
    have hnd : ([x, y2, z2, w, z1] : List W).Nodup := by
      simp [hxy2.ne, hz2x.symm, hxw_ne, hz1x.symm, hy2z2.ne, hy2w_ne, hy2z1_ne,
        hz2w.ne, hne.symm, hz1w.symm.ne]
    exact hno_p4 z1 hz1B y2 z2 w (N1_subset H hy2x) hz2V hwV hxy2 hy2z2 hz2w hz1w.symm hnd
  have hU_ge : 2 * Z.card ≤ U.card := by
    have hsub : Z.biUnion G ⊆ U := biUnion_subset.mpr hG_sub_U
    calc 2 * Z.card
        = ∑ _z ∈ Z, 2 := by rw [sum_const, smul_eq_mul]; ring
      _ = ∑ z ∈ Z, (G z).card := sum_congr rfl (fun z hz => (hG_card z hz).symm)
      _ = (Z.biUnion G).card := (card_biUnion hG_disj).symm
      _ ≤ U.card := card_le_card hsub
  have hV'_split : (B2 H V' x).card + U.card = V'.card := by
    rw [show U = V' \ B2 H V' x from rfl, card_sdiff_of_subset (B2_subset H hxV)]
    have hle := card_le_card (B2_subset H hxV)
    omega
  by_cases hA2 : A.card ≤ 2
  · have h8 := ball2_card_ge_eight H hc4 hmin hxV
    omega
  · have hA3 : A.card = 3 := by omega
    have hA_eq : A = N1 H V' x := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
    have hN1_sub_B34 : N1 H V' x ⊆ B34 := by
      rw [← hA_eq]; exact inter_subset_left
    -- Show N1 x is independent!
    have hind : ∀ y1 ∈ N1 H V' x, ∀ y2 ∈ N1 H V' x, ¬ H.Adj y1 y2 := by
      intro y1 hy1 y2 hy2 hy12
      have hrem : ((N1 H V' x).erase y1 |>.erase y2).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hy12.symm.ne, hy2⟩),
          card_erase_of_mem hy1, hdegx]
      rw [Finset.card_eq_one] at hrem
      rcases hrem with ⟨y3, hy3_eq⟩
      have hy3_mem : y3 ∈ ((N1 H V' x).erase y1).erase y2 := by rw [hy3_eq]; simp
      have hy32 : y3 ≠ y2 := (mem_erase.mp hy3_mem).1
      have hy31 : y3 ≠ y1 := (mem_erase.mp (mem_erase.mp hy3_mem).2).1
      have hy3 : y3 ∈ N1 H V' x := (mem_erase.mp (mem_erase.mp hy3_mem).2).2
      have hN1_eq : N1 H V' x = {y1, y2, y3} := by
        ext w
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hw
          by_cases h1 : w = y1
          · exact Or.inl h1
          · by_cases h2 : w = y2
            · exact Or.inr (Or.inl h2)
            · right; right
              have : w ∈ ((N1 H V' x).erase y1).erase y2 :=
                mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hw⟩⟩
              rw [hy3_eq, mem_singleton] at this
              exact this
        · rintro (rfl | rfl | rfl) <;> assumption
      -- Every z ∈ Z must be adjacent to y3 (cannot be adjacent to y1 or y2)
      have hZ_sub : Z ⊆ N1 H V' y3 := by
        intro z hz
        have hzB34 := (mem_inter.mp hz).1
        have hzN2 := (mem_inter.mp hz).2
        rcases ((mem_N2 H).mp hzN2) with ⟨hzV, hzx, hnxz, y, hyx, hyz⟩
        rw [hN1_eq] at hyx
        simp only [mem_insert, mem_singleton] at hyx
        rcases hyx with hy | hy | hy
        · -- y = y1 -> 3-path [x, y2, y1, z]
          rw [hy] at hyz
          have hxy2 := ((mem_N1 H).mp hy2).1
          have hy2z_ne : y2 ≠ z := by rintro rfl; exact hnxz hxy2
          have hnd : ([x, y2, y1, z] : List W).Nodup := by
            simp [hxy2.ne, ((mem_N1 H).mp hy1).1.ne, hzx.symm, hy12.symm.ne, hy2z_ne, hyz.ne]
          exact absurd hnd (hno_p3 z hzB34 y2 y1 (N1_subset H hy2) (N1_subset H hy1)
            hxy2 hy12.symm hyz)
        · -- y = y2 -> 3-path [x, y1, y2, z]
          rw [hy] at hyz
          have hxy1 := ((mem_N1 H).mp hy1).1
          have hy1z_ne : y1 ≠ z := by rintro rfl; exact hnxz hxy1
          have hnd : ([x, y1, y2, z] : List W).Nodup := by
            simp [hxy1.ne, ((mem_N1 H).mp hy2).1.ne, hzx.symm, hy12.ne, hy1z_ne, hyz.ne]
          exact absurd hnd (hno_p3 z hzB34 y1 y2 (N1_subset H hy1) (N1_subset H hy2)
            hxy1 hy12 hyz)
        · rw [hy] at hyz; exact (mem_N1 H).mpr ⟨hyz, hzV⟩
      have hx_in : x ∈ N1 H V' y3 := (mem_N1 H).mpr ⟨((mem_N1 H).mp hy3).1.symm, hxV⟩
      have hx_notZ : x ∉ Z := fun h => ((mem_N2 H).mp (mem_inter.mp h).2).2.1 rfl
      have hsub4 : insert x Z ⊆ N1 H V' y3 := insert_subset hx_in hZ_sub
      have hc4' : 4 ≤ (N1 H V' y3).card := by
        have := card_le_card hsub4
        rw [card_insert_of_notMem hx_notZ] at this
        omega
      have hc3' : (N1 H V' y3).card = 3 := hB34_deg3 y3 (hN1_sub_B34 hy3)
      omega
    have h10 := (ball2_card_ge_ten_of_indep H hc4 hmin hxV hind).2
    omega

/- ### Case 3: `H` is triangle-free -/

private lemma case_triangle_free
    (hdeg : ∀ w, H.degree w = 4) (hc4 : ¬ cycleGraph 4 ⊑ H)
    (h13 : 13 ≤ Fintype.card W) (h20 : Fintype.card W ≤ 20)
    (htf : ∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) :
    cycleGraph 8 ⊑ H := by
  by_contra hc8
  have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  -- Extract the 4 distinct neighbors of v
  have hNv4 : (H.neighborFinset v).card = 4 := by
    rw [card_neighborFinset_eq_degree, hdeg v]
  obtain ⟨u1, hu1_mem⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset v).card)
  have h3_card : ((H.neighborFinset v).erase u1).card = 3 := by
    rw [card_erase_of_mem hu1_mem, hNv4]
  rw [Finset.card_eq_three] at h3_card
  rcases h3_card with ⟨u2, u3, u4, h23, h24, h34, h3_eq⟩
  have hu2_er : u2 ∈ (H.neighborFinset v).erase u1 := by rw [h3_eq]; simp
  have hu3_er : u3 ∈ (H.neighborFinset v).erase u1 := by rw [h3_eq]; simp
  have hu4_er : u4 ∈ (H.neighborFinset v).erase u1 := by rw [h3_eq]; simp
  have h12 : u1 ≠ u2 := (mem_erase.mp hu2_er).1.symm
  have h13_ne : u1 ≠ u3 := (mem_erase.mp hu3_er).1.symm
  have h14 : u1 ≠ u4 := (mem_erase.mp hu4_er).1.symm
  have hv1 : H.Adj v u1 := (mem_neighborFinset H v u1).mp hu1_mem
  have hv2 : H.Adj v u2 := (mem_neighborFinset H v u2).mp (mem_erase.mp hu2_er).2
  have hv3 : H.Adj v u3 := (mem_neighborFinset H v u3).mp (mem_erase.mp hu3_er).2
  have hv4 : H.Adj v u4 := (mem_neighborFinset H v u4).mp (mem_erase.mp hu4_er).2
  set V' := Vrem H v
  have hV15 : V'.card ≤ 15 := card_Vrem H hdeg h20 v
  have hmin : ∀ w ∈ V', 3 ≤ (N1 H V' w).card := fun w hw => card_N1_Vrem_ge_three H hc4 hdeg hw
  have hno_nb : ∀ u, H.Adj v u → ∀ u', H.Adj v u' → ¬ H.Adj u u' :=
    fun u hvu u' hvu' huu' => htf v u u' hvu huu' hvu'.symm
  have hcB1 : (Bout H v u1).card = 3 := card_Bout_of_no_nb H hdeg hv1 (hno_nb u1 hv1)
  have hcB2 : (Bout H v u2).card = 3 := card_Bout_of_no_nb H hdeg hv2 (hno_nb u2 hv2)
  have hcB3 : (Bout H v u3).card = 3 := card_Bout_of_no_nb H hdeg hv3 (hno_nb u3 hv3)
  have hcB4 : (Bout H v u4).card = 3 := card_Bout_of_no_nb H hdeg hv4 (hno_nb u4 hv4)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (Bout H v u1).card)
  have hxV : x ∈ V' := ((mem_Bout H).mp hx).2
  set Bstar := Bout H v u2 ∪ Bout H v u3 ∪ Bout H v u4
  have hdisj23 := Bout_disjoint H hc4 hv2 hv3 h23
  have hdisj24 := Bout_disjoint H hc4 hv2 hv4 h24
  have hdisj34 := Bout_disjoint H hc4 hv3 hv4 h34
  have hcBstar : Bstar.card = 9 := by
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj24, hdisj34⟩),
      card_union_of_disjoint hdisj23, hcB2, hcB3, hcB4]
  have hBstar_sub_V' : Bstar ⊆ V' := by
    intro z hz
    simp only [Bstar, mem_union] at hz
    rcases hz with (hz2 | hz3) | hz4
    · exact ((mem_Bout H).mp hz2).2
    · exact ((mem_Bout H).mp hz3).2
    · exact ((mem_Bout H).mp hz4).2
  have hx_not_Bstar : x ∉ Bstar := by
    simp only [Bstar, mem_union]; push Not
    exact ⟨⟨Finset.disjoint_left.mp (Bout_disjoint H hc4 hv1 hv2 h12) hx,
            Finset.disjoint_left.mp (Bout_disjoint H hc4 hv1 hv3 h13_ne) hx⟩,
           Finset.disjoint_left.mp (Bout_disjoint H hc4 hv1 hv4 h14) hx⟩
  set S := V' \ insert x Bstar
  have hcS_le5 : S.card ≤ 5 := by
    rw [show S = V' \ insert x Bstar from rfl,
      card_sdiff_of_subset (insert_subset hxV hBstar_sub_V'),
      card_insert_of_notMem hx_not_Bstar, hcBstar]
    omega
  -- Any simple 4-path in V' starting at x must end in S
  have hpath4_in_S : ∀ w1 w2 w3 q, w1 ∈ V' → w2 ∈ V' → w3 ∈ V' → q ∈ V' →
      H.Adj x w1 → H.Adj w1 w2 → H.Adj w2 w3 → H.Adj w3 q →
      ([x, w1, w2, w3, q] : List W).Nodup → q ∈ S := by
    intro w1 w2 w3 q hw1 hw2 hw3 hq e1 e2 e3 e4 hnd
    rw [mem_sdiff]
    refine ⟨hq, ?_⟩
    rw [mem_insert]
    rintro (rfl | hqB)
    · simp at hnd
    · simp only [Bstar, mem_union] at hqB
      rcases hqB with (hq2 | hq3) | hq4
      · exact hc8 (c8_of_path4 H hv1 hv2 h12 hx hq2 hw1 hw2 hw3 e1 e2 e3 e4 hnd)
      · exact hc8 (c8_of_path4 H hv1 hv3 h13_ne hx hq3 hw1 hw2 hw3 e1 e2 e3 e4 hnd)
      · exact hc8 (c8_of_path4 H hv1 hv4 h14 hx hq4 hw1 hw2 hw3 e1 e2 e3 e4 hnd)
  -- Since H is triangle-free, N1 x is independent, so |N2 x| ≥ 6 and |B2 x| ≥ 10
  have hind : ∀ y1 ∈ N1 H V' x, ∀ y2 ∈ N1 H V' x, ¬ H.Adj y1 y2 := by
    intro y1 hy1 y2 hy2 hy12
    exact htf x y1 y2 ((mem_N1 H).mp hy1).1 hy12 ((mem_N1 H).mp hy2).1.symm
  have ⟨hN2_ge6, hB2_ge10⟩ := ball2_card_ge_ten_of_indep H hc4 hmin hxV hind
  -- Pick z ∈ N2 x \ S (so z ∈ Bstar, deg_{V'}(z) = 3)
  have hexz : ∃ z ∈ N2 H V' x, z ∉ S := by
    by_contra hall
    push Not at hall
    have := card_le_card (show N2 H V' x ⊆ S from hall)
    omega
  rcases hexz with ⟨z, hzN2, hz_notS⟩
  rcases ((mem_N2 H).mp hzN2) with ⟨hzV, hzx, hnxz, y1, hy1x, hy1z⟩
  have hzBstar : z ∈ Bstar := by
    rw [mem_sdiff, mem_insert] at hz_notS
    push Not at hz_notS
    rcases hz_notS hzV with rfl | h
    · exact absurd rfl hzx
    · exact h
  have hdegz : (N1 H V' z).card = 3 := by
    simp only [Bstar, mem_union] at hzBstar
    rcases hzBstar with (hz2 | hz3) | hz4
    · exact card_N1_Vrem_eq_three_of_mem_Bout H hc4 hdeg hv2 hz2
    · exact card_N1_Vrem_eq_three_of_mem_Bout H hc4 hdeg hv3 hz3
    · exact card_N1_Vrem_eq_three_of_mem_Bout H hc4 hdeg hv4 hz4
  -- Extract the other 2 neighbors w1, w2 of z in V'
  have hy1z_mem : y1 ∈ N1 H V' z := (mem_N1 H).mpr ⟨hy1z.symm, N1_subset H hy1x⟩
  have her2 : ((N1 H V' z).erase y1).card = 2 := by
    rw [card_erase_of_mem hy1z_mem, hdegz]
  rw [Finset.card_eq_two] at her2
  rcases her2 with ⟨w1, w2, hw12_ne, her_eq⟩
  have hw1_er : w1 ∈ (N1 H V' z).erase y1 := by rw [her_eq]; simp
  have hw2_er : w2 ∈ (N1 H V' z).erase y1 := by rw [her_eq]; simp
  have hw1y1_ne : w1 ≠ y1 := (mem_erase.mp hw1_er).1
  have hw2y1_ne : w2 ≠ y1 := (mem_erase.mp hw2_er).1
  have hw1z_mem : w1 ∈ N1 H V' z := (mem_erase.mp hw1_er).2
  have hw2z_mem : w2 ∈ N1 H V' z := (mem_erase.mp hw2_er).2
  have hzw1 : H.Adj z w1 := ((mem_N1 H).mp hw1z_mem).1
  have hzw2 : H.Adj z w2 := ((mem_N1 H).mp hw2z_mem).1
  have hw1V : w1 ∈ V' := N1_subset H hw1z_mem
  have hw2V : w2 ∈ V' := N1_subset H hw2z_mem
  have hxy1 : H.Adj x y1 := ((mem_N1 H).mp hy1x).1
  have hw1x_ne : w1 ≠ x := by rintro rfl; exact hnxz hzw1.symm
  have hw2x_ne : w2 ≠ x := by rintro rfl; exact hnxz hzw2.symm
  have hw1_notN1 : w1 ∉ N1 H V' x := fun h =>
    hw1y1_ne (common_nb_unique H hc4 hzx.symm ((mem_N1 H).mp h).1 hzw1 hxy1 hy1z.symm)
  have hw2_notN1 : w2 ∉ N1 H V' x := fun h =>
    hw2y1_ne (common_nb_unique H hc4 hzx.symm ((mem_N1 H).mp h).1 hzw2 hxy1 hy1z.symm)
  have hnw12 : ¬ H.Adj w1 w2 := fun h => htf z w1 w2 hzw1 h hzw2.symm
  have hny1w1 : ¬ H.Adj y1 w1 := fun h => htf z y1 w1 hy1z.symm h hzw1.symm
  have hny1w2 : ¬ H.Adj y1 w2 := fun h => htf z y1 w2 hy1z.symm h hzw2.symm
  set Q1 := (N1 H V' w1).erase z
  set Q2 := (N1 H V' w2).erase z
  have hQ1_ge2 : 2 ≤ Q1.card := by
    have hz_in : z ∈ N1 H V' w1 := (mem_N1 H).mpr ⟨hzw1.symm, hzV⟩
    rw [show Q1 = (N1 H V' w1).erase z from rfl, card_erase_of_mem hz_in]
    have := hmin w1 hw1V; omega
  have hQ2_ge2 : 2 ≤ Q2.card := by
    have hz_in : z ∈ N1 H V' w2 := (mem_N1 H).mpr ⟨hzw2.symm, hzV⟩
    rw [show Q2 = (N1 H V' w2).erase z from rfl, card_erase_of_mem hz_in]
    have := hmin w2 hw2V; omega
  -- 5a: Q1 ⊆ S and Q2 ⊆ S
  have hQ1_sub_S : Q1 ⊆ S := by
    intro q hq
    have hqz : q ≠ z := (mem_erase.mp hq).1
    have hqw1_mem := (mem_erase.mp hq).2
    have hw1q := ((mem_N1 H).mp hqw1_mem).1
    have hqV := N1_subset H hqw1_mem
    have hxq : x ≠ q := by
      rintro rfl; exact hw1_notN1 ((mem_N1 H).mpr ⟨hw1q.symm, hw1V⟩)
    have hy1q : y1 ≠ q := by
      rintro rfl; exact hny1w1 hw1q.symm
    have hnd : ([x, y1, z, w1, q] : List W).Nodup := by
      simp [hxy1.ne, hzx.symm, hw1x_ne.symm, hxq, hy1z.ne, hw1y1_ne.symm, hy1q,
        hzw1.ne, hqz.symm, hw1q.ne]
    exact hpath4_in_S y1 z w1 q (N1_subset H hy1x) hzV hw1V hqV hxy1 hy1z hzw1 hw1q hnd
  have hQ2_sub_S : Q2 ⊆ S := by
    intro q hq
    have hqz : q ≠ z := (mem_erase.mp hq).1
    have hqw2_mem := (mem_erase.mp hq).2
    have hw2q := ((mem_N1 H).mp hqw2_mem).1
    have hqV := N1_subset H hqw2_mem
    have hxq : x ≠ q := by
      rintro rfl; exact hw2_notN1 ((mem_N1 H).mpr ⟨hw2q.symm, hw2V⟩)
    have hy1q : y1 ≠ q := by
      rintro rfl; exact hny1w2 hw2q.symm
    have hnd : ([x, y1, z, w2, q] : List W).Nodup := by
      simp [hxy1.ne, hzx.symm, hw2x_ne.symm, hxq, hy1z.ne, hw2y1_ne.symm, hy1q,
        hzw2.ne, hqz.symm, hw2q.ne]
    exact hpath4_in_S y1 z w2 q (N1_subset H hy1x) hzV hw2V hqV hxy1 hy1z hzw2 hw2q hnd
  -- 5b: Disjoint Q1 Q2, so |Q1 ∪ Q2| ≥ 4
  have hQ_disj : Disjoint Q1 Q2 := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have hqz : q ≠ z := (mem_erase.mp hq1).1
    have hw1q := ((mem_N1 H).mp (mem_erase.mp hq1).2).1
    have hw2q := ((mem_N1 H).mp (mem_erase.mp hq2).2).1
    exact hqz (common_nb_unique H hc4 hw12_ne hw1q hw2q hzw1.symm hzw2.symm)
  have hQ12_ge4 : 4 ≤ (Q1 ∪ Q2).card := by
    rw [card_union_of_disjoint hQ_disj]; omega
  -- 5c: Neither w1 nor w2 lies in N2 x
  have hnot_N2 : ∀ {wa wb : W},
      wa ∈ V' → wb ∈ V' → H.Adj z wa → H.Adj z wb →
      wa ≠ wb → wa ≠ x → wb ≠ x → wa ≠ y1 → wb ≠ y1 →
      wb ∉ N1 H V' x → ¬ H.Adj y1 wa → ¬ H.Adj y1 wb → ¬ H.Adj wa wb →
      ∀ (Qa Qb : Finset W), Qa ⊆ S → Qb ⊆ S → 4 ≤ (Qa ∪ Qb).card →
      (∀ q ∈ Qa, H.Adj wa q) → (∀ q ∈ Qb, H.Adj wb q) → wa ∉ N2 H V' x := by
    intro wa wb hwaV hwbV hzwa hzwb hab hax hbx hay1 hby1 hbn1 hny1a hny1b hnab
      Qa Qb hQaS hQbS hQ4 hQa_adj hQb_adj hwaN2
    rcases ((mem_N2 H).mp hwaN2).2.2.2 with ⟨y2, hy2x, hy2a⟩
    have hxy2 := ((mem_N1 H).mp hy2x).1
    have hy2y1 : y2 ≠ y1 := by rintro rfl; exact hny1a hy2a
    have hy2z : y2 ≠ z := by rintro rfl; exact hnxz hxy2
    have hy2b : y2 ≠ wb := by rintro rfl; exact hbn1 hy2x
    have hy1_in_S : y1 ∈ S := by
      have hnd : ([x, y2, wa, z, y1] : List W).Nodup := by
        simp [hxy2.ne, hax.symm, hzx.symm, hxy1.ne, hy2a.ne, hy2z, hy2y1,
          hzwa.symm.ne, hay1, hy1z.symm.ne]
      exact hpath4_in_S y2 wa z y1 (N1_subset H hy2x) hwaV hzV (N1_subset H hy1x)
        hxy2 hy2a hzwa.symm hy1z.symm hnd
    have hwb_in_S : wb ∈ S := by
      have hnd : ([x, y2, wa, z, wb] : List W).Nodup := by
        simp [hxy2.ne, hax.symm, hzx.symm, hbx.symm, hy2a.ne, hy2z, hy2b,
          hzwa.symm.ne, hab, hzwb.ne]
      exact hpath4_in_S y2 wa z wb (N1_subset H hy2x) hwaV hzV hwbV
        hxy2 hy2a hzwa.symm hzwb hnd
    have hy1_notQ : y1 ∉ Qa ∪ Qb := by
      rw [mem_union]; push Not
      exact ⟨fun h => hny1a (hQa_adj y1 h).symm, fun h => hny1b (hQb_adj y1 h).symm⟩
    have hwb_notQ : wb ∉ Qa ∪ Qb := by
      rw [mem_union]; push Not
      exact ⟨fun h => hnab (hQa_adj wb h), fun h => H.loopless.irrefl wb (hQb_adj wb h)⟩
    have hsub6 : insert y1 (insert wb (Qa ∪ Qb)) ⊆ S :=
      insert_subset hy1_in_S (insert_subset hwb_in_S (union_subset hQaS hQbS))
    have hc6 := card_le_card hsub6
    rw [card_insert_of_notMem (by simp [hby1.symm, hy1_notQ]),
      card_insert_of_notMem hwb_notQ] at hc6
    omega
  have hw1_notN2 : w1 ∉ N2 H V' x :=
    hnot_N2 hw1V hw2V hzw1 hzw2 hw12_ne hw1x_ne hw2x_ne hw1y1_ne hw2y1_ne
      hw2_notN1 hny1w1 hny1w2 hnw12 Q1 Q2 hQ1_sub_S hQ2_sub_S hQ12_ge4
      (fun q hq => ((mem_N1 H).mp (mem_erase.mp hq).2).1)
      (fun q hq => ((mem_N1 H).mp (mem_erase.mp hq).2).1)
  have hw2_notN2 : w2 ∉ N2 H V' x :=
    hnot_N2 hw2V hw1V hzw2 hzw1 hw12_ne.symm hw2x_ne hw1x_ne hw2y1_ne hw1y1_ne
      hw1_notN1 hny1w2 hny1w1 (fun h => hnw12 h.symm) Q2 Q1 hQ2_sub_S hQ1_sub_S
      (by rw [union_comm]; exact hQ12_ge4)
      (fun q hq => ((mem_N1 H).mp (mem_erase.mp hq).2).1)
      (fun q hq => ((mem_N1 H).mp (mem_erase.mp hq).2).1)
  -- 5d & 5e: w1, w2, Q1, Q2 all lie in U = V' \ B2 x, giving |U| ≥ 6
  set U := V' \ B2 H V' x
  have hw1_in_U : w1 ∈ U := by
    rw [mem_sdiff]; refine ⟨hw1V, ?_⟩
    simp only [B2, mem_union, mem_insert]
    rintro ((h | h) | h)
    · exact hw1x_ne h
    · exact hw1_notN1 h
    · exact hw1_notN2 h
  have hw2_in_U : w2 ∈ U := by
    rw [mem_sdiff]; refine ⟨hw2V, ?_⟩
    simp only [B2, mem_union, mem_insert]
    rintro ((h | h) | h)
    · exact hw2x_ne h
    · exact hw2_notN1 h
    · exact hw2_notN2 h
  have hQ_sub_U : ∀ {wa : W}, wa ∈ V' → H.Adj z wa → wa ≠ x → wa ∉ N1 H V' x →
      wa ∉ N2 H V' x → (N1 H V' wa).erase z ⊆ U := by
    intro wa hwaV hzwa hwax hwan1 hwan2 q hq
    have hqz : q ≠ z := (mem_erase.mp hq).1
    have hqwa_mem := (mem_erase.mp hq).2
    have hwaq := ((mem_N1 H).mp hqwa_mem).1
    have hqV := N1_subset H hqwa_mem
    rw [mem_sdiff]; refine ⟨hqV, ?_⟩
    simp only [B2, mem_union, mem_insert]
    rintro ((rfl | hqn1) | hqn2)
    · exact hwan1 ((mem_N1 H).mpr ⟨hwaq.symm, hwaV⟩)
    · exact hwan2 ((mem_N2 H).mpr ⟨hwaV, hwax, fun h => hwan1 ((mem_N1 H).mpr ⟨h, hwaV⟩),
        q, hqn1, hwaq.symm⟩)
    · rcases ((mem_N2 H).mp hqn2) with ⟨_, hqx, _, y, hyx, hyq⟩
      have hxy := ((mem_N1 H).mp hyx).1
      have hywa : y ≠ wa := by rintro rfl; exact hwan1 hyx
      have hyz : y ≠ z := by rintro rfl; exact hnxz hxy
      have hnd : ([x, y, q, wa, z] : List W).Nodup := by
        simp [hxy.ne, hqx.symm, hwax.symm, hzx.symm, hyq.ne, hywa, hyz,
          hwaq.symm.ne, hqz, hzwa.symm.ne]
      exact hz_notS (hpath4_in_S y q wa z (N1_subset H hyx) hqV hwaV hzV
        hxy hyq hwaq.symm hzwa.symm hnd)
  have hQ1_sub_U : Q1 ⊆ U := hQ_sub_U hw1V hzw1 hw1x_ne hw1_notN1 hw1_notN2
  have hQ2_sub_U : Q2 ⊆ U := hQ_sub_U hw2V hzw2 hw2x_ne hw2_notN1 hw2_notN2
  have hw1_notQ : w1 ∉ Q1 ∪ Q2 := by
    rw [mem_union]; push Not
    exact ⟨fun h => H.loopless.irrefl w1 ((mem_N1 H).mp (mem_erase.mp h).2).1,
           fun h => hnw12 ((mem_N1 H).mp (mem_erase.mp h).2).1.symm⟩
  have hw2_notQ : w2 ∉ Q1 ∪ Q2 := by
    rw [mem_union]; push Not
    exact ⟨fun h => hnw12 ((mem_N1 H).mp (mem_erase.mp h).2).1,
           fun h => H.loopless.irrefl w2 ((mem_N1 H).mp (mem_erase.mp h).2).1⟩
  have hU_ge6 : 6 ≤ U.card := by
    have hsub := insert_subset hw1_in_U (insert_subset hw2_in_U (union_subset hQ1_sub_U hQ2_sub_U))
    have hle := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hw12_ne, hw1_notQ]),
      card_insert_of_notMem hw2_notQ] at hle
    omega
  have hV'_split : (B2 H V' x).card + U.card = V'.card := by
    rw [show U = V' \ B2 H V' x from rfl, card_sdiff_of_subset (B2_subset H hxV)]
    have := card_le_card (B2_subset H hxV)
    omega
  omega

end GraphSetup

end OMA.Proof_Erdos64_erdos_64_R4_H1_R1_H1_R1_H1

open SimpleGraph Finset OMA.Proof_Erdos64_erdos_64_R4_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 := by
  intro W H _ _ _hc hdeg hc4 h13 h20
  classical
  by_cases htf : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a
  · exact case_triangle_free H hdeg hc4 h13 h20 htf
  · push Not at htf
    rcases htf with ⟨v, u1, u2, hv1, h12, hu2v⟩
    have hv2 : H.Adj v u2 := hu2v.symm
    have hu1_mem : u1 ∈ H.neighborFinset v := (mem_neighborFinset H v u1).mpr hv1
    have hu2_mem : u2 ∈ (H.neighborFinset v).erase u1 :=
      mem_erase.mpr ⟨h12.symm.ne, (mem_neighborFinset H v u2).mpr hv2⟩
    have hrem2 : (((H.neighborFinset v).erase u1).erase u2).card = 2 := by
      rw [card_erase_of_mem hu2_mem, card_erase_of_mem hu1_mem,
        card_neighborFinset_eq_degree, hdeg v]
    rw [Finset.card_eq_two] at hrem2
    rcases hrem2 with ⟨u3, u4, h34ne, hrem_eq⟩
    have hu3_er : u3 ∈ ((H.neighborFinset v).erase u1).erase u2 := by rw [hrem_eq]; simp
    have hu4_er : u4 ∈ ((H.neighborFinset v).erase u1).erase u2 := by rw [hrem_eq]; simp
    have h23 : u2 ≠ u3 := (mem_erase.mp hu3_er).1.symm
    have h24 : u2 ≠ u4 := (mem_erase.mp hu4_er).1.symm
    have h13_ne : u1 ≠ u3 := (mem_erase.mp (mem_erase.mp hu3_er).2).1.symm
    have h14 : u1 ≠ u4 := (mem_erase.mp (mem_erase.mp hu4_er).2).1.symm
    have hv3 : H.Adj v u3 := (mem_neighborFinset H v u3).mp (mem_erase.mp (mem_erase.mp hu3_er).2).2
    have hv4 : H.Adj v u4 := (mem_neighborFinset H v u4).mp (mem_erase.mp (mem_erase.mp hu4_er).2).2
    by_cases h34 : H.Adj u3 u4
    · exact case_two_triangles H hdeg hc4 h20 hv1 hv2 hv3 hv4 h12 h34 h13_ne h14 h23 h24
    · have hNv_eq : H.neighborFinset v = {u1, u2, u3, u4} := by
        ext w
        simp only [mem_insert, mem_singleton]
        constructor
        · intro hw
          by_cases h1 : w = u1
          · exact Or.inl h1
          · by_cases h2 : w = u2
            · exact Or.inr (Or.inl h2)
            · right; right
              have : w ∈ ((H.neighborFinset v).erase u1).erase u2 :=
                mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, hw⟩⟩
              rw [hrem_eq, mem_insert, mem_singleton] at this
              exact this
        · rintro (h | h | h | h)
          · rw [h]; exact (mem_neighborFinset H v u1).mpr hv1
          · rw [h]; exact (mem_neighborFinset H v u2).mpr hv2
          · rw [h]; exact (mem_neighborFinset H v u3).mpr hv3
          · rw [h]; exact (mem_neighborFinset H v u4).mpr hv4
      have hno13 : ¬ H.Adj u3 u1 := fun h =>
        h23 (common_nb_unique H hc4 hv1.ne hv2 h12 hv3 h.symm)
      have hno23 : ¬ H.Adj u3 u2 := fun h =>
        h13_ne (common_nb_unique H hc4 hv2.ne hv1 h12.symm hv3 h.symm)
      have hno14 : ¬ H.Adj u4 u1 := fun h =>
        h24 (common_nb_unique H hc4 hv1.ne hv2 h12 hv4 h.symm)
      have hno24 : ¬ H.Adj u4 u2 := fun h =>
        h14 (common_nb_unique H hc4 hv2.ne hv1 h12.symm hv4 h.symm)
      have hno3 : ∀ u', H.Adj v u' → ¬ H.Adj u3 u' := by
        intro u' hvu' h3u'
        have hu'm : u' ∈ H.neighborFinset v := (mem_neighborFinset H v u').mpr hvu'
        rw [hNv_eq] at hu'm
        simp only [mem_insert, mem_singleton] at hu'm
        rcases hu'm with hu' | hu' | hu' | hu'
        · rw [hu'] at h3u'; exact hno13 h3u'
        · rw [hu'] at h3u'; exact hno23 h3u'
        · rw [hu'] at h3u'; exact H.loopless.irrefl u3 h3u'
        · rw [hu'] at h3u'; exact h34 h3u'
      have hno4 : ∀ u', H.Adj v u' → ¬ H.Adj u4 u' := by
        intro u' hvu' h4u'
        have hu'm : u' ∈ H.neighborFinset v := (mem_neighborFinset H v u').mpr hvu'
        rw [hNv_eq] at hu'm
        simp only [mem_insert, mem_singleton] at hu'm
        rcases hu'm with hu' | hu' | hu' | hu'
        · rw [hu'] at h4u'; exact hno14 h4u'
        · rw [hu'] at h4u'; exact hno24 h4u'
        · rw [hu'] at h4u'; exact h34 h4u'.symm
        · rw [hu'] at h4u'; exact H.loopless.irrefl u4 h4u'
      exact case_one_triangle H hdeg hc4 h20 hv1 hv2 hv3 hv4 h12
        h13_ne h14 h23 h24 h34ne hno3 hno4
