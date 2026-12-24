import OMAReductions.R_oeis_a094087_R1_H1_R1

/-!
Credit: @billylubanski with Codex. Based on @Hiphex's row bound and defect
propagation. The shadow and hole lemmas are reused from our receipt 128173.

Improved unconditional bound for a dominating set of the (5r+1)-square torus:
write S = |D| - mr. Then 13S >= 5m, with no congruence assumption on m.

For each axis we prove horizontal shadow loss H >= 2m - 4S. Let b be row
size minus r and p,n its positive and negative parts. The nonnegative
row penalty d_i = p_(i-1)+p_i+p_(i+1)-1-3n_i sums to 3S-m.
Each positive row needs two units per unit of p. A nonpositive row
sends its d+n to the nearest positive in either direction within two
steps, skipping over at most one nonpositive row. A clean side forces
at least one loss. Two clean sides force at least two: a lone horizontal
overlap would force two additional vertical overlaps three cells away.
Finally H and its transpose sum to at most 5|D|-m^2. This leaves binary
isolated high lines and irregular profiles above the stronger threshold.
-/

namespace BreakCost
open Finset

private def sh {m : ℕ} [NeZero m] (S : Finset (ZMod m)) : Finset (ZMod m) :=
  univ.filter fun j => j ∈ S ∨ j - 1 ∈ S ∨ j + 1 ∈ S

private def row {m : ℕ} [NeZero m] (D : Finset (ZMod m × ZMod m)) (i : ZMod m) :=
  univ.filter fun j => (i,j) ∈ D

private theorem axis_count {m : ℕ} [NeZero m] (S : Finset (ZMod m)) :
    (∑ j : ZMod m, if j ∈ S then (1 : ℤ) else 0) = S.card := by
  rw [← sum_filter]
  simp

theorem row_sum {m : ℕ} [NeZero m] (D : Finset (ZMod m × ZMod m)) :
    (∑ i, ((row D i).card : ℤ)) = D.card := by
  calc
    _ = ∑ i : ZMod m, ∑ j : ZMod m, if (i,j) ∈ D then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [← sum_filter]
      simp [row]
    _ = ∑ p : ZMod m × ZMod m, if p ∈ D then (1 : ℤ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = _ := by rw [← sum_filter]; simp

theorem axes {m : ℕ} [NeZero m] (D : Finset (ZMod m × ZMod m))
    (h : ∀ i j, j ∈ sh (row D i) ∨ i ∈ sh (row (D.image Prod.swap) j)) :
    (m:ℤ)^2 + D.card ≤ (∑ i, ((sh (row D i)).card : ℤ)) +
      ∑ i, ((sh (row (D.image Prod.swap) i)).card : ℤ) := by
  have cell (i j : ZMod m) :
      1 + (if j ∈ row D i then (1 : ℤ) else 0) ≤
        (if j ∈ sh (row D i) then (1 : ℤ) else 0) +
        (if i ∈ sh (row (D.image Prod.swap) j) then (1 : ℤ) else 0) := by
    by_cases hj : j ∈ row D i
    · have ha : j ∈ sh (row D i) := mem_filter.mpr ⟨mem_univ _, Or.inl hj⟩
      have hb : i ∈ sh (row (D.image Prod.swap) j) := by
        have hij : (i,j) ∈ D := (mem_filter.mp hj).2
        exact mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mpr
          ⟨mem_univ _, mem_image.mpr ⟨(i,j), hij, rfl⟩⟩)⟩
      simp [hj, ha, hb]
    · rw [if_neg hj]
      rcases h i j with hi | hi
      · rw [if_pos hi]; split <;> decide
      · rw [if_pos hi]; split <;> decide
  have H := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => cell i j
  simp only [sum_add_distrib, axis_count, row_sum] at H
  rw [sum_comm (f := fun i j => if i ∈ sh (row (D.image Prod.swap) j) then (1 : ℤ) else 0)] at H
  simpa [axis_count, ZMod.card, sq] using H


variable {m : ℕ} [NeZero m]

private def mark (S : Finset (ZMod m)) (j : ZMod m) : ℤ := if j ∈ S then 1 else 0
private def tri (S : Finset (ZMod m)) (j : ZMod m) : ℤ :=
  mark S j + mark S (j-1) + mark S (j+1)

private theorem sumMark (S : Finset (ZMod m)) : ∑ j, mark S j = (S.card : ℤ) := by
  simp [mark]

private theorem sumTri (S : Finset (ZMod m)) : ∑ j, tri S j = 3 * (S.card : ℤ) := by
  let e : ZMod m ≃ ZMod m := ⟨fun i => i+1, fun i => i-1,
    fun i => add_sub_cancel_right i 1, fun i => sub_add_cancel i 1⟩
  change (∑ j, (mark S j + mark S (e.symm j) + mark S (e j))) = _
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp e.symm, Equiv.sum_comp e, sumMark]
  ring

private theorem shPoint (B : Finset (ZMod m)) (j : ZMod m) :
    mark (sh B) j ≤ tri B j := by
  simp only [tri, mark, sh, mem_filter, mem_univ, true_and]
  split_ifs <;> first | omega | tauto

theorem sh_le (B : Finset (ZMod m)) : (sh B).card ≤ 3 * B.card := by
  have hh := sum_le_sum (s := univ) (fun j _ => shPoint B j)
  rw [sumMark, sumTri] at hh
  exact_mod_cast hh

private theorem holePoint (L B R U : Finset (ZMod m))
    (hU : ∀ j, j ∈ U ↔ j ∉ sh B)
    (cover : ∀ j, j ∈ sh B ∨ j ∈ L ∨ j ∈ R) (j : ZMod m) :
    tri U j - 1 - mark U j + mark B j ≤
    (tri L j - mark (sh L) j) + (tri R j - mark (sh R) j) := by
  have vert (x : ZMod m) : mark U x ≤ mark L x + mark R x := by
    have hx := cover x
    simp only [mark, hU]
    split_ifs <;> first | omega | tauto
  have hu : tri U j ≤ tri L j + tri R j := by
    have hu1 := vert j
    have hu2 := vert (j-1)
    have hu3 := vert (j+1)
    unfold tri
    omega
  have hL := shPoint L j
  have hR := shPoint R j
  by_cases hj : j ∈ U
  · have nb : j ∉ B := by
      have hx := (hU j).mp hj
      simp [sh] at hx
      exact hx.1
    have l : mark (sh L) j ≤ 1 := by unfold mark; split <;> omega
    have r : mark (sh R) j ≤ 1 := by unfold mark; split <;> omega
    rw [show mark U j = 1 by simp [mark, hj], show mark B j = 0 by simp [mark, nb]]
    omega
  · have h0 : tri U j - 1 - mark U j + mark B j ≤ 0 := by
      have hs : j ∈ sh B := by simpa only [hU, not_not] using hj
      have ha : j-1 ∈ U → j-1 ∉ B ∧ j ∉ B := by
        intro h
        have h' := (hU _).mp h
        simp [sh] at h'
        exact ⟨h'.1,h'.2.2⟩
      have hb : j+1 ∈ U → j+1 ∉ B ∧ j ∉ B := by
        intro h
        have h' := (hU _).mp h
        simp [sh] at h'
        exact ⟨h'.1,h'.2.1⟩
      simp only [sh, mem_filter, mem_univ, true_and] at hs
      simp only [tri, mark, if_neg hj]
      split_ifs <;> first | omega | tauto
    omega

theorem holes (L B R : Finset (ZMod m)) (cover : ∀ j, j ∈ sh B ∨ j ∈ L ∨ j ∈ R) :
    (m : ℤ) - 5 * B.card ≤ (3 * (L.card : ℤ) - (sh L).card) +
      (3 * (R.card : ℤ) - (sh R).card) := by
  let U := univ \ sh B
  have hU (j : ZMod m) : j ∈ U ↔ j ∉ sh B := by simp [U]
  have hcard : U.card + (sh B).card = m := by
    rw [show U.card + (sh B).card = (univ : Finset (ZMod m)).card from
      card_sdiff_add_card_eq_card (subset_univ (sh B)), card_univ, ZMod.card]
  have hs := sum_le_sum (s := univ) (fun j _ => holePoint L B R U hU cover j)
  simp only [sum_add_distrib, sum_sub_distrib, sumTri, sumMark, sum_const,
    nsmul_eq_mul, mul_one, card_univ, ZMod.card] at hs
  have hb := sh_le B
  omega


open OMA.S_oeis_a094087
private theorem row_card (D : Finset (ZMod m × ZMod m)) (i : ZMod m) :
    (row D i).card = (D.filter fun d => d.1 = i).card := by
  have he : (row D i).image (fun j => (i,j)) = D.filter (fun d => d.1 = i) := by
    ext ⟨x,y⟩
    simp only [row, mem_image, mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨j,h, rfl, rfl⟩
      exact ⟨h,rfl⟩
    · rintro ⟨h,rfl⟩
      exact ⟨y,h,rfl,rfl⟩
  rw [← he, card_image_of_injective _ (by
    intro x y e
    exact congrArg Prod.snd e)]

private theorem cov (D : Finset (ZMod m × ZMod m))
    (hd : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) (i j : ZMod m) :
    j ∈ sh (row D i) ∨ j ∈ row D (i-1) ∨ j ∈ row D (i+1) := by
  obtain ⟨⟨x,y⟩, hxy, ha⟩ := hd (i,j)
  simp only [sh, row, mem_filter, mem_univ, true_and]
  simp only [Adj, Prod.mk.injEq] at ha
  rcases ha with ⟨rfl,rfl⟩ | ⟨rfl, hy | hy⟩ | ⟨rfl, hx | hx⟩
  · exact Or.inl (Or.inl hxy)
  · exact Or.inl (Or.inr (Or.inr (hy ▸ hxy)))
  · exact Or.inl (Or.inr (Or.inl (hy ▸ hxy)))
  · exact Or.inr (Or.inr (hx ▸ hxy))
  · exact Or.inr (Or.inl (hx ▸ hxy))

private theorem covAxes (D : Finset (ZMod m × ZMod m))
    (hd : ∀ v, ∃ d ∈ D, d = v ∨ Adj d v) (i j : ZMod m) :
    j ∈ sh (row D i) ∨ i ∈ sh (row (D.image Prod.swap) j) := by
  have tr (k : ZMod m) (hk : j ∈ row D k) : k ∈ row (D.image Prod.swap) j := by
    have hkj : (k,j) ∈ D := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr ⟨(k,j), hkj, rfl⟩⟩
  rcases cov D hd i j with h | h | h
  · exact Or.inl h
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inl (tr _ h))⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_univ _, Or.inr (Or.inr (tr _ h))⟩)

-- The propagation mechanism is adapted from Hiphex's horizontal_to_vertical_right
-- in reductions/oeis-a094087.R1.H1.R1.lean, with weaker uniqueness assumptions.
private def wx (c : ℤ → ℤ → ℤ) (x y : ℤ) :=
  c x y + c (x-1) y + c (x+1) y + c x (y-1) + c x (y+1)

private theorem bothSides (c : ℤ → ℤ → ℤ)
    (cov : ∀ x y, 1 ≤ wx c x y)
    (uniq : ∀ x y, y = -2 ∨ y = -1 ∨ y = 1 ∨ y = 2 → wx c x y = 1)
    (hn : ∀ x y, 0 ≤ c x y) (hbit : ∀ x y, c x y ≤ 1)
    (ht : 2 ≤ c 0 0 + c (-1) 0 + c 1 0)
    (hl : c (-1) 0 + c (-2) 0 + c 0 0 ≤ 1)
    (hr : c 1 0 + c 0 0 + c 2 0 ≤ 1) :
    2 ≤ wx c (-3) 0 ∧ 2 ≤ wx c 3 0 := by
  have l1 := hbit (-1) 0
  have r1 := hbit 1 0
  have l2 := hn (-2) 0
  have r2 := hn 2 0
  have p : 1 ≤ c (-3) 1 ∧ 1 ≤ c 3 1 := by
    have a := uniq (-1) 1 (by decide)
    have b := uniq 1 1 (by decide)
    have d := cov 0 1
    have e := uniq (-1) 2 (by decide)
    have f := uniq 1 2 (by decide)
    have g := cov (-2) 1
    have k := cov 2 1
    norm_num [wx] at a b d e f g k
    have := hn 0 1
    have nl := hn (-1) 1
    have nr := hn 1 1
    have nll := hn (-2) 1
    have nrr := hn 2 1
    have ol := hn (-1) 2
    have orr := hn 1 2
    have pl := hn (-1) 3
    have pr := hn 1 3
    constructor <;> omega
  have m : 1 ≤ c (-3) (-1) ∧ 1 ≤ c 3 (-1) := by
    have a := uniq (-1) (-1) (by decide)
    have b := uniq 1 (-1) (by decide)
    have d := cov 0 (-1)
    have e := uniq (-1) (-2) (by decide)
    have f := uniq 1 (-2) (by decide)
    have g := cov (-2) (-1)
    have k := cov 2 (-1)
    norm_num [wx] at a b d e f g k
    have := hn 0 (-1)
    have nl := hn (-1) (-1)
    have nr := hn 1 (-1)
    have nll := hn (-2) (-1)
    have nrr := hn 2 (-1)
    have ol := hn (-1) (-2)
    have orr := hn 1 (-2)
    have pl := hn (-1) (-3)
    have pr := hn 1 (-3)
    constructor <;> omega
  have cl := hn (-3) 0
  have cr := hn 3 0
  have dl := hn (-4) 0
  have dr := hn 4 0
  norm_num [wx]
  constructor <;> omega



private def waste (D : Finset (ZMod m × ZMod m)) (i j : ZMod m) : ℤ :=
  tri (row D i) j + mark (row D (i-1)) j + mark (row D (i+1)) j - 1

private def loss (D : Finset (ZMod m × ZMod m)) (i : ZMod m) : ℤ :=
  3*((row D i).card:ℤ) - (sh (row D i)).card

private theorem cleanLine (hm : 6 < m) (D : Finset (ZMod m × ZMod m)) (i : ZMod m)
    (covw : ∀ a b, 0 ≤ waste D a b)
    (hi : ∑ j, waste D i j = 2)
    (ht : ∀ a, a = i-1-1 ∨ a = i-1 ∨ a = i+1 ∨ a = i+1+1 →
        ∑ j, waste D a j = 0)
    (hl : 1 ≤ loss D i) : 2 ≤ loss D i := by
  by_contra! hn
  let T (j : ZMod m) := tri (row D i) j - mark (sh (row D i)) j
  have tn (j) : 0 ≤ T j := sub_nonneg.mpr (shPoint _ _)
  have tsum : ∑ j, T j = 1 := by
    simp only [T, sum_sub_distrib, sumTri, sumMark]
    unfold loss at hl hn
    omega
  obtain ⟨v,hv⟩ : ∃ v, 1 ≤ T v := by
    by_contra! h
    have hh : ∑ j, T j ≤ ∑ _j : ZMod m, (0:ℤ) :=
      sum_le_sum fun j _ => by have := h j; omega
    simp [tsum] at hh
  have hv' : 2 ≤ tri (row D i) v := by
    dsimp [T] at hv
    by_cases h : v ∈ sh (row D i)
    · simp [mark,h] at hv
      omega
    · simp [sh] at h
      have hh : tri (row D i) v = 0 := by simp [tri,mark,h.1,h.2.1,h.2.2]
      rw [hh] at hv
      unfold mark at hv
      split at hv <;> omega
  have near (j : ZMod m) (hj : j ≠ v) : tri (row D i) j ≤ 1 := by
    have h : ∑ k ∈ ({j,v} : Finset _), T k ≤ ∑ k, T k :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => tn k)
    rw [tsum, sum_pair hj] at h
    have hjt : T j ≤ 0 := by omega
    dsimp [T] at hjt
    unfold mark at hjt
    split at hjt <;> omega
  have one : (1 : ZMod m) ≠ 0 := by
    have : Fact (1 < m) := ⟨by omega⟩
    exact one_ne_zero
  have cl (j a) (ha : a = i-1-1 ∨ a = i-1 ∨ a = i+1 ∨ a = i+1+1) :
      waste D a j = 0 := by
    have h := single_le_sum (f := waste D a) (fun k _ => covw a k) (mem_univ j)
    rw [ht a ha] at h
    exact le_antisymm h (covw a j)
  let c (x y : ℤ) := mark (row D (i+y)) (v+x)
  have eq (x y : ℤ) : wx c x y = waste D (i+y) (v+x) + 1 := by
    simp [wx,c,waste,tri, ← add_assoc, ← add_sub_assoc]
  have hp (x y : ℤ) : 1 ≤ wx c x y := by
    rw [eq]; have := covw (i+y) (v+x); omega
  have uq (x y : ℤ) (hy : y = -2 ∨ y = -1 ∨ y = 1 ∨ y = 2) :
      wx c x y = 1 := by
    rw [eq, cl, zero_add]
    rcases hy with rfl|rfl|rfl|rfl
    · left; push_cast; ring
    · right; left; push_cast; ring
    · right; right; left; push_cast; ring
    · right; right; right; push_cast; ring
  have h₁ := near (v-1) (by intro e; apply one; linear_combination -e)
  have h₂ := near (v+1) (by intro e; apply one; linear_combination e)
  obtain ⟨ha,hb⟩ := bothSides c hp uq
    (by intros; unfold c mark; split <;> norm_num)
    (by intros; unfold c mark; split <;> norm_num)
    (by simpa [c,tri,sub_eq_add_neg] using hv')
    (by simpa [c,tri,sub_eq_add_neg,show v + -(2:ZMod m) = v + -1 + -1 by ring] using h₁)
    (by simpa [c,tri,sub_eq_add_neg,show v + (2:ZMod m) = v + 1 + 1 by ring] using h₂)
  rw [eq] at ha hb
  norm_num [sub_eq_add_neg] at ha hb
  have mid := covw i v
  have w : 1 ≤ waste D i v := by
    have n (S : Finset (ZMod m)) : 0 ≤ mark S v := by unfold mark; split <;> omega
    have := n (row D (i-1))
    have := n (row D (i+1))
    unfold waste
    omega
  have ne (x y : ℤ) (hxy : x < y) (hs : y-x ≤ 6) : v + (x : ZMod m) ≠ v + (y : ZMod m) := by
    intro e
    have hz : ((y-x:ℤ) : ZMod m) = 0 := by push_cast; linear_combination -e
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp hz
    have hh := Int.le_of_dvd (by omega : 0 < y-x) hd
    omega
  have nab := ne (-3) 0 (by decide) (by decide)
  have nac := ne (-3) 3 (by decide) (by decide)
  have nbc := ne 0 3 (by decide) (by decide)
  norm_num at nab nac nbc
  have sumw : ∑ j ∈ ({v + -3, v, v + 3} : Finset _), waste D i j ≤ ∑ j, waste D i j :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _ => covw i k)
  rw [hi] at sumw
  simp [nab,nac] at sumw
  omega


private def pen (x y z : ℤ) :=
  max x 0 + max y 0 + max z 0 - 1 - 3 * max (-y) 0

private theorem pd (x y z : ℤ) (h : 1 ≤ x + 3*y + z) : 0 ≤ pen x y z := by
  unfold pen
  omega

private def tax (x y z : ℤ) :=
  if y ≤ 0 then pen x y z + max (-y) 0 else 0

private theorem clearSide (x y z t : ℤ) (hx : 0 < x) (hy : y ≤ 0)
    (h : 1 ≤ x + 3*y + z) (k : 1 ≤ y + 3*z + t)
    (ht : tax x y z + tax y z t = 0) :
    x = 1 ∧ y = 0 ∧ z = 0 ∧ t = 1 := by
  have := pd x y z h
  have := pd y z t k
  unfold tax at ht
  rw [if_pos hy] at ht
  unfold pen at *
  split at ht <;> omega

set_option maxHeartbeats 1600000 in
private theorem uncross (r : ℕ) (hm : m = 5*r+1) (hm6 : 6 < m)
    (D : Finset (ZMod m × ZMod m)) (hd : ∀ v, ∃ d ∈ D, d=v ∨ Adj d v) :
    2*(m:ℤ) - 4*((D.card:ℤ) - (m:ℤ)*r) ≤
      3*(D.card:ℤ) - ∑ i, ((sh (row D i)).card : ℤ) := by
  let b (i : ZMod m) := ((row D i).card:ℤ) - r
  let e : ZMod m ≃ ZMod m := ⟨fun i => i+1, fun i => i-1,
    fun i => add_sub_cancel_right i 1, fun i => sub_add_cancel i 1⟩
  have nn (a j) : 0 ≤ waste D a j := by
    have t := shPoint (row D a) j
    unfold waste
    rcases cov D hd a j with h|h|h
    all_goals
      simp only [mark, if_pos h] at t ⊢
      split_ifs at * <;> omega
  let W (i : ZMod m) := ∑ j, waste D i j
  have total (i) : W i = b (i-1) + 3*b i + b (i+1) - 1 := by
    simp only [W, waste, sum_add_distrib, sum_sub_distrib, sumTri, sumMark, sum_const,
      nsmul_eq_mul, card_univ, ZMod.card, mul_one, b]
    omega
  have cap (i) : loss D i ≤ W i := by
    have h := sum_le_sum (s := univ) (fun j _ =>
      show tri (row D i) j - mark (sh (row D i)) j ≤ waste D i j from by
        have h := nn i j
        by_cases hj : j ∈ sh (row D i)
        · have n (S : Finset (ZMod m)) : 0 ≤ mark S j := by unfold mark; split <;> omega
          have nl := n (row D (i-1))
          have nr := n (row D (i+1))
          have eh : mark (sh (row D i)) j = 1 := by simp [mark,hj]
          unfold waste
          omega
        · simp [sh] at hj
          have ht : tri (row D i) j = 0 := by simp [tri,mark,hj.1,hj.2.1,hj.2.2]
          rw [ht]
          unfold mark
          split <;> omega)
    simp only [sum_sub_distrib, sumTri, sumMark] at h
    exact h
  have hl (i) : 0 ≤ loss D i := by
    have := sh_le (row D i)
    unfold loss
    omega
  have hc (i) : 1 ≤ b (i-1) + 3*b i + b (i+1) := by
    have := total i
    have := cap i
    have := hl i
    omega
  let d (i : ZMod m) := pen (b (i-1)) (b i) (b (i+1))
  let w (i : ZMod m) := tax (b (i-1)) (b i) (b (i+1))
  let L (i : ZMod m) := if 0 < b (i-1) then w i else 0
  let R (i : ZMod m) := if 0 < b (i+1) then w i else 0
  let F (i : ZMod m) := w i - L i
  let G (i : ZMod m) := w i - R i
  have dn (i) : 0 ≤ d i := pd _ _ _ (hc i)
  have wn (i) : 0 ≤ w i ∧ w i ≤ d i + max (-b i) 0 := by
    have := dn i
    change 0 ≤ (if b i ≤ 0 then d i + max (-b i) 0 else 0) ∧
      (if b i ≤ 0 then d i + max (-b i) 0 else 0) ≤ _
    split <;> omega
  have nnL (i) : 0 ≤ L i ∧ 0 ≤ F i := by
    have := wn i
    dsimp [F,L]
    split <;> omega
  have nnR (i) : 0 ≤ R i ∧ 0 ≤ G i := by
    have := wn i
    dsimp [G,R]
    split <;> omega
  have holes' (i) : 1 - 5*b i ≤ loss D (i-1) + loss D (i+1) := by
    have hh := holes _ _ _ (cov D hd i)
    dsimp [loss,b]
    omega
  have point (i : ZMod m) :
      2 * max (b i) 0 ≤ loss D i + 2*(d i + max (-b i) 0 - w i) +
        (R (e.symm i) + G (e.symm (e.symm i))) + (L (e i) + F (e (e i))) := by
    change _ ≤ _ + (R (i-1) + G (i-1-1)) + (L (i+1) + F (i+1+1))
    have hm1 := nnR (i-1)
    have hm2 := nnR (i-1-1)
    have hp1 := nnL (i+1)
    have hp2 := nnL (i+1+1)
    have lw := hl i
    have wi := wn i
    by_cases hi : 0 < b i
    · have wz : w i = 0 := if_neg (not_le.mpr hi)
      by_cases hn : 0 < b (i-1) ∨ 0 < b (i+1)
      · have dh : b i ≤ d i := by dsimp [d,pen]; omega
        omega
      push Not at hn
      have ml : R (i-1) = w (i-1) := by simp [R,hi]
      have mf : G (i-1-1) = w (i-1-1) := by simp [G,R,hn.1]
      have pl : L (i+1) = w (i+1) := by simp [L,hi]
      have pf : F (i+1+1) = w (i+1+1) := by simp [F,L,hn.2]
      rw [ml,mf,pl,pf]
      have dv : d i = b i - 1 := by dsimp [d,pen]; omega
      have a := wn (i-1)
      have aa := wn (i-1-1)
      have b' := wn (i+1)
      have bb := wn (i+1+1)
      have left (h : w (i-1) + w (i-1-1) = 0) :
          b i = 1 ∧ b (i-1) = 0 ∧ W (i-1) = 0 ∧ W (i-1-1) = 0 ∧ 1 ≤ loss D i := by
        have a1 := hc (i-1)
        have a2 := hc (i-1-1)
        have h1 := total (i-1)
        have h2 := total (i-1-1)
        have hh := holes' (i-1)
        have hcap := cap (i-1-1)
        dsimp [w,tax,pen] at h
        simp only [sub_add_cancel] at a1 a2 h1 h2 h hh
        rw [if_pos hn.1] at h
        split at h <;> omega
      have right (h : w (i+1) + w (i+1+1) = 0) :
          b i = 1 ∧ b (i+1) = 0 ∧ W (i+1) = 0 ∧ W (i+1+1) = 0 ∧ 1 ≤ loss D i := by
        have a1 := hc (i+1)
        have a2 := hc (i+1+1)
        have h1 := total (i+1)
        have h2 := total (i+1+1)
        have hh := holes' (i+1)
        have hcap := cap (i+1+1)
        simp only [add_sub_cancel_right] at a1 a2 h1 h2 hh
        dsimp [w] at h
        simp only [add_sub_cancel_right] at h
        have := clearSide _ _ _ _ hi hn.2 a1 a2 h
        omega
      by_cases ha : w (i-1) + w (i-1-1) = 0
      · obtain ⟨e1,e2,e3,e4,e5⟩ := left ha
        by_cases hb : w (i+1) + w (i+1+1) = 0
        · obtain ⟨_,f2,f3,f4,_⟩ := right hb
          have hw : W i = 2 := by rw [total,e1,e2,f2]; norm_num
          have h := cleanLine hm6 D i nn hw (by
            intro j hj
            rcases hj with rfl|rfl|rfl|rfl
            · exact e4
            · exact e3
            · exact f3
            · exact f4) e5
          omega
        · omega
      · by_cases hb : w (i+1) + w (i+1+1) = 0
        · have := right hb
          omega
        · omega
    · omega
  have ph := sum_le_sum (s := univ) fun i _ => point i
  let p (i) := max (b i) 0
  let n (i) := max (-b i) 0
  have de : ∑ i, d i = 3 * (∑ i, p i) - (m:ℤ) - 3 * ∑ i, n i := by
    change ∑ i, (p (e.symm i) + p i + p (e i) - 1 - 3*n i) = _
    rw [sum_sub_distrib, sum_sub_distrib,sum_add_distrib,sum_add_distrib,
      Equiv.sum_comp e.symm p,Equiv.sum_comp e p,← mul_sum]
    simp only [sum_const,nsmul_eq_mul,card_univ,ZMod.card,mul_one]
    ring
  have vs : (∑ i, p i) - ∑ i, n i = (D.card:ℤ) - (m:ℤ)*r := by
    rw [← sum_sub_distrib]
    have eq (i) : p i - n i = b i := by dsimp [p,n]; omega
    simp only [eq,b,sum_sub_distrib,row_sum,sum_const,nsmul_eq_mul,card_univ,ZMod.card]
  have hs : ∑ i, loss D i = 3*(D.card:ℤ) - ∑ i, ((sh (row D i)).card : ℤ) := by
    simp only [loss, sum_sub_distrib, ← mul_sum, row_sum]
  have fe : ∑ i, F (e (e i)) = ∑ i, w i - ∑ i, L i := by
    rw [Equiv.sum_comp e (fun j => F (e j)),Equiv.sum_comp e F]
    simp only [F, sum_sub_distrib]
  have ge : ∑ i, G (e.symm (e.symm i)) = ∑ i, w i - ∑ i, R i := by
    rw [Equiv.sum_comp e.symm (fun j => G (e.symm j)),Equiv.sum_comp e.symm G]
    simp only [G, sum_sub_distrib]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, Equiv.sum_comp e L,
    Equiv.sum_comp e.symm R, fe, ge, hs, de] at ph
  dsimp only [p,n] at ph vs
  linarith only [ph,vs]

private theorem surplus (r : ℕ) (hm : m = 5*r+1) (hm6 : 6 < m)
    (D : Finset (ZMod m × ZMod m)) (hd : ∀ v, ∃ d ∈ D, d=v ∨ Adj d v) :
    5*m + 13*(m*r) ≤ 13*D.card := by
  have hs : ∀ v, ∃ d∈D.image Prod.swap, d=v ∨ Adj d v := by
    intro v
    obtain ⟨d,hd',h⟩ := hd v.swap
    refine ⟨d.swap,mem_image_of_mem _ hd',?_⟩
    rcases h with h|h
    · rw [h,Prod.swap_swap]; exact Or.inl rfl
    · exact Or.inr (Or.symm h)
  have sw : (D.image Prod.swap).card = D.card := card_image_of_injective _ Prod.swap_injective
  have x := uncross r hm hm6 D hd
  have y := uncross r hm hm6 _ hs
  rw [sw] at y
  have xy := axes D (covAxes D hd)
  have hm' : (m:ℤ)=5*(r:ℤ)+1 := by omega
  have eq : (m:ℤ)^2 = 5*((m:ℤ)*r) + m := by rw [hm']; ring
  have k : 5*(m:ℤ) + 13*((m:ℤ)*r) ≤ 13*(D.card:ℤ) := by
    linarith only [x,y,xy,eq]
  exact_mod_cast k

end BreakCost

namespace OMA.R_oeis_a094087_R1_H1_R1_H1_R1
open BreakCost Finset OMA.S_oeis_a094087

/-- Binary row and column counts with isolated high lines. -/
def H1 : Prop :=
  ∀ r : ℕ, let m := 5*r+1; ∀ [NeZero m], 4 ≤ r → 3 ∣ m →
    ∀ D : Finset (ZMod m × ZMod m), (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →
    5*m + 13*(m*r) ≤ 13*D.card →
    (∀ E ∈ [D,D.image Prod.swap],
      let b (i : ZMod m) := (E.filter fun d => d.1 = i).card
      ∀ i, b i = r ∨ (b i = r+1 ∧ b (i+1) = r)) →
    5*r^2+4*r-1 ≤ D.card

/-- At least one irregular line or pair of consecutive high lines. -/
def H2 : Prop :=
  ∀ r : ℕ, let m := 5*r+1; ∀ [NeZero m], 4 ≤ r → 3 ∣ m →
    ∀ D : Finset (ZMod m × ZMod m), (∀ v, ∃ d ∈ D, d = v ∨ Adj d v) →
    5*m + 13*(m*r) ≤ 13*D.card →
    ¬ (∀ E ∈ [D,D.image Prod.swap],
      let b (i : ZMod m) := (E.filter fun d => d.1 = i).card
      ∀ i, b i = r ∨ (b i = r+1 ∧ b (i+1) = r)) →
    5*r^2+4*r-1 ≤ D.card

theorem main : H1 → H2 → OMA.R_oeis_a094087_R1_H1_R1.H1 := by
  intro h1 h2 r m inst hl hm D hd _
  have hem : m = 5*r+1 := rfl
  have hr : 4 ≤ r := by omega
  have h := surplus r hem hl D hd
  by_cases hp : (∀ E ∈ [D,D.image Prod.swap],
      let b (i : ZMod m) := (E.filter fun d => d.1 = i).card
      ∀ i, b i = r ∨ (b i = r+1 ∧ b (i+1) = r))
  · exact h1 r hr hm D hd h hp
  · exact h2 r hr hm D hd h hp

end OMA.R_oeis_a094087_R1_H1_R1_H1_R1
