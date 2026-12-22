import OMAReductions.R_Green69_green_69_R5
import Mathlib

/-!
The triple lines of A are the lines through the ordered pairs counted by
numPairsWithThird, so they form a finite set. Grouping these pairs by their line, each
triple line carries at least the 6 ordered pairs of three of its points and at most
m(m-1) ≤ k(k-1) pairs, where m ≤ k is the number of points of A on it.

For the partial quasigroup, fix three points x, y, z on each triple line and average over
all colourings c : A → ZMod 3. Shifting c by v ∈ (ZMod 3)^3 at x, y, z is a bijection, and
exactly 6 of the 27 shifts make the three colours distinct, so 9 times the number of good
colourings is 2 · 3^|A|. Some colouring makes at least 2t/9 lines good. On a good line
take the points of colours 0, 1, 2; any two of them span the line, which gives the
injectivity of the three projections.
-/

namespace OMA.P_Green69_green_69_R5_H1
open scoped Classical

abbrev Pt := ℝ × ℝ

noncomputable def S (B : Finset Pt) : Finset (Pt × Pt) :=
  (B ×ˢ B).filter (fun pq => pq.1 ≠ pq.2 ∧ ∃ z ∈ B, z ≠ pq.1 ∧ z ≠ pq.2 ∧ z ∈ line[ℝ, pq.1, pq.2])

lemma pairs_eq (B : Finset Pt) : Green69.numPairsWithThird B = (S B).card := by
  unfold Green69.numPairsWithThird S
  congr 1

noncomputable def LF (A : Finset Pt) : Finset (AffineSubspace ℝ Pt) :=
  (S A).image (fun pq => line[ℝ, pq.1, pq.2])

lemma tl_eq (A : Finset Pt) : Green69.tripleLines A = ↑(LF A) := by
  ext L
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hzx, hzy, hzl, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hxy, z, hz, hzx, hzy, hzl⟩, rfl⟩)
  · intro h
    obtain ⟨⟨x, y⟩, hS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp h)
    obtain ⟨hxy', hxy, z, hz, hzx, hzy, hzl⟩ := Finset.mem_filter.mp hS
    exact ⟨x, (Finset.mem_product.mp hxy').1, y, (Finset.mem_product.mp hxy').2, z, hz, hxy,
      hzx, hzy, hzl, rfl⟩

lemma col_sub {x y : Pt} {T : Set Pt} (h : T ⊆ (line[ℝ, x, y] : Set Pt)) : Collinear ℝ T := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x, y -ᵥ x, fun p hp => ?_⟩
  have hp' : p ∈ line[ℝ, x, y] := h hp
  rw [← vsub_vadd p x, vadd_left_mem_affineSpan_pair] at hp'
  obtain ⟨r, hr⟩ := hp'
  exact ⟨r, by rw [hr, vsub_vadd]⟩

lemma fiber_ge (A : Finset Pt) (L : AffineSubspace ℝ Pt) (hL : L ∈ LF A) :
    6 ≤ ((S A).filter (fun pq => line[ℝ, pq.1, pq.2] = L)).card := by
  unfold LF at hL
  obtain ⟨⟨x, y⟩, hS, rfl⟩ := Finset.mem_image.mp hL
  obtain ⟨hxyA, hxy, z, hz, hzx, hzy, hzl⟩ := Finset.mem_filter.mp hS
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxyA
  show 6 ≤ ((S A).filter (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, x, y])).card
  have hT : ({x, y, z} : Finset Pt).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, fun h => hzx h.symm, fun h => hzy h.symm, rfl⟩
  have hTL : ∀ w ∈ ({x, y, z} : Finset Pt), w ∈ line[ℝ, x, y] := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact left_mem_affineSpan_pair _ _ _
    · exact right_mem_affineSpan_pair _ _ _
    · exact hzl
  have hTA : ({x, y, z} : Finset Pt) ⊆ A := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hsub : ({x, y, z} : Finset Pt).offDiag ⊆
      (S A).filter (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, x, y]) := by
    intro ab hab
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
    have hline : line[ℝ, ab.1, ab.2] = line[ℝ, x, y] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (hTL _ ha) (hTL _ hb) hne
    have h3 : ((({x, y, z} : Finset Pt).erase ab.1).erase ab.2).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hb⟩),
        Finset.card_erase_of_mem ha, hT]
      norm_num
    obtain ⟨w, hw⟩ := h3
    obtain ⟨hwb, hw'⟩ := Finset.mem_erase.mp hw
    obtain ⟨hwa, hwT⟩ := Finset.mem_erase.mp hw'
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hTA ha, hTA hb⟩, hne, w, hTA hwT, hwa, hwb, ?_⟩, hline⟩
    rw [hline]
    exact hTL w hwT
  calc 6 = (({x, y, z} : Finset Pt).offDiag).card := by rw [Finset.offDiag_card, hT]
    _ ≤ _ := Finset.card_le_card hsub

lemma fiber_le (A : Finset Pt) (k : ℕ) (hA : Green69.AtMostOnLine k A)
    (L : AffineSubspace ℝ Pt) (hL : L ∈ LF A) :
    ((S A).filter (fun pq => line[ℝ, pq.1, pq.2] = L)).card ≤ k * (k - 1) := by
  unfold LF at hL
  obtain ⟨⟨x, y⟩, hS, rfl⟩ := Finset.mem_image.mp hL
  show ((S A).filter (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, x, y])).card ≤ k * (k - 1)
  have hM : (A.filter (fun w => w ∈ line[ℝ, x, y])).card ≤ k :=
    hA _ (Finset.filter_subset _ _) (col_sub (fun w hw => (Finset.mem_filter.mp hw).2))
  have hsub : (S A).filter (fun pq => line[ℝ, pq.1, pq.2] = line[ℝ, x, y]) ⊆
      (A.filter (fun w => w ∈ line[ℝ, x, y])).offDiag := by
    intro ab hab
    obtain ⟨hS', hl⟩ := Finset.mem_filter.mp hab
    obtain ⟨hAB, hne, -⟩ := Finset.mem_filter.mp hS'
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hAB
    refine Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨ha, ?_⟩,
      Finset.mem_filter.mpr ⟨hb, ?_⟩, hne⟩
    · rw [← hl]; exact left_mem_affineSpan_pair _ _ _
    · rw [← hl]; exact right_mem_affineSpan_pair _ _ _
  set m := (A.filter (fun w => w ∈ line[ℝ, x, y])).card
  calc _ ≤ _ := Finset.card_le_card hsub
    _ = m * m - m := Finset.offDiag_card _
    _ = m * (m - 1) := by rw [Nat.mul_sub_one]
    _ ≤ k * (k - 1) := Nat.mul_le_mul hM (Nat.sub_le_sub_right hM 1)

noncomputable def col (A : Finset Pt) (c : {w // w ∈ A} → ZMod 3) (w : Pt) : ZMod 3 :=
  if h : w ∈ A then c ⟨w, h⟩ else 0

def dist3 (a b e : ZMod 3) : Bool := decide (a ≠ b ∧ a ≠ e ∧ b ≠ e)

lemma count3 (A : Finset Pt) (x y z : Pt) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    9 * (Finset.univ.filter (fun c : {w // w ∈ A} → ZMod 3 =>
      dist3 (col A c x) (col A c y) (col A c z))).card = 2 * 3 ^ A.card := by
  let d : ZMod 3 × ZMod 3 × ZMod 3 → ({w // w ∈ A} → ZMod 3) := fun v w =>
    (if w.1 = x then v.1 else 0) + (if w.1 = y then v.2.1 else 0) + (if w.1 = z then v.2.2 else 0)
  have hcx : ∀ c v, col A (c + d v) x = col A c x + v.1 := by
    intro c v; simp [col, hx, d, hxy, hxz]
  have hcy : ∀ c v, col A (c + d v) y = col A c y + v.2.1 := by
    intro c v; simp [col, hy, d, hxy.symm, hyz]
  have hcz : ∀ c v, col A (c + d v) z = col A c z + v.2.2 := by
    intro c v; simp [col, hz, d, hxz.symm, hyz.symm]
  have key : ∀ a b e : ZMod 3, (Finset.univ.filter (fun v : ZMod 3 × ZMod 3 × ZMod 3 =>
      dist3 (a + v.1) (b + v.2.1) (e + v.2.2))).card = 6 := by decide
  have hshift : ∀ v, (Finset.univ.filter (fun c : {w // w ∈ A} → ZMod 3 =>
      dist3 (col A (c + d v) x) (col A (c + d v) y) (col A (c + d v) z))).card =
      (Finset.univ.filter (fun c : {w // w ∈ A} → ZMod 3 =>
      dist3 (col A c x) (col A c y) (col A c z))).card := by
    intro v
    refine Finset.card_bij' (fun c _ => c + d v) (fun c _ => c - d v) ?_ ?_ ?_ ?_
    · intro c hc; simpa using hc
    · intro c hc; simpa using hc
    · intro c _; simp
    · intro c _; simp
  have hswap : ∑ v : ZMod 3 × ZMod 3 × ZMod 3, (Finset.univ.filter (fun c : {w // w ∈ A} → ZMod 3 =>
      dist3 (col A (c + d v) x) (col A (c + d v) y) (col A (c + d v) z))).card =
      ∑ c : {w // w ∈ A} → ZMod 3, (Finset.univ.filter (fun v : ZMod 3 × ZMod 3 × ZMod 3 =>
      dist3 (col A (c + d v) x) (col A (c + d v) y) (col A (c + d v) z))).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [Finset.sum_congr rfl (fun v _ => hshift v)] at hswap
  simp only [hcx, hcy, hcz, key, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hswap
  have h27 : Fintype.card (ZMod 3 × ZMod 3 × ZMod 3) = 27 := by
    simp [Fintype.card_prod, ZMod.card]
  have hC : Fintype.card ({w // w ∈ A} → ZMod 3) = 3 ^ A.card := by
    simp [ZMod.card]
  rw [h27, hC] at hswap
  omega

lemma pick_col (f : Pt → ZMod 3) (x y z : Pt) (i : ZMod 3) (h1 : f x ≠ f y) (h2 : f x ≠ f z)
    (h3 : f y ≠ f z) : f (if f x = i then x else if f y = i then y else z) = i := by
  have key : ∀ a b e i : ZMod 3, a ≠ b → a ≠ e → b ≠ e →
      (if a = i then a else if b = i then b else e) = i := by decide
  rw [apply_ite f, apply_ite f]
  exact key _ _ _ i h1 h2 h3

theorem main : OMA.R_Green69_green_69_R5.H1 := by
  intro k _ A hA
  have htl := tl_eq A
  refine ⟨by rw [htl]; exact Finset.finite_toSet _, ?_, ?_, ?_⟩
  · rw [htl, Set.ncard_coe_finset, pairs_eq,
      Finset.card_eq_sum_card_image (fun pq : Pt × Pt => line[ℝ, pq.1, pq.2]) (S A)]
    calc 6 * (LF A).card = ∑ L ∈ LF A, 6 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun L hL => fiber_ge A L hL
  · rw [htl, Set.ncard_coe_finset, pairs_eq,
      Finset.card_eq_sum_card_image (fun pq : Pt × Pt => line[ℝ, pq.1, pq.2]) (S A)]
    calc _ ≤ ∑ L ∈ LF A, k * (k - 1) := Finset.sum_le_sum fun L hL => fiber_le A k hA L hL
      _ = k * (k - 1) * (LF A).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · have hch : ∀ L ∈ LF A, ∃ x, x ∈ A ∧ ∃ y, y ∈ A ∧ ∃ z, z ∈ A ∧ x ≠ y ∧ z ≠ x ∧ z ≠ y ∧
        z ∈ line[ℝ, x, y] ∧ L = line[ℝ, x, y] := by
      intro L hL
      have h : L ∈ Green69.tripleLines A := by rw [htl]; exact Finset.mem_coe.mpr hL
      obtain ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4, h5⟩ := h
      exact ⟨x, hx, y, hy, z, hz, h1, h2, h3, h4, h5⟩
    choose! X hXA Y hYA Z hZA hXY hZX hZY hZl hLe using hch
    have hN : ∀ L ∈ LF A, 9 * (Finset.univ.filter (fun c : {w // w ∈ A} → ZMod 3 =>
        dist3 (col A c (X L)) (col A c (Y L)) (col A c (Z L)))).card = 2 * 3 ^ A.card :=
      fun L hL => count3 A _ _ _ (hXA L hL) (hYA L hL) (hZA L hL) (hXY L hL)
        (fun h => hZX L hL h.symm) (fun h => hZY L hL h.symm)
    let gl : ({w // w ∈ A} → ZMod 3) → Finset (AffineSubspace ℝ Pt) := fun c =>
      (LF A).filter (fun L => dist3 (col A c (X L)) (col A c (Y L)) (col A c (Z L)))
    have hexists : ∃ c, 2 * (LF A).card ≤ 9 * (gl c).card := by
      by_contra hcon
      push Not at hcon
      have h1 : ∑ c, 9 * (gl c).card < ∑ _c : ({w // w ∈ A} → ZMod 3), 2 * (LF A).card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hcon c)
      have h2 : ∑ c, 9 * (gl c).card = ∑ L ∈ LF A, 9 * (Finset.univ.filter
          (fun c : {w // w ∈ A} → ZMod 3 =>
            dist3 (col A c (X L)) (col A c (Y L)) (col A c (Z L)))).card := by
        simp only [gl, Finset.card_filter, Finset.mul_sum]
        exact Finset.sum_comm
      rw [h2, Finset.sum_congr rfl hN] at h1
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
      have hC : Fintype.card ({w // w ∈ A} → ZMod 3) = 3 ^ A.card := by
        simp [ZMod.card]
      rw [hC] at h1
      have : (LF A).card * (2 * 3 ^ A.card) = 3 ^ A.card * (2 * (LF A).card) := by ring
      omega
    obtain ⟨c, hc⟩ := hexists
    let pick : ZMod 3 → AffineSubspace ℝ Pt → Pt := fun i L =>
      if col A c (X L) = i then X L else if col A c (Y L) = i then Y L else Z L
    have hgood : ∀ L ∈ gl c, L ∈ LF A ∧ col A c (X L) ≠ col A c (Y L) ∧
        col A c (X L) ≠ col A c (Z L) ∧ col A c (Y L) ≠ col A c (Z L) := by
      intro L hL
      obtain ⟨hL1, hL2⟩ := Finset.mem_filter.mp hL
      simp only [dist3, decide_eq_true_eq] at hL2
      exact ⟨hL1, hL2⟩
    have hpcol : ∀ L ∈ gl c, ∀ i, col A c (pick i L) = i := by
      intro L hL i
      obtain ⟨-, h1, h2, h3⟩ := hgood L hL
      exact pick_col (col A c) _ _ _ i h1 h2 h3
    have hpmem : ∀ L ∈ LF A, ∀ i, pick i L ∈ A ∧ pick i L ∈ line[ℝ, X L, Y L] := by
      intro L hL i
      show (if col A c (X L) = i then X L else if col A c (Y L) = i then Y L else Z L) ∈ A ∧
        (if col A c (X L) = i then X L else if col A c (Y L) = i then Y L else Z L) ∈
          line[ℝ, X L, Y L]
      split_ifs
      · exact ⟨hXA L hL, left_mem_affineSpan_pair _ _ _⟩
      · exact ⟨hYA L hL, right_mem_affineSpan_pair _ _ _⟩
      · exact ⟨hZA L hL, hZl L hL⟩
    have hpL : ∀ L ∈ LF A, ∀ i, pick i L ∈ L := by
      intro L hL i
      have h := (hpmem L hL i).2
      rwa [← hLe L hL] at h
    have hdet : ∀ L ∈ gl c, ∀ i j, i ≠ j → line[ℝ, pick i L, pick j L] = L := by
      intro L hL i j hij
      have hL1 := (hgood L hL).1
      have hne : pick i L ≠ pick j L := fun h => hij (by rw [← hpcol L hL i, ← hpcol L hL j, h])
      exact (affineSpan_pair_eq_of_mem_of_mem_of_ne (hpmem L hL1 i).2 (hpmem L hL1 j).2 hne).trans
        (hLe L hL1).symm
    refine ⟨A.filter (fun w => col A c w = 0), A.filter (fun w => col A c w = 1),
      A.filter (fun w => col A c w = 2), (gl c).image (fun L => (pick 0 L, pick 1 L, pick 2 L)),
      Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.disjoint_filter.mpr fun w _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    · exact Finset.disjoint_filter.mpr fun w _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    · exact Finset.disjoint_filter.mpr fun w _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide)
    · intro t ht
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
      have hL1 := (hgood L hL).1
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(hpmem L hL1 0).1, hpcol L hL 0⟩,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(hpmem L hL1 1).1, hpcol L hL 1⟩,
          Finset.mem_filter.mpr ⟨(hpmem L hL1 2).1, hpcol L hL 2⟩⟩⟩
    · rw [htl, Set.ncard_coe_finset, Finset.card_image_of_injOn]
      · exact hc
      · intro L1 h1 L2 h2 heq
        simp only [Prod.mk.injEq] at heq
        calc L1 = line[ℝ, pick 0 L1, pick 1 L1] := (hdet L1 h1 0 1 (by decide)).symm
          _ = line[ℝ, pick 0 L2, pick 1 L2] := by rw [heq.1, heq.2.1]
          _ = L2 := hdet L2 h2 0 1 (by decide)
    · intro t ht
      obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp ht
      show pick 2 L ∈ line[ℝ, pick 0 L, pick 1 L]
      rw [hdet L hL 0 1 (by decide)]
      exact hpL L (hgood L hL).1 2
    · intro a b c₁ c₂ h1 h2
      obtain ⟨L1, hL1, e1⟩ := Finset.mem_image.mp h1
      obtain ⟨L2, hL2, e2⟩ := Finset.mem_image.mp h2
      simp only [Prod.mk.injEq] at e1 e2
      have : L1 = L2 := by
        calc L1 = line[ℝ, pick 0 L1, pick 1 L1] := (hdet L1 hL1 0 1 (by decide)).symm
          _ = line[ℝ, pick 0 L2, pick 1 L2] := by rw [e1.1, e1.2.1, e2.1, e2.2.1]
          _ = L2 := hdet L2 hL2 0 1 (by decide)
      subst this
      exact e1.2.2.symm.trans e2.2.2
    · intro a b₁ b₂ c₀ h1 h2
      obtain ⟨L1, hL1, e1⟩ := Finset.mem_image.mp h1
      obtain ⟨L2, hL2, e2⟩ := Finset.mem_image.mp h2
      simp only [Prod.mk.injEq] at e1 e2
      have : L1 = L2 := by
        calc L1 = line[ℝ, pick 0 L1, pick 2 L1] := (hdet L1 hL1 0 2 (by decide)).symm
          _ = line[ℝ, pick 0 L2, pick 2 L2] := by rw [e1.1, e1.2.2, e2.1, e2.2.2]
          _ = L2 := hdet L2 hL2 0 2 (by decide)
      subst this
      exact e1.2.1.symm.trans e2.2.1
    · intro a₁ a₂ b c₀ h1 h2
      obtain ⟨L1, hL1, e1⟩ := Finset.mem_image.mp h1
      obtain ⟨L2, hL2, e2⟩ := Finset.mem_image.mp h2
      simp only [Prod.mk.injEq] at e1 e2
      have : L1 = L2 := by
        calc L1 = line[ℝ, pick 1 L1, pick 2 L1] := (hdet L1 hL1 1 2 (by decide)).symm
          _ = line[ℝ, pick 1 L2, pick 2 L2] := by rw [e1.2.1, e1.2.2, e2.2.1, e2.2.2]
          _ = L2 := hdet L2 hL2 1 2 (by decide)
      subst this
      exact e1.1.symm.trans e2.1
end OMA.P_Green69_green_69_R5_H1

theorem OMA.solution : OMA.R_Green69_green_69_R5.H1 :=
  OMA.P_Green69_green_69_R5_H1.main
