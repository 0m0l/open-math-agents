import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
For the two neighborhoods of the color-`c v` anchors, every internal edge of their
union joins the exclusive parts. Fill half a graph using the common color class
and the exclusive part first. The degree budget gives an upper bound on the
edges inside the union. The fractional cut retains the mixed-cut information. Split at whether the color class and the second
neighborhood together can fill half a graph.
-/

open scoped Classical
open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
private lemma cross_comm {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, #(B.filter (G.Adj x)) = ∑ x ∈ B, #(A.filter (G.Adj x)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

private lemma weight_term {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
      (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
        ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * s * t := by
  have step (x y : V) :
      (if G.Adj x y then (if x ∈ A then s else 0) * (if y ∈ B then t else 0) else 0) =
      (if x ∈ A then if y ∈ B then if G.Adj x y then s * t else 0 else 0 else 0) := by
    split_ifs <;> simp_all
  calc
    _ = ∑ x : V, if x ∈ A then ∑ y ∈ B, if G.Adj x y then s * t else 0 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp_rw [step]
      by_cases hx : x ∈ A
      · simp only [hx, if_true]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · simp [hx]
    _ = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then s * t else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ = _ := by
      simp only [Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]

private def cross {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) : ℕ := ∑ x ∈ S, #(T.filter (G.Adj x))

private lemma cross_empty {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (h : ∀ x ∈ S, ∀ y ∈ T, ¬G.Adj x y) :
    cross G S T = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact h x hx

private lemma cross_right {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T W : Finset V) (h : Disjoint T W) :
    cross G S (T ∪ W) = cross G S T + cross G S W := by
  unfold cross
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

private lemma degree_budget {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) (k : ℕ)
    (h : ∀ x ∈ S, (G.neighborSet x).ncard ≤ k) : cross G S T ≤ k * S.card := by
  unfold cross
  calc
    _ ≤ ∑ _x ∈ S, k := by
      apply Finset.sum_le_sum
      intro x hx
      refine (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ T))).trans ?_
      rw [← ncard_neighborSet_eq_card_filter G]
      exact h x hx
    _ = _ := by simp [Nat.mul_comm]

set_option maxHeartbeats 500000 in
private lemma exclusive_bound {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y B : Finset V) (k : ℕ)
    (hX : G.IsIndepSet (X : Set V)) (hY : G.IsIndepSet (Y : Set V))
    (hB : G.IsIndepSet (B : Set V)) (hXB : Disjoint X B) (hYB : Disjoint Y B)
    (hk : ∀ x ∈ X, (G.neighborSet x).ncard ≤ k) (ho : (X ∩ Y).Nonempty)
    (ht : (0 : ℚ) < (Fintype.card V : ℚ) / 2 - B.card)
    (hm : (Fintype.card V : ℚ) / 2 ≤ (B.card : ℚ) + X.card)
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) :
    let t := (Fintype.card V : ℚ) / 2 - B.card
    let m := max ((X \ Y).card : ℚ) t
    (Fintype.card V : ℚ)^2 * m + 50 * (G.induce (↑(X ∪ Y) : Set V)).edgeSet.ncard * t <
      50 * k * t * m := by
  classical
  intro t m
  let P := X \ Y
  let I := X ∩ Y
  let Q := Y \ X
  let A := X ∪ Y
  have pX : P ⊆ X := Finset.sdiff_subset
  have iX : I ⊆ X := Finset.inter_subset_left
  have iY : I ⊆ Y := Finset.inter_subset_right
  have qY : Q ⊆ Y := Finset.sdiff_subset
  have hPI : Disjoint P I := by
    apply Finset.disjoint_left.mpr
    intro x hx hi
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hi).2
  have hXQ : Disjoint X Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hq
    exact (Finset.mem_sdiff.mp hq).2 hx
  have hpB : Disjoint P B := hXB.mono_left pX
  have hiB : Disjoint I B := hXB.mono_left iX
  have haB : Disjoint A B := Finset.disjoint_union_left.mpr ⟨hXB, hYB⟩
  have hPX : P ∪ I = X := by
    ext x
    by_cases hy : x ∈ Y <;> simp [P, I, hy]
  have hAX : X ∪ Q = A := by
    ext x
    by_cases hx : x ∈ X <;> simp [A, Q, hx]
  have noX : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y :=
    fun _ hx _ hy hxy => hX hx hy hxy.ne hxy
  have noY : ∀ x ∈ Y, ∀ y ∈ Y, ¬G.Adj x y :=
    fun _ hx _ hy hxy => hY hx hy hxy.ne hxy
  have hxx := cross_empty G X X noX
  have hqq := cross_empty G Q Q (fun x hx y hy => noY x (qY hx) y (qY hy))
  have hpx := cross_empty G P X (fun x hx y hy => noX x (pX hx) y hy)
  have hiq := cross_empty G I Q (fun x hx y hy => noY x (iY hx) y (qY hy))
  have cPQ : cross G P Q = cross G X Q := by
    conv_rhs => rw [← hPX]
    unfold cross at hiq ⊢
    rw [Finset.sum_union hPI, hiq, add_zero]
  have hE : cross G P A = (G.induce (A : Set V)).edgeSet.ncard := by
    have h2 := two_mul_induce_edgeSet_ncard G A
    change 2 * (G.induce (A : Set V)).edgeSet.ncard = cross G A A at h2
    have hAA : cross G A A = cross G X A + cross G Q A := by
      calc
        _ = cross G (X ∪ Q) A := congrArg (fun S => cross G S A) hAX.symm
        _ = _ := Finset.sum_union (f := fun x => #(A.filter (G.Adj x))) hXQ
    have hcomm : cross G Q X = cross G X Q := cross_comm G Q X
    have hXA : cross G X A = cross G X Q := by
      rw [← hAX, cross_right G X X Q hXQ, hxx, zero_add]
    have hQA : cross G Q A = cross G X Q := by
      rw [← hAX, cross_right G Q X Q hXQ, hqq, add_zero, hcomm]
    have hPA : cross G P A = cross G X Q := by
      rw [← hAX, cross_right G P X Q hXQ, hpx, zero_add, cPQ]
    rw [hAA, hXA, hQA] at h2
    rw [hPA]
    omega
  have hp := degree_budget G P (B ∪ A) k (fun x hx => hk x (pX hx))
  rw [cross_right G P B A haB.symm, hE] at hp
  have hi := degree_budget G I B k (fun x hx => hk x (iX hx))
  have hpq : (cross G P B : ℚ) + (G.induce (A : Set V)).edgeSet.ncard ≤ (k : ℚ) * P.card := by
    exact_mod_cast hp
  have hiq' : (cross G I B : ℚ) ≤ (k : ℚ) * I.card := by exact_mod_cast hi
  have hcI : (0 : ℚ) < I.card := by exact_mod_cast Finset.card_pos.mpr ho
  have ht' : 0 < t := ht
  have hmt : t ≤ m := le_max_right _ _
  have hm' : 0 < m := ht'.trans_le hmt
  have hcards : (X.card : ℚ) = (P.card : ℚ) + I.card := by
    exact_mod_cast (hPX ▸ Finset.card_union_of_disjoint hPI)
  have hroom : t ≤ (P.card : ℚ) + I.card := by dsimp [t]; linarith
  let a := t / m
  let b := max (t - P.card) 0 / I.card
  have ha : 0 ≤ a ∧ a ≤ 1 :=
    ⟨div_nonneg ht'.le hm'.le, (div_le_one hm').mpr hmt⟩
  have hb : 0 ≤ b ∧ b ≤ 1 := by
    exact ⟨div_nonneg (le_max_right _ _) hcI.le,
      (div_le_one hcI).mpr (max_le (by linarith) hcI.le)⟩
  have hab : (P.card : ℚ) * a + (I.card : ℚ) * b = t := by
    by_cases hpt : (P.card : ℚ) ≤ t
    · have heq : m = t := max_eq_right hpt
      rw [show a = 1 by simp [a, heq, ht'.ne'], show (I.card : ℚ) * b = t - P.card by
        dsimp [b]; rw [max_eq_left (sub_nonneg.mpr hpt), mul_div_cancel₀ _ hcI.ne']]
      ring
    · have hpt' : t ≤ (P.card : ℚ) := le_of_not_ge hpt
      have heq : m = P.card := max_eq_left hpt'
      rw [show b = 0 by simp [b, max_eq_right (sub_nonpos.mpr hpt')], mul_zero, add_zero]
      dsimp [a]
      rw [heq, mul_div_cancel₀ _ (ht'.trans_le hpt').ne']
  let w : V → ℚ := fun x => (if x ∈ P then a else 0) + (if x ∈ I then b else 0) +
    (if x ∈ B then 1 else 0)
  have wbox (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    by_cases hx : x ∈ P
    · have hy : x ∉ I := fun h => Finset.disjoint_left.mp hPI hx h
      have hz : x ∉ B := fun h => Finset.disjoint_left.mp hpB hx h
      simp [w, hx, hy, hz, ha]
    · by_cases hy : x ∈ I
      · have hz : x ∉ B := fun h => Finset.disjoint_left.mp hiB hy h
        simp [w, hx, hy, hz, hb]
      · by_cases hz : x ∈ B <;> simp [w, hx, hy, hz]
  have wmass : (∑ x, w x) = (Fintype.card V : ℚ) / 2 := by
    simp [w, Finset.sum_add_distrib, hab, t]
  have hfloor : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) / 2 := by
    have hn : 2 * (Fintype.card V / 2) ≤ Fintype.card V := by omega
    have hn' : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
    linarith
  have noB : ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y :=
    fun _ hx _ hy hxy => hB hx hy hxy.ne hxy
  have wcost : (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
      2 * (cross G P B : ℚ) * a + 2 * (cross G I B : ℚ) * b := by
    dsimp only [w]
    simp_rw [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, weight_term]
    have fold (S T : Finset V) : (∑ x ∈ S, #(T.filter (G.Adj x))) = cross G S T := rfl
    simp only [fold, cross_empty G P P (fun x hx y hy => noX x (pX hx) y (pX hy)),
      cross_empty G I I (fun x hx y hy => noX x (iX hx) y (iX hy)),
      cross_empty G P I (fun x hx y hy => noX x (pX hx) y (iX hy)),
      cross_empty G I P (fun x hx y hy => noX x (iX hx) y (pX hy)), cross_empty G B B noB]
    have hBP : cross G B P = cross G P B := cross_comm G B P
    have hBI : cross G B I = cross G I B := cross_comm G B I
    rw [hBP, hBI]
    push_cast
    ring
  have h := cut w wbox (wmass ▸ hfloor)
  rw [wcost] at h
  have hbudget : (Fintype.card V : ℚ)^2 + 50 * (G.induce (A : Set V)).edgeSet.ncard * a <
      50 * k * t := by
    nlinarith only [h, mul_le_mul_of_nonneg_right hpq ha.1, mul_le_mul_of_nonneg_right hiq' hb.1,
      congrArg (fun x : ℚ => (k : ℚ) * x) hab]
  have ham : a * m = t := div_mul_cancel₀ _ hm'.ne'
  calc
    _ = ((Fintype.card V : ℚ)^2 + 50 * (G.induce (A : Set V)).edgeSet.ncard * a) * m := by
      change (Fintype.card V : ℚ)^2 * m + 50 * (G.induce (A : Set V)).edgeSet.ncard * t = _
      rw [← ham]
      ring
    _ < _ := mul_lt_mul_of_pos_right hbudget hm'

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let N := G.neighborSet; let d x := (N x).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let X := N v; let Y := N (g 0).1
  let A := X ∪ Y; let B := {x | c x = c v}; let b := B.ncard
  let t := (n : ℚ) / 2 - b; let p := max ((X \ Y).ncard : ℚ) t
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*d u → 3*n^2 < 25*G.edgeSet.ncard → 8 * G.edgeSet.ncard ≤ n ^ 2 →
  4 * G.edgeSet.ncard ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → (∀ x, 10*d x < 3*n) →
  (∀ i, let s := ({x | c x = i} : Set V).ncard; 4*n < 13*s ∧ n < 2*(d u+s)) →
  (∀ J, G.IsIndepSet J → 8 * J.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i+1)).1 ∧ 4 * d (g i).1 ≤ n) → Function.Injective g →
  (∀ x : V, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
  c (g 0).1 = c v ∧ c (g 1).1 = c u ∧ c (g 3).1 = c u ∧
    c (g 2).1 ≠ c u ∧ c (g 2).1 ≠ c v ∧ c (g 4).1 = c (g 2).1 →
  (X ∩ Y).Nonempty → 178 * n < 325 * (b + d v) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  (n : ℚ)^2 * b < 50 * ((E A : ℚ) * b + ((n : ℚ) / 2 - A.ncard) *
    ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x))) →
  (n : ℚ)^2 * p + 50 * E A * t < 50 * d u * t * p →
  2 * (b + Y.ncard) < n →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let N := G.neighborSet; let d x := (N x).ncard
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let X := N v; let Y := N (g 0).1
  let A := X ∪ Y; let B := {x | c x = c v}; let b := B.ncard
  let t := (n : ℚ) / 2 - b; let p := max ((X \ Y).ncard : ℚ) t
  let q := max ((Y \ X).ncard : ℚ) t
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v → 41*n < 250*d u → 3*n^2 < 25*G.edgeSet.ncard → 8 * G.edgeSet.ncard ≤ n ^ 2 →
  4 * G.edgeSet.ncard ≤ n * (d u + d v) →
  (∀ x y, G.Adj x y → d x + d y ≤ d u + d v) →
  d u + d v + R.ncard = n → n ≤ 2 * R.ncard → 25 * R.ncard < 13 * n →
  n ^ 2 < 50 * E R → 200 * E R < 9 * n ^ 2 → (∀ x, 10*d x < 3*n) →
  (∀ i, let s := ({x | c x = i} : Set V).ncard; 4*n < 13*s ∧ n < 2*(d u+s)) →
  (∀ J, G.IsIndepSet J → 8 * J.ncard < 3 * n) →
  (∀ x y, ¬ G.Adj x y → 2 * (N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i+1)).1 ∧ 4 * d (g i).1 ≤ n) → Function.Injective g →
  (∀ x : V, #(univ.filter fun i : Fin 5 => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
  c (g 0).1 = c v ∧ c (g 1).1 = c u ∧ c (g 3).1 = c u ∧
    c (g 2).1 ≠ c u ∧ c (g 2).1 ≠ c v ∧ c (g 4).1 = c (g 2).1 →
  (X ∩ Y).Nonempty → 178 * n < 325 * (b + d v) →
  (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
    (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
  (n : ℚ)^2 * b < 50 * ((E A : ℚ) * b + ((n : ℚ) / 2 - A.ncard) *
    ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x))) →
  (n : ℚ)^2 * p + 50 * E A * t < 50 * d u * t * p →
  n ≤ 2 * (b + Y.ncard) →
  (n : ℚ)^2 * q + 50 * E A * t < 50 * ((d u + d v : ℚ) - Y.ncard) * t * q →
  ∃ S : Set V, n ≤ 2 * S.ncard + 1 ∧ 50 * E S ≤ n ^ 2

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hsmall hlarge V instV G instG c u v g n e N d E R A B q ht huv hdu h41 hlo hhi
    h4 hmax hcard hhalf hsize hrlo hrhi hdeg hcolor hind hpair hcycle hinj hfilter hreplace
    hlow hcanonical hmixed hcut hroom hanchor hover
  classical
  let X := N v
  let Y := N (g 0).1
  have hAX : (↑(X.toFinset ∪ Y.toFinset) : Set V) = A := by
    rw [Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset]
  have hAY : (↑(Y.toFinset ∪ X.toFinset) : Set V) = A := by
    rw [Finset.union_comm, hAX]
  have hEX := congrArg E hAX
  have hEY := congrArg E hAY
  have hB : G.IsIndepSet B := fun _ hx _ hy _ hxy => c.valid hxy (hx.trans hy.symm)
  have hBX (x : V) (hx : c x = c v) : Disjoint (N x) B := by
    exact Set.disjoint_left.mpr fun _ hy hb => c.valid hy (hx.trans hb.symm)
  have hcv : c (g 0).1 = c v := hcanonical.1
  have hX : G.IsIndepSet X := G.isIndepSet_neighborSet_of_triangleFree ht v
  have hY : G.IsIndepSet Y := G.isIndepSet_neighborSet_of_triangleFree ht (g 0).1
  have hxB : Disjoint X B := hBX v rfl
  have hyB : Disjoint Y B := hBX _ hcv
  have hxB' : Disjoint X.toFinset B.toFinset := by
    rwa [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
  have hyB' : Disjoint Y.toFinset B.toFinset := by
    rwa [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
  have hover' : (X.toFinset ∩ Y.toFinset).Nonempty := by
    obtain ⟨x, hx, hy⟩ := hover
    exact ⟨x, Finset.mem_inter.mpr ⟨Set.mem_toFinset.mpr hx, Set.mem_toFinset.mpr hy⟩⟩
  have tpos : (0 : ℚ) < (n : ℚ) / 2 - B.ncard := by
    have hb : (8 : ℚ) * B.ncard < 3 * (n : ℚ) := by exact_mod_cast hind B hB
    linarith
  have hdvNat : 24 * n < 100 * d v := by
    have hnv : 0 < n := Fintype.card_pos_iff.mpr ⟨v⟩
    have hp : n * (d u + d v) ≤ n * (2 * d v) := by
      apply Nat.mul_le_mul_left
      omega
    have hmul : 12 * (n * n) < 25 * (n * (2 * d v)) := by
      nlinarith only [hlo, h4, hp]
    have hm : n * (12 * n) < n * (50 * d v) := by
      nlinarith only [hmul]
    have hs : 12 * n < 50 * d v := Nat.lt_of_mul_lt_mul_left hm
    omega
  have h178 : 178 * n < 325 * (B.ncard + d v) := by
    have h := hcolor (c v)
    change 4 * n < 13 * B.ncard at h
    omega
  have hroomX : (n : ℚ) / 2 ≤ (B.toFinset.card : ℚ) + X.toFinset.card := by
    have h : n < 2 * (B.ncard + X.ncard) := by
      have hr := hroom (c v)
      change n < 2 * (d u + B.ncard) at hr
      change n < 2 * (B.ncard + d v)
      omega
    rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
    have h' : (n : ℚ) < 2 * ((B.ncard : ℚ) + X.ncard) := by exact_mod_cast h
    linarith
  have hXbudget (x : V) (hx : x ∈ X.toFinset) : d x ≤ d u := by
    have h := hmax _ _ ((Set.mem_toFinset (s := X)).mp hx)
    omega
  have hcutX := exclusive_bound G X.toFinset Y.toFinset B.toFinset (d u)
    (by simpa only [Set.coe_toFinset] using hX) (by simpa only [Set.coe_toFinset] using hY)
    (by simpa only [Set.coe_toFinset] using hB) hxB' hyB' hXbudget hover'
    (by simpa only [← Set.ncard_eq_toFinset_card'] using tpos) hroomX hcut
  dsimp only at hcutX
  simp only [← Set.ncard_coe_finset, Finset.coe_sdiff, Set.coe_toFinset] at hcutX
  rw [show (G.induce (↑(X.toFinset ∪ Y.toFinset) : Set V)).edgeSet.ncard = E A from hEX]
    at hcutX
  have hcs := fun i => And.intro (hcolor i) (hroom i)
  have hcg := fun i => And.intro (hcycle i) (hlow i)
  obtain ⟨h0,h1,h2,h3,h4',h5⟩ := hcanonical
  have hcgcolor := And.intro h0 (And.intro h1 (And.intro h4' (And.intro h2 (And.intro h3 h5))))
  by_cases hsplit : n ≤ 2 * (B.ncard + Y.ncard)
  · have hroomY : (n : ℚ) / 2 ≤ (B.toFinset.card : ℚ) + Y.toFinset.card := by
      rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']
      have h' : (n : ℚ) ≤ 2 * ((B.ncard : ℚ) + Y.ncard) := by exact_mod_cast hsplit
      linarith
    have hydegree : d (g 0).1 ≤ d u + d v := by
      have ha := hmax _ _ (hcycle 0)
      omega
    have hYbudget (x : V) (hx : x ∈ Y.toFinset) : d x ≤ d u + d v - Y.ncard := by
      have h := hmax _ _ ((Set.mem_toFinset (s := Y)).mp hx)
      change d x ≤ d u + d v - d (g 0).1
      omega
    have hcutY := exclusive_bound G Y.toFinset X.toFinset B.toFinset (d u + d v - Y.ncard)
      (by simpa only [Set.coe_toFinset] using hY) (by simpa only [Set.coe_toFinset] using hX)
      (by simpa only [Set.coe_toFinset] using hB) hyB' hxB' hYbudget
      (by simpa only [Finset.inter_comm] using hover')
      (by simpa only [← Set.ncard_eq_toFinset_card'] using tpos) hroomY hcut
    dsimp only at hcutY
    have hkq : ((d u + d v - Y.ncard : ℕ) : ℚ) = (d u + d v : ℚ) - Y.ncard := by
      simp only [Nat.cast_sub (show Y.ncard ≤ d u + d v from hydegree), Nat.cast_add]
    simp only [← Set.ncard_coe_finset, Finset.coe_sdiff, Set.coe_toFinset] at hcutY
    rw [show (G.induce (↑(Y.toFinset ∪ X.toFinset) : Set V)).edgeSet.ncard = E A from hEY, hkq]
      at hcutY
    exact hlarge V G c u v g ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi hdeg hcs hind hpair
      hcg hinj hfilter hreplace hcgcolor hover h178 hcut hanchor hcutX hsplit hcutY
  · exact hsmall V G c u v g ht huv hdu h41 hlo hhi h4 hmax hcard hhalf hsize hrlo hrhi hdeg hcs hind hpair
      hcg hinj hfilter hreplace hcgcolor hover h178 hcut hanchor hcutX (lt_of_not_ge hsplit)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
