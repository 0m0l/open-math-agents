import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1

/-!
Split on whether the color of v and the neighborhood of g 0 reach half.
For each bipartite pair, retain arbitrary subsets of both sides. If the
subsets reach half, keep one side and scale the other to get an edge bound.
-/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1

private lemma cross_comm {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) :
    ∑ x ∈ A, #(B.filter (G.Adj x)) = ∑ x ∈ B, #(A.filter (G.Adj x)) := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp only [G.adj_comm]

private lemma cross_zero {V : Type} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) (hA : G.IsIndepSet (A : Set V)) :
    ∑ x ∈ A, #(A.filter (G.Adj x)) = 0 := by
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun y hy hxy => hA hx hy hxy.ne hxy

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

private lemma weighted_pair {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A B : Finset V) (s t : ℚ) :
    let w := fun x => (if x ∈ A then s else 0) + (if x ∈ B then t else 0)
    (∑ x : V, ∑ y : V, if G.Adj x y then w x * w y else 0) =
      ((∑ x ∈ A, #(A.filter (G.Adj x)) : ℕ) : ℚ) * s ^ 2 +
        2 * ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * s * t +
        ((∑ x ∈ B, #(B.filter (G.Adj x)) : ℕ) : ℚ) * t ^ 2 := by
  intro w
  dsimp only [w]
  simp_rw [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, weight_term, cross_comm G B A]
  ring

private lemma mixed_floor {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (A B : Finset V) (hAB : Disjoint A B) (hB : G.IsIndepSet (B : Set V))
    (hsmall : (A.card : ℚ) < (Fintype.card V : ℚ) / 2)
    (hlarge : (Fintype.card V : ℚ) / 2 ≤ (A.card : ℚ) + B.card) :
    (Fintype.card V : ℚ) ^ 2 * B.card <
      25 * ((∑ x ∈ A, #(A.filter (G.Adj x)) : ℕ) : ℚ) * B.card +
      50 * ((∑ x ∈ A, #(B.filter (G.Adj x)) : ℕ) : ℚ) * ((Fintype.card V : ℚ) / 2 - A.card) := by
  let t : ℚ := ((Fintype.card V : ℚ) / 2 - A.card) / B.card
  have hBpos : (0 : ℚ) < B.card := by linarith
  have ht : 0 ≤ t ∧ t ≤ 1 :=
    ⟨div_nonneg (by linarith) hBpos.le, (div_le_one hBpos).mpr (by linarith)⟩
  let w : V → ℚ := fun x => (if x ∈ A then 1 else 0) + (if x ∈ B then t else 0)
  have hbox (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    dsimp [w]
    by_cases ha : x ∈ A
    · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
      simp [ha, hb]
    · by_cases hb : x ∈ B <;> simp [ha, hb, ht.1, ht.2]
  have hmass : (∑ x, w x) = (Fintype.card V : ℚ) / 2 := by
    simp [w, Finset.sum_add_distrib, t, mul_div_cancel₀ _ hBpos.ne']
  have hfloor : ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) / 2 := by
    have hn : 2 * (Fintype.card V / 2) ≤ Fintype.card V := by omega
    have hn' : (2 : ℚ) * ((Fintype.card V / 2 : ℕ) : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast hn
    linarith
  have h := cut w hbox (hmass ▸ hfloor)
  rw [weighted_pair G A B 1 t, cross_zero G B hB] at h
  have hh := mul_lt_mul_of_pos_right h hBpos
  dsimp [t] at hh
  field_simp [hBpos.ne'] at hh
  nlinarith only [hh]

private lemma trimmed_floor {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ) ^ 2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (X Y : Set V) (hX : G.IsIndepSet X) (hY : G.IsIndepSet Y) (hd : Disjoint X Y)
    (hs : 2 * X.ncard < Fintype.card V)
    (hl : Fintype.card V ≤ 2 * (X.ncard + Y.ncard)) :
    (Fintype.card V : ℚ)^2 * Y.ncard <
      50 * (↑(∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x))) : ℚ) *
        ((Fintype.card V : ℚ)/2 - X.ncard) := by
  classical
  have hs' : (2 : ℚ) * X.ncard < Fintype.card V := by exact_mod_cast hs
  have hl' : (Fintype.card V : ℚ) ≤ 2 * ((X.ncard : ℚ) + Y.ncard) := by exact_mod_cast hl
  have hd' : Disjoint X.toFinset Y.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hd
  have h := mixed_floor G cut X.toFinset Y.toFinset hd' (by simpa only [Set.coe_toFinset] using hY)
    (by rw [← Set.ncard_eq_toFinset_card']; linarith)
    (by rw [← Set.ncard_eq_toFinset_card', ← Set.ncard_eq_toFinset_card']; linarith)
  have hx := cross_zero G X.toFinset (by simpa only [Set.coe_toFinset] using hX)
  simpa only [hx, Nat.cast_zero, mul_zero, zero_mul, zero_add, ← Set.ncard_eq_toFinset_card',
    mul_assoc] using h

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let z := (g 0).1
  let A := N v ∪ N z; let B := {x | c x = c v}
  let F (X Y : Set V) := ∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x))
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(d u+d v) →
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  d u+d v+R.ncard = n → n ≤ 2*R.ncard → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ x, 10*d x < 3*n) → (∀ i, 4*n < 13*{x | c x = i}.ncard) →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ x, #(univ.filter fun i => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ i, 4*d (g i).1 ≤ n) →
  c z = c v → c (g 1).1 = c u → c (g 3).1 = c u →
  c (g 2).1 = c (g 4).1 → c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  (∀ w : V → ℚ, (∀ x, 0≤w x ∧ w x≤1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
   (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
  (∀ i, n < 2*(d u+{x | c x = i}.ncard)) →
  Disjoint (N v) (N z) → A.ncard = d v+d z → 2*A.ncard < n → 178*n < 325*(B.ncard+d v) →
  (n : ℚ)^2 * B.ncard < 50 * ((E A : ℚ) * B.ncard + ((n : ℚ) / 2 - A.ncard) *
   ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x))) →
  2*(B.ncard+d z) < n → 26*d z < 5*n →
  (∀ X Y, (X ⊆ B ∧ Y ⊆ N v ∨ Y ⊆ B ∧ X ⊆ N v) → n ≤ 2*(X.ncard+Y.ncard) →
   (n : ℚ)^2*Y.ncard < 50*(F X Y : ℚ)*((n : ℚ)/2-X.ncard)) →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (c : G.Coloring (Fin 3)) (u v : V)
  (g : Fin 5 → (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V)),
  let n := Fintype.card V; let e := G.edgeSet.ncard; let N := G.neighborSet
  let d x := (N x).ncard; let E S := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u ∪ N v); let z := (g 0).1
  let A := N v ∪ N z; let B := {x | c x = c v}
  let F (X Y : Set V) := ∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x))
  G.CliqueFree 3 → G.Adj u v → d u ≤ d v →
  3*n^2 < 25*e → 8*e ≤ n^2 → 4*e ≤ n*(d u+d v) →
  (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
  d u+d v+R.ncard = n → n ≤ 2*R.ncard → n^2 < 50*E R → 200*E R < 9*n^2 →
  (∀ x, 10*d x < 3*n) → (∀ i, 4*n < 13*{x | c x = i}.ncard) →
  (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
  (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
  (∀ i, G.Adj (g i).1 (g (i+1)).1) → Function.Injective g →
  (∀ x, #(univ.filter fun i => G.Adj x (g i).1) ≤ 2) →
  (∀ (x : R) i, G.Adj (g (i-1)).1 x.1 → G.Adj (g (i+1)).1 x.1 → d x.1 ≤ d (g i).1) →
  (∀ i, 4*d (g i).1 ≤ n) →
  c z = c v → c (g 1).1 = c u → c (g 3).1 = c u →
  c (g 2).1 = c (g 4).1 → c (g 2).1 ≠ c u → c (g 2).1 ≠ c v →
  (∀ w : V → ℚ, (∀ x, 0≤w x ∧ w x≤1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
   (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →
  (∀ i, n < 2*(d u+{x | c x = i}.ncard)) →
  Disjoint (N v) (N z) → A.ncard = d v+d z → 2*A.ncard < n → 178*n < 325*(B.ncard+d v) →
  (n : ℚ)^2 * B.ncard < 50 * ((E A : ℚ) * B.ncard + ((n : ℚ) / 2 - A.ncard) *
   ∑ x ∈ A.toFinset, #(B.toFinset.filter (G.Adj x))) →
  n ≤ 2*(B.ncard+d z) →
  (∀ a, a = v ∨ a = z → ∀ X Y, (X ⊆ B ∧ Y ⊆ N a ∨ Y ⊆ B ∧ X ⊆ N a) →
   n ≤ 2*(X.ncard+Y.ncard) → (n : ℚ)^2*Y.ncard < 50*(F X Y : ℚ)*((n : ℚ)/2-X.ncard)) →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hSmall hLarge V instV G instG c u v g n e N d E R A B q
    htri huv hdu _h41 he hupper h4 hmax hR hhalf _hRsize hRE hREupper hdeg
    hclasses hind hpair hcycle hinj hfilter hreplace hlow hcolor _hmixed
    hcut hroom hanchor hdisj
  classical
  let z := (g 0).1
  rcases hcolor with ⟨h0, h1, h2u, h2v, h3, h4c⟩
  have hAsize : A.ncard = d v+d z :=
    Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hAsmall : 2*A.ncard < n := hpair v z fun h => c.valid h h0.symm
  have hcoverage : 178*n < 325*(B.ncard + d v) := by
    have hB : 4*n < 13*B.ncard := hclasses (c v)
    have hv : 6*n < 25*d v := by
      by_contra! hv
      have hm : 25*(d u+d v) ≤ 12*n := by omega
      nlinarith only [Nat.mul_le_mul_right n hm, h4, he]
    omega
  have floors (a : V) (hc : c a = c v) (X Y : Set V)
      (hXY : X ⊆ B ∧ Y ⊆ N a ∨ Y ⊆ B ∧ X ⊆ N a)
      (hcover : n ≤ 2*(X.ncard+Y.ncard)) :
      (n : ℚ)^2*Y.ncard < 50*(↑(∑ x ∈ X.toFinset, #(Y.toFinset.filter (G.Adj x))) : ℚ)*
        ((n : ℚ)/2-X.ncard) := by
    have hB : G.IsIndepSet B := fun x hx y hy _ hxy => c.valid hxy (hx.trans hy.symm)
    have hN : G.IsIndepSet (N a) := G.isIndepSet_neighborSet_of_triangleFree htri a
    have hBN : Disjoint B (N a) := Set.disjoint_left.mpr fun x hx hy => c.valid hy (hc.trans hx.symm)
    rcases hXY with ⟨hXB, hYN⟩ | ⟨hYB, hXN⟩
    · have hcard := Set.ncard_le_ncard hXB (Set.toFinite B)
      exact trimmed_floor G hcut X Y (hB.mono hXB) (hN.mono hYN)
        (hBN.mono hXB hYN) (by have := hind B hB; omega) hcover
    · have hcard := Set.ncard_le_ncard hXN (Set.toFinite (N a))
      have ha := hdeg a
      change 10*(N a).ncard < 3*n at ha
      exact trimmed_floor G hcut X Y (hN.mono hXN) (hB.mono hYB)
        (hBN.symm.mono hXN hYB) (by omega) hcover
  by_cases hcase : n ≤ 2*(B.ncard+d z)
  · exact hLarge V G c u v g htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
      hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c.symm h2u h2v
      hcut hroom hdisj hAsize hAsmall hcoverage hanchor hcase (by
        intro a ha
        rcases ha with ha | ha <;> subst a
        · exact floors v rfl
        · exact floors z h0)
  · have hcase' : 2*(B.ncard+d z) < n := by omega
    have hz : 26*d z < 5*n := by
      have hB : 4*n < 13*B.ncard := hclasses (c v)
      omega
    exact hSmall V G c u v g htri huv hdu he hupper h4 hmax hR hhalf hRE hREupper
      hdeg hclasses hind hpair hcycle hinj hfilter hreplace hlow h0 h1 h3 h4c.symm h2u h2v
      hcut hroom hdisj hAsize hAsmall hcoverage hanchor hcase' hz (floors v rfl)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
