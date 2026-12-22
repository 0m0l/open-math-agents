import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1

/-!
At the maximum degree-sum edge, either both endpoint color classes and
their own neighborhoods fall short of half, or one reaches half. In
the first case the other two colors exceed half and induce many edges.
In the second case a fractional cut bounds the edges between the
endpoint color class and its neighborhood.
-/

open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2
  (not_adj_of_cliqueFree_three two_mul_induce_edgeSet_ncard)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

private lemma endpoint_cut {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → Fin 4) (r : V) (hTF : G.CliqueFree 3)
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) (n : ℕ)
    (hr : 0 < (G.neighborSet r).ncard)
    (ha : ({x | c x = c r} : Set V).ncard ≤ n / 2)
    (hk : n / 2 ≤ ({x | c x = c r} : Set V).ncard + (G.neighborSet r).ncard)
    (hcut : ∀ t : ℚ, 0 ≤ t → t ≤ 1 →
      ((n / 2 : ℕ) : ℚ) ≤ ∑ x, (if c x = c r then 1 else if G.Adj r x then t else 0) →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then
        (if c x = c r then 1 else if G.Adj r x then t else 0) *
        (if c y = c r then 1 else if G.Adj r y then t else 0) else 0)) :
    n^2 * (G.neighborSet r).ncard <
      50 * (n / 2 - ({x | c x = c r} : Set V).ncard) *
        (G.induce ({x | c x = c r} ∪ G.neighborSet r)).edgeSet.ncard := by
  classical
  let A : Finset V := Finset.univ.filter (fun x => c x = c r)
  let B : Finset V := Finset.univ.filter (G.Adj r)
  let S := A ∪ B
  have hA : (A : Set V) = {x | c x = c r} := by ext x; simp [A]
  have hB : (B : Set V) = G.neighborSet r := by ext x; simp [B]
  have hS : (S : Set V) = {x | c x = c r} ∪ G.neighborSet r := by
    simp [S, hA, hB]
  rw [← hA, Set.ncard_coe_finset] at ha
  rw [← hA, ← hB, Set.ncard_coe_finset, Set.ncard_coe_finset] at hk
  rw [← hB, Set.ncard_coe_finset] at hr
  rw [← hS, ← hB, ← hA, Set.ncard_coe_finset, Set.ncard_coe_finset]
  let t : ℚ := ((n / 2 - A.card : ℕ) : ℚ) / B.card
  have hBpos : (0 : ℚ) < B.card := by exact_mod_cast hr
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hBpos.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hBpos).mpr (by norm_cast; omega)
  have htB : t * B.card = ((n / 2 - A.card : ℕ) : ℚ) :=
    div_mul_cancel₀ _ hBpos.ne'
  let w : V → ℚ := fun x => if c x = c r then 1 else if G.Adj r x then t else 0
  have hw (x : V) : w x = (if x ∈ A then 1 else 0) + (if x ∈ B then t else 0) := by
    by_cases ha' : c x = c r
    · have hb' : ¬ G.Adj r x := fun h => hc r x h ha'.symm
      simp [w, A, B, ha', hb']
    · simp [w, A, B, ha']
  have hmass : ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x := by
    simp_rw [hw]
    rw [Finset.sum_add_distrib]
    have hsA : (∑ x : V, if x ∈ A then (1 : ℚ) else 0) = A.card := by
      rw [← Finset.sum_filter]
      simp
    have hsB : (∑ x : V, if x ∈ B then t else 0) = t * B.card := by
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul, mul_comm]
    rw [hsA, hsB, htB]
    exact_mod_cast (show n / 2 ≤ A.card + (n / 2 - A.card) by omega)
  have hterm (x y : V) :
      (if G.Adj x y then w x * w y else 0) =
        t * (if x ∈ S ∧ (y ∈ S ∧ G.Adj x y) then 1 else 0) := by
    by_cases he : G.Adj x y
    · by_cases hxa : c x = c r
      · have hya : c y ≠ c r := fun h => hc x y he (hxa.trans h.symm)
        simp [w, A, B, S, he, hxa, hya]
      · by_cases hya : c y = c r
        · simp [w, A, B, S, he, hxa, hya]
        · have hnb : ¬ (G.Adj r x ∧ G.Adj r y) := fun h =>
            not_adj_of_cliqueFree_three hTF h.1 he h.2
          by_cases hx : G.Adj r x <;> by_cases hy : G.Adj r y <;>
            simp_all [w, A, B, S]
    · simp [he]
  have hcount : (∑ x : V, ∑ y : V, if x ∈ S ∧ (y ∈ S ∧ G.Adj x y) then (1 : ℚ) else 0) =
      2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ) := by
    have hrow (x : V) : (∑ y : V, if x ∈ S ∧ (y ∈ S ∧ G.Adj x y) then (1 : ℚ) else 0) =
        if x ∈ S then ((S.filter (G.Adj x)).card : ℚ) else 0 := by
      by_cases hx : x ∈ S
      · simp only [hx, true_and, if_true]
        rw [← Finset.sum_filter]
        have hf : Finset.univ.filter (fun y => y ∈ S ∧ G.Adj x y) = S.filter (G.Adj x) := by
          ext y
          simp
        rw [hf]
        simp
      · simp [hx]
    simp_rw [hrow]
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact_mod_cast (two_mul_induce_edgeSet_ncard G S).symm
  have hq := hcut t ht0 ht1 hmass
  change (n : ℚ)^2 < 25 * (∑ x, ∑ y, if G.Adj x y then w x*w y else 0) at hq
  simp_rw [hterm, ← Finset.mul_sum] at hq
  rw [hcount] at hq
  have hm := mul_lt_mul_of_pos_right hq hBpos
  calc
    n^2 * B.card < 50 * (n / 2 - A.card) * (G.induce (S : Set V)).edgeSet.ncard := by
      have hcancel : 25 * (t * (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ))) * B.card =
          50 * ((n / 2 - A.card : ℕ) : ℚ) * (G.induce (S : Set V)).edgeSet.ncard := by
        rw [← htB]
        ring
      rw [hcancel] at hm
      exact_mod_cast hm

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : G.Coloring (Fin 4)) (i : Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let D := c.colorClass
    let C := fun j => (D j).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 9*e → 8*e ≤ n^2 → ¬ G.Colorable 3 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 125*(d x+d y) < 89*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    250*E (N u ∪ N v)ᶜ < 11*n^2 → ¬(G.induce (N u ∪ N v)ᶜ).Colorable 1 →
    (let q := E (N u ∪ N v)
     n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
    (∃ s t, G.Adj s t ∧ 2*(d s+d t) < n) →
    (∀ x y, G.Adj x y → 2*(d x+d y) < n → n^2 < 50*E (Set.univ \ (N x ∪ N y))) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (21 ≤ n → ∃ a b p q, a ≠ p ∧ b ≠ q ∧ G.Adj a b ∧ G.Adj b p ∧ G.Adj p q ∧ G.Adj q a) →
    (∀ (a : G.Coloring (Fin 4)) j, C i ≤ (a.colorClass j).ncard) →
    (∀ x, c x = i → ∀ j ≠ i, ∃ y, G.Adj x y ∧ c y = j) →
    n < 8*C i →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ w : V → ℚ, (∀ x, w x ∈ Set.Icc 0 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →

    (∀ x ∈ ({u,v} : Set V), C (c x)+d x < n/2) →
    (∀ x ∈ ({u,v} : Set V), n^2/50 < E (D (c x) ∪ N x)ᶜ) →
    n^2/50 < E (D (c u) ∪ D (c v))ᶜ → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (c : G.Coloring (Fin 4)) (i : Fin 4),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let D := c.colorClass
    let C := fun j => (D j).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 9*e → 8*e ≤ n^2 → ¬ G.Colorable 3 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 8*I.ncard < 3*n) →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 125*(d x+d y) < 89*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 93*n < 500*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    250*E (N u ∪ N v)ᶜ < 11*n^2 → ¬(G.induce (N u ∪ N v)ᶜ).Colorable 1 →
    (let q := E (N u ∪ N v)
     n^2*d v < 25*q*(n-2*d u) ∧ n^2*d u < 25*q*(n-2*d v)) →
    (∃ s t, G.Adj s t ∧ 2*(d s+d t) < n) →
    (∀ x y, G.Adj x y → 2*(d x+d y) < n → n^2 < 50*E (Set.univ \ (N x ∪ N y))) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧ n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (21 ≤ n → ∃ a b p q, a ≠ p ∧ b ≠ q ∧ G.Adj a b ∧ G.Adj b p ∧ G.Adj p q ∧ G.Adj q a) →
    (∀ (a : G.Coloring (Fin 4)) j, C i ≤ (a.colorClass j).ncard) →
    (∀ x, c x = i → ∀ j ≠ i, ∃ y, G.Adj x y ∧ c y = j) →
    n < 8*C i →
    (∀ S : Set V, n ≤ 2*S.ncard+1 → n^2/50 < E S) →
    (∀ w : V → ℚ, (∀ x, w x ∈ Set.Icc 0 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then w x*w y else 0) →

    (∃ x ∈ ({u,v} : Set V), n/2 ≤ C (c x)+d x) →
    (∀ x, 0 < d x → n/2 ≤ C (c x)+d x →
      n^2*d x < 50*(n/2-C (c x))*E (D (c x) ∪ N x)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 V _ G _ u v s t c i
  dsimp only
  intro htf hn helo hehi h3 hm hind h5 hpair hq hc hcomp hlo hcap
    huv huvle hmass hdu hmax hR hR1 hcuts hst hstlo hlight htri hcycle hmin hsat hs hset hw
  let D := c.colorClass
  let C := fun j => (D j).ncard
  let d := fun x => (G.neighborSet x).ncard
  let n := Fintype.card V
  have hclass (x : V) : C (c x) ≤ n / 2 := by
    have h := hind (D (c x)) (c.isIndepSet_colorClass (c x))
    change 8 * C (c x) < 3*n at h
    omega
  rw [← Set.compl_eq_univ_sdiff] at hR hR1
  by_cases hreach : ∃ x ∈ ({u,v} : Set V), n/2 ≤ C (c x)+d x
  · have hcut (x : V) (hd : 0 < d x) (hsize : n/2 ≤ C (c x)+d x) :
        n^2*d x < 50*(n/2-C (c x))*(G.induce (D (c x) ∪ G.neighborSet x)).edgeSet.ncard :=
      endpoint_cut G c x htf (fun _ _ => c.valid) n hd (hclass x) hsize
        (fun a ha ha' => hw (fun y => if c y = c x then 1 else if G.Adj x y then a else 0) (by
          intro y
          by_cases hy : c y = c x <;> by_cases hy' : G.Adj x y <;>
            simp [hy, hy', ha, ha']))
    exact h2 V G u v c i htf hn helo hehi h3 hm hind h5 hpair hq hc hcomp hlo hcap
      huv huvle hmass hdu hmax hR hR1 hcuts ⟨s,t,hst,hstlo⟩ hlight htri hcycle hmin hsat hs
      hset hw hreach hcut
  · push Not at hreach
    have hu := hreach u (by simp)
    have hv := hreach v (by simp)
    have hpairSize : (D (c u) ∪ D (c v)).ncard ≤ C (c u) + C (c v) :=
      Set.ncard_union_le _ _
    have hsum := Set.ncard_add_ncard_compl (D (c u) ∪ D (c v))
    rw [Nat.card_eq_fintype_card] at hsum
    change n < 2*(d u + d v) at hmass
    have hsize : n ≤ 2*((D (c u) ∪ D (c v))ᶜ).ncard+1 := by omega
    have hlocal (x : V) (hx : x ∈ ({u,v} : Set V)) :
        n^2/50 < (G.induce (D (c x) ∪ G.neighborSet x)ᶜ).edgeSet.ncard := by
      have hle : (D (c x) ∪ G.neighborSet x).ncard ≤ C (c x) + d x :=
        Set.ncard_union_le _ _
      have hsx := Set.ncard_add_ncard_compl (D (c x) ∪ G.neighborSet x)
      rw [Nat.card_eq_fintype_card] at hsx
      have hlt := hreach x hx
      apply hset
      omega
    exact h1 V G u v c i htf hn helo hehi h3 hm hind h5 hpair hq hc hcomp hlo hcap
      huv huvle hmass hdu hmax hR hR1 hcuts ⟨s,t,hst,hstlo⟩ hlight htri hcycle hmin hsat hs
      hset hw hreach hlocal (hset _ hsize)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
