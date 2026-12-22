import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1

/-!
Both large color classes reach half the vertices when joined with their endpoint's
neighborhood. Taking the full color class and just enough of that neighborhood
gives a weighted edge lower bound for each of the two possible color orders.
-/

open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1

private lemma endpoint_cut {V : Type} [Fintype V] (G : SimpleGraph V)
    (c : V → Fin 3) (r : V) (hTF : G.CliqueFree 3)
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
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let k := n / 2
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V)
    let a := fun i => (C i).ncard
    let p := fun x => (c x, decide (G.Adj u x), decide (G.Adj v x))
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5*a 0 < 2*n → n < 5*a 2 →
    c u = 0 → c v = 1 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    1000*E (Set.univ \ (N u ∪ N v)) < 43*n^2 →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ w : Fin 3 × Bool × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      (k : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(k-a (c x))*E (C (c x) ∪ N x)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v : V),
    let n := Fintype.card V
    let k := n / 2
    let N := G.neighborSet
    let d := fun x => (N x).ncard
    let E := fun S => (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i => ({x | c x = i} : Set V)
    let a := fun i => (C i).ncard
    let p := fun x => (c x, decide (G.Adj u x), decide (G.Adj v x))
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2) + 931*n^3 < 14163*n*e →
    (∀ I : Set V, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → 5*a 0 < 2*n → n < 5*a 2 →
    c u = 1 → c v = 0 →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x + 1 = f y ∨ f y + 1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2) + n^3 →
    3*n*(∑ x, d x^2) + 8*e^2 < 2*n^2*e + 6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) →
    (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → n < 2*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    1000*E (Set.univ \ (N u ∪ N v)) < 43*n^2 →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ w : Fin 3 × Bool × Bool → ℚ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
      (k : ℚ) ≤ ∑ x, w (p x) →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w (p x)*w (p y) else 0)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(k-a (c x))*E (C (c x) ∪ N x)) →
    ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*E S ≤ n^2

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1.H2 := by
  classical
  intro h1 h2 V _ G c u v n e N d E a p hTF hn helo hehi hm hind hc
    h21 h10 h0 h2min hlarge hcycle hpair hm2 hm3 hcompl hδ hsum huv horder
    hheavy hdu hmax hR hlight htriple hC4 hcut
  let C : Fin 3 → Set V := fun i => {x | c x = i}
  have htot : a 0 + a 1 + a 2 = n := by
    let Q : Fin 3 → Finset V := fun i => Finset.univ.filter (fun x => c x = i)
    have hQ (i : Fin 3) : a i = (Q i).card := by
      have heq : C i = (Q i : Set V) := by ext x; simp [C, Q]
      change (C i).ncard = _
      rw [heq, Set.ncard_coe_finset]
    simp only [hQ]
    have hsumQ := Finset.sum_card_fiberwise_eq_card_filter
      (Finset.univ : Finset V) (Finset.univ : Finset (Fin 3)) c
    simpa [Q, Fin.sum_univ_three, n] using hsumQ
  have hor : (c u = 0 ∧ c v = 1) ∨ (c u = 1 ∧ c v = 0) := by
    have hne := hc u v huv
    have hu : c u ≠ 2 := fun h => hlarge (Or.inl h)
    have hv : c v ≠ 2 := fun h => hlarge (Or.inr h)
    revert hu hv hne
    generalize c u = i
    generalize c v = j
    fin_cases i <;> fin_cases j <;> decide
  have hmass (r : V) (hcolor : c r = 0 ∨ c r = 1) (hdr : 26*n < 125*d r) :
      a (c r) ≤ n/2 ∧ n/2 ≤ a (c r) + d r := by
    have ha1 : 3*n < 10*a 1 := by omega
    rcases hcolor with hcolor | hcolor <;> rw [hcolor] <;> omega
  have hdv : 26*n < 125*d v := by omega
  have hcutu (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :=
    hcut (fun i => if i.1 = c u then 1 else if i.2.1 then t else 0)
      (fun i => by
        split
        · norm_num
        · split
          · exact ⟨ht0, ht1⟩
          · exact ⟨le_rfl, zero_le_one⟩)
  have hcutv (t : ℚ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :=
    hcut (fun i => if i.1 = c v then 1 else if i.2.2 then t else 0)
      (fun i => by
        split
        · norm_num
        · split
          · exact ⟨ht0, ht1⟩
          · exact ⟨le_rfl, zero_le_one⟩)
  have hb (x : V) (hx : x ∈ ({u,v} : Set V)) :
      n^2 * d x < 50 * (n / 2 - a (c x)) * E (C (c x) ∪ N x) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with heq | heq
    · rw [heq]
      obtain ⟨ha, hk⟩ := hmass u (hor.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) hdu
      exact endpoint_cut G c u hTF hc n (show 0 < d u by omega) ha hk
        (fun t ht0 ht1 => by simpa [p] using hcutu t ht0 ht1)
    · rw [heq]
      obtain ⟨ha, hk⟩ := hmass v (hor.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2)) hdv
      exact endpoint_cut G c v hTF hc n (show 0 < d v by omega) ha hk
        (fun t ht0 ht1 => by simpa [p] using hcutv t ht0 ht1)
  rcases hor with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · exact h1 V G c u v hTF hn helo hehi hm hind hc h21 h10 h0 h2min hu hv
      hcycle hpair hm2 hm3 hcompl hδ hsum huv horder hheavy hdu hmax hR hlight htriple hC4 hcut hb
  · exact h2 V G c u v hTF hn helo hehi hm hind hc h21 h10 h0 h2min hu hv
      hcycle hpair hm2 hm3 hcompl hδ hsum huv horder hheavy hdu hmax hR hlight htriple hC4 hcut hb

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1
