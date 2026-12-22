import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1

/-!
For any two color classes that reach half the vertices, take one full class
and give the other a constant weight to reach exactly floor(n/2).
Split on whether the color of u reaches this size with a nonendpoint color.
-/

open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1

private lemma pair_cut {V : Type} [Fintype V] (G : SimpleGraph V)
    (C : G.Coloring (Fin 4)) (i j : Fin 4) (hij : i ≠ j)
    (n : ℕ) (hpos : 0 < (C.colorClass j).ncard)
    (ha : (C.colorClass i).ncard ≤ n / 2)
    (hcover : n / 2 ≤ (C.colorClass i).ncard + (C.colorClass j).ncard)
    (hcut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) :
    n^2 * (C.colorClass j).ncard <
      50 * (n / 2 - (C.colorClass i).ncard) *
        (G.induce (C.colorClass i ∪ C.colorClass j)).edgeSet.ncard := by
  classical
  let A := (C.colorClass i).toFinset
  let B := (C.colorClass j).toFinset
  let S := A ∪ B
  have hA : (A : Set V) = C.colorClass i := Set.coe_toFinset _
  have hB : (B : Set V) = C.colorClass j := Set.coe_toFinset _
  have hS : (S : Set V) = C.colorClass i ∪ C.colorClass j := by simp [S, hA, hB]
  rw [← hA, Set.ncard_coe_finset] at ha
  rw [← hA, ← hB, Set.ncard_coe_finset, Set.ncard_coe_finset] at hcover
  rw [← hB, Set.ncard_coe_finset] at hpos
  rw [← hS, ← hA, ← hB, Set.ncard_coe_finset, Set.ncard_coe_finset]
  let t : ℚ := ((n / 2 - A.card : ℕ) : ℚ) / B.card
  have hBpos : (0 : ℚ) < B.card := by exact_mod_cast hpos
  have ht0 : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hBpos.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hBpos).mpr (by norm_cast; omega)
  have htB : t * B.card = ((n / 2 - A.card : ℕ) : ℚ) :=
    div_mul_cancel₀ _ hBpos.ne'
  let w : V → ℚ := fun x => if C x = i then 1 else if C x = j then t else 0
  have hbox (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    dsimp only [w]
    split_ifs <;> constructor <;> linarith
  have hmemA (x : V) : x ∈ A ↔ C x = i := by
    change x ∈ (A : Set V) ↔ _
    rw [hA]
    rfl
  have hmemB (x : V) : x ∈ B ↔ C x = j := by
    change x ∈ (B : Set V) ↔ _
    rw [hB]
    rfl
  have hw (x : V) : w x = (if x ∈ A then 1 else 0) + (if x ∈ B then t else 0) := by
    by_cases hx : C x = i
    · simp [w, hmemA, hmemB, hx, hij]
    · simp [w, hmemA, hmemB, hx]
  have hmass : ((n / 2 : ℕ) : ℚ) ≤ ∑ x, w x := by
    simp_rw [hw]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_one, mul_comm (B.card : ℚ) t, htB]
    exact_mod_cast (show n / 2 ≤ A.card + (n / 2 - A.card) by omega)
  have hterm (x y : V) :
      (if G.Adj x y then w x * w y else 0) =
        t * (if x ∈ S ∧ (y ∈ S ∧ G.Adj x y) then 1 else 0) := by
    by_cases he : G.Adj x y
    · have hne := C.valid he
      by_cases hxi : C x = i
      · have hyi : C y ≠ i := fun hh => hne (hxi.trans hh.symm)
        simp [w, S, hmemA, hmemB, he, hxi, hyi]
      · by_cases hyi : C y = i
        · simp [w, S, hmemA, hmemB, he, hxi, hyi]
        · by_cases hxj : C x = j
          · have hyj : C y ≠ j := fun hh => hne (hxj.trans hh.symm)
            simp [w, S, hmemA, hmemB, he, hyi, hxj, hyj]
          · simp [w, S, hmemA, hmemB, he, hxi, hyi, hxj]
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
  have hq := hcut w hbox hmass
  simp_rw [hterm, ← Finset.mul_sum] at hq
  rw [hcount] at hq
  have hm := mul_lt_mul_of_pos_right hq hBpos
  have hcancel : 25 * (t * (2 * ((G.induce (S : Set V)).edgeSet.ncard : ℚ))) * B.card =
      50 * ((n / 2 - A.card : ℕ) : ℚ) * (G.induce (S : Set V)).edgeSet.ncard := by
    rw [← htB]
    ring
  rw [hcancel] at hm
  exact_mod_cast hm

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C : G.Coloring (Fin 4)) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let a i := (C.colorClass i).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    ¬ G.Colorable 3 → Function.Surjective C →
    (∀ x j, C x ≠ j → a (C x) ≤ a j → ∃ y, C y = j ∧ G.Adj x y) →
    2*(a (C u)+a (C v)) < n →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) → (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    (G.Adj u v ∧ d u ≤ d v ∧ n < 2*(d u+d v) ∧ 26*n < 125*d u ∧
      (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) ∧ 1000*E R < 43*n^2) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ i j, i ≠ j → n/2 ≤ a i+a j →
      n^2*a j < 50*(n/2-a i)*E (C.colorClass i ∪ C.colorClass j)) →
    (∃ j, j ≠ C u ∧ j ≠ C v ∧ n/2 ≤ a (C u)+a j) →
    ∃ S : Set V, 2*S.ncard+1 ≥ n ∧ 50*E S ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (C : G.Coloring (Fin 4)) (u v : V),
    let n := Fintype.card V
    let N := G.neighborSet
    let d x := (N x).ncard
    let E S := (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let R := Set.univ \ (N u ∪ N v)
    let a i := (C.colorClass i).ncard
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    ¬ G.Colorable 3 → Function.Surjective C →
    (∀ x j, C x ≠ j → a (C x) ≤ a j → ∃ y, C y = j ∧ G.Adj x y) →
    2*(a (C u)+a (C v)) < n →
    (¬ ∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∃ x, 4*d x < n) → (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    (G.Adj u v ∧ d u ≤ d v ∧ n < 2*(d u+d v) ∧ 26*n < 125*d u ∧
      (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) ∧ 1000*E R < 43*n^2) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬ G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+(N x ∩ R).ncard+d u+d v ≤ 2*((n-1)/2)) →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) →
    (∀ i j, i ≠ j → n/2 ≤ a i+a j →
      n^2*a j < 50*(n/2-a i)*E (C.colorClass i ∪ C.colorClass j)) →
    (∀ j, j ≠ C u → j ≠ C v → a (C u)+a j < n/2) →
    ∃ S : Set V, 2*S.ncard+1 ≥ n ∧ 50*E S ≤ n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1.H2 := by
  classical
  intro h1 h2 V _ G C u v n N d E e R a hTF hn hlo hhi hm hind h3 hsurj
    hmove hsmall hcycle hpair hm2 hm3 hcomp hmin hsum hroot hlight htriple
    hc4 hrem hres hcut
  have hb (i : Fin 4) : a i ≤ n/2 := by
    have h := hind (C.colorClass i) (C.isIndepSet_colorClass i)
    change 5*a i < 2*n at h
    omega
  have hp (j : Fin 4) : 0 < a j := by
    obtain ⟨x, hx⟩ := hsurj j
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
  have hbound (i j : Fin 4) (hne : i ≠ j) (hc : n/2 ≤ a i+a j) :
      n^2*a j < 50*(n/2-a i)*E (C.colorClass i ∪ C.colorClass j) :=
    pair_cut G C i j hne n (hp j) (hb i) hc hcut
  by_cases h : ∃ j, j ≠ C u ∧ j ≠ C v ∧ n/2 ≤ a (C u)+a j
  · exact h1 V G C u v hTF hn hlo hhi hm hind h3 hsurj hmove hsmall hcycle hpair hm2 hm3
      hcomp hmin hsum hroot hlight htriple hc4 hrem hres hcut hbound h
  · have hlt (j : Fin 4) (hu : j ≠ C u) (hv : j ≠ C v) : a (C u)+a j < n/2 :=
      lt_of_not_ge fun hge => h ⟨j, hu, hv, hge⟩
    exact h2 V G C u v hTF hn hlo hhi hm hind h3 hsurj hmove hsmall hcycle hpair hm2 hm3
      hcomp hmin hsum hroot hlight htriple hc4 hrem hres hcut hbound hlt

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1
