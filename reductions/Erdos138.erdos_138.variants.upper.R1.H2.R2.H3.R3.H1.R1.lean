import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3

/-!
# A small-scale partition and the loss from straightening cyclic progressions

Credit: @kumagi

Gowers, A new proof of Szemerédi's theorem (2001), Theorem 18.1,
uses both modular and proper progressions in the proof. Here we separate
a cyclic inverse estimate from straightening a single progression (cf.
Lemma 5.13). We ask for a stronger length exponent 10β at the modular
stage to absorb the square root and constant losses. Theorem 18.1 does
not state this intermediate estimate with these constants.
For small requested average length, the half-interval construction
below proves the target directly.
-/

namespace OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3_H1_R1

open Finset Real
open scoped BigOperators Classical

/-- Keep only the vertex with all Boolean coordinates false. -/
private lemma corner_bound {P : ℕ} [NeZero P] (s : ℕ) (f : ℕ → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    (𝔼 x : ZMod P, 𝔼 h : Fin s → ZMod P,
      ∏ w : Fin s → Bool, f (x + ∑ j, if w j then h j else 0).val) ≤
      (∑ x ∈ range P, |f x|) / P := by
  have reindex : (∑ x : ZMod P, |f x.val|) = ∑ x ∈ range P, |f x| := by
    refine sum_bij (fun x _ => x.val) (fun x _ => mem_range.mpr x.val_lt)
      (fun _ _ _ _ h => ZMod.val_injective P h) ?_ (by intros; rfl)
    intro b hb
    exact ⟨b, mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hb)]⟩
  have avg : (𝔼 x : ZMod P, |f x.val|) = (∑ x ∈ range P, |f x|) / P := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, reindex]
  rw [← avg]
  apply expect_le_expect
  intro x _
  calc
    _ ≤ 𝔼 _h : Fin s → ZMod P, |f x.val| := by
      apply expect_le_expect
      intro h _
      let g := fun w : Fin s → Bool => f (x + ∑ j, if w j then h j else 0).val
      let o : Fin s → Bool := fun _ => false
      change (∏ w, g w) ≤ |f x.val|
      have ho : g o = f x.val := by simp [g,o]
      refine (le_abs_self _).trans ?_
      rw [abs_prod, ← mul_prod_erase _ (fun w => |g w|) (mem_univ o), ho]
      exact mul_le_of_le_one_right (abs_nonneg _) (prod_le_one
        (fun _ _ => abs_nonneg _) (fun _ _ => hf _))
    _ = _ := by simp

/-- An ordinary progression and k singleton cells cover the two
complementary intervals in either order. -/
private lemma one_block (P k u v L : ℕ) (f : ℕ → ℝ)
    (hs : (u = 0 ∧ v = k ∧ k+L = P) ∨ (v = 0 ∧ u = L ∧ k+L = P)) :
    ∃ (a l : Fin (k+1) → ℕ),
      let C := fun t => (range (l t)).image (fun i => a t + i*1)
      (Set.univ : Set (Fin (k+1))).PairwiseDisjoint C ∧
      univ.biUnion C = range P ∧ (∑ i ∈ range k, |f (u+i)|) ≤ ∑ t, |∑ x ∈ C t, f x| := by
  let a : Fin (k+1) → ℕ := Fin.cons v (fun i => u+i.val)
  let l : Fin (k+1) → ℕ := Fin.cons L (fun _ => 1)
  let C := fun t => (range (l t)).image (fun i => a t + i*1)
  have h0 (x : ℕ) : x ∈ C 0 ↔ v ≤ x ∧ x < v + L := by
    simp [C, a, l, mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      omega
    · intro hx
      exact ⟨x-v, by omega, by omega⟩
  have h1 (i : Fin k) : C i.succ = {u+i.val} := by simp [C,a,l]
  refine ⟨a,l,?_,?_,?_⟩
  · change (Set.univ : Set (Fin (k+1))).PairwiseDisjoint C
    intro i _ j _ hij
    apply disjoint_left.mpr
    intro x hi hj
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact hij rfl
    · rw [h0] at hi
      rw [h1,mem_singleton] at hj
      omega
    · rw [h1,mem_singleton] at hi
      rw [h0] at hj
      omega
    · rw [h1,mem_singleton] at hi hj
      exact hij (congrArg Fin.succ (Fin.ext (Nat.add_left_cancel (hi.symm.trans hj))))
  · change univ.biUnion C = range P
    ext x
    simp only [mem_biUnion, mem_univ, true_and, mem_range]
    constructor
    · rintro ⟨t,ht⟩
      cases t using Fin.cases <;> simp only [h0,h1,mem_singleton] at ht <;> omega
    · intro hx
      by_cases h : v ≤ x ∧ x < v + L
      · exact ⟨0, (h0 x).mpr h⟩
      · exact ⟨(⟨x-u, by omega⟩ : Fin k).succ, by rw [h1,mem_singleton]; dsimp; omega⟩
  · change _ ≤ ∑ t, |∑ x ∈ C t, f x|
    rw [Fin.sum_univ_succ, Finset.sum_range]
    simp only [h1, sum_singleton]
    exact le_add_of_nonneg_left (abs_nonneg _)


/-- Put the heavier half of the L1 mass in singleton cells. The
complement forms one interval. There are at most 2P/3 cells in all. -/
private lemma small_scale {P : ℕ} (hP : 9 ≤ P) (f : ℕ → ℝ) (b : ℝ)
    (hsmall : (P : ℝ)^b ≤ 3/2) (hmass : 2*(b*P) ≤ ∑ x ∈ range P, |f x|) :
    ∃ (m : ℕ) (a d l : Fin m → ℕ),
      let C := fun t => (range (l t)).image (fun i => a t + i*d t)
      (∀ t, 0 < d t) ∧ (Set.univ : Set (Fin m)).PairwiseDisjoint C ∧
      univ.biUnion C = range P ∧
      (m : ℝ) ≤ (P : ℝ) ^ (1-b) ∧ b * P ≤ ∑ t, |∑ x ∈ C t, f x| := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have budget (k : ℕ) (hk : 3*(k+1) ≤ 2*P) : ((k+1 : ℕ) : ℝ) ≤ (P : ℝ)^(1-b) := by
    rw [Real.rpow_sub hp, Real.rpow_one, le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
    have hkr : (3 : ℝ) * ((k+1 : ℕ) : ℝ) ≤ 2*P := by exact_mod_cast hk
    apply (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) (k+1))).trans
    linarith
  let r := P/2
  let l := P-r
  have hr : r+l = P := by dsimp [l,r]; omega
  have split := sum_range_add (fun i => |f i|) r l
  rw [hr] at split
  by_cases h : b*P ≤ ∑ i ∈ range r, |f (0+i)|
  · obtain ⟨a,L,hdis,hcov,hval⟩ := one_block P r 0 r l f (Or.inl ⟨rfl,rfl,hr⟩)
    refine ⟨r+1,a,fun _ => 1,L,fun _ => Nat.one_pos,hdis,hcov,budget r ?_,h.trans hval⟩
    dsimp [r]; omega
  · obtain ⟨a,L,hdis,hcov,hval⟩ :=
      one_block P l r 0 r f (Or.inr ⟨rfl,rfl,by omega⟩)
    refine ⟨l+1,a,fun _ => 1,L,fun _ => Nat.one_pos,hdis,hcov,budget l ?_,le_trans ?_ hval⟩
    · dsimp [l,r]; omega
    · simp only [zero_add] at h
      linarith

/-- The factor 16 in the squared budget costs eight powers of P^b. -/
private lemma refinement_budget {P b m k : ℝ} (hp : 0 < P) (h : 3/2 ≤ P^b)
    (hm : m ≤ P^(1-10*b)) (hk : k^2 ≤ 16*m*P) : k ≤ P^(1-b) := by
  have hc : (16 : ℝ) ≤ P^(b * (8 : ℕ)) := by
    rw [Real.rpow_mul_natCast hp.le]
    exact le_trans (by norm_num : (16 : ℝ) ≤ (3/2 : ℝ)^8) (pow_le_pow_left₀ (by norm_num) h 8)
  have hs : k^2 ≤ (P^(1-b))^2 := by
    calc
      _ ≤ 16 * m * P := hk
      _ ≤ 16 * P^(1-10*b) * P := by gcongr
      _ ≤ P^(b * (8 : ℕ)) * P^(1-10*b) * P := by gcongr
      _ = (P^(1-b))^2 := by
        rw [← Real.rpow_add hp, ← Real.rpow_mul_natCast hp.le,
          show (1-b)*(↑(2 : ℕ) : ℝ) = b*↑(8 : ℕ)+(1-10*b)+1 by push_cast; ring,
          Real.rpow_add hp _ 1, Real.rpow_one]
  exact le_of_sq_le_sq hs (Real.rpow_nonneg hp.le _)


/-- Refine every cell independently. The sum of squares controls the total
number of pieces by Cauchy-Schwarz, and refinement increases L1 discrepancy. -/
private lemma assemble {P m : ℕ} (Q : Fin m → Finset ℕ)
    (hd : (Set.univ : Set (Fin m)).PairwiseDisjoint Q)
    (hu : univ.biUnion Q = range P)
    (parts : ∀ t, let S := Q t
                  ∃ (k : ℕ) (a d l : Fin k → ℕ),
                    let A := fun j => (range (l j)).image (fun r => a j + r*d j)
                    (∀ j, 0 < d j) ∧ (Set.univ : Set (Fin k)).PairwiseDisjoint A ∧
                    univ.biUnion A = S ∧ (k : ℝ)^2 ≤ 16 * S.card)
    (f : ℕ → ℝ) (b : ℝ) (hp : (0 : ℝ) < P) (h : 3/2 ≤ (P : ℝ)^b)
    (hm : (m : ℝ) ≤ (P : ℝ)^(1-10*b))
    (hval : b*P ≤ ∑ t, |∑ x ∈ Q t, f x|) :
    ∃ (m : ℕ) (a d l : Fin m → ℕ),
      let C := fun t => (range (l t)).image (fun i => a t + i*d t)
      (∀ t, 0 < d t) ∧ (Set.univ : Set (Fin m)).PairwiseDisjoint C ∧
      univ.biUnion C = range P ∧
      (m : ℝ) ≤ (P : ℝ) ^ (1-b) ∧ b * P ≤ ∑ t, |∑ x ∈ C t, f x| := by
  dsimp only at parts
  choose k a d l hpos hdis hcov hcount using parts
  let A := fun t (j : Fin (k t)) => (range (l t j)).image (fun r => a t j + r*d t j)
  have hs (t : Fin m) : (↑(univ : Finset (Fin (k t))) : Set _).PairwiseDisjoint (A t) := by
    rw [coe_univ]
    exact hdis t
  have hc (t : Fin m) : univ.biUnion (A t) = Q t := hcov t
  have hsub (t : Fin m) (j : Fin (k t)) : A t j ⊆ Q t :=
    (subset_biUnion_of_mem (A t) (mem_univ j)).trans (hc t).subset
  let T := Σ t, Fin (k t)
  let D : T → Finset ℕ := fun p => A p.1 p.2
  have unique {x : ℕ} (p q : T) (hx : x ∈ D p) (hy : x ∈ D q) : p = q := by
    rcases p with ⟨i,u⟩
    rcases q with ⟨j,v⟩
    change x ∈ A i u at hx
    change x ∈ A j v at hy
    have e : i = j := hd.elim (Set.mem_univ _) (Set.mem_univ _)
      (fun he => disjoint_left.mp he (hsub i u hx) (hsub j v hy))
    subst j
    have e' : u = v := (hdis i).elim (Set.mem_univ _) (Set.mem_univ _)
      (fun he => disjoint_left.mp he hx hy)
    rw [e']
  let e := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun i => a (e i).1 (e i).2, fun i => d (e i).1 (e i).2,
    fun i => l (e i).1 (e i).2, fun i => hpos _ _, ?_, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    exact disjoint_left.mpr fun _ hx hy => hij (e.injective (unique (e i) (e j) hx hy))
  · change univ.biUnion (fun i => D (e i)) = range P
    ext x
    rw [← hu]
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨(e i).1,mem_univ _,hsub _ (e i).2 hi⟩
    · intro hx
      obtain ⟨t,_,ht⟩ := mem_biUnion.mp hx
      rw [← hc t] at ht
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp ht
      refine mem_biUnion.mpr ⟨e.symm ⟨t,j⟩,mem_univ _,?_⟩
      rw [e.apply_symm_apply]
      exact hj
  · apply refinement_budget hp h hm
    have tot : ∑ t, (Q t).card = P := by
      have hdis' : (↑(univ : Finset (Fin m)) : Set _).PairwiseDisjoint Q := by
        rw [coe_univ]; exact hd
      rw [← card_biUnion hdis', hu, card_range]
    have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin m => (1 : ℝ)) (fun t => (k t : ℝ))
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at cs
    have cnt : ∑ t, (k t : ℝ)^2 ≤ 16 * P := by
      calc
        _ ≤ ∑ t, 16 * ((Q t).card : ℝ) := sum_le_sum fun i _ => hcount i
        _ = _ := by rw [← mul_sum, ← Nat.cast_sum, tot]
    have ct : Fintype.card T = ∑ t, k t := by simp [T, Fintype.card_sigma]
    rw [ct, Nat.cast_sum]
    exact cs.trans ((mul_le_mul_of_nonneg_left cnt (Nat.cast_nonneg m)).trans_eq (by ring))
  · change b*P ≤ ∑ i, |∑ x ∈ D (e i), f x|
    rw [e.sum_comp (fun p => |∑ x ∈ D p, f x|), Fintype.sum_sigma]
    apply hval.trans
    apply sum_le_sum
    intro t _
    rw [← hc t, sum_biUnion (hs t)]
    exact abs_sum_le_sum_abs (fun j => ∑ x ∈ A t j, f x) univ


/-- A cyclic inverse step in the nontrivial size range. The exponent
10β reserves space for the loss when passing to ordinary progressions. -/
def H1 : Prop :=
  ∀ (P s : ℕ) [NeZero P], P.Prime → 3 ≤ s → 2 ^ (2 ^ (2 ^ (2 ^ (s+9)))) ≤ P →
    ∀ (B : Finset ℕ), B ⊆ range P →
    ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      let f := fun x : ℕ => (if x ∈ B then (1 : ℝ) else 0) - (B.card : ℝ) / P
      let b := α ^ (2 ^ (2 ^ (s+9)) : ℕ)
      3/2 < (P : ℝ)^b →
      α < (𝔼 x : ZMod P, 𝔼 h : Fin s → ZMod P,
        ∏ w : Fin s → Bool, f (x + ∑ j, if w j then h j else 0).val) →
      ∃ (m : ℕ) (Q : Fin m → Finset ℕ),
        (∀ t, ∃ (u v : ZMod P) (L : ℕ),
          Q t = (range L).image (fun i => (u + (i : ZMod P)*v).val)) ∧
        (Set.univ : Set (Fin m)).PairwiseDisjoint Q ∧ univ.biUnion Q = range P ∧
        (m : ℝ) ≤ (P : ℝ)^(1-10*b) ∧ b*P ≤ ∑ t, |∑ x ∈ Q t, f x|

/-- Straighten a single cyclic progression into at most four times the
square root of its cardinality many ordinary progressions. This part has
no uniformity parameter and does not involve the balanced function. -/
def H2 : Prop :=
  ∀ (P : ℕ) [NeZero P], P.Prime → ∀ (u v : ZMod P) (L : ℕ),
    let S := (range L).image (fun i => (u + (i : ZMod P)*v).val)
    ∃ (k : ℕ) (a d l : Fin k → ℕ),
      let A := fun j => (range (l j)).image (fun r => a j + r*d j)
      (∀ j, 0 < d j) ∧ (Set.univ : Set (Fin k)).PairwiseDisjoint A ∧
      univ.biUnion A = S ∧ (k : ℝ)^2 ≤ 16 * S.card

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3.H1 := by
  intro cyclic straighten P s inst hprime hs ht B hB α hα hhalf hc
  let f := fun x : ℕ => (if x ∈ B then (1 : ℝ) else 0) - (B.card : ℝ) / P
  let b := α ^ (2 ^ (2 ^ (s+9)) : ℕ)
  have hp : (0 : ℝ) < P := by exact_mod_cast hprime.pos
  by_cases h : (P : ℝ)^b ≤ 3/2
  · have hP : 9 ≤ P := by
      have step (n : ℕ) : n ≤ 2^n := Nat.lt_two_pow_self.le
      exact (show 9 ≤ s+9 by omega).trans ((step _).trans
        ((step _).trans ((step _).trans ((step _).trans ht))))
    have hf (x : ℕ) : |f x| ≤ 1 := by
      have he : (B.card : ℝ) / P ≤ 1 := by
        apply (div_le_one hp).mpr
        exact_mod_cast (card_le_card hB).trans_eq (card_range P)
      have hn : 0 ≤ (B.card : ℝ) / P := by positivity
      dsimp [f]
      split <;> rw [abs_le] <;> constructor <;> linarith
    have hmass : α * P < ∑ x ∈ range P, |f x| :=
      (lt_div_iff₀ hp).mp (lt_of_lt_of_le hc (corner_bound s f hf))
    have hb : 2*b ≤ α := by
      have hexp : 2 ≤ (2 ^ (2 ^ (s+9)) : ℕ) :=
        (show 2 ≤ s+9 by omega).trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
      have hpow : b ≤ α^2 := pow_le_pow_of_le_one hα.le (by linarith) hexp
      nlinarith
    apply small_scale hP f b h
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hb hp.le).trans hmass.le
  · obtain ⟨m,Q,hQ,hd,hu,hm,hval⟩ :=
      cyclic P s hprime hs ht B hB α hα hhalf (lt_of_not_ge h) hc
    apply assemble Q hd hu _ f b hp (le_of_not_ge h) hm hval
    intro t
    obtain ⟨u,v,L,hcell⟩ := hQ t
    rw [hcell]
    exact straighten P hprime u v L

end OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3_H1_R1
