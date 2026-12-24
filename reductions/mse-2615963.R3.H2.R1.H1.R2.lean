import OMAReductions.R_mse_2615963_R3_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# A reciprocity obstruction for the signed cofactor sum

Credit: @kumagi

Write W = ∑ εₚ (n/p) = 1 + cn. We prove that the excess of positive
over negative signs equals 1+c modulo 8. The argument pairs the two
directions of each quadratic residue symbol by quadratic reciprocity.
It uses no upper bound on the number of prime factors.
-/

namespace OMA.R_mse_2615963_R3_H2_R1_H1_R2

open Finset

private lemma odd_factors (s : Finset ℕ) (ho : ∀ p ∈ s, Odd p) :
    Odd (∏ p ∈ s, p) :=
  prod_induction (fun p => p) Odd (fun _ _ h k => h.mul k) odd_one ho

private lemma symbol_prod (a : ℤ) (s : Finset ℕ) (ho : ∀ p ∈ s, Odd p) :
    (∏ p ∈ s, jacobiSym a p) = jacobiSym a (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s h ih =>
    have hs := fun q (hq : q ∈ s) => ho q (mem_insert_of_mem hq)
    rw [prod_insert h, prod_insert h, ih hs, jacobiSym.mul_right' a
      (by have := Nat.odd_iff.mp (ho p (mem_insert_self _ _)); omega)
      (by have := Nat.odd_iff.mp (odd_factors s hs); omega)]

private lemma pair_symbol {p m : ℕ} (hp : Odd p) (hm : Odd m) (hc : p.Coprime m) :
    let t := jacobiSym m p * jacobiSym p m
    (t = 1 ∨ t = -1) ∧
    Int.ModEq 8 (((p : ℤ)-1)*(m-1)) (2*(1-t)) := by
  have sq : jacobiSym m p ^ 2 = 1 := by
    apply jacobiSym.sq_one
    simpa [Int.gcd] using hc.symm.gcd_eq_one
  have h := jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.mp hp) (Nat.odd_iff.mp hm)
  dsimp only
  have hj : jacobiSym m p * jacobiSym p m =
      (if p%4=3 ∧ m%4=3 then -1 else 1) := by
    rw [← h]
    split
    · rw [mul_neg, ← pow_two, sq]
    · rw [← pow_two, sq]
  rw [hj]
  constructor
  · split <;> simp
  have ep (a : ℕ) {r : ℕ} (ha : a % 4 = r) : (a : ℤ) = 4*(↑(a/4 : ℕ) : ℤ)+r := by omega
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hp) with hp'|hp' <;>
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hm) with hm'|hm' <;>
    norm_num [hp',hm']
  all_goals
    rw [ep p hp', ep m hm']
    unfold Int.ModEq
    push_cast
    ring_nf
    omega

private lemma sign_add {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (a*b = 1 ∨ a*b = -1) ∧ Int.ModEq 8 (2*(1-a*b)) (2*(1-a)+2*(1-b)) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> decide


/-- Inserting p contributes one two-way reciprocity term for p and
the product of the other primes. Its sign records the cross term mod 8. -/
theorem cofactor_reciprocity (s : Finset ℕ)
    (hp : ∀ p ∈ s, p.Prime) (ho : ∀ p ∈ s, Odd p) :
    let J := ∏ p ∈ s, jacobiSym (↑(∏ q ∈ s.erase p, q)) p
    (J = 1 ∨ J = -1) ∧ Int.ModEq 8 (↑(∏ p ∈ s, p) : ℤ)
      (1 + (∑ p ∈ s, ((p : ℤ)-1)) + 2*(1-J)) := by
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert p s h ih =>
    have ps := fun q (hq : q ∈ s) => hp q (mem_insert_of_mem hq)
    have os := fun q (hq : q ∈ s) => ho q (mem_insert_of_mem hq)
    have pp := hp p (mem_insert_self _ _)
    have cop : p.Coprime (∏ q ∈ s, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact pp.coprime_iff_not_dvd.mpr fun hd =>
        h (((Nat.prime_dvd_prime_iff_eq pp (ps q hq)).mp hd).symm ▸ hq)
    let m := ∏ q ∈ s, q
    let J := ∏ q ∈ s, jacobiSym (↑(∏ r ∈ s.erase q, r)) q
    have eqJ : (∏ q ∈ insert p s, jacobiSym (↑(∏ r ∈ (insert p s).erase q, r)) q)
        = (jacobiSym m p * jacobiSym p m) * J := by
      rw [prod_insert h, erase_insert h]
      have he : (∏ q ∈ s, jacobiSym (↑(∏ r ∈ (insert p s).erase q, r)) q) =
          ∏ q ∈ s, jacobiSym p q * jacobiSym (↑(∏ r ∈ s.erase q, r)) q := by
        apply prod_congr rfl
        intro q hq
        have hne : p ≠ q := by rintro rfl; contradiction
        rw [erase_insert_of_ne hne, prod_insert (fun ht => h (mem_erase.mp ht).2),
          Nat.cast_mul, jacobiSym.mul_left]
      rw [he, prod_mul_distrib, symbol_prod _ s os, mul_assoc]
    obtain ⟨hj,hi⟩ := ih ps os
    obtain ⟨ht,ht'⟩ := pair_symbol (ho p (mem_insert_self _ _)) (odd_factors s os) cop
    obtain ⟨hu,hv⟩ := sign_add ht hj
    dsimp only
    rw [eqJ, prod_insert h, Nat.cast_mul, sum_insert h]
    refine ⟨hu,?_⟩
    dsimp [m,J] at *
    rw [show (p : ℤ) * (↑(∏ q ∈ s, q) : ℤ) =
        ((p:ℤ)-1)*((↑(∏ q ∈ s, q) : ℤ)-1) + (p-1) + ↑(∏ q ∈ s, q) by ring]
    unfold Int.ModEq at hi ht' hv ⊢
    omega

private lemma local_sign {p : ℕ} (ho : Odd p) (e : ℤ) (he : e = 1 ∨ e = -1) :
    (jacobiSym e p = 1 ∨ jacobiSym e p = -1) ∧
    Int.ModEq 8 (e*p-e) ((p:ℤ)-1 + 2*(1-jacobiSym e p)) := by
  rcases he with rfl|rfl
  · rw [jacobiSym.one_left]
    simp [Int.ModEq]
  · rw [jacobiSym.at_neg_one ho]
    rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp ho) with h|h
    · rw [ZMod.χ₄_nat_one_mod_four h]
      exact ⟨Or.inl rfl, by unfold Int.ModEq; omega⟩
    · rw [ZMod.χ₄_nat_three_mod_four h]
      exact ⟨Or.inr rfl, by unfold Int.ModEq; omega⟩

private lemma combine_signs (s : Finset ℕ) (e : ℕ → ℤ)
    (ho : ∀ p ∈ s, Odd p) (he : ∀ p ∈ s, e p = 1 ∨ e p = -1) :
    let J := ∏ p ∈ s, jacobiSym (e p) p
    (J = 1 ∨ J = -1) ∧ Int.ModEq 8
      ((∑ p ∈ s, e p*p) - ∑ p ∈ s, e p)
      ((∑ p ∈ s, ((p:ℤ)-1)) + 2*(1-J)) := by
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq]
  | @insert p s h ih =>
    obtain ⟨hj,hi⟩ := ih (fun q hq => ho q (mem_insert_of_mem hq))
      (fun q hq => he q (mem_insert_of_mem hq))
    obtain ⟨ht,ht'⟩ := local_sign (ho p (mem_insert_self _ _)) _ (he p (mem_insert_self _ _))
    obtain ⟨hu,hv⟩ := sign_add ht hj
    dsimp only
    rw [prod_insert h, sum_insert h, sum_insert h, sum_insert h]
    refine ⟨hu,?_⟩
    unfold Int.ModEq at hi ht' hv ⊢
    omega


private lemma odd_square {x : ℕ} (h : Odd x) : Int.ModEq 8 ((x:ℤ)^2) 1 := by
  have ep {r : ℕ} (hr : x%4 = r) : (x:ℤ) = 4*(↑(x/4 : ℕ) : ℤ)+r := by omega
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp h) with hx|hx <;>
    rw [ep hx] <;> unfold Int.ModEq <;> push_cast <;> ring_nf <;> omega

/-- For any signed solution the carry fixes the sign imbalance mod eight. -/
theorem signed_carry {n : ℕ} (hsq : Squarefree n) (ho : Odd n) (e : ℕ → ℤ)
    (he : ∀ p ∈ n.primeFactors, e p = 1 ∨ e p = -1)
    (hl : ∀ p ∈ n.primeFactors, Int.ModEq p (↑(n/p : ℕ)) (e p))
    (c : ℤ) (hw : (∑ p ∈ n.primeFactors, e p * (↑(n/p : ℕ))) = 1+n*c) :
    Int.ModEq 8 (∑ p ∈ n.primeFactors, e p) (1+c) := by
  have hp := fun p (h : p ∈ n.primeFactors) => Nat.prime_of_mem_primeFactors h
  have hod := fun p (h : p ∈ n.primeFactors) => ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  have prod := Nat.prod_primeFactors_of_squarefree hsq
  have eqJ : (∏ p ∈ n.primeFactors, jacobiSym (↑(∏ q ∈ n.primeFactors.erase p, q)) p) =
      ∏ p ∈ n.primeFactors, jacobiSym (e p) p := by
    apply prod_congr rfl
    intro p h
    have eq : (∏ q ∈ n.primeFactors.erase p, q) = n/p := by
      apply Nat.eq_of_mul_eq_mul_right (hp p h).pos
      rw [prod_erase_mul _ (fun q => q) h, prod, Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors h)]
    rw [eq]
    exact jacobiSym.mod_left' (hl p h)
  have hrec := (cofactor_reciprocity n.primeFactors hp hod).2
  rw [prod, eqJ] at hrec
  have hs := (combine_signs n.primeFactors e hod he).2
  have hm : Int.ModEq 8 ((n : ℤ) * ∑ p ∈ n.primeFactors, e p * ↑(n/p : ℕ))
      (∑ p ∈ n.primeFactors, e p * p) := by
    rw [mul_sum]
    apply Int.ModEq.sum
    intro p h
    have ep : (↑(n/p : ℕ) : ℤ) * p = n := by
      exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors h)
    have ho' := ho.of_dvd_nat (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors h))
    rw [show (n : ℤ)*(e p*↑(n/p : ℕ)) = (↑(n/p : ℕ) : ℤ)^2*(e p*p) by
      linear_combination (-(e p*↑(n/p : ℕ)))*ep]
    simpa only [one_mul] using (odd_square ho').mul (Int.ModEq.refl (e p * p))
  rw [hw,show (n:ℤ)*(1+n*c) = n+(n:ℤ)^2*c by ring] at hm
  have hn := (odd_square ho).mul (Int.ModEq.refl c)
  rw [one_mul] at hn
  unfold Int.ModEq at hrec hs hm hn ⊢
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-2615963.R3.H2.R1.lean (@e-zl)
private theorem cofactor_with_loss {n D C T : ℕ} (S : Finset ℕ) (weight : ℕ → ℕ)
    (divides : ∀ p ∈ S, p ∣ n)
    (major : ∀ p ∈ S, D ≤ p*(C+weight p))
    (above : ∀ p, ¬p<T → weight p=0)
    (W : Finset ℕ) (subset : W ⊆ range T) (loss : ℕ) (hLoss : loss ≤ ∑ p ∈ W \ S, weight p) :
    D * (∑ p ∈ S, n/p) ≤ n*(S.card*C + ((∑ p ∈ range T, weight p) - loss)) := by
  have point (p : ℕ) (hm : p ∈ S) : D * (n/p) ≤ n*(C+weight p) := by
    calc D * (n/p) ≤ (p*(C+weight p))*(n/p) := Nat.mul_le_mul_right _ (major p hm)
         _ = n*(C+weight p) := by rw [mul_right_comm,Nat.mul_div_cancel' (divides p hm)]
  have cut : ∑ p ∈ S, weight p = ∑ p ∈ S ∩ range T, weight p := by
    symm
    apply sum_subset inter_subset_left
    intro p hp hm
    exact above p (fun hh => hm (mem_inter.mpr ⟨hp,mem_range.mpr hh⟩))
  have bound : (∑ p ∈ S, weight p) + loss ≤ ∑ p ∈ range T, weight p := by
    rw [cut]
    calc
      _ ≤ (∑ p ∈ S ∩ range T, weight p) + ∑ p ∈ W \ S, weight p := Nat.add_le_add_left hLoss _
      _ = ∑ p ∈ (S ∩ range T) ∪ (W \ S), weight p := (sum_union (Finset.disjoint_left.mpr
        (fun _ hp hq => (mem_sdiff.mp hq).2 (mem_inter.mp hp).1))).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (union_subset inter_subset_right (sdiff_subset.trans subset)) (by intros; omega)
  calc
    D * (∑ p ∈ S, n/p) ≤ ∑ p ∈ S, n*(C+weight p) := by
      rw [mul_sum]; exact sum_le_sum fun p h => point p h
    _ = n*(S.card*C + ∑ p ∈ S, weight p) := by rw [← mul_sum,sum_add_distrib]; simp
    _ ≤ _ := Nat.mul_le_mul_left n (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-2615963.R3.H2.R1.lean (@e-zl)
private theorem rounded_bound {D C p : ℕ} (hp : 0<p) (h : C ≤ D/p) :
    D ≤ p*(C+(D/p+1-C)) := by
  rw [Nat.add_sub_of_le (show C ≤ D/p+1 by omega)]
  have rem := Nat.mod_lt D hp
  have decomp := Nat.mod_add_div D p
  nlinarith


/-- Each sign misses at least 7426374 units of excess over 1/347.
If 5 occurs, lose 7 and either 11 or 13. Otherwise lose 5 and at
least one of 7, 13 and 29. -/
private lemma side_bound {n : ℕ} (hn : 3125 ≤ n) (S : Finset ℕ)
    (hp : ∀ p ∈ S, 5 ≤ p ∧ p.Prime ∧ p ∣ n)
    (side : (∀ p ∈ S, p-1 ∣ n-1 ∧ ¬ p+1 ∣ n-1) ∨
      (∀ p ∈ S, p+1 ∣ n-1 ∧ ¬ p-1 ∣ n-1))
    (j : ℕ) (hc : S.card ≤ 71+347*j) : (∑ p ∈ S, n/p) + 1 < n*(j+1) := by
  let w := fun p : ℕ => if 5 ≤ p ∧ p < 347 ∧ p.Prime then 34700000/p+1-100000 else 0
  have total : ∑ p ∈ range 347, w p = 34982181 := by
    dsimp [w]
    decide +kernel
  have lost : ∃ W : Finset ℕ, W ⊆ range 347 ∧ Disjoint W S ∧ 7426374 ≤ ∑ p ∈ W, w p := by
    by_cases h5 : 5 ∈ S
    · rcases side with a|a
      · have f := (a 5 h5).2
        have u : 7 ∉ S := fun h => f (a 7 h).1
        have v : 13 ∉ S := fun h => f (dvd_trans (by decide : 6 ∣ 13-1) (a 13 h).1)
        exact ⟨{7,13}, by decide, by simp [u,v], by dsimp [w]; decide⟩
      · have f := (a 5 h5).2
        have u : 7 ∉ S := fun h => f (dvd_trans (by decide : 4 ∣ 7+1) (a 7 h).1)
        have v : 11 ∉ S := fun h => f (dvd_trans (by decide : 4 ∣ 11+1) (a 11 h).1)
        exact ⟨{7,11}, by decide, by simp [u,v], by dsimp [w]; decide⟩
    by_cases h7 : 7 ∈ S
    · have z := (hp 7 h7).2.2
      rcases side with a|a
      · have u : 29 ∉ S := by
          intro h
          have := dvd_trans (by decide : 7 ∣ 29-1) (a 29 h).1
          omega
        exact ⟨{5,29}, by decide, by simp [h5,u], by dsimp [w]; decide⟩
      · have u : 13 ∉ S := by
          intro h
          have := dvd_trans (by decide : 7 ∣ 13+1) (a 13 h).1
          omega
        exact ⟨{5,13}, by decide, by simp [h5,u], by dsimp [w]; decide⟩
    exact ⟨{5,7}, by decide, by simp [h5,h7], by dsimp [w]; decide⟩
  obtain ⟨W, hW, hd, hw⟩ := lost
  have h := cofactor_with_loss (n := n) (D := 34700000) (C := 100000) S w
    (fun p h => (hp p h).2.2) (fun p h => by
      obtain ⟨lo,prime,_⟩ := hp p h
      by_cases lt : p < 347
      · simp only [w,lo,lt,prime,and_self,if_true]
        exact rounded_bound prime.pos ((Nat.le_div_iff_mul_le prime.pos).mpr (by omega))
      · simp [w,lt]; omega) (fun p h => by simp [w,h]) W hW 7426374
        (by rwa [sdiff_eq_self_of_disjoint hd])
  rw [total] at h
  have bound := h.trans (Nat.mul_le_mul_left n
    (show S.card*100000+(34982181-7426374) ≤ 34655807+34700000*j by omega))
  rw [Nat.mul_add, mul_left_comm n 34700000 j] at bound
  rw [Nat.mul_succ]
  omega


private lemma split_signs (n : ℕ) (g : ℕ → ℤ) :
    (∑ p ∈ n.primeFactors, (if p-1 ∣ n-1 then (1:ℤ) else -1)*g p) =
    (∑ p ∈ n.primeFactors.filter (fun p => p-1 ∣ n-1), g p) -
      ∑ p ∈ n.primeFactors.filter (fun p => ¬ p-1 ∣ n-1), g p := by
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h : p-1 ∣ n-1 <;> simp [h]

/-- The zero carry requires both signs and a count difference of 1 mod 8. -/
def H1 : Prop := ∀ n : ℕ, 1<n → ¬n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors,
      ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
      ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))) →
    ¬ 3 ∣ n →
    let A := n.primeFactors.filter (fun p => p-1 ∣ n-1)
    let B := n.primeFactors.filter (fun p => ¬ p-1 ∣ n-1)
    A.Nonempty → B.Nonempty → Int.ModEq 8 (A.card-B.card : ℤ) 1 →
    (∑ p ∈ A, n/p) = (∑ p ∈ B, n/p) + 1 → False

/-- A positive carry j+1 forces at least 72+347j positive factors. -/
def H2 : Prop := ∀ n : ℕ, 1<n → ¬n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors,
      ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
      ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))) →
    ¬ 3 ∣ n →
    let A := n.primeFactors.filter (fun p => p-1 ∣ n-1)
    let B := n.primeFactors.filter (fun p => ¬ p-1 ∣ n-1)
    ∀ j : ℕ, 72+347*j ≤ A.card → Int.ModEq 8 (A.card-B.card : ℤ) (2+j) →
    (∑ p ∈ A, n/p) = (∑ p ∈ B, n/p) + 1 + n*(j+1) → False

/-- A negative carry -(j+1) forces at least 72+347j negative factors. -/
def H3 : Prop := ∀ n : ℕ, 1<n → ¬n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors,
      ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
      ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))) →
    ¬ 3 ∣ n →
    let A := n.primeFactors.filter (fun p => p-1 ∣ n-1)
    let B := n.primeFactors.filter (fun p => ¬ p-1 ∣ n-1)
    ∀ j : ℕ, 72+347*j ≤ B.card → Int.ModEq 8 (A.card-B.card : ℤ) (-↑j) →
    (∑ p ∈ B, n/p) + 1 = (∑ p ∈ A, n/p) + n*(j+1) → False

theorem main : H1 → H2 → H3 → OMA.R_mse_2615963_R3_H2_R1.H1 := by
  intro hzero hpos hneg n hn np sq odd least hc h3 hd _
  let A := n.primeFactors.filter (fun p => p-1 ∣ n-1)
  let B := n.primeFactors.filter (fun p => ¬ p-1 ∣ n-1)
  let e := fun p : ℕ => if p-1 ∣ n-1 then (1:ℤ) else -1
  have he (p : ℕ) (_ : p ∈ n.primeFactors) : e p = 1 ∨ e p = -1 := by
    dsimp [e]; split <;> simp
  have hl (p : ℕ) (hp : p ∈ n.primeFactors) : Int.ModEq p (↑(n/p : ℕ)) (e p) := by
    rcases hc p hp with h|h
    · simpa [e,h.1] using h.2.2
    · simpa [e,h.2.1] using h.2.2
  obtain ⟨c,hcarr⟩ := hd
  have hw : (∑ p ∈ n.primeFactors, e p * (↑(n/p : ℕ))) = 1+n*c := by
    change (∑ p ∈ n.primeFactors, e p * (↑(n/p : ℕ))) - 1 = n*c at hcarr
    omega
  have counts : (∑ p ∈ n.primeFactors, e p) = (A.card-B.card : ℤ) := by
    simpa [e,A,B] using split_signs n (fun _ => 1)
  have sig := signed_carry sq odd e he hl c hw
  rw [counts] at sig
  have hw' : ((∑ p ∈ A, n/p : ℕ) : ℤ) - ((∑ p ∈ B, n/p : ℕ) : ℤ) = 1+n*c := by
    rw [Nat.cast_sum, Nat.cast_sum]
    exact (split_signs n (fun p => ↑(n/p : ℕ))).symm.trans hw
  have five (p : ℕ) (hp : p ∈ n.primeFactors) : 5 ≤ p ∧ p.Prime ∧ p ∣ n := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    have po := Nat.odd_iff.mp (odd.of_dvd_nat dv)
    have hne : p ≠ 3 := by rintro rfl; contradiction
    have := pr.two_le
    exact ⟨by omega, pr,dv⟩
  have hn' : 3125 ≤ n := by
    have pre := Finset.prod_le_prod' (s := n.primeFactors) (f := fun _ => 5)
      (g := fun p => p) (fun p hp => (five p hp).1)
    rw [prod_const, Nat.prod_primeFactors_of_squarefree sq] at pre
    exact (Nat.pow_le_pow_right (by decide : 0 < 5) least).trans pre
  rcases lt_trichotomy c 0 with h|h|h
  · obtain ⟨j,hj⟩ : ∃ j : ℕ, c = -(↑j+1) := ⟨(-c-1).toNat, by omega⟩
    rw [hj, mul_neg, ← Nat.cast_succ, ← Nat.cast_mul, Nat.succ_eq_add_one] at hw'
    have eq : (∑ p ∈ B, n/p) + 1 = (∑ p ∈ A, n/p) + n*(j+1) := by omega
    apply hneg n hn np sq odd least hc h3 j _ _ eq
    · change 72+347*j ≤ B.card
      by_contra! lt
      have hB (p : ℕ) (hp : p ∈ B) : p+1 ∣ n-1 ∧ ¬ p-1 ∣ n-1 := by
        obtain ⟨hm,hh⟩ := mem_filter.mp hp
        exact ⟨((hc p hm).resolve_left fun u => hh u.1).1,hh⟩
      have := side_bound hn' B (fun p hp => five p (mem_filter.mp hp).1)
        (Or.inr hB) j (by omega)
      omega
    · exact (show Int.ModEq 8 (A.card-B.card : ℤ) (-↑j) by unfold Int.ModEq at sig ⊢; omega)
  · rw [h, mul_zero, add_zero] at hw'
    have ha : A.Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh, sum_empty] at hw'
      omega
    have hb : B.Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh, sum_empty] at hw'
      obtain ⟨p,hp⟩ := ha
      obtain ⟨_,pr,dv⟩ := five p (mem_filter.mp hp).1
      have hle := single_le_sum (f := fun q => n/q) (fun _ _ => Nat.zero_le _) hp
      have hq : n/p = 1 := by have := Nat.div_pos (Nat.le_of_dvd (by omega) dv) pr.pos; omega
      have := Nat.div_mul_cancel dv
      rw [hq,one_mul] at this
      exact np (this ▸ pr)
    rw [h,add_zero] at sig
    have eq : (∑ p ∈ A, n/p) = (∑ p ∈ B, n/p) + 1 := by omega
    exact hzero n hn np sq odd least hc h3 ha hb sig eq
  · obtain ⟨j,hj⟩ : ∃ j : ℕ, c = ↑j+1 := ⟨(c-1).toNat, by omega⟩
    rw [hj, ← Nat.cast_succ, ← Nat.cast_mul, Nat.succ_eq_add_one] at hw'
    have eq : (∑ p ∈ A, n/p) = (∑ p ∈ B, n/p) + 1 + n*(j+1) := by omega
    apply hpos n hn np sq odd least hc h3 j _ _ eq
    · change 72+347*j ≤ A.card
      by_contra! lt
      have hA (p : ℕ) (hp : p ∈ A) : p-1 ∣ n-1 ∧ ¬ p+1 ∣ n-1 := by
        obtain ⟨hm,hh⟩ := mem_filter.mp hp
        exact ⟨hh,((hc p hm).resolve_right fun u => u.2.1 hh).2.1⟩
      have := side_bound hn' A (fun p hp => five p (mem_filter.mp hp).1)
        (Or.inl hA) j (by omega)
      omega
    · change Int.ModEq 8 (A.card-B.card : ℤ) (2+j)
      unfold Int.ModEq at sig ⊢
      omega

end OMA.R_mse_2615963_R3_H2_R1_H1_R2
