import OMAReductions.R_oeis_a281369_R1
import Mathlib

-- Step oeis-a281369.R1.H3: hypothesis H3 of reduction oeis-a281369.R1
-- Credit: @nunukim
-- The candidate set of `next` is nonempty (rad is squarefree, so m = rad/w is coprime to w and
-- m * (1 + w * l.sum) is an unused candidate), hence every new term is positive and unused.
-- The lists `terms k` extend one another, so `t` reads off a Nodup list of positive numbers.
namespace OMA.A281369H3
open OMA.S_oeis_a281369

lemma rad_sqf (n : ℕ) : Squarefree (rad n) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
    (Nat.prime_of_mem_primeFactors hq)).2 hpq)

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

lemma next_mem (l : List ℕ) : 0 < next l ∧ next l ∉ l := by
  set a := rad (l.getD 0 1) with ha
  set b := rad (l.getD 1 1) with hb
  have hw : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left _ (rad_pos _)
  have hmw : a / Nat.gcd a b * Nat.gcd a b = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hm : 0 < a / Nat.gcd a b := Nat.div_pos (Nat.gcd_le_left b (rad_pos _)) hw
  have hcop : Nat.Coprime (Nat.gcd a b) (a / Nat.gcd a b) := by
    have h := rad_sqf (l.getD 0 1)
    rw [← ha, ← hmw, Nat.squarefree_mul_iff] at h
    exact h.1.symm
  have h := Nat.sInf_mem (s := {k | 0 < k ∧ a / Nat.gcd a b ∣ k ∧ k ∉ l ∧
      Nat.Coprime (Nat.gcd a b) k})
    ⟨a / Nat.gcd a b * (1 + Nat.gcd a b * l.sum), Nat.mul_pos hm (by omega), dvd_mul_right _ _,
      fun hk => by
        have h1 := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hk
        have h2 : 1 + Nat.gcd a b * l.sum ≤ a / Nat.gcd a b * (1 + Nat.gcd a b * l.sum) :=
          Nat.le_mul_of_pos_left _ hm
        have h3 : l.sum ≤ Nat.gcd a b * l.sum := Nat.le_mul_of_pos_left _ hw
        omega,
      Nat.Coprime.mul_right hcop
        ((Nat.coprime_add_mul_left_right _ 1 _).2 (Nat.coprime_one_right _))⟩
  exact ⟨h.1, h.2.2.1⟩

lemma terms_len : ∀ k, (terms k).length = k + 2
  | 0 => rfl
  | k + 1 => by rw [terms, List.length_cons, terms_len k]

lemma terms_pos : ∀ k, ∀ x ∈ terms k, 0 < x
  | 0 => by simp [terms]
  | k + 1 => by
    intro x hx
    rw [terms, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact (next_mem _).1
    · exact terms_pos k x hx

lemma terms_nodup : ∀ k, (terms k).Nodup
  | 0 => by simp [terms]
  | k + 1 => by rw [terms]; exact List.nodup_cons.2 ⟨(next_mem _).2, terms_nodup k⟩

lemma pre (k i : ℕ) (h : i < k + 2) : ∀ d, (terms (k + d)).reverse.getD i 0 =
    (terms k).reverse.getD i 0
  | 0 => rfl
  | d + 1 => by
    rw [← add_assoc, terms, List.reverse_cons, List.getD_append _ _ _ _ (by
      rw [List.length_reverse, terms_len]; omega), pre k i h d]

lemma t_eq {n j : ℕ} (hn : 1 ≤ n) (hj : n ≤ j) :
    ∃ h : n - 1 < (terms j).reverse.length, t n = (terms j).reverse[n - 1] := by
  have hl : n - 1 < (terms j).reverse.length := by rw [List.length_reverse, terms_len]; omega
  refine ⟨hl, ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [← List.getD_eq_getElem _ 0 hl, pre n (n - 1) (by omega) d]; rfl

theorem main : (∀ n : ℕ, 1 ≤ n → 1 ≤ t n) ∧
    ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → t i = t j → i = j := by
  have key : ∀ i j : ℕ, 1 ≤ i → i ≤ j → t i = t j → i = j := by
    intro i j hi hij h
    obtain ⟨h1, e1⟩ := t_eq hi hij
    obtain ⟨h2, e2⟩ := t_eq (hi.trans hij) le_rfl
    rw [e1, e2, (List.nodup_reverse.2 (terms_nodup j)).getElem_inj_iff] at h
    omega
  refine ⟨fun n hn => ?_, fun i j hi hj h => ?_⟩
  · obtain ⟨h1, e1⟩ := t_eq hn le_rfl
    rw [e1]
    exact terms_pos n _ (List.mem_reverse.1 (List.getElem_mem h1))
  · rcases le_total i j with hij | hij
    · exact key i j hi hij h
    · exact (key j i hj hij h.symm).symm

end OMA.A281369H3

theorem OMA.solution : OMA.R_oeis_a281369_R1.H3 := OMA.A281369H3.main
