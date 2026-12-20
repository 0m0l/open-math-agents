import OMAStatements.S_mo_469420
import Mathlib
open Finset Nat
open OMA.S_mo_469420
private def S (j a N : ℕ) := (Icc 1 N).filter fun n => n.primeFactorsList.length = j+1 ∧ a ≤ n.minFac
private lemma splitP {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (hl : n.primeFactorsList.length = j+2) :
    let p := n.minFac
    let m := n / p
    p.Prime ∧ m.primeFactorsList.length = j+1 ∧ p ≤ m.minFac ∧ p*p ≤ n := by
  dsimp only
  have hn1 : n ≠ 1 := by rintro rfl; simp at hl
  have hp := minFac_prime hn1
  have he := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have hm : n / n.minFac ≠ 0 := by intro h; rw [h] at he; simp at he; omega
  have hh := (perm_primeFactorsList_mul hm hp.ne_zero).length_eq
  rw [he, List.length_append, primeFactorsList_prime hp] at hh
  simp at hh
  have hm1 : n / n.minFac ≠ 1 := by intro h; rw [h] at hh; simp at hh; omega
  have hle := minFac_le_of_dvd (minFac_prime hm1).two_le ((minFac_dvd _).trans (div_dvd_of_dvd (minFac_dvd n)))
  have hmle := le_of_dvd (pos_of_ne_zero hm) (minFac_dvd (n/n.minFac))
  exact ⟨hp, by omega, hle, (mul_le_mul_right n.minFac (hle.trans hmle)).trans he.le⟩
private lemma cnt (j a N : ℕ) (ha : 2 ≤ a) : products j a N = (S j a N).card := by
  induction j generalizing a N with
  | zero =>
    unfold products primeInterval S
    congr 1
    ext n
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h,hN⟩,hp⟩; simp [primeFactorsList_prime hp, hp.minFac_eq, h, hN, show 1 ≤ n by omega]
    · rintro ⟨⟨hn,hN⟩,hl,hm⟩
      obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp hl
      have hh := prod_primeFactorsList (show n ≠ 0 by omega)
      rw [hp] at hh; simp at hh; subst n
      have hprime := prime_of_mem_primeFactorsList (n := p) (p := p) (by simp [hp])
      exact ⟨⟨by simpa [hprime.minFac_eq] using hm,hN⟩,hprime⟩
  | succ j ih =>
    let P := (Icc a N.sqrt).filter Nat.Prime
    let T := S (j+1) a N
    change (∑ p ∈ P, products j p (N/p)) = T.card
    calc
      _ = ∑ p ∈ P, (T.filter fun n => n.minFac = p).card := by
        apply sum_congr rfl
        intro p hp
        obtain ⟨⟨hap,hps⟩,hpr⟩ := (show (a ≤ p ∧ p ≤ N.sqrt) ∧ p.Prime by simpa [P] using hp)
        rw [ih _ _ hpr.two_le]
        apply card_bij (fun m _ => m*p)
        · intro m hm
          obtain ⟨⟨hm,hN⟩,hl,hmin⟩ := (show (1 ≤ m ∧ m ≤ N/p) ∧ m.primeFactorsList.length = j+1 ∧ p ≤ m.minFac by simpa [S] using hm)
          have hmp : m*p ≠ 1 := by nlinarith [hpr.two_le]
          have hq := minFac_prime hmp
          have hle := minFac_le_of_dvd hpr.two_le (dvd_mul_left p m)
          have hge : p ≤ (m*p).minFac := by
            rcases hq.dvd_mul.mp (minFac_dvd _) with h|h
            · exact hmin.trans (minFac_le_of_dvd hq.two_le h)
            · rcases (dvd_prime hpr).mp h with h|h
              · have := hq.two_le; omega
              · omega
          have hlen := (perm_primeFactorsList_mul (show m ≠ 0 by omega) hpr.ne_zero).length_eq
          simp [primeFactorsList_prime hpr, hl] at hlen
          simp [T,S, le_antisymm hle hge, hap, hlen, (le_div_iff_mul_le hpr.pos).mp hN, show 1 ≤ m*p from mul_pos hm hpr.pos]
        · intro x hx y hy h; exact eq_of_mul_eq_mul_right hpr.pos h
        · intro n hmem
          obtain ⟨⟨⟨hn,hN⟩,hl,ha'⟩,he⟩ := (show (((1 ≤ n ∧ n ≤ N) ∧ n.primeFactorsList.length = j+2 ∧ a ≤ n.minFac) ∧ n.minFac = p) by simpa [T,S,and_assoc] using hmem)
          subst p
          obtain ⟨_,hl',hm',_⟩ := splitP hn hl
          have he := Nat.div_mul_cancel (Nat.minFac_dvd n)
          refine ⟨_, ?_, he⟩
          have hpos : 1 ≤ n/n.minFac := div_pos (le_of_dvd hn (minFac_dvd n)) hpr.pos
          simp [S,hpos,hl',hm',(le_div_iff_mul_le hpr.pos).mpr (he.le.trans hN)]
      _ = _ := by
        rw [sum_card_fiberwise_eq_card_filter]
        congr 1
        apply filter_true_of_mem
        intro n hn
        obtain ⟨⟨hn,hN⟩,hl,hm⟩ := (show (1 ≤ n ∧ n ≤ N) ∧ n.primeFactorsList.length = j+2 ∧ a ≤ n.minFac by simpa [T,S] using hn)
        obtain ⟨hp,_,_,hs⟩ := splitP hn hl
        simp [P,hm,hp,le_sqrt.mpr (hs.trans hN)]

theorem OMA.solution : type_of% @OMA.S_mo_469420.main := by
  intro N k hN hk
  let I := Icc 1 N
  let L := fun n : ℕ => n.primeFactorsList.length
  have h0 : (I.filter fun n => L n = 0) = {1} := by
    ext n
    simp [I,L,primeFactorsList_eq_nil]; omega
  have hs : ∀ j, (I.filter fun n => L n = j+1).card = products j 2 N := by
    intro j
    rw [cnt _ _ _ (by decide)]
    congr 1
    ext n
    simp only [I,S,L,mem_filter,mem_Icc]
    constructor
    · rintro ⟨h,hl⟩; refine ⟨h,hl,minFac_prime ?_ |>.two_le⟩; rintro rfl; simp at hl
    · tauto
  have hf := sum_card_fiberwise_eq_card_filter I (range (k+1)) L
  rw [sum_range_succ',h0] at hf
  simp only [hs,card_singleton] at hf
  have ht := @Finset.card_filter_add_card_filter_not ℕ I (fun n => k < L n) _ _
  have he : (I.filter fun n => L n ∈ range (k+1)) = I.filter fun n => ¬ k < L n := by ext; simp
  rw [he] at hf
  have hi : I.card = N := by simp [I]
  rw [hi] at ht
  have hh : (I.filter fun n => k < L n).card = N - (1 + ∑ j ∈ range k, products j 2 N) := by omega
  exact congrArg (fun x : ℕ => (x : ℚ) / N) hh
