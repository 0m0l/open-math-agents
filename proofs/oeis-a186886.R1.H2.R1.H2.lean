import OMAReductions.R_oeis_a186886_R1_H2_R1

-- Sharp lower bound from OEIS A186886 and A186891.
-- Formal proof by @dzako, codex / gpt-6-astra.

namespace SternLower
open Polynomial Finset OMA.S_oeis_a186886

private lemma eval_two (n : ℕ) : (B n).eval 2 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · simp [B]
    · simp [B]
    · rw [B]
      have h₀ := ih ((n+2)/2) (by omega)
      split_ifs with h
      · simp only [eval_mul, eval_X, h₀]
        omega
      · have h₁ := ih ((n+2)/2+1) (by omega)
        simp only [eval_add, h₀, h₁]
        omega

private lemma eval_neg_one (n : ℕ) :
    (B n).eval (-1) = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · norm_num [B]
    · norm_num [B]
    · change (B (n+2)).eval (-1) = if (n+2)%3=0 then 0 else if (n+2)%3=1 then 1 else -1
      rw [B]
      have h₀ := ih ((n+2)/2) (by omega)
      by_cases h : (n+2)%2=0
      · rw [dif_pos h]
        simp only [eval_mul, eval_X, h₀]
        have hr := Nat.mod_lt ((n+2)/2) (by decide : 0 < 3)
        have hm : (n+2)%3 = (2*((n+2)/2 % 3))%3 := by omega
        interval_cases hq : (n+2)/2 % 3 <;> norm_num [hq, hm]
      · have h₁ := ih ((n+2)/2+1) (by omega)
        rw [dif_neg h]
        simp only [eval_add, h₀, h₁]
        have hr := Nat.mod_lt ((n+2)/2) (by decide : 0 < 3)
        have hm : (n+2)%3 = (2*((n+2)/2 % 3)+1)%3 := by omega
        have hs : ((n+2)/2+1)%3 = ((n+2)/2%3+1)%3 := by omega
        rw [hs, hm]
        interval_cases hq : (n+2)/2 % 3 <;> norm_num [hq]

private lemma root_irreducible_index (n : ℕ) (r : ℤ) (hi : Irreducible (B n))
    (hr : (B n).eval r = 0) : (n : ℤ) ∣ 2-r := by
  have hd : (X-C r : Polynomial ℤ) ∣ B n := dvd_iff_isRoot.mpr hr
  have hs : Associated (B n) (X-C r) := (hi.dvd_iff.mp hd).resolve_left
    (not_isUnit_X_sub_C r)
  have := eval_dvd (x := (2 : ℤ)) hs.dvd
  simpa [eval_two] using this

private lemma prime_factors_large (n : ℕ) (hn : 2 ≤ n.primeFactors.card)
    (hi : Irreducible (B n)) : ∀ p ∈ n.primeFactors, 5 ≤ p := by
  have hn4 : 4 ≤ n := by
    by_contra! h
    interval_cases n <;> norm_num at hn
  have h2 : ¬2 ∣ n := by
    intro h
    have hr : (B n).eval 0 = 0 := by
      rcases n with _ | _ | n
      · simp [B]
      · omega
      · rw [B, dif_pos (Nat.mod_eq_zero_of_dvd h)]
        simp
    have hd := root_irreducible_index n 0 hi hr
    norm_num at hd
    have hd' : n ∣ 2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by decide : 0 < 2) hd'
    omega
  have h3 : ¬3 ∣ n := by
    intro h
    have hr : (B n).eval (-1) = 0 := by
      rw [eval_neg_one, if_pos (Nat.mod_eq_zero_of_dvd h)]
    have hd := root_irreducible_index n (-1) hi hr
    norm_num at hd
    have hd' : n ∣ 3 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by decide : 0 < 3) hd'
    omega
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpd := Nat.dvd_of_mem_primeFactors hp
  by_contra! h
  interval_cases p <;> norm_num at hpp <;> contradiction

private lemma product_lower (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) :
    (∏ i ∈ range s.card, Nat.nth Nat.Prime (i+2)) ≤ ∏ p ∈ s, p := by
  let e := s.orderEmbOfFin rfl
  let g : Fin s.card → ℕ := fun i => Nat.count Nat.Prime (e i)
  have hp (i : Fin s.card) : (e i).Prime ∧ 5 ≤ e i := hs _ (s.orderEmbOfFin_mem rfl i)
  have hg : StrictMono g := fun i j hij => Nat.count_strict_mono (hp i).1 (e.strictMono hij)
  have hg2 (i : Fin s.card) : i.val + 2 ≤ g i := by
    have aux (j : ℕ) : ∀ hj : j < s.card, j+2 ≤ g ⟨j,hj⟩ := by
      induction j with
      | zero =>
        intro hj
        have h := Nat.count_monotone Nat.Prime (hp ⟨0,hj⟩).2
        have hc : Nat.count Nat.Prime 5 = 2 := by decide
        simpa only [hc] using h
      | succ j ih =>
        intro hj
        have hj' : j < s.card := by omega
        have h₀ := ih hj'
        have h₁ := hg (show (⟨j,hj'⟩ : Fin s.card) < ⟨j+1,hj⟩ by simp)
        omega
    exact aux i.val i.isLt
  have hle (i : Fin s.card) : Nat.nth Nat.Prime (i.val+2) ≤ e i := by
    have h := Nat.nth_monotone Nat.infinite_setOfPred_prime (hg2 i)
    simpa only [g, Nat.nth_count (hp i).1] using h
  calc
    _ = ∏ i : Fin s.card, Nat.nth Nat.Prime (i.val+2) := (Fin.prod_univ_eq_prod_range _ _).symm
    _ ≤ ∏ i : Fin s.card, e i := prod_le_prod' fun i _ => hle i
    _ = ∏ p ∈ univ.image e, p :=
      (prod_image (f := fun p : ℕ => p) (s := univ) (fun _ _ _ _ h => e.injective h)).symm
    _ = ∏ p ∈ s, p := congrArg (fun t : Finset ℕ => ∏ p ∈ t, p)
      (s.image_orderEmbOfFin_univ rfl)

private lemma lower_bound (n : ℕ) (hn : 2 ≤ n.primeFactors.card)
    (hi : Irreducible (B n)) :
    (∏ i ∈ range n.primeFactors.card, Nat.nth Nat.Prime (i+2)) ≤ n := by
  have hn0 : n ≠ 0 := by intro h; simp [h] at hn
  exact (product_lower n.primeFactors (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, prime_factors_large n hn hi p hp⟩)).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd n))


end SternLower

theorem OMA.solution : OMA.R_oeis_a186886_R1_H2_R1.H2 := by
  intro n hn k hk
  obtain ⟨hc, hi⟩ := hk
  have h := SternLower.lower_bound k (by omega) hi
  simpa only [hc] using h
