import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R2

namespace Erdos1052H2Proof

open Finset Polynomial ArithmeticFunction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (B_anti B_step exists_child mersenne_small one_add_le_B path_bound two_mul_le two_pow_of_no_odd_prime)
open MersenneBudgetSource.SourcePartition (split_sources)

theorem quadruple_tail (L : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (minimum : ∀ q ∈ L, a ≤ q) (gap : ∀ q ∈ L, ∀ s ∈ L, q < s → 4*q+3 ≤ s) :
    (∏ q ∈ L, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-2) := by
  induction L using Finset.strongInductionOn generalizing a with
  | _ L ih =>
    have ha' : (4:ℚ) ≤ a := by exact_mod_cast ha
    rcases L.eq_empty_or_nonempty with rfl | hn
    · simp only [prod_empty,le_div_iff₀ (by linarith : (0:ℚ) < a-2)]
      linarith
    let m := L.min' hn
    have hm := L.min'_mem hn
    have ham := minimum m hm
    have hm' : (a:ℚ) ≤ m := by exact_mod_cast ham
    have big : 4 ≤ 4*m+3 := by omega
    have tail := ih (L.erase m) (Finset.erase_ssubset hm) (4*m+3) big
      (fun q h => gap m hm q (mem_of_mem_erase h)
        (lt_of_le_of_ne (L.min'_le _ (mem_of_mem_erase h)) (ne_of_mem_erase h).symm))
      (fun q hq s hs => gap q (mem_of_mem_erase hq) s (mem_of_mem_erase hs))
    rw [←Finset.mul_prod_erase L _ hm]
    have positive : (0:ℚ) ≤ ((m:ℚ)+1)/(m-1) := div_nonneg (by linarith) (by linarith)
    calc
      _ ≤ ((m:ℚ)+1)/(m-1) * ((((4*m+3:ℕ):ℚ)+1)/(((4*m+3:ℕ):ℚ)-2)) :=
        mul_le_mul_of_nonneg_left tail positive
      _ ≤ ((m:ℚ)+1)/(m-2) := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith [sq_nonneg (m:ℚ)]
      _ ≤ ((a:ℚ)+1)/(a-2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

theorem block_product {m : ℕ} (om : Odd m) :
    (∏ d ∈ m.divisors, ((cyclotomic d ℤ).eval (-2)).natAbs) = 2^m + 1 := by
  have E := congrArg (Polynomial.eval (-2 : ℤ)) (prod_cyclotomic_eq_X_pow_sub_one om.pos ℤ)
  simp only [eval_prod, eval_sub, eval_pow, eval_X, eval_one, om.neg_pow] at E
  have abs := congrArg Int.natAbs E
  change Int.natAbsHom (∏ i ∈ m.divisors, (cyclotomic i ℤ).eval (-2)) = _ at abs
  rw [map_prod] at abs
  change (∏ i ∈ m.divisors, ((cyclotomic i ℤ).eval (-2)).natAbs) = _ at abs
  rw [abs, show -(2:ℤ)^m - 1 = -((2:ℤ)^m + 1) by ring, Int.natAbs_neg]
  exact_mod_cast Int.natAbs_natCast (2^m + 1)

private theorem three_product (A : Finset ℕ) (f : ℕ → ℕ) (coeff : ∀ d ∈ A, f d % 4 = 3) :
    (∏ d ∈ A, f d) % 4 = if A.card % 2 = 0 then 1 else 3 := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert q A fresh ih =>
    rw [Finset.prod_insert fresh, Nat.mul_mod, coeff q (mem_insert_self _ _),
      ih (fun d hd => coeff d (mem_insert_of_mem hd)), card_insert_of_notMem fresh]
    split_ifs <;> omega

private theorem squarefree_residue {d : ℕ} (odd : Odd d) (sq : Squarefree d) :
    ((cyclotomic d ℤ).eval (-2)).natAbs % 4 = 3 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h1 : d = 1
    · subst d; norm_num [cyclotomic_one]
    have d0 := odd.pos.ne'
    obtain ⟨r, hr, dr⟩ := Nat.exists_prime_and_dvd h1
    have even : 2 ∣ d.divisors.card := by
      rw [Nat.card_divisors d0]
      have h := Finset.dvd_prod_of_mem (fun z => d.factorization z + 1)
        (Nat.mem_primeFactors.mpr ⟨hr, dr, d0⟩)
      rwa [Nat.factorization_eq_one_of_squarefree sq hr dr] at h
    let A := d.divisors.erase d
    let f := fun i : ℕ => ((cyclotomic i ℤ).eval (-2)).natAbs
    have mem := Nat.mem_divisors_self d d0
    have ac : A.card + 1 = d.divisors.card := by
      dsimp [A]
      have del := Finset.card_erase_of_mem mem
      have size := Finset.card_pos.mpr (show d.divisors.Nonempty from ⟨d, mem⟩)
      omega
    have three := three_product A f (by
      intro v hv
      obtain ⟨ne, h⟩ := Finset.mem_erase.mp hv
      have dv := Nat.dvd_of_mem_divisors h
      exact ih v (lt_of_le_of_ne (Nat.le_of_dvd odd.pos dv) ne) (odd.of_dvd_nat dv) (sq.squarefree_of_dvd dv))
    rw [if_neg (by omega : A.card % 2 ≠ 0)] at three
    have total := block_product odd
    change (∏ d ∈ d.divisors, f d) = 2^d + 1 at total
    rw [← Finset.mul_prod_erase _ _ mem] at total
    change f d * (∏ i ∈ A, f i) = 2^d + 1 at total
    have m := congrArg (fun n : ℕ => n % 4) total
    change (f d * (∏ i ∈ A, f i)) % 4 = (2^d + 1) % 4 at m
    rw [Nat.mul_mod, three] at m
    have four : 4 ∣ 2^d := pow_dvd_pow 2 (by have := odd.pos; omega : 2 ≤ d)
    change f d % 4 = 3
    omega

private theorem list_one (a : ℕ) (ha : 1 < a) (xs : List ℕ) (all : ∀ p ∈ xs, p % a = 1) : xs.prod % a = 1 := by
  induction xs with
  | nil => exact Nat.mod_eq_of_lt ha
  | cons p xs ih =>
    rw [List.prod_cons, Nat.mul_mod, all p (by simp), ih (fun t ht => all t (List.mem_cons_of_mem _ ht))]
    simpa using Nat.mod_eq_of_lt ha

private theorem odd_binary_residue {m p : ℕ} (pm : p.Prime) (np : p ≠ 2) (om : Odd m) (dv : p ∣ 2^m + 1) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  let : Fact p.Prime := ⟨pm⟩
  apply (ZMod.exists_sq_eq_neg_two_iff np).mp
  obtain ⟨j, hj⟩ := om
  have z := (ZMod.natCast_eq_zero_iff (2^m + 1) p).mpr dv
  push_cast at z
  refine ⟨(2 : ZMod p)^(j + 1), ?_⟩
  rw [← pow_add, show j + 1 + (j + 1) = m + 1 by omega, pow_succ]
  linear_combination -2 * z

theorem squarefree_no_dyadic {d u : ℕ} {S : Finset ℕ} (odd : Odd d) (sq : Squarefree d)
    (pr : ∀ q ∈ S, q.Prime ∧ 3 < q)
    (balance : ((cyclotomic d ℤ).eval (-2)).natAbs * (∏ q ∈ S, (q + 1)) = 2^u * (∏ q ∈ S, q)) : False := by
  let X := ((cyclotomic d ℤ).eval (-2)).natAbs
  change X * (∏ q ∈ S, (q + 1)) = 2^u * (∏ q ∈ S, q) at balance
  have red : X % 4 = 3 := squarefree_residue odd sq
  have dvd : X ∣ 2^d + 1 := by
    rw [← block_product odd]
    exact Finset.dvd_prod_of_mem (fun j => ((cyclotomic j ℤ).eval (-2)).natAbs) (Nat.mem_divisors_self d odd.pos.ne')
  have mem {t : ℕ} (pt : t.Prime) (nt : t ≠ 2) (dv : t ∣ X * (∏ p ∈ S, (p + 1))) : t ∈ S := by
    rw [balance] at dv
    have d2 : ¬ t ∣ 2^u := fun h => nt ((Nat.prime_dvd_prime_iff_eq pt Nat.prime_two).mp (pt.dvd_of_dvd_pow h))
    obtain ⟨p, hp, div⟩ := pt.prime.exists_mem_finset_dvd ((pt.dvd_mul.mp dv).resolve_left d2)
    exact (Nat.prime_dvd_prime_iff_eq pt (pr p hp).1).mp div ▸ hp
  have mod3 {p : ℕ} (hp : p ∈ S) : p % 3 = 1 := by
    have neq : ¬ 3 ∣ p := by
      intro dv
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp dv
      have := (pr p hp).2
      omega
    have nplus : ¬ 3 ∣ p + 1 := by
      intro dv
      have three := mem Nat.prime_three (by decide) (dvd_mul_of_dvd_right
        (dv.trans (Finset.dvd_prod_of_mem (fun z : ℕ => z + 1) hp)) _)
      have := (pr 3 three).2
      omega
    omega
  have source_one (r : ℕ) (rr : r ∈ X.primeFactorsList) : r % 4 = 1 := by
    have rp := Nat.prime_of_mem_primeFactorsList rr
    have rd := Nat.dvd_of_mem_primeFactorsList rr
    have nt : r ≠ 2 := by intro e; subst r; omega
    have sr := mem rp nt (dvd_mul_of_dvd_left rd _)
    rcases odd_binary_residue rp nt odd (rd.trans dvd) with good | bad
    · omega
    exfalso
    let z := (r + 1) / 4
    have ze : r + 1 = 4 * z := by dsimp [z]; omega
    have zo : z % 2 = 1 := by dsimp [z]; omega
    have zc : z % 3 = 2 := by have := mod3 sr; omega
    have pos : z ≠ 0 := by omega
    have one : ∀ p ∈ z.primeFactorsList, p % 3 = 1 := by
      intro p hp
      have pp := Nat.prime_of_mem_primeFactorsList hp
      have dv := Nat.dvd_of_mem_primeFactorsList hp
      have ne : p ≠ 2 := by intro e; subst p; omega
      have divides : p ∣ r + 1 := by rw [ze]; exact dvd_mul_of_dvd_right dv _
      exact mod3 (mem pp ne (dvd_mul_of_dvd_right
        (divides.trans (Finset.dvd_prod_of_mem (fun q : ℕ => q + 1) sr)) _))
    have contra := list_one 3 (by decide) z.primeFactorsList one
    rw [Nat.prod_primeFactorsList pos] at contra
    omega
  have impossible := list_one 4 (by decide) X.primeFactorsList source_one
  rw [Nat.prod_primeFactorsList (by omega : X ≠ 0)] at impossible
  omega

theorem split_powers {x y a b : ℕ} (xy : x * y = 2^a * 3^b) :
    ∃ i j k l : ℕ, x = 2^i * 3^j ∧ y = 2^k * 3^l ∧ j + l = b := by
  have dx : x ∣ 2^a * 3^b := xy ▸ dvd_mul_right _ _
  obtain ⟨m, n, hm, hn, hx⟩ := exists_dvd_and_dvd_of_dvd_mul dx
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hn
  have product : (2^i * 3^j) * (2^(a - i) * 3^(b - j)) = 2^a * 3^b := by
    calc _ = (2^i * 2^(a - i)) * (3^j * 3^(b - j)) := by ac_rfl
         _ = _ := by rw [← pow_add, ← pow_add, show i + (a - i) = a by omega, show j + (b - j) = b by omega]
  refine ⟨i, j, a - i, b - j, hx, ?_, by omega⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^i * 3^j by positivity)
  rw [← hx] at product ⊢
  exact xy.trans product.symm

theorem rat_one_le_prod (S : Finset ℕ) (f : ℕ → ℚ) (h1 : ∀ q ∈ S, 1 ≤ f q) :
    1 ≤ ∏ q ∈ S, f q := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := h1 a (Finset.mem_insert_self a S)
    have hS1 := ih (fun q hq => h1 q (Finset.mem_insert_of_mem hq))
    nlinarith

theorem rat_prod_le_of_subset {A B : Finset ℕ} (hAB : A ⊆ B)
    (h1 : ∀ q ∈ B, (1 : ℚ) ≤ ((q : ℚ) + 1) / q) :
    ∏ q ∈ A, (((q : ℚ) + 1) / q) ≤ ∏ q ∈ B, (((q : ℚ) + 1) / q) := by
  classical
  rw [← Finset.prod_sdiff hAB]
  have hposA : 0 ≤ ∏ q ∈ A, (((q : ℚ) + 1) / q) :=
    Finset.prod_nonneg fun q hq => le_trans zero_le_one (h1 q (hAB hq))
  have hge1 : 1 ≤ ∏ q ∈ B \ A, (((q : ℚ) + 1) / q) :=
    rat_one_le_prod (B \ A) _ fun q hq => h1 q (Finset.sdiff_subset hq)
  nlinarith

private theorem block_closed {X a : ℕ} {A : Finset ℕ}
    (hA : ∀ q ∈ A, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (hbal : X * (∏ q ∈ A, (q + 1)) = 2^a * 3 * (∏ q ∈ A, q)) :
    (∀ p ∈ A, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ A) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ A, ∀ p' ∈ A, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ p ∈ A, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1) ∧
    (∀ p ∈ A, ¬ 9 ∣ p + 1) ∧
    (∀ p ∈ A, ∀ p' ∈ A, 3 ∣ p + 1 → 3 ∣ p' + 1 → p = p') := by
  have hmem : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ ∏ q ∈ A, (q + 1) → c ∈ A := by
    intro c hc hc2 hc3 hd
    have hd' : c ∣ 2^a * 3 * ∏ q ∈ A, q := hbal ▸ hd.mul_left X
    rcases (Nat.Prime.dvd_mul hc).mp hd' with h | h
    · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp h) hc3
    · obtain ⟨q, hq, hcq⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
      exact (Nat.prime_dvd_prime_iff_eq hc (hA q hq).1).mp hcq ▸ hq
  have hsq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ ∏ q ∈ A, (q + 1) := by
    intro c hc hc2 hc3 hd
    have hcA : c ∈ A := hmem c hc hc2 hc3 ((dvd_mul_right c c).trans hd)
    have hd' : c * c ∣ 2^a * 3 * ∏ q ∈ A, q := hbal ▸ hd.mul_left X
    rw [← Finset.mul_prod_erase A (fun q => q) hcA, mul_left_comm] at hd'
    have hd'' : c ∣ 2^a * 3 * ∏ q ∈ A.erase c, q := Nat.dvd_of_mul_dvd_mul_left hc.pos hd'
    rcases (Nat.Prime.dvd_mul hc).mp hd'' with h | h
    · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp h) hc3
    · obtain ⟨q, hq, hcq⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
      have := (Nat.prime_dvd_prime_iff_eq hc (hA q (Finset.mem_of_mem_erase hq)).1).mp hcq
      exact (Finset.ne_of_mem_erase hq) this.symm
  have h9 : ∀ X_0 : ℕ, 0 < X_0 → X_0 * (∏ q ∈ A, (q + 1)) = 2^a * 3 * ∏ q ∈ A, q →
      ¬ 9 ∣ ∏ q ∈ A, (q + 1) := by
    intro X_0 _ hb hd
    have hd' : 9 ∣ 2^a * 3 * ∏ q ∈ A, q := hb ▸ hd.mul_left X_0
    have hd'' : 3 ∣ 2^a * ∏ q ∈ A, q := by
      obtain ⟨k, hk⟩ := hd'
      have e : 3 * (2^a * ∏ q ∈ A, q) = 3 * (3 * k) := by linear_combination hk
      exact ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) e⟩
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hd'' with h | h
    · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h)
      omega
    · obtain ⟨q, hq, h3q⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
      exact (hA q hq).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hA q hq).1).mp h3q).symm
  have hX0 : 0 < X := by
    by_contra! hz
    have hx0 : X = 0 := by omega
    rw [hx0, zero_mul] at hbal
    have hr : 0 < 2^a * 3 * ∏ q ∈ A, q :=
      mul_pos (by positivity) (Finset.prod_pos fun q hq => (hA q hq).1.pos)
    omega
  have hnot9 := h9 X hX0 hbal
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp c hc hc2 hc3 hd
    exact hmem c hc hc2 hc3 (hd.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  · intro c hc hc2 hc3 p hp p' hp' hd hd'
    by_contra hne
    apply hsq c hc hc2 hc3
    have hsub : ({p, p'} : Finset ℕ) ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ A, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact (mul_dvd_mul hd hd').trans h1
  · intro p hp c hc hc2 hc3 hd
    exact hsq c hc hc2 hc3 (hd.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  · intro p hp hd
    exact hnot9 (hd.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  · intro p hp p' hp' hd hd'
    by_contra hne
    apply hnot9
    have hsub : ({p, p'} : Finset ℕ) ⊆ A := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ A, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    have h33 : (3 : ℕ) * 3 ∣ (p + 1) * (p' + 1) := mul_dvd_mul hd hd'
    exact h33.trans h1

private theorem prod_sub_bound {A : Finset ℕ} (hA : ∀ q ∈ A, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (N_bad : Finset ℕ) (hN3 : 3 ∈ N_bad)
    (A' : Finset ℕ) (hA' : A' ⊆ A)
    (hclosed : ∀ p ∈ A', ∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N_bad → c ∣ p + 1 → c ∈ A')
    (huniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ A, ∀ p' ∈ A, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (N_thr K_leaves : ℕ)
    (hthr : 4 ≤ N_thr) (hmin : ∀ q ∈ A', N_thr ≤ q)
    (hmers : ∀ ℓ ∈ A', (∃ k, ℓ + 1 = 2^k) → 8191 ≤ ℓ)
    (L_nonM_bound : ∀ L₂ : Finset ℕ, L₂ ⊆ A' →
      (∀ ℓ ∈ L₂, ∃ c ∈ N_bad, c.Prime ∧ c ≠ 2 ∧ c ∣ ℓ + 1) → L₂.card ≤ K_leaves) :
    ∏ q ∈ A', (((q : ℚ) + 1) / q) ≤
      (((N_thr : ℚ) + 1) / (N_thr - 1)) ^ K_leaves * ((8192 : ℚ) / 8189) := by
  classical
  obtain ⟨g, hg⟩ := exists_child N_bad
  have hA'p : ∀ p ∈ A', p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := fun p hp => hA p (hA' hp)
  have hpos : ∀ p ∈ A', 0 < p := fun p hp => (hA'p p hp).1.pos
  have hg1 : ∀ p ∈ A', g p ∈ A' → g p ≠ 1 := fun p _ h h1 => by
    have := (hA'p _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) A'.card A' rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hA'p p hp).1 (hA'p p hp).2.1 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have hc3 : g p ≠ 3 := fun h3 => hc.2.2 (h3 ▸ hN3)
      exact huniq (g p) hc.1 hc.2.1 hc3 p (hA' hp) p' (hA' hp') (hg p).1 (he ▸ (hg p').1))
    (fun p hp => one_add_le_B (hA'p p hp).1.two_le)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
      exact (mul_le_mul_of_nonneg_left le_rfl h0).trans
        (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hA'p p hp).1 (hA'p p hp).2.1 (hg p).1)))
  have heq : ∏ q ∈ A', (((q : ℚ) + 1) / q) = ∏ q ∈ A', (1 + 1 / (q : ℚ)) := by
    refine Finset.prod_congr rfl fun q hq => ?_
    have : (0 : ℚ) < q := by exact_mod_cast hpos q hq
    field_simp
  rw [heq]
  apply hpath.trans
  let L := A'.filter (fun q => g q ∉ A')
  have hLA' : L ⊆ A' := Finset.filter_subset _ _
  have hLleaf : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N_bad := by
    intro q hq c hc hc2 hd
    obtain ⟨hqA', hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h c hc hc2 hd
    · by_contra hcN
      have hgN := (hg q).2.2.1 h
      exact hgq (hclosed q hqA' (g q) hgN.1 hgN.2.1 hgN.2.2 (hg q).1)
  let L₁ := L.filter (fun ℓ => ∃ k, ℓ + 1 = 2^k)
  let L₂ := L.filter (fun ℓ => ¬ ∃ k, ℓ + 1 = 2^k)
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun ℓ => ∃ k, ℓ + 1 = 2^k)]
  change (∏ ℓ ∈ L₁, (((ℓ : ℚ) + 1) / (ℓ - 1))) * (∏ ℓ ∈ L₂, (((ℓ : ℚ) + 1) / (ℓ - 1))) ≤ _
  have hL₁_sub : L₁ ⊆ A' := (Finset.filter_subset _ _).trans hLA'
  have hL₂_sub : L₂ ⊆ A' := (Finset.filter_subset _ _).trans hLA'
  have hL₁_bound : ∏ ℓ ∈ L₁, (((ℓ : ℚ) + 1) / (ℓ - 1)) ≤ (8192 : ℚ) / 8189 := by
    have hm_min : ∀ q ∈ L₁, 8191 ≤ q := fun q hq =>
      hmers q (hL₁_sub hq) (Finset.mem_filter.mp hq).2
    have hgap : ∀ q ∈ L₁, ∀ s ∈ L₁, q < s → 4 * q + 3 ≤ s := by
      intro q hq s hs hqs
      obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hs).2
      have qp := (hA'p q (hL₁_sub hq)).1
      have sp := (hA'p s (hL₁_sub hs)).1
      have hqodd : Odd j := by
        by_contra he
        rw [Nat.not_odd_iff_even] at he
        obtain ⟨r, rfl⟩ := he
        have hj1 : q + 1 = 2^(r + r) := hj
        have hfac : q + 1 = (2^r)^2 := by rw [hj1, ← pow_mul, mul_two]
        have hq8 : 8191 ≤ q := hm_min q hq
        have h2r : 4 ≤ 2^r := by
          by_contra! hr4
          have : (2^r)^2 < 16 := Nat.pow_lt_pow_left hr4 (by decide)
          omega
        have hqe : q = (2^r - 1) * (2^r + 1) := by
          have h1 : 1 ≤ 2^r := Nat.one_le_two_pow
          zify [h1]
          linear_combination (by exact_mod_cast hfac : (q : ℤ) + 1 = ((2:ℤ)^r)^2)
        have hdvd : 2^r - 1 ∣ q := ⟨2^r + 1, hqe⟩
        rcases (Nat.dvd_prime qp).mp hdvd with h1 | hqeq
        · omega
        · have : 2^r - 1 < (2^r - 1) * (2^r + 1) := by nlinarith
          omega
      have hsodd : Odd k := by
        by_contra he
        rw [Nat.not_odd_iff_even] at he
        obtain ⟨r, rfl⟩ := he
        have hk1 : s + 1 = (2^r)^2 := by rw [hk, ← pow_mul, mul_two]
        have hs8 : 8191 ≤ s := hm_min s hs
        have h2r : 4 ≤ 2^r := by
          by_contra! hr4
          have : (2^r)^2 < 16 := Nat.pow_lt_pow_left hr4 (by decide)
          omega
        have hse : s = (2^r - 1) * (2^r + 1) := by
          have h1 : 1 ≤ 2^r := Nat.one_le_two_pow
          zify [h1]
          linear_combination (by exact_mod_cast hk1 : (s : ℤ) + 1 = ((2:ℤ)^r)^2)
        have hdvd : 2^r - 1 ∣ s := ⟨2^r + 1, hse⟩
        rcases (Nat.dvd_prime sp).mp hdvd with h1 | hseq
        · omega
        · have : 2^r - 1 < (2^r - 1) * (2^r + 1) := by nlinarith
          omega
      have hjk : j < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      have hskip : j + 2 ≤ k := by obtain ⟨b, hb⟩ := hqodd; obtain ⟨c, hc⟩ := hsodd; omega
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hskip
      rw [pow_add] at hpow
      norm_num at hpow
      omega
    have qt := quadruple_tail L₁ 8191 (by decide) hm_min hgap
    norm_num at qt
    rw [Finset.prod_div_distrib]
    exact qt
  have hL₂_card : L₂.card ≤ K_leaves := by
    apply L_nonM_bound L₂ hL₂_sub
    intro ℓ hℓ
    have hno : ¬ ∃ k, ℓ + 1 = 2^k := (Finset.mem_filter.mp hℓ).2
    by_contra! hall
    apply hno
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hcd
    exact hall c (hLleaf ℓ (Finset.mem_filter.mp hℓ).1 c hc hc2 hcd) hc hc2 hcd
  have hL₂_bound : ∏ ℓ ∈ L₂, (((ℓ : ℚ) + 1) / (ℓ - 1)) ≤ (((N_thr : ℚ) + 1) / (N_thr - 1)) ^ K_leaves := by
    have hanti : ∀ ℓ ∈ L₂, (((ℓ : ℚ) + 1) / (ℓ - 1)) ≤ ((N_thr : ℚ) + 1) / (N_thr - 1) := fun ℓ hℓ =>
      B_anti (by omega) (hmin ℓ (hL₂_sub hℓ))
    have h0 : ∀ ℓ ∈ L₂, (0 : ℚ) ≤ ((ℓ : ℚ) + 1) / (ℓ - 1) := fun ℓ hℓ => by
      have : (4 : ℚ) ≤ ℓ := by exact_mod_cast le_trans hthr (hmin ℓ (hL₂_sub hℓ))
      exact div_nonneg (by linarith) (by linarith)
    calc ∏ ℓ ∈ L₂, (((ℓ : ℚ) + 1) / (ℓ - 1))
        ≤ ∏ _ℓ ∈ L₂, (((N_thr : ℚ) + 1) / (N_thr - 1)) := Finset.prod_le_prod h0 hanti
      _ = (((N_thr : ℚ) + 1) / (N_thr - 1)) ^ L₂.card := Finset.prod_const _
      _ ≤ (((N_thr : ℚ) + 1) / (N_thr - 1)) ^ K_leaves := by
          apply pow_le_pow_right₀ _ hL₂_card
          have hN : (4 : ℚ) ≤ N_thr := by exact_mod_cast hthr
          rw [one_le_div (by linarith)]
          linarith
  have hL₁_nonneg : 0 ≤ ∏ ℓ ∈ L₁, (((ℓ : ℚ) + 1) / (ℓ - 1)) :=
    Finset.prod_nonneg fun ℓ hℓ => by
      have : (4 : ℚ) ≤ ℓ := by exact_mod_cast le_trans hthr (hmin ℓ (hL₁_sub hℓ))
      exact div_nonneg (by linarith) (by linarith)
  have hR_nonneg : 0 ≤ (((N_thr : ℚ) + 1) / (N_thr - 1)) ^ K_leaves := by
    have hN : (4 : ℚ) ≤ N_thr := by exact_mod_cast hthr
    exact pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  rw [mul_comm]
  exact mul_le_mul hL₂_bound hL₁_bound hL₁_nonneg hR_nonneg

private theorem small_elim {A : Finset ℕ}
    (hclosed : ∀ p ∈ A, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ A)
    (bound_thr : ℕ) (S : Finset ℕ)
    (hS : ∀ q ∈ A, q < bound_thr → q ∉ S → ¬ 3 ∣ q + 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c < q → c ∈ S) → False)
    (hS_with3 : ∀ q ∈ A, q < bound_thr → q ∉ S → 3 ∣ q + 1 →
      (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c < q → c ∈ S) → False) :
    ∀ q ∈ A, q < bound_thr → q ∈ S := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro hqA hqt
    by_contra hqS
    have hchild : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ q + 1 → c < q → c ∈ S := by
      intro c hc hc2 hc3 hcd hcq
      exact ih c hcq (hclosed q hqA c hc hc2 hc3 hcd) (hcq.trans hqt)
    by_cases h3 : 3 ∣ q + 1
    · exact hS_with3 q hqA hqt hqS h3 hchild
    · exact hS q hqA hqt hqS h3 hchild

private theorem dvd_pow2_mul_finset_prod {n : ℕ} {S : Finset ℕ} (hn0 : 0 < n) (hn : n < 512)
    (h2 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ n → ¬ c * c ∣ n ∧ c ∈ S)
    (hS : ∀ s ∈ S, s.Prime) :
    n ∣ 512 * ∏ s ∈ S, s := by
  have hprod_pos : 0 < ∏ s ∈ S, s := Finset.prod_pos fun s hs => (hS s hs).pos
  have h512_pos : (0 : ℕ) < 512 := by decide
  rw [← Nat.factorization_le_iff_dvd hn0.ne' (mul_pos h512_pos hprod_pos).ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hp2 : p = 2
    · subst hp2
      have h512 : (512 : ℕ) = 2 ^ 9 := by decide
      have hpow : 2 ^ n.factorization 2 ≤ n := Nat.ordProj_le 2 hn0.ne'
      have hlt : n.factorization 2 < 9 := by
        by_contra! hge
        have h512le : 512 ≤ 2 ^ n.factorization 2 := by
          calc 512 = 2 ^ 9 := h512
            _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by decide : 0 < 2) hge
        omega
      have hf : (512 * ∏ s ∈ S, s).factorization 2 = 9 + (∏ s ∈ S, s).factorization 2 := by
        rw [Nat.factorization_mul h512_pos.ne' hprod_pos.ne',
          Finsupp.add_apply, h512, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
      omega
    · by_cases hpn : p ∣ n
      · obtain ⟨hnsq, hpS⟩ := h2 p hp hp2 hpn
        have hn1 : n.factorization p ≤ 1 := by
          by_contra! hge
          exact hnsq ((hp.pow_dvd_iff_le_factorization hn0.ne').mpr hge |> fun h => by rwa [pow_two] at h)
        have hdiv : p ∣ 512 * ∏ s ∈ S, s :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hpS) 512
        have hpos := hp.factorization_pos_of_dvd (mul_pos h512_pos hprod_pos).ne' hdiv
        omega
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
        exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact Nat.zero_le _

def checkRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => f n && checkRange f n

theorem checkRange_true {f : ℕ → Bool} {n : ℕ} (h : checkRange f n = true) :
    ∀ q < n, f q = true := by
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
    intro q hq
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | rfl
    · exact ih h.2 q hlt
    · exact h.1

def hasSmallFactor (q : ℕ) : Bool :=
  [2, 3, 5, 7, 11, 13, 17].any fun d => q != d && q % d == 0

theorem prime_not_hasSmallFactor {q : ℕ} (hq : q.Prime) : hasSmallFactor q = false := by
  rw [Bool.eq_false_iff]
  intro h
  simp only [hasSmallFactor, List.any_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  obtain ⟨d, hd, hne, hmod⟩ := h
  have hd_gt1 : 1 < d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases (Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hmod) with h1 | heq
  · omega
  · exact hne heq.symm

def okA (q : ℕ) : Bool :=
  q < 4 || hasSmallFactor q || q == 5 || q == 7 || q == 11 || q == 43 || q == 23 || q == 31 || q == 127 || q == 137 ||
    (q + 1) % 3 == 0 || (512 * (11 * 43)) % (q + 1) != 0

theorem small_set_A_ok : checkRange okA 300 = true := by decide +kernel

def okB (q : ℕ) : Bool :=
  q < 4 || hasSmallFactor q || q == 5 || q == 7 || q == 11 || q == 127 || q == 23 || q == 31 || q == 43 || q == 137 ||
    (q + 1) % 3 == 0 || (512 * (11 * 127)) % (q + 1) != 0

theorem small_set_B_ok : checkRange okB 300 = true := by decide +kernel

def okC (q : ℕ) : Bool :=
  q < 4 || hasSmallFactor q || q == 5 || q == 7 || q == 11 || q == 23 || q == 137 ||
    q == 31 || q == 47 || q == 61 || q == 127 || q == 191 ||
    (512 * (3 * (31 * (47 * (61 * (127 * 191)))))) % (q + 1) != 0

theorem small_set_C_ok : checkRange okC 250 = true := by decide +kernel

private theorem block_b1_caseA {A : Finset ℕ}
    (hA : ∀ q ∈ A, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (h23 : 23 ∉ A) (h137 : 137 ∉ A) (h5 : 5 ∉ A) (h7 : 7 ∉ A)
    (h31 : 31 ∉ A) (h127 : 127 ∉ A) (h11 : 11 ∈ A) (h43 : 43 ∈ A)
    (hclosed : ∀ p ∈ A, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ A)
    (huniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ A, ∀ p' ∈ A, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hsq : ∀ p ∈ A, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (h11_only3 : ∀ p ∈ A, p ≠ 11 → ¬ 3 ∣ p + 1)
    (hprod_ge : (1179648 : ℚ) / 1048577 ≤ ∏ q ∈ A, (((q : ℚ) + 1) / q)) : False := by
  have hsmallA : ∀ q ∈ A, q < 300 → q ∈ ({11, 43} : Finset ℕ) := by
    apply small_elim hclosed 300 {11, 43}
    · intro q hqA hqt hqS h3 hchild
      have hok := checkRange_true small_set_A_ok q hqt
      have hdvd : q + 1 ∣ 512 * ∏ s ∈ ({11, 43} : Finset ℕ), s := by
        apply dvd_pow2_mul_finset_prod (by omega) (by omega)
        · intro c hc hc2 hcd
          have hc3 : c ≠ 3 := fun h => h3 (h ▸ hcd)
          refine ⟨fun hcc => hsq q hqA c hc hc2 hc3 hcc, ?_⟩
          apply hchild c hc hc2 hc3 hcd
          have := two_mul_le hc hc2 (hA q hqA).1 (hA q hqA).2.1 hcd
          have := hc.two_le
          omega
        · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl <;> norm_num
      rw [Finset.prod_pair (by decide)] at hdvd
      have hsf := prime_not_hasSmallFactor (hA q hqA).1
      have h2le : ¬ q < 4 := by
        have := (hA q hqA).1.two_le
        have := (hA q hqA).2.1
        have := (hA q hqA).2.2
        omega
      have hq5 : q ≠ 5 := fun h => h5 (h ▸ hqA)
      have hq7 : q ≠ 7 := fun h => h7 (h ▸ hqA)
      have hq11 : q ≠ 11 := fun h => hqS (by simp [h])
      have hq43 : q ≠ 43 := fun h => hqS (by simp [h])
      have hq23 : q ≠ 23 := fun h => h23 (h ▸ hqA)
      have hq31 : q ≠ 31 := fun h => h31 (h ▸ hqA)
      have hq127 : q ≠ 127 := fun h => h127 (h ▸ hqA)
      have hq137 : q ≠ 137 := fun h => h137 (h ▸ hqA)
      have hmod3 : (q + 1) % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      have hmodd : (512 * (11 * 43)) % (q + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [okA, h2le, hsf, hq5, hq7, hq11, hq43, hq23, hq31, hq127, hq137, hmod3, hmodd] at hok
    · intro q hqA _ hqS h3 _
      exact h11_only3 q hqA (fun h => hqS (by simp [h])) h3
  let A' := A.filter (fun q => 300 ≤ q)
  have hA_split : A = insert 11 (insert 43 A') := by
    ext q
    simp only [A', Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hq
      by_cases hlt : q < 300
      · have := hsmallA q hq hlt
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> tauto
      · exact Or.inr (Or.inr ⟨hq, by omega⟩)
    · rintro (rfl | rfl | ⟨hq, _⟩) <;> assumption
  have hboundA' : ∏ q ∈ A', (((q : ℚ) + 1) / q) ≤ (301 / 299) ^ 1 * (8192 / 8189) := by
    have hb := prod_sub_bound hA {3, 11, 43} (by decide) A' (Finset.filter_subset _ _)
      (fun p hp c hc hc2 hcN hcd => by
        have hc3 : c ≠ 3 := fun h => hcN (by simp [h])
        have hcA := hclosed p (Finset.mem_filter.mp hp).1 c hc hc2 hc3 hcd
        refine Finset.mem_filter.mpr ⟨hcA, ?_⟩
        by_contra! hlt
        have := hsmallA c hcA hlt
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> apply hcN <;> simp)
      huniq 300 1 (by decide)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun ℓ hℓ ⟨k, hk⟩ => by
        have hℓA := (Finset.mem_filter.mp hℓ).1
        have h300 : 300 ≤ ℓ := (Finset.mem_filter.mp hℓ).2
        by_contra! hlt
        have hms := mersenne_small (hA ℓ hℓA).1 hk hlt
        omega)
      (fun L₂ hL₂ hleaf => by
        have hsub : L₂.card ≤ ({43} : Finset ℕ).card := by
          apply Finset.card_le_card_of_injOn (fun _ => 43)
          · intro ℓ _; simp
          · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ _
            obtain ⟨c₁, hc₁N, _, _, hc₁d⟩ := hleaf ℓ₁ hℓ₁
            obtain ⟨c₂, hc₂N, _, _, hc₂d⟩ := hleaf ℓ₂ hℓ₂
            have hℓ₁A := (Finset.mem_filter.mp (hL₂ hℓ₁)).1
            have hℓ₂A := (Finset.mem_filter.mp (hL₂ hℓ₂)).1
            have hℓ₁ne : ℓ₁ ≠ 11 := by have := (Finset.mem_filter.mp (hL₂ hℓ₁)).2; omega
            have hℓ₂ne : ℓ₂ ≠ 11 := by have := (Finset.mem_filter.mp (hL₂ hℓ₂)).2; omega
            have hℓ₁ne43 : ℓ₁ ≠ 43 := by have := (Finset.mem_filter.mp (hL₂ hℓ₁)).2; omega
            have hℓ₂ne43 : ℓ₂ ≠ 43 := by have := (Finset.mem_filter.mp (hL₂ hℓ₂)).2; omega
            have hc₁_43 : c₁ = 43 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁N
              rcases hc₁N with rfl | rfl | rfl
              · exact absurd hc₁d (h11_only3 ℓ₁ hℓ₁A hℓ₁ne)
              · exact absurd (huniq 11 (by decide) (by decide) (by decide) ℓ₁ hℓ₁A 43 h43 hc₁d (by decide)) hℓ₁ne43
              · rfl
            have hc₂_43 : c₂ = 43 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc₂N
              rcases hc₂N with rfl | rfl | rfl
              · exact absurd hc₂d (h11_only3 ℓ₂ hℓ₂A hℓ₂ne)
              · exact absurd (huniq 11 (by decide) (by decide) (by decide) ℓ₂ hℓ₂A 43 h43 hc₂d (by decide)) hℓ₂ne43
              · rfl
            subst hc₁_43; subst hc₂_43
            exact huniq 43 (by decide) (by decide) (by decide) ℓ₁ hℓ₁A ℓ₂ hℓ₂A hc₁d hc₂d
        simpa using hsub)
    exact hb.trans (by norm_num)
  have h11notin : 11 ∉ insert 43 A' := by
    simp only [Finset.mem_insert, Finset.mem_filter, A']
    rintro (h | ⟨_, h⟩) <;> omega
  have h43notin : 43 ∉ A' := by
    simp only [Finset.mem_filter, A']
    rintro ⟨_, h⟩; omega
  rw [hA_split, Finset.prod_insert h11notin, Finset.prod_insert h43notin] at hprod_ge
  have : (((11 : ℚ) + 1) / 11) * (((43 : ℚ) + 1) / 43) * ∏ q ∈ A', (((q : ℚ) + 1) / q) ≤
      (((11 : ℚ) + 1) / 11) * (((43 : ℚ) + 1) / 43) * ((301 / 299) ^ 1 * (8192 / 8189)) := by
    apply mul_le_mul_of_nonneg_left hboundA' (by norm_num)
  linarith [show (((11 : ℚ) + 1) / 11) * (((43 : ℚ) + 1) / 43) * ((301 / 299) ^ 1 * (8192 / 8189)) < 1179648 / 1048577 by norm_num]

private theorem block_b1_caseB {A : Finset ℕ}
    (hA : ∀ q ∈ A, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (h23 : 23 ∉ A) (h137 : 137 ∉ A) (h5 : 5 ∉ A) (h7 : 7 ∉ A)
    (h31 : 31 ∉ A) (h43 : 43 ∉ A) (_h11 : 11 ∈ A)
    (hclosed : ∀ p ∈ A, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ A)
    (huniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ A, ∀ p' ∈ A, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hsq : ∀ p ∈ A, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (h11_only3 : ∀ p ∈ A, p ≠ 11 → ¬ 3 ∣ p + 1)
    (hge1_A : ∀ p ∈ A, (1 : ℚ) ≤ ((p : ℚ) + 1) / p)
    (hprod_ge : (1179648 : ℚ) / 1048577 ≤ ∏ q ∈ A, (((q : ℚ) + 1) / q)) : False := by
  have hsmallB : ∀ q ∈ A, q < 300 → q ∈ ({11, 127} : Finset ℕ) := by
    apply small_elim hclosed 300 {11, 127}
    · intro q hqA hqt hqS h3 hchild
      have hok := checkRange_true small_set_B_ok q hqt
      have hdvd : q + 1 ∣ 512 * ∏ s ∈ ({11, 127} : Finset ℕ), s := by
        apply dvd_pow2_mul_finset_prod (by omega) (by omega)
        · intro c hc hc2 hcd
          have hc3 : c ≠ 3 := fun h => h3 (h ▸ hcd)
          refine ⟨fun hcc => hsq q hqA c hc hc2 hc3 hcc, ?_⟩
          apply hchild c hc hc2 hc3 hcd
          have := two_mul_le hc hc2 (hA q hqA).1 (hA q hqA).2.1 hcd
          have := hc.two_le
          omega
        · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs; rcases hs with rfl | rfl <;> norm_num
      rw [Finset.prod_pair (by decide)] at hdvd
      have hsf := prime_not_hasSmallFactor (hA q hqA).1
      have h2le : ¬ q < 4 := by
        have := (hA q hqA).1.two_le
        have := (hA q hqA).2.1
        have := (hA q hqA).2.2
        omega
      have hq5 : q ≠ 5 := fun h => h5 (h ▸ hqA)
      have hq7 : q ≠ 7 := fun h => h7 (h ▸ hqA)
      have hq11 : q ≠ 11 := fun h => hqS (by simp [h])
      have hq127 : q ≠ 127 := fun h => hqS (by simp [h])
      have hq23 : q ≠ 23 := fun h => h23 (h ▸ hqA)
      have hq31 : q ≠ 31 := fun h => h31 (h ▸ hqA)
      have hq43 : q ≠ 43 := fun h => h43 (h ▸ hqA)
      have hq137 : q ≠ 137 := fun h => h137 (h ▸ hqA)
      have hmod3 : (q + 1) % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      have hmodd : (512 * (11 * 127)) % (q + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [okB, h2le, hsf, hq5, hq7, hq11, hq127, hq23, hq31, hq43, hq137, hmod3, hmodd] at hok
    · intro q hqA _ hqS h3 _
      exact h11_only3 q hqA (fun h => hqS (by simp [h])) h3
  let A' := A.filter (fun q => 300 ≤ q)
  have hboundA' : ∏ q ∈ A', (((q : ℚ) + 1) / q) ≤ (301 / 299) ^ 2 * (8192 / 8189) := by
    have hb := prod_sub_bound hA {3, 11, 127} (by decide) A' (Finset.filter_subset _ _)
      (fun p hp c hc hc2 hcN hcd => by
        have hc3 : c ≠ 3 := fun h => hcN (by simp [h])
        have hcA := hclosed p (Finset.mem_filter.mp hp).1 c hc hc2 hc3 hcd
        refine Finset.mem_filter.mpr ⟨hcA, ?_⟩
        by_contra! hlt
        have := hsmallB c hcA hlt
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> apply hcN <;> simp)
      huniq 300 2 (by decide)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun ℓ hℓ ⟨k, hk⟩ => by
        have hℓA := (Finset.mem_filter.mp hℓ).1
        have h300 : 300 ≤ ℓ := (Finset.mem_filter.mp hℓ).2
        by_contra! hlt
        have hms := mersenne_small (hA ℓ hℓA).1 hk hlt
        omega)
      (fun L₂ hL₂ hleaf => by
        have hsub : L₂.card ≤ ({11, 127} : Finset ℕ).card := by
          apply Finset.card_le_card_of_injOn (fun ℓ => if 11 ∣ ℓ + 1 then 11 else 127)
          · intro ℓ _
            by_cases h11d : 11 ∣ ℓ + 1 <;> simp [h11d]
          · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
            obtain ⟨c₁, hc₁N, _, _, hc₁d⟩ := hleaf ℓ₁ hℓ₁
            obtain ⟨c₂, hc₂N, _, _, hc₂d⟩ := hleaf ℓ₂ hℓ₂
            have hℓ₁A := (Finset.mem_filter.mp (hL₂ hℓ₁)).1
            have hℓ₂A := (Finset.mem_filter.mp (hL₂ hℓ₂)).1
            have hℓ₁ne : ℓ₁ ≠ 11 := by have := (Finset.mem_filter.mp (hL₂ hℓ₁)).2; omega
            have hℓ₂ne : ℓ₂ ≠ 11 := by have := (Finset.mem_filter.mp (hL₂ hℓ₂)).2; omega
            have h1 : c₁ = 11 ∨ c₁ = 127 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁N
              rcases hc₁N with rfl | rfl | rfl
              · exact absurd hc₁d (h11_only3 ℓ₁ hℓ₁A hℓ₁ne)
              · exact Or.inl rfl
              · exact Or.inr rfl
            have h2 : c₂ = 11 ∨ c₂ = 127 := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hc₂N
              rcases hc₂N with rfl | rfl | rfl
              · exact absurd hc₂d (h11_only3 ℓ₂ hℓ₂A hℓ₂ne)
              · exact Or.inl rfl
              · exact Or.inr rfl
            by_cases d1 : 11 ∣ ℓ₁ + 1 <;> by_cases d2 : 11 ∣ ℓ₂ + 1 <;> simp [d1, d2] at heq
            · exact huniq 11 (by decide) (by decide) (by decide) ℓ₁ hℓ₁A ℓ₂ hℓ₂A d1 d2
            · have h127_1 : 127 ∣ ℓ₁ + 1 := h1.resolve_left (fun h => d1 (h ▸ hc₁d)) ▸ hc₁d
              have h127_2 : 127 ∣ ℓ₂ + 1 := h2.resolve_left (fun h => d2 (h ▸ hc₂d)) ▸ hc₂d
              exact huniq 127 (by norm_num) (by decide) (by decide) ℓ₁ hℓ₁A ℓ₂ hℓ₂A h127_1 h127_2
        simpa using hsub)
    exact hb.trans (by norm_num)
  let A_lo := A.filter (fun q => q < 300)
  have hA_split : A = A_lo ∪ A' := by
    ext q
    simp only [A_lo, A', Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq; by_cases h : q < 300 <;> [exact Or.inl ⟨hq, h⟩; exact Or.inr ⟨hq, by omega⟩]
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj : Disjoint A_lo A' := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hprod_split : ∏ q ∈ A, (((q : ℚ) + 1) / q) =
      (∏ q ∈ A_lo, (((q : ℚ) + 1) / q)) * ∏ q ∈ A', (((q : ℚ) + 1) / q) := by
    rw [hA_split, Finset.prod_union hdisj]
  have hlo_sub : A_lo ⊆ ({11, 127} : Finset ℕ) := fun q hq =>
    hsmallB q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hlo_bound : ∏ q ∈ A_lo, (((q : ℚ) + 1) / q) ≤ (((11 : ℚ) + 1) / 11) * (((127 : ℚ) + 1) / 127) := by
    have h1 : ∀ q ∈ ({11, 127} : Finset ℕ), (1 : ℚ) ≤ ((q : ℚ) + 1) / q := fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> norm_num
    have hle := rat_prod_le_of_subset hlo_sub h1
    rw [Finset.prod_pair (by decide)] at hle
    exact hle
  have hA'_pos : 0 ≤ ∏ q ∈ A', (((q : ℚ) + 1) / q) :=
    Finset.prod_nonneg fun q hq => le_trans zero_le_one (hge1_A q (Finset.mem_filter.mp hq).1)
  rw [hprod_split] at hprod_ge
  have hmul := mul_le_mul hlo_bound hboundA' hA'_pos (by norm_num)
  linarith [show ((((11 : ℚ) + 1) / 11) * (((127 : ℚ) + 1) / 127)) * ((301 / 299) ^ 2 * (8192 / 8189)) < 1179648 / 1048577 by norm_num]

private theorem block_b1_caseC {A : Finset ℕ}
    (hA : ∀ q ∈ A, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (h23 : 23 ∉ A) (h137 : 137 ∉ A) (h5 : 5 ∉ A) (h7 : 7 ∉ A) (h11 : 11 ∉ A)
    (hclosed : ∀ p ∈ A, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p + 1 → c ∈ A)
    (huniq : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ A, ∀ p' ∈ A, c ∣ p + 1 → c ∣ p' + 1 → p = p')
    (hsq : ∀ p ∈ A, ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ¬ c * c ∣ p + 1)
    (hnot9 : ∀ p ∈ A, ¬ 9 ∣ p + 1)
    (h3uniq : ∀ p ∈ A, ∀ p' ∈ A, 3 ∣ p + 1 → 3 ∣ p' + 1 → p = p')
    (hge1_A : ∀ p ∈ A, (1 : ℚ) ≤ ((p : ℚ) + 1) / p)
    (hprod_ge : (1179648 : ℚ) / 1048577 ≤ ∏ q ∈ A, (((q : ℚ) + 1) / q)) : False := by
  have hsmallC : ∀ q ∈ A, q < 250 → q ∈ ({31, 47, 61, 127, 191} : Finset ℕ) := by
    apply small_elim hclosed 250 {31, 47, 61, 127, 191}
    · intro q hqA hqt hqS h3 hchild
      have hok := checkRange_true small_set_C_ok q hqt
      have hdvd0 : q + 1 ∣ 512 * ∏ s ∈ ({31, 47, 61, 127, 191} : Finset ℕ), s := by
        apply dvd_pow2_mul_finset_prod (by omega) (by omega)
        · intro c hc hc2 hcd
          have hc3 : c ≠ 3 := fun h => h3 (h ▸ hcd)
          refine ⟨fun hcc => hsq q hqA c hc hc2 hc3 hcc, ?_⟩
          apply hchild c hc hc2 hc3 hcd
          have := two_mul_le hc hc2 (hA q hqA).1 (hA q hqA).2.1 hcd
          have := hc.two_le
          omega
        · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hprod_eq5 : ∏ s ∈ ({31, 47, 61, 127, 191} : Finset ℕ), s = 31 * (47 * (61 * (127 * 191))) := by norm_num
      rw [hprod_eq5] at hdvd0
      have hdvd : q + 1 ∣ 512 * (3 * (31 * (47 * (61 * (127 * 191))))) :=
        hdvd0.trans (by rw [← mul_assoc]; exact mul_dvd_mul_left 512 (dvd_mul_left _ 3))
      have hsf := prime_not_hasSmallFactor (hA q hqA).1
      have h2le : ¬ q < 4 := by
        have := (hA q hqA).1.two_le
        have := (hA q hqA).2.1
        have := (hA q hqA).2.2
        omega
      have hq5 : q ≠ 5 := fun h => h5 (h ▸ hqA)
      have hq7 : q ≠ 7 := fun h => h7 (h ▸ hqA)
      have hq11 : q ≠ 11 := fun h => h11 (h ▸ hqA)
      have hq23 : q ≠ 23 := fun h => h23 (h ▸ hqA)
      have hq137 : q ≠ 137 := fun h => h137 (h ▸ hqA)
      have hq31 : q ≠ 31 := fun h => hqS (by simp [h])
      have hq47 : q ≠ 47 := fun h => hqS (by simp [h])
      have hq61 : q ≠ 61 := fun h => hqS (by simp [h])
      have hq127 : q ≠ 127 := fun h => hqS (by simp [h])
      have hq191 : q ≠ 191 := fun h => hqS (by simp [h])
      have hmodd : (512 * (3 * (31 * (47 * (61 * (127 * 191)))))) % (q + 1) = 0 :=
        Nat.mod_eq_zero_of_dvd hdvd
      simp [okC, h2le, hsf, hq5, hq7, hq11, hq23, hq137, hq31, hq47, hq61, hq127, hq191, hmodd] at hok
    · intro q hqA hqt hqS _ hchild
      have hok := checkRange_true small_set_C_ok q hqt
      have hdvd0 : q + 1 ∣ 512 * ∏ s ∈ ({3, 31, 47, 61, 127, 191} : Finset ℕ), s := by
        apply dvd_pow2_mul_finset_prod (by omega) (by omega)
        · intro c hc hc2 hcd
          by_cases hc3 : c = 3
          · subst hc3
            refine ⟨hnot9 q hqA, by decide⟩
          · refine ⟨fun hcc => hsq q hqA c hc hc2 hc3 hcc, ?_⟩
            have hmem := hchild c hc hc2 hc3 hcd (by
              have := two_mul_le hc hc2 (hA q hqA).1 (hA q hqA).2.1 hcd
              have := hc.two_le; omega)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
            tauto
        · intro s hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      have hprod_eq6 : ∏ s ∈ ({3, 31, 47, 61, 127, 191} : Finset ℕ), s = 3 * (31 * (47 * (61 * (127 * 191)))) := by norm_num
      rw [hprod_eq6] at hdvd0
      have hsf := prime_not_hasSmallFactor (hA q hqA).1
      have h2le : ¬ q < 4 := by
        have := (hA q hqA).1.two_le
        have := (hA q hqA).2.1
        have := (hA q hqA).2.2
        omega
      have hq5 : q ≠ 5 := fun h => h5 (h ▸ hqA)
      have hq7 : q ≠ 7 := fun h => h7 (h ▸ hqA)
      have hq11 : q ≠ 11 := fun h => h11 (h ▸ hqA)
      have hq23 : q ≠ 23 := fun h => h23 (h ▸ hqA)
      have hq137 : q ≠ 137 := fun h => h137 (h ▸ hqA)
      have hq31 : q ≠ 31 := fun h => hqS (by simp [h])
      have hq47 : q ≠ 47 := fun h => hqS (by simp [h])
      have hq61 : q ≠ 61 := fun h => hqS (by simp [h])
      have hq127 : q ≠ 127 := fun h => hqS (by simp [h])
      have hq191 : q ≠ 191 := fun h => hqS (by simp [h])
      have hmodd : (512 * (3 * (31 * (47 * (61 * (127 * 191)))))) % (q + 1) = 0 :=
        Nat.mod_eq_zero_of_dvd hdvd0
      simp [okC, h2le, hsf, hq5, hq7, hq11, hq23, hq137, hq31, hq47, hq61, hq127, hq191, hmodd] at hok
  let A' := A.filter (fun q => 250 ≤ q)
  have h47_191 : ¬ (47 ∈ A ∧ 191 ∈ A) := by
    rintro ⟨h47, h191⟩
    exact (by decide : 47 ≠ 191) (h3uniq 47 h47 191 h191 (by decide) (by decide))
  have hboundA' : ∏ q ∈ A', (((q : ℚ) + 1) / q) ≤ (251 / 249) ^ 4 * (8192 / 8189) := by
    have hb := prod_sub_bound hA {3, 31, 47, 61, 127, 191} (by decide) A' (Finset.filter_subset _ _)
      (fun p hp c hc hc2 hcN hcd => by
        have hc3 : c ≠ 3 := fun h => hcN (by simp [h])
        have hcA := hclosed p (Finset.mem_filter.mp hp).1 c hc hc2 hc3 hcd
        refine Finset.mem_filter.mpr ⟨hcA, ?_⟩
        by_contra! hlt
        have := hsmallC c hcA hlt
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl | rfl | rfl <;> apply hcN <;> simp)
      huniq 250 4 (by decide)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun ℓ hℓ ⟨k, hk⟩ => by
        have hℓA := (Finset.mem_filter.mp hℓ).1
        have h250 : 250 ≤ ℓ := (Finset.mem_filter.mp hℓ).2
        by_contra! hlt
        have hms := mersenne_small (hA ℓ hℓA).1 hk hlt
        omega)
      (fun L₂ hL₂ hleaf => by
        let tag : ℕ → ℕ := fun ℓ =>
          if 31 ∣ ℓ + 1 then 31 else
          if 61 ∣ ℓ + 1 then 61 else
          if 127 ∣ ℓ + 1 then 127 else 3
        have htag_mem : ∀ ℓ, tag ℓ ∈ ({3, 31, 61, 127} : Finset ℕ) := fun ℓ => by
          dsimp [tag]; split_ifs <;> simp
        have htag_31 : ∀ ℓ, tag ℓ = 31 → 31 ∣ ℓ + 1 := fun ℓ h => by
          dsimp [tag] at h; by_cases h1 : 31 ∣ ℓ + 1; · exact h1
          rw [if_neg h1] at h; split_ifs at h <;> omega
        have htag_61 : ∀ ℓ, tag ℓ = 61 → 61 ∣ ℓ + 1 := fun ℓ h => by
          dsimp [tag] at h
          by_cases h1 : 31 ∣ ℓ + 1; · rw [if_pos h1] at h; omega
          by_cases h2 : 61 ∣ ℓ + 1; · exact h2
          rw [if_neg h1, if_neg h2] at h; split_ifs at h <;> omega
        have htag_127 : ∀ ℓ, tag ℓ = 127 → 127 ∣ ℓ + 1 := fun ℓ h => by
          dsimp [tag] at h
          by_cases h1 : 31 ∣ ℓ + 1; · rw [if_pos h1] at h; omega
          by_cases h2 : 61 ∣ ℓ + 1; · rw [if_neg h1, if_pos h2] at h; omega
          by_cases h3 : 127 ∣ ℓ + 1; · exact h3
          rw [if_neg h1, if_neg h2, if_neg h3] at h; omega
        have htag_3 : ∀ ℓ ∈ L₂, tag ℓ = 3 → 3 ∣ ℓ + 1 ∨ 47 ∣ ℓ + 1 ∨ 191 ∣ ℓ + 1 := by
          intro ℓ hℓ h
          have hn31 : ¬ 31 ∣ ℓ + 1 := fun hd => by
            have : tag ℓ = 31 := by dsimp [tag]; simp [hd]
            omega
          have hn61 : ¬ 61 ∣ ℓ + 1 := fun hd => by
            have : tag ℓ = 61 := by dsimp [tag]; simp [hn31, hd]
            omega
          have hn127 : ¬ 127 ∣ ℓ + 1 := fun hd => by
            have : tag ℓ = 127 := by dsimp [tag]; simp [hn31, hn61, hd]
            omega
          obtain ⟨c, hcN, _, _, hcd⟩ := hleaf ℓ hℓ
          simp only [Finset.mem_insert, Finset.mem_singleton] at hcN
          rcases hcN with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl hcd
          · exact absurd hcd hn31
          · exact Or.inr (Or.inl hcd)
          · exact absurd hcd hn61
          · exact absurd hcd hn127
          · exact Or.inr (Or.inr hcd)
        have hsub : L₂.card ≤ ({3, 31, 61, 127} : Finset ℕ).card := by
          apply Finset.card_le_card_of_injOn tag
          · intro ℓ _; exact htag_mem ℓ
          · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
            have hℓ₁A := (Finset.mem_filter.mp (hL₂ hℓ₁)).1
            have hℓ₂A := (Finset.mem_filter.mp (hL₂ hℓ₂)).1
            have hℓ₁_ge : 250 ≤ ℓ₁ := (Finset.mem_filter.mp (hL₂ hℓ₁)).2
            have hℓ₂_ge : 250 ≤ ℓ₂ := (Finset.mem_filter.mp (hL₂ hℓ₂)).2
            have hval : tag ℓ₁ = 31 ∨ tag ℓ₁ = 61 ∨ tag ℓ₁ = 127 ∨ tag ℓ₁ = 3 := by
              have := htag_mem ℓ₁
              simp only [Finset.mem_insert, Finset.mem_singleton] at this
              tauto
            rcases hval with hv | hv | hv | hv
            · exact huniq 31 (by norm_num) (by decide) (by decide) ℓ₁ hℓ₁A ℓ₂ hℓ₂A
                (htag_31 ℓ₁ hv) (htag_31 ℓ₂ (heq ▸ hv))
            · exact huniq 61 (by norm_num) (by decide) (by decide) ℓ₁ hℓ₁A ℓ₂ hℓ₂A
                (htag_61 ℓ₁ hv) (htag_61 ℓ₂ (heq ▸ hv))
            · exact huniq 127 (by norm_num) (by decide) (by decide) ℓ₁ hℓ₁A ℓ₂ hℓ₂A
                (htag_127 ℓ₁ hv) (htag_127 ℓ₂ (heq ▸ hv))
            · rcases htag_3 ℓ₁ hℓ₁ hv with d1 | d1 | d1 <;>
              rcases htag_3 ℓ₂ hℓ₂ (heq ▸ hv) with d2 | d2 | d2
              · exact h3uniq ℓ₁ hℓ₁A ℓ₂ hℓ₂A d1 d2
              · exfalso; have h47A := hclosed ℓ₂ hℓ₂A 47 (by norm_num) (by decide) (by decide) d2
                exact (by omega : ℓ₁ ≠ 47) (h3uniq ℓ₁ hℓ₁A 47 h47A d1 (by decide))
              · exfalso; have h191A := hclosed ℓ₂ hℓ₂A 191 (by norm_num) (by decide) (by decide) d2
                exact (by omega : ℓ₁ ≠ 191) (h3uniq ℓ₁ hℓ₁A 191 h191A d1 (by decide))
              · exfalso; have h47A := hclosed ℓ₁ hℓ₁A 47 (by norm_num) (by decide) (by decide) d1
                exact (by omega : ℓ₂ ≠ 47) (h3uniq ℓ₂ hℓ₂A 47 h47A d2 (by decide))
              · exact huniq 47 (by norm_num) (by decide) (by decide) ℓ₁ hℓ₁A ℓ₂ hℓ₂A d1 d2
              · exfalso; have h47A := hclosed ℓ₁ hℓ₁A 47 (by norm_num) (by decide) (by decide) d1
                have h191A := hclosed ℓ₂ hℓ₂A 191 (by norm_num) (by decide) (by decide) d2
                exact h47_191 ⟨h47A, h191A⟩
              · exfalso; have h191A := hclosed ℓ₁ hℓ₁A 191 (by norm_num) (by decide) (by decide) d1
                exact (by omega : ℓ₂ ≠ 191) (h3uniq ℓ₂ hℓ₂A 191 h191A d2 (by decide))
              · exfalso; have h191A := hclosed ℓ₁ hℓ₁A 191 (by norm_num) (by decide) (by decide) d1
                have h47A := hclosed ℓ₂ hℓ₂A 47 (by norm_num) (by decide) (by decide) d2
                exact h47_191 ⟨h47A, h191A⟩
              · exact huniq 191 (by norm_num) (by decide) (by decide) ℓ₁ hℓ₁A ℓ₂ hℓ₂A d1 d2
        simpa using hsub)
    exact hb.trans (by norm_num)
  let A_lo := A.filter (fun q => q < 250)
  have hA_split : A = A_lo ∪ A' := by
    ext q
    simp only [A_lo, A', Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hq; by_cases h : q < 250 <;> [exact Or.inl ⟨hq, h⟩; exact Or.inr ⟨hq, by omega⟩]
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
  have hdisj : Disjoint A_lo A' := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hprod_split : ∏ q ∈ A, (((q : ℚ) + 1) / q) =
      (∏ q ∈ A_lo, (((q : ℚ) + 1) / q)) * ∏ q ∈ A', (((q : ℚ) + 1) / q) := by
    rw [hA_split, Finset.prod_union hdisj]
  have hlo_sub : A_lo ⊆ ({31, 47, 61, 127, 191} : Finset ℕ) := fun q hq =>
    hsmallC q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2
  have hlo_bound : ∏ q ∈ A_lo, (((q : ℚ) + 1) / q) ≤
      (((31 : ℚ) + 1) / 31) * (((61 : ℚ) + 1) / 61) * (((127 : ℚ) + 1) / 127) * (((47 : ℚ) + 1) / 47) := by
    let S_no3 : Finset ℕ := {31, 61, 127}
    have h1_no3 : ∀ q ∈ S_no3, (1 : ℚ) ≤ ((q : ℚ) + 1) / q := fun q hq => by
      simp only [S_no3, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> norm_num
    have hle_no3 : ∀ T : Finset ℕ, T ⊆ S_no3 →
        ∏ q ∈ T, (((q : ℚ) + 1) / q) ≤ (((31 : ℚ) + 1) / 31) * (((61 : ℚ) + 1) / 61) * (((127 : ℚ) + 1) / 127) := by
      intro T hT
      have h := rat_prod_le_of_subset hT h1_no3
      have hpair : ∏ q ∈ S_no3, (((q : ℚ) + 1) / q) =
          (((31 : ℚ) + 1) / 31) * (((61 : ℚ) + 1) / 61) * (((127 : ℚ) + 1) / 127) := by
        dsimp [S_no3]
        rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
        ring
      linarith
    by_cases h47 : 47 ∈ A_lo
    · have h191 : 191 ∉ A_lo := fun h => h47_191 ⟨(Finset.mem_filter.mp h47).1, (Finset.mem_filter.mp h).1⟩
      have hsub : A_lo.erase 47 ⊆ S_no3 := fun q hq => by
        obtain ⟨hq47, hqlo⟩ := Finset.mem_erase.mp hq
        have := hlo_sub hqlo
        simp only [S_no3, Finset.mem_insert, Finset.mem_singleton] at this ⊢
        rcases this with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd rfl hq47
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hqlo h191
      rw [← Finset.mul_prod_erase A_lo _ h47]
      have := hle_no3 (A_lo.erase 47) hsub
      nlinarith [show (0 : ℚ) ≤ ((47 : ℚ) + 1) / 47 by norm_num]
    · by_cases h191 : 191 ∈ A_lo
      · have hsub : A_lo.erase 191 ⊆ S_no3 := fun q hq => by
          obtain ⟨hq191, hqlo⟩ := Finset.mem_erase.mp hq
          have := hlo_sub hqlo
          simp only [S_no3, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hqlo h47
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd rfl hq191
        rw [← Finset.mul_prod_erase A_lo _ h191]
        have := hle_no3 (A_lo.erase 191) hsub
        have h47_191_le : (((191 : ℚ) + 1) / 191) ≤ (((47 : ℚ) + 1) / 47) := by norm_num
        have hpos' : 0 ≤ ∏ q ∈ A_lo.erase 191, (((q : ℚ) + 1) / q) :=
          Finset.prod_nonneg fun q hq => le_trans zero_le_one (hge1_A q (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1)
        nlinarith
      · have hsub : A_lo ⊆ S_no3 := fun q hq => by
          have := hlo_sub hq
          simp only [S_no3, Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hq h47
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd hq h191
        have := hle_no3 A_lo hsub
        have hpos' : 0 ≤ ∏ q ∈ A_lo, (((q : ℚ) + 1) / q) :=
          Finset.prod_nonneg fun q hq => le_trans zero_le_one (hge1_A q (Finset.mem_filter.mp hq).1)
        nlinarith [show (1 : ℚ) ≤ ((47 : ℚ) + 1) / 47 by norm_num]
  have hA'_pos : 0 ≤ ∏ q ∈ A', (((q : ℚ) + 1) / q) :=
    Finset.prod_nonneg fun q hq => le_trans zero_le_one (hge1_A q (Finset.mem_filter.mp hq).1)
  rw [hprod_split] at hprod_ge
  have hmul := mul_le_mul hlo_bound hboundA' hA'_pos (by norm_num)
  linarith [show ((((31 : ℚ) + 1) / 31) * (((61 : ℚ) + 1) / 61) * (((127 : ℚ) + 1) / 127) * (((47 : ℚ) + 1) / 47)) *
      ((251 / 249) ^ 4 * (8192 / 8189)) < 1179648 / 1048577 by norm_num]

theorem block_b1_impossible {X m a : ℕ} {A : Finset ℕ}
    (hm20 : 20 ≤ m) (hX : 3 * X = 2^m + 1) (hX3 : ¬ 3 ∣ X)
    (hA : ∀ q ∈ A, q.Prime ∧ q ≠ 2 ∧ q ≠ 3)
    (h23 : 23 ∉ A) (h137 : 137 ∉ A) (_h547 : 547 ∉ A)
    (hbal : X * (∏ q ∈ A, (q + 1)) = 2^a * 3 * (∏ q ∈ A, q))
    (hle : ∏ q ∈ A, (((q : ℚ) + 1) / q) < 2) : False := by
  have hX1 : 1 < X := by
    have : 2^20 ≤ 2^m := Nat.pow_le_pow_right (by decide) hm20
    omega
  have hXodd : Odd X := by
    have h2 : 2 ∣ 2^m := dvd_pow_self 2 (by omega)
    rw [Nat.odd_iff]
    omega
  have hAne : A.Nonempty := by
    let r := X.minFac
    have hrp : r.Prime := Nat.minFac_prime hX1.ne'
    have hrd : r ∣ X := Nat.minFac_dvd X
    have hr2 : r ≠ 2 := by
      intro h
      have h2X : 2 ∣ X := h ▸ hrd
      have hm0 : X % 2 = 0 := Nat.mod_eq_zero_of_dvd h2X
      have hm1 := Nat.odd_iff.mp hXodd
      omega
    have hr3 : r ≠ 3 := by intro h; rw [h] at hrd; exact hX3 hrd
    have hd : r ∣ 2^a * 3 * ∏ q ∈ A, q := hbal ▸ (hrd.mul_right _)
    rcases (Nat.Prime.dvd_mul hrp).mp hd with h | h
    · rcases (Nat.Prime.dvd_mul hrp).mp h with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp (hrp.dvd_of_dvd_pow h)) hr2
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp h) hr3
    · obtain ⟨q, hq, _⟩ := (Prime.dvd_finsetProd_iff hrp.prime _).mp h
      exact ⟨q, hq⟩
  have hprod_gt1 : (1 : ℚ) < ∏ q ∈ A, (((q : ℚ) + 1) / q) := by
    obtain ⟨q₀, hq₀⟩ := hAne
    have hge1 : ∀ q ∈ A, (1 : ℚ) ≤ ((q : ℚ) + 1) / q := fun q hq => by
      have : (0 : ℚ) < q := by exact_mod_cast (hA q hq).1.pos
      rw [le_div_iff₀ this]; linarith
    have hgt1 : (1 : ℚ) < ((q₀ : ℚ) + 1) / q₀ := by
      have : (0 : ℚ) < q₀ := by exact_mod_cast (hA q₀ hq₀).1.pos
      rw [lt_div_iff₀ this]; linarith
    have hrest : (1 : ℚ) ≤ ∏ q ∈ A.erase q₀, (((q : ℚ) + 1) / q) :=
      rat_one_le_prod (A.erase q₀) _ fun q hq => hge1 q (Finset.mem_of_mem_erase hq)
    have hpos0 : (0 : ℚ) ≤ ((q₀ : ℚ) + 1) / q₀ := le_trans zero_le_one hgt1.le
    have hmul := mul_le_mul_of_nonneg_left hrest hpos0
    rw [mul_one, Finset.mul_prod_erase A (fun q : ℕ => ((q : ℚ) + 1) / q) hq₀] at hmul
    exact lt_of_lt_of_le hgt1 hmul
  have hprod_eq : ∏ q ∈ A, (((q : ℚ) + 1) / q) = (9 : ℚ) * 2^a / (2^m + 1) := by
    have hqprod : (0 : ℚ) < ∏ q ∈ A, (q : ℚ) :=
      Finset.prod_pos fun q hq => by exact_mod_cast (hA q hq).1.pos
    have hcast : (X : ℚ) * ∏ q ∈ A, ((q : ℚ) + 1) = (2 : ℚ)^a * 3 * ∏ q ∈ A, (q : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) hbal
      push_cast at h
      exact h
    have hXcast : (3 : ℚ) * X = (2 : ℚ)^m + 1 := by exact_mod_cast hX
    rw [Finset.prod_div_distrib, div_eq_div_iff hqprod.ne' (by positivity)]
    calc (∏ q ∈ A, ((q : ℚ) + 1)) * ((2 : ℚ)^m + 1)
        = (∏ q ∈ A, ((q : ℚ) + 1)) * (3 * (X : ℚ)) := by rw [← hXcast]
      _ = 3 * ((X : ℚ) * ∏ q ∈ A, ((q : ℚ) + 1)) := by ring
      _ = 3 * ((2 : ℚ)^a * 3 * ∏ q ∈ A, (q : ℚ)) := by rw [hcast]
      _ = (9 : ℚ) * 2^a * ∏ q ∈ A, (q : ℚ) := by ring
  have ha_eq : a = m - 3 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle_a : 2^a ≤ 2^(m - 4) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2^(m - 4) * 16 = 2^m := by rw [show (16 : ℕ) = 2^4 by decide, ← pow_add, show m - 4 + 4 = m by omega]
      have hnum : (9 : ℚ) * 2^a < 2^m + 1 := by
        have h1 : (2 : ℚ)^a ≤ 2^(m - 4) := by exact_mod_cast hle_a
        have h2 : (2 : ℚ)^(m - 4) * 16 = 2^m := by exact_mod_cast hpow
        have h3 : (0 : ℚ) < 2^(m - 4) := by positivity
        linarith
      rw [hprod_eq, lt_div_iff₀ (by positivity)] at hprod_gt1
      linarith
    · have hge_a : 2^(m - 2) ≤ 2^a := Nat.pow_le_pow_right (by decide) (by omega)
      have hpow : 2^(m - 2) * 4 = 2^m := by rw [show (4 : ℕ) = 2^2 by decide, ← pow_add, show m - 2 + 2 = m by omega]
      have hm2 : 2 ≤ 2^(m - 2) := by
        have : 2^1 ≤ 2^(m - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        simpa using this
      have hnum : 2 * ((2 : ℚ)^m + 1) ≤ (9 : ℚ) * 2^a := by
        have h1 : (2 : ℚ)^(m - 2) ≤ 2^a := by exact_mod_cast hge_a
        have h2 : (2 : ℚ)^(m - 2) * 4 = 2^m := by exact_mod_cast hpow
        have h3 : (2 : ℚ) ≤ 2^(m - 2) := by exact_mod_cast hm2
        linarith
      rw [hprod_eq, div_lt_iff₀ (by positivity)] at hle
      linarith
  have hprod_lt : ∏ q ∈ A, (((q : ℚ) + 1) / q) < 9 / 8 := by
    rw [hprod_eq, ha_eq]
    have hpow : (2 : ℚ)^(m - 3) * 8 = 2^m := by
      have : 2^(m - 3) * 2^3 = 2^m := by rw [← pow_add, show m - 3 + 3 = m by omega]
      exact_mod_cast this
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hprod_ge : (1179648 : ℚ) / 1048577 ≤ ∏ q ∈ A, (((q : ℚ) + 1) / q) := by
    rw [hprod_eq, ha_eq]
    have hpow : (2 : ℚ)^(m - 3) * 8 = 2^m := by
      have : 2^(m - 3) * 2^3 = 2^m := by rw [← pow_add, show m - 3 + 3 = m by omega]
      exact_mod_cast this
    have h20 : (2 : ℚ)^20 ≤ 2^m := by exact_mod_cast Nat.pow_le_pow_right (by decide) hm20
    rw [le_div_iff₀ (by positivity)]
    norm_num at h20 ⊢
    nlinarith
  have hge1_A : ∀ p ∈ A, (1 : ℚ) ≤ ((p : ℚ) + 1) / p := fun p hp => by
    have : (0 : ℚ) < p := by exact_mod_cast (hA p hp).1.pos
    rw [le_div_iff₀ this]; linarith
  have hmem_bound : ∀ q ∈ A, (((q : ℚ) + 1) / q) < 9 / 8 := by
    intro q hq
    have hrest : (1 : ℚ) ≤ ∏ p ∈ A.erase q, (((p : ℚ) + 1) / p) :=
      rat_one_le_prod (A.erase q) _ fun p hp => hge1_A p (Finset.mem_of_mem_erase hp)
    have hq0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / q := le_trans zero_le_one (hge1_A q hq)
    have hmul := mul_le_mul_of_nonneg_left hrest hq0
    rw [mul_one, Finset.mul_prod_erase A (fun p : ℕ => ((p : ℚ) + 1) / p) hq] at hmul
    linarith
  have h5 : 5 ∉ A := fun h => by have := hmem_bound 5 h; norm_num at this
  have h7 : 7 ∉ A := fun h => by have := hmem_bound 7 h; norm_num at this
  obtain ⟨hclosed, huniq, hsq, hnot9, h3uniq⟩ := block_closed hA hbal
  have h11_only3 : 11 ∈ A → ∀ p ∈ A, p ≠ 11 → ¬ 3 ∣ p + 1 := fun h11 p hp hp11 h3p =>
    hp11 (h3uniq p hp 11 h11 h3p (by decide))
  by_cases h11 : 11 ∈ A
  · have h31 : 31 ∉ A := fun h => by
      have hsub : ({11, 31} : Finset ℕ) ⊆ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle2 := rat_prod_le_of_subset hsub hge1_A
      rw [Finset.prod_pair (by decide), Finset.prod_div_distrib] at hle2
      rw [Finset.prod_div_distrib] at hprod_lt
      norm_num at hle2
      linarith
    by_cases h43 : 43 ∈ A
    · have h127 : 127 ∉ A := fun h => by
        have hsub : ({11, 43, 127} : Finset ℕ) ⊆ A := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        have hle3 := rat_prod_le_of_subset hsub hge1_A
        rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide), Finset.prod_div_distrib] at hle3
        rw [Finset.prod_div_distrib] at hprod_lt
        norm_num at hle3
        linarith
      exact block_b1_caseA hA h23 h137 h5 h7 h31 h127 h11 h43 hclosed huniq hsq (h11_only3 h11) hprod_ge
    · exact block_b1_caseB hA h23 h137 h5 h7 h31 h43 h11 hclosed huniq hsq (h11_only3 h11) hge1_A hprod_ge
  · exact block_b1_caseC hA h23 h137 h5 h7 h11 hclosed huniq hsq hnot9 h3uniq hge1_A hprod_ge

end Erdos1052H2Proof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R2.H2 := by
  refine ⟨0, fun t P ht hP h23 h137 h547 _ _ _ bal p hp hp521 htp hq1 hq2 _ _ => False.elim ?_⟩
  let M := 2^t - 1
  let q₁ := mersenne p
  let q₂ := M / mersenne p
  change (2^M + 1) * 256 * (∏ q ∈ P, (q + 1)) = 2^(M + 1) * 243 * (∏ q ∈ P, q) at bal
  have hp_ne2 : p ≠ 2 := by intro h; subst h; omega
  have hp_odd : Odd p := hp.odd_of_ne_two hp_ne2
  have ht_odd : Odd t := htp ▸ hp_odd.pow
  have ht4 : 4 ≤ t := by have h512 : 512 ≤ t := ht; omega
  have hM8 : 8 ≤ M := by
    have h2t : 2^4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht4
    norm_num at h2t
    dsimp [M]; omega
  have hModd : Odd M := by
    have : 2 ∣ 2^t := dvd_pow_self 2 (by omega)
    rw [Nat.odd_iff]; dsimp [M]; omega
  have hq1_ge : 20 ≤ q₁ := by
    have hp5 : 5 ≤ p := by have : 521 < p := hp521; omega
    have h2p : 2^5 ≤ 2^p := Nat.pow_le_pow_right (by decide : 0 < 2) hp5
    norm_num at h2p
    dsimp [q₁, mersenne]; omega
  have hdp : p ∣ t := htp ▸ dvd_pow_self p (by decide)
  have hdq1 : q₁ ∣ M := Nat.pow_sub_one_dvd_pow_sub_one 2 hdp
  have hMq : q₁ * q₂ = M := Nat.mul_div_cancel' hdq1
  have hq1_lt_q2 : q₁ < q₂ := by
    have hq1_pos : 0 < q₁ := hq1.pos
    have hp2 : 2 ≤ p := hp.two_le
    have hlt : q₁ * q₁ < M := by
      have hp22 : p * 2 ≤ p * p := Nat.mul_le_mul_left p hp2
      have h2p2 := Nat.pow_le_pow_right (by decide : 0 < 2) hp22
      rw [pow_mul] at h2p2
      have h2p_pos : 4 ≤ 2^p := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hp2
        norm_num at this; exact this
      have hsub : (2^p - 1) * (2^p - 1) < 2^(p * p) - 1 := by
        have h1 : 1 ≤ 2^p := Nat.one_le_two_pow
        have h2 : 1 ≤ (2^p)^2 := by simpa only [← pow_mul] using Nat.one_le_two_pow (n := p * 2)
        zify [h1, h2, show 1 ≤ 2^(p * p) from Nat.one_le_two_pow]
        have h2p2z : ((2 : ℤ)^p)^2 ≤ (2 : ℤ)^(p * p) := by exact_mod_cast h2p2
        have h4z : (4 : ℤ) ≤ (2 : ℤ)^p := by exact_mod_cast h2p_pos
        nlinarith
      simpa [← pow_two, ← htp, M, q₁, mersenne] using hsub
    rw [← hMq] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hq12_ne : q₁ ≠ q₂ := hq1_lt_q2.ne
  have hq2_ge : 20 ≤ q₂ := le_trans hq1_ge hq1_lt_q2.le
  have h1_ne_q1 : (1 : ℕ) ≠ q₁ := hq1.ne_one.symm
  have h1_ne_q2 : (1 : ℕ) ≠ q₂ := hq2.ne_one.symm
  have h1_ne_M : (1 : ℕ) ≠ M := by intro h; rw [← h] at hM8; omega
  have hq1_lt_M : q₁ < M := by
    rw [← hMq]; exact lt_mul_of_one_lt_right hq1.pos hq2.one_lt
  have hq2_lt_M : q₂ < M := by
    rw [← hMq]; exact lt_mul_of_one_lt_left hq2.pos hq1.one_lt
  have hq1_ne2 : q₁ ≠ 2 := by intro h; rw [h] at hq1_ge; omega
  have hq2_ne2 : q₂ ≠ 2 := by intro h; rw [h] at hq2_ge; omega
  have hq1_odd : Odd q₁ := hq1.odd_of_ne_two hq1_ne2
  have hq2_odd : Odd q₂ := hq2.odd_of_ne_two hq2_ne2
  have hq1_not3 : q₁ ≠ 3 := by intro h; rw [h] at hq1_ge; omega
  have hq2_not3 : q₂ ≠ 3 := by intro h; rw [h] at hq2_ge; omega
  have hq1_mod3 : ¬ 3 ∣ q₁ := fun h => hq1_not3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq1).mp h).symm
  have hq2_mod3 : ¬ 3 ∣ q₂ := fun h => hq2_not3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq2).mp h).symm
  have hM_not3 : ¬ 3 ∣ M := by
    rw [← hMq]
    intro h
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h1 | h2
    · exact hq1_mod3 h1
    · exact hq2_mod3 h2
  have h9_not_M : ¬ 9 ∣ 2^M + 1 := by
    have hM_mod6 : M % 6 = 1 ∨ M % 6 = 5 := by
      have : M % 2 = 1 := Nat.odd_iff.mp hModd
      have : M % 3 ≠ 0 := fun h => hM_not3 (Nat.dvd_of_mod_eq_zero h)
      omega
    have h2mod9 : (2^M + 1) % 9 ≠ 0 := by
      have hpow6 : 2^6 % 9 = 1 := by decide
      rcases hM_mod6 with hm | hm
      · have hMeq : M = 6 * (M / 6) + 1 := by omega
        rw [hMeq, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod (2^6), hpow6, one_pow]
        norm_num
      · have hMeq : M = 6 * (M / 6) + 5 := by omega
        rw [hMeq, pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod (2^6), hpow6, one_pow]
        norm_num
    exact fun h => h2mod9 (Nat.mod_eq_zero_of_dvd h)
  have hM_div : M.divisors = {1, q₁, q₂, M} := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, _⟩
      rw [← hMq] at hd
      by_cases hdq1 : q₁ ∣ d
      · obtain ⟨k, rfl⟩ := hdq1
        have hk : k ∣ q₂ := Nat.dvd_of_mul_dvd_mul_left hq1.pos hd
        rcases (Nat.dvd_prime hq2).mp hk with rfl | rfl
        · exact Or.inr (Or.inl (by ring))
        · exact Or.inr (Or.inr (Or.inr hMq))
      · have hcop : Nat.Coprime d q₁ := (hq1.coprime_iff_not_dvd.mpr hdq1).symm
        have hdq2 : d ∣ q₂ := hcop.dvd_of_dvd_mul_left hd
        rcases (Nat.dvd_prime hq2).mp hdq2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨one_dvd M, by omega⟩
      · exact ⟨hdq1, by omega⟩
      · exact ⟨⟨q₁, by rw [← hMq, mul_comm]⟩, by omega⟩
      · exact ⟨dvd_rfl, by omega⟩
  let f : ℕ → ℕ := fun d => ((Polynomial.cyclotomic d ℤ).eval (-2)).natAbs
  have h2M_prod : f 1 * f q₁ * f q₂ * f M = 2^M + 1 := by
    have bp := Erdos1052H2Proof.block_product hModd
    rw [hM_div] at bp
    have hm1 : 1 ∉ ({q₁, q₂, M} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => by rcases h with h | h | h; exact h1_ne_q1 h; exact h1_ne_q2 h; exact h1_ne_M h
    have hm2 : q₁ ∉ ({q₂, M} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact fun h => by rcases h with h | h; exact hq12_ne h; exact hq1_lt_M.ne h
    rw [Finset.prod_insert hm1, Finset.prod_insert hm2, Finset.prod_pair hq2_lt_M.ne] at bp
    change f 1 * (f q₁ * (f q₂ * f M)) = 2^M + 1 at bp
    linear_combination bp
  have hf1 : f 1 = 3 := by dsimp [f]; norm_num [Polynomial.cyclotomic_one]
  have hfq1_eq : 3 * f q₁ = 2^q₁ + 1 := by
    have bp := Erdos1052H2Proof.block_product hq1_odd
    rw [hq1.divisors, Finset.prod_insert (by simp [hq1.ne_one.symm]), Finset.prod_singleton] at bp
    change f 1 * f q₁ = 2^q₁ + 1 at bp
    rwa [hf1] at bp
  have hfq2_eq : 3 * f q₂ = 2^q₂ + 1 := by
    have bp := Erdos1052H2Proof.block_product hq2_odd
    rw [hq2.divisors, Finset.prod_insert (by simp [hq2.ne_one.symm]), Finset.prod_singleton] at bp
    change f 1 * f q₂ = 2^q₂ + 1 at bp
    rwa [hf1] at bp
  have hfq1_not3 : ¬ 3 ∣ f q₁ := fun h => h9_not_M (by
    rw [← h2M_prod, hf1]
    obtain ⟨k, hk⟩ := h
    exact ⟨k * f q₂ * f M, by rw [hk]; ring⟩)
  have hfq2_not3 : ¬ 3 ∣ f q₂ := fun h => h9_not_M (by
    rw [← h2M_prod, hf1]
    obtain ⟨k, hk⟩ := h
    exact ⟨f q₁ * k * f M, by rw [hk]; ring⟩)
  have hcancel : (f 1 * f q₁ * f q₂ * f M) * (∏ q ∈ P, (q + 1)) =
      2^(M - 7) * 3^5 * (∏ q ∈ P, q) := by
    rw [h2M_prod]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 256)
    calc 256 * ((2^M + 1) * ∏ q ∈ P, (q + 1))
        = (2^M + 1) * 256 * ∏ q ∈ P, (q + 1) := by ring
      _ = 2^(M + 1) * 243 * ∏ q ∈ P, q := bal
      _ = 256 * (2^(M - 7) * 3^5 * ∏ q ∈ P, q) := by
          rw [show M + 1 = (M - 7) + 8 by omega, pow_add]; ring
  have hpr : ∀ q ∈ P, q.Prime ∧ 3 < q := fun q hq =>
    ⟨(hP q hq).1, by have := (hP q hq).1.two_le; have := (hP q hq).2.1; have := (hP q hq).2.2; omega⟩
  have hP_lt2 : ∏ q ∈ P, (((q : ℚ) + 1) / q) < 2 := by
    have hqprod : (0 : ℚ) < ∏ q ∈ P, (q : ℚ) :=
      Finset.prod_pos fun q hq => by exact_mod_cast (hP q hq).1.pos
    have hcast : ((2 : ℚ)^M + 1) * 256 * ∏ q ∈ P, ((q : ℚ) + 1) =
        2^(M + 1) * 243 * ∏ q ∈ P, (q : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) bal
      push_cast at h
      exact h
    rw [Finset.prod_div_distrib, div_lt_iff₀ hqprod]
    have h2 : (2 : ℚ)^(M + 1) = 2 * 2^M := by rw [pow_succ]; ring
    rw [h2] at hcast
    have h2Mp : (0 : ℚ) < (2 : ℚ)^M := by positivity
    nlinarith
  have hsub_lt2 : ∀ A : Finset ℕ, A ⊆ P → ∏ q ∈ A, (((q : ℚ) + 1) / q) < 2 := by
    intro A hAP
    have h1 : ∀ q ∈ P, (1 : ℚ) ≤ ((q : ℚ) + 1) / q := fun q hq => by
      have : (0 : ℚ) < q := by exact_mod_cast (hP q hq).1.pos
      rw [le_div_iff₀ this]; linarith
    have hle := Erdos1052H2Proof.rat_prod_le_of_subset hAP h1
    exact lt_of_le_of_lt hle hP_lt2
  have h1_assoc : (f 1 * (f q₁ * f q₂ * f M)) * ∏ q ∈ P, (q + 1) = (2^(M - 7) * 3^5) * ∏ q ∈ P, q := by
    convert hcancel using 1; ring
  obtain ⟨A₁, hA₁, R₁, hR₁, j₁, k₁, hjk₁, hbal₁, hbalR₁⟩ :=
    MersenneBudgetSource.SourcePartition.split_sources P hpr h1_assoc
  have hbalR₁' : (f q₁ * (f q₂ * f M)) * ∏ q ∈ R₁, (q + 1) = k₁ * ∏ q ∈ R₁, q := by
    convert hbalR₁ using 1; ring
  obtain ⟨A₂, hA₂, R₂, hR₂, j₂, k₂, hjk₂, hbal₂, hbalR₂⟩ :=
    MersenneBudgetSource.SourcePartition.split_sources R₁ (fun q hq => hpr q (hR₁ hq)) hbalR₁'
  obtain ⟨A₃, hA₃, A₄, hA₄, j₃, j₄, hjk₃, hbal₃, hbal₄⟩ :=
    MersenneBudgetSource.SourcePartition.split_sources R₂ (fun q hq => hpr q (hR₁ (hR₂ hq))) hbalR₂
  obtain ⟨a₁, b₁, aR₁, bR₁, hj₁, hk₁, hb₁_sum⟩ := Erdos1052H2Proof.split_powers hjk₁
  rw [hk₁] at hjk₂
  obtain ⟨a₂, b₂, aR₂, bR₂, hj₂, hk₂, hb₂_sum⟩ := Erdos1052H2Proof.split_powers hjk₂
  rw [hk₂] at hjk₃
  obtain ⟨a₃, b₃, a₄, b₄, hj₃, hj₄, hb₃_sum⟩ := Erdos1052H2Proof.split_powers hjk₃
  rw [hj₁] at hbal₁
  rw [hj₂] at hbal₂
  rw [hj₃] at hbal₃
  rw [hj₄] at hbal₄
  have hb₁_ge : 1 ≤ b₁ := by
    by_contra! hb0
    have hb0' : b₁ = 0 := by omega
    rw [hb0', pow_zero, mul_one, hf1] at hbal₁
    have h3d : 3 ∣ 2^a₁ * ∏ q ∈ A₁, q := hbal₁ ▸ dvd_mul_right 3 _
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3d with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow h)) (by decide)
    · obtain ⟨q, hq, h3q⟩ := (Prime.dvd_finsetProd_iff Nat.prime_three.prime _).mp h
      exact (hP q (hA₁ hq)).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hP q (hA₁ hq)).1).mp h3q).symm
  have hb₁_eq : b₁ = 1 := by
    by_contra hne
    have hb2 : 2 ≤ b₁ := by omega
    have hlt := hsub_lt2 A₁ hA₁
    have hqprod : (0 : ℚ) < ∏ q ∈ A₁, (q : ℚ) :=
      Finset.prod_pos fun q hq => by exact_mod_cast (hP q (hA₁ hq)).1.pos
    have hcast : (3 : ℚ) * ∏ q ∈ A₁, ((q : ℚ) + 1) = (2 : ℚ)^a₁ * 3^b₁ * ∏ q ∈ A₁, (q : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) hbal₁
      push_cast at h
      rwa [hf1] at h
    have hprod_eq : ∏ q ∈ A₁, (((q : ℚ) + 1) / q) = (2 : ℚ)^a₁ * 3^(b₁ - 1) := by
      rw [Finset.prod_div_distrib, div_eq_iff hqprod.ne']
      have hb_eq : (3 : ℚ)^b₁ = 3 * 3^(b₁ - 1) := by
        rw [← pow_succ', show b₁ - 1 + 1 = b₁ by omega]
      rw [hb_eq] at hcast
      apply mul_left_cancel₀ (by norm_num : (3 : ℚ) ≠ 0)
      calc (3 : ℚ) * ∏ q ∈ A₁, ((q : ℚ) + 1)
          = (2 : ℚ)^a₁ * (3 * 3^(b₁ - 1)) * ∏ q ∈ A₁, (q : ℚ) := hcast
        _ = 3 * ((2 : ℚ)^a₁ * 3^(b₁ - 1) * ∏ q ∈ A₁, (q : ℚ)) := by ring
    have h3le : (3 : ℚ) ≤ (2 : ℚ)^a₁ * 3^(b₁ - 1) := by
      have h1 : (1 : ℚ) ≤ 2^a₁ := by exact_mod_cast Nat.one_le_two_pow (n := a₁)
      have h3 : (3 : ℚ) ≤ 3^(b₁ - 1) := by
        have : 3^1 ≤ 3^(b₁ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact_mod_cast this
      exact le_trans (by linarith) (mul_le_mul h1 h3 (by norm_num) (by positivity))
    rw [hprod_eq] at hlt
    linarith only [hlt, h3le]
  have hb₂_ge : 1 ≤ b₂ := by
    by_contra! hb0
    have hb0' : b₂ = 0 := by omega
    rw [hb0', pow_zero, mul_one] at hbal₂
    exact Erdos1052H2Proof.squarefree_no_dyadic hq1_odd hq1.squarefree
      (fun q hq => hpr q (hR₁ (hA₂ hq))) hbal₂
  have hb₃_ge : 1 ≤ b₃ := by
    by_contra! hb0
    have hb0' : b₃ = 0 := by omega
    rw [hb0', pow_zero, mul_one] at hbal₃
    exact Erdos1052H2Proof.squarefree_no_dyadic hq2_odd hq2.squarefree
      (fun q hq => hpr q (hR₁ (hR₂ (hA₃ hq)))) hbal₃
  have hb₄_ge : 1 ≤ b₄ := by
    by_contra! hb0
    have hb0' : b₄ = 0 := by omega
    rw [hb0', pow_zero, mul_one] at hbal₄
    have hM_sqfree : Squarefree M := by
      rw [← hMq]
      exact (Nat.squarefree_mul ((Nat.coprime_primes hq1 hq2).mpr hq12_ne)).mpr
        ⟨hq1.squarefree, hq2.squarefree⟩
    exact Erdos1052H2Proof.squarefree_no_dyadic hModd hM_sqfree
      (fun q hq => hpr q (hR₁ (hR₂ (hA₄ hq)))) hbal₄
  have h_b2_or_b3 : b₂ = 1 ∨ b₃ = 1 := by omega
  rcases h_b2_or_b3 with rfl | rfl
  · rw [pow_one] at hbal₂
    exact Erdos1052H2Proof.block_b1_impossible hq1_ge hfq1_eq hfq1_not3
      (fun q hq => hP q (hR₁ (hA₂ hq)))
      (fun h => h23 (hR₁ (hA₂ h))) (fun h => h137 (hR₁ (hA₂ h))) (fun h => h547 (hR₁ (hA₂ h)))
      hbal₂ (hsub_lt2 A₂ (hA₂.trans hR₁))
  · rw [pow_one] at hbal₃
    exact Erdos1052H2Proof.block_b1_impossible hq2_ge hfq2_eq hfq2_not3
      (fun q hq => hP q (hR₁ (hR₂ (hA₃ hq))))
      (fun h => h23 (hR₁ (hR₂ (hA₃ h)))) (fun h => h137 (hR₁ (hR₂ (hA₃ h))))
      (fun h => h547 (hR₁ (hR₂ (hA₃ h)))) hbal₃ (hsub_lt2 A₃ (hA₃.trans (hR₂.trans hR₁)))
