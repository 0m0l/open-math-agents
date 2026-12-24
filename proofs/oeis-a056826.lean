import OMAStatements.S_oeis_a056826
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Credit: @osvo
/-!
# A counterexample to Ordowski's primality conjecture

At p = b(9), the quotient has the proper divisor q = 4 * 17726798566 * p + 1.
The modular computation below takes place modulo (p+1)*q, so divisibility
holds after division by p+1 without any cancellation assumption on q.

The same conjecture is also registered with a(1) = 1 as A394410.
This file adapts our PR #337333 to the original zero-based recurrence.
-- Source: https://github.com/osvo/open-math-agents/blob/e67905bf2e18e5a5f34345e0ca2d4220c554ec10/proofs/oeis-a394410.lean

The Lucas-Pratt data for p and the certificate argument are due to @wtho704
in LeftToSolve team note 88491 and reduction PR #20146.
-/

namespace OMA.S_oeis_a056826

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3d8c7f42b967605b6dc2b313747d49086976889/reductions/oeis-a394410.R1.lean#L126-L142 (via LTS Wiki)
private lemma ord_certify {p : ℕ} (g : ZMod p) (factors : List ℕ)
    (hprod : p - 1 = factors.prod)
    (hfull : g ^ (p - 1) = 1)
    (hfactors : ∀ r ∈ factors, Nat.Prime r ∧ g ^ ((p - 1) / r) ≠ 1) :
    Nat.Prime p := by
  apply lucas_primality p g hfull
  intro q hq hdvd
  rw [hprod] at hdvd
  have contains (xs : List ℕ) (hs : ∀ r ∈ xs, Nat.Prime r)
      (hd : q ∣ xs.prod) : q ∈ xs := by
    induction xs with
    | nil => exact (hq.not_dvd_one hd).elim
    | cons r rs ih =>
      rcases hq.dvd_mul.mp hd with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hs r (by simp))).mp h))
      · exact List.mem_cons.mpr (Or.inr (ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)) h))
  exact (hfactors q (contains factors (fun r hr => (hfactors r hr).1) hdvd)).2


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3d8c7f42b967605b6dc2b313747d49086976889/reductions/oeis-a394410.R1.lean#L205-L368 (via LTS Wiki)
private lemma ord_prime_22921 : Nat.Prime 22921 := by
  apply ord_certify (7 : ZMod 22921) [2, 2, 2, 3, 5, 191] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private lemma ord_prime_1558409 : Nat.Prime 1558409 := by
  apply ord_certify (3 : ZMod 1558409) [2, 2, 2, 83, 2347] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private lemma ord_prime_3116819 : Nat.Prime 3116819 := by
  apply ord_certify (2 : ZMod 3116819) [2, 1558409] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_1558409, by reduce_mod_char; decide⟩

private lemma ord_prime_12941 : Nat.Prime 12941 := by
  apply ord_certify (2 : ZMod 12941) [2, 2, 5, 647] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private lemma ord_prime_1941151 : Nat.Prime 1941151 := by
  apply ord_certify (3 : ZMod 1941151) [2, 3, 5, 5, 12941] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_12941, by reduce_mod_char; decide⟩

private lemma ord_prime_11646907 : Nat.Prime 11646907 := by
  apply ord_certify (2 : ZMod 11646907) [2, 3, 1941151] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_1941151, by reduce_mod_char; decide⟩

private lemma ord_prime_24467076893433443 : Nat.Prime 24467076893433443 := by
  apply ord_certify (2 : ZMod 24467076893433443) [2, 337, 3116819, 11646907] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_3116819, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_11646907, by reduce_mod_char; decide⟩

private lemma ord_prime_30391 : Nat.Prime 30391 := by
  apply ord_certify (3 : ZMod 30391) [2, 3, 5, 1013] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private lemma ord_prime_25929540419 : Nat.Prime 25929540419 := by
  apply ord_certify (2 : ZMod 25929540419) [2, 223, 1913, 30391] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_30391, by reduce_mod_char; decide⟩

private lemma ord_prime_518590808381 : Nat.Prime 518590808381 := by
  apply ord_certify (2 : ZMod 518590808381) [2, 2, 5, 25929540419] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_25929540419, by reduce_mod_char; decide⟩

private lemma ord_prime_19616587 : Nat.Prime 19616587 := by
  apply ord_certify (2 : ZMod 19616587) [2, 3, 11, 29, 37, 277] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩

private lemma ord_prime_186239092314521 : Nat.Prime 186239092314521 := by
  apply ord_certify (15 : ZMod 186239092314521) [2, 2, 2, 5, 7, 41, 827, 19616587] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_19616587, by reduce_mod_char; decide⟩

private lemma ord_prime_26003074547138051063 : Nat.Prime 26003074547138051063 := by
  apply ord_certify (5 : ZMod 26003074547138051063) [2, 7, 9973, 186239092314521] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_186239092314521, by reduce_mod_char; decide⟩

private lemma ord_prime_4669516433332080193964896543490122829 : Nat.Prime 4669516433332080193964896543490122829 := by
  apply ord_certify (2 : ZMod 4669516433332080193964896543490122829) [2, 2, 7, 83, 149, 518590808381, 26003074547138051063] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_518590808381, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_26003074547138051063, by reduce_mod_char; decide⟩

theorem ord_prime : Nat.Prime 10432944231518126190458416657023933731548823182242327927044209 := by
  apply ord_certify (7 : ZMod 10432944231518126190458416657023933731548823182242327927044209) [2, 2, 2, 2, 3, 83, 22921, 24467076893433443, 4669516433332080193964896543490122829] (by decide) (by reduce_mod_char)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨by norm_num, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_22921, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_24467076893433443, by reduce_mod_char; decide⟩
  · exact ⟨ord_prime_4669516433332080193964896543490122829, by reduce_mod_char; decide⟩

end OMA.S_oeis_a056826

namespace OMA.Ordowski

/-- A nontrivial divisor of the quotient, certified without evaluating the quotient. -/
lemma composite_of_residue (p q m : ℕ) (hp : 5 ≤ p) (hq : 1 < q)
    (hlt : q < p ^ 2) (hm : m = (p + 1) * q)
    (hres : (p : ZMod m) ^ p + 1 = 0) :
    ¬ Nat.Prime ((p ^ p + 1) / (p + 1)) := by
  have hd : (p + 1) * q ∣ p ^ p + 1 := by
    rw [← hm, ← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hres
  have hd' : p + 1 ∣ p ^ p + 1 := dvd_trans (dvd_mul_right _ _) hd
  have hdiv : q ∣ (p ^ p + 1) / (p + 1) := by
    obtain ⟨k, hk⟩ := hd
    exact ⟨k, by rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]⟩
  have small : (p + 1) * q < p ^ p + 1 := by
    calc
      (p + 1) * q < (p + 1) * p ^ 2 := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      _ ≤ p ^ 2 * p ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ = p ^ 4 := by ring
      _ ≤ p ^ p := Nat.pow_le_pow_right (by omega) (by omega)
      _ < p ^ p + 1 := Nat.lt_succ_self _
  intro hprime
  rcases (Nat.dvd_prime hprime).mp hdiv with h | h
  · exact (ne_of_gt hq) h
  · rw [h, Nat.mul_div_cancel' hd'] at small
    exact (lt_irrefl _) small

/-- The factor found by sieving q = 4jp + 1, with j = 17726798566. -/
lemma quotient_composite :
    ¬ Nat.Prime ((10432944231518126190458416657023933731548823182242327927044209 ^ 10432944231518126190458416657023933731548823182242327927044209 + 1) /
      (10432944231518126190458416657023933731548823182242327927044209 + 1)) := by
  refine composite_of_residue 10432944231518126190458416657023933731548823182242327927044209 739770803369733965424101213113449529200394830983843421446516146879217177
    7717987535661795962738452899175509365130353475207480275192735629026849176819306444904386287211704599239046044657615910738732270395170 (by decide) (by decide) (by decide) (by decide) ?_
  reduce_mod_char

end OMA.Ordowski

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a056826.main) := by
  intro h
  have heval : OMA.S_oeis_a056826.b 9 = 10432944231518126190458416657023933731548823182242327927044209 := by decide
  have hp : Nat.Prime (OMA.S_oeis_a056826.b 9) := by
    rw [heval]
    exact OMA.S_oeis_a056826.ord_prime
  have hq := h 9 hp
  rw [heval] at hq
  exact OMA.Ordowski.quotient_composite hq
