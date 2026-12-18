import OMAStatements.S_oeis_a256481

/- Chai Wah Wu's conjecture, OEIS A256481. Statement #6757, first disproof
#7125, earlier shortenings #32150 and #130618. Use the covering primes of
the earlier disproof with 2161 omitted. Include 2 and 5 for the final digit.
Reducing the earlier counterexample modulo the product of the remaining odd
primes other than 5 gives the 76-digit seed below. All ten digit recurrences
then have a common period modulo the product M after the first digit. -/

namespace A256481
open OMA.S_oeis_a256481

private def seed : ℕ :=
  7687295038423924121285163372897384089659985512954522641803672867911131760132

private def M : ℕ :=
  367428110305963415785965599500047298116465090269934122836923051775907014745070

private lemma append_succ (d i : ℕ) :
    app seed d (i+1) = 10 * app seed d i + d := by
  simp only [app, R, pow_succ]
  ring

set_option maxRecDepth 4096 in
private lemma cycle (d : ℕ) (hd : d ≤ 9) (i : ℕ) :
    app seed d (i+361) ≡ app seed d (i+1) [MOD M] := by
  induction i with
  | zero =>
    exact (show ∀ d < 10, app seed d 361 ≡ app seed d 1 [MOD M] by decide +kernel) d (by omega)
  | succ i ih =>
    rw [append_succ d (i+361), append_succ d (i+1)]
    exact (ih.mul_left 10).add_right d

set_option maxRecDepth 4096 in
private lemma factors (d i : ℕ) (hd : d ≤ 9) :
    1 < (app seed d (i+1)).gcd M ∧ (app seed d (i+1)).gcd M < seed := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i < 360
    · exact (show ∀ j < 360, ∀ d < 10, 1 < (app seed d (j+1)).gcd M ∧
        (app seed d (j+1)).gcd M < seed by decide +kernel) i hi d (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 360 := ⟨i-360, by omega⟩
      rw [(cycle d hd j).gcd_eq]
      exact ih j (by omega)

theorem disproof : ¬ (type_of% @OMA.S_oeis_a256481.main) := by
  intro h
  apply (show ¬ 3 ∣ seed by decide)
  apply h
  intro d hd i hi hp
  obtain ⟨j, rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  obtain ⟨lo, upper⟩ := factors d j hd
  have bound : seed ≤ app seed d (j+1) := by
    unfold app
    nlinarith [Nat.one_le_pow (j+1) 10 (by decide)]
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ M) with e | e <;> omega
end A256481

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a256481.main) := A256481.disproof
