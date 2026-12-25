import OMAReductions.R_oeis_a275169_R1_H2_R1_H2_R1
import Mathlib

private lemma not_dvd_good {p q : ℕ} (hp : p.Prime) (hm : p % 8 = 5 ∨ p % 8 = 7)
    (hq : q.Prime) (hqm : q % 8 ≠ 5 ∧ q % 8 ≠ 7) : ¬ p ∣ q := by
  intro hd
  have heq : q = p := (hq.dvd_iff_eq hp.ne_one).mp hd
  subst heq
  omega

private lemma nd_mul {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a * b := fun hd => (hp.dvd_mul.mp hd).elim ha hb

private lemma even_of_nd {m p : ℕ} (hnd : ¬ p ∣ m) : Even (m.factorization p) := by
  rw [Nat.factorization_eq_zero_of_not_dvd hnd]
  exact Even.zero

theorem OMA.solution : OMA.R_oeis_a275169_R1_H2_R1_H2_R1.H1 := by
  intro n hgt hle
  interval_cases n
  · refine ⟨70, by norm_num, fun p hp hm => ?_⟩
    rw [show 375566 - 70 ^ 3 = 2 * (19 * 857) by norm_num]
    exact even_of_nd (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
      (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
        (not_dvd_good hp hm (by norm_num) (by omega))))
  · refine ⟨57, by norm_num, fun p hp hm => ?_⟩
    rw [show 375567 - 57 ^ 3 = 2 * (3 * 31729) by norm_num]
    exact even_of_nd (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
      (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
        (not_dvd_good hp hm (by norm_num) (by omega))))
  · refine ⟨71, by norm_num, fun p hp hm => ?_⟩
    rw [show 375568 - 71 ^ 3 = 17657 by norm_num]
    exact even_of_nd (not_dvd_good hp hm (by norm_num) (by omega))
  · refine ⟨72, by norm_num, fun p hp hm => ?_⟩
    rw [show 375569 - 72 ^ 3 = 11 * 211 by norm_num]
    exact even_of_nd (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
      (not_dvd_good hp hm (by norm_num) (by omega)))
  · refine ⟨72, by norm_num, fun p hp hm => ?_⟩
    rw [show 375570 - 72 ^ 3 = 2 * (3 * (3 * (3 * 43))) by norm_num]
    have h3 : ¬ p ∣ 3 := not_dvd_good hp hm (by norm_num) (by omega)
    exact even_of_nd (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
      (nd_mul hp h3 (nd_mul hp h3 (nd_mul hp h3 (not_dvd_good hp hm (by norm_num) (by omega))))))
  · refine ⟨69, by norm_num, fun p hp hm => ?_⟩
    rw [show 375571 - 69 ^ 3 = 2 * 23531 by norm_num]
    exact even_of_nd (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
      (not_dvd_good hp hm (by norm_num) (by omega)))
  · refine ⟨66, by norm_num, fun p hp hm => ?_⟩
    rw [show 375572 - 66 ^ 3 = 2 * (2 * (97 * 227)) by norm_num]
    have h2 : ¬ p ∣ 2 := not_dvd_good hp hm (by norm_num) (by omega)
    exact even_of_nd (nd_mul hp h2 (nd_mul hp h2
      (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
        (not_dvd_good hp hm (by norm_num) (by omega)))))
  · refine ⟨63, by norm_num, fun p hp hm => ?_⟩
    rw [show 375573 - 63 ^ 3 = 2 * (3 * 20921) by norm_num]
    exact even_of_nd (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
      (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
        (not_dvd_good hp hm (by norm_num) (by omega))))
  · refine ⟨72, by norm_num, fun p hp hm => ?_⟩
    rw [show 375574 - 72 ^ 3 = 2 * 1163 by norm_num]
    exact even_of_nd (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
      (not_dvd_good hp hm (by norm_num) (by omega)))
  · refine ⟨61, by norm_num, fun p hp hm => ?_⟩
    rw [show 375575 - 61 ^ 3 = 2 * 74297 by norm_num]
    exact even_of_nd (nd_mul hp (not_dvd_good hp hm (by norm_num) (by omega))
      (not_dvd_good hp hm (by norm_num) (by omega)))
