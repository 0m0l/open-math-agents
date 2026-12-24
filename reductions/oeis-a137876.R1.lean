import OMAStatements.S_oeis_a137876

namespace OMA.R_oeis_a137876_R1

def H1 : Prop :=
  ∀ m : ℕ, 7 ≤ m → m % 3 = 0 →
    ∃ n p q : ℕ, 1 ≤ n ∧ p.Prime ∧ q.Prime ∧ p < 18 * n ∧ 18 * n < q ∧
      q - p = 2 * m ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

def H2 : Prop :=
  ∀ m : ℕ, 7 ≤ m → m % 3 ≠ 0 →
    ∃ n p q : ℕ, 1 ≤ n ∧ p.Prime ∧ q.Prime ∧ p < 18 * n ∧ 18 * n < q ∧
      q - p = 2 * m ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

section Helpers

private theorem nextP_eq {m q : ℕ} (hq : q.Prime) (hmq : m < q)
    (hmin : ∀ r : ℕ, m < r → r < q → ¬ r.Prime) :
    OMA.S_oeis_a137876.nextP m = q := by
  unfold OMA.S_oeis_a137876.nextP
  apply le_antisymm
  · exact Nat.sInf_le ⟨hq, hmq⟩
  · apply le_csInf (⟨q, hq, hmq⟩ : {r : ℕ | r.Prime ∧ m < r}.Nonempty)
    intro r ⟨hr, hmr⟩
    by_contra hlt
    exact hmin r hmr (Nat.lt_of_not_ge hlt) hr

private theorem prevP_eq {m p : ℕ} (hp : p.Prime) (hpm : p < m)
    (hmax : ∀ r : ℕ, p < r → r < m → ¬ r.Prime) :
    OMA.S_oeis_a137876.prevP m = p := by
  unfold OMA.S_oeis_a137876.prevP
  have hbdd : BddAbove {r : ℕ | r.Prime ∧ r < m} := ⟨m, fun r hr => hr.2.le⟩
  apply le_antisymm
  · apply csSup_le (⟨p, hp, hpm⟩ : {r : ℕ | r.Prime ∧ r < m}.Nonempty)
    intro r ⟨hr, hrm⟩
    by_contra hlt
    exact hmax r (Nat.lt_of_not_ge hlt) hrm hr
  · exact le_csSup hbdd ⟨hp, hpm⟩

private theorem a_eq_of_prime_gap {n p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpn : p < 18 * n) (hnq : 18 * n < q) (hgap : q - p = 2 * m)
    (hno : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) :
    OMA.S_oeis_a137876.a n = m := by
  unfold OMA.S_oeis_a137876.a
  rw [nextP_eq hq hnq (fun r hr1 hr2 => hno r (lt_trans hpn hr1) hr2),
      prevP_eq hp hpn (fun r hr1 hr2 => hno r hr1 (lt_trans hr2 hnq)),
      hgap]
  omega

private theorem case_m_1 : ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a137876.a n = 1 :=
  ⟨1, by omega, a_eq_of_prime_gap (p := 17) (q := 19) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (fun r h1 h2 => by interval_cases r; norm_num)⟩

private theorem case_m_3 : ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a137876.a n = 3 :=
  ⟨2, by omega, a_eq_of_prime_gap (p := 31) (q := 37) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (fun r h1 h2 => by interval_cases r <;> norm_num)⟩

private theorem case_m_4 : ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a137876.a n = 4 :=
  ⟨5, by omega, a_eq_of_prime_gap (p := 89) (q := 97) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (fun r h1 h2 => by interval_cases r <;> norm_num)⟩

private theorem case_m_5 : ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a137876.a n = 5 :=
  ⟨8, by omega, a_eq_of_prime_gap (p := 139) (q := 149) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (fun r h1 h2 => by interval_cases r <;> norm_num)⟩

private theorem case_m_6 : ∃ n : ℕ, 1 ≤ n ∧ OMA.S_oeis_a137876.a n = 6 :=
  ⟨12, by omega, a_eq_of_prime_gap (p := 211) (q := 223) (by norm_num) (by norm_num)
    (by omega) (by omega) (by omega) (fun r h1 h2 => by interval_cases r <;> norm_num)⟩

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a137876.main := by
  intro h1 h2 m hm hne2
  by_cases hm1 : m = 1
  · subst hm1; exact case_m_1
  by_cases hm3 : m = 3
  · subst hm3; exact case_m_3
  by_cases hm4 : m = 4
  · subst hm4; exact case_m_4
  by_cases hm5 : m = 5
  · subst hm5; exact case_m_5
  by_cases hm6 : m = 6
  · subst hm6; exact case_m_6
  have hm7 : 7 ≤ m := by omega
  by_cases hmod : m % 3 = 0
  · rcases h1 m hm7 hmod with ⟨n, p, q, hn, hp, hq, hpn, hnq, hgap, hno⟩
    exact ⟨n, hn, a_eq_of_prime_gap hp hq hpn hnq hgap hno⟩
  · rcases h2 m hm7 hmod with ⟨n, p, q, hn, hp, hq, hpn, hnq, hgap, hno⟩
    exact ⟨n, hn, a_eq_of_prime_gap hp hq hpn hnq hgap hno⟩

end OMA.R_oeis_a137876_R1
