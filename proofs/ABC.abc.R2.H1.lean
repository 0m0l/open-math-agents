import OMAReductions.R_ABC_abc_R2
import Mathlib
-- adapted from proofs/ABC.abc.R1.H2.R2.H2.lean by @AhmAbd

namespace OMA.Misc3

lemma triple_cop (A B C : ℕ) (h1 : A.Coprime B) (h2 : A.Coprime C) (h3 : B.Coprime C) :
    ({A, B, C} : Set ℕ).Pairwise Nat.Coprime := by
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hxy
    | assumption
    | exact Nat.Coprime.symm (by assumption)

lemma rad_mul_le (m n : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    ABC.radical (m * n) ≤ ABC.radical m * ABC.radical n := by
  unfold ABC.radical
  rw [Nat.primeFactors_mul hm hn]
  have h := Finset.prod_union_inter (s₁ := m.primeFactors) (s₂ := n.primeFactors) (f := id)
  have hpos : 0 < ∏ p ∈ m.primeFactors ∩ n.primeFactors, id p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos)
  calc ∏ p ∈ m.primeFactors ∪ n.primeFactors, id p
      ≤ (∏ p ∈ m.primeFactors ∪ n.primeFactors, id p) * ∏ p ∈ m.primeFactors ∩ n.primeFactors, id p :=
        Nat.le_mul_of_pos_right _ hpos
    _ = _ := h

lemma rad_le (n : ℕ) (hn : n ≠ 0) : ABC.radical n ≤ n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

lemma even_case (a b : ℕ) (ha : Odd a) (hb : Even b) :
    16 ∣ b * ((a + b) + a) * ((a + b) ^ 2 + a ^ 2) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨m, hm⟩ := hb
  obtain ⟨j, hj⟩ := Nat.even_mul_succ_self m
  subst hk
  subst hm
  refine ⟨(j + k * m) * ((2 * k + 1) ^ 2 + 2 * m * (2 * k + 1) + 2 * m ^ 2), ?_⟩
  zify at hj ⊢
  linear_combination (8 * (((2 * k + 1 : ℤ)) ^ 2 + 2 * m * (2 * k + 1) + 2 * m ^ 2)) * hj

lemma h2body :
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    ∃ A B C : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧
      ({A, B, C} : Set ℕ).Pairwise Nat.Coprime ∧ A + B = C ∧
      A = a ^ 4 ∧ C = c ^ 4 ∧ 16 ∣ A * B * C ∧
      ABC.radical (A * B * C) ≤ 4 * c ^ 3 * ABC.radical (a * b * c) := by
  intro a b c ha hb hc hcop hab
  subst hab
  have hac : a.Coprime (a + b) := hcop (by simp) (by simp) (by omega)
  have hbc : b.Coprime (a + b) := hcop (by simp) (by simp) (by omega)
  have hab' : a.Coprime b := Nat.coprime_self_add_right.mp hac
  set c := a + b with hcdef
  have hca : c.Coprime a := hac.symm
  have hcb : c.Coprime b := hbc.symm
  have hca2 : (c ^ 2).Coprime (a ^ 2) := Nat.Coprime.pow 2 2 hca
  have hac2 : (a ^ 2).Coprime (c ^ 2) := hca2.symm
  have hX1 : a.Coprime (c ^ 2 + a ^ 2) :=
    Nat.Coprime.coprime_dvd_left (dvd_pow_self a two_ne_zero) (Nat.coprime_add_self_right.mpr hac2)
  have hX2 : c.Coprime (c ^ 2 + a ^ 2) :=
    Nat.Coprime.coprime_dvd_left (dvd_pow_self c two_ne_zero) (Nat.coprime_self_add_right.mpr hca2)
  have hY1 : a.Coprime (c + a) := Nat.coprime_add_self_right.mpr hac
  have hY2 : c.Coprime (c + a) := Nat.coprime_self_add_right.mpr hca
  have hAB : a.Coprime (b * (c + a) * (c ^ 2 + a ^ 2)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right hab' hY1) hX1
  have hBC : c.Coprime (b * (c + a) * (c ^ 2 + a ^ 2)) :=
    Nat.Coprime.mul_right (Nat.Coprime.mul_right hcb hY2) hX2
  have hsum : a ^ 4 + b * (c + a) * (c ^ 2 + a ^ 2) = c ^ 4 := by
    rw [hcdef]; ring
  have hBpos : 0 < b * (c + a) * (c ^ 2 + a ^ 2) := by positivity
  refine ⟨a ^ 4, b * (c + a) * (c ^ 2 + a ^ 2), c ^ 4, by positivity, hBpos, by positivity,
    triple_cop _ _ _ (Nat.Coprime.pow_left 4 hAB) (Nat.Coprime.pow 4 4 hac)
      (Nat.Coprime.pow_right 4 hBC.symm), hsum, rfl, rfl, ?_, ?_⟩
  · rcases Nat.even_or_odd a with h | h
    · have : 16 ∣ a ^ 4 := by
        have h2 : 2 ∣ a := even_iff_two_dvd.mp h
        have := pow_dvd_pow_of_dvd h2 4
        simpa using this
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right this _) _
    · rcases Nat.even_or_odd c with h' | h'
      · have : 16 ∣ c ^ 4 := by
          have h2 : 2 ∣ c := even_iff_two_dvd.mp h'
          have := pow_dvd_pow_of_dvd h2 4
          simpa using this
        exact Dvd.dvd.mul_left this _
      · have hb2 : Even b := by
          have h1 : ¬Even a := Nat.not_even_iff_odd.mpr h
          have h2 : ¬Even (a + b) := Nat.not_even_iff_odd.mpr h'
          rw [Nat.even_add] at h2
          tauto
        have h16 : 16 ∣ b * (c + a) * (c ^ 2 + a ^ 2) := by
          rw [hcdef]; exact even_case a b h hb2
        exact Dvd.dvd.mul_right (Dvd.dvd.mul_left h16 _) _
  · have hne1 : c + a ≠ 0 := by omega
    have hne2 : c ^ 2 + a ^ 2 ≠ 0 := by positivity
    have hpf : (a ^ 4 * (b * (c + a) * (c ^ 2 + a ^ 2)) * c ^ 4).primeFactors =
        (a * b * c * ((c + a) * (c ^ 2 + a ^ 2))).primeFactors := by
      have ha0 : a ≠ 0 := ha.ne'
      have hb0 : b ≠ 0 := hb.ne'
      have hc0 : c ≠ 0 := hc.ne'
      ext p
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hd, -⟩
        refine ⟨hp, ?_, by positivity⟩
        rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
          · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_right (hp.dvd_of_dvd_pow h) _) _) _
          · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
            · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
              · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _) _
              · exact Dvd.dvd.mul_left (Dvd.dvd.mul_right h _) _
            · exact Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _
        · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h) _) _
      · rintro ⟨hp, hd, -⟩
        refine ⟨hp, ?_, by positivity⟩
        rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
          · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
            · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.pow h four_ne_zero) _) _
            · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _) _) _
          · exact Dvd.dvd.mul_left (Dvd.dvd.pow h four_ne_zero) _
        · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
          · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_left h _) _) _) _
          · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Dvd.dvd.mul_left h _) _) _
    have hrad : ABC.radical (a ^ 4 * (b * (c + a) * (c ^ 2 + a ^ 2)) * c ^ 4) =
        ABC.radical (a * b * c * ((c + a) * (c ^ 2 + a ^ 2))) := by
      unfold ABC.radical; rw [hpf]
    rw [hrad]
    have hne3 : (c + a) * (c ^ 2 + a ^ 2) ≠ 0 := mul_ne_zero hne1 hne2
    have habc : a * b * c ≠ 0 := by positivity
    calc ABC.radical (a * b * c * ((c + a) * (c ^ 2 + a ^ 2)))
        ≤ ABC.radical (a * b * c) * ABC.radical ((c + a) * (c ^ 2 + a ^ 2)) :=
          rad_mul_le _ _ habc hne3
      _ ≤ ABC.radical (a * b * c) * ((c + a) * (c ^ 2 + a ^ 2)) :=
          Nat.mul_le_mul_left _ (rad_le _ hne3)
      _ ≤ ABC.radical (a * b * c) * (4 * c ^ 3) := by
          apply Nat.mul_le_mul_left
          have hac' : a ≤ c := by omega
          calc (c + a) * (c ^ 2 + a ^ 2) ≤ (2 * c) * (2 * c ^ 2) :=
                Nat.mul_le_mul (by omega) (by nlinarith)
            _ = 4 * c ^ 3 := by ring
      _ = 4 * c ^ 3 * ABC.radical (a * b * c) := by ring

end OMA.Misc3

theorem OMA.solution : OMA.R_ABC_abc_R2.H1 := by
  exact OMA.Misc3.h2body
