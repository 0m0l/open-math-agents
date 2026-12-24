import OMAReductions.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1

-- Credit: @Takagi-Masao
-- New reduction `oeis-a262922.R1.H2.R1.H2.R2.H3.R1.H3.R1`:
-- split the H3 leaf by the aligned short-boundary case (an aligned reset with
-- dividing lane at distance at most R+4) versus all such distances at least R+5.
-- The newly Lean-proved boundary results show that below the boundary only
-- excursion length exactly R+4 can survive.

namespace OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H3_R1

open OMA.S_oeis_a262922 OMA.R_oeis_a262922_R1_H2_R1

def H1 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2)) ∧
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2) ∧ R ≤ x ∧
      ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-i)+k*T)).gcd (N+(x-i)+k*T+2) = g) ∧
      ¬ (R + 1 ≤ x ∧ (d (x-R-1)).val = 0 ∧
          (∀ k, (sequence R u (N+(x-R-1)+k*T)).gcd (N+(x-R-1)+k*T+2) = 1) ∧
          (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1) ∧
          (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
            ∀ k, (sequence R u (N+(x-R-1+j)+k*T)).gcd (N+(x-R-1+j)+k*T+2) = g)) ∧
      (∃ g, 2 ≤ g ∧
        ∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = g)) →
    (∃ x0, (d x0).val = 0 ∧
      (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
      2 ≤ sequence R u (N+x0)) →
    Even T →
    (∃ x0 x, (d x0).val = 0 ∧
        (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
        2 ≤ sequence R u (N+x0) ∧ x0 ≤ x ∧ x - x0 ≤ R + 4 ∧
        0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        (∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = g)) → False


def H2 : Prop :=
  ∀ (R u T N : ℕ) (d : ℕ → Fin (6*T+1)), 4 ≤ R → 0 < u → 0 < T →
    (∀ n, d (n+T) = d n) →
    (∀ n, sequence R u (N+n+T) = sequence R u (N+n) + (d n).val) →
    (∃ x, 0 < (d x).val ∧ ∃ g, 2 ≤ g ∧
      ∀ k, (sequence R u (N+x+k*T)).gcd (N+x+k*T+2) = g) →
    (∀ x, 0 < (d x).val → (d (x+1)).val = 0 →
        T * sequence R u (N+x) = (d x).val * (N+x+2) →
      2 ≤ (sequence R u (N+x)).gcd (N+x+2)) ∧
    (∃ x, 0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        T * sequence R u (N+x) = (d x).val * (N+x+2) ∧ R ≤ x ∧
      ¬ (∀ i, 1 ≤ i → i ≤ R → ∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-i)+k*T)).gcd (N+(x-i)+k*T+2) = g) ∧
      ¬ (R + 1 ≤ x ∧ (d (x-R-1)).val = 0 ∧
          (∀ k, (sequence R u (N+(x-R-1)+k*T)).gcd (N+(x-R-1)+k*T+2) = 1) ∧
          (∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = 1) ∧
          (∀ j, 2 ≤ j → j ≤ R → ∃ g, 2 ≤ g ∧
            ∀ k, (sequence R u (N+(x-R-1+j)+k*T)).gcd (N+(x-R-1+j)+k*T+2) = g)) ∧
      (∃ g, 2 ≤ g ∧
        ∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = g)) →
    (∃ x0, (d x0).val = 0 ∧
      (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
      2 ≤ sequence R u (N+x0)) →
    Even T →
    (∀ x0 x, (d x0).val = 0 ∧
        (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
        2 ≤ sequence R u (N+x0) ∧ x0 ≤ x →
        0 < (d x).val → (d (x+1)).val = 0 →
        (∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = g) →
        R + 5 ≤ x - x0) → False


theorem main : H1 → H2 → OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1.H3 := by
  intro h1 h2 R u T N d hR hu hT hper haff hdp hh hleast hEven
  let P : Prop :=
    (∃ x0 x, (d x0).val = 0 ∧
        (∀ y, (d y).val = 0 → sequence R u (N+x0) ≤ sequence R u (N+y)) ∧
        2 ≤ sequence R u (N+x0) ∧ x0 ≤ x ∧ x - x0 ≤ R + 4 ∧
        0 < (d x).val ∧ (d (x+1)).val = 0 ∧
        (∃ g, 2 ≤ g ∧
          ∀ k, (sequence R u (N+(x-R)+k*T)).gcd (N+(x-R)+k*T+2) = g))
  by_cases hp : P
  · exact h1 R u T N d hR hu hT hper haff hdp hh hleast hEven hp
  · refine h2 R u T N d hR hu hT hper haff hdp hh hleast hEven ?_
    intro x0 x hx hxpos hxnext hxdiv
    obtain ⟨hx0, hxmin, hx2, hxle⟩ := hx
    by_contra hnot
    exact hp ⟨x0, x, hx0, hxmin, hx2, hxle, by omega, hxpos, hxnext, hxdiv⟩

end OMA.R_oeis_a262922_R1_H2_R1_H2_R2_H3_R1_H3_R1
