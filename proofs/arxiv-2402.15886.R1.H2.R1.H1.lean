import OMAReductions.R_arxiv_2402_15886_R1_H2_R1

/-!
Proof of `OMA.R_arxiv_2402_15886_R1_H2_R1.H1`:
Shifted Gaussian polynomial coefficientwise dominance.

For all 0 <= m, r <= L and e >= 0 with r * (L - r) + e <= m * (L - m),
  (X ^ e * gaussian L r).coeff d <= (gaussian L m).coeff d.

Proof structure:
1. Establish basic properties of `gaussian` from the q-Pascal recurrence:
   nonnegativity, vanishing outside [0, r * (L - r)], dual q-Pascal recurrence,
   symmetry `gaussian L (L - r) = gaussian L r`, and palindromicity.
2. Prove the dominance inequality by induction on L:
   - By symmetry, reduce to 2 * m <= L and 2 * r <= L (hence r <= m).
   - Chain through intermediate values to reduce to the adjacent case r = m - 1,
     where 0 <= e <= L - 2 * m + 1.
   - For m = 1, `(gaussian L 1).coeff d = 1` for all d < L.
   - For m >= 2: e = 0 follows from the standard and dual q-Pascal recurrences + IH;
     1 <= e <= L - 2 * m follows from the standard q-Pascal recurrence on both sides + IH;
     e = L - 2 * m + 1 follows from e = 0 by palindromicity.
-/

namespace OMA.P_arxiv_2402_15886_R1_H2_R1_H1

open OMA.S_arxiv_2402_15886 Polynomial

private lemma gaussian_zero_of_gt : ∀ n r : ℕ, n < r → gaussian n r = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | n + 1, r + 1, h => by
    rw [gaussian, gaussian_zero_of_gt n (r + 1) (by omega),
      gaussian_zero_of_gt n r (by omega), mul_zero, add_zero]

private lemma gaussian_self : ∀ n : ℕ, gaussian n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [gaussian, gaussian_zero_of_gt n (n + 1) (by omega), Nat.sub_self, pow_zero,
      one_mul, zero_add, gaussian_self n]

private lemma gaussian_coeff_nonneg : ∀ n r d : ℕ, 0 ≤ (gaussian n r).coeff d
  | 0, 0, d => by simp only [gaussian, coeff_one]; split <;> norm_num
  | 0, _ + 1, _ => by simp [gaussian]
  | _ + 1, 0, d => by simp only [gaussian, coeff_one]; split <;> norm_num
  | n + 1, r + 1, d => by
    rw [gaussian, coeff_add, coeff_X_pow_mul']
    refine add_nonneg (gaussian_coeff_nonneg n (r + 1) d) ?_
    split
    · exact gaussian_coeff_nonneg n r _
    · exact le_rfl

private lemma gaussian_coeff_zero_of_gt :
    ∀ n r d : ℕ, r * (n - r) < d → (gaussian n r).coeff d = 0
  | 0, 0, d, hd => by
    simp only [gaussian, coeff_one]
    have : d ≠ 0 := by omega
    simp [this]
  | 0, _ + 1, _, _ => by simp [gaussian]
  | _ + 1, 0, d, hd => by
    simp only [gaussian, coeff_one]
    have : d ≠ 0 := by omega
    simp [this]
  | n + 1, r + 1, d, hd => by
    rw [gaussian, coeff_add, coeff_X_pow_mul']
    by_cases hnr : n < r + 1
    · have h1 : gaussian n (r + 1) = 0 := gaussian_zero_of_gt n (r + 1) hnr
      by_cases hnr' : n < r
      · rw [h1, gaussian_zero_of_gt n r hnr']
        simp
      · have heq : n = r := by omega
        subst heq
        simp only [h1, coeff_zero, zero_add, Nat.sub_self, zero_le, ite_true, Nat.sub_zero]
        rw [gaussian_self, coeff_one]
        have : d ≠ 0 := by omega
        simp [this]
    · have hle : r + 1 ≤ n := by omega
      have hdeg1 : (r + 1) * (n - (r + 1)) < d := by
        have : (r + 1) * (n - (r + 1)) ≤ (r + 1) * (n + 1 - (r + 1)) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      rw [gaussian_coeff_zero_of_gt n (r + 1) d hdeg1, zero_add]
      split_ifs with hsub
      · apply gaussian_coeff_zero_of_gt n r (d - (n - r))
        have hcalc : (r + 1) * (n + 1 - (r + 1)) = r * (n - r) + (n - r) := by
          have h1 : n + 1 - (r + 1) = n - r := by omega
          rw [h1, Nat.succ_mul]
        omega
      · rfl

private lemma gaussian_dual : ∀ n r : ℕ,
    gaussian (n + 1) (r + 1) = X ^ (r + 1) * gaussian n (r + 1) + gaussian n r
  | 0, 0 => by simp [gaussian]
  | 0, r + 1 => by simp [gaussian]
  | n + 1, 0 => by
    have ih := gaussian_dual n 0
    have hdef : gaussian (n + 1) 1 = gaussian n 1 + X ^ n * gaussian n 0 := rfl
    have h1 : gaussian (n + 2) 1 = gaussian (n + 1) 1 + X ^ (n + 1) * gaussian (n + 1) 0 := rfl
    have hg0 : ∀ k, gaussian k 0 = 1 := fun k => by cases k <;> rfl
    change gaussian (n + 2) 1 = X ^ 1 * gaussian (n + 1) 1 + gaussian (n + 1) 0
    rw [h1, hdef, hg0, hg0]
    rw [hdef, hg0] at ih
    calc
      gaussian n 1 + X ^ n * 1 + X ^ (n + 1) * 1
          = (X ^ 1 * gaussian n 1 + 1) + X ^ (n + 1) := by
            rw [← ih]; ring
      _ = X ^ 1 * (gaussian n 1 + X ^ n * 1) + 1 := by
            rw [pow_succ]; ring
  | n + 1, r + 1 => by
    by_cases hgt : n + 1 < r + 1
    · rw [gaussian_zero_of_gt (n + 2) (r + 2) (by omega),
        gaussian_zero_of_gt (n + 1) (r + 2) (by omega),
        gaussian_zero_of_gt (n + 1) (r + 1) (by omega), mul_zero, add_zero]
    · by_cases heq : n + 1 = r + 1
      · have hnr : n = r := by omega
        subst hnr
        rw [gaussian_self (n + 2), gaussian_zero_of_gt (n + 1) (n + 2) (by omega),
          gaussian_self (n + 1), mul_zero, zero_add]
      · have hlt : r < n := by omega
        have hdefL : gaussian (n + 2) (r + 2) =
            gaussian (n + 1) (r + 2) + X ^ (n - r) * gaussian (n + 1) (r + 1) := by
          have : n + 1 - (r + 1) = n - r := by omega
          rw [gaussian, this]
        have ih1 := gaussian_dual n (r + 1)
        have ih2 := gaussian_dual n r
        have hdefR1 : gaussian (n + 1) (r + 2) =
            gaussian n (r + 2) + X ^ (n - (r + 1)) * gaussian n (r + 1) := rfl
        have hdefR2 : gaussian (n + 1) (r + 1) =
            gaussian n (r + 1) + X ^ (n - r) * gaussian n r := rfl
        have hexp : (X : Polynomial ℤ) ^ (n - r) * X ^ (r + 1) =
            X ^ (r + 2) * X ^ (n - (r + 1)) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        change gaussian (n + 2) (r + 2) =
          X ^ (r + 2) * gaussian (n + 1) (r + 2) + gaussian (n + 1) (r + 1)
        conv_lhs => rw [hdefL, ih1, ih2]
        conv_rhs => rw [hdefR1, hdefR2]
        calc
          X ^ (r + 2) * gaussian n (r + 2) + gaussian n (r + 1) +
              X ^ (n - r) * (X ^ (r + 1) * gaussian n (r + 1) + gaussian n r)
              = X ^ (r + 2) * gaussian n (r + 2) +
                (X ^ (n - r) * X ^ (r + 1)) * gaussian n (r + 1) +
                (gaussian n (r + 1) + X ^ (n - r) * gaussian n r) := by ring
          _ = X ^ (r + 2) * gaussian n (r + 2) +
                (X ^ (r + 2) * X ^ (n - (r + 1))) * gaussian n (r + 1) +
                (gaussian n (r + 1) + X ^ (n - r) * gaussian n r) := by rw [hexp]
          _ = X ^ (r + 2) * (gaussian n (r + 2) + X ^ (n - (r + 1)) * gaussian n (r + 1)) +
                (gaussian n (r + 1) + X ^ (n - r) * gaussian n r) := by ring

private lemma gaussian_symm : ∀ n r : ℕ, r ≤ n → gaussian n (n - r) = gaussian n r
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by omega
  | n + 1, 0, _ => by simp [gaussian_self, gaussian]
  | n + 1, r + 1, h => by
    by_cases heq : r + 1 = n + 1
    · have hrn : r = n := by omega
      subst hrn
      rw [Nat.sub_self, gaussian_self]
      rfl
    · have hlt : r < n := by omega
      have hsub : n + 1 - (r + 1) = (n - r - 1) + 1 := by omega
      have hsub2 : n - r - 1 + 1 = n - r := by omega
      have hsub3 : n - r - 1 = n - (r + 1) := by omega
      rw [hsub, gaussian_dual, hsub2, hsub3,
        gaussian_symm n r (by omega), gaussian_symm n (r + 1) (by omega),
        gaussian, add_comm]

private lemma gaussian_palindromic :
    ∀ n r d : ℕ, r ≤ n → d ≤ r * (n - r) →
      (gaussian n r).coeff d = (gaussian n r).coeff (r * (n - r) - d)
  | 0, 0, d, _, hd => by
    have : d = 0 := by omega
    subst this; rfl
  | 0, _ + 1, _, h, _ => by omega
  | n + 1, 0, d, _, hd => by
    have : d = 0 := by omega
    subst this; simp
  | n + 1, r + 1, d, h, hd => by
    by_cases heq : r + 1 = n + 1
    · rw [heq, Nat.sub_self, mul_zero] at hd
      have : d = 0 := by omega
      subst this; simp [heq]
    · have hlt : r < n := by omega
      let D := (r + 1) * (n + 1 - (r + 1))
      let D1 := (r + 1) * (n - (r + 1))
      let D2 := r * (n - r)
      have hD1 : D = D1 + (r + 1) := by
        dsimp [D, D1]
        have : n + 1 - (r + 1) = (n - (r + 1)) + 1 := by omega
        rw [this, Nat.mul_add, Nat.mul_one]
      have hD2 : D = D2 + (n - r) := by
        dsimp [D, D2]
        have : n + 1 - (r + 1) = n - r := by omega
        rw [this, Nat.succ_mul]
      change (gaussian (n + 1) (r + 1)).coeff d = (gaussian (n + 1) (r + 1)).coeff (D - d)
      conv_lhs => rw [gaussian]
      conv_rhs => rw [gaussian_dual]
      rw [coeff_add, coeff_add, coeff_X_pow_mul', coeff_X_pow_mul']
      have hterm1 : (gaussian n (r + 1)).coeff d =
          if r + 1 ≤ D - d then (gaussian n (r + 1)).coeff (D - d - (r + 1)) else 0 := by
        by_cases hle : d ≤ D1
        · have hge : r + 1 ≤ D - d := by omega
          rw [if_pos hge]
          have heq1 : D - d - (r + 1) = D1 - d := by omega
          rw [heq1]
          exact gaussian_palindromic n (r + 1) d (by omega) hle
        · have hng : ¬ (r + 1 ≤ D - d) := by omega
          rw [if_neg hng]
          exact gaussian_coeff_zero_of_gt n (r + 1) d (by omega)
      have hterm2 : (if n - r ≤ d then (gaussian n r).coeff (d - (n - r)) else 0) =
          (gaussian n r).coeff (D - d) := by
        by_cases hge : n - r ≤ d
        · rw [if_pos hge]
          have hle2 : d - (n - r) ≤ D2 := by omega
          have heq2 : D2 - (d - (n - r)) = D - d := by omega
          rw [← heq2]
          exact gaussian_palindromic n r (d - (n - r)) (by omega) hle2
        · rw [if_neg hge]
          exact (gaussian_coeff_zero_of_gt n r (D - d) (by omega)).symm
      rw [hterm1, hterm2]

private lemma gaussian_one_coeff : ∀ n d : ℕ, d < n → (gaussian n 1).coeff d = 1
  | 0, _, hd => by omega
  | n + 1, d, hd => by
    rw [gaussian, coeff_add, coeff_X_pow_mul']
    have hg0 : gaussian n 0 = 1 := by cases n <;> rfl
    rw [hg0, Nat.sub_zero]
    by_cases hdn : d < n
    · rw [gaussian_one_coeff n d hdn, if_neg (by omega), add_zero]
    · have hdeq : d = n := by omega
      subst d
      cases n with
      | zero => simp [gaussian]
      | succ n' =>
        rw [gaussian_coeff_zero_of_gt (n' + 1) 1 (n' + 1) (by simp), if_pos (le_refl _),
          Nat.sub_self, coeff_one, if_pos rfl, zero_add]

private lemma gaussian_dom :
    ∀ L m r e d : ℕ, m ≤ L → r ≤ L →
      r * (L - r) + e ≤ m * (L - m) →
      (X ^ e * gaussian L r).coeff d ≤ (gaussian L m).coeff d := by
  intro L
  induction L with
  | zero =>
    intro m r e d hm hr hbound
    have hm0 : m = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hm0 hr0
    simp at hbound
    subst hbound
    simp
  | succ L ih =>
    have hadj : ∀ m e d : ℕ, 1 ≤ m → 2 * m ≤ L + 1 → e ≤ (L + 1) - 2 * m + 1 →
        (X ^ e * gaussian (L + 1) (m - 1)).coeff d ≤ (gaussian (L + 1) m).coeff d := by
      intro m
      have hadj0 : ∀ d : ℕ, 1 ≤ m → 2 * m ≤ L + 1 →
          (gaussian (L + 1) (m - 1)).coeff d ≤ (gaussian (L + 1) m).coeff d := by
        intro d hm1 h2m
        rcases m with _ | m'
        · omega
        · rcases m' with _ | m''
          · change (gaussian (L + 1) 0).coeff d ≤ (gaussian (L + 1) 1).coeff d
            have hg0 : gaussian (L + 1) 0 = 1 := rfl
            rw [hg0, coeff_one]
            split_ifs with hd0
            · subst hd0
              rw [gaussian_one_coeff (L + 1) 0 (by omega)]
            · exact gaussian_coeff_nonneg (L + 1) 1 d
          · change (gaussian (L + 1) (m'' + 1)).coeff d ≤ (gaussian (L + 1) (m'' + 2)).coeff d
            conv_lhs => rw [gaussian]
            conv_rhs => rw [gaussian_dual]
            rw [coeff_add, coeff_add]
            have hstep : (X ^ (L - m'') * gaussian L m'').coeff d ≤
                (X ^ (m'' + 2) * gaussian L (m'' + 2)).coeff d := by
              rw [coeff_X_pow_mul', coeff_X_pow_mul']
              split_ifs with h1 h2
              · have hsh : (X ^ (L - 2 * m'' - 2) * gaussian L m'').coeff (d - (m'' + 2)) =
                    (gaussian L m'').coeff (d - (L - m'')) := by
                  rw [coeff_X_pow_mul', if_pos (by omega)]
                  congr 1; omega
                rw [← hsh]
                apply ih (m'' + 2) m'' (L - 2 * m'' - 2) (d - (m'' + 2)) (by omega) (by omega)
                have hdiff : (m'' + 2) * (L - (m'' + 2)) =
                    m'' * (L - m'') + 2 * (L - 2 * m'' - 2) := by
                  zify [show m'' + 2 ≤ L by omega, show m'' ≤ L by omega,
                    show 2 * m'' ≤ L by omega, show 2 ≤ L - 2 * m'' by omega]
                  ring
                omega
              · omega
              · exact gaussian_coeff_nonneg L (m'' + 2) _
              · exact le_rfl
            linarith
      intro e d hm1 h2m he
      by_cases hm1_eq : m = 1
      · subst hm1_eq
        simp only [Nat.sub_self]
        have hg0 : gaussian (L + 1) 0 = 1 := rfl
        rw [hg0, mul_one, coeff_X_pow]
        split_ifs with hde
        · subst hde
          rw [gaussian_one_coeff (L + 1) d (by omega)]
        · exact gaussian_coeff_nonneg (L + 1) 1 d
      · by_cases he0 : e = 0
        · subst he0; simpa using hadj0 d hm1 h2m
        · by_cases he_top : e = (L + 1) - 2 * m + 1
          · rw [coeff_X_pow_mul']
            split_ifs with hde
            · by_cases hdeg : (m - 1) * (L + 1 - (m - 1)) < d - e
              · rw [gaussian_coeff_zero_of_gt (L + 1) (m - 1) (d - e) hdeg]
                exact gaussian_coeff_nonneg (L + 1) m d
              · have hDdiff : m * (L + 1 - m) = (m - 1) * (L + 1 - (m - 1)) + e := by
                  zify [show m ≤ L + 1 by omega, show 1 ≤ m by omega,
                    show m - 1 ≤ L + 1 by omega, show 2 * m ≤ L + 1 by omega] at he_top ⊢
                  nlinarith
                have hdle : d ≤ m * (L + 1 - m) := by omega
                have hpalL := gaussian_palindromic (L + 1) (m - 1) (d - e) (by omega) (by omega)
                have hpalR := gaussian_palindromic (L + 1) m d (by omega) hdle
                have heqidx : (m - 1) * (L + 1 - (m - 1)) - (d - e) = m * (L + 1 - m) - d := by omega
                rw [hpalL, heqidx, hpalR]
                exact hadj0 (m * (L + 1 - m) - d) hm1 h2m
            · exact gaussian_coeff_nonneg (L + 1) m d
          · have he_le : e ≤ L - 2 * m + 1 := by omega
            obtain ⟨m'', rfl⟩ : ∃ m'', m = m'' + 2 := ⟨m - 2, by omega⟩
            change (X ^ e * gaussian (L + 1) (m'' + 1)).coeff d ≤
              (gaussian (L + 1) (m'' + 2)).coeff d
            rw [gaussian, gaussian, mul_add, coeff_add, coeff_add]
            have hpart1 : (X ^ e * gaussian L (m'' + 1)).coeff d ≤
                (gaussian L (m'' + 2)).coeff d := by
              apply ih (m'' + 2) (m'' + 1) e d (by omega) (by omega)
              have hdiff : (m'' + 2) * (L - (m'' + 2)) =
                  (m'' + 1) * (L - (m'' + 1)) + (L - 2 * (m'' + 2) + 1) := by
                zify [show m'' + 2 ≤ L by omega, show m'' + 1 ≤ L by omega,
                  show 2 * (m'' + 2) ≤ L by omega]
                ring
              omega
            have hpart2 : (X ^ e * (X ^ (L - m'') * gaussian L m'')).coeff d ≤
                (X ^ (L - (m'' + 1)) * gaussian L (m'' + 1)).coeff d := by
              have hmul : (X : Polynomial ℤ) ^ e * (X ^ (L - m'') * gaussian L m'') =
                  X ^ (L - (m'' + 1)) * (X ^ (e + 1) * gaussian L m'') := by
                rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
                congr 2; omega
              rw [hmul, coeff_X_pow_mul' (p := X ^ (e + 1) * gaussian L m''),
                coeff_X_pow_mul' (p := gaussian L (m'' + 1))]
              split_ifs with hsub
              · apply ih (m'' + 1) m'' (e + 1) (d - (L - (m'' + 1))) (by omega) (by omega)
                have hdiff : (m'' + 1) * (L - (m'' + 1)) =
                    m'' * (L - m'') + (L - 2 * m'' - 1) := by
                  zify [show m'' + 1 ≤ L by omega, show m'' ≤ L by omega,
                    show 2 * m'' ≤ L by omega, show 1 ≤ L - 2 * m'' by omega]
                  ring
                omega
              · exact le_rfl
            linarith
    have hmain_half : ∀ m r e d : ℕ, 2 * m ≤ L + 1 → r ≤ m →
        r * (L + 1 - r) + e ≤ m * (L + 1 - m) →
        (X ^ e * gaussian (L + 1) r).coeff d ≤ (gaussian (L + 1) m).coeff d := by
      intro m r
      have hgap : ∀ k : ℕ, ∀ m r e d : ℕ, m - r = k → 2 * m ≤ L + 1 → r ≤ m →
          r * (L + 1 - r) + e ≤ m * (L + 1 - m) →
          (X ^ e * gaussian (L + 1) r).coeff d ≤ (gaussian (L + 1) m).coeff d := by
        intro k
        induction k with
        | zero =>
          intro m r e d hk _ hrm hbound
          have hreq : r = m := by omega
          subst hreq
          have he0 : e = 0 := by omega
          subst he0
          simp
        | succ k ihk =>
          intro m r e d hk h2m hrm hbound
          have hm1 : 1 ≤ m := by omega
          have hstep_gap : m * (L + 1 - m) =
              (m - 1) * (L + 1 - (m - 1)) + ((L + 1) - 2 * m + 1) := by
            zify [show m ≤ L + 1 by omega, show 1 ≤ m by omega,
              show m - 1 ≤ L + 1 by omega, show 2 * m ≤ L + 1 by omega]
            ring
          have hrm1 : r ≤ m - 1 := by omega
          have hmid_ge : r * (L + 1 - r) ≤ (m - 1) * (L + 1 - (m - 1)) := by
            zify [show r ≤ L + 1 by omega, show m - 1 ≤ L + 1 by omega,
              show 1 ≤ m by omega] at hrm1 h2m ⊢
            nlinarith
          let cap := (m - 1) * (L + 1 - (m - 1)) - r * (L + 1 - r)
          let e1 := min e cap
          let e2 := e - e1
          have he12 : e = e1 + e2 := by omega
          have he1_le : r * (L + 1 - r) + e1 ≤ (m - 1) * (L + 1 - (m - 1)) := by omega
          have he2_le : e2 ≤ (L + 1) - 2 * m + 1 := by omega
          have hsplit : (X ^ e * gaussian (L + 1) r).coeff d =
              (X ^ e2 * (X ^ e1 * gaussian (L + 1) r)).coeff d := by
            rw [← mul_assoc, ← pow_add, add_comm e2 e1, ← he12]
          rw [hsplit, coeff_X_pow_mul']
          have h2 := hadj m e2 d hm1 h2m he2_le
          rw [coeff_X_pow_mul'] at h2
          split_ifs at h2 ⊢ with hde2
          · exact (ihk (m - 1) r e1 (d - e2) (by omega) (by omega) (by omega) he1_le).trans h2
          · exact h2
      intro e d h2m hrm hbound
      exact hgap (m - r) m r e d rfl h2m hrm hbound
    intro m r e d hm hr hbound
    let m' := min m (L + 1 - m)
    let r' := min r (L + 1 - r)
    have hgm : gaussian (L + 1) m' = gaussian (L + 1) m := by
      dsimp [m']
      rcases le_or_gt m (L + 1 - m) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_lt h), gaussian_symm (L + 1) m hm]
    have hgr : gaussian (L + 1) r' = gaussian (L + 1) r := by
      dsimp [r']
      rcases le_or_gt r (L + 1 - r) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_lt h), gaussian_symm (L + 1) r hr]
    have hprod_m : m' * (L + 1 - m') = m * (L + 1 - m) := by
      dsimp [m']
      rcases le_or_gt m (L + 1 - m) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_lt h), Nat.sub_sub_self hm, mul_comm]
    have hprod_r : r' * (L + 1 - r') = r * (L + 1 - r) := by
      dsimp [r']
      rcases le_or_gt r (L + 1 - r) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right (le_of_lt h), Nat.sub_sub_self hr, mul_comm]
    have h2m' : 2 * m' ≤ L + 1 := by dsimp [m']; omega
    have h2r' : 2 * r' ≤ L + 1 := by dsimp [r']; omega
    have hr'm' : r' ≤ m' := by
      by_contra hgt
      have h1 : m' < r' := by omega
      have h2 : m' * (L + 1 - m') < r' * (L + 1 - r') := by
        zify [show m' ≤ L + 1 by omega, show r' ≤ L + 1 by omega]
        nlinarith
      omega
    rw [← hgm, ← hgr]
    exact hmain_half m' r' e d h2m' hr'm' (by rw [hprod_r, hprod_m]; exact hbound)

end OMA.P_arxiv_2402_15886_R1_H2_R1_H1

theorem OMA.solution : OMA.R_arxiv_2402_15886_R1_H2_R1.H1 := by
  intro L m r e d hm hr0 hrL hbound
  unfold OMA.S_arxiv_2402_15886.gaussianAt
  rw [if_neg (not_lt.mpr hr0)]
  have hle : r.toNat ≤ L := by omega
  have hnat : r.toNat * (L - r.toNat) + e ≤ m * (L - m) := by
    zify [hm, hle]
    have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    rw [hr_eq]
    exact hbound
  exact OMA.P_arxiv_2402_15886_R1_H2_R1_H1.gaussian_dom L m r.toNat e d hm hle hnat
