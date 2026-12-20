import OMAStatements.S_mo_314567

namespace OMA.S_mo_314567_Proof

open OMA.S_mo_314567

@[simp] private lemma intSum_zero (f : Nat → Int) : intSum f 0 = 0 := rfl

@[simp] private lemma intSum_succ (f : Nat → Int) (n : Nat) :
    intSum f (n + 1) = intSum f n + f n := rfl

private lemma intSum_zero_of_all_zero (f : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → f i = 0) : intSum f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold intSum
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    rfl

private lemma intSum_congr (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → f i = g i) : intSum f n = intSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold intSum
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private lemma intSum_succ_shift (f : Nat → Int) (n : Nat) :
    intSum f (n + 1) = f 0 + intSum (fun i => f (i + 1)) n := by
  induction n with
  | zero =>
    simp [intSum]
  | succ n ih =>
    unfold intSum
    rw [ih]
    omega

private lemma nat_strong_ind {P : Nat → Prop} (h : ∀ n, (∀ m, m < n → P m) → P n) (n : Nat) : P n := by
  suffices ∀ k m, m < k → P m from this (n + 1) n (Nat.lt_succ_self n)
  intro k
  induction k with
  | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
  | succ k ih => intro m hm; exact h m fun j hj => ih j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hm))

/-! ### Part 3: Linear independence of Satake characters -/

private lemma satakeChar_self (c : Nat) : satakeChar c (c : Int) = 1 := by
  unfold satakeChar
  have : -(c : Int) ≤ (c : Int) ∧ (c : Int) ≤ (c : Int) ∧ ((c : Int) + (c : Int)) % 2 = 0 := by
    omega
  rw [if_pos this]

private lemma satakeChar_gt (c n : Nat) (h : c < n) : satakeChar c (n : Int) = 0 := by
  unfold satakeChar
  have : ¬ (-(c : Int) ≤ (n : Int) ∧ (n : Int) ≤ (c : Int) ∧ ((n : Int) + (c : Int)) % 2 = 0) := by
    omega
  rw [if_neg this]

private lemma part3 :
    ∀ (N : Nat) (m₁ m₂ : Nat → Int),
      (∀ n : Int,
        intSum (fun c => m₁ c * satakeChar c n) (N + 1) =
        intSum (fun c => m₂ c * satakeChar c n) (N + 1)) →
      ∀ c : Nat, c ≤ N → m₁ c = m₂ c := by
  intro N
  induction N with
  | zero =>
    intro m₁ m₂ h c hc
    have hc0 : c = 0 := by omega
    subst hc0
    have h0 := h 0
    simp [intSum, satakeChar] at h0
    exact h0
  | succ N ih =>
    intro m₁ m₂ h c hc
    have htop : m₁ (N + 1) = m₂ (N + 1) := by
      have hN := h ((N + 1 : Nat) : Int)
      unfold intSum at hN
      have hz1 : intSum (fun k => m₁ k * satakeChar k ((N + 1 : Nat) : Int)) (N + 1) = 0 :=
        intSum_zero_of_all_zero _ _ fun k hk => by rw [satakeChar_gt k (N + 1) hk]; omega
      have hz2 : intSum (fun k => m₂ k * satakeChar k ((N + 1 : Nat) : Int)) (N + 1) = 0 :=
        intSum_zero_of_all_zero _ _ fun k hk => by rw [satakeChar_gt k (N + 1) hk]; omega
      rw [hz1, hz2, satakeChar_self] at hN
      omega
    by_cases hcn : c = N + 1
    · rw [hcn]; exact htop
    · apply ih m₁ m₂
      · intro n
        have hn := h n
        unfold intSum at hn
        rw [htop] at hn
        omega
      · omega

/-! ### Part 2: Satake character product formula -/

private lemma intSum_ite_range (L R : Int) (N : Nat) :
    intSum (fun i => if L ≤ (i : Int) ∧ (i : Int) ≤ R then (1 : Int) else 0) N =
      let lo := max L 0
      let hi := min R ((N : Int) - 1)
      if lo ≤ hi then hi - lo + 1 else 0 := by
  induction N with
  | zero =>
    unfold intSum
    simp
    omega
  | succ N ih =>
    unfold intSum
    rw [ih]
    dsimp only
    split <;> split <;> split <;> omega

private lemma part2 (a b : Nat) (n : Int) :
    satakeCharMul a b n =
      intSum (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1) := by
  by_cases hpar : (n + (a : Int) + (b : Int)) % 2 ≠ 0
  · have hlhs : satakeCharMul a b n = 0 := by
      unfold satakeCharMul
      apply intSum_zero_of_all_zero
      intro j _
      unfold satakeChar
      have : ¬ (-(b : Int) ≤ n - (2 * (j : Int) - (a : Int)) ∧
          n - (2 * (j : Int) - (a : Int)) ≤ (b : Int) ∧
          (n - (2 * (j : Int) - (a : Int)) + (b : Int)) % 2 = 0) := by omega
      rw [if_neg this]
    have hrhs : intSum (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1) = 0 := by
      apply intSum_zero_of_all_zero
      intro k hk
      unfold satakeChar
      have hk_le : 2 * k ≤ a + b := by omega
      have : ¬ (-((a + b - 2 * k : Nat) : Int) ≤ n ∧
          n ≤ ((a + b - 2 * k : Nat) : Int) ∧
          (n + ((a + b - 2 * k : Nat) : Int)) % 2 = 0) := by omega
      rw [if_neg this]
    rw [hlhs, hrhs]
  · have hpar0 : (n + (a : Int) + (b : Int)) % 2 = 0 := by omega
    let s : Int := (n + (a : Int) + (b : Int)) / 2
    let t : Int := ((a : Int) + (b : Int) - n) / 2
    have hst : s + t = (a : Int) + (b : Int) ∧ s - t = n := by omega
    have hlhs : satakeCharMul a b n =
        intSum (fun j => if s - (b : Int) ≤ (j : Int) ∧ (j : Int) ≤ s then (1 : Int) else 0)
          (a + 1) := by
      unfold satakeCharMul
      apply intSum_congr
      intro j _
      unfold satakeChar
      by_cases hcond : s - (b : Int) ≤ (j : Int) ∧ (j : Int) ≤ s
      · rw [if_pos hcond, if_pos (by omega)]
      · rw [if_neg hcond, if_neg (by omega)]
    have hrhs : intSum (fun k => satakeChar (a + b - 2 * k) n) (min a b + 1) =
        intSum (fun k => if (0 : Int) ≤ (k : Int) ∧ (k : Int) ≤ min s t then (1 : Int) else 0)
          (min a b + 1) := by
      apply intSum_congr
      intro k hk
      unfold satakeChar
      have hk_le : 2 * k ≤ a + b := by omega
      by_cases hcond : (0 : Int) ≤ (k : Int) ∧ (k : Int) ≤ min s t
      · rw [if_pos hcond, if_pos (by omega)]
      · rw [if_neg hcond, if_neg (by omega)]
    rw [hlhs, hrhs, intSum_ite_range, intSum_ite_range]
    dsimp only
    split <;> split <;> omega

/-! ### Part 1: Spherical Hecke / Intersection Complex Convolution -/

private def innerFormula (q : Int) (m b c : Nat) : Int :=
  if m = 0 then icTraceCoeff b c
  else if (m + b + c) % 2 ≠ 0 ∨ c > m + b then 0
  else if c + m ≤ b then q ^ m + q ^ (m - 1)
  else if m ≤ c + b then q ^ ((m + b - c) / 2)
  else 0

private lemma innerSum_eq (q : Int) (m b c : Nat) :
    intSum (fun j => heckeStratumMul q m (b - 2 * j) c) (b / 2 + 1) =
      innerFormula q m b c := by
  refine nat_strong_ind (P := fun b =>
      intSum (fun j => heckeStratumMul q m (b - 2 * j) c) (b / 2 + 1) =
        innerFormula q m b c) ?_ b
  intro b ih
  match b with
    | 0 =>
      unfold intSum heckeStratumMul innerFormula icTraceCoeff
      by_cases hm : m = 0
      · subst hm; simp; split <;> split <;> omega
      · rw [if_neg hm, if_neg hm, if_pos rfl]
        by_cases hcm : c = m
        · subst hcm
          have h1 : ¬ ((c + 0 + c) % 2 ≠ 0 ∨ c > c + 0) := by omega
          have h2 : ¬ (c + c ≤ 0) := by omega
          have h3 : c ≤ c + 0 := by omega
          rw [if_pos rfl, if_neg h1, if_neg h2, if_pos h3]
          have h0 : (c + 0 - c) / 2 = 0 := by omega
          rw [h0]
          simp
        · rw [if_neg hcm]
          by_cases h1 : (m + 0 + c) % 2 ≠ 0 ∨ c > m + 0
          · rw [if_pos h1]; rfl
          · rw [if_neg h1]
            have h2 : ¬ (c + m ≤ 0) := by omega
            have h3 : ¬ (m ≤ c + 0) := by omega
            rw [if_neg h2, if_neg h3]; rfl
    | 1 =>
      unfold intSum heckeStratumMul innerFormula icTraceCoeff
      by_cases hm : m = 0
      · subst hm; simp; split <;> split <;> omega
      · rw [if_neg hm, if_neg hm, if_neg (by omega : ¬ (1 : Nat) = 0)]
        by_cases h1 : (m + 1 + c) % 2 ≠ 0 ∨ c > m + 1
        · rw [if_pos h1]
          have hbad : c > m + 1 ∨ m > 1 + c ∨ 1 > m + c ∨ (m + 1 + c) % 2 ≠ 0 := by omega
          rw [if_pos hbad]; rfl
        · rw [if_neg h1]
          by_cases hbad : c > m + 1 ∨ m > 1 + c ∨ 1 > m + c ∨ (m + 1 + c) % 2 ≠ 0
          · rw [if_pos hbad]
            have h2 : ¬ (c + m ≤ 1) := by omega
            have h3 : ¬ (m ≤ c + 1) := by omega
            rw [if_neg h2, if_neg h3]; rfl
          · rw [if_neg hbad]
            by_cases hcm1 : c + m ≤ 1
            · -- m = 1, c = 0
              have hm1 : m = 1 := by omega
              have hc0 : c = 0 := by omega
              subst hm1; subst hc0
              simp
              grind
            · rw [if_neg hcm1, if_pos (by omega : m ≤ c + 1)]
              by_cases hc_eq : c = m + 1
              · subst hc_eq
                have hk0 : (m + 1 - (m + 1)) / 2 = 0 := by omega
                rw [if_pos hk0, hk0]
                simp
              · have hc_eq2 : c + 1 = m := by omega
                have hk1 : (m + 1 - c) / 2 = 1 := by omega
                have hc_ne0 : c ≠ 0 := by omega
                have hmin : (m + 1 - c) / 2 = min m 1 := by omega
                rw [if_neg (by omega : ¬ (m + 1 - c) / 2 = 0), if_neg hc_ne0, if_pos hmin, hk1]
                simp
    | b + 2 =>
      have hlen : (b + 2) / 2 + 1 = (b / 2 + 1) + 1 := by omega
      rw [hlen, intSum_succ_shift]
      have hshift :
          intSum (fun i => heckeStratumMul q m (b + 2 - 2 * (i + 1)) c) (b / 2 + 1) =
          intSum (fun j => heckeStratumMul q m (b - 2 * j) c) (b / 2 + 1) := by
        apply intSum_congr
        intro j _
        have : b + 2 - 2 * (j + 1) = b - 2 * j := by omega
        rw [this]
      rw [hshift, ih b (by omega)]
      have hsub0 : b + 2 - 2 * 0 = b + 2 := by omega
      rw [hsub0]
      by_cases hm : m = 0
      · subst hm
        unfold heckeStratumMul innerFormula icTraceCoeff
        simp only [ite_true]
        by_cases hcb : c = b + 2
        · subst hcb
          rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
          omega
        · rw [if_neg hcb]
          by_cases h1 : c ≤ b ∧ (b + c) % 2 = 0
          · rw [if_pos h1, if_pos (by omega)]; omega
          · rw [if_neg h1, if_neg (by omega)]; omega
      · unfold innerFormula
        rw [if_neg hm, if_neg hm]
        by_cases hpar : (m + b + c) % 2 ≠ 0
        · have hpar2 : (m + (b + 2) + c) % 2 ≠ 0 := by omega
          rw [if_pos (Or.inl hpar), if_pos (Or.inl hpar2)]
          unfold heckeStratumMul
          rw [if_neg hm, if_neg (by omega : ¬ b + 2 = 0), if_pos (by omega)]
          omega
        · have hpar0 : (m + b + c) % 2 = 0 := by omega
          by_cases hgt2 : c > m + (b + 2)
          · rw [if_pos (Or.inr (by omega)), if_pos (Or.inr hgt2)]
            unfold heckeStratumMul
            rw [if_neg hm, if_neg (by omega : ¬ b + 2 = 0), if_pos (by omega)]
            omega
          · rw [if_neg (by omega : ¬ ((m + (b + 2) + c) % 2 ≠ 0 ∨ c > m + (b + 2)))]
            by_cases hgt : c > m + b
            · -- c = m + b + 2
              have hceq : c = m + b + 2 := by omega
              rw [if_pos (Or.inr hgt), if_neg (by omega : ¬ c + m ≤ b + 2),
                  if_pos (by omega : m ≤ c + (b + 2))]
              unfold heckeStratumMul
              rw [if_neg hm, if_neg (by omega : ¬ b + 2 = 0), if_neg (by omega)]
              have hk0 : (m + (b + 2) - c) / 2 = 0 := by omega
              rw [if_pos hk0, hk0]
              simp
            · rw [if_neg (by omega : ¬ ((m + b + c) % 2 ≠ 0 ∨ c > m + b))]
              by_cases hcm_b : c + m ≤ b
              · -- b + 2 > m + c, so heckeStratumMul = 0
                rw [if_pos hcm_b, if_pos (by omega : c + m ≤ b + 2)]
                unfold heckeStratumMul
                rw [if_neg hm, if_neg (by omega : ¬ b + 2 = 0), if_pos (by omega)]
                omega
              · by_cases hcm_b2 : c + m ≤ b + 2
                · -- c + m = b + 2 (since same parity)
                  have heq : c + m = b + 2 := by omega
                  rw [if_neg hcm_b, if_pos hcm_b2]
                  by_cases hc0 : c = 0
                  · -- m = b + 2, c = 0
                    have hm_eq : m = b + 2 := by omega
                    rw [if_neg (by omega : ¬ m ≤ c + b)]
                    unfold heckeStratumMul
                    rw [if_neg hm, if_neg (by omega : ¬ b + 2 = 0), if_neg (by omega)]
                    have hk : (m + (b + 2) - c) / 2 = m := by omega
                    rw [if_neg (by omega : ¬ (m + (b + 2) - c) / 2 = 0), if_pos hc0, hk]
                    have hpow : q ^ m = q * q ^ (m - 1) := by
                      cases m with
                      | zero => omega
                      | succ m' => rw [Int.pow_succ]; grind
                    grind
                  · -- c > 0, c + m = b + 2, so m ≤ c + b
                    rw [if_pos (by omega : m ≤ c + b)]
                    unfold heckeStratumMul
                    rw [if_neg hm, if_neg (by omega : ¬ b + 2 = 0), if_neg (by omega)]
                    have hk : (m + (b + 2) - c) / 2 = m := by omega
                    have hmin : (m + (b + 2) - c) / 2 = min m (b + 2) := by omega
                    have hk_prev : (m + b - c) / 2 = m - 1 := by omega
                    rw [if_neg (by omega : ¬ (m + (b + 2) - c) / 2 = 0),
                        if_neg hc0, if_pos hmin, hk, hk_prev]
                · -- c + m > b + 2
                  rw [if_neg hcm_b, if_neg hcm_b2]
                  by_cases hm_cb2 : m ≤ c + (b + 2)
                  · rw [if_pos hm_cb2]
                    by_cases hm_cb : m ≤ c + b
                    · -- interior telescoping step!
                      rw [if_pos hm_cb]
                      unfold heckeStratumMul
                      rw [if_neg hm, if_neg (by omega : ¬ b + 2 = 0), if_neg (by omega)]
                      have hk_pos : (m + (b + 2) - c) / 2 ≠ 0 := by omega
                      have hc_ne0 : c ≠ 0 := by omega
                      have hnot_min : (m + (b + 2) - c) / 2 ≠ min m (b + 2) := by omega
                      rw [if_neg hk_pos, if_neg hc_ne0, if_neg hnot_min]
                      have hk_eq : (m + (b + 2) - c) / 2 = (m + b - c) / 2 + 1 := by omega
                      rw [hk_eq, Nat.add_sub_cancel]
                      have hpow : q ^ ((m + b - c) / 2 + 1) = q * q ^ ((m + b - c) / 2) := by
                        rw [Int.pow_succ]; grind
                      grind
                    · -- m = c + b + 2, bottom step: k = b + 2 = min m (b + 2)
                      rw [if_neg hm_cb]
                      unfold heckeStratumMul
                      rw [if_neg hm, if_neg (by omega : ¬ b + 2 = 0), if_neg (by omega)]
                      have hk_pos : (m + (b + 2) - c) / 2 ≠ 0 := by omega
                      have hc_ne0 : c ≠ 0 := by omega
                      have hmin : (m + (b + 2) - c) / 2 = min m (b + 2) := by omega
                      rw [if_neg hk_pos, if_neg hc_ne0, if_pos hmin]
                      omega
                  · rw [if_neg (by omega : ¬ m ≤ c + b), if_neg hm_cb2]
                    unfold heckeStratumMul
                    rw [if_neg hm, if_neg (by omega : ¬ b + 2 = 0), if_pos (by omega)]
                    omega

private lemma rhs_eq_geom (q : Int) (a b c : Nat) :
    intSum (fun k => q ^ k * icTraceCoeff (a + b - 2 * k) c) (min a b + 1) =
      if (a + b + c) % 2 ≠ 0 ∨ c > a + b then 0
      else intSum (fun k => q ^ k) (min (min a b) ((a + b - c) / 2) + 1) := by
  by_cases hbad : (a + b + c) % 2 ≠ 0 ∨ c > a + b
  · rw [if_pos hbad]
    apply intSum_zero_of_all_zero
    intro k hk
    unfold icTraceCoeff
    have : ¬ (c ≤ a + b - 2 * k ∧ (a + b - 2 * k + c) % 2 = 0) := by omega
    rw [if_neg this]; omega
  · rw [if_neg hbad]
    let K := min (min a b) ((a + b - c) / 2)
    have hK_le : K + 1 ≤ min a b + 1 := by omega
    suffices ∀ m : Nat, K + 1 ≤ m → m ≤ min a b + 1 →
        intSum (fun k => q ^ k * icTraceCoeff (a + b - 2 * k) c) m =
        intSum (fun k => q ^ k) (K + 1) by
      exact this (min a b + 1) hK_le (Nat.le_refl _)
    intro m hm1 hm2
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = K
      · subst hm
        apply intSum_congr
        intro k hk
        unfold icTraceCoeff
        have : c ≤ a + b - 2 * k ∧ (a + b - 2 * k + c) % 2 = 0 := by omega
        rw [if_pos this]; omega
      · rw [intSum_succ, ih (by omega) (by omega)]
        unfold icTraceCoeff
        have : ¬ (c ≤ a + b - 2 * m ∧ (a + b - 2 * m + c) % 2 = 0) := by omega
        rw [if_neg this, Int.mul_zero, Int.add_zero]

private lemma part1 (q : Int) (a b c : Nat) :
    icBallConv q a b c =
      intSum (fun k => q ^ k * icTraceCoeff (a + b - 2 * k) c) (min a b + 1) := by
  rw [rhs_eq_geom]
  refine nat_strong_ind (P := fun a =>
      icBallConv q a b c =
        if (a + b + c) % 2 ≠ 0 ∨ c > a + b then 0
        else intSum (fun k => q ^ k) (min (min a b) ((a + b - c) / 2) + 1)) ?_ a
  intro a ih
  match a with
    | 0 =>
      unfold icBallConv
      rw [show (0 : Nat) / 2 = 0 from rfl, intSum_succ, intSum_zero, Int.zero_add,
        Nat.mul_zero, Nat.sub_zero, innerSum_eq]
      unfold innerFormula icTraceCoeff
      simp only [ite_true, Nat.zero_add]
      by_cases hbad : (b + c) % 2 ≠ 0 ∨ c > b
      · rw [if_pos hbad, if_neg (by omega)]
      · rw [if_neg hbad, if_pos (by omega)]
        have hmin : min (min 0 b) ((b - c) / 2) = 0 := by omega
        rw [hmin]
        simp
    | 1 =>
      unfold icBallConv
      rw [show (1 : Nat) / 2 = 0 from rfl, intSum_succ, intSum_zero, Int.zero_add,
        Nat.mul_zero, Nat.sub_zero, innerSum_eq]
      unfold innerFormula
      rw [if_neg (by omega : ¬ (1 : Nat) = 0)]
      by_cases hbad : (1 + b + c) % 2 ≠ 0 ∨ c > 1 + b
      · rw [if_pos hbad, if_pos hbad]
      · rw [if_neg hbad, if_neg hbad]
        by_cases h1 : c + 1 ≤ b
        · rw [if_pos h1]
          have hmin : min (min 1 b) ((1 + b - c) / 2) = 1 := by omega
          rw [hmin]
          simp
          omega
        · rw [if_neg h1]
          by_cases h2 : 1 ≤ c + b
          · rw [if_pos h2]
            have hmin : min (min 1 b) ((1 + b - c) / 2) = 0 := by omega
            have hdiv : (1 + b - c) / 2 = 0 := by omega
            rw [hmin, hdiv]
            simp
          · omega
    | a + 2 =>
      unfold icBallConv
      have hlen : (a + 2) / 2 + 1 = (a / 2 + 1) + 1 := by omega
      rw [hlen, intSum_succ_shift]
      have hshift :
          intSum (fun i =>
            intSum (fun j => heckeStratumMul q (a + 2 - 2 * (i + 1)) (b - 2 * j) c) (b / 2 + 1))
            (a / 2 + 1) = icBallConv q a b c := by
        unfold icBallConv
        apply intSum_congr
        intro i _
        have : a + 2 - 2 * (i + 1) = a - 2 * i := by omega
        rw [this]
      rw [hshift, ih a (by omega)]
      have hsub0 : a + 2 - 2 * 0 = a + 2 := by omega
      rw [hsub0, innerSum_eq]
      unfold innerFormula
      rw [if_neg (by omega : ¬ a + 2 = 0)]
      by_cases hpar : (a + b + c) % 2 ≠ 0
      · have hpar2 : (a + 2 + b + c) % 2 ≠ 0 := by omega
        rw [if_pos (Or.inl hpar2), if_pos (Or.inl hpar), if_pos (Or.inl hpar2)]
        omega
      · have hpar0 : (a + b + c) % 2 = 0 := by omega
        by_cases hgt2 : c > a + 2 + b
        · rw [if_pos (Or.inr hgt2), if_pos (Or.inr (by omega)), if_pos (Or.inr hgt2)]
          omega
        · rw [if_neg (by omega : ¬ ((a + 2 + b + c) % 2 ≠ 0 ∨ c > a + 2 + b)),
              if_neg (by omega : ¬ ((a + 2 + b + c) % 2 ≠ 0 ∨ c > a + 2 + b))]
          by_cases hgt : c > a + b
          · -- c = a + 2 + b
            rw [if_pos (Or.inr hgt), if_neg (by omega : ¬ c + (a + 2) ≤ b),
                if_pos (by omega : a + 2 ≤ c + b)]
            have hdiv : (a + 2 + b - c) / 2 = 0 := by omega
            have hmin : min (min (a + 2) b) 0 = 0 := by omega
            rw [hdiv, hmin]
            simp
          · rw [if_neg (by omega : ¬ ((a + b + c) % 2 ≠ 0 ∨ c > a + b))]
            by_cases hcm : c + (a + 2) ≤ b
            · rw [if_pos hcm]
              have hmin1 : min (min a b) ((a + b - c) / 2) = a := by omega
              have hmin2 : min (min (a + 2) b) ((a + 2 + b - c) / 2) = a + 2 := by omega
              rw [hmin1, hmin2]
              have : a + 2 - 1 = a + 1 := by omega
              rw [this, intSum_succ _ (a + 2), intSum_succ _ (a + 1)]
              omega
            · rw [if_neg hcm]
              by_cases hcb : a + 2 ≤ c + b
              · rw [if_pos hcb]
                have hmin2 : min (min (a + 2) b) ((a + 2 + b - c) / 2) =
                    min (min a b) ((a + b - c) / 2) + 1 := by omega
                have hdiv : (a + 2 + b - c) / 2 = min (min a b) ((a + b - c) / 2) + 1 := by omega
                rw [hmin2, hdiv, intSum_succ _ (min (min a b) ((a + b - c) / 2) + 1)]
                omega
              · rw [if_neg hcb]
                have hmin_eq : min (min (a + 2) b) ((a + 2 + b - c) / 2) =
                    min (min a b) ((a + b - c) / 2) := by omega
                rw [hmin_eq]
                omega

end OMA.S_mo_314567_Proof

theorem OMA.solution : type_of% @OMA.S_mo_314567.main :=
  ⟨OMA.S_mo_314567_Proof.part1, OMA.S_mo_314567_Proof.part2, OMA.S_mo_314567_Proof.part3⟩
