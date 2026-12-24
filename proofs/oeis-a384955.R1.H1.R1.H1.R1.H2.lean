import OMAReductions.R_oeis_a384955_R1_H1_R1_H1_R1

/-!
# `oeis-a384955.R1.H1.R1.H1.R1.H2`: the finite digit-list core `25 ≤ S < 54`

Uses the reduction's lemmas `sum_digits_ofDigits`, `kummer_three_list`, `fact_prod_dvd`,
`fact_prod_ne_zero` (by @MBimrose, reductions/oeis-a384955.R1.H1.R1.H1.R1.lean).

Proof: a digit list is described by its digit counts `c₁ … c₉`.  If `N = 10^t · ofDigits ds`
then `N ≡ S (mod 9)`; for `9 ∤ S` this forces `v₃(N) ≤ 1`, which by Kummer at 3 bounds
`Σ s₃(d) ≤ s₃(S) + 2` (only 132 count vectors remain).  For `S ∈ {27, 36, 45}` all count
vectors are checked.  Each surviving vector is refuted by a kernel computation:
`N mod 9 ≠ S mod 9`, or (with `t = v₅(N)` certified by `5^t ∣ N`, `5 ∤ N / 5^t`) the decimal
digit sum of `N / 10^t` exceeds `S`, or (one case) its sum of squared digits differs.
-/

namespace OMA.P_oeis_a384955_R1_H1_R1_H1_R1_H2

open OMA.S_oeis_a384955

noncomputable def allLt (m : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => f i && acc) m

theorem allLt_spec : ∀ (m : ℕ) (f : ℕ → Bool), allLt m f = true → ∀ i < m, f i = true := by
  intro m f
  induction m with
  | zero => intro _ i hi; omega
  | succ n ih =>
    intro h i hi
    have h' : (f n && allLt n f) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact ih h'.2 i hlt
    · subst heq; exact h'.1

theorem allLt_intro : ∀ (m : ℕ) (f : ℕ → Bool), (∀ i < m, f i = true) → allLt m f = true := by
  intro m f
  induction m with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    show (f n && allLt n f) = true
    rw [Bool.and_eq_true]
    exact ⟨h n (Nat.lt_succ_self n), ih (fun i hi => h i (Nat.lt_succ_of_lt hi))⟩

/-- Fuelled digit fold: `fsum g b f n = Σ g(digit)` over the base-`b` digits of `n`. -/
noncomputable def fsum (g : ℕ → ℕ) (b f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih n => if n = 0 then 0 else g (n % b) + ih (n / b)) f

theorem fsum_eq (g : ℕ → ℕ) (b : ℕ) (hb : 2 ≤ b) :
    ∀ f n, n < b ^ f → fsum g b f n = ((Nat.digits b n).map g).sum := by
  intro f
  induction f with
  | zero =>
    intro n hn
    have : n = 0 := by simpa using hn
    subst this
    rw [Nat.digits_zero]
    rfl
  | succ f ih =>
    intro n hn
    have e : fsum g b (f + 1) n = if n = 0 then 0 else g (n % b) + fsum g b f (n / b) := rfl
    rw [e]
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [if_neg h0, Nat.digits_def' (by omega) (Nat.pos_of_ne_zero h0), List.map_cons,
        List.sum_cons]
      congr 1
      apply ih
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      simpa [pow_succ] using hn

theorem dsum_step (n : ℕ) : (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rw [Nat.digits_def' (by norm_num) h, List.sum_cons]

theorem dsum_six (n : ℕ) : (Nat.digits 10 n).sum = n % 10 + n / 10 % 10 + n / 100 % 10 +
    n / 1000 % 10 + n / 10000 % 10 + n / 100000 % 10 + (Nat.digits 10 (n / 1000000)).sum := by
  rw [dsum_step n, dsum_step (n / 10), dsum_step (n / 10 / 10), dsum_step (n / 10 / 10 / 10),
    dsum_step (n / 10 / 10 / 10 / 10), dsum_step (n / 10 / 10 / 10 / 10 / 10)]
  simp only [Nat.div_div_eq_div_mul]
  norm_num
  omega

/-- Early-exit test (six digits per step): `true` only if `acc +` the decimal digit sum of `n`
exceeds `S`. -/
noncomputable def dex (S f : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ ih n acc => Nat.blt S acc || (!(Nat.beq n 0) && ih (n / 1000000)
      (acc + (n % 10 + n / 10 % 10 + n / 100 % 10 + n / 1000 % 10 + n / 10000 % 10 +
        n / 100000 % 10)))) f

theorem dex_spec (S : ℕ) : ∀ f n acc, dex S f n acc = true →
    S < acc + (Nat.digits 10 n).sum := by
  intro f
  induction f with
  | zero => intro n acc h; exact absurd h (by simp [dex])
  | succ f ih =>
    intro n acc h
    have e : dex S (f + 1) n acc =
        (Nat.blt S acc || (!(Nat.beq n 0) && dex S f (n / 1000000)
          (acc + (n % 10 + n / 10 % 10 + n / 100 % 10 + n / 1000 % 10 + n / 10000 % 10 +
            n / 100000 % 10)))) := rfl
    rw [e, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨_, h2⟩
    · have : S + 1 ≤ acc := Nat.le_of_ble_eq_true h
      omega
    · have := ih _ _ h2
      rw [dsum_six n]
      omega

noncomputable def leafN (S V N k q : ℕ) : Bool :=
  !(Nat.beq (N % 9) (S % 9)) ||
    (Nat.beq (N % 5 ^ (V - k)) 0 && !(Nat.beq (N / 5 ^ (V - k) % 5) 0) &&
      (!(Nat.beq (N % 10 ^ (V - k)) 0) || dex S 40 (N / 10 ^ (V - k)) 0 ||
        !(Nat.beq (fsum (fun d => d * d) 10 200 (N / 10 ^ (V - k))) q)))

theorem leafN_spec (S V N k q M : ℕ) (h : leafN S V N k q = true) (hN0 : N ≠ 0)
    (hN : N < 10 ^ 200) (hM : (Nat.digits 10 M).sum = S)
    (hq : ((Nat.digits 10 M).map (fun d => d * d)).sum = q)
    (heq : N = 10 ^ (N.factorization 5) * M) : False := by
  obtain ⟨t, ht⟩ : ∃ t, t = N.factorization 5 := ⟨_, rfl⟩
  rw [← ht] at heq
  have h9 : N % 9 = S % 9 := by
    have hM9 : M % 9 = S % 9 := by
      have := Nat.modEq_nine_digits_sum M
      rw [hM] at this
      exact this
    have h10 : 10 ^ t % 9 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rw [heq, Nat.mul_mod, h10, one_mul, Nat.mod_mod, hM9]
  have hb1 : Nat.beq (N % 9) (S % 9) = true := by rw [h9]; exact Nat.beq_refl _
  unfold leafN at h
  rw [hb1] at h
  generalize hu : V - k = u at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨h5a, h5b⟩, hrest⟩ := h
  have hdvd : 5 ^ u ∣ N := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h5a)
  have hndvd : ¬ 5 ^ (u + 1) ∣ N := by
    intro hd
    obtain ⟨m, hm⟩ := hd
    have : N / 5 ^ u % 5 = 0 := by
      rw [hm, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
      simp
    rw [this] at h5b
    exact absurd h5b (by decide)
  have hut : u = t := by
    have h1 := (Nat.prime_five.pow_dvd_iff_le_factorization hN0).mp hdvd
    have h2 : ¬ u + 1 ≤ N.factorization 5 := fun hle =>
      hndvd ((Nat.prime_five.pow_dvd_iff_le_factorization hN0).mpr hle)
    omega
  subst hut
  have hdiv : N / 10 ^ u = M := by
    conv_lhs => rw [heq]
    exact Nat.mul_div_cancel_left M (by positivity)
  have hmod : N % 10 ^ u = 0 := by
    conv_lhs => rw [heq]
    simp
  have hMlt : M < 10 ^ 200 := by
    rw [← hdiv]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hN
  rw [hdiv, hmod] at hrest
  rcases hrest with (h | h) | h
  · exact absurd h (by decide)
  · have := dex_spec S 40 M 0 h
    omega
  · rw [fsum_eq _ 10 (by norm_num) 200 M hMlt, hq] at h
    exact absurd h (by simp)

noncomputable def leaf (S FS V P k q : ℕ) : Bool := leafN S V (FS / P) k q

noncomputable def L1 (S FS V W r w P k q : ℕ) : Bool :=
  !(Nat.ble (w + r) W) || leaf S FS V P k (q + r)

theorem leaf_congr {S FS V P k q P' q' : ℕ} (h : leaf S FS V P k q = true) (hP : P = P')
    (hq : q = q') : leaf S FS V P' k q' = true := by
  subst hP; subst hq; exact h

theorem L1_peel {S FS V W r w P k q : ℕ} (h : L1 S FS V W r w P k q = true)
    (hw : w + r ≤ W) : leaf S FS V P k (q + r) = true := by
  simpa [L1, Nat.ble_eq_true_of_le hw] using h

theorem L1_intro {S FS V W r w P k q : ℕ}
    (h : w + r ≤ W → leaf S FS V P k (q + r) = true) : L1 S FS V W r w P k q = true := by
  by_cases hw : w + r ≤ W
  · simp [L1, Nat.ble_eq_true_of_le hw, h hw]
  · have : Nat.ble (w + r) W = false := by
      cases hb : Nat.ble (w + r) W
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hw
    simp [L1, this]

noncomputable def L2 (S FS V W r w P k q : ℕ) : Bool :=
  allLt (r / 2 + 1) fun c =>
    !(Nat.ble (w + 2 * c) W) || L1 S FS V W (r - 2 * c) (w + 2 * c) (P * 2 ^ c) (k) (q + 4 * c)

theorem L2_peel {S FS V W r w P k q : ℕ} (c : ℕ) (h : L2 S FS V W r w P k q = true)
    (hc : 2 * c ≤ r) (hw : w + 2 * c ≤ W) :
    L1 S FS V W (r - 2 * c) (w + 2 * c) (P * 2 ^ c) (k) (q + 4 * c) = true := by
  have h1 := allLt_spec (r / 2 + 1) _ h c (by omega)
  rw [Nat.ble_eq_true_of_le hw] at h1
  exact h1

theorem L2_intro {S FS V W r w P k q : ℕ}
    (h : ∀ c, 2 * c ≤ r → w + 2 * c ≤ W → L1 S FS V W (r - 2 * c) (w + 2 * c) (P * 2 ^ c) (k) (q + 4 * c) = true) :
    L2 S FS V W r w P k q = true := by
  apply allLt_intro
  intro c hc
  by_cases hw : w + 2 * c ≤ W
  · rw [Nat.ble_eq_true_of_le hw]
    exact h c (by omega) hw
  · have hb : Nat.ble (w + 2 * c) W = false := by
      cases hb : Nat.ble (w + 2 * c) W
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hw
    rw [hb]
    rfl

noncomputable def L3 (S FS V W r w P k q : ℕ) : Bool :=
  allLt (r / 3 + 1) fun c =>
    !(Nat.ble (w + 1 * c) W) || L2 S FS V W (r - 3 * c) (w + 1 * c) (P * 6 ^ c) (k) (q + 9 * c)

theorem L3_peel {S FS V W r w P k q : ℕ} (c : ℕ) (h : L3 S FS V W r w P k q = true)
    (hc : 3 * c ≤ r) (hw : w + 1 * c ≤ W) :
    L2 S FS V W (r - 3 * c) (w + 1 * c) (P * 6 ^ c) (k) (q + 9 * c) = true := by
  have h1 := allLt_spec (r / 3 + 1) _ h c (by omega)
  rw [Nat.ble_eq_true_of_le hw] at h1
  exact h1

theorem L3_intro {S FS V W r w P k q : ℕ}
    (h : ∀ c, 3 * c ≤ r → w + 1 * c ≤ W → L2 S FS V W (r - 3 * c) (w + 1 * c) (P * 6 ^ c) (k) (q + 9 * c) = true) :
    L3 S FS V W r w P k q = true := by
  apply allLt_intro
  intro c hc
  by_cases hw : w + 1 * c ≤ W
  · rw [Nat.ble_eq_true_of_le hw]
    exact h c (by omega) hw
  · have hb : Nat.ble (w + 1 * c) W = false := by
      cases hb : Nat.ble (w + 1 * c) W
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hw
    rw [hb]
    rfl

noncomputable def L4 (S FS V W r w P k q : ℕ) : Bool :=
  allLt (r / 4 + 1) fun c =>
    !(Nat.ble (w + 2 * c) W) || L3 S FS V W (r - 4 * c) (w + 2 * c) (P * 24 ^ c) (k) (q + 16 * c)

theorem L4_peel {S FS V W r w P k q : ℕ} (c : ℕ) (h : L4 S FS V W r w P k q = true)
    (hc : 4 * c ≤ r) (hw : w + 2 * c ≤ W) :
    L3 S FS V W (r - 4 * c) (w + 2 * c) (P * 24 ^ c) (k) (q + 16 * c) = true := by
  have h1 := allLt_spec (r / 4 + 1) _ h c (by omega)
  rw [Nat.ble_eq_true_of_le hw] at h1
  exact h1

theorem L4_intro {S FS V W r w P k q : ℕ}
    (h : ∀ c, 4 * c ≤ r → w + 2 * c ≤ W → L3 S FS V W (r - 4 * c) (w + 2 * c) (P * 24 ^ c) (k) (q + 16 * c) = true) :
    L4 S FS V W r w P k q = true := by
  apply allLt_intro
  intro c hc
  by_cases hw : w + 2 * c ≤ W
  · rw [Nat.ble_eq_true_of_le hw]
    exact h c (by omega) hw
  · have hb : Nat.ble (w + 2 * c) W = false := by
      cases hb : Nat.ble (w + 2 * c) W
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hw
    rw [hb]
    rfl

noncomputable def L5 (S FS V W r w P k q : ℕ) : Bool :=
  allLt (r / 5 + 1) fun c =>
    !(Nat.ble (w + 3 * c) W) || L4 S FS V W (r - 5 * c) (w + 3 * c) (P * 120 ^ c) (k + c) (q + 25 * c)

theorem L5_peel {S FS V W r w P k q : ℕ} (c : ℕ) (h : L5 S FS V W r w P k q = true)
    (hc : 5 * c ≤ r) (hw : w + 3 * c ≤ W) :
    L4 S FS V W (r - 5 * c) (w + 3 * c) (P * 120 ^ c) (k + c) (q + 25 * c) = true := by
  have h1 := allLt_spec (r / 5 + 1) _ h c (by omega)
  rw [Nat.ble_eq_true_of_le hw] at h1
  exact h1

theorem L5_intro {S FS V W r w P k q : ℕ}
    (h : ∀ c, 5 * c ≤ r → w + 3 * c ≤ W → L4 S FS V W (r - 5 * c) (w + 3 * c) (P * 120 ^ c) (k + c) (q + 25 * c) = true) :
    L5 S FS V W r w P k q = true := by
  apply allLt_intro
  intro c hc
  by_cases hw : w + 3 * c ≤ W
  · rw [Nat.ble_eq_true_of_le hw]
    exact h c (by omega) hw
  · have hb : Nat.ble (w + 3 * c) W = false := by
      cases hb : Nat.ble (w + 3 * c) W
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hw
    rw [hb]
    rfl

noncomputable def L6 (S FS V W r w P k q : ℕ) : Bool :=
  allLt (r / 6 + 1) fun c =>
    !(Nat.ble (w + 2 * c) W) || L5 S FS V W (r - 6 * c) (w + 2 * c) (P * 720 ^ c) (k + c) (q + 36 * c)

theorem L6_peel {S FS V W r w P k q : ℕ} (c : ℕ) (h : L6 S FS V W r w P k q = true)
    (hc : 6 * c ≤ r) (hw : w + 2 * c ≤ W) :
    L5 S FS V W (r - 6 * c) (w + 2 * c) (P * 720 ^ c) (k + c) (q + 36 * c) = true := by
  have h1 := allLt_spec (r / 6 + 1) _ h c (by omega)
  rw [Nat.ble_eq_true_of_le hw] at h1
  exact h1

theorem L6_intro {S FS V W r w P k q : ℕ}
    (h : ∀ c, 6 * c ≤ r → w + 2 * c ≤ W → L5 S FS V W (r - 6 * c) (w + 2 * c) (P * 720 ^ c) (k + c) (q + 36 * c) = true) :
    L6 S FS V W r w P k q = true := by
  apply allLt_intro
  intro c hc
  by_cases hw : w + 2 * c ≤ W
  · rw [Nat.ble_eq_true_of_le hw]
    exact h c (by omega) hw
  · have hb : Nat.ble (w + 2 * c) W = false := by
      cases hb : Nat.ble (w + 2 * c) W
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hw
    rw [hb]
    rfl

noncomputable def L7 (S FS V W r w P k q : ℕ) : Bool :=
  allLt (r / 7 + 1) fun c =>
    !(Nat.ble (w + 3 * c) W) || L6 S FS V W (r - 7 * c) (w + 3 * c) (P * 5040 ^ c) (k + c) (q + 49 * c)

theorem L7_peel {S FS V W r w P k q : ℕ} (c : ℕ) (h : L7 S FS V W r w P k q = true)
    (hc : 7 * c ≤ r) (hw : w + 3 * c ≤ W) :
    L6 S FS V W (r - 7 * c) (w + 3 * c) (P * 5040 ^ c) (k + c) (q + 49 * c) = true := by
  have h1 := allLt_spec (r / 7 + 1) _ h c (by omega)
  rw [Nat.ble_eq_true_of_le hw] at h1
  exact h1

theorem L7_intro {S FS V W r w P k q : ℕ}
    (h : ∀ c, 7 * c ≤ r → w + 3 * c ≤ W → L6 S FS V W (r - 7 * c) (w + 3 * c) (P * 5040 ^ c) (k + c) (q + 49 * c) = true) :
    L7 S FS V W r w P k q = true := by
  apply allLt_intro
  intro c hc
  by_cases hw : w + 3 * c ≤ W
  · rw [Nat.ble_eq_true_of_le hw]
    exact h c (by omega) hw
  · have hb : Nat.ble (w + 3 * c) W = false := by
      cases hb : Nat.ble (w + 3 * c) W
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hw
    rw [hb]
    rfl

noncomputable def L8 (S FS V W r w P k q : ℕ) : Bool :=
  allLt (r / 8 + 1) fun c =>
    !(Nat.ble (w + 4 * c) W) || L7 S FS V W (r - 8 * c) (w + 4 * c) (P * 40320 ^ c) (k + c) (q + 64 * c)

theorem L8_peel {S FS V W r w P k q : ℕ} (c : ℕ) (h : L8 S FS V W r w P k q = true)
    (hc : 8 * c ≤ r) (hw : w + 4 * c ≤ W) :
    L7 S FS V W (r - 8 * c) (w + 4 * c) (P * 40320 ^ c) (k + c) (q + 64 * c) = true := by
  have h1 := allLt_spec (r / 8 + 1) _ h c (by omega)
  rw [Nat.ble_eq_true_of_le hw] at h1
  exact h1

theorem L8_intro {S FS V W r w P k q : ℕ}
    (h : ∀ c, 8 * c ≤ r → w + 4 * c ≤ W → L7 S FS V W (r - 8 * c) (w + 4 * c) (P * 40320 ^ c) (k + c) (q + 64 * c) = true) :
    L8 S FS V W r w P k q = true := by
  apply allLt_intro
  intro c hc
  by_cases hw : w + 4 * c ≤ W
  · rw [Nat.ble_eq_true_of_le hw]
    exact h c (by omega) hw
  · have hb : Nat.ble (w + 4 * c) W = false := by
      cases hb : Nat.ble (w + 4 * c) W
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hw
    rw [hb]
    rfl

noncomputable def L9 (S FS V W r w P k q : ℕ) : Bool :=
  allLt (r / 9 + 1) fun c =>
    !(Nat.ble (w + 1 * c) W) || L8 S FS V W (r - 9 * c) (w + 1 * c) (P * 362880 ^ c) (k + c) (q + 81 * c)

theorem L9_peel {S FS V W r w P k q : ℕ} (c : ℕ) (h : L9 S FS V W r w P k q = true)
    (hc : 9 * c ≤ r) (hw : w + 1 * c ≤ W) :
    L8 S FS V W (r - 9 * c) (w + 1 * c) (P * 362880 ^ c) (k + c) (q + 81 * c) = true := by
  have h1 := allLt_spec (r / 9 + 1) _ h c (by omega)
  rw [Nat.ble_eq_true_of_le hw] at h1
  exact h1

theorem L9_intro {S FS V W r w P k q : ℕ}
    (h : ∀ c, 9 * c ≤ r → w + 1 * c ≤ W → L8 S FS V W (r - 9 * c) (w + 1 * c) (P * 362880 ^ c) (k + c) (q + 81 * c) = true) :
    L9 S FS V W r w P k q = true := by
  apply allLt_intro
  intro c hc
  by_cases hw : w + 1 * c ≤ W
  · rw [Nat.ble_eq_true_of_le hw]
    exact h c (by omega) hw
  · have hb : Nat.ble (w + 1 * c) W = false := by
      cases hb : Nat.ble (w + 1 * c) W
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hb) hw
    rw [hb]
    rfl

noncomputable def Wf (S : ℕ) : ℕ := if S % 9 = 0 then 1000 else fsum (fun d => d) 3 10 S + 2

theorem n25 : L9 25 (Nat.factorial 25) (25 / 5 + 25 / 25) (Wf 25) (25) (0) (1) (0) (0) = true := by decide +kernel

theorem n26 : L9 26 (Nat.factorial 26) (26 / 5 + 26 / 25) (Wf 26) (26) (0) (1) (0) (0) = true := by decide +kernel

theorem n27_0_0_0_0 : L5 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0) (0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0) = true := by decide +kernel

theorem n27_0_0_0_1 : L5 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1) (0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1) = true := by decide +kernel

theorem n27_0_0_0_2 : L5 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2) (0 + 0 + 0 + 0 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 2) = true := by decide +kernel

theorem n27_0_0_0_3 : L5 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 3) (0 + 0 + 0 + 0 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 3) = true := by decide +kernel

theorem n27_0_0_0_4 : L5 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 4) (0 + 0 + 0 + 0 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 4) = true := by decide +kernel

theorem n27_0_0_0 : L6 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 0 - 7 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0) (0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n27_0_0_0_0
  · exact n27_0_0_0_1
  · exact n27_0_0_0_2
  · exact n27_0_0_0_3
  · exact n27_0_0_0_4

theorem n27_0_0_1 : L6 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 0 - 7 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1) (0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 1) = true := by decide +kernel

theorem n27_0_0_2 : L6 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 0 - 7 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2) (0 + 0 + 0 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 2) = true := by decide +kernel

theorem n27_0_0_3 : L6 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 0 - 7 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 3) (0 + 0 + 0 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 3) = true := by decide +kernel

theorem n27_0_0 : L7 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 0) (0 + 1 * 0 + 4 * 0) (1 * 362880 ^ 0 * 40320 ^ 0) (0 + 0 + 0) (0 + 81 * 0 + 64 * 0) = true := by
  apply L7_intro
  intro c hc _
  have hc' : c ≤ 3 := by omega
  interval_cases c
  · exact n27_0_0_0
  · exact n27_0_0_1
  · exact n27_0_0_2
  · exact n27_0_0_3

theorem n27_0_1 : L7 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 1) (0 + 1 * 0 + 4 * 1) (1 * 362880 ^ 0 * 40320 ^ 1) (0 + 0 + 1) (0 + 81 * 0 + 64 * 1) = true := by decide +kernel

theorem n27_0_2 : L7 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 2) (0 + 1 * 0 + 4 * 2) (1 * 362880 ^ 0 * 40320 ^ 2) (0 + 0 + 2) (0 + 81 * 0 + 64 * 2) = true := by decide +kernel

theorem n27_0_3 : L7 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0 - 8 * 3) (0 + 1 * 0 + 4 * 3) (1 * 362880 ^ 0 * 40320 ^ 3) (0 + 0 + 3) (0 + 81 * 0 + 64 * 3) = true := by decide +kernel

theorem n27_0 : L8 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 0) (0 + 1 * 0) (1 * 362880 ^ 0) (0 + 0) (0 + 81 * 0) = true := by
  apply L8_intro
  intro c hc _
  have hc' : c ≤ 3 := by omega
  interval_cases c
  · exact n27_0_0
  · exact n27_0_1
  · exact n27_0_2
  · exact n27_0_3

theorem n27_1 : L8 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 1) (0 + 1 * 1) (1 * 362880 ^ 1) (0 + 1) (0 + 81 * 1) = true := by decide +kernel

theorem n27_2 : L8 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 2) (0 + 1 * 2) (1 * 362880 ^ 2) (0 + 2) (0 + 81 * 2) = true := by decide +kernel

theorem n27_3 : L8 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27 - 9 * 3) (0 + 1 * 3) (1 * 362880 ^ 3) (0 + 3) (0 + 81 * 3) = true := by decide +kernel

theorem n27 : L9 27 (Nat.factorial 27) (27 / 5 + 27 / 25) (Wf 27) (27) (0) (1) (0) (0) = true := by
  apply L9_intro
  intro c hc _
  have hc' : c ≤ 3 := by omega
  interval_cases c
  · exact n27_0
  · exact n27_1
  · exact n27_2
  · exact n27_3

theorem n28 : L9 28 (Nat.factorial 28) (28 / 5 + 28 / 25) (Wf 28) (28) (0) (1) (0) (0) = true := by decide +kernel

theorem n29 : L9 29 (Nat.factorial 29) (29 / 5 + 29 / 25) (Wf 29) (29) (0) (1) (0) (0) = true := by decide +kernel

theorem n30 : L9 30 (Nat.factorial 30) (30 / 5 + 30 / 25) (Wf 30) (30) (0) (1) (0) (0) = true := by decide +kernel

theorem n31 : L9 31 (Nat.factorial 31) (31 / 5 + 31 / 25) (Wf 31) (31) (0) (1) (0) (0) = true := by decide +kernel

theorem n32 : L9 32 (Nat.factorial 32) (32 / 5 + 32 / 25) (Wf 32) (32) (0) (1) (0) (0) = true := by decide +kernel

theorem n33 : L9 33 (Nat.factorial 33) (33 / 5 + 33 / 25) (Wf 33) (33) (0) (1) (0) (0) = true := by decide +kernel

theorem n34 : L9 34 (Nat.factorial 34) (34 / 5 + 34 / 25) (Wf 34) (34) (0) (1) (0) (0) = true := by decide +kernel

theorem n35 : L9 35 (Nat.factorial 35) (35 / 5 + 35 / 25) (Wf 35) (35) (0) (1) (0) (0) = true := by decide +kernel

theorem n36_0_0_0_0_0 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0) = true := by decide +kernel

theorem n36_0_0_0_0_1 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1) = true := by decide +kernel

theorem n36_0_0_0_0_2 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 2) (0 + 0 + 0 + 0 + 0 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 2) = true := by decide +kernel

theorem n36_0_0_0_0_3 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 3) (0 + 0 + 0 + 0 + 0 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 3) = true := by decide +kernel

theorem n36_0_0_0_0_4 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 4) (0 + 0 + 0 + 0 + 0 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 4) = true := by decide +kernel

theorem n36_0_0_0_0_5 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 5) (0 + 0 + 0 + 0 + 0 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 5) = true := by decide +kernel

theorem n36_0_0_0_0_6 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 6) (0 + 0 + 0 + 0 + 0 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 6) = true := by decide +kernel

theorem n36_0_0_0_0_7 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 7) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 7) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 7) (0 + 0 + 0 + 0 + 0 + 7) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 7) = true := by decide +kernel

theorem n36_0_0_0_0 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0) (0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 7 := by omega
  interval_cases c
  · exact n36_0_0_0_0_0
  · exact n36_0_0_0_0_1
  · exact n36_0_0_0_0_2
  · exact n36_0_0_0_0_3
  · exact n36_0_0_0_0_4
  · exact n36_0_0_0_0_5
  · exact n36_0_0_0_0_6
  · exact n36_0_0_0_0_7

theorem n36_0_0_0_1_0 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 0) (0 + 0 + 0 + 0 + 1 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 0) = true := by decide +kernel

theorem n36_0_0_0_1_1 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 1) (0 + 0 + 0 + 0 + 1 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 1) = true := by decide +kernel

theorem n36_0_0_0_1_2 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 2) (0 + 0 + 0 + 0 + 1 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 2) = true := by decide +kernel

theorem n36_0_0_0_1_3 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 3) (0 + 0 + 0 + 0 + 1 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 3) = true := by decide +kernel

theorem n36_0_0_0_1_4 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 4) (0 + 0 + 0 + 0 + 1 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 4) = true := by decide +kernel

theorem n36_0_0_0_1_5 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 5) (0 + 0 + 0 + 0 + 1 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 5) = true := by decide +kernel

theorem n36_0_0_0_1_6 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 6) (0 + 0 + 0 + 0 + 1 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 6) = true := by decide +kernel

theorem n36_0_0_0_1 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1) (0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n36_0_0_0_1_0
  · exact n36_0_0_0_1_1
  · exact n36_0_0_0_1_2
  · exact n36_0_0_0_1_3
  · exact n36_0_0_0_1_4
  · exact n36_0_0_0_1_5
  · exact n36_0_0_0_1_6

theorem n36_0_0_0_2 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2) (0 + 0 + 0 + 0 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 2) = true := by decide +kernel

theorem n36_0_0_0_3 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 3) (0 + 0 + 0 + 0 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 3) = true := by decide +kernel

theorem n36_0_0_0_4 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 4) (0 + 0 + 0 + 0 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 4) = true := by decide +kernel

theorem n36_0_0_0_5 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 5) (0 + 0 + 0 + 0 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 5) = true := by decide +kernel

theorem n36_0_0_0_6 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 6) (0 + 0 + 0 + 0 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 6) = true := by decide +kernel

theorem n36_0_0_0 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0) (0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n36_0_0_0_0
  · exact n36_0_0_0_1
  · exact n36_0_0_0_2
  · exact n36_0_0_0_3
  · exact n36_0_0_0_4
  · exact n36_0_0_0_5
  · exact n36_0_0_0_6

theorem n36_0_0_1_0_0 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 0) (0 + 0 + 0 + 1 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 0) = true := by decide +kernel

theorem n36_0_0_1_0_1 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 1) (0 + 0 + 0 + 1 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 1) = true := by decide +kernel

theorem n36_0_0_1_0_2 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 2) (0 + 0 + 0 + 1 + 0 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 2) = true := by decide +kernel

theorem n36_0_0_1_0_3 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 3) (0 + 0 + 0 + 1 + 0 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 3) = true := by decide +kernel

theorem n36_0_0_1_0_4 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 4) (0 + 0 + 0 + 1 + 0 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 4) = true := by decide +kernel

theorem n36_0_0_1_0_5 : L4 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 5) (0 + 0 + 0 + 1 + 0 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 5) = true := by decide +kernel

theorem n36_0_0_1_0 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0) (0 + 0 + 0 + 1 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 5 := by omega
  interval_cases c
  · exact n36_0_0_1_0_0
  · exact n36_0_0_1_0_1
  · exact n36_0_0_1_0_2
  · exact n36_0_0_1_0_3
  · exact n36_0_0_1_0_4
  · exact n36_0_0_1_0_5

theorem n36_0_0_1_1 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 1) (0 + 0 + 0 + 1 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 1) = true := by decide +kernel

theorem n36_0_0_1_2 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 2) (0 + 0 + 0 + 1 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 2) = true := by decide +kernel

theorem n36_0_0_1_3 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 3) (0 + 0 + 0 + 1 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 3) = true := by decide +kernel

theorem n36_0_0_1_4 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 4) (0 + 0 + 0 + 1 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 4) = true := by decide +kernel

theorem n36_0_0_1 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1) (0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 1) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n36_0_0_1_0
  · exact n36_0_0_1_1
  · exact n36_0_0_1_2
  · exact n36_0_0_1_3
  · exact n36_0_0_1_4

theorem n36_0_0_2 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2) (0 + 0 + 0 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 2) = true := by decide +kernel

theorem n36_0_0_3 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 3) (0 + 0 + 0 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 3) = true := by decide +kernel

theorem n36_0_0_4 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 4) (0 + 0 + 0 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 4) = true := by decide +kernel

theorem n36_0_0_5 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0 - 7 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 5) (0 + 0 + 0 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 5) = true := by decide +kernel

theorem n36_0_0 : L7 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 0) (0 + 1 * 0 + 4 * 0) (1 * 362880 ^ 0 * 40320 ^ 0) (0 + 0 + 0) (0 + 81 * 0 + 64 * 0) = true := by
  apply L7_intro
  intro c hc _
  have hc' : c ≤ 5 := by omega
  interval_cases c
  · exact n36_0_0_0
  · exact n36_0_0_1
  · exact n36_0_0_2
  · exact n36_0_0_3
  · exact n36_0_0_4
  · exact n36_0_0_5

theorem n36_0_1_0_0 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 0) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 0) (0 + 0 + 1 + 0 + 0) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 0) = true := by decide +kernel

theorem n36_0_1_0_1 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 1) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 1) (0 + 0 + 1 + 0 + 1) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 1) = true := by decide +kernel

theorem n36_0_1_0_2 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 2) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 2) (0 + 0 + 1 + 0 + 2) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 2) = true := by decide +kernel

theorem n36_0_1_0_3 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 3) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 3) (0 + 0 + 1 + 0 + 3) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 3) = true := by decide +kernel

theorem n36_0_1_0_4 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 4) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 4) (0 + 0 + 1 + 0 + 4) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 4) = true := by decide +kernel

theorem n36_0_1_0 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 1 - 7 * 0) (0 + 1 * 0 + 4 * 1 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0) (0 + 0 + 1 + 0) (0 + 81 * 0 + 64 * 1 + 49 * 0) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n36_0_1_0_0
  · exact n36_0_1_0_1
  · exact n36_0_1_0_2
  · exact n36_0_1_0_3
  · exact n36_0_1_0_4

theorem n36_0_1_1 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 1 - 7 * 1) (0 + 1 * 0 + 4 * 1 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1) (0 + 0 + 1 + 1) (0 + 81 * 0 + 64 * 1 + 49 * 1) = true := by decide +kernel

theorem n36_0_1_2 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 1 - 7 * 2) (0 + 1 * 0 + 4 * 1 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 2) (0 + 0 + 1 + 2) (0 + 81 * 0 + 64 * 1 + 49 * 2) = true := by decide +kernel

theorem n36_0_1_3 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 1 - 7 * 3) (0 + 1 * 0 + 4 * 1 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 3) (0 + 0 + 1 + 3) (0 + 81 * 0 + 64 * 1 + 49 * 3) = true := by decide +kernel

theorem n36_0_1_4 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 1 - 7 * 4) (0 + 1 * 0 + 4 * 1 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 4) (0 + 0 + 1 + 4) (0 + 81 * 0 + 64 * 1 + 49 * 4) = true := by decide +kernel

theorem n36_0_1 : L7 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 1) (0 + 1 * 0 + 4 * 1) (1 * 362880 ^ 0 * 40320 ^ 1) (0 + 0 + 1) (0 + 81 * 0 + 64 * 1) = true := by
  apply L7_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n36_0_1_0
  · exact n36_0_1_1
  · exact n36_0_1_2
  · exact n36_0_1_3
  · exact n36_0_1_4

theorem n36_0_2 : L7 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 2) (0 + 1 * 0 + 4 * 2) (1 * 362880 ^ 0 * 40320 ^ 2) (0 + 0 + 2) (0 + 81 * 0 + 64 * 2) = true := by decide +kernel

theorem n36_0_3 : L7 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 3) (0 + 1 * 0 + 4 * 3) (1 * 362880 ^ 0 * 40320 ^ 3) (0 + 0 + 3) (0 + 81 * 0 + 64 * 3) = true := by decide +kernel

theorem n36_0_4 : L7 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0 - 8 * 4) (0 + 1 * 0 + 4 * 4) (1 * 362880 ^ 0 * 40320 ^ 4) (0 + 0 + 4) (0 + 81 * 0 + 64 * 4) = true := by decide +kernel

theorem n36_0 : L8 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 0) (0 + 1 * 0) (1 * 362880 ^ 0) (0 + 0) (0 + 81 * 0) = true := by
  apply L8_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n36_0_0
  · exact n36_0_1
  · exact n36_0_2
  · exact n36_0_3
  · exact n36_0_4

theorem n36_1_0_0_0 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 0) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 0) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0) (0 + 1 + 0 + 0 + 0) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 0) = true := by decide +kernel

theorem n36_1_0_0_1 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 1) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 1) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1) (0 + 1 + 0 + 0 + 1) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 1) = true := by decide +kernel

theorem n36_1_0_0_2 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 2) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 2) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2) (0 + 1 + 0 + 0 + 2) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 2) = true := by decide +kernel

theorem n36_1_0_0_3 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 3) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 3) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 3) (0 + 1 + 0 + 0 + 3) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 3) = true := by decide +kernel

theorem n36_1_0_0_4 : L5 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 4) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 4) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 4) (0 + 1 + 0 + 0 + 4) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 4) = true := by decide +kernel

theorem n36_1_0_0 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 0 - 7 * 0) (0 + 1 * 1 + 4 * 0 + 3 * 0) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0) (0 + 1 + 0 + 0) (0 + 81 * 1 + 64 * 0 + 49 * 0) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n36_1_0_0_0
  · exact n36_1_0_0_1
  · exact n36_1_0_0_2
  · exact n36_1_0_0_3
  · exact n36_1_0_0_4

theorem n36_1_0_1 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 0 - 7 * 1) (0 + 1 * 1 + 4 * 0 + 3 * 1) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1) (0 + 1 + 0 + 1) (0 + 81 * 1 + 64 * 0 + 49 * 1) = true := by decide +kernel

theorem n36_1_0_2 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 0 - 7 * 2) (0 + 1 * 1 + 4 * 0 + 3 * 2) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 2) (0 + 1 + 0 + 2) (0 + 81 * 1 + 64 * 0 + 49 * 2) = true := by decide +kernel

theorem n36_1_0_3 : L6 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 0 - 7 * 3) (0 + 1 * 1 + 4 * 0 + 3 * 3) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 3) (0 + 1 + 0 + 3) (0 + 81 * 1 + 64 * 0 + 49 * 3) = true := by decide +kernel

theorem n36_1_0 : L7 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 0) (0 + 1 * 1 + 4 * 0) (1 * 362880 ^ 1 * 40320 ^ 0) (0 + 1 + 0) (0 + 81 * 1 + 64 * 0) = true := by
  apply L7_intro
  intro c hc _
  have hc' : c ≤ 3 := by omega
  interval_cases c
  · exact n36_1_0_0
  · exact n36_1_0_1
  · exact n36_1_0_2
  · exact n36_1_0_3

theorem n36_1_1 : L7 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 1) (0 + 1 * 1 + 4 * 1) (1 * 362880 ^ 1 * 40320 ^ 1) (0 + 1 + 1) (0 + 81 * 1 + 64 * 1) = true := by decide +kernel

theorem n36_1_2 : L7 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 2) (0 + 1 * 1 + 4 * 2) (1 * 362880 ^ 1 * 40320 ^ 2) (0 + 1 + 2) (0 + 81 * 1 + 64 * 2) = true := by decide +kernel

theorem n36_1_3 : L7 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1 - 8 * 3) (0 + 1 * 1 + 4 * 3) (1 * 362880 ^ 1 * 40320 ^ 3) (0 + 1 + 3) (0 + 81 * 1 + 64 * 3) = true := by decide +kernel

theorem n36_1 : L8 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 1) (0 + 1 * 1) (1 * 362880 ^ 1) (0 + 1) (0 + 81 * 1) = true := by
  apply L8_intro
  intro c hc _
  have hc' : c ≤ 3 := by omega
  interval_cases c
  · exact n36_1_0
  · exact n36_1_1
  · exact n36_1_2
  · exact n36_1_3

theorem n36_2 : L8 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 2) (0 + 1 * 2) (1 * 362880 ^ 2) (0 + 2) (0 + 81 * 2) = true := by decide +kernel

theorem n36_3 : L8 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 3) (0 + 1 * 3) (1 * 362880 ^ 3) (0 + 3) (0 + 81 * 3) = true := by decide +kernel

theorem n36_4 : L8 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36 - 9 * 4) (0 + 1 * 4) (1 * 362880 ^ 4) (0 + 4) (0 + 81 * 4) = true := by decide +kernel

theorem n36 : L9 36 (Nat.factorial 36) (36 / 5 + 36 / 25) (Wf 36) (36) (0) (1) (0) (0) = true := by
  apply L9_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n36_0
  · exact n36_1
  · exact n36_2
  · exact n36_3
  · exact n36_4

theorem n37 : L9 37 (Nat.factorial 37) (37 / 5 + 37 / 25) (Wf 37) (37) (0) (1) (0) (0) = true := by decide +kernel

theorem n38 : L9 38 (Nat.factorial 38) (38 / 5 + 38 / 25) (Wf 38) (38) (0) (1) (0) (0) = true := by decide +kernel

theorem n39 : L9 39 (Nat.factorial 39) (39 / 5 + 39 / 25) (Wf 39) (39) (0) (1) (0) (0) = true := by decide +kernel

theorem n40 : L9 40 (Nat.factorial 40) (40 / 5 + 40 / 25) (Wf 40) (40) (0) (1) (0) (0) = true := by decide +kernel

theorem n41 : L9 41 (Nat.factorial 41) (41 / 5 + 41 / 25) (Wf 41) (41) (0) (1) (0) (0) = true := by decide +kernel

theorem n42 : L9 42 (Nat.factorial 42) (42 / 5 + 42 / 25) (Wf 42) (42) (0) (1) (0) (0) = true := by decide +kernel

theorem n43 : L9 43 (Nat.factorial 43) (43 / 5 + 43 / 25) (Wf 43) (43) (0) (1) (0) (0) = true := by decide +kernel

theorem n44 : L9 44 (Nat.factorial 44) (44 / 5 + 44 / 25) (Wf 44) (44) (0) (1) (0) (0) = true := by decide +kernel

theorem n45_0_0_0_0_0_0 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 0) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 0) = true := by decide +kernel

theorem n45_0_0_0_0_0_1 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 1) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 1) = true := by decide +kernel

theorem n45_0_0_0_0_0_2 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 2) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 2) = true := by decide +kernel

theorem n45_0_0_0_0_0_3 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 3) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 3) = true := by decide +kernel

theorem n45_0_0_0_0_0_4 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 4) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 4) = true := by decide +kernel

theorem n45_0_0_0_0_0_5 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 5) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 5) = true := by decide +kernel

theorem n45_0_0_0_0_0_6 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 6) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 6) = true := by decide +kernel

theorem n45_0_0_0_0_0_7 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 7) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 7) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 7) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 7) = true := by decide +kernel

theorem n45_0_0_0_0_0_8 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 8) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 8) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 8) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 8) = true := by decide +kernel

theorem n45_0_0_0_0_0_9 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 9) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 9) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 9) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 9) = true := by decide +kernel

theorem n45_0_0_0_0_0_10 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 10) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 10) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 10) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 10) = true := by decide +kernel

theorem n45_0_0_0_0_0_11 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0 - 4 * 11) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0 + 2 * 11) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0 * 24 ^ 11) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0 + 16 * 11) = true := by decide +kernel

theorem n45_0_0_0_0_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0) (0 + 0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0) = true := by
  apply L4_intro
  intro c hc _
  have hc' : c ≤ 11 := by omega
  interval_cases c
  · exact n45_0_0_0_0_0_0
  · exact n45_0_0_0_0_0_1
  · exact n45_0_0_0_0_0_2
  · exact n45_0_0_0_0_0_3
  · exact n45_0_0_0_0_0_4
  · exact n45_0_0_0_0_0_5
  · exact n45_0_0_0_0_0_6
  · exact n45_0_0_0_0_0_7
  · exact n45_0_0_0_0_0_8
  · exact n45_0_0_0_0_0_9
  · exact n45_0_0_0_0_0_10
  · exact n45_0_0_0_0_0_11

theorem n45_0_0_0_0_1_0 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1 - 4 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1 * 24 ^ 0) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1 + 16 * 0) = true := by decide +kernel

theorem n45_0_0_0_0_1_1 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1 - 4 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1 * 24 ^ 1) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1 + 16 * 1) = true := by decide +kernel

theorem n45_0_0_0_0_1_2 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1 - 4 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1 * 24 ^ 2) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1 + 16 * 2) = true := by decide +kernel

theorem n45_0_0_0_0_1_3 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1 - 4 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1 * 24 ^ 3) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1 + 16 * 3) = true := by decide +kernel

theorem n45_0_0_0_0_1_4 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1 - 4 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1 * 24 ^ 4) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1 + 16 * 4) = true := by decide +kernel

theorem n45_0_0_0_0_1_5 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1 - 4 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1 + 2 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1 * 24 ^ 5) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1 + 16 * 5) = true := by decide +kernel

theorem n45_0_0_0_0_1_6 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1 - 4 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1 + 2 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1 * 24 ^ 6) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1 + 16 * 6) = true := by decide +kernel

theorem n45_0_0_0_0_1_7 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1 - 4 * 7) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1 + 2 * 7) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1 * 24 ^ 7) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1 + 16 * 7) = true := by decide +kernel

theorem n45_0_0_0_0_1_8 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1 - 4 * 8) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1 + 2 * 8) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1 * 24 ^ 8) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1 + 16 * 8) = true := by decide +kernel

theorem n45_0_0_0_0_1_9 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1 - 4 * 9) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1 + 2 * 9) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1 * 24 ^ 9) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1 + 16 * 9) = true := by decide +kernel

theorem n45_0_0_0_0_1_10 : L3 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1 - 4 * 10) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1 + 2 * 10) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1 * 24 ^ 10) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1 + 16 * 10) = true := by decide +kernel

theorem n45_0_0_0_0_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1) (0 + 0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1) = true := by
  apply L4_intro
  intro c hc _
  have hc' : c ≤ 10 := by omega
  interval_cases c
  · exact n45_0_0_0_0_1_0
  · exact n45_0_0_0_0_1_1
  · exact n45_0_0_0_0_1_2
  · exact n45_0_0_0_0_1_3
  · exact n45_0_0_0_0_1_4
  · exact n45_0_0_0_0_1_5
  · exact n45_0_0_0_0_1_6
  · exact n45_0_0_0_0_1_7
  · exact n45_0_0_0_0_1_8
  · exact n45_0_0_0_0_1_9
  · exact n45_0_0_0_0_1_10

theorem n45_0_0_0_0_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 2) (0 + 0 + 0 + 0 + 0 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 2) = true := by decide +kernel

theorem n45_0_0_0_0_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 3) (0 + 0 + 0 + 0 + 0 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 3) = true := by decide +kernel

theorem n45_0_0_0_0_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 4) (0 + 0 + 0 + 0 + 0 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 4) = true := by decide +kernel

theorem n45_0_0_0_0_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 5) (0 + 0 + 0 + 0 + 0 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 5) = true := by decide +kernel

theorem n45_0_0_0_0_6 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 6) (0 + 0 + 0 + 0 + 0 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 6) = true := by decide +kernel

theorem n45_0_0_0_0_7 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 7) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 7) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 7) (0 + 0 + 0 + 0 + 0 + 7) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 7) = true := by decide +kernel

theorem n45_0_0_0_0_8 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 8) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 8) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 8) (0 + 0 + 0 + 0 + 0 + 8) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 8) = true := by decide +kernel

theorem n45_0_0_0_0_9 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 9) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 9) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 9) (0 + 0 + 0 + 0 + 0 + 9) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 9) = true := by decide +kernel

theorem n45_0_0_0_0 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0) (0 + 0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 0) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 9 := by omega
  interval_cases c
  · exact n45_0_0_0_0_0
  · exact n45_0_0_0_0_1
  · exact n45_0_0_0_0_2
  · exact n45_0_0_0_0_3
  · exact n45_0_0_0_0_4
  · exact n45_0_0_0_0_5
  · exact n45_0_0_0_0_6
  · exact n45_0_0_0_0_7
  · exact n45_0_0_0_0_8
  · exact n45_0_0_0_0_9

theorem n45_0_0_0_1_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 0) (0 + 0 + 0 + 0 + 1 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 0) = true := by decide +kernel

theorem n45_0_0_0_1_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 1) (0 + 0 + 0 + 0 + 1 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 1) = true := by decide +kernel

theorem n45_0_0_0_1_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 2) (0 + 0 + 0 + 0 + 1 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 2) = true := by decide +kernel

theorem n45_0_0_0_1_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 3) (0 + 0 + 0 + 0 + 1 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 3) = true := by decide +kernel

theorem n45_0_0_0_1_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 4) (0 + 0 + 0 + 0 + 1 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 4) = true := by decide +kernel

theorem n45_0_0_0_1_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 5) (0 + 0 + 0 + 0 + 1 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 5) = true := by decide +kernel

theorem n45_0_0_0_1_6 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 6) (0 + 0 + 0 + 0 + 1 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 6) = true := by decide +kernel

theorem n45_0_0_0_1_7 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 7) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 7) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 7) (0 + 0 + 0 + 0 + 1 + 7) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 7) = true := by decide +kernel

theorem n45_0_0_0_1 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1) (0 + 0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 1) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 7 := by omega
  interval_cases c
  · exact n45_0_0_0_1_0
  · exact n45_0_0_0_1_1
  · exact n45_0_0_0_1_2
  · exact n45_0_0_0_1_3
  · exact n45_0_0_0_1_4
  · exact n45_0_0_0_1_5
  · exact n45_0_0_0_1_6
  · exact n45_0_0_0_1_7

theorem n45_0_0_0_2_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 2 - 5 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 2 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2 * 120 ^ 0) (0 + 0 + 0 + 0 + 2 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 2 + 25 * 0) = true := by decide +kernel

theorem n45_0_0_0_2_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 2 - 5 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 2 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2 * 120 ^ 1) (0 + 0 + 0 + 0 + 2 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 2 + 25 * 1) = true := by decide +kernel

theorem n45_0_0_0_2_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 2 - 5 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 2 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2 * 120 ^ 2) (0 + 0 + 0 + 0 + 2 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 2 + 25 * 2) = true := by decide +kernel

theorem n45_0_0_0_2_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 2 - 5 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 2 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2 * 120 ^ 3) (0 + 0 + 0 + 0 + 2 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 2 + 25 * 3) = true := by decide +kernel

theorem n45_0_0_0_2_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 2 - 5 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 2 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2 * 120 ^ 4) (0 + 0 + 0 + 0 + 2 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 2 + 25 * 4) = true := by decide +kernel

theorem n45_0_0_0_2_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 2 - 5 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 2 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2 * 120 ^ 5) (0 + 0 + 0 + 0 + 2 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 2 + 25 * 5) = true := by decide +kernel

theorem n45_0_0_0_2_6 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 2 - 5 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 2 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2 * 120 ^ 6) (0 + 0 + 0 + 0 + 2 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 2 + 25 * 6) = true := by decide +kernel

theorem n45_0_0_0_2 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2) (0 + 0 + 0 + 0 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 2) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n45_0_0_0_2_0
  · exact n45_0_0_0_2_1
  · exact n45_0_0_0_2_2
  · exact n45_0_0_0_2_3
  · exact n45_0_0_0_2_4
  · exact n45_0_0_0_2_5
  · exact n45_0_0_0_2_6

theorem n45_0_0_0_3 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 3) (0 + 0 + 0 + 0 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 3) = true := by decide +kernel

theorem n45_0_0_0_4 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 4) (0 + 0 + 0 + 0 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 4) = true := by decide +kernel

theorem n45_0_0_0_5 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 5) (0 + 0 + 0 + 0 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 5) = true := by decide +kernel

theorem n45_0_0_0_6 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 6) (0 + 0 + 0 + 0 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 6) = true := by decide +kernel

theorem n45_0_0_0_7 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0 - 6 * 7) (0 + 1 * 0 + 4 * 0 + 3 * 0 + 2 * 7) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 7) (0 + 0 + 0 + 0 + 7) (0 + 81 * 0 + 64 * 0 + 49 * 0 + 36 * 7) = true := by decide +kernel

theorem n45_0_0_0 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 0) (0 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 0) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 7 := by omega
  interval_cases c
  · exact n45_0_0_0_0
  · exact n45_0_0_0_1
  · exact n45_0_0_0_2
  · exact n45_0_0_0_3
  · exact n45_0_0_0_4
  · exact n45_0_0_0_5
  · exact n45_0_0_0_6
  · exact n45_0_0_0_7

theorem n45_0_0_1_0_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 0) (0 + 0 + 0 + 1 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 0) = true := by decide +kernel

theorem n45_0_0_1_0_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 1) (0 + 0 + 0 + 1 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 1) = true := by decide +kernel

theorem n45_0_0_1_0_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 2) (0 + 0 + 0 + 1 + 0 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 2) = true := by decide +kernel

theorem n45_0_0_1_0_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 3) (0 + 0 + 0 + 1 + 0 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 3) = true := by decide +kernel

theorem n45_0_0_1_0_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 4) (0 + 0 + 0 + 1 + 0 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 4) = true := by decide +kernel

theorem n45_0_0_1_0_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 5) (0 + 0 + 0 + 1 + 0 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 5) = true := by decide +kernel

theorem n45_0_0_1_0_6 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 6) (0 + 0 + 0 + 1 + 0 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 6) = true := by decide +kernel

theorem n45_0_0_1_0_7 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 7) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 7) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 7) (0 + 0 + 0 + 1 + 0 + 7) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 7) = true := by decide +kernel

theorem n45_0_0_1_0 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0) (0 + 0 + 0 + 1 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 0) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 7 := by omega
  interval_cases c
  · exact n45_0_0_1_0_0
  · exact n45_0_0_1_0_1
  · exact n45_0_0_1_0_2
  · exact n45_0_0_1_0_3
  · exact n45_0_0_1_0_4
  · exact n45_0_0_1_0_5
  · exact n45_0_0_1_0_6
  · exact n45_0_0_1_0_7

theorem n45_0_0_1_1_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 1 - 5 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 1 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 1 * 120 ^ 0) (0 + 0 + 0 + 1 + 1 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 1 + 25 * 0) = true := by decide +kernel

theorem n45_0_0_1_1_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 1 - 5 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 1 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 1 * 120 ^ 1) (0 + 0 + 0 + 1 + 1 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 1 + 25 * 1) = true := by decide +kernel

theorem n45_0_0_1_1_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 1 - 5 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 1 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 1 * 120 ^ 2) (0 + 0 + 0 + 1 + 1 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 1 + 25 * 2) = true := by decide +kernel

theorem n45_0_0_1_1_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 1 - 5 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 1 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 1 * 120 ^ 3) (0 + 0 + 0 + 1 + 1 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 1 + 25 * 3) = true := by decide +kernel

theorem n45_0_0_1_1_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 1 - 5 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 1 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 1 * 120 ^ 4) (0 + 0 + 0 + 1 + 1 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 1 + 25 * 4) = true := by decide +kernel

theorem n45_0_0_1_1_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 1 - 5 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 1 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 1 * 120 ^ 5) (0 + 0 + 0 + 1 + 1 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 1 + 25 * 5) = true := by decide +kernel

theorem n45_0_0_1_1_6 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 1 - 5 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 1 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 1 * 120 ^ 6) (0 + 0 + 0 + 1 + 1 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 1 + 25 * 6) = true := by decide +kernel

theorem n45_0_0_1_1 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 1) (0 + 0 + 0 + 1 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 1) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n45_0_0_1_1_0
  · exact n45_0_0_1_1_1
  · exact n45_0_0_1_1_2
  · exact n45_0_0_1_1_3
  · exact n45_0_0_1_1_4
  · exact n45_0_0_1_1_5
  · exact n45_0_0_1_1_6

theorem n45_0_0_1_2 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 2) (0 + 0 + 0 + 1 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 2) = true := by decide +kernel

theorem n45_0_0_1_3 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 3) (0 + 0 + 0 + 1 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 3) = true := by decide +kernel

theorem n45_0_0_1_4 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 4) (0 + 0 + 0 + 1 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 4) = true := by decide +kernel

theorem n45_0_0_1_5 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 5) (0 + 0 + 0 + 1 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 5) = true := by decide +kernel

theorem n45_0_0_1_6 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1 - 6 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 1 + 2 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 6) (0 + 0 + 0 + 1 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 1 + 36 * 6) = true := by decide +kernel

theorem n45_0_0_1 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 1) (0 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 1) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n45_0_0_1_0
  · exact n45_0_0_1_1
  · exact n45_0_0_1_2
  · exact n45_0_0_1_3
  · exact n45_0_0_1_4
  · exact n45_0_0_1_5
  · exact n45_0_0_1_6

theorem n45_0_0_2_0_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 0 - 5 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 0 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 0 * 120 ^ 0) (0 + 0 + 0 + 2 + 0 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 0 + 25 * 0) = true := by decide +kernel

theorem n45_0_0_2_0_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 0 - 5 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 0 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 0 * 120 ^ 1) (0 + 0 + 0 + 2 + 0 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 0 + 25 * 1) = true := by decide +kernel

theorem n45_0_0_2_0_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 0 - 5 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 0 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 0 * 120 ^ 2) (0 + 0 + 0 + 2 + 0 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 0 + 25 * 2) = true := by decide +kernel

theorem n45_0_0_2_0_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 0 - 5 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 0 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 0 * 120 ^ 3) (0 + 0 + 0 + 2 + 0 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 0 + 25 * 3) = true := by decide +kernel

theorem n45_0_0_2_0_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 0 - 5 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 0 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 0 * 120 ^ 4) (0 + 0 + 0 + 2 + 0 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 0 + 25 * 4) = true := by decide +kernel

theorem n45_0_0_2_0_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 0 - 5 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 0 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 0 * 120 ^ 5) (0 + 0 + 0 + 2 + 0 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 0 + 25 * 5) = true := by decide +kernel

theorem n45_0_0_2_0_6 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 0 - 5 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 0 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 0 * 120 ^ 6) (0 + 0 + 0 + 2 + 0 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 0 + 25 * 6) = true := by decide +kernel

theorem n45_0_0_2_0 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 0) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 0) (0 + 0 + 0 + 2 + 0) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 0) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n45_0_0_2_0_0
  · exact n45_0_0_2_0_1
  · exact n45_0_0_2_0_2
  · exact n45_0_0_2_0_3
  · exact n45_0_0_2_0_4
  · exact n45_0_0_2_0_5
  · exact n45_0_0_2_0_6

theorem n45_0_0_2_1 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 1) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 1) (0 + 0 + 0 + 2 + 1) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 1) = true := by decide +kernel

theorem n45_0_0_2_2 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 2) (0 + 0 + 0 + 2 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 2) = true := by decide +kernel

theorem n45_0_0_2_3 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 3) (0 + 0 + 0 + 2 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 3) = true := by decide +kernel

theorem n45_0_0_2_4 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 4) (0 + 0 + 0 + 2 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 4) = true := by decide +kernel

theorem n45_0_0_2_5 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2 - 6 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 2 + 2 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2 * 720 ^ 5) (0 + 0 + 0 + 2 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 2 + 36 * 5) = true := by decide +kernel

theorem n45_0_0_2 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 2) (0 + 1 * 0 + 4 * 0 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 2) (0 + 0 + 0 + 2) (0 + 81 * 0 + 64 * 0 + 49 * 2) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 5 := by omega
  interval_cases c
  · exact n45_0_0_2_0
  · exact n45_0_0_2_1
  · exact n45_0_0_2_2
  · exact n45_0_0_2_3
  · exact n45_0_0_2_4
  · exact n45_0_0_2_5

theorem n45_0_0_3 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 3) (0 + 1 * 0 + 4 * 0 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 3) (0 + 0 + 0 + 3) (0 + 81 * 0 + 64 * 0 + 49 * 3) = true := by decide +kernel

theorem n45_0_0_4 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 4) (0 + 1 * 0 + 4 * 0 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 4) (0 + 0 + 0 + 4) (0 + 81 * 0 + 64 * 0 + 49 * 4) = true := by decide +kernel

theorem n45_0_0_5 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 5) (0 + 1 * 0 + 4 * 0 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 5) (0 + 0 + 0 + 5) (0 + 81 * 0 + 64 * 0 + 49 * 5) = true := by decide +kernel

theorem n45_0_0_6 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0 - 7 * 6) (0 + 1 * 0 + 4 * 0 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 0 * 5040 ^ 6) (0 + 0 + 0 + 6) (0 + 81 * 0 + 64 * 0 + 49 * 6) = true := by decide +kernel

theorem n45_0_0 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 0) (0 + 1 * 0 + 4 * 0) (1 * 362880 ^ 0 * 40320 ^ 0) (0 + 0 + 0) (0 + 81 * 0 + 64 * 0) = true := by
  apply L7_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n45_0_0_0
  · exact n45_0_0_1
  · exact n45_0_0_2
  · exact n45_0_0_3
  · exact n45_0_0_4
  · exact n45_0_0_5
  · exact n45_0_0_6

theorem n45_0_1_0_0_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 0 - 5 * 0) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 0 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0) (0 + 0 + 1 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 0 + 25 * 0) = true := by decide +kernel

theorem n45_0_1_0_0_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 0 - 5 * 1) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 0 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1) (0 + 0 + 1 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 0 + 25 * 1) = true := by decide +kernel

theorem n45_0_1_0_0_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 0 - 5 * 2) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 0 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 2) (0 + 0 + 1 + 0 + 0 + 2) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 0 + 25 * 2) = true := by decide +kernel

theorem n45_0_1_0_0_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 0 - 5 * 3) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 0 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 3) (0 + 0 + 1 + 0 + 0 + 3) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 0 + 25 * 3) = true := by decide +kernel

theorem n45_0_1_0_0_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 0 - 5 * 4) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 0 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 4) (0 + 0 + 1 + 0 + 0 + 4) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 0 + 25 * 4) = true := by decide +kernel

theorem n45_0_1_0_0_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 0 - 5 * 5) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 0 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 5) (0 + 0 + 1 + 0 + 0 + 5) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 0 + 25 * 5) = true := by decide +kernel

theorem n45_0_1_0_0_6 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 0 - 5 * 6) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 0 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 6) (0 + 0 + 1 + 0 + 0 + 6) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 0 + 25 * 6) = true := by decide +kernel

theorem n45_0_1_0_0_7 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 0 - 5 * 7) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 0 + 3 * 7) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 7) (0 + 0 + 1 + 0 + 0 + 7) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 0 + 25 * 7) = true := by decide +kernel

theorem n45_0_1_0_0 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 0) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 0) (0 + 0 + 1 + 0 + 0) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 0) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 7 := by omega
  interval_cases c
  · exact n45_0_1_0_0_0
  · exact n45_0_1_0_0_1
  · exact n45_0_1_0_0_2
  · exact n45_0_1_0_0_3
  · exact n45_0_1_0_0_4
  · exact n45_0_1_0_0_5
  · exact n45_0_1_0_0_6
  · exact n45_0_1_0_0_7

theorem n45_0_1_0_1_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 1 - 5 * 0) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 1 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 0) (0 + 0 + 1 + 0 + 1 + 0) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 1 + 25 * 0) = true := by decide +kernel

theorem n45_0_1_0_1_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 1 - 5 * 1) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 1 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 1) (0 + 0 + 1 + 0 + 1 + 1) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 1 + 25 * 1) = true := by decide +kernel

theorem n45_0_1_0_1_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 1 - 5 * 2) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 1 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 2) (0 + 0 + 1 + 0 + 1 + 2) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 1 + 25 * 2) = true := by decide +kernel

theorem n45_0_1_0_1_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 1 - 5 * 3) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 1 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 3) (0 + 0 + 1 + 0 + 1 + 3) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 1 + 25 * 3) = true := by decide +kernel

theorem n45_0_1_0_1_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 1 - 5 * 4) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 1 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 4) (0 + 0 + 1 + 0 + 1 + 4) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 1 + 25 * 4) = true := by decide +kernel

theorem n45_0_1_0_1_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 1 - 5 * 5) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 1 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 5) (0 + 0 + 1 + 0 + 1 + 5) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 1 + 25 * 5) = true := by decide +kernel

theorem n45_0_1_0_1_6 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 1 - 5 * 6) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 1 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 6) (0 + 0 + 1 + 0 + 1 + 6) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 1 + 25 * 6) = true := by decide +kernel

theorem n45_0_1_0_1 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 1) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 1) (0 + 0 + 1 + 0 + 1) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 1) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n45_0_1_0_1_0
  · exact n45_0_1_0_1_1
  · exact n45_0_1_0_1_2
  · exact n45_0_1_0_1_3
  · exact n45_0_1_0_1_4
  · exact n45_0_1_0_1_5
  · exact n45_0_1_0_1_6

theorem n45_0_1_0_2 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 2) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 2) (0 + 0 + 1 + 0 + 2) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 2) = true := by decide +kernel

theorem n45_0_1_0_3 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 3) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 3) (0 + 0 + 1 + 0 + 3) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 3) = true := by decide +kernel

theorem n45_0_1_0_4 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 4) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 4) (0 + 0 + 1 + 0 + 4) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 4) = true := by decide +kernel

theorem n45_0_1_0_5 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 5) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 5) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 5) (0 + 0 + 1 + 0 + 5) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 5) = true := by decide +kernel

theorem n45_0_1_0_6 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0 - 6 * 6) (0 + 1 * 0 + 4 * 1 + 3 * 0 + 2 * 6) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 6) (0 + 0 + 1 + 0 + 6) (0 + 81 * 0 + 64 * 1 + 49 * 0 + 36 * 6) = true := by decide +kernel

theorem n45_0_1_0 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 0) (0 + 1 * 0 + 4 * 1 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 0) (0 + 0 + 1 + 0) (0 + 81 * 0 + 64 * 1 + 49 * 0) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n45_0_1_0_0
  · exact n45_0_1_0_1
  · exact n45_0_1_0_2
  · exact n45_0_1_0_3
  · exact n45_0_1_0_4
  · exact n45_0_1_0_5
  · exact n45_0_1_0_6

theorem n45_0_1_1_0_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 0 - 5 * 0) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 0 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 0) (0 + 0 + 1 + 1 + 0 + 0) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 0 + 25 * 0) = true := by decide +kernel

theorem n45_0_1_1_0_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 0 - 5 * 1) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 0 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 1) (0 + 0 + 1 + 1 + 0 + 1) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 0 + 25 * 1) = true := by decide +kernel

theorem n45_0_1_1_0_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 0 - 5 * 2) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 0 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 2) (0 + 0 + 1 + 1 + 0 + 2) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 0 + 25 * 2) = true := by decide +kernel

theorem n45_0_1_1_0_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 0 - 5 * 3) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 0 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 3) (0 + 0 + 1 + 1 + 0 + 3) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 0 + 25 * 3) = true := by decide +kernel

theorem n45_0_1_1_0_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 0 - 5 * 4) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 0 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 4) (0 + 0 + 1 + 1 + 0 + 4) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 0 + 25 * 4) = true := by decide +kernel

theorem n45_0_1_1_0_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 0 - 5 * 5) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 0 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 5) (0 + 0 + 1 + 1 + 0 + 5) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 0 + 25 * 5) = true := by decide +kernel

theorem n45_0_1_1_0_6 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 0 - 5 * 6) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 0 + 3 * 6) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 6) (0 + 0 + 1 + 1 + 0 + 6) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 0 + 25 * 6) = true := by decide +kernel

theorem n45_0_1_1_0 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 0) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 0) (0 + 0 + 1 + 1 + 0) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 0) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n45_0_1_1_0_0
  · exact n45_0_1_1_0_1
  · exact n45_0_1_1_0_2
  · exact n45_0_1_1_0_3
  · exact n45_0_1_1_0_4
  · exact n45_0_1_1_0_5
  · exact n45_0_1_1_0_6

theorem n45_0_1_1_1 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 1) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 1) (0 + 0 + 1 + 1 + 1) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 1) = true := by decide +kernel

theorem n45_0_1_1_2 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 2) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 2) (0 + 0 + 1 + 1 + 2) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 2) = true := by decide +kernel

theorem n45_0_1_1_3 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 3) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 3) (0 + 0 + 1 + 1 + 3) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 3) = true := by decide +kernel

theorem n45_0_1_1_4 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 4) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 4) (0 + 0 + 1 + 1 + 4) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 4) = true := by decide +kernel

theorem n45_0_1_1_5 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1 - 6 * 5) (0 + 1 * 0 + 4 * 1 + 3 * 1 + 2 * 5) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1 * 720 ^ 5) (0 + 0 + 1 + 1 + 5) (0 + 81 * 0 + 64 * 1 + 49 * 1 + 36 * 5) = true := by decide +kernel

theorem n45_0_1_1 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 1) (0 + 1 * 0 + 4 * 1 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 1) (0 + 0 + 1 + 1) (0 + 81 * 0 + 64 * 1 + 49 * 1) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 5 := by omega
  interval_cases c
  · exact n45_0_1_1_0
  · exact n45_0_1_1_1
  · exact n45_0_1_1_2
  · exact n45_0_1_1_3
  · exact n45_0_1_1_4
  · exact n45_0_1_1_5

theorem n45_0_1_2 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 2) (0 + 1 * 0 + 4 * 1 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 2) (0 + 0 + 1 + 2) (0 + 81 * 0 + 64 * 1 + 49 * 2) = true := by decide +kernel

theorem n45_0_1_3 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 3) (0 + 1 * 0 + 4 * 1 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 3) (0 + 0 + 1 + 3) (0 + 81 * 0 + 64 * 1 + 49 * 3) = true := by decide +kernel

theorem n45_0_1_4 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 4) (0 + 1 * 0 + 4 * 1 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 4) (0 + 0 + 1 + 4) (0 + 81 * 0 + 64 * 1 + 49 * 4) = true := by decide +kernel

theorem n45_0_1_5 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1 - 7 * 5) (0 + 1 * 0 + 4 * 1 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 1 * 5040 ^ 5) (0 + 0 + 1 + 5) (0 + 81 * 0 + 64 * 1 + 49 * 5) = true := by decide +kernel

theorem n45_0_1 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 1) (0 + 1 * 0 + 4 * 1) (1 * 362880 ^ 0 * 40320 ^ 1) (0 + 0 + 1) (0 + 81 * 0 + 64 * 1) = true := by
  apply L7_intro
  intro c hc _
  have hc' : c ≤ 5 := by omega
  interval_cases c
  · exact n45_0_1_0
  · exact n45_0_1_1
  · exact n45_0_1_2
  · exact n45_0_1_3
  · exact n45_0_1_4
  · exact n45_0_1_5

theorem n45_0_2_0_0_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0 - 6 * 0 - 5 * 0) (0 + 1 * 0 + 4 * 2 + 3 * 0 + 2 * 0 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0) (0 + 0 + 2 + 0 + 0 + 0) (0 + 81 * 0 + 64 * 2 + 49 * 0 + 36 * 0 + 25 * 0) = true := by decide +kernel

theorem n45_0_2_0_0_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0 - 6 * 0 - 5 * 1) (0 + 1 * 0 + 4 * 2 + 3 * 0 + 2 * 0 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1) (0 + 0 + 2 + 0 + 0 + 1) (0 + 81 * 0 + 64 * 2 + 49 * 0 + 36 * 0 + 25 * 1) = true := by decide +kernel

theorem n45_0_2_0_0_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0 - 6 * 0 - 5 * 2) (0 + 1 * 0 + 4 * 2 + 3 * 0 + 2 * 0 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 2) (0 + 0 + 2 + 0 + 0 + 2) (0 + 81 * 0 + 64 * 2 + 49 * 0 + 36 * 0 + 25 * 2) = true := by decide +kernel

theorem n45_0_2_0_0_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0 - 6 * 0 - 5 * 3) (0 + 1 * 0 + 4 * 2 + 3 * 0 + 2 * 0 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 3) (0 + 0 + 2 + 0 + 0 + 3) (0 + 81 * 0 + 64 * 2 + 49 * 0 + 36 * 0 + 25 * 3) = true := by decide +kernel

theorem n45_0_2_0_0_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0 - 6 * 0 - 5 * 4) (0 + 1 * 0 + 4 * 2 + 3 * 0 + 2 * 0 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 4) (0 + 0 + 2 + 0 + 0 + 4) (0 + 81 * 0 + 64 * 2 + 49 * 0 + 36 * 0 + 25 * 4) = true := by decide +kernel

theorem n45_0_2_0_0_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0 - 6 * 0 - 5 * 5) (0 + 1 * 0 + 4 * 2 + 3 * 0 + 2 * 0 + 3 * 5) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 5) (0 + 0 + 2 + 0 + 0 + 5) (0 + 81 * 0 + 64 * 2 + 49 * 0 + 36 * 0 + 25 * 5) = true := by decide +kernel

theorem n45_0_2_0_0 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0 - 6 * 0) (0 + 1 * 0 + 4 * 2 + 3 * 0 + 2 * 0) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0 * 720 ^ 0) (0 + 0 + 2 + 0 + 0) (0 + 81 * 0 + 64 * 2 + 49 * 0 + 36 * 0) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 5 := by omega
  interval_cases c
  · exact n45_0_2_0_0_0
  · exact n45_0_2_0_0_1
  · exact n45_0_2_0_0_2
  · exact n45_0_2_0_0_3
  · exact n45_0_2_0_0_4
  · exact n45_0_2_0_0_5

theorem n45_0_2_0_1 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0 - 6 * 1) (0 + 1 * 0 + 4 * 2 + 3 * 0 + 2 * 1) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0 * 720 ^ 1) (0 + 0 + 2 + 0 + 1) (0 + 81 * 0 + 64 * 2 + 49 * 0 + 36 * 1) = true := by decide +kernel

theorem n45_0_2_0_2 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0 - 6 * 2) (0 + 1 * 0 + 4 * 2 + 3 * 0 + 2 * 2) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0 * 720 ^ 2) (0 + 0 + 2 + 0 + 2) (0 + 81 * 0 + 64 * 2 + 49 * 0 + 36 * 2) = true := by decide +kernel

theorem n45_0_2_0_3 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0 - 6 * 3) (0 + 1 * 0 + 4 * 2 + 3 * 0 + 2 * 3) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0 * 720 ^ 3) (0 + 0 + 2 + 0 + 3) (0 + 81 * 0 + 64 * 2 + 49 * 0 + 36 * 3) = true := by decide +kernel

theorem n45_0_2_0_4 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0 - 6 * 4) (0 + 1 * 0 + 4 * 2 + 3 * 0 + 2 * 4) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0 * 720 ^ 4) (0 + 0 + 2 + 0 + 4) (0 + 81 * 0 + 64 * 2 + 49 * 0 + 36 * 4) = true := by decide +kernel

theorem n45_0_2_0 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 0) (0 + 1 * 0 + 4 * 2 + 3 * 0) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 0) (0 + 0 + 2 + 0) (0 + 81 * 0 + 64 * 2 + 49 * 0) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n45_0_2_0_0
  · exact n45_0_2_0_1
  · exact n45_0_2_0_2
  · exact n45_0_2_0_3
  · exact n45_0_2_0_4

theorem n45_0_2_1 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 1) (0 + 1 * 0 + 4 * 2 + 3 * 1) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 1) (0 + 0 + 2 + 1) (0 + 81 * 0 + 64 * 2 + 49 * 1) = true := by decide +kernel

theorem n45_0_2_2 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 2) (0 + 1 * 0 + 4 * 2 + 3 * 2) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 2) (0 + 0 + 2 + 2) (0 + 81 * 0 + 64 * 2 + 49 * 2) = true := by decide +kernel

theorem n45_0_2_3 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 3) (0 + 1 * 0 + 4 * 2 + 3 * 3) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 3) (0 + 0 + 2 + 3) (0 + 81 * 0 + 64 * 2 + 49 * 3) = true := by decide +kernel

theorem n45_0_2_4 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2 - 7 * 4) (0 + 1 * 0 + 4 * 2 + 3 * 4) (1 * 362880 ^ 0 * 40320 ^ 2 * 5040 ^ 4) (0 + 0 + 2 + 4) (0 + 81 * 0 + 64 * 2 + 49 * 4) = true := by decide +kernel

theorem n45_0_2 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 2) (0 + 1 * 0 + 4 * 2) (1 * 362880 ^ 0 * 40320 ^ 2) (0 + 0 + 2) (0 + 81 * 0 + 64 * 2) = true := by
  apply L7_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n45_0_2_0
  · exact n45_0_2_1
  · exact n45_0_2_2
  · exact n45_0_2_3
  · exact n45_0_2_4

theorem n45_0_3 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 3) (0 + 1 * 0 + 4 * 3) (1 * 362880 ^ 0 * 40320 ^ 3) (0 + 0 + 3) (0 + 81 * 0 + 64 * 3) = true := by decide +kernel

theorem n45_0_4 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 4) (0 + 1 * 0 + 4 * 4) (1 * 362880 ^ 0 * 40320 ^ 4) (0 + 0 + 4) (0 + 81 * 0 + 64 * 4) = true := by decide +kernel

theorem n45_0_5 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0 - 8 * 5) (0 + 1 * 0 + 4 * 5) (1 * 362880 ^ 0 * 40320 ^ 5) (0 + 0 + 5) (0 + 81 * 0 + 64 * 5) = true := by decide +kernel

theorem n45_0 : L8 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 0) (0 + 1 * 0) (1 * 362880 ^ 0) (0 + 0) (0 + 81 * 0) = true := by
  apply L8_intro
  intro c hc _
  have hc' : c ≤ 5 := by omega
  interval_cases c
  · exact n45_0_0
  · exact n45_0_1
  · exact n45_0_2
  · exact n45_0_3
  · exact n45_0_4
  · exact n45_0_5

theorem n45_1_0_0_0_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 0) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 0) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 0) (0 + 1 + 0 + 0 + 0 + 0) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 0) = true := by decide +kernel

theorem n45_1_0_0_0_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 1) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 1) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 1) (0 + 1 + 0 + 0 + 0 + 1) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 1) = true := by decide +kernel

theorem n45_1_0_0_0_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 2) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 2) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 2) (0 + 1 + 0 + 0 + 0 + 2) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 2) = true := by decide +kernel

theorem n45_1_0_0_0_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 3) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 3) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 3) (0 + 1 + 0 + 0 + 0 + 3) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 3) = true := by decide +kernel

theorem n45_1_0_0_0_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 4) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 4) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 4) (0 + 1 + 0 + 0 + 0 + 4) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 4) = true := by decide +kernel

theorem n45_1_0_0_0_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 5) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 5) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 5) (0 + 1 + 0 + 0 + 0 + 5) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 5) = true := by decide +kernel

theorem n45_1_0_0_0_6 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 6) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 6) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 6) (0 + 1 + 0 + 0 + 0 + 6) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 6) = true := by decide +kernel

theorem n45_1_0_0_0_7 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 0 - 5 * 7) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 0 + 3 * 7) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0 * 120 ^ 7) (0 + 1 + 0 + 0 + 0 + 7) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 0 + 25 * 7) = true := by decide +kernel

theorem n45_1_0_0_0 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 0) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 0) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0) (0 + 1 + 0 + 0 + 0) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 0) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 7 := by omega
  interval_cases c
  · exact n45_1_0_0_0_0
  · exact n45_1_0_0_0_1
  · exact n45_1_0_0_0_2
  · exact n45_1_0_0_0_3
  · exact n45_1_0_0_0_4
  · exact n45_1_0_0_0_5
  · exact n45_1_0_0_0_6
  · exact n45_1_0_0_0_7

theorem n45_1_0_0_1_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 0) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 0) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 0) (0 + 1 + 0 + 0 + 1 + 0) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 0) = true := by decide +kernel

theorem n45_1_0_0_1_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 1) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 1) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 1) (0 + 1 + 0 + 0 + 1 + 1) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 1) = true := by decide +kernel

theorem n45_1_0_0_1_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 2) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 2) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 2) (0 + 1 + 0 + 0 + 1 + 2) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 2) = true := by decide +kernel

theorem n45_1_0_0_1_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 3) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 3) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 3) (0 + 1 + 0 + 0 + 1 + 3) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 3) = true := by decide +kernel

theorem n45_1_0_0_1_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 4) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 4) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 4) (0 + 1 + 0 + 0 + 1 + 4) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 4) = true := by decide +kernel

theorem n45_1_0_0_1_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 5) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 5) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 5) (0 + 1 + 0 + 0 + 1 + 5) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 5) = true := by decide +kernel

theorem n45_1_0_0_1_6 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 1 - 5 * 6) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 1 + 3 * 6) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1 * 120 ^ 6) (0 + 1 + 0 + 0 + 1 + 6) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 1 + 25 * 6) = true := by decide +kernel

theorem n45_1_0_0_1 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 1) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 1) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1) (0 + 1 + 0 + 0 + 1) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 1) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n45_1_0_0_1_0
  · exact n45_1_0_0_1_1
  · exact n45_1_0_0_1_2
  · exact n45_1_0_0_1_3
  · exact n45_1_0_0_1_4
  · exact n45_1_0_0_1_5
  · exact n45_1_0_0_1_6

theorem n45_1_0_0_2 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 2) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 2) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2) (0 + 1 + 0 + 0 + 2) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 2) = true := by decide +kernel

theorem n45_1_0_0_3 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 3) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 3) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 3) (0 + 1 + 0 + 0 + 3) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 3) = true := by decide +kernel

theorem n45_1_0_0_4 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 4) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 4) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 4) (0 + 1 + 0 + 0 + 4) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 4) = true := by decide +kernel

theorem n45_1_0_0_5 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 5) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 5) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 5) (0 + 1 + 0 + 0 + 5) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 5) = true := by decide +kernel

theorem n45_1_0_0_6 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0 - 6 * 6) (0 + 1 * 1 + 4 * 0 + 3 * 0 + 2 * 6) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 6) (0 + 1 + 0 + 0 + 6) (0 + 81 * 1 + 64 * 0 + 49 * 0 + 36 * 6) = true := by decide +kernel

theorem n45_1_0_0 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 0) (0 + 1 * 1 + 4 * 0 + 3 * 0) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 0) (0 + 1 + 0 + 0) (0 + 81 * 1 + 64 * 0 + 49 * 0) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 6 := by omega
  interval_cases c
  · exact n45_1_0_0_0
  · exact n45_1_0_0_1
  · exact n45_1_0_0_2
  · exact n45_1_0_0_3
  · exact n45_1_0_0_4
  · exact n45_1_0_0_5
  · exact n45_1_0_0_6

theorem n45_1_0_1_0_0 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 0) (0 + 1 * 1 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 0) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 0) (0 + 1 + 0 + 1 + 0 + 0) (0 + 81 * 1 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 0) = true := by decide +kernel

theorem n45_1_0_1_0_1 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 1) (0 + 1 * 1 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 1) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 1) (0 + 1 + 0 + 1 + 0 + 1) (0 + 81 * 1 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 1) = true := by decide +kernel

theorem n45_1_0_1_0_2 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 2) (0 + 1 * 1 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 2) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 2) (0 + 1 + 0 + 1 + 0 + 2) (0 + 81 * 1 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 2) = true := by decide +kernel

theorem n45_1_0_1_0_3 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 3) (0 + 1 * 1 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 3) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 3) (0 + 1 + 0 + 1 + 0 + 3) (0 + 81 * 1 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 3) = true := by decide +kernel

theorem n45_1_0_1_0_4 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 4) (0 + 1 * 1 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 4) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 4) (0 + 1 + 0 + 1 + 0 + 4) (0 + 81 * 1 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 4) = true := by decide +kernel

theorem n45_1_0_1_0_5 : L4 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1 - 6 * 0 - 5 * 5) (0 + 1 * 1 + 4 * 0 + 3 * 1 + 2 * 0 + 3 * 5) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0 * 120 ^ 5) (0 + 1 + 0 + 1 + 0 + 5) (0 + 81 * 1 + 64 * 0 + 49 * 1 + 36 * 0 + 25 * 5) = true := by decide +kernel

theorem n45_1_0_1_0 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1 - 6 * 0) (0 + 1 * 1 + 4 * 0 + 3 * 1 + 2 * 0) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 0) (0 + 1 + 0 + 1 + 0) (0 + 81 * 1 + 64 * 0 + 49 * 1 + 36 * 0) = true := by
  apply L5_intro
  intro c hc _
  have hc' : c ≤ 5 := by omega
  interval_cases c
  · exact n45_1_0_1_0_0
  · exact n45_1_0_1_0_1
  · exact n45_1_0_1_0_2
  · exact n45_1_0_1_0_3
  · exact n45_1_0_1_0_4
  · exact n45_1_0_1_0_5

theorem n45_1_0_1_1 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1 - 6 * 1) (0 + 1 * 1 + 4 * 0 + 3 * 1 + 2 * 1) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 1) (0 + 1 + 0 + 1 + 1) (0 + 81 * 1 + 64 * 0 + 49 * 1 + 36 * 1) = true := by decide +kernel

theorem n45_1_0_1_2 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1 - 6 * 2) (0 + 1 * 1 + 4 * 0 + 3 * 1 + 2 * 2) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 2) (0 + 1 + 0 + 1 + 2) (0 + 81 * 1 + 64 * 0 + 49 * 1 + 36 * 2) = true := by decide +kernel

theorem n45_1_0_1_3 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1 - 6 * 3) (0 + 1 * 1 + 4 * 0 + 3 * 1 + 2 * 3) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 3) (0 + 1 + 0 + 1 + 3) (0 + 81 * 1 + 64 * 0 + 49 * 1 + 36 * 3) = true := by decide +kernel

theorem n45_1_0_1_4 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1 - 6 * 4) (0 + 1 * 1 + 4 * 0 + 3 * 1 + 2 * 4) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1 * 720 ^ 4) (0 + 1 + 0 + 1 + 4) (0 + 81 * 1 + 64 * 0 + 49 * 1 + 36 * 4) = true := by decide +kernel

theorem n45_1_0_1 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 1) (0 + 1 * 1 + 4 * 0 + 3 * 1) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 1) (0 + 1 + 0 + 1) (0 + 81 * 1 + 64 * 0 + 49 * 1) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n45_1_0_1_0
  · exact n45_1_0_1_1
  · exact n45_1_0_1_2
  · exact n45_1_0_1_3
  · exact n45_1_0_1_4

theorem n45_1_0_2 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 2) (0 + 1 * 1 + 4 * 0 + 3 * 2) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 2) (0 + 1 + 0 + 2) (0 + 81 * 1 + 64 * 0 + 49 * 2) = true := by decide +kernel

theorem n45_1_0_3 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 3) (0 + 1 * 1 + 4 * 0 + 3 * 3) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 3) (0 + 1 + 0 + 3) (0 + 81 * 1 + 64 * 0 + 49 * 3) = true := by decide +kernel

theorem n45_1_0_4 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 4) (0 + 1 * 1 + 4 * 0 + 3 * 4) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 4) (0 + 1 + 0 + 4) (0 + 81 * 1 + 64 * 0 + 49 * 4) = true := by decide +kernel

theorem n45_1_0_5 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0 - 7 * 5) (0 + 1 * 1 + 4 * 0 + 3 * 5) (1 * 362880 ^ 1 * 40320 ^ 0 * 5040 ^ 5) (0 + 1 + 0 + 5) (0 + 81 * 1 + 64 * 0 + 49 * 5) = true := by decide +kernel

theorem n45_1_0 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 0) (0 + 1 * 1 + 4 * 0) (1 * 362880 ^ 1 * 40320 ^ 0) (0 + 1 + 0) (0 + 81 * 1 + 64 * 0) = true := by
  apply L7_intro
  intro c hc _
  have hc' : c ≤ 5 := by omega
  interval_cases c
  · exact n45_1_0_0
  · exact n45_1_0_1
  · exact n45_1_0_2
  · exact n45_1_0_3
  · exact n45_1_0_4
  · exact n45_1_0_5

theorem n45_1_1_0_0 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 1 - 7 * 0 - 6 * 0) (0 + 1 * 1 + 4 * 1 + 3 * 0 + 2 * 0) (1 * 362880 ^ 1 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 0) (0 + 1 + 1 + 0 + 0) (0 + 81 * 1 + 64 * 1 + 49 * 0 + 36 * 0) = true := by decide +kernel

theorem n45_1_1_0_1 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 1 - 7 * 0 - 6 * 1) (0 + 1 * 1 + 4 * 1 + 3 * 0 + 2 * 1) (1 * 362880 ^ 1 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 1) (0 + 1 + 1 + 0 + 1) (0 + 81 * 1 + 64 * 1 + 49 * 0 + 36 * 1) = true := by decide +kernel

theorem n45_1_1_0_2 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 1 - 7 * 0 - 6 * 2) (0 + 1 * 1 + 4 * 1 + 3 * 0 + 2 * 2) (1 * 362880 ^ 1 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 2) (0 + 1 + 1 + 0 + 2) (0 + 81 * 1 + 64 * 1 + 49 * 0 + 36 * 2) = true := by decide +kernel

theorem n45_1_1_0_3 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 1 - 7 * 0 - 6 * 3) (0 + 1 * 1 + 4 * 1 + 3 * 0 + 2 * 3) (1 * 362880 ^ 1 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 3) (0 + 1 + 1 + 0 + 3) (0 + 81 * 1 + 64 * 1 + 49 * 0 + 36 * 3) = true := by decide +kernel

theorem n45_1_1_0_4 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 1 - 7 * 0 - 6 * 4) (0 + 1 * 1 + 4 * 1 + 3 * 0 + 2 * 4) (1 * 362880 ^ 1 * 40320 ^ 1 * 5040 ^ 0 * 720 ^ 4) (0 + 1 + 1 + 0 + 4) (0 + 81 * 1 + 64 * 1 + 49 * 0 + 36 * 4) = true := by decide +kernel

theorem n45_1_1_0 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 1 - 7 * 0) (0 + 1 * 1 + 4 * 1 + 3 * 0) (1 * 362880 ^ 1 * 40320 ^ 1 * 5040 ^ 0) (0 + 1 + 1 + 0) (0 + 81 * 1 + 64 * 1 + 49 * 0) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n45_1_1_0_0
  · exact n45_1_1_0_1
  · exact n45_1_1_0_2
  · exact n45_1_1_0_3
  · exact n45_1_1_0_4

theorem n45_1_1_1 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 1 - 7 * 1) (0 + 1 * 1 + 4 * 1 + 3 * 1) (1 * 362880 ^ 1 * 40320 ^ 1 * 5040 ^ 1) (0 + 1 + 1 + 1) (0 + 81 * 1 + 64 * 1 + 49 * 1) = true := by decide +kernel

theorem n45_1_1_2 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 1 - 7 * 2) (0 + 1 * 1 + 4 * 1 + 3 * 2) (1 * 362880 ^ 1 * 40320 ^ 1 * 5040 ^ 2) (0 + 1 + 1 + 2) (0 + 81 * 1 + 64 * 1 + 49 * 2) = true := by decide +kernel

theorem n45_1_1_3 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 1 - 7 * 3) (0 + 1 * 1 + 4 * 1 + 3 * 3) (1 * 362880 ^ 1 * 40320 ^ 1 * 5040 ^ 3) (0 + 1 + 1 + 3) (0 + 81 * 1 + 64 * 1 + 49 * 3) = true := by decide +kernel

theorem n45_1_1_4 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 1 - 7 * 4) (0 + 1 * 1 + 4 * 1 + 3 * 4) (1 * 362880 ^ 1 * 40320 ^ 1 * 5040 ^ 4) (0 + 1 + 1 + 4) (0 + 81 * 1 + 64 * 1 + 49 * 4) = true := by decide +kernel

theorem n45_1_1 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 1) (0 + 1 * 1 + 4 * 1) (1 * 362880 ^ 1 * 40320 ^ 1) (0 + 1 + 1) (0 + 81 * 1 + 64 * 1) = true := by
  apply L7_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n45_1_1_0
  · exact n45_1_1_1
  · exact n45_1_1_2
  · exact n45_1_1_3
  · exact n45_1_1_4

theorem n45_1_2 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 2) (0 + 1 * 1 + 4 * 2) (1 * 362880 ^ 1 * 40320 ^ 2) (0 + 1 + 2) (0 + 81 * 1 + 64 * 2) = true := by decide +kernel

theorem n45_1_3 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 3) (0 + 1 * 1 + 4 * 3) (1 * 362880 ^ 1 * 40320 ^ 3) (0 + 1 + 3) (0 + 81 * 1 + 64 * 3) = true := by decide +kernel

theorem n45_1_4 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1 - 8 * 4) (0 + 1 * 1 + 4 * 4) (1 * 362880 ^ 1 * 40320 ^ 4) (0 + 1 + 4) (0 + 81 * 1 + 64 * 4) = true := by decide +kernel

theorem n45_1 : L8 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 1) (0 + 1 * 1) (1 * 362880 ^ 1) (0 + 1) (0 + 81 * 1) = true := by
  apply L8_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n45_1_0
  · exact n45_1_1
  · exact n45_1_2
  · exact n45_1_3
  · exact n45_1_4

theorem n45_2_0_0_0 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 0 - 7 * 0 - 6 * 0) (0 + 1 * 2 + 4 * 0 + 3 * 0 + 2 * 0) (1 * 362880 ^ 2 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 0) (0 + 2 + 0 + 0 + 0) (0 + 81 * 2 + 64 * 0 + 49 * 0 + 36 * 0) = true := by decide +kernel

theorem n45_2_0_0_1 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 0 - 7 * 0 - 6 * 1) (0 + 1 * 2 + 4 * 0 + 3 * 0 + 2 * 1) (1 * 362880 ^ 2 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 1) (0 + 2 + 0 + 0 + 1) (0 + 81 * 2 + 64 * 0 + 49 * 0 + 36 * 1) = true := by decide +kernel

theorem n45_2_0_0_2 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 0 - 7 * 0 - 6 * 2) (0 + 1 * 2 + 4 * 0 + 3 * 0 + 2 * 2) (1 * 362880 ^ 2 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 2) (0 + 2 + 0 + 0 + 2) (0 + 81 * 2 + 64 * 0 + 49 * 0 + 36 * 2) = true := by decide +kernel

theorem n45_2_0_0_3 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 0 - 7 * 0 - 6 * 3) (0 + 1 * 2 + 4 * 0 + 3 * 0 + 2 * 3) (1 * 362880 ^ 2 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 3) (0 + 2 + 0 + 0 + 3) (0 + 81 * 2 + 64 * 0 + 49 * 0 + 36 * 3) = true := by decide +kernel

theorem n45_2_0_0_4 : L5 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 0 - 7 * 0 - 6 * 4) (0 + 1 * 2 + 4 * 0 + 3 * 0 + 2 * 4) (1 * 362880 ^ 2 * 40320 ^ 0 * 5040 ^ 0 * 720 ^ 4) (0 + 2 + 0 + 0 + 4) (0 + 81 * 2 + 64 * 0 + 49 * 0 + 36 * 4) = true := by decide +kernel

theorem n45_2_0_0 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 0 - 7 * 0) (0 + 1 * 2 + 4 * 0 + 3 * 0) (1 * 362880 ^ 2 * 40320 ^ 0 * 5040 ^ 0) (0 + 2 + 0 + 0) (0 + 81 * 2 + 64 * 0 + 49 * 0) = true := by
  apply L6_intro
  intro c hc _
  have hc' : c ≤ 4 := by omega
  interval_cases c
  · exact n45_2_0_0_0
  · exact n45_2_0_0_1
  · exact n45_2_0_0_2
  · exact n45_2_0_0_3
  · exact n45_2_0_0_4

theorem n45_2_0_1 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 0 - 7 * 1) (0 + 1 * 2 + 4 * 0 + 3 * 1) (1 * 362880 ^ 2 * 40320 ^ 0 * 5040 ^ 1) (0 + 2 + 0 + 1) (0 + 81 * 2 + 64 * 0 + 49 * 1) = true := by decide +kernel

theorem n45_2_0_2 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 0 - 7 * 2) (0 + 1 * 2 + 4 * 0 + 3 * 2) (1 * 362880 ^ 2 * 40320 ^ 0 * 5040 ^ 2) (0 + 2 + 0 + 2) (0 + 81 * 2 + 64 * 0 + 49 * 2) = true := by decide +kernel

theorem n45_2_0_3 : L6 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 0 - 7 * 3) (0 + 1 * 2 + 4 * 0 + 3 * 3) (1 * 362880 ^ 2 * 40320 ^ 0 * 5040 ^ 3) (0 + 2 + 0 + 3) (0 + 81 * 2 + 64 * 0 + 49 * 3) = true := by decide +kernel

theorem n45_2_0 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 0) (0 + 1 * 2 + 4 * 0) (1 * 362880 ^ 2 * 40320 ^ 0) (0 + 2 + 0) (0 + 81 * 2 + 64 * 0) = true := by
  apply L7_intro
  intro c hc _
  have hc' : c ≤ 3 := by omega
  interval_cases c
  · exact n45_2_0_0
  · exact n45_2_0_1
  · exact n45_2_0_2
  · exact n45_2_0_3

theorem n45_2_1 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 1) (0 + 1 * 2 + 4 * 1) (1 * 362880 ^ 2 * 40320 ^ 1) (0 + 2 + 1) (0 + 81 * 2 + 64 * 1) = true := by decide +kernel

theorem n45_2_2 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 2) (0 + 1 * 2 + 4 * 2) (1 * 362880 ^ 2 * 40320 ^ 2) (0 + 2 + 2) (0 + 81 * 2 + 64 * 2) = true := by decide +kernel

theorem n45_2_3 : L7 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2 - 8 * 3) (0 + 1 * 2 + 4 * 3) (1 * 362880 ^ 2 * 40320 ^ 3) (0 + 2 + 3) (0 + 81 * 2 + 64 * 3) = true := by decide +kernel

theorem n45_2 : L8 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 2) (0 + 1 * 2) (1 * 362880 ^ 2) (0 + 2) (0 + 81 * 2) = true := by
  apply L8_intro
  intro c hc _
  have hc' : c ≤ 3 := by omega
  interval_cases c
  · exact n45_2_0
  · exact n45_2_1
  · exact n45_2_2
  · exact n45_2_3

theorem n45_3 : L8 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 3) (0 + 1 * 3) (1 * 362880 ^ 3) (0 + 3) (0 + 81 * 3) = true := by decide +kernel

theorem n45_4 : L8 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 4) (0 + 1 * 4) (1 * 362880 ^ 4) (0 + 4) (0 + 81 * 4) = true := by decide +kernel

theorem n45_5 : L8 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45 - 9 * 5) (0 + 1 * 5) (1 * 362880 ^ 5) (0 + 5) (0 + 81 * 5) = true := by decide +kernel

theorem n45 : L9 45 (Nat.factorial 45) (45 / 5 + 45 / 25) (Wf 45) (45) (0) (1) (0) (0) = true := by
  apply L9_intro
  intro c hc _
  have hc' : c ≤ 5 := by omega
  interval_cases c
  · exact n45_0
  · exact n45_1
  · exact n45_2
  · exact n45_3
  · exact n45_4
  · exact n45_5

theorem n46 : L9 46 (Nat.factorial 46) (46 / 5 + 46 / 25) (Wf 46) (46) (0) (1) (0) (0) = true := by decide +kernel

theorem n47 : L9 47 (Nat.factorial 47) (47 / 5 + 47 / 25) (Wf 47) (47) (0) (1) (0) (0) = true := by decide +kernel

theorem n48 : L9 48 (Nat.factorial 48) (48 / 5 + 48 / 25) (Wf 48) (48) (0) (1) (0) (0) = true := by decide +kernel

theorem n49 : L9 49 (Nat.factorial 49) (49 / 5 + 49 / 25) (Wf 49) (49) (0) (1) (0) (0) = true := by decide +kernel

theorem n50 : L9 50 (Nat.factorial 50) (50 / 5 + 50 / 25) (Wf 50) (50) (0) (1) (0) (0) = true := by decide +kernel

theorem n51 : L9 51 (Nat.factorial 51) (51 / 5 + 51 / 25) (Wf 51) (51) (0) (1) (0) (0) = true := by decide +kernel

theorem n52 : L9 52 (Nat.factorial 52) (52 / 5 + 52 / 25) (Wf 52) (52) (0) (1) (0) (0) = true := by decide +kernel

theorem n53 : L9 53 (Nat.factorial 53) (53 / 5 + 53 / 25) (Wf 53) (53) (0) (1) (0) (0) = true := by decide +kernel

theorem cert (S : ℕ) (h1 : 25 ≤ S) (h2 : S < 54) :
    L9 S (Nat.factorial S) (S / 5 + S / 25) (Wf S) (S) (0) (1) (0) (0) = true := by
  interval_cases S
  · exact n25
  · exact n26
  · exact n27
  · exact n28
  · exact n29
  · exact n30
  · exact n31
  · exact n32
  · exact n33
  · exact n34
  · exact n35
  · exact n36
  · exact n37
  · exact n38
  · exact n39
  · exact n40
  · exact n41
  · exact n42
  · exact n43
  · exact n44
  · exact n45
  · exact n46
  · exact n47
  · exact n48
  · exact n49
  · exact n50
  · exact n51
  · exact n52
  · exact n53

theorem count_sum (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10) (g : ℕ → ℕ) :
    (ds.map g).sum = ∑ i ∈ Finset.range 10, ds.count i * g i := by
  rw [Finset.sum_list_map_count]
  simp only [smul_eq_mul]
  apply Finset.sum_subset
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (hds x hx)
  · intro x _ hx
    rw [List.mem_toFinset] at hx
    simp [List.count_eq_zero_of_not_mem hx]

theorem count_prod (ds : List ℕ) (hds : ∀ d ∈ ds, d < 10) (g : ℕ → ℕ) :
    (ds.map g).prod = ∏ i ∈ Finset.range 10, g i ^ ds.count i := by
  rw [Finset.prod_list_map_count]
  apply Finset.prod_subset
  · intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (hds x hx)
  · intro x _ hx
    rw [List.mem_toFinset] at hx
    simp [List.count_eq_zero_of_not_mem hx]

theorem map_digits_ofDigits (g : ℕ → ℕ) (hg : g 0 = 0) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < 10) :
    ((Nat.digits 10 (Nat.ofDigits 10 ds)).map g).sum = (ds.map g).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd : d < 10 := hds d (by simp)
    have ih' := ih (fun x hx => hds x (by simp [hx]))
    have hof : Nat.ofDigits 10 (d :: ds) = d + 10 * Nat.ofDigits 10 ds := rfl
    rw [hof]
    by_cases hn : d + 10 * Nat.ofDigits 10 ds = 0
    · have hd0 : d = 0 := by omega
      have hX0 : Nat.ofDigits 10 ds = 0 := by omega
      have hds0 : (ds.map g).sum = 0 := by rw [← ih', hX0]; simp
      rw [hn]
      simp [hd0, hds0, hg]
    · have hxy : d ≠ 0 ∨ Nat.ofDigits 10 ds ≠ 0 := by omega
      rw [Nat.digits_add 10 (by norm_num) d (Nat.ofDigits 10 ds) hd hxy]
      simp [ih']

theorem leaf_spec' {S FS V P k q N M : ℕ} (h : leaf S FS V P k q = true) (hFP : FS / P = N)
    (hN0 : N ≠ 0) (hN : N < 10 ^ 200) (hM : (Nat.digits 10 M).sum = S)
    (hq : ((Nat.digits 10 M).map (fun d => d * d)).sum = q)
    (heq : N = 10 ^ (N.factorization 5) * M) : False := by
  unfold leaf at h
  rw [hFP] at h
  exact leafN_spec S V N k q M h hN0 hN hM hq heq

theorem chain (S c1 c2 c3 c4 c5 c6 c7 c8 c9 : ℕ) (hS1 : 25 ≤ S) (hS2 : S < 54)
    (hsum : S = c1 + 2 * c2 + 3 * c3 + 4 * c4 + 5 * c5 + 6 * c6 + 7 * c7 + 8 * c8 + 9 * c9)
    (hW : c1 + 2 * c2 + c3 + 2 * c4 + 3 * c5 + 2 * c6 + 3 * c7 + 4 * c8 + c9 ≤ Wf S) :
    ∃ k, leaf S (Nat.factorial S) (S / 5 + S / 25) (2 ^ c2 * 6 ^ c3 * 24 ^ c4 * 120 ^ c5 *
      720 ^ c6 * 5040 ^ c7 * 40320 ^ c8 * 362880 ^ c9) k
      (c1 + 4 * c2 + 9 * c3 + 16 * c4 + 25 * c5 + 36 * c6 + 49 * c7 + 64 * c8 + 81 * c9)
      = true := by
  have hc := cert S hS1 hS2
  have h0 := L1_peel (L2_peel c2 (L3_peel c3 (L4_peel c4
    (L5_peel c5 (L6_peel c6 (L7_peel c7 (L8_peel c8
    (L9_peel c9 hc (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega))
    (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega))
    (by omega) (by omega)) (by omega)
  exact ⟨_, leaf_congr h0 (by ring) (by omega)⟩

theorem s3_vals : ∀ i < 10, (Nat.digits 3 i).sum = fsum (fun d => d) 3 10 i := by
  intro i hi
  rw [fsum_eq _ 3 (by norm_num) 10 i (by
    calc i < 10 := hi
      _ ≤ 3 ^ 10 := by norm_num)]
  simp

set_option maxHeartbeats 4000000 in
theorem main_proof : OMA.R_oeis_a384955_R1_H1_R1_H1_R1.H2 := by
  intro ds hds hS1 hS2
  dsimp only
  intro heq
  have hsum : ds.sum = ds.count 1 + 2 * ds.count 2 + 3 * ds.count 3 + 4 * ds.count 4 +
      5 * ds.count 5 + 6 * ds.count 6 + 7 * ds.count 7 + 8 * ds.count 8 + 9 * ds.count 9 := by
    have := count_sum ds hds (fun d => d)
    rw [List.map_id'] at this
    rw [this]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hsq : (ds.map (fun d => d * d)).sum = ds.count 1 + 4 * ds.count 2 + 9 * ds.count 3 +
      16 * ds.count 4 + 25 * ds.count 5 + 36 * ds.count 6 + 49 * ds.count 7 +
      64 * ds.count 8 + 81 * ds.count 9 := by
    rw [count_sum ds hds]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  have hs3 : (ds.map (fun d => (Nat.digits 3 d).sum)).sum = ds.count 1 + 2 * ds.count 2 +
      ds.count 3 + 2 * ds.count 4 + 3 * ds.count 5 + 2 * ds.count 6 + 3 * ds.count 7 +
      4 * ds.count 8 + ds.count 9 := by
    rw [count_sum ds hds]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [s3_vals 0 (by norm_num), s3_vals 1 (by norm_num), s3_vals 2 (by norm_num),
      s3_vals 3 (by norm_num), s3_vals 4 (by norm_num), s3_vals 5 (by norm_num),
      s3_vals 6 (by norm_num), s3_vals 7 (by norm_num), s3_vals 8 (by norm_num),
      s3_vals 9 (by norm_num)]
    have e0 : fsum (fun d => d) 3 10 0 = 0 := rfl
    have e1 : fsum (fun d => d) 3 10 1 = 1 := rfl
    have e2 : fsum (fun d => d) 3 10 2 = 2 := rfl
    have e3 : fsum (fun d => d) 3 10 3 = 1 := rfl
    have e4 : fsum (fun d => d) 3 10 4 = 2 := rfl
    have e5 : fsum (fun d => d) 3 10 5 = 3 := rfl
    have e6 : fsum (fun d => d) 3 10 6 = 2 := rfl
    have e7 : fsum (fun d => d) 3 10 7 = 3 := rfl
    have e8 : fsum (fun d => d) 3 10 8 = 4 := rfl
    have e9 : fsum (fun d => d) 3 10 9 = 1 := rfl
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]
    ring
  have hprod : (ds.map Nat.factorial).prod = 2 ^ ds.count 2 * 6 ^ ds.count 3 *
      24 ^ ds.count 4 * 120 ^ ds.count 5 * 720 ^ ds.count 6 * 5040 ^ ds.count 7 *
      40320 ^ ds.count 8 * 362880 ^ ds.count 9 := by
    rw [count_prod ds hds]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]
    norm_num [Nat.factorial]
    try ring
  -- the multinomial `N`
  have hN0 : ds.sum.factorial / (ds.map Nat.factorial).prod ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _)
      (OMA.R_oeis_a384955_R1_H1_R1_H1_R1.fact_prod_dvd ds))
      (Nat.pos_of_ne_zero (OMA.R_oeis_a384955_R1_H1_R1_H1_R1.fact_prod_ne_zero ds))).ne'
  have hNlt : ds.sum.factorial / (ds.map Nat.factorial).prod < 10 ^ 200 := by
    have h53 : (53 : ℕ) ^ 53 < 10 ^ 200 := by norm_num
    exact lt_of_le_of_lt (Nat.div_le_self _ _)
      (lt_of_le_of_lt (le_trans (Nat.factorial_le (by omega)) (Nat.factorial_le_pow 53)) h53)
  have hM := OMA.R_oeis_a384955_R1_H1_R1_H1_R1.sum_digits_ofDigits ds hds
  have hMq := map_digits_ofDigits (fun d => d * d) rfl ds hds
  -- `N ≡ S (mod 9)`
  have h9 : ds.sum.factorial / (ds.map Nat.factorial).prod % 9 = ds.sum % 9 := by
    have hM9 : Nat.ofDigits 10 ds % 9 = ds.sum % 9 := by
      have := Nat.modEq_nine_digits_sum (Nat.ofDigits 10 ds)
      rw [hM] at this
      exact this
    have h10 : ∀ t : ℕ, 10 ^ t % 9 = 1 := by
      intro t; rw [Nat.pow_mod]; norm_num
    rw [heq, Nat.mul_mod, h10, one_mul, Nat.mod_mod, hM9]
  -- Kummer at 3
  have hk := OMA.R_oeis_a384955_R1_H1_R1_H1_R1.kummer_three_list ds
  change 2 * (ds.sum.factorial / (ds.map Nat.factorial).prod).factorization 3 +
      (Nat.digits 3 ds.sum).sum = (ds.map (fun n => (Nat.digits 3 n).sum)).sum at hk
  have hW : ds.count 1 + 2 * ds.count 2 + ds.count 3 + 2 * ds.count 4 + 3 * ds.count 5 +
      2 * ds.count 6 + 3 * ds.count 7 + 4 * ds.count 8 + ds.count 9 ≤ Wf ds.sum := by
    unfold Wf
    by_cases h9S : ds.sum % 9 = 0
    · rw [if_pos h9S]
      omega
    · rw [if_neg h9S]
      rw [fsum_eq _ 3 (by norm_num) 10 _ (by
        calc ds.sum < 54 := hS2
          _ ≤ 3 ^ 10 := by norm_num)]
      simp only [List.map_id']
      have hv : (ds.sum.factorial / (ds.map Nat.factorial).prod).factorization 3 ≤ 1 := by
        by_contra hcon
        have h2 : 3 ^ 2 ∣ ds.sum.factorial / (ds.map Nat.factorial).prod :=
          (Nat.prime_three.pow_dvd_iff_le_factorization hN0).mpr (by omega)
        have h9d : 9 ∣ ds.sum.factorial / (ds.map Nat.factorial).prod := by
          simpa using h2
        have := Nat.mod_eq_zero_of_dvd h9d
        omega
      omega
  obtain ⟨k, h0⟩ := chain ds.sum (ds.count 1) (ds.count 2) (ds.count 3) (ds.count 4)
    (ds.count 5) (ds.count 6) (ds.count 7) (ds.count 8) (ds.count 9) hS1 hS2 hsum hW
  exact leaf_spec' h0 (by rw [hprod]) hN0 hNlt hM (by rw [hMq, hsq]) heq

end OMA.P_oeis_a384955_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a384955_R1_H1_R1_H1_R1.H2 :=
  OMA.P_oeis_a384955_R1_H1_R1_H1_R1_H2.main_proof
