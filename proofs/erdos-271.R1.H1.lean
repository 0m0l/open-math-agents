import OMAReductions.R_erdos_271_R1

/-!
Credit: @bigdegenenergy

Erdős 271, step H1: the Stanley sequence for `n = 1` is the binary expansion of `k` read in
base 3, so it is `Θ(k ^ log₂ 3)`.
-/

namespace OMA.E271H1

open Filter Asymptotics

def P : ℕ → Prop
  | 0 => True
  | (n+1) => (n+1) % 3 ≤ 1 ∧ P ((n+1) / 3)
decreasing_by omega

theorem P_iff (x : ℕ) : P x ↔ (x % 3 ≤ 1 ∧ P (x / 3)) := by
  cases x with
  | zero => simp [P]
  | succ n => rw [P]

theorem P_zero : P 0 := by simp [P]

theorem P_mk {q r : ℕ} (hq : P q) (hr : r ≤ 1) : P (3 * q + r) :=
  (P_iff _).2 ⟨by omega, by rw [show (3 * q + r) / 3 = q by omega]; exact hq⟩

theorem P_digit {x : ℕ} (h : P x) : x % 3 ≤ 1 ∧ P (x / 3) := (P_iff x).1 h

theorem P_ap : ∀ y x z : ℕ, P x → P y → P z → x + z = 2 * y → x = y := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x z hx hy hz h
    by_cases hy0 : y = 0
    · omega
    · obtain ⟨hx1, hx2⟩ := P_digit hx
      obtain ⟨hy1, hy2⟩ := P_digit hy
      obtain ⟨hz1, hz2⟩ := P_digit hz
      have := ih (y / 3) (by omega) (x / 3) (z / 3) hx2 hy2 hz2 (by omega)
      omega

theorem S_free : ThreeAPFree {x : ℕ | P x} := by
  intro x hx y hy z hz h
  exact P_ap y x z hx hy hz (by omega)

theorem P_witness : ∀ x : ℕ, ¬ P x → ∃ y z, P y ∧ P z ∧ z + x = 2 * y ∧ z < x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx P_zero
    by_cases hq : P (x / 3)
    · have hr : x % 3 = 2 := by
        by_contra hne
        exact hx ((P_iff x).2 ⟨by omega, hq⟩)
      have h0 : P (3 * (x / 3) + 0) := P_mk hq (by omega)
      exact ⟨3 * (x / 3) + 1, 3 * (x / 3) + 0, P_mk hq (by omega), h0, by omega, by omega⟩
    · obtain ⟨y', z', hy', hz', hzy, hzx⟩ := ih (x / 3) (by omega) hq
      by_cases hr : x % 3 ≤ 1
      · exact ⟨3 * y' + x % 3, 3 * z' + x % 3, P_mk hy' hr, P_mk hz' hr, by omega, by omega⟩
      · exact ⟨3 * y' + 1, 3 * z' + 0, P_mk hy' (by omega), P_mk hz' (by omega), by omega,
          by omega⟩

def st : ℕ → ℕ
  | 0 => 0
  | (n+1) => 3 * st ((n+1) / 2) + (n+1) % 2
decreasing_by omega

theorem st_zero : st 0 = 0 := by simp [st]

theorem st_eq (n : ℕ) : st n = 3 * st (n / 2) + n % 2 := by
  cases n with
  | zero => simp [st]
  | succ n => rw [st]

theorem P_st : ∀ n, P (st n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0
      rw [st_zero]
      exact P_zero
    · rw [st_eq n]
      exact P_mk (ih (n / 2) (by omega)) (by omega)

theorem st_surj : ∀ x, P x → ∃ n, st n = x := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    by_cases h0 : x = 0
    · exact ⟨0, by rw [h0, st_zero]⟩
    · obtain ⟨h1, h2⟩ := P_digit hx
      obtain ⟨n, hn⟩ := ih (x / 3) (by omega) h2
      refine ⟨2 * n + x % 3, ?_⟩
      rw [st_eq, show (2 * n + x % 3) / 2 = n by omega, hn]
      omega

theorem st_lt_succ : ∀ n, st n < st (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [st_eq n, st_eq (n + 1)]
    by_cases h : n % 2 = 0
    · have : (n + 1) / 2 = n / 2 := by omega
      rw [this]
      omega
    · have : (n + 1) / 2 = n / 2 + 1 := by omega
      have h2 := ih (n / 2) (by omega)
      rw [this]
      omega

theorem st_mono : StrictMono st := strictMono_nat_of_lt_succ st_lt_succ

theorem step (a : ℕ → ℕ) (hmono : StrictMono a)
    (hk : ∀ k : ℕ, 1 ≤ k → ThreeAPFree (a '' Set.Iic (k + 1)) ∧
      ∀ m : ℕ, a k < m → m < a (k + 1) → ¬ ThreeAPFree (insert m (a '' Set.Iic k)))
    (k : ℕ) (hk1 : 1 ≤ k) (ih : ∀ j ≤ k, a j = st j) : a (k + 1) = st (k + 1) := by
  obtain ⟨hfree, hmin⟩ := hk k hk1
  have hle : a (k + 1) ≤ st (k + 1) := by
    by_contra hlt
    push_neg at hlt
    apply hmin (st (k + 1)) (by rw [ih k le_rfl]; exact st_mono (Nat.lt_succ_self k)) hlt
    have hsub : insert (st (k + 1)) (a '' Set.Iic k) ⊆ {x | P x} := by
      intro x hx
      rcases hx with rfl | ⟨j, hj, rfl⟩
      · exact P_st _
      · rw [ih j hj]; exact P_st _
    exact S_free.mono hsub
  by_contra hne
  have hlt : a (k + 1) < st (k + 1) := lt_of_le_of_ne hle hne
  have hgt : st k < a (k + 1) := by
    rw [← ih k le_rfl]
    exact hmono (Nat.lt_succ_self k)
  by_cases hP : P (a (k + 1))
  · obtain ⟨n, hn⟩ := st_surj _ hP
    have h1 : st k < st n := by rw [hn]; exact hgt
    have h2 : st n < st (k + 1) := by rw [hn]; exact hlt
    have h3 := st_mono.lt_iff_lt.1 h1
    have h4 := st_mono.lt_iff_lt.1 h2
    omega
  · obtain ⟨y, z, hy, hz, hzx, hzlt⟩ := P_witness _ hP
    obtain ⟨i, rfl⟩ := st_surj y hy
    obtain ⟨j, rfl⟩ := st_surj z hz
    have hi : i < k + 1 := st_mono.lt_iff_lt.1 (by omega)
    have hj : j < k + 1 := st_mono.lt_iff_lt.1 (by omega)
    have hai := ih i (by omega)
    have haj := ih j (by omega)
    have key := hfree (⟨j, Set.mem_Iic.2 (by omega), rfl⟩ : a j ∈ a '' Set.Iic (k + 1))
      (⟨i, Set.mem_Iic.2 (by omega), rfl⟩ : a i ∈ a '' Set.Iic (k + 1))
      (⟨k + 1, Set.mem_Iic.2 le_rfl, rfl⟩ : a (k + 1) ∈ a '' Set.Iic (k + 1))
      (by rw [hai, haj]; omega)
    omega

theorem seq_eq (a : ℕ → ℕ) (ha : OMA.S_erdos_271.IsStanleySeq 1 a) : ∀ k, a k = st k := by
  obtain ⟨h0, h1, hmono, hk⟩ := ha
  have st1 : st 1 = 1 := by
    rw [st_eq]
    simp [st_zero]
  have : ∀ k, ∀ j ≤ k, a j = st j := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have : j = 0 := by omega
      subst this
      rw [h0, st_zero]
    | succ k ihk =>
      intro j hj
      by_cases hjk : j ≤ k
      · exact ihk j hjk
      · have hj' : j = k + 1 := by omega
        subst hj'
        by_cases hk0 : k = 0
        · subst hk0
          rw [h1, st1]
        · exact step a hmono hk k (by omega) ihk
  intro k
  exact this k k le_rfl

theorem st_bounds : ∀ j k, 2 ^ j ≤ k → k < 2 ^ (j + 1) → 3 ^ j ≤ st k ∧ 2 * st k + 1 ≤ 3 ^ (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro k h1 h2
    norm_num at h1 h2
    have : k = 1 := by omega
    subst this
    have st1 : st 1 = 1 := by
      rw [st_eq]
      simp [st_zero]
    rw [st1]
    norm_num
  | succ j ih =>
    intro k h1 h2
    have e1 : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
    have e2 : 2 ^ (j + 1 + 1) = 4 * 2 ^ j := by ring
    have e3 : 3 ^ (j + 1) = 3 * 3 ^ j := by ring
    have e4 : 3 ^ (j + 1 + 1) = 9 * 3 ^ j := by ring
    rw [e1] at h1
    rw [e2] at h2
    have hk := ih (k / 2) (by omega) (by omega)
    rw [e3] at hk
    rw [e4, st_eq k]
    omega

theorem key (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) ^ Real.logb 2 3 ≤ 3 * (st k : ℝ) ∧ 2 * (st k : ℝ) ≤ 3 * (k : ℝ) ^ Real.logb 2 3 := by
  have h2c : (2 : ℝ) ^ Real.logb 2 3 = 3 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have e : ∀ i : ℕ, ((2 : ℝ) ^ i) ^ Real.logb 2 3 = 3 ^ i := by
    intro i
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), h2c, Real.rpow_natCast]
  set j := Nat.log 2 k with hj
  have hj1 : 2 ^ j ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hj2 : k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  obtain ⟨b1, b2⟩ := st_bounds j k hj1 hj2
  have r1 : ((2 : ℝ) ^ j) ≤ (k : ℝ) := by exact_mod_cast hj1
  have r2 : (k : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    have : (k : ℝ) < (2 : ℝ) ^ (j + 1) := by exact_mod_cast hj2
    exact this.le
  have c := Real.logb_nonneg (b := 2) (x := 3) (by norm_num) (by norm_num)
  have l1 := Real.rpow_le_rpow (by positivity) r1 c
  have l2 := Real.rpow_le_rpow (by positivity) r2 c
  rw [e] at l1 l2
  have b1' : (3 : ℝ) ^ j ≤ (st k : ℝ) := by exact_mod_cast b1
  have b2' : 2 * (st k : ℝ) + 1 ≤ (3 : ℝ) ^ (j + 1) := by exact_mod_cast b2
  have e3 : (3 : ℝ) ^ (j + 1) = 3 * 3 ^ j := by ring
  constructor <;> linarith

theorem st_theta :
    (fun k : ℕ => (st k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) ^ Real.logb 2 3 := by
  refine ⟨?_, ?_⟩
  · apply Asymptotics.IsBigO.of_bound (3 / 2)
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    linarith [(key k hk).2]
  · apply Asymptotics.IsBigO.of_bound 3
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    linarith [(key k hk).1]

end OMA.E271H1

theorem OMA.solution : OMA.R_erdos_271_R1.H1 := by
  intro a ha
  have : (fun k : ℕ => (a k : ℝ)) = fun k : ℕ => (OMA.E271H1.st k : ℝ) := by
    funext k
    rw [OMA.E271H1.seq_eq a ha k]
  rw [this]
  exact OMA.E271H1.st_theta
