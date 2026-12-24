import OMAStatements.S_mo_396438

/-!
# Relative gaps in the range of Alkan's recurrence
Source: https://mathoverflow.net/questions/396438
Credit: @Amaya12138

A missing large m produces missing intervals ((m-1)w, mw] with w running
through the powers of d = i+1. This uses only a local condition at the
right endpoints of strings of attained values. Even along a subsequence
of cutoffs, the largest relative gap then cannot tend to zero.

The last step uses the division tower observation from desk note 531562.
-/
namespace OMA.R_mo_396438_R2
open OMA.S_mo_396438

-- For arbitrarily fine relative resolution, some prefix of the value
-- axis has no empty interval of that relative length. Times are unrestricted.
def H1 : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∀ C : ℕ, 0 < C → ∃ B : ℕ, C ≤ B ∧
    ∀ l h : ℕ, l < h → h ≤ B → B ≤ C * (h - l) →
      ∃ n : ℕ, 0 < n ∧ l < a i n ∧ a i n ≤ h

-- A visit to a nonmultiple x is blocked when its reflection is divisible.
-- Only large x with every visit blocked require a separate incoming division.
def H2 : Prop :=
  ∀ i : ℕ, 1 ≤ i → ∃ K : ℕ, ∀ x : ℕ, K < x → ¬ (i+1) ∣ x →
    (∃ n : ℕ, 0 < n ∧ a i n = x) →
    (∀ n : ℕ, 0 < n → a i n = x → (i+1) ∣ n+1-x) →
    ∃ n : ℕ, 0 < n ∧ a i n = (i+1)*(x+1)

theorem step (i n : ℕ) (hn : 0 < n) :
    a i (n+1) = if i+1 ∣ a i n then a i n / (i+1) else n+1-a i n := by
  cases n with
  | zero => omega
  | succ k => rw [a]

theorem bound (i n : ℕ) : a i n ≤ n := by
  induction n with
  | zero => rw [a]
  | succ n ih =>
    by_cases hz : n = 0
    · subst n; exact Nat.le_refl 1
    rw [step i n (by omega)]
    split
    · exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
    · omega

theorem divide (i m n : ℕ) (hn : 0 < n) (he : a i n = (i+1)*m) :
    a i (n+1) = m := by
  rw [step i n hn, he, if_pos (Nat.dvd_mul_right _ _),
    Nat.mul_div_cancel_left _ (by omega)]

theorem localStep (i : ℕ) (hi : 1 ≤ i) (h2 : H2) :
    ∃ K : ℕ, ∀ x : ℕ, K < x → ¬ (i+1) ∣ x →
      (∃ n : ℕ, 0 < n ∧ a i n = x) → ∃ n : ℕ, 0 < n ∧ a i n = x+1 := by
  obtain ⟨K,hK⟩ := h2 i hi
  refine ⟨K, ?_⟩
  intro x hx hd hit
  apply Classical.byContradiction
  intro miss
  have block : ∀ n : ℕ, 0 < n → a i n = x → i+1 ∣ n+1-x := by
    intro n hn he
    apply Classical.byContradiction
    intro hf
    apply miss
    refine ⟨n+2, by omega, ?_⟩
    have hb := bound i n
    rw [step i (n+1) (by omega), step i n hn, he, if_neg hd, if_neg hf]
    omega
  obtain ⟨n,hn,he⟩ := hK x hx hd hit block
  exact miss ⟨n+1, by omega, divide i (x+1) n hn he⟩

-- Enlarge an empty interval by d. A hit inside the dilated interval
-- can be advanced to the next multiple without crossing the upper endpoint.
theorem dilate (i K l h : ℕ)
    (advance : ∀ x : ℕ, K < x → ¬ (i+1) ∣ x →
      (∃ n : ℕ, 0 < n ∧ a i n = x) → ∃ n : ℕ, 0 < n ∧ a i n = x+1)
    (hk : K ≤ l)
    (gap : ∀ n : ℕ, 0 < n → l < a i n → a i n ≤ h → False) :
    ∀ n : ℕ, 0 < n → (i+1)*l < a i n → a i n ≤ (i+1)*h → False := by
  suffices aux : ∀ r n : ℕ, 0 < n → (i+1)*l < a i n →
      a i n + r = (i+1)*h → False by
    intro n hn hlo hhi
    exact aux ((i+1)*h-a i n) n hn hlo (by omega)
  intro r
  induction r with
  | zero =>
    intro n hn hlo he
    have eq : a i n = (i+1)*h := by omega
    rw [eq] at hlo
    apply gap (n+1) (by omega)
    · rw [divide i h n hn eq]
      exact Nat.lt_of_mul_lt_mul_left hlo
    · rw [divide i h n hn eq]
  | succ r ih =>
    intro n hn hlo he
    by_cases hd : i+1 ∣ a i n
    · obtain ⟨y,hy⟩ := hd
      rw [hy] at hlo he
      apply gap (n+1) (by omega)
      · rw [divide i y n hn hy]
        exact Nat.lt_of_mul_lt_mul_left hlo
      · rw [divide i y n hn hy]
        exact Nat.le_of_mul_le_mul_left (by omega : (i+1)*y ≤ (i+1)*h) (by omega)
    · have hl : l ≤ (i+1)*l := by rw [Nat.succ_mul]; omega
      obtain ⟨t,ht,et⟩ := advance (a i n) (by omega) hd ⟨n,hn,rfl⟩
      exact ih t ht (by omega) (by omega)

-- For every sufficiently large cutoff B the missing interval can be
-- chosen with width at least B/(m*d). Use B - m*w as the fuel.
theorem largeHit (i : ℕ) (hi : 1 ≤ i) (h1 : H1) (h2 : H2) :
    ∃ K : ℕ, ∀ m : ℕ, K < m → ∃ n : ℕ, 0 < n ∧ a i n = m := by
  obtain ⟨K,advance⟩ := localStep i hi h2
  refine ⟨K, ?_⟩
  intro m hm
  apply Classical.byContradiction
  intro miss
  obtain ⟨B,hB,cover⟩ := h1 i hi (m*(i+1)) (Nat.mul_pos (by omega) (by omega))
  have drive : ∀ fuel w : ℕ, 0 < w → m*w ≤ B → B-m*w ≤ fuel →
      (∀ n : ℕ, 0 < n → (m-1)*w < a i n → a i n ≤ m*w → False) → False := by
    intro fuel
    induction fuel using Nat.strongRecOn with
    | ind fuel ih =>
      intro w hw hmw hf gap
      have width : (m-1)*w + w = m*w := by
        rw [← Nat.succ_mul, show (m-1).succ = m by omega]
      by_cases h : B ≤ m*(i+1)*w
      · obtain ⟨n,hn,hl,hr⟩ := cover ((m-1)*w) (m*w) (by omega) hmw
          (by rw [show m*w-(m-1)*w = w by omega]; exact h)
        exact gap n hn hl hr
      · have grow : m*w < m*((i+1)*w) := by
          apply Nat.mul_lt_mul_of_pos_left _ (by omega)
          rw [Nat.succ_mul]
          have := Nat.mul_pos hi hw
          omega
        rw [Nat.mul_assoc] at h
        have kl : K ≤ (m-1)*w := by
          have ht := Nat.mul_le_mul_left (m-1) hw
          rw [Nat.mul_one] at ht
          omega
        apply ih (B-m*((i+1)*w)) (by omega) ((i+1)*w)
          (Nat.mul_pos (by omega) hw) (by omega) (by omega)
        rw [Nat.mul_left_comm (m-1) (i+1), Nat.mul_left_comm m (i+1)]
        exact dilate i K _ _ advance kl gap
  have base : m ≤ B := by rw [Nat.mul_succ] at hB; omega
  apply drive B 1 (by decide) (by rw [Nat.mul_one]; exact base) (by omega)
  intro n hn hl hr
  rw [Nat.mul_one] at hl hr
  exact miss ⟨n,hn,by omega⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_396438.main := by
  intro h1 h2 i hi m hm
  obtain ⟨K,hit⟩ := largeHit i hi h1 h2
  apply Set.infinite_of_forall_exists_gt
  intro b
  have liftHit : ∀ j x : ℕ, 0 < x → K < (i+1)^j*x →
      ∃ n : ℕ, j < n ∧ a i n = x := by
    intro j
    induction j with
    | zero =>
      intro x _ hx
      rw [Nat.pow_zero, Nat.one_mul] at hx
      exact hit x hx
    | succ j ih =>
      intro x hx h
      rw [Nat.pow_succ, Nat.mul_assoc] at h
      obtain ⟨n,hn,he⟩ := ih _ (Nat.mul_pos (by omega) hx) h
      exact ⟨n+1, by omega, divide i x n (by omega) he⟩
  have high : K < (i+1)^(K+b)*m := by
    have ha : K+b < 2^(K+b) := Nat.lt_two_pow_self
    have hb := Nat.pow_le_pow_left (show 2 ≤ i+1 by omega) (K+b)
    have hc := Nat.mul_le_mul_left ((i+1)^(K+b)) hm
    rw [Nat.mul_one] at hc
    omega
  obtain ⟨n,hn,he⟩ := liftHit (K+b) m hm high
  exact ⟨n, ⟨by omega, he⟩, by omega⟩

end OMA.R_mo_396438_R2
