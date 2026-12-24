import OMAReductions.R_oeis_a177356_R1

-- Credit: @ipt01titus
/-! Power checkpoints for running modulus recurrences. The word of quotient digits
following an aligned seed can be read directly from the seed. This yields a sparse
family of anchor trajectories and a separate collision problem at each checkpoint. -/

namespace OMA.R_oeis_a177356_R1_H2_R1
open OMA.S_oeis_a177356

lemma append_weight {b a d : ℕ} (hb : 2 ≤ b) (hd : d < b) (t : ℕ) :
    (∑ j ∈ Finset.range (t+1), (t+1-j) * (((b*a+d)/b^j)%b) * b^j) =
      b * (∑ j ∈ Finset.range t, (t-j)*((a/b^j)%b)*b^j) + (t+1)*d := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, Nat.div_one, Nat.sub_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hd, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [show t+1-(j+1) = t-j by omega, pow_succ', ← Nat.div_div_eq_div_mul,
    Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hd, Nat.add_zero]
  ring

/-- The quotient word of length t and its weighted sum, obtained without iterating
any divisions outside the original recurrence. -/
lemma word_certificate {b n x : ℕ} (hb : 2 ≤ b) (hx : x ≤ n) (t : ℕ) :
    ∃ a < b^t,
      let w := ∑ j ∈ Finset.range t, (t-j)*((a/b^j)%b)*b^j
      b^t*x = rumorSeq b n x t + n*a + w ∧
      w + (t+2) ≤ 2*b^t ∧ a ≤ w := by
  induction t with
  | zero => exact ⟨0, by simp, by simp [rumorSeq]⟩
  | succ t ih =>
    obtain ⟨a, ha, he, hw, haw⟩ := ih
    let d := (b*rumorSeq b n x t)/(t+1+n)
    have hv : rumorSeq b n x t ≤ t+n := by
      cases t with
      | zero => simpa [rumorSeq] using hx
      | succ k => exact (Nat.mod_lt _ (by omega)).le
    have hd : d < b := (Nat.div_lt_iff_lt_mul (by omega)).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    have step := Nat.mod_add_div (b*rumorSeq b n x t) (t+1+n)
    change rumorSeq b n x (t+1) + (t+1+n)*d = _ at step
    refine ⟨b*a+d, ?_, ?_⟩
    · have h := Nat.mul_le_mul_left b (show a+1 ≤ b^t by omega)
      rw [pow_succ']
      nlinarith only [h,hd]
    dsimp only
    rw [append_weight hb hd t, pow_succ']
    constructor
    · rw [mul_assoc, he]
      nlinarith only [step]
    constructor
    · have h := Nat.mul_le_mul_left b hw
      have u := Nat.mul_le_mul_left (t+1) (show d+1 ≤ b by omega)
      nlinarith only [h,u,hb]
    · have h := Nat.mul_le_mul_left b haw
      nlinarith only [h, Nat.zero_le (t*d)]

/-- At offset K=b^t*q, every normalized aligned seed q*(a+1) has an explicit
t-step endpoint. Its successive quotient digits are the base-b digits of a. -/
theorem power_jump {b q t a : ℕ} (hb : 2 ≤ b) (hq : 2 ≤ q) (ha : a+1 ≤ b^t) :
    let K := b^t*q
    rumorSeq b K (q*(a+1)) t =
      K - ∑ j ∈ Finset.range t, (t-j)*((a/b^j)%b)*b^j := by
  let K := b^t*q
  let x := q*(a+1)
  have hk : 0 < K := Nat.mul_pos (pow_pos (by omega) _) (by omega)
  have hK : 2*b^t ≤ K := by dsimp [K]; nlinarith only [Nat.mul_le_mul_left (b^t) hq]
  have hx : x ≤ K := by dsimp [x,K]; nlinarith only [Nat.mul_le_mul_left q ha]
  obtain ⟨c,hc,he,hw,hcw⟩ := word_certificate hb hx t
  let w := ∑ j ∈ Finset.range t, (t-j)*((c/b^j)%b)*b^j
  let y := rumorSeq b K x t
  change b^t*x = y + K*c + w at he
  change w + (t+2) ≤ 2*b^t at hw
  change c ≤ w at hcw
  rw [show b^t*x = K*(a+1) by dsimp [x,K]; ring] at he
  have hy : y ≤ t+K := by
    cases t with
    | zero => simpa [y,rumorSeq] using hx
    | succ k => exact (Nat.mod_lt _ (by omega)).le
  have hp : 0 < y+w := by
    by_contra! h
    have hc0 : c = 0 := by omega
    have hz : K*c = 0 := by simp [hc0]
    rw [hz] at he
    apply (Nat.ne_of_gt (Nat.mul_pos hk (by omega : 0 < a+1)))
    calc K*(a+1) = y + 0 + w := he
         _ = 0 := by omega
  have hlt : y+w < 2*K := by omega
  have hs : c < a+1 := by
    by_contra! h
    have := Nat.mul_le_mul_left K h
    omega
  have ht : a+1 < c+2 := by
    by_contra! h
    have u := Nat.mul_le_mul_left K h
    rw [Nat.mul_add] at u
    omega
  have hca : c = a := by omega
  subst c
  rw [Nat.mul_add, Nat.mul_one] at he
  change y = K - w
  omega

/-- For each base, arbitrarily late powers have a terminating anchor. The anchor
comes from the smallest positive aligned seed b at level K=b^(t+1). -/
def H1 : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∀ L : ℕ, ∃ t ≥ L, ∃ m : ℕ,
    rumorSeq b (b^(t+1)+t) (b^(t+1)) m = 0

/-- Beyond some exponent, each new positive word deficit eventually reaches the
same state as a smaller word. A repeated deficit already gives a collision at
time zero, so only its first occurrence needs to be considered. -/
def H2 : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∃ T : ℕ, ∀ t ≥ T,
    let K := b^(t+1)
    let w := fun a : ℕ => ∑ j ∈ Finset.range t, (t-j)*((a/b^j)%b)*b^j
    ∀ a : ℕ, 0 < a → a+1 < b^t → (∀ c < a, w c ≠ w a) →
      ∃ c < a, ∃ m : ℕ, rumorSeq b (K+t) (K-w a) m = rumorSeq b (K+t) (K-w c) m

lemma shift (b n x j k : ℕ) :
    rumorSeq b n x (j+k) = rumorSeq b (n+j) (rumorSeq b n x j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (b * rumorSeq b n x (j+k)) % (j+k+1+n) =
      (b * rumorSeq b (n+j) (rumorSeq b n x j) k) % (k+1+(n+j))
    rw [ih, show j+k+1+n = k+1+(n+j) by omega]

lemma zero_start (b n t : ℕ) : rumorSeq b n 0 t = 0 := by
  induction t with
  | zero => rfl
  | succ k ih => simp [rumorSeq, ih]

lemma hit_of_collision {b n x y m : ℕ} (he : rumorSeq b n x m = rumorSeq b n y m)
    (hy : ∃ k, rumorSeq b n y k = 0) : ∃ k, rumorSeq b n x k = 0 := by
  obtain ⟨k,hk⟩ := hy
  refine ⟨m+k, ?_⟩
  rw [shift, he, ← shift, Nat.add_comm m k, shift, hk, zero_start]

theorem main : H1 → H2 → OMA.R_oeis_a177356_R1.H2 := by
  intro anchors collisions b n z hb _ _ _
  obtain ⟨T, tail⟩ := collisions b hb
  obtain ⟨t, ht, m, hm⟩ := anchors b hb (n+T+1)
  let K := b^(t+1)
  let w := fun a : ℕ => ∑ j ∈ Finset.range t, (t-j)*((a/b^j)%b)*b^j
  have hnK : n < K := by
    have := Nat.lt_pow_self (n := t+1) (show 1 < b by omega)
    dsimp [K]; omega
  have htail := tail t (by omega)
  change ∀ a : ℕ, 0 < a → a+1 < b^t → (∀ c < a, w c ≠ w a) →
    ∃ c < a, ∃ u : ℕ, rumorSeq b (K+t) (K-w a) u = rumorSeq b (K+t) (K-w c) u at htail
  have lives (a : ℕ) (ha : a+1 < b^t) : ∃ u, rumorSeq b (K+t) (K-w a) u = 0 := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      by_cases h0 : a = 0
      · subst a
        exact ⟨m, by simpa [K,w] using hm⟩
      by_cases fresh : ∀ c < a, w c ≠ w a
      · obtain ⟨c,hc,u,hu⟩ := htail a (by omega) ha fresh
        exact hit_of_collision hu (ih c hc (by omega))
      · push Not at fresh
        obtain ⟨c,hc,hval⟩ := fresh
        rw [← hval]
        exact ih c hc (by omega)
  let i := K - n
  have hi : 0 < i := by dsimp [i]; omega
  have hni : n+i = K := by dsimp [i]; omega
  let v := rumorSeq b n z i
  have arrived : v < K ∧ b ∣ v := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hmod : j+1+n = K := by omega
    have hK : 0 < K := by omega
    have hdiv : b ∣ K := by exact ⟨b^t, pow_succ' b t⟩
    dsimp [v]
    rw [hj,rumorSeq,hmod]
    exact ⟨Nat.mod_lt _ hK,(Nat.dvd_mod_iff hdiv).mpr (dvd_mul_right _ _)⟩
  by_cases hv : v=0
  · exact ⟨i,hv⟩
  obtain ⟨s,hs⟩ := arrived.2
  obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by intro h; simp [h] at hs; contradiction)
  have hscale : v = b*(a+1) := by simpa [ha] using hs
  have hsize : a+1 < b^t := by
    have h := arrived.1
    rw [hscale,show K = b*b^t by exact pow_succ' b t] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have hjump : rumorSeq b K v t = K - w a := by
    rw [hscale]
    simpa [K,w,pow_succ] using power_jump (q := b) (t := t) (by omega : 2 ≤ b) (by omega) hsize.le
  obtain ⟨u,hu⟩ := lives a hsize
  refine ⟨i+(t+u), ?_⟩
  rw [shift, hni]
  change rumorSeq b K v (t+u) = 0
  rwa [shift, hjump]

end OMA.R_oeis_a177356_R1_H2_R1
