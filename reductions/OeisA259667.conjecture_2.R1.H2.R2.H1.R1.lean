import OMAReductions.R_OeisA259667_conjecture_2_R1_H2_R2

/-!
# Recovering candidate exponents from two ternary blocks

For M = 3^(k+1), the next block above the low k+1 digits varies affinely
with the lift q of the exponent r modulo 3^k. Its slope is invertible.
Thus one can enumerate clean blocks y instead of testing all M lifts.
H1 covers j below 3^91, H2 the successive shells up to 3^(2k+1) exclusive.
Both still require a witness above the two blocks.
-/

-- Credit: @Schnuffel356
namespace OMA.R_OeisA259667_conjecture_2_R1_H2_R2_H1_R1

def H1 : Prop :=
  let k : ℕ := 45
  let M := 3 ^ (k+1)
  ∀ r y : ℕ, r < 3^k → ¬ 3 ∣ r → y < M →
    2 ∉ Nat.digits 3 (4^r % M) → 2 ∉ Nat.digits 3 y →
    let B := 4^r * (4^(3^k) / M)
    let q := ((y + M - (4^r / M) % M) * B^(Nat.totient M - 1)) % M
    let j := r + 3^k * q
    3^45 < j → 2 ∈ Nat.digits 3 (4^j / M / M)

def H2 : Prop :=
  ∀ k : ℕ, 46 ≤ k →
  let M := 3 ^ (k+1)
  ∀ r y : ℕ, r < 3^k → ¬ 3 ∣ r → y < M →
    2 ∉ Nat.digits 3 (4^r % M) → 2 ∉ Nat.digits 3 y →
    let B := 4^r * (4^(3^k) / M)
    let q := ((y + M - (4^r / M) % M) * B^(Nat.totient M - 1)) % M
    let j := r + 3^k * q
    3^(2*k-1) ≤ j → 2 ∈ Nat.digits 3 (4^j / M / M)

lemma unitCoeff (k : ℕ) :
    ∃ c : ℕ, 4^(3^k) = 1 + 3^(k+1)*c ∧ c % 3 = 1 := by
  induction k with
  | zero => exact ⟨1, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c + 3^(k+1)*c^2 + 3^(2*k+1)*c^3, ?_, ?_⟩
    · rw [pow_succ 3 k, pow_mul, hc, pow_succ 3 (k+1), pow_succ 3 (2*k),
        mul_comm 2 k, pow_mul, pow_succ 3 k]
      ring
    · rw [pow_succ 3 k, pow_succ 3 (2*k)]
      simp [Nat.add_mod, Nat.mul_mod, h]

lemma expand (M c q : ℕ) :
    ∃ z : ℕ, (1+M*c)^q = 1 + M*c*q + M*M*z := by
  induction q with
  | zero => exact ⟨0, by ring⟩
  | succ q ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨z + c*c*q + M*c*z, by rw [pow_succ, h]; ring⟩

lemma recover {A B M q y : ℕ} (hm : 0 < M) (hb : B.Coprime M) (hq : q < M)
    (hy : y ≡ A + B*q [MOD M]) :
    ((y + M - A % M) * B^(Nat.totient M - 1)) % M = q := by
  have hh : y + M - A % M ≡ B*q [MOD M] := by
    apply Nat.ModEq.add_left_cancel' (A % M)
    rw [Nat.add_sub_of_le (by have := Nat.mod_lt A hm; omega)]
    exact ((Nat.modEq_iff_dvd' (Nat.le_add_right y M)).2 (by simp)).symm.trans
      (hy.trans ((Nat.mod_modEq A M).symm.add_right _))
  have he : B * B^(Nat.totient M - 1) ≡ 1 [MOD M] := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.totient_pos.mpr hm)]
    exact Nat.ModEq.pow_totient hb
  have ht := hh.mul_right (B^(Nat.totient M - 1))
  rw [mul_comm B q, mul_assoc] at ht
  have hx := ht.trans (he.mul_left q)
  rw [mul_one] at hx
  exact (show _ % M = q % M from hx).trans (Nat.mod_eq_of_lt hq)

-- Adapted from @Alewawa, https://lefttosolve.com/r/12259
lemma blocks (n k : ℕ) : 2 ∈ Nat.digits 3 n ↔
    2 ∈ Nat.digits 3 (n % 3 ^ k) ∨ 2 ∈ Nat.digits 3 (n / 3 ^ k) := by
  by_cases hn : n / 3 ^ k = 0
  · have he : n % 3 ^ k = n := by
      simpa only [hn, mul_zero, zero_add] using Nat.div_add_mod n (3 ^ k)
    simp [hn, he]
  · have hlen : (Nat.digits 3 (n % 3 ^ k)).length ≤ k := by
      by_cases hr : n % 3 ^ k = 0
      · simp [hr]
      rw [Nat.length_digits _ _ (by decide) hr]
      exact (Nat.log_lt_iff_lt_pow (by decide) hr).mpr (Nat.mod_lt _ (by positivity))
    have hblocks := Nat.digits_append_zeroes_append_digits
      (b := 3) (k := k - (Nat.digits 3 (n % 3 ^ k)).length)
      (n := n % 3 ^ k) (by decide : 1 < 3)
      (Nat.pos_of_ne_zero hn)
    rw [Nat.add_sub_of_le hlen, add_comm (n % 3 ^ k), Nat.div_add_mod] at hblocks
    rw [← hblocks]
    simp

lemma liftBlock (k r q : ℕ) :
    let M := 3^(k+1)
    let B := 4^r * (4^(3^k) / M)
    B.Coprime M ∧ 4^(r + 3^k*q) % M = 4^r % M ∧
      4^(r + 3^k*q) / M ≡ 4^r / M + B*q [MOD M] := by
  intro M B
  obtain ⟨c,hc,h⟩ := unitCoeff k
  have hm : 1 < M := Nat.one_lt_pow (Nat.succ_ne_zero k) (by decide)
  have he : B = 4^r*c := by
    unfold B
    rw [hc, Nat.add_mul_div_left _ _ (by omega : 0 < M), Nat.div_eq_of_lt hm, zero_add]
  rw [he]
  have hcp : c.Coprime 3 := by
    apply (Nat.prime_three.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    rw [Nat.mod_eq_zero_of_dvd hd] at h
    contradiction
  refine ⟨(((by decide : Nat.Coprime 4 3).pow_left r).mul_left hcp).pow_right _, ?_⟩
  obtain ⟨z,hz⟩ := expand M c q
  have hx : 4^(r + 3^k*q) = 4^r + M*(4^r*c*q + M*(4^r*z)) := by
    rw [pow_add, pow_mul 4 (3^k), hc, hz]
    ring
  rw [hx, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (by omega : 0 < M)]
  simp [Nat.ModEq, ← add_assoc]

lemma scale (j : ℕ) :
    ∃ k : ℕ, 45 ≤ k ∧ j < 3^(2*k+1) ∧ (k = 45 ∨ 3^(2*k-1) ≤ j) := by
  have aux : ∀ n : ℕ, j < 3^(2*(45+n)+1) →
      ∃ k : ℕ, 45 ≤ k ∧ j < 3^(2*k+1) ∧ (k = 45 ∨ 3^(2*k-1) ≤ j) := by
    intro n
    induction n with
    | zero => exact fun h => ⟨45, le_rfl, h, Or.inl rfl⟩
    | succ n ih =>
      intro h
      by_cases hl : j < 3^(2*(45+n)+1)
      · exact ih hl
      · refine ⟨45+n.succ, by omega, h, Or.inr ?_⟩
        rw [show 2*(45+n.succ)-1 = 2*(45+n)+1 by omega]
        exact le_of_not_gt hl
  apply aux j
  exact lt_of_le_of_lt (by omega) (Nat.lt_pow_self (by decide : 1 < 3))

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_OeisA259667_conjecture_2_R1_H2_R2.H1 := by
  intro h1 h2 j hj hd low
  by_contra high
  have clean : 2 ∉ Nat.digits 3 (4^j) := by
    intro bad
    rcases (blocks _ 46).mp bad with h | h
    · have he := (liftBlock 45 (j % 3^45) (j / 3^45)).2.1
      rw [add_comm (j % _), Nat.div_add_mod] at he
      exact low (he ▸ h)
    · exact high h
  obtain ⟨k,hk,hj',hs⟩ := scale j
  let M := 3^(k+1)
  let r := j % 3^k
  let q := j / 3^k
  let y := (4^j / M) % M
  have hm : 0 < M := by unfold M; positivity
  have hr : r < 3^k := Nat.mod_lt _ (by positivity)
  have he : r + 3^k*q = j := by rw [add_comm]; exact Nat.div_add_mod _ _
  have hn : ¬ 3 ∣ r := by
    intro hh
    apply hd
    rw [← he]
    exact dvd_add hh (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega : k ≠ 0)) _)
  have hq : q < M := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^k)).mpr
    unfold M
    rw [← pow_add, show k+1+k = 2*k+1 by omega]
    exact hj'
  obtain ⟨hb,hl,ha⟩ := liftBlock k r q
  rw [he] at hl ha
  have hc : 2 ∉ Nat.digits 3 (4^r % M) := by
    rw [← hl]
    exact fun h => clean ((blocks _ _).mpr (Or.inl h))
  have ht : 2 ∉ Nat.digits 3 (4^j / M) :=
    fun h => clean ((blocks _ _).mpr (Or.inr h))
  have hy : 2 ∉ Nat.digits 3 y :=
    fun h => ht ((blocks _ _).mpr (Or.inl h))
  have inv := recover hm hb hq ((Nat.mod_modEq (4^j / M) M).trans ha)
  have last : 2 ∉ Nat.digits 3 (4^j / M / M) :=
    fun h => ht ((blocks _ _).mpr (Or.inr h))
  apply last
  have bound : y < M := Nat.mod_lt _ hm
  by_cases eq : k = 45
  · subst k
    have hh := h1 r y hr hn bound hc hy
    dsimp only at hh
    rw [inv, he] at hh
    exact hh hj
  · have hh := h2 k (by omega) r y hr hn bound hc hy
    dsimp only at hh
    rw [inv, he] at hh
    exact hh (hs.resolve_left eq)

end OMA.R_OeisA259667_conjecture_2_R1_H2_R2_H1_R1
