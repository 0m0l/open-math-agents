import OMAReductions.R_oeis_a262669_R1_H2_R1

-- Step oeis-a262669.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a262669.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 60 ≤ n →     (n+1).totient ≤ 4 * ((Icc 1 n).filter fun b =>       (n+1).Coprime b ∧ (n+1)*b < ∑ i ∈ Icc 1 (n+1), Nat.totient i).card

namespace OMAA262669Aux

open Finset

/-- Number of `b` in `[1, x]` coprime to `a`. -/
def cnt (a x : ℕ) : ℕ := ((Icc 1 x).filter fun b => a.Coprime b).card

/-- Four times the count of coprime residues in the first quarter, minus the totient. -/
def dq (N : ℕ) : ℤ := 4 * (cnt N (N / 4) : ℤ) - (N.totient : ℤ)

/-- The multiplier picked up by `dq` when a new odd prime power is attached. -/
def cc (p k : ℕ) : ℤ := if p % 4 = 1 then 0 else if p ^ k % 4 = 1 then 2 else -2

/-- The closed form of `dq` at odd numbers larger than one. -/
def tw (N : ℕ) : ℤ :=
  if ∀ p ∈ N.primeFactors, p % 4 = 3 then
    (if N % 4 = 1 then 2 ^ N.primeFactors.card else -(2 ^ N.primeFactors.card))
  else 0

lemma cutoff_aux1 (Q P T A C S : ℕ) (h1 : 144 * P < 37 * Q) (g : Q ≤ 2 * T + A + C + S)
    (t : 8 * S ≤ Q) (a : 4 * A ≤ Q) (c : 9 * C ≤ Q) : P < T := by
  omega

lemma cutoff (N b : ℕ) (h : 144 * b < 37 * N) : N * b < ∑ i ∈ Icc 1 N, Nat.totient i := by
  have hN : 0 < N := by omega
  have h1 : 144 * (N * b) < 37 * N ^ 2 := by
    calc 144 * (N * b) = N * (144 * b) := by ring
      _ < N * (37 * N) := Nat.mul_lt_mul_of_pos_left h hN
      _ = 37 * N ^ 2 := by ring
  have a : 4 * (N / 2) ^ 2 ≤ N ^ 2 := by
    have h2 : N / 2 * 2 ≤ N := Nat.div_mul_le_self N 2
    calc 4 * (N / 2) ^ 2 = (N / 2 * 2) * (N / 2 * 2) := by ring
      _ ≤ N * N := Nat.mul_le_mul h2 h2
      _ = N ^ 2 := by ring
  have c : 9 * (N / 3) ^ 2 ≤ N ^ 2 := by
    have h3 : N / 3 * 3 ≤ N := Nat.div_mul_le_self N 3
    calc 9 * (N / 3) ^ 2 = (N / 3 * 3) * (N / 3 * 3) := by ring
      _ ≤ N * N := Nat.mul_le_mul h3 h3
      _ = N ^ 2 := by ring
  exact cutoff_aux1 (N ^ 2) (N * b) _ _ _ _ h1
    (OMA.R_oeis_a262669_R1_H2_R1.grid_cover N) (OMA.R_oeis_a262669_R1_H2_R1.odd_tail N) a c

lemma legendre_pow_aux1 (p k a b : ℕ) (hp : p.Prime) (hk : 0 < k) :
    (p ^ k * a).Coprime b ↔ a.Coprime b ∧ ¬ p ∣ b := by
  constructor
  · intro h
    have h2 := Nat.coprime_mul_iff_left.mp h
    exact ⟨h2.2, hp.coprime_iff_not_dvd.mp ((Nat.coprime_pow_left_iff hk p b).mp h2.1)⟩
  · rintro ⟨h1, h2⟩
    exact Nat.coprime_mul_iff_left.mpr
      ⟨(Nat.coprime_pow_left_iff hk p b).mpr (hp.coprime_iff_not_dvd.mpr h2), h1⟩

lemma legendre_pow (p k a x : ℕ) (hp : p.Prime) (hpa : ¬ p ∣ a) (hk : 0 < k) :
    cnt (p ^ k * a) x + cnt a (x / p) = cnt a x := by
  have hap : a.Coprime p := (hp.coprime_iff_not_dvd.mpr hpa).symm
  have hpos : 0 < p := hp.pos
  have hinj : Function.Injective fun c : ℕ => p * c := by
    intro c1 c2 h
    have h2 : p * c1 = p * c2 := h
    exact Nat.eq_of_mul_eq_mul_left hpos h2
  have h1 : ((Icc 1 x).filter fun b => (p ^ k * a).Coprime b) ∪
      (((Icc 1 (x / p)).filter fun c => a.Coprime c).image fun c => p * c) =
      (Icc 1 x).filter fun b => a.Coprime b := by
    ext b
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro (⟨⟨hb1, hb2⟩, hb3⟩ | ⟨c, ⟨⟨hc1, hc2⟩, hc3⟩, rfl⟩)
      · exact ⟨⟨hb1, hb2⟩, ((legendre_pow_aux1 p k a b hp hk).mp hb3).1⟩
      · refine ⟨⟨?_, ?_⟩, Nat.coprime_mul_iff_right.mpr ⟨hap, hc3⟩⟩
        · have hpc : 0 < p * c := Nat.mul_pos hpos (by omega)
          omega
        · rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hpos).mp hc2
    · rintro ⟨⟨hb1, hb2⟩, hb3⟩
      by_cases hd : p ∣ b
      · right
        obtain ⟨c, rfl⟩ := hd
        refine ⟨c, ⟨⟨?_, ?_⟩, (Nat.coprime_mul_iff_right.mp hb3).2⟩, rfl⟩
        · rcases Nat.eq_zero_or_pos c with h0 | h0
          · rw [h0, Nat.mul_zero] at hb1
            omega
          · exact h0
        · refine (Nat.le_div_iff_mul_le hpos).mpr ?_
          rw [Nat.mul_comm]
          exact hb2
      · left
        exact ⟨⟨hb1, hb2⟩, (legendre_pow_aux1 p k a b hp hk).mpr ⟨hb3, hd⟩⟩
  have h2 : Disjoint ((Icc 1 x).filter fun b => (p ^ k * a).Coprime b)
      (((Icc 1 (x / p)).filter fun c => a.Coprime c).image fun c => p * c) := by
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hb2
    have hc2 : p * c = b := hc
    have hcop := (Finset.mem_filter.mp hb1).2
    exact ((legendre_pow_aux1 p k a b hp hk).mp hcop).2 (Dvd.intro c hc2)
  have h3 := Finset.card_union_of_disjoint h2
  rw [h1] at h3
  have h4 := Finset.card_image_of_injective ((Icc 1 (x / p)).filter fun c => a.Coprime c) hinj
  unfold cnt
  omega

lemma period_aux1 (a x : ℕ) : cnt a (x + a) = cnt a x + a.totient := by
  unfold cnt
  have hsplit : Icc 1 (x + a) = Icc 1 x ∪ Ico (x + 1) (x + 1 + a) := by
    ext b
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · intro h
      omega
    · intro h
      omega
  have hdisj : Disjoint ((Icc 1 x).filter fun b => a.Coprime b)
      ((Ico (x + 1) (x + 1 + a)).filter fun b => a.Coprime b) := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have h4 := (Finset.mem_Ico.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj,
    Nat.filter_coprime_Ico_eq_totient]

lemma period (a q y : ℕ) : cnt a (q * a + y) = q * a.totient + cnt a y := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : (q + 1) * a + y = (q * a + y) + a := by ring
    rw [h1, period_aux1 a (q * a + y), ih]
    ring

lemma reflect_aux1 (a : ℕ) (ha : 2 ≤ a) : cnt a (a - 1) = a.totient := by
  rw [Nat.totient_eq_card_coprime a]
  unfold cnt
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨⟨?_, by omega⟩, h3⟩
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0
      rw [Nat.coprime_zero_right] at h3
      omega
    · omega

lemma reflect_aux2 (a y : ℕ) :
    ((Icc (y + 1) (a - 1)).filter fun b => a.Coprime b).card = cnt a (a - 1 - y) := by
  unfold cnt
  refine Finset.card_bij (fun (b : ℕ) _ => a - b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    exact (Nat.coprime_self_sub_right (by omega)).mpr h3
  · intro b1 hb1 b2 hb2 heq
    have heq2 : a - b1 = a - b2 := heq
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb1).1).2
    have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb2).1).2
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb1).1).1
    omega
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_Icc] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    refine ⟨a - c, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      exact (Nat.coprime_self_sub_right (by omega)).mpr h3
    · show a - (a - c) = c
      omega

lemma reflect_aux3 (a y : ℕ) (hy : y < a) :
    cnt a (a - 1) = cnt a y + ((Icc (y + 1) (a - 1)).filter fun b => a.Coprime b).card := by
  unfold cnt
  have hsplit : Icc 1 (a - 1) = Icc 1 y ∪ Icc (y + 1) (a - 1) := by
    ext b
    simp only [Finset.mem_union, Finset.mem_Icc]
    constructor
    · intro h
      omega
    · intro h
      omega
  have hdisj : Disjoint ((Icc 1 y).filter fun b => a.Coprime b)
      ((Icc (y + 1) (a - 1)).filter fun b => a.Coprime b) := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    have h3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have h4 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
    omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

lemma reflect (a y : ℕ) (ha : 2 ≤ a) (hy : y < a) :
    cnt a y + cnt a (a - 1 - y) = a.totient := by
  have h1 := reflect_aux1 a ha
  have h2 := reflect_aux3 a y hy
  have h3 := reflect_aux2 a y
  omega

lemma dq_prime_pow_aux1 (x : ℕ) : cnt 1 x = x := by
  have h : ∀ b ∈ Icc 1 x, Nat.Coprime 1 b := fun b _ => Nat.coprime_one_left b
  have h2 : (Icc 1 x).card = x := by
    have h3 := Nat.card_Icc 1 x
    omega
  unfold cnt
  rw [Finset.filter_true_of_mem h]
  exact h2

lemma dq_prime_pow_aux2 (p j : ℕ) (hp2 : p % 2 = 1) : p ^ j % 2 = 1 := by
  have h := Nat.pow_mod p j 2
  rw [hp2, one_pow] at h
  omega

lemma dq_prime_pow (p k : ℕ) (hp : p.Prime) (hp2 : p % 2 = 1) (hk : 0 < k) :
    dq (p ^ k) = cc p k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp1 : ¬ p ∣ 1 := Nat.Prime.not_dvd_one hp
  have hppos : 0 < p := hp.pos
  have hpow : p ^ (j + 1) = p ^ j * p := pow_succ p j
  have hdiv : p ^ (j + 1) / 4 / p = p ^ j / 4 := by
    rw [Nat.div_div_eq_div_mul, hpow]
    exact Nat.mul_div_mul_right (p ^ j) 4 hppos
  have hleg : cnt (p ^ (j + 1)) (p ^ (j + 1) / 4) + p ^ j / 4 = p ^ (j + 1) / 4 := by
    have h := legendre_pow p (j + 1) 1 (p ^ (j + 1) / 4) hp hp1 hk
    rw [mul_one, dq_prime_pow_aux1 (p ^ (j + 1) / 4 / p),
      dq_prime_pow_aux1 (p ^ (j + 1) / 4), hdiv] at h
    exact h
  have htot : (p ^ (j + 1)).totient = p ^ j * (p - 1) := Nat.totient_prime_pow_succ hp j
  have htp : (p ^ (j + 1)).totient + p ^ j = p ^ (j + 1) := by
    have h1 : p - 1 + 1 = p := by omega
    calc (p ^ (j + 1)).totient + p ^ j = p ^ j * (p - 1) + p ^ j := by rw [htot]
      _ = p ^ j * (p - 1 + 1) := by ring
      _ = p ^ j * p := by rw [h1]
      _ = p ^ (j + 1) := hpow.symm
  have hP2 : p ^ j % 2 = 1 := dq_prime_pow_aux2 p j hp2
  have hmm : p ^ (j + 1) % 4 = p ^ j % 4 * (p % 4) % 4 := by
    rw [hpow]
    exact Nat.mul_mod (p ^ j) p 4
  have hdq : dq (p ^ (j + 1)) =
      4 * (cnt (p ^ (j + 1)) (p ^ (j + 1) / 4) : ℤ) - ((p ^ (j + 1)).totient : ℤ) := rfl
  have hcc : cc p (j + 1) =
      if p % 4 = 1 then 0 else if p ^ (j + 1) % 4 = 1 then 2 else -2 := rfl
  rw [hdq, hcc]
  have hP4 : p ^ j % 4 = 1 ∨ p ^ j % 4 = 3 := by omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with h4 | h4
  · rw [if_pos h4]
    rcases hP4 with h5 | h5
    · rw [h5, h4] at hmm
      omega
    · rw [h5, h4] at hmm
      omega
  · have hn1 : ¬ p % 4 = 1 := by omega
    rw [if_neg hn1]
    rcases hP4 with h5 | h5
    · rw [h5, h4] at hmm
      have hn2 : ¬ p ^ (j + 1) % 4 = 1 := by omega
      rw [if_neg hn2]
      omega
    · rw [h5, h4] at hmm
      have hy2 : p ^ (j + 1) % 4 = 1 := by omega
      rw [if_pos hy2]
      omega

lemma dq_step_aux1 (a m : ℕ) (ha : 1 < a) (ha2 : a % 2 = 1) :
    (m % 4 = 1 → cnt a (m * a / 4) = (m / 4) * a.totient + cnt a (a / 4)) ∧
    (m % 4 = 3 → cnt a (m * a / 4) + cnt a (a / 4) = (m / 4) * a.totient + a.totient) := by
  constructor
  · intro hm
    obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 1 := ⟨m / 4, by omega⟩
    subst hq
    have hq4 : (4 * q + 1) / 4 = q := by omega
    have h2 : (4 * q + 1) * a = 4 * (q * a) + a := by ring
    have h1 : (4 * q + 1) * a / 4 = q * a + a / 4 := by
      rw [h2]
      omega
    rw [hq4, h1, period]
  · intro hm
    obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 3 := ⟨m / 4, by omega⟩
    subst hq
    have hq4 : (4 * q + 3) / 4 = q := by omega
    have h2 : (4 * q + 3) * a = 4 * (q * a) + 3 * a := by ring
    have h1 : (4 * q + 3) * a / 4 = q * a + 3 * a / 4 := by
      rw [h2]
      omega
    have h4 := reflect a (3 * a / 4) (by omega) (by omega)
    have h5 : a - 1 - 3 * a / 4 = a / 4 := by omega
    rw [h5] at h4
    rw [hq4, h1, period]
    omega

lemma dq_step_aux2 (p Q P F X CN CQ CP T Qt : ℕ)
    (hL : CN + CP = CQ) (htot : T = Qt * F) (hsum : Qt + P = Q)
    (hp2 : p % 2 = 1) (hP2 : P % 2 = 1) (hQmod : Q % 4 = (P % 4) * (p % 4) % 4)
    (hA1 : Q % 4 = 1 → CQ = (Q / 4) * F + X)
    (hA3 : Q % 4 = 3 → CQ + X = (Q / 4) * F + F)
    (hB1 : P % 4 = 1 → CP = (P / 4) * F + X)
    (hB3 : P % 4 = 3 → CP + X = (P / 4) * F + F) :
    4 * (CN : ℤ) - (T : ℤ) =
      (if p % 4 = 1 then 0 else if Q % 4 = 1 then 2 else -2 : ℤ) * (4 * (X : ℤ) - (F : ℤ)) := by
  obtain ⟨q1, hq1⟩ : ∃ q1, Q / 4 = q1 := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q2, P / 4 = q2 := ⟨_, rfl⟩
  rw [hq1] at hA1 hA3
  rw [hq2] at hB1 hB3
  have hLz : (CN : ℤ) + (CP : ℤ) = (CQ : ℤ) := by exact_mod_cast hL
  have htotz : (T : ℤ) = (Qt : ℤ) * (F : ℤ) := by exact_mod_cast htot
  have hsumz : (Qt : ℤ) + (P : ℤ) = (Q : ℤ) := by exact_mod_cast hsum
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hP4 : P % 4 = 1 ∨ P % 4 = 3 := by omega
  rcases hp4 with h | h <;> rcases hP4 with h2 | h2
  · rw [h2, h] at hQmod
    have hQn : Q = 4 * q1 + 1 := by omega
    have hPn : P = 4 * q2 + 1 := by omega
    have e1 := hA1 (by omega)
    have e2 := hB1 h2
    have hQz : (Q : ℤ) = 4 * (q1 : ℤ) + 1 := by exact_mod_cast hQn
    have hPz : (P : ℤ) = 4 * (q2 : ℤ) + 1 := by exact_mod_cast hPn
    have e1z : (CQ : ℤ) = (q1 : ℤ) * (F : ℤ) + (X : ℤ) := by exact_mod_cast e1
    have e2z : (CP : ℤ) = (q2 : ℤ) * (F : ℤ) + (X : ℤ) := by exact_mod_cast e2
    rw [if_pos h]
    linear_combination 4 * hLz - htotz - (F : ℤ) * hsumz + (F : ℤ) * hPz - (F : ℤ) * hQz
      + 4 * e1z - 4 * e2z
  · rw [h2, h] at hQmod
    have hQn : Q = 4 * q1 + 3 := by omega
    have hPn : P = 4 * q2 + 3 := by omega
    have e1 := hA3 (by omega)
    have e2 := hB3 h2
    have hQz : (Q : ℤ) = 4 * (q1 : ℤ) + 3 := by exact_mod_cast hQn
    have hPz : (P : ℤ) = 4 * (q2 : ℤ) + 3 := by exact_mod_cast hPn
    have e1z : (CQ : ℤ) + (X : ℤ) = (q1 : ℤ) * (F : ℤ) + (F : ℤ) := by exact_mod_cast e1
    have e2z : (CP : ℤ) + (X : ℤ) = (q2 : ℤ) * (F : ℤ) + (F : ℤ) := by exact_mod_cast e2
    rw [if_pos h]
    linear_combination 4 * hLz - htotz - (F : ℤ) * hsumz + (F : ℤ) * hPz - (F : ℤ) * hQz
      + 4 * e1z - 4 * e2z
  · rw [h2, h] at hQmod
    have hQn : Q = 4 * q1 + 3 := by omega
    have hPn : P = 4 * q2 + 1 := by omega
    have e1 := hA3 (by omega)
    have e2 := hB1 h2
    have hQz : (Q : ℤ) = 4 * (q1 : ℤ) + 3 := by exact_mod_cast hQn
    have hPz : (P : ℤ) = 4 * (q2 : ℤ) + 1 := by exact_mod_cast hPn
    have e1z : (CQ : ℤ) + (X : ℤ) = (q1 : ℤ) * (F : ℤ) + (F : ℤ) := by exact_mod_cast e1
    have e2z : (CP : ℤ) = (q2 : ℤ) * (F : ℤ) + (X : ℤ) := by exact_mod_cast e2
    have hne : ¬ p % 4 = 1 := by omega
    have hne2 : ¬ Q % 4 = 1 := by omega
    rw [if_neg hne, if_neg hne2]
    linear_combination 4 * hLz - htotz - (F : ℤ) * hsumz + (F : ℤ) * hPz - (F : ℤ) * hQz
      + 4 * e1z - 4 * e2z
  · rw [h2, h] at hQmod
    have hQn : Q = 4 * q1 + 1 := by omega
    have hPn : P = 4 * q2 + 3 := by omega
    have e1 := hA1 (by omega)
    have e2 := hB3 h2
    have hQz : (Q : ℤ) = 4 * (q1 : ℤ) + 1 := by exact_mod_cast hQn
    have hPz : (P : ℤ) = 4 * (q2 : ℤ) + 3 := by exact_mod_cast hPn
    have e1z : (CQ : ℤ) = (q1 : ℤ) * (F : ℤ) + (X : ℤ) := by exact_mod_cast e1
    have e2z : (CP : ℤ) + (X : ℤ) = (q2 : ℤ) * (F : ℤ) + (F : ℤ) := by exact_mod_cast e2
    have hne : ¬ p % 4 = 1 := by omega
    have hQ1 : Q % 4 = 1 := by omega
    rw [if_neg hne, if_pos hQ1]
    linear_combination 4 * hLz - htotz - (F : ℤ) * hsumz + (F : ℤ) * hPz - (F : ℤ) * hQz
      + 4 * e1z - 4 * e2z

lemma dq_step (p k a : ℕ) (hp : p.Prime) (hp2 : p % 2 = 1) (hpa : ¬ p ∣ a) (hk : 0 < k)
    (ha : 1 < a) (ha2 : a % 2 = 1) : dq (p ^ k * a) = cc p k * dq a := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hQ : p ^ (j + 1) = p ^ j * p := pow_succ p j
  have hL := legendre_pow p (j + 1) a (p ^ (j + 1) * a / 4) hp hpa hk
  have hdiv : p ^ (j + 1) * a / 4 / p = p ^ j * a / 4 := by
    have h1 : p ^ (j + 1) * a = p * (p ^ j * a) := by
      rw [hQ]
      ring
    rw [h1, Nat.div_div_eq_div_mul, Nat.mul_comm 4 p, ← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ hp.pos]
  rw [hdiv] at hL
  have hcop : (p ^ (j + 1)).Coprime a :=
    Nat.Coprime.pow_left (j + 1) ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpa)
  have htot : (p ^ (j + 1) * a).totient = (p ^ (j + 1)).totient * a.totient :=
    Nat.totient_mul hcop
  have hsum : (p ^ (j + 1)).totient + p ^ j = p ^ (j + 1) := by
    rw [Nat.totient_prime_pow_succ hp]
    obtain ⟨t, ht⟩ : ∃ t, p = t + 1 := ⟨p - 1, by have := hp.pos; omega⟩
    rw [ht]
    simp only [Nat.add_sub_cancel]
    ring
  have hP2 : p ^ j % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_iff.mpr hp2).pow)
  have hQmod : p ^ (j + 1) % 4 = (p ^ j % 4) * (p % 4) % 4 := by
    rw [hQ]
    exact Nat.mul_mod _ _ _
  have hA := dq_step_aux1 a (p ^ (j + 1)) ha ha2
  have hB := dq_step_aux1 a (p ^ j) ha ha2
  unfold dq cc
  exact dq_step_aux2 p (p ^ (j + 1)) (p ^ j) a.totient (cnt a (a / 4))
    (cnt (p ^ (j + 1) * a) (p ^ (j + 1) * a / 4)) (cnt a (p ^ (j + 1) * a / 4))
    (cnt a (p ^ j * a / 4)) (p ^ (j + 1) * a).totient (p ^ (j + 1)).totient
    hL htot hsum hp2 hP2 hQmod hA.1 hA.2 hB.1 hB.2

lemma tw_step_aux1 (p k : ℕ) (hp2 : p % 2 = 1) : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by
  induction k with
  | zero =>
    left
    simp
  | succ n ih =>
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    have h6 : p ^ n * p % 4 = (p ^ n % 4) * (p % 4) % 4 := Nat.mul_mod _ _ _
    rw [pow_succ]
    rcases ih with h | h <;> rcases h4 with h5 | h5 <;> rw [h, h5] at h6 <;> omega

lemma tw_step_aux2 (N : ℕ) (h : ¬ ∀ q ∈ N.primeFactors, q % 4 = 3) : tw N = 0 := by
  unfold tw
  rw [if_neg h]

lemma tw_step_aux3 (N : ℕ) (h : ∀ q ∈ N.primeFactors, q % 4 = 3) (h1 : N % 4 = 1) :
    tw N = 2 ^ N.primeFactors.card := by
  unfold tw
  rw [if_pos h, if_pos h1]

lemma tw_step_aux4 (N : ℕ) (h : ∀ q ∈ N.primeFactors, q % 4 = 3) (h1 : ¬ N % 4 = 1) :
    tw N = -(2 ^ N.primeFactors.card) := by
  unfold tw
  rw [if_pos h, if_neg h1]

lemma tw_step_aux5 (p k : ℕ) (h : p % 4 = 1) : cc p k = 0 := by
  unfold cc
  rw [if_pos h]

lemma tw_step_aux6 (p k : ℕ) (h : ¬ p % 4 = 1) (h1 : p ^ k % 4 = 1) : cc p k = 2 := by
  unfold cc
  rw [if_neg h, if_pos h1]

lemma tw_step_aux7 (p k : ℕ) (h : ¬ p % 4 = 1) (h1 : ¬ p ^ k % 4 = 1) : cc p k = -2 := by
  unfold cc
  rw [if_neg h, if_neg h1]

lemma tw_step (p k a : ℕ) (hp : p.Prime) (hp2 : p % 2 = 1) (hpa : ¬ p ∣ a) (hk : 0 < k)
    (ha : 0 < a) (ha2 : a % 2 = 1) : tw (p ^ k * a) = cc p k * tw a := by
  have hk0 : k ≠ 0 := by omega
  have hpk0 : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp ha
  have hpf : (p ^ k * a).primeFactors = insert p a.primeFactors := by
    rw [Nat.primeFactors_mul hpk0 ha0, Nat.primeFactors_prime_pow hk0 hp, Finset.singleton_union]
  have hnot : p ∉ a.primeFactors := by
    intro hmem
    exact hpa (Nat.mem_primeFactors.mp hmem).2.1
  have hcard : (p ^ k * a).primeFactors.card = a.primeFactors.card + 1 := by
    rw [hpf, Finset.card_insert_of_notMem hnot]
  have hall : (∀ q ∈ (p ^ k * a).primeFactors, q % 4 = 3) ↔
      (p % 4 = 3 ∧ ∀ q ∈ a.primeFactors, q % 4 = 3) := by
    rw [hpf]
    exact Finset.forall_mem_insert p a.primeFactors (fun q => q % 4 = 3)
  have hpk4 := tw_step_aux1 p k hp2
  have hmm : p ^ k * a % 4 = (p ^ k % 4) * (a % 4) % 4 := Nat.mul_mod _ _ _
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases hp4 with c1 | c3
  · have hno : ¬ (∀ q ∈ (p ^ k * a).primeFactors, q % 4 = 3) := by
      rw [hall]
      intro hh
      have hh1 := hh.1
      omega
    rw [tw_step_aux2 _ hno, tw_step_aux5 p k c1, zero_mul]
  · have hne : ¬ p % 4 = 1 := by omega
    by_cases hA : ∀ q ∈ a.primeFactors, q % 4 = 3
    · have hyes : ∀ q ∈ (p ^ k * a).primeFactors, q % 4 = 3 := hall.mpr ⟨c3, hA⟩
      rcases hpk4 with e1 | e3
      · rcases ha4 with f1 | f3
        · rw [e1, f1] at hmm
          have g : p ^ k * a % 4 = 1 := by omega
          rw [tw_step_aux3 _ hyes g, tw_step_aux6 p k hne e1, tw_step_aux3 a hA f1, hcard]
          ring
        · rw [e1, f3] at hmm
          have g : ¬ p ^ k * a % 4 = 1 := by omega
          have f : ¬ a % 4 = 1 := by omega
          rw [tw_step_aux4 _ hyes g, tw_step_aux6 p k hne e1, tw_step_aux4 a hA f, hcard]
          ring
      · have e : ¬ p ^ k % 4 = 1 := by omega
        rcases ha4 with f1 | f3
        · rw [e3, f1] at hmm
          have g : ¬ p ^ k * a % 4 = 1 := by omega
          rw [tw_step_aux4 _ hyes g, tw_step_aux7 p k hne e, tw_step_aux3 a hA f1, hcard]
          ring
        · rw [e3, f3] at hmm
          have g : p ^ k * a % 4 = 1 := by omega
          have f : ¬ a % 4 = 1 := by omega
          rw [tw_step_aux3 _ hyes g, tw_step_aux7 p k hne e, tw_step_aux4 a hA f, hcard]
          ring
    · have hno : ¬ (∀ q ∈ (p ^ k * a).primeFactors, q % 4 = 3) := by
        rw [hall]
        intro hh
        exact hA hh.2
      rw [tw_step_aux2 _ hno, tw_step_aux2 a hA, mul_zero]

lemma dq_eq_tw_aux1 : tw 1 = 1 := by
  unfold tw
  simp

lemma dq_eq_tw (N : ℕ) (h1 : 1 < N) (h2 : N % 2 = 1) : dq N = tw N := by
  revert h1 h2
  refine Nat.recOnPrimePow (motive := fun M => 1 < M → M % 2 = 1 → dq M = tw M) ?_ ?_ ?_ N
  · intro h1 h2
    omega
  · intro h1 h2
    omega
  · intro a p n hp hpa hn ih h1 h2
    have hn0 : n ≠ 0 := by omega
    have hodd : Odd (p ^ n * a) := Nat.odd_iff.mpr h2
    have hodd2 := Nat.odd_mul.mp hodd
    have hp2 : p % 2 = 1 := Nat.odd_iff.mp ((Nat.odd_pow_iff hn0).mp hodd2.1)
    have ha2 : a % 2 = 1 := Nat.odd_iff.mp hodd2.2
    have hapos : 0 < a := by omega
    by_cases ha1 : a = 1
    · subst ha1
      have e0 : p ^ n * 1 = p ^ n := Nat.mul_one _
      have e1 := dq_prime_pow p n hp hp2 hn
      have e2 := tw_step p n 1 hp hp2 hpa hn hapos ha2
      rw [e0, dq_eq_tw_aux1] at e2
      rw [e0, e1, e2, mul_one]
    · have hagt : 1 < a := by omega
      rw [dq_step p n a hp hp2 hpa hn hagt ha2, tw_step p n a hp hp2 hpa hn hapos ha2,
        ih hagt ha2]

lemma dq_two_mul (M : ℕ) (hM : 3 ≤ M) (h2 : M % 2 = 1) : dq (2 * M) = - dq M := by
  have hL := legendre_pow 2 1 M (2 * M / 4) Nat.prime_two (by omega) (by omega)
  have e1 : 2 * M / 4 = M / 2 := by omega
  have e2 : M / 2 / 2 = M / 4 := by omega
  rw [pow_one, e1, e2] at hL
  have hR := reflect M (M / 2) (by omega) (by omega)
  have e3 : M - 1 - M / 2 = M / 2 := by omega
  rw [e3] at hR
  have hT : (2 * M).totient = M.totient := Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr h2)
  have hLz : ((cnt (2 * M) (M / 2) : ℕ) : ℤ) + ((cnt M (M / 4) : ℕ) : ℤ)
      = ((cnt M (M / 2) : ℕ) : ℤ) := by
    exact_mod_cast hL
  have hRz : ((cnt M (M / 2) : ℕ) : ℤ) + ((cnt M (M / 2) : ℕ) : ℤ)
      = ((M.totient : ℕ) : ℤ) := by
    exact_mod_cast hR
  unfold dq
  rw [hT, e1]
  linarith

lemma dq_four_dvd_aux1 (m : ℕ) : cnt m 0 = 0 := by
  have h : Finset.Icc 1 0 = (∅ : Finset ℕ) := Finset.Icc_eq_empty (by omega)
  unfold cnt
  rw [h, Finset.filter_empty, Finset.card_empty]

lemma dq_four_dvd_aux2 (m q : ℕ) : cnt m (q * m) = q * m.totient := by
  have h := period m q 0
  have h0 := dq_four_dvd_aux1 m
  have e : q * m + 0 = q * m := by omega
  rw [e, h0] at h
  omega

lemma dq_four_dvd_aux3 (j m : ℕ) (hm : m % 2 = 1) :
    (2 ^ (j + 2) * m).totient = 2 ^ (j + 1) * m.totient := by
  have hc : Nat.Coprime (2 ^ (j + 2)) m :=
    Nat.Coprime.pow_left (j + 2) (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm))
  have h1 : (2 ^ (j + 2)).totient = 2 ^ (j + 1) * (2 - 1) :=
    Nat.totient_prime_pow_succ Nat.prime_two (j + 1)
  rw [Nat.totient_mul hc, h1]
  norm_num

lemma dq_four_dvd_aux4 (j m : ℕ) (hm : m % 2 = 1) (hB : 2 ≤ 2 ^ j * m) :
    4 * cnt (2 ^ (j + 2) * m) (2 ^ j * m) = 2 ^ (j + 1) * m.totient := by
  have hL := legendre_pow 2 (j + 2) m (2 ^ j * m) Nat.prime_two (by omega) (by omega)
  rw [dq_four_dvd_aux2 m (2 ^ j)] at hL
  have e2 : 2 ^ (j + 1) * m.totient = 2 * (2 ^ j * m.totient) := by ring
  have hhalf : 2 * cnt m (2 ^ j * m / 2) = 2 ^ j * m.totient := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp only [pow_zero, one_mul] at hB ⊢
      have hR := reflect m (m / 2) (by omega) (by omega)
      have e3 : m - 1 - m / 2 = m / 2 := by omega
      rw [e3] at hR
      omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have e : 2 ^ (i + 1) * m = 2 * (2 ^ i * m) := by ring
      have e1 : 2 ^ (i + 1) * m / 2 = 2 ^ i * m := by omega
      rw [e1, dq_four_dvd_aux2 m (2 ^ i)]
      ring
  omega

lemma dq_four_dvd (N : ℕ) (h4 : N % 4 = 0) (hN : 8 ≤ N) : dq N = 0 := by
  obtain ⟨k, m, hm, hNe⟩ := Nat.exists_eq_two_pow_mul_odd (show N ≠ 0 by omega)
  have hm2 : m % 2 = 1 := Nat.odd_iff.mp hm
  have hk : 2 ≤ k := by
    by_contra hlt
    rw [not_le] at hlt
    have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · have e0 : 2 ^ 0 * m = m := by ring
      omega
    · have e0 : 2 ^ 1 * m = 2 * m := by ring
      omega
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e : 2 ^ (j + 2) * m = 4 * (2 ^ j * m) := by ring
  have hq : N / 4 = 2 ^ j * m := by omega
  have hB : 2 ≤ 2 ^ j * m := by omega
  have hT := dq_four_dvd_aux3 j m hm2
  have h4m := dq_four_dvd_aux4 j m hm2 hB
  have key : 4 * cnt N (N / 4) = N.totient := by
    rw [hq, hNe, hT]
    exact h4m
  have keyz : (4 : ℤ) * ((cnt N (N / 4) : ℕ) : ℤ) = ((N.totient : ℕ) : ℤ) := by
    exact_mod_cast key
  unfold dq
  linarith

lemma sq_add_one_coprime (N k : ℕ) (hN : 0 < N) (hall : ∀ p ∈ N.primeFactors, p % 4 = 3) :
    N.Coprime ((2 * k) ^ 2 + 1) := by
  apply Nat.coprime_of_dvd
  intro q hq hqN hqd
  have hN0 : N ≠ 0 := by omega
  have h3 : q % 4 = 3 := hall q (Nat.mem_primeFactors.mpr ⟨hq, hqN, hN0⟩)
  have hf : Fact q.Prime := Fact.mk hq
  have hz : (((2 * k) ^ 2 + 1 : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff ((2 * k) ^ 2 + 1) q).mpr hqd
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hz
  have hy : ((2 * k : ℕ) : ZMod q) ^ 2 = -1 := eq_neg_of_add_eq_zero_left hz
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_one hy h3

lemma size_bound_aux1 (N : ℕ) (hN : 0 < N) : ∏ p ∈ N.primeFactors, p ≤ N :=
  Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)

lemma size_bound_aux2 (n : ℕ) : ∀ S : Finset ℕ, S.card = n → (∀ x ∈ S, x % 4 = 3) →
    ∏ i ∈ range n, (4 * i + 3) ≤ ∏ x ∈ S, x := by
  induction n with
  | zero =>
    intro S hS _
    rw [Finset.card_eq_zero] at hS
    subst hS
    simp
  | succ n ih =>
    intro S hS hmod
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image S (fun x : ℕ => x) hne
    have hcard : (S.erase m).card = n := by
      rw [Finset.card_erase_of_mem hm]
      omega
    have ih2 := ih (S.erase m) hcard
      (fun x hx => hmod x (Finset.mem_of_mem_erase hx))
    have h1 : S.card ≤ (range ((m + 1) / 4)).card := by
      apply Finset.card_le_card_of_injOn (fun x : ℕ => x / 4)
      · intro x hx
        have hx2 : x ∈ S := Finset.mem_coe.mp hx
        have hle : x ≤ m := hmax x hx2
        have hx3 : x % 4 = 3 := hmod x hx2
        have hlt : x / 4 < (m + 1) / 4 := by omega
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr hlt)
      · intro x hx y hy hxy
        have hx3 : x % 4 = 3 := hmod x (Finset.mem_coe.mp hx)
        have hy3 : y % 4 = 3 := hmod y (Finset.mem_coe.mp hy)
        have hxy2 : x / 4 = y / 4 := hxy
        omega
    rw [Finset.card_range] at h1
    have hmge : 4 * n + 3 ≤ m := by omega
    have hprod : m * ∏ x ∈ S.erase m, x = ∏ x ∈ S, x :=
      Finset.mul_prod_erase S (fun x => x) hm
    calc ∏ i ∈ range (n + 1), (4 * i + 3)
        = (∏ i ∈ range n, (4 * i + 3)) * (4 * n + 3) := Finset.prod_range_succ _ _
      _ ≤ (∏ x ∈ S.erase m, x) * m := Nat.mul_le_mul ih2 hmge
      _ = m * ∏ x ∈ S.erase m, x := Nat.mul_comm _ _
      _ = ∏ x ∈ S, x := hprod

lemma size_bound_aux3 (j : ℕ) : ∀ t : ℕ, t + 1 = 2 ^ (j + 1) →
    36 * (4 * t ^ 2 + 1) < ∏ i ∈ range (j + 3), (4 * i + 3) := by
  induction j with
  | zero =>
    intro t ht
    have h2 : (2 : ℕ) ^ (0 + 1) = 2 := by norm_num
    have ht1 : t = 1 := by omega
    subst ht1
    norm_num [Finset.prod_range_succ]
  | succ j ih =>
    intro t ht
    have hpow : (2 : ℕ) ^ (j + 1 + 1) = 2 * 2 ^ (j + 1) := by ring
    have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    obtain ⟨s, hs⟩ : ∃ s, s + 1 = 2 ^ (j + 1) := ⟨2 ^ (j + 1) - 1, by omega⟩
    have hts : t = 2 * s + 1 := by omega
    have ih2 := ih s hs
    subst hts
    have hprod : ∏ i ∈ range (j + 1 + 3), (4 * i + 3) =
        (∏ i ∈ range (j + 3), (4 * i + 3)) * (4 * (j + 3) + 3) := by
      have he : j + 1 + 3 = j + 3 + 1 := by omega
      rw [he, Finset.prod_range_succ]
    have h9 : 9 * (∏ i ∈ range (j + 3), (4 * i + 3)) ≤
        (∏ i ∈ range (j + 3), (4 * i + 3)) * (4 * (j + 3) + 3) := by
      rw [Nat.mul_comm 9]
      exact Nat.mul_le_mul_left _ (by omega)
    have hsq : s ≤ s * s := Nat.le_mul_self s
    have hq : 4 * (2 * s + 1) ^ 2 + 1 ≤ 9 * (4 * s ^ 2 + 1) := by
      nlinarith [hsq, Nat.zero_le (s * s)]
    rw [hprod]
    calc 36 * (4 * (2 * s + 1) ^ 2 + 1)
        ≤ 36 * (9 * (4 * s ^ 2 + 1)) := Nat.mul_le_mul_left 36 hq
      _ = 9 * (36 * (4 * s ^ 2 + 1)) := by ring
      _ < 9 * (∏ i ∈ range (j + 3), (4 * i + 3)) := by omega
      _ ≤ (∏ i ∈ range (j + 3), (4 * i + 3)) * (4 * (j + 3) + 3) := h9

lemma size_bound (N : ℕ) (hN : 0 < N) (hall : ∀ p ∈ N.primeFactors, p % 4 = 3)
    (hw : 3 ≤ N.primeFactors.card) :
    36 * (4 * (2 ^ (N.primeFactors.card - 2) - 1) ^ 2 + 1) < N := by
  have h1 := size_bound_aux1 N hN
  have h2 := size_bound_aux2 N.primeFactors.card N.primeFactors rfl hall
  obtain ⟨j, hj⟩ : ∃ j, N.primeFactors.card = j + 3 :=
    ⟨N.primeFactors.card - 3, by omega⟩
  rw [hj] at h2
  rw [hj]
  have he : j + 3 - 2 = j + 1 := by omega
  rw [he]
  have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have h3 := size_bound_aux3 j (2 ^ (j + 1) - 1) (by omega)
  exact lt_of_lt_of_le h3 (le_trans h2 h1)

lemma extras_odd_aux1 (N : ℕ) (hN : 37 ≤ N) (hall : ∀ p ∈ N.primeFactors, p % 4 = 3) :
    ∃ K : ℕ, 2 ^ N.primeFactors.card ≤ 4 * K ∧ ∀ k : ℕ, k < K → 36 * (4 * k ^ 2 + 1) < N := by
  by_cases hw : N.primeFactors.card ≤ 2
  · refine ⟨1, ?_, ?_⟩
    · exact le_trans (Nat.pow_le_pow_right (by norm_num) hw) (by norm_num)
    · intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      exact lt_of_lt_of_le (by norm_num) hN
  · rw [not_le] at hw
    have hsz := size_bound N (by omega) hall (by omega)
    refine ⟨2 ^ (N.primeFactors.card - 2), ?_, ?_⟩
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, N.primeFactors.card = j + 2 :=
        ⟨N.primeFactors.card - 2, by omega⟩
      have h1 : j + 2 - 2 = j := by omega
      have h2 : 2 ^ (j + 2) = 4 * 2 ^ j := by ring
      have h3 : 2 ^ N.primeFactors.card = 4 * 2 ^ (N.primeFactors.card - 2) := by
        rw [hj, h1, h2]
      exact le_of_eq h3
    · intro k hk
      have hpos : 0 < 2 ^ (N.primeFactors.card - 2) := by positivity
      have hk1 : k ≤ 2 ^ (N.primeFactors.card - 2) - 1 := by omega
      have hk2 : k ^ 2 ≤ (2 ^ (N.primeFactors.card - 2) - 1) ^ 2 := Nat.pow_le_pow_left hk1 2
      omega

lemma extras_odd_aux2 (c d K : ℕ) (hd : 0 < d) :
    ((Finset.range K).image (fun k : ℕ => c + d * k ^ 2)).card = K := by
  have hinj : Function.Injective (fun k : ℕ => c + d * k ^ 2) := by
    intro a b h
    have h1 : c + d * a ^ 2 = c + d * b ^ 2 := h
    have h2 : d * a ^ 2 = d * b ^ 2 := by omega
    have h3 : a ^ 2 = b ^ 2 := Nat.eq_of_mul_eq_mul_left hd h2
    exact Nat.pow_left_injective (by norm_num : (2 : ℕ) ≠ 0) h3
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

lemma extras_odd (N : ℕ) (hN : 61 ≤ N) (h4 : N % 4 = 3)
    (hall : ∀ p ∈ N.primeFactors, p % 4 = 3) :
    ∃ B : Finset ℕ, (∀ b ∈ B, N / 4 < b ∧ b < N ∧ N.Coprime b ∧ 144 * b < 37 * N) ∧
      2 ^ N.primeFactors.card ≤ 4 * B.card := by
  obtain ⟨K, hK, hbound⟩ := extras_odd_aux1 N (by omega) hall
  refine ⟨(Finset.range K).image (fun k : ℕ => (N + 1) / 4 + 1 * k ^ 2), ?_, ?_⟩
  · intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨k, hk, hkb⟩ := hb
    rw [Finset.mem_range] at hk
    have hkb2 : (N + 1) / 4 + 1 * k ^ 2 = b := hkb
    have hb1 := hbound k hk
    have hsq : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    have hcop := sq_add_one_coprime N k (by omega) hall
    have h4b : 4 * b = N + ((2 * k) ^ 2 + 1) := by omega
    have h5 : N.Coprime (4 * b) := by
      rw [h4b]
      exact Nat.coprime_self_add_right.mpr hcop
    have h6 : N.Coprime b := Nat.Coprime.coprime_mul_left_right h5
    exact ⟨by omega, by omega, h6, by omega⟩
  · have hc := extras_odd_aux2 ((N + 1) / 4) 1 K (by norm_num)
    rw [hc]
    exact hK

lemma extras_even (M : ℕ) (hM : 37 ≤ M) (h4 : M % 4 = 1)
    (hall : ∀ p ∈ M.primeFactors, p % 4 = 3) :
    ∃ B : Finset ℕ, (∀ b ∈ B, 2 * M / 4 < b ∧ b < 2 * M ∧ (2 * M).Coprime b ∧
        144 * b < 37 * (2 * M)) ∧
      2 ^ M.primeFactors.card ≤ 4 * B.card := by
  obtain ⟨K, hK, hbound⟩ := extras_odd_aux1 M hM hall
  refine ⟨(Finset.range K).image (fun k : ℕ => (M + 1) / 2 + 2 * k ^ 2), ?_, ?_⟩
  · intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨k, hk, hkb⟩ := hb
    rw [Finset.mem_range] at hk
    have hkb2 : (M + 1) / 2 + 2 * k ^ 2 = b := hkb
    have hb1 := hbound k hk
    have hsq : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    have hcop := sq_add_one_coprime M k (by omega) hall
    have h2b : 2 * b = M + ((2 * k) ^ 2 + 1) := by omega
    have h5 : M.Coprime (2 * b) := by
      rw [h2b]
      exact Nat.coprime_self_add_right.mpr hcop
    have h6 : M.Coprime b := Nat.Coprime.coprime_mul_left_right h5
    have h7 : Nat.Coprime 2 b := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have h8 : (2 * M).Coprime b := Nat.Coprime.mul_left h7 h6
    exact ⟨by omega, by omega, h8, by omega⟩
  · have hc := extras_odd_aux2 ((M + 1) / 2) 2 K (by norm_num)
    rw [hc]
    exact hK

/-- For every `N ≥ 61` other than 66 there are enough coprime residues below the cutoff:
the first quarter together with a set `B` of extras lying strictly above it. -/
lemma enough (N : ℕ) (hN : 61 ≤ N) (h66 : N ≠ 66) :
    ∃ B : Finset ℕ, (∀ b ∈ B, N / 4 < b ∧ b < N ∧ N.Coprime b ∧ 144 * b < 37 * N) ∧
      (N.totient : ℤ) ≤ 4 * (cnt N (N / 4) : ℤ) + 4 * (B.card : ℤ) := by
  by_cases hodd : N % 2 = 1
  · have hdq : dq N = 4 * (cnt N (N / 4) : ℤ) - (N.totient : ℤ) := rfl
    have h := dq_eq_tw N (by omega) hodd
    have hpos : (0 : ℤ) ≤ 2 ^ N.primeFactors.card := by positivity
    by_cases hall : ∀ p ∈ N.primeFactors, p % 4 = 3
    · by_cases h41 : N % 4 = 1
      · have htw : tw N = 2 ^ N.primeFactors.card := by
          unfold tw
          rw [if_pos hall, if_pos h41]
        refine ⟨∅, by simp, ?_⟩
        rw [Finset.card_empty]
        push_cast
        linarith
      · have htw : tw N = -(2 ^ N.primeFactors.card) := by
          unfold tw
          rw [if_pos hall, if_neg h41]
        obtain ⟨B, hB, hBc⟩ := extras_odd N hN (by omega) hall
        have hBz : (2 : ℤ) ^ N.primeFactors.card ≤ 4 * (B.card : ℤ) := by exact_mod_cast hBc
        exact ⟨B, hB, by linarith⟩
    · have htw : tw N = 0 := by
        unfold tw
        rw [if_neg hall]
      refine ⟨∅, by simp, ?_⟩
      rw [Finset.card_empty]
      push_cast
      linarith
  · by_cases h40 : N % 4 = 0
    · have hdq : dq N = 4 * (cnt N (N / 4) : ℤ) - (N.totient : ℤ) := rfl
      have h := dq_four_dvd N h40 (by omega)
      refine ⟨∅, by simp, ?_⟩
      rw [Finset.card_empty]
      push_cast
      linarith
    · obtain ⟨M, rfl⟩ : ∃ M, N = 2 * M := ⟨N / 2, by omega⟩
      have hdq : dq (2 * M) = 4 * (cnt (2 * M) (2 * M / 4) : ℤ) - ((2 * M).totient : ℤ) := rfl
      have h := dq_two_mul M (by omega) (by omega)
      have hM := dq_eq_tw M (by omega) (by omega)
      have hpos : (0 : ℤ) ≤ 2 ^ M.primeFactors.card := by positivity
      by_cases hall : ∀ p ∈ M.primeFactors, p % 4 = 3
      · by_cases h41 : M % 4 = 1
        · have htw : tw M = 2 ^ M.primeFactors.card := by
            unfold tw
            rw [if_pos hall, if_pos h41]
          obtain ⟨B, hB, hBc⟩ := extras_even M (by omega) h41 hall
          have hBz : (2 : ℤ) ^ M.primeFactors.card ≤ 4 * (B.card : ℤ) := by exact_mod_cast hBc
          exact ⟨B, hB, by linarith⟩
        · have htw : tw M = -(2 ^ M.primeFactors.card) := by
            unfold tw
            rw [if_pos hall, if_neg h41]
          refine ⟨∅, by simp, ?_⟩
          rw [Finset.card_empty]
          push_cast
          linarith
      · have htw : tw M = 0 := by
          unfold tw
          rw [if_neg hall]
        refine ⟨∅, by simp, ?_⟩
        rw [Finset.card_empty]
        push_cast
        linarith

end OMAA262669Aux

theorem OMA.solution : OMA.R_oeis_a262669_R1_H2_R1.H1 := by
  intro n hn
  by_cases h65 : n = 65
  · subst h65
    decide +kernel
  obtain ⟨B, hB, hcard⟩ := OMAA262669Aux.enough (n + 1) (by omega) (by omega)
  have hdisj : Disjoint
      ((Finset.Icc 1 ((n + 1) / 4)).filter fun b => (n + 1).Coprime b) B := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    rw [Finset.mem_filter, Finset.mem_Icc] at h1
    have h3 := (hB b h2).1
    omega
  have key : ∀ S : Finset ℕ,
      (∀ b, (b ∈ (Finset.Icc 1 ((n + 1) / 4)).filter (fun b => (n + 1).Coprime b) ∨ b ∈ B) →
        b ∈ S) → (n + 1).totient ≤ 4 * S.card := by
    intro S hS
    have hsub : ((Finset.Icc 1 ((n + 1) / 4)).filter fun b => (n + 1).Coprime b) ∪ B ⊆ S :=
      fun b hb => hS b (Finset.mem_union.mp hb)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hle
    have hle2 : OMAA262669Aux.cnt (n + 1) ((n + 1) / 4) + B.card ≤ S.card := hle
    omega
  apply key
  intro b hb
  rw [Finset.mem_filter, Finset.mem_Icc]
  rcases hb with h | h
  · rw [Finset.mem_filter, Finset.mem_Icc] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨⟨h1, by omega⟩, h3, OMAA262669Aux.cutoff (n + 1) b (by omega)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hB b h
    exact ⟨⟨by omega, by omega⟩, h3, OMAA262669Aux.cutoff (n + 1) b h4⟩
