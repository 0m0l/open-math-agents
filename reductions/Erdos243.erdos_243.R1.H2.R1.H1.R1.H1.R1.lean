import OMAReductions.R_Erdos243_erdos_243_R1_H2_R1_H1_R1

namespace OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R1_H1_R1

/-- Exclude a primitive orbit with no cancellation. -/
def H1 : Prop :=
  ∀ (a c b : ℕ → ℕ),
    (∀ n, 3 ≤ a n ∧ 0 < b n ∧ b n < c n) →
    (∀ k : ℕ, ∃ N, ∀ n ≥ N, k * b n < c n) →
    (∀ n,
      let m := c n + b n
      let x := a n * a n * b n
      let q := x / m
      0 < q ∧ a (n + 1) = a n * a n - a n + 1 - q ∧
        c (n + 1) = m ∧ b (n + 1) = x % m ∧ Nat.gcd (c n) (b n) = 1) →
    False

/-- Exclude a primitive orbit with infinitely many cancellations and arbitrarily
late intervals of any prescribed length without cancellation. -/
def H2 : Prop :=
  ∀ (a c b : ℕ → ℕ),
    (∀ n, 3 ≤ a n ∧ 0 < b n ∧ b n < c n) →
    (∀ k : ℕ, ∃ N, ∀ n ≥ N, k * b n < c n) →
    (∀ n,
      let m := c n + b n
      let x := a n * a n * b n
      let q := x / m
      let r := x % m
      let g := Nat.gcd m r
      0 < q ∧ a (n + 1) = a n * a n - a n + 1 - q ∧
        m = g * c (n + 1) ∧ r = g * b (n + 1) ∧ Nat.gcd (c n) (b n) = 1) →
    (∀ N, ∃ n ≥ N, c (n + 1) < c n) →
    (∀ L N, ∃ n ≥ N, ∀ i, n ≤ i → i < n + L → c i ≤ c (i + 1)) →
    False

theorem main : H1 → H2 → OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2
  unfold OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R1.H1
  intro a c d ha hc _hd hrec1 hrec2 hclose hsub _hgap _hdiverges
  obtain ⟨T, hT⟩ := hsub
  obtain ⟨K, hK⟩ := hclose 1
  let D (i : ℕ) := a i * a i - a i + 1 - a (i + 1)
  have hD (i : ℕ) (hi : T ≤ i) : 0 < D i := by
    have ht := hT i hi
    dsimp only [D]
    omega
  have hInt (i : ℕ) (hi : T ≤ i) :
      (a i : ℤ) * a i * ((c (i + 1) : ℤ) - c i) =
        (D i : ℤ) * c (i + 1) + ((c (i + 2) : ℤ) - c (i + 1)) := by
    have hcast : (D i : ℤ) = (a i : ℤ) * a i - a i + 1 - a (i + 1) :=
      OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R1.defect_cast (le_of_lt (hT i hi))
    have key :=
      OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R1.increment_identity hrec1 hrec2 i
    rw [hcast]
    linear_combination -key
  have hpos (i : ℕ) (hi : T ≤ i) : c i < c (i + 1) := by
    have hNat : 1 ≤ D i := hD i hi
    have hDZ : (1 : ℤ) ≤ (D i : ℤ) := by exact_mod_cast hNat
    have hc2 : (0 : ℤ) < (c (i + 2) : ℤ) := by exact_mod_cast (hc (i + 2))
    have hmul : (c (i + 1) : ℤ) ≤ (D i : ℤ) * c (i + 1) := by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hDZ (show (0 : ℤ) ≤ (c (i + 1) : ℤ) by positivity)
    have hprod : 0 < (a i : ℤ) * a i * ((c (i + 1) : ℤ) - c i) := by
      linarith only [hInt i hi, hmul, hc2]
    by_contra! hle
    have hleZ : (c (i + 1) : ℤ) ≤ c i := by exact_mod_cast hle
    have hsq : (0 : ℤ) ≤ (a i : ℤ) * a i := by positivity
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hsq (sub_nonpos.mpr hleZ))) hprod

  let S := T + K + 3
  let A (n : ℕ) := a (S + n)
  let C (n : ℕ) := c (S + n)
  let B (n : ℕ) := c (S + n + 1) - c (S + n)
  have hTS (n : ℕ) : T ≤ S + n := by
    dsimp only [S]
    omega
  have hA (n : ℕ) : 3 ≤ A n := by
    have hs : 3 ≤ S + n := by
      dsimp only [S]
      omega
    exact le_trans hs (ha.id_le (S + n))
  have hB (n : ℕ) : 0 < B n ∧ B n < C n := by
    have hp := hpos (S + n) (hTS n)
    have hs : K ≤ S + n := by
      dsimp only [S]
      omega
    have hb := (hK (S + n) hs).1
    rw [one_mul] at hb
    change 0 < c (S + n + 1) - c (S + n) ∧
      c (S + n + 1) - c (S + n) < c (S + n)
    omega
  have hCstep (n : ℕ) : C (n + 1) = C n + B n := by
    have hp := hpos (S + n) (hTS n)
    change c (S + n + 1) = c (S + n) + (c (S + n + 1) - c (S + n))
    omega
  have hslowC (k : ℕ) : ∃ N, ∀ n ≥ N, k * B n < C n := by
    obtain ⟨N, hN⟩ := hclose k
    exact ⟨N, fun n hn => (hN (S + n) (by omega)).1⟩
  have hraw (n : ℕ) :
      A n * A n * B n = C (n + 1) * D (S + n) + B (n + 1) := by
    have h0 := hInt (S + n) (hTS n)
    have hsub0 : c (S + n) ≤ c (S + n + 1) := (hpos (S + n) (hTS n)).le
    have hsub1 : c (S + n + 1) ≤ c (S + n + 2) :=
      (hpos (S + n + 1) (hTS (n + 1))).le
    have hz :
        ((A n * A n * B n : ℕ) : ℤ) =
          ((C (n + 1) * D (S + n) + B (n + 1) : ℕ) : ℤ) := by
      change
        ((a (S + n) * a (S + n) * (c (S + n + 1) - c (S + n)) : ℕ) : ℤ) =
          ((c (S + n + 1) * D (S + n) +
            (c (S + n + 2) - c (S + n + 1)) : ℕ) : ℤ)
      push_cast [Nat.cast_sub hsub0, Nat.cast_sub hsub1]
      linear_combination h0
    exact_mod_cast hz

  have quotient_remainder {x m q r : ℕ}
      (hm : 0 < m) (hr : r < m) (hx : x = m * q + r) :
      x / m = q ∧ x % m = r := by
    have he : m * (x / m) + x % m = x := by
      simpa only [Nat.mul_comm] using (Nat.div_add_mod x m)
    have hs := Nat.mod_lt x hm
    have hq : x / m = q := by
      rcases lt_trichotomy (x / m) q with h | h | h
      · have hle := Nat.mul_le_mul_left m (show x / m + 1 ≤ q by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
      · exact h
      · have hle := Nat.mul_le_mul_left m (show q + 1 ≤ x / m by omega)
        rw [Nat.mul_add, Nat.mul_one] at hle
        omega
    rw [hq] at he
    exact ⟨hq, by omega⟩

  let G (n : ℕ) := Nat.gcd (C n) (B n)
  let u (n : ℕ) := C n / G n
  let v (n : ℕ) := B n / G n
  have hCfac (n : ℕ) : G n * u n = C n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left (C n) (B n))
  have hBfac (n : ℕ) : G n * v n = B n := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_right (C n) (B n))
  have hG (n : ℕ) : 0 < G n := by
    apply Nat.pos_of_ne_zero
    intro hz
    have he := hBfac n
    rw [hz, zero_mul] at he
    exact (ne_of_gt (hB n).1) he.symm
  have hprimitive (n : ℕ) : Nat.gcd (u n) (v n) = 1 := by
    apply mul_left_cancel₀ (ne_of_gt (hG n))
    calc
      G n * Nat.gcd (u n) (v n) = Nat.gcd (G n * u n) (G n * v n) := by
        rw [Nat.gcd_mul_left]
      _ = G n := by rw [hCfac n, hBfac n]
      _ = G n * 1 := (Nat.mul_one _).symm
  have hreduce (n k : ℕ) (hh : k * B n < C n) : k * v n < u n := by
    by_contra! hle
    have hs := Nat.mul_le_mul_left (G n) hle
    have hv : G n * (k * v n) = k * B n := by
      rw [← hBfac n]
      ring
    rw [hCfac n, hv] at hs
    exact (not_le_of_gt hh) hs
  have hstate (n : ℕ) : 3 ≤ A n ∧ 0 < v n ∧ v n < u n := by
    refine ⟨hA n, Nat.pos_of_ne_zero ?_, ?_⟩
    · intro hz
      have he := hBfac n
      rw [hz, mul_zero] at he
      exact (ne_of_gt (hB n).1) he.symm
    · have hh : 1 * B n < C n := by simpa only [one_mul] using (hB n).2
      simpa only [one_mul] using hreduce n 1 hh
  have hslow (k : ℕ) : ∃ N, ∀ n ≥ N, k * v n < u n := by
    obtain ⟨N, hN⟩ := hslowC k
    exact ⟨N, fun n hn => hreduce n k (hN n hn)⟩

  let m (n : ℕ) := u n + v n
  let x (n : ℕ) := A n * A n * v n
  let r (n : ℕ) := x n % m n
  let g (n : ℕ) := Nat.gcd (m n) (r n)
  have hnorm (n : ℕ) :
      x n / m n = D (S + n) ∧ G n * m n = C (n + 1) ∧ G n * r n = B (n + 1) := by
    have hm : G n * m n = C (n + 1) := by
      change G n * (u n + v n) = C (n + 1)
      rw [Nat.mul_add, hCfac n, hBfac n, hCstep n]
    have hx : G n * x n = A n * A n * B n := by
      change G n * (A n * A n * v n) = A n * A n * B n
      rw [← hBfac n]
      ring
    have hmp : 0 < m n := by
      have hv := (hstate n).2.1
      change 0 < u n + v n
      omega
    have hdiv : m n * (x n / m n) + r n = x n := by
      change m n * (x n / m n) + x n % m n = x n
      simpa only [Nat.mul_comm] using (Nat.div_add_mod (x n) (m n))
    have he : A n * A n * B n = C (n + 1) * (x n / m n) + G n * r n := by
      calc
        _ = G n * x n := hx.symm
        _ = G n * (m n * (x n / m n) + r n) :=
          congrArg (fun t : ℕ => G n * t) hdiv.symm
        _ = C (n + 1) * (x n / m n) + G n * r n := by
          rw [← hm]
          ring
    have hrlt : G n * r n < C (n + 1) := by
      rw [← hm]
      exact mul_lt_mul_of_pos_left (Nat.mod_lt (x n) hmp) (hG n)
    have hcp : 0 < C (n + 1) := lt_trans (hB (n + 1)).1 (hB (n + 1)).2
    obtain ⟨hq0, hr0⟩ := quotient_remainder hcp (hB (n + 1)).2 (hraw n)
    obtain ⟨hq1, hr1⟩ := quotient_remainder hcp hrlt he
    exact ⟨hq1.symm.trans hq0, hm, hr1.symm.trans hr0⟩
  have hGstep (n : ℕ) : G (n + 1) = G n * g n := by
    obtain ⟨_, hm, hr⟩ := hnorm n
    change Nat.gcd (C (n + 1)) (B (n + 1)) = G n * Nat.gcd (m n) (r n)
    rw [← hm, ← hr, Nat.gcd_mul_left]
  have htrans (n : ℕ) :
      0 < x n / m n ∧ A (n + 1) = A n * A n - A n + 1 - x n / m n ∧
        m n = g n * u (n + 1) ∧ r n = g n * v (n + 1) ∧
        Nat.gcd (u n) (v n) = 1 := by
    obtain ⟨hq, hm, hr⟩ := hnorm n
    refine ⟨?_, ?_, ?_, ?_, hprimitive n⟩
    · rw [hq]
      exact hD (S + n) (hTS n)
    · rw [hq]
      change a (S + n + 1) = a (S + n) * a (S + n) - a (S + n) + 1 -
        (a (S + n) * a (S + n) - a (S + n) + 1 - a (S + n + 1))
      have ht := hT (S + n) (hTS n)
      omega
    · apply mul_left_cancel₀ (ne_of_gt (hG n))
      calc
        G n * m n = C (n + 1) := hm
        _ = G (n + 1) * u (n + 1) := (hCfac (n + 1)).symm
        _ = G n * (g n * u (n + 1)) := by rw [hGstep n, Nat.mul_assoc]
    · apply mul_left_cancel₀ (ne_of_gt (hG n))
      calc
        G n * r n = B (n + 1) := hr
        _ = G (n + 1) * v (n + 1) := (hBfac (n + 1)).symm
        _ = G n * (g n * v (n + 1)) := by rw [hGstep n, Nat.mul_assoc]

  have hgpos (n : ℕ) : 1 ≤ g n := by
    have hp := hG (n + 1)
    rw [hGstep n] at hp
    by_contra! hz
    have he : g n = 0 := by omega
    rw [he, mul_zero] at hp
    exact (lt_irrefl 0) hp
  have hunit (n : ℕ) : u n ≤ u (n + 1) ↔ g n = 1 := by
    have hm := (htrans n).2.2.1
    change u n + v n = g n * u (n + 1) at hm
    constructor
    · intro hle
      by_contra hne
      have hg2 : 2 ≤ g n := by
        have hp := hgpos n
        omega
      have hmul := Nat.mul_le_mul_right (u (n + 1)) hg2
      have hb := (hstate n).2.2
      omega
    · intro he
      rw [he, one_mul] at hm
      omega

  by_cases hstable : ∃ M, ∀ n ≥ M, u n ≤ u (n + 1)
  · obtain ⟨M, hM⟩ := hstable
    refine h1 (fun n => A (M + n)) (fun n => u (M + n)) (fun n => v (M + n))
      (fun n => hstate (M + n)) ?_ ?_
    · intro k
      obtain ⟨N, hN⟩ := hslow k
      exact ⟨N, fun n hn => hN (M + n) (by omega)⟩
    · intro n
      obtain ⟨hq, ha', hm', hr', hc'⟩ := htrans (M + n)
      have hg' := (hunit (M + n)).mp (hM (M + n) (by omega))
      rw [hg', one_mul] at hm' hr'
      change 0 < x (M + n) / m (M + n) ∧
        A (M + n + 1) = A (M + n) * A (M + n) - A (M + n) + 1 -
          x (M + n) / m (M + n) ∧
        u (M + n + 1) = m (M + n) ∧ v (M + n + 1) = r (M + n) ∧
        Nat.gcd (u (M + n)) (v (M + n)) = 1
      exact ⟨hq, ha', hm'.symm, hr'.symm, hc'⟩
  · have hdrop : ∀ N, ∃ n ≥ N, u (n + 1) < u n := by
      intro N
      by_contra hn
      apply hstable
      exact ⟨N, fun n hnN => le_of_not_gt (fun hlt => hn ⟨n, hnN, hlt⟩)⟩
    have hCmono : Monotone C := monotone_nat_of_le_succ (fun n => by
      rw [hCstep n]
      omega)
    have hGmono : Monotone G := monotone_nat_of_le_succ (fun n => by
      rw [hGstep n]
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (G n) (hgpos n))
    have hblock (s L : ℕ) (h : ∀ i ≥ s, (2 * L + 1) * B i < C i) :
        C (s + L) < 2 * C s := by
      let k := 2 * L + 1
      have hsum (j : ℕ) (hj : j ≤ L) :
          k * C (s + j) ≤ k * C s + j * C (s + L) := by
        induction j with
        | zero => simp
        | succ j ih =>
          have hp := ih (by omega)
          have hinc : k * B (s + j) ≤ C (s + L) :=
            le_trans (h (s + j) (by omega)).le (hCmono (by omega))
          change k * C (s + j + 1) ≤ k * C s + (j + 1) * C (s + L)
          rw [hCstep (s + j), Nat.mul_add k (C (s + j)) (B (s + j)),
            Nat.add_mul j 1 (C (s + L)), Nat.one_mul]
          omega
      have hs := hsum L le_rfl
      have hk : k = (L + 1) + L := by
        dsimp only [k]
        omega
      have he : k * C (s + L) = (L + 1) * C (s + L) + L * C (s + L) := by
        rw [hk, Nat.add_mul]
      have hle : (L + 1) * C (s + L) ≤ k * C s := by omega
      have hlt : k * C s < (L + 1) * (2 * C s) := by
        have heq : (L + 1) * (2 * C s) = k * C s + C s := by
          dsimp only [k]
          ring
        rw [heq]
        have hp : 0 < C s := hc (S + s)
        omega
      by_contra! hcontra
      exact (not_le_of_gt (lt_of_le_of_lt hle hlt)) (Nat.mul_le_mul_left (L + 1) hcontra)
    have hquiet (L N : ℕ) :
        ∃ s ≥ N, ∀ i, s ≤ i → i < s + L → u i ≤ u (i + 1) := by
      obtain ⟨J, hJ⟩ := hslowC (2 * L + 1)
      have hex : ∃ z : ℕ, ∃ s ≥ max N J, u s = z :=
        ⟨u (max N J), max N J, le_rfl, rfl⟩
      obtain ⟨s, hs, hsz⟩ := Nat.find_spec hex
      have hmin : u s ≤ u (s + L) := by
        rw [hsz]
        exact Nat.find_min' hex ⟨s + L, by omega, rfl⟩
      have hsJ : J ≤ s := le_trans (le_max_right _ _) hs
      have hbound := hblock s L (fun i hi => hJ i (le_trans hsJ hi))
      refine ⟨s, le_trans (le_max_left _ _) hs, ?_⟩
      intro i hsi hi
      by_contra! hd
      have hne : g i ≠ 1 := fun he => (not_lt_of_ge ((hunit i).mpr he)) hd
      have hgi : 2 ≤ g i := by
        have hp := hgpos i
        omega
      have hGtwo : 2 * G s ≤ G (s + L) := by
        calc
          _ ≤ 2 * G i := Nat.mul_le_mul_left 2 (hGmono hsi)
          _ ≤ G i * g i := by
            rw [Nat.mul_comm 2 (G i)]
            exact Nat.mul_le_mul_left (G i) hgi
          _ = G (i + 1) := (hGstep i).symm
          _ ≤ G (s + L) := hGmono (by omega)
      have hcontra : 2 * C s ≤ C (s + L) := by
        calc
          _ = (2 * G s) * u s := by rw [Nat.mul_assoc, hCfac s]
          _ ≤ G (s + L) * u (s + L) := Nat.mul_le_mul hGtwo hmin
          _ = _ := hCfac (s + L)
      exact (not_le_of_gt hbound) hcontra
    exact h2 A u v hstate hslow htrans hdrop hquiet

end OMA.R_Erdos243_erdos_243_R1_H2_R1_H1_R1_H1_R1
