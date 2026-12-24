import OMAReductions.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Credit: @jaltez
-- Proves H1 of mo-342609.R1.H1.R2.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1:
-- No odd square u with 5 prime factors {3, 17, p, q, r} (59 <= p < q < r) satisfies
-- sigma 1 u = u + u.totient under the reduction hypotheses.
-- Using sigma(3^4) = 121 | sigma(u) = u + phi(u) forces 121 | (51*P + 32*Q), and the
-- upper/lower sigma bounds restrict (p, q, r) to a single prime triple (79, 233, 937),
-- where u.factorization 79 = 2 forces 7 | sigma(79^2) | (51*P + 32*Q), contradiction.

namespace OMA.P_mo_342609_H1_5pf

open ArithmeticFunction Finset

private def sigPow : ℕ → ℕ → ℕ
  | _, 0 => 1
  | x, k + 1 => Nat.add 1 (Nat.mul x (sigPow x k))

private def minE (x : ℕ) : ℕ :=
  if Nat.beq (Nat.mod x 4) 1 then 8 else if Nat.beq (Nat.mod x 8) 3 then 4 else 2

private def isPrimeAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if Nat.blt n (Nat.mul d d) then true
    else if Nat.beq (Nat.mod n d) 0 then false
    else isPrimeAux n fuel (Nat.add d 2)

private def isPrimeB (n : ℕ) : Bool :=
  if Nat.blt n 2 then false
  else if Nat.beq n 2 then true
  else if Nat.beq (Nat.mod n 2) 0 then false
  else isPrimeAux n 250 3

private def upperB (p q r : ℕ) : Bool :=
  let P := Nat.mul (Nat.mul p q) r
  let Q := Nat.mul (Nat.mul (Nat.sub p 1) (Nat.sub q 1)) (Nat.sub r 1)
  Nat.blt (Nat.mul (Nat.mul 1296 Q) (Nat.add (Nat.mul 51 P) (Nat.mul 32 Q)))
    (Nat.mul (Nat.mul 104907 P) P)

private def lowerB (p q r ep eq er : ℕ) : Bool :=
  let P := Nat.mul (Nat.mul p q) r
  let Q := Nat.mul (Nat.mul (Nat.sub p 1) (Nat.sub q 1)) (Nat.sub r 1)
  Nat.ble (Nat.mul (Nat.mul (Nat.mul (Nat.mul 896820816001 (sigPow p ep)) (sigPow q eq)) (sigPow r er)) P)
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul 11079144171 (Nat.pow p ep)) (Nat.pow q eq)) (Nat.pow r er))
      (Nat.add (Nat.mul 51 P) (Nat.mul 32 Q)))

private def div121B (p q r : ℕ) : Bool :=
  let P := Nat.mul (Nat.mul p q) r
  let Q := Nat.mul (Nat.mul (Nat.sub p 1) (Nat.sub q 1)) (Nat.sub r 1)
  Nat.beq (Nat.mod (Nat.add (Nat.mul 51 P) (Nat.mul 32 Q)) 121) 0

private def mod3B (p q r : ℕ) : Bool :=
  (Nat.beq (Nat.mod p 3) 1 && Nat.beq (Nat.mod q 3) 1) ||
  (Nat.beq (Nat.mod p 3) 1 && Nat.beq (Nat.mod r 3) 1) ||
  (Nat.beq (Nat.mod q 3) 1 && Nat.beq (Nat.mod r 3) 1)

private def checkRStep (p q ep eq r : ℕ) : Bool :=
  if Nat.beq (Nat.mod r 11) 1 then true
  else if !div121B p q r then true
  else if !mod3B p q r then true
  else if !upperB p q r then true
  else if !isPrimeB r then true
  else if !lowerB p q r ep eq 2 then true
  else (Nat.beq p 79 && Nat.beq q 233 && Nat.beq r 937)

private def checkR (p q ep eq : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, r =>
    if checkRStep p q ep eq r then checkR p q ep eq fuel (Nat.add r 1) else false

private def checkPQ (p q : ℕ) : Bool :=
  if Nat.beq (Nat.mod q 11) 1 || !isPrimeB q then true
  else
    let ep := minE p
    let eq := minE q
    let Ppq := Nat.mul p q
    let Qpq := Nat.mul (Nat.sub p 1) (Nat.sub q 1)
    let pe := Nat.pow p ep
    let qe := Nat.pow q eq
    let lhs := Nat.mul (Nat.mul (Nat.mul 896820816001 (sigPow p ep)) (sigPow q eq)) Ppq
    let rhs := Nat.mul (Nat.mul (Nat.mul 11079144171 pe) qe) (Nat.add (Nat.mul 51 Ppq) (Nat.mul 32 Qpq))
    if Nat.ble rhs lhs then true
    else
      let A := Nat.mul (Nat.mul (Nat.mul 1296 Qpq) 51) Ppq
      let B := Nat.mul (Nat.mul (Nat.mul 1296 Qpq) Qpq) 32
      let C := Nat.mul (Nat.mul 104907 Ppq) Ppq
      if Nat.ble (Nat.add A B) C then false
      else
        let D := Nat.sub (Nat.add A B) C
        let rMax := Nat.div (Nat.add A (Nat.mul 2 B)) D
        let gap := Nat.sub rhs lhs
        let num := Nat.add lhs (Nat.mul (Nat.mul (Nat.mul (Nat.mul 11079144171 pe) qe) 32) Qpq)
        let rMin := Nat.div num gap
        let rLo := if Nat.blt (Nat.add q 1) rMin then rMin else Nat.add q 1
        if Nat.blt rMax rLo then true
        else checkR p q ep eq (Nat.add (Nat.sub rMax rLo) 1) rLo

private def checkP (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, q =>
    if !upperB p q q then true
    else if checkPQ p q then checkP p fuel (Nat.add q 1) else false

private def checkAllStep (p : ℕ) : Bool :=
  if Nat.beq (Nat.mod p 11) 1 || !isPrimeB p then true
  else checkP p 2000 (Nat.add p 1)

private def checkAll : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, p =>
    if checkAllStep p then checkAll fuel (Nat.add p 1) else false

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
private theorem all_checked : checkAll 108 59 = true := by
  decide +kernel

private lemma nadd (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nmod (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma npow (a b : ℕ) : Nat.pow a b = a ^ b := by
  induction b with
  | zero => rfl
  | succ k ih => rw [pow_succ, ← ih]; rfl

private lemma nbeq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.beq_eq.mp hb) h

private lemma sigPow_eq (x : ℕ) : ∀ k : ℕ, sigPow x k = ∑ i ∈ Finset.range (k + 1), x ^ i
  | 0 => by simp [sigPow]
  | k + 1 => by
    rw [sigPow, nadd, nmul, sigPow_eq x k, Finset.mul_sum]
    rw [show ∑ i ∈ Finset.range (k + 1 + 1), x ^ i =
      (∑ i ∈ Finset.range (k + 1), x ^ (i + 1)) + x ^ 0 from Finset.sum_range_succ' _ _]
    simp only [pow_zero, pow_succ', add_comm]

private lemma isPrimeAux_of_prime {n : ℕ} (hn : n.Prime) :
    ∀ fuel d : ℕ, 2 ≤ d → isPrimeAux n fuel d = true
  | 0, _, _ => rfl
  | fuel + 1, d, hd => by
    unfold isPrimeAux
    simp only [nmul, nmod, nadd]
    by_cases h1 : Nat.blt n (d * d) = true
    · simp only [h1, ↓reduceIte]
    · simp only [h1]
      have h1' : d * d ≤ n := by
        simp only [Nat.blt_eq, not_lt] at h1
        exact h1
      have h2 : Nat.beq (n % d) 0 = false := by
        refine nbeq_false fun hmod => ?_
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        rcases hn.eq_one_or_self_of_dvd d hdvd with rfl | rfl
        · omega
        · have hn2 : 2 ≤ d := hn.two_le
          nlinarith
      simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact isPrimeAux_of_prime hn fuel (d + 2) (by omega)

private lemma prime_imp_isPrimeB {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  unfold isPrimeB
  simp only [nmod]
  have hp2 : 2 ≤ p := hp.two_le
  have hlt : Nat.blt p 2 = false := by
    cases hb : Nat.blt p 2
    · rfl
    · have := Nat.blt_eq.mp hb; omega
  simp only [hlt, Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : p = 2
  · subst h2; rfl
  · have hbeq : Nat.beq p 2 = false := nbeq_false h2
    have hmod : Nat.beq (p % 2) 0 = false := by
      refine nbeq_false fun hm => ?_
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero hm
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h <;> omega
    simp only [hbeq, hmod, Bool.false_eq_true, ↓reduceIte]
    exact isPrimeAux_of_prime hp 250 3 (by omega)

private lemma upper_mono {P1 Q1 P2 Q2 : ℕ} (hP1 : 0 < P1) (_hP2 : 0 < P2)
    (hle : Q1 * P2 ≤ Q2 * P1)
    (h : 1296 * Q2 * (51 * P2 + 32 * Q2) < 104907 * P2 * P2) :
    1296 * Q1 * (51 * P1 + 32 * Q1) < 104907 * P1 * P1 := by
  have h1 : Q1 * P2 * (51 * P1 * P2 + 32 * (Q1 * P2)) ≤
      Q2 * P1 * (51 * P1 * P2 + 32 * (Q2 * P1)) :=
    Nat.mul_le_mul hle (Nat.add_le_add_left (Nat.mul_le_mul_left 32 hle) _)
  have h2 : 1296 * Q1 * (51 * P1 + 32 * Q1) * (P2 * P2) <
      104907 * P1 * P1 * (P2 * P2) := by
    calc
      1296 * Q1 * (51 * P1 + 32 * Q1) * (P2 * P2)
        = 1296 * (Q1 * P2 * (51 * P1 * P2 + 32 * (Q1 * P2))) := by ring
      _ ≤ 1296 * (Q2 * P1 * (51 * P1 * P2 + 32 * (Q2 * P1))) := Nat.mul_le_mul_left 1296 h1
      _ = P1 * P1 * (1296 * Q2 * (51 * P2 + 32 * Q2)) := by ring
      _ < P1 * P1 * (104907 * P2 * P2) := Nat.mul_lt_mul_of_pos_left h (Nat.mul_pos hP1 hP1)
      _ = 104907 * P1 * P1 * (P2 * P2) := by ring
  exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)

private lemma upperB_mono {p1 q1 r1 p2 q2 r2 : ℕ}
    (hp1 : 0 < p1) (hq1 : 0 < q1) (hr1 : 0 < r1)
    (hp : p1 ≤ p2) (hq : q1 ≤ q2) (hr : r1 ≤ r2)
    (h : upperB p2 q2 r2 = true) : upperB p1 q1 r1 = true := by
  simp only [upperB, nadd, nmul, nsub, Nat.blt_eq] at h ⊢
  have hp2 : 0 < p2 := by omega
  have hq2 : 0 < q2 := by omega
  have hr2 : 0 < r2 := by omega
  have m1 : (p1 - 1) * p2 ≤ (p2 - 1) * p1 := by zify [hp1, hp2]; nlinarith
  have m2 : (q1 - 1) * q2 ≤ (q2 - 1) * q1 := by zify [hq1, hq2]; nlinarith
  have m3 : (r1 - 1) * r2 ≤ (r2 - 1) * r1 := by zify [hr1, hr2]; nlinarith
  have hle : (p1 - 1) * (q1 - 1) * (r1 - 1) * (p2 * q2 * r2) ≤
      (p2 - 1) * (q2 - 1) * (r2 - 1) * (p1 * q1 * r1) := by
    have t1 := Nat.mul_le_mul m1 m2
    have t2 := Nat.mul_le_mul t1 m3
    calc
      (p1 - 1) * (q1 - 1) * (r1 - 1) * (p2 * q2 * r2)
        = ((p1 - 1) * p2) * ((q1 - 1) * q2) * ((r1 - 1) * r2) := by ring
      _ ≤ ((p2 - 1) * p1) * ((q2 - 1) * q1) * ((r2 - 1) * r1) := t2
      _ = (p2 - 1) * (q2 - 1) * (r2 - 1) * (p1 * q1 * r1) := by ring
  exact upper_mono (Nat.mul_pos (Nat.mul_pos hp1 hq1) hr1)
    (Nat.mul_pos (Nat.mul_pos hp2 hq2) hr2) hle h

private lemma checkR_spec {p q ep eq : ℕ} :
    ∀ fuel r0 : ℕ, checkR p q ep eq fuel r0 = true →
      ∀ r : ℕ, r0 ≤ r → r < r0 + fuel →
        r % 11 ≠ 1 → div121B p q r = true → mod3B p q r = true →
        upperB p q r = true → isPrimeB r = true → lowerB p q r ep eq 2 = true →
        p = 79 ∧ q = 233 ∧ r = 937
  | 0, _, _, _, hr1, hr2, _, _, _, _, _, _ => by omega
  | fuel + 1, r0, hchk, r, hr1, hr2, h11, h121, hm3, hup, hpr, hlo => by
    unfold checkR at hchk
    simp only [nadd] at hchk
    split at hchk
    · rename_i hok
      by_cases heq : r = r0
      · subst heq
        unfold checkRStep at hok
        simp only [nmod] at hok
        have b11 : Nat.beq (r % 11) 1 = false := nbeq_false h11
        simp only [b11, h121, hm3, hup, hpr, hlo, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Bool.and_eq_true, Nat.beq_eq] at hok
        exact ⟨hok.1.1, hok.1.2, hok.2⟩
      · exact checkR_spec fuel (r0 + 1) hchk r (by omega) (by omega) h11 h121 hm3 hup hpr hlo
    · exact absurd hchk (by decide)

private lemma checkPQ_spec {p q r : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hqr : q < r)
    (hchk : checkPQ p q = true)
    (hq11 : q % 11 ≠ 1) (hqpr : isPrimeB q = true)
    (hr11 : r % 11 ≠ 1) (hrpr : isPrimeB r = true)
    (h121 : div121B p q r = true) (hm3 : mod3B p q r = true)
    (hup : upperB p q r = true) (hlo : lowerB p q r (minE p) (minE q) 2 = true) :
    p = 79 ∧ q = 233 ∧ r = 937 := by
  have hq11b : Nat.beq (q % 11) 1 = false := nbeq_false hq11
  unfold checkPQ at hchk
  simp only [nadd, nmul, nsub, ndiv, nmod, npow] at hchk
  simp only [hq11b, hqpr, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hchk
  set ep := minE p
  set eq := minE q
  set Ppq := p * q
  set Qpq := (p - 1) * (q - 1)
  set pe := p ^ ep
  set qe := q ^ eq
  set lhs := 896820816001 * sigPow p ep * sigPow q eq * Ppq
  set rhs := 11079144171 * pe * qe * (51 * Ppq + 32 * Qpq)
  have hrpos : 0 < r := by omega
  have hPpq_pos : 0 < Ppq := Nat.mul_pos (by omega) (by omega)
  have hQpq_pos : 0 < Qpq := Nat.mul_pos (by omega) (by omega)
  have hsp_pos : 0 < sigPow p ep := by
    rw [sigPow_eq]
    exact Finset.sum_pos (fun i _ => Nat.pow_pos (by omega)) ⟨0, by simp⟩
  have hsq_pos : 0 < sigPow q eq := by
    rw [sigPow_eq]
    exact Finset.sum_pos (fun i _ => Nat.pow_pos (by omega)) ⟨0, by simp⟩
  have hlhs_pos : 0 < lhs :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hsp_pos) hsq_pos) hPpq_pos
  have hlo' : lhs * (1 + r + r * r) * r ≤
      11079144171 * pe * qe * (r * r) * (51 * (Ppq * r) + 32 * (Qpq * (r - 1))) := by
    simp only [lowerB, nadd, nmul, nsub, npow, Nat.ble_eq] at hlo
    have hs2 : sigPow r 2 = 1 + r + r * r := by simp [sigPow]; ring
    have hr2 : r ^ 2 = r * r := sq r
    rw [hs2, hr2] at hlo
    refine Eq.trans_le ?_ (hlo.trans_eq ?_)
    · dsimp only [lhs, Ppq, Qpq, pe, qe]; ring
    · dsimp only [lhs, Ppq, Qpq, pe, qe]; ring
  have hlo_cancel : lhs * (1 + r + r * r) ≤
      11079144171 * pe * qe * r * (51 * (Ppq * r) + 32 * (Qpq * (r - 1))) := by
    refine le_of_mul_le_mul_right ?_ hrpos
    calc
      lhs * (1 + r + r * r) * r
        ≤ 11079144171 * pe * qe * (r * r) * (51 * (Ppq * r) + 32 * (Qpq * (r - 1))) := hlo'
      _ = 11079144171 * pe * qe * r * (51 * (Ppq * r) + 32 * (Qpq * (r - 1))) * r := by ring
  have hlo_expand : lhs * (1 + r + r * r) + 11079144171 * pe * qe * 32 * Qpq * r ≤
      rhs * (r * r) := by
    have heq : 11079144171 * pe * qe * r * (51 * (Ppq * r) + 32 * (Qpq * (r - 1))) +
        11079144171 * pe * qe * 32 * Qpq * r = rhs * (r * r) := by
      zify [show 1 ≤ r by omega]
      dsimp only [rhs]
      push_cast
      ring
    linarith
  have hlhs_lt_rhs : lhs < rhs := by
    have hpos_ex : 0 < lhs * (1 + r) := Nat.mul_pos hlhs_pos (by omega)
    have hsplit : lhs * (1 + r + r * r) = lhs * (1 + r) + lhs * (r * r) := by ring
    have hlo_s : lhs * (1 + r) + lhs * (r * r) + 11079144171 * pe * qe * 32 * Qpq * r ≤
        rhs * (r * r) := by rw [← hsplit]; exact hlo_expand
    have hmul : lhs * (r * r) < rhs * (r * r) := by omega
    exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
  have hble1 : Nat.ble rhs lhs = false := by
    cases hb : Nat.ble rhs lhs
    · rfl
    · have := Nat.ble_eq.mp hb; omega
  simp only [hble1, Bool.false_eq_true, ↓reduceIte] at hchk
  set A := 1296 * Qpq * 51 * Ppq
  set B := 1296 * Qpq * Qpq * 32
  set C := 104907 * Ppq * Ppq
  have hble2 : Nat.ble (A + B) C = false := by
    cases hb : Nat.ble (A + B) C
    · rfl
    · simp only [hb, ↓reduceIte] at hchk
      exact absurd hchk (by decide)
  simp only [hble2, Bool.false_eq_true, ↓reduceIte] at hchk
  have hCAB : C < A + B := by
    by_contra hle
    have : Nat.ble (A + B) C = true := Nat.ble_eq.mpr (by omega)
    rw [this] at hble2
    exact absurd hble2 (by decide)
  set D := A + B - C
  have hDpos : 0 < D := by omega
  set rMax := (A + 2 * B) / D
  set gap := rhs - lhs
  have hgap_pos : 0 < gap := by omega
  set num := lhs + 11079144171 * pe * qe * 32 * Qpq
  set rMin := num / gap
  set rLo := if Nat.blt (q + 1) rMin then rMin else q + 1
  have hrMin_le : rMin ≤ r := by
    have hmul : num ≤ r * gap := by
      have h1 : num * r ≤ gap * (r * r) := by
        dsimp only [num, gap]
        have hpos_l : 0 < lhs := hlhs_pos
        zify [hlhs_lt_rhs.le] at hlo_expand ⊢
        linarith [show (lhs : ℤ) * (1 + (r : ℤ) + (r : ℤ) * (r : ℤ)) =
          (lhs : ℤ) + (lhs : ℤ) * (r : ℤ) + (lhs : ℤ) * ((r : ℤ) * (r : ℤ)) by ring,
          show ((rhs : ℤ) - (lhs : ℤ)) * ((r : ℤ) * (r : ℤ)) =
          (rhs : ℤ) * ((r : ℤ) * (r : ℤ)) - (lhs : ℤ) * ((r : ℤ) * (r : ℤ)) by ring,
          show ((lhs : ℤ) + 11079144171 * (pe : ℤ) * (qe : ℤ) * 32 * (Qpq : ℤ)) * (r : ℤ) =
          (lhs : ℤ) * (r : ℤ) + 11079144171 * (pe : ℤ) * (qe : ℤ) * 32 * (Qpq : ℤ) * (r : ℤ) by ring]
      have h2 : num * r ≤ r * gap * r := by
        calc num * r ≤ gap * (r * r) := h1
          _ = r * gap * r := by ring
      exact le_of_mul_le_mul_right h2 hrpos
    exact Nat.div_le_of_le_mul (by linarith)
  have hrLo_le : rLo ≤ r := by
    dsimp only [rLo]
    split <;> omega
  have hr_le_rMax : r ≤ rMax := by
    simp only [upperB, nadd, nmul, nsub, Nat.blt_eq] at hup
    have hup' : A * r * (r - 1) + B * (r - 1) * (r - 1) < C * r * r := by
      refine Eq.trans_lt ?_ (hup.trans_eq ?_)
      · dsimp only [A, B, C, Ppq, Qpq]; ring
      · dsimp only [A, B, C, Ppq, Qpq]; ring
    have hBpos : 0 < B := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hQpq_pos) hQpq_pos) (by decide)
    have hDr : D * r < A + 2 * B := by
      have h1 : D * r * r < (A + 2 * B) * r := by
        dsimp only [D]
        zify [show 1 ≤ r by omega, hCAB.le] at hup' hBpos ⊢
        linarith [show ((A : ℤ) + (B : ℤ) - (C : ℤ)) * (r : ℤ) * (r : ℤ) +
          ((A : ℤ) * (r : ℤ) * ((r : ℤ) - 1) + (B : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 1)) =
          ((A : ℤ) + (B : ℤ) - (C : ℤ)) * (r : ℤ) * (r : ℤ) +
          (A : ℤ) * (r : ℤ) * (r : ℤ) - (A : ℤ) * (r : ℤ) +
          (B : ℤ) * (r : ℤ) * (r : ℤ) - 2 * (B : ℤ) * (r : ℤ) + (B : ℤ) by ring,
          show ((A : ℤ) * (r : ℤ) * ((r : ℤ) - 1) + (B : ℤ) * ((r : ℤ) - 1) * ((r : ℤ) - 1)) -
          (C : ℤ) * (r : ℤ) * (r : ℤ) =
          ((A : ℤ) + (B : ℤ) - (C : ℤ)) * (r : ℤ) * (r : ℤ) - ((A : ℤ) + 2 * (B : ℤ)) * (r : ℤ) + (B : ℤ) by ring]
      exact lt_of_mul_lt_mul_right h1 (Nat.zero_le _)
    exact (Nat.le_div_iff_mul_le hDpos).mpr (by rw [mul_comm]; exact hDr.le)
  have hblt_max : Nat.blt rMax rLo = false := by
    cases hb : Nat.blt rMax rLo
    · rfl
    · have := Nat.blt_eq.mp hb; omega
  simp only [hblt_max, Bool.false_eq_true, ↓reduceIte] at hchk
  exact checkR_spec (rMax - rLo + 1) rLo hchk r hrLo_le (by omega) hr11 h121 hm3 hup hrpr hlo

private lemma checkP_spec {p : ℕ} (hp : 2 ≤ p) :
    ∀ fuel q0 : ℕ, 0 < q0 → checkP p fuel q0 = true →
      ∀ q : ℕ, q0 ≤ q → upperB p q q = true → checkPQ p q = true
  | 0, _, _, hchk, _, _, _ => by simp [checkP] at hchk
  | fuel + 1, q0, hq0, hchk, q, hle, hup => by
    unfold checkP at hchk
    simp only [nadd] at hchk
    have hup0 : upperB p q0 q0 = true :=
      upperB_mono (by omega) hq0 hq0 le_rfl hle hle hup
    simp only [hup0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    split at hchk
    · rename_i hcur
      by_cases heq : q = q0
      · subst heq; exact hcur
      · exact checkP_spec hp fuel (q0 + 1) (by omega) hchk q (by omega) hup
    · exact absurd hchk (by decide)

private lemma checkAll_spec :
    ∀ fuel p0 : ℕ, checkAll fuel p0 = true →
      ∀ p : ℕ, p0 ≤ p → p < p0 + fuel → p % 11 ≠ 1 → isPrimeB p = true →
        checkP p 2000 (p + 1) = true
  | 0, _, _, _, hp1, hp2, _, _ => by omega
  | fuel + 1, p0, hchk, p, hp1, hp2, h11, hpr => by
    unfold checkAll at hchk
    simp only [nadd] at hchk
    split at hchk
    · rename_i hok
      by_cases heq : p = p0
      · subst heq
        unfold checkAllStep at hok
        simp only [nmod, nadd] at hok
        have b11 : Nat.beq (p % 11) 1 = false := nbeq_false h11
        simp only [b11, hpr, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hok
        exact hok
      · exact checkAll_spec fuel (p0 + 1) hchk p (by omega) (by omega) h11 hpr
    · exact absurd hchk (by decide)

private lemma pp_upper {x e : ℕ} (hx : x.Prime) :
    (x - 1) * sigma 1 (x ^ e) < x ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow hx]
  have h1 : 1 ≤ x := hx.one_le
  have hsum : (x - 1) * ∑ i ∈ Finset.range (e + 1), x ^ i = x ^ (e + 1) - 1 := by
    induction e + 1 with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hk1 : 1 ≤ x ^ k := Nat.one_le_pow k x h1
      have hk2 : 1 ≤ x ^ (k + 1) := Nat.one_le_pow (k + 1) x h1
      zify [h1, hk1, hk2]
      rw [pow_succ]
      ring
  rw [hsum]
  have hpos : 0 < x ^ (e + 1) := pow_pos hx.pos _
  omega

private lemma pp_lower {x k e : ℕ} (hx : x.Prime) (hke : k ≤ e) :
    sigPow x k * x ^ e ≤ x ^ k * sigma 1 (x ^ e) := by
  rw [sigma_one_apply_prime_pow hx, sigPow_eq]
  obtain ⟨t, rfl⟩ : ∃ t, e = k + t := ⟨e - k, by omega⟩
  have hsub : (∑ i ∈ Finset.range (k + 1), x ^ i) * x ^ t ≤
      ∑ i ∈ Finset.range (k + t + 1), x ^ i := by
    rw [Finset.sum_mul]
    have himg : ∑ i ∈ Finset.range (k + 1), x ^ i * x ^ t =
        ∑ j ∈ (Finset.range (k + 1)).image (· + t), x ^ j := by
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.add_right_cancel h)]
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_add]
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    rw [Finset.mem_range] at hi ⊢
    omega
  calc
    (∑ i ∈ Finset.range (k + 1), x ^ i) * x ^ (k + t)
      = x ^ k * ((∑ i ∈ Finset.range (k + 1), x ^ i) * x ^ t) := by rw [pow_add]; ring
    _ ≤ x ^ k * ∑ i ∈ Finset.range (k + t + 1), x ^ i := Nat.mul_le_mul_left _ hsub

private lemma sort3 {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p q r : ℕ, p < q ∧ q < r ∧ ({a, b, c} : Finset ℕ) = {p, q, r} := by
  rcases lt_or_gt_of_ne hab with h1 | h1
  · rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact ⟨a, b, c, h1, h2, rfl⟩
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · exact ⟨a, c, b, h3, h2, by ext x; simp; tauto⟩
      · exact ⟨c, a, b, h3, h1, by ext x; simp; tauto⟩
  · rcases lt_or_gt_of_ne hac with h2 | h2
    · exact ⟨b, a, c, h1, h2, by ext x; simp; tauto⟩
    · rcases lt_or_gt_of_ne hbc with h3 | h3
      · exact ⟨b, c, a, h3, h2, by ext x; simp; tauto⟩
      · exact ⟨c, b, a, h3, h1, by ext x; simp; tauto⟩

private lemma coprime_pow_of_ne {x y a b : ℕ} (hx : x.Prime) (hy : y.Prime) (hne : x ≠ y) :
    Nat.Coprime (x ^ a) (y ^ b) :=
  ((Nat.coprime_primes hx hy).mpr hne).pow a b

private lemma core5 {p q r a b c d : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp59 : 59 ≤ p) (hpq : p < q) (hqr : q < r)
    (hp11 : p % 11 ≠ 1) (hq11 : q % 11 ≠ 1) (hr11 : r % 11 ≠ 1)
    (hmod3 : (p % 3 = 1 ∧ q % 3 = 1) ∨ (p % 3 = 1 ∧ r % 3 = 1) ∨ (q % 3 = 1 ∧ r % 3 = 1))
    (ha : 8 ≤ a) (hb : minE p ≤ b) (hc : minE q ≤ c) (hd : 2 ≤ d) (hbeven : 2 ∣ b) :
    let u := 3 ^ 4 * (17 ^ a * (p ^ b * (q ^ c * r ^ d)))
    sigma 1 u ≠ u + u.totient := by
  intro u hsig
  have h3p : Nat.Prime 3 := by decide
  have h17p : Nat.Prime 17 := by decide
  have hcop_qr : Nat.Coprime (q ^ c) (r ^ d) := coprime_pow_of_ne hq hr hqr.ne
  have hcop_p_qr : Nat.Coprime (p ^ b) (q ^ c * r ^ d) :=
    (coprime_pow_of_ne hp hq hpq.ne).mul_right (coprime_pow_of_ne hp hr (hpq.trans hqr).ne)
  have hcop_17_pqr : Nat.Coprime (17 ^ a) (p ^ b * (q ^ c * r ^ d)) :=
    (coprime_pow_of_ne h17p hp (by omega)).mul_right
      ((coprime_pow_of_ne h17p hq (by omega)).mul_right (coprime_pow_of_ne h17p hr (by omega)))
  have hcop_3_rest : Nat.Coprime (3 ^ 4) (17 ^ a * (p ^ b * (q ^ c * r ^ d))) :=
    (coprime_pow_of_ne h3p h17p (by decide)).mul_right
      ((coprime_pow_of_ne h3p hp (by omega)).mul_right
        ((coprime_pow_of_ne h3p hq (by omega)).mul_right (coprime_pow_of_ne h3p hr (by omega))))
  have hsig_mul : sigma 1 u =
      121 * (sigma 1 (17 ^ a) * (sigma 1 (p ^ b) * (sigma 1 (q ^ c) * sigma 1 (r ^ d)))) := by
    dsimp only [u]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop_3_rest,
      isMultiplicative_sigma.map_mul_of_coprime hcop_17_pqr,
      isMultiplicative_sigma.map_mul_of_coprime hcop_p_qr,
      isMultiplicative_sigma.map_mul_of_coprime hcop_qr]
    have h121 : sigma 1 (3 ^ 4) = 121 := by
      rw [sigma_one_apply_prime_pow h3p]; decide
    rw [h121]
  have hb1 : 1 ≤ b := by
    have : 2 ≤ minE p := by unfold minE; split <;> [omega; split <;> omega]
    omega
  have hc1 : 1 ≤ c := by
    have : 2 ≤ minE q := by unfold minE; split <;> [omega; split <;> omega]
    omega
  set M := 3 ^ 3 * (17 ^ (a - 1) * (p ^ (b - 1) * (q ^ (c - 1) * r ^ (d - 1))))
  set P := p * q * r
  set Q := (p - 1) * (q - 1) * (r - 1)
  have hMpos : 0 < M :=
    Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.mul_pos (Nat.pow_pos hp.pos) (Nat.mul_pos (Nat.pow_pos hq.pos) (Nat.pow_pos hr.pos))))
  have hu_eq : u = M * (51 * P) := by
    have ha' : 17 ^ a = 17 ^ (a - 1) * 17 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hb' : p ^ b = p ^ (b - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hb1]
    have hc' : q ^ c = q ^ (c - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hc1]
    have hd' : r ^ d = r ^ (d - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    dsimp only [u, M, P]
    rw [ha', hb', hc', hd']
    ring
  have htot_eq : u.totient = M * (32 * Q) := by
    dsimp only [u]
    rw [Nat.totient_mul hcop_3_rest, Nat.totient_mul hcop_17_pqr,
      Nat.totient_mul hcop_p_qr, Nat.totient_mul hcop_qr,
      Nat.totient_prime_pow h3p (by omega),
      Nat.totient_prime_pow h17p (by omega),
      Nat.totient_prime_pow hp hb1,
      Nat.totient_prime_pow hq hc1,
      Nat.totient_prime_pow hr (by omega)]
    dsimp only [M, Q]
    ring
  have hsum_eq : sigma 1 u = M * (51 * P + 32 * Q) := by
    rw [hsig, htot_eq, hu_eq]; ring
  have hcop_M : ∀ x : ℕ, x.Prime → x ≠ 3 → x ≠ 17 → x ≠ p → x ≠ q → x ≠ r → Nat.Coprime x M := by
    intro x hx h3 h17 hxp hxq hxr
    dsimp only [M]
    refine ((Nat.coprime_primes hx h3p).mpr h3).pow_right _ |>.mul_right ?_
    refine ((Nat.coprime_primes hx h17p).mpr h17).pow_right _ |>.mul_right ?_
    refine ((Nat.coprime_primes hx hp).mpr hxp).pow_right _ |>.mul_right ?_
    refine ((Nat.coprime_primes hx hq).mpr hxq).pow_right _ |>.mul_right ?_
    exact ((Nat.coprime_primes hx hr).mpr hxr).pow_right _
  have h121_dvd : 121 ∣ 51 * P + 32 * Q := by
    have h1 : 121 ∣ M * (51 * P + 32 * Q) := by rw [← hsum_eq, hsig_mul]; exact dvd_mul_right _ _
    have h11cop : Nat.Coprime 11 M :=
      hcop_M 11 (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
    have h121cop : Nat.Coprime 121 M := by
      simpa only [show (121 : ℕ) = 11 ^ 2 by decide] using h11cop.pow_left 2
    exact h121cop.dvd_of_dvd_mul_left h1
  have h121B : div121B p q r = true := by
    simp only [div121B, nadd, nmul, nsub, nmod, Nat.beq_eq]
    exact Nat.mod_eq_zero_of_dvd h121_dvd
  have hupB : upperB p q r = true := by
    simp only [upperB, nadd, nmul, nsub, Nat.blt_eq]
    have u17 := pp_upper (e := a) h17p
    have up := pp_upper (e := b) hp
    have uq := pp_upper (e := c) hq
    have ur := pp_upper (e := d) hr
    have hprod : 121 * ((16 * sigma 1 (17 ^ a)) * ((p - 1) * sigma 1 (p ^ b)) *
        ((q - 1) * sigma 1 (q ^ c)) * ((r - 1) * sigma 1 (r ^ d))) <
        121 * (17 ^ (a + 1) * p ^ (b + 1) * q ^ (c + 1) * r ^ (d + 1)) := by
      have t1 := mul_lt_mul'' u17 up (Nat.zero_le _) (Nat.zero_le _)
      have t2 := mul_lt_mul'' t1 uq (Nat.zero_le _) (Nat.zero_le _)
      have t3 := mul_lt_mul'' t2 ur (Nat.zero_le _) (Nat.zero_le _)
      exact Nat.mul_lt_mul_of_pos_left t3 (by decide)
    have hL : 81 * (121 * ((16 * sigma 1 (17 ^ a)) * ((p - 1) * sigma 1 (p ^ b)) *
        ((q - 1) * sigma 1 (q ^ c)) * ((r - 1) * sigma 1 (r ^ d)))) =
        M * (1296 * Q * (51 * P + 32 * Q)) := by
      calc
        81 * (121 * ((16 * sigma 1 (17 ^ a)) * ((p - 1) * sigma 1 (p ^ b)) *
            ((q - 1) * sigma 1 (q ^ c)) * ((r - 1) * sigma 1 (r ^ d))))
          = 1296 * Q * (121 * (sigma 1 (17 ^ a) * (sigma 1 (p ^ b) * (sigma 1 (q ^ c) * sigma 1 (r ^ d))))) := by
            dsimp only [Q]; ring
        _ = 1296 * Q * (M * (51 * P + 32 * Q)) := by rw [← hsig_mul, hsum_eq]
        _ = M * (1296 * Q * (51 * P + 32 * Q)) := by ring
    have hR : 81 * (121 * (17 ^ (a + 1) * p ^ (b + 1) * q ^ (c + 1) * r ^ (d + 1))) =
        M * (104907 * P * P) := by
      have hu' : 81 * (17 ^ a * p ^ b * q ^ c * r ^ d) = M * (51 * P) := by
        rw [← hu_eq]; dsimp only [u]; ring
      calc
        81 * (121 * (17 ^ (a + 1) * p ^ (b + 1) * q ^ (c + 1) * r ^ (d + 1)))
          = 121 * 17 * P * (81 * (17 ^ a * p ^ b * q ^ c * r ^ d)) := by
            simp only [pow_succ, P]; ring
        _ = 121 * 17 * P * (M * (51 * P)) := by rw [hu']
        _ = M * (104907 * P * P) := by ring
    have h81 := Nat.mul_lt_mul_of_pos_left hprod (show 0 < 81 by decide)
    rw [hL, hR] at h81
    exact lt_of_mul_lt_mul_left h81 (Nat.zero_le _)
  have hlow_gen : ∀ ep eq er : ℕ, ep ≤ b → eq ≤ c → er ≤ d → lowerB p q r ep eq er = true := by
    intro ep eq er hbp hcq hdr
    simp only [lowerB, nadd, nmul, nsub, npow, Nat.ble_eq]
    have l17 := pp_lower h17p ha
    have lp := pp_lower hp hbp
    have lq := pp_lower hq hcq
    have lr := pp_lower hr hdr
    have hS17 : sigPow 17 8 = 7411742281 := by decide
    rw [hS17] at l17
    have hprod : 121 * ((7411742281 * 17 ^ a) * (sigPow p ep * p ^ b) *
        (sigPow q eq * q ^ c) * (sigPow r er * r ^ d)) ≤
        121 * ((17 ^ 8 * sigma 1 (17 ^ a)) * (p ^ ep * sigma 1 (p ^ b)) *
        (q ^ eq * sigma 1 (q ^ c)) * (r ^ er * sigma 1 (r ^ d))) := by
      have t1 := Nat.mul_le_mul l17 lp
      have t2 := Nat.mul_le_mul t1 lq
      have t3 := Nat.mul_le_mul t2 lr
      exact Nat.mul_le_mul_left 121 t3
    have h81 := Nat.mul_le_mul_left 81 hprod
    have hL : 81 * (121 * ((7411742281 * 17 ^ a) * (sigPow p ep * p ^ b) *
        (sigPow q eq * q ^ c) * (sigPow r er * r ^ d))) =
        (51 * M) * (896820816001 * sigPow p ep * sigPow q eq * sigPow r er * P) := by
      have hu' : 81 * (17 ^ a * p ^ b * q ^ c * r ^ d) = M * (51 * P) := by
        rw [← hu_eq]; dsimp only [u]; ring
      calc
        81 * (121 * ((7411742281 * 17 ^ a) * (sigPow p ep * p ^ b) *
            (sigPow q eq * q ^ c) * (sigPow r er * r ^ d)))
          = 896820816001 * sigPow p ep * sigPow q eq * sigPow r er *
              (81 * (17 ^ a * p ^ b * q ^ c * r ^ d)) := by ring
        _ = 896820816001 * sigPow p ep * sigPow q eq * sigPow r er * (M * (51 * P)) := by
            rw [hu']
        _ = (51 * M) * (896820816001 * sigPow p ep * sigPow q eq * sigPow r er * P) := by ring
    have hR : 81 * (121 * ((17 ^ 8 * sigma 1 (17 ^ a)) * (p ^ ep * sigma 1 (p ^ b)) *
        (q ^ eq * sigma 1 (q ^ c)) * (r ^ er * sigma 1 (r ^ d)))) =
        (51 * M) * (11079144171 * p ^ ep * q ^ eq * r ^ er * (51 * P + 32 * Q)) := by
      calc
        81 * (121 * ((17 ^ 8 * sigma 1 (17 ^ a)) * (p ^ ep * sigma 1 (p ^ b)) *
            (q ^ eq * sigma 1 (q ^ c)) * (r ^ er * sigma 1 (r ^ d))))
          = 81 * 17 ^ 8 * p ^ ep * q ^ eq * r ^ er *
              (121 * (sigma 1 (17 ^ a) * (sigma 1 (p ^ b) * (sigma 1 (q ^ c) * sigma 1 (r ^ d))))) := by
            ring
        _ = 81 * 17 ^ 8 * p ^ ep * q ^ eq * r ^ er * (M * (51 * P + 32 * Q)) := by
            rw [← hsig_mul, hsum_eq]
        _ = (51 * M) * (11079144171 * p ^ ep * q ^ eq * r ^ er * (51 * P + 32 * Q)) := by
            have : 81 * 17 ^ 8 = 51 * 11079144171 := by decide
            rw [this]; ring
    rw [hL, hR] at h81
    exact le_of_mul_le_mul_left h81 (Nat.mul_pos (by decide) hMpos)
  have hup_ppp : upperB p p p = true :=
    upperB_mono (by omega) (by omega) (by omega) le_rfl hpq.le (hpq.trans hqr).le hupB
  have hp_lt_167 : p < 167 := by
    by_contra hge
    have h167 : upperB 167 167 167 = true :=
      upperB_mono (by decide) (by decide) (by decide) (by omega) (by omega) (by omega) hup_ppp
    exact absurd h167 (by decide)
  have hup_pqq : upperB p q q = true :=
    upperB_mono (by omega) (by omega) (by omega) le_rfl le_rfl hqr.le hupB
  have hmod3B : mod3B p q r = true := by
    simp only [mod3B, nmod, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
    rcases hmod3 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr ⟨h1, h2⟩
  have hchkP : checkP p 2000 (p + 1) = true :=
    checkAll_spec 108 59 all_checked p hp59 (by omega) hp11 (prime_imp_isPrimeB hp)
  have hchkPQ : checkPQ p q = true :=
    checkP_spec (by omega) 2000 (p + 1) (by omega) hchkP q (by omega) hup_pqq
  have huniq : p = 79 ∧ q = 233 ∧ r = 937 :=
    checkPQ_spec (by omega) hpq hqr hchkPQ hq11 (prime_imp_isPrimeB hq)
      hr11 (prime_imp_isPrimeB hr) h121B hmod3B hupB (hlow_gen (minE p) (minE q) 2 hb hc hd)
  obtain ⟨rfl, rfl, rfl⟩ := huniq
  have hmin79 : minE 79 = 2 := by decide
  have hmin233 : minE 233 = 8 := by decide
  have hb_lt_4 : b < 4 := by
    by_contra hge
    have hbad : lowerB 79 233 937 4 8 2 = true :=
      hlow_gen 4 8 2 (by omega) (by omega) hd
    exact absurd hbad (by decide)
  have hb_eq_2 : b = 2 := by
    obtain ⟨k, hk⟩ := hbeven
    omega
  have h7_dvd_sig : 7 ∣ sigma 1 u := by
    rw [hsig_mul, hb_eq_2]
    have h79 : 7 ∣ sigma 1 (79 ^ 2) := by
      rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 79)]
      decide
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h79 _) _) _
  have h7_dvd_sum : 7 ∣ 51 * P + 32 * Q := by
    rw [hsum_eq] at h7_dvd_sig
    have h7cop : Nat.Coprime 7 M :=
      hcop_M 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact h7cop.dvd_of_dvd_mul_left h7_dvd_sig
  exact absurd h7_dvd_sum (by dsimp only [P, Q]; decide)

private theorem H1_proved :
    ∀ u : ℕ, Odd u → IsSquare u → 4 ≤ u.primeFactors.card → 3 ∣ u → ¬ 5 ∣ u →
    ¬ 7 ∣ u → (∃ p ∈ u.primeFactors, p % 3 = 1) →
    (∏ p ∈ u.primeFactors, (p - 1)) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) <
      (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p) →
    ∏ p ∈ u.primeFactors, (p * p + p + 1) ≤
      (∏ p ∈ u.primeFactors, p) * (∏ p ∈ u.primeFactors, p + ∏ p ∈ u.primeFactors, (p - 1)) →
    (∃ p ∈ u.primeFactors, ∃ q ∈ u.primeFactors, p ≠ q ∧ p % 3 = 1 ∧ q % 3 = 1 ∧
      u.factorization p % 3 = 2 ∧ u.factorization q % 3 = 2) →
    (∀ p ∈ u.primeFactors, p % 4 = 1 → u.factorization p % 4 ≠ 2) →
    (∀ p ∈ u.primeFactors, ¬ ((p % 8 = 3 ∧ u.factorization p % 4 = 2) ∨
      (p % 4 = 1 ∧ u.factorization p % 8 = 4))) →
    27 ∣ u → ¬ 11 ∣ u → ¬ 13 ∣ u → u.factorization 3 = 4 →
    (∀ p ∈ u.primeFactors, p % 11 ≠ 1) →
    17 ∣ u → (∀ p ∈ u.primeFactors, p = 3 ∨ p = 17 ∨ 59 ≤ p) →
    u.primeFactors.card = 5 → sigma 1 u ≠ u + u.totient := by
  intro u hodd hsq _ h3d _ _ _ _ _ hA hk hj _ _ _ h4 h1m h17 hall hc5
  have hu0 : u ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  have m3 : 3 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3d, hu0⟩
  have m17 : 17 ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h17, hu0⟩
  have hs : ((u.primeFactors.erase 3).erase 17).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, m17⟩),
      Finset.card_erase_of_mem m3, hc5]
  obtain ⟨x, y, z, hxy, hxz, hyz, hxyz⟩ := Finset.card_eq_three.mp hs
  obtain ⟨p, q, r, hpq, hqr, hsort⟩ := sort3 hxy hxz hyz
  have hS3 : (u.primeFactors.erase 3).erase 17 = {p, q, r} := hxyz.trans hsort
  have hpm : p ∈ (u.primeFactors.erase 3).erase 17 := by rw [hS3]; simp
  have hqm : q ∈ (u.primeFactors.erase 3).erase 17 := by rw [hS3]; simp
  have hrm : r ∈ (u.primeFactors.erase 3).erase 17 := by rw [hS3]; simp
  simp only [Finset.mem_erase] at hpm hqm hrm
  obtain ⟨hp17, hp3, hpu⟩ := hpm
  obtain ⟨hq17, hq3, hqu⟩ := hqm
  obtain ⟨hr17, hr3, hru⟩ := hrm
  have hS : u.primeFactors = {3, 17, p, q, r} := by
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ht
      by_cases a3 : t = 3
      · exact Or.inl a3
      by_cases a17 : t = 17
      · exact Or.inr (Or.inl a17)
      have ht2 : t ∈ (u.primeFactors.erase 3).erase 17 := by
        simp only [Finset.mem_erase]; exact ⟨a17, a3, ht⟩
      rw [hS3] at ht2
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
      tauto
    · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have hp59 : 59 ≤ p := by rcases hall p hpu with h | h | h <;> omega
  obtain ⟨hpr, hpd, -⟩ := Nat.mem_primeFactors.mp hpu
  obtain ⟨hqr', hqd, -⟩ := Nat.mem_primeFactors.mp hqu
  obtain ⟨hrr, hrd, -⟩ := Nat.mem_primeFactors.mp hru
  have hkey : u = 3 ^ 4 * (17 ^ u.factorization 17 * (p ^ u.factorization p *
      (q ^ u.factorization q * r ^ u.factorization r))) := by
    have e := Nat.prod_primeFactors_pow_factorization hu0
    rw [hS,
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
      Finset.prod_pair hqr.ne, h4] at e
    exact e
  obtain ⟨k, hk'⟩ := hsq
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk'; exact hu0 hk'
  have ev : ∀ t, u.factorization t = 2 * k.factorization t := by
    intro t
    rw [hk', Nat.factorization_mul hk0 hk0]
    simp only [Finsupp.coe_add, Pi.add_apply]
    ring
  have hmin : ∀ t ∈ u.primeFactors, minE t ≤ u.factorization t := by
    intro t ht
    obtain ⟨htp, htd, -⟩ := Nat.mem_primeFactors.mp ht
    have h1 : 1 ≤ u.factorization t := (htp.dvd_iff_one_le_factorization hu0).mp htd
    have hev := ev t
    have htk := hk t ht
    have htj := hj t ht
    unfold minE
    simp only [nmod]
    split
    · rename_i h41
      have h41' : t % 4 = 1 := Nat.beq_eq.mp h41
      have := htk h41'
      omega
    · split
      · rename_i h83
        have h83' : t % 8 = 3 := Nat.beq_eq.mp h83
        omega
      · omega
  have ha : 8 ≤ u.factorization 17 := by
    have : minE 17 = 8 := by decide
    have := hmin 17 m17
    omega
  have hb : minE p ≤ u.factorization p := hmin p hpu
  have hc : minE q ≤ u.factorization q := hmin q hqu
  have hd : 2 ≤ u.factorization r := by
    have h1 : 1 ≤ u.factorization r := (hrr.dvd_iff_one_le_factorization hu0).mp hrd
    have := ev r
    omega
  have hbeven : 2 ∣ u.factorization p := ⟨k.factorization p, ev p⟩
  have hmod3 : (p % 3 = 1 ∧ q % 3 = 1) ∨ (p % 3 = 1 ∧ r % 3 = 1) ∨ (q % 3 = 1 ∧ r % 3 = 1) := by
    obtain ⟨t1, ht1, t2, ht2, hne, hm1, hm2, _, _⟩ := hA
    rw [hS] at ht1 ht2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht1 ht2
    rcases ht1 with rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · rcases ht2 with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact absurd rfl hne
      · exact Or.inl ⟨hm1, hm2⟩
      · exact Or.inr (Or.inl ⟨hm1, hm2⟩)
    · rcases ht2 with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact Or.inl ⟨hm2, hm1⟩
      · exact absurd rfl hne
      · exact Or.inr (Or.inr ⟨hm1, hm2⟩)
    · rcases ht2 with rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · exact Or.inr (Or.inl ⟨hm2, hm1⟩)
      · exact Or.inr (Or.inr ⟨hm2, hm1⟩)
      · exact absurd rfl hne
  rw [hkey]
  exact core5 hpr hqr' hrr hp59 hpq hqr (h1m p hpu) (h1m q hqu) (h1m r hru) hmod3 ha hb hc hd hbeven


end OMA.P_mo_342609_H1_5pf

theorem OMA.solution : OMA.R_mo_342609_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_342609_H1_5pf.H1_proved
