import OMAReductions.R_oeis_a402459_R1_H2_R1

/-! The divisor-window and Lucas verifiers are adapted from the accepted proof for lengths
1 through 128. This file supplies separate factorizations, primality certificates and
digit checks for every length from 129 through 160.
Source: https://github.com/lefttosolve2/open-math-agents/blob/a593695072b230d1e4f18db82fae6d1c6499a8d7/proofs/oeis-a402459.R1.H1.lean
-/

namespace OMA.TernaryRepunitExtension

def primePowerProduct (ps : List (ℕ × ℕ)) : ℕ := (ps.map fun pe => pe.1 ^ pe.2).prod

/-- Scan a short suffix first so most rejected candidates need only a few divisions. -/
def hasTwo : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, n => (n != 0) && ((n % 3 == 2) || hasTwo fuel (n / 3))

lemma hasTwo_sound (fuel n : ℕ) (h : hasTwo fuel n = true) : 2 ∈ Nat.digits 3 n := by
  induction fuel generalizing n with
  | zero => simp [hasTwo] at h
  | succ fuel ih =>
    simp only [hasTwo, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq] at h
    obtain ⟨hn, h | h⟩ := h
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hn]
      simp [h]
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 3) hn]
      exact List.mem_cons_of_mem _ (ih _ h)

def acceptable (length repunit d : ℕ) : Bool :=
  let e := repunit / d
  if e % 2 = d % 2 then
    let x := (e - d) / 2
    let ds := Nat.digits 3 (x * x)
    hasTwo 24 (x * x) || decide (2 ∈ ds ∨ ds.length ≠ length)
  else true

/-- Check divisors in the window (4d^2<R<6d^2) by splitting off one prime at a time. -/
def checkPairs (length repunit a : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  if repunit ≤ 4 * a * a ∨
      6 * (a * primePowerProduct ps) * (a * primePowerProduct ps) ≤ repunit then true
  else
    match ps with
    | [] => acceptable length repunit a
    | (p, k) :: rest => (List.range (k + 1)).all fun j =>
          checkPairs length repunit (a * p ^ j) rest

lemma primePowerProduct_pos {ps : List (ℕ × ℕ)} (hp : ∀ pe ∈ ps, pe.1.Prime) :
    0 < primePowerProduct ps := by
  induction ps with
  | nil => decide
  | cons pe ps ih =>
    exact Nat.mul_pos (pow_pos (hp pe (by simp)).pos _)
      (ih fun t ht => hp t (List.mem_cons_of_mem _ ht))

lemma checkPairs_sound (L R : ℕ) {ps : List (ℕ × ℕ)}
    (hp : ∀ pe ∈ ps, pe.1.Prime) {a b : ℕ}
    (hb : b ∣ primePowerProduct ps) (hd : 0 < a * b)
    (hlo : 4 * (a * b) * (a * b) < R) (hhi : R < 6 * (a * b) * (a * b))
    (hcheck : checkPairs L R a ps = true) : acceptable L R (a * b) = true := by
  have hab : a ≤ a * b := Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hd)
  have hba : a * b ≤ a * primePowerProduct ps :=
    Nat.mul_le_mul_left _ (Nat.le_of_dvd (primePowerProduct_pos hp) hb)
  have notBelow : ¬ R ≤ 4 * a * a := by
    have h : 4 * a * a ≤ 4 * (a * b) * (a * b) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 hab) hab
    omega
  have notAbove : ¬ 6 * (a * primePowerProduct ps) * (a * primePowerProduct ps) ≤ R := by
    have h : 6 * (a * b) * (a * b) ≤
        6 * (a * primePowerProduct ps) * (a * primePowerProduct ps) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 6 hba) hba
    omega
  rw [checkPairs.eq_def, if_neg (not_or.mpr ⟨notBelow, notAbove⟩)] at hcheck
  cases ps with
  | nil =>
    have h : b = 1 := Nat.dvd_one.mp hb
    simpa only [h, mul_one] using hcheck
  | cons pe ps =>
    rcases pe with ⟨p, k⟩
    have hprime := hp (p, k) (by simp)
    obtain ⟨c, d, hc, hd', rfl⟩ := Nat.dvd_mul.mp
      (show b ∣ p ^ k * primePowerProduct ps from hb)
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hprime).mp hc
    have hmul : a * (p ^ j * d) = (a * p ^ j) * d := (mul_assoc _ _ _).symm
    rw [hmul] at hd hlo hhi ⊢
    exact checkPairs_sound L R (fun pe he => hp pe (List.mem_cons_of_mem _ he)) hd' hd hlo hhi
      (List.all_eq_true.mp hcheck j (List.mem_range.mpr (by omega)))
termination_by ps.length

lemma parity_dvd {d e s R P x : ℕ} (hprod : d * e = R)
    (hs : s = 1 ∨ s = 2) (hR : s * s * P = R) (he : e = d + 2 * x) :
    ∃ j, d = s * j ∧ j ∣ P := by
  rcases hs with rfl | rfl
  · exact ⟨d, by simp, ⟨e, by simpa using hR.trans hprod.symm⟩⟩
  · have hEven : 2 ∣ d * e := ⟨2 * P, by rw [hprod, ← hR]; ring⟩
    have hdve : 2 ∣ d := by
      rcases Nat.prime_two.dvd_mul.mp hEven with h | h
      · exact h
      · have hdmod := Nat.dvd_iff_mod_eq_zero.mp h
        exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have heve : 2 ∣ e := by rw [he]; exact dvd_add hdve (dvd_mul_right 2 x)
    rcases hdve with ⟨j, hj⟩
    rcases heve with ⟨k, hk⟩
    refine ⟨j, hj, ⟨k, ?_⟩⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4)
    calc
      4 * P = R := hR
      _ = d * e := hprod.symm
      _ = 4 * (j * k) := by rw [hj, hk]; ring

def scale (L : ℕ) : ℕ := if L % 2 = 0 then 2 else 1

lemma verifiedPair {L d e x R : ℕ} {ps : List (ℕ × ℕ)}
    (hps : ∀ pe ∈ ps, pe.1.Prime)
    (hprod : d * e = R) (hR : scale L * scale L * primePowerProduct ps = R)
    (hd : 0 < d) (hlo : 4 * d < e) (hhi : e < 6 * d) (he : e = d + 2 * x)
    (hcheck : checkPairs L R (scale L) ps = true)
    (hlen : (Nat.digits 3 (x * x)).length = L) :
    2 ∈ Nat.digits 3 (x * x) := by
  have hs : scale L = 1 ∨ scale L = 2 := by unfold scale; split <;> simp
  obtain ⟨j, hj, hjdvd⟩ := parity_dvd hprod hs hR he
  have hlo' : 4 * d * d < R := by
    rw [← hprod, mul_comm d e]
    exact Nat.mul_lt_mul_of_pos_right hlo hd
  have hhi' : R < 6 * d * d := by
    rw [← hprod, mul_comm d e]
    exact Nat.mul_lt_mul_of_pos_right hhi hd
  have ht := checkPairs_sound L R hps (a := scale L) hjdvd
    (hj ▸ hd) (hj ▸ hlo') (hj ▸ hhi') hcheck
  rw [← hj] at ht
  have hdv : R / d = e := by rw [← hprod, Nat.mul_div_cancel_left _ hd]
  simp only [acceptable, hdv, if_pos (show e % 2 = d % 2 by omega),
    show (e-d)/2 = x by omega, Bool.or_eq_true, decide_eq_true_eq] at ht
  exact ht.elim (hasTwo_sound _ _) (fun h => h.resolve_right (not_not_intro hlen))

end OMA.TernaryRepunitExtension

/- Binary modular exponentiation and the Lucas certificates follow the verifier
   in Erdos473.erdos_473.variants.finite. -/
namespace OMA.TernaryRepunitExtension

def residue (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e =>
    if e = 0 then 1 % m
    else ((residue m a k (e / 2)) ^ 2 * (if e % 2 = 1 then a else 1)) % m

lemma cast_residue (m a : ℕ) : ∀ k e, e < 2 ^ k →
    (residue m a k e : ZMod m) = (a : ZMod m) ^ e := by
  intro k
  induction k with
  | zero =>
    intro e he
    have hz : e = 0 := by simpa using he
    simp [residue, hz, ZMod.natCast_mod]
  | succ k ih =>
    intro e he
    rw [pow_succ] at he
    have hd : e / 2 < 2 ^ k := by omega
    by_cases hz : e = 0
    · simp [residue, hz, ZMod.natCast_mod]
    rw [residue, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hd, ← pow_mul]
    by_cases h : e % 2 = 1
    · rw [if_pos h, ← pow_succ, show e / 2 * 2 + 1 = e by omega]
    · rw [if_neg h, Nat.cast_one, mul_one, show e / 2 * 2 = e by omega]

lemma certify (p a : ℕ) (fs : List ℕ) (hfs : ∀ q ∈ fs, q.Prime)
    (h : fs.prod = p - 1 ∧ p - 1 < 2 ^ 199 ∧ residue p a 199 (p - 1) = 1 ∧
      fs.all (fun q => decide (residue p a 199 ((p - 1) / q) % p ≠ 1 % p)) = true) :
    p.Prime := by
  rcases h with ⟨hprod, hbound, hfull, hparts⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_residue _ _ _ _ hbound, hfull, Nat.cast_one]
  · intro q hq hd
    rw [← hprod] at hd
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    have eq := (Nat.prime_dvd_prime_iff_eq hq (hfs r hr)).mp hqr
    subst r
    have hn := of_decide_eq_true ((List.all_eq_true.mp hparts) q hr)
    intro one
    apply hn
    apply (ZMod.natCast_eq_natCast_iff' _ 1 p).mp
    rw [cast_residue _ _ _ _ ((Nat.div_le_self _ q).trans_lt hbound), one, Nat.cast_one]

end OMA.TernaryRepunitExtension


namespace OMA.TernaryRepunitExtension

abbrev Certificate := ℕ × ℕ × List ℕ

def entryAt (table : Array Certificate) (i : ℕ) : Certificate :=
  table[i]?.getD (2, 0, [])

def primeAt (table : Array Certificate) (i : ℕ) : ℕ := (entryAt table i).1

def certificateValid (table : Array Certificate) (i : ℕ) : Prop :=
  let row := entryAt table i
  let p := row.1
  let a := row.2.1
  let refs := row.2.2
  let fs := refs.map (primeAt table)
  p = 2 ∨
    (∀ j ∈ refs, j < i) ∧
    (fs.prod = p - 1 ∧ p - 1 < 2 ^ 199 ∧ residue p a 199 (p - 1) = 1 ∧
      fs.all (fun q => decide (residue p a 199 ((p - 1) / q) % p ≠ 1 % p)) = true)

instance (table : Array Certificate) (i : ℕ) : Decidable (certificateValid table i) := by
  unfold certificateValid
  infer_instance

lemma prime_of_certificates {table : Array Certificate}
    (checked : ∀ i < table.size, certificateValid table i) (i : ℕ) (hi : i < table.size) :
    (primeAt table i).Prime := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases checked i hi with htwo | ⟨hrefs, hcalc⟩
    · unfold primeAt
      rw [htwo]
      exact Nat.prime_two
    · refine certify _ _ _ ?_ hcalc
      intro q hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
      exact ih j (hrefs j hj) ((hrefs j hj).trans hi)

def blockCheck (P : ℕ → Prop) [DecidablePred P] (size b : ℕ) : Bool :=
  (List.range size).all fun j => decide (P (b * size + j))

lemma block_point {P : ℕ → Prop} [DecidablePred P] {size : ℕ} (hs : 0 < size)
    (i : ℕ) (h : blockCheck P size (i / size) = true) : P i := by
  have hmem : i % size ∈ List.range size := List.mem_range.mpr (Nat.mod_lt _ hs)
  have hp := of_decide_eq_true (List.all_eq_true.mp h (i % size) hmem)
  rwa [Nat.mul_comm, Nat.div_add_mod] at hp

end OMA.TernaryRepunitExtension


namespace OMA.TernaryRepunitExtension



def certificates : Array Certificate := #[
(2, 0, []),
(3, 2, [0]),
(5, 2, [0, 0]),
(7, 3, [0, 1]),
(11, 2, [0, 2]),
(13, 2, [0, 0, 1]),
(17, 3, [0, 0, 0, 0]),
(19, 2, [0, 1, 1]),
(23, 5, [0, 4]),
(29, 2, [0, 0, 3]),
(31, 3, [0, 1, 2]),
(37, 2, [0, 0, 1, 1]),
(41, 6, [0, 0, 0, 2]),
(43, 3, [0, 1, 3]),
(47, 5, [0, 8]),
(53, 2, [0, 0, 5]),
(59, 2, [0, 9]),
(61, 2, [0, 0, 1, 2]),
(67, 2, [0, 1, 4]),
(71, 7, [0, 2, 3]),
(73, 5, [0, 0, 0, 1, 1]),
(79, 3, [0, 1, 5]),
(83, 2, [0, 12]),
(89, 3, [0, 0, 0, 4]),
(97, 5, [0, 0, 0, 0, 0, 1]),
(101, 2, [0, 0, 2, 2]),
(103, 5, [0, 1, 6]),
(107, 2, [0, 15]),
(109, 6, [0, 0, 1, 1, 1]),
(113, 3, [0, 0, 0, 0, 3]),
(127, 3, [0, 1, 1, 3]),
(131, 2, [0, 2, 5]),
(137, 3, [0, 0, 0, 6]),
(139, 2, [0, 1, 8]),
(149, 2, [0, 0, 11]),
(151, 6, [0, 1, 2, 2]),
(157, 5, [0, 0, 1, 5]),
(163, 2, [0, 1, 1, 1, 1]),
(167, 5, [0, 22]),
(173, 2, [0, 0, 13]),
(179, 2, [0, 23]),
(181, 2, [0, 0, 1, 1, 2]),
(191, 19, [0, 2, 7]),
(193, 5, [0, 0, 0, 0, 0, 0, 1]),
(197, 2, [0, 0, 3, 3]),
(199, 3, [0, 1, 1, 4]),
(227, 2, [0, 29]),
(229, 6, [0, 0, 1, 7]),
(233, 3, [0, 0, 0, 9]),
(239, 7, [0, 3, 6]),
(241, 7, [0, 0, 0, 0, 1, 2]),
(251, 6, [0, 2, 2, 2]),
(257, 3, [0, 0, 0, 0, 0, 0, 0, 0]),
(263, 5, [0, 31]),
(269, 2, [0, 0, 18]),
(271, 6, [0, 1, 1, 1, 2]),
(277, 5, [0, 0, 1, 8]),
(281, 3, [0, 0, 0, 2, 3]),
(283, 3, [0, 1, 14]),
(293, 2, [0, 0, 20]),
(307, 5, [0, 1, 1, 6]),
(311, 17, [0, 2, 10]),
(313, 10, [0, 0, 0, 1, 5]),
(337, 10, [0, 0, 0, 0, 1, 3]),
(353, 3, [0, 0, 0, 0, 0, 4]),
(373, 2, [0, 0, 1, 10]),
(379, 2, [0, 1, 1, 1, 3]),
(383, 5, [0, 42]),
(389, 2, [0, 0, 24]),
(397, 5, [0, 0, 1, 1, 4]),
(401, 3, [0, 0, 0, 0, 2, 2]),
(409, 21, [0, 0, 0, 1, 6]),
(421, 2, [0, 0, 1, 2, 3]),
(431, 7, [0, 2, 13]),
(433, 5, [0, 0, 0, 0, 1, 1, 1]),
(439, 15, [0, 1, 20]),
(443, 2, [0, 5, 6]),
(449, 3, [0, 0, 0, 0, 0, 0, 3]),
(463, 3, [0, 1, 3, 4]),
(479, 13, [0, 49]),
(491, 2, [0, 2, 3, 3]),
(499, 7, [0, 1, 22]),
(521, 3, [0, 0, 0, 2, 5]),
(541, 2, [0, 0, 1, 1, 1, 2]),
(547, 2, [0, 1, 3, 5]),
(557, 2, [0, 0, 33]),
(577, 5, [0, 0, 0, 0, 0, 0, 1, 1]),
(587, 2, [0, 59]),
(593, 3, [0, 0, 0, 0, 11]),
(601, 7, [0, 0, 0, 1, 2, 2]),
(607, 3, [0, 1, 25]),
(617, 3, [0, 0, 0, 3, 4]),
(619, 2, [0, 1, 26]),
(631, 3, [0, 1, 1, 2, 3]),
(653, 2, [0, 0, 37]),
(661, 2, [0, 0, 1, 2, 4]),
(673, 5, [0, 0, 0, 0, 0, 1, 3]),
(677, 2, [0, 0, 5, 5]),
(683, 5, [0, 4, 10]),
(691, 3, [0, 1, 2, 8]),
(709, 2, [0, 0, 1, 16]),
(727, 5, [0, 1, 4, 4]),
(739, 3, [0, 1, 1, 12]),
(757, 2, [0, 0, 1, 1, 1, 3]),
(761, 6, [0, 0, 0, 2, 7]),
(769, 11, [0, 0, 0, 0, 0, 0, 0, 0, 1]),
(787, 2, [0, 1, 31]),
(809, 3, [0, 0, 0, 25]),
(811, 3, [0, 1, 1, 1, 1, 2]),
(821, 2, [0, 0, 2, 12]),
(823, 3, [0, 1, 32]),
(853, 2, [0, 0, 1, 19]),
(857, 3, [0, 0, 0, 27]),
(883, 2, [0, 1, 1, 3, 3]),
(929, 3, [0, 0, 0, 0, 0, 9]),
(937, 5, [0, 0, 0, 1, 1, 5]),
(941, 2, [0, 0, 2, 14]),
(971, 6, [0, 2, 24]),
(983, 5, [0, 80]),
(991, 6, [0, 1, 1, 2, 4]),
(997, 7, [0, 0, 1, 22]),
(1009, 11, [0, 0, 0, 0, 1, 1, 3]),
(1021, 10, [0, 0, 1, 2, 6]),
(1033, 5, [0, 0, 0, 1, 13]),
(1049, 3, [0, 0, 0, 31]),
(1051, 7, [0, 1, 2, 2, 3]),
(1061, 2, [0, 0, 2, 15]),
(1063, 3, [0, 1, 1, 16]),
(1093, 5, [0, 0, 1, 3, 5]),
(1117, 2, [0, 0, 1, 1, 10]),
(1151, 17, [0, 2, 2, 8]),
(1181, 7, [0, 0, 2, 16]),
(1187, 2, [0, 88]),
(1223, 5, [0, 5, 14]),
(1289, 6, [0, 0, 0, 3, 8]),
(1291, 2, [0, 1, 2, 13]),
(1373, 2, [0, 0, 3, 3, 3]),
(1409, 3, [0, 0, 0, 0, 0, 0, 0, 4]),
(1451, 2, [0, 2, 2, 9]),
(1453, 2, [0, 0, 1, 4, 4]),
(1481, 3, [0, 0, 0, 2, 11]),
(1493, 2, [0, 0, 65]),
(1511, 11, [0, 2, 35]),
(1579, 3, [0, 1, 53]),
(1597, 11, [0, 0, 1, 3, 7]),
(1609, 7, [0, 0, 0, 1, 18]),
(1621, 2, [0, 0, 1, 1, 1, 1, 2]),
(1669, 2, [0, 0, 1, 33]),
(1723, 3, [0, 1, 3, 12]),
(1747, 2, [0, 1, 1, 24]),
(1811, 6, [0, 2, 41]),
(1847, 5, [0, 5, 19]),
(1871, 14, [0, 2, 4, 6]),
(1901, 2, [0, 0, 2, 2, 7]),
(2017, 5, [0, 0, 0, 0, 0, 1, 1, 3]),
(2069, 2, [0, 0, 4, 14]),
(2099, 2, [0, 124]),
(2131, 2, [0, 1, 2, 19]),
(2297, 5, [0, 0, 0, 3, 12]),
(2339, 2, [0, 3, 38]),
(2347, 3, [0, 1, 6, 8]),
(2393, 3, [0, 0, 0, 5, 8]),
(2411, 6, [0, 2, 50]),
(2551, 6, [0, 1, 2, 2, 6]),
(2593, 7, [0, 0, 0, 0, 0, 1, 1, 1, 1]),
(2731, 3, [0, 1, 2, 3, 5]),
(2749, 6, [0, 0, 1, 47]),
(2837, 2, [0, 0, 100]),
(2851, 2, [0, 1, 2, 2, 7]),
(2857, 11, [0, 0, 0, 1, 3, 6]),
(2887, 5, [0, 1, 5, 11]),
(2903, 5, [0, 138]),
(2909, 2, [0, 0, 101]),
(2927, 5, [0, 3, 4, 7]),
(2963, 2, [0, 140]),
(3187, 2, [0, 1, 1, 1, 16]),
(3217, 5, [0, 0, 0, 0, 1, 18]),
(3307, 2, [0, 1, 7, 9]),
(3343, 5, [0, 1, 85]),
(3389, 3, [0, 0, 3, 4, 4]),
(3803, 2, [0, 153]),
(3851, 2, [0, 2, 2, 3, 4]),
(3853, 2, [0, 0, 1, 1, 27]),
(3907, 2, [0, 1, 1, 3, 10]),
(3911, 13, [0, 2, 6, 8]),
(3919, 3, [0, 1, 94]),
(4013, 2, [0, 0, 6, 16]),
(4019, 2, [0, 3, 3, 12]),
(4129, 13, [0, 0, 0, 0, 0, 1, 13]),
(4153, 5, [0, 0, 0, 1, 39]),
(4297, 5, [0, 0, 0, 1, 40]),
(4561, 11, [0, 0, 0, 0, 1, 2, 7]),
(4583, 5, [0, 9, 21]),
(4787, 2, [0, 161]),
(4933, 2, [0, 0, 1, 1, 32]),
(5107, 2, [0, 1, 8, 11]),
(5477, 2, [0, 0, 11, 11]),
(5501, 2, [0, 0, 2, 2, 2, 4]),
(5569, 13, [0, 0, 0, 0, 0, 0, 1, 9]),
(5807, 5, [0, 171]),
(6121, 7, [0, 0, 0, 1, 1, 2, 6]),
(6163, 3, [0, 1, 5, 21]),
(6229, 2, [0, 0, 1, 1, 39]),
(6299, 2, [0, 14, 18]),
(6473, 3, [0, 0, 0, 107]),
(6481, 7, [0, 0, 0, 0, 1, 1, 1, 1, 2]),
(6553, 10, [0, 0, 0, 1, 1, 3, 5]),
(6569, 3, [0, 0, 0, 109]),
(6947, 2, [0, 8, 35]),
(6971, 2, [0, 2, 6, 12]),
(7193, 3, [0, 0, 0, 9, 10]),
(7333, 6, [0, 0, 1, 5, 14]),
(7451, 2, [0, 2, 2, 34]),
(7823, 5, [0, 184]),
(8069, 2, [0, 0, 154]),
(8209, 7, [0, 0, 0, 0, 1, 1, 1, 7]),
(8233, 10, [0, 0, 0, 1, 3, 3, 3]),
(8363, 2, [0, 11, 29]),
(8849, 3, [0, 0, 0, 0, 3, 21]),
(8951, 13, [0, 2, 2, 40]),
(9109, 10, [0, 0, 1, 1, 4, 8]),
(9281, 3, [0, 0, 0, 0, 0, 0, 2, 9]),
(9421, 2, [0, 0, 1, 2, 36]),
(9437, 2, [0, 0, 3, 63]),
(9439, 22, [0, 1, 4, 4, 5]),
(9463, 3, [0, 1, 7, 22]),
(9601, 13, [0, 0, 0, 0, 0, 0, 0, 1, 2, 2]),
(9613, 2, [0, 0, 1, 1, 1, 23]),
(10141, 2, [0, 0, 1, 2, 5, 5]),
(10453, 5, [0, 0, 1, 5, 18]),
(10631, 11, [0, 2, 127]),
(11057, 3, [0, 0, 0, 0, 99]),
(11243, 5, [0, 3, 4, 20]),
(11789, 2, [0, 0, 3, 72]),
(12853, 5, [0, 0, 1, 1, 1, 3, 6]),
(13397, 2, [0, 0, 6, 44]),
(13411, 2, [0, 1, 1, 2, 34]),
(13619, 2, [0, 4, 92]),
(13627, 2, [0, 1, 1, 103]),
(14177, 3, [0, 0, 0, 0, 0, 76]),
(14281, 19, [0, 0, 0, 1, 2, 3, 6]),
(14387, 2, [0, 210]),
(14401, 11, [0, 0, 0, 0, 0, 0, 1, 1, 2, 2]),
(14551, 3, [0, 1, 2, 2, 24]),
(15061, 2, [0, 0, 1, 2, 51]),
(15413, 2, [0, 0, 182]),
(15493, 5, [0, 0, 1, 135]),
(15601, 23, [0, 0, 0, 0, 1, 2, 2, 5]),
(15791, 29, [0, 2, 143]),
(15991, 12, [0, 1, 2, 5, 12]),
(16493, 2, [0, 0, 3, 7, 10]),
(18211, 7, [0, 1, 2, 90]),
(18427, 2, [0, 1, 11, 22]),
(18503, 5, [0, 4, 9, 9]),
(18911, 14, [0, 2, 10, 17]),
(19181, 2, [0, 0, 2, 3, 32]),
(19289, 3, [0, 0, 0, 162]),
(19457, 3, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7]),
(20149, 2, [0, 0, 1, 8, 20]),
(20359, 11, [0, 1, 1, 1, 5, 9]),
(20693, 2, [0, 0, 3, 102]),
(21997, 7, [0, 0, 1, 1, 5, 14]),
(22993, 5, [0, 0, 0, 0, 1, 79]),
(23003, 2, [0, 3, 10, 15]),
(23497, 5, [0, 0, 0, 1, 4, 23]),
(24169, 11, [0, 0, 0, 1, 7, 15]),
(24379, 2, [0, 1, 6, 49]),
(24919, 3, [0, 1, 189]),
(25033, 5, [0, 0, 0, 1, 3, 34]),
(25411, 7, [0, 1, 2, 3, 4, 4]),
(26251, 2, [0, 1, 2, 2, 2, 2, 3]),
(26713, 10, [0, 0, 0, 1, 1, 3, 15]),
(27967, 3, [0, 1, 16, 21]),
(28111, 3, [0, 1, 2, 115]),
(28537, 5, [0, 0, 0, 1, 9, 12]),
(28723, 2, [0, 1, 193]),
(29501, 2, [0, 0, 2, 2, 2, 16]),
(30941, 2, [0, 0, 2, 3, 5, 6]),
(31039, 7, [0, 1, 3, 102]),
(31321, 7, [0, 0, 0, 1, 1, 1, 2, 9]),
(31769, 6, [0, 0, 0, 4, 7, 7]),
(32941, 2, [0, 0, 1, 1, 1, 2, 17]),
(34511, 7, [0, 2, 3, 6, 9]),
(34843, 2, [0, 1, 199]),
(34883, 2, [0, 27, 37]),
(36739, 2, [0, 1, 1, 5, 36]),
(38453, 2, [0, 0, 227]),
(42131, 2, [0, 2, 4, 67]),
(44617, 5, [0, 0, 0, 1, 4, 5, 5]),
(47041, 29, [0, 0, 0, 0, 0, 0, 1, 2, 3, 3]),
(48661, 2, [0, 0, 1, 2, 108]),
(51157, 5, [0, 0, 1, 1, 3, 3, 9]),
(51217, 5, [0, 0, 0, 0, 1, 4, 24]),
(52553, 3, [0, 0, 0, 207]),
(56299, 10, [0, 1, 4, 111]),
(59399, 7, [0, 6, 149]),
(65239, 3, [0, 1, 22, 31]),
(66083, 2, [0, 7, 11, 14]),
(66361, 17, [0, 0, 0, 1, 2, 3, 21]),
(72307, 3, [0, 1, 1, 1, 5, 26]),
(76103, 5, [0, 5, 173]),
(76907, 2, [0, 286]),
(81509, 2, [0, 0, 3, 12, 19]),
(82219, 2, [0, 1, 19, 43]),
(90617, 3, [0, 0, 0, 14, 50]),
(91183, 3, [0, 1, 3, 5, 38]),
(97381, 2, [0, 0, 1, 1, 2, 83]),
(101917, 5, [0, 0, 1, 1, 7, 34]),
(102673, 5, [0, 0, 0, 0, 1, 1, 8, 10]),
(102859, 3, [0, 1, 3, 10, 21]),
(107671, 6, [0, 1, 2, 11, 24]),
(113467, 3, [0, 1, 254]),
(118799, 7, [0, 295]),
(119101, 10, [0, 0, 1, 2, 2, 69]),
(125597, 3, [0, 0, 6, 151]),
(131713, 5, [0, 0, 0, 0, 0, 0, 0, 1, 3, 3, 3]),
(132619, 7, [0, 1, 8, 10, 10]),
(132749, 10, [0, 0, 3, 4, 73]),
(145361, 6, [0, 0, 0, 0, 2, 8, 21]),
(163019, 2, [0, 302]),
(170711, 7, [0, 2, 13, 69]),
(176419, 2, [0, 1, 1, 1, 1, 1, 1, 4, 4]),
(179801, 3, [0, 0, 0, 2, 2, 9, 10]),
(197441, 6, [0, 0, 0, 0, 0, 0, 2, 91]),
(207481, 31, [0, 0, 0, 1, 2, 3, 5, 7]),
(209449, 13, [0, 0, 0, 1, 1, 172]),
(220403, 2, [0, 3, 3, 5, 39]),
(221101, 22, [0, 0, 1, 2, 2, 4, 18]),
(252401, 3, [0, 0, 0, 0, 2, 2, 93]),
(259717, 6, [0, 0, 1, 8, 116]),
(267131, 2, [0, 2, 271]),
(295759, 3, [0, 1, 1, 1, 196]),
(325729, 14, [0, 0, 0, 0, 0, 1, 1, 1, 5, 9]),
(337049, 3, [0, 0, 0, 287]),
(351397, 2, [0, 0, 1, 1, 13, 46]),
(357073, 5, [0, 0, 0, 0, 1, 13, 39]),
(363889, 13, [0, 0, 0, 0, 1, 1, 3, 7, 7]),
(366463, 3, [0, 1, 1, 259]),
(367391, 13, [0, 2, 285]),
(368089, 11, [0, 0, 0, 1, 3, 3, 62]),
(391151, 13, [0, 2, 2, 213]),
(398053, 2, [0, 0, 1, 1, 231]),
(398581, 2, [0, 0, 1, 2, 3, 5, 20]),
(407207, 5, [0, 24, 156]),
(418597, 2, [0, 0, 1, 284]),
(475973, 2, [0, 0, 3, 23, 42]),
(491581, 6, [0, 0, 1, 1, 2, 165]),
(522757, 2, [0, 0, 1, 1, 5, 129]),
(530713, 5, [0, 0, 0, 1, 1, 1, 1, 1, 1, 3, 5]),
(556861, 2, [0, 0, 1, 2, 221]),
(558703, 5, [0, 1, 1, 278]),
(570461, 7, [0, 0, 2, 4, 164]),
(602033, 3, [0, 0, 0, 0, 42, 44]),
(638147, 5, [0, 6, 32, 32]),
(674099, 2, [0, 333]),
(698339, 2, [0, 11, 223]),
(723071, 17, [0, 2, 299]),
(726841, 14, [0, 0, 0, 1, 1, 1, 2, 96]),
(797161, 17, [0, 0, 0, 1, 2, 3, 5, 20]),
(916061, 2, [0, 0, 2, 37, 57]),
(927001, 14, [0, 0, 0, 1, 1, 2, 2, 2, 26]),
(929581, 2, [0, 0, 1, 2, 246]),
(953861, 2, [0, 0, 2, 11, 134]),
(956353, 7, [0, 0, 0, 0, 0, 0, 1, 6, 59]),
(964039, 3, [0, 1, 10, 19, 20]),
(1012133, 2, [0, 0, 4, 263]),
(1019237, 2, [0, 0, 7, 236]),
(1028263, 3, [0, 1, 6, 6, 88]),
(1061993, 3, [0, 0, 0, 317]),
(1068257, 3, [0, 0, 0, 0, 0, 3, 7, 51]),
(1082317, 13, [0, 0, 1, 7, 14, 25]),
(1160839, 3, [0, 1, 1, 1, 3, 11, 22]),
(1205731, 2, [0, 1, 1, 2, 235]),
(1351783, 5, [0, 1, 1, 1, 268]),
(1352641, 19, [0, 0, 0, 0, 0, 0, 1, 2, 137]),
(1396679, 7, [0, 355]),
(1476463, 5, [0, 1, 5, 8, 110]),
(1530601, 17, [0, 0, 0, 1, 2, 2, 163]),
(1563901, 6, [0, 0, 1, 2, 2, 5, 70]),
(1903757, 2, [0, 0, 8, 260]),
(2132771, 2, [0, 2, 55, 106]),
(2191549, 2, [0, 0, 1, 41, 121]),
(2330849, 3, [0, 0, 0, 0, 0, 5, 5, 73]),
(2424283, 3, [0, 1, 3, 44, 59]),
(2797523, 2, [0, 3, 5, 7, 107]),
(2949487, 3, [0, 1, 346]),
(2989673, 3, [0, 0, 0, 3, 44, 55]),
(3302353, 7, [0, 0, 0, 0, 1, 1, 6, 7, 19]),
(3341167, 3, [0, 1, 349]),
(3458281, 11, [0, 0, 0, 1, 2, 3, 8, 40]),
(3532439, 7, [0, 3, 5, 5, 141]),
(3701101, 2, [0, 0, 1, 2, 2, 5, 5, 20]),
(3961333, 2, [0, 0, 1, 1, 1, 13, 111]),
(4017547, 2, [0, 1, 1, 1, 5, 16, 24]),
(4404047, 5, [0, 10, 51, 58]),
(4558769, 3, [0, 0, 0, 0, 19, 186]),
(4994221, 2, [0, 0, 1, 2, 3, 4, 8, 14]),
(5112661, 10, [0, 0, 1, 2, 3, 3, 11, 14]),
(5158067, 2, [0, 15, 290]),
(5301533, 2, [0, 0, 7, 21, 113]),
(5348669, 2, [0, 0, 5, 309]),
(5390821, 2, [0, 0, 1, 1, 1, 2, 18, 34]),
(5407133, 2, [0, 0, 373]),
(5430731, 2, [0, 2, 33, 183]),
(5774023, 5, [0, 1, 1, 24, 177]),
(6145597, 5, [0, 0, 1, 1, 320]),
(6263783, 5, [0, 3, 35, 174]),
(7502483, 2, [0, 5, 25, 169]),
(7817311, 6, [0, 1, 1, 1, 1, 1, 2, 176]),
(8115847, 3, [0, 1, 374]),
(8194721, 6, [0, 0, 0, 0, 0, 2, 292]),
(9697133, 2, [0, 0, 383]),
(10637111, 7, [0, 2, 4, 4, 16, 34]),
(10697339, 2, [0, 400]),
(13097927, 5, [0, 11, 53, 96]),
(16272887, 5, [0, 3, 9, 34, 54]),
(16591823, 5, [0, 5, 353]),
(17163827, 2, [0, 109, 229]),
(20381027, 2, [0, 9, 334]),
(21523361, 6, [0, 0, 0, 0, 0, 2, 6, 12, 43]),
(22149217, 10, [0, 0, 0, 0, 0, 1, 1, 301]),
(22996651, 2, [0, 1, 2, 2, 7, 214]),
(27562481, 3, [0, 0, 0, 0, 2, 4, 279]),
(28596961, 22, [0, 0, 0, 0, 0, 1, 1, 2, 3, 167]),
(29047999, 3, [0, 1, 3, 7, 23, 71]),
(32302709, 2, [0, 0, 41, 288]),
(32839661, 10, [0, 0, 2, 3, 30, 151]),
(34405823, 5, [0, 4, 378]),
(36873583, 5, [0, 1, 405]),
(41354231, 7, [0, 2, 8, 322]),
(41955283, 2, [0, 1, 1, 382]),
(42521761, 11, [0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 6, 43]),
(43968887, 5, [0, 5, 81, 179]),
(50606651, 2, [0, 2, 2, 365]),
(51457561, 34, [0, 0, 0, 1, 2, 3, 4, 198]),
(53825041, 22, [0, 0, 0, 0, 1, 1, 1, 2, 267]),
(55124963, 2, [0, 422]),
(56210017, 7, [0, 0, 0, 0, 0, 1, 12, 240]),
(56737873, 5, [0, 0, 0, 0, 1, 1, 8, 11, 78]),
(59274119, 7, [0, 22, 335]),
(64605419, 2, [0, 425]),
(70490971, 10, [0, 1, 1, 2, 4, 4, 204]),
(71795033, 3, [0, 0, 0, 158, 183]),
(83151337, 5, [0, 0, 0, 1, 13, 44, 71]),
(94373861, 2, [0, 0, 2, 3, 354]),
(96656723, 2, [0, 14, 367]),
(110249927, 5, [0, 436]),
(130804543, 5, [0, 1, 1, 4, 8, 275]),
(143590067, 2, [0, 442]),
(160286323, 2, [0, 1, 3, 119, 181]),
(177941761, 11, [0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 34, 61]),
(192325417, 5, [0, 0, 0, 1, 85, 241]),
(206434939, 2, [0, 1, 427]),
(217629707, 2, [0, 3, 32, 311]),
(225142517, 2, [0, 0, 15, 368]),
(232107991, 3, [0, 1, 2, 7, 343]),
(232285523, 2, [0, 3, 416]),
(282554771, 2, [0, 2, 8, 8, 10, 148]),
(335268397, 2, [0, 0, 1, 1, 1, 1, 11, 272]),
(432853009, 11, [0, 0, 0, 0, 1, 3, 8, 21, 100]),
(496250773, 6, [0, 0, 1, 429]),
(700984481, 6, [0, 0, 0, 0, 0, 2, 3, 7, 281]),
(718046447, 5, [0, 5, 22, 47, 139]),
(762637039, 3, [0, 1, 44, 70, 145]),
(854871637, 2, [0, 0, 1, 7, 8, 319]),
(905459623, 3, [0, 1, 33, 123, 125]),
(1000527599, 7, [0, 3, 19, 19, 239]),
(1001523179, 2, [0, 8, 9, 11, 26, 44]),
(1011780307, 2, [0, 1, 1, 437]),
(1418632417, 10, [0, 0, 0, 0, 0, 1, 1, 7, 10, 217]),
(1458806081, 3, [0, 0, 0, 0, 0, 0, 2, 395]),
(1743831169, 7, [0, 0, 0, 0, 0, 0, 0, 1, 6, 330]),
(1795077013, 2, [0, 0, 1, 17, 64, 208]),
(1867471741, 6, [0, 0, 1, 1, 1, 2, 389]),
(2199072289, 19, [0, 0, 0, 0, 0, 1, 3, 13, 300]),
(2413941289, 34, [0, 0, 0, 1, 4, 4, 17, 238]),
(2664097031, 7, [0, 2, 3, 6, 82, 190]),
(2917612163, 2, [0, 470]),
(2944690033, 5, [0, 0, 0, 0, 1, 97, 304]),
(3099719989, 2, [0, 0, 1, 1, 1, 1, 19, 30, 126]),
(3586225081, 7, [0, 0, 0, 1, 2, 10, 364]),
(3601349443, 2, [0, 1, 1, 20, 120, 166]),
(4795973261, 2, [0, 0, 2, 5, 5, 23, 27, 34]),
(5839680577, 5, [0, 0, 0, 0, 0, 0, 1, 118, 277]),
(6213394261, 2, [0, 0, 1, 1, 2, 6, 42, 230]),
(6426101533, 2, [0, 0, 1, 9, 23, 324]),
(6668006117, 2, [0, 0, 48, 65, 255]),
(7151459701, 10, [0, 0, 1, 2, 2, 3, 4, 6, 251]),
(11204830447, 3, [0, 1, 473]),
(15768033143, 5, [0, 20, 84, 323]),
(17189128703, 5, [0, 11, 456]),
(17505672979, 2, [0, 1, 477]),
(23535794707, 5, [0, 1, 8, 18, 95, 181]),
(25480398173, 2, [0, 0, 7, 458]),
(35106034213, 2, [0, 0, 1, 1, 6, 15, 370]),
(37043975473, 13, [0, 0, 0, 0, 1, 3, 446]),
(52138799641, 7, [0, 0, 0, 1, 1, 2, 12, 390]),
(55862831473, 10, [0, 0, 0, 0, 1, 3, 11, 57, 249]),
(64745079361, 53, [0, 0, 0, 0, 0, 0, 1, 2, 5, 6, 13, 14, 35]),
(76831835389, 22, [0, 0, 1, 3, 4, 443]),
(91474470127, 3, [0, 1, 1, 1, 1, 5, 5, 388]),
(99586009909, 2, [0, 0, 1, 1, 3, 4, 37, 326]),
(99810171997, 2, [0, 0, 1, 6, 52, 379]),
(109272273157, 5, [0, 0, 1, 1, 1, 468]),
(128653413121, 17, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 13, 329]),
(140073863861, 2, [0, 0, 2, 3, 466]),
(161969595577, 5, [0, 0, 0, 1, 14, 448]),
(209908650307, 2, [0, 1, 16, 28, 132, 192]),
(282429005041, 23, [0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 3, 5, 20]),
(311560890401, 3, [0, 0, 0, 0, 0, 2, 2, 6, 7, 372]),
(327220181191, 7, [0, 1, 1, 1, 2, 3, 21, 381]),
(374857981681, 11, [0, 0, 0, 0, 1, 2, 3, 5, 417]),
(392038110671, 7, [0, 2, 21, 460]),
(441019876741, 2, [0, 0, 1, 2, 7, 18, 404]),
(1361231987767, 3, [0, 1, 3, 36, 452]),
(1709590933147, 3, [0, 1, 6, 86, 424]),
(1809457342549, 2, [0, 0, 1, 256, 408]),
(2031161085853, 2, [0, 0, 1, 14, 481]),
(2098303812601, 11, [0, 0, 0, 1, 2, 2, 16, 439]),
(3381925092493, 5, [0, 0, 1, 36, 472]),
(3926425008251, 6, [0, 2, 2, 2, 273, 350]),
(4052490063499, 2, [0, 1, 1, 1, 19, 28, 411]),
(5886722867743, 3, [0, 1, 1, 137, 455]),
(6060153604699, 3, [0, 1, 1, 10, 122, 412]),
(6458150122561, 13, [0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 6, 432]),
(7170192713449, 7, [0, 0, 0, 1, 1, 501]),
(18143878455713, 3, [0, 0, 0, 0, 0, 283, 415]),
(31965314645431, 6, [0, 1, 1, 2, 386, 312]),
(56227703611393, 5, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 463]),
(69613356835181, 2, [0, 0, 2, 19, 35, 77, 356]),
(95844644217011, 7, [0, 2, 5, 5, 5, 5, 7, 7, 361]),
(110133112994711, 7, [0, 2, 5, 119, 464]),
(132888976611089, 3, [0, 0, 0, 0, 29, 93, 155, 294]),
(402546032623057, 13, [0, 0, 0, 0, 1, 3, 38, 150, 392]),
(403870321588273, 5, [0, 0, 0, 0, 1, 3, 4, 503]),
(475384700124973, 2, [0, 0, 1, 1, 4, 10, 18, 55, 380]),
(597747428754241, 7, [0, 0, 0, 0, 0, 0, 1, 2, 34, 85, 407]),
(712550912937217, 5, [0, 0, 0, 0, 0, 0, 0, 0, 1, 15, 491]),
(837376479753899, 2, [0, 3, 71, 338, 341]),
(1519134898347973, 2, [0, 0, 1, 1, 10, 514]),
(2506080846066517, 2, [0, 0, 1, 1, 529]),
(3833564416504313, 6, [0, 0, 0, 3, 3, 6, 247, 428]),
(9460375336977361, 14, [0, 0, 0, 0, 1, 2, 20, 266, 420]),
(85479062738268631, 15, [0, 1, 2, 54, 297, 449]),
(95223087820284043, 3, [0, 1, 441, 454]),
(145171177264407947, 2, [0, 21, 244, 293, 371]),
(173181378411668923, 3, [0, 1, 7, 539]),
(271722723752757889, 7, [0, 0, 0, 0, 0, 0, 0, 1, 1, 5, 526]),
(314755012649391053, 2, [0, 0, 8, 21, 33, 509]),
(380808546861411923, 2, [0, 4, 13, 533]),
(1428657044809562951, 11, [0, 2, 2, 248, 516]),
(1888530075896346319, 6, [0, 1, 548]),
(2420370248806521311, 11, [0, 2, 5, 203, 224, 237, 262]),
(2461243576713869557, 2, [0, 0, 1, 1, 3, 3, 6, 6, 8, 507]),
(3747607031112307667, 2, [0, 15, 328, 505]),
(8757948941961838067, 2, [0, 3, 7, 12, 15, 16, 200, 430]),
(9891109125337566719, 13, [0, 36, 413, 478]),
(13490012358249728401, 38, [0, 0, 0, 0, 1, 1, 2, 2, 4, 4, 17, 27, 131, 393]),
(24949974011374402181, 2, [0, 0, 2, 7, 185, 253, 465]),
(165301473942399079669, 2, [0, 0, 1, 14, 117, 369, 457]),
(222533050749981547243, 2, [0, 1, 24, 306, 520]),
(278733912072436804273, 5, [0, 0, 0, 0, 1, 7, 21, 352, 485]),
(567239060331150635317, 11, [0, 0, 1, 3, 21, 543]),
(1524016652110259351417, 3, [0, 0, 0, 120, 398, 495]),
(2339942379247637752657, 5, [0, 0, 0, 0, 1, 64, 462, 451]),
(2444354335402188570331, 12, [0, 1, 2, 28, 56, 276, 500]),
(101722784837731993058243, 5, [0, 3, 3, 45, 202, 538]),
(105919308797935444986721, 11, [0, 0, 0, 0, 0, 1, 2, 3, 5, 20, 56, 66, 98, 175, 318]),
(390277476515695263458657, 3, [0, 0, 0, 0, 0, 3, 3, 4, 12, 189, 532]),
(773618132427345151923061, 2, [0, 0, 1, 1, 1, 2, 3, 7, 34, 40, 534]),
(2715953335030464335421331, 3, [0, 1, 2, 347, 546]),
(4299412981246169975118907, 2, [0, 1, 18, 130, 178, 345, 483]),
(5981932769636210651258003, 2, [0, 24, 29, 42, 550]),
(28090626041813012073462457, 10, [0, 0, 0, 1, 1, 5, 6, 245, 257, 522]),
(31634734920403215053646917, 2, [0, 0, 384, 433, 497]),
(142659759801404920771391593, 7, [0, 0, 0, 1, 11, 14, 32, 558]),
(912851565662857110894244969, 17, [0, 0, 0, 1, 10, 13, 233, 552]),
(34682011009098277150968228817, 5, [0, 0, 0, 0, 1, 243, 296, 314, 523]),
(56495392933101222275861053369, 19, [0, 0, 0, 1, 3, 4, 4, 5, 17, 209, 325, 331, 409]),
(91935020390781217754012054351, 7, [0, 2, 2, 97, 570]),
(38488154120055537150068589763279, 6, [0, 1, 1, 1, 20, 41, 264, 359, 540]),
(257513776243156826379279929309507, 2, [0, 3, 7, 71, 73, 160, 564]),
(417328705364527595339164572598879, 3, [0, 1, 7, 180, 225, 566]),
(3087650998478375718178291388310269, 2, [0, 0, 5, 136, 337, 344, 402, 496]),
(3754733257489862401973357979128773, 5, [0, 0, 1, 4, 4, 17, 19, 84, 128, 476, 511]),
(40559607827224525043263763418498193, 5, [0, 0, 0, 0, 1, 1, 3, 15, 26, 48, 574]),
(232984355937841241021375327161918903, 6, [0, 1, 33, 305, 527, 530]),
(254395969103901649521223867932173929, 33, [0, 0, 0, 1, 3, 3, 5, 41, 579]),
(117402545981781809765220188487706986649, 14, [0, 0, 0, 1, 49, 96, 114, 201, 357, 366, 525]),
(155704439501396213501172421141167692753, 3, [0, 0, 0, 0, 11, 112, 218, 577]),
(1283810768507270931382867729773882314783, 5, [0, 24, 25, 36, 582]),
(2179862153019546989016413895976347698543, 7, [0, 3, 589]),
(4930906931234836010139247916483693439259, 2, [0, 1, 3, 588]),
(1078579799806668629607014283525941686969924751, 7, [0, 2, 2, 2, 3, 10, 32, 544, 563]),
(483158132598031934436373333593826673861889000463, 3, [0, 1, 7, 8, 121, 488, 486, 565]),
(905673230703550690601003473107008473103084254587061, 10, [0, 0, 1, 2, 35, 130, 560, 568]),
(108081809773839995188256800499141543684393035450350551, 13, [0, 2, 2, 32, 375, 551, 572]),
(183349688798536618131199274872809217263632838323547361, 17, [0, 0, 0, 0, 0, 1, 2, 4, 9, 18, 84, 87, 128, 250, 583]),
(115215201111546538317696820901417129607616709798043944747, 2, [0, 3, 33, 68, 396, 447, 586]),
(1198014380856762535048758241151960180137876946928788681521, 53, [0, 0, 0, 0, 1, 2, 3, 3, 4, 4, 5, 17, 20, 385, 592]),
(46509804063632583432467217805311362636553293639540930405531, 2, [0, 2, 34, 440, 594]),
(605199588591144003100881306574406851660288427740394885828171, 2, [0, 2, 15, 31, 159, 515, 591])]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_0 : blockCheck (certificateValid certificates) 16 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_1 : blockCheck (certificateValid certificates) 16 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_2 : blockCheck (certificateValid certificates) 16 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_3 : blockCheck (certificateValid certificates) 16 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_4 : blockCheck (certificateValid certificates) 16 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_5 : blockCheck (certificateValid certificates) 16 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_6 : blockCheck (certificateValid certificates) 16 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_7 : blockCheck (certificateValid certificates) 16 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_8 : blockCheck (certificateValid certificates) 16 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_9 : blockCheck (certificateValid certificates) 16 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_10 : blockCheck (certificateValid certificates) 16 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_11 : blockCheck (certificateValid certificates) 16 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_12 : blockCheck (certificateValid certificates) 16 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_13 : blockCheck (certificateValid certificates) 16 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_14 : blockCheck (certificateValid certificates) 16 14 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_15 : blockCheck (certificateValid certificates) 16 15 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_16 : blockCheck (certificateValid certificates) 16 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_17 : blockCheck (certificateValid certificates) 16 17 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_18 : blockCheck (certificateValid certificates) 16 18 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_19 : blockCheck (certificateValid certificates) 16 19 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_20 : blockCheck (certificateValid certificates) 16 20 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_21 : blockCheck (certificateValid certificates) 16 21 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_22 : blockCheck (certificateValid certificates) 16 22 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_23 : blockCheck (certificateValid certificates) 16 23 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_24 : blockCheck (certificateValid certificates) 16 24 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_25 : blockCheck (certificateValid certificates) 16 25 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_26 : blockCheck (certificateValid certificates) 16 26 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_27 : blockCheck (certificateValid certificates) 16 27 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_28 : blockCheck (certificateValid certificates) 16 28 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_29 : blockCheck (certificateValid certificates) 16 29 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_30 : blockCheck (certificateValid certificates) 16 30 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_31 : blockCheck (certificateValid certificates) 16 31 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_32 : blockCheck (certificateValid certificates) 16 32 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_33 : blockCheck (certificateValid certificates) 16 33 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_34 : blockCheck (certificateValid certificates) 16 34 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_35 : blockCheck (certificateValid certificates) 16 35 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_36 : blockCheck (certificateValid certificates) 16 36 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma certBlock_37 : blockCheck (certificateValid certificates) 16 37 = true := by decide +kernel

private lemma certBlock (b : ℕ) (hi : b < 38) : blockCheck (certificateValid certificates) 16 b = true := by
  interval_cases b
  · exact certBlock_0
  · exact certBlock_1
  · exact certBlock_2
  · exact certBlock_3
  · exact certBlock_4
  · exact certBlock_5
  · exact certBlock_6
  · exact certBlock_7
  · exact certBlock_8
  · exact certBlock_9
  · exact certBlock_10
  · exact certBlock_11
  · exact certBlock_12
  · exact certBlock_13
  · exact certBlock_14
  · exact certBlock_15
  · exact certBlock_16
  · exact certBlock_17
  · exact certBlock_18
  · exact certBlock_19
  · exact certBlock_20
  · exact certBlock_21
  · exact certBlock_22
  · exact certBlock_23
  · exact certBlock_24
  · exact certBlock_25
  · exact certBlock_26
  · exact certBlock_27
  · exact certBlock_28
  · exact certBlock_29
  · exact certBlock_30
  · exact certBlock_31
  · exact certBlock_32
  · exact certBlock_33
  · exact certBlock_34
  · exact certBlock_35
  · exact certBlock_36
  · exact certBlock_37

private lemma allCertificates (i : ℕ) (hi : i < certificates.size) :
    certificateValid certificates i := by
  have hsize : certificates.size = 602 := by decide +kernel
  rw [hsize] at hi
  exact block_point (by decide : 0 < 16) i (certBlock _ (by omega))


-- The row at index i describes the scaled repunit for length 129 + i.
def table : Array (List (ℕ × ℕ)) := #[
  [(576, 1), (549, 1), (474, 1), (188, 1), (73, 1), (5, 1)],
  [(567, 1), (531, 1), (391, 1), (358, 1), (342, 1), (31, 1), (17, 1), (4, 2)],
  [(601, 1), (53, 1)],
  [(557, 1), (475, 1), (351, 1), (321, 1), (269, 1), (197, 1), (181, 1), (95, 1), (20, 1), (18, 1), (8, 1), (5, 1), (3, 1), (2, 1), (0, 1)],
  [(581, 1), (555, 1), (336, 1), (144, 1), (128, 1)],
  [(571, 1), (535, 1), (513, 1), (401, 1), (327, 1)],
  [(569, 1), (435, 1), (360, 1), (215, 1), (191, 1), (146, 1), (103, 1), (83, 1), (74, 1), (41, 1), (28, 1), (5, 1), (4, 2)],
  [(541, 1), (524, 1), (471, 1), (363, 1), (282, 1), (152, 1), (122, 1), (60, 1), (32, 1), (26, 1), (12, 1), (2, 1), (0, 2)],
  [(596, 1), (453, 1), (194, 1)],
  [(553, 1), (492, 1), (467, 1), (376, 1), (316, 1), (220, 1), (195, 1), (56, 1), (33, 1), (14, 1), (5, 1), (3, 1)],
  [(598, 1), (403, 1), (147, 1)],
  [(511, 1), (476, 1), (444, 1), (426, 1), (423, 1), (250, 1), (131, 1), (128, 1), (84, 1), (19, 1), (17, 1), (9, 1), (4, 2), (2, 2), (0, 1)],
  [(559, 1), (517, 1), (506, 1), (445, 1), (397, 1), (261, 1), (133, 1), (5, 1)],
  [(584, 1), (521, 1), (479, 1), (303, 1), (157, 1), (111, 1)],
  [(599, 1), (358, 1), (181, 1), (8, 1)],
  [(528, 1), (508, 1), (469, 1), (348, 1), (205, 1), (105, 1), (103, 1), (86, 1), (43, 1), (24, 1), (20, 1), (12, 1), (11, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 3)],
  [(597, 1), (418, 1), (274, 1), (16, 1), (4, 2)],
  [(580, 1), (542, 1), (489, 1), (258, 1), (232, 1), (75, 1)],
  [(587, 1), (339, 1), (315, 1), (291, 1), (289, 1), (216, 1), (187, 1), (128, 1), (80, 1), (5, 1)],
  [(575, 1), (490, 1), (438, 1), (414, 1), (362, 1), (310, 1), (252, 1), (34, 1), (2, 1), (0, 1)],
  [(600, 1), (450, 1), (212, 1)],
  [(518, 1), (421, 1), (377, 1), (340, 1), (313, 1), (270, 1), (226, 1), (219, 1), (191, 1), (163, 1), (89, 1), (55, 1), (35, 1), (17, 1), (10, 1), (5, 1), (4, 2), (3, 1)],
  [(595, 1), (498, 1), (406, 1), (142, 1)],
  [(561, 1), (493, 1), (399, 1), (387, 1), (336, 1), (307, 1), (280, 1), (168, 1), (144, 1), (104, 1), (12, 1), (2, 1), (0, 2)],
  [(573, 1), (502, 1), (494, 1), (484, 1), (282, 1), (234, 1), (152, 1), (103, 1), (5, 1)],
  [(578, 1), (499, 1), (487, 1), (434, 1), (181, 1), (128, 1), (95, 1), (84, 1), (18, 1), (8, 1)],
  [(593, 1), (480, 1), (394, 1), (308, 1), (98, 1), (61, 1), (4, 2)],
  [(547, 1), (482, 1), (358, 1), (342, 1), (332, 1), (228, 1), (211, 1), (206, 1), (170, 1), (62, 1), (36, 1), (21, 1), (20, 1), (15, 1), (5, 2), (3, 1), (2, 1), (0, 1)],
  [(590, 1), (556, 1), (519, 1), (222, 1)],
  [(562, 1), (545, 1), (512, 1), (510, 1), (459, 1), (298, 1)],
  [(585, 1), (554, 1), (537, 1), (265, 1), (27, 1), (5, 1)],
  [(536, 1), (504, 1), (461, 1), (431, 1), (419, 1), (410, 1), (242, 1), (131, 1), (43, 1), (17, 1), (12, 1), (6, 1), (4, 2), (2, 2), (0, 4)]
]

def exponents (L : ℕ) : List (ℕ × ℕ) := table[L - 129]?.getD []

def powers (L : ℕ) : List (ℕ × ℕ) :=
  (exponents L).map fun pair => (primeAt certificates pair.1, pair.2)

def rowValid (L : ℕ) : Prop :=
  (L < 129 ∨ 160 < L) ∨
    (∀ pe ∈ exponents L, pe.1 < certificates.size) ∧
    scale L * scale L * primePowerProduct (powers L) = (3 ^ L - 1) / 2 ∧
    checkPairs L ((3 ^ L - 1) / 2) (scale L) (powers L) = true

instance (L : ℕ) : Decidable (rowValid L) := by unfold rowValid; infer_instance



set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma lengthBlock_32 : blockCheck rowValid 4 32 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma lengthBlock_33 : blockCheck rowValid 4 33 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma lengthBlock_34 : blockCheck rowValid 4 34 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma lengthBlock_35 : blockCheck rowValid 4 35 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma lengthBlock_36 : blockCheck rowValid 4 36 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma lengthBlock_37 : blockCheck rowValid 4 37 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma lengthBlock_38 : blockCheck rowValid 4 38 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma lengthBlock_39 : blockCheck rowValid 4 39 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private lemma lengthBlock_40 : blockCheck rowValid 4 40 = true := by decide +kernel

private lemma lengthBlock (b : ℕ) (hlo : 32 ≤ b) (hhi : b ≤ 40) :
    blockCheck rowValid 4 b = true := by
  interval_cases b
  · exact lengthBlock_32
  · exact lengthBlock_33
  · exact lengthBlock_34
  · exact lengthBlock_35
  · exact lengthBlock_36
  · exact lengthBlock_37
  · exact lengthBlock_38
  · exact lengthBlock_39
  · exact lengthBlock_40

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
lemma finiteRows (L : ℕ) (hpos : 128 < L) (hmax : L ≤ 160) :
    ∃ ps : List (ℕ × ℕ), (∀ pe ∈ ps, pe.1.Prime) ∧
      scale L * scale L * primePowerProduct ps = (3 ^ L - 1) / 2 ∧
      checkPairs L ((3 ^ L - 1) / 2) (scale L) ps = true := by
  have hv := block_point (by decide : 0 < 4) L (lengthBlock _ (by omega) (by omega))
  rcases hv with (hzero | hlarge) | ⟨hrefs, hprod, hcheck⟩
  · omega
  · omega
  refine ⟨powers L, ?_, hprod, hcheck⟩
  intro pe hpe
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hpe
  change (primeAt certificates entry.1).Prime
  exact prime_of_certificates (table := certificates) allCertificates entry.1 (hrefs entry he)



end OMA.TernaryRepunitExtension

open OMA.TernaryRepunitExtension

theorem OMA.solution : OMA.R_oeis_a402459_R1_H2_R1.H1 := by
  intro L d e x hmin hmax hprod hlo hhi he hlen
  obtain ⟨ps, hprime, hfactor, hcheck⟩ := finiteRows L hmin hmax
  exact verifiedPair hprime hprod hfactor (by omega) hlo hhi he hcheck hlen
