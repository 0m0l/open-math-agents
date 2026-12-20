import OMAReductions.R_oeis_a398745_R1_H1_R2

-- Step oeis-a398745.R1.H1.R2.H2: finite dynamics for the 7 surviving Pell primes
-- Credit: @pankajarm
-- Proves non-collapse for k in [14, 26, 29, 50, 90, 261, 650]:
--   k in {14, 29, 90, 261, 650}: explicit avoiding cycles of periods 10, 4, 4, 14, 10;
--   k in {26, 50}: complete backward-closed inverse basins of sizes 19 and 7 omitting 2,
--     with algebraic certificates for 3-root, 1-root (non-square discriminant), and 0-root (Bezout with x^p - x) cubics.

namespace OMA.Proof_oeis_a398745_R1_H1_R2_H2

private def uVal : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | k + 1 =>
    let t := uVal k
    (3 * t.1 + 2 * t.2 + 1, 4 * t.1 + 3 * t.2 + 2)

private lemma uVal_eq (k : ℕ) :
    uVal k = Nat.rec (0, 1) (fun (_ : ℕ) (t : ℕ × ℕ) => (3 * t.1 + 2 * t.2 + 1, 4 * t.1 + 3 * t.2 + 2)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (3 * (uVal k).1 + 2 * (uVal k).2 + 1, 4 * (uVal k).1 + 3 * (uVal k).2 + 2) = _
    rw [ih]

private def stepF (p z : ℕ) : ℕ :=
  let z2 := (z * z) % p
  let t := (2 * z2) % p
  (z * (p + 1 - t)) % p

private def iterF (p : ℕ) : ℕ → ℕ → ℕ
  | 0, z => z % p
  | d + 1, z => iterF p d (stepF p z)

private lemma cast_mod_zmod (p u : ℕ) : ((u % p : ℕ) : ZMod p) = (u : ZMod p) := by
  exact ZMod.natCast_mod u p

private lemma stepF_zmod (p z : ℕ) (hp : 0 < p) :
    ((stepF p z : ℕ) : ZMod p) = (z : ZMod p) * (1 - 2 * (z : ZMod p) ^ 2) := by
  unfold stepF
  have ht : (2 * ((z * z) % p)) % p ≤ p + 1 := by
    have := Nat.mod_lt (2 * ((z * z) % p)) hp
    omega
  rw [cast_mod_zmod, Nat.cast_mul, Nat.cast_sub ht, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [cast_mod_zmod, Nat.cast_mul, cast_mod_zmod, Nat.cast_mul]
  push_cast
  ring

private lemma iterF_zmod (p : ℕ) (hp : 0 < p) :
    ∀ d z : ℕ, ((iterF p d z : ℕ) : ZMod p) =
      (fun u : ZMod p => u * (1 - 2 * u ^ 2))^[d] (z : ZMod p) := by
  intro d
  induction d with
  | zero => intro z; simp [iterF]
  | succ d ih =>
    intro z
    rw [iterF, ih, stepF_zmod p z hp, Function.iterate_succ_apply]

private lemma cycle_refutes {p d z : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hz1 : 1 < z) (hzp : z + 1 < p) (hper : iterF p d z = z) :
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun u : ZMod p => u * (1 - 2 * u ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  apply CollapsePrime.noncollapse_cycle (p := p) (d := d) (x := (z : ZMod p)) hd
  · rw [← iterF_zmod p hp.pos d z, hper]
  · intro hx
    rcases hx with h | h | h
    · have h0 : ((z + 1 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_add, h]; norm_num
      have hdvd : p ∣ z + 1 := (ZMod.natCast_eq_zero_iff (z + 1) p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hdvd : p ∣ z := (ZMod.natCast_eq_zero_iff z p).mp h
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    · have h0 : ((z - 1 : ℕ) : ZMod p) = 0 := by rw [Nat.cast_sub (by omega), h]; norm_num
      have hdvd : p ∣ z - 1 := (ZMod.natCast_eq_zero_iff (z - 1) p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    if e = 0 then acc % m
    else powModAux m fuel ((b * b) % m) (e / 2)
      (if e % 2 = 1 then (acc * b) % m else acc)

private def powMod (m a e : ℕ) : ℕ :=
  powModAux m 130 (a % m) e 1

private lemma powModAux_zmod (m : ℕ) :
    ∀ fuel b e acc : ℕ, e < 2 ^ fuel →
      ((powModAux m fuel b e acc : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by omega
    subst this
    simp [powModAux]
  | succ fuel ih =>
    intro b e acc he
    by_cases he0 : e = 0
    · subst he0
      simp [powModAux]
    · simp only [powModAux, he0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa [pow_succ] using he
      rw [ih _ _ _ hdiv]
      by_cases hodd : e % 2 = 1
      · simp only [hodd, ↓reduceIte, cast_mod_zmod, Nat.cast_mul]
        have heq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_mul, pow_two]
        ring
      · simp only [hodd, ↓reduceIte, cast_mod_zmod, Nat.cast_mul]
        have heq : e = 2 * (e / 2) := by omega
        conv_rhs => rw [heq, pow_mul, pow_two]

private lemma powMod_zmod (m a e : ℕ) (he : e < 2 ^ 130) :
    ((powMod m a e : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  unfold powMod
  rw [powModAux_zmod m 130 (a % m) e 1 he]
  simp

private lemma not_sq_of_powMod {p d : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hplt : p < 2 ^ 130)
    (hodd : p % 2 = 1) (hpm : powMod p d ((p - 1) / 2) = p - 1) :
    ∀ w : ZMod p, w ^ 2 ≠ (d : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  intro w hw
  have hdm : (d : ZMod p) ^ ((p - 1) / 2) = -1 := by
    rw [← powMod_zmod p d ((p - 1) / 2) (by omega), hpm]
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]
    ring
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at hw
    rw [← hw, zero_pow (by omega : (p - 1) / 2 ≠ 0)] at hdm
    have h10 : (1 : ZMod p) = 0 := by linear_combination hdm
    exact one_ne_zero h10
  have hpow : (d : ZMod p) ^ ((p - 1) / 2) = 1 := by
    rw [← hw, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hw0
  rw [hpow] at hdm
  have h20 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hdm
  have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h20
  have := Nat.le_of_dvd (by decide : 0 < 2) hp2
  omega

private def cubicMul (p y : ℕ) (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let inv2 := (p + 1) / 2
  let mc1 := inv2
  let mc0 := (p - (y * inv2) % p) % p
  let r0 := (a.1 * b.1) % p
  let r1 := (a.1 * b.2.1 + a.2.1 * b.1) % p
  let r2 := (a.1 * b.2.2 + a.2.1 * b.2.1 + a.2.2 * b.1) % p
  let r3 := (a.2.1 * b.2.2 + a.2.2 * b.2.1) % p
  let r4 := (a.2.2 * b.2.2) % p
  ((r0 + r3 * mc0) % p, (r1 + r3 * mc1 + r4 * mc0) % p, (r2 + r4 * mc1) % p)

private def cubicPowAux (p y : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else cubicPowAux p y fuel (cubicMul p y b b) (e / 2)
      (if e % 2 = 1 then cubicMul p y acc b else acc)

private def cubicPowX (p y e : ℕ) : ℕ × ℕ × ℕ :=
  cubicPowAux p y 130 (0, 1, 0) e (1, 0, 0)

private def eval2 (p : ℕ) (a : ℕ × ℕ × ℕ) (z : ZMod p) : ZMod p :=
  (a.1 : ZMod p) + (a.2.1 : ZMod p) * z + (a.2.2 : ZMod p) * z ^ 2

private lemma cubicMul_eval2 {p y : ℕ} (hp : 0 < p) (hodd : p % 2 = 1) (z : ZMod p)
    (hroot : 2 * z ^ 3 - z + (y : ZMod p) = 0) (a b : ℕ × ℕ × ℕ) :
    eval2 p (cubicMul p y a b) z = eval2 p a z * eval2 p b z := by
  unfold cubicMul eval2
  have hinv2 : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
    have h2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    have hcast := congrArg (fun n : ℕ => (n : ZMod p)) h2
    push_cast at hcast
    rw [ZMod.natCast_self, zero_add] at hcast
    exact hcast
  have hmc0 : (((p - (y * ((p + 1) / 2)) % p) % p : ℕ) : ZMod p) =
      -((y : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p)) := by
    have hle : (y * ((p + 1) / 2)) % p ≤ p := (Nat.mod_lt _ hp).le
    rw [cast_mod_zmod, Nat.cast_sub hle, ZMod.natCast_self, cast_mod_zmod, Nat.cast_mul]
    ring
  have hz3 : z ^ 3 = (((p + 1) / 2 : ℕ) : ZMod p) * z - (y : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) := by
    linear_combination (((p + 1) / 2 : ℕ) : ZMod p) * hroot - z ^ 3 * hinv2
  have hz4 : z ^ 4 = (((p + 1) / 2 : ℕ) : ZMod p) * z ^ 2 - (y : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) * z := by
    linear_combination z * hz3
  simp only [cast_mod_zmod, Nat.cast_add, Nat.cast_mul, hmc0]
  linear_combination -((a.2.1 : ZMod p) * (b.2.2 : ZMod p) + (a.2.2 : ZMod p) * (b.2.1 : ZMod p)) * hz3
    - ((a.2.2 : ZMod p) * (b.2.2 : ZMod p)) * hz4

private lemma cubicPowAux_eval2 {p y : ℕ} (hp : 0 < p) (hodd : p % 2 = 1) (z : ZMod p)
    (hroot : 2 * z ^ 3 - z + (y : ZMod p) = 0) :
    ∀ fuel b e acc, e < 2 ^ fuel →
      eval2 p (cubicPowAux p y fuel b e acc) z = eval2 p acc z * (eval2 p b z) ^ e := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by omega
    subst this
    simp [cubicPowAux]
  | succ fuel ih =>
    intro b e acc he
    by_cases he0 : e = 0
    · subst he0
      simp [cubicPowAux]
    · simp only [cubicPowAux, he0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ fuel := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
        simpa [pow_succ] using he
      rw [ih _ _ _ hdiv, cubicMul_eval2 hp hodd z hroot]
      by_cases hodd' : e % 2 = 1
      · simp only [hodd', ↓reduceIte, cubicMul_eval2 hp hodd z hroot]
        have heq : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [heq, pow_succ, pow_mul, pow_two]
        ring
      · simp only [hodd', ↓reduceIte]
        have heq : e = 2 * (e / 2) := by omega
        conv_rhs => rw [heq, pow_mul, pow_two]

private lemma cubicPowX_eval2 {p y e : ℕ} (hp : 0 < p) (hodd : p % 2 = 1) (he : e < 2 ^ 130)
    (z : ZMod p) (hroot : 2 * z ^ 3 - z + (y : ZMod p) = 0) :
    eval2 p (cubicPowX p y e) z = z ^ e := by
  unfold cubicPowX
  rw [cubicPowAux_eval2 hp hodd z hroot 130 (0, 1, 0) e (1, 0, 0) he]
  simp [eval2]

private inductive CubicCert
  | three (r1 r2 r3 : ℕ)
  | one (r : ℕ)
  | irred (a0 a1 b0 b1 b2 : ℕ)

private def checkCubicCert (p : ℕ) (S : List ℕ) (y : ℕ) : CubicCert → Bool
  | CubicCert.three r1 r2 r3 =>
    S.contains r1 && S.contains r2 && S.contains r3 &&
    decide ((r1 + r2 + r3) % p = 0) &&
    decide ((2 * (r1 * r2 + r1 * r3 + r2 * r3) + 1) % p = 0) &&
    decide ((2 * r1 * r2 * r3 + y) % p = 0)
  | CubicCert.one r =>
    S.contains r &&
    decide ((2 * r * r * r + r * (p - 1) + y) % p = 0) &&
    decide (powMod p ((8 + 12 * (p - (r * r) % p)) % p) ((p - 1) / 2) = p - 1)
  | CubicCert.irred a0 a1 b0 b1 b2 =>
    let (h0, h1, h2) := cubicPowX p y p
    let q0 := h0
    let q1 := (h1 + p - 1) % p
    let q2 := h2
    decide ((a0 * y + b0 * q0) % p = 1) &&
    decide ((a1 * y + a0 * (p - 1) + b0 * q1 + b1 * q0) % p = 0) &&
    decide ((a1 * (p - 1) + b0 * q2 + b1 * q1 + b2 * q0) % p = 0) &&
    decide ((2 * a0 + b1 * q2 + b2 * q1) % p = 0) &&
    decide ((2 * a1 + b2 * q2) % p = 0)

private lemma zmod_eq_zero_of_mod {p u : ℕ} (h : u % p = 0) : (u : ZMod p) = 0 := by
  rw [← cast_mod_zmod, h]; simp

private lemma zmod_eq_one_of_mod {p u : ℕ} (h : u % p = 1) : (u : ZMod p) = 1 := by
  rw [← cast_mod_zmod, h]; simp

private lemma checkCubicCert_sound {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (hplt : p < 2 ^ 130) (S : List ℕ) (y : ℕ) (c : CubicCert)
    (hc : checkCubicCert p S y c = true) (z : ZMod p) (hf : z * (1 - 2 * z ^ 2) = (y : ZMod p)) :
    ∃ r ∈ S, z = (r : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hroot : 2 * z ^ 3 - z + (y : ZMod p) = 0 := by linear_combination -hf
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hp1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; ring
  cases c with
  | three r1 r2 r3 =>
    simp only [checkCubicCert, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨hr1, hr2⟩, hr3⟩, hv1⟩, hv2⟩, hv3⟩
    have hv1' : (r1 : ZMod p) + (r2 : ZMod p) + (r3 : ZMod p) = 0 := by
      simpa [Nat.cast_add] using zmod_eq_zero_of_mod hv1
    have hv2' : 2 * ((r1 : ZMod p) * (r2 : ZMod p) + (r1 : ZMod p) * (r3 : ZMod p) +
        (r2 : ZMod p) * (r3 : ZMod p)) + 1 = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul] using zmod_eq_zero_of_mod hv2
    have hv3' : 2 * (r1 : ZMod p) * (r2 : ZMod p) * (r3 : ZMod p) + (y : ZMod p) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul] using zmod_eq_zero_of_mod hv3
    have hfac : (2 : ZMod p) * (z - (r1 : ZMod p)) * (z - (r2 : ZMod p)) * (z - (r3 : ZMod p)) = 0 := by
      linear_combination hroot - 2 * z ^ 2 * hv1' + z * hv2' - hv3'
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · rcases mul_eq_zero.mp h1 with h2z | hr1'
        · exact (h2ne h2z).elim
        · exact ⟨r1, hr1, sub_eq_zero.mp hr1'⟩
      · exact ⟨r2, hr2, sub_eq_zero.mp h2⟩
    · exact ⟨r3, hr3, sub_eq_zero.mp h3⟩
  | one r =>
    simp only [checkCubicCert, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hr, hrr⟩, hnsq⟩
    have hrr' : 2 * (r : ZMod p) ^ 3 - (r : ZMod p) + (y : ZMod p) = 0 := by
      have h := zmod_eq_zero_of_mod hrr
      simp only [Nat.cast_add, Nat.cast_mul, hp1, Nat.cast_ofNat] at h
      linear_combination h
    have hfac : (z - (r : ZMod p)) * (2 * z ^ 2 + 2 * (r : ZMod p) * z + 2 * (r : ZMod p) ^ 2 - 1) = 0 := by
      linear_combination hroot - hrr'
    rcases mul_eq_zero.mp hfac with hzr | hquad
    · exact ⟨r, hr, sub_eq_zero.mp hzr⟩
    · exfalso
      have hdisc : (((8 + 12 * (p - (r * r) % p)) % p : ℕ) : ZMod p) = 8 - 12 * (r : ZMod p) ^ 2 := by
        have hle : (r * r) % p ≤ p := (Nat.mod_lt _ hp.pos).le
        rw [cast_mod_zmod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, ZMod.natCast_self,
          cast_mod_zmod, Nat.cast_mul]
        push_cast
        ring
      have hsq : (4 * z + 2 * (r : ZMod p)) ^ 2 = (((8 + 12 * (p - (r * r) % p)) % p : ℕ) : ZMod p) := by
        rw [hdisc]
        linear_combination 8 * hquad
      exact not_sq_of_powMod hp hp3 hplt hodd hnsq (4 * z + 2 * (r : ZMod p)) hsq
  | irred a0 a1 b0 b1 b2 =>
    simp only [checkCubicCert, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩
    exfalso
    have hpow := cubicPowX_eval2 hp.pos hodd hplt z hroot
    rw [ZMod.pow_card] at hpow
    set h := cubicPowX p y p
    have hq_zero : (h.1 : ZMod p) + (((h.2.1 + p - 1) % p : ℕ) : ZMod p) * z + (h.2.2 : ZMod p) * z ^ 2 = 0 := by
      have hq1 : (((h.2.1 + p - 1) % p : ℕ) : ZMod p) = (h.2.1 : ZMod p) - 1 := by
        rw [cast_mod_zmod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self]
        ring
      rw [hq1]
      have hpow' : (h.1 : ZMod p) + (h.2.1 : ZMod p) * z + (h.2.2 : ZMod p) * z ^ 2 = z := hpow
      linear_combination hpow'
    set q0 := h.1
    set q1 := (h.2.1 + p - 1) % p
    set q2 := h.2.2
    have hc0' : (a0 : ZMod p) * (y : ZMod p) + (b0 : ZMod p) * (q0 : ZMod p) = 1 := by
      simpa [Nat.cast_add, Nat.cast_mul] using zmod_eq_one_of_mod hc0
    have hc1' : (a1 : ZMod p) * (y : ZMod p) - (a0 : ZMod p) + (b0 : ZMod p) * (q1 : ZMod p) +
        (b1 : ZMod p) * (q0 : ZMod p) = 0 := by
      have hh := zmod_eq_zero_of_mod hc1
      simp only [Nat.cast_add, Nat.cast_mul, hp1] at hh
      linear_combination hh
    have hc2' : -(a1 : ZMod p) + (b0 : ZMod p) * (q2 : ZMod p) + (b1 : ZMod p) * (q1 : ZMod p) +
        (b2 : ZMod p) * (q0 : ZMod p) = 0 := by
      have hh := zmod_eq_zero_of_mod hc2
      simp only [Nat.cast_add, Nat.cast_mul, hp1] at hh
      linear_combination hh
    have hc3' : 2 * (a0 : ZMod p) + (b1 : ZMod p) * (q2 : ZMod p) + (b2 : ZMod p) * (q1 : ZMod p) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul] using zmod_eq_zero_of_mod hc3
    have hc4' : 2 * (a1 : ZMod p) + (b2 : ZMod p) * (q2 : ZMod p) = 0 := by
      simpa [Nat.cast_add, Nat.cast_mul] using zmod_eq_zero_of_mod hc4
    have h10 : (1 : ZMod p) = 0 := by
      linear_combination -hc0' - z * hc1' - z ^ 2 * hc2' - z ^ 3 * hc3' - z ^ 4 * hc4'
        + ((a0 : ZMod p) + (a1 : ZMod p) * z) * hroot
        + ((b0 : ZMod p) + (b1 : ZMod p) * z + (b2 : ZMod p) * z ^ 2) * hq_zero
    exact one_ne_zero h10

private def checkBasin (p : ℕ) (certs : List (ℕ × CubicCert)) : Bool :=
  let S := certs.map Prod.fst
  S.contains 0 && S.contains 1 && S.contains (p - 1) &&
  S.all (fun s => decide (s < p) && decide (s ≠ 2)) &&
  certs.all (fun yc => checkCubicCert p S yc.1 yc.2)

private lemma basin_refutes {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hodd : p % 2 = 1)
    (hplt : p < 2 ^ 130) (certs : List (ℕ × CubicCert)) (hb : checkBasin p certs = true) :
    ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z * (1 - 2 * z ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  let S := certs.map Prod.fst
  simp only [checkBasin, Bool.and_eq_true, List.contains_eq_mem, List.all_eq_true, decide_eq_true_eq] at hb
  rcases hb with ⟨⟨⟨⟨h0S, h1S⟩, hm1S⟩, hSbounds⟩, hcerts⟩
  have hback : ∀ z : ZMod p, (∃ y ∈ S, z * (1 - 2 * z ^ 2) = (y : ZMod p)) →
      ∃ r ∈ S, z = (r : ZMod p) := by
    intro z ⟨y, hyS, hfz⟩
    obtain ⟨yc, hyc_mem, rfl⟩ := List.mem_map.mp hyS
    exact checkCubicCert_sound hp hp3 hodd hplt S yc.1 yc.2 (hcerts yc hyc_mem) z hfz
  have hback_iter : ∀ j : ℕ, ∀ x : ZMod p,
      (∃ y ∈ S, (fun z : ZMod p => z * (1 - 2 * z ^ 2))^[j] x = (y : ZMod p)) →
      ∃ r ∈ S, x = (r : ZMod p) := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      rw [Function.iterate_succ_apply] at hx
      exact hback x (ih _ hx)
  intro hall
  obtain ⟨j, hj⟩ := hall (2 : ZMod p)
  have hjS : ∃ y ∈ S, (fun z : ZMod p => z * (1 - 2 * z ^ 2))^[j] (2 : ZMod p) = (y : ZMod p) := by
    rcases hj with hm1 | h0 | h1
    · refine ⟨p - 1, hm1S, ?_⟩
      rw [hm1, Nat.cast_sub (by omega), ZMod.natCast_self]; ring
    · exact ⟨0, h0S, by simpa using h0⟩
    · exact ⟨1, h1S, by simpa using h1⟩
  obtain ⟨r, hrS, h2r⟩ := hback_iter j (2 : ZMod p) hjS
  obtain ⟨hrlt, hrne2⟩ := hSbounds r hrS
  have heq : (2 : ℕ) % p = r % p := (ZMod.natCast_eq_natCast_iff' 2 r p).mp h2r
  rw [Nat.mod_eq_of_lt (by omega : 2 < p), Nat.mod_eq_of_lt hrlt] at heq
  exact hrne2 heq.symm

private def p14 : ℕ := 44560482149
private def p26 : ℕ := 68480406462161287469
private def p29 : ℕ := 13558774610046711780701
private def p50 : ℕ := 161733217200188571081311986634082331709
private def p90 : ℕ := 677413820257085084326543915514677342490435733542987756429585398537901
private def p261 : ℕ := 54971607658948646301386783144964782698772613513307493180078896702918825851648683235325858118170150873214978343601463118106546653220435805362395962991295556488036606954237309847762149971207793263738989
private def p650 : ℕ := 346434895614929444828445967916634653215454504812454865104089892164276080684080254746939261017687341632569935171059945916359539268094914543114024020158787741692287531903178502306292484033576487391159597130834863729261484555671037916432206867189514675750227327687799973497042239286045783392065227614939379139866240959756584073664244580698830046194724340448293320938108876004367449471918175071251610962540447986139876845105399212429593945098472125140242905536711601925585608153109062121115635939797709

private lemma u14_eq : (uVal 14).2 = p14 := by decide +kernel
private lemma u26_eq : (uVal 26).2 = p26 := by decide +kernel
private lemma u29_eq : (uVal 29).2 = p29 := by decide +kernel
private lemma u50_eq : (uVal 50).2 = p50 := by decide +kernel
private lemma u90_eq : (uVal 90).2 = p90 := by decide +kernel
private lemma u261_eq : (uVal 261).2 = p261 := by decide +kernel
set_option maxRecDepth 20000 in
private lemma u650_eq : (uVal 650).2 = p650 := by decide +kernel

private def z14 : ℕ := 39362059937
private def z29 : ℕ := 10024102637088965983577
private def z90 : ℕ := 362458194242679225571999188777984812522411161229766616186088483072643
private def z261 : ℕ := 15447107481406963221198173263428467111137535551770968266208684548594245471197136001886025915230021253955605430024750977093694809594857342455358135863570239319163399606454401090241804441091183643176160
private def z650 : ℕ := 221213347948499084836061563386740105984398621174133043594116458109602193127594831046883650242348611822233027507930819033713247960085012639752650696910887078649229154245675038686686853730715341334640283642445701204037391447195554361071481798948426014905710486190366022014954081074657864954272755510925201465924198909484252797666987330154876174223079680894222981040478224192091309103768791243086774698805284266473579172283610073683968223241012502722952130590614223666506298711899329616230809537693955

private lemma cyc14_ok : iterF p14 10 z14 = z14 := by decide +kernel
private lemma cyc29_ok : iterF p29 4 z29 = z29 := by decide +kernel
private lemma cyc90_ok : iterF p90 4 z90 = z90 := by decide +kernel
private lemma cyc261_ok : iterF p261 14 z261 = z261 := by decide +kernel
private lemma cyc650_ok : iterF p650 10 z650 = z650 := by decide +kernel

private def basin26 : List (ℕ × CubicCert) := [
  (0, CubicCert.one 0),
  (1, CubicCert.three 48422959787805316581 20057446674355970889 68480406462161287468),
  (3920064937821757891, CubicCert.irred 16218954124212310500 8336948119260223169 59767781766208836333 68138688356737246442 51960427650742840773),
  (5462646257673418462, CubicCert.irred 21254830778580632542 36142615115738898116 46439839013949417051 22771552368894950559 16467593962065296562),
  (5934233522838688601, CubicCert.irred 3700908897222542433 9911302556623939906 26189822167741741174 42488222126456577387 28806728568578726170),
  (9854298460660446492, CubicCert.one 63017760204487869007),
  (11755494350952260651, CubicCert.irred 48542417059064769313 32085281099829476493 21544208800158554545 41358264462933892727 34106628749350750529),
  (20057446674355970888, CubicCert.three 9854298460660446492 64560341524339529578 62546172939322598868),
  (20057446674355970889, CubicCert.one 36388596331728002891),
  (32091810130433284578, CubicCert.one 56724912111209026818),
  (36388596331728002891, CubicCert.one 11755494350952260651),
  (48422959787805316580, CubicCert.one 32091810130433284578),
  (48422959787805316581, CubicCert.three 5934233522838688601 3920064937821757891 58626108001500840977),
  (56724912111209026818, CubicCert.irred 19937989403096518156 32085281099829476493 46936197662002732924 41358264462933892727 34373777712810536940),
  (58626108001500840977, CubicCert.one 5462646257673418462),
  (62546172939322598868, CubicCert.irred 64779497564938745036 9911302556623939906 42290584294419546295 42488222126456577387 39673677893582561299),
  (63017760204487869007, CubicCert.irred 47225575683580654927 36142615115738898116 22040567448211870418 22771552368894950559 52012812500095990907),
  (64560341524339529578, CubicCert.irred 52261452337948976969 8336948119260223169 8712624695952451136 68138688356737246442 16519978811418446696),
  (68480406462161287468, CubicCert.three 20057446674355970888 1 48422959787805316580)
]

private def basin50 : List (ℕ × CubicCert) := [
  (0, CubicCert.one 0),
  (1, CubicCert.three 114362654625370104372375446673632322741 47370562574818466708936539960450008969 161733217200188571081311986634082331708),
  (47370562574818466708936539960450008968, CubicCert.irred 156432517040999605237294172581618218096 125296022894592016323476125754195125185 32821735077099661616794718869290902545 102010763388338117274077092530156613821 51139330664901322883060735919844306823),
  (47370562574818466708936539960450008969, CubicCert.irred 143178032968428617164274092854461967514 100952118700495720898064578452330023819 33637996141290939278826926014170208186 9140118768033088623415172109642250387 148365964572353355363670124448909693906),
  (114362654625370104372375446673632322740, CubicCert.irred 18555184231759953917037893779620364195 100952118700495720898064578452330023819 128095221058897631802485060619912123523 9140118768033088623415172109642250387 13367252627835215717641862185172637803),
  (114362654625370104372375446673632322741, CubicCert.irred 5300700159188965844017814052464113613 125296022894592016323476125754195125185 128911482123088909464517267764791429164 102010763388338117274077092530156613821 110593886535287248198251250714238024886),
  (161733217200188571081311986634082331708, CubicCert.three 47370562574818466708936539960450008968 1 114362654625370104372375446673632322740)
]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma basin26_ok : checkBasin p26 basin26 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private lemma basin50_ok : checkBasin p50 basin50 = true := by decide +kernel

private lemma h2_step {p q : ℕ} (heq : p = q)
    (h : q.Prime → ¬ (∀ x : ZMod q, ∃ j : ℕ, let y := (fun z : ZMod q => z * (1 - 2 * z ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1)) :
    p.Prime → ¬ (∀ x : ZMod p, ∃ j : ℕ, let y := (fun z : ZMod p => z * (1 - 2 * z ^ 2))^[j] x
      y = -1 ∨ y = 0 ∨ y = 1) := by
  subst heq; exact h

end OMA.Proof_oeis_a398745_R1_H1_R2_H2

theorem OMA.solution : OMA.R_oeis_a398745_R1_H1_R2.H2 := by
  open OMA.Proof_oeis_a398745_R1_H1_R2_H2 in
  intro k hk
  dsimp only
  refine h2_step (congrArg Prod.snd (uVal_eq k).symm) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h2_step u14_eq fun hp => cycle_refutes hp (by decide) (by decide +kernel) (by decide +kernel) cyc14_ok
  · exact h2_step u26_eq fun hp => basin_refutes hp (by decide +kernel) (by decide +kernel) (by decide +kernel) basin26 basin26_ok
  · exact h2_step u29_eq fun hp => cycle_refutes hp (by decide) (by decide +kernel) (by decide +kernel) cyc29_ok
  · exact h2_step u50_eq fun hp => basin_refutes hp (by decide +kernel) (by decide +kernel) (by decide +kernel) basin50 basin50_ok
  · exact h2_step u90_eq fun hp => cycle_refutes hp (by decide) (by decide +kernel) (by decide +kernel) cyc90_ok
  · exact h2_step u261_eq fun hp => cycle_refutes hp (by decide) (by decide +kernel) (by decide +kernel) cyc261_ok
  · exact h2_step u650_eq fun hp => cycle_refutes hp (by decide) (by decide +kernel) (by decide +kernel) cyc650_ok
