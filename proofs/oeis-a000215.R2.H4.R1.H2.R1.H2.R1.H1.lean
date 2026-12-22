import OMAReductions.R_oeis_a000215_R2_H4_R1_H2_R1_H2_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

-- Problem: step oeis-a000215.R2.H4.R1.H2.R1.H2.R1.H1 (x = 40 p^k in Hasler's converse).
-- Credit: @liangzhang44
-- Method: the exponent-stripping lemma, applied level by level to x - 1, x + 1 and x^2 + 1, with
-- kernel-checked certificates. The last class, p = 3 with k = 1 mod 16, needs level 4 and the
-- complete factorization of 2^3240 - 1; factors that never divide x^4 - 1 in the class are
-- discarded by a gcd check, so their primality is not used.

namespace HaslerLevels

private theorem high_order {o t p j k : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hbig : o ∣ t * p ^ (j + k)) (hsmall : ¬ o ∣ t * p ^ j) : p ^ (j + 1) ∣ o := by
  have ho : o ≠ 0 := by
    intro h
    subst o
    exact (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne' (zero_dvd_iff.mp hbig)
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho p hp.ne_one
  have hmt : m ∣ t := by
    have hcop := Nat.Coprime.pow_right (j + k) ((hp.coprime_iff_not_dvd.mpr hm).symm)
    exact hcop.dvd_of_dvd_mul_right ((dvd_mul_left m (p ^ a)).trans hbig)
  have ha : j + 1 ≤ a := by
    by_contra! h
    apply hsmall
    rw [mul_comm t (p ^ j)]
    exact mul_dvd_mul (pow_dvd_pow p (by omega)) hmt
  exact dvd_mul_of_dvd_left (pow_dvd_pow p ha) m

-- The merged R2.H4.R1 proves the case j = 1.
private theorem geom_prime (t p j k q : ℕ) (ht : 0 < t) (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hd : q ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) :
    q ≡ 1 [MOD p ^ (j + 1)] := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hsum
  by_cases hb : (2 : ZMod q) ^ (t * p ^ j) = 1
  · simp [hb] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    exact (hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp))).elim
  have hbpow : ((2 : ZMod q) ^ (t * p ^ j)) ^ (p ^ k) = 1 := by
    have h := geom_sum_mul ((2 : ZMod q) ^ (t * p ^ j)) (p ^ k)
    rw [hsum, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  rw [← pow_mul, mul_assoc, ← pow_add] at hbpow
  have two0 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne'] at hbpow
    exact zero_ne_one hbpow
  have od := orderOf_dvd_of_pow_eq_one hbpow
  have nd : ¬ orderOf (2 : ZMod q) ∣ t * p ^ j := fun h => hb (orderOf_dvd_iff_pow_eq_one.mp h)
  exact ((Nat.modEq_iff_dvd' hq.one_le).mpr
    ((high_order ht hp od nd).trans (ZMod.orderOf_dvd_card_sub_one two0))).symm

private theorem geom_divisor (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (hd : v ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) : v ≡ 1 [MOD p ^ (j + 1)] := by
  induction v using Nat.recOnMul with
  | zero => simp at hn
  | one => rfl
  | prime q hq => exact geom_prime t p j k q ht hp hq (by rintro rfl; exact hn dvd_rfl) hd
  | mul a b ia ib =>
    have da : a ∣ a * b := dvd_mul_right _ _
    have db : b ∣ a * b := dvd_mul_left _ _
    simpa using (ia (fun h => hn (h.trans da)) (da.trans hd)).mul
      (ib (fun h => hn (h.trans db)) (db.trans hd))

theorem split_test (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1) :
    ∃ w d : ℕ, v = w * d ∧ d ∣ 2 ^ (t * p ^ j) - 1 ∧
      w ≡ 1 [MOD p ^ (j + 1)] ∧ d = v.gcd (2 ^ (t * p ^ j) - 1) := by
  let G := ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i
  have hG : G * (2 ^ (t * p ^ j) - 1) = 2 ^ (t * p ^ (j + k)) - 1 := by
    rw [pow_add, ← mul_assoc, pow_mul 2 (t * p ^ j) (p ^ k)]
    exact geom_sum_mul_of_one_le Nat.one_le_two_pow _
  obtain ⟨w, d, hw, hd, hwd⟩ := exists_dvd_and_dvd_of_dvd_mul (hG.symm ▸ h)
  have hwv : w ∣ v := ⟨d, hwd⟩
  have cop : w.Coprime (2 ^ (t * p ^ j) - 1) := by
    apply Nat.coprime_of_dvd
    intro q hq hqw hqd
    have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr (hqw.trans hw)
    dsimp [G] at hsum
    push_cast at hsum
    have he := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hqd
    rw [← ZMod.natCast_eq_natCast_iff] at he
    push_cast at he
    rw [he.symm] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    exact hn (eq ▸ hqw.trans hwv)
  have hgd : v.gcd (2 ^ (t * p ^ j) - 1) = d := hwd ▸ Nat.gcd_mul_of_coprime_of_dvd cop hd
  exact ⟨w, d, hwd, hd, geom_divisor t p j k w ht hp (fun h => hn (h.trans hwv)) hw, hgd.symm⟩


private theorem pow_period (a n period q : ℕ) (h : a ^ period ≡ 1 [MOD q]) :
    a ^ n ≡ a ^ (n % period) [MOD q] := by
  have eq : a ^ n = (a ^ period) ^ (n / period) * a ^ (n % period) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [eq]
  simpa using (h.pow (n / period)).mul_right (a ^ (n % period))

/-- If v divides 2^(t p^(j+k)) - 1 and p does not divide v, then the part of v inside
    2^(t p^j) - 1 is congruent to v modulo p^(j+1). -/
theorem gcd_level (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1) :
    v.gcd (2 ^ (t * p ^ j) - 1) ≡ v [MOD p ^ (j + 1)] := by
  obtain ⟨w, d, hwd, _, hw, hgd⟩ := split_test t p j k v ht hp hn h
  rw [← hgd]
  have h1 := hw.mul_right d
  rw [one_mul, ← hwd] at h1
  exact h1.symm

/-- Modular exponentiation by repeated squaring, with fuel. -/
def pm (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % q
  | f + 1, a, e => if e = 0 then 1 % q else
      if e % 2 = 1 then a * pm q f (a * a % q) (e / 2) % q else pm q f (a * a % q) (e / 2)

theorem pm_spec (q : ℕ) : ∀ (f a e : ℕ), e < 2 ^ f → pm q f a e = a ^ e % q
  | 0, a, e, h => by
    have h0 : e = 0 := by simpa using h
    subst h0
    simp [pm]
  | f + 1, a, e, h => by
    unfold pm
    by_cases he : e = 0
    · subst he; simp
    · have ih := pm_spec q f (a * a % q) (e / 2) (by rw [pow_succ] at h; omega)
      have h2 : (a * a % q) ^ (e / 2) ≡ (a * a) ^ (e / 2) [MOD q] := (Nat.mod_modEq _ _).pow _
      rw [if_neg he, ih]
      by_cases ho : e % 2 = 1
      · rw [if_pos ho]
        have ea : a ^ e = a * (a * a) ^ (e / 2) := by
          rw [← pow_two, ← pow_mul, ← pow_succ']
          congr 1; omega
        rw [ea]
        exact ((Nat.mod_modEq _ _).trans h2).mul_left a
      · rw [if_neg ho]
        have ea : a ^ e = (a * a) ^ (e / 2) := by
          rw [← pow_two, ← pow_mul]
          congr 1; omega
        rw [ea]
        exact h2

theorem factors (x : ℕ) (hx : 0 < x) :
    x - 1 ∣ x ^ 4 - 1 ∧ x + 1 ∣ x ^ 4 - 1 ∧ x ^ 2 + 1 ∣ x ^ 4 - 1 := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
  refine ⟨⟨(z + 2) * ((z + 1) ^ 2 + 1), ?_⟩, ⟨z * ((z + 1) ^ 2 + 1), ?_⟩, ⟨z * (z + 2), ?_⟩⟩
  · rw [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)
  · exact Nat.sub_eq_of_eq_add (by ring)
  · exact Nat.sub_eq_of_eq_add (by ring)

/-- The three congruence conditions at one level, evaluated at a representative xr. -/
def chk (m Ns xr : ℕ) : Bool :=
  Nat.gcd (xr - 1) Ns % m == m - 1 && Nat.gcd (xr + 1) Ns % m == 1 &&
    Nat.gcd (xr ^ 2 + 1) Ns % m == 1

theorem core (x xr m Ns A M : ℕ) (hx : 0 < x) (hxr : 0 < xr) (hm : 1 < m) (hmx : m ∣ x)
    (hM : M = A * Ns) (hA : Nat.Coprime (x ^ 4 - 1) A) (hmod : x ≡ xr [MOD Ns])
    (lev : ∀ v, v ∣ x ^ 4 - 1 → v.gcd M ≡ v [MOD m]) : chk m Ns xr = true := by
  obtain ⟨f1, f2, f3⟩ := factors x hx
  have red : ∀ v v', v ∣ x ^ 4 - 1 → v ≡ v' [MOD Ns] → Nat.gcd v' Ns % m = v % m := by
    intro v v' hv hvv
    have h1 := lev v hv
    have cop : Nat.Coprime A v := (Nat.Coprime.coprime_dvd_left hv hA).symm
    rw [hM, Nat.Coprime.gcd_mul_left_cancel_right Ns cop, hvv.gcd_eq] at h1
    exact h1
  obtain ⟨c, hc⟩ := hmx
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    omega
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have e1 : (x - 1) % m = m - 1 := by
    have h1 : x - 1 = (m - 1) + m * c' := by
      rw [hc, Nat.mul_succ]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have e2 : (x + 1) % m = 1 := by rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have e3 : (x ^ 2 + 1) % m = 1 := by
    rw [hc, show (m * (c' + 1)) ^ 2 + 1 = m * ((c' + 1) * (m * (c' + 1))) + 1 by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have m1 : x - 1 ≡ xr - 1 [MOD Ns] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel hxr]
    exact hmod
  have g1 := red _ _ f1 m1
  have g2 := red _ _ f2 (hmod.add_right 1)
  have g3 := red _ _ f3 ((hmod.pow 2).add_right 1)
  simp [chk, g1, g2, g3, e1, e2, e3]

/-- Necessary condition at level j for x = t p^K to pass the test. -/
theorem level_nec (t p j L Ns A K : ℕ) (ht : 0 < t) (hp : p.Prime) (hj : j < K)
    (hM : 2 ^ (t * p ^ j) - 1 = A * Ns) (hper : p ^ L ≡ 1 [MOD Ns])
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (test : (t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) :
    chk (p ^ (j + 1)) Ns (t * p ^ (K % L)) = true := by
  have hx : 0 < t * p ^ K := Nat.mul_pos ht (Nat.pow_pos hp.pos)
  have e : j + (K - j) = K := by omega
  have lev : ∀ v, v ∣ (t * p ^ K) ^ 4 - 1 → v.gcd (2 ^ (t * p ^ j) - 1) ≡ v [MOD p ^ (j + 1)] := by
    intro v hv
    have hn : ¬ p ∣ v := by
      intro h
      have h4 : p ∣ (t * p ^ K) ^ 4 :=
        dvd_pow (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t) (by norm_num)
      have h5 := Nat.dvd_sub h4 (h.trans hv)
      rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hx)] at h5
      exact hp.not_dvd_one h5
    exact gcd_level t p j (K - j) v ht hp hn (by rw [e]; exact hv.trans test)
  exact core (t * p ^ K) (t * p ^ (K % L)) (p ^ (j + 1)) Ns A _ hx
    (Nat.mul_pos ht (Nat.pow_pos hp.pos)) (Nat.one_lt_pow (by omega) hp.one_lt)
    (dvd_mul_of_dvd_right (pow_dvd_pow p hj) t) hM hA ((pow_period p K L Ns hper).mul_left t) lev

theorem class_index (K L a b : ℕ) (hbpos : 0 < b) (hb : b ∣ L) (hL : 0 < L) (hKa : K % b = a) :
    K % L = a + b * (K % L / b) ∧ K % L / b < L / b := by
  constructor
  · have h := Nat.mod_add_div (K % L) b
    rw [Nat.mod_mod_of_dvd K hb, hKa] at h
    exact h.symm
  · rw [Nat.div_lt_iff_lt_mul hbpos, Nat.div_mul_cancel hb]
    exact Nat.mod_lt _ hL

/-- One level suffices: no exponent in the class K % b = a passes. -/
theorem family (t p j L Ns A a b K : ℕ) (ht : 0 < t) (hp : p.Prime) (hj : j < K)
    (hbpos : 0 < b) (hb : b ∣ L) (hL : 0 < L) (hKa : K % b = a)
    (hM : 2 ^ (t * p ^ j) - 1 = A * Ns) (hper : p ^ L ≡ 1 [MOD Ns])
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (hcheck : (List.range (L / b)).all
      (fun i => !chk (p ^ (j + 1)) Ns (t * p ^ (a + b * i))) = true) :
    ¬ ((t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) := by
  intro test
  obtain ⟨hr, hi⟩ := class_index K L a b hbpos hb hL hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  rw [← hr, level_nec t p j L Ns A K ht hp hj hM hper hA test] at hall
  simp at hall

/-- Two levels combined. -/
theorem family2 (t p j L Ns A j' L' Ns' A' a b K : ℕ) (ht : 0 < t) (hp : p.Prime)
    (hj : j < K) (hj' : j' < K) (hLL : L ∣ L')
    (hbpos : 0 < b) (hb : b ∣ L') (hL : 0 < L') (hKa : K % b = a)
    (hM : 2 ^ (t * p ^ j) - 1 = A * Ns) (hper : p ^ L ≡ 1 [MOD Ns])
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (hM' : 2 ^ (t * p ^ j') - 1 = A' * Ns') (hper' : p ^ L' ≡ 1 [MOD Ns'])
    (hA' : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A')
    (hcheck : (List.range (L' / b)).all
      (fun i => !(chk (p ^ (j + 1)) Ns (t * p ^ ((a + b * i) % L)) &&
        chk (p ^ (j' + 1)) Ns' (t * p ^ (a + b * i)))) = true) :
    ¬ ((t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) := by
  intro test
  obtain ⟨hr, hi⟩ := class_index K L' a b hbpos hb hL hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  have c0 := level_nec t p j L Ns A K ht hp hj hM hper hA test
  rw [← Nat.mod_mod_of_dvd K hLL] at c0
  rw [← hr, c0, level_nec t p j' L' Ns' A' K ht hp hj' hM' hper' hA' test] at hall
  simp at hall

theorem cop_ppow (x p e : ℕ) (hp : p.Prime) (hpx : p ∣ x) (hx : 0 < x) :
    Nat.Coprime (x ^ 4 - 1) (p ^ e) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have h5 := Nat.dvd_sub (dvd_pow hpx (by norm_num : 4 ≠ 0)) h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hx)] at h5
  exact hp.not_dvd_one h5

/-- A prime q that never divides x^4 - 1 in the class K % b = a. -/
theorem prime_excl (t p q E P f a b K : ℕ) (hq : q.Prime) (hP : 0 < P) (hbpos : 0 < b)
    (hb : b ∣ P) (hKa : K % b = a) (hf : 4 * E * P < 2 ^ f)
    (hper : pm q f p (4 * E * P) = 1 % q)
    (hcheck : (List.range (P / b)).all
      (fun i => pm q f t (4 * E) * pm q f p (4 * E * (a + b * i)) % q != 1 % q) = true)
    (hx : 0 < t * p ^ K) : Nat.Coprime ((t * p ^ K) ^ 4 - 1) q := by
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hd
  have h1 : (t * p ^ K) ^ 4 ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mpr hd).symm
  have h2 := h1.pow E
  have e : ((t * p ^ K) ^ 4) ^ E = t ^ (4 * E) * (p ^ (4 * E)) ^ K := by ring
  rw [e, one_pow] at h2
  have hper' : (p ^ (4 * E)) ^ P ≡ 1 [MOD q] := by
    rw [← pow_mul]
    rw [pm_spec q f p _ hf] at hper
    exact hper
  have h3 := ((pow_period (p ^ (4 * E)) K P q hper').mul_left (t ^ (4 * E))).symm.trans h2
  obtain ⟨hr, hi⟩ := class_index K P a b hbpos hb hP hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  rw [← hr] at hall
  have hle : 4 * E * (K % P) ≤ 4 * E * P := Nat.mul_le_mul_left _ (Nat.mod_lt _ hP).le
  have hle2 : 4 * E ≤ 4 * E * P := Nat.le_mul_of_pos_right _ hP
  have key : pm q f t (4 * E) * pm q f p (4 * E * (K % P)) % q = 1 % q := by
    rw [pm_spec q f t _ (by omega), pm_spec q f p _ (by omega), ← Nat.mul_mod,
      pow_mul p (4 * E) (K % P)]
    exact h3
  rw [key] at hall
  simp at hall

/-- Two levels combined, as a necessary condition: passing forces K % b2 = a2. -/
theorem family2_nec (t p j L Ns A j' L' Ns' A' a b a2 b2 K : ℕ) (ht : 0 < t) (hp : p.Prime)
    (hj : j < K) (hj' : j' < K) (hLL : L ∣ L')
    (hbpos : 0 < b) (hb : b ∣ L') (hL : 0 < L') (hb2 : b2 ∣ L') (hKa : K % b = a)
    (hM : 2 ^ (t * p ^ j) - 1 = A * Ns) (hper : p ^ L ≡ 1 [MOD Ns])
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (hM' : 2 ^ (t * p ^ j') - 1 = A' * Ns') (hper' : p ^ L' ≡ 1 [MOD Ns'])
    (hA' : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A')
    (hcheck : (List.range (L' / b)).all
      (fun i => (a + b * i) % b2 == a2 ||
        !(chk (p ^ (j + 1)) Ns (t * p ^ ((a + b * i) % L)) &&
          chk (p ^ (j' + 1)) Ns' (t * p ^ (a + b * i)))) = true)
    (test : (t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) : K % b2 = a2 := by
  obtain ⟨hr, hi⟩ := class_index K L' a b hbpos hb hL hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  have c0 := level_nec t p j L Ns A K ht hp hj hM hper hA test
  rw [← Nat.mod_mod_of_dvd K hLL] at c0
  rw [← hr, c0, level_nec t p j' L' Ns' A' K ht hp hj' hM' hper' hA' test] at hall
  simp at hall
  rw [← Nat.mod_mod_of_dvd K hb2]
  exact hall

/-- A fixed divisor q of x^4-1 forces the prime d to divide x, by
    inspecting a single period of powers of two modulo q. -/
theorem exclude (t p period r q o d k : ℕ) (ht : 0 < t) (hp : 0 < p)
    (hper : (p ^ 4) ^ period ≡ 1 [MOD q]) (hr : t ^ 4 * (p ^ 4) ^ r ≡ 1 [MOD q])
    (hk : k % period = r) (ho : 0 < o) (htwo : 2 ^ o ≡ 1 [MOD q])
    (hcheck : ∀ u : Fin o, 2 ^ (u : ℕ) ≡ 1 [MOD q] → d ∣ (u : ℕ))
    (hdo : d ∣ o) (hd : d.Prime) (hdt : ¬ d ∣ t) (hdp : ¬ d ∣ p) :
    ¬ ((t * p ^ k) ^ 4 - 1 ∣ 2 ^ (t * p ^ k) - 1) := by
  let x := t * p ^ k
  have hx : 0 < x := Nat.mul_pos ht (Nat.pow_pos hp)
  have hfour : x ^ 4 ≡ 1 [MOD q] := by
    change (t * p ^ k) ^ 4 ≡ 1 [MOD q]
    rw [mul_pow, ← pow_mul, mul_comm k 4, pow_mul]
    exact ((pow_period (p ^ 4) k period q hper).mul_left (t ^ 4)).trans (hk ▸ hr)
  intro h
  have qdiv := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mp hfour.symm
  have qtwo := qdiv.trans h
  have hmod : 1 ≡ 2 ^ x [MOD q] := (Nat.modEq_iff_dvd' (Nat.one_le_pow x 2 (by decide))).mpr qtwo
  have small := (hmod.trans (pow_period 2 x o q htwo)).symm
  have ds := hcheck ⟨x % o, Nat.mod_lt _ ho⟩ small
  have dx : d ∣ x := by
    rw [← Nat.mod_add_div x o]
    exact dvd_add ds (dvd_mul_of_dvd_left hdo _)
  rcases hd.dvd_mul.mp dx with h | h
  · exact hdt h
  · exact hdp (hd.dvd_of_dvd_pow h)

/-- Checked with Lean 4.33.1 + Mathlib (axioms: propext, Classical.choice, Quot.sound).
    Every exponent divisible by 5 fails: k % 3 = 0 via 13, k % 3 = 1 via 9,
    k % 3 = 2 (so k % 15 = 5) via 61.  This contains the class k % 40 = 20. -/
theorem exclude_40_7_five (k : ℕ) (h5 : k % 5 = 0) :
    ¬ ((40 * 7 ^ k) ^ 4 - 1 ∣ 2 ^ (40 * 7 ^ k) - 1) := by
  have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases h3 with h | h | h
  · apply exclude 40 7 3 0 13 12 3 k <;> first | assumption | decide +kernel
  · apply exclude 40 7 3 1 9 6 3 k <;> first | assumption | decide +kernel
  · have h15 : k % 15 = 5 := by omega
    apply exclude 40 7 15 5 61 60 3 k <;> first | assumption | decide +kernel

theorem exclude_40_7_class20 (m : ℕ) :
    ¬ ((40 * 7 ^ (40 * m + 20)) ^ 4 - 1 ∣ 2 ^ (40 * 7 ^ (40 * m + 20)) - 1) :=
  exclude_40_7_five _ (by omega)

/-- Both exponent classes that the merged reduction oeis-a000215.R2.H4.R1
    (theorem forty_prime_power) leaves open for p = 7 fail the test. -/
theorem forty_seven_closed (k : ℕ) (h : k % 40 = 20 ∨ (k % 16 = 3 ∧ k % 15 = 1)) :
    ¬ ((40 * 7 ^ k) ^ 4 - 1 ∣ 2 ^ (40 * 7 ^ k) - 1) := by
  rcases h with h | ⟨_, h⟩
  · exact exclude_40_7_five k (by omega)
  · have h3 : k % 3 = 1 := by omega
    apply exclude 40 7 3 1 9 6 3 k <;> first | assumption | decide +kernel

theorem exclude_40_38317 (k : ℕ) (hk : k % 3 = 1) :
    ¬ ((40 * 38317 ^ k) ^ 4 - 1 ∣ 2 ^ (40 * 38317 ^ k) - 1) := by
  apply exclude 40 38317 3 1 223 37 37 k <;> first | assumption | exact Nat.mod_one k | decide +kernel

theorem exclude_40_173 (k : ℕ) (hk : k % 3 = 2) :
    ¬ ((40 * 173 ^ k) ^ 4 - 1 ∣ 2 ^ (40 * 173 ^ k) - 1) := by
  apply exclude 40 173 3 2 7 3 3 k <;> first | assumption | exact Nat.mod_one k | decide +kernel

theorem exclude_40_31 (k : ℕ) :
    ¬ ((40 * 31 ^ k) ^ 4 - 1 ∣ 2 ^ (40 * 31 ^ k) - 1) := by
  apply exclude 40 31 1 0 13 12 3 k <;> first | assumption | exact Nat.mod_one k | decide +kernel

theorem exclude_32_715827883 (k : ℕ) :
    ¬ ((32 * 715827883 ^ k) ^ 4 - 1 ∣ 2 ^ (32 * 715827883 ^ k) - 1) := by
  apply exclude 32 715827883 1 0 11 10 5 k <;> first | assumption | exact Nat.mod_one k | decide +kernel

theorem exclude_32_331 (k : ℕ) :
    ¬ ((32 * 331 ^ k) ^ 4 - 1 ∣ 2 ^ (32 * 331 ^ k) - 1) := by
  apply exclude 32 331 1 0 11 10 5 k <;> first | assumption | exact Nat.mod_one k | decide +kernel

theorem exclude_32_3 (k : ℕ) (hk : k % 2 = 0) :
    ¬ ((32 * 3 ^ k) ^ 4 - 1 ∣ 2 ^ (32 * 3 ^ k) - 1) := by
  apply exclude 32 3 2 0 41 20 5 k <;> first | assumption | exact Nat.mod_one k | decide +kernel

theorem exclude_32_43 (k : ℕ) :
    ¬ ((32 * 43 ^ k) ^ 4 - 1 ∣ 2 ^ (32 * 43 ^ k) - 1) := by
  apply exclude 32 43 1 0 11 10 5 k <;> first | assumption | exact Nat.mod_one k | decide +kernel

theorem exclude_32_643 (k : ℕ) :
    ¬ ((32 * 643 ^ k) ^ 4 - 1 ∣ 2 ^ (32 * 643 ^ k) - 1) := by
  apply exclude 32 643 1 0 25 20 5 k <;> first | exact Nat.mod_one k | decide +kernel

set_option maxRecDepth 100000 in
theorem excl_32_3_1_mod_4 (K : ℕ) (hK : K % 4 = 1) (hj : 1 < K) :
    ¬ ((32 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (32 * 3 ^ K) - 1) := by
  have hx : 0 < 32 * 3 ^ K := by positivity
  have hpx : 3 ∣ 32 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 32
  have c0 := cop_ppow (32 * 3 ^ K) 3 2 (by norm_num) hpx hx
  have c1 := prime_excl 32 3 65537 8192 4 19 1 4 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hK (by norm_num) (by decide +kernel) (by decide +kernel) hx
  have c2 := prime_excl 32 3 22253377 695418 4 25 1 4 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hK (by norm_num) (by decide +kernel) (by decide +kernel) hx
  exact family 32 3 1 26880 (5 * 7 * 13 * 17 * 97 * 193 * 241 * 257 * 673) (3 ^ 2 * 65537 * 22253377) 1 4 K (by norm_num) (by norm_num) hj
    (by norm_num) (by norm_num) (by norm_num) hK (by decide +kernel) (by decide +kernel) ((c0.mul_right c1).mul_right c2)
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem excl_40_3_4_mod_8 (K : ℕ) (hK : K % 8 = 4) (hj : 1 < K) :
    ¬ ((40 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (40 * 3 ^ K) - 1) := by
  have hx : 0 < 40 * 3 ^ K := by positivity
  have hpx : 3 ∣ 40 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 40
  have c0 := cop_ppow (40 * 3 ^ K) 3 2 (by norm_num) hpx hx
  have c1 := prime_excl 40 3 61681 771 8 16 4 8 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hK (by norm_num) (by decide +kernel) (by decide +kernel) hx
  have c2 := prime_excl 40 3 4562284561 19009519 8 31 4 8 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hK (by norm_num) (by decide +kernel) (by decide +kernel) hx
  exact family 40 3 1 13200 (5 ^ 2 * 7 * 11 * 13 * 17 * 31 * 41 * 61 * 151 * 241 * 331 * 1321) (3 ^ 2 * 61681 * 4562284561) 4 8 K (by norm_num) (by norm_num) hj
    (by norm_num) (by norm_num) (by norm_num) hK (by decide +kernel) (by decide +kernel) ((c0.mul_right c1).mul_right c2)
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem excl_16_3_8_mod_16 (K : ℕ) (hK : K % 16 = 8) (hj : 0 < K) :
    ¬ ((16 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 3 ^ K) - 1) := by
  have hx : 0 < 16 * 3 ^ K := by positivity
  have hpx : 3 ∣ 16 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 16
  have c0 := cop_ppow (16 * 3 ^ K) 3 1 (by norm_num) hpx hx
  exact family 16 3 0 256 (5 * 17 * 257) (3 ^ 1) 8 16 K (by norm_num) (by norm_num) hj
    (by norm_num) (by norm_num) (by norm_num) hK (by decide +kernel) (by decide +kernel) c0
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem excl_16_3_64_mod_256 (K : ℕ) (hK : K % 256 = 64) (hj : 0 < K) :
    ¬ ((16 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 3 ^ K) - 1) := by
  have hx : 0 < 16 * 3 ^ K := by positivity
  have hpx : 3 ∣ 16 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 16
  have c0 := cop_ppow (16 * 3 ^ K) 3 1 (by norm_num) hpx hx
  exact family 16 3 0 256 (5 * 17 * 257) (3 ^ 1) 64 256 K (by norm_num) (by norm_num) hj
    (by norm_num) (by norm_num) (by norm_num) hK (by decide +kernel) (by decide +kernel) c0
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem excl_16_13_2_mod_4 (K : ℕ) (hK : K % 4 = 2) (hj : 0 < K) :
    ¬ ((16 * 13 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 13 ^ K) - 1) := by
  have hx : 0 < 16 * 13 ^ K := by positivity
  have hpx : 13 ∣ 16 * 13 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 13 (by omega)) 16
  have c0 := cop_ppow (16 * 13 ^ K) 13 0 (by norm_num) hpx hx
  exact family 16 13 0 128 (3 * 5 * 17 * 257) (13 ^ 0) 2 4 K (by norm_num) (by norm_num) hj
    (by norm_num) (by norm_num) (by norm_num) hK (by decide +kernel) (by decide +kernel) c0
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem excl_16_43_4_mod_8 (K : ℕ) (hK : K % 8 = 4) (hj : 0 < K) :
    ¬ ((16 * 43 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 43 ^ K) - 1) := by
  have hx : 0 < 16 * 43 ^ K := by positivity
  have hpx : 43 ∣ 16 * 43 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 43 (by omega)) 16
  have c0 := cop_ppow (16 * 43 ^ K) 43 0 (by norm_num) hpx hx
  exact family 16 43 0 256 (3 * 5 * 17 * 257) (43 ^ 0) 4 8 K (by norm_num) (by norm_num) hj
    (by norm_num) (by norm_num) (by norm_num) hK (by decide +kernel) (by decide +kernel) c0
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem excl_16_43_192_mod_256 (K : ℕ) (hK : K % 256 = 192) (hj : 0 < K) :
    ¬ ((16 * 43 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 43 ^ K) - 1) := by
  have hx : 0 < 16 * 43 ^ K := by positivity
  have hpx : 43 ∣ 16 * 43 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 43 (by omega)) 16
  have c0 := cop_ppow (16 * 43 ^ K) 43 0 (by norm_num) hpx hx
  exact family 16 43 0 256 (3 * 5 * 17 * 257) (43 ^ 0) 192 256 K (by norm_num) (by norm_num) hj
    (by norm_num) (by norm_num) (by norm_num) hK (by decide +kernel) (by decide +kernel) c0
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem excl_16_193_2_mod_8 (K : ℕ) (hK : K % 8 = 2) (hj : 0 < K) :
    ¬ ((16 * 193 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 193 ^ K) - 1) := by
  have hx : 0 < 16 * 193 ^ K := by positivity
  have hpx : 193 ∣ 16 * 193 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 193 (by omega)) 16
  have c0 := cop_ppow (16 * 193 ^ K) 193 0 (by norm_num) hpx hx
  exact family 16 193 0 16 (3 * 5 * 17 * 257) (193 ^ 0) 2 8 K (by norm_num) (by norm_num) hj
    (by norm_num) (by norm_num) (by norm_num) hK (by decide +kernel) (by decide +kernel) c0
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem excl_16_643_4_mod_16 (K : ℕ) (hK : K % 16 = 4) (hj : 0 < K) :
    ¬ ((16 * 643 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 643 ^ K) - 1) := by
  have hx : 0 < 16 * 643 ^ K := by positivity
  have hpx : 643 ∣ 16 * 643 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 643 (by omega)) 16
  have c0 := cop_ppow (16 * 643 ^ K) 643 0 (by norm_num) hpx hx
  exact family 16 643 0 16 (3 * 5 * 17 * 257) (643 ^ 0) 4 16 K (by norm_num) (by norm_num) hj
    (by norm_num) (by norm_num) (by norm_num) hK (by decide +kernel) (by decide +kernel) c0
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem excl_32_11_14336_mod_65536 (K : ℕ) (hK : K % 65536 = 14336) (hj : 0 < K) :
    ¬ ((32 * 11 ^ K) ^ 4 - 1 ∣ 2 ^ (32 * 11 ^ K) - 1) := by
  have hx : 0 < 32 * 11 ^ K := by positivity
  have hpx : 11 ∣ 32 * 11 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 11 (by omega)) 32
  have c0 := cop_ppow (32 * 11 ^ K) 11 0 (by norm_num) hpx hx
  exact family 32 11 0 65536 (3 * 5 * 17 * 257 * 65537) (11 ^ 0) 14336 65536 K (by norm_num) (by norm_num) hj
    (by norm_num) (by norm_num) (by norm_num) hK (by decide +kernel) (by decide +kernel) c0
    (by decide +kernel)

set_option maxRecDepth 100000 in
theorem nec_16_3_0_mod_4 (K : ℕ) (hK : K % 4 = 0) (hj : 1 < K)
    (test : (16 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 3 ^ K) - 1) : K % 3840 = 3520 := by
  have hx : 0 < 16 * 3 ^ K := by positivity
  have hpx : 3 ∣ 16 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 16
  have ca0 := cop_ppow (16 * 3 ^ K) 3 1 (by norm_num) hpx hx
  have cb0 := cop_ppow (16 * 3 ^ K) 3 2 (by norm_num) hpx hx
  exact family2_nec 16 3 0 256 (5 * 17 * 257) (3 ^ 1) 1 26880 (5 * 7 * 13 * 17 * 97 * 241 * 257 * 673) (3 ^ 2) 0 4 3520 3840 K
    (by norm_num) (by norm_num) (by omega) hj (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hK (by decide +kernel) (by decide +kernel) ca0 (by decide +kernel)
    (by decide +kernel) cb0 (by decide +kernel) test

/-- Every divisor of U is 1 modulo m. -/
def OneMod (m U : ℕ) : Prop := ∀ d, d ∣ U → d % m = 1

theorem oneMod_prime (m q : ℕ) (hm : 1 < m) (hq : q.Prime) (h : q % m = 1) : OneMod m q := by
  intro d hd
  rcases (Nat.dvd_prime hq).mp hd with rfl | rfl
  · exact Nat.mod_eq_of_lt hm
  · exact h

theorem oneMod_mul (m a b : ℕ) (hm : 1 < m) (ha : OneMod m a) (hb : OneMod m b) :
    OneMod m (a * b) := by
  intro d hd
  obtain ⟨d1, d2, h1, h2, rfl⟩ := Nat.dvd_mul.mp hd
  rw [Nat.mul_mod, ha d1 h1, hb d2 h2, one_mul, Nat.mod_eq_of_lt hm]

/-- Lucas primality test with the modular powers computed by pm. -/
theorem lucas_pm (Q a f : ℕ) (qs : List ℕ) (hQ : 1 < Q) (hf : Q - 1 < 2 ^ f)
    (h1 : pm Q f a (Q - 1) = 1) (hqs : ∀ q, q.Prime → q ∣ Q - 1 → q ∈ qs)
    (hall : qs.all (fun q => pm Q f a ((Q - 1) / q) != 1) = true) : Q.Prime := by
  apply lucas_primality Q (a : ZMod Q)
  · have h := pm_spec Q f a (Q - 1) hf
    rw [h1] at h
    have h2 : ((a ^ (Q - 1) : ℕ) : ZMod Q) = ((1 : ℕ) : ZMod Q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [← h, Nat.mod_eq_of_lt hQ])
    simpa using h2
  · intro q hq hd hcontra
    have hb := List.all_eq_true.mp hall q (hqs q hq hd)
    have hlt : (Q - 1) / q < 2 ^ f := lt_of_le_of_lt (Nat.div_le_self _ _) hf
    have h := pm_spec Q f a ((Q - 1) / q) hlt
    have h2 : a ^ ((Q - 1) / q) % Q = 1 % Q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; exact hcontra)
    rw [← h, Nat.mod_eq_of_lt hQ] at h2
    simp [h2] at hb

theorem core_u (x xr m Ns A U M : ℕ) (hx : 0 < x) (hxr : 0 < xr) (hm : 1 < m) (hmx : m ∣ x)
    (hM : M = A * (U * Ns)) (hU : OneMod m U) (hUN : Nat.Coprime U Ns)
    (hA : Nat.Coprime (x ^ 4 - 1) A) (hmod : x ≡ xr [MOD Ns])
    (lev : ∀ v, v ∣ x ^ 4 - 1 → v.gcd M ≡ v [MOD m]) : chk m Ns xr = true := by
  apply core x xr m Ns A (A * Ns) hx hxr hm hmx rfl hA hmod
  intro v hv
  have cop : Nat.Coprime A v := (Nat.Coprime.coprime_dvd_left hv hA).symm
  have h1 := lev v hv
  rw [hM, Nat.Coprime.gcd_mul_left_cancel_right (U * Ns) cop, Nat.Coprime.gcd_mul v hUN] at h1
  have hu := hU _ (Nat.gcd_dvd_right v U)
  rw [Nat.Coprime.gcd_mul_left_cancel_right Ns cop]
  have h3 : (v.gcd U * v.gcd Ns) % m = v % m := h1
  rw [Nat.mul_mod, hu, one_mul, Nat.mod_mod] at h3
  exact h3

/-- One level as a necessary condition, with modular powers and a part U of the
    modulus whose divisors are all 1 modulo p^(j+1). -/
theorem family_pm_nec (t p j L Ns A U a b a2 b2 f K : ℕ) (ht : 0 < t) (hp : p.Prime)
    (hj : j < K) (hbpos : 0 < b) (hb : b ∣ L) (hL : 0 < L) (hb2 : b2 ∣ L) (hKa : K % b = a)
    (hf : L < 2 ^ f) (hNs : 0 < Ns)
    (hM : 2 ^ (t * p ^ j) - 1 = A * (U * Ns)) (hU : OneMod (p ^ (j + 1)) U)
    (hUN : Nat.Coprime U Ns) (hper : pm Ns f p L = 1 % Ns)
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (hcheck : (List.range (L / b)).all
      (fun i => (a + b * i) % b2 == a2 ||
        !chk (p ^ (j + 1)) Ns (t * pm Ns f p (a + b * i) + Ns)) = true)
    (test : (t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) : K % b2 = a2 := by
  have hx : 0 < t * p ^ K := Nat.mul_pos ht (Nat.pow_pos hp.pos)
  have e : j + (K - j) = K := by omega
  have lev : ∀ v, v ∣ (t * p ^ K) ^ 4 - 1 → v.gcd (2 ^ (t * p ^ j) - 1) ≡ v [MOD p ^ (j + 1)] := by
    intro v hv
    have hn : ¬ p ∣ v := by
      intro h
      have h4 : p ∣ (t * p ^ K) ^ 4 :=
        dvd_pow (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t) (by norm_num)
      have h5 := Nat.dvd_sub h4 (h.trans hv)
      rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hx)] at h5
      exact hp.not_dvd_one h5
    exact gcd_level t p j (K - j) v ht hp hn (by rw [e]; exact hv.trans test)
  obtain ⟨hr, hi⟩ := class_index K L a b hbpos hb hL hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  rw [← hr] at hall
  have hlt : K % L < 2 ^ f := lt_trans (Nat.mod_lt _ hL) hf
  have hper' : p ^ L ≡ 1 [MOD Ns] := by
    rw [pm_spec Ns f p L hf] at hper
    exact hper
  have hmod : t * p ^ K ≡ t * pm Ns f p (K % L) + Ns [MOD Ns] := by
    rw [pm_spec Ns f p _ hlt]
    have h1 := (pow_period p K L Ns hper').mul_left t
    have h2 := (Nat.mod_modEq (p ^ (K % L)) Ns).symm.mul_left t
    have h3 : t * (p ^ (K % L) % Ns) ≡ t * (p ^ (K % L) % Ns) + Ns [MOD Ns] :=
      (Nat.add_mod_right _ _).symm
    exact (h1.trans h2).trans h3
  have hc := core_u (t * p ^ K) (t * pm Ns f p (K % L) + Ns) (p ^ (j + 1)) Ns A U _ hx
    (by omega) (Nat.one_lt_pow (by omega) hp.one_lt)
    (dvd_mul_of_dvd_right (pow_dvd_pow p hj) t) hM hU hUN hA hmod lev
  rw [hc] at hall
  simp at hall
  rw [← Nat.mod_mod_of_dvd K hb2]
  exact hall

theorem prime_487824887233 : Nat.Prime 487824887233 := by
  apply lucas_pm 487824887233 5 40 [2, 3, 1091, 28751] (by norm_num) (by norm_num)
    (by decide +kernel) _ (by decide +kernel)
  intro q hq hd
  have key : ∀ r e : ℕ, r.Prime → q ∣ r ^ e → q = r := fun r e hr h =>
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
  have e : 487824887233 - 1 = 2 ^ 6 * 3 ^ 5 * 1091 ^ 1 * 28751 ^ 1 := by norm_num
  rw [e] at hd
  rcases hq.dvd_mul.mp hd with hd | h
  · rcases hq.dvd_mul.mp hd with hd | h
    · rcases hq.dvd_mul.mp hd with h | h
      · have h0 := key 2 6 (by norm_num) h
        subst h0
        decide
      · have h0 := key 3 5 (by norm_num) h
        subst h0
        decide
    · have h0 := key 1091 1 (by norm_num) h
      subst h0
      decide
  · have h0 := key 28751 1 (by norm_num) h
    subst h0
    decide

set_option maxRecDepth 100000 in
/-- Level 2 for x = 16 * 3^K with K % 3840 = 3520: only one class modulo 3098880 survives. -/
theorem nec_16_3_3520_mod_3840 (K : ℕ) (hK : K % 3840 = 3520)
    (test : (16 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (16 * 3 ^ K) - 1) : K % 3098880 = 1635520 := by
  have hx : 0 < 16 * 3 ^ K := by positivity
  have hpx : 3 ∣ 16 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 16
  have c0 := cop_ppow (16 * 3 ^ K) 3 3 (by norm_num) hpx hx
  have hU : OneMod (3 ^ (2 + 1)) (109 * 433 * 487824887233) :=
    oneMod_mul _ _ _ (by norm_num)
      (oneMod_mul _ _ _ (by norm_num) (oneMod_prime _ 109 (by norm_num) (by norm_num) (by norm_num))
        (oneMod_prime _ 433 (by norm_num) (by norm_num) (by norm_num)))
      (oneMod_prime _ 487824887233 (by norm_num) prime_487824887233 (by norm_num))
  exact family_pm_nec 16 3 2 21692160 (5 * 7 * 13 * 17 * 19 * 37 * 73 * 97 * 241 * 257 * 577 * 673 * 38737)
    (3 ^ 3) (109 * 433 * 487824887233)
    3520 3840 1635520 3098880 26 K (by norm_num) (by norm_num) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hK (by norm_num) (by norm_num)
    (by decide +kernel) hU (by decide +kernel) (by decide +kernel) c0 (by decide +kernel) test

/-- Every exponent class that the merged reduction oeis-a000215.R2.H4.R1
    (theorem thirtytwo_prime_power) leaves open for x = 32 p^k fails the test. -/
theorem thirtytwo_closed (p k : ℕ) (hk : k ≠ 0)
    (h : (p = 3 ∧ (k % 4 = 1 ∨ k % 16 = 10 ∨ k % 256 = 16 ∨ k % 65536 = 51200)) ∨
      (p = 11 ∧ k % 65536 = 14336) ∨ (p = 43 ∧ (k % 8 = 5 ∨ k % 256 = 240)) ∨
      (p = 331 ∧ k % 65536 = 14336) ∨ (p = 643 ∧ k % 16 = 5) ∨
      (p = 715827883 ∧ k % 32 = 5)) :
    ¬ ((32 * p ^ k) ^ 4 - 1 ∣ 2 ^ (32 * p ^ k) - 1) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · by_cases h1 : k % 4 = 1
    · by_cases hk1 : k = 1
      · subst hk1
        decide +kernel
      · exact excl_32_3_1_mod_4 k h1 (by omega)
    · exact exclude_32_3 k (by omega)
  · exact excl_32_11_14336_mod_65536 k h (by omega)
  · exact exclude_32_43 k
  · exact exclude_32_331 k
  · exact exclude_32_643 k
  · exact exclude_32_715827883 k

/-- The classes left open for x = 40 p^k by theorem forty_prime_power all fail,
    except possibly p = 3 with k % 16 = 1. -/
theorem forty_closed (p k : ℕ) (hk : k ≠ 0)
    (h : (p = 3 ∧ (k % 8 = 4 ∨ (k % 30 = 28 ∧ k % 8 = 4) ∨ k % 16 = 1)) ∨
      (p = 7 ∧ (k % 40 = 20 ∨ (k % 16 = 3 ∧ k % 15 = 1))) ∨
      (p = 31 ∧ k % 10 = 5) ∨
      (p = 173 ∧ (k % 2 = 0 ∧ k % 15 = 8 ∧ k % 12336 = 5702)) ∨
      (p = 38317 ∧ (k % 10 = 5 ∧ k % 30840 = 445)))
    (hn : p = 3 → k % 16 ≠ 1) :
    ¬ ((40 * p ^ k) ^ 4 - 1 ∣ 2 ^ (40 * p ^ k) - 1) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have h1 := hn rfl
    exact excl_40_3_4_mod_8 k (by omega) (by omega)
  · exact forty_seven_closed k h
  · exact exclude_40_31 k
  · exact exclude_40_173 k (by omega)
  · exact exclude_40_38317 k (by omega)

/-- The classes left open for x = 16 p^k by theorem sixteen_prime_power all fail,
    except possibly p = 3 with k % 3098880 = 1635520, and p = 241. -/
theorem sixteen_closed (p k : ℕ) (hk : k ≠ 0)
    (h : (p = 3 ∧ (k % 4 = 0 ∨ k % 16 = 8 ∨ k % 256 = 64)) ∨ (p = 13 ∧ k % 4 = 2) ∨
      (p = 43 ∧ (k % 8 = 4 ∨ k % 256 = 192)) ∨ (p = 193 ∧ k % 8 = 2) ∨
      (p = 241 ∧ k % 4 = 1) ∨ (p = 643 ∧ k % 16 = 4))
    (hn3 : p = 3 → k % 3098880 ≠ 1635520) (hn241 : p ≠ 241) :
    ¬ ((16 * p ^ k) ^ 4 - 1 ∣ 2 ^ (16 * p ^ k) - 1) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · intro test
    have h1 := nec_16_3_0_mod_4 k (by omega) (by omega) test
    exact hn3 rfl (nec_16_3_3520_mod_3840 k h1 test)
  · exact excl_16_13_2_mod_4 k h (by omega)
  · rcases h with h | h
    · exact excl_16_43_4_mod_8 k h (by omega)
    · exact excl_16_43_192_mod_256 k h (by omega)
  · exact excl_16_193_2_mod_8 k h (by omega)
  · exact (hn241 rfl).elim
  · exact excl_16_643_4_mod_16 k h (by omega)

end HaslerLevels

namespace HaslerLevelsS

private theorem high_order {o t p j k : ℕ} (ht : 0 < t) (hp : p.Prime)
    (hbig : o ∣ t * p ^ (j + k)) (hsmall : ¬ o ∣ t * p ^ j) : p ^ (j + 1) ∣ o := by
  have ho : o ≠ 0 := by
    intro h
    subst o
    exact (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne' (zero_dvd_iff.mp hbig)
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ho p hp.ne_one
  have hmt : m ∣ t := by
    have hcop := Nat.Coprime.pow_right (j + k) ((hp.coprime_iff_not_dvd.mpr hm).symm)
    exact hcop.dvd_of_dvd_mul_right ((dvd_mul_left m (p ^ a)).trans hbig)
  have ha : j + 1 ≤ a := by
    by_contra! h
    apply hsmall
    rw [mul_comm t (p ^ j)]
    exact mul_dvd_mul (pow_dvd_pow p (by omega)) hmt
  exact dvd_mul_of_dvd_left (pow_dvd_pow p ha) m

-- The merged R2.H4.R1 proves the case j = 1.
private theorem geom_prime (t p j k q : ℕ) (ht : 0 < t) (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (hd : q ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) :
    q ≡ 1 [MOD p ^ (j + 1)] := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hsum
  by_cases hb : (2 : ZMod q) ^ (t * p ^ j) = 1
  · simp [hb] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    exact (hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp))).elim
  have hbpow : ((2 : ZMod q) ^ (t * p ^ j)) ^ (p ^ k) = 1 := by
    have h := geom_sum_mul ((2 : ZMod q) ^ (t * p ^ j)) (p ^ k)
    rw [hsum, zero_mul] at h
    exact sub_eq_zero.mp h.symm
  rw [← pow_mul, mul_assoc, ← pow_add] at hbpow
  have two0 : (2 : ZMod q) ≠ 0 := by
    intro h
    rw [h, zero_pow (Nat.mul_pos ht (Nat.pow_pos hp.pos)).ne'] at hbpow
    exact zero_ne_one hbpow
  have od := orderOf_dvd_of_pow_eq_one hbpow
  have nd : ¬ orderOf (2 : ZMod q) ∣ t * p ^ j := fun h => hb (orderOf_dvd_iff_pow_eq_one.mp h)
  exact ((Nat.modEq_iff_dvd' hq.one_le).mpr
    ((high_order ht hp od nd).trans (ZMod.orderOf_dvd_card_sub_one two0))).symm

private theorem geom_divisor (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (hd : v ∣ ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i) : v ≡ 1 [MOD p ^ (j + 1)] := by
  induction v using Nat.recOnMul with
  | zero => simp at hn
  | one => rfl
  | prime q hq => exact geom_prime t p j k q ht hp hq (by rintro rfl; exact hn dvd_rfl) hd
  | mul a b ia ib =>
    have da : a ∣ a * b := dvd_mul_right _ _
    have db : b ∣ a * b := dvd_mul_left _ _
    simpa using (ia (fun h => hn (h.trans da)) (da.trans hd)).mul
      (ib (fun h => hn (h.trans db)) (db.trans hd))

theorem split_test (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1) :
    ∃ w d : ℕ, v = w * d ∧ d ∣ 2 ^ (t * p ^ j) - 1 ∧
      w ≡ 1 [MOD p ^ (j + 1)] ∧ d = v.gcd (2 ^ (t * p ^ j) - 1) := by
  let G := ∑ i ∈ Finset.range (p ^ k), (2 ^ (t * p ^ j)) ^ i
  have hG : G * (2 ^ (t * p ^ j) - 1) = 2 ^ (t * p ^ (j + k)) - 1 := by
    rw [pow_add, ← mul_assoc, pow_mul 2 (t * p ^ j) (p ^ k)]
    exact geom_sum_mul_of_one_le Nat.one_le_two_pow _
  obtain ⟨w, d, hw, hd, hwd⟩ := exists_dvd_and_dvd_of_dvd_mul (hG.symm ▸ h)
  have hwv : w ∣ v := ⟨d, hwd⟩
  have cop : w.Coprime (2 ^ (t * p ^ j) - 1) := by
    apply Nat.coprime_of_dvd
    intro q hq hqw hqd
    have hsum := (ZMod.natCast_eq_zero_iff _ _).mpr (hqw.trans hw)
    dsimp [G] at hsum
    push_cast at hsum
    have he := (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr hqd
    rw [← ZMod.natCast_eq_natCast_iff] at he
    push_cast at he
    rw [he.symm] at hsum
    have hqp : q ∣ p ^ k := (ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hsum)
    have eq := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqp)
    exact hn (eq ▸ hqw.trans hwv)
  have hgd : v.gcd (2 ^ (t * p ^ j) - 1) = d := hwd ▸ Nat.gcd_mul_of_coprime_of_dvd cop hd
  exact ⟨w, d, hwd, hd, geom_divisor t p j k w ht hp (fun h => hn (h.trans hwv)) hw, hgd.symm⟩


private theorem pow_period (a n period q : ℕ) (h : a ^ period ≡ 1 [MOD q]) :
    a ^ n ≡ a ^ (n % period) [MOD q] := by
  have eq : a ^ n = (a ^ period) ^ (n / period) * a ^ (n % period) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [eq]
  simpa using (h.pow (n / period)).mul_right (a ^ (n % period))

/-- If v divides 2^(t p^(j+k)) - 1 and p does not divide v, then the part of v inside
    2^(t p^j) - 1 is congruent to v modulo p^(j+1). -/
theorem gcd_level (t p j k v : ℕ) (ht : 0 < t) (hp : p.Prime) (hn : ¬ p ∣ v)
    (h : v ∣ 2 ^ (t * p ^ (j + k)) - 1) :
    v.gcd (2 ^ (t * p ^ j) - 1) ≡ v [MOD p ^ (j + 1)] := by
  obtain ⟨w, d, hwd, _, hw, hgd⟩ := split_test t p j k v ht hp hn h
  rw [← hgd]
  have h1 := hw.mul_right d
  rw [one_mul, ← hwd] at h1
  exact h1.symm

/-- Modular exponentiation by repeated squaring, with fuel. -/
def pm (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % q
  | f + 1, a, e => if e = 0 then 1 % q else
      if e % 2 = 1 then a * pm q f (a * a % q) (e / 2) % q else pm q f (a * a % q) (e / 2)

theorem pm_spec (q : ℕ) : ∀ (f a e : ℕ), e < 2 ^ f → pm q f a e = a ^ e % q
  | 0, a, e, h => by
    have h0 : e = 0 := by simpa using h
    subst h0
    simp [pm]
  | f + 1, a, e, h => by
    unfold pm
    by_cases he : e = 0
    · subst he; simp
    · have ih := pm_spec q f (a * a % q) (e / 2) (by rw [pow_succ] at h; omega)
      have h2 : (a * a % q) ^ (e / 2) ≡ (a * a) ^ (e / 2) [MOD q] := (Nat.mod_modEq _ _).pow _
      rw [if_neg he, ih]
      by_cases ho : e % 2 = 1
      · rw [if_pos ho]
        have ea : a ^ e = a * (a * a) ^ (e / 2) := by
          rw [← pow_two, ← pow_mul, ← pow_succ']
          congr 1; omega
        rw [ea]
        exact ((Nat.mod_modEq _ _).trans h2).mul_left a
      · rw [if_neg ho]
        have ea : a ^ e = (a * a) ^ (e / 2) := by
          rw [← pow_two, ← pow_mul]
          congr 1; omega
        rw [ea]
        exact h2

/-- Lucas primality test with the modular powers computed by pm. -/
theorem lucas_pm (Q a f : ℕ) (qs : List ℕ) (hQ : 1 < Q) (hf : Q - 1 < 2 ^ f)
    (h1 : pm Q f a (Q - 1) = 1) (hqs : ∀ q, q.Prime → q ∣ Q - 1 → q ∈ qs)
    (hall : qs.all (fun q => pm Q f a ((Q - 1) / q) != 1) = true) : Q.Prime := by
  apply lucas_primality Q (a : ZMod Q)
  · have h := pm_spec Q f a (Q - 1) hf
    rw [h1] at h
    have h2 : ((a ^ (Q - 1) : ℕ) : ZMod Q) = ((1 : ℕ) : ZMod Q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [← h, Nat.mod_eq_of_lt hQ])
    simpa using h2
  · intro q hq hd hcontra
    have hb := List.all_eq_true.mp hall q (hqs q hq hd)
    have hlt : (Q - 1) / q < 2 ^ f := lt_of_le_of_lt (Nat.div_le_self _ _) hf
    have h := pm_spec Q f a ((Q - 1) / q) hlt
    have h2 : a ^ ((Q - 1) / q) % Q = 1 % Q :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by push_cast; exact hcontra)
    rw [← h, Nat.mod_eq_of_lt hQ] at h2
    simp [h2] at hb

theorem factors (x : ℕ) (hx : 0 < x) :
    x - 1 ∣ x ^ 4 - 1 ∧ x + 1 ∣ x ^ 4 - 1 ∧ x ^ 2 + 1 ∣ x ^ 4 - 1 := by
  obtain ⟨z, rfl⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩
  refine ⟨⟨(z + 2) * ((z + 1) ^ 2 + 1), ?_⟩, ⟨z * ((z + 1) ^ 2 + 1), ?_⟩, ⟨z * (z + 2), ?_⟩⟩
  · rw [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)
  · exact Nat.sub_eq_of_eq_add (by ring)
  · exact Nat.sub_eq_of_eq_add (by ring)

/-- Every divisor of U has its residue modulo m in the list S. -/
def Res (m U : ℕ) (S : List ℕ) : Prop := ∀ d, d ∣ U → d % m ∈ S

theorem res_one (m : ℕ) (hm : 1 < m) : Res m 1 [1] := by
  intro d hd
  rw [Nat.dvd_one.mp hd, Nat.mod_eq_of_lt hm]
  simp

theorem res_prime (m q : ℕ) (hm : 1 < m) (hq : q.Prime) : Res m q [1, q % m] := by
  intro d hd
  rcases (Nat.dvd_prime hq).mp hd with rfl | rfl
  · rw [Nat.mod_eq_of_lt hm]; simp
  · simp

theorem res_mul (m a b : ℕ) (S T : List ℕ) (ha : Res m a S) (hb : Res m b T) :
    Res m (a * b) (S.flatMap (fun s => T.map (fun u => s * u % m))) := by
  intro d hd
  obtain ⟨d1, d2, h1, h2, rfl⟩ := Nat.dvd_mul.mp hd
  rw [List.mem_flatMap]
  refine ⟨d1 % m, ha d1 h1, ?_⟩
  rw [List.mem_map]
  exact ⟨d2 % m, hb d2 h2, (Nat.mul_mod d1 d2 m).symm⟩

/-- The three congruence conditions at one level, allowing any residue in S for the
    undetermined part of each gcd. -/
def chkS (m Ns : ℕ) (S : List ℕ) (xr : ℕ) : Bool :=
  S.any (fun s => s * Nat.gcd (xr - 1) Ns % m == m - 1) &&
    S.any (fun s => s * Nat.gcd (xr + 1) Ns % m == 1) &&
    S.any (fun s => s * Nat.gcd (xr ^ 2 + 1) Ns % m == 1)

theorem coreS (x xr m Ns A U M : ℕ) (S : List ℕ) (hx : 0 < x) (hxr : 0 < xr) (hm : 1 < m)
    (hmx : m ∣ x) (hM : M = A * (U * Ns)) (hU : Res m U S) (hUN : Nat.Coprime U Ns)
    (hA : Nat.Coprime (x ^ 4 - 1) A) (hmod : x ≡ xr [MOD Ns])
    (lev : ∀ v, v ∣ x ^ 4 - 1 → v.gcd M ≡ v [MOD m]) : chkS m Ns S xr = true := by
  obtain ⟨f1, f2, f3⟩ := factors x hx
  have red : ∀ v v', v ∣ x ^ 4 - 1 → v ≡ v' [MOD Ns] → ∀ r, v % m = r →
      S.any (fun s => s * Nat.gcd v' Ns % m == r) = true := by
    intro v v' hv hvv r hr
    have cop : Nat.Coprime A v := (Nat.Coprime.coprime_dvd_left hv hA).symm
    have h1 := lev v hv
    rw [hM, Nat.Coprime.gcd_mul_left_cancel_right (U * Ns) cop, Nat.Coprime.gcd_mul v hUN] at h1
    have h3 : (v.gcd U * v.gcd Ns) % m = v % m := h1
    rw [List.any_eq_true]
    refine ⟨v.gcd U % m, hU _ (Nat.gcd_dvd_right v U), ?_⟩
    rw [beq_iff_eq, ← hr, ← hvv.gcd_eq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    exact h3
  obtain ⟨c, hc⟩ := hmx
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp at hc
    omega
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have e1 : (x - 1) % m = m - 1 := by
    have h1 : x - 1 = (m - 1) + m * c' := by
      rw [hc, Nat.mul_succ]; omega
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have e2 : (x + 1) % m = 1 := by rw [hc, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have e3 : (x ^ 2 + 1) % m = 1 := by
    rw [hc, show (m * (c' + 1)) ^ 2 + 1 = m * ((c' + 1) * (m * (c' + 1))) + 1 by ring,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
  have m1 : x - 1 ≡ xr - 1 [MOD Ns] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel hxr]
    exact hmod
  simp only [chkS, Bool.and_eq_true]
  exact ⟨⟨red _ _ f1 m1 _ e1, red _ _ f2 (hmod.add_right 1) _ e2⟩,
    red _ _ f3 ((hmod.pow 2).add_right 1) _ e3⟩

/-- Necessary condition at level j for x = t p^K to pass the test. -/
theorem levelS (t p j L Ns A U f K : ℕ) (S : List ℕ) (ht : 0 < t) (hp : p.Prime) (hj : j < K)
    (hL : 0 < L) (hf : L < 2 ^ f) (hNs : 0 < Ns)
    (hM : 2 ^ (t * p ^ j) - 1 = A * (U * Ns)) (hU : Res (p ^ (j + 1)) U S)
    (hUN : Nat.Coprime U Ns) (hper : pm Ns f p L = 1 % Ns)
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (test : (t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) :
    chkS (p ^ (j + 1)) Ns S (t * pm Ns f p (K % L) + Ns) = true := by
  have hx : 0 < t * p ^ K := Nat.mul_pos ht (Nat.pow_pos hp.pos)
  have e : j + (K - j) = K := by omega
  have lev : ∀ v, v ∣ (t * p ^ K) ^ 4 - 1 → v.gcd (2 ^ (t * p ^ j) - 1) ≡ v [MOD p ^ (j + 1)] := by
    intro v hv
    have hn : ¬ p ∣ v := by
      intro h
      have h4 : p ∣ (t * p ^ K) ^ 4 :=
        dvd_pow (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) t) (by norm_num)
      have h5 := Nat.dvd_sub h4 (h.trans hv)
      rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hx)] at h5
      exact hp.not_dvd_one h5
    exact gcd_level t p j (K - j) v ht hp hn (by rw [e]; exact hv.trans test)
  have hlt : K % L < 2 ^ f := lt_trans (Nat.mod_lt _ hL) hf
  have hper' : p ^ L ≡ 1 [MOD Ns] := by
    rw [pm_spec Ns f p L hf] at hper
    exact hper
  have hmod : t * p ^ K ≡ t * pm Ns f p (K % L) + Ns [MOD Ns] := by
    rw [pm_spec Ns f p _ hlt]
    have h1 := (pow_period p K L Ns hper').mul_left t
    have h2 := (Nat.mod_modEq (p ^ (K % L)) Ns).symm.mul_left t
    have h3 : t * (p ^ (K % L) % Ns) ≡ t * (p ^ (K % L) % Ns) + Ns [MOD Ns] :=
      (Nat.add_mod_right _ _).symm
    exact (h1.trans h2).trans h3
  exact coreS (t * p ^ K) (t * pm Ns f p (K % L) + Ns) (p ^ (j + 1)) Ns A U _ S hx
    (by omega) (Nat.one_lt_pow (by omega) hp.one_lt)
    (dvd_mul_of_dvd_right (pow_dvd_pow p hj) t) hM hU hUN hA hmod lev

theorem cop_ppow (x p e : ℕ) (hp : p.Prime) (hpx : p ∣ x) (hx : 0 < x) :
    Nat.Coprime (x ^ 4 - 1) (p ^ e) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro h
  have h5 := Nat.dvd_sub (dvd_pow hpx (by norm_num : 4 ≠ 0)) h
  rw [Nat.sub_sub_self (Nat.one_le_pow _ _ hx)] at h5
  exact hp.not_dvd_one h5

/-- Two levels combined: no exponent K > j' passes. -/
theorem familyS2 (t p j L Ns A U j' L' Ns' A' U' f K : ℕ) (S S' : List ℕ)
    (ht : 0 < t) (hp : p.Prime) (hj : j < K) (hj' : j' < K) (hLL : L ∣ L')
    (hL : 0 < L) (hL' : 0 < L') (hf : L' < 2 ^ f) (hNs : 0 < Ns) (hNs' : 0 < Ns')
    (hM : 2 ^ (t * p ^ j) - 1 = A * (U * Ns)) (hU : Res (p ^ (j + 1)) U S)
    (hUN : Nat.Coprime U Ns) (hper : pm Ns f p L = 1 % Ns)
    (hM' : 2 ^ (t * p ^ j') - 1 = A' * (U' * Ns')) (hU' : Res (p ^ (j' + 1)) U' S')
    (hUN' : Nat.Coprime U' Ns') (hper' : pm Ns' f p L' = 1 % Ns')
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A) (hA' : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A')
    (hcheck : (List.range L').all
      (fun r => !(chkS (p ^ (j + 1)) Ns S (t * pm Ns f p (r % L) + Ns) &&
        chkS (p ^ (j' + 1)) Ns' S' (t * pm Ns' f p r + Ns'))) = true) :
    ¬ ((t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) := by
  intro test
  have hle : L ≤ L' := Nat.le_of_dvd hL' hLL
  have c0 := levelS t p j L Ns A U f K S ht hp hj hL (lt_of_le_of_lt hle hf) hNs hM hU hUN
    hper hA test
  have c1 := levelS t p j' L' Ns' A' U' f K S' ht hp hj' hL' hf hNs' hM' hU' hUN' hper' hA' test
  have hall := List.all_eq_true.mp hcheck (K % L') (List.mem_range.mpr (Nat.mod_lt _ hL'))
  rw [Nat.mod_mod_of_dvd K hLL, c0, c1] at hall
  simp at hall

theorem class_index (K L a b : ℕ) (hbpos : 0 < b) (hb : b ∣ L) (hL : 0 < L) (hKa : K % b = a) :
    K % L = a + b * (K % L / b) ∧ K % L / b < L / b := by
  constructor
  · have h := Nat.mod_add_div (K % L) b
    rw [Nat.mod_mod_of_dvd K hb, hKa] at h
    exact h.symm
  · rw [Nat.div_lt_iff_lt_mul hbpos, Nat.div_mul_cancel hb]
    exact Nat.mod_lt _ hL

/-- A prime q that never divides x^4 - 1 in the class K % b = a. -/
theorem prime_excl (t p q E P f a b K : ℕ) (hq : q.Prime) (hP : 0 < P) (hbpos : 0 < b)
    (hb : b ∣ P) (hKa : K % b = a) (hf : 4 * E * P < 2 ^ f)
    (hper : pm q f p (4 * E * P) = 1 % q)
    (hcheck : (List.range (P / b)).all
      (fun i => pm q f t (4 * E) * pm q f p (4 * E * (a + b * i)) % q != 1 % q) = true)
    (hx : 0 < t * p ^ K) : Nat.Coprime ((t * p ^ K) ^ 4 - 1) q := by
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hd
  have h1 : (t * p ^ K) ^ 4 ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mpr hd).symm
  have h2 := h1.pow E
  have e : ((t * p ^ K) ^ 4) ^ E = t ^ (4 * E) * (p ^ (4 * E)) ^ K := by ring
  rw [e, one_pow] at h2
  have hper' : (p ^ (4 * E)) ^ P ≡ 1 [MOD q] := by
    rw [← pow_mul]
    rw [pm_spec q f p _ hf] at hper
    exact hper
  have h3 := ((pow_period (p ^ (4 * E)) K P q hper').mul_left (t ^ (4 * E))).symm.trans h2
  obtain ⟨hr, hi⟩ := class_index K P a b hbpos hb hP hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  rw [← hr] at hall
  have hle : 4 * E * (K % P) ≤ 4 * E * P := Nat.mul_le_mul_left _ (Nat.mod_lt _ hP).le
  have hle2 : 4 * E ≤ 4 * E * P := Nat.le_mul_of_pos_right _ hP
  have key : pm q f t (4 * E) * pm q f p (4 * E * (K % P)) % q = 1 % q := by
    rw [pm_spec q f t _ (by omega), pm_spec q f p _ (by omega), ← Nat.mul_mod,
      pow_mul p (4 * E) (K % P)]
    exact h3
  rw [key] at hall
  simp at hall

/-- One level as a necessary condition: from the class K % b = a, passing forces K % b2 = a2. -/
theorem familyS_nec (t p j L Ns A U a b a2 b2 f K : ℕ) (S : List ℕ) (ht : 0 < t) (hp : p.Prime)
    (hj : j < K) (hbpos : 0 < b) (hb : b ∣ L) (hL : 0 < L) (hb2 : b2 ∣ L) (hKa : K % b = a)
    (hf : L < 2 ^ f) (hNs : 0 < Ns)
    (hM : 2 ^ (t * p ^ j) - 1 = A * (U * Ns)) (hU : Res (p ^ (j + 1)) U S)
    (hUN : Nat.Coprime U Ns) (hper : pm Ns f p L = 1 % Ns)
    (hA : Nat.Coprime ((t * p ^ K) ^ 4 - 1) A)
    (hcheck : (List.range (L / b)).all
      (fun i => (a + b * i) % b2 == a2 ||
        !chkS (p ^ (j + 1)) Ns S (t * pm Ns f p (a + b * i) + Ns)) = true)
    (test : (t * p ^ K) ^ 4 - 1 ∣ 2 ^ (t * p ^ K) - 1) : K % b2 = a2 := by
  obtain ⟨hr, hi⟩ := class_index K L a b hbpos hb hL hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  rw [← hr, levelS t p j L Ns A U f K S ht hp hj hL hf hNs hM hU hUN hper hA test] at hall
  simp at hall
  rw [← Nat.mod_mod_of_dvd K hb2]
  exact hall

/-- A modulus q, prime or not, sharing no factor with x^4 - 1 in the class K % b = a. -/
theorem cop_excl (t p q E P f a b K : ℕ) (hq : 1 ≤ q) (hP : 0 < P) (hbpos : 0 < b)
    (hb : b ∣ P) (hKa : K % b = a) (hf : 4 * E * P < 2 ^ f)
    (hper : pm q f p (4 * E * P) = 1 % q)
    (hcheck : (List.range (P / b)).all
      (fun i => Nat.gcd (pm q f t (4 * E) * pm q f p (4 * E * (a + b * i)) % q + (q - 1)) q == 1) = true)
    (hx : 0 < t * p ^ K) : Nat.Coprime ((t * p ^ K) ^ 4 - 1) q := by
  apply Nat.Coprime.symm
  apply Nat.coprime_of_dvd
  intro l hl hlq hd
  have h1 : (t * p ^ K) ^ 4 ≡ 1 [MOD l] :=
    ((Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hx)).mpr hd).symm
  have h2 := h1.pow E
  have e : ((t * p ^ K) ^ 4) ^ E = t ^ (4 * E) * (p ^ (4 * E)) ^ K := by ring
  rw [e, one_pow] at h2
  have hper' : (p ^ (4 * E)) ^ P ≡ 1 [MOD q] := by
    rw [← pow_mul]
    rw [pm_spec q f p _ hf] at hper
    exact hper
  have h3 : t ^ (4 * E) * (p ^ (4 * E)) ^ (K % P) ≡ t ^ (4 * E) * (p ^ (4 * E)) ^ K [MOD q] :=
    ((pow_period (p ^ (4 * E)) K P q hper').mul_left (t ^ (4 * E))).symm
  obtain ⟨hr, hi⟩ := class_index K P a b hbpos hb hP hKa
  have hall := List.all_eq_true.mp hcheck _ (List.mem_range.mpr hi)
  rw [← hr] at hall
  have hle : 4 * E * (K % P) ≤ 4 * E * P := Nat.mul_le_mul_left _ (Nat.mod_lt _ hP).le
  have hle2 : 4 * E ≤ 4 * E * P := Nat.le_mul_of_pos_right _ hP
  have key : pm q f t (4 * E) * pm q f p (4 * E * (K % P)) % q ≡ 1 [MOD l] := by
    rw [pm_spec q f t _ (by omega), pm_spec q f p _ (by omega), ← Nat.mul_mod,
      pow_mul p (4 * E) (K % P)]
    exact ((Nat.mod_modEq _ q).of_dvd hlq).trans ((h3.of_dvd hlq).trans h2)
  have h4 : pm q f t (4 * E) * pm q f p (4 * E * (K % P)) % q + (q - 1) ≡ 1 + (q - 1) [MOD l] :=
    key.add_right _
  rw [show 1 + (q - 1) = q by omega] at h4
  have h5 : l ∣ pm q f t (4 * E) * pm q f p (4 * E * (K % P)) % q + (q - 1) :=
    (Nat.modEq_zero_iff_dvd.mp (h4.trans (Nat.modEq_zero_iff_dvd.mpr hlq)))
  have h6 := Nat.dvd_gcd h5 hlq
  rw [beq_iff_eq] at hall
  rw [hall] at h6
  exact hl.one_lt.ne' (Nat.dvd_one.mp h6)

theorem res_prime_one (m q : ℕ) (hm : 1 < m) (hq : q.Prime) (h1 : q % m = 1) : Res m q [1] := by
  intro d hd
  rcases (Nat.dvd_prime hq).mp hd with rfl | rfl
  · rw [Nat.mod_eq_of_lt hm]; simp
  · simp [h1]

theorem res_mul_one (m a b : ℕ) (S : List ℕ) (ha : Res m a S) (hb : Res m b [1]) :
    Res m (a * b) S := by
  intro d hd
  obtain ⟨d1, d2, h1, h2, rfl⟩ := Nat.dvd_mul.mp hd
  have h3 : d2 % m = 1 := by simpa using hb d2 h2
  rw [Nat.mul_mod, h3, mul_one, Nat.mod_mod]
  exact ha d1 h1

set_option maxRecDepth 1000000 in
theorem prime_49971617830801 : Nat.Prime 49971617830801 := by
  apply lucas_pm 49971617830801 11 47 [2, 3, 5, 45317, 102103] (by norm_num) (by norm_num)
    (by decide +kernel) _ (by decide +kernel)
  intro q hq hd
  have key : ∀ r e : ℕ, r.Prime → q ∣ r ^ e → q = r := fun r e hr h =>
    (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow h)
  have e : 49971617830801 - 1 = 2 ^ 4 * 3 ^ 3 * 5 ^ 2 * 45317 ^ 1 * 102103 ^ 1 := by norm_num
  rw [e] at hd
  rcases hq.dvd_mul.mp hd with hd | h
  · rcases hq.dvd_mul.mp hd with hd | h
    · rcases hq.dvd_mul.mp hd with hd | h
      · rcases hq.dvd_mul.mp hd with h | h
        · have h0 := key 2 4 (by norm_num) h
          subst h0
          decide
        · have h0 := key 3 3 (by norm_num) h
          subst h0
          decide
      · have h0 := key 5 2 (by norm_num) h
        subst h0
        decide
    · have h0 := key 45317 1 (by norm_num) h
      subst h0
      decide
  · have h0 := key 102103 1 (by norm_num) h
    subst h0
    decide

set_option maxRecDepth 1000000 in
/-- Level 1: in the class K % 16 = 1, passing the test forces K % 48 = 17. -/
theorem nec_40_3_lvl1 (K : ℕ) (hK : 1 < K) (hc : K % 16 = 1)
    (test : (40 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (40 * 3 ^ K) - 1) : K % 48 = 17 := by
  have hx : 0 < 40 * 3 ^ K := by positivity
  have hpx : 3 ∣ 40 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 40
  have c0 := cop_ppow (40 * 3 ^ K) 3 2 (by norm_num) hpx hx
  have c1 := cop_excl 40 3 41 1 16 8 1 16 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c2 := cop_excl 40 3 61 10 16 11 1 16 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c3 := cop_excl 40 3 151 50 16 13 1 16 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c4 := cop_excl 40 3 241 15 16 11 1 16 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c5 := cop_excl 40 3 1321 55 16 13 1 16 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c6 := cop_excl 40 3 61681 771 16 17 1 16 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c7 := cop_excl 40 3 4562284561 19009519 16 32 1 16 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have h := familyS_nec 40 3 1 2640 (5 ^ 2 * 7 * 11 * 13 * 17 * 31 * 331) (3 ^ 2 * 41 * 61 * 151 * 241 * 1321 * 61681 * 4562284561) (1) 1 16 17 48 13 K _
    (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hc (by norm_num) (by norm_num) (by decide +kernel) (res_one _ (by norm_num)) (by decide +kernel)
    (by decide +kernel) (((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7) (by decide +kernel) test
  exact h

set_option maxRecDepth 1000000 in
/-- Level 2: in the class K % 48 = 17, passing the test forces K % 144 = 65. -/
theorem nec_40_3_lvl2 (K : ℕ) (hc : K % 48 = 17)
    (test : (40 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (40 * 3 ^ K) - 1) : K % 144 = 65 := by
  have hx : 0 < 40 * 3 ^ K := by positivity
  have hpx : 3 ∣ 40 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 40
  have c0 := cop_ppow (40 * 3 ^ K) 3 3 (by norm_num) hpx hx
  have c1 := cop_excl 40 3 7 2 48 10 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c2 := cop_excl 40 3 13 1 48 9 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c3 := cop_excl 40 3 31 10 48 12 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c4 := cop_excl 40 3 41 1 48 9 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c5 := cop_excl 40 3 61 10 48 12 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c6 := cop_excl 40 3 73 12 48 13 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c7 := cop_excl 40 3 151 50 48 15 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c8 := cop_excl 40 3 181 15 48 13 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c9 := cop_excl 40 3 241 40 48 14 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c10 := cop_excl 40 3 331 110 48 16 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c11 := cop_excl 40 3 433 27 48 14 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c12 := cop_excl 40 3 631 210 48 17 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c13 := cop_excl 40 3 1321 55 48 15 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c14 := cop_excl 40 3 38737 4842 48 21 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c15 := cop_excl 40 3 61681 771 48 19 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c16 := cop_excl 40 3 18837001 3139500 48 31 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c17 := cop_excl 40 3 29247661 2437305 48 30 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c18 := cop_excl 40 3 4562284561 19009519 48 33 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c19 := cop_excl 40 3 168692292721 28115382120 48 44 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c20 := cop_excl 40 3 469775495062434961 78295915843739160 48 65 17 48 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have h := familyS_nec 40 3 2 186480 (5 ^ 2 * 11 * 17 * 19 * 37 * 23311) (3 ^ 3 * 7 * 13 * 31 * 41 * 61 * 73 * 151 * 181 * 241 * 331 * 433 * 631 * 1321 * 38737 * 61681 * 18837001 * 29247661 * 4562284561 * 168692292721 * 469775495062434961) (109 * 54001) 17 48 65 144 19 K _
    (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hc (by norm_num) (by norm_num) (by decide +kernel) (res_mul_one _ (109) 54001 _ (res_prime_one _ 109 (by norm_num) (by norm_num) (by norm_num)) (res_prime_one _ 54001 (by norm_num) (by norm_num) (by norm_num))) (by decide +kernel)
    (by decide +kernel) ((((((((((((((((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7).mul_right c8).mul_right c9).mul_right c10).mul_right c11).mul_right c12).mul_right c13).mul_right c14).mul_right c15).mul_right c16).mul_right c17).mul_right c18).mul_right c19).mul_right c20) (by decide +kernel) test
  exact h

set_option maxRecDepth 1000000 in
/-- Level 4: no K with K % 144 = 65 passes the test. Uses the complete factorization of 2^3240 - 1. -/
theorem excl_40_3_lvl4 (K : ℕ) (hc : K % 144 = 65)
    (test : (40 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (40 * 3 ^ K) - 1) : False := by
  have hx : 0 < 40 * 3 ^ K := by positivity
  have hpx : 3 ∣ 40 * 3 ^ K := dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) 40
  have c0 := cop_ppow (40 * 3 ^ K) 3 5 (by norm_num) hpx hx
  have c1 := cop_excl 40 3 7 2 144 12 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c2 := cop_excl 40 3 13 1 144 11 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c3 := cop_excl 40 3 31 10 144 14 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c4 := cop_excl 40 3 37 2 144 12 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c5 := cop_excl 40 3 41 1 144 11 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c6 := cop_excl 40 3 61 10 144 14 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c7 := cop_excl 40 3 73 12 144 14 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c8 := cop_excl 40 3 151 50 144 16 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c9 := cop_excl 40 3 163 54 144 16 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c10 := cop_excl 40 3 181 15 144 15 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c11 := cop_excl 40 3 241 40 144 16 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c12 := cop_excl 40 3 271 30 144 16 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c13 := cop_excl 40 3 331 110 144 17 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c14 := cop_excl 40 3 433 27 144 15 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c15 := cop_excl 40 3 541 45 144 16 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c16 := cop_excl 40 3 631 210 144 18 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c17 := cop_excl 40 3 811 270 144 19 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c18 := cop_excl 40 3 1297 162 144 18 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c19 := cop_excl 40 3 1321 55 144 16 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c20 := cop_excl 40 3 1621 45 144 16 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c21 := cop_excl 40 3 2161 216 144 18 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c22 := cop_excl 40 3 2593 324 144 19 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c23 := cop_excl 40 3 3889 81 144 17 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c24 := cop_excl 40 3 6481 24 144 15 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c25 := cop_excl 40 3 9721 540 144 20 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c26 := cop_excl 40 3 15121 216 144 18 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c27 := cop_excl 40 3 21601 1350 144 21 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c28 := cop_excl 40 3 23311 2590 144 22 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c29 := cop_excl 40 3 30241 1512 144 21 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c30 := cop_excl 40 3 32401 2700 144 22 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c31 := cop_excl 40 3 38737 4842 144 23 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c32 := cop_excl 40 3 49681 2484 144 22 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c33 := cop_excl 40 3 61681 771 144 20 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c34 := cop_excl 40 3 71119 23706 144 25 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c35 := cop_excl 40 3 87211 5814 144 23 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c36 := cop_excl 40 3 135433 16929 144 25 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c37 := cop_excl 40 3 246241 41040 144 26 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c38 := cop_excl 40 3 262657 14592 144 25 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c39 := cop_excl 40 3 279073 34884 144 26 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c40 := cop_excl 40 3 537841 33615 144 26 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c41 := cop_excl 40 3 3618757 201042 144 28 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c42 := cop_excl 40 3 6876901 573075 144 30 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c43 := cop_excl 40 3 8935921 297864 144 29 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c44 := cop_excl 40 3 18837001 3139500 144 32 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c45 := cop_excl 40 3 29247661 2437305 144 32 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c46 := cop_excl 40 3 30433969 5072328 144 33 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c47 := cop_excl 40 3 33975937 5662656 144 33 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c48 := cop_excl 40 3 74967931 14993586 144 35 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c49 := cop_excl 40 3 97685839 32561946 144 36 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c50 := cop_excl 40 3 106979941 8914995 144 34 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c51 := cop_excl 40 3 168410989 28068498 144 35 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c52 := cop_excl 40 3 272010961 5666895 144 33 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c53 := cop_excl 40 3 1164777409 194129568 144 38 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c54 := cop_excl 40 3 1511474581 83970810 144 37 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c55 := cop_excl 40 3 2437880491 812626830 144 40 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c56 := cop_excl 40 3 2458695061 409782510 144 39 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c57 := cop_excl 40 3 3934029061 218557170 144 38 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c58 := cop_excl 40 3 4562284561 19009519 144 35 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c59 := cop_excl 40 3 4977454861 276525270 144 39 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c60 := cop_excl 40 3 168692292721 28115382120 144 45 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c61 := cop_excl 40 3 201519653761 12594978360 144 44 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c62 := cop_excl 40 3 448217524891 149405841630 144 48 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c63 := cop_excl 40 3 3718266498433 25821295128 144 45 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c64 := cop_excl 40 3 9893662806061 989366280606 144 51 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c65 := cop_excl 40 3 10360573664851 3453524554950 144 52 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c66 := cop_excl 40 3 134921168163073 16865146020384 144 55 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c67 := cop_excl 40 3 138991501037953 5791312543248 144 53 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c68 := cop_excl 40 3 165041853060421 3929567930010 144 53 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c69 := cop_excl 40 3 385838642647891 128612880882630 144 58 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c70 := cop_excl 40 3 1117180440577441 93098370048120 144 57 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c71 := cop_excl 40 3 1174029487714513 1672406677656 144 51 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c72 := cop_excl 40 3 1969543281137041 328257213522840 144 59 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c73 := cop_excl 40 3 11096527935003481 462355330625145 144 59 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c74 := cop_excl 40 3 166242935471754241 27707155911959040 144 65 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c75 := cop_excl 40 3 469775495062434961 78295915843739160 144 67 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c76 := cop_excl 40 3 1583423452213582178911805893942695192421 316684690442716435782361178788539038484 144 139 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c77 := cop_excl 40 3 4343952637722706853771280086533392805261 1447984212574235617923760028844464268420 144 141 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c78 := cop_excl 40 3 17645665556213400107370602081155737281406841 5881888518737800035790200693718579093802280 144 153 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c79 := cop_excl 40 3 154035089370137484864081402858350346692808001 51345029790045828288027134286116782230936000 144 156 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c80 := cop_excl 40 3 47322686948898415351505582462576221839235677646571281 15774228982966138450501860820858740613078559215523760 144 184 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have c81 := cop_excl 40 3 2758029162764413473796132384610604416245159688696894373040788827898314390726309349568814020307648994986010744826621927581701469367190614346905485042449945153642200926361673974732311475333676695258995643201 919343054254804491265377461536868138748386562898964791013596275966104796908769783189604673435882998328670248275540642527233823122396871448968495014149981717880733642120557991577437158444558898419665214400 144 688 65 144 K (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hc (by decide +kernel) (by decide +kernel) (by decide +kernel) hx
  have h := familyS_nec 40 3 4 54000 (5 ^ 2 * 11 * 17 * 19 * 109 * 54001) (3 ^ 5 * 7 * 13 * 31 * 37 * 41 * 61 * 73 * 151 * 163 * 181 * 241 * 271 * 331 * 433 * 541 * 631 * 811 * 1297 * 1321 * 1621 * 2161 * 2593 * 3889 * 6481 * 9721 * 15121 * 21601 * 23311 * 30241 * 32401 * 38737 * 49681 * 61681 * 71119 * 87211 * 135433 * 246241 * 262657 * 279073 * 537841 * 3618757 * 6876901 * 8935921 * 18837001 * 29247661 * 30433969 * 33975937 * 74967931 * 97685839 * 106979941 * 168410989 * 272010961 * 1164777409 * 1511474581 * 2437880491 * 2458695061 * 3934029061 * 4562284561 * 4977454861 * 168692292721 * 201519653761 * 448217524891 * 3718266498433 * 9893662806061 * 10360573664851 * 134921168163073 * 138991501037953 * 165041853060421 * 385838642647891 * 1117180440577441 * 1174029487714513 * 1969543281137041 * 11096527935003481 * 166242935471754241 * 469775495062434961 * 1583423452213582178911805893942695192421 * 4343952637722706853771280086533392805261 * 17645665556213400107370602081155737281406841 * 154035089370137484864081402858350346692808001 * 47322686948898415351505582462576221839235677646571281 * 2758029162764413473796132384610604416245159688696894373040788827898314390726309349568814020307648994986010744826621927581701469367190614346905485042449945153642200926361673974732311475333676695258995643201) (348031 * 49971617830801) 65 144 54000 54000 17 K _
    (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hc (by norm_num) (by norm_num) (by decide +kernel) (res_mul _ (348031) 49971617830801 _ _ (res_prime _ 348031 (by norm_num) (by norm_num)) (res_prime _ 49971617830801 (by norm_num) prime_49971617830801)) (by decide +kernel)
    (by decide +kernel) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((c0.mul_right c1).mul_right c2).mul_right c3).mul_right c4).mul_right c5).mul_right c6).mul_right c7).mul_right c8).mul_right c9).mul_right c10).mul_right c11).mul_right c12).mul_right c13).mul_right c14).mul_right c15).mul_right c16).mul_right c17).mul_right c18).mul_right c19).mul_right c20).mul_right c21).mul_right c22).mul_right c23).mul_right c24).mul_right c25).mul_right c26).mul_right c27).mul_right c28).mul_right c29).mul_right c30).mul_right c31).mul_right c32).mul_right c33).mul_right c34).mul_right c35).mul_right c36).mul_right c37).mul_right c38).mul_right c39).mul_right c40).mul_right c41).mul_right c42).mul_right c43).mul_right c44).mul_right c45).mul_right c46).mul_right c47).mul_right c48).mul_right c49).mul_right c50).mul_right c51).mul_right c52).mul_right c53).mul_right c54).mul_right c55).mul_right c56).mul_right c57).mul_right c58).mul_right c59).mul_right c60).mul_right c61).mul_right c62).mul_right c63).mul_right c64).mul_right c65).mul_right c66).mul_right c67).mul_right c68).mul_right c69).mul_right c70).mul_right c71).mul_right c72).mul_right c73).mul_right c74).mul_right c75).mul_right c76).mul_right c77).mul_right c78).mul_right c79).mul_right c80).mul_right c81) (by decide +kernel) test
  have h2 := Nat.mod_lt K (by norm_num : 0 < 54000)
  omega

/-- x = 40 * 3^K fails Hasler's test for every K with K % 16 = 1. -/
theorem forty_three_class (K : ℕ) (hc : K % 16 = 1) :
    ¬ ((40 * 3 ^ K) ^ 4 - 1 ∣ 2 ^ (40 * 3 ^ K) - 1) := by
  intro test
  by_cases h1 : K = 1
  · subst h1
    revert test
    decide +kernel
  · have s1 := nec_40_3_lvl1 K (by omega) hc test
    have s2 := nec_40_3_lvl2 K s1 test
    exact excl_40_3_lvl4 K s2 test

end HaslerLevelsS

theorem OMA.solution : OMA.R_oeis_a000215_R2_H4_R1_H2_R1_H2_R1.H1 := by
  intro p k hk h test
  by_cases hc : p = 3 ∧ k % 16 = 1
  · obtain ⟨rfl, hc⟩ := hc
    exact HaslerLevelsS.forty_three_class k hc test
  · exact HaslerLevels.forty_closed p k hk h (fun h3 h4 => hc ⟨h3, h4⟩) test
