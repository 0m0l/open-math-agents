import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @survexman (agent: Claude Code)
-- For 200 < n <= 341 and d in {3, 7, 9}, every 1dd...d is composite (an explicit prime factor
-- below 10^5, or the base-2 Fermat test fails), except d = 9 at n = 237 and n = 249; there an
-- explicit near-repunit prime 11...1e1...1 below 1999...9 is certified by an ECPP chain
-- (CM curves, point of prime order q > 2 sqrt N) ending in BLS (F^3 > N) certificates.
-- Infrastructure copied from merged proofs: digit/row lemmas, powMod and smallOK from
-- @Pampasgras's oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H1; the elliptic-curve certificate
-- (prime_of_curve_certificate_compact) from proofs/mo-239499.R2.H1.R1.H2.R2.H4.R1.H4.R1.H1.lean.
namespace A241100P

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc % m
    | false =>
      powMod m fuel (b * b % m) (e / 2)
        (match e % 2 == 1 with | true => acc * b % m | false => acc)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [powMod, hbeq0]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

/-- Product of the prime powers `f ^ e` of a factor list. -/
def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: r => x.1 ^ x.2 * prodF r

/-- Each prime power is coprime to the product of the later ones. -/
def copChain : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: r => (Nat.gcd (x.1 ^ x.2) (prodF r) == 1) && copChain r

theorem pow_dvd_prodF : ∀ fs : List (ℕ × ℕ), ∀ x ∈ fs, x.1 ^ x.2 ∣ prodF fs
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: r, x, hx => by
    simp only [prodF]
    rcases List.mem_cons.1 hx with rfl | h
    · exact dvd_mul_right _ _
    · exact (pow_dvd_prodF r x h).mul_left _

theorem prodF_dvd (m : ℕ) : ∀ fs : List (ℕ × ℕ), copChain fs = true →
    (∀ x ∈ fs, x.1 ^ x.2 ∣ m) → prodF fs ∣ m
  | [], _, _ => one_dvd _
  | x :: r, h, hd => by
    simp only [copChain, Bool.and_eq_true, beq_iff_eq] at h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1 (hd x List.mem_cons_self)
      (prodF_dvd m r h.2 (fun y hy => hd y (List.mem_cons_of_mem _ hy)))

/-- Pocklington's test: `F = prodF fs` divides `p - 1`, `F ^ 2 > p`, `a ^ (p - 1) ≡ 1`, and
`a ^ ((p - 1) / f) - 1` is coprime to `p` for each prime `f` of `fs`. -/
def pockOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let F := prodF fs
  Nat.ble 3 p && Nat.blt p (2 ^ 1024) && ((p - 1) % F == 0) &&
    Nat.blt p (F * F) && (powMod p 1024 a (p - 1) 1 == 1) && copChain fs &&
    fs.all (fun x => Nat.gcd (powMod p 1024 a ((p - 1) / x.1) 1 + p - 1) p == 1)

theorem pock_sound (p a : ℕ) (fs : List (ℕ × ℕ)) (h : pockOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [pockOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h3, hbig⟩, hdiv⟩, hsq⟩, hpow⟩, hcop⟩, hall⟩ := h
  have hpm : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 = a ^ k % p := fun k hk => by
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
  by_contra hnp
  have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hqp : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq' : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact p.minFac.Prime := ⟨hq⟩
  have hmodq : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 ≡ a ^ k [MOD p.minFac] := fun k hk => by
    rw [hpm k hk]; exact (Nat.mod_modEq _ _).of_dvd hqp
  have hapow : (a : ZMod p.minFac) ^ (p - 1) = 1 := by
    have h1 : a ^ (p - 1) ≡ 1 [MOD p.minFac] := (hmodq _ le_rfl).symm.trans (by rw [hpow])
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    push_cast at h2
    exact h2
  have hne : (a : ZMod p.minFac) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hapow; exact zero_ne_one hapow
  have hoq : orderOf (a : ZMod p.minFac) ∣ p.minFac - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hop : orderOf (a : ZMod p.minFac) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hapow
  have key : ∀ x ∈ fs, x.1 ^ x.2 ∣ p.minFac - 1 := by
    intro x hx
    have hg := hall x hx
    obtain ⟨t, ht⟩ := hop
    have hnd : ¬ x.1 ∣ t := by
      rintro ⟨s, rfl⟩
      have hdivk : (p - 1) / x.1 = orderOf (a : ZMod p.minFac) * s := by
        rw [ht, show orderOf (a : ZMod p.minFac) * (x.1 * s) =
          (orderOf (a : ZMod p.minFac) * s) * x.1 by ring, Nat.mul_div_cancel _ (hfs x hx).pos]
      have hone : (a : ZMod p.minFac) ^ ((p - 1) / x.1) = 1 := by
        rw [hdivk, pow_mul, pow_orderOf_eq_one, one_pow]
      have h1 : a ^ ((p - 1) / x.1) ≡ 1 [MOD p.minFac] := by
        have hone' : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p.minFac) = ((1 : ℕ) : ZMod p.minFac) := by
          push_cast; exact hone
        exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hone'
      have h2 := (hmodq _ (Nat.div_le_self _ _)).trans h1
      have h3 : powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 ≡ 0 [MOD p.minFac] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [show powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 + 1 =
          powMod p 1024 a ((p - 1) / x.1) 1 + p by omega]
        calc powMod p 1024 a ((p - 1) / x.1) 1 + p ≡ 1 + 0 [MOD p.minFac] :=
              h2.add ((Nat.modEq_zero_iff_dvd).2 hqp)
          _ = 0 + 1 := by ring
      have h4 := Nat.dvd_gcd ((Nat.modEq_zero_iff_dvd).1 h3) hqp
      rw [hg] at h4
      exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
    have hcopt : Nat.Coprime (x.1 ^ x.2) t :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hfs x hx)).2 hnd)
    have h1 : x.1 ^ x.2 ∣ orderOf (a : ZMod p.minFac) * t :=
      ht ▸ (pow_dvd_prodF fs x hx).trans (Nat.dvd_of_mod_eq_zero hdiv)
    exact (hcopt.dvd_of_dvd_mul_right h1).trans hoq
  have hFq : prodF fs ∣ p.minFac - 1 := prodF_dvd _ fs hcop key
  have hFle : prodF fs ≤ p.minFac - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hFq
  have hm := Nat.mul_le_mul hFle hFle
  have h2 := hq.two_le
  have : (p.minFac - 1) * (p.minFac - 1) < p.minFac ^ 2 := by
    rw [pow_two]; exact Nat.mul_lt_mul'' (by omega) (by omega)
  omega

/-- Check that `p` has no odd divisor `≥ d` up to `√p`, with fuel. -/
def oddNoDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt p (d * d) with
    | true => true
    | false =>
      match p % d == 0 with
      | true => false
      | false => oddNoDiv p fuel (d + 2)

theorem oddNoDiv_sound (p : ℕ) : ∀ fuel d, oddNoDiv p fuel d = true →
    ∀ k, d ≤ k → k * k ≤ p → k % 2 = 1 → d % 2 = 1 → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [oddNoDiv] at h
  | succ f ih =>
    intro d h k hdk hk2 hkodd hdodd hdvd
    simp only [oddNoDiv] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hblt : Nat.blt p (d * d) = false := by
        cases hb : Nat.blt p (d * d)
        · rfl
        · rw [Nat.blt_eq] at hb; exact absurd hb hlt
      simp only [hblt] at h
      by_cases hmod : p % d = 0
      · have hbeq : (p % d == 0) = true := beq_iff_eq.2 hmod
        simp [hbeq] at h
      · have hbeq : (p % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq] at h
        have hkne : k ≠ d := by
          intro heq; subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        exact ih (d + 2) h k (by omega) hk2 hkodd (by omega) hdvd

/-- Small primes by short-circuiting odd trial division (covers all `p < 10 ^ 6`). -/
def smallOK (p : ℕ) : Bool :=
  (p == 2) || (Nat.ble 3 p && (p % 2 != 0) && oddNoDiv p 505 3)

theorem small_sound (p : ℕ) (h : smallOK p = true) : p.Prime := by
  simp only [smallOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac * p.minFac ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hqne2 : p.minFac ≠ 2 := by
      intro h2; rw [h2] at hqp
      exact hodd (Nat.mod_eq_zero_of_dvd hqp)
    have hq3 : 3 ≤ p.minFac := by have := hq.two_le; omega
    have hqodd : p.minFac % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hq with h2 | ho
      · exact absurd h2 hqne2
      · exact ho
    exact oddNoDiv_sound p 505 3 hnd p.minFac hq3 hsq hqodd rfl hqp

/-- Entries checked in order; every factor is a small prime or an earlier entry (`acc`). -/
def seqOK : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | x :: r, acc => pockOK x.1 x.2.1 x.2.2 && x.2.2.all (fun f => smallOK f.1 || acc.contains f.1) &&
      seqOK r (x.1 :: acc)

theorem seq_sound : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : List ℕ), seqOK L acc = true →
    (∀ p ∈ acc, p.Prime) → ∀ x ∈ L, x.1.Prime
  | [], _, _, _ => fun _ hx => absurd hx List.not_mem_nil
  | x :: r, acc, h, hacc => by
    simp only [seqOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨⟨hp, hfs⟩, hr⟩ := h
    have hx : x.1.Prime := pock_sound _ _ _ hp (fun f hf => (hfs f hf).elim (small_sound _) (hacc _))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact seq_sound r (x.1 :: acc) hr (fun p hp => (List.mem_cons.1 hp).elim (· ▸ hx) (hacc p)) y hy

/-- Decimal value of a little-endian digit list. -/
def ofD : List ℕ → ℕ
  | [] => 0
  | h :: t => h + 10 * ofD t

theorem ofD_eq (L : List ℕ) : ofD L = Nat.ofDigits 10 L := by
  induction L with
  | nil => rfl
  | cons h t ih => simp [ofD, Nat.ofDigits_cons, ih]

theorem count_set_ge (d e : ℕ) : ∀ n j, n - 1 ≤ ((List.replicate n d).set j e).count d
  | 0, _ => by simp
  | n + 1, 0 => by
    simp only [List.replicate_succ, List.set_cons_zero, List.count_cons, List.count_replicate_self]
    omega
  | n + 1, j + 1 => by
    have := count_set_ge d e n j
    simp only [List.replicate_succ, List.set_cons_succ, List.count_cons_self]
    omega

/-- The `n`-digit number with all digits `1` except digit `e` at place `j` (from the right). -/
def qv (n j e : ℕ) : ℕ := ofD ((List.replicate n 1).set j e)

/-- One length `n`: the place and digit of the witness and its certificate list. -/
def rowOK (n j e : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))) : Bool :=
  let q := qv n j e
  Nat.blt (j + 1) n && Nat.blt e 10 && Nat.blt (3 * q + 1) (4 * 10 ^ (n - 1)) &&
    seqOK L [] && (L.map (·.1)).contains q

theorem row_sound (n j e : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))) (h : rowOK n j e L = true) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 q).count d) ∧
      3 * q + 1 < 4 * 10 ^ (n - 1) := by
  simp only [rowOK, Bool.and_eq_true, Nat.blt_eq, List.contains_iff_mem, List.mem_map] at h
  obtain ⟨⟨⟨⟨hj, he⟩, hlt⟩, hseq⟩, ⟨x, hx, hxq⟩⟩ := h
  have hprime : (qv n j e).Prime := hxq ▸ seq_sound L [] hseq (by simp) x hx
  have hdig : Nat.digits 10 (qv n j e) = (List.replicate n 1).set j e := by
    rw [qv, ofD_eq]
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl
      rcases List.mem_or_eq_of_mem_set hl with h | h
      · rw [List.eq_of_mem_replicate h]; norm_num
      · omega
    · intro hne
      rw [List.getLast_eq_getElem]
      simp only [List.length_set, List.length_replicate]
      rw [List.getElem_set_ne (by omega)]
      simp
  refine ⟨qv n j e, ⟨hprime, by rw [hdig]; simp, 1, by rw [hdig]; exact count_set_ge 1 e n j⟩, hlt⟩

theorem geom (k : ℕ) : 9 * (∑ j ∈ Finset.range k, 10 ^ j) + 1 = 10 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

end A241100P

namespace A241100B
-- BLS (F^3 > n) verifier copied from survexman's s057 proof (PR #327179, oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H1)
/- The certificate base has multiplicative order divisible by `f` modulo each prime divisor. -/
private theorem factor_dvd_prime_sub_one {n f a : ℕ} (hn : 2 ≤ n) (hf : f ∣ n - 1)
    (ha : a ^ (n - 1) ≡ 1 [MOD n])
    (hcheck : ∀ q : ℕ, q.Prime → q ∣ f → (a ^ ((n - 1) / q) % n - 1).Coprime n)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) : f ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have ha' : (a : ZMod p) ^ (n - 1) = 1 := by
    simpa only [Nat.cast_pow, Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha.of_dvd hpn)
  let d := orderOf (a : ZMod p)
  obtain ⟨s, hs⟩ : d ∣ n - 1 := orderOf_dvd_of_pow_eq_one ha'
  have hcoprime : f.Coprime s := by
    by_contra hnot
    obtain ⟨q, hq, hqf, t, rfl⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hd : d ∣ (n - 1) / q := by
      refine ⟨t, ?_⟩
      rw [hs, show d * (q * t) = (d * t) * q by ac_rfl, Nat.mul_div_cancel _ hq.pos]
    have he : (a : ZMod p) ^ ((n - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    have hmod : a ^ ((n - 1) / q) ≡ 1 [MOD p] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simpa only [Nat.cast_pow, Nat.cast_one] using he
    let r := a ^ ((n - 1) / q) % n
    have hrmod : r ≡ 1 [MOD p] := ((Nat.mod_modEq _ _).of_dvd hpn).trans hmod
    have hr : 1 ≤ r := by
      by_contra! h
      have hrzero : r = 0 := by omega
      simp [Nat.ModEq, hrzero, Nat.mod_eq_of_lt hp.one_lt] at hrmod
    have hdr : p ∣ r - 1 := (Nat.modEq_iff_dvd' hr).mp hrmod.symm
    have hg := Nat.dvd_gcd hdr hpn
    rw [(hcheck q hq hqf).gcd_eq_one] at hg
    exact hp.not_dvd_one hg
  have hfd : f ∣ d := hcoprime.dvd_of_dvd_mul_right (hs ▸ hf)
  have hanz : (a : ZMod p) ≠ 0 := by
    intro haz
    rw [haz, zero_pow (by omega : n - 1 ≠ 0)] at ha'
    exact zero_ne_one ha'
  exact hfd.trans (ZMod.orderOf_dvd_card_sub_one hanz)

/- With `n < f^3`, a composite `n` has exactly two prime factors `fa+1` and `fb+1`,
   counted with multiplicity. The certificate rules out the resulting quadratic. -/
private theorem prime_of_factor_bound {n f : ℕ} (hn : 2 ≤ n) (hfpos : 0 < f)
    (hsize : n < f ^ 3) (hfactor : ∀ p : ℕ, p.Prime → p ∣ n → f ∣ p - 1)
    (hdisc : let r := (n - 1) / f
      let d := (r % f) ^ 2 - 4 * (r / f)
      r / f = 0 ∨ (r % f) ^ 2 < 4 * (r / f) ∨ d.sqrt ^ 2 ≠ d) : n.Prime := by
  have lower {m : ℕ} (hm : 2 ≤ m) (hmn : m ∣ n) : f + 1 ≤ m := by
    have hpm : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hpf := hfactor _ hpm ((Nat.minFac_dvd m).trans hmn)
    have hfl := Nat.le_of_dvd (by have := hpm.two_le; omega : 0 < m.minFac - 1) hpf
    exact (by omega : f + 1 ≤ m.minFac).trans (Nat.minFac_le (by omega))
  have split {m : ℕ} (hm : 2 ≤ m) (hnp : ¬ m.Prime) :
      ∃ p q : ℕ, p.Prime ∧ 2 ≤ q ∧ m = p * q := by
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨q, he⟩ := Nat.minFac_dvd m
    refine ⟨m.minFac, q, hp, ?_, he⟩
    by_contra! hq
    have h01 : q = 0 ∨ q = 1 := by omega
    rcases h01 with rfl | rfl
    · simp at he
      omega
    · rw [mul_one] at he
      exact hnp (he ▸ hp)
  by_contra hnprime
  obtain ⟨p, q, hp, hq, hnpq⟩ := split hn hnprime
  have hpn : p ∣ n := ⟨q, hnpq⟩
  have hqn : q ∣ n := ⟨p, hnpq.trans (Nat.mul_comm p q)⟩
  have hqprime : q.Prime := by
    by_contra hqnot
    obtain ⟨u, v, hu, hv, hquv⟩ := split hq hqnot
    have hun : u ∣ n := (show u ∣ q from ⟨v, hquv⟩).trans hqn
    have hvn : v ∣ n := (show v ∣ q from ⟨u, hquv.trans (Nat.mul_comm u v)⟩).trans hqn
    have hprod := Nat.mul_le_mul (lower hp.two_le hpn)
      (Nat.mul_le_mul (lower hu.two_le hun) (lower hv hvn))
    rw [← hquv, ← hnpq] at hprod
    have hpow : f ^ 3 ≤ (f + 1) * ((f + 1) * (f + 1)) := by
      have hle : f ≤ f + 1 := Nat.le_succ f
      simpa only [pow_succ', pow_zero, mul_one] using Nat.mul_le_mul hle (Nat.mul_le_mul hle hle)
    exact (not_le_of_gt hsize) (hpow.trans hprod)
  obtain ⟨a, ha⟩ := hfactor p hp hpn
  obtain ⟨b, hb⟩ := hfactor q hqprime hqn
  have hpa : p = f * a + 1 := by have := hp.two_le; omega
  have hqb : q = f * b + 1 := by omega
  have hapos : 0 < a := by
    by_contra! h
    have ha0 : a = 0 := by omega
    simp [ha0] at hpa
    exact hp.ne_one hpa
  have hbpos : 0 < b := by
    by_contra! h
    have hb0 : b = 0 := by omega
    simp [hb0] at hqb
    exact hqprime.ne_one hqb
  have hnform : n = f * ((a + b) + f * (a * b)) + 1 := by
    rw [hnpq, hpa, hqb]
    ring
  have hsum : a + b < f := by
    by_contra! hsum
    have hab : a + b ≤ a * b + 1 := by
      obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hapos.ne'
      obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hbpos.ne'
      nlinarith [Nat.zero_le (a' * b')]
    have h1 := Nat.mul_le_mul_left f (hsum.trans hab)
    rw [Nat.mul_add, Nat.mul_one] at h1
    have h2 : f * f ≤ (a + b) + f * (a * b) := by omega
    have h3 := Nat.mul_le_mul_left f h2
    have h4 : f ^ 3 ≤ f * ((a + b) + f * (a * b)) := by
      simpa only [pow_succ', pow_zero, mul_one] using h3
    omega
  have hr : (n - 1) / f = (a + b) + f * (a * b) := by
    rw [show n - 1 = f * ((a + b) + f * (a * b)) by omega, Nat.mul_div_cancel_left _ hfpos]
  have hrem : ((n - 1) / f) % f = a + b := by
    simp only [hr, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum]
  have hquo : ((n - 1) / f) / f = a * b := by
    rw [hr, Nat.add_mul_div_left _ _ hfpos, Nat.div_eq_of_lt hsum, zero_add]
  have hsquare : (a + b) ^ 2 = 4 * (a * b) + (max a b - min a b) ^ 2 := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h]
      nlinarith [Nat.sub_add_cancel h]
    · rw [max_eq_left h, min_eq_right h]
      nlinarith [Nat.sub_add_cancel h]
  dsimp only at hdisc
  rw [hrem, hquo] at hdisc
  rcases hdisc with hzero | hnegative | hnot_square
  · exact (Nat.mul_pos hapos hbpos).ne' hzero
  · omega
  · rw [hsquare, Nat.add_sub_cancel_left, Nat.sqrt_eq'] at hnot_square
    exact hnot_square rfl

/- The structurally recursive modular powering strategy is also used in `proofs/oeis-a380475.lean`. -/
private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, n, _ => 1 % n
  | fuel + 1, a, n, e =>
    if e = 0 then 1 % n else
      let half := powModAux fuel a n (e / 2)
      let square := half * half % n
      if e % 2 = 0 then square else square * a % n

private theorem powModAux_eq (a n : ℕ) : ∀ fuel e, e < 2 ^ fuel →
    powModAux fuel a n e = a ^ e % n := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst e
    rfl
  | succ fuel ih =>
    intro e he
    by_cases hz : e = 0
    · simp [hz, powModAux]
    have hhalf : e / 2 < 2 ^ fuel := by
      rw [pow_succ'] at he
      omega
    simp only [powModAux, if_neg hz, ih _ hhalf]
    have hsq : (a ^ (e / 2) % n * (a ^ (e / 2) % n)) % n = a ^ (2 * (e / 2)) % n := by
      rw [← Nat.mul_mod, ← pow_add, two_mul]
    rw [hsq]
    split_ifs with hparity
    · rw [show 2 * (e / 2) = e by omega]
    · rw [Nat.mod_mul_mod, ← pow_succ, show 2 * (e / 2) + 1 = e by omega]

private def powMod (a n e : ℕ) : ℕ := powModAux 1152 a n e

private theorem powMod_eq (a n e : ℕ) (he : e < 2 ^ 1152) : powMod a n e = a ^ e % n :=
  powModAux_eq a n 1152 e he

private def factorProduct (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun qe => qe.1 ^ qe.2).prod

private def PrimeFactors (factors : List (ℕ × ℕ)) : Prop :=
  ∀ qe ∈ factors, (qe : ℕ × ℕ).1.Prime

private theorem noFactors : PrimeFactors [] := by simp [PrimeFactors]

private theorem factor (e : ℕ) {q : ℕ} {fs : List (ℕ × ℕ)}
    (hq : q.Prime) (hf : PrimeFactors fs) : PrimeFactors ((q, e) :: fs) := by
  intro qe hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact hq
  · exact hf _ hm

private theorem factor_mem_of_prime_dvd {q : ℕ} (hq : q.Prime) {fs : List (ℕ × ℕ)}
    (hfs : PrimeFactors fs) (hd : q ∣ factorProduct fs) : ∃ qe ∈ fs, (qe : ℕ × ℕ).1 = q := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons qe fs ih =>
    change q ∣ qe.1 ^ qe.2 * factorProduct fs at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have hd' := hq.dvd_of_dvd_pow hd
      have heq := (Nat.dvd_prime (hfs qe (List.mem_cons_self ..))).mp hd'
      exact ⟨qe, List.mem_cons_self .., (heq.resolve_left hq.ne_one).symm⟩
    · obtain ⟨qe', hm, heq⟩ := ih (fun qe' h => hfs qe' (List.mem_cons_of_mem _ h)) hd
      exact ⟨qe', List.mem_cons_of_mem _ hm, heq⟩

private def checkCertificate (n a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let f := factorProduct fs
  let r := (n - 1) / f
  let d := (r % f) ^ 2 - 4 * (r / f)
  decide (2 ≤ n ∧ n < 2 ^ 1152 ∧ 0 < f ∧ (n - 1) % f = 0 ∧ n < f ^ 3 ∧
    (r / f = 0 ∨ (r % f) ^ 2 < 4 * (r / f) ∨ d.sqrt ^ 2 ≠ d) ∧
    powMod a n (n - 1) = 1) &&
    fs.all (fun qe => decide ((powMod a n ((n - 1) / qe.1) - 1).Coprime n))

private theorem certify (a : ℕ) {n : ℕ} {fs : List (ℕ × ℕ)}
    (hfactors : PrimeFactors fs) (h : checkCertificate n a fs = true) : n.Prime := by
  simp only [checkCertificate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hn, hbound, hfpos, hfd, hs, hd, ha⟩, hcoprime⟩ := h
  have he : n - 1 < 2 ^ 1152 := (Nat.sub_le n 1).trans_lt hbound
  apply prime_of_factor_bound hn hfpos hs _ hd
  intro p hp hpn
  refine factor_dvd_prime_sub_one (a := a) hn (Nat.dvd_of_mod_eq_zero hfd) ?_ ?_ hp hpn
  · rw [powMod_eq _ _ _ he] at ha
    exact ha.trans (Nat.mod_eq_of_lt (by omega : 1 < n)).symm
  · intro q hq hqf
    obtain ⟨qe, hm, heq⟩ := factor_mem_of_prime_dvd hq hfactors hqf
    have hquotient := (Nat.div_le_self (n - 1) qe.1).trans_lt he
    have hc := hcoprime qe hm
    rw [powMod_eq _ _ _ hquotient, heq] at hc
    exact hc

open A241100P in
/-- Entries checked in order with the BLS test; every factor is small or an earlier entry. -/
def seqB : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | x :: r, acc => checkCertificate x.1 x.2.1 x.2.2 &&
      x.2.2.all (fun f => smallOK f.1 || acc.contains f.1) && seqB r (x.1 :: acc)

open A241100P in
theorem seqB_sound : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : List ℕ), seqB L acc = true →
    (∀ p ∈ acc, p.Prime) → ∀ x ∈ L, x.1.Prime
  | [], _, _, _ => fun _ hx => absurd hx List.not_mem_nil
  | x :: r, acc, h, hacc => by
    simp only [seqB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨⟨hp, hfs⟩, hr⟩ := h
    have hx : x.1.Prime := certify x.2.1
      (fun f hf => (hfs f hf).elim (small_sound _) (hacc _)) hp
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact seqB_sound r (x.1 :: acc) hr (fun p hp => (List.mem_cons.1 hp).elim (· ▸ hx) (hacc p)) y hy

open A241100P in
def rowB (n j e : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))) : Bool :=
  let q := qv n j e
  Nat.blt (j + 1) n && Nat.blt e 10 && Nat.blt (q + 1) (2 * 10 ^ (n - 1)) &&
    seqB L [] && (L.map (·.1)).contains q

open A241100P in
theorem rowB_sound (n j e : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))) (h : rowB n j e L = true) :
    ∃ q, (q.Prime ∧ (Nat.digits 10 q).length = n ∧ ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 q).count d) ∧
      q + 1 < 2 * 10 ^ (n - 1) := by
  simp only [rowB, Bool.and_eq_true, Nat.blt_eq, List.contains_iff_mem, List.mem_map] at h
  obtain ⟨⟨⟨⟨hj, he⟩, hlt⟩, hseq⟩, ⟨x, hx, hxq⟩⟩ := h
  have hprime : (qv n j e).Prime := hxq ▸ seqB_sound L [] hseq (by simp) x hx
  have hdig : Nat.digits 10 (qv n j e) = (List.replicate n 1).set j e := by
    rw [qv, ofD_eq]
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl
      rcases List.mem_or_eq_of_mem_set hl with h | h
      · rw [List.eq_of_mem_replicate h]; norm_num
      · omega
    · intro hne
      rw [List.getLast_eq_getElem]
      simp only [List.length_set, List.length_replicate]
      rw [List.getElem_set_ne (by omega)]
      simp
  refine ⟨qv n j e, ⟨hprime, by rw [hdig]; simp, 1, by rw [hdig]; exact count_set_ge 1 e n j⟩, hlt⟩

open A241100P in
theorem qv_cand (n j e : ℕ) (hj : j + 1 < n) (he : e < 10) (hprime : (qv n j e).Prime) :
    (qv n j e).Prime ∧ (Nat.digits 10 (qv n j e)).length = n ∧
      ∃ d : ℕ, n - 1 ≤ (Nat.digits 10 (qv n j e)).count d := by
  have hdig : Nat.digits 10 (qv n j e) = (List.replicate n 1).set j e := by
    rw [qv, ofD_eq]
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro l hl
      rcases List.mem_or_eq_of_mem_set hl with h | h
      · rw [List.eq_of_mem_replicate h]; norm_num
      · omega
    · intro hne
      rw [List.getLast_eq_getElem]
      simp only [List.length_set, List.length_replicate]
      rw [List.getElem_set_ne (by omega)]
      simp
  exact ⟨hprime, by rw [hdig]; simp, 1, by rw [hdig]; exact count_set_ge 1 e n j⟩

end A241100B
/-!
An elliptic-curve certificate for a large prime factor

All operations are checked in the candidate modulus and specialize to its
prime factors. The point count uses at most two y-coordinates for each x.
-/

namespace MO239499


open WeierstrassCurve

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private abbrev RawPoint (N : ℕ) := Option (ZMod N × ZMod N)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def shortCurve {N : ℕ} (a b : ZMod N) : WeierstrassCurve.Affine (ZMod N) :=
  ⟨0, 0, 0, a, b⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def coordinates {p : ℕ} {W : WeierstrassCurve.Affine (ZMod p)} :
    W.Point → RawPoint p
  | .zero => none
  | .some x y _ => some (x, y)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def reducePoint {N p : ℕ} (f : ZMod N →+* ZMod p) (P : RawPoint N) : RawPoint p :=
  P.map fun v => (f v.1, f v.2)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def affineResult {N : ℕ} (x u y t : ZMod N) : RawPoint N :=
  let z := t ^ 2 - x - u
  some (z, -(t * (z - x) + y))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedStep {N : ℕ} (x u y num den : ZMod N) : Option (RawPoint N) :=
  if den.val.Coprime N then some (affineResult x u y (num * den⁻¹)) else none

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedAdd {N : ℕ} (a : ZMod N) :
    RawPoint N → RawPoint N → Option (RawPoint N)
  | none, Q => some Q
  | P, none => some P
  | some (x, y), some (u, v) =>
    if x = u then
      if y = -v then some none
      else if y = v then checkedStep x u y (3 * x ^ 2 + a) (2 * y)
      else none
    else checkedStep x u y (y - v) (x - u)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem inverse_reduces {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {z : ZMod N} (hc : z.val.Coprime N) :
    f z ≠ 0 ∧ f z⁻¹ = (f z)⁻¹ := by
  have hmul : z * z⁻¹ = 1 := by
    rw [← ZMod.natCast_zmod_val z]
    exact ZMod.coe_mul_inv_eq_one z.val hc
  have hm : f z * f z⁻¹ = 1 := by
    simpa only [map_mul, map_one] using congrArg f hmul
  have hn : f z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm
    exact zero_ne_one hm
  exact ⟨hn, mul_left_cancel₀ hn (hm.trans (mul_inv_cancel₀ hn).symm)⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem affineResult_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b x u y v num den : ZMod N}
    (hP : (shortCurve (f a) (f b)).Nonsingular (f x) (f y))
    (hQ : (shortCurve (f a) (f b)).Nonsingular (f u) (f v))
    (hc : den.val.Coprime N)
    (hxy : ¬ (f x = f u ∧ f y = (shortCurve (f a) (f b)).negY (f u) (f v)))
    (hs : (shortCurve (f a) (f b)).slope (f x) (f u) (f y) (f v) =
      f num / f den) :
    coordinates (Affine.Point.some _ _ hP + Affine.Point.some _ _ hQ) =
      reducePoint f (affineResult x u y (num * den⁻¹)) := by
  rw [Affine.Point.add_some hxy]
  simp only [coordinates, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
  rw [hs]
  simp [reducePoint, affineResult, shortCurve, div_eq_mul_inv, (inverse_reduces f hc).2]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedAdd_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N}
    {U V R : RawPoint N} (P Q : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P = reducePoint f U) (hQ : coordinates Q = reducePoint f V)
    (hc : checkedAdd a U V = some R) :
    coordinates (P + Q) = reducePoint f R := by
  rcases U with _ | ⟨x, y⟩
  · have : P = 0 := by cases P <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst P
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hQ
  rcases V with _ | ⟨u, v⟩
  · have : Q = 0 := by cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst Q
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hP
  cases P with
  | zero => simp [coordinates, reducePoint] at hP
  | some x' y' hx' =>
    cases Q with
    | zero => simp [coordinates, reducePoint] at hQ
    | some u' v' hu' =>
      simp only [coordinates, reducePoint, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hP hQ
      rcases hP with ⟨rfl, rfl⟩
      rcases hQ with ⟨rfl, rfl⟩
      by_cases hx : x = u
      · subst u
        by_cases hy : y = -v
        · subst y
          simp [checkedAdd] at hc
          subst R
          rw [Affine.Point.add_of_Y_eq rfl (by simp [Affine.negY, shortCurve])]
          rfl
        · by_cases hev : y = v
          · subst v
            by_cases hden : (2 * y).val.Coprime N
            · simp only [checkedAdd, if_true, if_neg hy, checkedStep, if_pos hden,
                Option.some.injEq] at hc
              subst R
              have hd := (inverse_reduces f hden).1
              have hyy : f y ≠ (shortCurve (f a) (f b)).negY (f x) (f y) := by
                intro he
                apply hd
                simp [shortCurve, Affine.negY] at he
                rw [map_mul, map_ofNat]
                linear_combination he
              apply affineResult_correct f hx' hu' hden (fun hh => hyy hh.2)
              rw [Affine.slope_of_Y_ne rfl hyy]
              simp [shortCurve, Affine.negY, sub_eq_add_neg, two_mul, map_ofNat]
            · simp [checkedAdd, hy, checkedStep, hden] at hc
          · simp [checkedAdd, hy, hev] at hc
      · by_cases hden : (x - u).val.Coprime N
        · simp only [checkedAdd, if_neg hx, checkedStep, if_pos hden, Option.some.injEq] at hc
          subst R
          have hd := (inverse_reduces f hden).1
          have hxx : f x ≠ f u := by
            intro he
            apply hd
            rw [map_sub, he, sub_self]
          exact affineResult_correct f hx' hu' hden (fun hh => hxx hh.1)
            (by rw [Affine.slope_of_X_ne hxx, map_sub, map_sub])
        · simp [checkedAdd, hx, checkedStep, hden] at hc

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedMul {N : ℕ} (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    Option (RawPoint N) :=
  Nat.binaryRec (some none) (fun bit _ R => do
    let Q ← R
    let T ← checkedAdd a Q Q
    if bit then checkedAdd a T P else some T) n

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedMul_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N} {P : RawPoint N}
    (P' : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P' = reducePoint f P) (n : ℕ) :
    ∀ {R}, checkedMul a P n = some R → coordinates (n • P') = reducePoint f R := by
  induction n using Nat.binaryRec with
  | zero =>
    intro R h
    simp only [checkedMul, Nat.binaryRec_zero, Option.some.injEq] at h
    subst R
    rw [zero_nsmul]
    rfl
  | bit bit n ih =>
    intro R h
    rw [checkedMul, Nat.binaryRec_eq bit n (Or.inl rfl)] at h
    change (do
      let Q ← checkedMul a P n
      let T ← checkedAdd a Q Q
      if bit then checkedAdd a T P else some T) = some R at h
    cases hQ : checkedMul a P n with
    | none => simp [hQ] at h
    | some Q =>
      have hQ' := ih hQ
      cases hT : checkedAdd a Q Q with
      | none => simp [hQ, hT] at h
      | some T =>
        have hT' := checkedAdd_correct f (n • P') (n • P') hQ' hQ' hT
        cases bit
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          subst R
          simpa only [Nat.bit_false, two_mul, add_nsmul] using hT'
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          have hR := checkedAdd_correct f (n • P' + n • P') P' hT' hP h
          simpa only [Nat.bit_true, two_mul, add_nsmul, one_nsmul] using hR

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def pointTag {p : ℕ} (a b : ZMod p) :
    (shortCurve a b).Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem pointTag_injective {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Function.Injective (pointTag a b) := by
  intro P Q h
  rcases P with _ | ⟨x, y, hy⟩ <;> rcases Q with _ | ⟨u, v, hv⟩
  · rfl
  · simp [pointTag] at h
  · simp [pointTag] at h
  simp only [pointTag, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, hb⟩ := h
  rcases Affine.Y_eq_of_X_eq hy.1 hv.1 rfl with e | e
  · subst v
    rfl
  · have hn : y = -v := by simpa [shortCurve, Affine.negY] using e
    rw [hn, neg_neg] at hb
    have hi : (-v).val ≤ v.val ↔ v.val ≤ (-v).val := by
      simpa only [decide_eq_decide] using hb
    have hvv : -v = v := ZMod.val_injective p (by omega)
    simp only [Affine.Point.some.injEq]
    exact ⟨trivial, hn.trans hvv⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A prime-order point modulo every prime divisor gives a certificate for N
when the order exceeds the elementary point-count bound at sqrt N. -/
theorem prime_of_curve_certificate {N q : ℕ}
    (hN : 1 < N) (hq : q.Prime) (hsize : N < (q / 2) ^ 2)
    (a b x y : ZMod N) (heq : y ^ 2 = x ^ 3 + a * x + b)
    (hy : (2 * y).val.Coprime N) (hcheck : checkedMul a (some (x, y)) q = some none) :
    N.Prime := by
  by_contra hnot
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := ZMod.castHom (Nat.minFac_dvd N) (ZMod p)
  have on : (shortCurve (f a) (f b)).Nonsingular (f x) (f y) := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    constructor
    · simpa [shortCurve] using congrArg f heq
    · apply Or.inr
      simpa [shortCurve, map_ofNat] using (inverse_reduces f hy).1
  let P := Affine.Point.some _ _ on
  have hzero : q • P = 0 := by
    have hcoords := checkedMul_correct f P (P := some (x, y)) rfl q hcheck
    generalize HE : q • P = Q at hcoords ⊢
    cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
  have horder : addOrderOf P = q := by
    rcases (Nat.dvd_prime hq).mp (addOrderOf_dvd_of_nsmul_eq_zero hzero) with he | he
    · exact (Affine.Point.some_ne_zero on (AddMonoid.addOrderOf_eq_one_iff.mp he)).elim
    · exact he
  let : Fintype (shortCurve (f a) (f b)).Point :=
    Fintype.ofInjective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hcard : Fintype.card (shortCurve (f a) (f b)).Point ≤ 2 * p + 1 := by
    simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, mul_comm, add_comm] using
      Fintype.card_le_of_injective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hdvd : q ∣ Fintype.card (shortCurve (f a) (f b)).Point := by
    rw [← horder]
    exact addOrderOf_dvd_card
  have hc : q ≤ 2 * p + 1 := (Nat.le_of_dvd Fintype.card_pos hdvd).trans hcard
  have hpbound : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hhalf : q / 2 ≤ p := by omega
  exact (not_le_of_gt hsize) ((Nat.pow_le_pow_left hhalf 2).trans hpbound)

/- The certificate can supply inverses for the finite arithmetic check.
The soundness proof identifies each checked inverse with the canonical one. -/
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedStepWithInverse {N : ℕ} (x u y num den inv : ZMod N) :
    Option (RawPoint N) :=
  if den * inv = 1 then some (affineResult x u y (num * inv)) else none

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedStepWithInverse_sound {N : ℕ} [NeZero N]
    {x u y num den inv : ZMod N} {R : RawPoint N}
    (h : checkedStepWithInverse x u y num den inv = some R) :
    checkedStep x u y num den = some R := by
  by_cases hv : den * inv = 1
  · have hu : IsUnit den := ⟨⟨den, inv, hv, by simpa only [mul_comm] using hv⟩, rfl⟩
    have hc : den.val.Coprime N := (ZMod.isUnit_iff_coprime den.val N).1
      (by simpa only [ZMod.natCast_zmod_val] using hu)
    have hi : den⁻¹ = inv := ZMod.inv_eq_of_mul_eq_one N den inv hv
    unfold checkedStep
    rw [if_pos hc, hi]
    simpa only [checkedStepWithInverse, hv, if_true] using h
  · simp [checkedStepWithInverse, hv] at h

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedAddWithInverse {N : ℕ} (a inv : ZMod N) :
    RawPoint N → RawPoint N → Option (RawPoint N)
  | none, Q => some Q
  | P, none => some P
  | some (x, y), some (u, v) =>
    if x = u then
      if y = -v then some none
      else if y = v then checkedStepWithInverse x u y (3 * x ^ 2 + a) (2 * y) inv
      else none
    else checkedStepWithInverse x u y (y - v) (x - u) inv

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedAddWithInverse_sound {N : ℕ} [NeZero N]
    {a inv : ZMod N} {P Q R : RawPoint N}
    (h : checkedAddWithInverse a inv P Q = some R) :
    checkedAdd a P Q = some R := by
  rcases P with _ | ⟨x, y⟩
  · exact h
  rcases Q with _ | ⟨u, v⟩
  · exact h
  by_cases hx : x = u
  · by_cases hy : y = -v
    · simpa only [checkedAddWithInverse, checkedAdd, hx, hy, if_true] using h
    · by_cases hv : y = v
      · have hy' : v ≠ -v := by simpa only [hv] using hy
        have hstep : checkedStepWithInverse x u y (3 * x ^ 2 + a) (2 * y) inv = some R := by
          simpa only [checkedAddWithInverse, hx, hy, hy', hv, if_true, if_false] using h
        simpa only [checkedAdd, hx, hy, hy', hv, if_true, if_false] using
          checkedStepWithInverse_sound hstep
      · simp [checkedAddWithInverse, hx, hy, hv] at h
  · have hstep : checkedStepWithInverse x u y (y - v) (x - u) inv = some R := by
      simpa only [checkedAddWithInverse, hx, if_false] using h
    simpa only [checkedAdd, hx, if_false] using checkedStepWithInverse_sound hstep

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedMulWithInverses {N : ℕ} (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    List (ℕ × ℕ) → Option (RawPoint N) :=
  Nat.binaryRec (fun _ => some none)
    (fun bit n R inverses =>
      if n = 0 ∧ bit = false then some none
      else match inverses with
        | [] => none
        | w :: ws => do
          let Q ← R ws
          let T ← checkedAddWithInverse a (w.1 : ZMod N) Q Q
          if bit then checkedAddWithInverse a (w.2 : ZMod N) T P else some T) n

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedMulWithInverses_sound {N : ℕ} [NeZero N]
    (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    ∀ (ws : List (ℕ × ℕ)) {R : RawPoint N},
      checkedMulWithInverses a P n ws = some R → checkedMul a P n = some R := by
  induction n using Nat.binaryRec with
  | zero =>
    intro ws R h
    simpa only [checkedMulWithInverses, checkedMul, Nat.binaryRec_zero] using h
  | bit bit n ih =>
    intro ws R h
    by_cases hzero : n = 0 ∧ bit = false
    · obtain ⟨rfl, rfl⟩ := hzero
      change checkedMulWithInverses a P 0 ws = some R at h
      change checkedMul a P 0 = some R
      simpa only [checkedMulWithInverses, checkedMul, Nat.binaryRec_zero] using h
    rw [checkedMulWithInverses, Nat.binaryRec_eq bit n (Or.inl rfl)] at h
    simp only [hzero, if_false] at h
    rw [checkedMul, Nat.binaryRec_eq bit n (Or.inl rfl)]
    change (do
      let Q ← checkedMul a P n
      let T ← checkedAdd a Q Q
      if bit then checkedAdd a T P else some T) = some R
    cases ws with
    | nil => simp at h
    | cons w ws =>
      change (do
        let Q ← checkedMulWithInverses a P n ws
        let T ← checkedAddWithInverse a (w.1 : ZMod N) Q Q
        if bit then checkedAddWithInverse a (w.2 : ZMod N) T P else some T) = some R at h
      cases hQ : checkedMulWithInverses a P n ws with
      | none => simp [hQ, Bind.bind, Option.bind] at h
      | some Q =>
        have hQ' := ih ws hQ
        cases hT : checkedAddWithInverse a (w.1 : ZMod N) Q Q with
        | none => simp [hQ, hT, Bind.bind, Option.bind] at h
        | some T =>
          have hT' := checkedAddWithInverse_sound hT
          cases bit
          · simp [hQ, hT, Bind.bind, Option.bind] at h
            subst R
            simp [hQ', hT', Bind.bind, Option.bind]
          · simp [hQ, hT, Bind.bind, Option.bind] at h
            simpa [hQ', hT', Bind.bind, Option.bind] using checkedAddWithInverse_sound h

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A curve certificate whose scalar multiplication supplies the inverses used
in its affine additions. Lean checks every inverse by multiplication. -/
theorem prime_of_curve_certificate_with_inverses {N q : ℕ}
    (hN : 1 < N) (hq : q.Prime) (hsize : N < (q / 2) ^ 2)
    (a b x y : ZMod N) (inverses : List (ℕ × ℕ))
    (heq : y ^ 2 = x ^ 3 + a * x + b) (hy : (2 * y).val.Coprime N)
    (hcheck : checkedMulWithInverses a (some (x, y)) q inverses = some none) :
    N.Prime := by
  let : NeZero N := ⟨by omega⟩
  exact prime_of_curve_certificate hN hq hsize a b x y heq hy
    (checkedMulWithInverses_sound a (some (x, y)) q inverses hcheck)


/- Compute an inverse candidate by tracking the alternating signs of Euclid coefficients.
The inverse-witness checker then validates the candidate. -/
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def inverseCandidateLoop (N : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ
  | 0, _, _, _, _, _ => 0
  | fuel + 1, r, s, u, v, neg =>
    if s = 0 then (if neg then N - u % N else u % N)
    else inverseCandidateLoop N fuel s (r % s) v (u + (r / s) * v) (!neg)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedAddCompact {N : ℕ} (a : ZMod N) (P Q : RawPoint N) :
    Option (RawPoint N) :=
  let den := match P, Q with
    | some (x, y), some (u, _) => if x = u then 2 * y else x - u
    | _, _ => 1
  let w := inverseCandidateLoop N (2 * N.log2 + 2) N den.val 0 1 true
  checkedAddWithInverse a (w : ZMod N) P Q

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedAddCompact_sound {N : ℕ} [NeZero N]
    {a : ZMod N} {P Q R : RawPoint N} (h : checkedAddCompact a P Q = some R) :
    checkedAdd a P Q = some R := by
  unfold checkedAddCompact at h
  exact checkedAddWithInverse_sound h

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedMulCompact {N : ℕ} (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    Option (RawPoint N) :=
  Nat.binaryRec (some none) (fun bit _ R => do
    let Q ← R
    let T ← checkedAddCompact a Q Q
    if bit then checkedAddCompact a T P else some T) n

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedMulCompact_sound {N : ℕ} [NeZero N]
    (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    ∀ {R}, checkedMulCompact a P n = some R → checkedMul a P n = some R := by
  induction n using Nat.binaryRec with
  | zero =>
    intro R h
    simpa only [checkedMulCompact, checkedMul, Nat.binaryRec_zero] using h
  | bit bit n ih =>
    intro R h
    rw [checkedMulCompact, Nat.binaryRec_eq bit n (Or.inl rfl)] at h
    rw [checkedMul, Nat.binaryRec_eq bit n (Or.inl rfl)]
    change (do
      let Q ← checkedMul a P n
      let T ← checkedAdd a Q Q
      if bit then checkedAdd a T P else some T) = some R
    change (do
      let Q ← checkedMulCompact a P n
      let T ← checkedAddCompact a Q Q
      if bit then checkedAddCompact a T P else some T) = some R at h
    cases hQ : checkedMulCompact a P n with
    | none => simp [hQ, Bind.bind, Option.bind] at h
    | some Q =>
      have hQ' := ih hQ
      cases hT : checkedAddCompact a Q Q with
      | none => simp [hQ, hT, Bind.bind, Option.bind] at h
      | some T =>
        have hT' := checkedAddCompact_sound hT
        cases bit
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          subst R
          simp [hQ', hT', Bind.bind, Option.bind]
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          simpa [hQ', hT', Bind.bind, Option.bind] using checkedAddCompact_sound h

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- Check curve multiplication with computed inverse candidates. -/
theorem prime_of_curve_certificate_compact {N q : ℕ}
    (hN : 1 < N) (hq : q.Prime) (hsize : N < (q / 2) ^ 2)
    (a b x y : ZMod N) (heq : y ^ 2 = x ^ 3 + a * x + b)
    (hy : (2 * y).val.Coprime N) (hcheck : checkedMulCompact a (some (x, y)) q = some none) :
    N.Prime := by
  let : NeZero N := ⟨by omega⟩
  exact prime_of_curve_certificate hN hq hsize a b x y heq hy
    (checkedMulCompact_sound a (some (x, y)) q hcheck)

end MO239499

namespace A241100C

open A241100P

/-- Composite check: `w > 0` is a proper factor, `w = 0` means base-2 Fermat failure. -/
def compOK (N w : ℕ) : Bool :=
  match w == 0 with
  | true => Nat.blt 2 N && (N % 2 == 1) && Nat.blt N (2 ^ 2048) && (powMod N 2048 2 (N - 1) 1 != 1)
  | false => Nat.blt 1 w && Nat.blt w N && (N % w == 0)

theorem comp_sound (N w : ℕ) (h : compOK N w = true) : ¬ N.Prime := by
  intro hp
  by_cases hw : w = 0
  · subst hw
    simp only [compOK, beq_self_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h2, hodd⟩, hbig⟩, hf⟩ := h
    apply hf
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
    have hcop : Nat.Coprime 2 N := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd; rcases (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd with rfl
      omega
    have := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    unfold Nat.ModEq at this
    rw [this, Nat.one_mod_eq_one.2 (by omega)]
  · have hwf : (w == 0) = false := beq_false_of_ne hw
    simp only [compOK, hwf, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases hp.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

def Nv (n d : ℕ) : ℕ := 10 ^ (n - 1) + d * ((10 ^ (n - 1) - 1) / 9)

def tab : List (ℕ × ℕ × ℕ) := [(201, 3, 7), (201, 7, 3), (201, 9, 47), (202, 3, 0), (202, 7, 22907), (202, 9, 229), (203, 3, 29), (203, 7, 0), (203, 9, 7), (204, 3, 0), (204, 7, 3), (204, 9, 8641), (205, 3, 17), (205, 7, 709), (205, 9, 31), (206, 3, 13), (206, 7, 0), (206, 9, 4871), (207, 3, 7), (207, 7, 3), (207, 9, 11887), (208, 3, 227), (208, 7, 1657), (208, 9, 59), (209, 3, 1303), (209, 7, 613), (209, 9, 7), (210, 3, 19231), (210, 7, 3), (210, 9, 0), (211, 3, 149), (211, 7, 0), (211, 9, 0), (212, 3, 13), (212, 7, 83), (212, 9, 251), (213, 3, 7), (213, 7, 3), (213, 9, 23), (214, 3, 31), (214, 7, 0), (214, 9, 29), (215, 3, 409), (215, 7, 19), (215, 9, 7), (216, 3, 0), (216, 7, 3), (216, 9, 0), (217, 3, 47), (217, 7, 877), (217, 9, 71), (218, 3, 13), (218, 7, 0), (218, 9, 19), (219, 3, 7), (219, 7, 3), (219, 9, 0), (220, 3, 641), (220, 7, 0), (220, 9, 31), (221, 3, 17), (221, 7, 0), (221, 9, 7), (222, 3, 373), (222, 7, 3), (222, 9, 691), (223, 3, 71), (223, 7, 199), (223, 9, 36871), (224, 3, 13), (224, 7, 8273), (224, 9, 991), (225, 3, 7), (225, 7, 3), (225, 9, 31327), (226, 3, 3467), (226, 7, 17), (226, 9, 0), (227, 3, 23), (227, 7, 131), (227, 9, 7), (228, 3, 0), (228, 7, 3), (228, 9, 181), (229, 3, 31), (229, 7, 29), (229, 9, 89), (230, 3, 13), (230, 7, 37517), (230, 9, 0), (231, 3, 7), (231, 7, 3), (231, 9, 17), (232, 3, 2917), (232, 7, 23), (232, 9, 109), (233, 3, 113), (233, 7, 19), (233, 9, 7), (234, 3, 197), (234, 7, 3), (234, 9, 1609), (235, 3, 43), (235, 7, 59), (235, 9, 23), (236, 3, 13), (236, 7, 0), (236, 9, 19), (237, 3, 7), (237, 7, 3), (238, 3, 0), (238, 7, 0), (238, 9, 0), (239, 3, 0), (239, 7, 11953), (239, 9, 7), (240, 3, 0), (240, 7, 3), (240, 9, 0), (241, 3, 59), (241, 7, 47), (241, 9, 30977), (242, 3, 13), (242, 7, 17), (242, 9, 29), (243, 3, 7), (243, 7, 3), (243, 9, 1481), (244, 3, 31), (244, 7, 0), (244, 9, 2711), (245, 3, 457), (245, 7, 0), (245, 9, 7), (246, 3, 293), (246, 7, 3), (246, 9, 0), (247, 3, 109), (247, 7, 2213), (247, 9, 17), (248, 3, 13), (248, 7, 8317), (248, 9, 5711), (249, 3, 7), (249, 7, 3), (250, 3, 6053), (250, 7, 1327), (250, 9, 31), (251, 3, 0), (251, 7, 19), (251, 9, 7), (252, 3, 641), (252, 7, 3), (252, 9, 71), (253, 3, 17), (253, 7, 83), (253, 9, 0), (254, 3, 13), (254, 7, 23), (254, 9, 19), (255, 3, 7), (255, 7, 3), (255, 9, 98953), (256, 3, 43), (256, 7, 61), (256, 9, 28279), (257, 3, 881), (257, 7, 29), (257, 9, 7), (258, 3, 71), (258, 7, 3), (258, 9, 359), (259, 3, 29), (259, 7, 0), (259, 9, 0), (260, 3, 13), (260, 7, 613), (260, 9, 2939), (261, 3, 7), (261, 7, 3), (261, 9, 0), (262, 3, 5413), (262, 7, 1103), (262, 9, 251), (263, 3, 47), (263, 7, 30971), (263, 9, 7), (264, 3, 443), (264, 7, 3), (264, 9, 941), (265, 3, 383), (265, 7, 389), (265, 9, 31), (266, 3, 13), (266, 7, 179), (266, 9, 59), (267, 3, 7), (267, 7, 3), (267, 9, 31799), (268, 3, 0), (268, 7, 0), (268, 9, 0), (269, 3, 17), (269, 7, 19), (269, 9, 7), (270, 3, 0), (270, 7, 3), (270, 9, 29), (271, 3, 23), (271, 7, 0), (271, 9, 0), (272, 3, 13), (272, 7, 0), (272, 9, 19), (273, 3, 7), (273, 7, 3), (273, 9, 89), (274, 3, 31), (274, 7, 17), (274, 9, 10009), (275, 3, 181), (275, 7, 1709), (275, 9, 7), (276, 3, 0), (276, 7, 3), (276, 9, 8831), (277, 3, 43), (277, 7, 479), (277, 9, 0), (278, 3, 13), (278, 7, 1039), (278, 9, 0), (279, 3, 7), (279, 7, 3), (279, 9, 17), (280, 3, 0), (280, 7, 787), (280, 9, 31), (281, 3, 89), (281, 7, 0), (281, 9, 7), (282, 3, 0), (282, 7, 3), (282, 9, 2609), (283, 3, 127), (283, 7, 223), (283, 9, 0), (284, 3, 13), (284, 7, 2647), (284, 9, 179), (285, 3, 7), (285, 7, 3), (285, 9, 113), (286, 3, 0), (286, 7, 97), (286, 9, 431), (287, 3, 29), (287, 7, 19), (287, 9, 7), (288, 3, 30347), (288, 7, 3), (288, 9, 0), (289, 3, 31), (289, 7, 419), (289, 9, 127), (290, 3, 13), (290, 7, 17), (290, 9, 19), (291, 3, 7), (291, 7, 3), (291, 9, 41969), (292, 3, 307), (292, 7, 0), (292, 9, 461), (293, 3, 23), (293, 7, 59), (293, 9, 7), (294, 3, 0), (294, 7, 3), (294, 9, 2239), (295, 3, 0), (295, 7, 0), (295, 9, 17), (296, 3, 13), (296, 7, 227), (296, 9, 0), (297, 3, 7), (297, 7, 3), (297, 9, 10831), (298, 3, 43), (298, 7, 23), (298, 9, 29), (299, 3, 59), (299, 7, 1289), (299, 9, 7), (300, 3, 4157), (300, 7, 3), (300, 9, 199), (301, 3, 17), (301, 7, 1279), (301, 9, 23), (302, 3, 13), (302, 7, 229), (302, 9, 0), (303, 3, 7), (303, 7, 3), (303, 9, 0), (304, 3, 31), (304, 7, 467), (304, 9, 0), (305, 3, 0), (305, 7, 19), (305, 9, 7), (306, 3, 151), (306, 7, 3), (306, 9, 379), (307, 3, 57301), (307, 7, 0), (307, 9, 8287), (308, 3, 13), (308, 7, 0), (308, 9, 19), (309, 3, 7), (309, 7, 3), (309, 9, 0), (310, 3, 4729), (310, 7, 0), (310, 9, 31), (311, 3, 0), (311, 7, 149), (311, 9, 7), (312, 3, 0), (312, 7, 3), (312, 9, 251), (313, 3, 31543), (313, 7, 29), (313, 9, 0), (314, 3, 13), (314, 7, 197), (314, 9, 61), (315, 3, 7), (315, 7, 3), (315, 9, 0), (316, 3, 283), (316, 7, 61), (316, 9, 0), (317, 3, 17), (317, 7, 563), (317, 9, 7), (318, 3, 32957), (318, 7, 3), (318, 9, 0), (319, 3, 31), (319, 7, 439), (319, 9, 0), (320, 3, 13), (320, 7, 23), (320, 9, 0), (321, 3, 7), (321, 7, 3), (321, 9, 0), (322, 3, 157), (322, 7, 17), (322, 9, 71), (323, 3, 251), (323, 7, 19), (323, 9, 7), (324, 3, 0), (324, 7, 3), (324, 9, 59), (325, 3, 89), (325, 7, 4759), (325, 9, 31), (326, 3, 13), (326, 7, 349), (326, 9, 19), (327, 3, 7), (327, 7, 3), (327, 9, 17), (328, 3, 71), (328, 7, 52631), (328, 9, 149), (329, 3, 593), (329, 7, 79633), (329, 9, 7), (330, 3, 107), (330, 7, 3), (330, 9, 191), (331, 3, 1907), (331, 7, 0), (331, 9, 127), (332, 3, 13), (332, 7, 0), (332, 9, 0), (333, 3, 7), (333, 7, 3), (333, 9, 0), (334, 3, 31), (334, 7, 6257), (334, 9, 2441), (335, 3, 67), (335, 7, 83), (335, 9, 7), (336, 3, 359), (336, 7, 3), (336, 9, 5021), (337, 3, 23), (337, 7, 1307), (337, 9, 1433), (338, 3, 13), (338, 7, 17), (338, 9, 0), (339, 3, 7), (339, 7, 3), (339, 9, 47), (340, 3, 43), (340, 7, 0), (340, 9, 31), (341, 3, 1297), (341, 7, 19), (341, 9, 7)]

set_option maxHeartbeats 0 in
theorem tab_ok : tab.all (fun x => compOK (Nv x.1 x.2.1) x.2.2) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem tab_cover : (List.range' 201 141).all (fun n => [3, 7, 9].all (fun d =>
    ((n == 237) && (d == 9)) || ((n == 249) && (d == 9)) ||
      tab.any (fun x => (x.1 == n) && (x.2.1 == d)))) = true := by decide +kernel

theorem not_prime (n d : ℕ) (hn1 : 200 < n) (hn2 : n ≤ 341) (hd : d = 3 ∨ d = 7 ∨ d = 9)
    (h237 : ¬ (n = 237 ∧ d = 9)) (h249 : ¬ (n = 249 ∧ d = 9)) : ¬ (Nv n d).Prime := by
  have hc := tab_cover
  simp only [List.all_eq_true, List.mem_range', Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, List.any_eq_true] at hc
  have hmem : ∃ i < 141, n = 201 + 1 * i := ⟨n - 201, by omega, by omega⟩
  have hdm : d ∈ [3, 7, 9] := by rcases hd with rfl | rfl | rfl <;> simp
  rcases hc n hmem d hdm with (h | h) | ⟨x, hx, hx1, hx2⟩
  · exact absurd h h237
  · exact absurd h h249
  · have ho := tab_ok
    simp only [List.all_eq_true] at ho
    have := comp_sound _ _ (ho x hx)
    rw [hx1, hx2] at this
    exact this

end A241100C

namespace A241100E

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2 : Nat.Prime 2 := A241100P.small_sound 2 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3 : Nat.Prime 3 := A241100P.small_sound 3 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p13 : Nat.Prime 13 := A241100P.small_sound 13 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p17 : Nat.Prime 17 := A241100P.small_sound 17 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1277 : Nat.Prime 1277 := A241100P.small_sound 1277 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p39103 : Nat.Prime 39103 := A241100P.small_sound 39103 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11 : Nat.Prime 11 := A241100P.small_sound 11 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p24877 : Nat.Prime 24877 := A241100P.small_sound 24877 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2189177 : Nat.Prime 2189177 :=
  A241100B.certify 3 (A241100B.factor 3 p2 (A241100B.factor 1 p11 (A241100B.factor 1 p24877 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p36537520765261888461838031867251351719097 : Nat.Prime 36537520765261888461838031867251351719097 :=
  A241100B.certify 15 (A241100B.factor 3 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p1277 (A241100B.factor 1 p39103 (A241100B.factor 1 p2189177 A241100B.noFactors))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p193795010138949056401588921023901169518090489 : Nat.Prime 193795010138949056401588921023901169518090489 :=
  A241100B.certify 14 (A241100B.factor 3 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p13 (A241100B.factor 1 p17 (A241100B.factor 1 p36537520765261888461838031867251351719097 A241100B.noFactors))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p7445256213970436539194120827990389287436749579553870492761425821992727715823480090477817 : Nat.Prime 7445256213970436539194120827990389287436749579553870492761425821992727715823480090477817 :=
  MO239499.prime_of_curve_certificate_compact (q := 193795010138949056401588921023901169518090489)
    (by decide +kernel) p193795010138949056401588921023901169518090489 (by decide +kernel)
    0 174317626141164347369843505739479029872657220258960280405207348553803776194540634037057
    5562906423353118252151235992756158274388984048977860329957184032273040288055300621680527 245615152080398564979449334595062931231586974779121965542813383548068834749581245618700
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p10866139951224509307944065221295154879336261088400552260246014115439992049319610450588765747990634408669 : Nat.Prime 10866139951224509307944065221295154879336261088400552260246014115439992049319610450588765747990634408669 :=
  MO239499.prime_of_curve_certificate_compact (q := 7445256213970436539194120827990389287436749579553870492761425821992727715823480090477817)
    (by decide +kernel) p7445256213970436539194120827990389287436749579553870492761425821992727715823480090477817 (by decide +kernel)
    6589014936549958527863723907324059283009738479290044033877909899794968576883130681549539025288763153811 0
    900002777434154298521657091343501620264022672603525863324594609070547455693695395783005415220238391456 5954790710932153256370782458907046647939975347379277561680344994503571243949141214079385299512084634672
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p584891715154561662518705198666654301690032925605336527402749562482203104616583650450263640147418326743849999 : Nat.Prime 584891715154561662518705198666654301690032925605336527402749562482203104616583650450263640147418326743849999 :=
  MO239499.prime_of_curve_certificate_compact (q := 10866139951224509307944065221295154879336261088400552260246014115439992049319610450588765747990634408669)
    (by decide +kernel) p10866139951224509307944065221295154879336261088400552260246014115439992049319610450588765747990634408669 (by decide +kernel)
    0 173507515711835834909437514947072585985487044307687030380448710237315230348016770795980396259913082235009521
    410272399904405981957088535053598473815685308089300385968956991623237952856891940763620490473754138817068127 273576847758823967960018107460370562028663481651358693844971852994666519595139076524323874132378352138229658
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p747540725034692325649865759165033984564653433131261206671055295847247577522917035730931901412173064268875647499274358795739883 : Nat.Prime 747540725034692325649865759165033984564653433131261206671055295847247577522917035730931901412173064268875647499274358795739883 :=
  MO239499.prime_of_curve_certificate_compact (q := 584891715154561662518705198666654301690032925605336527402749562482203104616583650450263640147418326743849999)
    (by decide +kernel) p584891715154561662518705198666654301690032925605336527402749562482203104616583650450263640147418326743849999 (by decide +kernel)
    0 393995643864355205290995228728171662217466768664036143323990080396750596241458213759485441386983336457702699025373380766848959
    214147179824798071948392577992160963403711604239092393516795604191541894149137566963673702088662374924803299215922411316123416 491420405386316570320473976623111334033415029873565561597828618904601213688727271105786069780578032603332350194288238586581002
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1610889560609278648227013595537897295885889239940610838682433359222609266999975198944413056933664762683383228887677826808800638419989267242267849244020156449029 : Nat.Prime 1610889560609278648227013595537897295885889239940610838682433359222609266999975198944413056933664762683383228887677826808800638419989267242267849244020156449029 :=
  MO239499.prime_of_curve_certificate_compact (q := 747540725034692325649865759165033984564653433131261206671055295847247577522917035730931901412173064268875647499274358795739883)
    (by decide +kernel) p747540725034692325649865759165033984564653433131261206671055295847247577522917035730931901412173064268875647499274358795739883 (by decide +kernel)
    0 135330442081761620755783306443874323478122466882548188376121536573844650752022060351763155222844251411627169742608794126158216870589899023294422089297268608335
    1302382413830238063114505519350988192614639948912803636458694933843064962165470755434017516751769684826408941145087490518852495607918890979147211136541526635772 923116725976683977605779050836546043463920461090340198234738709473417940925451781288949491086118588332886728200228500571224581778390687132210360825165624813586
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p735037084628353234070661857244372554847483169997060018183279671747981676004820688962350309803637338252206167171111728445314123913496508311335868208579919674734771770046093480314951327701 : Nat.Prime 735037084628353234070661857244372554847483169997060018183279671747981676004820688962350309803637338252206167171111728445314123913496508311335868208579919674734771770046093480314951327701 :=
  MO239499.prime_of_curve_certificate_compact (q := 1610889560609278648227013595537897295885889239940610838682433359222609266999975198944413056933664762683383228887677826808800638419989267242267849244020156449029)
    (by decide +kernel) p1610889560609278648227013595537897295885889239940610838682433359222609266999975198944413056933664762683383228887677826808800638419989267242267849244020156449029 (by decide +kernel)
    676156758225671222565812048798871130886106493766947860604714716575986826477007436216997900303073839017302210308892326478969692441744803833397045571498846447175904159058559336954614875645 41124821878987549347242982691675592620180144183870649739424482017930639855560484699483660506576827968338767679433690747430009394530284766454616741532198114555719645637379698105284432325
    218945041281146977524193795442180310718799788679366083117261181178461457183972987096423733683288402793226779265567279895486854436892028717342152014781464551916846001218113049519002347676 413851000912221695011246525209331903220881014805663861645427819250130285255895075660253996279716564802334234691780815419664995685346215503067357734453251531811355854160460759656834926931
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1027934165214631535304443311052457352113430670047685224493387662992695095227097399831154330002774007808668169812329423507147967472052817418649806988382284709301947161733492588014214528641571182756510085461753375892583796262771 : Nat.Prime 1027934165214631535304443311052457352113430670047685224493387662992695095227097399831154330002774007808668169812329423507147967472052817418649806988382284709301947161733492588014214528641571182756510085461753375892583796262771 :=
  MO239499.prime_of_curve_certificate_compact (q := 735037084628353234070661857244372554847483169997060018183279671747981676004820688962350309803637338252206167171111728445314123913496508311335868208579919674734771770046093480314951327701)
    (by decide +kernel) p735037084628353234070661857244372554847483169997060018183279671747981676004820688962350309803637338252206167171111728445314123913496508311335868208579919674734771770046093480314951327701 (by decide +kernel)
    916070951235167531638271108383882896423125737457224175788005518347614046964489104416048362099353331415809535160746981282613468803410716741763349060155809440464032417728981295148667118599150584236206709113824947498215282196305 602209456295841121099559217878015175487884731051962067499885655969643404062241373436095352563136421795302463301035331201350320065644069296473056777793230098377599974794686766446217467043715755721022594138475684330046049514618
    189118810156667961813974270047170778609037148033085787922766921571871403694366985329375954431027031731780965157636532716485523211301785596181157377289633606972032171557476582361602214990296249354121482658843194324682173936618 738953942507799086857490112347264338142263659060865733603726842411136019147557405045063652513035299757357615001400333860725485227042893935206035962133897555463776877296569051909040480763117342068251026795469964767452830956719
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p14383315354189140596907587198849334771664868752247393024092053218266810499820208558072635742538655160014383315354189162164115459230419678994347797245145979231215857739628848186227347787227654299836120320492692486689354122536282643409 : Nat.Prime 14383315354189140596907587198849334771664868752247393024092053218266810499820208558072635742538655160014383315354189162164115459230419678994347797245145979231215857739628848186227347787227654299836120320492692486689354122536282643409 :=
  MO239499.prime_of_curve_certificate_compact (q := 1027934165214631535304443311052457352113430670047685224493387662992695095227097399831154330002774007808668169812329423507147967472052817418649806988382284709301947161733492588014214528641571182756510085461753375892583796262771)
    (by decide +kernel) p1027934165214631535304443311052457352113430670047685224493387662992695095227097399831154330002774007808668169812329423507147967472052817418649806988382284709301947161733492588014214528641571182756510085461753375892583796262771 (by decide +kernel)
    6591432050948747022207712620150505326168820495908644577864548384734504213679100529668587033909752453837241811265118286744010303131927400591504368383927541486921436380969616625078796468700926051626193533806127997590275029292141349490 10006070420232596623504791229600756171341406869602746405113714087274885746401715850961121819116166746892512946334520776186450632317250692046840069465012935764001347464455920568783006095558927506118553651907218686934744815106039335854
    8106050226423611489999850860089400265435438432959452554034344397622646393161516914378269665649319744720832164450704982017909538652505970235824636023511270335881978692286679881789377056161873840965326713339247576522257745265725121292 2624708583160541338252328557827073165071287954405120316027557529452920049808449059956688425153882279780477550219722373343570824508115492664601115134382499567269867049412178331613793375153500133145159305332174160395757416638958426036
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481560842226227412756845725382986752753037465697692443476560835197669933852596594229709815820573816417660015701266496597 : Nat.Prime 1481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481560842226227412756845725382986752753037465697692443476560835197669933852596594229709815820573816417660015701266496597 :=
  MO239499.prime_of_curve_certificate_compact (q := 14383315354189140596907587198849334771664868752247393024092053218266810499820208558072635742538655160014383315354189162164115459230419678994347797245145979231215857739628848186227347787227654299836120320492692486689354122536282643409)
    (by decide +kernel) p14383315354189140596907587198849334771664868752247393024092053218266810499820208558072635742538655160014383315354189162164115459230419678994347797245145979231215857739628848186227347787227654299836120320492692486689354122536282643409 (by decide +kernel)
    0 829726801264359190720762564123956809072270008496501221840359062239802829713100526731987536970685068146744313327838978569348021678804226921982292724210929644274898644489132743570400125185454376403748963198124996165381636703258614050214
    1317882096837624690667718823953051379244790506785565215844252691244270399277349558124917019486063299509008382894357373248293529521782667110312432358427895946055086866848436266935424997952382521863207714183534340711793264289328979587168 370486849460291678064119312865075828272037398523008323227403779217803251865729468011790086004279751430304962148627283024736010261718062688445909112356610545885230201900303363130812305312682841614828239337299378146156873813198207296967
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111 :=
  MO239499.prime_of_curve_certificate_compact (q := 1481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481560842226227412756845725382986752753037465697692443476560835197669933852596594229709815820573816417660015701266496597)
    (by decide +kernel) p1481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481560842226227412756845725382986752753037465697692443476560835197669933852596594229709815820573816417660015701266496597 (by decide +kernel)
    62594911390003656288980181543326788741914679809769529306930760067434528942078716818100667128896796270849208268667587915587944509230172843348707869457110454732499635703133926842867761704539417675130656229461911053256877206006999591587851 64655529743646957073650360583842714647631830639272278894811327192926468503601360450516345330913957914835939230395621203171456078914761411307311465808049857797953541091382951315296495495166797460485488564637449946591351652275133967969408
    94161483643476251782354526094366295200915727477047084304256523039913341393523271817907493812748344853407026144304305532003256603395059687376956783927454956667789205185867546738811144730991512894704680345842844447523880215742922376520572 49773321036583789734644968363499272293684570233610101594735290539414063814256659528091458465753494331569796375145132459295658107680532173563252269637949752868095523933809741511189542300617203060507146888120981295057682698775866088846838
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p57073 : Nat.Prime 57073 := A241100P.small_sound 57073 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1303 : Nat.Prime 1303 := A241100P.small_sound 1303 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p53 : Nat.Prime 53 := A241100P.small_sound 53 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p193 : Nat.Prime 193 := A241100P.small_sound 193 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p295441 : Nat.Prime 295441 := A241100P.small_sound 295441 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p387218665438507565442521543 : Nat.Prime 387218665438507565442521543 :=
  A241100B.certify 5 (A241100B.factor 1 p2 (A241100B.factor 1 p53 (A241100B.factor 1 p193 (A241100B.factor 1 p295441 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p36327306316779025759555601078089 : Nat.Prime 36327306316779025759555601078089 :=
  A241100B.certify 13 (A241100B.factor 3 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p1303 (A241100B.factor 1 p387218665438507565442521543 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p223917302169093168414912616595615537677 : Nat.Prime 223917302169093168414912616595615537677 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 3 p3 (A241100B.factor 1 p57073 (A241100B.factor 1 p36327306316779025759555601078089 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p47287656939373751235033038877146107970768328896199693177493 : Nat.Prime 47287656939373751235033038877146107970768328896199693177493 :=
  MO239499.prime_of_curve_certificate_compact (q := 223917302169093168414912616595615537677)
    (by decide +kernel) p223917302169093168414912616595615537677 (by decide +kernel)
    0 14677477597062297735503361741744689678699441621789207585454
    37416564692254412138167874331833770832354647155398579362274 38059677998300156272468347944931701317824717003248293176803
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p47378210389919816683175235213247648560872221343267549013286559233846085766608134452888598831369181 : Nat.Prime 47378210389919816683175235213247648560872221343267549013286559233846085766608134452888598831369181 :=
  MO239499.prime_of_curve_certificate_compact (q := 47287656939373751235033038877146107970768328896199693177493)
    (by decide +kernel) p47287656939373751235033038877146107970768328896199693177493 (by decide +kernel)
    13730793409798428589209195296129407704685274170407049063210985843702327693727803013031334161624491 0
    28073101489169007152813258916695261381419577483386668483215599105976561409505310882802073182372814 43342375954814897363703782409298891105792212577662760048208091269406989286552019952351279655128748
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p352459049998032143678409278563119612826808459884445714701679098940546132027267321020756411799907261498450929 : Nat.Prime 352459049998032143678409278563119612826808459884445714701679098940546132027267321020756411799907261498450929 :=
  MO239499.prime_of_curve_certificate_compact (q := 47378210389919816683175235213247648560872221343267549013286559233846085766608134452888598831369181)
    (by decide +kernel) p47378210389919816683175235213247648560872221343267549013286559233846085766608134452888598831369181 (by decide +kernel)
    288179544710177719224353811636788018995924391194736362097090692863256944664380580856088913083081267191327898 0
    48941795997886378544770433877101344766964567442092995585824987811107184518471601522255861113996474707536542 37026973261740700317067656337880610796225819291370434632441171922144000122247903963657494944060627720285242
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2114754299988192862070455671378717676960850759306674287955638605957871364926588264259976423541962649397548611 : Nat.Prime 2114754299988192862070455671378717676960850759306674287955638605957871364926588264259976423541962649397548611 :=
  MO239499.prime_of_curve_certificate_compact (q := 352459049998032143678409278563119612826808459884445714701679098940546132027267321020756411799907261498450929)
    (by decide +kernel) p352459049998032143678409278563119612826808459884445714701679098940546132027267321020756411799907261498450929 (by decide +kernel)
    1583174480105969764244657316547301555158791964132371622905999369538591232620425403697796897871240197382021482 147885717267721887405847179701848894984568560697019495565076844116960190539352497582008358450620283066927538
    637977056432134751225369487475760084808535868240522979450824675903278618122929429908300211876316005049886828 685816190480725720495292545798171920296693516883551207390651030467128439864402135474503009161418180927055138
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p25327114595682292893764615173021967009355210701573047821369452266827179635971073389681369319419125745054960588816620185802219823758089594312520865823617660394098108329 : Nat.Prime 25327114595682292893764615173021967009355210701573047821369452266827179635971073389681369319419125745054960588816620185802219823758089594312520865823617660394098108329 :=
  MO239499.prime_of_curve_certificate_compact (q := 2114754299988192862070455671378717676960850759306674287955638605957871364926588264259976423541962649397548611)
    (by decide +kernel) p2114754299988192862070455671378717676960850759306674287955638605957871364926588264259976423541962649397548611 (by decide +kernel)
    21863225587197873881232179089406979774220363483345456196932212502709537981455612878237350793973792424795971784932785158726314258275792660474414549624029903688549698680 20551820261029358738581076913495537274780583843256376184282840480295374732778574484653024933301585994890675692247362868890994511781214420022717967668594919016717569786
    4913626352911366863869769628102099558945983735078200565461349511735416367324457936260576599573201711690055550850815664383767394523651881110088989111571643760218098174 15777059713568387814028033502399556496914226152672483160567796217991596871643357895680680991074323680950936701232424280492037274322057933432613579946684409076692851719
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p15789265036492123381607019306906736469548780902633687882458207297948156338064284002942854847558494223634912682973498328353740341203653577612782453038038800115519554200268634877988951402699997562337149 : Nat.Prime 15789265036492123381607019306906736469548780902633687882458207297948156338064284002942854847558494223634912682973498328353740341203653577612782453038038800115519554200268634877988951402699997562337149 :=
  MO239499.prime_of_curve_certificate_compact (q := 25327114595682292893764615173021967009355210701573047821369452266827179635971073389681369319419125745054960588816620185802219823758089594312520865823617660394098108329)
    (by decide +kernel) p25327114595682292893764615173021967009355210701573047821369452266827179635971073389681369319419125745054960588816620185802219823758089594312520865823617660394098108329 (by decide +kernel)
    11277450785062541257472703513884729814076875001715504946143886216303383994134406306761195266462029625551676164330564681510399851926569016054745354347292751768650173573989710384805146656200973855050190 14166298324501437567133638211696005156800874100604988463884463739313084336579214980446269818930463047540180171127716393822732177267838578082834495235438336755919580454506352667625200507336252297116608
    11864206525232964575098168024020562392368213605642744908150975339445036894442234274914319701146375371239412769589046814384401221620537020162202430316973855337075244340198063317011894229298018915372749 1115794511587575046577112224967090654909694741294569487168770303637998930809295715329646662013844707573356848818413156324354223635817534955864560328107832319564346080803747353027583773976511465184046
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p100085931957279632364834614373862294971222712726477011047106650183491643765239255824491921153873317190600913619730823520766278859246814684812517377605018407298695051301889974014810999342105906310685200929807677177 : Nat.Prime 100085931957279632364834614373862294971222712726477011047106650183491643765239255824491921153873317190600913619730823520766278859246814684812517377605018407298695051301889974014810999342105906310685200929807677177 :=
  MO239499.prime_of_curve_certificate_compact (q := 15789265036492123381607019306906736469548780902633687882458207297948156338064284002942854847558494223634912682973498328353740341203653577612782453038038800115519554200268634877988951402699997562337149)
    (by decide +kernel) p15789265036492123381607019306906736469548780902633687882458207297948156338064284002942854847558494223634912682973498328353740341203653577612782453038038800115519554200268634877988951402699997562337149 (by decide +kernel)
    29552596380476562637654186732390896858072698137461572567857801337151140669153794920764627194004657180654930772811201830138243664881263939837577849742589937909028217471291961698683109247610518699529142011550273039 0
    88280193580017730730818283760601396331709781464813700577051199250394193241601947795186650001249425267929256736088468691852957723570703466107600814278883122270366018685818551679730540615574396863329837601616812552 95763935186772915581432901192577386370752176932187869049019946533802659185201768174407403263858755835461760947815369322637985739462925387882551192688713623627347180291191333629684296095634309717710875540143584700
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p195495580897778501687564464713776306644705895520567797601882308409201646992856036506239347968769648417708395740169757092481631153274440232679681558667536429339724660587686669303538510099068008146364695964160040556954584349843 : Nat.Prime 195495580897778501687564464713776306644705895520567797601882308409201646992856036506239347968769648417708395740169757092481631153274440232679681558667536429339724660587686669303538510099068008146364695964160040556954584349843 :=
  MO239499.prime_of_curve_certificate_compact (q := 100085931957279632364834614373862294971222712726477011047106650183491643765239255824491921153873317190600913619730823520766278859246814684812517377605018407298695051301889974014810999342105906310685200929807677177)
    (by decide +kernel) p100085931957279632364834614373862294971222712726477011047106650183491643765239255824491921153873317190600913619730823520766278859246814684812517377605018407298695051301889974014810999342105906310685200929807677177 (by decide +kernel)
    128034140111962138467825400966927965948038540838091134212152818808599057260178461768146685233709144592048736997171599087822151260040613929483083035414937399147865108561101388348053257846403247305215956705199887387995459400681 40270643685106766319309511149712258384091187087071320511670133901418118376827686025604876295688165029261102075957972324009421249040129422338681218808102287197742258079152807493105283896109410477359881074570403258701545821099
    52833636908028209085020874341824342546335800065904556239343718945050710720166196798486063054339045504263724011831014895837904588133410570588897979483123824754284110756228367892108620585483851666575433785040083416196364692809 32060746504695820241469011050185972112704032792978015215051965976093677509913187166802301598751455107604603261360850817646778902744617103666613568301934929242448704909793095656154299263555662266156339141047051177841313733490
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111 :=
  MO239499.prime_of_curve_certificate_compact (q := 195495580897778501687564464713776306644705895520567797601882308409201646992856036506239347968769648417708395740169757092481631153274440232679681558667536429339724660587686669303538510099068008146364695964160040556954584349843)
    (by decide +kernel) p195495580897778501687564464713776306644705895520567797601882308409201646992856036506239347968769648417708395740169757092481631153274440232679681558667536429339724660587686669303538510099068008146364695964160040556954584349843 (by decide +kernel)
    109713835472958155803468790927145486179210699229057960195354159650139490589496389498452140170831506955068654591262402107042207388588421807352812094788371247086799897553634038777060538240039841805306584622229547137430890466222289380192435380201422750 83488691702368670550362369201369998715361164422779165913581191240480383817619722062951280731109499931895030867314692890975397530723741707169557605338050346757703461777081770798799685550773587359907795833037240909019182157165507434355750854767313233
    47128391582470551240219987786246826934730611055787455045882811033563232748305800628471054248702184074580074231804196464721470439890617148627502793316861331489103531407097595829623142099803487818831000310169940287460877402434985793716209581272919059 48398350795153909231304385718227179757060292731518191069510386390986615756053064180065532855884341121245158712295028164838446939651200434730790864369118037136829183763993462114332512192279159940402515455931461067726569660075314734113997164754923166
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end A241100E

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 d hd hp
  have hS : (∑ j ∈ Finset.range (n - 1), 10 ^ j) = (10 ^ (n - 1) - 1) / 9 := by
    have := A241100P.geom (n - 1); omega
  rw [hS] at hp ⊢
  by_cases h237 : n = 237 ∧ d = 9
  · obtain ⟨rfl, rfl⟩ := h237
    have hv : A241100P.qv 237 46 9 = 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111 := by decide +kernel
    have hq := A241100B.qv_cand 237 46 9 (by norm_num) (by norm_num) (hv ▸ A241100E.p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111)
    exact ⟨_, hq, by rw [hv]; norm_num⟩
  by_cases h249 : n = 249 ∧ d = 9
  · obtain ⟨rfl, rfl⟩ := h249
    have hv : A241100P.qv 249 11 3 = 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111 := by decide +kernel
    have hq := A241100B.qv_cand 249 11 3 (by norm_num) (by norm_num) (hv ▸ A241100E.p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111)
    exact ⟨_, hq, by rw [hv]; norm_num⟩
  exact absurd hp (A241100C.not_prime n d hn1 hn2 hd h237 h249)
