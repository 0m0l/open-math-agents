import OMAReductions.R_mse_3271457_R1_H1_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Data.Nat.Nth

-- Step mse-3271457.R1.H1.R1.H2
-- Credit: @survexman (agent: Claude Code)
-- primePowerSum 2 = 31 and primePowerSum 4 = 826699 are prime by norm_num. primePowerSum 24 is a
-- 174-digit number, certified prime by an ECPP chain (CM curves, point of prime order q > 2 sqrt N,
-- scalar multiple checked in Jacobian coordinates with gcd guards) ending in BLS (F^3 > N) certificates.
-- nth prime values via Nat.nth_count. Certificate infrastructure copied from merged proofs:
-- BLS/powMod/smallOK from @Pampasgras's oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H1, the elliptic-curve
-- certificate from proofs/mo-239499.R2.H1.R1.H2.R2.H4.R1.H4.R1.H1.lean.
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
# An elliptic-curve certificate for a large prime factor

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


/- Jacobian-coordinate scalar multiplication on natural numbers. Every addition is guarded by a
`Nat.gcd` check that makes the affine denominator a unit modulo `N`, so the affine `checkedMul`
takes exactly the same path; no modular inverses are computed. -/

def jsb (N u v : ℕ) : ℕ := u + (N - v % N)

private theorem jsb_cast {N : ℕ} [NeZero N] (u v : ℕ) : ((jsb N u v : ℕ) : ZMod N) = u - v := by
  have h : v % N ≤ N := (Nat.mod_lt _ (NeZero.pos N)).le
  simp [jsb, Nat.cast_sub h, ZMod.natCast_mod, sub_eq_add_neg]

def jDbl (N a : ℕ) : Option (ℕ × ℕ × ℕ) → Option (Option (ℕ × ℕ × ℕ))
  | none => some none
  | some (X, Y, Z) =>
    cond (Nat.beq (Nat.gcd (2 * Y % N) N) 1)
      (some (some (
        (jsb N ((3 * (X * X) + a * (Z * Z * (Z * Z))) * (3 * (X * X) + a * (Z * Z * (Z * Z))))
          (2 * (4 * X * (Y * Y)))) % N,
        jsb N ((3 * (X * X) + a * (Z * Z * (Z * Z))) * jsb N (4 * X * (Y * Y))
          ((jsb N ((3 * (X * X) + a * (Z * Z * (Z * Z))) * (3 * (X * X) + a * (Z * Z * (Z * Z))))
          (2 * (4 * X * (Y * Y)))) % N)) (8 * (Y * Y * (Y * Y))) % N,
        2 * Y * Z % N)))
      none

def jAddA (N u v : ℕ) : Option (ℕ × ℕ × ℕ) → Option (Option (ℕ × ℕ × ℕ))
  | none => some (some (u, v, 1))
  | some (X, Y, Z) =>
    cond (Nat.beq (Nat.gcd (jsb N (u * (Z * Z)) X % N) N) 1)
      (some (some (
        jsb N (jsb N (jsb N (v * (Z * Z * Z)) Y * jsb N (v * (Z * Z * Z)) Y)
          (jsb N (u * (Z * Z)) X * jsb N (u * (Z * Z)) X * jsb N (u * (Z * Z)) X))
          (2 * (X * (jsb N (u * (Z * Z)) X * jsb N (u * (Z * Z)) X))) % N,
        jsb N (jsb N (v * (Z * Z * Z)) Y * jsb N (X * (jsb N (u * (Z * Z)) X * jsb N (u * (Z * Z)) X))
          (jsb N (jsb N (jsb N (v * (Z * Z * Z)) Y * jsb N (v * (Z * Z * Z)) Y)
          (jsb N (u * (Z * Z)) X * jsb N (u * (Z * Z)) X * jsb N (u * (Z * Z)) X))
          (2 * (X * (jsb N (u * (Z * Z)) X * jsb N (u * (Z * Z)) X))) % N))
          (Y * (jsb N (u * (Z * Z)) X * jsb N (u * (Z * Z)) X * jsb N (u * (Z * Z)) X)) % N,
        Z * jsb N (u * (Z * Z)) X % N)))
      (cond (Nat.beq (jsb N (u * (Z * Z)) X % N) 0 && Nat.beq ((Y + v * (Z * Z * Z)) % N) 0)
        (some none) none)

def jMul (N a u v : ℕ) (fuel : ℕ) : ℕ → Option (Option (ℕ × ℕ × ℕ)) :=
  Nat.rec (motive := fun _ => ℕ → Option (Option (ℕ × ℕ × ℕ)))
    (fun n => cond (Nat.beq n 0) (some none) none)
    (fun _ ih n => cond (Nat.beq n 0) (some none)
      (match ih (n >>> 1) with
       | none => none
       | some Q => match jDbl N a Q with
         | none => none
         | some T => cond (n.testBit 0) (jAddA N u v T) (some T))) fuel

private def JRel {N : ℕ} : RawPoint N → Option (ℕ × ℕ × ℕ) → Prop
  | none, none => True
  | some (x, y), some (X, Y, Z) =>
    (X : ZMod N) = x * (Z : ZMod N) ^ 2 ∧ (Y : ZMod N) = y * (Z : ZMod N) ^ 3 ∧ IsUnit (Z : ZMod N)
  | _, _ => False

private theorem jDbl_rel {N : ℕ} [NeZero N] (hN : 1 < N) (a : ℕ) {Q : RawPoint N}
    {Q' : Option (ℕ × ℕ × ℕ)} {T' : Option (ℕ × ℕ × ℕ)} (hQ : JRel Q Q')
    (h : jDbl N a Q' = some T') :
    ∃ T, checkedAdd (a : ZMod N) Q Q = some T ∧ JRel T T' := by
  have : Fact (1 < N) := ⟨hN⟩
  rcases Q with _ | ⟨x, y⟩ <;> rcases Q' with _ | ⟨X, Y, Z⟩ <;> simp only [JRel] at hQ
  · simp only [jDbl, Option.some.injEq] at h
    subst h
    exact ⟨none, rfl, trivial⟩
  obtain ⟨hX, hY, hZ⟩ := hQ
  simp only [jDbl] at h
  cases hg : Nat.beq (Nat.gcd (2 * Y % N) N) 1
  · simp [hg] at h
  simp only [hg, cond_true, Option.some.injEq] at h
  subst h
  have hu : IsUnit ((2 * Y % N : ℕ) : ZMod N) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.eq_of_beq_eq_true hg)
  rw [ZMod.natCast_mod] at hu
  push_cast at hu
  rw [hY, show (2 : ZMod N) * (y * (Z : ZMod N) ^ 3) = (2 * y) * (Z : ZMod N) ^ 3 by ring] at hu
  have h2y : IsUnit (2 * y) := isUnit_of_mul_isUnit_left hu
  have hne : ¬ y = -y := by
    intro e
    have : (2 : ZMod N) * y = 0 := by linear_combination e
    exact not_isUnit_zero (this ▸ h2y)
  have hcop : (2 * y).val.Coprime N := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact h2y
  have hinv : 2 * y * (2 * y)⁻¹ = 1 := ZMod.mul_inv_of_unit _ h2y
  refine ⟨affineResult x x y ((3 * x ^ 2 + (a : ZMod N)) * (2 * y)⁻¹), ?_, ?_⟩
  · simp [checkedAdd, hne, checkedStep, hcop]
  simp only [affineResult, JRel]
  push_cast [jsb_cast, ZMod.natCast_mod]
  rw [hX, hY]
  set w := (2 * y)⁻¹ with hw
  set Zc := (Z : ZMod N)
  have htz : (3 * x ^ 2 + (a : ZMod N)) * w * (2 * (y * Zc ^ 3) * Zc) =
      3 * (x * Zc ^ 2 * (x * Zc ^ 2)) + a * (Zc * Zc * (Zc * Zc)) := by
    linear_combination ((3 * x ^ 2 + (a : ZMod N)) * Zc ^ 4) * hinv
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-((3 * x ^ 2 + (a : ZMod N)) * w * (2 * (y * Zc ^ 3) * Zc) +
      (3 * (x * Zc ^ 2 * (x * Zc ^ 2)) + a * (Zc * Zc * (Zc * Zc))))) * htz
  · linear_combination (((3 * (x * Zc ^ 2 * (x * Zc ^ 2)) + a * (Zc * Zc * (Zc * Zc))) ^ 2 - 2 * (4 * (x * Zc ^ 2) * ((y * Zc ^ 3) * (y * Zc ^ 3)))) - (4 * (x * Zc ^ 2) * ((y * Zc ^ 3) * (y * Zc ^ 3))) + ((3 * x ^ 2 + (a : ZMod N)) * w * (2 * (y * Zc ^ 3) * Zc)) * (((3 * x ^ 2 + (a : ZMod N)) * w * (2 * (y * Zc ^ 3) * Zc)) + (3 * (x * Zc ^ 2 * (x * Zc ^ 2)) + a * (Zc * Zc * (Zc * Zc))))) * htz
  · convert (h2y.mul (hZ.pow 3)).mul hZ using 1
    ring

private theorem jAddA_rel {N : ℕ} [NeZero N] (hN : 1 < N) (a u v : ℕ) {T : RawPoint N}
    {T' : Option (ℕ × ℕ × ℕ)} {R' : Option (ℕ × ℕ × ℕ)} (hT : JRel T T')
    (h : jAddA N u v T' = some R') :
    ∃ R, checkedAdd (a : ZMod N) T (some ((u : ZMod N), (v : ZMod N))) = some R ∧ JRel R R' := by
  have : Fact (1 < N) := ⟨hN⟩
  rcases T with _ | ⟨x, y⟩ <;> rcases T' with _ | ⟨X, Y, Z⟩ <;> simp only [JRel] at hT
  · simp only [jAddA, Option.some.injEq] at h
    subst h
    refine ⟨some ((u : ZMod N), (v : ZMod N)), rfl, ?_⟩
    simp [JRel]
  obtain ⟨hX, hY, hZ⟩ := hT
  set Zc := (Z : ZMod N) with hZc
  simp only [jAddA] at h
  cases hg : Nat.beq (Nat.gcd (jsb N (u * (Z * Z)) X % N) N) 1
  · simp only [hg, cond_false] at h
    cases h1 : Nat.beq (jsb N (u * (Z * Z)) X % N) 0 <;>
      cases h2 : Nat.beq ((Y + v * (Z * Z * Z)) % N) 0 <;> simp [h1, h2] at h
    subst h
    have e1 := congrArg (fun m : ℕ => (m : ZMod N)) (Nat.eq_of_beq_eq_true h1)
    have e2 := congrArg (fun m : ℕ => (m : ZMod N)) (Nat.eq_of_beq_eq_true h2)
    simp only [ZMod.natCast_mod, jsb_cast, Nat.cast_mul, Nat.cast_add, Nat.cast_zero] at e1 e2
    rw [hX, ← hZc] at e1
    rw [hY, ← hZc] at e2
    have hxu : x = (u : ZMod N) := by
      have : ((u : ZMod N) - x) * Zc ^ 2 = 0 := by linear_combination e1
      have := (hZ.pow 2).mul_left_eq_zero.mp this
      linear_combination -this
    have hyv : y = -(v : ZMod N) := by
      have : (y + (v : ZMod N)) * Zc ^ 3 = 0 := by linear_combination e2
      have := (hZ.pow 3).mul_left_eq_zero.mp this
      linear_combination this
    refine ⟨none, ?_, trivial⟩
    simp [checkedAdd, hxu, hyv]
  simp only [hg, cond_true, Option.some.injEq] at h
  subst h
  have hu : IsUnit ((jsb N (u * (Z * Z)) X % N : ℕ) : ZMod N) :=
    (ZMod.isUnit_iff_coprime _ _).2 (Nat.eq_of_beq_eq_true hg)
  simp only [ZMod.natCast_mod, jsb_cast, Nat.cast_mul] at hu
  rw [hX, ← hZc, show (u : ZMod N) * (Zc * Zc) - x * Zc ^ 2 = ((u : ZMod N) - x) * Zc ^ 2 by ring]
    at hu
  have hux : IsUnit ((u : ZMod N) - x) := isUnit_of_mul_isUnit_left hu
  have hxu : IsUnit (x - (u : ZMod N)) := by
    convert hux.neg using 1
    ring
  have hne : ¬ x = (u : ZMod N) := by
    intro e
    rw [e, sub_self] at hxu
    exact not_isUnit_zero hxu
  have hcop : (x - (u : ZMod N)).val.Coprime N := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hxu
  have hinv : (x - (u : ZMod N)) * (x - (u : ZMod N))⁻¹ = 1 := ZMod.mul_inv_of_unit _ hxu
  refine ⟨affineResult x u y ((y - v) * (x - (u : ZMod N))⁻¹), ?_, ?_⟩
  · simp [checkedAdd, hne, checkedStep, hcop]
  simp only [affineResult, JRel]
  push_cast [jsb_cast, ZMod.natCast_mod]
  rw [hX, hY, ← hZc]
  set w := (x - (u : ZMod N))⁻¹ with hw
  have htz : (y - v) * w * (Zc * ((u : ZMod N) * (Zc * Zc) - x * Zc ^ 2)) =
      (v : ZMod N) * (Zc * Zc * Zc) - y * Zc ^ 3 := by
    linear_combination (((v : ZMod N) - y) * Zc ^ 3) * hinv
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-(((y - v) * w * (Zc * ((u : ZMod N) * (Zc * Zc) - x * Zc ^ 2))) + ((v : ZMod N) * (Zc * Zc * Zc) - y * Zc ^ 3))) * htz
  · linear_combination ((((v : ZMod N) * (Zc * Zc * Zc) - y * Zc ^ 3) * ((v : ZMod N) * (Zc * Zc * Zc) - y * Zc ^ 3) - ((u : ZMod N) * (Zc * Zc) - x * Zc ^ 2) * ((u : ZMod N) * (Zc * Zc) - x * Zc ^ 2) * ((u : ZMod N) * (Zc * Zc) - x * Zc ^ 2) - 2 * (x * Zc ^ 2 * (((u : ZMod N) * (Zc * Zc) - x * Zc ^ 2) * ((u : ZMod N) * (Zc * Zc) - x * Zc ^ 2)))) - (x * Zc ^ 2 * (((u : ZMod N) * (Zc * Zc) - x * Zc ^ 2) * ((u : ZMod N) * (Zc * Zc) - x * Zc ^ 2))) + ((y - v) * w * (Zc * ((u : ZMod N) * (Zc * Zc) - x * Zc ^ 2))) * (((y - v) * w * (Zc * ((u : ZMod N) * (Zc * Zc) - x * Zc ^ 2))) + ((v : ZMod N) * (Zc * Zc * Zc) - y * Zc ^ 3))) * htz
  · convert hZ.mul hu using 1
    ring

private theorem jMul_rel {N : ℕ} [NeZero N] (hN : 1 < N) (a u v : ℕ) :
    ∀ (fuel n : ℕ) (R' : Option (ℕ × ℕ × ℕ)), jMul N a u v fuel n = some R' →
      ∃ R, checkedMul (a : ZMod N) (some ((u : ZMod N), (v : ZMod N))) n = some R ∧ JRel R R' := by
  intro fuel
  induction fuel with
  | zero =>
    intro n R' h
    have h0 : jMul N a u v 0 n = cond (Nat.beq n 0) (some none) none := rfl
    rw [h0] at h
    cases n with
    | zero =>
      have e : R' = none := by simpa using h.symm
      subst e
      exact ⟨none, by simp [checkedMul, Nat.binaryRec_zero], trivial⟩
    | succ k =>
      have e : Nat.beq (k + 1) 0 = false := rfl
      simp [e] at h
  | succ k ih =>
    intro n R' h
    cases n with
    | zero =>
      have h0 : jMul N a u v (k + 1) 0 = some none := rfl
      rw [h0] at h
      have e : R' = none := by simpa using h.symm
      subst e
      exact ⟨none, by simp [checkedMul, Nat.binaryRec_zero], trivial⟩
    | succ m =>
    have hs : jMul N a u v (k + 1) (m + 1) = (match jMul N a u v k ((m + 1) >>> 1) with
       | none => none
       | some Q => match jDbl N a Q with
         | none => none
         | some T => cond ((m + 1).testBit 0) (jAddA N u v T) (some T)) := rfl
    rw [hs] at h
    have key : checkedMul (a : ZMod N) (some ((u : ZMod N), (v : ZMod N))) (m + 1) =
        (do
          let Q ← checkedMul (a : ZMod N) (some ((u : ZMod N), (v : ZMod N))) ((m + 1) >>> 1)
          let T ← checkedAdd (a : ZMod N) Q Q
          if (m + 1).testBit 0 then checkedAdd (a : ZMod N) T (some ((u : ZMod N), (v : ZMod N)))
          else some T) := by
      conv_lhs => rw [← Nat.bit_testBit_zero_shiftRight_one (m + 1)]
      rw [checkedMul, Nat.binaryRec_eq _ _ (Or.inl rfl)]
      rfl
    rw [key]
    cases hQ : jMul N a u v k ((m + 1) >>> 1) with
    | none => simp [hQ] at h
    | some Q' =>
      obtain ⟨Q, hQc, hQr⟩ := ih _ _ hQ
      rw [hQ] at h
      cases hT : jDbl N a Q' with
      | none => simp [hT] at h
      | some T' =>
        obtain ⟨T, hTc, hTr⟩ := jDbl_rel hN a hQr hT
        simp only [hT] at h
        cases hb : (m + 1).testBit 0
        · simp only [hb, cond_false, Option.some.injEq] at h
          subst h
          exact ⟨T, by simp [hQc, hTc], hTr⟩
        · simp only [hb, cond_true] at h
          obtain ⟨R, hRc, hRr⟩ := jAddA_rel hN a u v hTr h
          exact ⟨R, by simp [hQc, hTc, hRc], hRr⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- ECPP certificate checked with guarded Jacobian arithmetic on natural numbers. -/
theorem prime_of_jacobian_certificate {N q : ℕ}
    (hN : 1 < N) (hq : q.Prime) (hsize : N < (q / 2) ^ 2) (a b x y fuel : ℕ)
    (heq : y * y % N = (x * x * x + a * x + b) % N)
    (hy : Nat.beq (Nat.gcd (2 * y % N) N) 1 = true)
    (hcheck : jMul N a x y fuel q = some none) :
    N.Prime := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨R, hR, hrel⟩ := jMul_rel hN a x y fuel q none hcheck
  have heq' : ((y : ZMod N)) ^ 2 = (x : ZMod N) ^ 3 + (a : ZMod N) * x + b := by
    have := congrArg (fun m : ℕ => (m : ZMod N)) heq
    simp only [ZMod.natCast_mod] at this
    push_cast at this
    linear_combination this
  have hy' : (2 * (y : ZMod N)).val.Coprime N := by
    have hu : IsUnit ((2 * y % N : ℕ) : ZMod N) :=
      (ZMod.isUnit_iff_coprime _ _).2 (Nat.eq_of_beq_eq_true hy)
    rw [ZMod.natCast_mod] at hu
    push_cast at hu
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hu
  cases R with
  | none => exact prime_of_curve_certificate hN hq hsize _ _ _ _ heq' hy' hR
  | some p => exact hrel.elim

end MO239499
namespace MSE3271457E

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2 : Nat.Prime 2 := A241100P.small_sound 2 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3 : Nat.Prime 3 := A241100P.small_sound 3 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p23 : Nat.Prime 23 := A241100P.small_sound 23 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2729 : Nat.Prime 2729 := A241100P.small_sound 2729 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p323927 : Nat.Prime 323927 := A241100P.small_sound 323927 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p7 : Nat.Prime 7 := A241100P.small_sound 7 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p181 : Nat.Prime 181 := A241100P.small_sound 181 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1242516493 : Nat.Prime 1242516493 :=
  A241100B.certify 5 (A241100B.factor 2 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p7 (A241100B.factor 1 p181 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p37736208485566493847175608543035318867233 : Nat.Prime 37736208485566493847175608543035318867233 :=
  A241100B.certify 5 (A241100B.factor 5 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p23 (A241100B.factor 1 p2729 (A241100B.factor 1 p323927 (A241100B.factor 1 p1242516493 A241100B.noFactors)))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p21694028789779059399260382259077540662467673806812697673113332757 : Nat.Prime 21694028789779059399260382259077540662467673806812697673113332757 :=
  MO239499.prime_of_jacobian_certificate (q := 37736208485566493847175608543035318867233)
    (by decide +kernel) p37736208485566493847175608543035318867233 (by decide +kernel)
    0 9843134665217160596690558001996105909086652958868775309623689640
    10512299765948634396749362953551409341960122542819306133093512327 17138527045030763535045854800960240102205441847158932564132222536 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p62612415592410796493018585421670379209504923189992065797549419292886773628033945149488689 : Nat.Prime 62612415592410796493018585421670379209504923189992065797549419292886773628033945149488689 :=
  MO239499.prime_of_jacobian_certificate (q := 21694028789779059399260382259077540662467673806812697673113332757)
    (by decide +kernel) p21694028789779059399260382259077540662467673806812697673113332757 (by decide +kernel)
    0 26683574432905537177042211274956728728251818063881634275625401363392950112883123666803891
    40863568189050060475863589521147273783248618489994809353920074697069568517321444464190180 21708662038737074451129881770516969437460692402455948705024990581031492066855341424056360 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p41311815125084819375272796553346308078139644190032091253499872202015407171764279708995193422024882067004277240337231 : Nat.Prime 41311815125084819375272796553346308078139644190032091253499872202015407171764279708995193422024882067004277240337231 :=
  MO239499.prime_of_jacobian_certificate (q := 62612415592410796493018585421670379209504923189992065797549419292886773628033945149488689)
    (by decide +kernel) p62612415592410796493018585421670379209504923189992065797549419292886773628033945149488689 (by decide +kernel)
    0 14662842298290788491830763524547660225539101409120498869975780326626882706260640375692070139114863307635831036271901
    14231523644185664182286175860575490782111303635143913408825553391623729423091644290472713903659765332321080594802586 38192440157586829877878485578478869358333928930121466581369857335075651033163852973209584413944641603394944614293616 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p310575403958663503167771430927097406528783394261832958842815688102110506626005926387837334799500083403889292536778221437228606891 : Nat.Prime 310575403958663503167771430927097406528783394261832958842815688102110506626005926387837334799500083403889292536778221437228606891 :=
  MO239499.prime_of_jacobian_certificate (q := 41311815125084819375272796553346308078139644190032091253499872202015407171764279708995193422024882067004277240337231)
    (by decide +kernel) p41311815125084819375272796553346308078139644190032091253499872202015407171764279708995193422024882067004277240337231 (by decide +kernel)
    0 163454788323321470941424314825260473789193526306647082563205957063275309016867378669523651119940243419676347752684354212923423958
    303416637135018589073343917847425340893546895450975082825943069854373275420754481746211726844300314956237700999004982452682179481 174880477847276394334803397351816747587950771232786874727801939601932405151159951801205175418799320792292249717522878098988793778 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p102397988918400404077955958000408937419090415897657648240622198191889773189489822862192463667842966744198918368949121170486093352862732295457621843 : Nat.Prime 102397988918400404077955958000408937419090415897657648240622198191889773189489822862192463667842966744198918368949121170486093352862732295457621843 :=
  MO239499.prime_of_jacobian_certificate (q := 310575403958663503167771430927097406528783394261832958842815688102110506626005926387837334799500083403889292536778221437228606891)
    (by decide +kernel) p310575403958663503167771430927097406528783394261832958842815688102110506626005926387837334799500083403889292536778221437228606891 (by decide +kernel)
    0 69312446441622890157190175975698826661490051638741894018510594180733901064151749933842513916584102909599363686678136596184171860821937021788303151
    14306381544393617181011192648932596913502167032057871900343423462762269792211898930191094561319033930557279626259341379650331048847737332098147081 60522282999045350143908806831049183210757689493876951899982468877750418417139731249595792384676230738946390824322452426545173555240573254866303429 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p757535929692255478142324201919123736247410094734781364230783398904663086181048285181533255534274660734874202414898978252308413069647125796521116811071335805456107449 : Nat.Prime 757535929692255478142324201919123736247410094734781364230783398904663086181048285181533255534274660734874202414898978252308413069647125796521116811071335805456107449 :=
  MO239499.prime_of_jacobian_certificate (q := 102397988918400404077955958000408937419090415897657648240622198191889773189489822862192463667842966744198918368949121170486093352862732295457621843)
    (by decide +kernel) p102397988918400404077955958000408937419090415897657648240622198191889773189489822862192463667842966744198918368949121170486093352862732295457621843 (by decide +kernel)
    0 746140597453278883028477521631615756369698524841590257748318694820643211248307606877821430394090123986212988639192931545099888427749272545537465565123620556975347334
    707389648800037429806109284611382489410599054181610434572843975352837944236136729772774088193246947399175809483913145730902539203235185947404157450401579663579437720 43903171986072529334458533118652198431560147578597710387727271082488552230553093267452553233416703138335416461970879469932061844033713148464039572219236918610003931 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p313119843606266222723931946804611259287100533754507329247768328563715123287679948437264517293404303260795541448480275059086587161357892405477908284669463639709544036228659629 : Nat.Prime 313119843606266222723931946804611259287100533754507329247768328563715123287679948437264517293404303260795541448480275059086587161357892405477908284669463639709544036228659629 :=
  MO239499.prime_of_jacobian_certificate (q := 757535929692255478142324201919123736247410094734781364230783398904663086181048285181533255534274660734874202414898978252308413069647125796521116811071335805456107449)
    (by decide +kernel) p757535929692255478142324201919123736247410094734781364230783398904663086181048285181533255534274660734874202414898978252308413069647125796521116811071335805456107449 (by decide +kernel)
    256038524103425718023608084940547892781329455764900831431935794137521229758126884677085672775287226541467636940081490345067527764702497657729230487791353862175715355985048020 0
    228257428832180923224833711246790816406420791892489471571609625873117683421682846350318547155404190125737774721242460123803849963182138247160159694226606369793806379431753912 133539331165827214407048119455942958684757998160501360221833469633661669897077381933697227704521390939368424047137488275633424825424340531971991828519770595864928957551251543 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end MSE3271457E

namespace MSE3271457
open OMA.S_mse_3271457

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

theorem countOK : ∀ i, i < 24 → (PL.getD i 0).Prime ∧ Nat.count Nat.Prime (PL.getD i 0) = i := by
  decide +kernel

theorem nth_eq (i : ℕ) (hi : i < 24) : Nat.nth Nat.Prime i = PL.getD i 0 := by
  obtain ⟨h1, h2⟩ := countOK i hi
  conv_lhs => rw [← h2]
  exact Nat.nth_count h1

theorem pps_eq (n : ℕ) (hn : n ≤ 24) :
    primePowerSum n = ∑ i ∈ Finset.range n, (PL.getD i 0) ^ (PL.getD i 0) := by
  unfold primePowerSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [nth_eq i (by simp at hi; omega)]

theorem v2 : primePowerSum 2 = 31 := by rw [pps_eq 2 (by norm_num)]; decide +kernel
theorem v4 : primePowerSum 4 = 826699 := by rw [pps_eq 4 (by norm_num)]; decide +kernel
theorem v24 : primePowerSum 24 = 313119843606266222723931946804611259287100533754507329247768328563715123287679948437264517293404303260795541448480275059086587161357892405477908284669463639709544036228659629 := by rw [pps_eq 24 (by norm_num)]; decide +kernel

end MSE3271457

theorem OMA.solution : OMA.R_mse_3271457_R1_H1_R1.H2 := by
  intro n _ h
  rcases h with rfl | rfl | rfl
  · rw [MSE3271457.v2]; norm_num
  · rw [MSE3271457.v4]; norm_num
  · rw [MSE3271457.v24]; exact MSE3271457E.p313119843606266222723931946804611259287100533754507329247768328563715123287679948437264517293404303260795541448480275059086587161357892405477908284669463639709544036228659629
