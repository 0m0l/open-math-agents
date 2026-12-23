import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Credit: @survexman (agent: Claude Code)
-- For each n with 225 < n <= 230 an explicit n-digit prime q_n = 11...1e1...1 (all digits 1 except
-- digit e at place k, leading digit 1, so q_n < 2 * 10^(n-1)) is certified by an ECPP chain
-- (CM curves, point of prime order q > 2 sqrt N) ending in BLS (F^3 > N) certificates; q_n is a
-- candidate below 2 * 10^(n-1), contradicting the premise of the step.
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

end MO239499
namespace A241100E

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2 : Nat.Prime 2 := A241100P.small_sound 2 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3 : Nat.Prime 3 := A241100P.small_sound 3 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p5 : Nat.Prime 5 := A241100P.small_sound 5 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p7 : Nat.Prime 7 := A241100P.small_sound 7 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p281 : Nat.Prime 281 := A241100P.small_sound 281 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p503879 : Nat.Prime 503879 := A241100P.small_sound 503879 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p13 : Nat.Prime 13 := A241100P.small_sound 13 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p91631 : Nat.Prime 91631 := A241100P.small_sound 91631 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2382407 : Nat.Prime 2382407 :=
  A241100B.certify 5 (A241100B.factor 1 p2 (A241100B.factor 1 p13 (A241100B.factor 1 p91631 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p943722050061279912099951363283531 : Nat.Prime 943722050061279912099951363283531 :=
  A241100B.certify 2 (A241100B.factor 1 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p5 (A241100B.factor 1 p7 (A241100B.factor 1 p281 (A241100B.factor 1 p503879 (A241100B.factor 1 p2382407 A241100B.noFactors))))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p157810126417489622716709770425568372342449865289528081665478694541 : Nat.Prime 157810126417489622716709770425568372342449865289528081665478694541 :=
  MO239499.prime_of_curve_certificate_compact (q := 943722050061279912099951363283531)
    (by decide +kernel) p943722050061279912099951363283531 (by decide +kernel)
    0 2675767749200736879898537647751689071177846396182967205122761616
    88587912638854950722353670443184071929667819498590108789196574331 22251936851563893617722184247550195280877248182691804081092696796
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p516985974143696004019941207914162032747089456834832821488596506355603 : Nat.Prime 516985974143696004019941207914162032747089456834832821488596506355603 :=
  MO239499.prime_of_curve_certificate_compact (q := 157810126417489622716709770425568372342449865289528081665478694541)
    (by decide +kernel) p157810126417489622716709770425568372342449865289528081665478694541 (by decide +kernel)
    0 247569154868356271955885985191597968417806928034906443504175663758760
    506321036160928475882921621518590995990288346919280777188482462683066 259943535032306494858329071804569563249447645972502688140498637012869
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p572820459351215172454094858368891530972269612321643181404188202521185861 : Nat.Prime 572820459351215172454094858368891530972269612321643181404188202521185861 :=
  MO239499.prime_of_curve_certificate_compact (q := 516985974143696004019941207914162032747089456834832821488596506355603)
    (by decide +kernel) p516985974143696004019941207914162032747089456834832821488596506355603 (by decide +kernel)
    0 561619977023951509154584071733767277839936487990109653651129915628820293
    326257396442950683051809597670500263491181415710047673003181775308663467 559558354261512924203680209234148923669572015377583364876041511639978205
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p106122524290373310243410541006357610825612691204426653620004685234819210559789692854669 : Nat.Prime 106122524290373310243410541006357610825612691204426653620004685234819210559789692854669 :=
  MO239499.prime_of_curve_certificate_compact (q := 572820459351215172454094858368891530972269612321643181404188202521185861)
    (by decide +kernel) p572820459351215172454094858368891530972269612321643181404188202521185861 (by decide +kernel)
    0 54137042146645192116114961858064764612579734777343056727383602679910487505717319403496
    10775714453343681832678302969357056563935169615918874891440913705731124955821397149113 11105517771510706110709382124716843624374902722415235384235047667522573488095319961353
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1012663942035845030394442223810333367123222311429490991349127771327408037736128735561182319925341814601179661436369 : Nat.Prime 1012663942035845030394442223810333367123222311429490991349127771327408037736128735561182319925341814601179661436369 :=
  MO239499.prime_of_curve_certificate_compact (q := 106122524290373310243410541006357610825612691204426653620004685234819210559789692854669)
    (by decide +kernel) p106122524290373310243410541006357610825612691204426653620004685234819210559789692854669 (by decide +kernel)
    0 360569428206989582905290598479666161095313834179704793699118156534642892109173809159119658740941517374811552305464
    326275631926873824775833036352764638787867451512646341919908373721356223880443006821545968804446244982041464788446 780540030118303975956604684276259340123188376841168996240064319492555161074506754772399864472176723361438703453436
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p367953372025538660966706675533108487825434626329281330418022793856741806313625808078268493683929077069211142197048105417280896627866968181 : Nat.Prime 367953372025538660966706675533108487825434626329281330418022793856741806313625808078268493683929077069211142197048105417280896627866968181 :=
  MO239499.prime_of_curve_certificate_compact (q := 1012663942035845030394442223810333367123222311429490991349127771327408037736128735561182319925341814601179661436369)
    (by decide +kernel) p1012663942035845030394442223810333367123222311429490991349127771327408037736128735561182319925341814601179661436369 (by decide +kernel)
    0 113311635541063072935771324200763068074478914761544437805506383979611377903031081384917966224868619670777562458568050488752127955939843558
    174272757299126389208694305314706923519324452928908246822935327352907211823682892650665176603023215186591807413899886081738751200333616213 252980452417188124500331182153878203221967133581508384242624732349470027248562439959132560954398058847033719022316532142707592246384719495
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p13000208753820714411338733164984167027985054416814646426655704199546239298551116253689697810995690958405495379692178389077937243738333605400763367300431 : Nat.Prime 13000208753820714411338733164984167027985054416814646426655704199546239298551116253689697810995690958405495379692178389077937243738333605400763367300431 :=
  MO239499.prime_of_curve_certificate_compact (q := 367953372025538660966706675533108487825434626329281330418022793856741806313625808078268493683929077069211142197048105417280896627866968181)
    (by decide +kernel) p367953372025538660966706675533108487825434626329281330418022793856741806313625808078268493683929077069211142197048105417280896627866968181 (by decide +kernel)
    0 1669066293706095608671423921937400038534255385458056758784997016847552927217982205242375292466552527969905889575062857603724533942825441139767024879673
    8328147642029408942751925779620034562131954882662953932085664825846132596270364508577116547403783068157393196151092057464811847474919879655393070504946 12698873282356373639410749728931708935416362291190739268561844864157750571662166145093517232831315429649521593558792599274832271823344477779426462435923
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p82160526311412932016081701939976871582676836825949139723032024543176060046245861232674791701942677222413523857062698989409090351767648516811764656198028995179 : Nat.Prime 82160526311412932016081701939976871582676836825949139723032024543176060046245861232674791701942677222413523857062698989409090351767648516811764656198028995179 :=
  MO239499.prime_of_curve_certificate_compact (q := 13000208753820714411338733164984167027985054416814646426655704199546239298551116253689697810995690958405495379692178389077937243738333605400763367300431)
    (by decide +kernel) p13000208753820714411338733164984167027985054416814646426655704199546239298551116253689697810995690958405495379692178389077937243738333605400763367300431 (by decide +kernel)
    0 30710863658165617116456468848831554987782066803396418639856920848359940427435446670184243677010255435617185592293617533054246420631028133666524369430074269198
    58627889358422518115368819965724588200583511127697796058840503662004607608191076099375083141540615870666484367084962360127402882990536727933870553285897376576 30445078182672554990438952745965744553972732279563716167430705171029807911646322117984679070671805941936242585005288620153626220723035259166936503256024383383
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2935527990460859584231756599802928540143346580259770102417428176743300328629148972181853138040420005651201344289897753133112789458389037826240329344153265762045068647694397051423370946594961570643147 : Nat.Prime 2935527990460859584231756599802928540143346580259770102417428176743300328629148972181853138040420005651201344289897753133112789458389037826240329344153265762045068647694397051423370946594961570643147 :=
  MO239499.prime_of_curve_certificate_compact (q := 82160526311412932016081701939976871582676836825949139723032024543176060046245861232674791701942677222413523857062698989409090351767648516811764656198028995179)
    (by decide +kernel) p82160526311412932016081701939976871582676836825949139723032024543176060046245861232674791701942677222413523857062698989409090351767648516811764656198028995179 (by decide +kernel)
    986156460032125731581299657665549762661609125619308064526497735682295768066318706453250840651315267745013859700256477237300787931216766209379625237801190545659289363304159781950936846205019864386453 1568767843732384631341225264489699132714434863374921335728675446370445639609725270443911877507465299776791402781978568713940755903269763737587122322657789393458243270890203896548257473412476039444167
    2608618863174574292348085275842413506359523628753389082124932617926736722563540795681007890301159630887702038283586478763205127637132311907888063118115778785525740470404227302724005081394984179176429 2398915872193806620080885120451074965817992455956563161357326235761668023832004016648586518914096781488795274594526590268325828849163036893991369164948626168362862263488623413199068707351413690580796
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p36316255215656479244099794502862867914519398054761389643710223786768623768753509573964525167177892906498732923086871527640708709127295013741950671162927743902643672562767743456789813684531632898362733665518865838153 : Nat.Prime 36316255215656479244099794502862867914519398054761389643710223786768623768753509573964525167177892906498732923086871527640708709127295013741950671162927743902643672562767743456789813684531632898362733665518865838153 :=
  MO239499.prime_of_curve_certificate_compact (q := 2935527990460859584231756599802928540143346580259770102417428176743300328629148972181853138040420005651201344289897753133112789458389037826240329344153265762045068647694397051423370946594961570643147)
    (by decide +kernel) p2935527990460859584231756599802928540143346580259770102417428176743300328629148972181853138040420005651201344289897753133112789458389037826240329344153265762045068647694397051423370946594961570643147 (by decide +kernel)
    8051339925797807543548372469493990891201416115622911703868365257902669987211750149624006898539650596785890125550937059959586480336734197990621954353874437240747736929097488005837972897987562296861998880543955897779 32488399593475495718769784163407956549045859828652552359300078015848788025891251471678138641065272578296685162778112004285583993196635996811279092928745674245484130009522508967425615374765101140759907344220098266083
    6543478976986036455342529521110689694476044919231937672337568473298555960278574468212383507559275562925628527645238503327607391612773610558629438773800170714036504625232188916044612606977460882290590793111032719856 9443943323365763577230175705340671735438234043307207556968649687977574797004051546274538579162164218778680815235813541614676634105386523842770683674169815302578492484880048785335650351247122687854704934262733613219
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111111 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111111 :=
  MO239499.prime_of_curve_certificate_compact (q := 36316255215656479244099794502862867914519398054761389643710223786768623768753509573964525167177892906498732923086871527640708709127295013741950671162927743902643672562767743456789813684531632898362733665518865838153)
    (by decide +kernel) p36316255215656479244099794502862867914519398054761389643710223786768623768753509573964525167177892906498732923086871527640708709127295013741950671162927743902643672562767743456789813684531632898362733665518865838153 (by decide +kernel)
    0 503300316055386854930315433274111219301589072571958535302188462602985137378517451189378459843805551748514151126920910676665188162379495483440659453135729141027827613154060379805971842328004237667454929595010901309168770800353
    331891796622282326923525549189289305419011694013932694352062031932736772845571844667877371049779509879330075978320632871941428423345075528007211456444479360726838679579774253420991123165343970070022025145171947914718570716196 409017432910541162242842289437405662420393192667073567962522353572875394779698363610146131721897680629512101874961914859171166121564826988519941552662932860684710375445487593320669108106609369471570357037847849079473916140303
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p31 : Nat.Prime 31 := A241100P.small_sound 31 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p181 : Nat.Prime 181 := A241100P.small_sound 181 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p331 : Nat.Prime 331 := A241100P.small_sound 331 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p883 : Nat.Prime 883 := A241100P.small_sound 883 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p108725746729 : Nat.Prime 108725746729 :=
  A241100B.certify 11 (A241100B.factor 3 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p883 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p267605649903768420696726000310280059986355280377 : Nat.Prime 267605649903768420696726000310280059986355280377 :=
  A241100B.certify 5 (A241100B.factor 3 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p31 (A241100B.factor 1 p181 (A241100B.factor 1 p331 (A241100B.factor 1 p108725746729 A241100B.noFactors)))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3312601133547748208697963483638056199548565354307974689279 : Nat.Prime 3312601133547748208697963483638056199548565354307974689279 :=
  MO239499.prime_of_curve_certificate_compact (q := 267605649903768420696726000310280059986355280377)
    (by decide +kernel) p267605649903768420696726000310280059986355280377 (by decide +kernel)
    0 2620323711430513263351236793978836351572790315498698539406
    557365012421116445079240438443842136027422220178444605368 1306211246123338485538413633913702008487840663151130181295
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1930980310804955973886030946748289546194267792819263868921044701594449814478885926466661331 : Nat.Prime 1930980310804955973886030946748289546194267792819263868921044701594449814478885926466661331 :=
  MO239499.prime_of_curve_certificate_compact (q := 3312601133547748208697963483638056199548565354307974689279)
    (by decide +kernel) p3312601133547748208697963483638056199548565354307974689279 (by decide +kernel)
    0 1518669448725657855403381689775420371806959704078816357988886440962611727728388873484597451
    1459606433541570694187409882946396504753267290939402044272972157696377715389867100068457298 932529314402940193625841498266689253559509261973795068540160430112779154851404074256848359
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p7162866090412826998224308662987250815362487852986245646915125880235766019838949583842362057961889216804227171803827374178242846058438976814459354522311 : Nat.Prime 7162866090412826998224308662987250815362487852986245646915125880235766019838949583842362057961889216804227171803827374178242846058438976814459354522311 :=
  MO239499.prime_of_curve_certificate_compact (q := 1930980310804955973886030946748289546194267792819263868921044701594449814478885926466661331)
    (by decide +kernel) p1930980310804955973886030946748289546194267792819263868921044701594449814478885926466661331 (by decide +kernel)
    0 321158149866542984875761871784274341204623216405232022411540525984392262493158281437564980734818200683155806059498408617197560672651960823232445355929
    3864993161910379423225321853817908314562689174720295765340821685297159392545772824796923221592440866036032535651703205581025990288155120963478983009482 4127343660408356347296004866749227941714392206880605262352309261738656781813495593496792304053434061596719142628722116216796667971872325308222659218485
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p27893169464241368139608478260074254252190629128623080021163230251133904386599240877347979606324161660106026172360131305285923365830559253023675703882715320030882260629456751215167368894244832657039 : Nat.Prime 27893169464241368139608478260074254252190629128623080021163230251133904386599240877347979606324161660106026172360131305285923365830559253023675703882715320030882260629456751215167368894244832657039 :=
  MO239499.prime_of_curve_certificate_compact (q := 7162866090412826998224308662987250815362487852986245646915125880235766019838949583842362057961889216804227171803827374178242846058438976814459354522311)
    (by decide +kernel) p7162866090412826998224308662987250815362487852986245646915125880235766019838949583842362057961889216804227171803827374178242846058438976814459354522311 (by decide +kernel)
    20922771965028387592209739026566328000468038262972865088530921345854524926928066436851789134776638445595256934607887548141895673020514260064178869885611216058612770238336687121607968578739145596087 20354574630884325351250654310674347527308063361485004926687554693817883704661168061648023005468800057913719487143891499310839971628418614228461445346920914138829534617557939607181256715174923299863
    14345445216610190675545578136254405817599766359954377850024669659066533862603958056013683016847833964174031467028490996203369057669468083779065689419117083286363773814665071078931681485804984332071 27787782368951242053626630700137546330720839294952266437435314021718455840415932041727212739926928447768556462626561114155882820666552727957527437659814967532736841435471620924684086861996464826235
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p14943318496934303590541172742945180866399412336264859910250388687376814798881890626240394816866266757113537257112048574372239177075527036185524798431211284504365094616236705661947469751169154655795736260300909319 : Nat.Prime 14943318496934303590541172742945180866399412336264859910250388687376814798881890626240394816866266757113537257112048574372239177075527036185524798431211284504365094616236705661947469751169154655795736260300909319 :=
  MO239499.prime_of_curve_certificate_compact (q := 27893169464241368139608478260074254252190629128623080021163230251133904386599240877347979606324161660106026172360131305285923365830559253023675703882715320030882260629456751215167368894244832657039)
    (by decide +kernel) p27893169464241368139608478260074254252190629128623080021163230251133904386599240877347979606324161660106026172360131305285923365830559253023675703882715320030882260629456751215167368894244832657039 (by decide +kernel)
    2594220486548243892696044015932608390335709934383496655267883256892828047014344427529744596955344090795496665506590234829760668741459069562360202258789933442280117236651278367303444983939924086024487820648311256 8061791676867222068651132793200729112568905979614999570530632457837273880214067145171579256401809547168548372174212795636351908494556494460526518840899819968969989734688411177451638739406126565833788880198944761
    11114993357601233380937799086793679049657359292112778455994199085412427065597586187566552436521113567960878345827746465362966675860992212842043280558285234254789788601171013930203173013372398834744029308537822443 3520750449029834964830459500997550561574788852721727070863540720783812729598748107311301746654209700907533799343227398246662862552633682456755312762461374652199952863004661165651078249762257034709145351210358798
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111114111111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111114111111111 :=
  MO239499.prime_of_curve_certificate_compact (q := 14943318496934303590541172742945180866399412336264859910250388687376814798881890626240394816866266757113537257112048574372239177075527036185524798431211284504365094616236705661947469751169154655795736260300909319)
    (by decide +kernel) p14943318496934303590541172742945180866399412336264859910250388687376814798881890626240394816866266757113537257112048574372239177075527036185524798431211284504365094616236705661947469751169154655795736260300909319 (by decide +kernel)
    10632498284299238034229702283945173142487020447310751733567673180578035801760344735749931909698514538417111458960448243817138108190573812613287624356614739318773143647738376982120573522251607799129471690137704411170493561546435 10936156218681486170399517953761490073727414259791579158739966418856988820246745296329421377079351912293340820040646374212713755144913929443546210074474901460983178335933997672090997120158769996608942173794223520598118111305133
    6467656656659257773066993466618168592228005381434192154042330044712905308696439404370410454630554270711005351263694860810795387771020582083362661189089076889010121601428765964518127145825073316929895286824315024794857574169589 10505673924728363600699301592483173696160512919799148050546763715178822907640586231570529721646509756544121804290915690616673828012309077864357549739826436419844159842455776099880320495995572124943859491761741485307940105712531
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p692611301 : Nat.Prime 692611301 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 2 p5 (A241100B.factor 1 p31 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p43 : Nat.Prime 43 := A241100P.small_sound 43 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p47 : Nat.Prime 47 := A241100P.small_sound 47 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p80963 : Nat.Prime 80963 := A241100P.small_sound 80963 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p16550276398289 : Nat.Prime 16550276398289 :=
  A241100B.certify 3 (A241100B.factor 4 p2 (A241100B.factor 1 p80963 A241100B.noFactors)) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p214428482618441886490544391677 : Nat.Prime 214428482618441886490544391677 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 1 p7 (A241100B.factor 1 p16550276398289 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p709843620003124784154525173118757447 : Nat.Prime 709843620003124784154525173118757447 :=
  A241100B.certify 3 (A241100B.factor 1 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p7 (A241100B.factor 1 p13 (A241100B.factor 1 p43 (A241100B.factor 1 p47 (A241100B.factor 1 p214428482618441886490544391677 A241100B.noFactors))))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2949874278941483284911659191146196937220651283 : Nat.Prime 2949874278941483284911659191146196937220651283 :=
  A241100B.certify 5 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p692611301 (A241100B.factor 1 p709843620003124784154525173118757447 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p17699245673648899709469955146877181623323907699 : Nat.Prime 17699245673648899709469955146877181623323907699 :=
  A241100B.certify 2 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p2949874278941483284911659191146196937220651283 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p317559191653791744612289441294713453715724638315564591951021 : Nat.Prime 317559191653791744612289441294713453715724638315564591951021 :=
  MO239499.prime_of_curve_certificate_compact (q := 17699245673648899709469955146877181623323907699)
    (by decide +kernel) p17699245673648899709469955146877181623323907699 (by decide +kernel)
    0 115111105363249189956875992513067352336337128733213759791790
    148205931797796908848525557178859794015429739181995554508892 177260092538206212824462701156526118296330226863240987592817
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p6648273852416996260134064626949334012239097047580459861116101349695254279263 : Nat.Prime 6648273852416996260134064626949334012239097047580459861116101349695254279263 :=
  MO239499.prime_of_curve_certificate_compact (q := 317559191653791744612289441294713453715724638315564591951021)
    (by decide +kernel) p317559191653791744612289441294713453715724638315564591951021 (by decide +kernel)
    0 2483480176149789213073702669438633879779900238432879194783757903463208984467
    6035227563054003067175119594437393266716111285365818290313959599552259701144 1404402774426154302378295065935249768667360587782392828578138559975953623711
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p111177165353147508841480610430090975961745088430120760264876925672247261745474179744236808799287572896015508269078468872150528279431949 : Nat.Prime 111177165353147508841480610430090975961745088430120760264876925672247261745474179744236808799287572896015508269078468872150528279431949 :=
  MO239499.prime_of_curve_certificate_compact (q := 6648273852416996260134064626949334012239097047580459861116101349695254279263)
    (by decide +kernel) p6648273852416996260134064626949334012239097047580459861116101349695254279263 (by decide +kernel)
    0 69494720508052289149974631764788954940937390068645945018919984083658264879831794192725310264670244474803717530677022762842349784007465
    68272229520257847848662249599711190185013600523079226260271384029521596643414967493267259958205118031131151654112805582507616620052070 48141071829738287760859088882238075350369458419527795033099709940128756008020724226832290127250714770286633368599145486872552180836952
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p244097026580079369692071900880773983910376740314343377373235301944364603654518133556627842332908296292496272330581010730415218256246854079313 : Nat.Prime 244097026580079369692071900880773983910376740314343377373235301944364603654518133556627842332908296292496272330581010730415218256246854079313 :=
  MO239499.prime_of_curve_certificate_compact (q := 111177165353147508841480610430090975961745088430120760264876925672247261745474179744236808799287572896015508269078468872150528279431949)
    (by decide +kernel) p111177165353147508841480610430090975961745088430120760264876925672247261745474179744236808799287572896015508269078468872150528279431949 (by decide +kernel)
    0 56965719702639460730598099983815317556965876386490086053536615807781362789737302910470944006824125298497789565964623233169082078441799584003
    9169767693661944850518038319899948253992308415102057402055664620141108220089526241951057429987887454429128241335789137574617681163210373097 177343567058466058076958323570108151475669570795780002192673484451251637343827764722079212166228684203739062705395729492275021937788629947612
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p173923075802159058408136083567397795962949435251716395853065126744603899092306615797803184665155029891178637823875694681943880138903278618646491047543 : Nat.Prime 173923075802159058408136083567397795962949435251716395853065126744603899092306615797803184665155029891178637823875694681943880138903278618646491047543 :=
  MO239499.prime_of_curve_certificate_compact (q := 244097026580079369692071900880773983910376740314343377373235301944364603654518133556627842332908296292496272330581010730415218256246854079313)
    (by decide +kernel) p244097026580079369692071900880773983910376740314343377373235301944364603654518133556627842332908296292496272330581010730415218256246854079313 (by decide +kernel)
    0 38073205677230236676964358085101743921794926612685996592047544977338426951447042183079087839033356570198421403647470260332482583543432085953051949331
    112900029470601605755057680306894338241834043127185744910667343895412075489607656353073864941671520109508345677569531251647904053180075295288241430022 84370795085149556498630455266900144538163021641968599768464917506215482343775229245466037531964183350284094268022245045766566024517129992457900878461
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p412210210547267041660056378179524876966919330239361064486818208396250711628066194340791055847119079806498555835153061664301819175685578731480357095552109693337 : Nat.Prime 412210210547267041660056378179524876966919330239361064486818208396250711628066194340791055847119079806498555835153061664301819175685578731480357095552109693337 :=
  MO239499.prime_of_curve_certificate_compact (q := 173923075802159058408136083567397795962949435251716395853065126744603899092306615797803184665155029891178637823875694681943880138903278618646491047543)
    (by decide +kernel) p173923075802159058408136083567397795962949435251716395853065126744603899092306615797803184665155029891178637823875694681943880138903278618646491047543 (by decide +kernel)
    0 385542628474133771184280600482453614724473505449212252755736024270666557577317429630177633517482750106873493980972645685095971809364538743997055826515034358566
    353939757906945683526785271930766592658301830779507141159968576119970619440979530721207503779782631843798819501668940454629988813584946163544056909894784924773 115290184922322529366496652510404911218809842092070195849437992534229445166851634244539358039710135893303763412580784507830207839532349178522015218597862430715
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p28993067809811792414003133378138737293609629923980945401186038693630133880186846843723654792981106105924439286198345506460784448295124954845192313878067355222776182796411255811253261309917807467059193 : Nat.Prime 28993067809811792414003133378138737293609629923980945401186038693630133880186846843723654792981106105924439286198345506460784448295124954845192313878067355222776182796411255811253261309917807467059193 :=
  MO239499.prime_of_curve_certificate_compact (q := 412210210547267041660056378179524876966919330239361064486818208396250711628066194340791055847119079806498555835153061664301819175685578731480357095552109693337)
    (by decide +kernel) p412210210547267041660056378179524876966919330239361064486818208396250711628066194340791055847119079806498555835153061664301819175685578731480357095552109693337 (by decide +kernel)
    1366926176077832593751604976407098486417353221582652714363128420386047225803099129159245866423618877619483814030858193699243314665188935761019392518746668128662881542990324824152909693563099782479470 0
    23853673481340490169594563557553021848837259288774344073961484880394508205272332688380466185106790155391862274639778400241277816861721525939894571766489915869874897542324344914370314172327192516434047 4610338200729298485627676478847411032956747491597788901255420161662156480340006415021165227123392584559831853079963302414918978658502816284765247721374753191748937712335203648191371585258957607214
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p62750389742670691727666320535516846095131096859242592755743605923536391084525025984936392439933444426623333757525601162390612439594930225827605789600107806960243038019689671193289270174672795721586606072525824886165340603 : Nat.Prime 62750389742670691727666320535516846095131096859242592755743605923536391084525025984936392439933444426623333757525601162390612439594930225827605789600107806960243038019689671193289270174672795721586606072525824886165340603 :=
  MO239499.prime_of_curve_certificate_compact (q := 28993067809811792414003133378138737293609629923980945401186038693630133880186846843723654792981106105924439286198345506460784448295124954845192313878067355222776182796411255811253261309917807467059193)
    (by decide +kernel) p28993067809811792414003133378138737293609629923980945401186038693630133880186846843723654792981106105924439286198345506460784448295124954845192313878067355222776182796411255811253261309917807467059193 (by decide +kernel)
    16922530087569584366188567176801383413208368641583250501676155425795503347608893023074433485405591931739484798225588575121800664726439486533303314723903618139325452030904000887745759556342788595580158815189352804683220795 27830139316422719476232612339213823029223119805454799239729495629856265510956862454846794531715191853557077892014064634545046098449621911500898023155189712394447602777020583765904891092198681176562956615713070304466372052
    731319446317709510998824309949757365774191553298482604930956995015832405033378969698934924018258922966171561028444093254192792856127847704337047098081535991195404108970402623571331010838783154264170745524601031637510825 14275486497300324097885179685732619742631796468400650347602985770725375925956478687918063650483065539994315307505055765024296387860195702618025902512130197493799024830412422385802612631741912424560556486093649690583400819
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111911111111111111111111111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111911111111111111111111111 :=
  MO239499.prime_of_curve_certificate_compact (q := 62750389742670691727666320535516846095131096859242592755743605923536391084525025984936392439933444426623333757525601162390612439594930225827605789600107806960243038019689671193289270174672795721586606072525824886165340603)
    (by decide +kernel) p62750389742670691727666320535516846095131096859242592755743605923536391084525025984936392439933444426623333757525601162390612439594930225827605789600107806960243038019689671193289270174672795721586606072525824886165340603 (by decide +kernel)
    50492015598874232290753716511503935535426038209477684124338579630772293248018627211005203490397881237279826738980741247898402987918769598624992127293415232734156331041993709319423255771432359804404760265304851555394449335050128 71989627022877668767671388136034238717131496512069216146650151170307929682452607503229095336884661209056776164142182082053779759127439855259947101649615994052570997611154255431299943638200576760587599872024759158107803297567322
    57633950815868291550157296605922128300441176339149205078718752405635017663136533968138325891453620236421967108450834266119461735398983155054708147922654797204034451023343296631443641039509410823630477849132271482962609358506682 96605452125728519378000262372786006373999905142616463307195734498691589414190438562799449107140886122868083543638890911901504200735087423080615512804359100294517693694189963495160163096312459225233502974884152314798268371883274
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p401 : Nat.Prime 401 := A241100P.small_sound 401 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p146609 : Nat.Prime 146609 := A241100P.small_sound 146609 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p289319 : Nat.Prime 289319 := A241100P.small_sound 289319 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3370243 : Nat.Prime 3370243 :=
  A241100B.certify 2 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p331 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p404429161 : Nat.Prime 404429161 :=
  A241100B.certify 7 (A241100B.factor 3 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p5 (A241100B.factor 1 p3370243 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1943351377445083070853037395177507038604503185983757 : Nat.Prime 1943351377445083070853037395177507038604503185983757 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p401 (A241100B.factor 1 p146609 (A241100B.factor 1 p289319 (A241100B.factor 1 p404429161 A241100B.noFactors)))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p348111312638316832506436509034926399441817746525332275722594425161185504321174038313793 : Nat.Prime 348111312638316832506436509034926399441817746525332275722594425161185504321174038313793 :=
  MO239499.prime_of_curve_certificate_compact (q := 1943351377445083070853037395177507038604503185983757)
    (by decide +kernel) p1943351377445083070853037395177507038604503185983757 (by decide +kernel)
    0 344127363443029371513013983910337110401496120871746012301250016657563935600295653688770
    105392088859365428799222696071974623250328551534883871205122666669527764139142861681413 31537379498174021974452173138899422491416745108366581481115553404463529029718592972758
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p310299178492546775585192369827323213744482144919539278879989850198102505506858337778051790678945228471 : Nat.Prime 310299178492546775585192369827323213744482144919539278879989850198102505506858337778051790678945228471 :=
  MO239499.prime_of_curve_certificate_compact (q := 348111312638316832506436509034926399441817746525332275722594425161185504321174038313793)
    (by decide +kernel) p348111312638316832506436509034926399441817746525332275722594425161185504321174038313793 (by decide +kernel)
    0 6111417864032454724023915773648113841475416435535842887986185286166173941893089323379699763884458763
    119156074761537406208690453473367015259003008987243628990974888415354099784522648407527711057145021687 39931289470532691316403240870107454428656064215193159195842938369180499987399327969268268957111581815
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p4436993508997824674758198245839687565386404007506633275671944529244843845580996141911556734058317295519967916583614718721 : Nat.Prime 4436993508997824674758198245839687565386404007506633275671944529244843845580996141911556734058317295519967916583614718721 :=
  MO239499.prime_of_curve_certificate_compact (q := 310299178492546775585192369827323213744482144919539278879989850198102505506858337778051790678945228471)
    (by decide +kernel) p310299178492546775585192369827323213744482144919539278879989850198102505506858337778051790678945228471 (by decide +kernel)
    0 3502152341078455654722993198808392179888449656155159016929423573789518482585465770664906359484823110027963510101533873798
    2252256475548103684714106153199412682715271649340863890306171347580338602751508989959648466531148042584609863168867297218 95074227603778535654511905297309320765290758999365535469348377375873860173761499918991540221489173486941069739221036964
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p222057274470832850872449571032679234829984109184906328372186270985748215391218997461355308504430272623193044867830745529936387292034890454424211 : Nat.Prime 222057274470832850872449571032679234829984109184906328372186270985748215391218997461355308504430272623193044867830745529936387292034890454424211 :=
  MO239499.prime_of_curve_certificate_compact (q := 4436993508997824674758198245839687565386404007506633275671944529244843845580996141911556734058317295519967916583614718721)
    (by decide +kernel) p4436993508997824674758198245839687565386404007506633275671944529244843845580996141911556734058317295519967916583614718721 (by decide +kernel)
    0 17938153495370771897941585432503187973679214063093830976033895596256987665347962459757029692815721111352524704245053893044081978754600557815516
    53762982731275489813712864079039485506667842146476006092177284038093860928359509155274689094225947389153717722944011261635971532662113632852019 79510788440408718419034155282369698720888044759602901758037696598657207631996052569545259542558501567733563275916246774413073032871757910513554
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p13437823706709459897223414631275612227155783466958301416983491073696404011197514566324296560370670379820660626255954407098219370408939949812273114992581571473869583286818607705864959574106829037626571773 : Nat.Prime 13437823706709459897223414631275612227155783466958301416983491073696404011197514566324296560370670379820660626255954407098219370408939949812273114992581571473869583286818607705864959574106829037626571773 :=
  MO239499.prime_of_curve_certificate_compact (q := 222057274470832850872449571032679234829984109184906328372186270985748215391218997461355308504430272623193044867830745529936387292034890454424211)
    (by decide +kernel) p222057274470832850872449571032679234829984109184906328372186270985748215391218997461355308504430272623193044867830745529936387292034890454424211 (by decide +kernel)
    0 3416448269119832806161329812146742035414595049207309504034618703950387528033316281162504251776042839335296248353049161172576704739780432762511098596414563204027191359251000941307869478526789947301950520
    11926544657893342643962697611175133061844297627486709183591347466622344079529296575444646378485004881707104476978496244255698053917937891392393727149137610196193690697581219634720847421775368376091044196 3602525825123757549990554843859778717767318720308614947465155006076834842394387018505360319763839978394203961465922517600767240706755581355279300012810067769079419096879426403246604720611071397485197654
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p228443003014060818252798048731685407861648318938291124088719348252838868190357747627513041526301396457891498202876953759953105687142165313106888360306845816235368705613685521272199701919742762026807001483 : Nat.Prime 228443003014060818252798048731685407861648318938291124088719348252838868190357747627513041526301396457891498202876953759953105687142165313106888360306845816235368705613685521272199701919742762026807001483 :=
  MO239499.prime_of_curve_certificate_compact (q := 13437823706709459897223414631275612227155783466958301416983491073696404011197514566324296560370670379820660626255954407098219370408939949812273114992581571473869583286818607705864959574106829037626571773)
    (by decide +kernel) p13437823706709459897223414631275612227155783466958301416983491073696404011197514566324296560370670379820660626255954407098219370408939949812273114992581571473869583286818607705864959574106829037626571773 (by decide +kernel)
    122310016147342235397050525527616096348901692447660163978067583005546585344749164456874615101858759563211422860896627909529320711380119153091703645727719841994157761759808641307720173992534616589024812800 135968819716718877250237191262403181375034108722407274022878630572397868677559041601293647686475629970795678047373808920269950297720251366272711622659200520106647101744224141078754457958005163336816847897
    92590026724136905695142377351524974501574236158373242527931234750744325297616274767046176413651653806136964428563390800055749689687702023690903168878546566823723933060603068086385929087915335189744467108 40121267596755376791496378190962686975317946223825557863601398055565414072599363824328139725800683537829618117223008401985411811460796367945428078917009306158692884386698559300584420280666943093661526568
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p913772012056243273011192194926741631446593275753164496354877393011355472761430990510052166105205585832324878433158707414286834110829990037321264447737190317243660365088195318634226429054150466176028027643 : Nat.Prime 913772012056243273011192194926741631446593275753164496354877393011355472761430990510052166105205585832324878433158707414286834110829990037321264447737190317243660365088195318634226429054150466176028027643 :=
  MO239499.prime_of_curve_certificate_compact (q := 228443003014060818252798048731685407861648318938291124088719348252838868190357747627513041526301396457891498202876953759953105687142165313106888360306845816235368705613685521272199701919742762026807001483)
    (by decide +kernel) p228443003014060818252798048731685407861648318938291124088719348252838868190357747627513041526301396457891498202876953759953105687142165313106888360306845816235368705613685521272199701919742762026807001483 (by decide +kernel)
    687423785771064100090535646412416959637860929573295711069725921389821754646861341368942457671905462032516416383020573436043221449437205418182247759666800440979106681142259298845507087786301191985379874310 703077509610042133425189485634127616298006790851781312554181908292946868047504167092605938606409241836331446370647013744335075104332594387457517801234376404103597140446632413377926310133873569027965598081
    143331387954024791721235245719883197930588822246724838095971627759629370019170513203513807747470479875490324697493580843013061476960538427094296924359748924956399688083454357357694692355352075139359128801 55479023263691153656239503149532256117168283591606288471641184708154785122221625865304998978263660226545871781241746156179899334266740683959124964902352466150644770771286202527833198188982903328751098417
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511 :=
  MO239499.prime_of_curve_certificate_compact (q := 913772012056243273011192194926741631446593275753164496354877393011355472761430990510052166105205585832324878433158707414286834110829990037321264447737190317243660365088195318634226429054150466176028027643)
    (by decide +kernel) p913772012056243273011192194926741631446593275753164496354877393011355472761430990510052166105205585832324878433158707414286834110829990037321264447737190317243660365088195318634226429054150466176028027643 (by decide +kernel)
    523236480037352194066912589986458150966820847114211548183070364345031928851805573486928966058414479200915319561719327224112017415866296095905224412980569580969058486512196471282934878447731842638151757357876961367533728932755994 715513092653837588220416300946918749582328049226400628336380179356073967125343371224113576919818792780869911416176924528054471109694104080371354712268476689930931744193773848498238688613904582957382854959772886474522288156522116
    806564103701004038992130591716439756729552015743638290177823497946743659641024989558977189244933198209074653439279142025512766528054068773447810286779824501384533572761555668964380705303682510793071434713834168054816808664513108 705866879614409552202529064721011208064442931920455376052954415112662155679990838184737149516064030701740797766791486315344402717051564771932045781507335824081997006422569661984894055265284444477399581340495247503609822146869781
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p19 : Nat.Prime 19 := A241100P.small_sound 19 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p73 : Nat.Prime 73 := A241100P.small_sound 73 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p22888226551 : Nat.Prime 22888226551 :=
  A241100B.certify 6 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 2 p5 (A241100B.factor 1 p7 (A241100B.factor 1 p73 A241100B.noFactors))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1467719241536200308682876659153883844194818223 : Nat.Prime 1467719241536200308682876659153883844194818223 :=
  A241100B.certify 3 (A241100B.factor 1 p2 (A241100B.factor 3 p3 (A241100B.factor 1 p7 (A241100B.factor 2 p19 (A241100B.factor 1 p22888226551 A241100B.noFactors))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p748658287908130322698350287575205231573699783881529495205333577 : Nat.Prime 748658287908130322698350287575205231573699783881529495205333577 :=
  MO239499.prime_of_curve_certificate_compact (q := 1467719241536200308682876659153883844194818223)
    (by decide +kernel) p1467719241536200308682876659153883844194818223 (by decide +kernel)
    0 138262269353857550231440159494167794871255258339216586751148033
    655954011293160739874682148471516814876590686434359096859018751 515815517009710981680250148874686760061008713443270029773299159
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p837798709527218170439115725984629066026328659987172865899823207345857118675503872391 : Nat.Prime 837798709527218170439115725984629066026328659987172865899823207345857118675503872391 :=
  MO239499.prime_of_curve_certificate_compact (q := 748658287908130322698350287575205231573699783881529495205333577)
    (by decide +kernel) p748658287908130322698350287575205231573699783881529495205333577 (by decide +kernel)
    0 747091283354788091328149687419528865925754779580082676297598731625544801896556903007
    232511769259314741400146599712157444045210134729719049432836663394145324677835725948 354450945077188559996190308365096855195229119633612269302461566005858350615297866615
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p37675252260007573112328283027742961286141578667509300565746962004186882769058780703386514904634080539588252780308738995992307 : Nat.Prime 37675252260007573112328283027742961286141578667509300565746962004186882769058780703386514904634080539588252780308738995992307 :=
  MO239499.prime_of_curve_certificate_compact (q := 837798709527218170439115725984629066026328659987172865899823207345857118675503872391)
    (by decide +kernel) p837798709527218170439115725984629066026328659987172865899823207345857118675503872391 (by decide +kernel)
    0 23540713648531864761763742100725613688362035804644967369461490992180841483600865493506010072143432275930671878722791098793358
    2221554094921097085468433405366633850641673847197671229033535735346448474870120329116743680596078569829124653320012370931161 24404610856855019623485174547602703191384791075045172351691022815960676904012885428035926264154968369027945338766290224965983
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p100518929338781565336323902936207219458032032981746844244233261518317023243665733245380253790341981695795874565037472854714172501439 : Nat.Prime 100518929338781565336323902936207219458032032981746844244233261518317023243665733245380253790341981695795874565037472854714172501439 :=
  MO239499.prime_of_curve_certificate_compact (q := 37675252260007573112328283027742961286141578667509300565746962004186882769058780703386514904634080539588252780308738995992307)
    (by decide +kernel) p37675252260007573112328283027742961286141578667509300565746962004186882769058780703386514904634080539588252780308738995992307 (by decide +kernel)
    0 46996238125632181430379763693231118691965972573722191185697714240657435996610960563261753660875957016586584323862813416093298441829
    34315916823491853564942077428035787439287971420151727816268783850610449616316207436797868335045215125454060480237860015607294245748 83297321945737856455702055530698754467512372323505695261059418475677473821018233411091785965368480704804787953502417216597075971266
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p798404354014711397153872332986211939632037576624414022961560366913726012611510951668109049287731446012448152217707818698130640978859851528255376433059181 : Nat.Prime 798404354014711397153872332986211939632037576624414022961560366913726012611510951668109049287731446012448152217707818698130640978859851528255376433059181 :=
  MO239499.prime_of_curve_certificate_compact (q := 100518929338781565336323902936207219458032032981746844244233261518317023243665733245380253790341981695795874565037472854714172501439)
    (by decide +kernel) p100518929338781565336323902936207219458032032981746844244233261518317023243665733245380253790341981695795874565037472854714172501439 (by decide +kernel)
    0 766638972119632996087344145817225542013397879241749102670132415232129437299715716844222411363336285861091395310389373724918838510218634437967583980500055
    8994005034821378326844066217061590447214151869276378303546635313485381931033289723600913881033047241299560554319414363852095881561472656754258782506980 197598240566709698024888887037874981932637419062285736424026320239691284057630133883376516020263115440337917222994590885995831526331942743063550232310151
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p10775738550819239113707622026456922511278693139336055401856879541343521840517787441358339750060876047576928256947016136062798503153134990801584447326745434902986280223943038103876115377745565605426349019338874402143 : Nat.Prime 10775738550819239113707622026456922511278693139336055401856879541343521840517787441358339750060876047576928256947016136062798503153134990801584447326745434902986280223943038103876115377745565605426349019338874402143 :=
  MO239499.prime_of_curve_certificate_compact (q := 798404354014711397153872332986211939632037576624414022961560366913726012611510951668109049287731446012448152217707818698130640978859851528255376433059181)
    (by decide +kernel) p798404354014711397153872332986211939632037576624414022961560366913726012611510951668109049287731446012448152217707818698130640978859851528255376433059181 (by decide +kernel)
    10427209755574061956907635418482133648072938592656571321260766408877580235949113649644365758627968325825154202848996170330938132232863055507817060084752501512131436429423008592566852897549008681085855721681166483184 7245997031202731193023898222056286896895851109824498813450513550759514988918713264615966953096816481474604578573120326795951848634733282473894310639626795932528339017532155491265243383396717199127557455303914833923
    1489510044640560335192786813421689117203362306676144279366632144454563713218178366635851477213537474200839303123609951236471713428548979727033758936366350111118014434615525592064104640888182963463724716654133575162 2954040155446632475570195720736801134211032839712440212916275937036948004935093166313388420435641492322111092895658294191703657252121630769403190209866789288114824490625272782917202411293359123157802927150480574123
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111 :=
  MO239499.prime_of_curve_certificate_compact (q := 10775738550819239113707622026456922511278693139336055401856879541343521840517787441358339750060876047576928256947016136062798503153134990801584447326745434902986280223943038103876115377745565605426349019338874402143)
    (by decide +kernel) p10775738550819239113707622026456922511278693139336055401856879541343521840517787441358339750060876047576928256947016136062798503153134990801584447326745434902986280223943038103876115377745565605426349019338874402143 (by decide +kernel)
    3200944397650071595449083572451069120447290544349213660163220383752564272483833335923530583851962579155590813767773408414335760940219760523590441038574922665004188092823087460869953442607136444631319718554946455882231314748751757 1642664593858371741229531515127951138194266858681624774750845104344530077386282645053131221032302975319454705962266864334781875335609346183468687642937848263041959860355078466034770501499912897072376246559128210682295498043393166
    9530295089190967772731766186625025978729334264747683963120826806282222982791899964375888216346709877020103204551892445014478347764614753680115757785170866220649284870846141720379306751989507798281916182109143292406479984658703122 1791790425461053893129272670148467521001035324519409466320877826333120292345406746721544892023428263219565607437812664863958793656701464731150028918572076228885486481116633158921744774152534686205832534717610537640720529529459761
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end A241100E

namespace A241100F

theorem c226 : ∃ q, OMA.S_oeis_a241100.IsCandidate 226 q ∧ q < 2 * 10 ^ (226 - 1) := by
  have hv : A241100P.qv 226 34 7 = 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 226 34 7 (by norm_num) (by norm_num) (hv ▸ A241100E.p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111171111111111111111111111111111111111), by rw [hv]; norm_num⟩

theorem c227 : ∃ q, OMA.S_oeis_a241100.IsCandidate 227 q ∧ q < 2 * 10 ^ (227 - 1) := by
  have hv : A241100P.qv 227 9 4 = 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111114111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 227 9 4 (by norm_num) (by norm_num) (hv ▸ A241100E.p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111114111111111), by rw [hv]; norm_num⟩

theorem c228 : ∃ q, OMA.S_oeis_a241100.IsCandidate 228 q ∧ q < 2 * 10 ^ (228 - 1) := by
  have hv : A241100P.qv 228 23 9 = 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111911111111111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 228 23 9 (by norm_num) (by norm_num) (hv ▸ A241100E.p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111911111111111111111111111), by rw [hv]; norm_num⟩

theorem c229 : ∃ q, OMA.S_oeis_a241100.IsCandidate 229 q ∧ q < 2 * 10 ^ (229 - 1) := by
  have hv : A241100P.qv 229 2 5 = 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 229 2 5 (by norm_num) (by norm_num) (hv ▸ A241100E.p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511), by rw [hv]; norm_num⟩

theorem c230 : ∃ q, OMA.S_oeis_a241100.IsCandidate 230 q ∧ q < 2 * 10 ^ (230 - 1) := by
  have hv : A241100P.qv 230 32 0 = 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 230 32 0 (by norm_num) (by norm_num) (hv ▸ A241100E.p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111011111111111111111111111111111111), by rw [hv]; norm_num⟩

theorem core (n : ℕ) (h1 : 225 < n) (h2 : n ≤ 230) :
    ∃ q, OMA.S_oeis_a241100.IsCandidate n q ∧ q < 2 * 10 ^ (n - 1) := by
  interval_cases n
  · exact c226
  · exact c227
  · exact c228
  · exact c229
  · exact c230

end A241100F

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro n h1 h2 hall
  exfalso
  obtain ⟨q, hq, hlt⟩ := A241100F.core n h1 h2
  exact absurd hlt (not_lt.mpr (hall q hq))
