import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1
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
-- For each n with 230 < n <= 245 an explicit n-digit prime q_n = 11...1e1...1 (all digits 1 except
-- digit e at place k, leading digit 1, so q_n < 2 * 10^(n-1)) is certified by an ECPP chain
-- (CM curves, point of prime order q > 2 sqrt N, scalar multiple checked in Jacobian coordinates
-- with gcd guards, refining the affine check) ending in BLS (F^3 > N) certificates; q_n is a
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
theorem p19 : Nat.Prime 19 := A241100P.small_sound 19 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p197 : Nat.Prime 197 := A241100P.small_sound 197 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p331 : Nat.Prime 331 := A241100P.small_sound 331 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p7 : Nat.Prime 7 := A241100P.small_sound 7 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1664803981 : Nat.Prime 1664803981 :=
  A241100B.certify 10 (A241100B.factor 2 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p5 (A241100B.factor 1 p7 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1307 : Nat.Prime 1307 := A241100P.small_sound 1307 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p37 : Nat.Prime 37 := A241100P.small_sound 37 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p61 : Nat.Prime 61 := A241100P.small_sound 61 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p23 : Nat.Prime 23 := A241100P.small_sound 23 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p132001 : Nat.Prime 132001 := A241100P.small_sound 132001 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11 : Nat.Prime 11 := A241100P.small_sound 11 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p151 : Nat.Prime 151 := A241100P.small_sound 151 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p4370708970891105151 : Nat.Prime 4370708970891105151 :=
  A241100B.certify 14 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 2 p5 (A241100B.factor 1 p7 (A241100B.factor 1 p11 (A241100B.factor 1 p151 A241100B.noFactors)))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p185774021467044160273962623 : Nat.Prime 185774021467044160273962623 :=
  A241100B.certify 5 (A241100B.factor 1 p2 (A241100B.factor 1 p7 (A241100B.factor 1 p23 (A241100B.factor 1 p132001 (A241100B.factor 1 p4370708970891105151 A241100B.noFactors))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3354335731608949357906669120889 : Nat.Prime 3354335731608949357906669120889 :=
  A241100B.certify 3 (A241100B.factor 3 p2 (A241100B.factor 1 p37 (A241100B.factor 1 p61 (A241100B.factor 1 p185774021467044160273962623 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1509451079224027211058001104400051 : Nat.Prime 1509451079224027211058001104400051 :=
  A241100B.certify 3 (A241100B.factor 1 p2 (A241100B.factor 2 p3 (A241100B.factor 2 p5 (A241100B.factor 1 p3354335731608949357906669120889 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11837115363274821389116844660705199943 : Nat.Prime 11837115363274821389116844660705199943 :=
  A241100B.certify 5 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p1307 (A241100B.factor 1 p1509451079224027211058001104400051 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p118238860682017103073994038391803666795044238499 : Nat.Prime 118238860682017103073994038391803666795044238499 :=
  A241100B.certify 3 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p1664803981 (A241100B.factor 1 p11837115363274821389116844660705199943 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p4394700791440604866883179679006174769401536306088447011 : Nat.Prime 4394700791440604866883179679006174769401536306088447011 :=
  A241100B.certify 11 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p5 (A241100B.factor 1 p19 (A241100B.factor 1 p197 (A241100B.factor 1 p331 (A241100B.factor 1 p118238860682017103073994038391803666795044238499 A241100B.noFactors))))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p827770842302566911698481329765118733562815797250734285132206496862086143389129 : Nat.Prime 827770842302566911698481329765118733562815797250734285132206496862086143389129 :=
  MO239499.prime_of_jacobian_certificate (q := 4394700791440604866883179679006174769401536306088447011)
    (by decide +kernel) p4394700791440604866883179679006174769401536306088447011 (by decide +kernel)
    0 668689774394775579271793049180404161458906545715344356441236794753462910885239
    421569651253030237649182052474095162080817850730896626678414309636686612310140 134681214371366367550167233546752371816772803210488335362374291873521377118955 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p61613185147319345311203897346601094111242686343308556445187379060898602246197232998396681 : Nat.Prime 61613185147319345311203897346601094111242686343308556445187379060898602246197232998396681 :=
  MO239499.prime_of_jacobian_certificate (q := 827770842302566911698481329765118733562815797250734285132206496862086143389129)
    (by decide +kernel) p827770842302566911698481329765118733562815797250734285132206496862086143389129 (by decide +kernel)
    0 38625543762245479277217872001767601536679242497607068019491876685043874176593078618811949
    23953779479787920524737647810938550791249919305670146093696029762469588508436604761936801 11510285879739366703075321399936223976590655818067683834060999330974862683298446856087481 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p12659786087090323589025400662553890448824534806269966015555974402138495242087690350447729371206380314829293863173478288618739402658633 : Nat.Prime 12659786087090323589025400662553890448824534806269966015555974402138495242087690350447729371206380314829293863173478288618739402658633 :=
  MO239499.prime_of_jacobian_certificate (q := 61613185147319345311203897346601094111242686343308556445187379060898602246197232998396681)
    (by decide +kernel) p61613185147319345311203897346601094111242686343308556445187379060898602246197232998396681 (by decide +kernel)
    0 4084150069402389012953844933693434817812865891826587043443595983097136676316091680240149777620869130926404644819115022586332649150471
    11210761697587903823842128138013187876320921647285281978321045055926353597615697443513185959079154745677313833767802316108435221133791 4559617375106345060958763220267684351715224466620143612559454036543355939744913313068663714576883424087632808142497267864131155864721 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p319974852449585683226620125144581765337131781872706068804039280957985150464255651610490844880303651581704949129885980589883948805069531102088426247428099816499 : Nat.Prime 319974852449585683226620125144581765337131781872706068804039280957985150464255651610490844880303651581704949129885980589883948805069531102088426247428099816499 :=
  MO239499.prime_of_jacobian_certificate (q := 12659786087090323589025400662553890448824534806269966015555974402138495242087690350447729371206380314829293863173478288618739402658633)
    (by decide +kernel) p12659786087090323589025400662553890448824534806269966015555974402138495242087690350447729371206380314829293863173478288618739402658633 (by decide +kernel)
    0 305071791397026336071510532029774904268494976121605263661963812543579211853115701174711449022248440417863883279012712687317004639661172137372255159752720234880
    249220559445988870102386113129896053160562579682193070902186265429973772125788654914150066161438235441390683369014197122732695994236822704729729273880805715902 287425270615469657922589698258940442867316764291603988896201573569545070790609296279755356560231361713440469980127899091312653496888730990772565798490733586912 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p27402676052009252741436194332877053673201899074676665227665105866418453410495069528962737863998460100768381758683152193041152964127815838678756754948144670607149365876937 : Nat.Prime 27402676052009252741436194332877053673201899074676665227665105866418453410495069528962737863998460100768381758683152193041152964127815838678756754948144670607149365876937 :=
  MO239499.prime_of_jacobian_certificate (q := 319974852449585683226620125144581765337131781872706068804039280957985150464255651610490844880303651581704949129885980589883948805069531102088426247428099816499)
    (by decide +kernel) p319974852449585683226620125144581765337131781872706068804039280957985150464255651610490844880303651581704949129885980589883948805069531102088426247428099816499 (by decide +kernel)
    0 7726246088047825642197867582719786320839475997193789202297449930739127519582477375689485005448446861769655254764712281810769960035084169983241685038898471207136531007668
    2901727471844002139578061622187427396175950861732610681721475055712747135197413045528106207123025559584710571297672182459150143686525472836949949118899732037613935046657 4460315595831760294850353880833576567005373992304429550931885379012360931723314345191555111435058037792570789712936783959505477208546949574491798749921947193777134579336 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p38535840971797446499312767897123565876693731592355611992815407377627085486345175182989494748052428738287667986944243979515458980556101043830786946860254362781942602520827184966908877771741 : Nat.Prime 38535840971797446499312767897123565876693731592355611992815407377627085486345175182989494748052428738287667986944243979515458980556101043830786946860254362781942602520827184966908877771741 :=
  MO239499.prime_of_jacobian_certificate (q := 27402676052009252741436194332877053673201899074676665227665105866418453410495069528962737863998460100768381758683152193041152964127815838678756754948144670607149365876937)
    (by decide +kernel) p27402676052009252741436194332877053673201899074676665227665105866418453410495069528962737863998460100768381758683152193041152964127815838678756754948144670607149365876937 (by decide +kernel)
    0 34909625041578817664946080654684968230320171936731972781007212634668614567979951648628574822868491595211383740410785422305326045189531654659897466786490138828474238226278392696344424586182
    4536568071553924329356411232981806359160619374116999706607003870114848035044955840010595340091438844129188358626244138143149035028516791448784007713309380406101165552590650576896510174983 11455892167713736964026088913769447736228595210420992619766819927977287315674224423575974574840002773529655359695279479476543212845692726941846478527681217747099148216809126243661198383595 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1077171664642833805969795182354811913001419551679345284287783511014033350336596019115993148281131522436192242570698128087256102386533189733747666128840577500379978080413593038564958206202150840784282616887 : Nat.Prime 1077171664642833805969795182354811913001419551679345284287783511014033350336596019115993148281131522436192242570698128087256102386533189733747666128840577500379978080413593038564958206202150840784282616887 :=
  MO239499.prime_of_jacobian_certificate (q := 38535840971797446499312767897123565876693731592355611992815407377627085486345175182989494748052428738287667986944243979515458980556101043830786946860254362781942602520827184966908877771741)
    (by decide +kernel) p38535840971797446499312767897123565876693731592355611992815407377627085486345175182989494748052428738287667986944243979515458980556101043830786946860254362781942602520827184966908877771741 (by decide +kernel)
    0 590393689220685429892021253286599562349234291371427062933107512038084039694050068465836371947010081392513794560816025787050811427962851020014470580373078929832652678060905959594099108249659589862099577176
    942302544604283817161744304651722776022051049013084629777259150855962030131500004816187380470515092264176893645132613736184128237206790824998074686619641794053050117641252875689759982527858724058357755190 723251361727429122375462810775901949554496540023715741746667739344614963587113199699492633820906412580462216212185746082239241011408833433000721562627858353162993853872401725828488777661744365133556404436 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p5252318120433402994421482493631986467716572772316382948509908169859223995141701277302098722833800893949975898325983659271904414752397260751976389036303188767321260680846013774010424192219162487450961903629354773 : Nat.Prime 5252318120433402994421482493631986467716572772316382948509908169859223995141701277302098722833800893949975898325983659271904414752397260751976389036303188767321260680846013774010424192219162487450961903629354773 :=
  MO239499.prime_of_jacobian_certificate (q := 1077171664642833805969795182354811913001419551679345284287783511014033350336596019115993148281131522436192242570698128087256102386533189733747666128840577500379978080413593038564958206202150840784282616887)
    (by decide +kernel) p1077171664642833805969795182354811913001419551679345284287783511014033350336596019115993148281131522436192242570698128087256102386533189733747666128840577500379978080413593038564958206202150840784282616887 (by decide +kernel)
    0 3381596094943271705435964230562051891033045929300141320713365207493544237144814523348645847624167939757478865400467245500999065299407640602858525194301119829450209598843443236218438778030959682739199859809679166
    1368420536458446707768663553115387284250533207185565019419770962322984007696968335237885058650255903156783064116480743924727465277983480635116917163777450642340238176126984257171311716484077366828087625405980307 2593438198116055111782260585702297281957719746863809405586356569426222369616911509996847206849409853807516958926964947730062350708604468289237632230512048647944789203238770833814656416385790537002727833655825021 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 5252318120433402994421482493631986467716572772316382948509908169859223995141701277302098722833800893949975898325983659271904414752397260751976389036303188767321260680846013774010424192219162487450961903629354773)
    (by decide +kernel) p5252318120433402994421482493631986467716572772316382948509908169859223995141701277302098722833800893949975898325983659271904414752397260751976389036303188767321260680846013774010424192219162487450961903629354773 (by decide +kernel)
    0 52236486813300119517477741687133950248038569266941948557188123250261212435428844712631046672711931678456274605765791720129697044735097656396061203880501708170127201809558687157281012810791084498974077841233200690417153071975656021
    39289455145777020375214461189387048172935824217753024579334578488681283681835558456626588362708432951036721465711123628787639591463145859185718511135099881143687822891838238557687828584138948730783429489218769267668159646783825491 13236268850778575658929355012146504450887168821970950529297467450132254354687429998299878464105332015265396922984358684311853122482757732939201712580971553936777330554085301434265606075726435541238346940929794754344651543724864935 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p99971 : Nat.Prime 99971 := A241100P.small_sound 99971 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p4798609 : Nat.Prime 4798609 :=
  A241100B.certify 11 (A241100B.factor 4 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p99971 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3517 : Nat.Prime 3517 := A241100P.small_sound 3517 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p173684632339 : Nat.Prime 173684632339 :=
  A241100B.certify 2 (A241100B.factor 1 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p7 (A241100B.factor 1 p3517 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1095744293275880053175730643369541560715887 : Nat.Prime 1095744293275880053175730643369541560715887 :=
  A241100B.certify 3 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p4798609 (A241100B.factor 1 p173684632339 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p43226781425054646637551089112903092600444601977744417437955226598729 : Nat.Prime 43226781425054646637551089112903092600444601977744417437955226598729 :=
  MO239499.prime_of_jacobian_certificate (q := 1095744293275880053175730643369541560715887)
    (by decide +kernel) p1095744293275880053175730643369541560715887 (by decide +kernel)
    0 445729844621900258880442944310616118179240402054041334282215713135
    20961243136886029773820835931982279451440205269782192283287158603016 1580052170892826938264785095451451589137436534588955627855817573276 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p746945121397859610443442575369880232825185180209305020664150390540825942816381356286981 : Nat.Prime 746945121397859610443442575369880232825185180209305020664150390540825942816381356286981 :=
  MO239499.prime_of_jacobian_certificate (q := 43226781425054646637551089112903092600444601977744417437955226598729)
    (by decide +kernel) p43226781425054646637551089112903092600444601977744417437955226598729 (by decide +kernel)
    0 496575360477205717042930775486037238472099121079202859893325351701513885414114223870226
    207720520900691445525962299685318246736947358599228662495089315108847517847247746205133 696704650807634180482118641072966347408868916715283316960110365319848612155487872734295 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p9710286578172174935764753479808443026727407214202031117562809601763337725273826799960121 : Nat.Prime 9710286578172174935764753479808443026727407214202031117562809601763337725273826799960121 :=
  MO239499.prime_of_jacobian_certificate (q := 746945121397859610443442575369880232825185180209305020664150390540825942816381356286981)
    (by decide +kernel) p746945121397859610443442575369880232825185180209305020664150390540825942816381356286981 (by decide +kernel)
    0 1835303388335433280022003357576036506405752112266480137193486214432604758429638505124433
    5277261038164642571435455272157074422845995443833657592527886157963255223750388429146562 3015688666630332904121015516151412020087586500899944366920445453249211435302410767011362 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p14914014137794037183383976893104659312320411327418186651827730075212751741955878693881984692550478286051610962067 : Nat.Prime 14914014137794037183383976893104659312320411327418186651827730075212751741955878693881984692550478286051610962067 :=
  MO239499.prime_of_jacobian_certificate (q := 9710286578172174935764753479808443026727407214202031117562809601763337725273826799960121)
    (by decide +kernel) p9710286578172174935764753479808443026727407214202031117562809601763337725273826799960121 (by decide +kernel)
    0 3532778405079777559997674856991165908994671296266965379132939491615908087162643174096284095189457065663025072821
    11584153249310838186492156829914395751460997464770025922033300889171938829502079652510474650246202855385061512443 3953581263131053053742752591142505895266917273628357359085481672479567107732404084921667202200432693589522616640 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3483545256479737332723738833468042889784501229562716327976526128427459025696963095527536793745346634771108738189636538901049157 : Nat.Prime 3483545256479737332723738833468042889784501229562716327976526128427459025696963095527536793745346634771108738189636538901049157 :=
  MO239499.prime_of_jacobian_certificate (q := 14914014137794037183383976893104659312320411327418186651827730075212751741955878693881984692550478286051610962067)
    (by decide +kernel) p14914014137794037183383976893104659312320411327418186651827730075212751741955878693881984692550478286051610962067 (by decide +kernel)
    0 3405251016297675409012961646974242528474387333791896877656968293131677362876556498931693023436628277914363388760783534951962915
    2143152373480828041070689851785966933108432831806781628629836659360530360294495741623262626874903883586476355629683380574861675 2158577547332086767602774375369686994568097962536429068144729772006951313211227970174880444510327083287494190683323838062591129 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p12287571193770088089520703802566802249768352240942956749584954922944009730706873930146368031744013300277563496084290997250156430529604443 : Nat.Prime 12287571193770088089520703802566802249768352240942956749584954922944009730706873930146368031744013300277563496084290997250156430529604443 :=
  MO239499.prime_of_jacobian_certificate (q := 3483545256479737332723738833468042889784501229562716327976526128427459025696963095527536793745346634771108738189636538901049157)
    (by decide +kernel) p3483545256479737332723738833468042889784501229562716327976526128427459025696963095527536793745346634771108738189636538901049157 (by decide +kernel)
    0 7193181793904466915570048249114406058847276101196001004408814899238041838474984579294072820659139098906234304053188510456076118162103782
    6292340277410508180702657662678381470517855681297834647570065061007946380109208023561130744692505370878444458459093398733051003255017079 5943552289412915026025921251512715340369087958604422567294575194554809171705406943661976019272176210497013295241555807056162660497919444 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p143755690696130983902648168386184299307405545981189914846997620065976131698646628450046616426570200464800610804222044163817468757378594831206686202576616188305214539 : Nat.Prime 143755690696130983902648168386184299307405545981189914846997620065976131698646628450046616426570200464800610804222044163817468757378594831206686202576616188305214539 :=
  MO239499.prime_of_jacobian_certificate (q := 12287571193770088089520703802566802249768352240942956749584954922944009730706873930146368031744013300277563496084290997250156430529604443)
    (by decide +kernel) p12287571193770088089520703802566802249768352240942956749584954922944009730706873930146368031744013300277563496084290997250156430529604443 (by decide +kernel)
    0 74345344965562065304187144879405006697047674451987158822824712129686021544957989631318118032542884795577280311444793863432600437277592742381262790695683010368830046
    52599545375399398173024446670403774620901524129505071226573500533847619006716205150843753652127785116331384619100771730954331730134988682925929695026934273890290362 64271255196679638161688709354575641233630829098378378274327080903718828888588525605229860777485970138288285506236530696093314737538226657865133983541663491607110912 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p7605663980122955065831438217357257473209439940703810032221633178626867806920704118989318182877634213304487569337821795156745414839617413067735368395834247031167866645902297282996091311471943411677081 : Nat.Prime 7605663980122955065831438217357257473209439940703810032221633178626867806920704118989318182877634213304487569337821795156745414839617413067735368395834247031167866645902297282996091311471943411677081 :=
  MO239499.prime_of_jacobian_certificate (q := 143755690696130983902648168386184299307405545981189914846997620065976131698646628450046616426570200464800610804222044163817468757378594831206686202576616188305214539)
    (by decide +kernel) p143755690696130983902648168386184299307405545981189914846997620065976131698646628450046616426570200464800610804222044163817468757378594831206686202576616188305214539 (by decide +kernel)
    0 6024593063746022265578899377506453507440644569459679714222508908524358118488273307867069281435337461090422904679335235343121990023207640236395916979939794372222625345965876117946221975620349498448599
    7286308340351245551438816578875937462544708391767365663652337814544742653478301821674682304096192497563557606951130681263614048373795451113508092885180088866539814838102995876736241524086369318455753 4438002969005638452002649436902905786992039157088388866023262131394972924268517454824547521526975516587245754352686715529320397596739460617246894184532427026679921369154656563855377290911327817026024 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2121980250454304463366971262642674835025433743456362998989835656836896118130876449198019773022859945603438577604067864439046945147436674642367473561965990062918279771107487018355397970146375815486078289 : Nat.Prime 2121980250454304463366971262642674835025433743456362998989835656836896118130876449198019773022859945603438577604067864439046945147436674642367473561965990062918279771107487018355397970146375815486078289 :=
  MO239499.prime_of_jacobian_certificate (q := 7605663980122955065831438217357257473209439940703810032221633178626867806920704118989318182877634213304487569337821795156745414839617413067735368395834247031167866645902297282996091311471943411677081)
    (by decide +kernel) p7605663980122955065831438217357257473209439940703810032221633178626867806920704118989318182877634213304487569337821795156745414839617413067735368395834247031167866645902297282996091311471943411677081 (by decide +kernel)
    0 991980397892542979146630102110660430412930703648277743976752247483367430709299522513257278219733300398548224768083824716066606070281677550135761086611494534587328688350283449677219499389546011596822825
    1820516050050708255719542665966516128914363113603233680337621528580339442775391052824041286224426670774435554726053175634799446848946761124620473410286517920887657531320807505869507722866395830767117343 1959069148528038298388327206913035422447878769093999905753031190878759432851620329806186201004587023267577735643574766513272157351841238778759201418909420555853097130229183464517405549337683955289360578 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p38960497932228726941622097774648282869961068885699790883762956892298487942597738657365485431560497485597267768567291953507200241895077109162650504758290046994413373067466380720604557928884065090600835425516541840487 : Nat.Prime 38960497932228726941622097774648282869961068885699790883762956892298487942597738657365485431560497485597267768567291953507200241895077109162650504758290046994413373067466380720604557928884065090600835425516541840487 :=
  MO239499.prime_of_jacobian_certificate (q := 2121980250454304463366971262642674835025433743456362998989835656836896118130876449198019773022859945603438577604067864439046945147436674642367473561965990062918279771107487018355397970146375815486078289)
    (by decide +kernel) p2121980250454304463366971262642674835025433743456362998989835656836896118130876449198019773022859945603438577604067864439046945147436674642367473561965990062918279771107487018355397970146375815486078289 (by decide +kernel)
    27965908971826439766768548337541272215939089672493538363851353640393750366892132994521859112317383874638014619277546953042012895950995506055649808476379204649641400548005899099079795546128003248729618694285482830588 1798234172232937790064008959405047811250259410155346801845113950231262240965168420370059997189925898183746376301094835504151194138402982675556436401671195493588472430360936459341562858242550250264625305079133571734
    8645400724958841651270778837381007213572539614690232492175767917556088789491901065206090699412880868248479794653153526663229630037148909531402011004791009603211612051026604291740326799451390870500904339841488395977 34024592185335148273658678510416014594294256445672596120402130437492667681242176694112103576100910880064450955190883949225568038988606324094419216287231985962931034900151950840413822334346121468299867249412227618797 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p58012181421088574416075303586451293193372031570806988625923042812632448546528032860817207807593580756054331712927475991757610901258827091178335160232750934990908041708396444876239407357487354038074379091478798171490471 : Nat.Prime 58012181421088574416075303586451293193372031570806988625923042812632448546528032860817207807593580756054331712927475991757610901258827091178335160232750934990908041708396444876239407357487354038074379091478798171490471 :=
  MO239499.prime_of_jacobian_certificate (q := 38960497932228726941622097774648282869961068885699790883762956892298487942597738657365485431560497485597267768567291953507200241895077109162650504758290046994413373067466380720604557928884065090600835425516541840487)
    (by decide +kernel) p38960497932228726941622097774648282869961068885699790883762956892298487942597738657365485431560497485597267768567291953507200241895077109162650504758290046994413373067466380720604557928884065090600835425516541840487 (by decide +kernel)
    2646976369463299019583076915994940097074440979963752406808276793383855138647558408568100490483341412641778602494438140774613929352477220665118924701964598510530480201572260737728995340188969160823790680919603461872793 26194066888630781082759604379309757413033797022546618627843994519457721199472203973757664985446482927736655629395385466736876837178286322232018676296617885483046890897768948186819601852025781351888379021272563578449673
    46239965228507584427920387038376513177902073958043233648159807344349917660793202610721104109976508413259337569155547750284217879095047666376295172876525067576709354885872917853184011014227248650395897712747879588324914 25170948650364259048523658332761709216542868782386815560576154717540924408264493838280947730884049626462550751561150015476644693644348190679383200704887893719677223106942553034268183174091387851816229905487838053382634 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111112111111111111 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111112111111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 58012181421088574416075303586451293193372031570806988625923042812632448546528032860817207807593580756054331712927475991757610901258827091178335160232750934990908041708396444876239407357487354038074379091478798171490471)
    (by decide +kernel) p58012181421088574416075303586451293193372031570806988625923042812632448546528032860817207807593580756054331712927475991757610901258827091178335160232750934990908041708396444876239407357487354038074379091478798171490471 (by decide +kernel)
    601192555484287841661091700157874936499488905931455470017064944933424151737678219160095689272164046380249897071499610705094528044504336913437522185243844034825308304094929618490787165221223539653971353477178795232426139038773551388 446678840107962930645548703948643377508491676063859899291655859139114608202557309508609999989457406521611188384896643722653861826062961058380093257195034198244990295261601996315842822022387292651334702705388016452785608191672930751
    820836872405248034985118807954712913624166794086169840061498456104979846823103784963088585104120824127894444185981190641834511497338213742283253936435914297639771896776329591247513436249158160922241987533919170842608264617097663747 931854963605069009220664516092634510945714908109515467986159895049655544707649068290654177542767004091905297553005341560667867522873381470848258391004098240288244733595824049202524959063810612696023653014583630378345792626317516437 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1279 : Nat.Prime 1279 := A241100P.small_sound 1279 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p91493 : Nat.Prime 91493 := A241100P.small_sound 91493 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p99826209698875463 : Nat.Prime 99826209698875463 :=
  A241100B.certify 5 (A241100B.factor 1 p2 (A241100B.factor 1 p11 (A241100B.factor 1 p1279 (A241100B.factor 1 p91493 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p104244479783473741494604387104034393636573 : Nat.Prime 104244479783473741494604387104034393636573 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 5 p3 (A241100B.factor 1 p99826209698875463 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p279558319131886022612097977976853669471758992914370632627072134181 : Nat.Prime 279558319131886022612097977976853669471758992914370632627072134181 :=
  MO239499.prime_of_jacobian_certificate (q := 104244479783473741494604387104034393636573)
    (by decide +kernel) p104244479783473741494604387104034393636573 (by decide +kernel)
    0 174821964932338632172362041772487201858559208526235841692747942128
    140371475631101656263793274062954780412081336062156444978605298784 98296063678080353577878470077837399055101078774685682146501004167 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p203937682959075830562233250358007366195186539278579917551938988254115254974717732917 : Nat.Prime 203937682959075830562233250358007366195186539278579917551938988254115254974717732917 :=
  MO239499.prime_of_jacobian_certificate (q := 279558319131886022612097977976853669471758992914370632627072134181)
    (by decide +kernel) p279558319131886022612097977976853669471758992914370632627072134181 (by decide +kernel)
    0 91462792025927666244645141129200432720795820460729101682587411491399886838784803022
    38345608780748602062801595895929749617802092345532443318426191617959524264938855915 82809978528679918113229569604448245214364648367439642364603381493803304370200315230 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p447847151778130523914664217786184176164629598587354812802488029676277290580822607362033 : Nat.Prime 447847151778130523914664217786184176164629598587354812802488029676277290580822607362033 :=
  MO239499.prime_of_jacobian_certificate (q := 203937682959075830562233250358007366195186539278579917551938988254115254974717732917)
    (by decide +kernel) p203937682959075830562233250358007366195186539278579917551938988254115254974717732917 (by decide +kernel)
    0 35597458388175446847480470005602725506610404945671201225808666889699252839253297577289
    431431990739079259950497031547384978465688159922436564804261430802840388433081871949452 415443841359227111155679626951206468389414956465929192362006223379810742282067432325778 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p104270013112743239230431696506068330815529886297878412358455962243930020256785403744757364541 : Nat.Prime 104270013112743239230431696506068330815529886297878412358455962243930020256785403744757364541 :=
  MO239499.prime_of_jacobian_certificate (q := 447847151778130523914664217786184176164629598587354812802488029676277290580822607362033)
    (by decide +kernel) p447847151778130523914664217786184176164629598587354812802488029676277290580822607362033 (by decide +kernel)
    0 56415136514921292649416946923347340977203358434443817753828473217712546814925931599863629819
    40997246588235217716230394290544582980144246017818278619057852063857928544386077971901227654 101952104648476409666145974841972672267775452078405168278002329492893638328506190003891698952 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p22424001705707598407606468015918322447652641359309915858674673770448403653636193394715274670032878789706097 : Nat.Prime 22424001705707598407606468015918322447652641359309915858674673770448403653636193394715274670032878789706097 :=
  MO239499.prime_of_jacobian_certificate (q := 104270013112743239230431696506068330815529886297878412358455962243930020256785403744757364541)
    (by decide +kernel) p104270013112743239230431696506068330815529886297878412358455962243930020256785403744757364541 (by decide +kernel)
    0 9962130742573796626851151241252361040175429943847772276576987383120974304881853126115043293619362204352633
    6819498503473700281815917342226366233037727689598349224148991791073215813404945261625669050781527366546718 7496964152461553368250925701247051735491106262070892325142346982051359267067929680691985243040722042580450 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p10918537942531203863442888161034838137953890562185669060288230698048224914345583421792067954856296846805883719501 : Nat.Prime 10918537942531203863442888161034838137953890562185669060288230698048224914345583421792067954856296846805883719501 :=
  MO239499.prime_of_jacobian_certificate (q := 22424001705707598407606468015918322447652641359309915858674673770448403653636193394715274670032878789706097)
    (by decide +kernel) p22424001705707598407606468015918322447652641359309915858674673770448403653636193394715274670032878789706097 (by decide +kernel)
    0 1164939091339556914223102490484561056458836639137129128932856903800617804368466607340150825239481201778074080400
    3894549204661296694884594902332430228000836567946987763608351698618424982562084627801997740448475730299658312096 3861446126547871482134175779960925503646131527360996385703724578938705019776716869260492029289486150972008824027 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1135527946023245201798060368747623166347204618467309582271961524607452698692097884988823136867079409326531278362101 : Nat.Prime 1135527946023245201798060368747623166347204618467309582271961524607452698692097884988823136867079409326531278362101 :=
  MO239499.prime_of_jacobian_certificate (q := 10918537942531203863442888161034838137953890562185669060288230698048224914345583421792067954856296846805883719501)
    (by decide +kernel) p10918537942531203863442888161034838137953890562185669060288230698048224914345583421792067954856296846805883719501 (by decide +kernel)
    688581916252477980392327354396384491473397076344426905655694415325152067407886176713274230084975532724527270507230 0
    298011734432982414453775072686535174866825755743571511167705772450940009218899050352922393650208238068522900761171 83246054854464238789835022390186959193665449106181595074494200943966255299660974092114170308780937878799273143160 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p362323115811511325628297295409321008556783870719907581865207330039582338745587334100638655879921675858974408757465924738893 : Nat.Prime 362323115811511325628297295409321008556783870719907581865207330039582338745587334100638655879921675858974408757465924738893 :=
  MO239499.prime_of_jacobian_certificate (q := 1135527946023245201798060368747623166347204618467309582271961524607452698692097884988823136867079409326531278362101)
    (by decide +kernel) p1135527946023245201798060368747623166347204618467309582271961524607452698692097884988823136867079409326531278362101 (by decide +kernel)
    63170342791905362276626243117529122665130970031336287336115790993490326701759974661712699175955500523316584849302229331150 299579149914178333585288910900967730759806479561483514075181605117356207734259350761433275722519290017308103700790885750641
    17550927077728788528273372022116019096863232458789936288958312389124820091072726463945110258109266113511210363858524829082 91633462524236132277364471464652756055553360304019344734752810805742163295854662793403844664053482390500641566150599470436 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1272456119745862506151311102627589642605604315606832696076269225058518940195625715588076795015845931532494831065380539492270020217446176651357967454695861 : Nat.Prime 1272456119745862506151311102627589642605604315606832696076269225058518940195625715588076795015845931532494831065380539492270020217446176651357967454695861 :=
  MO239499.prime_of_jacobian_certificate (q := 362323115811511325628297295409321008556783870719907581865207330039582338745587334100638655879921675858974408757465924738893)
    (by decide +kernel) p362323115811511325628297295409321008556783870719907581865207330039582338745587334100638655879921675858974408757465924738893 (by decide +kernel)
    128194689915334579624478986438418913361392911453227914096707478795866070813517565634164760291355886494766432570158577404505147878874246335868613031140853 0
    167040588136192614200593144307839973411468004975331261896923265288641329869753864584761839361428693200092552644556152775377705197980714807791962556893909 965517774122559699251446298130141688318526669506819494755193948849972748719055706814597824869385921557254619111448378215107562392195834755023350541607911 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p102380513339354602811102836671988915275054988203289447419828518033055928516741614943186382301672835369179016271436914085637040345925445155230906624280531319389959874469988989 : Nat.Prime 102380513339354602811102836671988915275054988203289447419828518033055928516741614943186382301672835369179016271436914085637040345925445155230906624280531319389959874469988989 :=
  MO239499.prime_of_jacobian_certificate (q := 1272456119745862506151311102627589642605604315606832696076269225058518940195625715588076795015845931532494831065380539492270020217446176651357967454695861)
    (by decide +kernel) p1272456119745862506151311102627589642605604315606832696076269225058518940195625715588076795015845931532494831065380539492270020217446176651357967454695861 (by decide +kernel)
    2241060242536483672699337266968787344988206407651822537441164482754861750766349111413679229943242431118875723802463721757369760193381094470090919744390614953233159007969493 0
    7362991751783872675503440498651729778239781857221959971063864264327978020830254235460465344011848701381091990858950580359547767120263294518157535973748742789334180373578364 5690505296330632452278868872494487034883692006894550541165854123374404630137621964544052559891901264590997256964081306896603718689180950970512829363900393039945446708754442 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p4771455620484970512763387419560027441494545378173082082522133868978003134531801464313107581860988254778944044890246764575349341822994161645728801204403326750944277317044730273587089730387 : Nat.Prime 4771455620484970512763387419560027441494545378173082082522133868978003134531801464313107581860988254778944044890246764575349341822994161645728801204403326750944277317044730273587089730387 :=
  MO239499.prime_of_jacobian_certificate (q := 102380513339354602811102836671988915275054988203289447419828518033055928516741614943186382301672835369179016271436914085637040345925445155230906624280531319389959874469988989)
    (by decide +kernel) p102380513339354602811102836671988915275054988203289447419828518033055928516741614943186382301672835369179016271436914085637040345925445155230906624280531319389959874469988989 (by decide +kernel)
    0 3925123346707470328153078892665688395472876722196261381309048417768019409516949414782407665531347288855854236480742855426310323741590402151049494715980617507489371117843167598864067715037
    1632829766476027524326084718009188121365437386470361921864758596056099435936912568299135168284954067411717828246975691641641099622795755445675398535951821175451895832158232341226287896744 1896123920159283143292950790614248554482253250824688429230285936652349373624792760890276892013205210021286712108705002568647886602509993739043442002434310333196373530608586071594624816578 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p209860494341968390242940046783537291785231985655498422790626845148852464106510478054335146775017493624942921163660525837190639876918454654224819068929645269588283575820091103489858900849191754157 : Nat.Prime 209860494341968390242940046783537291785231985655498422790626845148852464106510478054335146775017493624942921163660525837190639876918454654224819068929645269588283575820091103489858900849191754157 :=
  MO239499.prime_of_jacobian_certificate (q := 4771455620484970512763387419560027441494545378173082082522133868978003134531801464313107581860988254778944044890246764575349341822994161645728801204403326750944277317044730273587089730387)
    (by decide +kernel) p4771455620484970512763387419560027441494545378173082082522133868978003134531801464313107581860988254778944044890246764575349341822994161645728801204403326750944277317044730273587089730387 (by decide +kernel)
    62668531534326513061595682876873342151311236610451272163052136616162552921260895454191347572173641418342034339554431043418533073226876554281290310880309270914886868093914639996629837181607346910 2310140511677861337227496085595322429187575506569719761975163249874221818912562912718480704695245776744421792773356548405602782126147855312396037375128126941136508466885463169218187810022467215
    30216276557128830016102299830451008513788371016983250511085597515392107747015960076335440833276604720749864958359973368282763416182280686078751534130318964980392851277780977961323661289963424646 66051206645218293031321451706285264873617998559378519409287918581885062892345275240706697630086289751096418662138915780224733660986938908946802868352167395629091306765091121464684292706443710978 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p7585562475290439586295966165289662326787551904816729157585123417396083179668093879314150579658716710244509281346529948048932175764007699753275488821113303208903964815296237715995182457453477514680779618820237 : Nat.Prime 7585562475290439586295966165289662326787551904816729157585123417396083179668093879314150579658716710244509281346529948048932175764007699753275488821113303208903964815296237715995182457453477514680779618820237 :=
  MO239499.prime_of_jacobian_certificate (q := 209860494341968390242940046783537291785231985655498422790626845148852464106510478054335146775017493624942921163660525837190639876918454654224819068929645269588283575820091103489858900849191754157)
    (by decide +kernel) p209860494341968390242940046783537291785231985655498422790626845148852464106510478054335146775017493624942921163660525837190639876918454654224819068929645269588283575820091103489858900849191754157 (by decide +kernel)
    2553969473949910065173943452772560519692798770268556175201538184837221399147492613834982357735383364799514566072315907024180531947881036767776725387283364163145045911121117950408116226816008787837783559084977 0
    5851357947929155614176539151398708744383315821589741752941856827204495031486421364079827719471052518150987404261415514118910236258336586768825450088137580512748573041156994666850769917149977909376998511666037 5008820894472812531276070505644462752019919365963299935479225683679847187485393650127970394727159891088388796792161552064841214692827721975298315839482780592769942078959125775268407792783845003620010801217078 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p9077559172992840858084933454374320720181068701423226798861383757240301384193831596342571543021210041265791520151926782848899088737448070455855321606538567985485353719407761002380100387827992499836564551047232453759 : Nat.Prime 9077559172992840858084933454374320720181068701423226798861383757240301384193831596342571543021210041265791520151926782848899088737448070455855321606538567985485353719407761002380100387827992499836564551047232453759 :=
  MO239499.prime_of_jacobian_certificate (q := 7585562475290439586295966165289662326787551904816729157585123417396083179668093879314150579658716710244509281346529948048932175764007699753275488821113303208903964815296237715995182457453477514680779618820237)
    (by decide +kernel) p7585562475290439586295966165289662326787551904816729157585123417396083179668093879314150579658716710244509281346529948048932175764007699753275488821113303208903964815296237715995182457453477514680779618820237 (by decide +kernel)
    0 6139360668363922882412977439995411014671410406011468819315790782646685352916843627892437496718712979728818911099445557875636926541216026722989622888773641878661335343075985391702812657085834852496638532066180856158
    6403128139678237823354977625124688453814554305139915822965490809309968364154731281648713718985267588317576768976112912072200010818014514270621470459634021187585187680964431186084167385543756913734284282309558428899 3482123761662310962216891121583651908362069622581142823572371596694371105814469150542697910764957113003631798424981074725607479170163336312782699185454553767726225687735554645072453212790482905768270027648720473656 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111611111111111111111111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111611111111111111111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 9077559172992840858084933454374320720181068701423226798861383757240301384193831596342571543021210041265791520151926782848899088737448070455855321606538567985485353719407761002380100387827992499836564551047232453759)
    (by decide +kernel) p9077559172992840858084933454374320720181068701423226798861383757240301384193831596342571543021210041265791520151926782848899088737448070455855321606538567985485353719407761002380100387827992499836564551047232453759 (by decide +kernel)
    0 663766502432971280467555076895828090443059377530669957170800785555112123856945726378815634465489919238218047512034683638084892823004315338854603466250670160327596738498828862985623793414086065822056105541058660061366571775575440193
    2933113631011370075954416635858275781849749236208550091459890088140270543283047596179100293622426915006407625434738623593740727051596264523200156529177978345604801368765580088208339342211449682564499352913962631287172578150560646972 4979976407373190385338796512127557328752492357288578020843100684075146878228801785510897712297608059574371492263760198775910723554584333917494623455930191756504743744587913167340731249487014345616683956429124407461439287625239024815 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p29 : Nat.Prime 29 := A241100P.small_sound 29 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p389 : Nat.Prime 389 := A241100P.small_sound 389 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p72353 : Nat.Prime 72353 := A241100P.small_sound 72353 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p47966277109563759147991 : Nat.Prime 47966277109563759147991 :=
  A241100B.certify 6 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p5 (A241100B.factor 1 p29 (A241100B.factor 1 p389 (A241100B.factor 1 p72353 A241100B.noFactors)))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p16256551878558309305360954878777593061609 : Nat.Prime 16256551878558309305360954878777593061609 :=
  MO239499.prime_of_jacobian_certificate (q := 47966277109563759147991)
    (by decide +kernel) p47966277109563759147991 (by decide +kernel)
    0 3406462817007989642734680304101459256294
    10945683880298971547474290539676029012737 13477158034233205559784521531622655552294 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p117071923894626363576073730256972598263028342084484871984033052261 : Nat.Prime 117071923894626363576073730256972598263028342084484871984033052261 :=
  MO239499.prime_of_jacobian_certificate (q := 16256551878558309305360954878777593061609)
    (by decide +kernel) p16256551878558309305360954878777593061609 (by decide +kernel)
    0 48418360825903866420430914068630879415090954993319910032496666143
    40675471263719533359566886956212298784125004048102956167675640970 29964293415753665354346145773887011606963516001016585478027193175 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p133255100974762626922705407783971594015254893579499733199246532625207108170501412598177305561179513171300476911209872604237 : Nat.Prime 133255100974762626922705407783971594015254893579499733199246532625207108170501412598177305561179513171300476911209872604237 :=
  MO239499.prime_of_jacobian_certificate (q := 117071923894626363576073730256972598263028342084484871984033052261)
    (by decide +kernel) p117071923894626363576073730256972598263028342084484871984033052261 (by decide +kernel)
    0 50079773313519048867339576261552371477293644062774804631712779344697325328172550887633426365159641052772239491763061784428
    106948351477223438901659528261290980847196183036904013190073430895898860369533176275211538407271166789769851294168782608190 129252467126898179042469169363116058515431064363308773679462919117727885857933295506650958300988490205911728924139491976682 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p23652742137497305219729868719164247524829067087477728316797914065462696450913609481640484649963826568091050258304239917971439306481329 : Nat.Prime 23652742137497305219729868719164247524829067087477728316797914065462696450913609481640484649963826568091050258304239917971439306481329 :=
  MO239499.prime_of_jacobian_certificate (q := 133255100974762626922705407783971594015254893579499733199246532625207108170501412598177305561179513171300476911209872604237)
    (by decide +kernel) p133255100974762626922705407783971594015254893579499733199246532625207108170501412598177305561179513171300476911209872604237 (by decide +kernel)
    13595471252898696473366398111255598804556998283112779625977344302205786982890886426663140955163960241780026201681453606289592828164322 0
    12221552393821737693348754255591495971680782323391272213648249881371525182543719212156771616266869141395229418790915873392977346470925 11666640701511936923558066078591483321438425080397619676904006672248890761125955218107621247576737580065157248577427115356631802574548 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p5108274139544999083982575121586403873421529472287453404557764952175438785923770518864621400993174596742465420163543594001240172407850595721556539 : Nat.Prime 5108274139544999083982575121586403873421529472287453404557764952175438785923770518864621400993174596742465420163543594001240172407850595721556539 :=
  MO239499.prime_of_jacobian_certificate (q := 23652742137497305219729868719164247524829067087477728316797914065462696450913609481640484649963826568091050258304239917971439306481329)
    (by decide +kernel) p23652742137497305219729868719164247524829067087477728316797914065462696450913609481640484649963826568091050258304239917971439306481329 (by decide +kernel)
    2777383619267552656090195345903928353194039455664547416617876667783849663436816140056794408108117219921932067622467985621135391265278386604579374 4740027296012553923343503558313119429339817395884233210209297614616447523754706017673165432566555068737225074376718845047980355186782938084287179
    2545534333999676262410656399825754495524081662502779315700170130588849377736591625804904366513033639284643554640266042224447311221574886573883364 4420978334685213685819294941689265385204755974479631205663253250636984451847507894538685623096043363039665378792437083210319835777963573190631652 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p29870178179622033549022958346490029534574180396376639436749982616778300110313547304976014234486383700420988428696085295476465096095289824501772644878309193361685175495498214420794436041 : Nat.Prime 29870178179622033549022958346490029534574180396376639436749982616778300110313547304976014234486383700420988428696085295476465096095289824501772644878309193361685175495498214420794436041 :=
  MO239499.prime_of_jacobian_certificate (q := 5108274139544999083982575121586403873421529472287453404557764952175438785923770518864621400993174596742465420163543594001240172407850595721556539)
    (by decide +kernel) p5108274139544999083982575121586403873421529472287453404557764952175438785923770518864621400993174596742465420163543594001240172407850595721556539 (by decide +kernel)
    0 4098734013340064483551633537725118514423696172006873141488593919024514932614632453405359429280292160843497481664389525406438421093997434676099736314031209258934946447654455330507528734
    18696378896007856556943204235293288615849285758078030260278781552987424302758433975953947180555636748257417005750901495010273053154372822316774971029019140388442536678848764869459137838 27052904647355126183303287082901495038479330067428320763808652701801931999838465704420734338909855070068448015327781825340172076027297185639117932395843847214352134207735457081329593328 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1338688085676037483266398929049531459170013386880856760374832663989290495314591700133868808567603748326639892904953151738840229308650778022008442815410831459444674691895912434841273342270124828928224491421662498370958905180123075837 : Nat.Prime 1338688085676037483266398929049531459170013386880856760374832663989290495314591700133868808567603748326639892904953151738840229308650778022008442815410831459444674691895912434841273342270124828928224491421662498370958905180123075837 :=
  MO239499.prime_of_jacobian_certificate (q := 29870178179622033549022958346490029534574180396376639436749982616778300110313547304976014234486383700420988428696085295476465096095289824501772644878309193361685175495498214420794436041)
    (by decide +kernel) p29870178179622033549022958346490029534574180396376639436749982616778300110313547304976014234486383700420988428696085295476465096095289824501772644878309193361685175495498214420794436041 (by decide +kernel)
    837708138399270310757867477698448320251065266937424288041340219149172256914865381555032994547255518817421273660040774691581394568401626443060050345370044413178724442727013828313147023168684726170839963699684426026700308855866448451 0
    1072279982881885941007518145478581812572728024294467837014167631337194056344788076690075360568448670587248355365897373157586216049569976204197505774701656086576169519309782620213780031129465055505419973632934845862521554025008526702 211326561808132848680334852704934938651840194400817969037185950178988955117526862787924428945989716004154511636367313769588074458342141025874662425150075608037617955184867490659983746658460756120307274693520263889906596961750049083 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511111111111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 1338688085676037483266398929049531459170013386880856760374832663989290495314591700133868808567603748326639892904953151738840229308650778022008442815410831459444674691895912434841273342270124828928224491421662498370958905180123075837)
    (by decide +kernel) p1338688085676037483266398929049531459170013386880856760374832663989290495314591700133868808567603748326639892904953151738840229308650778022008442815410831459444674691895912434841273342270124828928224491421662498370958905180123075837 (by decide +kernel)
    14412426915497840131655365341735648465039846049345255744288997223050270245777173409579306705557721797167854752946996668685449176590181377356130847466942800475511518658959909968052916097323183486372072403933426583494942476203259785730 18895176746402603205515176406760627190291783577408281998715454404022131225902503954409602296942748387972394331584297318204757324593106586541165239335299629685489341837813768107641991501622635234023256749420713353553697017173232670876
    960632798571132541962720370763559105166539043658745791327357869609025414617153575481082136973873679854951859318370298523543510526574820920761661485427602942727186921831287648780717064571950339842278337625176355734376147898191106383 963180167752558249351836961480771139615054145103573498262578615155591468630858812682872186575003070282844674154775623052740916930820568497137798447288763350231283430829804874576219915437952022516222853784905269611815098904019995191 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p8803 : Nat.Prime 8803 := A241100P.small_sound 8803 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p4432837 : Nat.Prime 4432837 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p23 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p823 : Nat.Prime 823 := A241100P.small_sound 823 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1815638425753 : Nat.Prime 1815638425753 :=
  A241100B.certify 7 (A241100B.factor 3 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p823 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p57979837553580078797709819548790362727584801689 : Nat.Prime 57979837553580078797709819548790362727584801689 :=
  A241100B.certify 11 (A241100B.factor 3 p2 (A241100B.factor 6 p3 (A241100B.factor 1 p4432837 (A241100B.factor 1 p1815638425753 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p9187137179714977805812311746784028135636722166828807 : Nat.Prime 9187137179714977805812311746784028135636722166828807 :=
  A241100B.certify 6 (A241100B.factor 1 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p8803 (A241100B.factor 1 p57979837553580078797709819548790362727584801689 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p87422202400370339886939039105724907720304560485575860199441301091851152436833572920771 : Nat.Prime 87422202400370339886939039105724907720304560485575860199441301091851152436833572920771 :=
  MO239499.prime_of_jacobian_certificate (q := 9187137179714977805812311746784028135636722166828807)
    (by decide +kernel) p9187137179714977805812311746784028135636722166828807 (by decide +kernel)
    0 41793011742279690003534293013496535966081802158651106977073037800430234545091786417028
    59847793551973987002273033173370397609643492502989706000243360563769854810560855398780 55901892168000033916274202937605423041400544427752652289429512441079197037287486865183 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11686949705691108517445558503809728563681194858136911063257974918626367041069739670449159999 : Nat.Prime 11686949705691108517445558503809728563681194858136911063257974918626367041069739670449159999 :=
  MO239499.prime_of_jacobian_certificate (q := 87422202400370339886939039105724907720304560485575860199441301091851152436833572920771)
    (by decide +kernel) p87422202400370339886939039105724907720304560485575860199441301091851152436833572920771 (by decide +kernel)
    0 8738001016050165353995472228190492322268922929779348128692852283886030301506764397281678177
    7439891883293178845776949424074808616597173921980602783031981252561246279304370244321819402 11130131905837257639975503035858774155904835556379339919951158870643194604750658250677250803 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p591255281858512090703970866336273249581278906863387050085507770324410910833131231765774065795720242313 : Nat.Prime 591255281858512090703970866336273249581278906863387050085507770324410910833131231765774065795720242313 :=
  MO239499.prime_of_jacobian_certificate (q := 11686949705691108517445558503809728563681194858136911063257974918626367041069739670449159999)
    (by decide +kernel) p11686949705691108517445558503809728563681194858136911063257974918626367041069739670449159999 (by decide +kernel)
    0 1958620577503768345720102762373144854433636113242915424061281479300406203358775984305709235694408901
    443990812118232410744479250442767212316045483202387758497621368495123736025912615997879425117010523743 587065904014425137379369214483399640211046277721090322174743168190662975255709486680454060908591131232 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p352435299785790430970780201657865116795065710307467655658707191867017447088219763616620562365740586569188392564873 : Nat.Prime 352435299785790430970780201657865116795065710307467655658707191867017447088219763616620562365740586569188392564873 :=
  MO239499.prime_of_jacobian_certificate (q := 591255281858512090703970866336273249581278906863387050085507770324410910833131231765774065795720242313)
    (by decide +kernel) p591255281858512090703970866336273249581278906863387050085507770324410910833131231765774065795720242313 (by decide +kernel)
    0 91223986689604817135220192714066411527531476266388042196894600653173424107907383157421370760349722580778136529452
    90854701251313945165039449590923658751726194965622069241506894085755969902483491841765195429492529394740300066547 196493924855527179343044270135971508354243149415092023489382110575641904754075193246012098277803577934501966159489 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2102694034919490183861156879595111497559947707103911902175074584341822000299012730643049882726200400133148681042068423009135113 : Nat.Prime 2102694034919490183861156879595111497559947707103911902175074584341822000299012730643049882726200400133148681042068423009135113 :=
  MO239499.prime_of_jacobian_certificate (q := 352435299785790430970780201657865116795065710307467655658707191867017447088219763616620562365740586569188392564873)
    (by decide +kernel) p352435299785790430970780201657865116795065710307467655658707191867017447088219763616620562365740586569188392564873 (by decide +kernel)
    0 543886831989439876210926638077200908706600274635946729592807958956488007267699347144785206373334271359649635950202340090275762
    1737624162586626552448553293383102305360159384559158899109242072397507388651411853070610143866529587752982913177919533752593210 1578877244291926454498627054072176743309723075356606348923166981249310938281193656702313562504317166440100248409982317423261626 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p4205388069838980367722313759190222995119895414207823804350149172776394268879951657543182861470867925919709943072146121295664397 : Nat.Prime 4205388069838980367722313759190222995119895414207823804350149172776394268879951657543182861470867925919709943072146121295664397 :=
  MO239499.prime_of_jacobian_certificate (q := 2102694034919490183861156879595111497559947707103911902175074584341822000299012730643049882726200400133148681042068423009135113)
    (by decide +kernel) p2102694034919490183861156879595111497559947707103911902175074584341822000299012730643049882726200400133148681042068423009135113 (by decide +kernel)
    3482129292545804169930877666496698649442353076242488015756191513546941171961578280835265120900480557435142250584014080174330172 0
    225327111949285734414872063921950832195512731917795415892640099730746417840822051740477747261725976430930804379528429637034222 3054207071326666958125369828287712588402499888477935735479335902108639044751241094253080001888769514366044321962545137892454164 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p73139160560404375347350546921303513839243452952280976608620881089156101796749558151645207361094641073353377915049139829922536680109563094400061 : Nat.Prime 73139160560404375347350546921303513839243452952280976608620881089156101796749558151645207361094641073353377915049139829922536680109563094400061 :=
  MO239499.prime_of_jacobian_certificate (q := 4205388069838980367722313759190222995119895414207823804350149172776394268879951657543182861470867925919709943072146121295664397)
    (by decide +kernel) p4205388069838980367722313759190222995119895414207823804350149172776394268879951657543182861470867925919709943072146121295664397 (by decide +kernel)
    0 21824650984647322983771796498725916244097559049192743374394145339753321002606310195111709549042742660958831964821581656234320189695258059599326
    45214522144037076692279096770364295409142094155583953093669492279732628306326735562480002287956042547337454428288217757949261021041438409551495 20815973964327550837293014475577294333085940488598797556186109678519082051236198838622032362519605864346167513365857885501355206198311138104360 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p42365581658850252089631488428659444563971408572524223049217745094863802595992429706922524962525211792155294723276493782067322834778252310574330761100906137869790655587985194782223574121 : Nat.Prime 42365581658850252089631488428659444563971408572524223049217745094863802595992429706922524962525211792155294723276493782067322834778252310574330761100906137869790655587985194782223574121 :=
  MO239499.prime_of_jacobian_certificate (q := 73139160560404375347350546921303513839243452952280976608620881089156101796749558151645207361094641073353377915049139829922536680109563094400061)
    (by decide +kernel) p73139160560404375347350546921303513839243452952280976608620881089156101796749558151645207361094641073353377915049139829922536680109563094400061 (by decide +kernel)
    0 15098189781008840661549976196349006458098250920370983353519523541883289973968507700960533220546956154137668799248248511563314698405036960804271810066636049705033110951137812448475243478
    1144777406419216428034111556384590954335066026473030559222230889644093519454124978797678273083193126870684310845327108012952623690328270917337835377496251880441720133054190486492320963 4261072139073379476824620429506755439967450025096573281481160076247984275440919176388334555040689692750029032855263549959416891311779023242403117358898697263497008035897208101662926331 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3172241210874733720620489359790268189204611807973631198449935803687922910132323265145837503044442197444649747628552328594518592542928516684914093812001003833606013189550109553857755316589554901637773 : Nat.Prime 3172241210874733720620489359790268189204611807973631198449935803687922910132323265145837503044442197444649747628552328594518592542928516684914093812001003833606013189550109553857755316589554901637773 :=
  MO239499.prime_of_jacobian_certificate (q := 42365581658850252089631488428659444563971408572524223049217745094863802595992429706922524962525211792155294723276493782067322834778252310574330761100906137869790655587985194782223574121)
    (by decide +kernel) p42365581658850252089631488428659444563971408572524223049217745094863802595992429706922524962525211792155294723276493782067322834778252310574330761100906137869790655587985194782223574121 (by decide +kernel)
    220343535859917935413855171901460171697746045732148528267126475214353824140509333103858922060053282591099060759964927022338880299347834572579402496991087924620338979016960940231050318197537756656072 808492919767971110644077523240260734052161798301600707163642632156821257749984094332275119270097183248456766732826809228680015829119726195032851013918073640002786592693317071414230009281836981521702
    120225727726139243086368671341934879206165009168063888133944764111578654711542033073001658746392389387078619918059124966006431814616569344647593416773409895145539742747404026371220426306524781182676 1361351976967024046324823172066789542570523832496504464995690055981971187538016610785363162385980627815144327847468554662813329083514755491576112670961326393436629539516155834418094911245863384788027 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 3172241210874733720620489359790268189204611807973631198449935803687922910132323265145837503044442197444649747628552328594518592542928516684914093812001003833606013189550109553857755316589554901637773)
    (by decide +kernel) p3172241210874733720620489359790268189204611807973631198449935803687922910132323265145837503044442197444649747628552328594518592542928516684914093812001003833606013189550109553857755316589554901637773 (by decide +kernel)
    975438421083615172431954750984620156099848878701008150805066458401768368321683554444740852901359074158468944393742297661876324623406847451428278202681798054153285608430745351304786890227272341864446103025570784374553083011927749082707 145709536830514531756586408346751324634504828628724613475323229799093234415591903526977103042690897452558624455062801310204029443453567423778775189315935976149613113024981680280491719814581992540496233082473703088628987572820805955606
    973349858109995363923698232723653689380118465731904676090125993909044812046537660369538386206017405355614726576146289371756912015059703534467299339442407234557106277292253526204734345431421272567526756017163039727604279769590242459381 648627637515430832301805167010254630285867884219395144019635775409094800261120030746268643237349972203416036738727095977474709861327838890118324692294731940425213113678559182060603523819280366282579946200055042737999683765097629958582 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p165247 : Nat.Prime 165247 := A241100P.small_sound 165247 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p4957411 : Nat.Prime 4957411 :=
  A241100B.certify 2 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p5 (A241100B.factor 1 p165247 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p136033 : Nat.Prime 136033 := A241100P.small_sound 136033 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p7345783 : Nat.Prime 7345783 :=
  A241100B.certify 3 (A241100B.factor 1 p2 (A241100B.factor 3 p3 (A241100B.factor 1 p136033 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p409 : Nat.Prime 409 := A241100P.small_sound 409 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p845599 : Nat.Prime 845599 := A241100P.small_sound 845599 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p13 : Nat.Prime 13 := A241100P.small_sound 13 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p471353 : Nat.Prime 471353 := A241100P.small_sound 471353 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p12255179 : Nat.Prime 12255179 :=
  A241100B.certify 2 (A241100B.factor 1 p2 (A241100B.factor 1 p13 (A241100B.factor 1 p471353 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p23842007077993666935158164791640371151 : Nat.Prime 23842007077993666935158164791640371151 :=
  A241100B.certify 3 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 2 p5 (A241100B.factor 1 p7 (A241100B.factor 1 p409 (A241100B.factor 1 p845599 (A241100B.factor 1 p12255179 A241100B.noFactors))))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p72931495573392805466598472787633918833014388664392093 : Nat.Prime 72931495573392805466598472787633918833014388664392093 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p7 (A241100B.factor 1 p4957411 (A241100B.factor 1 p7345783 (A241100B.factor 1 p23842007077993666935158164791640371151 A241100B.noFactors)))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3269493117575264279154436423825159225559152831390947376450774991179 : Nat.Prime 3269493117575264279154436423825159225559152831390947376450774991179 :=
  MO239499.prime_of_jacobian_certificate (q := 72931495573392805466598472787633918833014388664392093)
    (by decide +kernel) p72931495573392805466598472787633918833014388664392093 (by decide +kernel)
    0 973814947633579491791835087051894867514858463334883837279698775672
    2408744628599633604510028245922318814537661625002189883575990971467 698233956263148377064290460179211053250109569051568898124442525449 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p28393078189713151492814099457920809288255240955417963846060516693677860368767 : Nat.Prime 28393078189713151492814099457920809288255240955417963846060516693677860368767 :=
  MO239499.prime_of_jacobian_certificate (q := 3269493117575264279154436423825159225559152831390947376450774991179)
    (by decide +kernel) p3269493117575264279154436423825159225559152831390947376450774991179 (by decide +kernel)
    0 19158811391885209918339770516455852238406546356204529682403785254000837836860
    1050132288201010782659408024637156889269834398752076234330399091201847243752 21586373807982605578429175233307752903908795603784081749154960256741796621457 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p40759590091414000734205641820243726425661131188661173579190634610213082083611205991820843 : Nat.Prime 40759590091414000734205641820243726425661131188661173579190634610213082083611205991820843 :=
  MO239499.prime_of_jacobian_certificate (q := 28393078189713151492814099457920809288255240955417963846060516693677860368767)
    (by decide +kernel) p28393078189713151492814099457920809288255240955417963846060516693677860368767 (by decide +kernel)
    0 39975610396536094395812585892107393455504159822631988554079359259968926618709555844315663
    20293613689644411861417005266099116578941104227162719090661289852251453655445244303708279 1260565639293363386870919220781007074442590639682849240476982631000926716123708410572653 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p870474477822720099561211945373521800759015044305499620325601302373573839084977284883400804457681073 : Nat.Prime 870474477822720099561211945373521800759015044305499620325601302373573839084977284883400804457681073 :=
  MO239499.prime_of_jacobian_certificate (q := 40759590091414000734205641820243726425661131188661173579190634610213082083611205991820843)
    (by decide +kernel) p40759590091414000734205641820243726425661131188661173579190634610213082083611205991820843 (by decide +kernel)
    0 777053404656247428676463913881944490340396139398028229681164866169682603428772986510437394014885460
    427084009237042877194782667920796794773313777277701945718311312237426499835770396492467590776709371 500630075995138756332857175281369833434370076725904020107539763604118290436325279795709777614318956 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p30446934596133284213274833370788051092359929989903645329186127439312218087295469669684701960768273099960488325682508338347755736941616584129861595089 : Nat.Prime 30446934596133284213274833370788051092359929989903645329186127439312218087295469669684701960768273099960488325682508338347755736941616584129861595089 :=
  MO239499.prime_of_jacobian_certificate (q := 870474477822720099561211945373521800759015044305499620325601302373573839084977284883400804457681073)
    (by decide +kernel) p870474477822720099561211945373521800759015044305499620325601302373573839084977284883400804457681073 (by decide +kernel)
    0 12717802689774515316522055993665646609423465252720420891839380680733326923283177751694114899487141965701019074222337299590470053712642989453097258062
    26443923489268607285114345973351274980776947544493489514411117811306056363403580492806916466216037128222209276401448171651053759532497791620013131734 14742152025493260295646112248820109295367655278467285890731465786632749964316096292840997263900549482821140733797462936296581077702835157087394785996 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p42678897053953459721574467382941743578497580336625187210615015099983150483232805025659281089577771550647644410260522303518145534067990759514300722356903145593053 : Nat.Prime 42678897053953459721574467382941743578497580336625187210615015099983150483232805025659281089577771550647644410260522303518145534067990759514300722356903145593053 :=
  MO239499.prime_of_jacobian_certificate (q := 30446934596133284213274833370788051092359929989903645329186127439312218087295469669684701960768273099960488325682508338347755736941616584129861595089)
    (by decide +kernel) p30446934596133284213274833370788051092359929989903645329186127439312218087295469669684701960768273099960488325682508338347755736941616584129861595089 (by decide +kernel)
    1175678006768024996350901030296042777517330835577685947506579123626437809419661953666995767763874572944603021795905428992644766356873211347439286726983783523848 0
    17769855371220410481068957240752448332187381907051233047333913385029129897562771649516685313749723856923525722843195874077415173041384190152958588211589799082532 12071835914220687043616675805844698096079666206947641134339498833139665530177252686145960031882496185932689987297287817475380875376676476928417278338897009695999 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2288645824422620936805001267029947932108949132099678012874108256470052752323214653509776461950416366525966052042840934916311657786350856014651774483229218698341520458759551 : Nat.Prime 2288645824422620936805001267029947932108949132099678012874108256470052752323214653509776461950416366525966052042840934916311657786350856014651774483229218698341520458759551 :=
  MO239499.prime_of_jacobian_certificate (q := 42678897053953459721574467382941743578497580336625187210615015099983150483232805025659281089577771550647644410260522303518145534067990759514300722356903145593053)
    (by decide +kernel) p42678897053953459721574467382941743578497580336625187210615015099983150483232805025659281089577771550647644410260522303518145534067990759514300722356903145593053 (by decide +kernel)
    0 1131665483352451515598050122254602274928168156668418836158826612322483345375303552439033684969250464626378713355927121057426868485605459318194772701199102548026597291560470
    1284855165453725420290610269275895272760719775152936032665266559793110300015082225830229301518703890101282527049740411724554260210404879900668774652605473834406987374241729 1583151368738914552868804217608663243337125575218380447806647624542111594693841809894762232179977371993237096503102813106446569377374120661316362409691176217445426635724371 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111711111111111111111111111111111111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111711111111111111111111111111111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 2288645824422620936805001267029947932108949132099678012874108256470052752323214653509776461950416366525966052042840934916311657786350856014651774483229218698341520458759551)
    (by decide +kernel) p2288645824422620936805001267029947932108949132099678012874108256470052752323214653509776461950416366525966052042840934916311657786350856014651774483229218698341520458759551 (by decide +kernel)
    4555682463801956378814840580472228249180550818980435289993729238747770330105076575940183167934681950207881728261353697187765442023095548623446827990899749992496478401421649650784275233570193404219032969502884767937168226805331415062243 7707613212399438821294112499983623658683797867867884649440550262218690672923503267602469843572065286166509545810087253739496756331363279048340937691677949485561466535678907022042104256196539865883399450379660017268108086918783037942017
    6195906178301925472780295132696941505128850837413199025303695115046831100749837091859535380219025796809953062387590738349500759037129303323186683230887275748594386727398978530123327181972377803827696205688703009793953615905063523077360 4542963317813298652676364943696952449685300082258138118000674664001786171988048614885873910472897671293675847108023268061702825156671618826091980636776820265360802027267378031082723402071154945018058208045720661211742151594225776840976 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
  MO239499.prime_of_jacobian_certificate (q := 193795010138949056401588921023901169518090489)
    (by decide +kernel) p193795010138949056401588921023901169518090489 (by decide +kernel)
    0 174317626141164347369843505739479029872657220258960280405207348553803776194540634037057
    5562906423353118252151235992756158274388984048977860329957184032273040288055300621680527 245615152080398564979449334595062931231586974779121965542813383548068834749581245618700 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p10866139951224509307944065221295154879336261088400552260246014115439992049319610450588765747990634408669 : Nat.Prime 10866139951224509307944065221295154879336261088400552260246014115439992049319610450588765747990634408669 :=
  MO239499.prime_of_jacobian_certificate (q := 7445256213970436539194120827990389287436749579553870492761425821992727715823480090477817)
    (by decide +kernel) p7445256213970436539194120827990389287436749579553870492761425821992727715823480090477817 (by decide +kernel)
    6589014936549958527863723907324059283009738479290044033877909899794968576883130681549539025288763153811 0
    900002777434154298521657091343501620264022672603525863324594609070547455693695395783005415220238391456 5954790710932153256370782458907046647939975347379277561680344994503571243949141214079385299512084634672 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p584891715154561662518705198666654301690032925605336527402749562482203104616583650450263640147418326743849999 : Nat.Prime 584891715154561662518705198666654301690032925605336527402749562482203104616583650450263640147418326743849999 :=
  MO239499.prime_of_jacobian_certificate (q := 10866139951224509307944065221295154879336261088400552260246014115439992049319610450588765747990634408669)
    (by decide +kernel) p10866139951224509307944065221295154879336261088400552260246014115439992049319610450588765747990634408669 (by decide +kernel)
    0 173507515711835834909437514947072585985487044307687030380448710237315230348016770795980396259913082235009521
    410272399904405981957088535053598473815685308089300385968956991623237952856891940763620490473754138817068127 273576847758823967960018107460370562028663481651358693844971852994666519595139076524323874132378352138229658 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p747540725034692325649865759165033984564653433131261206671055295847247577522917035730931901412173064268875647499274358795739883 : Nat.Prime 747540725034692325649865759165033984564653433131261206671055295847247577522917035730931901412173064268875647499274358795739883 :=
  MO239499.prime_of_jacobian_certificate (q := 584891715154561662518705198666654301690032925605336527402749562482203104616583650450263640147418326743849999)
    (by decide +kernel) p584891715154561662518705198666654301690032925605336527402749562482203104616583650450263640147418326743849999 (by decide +kernel)
    0 393995643864355205290995228728171662217466768664036143323990080396750596241458213759485441386983336457702699025373380766848959
    214147179824798071948392577992160963403711604239092393516795604191541894149137566963673702088662374924803299215922411316123416 491420405386316570320473976623111334033415029873565561597828618904601213688727271105786069780578032603332350194288238586581002 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1610889560609278648227013595537897295885889239940610838682433359222609266999975198944413056933664762683383228887677826808800638419989267242267849244020156449029 : Nat.Prime 1610889560609278648227013595537897295885889239940610838682433359222609266999975198944413056933664762683383228887677826808800638419989267242267849244020156449029 :=
  MO239499.prime_of_jacobian_certificate (q := 747540725034692325649865759165033984564653433131261206671055295847247577522917035730931901412173064268875647499274358795739883)
    (by decide +kernel) p747540725034692325649865759165033984564653433131261206671055295847247577522917035730931901412173064268875647499274358795739883 (by decide +kernel)
    0 135330442081761620755783306443874323478122466882548188376121536573844650752022060351763155222844251411627169742608794126158216870589899023294422089297268608335
    1302382413830238063114505519350988192614639948912803636458694933843064962165470755434017516751769684826408941145087490518852495607918890979147211136541526635772 923116725976683977605779050836546043463920461090340198234738709473417940925451781288949491086118588332886728200228500571224581778390687132210360825165624813586 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p735037084628353234070661857244372554847483169997060018183279671747981676004820688962350309803637338252206167171111728445314123913496508311335868208579919674734771770046093480314951327701 : Nat.Prime 735037084628353234070661857244372554847483169997060018183279671747981676004820688962350309803637338252206167171111728445314123913496508311335868208579919674734771770046093480314951327701 :=
  MO239499.prime_of_jacobian_certificate (q := 1610889560609278648227013595537897295885889239940610838682433359222609266999975198944413056933664762683383228887677826808800638419989267242267849244020156449029)
    (by decide +kernel) p1610889560609278648227013595537897295885889239940610838682433359222609266999975198944413056933664762683383228887677826808800638419989267242267849244020156449029 (by decide +kernel)
    676156758225671222565812048798871130886106493766947860604714716575986826477007436216997900303073839017302210308892326478969692441744803833397045571498846447175904159058559336954614875645 41124821878987549347242982691675592620180144183870649739424482017930639855560484699483660506576827968338767679433690747430009394530284766454616741532198114555719645637379698105284432325
    218945041281146977524193795442180310718799788679366083117261181178461457183972987096423733683288402793226779265567279895486854436892028717342152014781464551916846001218113049519002347676 413851000912221695011246525209331903220881014805663861645427819250130285255895075660253996279716564802334234691780815419664995685346215503067357734453251531811355854160460759656834926931 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1027934165214631535304443311052457352113430670047685224493387662992695095227097399831154330002774007808668169812329423507147967472052817418649806988382284709301947161733492588014214528641571182756510085461753375892583796262771 : Nat.Prime 1027934165214631535304443311052457352113430670047685224493387662992695095227097399831154330002774007808668169812329423507147967472052817418649806988382284709301947161733492588014214528641571182756510085461753375892583796262771 :=
  MO239499.prime_of_jacobian_certificate (q := 735037084628353234070661857244372554847483169997060018183279671747981676004820688962350309803637338252206167171111728445314123913496508311335868208579919674734771770046093480314951327701)
    (by decide +kernel) p735037084628353234070661857244372554847483169997060018183279671747981676004820688962350309803637338252206167171111728445314123913496508311335868208579919674734771770046093480314951327701 (by decide +kernel)
    916070951235167531638271108383882896423125737457224175788005518347614046964489104416048362099353331415809535160746981282613468803410716741763349060155809440464032417728981295148667118599150584236206709113824947498215282196305 602209456295841121099559217878015175487884731051962067499885655969643404062241373436095352563136421795302463301035331201350320065644069296473056777793230098377599974794686766446217467043715755721022594138475684330046049514618
    189118810156667961813974270047170778609037148033085787922766921571871403694366985329375954431027031731780965157636532716485523211301785596181157377289633606972032171557476582361602214990296249354121482658843194324682173936618 738953942507799086857490112347264338142263659060865733603726842411136019147557405045063652513035299757357615001400333860725485227042893935206035962133897555463776877296569051909040480763117342068251026795469964767452830956719 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p14383315354189140596907587198849334771664868752247393024092053218266810499820208558072635742538655160014383315354189162164115459230419678994347797245145979231215857739628848186227347787227654299836120320492692486689354122536282643409 : Nat.Prime 14383315354189140596907587198849334771664868752247393024092053218266810499820208558072635742538655160014383315354189162164115459230419678994347797245145979231215857739628848186227347787227654299836120320492692486689354122536282643409 :=
  MO239499.prime_of_jacobian_certificate (q := 1027934165214631535304443311052457352113430670047685224493387662992695095227097399831154330002774007808668169812329423507147967472052817418649806988382284709301947161733492588014214528641571182756510085461753375892583796262771)
    (by decide +kernel) p1027934165214631535304443311052457352113430670047685224493387662992695095227097399831154330002774007808668169812329423507147967472052817418649806988382284709301947161733492588014214528641571182756510085461753375892583796262771 (by decide +kernel)
    6591432050948747022207712620150505326168820495908644577864548384734504213679100529668587033909752453837241811265118286744010303131927400591504368383927541486921436380969616625078796468700926051626193533806127997590275029292141349490 10006070420232596623504791229600756171341406869602746405113714087274885746401715850961121819116166746892512946334520776186450632317250692046840069465012935764001347464455920568783006095558927506118553651907218686934744815106039335854
    8106050226423611489999850860089400265435438432959452554034344397622646393161516914378269665649319744720832164450704982017909538652505970235824636023511270335881978692286679881789377056161873840965326713339247576522257745265725121292 2624708583160541338252328557827073165071287954405120316027557529452920049808449059956688425153882279780477550219722373343570824508115492664601115134382499567269867049412178331613793375153500133145159305332174160395757416638958426036 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481560842226227412756845725382986752753037465697692443476560835197669933852596594229709815820573816417660015701266496597 : Nat.Prime 1481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481560842226227412756845725382986752753037465697692443476560835197669933852596594229709815820573816417660015701266496597 :=
  MO239499.prime_of_jacobian_certificate (q := 14383315354189140596907587198849334771664868752247393024092053218266810499820208558072635742538655160014383315354189162164115459230419678994347797245145979231215857739628848186227347787227654299836120320492692486689354122536282643409)
    (by decide +kernel) p14383315354189140596907587198849334771664868752247393024092053218266810499820208558072635742538655160014383315354189162164115459230419678994347797245145979231215857739628848186227347787227654299836120320492692486689354122536282643409 (by decide +kernel)
    0 829726801264359190720762564123956809072270008496501221840359062239802829713100526731987536970685068146744313327838978569348021678804226921982292724210929644274898644489132743570400125185454376403748963198124996165381636703258614050214
    1317882096837624690667718823953051379244790506785565215844252691244270399277349558124917019486063299509008382894357373248293529521782667110312432358427895946055086866848436266935424997952382521863207714183534340711793264289328979587168 370486849460291678064119312865075828272037398523008323227403779217803251865729468011790086004279751430304962148627283024736010261718062688445909112356610545885230201900303363130812305312682841614828239337299378146156873813198207296967 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 1481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481560842226227412756845725382986752753037465697692443476560835197669933852596594229709815820573816417660015701266496597)
    (by decide +kernel) p1481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481481560842226227412756845725382986752753037465697692443476560835197669933852596594229709815820573816417660015701266496597 (by decide +kernel)
    62594911390003656288980181543326788741914679809769529306930760067434528942078716818100667128896796270849208268667587915587944509230172843348707869457110454732499635703133926842867761704539417675130656229461911053256877206006999591587851 64655529743646957073650360583842714647631830639272278894811327192926468503601360450516345330913957914835939230395621203171456078914761411307311465808049857797953541091382951315296495495166797460485488564637449946591351652275133967969408
    94161483643476251782354526094366295200915727477047084304256523039913341393523271817907493812748344853407026144304305532003256603395059687376956783927454956667789205185867546738811144730991512894704680345842844447523880215742922376520572 49773321036583789734644968363499272293684570233610101594735290539414063814256659528091458465753494331569796375145132459295658107680532173563252269637949752868095523933809741511189542300617203060507146888120981295057682698775866088846838 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p251 : Nat.Prime 251 := A241100P.small_sound 251 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p298733 : Nat.Prime 298733 := A241100P.small_sound 298733 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2979439 : Nat.Prime 2979439 :=
  A241100B.certify 6 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p7 (A241100B.factor 1 p11 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2916866124773740278168429591835367273005996621 : Nat.Prime 2916866124773740278168429591835367273005996621 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p5 (A241100B.factor 1 p251 (A241100B.factor 1 p298733 (A241100B.factor 1 p2979439 A241100B.noFactors)))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1320059606260704160765213544183555405630775989488431221232229131815161 : Nat.Prime 1320059606260704160765213544183555405630775989488431221232229131815161 :=
  MO239499.prime_of_jacobian_certificate (q := 2916866124773740278168429591835367273005996621)
    (by decide +kernel) p2916866124773740278168429591835367273005996621 (by decide +kernel)
    0 853583142350145019089082248543244678298365507598419569376360734346583
    156246851183578095780072864917653786528146512825478579203593288738351 52268982832211552928307742667995292441117467606779653387971494613474 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1951875127186470992209796051339124794216971723627546952858119857496589212342633525005849242793776495393297025857493413 : Nat.Prime 1951875127186470992209796051339124794216971723627546952858119857496589212342633525005849242793776495393297025857493413 :=
  MO239499.prime_of_jacobian_certificate (q := 1320059606260704160765213544183555405630775989488431221232229131815161)
    (by decide +kernel) p1320059606260704160765213544183555405630775989488431221232229131815161 (by decide +kernel)
    819239712438788479287352272634768986060642152466682339625704318559496996622211094104708697910524865791392905903153110 0
    1157419851286737741626779497458780686026730495036896601815682833619034849758333332622090052856550180002681612663371287 1390769281201468536507390814383127007021493490405549084815322190650709820704117290716231072753828982424687842483027823 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p4739383347952629251188758508400104950520516297855056508429545871795246899786959317303348853276073546269881902865365588626533445457486809106328923696984127345789649 : Nat.Prime 4739383347952629251188758508400104950520516297855056508429545871795246899786959317303348853276073546269881902865365588626533445457486809106328923696984127345789649 :=
  MO239499.prime_of_jacobian_certificate (q := 1951875127186470992209796051339124794216971723627546952858119857496589212342633525005849242793776495393297025857493413)
    (by decide +kernel) p1951875127186470992209796051339124794216971723627546952858119857496589212342633525005849242793776495393297025857493413 (by decide +kernel)
    642700124993366436529144705715861890873580894613881745089407603798765583288535435375162574832201105449166296917819031814462777373543397346191904183447181914412794 0
    120873130715323017198246432041062499124515017583932879769929303117859680067089636051444596620381523729148397862493832226388610403206309635488589762932909884849635 4461086536427086871460568446681380499672442511590612162148636861979894676597744993369745704916085822163343647551518486488412396860173950155629877818713591136024291 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p144355729766923048384579722493126747563532677986726324932046062335451940397595598434082447543413976444163118385342181014628942016619704983248063613025740530823218157415991742343018240412780735079733459 : Nat.Prime 144355729766923048384579722493126747563532677986726324932046062335451940397595598434082447543413976444163118385342181014628942016619704983248063613025740530823218157415991742343018240412780735079733459 :=
  MO239499.prime_of_jacobian_certificate (q := 4739383347952629251188758508400104950520516297855056508429545871795246899786959317303348853276073546269881902865365588626533445457486809106328923696984127345789649)
    (by decide +kernel) p4739383347952629251188758508400104950520516297855056508429545871795246899786959317303348853276073546269881902865365588626533445457486809106328923696984127345789649 (by decide +kernel)
    12689442986290248371315984122418956894560898153751359262600014314005534280803987086727956206310939469305642795536563520577925040550687781894125993604672170553531122408310221471447236937104261409373635 66739619738013835726214982095752501496963956713382748345449330691636097386401797488899955684958924496920002486101256125964001145942195862571529106481481488196635872775341227620201076673952189525125453
    57477089722346073851056332702003444265268269362964229188019702443415251763606125434047886274047594762086779209109046032740642608722736253680924228038859700759981258405525662671028766040654066827258696 33005041914764540022671316392680278027286583549080959073029342479722264505723247635929078124190882809164632289485933585852481008941524541080233202946597688488238810849095952450834362880424642013587526 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p5608441779353309230986011082212970442847510717093339871560954027908127237289427153055397903928348425996995815069784863452557120278920695138639585711511261574175153981384263296136312049939462301325947522741367999823276516017 : Nat.Prime 5608441779353309230986011082212970442847510717093339871560954027908127237289427153055397903928348425996995815069784863452557120278920695138639585711511261574175153981384263296136312049939462301325947522741367999823276516017 :=
  MO239499.prime_of_jacobian_certificate (q := 144355729766923048384579722493126747563532677986726324932046062335451940397595598434082447543413976444163118385342181014628942016619704983248063613025740530823218157415991742343018240412780735079733459)
    (by decide +kernel) p144355729766923048384579722493126747563532677986726324932046062335451940397595598434082447543413976444163118385342181014628942016619704983248063613025740530823218157415991742343018240412780735079733459 (by decide +kernel)
    0 2256418540219239901850334055684108994012163958546772141179728256699899039673899212816856295474802724876496015030404132371938637659927207682801833397403259206282945305024790771401509388406237589736206180004177290718630260666
    2322050531282769412061381131826921979084923500002762511885236837011939269297730421207751199675571750067505224224757837745670299784158598351318859960964733287653882147414076823943086431335632430512328547109693537313078881432 5472987807014589303053974995788204964403352977391133889764988622241616149214306719124842748214189478271825748436248198152154454505444963214505364309145653961471963833365828080849616643951557239695135261454398118358962241840 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111411111 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111411111 :=
  MO239499.prime_of_jacobian_certificate (q := 5608441779353309230986011082212970442847510717093339871560954027908127237289427153055397903928348425996995815069784863452557120278920695138639585711511261574175153981384263296136312049939462301325947522741367999823276516017)
    (by decide +kernel) p5608441779353309230986011082212970442847510717093339871560954027908127237289427153055397903928348425996995815069784863452557120278920695138639585711511261574175153981384263296136312049939462301325947522741367999823276516017 (by decide +kernel)
    0 134384786189099012698771661287776076476589755084326748244205200299732726900758345393288770662417061730592948423082529650636441345400756965699133695760636968679727726429568285447737974753319144825422738654666102602802723468945666532551497
    838865507374814149051373850048769529603328301110138813035737192485872723828170559604690622624192226734856737451706241041954327991375871928738620229921183469076249170740425380925255783278723538088250600351298520507752476144452231257041029 635732538990757887787124171539150801081480437490384271085797422804431607897445902977181907179289562059952281376031408176150539830779411375301071365329316543251470034501111321102711810823707575510429131746835925171893580611912410103138077 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p5519 : Nat.Prime 5519 := A241100P.small_sound 5519 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p457 : Nat.Prime 457 := A241100P.small_sound 457 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p216918707 : Nat.Prime 216918707 :=
  A241100B.certify 2 (A241100B.factor 1 p2 (A241100B.factor 1 p19 (A241100B.factor 1 p457 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p97 : Nat.Prime 97 := A241100P.small_sound 97 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p919435453 : Nat.Prime 919435453 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p13 (A241100B.factor 1 p97 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1382708998184496403370814990620474508218725914079 : Nat.Prime 1382708998184496403370814990620474508218725914079 :=
  A241100B.certify 3 (A241100B.factor 1 p2 (A241100B.factor 3 p3 (A241100B.factor 1 p5519 (A241100B.factor 1 p216918707 (A241100B.factor 1 p919435453 A241100B.noFactors))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p106907270621081743840465691218768855573869682091156215173609738263836201719361 : Nat.Prime 106907270621081743840465691218768855573869682091156215173609738263836201719361 :=
  MO239499.prime_of_jacobian_certificate (q := 1382708998184496403370814990620474508218725914079)
    (by decide +kernel) p1382708998184496403370814990620474508218725914079 (by decide +kernel)
    0 78799258063454503234621699776444812724008673420577791427682411805533206835810
    98590367399732824959590432673187018034883674982861872067575573930576120716196 50432255749115619946205765598430226076794573209270838783864252599302166337813 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1249639086289824503751203464656189152803003571502993667339756185201046091361824647 : Nat.Prime 1249639086289824503751203464656189152803003571502993667339756185201046091361824647 :=
  MO239499.prime_of_jacobian_certificate (q := 106907270621081743840465691218768855573869682091156215173609738263836201719361)
    (by decide +kernel) p106907270621081743840465691218768855573869682091156215173609738263836201719361 (by decide +kernel)
    0 1118749288571618568696250678188321752077544753576445846624920738659676172873163185
    888193102022947504192963738771404623160457565981507918791618746732632481305617400 310885953902540561567279973274783324255598089308919287295882182669042038090075961 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p40465596305084469370962264441989545341701079408658521295806293011578114190827180996095868151215627308131 : Nat.Prime 40465596305084469370962264441989545341701079408658521295806293011578114190827180996095868151215627308131 :=
  MO239499.prime_of_jacobian_certificate (q := 1249639086289824503751203464656189152803003571502993667339756185201046091361824647)
    (by decide +kernel) p1249639086289824503751203464656189152803003571502993667339756185201046091361824647 (by decide +kernel)
    0 967020567072317270118923978003614504654745223877898157511357443354518344953653362656076962203481183256
    30465680525249180829184291280735116726718539099485444634597793120471043814238414835490152375972702563337 13121179222533089062604985904946038876270185053767224056216305405233339852797636607322454873929440329537 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11992445083366841263853511309582497861324338254426994421101967769084056906324675803811345475383701111367481881923687 : Nat.Prime 11992445083366841263853511309582497861324338254426994421101967769084056906324675803811345475383701111367481881923687 :=
  MO239499.prime_of_jacobian_certificate (q := 40465596305084469370962264441989545341701079408658521295806293011578114190827180996095868151215627308131)
    (by decide +kernel) p40465596305084469370962264441989545341701079408658521295806293011578114190827180996095868151215627308131 (by decide +kernel)
    0 5436002544840527802682011343127279457703435958756643010676032354824502396100532668896657342546270611197373327964704
    8425348623894148494084984273823970536383983518573823550197171577245315047540908527809266619278869792420180045504820 2110374645828005531225423097518618296055835539622348385503966698159313788684402191999373521537100109625008646675130 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p321121017971977122733498188423826662991439422059322154208578570130342447247903638514828014633796247316493452943465063056653400227173424911086860029 : Nat.Prime 321121017971977122733498188423826662991439422059322154208578570130342447247903638514828014633796247316493452943465063056653400227173424911086860029 :=
  MO239499.prime_of_jacobian_certificate (q := 11992445083366841263853511309582497861324338254426994421101967769084056906324675803811345475383701111367481881923687)
    (by decide +kernel) p11992445083366841263853511309582497861324338254426994421101967769084056906324675803811345475383701111367481881923687 (by decide +kernel)
    0 228130233157909346780163390985420218483760851108296816732954391643603287437943478224656663026717138399307957274238887035354641387493433145380866546
    194101755343688230365575401691275348019281784608826894082664928365974950094682766617360159893027758565577520460329302567821207917385873095699471226 203064991635702275309951135304589744715783168099381816475463140719112536184268219217376919571323480517857739221246098857641318688196342672058875628 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1655253610448532996613317097031341155322303559341202569305081183379564482008470748262423452589228940248501219033267212748031643378403914018869082909929289 : Nat.Prime 1655253610448532996613317097031341155322303559341202569305081183379564482008470748262423452589228940248501219033267212748031643378403914018869082909929289 :=
  MO239499.prime_of_jacobian_certificate (q := 321121017971977122733498188423826662991439422059322154208578570130342447247903638514828014633796247316493452943465063056653400227173424911086860029)
    (by decide +kernel) p321121017971977122733498188423826662991439422059322154208578570130342447247903638514828014633796247316493452943465063056653400227173424911086860029 (by decide +kernel)
    303443864679693077335286812398668691259702285863390447997220878046389768551388631494217237784951208534677001329471890031134976206621246812086305683518175 0
    193944353860194587329805144544545321504809360123071627862914702397872193290210208075269621885230789631762093193560587334770088713597520543577100637572505 678883840587987086284486558909558845519697952141831673676664334469358907200996625988352722392987680331095349968130085135819883486963986831994503340272438 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p458115984504049891590487481155877503936090677818732117989153486357144060339205512862030608942832029226891586166230574131955954027834290422791237231927024727757710325969642902734134270773276851592707 : Nat.Prime 458115984504049891590487481155877503936090677818732117989153486357144060339205512862030608942832029226891586166230574131955954027834290422791237231927024727757710325969642902734134270773276851592707 :=
  MO239499.prime_of_jacobian_certificate (q := 1655253610448532996613317097031341155322303559341202569305081183379564482008470748262423452589228940248501219033267212748031643378403914018869082909929289)
    (by decide +kernel) p1655253610448532996613317097031341155322303559341202569305081183379564482008470748262423452589228940248501219033267212748031643378403914018869082909929289 (by decide +kernel)
    242600184748081237133295967561282308455016799534126759492908906641113179562923803321016735469070675705277795743899352065464377270658362932914194910315458624487490205034599732108197279303461135184880 209539532943125934727021201644403833274979458754271301441658817166451821930262680997368770333136021745826240747087996830512728173603995151823271884224802352623606290482498533967849817256827972521318
    224989859896472207387488451776364433102540523706087497885388100263770921953308778478270748143914126104592175062635387115522633224029273948129596574804680003497197490147604204189463076406023616240928 351860080516202475396069567661121814783363477821365117782476286480953630941866824021904018744217661203684011873524844611161558372083565575675590058731526523213610349447285040078070393177367698867010 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p7923990068293478461748163451392101282302337882715953654752404150898868301817125103799022752851719961889704093086248166849450436982561864078245012893942060447957276621396576609480337779869228179600553485049740951 : Nat.Prime 7923990068293478461748163451392101282302337882715953654752404150898868301817125103799022752851719961889704093086248166849450436982561864078245012893942060447957276621396576609480337779869228179600553485049740951 :=
  MO239499.prime_of_jacobian_certificate (q := 458115984504049891590487481155877503936090677818732117989153486357144060339205512862030608942832029226891586166230574131955954027834290422791237231927024727757710325969642902734134270773276851592707)
    (by decide +kernel) p458115984504049891590487481155877503936090677818732117989153486357144060339205512862030608942832029226891586166230574131955954027834290422791237231927024727757710325969642902734134270773276851592707 (by decide +kernel)
    0 2237092835608810918978954557850647116916933983200189952423075458395964835573208960725714302488495547935908292081720876981336653119448273062901308482995573794208682583402796286456961906755928943001009362896899715
    6660431837834530328227281087552651169060140877070554980418300439195705614930476016588912386364030325693143713787473387821259356589790642217487568183808678998020213620277549711454208392756771751193947441159754989 4971224711665365951139901580121683381255010993519170288033184318049026129321741045002883442981639723368285030358543887750700556197593200433154575827151988987103866432589202336696955489771256882812954932663441798 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2335580224649366189643347680970919068756049486254761907830961618669139634223993990094554358357538755327066504896275981719741996639670267599505090405061344254268533978943018288369490637308754964186415235699246623009887 : Nat.Prime 2335580224649366189643347680970919068756049486254761907830961618669139634223993990094554358357538755327066504896275981719741996639670267599505090405061344254268533978943018288369490637308754964186415235699246623009887 :=
  MO239499.prime_of_jacobian_certificate (q := 7923990068293478461748163451392101282302337882715953654752404150898868301817125103799022752851719961889704093086248166849450436982561864078245012893942060447957276621396576609480337779869228179600553485049740951)
    (by decide +kernel) p7923990068293478461748163451392101282302337882715953654752404150898868301817125103799022752851719961889704093086248166849450436982561864078245012893942060447957276621396576609480337779869228179600553485049740951 (by decide +kernel)
    0 2066690332655461739922960444522233320340196560404320401960845406348991630719741869930134080827401794596301921930019460193865793394322048486966935594652679119183340466466734366433650584054531322507399203355413576144429
    2045317933783851177816378745924797166738153003135208867770310380252794033284257534720626668764012138713606110218868487181685633117818425484054631542121779935419613510413958176007634369820774554996332454242115155299314 702972984913983806568512464425782678864118592890273105802482108761926325591528023473592024110403829584532486180322821786589658703389799483192510684804888285494159917329033408523775304437645032358479159105293899868525 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p296345425644185530240516883804633124200973826964462955151315903061596444209243029445167340651479589892164179341839843253379597093532725267771548037492418401041226619200336719841414980123576243731841405723624998825653807419 : Nat.Prime 296345425644185530240516883804633124200973826964462955151315903061596444209243029445167340651479589892164179341839843253379597093532725267771548037492418401041226619200336719841414980123576243731841405723624998825653807419 :=
  MO239499.prime_of_jacobian_certificate (q := 2335580224649366189643347680970919068756049486254761907830961618669139634223993990094554358357538755327066504896275981719741996639670267599505090405061344254268533978943018288369490637308754964186415235699246623009887)
    (by decide +kernel) p2335580224649366189643347680970919068756049486254761907830961618669139634223993990094554358357538755327066504896275981719741996639670267599505090405061344254268533978943018288369490637308754964186415235699246623009887 (by decide +kernel)
    0 85442597156599737157652907234248358288714096376332223295359270251272860609496679793529569204900982873068341550747692555798404453479637288240511407671565212939247625614485492258214470290491768175956152501213765855486252889
    207293851280916018116279345332330264374669743588858612459702180751304106104715249842552949472935446962088227731746442282721666736145612217121145847866026446130302264321073098053602503715953957485640294961820518298089655611 134229798456564057703339127636430334472389345375497847689792337549773037964122109425337587884622655266985670208116651031150429678147166143811040181369084783663606846011524482540625935239871022400163494225177946930278962300 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901248979466226853245815217046957212499607010002015784530063565206910963872422889568713011119725215692876874969964487572769 : Nat.Prime 1234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901248979466226853245815217046957212499607010002015784530063565206910963872422889568713011119725215692876874969964487572769 :=
  MO239499.prime_of_jacobian_certificate (q := 296345425644185530240516883804633124200973826964462955151315903061596444209243029445167340651479589892164179341839843253379597093532725267771548037492418401041226619200336719841414980123576243731841405723624998825653807419)
    (by decide +kernel) p296345425644185530240516883804633124200973826964462955151315903061596444209243029445167340651479589892164179341839843253379597093532725267771548037492418401041226619200336719841414980123576243731841405723624998825653807419 (by decide +kernel)
    0 964563210949279376164524614137107489854895429445707688538603873090833108470007781700645866820539117652762948619503101517300852229376062764231457250898371880970582383935969449786842612339562859777958304453575194364006072703834060505934595
    954338531436220793747386020086100305074163159559051970394044966126389623117071560990150450474326351769467482139827645865323708695154471833783753723865149289816494747681797449709671556540270907420202701190043551919482704315986007818187379 1107088371855679848473331120364820087592170773000005467468116395730803181776610921561013177964822059970262850479707148615619947535322957980057740157325368725109953084939784707331559021864924591042200870158287204908682126962581934733088859 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 1234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901248979466226853245815217046957212499607010002015784530063565206910963872422889568713011119725215692876874969964487572769)
    (by decide +kernel) p1234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901234567901248979466226853245815217046957212499607010002015784530063565206910963872422889568713011119725215692876874969964487572769 (by decide +kernel)
    0 4361717154062803938288106644429954905740773750580064869005216939305364056880202921330588735731521457528601779873580061929540066815139661548597871035789796204076006921816825059558535226180539514085821904332875349649201199086365021539804888
    8007574438303575068236694679952458001036133153147524604865163570362706082823167286152258917371155964442735766056534013473016550686590084591338348956431473772748049291254636859440385014139534153591912082697378341414868712044806862350466967 1897134403450671006958725129381150673650602092530376165826298964289877893143883138126850691698304333979698756135109201242796265280027205779727135915572191570362140037060976007444370229126799514899819717433408155379244418617165414010553290 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p675769697 : Nat.Prime 675769697 :=
  A241100B.certify 3 (A241100B.factor 5 p2 (A241100B.factor 1 p7 (A241100B.factor 1 p151 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p31 : Nat.Prime 31 := A241100P.small_sound 31 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p14221561 : Nat.Prime 14221561 :=
  A241100B.certify 11 (A241100B.factor 3 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p5 (A241100B.factor 1 p31 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p127 : Nat.Prime 127 := A241100P.small_sound 127 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11699 : Nat.Prime 11699 := A241100P.small_sound 11699 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p919 : Nat.Prime 919 := A241100P.small_sound 919 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p7491689 : Nat.Prime 7491689 :=
  A241100B.certify 3 (A241100B.factor 3 p2 (A241100B.factor 1 p919 A241100B.noFactors)) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p14983379 : Nat.Prime 14983379 :=
  A241100B.certify 2 (A241100B.factor 1 p2 (A241100B.factor 1 p7491689 A241100B.noFactors)) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p9784474566726299247590088275488381 : Nat.Prime 9784474566726299247590088275488381 :=
  A241100B.certify 6 (A241100B.factor 2 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p5 (A241100B.factor 1 p127 (A241100B.factor 1 p11699 (A241100B.factor 1 p14983379 A241100B.noFactors)))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p28943304395958500091202161028290505558010129 : Nat.Prime 28943304395958500091202161028290505558010129 :=
  A241100B.certify 3 (A241100B.factor 4 p2 (A241100B.factor 1 p13 (A241100B.factor 1 p14221561 (A241100B.factor 1 p9784474566726299247590088275488381 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p234708096502027723574473880685997000426959849567130957 : Nat.Prime 234708096502027723574473880685997000426959849567130957 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p675769697 (A241100B.factor 1 p28943304395958500091202161028290505558010129 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p337893286383407175744966981800864820173669447783814466249813 : Nat.Prime 337893286383407175744966981800864820173669447783814466249813 :=
  MO239499.prime_of_jacobian_certificate (q := 234708096502027723574473880685997000426959849567130957)
    (by decide +kernel) p234708096502027723574473880685997000426959849567130957 (by decide +kernel)
    0 110323256832348895000924245818831333213394303757010865595268
    161090624816004726916633224920660279070126576420358343578688 166323027708433379349838185442413238863640327970748385894331 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p21822472930804806328291127545011440273256446134986817067228766434996429083677116554951 : Nat.Prime 21822472930804806328291127545011440273256446134986817067228766434996429083677116554951 :=
  MO239499.prime_of_jacobian_certificate (q := 337893286383407175744966981800864820173669447783814466249813)
    (by decide +kernel) p337893286383407175744966981800864820173669447783814466249813 (by decide +kernel)
    0 5223471978633575410455169614319360708709675039489043390034223575504037676355619433560
    7044736729693518284607881546382431705574287657914626159191123309215578031128487944471 1850142222846675250991275443552778086202870324113504939466926774582700439464727336110 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p18674384808279835772178177776495634910876744464983258159881128719192807273895993954998862973 : Nat.Prime 18674384808279835772178177776495634910876744464983258159881128719192807273895993954998862973 :=
  MO239499.prime_of_jacobian_certificate (q := 21822472930804806328291127545011440273256446134986817067228766434996429083677116554951)
    (by decide +kernel) p21822472930804806328291127545011440273256446134986817067228766434996429083677116554951 (by decide +kernel)
    0 8851793536488477188441439181244861672866891428648646866234017466908198492898257781351155055
    8721557979872077352234683787409078231167225869263373527930345572497638726507640436078146604 5948231883937531751559456725862086048663580375111682923200746725316625291463781228456063671 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p46574255554548789928822586438259801897460933125463091183231060628786842034822659174454235658503253296783818757 : Nat.Prime 46574255554548789928822586438259801897460933125463091183231060628786842034822659174454235658503253296783818757 :=
  MO239499.prime_of_jacobian_certificate (q := 18674384808279835772178177776495634910876744464983258159881128719192807273895993954998862973)
    (by decide +kernel) p18674384808279835772178177776495634910876744464983258159881128719192807273895993954998862973 (by decide +kernel)
    0 39443925578912206501479340067892512131264823924217453834611767975921713184030853601819294897912767083978064496
    27287107488151264058263780193430446781247707410505806294992365998945553577055913536982962633742579934128165325 32182334902872869817573432551426594511519435458491882412809605510757008492576095481782171953878444740735922685 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p12923098411487316387920189526783262011894177497121620299890315200281409945537541211800522286462112754239244306490243 : Nat.Prime 12923098411487316387920189526783262011894177497121620299890315200281409945537541211800522286462112754239244306490243 :=
  MO239499.prime_of_jacobian_certificate (q := 46574255554548789928822586438259801897460933125463091183231060628786842034822659174454235658503253296783818757)
    (by decide +kernel) p46574255554548789928822586438259801897460933125463091183231060628786842034822659174454235658503253296783818757 (by decide +kernel)
    0 11758120861889126367564121327605931152563637364425943469056897682097465662196837539636999289463508151995959049485232
    4808935098647095738932560493069157400064168440852043604187687130552319593616008117295094968022021430302660862671370 9858464927657446471960178952734805549024037992310444170972500219002383091481207246595511861395640758958924369481606 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p12608205707637800949576825613149472089931456789692187352046279878932629714366569593628276481932441603761255502270862977740573408306834813023936469099 : Nat.Prime 12608205707637800949576825613149472089931456789692187352046279878932629714366569593628276481932441603761255502270862977740573408306834813023936469099 :=
  MO239499.prime_of_jacobian_certificate (q := 12923098411487316387920189526783262011894177497121620299890315200281409945537541211800522286462112754239244306490243)
    (by decide +kernel) p12923098411487316387920189526783262011894177497121620299890315200281409945537541211800522286462112754239244306490243 (by decide +kernel)
    0 1209851440165209397708167459248327430017354254518301791574181391709034638710148706428251252828257479047343639146743819969462275204498761045639634211
    7339498702637178590360899968454704681624329531736053218020828158314896864735568453145782609008455322618596295252216197848255938892302647157836928461 3387899689057818950832840376586765002681483506209250086280284906179155721100753187029433519886257273793936577592467902105890551257665143861618135579 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p4350020460394952973599250089748587290434884043907896255306543292037010216672886958221609411645544750253672727180217003744458198281870964629434318874396469295673202143087563 : Nat.Prime 4350020460394952973599250089748587290434884043907896255306543292037010216672886958221609411645544750253672727180217003744458198281870964629434318874396469295673202143087563 :=
  MO239499.prime_of_jacobian_certificate (q := 12608205707637800949576825613149472089931456789692187352046279878932629714366569593628276481932441603761255502270862977740573408306834813023936469099)
    (by decide +kernel) p12608205707637800949576825613149472089931456789692187352046279878932629714366569593628276481932441603761255502270862977740573408306834813023936469099 (by decide +kernel)
    723211869325454667572240418916328577958023240787174747533929468535779193597524795129752837277544975145683213837665829126849207654198200503562610070073657686286369561846604 827517599966724388518291952632002689763685038804427381796450013564002854558050989331996441191673078259318412529810700345910619342478592779047241381121032982462435281231001
    3190614007088871526050647671635725251448940204070550982437267134445428905925931146395796098216492163092522122727290577163596701366592961528012962973316260680107580276482702 2949547697438131299928085939876277864177610356635334376482882642288581057339294900100037278988763568686692825314728811478164167591574553109934264835867116662180308620504034 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p410974916752531240334551303681629645944439407464268392995540557978917496182548817262338476226344765349297519717290968662706854280067560422331186230319842439154730949878478883753911870574918647147 : Nat.Prime 410974916752531240334551303681629645944439407464268392995540557978917496182548817262338476226344765349297519717290968662706854280067560422331186230319842439154730949878478883753911870574918647147 :=
  MO239499.prime_of_jacobian_certificate (q := 4350020460394952973599250089748587290434884043907896255306543292037010216672886958221609411645544750253672727180217003744458198281870964629434318874396469295673202143087563)
    (by decide +kernel) p4350020460394952973599250089748587290434884043907896255306543292037010216672886958221609411645544750253672727180217003744458198281870964629434318874396469295673202143087563 (by decide +kernel)
    133892888745712841731103477247351469247910014471327315232852998500758650009960897385438661886219282849085742131213807530595554978696674992927827131303466723058242180994350214747450457942070299188 117659428032415876181155993470392022700622786353419699805749328773556755910347698067236636968684991037171316588017387802066972643995051640271489417032522255021491566693764147768924831802408878124
    295220599945658370410243958348530235697959516129826236291563676099020948036839355869444741157649073354523584606332829053816676059658588328924310566409226128228268832976538511941163201472190063595 389764718965593276573411234858431265616475652487227904290849360199607077144345757530055419546252242931794105556069195593181850800229704952641098575412418586532311321255748448832115077441913359221 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p218761404307642401638207793321295051329737851052945326311938369255801709801405005046392131537642050717895890212759803779065033537200342287520379807609993585484593275014314011865057244580543949286117067479405548891 : Nat.Prime 218761404307642401638207793321295051329737851052945326311938369255801709801405005046392131537642050717895890212759803779065033537200342287520379807609993585484593275014314011865057244580543949286117067479405548891 :=
  MO239499.prime_of_jacobian_certificate (q := 410974916752531240334551303681629645944439407464268392995540557978917496182548817262338476226344765349297519717290968662706854280067560422331186230319842439154730949878478883753911870574918647147)
    (by decide +kernel) p410974916752531240334551303681629645944439407464268392995540557978917496182548817262338476226344765349297519717290968662706854280067560422331186230319842439154730949878478883753911870574918647147 (by decide +kernel)
    95817371437759861144072615649477881157871307970450799593834705136678668389321102067858433297620070475429630014800560934125549056623102094249806051911667652708491643143154988814658247492855303327578290794603196671 26141856740563953130338518903623911790729535027519244215120245140879132936007360395376881861154975457962395578196400809294171010902577198470353116563733322846278266607796800493797398586209911734829103377631119888
    34623530659022137469592245436613347510255602481876280406916350247700066597857445022725925023055273206271701416391072822788826123719640179638170098792499728429972894984392886834170473134259495654102098371925146182 48562058405148078313545371386397659632593321544777284467624093248980495817601395504735776050949773078553743325006812753145023560002615257130021786562201105119363039477442761592968510890414272545061421107903007564 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111 :=
  MO239499.prime_of_jacobian_certificate (q := 218761404307642401638207793321295051329737851052945326311938369255801709801405005046392131537642050717895890212759803779065033537200342287520379807609993585484593275014314011865057244580543949286117067479405548891)
    (by decide +kernel) p218761404307642401638207793321295051329737851052945326311938369255801709801405005046392131537642050717895890212759803779065033537200342287520379807609993585484593275014314011865057244580543949286117067479405548891 (by decide +kernel)
    91059207020761265417256742545427912105331600842798177942298363657154749867410068770677371083835311172912710429213970911067088909485390905511677486814719759188435539719024864106855901922015787447535604748338263567793084124822729474347039788 30042189308713049714446618406112786419188634703098249255893223960010071477451822022090218457895318311796878372670510902186735453636231542898434183566043748628416759995370771645767693697155981505681578362979984972223605778969990446703283682
    24676056269677158946506756247305520696211191514980615128834818328115498295712454016858585604751056547749877083810815971256874019863190277741020973245406325884251169596471265552603852435253184373715050590515644066144100804840513232112144909 95840246958934462401966213260491552540490676371906700790609533049379313166682270318501487262228512523002686546597741693133940435885268981994437417159680504029359630947761466207049765437752232925783120329405545084554066797942266984798182959 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p167 : Nat.Prime 167 := A241100P.small_sound 167 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p9361493 : Nat.Prime 9361493 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 1 p7 (A241100B.factor 1 p17 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p173 : Nat.Prime 173 := A241100P.small_sound 173 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1170021491 : Nat.Prime 1170021491 :=
  A241100B.certify 2 (A241100B.factor 1 p2 (A241100B.factor 1 p5 (A241100B.factor 1 p11 (A241100B.factor 1 p173 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p691737369880737528701951085042449209486405165873 : Nat.Prime 691737369880737528701951085042449209486405165873 :=
  A241100B.certify 5 (A241100B.factor 4 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p9361493 (A241100B.factor 1 p1170021491 A241100B.noFactors)))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p29111075474060958157892909462926432532025875000599333 : Nat.Prime 29111075474060958157892909462926432532025875000599333 :=
  A241100B.certify 13 (A241100B.factor 2 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p7 (A241100B.factor 1 p167 (A241100B.factor 1 p691737369880737528701951085042449209486405165873 A241100B.noFactors))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p53384913106666568750207841532434506220974204267587010175795381844163218490661794683244588116789 : Nat.Prime 53384913106666568750207841532434506220974204267587010175795381844163218490661794683244588116789 :=
  MO239499.prime_of_jacobian_certificate (q := 29111075474060958157892909462926432532025875000599333)
    (by decide +kernel) p29111075474060958157892909462926432532025875000599333 (by decide +kernel)
    0 17119332124529280809242865635871461292791100703920943903099506734117383187526422509525691072513
    14160706510696772623934508537794984612578516631517610450308589525954037750766572613458411537682 50139672174477244918646427160278896989094239988292689921295140456122743987117336434058674740961 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p17538974911345384339966764763533393020861323961815797835420082391278558284197114277928618463829231497477784248656884831 : Nat.Prime 17538974911345384339966764763533393020861323961815797835420082391278558284197114277928618463829231497477784248656884831 :=
  MO239499.prime_of_jacobian_certificate (q := 53384913106666568750207841532434506220974204267587010175795381844163218490661794683244588116789)
    (by decide +kernel) p53384913106666568750207841532434506220974204267587010175795381844163218490661794683244588116789 (by decide +kernel)
    0 14502645030921189125358655599642277719940517584778163152953133229042893508558893358064000669469731447469502394864756522
    7678509642367570189279119575741070820390200087690384244068862886830998851377343919777285463704576012390053234424014213 1509142062719068046830084743070031244274856023806851241983075571452226136652815948623105638531387512609511510509857354 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p23572382280848196552915331842188880220037619404680432290804581650371264375018146318414334299794353527357368492335401332417 : Nat.Prime 23572382280848196552915331842188880220037619404680432290804581650371264375018146318414334299794353527357368492335401332417 :=
  MO239499.prime_of_jacobian_certificate (q := 17538974911345384339966764763533393020861323961815797835420082391278558284197114277928618463829231497477784248656884831)
    (by decide +kernel) p17538974911345384339966764763533393020861323961815797835420082391278558284197114277928618463829231497477784248656884831 (by decide +kernel)
    0 8979048546285396245341897875728039572142224561855887381460228217814180093192438801555724018796549831337467048405724429084
    16877161401654967525455470014939408440977409716945384418689957241848391188312769723088326824833344228458161236306457833085 18451541767315462634236168197645573410160999102937074453006056362693606798293957569393435988811435689998345669934311859622 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3377919599023325077961382197551653396394430608426044149345423112914834434851019630971525191871382598902765451319008344474149754118855798144893 : Nat.Prime 3377919599023325077961382197551653396394430608426044149345423112914834434851019630971525191871382598902765451319008344474149754118855798144893 :=
  MO239499.prime_of_jacobian_certificate (q := 23572382280848196552915331842188880220037619404680432290804581650371264375018146318414334299794353527357368492335401332417)
    (by decide +kernel) p23572382280848196552915331842188880220037619404680432290804581650371264375018146318414334299794353527357368492335401332417 (by decide +kernel)
    0 2003313710213577054861029767832876216208240207635190229660968526470393021945552536691158925992665033303507384268117041578315896066114642290525
    2481672196693942866668898955975690992702391758646238815469547170515576509668270307705068015493252968257905778929088388500721959491744354016056 201241818584494716664254670855039989559612739747473580959107728352375762272121958803367796669496627290119951963445227601673804646288391289541 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p37849297739764162875851286452904127181841921302164870273711268968877469475767067415178974873842148805790852750020054228848034083369268813566689479946205161 : Nat.Prime 37849297739764162875851286452904127181841921302164870273711268968877469475767067415178974873842148805790852750020054228848034083369268813566689479946205161 :=
  MO239499.prime_of_jacobian_certificate (q := 3377919599023325077961382197551653396394430608426044149345423112914834434851019630971525191871382598902765451319008344474149754118855798144893)
    (by decide +kernel) p3377919599023325077961382197551653396394430608426044149345423112914834434851019630971525191871382598902765451319008344474149754118855798144893 (by decide +kernel)
    0 527697081662827371434743333010644877799964949301676349855198766794656658176729635749503794887209563192412350204333762107592988268596664770985623070136494
    9465021226863421017443622797921249801124593178580853331893754143623775204951760907218957716212286968557794225848475113247542541940381034397421461496471105 15458687949807045981239177373237907346136146160351403676237379566196874770453736452496693783757737264564064726066521375578301492989802826563649970952847028 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p113547893219292488627553859358712381545525763906494610821133806906632408427301820482793721057509175539212579413579713533982629598346865879282731210648634517 : Nat.Prime 113547893219292488627553859358712381545525763906494610821133806906632408427301820482793721057509175539212579413579713533982629598346865879282731210648634517 :=
  MO239499.prime_of_jacobian_certificate (q := 37849297739764162875851286452904127181841921302164870273711268968877469475767067415178974873842148805790852750020054228848034083369268813566689479946205161)
    (by decide +kernel) p37849297739764162875851286452904127181841921302164870273711268968877469475767067415178974873842148805790852750020054228848034083369268813566689479946205161 (by decide +kernel)
    0 25021715999472482324383710398608949586514330059577969918224299249419706578618562657227808766807470601560840637191507717298042323651972394125544200175667138
    110889590887318466608334685890033227818648123438288714660542979748205542587694170540798401387455416869280005526720466058806129326438160726995971444747127698 1230379428200259888801400485805859359406093940837781763808157009754934712917904862537653408840989893420179489684476429972774872976066985383370030936082178 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p93109272439819840674594164674144152867331126403325580873329721663438574910387476292979964333266690914548526596984535213876642190230996652836713932892355561877 : Nat.Prime 93109272439819840674594164674144152867331126403325580873329721663438574910387476292979964333266690914548526596984535213876642190230996652836713932892355561877 :=
  MO239499.prime_of_jacobian_certificate (q := 113547893219292488627553859358712381545525763906494610821133806906632408427301820482793721057509175539212579413579713533982629598346865879282731210648634517)
    (by decide +kernel) p113547893219292488627553859358712381545525763906494610821133806906632408427301820482793721057509175539212579413579713533982629598346865879282731210648634517 (by decide +kernel)
    213541432800358358131109943528359879553343196609490606434089258648294674695775890345262513045652969938973831039919155678564218925619813934142884432023459353 0
    59958441164610195261554249068369459174269005683491103401160210519749311432039379984205252226041606122117933547306932840960068067394885783205492068891420603539 23853169866400228591943537868251963321721887202509889536309891217105155524108809622195804873898700148836271818428223421719728939413386141695537249364259238372 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p14734263035784170327232502777189289758796548759947063196461808464074164163844086960019919370145131484991436152218152045627517663566122258378410314583722516210546119 : Nat.Prime 14734263035784170327232502777189289758796548759947063196461808464074164163844086960019919370145131484991436152218152045627517663566122258378410314583722516210546119 :=
  MO239499.prime_of_jacobian_certificate (q := 93109272439819840674594164674144152867331126403325580873329721663438574910387476292979964333266690914548526596984535213876642190230996652836713932892355561877)
    (by decide +kernel) p93109272439819840674594164674144152867331126403325580873329721663438574910387476292979964333266690914548526596984535213876642190230996652836713932892355561877 (by decide +kernel)
    4844271834886415979101759042168848198635058851262952505900013423677164294722072872283324730145812140453709252262557103137774754217825822653785087877160837419876065 13571359729173736646241609409952293115881942406892264542872253305865107347428534326935670424663222084032854096190749064347440215652025328984023000436879447927104218
    11906548722988657103150230770385591874249184518915910385287349904792712566666550660838090607545176093932634813691562794565293643546509881082438335982106625635726321 10170417007645599793781527646422829590174922210712006794464316196610980999928232604358067173181773428550234585839464903705355640705663145312610808747743637078468612 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1729421244236941037976109433498880578881152960653566020443879426771950442256736955915288973141301692852805592882241995333635846917770883251109179256723200677704123787709839745253535721241833 : Nat.Prime 1729421244236941037976109433498880578881152960653566020443879426771950442256736955915288973141301692852805592882241995333635846917770883251109179256723200677704123787709839745253535721241833 :=
  MO239499.prime_of_jacobian_certificate (q := 14734263035784170327232502777189289758796548759947063196461808464074164163844086960019919370145131484991436152218152045627517663566122258378410314583722516210546119)
    (by decide +kernel) p14734263035784170327232502777189289758796548759947063196461808464074164163844086960019919370145131484991436152218152045627517663566122258378410314583722516210546119 (by decide +kernel)
    1359344780517242284190740824905114884724283154154048607663199277992527133641343899683132127356423965778425035656107888848593580211178738541856530255296357000418274192105555248921940231156354 700748385086393717042480114509740862927000158448327292311527639190433474623678948863086063783466929221068901169732011126342673499670065444146333959514256163194346963878068025642342842896428
    1607834857294195362628214064983129279014115730329618401548193941329940688518295462274706889787684482282178632977264642175813075118189057134259182565628724751737167452041438600593201080776016 1040031049225481741533035423146282559734575467957612179170284093628135830901254706374782543344962987810247709924789138608211281006744271972067503894579288487918007490235057163809509003320794 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1729421244236941037976109433498880578881152960653566020443879426771950442256736955915288973141302176085939075769010125500654974161724600217019815315400812671092496033080227187721490333061438829 : Nat.Prime 1729421244236941037976109433498880578881152960653566020443879426771950442256736955915288973141302176085939075769010125500654974161724600217019815315400812671092496033080227187721490333061438829 :=
  MO239499.prime_of_jacobian_certificate (q := 1729421244236941037976109433498880578881152960653566020443879426771950442256736955915288973141301692852805592882241995333635846917770883251109179256723200677704123787709839745253535721241833)
    (by decide +kernel) p1729421244236941037976109433498880578881152960653566020443879426771950442256736955915288973141301692852805592882241995333635846917770883251109179256723200677704123787709839745253535721241833 (by decide +kernel)
    1194239310375949914514910975159145415568561420248522716885687928860261854949016541072656387598513357686561996701262751238064328288349577006068761220446548523816703312453363221100148161620853408 0
    871506120418388387423385515626914462966030891093572786262462520284067308210984366486869857710490962154591281798851212185197279857449571680926166268543171959310934411240003597357799684883695883 1385939495915793826501949879683977729711022453369716403061815089603554287440990430336386103151074897243733307643494023565786614638979157655875328727003997772508142720091939423752744605855932486 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p19445612470200165031003374470261413228939683889588696333870980274623810772734750332311509214000801600242800031846392073913038175260385865520538851091126431668944737962494445413064254562959868133979 : Nat.Prime 19445612470200165031003374470261413228939683889588696333870980274623810772734750332311509214000801600242800031846392073913038175260385865520538851091126431668944737962494445413064254562959868133979 :=
  MO239499.prime_of_jacobian_certificate (q := 1729421244236941037976109433498880578881152960653566020443879426771950442256736955915288973141302176085939075769010125500654974161724600217019815315400812671092496033080227187721490333061438829)
    (by decide +kernel) p1729421244236941037976109433498880578881152960653566020443879426771950442256736955915288973141302176085939075769010125500654974161724600217019815315400812671092496033080227187721490333061438829 (by decide +kernel)
    0 17425418278541395018696082772814548102928153732963624815786095302206464588667802300600109388409433044744078720028156970104442791148808951725957386489545065325826694254089549921956159577118676057692
    14521733825547211380731809025678108072143189569824395386096270723118114748930889053606888750074607914883656684284349122591025301114672010648541432474189623101235238328411703906648960725831233896832 816305476909345487784960830311919884178501821006563607097032520731299158655149010094924681574428934433166350242574157422834841177938981891979430229334836122704276683779667312192827116765798646141 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p364912396710832376138143000620533747325983404176507999307370706153614409703742686847089990362059386666784888722672889053363969645219286653814614137383138331105642397092741560159449655199075509660607013627 : Nat.Prime 364912396710832376138143000620533747325983404176507999307370706153614409703742686847089990362059386666784888722672889053363969645219286653814614137383138331105642397092741560159449655199075509660607013627 :=
  MO239499.prime_of_jacobian_certificate (q := 19445612470200165031003374470261413228939683889588696333870980274623810772734750332311509214000801600242800031846392073913038175260385865520538851091126431668944737962494445413064254562959868133979)
    (by decide +kernel) p19445612470200165031003374470261413228939683889588696333870980274623810772734750332311509214000801600242800031846392073913038175260385865520538851091126431668944737962494445413064254562959868133979 (by decide +kernel)
    0 181331712681356539737134893575241747703506498725632217635282526187590558658597645660303723766278646610316815045838400977915860066787320878881010903132992413340112725956620012446343063253007652701968689598
    192565699046601080180062692311865134208190067751387418743844092935593027256597277478207910195668479579845497666686751261209218907396515221865969681757683814446126069008430917439519047179967588039124966528 287803534484181688695079363084900079129806546049762500741958424449152120022846269074962853027506080174309096501165379332929345535721430761625524927837815312233655109271149307481012571044852320484977271863 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p8575171916275054356052202374782473936367235413098252763927006946887111656052400290866997364451581056551634874441317756882645898321263484495807388407098528820498987212899845140021880908714416486180943225033566258419 : Nat.Prime 8575171916275054356052202374782473936367235413098252763927006946887111656052400290866997364451581056551634874441317756882645898321263484495807388407098528820498987212899845140021880908714416486180943225033566258419 :=
  MO239499.prime_of_jacobian_certificate (q := 364912396710832376138143000620533747325983404176507999307370706153614409703742686847089990362059386666784888722672889053363969645219286653814614137383138331105642397092741560159449655199075509660607013627)
    (by decide +kernel) p364912396710832376138143000620533747325983404176507999307370706153614409703742686847089990362059386666784888722672889053363969645219286653814614137383138331105642397092741560159449655199075509660607013627 (by decide +kernel)
    0 6367539261150445263376399213514348852192968360567091611764856912394579596373958951439356963433553143817268985985613543801355026101277734053310847971252816023998085707519849598766090543004694356686331194374710114040
    8181105047321429417826565859748915639818654278670206673905217694980156049056592251982405216691184150955788044510769066930684503997946488724018377186608520356997022589077210023670038681764648060071650610027009828483 5178853434598695151575488372429178539214387158201902391205757397852505184219275734160076095301754817866133377849033856900932832429812857387135909548185620084772459498522088252956527445050934532055543714148546087638 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p102902062995300652272626428497389687236406824957179033167124083362645339872628803490403968373418972678619618582492327942006761820544927816805565893463978709335353447147211184958380675839195561544412126537961197727579 : Nat.Prime 102902062995300652272626428497389687236406824957179033167124083362645339872628803490403968373418972678619618582492327942006761820544927816805565893463978709335353447147211184958380675839195561544412126537961197727579 :=
  MO239499.prime_of_jacobian_certificate (q := 8575171916275054356052202374782473936367235413098252763927006946887111656052400290866997364451581056551634874441317756882645898321263484495807388407098528820498987212899845140021880908714416486180943225033566258419)
    (by decide +kernel) p8575171916275054356052202374782473936367235413098252763927006946887111656052400290866997364451581056551634874441317756882645898321263484495807388407098528820498987212899845140021880908714416486180943225033566258419 (by decide +kernel)
    0 4126055177288699467807790520128625946466294808934830399918145555760817036088458430338610188545368831766895578278689549485493365327493466590302856581629510076510251935708637377165642378024301755310267862215248565045
    72318790687044891928746373392404886514233005526724536283960647660971964473094197240723374607054292066642515468759927662410536822829790698151514394867428278253058828794375273244087665893638324653266816066557852312807 62985394246527254295364378132338386815984564764580229184231005639760348103455635192833032827928053956320199508610470556739000714448503576564187102214600054890151999439711745026302565933206680497328892945951333217062 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p527750620520045600990398712415279069849055354546310434854201105495414912599215292968326630073734309188683400616938782918435140441124528295199755758760274729455371222123557652782455265194765975893462487764527848660019369691 : Nat.Prime 527750620520045600990398712415279069849055354546310434854201105495414912599215292968326630073734309188683400616938782918435140441124528295199755758760274729455371222123557652782455265194765975893462487764527848660019369691 :=
  MO239499.prime_of_jacobian_certificate (q := 102902062995300652272626428497389687236406824957179033167124083362645339872628803490403968373418972678619618582492327942006761820544927816805565893463978709335353447147211184958380675839195561544412126537961197727579)
    (by decide +kernel) p102902062995300652272626428497389687236406824957179033167124083362645339872628803490403968373418972678619618582492327942006761820544927816805565893463978709335353447147211184958380675839195561544412126537961197727579 (by decide +kernel)
    0 394890684122876492077145849925747461222991741944400462187491776144970457538797184106294378207038909020744254533174650712671843587964846448443684790001176253911913305846416311335658518626824745366304795669127455785633252908
    238481314155277497809647569441728883884271577154745739048933665974413997348474266068466373834224737860096567806601440933387942365596452145189467098867056355275186294149805161230190765329629075996665512438758536584092610619 79172349965375216659651289619688696133578542683227465896442973656576412042323516725807160177579044275496079196705470904923717255116367223328165024478770757460858610741316286698527053178236623551403327289858958056879892655 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 527750620520045600990398712415279069849055354546310434854201105495414912599215292968326630073734309188683400616938782918435140441124528295199755758760274729455371222123557652782455265194765975893462487764527848660019369691)
    (by decide +kernel) p527750620520045600990398712415279069849055354546310434854201105495414912599215292968326630073734309188683400616938782918435140441124528295199755758760274729455371222123557652782455265194765975893462487764527848660019369691 (by decide +kernel)
    1109150383726363108433955547013315327003200478144506953522649320269903908533599049301844055175338368143454246253818349905324518838583360795432959383016361478095785803076594051689620302483629445551895772319837281987933152021726304037487625713 119694228511318900006030956418861022657176313130238733980953763306611850177811591653332119689934308686163892753544930176407782741895972036277555979859485785324969693931084230894598635654364579155074208288698749700127965558553341812173965669
    507466573665508910805918794305776134566724908338130781815003287526525086898874597378390509676610959386889808988773465570049709016350090420275768006842579385651450577914717486355339364474510074931713894139725806260912545012677774400633345253 987955988635451748983777840560084740772059077032274308025254381989959167337612211362923540991771984870005356548229400233716525805677753966631654199884083215352308681927657136238967367032497268307211026574415923421183378006796539033994731480 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p929 : Nat.Prime 929 := A241100P.small_sound 929 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p8539 : Nat.Prime 8539 := A241100P.small_sound 8539 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1471 : Nat.Prime 1471 := A241100P.small_sound 1471 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p6334127 : Nat.Prime 6334127 :=
  A241100B.certify 5 (A241100B.factor 1 p2 (A241100B.factor 1 p1471 A241100B.noFactors)) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p9958006667283798736919389729235074257699295836487 : Nat.Prime 9958006667283798736919389729235074257699295836487 :=
  A241100B.certify 3 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p29 (A241100B.factor 1 p31 (A241100B.factor 1 p929 (A241100B.factor 1 p8539 (A241100B.factor 1 p6334127 A241100B.noFactors))))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p26122450813471309593800960547043768154478437002964440147939324860258841 : Nat.Prime 26122450813471309593800960547043768154478437002964440147939324860258841 :=
  MO239499.prime_of_jacobian_certificate (q := 9958006667283798736919389729235074257699295836487)
    (by decide +kernel) p9958006667283798736919389729235074257699295836487 (by decide +kernel)
    0 4637399149743111349570613332652177941641430486066451220328999245330207
    11391588857818593154422110694656888143758716553485724226616790102183065 24415898608472465641458690854082023105052970234742829196677201271634680 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p942948413202533445562472907703962979804063656419517172734338369170034584545796394740933 : Nat.Prime 942948413202533445562472907703962979804063656419517172734338369170034584545796394740933 :=
  MO239499.prime_of_jacobian_certificate (q := 26122450813471309593800960547043768154478437002964440147939324860258841)
    (by decide +kernel) p26122450813471309593800960547043768154478437002964440147939324860258841 (by decide +kernel)
    0 922739173226229552654156435957122115945646220270374257920891322735921751089009300983983
    718199522180400807467679890299008544526361321347145506544686713761758540023077218428263 195387431397344367611795119914201751247550625707559370410019500571971423850982995085116 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1622749844976339136057220769695584246394125309073775370766508098761098380958633667917788203920439 : Nat.Prime 1622749844976339136057220769695584246394125309073775370766508098761098380958633667917788203920439 :=
  MO239499.prime_of_jacobian_certificate (q := 942948413202533445562472907703962979804063656419517172734338369170034584545796394740933)
    (by decide +kernel) p942948413202533445562472907703962979804063656419517172734338369170034584545796394740933 (by decide +kernel)
    0 52785821028632811032326018580255841825125182178034371580639876732918899494316948197102370288874
    800753602412852344077410029544195133406539265353101204397630602826376751461081459218492287851516 1182108111973707167146800954071144278887167010851675759088520151401782949096956177636539278682154 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1952400563040333003222841604241302051124435471776228387133570754632791104199745957522896386554978885938738550488571272466763 : Nat.Prime 1952400563040333003222841604241302051124435471776228387133570754632791104199745957522896386554978885938738550488571272466763 :=
  MO239499.prime_of_jacobian_certificate (q := 1622749844976339136057220769695584246394125309073775370766508098761098380958633667917788203920439)
    (by decide +kernel) p1622749844976339136057220769695584246394125309073775370766508098761098380958633667917788203920439 (by decide +kernel)
    0 1226718199373554934122028791615571566453941173657277586294496271944323463366643052109420309539295720880421241111100520541423
    199052683669807465070528647434347780682542757661365916419537423003618745880218293264437924698355949141861482651329029182652 1076733653449738409926354389916573516905694901548293554940337207727823179463999878744331402316229047867959703499297472667059 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p42154152052212765361866318583661483251328909541191083645346088094751424290171933592538324943232844666497792176071959961021544305958174243403440495839 : Nat.Prime 42154152052212765361866318583661483251328909541191083645346088094751424290171933592538324943232844666497792176071959961021544305958174243403440495839 :=
  MO239499.prime_of_jacobian_certificate (q := 1952400563040333003222841604241302051124435471776228387133570754632791104199745957522896386554978885938738550488571272466763)
    (by decide +kernel) p1952400563040333003222841604241302051124435471776228387133570754632791104199745957522896386554978885938738550488571272466763 (by decide +kernel)
    0 27560879088873897749174731447097602995698618309718289756590773023198417923416610383961724465538389926032703369649993657284166211194581220991609949700
    22703569864772131578121460089622547110856469731022794044293435818548352177169103751800144295441610013776000859072584596162481803569646635145109221078 32902575157185867855276701088479332364256307814471037561730933855690891456258726982562738598952125353164841641809096113325986057108614535388361740043 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p126462456156638296085598955750984449753986728623573250936038264284254272871204997700908805946752972260719294086497569298439998560381591139929603966969 : Nat.Prime 126462456156638296085598955750984449753986728623573250936038264284254272871204997700908805946752972260719294086497569298439998560381591139929603966969 :=
  MO239499.prime_of_jacobian_certificate (q := 42154152052212765361866318583661483251328909541191083645346088094751424290171933592538324943232844666497792176071959961021544305958174243403440495839)
    (by decide +kernel) p42154152052212765361866318583661483251328909541191083645346088094751424290171933592538324943232844666497792176071959961021544305958174243403440495839 (by decide +kernel)
    0 25704175546051480367611029051489876196552134891422752750575834420201016968116095969812831223849094305927182868111242751816910673412888569998865734693
    46159083739720552982609284407645268850735717996354900630616575737327239147513612744935004304881108263502986629236528031125859427164051078680995743711 13523815465671653882490283606522697366226243316512582844303726287391532395263118132422598867451048656602194677456331823635786180582098828613536895542 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p625769209617097635814288485425643799714182100261976921862255066776114624601418364758865816604844545748915045368026124957360532342612008290289312317681833751458933 : Nat.Prime 625769209617097635814288485425643799714182100261976921862255066776114624601418364758865816604844545748915045368026124957360532342612008290289312317681833751458933 :=
  MO239499.prime_of_jacobian_certificate (q := 126462456156638296085598955750984449753986728623573250936038264284254272871204997700908805946752972260719294086497569298439998560381591139929603966969)
    (by decide +kernel) p126462456156638296085598955750984449753986728623573250936038264284254272871204997700908805946752972260719294086497569298439998560381591139929603966969 (by decide +kernel)
    0 517345389848545334537162208752973588626512202033754386191287806685299076202446011481677893581541707291660841838679959760895296101240339997945837424886483380451694
    307190009304180642415222949120358834734705668169499799797056819170129898016752685485325167502166018420051818347312201768290559698045719271415364960899394885078419 308377845945908950213001567928121536263258660916821256232928322603794309884072653347646733952064091423509931957907439268479639916324784130242000357008014334178265 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p12592501486658325360532979364302790633585218950547423425187718200931513753905747688769910754199446490021840306935819733972983577565072662101345589990315902308665311485689 : Nat.Prime 12592501486658325360532979364302790633585218950547423425187718200931513753905747688769910754199446490021840306935819733972983577565072662101345589990315902308665311485689 :=
  MO239499.prime_of_jacobian_certificate (q := 625769209617097635814288485425643799714182100261976921862255066776114624601418364758865816604844545748915045368026124957360532342612008290289312317681833751458933)
    (by decide +kernel) p625769209617097635814288485425643799714182100261976921862255066776114624601418364758865816604844545748915045368026124957360532342612008290289312317681833751458933 (by decide +kernel)
    0 9018339898541709277314520405520482375497673948554240042444821608018374566740072452140146123733251614074485794849360571047554415476371957942473040597746594677685026420037
    11707349428779086375906210615173172569276613030092574098832814351589705551589381728807143261211643590887689947477614507495120257432027886117482210764379847613147754108327 2514029661248602794942385820857841069637301295020069017477249912851692800599929780566460706889150959067301831846366920790332824467731625920362758587604590751456229901813 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1394466755912539045069165551093261936635430611334225792057117358322177599286033020972780008924587237840249888442659526996392985272342562866340737752327640337756788854266800124730834943007725628737171707930127706972211701661178604706709573 : Nat.Prime 1394466755912539045069165551093261936635430611334225792057117358322177599286033020972780008924587237840249888442659526996392985272342562866340737752327640337756788854266800124730834943007725628737171707930127706972211701661178604706709573 :=
  MO239499.prime_of_jacobian_certificate (q := 12592501486658325360532979364302790633585218950547423425187718200931513753905747688769910754199446490021840306935819733972983577565072662101345589990315902308665311485689)
    (by decide +kernel) p12592501486658325360532979364302790633585218950547423425187718200931513753905747688769910754199446490021840306935819733972983577565072662101345589990315902308665311485689 (by decide +kernel)
    187232674540656251283628610026321337916377877932840366777852524628962344822774262440615863186848086389470808392324705547624019418877470783170343283306458115471231290004079245100144324382951464138756918383715778779741406955829476321944667 0
    1266871323566729986314622984679994113869675672392791135890937494112923851591948741849770383805401733456385168280428875826473661057983338600994384742303574412455488920185856591147107534746950748477187321257112567993755685698210885205908627 85060485088059037233278681848659199572903567741733003621286353918521079085549057343321081057546179304610283456158686612538044277804146916198260457485740074009830307639098343551084755738294395833039750902148324168913003369694776907995368 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111911111111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111911111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 1394466755912539045069165551093261936635430611334225792057117358322177599286033020972780008924587237840249888442659526996392985272342562866340737752327640337756788854266800124730834943007725628737171707930127706972211701661178604706709573)
    (by decide +kernel) p1394466755912539045069165551093261936635430611334225792057117358322177599286033020972780008924587237840249888442659526996392985272342562866340737752327640337756788854266800124730834943007725628737171707930127706972211701661178604706709573 (by decide +kernel)
    1689119619140575528586140487901188353171259980024330668009167420798696061828119579276833894524067427052923581474606124143682108247916499447183742487810313976024807336286326467010180746397119892502085209619884115337005172643692904252433910871 7273007184652827225405409272971063544309040231427697412803956840075564621630469939337511755307240569046316855951642509129149551016536611288920486341089213667024647575409809959922605622228318906821499090541768340100522926381574591316227560920
    4402369983999656762902156282724327841607101642804503348088294265550396422797733121190500757592075371920378261971643040814847856468048268427867206971490652216019516900141167406097476773019531100479762873250991731293651326352769845113778473052 1005372443508364539123698106183166521346194585281429203178428899129912339943097029409396366697063251919357260429092120982099511188167488199452891113877196022914398857095625070845152303072537718417042080569420346960708686053404933361270777890 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p30109 : Nat.Prime 30109 := A241100P.small_sound 30109 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3010901 : Nat.Prime 3010901 :=
  A241100B.certify 3 (A241100B.factor 2 p2 (A241100B.factor 2 p5 (A241100B.factor 1 p30109 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p45741853 : Nat.Prime 45741853 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p13 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p159417230675950023558352768971921059197693000069038607 : Nat.Prime 159417230675950023558352768971921059197693000069038607 :=
  A241100B.certify 3 (A241100B.factor 1 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p11 (A241100B.factor 1 p331 (A241100B.factor 1 p3010901 (A241100B.factor 1 p45741853 A241100B.noFactors)))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p44941364266960424880793026915654202647256609767426895776382249 : Nat.Prime 44941364266960424880793026915654202647256609767426895776382249 :=
  MO239499.prime_of_jacobian_certificate (q := 159417230675950023558352768971921059197693000069038607)
    (by decide +kernel) p159417230675950023558352768971921059197693000069038607 (by decide +kernel)
    0 13876007362535339810092810450913243783725859793466638552376196
    22704638237535392913505960512403773326419871551222995985695282 20006329131756173631210029800473672143731465774247003039191983 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p539296371203525098569516322987810005585160755137815749596572879 : Nat.Prime 539296371203525098569516322987810005585160755137815749596572879 :=
  MO239499.prime_of_jacobian_certificate (q := 44941364266960424880793026915654202647256609767426895776382249)
    (by decide +kernel) p44941364266960424880793026915654202647256609767426895776382249 (by decide +kernel)
    0 365657451163956516487274459987285396191051594616674781516252167
    346190585828503305438666628838743385182428319731481379399361124 447392164862863604011644634037262530265013704478723068349960343 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p447989505960664940433366370283430536961536254226512819944524391748731664370911 : Nat.Prime 447989505960664940433366370283430536961536254226512819944524391748731664370911 :=
  MO239499.prime_of_jacobian_certificate (q := 539296371203525098569516322987810005585160755137815749596572879)
    (by decide +kernel) p539296371203525098569516322987810005585160755137815749596572879 (by decide +kernel)
    0 392295803408123551687196721709254960513033796408911526899538521612515452014866
    178060760446549546544314924735395212308886726399899837124375843373094170335396 175964461853009409550892209436600278547947857502884474919020727345025578367642 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p849798461688880696147099601652563920450930986787569982797670079989972686986407844029 : Nat.Prime 849798461688880696147099601652563920450930986787569982797670079989972686986407844029 :=
  MO239499.prime_of_jacobian_certificate (q := 447989505960664940433366370283430536961536254226512819944524391748731664370911)
    (by decide +kernel) p447989505960664940433366370283430536961536254226512819944524391748731664370911 (by decide +kernel)
    0 297955592054980538476565157042928136702064872610083148397786305587878948276225905899
    506768382672404367327058425735116058357966367248328215875451381174289768680676129705 243753305508320337470165677348809385937753220679559582866517893120253511174820429302 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p114618743125884951279792468498828181066441369871294975616136840704758958684875254789970670205192884422039106795949 : Nat.Prime 114618743125884951279792468498828181066441369871294975616136840704758958684875254789970670205192884422039106795949 :=
  MO239499.prime_of_jacobian_certificate (q := 849798461688880696147099601652563920450930986787569982797670079989972686986407844029)
    (by decide +kernel) p849798461688880696147099601652563920450930986787569982797670079989972686986407844029 (by decide +kernel)
    0 112631851536041284305630583276313880219690178978228115132625964172867406814695219264007093287270740814278472116235
    85051843808688605148635677321130144276643566000556797381667755679143853330917938356920773491254751264796635290064 4022406673045924004851531698847768332152685616827304717711659206300165388907759969458238534536562103659944794810 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p769736267567284874168453736677506005817958191659175578032165988921996112234621580671574703739052960030944600566576172039 : Nat.Prime 769736267567284874168453736677506005817958191659175578032165988921996112234621580671574703739052960030944600566576172039 :=
  MO239499.prime_of_jacobian_certificate (q := 114618743125884951279792468498828181066441369871294975616136840704758958684875254789970670205192884422039106795949)
    (by decide +kernel) p114618743125884951279792468498828181066441369871294975616136840704758958684875254789970670205192884422039106795949 (by decide +kernel)
    0 342055900661675833506637710227525304610748542321018947517535841109399814552943925194493078365125779355220514119807818783
    532985383552722558041857668399221250783598270968326552744109292329642048132892964918566264996799024907339559709430052770 294258249573228888693576735505146725017583051717207717708979328947197399457312130226871144098311924456867187262040141239 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p267172317212765033507259345004474918131213809493509842472434590919350550998487486699038834390575675017804300618155201712109271804211 : Nat.Prime 267172317212765033507259345004474918131213809493509842472434590919350550998487486699038834390575675017804300618155201712109271804211 :=
  MO239499.prime_of_jacobian_certificate (q := 769736267567284874168453736677506005817958191659175578032165988921996112234621580671574703739052960030944600566576172039)
    (by decide +kernel) p769736267567284874168453736677506005817958191659175578032165988921996112234621580671574703739052960030944600566576172039 (by decide +kernel)
    0 64738249161281501748572419467791668808372296654526480674972980174301492558014672753715316966929786901098300049943529116664585163023
    200627159848393454621087772828584052007494298007988868707457195824892659457533006188198912194606087139408173679060161971452403047736 256096291719963192353224102694761367893695229171164751114769682939066581178911525011196748177259169457303929773854398316135852014346 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p4186649278869144970762759348955955668036646169616023595218550172635465178649910971124829695246236383655501225755089600615568452613790592241014150346853 : Nat.Prime 4186649278869144970762759348955955668036646169616023595218550172635465178649910971124829695246236383655501225755089600615568452613790592241014150346853 :=
  MO239499.prime_of_jacobian_certificate (q := 267172317212765033507259345004474918131213809493509842472434590919350550998487486699038834390575675017804300618155201712109271804211)
    (by decide +kernel) p267172317212765033507259345004474918131213809493509842472434590919350550998487486699038834390575675017804300618155201712109271804211 (by decide +kernel)
    0 1062450547511915848463411975123457833683383587712127995957475091518817672178755950700679776761282951250135089120173247552380526394867656738820646647999
    2950249450292913723037638702136631149721162567952383003096294712096255645415865662545791100404639058656352615496006107750092901060347271111765858087519 375083663672543623999652060477305314537378163052322493518095458024866317521665606768875876319773848653006244115844271443399960043845455491489650360779 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1100590549078399699059084940412890581969141581714829898734647687932583721628668540921851576923865079182712683912353454412835853165707598172809782752556145041 : Nat.Prime 1100590549078399699059084940412890581969141581714829898734647687932583721628668540921851576923865079182712683912353454412835853165707598172809782752556145041 :=
  MO239499.prime_of_jacobian_certificate (q := 4186649278869144970762759348955955668036646169616023595218550172635465178649910971124829695246236383655501225755089600615568452613790592241014150346853)
    (by decide +kernel) p4186649278869144970762759348955955668036646169616023595218550172635465178649910971124829695246236383655501225755089600615568452613790592241014150346853 (by decide +kernel)
    0 618654522815306396593077361884059986414396077614639888487105047437762958677249281713667329386151350013387770459795251738111756088135343576793485211340402107
    605499823972974480459112573438453320534538374872718014389206374460686446277834043706201736284781091672352096441797110112372409719723578150088473963931306312 828545624182726912418288107138159910964043321812279956496763256919275525372362618566497738232850955991970179445414141411940136453316626996383741290469830717 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p9151485130493571940158449041233358087905173976768266158118875980224370742433622605103973771809753777448465673692796971122892023307107667729421578634334385697045231367048592685827103357 : Nat.Prime 9151485130493571940158449041233358087905173976768266158118875980224370742433622605103973771809753777448465673692796971122892023307107667729421578634334385697045231367048592685827103357 :=
  MO239499.prime_of_jacobian_certificate (q := 1100590549078399699059084940412890581969141581714829898734647687932583721628668540921851576923865079182712683912353454412835853165707598172809782752556145041)
    (by decide +kernel) p1100590549078399699059084940412890581969141581714829898734647687932583721628668540921851576923865079182712683912353454412835853165707598172809782752556145041 (by decide +kernel)
    3129771318423231523832010701117763923495858001953803058962038915707032969510465803208351006829989221369978700388950213805922890884808516737715575073170915305620608350594489499916990129 264394273534755229030736638922738916157469327393565708004797603888413290813990777738862139060656437103420490150669123023803221551597010448510222125514548796328737464638948824062468887
    8295322346802983797908688110931369571468153694014315195120820380238340282018551908354520080168982316007818395680365674253932191667323649204176767726932590159646208331868628297781846692 6176392411370205069562015137006338225298205489645595063106597803131770769358434733865509469858471754933665829458560320386884263767742591431755783776555394740849876531835538451076133083 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p13139056534848615257922334831733226452494672108764603095224476000688587477639667849789768010459608443076067358300757010354302073306527771337336469997190798081873164498779211396645473145977196201894129132089732587527681952713 : Nat.Prime 13139056534848615257922334831733226452494672108764603095224476000688587477639667849789768010459608443076067358300757010354302073306527771337336469997190798081873164498779211396645473145977196201894129132089732587527681952713 :=
  MO239499.prime_of_jacobian_certificate (q := 9151485130493571940158449041233358087905173976768266158118875980224370742433622605103973771809753777448465673692796971122892023307107667729421578634334385697045231367048592685827103357)
    (by decide +kernel) p9151485130493571940158449041233358087905173976768266158118875980224370742433622605103973771809753777448465673692796971122892023307107667729421578634334385697045231367048592685827103357 (by decide +kernel)
    10193150332692824247786775160730839751955154303026834653623685695046089723309629519965510991481005962089604407932273801798957062976703381188347368527531031109029936914349821033758035003385378887403320531530714894669172715206 0
    5120243893638692482824987920028388213594116341925263866588979442375675755075911046172178971049027165966154835850985133884374986408678420477588024463902344809117755196478372278644521889007909716625961832659387840056125098278 1049834473776077855422631810384326442242656283026428372077231317403551153540508617499203239125506457658020440748657627606192440539812359094921911241268289210220470607867216922225997449353281384403153440082003211950797099649 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111 : Nat.Prime 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 13139056534848615257922334831733226452494672108764603095224476000688587477639667849789768010459608443076067358300757010354302073306527771337336469997190798081873164498779211396645473145977196201894129132089732587527681952713)
    (by decide +kernel) p13139056534848615257922334831733226452494672108764603095224476000688587477639667849789768010459608443076067358300757010354302073306527771337336469997190798081873164498779211396645473145977196201894129132089732587527681952713 (by decide +kernel)
    0 30364647296022974654591563106642052921988038791860673589062522418607432033365619571941134573406585314684527324580200815073262754003740007263568842918413581426064025213492734861125425073969929477930448328866217972040611050077851102193779800996
    53277517322492384823785463857956985120233490082692413421523937363654114686547466877822226136334076247138143568276114869558199615128824499430719737505826766528358625223927657090969220222090796860962771824110891261188524133897476708323367077879 17634830615531318249978306867649938665668750699416311851694285366797900792736633427538494155155553381296348891846435501335341374127735362467201252497332972212516120866340322287936521113080347208005027483772541098604293066505683395657325114190 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p79 : Nat.Prime 79 := A241100P.small_sound 79 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p733 : Nat.Prime 733 := A241100P.small_sound 733 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1381 : Nat.Prime 1381 := A241100P.small_sound 1381 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11057 : Nat.Prime 11057 := A241100P.small_sound 11057 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3139651 : Nat.Prime 3139651 :=
  A241100B.certify 3 (A241100B.factor 1 p2 (A241100B.factor 2 p3 (A241100B.factor 2 p5 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3782697224844436680576461276426509315925595883 : Nat.Prime 3782697224844436680576461276426509315925595883 :=
  A241100B.certify 2 (A241100B.factor 1 p2 (A241100B.factor 2 p3 (A241100B.factor 1 p19 (A241100B.factor 1 p79 (A241100B.factor 1 p733 (A241100B.factor 1 p1381 (A241100B.factor 1 p11057 (A241100B.factor 1 p3139651 A241100B.noFactors)))))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3012480901948211213399385044826703800437546639102463166862447773329783375287093427133 : Nat.Prime 3012480901948211213399385044826703800437546639102463166862447773329783375287093427133 :=
  MO239499.prime_of_jacobian_certificate (q := 3782697224844436680576461276426509315925595883)
    (by decide +kernel) p3782697224844436680576461276426509315925595883 (by decide +kernel)
    0 2261679668405388410054407814271463953849647331734473661692855550911606314911608649923
    2740128092479927920337318910616990641121015795586154100041635649212357214523770236394 1784324279097487779378878062474658759978039618735545871845186950660503160856218941511 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3614977082337853456079262053792044560525055925358838714936952825514412947753570933796321 : Nat.Prime 3614977082337853456079262053792044560525055925358838714936952825514412947753570933796321 :=
  MO239499.prime_of_jacobian_certificate (q := 3012480901948211213399385044826703800437546639102463166862447773329783375287093427133)
    (by decide +kernel) p3012480901948211213399385044826703800437546639102463166862447773329783375287093427133 (by decide +kernel)
    0 1704874843194188374992432361456589822786027735034424477390280218371154008596687833134175
    3559152026154132107897971820983492106539077133895005482545364000288765171400024192385796 3157942679911796012586726871245796055835716370038807810986487636075216005696557641147297 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p945060535922998981785944385183404456536246141498280023833321128325181247841862110096984232516528183 : Nat.Prime 945060535922998981785944385183404456536246141498280023833321128325181247841862110096984232516528183 :=
  MO239499.prime_of_jacobian_certificate (q := 3614977082337853456079262053792044560525055925358838714936952825514412947753570933796321)
    (by decide +kernel) p3614977082337853456079262053792044560525055925358838714936952825514412947753570933796321 (by decide +kernel)
    0 725381318484660776696229893906964618548511050688723510444969007798684454362151379868680355293545737
    742809220931988025352478186767961382393066829418769150792322816920821131267885939987349294538725278 362780500211834878720542355905437071285975481732572012425828251299605655374154597482358689726532162 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p70147620771664063947161350730296663490809167869399773870271869155462300511520473534283790537014534103995542778736329203 : Nat.Prime 70147620771664063947161350730296663490809167869399773870271869155462300511520473534283790537014534103995542778736329203 :=
  MO239499.prime_of_jacobian_certificate (q := 945060535922998981785944385183404456536246141498280023833321128325181247841862110096984232516528183)
    (by decide +kernel) p945060535922998981785944385183404456536246141498280023833321128325181247841862110096984232516528183 (by decide +kernel)
    0 12451185735494066844309838904041004013298738178987421164488253969967949314139964150135349094807993111227480407176507271
    3620615413034262042166264517620236350078182141163315877399085193774371594042350779621694298946289759397075017354219407 65539341224479626815590439293411940864360805803483198585655932067401947158842201699783730461919542364100250248779090097 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3775961968403267478742703127545590118527414572171675070108994913187500857085134857130060204788517747876581575779508134143298257 : Nat.Prime 3775961968403267478742703127545590118527414572171675070108994913187500857085134857130060204788517747876581575779508134143298257 :=
  MO239499.prime_of_jacobian_certificate (q := 70147620771664063947161350730296663490809167869399773870271869155462300511520473534283790537014534103995542778736329203)
    (by decide +kernel) p70147620771664063947161350730296663490809167869399773870271869155462300511520473534283790537014534103995542778736329203 (by decide +kernel)
    0 703209001080541097770279949958191970474371317929162720030470270880579233347475667511851619735294322153613074539964890216856436
    2240119133410627000785301689729113544977838749439331030324079510841267919599900523330095136807044189668490795207462941506854355 513088128941486208375901718748127881638368068962885473103757876915950372500500058617379050535287632503581253958543149223530131 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p55861932643816030568793285200191304183065832029112592825327820643934255661191782921278964652021456592805142708645480280586121723474093692161627898919618627710124277 : Nat.Prime 55861932643816030568793285200191304183065832029112592825327820643934255661191782921278964652021456592805142708645480280586121723474093692161627898919618627710124277 :=
  MO239499.prime_of_jacobian_certificate (q := 3775961968403267478742703127545590118527414572171675070108994913187500857085134857130060204788517747876581575779508134143298257)
    (by decide +kernel) p3775961968403267478742703127545590118527414572171675070108994913187500857085134857130060204788517747876581575779508134143298257 (by decide +kernel)
    0 49766405149045912217048517724023709733177989886836282821537394467713319149139280971410149713695434955589450438955015372578990287023342947301948632853556716994781443
    23401317724994971812054969732713654269579104934852185305983153321341033241532284365479683350883109250171626586488873818758234143350482290296988778081638485896627035 15731044172284887640898666756747763321959937591081965627658554304868769701071662914769245739579646461767680507487187994090490164165444164620951085911168596817961092 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p672293755674732885728715951992082427677436953649020871425820400533393858972565557320376682910982516012275908901662482511924120096375219327553017008733876506385234604653884351 : Nat.Prime 672293755674732885728715951992082427677436953649020871425820400533393858972565557320376682910982516012275908901662482511924120096375219327553017008733876506385234604653884351 :=
  MO239499.prime_of_jacobian_certificate (q := 55861932643816030568793285200191304183065832029112592825327820643934255661191782921278964652021456592805142708645480280586121723474093692161627898919618627710124277)
    (by decide +kernel) p55861932643816030568793285200191304183065832029112592825327820643934255661191782921278964652021456592805142708645480280586121723474093692161627898919618627710124277 (by decide +kernel)
    0 195580491399885508549589625231864480116414147372748734470899388388052632840627849300467246338048042880477572998394828802980896347357737776538482864573657425305908495657809540
    84968121694065480905855711626809027687273929459899762120768344764238565790037257763308797758322287464695934371384210587837303305010884363539403207588784704861103506312126441 113534722698406537594000604820185305508119438418343277453894937820711970256710515371947998361287819167476328087792455511604665596081560942582739531843510471878055398778392859 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p42354506607508171800909104975501192943678528079888314899826685233603813115271630111183724488216496307017361577215425456059315025738228974692439329288973523171817866535849119979 : Nat.Prime 42354506607508171800909104975501192943678528079888314899826685233603813115271630111183724488216496307017361577215425456059315025738228974692439329288973523171817866535849119979 :=
  MO239499.prime_of_jacobian_certificate (q := 672293755674732885728715951992082427677436953649020871425820400533393858972565557320376682910982516012275908901662482511924120096375219327553017008733876506385234604653884351)
    (by decide +kernel) p672293755674732885728715951992082427677436953649020871425820400533393858972565557320376682910982516012275908901662482511924120096375219327553017008733876506385234604653884351 (by decide +kernel)
    0 14927574694181641641778614985395522203243066392065737084556023826116628472412339331049121838490195634838653243432831753047467099559130242937450638281776054496159035116207502193
    5483384424869209941870047656585687145641802037571627955704467115844021933207136456434870695719202101628892727856067107408114861152062872169137282832773506717854638837383769356 41389664040500662423893874269178051126228196268054386941480002116500856254410847540950636138637273296735120803012524928379432961301672440228379782207481549550382128779177871915 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p10334499612231993919421821614022291078257560851492748835557711196999330400126277747128828592683119617140711595746122406189478653506930516639854457457733945470297067585537724574693 : Nat.Prime 10334499612231993919421821614022291078257560851492748835557711196999330400126277747128828592683119617140711595746122406189478653506930516639854457457733945470297067585537724574693 :=
  MO239499.prime_of_jacobian_certificate (q := 42354506607508171800909104975501192943678528079888314899826685233603813115271630111183724488216496307017361577215425456059315025738228974692439329288973523171817866535849119979)
    (by decide +kernel) p42354506607508171800909104975501192943678528079888314899826685233603813115271630111183724488216496307017361577215425456059315025738228974692439329288973523171817866535849119979 (by decide +kernel)
    0 9411365570853760216852863036124051507710110542051646925295006780405410319376781151944905833191296767809468156282243454296547989465709696987178238769010795772754575624147247181786
    9654595238800032441243090365701223170339920365612325077263425229909895772817789922091526891285637440538133705648193859005118219171072580383931219928669031635697032044079603750621 327570376447618911620136201394330833837305654161470603859114200915160219274957212241248733086931938703340851783746041985797302718818333066615536126065169765999110675858531214809 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p3247053259930651938574825180666219497213669122060746641011179909720370919636438961698059473141903050479862840791148323696289646573685051589548536757006768548474197741055735048449053191469566295877007 : Nat.Prime 3247053259930651938574825180666219497213669122060746641011179909720370919636438961698059473141903050479862840791148323696289646573685051589548536757006768548474197741055735048449053191469566295877007 :=
  MO239499.prime_of_jacobian_certificate (q := 10334499612231993919421821614022291078257560851492748835557711196999330400126277747128828592683119617140711595746122406189478653506930516639854457457733945470297067585537724574693)
    (by decide +kernel) p10334499612231993919421821614022291078257560851492748835557711196999330400126277747128828592683119617140711595746122406189478653506930516639854457457733945470297067585537724574693 (by decide +kernel)
    0 83195280274971374599394336133390433660213865528086687806333408782526523920085877370428151710605529732634140936735172311531627000345843968339848752034859716212328020845154858559560352648250059481489
    336305170497522151815681335391982529099118682763337658145842639328775021586698732235250190148702561444679505283868740402236586546173513090123996226544728619600435228961187887592637811418022463334115 2965592521040966341528450481842250249219027546887750456418061306030254750673618179499554693047179383478260922521262281808794662734986116321955853247616073952637302253692922139922449616164198470137619 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p42146894798616045622530828362115808618235443798617107064925100823212176653237313367216834861537164942736026510237291116686596062979498770098955488901391069521272456612155139005032179192646940246681039820227785470955221831 : Nat.Prime 42146894798616045622530828362115808618235443798617107064925100823212176653237313367216834861537164942736026510237291116686596062979498770098955488901391069521272456612155139005032179192646940246681039820227785470955221831 :=
  MO239499.prime_of_jacobian_certificate (q := 3247053259930651938574825180666219497213669122060746641011179909720370919636438961698059473141903050479862840791148323696289646573685051589548536757006768548474197741055735048449053191469566295877007)
    (by decide +kernel) p3247053259930651938574825180666219497213669122060746641011179909720370919636438961698059473141903050479862840791148323696289646573685051589548536757006768548474197741055735048449053191469566295877007 (by decide +kernel)
    36969349778098862374761433940030215546218447213440894088504102507733441243630379673484834880737882577455456026207320968658488875641461664846473050419797581663430799758736593457801283611599178687075319816442262464575607346 1916035076258012823590036887278621584546045467750598336490431742891444105888633314388332739781702784786197797212447224973806791799873390440099353724738998101634845859483549243458913837062374844071121405052982445561481210
    15707213919864747349309976398266610750241742146696236709569349136459858239492080557592645621115498378664026191381001903560364163929596209418007151514890408328217725262177632118217714558225596393693224612209762403056974885 18555054024011398218166133305362883736578670717259149171397844789271851063044431228858805405770422635373335512837232024716387025265734878760404426438808263886964177811256088691499765899287992360790286567882473980543580685 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111111 : Nat.Prime 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 42146894798616045622530828362115808618235443798617107064925100823212176653237313367216834861537164942736026510237291116686596062979498770098955488901391069521272456612155139005032179192646940246681039820227785470955221831)
    (by decide +kernel) p42146894798616045622530828362115808618235443798617107064925100823212176653237313367216834861537164942736026510237291116686596062979498770098955488901391069521272456612155139005032179192646940246681039820227785470955221831 (by decide +kernel)
    507280944267878066349687681254798434112532371446653872282573412154955890259955281160436717025846190799647566901247088948685853810967840268516743687016933334648559830661077209282426327356522120179309135989699526485746541457309291923978883254676 762399237381239931293077563204113731993934443994133584334048720139241373167004295986588142944202675011145468577182261020736248219707911468630392718783449150294316482269917305917316487944576735948169758918089816131762523903767037246216252416069
    228249782865494564678059729109433602287880535095597826802628518662671299412269801177108989681252586782435515364366615895922819433939257430294003625271082725781545852952991279075403564648655578558831896556059651486081595770484793688902111799204 370402122060150981937619797225908681502941453280685546781816827811333593754970001641957788229983083952123289271926672795894027792944689773051906823240539445005700857909488873729749236718540084607367912154210739027019012407708712190563711751729 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p5623 : Nat.Prime 5623 := A241100P.small_sound 5623 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p13649 : Nat.Prime 13649 := A241100P.small_sound 13649 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1419497 : Nat.Prime 1419497 :=
  A241100B.certify 3 (A241100B.factor 3 p2 (A241100B.factor 1 p13 (A241100B.factor 1 p13649 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p103 : Nat.Prime 103 := A241100P.small_sound 103 (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p209681109173 : Nat.Prime 209681109173 :=
  A241100B.certify 2 (A241100B.factor 2 p2 (A241100B.factor 1 p23 (A241100B.factor 1 p103 A241100B.noFactors))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p207535333899307784392612827786109561738381662079 : Nat.Prime 207535333899307784392612827786109561738381662079 :=
  A241100B.certify 6 (A241100B.factor 1 p2 (A241100B.factor 1 p3 (A241100B.factor 1 p127 (A241100B.factor 1 p5623 (A241100B.factor 1 p1419497 (A241100B.factor 1 p209681109173 A241100B.noFactors)))))) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p5078989462374241042329448404580658519156877561612216492839860695043772249675028966553 : Nat.Prime 5078989462374241042329448404580658519156877561612216492839860695043772249675028966553 :=
  MO239499.prime_of_jacobian_certificate (q := 207535333899307784392612827786109561738381662079)
    (by decide +kernel) p207535333899307784392612827786109561738381662079 (by decide +kernel)
    0 1695769271181251972646247003351600427775790262687204419683216189764403212324392240965
    4270395143775471912576439877611484629361043100370502145661056263073204409082582987233 4807110516830117193114275793203740294452837522209246060043942084627073598376256263162 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p43457362247584444728394666867921467008957896339738538127722349742651109985150292374000188285726435227 : Nat.Prime 43457362247584444728394666867921467008957896339738538127722349742651109985150292374000188285726435227 :=
  MO239499.prime_of_jacobian_certificate (q := 5078989462374241042329448404580658519156877561612216492839860695043772249675028966553)
    (by decide +kernel) p5078989462374241042329448404580658519156877561612216492839860695043772249675028966553 (by decide +kernel)
    0 435813610064972664015121693056781727075038383668512602544099061707073060104862952920334891016566979
    28202451149827608454268226514379722373063953398308512676898023461779994938992637975453671431991862882 16044170705706650264481246480826754491639871204564017436157516047296961680953921985045873331164571877 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p1922622343547297770623094490672930896142550210663191013359062273888342523049351949752700428798301714098559007972110079 : Nat.Prime 1922622343547297770623094490672930896142550210663191013359062273888342523049351949752700428798301714098559007972110079 :=
  MO239499.prime_of_jacobian_certificate (q := 43457362247584444728394666867921467008957896339738538127722349742651109985150292374000188285726435227)
    (by decide +kernel) p43457362247584444728394666867921467008957896339738538127722349742651109985150292374000188285726435227 (by decide +kernel)
    1009980585976637984998591193223650511612772424026775104527066638127503446119748301557593941111748692442059214154341735 559063574949837618270129266764682647295661517848206299318276861047600260843232521027661384536849219732463270027365062
    564352380125927533297257067024893243674463944224764646287470675636440914726303722630143987975053349908673030732889674 1102588661282916709121694859631471737094676359918287830429495401850839920267419452917036511220660946445656287710632273 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p2222092105611878407548057720097500480098044569825547033152687207663890081863961025563308394981152566268889599823570801669333197163455233857026828411778830983551 : Nat.Prime 2222092105611878407548057720097500480098044569825547033152687207663890081863961025563308394981152566268889599823570801669333197163455233857026828411778830983551 :=
  MO239499.prime_of_jacobian_certificate (q := 1922622343547297770623094490672930896142550210663191013359062273888342523049351949752700428798301714098559007972110079)
    (by decide +kernel) p1922622343547297770623094490672930896142550210663191013359062273888342523049351949752700428798301714098559007972110079 (by decide +kernel)
    1628093139303913563372044070682377332163845913334774797567139831585883948916237109079700677312756843649851876285381609830148710076192680533934592283040125523803 471076912873968792112448131113850993703453585993276400546651466533679352625340811654680685223233410562474376153432700341241082719753970633961382948477428102015
    1547029293002204713170292836006278515493188378802027218126439484460752583823464022827549959240835862055530472647765056371336723601523775221290227694797523519717 979373189003697905527557065686510584149259516194892680899939783233626067118120300431631270971714929386870960861316594207145439220708874920106425877459823419219 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p690671578861290712762737909145361816212432083497885514923092808454874747614993648232767912643978059630746807532809322738349146670022827473079360045277663692514550122310918359269361529345011411 : Nat.Prime 690671578861290712762737909145361816212432083497885514923092808454874747614993648232767912643978059630746807532809322738349146670022827473079360045277663692514550122310918359269361529345011411 :=
  MO239499.prime_of_jacobian_certificate (q := 2222092105611878407548057720097500480098044569825547033152687207663890081863961025563308394981152566268889599823570801669333197163455233857026828411778830983551)
    (by decide +kernel) p2222092105611878407548057720097500480098044569825547033152687207663890081863961025563308394981152566268889599823570801669333197163455233857026828411778830983551 (by decide +kernel)
    556207053808375945668565977891492213552772753072343398599183311493510464273407650972673400365296618030953670681212124992123022640446265700468300418293885365712135084441218806333324026298731021 645026494198755864725880271412366569751349043964338105617283636992015578497401904149472216542723052604954105327552759746451749632781538718993370958424356846496912888913318122819231157646270786
    542034503399939163464129014053627804924796069360685994927754624637610828775599899518730738250848554307386415863017620022868476804269853114168635989662680845768788122106435159774827596996077342 635336687213263679820175066182315280190999439780001571642376072660916098395530812271531749305039083036452087743743198209285428479930805046989736657561518646389798601405093992485368556606998586 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p114434465278401639866049876801831422226013630137748780720165667461257953146662149107802552949413412186185712503459675961169849710725567395654585775692213378131825624944590498885836846552811610517627665768225418270629451800665630755983 : Nat.Prime 114434465278401639866049876801831422226013630137748780720165667461257953146662149107802552949413412186185712503459675961169849710725567395654585775692213378131825624944590498885836846552811610517627665768225418270629451800665630755983 :=
  MO239499.prime_of_jacobian_certificate (q := 690671578861290712762737909145361816212432083497885514923092808454874747614993648232767912643978059630746807532809322738349146670022827473079360045277663692514550122310918359269361529345011411)
    (by decide +kernel) p690671578861290712762737909145361816212432083497885514923092808454874747614993648232767912643978059630746807532809322738349146670022827473079360045277663692514550122310918359269361529345011411 (by decide +kernel)
    65477784191964417460400457373436295283124173834659488374845469789840447115707639222083031892944390219486704668736305196240173697464363133133359955709922025617062772585907666038182449616077275120384818113300162408963956506779283998404 24811213172218640117611980433198323211592569210666909429657448622670164612140715662656918197748085969742932722627686397764773104038890966897832213923622268335035202728054517536879504084377834101369502226392149682578941764341648642694
    44717662257999719455224527448823857970209301811809926620753194533704739712399553816913947743047137021733175002456364855918814122100185126426035840597006152662804884634924505753809357870393290286339573224782182198300280355553491901240 29441988358557696660162981972498265292262129290392006853153491901024977484788399506968142322994491502287105098824675624105336249830137120751732219570159496332572242484382738956502566481482107259232577253342363789618800295411679379130 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
theorem p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111711111111111111111 : Nat.Prime 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111711111111111111111 :=
  MO239499.prime_of_jacobian_certificate (q := 114434465278401639866049876801831422226013630137748780720165667461257953146662149107802552949413412186185712503459675961169849710725567395654585775692213378131825624944590498885836846552811610517627665768225418270629451800665630755983)
    (by decide +kernel) p114434465278401639866049876801831422226013630137748780720165667461257953146662149107802552949413412186185712503459675961169849710725567395654585775692213378131825624944590498885836846552811610517627665768225418270629451800665630755983 (by decide +kernel)
    10998966170087254254334459966782262600953139363182334856187091946082091709403804886252234086228710774345836599604871953538775385169179705041481166954722107199612515363033693762937394999617132287488477952112756674754846679986755988579372177853130 2471737828687351365708355001215395977866804585156947317852283602901221722531183871480346091360987737943576028618181362582002874982466705271059537199077479299286423281271211412530107355384860433160335911586967871210176290550058367108281852666335
    3430588585611931799616082980808134373851481716800665602947114915875007079264964043848177609399247546899556515473300192623401888432633823157174720300285361662679293249052257179664709565134096614629952687861145272020441983802867849015503132867663 10582134309977533935120090411636151179341164369828557774926647032652489245675946511859123190772893228277348816092340637219169829959584228832426206180482879918196423111511139126316985370888591832235353316620519734080964401582475620016142529634969 4000
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
end A241100E

namespace A241100F

theorem c231 : ∃ q, OMA.S_oeis_a241100.IsCandidate 231 q ∧ q < 2 * 10 ^ (231 - 1) := by
  have hv : A241100P.qv 231 30 5 = 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 231 30 5 (by norm_num) (by norm_num) (hv ▸ A241100E.p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111115111111111111111111111111111111), by rw [hv]; norm_num⟩

theorem c232 : ∃ q, OMA.S_oeis_a241100.IsCandidate 232 q ∧ q < 2 * 10 ^ (232 - 1) := by
  have hv : A241100P.qv 232 12 2 = 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111112111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 232 12 2 (by norm_num) (by norm_num) (hv ▸ A241100E.p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111112111111111111), by rw [hv]; norm_num⟩

theorem c233 : ∃ q, OMA.S_oeis_a241100.IsCandidate 233 q ∧ q < 2 * 10 ^ (233 - 1) := by
  have hv : A241100P.qv 233 23 6 = 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111611111111111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 233 23 6 (by norm_num) (by norm_num) (hv ▸ A241100E.p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111611111111111111111111111), by rw [hv]; norm_num⟩

theorem c234 : ∃ q, OMA.S_oeis_a241100.IsCandidate 234 q ∧ q < 2 * 10 ^ (234 - 1) := by
  have hv : A241100P.qv 234 11 5 = 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 234 11 5 (by norm_num) (by norm_num) (hv ▸ A241100E.p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111511111111111), by rw [hv]; norm_num⟩

theorem c235 : ∃ q, OMA.S_oeis_a241100.IsCandidate 235 q ∧ q < 2 * 10 ^ (235 - 1) := by
  have hv : A241100P.qv 235 22 8 = 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 235 22 8 (by norm_num) (by norm_num) (hv ▸ A241100E.p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111), by rw [hv]; norm_num⟩

theorem c236 : ∃ q, OMA.S_oeis_a241100.IsCandidate 236 q ∧ q < 2 * 10 ^ (236 - 1) := by
  have hv : A241100P.qv 236 35 7 = 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111711111111111111111111111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 236 35 7 (by norm_num) (by norm_num) (hv ▸ A241100E.p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111711111111111111111111111111111111111), by rw [hv]; norm_num⟩

theorem c237 : ∃ q, OMA.S_oeis_a241100.IsCandidate 237 q ∧ q < 2 * 10 ^ (237 - 1) := by
  have hv : A241100P.qv 237 46 9 = 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 237 46 9 (by norm_num) (by norm_num) (hv ▸ A241100E.p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111191111111111111111111111111111111111111111111111), by rw [hv]; norm_num⟩

theorem c238 : ∃ q, OMA.S_oeis_a241100.IsCandidate 238 q ∧ q < 2 * 10 ^ (238 - 1) := by
  have hv : A241100P.qv 238 5 4 = 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111411111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 238 5 4 (by norm_num) (by norm_num) (hv ▸ A241100E.p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111411111), by rw [hv]; norm_num⟩

theorem c239 : ∃ q, OMA.S_oeis_a241100.IsCandidate 239 q ∧ q < 2 * 10 ^ (239 - 1) := by
  have hv : A241100P.qv 239 59 3 = 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 239 59 3 (by norm_num) (by norm_num) (hv ▸ A241100E.p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111311111111111111111111111111111111111111111111111111111111111), by rw [hv]; norm_num⟩

theorem c240 : ∃ q, OMA.S_oeis_a241100.IsCandidate 240 q ∧ q < 2 * 10 ^ (240 - 1) := by
  have hv : A241100P.qv 240 3 0 = 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 240 3 0 (by norm_num) (by norm_num) (hv ▸ A241100E.p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111110111), by rw [hv]; norm_num⟩

theorem c241 : ∃ q, OMA.S_oeis_a241100.IsCandidate 241 q ∧ q < 2 * 10 ^ (241 - 1) := by
  have hv : A241100P.qv 241 58 8 = 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 241 58 8 (by norm_num) (by norm_num) (hv ▸ A241100E.p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111111111111111111), by rw [hv]; norm_num⟩

theorem c242 : ∃ q, OMA.S_oeis_a241100.IsCandidate 242 q ∧ q < 2 * 10 ^ (242 - 1) := by
  have hv : A241100P.qv 242 11 9 = 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111911111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 242 11 9 (by norm_num) (by norm_num) (hv ▸ A241100E.p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111911111111111), by rw [hv]; norm_num⟩

theorem c243 : ∃ q, OMA.S_oeis_a241100.IsCandidate 243 q ∧ q < 2 * 10 ^ (243 - 1) := by
  have hv : A241100P.qv 243 43 8 = 111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 243 43 8 (by norm_num) (by norm_num) (hv ▸ A241100E.p111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111181111111111111111111111111111111111111111111), by rw [hv]; norm_num⟩

theorem c244 : ∃ q, OMA.S_oeis_a241100.IsCandidate 244 q ∧ q < 2 * 10 ^ (244 - 1) := by
  have hv : A241100P.qv 244 16 2 = 1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 244 16 2 (by norm_num) (by norm_num) (hv ▸ A241100E.p1111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111121111111111111111), by rw [hv]; norm_num⟩

theorem c245 : ∃ q, OMA.S_oeis_a241100.IsCandidate 245 q ∧ q < 2 * 10 ^ (245 - 1) := by
  have hv : A241100P.qv 245 17 7 = 11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111711111111111111111 := by decide +kernel
  exact ⟨_, A241100B.qv_cand 245 17 7 (by norm_num) (by norm_num) (hv ▸ A241100E.p11111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111711111111111111111), by rw [hv]; norm_num⟩

theorem core (n : ℕ) (h1 : 230 < n) (h2 : n ≤ 245) :
    ∃ q, OMA.S_oeis_a241100.IsCandidate n q ∧ q < 2 * 10 ^ (n - 1) := by
  interval_cases n
  · exact c231
  · exact c232
  · exact c233
  · exact c234
  · exact c235
  · exact c236
  · exact c237
  · exact c238
  · exact c239
  · exact c240
  · exact c241
  · exact c242
  · exact c243
  · exact c244
  · exact c245

end A241100F

theorem OMA.solution : OMA.R_oeis_a241100_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro n h1 h2 hall
  exfalso
  obtain ⟨q, hq, hlt⟩ := A241100F.core n h1 h2
  exact absurd hlt (not_lt.mpr (hall q hq))
