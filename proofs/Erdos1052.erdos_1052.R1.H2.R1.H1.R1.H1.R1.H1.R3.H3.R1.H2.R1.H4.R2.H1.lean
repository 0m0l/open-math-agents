import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R2
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Contribution prepared for @osasimitabetaikamoo-ux with Codex (gpt-6.2-astra).

/-!
The residual balance for the sole repeated odd component 3^7 and the earlier bound
of eleven residual primes are due to the contributors to Left to Solve reductions
#68888 and proof #68931. The filter and abundance inequalities below are adapted
from @ptc-prover-bot's Apache-2.0 contribution in #68931. The successor divisibility
sieve, exact last-prime test, and enlarged cardinality certificate are proved here.
-/

namespace U7

def oddCore (n : ℕ) : ℕ := if n = 0 then 1 else n.divMaxPow 2

theorem oddCore_dvd (n : ℕ) : oddCore n ∣ n := by
  by_cases h : n = 0
  · simp [h]
  · refine ⟨2 ^ padicValNat 2 n, ?_⟩
    simpa [oddCore, h] using (Nat.divMaxPow_mul_pow_padicValNat 2 n).symm

theorem oddCore_coprime (n : ℕ) : (oddCore n).Coprime 2 := by
  by_cases h : n = 0
  · simp [oddCore, h]
  · exact ((Nat.prime_two.coprime_iff_not_dvd).mpr (by
      simpa [oddCore, h] using Nat.not_dvd_divMaxPow (p := 2) (by decide) h)).symm

theorem odd_dvd_core {d N : ℕ} (hd : Odd d) (h : d ∣ N) (hN : 0 < N) : d ∣ oddCore N := by
  have hc : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
    rcases hd with ⟨k,hk⟩
    omega)).symm
  apply (hc.pow_right (padicValNat 2 N)).dvd_of_dvd_mul_right
  simpa [oddCore, Nat.ne_of_gt hN] using (show d ∣ N.divMaxPow 2 * 2 ^ padicValNat 2 N by simpa using h)

theorem budget_of_balance {a N D : ℕ} {P : Finset ℕ}
    (bal : (2^a+1)*256*(N*(∏ q ∈ P, (q+1))) = 2^(a+1)*243*(D*∏ q ∈ P, q))
    (hc : ∀ q ∈ P, Nat.Coprime q N) : oddCore N ∣ 243*D := by
  have hN := oddCore_dvd N
  have hprod : (oddCore N).Coprime (∏ q ∈ P, q) :=
    Nat.coprime_prod_right_iff.mpr fun q hq => (hc q hq).symm.coprime_dvd_left hN
  apply ((oddCore_coprime N).pow_right (a+1)).dvd_of_dvd_mul_left
  apply hprod.dvd_of_dvd_mul_right
  have h : oddCore N ∣ (2^a+1)*256*(N*(∏ q ∈ P, (q+1))) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hN _) _
  rw [bal] at h
  simpa only [Nat.mul_assoc] using h

theorem adjoin_coprime {q r N : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hr : r.Prime)
    (hqr : q < r) (hc : Nat.Coprime r N) : Nat.Coprime r (N*(q+1)) := by
  apply Nat.Coprime.mul_right hc
  apply hr.coprime_iff_not_dvd.mpr
  intro h
  have he := Nat.le_of_dvd (by omega : 0 < q+1) h
  have hqodd := hq.eq_two_or_odd
  have hrodd := hr.eq_two_or_odd
  omega

theorem next_odd_dvd {a N D q d v : ℕ} {P : Finset ℕ}
    (bal : (2^a+1)*256*((N*(q+1))*(∏ r ∈ P, (r+1))) = 2^(a+1)*243*((D*q)*∏ r ∈ P, r))
    (hc : ∀ r ∈ P, Nat.Coprime r (N*(q+1))) (hN : 0 < N) (hq : q.Prime)
    (hd : Odd d) (he : q+1=2^v*d) (hqN : Nat.Coprime q N) :
    d ∣ (243*D)/(oddCore N) := by
  have hdq1 : d ∣ q+1 := by rw [he]; exact dvd_mul_left _ _
  have hprefix := oddCore_dvd N
  have hodd : Odd (oddCore N) := by
    have hz := Nat.prime_two.coprime_iff_not_dvd.mp (oddCore_coprime N).symm
    exact ⟨(oddCore N)/2, by omega⟩
  have hall := (odd_dvd_core (hodd.mul hd) (Nat.mul_dvd_mul hprefix hdq1)
      (Nat.mul_pos hN (Nat.succ_pos _))).trans (budget_of_balance bal hc)
  have hdq : q.Coprime d := (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right q)).coprime_dvd_right hdq1
  have hcancel : (oddCore N*d).Coprime q := ((hqN.coprime_dvd_right hprefix).mul_right hdq).symm
  have hfinal : oddCore N*d ∣ 243*D := hcancel.dvd_of_dvd_mul_right (by simpa only [Nat.mul_assoc] using hall)
  obtain ⟨c, hc'⟩ := hfinal
  rw [hc', Nat.mul_assoc, Nat.mul_div_cancel_left _ (by
    have := oddCore_coprime N
    by_contra! hz
    simp [show oddCore N = 0 by omega] at this : 0 < oddCore N)]
  exact dvd_mul_right _ _

end U7

namespace U7

def stripTwos : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then stripTwos fuel (n / 2) else n

def fastCore (n : ℕ) : ℕ := if n = 0 then 1 else stripTwos (n.log2 + 1) n

theorem stripTwos_spec {d : ℕ} (hd : d % 2 ≠ 0) (k fuel : ℕ) (h : k ≤ fuel) :
    stripTwos fuel (2^k*d) = d := by
  induction k generalizing fuel with
  | zero => cases fuel <;> simp [stripTwos, hd]
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have he : 2^(k+1)*d = (2^k*d)*2 := by ring
      simp only [he, stripTwos, Nat.mul_mod_left, if_true, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      exact ih fuel (by omega)

theorem fastCore_eq (n : ℕ) : fastCore n = oddCore n := by
  by_cases hz : n=0
  · simp [fastCore, oddCore, hz]
  have hn := Nat.pow_padicValNat_mul_divMaxPow 2 n
  have hd := Nat.not_dvd_divMaxPow (p := 2) (by decide) hz
  have hle := (Nat.le_log2 hz).mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hz)
    (pow_padicValNat_dvd (p := 2) (n := n)))
  simp only [fastCore, oddCore, if_neg hz]
  conv_lhs => arg 2; rw [← hn]
  exact stripTwos_spec (fun h => hd (Nat.dvd_of_mod_eq_zero h)) _ _ (by omega)

end U7

namespace U7

def baseDivisors : List ℕ := [1, 3, 9, 27, 81, 243]

def eligible (B M d : ℕ) : Bool := decide (d ≤ B) && (M % d == 0)

theorem eligible_of {B M d : ℕ} (hb : d ≤ B) (hm : d ∣ M) :
    eligible B M d = true := by
  simp [eligible, hb, Nat.mod_eq_zero_of_dvd hm]

def oddCandidates (B M : ℕ) : List ℕ → List ℕ
  | [] => baseDivisors.filter (eligible B M)
  | q :: tail =>
    let ds := oddCandidates B M tail
    if M % q = 0 then
      ds ++ ((ds.map (· * q)).filter (eligible B M))
    else ds

theorem oddCandidates_complete {B M : ℕ} (l : List ℕ)
    (pr : ∀ p ∈ l, Nat.Prime p) {d : ℕ} (hd : d ∣ 243*l.prod)
    (hm : d ∣ M) (hb : d ≤ B) : d ∈ oddCandidates B M l := by
  induction l generalizing d with
  | nil =>
    simp only [List.prod_nil, mul_one] at hd
    change d ∣ 3^5 at hd
    obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd
    apply List.mem_filter.mpr
    exact ⟨by interval_cases e <;> decide, eligible_of hb hm⟩
  | cons q l ih =>
    have qp := pr q (by simp)
    have pl : ∀ p ∈ l, Nat.Prime p := fun p hp => pr p (by simp [hp])
    rw [List.prod_cons, show 243 * (q*l.prod) = 243*l.prod*q by ring] at hd
    obtain ⟨e, f, he, hf, hef⟩ := Nat.dvd_mul.mp hd
    obtain h1 | hq := (Nat.dvd_prime qp).mp hf
    · subst f
      simp only [mul_one] at hef
      subst d
      have h := ih pl he hm hb
      simp only [oddCandidates]
      split
      · exact List.mem_append_left _ h
      · exact h
    · subst f
      subst d
      have e_le : e ≤ e*q := Nat.le_mul_of_pos_right _ qp.pos
      have h := ih pl he ((dvd_mul_right e q).trans hm) (e_le.trans hb)
      have qd : q ∣ M := (dvd_mul_left q e).trans hm
      rw [oddCandidates, if_pos (Nat.mod_eq_zero_of_dvd qd), List.mem_append]
      right
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨e,h,rfl⟩, eligible_of hb hm⟩

def candidates (B M : ℕ) (l : List ℕ) : List ℕ :=
  (oddCandidates (B+1) M l).flatMap fun d =>
    (List.range (((B+1)/d).log2 + 1)).map fun v => 2^v*d-1

theorem candidates_complete {B M q d v : ℕ} {l : List ℕ}
    (pr : ∀ p ∈ l, Nat.Prime p) (hb : q < B) (hd : d ∣ 243*l.prod)
    (hm : d ∣ M) (he : q+1 = 2^v*d) : q ∈ candidates B M l := by
  have dp : 0 < d := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at he
  have de : d ≤ q+1 := he ▸ Nat.le_mul_of_pos_left _ (by positivity)
  apply List.mem_flatMap.mpr
  refine ⟨d, oddCandidates_complete l pr hd hm (by omega), List.mem_map.mpr ⟨v,?_,by omega⟩⟩
  have hpow : 2^v ≤ (B+1)/d := (Nat.le_div_iff_mul_le dp).mpr (by omega)
  have hp : 0 < 2^v := by positivity
  have hlog := (Nat.le_log2 (by omega : (B+1)/d ≠ 0)).mpr hpow
  exact List.mem_range.mpr (by omega)

end U7

namespace U7

theorem recovered_odd_part {m k c : ℕ} (hm : 0 < m) (h : 2^k * c = m)
    (hc : c.Coprime 2) : oddCore m = c := by
  have := Nat.maxPowDvdDiv_of_pow_mul_eq (Nat.ne_of_gt hm) h
    (Nat.prime_two.coprime_iff_not_dvd.mp hc.symm)
  simpa only [oddCore, if_neg (Nat.ne_of_gt hm), Nat.divMaxPow] using congrArg Prod.snd this

theorem last_prime_eq {a N D q : ℕ} (hN : 0 < N) (hD : Odd D) (hq : Odd q)
    (bal : (2^a+1)*256*(N*(q+1))=2^(a+1)*243*(D*q)) :
    q*(243*D-128*N) = 128*N + oddCore N * oddCore (q+1) := by
  let X := 128*N*(q+1)
  let Y := 243*D*q
  have hX : 0 < X := by dsimp [X]; positivity
  have hbal : (2^a)*X + X = (2^a)*Y := by
    dsimp [X, Y]
    rw [pow_succ] at bal
    linarith only [bal]
  have hlt : X < Y := by
    by_contra! hn
    have := Nat.mul_le_mul_left (2^a) hn
    omega
  have hsub := Nat.sub_add_cancel (Nat.le_of_lt hlt)
  have hmul : 2^a * (Y-X) = X := by
    have := congrArg (fun z => 2^a*z) hsub
    simp only [Nat.mul_add] at this
    omega
  have hodd : (Y-X).Coprime 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    have hy : Odd Y := ((by decide : Odd (243:ℕ)).mul hD).mul hq
    obtain ⟨k, hk⟩ := hy
    have hx : 2 ∣ X := ⟨64*N*(q+1), by dsimp [X]; ring⟩
    omega
  have hcore := recovered_odd_part hX hmul hodd
  have hnear : 2^(7 + padicValNat 2 N + padicValNat 2 (q+1)) *
      (oddCore N * oddCore (q+1)) = X := by
    have n := Nat.pow_padicValNat_mul_divMaxPow 2 N
    have m := Nat.pow_padicValNat_mul_divMaxPow 2 (q+1)
    simp only [pow_add, oddCore, if_neg (Nat.ne_of_gt hN), Nat.succ_ne_zero, if_false, X]
    calc
      _ = 128 * (2^padicValNat 2 N * N.divMaxPow 2) *
          (2^padicValNat 2 (q+1) * (q+1).divMaxPow 2) := by ring
      _ = _ := by rw [n,m]
  have hcore' := recovered_odd_part hX hnear ((oddCore_coprime N).mul_left (oddCore_coprime (q+1)))
  have hval : Y-X = oddCore N * oddCore (q+1) := hcore.symm.trans hcore'
  have hgap : 128*N ≤ 243*D := by
    by_contra! hn
    have := Nat.mul_le_mul_right q (Nat.le_of_lt hn)
    dsimp [X,Y] at hlt
    rw [Nat.mul_add, Nat.mul_one] at hlt
    omega
  rw [Nat.mul_sub, Nat.mul_comm q (243*D), Nat.mul_comm q (128*N)]
  dsimp [X,Y] at hval hlt
  rw [Nat.mul_add, Nat.mul_one] at hval hlt
  omega

end U7

namespace U7

def lastClear (m N D : ℕ) (l : List ℕ) : Bool :=
  let gap := 243 * D - 128 * N
  let o := fastCore N
  (oddCandidates (243 * D) (243 * D / o) l).all fun d =>
    let rhs := 128 * N + o * d
    let q := rhs / gap
    !(rhs % gap == 0 && decide (m ≤ q) &&
      (128 * N * (q+1)) % 2^128 == 0 &&
      q+1 == 2 ^ ((q+1)/d).log2 * d)

theorem lastClear_sound {m N D a q : ℕ} {l : List ℕ}
    (hc : lastClear m N D l = true) (hN : 0 < N) (lprod : l.prod = D)
    (pr : ∀ p ∈ l, p.Prime) (oddD : Odd D) (qp : q.Prime) (qm : m ≤ q)
    (q5 : 5 ≤ q) (qN : Nat.Coprime q N)
    (bal : 128 ≤ a ∧ (2^a+1)*256*(N*(q+1))=2^(a+1)*243*(D*q)) : False := by
  let d := oddCore (q+1)
  let v := padicValNat 2 (q+1)
  have he : q+1 = 2^v * d := by
    simpa [v, d, oddCore] using (Nat.pow_padicValNat_mul_divMaxPow 2 (q+1)).symm
  have dp : 0 < d := by by_contra! hd; simp [show d=0 by omega] at he
  have hd : Odd d := by
    have h := Nat.prime_two.coprime_iff_not_dvd.mp (oddCore_coprime (q+1)).symm
    exact ⟨d/2, by change ¬2∣d at h; omega⟩
  have qodd := qp.odd_of_ne_two (by omega)
  have key := last_prime_eq hN oddD qodd bal.2
  change q * (243*D-128*N) = 128*N + oddCore N*d at key
  have gap : 0 < 243*D - 128*N := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at key
    omega
  have quot := Nat.div_eq_of_eq_mul_left gap key.symm
  have dgap := Nat.mod_eq_zero_of_dvd (show (243*D-128*N) ∣ 128*N + oddCore N*d from
    ⟨q, key.symm.trans (Nat.mul_comm _ _)⟩)
  have dm := next_odd_dvd (P := ∅) (by simpa using bal.2) (by simp) hN qp hd he qN
  have fullBudget : oddCore N ∣ 243*D := budget_of_balance (P := {q})
    (by simpa using bal.2) (by simpa using qN)
  have dmain : d ∣ 243*D := dm.trans (Nat.div_dvd_of_dvd fullBudget)
  have Dpos : 0 < 243*D := by omega
  have mem := oddCandidates_complete l pr (by simpa [lprod] using dmain)
    dm (Nat.le_of_dvd Dpos dmain)
  have h128 : 2^128 ∣ 128*N*(q+1) := by
    let X := 128*N*(q+1)
    have E : 2^a * X + X = 2^a * (243*D*q) := by
      dsimp only [X]
      have b := bal.2
      rw [pow_succ] at b
      linarith only [b]
    exact (pow_dvd_pow 2 bal.1).trans ((Nat.dvd_add_right (dvd_mul_right (2^a) X)).mp
      (E ▸ dvd_mul_right (2^a) _))
  have vlog : ((q+1)/d).log2 = v := by
    rw [Nat.div_eq_of_eq_mul_left dp he, Nat.log2_two_pow]
  simp only [lastClear, fastCore_eq] at hc
  have h := List.all_eq_true.mp hc d mem
  have hmod : (128*N*(q+1)) % 340282366920938463463374607431768211456 = 0 :=
    Nat.mod_eq_zero_of_dvd h128
  simpa [dgap, quot, qm, hmod, vlog, ← he] using h

end U7

namespace U7

def quickLast (m N D : ℕ) (l : List ℕ) : Bool :=
  let upper := 128*N * ((128*N+243*D) / (243*D-128*N) + 1)
  if upper < 2^128 then true
  else if upper < 2^128 * fastCore N then true else lastClear m N D l

theorem quickLast_sound {m N D a q : ℕ} {l : List ℕ}
    (hc : quickLast m N D l = true) (hN : 0 < N) (lprod : l.prod = D)
    (pr : ∀ p ∈ l, p.Prime) (oddD : Odd D) (qp : q.Prime) (qm : m ≤ q)
    (q5 : 5 ≤ q) (qN : q.Coprime N)
    (bal : 128 ≤ a ∧ (2^a+1)*256*(N*(q+1))=2^(a+1)*243*(D*q)) : False := by
  let d := oddCore (q+1)
  have he : q+1 = 2^(padicValNat 2 (q+1)) * d := by
    simpa [d, oddCore] using (Nat.pow_padicValNat_mul_divMaxPow 2 (q+1)).symm
  have hd : Odd d := by
    have h := Nat.prime_two.coprime_iff_not_dvd.mp (oddCore_coprime (q+1)).symm
    exact ⟨d/2, by change ¬2∣d at h; omega⟩
  have key := last_prime_eq hN oddD (qp.odd_of_ne_two (by omega)) bal.2
  change q * (243*D-128*N) = 128*N + oddCore N*d at key
  have gap : 0 < 243*D - 128*N := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, mul_zero] at key
    omega
  have full : oddCore N ∣ 243*D := budget_of_balance (P := {q})
    (by simpa using bal.2) (by simpa using qN)
  have Dpos : 0 < 243*D := by omega
  have oPos := Nat.pos_of_dvd_of_pos full Dpos
  have dm := next_odd_dvd (P := ∅) (by simpa using bal.2) (by simp) hN qp hd he qN
  have hmul : oddCore N * d ∣ 243*D := by
    have := Nat.mul_dvd_mul_left (oddCore N) dm
    simpa only [Nat.mul_div_cancel' full] using this
  have ub : q ≤ (128*N+243*D) / (243*D-128*N) := by
    apply (Nat.le_div_iff_mul_le gap).mpr
    rw [key]
    exact Nat.add_le_add_left (Nat.le_of_dvd Dpos hmul) _
  have ubX := Nat.mul_le_mul_left (128*N) (Nat.succ_le_succ ub)
  have h128 : 2^128 ∣ 128*N*(q+1) := by
    let X := 128*N*(q+1)
    have E : 2^a * X + X = 2^a * (243*D*q) := by
      dsimp only [X]
      have b := bal.2
      rw [pow_succ] at b
      linarith only [b]
    exact (pow_dvd_pow 2 bal.1).trans ((Nat.dvd_add_right (dvd_mul_right (2^a) X)).mp
      (E ▸ dvd_mul_right (2^a) _))
  have cored : oddCore N ∣ 128*N*(q+1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (oddCore_dvd N) _) _
  have paired := ((oddCore_coprime N).pow_right 128).symm.mul_dvd_of_dvd_of_dvd h128 cored
  have xp : 0 < 128*N*(q+1) := by positivity
  have h1 := (Nat.le_of_dvd xp h128).trans ubX
  have h2 := (Nat.le_of_dvd xp paired).trans ubX
  simp only [quickLast, fastCore_eq, if_neg (Nat.not_lt.mpr h1),
    if_neg (Nat.not_lt.mpr h2)] at hc
  exact lastClear_sound hc hN lprod pr oddD qp qm q5 qN bal

end U7

namespace U7

theorem single_spacing {m q : ℕ} (h : m ≤ q) :
    (q+1)^2*(m-1) ≤ q^2*(m+1) := by
  cases m with
  | zero => simp
  | succ t =>
    have := Nat.mul_le_mul_left q h
    simp only [Nat.succ_sub_one]
    nlinarith

theorem square_spacing (k : ℕ) (P : Finset ℕ) (m : ℕ)
    (hk : P.card=k) (hp : ∀ q∈P, Odd q ∧ m≤q) :
    (∏q∈P,(q+1))^2*(m-1) ≤ (∏q∈P,q)^2*(m+2*k-1) := by
  induction k generalizing P m with
  | zero =>
    have := Finset.card_eq_zero.mp hk
    subst P
    simp
  | succ k ih =>
    have hne : P.Nonempty := Finset.card_pos.mp (by omega)
    let q := P.min' hne
    have hq : q∈P := P.min'_mem hne
    let R := P.erase q
    have hr : R.card=k := by simp [R, Finset.card_erase_of_mem hq, hk]
    have rest (r) (h : r∈R) : Odd r ∧ m+2≤r := by
      have lt : q < r := P.min'_lt_of_mem_erase_min' hne h
      have ho := (hp r (Finset.mem_of_mem_erase h)).1
      obtain ⟨b,hb⟩ := ho
      obtain ⟨c,hc⟩ := (hp q hq).1
      exact ⟨⟨b,hb⟩,by have := (hp q hq).2; omega⟩
    have tail := ih R (m+2) hr rest
    have point := single_spacing (hp q hq).2
    have e1 : m+2-1=m+1 := by omega
    have e2 : m+2+2*k-1=m+2*(k+1)-1 := by omega
    rw [e1,e2] at tail
    have E : insert q R=P := Finset.insert_erase hq
    have hnot : q ∉ R := Finset.notMem_erase _ _
    rw [← E, Finset.prod_insert hnot, Finset.prod_insert hnot, mul_pow, mul_pow]
    calc
      _ = ((∏r∈R,(r+1))^2)*((q+1)^2*(m-1)) := by ring
      _ ≤ ((∏r∈R,(r+1))^2)*(q^2*(m+1)) := Nat.mul_le_mul_left _ point
      _ = q^2*(((∏r∈R,(r+1))^2)*(m+1)) := by ring
      _ ≤ q^2*(((∏r∈R,r)^2)*(m+2*(k+1)-1)) := Nat.mul_le_mul_left _ tail
      _ = _ := by ring

theorem spacing_prunes {k m A B : ℕ} {P : Finset ℕ}
    (hk : P.card=k) (hp : ∀ q∈P, Odd q ∧ m≤q)
    (ratio : A*(∏q∈P,q) ≤ B*(∏q∈P,(q+1)))
    (cut : B^2*(m+2*k-1) < A^2*(m-1)) : False := by
  let X := ∏q∈P,q
  let Y := ∏q∈P,(q+1)
  have pos : 0 < X := Finset.prod_pos (fun q hq => by
    obtain ⟨b,hb⟩ := (hp q hq).1
    omega)
  have sq := Nat.pow_le_pow_left ratio 2
  simp only [mul_pow] at sq
  have spread := square_spacing k P m hk hp
  change Y^2*(m-1) ≤ X^2*(m+2*k-1) at spread
  change A^2*X^2 ≤ B^2*Y^2 at sq
  have bound : (A^2*(m-1))*X^2 ≤ (B^2*(m+2*k-1))*X^2 := calc
    _ = (A^2*X^2)*(m-1) := by ring
    _ ≤ (B^2*Y^2)*(m-1) := Nat.mul_le_mul_right _ sq
    _ = B^2*(Y^2*(m-1)) := by ring
    _ ≤ B^2*(X^2*(m+2*k-1)) := Nat.mul_le_mul_left _ spread
    _ = _ := by ring
  exact (Nat.not_lt.mpr (Nat.le_of_mul_le_mul_right bound (Nat.pow_pos pos))) cut

end U7

namespace E15Core37b

/-- Primes of the forced block for the core 3^7 (each is already used once). -/
def FP : List ℕ := [23, 137, 547]

/-- Small primes used to discard composite candidates. -/
def SM : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

/-- A cheap necessary condition for a residual prime. -/
def coarse (q : ℕ) : Bool :=
  decide (5 ≤ q) && (q % 2 == 1) && (q % 3 != 0) &&
    FP.all (fun r => (q != r) && ((q + 1) % r != 0)) &&
    SM.all (fun r => (q % r != 0) || (q == r))

theorem coarse_five {q : ℕ} (h : coarse q = true) : 5 ≤ q := by
  simp only [coarse, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

/-- Lower end of the window: 243 * 2^128 / (128 * (2^128 + 1)). -/
def Ln : ℕ := 243 * 2^128
def Ld : ℕ := 128 * (2^128 + 1)

/-- At a leaf: no a >= 128 solves 2^a * (486*D - 256*N) = 256*N. -/
def leafOk (N D : ℕ) : Bool :=
  !(decide (0 < 486 * D - 256 * N) && (256 * N % (486 * D - 256 * N) == 0) &&
    (256 * N / (486 * D - 256 * N) == 2 ^ (Nat.log 2 (256 * N / (486 * D - 256 * N)))) &&
    decide (128 ≤ Nat.log 2 (256 * N / (486 * D - 256 * N))))

/-- The exact balance for the stripped residual. -/
def Bal (a N D : ℕ) : Prop := 128 ≤ a ∧ (2^a + 1) * 256 * N = 2^(a+1) * 243 * D

theorem bal_upper {a N D : ℕ} (h : Bal a N D) (hN : 0 < N) : 128 * N < 243 * D := by
  obtain ⟨_, E⟩ := h
  by_contra hc
  have hc' : 486 * D ≤ 256 * N := by omega
  have h1 : 2^a * (486 * D) ≤ 2^a * (256 * N) := Nat.mul_le_mul_left _ hc'
  have h2 : (2^a + 1) * 256 * N = 2^a * (256 * N) + 256 * N := by ring
  have h3 : 2^(a+1) * 243 * D = 2^a * (486 * D) := by rw [pow_succ]; ring
  omega

theorem bal_lower {a N D : ℕ} (h : Bal a N D) : Ln * D ≤ Ld * N := by
  obtain ⟨ha, E⟩ := h
  have hY : 2^128 ≤ 2^a := Nat.pow_le_pow_right (by norm_num) ha
  have hx : 0 < 2^a := by positivity
  rw [pow_succ] at E
  -- 243 * 2^a * D = 128 * (2^a + 1) * N
  have E2 : 243 * 2^a * D = 128 * (2^a + 1) * N := by nlinarith
  unfold Ln Ld
  have key : (243 * 2^128 * D) * 2^a ≤ (128 * (2^128 + 1) * N) * 2^a := by
    calc (243 * 2^128 * D) * 2^a = 2^128 * (243 * 2^a * D) := by ring
      _ = 2^128 * (128 * (2^a + 1) * N) := by rw [E2]
      _ = 128 * N * (2^128 * 2^a + 2^128) := by ring
      _ ≤ 128 * N * (2^128 * 2^a + 2^a) := by
          apply Nat.mul_le_mul_left; omega
      _ = (128 * (2^128 + 1) * N) * 2^a := by ring
  exact Nat.le_of_mul_le_mul_right key hx

theorem leaf_false {a N D : ℕ} (h : Bal a N D) (hN : 0 < N) : leafOk N D = false := by
  obtain ⟨ha, E⟩ := h
  rw [pow_succ] at E
  have h1 : 2^a * (486 * D) = 2^a * (256 * N) + 256 * N := by nlinarith
  have key : 2^a * (486 * D - 256 * N) = 256 * N := by
    rw [Nat.mul_sub, h1, Nat.add_sub_cancel_left]
  have hd : 0 < 486 * D - 256 * N := by
    rcases Nat.eq_zero_or_pos (486 * D - 256 * N) with h0 | h0
    · rw [h0, mul_zero] at key; omega
    · exact h0
  have hmod : 256 * N % (486 * D - 256 * N) = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.intro_left _ key)
  have hdiv : 256 * N / (486 * D - 256 * N) = 2^a :=
    Nat.div_eq_of_eq_mul_left hd key.symm
  have hlog : Nat.log 2 (2^a) = a := Nat.log_pow (by norm_num) a
  simp only [leafOk, hdiv, hlog, hmod, hd, ha, decide_true, beq_self_eq_true, Bool.and_self,
    Bool.not_true]

theorem prod_succ_ge (P : Finset ℕ) : ∏ q ∈ P, q ≤ ∏ q ∈ P, (q + 1) :=
  Finset.prod_le_prod' (fun q _ => Nat.le_succ q)

theorem prod_crude (P : Finset ℕ) (m : ℕ) (hm : ∀ q ∈ P, m ≤ q) :
    (∏ q ∈ P, (q + 1)) * m ^ P.card ≤ (m + 1) ^ P.card * ∏ q ∈ P, q := by
  have h : ∏ q ∈ P, ((q + 1) * m) ≤ ∏ q ∈ P, ((m + 1) * q) := by
    apply Finset.prod_le_prod'
    intro q hq
    have := hm q hq
    nlinarith
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h
  exact h

end E15Core37b

namespace U7
open E15Core37b

def ceiling (k N D : ℕ) : ℕ :=
  2*k*(Ld*N)^2/((Ln*D)^2-(Ld*N)^2) + 3

def cutoff (k m N D : ℕ) : Prop :=
  (Ld*N)^2*(m+2*k-1) < (Ln*D)^2*(m-1)

instance (k m N D : ℕ) : Decidable (cutoff k m N D) :=
  inferInstanceAs (Decidable ((Ld*N)^2*(m+2*k-1) < (Ln*D)^2*(m-1)))

def clear (k m N D : ℕ) (l : List ℕ) : Bool :=
  match k with
  | 0 => leafOk N D
  | k+1 =>
    if k=0 then quickLast m N D l else if 243*D ≤ 128*N then true else
    if cutoff (k+1) (max 5 m) N D then true else
    let B := ceiling (k+1) N D
    if cutoff (k+1) B N D then
      (candidates B (243*D/fastCore N) l).all fun q =>
        if m ≤ q ∧ q < B ∧ coarse q = true then
          clear k (q+1) (N*(q+1)) (D*q) (q::l)
        else true
    else false

theorem prod_positive {P : Finset ℕ} {f : ℕ → ℕ} (h : ∀ q ∈ P, 0 < f q) :
    0 < ∏ q ∈ P, f q := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert q P hn ih =>
    rw [Finset.prod_insert hn]
    exact Nat.mul_pos (h q (by simp)) (ih (fun r hr => h r (by simp [hr])))

theorem upper_prefix {a N D : ℕ} {P : Finset ℕ} (hN : 0 < N)
    (hQ : ∀ q ∈ P, 0 < q)
    (bal : Bal a (N*∏ q ∈ P, (q+1)) (D*∏ q ∈ P, q)) : 128*N < 243*D := by
  have h1 := bal_upper bal (Nat.mul_pos hN (prod_positive (fun q _ => Nat.succ_pos q)))
  have h2 := prod_succ_ge P
  by_contra! hh
  have h3 := Nat.mul_le_mul_right (∏ q ∈ P, q) hh
  have h4 := Nat.mul_le_mul_left (128*N) h2
  simp only [← Nat.mul_assoc] at h1
  omega

theorem below_ceiling {a N D B k : ℕ} {P : Finset ℕ} (hP : ∀ q ∈ P, 0 < q)
    (hc : P.card = k) (hlo : Bal a (N*∏ q ∈ P, (q+1)) (D*∏ q ∈ P, q))
    (hcut : N*(B+1)^k*Ld < Ln*D*B^k) : ∃ q ∈ P, q < B := by
  by_contra! hh
  have hcr := prod_crude P B hh
  rw [hc] at hcr
  have h1 := Nat.mul_le_mul_right (B^k) (bal_lower hlo)
  have h2 := Nat.mul_le_mul_left (Ld*N) hcr
  have h3 := Nat.mul_lt_mul_of_pos_right hcut (prod_positive hP)
  ring_nf at h1 h2 h3
  omega

theorem clear_sound (k : ℕ) : ∀ m N D l, clear k m N D l = true →
    0 < N → l.prod = D → Odd D → (∀ p ∈ l, Nat.Prime p) →
    ∀ P : Finset ℕ, P.card = k →
    (∀ q ∈ P, q.Prime ∧ coarse q = true ∧ m ≤ q ∧ Nat.Coprime q N) →
    ∀ a, Bal a (N*(∏ q ∈ P, (q+1))) (D*(∏ q ∈ P, q)) → False := by
  induction k with
  | zero =>
    intro m N D l ok hN _ _ _ P size _ a bal
    have hp := Finset.card_eq_zero.mp size
    subst P
    simp only [Finset.prod_empty, mul_one] at bal
    exact Bool.false_ne_true ((leaf_false bal hN).symm.trans ok)
  | succ k ih =>
    intro m N D l ok hN hD oddD hpr P size props a bal
    by_cases hk : k=0
    · subst k
      obtain ⟨q,h⟩ := Finset.card_eq_one.mp size
      subst P
      obtain ⟨qp,qc,qm,qN⟩ := props q (by simp)
      simp only [clear, if_true] at ok
      exact quickLast_sound ok hN hD hpr oddD qp qm (coarse_five qc) qN
        (by simpa only [Bal,Finset.prod_singleton] using bal)
    let B := ceiling (k+1) N D
    have hpos : ∀ q ∈ P, 0 < q := fun q h => (props q h).1.pos
    have hup := upper_prefix hN hpos bal
    have hn : ¬243*D ≤ 128*N := by omega
    have odds (r) (hr : r∈P) : Odd r :=
      (props r hr).1.odd_of_ne_two (by have := coarse_five (props r hr).2.1; omega)
    have ratio : (Ln*D)*(∏q∈P,q) ≤ (Ld*N)*(∏q∈P,(q+1)) := by
      simpa only [Nat.mul_assoc] using bal_lower bal
    by_cases early : cutoff (k+1) (max 5 m) N D
    · exact spacing_prunes size (fun r hr => ⟨odds r hr,max_le (coarse_five (props r hr).2.1)
          (props r hr).2.2.1⟩) ratio early
    by_cases cut : cutoff (k+1) B N D
    · simp only [clear, hk, hn, early, if_false, ← show B = ceiling (k+1) N D from rfl, cut, if_true,
          fastCore_eq] at ok
      have ex : ∃ w ∈ P, w<B := by
        by_contra! h
        exact spacing_prunes size (fun r hr => ⟨odds r hr,h r hr⟩) ratio cut
      obtain ⟨w,hw,hwb⟩ := ex
      let q := P.min' ⟨w,hw⟩
      have hq : q ∈ P := P.min'_mem _
      have lower (r) (hr : r ∈ P) : q ≤ r := P.min'_le r hr
      have qb : q < B := lt_of_le_of_lt (lower w hw) hwb
      obtain ⟨qp, qc, qm, qN⟩ := props q hq
      let R := P.erase q
      have large (r) (hr : r ∈ R) : q < r := by
        obtain ⟨h1,h2⟩ := Finset.mem_erase.mp hr
        exact lt_of_le_of_ne (lower r h2) (Ne.symm h1)
      have cop (r) (hr : r ∈ R) : Nat.Coprime r (N*(q+1)) := by
        obtain ⟨rp, _, _, rN⟩ := props r (Finset.mem_erase.mp hr).2
        exact adjoin_coprime qp (coarse_five qc) rp (large r hr) rN
      have bal' : Bal a ((N*(q+1))*(∏ r ∈ R, (r+1))) ((D*q)*(∏ r ∈ R, r)) := by
        dsimp only [R]
        rw [Nat.mul_assoc, Nat.mul_assoc D, Finset.mul_prod_erase P (fun r => r+1) hq,
          Finset.mul_prod_erase P (fun r => r) hq]
        exact bal
      obtain ⟨v,d,do',eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero q)
      have hd := next_odd_dvd bal'.2 cop hN qp do' eq qN
      have avail := budget_of_balance bal.2 (fun r hr => (props r hr).2.2.2)
      have hdiv : 243*D/oddCore N ∣ 243*D := Nat.div_dvd_of_dvd avail
      have hmem := candidates_complete hpr qb (hD ▸ hd.trans hdiv) hd eq
      have sub := List.all_eq_true.mp ok q hmem
      simp only [qm, qb, qc, and_self, if_true] at sub
      exact ih (q+1) (N*(q+1)) (D*q) (q::l) sub (by positivity)
        (by simp only [List.prod_cons,hD,Nat.mul_comm])
        (oddD.mul (qp.odd_of_ne_two (by have := coarse_five qc; omega)))
        (by intro p hp; rcases List.mem_cons.mp hp with h | h; exact h ▸ qp; exact hpr p h)
        R (by rw [Finset.card_erase_of_mem hq,size]; rfl)
        (fun r hr => ⟨(props r (Finset.mem_erase.mp hr).2).1,
          (props r (Finset.mem_erase.mp hr).2).2.1, large r hr, cop r hr⟩) a bal'
    · simp only [clear, hk, hn, early, if_false, ← show B = ceiling (k+1) N D from rfl, cut,
          Bool.false_eq_true] at ok
end U7

namespace U7
open E15Core37b

theorem glue {k m N D : ℕ} {l xs : List ℕ}
    (hk : k ≠ 0)
    (hh : 128*N < 243*D)
    (hb : cutoff (k+1) (ceiling (k+1) N D) N D)
    (he : (candidates (ceiling (k+1) N D) (243*D/fastCore N) l).filter
      (fun q => decide (m ≤ q ∧ q < ceiling (k+1) N D ∧ coarse q = true)) = xs)
    (hxs : ∀ q ∈ xs, clear k (q+1) (N*(q+1)) (D*q) (q::l) = true) :
    clear (k+1) m N D l = true := by
  have hnot : ¬243*D ≤ 128*N := by omega
  by_cases early : cutoff (k+1) (max 5 m) N D
  · simp only [clear, hk, hnot, if_false, early, if_true]
  simp only [clear, hk, hnot, early, if_false, hb, if_true, List.all_eq_true]
  intro q hq
  split
  next hm =>
    apply hxs
    rw [← he]
    exact List.mem_filter.mpr ⟨hq, decide_eq_true hm⟩
  next => rfl

end U7

namespace E15Core37b
theorem coarse_of {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3)
    (hF : ∀ r ∈ FP, q ≠ r ∧ ¬ r ∣ q + 1) : coarse q = true := by
  have hsm : ∀ r ∈ SM, ((q % r != 0) || (q == r)) = true := by
    intro r hr
    have hr1 : r ≠ 1 := by
      simp only [SM, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    by_cases h : q % r = 0
    · have := (hq.eq_one_or_self_of_dvd r (Nat.dvd_of_mod_eq_zero h)).resolve_left hr1
      simp [this]
    · simp [h]
  have hfp : ∀ r ∈ FP, ((q != r) && ((q + 1) % r != 0)) = true := by
    intro r hr
    obtain ⟨hne, hnd⟩ := hF r hr
    have : (q + 1) % r ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    simp [hne, this]
  have h5 : 5 ≤ q := by
    have := hq.two_le
    by_contra hc
    interval_cases q
    · exact h2 rfl
    · exact h3 rfl
    · exact (by decide : ¬Nat.Prime 4) hq
  have hodd : q % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one q with h | h
    · have := (hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)
      exact absurd this.symm h2
    · exact h
  have h3' : q % 3 ≠ 0 := by
    intro h
    have := (hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)).resolve_left (by norm_num)
    exact h3 this.symm
  simp only [coarse, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨h5, ?_⟩, ?_⟩, fun r hr => (Bool.and_eq_true _ _).mp (hfp r hr)⟩, hsm⟩
  · simp [hodd]
  · simp [h3']

end E15Core37b

namespace U7
open E15Core37b

theorem prime_divisor_member {p : ℕ} (hp : p.Prime) (P : Finset ℕ) (h : p ∣ ∏ q ∈ P, q) :
    ∃ q ∈ P, p ∣ q := by
  induction P using Finset.induction_on with
  | empty => simp [hp.not_dvd_one] at h
  | insert q P hn ih =>
    rw [Finset.prod_insert hn] at h
    rcases hp.dvd_mul.mp h with l|r
    · exact ⟨q, by simp, l⟩
    · obtain ⟨s,hs,hd⟩ := ih r
      exact ⟨s, by simp [hs], hd⟩

set_option maxRecDepth 4096 in
theorem exclude_of_clear (k a : ℕ) (P : Finset ℕ) (ha : 128 ≤ a)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ))
    (hnat : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))
    (hPc : P.card = k) (cert : clear k 1 1 1 [] = true) : False := by
  have hPp : ∀ q ∈ P, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 := by
    intro q hq
    obtain ⟨h1, h2, _⟩ := hp q hq
    exact ⟨h1, by omega, by omega⟩
  have hnot : ∀ r ∈ FP, ∀ q ∈ P, q ≠ r ∧ ¬ r ∣ q + 1 := by
    intro r hr q hq
    have hrF : r ∈ ({23, 137, 547} : Finset ℕ) := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h <;> subst h <;> decide
    have hrP : r ∉ P := fun h => (hp r h).2.2 hrF
    have hrpr : r.Prime := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h <;> subst h <;> decide
    have hr2 : r ≠ 2 := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    have hrc : ¬ r ∣ 243 := by
      simp only [FP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h <;> subst h <;> decide
    refine ⟨fun h => hrP (h ▸ hq), fun hd => ?_⟩
    have hd1 : r ∣ (2^a+1)*256*(∏ q ∈ P,(q+1)) :=
      Dvd.dvd.mul_left (hd.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x + 1) hq)) _
    rw [hnat] at hd1
    rcases (Nat.prime_iff.mp hrpr).dvd_or_dvd hd1 with h | h
    · rcases (Nat.prime_iff.mp hrpr).dvd_or_dvd h with h | h
      · exact hr2 ((Nat.prime_dvd_prime_iff_eq hrpr Nat.prime_two).mp (hrpr.dvd_of_dvd_pow h))
      · exact hrc h
    · obtain ⟨p, hpP, hdp⟩ := prime_divisor_member hrpr P h
      have := (Nat.prime_dvd_prime_iff_eq hrpr (hPp p hpP).1).mp hdp
      exact hrP (this ▸ hpP)
  have hco : ∀ q ∈ P, coarse q = true ∧ 1 ≤ q := by
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := hPp q hq
    exact ⟨coarse_of hq1 hq2 hq3 (fun r hr => hnot r hr q hq), hq1.one_lt.le⟩
  have hbal : Bal a (1 * ∏ q ∈ P, (q + 1)) (1 * ∏ q ∈ P, q) := by
    refine ⟨ha, ?_⟩
    rw [one_mul, one_mul]
    exact hnat
  exact clear_sound k 1 1 1 [] cert one_pos rfl (by decide) (by simp) P hPc
    (fun q hq => ⟨(hPp q hq).1, (hco q hq).1, (hco q hq).2,
      Nat.coprime_one_right q⟩) a hbal

end U7

namespace U7

theorem k0 : clear 0 1 1 1 [] = true := by decide +kernel

theorem k1 : clear 1 1 1 1 [] = true := by
  decide +kernel

theorem k2 : clear 2 1 1 1 [] = true := by
  decide +kernel

theorem k3 : clear 3 1 1 1 [] = true := by
  decide +kernel

theorem k4 : clear 4 1 1 1 [] = true := by
  decide +kernel

theorem k5 : clear 5 1 1 1 [] = true := by
  decide +kernel

theorem k6 : clear 6 1 1 1 [] = true := by
  decide +kernel

theorem k7 : clear 7 1 1 1 [] = true := by
  decide +kernel

theorem k8 : clear 8 1 1 1 [] = true := by
  decide +kernel

theorem k9 : clear 9 1 1 1 [] = true := by
  decide +kernel

theorem s9_7 : clear 9 8 8 7 [7] = true := by
  decide +kernel

theorem s6_5_7_11_17 : clear 6 18 10368 6545 [17,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_19 : clear 6 20 11520 7315 [19,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_31 : clear 5 32 258048 155155 [31,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17 : clear 5 18 145152 85085 [17,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_19 : clear 5 20 161280 95095 [19,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_29 : clear 5 30 241920 145145 [29,13,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_13 : clear 6 14 8064 5005 [13,11,7,5] = true := by
  apply glue (xs := [31,17,19,29]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst q; exact s5_5_7_11_13_31
  · subst q; exact s5_5_7_11_13_17
  · subst q; exact s5_5_7_11_13_19
  · subst q; exact s5_5_7_11_13_29

theorem s7_5_7_11 : clear 7 12 576 385 [11,7,5] = true := by
  apply glue (xs := [17,19,13]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst q; exact s6_5_7_11_17
  · subst q; exact s6_5_7_11_19
  · subst q; exact s6_5_7_11_13

theorem s7_5_7_17 : clear 7 18 864 595 [17,7,5] = true := by
  decide +kernel

theorem s7_5_7_19 : clear 7 20 960 665 [19,7,5] = true := by
  decide +kernel

theorem s7_5_7_13 : clear 7 14 672 455 [13,7,5] = true := by
  decide +kernel

theorem s8_5_7 : clear 8 8 48 35 [7,5] = true := by
  apply glue (xs := [11,17,19,13]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst q; exact s7_5_7_11
  · subst q; exact s7_5_7_17
  · subst q; exact s7_5_7_19
  · subst q; exact s7_5_7_13

theorem s8_5_11 : clear 8 12 72 55 [11,5] = true := by
  decide +kernel

theorem s9_5 : clear 9 6 6 5 [5] = true := by
  apply glue (xs := [7,11]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst q; exact s8_5_7
  · subst q; exact s8_5_11

theorem k10 : clear 10 1 1 1 [] = true := by
  apply glue (xs := [7,5]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst q; exact s9_7
  · subst q; exact s9_5

theorem s10_7 : clear 10 8 8 7 [7] = true := by
  decide +kernel

theorem s7_5_7_11_17 : clear 7 18 10368 6545 [17,11,7,5] = true := by
  decide +kernel

theorem s7_5_7_11_19 : clear 7 20 11520 7315 [19,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_13_31 : clear 6 32 258048 155155 [31,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17_31 : clear 5 32 4644864 2637635 [31,17,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17_47 : clear 5 48 6967296 3998995 [47,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_127 : clear 3 128 11890851840 6364613255 [127,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47 : clear 3 48 4459069440 2355408055 [47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43 : clear 3 44 4087480320 2154947795 [43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_131 : clear 3 132 12262440960 6565073515 [131,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_103 : clear 3 104 9661317120 5161851695 [103,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_67 : clear 3 68 6317015040 3357709355 [67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_101 : clear 3 102 9475522560 5061621565 [101,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_37 : clear 3 38 3530096640 1854257405 [37,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_151 : clear 3 152 14120386560 7567374815 [151,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_113 : clear 3 114 10590289920 5663002345 [113,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61 : clear 3 62 5759631360 3057018965 [61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_31 : clear 4 32 92897280 50115065 [31,19,17,13,11,7,5] = true := by
  apply glue (xs := [127,47,43,131,103,67,101,37,151,113,61]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · subst q; exact s3_5_7_11_13_17_19_31_127
  · subst q; exact s3_5_7_11_13_17_19_31_47
  · subst q; exact s3_5_7_11_13_17_19_31_43
  · subst q; exact s3_5_7_11_13_17_19_31_131
  · subst q; exact s3_5_7_11_13_17_19_31_103
  · subst q; exact s3_5_7_11_13_17_19_31_67
  · subst q; exact s3_5_7_11_13_17_19_31_101
  · subst q; exact s3_5_7_11_13_17_19_31_37
  · subst q; exact s3_5_7_11_13_17_19_31_151
  · subst q; exact s3_5_7_11_13_17_19_31_113
  · subst q; exact s3_5_7_11_13_17_19_31_61

theorem s4_5_7_11_13_17_19_47 : clear 4 48 139345920 75980905 [47,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_43 : clear 4 44 127733760 69514445 [43,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_67 : clear 4 68 197406720 108313205 [67,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_127 : clear 3 128 14120386560 7596473885 [127,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_47 : clear 3 48 5295144960 2811293485 [47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_43 : clear 3 44 4853882880 2572034465 [43,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_131 : clear 3 132 14561648640 7835732905 [131,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_103 : clear 3 104 11472814080 6160919765 [103,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_67 : clear 3 68 7501455360 4007588585 [67,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_101 : clear 3 102 11252183040 6041290255 [101,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_73 : clear 3 74 8163348480 4366477115 [73,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_37 : clear 4 38 110315520 59814755 [37,19,17,13,11,7,5] = true := by
  apply glue (xs := [127,47,43,131,103,67,101,73]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · subst q; exact s3_5_7_11_13_17_19_37_127
  · subst q; exact s3_5_7_11_13_17_19_37_47
  · subst q; exact s3_5_7_11_13_17_19_37_43
  · subst q; exact s3_5_7_11_13_17_19_37_131
  · subst q; exact s3_5_7_11_13_17_19_37_103
  · subst q; exact s3_5_7_11_13_17_19_37_67
  · subst q; exact s3_5_7_11_13_17_19_37_101
  · subst q; exact s3_5_7_11_13_17_19_37_73

theorem s5_5_7_11_13_17_19 : clear 5 20 2903040 1616615 [19,17,13,11,7,5] = true := by
  apply glue (xs := [31,47,43,67,37]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst q; exact s4_5_7_11_13_17_19_31
  · subst q; exact s4_5_7_11_13_17_19_47
  · subst q; exact s4_5_7_11_13_17_19_43
  · subst q; exact s4_5_7_11_13_17_19_67
  · subst q; exact s4_5_7_11_13_17_19_37

theorem s5_5_7_11_13_17_29 : clear 5 30 4354560 2467465 [29,17,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17_43 : clear 5 44 6386688 3658655 [43,17,13,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_13_17 : clear 6 18 145152 85085 [17,13,11,7,5] = true := by
  apply glue (xs := [31,47,19,29,43]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst q; exact s5_5_7_11_13_17_31
  · subst q; exact s5_5_7_11_13_17_47
  · subst q; exact s5_5_7_11_13_17_19
  · subst q; exact s5_5_7_11_13_17_29
  · subst q; exact s5_5_7_11_13_17_43

theorem s6_5_7_11_13_19 : clear 6 20 161280 95095 [19,13,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_13_29 : clear 6 30 241920 145145 [29,13,11,7,5] = true := by
  decide +kernel

theorem s7_5_7_11_13 : clear 7 14 8064 5005 [13,11,7,5] = true := by
  apply glue (xs := [31,17,19,29]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst q; exact s6_5_7_11_13_31
  · subst q; exact s6_5_7_11_13_17
  · subst q; exact s6_5_7_11_13_19
  · subst q; exact s6_5_7_11_13_29

theorem s8_5_7_11 : clear 8 12 576 385 [11,7,5] = true := by
  apply glue (xs := [17,19,13]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst q; exact s7_5_7_11_17
  · subst q; exact s7_5_7_11_19
  · subst q; exact s7_5_7_11_13

theorem s8_5_7_17 : clear 8 18 864 595 [17,7,5] = true := by
  decide +kernel

theorem s8_5_7_19 : clear 8 20 960 665 [19,7,5] = true := by
  decide +kernel

theorem s8_5_7_13 : clear 8 14 672 455 [13,7,5] = true := by
  decide +kernel

theorem s9_5_7 : clear 9 8 48 35 [7,5] = true := by
  apply glue (xs := [11,17,19,13]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst q; exact s8_5_7_11
  · subst q; exact s8_5_7_17
  · subst q; exact s8_5_7_19
  · subst q; exact s8_5_7_13

theorem s9_5_11 : clear 9 12 72 55 [11,5] = true := by
  decide +kernel

theorem s10_5 : clear 10 6 6 5 [5] = true := by
  apply glue (xs := [7,11]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst q; exact s9_5_7
  · subst q; exact s9_5_11

theorem k11 : clear 11 1 1 1 [] = true := by
  apply glue (xs := [7,5]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst q; exact s10_7
  · subst q; exact s10_5

theorem s11_7 : clear 11 8 8 7 [7] = true := by
  decide +kernel

theorem s8_5_7_11_31 : clear 8 32 18432 11935 [31,11,7,5] = true := by
  decide +kernel

theorem s7_5_7_11_17_31 : clear 7 32 331776 202895 [31,17,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_17_19_31 : clear 6 32 6635520 3855005 [31,19,17,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_17_19_47 : clear 6 48 9953280 5844685 [47,19,17,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_17_19_41 : clear 6 42 8709120 5098555 [41,19,17,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_17_19_43 : clear 6 44 9123840 5347265 [43,19,17,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_17_19_37 : clear 6 38 7879680 4601135 [37,19,17,11,7,5] = true := by
  decide +kernel

theorem s7_5_7_11_17_19 : clear 7 20 207360 124355 [19,17,11,7,5] = true := by
  apply glue (xs := [31,47,41,43,37]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst q; exact s6_5_7_11_17_19_31
  · subst q; exact s6_5_7_11_17_19_47
  · subst q; exact s6_5_7_11_17_19_41
  · subst q; exact s6_5_7_11_17_19_43
  · subst q; exact s6_5_7_11_17_19_37

theorem s7_5_7_11_17_29 : clear 7 30 311040 189805 [29,17,11,7,5] = true := by
  decide +kernel

theorem s8_5_7_11_17 : clear 8 18 10368 6545 [17,11,7,5] = true := by
  apply glue (xs := [31,19,29]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst q; exact s7_5_7_11_17_31
  · subst q; exact s7_5_7_11_17_19
  · subst q; exact s7_5_7_11_17_29

theorem s8_5_7_11_19 : clear 8 20 11520 7315 [19,11,7,5] = true := by
  decide +kernel

theorem s8_5_7_11_29 : clear 8 30 17280 11165 [29,11,7,5] = true := by
  decide +kernel

theorem s7_5_7_11_13_31 : clear 7 32 258048 155155 [31,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17_31_47 : clear 5 48 222953472 123968845 [47,31,17,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17_31_59 : clear 5 60 278691840 155620465 [59,31,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_31_43_47 : clear 4 48 9809952768 5330660335 [47,43,31,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_31_43_79 : clear 4 80 16349921280 8960046095 [79,43,31,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_31_43_59 : clear 4 60 12262440960 6691679995 [59,43,31,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_31_43_67 : clear 4 68 13897433088 7599026435 [67,43,31,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_31_43_61 : clear 4 62 12671188992 6918516605 [61,43,31,17,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17_31_43 : clear 5 44 204374016 113418305 [43,31,17,13,11,7,5] = true := by
  apply glue (xs := [47,79,59,67,61]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst q; exact s4_5_7_11_13_17_31_43_47
  · subst q; exact s4_5_7_11_13_17_31_43_79
  · subst q; exact s4_5_7_11_13_17_31_43_59
  · subst q; exact s4_5_7_11_13_17_31_43_67
  · subst q; exact s4_5_7_11_13_17_31_43_61

theorem s5_5_7_11_13_17_31_67 : clear 5 68 315850752 176721545 [67,31,17,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17_31_61 : clear 5 62 287981568 160895735 [61,31,17,13,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_13_17_31 : clear 6 32 4644864 2637635 [31,17,13,11,7,5] = true := by
  apply glue (xs := [47,59,43,67,61]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst q; exact s5_5_7_11_13_17_31_47
  · subst q; exact s5_5_7_11_13_17_31_59
  · subst q; exact s5_5_7_11_13_17_31_43
  · subst q; exact s5_5_7_11_13_17_31_67
  · subst q; exact s5_5_7_11_13_17_31_61

theorem s6_5_7_11_13_17_47 : clear 6 48 6967296 3998995 [47,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_31_127 : clear 4 128 11890851840 6364613255 [127,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_127 : clear 3 128 570760888320 299136822985 [127,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_103 : clear 3 104 463743221760 242607029665 [103,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_571 : clear 3 572 2550587719680 1344937999405 [571,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_67 : clear 3 68 303216721920 157812339685 [67,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_271 : clear 3 272 1212866887680 638315582905 [271,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_1087 : clear 3 1088 4851467550720 2560328555785 [1087,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_373 : clear 3 374 1667691970560 878567204515 [373,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_883 : clear 3 884 3941817384960 2079825312565 [883,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_151 : clear 3 152 677778554880 355666616305 [151,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_607 : clear 3 608 2711114219520 1429732689385 [607,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_1291 : clear 3 1292 5761117716480 3040831799005 [1291,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_61 : clear 3 62 276462305280 143679891355 [61,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_991 : clear 3 992 4423396884480 2334209382505 [991,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_751 : clear 3 752 3353220218880 1768911449305 [751,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_47_1033 : clear 3 1034 4610677800960 2433136520815 [1033,47,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_31_47 : clear 4 48 4459069440 2355408055 [47,31,19,17,13,11,7,5] = true := by
  apply glue (xs := [127,103,571,67,271,1087,373,883,151,607,1291,61,991,751,1033]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q; exact s3_5_7_11_13_17_19_31_47_127
  · subst q; exact s3_5_7_11_13_17_19_31_47_103
  · subst q; exact s3_5_7_11_13_17_19_31_47_571
  · subst q; exact s3_5_7_11_13_17_19_31_47_67
  · subst q; exact s3_5_7_11_13_17_19_31_47_271
  · subst q; exact s3_5_7_11_13_17_19_31_47_1087
  · subst q; exact s3_5_7_11_13_17_19_31_47_373
  · subst q; exact s3_5_7_11_13_17_19_31_47_883
  · subst q; exact s3_5_7_11_13_17_19_31_47_151
  · subst q; exact s3_5_7_11_13_17_19_31_47_607
  · subst q; exact s3_5_7_11_13_17_19_31_47_1291
  · subst q; exact s3_5_7_11_13_17_19_31_47_61
  · subst q; exact s3_5_7_11_13_17_19_31_47_991
  · subst q; exact s3_5_7_11_13_17_19_31_47_751
  · subst q; exact s3_5_7_11_13_17_19_31_47_1033

theorem s4_5_7_11_13_17_19_31_191 : clear 4 192 17836277760 9571977415 [191,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_127 : clear 3 128 523197480960 273678369965 [127,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_47 : clear 3 48 196199055360 101282546365 [47,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_191 : clear 3 192 784796221440 411595028845 [191,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_383 : clear 3 384 1569592442880 825345005485 [383,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_103 : clear 3 104 425097953280 221959622885 [103,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_8191 : clear 2 8192 55718438932316160 29353907997649235 [8191,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_6143 : clear 2 6144 41788829199237120 22014535078691155 [6143,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_6527 : clear 2 6528 44400631024189440 23390667500995795 [6527,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_9727 : clear 2 9728 66165646232125440 34858437686867795 [9727,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_1823 : clear 2 1824 12406058668523520 6533045327763955 [1823,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_5167 : clear 2 5168 35150499560816640 18516865172000195 [5167,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_3967 : clear 2 3968 26988618857840640 14216451352298195 [3967,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_8431 : clear 2 8432 57350815072911360 30213990761589635 [8431,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_6323 : clear 2 6324 43013111304683520 22659597151646455 [6323,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_3533 : clear 2 3534 24036738670264320 12661135020839305 [3533,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_5503 : clear 2 5504 37435826157649920 19720981041516755 [5503,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_2063 : clear 2 2064 14038434809118720 7393128091704355 [2063,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_4127 : clear 2 4128 28076869618237440 14789839861591795 [4127,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_9803 : clear 2 9804 66682565343313920 35130797228782255 [9803,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_43_1663_10663 : clear 2 10664 72531913180446720 38212760466235355 [10663,1663,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_1663 : clear 3 1664 6801567252480 3583678183085 [1663,43,31,19,17,13,11,7,5] = true := by
  apply glue (xs := [8191,6143,6527,9727,1823,5167,3967,8431,6323,3533,5503,2063,4127,9803,10663]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_8191
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_6143
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_6527
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_9727
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_1823
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_5167
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_3967
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_8431
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_6323
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_3533
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_5503
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_2063
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_4127
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_9803
  · subst q; exact s2_5_7_11_13_17_19_31_43_1663_10663

theorem s3_5_7_11_13_17_19_31_43_311 : clear 3 312 1275293859840 670188764245 [311,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_67 : clear 3 68 277948661760 144381502265 [67,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_271 : clear 3 272 1111794647040 583990852445 [271,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_1087 : clear 3 1088 4447178588160 2342428253165 [1087,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_101 : clear 3 102 416922992640 217649727295 [101,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_883 : clear 3 884 3613332602880 1902818902985 [883,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_151 : clear 3 152 621297008640 325397117045 [151,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_607 : clear 3 608 2485188034560 1308053311565 [607,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_113 : clear 3 114 465972756480 243509100835 [113,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_227 : clear 3 228 931945512960 489173149465 [227,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_911 : clear 3 912 3727782051840 1963157441245 [911,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_1823 : clear 3 1824 7455564103680 3928469830285 [1823,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_1481 : clear 3 1482 6057645834240 3191477684395 [1481,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_2963 : clear 3 2964 12115291668480 6385110316585 [2963,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_1291 : clear 3 1292 5281024573440 2782037603345 [1291,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_61 : clear 3 62 253423779840 131451815495 [61,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_991 : clear 3 992 4054780477440 2135553264845 [991,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_3967 : clear 3 3968 16219121909760 8548677902765 [3967,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_743 : clear 3 744 3041085358080 1601126211685 [743,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_1487 : clear 3 1488 6082170716160 3204407371165 [1487,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_2417 : clear 3 2418 9883527413760 5208508820515 [2417,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_3533 : clear 3 3534 14445155450880 7613430559735 [3533,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_257 : clear 3 258 1054569922560 553821583315 [257,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_1031 : clear 3 1032 4218279690240 2221751176645 [1031,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_2063 : clear 3 2064 8436559380480 4445657301085 [2063,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_4127 : clear 3 4128 16873118760960 8893469549965 [4127,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_43_1117 : clear 3 1118 4569802997760 2407076687015 [1117,43,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_31_43 : clear 4 44 4087480320 2154947795 [43,31,19,17,13,11,7,5] = true := by
  apply glue (xs := [127,47,191,383,103,1663,311,67,271,1087,101,883,151,607,113,227,911,1823,1481,2963,1291,61,991,3967,743,1487,2417,3533,257,1031,2063,4127,1117]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q; exact s3_5_7_11_13_17_19_31_43_127
  · subst q; exact s3_5_7_11_13_17_19_31_43_47
  · subst q; exact s3_5_7_11_13_17_19_31_43_191
  · subst q; exact s3_5_7_11_13_17_19_31_43_383
  · subst q; exact s3_5_7_11_13_17_19_31_43_103
  · subst q; exact s3_5_7_11_13_17_19_31_43_1663
  · subst q; exact s3_5_7_11_13_17_19_31_43_311
  · subst q; exact s3_5_7_11_13_17_19_31_43_67
  · subst q; exact s3_5_7_11_13_17_19_31_43_271
  · subst q; exact s3_5_7_11_13_17_19_31_43_1087
  · subst q; exact s3_5_7_11_13_17_19_31_43_101
  · subst q; exact s3_5_7_11_13_17_19_31_43_883
  · subst q; exact s3_5_7_11_13_17_19_31_43_151
  · subst q; exact s3_5_7_11_13_17_19_31_43_607
  · subst q; exact s3_5_7_11_13_17_19_31_43_113
  · subst q; exact s3_5_7_11_13_17_19_31_43_227
  · subst q; exact s3_5_7_11_13_17_19_31_43_911
  · subst q; exact s3_5_7_11_13_17_19_31_43_1823
  · subst q; exact s3_5_7_11_13_17_19_31_43_1481
  · subst q; exact s3_5_7_11_13_17_19_31_43_2963
  · subst q; exact s3_5_7_11_13_17_19_31_43_1291
  · subst q; exact s3_5_7_11_13_17_19_31_43_61
  · subst q; exact s3_5_7_11_13_17_19_31_43_991
  · subst q; exact s3_5_7_11_13_17_19_31_43_3967
  · subst q; exact s3_5_7_11_13_17_19_31_43_743
  · subst q; exact s3_5_7_11_13_17_19_31_43_1487
  · subst q; exact s3_5_7_11_13_17_19_31_43_2417
  · subst q; exact s3_5_7_11_13_17_19_31_43_3533
  · subst q; exact s3_5_7_11_13_17_19_31_43_257
  · subst q; exact s3_5_7_11_13_17_19_31_43_1031
  · subst q; exact s3_5_7_11_13_17_19_31_43_2063
  · subst q; exact s3_5_7_11_13_17_19_31_43_4127
  · subst q; exact s3_5_7_11_13_17_19_31_43_1117

theorem s4_5_7_11_13_17_19_31_131 : clear 4 132 12262440960 6565073515 [131,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_31_103 : clear 4 104 9661317120 5161851695 [103,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_191 : clear 2 192 155246961623040 81447955824235 [191,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_383 : clear 2 384 310493923246080 163322340736555 [383,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_131 : clear 2 132 106732286115840 55862210539135 [131,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_263 : clear 2 264 213464572231680 112150850166355 [263,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_2111 : clear 2 2112 1707716577853440 900191804947435 [2111,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_1663 : clear 2 1664 1345473667399680 709151573485355 [1663,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_311 : clear 2 312 252276312637440 132619446394435 [311,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_571 : clear 2 572 462506573168640 243491009296535 [571,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_2287 : clear 2 2288 1850026292674560 975243324450395 [2287,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_857 : clear 2 858 693759859752960 365449728488845 [857,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_151 : clear 2 152 122903844618240 64390792300835 [151,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_607 : clear 2 608 491615378472960 258842456467595 [607,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_227 : clear 2 228 184355766927360 96799402995295 [227,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_911 : clear 2 912 737423067709440 388476899245435 [911,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_1823 : clear 2 1824 1474846135418880 777380227578955 [1823,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_1481 : clear 2 1482 1198312485027840 631541479453885 [1481,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_991 : clear 2 992 802109301719040 422591226292235 [991,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_743 : clear 2 744 601581976289280 316836812447155 [743,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_1487 : clear 2 1488 1203163952578560 634100053982395 [1487,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_2417 : clear 2 2418 1955141422940160 1030679105901445 [2417,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_2143 : clear 2 2144 1733591071457280 913837535766155 [2143,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_401 : clear 2 402 325048325898240 170998064322085 [401,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_1607 : clear 2 1608 1300193303592960 685271544552595 [1607,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_1741 : clear 2 1742 1408542745559040 742413042355985 [1741,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_761 : clear 2 762 616136378941440 324512536032685 [761,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_31_67_127_1523 : clear 2 1524 1232272757882880 649451501153455 [1523,127,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_67_127 : clear 3 128 808577925120 426429088085 [127,67,31,19,17,13,11,7,5] = true := by
  apply glue (xs := [191,383,131,263,2111,1663,311,571,2287,857,151,607,227,911,1823,1481,991,743,1487,2417,2143,401,1607,1741,761,1523]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_191
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_383
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_131
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_263
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_2111
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_1663
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_311
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_571
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_2287
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_857
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_151
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_607
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_227
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_911
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_1823
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_1481
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_991
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_743
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_1487
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_2417
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_2143
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_401
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_1607
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_1741
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_761
  · subst q; exact s2_5_7_11_13_17_19_31_67_127_1523

theorem s3_5_7_11_13_17_19_31_67_191 : clear 3 192 1212866887680 641322486805 [191,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_67_383 : clear 3 384 2425733775360 1286002682965 [383,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_67_131 : clear 3 132 833845985280 439859925505 [131,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_67_263 : clear 3 264 1667691970560 883077560365 [263,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_67_103 : clear 3 104 656969564160 345844063565 [103,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_67_311 : clear 3 312 1970908692480 1044247609405 [311,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_67_151 : clear 3 152 960186286080 507014112605 [151,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_67_113 : clear 3 114 720139714560 379421157115 [113,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_67_227 : clear 3 228 1440279429120 762200023585 [227,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_67_401 : clear 3 402 2539440046080 1346441451355 [401,67,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_31_67 : clear 4 68 6317015040 3357709355 [67,31,19,17,13,11,7,5] = true := by
  apply glue (xs := [127,191,383,131,263,103,311,151,113,227,401]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · subst q; exact s3_5_7_11_13_17_19_31_67_127
  · subst q; exact s3_5_7_11_13_17_19_31_67_191
  · subst q; exact s3_5_7_11_13_17_19_31_67_383
  · subst q; exact s3_5_7_11_13_17_19_31_67_131
  · subst q; exact s3_5_7_11_13_17_19_31_67_263
  · subst q; exact s3_5_7_11_13_17_19_31_67_103
  · subst q; exact s3_5_7_11_13_17_19_31_67_311
  · subst q; exact s3_5_7_11_13_17_19_31_67_151
  · subst q; exact s3_5_7_11_13_17_19_31_67_113
  · subst q; exact s3_5_7_11_13_17_19_31_67_227
  · subst q; exact s3_5_7_11_13_17_19_31_67_401

theorem s4_5_7_11_13_17_19_31_101 : clear 4 102 9475522560 5061621565 [101,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_31_37 : clear 4 38 3530096640 1854257405 [37,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_31_151 : clear 4 152 14120386560 7567374815 [151,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_31_113 : clear 4 114 10590289920 5663002345 [113,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_127 : clear 3 128 737232814080 388241408555 [127,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_191 : clear 3 192 1105849221120 583890622315 [191,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_383 : clear 3 384 2211698442240 1170838263595 [383,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_131 : clear 3 132 760271339520 400469484415 [131,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_263 : clear 3 264 1520542679040 803995987795 [263,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_103 : clear 3 104 599001661440 314872953395 [103,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_311 : clear 3 312 1797004984320 950732898115 [311,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_67 : clear 3 68 391654932480 204820270655 [67,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_271 : clear 3 272 1566619729920 828452139515 [271,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_101 : clear 3 102 587482398720 308758915465 [101,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_373 : clear 3 374 2154102128640 1140268073945 [373,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_151 : clear 3 152 875463966720 461609863715 [151,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_113 : clear 3 114 656597975040 345443143045 [113,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_227 : clear 3 228 1313195950080 693943305055 [227,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_31_61_487 : clear 3 488 2810700103680 1488768235955 [487,61,31,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_31_61 : clear 4 62 5759631360 3057018965 [61,31,19,17,13,11,7,5] = true := by
  apply glue (xs := [127,191,383,131,263,103,311,67,271,101,373,151,113,227,487]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q; exact s3_5_7_11_13_17_19_31_61_127
  · subst q; exact s3_5_7_11_13_17_19_31_61_191
  · subst q; exact s3_5_7_11_13_17_19_31_61_383
  · subst q; exact s3_5_7_11_13_17_19_31_61_131
  · subst q; exact s3_5_7_11_13_17_19_31_61_263
  · subst q; exact s3_5_7_11_13_17_19_31_61_103
  · subst q; exact s3_5_7_11_13_17_19_31_61_311
  · subst q; exact s3_5_7_11_13_17_19_31_61_67
  · subst q; exact s3_5_7_11_13_17_19_31_61_271
  · subst q; exact s3_5_7_11_13_17_19_31_61_101
  · subst q; exact s3_5_7_11_13_17_19_31_61_373
  · subst q; exact s3_5_7_11_13_17_19_31_61_151
  · subst q; exact s3_5_7_11_13_17_19_31_61_113
  · subst q; exact s3_5_7_11_13_17_19_31_61_227
  · subst q; exact s3_5_7_11_13_17_19_31_61_487

theorem s5_5_7_11_13_17_19_31 : clear 5 32 92897280 50115065 [31,19,17,13,11,7,5] = true := by
  apply glue (xs := [127,47,191,43,131,103,67,101,37,151,113,61]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h
  · subst q; exact s4_5_7_11_13_17_19_31_127
  · subst q; exact s4_5_7_11_13_17_19_31_47
  · subst q; exact s4_5_7_11_13_17_19_31_191
  · subst q; exact s4_5_7_11_13_17_19_31_43
  · subst q; exact s4_5_7_11_13_17_19_31_131
  · subst q; exact s4_5_7_11_13_17_19_31_103
  · subst q; exact s4_5_7_11_13_17_19_31_67
  · subst q; exact s4_5_7_11_13_17_19_31_101
  · subst q; exact s4_5_7_11_13_17_19_31_37
  · subst q; exact s4_5_7_11_13_17_19_31_151
  · subst q; exact s4_5_7_11_13_17_19_31_113
  · subst q; exact s4_5_7_11_13_17_19_31_61

theorem s5_5_7_11_13_17_19_47 : clear 5 48 139345920 75980905 [47,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_43_127 : clear 4 128 16349921280 8828334515 [127,43,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_43_47 : clear 4 48 6131220480 3267178915 [47,43,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_43_103 : clear 4 104 13284311040 7159987835 [103,43,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_43_67 : clear 4 68 8685895680 4657467815 [67,43,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_43_101 : clear 4 102 13028843520 7020958945 [101,43,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_43_113 : clear 4 114 14561648640 7855132285 [113,43,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17_19_43 : clear 5 44 127733760 69514445 [43,19,17,13,11,7,5] = true := by
  apply glue (xs := [127,47,103,67,101,113]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst q; exact s4_5_7_11_13_17_19_43_127
  · subst q; exact s4_5_7_11_13_17_19_43_47
  · subst q; exact s4_5_7_11_13_17_19_43_103
  · subst q; exact s4_5_7_11_13_17_19_43_67
  · subst q; exact s4_5_7_11_13_17_19_43_101
  · subst q; exact s4_5_7_11_13_17_19_43_113

theorem s5_5_7_11_13_17_19_103 : clear 5 104 301916160 166511345 [103,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17_19_67 : clear 5 68 197406720 108313205 [67,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17_19_101 : clear 5 102 296110080 163278115 [101,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_37_127 : clear 4 128 14120386560 7596473885 [127,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_8191 : clear 2 8192 5552361921576960 2924467726825645 [8191,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_1663 : clear 2 1664 1127823515320320 593747995325485 [1663,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_26623 : clear 2 26624 18045176245125120 9505323439296685 [26623,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_571 : clear 2 572 387689333391360 203866569651745 [571,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_2287 : clear 2 2288 1550757333565440 816537381424765 [2287,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_9151 : clear 2 9152 6203029334261760 3267220628516845 [9151,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_36607 : clear 2 36608 24812117337047040 13069953616885165 [36607,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_271 : clear 2 272 184355766927360 96756287873245 [271,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_1087 : clear 2 1088 737423067709440 388096254310765 [1087,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_69631 : clear 2 69632 47195076333404160 24860653435062445 [69631,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_373 : clear 2 374 253489179525120 133173783677935 [373,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_883 : clear 2 884 599156242513920 315261262701385 [883,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_14143 : clear 2 14144 9586499880222720 5049535717311085 [14143,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_4861 : clear 2 4862 3295359333826560 1735543599084295 [4861,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_19447 : clear 2 19448 13181437335306240 6943245499154965 [19447,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_1627 : clear 2 1628 1103423487344640 580894761512065 [1627,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_3847 : clear 2 3848 2608091879178240 1373510846672965 [3847,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_15391 : clear 2 15392 10432367516712960 5495114489509645 [15391,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_21163 : clear 2 21164 14344505335480320 7555916310927985 [21163,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_13837 : clear 2 13838 9379099642429440 4940283229897015 [13837,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_55351 : clear 2 55352 37516398569717760 19762204022405845 [55351,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_32707 : clear 2 32708 22168780973015040 11677519953764665 [32707,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_751 : clear 2 752 509689473269760 268132738718845 [751,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_12031 : clear 2 12032 8155031572316160 4295479333590445 [12031,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_1033 : clear 2 1034 700823025745920 368816403590635 [1033,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_16543 : clear 2 16544 11213168411934720 5906417971539085 [16543,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_39103 : clear 2 39104 26503852610027520 13961111161282285 [39103,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_13441 : clear 2 13442 9110699334696960 4798897657949395 [13441,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_1597 : clear 2 1598 1083090130698240 570183733334215 [1597,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_20773 : clear 2 20774 14080171699077120 7416672944615935 [20773,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_27823 : clear 2 27824 18858510510981120 9933764566410685 [27823,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_38257 : clear 2 38258 25930451952599040 13659060166666915 [38257,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_3301 : clear 2 3302 2238024788213760 1178570133836095 [3301,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_34543 : clear 2 34544 23413182399774720 12333034878249085 [34543,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_47497 : clear 2 47498 32193125799690240 16958056845444715 [47497,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_9397 : clear 2 9398 6369762858762240 3355051059575215 [9397,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s2_5_7_11_13_17_19_37_47_127_37591 : clear 2 37592 25479051435048960 13421275341118645 [37591,127,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_47_127 : clear 3 128 677778554880 357034272595 [127,47,37,19,17,13,11,7,5] = true := by
  apply glue (xs := [8191,1663,26623,571,2287,9151,36607,271,1087,69631,373,883,14143,4861,19447,1627,3847,15391,21163,13837,55351,32707,751,12031,1033,16543,39103,13441,1597,20773,27823,38257,3301,34543,47497,9397,37591]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_8191
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_1663
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_26623
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_571
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_2287
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_9151
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_36607
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_271
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_1087
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_69631
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_373
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_883
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_14143
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_4861
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_19447
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_1627
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_3847
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_15391
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_21163
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_13837
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_55351
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_32707
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_751
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_12031
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_1033
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_16543
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_39103
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_13441
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_1597
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_20773
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_27823
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_38257
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_3301
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_34543
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_47497
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_9397
  · subst q; exact s2_5_7_11_13_17_19_37_47_127_37591

theorem s3_5_7_11_13_17_19_37_47_103 : clear 3 104 550695075840 289563228955 [103,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_47_67 : clear 3 68 360069857280 188356663495 [67,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_47_271 : clear 3 272 1440279429120 761860534435 [271,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_47_373 : clear 3 374 1980384215040 1048612469905 [373,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_17_19_37_47_73 : clear 3 74 391840727040 205224424405 [73,47,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_37_47 : clear 4 48 5295144960 2811293485 [47,37,19,17,13,11,7,5] = true := by
  apply glue (xs := [127,103,67,271,373,73]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst q; exact s3_5_7_11_13_17_19_37_47_127
  · subst q; exact s3_5_7_11_13_17_19_37_47_103
  · subst q; exact s3_5_7_11_13_17_19_37_47_67
  · subst q; exact s3_5_7_11_13_17_19_37_47_271
  · subst q; exact s3_5_7_11_13_17_19_37_47_373
  · subst q; exact s3_5_7_11_13_17_19_37_47_73

theorem s4_5_7_11_13_17_19_37_43 : clear 4 44 4853882880 2572034465 [43,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_37_131 : clear 4 132 14561648640 7835732905 [131,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_37_103 : clear 4 104 11472814080 6160919765 [103,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_37_67 : clear 4 68 7501455360 4007588585 [67,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_37_101 : clear 4 102 11252183040 6041290255 [101,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_17_19_37_73 : clear 4 74 8163348480 4366477115 [73,37,19,17,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_17_19_37 : clear 5 38 110315520 59814755 [37,19,17,13,11,7,5] = true := by
  apply glue (xs := [127,47,43,131,103,67,101,73]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · subst q; exact s4_5_7_11_13_17_19_37_127
  · subst q; exact s4_5_7_11_13_17_19_37_47
  · subst q; exact s4_5_7_11_13_17_19_37_43
  · subst q; exact s4_5_7_11_13_17_19_37_131
  · subst q; exact s4_5_7_11_13_17_19_37_103
  · subst q; exact s4_5_7_11_13_17_19_37_67
  · subst q; exact s4_5_7_11_13_17_19_37_101
  · subst q; exact s4_5_7_11_13_17_19_37_73

theorem s6_5_7_11_13_17_19 : clear 6 20 2903040 1616615 [19,17,13,11,7,5] = true := by
  apply glue (xs := [31,47,43,103,67,101,37]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · subst q; exact s5_5_7_11_13_17_19_31
  · subst q; exact s5_5_7_11_13_17_19_47
  · subst q; exact s5_5_7_11_13_17_19_43
  · subst q; exact s5_5_7_11_13_17_19_103
  · subst q; exact s5_5_7_11_13_17_19_67
  · subst q; exact s5_5_7_11_13_17_19_101
  · subst q; exact s5_5_7_11_13_17_19_37

theorem s6_5_7_11_13_17_29 : clear 6 30 4354560 2467465 [29,17,13,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_13_17_59 : clear 6 60 8709120 5020015 [59,17,13,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_13_17_43 : clear 6 44 6386688 3658655 [43,17,13,11,7,5] = true := by
  decide +kernel

theorem s7_5_7_11_13_17 : clear 7 18 145152 85085 [17,13,11,7,5] = true := by
  apply glue (xs := [31,47,19,29,59,43]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst q; exact s6_5_7_11_13_17_31
  · subst q; exact s6_5_7_11_13_17_47
  · subst q; exact s6_5_7_11_13_17_19
  · subst q; exact s6_5_7_11_13_17_29
  · subst q; exact s6_5_7_11_13_17_59
  · subst q; exact s6_5_7_11_13_17_43

theorem s5_5_7_11_13_19_31_47 : clear 5 48 247726080 138553415 [47,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_19_31_53 : clear 5 54 278691840 156241085 [53,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_19_31_43 : clear 5 44 227082240 126761635 [43,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_19_31_37_47 : clear 4 48 9413591040 5126476355 [47,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_19_31_37_71 : clear 4 72 14120386560 7744251515 [71,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_19_31_37_53 : clear 4 54 10590289920 5780920145 [53,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_19_31_37_43_47 : clear 3 48 414198005760 220438483265 [47,43,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_19_31_37_43_71 : clear 3 72 621297008640 333002815145 [71,43,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_19_31_37_43_53 : clear 3 54 465972756480 248579566235 [53,43,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_19_31_37_43_107 : clear 3 108 931945512960 501849312965 [107,43,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_19_31_37_43_103 : clear 3 104 897429012480 483088590985 [103,43,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_19_31_37_43_61 : clear 3 62 535005757440 286101010195 [61,43,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s3_5_7_11_13_19_31_37_43_73 : clear 3 74 638555258880 342383176135 [73,43,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_19_31_37_43 : clear 4 44 8629125120 4690180495 [43,37,31,19,13,11,7,5] = true := by
  apply glue (xs := [47,71,53,107,103,61,73]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h
  · subst q; exact s3_5_7_11_13_19_31_37_43_47
  · subst q; exact s3_5_7_11_13_19_31_37_43_71
  · subst q; exact s3_5_7_11_13_19_31_37_43_53
  · subst q; exact s3_5_7_11_13_19_31_37_43_107
  · subst q; exact s3_5_7_11_13_19_31_37_43_103
  · subst q; exact s3_5_7_11_13_19_31_37_43_61
  · subst q; exact s3_5_7_11_13_19_31_37_43_73

theorem s4_5_7_11_13_19_31_37_61 : clear 4 62 12159221760 6653511865 [61,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s4_5_7_11_13_19_31_37_73 : clear 4 74 14512619520 7962399445 [73,37,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s5_5_7_11_13_19_31_37 : clear 5 38 196116480 109073965 [37,31,19,13,11,7,5] = true := by
  apply glue (xs := [47,71,53,43,61,73]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · subst q; exact s4_5_7_11_13_19_31_37_47
  · subst q; exact s4_5_7_11_13_19_31_37_71
  · subst q; exact s4_5_7_11_13_19_31_37_53
  · subst q; exact s4_5_7_11_13_19_31_37_43
  · subst q; exact s4_5_7_11_13_19_31_37_61
  · subst q; exact s4_5_7_11_13_19_31_37_73

theorem s5_5_7_11_13_19_31_61 : clear 5 62 319979520 179824645 [61,31,19,13,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_13_19_31 : clear 6 32 5160960 2947945 [31,19,13,11,7,5] = true := by
  apply glue (xs := [47,53,43,37,61]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst q; exact s5_5_7_11_13_19_31_47
  · subst q; exact s5_5_7_11_13_19_31_53
  · subst q; exact s5_5_7_11_13_19_31_43
  · subst q; exact s5_5_7_11_13_19_31_37
  · subst q; exact s5_5_7_11_13_19_31_61

theorem s6_5_7_11_13_19_47 : clear 6 48 7741440 4469465 [47,19,13,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_13_19_53 : clear 6 54 8709120 5040035 [53,19,13,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_13_19_43 : clear 6 44 7096320 4089085 [43,19,13,11,7,5] = true := by
  decide +kernel

theorem s6_5_7_11_13_19_37 : clear 6 38 6128640 3518515 [37,19,13,11,7,5] = true := by
  decide +kernel

theorem s7_5_7_11_13_19 : clear 7 20 161280 95095 [19,13,11,7,5] = true := by
  apply glue (xs := [31,47,53,43,37]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst q; exact s6_5_7_11_13_19_31
  · subst q; exact s6_5_7_11_13_19_47
  · subst q; exact s6_5_7_11_13_19_53
  · subst q; exact s6_5_7_11_13_19_43
  · subst q; exact s6_5_7_11_13_19_37

theorem s7_5_7_11_13_29 : clear 7 30 241920 145145 [29,13,11,7,5] = true := by
  decide +kernel

theorem s7_5_7_11_13_43 : clear 7 44 354816 215215 [43,13,11,7,5] = true := by
  decide +kernel

theorem s8_5_7_11_13 : clear 8 14 8064 5005 [13,11,7,5] = true := by
  apply glue (xs := [31,17,19,29,43]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst q; exact s7_5_7_11_13_31
  · subst q; exact s7_5_7_11_13_17
  · subst q; exact s7_5_7_11_13_19
  · subst q; exact s7_5_7_11_13_29
  · subst q; exact s7_5_7_11_13_43

theorem s9_5_7_11 : clear 9 12 576 385 [11,7,5] = true := by
  apply glue (xs := [31,17,19,29,13]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · subst q; exact s8_5_7_11_31
  · subst q; exact s8_5_7_11_17
  · subst q; exact s8_5_7_11_19
  · subst q; exact s8_5_7_11_29
  · subst q; exact s8_5_7_11_13

theorem s9_5_7_17 : clear 9 18 864 595 [17,7,5] = true := by
  decide +kernel

theorem s9_5_7_19 : clear 9 20 960 665 [19,7,5] = true := by
  decide +kernel

theorem s9_5_7_13 : clear 9 14 672 455 [13,7,5] = true := by
  decide +kernel

theorem s10_5_7 : clear 10 8 48 35 [7,5] = true := by
  apply glue (xs := [11,17,19,13]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · subst q; exact s9_5_7_11
  · subst q; exact s9_5_7_17
  · subst q; exact s9_5_7_19
  · subst q; exact s9_5_7_13

theorem s10_5_11 : clear 10 12 72 55 [11,5] = true := by
  decide +kernel

theorem s11_5 : clear 11 6 6 5 [5] = true := by
  apply glue (xs := [7,11]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · subst q; exact s10_5_7
  · subst q; exact s10_5_11

theorem s11_11 : clear 11 12 12 11 [11] = true := by
  decide +kernel

theorem k12 : clear 12 1 1 1 [] = true := by
  apply glue (xs := [7,5,11]) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · subst q; exact s11_7
  · subst q; exact s11_5
  · subst q; exact s11_11

end U7

namespace U7

theorem residual_support_lower (a : ℕ) (P : Finset ℕ) (ha : 128 ≤ a)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ))
    (hnat : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)) :
    13 ≤ P.card := by
  by_contra! h
  have cert (k : ℕ) (bound : k ≤ 12) : clear k 1 1 1 [] = true := by
    interval_cases k
    · exact k0
    · exact k1
    · exact k2
    · exact k3
    · exact k4
    · exact k5
    · exact k6
    · exact k7
    · exact k8
    · exact k9
    · exact k10
    · exact k11
    · exact k12
  exact exclude_of_clear P.card a P ha hp hnat rfl (cert _ (by omega))
end U7


namespace U7

theorem extract_prefix (k a : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 3 < p ∧ p ∉ ({23, 137, 547} : Finset ℕ))
    (bal : (2^a+1)*256*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))
    (size : k+1 ≤ P.card) :
    ∃ (T : Finset ℕ) (d q : ℕ),
      let N := ∏ p ∈ T, (p+1)
      let D := ∏ p ∈ T, p
      let g := 243*D-128*N
      let b := 128*N + N.divMaxPow 2*d
      P = insert q T ∧ (∀ p ∈ T, p < q) ∧ k ≤ T.card ∧
      d = (q+1).divMaxPow 2 ∧ d ∣ 243*D / N.divMaxPow 2 ∧
      0 < g ∧ g ∣ b ∧ q = b/g := by
  have pne : P.Nonempty := Finset.card_pos.mp (by omega)
  let q := P.max' pne
  let T := P.erase q
  let N := ∏ p ∈ T, (p+1)
  let D := ∏ p ∈ T, p
  let d := (q+1).divMaxPow 2
  have qp : q ∈ P := P.max'_mem pne
  have qT : q ∉ T := Finset.notMem_erase q P
  have pins : P = insert q T := (Finset.insert_erase qp).symm
  have sub : T ⊆ P := Finset.erase_subset q P
  have upper : ∀ p ∈ T, p < q := by
    intro p pp
    exact lt_of_le_of_ne (P.le_max' p (sub pp)) (Finset.mem_erase.mp pp).1
  have size' : k ≤ T.card := by
    dsimp only [T]
    rw [Finset.card_erase_of_mem qp]
    omega
  have qpr := (hp q qp).1
  have q3 := (hp q qp).2.1
  have oddq := qpr.odd_of_ne_two (by omega)
  have oddD : Odd D := by
    have cop : Nat.Coprime 2 D := Nat.coprime_prod_right_iff.mpr fun p pp =>
      Nat.prime_two.coprime_iff_not_dvd.mpr (fun hd =>
        (show p ≠ 2 by have := (hp p (sub pp)).2.1; omega)
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp p (sub pp)).1).mp hd).symm)
    have := Nat.prime_two.coprime_iff_not_dvd.mp cop
    exact ⟨D/2, by omega⟩
  have qN : q.Coprime N := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p pp
    have h := hp p (sub pp)
    have five : 5 ≤ p := by
      rcases h.1.eq_two_or_odd with he | ho <;> omega
    simpa using adjoin_coprime h.1 five qpr (upper p pp) (Nat.coprime_one_right q)
  have hN : 0 < N := Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr (fun _ _ => Nat.succ_ne_zero _))
  have eqn : (2^a+1)*256*(N*(q+1)) = 2^(a+1)*243*(D*q) := by
    rw [pins, Finset.prod_insert qT, Finset.prod_insert qT] at bal
    simpa only [N, D, Nat.mul_comm (q+1) _, Nat.mul_comm q _] using bal
  have dv : d = oddCore (q+1) := by simp [d, oddCore]
  have hd : Odd d := by
    have hc := Nat.prime_two.coprime_iff_not_dvd.mp (oddCore_coprime (q+1)).symm
    rw [← dv] at hc
    exact ⟨d/2, by omega⟩
  have he : q+1 = 2 ^ padicValNat 2 (q+1) * d :=
    (Nat.pow_padicValNat_mul_divMaxPow 2 (q+1)).symm
  have budget := next_odd_dvd (P := ∅) (by simpa using eqn) (by simp) hN qpr hd he qN
  have key := last_prime_eq hN oddD oddq eqn
  rw [← dv] at key
  have ncore : oddCore N = N.divMaxPow 2 := by simp [oddCore, hN.ne']
  rw [ncore] at budget key
  have pos : 0 < 243*D-128*N := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at key
    omega
  refine ⟨T, d, q, pins, upper, size', rfl, budget, pos, ?_, ?_⟩
  · exact ⟨q, key.symm.trans (Nat.mul_comm _ _)⟩
  · exact (Nat.div_eq_of_eq_mul_left pos key.symm).symm

end U7


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H2_R1_H4_R2.H1 := by
  intro a P ha hp bal
  exact U7.extract_prefix 12 a P hp bal
    (U7.residual_support_lower a P ha hp bal)
