import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @para1lel

namespace ChainCyclotomic

private theorem cyclo {A : Type*} [CommRing A] {x : A} (h : x^2-x+1=0) :
    x^6=1 ∧ (x^5)^2-x^5+1=0 := by
  constructor
  · linear_combination (x^4+x^3-x-1)*h
  · linear_combination (x^8+x^7-x^5-x^4-x^3+x+1)*h

theorem obstruct {r m v o : ℕ} (hr : 0 < r) (hm : 2 ≤ m) (hv : v=1 ∨ v=5)
    (hmod : m%6=v) (ho : o+1=2^(r*m)) : ¬ (2^(r*v)*o+1).Prime := by
  let x := 2^r
  have hx : 2 ≤ x := Nat.le_pow hr
  let D := x*(x-1)+1
  have hd : 1 < D := by dsimp [D]; nlinarith [Nat.sub_add_cancel (show 1 ≤ x by omega)]
  have hD : D ≤ x^2 := by dsimp [D]; nlinarith [Nat.sub_add_cancel (show 1 ≤ x by omega)]
  have hle : x^2 ≤ o+1 := by rw [ho,pow_mul]; exact Nat.pow_le_pow_right (by omega) hm
  have hv0 : 0 < v := by rcases hv with h|h <;> omega
  have he : 2 ≤ 2^(r*v) := Nat.le_pow (Nat.mul_pos hr hv0)
  have hlt : D < 2^(r*v)*o+1 := by nlinarith
  intro hp
  have hdvd : D ∣ 2^(r*v)*o+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    let z : ZMod D := x
    have hz : z^2-z+1=0 := by
      have h : (D : ZMod D) = 0 := ZMod.natCast_self D
      change ((x*(x-1)+1 : ℕ) : ZMod D)=0 at h
      push_cast [Nat.cast_sub (show 1 ≤ x by omega)] at h
      change (x : ZMod D)^2-x+1=0
      linear_combination h
    obtain ⟨h6,h5⟩ := cyclo hz
    have hmz : z^m=z^v := by
      calc z^m = z^(6*(m/6)+m%6) := by rw [Nat.div_add_mod]
           _ = z^v := by rw [pow_add,pow_mul,h6,one_pow,one_mul,hmod]
    have hco : (o : ZMod D)+1=z^v := by
      rw [← hmz]; change (o : ZMod D)+1=(2^r : ℕ)^m
      simpa using congrArg (fun n : ℕ => (n : ZMod D)) (ho.trans (pow_mul 2 r m))
    rw [pow_mul]; change ((x^v*o+1 : ℕ) : ZMod D)=0
    push_cast
    change z^v*(o : ZMod D)+1=0
    have hzv : (z^v)^2-z^v+1=0 := by rcases hv with hv|hv <;> subst v <;> simp_all only [pow_one]
    linear_combination hzv + z^v*hco
  exact ((Nat.dvd_prime hp).mp hdvd).elim (by omega) (by omega)

theorem run_lt {r m v o L : ℕ} (hr : 0 < r) (hm : 2 ≤ m) (hv : v=1 ∨ v=5)
    (hmod : m%6=v) (ho : o+1=2^(r*m))
    (run : ∀ e, 1 ≤ e → e ≤ L → (2^e*o+1).Prime) : L < r*v := by
  by_contra! h
  apply obstruct hr hm hv hmod ho
  exact run _ (Nat.mul_pos hr (by rcases hv with h|h <;> omega)) h
end ChainCyclotomic

namespace ChainDyadic

theorem obstruction {k m o L : ℕ} (hk : 0<k) (hm : Odd m) (ho : o+1=2^(k*m))
    (run : ∀ e, 1 ≤ e → e ≤ L → (2^e*o+1).Prime) (hm3 : 3 ≤ m) : L+1 < 2*k := by
  by_contra! h
  let e := 2*k-1
  have he : e+1=2*k := by dsimp [e]; omega
  have hp := run e (by omega) (by omega)
  let x := 2^k
  let D := x+1
  have hx : 2 ≤ x := Nat.le_pow hk
  have large : x^2 ≤ o+1 := by rw [ho,pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have pos : 1 < D := by dsimp [D]; omega
  have scale : 1 ≤ 2^e := Nat.one_le_two_pow
  have lt : D < 2^e*o+1 := by dsimp [D]; nlinarith
  have hd : D ∣ 2^e*o+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have neg : (2 : ZMod D)^k = -1 := by
      apply eq_neg_of_add_eq_zero_left
      have hd : (((2^k+1 : ℕ) : ZMod D)) = 0 := ZMod.natCast_self D
      push_cast at hd
      exact hd
    have z : (o : ZMod D)+1 = -1 := by
      have hh := congrArg (fun n : ℕ => (n : ZMod D)) ho
      simpa [pow_mul,neg,hm.neg_one_pow] using hh
    have z2 : (2 : ZMod D)^e * 2=1 := by
      rw [←pow_succ,he,mul_comm 2 k,pow_mul,neg]; norm_num
    push_cast
    linear_combination (2:ZMod D)^e*z-z2
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

theorem power_dvd {j o L a : ℕ} (hj : 0<j) (h315 : 315∣j) (ho : o+1=2^j)
    (run : ∀ e, 1≤e → e≤L → (2^e*o+1).Prime) (ha : 2^a≤L+1) : 2^a∣j := by
  let v := j.factorization 2
  let k := 2^v
  let m := ordCompl[2] j
  have eq : k*m=j := Nat.ordProj_mul_ordCompl_eq_self j 2
  have hm : ¬2∣m := Nat.not_dvd_ordCompl (by decide) hj.ne'
  have odd : Odd m := Nat.not_even_iff_odd.mp (by simpa only [even_iff_two_dvd] using hm)
  have hc : Nat.Coprime 315 k := by
    apply Nat.Coprime.pow_right
    decide
  have d : 315∣m := hc.dvd_of_dvd_mul_left (eq ▸ h315)
  have hm3 : 3 ≤ m := by
    have hmpos : 0 < m := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh, Nat.mul_zero] at eq
      omega
    have := Nat.le_of_dvd hmpos d
    omega
  have bound := obstruction (k := k) (by dsimp [k]; positivity) odd (eq ▸ ho) run hm3
  have hav : a ≤ v := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0<2) (show v+1 ≤ a by omega)
    rw [pow_succ] at hpow
    dsimp [k] at bound
    omega
  exact (pow_dvd_pow 2 hav).trans ⟨m,eq.symm⟩
end ChainDyadic

namespace ChainLocalSieve

/-- The residues that survive sieving the first `L` members of the chain at `p`. -/
def AllowedResidue (p L r : ℕ) : Prop :=
  ∀ e ∈ Finset.Icc 1 L, (2 : ZMod p) ^ e * ((2 : ZMod p) ^ r - 1) + 1 ≠ 0

instance (p L r : ℕ) : Decidable (AllowedResidue p L r) :=
  inferInstanceAs (Decidable (∀ e ∈ Finset.Icc 1 L,
    (2 : ZMod p) ^ e * ((2 : ZMod p) ^ r - 1) + 1 ≠ 0))

private theorem cast_o {p o j : ℕ} (hj : o + 1 = 2 ^ j) :
    (o : ZMod p) = (2 : ZMod p) ^ j - 1 := by
  have h := congrArg (fun n : ℕ => (n : ZMod p)) hj
  push_cast at h
  exact eq_sub_of_add_eq h

private theorem pow_mod_period {p d j : ℕ} (hperiod : (2 : ZMod p) ^ d = 1) :
    (2 : ZMod p) ^ (j % d) = (2 : ZMod p) ^ j := by
  calc
    _ = (2 : ZMod p) ^ (j % d) * ((2 : ZMod p) ^ d) ^ (j / d) := by
      rw [hperiod, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

/-- A prime chain whose first member exceeds `p` survives the sieve at `p`. Any positive
period of `2` modulo `p` can be used to compute the residue of `j`. -/
theorem allowedResidue_of_prime_chain {p d T o j L : ℕ}
    (hp : 1 < p) (hperiod : (2 : ZMod p) ^ d = 1)
    (hT : T ≤ L) (hj : o + 1 = 2 ^ j) (hlarge : p < 2 * o + 1)
    (hchain : ∀ e, 1 ≤ e → e ≤ L → (2 ^ e * o + 1).Prime) :
    AllowedResidue p T (j % d) := by
  intro e he hzero
  obtain ⟨he₁, he₂⟩ := Finset.mem_Icc.mp he
  have hprime := hchain e he₁ (he₂.trans hT)
  have hpow : 2 ≤ 2 ^ e := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) he₁
  have hbound := hlarge.trans_le (Nat.add_le_add_right (Nat.mul_le_mul_right o hpow) 1)
  rw [pow_mod_period hperiod, ← cast_o hj] at hzero
  have hdiv : p ∣ 2 ^ e * o + 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    exact hzero)
  rcases (Nat.dvd_prime hprime).mp hdiv with h | h <;> omega

/-- Once the chain covers a full period, the sieve is exactly the exclusion of `1 - 2^r`
from the subgroup generated by `2`. Its elements are the `d`th roots of unity. -/
theorem allowedResidue_iff_pow_ne_one {p d L r : ℕ} [Fact p.Prime]
    (hroot : IsPrimitiveRoot (2 : ZMod p) d) (hd : 0 < d) (hL : d ≤ L) :
    AllowedResidue p L r ↔ (1 - (2 : ZMod p) ^ r) ^ d ≠ 1 := by
  let x : ZMod p := 2
  let y : ZMod p := 1 - x ^ r
  have heq (e : ℕ) : x ^ e * (x ^ r - 1) + 1 = 0 ↔ x ^ e * y = 1 := by
    dsimp [y]
    constructor <;> intro h <;> linear_combination -h
  change (∀ e ∈ Finset.Icc 1 L, x ^ e * (x ^ r - 1) + 1 ≠ 0) ↔ y ^ d ≠ 1
  constructor
  · intro hall hy
    have hyne : y ≠ 0 := by
      intro hz
      rw [hz, zero_pow hd.ne'] at hy
      exact zero_ne_one hy
    have hyinv : y⁻¹ ^ d = 1 := by rw [inv_pow, hy, inv_one]
    let _ : NeZero d := ⟨hd.ne'⟩
    obtain ⟨i, hi, hxi⟩ := hroot.eq_pow_of_pow_eq_one hyinv
    obtain ⟨e, he₁, he₂, hxe⟩ : ∃ e, 1 ≤ e ∧ e ≤ d ∧ x ^ e = y⁻¹ := by
      by_cases hi₀ : i = 0
      · refine ⟨d, hd, le_rfl, ?_⟩
        rw [hroot.pow_eq_one, ← hxi, hi₀, pow_zero]
      · exact ⟨i, by omega, hi.le, hxi⟩
    apply hall e (Finset.mem_Icc.mpr ⟨he₁, he₂.trans hL⟩) ((heq e).mpr ?_)
    rw [hxe, inv_mul_cancel₀ hyne]
  · intro hy e _ hz
    apply hy
    have h := congrArg (fun z : ZMod p => z ^ d) ((heq e).mp hz)
    rw [mul_pow, pow_right_comm x e d, hroot.pow_eq_one, one_pow, one_mul, one_pow] at h
    exact h

/-- If `2` generates the nonzero residues and the prime chain covers `p - 1` exponents,
then `p` divides `o` and `p - 1` divides `j`. -/
theorem primitive_prime_obstruction {p o j L : ℕ} [Fact p.Prime]
    (hroot : IsPrimitiveRoot (2 : ZMod p) (p - 1)) (hL : p - 1 ≤ L)
    (hj : o + 1 = 2 ^ j) (hlarge : p < 2 * o + 1)
    (hchain : ∀ e, 1 ≤ e → e ≤ L → (2 ^ e * o + 1).Prime) :
    p ∣ o ∧ p - 1 ∣ j := by
  have hp : Nat.Prime p := Fact.out
  have hd : 0 < p - 1 := by have := hp.two_le; omega
  have hs := allowedResidue_of_prime_chain hp.one_lt hroot.pow_eq_one hL hj hlarge hchain
  have hmask := (allowedResidue_iff_pow_ne_one hroot hd le_rfl).mp hs
  rw [pow_mod_period hroot.pow_eq_one] at hmask
  have hz : 1 - (2 : ZMod p) ^ j = 0 := by
    by_contra hne
    exact hmask (ZMod.pow_card_sub_one_eq_one hne)
  have hjpow : (2 : ZMod p) ^ j = 1 := (sub_eq_zero.mp hz).symm
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp (by rw [cast_o hj, hjpow, sub_self]),
    hroot.dvd_of_pow_eq_one j hjpow⟩

private theorem mod_dvd_of_dvd {g d j : ℕ} (hgd : g ∣ d) (hgj : g ∣ j) :
    g ∣ j % d := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  rw [Nat.mod_mod_of_dvd _ hgd, Nat.mod_eq_zero_of_dvd hgj]

/-- Sieving at `2^a + 1` upgrades `a ∣ j` to `2*a ∣ j` once the chain reaches exponent
`2*a - 1`. This also applies when the modulus is composite. -/
theorem double_dvd_of_prime_chain {a o j L : ℕ} (ha : 2 ≤ a) (hjpos : 0 < j)
    (haj : a ∣ j) (hL : 2 * a - 1 ≤ L) (hj : o + 1 = 2 ^ j)
    (hchain : ∀ e, 1 ≤ e → e ≤ L → (2 ^ e * o + 1).Prime) : 2 * a ∣ j := by
  let p := 2 ^ a + 1
  have hpow : 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha
  have hpow' : 2 ^ a ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_dvd hjpos haj)
  have hp : 1 < p := by dsimp [p]; omega
  have hlarge : p < 2 * o + 1 := by dsimp [p]; omega
  have hneg : (2 : ZMod p) ^ a = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [p, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using ZMod.natCast_self p
  have hperiod : (2 : ZMod p) ^ (2 * a) = 1 := by
    rw [mul_comm 2 a, pow_mul, hneg]
    ring
  have hmask := allowedResidue_of_prime_chain hp hperiod hL hj hlarge hchain
  have ha₂ : a ∣ 2 * a := dvd_mul_left _ _
  have hlt := Nat.mod_lt j (show 0 < 2 * a by omega)
  obtain ⟨m, hm⟩ := mod_dvd_of_dvd ha₂ haj
  have hm₂ : m < 2 := Nat.lt_of_mul_lt_mul_left (by rwa [← hm, mul_comm a 2])
  apply Nat.dvd_iff_mod_eq_zero.mpr
  interval_cases m
  · simpa using hm
  · have hr : j % (2 * a) = a := by simpa using hm
    have hzero := hmask (2 * a - 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    rw [hr, hneg] at hzero
    exfalso
    apply hzero
    calc
      _ = 1 - (2 : ZMod p) ^ (2 * a - 1 + 1) := by rw [pow_succ]; ring
      _ = 0 := by rw [show 2 * a - 1 + 1 = 2 * a by omega, hperiod, sub_self]

private theorem masked_residue {p d g T o j L : ℕ} {mask : Finset ℕ}
    (hp : 1 < p) (hbound : p ≤ 1260) (hd : 0 < d)
    (hperiod : (2 : ZMod p) ^ d = 1) (hgd : g ∣ d) (hg : g ∣ 1260)
    (hcert : ∀ r ∈ Finset.range d, g ∣ r → AllowedResidue p T r → r ∈ mask)
    (hT : T ≤ L) (hjpos : 0 < j) (hjbase : 1260 ∣ j) (hj : o + 1 = 2 ^ j)
    (hchain : ∀ e, 1 ≤ e → e ≤ L → (2 ^ e * o + 1).Prime) : j % d ∈ mask := by
  have hjge := Nat.le_of_dvd hjpos hjbase
  have hpow := j.lt_two_pow_self
  have hlarge : p < 2 * o + 1 := by omega
  exact hcert _ (Finset.mem_range.mpr (Nat.mod_lt _ hd))
    (mod_dvd_of_dvd hgd (hg.trans hjbase))
    (allowedResidue_of_prime_chain hp hperiod hT hj hlarge hchain)

set_option maxRecDepth 4096 in
/-- Sieve masks at `23` and `47` for chains starting with `o + 1 = 2^j`. -/
theorem short_masks_1260 {o j L : ℕ} (hjpos : 0 < j) (hjbase : 1260 ∣ j)
    (hL : 19 ≤ L) (hj : o + 1 = 2 ^ j)
    (hchain : ∀ e, 1 ≤ e → e ≤ L → (2 ^ e * o + 1).Prime) :
    j % 11 ∈ ({0, 1, 2, 5, 7, 8} : Finset ℕ) ∧
    j % 23 ∈ ({0, 1, 2, 3, 6, 10, 12, 14, 15, 16, 18, 19} : Finset ℕ) := by
  constructor
  · exact masked_residue (p := 23) (g := 1) (T := 8) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      hjpos hjbase hj hchain
  · exact masked_residue (p := 47) (g := 1) (T := 19) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hL
      hjpos hjbase hj hchain

private theorem forced_period {p d g T o j L : ℕ}
    (hp : 1 < p) (hbound : p ≤ 1260) (hd : 0 < d)
    (hperiod : (2 : ZMod p) ^ d = 1) (hgd : g ∣ d) (hg : g ∣ 1260)
    (hcert : ∀ r ∈ Finset.range d, g ∣ r → AllowedResidue p T r → r ∈ ({0} : Finset ℕ))
    (hT : T ≤ L) (hjpos : 0 < j) (hjbase : 1260 ∣ j) (hj : o + 1 = 2 ^ j)
    (hchain : ∀ e, 1 ≤ e → e ≤ L → (2 ^ e * o + 1).Prime) : d ∣ j := by
  apply Nat.dvd_iff_mod_eq_zero.mpr
  simpa only [Finset.mem_singleton] using
    masked_residue hp hbound hd hperiod hgd hg hcert hT hjpos hjbase hj hchain

set_option maxRecDepth 4096 in
/-- Successive divisibility constraints from sieving at `17, 257, 65537, 53, 59, 67, 83`. -/
theorem moduli_1260 {o j L : ℕ} (hjpos : 0 < j) (hjbase : 1260 ∣ j)
    (hL : 28 ≤ L) (hj : o + 1 = 2 ^ j)
    (hchain : ∀ e, 1 ≤ e → e ≤ L → (2 ^ e * o + 1).Prime) :
    5040 ∣ j ∧ (31 ≤ L → 10080 ∣ j) ∧ (49 ≤ L → 131040 ∣ j) ∧
    (53 ≤ L → 3800160 ∣ j) ∧ (64 ≤ L → 41801760 ∣ j) ∧
    (78 ≤ L → 1713872160 ∣ j) := by
  have h8 : 8 ∣ j := double_dvd_of_prime_chain (a := 4) (by decide) hjpos
    ((by decide : 4 ∣ 1260).trans hjbase) (by omega) hj hchain
  have h16 : 16 ∣ j := double_dvd_of_prime_chain (a := 8) (by decide) hjpos
    h8 (by omega) hj hchain
  have h31 (h : 31 ≤ L) : 10080 ∣ j := by
    have h32 : 32 ∣ j := double_dvd_of_prime_chain (a := 16) (by decide) hjpos
      h16 h hj hchain
    exact Nat.lcm_dvd hjbase h32
  have h49 (h : 49 ≤ L) : 131040 ∣ j := by
    have h52 : 52 ∣ j := forced_period (p := 53) (g := 4) (T := 49) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
      hjpos hjbase hj hchain
    exact Nat.lcm_dvd (h31 (by omega)) h52
  have h53 (h : 53 ≤ L) : 3800160 ∣ j := by
    have h58 : 58 ∣ j := forced_period (p := 59) (g := 2) (T := 53) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
      hjpos hjbase hj hchain
    exact Nat.lcm_dvd (h49 (by omega)) h58
  have h64 (h : 64 ≤ L) : 41801760 ∣ j := by
    have h66 : 66 ∣ j := forced_period (p := 67) (g := 6) (T := 64) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
      hjpos hjbase hj hchain
    exact Nat.lcm_dvd (h53 (by omega)) h66
  have h78 (h : 78 ≤ L) : 1713872160 ∣ j := by
    have h82 : 82 ∣ j := forced_period (p := 83) (g := 2) (T := 78) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) h
      hjpos hjbase hj hchain
    exact Nat.lcm_dvd (h64 (by omega)) h82
  exact ⟨Nat.lcm_dvd hjbase h16, h31, h49, h53, h64, h78⟩

end ChainLocalSieve

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R1_H2_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro j o s hjpos hdiv ho run
  obtain ⟨r,hr⟩ := ((by decide : 7 ∣ 1260).trans hdiv)
  have hrpos : 0 < r := by omega
  have hrepr : o+1 = 2^(r*7) := by simpa only [Nat.mul_comm r 7, ←hr] using ho
  have hh := ChainCyclotomic.run_lt (r := r) (m := 7) (v := 1) hrpos (by decide) (Or.inl rfl) (by decide) hrepr run
  have bounds := ChainLocalSieve.moduli_1260 hjpos hdiv (by omega) ho run
  refine ⟨by omega, bounds.1, ?_, bounds.2.2.2.2.2⟩
  intro v hv
  exact ChainDyadic.power_dvd hjpos ((by decide : 315 ∣ 1260).trans hdiv) ho run hv
