import OMAStatements.S_oeis_a049096
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic

/-!
# An effective squarefree sieve for A049096

Credit: @wanghaozong88. Robert Israel's 2015 characterization is available at
https://oeis.org/A049096/a049096.pdf . The LTS board and its failure note
0b20feb17b9a6d75ee64803e identified the qualitative Wieferich obstruction.
The sieve here gives explicit uniform constants and a conditional numerical
bound. The lower bound uses the 660-period certificate of LTS receipt 79779.

For primes through 2^20, an independent integer sieve gives the upper bound
243030123341 / 10^12 for the union. Start with residues 3 mod 6, 10 mod 20,
and 55 mod 110. For each other odd prime with even order D modulo p^2, put
g = gcd(D,660). Count the unused residues h from 0 through 659 congruent
to D/2 modulo g. Add h*g/(660*D), rounded upward to a multiple of 10^(-12).
The finite arithmetic remains a separate kernel obligation. The unbounded
Wieferich subsum is an open hypothesis. The ordinary-prime sieve is proved
in the accompanying contribution.
-/


namespace A049096Density

/-- A congruence certificate for a prime square dividing an exponential term. -/
lemma not_squarefree_progression (p d r k : ℕ) (hp : p.Prime)
    (hd : 2 ^ d ≡ 1 [MOD p * p]) (hr : 2 ^ r + 1 ≡ 0 [MOD p * p])
    (hk : k % d = r) : ¬ Squarefree (2 ^ k + 1) := by
  intro hs
  apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
  apply Nat.modEq_zero_iff_dvd.mp
  have he : k = r + d * (k / d) := by
    simpa only [hk] using (Nat.mod_add_div k d).symm
  calc
    2 ^ k + 1 = 2 ^ r * (2 ^ d) ^ (k / d) + 1 := by
      conv_lhs => rw [he, pow_add, pow_mul]
    _ ≡ 2 ^ r * 1 ^ (k / d) + 1 [MOD p * p] :=
      ((hd.pow (k / d)).mul_left _).add_right 1
    _ ≡ 0 [MOD p * p] := by simpa using hr

lemma progression_union (k : ℕ)
    (h : k % 6 = 3 ∨ k % 20 = 10 ∨ k % 110 = 55) :
    ¬ Squarefree (2 ^ k + 1) := by
  rcases h with h | h | h
  · exact not_squarefree_progression 3 6 3 k (by decide) (by decide) (by decide) h
  · exact not_squarefree_progression 5 20 10 k (by decide) (by decide) (by decide) h
  · exact not_squarefree_progression 11 110 55 k (by decide) (by decide) (by decide) h

set_option maxRecDepth 4096 in
lemma count_certified_periods (t : ℕ) :
    147 * t ≤ Nat.count (fun k : ℕ => ¬ Squarefree (2 ^ k + 1)) (660 * t) := by
  let P := fun k : ℕ => k % 6 = 3 ∨ k % 20 = 10 ∨ k % 110 = 55
  have count_one : Nat.count P 660 = 147 := by decide
  have count_blocks (u : ℕ) : 147 * u ≤ Nat.count P (660 * u) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.mul_succ, Nat.mul_succ, Nat.count_add]
      apply Nat.add_le_add ih
      rw [← count_one]
      apply Nat.count_mono_left
      intro k _ hk
      dsimp [P] at hk ⊢
      omega
  exact (count_blocks t).trans (Nat.count_mono_left fun k _ hk => progression_union k hk)

end A049096Density

namespace A049096Density

open Filter Topology

/-- If the count has positive density, the one-based enumeration has reciprocal slope. -/
lemma nth_inverse_density (p : ℕ → Prop) [DecidablePred p] (hi : (Set.ofPred p).Infinite)
    {d : ℝ} (hd : 0 < d)
    (hlim : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => (Nat.nth p (n - 1) : ℝ) / n) atTop (𝓝 d⁻¹) := by
  have ht : Tendsto (Nat.nth p) atTop atTop := (Nat.nth_strictMono hi).tendsto_atTop
  have hcount : Tendsto (fun n : ℕ => (n : ℝ) / Nat.nth p n) atTop (𝓝 d) := by
    simpa only [Function.comp_def, Nat.count_nth_of_infinite hi] using hlim.comp ht
  have hone : Tendsto (fun n : ℕ => 1 / (Nat.nth p n : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht
  have hnext : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / Nat.nth p n) atTop (𝓝 d) := by
    simpa only [add_zero, add_div, Pi.add_apply] using hcount.add hone
  apply (tendsto_add_atTop_iff_nat 1).mp
  simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, inv_div] using hnext.inv₀ hd.ne'

/-- Sampling at multiples of the common period passes the finite density certificate to the limit. -/
lemma density_lower_of_blocks (p : ℕ → Prop) [DecidablePred p] {d : ℝ}
    (hblocks : ∀ t : ℕ, 147 * t ≤ Nat.count p (660 * t))
    (hlim : Tendsto (fun n : ℕ => (Nat.count p n : ℝ) / n) atTop (𝓝 d)) :
    (49 : ℝ) / 220 ≤ d := by
  have ht : Tendsto (fun t : ℕ => 660 * t) atTop atTop :=
    (show StrictMono (fun t : ℕ => 660 * t) from fun _ _ h => by dsimp; omega).tendsto_atTop
  apply ge_of_tendsto (hlim.comp ht)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with t htpos
  change (49 : ℝ) / 220 ≤ (Nat.count p (660 * t) : ℝ) / (660 * t : ℕ)
  have pos : 0 < ((660 * t : ℕ) : ℝ) := by exact_mod_cast (show 0 < 660 * t by omega)
  apply (le_div_iff₀ pos).mpr
  have hcast : 147 * (t : ℝ) ≤ (Nat.count p (660 * t) : ℝ) := by exact_mod_cast hblocks t
  push_cast
  linarith

end A049096Density



namespace SquarefreeLimits
open Filter Topology Finset

lemma capped_periodic (B k : ℕ) : (fun B k : ℕ => ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ B ∧ p^2 ∣ 2^k+1) B (k + (B^2).factorial) ↔ (fun B k : ℕ => ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ B ∧ p^2 ∣ 2^k+1) B k := by
  have h (p : ℕ) (hp : p.Prime) (hne : p ≠ 2) (hle : p ≤ B) :
      (p^2 ∣ 2^(k+(B^2).factorial)+1) ↔ p^2 ∣ 2^k+1 := by
    have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm)
    have ht : (p^2).totient ∣ (B^2).factorial := Nat.dvd_factorial
      (Nat.totient_pos.mpr (pow_pos hp.pos 2)) ((Nat.totient_le _).trans (Nat.pow_le_pow_left hle 2))
    obtain ⟨v,hv⟩ := ht
    have hmod := (Nat.ModEq.pow_totient (hcop.pow_right 2)).pow v
    rw [hv,pow_add,pow_mul]
    have hfinal := (hmod.mul_left (2^k)).add_right 1
    simpa using hfinal.dvd_iff (dvd_refl (p^2))
  constructor <;> rintro ⟨p,hp,hne,hle,hit⟩
  · exact ⟨p,hp,hne,hle,(h p hp hne hle).mp hit⟩
  · exact ⟨p,hp,hne,hle,(h p hp hne hle).mpr hit⟩

lemma periodic_density (P : ℕ → Prop) (T : ℕ) (hT : 0 < T)
    (hper : ∀ k, P (k+T) ↔ P k) : Tendsto ((fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n) P) atTop (𝓝 ((fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n) P T)) := by
  classical
  let ratio := fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n
  change Tendsto (ratio P) atTop (𝓝 (ratio P T))
  have shift (u k : ℕ) : P (u*T+k) ↔ P k := by
    induction u with
    | zero => simp
    | succ u ih => simpa [Nat.succ_mul,add_assoc,add_comm,add_left_comm] using (hper (u*T+k)).trans ih
  have step (u k : ℕ) : Nat.count P (u*T+k) = Nat.count P (u*T)+Nat.count P k := by
    rw [Nat.count_add]
    congr 1
    apply congrArg (fun f : ℕ → Prop => @Nat.count f (Classical.decPred f) k)
    funext j
    exact propext (shift u j)
  have block (u : ℕ) : Nat.count P (u*T) = u*Nat.count P T := by
    induction u with
    | zero => simp
    | succ u ih => rw [Nat.succ_mul,step,ih,Nat.succ_mul]
  have approx (n : ℕ) : |(Nat.count P n : ℝ) - (n:ℝ)*ratio P T| ≤ T := by
    let u := n/T
    let k := n%T
    have split : n = u*T+k := by simpa [u,k,Nat.mul_comm,add_comm] using (Nat.mod_add_div n T).symm
    have hcount := step u k
    rw [← split,block] at hcount
    have hr : 0 ≤ ratio P T := by unfold ratio; positivity
    have h1 : ratio P T ≤ 1 := by
      apply (div_le_one (by exact_mod_cast hT : 0 < (T:ℝ))).mpr
      exact_mod_cast (Nat.count_le P (n := T))
    have hval : (T:ℝ)*ratio P T = Nat.count P T := by
      unfold ratio
      field_simp
    have hnreal : (n:ℝ) = (u:ℝ)*T+k := by exact_mod_cast split
    have hcountreal : (Nat.count P n:ℝ) = (u:ℝ)*Nat.count P T+Nat.count P k := by exact_mod_cast hcount
    have hk : k ≤ T := (Nat.mod_lt _ hT).le
    have hcountle : (Nat.count P k:ℝ) ≤ k := by exact_mod_cast (Nat.count_le P (n := k))
    have hkreal : (k:ℝ) ≤ T := by exact_mod_cast hk
    rw [hnreal,hcountreal,add_mul,mul_assoc,hval]
    apply abs_le.mpr
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k : (0:ℝ)≤k),hkreal,
        (Nat.cast_nonneg (Nat.count P k) : (0:ℝ)≤Nat.count P k)]
    · nlinarith only [hcountle,hkreal,mul_nonneg (Nat.cast_nonneg k) hr]
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ (tendsto_const_div_atTop_nhds_zero_nat (T:ℝ))
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  rw [Real.dist_eq]
  change |(Nat.count P n : ℝ)/n-ratio P T| ≤ _
  rw [show (Nat.count P n:ℝ)/n-ratio P T =
      ((Nat.count P n:ℝ)-n*ratio P T)/n by field_simp,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (approx n) hp.le





theorem has_limit_of_approx (f : ℕ → ℝ)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ (g : ℕ → ℝ) (d : ℝ), Tendsto g atTop (𝓝 d) ∧
      ∀ n, g n ≤ f n ∧ f n ≤ g n + ε) :
    ∃ d : ℝ, Tendsto f atTop (𝓝 d) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨g,d,hg,ha⟩ := ha (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := (Metric.tendsto_atTop.mp hg) (ε/3) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  have hm' := hN m hm
  have hn' := hN n hn
  rw [Real.dist_eq,abs_lt] at hm' hn' ⊢
  obtain ⟨hml,hmu⟩ := ha m
  obtain ⟨hnl,hnu⟩ := ha n
  constructor <;> linarith

/-- Uniformly bounded finite sums of nonnegative weights have uniformly
small tails. Choose a finite sum within ε of their supremum. -/
theorem finite_tail {w : ℕ → ℝ} {b : ℝ}
    (h : ∀ s : Finset ℕ, ∑ p ∈ s, w p ≤ b) {ε : ℝ} (he : 0 < ε) :
    ∃ B : ℕ, ∀ s : Finset ℕ, (∀ p ∈ s, B < p) → ∑ p ∈ s, w p ≤ ε := by
  let A := Set.range (fun s : Finset ℕ => ∑ p ∈ s, w p)
  have hb : BddAbove A := ⟨b, by rintro _ ⟨s,rfl⟩; exact h s⟩
  have hne : A.Nonempty := ⟨_,⟨∅,rfl⟩⟩
  obtain ⟨x,⟨t,rfl⟩,hclose⟩ := exists_lt_of_lt_csSup hne (show sSup A - ε < sSup A by linarith)
  refine ⟨t.sup id,fun s hs => ?_⟩
  have hd : Disjoint t s := Finset.disjoint_left.mpr (fun {p} ht hp =>
    (not_lt_of_ge (Finset.le_sup (f := id) ht)) (hs p hp))
  have hmax : (∑ p ∈ t ∪ s, w p) ≤ sSup A := le_csSup hb ⟨_,rfl⟩
  rw [Finset.sum_union hd] at hmax
  linarith



theorem limit_from_budget (P : ℕ → Prop) (C : ℕ → ℕ → Prop) (E : ℕ → Prop) (v : ℕ → ℝ) (T : ℕ → ℕ)
    (sub : ∀ B k, C B k → P k)
    (per : ∀ B, Tendsto ((fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n) (C B)) atTop (𝓝 ((fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n) (C B) (T B))))
    (bound : ∀ M N : ℕ, 1024 ≤ M → ∀ e : ℝ, 0 ≤ e →
      (∀ s : Finset ℕ, (∀ p ∈ s, M^2 < p ∧ E p) → ∑ p ∈ s, v p ≤ e) →
        (fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n) P N ≤ (fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n) (C (M^2)) N + 4/(M:ℝ) + 2*e)
    (initial : (fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n) (C (2^20)) (T (2^20)) ≤ 61/250)
    (budget : ∀ s : Finset ℕ, (∀ p ∈ s, 2^20 < p ∧ E p) → ∑ p ∈ s, v p ≤ 1/1024) :
    ∃ d : ℝ, d < 1/4 ∧ Tendsto ((fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n) P) atTop (𝓝 d) := by
  classical
  let ratio := fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n

  let w := fun p : ℕ => if 2^20 < p ∧ E p then v p else 0
  have wh (s : Finset ℕ) : ∑ p ∈ s, w p ≤ 1/1024 := by
    have h := budget (s.filter fun p => 2^20 < p ∧ E p) (fun p hp => (mem_filter.mp hp).2)
    simpa [w,sum_filter] using h
  have lower (B n : ℕ) : ratio (C B) n ≤ ratio P n := by
    letI : DecidablePred P := Classical.decPred _
    letI : DecidablePred (C B) := Classical.decPred _
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact_mod_cast Nat.count_mono_left (n := n) (fun k _ hk => sub B k hk)
  obtain ⟨d,hd⟩ := has_limit_of_approx (ratio P) (fun ε he => by
    obtain ⟨B,hB⟩ := finite_tail wh (show 0 < ε/4 by positivity)
    have hz := tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)
    obtain ⟨M,hM,hLarge,hsmall⟩ := ((eventually_ge_atTop 1024).and
      ((eventually_ge_atTop B).and ((tendsto_order.mp hz).2 (ε/2) (by positivity)))).exists
    have hcut : 2^20 ≤ M^2 := by nlinarith
    have hBm : B ≤ M^2 := by nlinarith
    refine ⟨ratio (C (M^2)),_,per _,fun n => ⟨lower _ _,?_⟩⟩
    apply (bound M n hM (ε/4) (by positivity) (fun s hs => ?_)).trans
    · linarith
    · have hh := hB s (fun p hp => lt_of_le_of_lt hBm (hs p hp).1)
      have heq : ∑ p ∈ s, v p = ∑ p ∈ s, w p := sum_congr rfl (fun p hp =>
        (if_pos ⟨lt_of_le_of_lt hcut (hs p hp).1,(hs p hp).2⟩).symm)
      rwa [heq])
  refine ⟨d,?_,hd⟩
  have hfixed : ∀ n, ratio P n ≤ ratio (C (2^20)) n + 4/1024 + 2*(1/1024) := fun n => by
    simpa only [show (1024:ℕ)^2 = 2^20 by decide,Nat.cast_ofNat] using
      bound 1024 n (by decide) (1/1024) (by norm_num) (by
        intro s hs
        exact budget s (fun p hp => by simpa only [show (1024:ℕ)^2=2^20 by decide] using hs p hp))
  have hu := le_of_tendsto_of_tendsto' hd (((per (2^20)).add_const (4/1024)).add_const (2*(1/1024))) hfixed
  linarith only [hu,initial]



end SquarefreeLimits

namespace OMA.R_oeis_a049096_R2
open Filter Topology Finset

/-- A quantitative sieve for ordinary primes. The exceptional primes enter
through their reciprocal orders in arbitrary finite tail samples. -/
def H1 : Prop :=
  let R := fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n
  let C := fun B k : ℕ => ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ B ∧ p^2 ∣ 2^k+1
  let E := fun p : ℕ => p.Prime ∧ (2 : ZMod (p^2))^(p-1) = 1 ∧ ∃ k : ℕ, p^2 ∣ 2^k+1
  let v := fun p : ℕ => (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
  ∀ M N : ℕ, 1024 ≤ M → ∀ e : ℝ, 0 ≤ e →
    (∀ s : Finset ℕ, (∀ p ∈ s, M^2 < p ∧ E p) → ∑ p ∈ s, v p ≤ e) →
    R (fun k : ℕ => ¬ Squarefree (2^k+1)) N ≤ R (C (M^2)) N + 4/(M:ℝ) + 2*e

/-- The bounded sieve through 2^20 uses residue classes. The factorial is
a common period, so this integer inequality concerns one finite sample. -/
def H2 : Prop :=
  let C := fun B k : ℕ => ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ B ∧ p^2 ∣ 2^k+1
  let B : ℕ := 2^20
  let T := (B^2).factorial
  250 * @Nat.count (C B) (Classical.decPred _) T ≤ 61*T

/-- A uniform bound on finite subsums over the remaining contributing
base-two Wieferich primes. -/
def H3 : Prop :=
  let E := fun p : ℕ => p.Prime ∧ (2 : ZMod (p^2))^(p-1) = 1 ∧ ∃ k : ℕ, p^2 ∣ 2^k+1
  let v := fun p : ℕ => (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
  ∀ s : Finset ℕ, (∀ p ∈ s, 2^20 < p ∧ E p) → ∑ p ∈ s, v p ≤ 1/1024


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a049096.main := by
  classical
  intro sieve initial exceptional
  let R := fun (P : ℕ → Prop) (n : ℕ) => ((@Nat.count P (Classical.decPred P) n : ℕ) : ℝ) / n
  let C := fun B k : ℕ => ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≤ B ∧ p^2 ∣ 2^k+1
  let E := fun p : ℕ => p.Prime ∧ (2 : ZMod (p^2))^(p-1) = 1 ∧ ∃ k : ℕ, p^2 ∣ 2^k+1
  let v := fun p : ℕ => (1 : ℝ) / (orderOf (2 : ZMod p) : ℝ)
  let P := fun k : ℕ => ¬ Squarefree (2^k+1)
  let T := fun B : ℕ => (B^2).factorial
  have sub (B k : ℕ) : C B k → P k := by
    rintro ⟨p,hp,_,_,hit⟩ hs
    exact Nat.squarefree_iff_prime_squarefree.mp hs p hp (by simpa [pow_two] using hit)
  have per (B : ℕ) : Tendsto (R (C B)) atTop (𝓝 (R (C B) (T B))) :=
    SquarefreeLimits.periodic_density (C B) (T B) (Nat.factorial_pos _) (SquarefreeLimits.capped_periodic B)
  have hinit : R (C (2^20)) (T (2^20)) ≤ 61/250 := by
    let X := @Nat.count (C (2^20)) (Classical.decPred _) (T (2^20))
    have hcount : 250*X ≤ 61*T (2^20) := initial
    have hpos : 0 < T (2^20) := Nat.factorial_pos _
    change (X:ℝ)/(T (2^20):ℝ) ≤ 61/250
    apply (div_le_div_iff₀ (by exact_mod_cast hpos) (by norm_num)).mpr
    exact_mod_cast (by simpa only [Nat.mul_comm X 250] using hcount : X*250 ≤ 61*T (2^20))
  obtain ⟨d,hu,hd⟩ := SquarefreeLimits.limit_from_budget P C E v T sub per sieve hinit exceptional
  have hi : (Set.ofPred P).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    exact ⟨6*k+3, A049096Density.progression_union _ (Or.inl (by omega)),by omega⟩
  letI : DecidablePred P := Classical.decPred P
  have blocks : ∀ t : ℕ, 147*t ≤ @Nat.count P (Classical.decPred P) (660*t) := fun t => by
    convert A049096Density.count_certified_periods t using 1
    exact congrArg (fun dec : DecidablePred P => @Nat.count P dec (660*t)) (Subsingleton.elim _ _)
  have floor := A049096Density.density_lower_of_blocks P blocks hd
  have hpos : 0 < d := by linarith only [floor]
  have recip : d⁻¹ ≤ (220:ℝ)/49 := by
    rw [inv_eq_one_div,div_le_iff₀ hpos]
    linarith only [floor]
  refine ⟨d⁻¹,?_,by linarith only [recip],?_⟩
  · rw [inv_eq_one_div,lt_div_iff₀ hpos]
    linarith only [hu]
  · simpa only [OMA.S_oeis_a049096.a,P] using A049096Density.nth_inverse_density P hi hpos hd

end OMA.R_oeis_a049096_R2
