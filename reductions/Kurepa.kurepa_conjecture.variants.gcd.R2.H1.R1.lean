import OMAReductions.R_Kurepa_kurepa_conjecture_variants_gcd_R2
import Mathlib

/-!
# Dyadic bounds on the first occurrence of a Kurepa obstruction

At the integer cutoff n, the product of (2k)^2+1 selects odd primes congruent
to one modulo four. The gcd with n! removes the primes beyond the cutoff.
Taking one more gcd with the sum of the preceding factorials gives D(n).

The prime divisors of D(n) are exactly the offending primes up to n in the
chosen residue class, and D(n) divides D(m) for n ≤ m. A new offending prime
in (n, 2n] must divide the integer jump D(2n)/D(n). This gives a size target
for dyadic jumps beyond a single finite checkpoint. Conversely the midpoint
conjecture forces every D(n) to equal one. The connection from a midpoint
collision to divisibility of the left factorial uses @Pixelstorm44's merged
parent, PR 25910.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R1

open Kurepa OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2

theorem stable_left {n m d : ℕ} (hn : n ≤ m) (hd : d ∣ n.factorial) :
    Nat.ModEq d (left_factorial n) (left_factorial m) := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [left_succ m]
    have hz := (Nat.modEq_zero_iff_dvd.mpr (hd.trans (Nat.factorial_dvd_factorial hm))).symm
    exact ih.trans (by simpa using hz.add_left (left_factorial m))

theorem quadratic_product {p N : ℕ} (hp : p.Prime) (hN : p ≤ N) :
    p ∣ ∏ k ∈ Finset.range N, ((2*k)^2+1) ↔ p%4 = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨k,_,hk⟩
    have ht : p ≠ 2 := by
      rintro rfl
      simp [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod] at hk
    have hz : (((2*k)^2+1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).mpr hk
    push_cast at hz
    have hnot := ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := p) (eq_neg_of_add_eq_zero_left hz)
    have ho := hp.odd_of_ne_two ht
    obtain ⟨s,hs⟩ := ho
    omega
  · intro hmod
    obtain ⟨y,hy⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega : p%4 ≠ 3)
    let x : ZMod p := y / 2
    refine ⟨x.val, Finset.mem_range.mpr (x.val_lt.trans_le hN), ?_⟩
    apply (CharP.cast_eq_zero_iff (ZMod p) p _).mp
    push_cast
    rw [ZMod.natCast_zmod_val]
    have htwo : (2 : ZMod p) ≠ 0 := by
      have hpt : 2 < p := by have := hp.two_le; omega
      change ((2 : ℕ) : ZMod p) ≠ 0
      exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hpt
        ((CharP.cast_eq_zero_iff (ZMod p) p 2).mp h)
    have hx : 2*x = y := by dsimp [x]; field_simp
    rw [hx, pow_two, ← hy]
    ring

theorem prime_support (p N : ℕ) (hp : p.Prime) :
    p ∣ Nat.gcd (left_factorial N) (Nat.gcd N.factorial (∏ k ∈ Finset.range N, ((2*k)^2+1))) ↔
      p ≤ N ∧ p%4 = 1 ∧ p ∣ left_factorial p := by
  rw [Nat.dvd_gcd_iff, Nat.dvd_gcd_iff, hp.dvd_factorial]
  constructor
  · rintro ⟨ha, hle, hprod⟩
    exact ⟨hle,(quadratic_product hp hle).mp hprod,
      ((stable_left hle (Nat.dvd_factorial hp.pos le_rfl)).dvd_iff dvd_rfl).mpr ha⟩
  · rintro ⟨hle,hmod,hdiv⟩
    exact ⟨((stable_left hle (Nat.dvd_factorial hp.pos le_rfl)).dvd_iff dvd_rfl).mp hdiv,
      hle,(quadratic_product hp hle).mpr hmod⟩

theorem divisor_chain {n m : ℕ} (hn : n ≤ m) :
    Nat.gcd (left_factorial n) (Nat.gcd n.factorial (∏ k ∈ Finset.range n, ((2*k)^2+1))) ∣
      Nat.gcd (left_factorial m) (Nat.gcd m.factorial (∏ k ∈ Finset.range m, ((2*k)^2+1))) := by
  let f (k : ℕ) := (2*k)^2+1
  let v := Nat.gcd (left_factorial n) (Nat.gcd n.factorial (∏ k ∈ Finset.range n, f k))
  have hsub : v ∣ Nat.gcd n.factorial (∏ k ∈ Finset.range n, f k) := Nat.gcd_dvd_right _ _
  have hfac := hsub.trans (Nat.gcd_dvd_left _ _)
  exact Nat.dvd_gcd
    (((stable_left hn hfac).dvd_iff dvd_rfl).mp (Nat.gcd_dvd_left _ _))
    (Nat.dvd_gcd (hfac.trans (Nat.factorial_dvd_factorial hn))
      ((hsub.trans (Nat.gcd_dvd_right _ _)).trans
        (Finset.prod_dvd_prod_of_subset _ _ f (Finset.range_mono hn))))

theorem unrestricted_chain {n m : ℕ} (hle : n ≤ m) :
    (left_factorial n).gcd n.factorial ∣ (left_factorial m).gcd m.factorial := by
  have hd : (left_factorial n).gcd n.factorial ∣ n.factorial := Nat.gcd_dvd_right _ _
  exact Nat.dvd_gcd (((stable_left hle hd).dvd_iff dvd_rfl).mp (Nat.gcd_dvd_left _ _))
    (hd.trans (Nat.factorial_dvd_factorial hle))

theorem gcd_interval {N n : ℕ} (hcheck : (left_factorial N).gcd N.factorial = 2)
    (hn : 2 ≤ n) (hle : n ≤ N) : (left_factorial n).gcd n.factorial = 2 := by
  have hbase : (left_factorial 2).gcd (Nat.factorial 2) = 2 := by decide
  exact Nat.dvd_antisymm (hcheck ▸ unrestricted_chain hle) (hbase ▸ unrestricted_chain hn)

theorem prime_jump {N p : ℕ} (hp : p.Prime) (hlo : N < p) (hhi : p ≤ 2*N)
    (hm : p%4 = 1) (hbad : p ∣ left_factorial p) :
    let D (n : ℕ) := (left_factorial n).gcd
      (n.factorial.gcd (∏ k ∈ Finset.range n, ((2*k)^2+1)))
    p ∣ D (2*N) / D N ∧ p ≤ D (2*N) / D N := by
  let D (n : ℕ) := (left_factorial n).gcd
    (n.factorial.gcd (∏ k ∈ Finset.range n, ((2*k)^2+1)))
  have hpos (n : ℕ) : 0 < D n :=
    Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos n))
  have hstep : D N ∣ D (2*N) := divisor_chain (by omega)
  have hold : ¬ p ∣ D N := fun h => (not_le_of_gt hlo) ((prime_support p N hp).mp h).1
  have hnew : p ∣ D (2*N) := (prime_support p (2*N) hp).mpr ⟨hhi,hm,hbad⟩
  rw [← Nat.mul_div_cancel' hstep] at hnew
  have hq := (hp.dvd_mul.mp hnew).resolve_left hold
  exact ⟨hq, Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (hpos _) hstep) (hpos N)) hq⟩

/-- The product of all witnessed offending primes in one dyadic interval divides
the jump, so its size also bounds their number. -/
theorem count_in_block (N : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ N < p ∧ p ≤ 2*N ∧ p%4 = 1 ∧ p ∣ left_factorial p) :
    let D (n : ℕ) := (left_factorial n).gcd
      (n.factorial.gcd (∏ k ∈ Finset.range n, ((2*k)^2+1)))
    (∏ p ∈ S, p) ∣ D (2*N)/D N ∧ (N+1)^S.card ≤ D (2*N)/D N := by
  let D (n : ℕ) := (left_factorial n).gcd
    (n.factorial.gcd (∏ k ∈ Finset.range n, ((2*k)^2+1)))
  let Q := D (2*N)/D N
  have hpos (n : ℕ) : 0 < D n :=
    Nat.gcd_pos_of_pos_right _ (Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos n))
  have hQ : 0 < Q := Nat.div_pos
    (Nat.le_of_dvd (hpos _) (divisor_chain (by omega : N ≤ 2*N))) (hpos N)
  have hs : S ⊆ Q.primeFactors := by
    intro p hp
    obtain ⟨h,hl,hu,hm,hbad⟩ := hS p hp
    exact Nat.mem_primeFactors.mpr ⟨h,(prime_jump h hl hu hm hbad).1,hQ.ne'⟩
  have hprod : (∏ p ∈ S, p) ∣ Q :=
    (Finset.prod_dvd_prod_of_subset _ _ (fun k : ℕ => k) hs).trans (Nat.prod_primeFactors_dvd Q)
  refine ⟨hprod, ?_⟩
  calc
    (N+1)^S.card = ∏ _ ∈ S, (N+1) := by simp
    _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => (hS p hp).2.1
    _ ≤ Q := Nat.le_of_dvd hQ hprod


/-- A newly occurring bad prime cannot be absorbed by any earlier cutoff. -/
def H1 : Prop := ∀ N p : ℕ, p.Prime → N < p → p ≤ 2*N → p%4 = 1 → p ∣ left_factorial p →
  let D (n : ℕ) := (left_factorial n).gcd
    (n.factorial.gcd (∏ k ∈ Finset.range n, ((2*k)^2+1)))
  p ∣ D (2*N) / D N ∧ p ≤ D (2*N) / D N

/-- The single finite checkpoint covers every earlier integer by divisibility. -/
def H2 : Prop := (left_factorial (2^16)).gcd ((2^16 : ℕ).factorial) = 2

/-- A bound on the size of each later jump, with no prime tests in the assertion. -/
def H3 : Prop :=
  let D (n : ℕ) := (left_factorial n).gcd
    (n.factorial.gcd (∏ k ∈ Finset.range n, ((2*k)^2+1)))
  ∀ k : ℕ, 16 ≤ k → D (2^(k+1)) / D (2^k) ≤ 2^k

theorem jump_estimate : H1 := fun _ _ => prime_jump

theorem main : H1 → H2 → H3 → OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2.H1 := by
  intro jump firstBlock size r hp hc
  let p := 4*r+1
  have hprime : p.Prime := hp
  let : Fact p.Prime := ⟨hprime⟩
  have heq : 2*r + 2*r + 1 = p := by dsimp [p]; omega
  have hbad := (midpoint_collision_iff p (2*r) heq).mp hc
  have hmod : p%4 = 1 := by dsimp [p]; omega
  have hpt : 2 < p := by have := hprime.two_le; omega
  by_cases hs : p ≤ 2^16
  · have hcheck := gcd_interval firstBlock hpt.le hs
    have hd : p ∣ (left_factorial p).gcd p.factorial :=
      Nat.dvd_gcd hbad (Nat.dvd_factorial hprime.pos le_rfl)
    rw [hcheck] at hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) hpt hd
  · let k := (p-1).log2
    have hpos : p-1 ≠ 0 := by omega
    have hle : 16 ≤ k := (Nat.le_log2 hpos).mpr (by omega)
    have hlo : 2^k < p := by have := Nat.log2_self_le hpos; change 2^(p-1).log2 < p; omega
    have hhi : p ≤ 2^(k+1) := by
      have h := Nat.lt_log2_self (n := p-1)
      change p ≤ 2^((p-1).log2+1)
      omega
    have hd := jump (2^k) p hprime hlo (by simpa only [pow_succ, Nat.mul_comm] using hhi) hmod hbad
    have hu := size k hle
    rw [show 2^(k+1) = 2*2^k by rw [pow_succ,Nat.mul_comm]] at hu
    exact (not_le_of_gt hlo) (hd.2.trans hu)

theorem clean_cutoffs (h : OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2.H1) (N : ℕ) :
    (left_factorial N).gcd (N.factorial.gcd
      (∏ k ∈ Finset.range N, ((2*k)^2+1))) = 1 := by
  by_contra hx
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hx
  obtain ⟨_,hm,hl⟩ := (prime_support p N hp).mp hdiv
  obtain ⟨r,hr⟩ : ∃ r : ℕ, p = 4*r+1 := ⟨p/4,by omega⟩
  subst p
  let : Fact (4*r+1).Prime := ⟨hp⟩
  exact h r hp ((midpoint_collision_iff (4*r+1) (2*r) (by omega)).mpr hl)

theorem growth_of_midpoint (h : OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2.H1) : H3 := by
  intro k _
  change (left_factorial (2^(k+1))).gcd _ / (left_factorial (2^k)).gcd _ ≤ 2^k
  rw [clean_cutoffs h,clean_cutoffs h]
  exact Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) k)

theorem growth_iff (firstBlock : H2) : H3 ↔ OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2.H1 :=
  ⟨main jump_estimate firstBlock, growth_of_midpoint⟩

end OMA.R_Kurepa_kurepa_conjecture_variants_gcd_R2_H1_R1

