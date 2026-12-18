import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2
import Mathlib

/-!
Start with the prime p which alone supplies the whole q-adic valuation in
the single-supplier case of #82007. Following a simple-prime chain until a
nonsimple donor is a prior construction of @witeg4. Here the iteration continues
through repeated odd primes whose entire valuation comes from a single source.
If b(x) is the full prime-power block, an odd donor forces 2b(x) ≤ 1+b(r).
All blocks divide n, so the chain reaches the binary component or a repeated
prime with two distinct, strictly partial donors. Both terminal bounds remain open.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2_H2_R1
open Finset

private theorem balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ r ∈ n.primeFactors, (1+r^n.factorization r) = 2*n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne']
  exact hs

/-- At an odd prime, the incoming valuations exactly sum to its valuation in n. -/
private theorem valuation_ledger {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hx : x.Prime) (hx2 : x ≠ 2) :
    ∑ r ∈ n.primeFactors, (1+r^n.factorization r).factorization x = n.factorization x := by
  rw [← Nat.factorization_prod_apply (fun r (_ : r ∈ n.primeFactors) =>
    (by positivity : 1+r^n.factorization r ≠ 0)), balance hn]
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply]
  have nd : ¬ x ∣ 2 := fun hd => hx2 ((Nat.prime_dvd_prime_iff_eq hx Nat.prime_two).mp hd)
  rw [Nat.factorization_eq_zero_of_not_dvd nd, zero_add]

/-- A single incoming factor exhausting the ledger excludes every other source. -/
private theorem saturated {n x p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hx : x.Prime) (hx2 : x ≠ 2) (hp : p ∈ n.primeFactors)
    (hsat : n.factorization x ≤ (1+p^n.factorization p).factorization x) :
    (1+p^n.factorization p).factorization x = n.factorization x ∧
    ∀ r ∈ n.primeFactors, r ≠ p → ¬ x ∣ 1+r^n.factorization r := by
  let f (r : ℕ) := (1+r^n.factorization r).factorization x
  have hsum : ∑ r ∈ n.primeFactors, f r = n.factorization x := valuation_ledger hn hx hx2
  have herase := Finset.sum_erase_add (s := n.primeFactors) f hp
  rw [hsum] at herase
  change n.factorization x ≤ f p at hsat
  refine ⟨by change f p = _; omega, ?_⟩
  intro r hr hrp hd
  have hmem : r ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hrp,hr⟩
  have hle : f r ≤ ∑ z ∈ n.primeFactors.erase p, f z :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (f i)) hmem
  have hpos : 0 < f r := hx.factorization_pos_of_dvd (by positivity) hd
  omega

/-- Unless one shifted factor contains x to its full exponent, two different
sources make strictly positive, strictly partial contributions to its valuation. -/
private theorem donor_alternative {n x : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hx : x ∈ n.primeFactors) (hx2 : x ≠ 2) :
    let e := fun r => n.factorization r
    let b := fun r => r^(e r)
    (∃ r ∈ n.primeFactors, b x ∣ 1+b r ∧
      (∀ s ∈ n.primeFactors, s ≠ r → ¬ x ∣ 1+b s)) ∨
    (2 ≤ e x ∧ ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
      0 < (1+b r).factorization x ∧ (1+b r).factorization x < e x ∧
      0 < (1+b s).factorization x ∧ (1+b s).factorization x < e x) := by
  intro e b
  have xp := Nat.prime_of_mem_primeFactors hx
  have xd := Nat.dvd_of_mem_primeFactors hx
  have hd : x ∣ ∏ r ∈ n.primeFactors, (1+b r) := by
    change x ∣ ∏ r ∈ n.primeFactors, (1+r^n.factorization r)
    rw [balance hn]
    exact dvd_mul_of_dvd_right xd 2
  obtain ⟨r,hr,dr⟩ := ((Nat.prime_iff.mp xp).dvd_finsetProd_iff _).mp hd
  let f (s : ℕ) := (1+b s).factorization x
  by_cases whole : ∃ w ∈ n.primeFactors, e x ≤ f w
  · obtain ⟨w,hw,hwv⟩ := whole
    exact Or.inl ⟨w,hw,(xp.pow_dvd_iff_le_factorization (by positivity)).mpr hwv,
      (saturated hn xp hx2 hw hwv).2⟩
  · have hpartial (w) (hw : w ∈ n.primeFactors) : f w < e x := by
      exact lt_of_not_ge (fun h => whole ⟨w,hw,h⟩)
    have pos : 0 < f r := xp.factorization_pos_of_dvd (by positivity) dr
    have eqn : ∑ s ∈ n.primeFactors, f s = e x := valuation_ledger hn xp hx2
    have hsplit := Finset.sum_erase_add (s := n.primeFactors) f hr
    rw [eqn] at hsplit
    have another : ∃ s ∈ n.primeFactors.erase r, 0 < f s := by
      by_contra! h
      have zero : ∑ s ∈ n.primeFactors.erase r, f s = 0 :=
        Finset.sum_eq_zero (fun s hs => Nat.eq_zero_of_le_zero (h s hs))
      have := hpartial r hr
      omega
    obtain ⟨s,hs,hspos⟩ := another
    obtain ⟨hne,hs⟩ := mem_erase.mp hs
    have vr := hpartial r hr
    exact Or.inr ⟨by omega,r,hr,s,hs,hne.symm,pos,vr,hspos,hpartial s hs⟩

/-- Continue through concentrated repeated powers as well as simple primes.
For two odd blocks a whole incoming valuation makes the next block almost
double. The blocks divide n, so the iteration ends. -/
private theorem weighted_path {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let e := fun r => n.factorization r
    let b := fun r => r^e r
    let full := fun x r : ℕ => b x ∣ 1+b r ∧
      ∀ s ∈ n.primeFactors, s ≠ r → ¬ x ∣ 1+b s
    let edge := fun x r : ℕ => x ∈ n.primeFactors ∧ r ∈ n.primeFactors ∧
      x ≠ 2 ∧ r ≠ 2 ∧ 2*b x ≤ 1+b r ∧ full x r
    ∀ p ∈ n.primeFactors, p ≠ 2 → ∃ z ∈ n.primeFactors, z ≠ 2 ∧
      Relation.ReflTransGen edge p z ∧
      (full z 2 ∨ (2 ≤ e z ∧ ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors, r ≠ s ∧
        0 < (1+b r).factorization z ∧ (1+b r).factorization z < e z ∧
        0 < (1+b s).factorization z ∧ (1+b s).factorization z < e z)) := by
  intro e b full edge
  let ends (z : ℕ) := full z 2 ∨ (2 ≤ e z ∧ ∃ r ∈ n.primeFactors, ∃ s ∈ n.primeFactors,
    r ≠ s ∧ 0 < (1+b r).factorization z ∧ (1+b r).factorization z < e z ∧
    0 < (1+b s).factorization z ∧ (1+b s).factorization z < e z)
  have go (d : ℕ) : ∀ x ∈ n.primeFactors, x ≠ 2 → n-b x = d →
      ∃ z ∈ n.primeFactors, z ≠ 2 ∧ Relation.ReflTransGen edge x z ∧ ends z := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x hx hx2 heq
      rcases donor_alternative hn hx hx2 with ⟨r,hr,hd,hu⟩ | stop
      · have hf : full x r := ⟨hd,hu⟩
        by_cases hr2 : r = 2
        · subst r
          exact ⟨x,hx,hx2,.refl,Or.inl hf⟩
        have xp := Nat.prime_of_mem_primeFactors hx
        have rp := Nat.prime_of_mem_primeFactors hr
        have xo : Odd (b x) := (xp.odd_of_ne_two hx2).pow
        have ro : Odd (b r) := (rp.odd_of_ne_two hr2).pow
        have diff : 1+b r ≠ b x := by
          obtain ⟨i,hi⟩ := xo
          obtain ⟨j,hj⟩ := ro
          omega
        change b x ∣ 1+b r at hd
        obtain ⟨k,hk⟩ := hd
        have kge : 2 ≤ k := by
          by_contra! h
          interval_cases k
          · simp only [Nat.mul_zero] at hk; omega
          · exact diff (by simpa only [Nat.mul_one] using hk)
        have dbl : 2*b x ≤ 1+b r := by rw [hk,Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ kge
        have ev : e x ≠ 0 := (xp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hx)).ne'
        have size : 1 < b x := one_lt_pow₀ xp.one_lt ev
        have cap : b r ≤ n := Nat.le_of_dvd hn.2 (Nat.ordProj_dvd n r)
        obtain ⟨z,hz,hz2,path,last⟩ := ih (n-b r) (by omega) r hr hr2 rfl
        exact ⟨z,hz,hz2,path.head ⟨hx,hr,hx2,hr2,dbl,hf⟩,last⟩
      · exact ⟨x,hx,hx2,.refl,Or.inr stop⟩
  exact fun p hp hp2 => go (n-b p) p hp hp2 rfl


/-- The full-valuation chain reaches the binary shifted factor. -/
def H1 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let e := fun r => n.factorization r
    let b := fun r => r^e r
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ e p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ e p ≠ 1)
    let full := fun x r : ℕ => b x ∣ 1+b r ∧
      ∀ s ∈ n.primeFactors, s ≠ r → ¬ x ∣ 1+b s
    let edge := fun x r : ℕ => x ∈ n.primeFactors ∧ r ∈ n.primeFactors ∧
      x ≠ 2 ∧ r ≠ 2 ∧ 2*b x ≤ 1+b r ∧ full x r
    4 ≤ S.card → ∀ q ∈ R, 5 ≤ q → 2 ≤ e q →
      e q = ∑ s ∈ S.filter (fun s => q ∣ s+1), (s+1).factorization q →
      S.card + R.card ≤ e 2 + 1 → 4 ≤ e 2 →
      (∃ b ∈ S, (∀ s ∈ S, s ≤ b) ∧ b ∣ (2^e 2+1)*∏ r ∈ R, (1+r^e r)) →
      2*q^2 ≤ ∏ s ∈ S.filter (fun s => q ∣ s+1), (s+1) →
      ∀ p ∈ S, 2*q^(e q) ∣ p+1 → 2*q^2 ≤ p+1 →
        (1+p).factorization q = e q →
        (∀ s ∈ n.primeFactors, s ≠ p → ¬ q ∣ 1+s^e s) →
        ∀ z ∈ n.primeFactors, z ≠ 2 → Relation.ReflTransGen edge p z → full z 2 → q ≤ Q


/-- The chain reaches an odd prime receiving two strictly partial valuations. -/
def H2 : Prop :=
  ∃ Q : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let e := fun r => n.factorization r
    let b := fun r => r^e r
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ e p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ e p ≠ 1)
    let full := fun x r : ℕ => b x ∣ 1+b r ∧
      ∀ s ∈ n.primeFactors, s ≠ r → ¬ x ∣ 1+b s
    let edge := fun x r : ℕ => x ∈ n.primeFactors ∧ r ∈ n.primeFactors ∧
      x ≠ 2 ∧ r ≠ 2 ∧ 2*b x ≤ 1+b r ∧ full x r
    4 ≤ S.card → ∀ q ∈ R, 5 ≤ q → 2 ≤ e q →
      e q = ∑ s ∈ S.filter (fun s => q ∣ s+1), (s+1).factorization q →
      S.card + R.card ≤ e 2 + 1 → 4 ≤ e 2 →
      (∃ b ∈ S, (∀ s ∈ S, s ≤ b) ∧ b ∣ (2^e 2+1)*∏ r ∈ R, (1+r^e r)) →
      2*q^2 ≤ ∏ s ∈ S.filter (fun s => q ∣ s+1), (s+1) →
      ∀ p ∈ S, 2*q^(e q) ∣ p+1 → 2*q^2 ≤ p+1 →
        (1+p).factorization q = e q →
        (∀ s ∈ n.primeFactors, s ≠ p → ¬ q ∣ 1+s^e s) →
        ∀ z ∈ n.primeFactors, z ≠ 2 → Relation.ReflTransGen edge p z → 2 ≤ e z → ∀ r ∈ n.primeFactors, ∀ s ∈ n.primeFactors, r ≠ s →
          0 < (1+b r).factorization z → (1+b r).factorization z < e z →
          0 < (1+b s).factorization z → (1+b s).factorization z < e z → q ≤ Q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2.H2 := by
  rintro ⟨Q₁,Hbin⟩ ⟨Q₂,Hrep⟩
  refine ⟨max Q₁ Q₂, ?_⟩
  intro n hn S R hS q hq h5 h2 hsum hcard ha hmax hprod hsing
  obtain ⟨p,hp,hd,hl⟩ := hsing
  obtain ⟨hqn,hq2,hqe⟩ := Finset.mem_filter.mp hq
  obtain ⟨hpn,hp2,hp1⟩ := Finset.mem_filter.mp hp
  have prime := Nat.prime_of_mem_primeFactors hqn
  have dp : q^n.factorization q ∣ 1+p := by
    rw [add_comm]
    exact (dvd_mul_left _ 2).trans hd
  have bound : n.factorization q ≤ (1+p^n.factorization p).factorization q := by
    rw [hp1,pow_one]
    exact (prime.pow_dvd_iff_le_factorization (by positivity)).mp dp
  obtain ⟨hv,hex⟩ := saturated hn prime hq2 hpn bound
  rw [hp1,pow_one] at hv
  obtain ⟨z,hz,hz2,hpath,hend⟩ := weighted_path hn p hpn hp2
  rcases hend with full | ⟨ez,r,hr,s,hs,hrs,hrpos,hrlt,hspos,hslt⟩
  · exact (Hbin n hn hS q hq h5 h2 hsum hcard ha hmax hprod p hp hd hl hv hex z hz hz2
      hpath full).trans (le_max_left Q₁ Q₂)
  · exact (Hrep n hn hS q hq h5 h2 hsum hcard ha hmax hprod p hp hd hl hv hex z hz hz2
      hpath ez r hr s hs hrs hrpos hrlt hspos hslt).trans (le_max_right Q₁ Q₂)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2_H2_R1
