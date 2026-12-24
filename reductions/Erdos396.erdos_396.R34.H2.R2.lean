import OMAReductions.R_Erdos396_erdos_396_R34
import Mathlib

/-!
A sieve on a common power family for the termwise formulation of Erdős 396.

A simultaneous power construction bounds the prime divisors above the
width. At primes with enough complete periods a carry sieve discards
at most 36 D (k+1) / 2^u of the parameter rows. At all remaining
primes a single finite interval with a larger surviving fraction would
suffice. The two comparisons refer to the same polynomial and rows.
-/
namespace OMA.R_Erdos396_erdos_396_R34_H2_R2
open Finset
open scoped Classical

/-- A Balog–Wooley type power family, uniform in the base. -/
def H1 : Prop :=
  ∀ g k : ℕ, ∃ A D : ℕ, 0 < A ∧ 0 < D ∧
    ∀ x ≥ k + 3, ∀ i ≤ k, ∀ p : ℕ, p.Prime → k + 1 < p →
      p ∣ A * x ^ D - 1 - i → p ^ g ≤ A * x ^ D - 1

/-- A uniform finite bound on the union of exceptional rows. -/
def H2 : Prop :=
  ∀ k A D u B T : ℕ, 0 < A → 0 < D → 2 ≤ u → k+1 ≤ B → A ≤ B → D ≤ B →
    2^u ≤ B → 0 < T →
    let n := fun t : ℕ => A * (B.factorial ^ (k+1) * (t+k+3)) ^ D - 1
    2^u * ((range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ u ≤ T ∧
        ∃ i ≤ k, (n t).centralBinom.factorization p < (n t - i).factorization p)).card ≤
      36 * D * (k+1) * T

/-- A single finite window suffices for a smooth power family. The required
fraction can decrease exponentially in the cutoff u. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ g : ℕ, 3 ≤ g ∧ ∀ A D : ℕ, 0 < A → 0 < D →
    (∀ x ≥ k + 3, ∀ i ≤ k, ∀ p : ℕ, p.Prime → k + 1 < p →
      p ∣ A * x ^ D - 1 - i → p ^ g ≤ A * x ^ D - 1) →
    ∃ u B T : ℕ, 2 ≤ u ∧ k+1 ≤ B ∧ A ≤ B ∧ D ≤ B ∧ 2^u ≤ B ∧ 0 < T ∧
      let n := fun t : ℕ => A * (B.factorial ^ (k+1) * (t+k+3)) ^ D - 1
      36 * D * (k+1) * T <
        2^u * ((range T).filter (fun t => ∀ p : ℕ, p.Prime → B < p → T < p ^ u →
          p ^ g ≤ n t → ∀ i ≤ k, (n t - i).factorization p ≤ (n t).centralBinom.factorization p)).card

-- The next four valuation lemmas are adapted from the merged reduction
-- Erdos396.erdos_396.R8.H2.R1 in this repository.
lemma descFactorial_ne_zero_of_le {n m : ℕ} (h : m ≤ n) : n.descFactorial m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ]
    exact mul_ne_zero (by omega) (ih (by omega))

lemma descFactorial_factorization_eq_sum {n m : ℕ} (h : m ≤ n) (p : ℕ) :
    (n.descFactorial m).factorization p = ∑ i ∈ Finset.range m, (n - i).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.sum_range_succ, ← ih (by omega),
      Nat.factorization_mul (by omega) (descFactorial_ne_zero_of_le (by omega)),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

lemma factorial_factorization_eq_sum (m p : ℕ) :
    (Nat.factorial m).factorization p = ∑ i ∈ Finset.range m, (i + 1).factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Finset.sum_range_succ, ← ih,
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply, Nat.add_comm]

lemma valuation_sub_eq_of_pow_dvd {p k n i : ℕ} (hp : p.Prime)
    (hik : i ≤ k) (hkn : k < n) (hdvd : p ^ (k + 1) ∣ n + 1) :
    (n - i).factorization p = (i + 1).factorization p := by
  have hilt : i + 1 < p ^ (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
    omega
  have hb_lt : (i + 1).factorization p < k + 1 := by
    by_contra hge
    have hd : p ^ (k + 1) ∣ i + 1 :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hle : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hd
    omega
  have hsum : (n - i) + (i + 1) = n + 1 := by omega
  have hdvd_b : p ^ ((i + 1).factorization p) ∣ (n - i) + (i + 1) :=
    hsum ▸ (pow_dvd_pow p (by omega)).trans hdvd
  have hdvd_b1 : p ^ ((i + 1).factorization p + 1) ∣ (n - i) + (i + 1) :=
    hsum ▸ (pow_dvd_pow p (by omega)).trans hdvd
  have hi_b : p ^ ((i + 1).factorization p) ∣ i + 1 :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
  have hni_b : p ^ ((i + 1).factorization p) ∣ n - i :=
    (Nat.dvd_add_iff_left hi_b).mpr hdvd_b
  have hle1 : (i + 1).factorization p ≤ (n - i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mp hni_b
  have hle2 : (n - i).factorization p ≤ (i + 1).factorization p := by
    by_contra hgt
    have hni_b1 : p ^ ((i + 1).factorization p + 1) ∣ n - i :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
    have hi_b1 : p ^ ((i + 1).factorization p + 1) ∣ i + 1 :=
      (Nat.dvd_add_iff_right hni_b1).mpr hdvd_b1
    have hbad : (i + 1).factorization p + 1 ≤ (i + 1).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp hi_b1
    omega
  exact le_antisymm hle2 hle1

theorem small_carry {p k n : ℕ} (pr : p.Prime) (kn : k<n)
    (place : p^(k+1)∣n+1) : (n.descFactorial (k+1)).factorization p ≤ n.centralBinom.factorization p := by
  rw [descFactorial_factorization_eq_sum (by omega) p]
  have sum : (∑i∈range (k+1),(n-i).factorization p)=∑i∈range (k+1),(i+1).factorization p := by
    apply sum_congr rfl
    intro i hi
    exact valuation_sub_eq_of_pow_dvd pr (by have := mem_range.mp hi; omega) kn place
  rw [sum,←factorial_factorization_eq_sum]
  have dvd := place.trans (Nat.succ_dvd_centralBinom n)
  exact ((Nat.factorization_factorial_le_div_pred pr (k+1)).trans (Nat.div_le_self _ _)).trans
    ((pr.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp dvd)


theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R34.H2 := by
  intro family short middle k
  obtain ⟨g, _, rows⟩ := middle k
  obtain ⟨A,D,ha,hd,smooth⟩ := family g k
  obtain ⟨u,B,T,hu,kb,ab,db,ub,ht,many⟩ := rows A D ha hd smooth
  have late := short k A D u B T ha hd hu kb ab db ub ht
  let M := B.factorial ^ (k+1)
  let n := fun t : ℕ => A * (M * (t+k+3)) ^ D - 1
  let S := (range T).filter (fun t => ∃ p : ℕ, p.Prime ∧ B < p ∧ p ^ u ≤ T ∧
    ∃ i ≤ k, (n t).centralBinom.factorization p < (n t - i).factorization p)
  let G := (range T).filter (fun t => ∀ p : ℕ, p.Prime → B < p → T < p ^ u →
    p ^ g ≤ n t → ∀ i ≤ k, (n t - i).factorization p ≤ (n t).centralBinom.factorization p)
  have nsub : ¬ G ⊆ S := fun sub =>
    (lt_of_le_of_lt (show 2^u * S.card ≤ 36 * D * (k+1) * T from late)
      (show 36 * D * (k+1) * T < 2^u * G.card from many)).not_ge
      (Nat.mul_le_mul_left (2^u) (card_le_card sub))
  obtain ⟨t,tg,ts⟩ := Finset.not_subset.mp nsub
  obtain ⟨ht,ok⟩ := mem_filter.mp tg
  let x := M * (t+k+3)
  have mh : 0 < M := pow_pos (Nat.factorial_pos _) _
  have low : t+k+3 ≤ x := Nat.le_mul_of_pos_left _ mh
  have high : x ≤ A*x^D :=
    (Nat.le_self_pow hd.ne' x).trans (Nat.le_mul_of_pos_left _ ha)
  have kn : k < n t := by change k < A*x^D-1; omega
  have align (p : ℕ) (hp : p.Prime) (pb : p ≤ B) : p^(k+1) ∣ n t+1 := by
    change p^(k+1) ∣ A*x^D-1+1
    rw [Nat.sub_add_cancel (by omega)]
    exact (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos pb) _).trans
      (((dvd_mul_right M (t+k+3)).trans (dvd_pow_self x hd.ne')).trans (dvd_mul_left _ A))
  refine ⟨n t,kn,fun p hp pk => small_carry hp kn (align p hp (by omega)),?_⟩
  intro p hp pk i hi
  have ik : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  by_cases pb : p ≤ B
  · have sum := descFactorial_factorization_eq_sum (show k+1 ≤ n t by omega) p
    apply le_trans _ (small_carry hp kn (align p hp pb))
    rw [sum]
    exact single_le_sum (f := fun j => (n t - j).factorization p) (fun _ _ => Nat.zero_le _) hi
  have bp : B < p := by omega
  by_cases divides : p ∣ n t-i
  · have cap : p^g ≤ n t := smooth x (by omega) i ik p hp (by omega) divides
    rcases le_or_gt (p^u) T with early | moving
    · by_contra! gap
      exact ts (mem_filter.mpr ⟨ht,p,hp,bp,early,i,ik,gap⟩)
    · exact ok p hp bp moving cap i ik
  · rw [Nat.factorization_eq_zero_of_not_dvd divides]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R34_H2_R2
