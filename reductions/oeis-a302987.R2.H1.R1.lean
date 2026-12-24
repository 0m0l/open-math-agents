import OMAReductions.R_oeis_a302987_R2

-- Reduction oeis-a302987.R2.H1.R1 of step oeis-a302987.R2.H1
-- Credit: @Hallfred

namespace OMA.R_oeis_a302987_R2_H1_R1

/- Write n = (p+3)/2. Every prime power q^e dividing n divides
3^(q-1)-1: the order of 3^(q-1) modulo q^e divides both q^(e-1)
and p-1, and q cannot divide p-1. Thus an arbitrary product of small
prime powers in n divides a fixed factorial. A single exceptional large
prime is then controlled by the cofactor congruence of the parent. -/

/-- Bound the smaller member of every pair of distinct simple prime factors. -/
def H1 : Prop := ∃ B : ℕ, ∀ n q r : ℕ,
    (2*n-3).Prime → 365 < n → n%2 = 1 → ¬3 ∣ n → 5 ∣ n → ¬25 ∣ n →
    3 ≤ n.primeFactors.card → n ∣ 3^(2*n-4)+1 →
    q.Prime → r.Prime → q < r → q ∣ n → r ∣ n → ¬q^2 ∣ n → ¬r^2 ∣ n → q ≤ B

/-- Bound the repeated prime factors, which satisfy the base-three Wieferich test. -/
def H2 : Prop := ∃ B : ℕ, ∀ n q : ℕ,
    (2*n-3).Prime → 365 < n → n%2 = 1 → ¬3 ∣ n → 5 ∣ n → ¬25 ∣ n →
    3 ≤ n.primeFactors.card → n ∣ 3^(2*n-4)+1 →
    q.Prime → q^2 ∣ n → 3^(q-1) ≡ 1 [MOD q^2] → q ≤ B

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a302987.R2.lean (via LTS Wiki)
-- Generalize repeated_factor_wieferich from squares to every positive exponent.
lemma power_bound {n q j : ℕ} (hn : 365 < n) (ho : n%2=1) (h3 : ¬3 ∣ n)
    (hd : n ∣ 3^(2*n-4)+1) (hp : q.Prime) (hq : q^(j+1) ∣ n) :
    q^(j+1) ≤ 3^(q-1) := by
  have hqn := (dvd_pow_self q (Nat.succ_ne_zero j)).trans hq
  have h2 : q ≠ 2 := by rintro rfl; omega
  have qodd := hp.eq_two_or_odd.resolve_left h2
  have nq : ¬ q ∣ 3 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    exact h3 (this ▸ hqn)
  have heuler := Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr nq).symm.pow_right (j+1))
  rw [Nat.totient_prime_pow_succ hp j, Nat.mul_comm] at heuler
  let z := (3 : ZMod (q^(j+1)))^(q-1)
  have zq : z^(q^j) = 1 := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr heuler
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_mul,z] using he
  have hneg : (3 : ZMod (q^(j+1)))^(2*n-4) = -1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr (hq.trans hd)
    push_cast at zero
    exact eq_neg_of_add_eq_zero_left zero
  have ze : z^(2*n-4) = 1 := by
    dsimp [z]
    rw [← pow_mul, Nat.mul_comm, pow_mul, hneg]
    have he : Even (q-1) := by exact ⟨q/2,by omega⟩
    exact he.neg_one_pow
  have hc : q.Coprime (2*n-4) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have four := Nat.dvd_sub (dvd_mul_of_dvd_right hqn 2) h
    rw [show 2*n-(2*n-4)=2^2 by omega] at four
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow four))
  have ho1 := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one zq) (orderOf_dvd_of_pow_eq_one ze)
  rw [(hc.pow_left j).gcd_eq_one] at ho1
  have zone := orderOf_eq_one_iff.mp (Nat.dvd_one.mp ho1)
  have congr : 3^(q-1) ≡ 1 [MOD q^(j+1)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, z] using zone
  have hgt : 1 < 3^(q-1) := one_lt_pow₀ (by decide) (by have := hp.two_le; omega)
  have hdvd := (Nat.modEq_iff_dvd' hgt.le).mp congr.symm
  exact (Nat.le_of_dvd (by omega) hdvd).trans (Nat.sub_le _ _)

lemma smooth_bound {n m B : ℕ} (hn : 365 < n) (ho : n%2=1) (h3 : ¬3 ∣ n)
    (hd : n ∣ 3^(2*n-4)+1) (hm : m ∣ n)
    (small : ∀ q : ℕ, q.Prime → q ∣ m → q ≤ B) : m ≤ (3^B).factorial := by
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hp hk
  cases k with
  | zero => simp
  | succ j =>
    have h := small q hp ((dvd_pow_self _ (Nat.succ_ne_zero j)).trans hk)
    apply Nat.dvd_factorial (pow_pos hp.pos _)
    exact (power_bound hn ho h3 hd hp (hk.trans hm)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a302987_R2.H1 := by
  rintro ⟨b,hb⟩ ⟨c,hc⟩
  let B := max b c
  let F : ℕ := (3^B).factorial
  let U : ℕ := (3^(2*F)+81)*F
  apply (Set.finite_Iic (2*(U+F))).subset
  intro p hp
  change p ≤ 2*(U+F)
  obtain ⟨⟨prime,large,oddN,no3,no25,div,cof,wie⟩,five,card⟩ := hp
  let n := (p+3)/2
  have split : 2*n = p+3 := by
    have := prime.eq_two_or_odd.resolve_left (by omega)
    dsimp [n]
    omega
  have hn : 365 < n := by omega
  have hprime : (2*n-3).Prime := by rwa [show 2*n-3=p by omega]
  have hd : n ∣ 3^(2*n-4)+1 := by rw [show 2*n-4=p-1 by omega]; exact div
  have simple (q : ℕ) (hq : q.Prime) (hbig : B < q) : ¬ q^2 ∣ n := by
    intro sq
    have le := hc n q hprime hn oddN no3 five no25 card hd hq sq (wie q hq sq)
    exact hbig.not_ge (le.trans (le_max_right _ _))
  have unique (q r : ℕ) (hq : q.Prime) (hr : r.Prime) (dq : q ∣ n) (dr : r ∣ n)
      (lq : B < q) (lr : B < r) (lt : q < r) : False := by
    have le := hb n q r hprime hn oddN no3 five no25 card hd hq hr lt dq dr
      (simple q hq lq) (simple r hr lr)
    exact lq.not_ge (le.trans (le_max_left _ _))
  by_cases ex : ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ B < q
  · obtain ⟨q,hq,dq,lq⟩ := ex
    obtain ⟨t,ht⟩ := dq
    have dt : t ∣ n := ⟨q,ht.trans (Nat.mul_comm _ _)⟩
    have small (r : ℕ) (hr : r.Prime) (dr : r ∣ t) : r ≤ B := by
      by_contra! lr
      rcases lt_trichotomy q r with lt|eq|gt
      · exact unique q r hq hr ⟨t,ht⟩ (dr.trans dt) lq lr lt
      · subst r
        apply simple q hq lq
        rw [sq,ht]
        exact Nat.mul_dvd_mul_left q dr
      · exact unique r q hr hq (dr.trans dt) ⟨t,ht⟩ lr lq gt
    have tB : t ≤ F := smooth_bound hn oddN no3 hd dt small
    have qD := cof q 1 t hq ⟨t,ht⟩ (by rw [pow_one]; exact ht)
    have qB : q ≤ 3^(2*F)+81 := (Nat.le_of_dvd (by positivity) qD).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (by omega)) _)
    have nB : n ≤ U := ht.le.trans (Nat.mul_le_mul qB tB)
    omega
  · have small (q : ℕ) (hq : q.Prime) (dq : q ∣ n) : q ≤ B :=
      le_of_not_gt (fun h => ex ⟨q,hq,dq,h⟩)
    have nB : n ≤ F := smooth_bound hn oddN no3 hd (dvd_refl n) small
    omega

end OMA.R_oeis_a302987_R2_H1_R1
