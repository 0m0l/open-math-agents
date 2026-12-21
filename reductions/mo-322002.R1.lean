import OMAStatements.S_mo_322002

/-!
# An exact rough-complement sieve for Peter Dukes's restricted Chen problem

Source: https://mathoverflow.net/questions/322002
Credit: @William7743 with Codex. Statement by @zepedroc.

Take p prime in the requested closed interval. Sieve n-p by primes q
strictly below the cube root, omitting divisors of n. The two open
inputs compare a signed sum of progression counts and the number of
prime complements with the same finite local product. The constants
are proposed sufficient margins. No asymptotic estimate is used as a fact.
-/

namespace OMA.R_mo_322002_R1

open Finset OMA.S_mo_322002

/-- A lower bound for an alternating sum of prime progression counts. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    let P := (range n).filter fun p => p.Prime ∧ n ≤ p^3 ∧ p^3 ≤ n^2
    let D := (range n).filter fun q => q.Prime ∧ q^3 < n ∧ ¬ q ∣ n
    let scale := (P.card : ℝ) * ∏ q ∈ D, (1 - 1 / ((q : ℝ) - 1))
    (9/10 : ℝ) * scale ≤ ∑ S ∈ D.powerset, (-1 : ℝ)^S.card *
      ((P.filter fun p => ∀ q ∈ S, p % q = n % q).card : ℝ)

/-- An upper bound for Goldbach pairs with the first prime in the interval. -/
def H2 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    let P := (range n).filter fun p => p.Prime ∧ n ≤ p^3 ∧ p^3 ≤ n^2
    let D := (range n).filter fun q => q.Prime ∧ q^3 < n ∧ ¬ q ∣ n
    let scale := (P.card : ℝ) * ∏ q ∈ D, (1 - 1 / ((q : ℝ) - 1))
    ((P.filter fun p => (n-p).Prime).card : ℝ) ≤ (3/4 : ℝ) * scale

lemma endpoints {n p : ℕ} (hp : p.Prime) (lo : n ≤ p^3) (hi : p^3 ≤ n^2) :
    PrimeInRange n p := by
  refine ⟨hp, ?_, ?_⟩
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), show (1/3 : ℝ) * ↑(3 : ℕ) = 1 by norm_num,
      Real.rpow_one]
    exact_mod_cast lo
  · apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), show (2/3 : ℝ) * ↑(3 : ℕ) = ↑(2 : ℕ) by norm_num,
      Real.rpow_natCast]
    exact_mod_cast hi

lemma interval_nonempty {n : ℕ} (hn : 64 ≤ n) :
    ((range n).filter fun p => p.Prime ∧ n ≤ p^3 ∧ p^3 ≤ n^2).Nonempty := by
  have hs : 8 ≤ n.sqrt := Nat.le_sqrt.mpr hn
  obtain ⟨p, hp, hl, hu⟩ := Nat.exists_prime_lt_and_le_two_mul n.sqrt (by omega)
  have hsquare := Nat.sqrt_le n
  have sm : 8 * n.sqrt ≤ n := (Nat.mul_le_mul_right _ hs).trans hsquare
  refine ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, ?_, ?_⟩⟩
  · calc
      n ≤ n.sqrt.succ * n.sqrt.succ := (Nat.lt_succ_sqrt n).le
      _ ≤ p*p := Nat.mul_le_mul hl hl
      _ ≤ p^3 := by simpa only [pow_two] using Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)
  · calc
      p^3 ≤ (2*n.sqrt)^3 := Nat.pow_le_pow_left hu 3
      _ = (8*n.sqrt)*(n.sqrt*n.sqrt) := by ring
      _ ≤ n*n := Nat.mul_le_mul sm hsquare
      _ = n^2 := by ring

lemma upper_cube {n a b : ℕ} (h : a*b < n) (hb : n ≤ b^3) : a^3 ≤ n^2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  calc
    n * a^3 ≤ b^3 * a^3 := Nat.mul_le_mul_right _ hb
    _ = (a*b)^3 := by ring
    _ ≤ n^3 := Nat.pow_le_pow_left h.le 3
    _ = n*n^2 := by ring

/-- A composite strictly below n whose least factor is at least the
cube root of n is a product of two primes in the original interval. -/
lemma two_primes {n m : ℕ} (ge : 2 ≤ m) (lt : m < n) (hc : ¬ m.Prime)
    (rough : n ≤ m.minFac^3) :
    ∃ a b, m = a*b ∧ PrimeInRange n a ∧ PrimeInRange n b := by
  let a := m.minFac
  have ha : a.Prime := Nat.minFac_prime (by omega)
  obtain ⟨b, eq⟩ := Nat.minFac_dvd m
  change m = a*b at eq
  have ab : a ≤ b := by
    have s : a^2 ≤ m := Nat.minFac_sq_le_self (by omega) hc
    rw [pow_two, eq] at s
    exact Nat.le_of_mul_le_mul_left s ha.pos
  have gb := ha.two_le.trans ab
  have hb : b.Prime := by
    by_contra h
    have lo : a ≤ b.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : b ≠ 1)).two_le
      (dvd_trans (Nat.minFac_dvd b) (show b ∣ m by rw [eq]; exact dvd_mul_left b a))
    have s : a^2 ≤ b := (Nat.pow_le_pow_left lo 2).trans
      (Nat.minFac_sq_le_self (by omega) h)
    have t : a^3 ≤ m := by rw [eq, pow_succ' a 2]; exact Nat.mul_le_mul_left _ s
    exact (not_le.mpr lt) (rough.trans t)
  have lb : n ≤ b^3 := rough.trans (Nat.pow_le_pow_left ab 3)
  have h : a*b < n := eq ▸ lt
  exact ⟨a,b,eq,endpoints ha rough (upper_cube h lb),
    endpoints hb lb (upper_cube (by rwa [mul_comm] : b*a < n) rough)⟩

lemma count_sifted (P D : Finset ℕ) (n : ℕ) :
    (∑ S ∈ D.powerset, (-1 : ℝ)^S.card *
      ((P.filter fun p => ∀ q ∈ S, p % q = n % q).card : ℝ)) =
    ((P.filter fun p => ∀ q ∈ D, p % q ≠ n % q).card : ℝ) := by
  let f (p q : ℕ) := if p % q = n % q then (1 : ℝ) else 0
  have joint (S : Finset ℕ) :
      ((P.filter fun p => ∀ q ∈ S, p % q = n % q).card : ℝ) =
      ∑ p ∈ P, ∏ q ∈ S, f p q := by
    rw [← sum_boole]
    exact sum_congr rfl fun p _ => by simp only [f, prod_ite_zero, prod_const_one]
  simp_rw [joint, mul_sum]
  rw [sum_comm, ← sum_boole]
  refine sum_congr rfl fun p _ => ?_
  have exp := prod_sub (fun _ => (1 : ℝ)) (f p) D
  simp only [prod_const_one, mul_one] at exp
  rw [← exp]
  by_cases h : ∀ q ∈ D, p % q ≠ n % q
  · rw [if_pos h]
    exact prod_eq_one fun q hq => by simp [f, h q hq]
  · rw [if_neg h]
    push Not at h
    obtain ⟨q,hq,e⟩ := h
    exact prod_eq_zero hq (by simp [f,e])

lemma sifted_rep {p n : ℕ} (hn : 64 ≤ n) (pt : p < n) (pr : p.Prime)
    (lo : n ≤ p^3) (hi : p^3 ≤ n^2) (hc : ¬ (n-p).Prime)
    (survives : ∀ q ∈ (range n).filter (fun q => q.Prime ∧ q^3 < n ∧ ¬ q ∣ n),
      p % q ≠ n % q) : HasRepresentation n := by
  have ge : 2 ≤ n-p := by
    by_contra! h
    have a : n ≤ 2*p := by omega
    have b := hi.trans (Nat.pow_le_pow_left a 2)
    have small : p ≤ 4 := Nat.le_of_mul_le_mul_left (by
      calc
        p^2 * p = p^3 := by ring
        _ ≤ (2*p)^2 := b
        _ = p^2 * 4 := by ring) (pow_pos pr.pos 2)
    omega
  have lt : n-p < n := by have := pr.pos; omega
  have rough : n ≤ (n-p).minFac^3 := by
    by_contra! h
    let q := (n-p).minFac
    have pq : q.Prime := Nat.minFac_prime (by omega)
    have dv : q ∣ n-p := Nat.minFac_dvd _
    have qn : q < n := (Nat.le_of_dvd (by omega) dv).trans_lt lt
    have nd : ¬ q ∣ n := by
      intro dn
      have d := (Nat.dvd_sub_iff_right pt.le dn).mp dv
      have eq := (pr.dvd_iff_eq pq.ne_one).mp d
      exact (not_le.mpr h) (by rwa [eq] at lo)
    exact survives q (mem_filter.mpr ⟨mem_range.mpr qn,pq,h,nd⟩)
      ((Nat.modEq_iff_dvd' pt.le).mpr dv)
  obtain ⟨a,b,eq,ha,hb⟩ := two_primes ge lt hc rough
  exact ⟨p,a,b,by omega,endpoints pr lo hi,ha,hb⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_322002.main := by
  rintro ⟨u,hu⟩ ⟨v,hv⟩
  refine ⟨max 64 (max u v), fun n hn he => ?_⟩
  have g : 64 ≤ n := by omega
  let P := (range n).filter fun p => p.Prime ∧ n ≤ p^3 ∧ p^3 ≤ n^2
  let D := (range n).filter fun q => q.Prime ∧ q^3 < n ∧ ¬ q ∣ n
  let scale := (P.card : ℝ) * ∏ q ∈ D, (1 - 1 / ((q : ℝ) - 1))
  have pos : 0 < scale := by
    have nonempty : P.Nonempty := interval_nonempty g
    refine mul_pos (Nat.cast_pos.mpr (card_pos.mpr nonempty)) (prod_pos fun q hq => ?_)
    obtain ⟨_,prime,_,nd⟩ := mem_filter.mp hq
    have gt : 2 < q := lt_of_le_of_ne prime.two_le (by
      rintro rfl
      exact nd (even_iff_two_dvd.mp he))
    have r : (2 : ℝ) < q := by exact_mod_cast gt
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  let R := P.filter fun p => ∀ q ∈ D, p % q ≠ n % q
  let G := P.filter fun p => (n-p).Prime
  have lower : (9/10 : ℝ) * scale ≤ R.card := by
    unfold R
    rw [← count_sifted]
    exact hu n (by omega) he
  have upper : (G.card : ℝ) ≤ (3/4 : ℝ) * scale := hv n (by omega) he
  have diff : ¬ R ⊆ G := by
    intro sub
    have le : (R.card : ℝ) ≤ G.card := by exact_mod_cast card_le_card sub
    linarith
  obtain ⟨p,hr,hg⟩ := not_subset.mp diff
  obtain ⟨hP,avoid⟩ := mem_filter.mp hr
  obtain ⟨hp,pr,lo,hi⟩ := mem_filter.mp hP
  exact sifted_rep g (mem_range.mp hp) pr lo hi
    (fun hc => hg (mem_filter.mpr ⟨hP,hc⟩)) avoid

end OMA.R_mo_322002_R1
