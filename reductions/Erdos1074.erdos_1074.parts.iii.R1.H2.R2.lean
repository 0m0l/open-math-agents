import OMAReductions.R_Erdos1074_erdos_1074_parts_iii_R1

/-!
# Pillai prime witnesses below the halfway index

The Wilson reflection used by Hardy and Subbarao in the proof of
Theorem 2.1 of *A Modified Problem of Pillai and Some Related Questions*
(2002), https://www.math.ualberta.ca/~subbarao/documents/2002_Pillai.pdf,
pairs an index `m` with `p-1-m`.

Only the smaller index is needed to classify Pillai primes. For a small
odd index, congruence of the factorial to minus one suffices because the
larger partner is also a hit and cannot divide `p-1`. For a small even
index, a minus-one residue must pass the original modulus test. A
plus-one residue yields a larger witness that passes that test. The
middle index always divides `p-1` and cannot serve as a witness.

The two densities in the reduction count primes with a small odd hit
and the disjoint residual primes identified by the even-index tests.
-/

open Finset Nat
open scoped Classical

namespace OMA.R_Erdos1074_erdos_1074_parts_iii_R1_H2_R2

private theorem cast_factorial_step (p a b : ℕ) (h : a = b + 1) :
    (a.factorial : ZMod p) = (a : ZMod p) * (b.factorial : ZMod p) := by
  rw [h, Nat.factorial_succ, Nat.cast_mul]

private theorem factorial_tail (p t : ℕ) (ht : t ≤ p - 1) :
    ((p-1)! : ZMod p) = (-1)^t * ((p-1-t)! : ZMod p) * (t.factorial : ZMod p) := by
  induction t with
  | zero => simp
  | succ t ih =>
      have hdown := cast_factorial_step p (p-1-t) (p-1-(t+1)) (by omega)
      have hup := cast_factorial_step p (t+1) t rfl
      have hsum : ((p-1-t : ℕ) : ZMod p) + ((t+1 : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show p-1-t+(t+1) = p by omega, ZMod.natCast_self]
      have hneg : ((p-1-t : ℕ) : ZMod p) = -((t+1 : ℕ) : ZMod p) := by
        linear_combination hsum
      calc
        _ = (-1)^t * ((p-1-t)! : ZMod p) * (t.factorial : ZMod p) := ih (by omega)
        _ = _ := by
          rw [hdown, hneg, hup, pow_succ (-1 : ZMod p) t]
          ring

private theorem complement_factorial {n p : ℕ} (hp : p.Prime) (hn : n < p) :
    n.factorial + 1 ≡ 0 [MOD p] ↔ ((p-1-n)! : ZMod p) = (-1)^(p-1-n) := by
  letI : Fact p.Prime := ⟨hp⟩
  let d := p - 1 - n
  have hd : p-1-d = n := by dsimp [d]; omega
  have ht := factorial_tail p d (by dsimp [d]; omega)
  rw [hd, ZMod.wilsons_lemma p] at ht
  have hunit : (-1 : ZMod p)^d * (-1)^d = 1 := by
    rw [← mul_pow]
    simp
  change n.factorial + 1 ≡ 0 [MOD p] ↔ (d.factorial : ZMod p) = (-1)^d
  constructor
  · intro hmod
    have hcast : ((n.factorial : ℕ) : ZMod p) + 1 = 0 := by
      have h := (ZMod.natCast_eq_zero_iff (n.factorial+1) p).mpr (Nat.modEq_zero_iff_dvd.mp hmod)
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hfac : (n.factorial : ZMod p) = -1 := by linear_combination hcast
    rw [hfac] at ht
    have hs : (-1 : ZMod p)^d * (d.factorial : ZMod p) = 1 := by
      linear_combination ht
    calc
      (d.factorial : ZMod p) = ((-1)^d * (-1)^d) * (d.factorial : ZMod p) := by rw [hunit, one_mul]
      _ = (-1)^d * ((-1)^d * (d.factorial : ZMod p)) := by ring
      _ = _ := by rw [hs, mul_one]
  · intro he
    rw [he] at ht
    have hfac : (n.factorial : ZMod p) = -1 := by
      calc
        _ = ((-1)^d * (-1)^d) * (n.factorial : ZMod p) := by rw [hunit, one_mul]
        _ = (-1)^d * (n.factorial : ZMod p) * (-1)^d := by ring
        _ = _ := ht.symm
    apply Nat.modEq_zero_iff_dvd.mpr
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, hfac, neg_add_cancel]

private theorem factorial_plus_dvd_iff (p t : ℕ) :
    p ∣ t.factorial+1 ↔ (t.factorial : ZMod p) = -1 := by
  constructor
  · intro h
    have hz := (ZMod.natCast_eq_zero_iff (t.factorial+1) p).mpr h
    rw [Nat.cast_add, Nat.cast_one] at hz
    linear_combination hz
  · intro h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add, Nat.cast_one, h, neg_add_cancel]

private theorem factorial_minus_dvd_iff (p t : ℕ) :
    p ∣ t.factorial-1 ↔ (t.factorial : ZMod p) = 1 := by
  have ht : 1 ≤ t.factorial := Nat.factorial_pos t
  rw [← ZMod.natCast_eq_zero_iff (t.factorial-1) p, Nat.cast_sub ht, Nat.cast_one, sub_eq_zero]

private theorem divisor_above_index {p m : ℕ} (hp : p.Prime) (hdiv : p ∣ m.factorial+1) :
    m < p := by
  by_contra! hle
  have hfac : p ∣ m.factorial := Nat.dvd_factorial hp.pos hle
  exact hp.not_dvd_one ((Nat.dvd_add_right hfac).mp hdiv)

private theorem larger_partner {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (hsmall : 2*t < p-1) (hfac : (t.factorial : ZMod p) = (-1)^t) :
    p ∈ Erdos1074.PillaiPrimes := by
  let m := p-1-t
  have htm : t < m := by dsimp [m]; omega
  have hm : 1 ≤ m := by omega
  have hmp : m < p := by dsimp [m]; omega
  have hsum : m+t = p-1 := by dsimp [m]; omega
  have hback : p-1-m = t := by omega
  have hmod : ¬ p ≡ 1 [MOD m] := by
    intro hc
    have hdiv := (Nat.modEq_iff_dvd' hp.one_le).mp hc.symm
    have hdivsum : m ∣ m+t := by rwa [hsum]
    have hmt : m ∣ t := (Nat.dvd_add_right (dvd_rfl : m ∣ m)).mp hdivsum
    exact Nat.not_dvd_of_pos_of_lt ht htm hmt
  have hfacmod : m.factorial+1 ≡ 0 [MOD p] := (complement_factorial hp hmp).mpr (by
    rw [hback]
    exact hfac)
  exact ⟨hp, m, hm, hmod, Nat.modEq_zero_iff_dvd.mp hfacmod⟩

private def oddHalf (p : ℕ) : Prop :=
  p.Prime ∧ ∃ t : ℕ, 1 ≤ t ∧ Odd t ∧ 2*t < p-1 ∧ p ∣ t.factorial+1

private def evenHalf (p : ℕ) : Prop :=
  p.Prime ∧ ∃ t : ℕ, 1 ≤ t ∧ Even t ∧ 2*t < p-1 ∧
    ((¬ t ∣ p-1 ∧ p ∣ t.factorial+1) ∨ p ∣ t.factorial-1)

private theorem pillai_iff_half (p : ℕ) :
    p ∈ Erdos1074.PillaiPrimes ↔ oddHalf p ∨ evenHalf p := by
  constructor
  · intro h
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact Erdos1074.two_not_mem_pillaiPrimes h
    obtain ⟨hp, m, hm, hmod, hdiv⟩ := h
    have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have hndvd : ¬ m ∣ p-1 := fun h =>
      hmod ((Nat.modEq_iff_dvd' hp.one_le).mpr h).symm
    have hmp := divisor_above_index hp hdiv
    have hmp1 : m < p-1 := by
      by_contra! hge
      have he : m = p-1 := by omega
      exact hndvd (by simpa only [he] using (dvd_rfl : p-1 ∣ p-1))
    let d := p-1-m
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hsum : m+d = p-1 := by dsimp [d]; omega
    have hne : m ≠ d := by
      intro he
      exact hndvd ⟨2, by omega⟩
    by_cases hsmall : 2*m < p-1
    · rcases Nat.even_or_odd m with he | ho
      · exact Or.inr ⟨hp, m, hm, he, hsmall, Or.inl ⟨hndvd, hdiv⟩⟩
      · exact Or.inl ⟨hp, m, hm, ho, hsmall, hdiv⟩
    · have hds : 2*d < p-1 := by omega
      have hpar : d % 2 = m % 2 := by omega
      have hr : (d.factorial : ZMod p) = (-1)^d :=
        (complement_factorial hp hmp).mp (Nat.modEq_zero_iff_dvd.mpr hdiv)
      rcases Nat.even_or_odd m with he | ho
      · have hed : Even d := Nat.even_iff.mpr (hpar.trans (Nat.even_iff.mp he))
        have h1 : (d.factorial : ZMod p) = 1 := by rw [hr, hed.neg_one_pow]
        exact Or.inr ⟨hp, d, hd, hed, hds, Or.inr ((factorial_minus_dvd_iff p d).mpr h1)⟩
      · have hod : Odd d := Nat.odd_iff.mpr (hpar.trans (Nat.odd_iff.mp ho))
        have hm1 : (d.factorial : ZMod p) = -1 := by rw [hr, hod.neg_one_pow]
        exact Or.inl ⟨hp, d, hd, hod, hds, (factorial_plus_dvd_iff p d).mpr hm1⟩
  · intro h
    rcases h with ⟨hp, t, ht, ho, hs, hd⟩ | ⟨hp, t, ht, he, hs, heval⟩
    · apply larger_partner hp ht hs
      rw [ho.neg_one_pow]
      exact (factorial_plus_dvd_iff p t).mp hd
    · rcases heval with h | h
      · exact ⟨hp, t, ht, fun hc => h.1 ((Nat.modEq_iff_dvd' hp.one_le).mp hc.symm), h.2⟩
      · apply larger_partner hp ht hs
        rw [he.neg_one_pow]
        exact (factorial_minus_dvd_iff p t).mp h

private noncomputable def relative (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (((range N).filter P).card : ℝ) / (((range N).filter Nat.Prime).card : ℝ)

private theorem filter_ratio_eq_relative (P : ℕ → Prop) (N : ℕ)
    (dP : DecidablePred P) (dPrime : DecidablePred Nat.Prime) :
    (((@Finset.filter ℕ P dP (range N)).card : ℝ) /
      ((@Finset.filter ℕ Nat.Prime dPrime (range N)).card : ℝ)) = relative P N := by
  unfold relative
  congr 1 <;> congr 1 <;> congr 1 <;> exact Finset.ext (fun _ => by simp only [Finset.mem_filter])

private theorem relative_split (N : ℕ) :
    relative (· ∈ Erdos1074.PillaiPrimes) N =
      relative oddHalf N + relative (fun p => evenHalf p ∧ ¬ oddHalf p) N := by
  let all := (range N).filter (· ∈ Erdos1074.PillaiPrimes)
  let odd := (range N).filter oddHalf
  let even := (range N).filter (fun p => evenHalf p ∧ ¬ oddHalf p)
  let primes := (range N).filter Nat.Prime
  have hset : all = odd ∪ even := by
    ext p
    simp only [all, odd, even, Finset.mem_filter, Finset.mem_union, pillai_iff_half]
    tauto
  have hdis : Disjoint odd even := by
    refine Finset.disjoint_left.mpr fun p hp he => ?_
    exact (Finset.mem_filter.mp he).2.2 (Finset.mem_filter.mp hp).2
  have hall : (all.card : ℝ) / primes.card = relative (· ∈ Erdos1074.PillaiPrimes) N :=
    filter_ratio_eq_relative _ _ _ _
  have hodd : (odd.card : ℝ) / primes.card = relative oddHalf N :=
    filter_ratio_eq_relative _ _ _ _
  have heven : (even.card : ℝ) / primes.card = relative (fun p => evenHalf p ∧ ¬ oddHalf p) N :=
    filter_ratio_eq_relative _ _ _ _
  calc
    _ = (all.card : ℝ) / primes.card := hall.symm
    _ = (odd.card : ℝ) / primes.card + (even.card : ℝ) / primes.card := by
      rw [hset, Finset.card_union_of_disjoint hdis, Nat.cast_add, add_div]
    _ = _ := congrArg₂ (· + ·) hodd heven

/-- The prime-relative ratio for the odd factorial hits below the halfway index. -/
def H1 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    |relative oddHalf m - relative oddHalf n| ≤ 1 / (K : ℝ)

/-- The prime-relative ratio for the remaining even factorial tests. -/
def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
    |relative (fun p => evenHalf p ∧ ¬ oddHalf p) m -
      relative (fun p => evenHalf p ∧ ¬ oddHalf p) n| ≤ 1 / (K : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1074_erdos_1074_parts_iii_R1.H2 := by
  intro hOdd hEven K hK
  obtain ⟨No, ho⟩ := hOdd (2*K) (by omega)
  obtain ⟨Ne, he⟩ := hEven (2*K) (by omega)
  refine ⟨max No Ne, fun m n hm hn => ?_⟩
  have hmo := (le_max_left No Ne).trans hm
  have hno := (le_max_left No Ne).trans hn
  have hme := (le_max_right No Ne).trans hm
  have hne := (le_max_right No Ne).trans hn
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  rw [filter_ratio_eq_relative _ m, filter_ratio_eq_relative _ n, relative_split m, relative_split n]
  let o := relative oddHalf m - relative oddHalf n
  let e := relative (fun p => evenHalf p ∧ ¬ oddHalf p) m -
    relative (fun p => evenHalf p ∧ ¬ oddHalf p) n
  calc
    _ = |o + e| := by
      congr 1
      dsimp [o, e]
      ring
    _ ≤ |o| + |e| := abs_add_le _ _
    _ ≤ 1 / ((2*K : ℕ) : ℝ) + 1 / ((2*K : ℕ) : ℝ) :=
      add_le_add (ho m n hmo hno) (he m n hme hne)
    _ = _ := by push_cast; field_simp [hK0] <;> ring

end OMA.R_Erdos1074_erdos_1074_parts_iii_R1_H2_R2

