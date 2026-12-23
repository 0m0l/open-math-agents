import OMAReductions.R_oeis_a379442_R1

/-!
# Propagating prime cofactors in A379442

A compatible step from x to y lifts to a step from x*t to y*r for distinct
primes t,r larger than both bases. If terms x*t occur for unbounded primes t,
every sufficiently large prime r forces y*r to occur: an unused y*r would
bound the greedy successor at arbitrarily late indices, violating injectivity.

This splits the problem into finding one recurrent family of semiprimes and
a finite path problem independent of the sequence. The latter has candidate
paths c, c²p, cp², p, p² for distinct primes c,p and c, c² for equal primes.
The propagation idea and paths were described in team note 1261516.
-/

-- Credit: @mrcoven94
-- uses note #1261516

namespace OMA.R_oeis_a379442_R1_H1_R2

open OMA.S_oeis_a379442

private theorem successor_grows {a : ℕ → ℕ} (ha : IsA379442 a) (b : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, b < a (n+1) := by
  have distinct {i j : ℕ} (hij : i < j) : a (i+1) ≠ a (j+1) := by
    by_cases hj : 3 ≤ j+1
    · exact (ha.2.2 (j+1) hj).1.2.1 (i+1) (by omega) (by omega)
    · have : i = 0 := by omega
      have : j = 1 := by omega
      subst_vars
      simp [ha.1, ha.2.1]
  have hi : Function.Injective (fun n : ℕ => a (n+1)) := by
    intro i j heq
    rcases lt_trichotomy i j with h | h | h
    · exact (distinct h heq).elim
    · exact h
    · exact (distinct h heq.symm).elim
  exact Filter.tendsto_atTop_atTop.mp hi.nat_tendsto_atTop (b+1)

private theorem lift_diff {x y t r : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h : ExpDiffOne x y) (ht : t.Prime) (hr : r.Prime)
    (hxr : x < r) (hyr : y < r) (hrt : r < t) :
    ExpDiffOne (x*t) (y*r) := by
  intro q hq hd
  rw [Nat.factorization_mul hx.ne' ht.ne_zero, Nat.factorization_mul hy.ne' hr.ne_zero,
    Finsupp.add_apply, Finsupp.add_apply]
  by_cases hqt : q = t
  · subst q
    simp [Nat.factorization_eq_zero_of_lt (hxr.trans hrt),
      Nat.factorization_eq_zero_of_lt (hyr.trans hrt), Nat.factorization_eq_zero_of_lt hrt,
      ht.factorization_self]
  by_cases hqr : q = r
  · subst q
    have hnd : ¬ r ∣ t := fun d => hqt ((Nat.prime_dvd_prime_iff_eq hr ht).mp d)
    simp [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.factorization_eq_zero_of_lt hxr,
      Nat.factorization_eq_zero_of_lt hyr, hr.factorization_self]
  have hnt : ¬ q ∣ t := fun d => hqt ((Nat.prime_dvd_prime_iff_eq hq ht).mp d)
  have hnr : ¬ q ∣ r := fun d => hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp d)
  simp only [hq.dvd_mul, hnt, hnr, or_false] at hd
  simpa [Nat.factorization_eq_zero_of_not_dvd hnt, Nat.factorization_eq_zero_of_not_dvd hnr]
    using h q hq hd

private theorem late_index {a : ℕ → ℕ} {x t n K : ℕ} (hx : 0 < x)
    (hbound : (Finset.range K).sup a < t) (hval : a n = x*t) : K ≤ n := by
  by_contra! hn
  have h := Finset.le_sup (f := a) (Finset.mem_range.mpr hn)
  have ht : t ≤ x*t := Nat.le_mul_of_pos_left t hx
  omega

private theorem transfer {a : ℕ → ℕ} (ha : IsA379442 a) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hc : ¬ Nat.Coprime y x) (hd : ExpDiffOne x y)
    (hs : ∀ B : ℕ, ∃ t n : ℕ, B < t ∧ t.Prime ∧ 1 ≤ n ∧ a n = x*t)
    (B : ℕ) : ∃ r n : ℕ, B < r ∧ r.Prime ∧ 1 ≤ n ∧ a n = y*r := by
  obtain ⟨r, hrb, hr⟩ := Nat.exists_infinite_primes (B+x+y+1)
  suffices occ : ∃ n, 1 ≤ n ∧ a n = y*r by
    obtain ⟨n, hn, hv⟩ := occ
    exact ⟨r, n, by omega, hr, hn, hv⟩
  by_contra! hmiss
  obtain ⟨N, hN⟩ := successor_grows ha (y*r)
  obtain ⟨t, n, htbig, ht, _, hn⟩ := hs ((Finset.range (N+3)).sup a + r)
  have hnlate : N+3 ≤ n := late_index hx (by omega) hn
  have hstep := (ha.2.2 (n+1) (by omega)).2
  have hle : a (n+1) ≤ y*r := by
    apply hstep
    refine ⟨Nat.mul_pos hy hr.pos, fun j hj _ => hmiss j hj, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel, hn]
      exact fun hco => hc (Nat.Coprime.of_dvd (dvd_mul_right y r) (dvd_mul_right x t) hco)
    · simp only [Nat.add_sub_cancel, hn]
      exact lift_diff hx hy hd ht hr (by omega) (by omega) (by omega)
  exact (Nat.not_lt_of_ge hle) (hN n (by omega))

private theorem square_neighbor {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hpr : p < r) :
    ¬ Nat.Coprime p (p^2*r) ∧ ExpDiffOne (p^2*r) p := by
  constructor
  · rw [hp.coprime_iff_not_dvd]
    apply not_not_intro
    exact dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) (dvd_mul_right _ _)
  intro q hq hd
  have hqp : q = p ∨ q = r := by
    simpa [pow_two, hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq hp,
      Nat.prime_dvd_prime_iff_eq hq hr, or_assoc, or_comm, or_left_comm] using hd
  rw [Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) hr.ne_zero,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rcases hqp with h | h <;> subst q
  · have hnd : ¬ p ∣ r := fun d => hpr.ne ((Nat.prime_dvd_prime_iff_eq hp hr).mp d)
    simp [hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hnd]
  · simp [Nat.factorization_eq_zero_of_lt hpr, hr.factorization_self]

/-- One prime base has unbounded prime cofactors among sequence values. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA379442 a → ∃ c : ℕ, c.Prime ∧
    ∀ B : ℕ, ∃ t n : ℕ, B < t ∧ t.Prime ∧ 1 ≤ n ∧ a n = c * t

/-- Prime squares can be reached from prime bases in the compatibility graph. -/
def H2 : Prop :=
  ∀ c p : ℕ, c.Prime → p.Prime →
    Relation.ReflTransGen
      (fun x y : ℕ => 0 < x ∧ 0 < y ∧ ¬ Nat.Coprime y x ∧ ExpDiffOne x y)
      c (p ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a379442_R1.H1 := by
  intro hseed hpaths a ha p hp K
  obtain ⟨c, hc, hstart⟩ := hseed a ha
  let C := fun x : ℕ => ∀ B : ℕ, ∃ t n : ℕ, B < t ∧ t.Prime ∧ 1 ≤ n ∧ a n = x*t
  have along {z : ℕ} (path : Relation.ReflTransGen
      (fun x y : ℕ => 0 < x ∧ 0 < y ∧ ¬ Nat.Coprime y x ∧ ExpDiffOne x y) c z) : C z := by
    induction path with
    | refl => exact hstart
    | tail _ edge ih => exact transfer ha edge.1 edge.2.1 edge.2.2.1 edge.2.2.2 ih
  obtain ⟨r,n,hlarge,hr,_,hn⟩ := along (hpaths c p hc hp) ((Finset.range K).sup a + p)
  refine ⟨n, late_index (pow_pos hp.pos 2) (by omega) hn, ?_⟩
  rw [hn]
  exact square_neighbor hp hr (by omega)

end OMA.R_oeis_a379442_R1_H1_R2
