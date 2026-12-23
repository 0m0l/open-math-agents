import OMAStatements.S_oeis_a357735

/-!
# A357735. First visits and returns of odd prime divisors

Credit: @treybeathard-jpg

Write S k for the sum after k+2 terms. Every S (k+1) is composite
because a proper common divisor survives the addition. Greediness then
forces S to be even arbitrarily late. If only finitely many odd terms
appeared, a large even choice from an odd sum would have an odd prime
divisor p already used. An unused odd multiple of p beats that choice.

Consequently every positive even number occurs, without assumptions.
For each odd prime it suffices to obtain a first visit and a return after
each exit. We also prove that arbitrarily late visits are necessary for
coverage of the powers of that prime.
-/

namespace OMA.R_oeis_a357735_R2
open OMA.S_oeis_a357735

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a357777.lean (adapted indexing)
private lemma terms_succ (k : ℕ) : terms (k + 1) = ((terms (k + 1)).headD 0) :: terms k := rfl

private lemma s_succ (k : ℕ) : (terms (k + 1)).sum = ((terms (k + 1)).headD 0) + (terms k).sum := rfl

private lemma gcd_gt_one_of_prime_dvd {p x y : ℕ} (hp : p.Prime) (hx : p ∣ x) (hy : p ∣ y)
    (hy0 : 0 < y) : 1 < Nat.gcd x y :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x hy0) (Nat.dvd_gcd hx hy))

private lemma lower (k : ℕ) : k + 3 ≤ (terms k).sum := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have h : 0 < (terms k).sum := by omega
    let T := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ m ≠ (terms k).sum ∧ 1 < Nat.gcd m (terms k).sum}
    have hn : T.Nonempty := by
      refine ⟨(terms k).sum + (terms k).sum, by omega, fun hmem => ?_, by omega, ?_⟩
      · have hh : (terms k).sum + (terms k).sum ≤ (terms k).sum := List.le_sum_of_mem hmem
        omega
      · rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_self]
        omega
    have ht : ((terms (k+1)).headD 0) ∈ T := (isLeast_csInf hn).1
    have := ht.1
    rw [s_succ]
    omega

private lemma step (k : ℕ) :
    (0 < ((terms (k+1)).headD 0) ∧ ((terms (k+1)).headD 0) ∉ terms k ∧ ((terms (k+1)).headD 0) ≠ (terms k).sum ∧ 1 < Nat.gcd (((terms (k+1)).headD 0)) (terms k).sum) ∧
    ∀ y, 0 < y → y ∉ terms k → y ≠ (terms k).sum → 1 < Nat.gcd y (terms k).sum → ((terms (k+1)).headD 0) ≤ y := by
  let T := {m : ℕ | 0 < m ∧ m ∉ terms k ∧ m ≠ (terms k).sum ∧ 1 < Nat.gcd m (terms k).sum}
  have := lower k
  have hn : T.Nonempty := by
    refine ⟨(terms k).sum + (terms k).sum, by omega, fun hmem => ?_, by omega, ?_⟩
    · have hh : (terms k).sum + (terms k).sum ≤ (terms k).sum := List.le_sum_of_mem hmem
      omega
    · rw [Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_self]
      omega
  have ht : IsLeast T (((terms (k+1)).headD 0)) := isLeast_csInf hn
  exact ⟨ht.1,fun y hp hm hd hg => ht.2 ⟨hp,hm,hd,hg⟩⟩

private lemma b_gt (k : ℕ) : 1 < ((terms k).headD 0) := by
  cases k with
  | zero => exact Nat.lt_succ_self 1
  | succ k => exact (step k).1.2.2.2.trans_le (Nat.gcd_le_left _ (step k).1.1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a357777.lean (adapted indexing)
private lemma mem_terms {k y : ℕ} :
    y ∈ terms k ↔ y = 1 ∨ ∃ i ≤ k, ((terms i).headD 0) = y := by
  induction k with
  | zero => simp [terms, eq_comm, or_comm]
  | succ k ih =>
    rw [terms_succ, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, hi, rfl⟩)
      · exact Or.inr ⟨k + 1, le_rfl, h.symm⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, rfl⟩
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact Or.inr (Or.inl h)
      · rcases eq_or_lt_of_le hi with rfl | hi
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨i, by omega, rfl⟩)

private lemma b_inj : Function.Injective (fun k : ℕ => (terms k).headD 0) := by
  intro i j h
  have excl : ∀ i j, i < j → ((terms i).headD 0) ≠ ((terms j).headD 0) := by
    intro i j hij hij'
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (step k).1.2.1 (mem_terms.mpr (Or.inr ⟨i, by omega, hij'⟩))
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (excl i j hij h).elim
  · exact hij
  · exact (excl j i hij h.symm).elim

private lemma eventually_gt (C : ℕ) : ∃ K : ℕ, ∀ k ≥ K, C < ((terms k).headD 0) := by
  have hfin : {k : ℕ | ((terms k).headD 0) ≤ C}.Finite := (Set.finite_le_nat C).preimage b_inj.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun k hk => ?_⟩
  by_contra hle
  push Not at hle
  have := hM hle
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a357777.lean (adapted indexing)
private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms_succ, List.length_cons, ih]

private lemma b_read (k d : ℕ) : (terms (k + d)).reverse.getD (k + 1) 0 = ((terms k).headD 0) := by
  induction d with
  | zero =>
    rw [Nat.add_zero, List.getD_reverse _ (by rw [terms_length]; omega), terms_length]
    rw [show k + 2 - 1 - (k + 1) = 0 by omega]
    exact List.headD_eq_getD.symm
  | succ d ih =>
    rw [← Nat.add_assoc, terms_succ, List.reverse_cons, List.getD_append]
    · exact ih
    · simp [terms_length]

private lemma a_one : a 1 = 1 := by
  simp [a, terms, List.reverse_cons]

private lemma a_add_two (k : ℕ) : a (k + 2) = ((terms k).headD 0) := by
  simpa [a, show k + 2 ≠ 0 by omega, show k + 2 - 1 = k + 1 by omega] using b_read k 2

theorem composite (k : ℕ) : ¬(terms (k+1)).sum.Prime := by
  have h := (step k).1
  intro hp
  have hd : Nat.gcd (((terms (k+1)).headD 0)) (terms k).sum ∣ (terms (k+1)).sum := by
    rw [s_succ]
    exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  rcases (Nat.dvd_prime hp).mp hd with hh|hh
  · exact h.2.2.2.ne' hh
  · have hl := Nat.gcd_le_left (terms k).sum h.1
    have := lower k
    rw [s_succ] at hh
    omega

theorem arbitrarily_even (N : ℕ) : ∃ k ≥ N, Even (terms k).sum := by
  by_contra! hn
  have tail (k : ℕ) (hk : N < k) : Even (((terms k).headD 0)) := by
    cases k with
    | zero => omega
    | succ j =>
      have f := hn j (by omega)
      have g := hn (j+1) (by omega)
      rw [s_succ] at g
      rw [Nat.even_iff] at f g ⊢
      omega
  have early (k x : ℕ) (hx : x ∈ terms k) (ho : Odd x) : x ≤ (terms N).sum := by
    rcases mem_terms.mp hx with h | ⟨j,_,rfl⟩
    · have := lower N
      omega
    · by_cases hj : j ≤ N
      · exact List.le_sum_of_mem (mem_terms.mpr (Or.inr ⟨j,hj,rfl⟩) : ((terms j).headD 0) ∈ terms N)
      · exact ((Nat.not_even_iff_odd.mpr ho) (tail j (by omega))).elim
  let C := (terms N).sum * (2*(terms N).sum+1)
  obtain ⟨K,hK⟩ := eventually_gt C
  let k := N+K+C+1
  have hlarge : C < ((terms (k+1)).headD 0) := hK _ (by dsimp [k]; omega)
  have hs : C < (terms k).sum := by have := lower k; dsimp [k] at *; omega
  have hs0 : 0 < (terms k).sum := by omega
  have hg := (step k).1.2.2.2
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (((terms (k+1)).headD 0)) (terms k).sum ≠ 1 by omega)
  have hpS := dvd_trans hd (Nat.gcd_dvd_right _ _)
  have hpB := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have hpodd : Odd p := by
    by_contra! he
    have e : Even p := Nat.not_odd_iff_even.mp he
    exact hn k (by dsimp [k]; omega) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp e) hpS))
  have hpne : p ≠ (terms k).sum := by
    intro h
    have hh := composite (N+K+C)
    exact hh (h ▸ hp)
  have hbt : p < ((terms (k+1)).headD 0) := by
    have hle := Nat.le_of_dvd (step k).1.1 hpB
    exact lt_of_le_of_ne hle (fun he => (Nat.not_even_iff_odd.mpr hpodd) (he.symm ▸ tail (k+1) (by dsimp [k]; omega)))
  have hpused : p ∈ terms k := by
    by_contra hm
    exact hbt.not_ge ((step k).2 p hp.pos hm hpne (gcd_gt_one_of_prime_dvd hp dvd_rfl hpS hs0))
  have hpb := early k p hpused hpodd
  let t := p*(2*(terms N).sum+1)
  have ht : t ≤ C := Nat.mul_le_mul_right _ hpb
  have htbig : (terms N).sum < t := by dsimp [t]; nlinarith [hp.one_lt]
  have htodd : Odd t := hpodd.mul (show Odd (2*(terms N).sum+1) from ⟨(terms N).sum, rfl⟩)
  have htun : t ∉ terms k := fun h => htbig.not_ge (early k _ h htodd)
  have hb := (step k).2 t (by omega) htun (by omega)
    (gcd_gt_one_of_prime_dvd hp (dvd_mul_right p _) hpS hs0)
  omega

/-- Any repeated divisor supplies every one of its positive multiples. -/
lemma covered {p : ℕ} (hp : p.Prime) (hi : ∀ N : ℕ, ∃ k ≥ N, p ∣ (terms k).sum)
    {m : ℕ} (hm : 1 ≤ m) (hd : p ∣ m) : ∃ k, ((terms k).headD 0) = m := by
  obtain ⟨K,hK⟩ := eventually_gt m
  obtain ⟨k,hk,h⟩ := hi (m+K)
  have hs := lower k
  have hmem : m ∈ terms k := by
    by_contra hno
    have hgt := hK (k+1) (by omega)
    have hle := (step k).2 m hm hno (by omega)
      (gcd_gt_one_of_prime_dvd hp hd h (by omega))
    omega
  rcases mem_terms.mp hmem with hh|⟨j,_,hj⟩
  · have := hp.one_lt
    have := Nat.le_of_dvd hm hd
    omega
  · exact ⟨j,hj⟩

/-- The even terms are covered unconditionally. -/
lemma even_term {m : ℕ} (hm : 1 ≤ m) (he : Even m) : ∃ k, ((terms k).headD 0) = m :=
  covered Nat.prime_two (fun N => by
    obtain ⟨k,hk,h⟩ := arbitrarily_even N
    exact ⟨k,hk,even_iff_two_dvd.mp h⟩) hm (even_iff_two_dvd.mp he)

/-- Necessity for each prime individually, already from coverage of its powers. -/
lemma visits_of_powers {p : ℕ} (hp : p.Prime)
    (h : ∀ e : ℕ, 0 < e → ∃ j, ((terms j).headD 0) = p^e) (N : ℕ) :
    ∃ k ≥ N, p ∣ (terms k).sum := by
  let e := (terms N).sum+1
  have hlarge : (terms N).sum < p^e := (Nat.lt_succ_self _).trans (Nat.lt_pow_self hp.one_lt)
  obtain ⟨j,hj⟩ := h e (by dsimp [e]; omega)
  have hlt : N < j := by
    by_contra! hh
    have hmem : p^e ∈ terms N := mem_terms.mpr (Or.inr ⟨j,hh,hj⟩)
    exact hlarge.not_ge (List.le_sum_of_mem hmem)
  cases j with
  | zero => omega
  | succ k =>
    have hd := (step k).1.2.2.2
    rw [hj] at hd
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (p^e) (terms k).sum ≠ 1 by omega)
    have hqp := hq.dvd_of_dvd_pow (dvd_trans hqd (Nat.gcd_dvd_left _ _))
    have heq := (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp
    exact ⟨k,by omega,heq ▸ dvd_trans hqd (Nat.gcd_dvd_right _ _)⟩

/-- First visit to zero modulo each odd prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → ∃ k : ℕ, p ∣ (terms k).sum

/-- Once a sum leaves zero modulo an odd prime, it returns. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → ∀ k : ℕ,
    p ∣ (terms k).sum → ¬p ∣ (terms (k+1)).sum →
    ∃ j : ℕ, k+1 < j ∧ p ∣ (terms j).sum

lemma visits (h₁ : H1) (h₂ : H2) {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ k ≥ N, p ∣ (terms k).sum := by
  rcases hp.eq_two_or_odd with rfl|ho
  · obtain ⟨k,hk,h⟩ := arbitrarily_even N
    exact ⟨k,hk,even_iff_two_dvd.mp h⟩
  induction N with
  | zero =>
    obtain ⟨k,hk⟩ := h₁ p hp (Nat.odd_iff.mpr ho)
    exact ⟨k,Nat.zero_le k,hk⟩
  | succ N ih =>
    obtain ⟨k,hk,h⟩ := ih
    by_cases hs : p ∣ (terms (k+1)).sum
    · exact ⟨k+1,by omega,hs⟩
    obtain ⟨j,hj,hd⟩ := h₂ p hp (Nat.odd_iff.mpr ho) k h hs
    exact ⟨j,by omega,hd⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a357777.lean (adapted indexing)
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a357735.main := by
  intro h₁ h₂
  have cases_index : ∀ n : ℕ, 1 ≤ n → n = 1 ∨ ∃ k, n = k + 2 := by
    intro n hn
    by_cases h : n = 1
    · exact Or.inl h
    · exact Or.inr ⟨n - 2, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases cases_index n hn with rfl | ⟨k, rfl⟩
    · rw [a_one]; exact Nat.le_refl 1
    · rw [a_add_two]; exact (b_gt k).le
  · intro n hn j hj h
    rcases cases_index n hn with rfl | ⟨k, rfl⟩ <;>
      rcases cases_index j hj with rfl | ⟨l, rfl⟩
    · rfl
    · rw [a_one, a_add_two] at h
      have := b_gt l
      omega
    · rw [a_add_two, a_one] at h
      have := b_gt k
      omega
    · rw [a_add_two, a_add_two] at h
      rw [b_inj h]
  · intro m hm
    change 1 ≤ m at hm
    by_cases h : m = 1
    · exact ⟨1, (show 1 ≤ (1 : ℕ) from le_rfl), a_one.trans h.symm⟩
    obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨k,hk⟩ := covered hp (visits h₁ h₂ hp) hm hpm
    exact ⟨k + 2, show 1 ≤ k + 2 by omega, (a_add_two k).trans hk⟩

end OMA.R_oeis_a357735_R2
