import OMAReductions.R_oeis_a257311_R1

-- Reduction oeis-a257311.R1.H3.R1 of step oeis-a257311.R1.H3
-- Credit: @para1lel

/-!
A cut criterion for Shevelev's shifted EKG sequence.

As observed by @12fn (desk #2130481), recurrence of any odd prime propagates to
all odd primes by Dirichlet. Conversely, if a target is missed then every bounded
prime has a last occurrence. At the first crossing of a large prime cut X, let p
be the factor shared with the preceding term. The new term is at least p*(X+1).
Every shifted prime p*k with k ≤ X has therefore already occurred, by greediness.
If k has any bounded prime factor this bounds p too, a contradiction for late steps.

H1 is a weak special case of Linnik's theorem (e.g. Xylouris, Acta Arith. 150,
https://doi.org/10.4064/aa150-1-4, applied to -2 modulo 3p). H2 is the open
short-range input. It only asks for arbitrarily large simultaneous cuts and allows
the bounded factor to vary with the driver. Neither hypothesis mentions the orbit.
-/

namespace OMA.R_oeis_a257311_R1_H3_R1
open OMA.S_oeis_a257311

/-- Small drivers: a fixed residue class and polynomial allowance. -/
def H1 : Prop :=
  ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    ∃ k : ℕ, 3 ∣ k ∧ k ≤ p ^ 5 ∧ (p*k - 2).Prime

/-- Near the cut, allow any bounded nontrivial divisor of the multiplier. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ T : ℕ, ∃ X ≥ T, ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ X → X < p ^ 5 →
    ∃ k : ℕ, k ≤ X ∧ (p*k - 2).Prime ∧ ∃ r : ℕ, 2 ≤ r ∧ r ≤ B ∧ r ∣ k

lemma connector (d M : ℕ) (hd : 3 ≤ d) (ho : Odd d) :
    ∃ m > M, 4 ≤ m ∧ (m-2).Prime ∧ d ∣ m := by
  have hc : (d-2).Coprime d := (Nat.coprime_self_sub_left (by omega)).2
    (Nat.coprime_two_left.mpr ho)
  obtain ⟨p, hp, hpr, he⟩ := Nat.forall_exists_prime_gt_and_modEq M (by omega) hc
  have := hpr.two_le
  refine ⟨p+2, by omega, by omega, by simpa, ?_⟩
  have he' := he.add_right 2
  rw [Nat.sub_add_cancel (by omega : 2 ≤ d)] at he'
  exact Nat.modEq_zero_iff_dvd.mp (he'.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))

lemma shared {p x y : ℕ} (hp : 2 ≤ p) (hx : p ∣ x) (hy : p ∣ y) (h : 0 < x) :
    1 < x.gcd y := by
  exact lt_of_lt_of_le hp (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ h) (Nat.dvd_gcd hx hy))

lemma admissible (i : ℕ) (h5 : 5 ≤ (terms i).headD 0) (ho : Odd ((terms i).headD 0)) :
    next (terms i) ∈ {m : ℕ | 2 ≤ m ∧ (m-2).Prime ∧ m ∉ terms i ∧
      1 < Nat.gcd m ((terms i).headD 0)} := by
  obtain ⟨m, hm, hm4, hpr, hd⟩ := connector _ (terms i).sum (by omega) ho
  apply Nat.sInf_mem
  exact ⟨m, by omega, hpr, fun h => hm.not_ge (List.le_sum_of_mem h),
    shared (by omega) hd dvd_rfl (by omega)⟩

-- The head invariant parallels @MatEE404's step proof, using the whole odd
-- head as the Dirichlet modulus. Source for the prefix argument below:
-- https://github.com/lefttosolve2/open-math-agents/pull/266613
lemma valid (i : ℕ) :
    4 ∈ terms i ∧ 5 ≤ (terms i).headD 0 ∧ Odd ((terms i).headD 0) ∧
    ((terms i).headD 0 - 2).Prime := by
  induction i with
  | zero => norm_num [terms, Nat.odd_iff]
  | succ i ih =>
    obtain ⟨h4, h5, ho, _⟩ := ih
    obtain ⟨_, hp, hn, _⟩ := admissible i h5 ho
    have hn4 : next (terms i) ≠ 4 := fun he => hn (he.symm ▸ h4)
    have h2 := hp.two_le
    have hodd := hp.odd_of_ne_two (by omega)
    simp only [terms, List.headD_cons]
    refine ⟨List.mem_cons_of_mem _ h4, by omega, ?_, hp⟩
    rw [Nat.odd_iff] at hodd ⊢
    omega

lemma step (i : ℕ) :
    (terms (i+1)).headD 0 ∉ terms i ∧
    1 < Nat.gcd ((terms (i+1)).headD 0) ((terms i).headD 0) := by
  obtain ⟨_, h5, ho, _⟩ := valid i
  exact (admissible i h5 ho).2.2

lemma earlier (i j : ℕ) (h : i ≤ j) : (terms i).headD 0 ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => cases i <;> simp [terms]
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

lemma occurs {m i : ℕ} (hm : m ∈ terms i) (h4 : m ≠ 4) :
    ∃ j, (terms j).headD 0 = m := by
  induction i with
  | zero =>
    simp [terms, h4] at hm
    exact ⟨0, by simp [terms, hm]⟩
  | succ i ih =>
    rw [terms, List.mem_cons] at hm
    exact hm.elim (fun he => ⟨i+1, by simp only [terms, List.headD_cons, he]⟩) ih

lemma escape (b : ℕ) : ∃ N : ℕ, ∀ i ≥ N, b < (terms i).headD 0 := by
  have hne : ∀ i j : ℕ, i < j → (terms i).headD 0 ≠ (terms j).headD 0 := by
    intro i j hij he
    cases j with
    | zero => omega
    | succ j => exact (step j).1 (he ▸ earlier i j (by omega))
  have hi : Function.Injective (fun i => (terms i).headD 0) := by
    intro i j h
    exact le_antisymm (le_of_not_gt fun h' => hne _ _ h' h.symm)
      (le_of_not_gt fun h' => hne _ _ h' h)
  obtain ⟨N,hN⟩ := ((Set.finite_Iic b).preimage hi.injOn).bddAbove
  refine ⟨N+1, fun i hi => lt_of_not_ge fun h => ?_⟩
  have : i ≤ N := hN (show i ∈ (fun j => (terms j).headD 0) ⁻¹' Set.Iic b from h)
  omega

lemma capture (p m : ℕ) (hp : 2 ≤ p) (hm : 5 ≤ m) (hpr : (m-2).Prime) (hd : p ∣ m)
    (hr : ∀ A : ℕ, ∃ i, A < (terms i).headD 0 ∧ p ∣ (terms i).headD 0) :
    ∃ j, (terms j).headD 0 = m := by
  obtain ⟨N,hN⟩ := escape m
  obtain ⟨i,hi,hp'⟩ := hr (terms N).sum
  have hiN : N < i := lt_of_not_ge fun h => hi.not_ge (List.le_sum_of_mem (earlier i N h))
  by_cases h : m ∈ terms i
  · exact occurs h (by omega)
  have hle : (terms (i+1)).headD 0 ≤ m := by
    simp only [terms, List.headD_cons, OMA.S_oeis_a257311.next]
    exact Nat.sInf_le ⟨by omega, hpr, h, shared hp hd hp' (by omega)⟩
  exact absurd hle (hN (i+1) (by omega)).not_ge

/-- One recurring divisor reaches every odd shifted prime, via a common multiple. -/
lemma spread (p m : ℕ) (hp : 3 ≤ p) (hpo : Odd p) (hm : 5 ≤ m) (hmo : Odd m)
    (hpr : (m-2).Prime)
    (hr : ∀ A : ℕ, ∃ i, A < (terms i).headD 0 ∧ p ∣ (terms i).headD 0) :
    ∃ j, (terms j).headD 0 = m := by
  apply capture m m (by omega) hm hpr dvd_rfl
  intro A
  obtain ⟨z,hz,_,hzp,hd⟩ := connector (p*m) (A+5) (by nlinarith) (hpo.mul hmo)
  obtain ⟨j,hj⟩ := capture p z (by omega) (by omega) hzp
    (dvd_trans (dvd_mul_right p m) hd) hr
  exact ⟨j, by omega, hj.symm ▸ (dvd_trans (dvd_mul_left m p) hd)⟩

lemma bounded (m : ℕ) (hm : 5 ≤ m) (hmo : Odd m) (hpr : (m-2).Prime)
    (hmiss : ¬ ∃ i, (terms i).headD 0 = m) (B : ℕ) :
    ∃ L : ℕ, ∀ i r : ℕ, 2 ≤ r → r ≤ B → r ∣ (terms i).headD 0 → (terms i).headD 0 ≤ L := by
  induction B with
  | zero => exact ⟨0, fun i r hr hr' => by omega⟩
  | succ B ih =>
    obtain ⟨L,hL⟩ := ih
    have hb : ∃ C : ℕ, ∀ i, 2 ≤ B+1 → B+1 ∣ (terms i).headD 0 → (terms i).headD 0 ≤ C := by
      by_contra! h
      obtain ⟨i,hB,hd,_⟩ := h 0
      have ho : Odd (B+1) := Nat.coprime_two_right.mp
        ((Nat.coprime_two_right.mpr (valid i).2.2.1).of_dvd_left hd)
      have he := Nat.odd_iff.mp ho
      apply hmiss
      apply spread (B+1) m (by omega) ho hm hmo hpr
      intro A
      obtain ⟨j,_,hj,hA⟩ := h A
      exact ⟨j,hA,hj⟩
    obtain ⟨C,hC⟩ := hb
    refine ⟨max L C, fun i r hr hu hd => ?_⟩
    rcases Nat.eq_or_lt_of_le hu with rfl | h
    · exact (hC i hr hd).trans (le_max_right _ _)
    · exact (hL i r hr (by omega) hd).trans (le_max_left _ _)

/-- The driver at a crossing must be exceptional for any large cut: otherwise the
smaller candidate p*k met a bounded factor at an earlier time. -/
lemma cut (h1 : H1) (h2 : H2) (m : ℕ) (hm : 5 ≤ m) (hmo : Odd m) (hpr : (m-2).Prime) :
    ∃ j, (terms j).headD 0 = m := by
  by_contra hmiss
  obtain ⟨P,hP⟩ := h1
  obtain ⟨B,hB⟩ := h2
  have bound := bounded m hm hmo hpr hmiss
  obtain ⟨L,hL⟩ := bound (B+3)
  obtain ⟨C,hC⟩ := bound (L+P+5)
  obtain ⟨X,hX,hcut⟩ := hB (C+5)
  have closed : ∀ i q : ℕ, q.Prime → q ∣ (terms i).headD 0 → q ≤ X := by
    intro i
    induction i with
    | zero =>
      intro q _ hd
      have h : q ≤ 5 := Nat.le_of_dvd (by decide) (show q ∣ 5 from hd)
      omega
    | succ i ih =>
      intro q hq hqd
      by_contra! hqX
      obtain ⟨p,hp,hpg⟩ := Nat.exists_prime_and_dvd (step i).2.ne'
      have hpa := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      have hpb := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpX := ih p hp hpa
      have hpos := (valid (i+1)).2.1
      have hlarge : X < (terms (i+1)).headD 0 :=
        hqX.trans_le (Nat.le_of_dvd (by omega) hqd)
      have hpbig : L+P+5 < p := by
        by_contra! hs
        have := hC (i+1) p hp.two_le hs hpb
        omega
      have cand : ∃ k : ℕ, k ≤ X ∧ (p*k - 2).Prime ∧ ∃ r : ℕ, 2 ≤ r ∧ r ≤ B+3 ∧ r ∣ k := by
        rcases le_or_gt (p^5) X with h | h
        · obtain ⟨k,hd,hk,hpk⟩ := hP p hp (by omega)
          exact ⟨k,hk.trans h,hpk,3,by omega,by omega,hd⟩
        · obtain ⟨k,hk,hpk,r,hr,hBr,hrk⟩ := hcut p hp (by omega) hpX h
          exact ⟨k,hk,hpk,r,hr,by omega,hrk⟩
      obtain ⟨k,hk,hpk,r,hr,hBr,hrk⟩ := cand
      have h4 := hpk.two_le
      have hpmin : p ≤ p*k := Nat.le_of_dvd (by omega) (dvd_mul_right _ _)
      have hnew : p*k ∉ terms i := by
        intro he
        obtain ⟨j,hj⟩ := occurs he (by omega)
        have hd : r ∣ (terms j).headD 0 := hj.symm ▸ (dvd_trans hrk (dvd_mul_left k p))
        have := hL j r hr hBr hd
        omega
      have hle : (terms (i+1)).headD 0 ≤ p*k := by
        simp only [terms, List.headD_cons, OMA.S_oeis_a257311.next]
        exact Nat.sInf_le ⟨by omega, hpk, hnew,
          shared hp.two_le (dvd_mul_right p k) hpa (by omega)⟩
      have hd := ((Nat.coprime_primes hp hq).2 (by omega)).mul_dvd_of_dvd_of_dvd hpb hqd
      have hlow := Nat.le_of_dvd (by omega) hd
      exact (Nat.mul_lt_mul_of_pos_left (hk.trans_lt hqX) hp.pos).not_ge (hlow.trans hle)
  obtain ⟨Z,hZ⟩ := bound X
  obtain ⟨N,hN⟩ := escape Z
  have hv := (valid N).2.1
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show (terms N).headD 0 ≠ 1 by omega)
  exact (hN N le_rfl).not_ge (hZ N q hq.two_le (closed N q hq hd) hd)

-- Adapted from @MatEE404, https://github.com/lefttosolve2/open-math-agents/pull/266613
lemma length_terms (i : ℕ) : (terms i).length = i + 2 := by
  induction i with
  | zero => simp [terms]
  | succ i ih => simp [terms, ih]

lemma head_index (i : ℕ) : a (i+2) = (terms i).headD 0 := by
  have h : (terms i).reverse <+: (terms (i+2)).reverse := by
    simp only [terms, List.reverse_cons]
    exact (List.prefix_append _ _).trans (List.prefix_append _ _)
  have hi : i+2-1 < (terms i).reverse.length := by rw [List.length_reverse, length_terms]; omega
  unfold a
  rw [if_neg (by omega), List.getD_eq_getElem _ _ (hi.trans_le h.length_le),
    ← h.getElem hi, List.getElem_reverse]
  have he : (terms i).length - 1 - (i+2-1) = 0 := by rw [length_terms]; omega
  simp only [he]
  cases i <;> simp [terms]

theorem main : H1 → H2 → OMA.R_oeis_a257311_R1.H3 := by
  intro h1 h2 p hp
  change Nat.Prime p at hp
  rcases hp.eq_two_or_odd with rfl | ho
  · exact ⟨1, by simp, by simp [a, terms]⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  obtain ⟨i,hi⟩ := cut h1 h2 (p+2) (by omega) (by rw [Nat.odd_iff]; omega) (by simpa)
  refine ⟨i+2, show 1 ≤ i+2 by omega, ?_⟩
  change a (i+2) - 2 = p
  rw [head_index, hi, Nat.add_sub_cancel]

end OMA.R_oeis_a257311_R1_H3_R1
