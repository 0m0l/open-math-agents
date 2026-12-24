import OMAReductions.R_oeis_a350545_R1

/-!
Prescribed periods and a bounded descent criterion for A350545.
For consecutive Pell numbers u = P_l, v = P_(l+1), use
k = (v+1)^2 + (2u+1). The l partial quotients before the return are all 2.
The two pairs of Pell numbers move in opposite directions, so we can
construct the tail and verify the integer divisions in the same induction.
-/

namespace OMA.R_oeis_a350545_R1_H1_R1

open OMA.S_oeis_a350545

private lemma pellTail (l : ℕ) :
    ∃ u v : ℕ, u < v ∧ v ≤ 3 ^ l ∧
      ∀ (k i x y m : ℕ), 0 < y → x ≤ y →
        Nat.sqrt k = 1 + x*u + y*v →
        m + x*u = 1 + y*v →
        k = m*m + (1 + 2*y*u)*(1 + 2*x*v) →
        cfState k i = (m, 1 + 2*y*u) →
        (cfState k (i+l)).2 = 1 ∧
          ∀ j : ℕ, j < l → (cfState k (i+j)).2 ≠ 1 := by
  induction l with
  | zero =>
    refine ⟨0, 1, by decide, by decide, ?_⟩
    intro k i x y m _ _ _ _ _ hs
    simp [hs]
  | succ l ih =>
    obtain ⟨w, u, hwu, hu, ih⟩ := ih
    refine ⟨u, 2*u+w, by omega, by rw [pow_succ]; omega, ?_⟩
    intro k i x y m hy hxy hr hm hk hs
    let d := 1 + 2*y*u
    let z := 2*y+x
    have hd : 0 < d := by unfold d; omega
    have hw : y*w < y*u := Nat.mul_lt_mul_of_pos_left hwu hy
    have hx : x*u ≤ y*u := Nat.mul_le_mul_right u hxy
    have hsum : Nat.sqrt k + m = d*2 + 2*(y*w) := by
      unfold d
      linear_combination hr + hm
    have hdiv : (Nat.sqrt k + m) / d = 2 := by
      unfold d at hsum ⊢
      rw [mul_assoc 2 y u] at hsum ⊢
      apply Nat.div_eq_of_lt_le <;> omega
    have hle : m ≤ d*2 := by
      unfold d
      rw [mul_assoc 2 y u]
      have hm2 : m + x*u = 1 + 2*(y*u) + y*w := by linear_combination hm
      omega
    let b := d*2 - m
    have hb : b + m = d*2 := Nat.sub_add_cancel hle
    have hb' : b + y*w = 1 + z*u := by
      unfold z
      unfold d at hb
      linear_combination hb - hm
    have he : k = b*b + d*(1 + 2*z*w) := by
      have hmb : m + 2*(x*u) = b + 2*(y*w) := by
        unfold z at hb'
        linear_combination hm - hb'
      have hid : m*m + d*(1+2*x*(2*u+w)) = b*b + d*(1+2*z*w) := by
        unfold z
        unfold d at hb ⊢
        linear_combination m * hb - b * hb + (2*(1+2*y*u)) * hmb
      exact hk.trans hid
    have hs' : cfState k (i+1) = (b, 1+2*z*w) := by
      rw [cfState, hs]
      change (d * ((Nat.sqrt k + m) / d) - m,
        (k - (d * ((Nat.sqrt k + m) / d) - m) * (d * ((Nat.sqrt k + m) / d) - m)) / d) = _
      rw [hdiv]
      change (b, (k - b*b) / d) = _
      have hsub : k - b*b = d*(1+2*z*w) := by omega
      rw [hsub, Nat.mul_div_cancel_left _ hd]
    have hr' : Nat.sqrt k = 1 + y*w + z*u := by
      unfold z
      linear_combination hr
    obtain ⟨hl, hprev⟩ := ih k (i+1) y z b (by unfold z; omega)
      (by unfold z; omega) hr' hb' (by rw [mul_comm d] at he; exact he) hs'
    constructor
    · rwa [show i + (l+1) = i+1+l by omega]
    · rintro (_ | j) hj
      · simp only [Nat.add_zero, hs]
        have : 0 < 2*y*u := by
          have : 0 < u := by omega
          positivity
        omega
      · rw [show i + (j+1) = i+1+j by omega]
        exact hprev j (by omega)

/-- In particular, the set defining the least radicand is never empty. -/
theorem prescribedPeriod (l : ℕ) :
    ∃ k : ℕ, ¬ IsSquare k ∧ period k = l+1 ∧ k < (3^l + 2)^2 := by
  obtain ⟨u, v, huv, hv, ht⟩ := pellTail l
  let r := 1+v
  let k := r*r + (1+2*u)
  have hr : Nat.sqrt k = r := Nat.sqrt_add_eq r (by unfold r; omega)
  have hs : cfState k 1 = (r, 1 + 2*u) := by
    have hh : k - r*r = 1+2*u := Nat.add_sub_cancel_left _ _
    simp [cfState, hr, hh]
  obtain ⟨hl, he⟩ := ht k 1 0 1 r (by decide) (by decide)
    (by rw [hr]; unfold r; ring) (by unfold r; ring)
    (by unfold k; ring) (by simpa using hs)
  have hns : ¬ IsSquare k := by
    rintro ⟨s, hsq⟩
    have hsr : s = r := by rw [hsq, Nat.sqrt_eq] at hr; exact hr
    rw [hsr] at hsq
    unfold k at hsq
    omega
  refine ⟨k, hns, ?_, ?_⟩
  · let S := {j : ℕ | 0 < j ∧ (cfState k j).2 = 1}
    have hmem : l+1 ∈ S := ⟨by omega, by rwa [Nat.add_comm]⟩
    change sInf S = l+1
    apply le_antisymm (Nat.sInf_le hmem)
    obtain ⟨hpos, hret⟩ := Nat.sInf_mem (show S.Nonempty from ⟨_, hmem⟩)
    by_contra! hlt
    exact he (sInf S - 1) (by omega) (by rwa [show 1 + (sInf S - 1) = sInf S by omega])
  · rw [← Nat.sqrt_lt']
    rw [hr]
    unfold r
    omega

/-- Descent for even squarefree radicands in the explicit finite search range. -/
def H1 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≠ 9 →
    ∀ k : ℕ, 2 ∣ k → Squarefree k → ¬ IsSquare k →
      period k = Nat.nth Nat.Prime (n-1) →
      k < (3^(Nat.nth Nat.Prime (n-1) - 1) + 2)^2 →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k

/-- Descent for even radicands containing a nontrivial square factor. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → n ≠ 9 →
    ∀ k : ℕ, 2 ∣ k → ¬ Squarefree k → ¬ IsSquare k →
      period k = Nat.nth Nat.Prime (n-1) →
      k < (3^(Nat.nth Nat.Prime (n-1) - 1) + 2)^2 →
      ∃ j < k, ¬ IsSquare j ∧ period j = period k

theorem main : H1 → H2 → OMA.R_oeis_a350545_R1.H1 := by
  intro hfree hrep n hn hn9 heven
  let p := Nat.nth Nat.Prime (n-1)
  have hp : 0 < p := (Nat.prime_nth_prime _).pos
  let S := {k : ℕ | ¬ IsSquare k ∧ period k = p}
  obtain ⟨b, hb, hper, hbound⟩ := prescribedPeriod (p-1)
  rw [Nat.sub_add_cancel hp] at hper
  have hb' : b ∈ S := ⟨hb, hper⟩
  have hmin : a n ∈ S := Nat.sInf_mem ⟨b, hb'⟩
  have hlt : a n < (3^(p-1)+2)^2 := lt_of_le_of_lt (Nat.sInf_le hb') hbound
  have hex : ∃ j < a n, ¬ IsSquare j ∧ period j = period (a n) := by
    by_cases h : Squarefree (a n)
    · exact hfree n hn hn9 _ heven h hmin.1 hmin.2 hlt
    · exact hrep n hn hn9 _ heven h hmin.1 hmin.2 hlt
  obtain ⟨j, hj, hjns, hjper⟩ := hex
  have hj' : j ∈ S := ⟨hjns, hjper.trans hmin.2⟩
  exact (not_lt_of_ge (Nat.sInf_le hj')) hj

end OMA.R_oeis_a350545_R1_H1_R1
