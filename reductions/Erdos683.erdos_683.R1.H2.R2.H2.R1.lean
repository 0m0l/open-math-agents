import OMAReductions.R_Erdos683_erdos_683_R1_H2_R2

/-! Reduce uniform smooth gaps to prime gaps and disjoint intervals beyond twice the threshold. -/
namespace OMA.R_Erdos683_erdos_683_R1_H2_R2_H2_R1

/-- A fixed multiplicative loss in distance costs a doubling of the
denominator of the saving exponent. -/
private lemma slack {a y d M : ℕ} (h : a ^ (d + 1) ≤ (9 * y) ^ d)
    (hy : 9 ^ (2 * d) ≤ y) (hm : 2 * d + 1 ≤ M) (ha : a ≤ y) :
    a ≤ Nat.nthRoot (M + 1) (y ^ M) := by
  apply (Nat.le_nthRoot_iff (by omega)).2
  apply E683Gap.raise_exponent (m := 2 * d + 1) _ ha hm
  calc
    a ^ (2 * d + 1 + 1) = (a ^ (d + 1)) ^ 2 := by
      rw [← pow_mul]; congr 1; omega
    _ ≤ ((9 * y) ^ d) ^ 2 := Nat.pow_le_pow_left h _
    _ = 9 ^ (2 * d) * y ^ (2 * d) := by rw [← pow_mul, Nat.mul_comm d 2, mul_pow]
    _ ≤ y ^ (2 * d + 1) := by rw [pow_succ, Nat.mul_comm (y ^ (2 * d))]; exact Nat.mul_le_mul_right _ hy

/-- Classical Sylvester-Schur, used only below the asymptotic cutoffs. -/
def H1 : Prop := ∀ y : ℕ, 101 ≤ y → Erdos961.Erdos961Prop y y

/-- A power saving for the distance to the next prime. -/
def H2 : Prop := ∃ d N : ℕ, 1 ≤ d ∧ ∀ x : ℕ, N ≤ x →
  ∃ p : ℕ, p.Prime ∧ x ≤ p ∧ (p - x) ^ (d + 1) ≤ x ^ d

/-- Beyond twice the threshold, test only the disjoint cells of one grid.
The mesh may be chosen separately for each threshold. -/
def H3 : Prop := ∃ d N : ℕ, 1 ≤ d ∧ ∀ y : ℕ, N ≤ y →
  ∃ L : ℕ, 0 < L ∧ (L - 1) ^ (d + 1) ≤ y ^ d ∧
    ∀ q : ℕ, 2 * y ≤ q * L →
      ∃ i ∈ Set.Ico (q * L) (q * L + L), ∃ p : ℕ, p.Prime ∧ p ∣ i ∧ y < p

theorem main : H1 → H2 → H3 → OMA.R_Erdos683_erdos_683_R1_H2_R2.H2 := by
  rintro small ⟨d, D, hd, near⟩ ⟨e, E, he, far⟩
  let N := D + E + 9 ^ (2 * d) + 9 ^ (2 * e + 2)
  let M := N * N + 2 * d + 2 * e + 1
  refine ⟨M, by dsimp [M]; omega, ?_⟩
  intro y hy x hx
  by_cases low : y < N
  · have h := E683Gap.absorb (k := y - 1) (p := y) (M := M) (by omega) (by omega)
      (le_trans (Nat.mul_le_mul (by omega : y - 1 ≤ N) (by omega : y - 1 ≤ N)) (by dsimp [M]; omega))
    have b := (Nat.le_nthRoot_iff (by omega : M + 1 ≠ 0)).2 h
    obtain ⟨i, ⟨l, u⟩, hi⟩ := small y hy x hx
    exact ⟨i, ⟨l, by omega⟩, hi⟩
  have cut := Nat.le_of_not_lt low
  have last := (Nat.le_add_left _ _).trans cut
  have prev := (Nat.le_add_right _ _).trans cut
  have mid := (Nat.le_add_left _ _).trans prev
  have first := (Nat.le_add_right _ _).trans prev
  have bound : ∀ a r : ℕ, a ^ (r + 1) ≤ (9 * y) ^ r → 9 ^ (2 * r) ≤ y →
      2 * r + 1 ≤ M → a ≤ Nat.nthRoot (M + 1) (y ^ M) := by
    intro a r h hpow hm
    apply slack h hpow hm
    by_contra! bad
    have h3 : 9 ^ r ≤ y := le_trans (Nat.pow_le_pow_right (by decide) (by omega : r ≤ 2*r)) hpow
    rw [mul_pow] at h
    have hlt : y ^ (r + 1) < a ^ (r + 1) := Nat.pow_lt_pow_left bad (by omega)
    rw [pow_succ, Nat.mul_comm] at hlt
    exact (not_lt_of_ge (Nat.mul_le_mul_right (y ^ r) h3)) (lt_of_lt_of_le hlt h)
  by_cases close : x ≤ 2 * y
  · obtain ⟨p, hp, xp, dist⟩ := near x (by omega)
    have b := bound (p - x) d (dist.trans (Nat.pow_le_pow_left (by omega) _))
      mid (by dsimp [M]; omega)
    exact ⟨p, ⟨xp, by omega⟩, (E683Gap.not_smooth_iff (by omega)).2
      ⟨p, hp, dvd_refl _, by omega⟩⟩
  obtain ⟨L, hL, mesh, grid⟩ := far y (by omega)
  let q := (x - 1) / L + 1
  have lo : x ≤ q * L := by
    have := Nat.lt_div_mul_add (a := x - 1) hL
    dsimp [q]; rw [Nat.succ_mul]; omega
  have up : q * L ≤ x - 1 + L := by
    dsimp [q]; rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  obtain ⟨i, ⟨l, u⟩, p, hp, dv, big⟩ := grid q (by omega)
  have hpow : 9 ^ (2 * e + 2) ≤ y := last
  have b : i - x ≤ Nat.nthRoot (M + 1) (y ^ M) := by
    by_cases one : L = 1
    · have : i - x = 0 := by omega
      rw [this]; exact Nat.zero_le _
    have h : (i - x) ^ (e + 1) ≤ (3 * (L - 1)) ^ (e + 1) :=
      Nat.pow_le_pow_left (by omega) _
    apply bound _ e _ (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hpow) (by dsimp [M]; omega)
    rw [mul_pow] at h
    rw [mul_pow]
    have c : 3 ^ (e + 1) ≤ 9 ^ e := by
      rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact h.trans (Nat.mul_le_mul c mesh)
  exact ⟨i, ⟨by omega, by omega⟩, (E683Gap.not_smooth_iff (by omega)).2 ⟨p, hp, dv, big⟩⟩

end OMA.R_Erdos683_erdos_683_R1_H2_R2_H2_R1
