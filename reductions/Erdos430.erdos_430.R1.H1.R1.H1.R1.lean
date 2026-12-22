import OMAReductions.R_Erdos430_erdos_430_R1_H1_R1

open Filter

namespace OMA.R_Erdos430_erdos_430_R1_H1_R1_H1_R1

/-- Short interval Goldbach for 2c. Every block of offsets of length
⌊√c / 32⌋ starting within 2√c of the center contains a representation. -/
def H1 : Prop :=
  ∀ᶠ c : ℕ in atTop, ∀ a : ℕ, a ≤ 2 * c.sqrt →
    ∃ d ∈ Finset.Icc a (a + c.sqrt / 32), (c - d).Prime ∧ (c + d).Prime

/-- Elementary spacing of squares. Starting just above √D leaves room for
two consecutive blocks before the square increases by half the center. -/
def H2 : Prop :=
  ∀ᶠ c : ℕ in atTop, ∀ D : ℕ, D ≤ 2 * c →
    D.sqrt + 2 + c.sqrt / 32 ≤ 2 * c.sqrt ∧
    ∀ d : ℕ, D.sqrt < d → d ≤ D.sqrt + 2 + 2 * (c.sqrt / 32) →
      5 * d ≤ c ∧ 2 * (d * d) < 2 * D + c

theorem main : H1 → H2 → OMA.R_Erdos430_erdos_430_R1_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and h2)
  unfold OMA.R_Erdos430_erdos_430_R1_H1_R1.H1
  filter_upwards [eventually_ge_atTop ((N + 10) * (N + 10) + 1)] with n hn _
  let c := (n - 1).sqrt + 1
  have hc : N + 10 ≤ (n - 1).sqrt := Nat.le_sqrt.mpr (by omega)
  have hc10 : 10 ≤ c := by omega
  obtain ⟨hg, hs⟩ := hN c (by omega)
  have hu : n - 1 < c * c := Nat.sqrt_lt.mp (by unfold c; omega)
  have hl : (n - 1).sqrt * (n - 1).sqrt ≤ n - 1 := Nat.le_sqrt.mp le_rfl
  let D := c * c - (n - 1)
  have he : D + (n - 1) = c * c := by omega
  have hD : D ≤ 2 * c := by unfold c at he ⊢; linarith only [hl, he]
  obtain ⟨ha, hb⟩ := hs D hD
  obtain ⟨d, hd, pd, qd⟩ := hg (D.sqrt + 1) (by omega)
  obtain ⟨e, he', pe, qe⟩ := hg (D.sqrt + 2 + c.sqrt / 32) ha
  replace hd := Finset.mem_Icc.mp hd
  replace he' := Finset.mem_Icc.mp he'
  let S := (Finset.Icc 3 (n - 1).sqrt).filter fun p =>
    p.Prime ∧ n < 2 * (p * p) ∧ ((n - 1) / p).Prime
  have hit (x : ℕ) (hx : D.sqrt < x) (hy : x ≤ D.sqrt + 2 + 2 * (c.sqrt / 32))
      (hp : (c - x).Prime) (hq : (c + x).Prime) : c - x ∈ S ∧ x ≤ c := by
    obtain ⟨hsmall, hsq⟩ := hb x hx hy
    have hlow : D < x * x := Nat.sqrt_lt.mp hx
    have hsub : c - x + x = c := by omega
    have hid : (c + x) * (c - x) + x * x = c * c := by
      linarith only [congrArg (fun y : ℕ => (c + x) * y) hsub]
    have hdiv : (n - 1) / (c - x) = c + x := by
      apply Nat.div_eq_of_lt_le
      · omega
      · rw [Nat.succ_mul]; omega
    have hband : n < 2 * ((c - x) * (c - x)) := by
      have hr : 4 * c ≤ 5 * (c - x) := by omega
      have hh : c * c < 2 * ((c - x) * (c - x)) := by
        linarith only [Nat.mul_le_mul hr hr, Nat.mul_pos (show 0 < c by omega) (show 0 < c by omega)]
      omega
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      hp, hband, ?_⟩, by omega⟩
    rwa [hdiv]
  obtain ⟨hmd, hdc⟩ := hit d (by omega) (by omega) pd qd
  obtain ⟨hme, hec⟩ := hit e (by omega) (by omega) pe qe
  exact Finset.one_lt_card.mpr ⟨_, hmd, _, hme, by omega⟩

end OMA.R_Erdos430_erdos_430_R1_H1_R1_H1_R1
