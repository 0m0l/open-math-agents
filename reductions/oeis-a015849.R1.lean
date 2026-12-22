import OMAStatements.S_oeis_a015849

-- Credit: @TheBeems
-- Prime family: Robert Israel, OEIS A015849 (2019), desk #539160.
namespace OMA.R_oeis_a015849_R1

open OMA.S_oeis_a015849

-- The following lemma is due to @Alewawa.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6fe3f990541c58ce06db00c43a81db6f3f8da91d/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

private theorem pair_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq8 : 8 < q) (he : p + 9 = 8 * q) : p ∈ a015849Set := by
  have hc : Nat.Coprime 8 q :=
    (hq.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hq8) (Nat.le_of_dvd (by decide) hd))).symm
  have h8 : Nat.totient 8 = 4 := by decide
  have hs : sigma p = p + 1 := by
    have hu := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
    simpa [Finset.sum_range_succ, Nat.add_comm] using hu
  change 1 ≤ p ∧ p % 3 ≠ 0 ∧ Nat.totient (p + 9) ∣ sigma p
  refine ⟨by omega, ?_, 2, ?_⟩
  · intro hm
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hm
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · rw [hs, he, Nat.totient_mul hc, h8, Nat.totient_prime hq]
    omega

-- In arbitrarily late blocks, more than half the fourth-root survivors
-- survive the cube-root cut. D may overcount and A may undercount.
def H1 : Prop :=
  ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    ∃ D A : Finset ℕ, D.card < 2 * A.card ∧
      (∀ v : ℕ, 1 < v → v < v.minFac ^ 4 →
        (∃ q : ℕ, q.Prime ∧ X ≤ q ∧ q < 2 * X ∧ v + 9 = 8 * q) → v ∈ D) ∧
      ∀ v ∈ A, 1 < v ∧ v < v.minFac ^ 3 ∧
        ∃ q : ℕ, q.Prime ∧ X ≤ q ∧ q < 2 * X ∧ v + 9 = 8 * q

-- Eventually balanced products account for at most half the same baseline.
-- E may undercount the baseline and P may overcount the ordered pairs.
def H2 : Prop :=
  ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∃ E : Finset ℕ, ∃ P : Finset (ℕ × ℕ), 2 * P.card ≤ E.card ∧
      (∀ v ∈ E, 1 < v ∧ v < v.minFac ^ 4 ∧
        ∃ q : ℕ, q.Prime ∧ X ≤ q ∧ q < 2 * X ∧ v + 9 = 8 * q) ∧
      ∀ a b : ℕ, a.Prime → b.Prime → a ≤ b → a * b < a ^ 3 →
        (∃ q : ℕ, q.Prime ∧ X ≤ q ∧ q < 2 * X ∧ a * b + 9 = 8 * q) → (a, b) ∈ P

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a015849.main := by
  intro h1 h2
  change a015849Set.Infinite
  intro hfin
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨N, hN⟩ := h2
  obtain ⟨X, hX, D, A, ha, hd, hs⟩ := h1 (B + N + 10)
  obtain ⟨E, P, hp, he, hc⟩ := hN X (by omega)
  have hsub : E ⊆ D := by
    intro v hv
    obtain ⟨h, hf, hb⟩ := he v hv
    exact hd v h hf hb
  let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  have him : A ⊆ P.image f := by
    intro v hv
    obtain ⟨h, hf, q, hq, hl, hu, heq⟩ := hs v hv
    have hcomp : ¬v.Prime := by
      intro hpr
      have hle : v ≤ B := hB (pair_mem hpr hq (by omega) heq)
      omega
    obtain ⟨s, hsp, hle, hmul⟩ := semiprime_of_rough_composite h hcomp hf
    have hmem : (v.minFac, s) ∈ P :=
      hc v.minFac s (Nat.minFac_prime (by omega)) hsp hle
        (by rw [← hmul]; exact hf) ⟨q, hq, hl, hu, by rw [← hmul, heq]⟩
    exact Finset.mem_image.mpr ⟨(v.minFac, s), hmem, hmul.symm⟩
  have hED := Finset.card_le_card hsub
  have hAP : A.card ≤ P.card := (Finset.card_le_card him).trans Finset.card_image_le
  omega

end OMA.R_oeis_a015849_R1
