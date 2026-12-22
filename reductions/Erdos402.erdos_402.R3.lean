import FormalConjectures.ErdosProblems.«402»
import Mathlib.NumberTheory.MaricaSchoenheim
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.GCDMonoid.Finset

/-! # Graham's gcd bound: the scaled-squarefree reduction -/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos402_erdos_402_R3

/-- Graham's bound for positive dilates of finite sets of squarefree integers. -/
def H1 : Prop :=
  ∀ (B : Finset ℕ) (d : ℕ), B.Nonempty → 0 < d →
    (∀ b ∈ B, Squarefree b) →
    ∃ a ∈ B.image (d * ·), ∃ b ∈ B.image (d * ·),
      (a.gcd b : ℚ) ≤ (a : ℚ) / ((B.image (d * ·)).card : ℚ)

/-- The remaining case: some prime has valuations differing by at least two. -/
def H2 : Prop :=
  ∀ A : Finset ℕ, 0 ∉ A → A.Nonempty →
    (∃ p : ℕ, p.Prime ∧ ∃ x ∈ A, ∃ y ∈ A,
      y.factorization p + 2 ≤ x.factorization p) →
    ∃ a ∈ A, ∃ b ∈ A, a.gcd b * A.card ≤ a

theorem rational_bound {a b n : ℕ} (hn : 0 < n) (h : a.gcd b * n ≤ a) :
    (a.gcd b : ℚ) ≤ (a : ℚ) / (n : ℚ) := by
  apply (le_div_iff₀ (show (0 : ℚ) < (n : ℚ) by exact_mod_cast hn)).2
  exact_mod_cast h

theorem scaled_squarefree : H1 := by
  intro B d hB hd hsq
  let e : Fin B.card ↪o ℕ := B.orderEmbOfFin rfl
  let f : ℕ → ℕ := fun i => if hi : i < B.card then e ⟨i, hi⟩ else 1
  have hval (i : ℕ) (hi : i < B.card) : f i = e ⟨i, hi⟩ := dif_pos hi
  have hmem (i : ℕ) (hi : i < B.card) : f i ∈ B := by
    rw [hval i hi]
    exact B.orderEmbOfFin_mem rfl ⟨i, hi⟩
  have hmono : StrictMonoOn f (Set.Iio B.card) := by
    intro i hi j hj hij
    rw [hval i hi, hval j hj]
    exact e.strictMono (show (⟨i, hi⟩ : Fin B.card) < ⟨j, hj⟩ from hij)
  have hn : 0 < B.card := Finset.card_pos.mpr hB
  obtain ⟨i, hi, j, hj, hij⟩ := Nat.grahamConjecture_of_squarefree f
    (fun k hk => hsq _ (hmem k hk)) hn.ne' hmono
  have hc : (B.image (d * ·)).card = B.card :=
    Finset.card_image_of_injective B (fun _ _ h => mul_left_cancel₀ hd.ne' h)
  refine ⟨d * f i, Finset.mem_image_of_mem _ (hmem i hi),
    d * f j, Finset.mem_image_of_mem _ (hmem j hj), ?_⟩
  rw [hc]
  apply rational_bound hn
  rw [Nat.gcd_mul_left, mul_assoc]
  exact Nat.mul_le_mul_left d hij

/-- With no valuation gap, division by the common gcd leaves only squarefree numbers. -/
private theorem scaled_of_no_gap (A : Finset ℕ) (h₀ : 0 ∉ A) (hA : A.Nonempty)
    (hgap : ¬ ∃ p : ℕ, p.Prime ∧ ∃ x ∈ A, ∃ y ∈ A,
      y.factorization p + 2 ≤ x.factorization p) :
    ∃ (B : Finset ℕ) (d : ℕ), B.Nonempty ∧ 0 < d ∧
      (∀ b ∈ B, Squarefree b) ∧ A = B.image (d * ·) := by
  let d : ℕ := A.gcd id
  have hdvd (a : ℕ) (ha : a ∈ A) : d ∣ a := Finset.gcd_dvd ha
  have hnz (a : ℕ) (ha : a ∈ A) : a ≠ 0 := fun h => h₀ (h ▸ ha)
  have hd : d ≠ 0 := by
    obtain ⟨a, ha⟩ := hA
    intro hz
    exact hnz a ha (by simpa [hz] using hdvd a ha)
  have hscale (a : ℕ) (ha : a ∈ A) : d * (a / d) = a := by
    rw [mul_comm, Nat.div_mul_cancel (hdvd a ha)]
  have hsq (a : ℕ) (ha : a ∈ A) : Squarefree (a / d) := by
    apply Nat.squarefree_of_factorization_le_one
    · intro hz
      apply hnz a ha
      simpa [hz] using (hscale a ha).symm
    · intro p
      rw [Nat.factorization_div (hdvd a ha)]
      change a.factorization p - d.factorization p ≤ 1
      by_cases hp : p.Prime
      · have hlower (b : ℕ) (hb : b ∈ A) : a.factorization p - 1 ≤ b.factorization p := by
          have h : ¬ b.factorization p + 2 ≤ a.factorization p :=
            fun hab => hgap ⟨p, hp, a, ha, b, hb, hab⟩
          omega
        have hpow : p ^ (a.factorization p - 1) ∣ d :=
          Finset.dvd_gcd (fun b hb =>
            (hp.pow_dvd_iff_le_factorization (hnz b hb)).2 (hlower b hb))
        have h := (hp.pow_dvd_iff_le_factorization hd).1 hpow
        omega
      · rw [Nat.factorization_eq_zero_of_not_prime a hp]
        simp
  refine ⟨A.image (· / d), d, hA.image _, Nat.pos_of_ne_zero hd, ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact hsq a ha
  · ext a
    constructor
    · intro ha
      exact Finset.mem_image.mpr ⟨a / d, Finset.mem_image_of_mem _ ha, hscale a ha⟩
    · intro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
      rwa [hscale c hc]

/-- Conversely, scaling adds the same exponent to every valuation, so it cannot
create a gap of two among squarefree numbers. -/
theorem scaled_squarefree_iff_no_gap (A : Finset ℕ) (h₀ : 0 ∉ A) (hA : A.Nonempty) :
    (∃ (B : Finset ℕ) (d : ℕ), B.Nonempty ∧ 0 < d ∧
      (∀ b ∈ B, Squarefree b) ∧ A = B.image (d * ·)) ↔
    ¬ (∃ p : ℕ, p.Prime ∧ ∃ x ∈ A, ∃ y ∈ A,
      y.factorization p + 2 ≤ x.factorization p) := by
  refine ⟨?_, scaled_of_no_gap A h₀ hA⟩
  rintro ⟨B, d, _, hd, hs, rfl⟩ ⟨p, _, x, hx, y, hy, hgap⟩
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  have hsu := hs u hu
  have hsv := hs v hv
  rw [Nat.factorization_mul hd.ne' hsu.ne_zero,
    Nat.factorization_mul hd.ne' hsv.ne_zero] at hgap
  change d.factorization p + v.factorization p + 2 ≤
    d.factorization p + u.factorization p at hgap
  have hle := hsu.natFactorization_le_one p
  omega

theorem main : H1 → H2 → type_of% @Erdos402.erdos_402 := by
  intro h1 h2 A h₀ hA
  by_cases hg : ∃ p : ℕ, p.Prime ∧ ∃ x ∈ A, ∃ y ∈ A,
    y.factorization p + 2 ≤ x.factorization p
  · obtain ⟨a, ha, b, hb, h⟩ := h2 A h₀ hA hg
    exact ⟨a, ha, b, hb, rational_bound (Finset.card_pos.mpr hA) h⟩
  · obtain ⟨B, d, hB, hd, hsq, hEq⟩ := scaled_of_no_gap A h₀ hA hg
    simpa only [hEq] using h1 B d hB hd hsq

end OMA.R_Erdos402_erdos_402_R3
