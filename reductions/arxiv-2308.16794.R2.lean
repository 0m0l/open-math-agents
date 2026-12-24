import OMAStatements.S_arxiv_2308_16794
import Mathlib

namespace OMA.R_arxiv_2308_16794_R2
open Filter MeasureTheory OMA.S_arxiv_2308_16794
open scoped Topology

/-- Doubling a positive frequency increases its conformal energy
by at least the ratio at one, strictly for frequencies above one. -/
def H1 : Prop :=
  ∀ (a : ℝ) (L : ℕ → ℝ), 0 < a → a < 1 / 2 →
    L 0 = 1 → (∀ n : ℕ, L (n+1) = L n * (n + 1 - a) / (n + a)) →
    ∀ n : ℕ, 1 ≤ n →
      L n ≤ (1 - (1-2*a)/(2-a)) * L (2*n) ∧
      (2 ≤ n → L n < (1 - (1-2*a)/(2-a)) * L (2*n))

/-- Sum the strict multiplier comparison, allowing for equality
on the first harmonic when the undoubled Sobolev bound is strict. -/
def H2 : Prop :=
  ∀ (c E D M N : ℝ) (L X : ℕ → ℝ),
    0 < c → c < 1 → 0 < D → D ≤ E - M →
    (∀ n : ℕ, 1 ≤ n → L n ≤ (1-c) * L (2*n) ∧ (2 ≤ n → L n < (1-c) * L (2*n))) →
    (∀ n, 0 ≤ X n) →
    Summable (fun n => L (n+1) * X n) →
    Summable (fun n => L (2*(n+1)) * X n) →
    M + (∑' n, L (2*(n+1)) * X n) ≤ E →
    N ≤ M + (∑' n, L (n+1) * X n) →
    (N < M + (∑' n, L (n+1) * X n) ∨ ∃ n, 1 ≤ n ∧ 0 < X n) →
    c < (E - N) / D

/-- Compactness at the threshold and rearrangement of profiles whose
superlevel sets have zero first moment in a stereographic chart. -/
def H3 : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 →
    let a := 1/2 - s
    let c := 4*s/(3+2*s)
    let I := sInf {q : ℝ | ∃ f : ℝ → ℝ, Admissible s f ∧ q = quotient s f}
    I ≤ c ∧
    ((I < c ∨ ∃ f : ℕ → ℝ → ℝ,
      (∀ n, Admissible s (f n) ∧ energy s (f n) = 1) ∧
      Tendsto (fun n => quotient s (f n)) atTop (𝓝 c) ∧
      ¬ Tendsto (fun n => distanceSquared s (f n)) atTop (𝓝 0)) →
    (∃ f, Admissible s f ∧ quotient s f = I ∧
      ((∃ h b : ℝ, 0 < h ∧ ∀ t : ℝ,
        let A := {x : ℝ | t < Real.rpow (1+x^2) a * f (h*x+b)}
        (∫ x in A, (1-x^2)/(1+x^2)^2) = 0 ∧ (∫ x in A, 2*x/(1+x^2)^2) = 0) →
      let E := (energy s f).toReal
      let N := sobolevConstant s * (eLpNorm f (criticalExponent s) volume).toReal ^ 2
      ∃ (M : ℝ) (L X : ℕ → ℝ),
        L 0 = 1 ∧ (∀ n : ℕ, L (n+1) = L n * (n + 1 - a) / (n + a)) ∧
        distanceSquared s f ≤ E - M ∧ (∀ n, 0 ≤ X n) ∧
        Summable (fun n => L (n+1) * X n) ∧
        Summable (fun n => L (2*(n+1)) * X n) ∧
        M + (∑' n, L (2*(n+1)) * X n) ≤ E ∧
        N ≤ M + (∑' n, L (n+1) * X n) ∧
        (N < M + (∑' n, L (n+1) * X n) ∨ ∃ n, 1 ≤ n ∧ 0 < X n))))

/-- Rigidity question for a global minimizer at or below the local threshold. -/
def H4 : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 / 2 →
    ∀ f : ℝ → ℝ, Admissible s f → quotient s f ≤ 4*s/(3+2*s) →
      quotient s f = sInf {q : ℝ | ∃ g : ℝ → ℝ, Admissible s g ∧ q = quotient s g} →
      ∃ h b : ℝ, 0 < h ∧ ∀ t : ℝ,
        let A := {x : ℝ | t < Real.rpow (1+x^2) (1/2-s) * f (h*x+b)}
        (∫ x in A, (1-x^2)/(1+x^2)^2) = 0 ∧ (∫ x in A, 2*x/(1+x^2)^2) = 0

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2308_16794.main := by
  intro spectrum transfer profiles rigid s hs ht
  let c := 4*s/(3+2*s)
  let a := 1/2-s
  let I := sInf {q : ℝ | ∃ g : ℝ → ℝ, Admissible s g ∧ q = quotient s g}
  obtain ⟨le, produce⟩ := profiles s hs ht
  have rule : ¬ (I < c ∨ ∃ f : ℕ → ℝ → ℝ,
      (∀ n, Admissible s (f n) ∧ energy s (f n) = 1) ∧
      Tendsto (fun n => quotient s (f n)) atTop (𝓝 c) ∧
      ¬ Tendsto (fun n => distanceSquared s (f n)) atTop (𝓝 0)) := by
    intro bad
    obtain ⟨f,ad,eq,cond⟩ := produce bad
    have fc : quotient s f ≤ c := le_trans eq.le le
    obtain ⟨M,L,X,init,recL,dist,nonneg,sum1,sum2,up,lo,strict⟩ :=
      cond (rigid s hs ht f ad fc eq)
    have ha : 0 < a := by unfold a; linarith
    have cmp := spectrum a L ha (by unfold a; linarith) init recL
    have identity : (1-2*a)/(2-a) = c := by
      unfold a c
      have h : 0 < 2 - (1/2 - s) := by linarith
      apply (div_eq_div_iff h.ne' (by positivity)).mpr
      ring
    rw [identity] at cmp
    have small : c < 1 := (div_lt_one (by positivity : 0 < 3+2*s)).mpr (by linarith)
    exact (not_lt_of_ge fc) (transfer c _ _ M _ L X (by unfold c; positivity) small
      ad.2.2 dist cmp nonneg sum1 sum2 up lo strict)
  refine ⟨le_antisymm le (le_of_not_gt (fun h => rule (.inl h))), ?_⟩
  intro f adm lim
  by_contra far
  exact rule (.inr ⟨f,adm,lim,far⟩)

end OMA.R_arxiv_2308_16794_R2
