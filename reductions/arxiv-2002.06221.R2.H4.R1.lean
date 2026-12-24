import OMAReductions.R_arxiv_2002_06221_R2
import Mathlib

namespace OMA.R_arxiv_2002_06221_R2_H4_R1
open Finset MeasureTheory

private noncomputable def decay (i j : ℕ) : ℝ :=
  if i ≤ j then (1/2 : ℝ)^(j-i) else 0

private noncomputable def portion {d : ℕ} (a b : Fin d → ℝ) (ψ : ℕ+ → ℝ)
    (u v : ℝ) (N : ℕ) : ℝ :=
  (volume (Set.Ioo u v ∩ {t : ℝ | ∃ q : ℕ+, N ≤ (q : ℕ) ∧
    ∃ p : Fin d → ℤ, ∀ i, |((q : ℕ) : ℝ) * (a i * t + b i) - (p i : ℝ)| < ψ q})).toReal / (v-u)

private def fits {k : ℕ} (A B D E : Fin k → ℝ) (N R : ℝ) : Prop :=
  ∃ i, A i ≤ N*R ∧ B i ≤ R ∧ D i ≤ N ∧ E i ≤ 1

private def input {k : ℕ} (A B D E : Fin k → ℝ) (δ N U K : ℝ) : Prop :=
  0 < δ ∧ 0 < N ∧ 0 < U ∧ 0 ≤ K ∧ K*U^2 ≤ 1 ∧
  fits A B D E N U ∧ ¬ fits A B D E N δ ∧
  (∀ i, B i ≤ U → D i ≤ N → E i ≤ 1 → 1 ≤ A i ∧ D i ≤ K*B i)

private def chosen {k : ℕ} (A B D E : Fin k → ℝ) (δ N U R T : ℝ) : Prop :=
  0 < R ∧ 0 < T ∧ δ < R ∧ R ≤ U ∧ T ≤ N ∧ 1 ≤ T*R ∧
  (∀ r, fits A B D E N r → R ≤ r) ∧
  ∃ i, A i = T*R ∧ B i ≤ R ∧ D i ≤ T ∧ E i ≤ 1

/-- Choose the first usable radius and force an active denominator minor. -/
def H1 : Prop :=
  ∀ (k : ℕ) (A B D E : Fin k → ℝ) (δ N U K : ℝ),
    input A B D E δ N U K → ∃ R T, chosen A B D E δ N U R T

/-- A later box with comparable covering radius cannot have much smaller error. -/
def H2 : Prop :=
  ∀ (k : ℕ) (A B D E a b d e : Fin k → ℝ) (δ N U R T σ n u r t h : ℝ),
    chosen A B D E δ N U R T → chosen a b d e σ n u r t →
    (∀ i, A i ≤ a i ∧ B i ≤ b i ∧ D i ≤ d i ∧ E i ≤ e i) →
    R/T ≤ 2*(r/t) → 0 < δ → 0 < h → σ = h*δ →
    σ/r ≤ 4*h*(δ/R)

/-- A full-measure denominator tail supplies a single direct block. -/
def H3 : Prop :=
  ∀ c C : ℝ, 0 < c → 8*c ≤ 1 → 1 ≤ C →
  ∀ p : ℝ, 1 ≤ p →
    ∃ (I : Finset ℕ) (b : ℕ → ℕ) (e : ℕ → ℝ) (m : ℕ)
      (w : Fin m → ℝ) (F : ℕ → Fin m → ℝ),
      (∀ x, 0 ≤ w x) ∧ (∑ x, w x) ≤ p ∧
      (∀ i ∈ I, 0 ≤ e i) ∧ 8 ≤ ∑ i ∈ I, e i ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≤ j → b i = b j → e j ≤ 4 * (1/2 : ℝ)^(j-i) * e i) ∧
      (∀ i ∈ I, c * e i ≤ ∑ x, w x * F i x) ∧
      (∀ i ∈ I, ∀ j ∈ I, (∑ x, w x * F i x * F j x) ≤ C *
        (e i * e j + decay (b i) (b j) * e j + decay (b j) (b i) * e i))

/-- Local estimates for a finite collection of subgroups. The first-radius
choice and the repeated-bin charge are handled separately. -/
def H4 : Prop :=
  ∀ (d : ℕ) (ψ : ℕ+ → ℝ), (∀ q, 0 < ψ q) → Antitone ψ →
    ¬ Summable (fun q : ℕ+ => (ψ q) ^ d) →
    ∀ a z : Fin d → ℝ, a ≠ 0 → ∃ c C : ℝ, 0 < c ∧ 8*c ≤ 1 ∧ 1 ≤ C ∧
    ∀ u v : ℝ, u < v → ∀ N : ℕ,
    1 ≤ portion a z ψ u v N ∨
    ∃ (I : Finset ℕ) (k : ℕ) (A B D E : ℕ → Fin k → ℝ) (δ Q U : ℕ → ℝ) (K : ℝ),
      (∀ i ∈ I, input (A i) (B i) (D i) (E i) (δ i) (Q i) (U i) K) ∧
      (∀ i ∈ I, ∀ j ∈ I, i ≤ j → δ j = (1/2 : ℝ)^(j-i) * δ i ∧
        ∀ l, A i l ≤ A j l ∧ B i l ≤ B j l ∧ D i l ≤ D j l ∧ E i l ≤ E j l) ∧
      8 ≤ (∑ i ∈ I, δ i / U i) ∧
      ∀ R T : ℕ → ℝ,
      (∀ i ∈ I, chosen (A i) (B i) (D i) (E i) (δ i) (Q i) (U i) (R i) (T i)) →
      let e := fun i => δ i / R i
      ∃ (b : ℕ → ℕ) (m : ℕ) (w : Fin m → ℝ) (F : ℕ → Fin m → ℝ),
      (∀ x, 0 ≤ w x) ∧ (∑ x, w x) ≤ portion a z ψ u v N ∧
      (∀ i ∈ I, ∀ j ∈ I, b i = b j → R i / T i ≤ 2 * (R j / T j)) ∧
      (∀ i ∈ I, c * e i ≤ ∑ x, w x * F i x) ∧
      (∀ i ∈ I, ∀ j ∈ I, (∑ x, w x * F i x * F j x) ≤ C *
        (e i * e j + decay (b i) (b j) * e j + decay (b j) (b i) * e i))

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2002_06221_R2.H4 := by
  intro tune compare direct localEst d ψ hp mono div a z ha
  obtain ⟨c,C,cp,cs,Cl,setup⟩ := localEst d ψ hp mono div a z ha
  refine ⟨c,C,cp,by linarith,?_⟩
  intro u v uv N
  rcases setup u v uv N with full|⟨I,k,A,B,D,E,δ,Q,U,K,ok,grow,big,applyBox⟩
  · exact direct c C cp cs Cl _ full
  have pick : ∀ i, ∃ R T, i ∈ I →
      chosen (A i) (B i) (D i) (E i) (δ i) (Q i) (U i) R T := by
    intro i
    by_cases h : i ∈ I
    · obtain ⟨r,t,good⟩ := tune k _ _ _ _ _ _ _ K (ok i h)
      exact ⟨r,t,fun _ => good⟩
    · exact ⟨0,0,fun hi => (h hi).elim⟩
  choose R T good using pick
  obtain ⟨b,m,w,F,wn,size,bins,one,two⟩ := applyBox R T good
  refine ⟨I,b,fun i => δ i / R i,m,w,F,wn,size,?_,?_,?_,one,two⟩
  · exact fun i hi => (div_pos (ok i hi).1 (good i hi).1).le
  · exact big.trans (sum_le_sum fun i hi =>
      div_le_div_of_nonneg_left (ok i hi).1.le (good i hi).1 (good i hi).2.2.2.1)
  · intro i hi j hj le eq
    obtain ⟨ds,mn⟩ := grow i hi j hj le
    exact compare k (A i) (B i) (D i) (E i) (A j) (B j) (D j) (E j)
      (δ i) (Q i) (U i) (R i) (T i) (δ j) (Q j) (U j) (R j) (T j) ((1/2 : ℝ)^(j-i))
      (good i hi) (good j hj) mn (bins i hi j hj eq) (ok i hi).1 (by positivity) ds

end OMA.R_arxiv_2002_06221_R2_H4_R1
