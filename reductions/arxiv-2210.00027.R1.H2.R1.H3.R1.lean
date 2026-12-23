import OMAReductions.R_arxiv_2210_00027_R1_H2_R1
import Mathlib

/-!
Use a Hermitian dilation with interlaced rows. Its diagonal vanishes,
so its strict lower triangular part is nilpotent with this dilation
as real part after rescaling. H3 is the finite nilpotent inequality
from Zhouyu Long, arXiv 2610.10158, Corollary 1.6.
-/

namespace OMA.R_arxiv_2210_00027_R1_H2_R1_H3_R1
open OMA.S_arxiv_2210_00027 Finset Filter
open scoped ComplexConjugate Topology

/-- Interlace two copies of the Fourier systems and double the spectrum
with opposite signs. -/
def H1 : Prop := ∀ p : ℝ, 2 < p → ∀ N : ℕ, 0 < N → ∀ a : ℤ →₀ ℝ, ∀ T : Finset ℤ,
    ∀ u v : ℤ → ℂ, (∀ j ∈ a.support, ∀ k ∈ a.support, (∑ r ∈ range N, (u j * conj (u k)) ^ r) =
      if j = k then (N:ℂ) else 0) →
    (∀ j ∈ T, ∀ k ∈ T, (∑ r ∈ range N, (v j * conj (v k)) ^ r) =
      if j = k then (N:ℂ) else 0) →
    ∃ (I : Finset (ℕ × Bool)) (D : ℕ) (o : ℕ × Bool → ℕ)
      (S E : Finset (ℤ × Bool)) (c : ℤ × Bool → ℝ)
      (U V : ℤ × Bool → ℕ × Bool → ℂ),
    let A (r s) := (∑ j ∈ S, (c j:ℂ) * conj (U j r) * U j s)
    let B (r s) := (if o s < o r then -Complex.I else if o r < o s then Complex.I else 0) * A r s
    0 < D ∧ (∀ j ∈ S, ∀ k ∈ S, (∑ r ∈ I, U j r * conj (U k r)) =
      if j = k then (D:ℂ) else 0) ∧ (∀ j ∈ E, ∀ k ∈ E, (∑ r ∈ I, V j r * conj (V k r)) =
      if j = k then (D:ℂ) else 0) ∧
    (∀ r ∈ I, ∀ s ∈ I, o r = o s → A r s = 0) ∧
    (∑ j ∈ S, |c j| ^ p) = 2 * a.sum (fun _ x => |x| ^ p) ∧
    (∑ n ∈ E, |((∑ r ∈ I, ∑ s ∈ I, B r s * V n r * conj (V n s)) / (D:ℂ)^2).re| ^ p) =
      2 * (∑ n ∈ T, |∑ j ∈ a.support, a j *
      (let z := v n * conj (u j)
       ((∑ r ∈ range N, ∑ s ∈ range N,
          (if s ≤ r then (1:ℂ) else -1) * z^r * (conj z)^s) / (N:ℂ)^2).im)| ^ p)

/-- Diagonal compression to an arbitrary orthogonal family contracts
the spectral p-sum. All vectors have squared length D. -/
def H2 : Prop := ∀ p : ℝ, 2 < p → ∀ I : Finset (ℕ × Bool), ∀ D : ℕ, 0 < D →
    ∀ K E : Finset (ℤ × Bool), ∀ b : ℤ × Bool → ℝ,
    ∀ W V : ℤ × Bool → ℕ × Bool → ℂ, (∀ j ∈ K, ∀ k ∈ K, (∑ r ∈ I, W j r * conj (W k r)) =
      if j = k then (D:ℂ) else 0) →
    (∀ j ∈ E, ∀ k ∈ E, (∑ r ∈ I, V j r * conj (V k r)) =
      if j = k then (D:ℂ) else 0) →
    let B (r s) := (∑ j ∈ K, (b j:ℂ) * conj (W j r) * W j s)
    (∑ n ∈ E, |((∑ r ∈ I, ∑ s ∈ I, B r s * V n r * conj (V n s)) / (D:ℂ)^2).re| ^ p) ≤ ∑ j ∈ K, |b j| ^ p

/-- Finite nilpotent comparison in spectral coordinates. The two
Hermitian matrices A and B give a strictly triangular A + iB. -/
def H3 : Prop := ∀ p : ℝ, 2 < p → ∀ I : Finset (ℕ × Bool), ∀ D : ℕ, 0 < D →
    ∀ o : ℕ × Bool → ℕ, ∀ S : Finset (ℤ × Bool), ∀ c : ℤ × Bool → ℝ,
    ∀ U : ℤ × Bool → ℕ × Bool → ℂ, (∀ j ∈ S, ∀ k ∈ S, (∑ r ∈ I, U j r * conj (U k r)) =
      if j = k then (D:ℂ) else 0) →
    let A (r s) := (∑ j ∈ S, (c j:ℂ) * conj (U j r) * U j s)
    (∀ r ∈ I, ∀ s ∈ I, o r = o s → A r s = 0) →
    ∃ (K : Finset (ℤ × Bool)) (b : ℤ × Bool → ℝ) (W : ℤ × Bool → ℕ × Bool → ℂ),
    (∀ j ∈ K, ∀ k ∈ K, (∑ r ∈ I, W j r * conj (W k r)) =
      if j = k then (D:ℂ) else 0) ∧
    (∀ r ∈ I, ∀ s ∈ I, (if o s < o r then -Complex.I else if o r < o s then Complex.I else 0) * A r s =
      (∑ j ∈ K, (b j:ℂ) * conj (W j r) * W j s)) ∧
    (∑ j ∈ K, |b j| ^ p) ≤ hilbertNorm p ^ p * ∑ j ∈ S, |c j| ^ p

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2210_00027_R1_H2_R1.H3 := by
  intro lift compress sharp p hp N hN a T u v hu hv
  obtain ⟨I,D,o,S,E,c,U,V,hd,hU,hV,hz,hin,hout⟩ := lift p hp N hN a T u v hu hv
  obtain ⟨K,b,W,hW,hB,hb⟩ := sharp p hp I D hd o S c U hU hz
  have cmp := compress p hp I D hd K E b W V hW hV
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← hout,mul_left_comm,← hin]
  refine le_trans (le_of_eq ?_) (cmp.trans hb)
  apply sum_congr rfl
  intro n _
  congr 4
  apply sum_congr rfl
  intro r hr
  apply sum_congr rfl
  intro s hs
  exact congrArg (fun w => w * V n r * conj (V n s)) (hB r hr s hs)

end OMA.R_arxiv_2210_00027_R1_H2_R1_H3_R1
