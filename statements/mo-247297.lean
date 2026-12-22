import Mathlib

/-!
# Continuity of the polygonal Stratonovich integral map

Source: https://mathoverflow.net/questions/247297

For a continuous path `x : [0, T] → ℝ^n` and a smooth 1-form `ω` on `ℝ^n`, the polygonal
Stratonovich approximation along a partition `τ = {0 = τ_0 < τ_1 < ... < τ_N = T}` is
`S_ω^τ(x) = ∫_0^T ⟨ω(x^τ(t)), ẋ^τ(t)⟩ dt`, where `x^τ` is the piecewise-linear interpolation of
`x` along `τ`.

The question asks whether there exists a topological space `W'` of continuous paths containing
`⋂_{α < 1/2} C^α([0, T], ℝ^n)` on which the polygonal Stratonovich approximations `S_ω^τ(x)`
converge (along every sequence of partitions with mesh tending to `0`) to a continuous function
`S_ω : W' → ℝ`.
-/

namespace OMA.S_mo_247297

/-- A finite partition `0 = τ_0 < τ_1 < ... < τ_N = T` of `[0, T]` with `N ≥ 1`. -/
structure Partition (T : ℝ) where
  N : ℕ
  hN : 0 < N
  pts : Fin (N + 1) → ℝ
  start_eq : pts 0 = 0
  end_eq : pts (Fin.last N) = T
  strictMono : StrictMono pts

/-- The mesh `max_j (τ_{j+1} - τ_j)` of a partition of `[0, T]`. -/
def Partition.mesh {T : ℝ} (P : Partition T) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hN⟩, Finset.mem_univ _⟩
    (fun j : Fin P.N => P.pts j.succ - P.pts j.castSucc)

/-- The polygonal Stratonovich integral `∫_0^T ⟨ω(x^τ(t)), ẋ^τ(t)⟩ dt` of a 1-form `ω` along the
piecewise-linear approximation `x^τ` of `x` on partition `P`. -/
noncomputable def polygonalIntegral {n : ℕ} {T : ℝ}
    (ω : (Fin n → ℝ) → (Fin n → ℝ))
    (P : Partition T)
    (x : C(Set.Icc (0 : ℝ) T, Fin n → ℝ)) : ℝ :=
  ∑ j : Fin P.N,
    let h := P.pts j.succ - P.pts j.castSucc
    let ha : P.pts j.castSucc ∈ Set.Icc (0 : ℝ) T :=
      ⟨P.start_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le _)),
        (P.strictMono.monotone (Fin.le_last _)).trans_eq P.end_eq⟩
    let hb : P.pts j.succ ∈ Set.Icc (0 : ℝ) T :=
      ⟨P.start_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le _)),
        (P.strictMono.monotone (Fin.le_last _)).trans_eq P.end_eq⟩
    let a := x ⟨P.pts j.castSucc, ha⟩
    let b := x ⟨P.pts j.succ, hb⟩
    ∫ t in (0 : ℝ)..h, ∑ i : Fin n, ω (a + (t / h) • (b - a)) i * ((b i - a i) / h)

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (T : ℝ), 0 < T →
    ∀ (ω : (Fin n → ℝ) → (Fin n → ℝ)), ContDiff ℝ ⊤ ω →
      ∃ (W' : Set C(Set.Icc (0 : ℝ) T, Fin n → ℝ))
        (_ : TopologicalSpace W')
        (S : W' → ℝ),
        (∀ x : C(Set.Icc (0 : ℝ) T, Fin n → ℝ),
          (∀ α : ℝ, 0 < α → α < 1 / 2 →
            ∃ C : ℝ, ∀ s t : Set.Icc (0 : ℝ) T,
              ‖x t - x s‖ ≤ C * |(t : ℝ) - (s : ℝ)| ^ α) →
          x ∈ W') ∧
        Continuous S ∧
        ∀ (x : W') (τ : ℕ → Partition T),
          Filter.Tendsto (fun m => (τ m).mesh) Filter.atTop (nhds 0) →
          Filter.Tendsto (fun m => polygonalIntegral ω (τ m) x.1) Filter.atTop (nhds (S x)) := by
  sorry

end OMA.S_mo_247297
