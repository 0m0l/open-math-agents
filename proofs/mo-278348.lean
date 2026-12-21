import OMAStatements.S_mo_278348

/-!
Take a common ultrafilter limit of the translated probabilities.
The bounded ratio tests pass to equality of masses in the limit.
-/

namespace OMA.AmenabilityRatioTests
open Filter Topology Set
open OMA.S_mo_278348

/-- The ratio test on translates of one finitely additive probability characterizes
existence of an invariant finitely additive probability. Northshield's
"Amenability and superharmonic functions" (1993) treats the related
characterization with the whole positive superharmonic cone. -/
theorem invariant_iff_ratioTests {G : Type*} [Group G] :
    (∃ m : Prob G, ∀ g : G, ∀ A : Set G, m.mass ((g * ·) ⁻¹' A) = m.mass A) ↔
    (∃ (p : Prob G) (x : ℕ → G), ∀ (A : Set G) (g : G),
      Tendsto (fun n => test p A (g * x n) / test p A (x n)) atTop (𝓝 1)) := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p, fun _ => 1, fun A g => ?_⟩
    have hne : 1 + p.mass A ≠ 0 := by linarith [(p.bounds A).1]
    simp [test, hp, hne]
  · rintro ⟨p, x, hratio⟩
    let U : Ultrafilter ℕ := Ultrafilter.of atTop
    have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
    let q (A : Set G) (n : ℕ) : ℝ := p.mass ((x n * ·) ⁻¹' A)
    have hlim (A : Set G) : ∃ a ∈ Icc (0 : ℝ) 1, Tendsto (q A) (U : Filter ℕ) (𝓝 a) := by
      -- Source: https://github.com/lefttosolve2/open-math-agents/blob/f29c9f5d6c9a47b6d440eb78150d0b1fcf526ecd/proofs/mo-387291.lean#L508-L517 (via LTS Wiki)
      -- Use the same compact-interval argument on the probability interval.
      have hmem : Icc (0 : ℝ) 1 ∈ Ultrafilter.map (q A) U := by
        change ∀ᶠ n in (U : Filter ℕ), q A n ∈ Icc (0 : ℝ) 1
        exact Filter.Eventually.of_forall (fun n => p.bounds ((x n * ·) ⁻¹' A))
      exact isCompact_Icc.ultrafilter_le_nhds' (Ultrafilter.map (q A) U) hmem
    choose m hb hm using hlim
    have mfull : m univ = 1 := by
      apply tendsto_nhds_unique (hm univ)
      simp [q, p.full]
    have madd (A B : Set G) (hAB : Disjoint A B) : m (A ∪ B) = m A + m B := by
      apply tendsto_nhds_unique (hm (A ∪ B))
      apply ((hm A).add (hm B)).congr
      intro n
      exact (p.add _ _ (hAB.preimage (x n * ·))).symm
    refine ⟨⟨m, hb, mfull, madd⟩, ?_⟩
    intro g A
    let B : Set G := (g * ·) ⁻¹' A
    have heq (n : ℕ) : test p A (g * x n) = 1 + q B n := by
      have he : ((g * x n) * ·) ⁻¹' A = (x n * ·) ⁻¹' B := by
        ext y
        change (g * x n) * y ∈ A ↔ g * (x n * y) ∈ A
        rw [mul_assoc]
      simp only [test, q, he]
    have hratio' : Tendsto (fun n => (1 + q B n) / (1 + q A n)) (U : Filter ℕ) (𝓝 1) := by
      have h := (hratio A g).mono_left hU
      exact h.congr (fun n => by rw [heq]; rfl)
    have hden : 1 + m A ≠ 0 := by linarith [(hb A).1]
    have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) (U : Filter ℕ) (𝓝 1) := tendsto_const_nhds
    have hfrac := (h1.add (hm B)).div (h1.add (hm A)) hden
    have hc := tendsto_nhds_unique hfrac hratio'
    change m B = m A
    have hsum := (div_eq_iff hden).mp hc
    linarith

end OMA.AmenabilityRatioTests
open OMA.S_mo_278348 in
theorem OMA.solution : type_of% @OMA.S_mo_278348.main := by
  intro G _ S _ _ X _ _ _ x hratio htest
  obtain ⟨p, hp⟩ := htest
  exact OMA.AmenabilityRatioTests.invariant_iff_ratioTests.mpr
    ⟨p, x, fun A g => hratio (test p A) (hp A) g⟩