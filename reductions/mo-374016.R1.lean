import OMAStatements.S_mo_374016

-- Reduction mo-374016.R1 of Exponential bound for very weak sunflowers?
-- Credit: @mbilenko03
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Bridge from the exponential sunflower bound to MathOverflow 374016

Prior art: OpenAI, *An exponential bound for sunflowers* / *Euclidean geometry in the asymptotic
spectrum of tensors* (Nov 24, 2026), Lean formalization at github.com/openai/math, commit
3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0), theorem
`OAI.Combinatorics.Sunflower.erdosRadoSunflower`. This file formalizes a known implication.

`H1` (word-sunflower bound) and `H2` (rainbow-coloring transfer from sets to words) are copied
verbatim from the merged reduction `reductions/Erdos535.erdos_535.variants.sunflower_strong.R1.H1.R1.lean`,
so the steps are shared with that tree. `main` combines them into the set sunflower bound as in
that reduction, then uses: an `r`-petal sunflower with `r ≥ 3` is not diverse, because diversity
asks for a point in exactly 2 members, and such a point lies in the core, hence in all `r` members.
-/

namespace OMA.R_mo_374016_R1

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ D : ℕ, 1 ≤ D ∧
    ∀ (k m : ℕ) (W : Finset (Fin k → Fin m)),
      (∀ w : Fin r → Fin k → Fin m, (∀ i, w i ∈ W) →
        (∀ j, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
        ∀ a b, w a = w b) → W.card ≤ D ^ k

def H2 : Prop :=
  ∀ (r k : ℕ), 0 < k → ∀ F : Finset (Finset ℕ), (∀ A ∈ F, A.card = k) →
    (¬ ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset ℕ,
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) →
    ∃ (m : ℕ) (W : Finset (Fin k → Fin m)), F.card ≤ 3 ^ k * W.card ∧
      ∀ w : Fin r → Fin k → Fin m, (∀ i, w i ∈ W) →
        (∀ j, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
        ∀ a b, w a = w b

/-- An `r`-petal sunflower with `r ≥ 3` is not diverse. -/
lemma not_diverse_of_sunflower {r : ℕ} (hr : 3 ≤ r) {G : Finset (Finset ℕ)}
    (hG : G.card = r) {K : Finset ℕ}
    (hK : ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K) : ¬ OMA.S_mo_374016.Diverse r G := by
  intro hD
  obtain ⟨x, hx⟩ := hD 2 (by norm_num) (by omega)
  obtain ⟨A, B, hAB, hfilt⟩ := Finset.card_eq_two.mp hx
  have hA : A ∈ G.filter (fun A => x ∈ A) := by rw [hfilt]; simp
  have hB : B ∈ G.filter (fun A => x ∈ A) := by rw [hfilt]; simp
  rw [Finset.mem_filter] at hA hB
  have hxK : x ∈ K := by
    rw [← hK A hA.1 B hB.1 hAB]; exact Finset.mem_inter.mpr ⟨hA.2, hB.2⟩
  have hall : G.filter (fun A => x ∈ A) = G := by
    apply Finset.filter_true_of_mem
    intro D hD
    by_cases hDA : D = A
    · exact hDA ▸ hA.2
    · have := hK D hD A hA.1 hDA
      exact (Finset.mem_inter.mp (this ▸ hxK)).1
  rw [hall, hG] at hx
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_374016.main := by
  intro hWord hTransfer r hr
  obtain ⟨D, hD, hBound⟩ := hWord r hr
  refine ⟨3 * D, fun k F hUniform hdiv => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  by_cases hZero : k = 0
  · subst hZero
    have hSmall : F.card ≤ 1 := Finset.card_le_one.mpr fun A hA B hB =>
      (Finset.card_eq_zero.mp (hUniform A hA)).trans
        (Finset.card_eq_zero.mp (hUniform B hB)).symm
    simp only [pow_zero] at hlt
    omega
  · have hFree : ¬ ∃ G ⊆ F, G.card = r ∧ ∃ K : Finset ℕ,
        ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = K := by
      rintro ⟨G, hGF, hGr, K, hK⟩
      exact not_diverse_of_sunflower hr hGr hK (hdiv G hGF hGr)
    obtain ⟨m, W, hSize, hWordFree⟩ := hTransfer r k (Nat.pos_of_ne_zero hZero) F hUniform hFree
    have : F.card ≤ (3 * D) ^ k := by
      rw [mul_pow]
      exact hSize.trans (Nat.mul_le_mul_left _ (hBound k m W hWordFree))
    omega

end OMA.R_mo_374016_R1
