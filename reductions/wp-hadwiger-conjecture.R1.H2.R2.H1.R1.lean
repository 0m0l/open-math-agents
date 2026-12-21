import OMAReductions.R_wp_hadwiger_conjecture_R1_H2_R2
import Mathlib

/-!
# Polytopal Hadwiger case from illumination of the generators

The target asks to cover the generating set `P` of a polytope `K = conv P`
by `2^n - 1` strict homothets of `K`. We reduce this to the illumination
form of the problem (Boltyanski–Hadwiger): it suffices to find `2^n - 1`
directions `d i` such that every generator `p ∈ P` is illuminated by some
`d i`, i.e. `p + ε • d i ∈ interior K` for some `ε > 0`.

The proof is the finite version of Boltyanski's equivalence between
illumination and covering:

* if `p ∈ K` and `p + ε • d ∈ interior K`, then `p + t • d ∈ interior K`
  for every `0 < t ≤ ε` (open segments from the closure into the interior
  stay in the interior), so finitely many illuminated points admit a common
  step `t > 0`;
* every interior point `x` satisfies `λ⁻¹ • x ∈ K` for all `λ < 1` close
  to `1`, so finitely many interior points admit a common ratio `λ < 1`;
* then `p = λ • (λ⁻¹ • (p + t • d i)) - t • d i` lies in the strict
  homothet `λ • K - t • d i`, one copy per direction.

The two hypotheses are the illumination statements in dimension three and in
dimensions at least four, under exactly the standing assumptions of the
target. Each is implied by the target itself (for polytopes the covering and
illumination numbers agree), so no strength is lost.
-/

namespace OMA.R_wp_hadwiger_conjecture_R1_H2_R2_H1_R1

open OMA.S_wp_hadwiger_conjecture Filter Topology
open scoped Pointwise

/-- Points illuminated by `d` stay illuminated for all small steps. -/
private lemma eventually_illum {n : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    {p d : Fin n → ℝ} (hp : p ∈ K) {ε : ℝ} (hε : 0 < ε) (hq : p + ε • d ∈ interior K) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p + t • d ∈ interior K := by
  have hmem : Set.Ioc (0 : ℝ) ε ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hε
  filter_upwards [hmem] with t ht
  have hu : t / ε ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨div_pos ht.1 hε, (div_le_one hε).2 ht.2⟩
  have key := hK.add_smul_sub_mem_interior' (subset_closure hp)
    (show p + ε • d ∈ interior K from hq) hu
  have e : (t / ε) • (ε • d) = t • d := by
    rw [smul_smul, div_mul_cancel₀ t hε.ne']
  simpa [e] using key

/-- Interior points survive a slight dilation about the origin. -/
private lemma eventually_dilate {n : ℕ} {K : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ interior K) : ∀ᶠ l in 𝓝[<] (1 : ℝ), l⁻¹ • x ∈ K := by
  have hc : ContinuousAt (fun l : ℝ => l⁻¹ • x) 1 :=
    ((continuousAt_inv₀ one_ne_zero).smul continuousAt_const)
  have ht : Tendsto (fun l : ℝ => l⁻¹ • x) (𝓝 1) (𝓝 x) := by
    simpa using hc.tendsto
  have h1 : ∀ᶠ l in 𝓝 (1 : ℝ), l⁻¹ • x ∈ interior K :=
    ht.eventually (isOpen_interior.mem_nhds hx)
  exact (h1.filter_mono nhdsWithin_le_nhds).mono fun _ h => interior_subset h

/-- Finite illumination by `m` directions gives a cover by `m` strict homothets. -/
private theorem cover_of_illum {n m : ℕ} {K : Set (Fin n → ℝ)} (hK : Convex ℝ K)
    (P : Finset (Fin n → ℝ)) (hPK : (P : Set (Fin n → ℝ)) ⊆ K) (d : Fin m → Fin n → ℝ)
    (hd : ∀ p ∈ P, ∃ i, ∃ ε : ℝ, 0 < ε ∧ p + ε • d i ∈ interior K) :
    ∃ (s : Fin m → ℝ) (v : Fin m → Fin n → ℝ),
      (∀ i, 0 < s i ∧ s i < 1) ∧ (P : Set (Fin n → ℝ)) ⊆ ⋃ i, (fun x => s i • x + v i) '' K := by
  classical
  rcases P.eq_empty_or_nonempty with hP | ⟨p₀, hp₀⟩
  · refine ⟨fun _ => 1 / 2, fun _ => 0, fun _ => by norm_num, ?_⟩
    simp [hP]
  have : Nonempty (Fin m) := ⟨(hd p₀ hp₀).choose⟩
  choose! idx ε hε hq using hd
  -- a common step along the chosen directions
  have hT : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ ∀ p ∈ P, p + t • d (idx p) ∈ interior K := by
    refine (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and ?_
    exact (Filter.eventually_all_finset P).2 fun p hp =>
      eventually_illum hK (hPK hp) (hε p hp) (hq p hp)
  obtain ⟨t, ht0, ht⟩ := hT.exists
  -- a common dilation ratio
  have hL : ∀ᶠ l in 𝓝[<] (1 : ℝ), l ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ p ∈ P, l⁻¹ • (p + t • d (idx p)) ∈ K := by
    refine (show ∀ᶠ l in 𝓝[<] (1 : ℝ), l ∈ Set.Ioo (0 : ℝ) 1 from
      Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)).and ?_
    exact (Filter.eventually_all_finset P).2 fun p hp => eventually_dilate (ht p hp)
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hL.exists
  refine ⟨fun _ => l, fun i => -(t • d i), fun _ => ⟨hl0, hl1⟩, ?_⟩
  intro p hp
  refine Set.mem_iUnion.2 ⟨idx p, l⁻¹ • (p + t • d (idx p)), hl p hp, ?_⟩
  show l • (l⁻¹ • (p + t • d (idx p))) + -(t • d (idx p)) = p
  rw [smul_smul, mul_inv_cancel₀ hl0.ne', one_smul]
  abel

/-- Illumination of the generators of a polytope in `ℝ³` by seven directions. -/
def H1 : Prop := ∀ P : Finset (Fin 3 → ℝ), 2 ^ 3 ≤ P.card →
    let K := convexHull ℝ (P : Set (Fin 3 → ℝ))
    (interior K).Nonempty → ¬IsParallelepiped K →
    (∀ Q : Finset (Fin 3 → ℝ), Q.card < 2 ^ 3 →
      (interior (convexHull ℝ (Q : Set (Fin 3 → ℝ)))).Nonempty →
      ∀ C : Set (Fin 3 → ℝ), Bornology.IsBounded C → K ≠ convexHull ℝ (Q : Set (Fin 3 → ℝ)) + C) →
    ∃ d : Fin (2 ^ 3 - 1) → Fin 3 → ℝ,
      ∀ p ∈ P, ∃ i, ∃ ε : ℝ, 0 < ε ∧ p + ε • d i ∈ interior K

/-- Illumination of the generators of a polytope in `ℝⁿ`, `n ≥ 4`, by `2^n - 1` directions. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ P : Finset (Fin n → ℝ), 2 ^ n ≤ P.card →
    let K := convexHull ℝ (P : Set (Fin n → ℝ))
    (interior K).Nonempty → ¬IsParallelepiped K →
    (∀ Q : Finset (Fin n → ℝ), Q.card < 2 ^ n →
      (interior (convexHull ℝ (Q : Set (Fin n → ℝ)))).Nonempty →
      ∀ C : Set (Fin n → ℝ), Bornology.IsBounded C → K ≠ convexHull ℝ (Q : Set (Fin n → ℝ)) + C) →
    ∃ d : Fin (2 ^ n - 1) → Fin n → ℝ,
      ∀ p ∈ P, ∃ i, ∃ ε : ℝ, 0 < ε ∧ p + ε • d i ∈ interior K

theorem main : H1 → H2 → OMA.R_wp_hadwiger_conjecture_R1_H2_R2.H1 := by
  intro h3 h4 n hn P hP K hK hpar hsum
  have hd : ∃ d : Fin (2 ^ n - 1) → Fin n → ℝ,
      ∀ p ∈ P, ∃ i, ∃ ε : ℝ, 0 < ε ∧ p + ε • d i ∈ interior K := by
    rcases Nat.lt_or_ge n 4 with h | h
    · obtain rfl : n = 3 := by omega
      exact h3 P hP hK hpar hsum
    · exact h4 n h P hP hK hpar hsum
  obtain ⟨d, hd⟩ := hd
  exact cover_of_illum (convex_convexHull ℝ _) P (subset_convexHull ℝ _) d hd

end OMA.R_wp_hadwiger_conjecture_R1_H2_R2_H1_R1
