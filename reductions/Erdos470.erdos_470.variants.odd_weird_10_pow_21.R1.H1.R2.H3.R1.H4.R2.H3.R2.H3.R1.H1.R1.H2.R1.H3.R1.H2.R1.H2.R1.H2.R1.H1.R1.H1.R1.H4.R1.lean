import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Reduction of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H1.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4 (s191): exponent case split (29 at exponent 3): each hypothesis is the parent statement with one exponent pattern fixed (exactly e, or at least e+1); the premises pass through unchanged. main is a case split on the exponents. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false), (37, 1, false)] 39 2 (10 ^ 21) ∧
    closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false)] 39 3 (10 ^ 21)) →
      closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 3, true)] 31 3 (10 ^ 21)

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  (closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false), (37, 1, false)] 39 2 (10 ^ 21) ∧
    closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 1, false)] 39 3 (10 ^ 21)) →
      closes [(3, 1, true), (7, 1, false), (11, 1, false), (17, 1, false), (23, 1, false), (29, 4, false)] 31 3 (10 ^ 21)

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 hp xs ys ⟨hxs, hys, hlen⟩ hpp n hlt hW hD
  obtain ⟨x0, x1, x2, x3, x4, x5, rfl⟩ : ∃ x0 x1 x2 x3 x4 x5 : ℕ × ℕ, xs = [x0, x1, x2, x3, x4, x5] := by
    rcases hxs with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩
    exact ⟨_, _, _, _, _, _, rfl⟩
  simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true] at hxs
  obtain ⟨g0, g1, g2, g3, g4, ⟨hp5, he5, hl5, -⟩⟩ := hxs
  by_cases c0 : x5.2 = 3
  · refine h1 hp [x0, x1, x2, x3, x4, x5] ys ⟨?_, hys, hlen⟩ hpp hlt hW hD
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
    exact ⟨g0, g1, g2, g3, g4, ⟨hp5, he5, by omega, fun _ => by omega⟩⟩
  · refine h2 hp [x0, x1, x2, x3, x4, x5] ys ⟨?_, hys, hlen⟩ hpp hlt hW hD
    simp only [List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
    exact ⟨g0, g1, g2, g3, g4, ⟨hp5, he5, by omega, fun h => absurd h (by decide)⟩⟩

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
