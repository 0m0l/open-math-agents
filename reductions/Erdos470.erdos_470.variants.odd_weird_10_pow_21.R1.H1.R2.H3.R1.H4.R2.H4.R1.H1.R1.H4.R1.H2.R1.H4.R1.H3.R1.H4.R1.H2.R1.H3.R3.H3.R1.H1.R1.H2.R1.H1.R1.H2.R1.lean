import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H1_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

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
  closes [(3,4,true),(5,2,false),(29,2,true),(41,1,false)] 43 5 (10^21)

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
  closes [(3,4,true),(5,2,false),(29,2,true),(43,1,false)] 45 5 (10^21)

def H3 : Prop :=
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
  closes [(3,4,true),(5,2,false),(29,2,true)] 47 6 (10^21)

theorem main : H1 → H2 → H3 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 xs ys ⟨hslots, hys, hlen⟩ hpw
  dsimp only
  intro hlt hw hdef
  cases ys with
  | nil => simp at hlen
  | cons y yt =>
    rcases hys with ⟨hy39, _, hyp, hyodd, hypos, hyt⟩
    have hlen' : yt.length = 5 := by simpa using hlen
    by_cases h47 : 47 ≤ y.1
    · exact h3 xs (y :: yt) ⟨hslots, ⟨h47, by omega, hyp, hyodd, hypos, hyt⟩, hlen⟩ hpw hlt hw hdef
    · have hcases : y.1 = 41 ∨ y.1 = 43 := by
        have hlt47 : y.1 < 47 := by omega
        interval_cases h : y.1 <;> simp_all
        all_goals exact absurd hyp (by decide)
      rcases hslots with _ | ⟨ha, _ | ⟨hb, _ | ⟨hc, _ | _⟩⟩⟩
      rename_i x1 x2 x3
      have hprod : ([x1, x2, x3, y] ++ yt) = [x1, x2, x3] ++ (y :: yt) := rfl
      have hpw' : (∀ x ∈ [x1, x2, x3, y] ++ yt, x.1.Prime) ∧ ([x1, x2, x3, y] ++ yt).Pairwise (fun x y => x.1 < y.1) := by
        simpa [hprod] using hpw
      rcases hcases with h41 | h43
      · have hslots' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
            [(3,4,true),(5,2,false),(29,2,true),(41,1,false)] [x1, x2, x3, y] :=
          .cons ha (.cons hb (.cons hc (.cons ⟨hyp, h41.symm, hypos, by simp⟩ .nil)))
        have hyt' : yt.foldr (fun x rest cutoff =>
            cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
            (fun _ : ℕ => True) 43 := by simpa [h41] using hyt
        exact h1 [x1, x2, x3, y] yt ⟨hslots', hyt', hlen'⟩ hpw' hlt hw hdef
      · have hslots' : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
            x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
            [(3,4,true),(5,2,false),(29,2,true),(43,1,false)] [x1, x2, x3, y] :=
          .cons ha (.cons hb (.cons hc (.cons ⟨hyp, h43.symm, hypos, by simp⟩ .nil)))
        have hyt' : yt.foldr (fun x rest cutoff =>
            cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
            (fun _ : ℕ => True) 45 := by simpa [h43] using hyt
        exact h2 [x1, x2, x3, y] yt ⟨hslots', hyt', hlen'⟩ hpw' hlt hw hdef

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
