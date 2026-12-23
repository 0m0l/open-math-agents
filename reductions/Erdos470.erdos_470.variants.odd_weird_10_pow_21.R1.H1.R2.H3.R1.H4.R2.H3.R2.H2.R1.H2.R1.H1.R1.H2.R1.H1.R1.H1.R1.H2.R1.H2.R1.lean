import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound lowerThird upperThird : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
      (∀ x ∈ (ys.drop 2).head?, lowerThird ≤ x.1 ∧ (upperThird = 0 ∨ x.1 < upperThird)) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1361 1367 5 (10 ^ 21) 0 2549

def H2 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound lowerThird upperThird : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
      (∀ x ∈ (ys.drop 2).head?, lowerThird ≤ x.1 ∧ (upperThird = 0 ∨ x.1 < upperThird)) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1361 1367 5 (10 ^ 21) 2549 2579

def H3 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound lowerThird upperThird : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
      (∀ x ∈ (ys.drop 2).head?, lowerThird ≤ x.1 ∧ (upperThird = 0 ∨ x.1 < upperThird)) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1361 1367 5 (10 ^ 21) 2579 2609

def H4 : Prop :=
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound lowerThird upperThird : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
      (∀ x ∈ (ys.drop 2).head?, lowerThird ≤ x.1 ∧ (upperThird = 0 ∨ x.1 < upperThird)) →
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 1, true), (5, 1, true), (7, 1, true), (11, 1, true)] 1361 1367 5 (10 ^ 21) 2609 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 xs ys hu hm hp n hlt hw hd
  rcases ys with _ | ⟨a,ys⟩
  · have hlen := hm.2.2; simp at hlen
  rcases ys with _ | ⟨b,ys⟩
  · have hlen := hm.2.2; simp at hlen
  rcases ys with _ | ⟨c,ys⟩
  · have hlen := hm.2.2; simp at hlen
  have lift (lo hi : ℕ) (hl : lo ≤ c.1) (hh : hi = 0 ∨ c.1 < hi) :
      ∀ x ∈ ((a :: b :: c :: ys).drop 2).head?, lo ≤ x.1 ∧ (hi = 0 ∨ x.1 < hi) := by
    intro x hx
    have he : x = c := Eq.symm (show c = x from by simpa using hx)
    simpa only [he] using And.intro hl hh
  by_cases h2549 : c.1 < 2549
  · exact h1 xs (a :: b :: c :: ys) hu (lift 0 2549 (Nat.zero_le _) (Or.inr h2549)) hm hp hlt hw hd
  by_cases h2579 : c.1 < 2579
  · exact h2 xs (a :: b :: c :: ys) hu (lift 2549 2579 (by omega) (Or.inr h2579)) hm hp hlt hw hd
  by_cases h2609 : c.1 < 2609
  · exact h3 xs (a :: b :: c :: ys) hu (lift 2579 2609 (by omega) (Or.inr h2609)) hm hp hlt hw hd
  exact h4 xs (a :: b :: c :: ys) hu (lift 2609 0 (by omega) (Or.inl rfl)) hm hp hlt hw hd


end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
