import OMAReductions.R_oeis_a261725_R2_H2_R1

-- Reduction oeis-a261725.R2.H2.R1.H3.R1 of step oeis-a261725.R2.H2.R1.H3
-- Credit: @a458312

namespace OMA.R_oeis_a261725_R2_H2_R1_H3_R1

open OMA.S_oeis_a261725 Finset

/-!
## First return into a decimal box

To grow a certified interval by a single offset m it is enough to
look at the exceptional old starts, those whose greedy paths miss m.
The proposed test uses only paths in the old box of width B.

H1 combines the old certificate with a universal visit to m.
H2 is a transfer lemma. Suppose the old path runs from x to t.
After lifting, the upper copy is fresh except possibly for x.
Run a path there from t until the first offset y omitted by the
old path. A descent to y is forced. Continue in the unused part
of the old box. Reaching m there suffices for coverage at 2B.

H3 is the remaining conjecture. It asks for these two paths for
each exceptional start and each of the two initial markings.
It is a sufficient condition for the parent step. A failure of this
test could still allow success on subsequent returns. In particular
this reduction is not a claim that the original conjecture is settled.

For B = 10000 and m = 609 the exceptional start is 1971. The old
path stops at 1990. In both tests the first missing offset is 1409
and the path from 1409 with the old vertices blocked reaches 609 in
257 moves. These numbers illustrate the test and are not premises.
-/

def H1 : Prop :=
  let child := fun (x y : ℕ) => x < y ∧ Adj y x ∧ ∀ z, Adj y z → x ≤ z
  let cert := fun (B N : ℕ) =>
    ∃ A : Finset ℕ, 0 ∈ A ∧ ∀ x ∈ A, ∃ (f : ℕ → ℕ) (b : ℕ),
      ((∀ i ≤ b, f i < B) ∧
       (∀ i ≤ b, ∀ j ≤ b, f i = f j → i = j) ∧
       (∀ i < b, Adj (f i) (f (i+1))) ∧
       ∀ i < b, ∀ y, Adj (f i) y → (∀ j ≤ i, f j ≠ y) → f (i+1) ≤ y) ∧
      f 0 = x ∧ (∀ m < N, ∃ j ≤ b, f j = m) ∧
      ∀ i < b, child x (f i) → f i ∈ A
  let scan := fun (B : ℕ) (f : ℕ → ℕ) (L : ℕ) =>
    (∀ i ≤ L, f i < B) ∧
    (∀ i ≤ L, ∀ j ≤ L, f i = f j → i = j) ∧
    (∀ i < L, Adj (f i) (f (i+1))) ∧
    ∀ i ≤ L, ∀ y < B, Adj (f i) y → (∀ j ≤ i, f j ≠ y) →
      i < L ∧ f (i+1) ≤ y
  let hit := fun (f : ℕ → ℕ) (L m : ℕ) => ∃ j ≤ L, f j = m
  ∀ B C m, 0 < B → B ≤ C → cert B m → (∀ g M, scan C g M → hit g M m) →
    cert C (m+1)

def H2 : Prop :=
  let scan := fun (B : ℕ) (f : ℕ → ℕ) (L : ℕ) =>
    (∀ i ≤ L, f i < B) ∧
    (∀ i ≤ L, ∀ j ≤ L, f i = f j → i = j) ∧
    (∀ i < L, Adj (f i) (f (i+1))) ∧
    ∀ i ≤ L, ∀ y < B, Adj (f i) y → (∀ j ≤ i, f j ≠ y) →
      i < L ∧ f (i+1) ≤ y
  let hit := fun (f : ℕ → ℕ) (L m : ℕ) => ∃ j ≤ L, f j = m
  let part := fun (B : ℕ) (R : ℕ → Prop) (u : ℕ → ℕ) (T : ℕ) =>
    (∀ i ≤ T, u i < B) ∧ (∀ i ≤ T, ¬ R (u i)) ∧
    (∀ i ≤ T, ∀ j ≤ T, u i = u j → i = j) ∧
    (∀ i < T, Adj (u i) (u (i+1))) ∧
    ∀ i < T, ∀ y, Adj (u i) y → ¬ R y → (∀ j ≤ i, u j ≠ y) → u (i+1) ≤ y
  let recover := fun (B m : ℕ) =>
    ∀ f L, scan B f L → ¬ hit f L m →
      ∀ R : ℕ → Prop, (∀ z, R z → z = f 0) →
      ∃ (u v : ℕ → ℕ) (T U : ℕ),
        part B R u T ∧ u 0 = f L ∧ (∀ i < T, hit f L (u i)) ∧
        part B (hit f L) v U ∧ v 0 = u T ∧ v U = m
  ∀ d m : ℕ, recover (10^d) m → ∀ g M, scan (2*10^d) g M → hit g M m

def H3 : Prop :=
  let child := fun (x y : ℕ) => x < y ∧ Adj y x ∧ ∀ z, Adj y z → x ≤ z
  let cert := fun (B N : ℕ) =>
    ∃ A : Finset ℕ, 0 ∈ A ∧ ∀ x ∈ A, ∃ (f : ℕ → ℕ) (b : ℕ),
      ((∀ i ≤ b, f i < B) ∧
       (∀ i ≤ b, ∀ j ≤ b, f i = f j → i = j) ∧
       (∀ i < b, Adj (f i) (f (i+1))) ∧
       ∀ i < b, ∀ y, Adj (f i) y → (∀ j ≤ i, f j ≠ y) → f (i+1) ≤ y) ∧
      f 0 = x ∧ (∀ m < N, ∃ j ≤ b, f j = m) ∧
      ∀ i < b, child x (f i) → f i ∈ A
  let scan := fun (B : ℕ) (f : ℕ → ℕ) (L : ℕ) =>
    (∀ i ≤ L, f i < B) ∧
    (∀ i ≤ L, ∀ j ≤ L, f i = f j → i = j) ∧
    (∀ i < L, Adj (f i) (f (i+1))) ∧
    ∀ i ≤ L, ∀ y < B, Adj (f i) y → (∀ j ≤ i, f j ≠ y) →
      i < L ∧ f (i+1) ≤ y
  let hit := fun (f : ℕ → ℕ) (L m : ℕ) => ∃ j ≤ L, f j = m
  let part := fun (B : ℕ) (R : ℕ → Prop) (u : ℕ → ℕ) (T : ℕ) =>
    (∀ i ≤ T, u i < B) ∧ (∀ i ≤ T, ¬ R (u i)) ∧
    (∀ i ≤ T, ∀ j ≤ T, u i = u j → i = j) ∧
    (∀ i < T, Adj (u i) (u (i+1))) ∧
    ∀ i < T, ∀ y, Adj (u i) y → ¬ R y → (∀ j ≤ i, u j ≠ y) → u (i+1) ≤ y
  let recover := fun (B m : ℕ) =>
    ∀ f L, scan B f L → ¬ hit f L m →
      ∀ R : ℕ → Prop, (∀ z, R z → z = f 0) →
      ∃ (u v : ℕ → ℕ) (T U : ℕ),
        part B R u T ∧ u 0 = f L ∧ (∀ i < T, hit f L (u i)) ∧
        part B (hit f L) v U ∧ v 0 = u T ∧ v U = m
  ∀ d ≥ 3, ∀ m ≥ 109, cert (10^d) m → recover (10^d) m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a261725_R2_H2_R1.H3 := by
  intro pack transfer recover d hd m hm base
  have added := transfer d m (recover d hd m hm base)
  obtain ⟨A,h0,paths⟩ :=
    pack (10^d) (2*10^d) m (by positivity) (by omega) base added
  have big : 2*10^d ≤ 10^(d+1) := by rw [pow_succ];omega
  refine ⟨A,h0,?_⟩
  intro x hx
  obtain ⟨f,b,hf,hx',ht,hc⟩ := paths x hx
  exact ⟨f,b,⟨fun i hi => (hf.1 i hi).trans_le big,hf.2⟩,hx',ht,hc⟩

end OMA.R_oeis_a261725_R2_H2_R1_H3_R1
