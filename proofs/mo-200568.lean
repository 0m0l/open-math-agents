import OMAStatements.S_mo_200568
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction mo-200568.R1.

/-!
A finite composition fixed set has an odd number of crossings. Baxter's
crossing theorem gives a parity-preserving permutation of their ranks.
The first hypothesis asks for this classical result in the coordinates of
the published statement. See W. M. Boyce, Houston Journal of Mathematics
7 (1981), Theorem 2 and Corollary 2A. https://oeis.org/A001181/a001181_4.pdf

Without a common fixed point the permutation is a derangement. The finite
enumeration below finds two words on five ranks, two on seven and eighteen
on nine. The interval-image proofs exclude both seven-rank words (Boyce,
Theorem 4) and four nine-rank words. The other two hypotheses concern the
five- and nine-rank words that survive. Weak displacement signs allow
additional touching fixed points between the marked crossings.

The original question is Jeff Norden's. https://mathoverflow.net/questions/200568
-/

namespace OMA.R_mo_200568_R1

open Set

/-- Baxter's crossing-point theorem for a finite fixed set. The odd ranks are
down-crossings. The last condition is Baxter and Joichi's between-ranks rule.
The inverse permutation sends rank i to one plus its zero-based list index. -/
def H1 : Prop :=
  ∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
    MapsTo f (Icc 0 1) (Icc 0 1) → MapsTo g (Icc 0 1) (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)) → (OMA.S_mo_200568.fixComp f g).Finite →
    ∃ (m : ℕ) (x : ℕ → ℝ) (p : ℕ → ℕ),
      let n := 2*m+1
      let word := (List.range' 1 n).map p
      StrictMono x ∧ n ≤ (OMA.S_mo_200568.fixComp f g).ncard ∧ Set.InjOn p (Icc 1 n) ∧
      (∀ i, 1 ≤ i → i ≤ n → x i ∈ Icc (0:ℝ) 1 ∧ 1 ≤ p i ∧ p i ≤ n ∧
        p i % 2 = i % 2 ∧ f (x i) = x (p i) ∧ g (x i) = x (word.idxOf i + 1) ∧
        f (g (x i)) = x i) ∧
      (∀ i, 1 ≤ i → i < n → ∀ t ∈ Icc (x i) (x (i+1)),
        if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) ∧
      (∀ t ∈ Icc 0 (x 1), t ≤ f (g t)) ∧ (∀ t ∈ Icc (x n) 1, f (g t) ≤ t) ∧
      (∀ i j, 1 ≤ i → i < n → 1 ≤ j → j ≤ n →
        min (p i) (p (i+1)) < p j → p j < max (p i) (p (i+1)) →
        if i % 2 = 0 then i+1 < j else j < i)

/-- Five crossings, with the two orientations of the action (135)(24). -/
def H2 : Prop :=
  ∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
    MapsTo f (Icc 0 1) (Icc 0 1) → MapsTo g (Icc 0 1) (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)) → (OMA.S_mo_200568.fixComp f g).Finite →
    (OMA.S_mo_200568.fixComp f g).ncard ≤ 10 →
    ∀ word ∈ ([[3, 4, 5, 2, 1], [5, 4, 1, 2, 3]] : List (List ℕ)), ∀ x : ℕ → ℝ, StrictMono x →
      (∀ j, 1 ≤ j → j ≤ 5 → x j ∈ Icc (0:ℝ) 1 ∧
        f (x j) = x (word.getD (j-1) 0) ∧ g (x j) = x (word.idxOf j + 1)) →
      (∀ i, 1 ≤ i → i < 5 → ∀ t ∈ Icc (x i) (x (i+1)),
        if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) →
      (∀ t ∈ Icc 0 (x 1), t ≤ f (g t)) → (∀ t ∈ Icc (x 5) 1, f (g t) ≤ t) →
      ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t

/-- The fourteen remaining nine-crossing words, including their inverse orientations. -/
def H3 : Prop :=
  ∀ f g : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ContinuousOn g (Icc 0 1) →
    MapsTo f (Icc 0 1) (Icc 0 1) → MapsTo g (Icc 0 1) (Icc 0 1) →
    (∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)) → (OMA.S_mo_200568.fixComp f g).Finite →
    (OMA.S_mo_200568.fixComp f g).ncard ≤ 10 →
    ∀ word ∈ ([[5, 6, 7, 8, 9, 4, 1, 2, 3], [5, 6, 7, 8, 9, 4, 3, 2, 1],
      [5, 6, 9, 8, 7, 4, 1, 2, 3], [5, 6, 9, 8, 7, 4, 3, 2, 1],
      [7, 6, 5, 8, 9, 4, 1, 2, 3], [7, 6, 5, 8, 9, 4, 3, 2, 1],
      [7, 8, 9, 6, 1, 2, 3, 4, 5], [7, 8, 9, 6, 1, 2, 5, 4, 3],
      [7, 8, 9, 6, 3, 2, 1, 4, 5], [9, 8, 5, 6, 7, 4, 3, 2, 1],
      [9, 8, 7, 6, 1, 2, 3, 4, 5], [9, 8, 7, 6, 1, 2, 5, 4, 3],
      [9, 8, 7, 6, 3, 2, 1, 4, 5], [9, 8, 7, 6, 3, 4, 5, 2, 1]] : List (List ℕ)), ∀ x : ℕ → ℝ, StrictMono x →
      (∀ j, 1 ≤ j → j ≤ 9 → x j ∈ Icc (0:ℝ) 1 ∧
        f (x j) = x (word.getD (j-1) 0) ∧ g (x j) = x (word.idxOf j + 1)) →
      (∀ i, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
        if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) →
      (∀ t ∈ Icc 0 (x 1), t ≤ f (g t)) → (∀ t ∈ Icc (x 9) 1, f (g t) ≤ t) →
      ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t


theorem mem_consecutive_gap {x : ℕ → ℝ} {y : ℝ} {l r : ℕ}
    (hlr : l < r) (hy : y ∈ Icc (x l) (x r)) :
    ∃ j, l ≤ j ∧ j < r ∧ y ∈ Icc (x j) (x (j+1)) := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : l < r
    · by_cases h' : y ≤ x r
      · obtain ⟨j, hj, hj', hjy⟩ := ih h ⟨hy.1, h'⟩
        exact ⟨j, hj, by omega, hjy⟩
      · exact ⟨r, h.le, by omega, le_of_not_ge h', hy.2⟩
    · have e : l = r := by omega
      exact ⟨r, by omega, by omega, e ▸ hy⟩

/-- An image of a gap containing two values contains every value between them. -/
private theorem fills {u : ℝ → ℝ} {l r a b : ℝ}
    (hu : ContinuousOn u (Icc l r)) (ha : a ∈ u '' Icc l r) (hb : b ∈ u '' Icc l r) :
    Icc a b ⊆ u '' Icc l r := by
  obtain ⟨t, ht, rfl⟩ := ha
  obtain ⟨z, hz, rfl⟩ := hb
  exact isPreconnected_Icc.intermediate_value ht hz hu

/-- R a i j means that map a reaches landmark j on gap i.
Maps 0 and 1 are the two factors and 2 is their common composition. -/
theorem image_rules (n : ℕ) (P Q : List ℕ) (f g : ℝ → ℝ) (x : ℕ → ℝ)
    (xs : StrictMono x) (unit : ∀ j, 1 ≤ j → j ≤ n → x j ∈ Icc (0:ℝ) 1)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t))
    (fp : ∀ j, 1 ≤ j → j ≤ n → f (x j) = x (P.getD (j-1) 0))
    (gp : ∀ j, 1 ≤ j → j ≤ n → g (x j) = x (Q.getD (j-1) 0))
    (signs : ∀ i, 1 ≤ i → i < n → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) :
    ∃ R : ℕ → ℕ → ℕ → Prop,
      (∀ a i j, a < 2 → 1 ≤ i → i < n → (j = i ∨ j = i+1) →
        R a i ((if a=0 then P else Q).getD (j-1) 0)) ∧
      (∀ a i l k r, a < 2 → 1 ≤ i → i < n → l ≤ k → k ≤ r →
        R a i l → R a i r → R a i k) ∧
      (∀ i k, 1 ≤ i → i < n → ((i % 2 = 0 ∧ k < i) ∨ (i % 2 = 1 ∧ i+1 < k)) →
        ¬ R 2 i k) ∧
      (∀ a i j, a < 2 → 1 ≤ i → i < n → 1 ≤ j → j ≤ n →
        R a i j → R 2 i ((if a=0 then Q else P).getD (j-1) 0)) ∧
      (∀ a i j k, a < 2 → 1 ≤ i → i < n →
        R a i j → R a i (j+1) → R (1-a) j k → R 2 i k) ∧
      (∀ a i k l r e, a < 2 → 1 ≤ i → i < n → l < e → e < r →
        R a i e → ¬ R a i l → ¬ R a i r →
        (∀ j, l ≤ j → j < r → ¬ R (1-a) j k) → ¬ R 2 i k) := by
  let gap (i : ℕ) := Icc (x i) (x (i+1))
  let u (a : ℕ) : ℝ → ℝ := if a = 0 then f else if a = 1 then g else fun t => f (g t)
  let R (a i j : ℕ) := x j ∈ u a '' gap i
  have sub (i : ℕ) (hi : 1 ≤ i) (hn : i < n) : gap i ⊆ Icc 0 1 :=
    Icc_subset_Icc (unit i hi (by omega)).1 (unit (i+1) (by omega) (by omega)).2
  have cont (a i : ℕ) (ha : a < 2) (hi : 1 ≤ i) (hn : i < n) :
      ContinuousOn (u a) (gap i) := by
    interval_cases a
    · exact cf.mono (sub i hi hn)
    · exact cg.mono (sub i hi hn)
  have act (a j : ℕ) (ha : a < 2) (hj : 1 ≤ j) (hn : j ≤ n) :
      u a (x j) = x ((if a=0 then P else Q).getD (j-1) 0) := by
    interval_cases a
    · exact fp j hj hn
    · exact gp j hj hn
  have swap (a i : ℕ) (ha : a < 2) (hi : 1 ≤ i) (hn : i < n) {t} (ht : t ∈ gap i) :
      u (1-a) (u a t) = u 2 t := by
    interval_cases a
    · exact (comm t (sub i hi hn ht)).symm
    · rfl
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a i j ha hi hn hj
    have h : x j ∈ gap i := by
      rcases hj with rfl | rfl
      · exact left_mem_Icc.mpr (xs.monotone (by omega))
      · exact right_mem_Icc.mpr (xs.monotone (by omega))
    exact ⟨x j, h, act a j ha (by omega) (by omega)⟩
  · intro a i l k r ha hi hn hl hr hL hR
    exact fills (cont a i ha hi hn) hL hR ⟨xs.monotone hl,xs.monotone hr⟩
  · rintro i k hi hn hk ⟨t, ht, he⟩
    change f (g t) = x k at he
    have hs := signs i hi hn t ht
    rcases hk with ⟨hm,hlt⟩ | ⟨hm,hlt⟩
    · rw [if_pos hm, he] at hs
      exact (xs hlt).not_ge (ht.1.trans hs)
    · rw [if_neg (by omega : ¬ i % 2 = 0), he] at hs
      exact (xs hlt).not_ge (hs.trans ht.2)
  · rintro a i j ha hi hn hj hjn ⟨t, ht, he⟩
    refine ⟨t, ht, ?_⟩
    rw [← swap a i ha hi hn ht, he]
    interval_cases a
    · exact gp j hj hjn
    · exact fp j hj hjn
  · intro a i j k ha hi hn hL hR hz
    obtain ⟨y, hy, he⟩ := hz
    obtain ⟨t, ht, ht'⟩ := fills (cont a i ha hi hn) hL hR hy
    exact ⟨t, ht, (swap a i ha hi hn ht).symm.trans ((congrArg (u (1-a)) ht').trans he)⟩
  · intro a i k l r e ha hi hn hl hr he hL hR hmiss hhit
    obtain ⟨t, ht, ht'⟩ := hhit
    have hy : u a t ∈ u a '' gap i := ⟨t, ht, rfl⟩
    have left : x l ≤ u a t := by
      by_contra! hc
      exact hL (fills (cont a i ha hi hn) hy he ⟨hc.le,(xs hl).le⟩)
    have right : u a t ≤ x r := by
      by_contra! hc
      exact hR (fills (cont a i ha hi hn) he hy ⟨(xs hr).le,hc.le⟩)
    obtain ⟨j, hj, hj', hjy⟩ := mem_consecutive_gap (hl.trans hr) ⟨left,right⟩
    exact hmiss j hj hj' ⟨u a t, hjy, (swap a i ha hi hn ht).trans ht'⟩

theorem seven_crossing_obstruction (f g : ℝ → ℝ) (x : ℕ → ℝ)
    (xs : StrictMono x) (unit : ∀ j, 1 ≤ j → j ≤ 7 → x j ∈ Icc (0:ℝ) 1)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t))
    (fp : ∀ j, 1 ≤ j → j ≤ 7 → f (x j) = x (([7, 6, 1, 2, 3, 4, 5] : List ℕ).getD (j-1) 0))
    (gp : ∀ j, 1 ≤ j → j ≤ 7 → g (x j) = x (([3, 4, 5, 6, 7, 2, 1] : List ℕ).getD (j-1) 0))
    (sg : ∀ i, 1 ≤ i → i < 7 → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) : False := by
  obtain ⟨R, endpoint, span, forbidden, compose, cover, escape⟩ :=
    image_rules 7 [7, 6, 1, 2, 3, 4, 5] [3, 4, 5, 6, 7, 2, 1] f g x xs unit cf cg comm fp gp sg
  have hitsG5at2 : R 1 5 2 := endpoint 1 5 6 (by decide) (by decide) (by decide) (by decide)
  have hitsG5at7 : R 1 5 7 := endpoint 1 5 5 (by decide) (by decide) (by decide) (by decide)
  have hitsG5at3 : R 1 5 3 := span 1 5 2 3 7 (by decide) (by decide) (by decide) (by decide) (by decide) hitsG5at2 hitsG5at7
  have hitsF2at1 : R 0 2 1 := endpoint 0 2 3 (by decide) (by decide) (by decide) (by decide)
  have hitsH5at1 : R 2 5 1 := cover 1 5 2 1 (by decide) (by decide) (by decide) hitsG5at2 hitsG5at3 hitsF2at1
  have hitsG3at5 : R 1 3 5 := endpoint 1 3 3 (by decide) (by decide) (by decide) (by decide)
  have hitsG3at6 : R 1 3 6 := endpoint 1 3 4 (by decide) (by decide) (by decide) (by decide)
  have noH3at5 : ¬ R 2 3 5 := forbidden 3 5 (by decide) (by decide) (by decide)
  have noF5at5 : ¬ R 0 5 5 := fun ht => noH3at5 (cover 1 3 5 5 (by decide) (by decide) (by decide) hitsG3at5 hitsG3at6 ht)
  have noH1at7 : ¬ R 2 1 7 := forbidden 1 7 (by decide) (by decide) (by decide)
  have noG1at1 : ¬ R 1 1 1 := fun ht => noH1at7 (compose 1 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF4at2 : R 0 4 2 := endpoint 0 4 4 (by decide) (by decide) (by decide) (by decide)
  have hitsF4at3 : R 0 4 3 := endpoint 0 4 5 (by decide) (by decide) (by decide) (by decide)
  have noH4at1 : ¬ R 2 4 1 := forbidden 4 1 (by decide) (by decide) (by decide)
  have noG2at1 : ¬ R 1 2 1 := fun ht => noH4at1 (cover 0 4 2 1 (by decide) (by decide) (by decide) hitsF4at2 hitsF4at3 ht)
  have noH3at7 : ¬ R 2 3 7 := forbidden 3 7 (by decide) (by decide) (by decide)
  have noG3at1 : ¬ R 1 3 1 := fun ht => noH3at7 (compose 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF6at4 : R 0 6 4 := endpoint 0 6 6 (by decide) (by decide) (by decide) (by decide)
  have hitsF6at5 : R 0 6 5 := endpoint 0 6 7 (by decide) (by decide) (by decide) (by decide)
  have noH6at1 : ¬ R 2 6 1 := forbidden 6 1 (by decide) (by decide) (by decide)
  have noG4at1 : ¬ R 1 4 1 := fun ht => noH6at1 (cover 0 6 4 1 (by decide) (by decide) (by decide) hitsF6at4 hitsF6at5 ht)
  have hitsF5at1 : R 0 5 1 := by
    by_contra miss
    apply escape 0 5 1 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 0 5 5 (by decide) (by decide) (by decide) (by decide)) miss noF5at5 _ hitsH5at1
    intro j jl jr
    interval_cases j <;> assumption
  have hitsG2at5 : R 1 2 5 := endpoint 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have hitsF2at6 : R 0 2 6 := endpoint 0 2 2 (by decide) (by decide) (by decide) (by decide)
  have hitsF2at3 : R 0 2 3 := span 0 2 1 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) hitsF2at1 hitsF2at6
  have hitsF2at4 : R 0 2 4 := span 0 2 1 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) hitsF2at1 hitsF2at6
  have hitsH2at6 : R 2 2 6 := cover 0 2 3 6 (by decide) (by decide) (by decide) hitsF2at3 hitsF2at4 hitsG3at6
  have noH2at1 : ¬ R 2 2 1 := forbidden 2 1 (by decide) (by decide) (by decide)
  have noG2at3 : ¬ R 1 2 3 := fun ht => noH2at1 (compose 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG1at3 : R 1 1 3 := endpoint 1 1 1 (by decide) (by decide) (by decide) (by decide)
  have hitsG1at4 : R 1 1 4 := endpoint 1 1 2 (by decide) (by decide) (by decide) (by decide)
  have noH1at6 : ¬ R 2 1 6 := forbidden 1 6 (by decide) (by decide) (by decide)
  have noF3at6 : ¬ R 0 3 6 := fun ht => noH1at6 (cover 1 1 3 6 (by decide) (by decide) (by decide) hitsG1at3 hitsG1at4 ht)
  have noH4at2 : ¬ R 2 4 2 := forbidden 4 2 (by decide) (by decide) (by decide)
  have noF4at6 : ¬ R 0 4 6 := fun ht => noH4at2 (compose 0 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have noH3at6 : ¬ R 2 3 6 := forbidden 3 6 (by decide) (by decide) (by decide)
  have noF5at6 : ¬ R 0 5 6 := fun ht => noH3at6 (cover 1 3 5 6 (by decide) (by decide) (by decide) hitsG3at5 hitsG3at6 ht)
  have hitsG2at6 : R 1 2 6 := by
    by_contra miss
    apply escape 1 2 6 3 6 4 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 1 2 2 (by decide) (by decide) (by decide) (by decide)) noG2at3 miss _ hitsH2at6
    intro j jl jr
    interval_cases j <;> assumption
  have noF5at1 : ¬ R 0 5 1 := fun ht => noH2at1 (cover 1 2 5 1 (by decide) (by decide) (by decide) hitsG2at5 hitsG2at6 ht)
  exact noF5at1 hitsF5at1

theorem nine_shift_obstruction (f g : ℝ → ℝ) (x : ℕ → ℝ)
    (xs : StrictMono x) (unit : ∀ j, 1 ≤ j → j ≤ 9 → x j ∈ Icc (0:ℝ) 1)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t))
    (fp : ∀ j, 1 ≤ j → j ≤ 9 → f (x j) = x (([3, 4, 5, 6, 7, 8, 9, 2, 1] : List ℕ).getD (j-1) 0))
    (gp : ∀ j, 1 ≤ j → j ≤ 9 → g (x j) = x (([9, 8, 1, 2, 3, 4, 5, 6, 7] : List ℕ).getD (j-1) 0))
    (sg : ∀ i, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) : False := by
  obtain ⟨R, endpoint, span, forbidden, compose, cover, escape⟩ :=
    image_rules 9 [3, 4, 5, 6, 7, 8, 9, 2, 1] [9, 8, 1, 2, 3, 4, 5, 6, 7] f g x xs unit cf cg comm fp gp sg
  have hitsG2at1 : R 1 2 1 := endpoint 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have hitsG2at8 : R 1 2 8 := endpoint 1 2 2 (by decide) (by decide) (by decide) (by decide)
  have hitsG2at5 : R 1 2 5 := span 1 2 1 5 8 (by decide) (by decide) (by decide) (by decide) (by decide) hitsG2at1 hitsG2at8
  have hitsG2at6 : R 1 2 6 := span 1 2 1 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) hitsG2at1 hitsG2at8
  have hitsF5at8 : R 0 5 8 := endpoint 0 5 6 (by decide) (by decide) (by decide) (by decide)
  have hitsH2at8 : R 2 2 8 := cover 1 2 5 8 (by decide) (by decide) (by decide) hitsG2at5 hitsG2at6 hitsF5at8
  have noH2at1 : ¬ R 2 2 1 := forbidden 2 1 (by decide) (by decide) (by decide)
  have noF2at3 : ¬ R 0 2 3 := fun ht => noH2at1 (compose 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF1at3 : R 0 1 3 := endpoint 0 1 1 (by decide) (by decide) (by decide) (by decide)
  have hitsF1at4 : R 0 1 4 := endpoint 0 1 2 (by decide) (by decide) (by decide) (by decide)
  have noH1at8 : ¬ R 2 1 8 := forbidden 1 8 (by decide) (by decide) (by decide)
  have noG3at8 : ¬ R 1 3 8 := fun ht => noH1at8 (cover 0 1 3 8 (by decide) (by decide) (by decide) hitsF1at3 hitsF1at4 ht)
  have noH4at2 : ¬ R 2 4 2 := forbidden 4 2 (by decide) (by decide) (by decide)
  have noG4at8 : ¬ R 1 4 8 := fun ht => noH4at2 (compose 1 4 8 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF3at5 : R 0 3 5 := endpoint 0 3 3 (by decide) (by decide) (by decide) (by decide)
  have hitsF3at6 : R 0 3 6 := endpoint 0 3 4 (by decide) (by decide) (by decide) (by decide)
  have noH3at8 : ¬ R 2 3 8 := forbidden 3 8 (by decide) (by decide) (by decide)
  have noG5at8 : ¬ R 1 5 8 := fun ht => noH3at8 (cover 0 3 5 8 (by decide) (by decide) (by decide) hitsF3at5 hitsF3at6 ht)
  have noH6at2 : ¬ R 2 6 2 := forbidden 6 2 (by decide) (by decide) (by decide)
  have noG6at8 : ¬ R 1 6 8 := fun ht => noH6at2 (compose 1 6 8 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF5at7 : R 0 5 7 := endpoint 0 5 5 (by decide) (by decide) (by decide) (by decide)
  have noH5at8 : ¬ R 2 5 8 := forbidden 5 8 (by decide) (by decide) (by decide)
  have noG7at8 : ¬ R 1 7 8 := fun ht => noH5at8 (cover 0 5 7 8 (by decide) (by decide) (by decide) hitsF5at7 hitsF5at8 ht)
  have hitsG8at7 : R 1 8 7 := endpoint 1 8 9 (by decide) (by decide) (by decide) (by decide)
  have hitsF7at2 : R 0 7 2 := endpoint 0 7 8 (by decide) (by decide) (by decide) (by decide)
  have noH8at2 : ¬ R 2 8 2 := forbidden 8 2 (by decide) (by decide) (by decide)
  have noG8at8 : ¬ R 1 8 8 := fun ht => noH8at2 (cover 1 8 7 2 (by decide) (by decide) (by decide) hitsG8at7 ht hitsF7at2)
  have hitsF2at9 : R 0 2 9 := by
    by_contra miss
    apply escape 0 2 8 3 9 4 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 0 2 2 (by decide) (by decide) (by decide) (by decide)) noF2at3 miss _ hitsH2at8
    intro j jl jr
    interval_cases j <;> assumption
  have hitsF7at9 : R 0 7 9 := endpoint 0 7 7 (by decide) (by decide) (by decide) (by decide)
  have hitsF7at3 : R 0 7 3 := span 0 7 2 3 9 (by decide) (by decide) (by decide) (by decide) (by decide) hitsF7at2 hitsF7at9
  have hitsH7at1 : R 2 7 1 := cover 0 7 2 1 (by decide) (by decide) (by decide) hitsF7at2 hitsF7at3 hitsG2at1
  have noH5at7 : ¬ R 2 5 7 := forbidden 5 7 (by decide) (by decide) (by decide)
  have noG7at7 : ¬ R 1 7 7 := fun ht => noH5at7 (cover 0 5 7 7 (by decide) (by decide) (by decide) hitsF5at7 hitsF5at8 ht)
  have hitsG4at2 : R 1 4 2 := endpoint 1 4 4 (by decide) (by decide) (by decide) (by decide)
  have hitsG4at3 : R 1 4 3 := endpoint 1 4 5 (by decide) (by decide) (by decide) (by decide)
  have noH4at1 : ¬ R 2 4 1 := forbidden 4 1 (by decide) (by decide) (by decide)
  have noF2at1 : ¬ R 0 2 1 := fun ht => noH4at1 (cover 1 4 2 1 (by decide) (by decide) (by decide) hitsG4at2 hitsG4at3 ht)
  have noH3at9 : ¬ R 2 3 9 := forbidden 3 9 (by decide) (by decide) (by decide)
  have noF3at1 : ¬ R 0 3 1 := fun ht => noH3at9 (compose 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG6at4 : R 1 6 4 := endpoint 1 6 6 (by decide) (by decide) (by decide) (by decide)
  have hitsG6at5 : R 1 6 5 := endpoint 1 6 7 (by decide) (by decide) (by decide) (by decide)
  have noH6at1 : ¬ R 2 6 1 := forbidden 6 1 (by decide) (by decide) (by decide)
  have noF4at1 : ¬ R 0 4 1 := fun ht => noH6at1 (cover 1 6 4 1 (by decide) (by decide) (by decide) hitsG6at4 hitsG6at5 ht)
  have noH5at9 : ¬ R 2 5 9 := forbidden 5 9 (by decide) (by decide) (by decide)
  have noF5at1 : ¬ R 0 5 1 := fun ht => noH5at9 (compose 0 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG8at6 : R 1 8 6 := endpoint 1 8 8 (by decide) (by decide) (by decide) (by decide)
  have noH8at1 : ¬ R 2 8 1 := forbidden 8 1 (by decide) (by decide) (by decide)
  have noF6at1 : ¬ R 0 6 1 := fun ht => noH8at1 (cover 1 8 6 1 (by decide) (by decide) (by decide) hitsG8at6 hitsG8at7 ht)
  have hitsG7at2 : R 1 7 2 := by
    by_contra miss
    apply escape 1 7 1 2 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 1 7 7 (by decide) (by decide) (by decide) (by decide)) miss noG7at7 _ hitsH7at1
    intro j jl jr
    interval_cases j <;> assumption
  have hitsG7at3 : R 1 7 3 := by
    by_contra miss
    apply escape 1 7 1 3 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 1 7 7 (by decide) (by decide) (by decide) (by decide)) miss noG7at7 _ hitsH7at1
    intro j jl jr
    interval_cases j <;> assumption
  have noH7at9 : ¬ R 2 7 9 := forbidden 7 9 (by decide) (by decide) (by decide)
  have noF2at9 : ¬ R 0 2 9 := fun ht => noH7at9 (cover 1 7 2 9 (by decide) (by decide) (by decide) hitsG7at2 hitsG7at3 ht)
  exact noF2at9 hitsF2at9

theorem nine_middle_obstruction (f g : ℝ → ℝ) (x : ℕ → ℝ)
    (xs : StrictMono x) (unit : ∀ j, 1 ≤ j → j ≤ 9 → x j ∈ Icc (0:ℝ) 1)
    (cf : ContinuousOn f (Icc 0 1)) (cg : ContinuousOn g (Icc 0 1))
    (comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t))
    (fp : ∀ j, 1 ≤ j → j ≤ 9 → f (x j) = x (([7, 8, 9, 6, 3, 4, 5, 2, 1] : List ℕ).getD (j-1) 0))
    (gp : ∀ j, 1 ≤ j → j ≤ 9 → g (x j) = x (([9, 8, 5, 6, 7, 4, 1, 2, 3] : List ℕ).getD (j-1) 0))
    (sg : ∀ i, 1 ≤ i → i < 9 → ∀ t ∈ Icc (x i) (x (i+1)),
      if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t) : False := by
  obtain ⟨R, endpoint, span, forbidden, compose, cover, escape⟩ :=
    image_rules 9 [7, 8, 9, 6, 3, 4, 5, 2, 1] [9, 8, 5, 6, 7, 4, 1, 2, 3] f g x xs unit cf cg comm fp gp sg
  have hitsG5at4 : R 1 5 4 := endpoint 1 5 6 (by decide) (by decide) (by decide) (by decide)
  have hitsG5at7 : R 1 5 7 := endpoint 1 5 5 (by decide) (by decide) (by decide) (by decide)
  have hitsG5at5 : R 1 5 5 := span 1 5 4 5 7 (by decide) (by decide) (by decide) (by decide) (by decide) hitsG5at4 hitsG5at7
  have hitsF4at3 : R 0 4 3 := endpoint 0 4 5 (by decide) (by decide) (by decide) (by decide)
  have hitsF4at6 : R 0 4 6 := endpoint 0 4 4 (by decide) (by decide) (by decide) (by decide)
  have hitsF4at4 : R 0 4 4 := span 0 4 3 4 6 (by decide) (by decide) (by decide) (by decide) (by decide) hitsF4at3 hitsF4at6
  have hitsH5at4 : R 2 5 4 := cover 1 5 4 4 (by decide) (by decide) (by decide) hitsG5at4 hitsG5at5 hitsF4at4
  have noH5at9 : ¬ R 2 5 9 := forbidden 5 9 (by decide) (by decide) (by decide)
  have noF5at1 : ¬ R 0 5 1 := fun ht => noH5at9 (compose 0 5 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG3at5 : R 1 3 5 := endpoint 1 3 3 (by decide) (by decide) (by decide) (by decide)
  have hitsG3at6 : R 1 3 6 := endpoint 1 3 4 (by decide) (by decide) (by decide) (by decide)
  have noH3at5 : ¬ R 2 3 5 := forbidden 3 5 (by decide) (by decide) (by decide)
  have noF5at5 : ¬ R 0 5 5 := fun ht => noH3at5 (cover 1 3 5 5 (by decide) (by decide) (by decide) hitsG3at5 hitsG3at6 ht)
  have noH1at6 : ¬ R 2 1 6 := forbidden 1 6 (by decide) (by decide) (by decide)
  have noG1at4 : ¬ R 1 1 4 := fun ht => noH1at6 (compose 1 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have noH3at6 : ¬ R 2 3 6 := forbidden 3 6 (by decide) (by decide) (by decide)
  have noG3at4 : ¬ R 1 3 4 := fun ht => noH3at6 (compose 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsF6at4 : R 0 6 4 := endpoint 0 6 6 (by decide) (by decide) (by decide) (by decide)
  have hitsF6at5 : R 0 6 5 := endpoint 0 6 7 (by decide) (by decide) (by decide) (by decide)
  have noH6at4 : ¬ R 2 6 4 := forbidden 6 4 (by decide) (by decide) (by decide)
  have noG4at4 : ¬ R 1 4 4 := fun ht => noH6at4 (cover 0 6 4 4 (by decide) (by decide) (by decide) hitsF6at4 hitsF6at5 ht)
  have hitsG2at4 : R 1 2 4 := by
    by_contra miss
    apply escape 0 5 4 1 5 3 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 0 5 5 (by decide) (by decide) (by decide) (by decide)) noF5at1 noF5at5 _ hitsH5at4
    intro j jl jr
    interval_cases j <;> assumption
  have hitsG2at5 : R 1 2 5 := endpoint 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have hitsF3at6 : R 0 3 6 := endpoint 0 3 4 (by decide) (by decide) (by decide) (by decide)
  have hitsF3at9 : R 0 3 9 := endpoint 0 3 3 (by decide) (by decide) (by decide) (by decide)
  have hitsF3at7 : R 0 3 7 := span 0 3 6 7 9 (by decide) (by decide) (by decide) (by decide) (by decide) hitsF3at6 hitsF3at9
  have hitsG6at1 : R 1 6 1 := endpoint 1 6 7 (by decide) (by decide) (by decide) (by decide)
  have hitsH3at1 : R 2 3 1 := cover 0 3 6 1 (by decide) (by decide) (by decide) hitsF3at6 hitsF3at7 hitsG6at1
  have noH3at7 : ¬ R 2 3 7 := forbidden 3 7 (by decide) (by decide) (by decide)
  have noG3at1 : ¬ R 1 3 1 := fun ht => noH3at7 (compose 1 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have noG3at7 : ¬ R 1 3 7 := fun ht => noH3at5 (cover 1 3 6 5 (by decide) (by decide) (by decide) hitsG3at6 ht hitsF6at5)
  have noH1at9 : ¬ R 2 1 9 := forbidden 1 9 (by decide) (by decide) (by decide)
  have noF1at1 : ¬ R 0 1 1 := fun ht => noH1at9 (compose 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG8at2 : R 1 8 2 := endpoint 1 8 8 (by decide) (by decide) (by decide) (by decide)
  have hitsG8at3 : R 1 8 3 := endpoint 1 8 9 (by decide) (by decide) (by decide) (by decide)
  have noH8at1 : ¬ R 2 8 1 := forbidden 8 1 (by decide) (by decide) (by decide)
  have noF2at1 : ¬ R 0 2 1 := fun ht => noH8at1 (cover 1 8 2 1 (by decide) (by decide) (by decide) hitsG8at2 hitsG8at3 ht)
  have noH3at9 : ¬ R 2 3 9 := forbidden 3 9 (by decide) (by decide) (by decide)
  have noF3at1 : ¬ R 0 3 1 := fun ht => noH3at9 (compose 0 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) ht)
  have hitsG4at6 : R 1 4 6 := endpoint 1 4 4 (by decide) (by decide) (by decide) (by decide)
  have hitsG4at7 : R 1 4 7 := endpoint 1 4 5 (by decide) (by decide) (by decide) (by decide)
  have noH4at1 : ¬ R 2 4 1 := forbidden 4 1 (by decide) (by decide) (by decide)
  have noF6at1 : ¬ R 0 6 1 := fun ht => noH4at1 (cover 1 4 6 1 (by decide) (by decide) (by decide) hitsG4at6 hitsG4at7 ht)
  have hitsF4at1 : R 0 4 1 := by
    by_contra miss
    apply escape 1 3 1 1 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (endpoint 1 3 3 (by decide) (by decide) (by decide) (by decide)) noG3at1 noG3at7 _ hitsH3at1
    intro j jl jr
    interval_cases j <;> assumption
  have noH2at1 : ¬ R 2 2 1 := forbidden 2 1 (by decide) (by decide) (by decide)
  have noG2at4 : ¬ R 1 2 4 := fun ht => noH2at1 (cover 1 2 4 1 (by decide) (by decide) (by decide) ht hitsG2at5 hitsF4at1)
  exact noG2at4 hitsG2at4

private theorem in_ranks {n j : ℕ} : j ∈ List.range' 1 n ↔ 1 ≤ j ∧ j ≤ n := by
  simp only [List.mem_range', one_mul]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨j-1, by omega, by omega⟩

private theorem word_at {n : ℕ} (p : ℕ → ℕ) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    ((List.range' 1 n).map p).getD (j-1) 0 = p j := by
  have h : j-1 < ((List.range' 1 n).map p).length := by simp; omega
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, show 1+(j-1)=j by omega]

/-- Build the candidate permutations one position at a time, omitting used ranks. -/
private theorem in_candidates (n : ℕ) (is : List ℕ) (p : ℕ → ℕ)
    (bounds : ∀ i ∈ is, p i ∈ List.range' 1 n ∧ p i % 2 = i % 2 ∧ p i ≠ i)
    (nd : (is.map p).Nodup) :
    is.map p ∈ is.foldr (fun i tails => tails.flatMap fun tail =>
      (((List.range' 1 n).filter fun k => decide (k%2 = i%2 ∧ k ≠ i ∧ k ∉ tail)).map
        fun k => k :: tail)) [[]] := by
  induction is with
  | nil => simp
  | cons i is ih =>
    obtain ⟨hi, hp, hn⟩ := bounds i (by simp)
    rw [List.map_cons, List.nodup_cons] at nd
    simp only [List.foldr_cons, List.map_cons, List.mem_flatMap, List.mem_map,
      List.mem_filter, decide_eq_true_eq]
    exact ⟨is.map p, ih (fun j hj => bounds j (List.mem_cons_of_mem _ hj)) nd.2,
      p i, ⟨hi, hp, hn, nd.1⟩, rfl⟩

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
private theorem classify {n : ℕ} (p : ℕ → ℕ) (hn : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9)
    (bounds : ∀ i ∈ List.range' 1 n, p i ∈ List.range' 1 n ∧ p i % 2 = i % 2 ∧ p i ≠ i)
    (nd : ((List.range' 1 n).map p).Nodup)
    (between : ∀ i j, 1 ≤ i → i < n → 1 ≤ j → j ≤ n →
      min (p i) (p (i+1)) < p j → p j < max (p i) (p (i+1)) →
      if i % 2 = 0 then i+1 < j else j < i) :
    (n = 5 ∧ ((List.range' 1 n).map p) ∈ ([[3, 4, 5, 2, 1], [5, 4, 1, 2, 3]] : List (List ℕ))) ∨
      (n = 7 ∧ ((List.range' 1 n).map p) ∈ ([[7, 6, 1, 2, 3, 4, 5], [3, 4, 5, 6, 7, 2, 1]] : List (List ℕ))) ∨
      (n = 9 ∧ ((List.range' 1 n).map p) ∈ ([[5, 6, 7, 8, 9, 4, 1, 2, 3], [5, 6, 7, 8, 9, 4, 3, 2, 1], [5, 6, 9, 8, 7, 4, 1, 2, 3], [5, 6, 9, 8, 7, 4, 3, 2, 1], [7, 6, 5, 8, 9, 4, 1, 2, 3], [7, 6, 5, 8, 9, 4, 3, 2, 1], [7, 8, 9, 6, 1, 2, 3, 4, 5], [7, 8, 9, 6, 1, 2, 5, 4, 3], [7, 8, 9, 6, 3, 2, 1, 4, 5], [9, 8, 5, 6, 7, 4, 3, 2, 1], [9, 8, 7, 6, 1, 2, 3, 4, 5], [9, 8, 7, 6, 1, 2, 5, 4, 3], [9, 8, 7, 6, 3, 2, 1, 4, 5], [9, 8, 7, 6, 3, 4, 5, 2, 1], [3, 4, 5, 6, 7, 8, 9, 2, 1], [9, 8, 1, 2, 3, 4, 5, 6, 7], [7, 8, 9, 6, 3, 4, 5, 2, 1], [9, 8, 5, 6, 7, 4, 1, 2, 3]] : List (List ℕ))) := by
  let opt (k : ℕ) := (List.range' 1 k).foldr (fun i (tails : List (List ℕ)) =>
    tails.flatMap fun tail => (((List.range' 1 k).filter fun v =>
      decide (v%2 = i%2 ∧ v ≠ i ∧ v ∉ tail)).map fun v => v :: tail)) [[]]
  let good (k : ℕ) (w : List ℕ) := (List.range' 1 (k-1)).all fun i =>
    (List.range' 1 k).all fun j =>
      let a := w.getD (i-1) 0
      let b := w.getD (i+1-1) 0
      let c := w.getD (j-1) 0
      decide (min a b < c → c < max a b → if i%2 = 0 then i+1 < j else j < i)
  let w := (List.range' 1 n).map p
  have hw : w ∈ opt n := in_candidates n _ p bounds nd
  have hg : good n w = true := by
    dsimp only [good]
    simp only [List.all_eq_true, decide_eq_true_eq]
    intro i hi j hj
    obtain ⟨hi1, hi2⟩ := in_ranks.mp hi
    obtain ⟨hj1, hj2⟩ := in_ranks.mp hj
    have hin : i < n := by omega
    simpa only [w, word_at p i hi1 hin.le, word_at (n := n) p (i+1) (by omega) (by omega),
      word_at p j hj1 hj2] using between i j hi1 hin hj1 hj2
  have valid : w ∈ (opt n).filter (good n) := List.mem_filter.mpr ⟨hw,hg⟩
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · have verified : ((opt 1).filter (good 1)).all (fun a => a ∈ ([] : List (List ℕ))) = true := by decide
    have found := List.all_eq_true.mp verified w valid
    simp at found
  · have verified : ((opt 3).filter (good 3)).all (fun a => a ∈ ([] : List (List ℕ))) = true := by decide
    have found := List.all_eq_true.mp verified w valid
    simp at found
  · have verified : ((opt 5).filter (good 5)).all (fun a => a ∈ ([[3, 4, 5, 2, 1], [5, 4, 1, 2, 3]] : List (List ℕ))) = true := by decide
    have found := List.all_eq_true.mp verified w valid
    exact Or.inl ⟨rfl, of_decide_eq_true found⟩
  · have verified : ((opt 7).filter (good 7)).all (fun a => a ∈ ([[7, 6, 1, 2, 3, 4, 5], [3, 4, 5, 6, 7, 2, 1]] : List (List ℕ))) = true := by decide
    have found := List.all_eq_true.mp verified w valid
    exact Or.inr (Or.inl ⟨rfl, of_decide_eq_true found⟩)
  · have verified : ((opt 9).filter (good 9)).all (fun a => a ∈ ([[5, 6, 7, 8, 9, 4, 1, 2, 3], [5, 6, 7, 8, 9, 4, 3, 2, 1], [5, 6, 9, 8, 7, 4, 1, 2, 3], [5, 6, 9, 8, 7, 4, 3, 2, 1], [7, 6, 5, 8, 9, 4, 1, 2, 3], [7, 6, 5, 8, 9, 4, 3, 2, 1], [7, 8, 9, 6, 1, 2, 3, 4, 5], [7, 8, 9, 6, 1, 2, 5, 4, 3], [7, 8, 9, 6, 3, 2, 1, 4, 5], [9, 8, 5, 6, 7, 4, 3, 2, 1], [9, 8, 7, 6, 1, 2, 3, 4, 5], [9, 8, 7, 6, 1, 2, 5, 4, 3], [9, 8, 7, 6, 3, 2, 1, 4, 5], [9, 8, 7, 6, 3, 4, 5, 2, 1], [3, 4, 5, 6, 7, 8, 9, 2, 1], [9, 8, 1, 2, 3, 4, 5, 6, 7], [7, 8, 9, 6, 3, 4, 5, 2, 1], [9, 8, 5, 6, 7, 4, 1, 2, 3]] : List (List ℕ))) = true := by decide
    have found := List.all_eq_true.mp verified w valid
    exact Or.inr (Or.inr ⟨rfl, of_decide_eq_true found⟩)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_200568.main := by
  intro baxter five nine f g cf cg mf mg comm nc finite
  by_contra! small
  have ten : (OMA.S_mo_200568.fixComp f g).ncard ≤ 10 := by omega
  obtain ⟨m, x, p, xs, cap, inj, data, signs, left, right, between⟩ :=
    baxter f g cf cg mf mg comm finite
  generalize hn : 2*m+1 = n at cap inj data signs right between
  have hn' : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9 := by omega
  let w := (List.range' 1 n).map p
  have bounds : ∀ i ∈ List.range' 1 n, p i ∈ List.range' 1 n ∧ p i % 2 = i % 2 ∧ p i ≠ i := by
    intro i hi
    obtain ⟨h1,h2⟩ := in_ranks.mp hi
    obtain ⟨hu,lo,up,par,fe,_,he⟩ := data i h1 h2
    refine ⟨in_ranks.mpr ⟨lo,up⟩, par, ?_⟩
    intro e
    rw [e] at fe
    rw [comm _ hu, fe] at he
    exact nc _ hu ⟨fe,he⟩
  have nd : w.Nodup := List.Nodup.map_on (fun _ hi _ hj eq =>
    inj (in_ranks.mp hi) (in_ranks.mp hj) eq) (List.nodup_range' _)
  have unit (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) := (data j h1 h2).1
  have words (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ n) :
      x j ∈ Icc (0:ℝ) 1 ∧ f (x j) = x (w.getD (j-1) 0) ∧ g (x j) = x (w.idxOf j + 1) := by
    obtain ⟨hu, _, _, _, hf, hg, _⟩ := data j h1 h2
    exact ⟨hu, by simpa only [w, word_at p j h1 h2] using hf, hg⟩
  have witnessed (P Q : List ℕ) (hw : w = P)
      (inverse : ∀ j, 1 ≤ j → j ≤ n → P.idxOf j + 1 = Q.getD (j-1) 0) :
      (∀ j, 1 ≤ j → j ≤ n → f (x j) = x (P.getD (j-1) 0)) ∧
      (∀ j, 1 ≤ j → j ≤ n → g (x j) = x (Q.getD (j-1) 0)) := by
    constructor
    · intro j h1 h2
      simpa only [hw] using (words j h1 h2).2.1
    · intro j h1 h2
      simpa only [hw, inverse j h1 h2] using (words j h1 h2).2.2
  have comm' : ∀ t ∈ Icc (0:ℝ) 1, g (f t) = f (g t) := fun t ht => (comm t ht).symm
  have signs' (i : ℕ) (h1 : 1 ≤ i) (h2 : i < n) (t : ℝ) (ht : t ∈ Icc (x i) (x (i+1))) :
      if i % 2 = 0 then t ≤ g (f t) else g (f t) ≤ t := by
    have hu : t ∈ Icc (0:ℝ) 1 :=
      Icc_subset_Icc (unit i h1 h2.le).1 (unit (i+1) (by omega) (by omega)).2 ht
    rw [← comm t hu]
    exact signs i h1 h2 t ht
  have never : ¬ ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t := by
    rintro ⟨t,ht,h⟩
    exact nc t ht h
  rcases classify p hn' bounds nd between with ⟨rfl, hw⟩ | ⟨rfl, hw⟩ | ⟨rfl, hw⟩
  · exact never (five f g cf cg mf mg comm finite ten w hw x xs words signs left right)
  · change w ∈ ([[7, 6, 1, 2, 3, 4, 5], [3, 4, 5, 6, 7, 2, 1]] : List (List ℕ)) at hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw
    · obtain ⟨fa,ga⟩ := witnessed [7, 6, 1, 2, 3, 4, 5] [3, 4, 5, 6, 7, 2, 1] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact seven_crossing_obstruction f g x xs unit cf cg comm fa ga signs
    · obtain ⟨fa,ga⟩ := witnessed [3, 4, 5, 6, 7, 2, 1] [7, 6, 1, 2, 3, 4, 5] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact seven_crossing_obstruction g f x xs unit cg cf comm' ga fa signs'
  · change w ∈ ([[5, 6, 7, 8, 9, 4, 1, 2, 3], [5, 6, 7, 8, 9, 4, 3, 2, 1], [5, 6, 9, 8, 7, 4, 1, 2, 3], [5, 6, 9, 8, 7, 4, 3, 2, 1], [7, 6, 5, 8, 9, 4, 1, 2, 3], [7, 6, 5, 8, 9, 4, 3, 2, 1], [7, 8, 9, 6, 1, 2, 3, 4, 5], [7, 8, 9, 6, 1, 2, 5, 4, 3], [7, 8, 9, 6, 3, 2, 1, 4, 5], [9, 8, 5, 6, 7, 4, 3, 2, 1], [9, 8, 7, 6, 1, 2, 3, 4, 5], [9, 8, 7, 6, 1, 2, 5, 4, 3], [9, 8, 7, 6, 3, 2, 1, 4, 5], [9, 8, 7, 6, 3, 4, 5, 2, 1]] : List (List ℕ)) ++ [[3, 4, 5, 6, 7, 8, 9, 2, 1], [9, 8, 1, 2, 3, 4, 5, 6, 7], [7, 8, 9, 6, 3, 4, 5, 2, 1], [9, 8, 5, 6, 7, 4, 1, 2, 3]] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact never (nine f g cf cg mf mg comm finite ten w hw x xs words signs left right)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with hw | hw | hw | hw
    · obtain ⟨fa,ga⟩ := witnessed [3, 4, 5, 6, 7, 8, 9, 2, 1] [9, 8, 1, 2, 3, 4, 5, 6, 7] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_shift_obstruction f g x xs unit cf cg comm fa ga signs
    · obtain ⟨fa,ga⟩ := witnessed [9, 8, 1, 2, 3, 4, 5, 6, 7] [3, 4, 5, 6, 7, 8, 9, 2, 1] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_shift_obstruction g f x xs unit cg cf comm' ga fa signs'
    · obtain ⟨fa,ga⟩ := witnessed [7, 8, 9, 6, 3, 4, 5, 2, 1] [9, 8, 5, 6, 7, 4, 1, 2, 3] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_middle_obstruction f g x xs unit cf cg comm fa ga signs
    · obtain ⟨fa,ga⟩ := witnessed [9, 8, 5, 6, 7, 4, 1, 2, 3] [7, 8, 9, 6, 3, 4, 5, 2, 1] hw (by
        intro j h1 h2
        interval_cases j <;> rfl)
      exact nine_middle_obstruction g f x xs unit cg cf comm' ga fa signs'

end OMA.R_mo_200568_R1

-- Adapted from proofs/mo-200568.R1.H1.lean.
namespace Child0

/-!
For commuting interval maps with a finite composition fixed set, the factors
preserve the two types of displacement sign changes and act inversely on their
ranks. The intermediate value theorem on each consecutive gap gives the
between-ranks inequality.
-/

namespace OMA.Mo200568Crossings

open Set

private def ray (a : ℝ) (right : Bool) (t : ℝ) : ℝ :=
  if right then a + t else a - t

private def coord (a : ℝ) (right : Bool) (t : ℝ) : ℝ :=
  if right then t - a else a - t

private theorem coord_ray (a : ℝ) (right : Bool) (t : ℝ) :
    coord a right (ray a right t) = t := by
  cases right <;> simp [coord, ray]

private theorem ray_coord (a : ℝ) (right : Bool) (t : ℝ) :
    ray a right (coord a right t) = t := by
  cases right <;> simp [coord, ray]

private theorem ray_zero (a : ℝ) (right : Bool) : ray a right 0 = a := by
  cases right <;> simp [ray]

private theorem coord_self (a : ℝ) (right : Bool) : coord a right a = 0 := by
  cases right <;> simp [coord]

private theorem continuous_ray (a : ℝ) (right : Bool) : Continuous (ray a right) := by
  cases right
  · change Continuous (fun t : ℝ => a - t)
    fun_prop
  · change Continuous (fun t : ℝ => a + t)
    fun_prop

private theorem continuous_coord (a : ℝ) (right : Bool) : Continuous (coord a right) := by
  cases right
  · change Continuous (fun t : ℝ => a - t)
    fun_prop
  · change Continuous (fun t : ℝ => t - a)
    fun_prop

private def strictSign (positive : Bool) (v : ℝ) : Prop :=
  if positive then 0 < v else v < 0

private def weakSign (positive : Bool) (v : ℝ) : Prop :=
  if positive then 0 ≤ v else v ≤ 0

private theorem weak_of_strict {b : Bool} {v : ℝ} (h : strictSign b v) :
    weakSign b v := by
  cases b <;> simp [strictSign, weakSign] at * <;> exact h.le

private theorem not_weak_iff {b : Bool} {v : ℝ} :
    ¬ weakSign b v ↔ strictSign (!b) v := by
  cases b <;> simp [weakSign, strictSign]

private theorem opposite_signs {b : Bool} {v : ℝ}
    (h : strictSign b v) (h' : strictSign (!b) v) : False :=
  (not_weak_iff.mpr h') (weak_of_strict h)

private def sideSign (d : ℝ → ℝ) (a : ℝ) (right positive : Bool) : Prop :=
  ∃ r > 0, ∀ t ∈ Ioo 0 r, strictSign positive (d (ray a right t))

private def crossing (d : ℝ → ℝ) (a : ℝ) (down : Bool) : Prop :=
  d a = 0 ∧ sideSign d a false down ∧ sideSign d a true (!down)

private theorem side_sign_unique {d : ℝ → ℝ} {a : ℝ} {right b c : Bool}
    (hb : sideSign d a right b) (hc : sideSign d a right c) : b = c := by
  obtain ⟨r, hr, h⟩ := hb
  obtain ⟨s, hs, h'⟩ := hc
  let t := min r s / 2
  have ht : 0 < t := half_pos (lt_min hr hs)
  have htr : t < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hts : t < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  have hb' := h t ⟨ht, htr⟩
  have hc' := h' t ⟨ht, hts⟩
  cases b <;> cases c <;> first | rfl | exact False.elim (opposite_signs hb' hc')

private theorem sample_right {d : ℝ → ℝ} {a c : ℝ} {b : Bool}
    (h : sideSign d a true b) (hac : a < c) : ∃ t ∈ Ioo a c, strictSign b (d t) := by
  obtain ⟨r, hr, hrs⟩ := h
  have hmin : 0 < min r (c - a) := lt_min hr (sub_pos.mpr hac)
  let t := min r (c - a) / 2
  have ht : 0 < t := half_pos hmin
  have htr : t < r := (half_lt_self hmin).trans_le (min_le_left _ _)
  have htc : t < c - a := (half_lt_self hmin).trans_le (min_le_right _ _)
  exact ⟨a + t, ⟨by linarith, by linarith⟩, by simpa [ray] using hrs t ⟨ht, htr⟩⟩

private theorem sample_left {d : ℝ → ℝ} {a c : ℝ} {b : Bool}
    (h : sideSign d c false b) (hac : a < c) : ∃ t ∈ Ioo a c, strictSign b (d t) := by
  obtain ⟨r, hr, hrs⟩ := h
  have hmin : 0 < min r (c - a) := lt_min hr (sub_pos.mpr hac)
  let t := min r (c - a) / 2
  have ht : 0 < t := half_pos hmin
  have htr : t < r := (half_lt_self hmin).trans_le (min_le_left _ _)
  have htc : t < c - a := (half_lt_self hmin).trans_le (min_le_right _ _)
  exact ⟨c - t, ⟨by linarith, by linarith⟩, by simpa [ray] using hrs t ⟨ht, htr⟩⟩

private theorem side_sign_exists {d : ℝ → ℝ} (hd : Continuous d)
    (hfin : {x | d x = 0}.Finite) {a : ℝ} (right : Bool) :
    ∃ b, sideSign d a right b := by
  have hopen : IsOpen ({x | d x = 0} \ ({a} : Set ℝ))ᶜ :=
    (hfin.sdiff (t := {a})).isClosed.isOpen_compl
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen a (by simp)
  let q := d ∘ ray a right
  have cq : Continuous q := hd.comp (continuous_ray _ _)
  have hn (t : ℝ) (ht : t ∈ Ioo 0 r) : q t ≠ 0 := by
    intro he
    have hne : ray a right t ≠ a := by
      have := ht.1
      cases right <;> simp [ray] <;> linarith
    have hm : ray a right t ∈ Metric.ball a r := by
      have := ht.1
      have := ht.2
      cases right <;> simp [ray, Metric.mem_ball, abs_lt] <;> constructor <;> linarith
    exact hball hm ⟨he, hne⟩
  have nocross {u v : ℝ} (hu : u ∈ Ioo 0 r) (hv : v ∈ Ioo 0 r)
      (hu' : q u ≤ 0) (hv' : 0 ≤ q v) : False := by
    rcases le_total u v with huv | hvu
    · obtain ⟨z, hz, he⟩ := intermediate_value_Icc huv cq.continuousOn ⟨hu', hv'⟩
      exact hn z ⟨hu.1.trans_le hz.1, hz.2.trans_lt hv.2⟩ he
    · obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hvu cq.continuousOn ⟨hu', hv'⟩
      exact hn z ⟨hv.1.trans_le hz.1, hz.2.trans_lt hu.2⟩ he
  have hmid : r / 2 ∈ Ioo 0 r := ⟨half_pos hr, half_lt_self hr⟩
  rcases lt_or_gt_of_ne (hn _ hmid) with hneg | hpos
  · refine ⟨false, r, hr, fun t ht => ?_⟩
    exact lt_of_not_ge (fun h => nocross hmid ht hneg.le h)
  · refine ⟨true, r, hr, fun t ht => ?_⟩
    exact lt_of_not_ge (fun h => nocross ht hmid h hpos.le)

private def disp (h : ℝ → ℝ) (t : ℝ) : ℝ := h t - t

private def away (h : ℝ → ℝ) (a : ℝ) (right : Bool) : Prop :=
  sideSign (disp h) a right right

private theorem away_coord {h : ℝ → ℝ} {a : ℝ} {right : Bool} :
    away h a right ↔
      ∃ r > 0, ∀ t ∈ Ioo 0 r, t < coord a right (h (ray a right t)) := by
  have equiv (t : ℝ) :
      strictSign right (disp h (ray a right t)) ↔ t < coord a right (h (ray a right t)) := by
    cases right <;> simp only [strictSign, disp, ray, coord, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> intro hh <;> linarith
  simp only [away, sideSign, equiv]

/-- An outward-moving side transfers across the factors by applying the intermediate
value theorem first from zero and then, if necessary, from the image under the second factor. -/
private theorem transfer_normalized {F G : ℝ → ℝ} (cF : Continuous F) (cG : Continuous G)
    (F0 : F 0 = 0) (G0 : G 0 = 0) {r : ℝ} (hr : 0 < r) (hFr : 0 < F r)
    (move : ∀ t ∈ Ioc 0 r, t < G (F t)) :
    ∃ δ > 0, ∀ y ∈ Ioo 0 δ, 0 < G y ∧ y < F (G y) := by
  have hopen : IsOpen (G ⁻¹' Iio r) := isOpen_Iio.preimage cG
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa [G0] using hr)
  refine ⟨min ε (F r), lt_min hε hFr, ?_⟩
  intro y hy
  have hyε := hy.2.trans_le (min_le_left ε (F r))
  have hyFr := hy.2.trans_le (min_le_right ε (F r))
  have hypos := hy.1
  have hGy : G y < r := hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hypos] using hyε)
  obtain ⟨t, ht, hFt⟩ := intermediate_value_Icc hr.le cF.continuousOn
    (show y ∈ Icc (F 0) (F r) from ⟨by rw [F0]; exact hypos.le, hyFr.le⟩)
  have htp : 0 < t := by
    apply lt_of_le_of_ne ht.1
    intro he
    rw [← he, F0] at hFt
    exact hypos.ne hFt
  have htG : t < G y := by simpa only [hFt] using move t ⟨htp, ht.2⟩
  refine ⟨htp.trans htG, ?_⟩
  by_contra! hyG
  obtain ⟨z, hz, hFz⟩ := intermediate_value_Icc hGy.le cF.continuousOn
    (show y ∈ Icc (F (G y)) (F r) from ⟨hyG, hyFr.le⟩)
  have hzG := move z ⟨(htp.trans htG).trans_le hz.1, hz.2⟩
  rw [hFz] at hzG
  exact hzG.not_ge hz.1

private theorem transfer_away {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    {a b : ℝ} (hf : f a = b) (hg : g b = a) {s : Bool}
    (ha : away (g ∘ f) a s) :
    ∃ u : Bool, away (f ∘ g) b u ∧
      ∃ δ > 0, ∀ y ∈ Ioo 0 δ, 0 < coord a s (g (ray b u y)) := by
  obtain ⟨R, hR, hmove⟩ := away_coord.mp ha
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hfne : f (ray a s r) ≠ b := by
    intro he
    have hh := hmove r ⟨hr, hrR⟩
    change r < coord a s (g (f (ray a s r))) at hh
    rw [he, hg, coord_self] at hh
    exact hh.not_ge hr.le
  have hside : ∃ u : Bool, 0 < coord b u (f (ray a s r)) := by
    rcases lt_or_gt_of_ne hfne with hh | hh
    · exact ⟨false, sub_pos.mpr hh⟩
    · exact ⟨true, sub_pos.mpr hh⟩
  obtain ⟨u, hu⟩ := hside
  let F (t : ℝ) := coord b u (f (ray a s t))
  let G (t : ℝ) := coord a s (g (ray b u t))
  have cF : Continuous F := (continuous_coord _ _).comp (cf.comp (continuous_ray _ _))
  have cG : Continuous G := (continuous_coord _ _).comp (cg.comp (continuous_ray _ _))
  have F0 : F 0 = 0 := by simp [F, ray_zero, hf, coord_self]
  have G0 : G 0 = 0 := by simp [G, ray_zero, hg, coord_self]
  obtain ⟨δ, hδ, ht⟩ := transfer_normalized cF cG F0 G0 hr hu (fun t ht => by
    simpa only [G, F, ray_coord, Function.comp_apply] using hmove t ⟨ht.1, ht.2.trans_lt hrR⟩)
  refine ⟨u, away_coord.mpr ⟨δ, hδ, ?_⟩, δ, hδ, fun y hy => (ht y hy).1⟩
  intro y hy
  simpa only [F, G, ray_coord, Function.comp_apply] using (ht y hy).2

private theorem crossing_maps {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (hcomm : g ∘ f = f ∘ g)
    (hfin : {x | disp (f ∘ g) x = 0}.Finite) {a : ℝ} {b : Bool}
    (ha : crossing (disp (f ∘ g)) a b) :
    crossing (disp (f ∘ g)) (f a) b := by
  have hga : g (f a) = a := by
    change (g ∘ f) a = a
    rw [hcomm]
    exact sub_eq_zero.mp ha.1
  have hz : disp (f ∘ g) (f a) = 0 := by simp [disp, hga]
  cases b with
  | false =>
    have hL : away (g ∘ f) a false := by rw [hcomm]; exact ha.2.1
    have hR : away (g ∘ f) a true := by rw [hcomm]; exact ha.2.2
    obtain ⟨u, hu, r, hr, hleft⟩ := transfer_away cf cg rfl hga hL
    obtain ⟨v, hv, s, hs, hright⟩ := transfer_away cf cg rfl hga hR
    have huv : u ≠ v := by
      intro he
      subst v
      let y := min r s / 2
      have hm : 0 < min r s := lt_min hr hs
      have hy : 0 < y := half_pos hm
      have hl := hleft y ⟨hy, (half_lt_self hm).trans_le (min_le_left _ _)⟩
      have hh := hright y ⟨hy, (half_lt_self hm).trans_le (min_le_right _ _)⟩
      simp only [coord, Bool.false_eq_true, if_false, if_true] at hl hh
      linarith
    refine ⟨hz, ?_, ?_⟩
    · cases u <;> cases v <;> simp_all [away]
    · cases u <;> cases v <;> simp_all [away]
  | true =>
    have cD : Continuous (disp (f ∘ g)) := (cf.comp cg).sub continuous_id
    have hn (u : Bool) : ¬ away (f ∘ g) (f a) u := by
      intro hu
      obtain ⟨s, hs, _⟩ := transfer_away cg cf hga rfl hu
      rw [hcomm] at hs
      cases s
      · exact Bool.noConfusion (side_sign_unique hs ha.2.1)
      · exact Bool.noConfusion (side_sign_unique hs ha.2.2)
    obtain ⟨u, hu⟩ := side_sign_exists cD hfin (a := f a) false
    obtain ⟨v, hv⟩ := side_sign_exists cD hfin (a := f a) true
    refine ⟨hz, ?_, ?_⟩
    · cases u
      · exact (hn false hu).elim
      · exact hu
    · cases v
      · exact hv
      · exact (hn true hv).elim

private theorem sign_near {d : ℝ → ℝ} (hd : Continuous d) {a : ℝ} {b : Bool}
    (h : strictSign b (d a)) :
    ∃ r > 0, ∀ t ∈ Ioo (a - r) (a + r), strictSign b (d t) := by
  have hopen : IsOpen {t | strictSign b (d t)} := by
    cases b
    · exact isOpen_lt hd continuous_const
    · exact isOpen_lt continuous_const hd
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen a h
  refine ⟨r, hr, fun t ht => hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- The first point approached by negative values between a positive and a
negative value is a down-crossing when the zero set is finite. -/
private theorem down_between {d : ℝ → ℝ} (hd : Continuous d)
    (hfin : {x | d x = 0}.Finite) {l r : ℝ} (hlr : l < r)
    (hl : 0 < d l) (hr : d r < 0) : ∃ c ∈ Ioo l r, crossing d c true := by
  let S : Set ℝ := {t | t ∈ Icc l r ∧ d t < 0}
  have hS : S.Nonempty := ⟨r, ⟨hlr.le, le_rfl⟩, hr⟩
  have hB : BddBelow S := ⟨l, fun _ ht => ht.1.1⟩
  let c := sInf S
  have hc_lower {t : ℝ} (ht : t ∈ S) : c ≤ t := csInf_le hB ht
  have close (ε : ℝ) (hε : 0 < ε) : ∃ t ∈ S, t < c + ε :=
    exists_lt_of_csInf_lt hS (by linarith)
  have hlc : l < c := by
    obtain ⟨ε, hε, hsign⟩ := sign_near hd (b := true) hl
    have hc : l + ε ≤ c := le_csInf hS (fun t ht => by
      by_contra! hlt
      have hp : 0 < d t := hsign t ⟨by linarith [ht.1.1], hlt⟩
      exact hp.not_gt ht.2)
    linarith
  have hcr : c < r := by
    obtain ⟨ε, hε, hsign⟩ := sign_near hd (b := false) hr
    let step := min ε (r - l) / 2
    have hm : 0 < min ε (r - l) := lt_min hε (sub_pos.mpr hlr)
    have hstep : 0 < step := half_pos hm
    have hstepε : step < ε := (half_lt_self hm).trans_le (min_le_left _ _)
    have hstepl : step < r - l := (half_lt_self hm).trans_le (min_le_right _ _)
    have ht : r - step ∈ S := ⟨⟨by linarith, by linarith⟩,
      hsign _ ⟨by linarith, by linarith⟩⟩
    exact (hc_lower ht).trans_lt (by linarith)
  have hz : d c = 0 := by
    rcases lt_trichotomy (d c) 0 with hn | hz | hp
    · obtain ⟨ε, hε, hsign⟩ := sign_near hd (b := false) hn
      let step := min ε (c - l) / 2
      have hm : 0 < min ε (c - l) := lt_min hε (sub_pos.mpr hlc)
      have hstep : 0 < step := half_pos hm
      have hstepε : step < ε := (half_lt_self hm).trans_le (min_le_left _ _)
      have hstepl : step < c - l := (half_lt_self hm).trans_le (min_le_right _ _)
      have ht : c - step ∈ S := ⟨⟨by linarith, by linarith⟩,
        hsign _ ⟨by linarith, by linarith⟩⟩
      linarith [hc_lower ht]
    · exact hz
    · obtain ⟨ε, hε, hsign⟩ := sign_near hd (b := true) hp
      obtain ⟨t, ht, hlt⟩ := close ε hε
      have hdt : 0 < d t := hsign t ⟨by linarith [hc_lower ht], hlt⟩
      exact (hdt.not_gt ht.2).elim
  obtain ⟨b, hb⟩ := side_sign_exists hd hfin (a := c) false
  obtain ⟨b', hb'⟩ := side_sign_exists hd hfin (a := c) true
  refine ⟨c, ⟨hlc, hcr⟩, hz, ?_, ?_⟩
  · cases b
    · obtain ⟨t, ht, hn⟩ := sample_left hb hlc
      have htS : t ∈ S := ⟨⟨ht.1.le, (ht.2.trans hcr).le⟩, hn⟩
      exact ((hc_lower htS).not_gt ht.2).elim
    · exact hb
  · cases b'
    · exact hb'
    · obtain ⟨ε, hε, hs⟩ := hb'
      obtain ⟨t, ht, hlt⟩ := close ε hε
      have hct : c < t := by
        apply lt_of_le_of_ne (hc_lower ht)
        rintro rfl
        exact ht.2.ne hz
      have hp := hs (t - c)
        ⟨sub_pos.mpr hct, (sub_lt_iff_lt_add).mpr (by linarith)⟩
      have hdc : 0 < d t := by simpa [ray, strictSign] using hp
      exact (hdc.not_gt ht.2).elim

private theorem crossing_between {d : ℝ → ℝ} (hd : Continuous d)
    (hfin : {x | d x = 0}.Finite) {l r : ℝ} (hlr : l < r) {b : Bool}
    (hl : strictSign b (d l)) (hr : strictSign (!b) (d r)) :
    ∃ c ∈ Ioo l r, crossing d c b := by
  cases b
  · have hfin' : {x | -d x = 0}.Finite := by simpa only [neg_eq_zero] using hfin
    obtain ⟨c, hc, h⟩ := down_between hd.neg hfin' hlr
      (neg_pos.mpr hl) (neg_neg_of_pos hr)
    exact ⟨c, hc, by simpa [crossing, sideSign, strictSign] using h⟩
  · exact down_between hd hfin hlr hl hr

private theorem strict_sign_ne_zero {b : Bool} {v : ℝ} (h : strictSign b v) :
    v ≠ 0 := by
  rintro rfl
  cases b <;> simp [strictSign] at h

/-- Between successive crossings the displacement has the sign on the right
of the first crossing, with equality allowed at any intervening zeros. -/
private theorem gap_sign {d : ℝ → ℝ} (hd : Continuous d)
    (hfin : {x | d x = 0}.Finite) {a c : ℝ} {b : Bool}
    (ha : sideSign d a true b) (ha0 : d a = 0) (hc0 : d c = 0)
    (hgap : ∀ t ∈ Ioo a c, ∀ u, ¬ crossing d t u) :
    ∀ t ∈ Icc a c, weakSign b (d t) := by
  intro t ht
  by_contra hn
  have hs := not_weak_iff.mp hn
  have hz := strict_sign_ne_zero hs
  have hat : a < t := lt_of_le_of_ne ht.1 (fun e => hz (e ▸ ha0))
  have htc : t < c := lt_of_le_of_ne ht.2 (fun e => hz (e.symm ▸ hc0))
  obtain ⟨v, hv, hvs⟩ := sample_right ha hat
  obtain ⟨z, hz', hcross⟩ := crossing_between hd hfin hv.2 hvs hs
  exact hgap z ⟨hv.1.trans hz'.1, hz'.2.trans htc⟩ b hcross

private theorem parity_succ (i : ℕ) :
    (!(decide (i % 2 = 1))) = decide ((i + 1) % 2 = 1) := by
  by_cases ho : i % 2 = 1
  · have he : (i + 1) % 2 ≠ 1 := by omega
    simp [ho, he]
  · have he : (i + 1) % 2 = 1 := by omega
    simp [ho, he]

private theorem parity_compl (i : ℕ) :
    (!(decide (i % 2 = 1))) = decide (i % 2 = 0) := by
  by_cases ho : i % 2 = 1
  · simp [ho]
  · have he : i % 2 = 0 := by omega
    simp [he]

private theorem ordered_crossings {d : ℝ → ℝ} (hd : Continuous d)
    (hfin : {t | d t = 0}.Finite) (hunit : ∀ t, d t = 0 → t ∈ Icc (0 : ℝ) 1)
    (hleft : ∀ t < 0, 0 < d t) (hright : ∀ t > 1, d t < 0) :
    ∃ (n : ℕ) (x : ℕ → ℝ),
      StrictMono x ∧ n % 2 = 1 ∧ n ≤ {t | d t = 0}.ncard ∧
      (∀ i, 1 ≤ i → i ≤ n → crossing d (x i) (decide (i % 2 = 1))) ∧
      (∀ t, (∃ b, crossing d t b) → ∃ i, 1 ≤ i ∧ i ≤ n ∧ x i = t) ∧
      (∀ i, 1 ≤ i → i < n → ∀ t ∈ Icc (x i) (x (i+1)),
        weakSign (decide (i % 2 = 0)) (d t)) ∧
      (∀ t ≤ x 1, 0 ≤ d t) ∧ (∀ t ≥ x n, d t ≤ 0) := by
  classical
  let C : Set ℝ := {t | ∃ b, crossing d t b}
  have hsub : C ⊆ {t | d t = 0} := by
    rintro t ⟨b, hb⟩
    exact hb.1
  have hC := hfin.subset hsub
  let n := hC.toFinset.card
  let e : Fin n ↪o ℝ := hC.toFinset.orderEmbOfFin rfl
  have hEn (j : Fin n) : e j ∈ C :=
    hC.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ _ j)
  have hEu (j : Fin n) : e j ∈ Icc (0 : ℝ) 1 := hunit _ (hsub (hEn j))
  obtain ⟨a, _, ha⟩ := down_between hd hfin (show (-1 : ℝ) < 2 by norm_num)
    (hleft _ (by norm_num)) (hright _ (by norm_num))
  have hn : 0 < n := Finset.card_pos.mpr ⟨a, hC.mem_toFinset.mpr ⟨true, ha⟩⟩
  let x (i : ℕ) : ℝ :=
    if hi : 1 ≤ i ∧ i ≤ n then
      e ⟨i - 1, by omega⟩
    else if i = 0 then -1 else (i : ℝ) + 1
  have at_rank (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      x i = e ⟨i - 1, by omega⟩ := dif_pos ⟨hi, hin⟩
  have xzero : x 0 = -1 := by simp [x]
  have beyond (i : ℕ) (hi : n < i) : x i = (i : ℝ) + 1 := by
    have hz : i ≠ 0 := by omega
    simp [x, hi.not_ge, hz]
  have x_unit (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : x i ∈ Icc (0 : ℝ) 1 := by
    rw [at_rank i hi hin]
    exact hEu _
  have xs : StrictMono x := by
    intro i j hij
    by_cases h0 : i = 0
    · subst i
      rw [xzero]
      by_cases hjn : j ≤ n
      · exact (show (-1 : ℝ) < 0 by norm_num).trans_le (x_unit j (by omega) hjn).1
      · rw [beyond j (by omega)]
        linarith [Nat.cast_nonneg (α := ℝ) j]
    · have h1 : 1 ≤ i := by omega
      by_cases hjn : j ≤ n
      · rw [at_rank i h1 (by omega), at_rank j (by omega) hjn]
        apply e.strictMono
        change i - 1 < j - 1
        omega
      · rw [beyond j (by omega)]
        by_cases hin : i ≤ n
        · have hjpos : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
          exact (x_unit i h1 hin).2.trans_lt (by linarith)
        · rw [beyond i (by omega)]
          have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
          exact add_lt_add_left hcast 1
  have at_cross (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : ∃ b, crossing d (x i) b := by
    rw [at_rank i hi hin]
    exact hEn _
  have cover (t : ℝ) (ht : ∃ b, crossing d t b) : ∃ i, 1 ≤ i ∧ i ≤ n ∧ x i = t := by
    have ht' : t ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hC.mem_toFinset.mpr ht
    obtain ⟨i, hi⟩ := ht'
    have h₁ : 1 ≤ (i : ℕ) + 1 := by omega
    have h₂ : (i : ℕ) + 1 ≤ n := i.isLt
    refine ⟨(i : ℕ) + 1, h₁, h₂, ?_⟩
    rw [at_rank _ h₁ h₂]
    simpa using hi
  have no_gap (i : ℕ) (hi : 1 ≤ i) (hin : i < n) :
      ∀ t ∈ Ioo (x i) (x (i+1)), ∀ b, ¬ crossing d t b := by
    intro t ht b hcross
    obtain ⟨j, _, _, rfl⟩ := cover t ⟨b, hcross⟩
    have h₁ := xs.lt_iff_lt.mp ht.1
    have h₂ := xs.lt_iff_lt.mp ht.2
    omega
  have left_sign (t : ℝ) (ht : t ≤ x 1) : 0 ≤ d t := by
    by_contra! h
    have ht0 : 0 ≤ t := le_of_not_gt (fun h0 => (hleft t h0).not_gt h)
    obtain ⟨z, hz, hcross⟩ := down_between hd hfin (show -1 < t by linarith)
      (hleft _ (by norm_num)) h
    obtain ⟨i, hi, _, rfl⟩ := cover z ⟨true, hcross⟩
    exact (xs.monotone hi).not_gt (hz.2.trans_le ht)
  have right_sign (t : ℝ) (ht : x n ≤ t) : d t ≤ 0 := by
    by_contra! h
    have ht1 : t ≤ 1 := le_of_not_gt (fun h1 => (hright t h1).not_gt h)
    obtain ⟨z, hz, hcross⟩ := down_between hd hfin (show t < 2 by linarith)
      h (hright _ (by norm_num))
    obtain ⟨i, _, hin, rfl⟩ := cover z ⟨true, hcross⟩
    exact (xs.monotone hin).not_gt (ht.trans_lt hz.1)
  have first : crossing d (x 1) true := by
    obtain ⟨b, hb⟩ := at_cross 1 le_rfl hn
    cases b
    · obtain ⟨t, ht, hs⟩ := sample_left hb.2.1 (sub_lt_self (x 1) zero_lt_one)
      exact ((not_weak_iff (b := true)).mpr hs (left_sign t ht.2.le)).elim
    · exact hb
  have last : crossing d (x n) true := by
    obtain ⟨b, hb⟩ := at_cross n hn le_rfl
    cases b
    · obtain ⟨t, ht, hs⟩ := sample_right hb.2.2 (lt_add_of_pos_right (x n) zero_lt_one)
      exact ((not_weak_iff (b := false)).mpr hs (right_sign t ht.1.le)).elim
    · exact hb
  have next (i : ℕ) (hi : 1 ≤ i) (hin : i < n) {b : Bool} (hb : crossing d (x i) b) :
      crossing d (x (i + 1)) (!b) := by
    obtain ⟨b', hb'⟩ := at_cross (i+1) (by omega) hin
    have hs := gap_sign hd hfin hb.2.2 hb.1 hb'.1 (no_gap i hi hin)
    by_cases he : b' = !b
    · exact he ▸ hb'
    · have he' : b' = b := by cases b <;> cases b' <;> simp_all
      obtain ⟨t, ht, ht'⟩ := sample_left hb'.2.1 (xs (show i < i+1 by omega))
      rw [he'] at ht'
      have hnw : ¬ weakSign (!b) (d t) := not_weak_iff.mpr (by simpa using ht')
      exact (hnw (hs t ⟨ht.1.le, ht.2.le⟩)).elim
  have par (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      crossing d (x i) (decide (i % 2 = 1)) := by
    induction i with
    | zero => omega
    | succ i ih =>
      by_cases he : i = 0
      · subst i
        exact first
      · rw [← parity_succ i]
        exact next i (by omega) (by omega) (ih (by omega) (by omega))
  have hodd : n % 2 = 1 := by
    have he := side_sign_unique (par n hn le_rfl).2.1 last.2.1
    exact of_decide_eq_true he
  have cap : n ≤ {t | d t = 0}.ncard := by
    change hC.toFinset.card ≤ _
    rw [← Set.ncard_eq_toFinset_card C hC]
    exact Set.ncard_le_ncard hsub hfin
  refine ⟨n, x, xs, hodd, cap, par, cover, ?_, left_sign, right_sign⟩
  intro i hi hin
  rw [← parity_compl i]
  have h := par i hi hin.le
  exact gap_sign hd hfin h.2.2 h.1 (par (i+1) (by omega) hin).1 (no_gap i hi hin)

private theorem mem_rank_list {i n : ℕ} : i ∈ List.range' 1 n ↔ i ∈ Icc 1 n := by
  simp only [List.mem_range', one_mul, mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · rintro ⟨hi, hin⟩
    exact ⟨i - 1, by omega, by omega⟩

private theorem index_of_inverse {n : ℕ} {p : ℕ → ℕ} (inj : InjOn p (Icc 1 n))
    {i j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (hp : p j = i) :
    ((List.range' 1 n).map p).idxOf i + 1 = j := by
  let w := (List.range' 1 n).map p
  have hnd : w.Nodup := List.Nodup.map_on
    (fun _ hu _ hv he => inj (mem_rank_list.mp hu) (mem_rank_list.mp hv) he)
    (List.nodup_range' _)
  have hl : j - 1 < w.length := by simpa [w] using (show j - 1 < n by omega)
  have hval : w[j - 1] = i := by
    simp only [w, List.getElem_map, List.getElem_range'_1]
    rw [show 1 + (j - 1) = j by omega, hp]
  have he : w.idxOf w[j - 1] = j - 1 := hnd.idxOf_getElem (j - 1) hl
  rw [hval] at he
  change w.idxOf i + 1 = j
  omega

end OMA.Mo200568Crossings

open Set OMA.Mo200568Crossings

theorem result : OMA.R_mo_200568_R1.H1 := by
  classical
  intro f g cf cg mf mg comm hfin
  -- Projection onto the interval gives the outer displacement signs, including at endpoint crossings.
  let J := Icc (0 : ℝ) 1
  let project : ℝ → J := projIcc 0 1 zero_le_one
  let F (t : ℝ) := f (project t)
  let G (t : ℝ) := g (project t)
  have cF : Continuous F :=
    (continuousOn_iff_continuous_domRestrict.mp cf).comp continuous_projIcc
  have cG : Continuous G :=
    (continuousOn_iff_continuous_domRestrict.mp cg).comp continuous_projIcc
  have mF (t : ℝ) : F t ∈ J := mf (project t).property
  have mG (t : ℝ) : G t ∈ J := mg (project t).property
  have proj_eq {t : ℝ} (ht : t ∈ J) : (project t : ℝ) = t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  have eqF {t : ℝ} (ht : t ∈ J) : F t = f t := congrArg f (proj_eq ht)
  have eqG {t : ℝ} (ht : t ∈ J) : G t = g t := congrArg g (proj_eq ht)
  have hcomm : G ∘ F = F ∘ G := by
    funext t
    change G (F t) = F (G t)
    rw [eqG (mF t), eqF (mG t)]
    exact (comm _ (project t).property).symm
  let d := disp (F ∘ G)
  have hd : Continuous d := (cF.comp cG).sub continuous_id
  have hdisp {t : ℝ} (ht : t ∈ J) : d t = f (g t) - t := by
    change F (G t) - t = f (g t) - t
    rw [eqF (mG t), eqG ht]
  have hunit (t : ℝ) (ht : d t = 0) : t ∈ J := by
    have he : F (G t) = t := sub_eq_zero.mp ht
    rw [← he]
    exact mF _
  have hZ : {t | d t = 0} = OMA.S_mo_200568.fixComp f g := by
    ext t
    change d t = 0 ↔ t ∈ J ∧ f (g t) = t
    constructor
    · intro hz
      have hu := hunit t hz
      exact ⟨hu, sub_eq_zero.mp ((hdisp hu).symm.trans hz)⟩
    · rintro ⟨hu, hz⟩
      exact (hdisp hu).trans (sub_eq_zero.mpr hz)
  have hfZ : {t | d t = 0}.Finite := hZ.symm ▸ hfin
  have hl (t : ℝ) (ht : t < 0) : 0 < d t := sub_pos.mpr (ht.trans_le (mF (G t)).1)
  have hr (t : ℝ) (ht : 1 < t) : d t < 0 := sub_neg.mpr ((mF (G t)).2.trans_lt ht)
  obtain ⟨n, x, xs, odd, cap, crosses, cover, signs, left, right⟩ :=
    ordered_crossings hd hfZ hunit hl hr
  have unit (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : x i ∈ J :=
    hunit _ (crosses i hi hin).1
  have fixed (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : F (G (x i)) = x i :=
    sub_eq_zero.mp (crosses i hi hin).1
  have fixed' (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : G (F (x i)) = x i := by
    change (G ∘ F) (x i) = x i
    rw [hcomm]
    exact fixed i hi hin
  let rank (t : ℝ) : ℕ := if h : ∃ b, crossing d t b then (cover t h).choose else 0
  have rank_spec (t : ℝ) (ht : ∃ b, crossing d t b) :
      1 ≤ rank t ∧ rank t ≤ n ∧ x (rank t) = t := by
    rw [show rank t = (cover t ht).choose from dif_pos ht]
    exact (cover t ht).choose_spec
  let p (i : ℕ) := rank (F (x i))
  let q (i : ℕ) := rank (G (x i))
  have crossF (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      crossing d (F (x i)) (decide (i % 2 = 1)) :=
    crossing_maps cF cG hcomm hfZ (crosses i hi hin)
  have crossG (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      crossing d (G (x i)) (decide (i % 2 = 1)) := by
    have he : disp (G ∘ F) = d := congrArg disp hcomm
    have hz : {t | disp (G ∘ F) t = 0}.Finite := by rw [he]; exact hfZ
    have hc : crossing (disp (G ∘ F)) (x i) (decide (i % 2 = 1)) := by
      rw [he]
      exact crosses i hi hin
    rw [← he]
    exact crossing_maps cG cF hcomm.symm hz hc
  have pdata (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      1 ≤ p i ∧ p i ≤ n ∧ x (p i) = F (x i) :=
    rank_spec _ ⟨_, crossF i hi hin⟩
  have qdata (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      1 ≤ q i ∧ q i ≤ n ∧ x (q i) = G (x i) :=
    rank_spec _ ⟨_, crossG i hi hin⟩
  have inj : InjOn p (Icc 1 n) := by
    intro i hi j hj hp
    apply xs.injective
    rw [← fixed' i hi.1 hi.2, ← fixed' j hj.1 hj.2,
      ← (pdata i hi.1 hi.2).2.2, ← (pdata j hj.1 hj.2).2.2, hp]
  have inverse (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) :
      ((List.range' 1 n).map p).idxOf i + 1 = q i := by
    obtain ⟨hql, hqu, hqx⟩ := qdata i hi hin
    apply index_of_inverse inj hql hqu
    apply xs.injective
    rw [(pdata (q i) hql hqu).2.2, hqx, fixed i hi hin]
  have parity (i : ℕ) (hi : 1 ≤ i) (hin : i ≤ n) : p i % 2 = i % 2 := by
    obtain ⟨hpl, hpu, hpx⟩ := pdata i hi hin
    have h := crossF i hi hin
    rw [← hpx] at h
    have he := side_sign_unique h.2.1 (crosses (p i) hpl hpu).2.1
    by_cases ho : i % 2 = 1 <;> by_cases hp : p i % 2 = 1 <;>
      simp [ho, hp] at he <;> omega
  have between (i j : ℕ) (hi : 1 ≤ i) (hin : i < n) (hj : 1 ≤ j) (hjn : j ≤ n)
      (hlow : min (p i) (p (i+1)) < p j) (hhigh : p j < max (p i) (p (i+1))) :
      if i % 2 = 0 then i+1 < j else j < i := by
    have hf₁ := (pdata i hi hin.le).2.2
    have hf₂ := (pdata (i+1) (by omega) hin).2.2
    have hmem : x (p j) ∈ uIcc (F (x i)) (F (x (i+1))) := by
      rw [uIcc, ← hf₁, ← hf₂, ← xs.monotone.map_min, ← xs.monotone.map_max]
      exact ⟨(xs hlow).le, (xs hhigh).le⟩
    obtain ⟨t, ht, he⟩ := intermediate_value_uIcc cF.continuousOn hmem
    rw [uIcc_of_le (xs.monotone (by omega : i ≤ i+1))] at ht
    have htj : F (G t) = x j := by
      change (F ∘ G) t = x j
      rw [← hcomm]
      change G (F t) = x j
      rw [he, (pdata j hj hjn).2.2, fixed' j hj hjn]
    have hne : j ≠ i ∧ j ≠ i+1 := by
      rcases le_total (p i) (p (i+1)) with hh | hh
      · simp only [min_eq_left hh, max_eq_right hh] at hlow hhigh
        exact ⟨fun h => hlow.ne' (congrArg p h), fun h => hhigh.ne (congrArg p h)⟩
      · simp only [min_eq_right hh, max_eq_left hh] at hlow hhigh
        exact ⟨fun h => hhigh.ne (congrArg p h), fun h => hlow.ne' (congrArg p h)⟩
    have hs := signs i hi hin t ht
    change weakSign _ (F (G t) - t) at hs
    rw [htj] at hs
    by_cases hm : i % 2 = 0
    · rw [if_pos hm]
      have htx : t ≤ x j := sub_nonneg.mp (by simpa [weakSign, hm] using hs)
      have := xs.le_iff_le.mp (ht.1.trans htx)
      omega
    · rw [if_neg hm]
      have htx : x j ≤ t := sub_nonpos.mp (by simpa [weakSign, hm] using hs)
      have := xs.le_iff_le.mp (htx.trans ht.2)
      omega
  let m := n / 2
  have hn : 2 * m + 1 = n := by dsimp [m]; omega
  refine ⟨m, x, p, ?_⟩
  dsimp only
  rw [hn]
  refine ⟨xs, hZ ▸ cap, inj, ?_, ?_, ?_, ?_, between⟩
  · intro i hi hin
    have hu := unit i hi hin
    obtain ⟨hpl, hpu, hpx⟩ := pdata i hi hin
    refine ⟨hu, hpl, hpu, parity i hi hin, (eqF hu).symm.trans hpx.symm, ?_, ?_⟩
    · rw [inverse i hi hin]
      exact (eqG hu).symm.trans (qdata i hi hin).2.2.symm
    · exact sub_eq_zero.mp ((hdisp hu).symm.trans (crosses i hi hin).1)
  · intro i hi hin t ht
    have hu : t ∈ J := ⟨(unit i hi hin.le).1.trans ht.1,
      ht.2.trans (unit (i+1) (by omega) hin).2⟩
    have hs := signs i hi hin t ht
    rw [hdisp hu] at hs
    by_cases he : i % 2 = 0
    · exact if_pos he ▸ sub_nonneg.mp (by simpa [weakSign, he] using hs)
    · exact if_neg he ▸ sub_nonpos.mp (by simpa [weakSign, he] using hs)
  · intro t ht
    have hu : t ∈ J := ⟨ht.1, ht.2.trans (unit 1 le_rfl (by omega)).2⟩
    exact sub_nonneg.mp ((hdisp hu) ▸ left t ht.2)
  · intro t ht
    have hu : t ∈ J := ⟨(unit n (by omega) le_rfl).1.trans ht.1, ht.2⟩
    exact sub_nonpos.mp ((hdisp hu) ▸ right t ht.1)

end Child0

-- Adapted from proofs/mo-200568.R1.H2.lean.
namespace Child1

/-!
# Five crossing points for two commuting interval maps

Jeff Norden's question: https://mathoverflow.net/questions/200568
W. M. Boyce, Houston J. Math. 7 (1981), for the background on crossing points
and permutations: https://oeis.org/A001181/a001181_4.pdf

This proves the five-crossing case of @UlteriorAI's reduction (#126548).
The factor exchange and gap constraints were discussed by @para1lel and
@ordinarybob (H2 notes 2339985, 2409024, 2409785). Credit also to @asieke for
the gap-extrema approach (root note 2402421; see #261682 and the attribution
in @vavo's separate nine-crossing submission #295212).

Normalize to the word [3, 4, 5, 2, 1]. The main quantities are the maximum A
of f on the second gap and the minimum B of g on the third. Each is attained
both through an outer region and via an end gap. These two ways of reaching
the extrema force an overshoot in the region beyond the last crossing.
We use only the weak displacement signs, so extra touching points cause
no problem. Neither the finiteness nor the cardinality bound is needed here.
-/

namespace FiveCrossings

open Set

section

variable {f : ℝ → ℝ} {a b z : ℝ}

/-- Use the interval in either orientation, with continuity restricted to the domain. -/
theorem hit (hf : ContinuousOn f (Icc 0 1)) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hz : f a ≤ z ∧ z ≤ f b ∨ f b ≤ z ∧ z ≤ f a) :
    ∃ t ∈ Icc a b, f t = z := by
  have hc := hf.mono (Icc_subset_Icc ha hb)
  rcases hz with h | h
  · exact intermediate_value_Icc hab hc h
  · exact intermediate_value_Icc' hab hc h

/-- A value excluded in the interior is a barrier, even with equality at an endpoint. -/
theorem below (hf : ContinuousOn f (Icc 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hu : ∀ t ∈ Ioo a b, f t ≠ z) (hs : f a < z ∨ f b < z) :
    ∀ t ∈ Icc a b, f t ≤ z := by
  rintro t ⟨l, r⟩
  by_contra! h
  rcases hs with H | H
  · obtain ⟨v, ⟨i, j⟩, hv⟩ := hit hf ha l (r.trans hb) (Or.inl ⟨H.le, h.le⟩)
    exact hu v ⟨lt_of_le_of_ne i (by rintro rfl; exact H.ne hv),
      lt_of_lt_of_le (lt_of_le_of_ne j (by rintro rfl; exact h.ne' hv)) r⟩ hv
  · obtain ⟨v, ⟨i, j⟩, hv⟩ := hit hf (ha.trans l) r hb (Or.inr ⟨H.le, h.le⟩)
    exact hu v ⟨lt_of_le_of_lt l (lt_of_le_of_ne i (by rintro rfl; exact h.ne' hv)),
      lt_of_le_of_ne j (by rintro rfl; exact H.ne hv)⟩ hv

theorem above (hf : ContinuousOn f (Icc 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hu : ∀ t ∈ Ioo a b, f t ≠ z) (hs : z < f a ∨ z < f b) :
    ∀ t ∈ Icc a b, z ≤ f t := by
  have H : ∀ t ∈ Ioo a b, (-f) t ≠ -z := by
    intro t ht h
    exact hu t ht (neg_injective h)
  have S : (-f) a < -z ∨ (-f) b < -z :=
    hs.imp (fun h => neg_lt_neg h) (fun h => neg_lt_neg h)
  exact fun t ht => neg_le_neg_iff.mp (below hf.neg ha hb H S t ht)

end

section

/-- Normalize the first permutation, exchanging the maps if necessary. -/
structure Frame (f g : ℝ → ℝ) (a b c d e : ℝ) : Prop where
  cf : ContinuousOn f (Icc 0 1)
  cg : ContinuousOn g (Icc 0 1)
  mf : MapsTo f (Icc 0 1) (Icc 0 1)
  mg : MapsTo g (Icc 0 1) (Icc 0 1)
  comm : ∀ t ∈ Icc (0:ℝ) 1, f (g t) = g (f t)
  ha : 0 ≤ a
  ab : a < b
  bc : b < c
  cd : c < d
  de : d < e
  he : e ≤ 1
  fa : f a = c
  fb : f b = d
  fc : f c = e
  fd : f d = b
  fe : f e = a
  ga : g a = e
  gb : g b = d
  gc : g c = a
  gd : g d = b
  ge : g e = c
  s0 : ∀ t ∈ Icc 0 a, t ≤ f (g t)
  s1 : ∀ t ∈ Icc a b, f (g t) ≤ t
  s2 : ∀ t ∈ Icc b c, t ≤ f (g t)
  s3 : ∀ t ∈ Icc c d, f (g t) ≤ t
  s4 : ∀ t ∈ Icc d e, t ≤ f (g t)
  s5 : ∀ t ∈ Icc e 1, f (g t) ≤ t

variable {f g : ℝ → ℝ} {a b c d e : ℝ}

/-- The four gaps are I = [a, b], J = [b, c], K = [c, d], L = [d, e].
The sign in each gap forbids either factor from attaining a particular marked point
in its interior: for instance, hitting d in I would give b ≤ t < b. -/
theorem bands (h : Frame f g a b c d e) :
    MapsTo f (Icc a b) (Icc b d) ∧
    (∀ t ∈ Icc a b, d ≤ g t) ∧
    (∀ t ∈ Icc b c, d ≤ f t) ∧
    (∀ t ∈ Icc c d, g t ≤ b) ∧
    (∀ t ∈ Icc d e, f t ≤ b) ∧
    MapsTo g (Icc d e) (Icc b d) := by
  have ha := h.ha
  have hb := ha.trans h.ab.le
  have hc := hb.trans h.bc.le
  have hd := hc.trans h.cd.le
  have e1 := h.he
  have d1 := h.de.le.trans e1
  have c1 := h.cd.le.trans d1
  have b1 := h.bc.le.trans c1
  have bd := h.bc.trans h.cd
  have I : ∀ t ∈ Ioo a b, f (g t) < b := fun t ht =>
    (h.s1 t (Ioo_subset_Icc_self ht)).trans_lt ht.2
  have I' : ∀ t ∈ Ioo a b, g (f t) < b := by
    intro t ht
    rw [← h.comm t ⟨ha.trans ht.1.le, ht.2.le.trans b1⟩]
    exact I t ht
  have L : ∀ t ∈ Ioo d e, d < f (g t) := fun t ht =>
    ht.1.trans_le (h.s4 t (Ioo_subset_Icc_self ht))
  have L' : ∀ t ∈ Ioo d e, d < g (f t) := by
    intro t ht
    rw [← h.comm t ⟨hd.trans ht.1.le, ht.2.le.trans e1⟩]
    exact L t ht
  refine ⟨fun t ht => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, fun t ht => ⟨?_, ?_⟩⟩
  · refine above h.cf ha b1 ?_ (Or.inl (h.fa.symm ▸ h.bc)) t ht
    intro x hx H
    have hh := I' x hx
    rw [H, h.gb] at hh
    exact bd.asymm hh
  · refine below h.cf ha b1 ?_ (Or.inl (h.fa.symm ▸ h.cd)) t ht
    intro x hx H
    have hh := I' x hx
    rw [H, h.gd] at hh
    exact hh.false
  · refine above h.cg ha b1 ?_ (Or.inl (h.ga.symm ▸ h.de))
    intro x hx H
    have hh := I x hx
    rw [H, h.fd] at hh
    exact hh.false
  · refine above h.cf hb c1 ?_ (Or.inr (h.fc.symm ▸ h.de))
    intro x hx H
    have hh := h.s2 x (Ioo_subset_Icc_self hx)
    rw [h.comm x ⟨hb.trans hx.1.le, hx.2.le.trans c1⟩, H, h.gd] at hh
    exact hx.1.not_ge hh
  · refine below h.cg hc d1 ?_ (Or.inl (h.gc.symm ▸ h.ab))
    intro x hx H
    have hh := h.s3 x (Ioo_subset_Icc_self hx)
    rw [H, h.fb] at hh
    exact hx.2.not_ge hh
  · refine below h.cf hd e1 ?_ (Or.inr (h.fe.symm ▸ h.ab))
    intro x hx H
    have hh := L' x hx
    rw [H, h.gb] at hh
    exact hh.false
  · refine above h.cg hd e1 ?_ (Or.inr (h.ge.symm ▸ h.bc)) t ht
    intro x hx H
    have hh := L x hx
    rw [H, h.fb] at hh
    exact hh.false
  · refine below h.cg hd e1 ?_ (Or.inr (h.ge.symm ▸ h.cd)) t ht
    intro x hx H
    have hh := L x hx
    rw [H, h.fd] at hh
    exact bd.asymm hh

end

section

variable {f g : ℝ → ℝ} {a b c d e A B : ℝ}

/-- A = max f(J), B = min g(K). -/
structure Extremes (f g : ℝ → ℝ) (b c d A B : ℝ) : Prop where
  top : ∃ t ∈ Icc b c, f t = A
  bot : ∃ t ∈ Icc c d, g t = B
  up : ∀ t ∈ Icc b c, f t ≤ A
  lo : ∀ t ∈ Icc c d, B ≤ g t

theorem extrema (h : Frame f g a b c d e) : ∃ A B, Extremes f g b c d A B := by
  have hb := h.ha.trans h.ab.le
  have d1 := h.de.le.trans h.he
  obtain ⟨u, hu, H⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h.bc.le)
    (h.cf.mono (Icc_subset_Icc hb (h.cd.le.trans d1)))
  obtain ⟨v, hv, G⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h.cd.le)
    (h.cg.mono (Icc_subset_Icc (hb.trans h.bc.le) d1))
  exact ⟨f u, g v, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, fun _ ht => H ht, fun _ ht => G ht⟩

theorem limits (h : Frame f g a b c d e) (s : Extremes f g b c d A B) :
    0 ≤ B ∧ B ≤ a ∧ e ≤ A ∧ A ≤ 1 := by
  have hb := h.ha.trans h.ab.le
  have d1 := h.de.le.trans h.he
  obtain ⟨u, ⟨l, r⟩, hu⟩ := s.top
  obtain ⟨v, ⟨i, j⟩, hv⟩ := s.bot
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hv]
    exact (h.mg ⟨(hb.trans h.bc.le).trans i, j.trans d1⟩).1
  · rw [← h.gc]
    exact s.lo c (left_mem_Icc.mpr h.cd.le)
  · rw [← h.fc]
    exact s.up c (right_mem_Icc.mpr h.bc.le)
  · rw [← hu]
    exact (h.mf ⟨hb.trans l, (r.trans h.cd.le).trans d1⟩).2

/-- Pull the extrema through the two middle gaps using commutation. The preimages
of A under g and of B under f thus produced are in the two *outer* regions. -/
theorem outer (h : Frame f g a b c d e) (s : Extremes f g b c d A B) :
    (∃ p ∈ Ioc e A, g p = A) ∧ (∃ q ∈ Ico B a, f q = B) := by
  obtain ⟨fi, _, fj, gk, _, gl⟩ := bands h
  obtain ⟨_, ba, ea, _⟩ := limits h s
  have hb := h.ha.trans h.ab.le
  have hc := hb.trans h.bc.le
  have d1 := h.de.le.trans h.he
  have c1 := h.cd.le.trans d1
  constructor
  · obtain ⟨u, ⟨bl, br⟩, hu⟩ := s.top
    obtain ⟨y, hy, hyu⟩ := hit (z := u) h.cg hb h.bc.le c1
      (Or.inr (by rw [h.gc, h.gb]; exact ⟨h.ab.le.trans bl, br.trans h.cd.le⟩))
    have H : g (f y) = A := by
      rw [← h.comm y ⟨hb.trans hy.1, hy.2.trans c1⟩, hyu, hu]
    refine ⟨f y, ⟨?_, s.up y hy⟩, H⟩
    by_contra! hle
    have hgd := (gl ⟨fj y hy, hle⟩).2
    rw [H] at hgd
    exact h.de.not_ge (ea.trans hgd)
  · obtain ⟨v, ⟨cl, cr⟩, hv⟩ := s.bot
    obtain ⟨y, hy, hyv⟩ := hit (z := v) h.cf hc h.cd.le d1
      (Or.inr (by rw [h.fd, h.fc]; exact ⟨h.bc.le.trans cl, cr.trans h.de.le⟩))
    have H : f (g y) = B := by
      rw [h.comm y ⟨hc.trans hy.1, hy.2.trans d1⟩, hyv, hv]
    refine ⟨g y, ⟨s.lo y hy, ?_⟩, H⟩
    by_contra! hle
    have hfb := (fi ⟨hle, gk y hy⟩).1
    rw [H] at hfb
    exact h.ab.not_ge (hfb.trans ba)

/-- Overshooting on either middle gap would let us hit one of the outer
preimages from the previous lemma, contradicting the sign on that gap. -/
theorem middle (h : Frame f g a b c d e) (s : Extremes f g b c d A B) :
    (∀ t ∈ Icc b d, B ≤ g t) ∧ (∀ t ∈ Icc b d, f t ≤ A) := by
  obtain ⟨_, ba, ea, _⟩ := limits h s
  obtain ⟨⟨p, ⟨ep, pa⟩, gp⟩, ⟨q, ⟨bq, qa⟩, fq⟩⟩ := outer h s
  have hb := h.ha.trans h.ab.le
  have hc := hb.trans h.bc.le
  have d1 := h.de.le.trans h.he
  have c1 := h.cd.le.trans d1
  have bd := h.bc.trans h.cd
  constructor
  · rintro t ⟨l, r⟩
    rcases le_total t c with tc | ct
    · by_contra! H
      obtain ⟨x, ⟨i, j⟩, gx⟩ := hit (z := q) h.cg hb l (tc.trans c1)
        (Or.inr ⟨H.le.trans bq, by rw [h.gb]; exact (qa.trans (h.ab.trans bd)).le⟩)
      have S := h.s2 x ⟨i, j.trans tc⟩
      rw [gx, fq] at S
      exact h.ab.not_ge ((i.trans S).trans ba)
    · exact s.lo t ⟨ct, r⟩
  · rintro t ⟨l, r⟩
    rcases le_total t c with tc | ct
    · exact s.up t ⟨l, tc⟩
    · by_contra! H
      obtain ⟨x, ⟨i, j⟩, fx⟩ := hit (z := p) h.cf (hc.trans ct) r d1
        (Or.inr ⟨by rw [h.fd]; exact (bd.trans (h.de.trans ep)).le, pa.trans H.le⟩)
      have S := h.s3 x ⟨ct.trans i, j⟩
      rw [h.comm x ⟨(hc.trans ct).trans i, j.trans d1⟩, fx, gp] at S
      exact h.de.not_ge ((ea.trans S).trans j)

end

section

variable {f g : ℝ → ℝ} {a b c d e A B : ℝ}

/-- The composite must send the two end gaps back into the indicated ranges.
These also bound g(I) and f(L), since f(L) covers I and g(I) covers L. -/
structure Ranges (f g : ℝ → ℝ) (a b d e A B : ℝ) : Prop where
  fg : MapsTo f (g '' Icc a b) (Icc B b)
  gf : MapsTo g (f '' Icc d e) (Icc d A)
  gI : MapsTo g (Icc a b) (Icc d A)
  fL : MapsTo f (Icc d e) (Icc B b)

theorem ranges (h : Frame f g a b c d e) (s : Extremes f g b c d A B) :
    Ranges f g a b d e A B := by
  obtain ⟨fi, _, _, _, _, gl⟩ := bands h
  obtain ⟨gg, ff⟩ := middle h s
  have hd := ((h.ha.trans h.ab.le).trans h.bc.le).trans h.cd.le
  have b1 := h.bc.le.trans (h.cd.le.trans (h.de.le.trans h.he))
  have FG : MapsTo f (g '' Icc a b) (Icc B b) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, (h.s1 x hx).trans hx.2⟩
    rw [h.comm x ⟨h.ha.trans hx.1, hx.2.trans b1⟩]
    exact gg _ (fi hx)
  have GF : MapsTo g (f '' Icc d e) (Icc d A) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← h.comm x ⟨hd.trans hx.1, hx.2.trans h.he⟩]
    exact ⟨hx.1.trans (h.s4 x hx), ff _ (gl hx)⟩
  refine ⟨FG, GF, ?_, ?_⟩
  · intro t ht
    apply GF
    exact hit (z := t) h.cf hd h.de.le h.he (Or.inr (by rw [h.fe, h.fd]; exact ht))
  · intro t ht
    apply FG
    exact hit (z := t) h.cg h.ha h.ab.le b1 (Or.inr (by rw [h.gb, h.ga]; exact ht))

/-- A and B can also be reached via the end gaps: hit a minimizing or maximizing
argument by the inside factor, then commute. -/
theorem reach (h : Frame f g a b c d e) (s : Extremes f g b c d A B) :
    (∃ z ∈ g '' Icc a b, f z = B) ∧ (∃ w ∈ f '' Icc d e, g w = A) := by
  have hd := ((h.ha.trans h.ab.le).trans h.bc.le).trans h.cd.le
  have b1 := h.bc.le.trans (h.cd.le.trans (h.de.le.trans h.he))
  constructor
  · obtain ⟨v, hv, gv⟩ := s.bot
    obtain ⟨i, hi, fi⟩ := hit (z := v) h.cf h.ha h.ab.le b1
      (Or.inl (by rw [h.fa, h.fb]; exact hv))
    refine ⟨g i, ⟨i, hi, rfl⟩, ?_⟩
    rw [h.comm i ⟨h.ha.trans hi.1, hi.2.trans b1⟩, fi, gv]
  · obtain ⟨u, hu, fu⟩ := s.top
    obtain ⟨j, hj, gj⟩ := hit (z := u) h.cg hd h.de.le h.he
      (Or.inl (by rw [h.gd, h.ge]; exact hu))
    refine ⟨f j, ⟨j, hj, rfl⟩, ?_⟩
    rw [← h.comm j ⟨hd.trans hj.1, hj.2.trans h.he⟩, gj, fu]

/-- In the absence of a common fixed point, neither extremum can be attained by
the same map in the corresponding outer band. The weak signs are enough:
any surviving case of equality would force an actual common fixed point. -/
theorem avoid (h : Frame f g a b c d e) (s : Extremes f g b c d A B)
    (none : ¬ ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t) :
    (∀ u ∈ Icc B b, g u ≠ B) ∧ (∀ u ∈ Icc d A, f u ≠ A) := by
  obtain ⟨_, gi, _, _, fl, _⟩ := bands h
  obtain ⟨ob, ba, ea, a1⟩ := limits h s
  obtain ⟨⟨p, ⟨ep, pa⟩, gp⟩, ⟨q, ⟨bq, qa⟩, fq⟩⟩ := outer h s
  have bd := h.bc.trans h.cd
  have ae := h.ab.trans (bd.trans h.de)
  have a1' := ae.le.trans h.he
  have oe := h.ha.trans ae.le
  constructor
  · rintro u ⟨bu, ub⟩ gu
    have ua : u < a := by
      by_contra! H
      have hh := gi u ⟨H, ub⟩
      rw [gu] at hh
      exact (h.ab.trans bd).not_ge (hh.trans ba)
    obtain ⟨v, ⟨i, j⟩, gv⟩ := hit (z := q) h.cg (ob.trans bu) ua.le a1'
      (Or.inl (by rw [gu, h.ga]; exact ⟨bq, (qa.trans ae).le⟩))
    have S := h.s0 v ⟨(ob.trans bu).trans i, j⟩
    rw [gv, fq] at S
    have uv := i.antisymm (S.trans bu)
    subst v
    have V := bu.antisymm S
    subst u
    refine none ⟨B, ⟨ob, ba.trans a1'⟩, ?_, gu⟩
    rw [gu] at gv
    exact gv.symm ▸ fq
  · rintro u ⟨du, ua⟩ fu
    have eu : e < u := by
      by_contra! H
      have hh := fl u ⟨du, H⟩
      rw [fu] at hh
      exact (bd.trans h.de).not_ge (ea.trans hh)
    obtain ⟨v, ⟨i, j⟩, fv⟩ := hit (z := p) h.cf oe eu.le (ua.trans a1)
      (Or.inl (by rw [h.fe, fu]; exact ⟨(ae.trans ep).le, pa⟩))
    have S := h.s5 v ⟨i, j.trans (ua.trans a1)⟩
    rw [h.comm v ⟨oe.trans i, j.trans (ua.trans a1)⟩, fv, gp] at S
    have vu := j.antisymm (ua.trans S)
    subst v
    have V := ua.antisymm S
    subst u
    refine none ⟨A, ⟨oe.trans ea, a1⟩, fu, ?_⟩
    rw [fu] at fv
    exact fv.symm ▸ gp

end

section

variable {f g : ℝ → ℝ} {a b c d e A B : ℝ}

/-- If g(I) reaches A, it covers [d, A]. Then g([e, p]) covers the point z from
`reach`. At its preimage r we have f(g(r)) = B, yet f(r) lies in [B, b],
where g is forbidden to attain B. The other exclusion is dual. -/
theorem narrow (h : Frame f g a b c d e) (s : Extremes f g b c d A B)
    (none : ¬ ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t) :
    A ∉ g '' Icc a b ∧ B ∉ f '' Icc d e := by
  obtain ⟨ob, _, _, a1⟩ := limits h s
  obtain ⟨⟨p, ⟨ep, pa⟩, gp⟩, ⟨q, ⟨bq, qa⟩, fq⟩⟩ := outer h s
  obtain ⟨⟨z, zi, fz⟩, ⟨w, wl, gw⟩⟩ := reach h s
  have R := ranges h s
  have Z := R.gI.image_subset zi
  have W := R.fL.image_subset wl
  obtain ⟨G, F⟩ := avoid h s none
  have hd := ((h.ha.trans h.ab.le).trans h.bc.le).trans h.cd.le
  have oe := hd.trans h.de.le
  have b1 := h.bc.le.trans (h.cd.le.trans (h.de.le.trans h.he))
  have a1' := h.ab.le.trans b1
  constructor
  · rintro ⟨x, ⟨l, u⟩, gx⟩
    obtain ⟨r, ⟨i, j⟩, gr⟩ := hit (z := z) h.cg oe ep.le (pa.trans a1)
      (Or.inl (by rw [h.ge, gp]; exact ⟨h.cd.le.trans Z.1, Z.2⟩))
    have rg : r ∈ g '' Icc a b := by
      obtain ⟨t, ⟨k, m⟩, gt⟩ := hit (z := r) h.cg (h.ha.trans l) u b1
        (Or.inr (by rw [h.gb, gx]; exact ⟨h.de.le.trans i, j.trans pa⟩))
      exact ⟨t, ⟨l.trans k, m⟩, gt⟩
    apply G _ (R.fg rg)
    rw [← h.comm r ⟨oe.trans i, (j.trans pa).trans a1⟩, gr, fz]
  · rintro ⟨x, ⟨l, u⟩, fx⟩
    obtain ⟨r, ⟨i, j⟩, fr⟩ := hit (z := w) h.cf (ob.trans bq) qa.le a1'
      (Or.inl (by rw [fq, h.fa]; exact ⟨W.1, W.2.trans h.bc.le⟩))
    have rf : r ∈ f '' Icc d e := by
      obtain ⟨t, ⟨k, m⟩, ft⟩ := hit (z := r) h.cf hd l (u.trans h.he)
        (Or.inr (by rw [fx, h.fd]; exact ⟨bq.trans i, j.trans h.ab.le⟩))
      exact ⟨t, ⟨k, m.trans u⟩, ft⟩
    apply F _ (R.gf rf)
    rw [h.comm r ⟨(ob.trans bq).trans i, j.trans a1'⟩, fr, gw]

/-- Now z lies strictly beyond e but below A, and B < w < a.
Between e and z, the composite must therefore attain A too early. -/
theorem common (h : Frame f g a b c d e) :
    ∃ t ∈ Icc (0:ℝ) 1, f t = t ∧ g t = t := by
  by_contra none
  obtain ⟨A, B, s⟩ := extrema h
  obtain ⟨ag, bf⟩ := narrow h s none
  obtain ⟨⟨z, zi, fz⟩, ⟨w, wl, gw⟩⟩ := reach h s
  have R := ranges h s
  have Z := R.gI.image_subset zi
  have W := R.fL.image_subset wl
  have za : z < A := lt_of_le_of_ne Z.2 (by rintro rfl; exact ag zi)
  have ez : e < z := by
    by_contra! hze
    exact bf ⟨z, ⟨Z.1, hze⟩, fz⟩
  have wa : w < a := by
    by_contra! haw
    exact ag ⟨w, ⟨haw, W.2⟩, gw⟩
  have oe := h.ha.trans (h.ab.le.trans (h.bc.le.trans (h.cd.le.trans h.de.le)))
  have z1 := Z.2.trans (limits h s).2.2.2
  obtain ⟨x, ⟨i, j⟩, fx⟩ := hit (z := w) h.cf oe ez.le z1
    (Or.inr (by rw [fz, h.fe]; exact ⟨W.1, wa.le⟩))
  have S := h.s5 x ⟨i, j.trans z1⟩
  rw [h.comm x ⟨oe.trans i, j.trans z1⟩, fx, gw] at S
  exact za.not_ge (S.trans j)

end

end FiveCrossings

open FiveCrossings

theorem result : OMA.R_mo_200568_R1.H2 := by
  intro f g cf cg mf mg comm _ _ word hw x hx pts signs s0 s5
  have ab := hx (show 1 < 2 by decide)
  have bc := hx (show 2 < 3 by decide)
  have cd := hx (show 3 < 4 by decide)
  have de := hx (show 4 < 5 by decide)
  obtain ⟨A, fa, ga⟩ := pts 1 (by decide) (by decide)
  obtain ⟨B, fb, gb⟩ := pts 2 (by decide) (by decide)
  obtain ⟨C, fc, gc⟩ := pts 3 (by decide) (by decide)
  obtain ⟨D, fd, gd⟩ := pts 4 (by decide) (by decide)
  obtain ⟨E, fe, ge⟩ := pts 5 (by decide) (by decide)
  have s1 : ∀ t ∈ Set.Icc (x 1) (x 2), f (g t) ≤ t := signs 1 (by decide) (by decide)
  have s2 : ∀ t ∈ Set.Icc (x 2) (x 3), t ≤ f (g t) := signs 2 (by decide) (by decide)
  have s3 : ∀ t ∈ Set.Icc (x 3) (x 4), f (g t) ≤ t := signs 3 (by decide) (by decide)
  have s4 : ∀ t ∈ Set.Icc (x 4) (x 5), t ≤ f (g t) := signs 4 (by decide) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact common (a := x 1) (b := x 2) (c := x 3) (d := x 4) (e := x 5)
      ⟨cf, cg, mf, mg, comm, A.1, ab, bc, cd, de, E.2,
       fa, fb, fc, fd, fe, ga, gb, gc, gd, ge, s0, s1, s2, s3, s4, s5⟩
  · have H : Frame g f (x 1) (x 2) (x 3) (x 4) (x 5) := by
      refine ⟨cg, cf, mg, mf, fun t ht => (comm t ht).symm, A.1, ab, bc, cd, de, E.2,
        ga, gb, gc, gd, ge, fa, fb, fc, fd, fe, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro t ht
        rw [← comm t ⟨ht.1, ht.2.trans A.2⟩]
        exact s0 t ht
      · intro t ht
        rw [← comm t ⟨A.1.trans ht.1, ht.2.trans B.2⟩]
        exact s1 t ht
      · intro t ht
        rw [← comm t ⟨B.1.trans ht.1, ht.2.trans C.2⟩]
        exact s2 t ht
      · intro t ht
        rw [← comm t ⟨C.1.trans ht.1, ht.2.trans D.2⟩]
        exact s3 t ht
      · intro t ht
        rw [← comm t ⟨D.1.trans ht.1, ht.2.trans E.2⟩]
        exact s4 t ht
      · intro t ht
        rw [← comm t ⟨E.1.trans ht.1, ht.2⟩]
        exact s5 t ht
    obtain ⟨t, ht, gt, ft⟩ := common H
    exact ⟨t, ht, ft, gt⟩

end Child1

-- Adapted from proofs/mo-200568.R1.H3.lean.
namespace Child2
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/261682 (proofs/mo-200568.lean, @asieke)
/-!
## Excluding the remaining Baxter permutations

Use the extrema of f, g and their common composition h on each gap.
Commutation gives two more exact image relations per gap. The comparison
proofs below use a simple principle. If z is attained on [a,b] and a chain
of overlapping intervals starting at a avoids z, then b must lie beyond
the chain. There is also the analogous test starting from b.

Of particular interest are the maximum A of f on the gap just left of
the central crossing, and the minimum B of g on the gap just to its right.
These can overshoot even the extreme crossings. We then also consider
the gaps R and L from a crossing to A or B. The signs on these smaller
intervals give bounds involving the extrema themselves.
-/

namespace OMA.Mo200568Bounds

open Set

structure Band (u : ℝ → ℝ) (a b l r : ℝ) : Prop where
  ord : l ≤ r
  image : u '' Icc a b = Icc l r

def Miss (u : ℝ → ℝ) (a b z : ℝ) : Prop := z ∉ u '' Icc a b

variable {u f g : ℝ → ℝ} {a b c d l r z : ℝ}

theorem Miss.join (h : Miss u a b z) (k : Miss u c d z) (hc : c ≤ b) :
    Miss u a d z := by
  rintro ⟨x,hx,ex⟩
  rcases le_total x b with e | e
  · exact h ⟨x,⟨hx.1,e⟩,ex⟩
  · exact k ⟨x,⟨hc.trans e,hx.2⟩,ex⟩

theorem beyond (hit : z ∈ u '' Icc a b) (bad : Miss u c d z) (h : c ≤ a) :
    d < b := by
  obtain ⟨t,ht,et⟩ := hit
  exact lt_of_not_ge fun e => bad ⟨t,⟨h.trans ht.1,ht.2.trans e⟩,et⟩

theorem before (hit : z ∈ u '' Icc a b) (bad : Miss u c d z) (h : b ≤ d) :
    a < c := by
  obtain ⟨t,ht,et⟩ := hit
  exact lt_of_not_ge fun e => bad ⟨t,⟨e.trans ht.1,ht.2.trans h⟩,et⟩

theorem conflict (hit : z ∈ u '' Icc a b) (bad : Miss u c d z) (h : c ≤ a)
    (k : b ≤ d) : False := (beyond hit bad h).not_ge k

namespace Band

theorem point (h : u a = b) : Band u a a b b :=
  ⟨le_rfl, by simp [h]⟩

theorem low (h : Band u a b l r) : l ∈ u '' Icc a b :=
  h.image.symm ▸ left_mem_Icc.mpr h.ord

theorem high (h : Band u a b l r) : r ∈ u '' Icc a b :=
  h.image.symm ▸ right_mem_Icc.mpr h.ord

theorem below (h : Band u a b l r) (e : r < z) : Miss u a b z := by
  unfold Miss
  rw [h.image]
  exact fun hz => e.not_ge hz.2

theorem above (h : Band u a b l r) (e : z < l) : Miss u a b z := by
  unfold Miss
  rw [h.image]
  exact fun hz => e.not_ge hz.1

theorem down (h : Band u a b l r) (sg : ∀ x ∈ Icc a b, u x ≤ x) : r ≤ b := by
  obtain ⟨x,hx,rfl⟩ := h.high
  exact (sg _ hx).trans hx.2

theorem up (h : Band u a b l r) (sg : ∀ x ∈ Icc a b, x ≤ u x) : a ≤ l := by
  obtain ⟨x,hx,rfl⟩ := h.low
  exact hx.1.trans (sg _ hx)

theorem strictDown (h : Band u a b l r) (sg : ∀ x ∈ Icc a b, u x ≤ x)
    (hn : u b ≠ b) : r < b := by
  obtain ⟨x,hx,e⟩ := h.high
  refine (h.down sg).lt_of_ne fun he => hn ?_
  have ex := e.trans he
  have xb := le_antisymm hx.2 (ex ▸ sg _ hx : b ≤ x)
  exact xb ▸ ex

theorem strictUp (h : Band u a b l r) (sg : ∀ x ∈ Icc a b, x ≤ u x)
    (hn : u a ≠ a) : a < l := by
  obtain ⟨x,hx,e⟩ := h.low
  refine (h.up sg).lt_of_ne fun he => hn ?_
  have ex := e.trans he.symm
  have xa := le_antisymm (ex ▸ sg _ hx : x ≤ a) hx.1
  exact xa ▸ ex

theorem of_cont (cf : ContinuousOn u (Icc a b)) (ab : a ≤ b) :
    ∃ l r, Band u a b l r := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab) cf
  obtain ⟨y,hy,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab) cf
  refine ⟨u x,u y,hmin hy,Subset.antisymm ?_ (isPreconnected_Icc.intermediate_value hx hy cf)⟩
  rintro _ ⟨t,ht,rfl⟩
  exact ⟨hmin ht,hmax ht⟩

end Band

structure Frame (f g : ℝ → ℝ) (a b fl fr gl gr hl hr : ℝ) : Prop where
  fI : Band f a b fl fr
  gI : Band g a b gl gr
  hI : Band (f ∘ g) a b hl hr
  fg : Band f gl gr hl hr
  gf : Band g fl fr hl hr

abbrev J := Icc (0 : ℝ) 1

structure Pair (f g : ℝ → ℝ) : Prop where
  cf : ContinuousOn f J
  cg : ContinuousOn g J
  mf : MapsTo f J J
  mg : MapsTo g J J
  comm : ∀ x ∈ J, f (g x) = g (f x)
  apart : ∀ x ∈ J, ¬ (f x = x ∧ g x = x)

theorem Pair.frame (p : Pair f g) (ha : a ∈ J) (hb : b ∈ J) (ab : a ≤ b) :
    ∃ fl fr gl gr hl hr, Frame f g a b fl fr gl gr hl hr := by
  have sub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  obtain ⟨fl,fr,F⟩ := Band.of_cont (p.cf.mono sub) ab
  obtain ⟨gl,gr,G⟩ := Band.of_cont (p.cg.mono sub) ab
  obtain ⟨hl,hr,H⟩ := Band.of_cont ((p.cf.comp p.cg p.mg).mono sub) ab
  refine ⟨fl,fr,gl,gr,hl,hr,F,G,H,⟨H.ord,?_⟩,⟨H.ord,?_⟩⟩
  · rw [← G.image, image_image]
    exact H.image
  · rw [← F.image, image_image, ← H.image]
    exact image_congr fun x hx => (p.comm x (sub hx)).symm

theorem inJ (ha : a ∈ J) (hb : b ∈ J) (hu : MapsTo u J J)
    (hz : z ∈ u '' Icc a b) : z ∈ J :=
  hu.image_subset (image_mono (Icc_subset_Icc ha.1 hb.2) hz)

/-- On a right-hand gap where h is below the diagonal, both factors
cannot go from below the left endpoint all the way to the right endpoint.
Indeed, reaching the outer endpoint by composition must occur there. -/
theorem Pair.right (p : Pair f g) (ha : a ∈ J) (hb : b ∈ J)
    (fa : f a ≤ a) (ga : g a ≤ a) (sg : ∀ x ∈ Icc a b, f (g x) ≤ x)
    (F : Band f a b l r) (G : Band g a b c d) (reach : b ≤ d) : r < b := by
  by_contra! e
  obtain ⟨t,ht,et⟩ := F.high
  obtain ⟨y,hy,ey⟩ := G.high
  have sub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc hy.1
    (p.cg.mono (Icc_subset_Icc ha.1 (sub hy).2))
    (show b ∈ Icc (g a) (g y) from ⟨ga.trans (hy.1.trans hy.2),ey.symm ▸ reach⟩)
  have wb := hw.2.trans hy.2
  obtain ⟨z,hz,ez⟩ := intermediate_value_Icc ht.1
    (p.cf.mono (Icc_subset_Icc ha.1 (sub ht).2))
    (show w ∈ Icc (f a) (f t) from ⟨fa.trans hw.1,et.symm ▸ wb.trans e⟩)
  have hz' : z ∈ Icc a b := ⟨hz.1,hz.2.trans ht.2⟩
  have bz := sg z hz'
  rw [p.comm z (sub hz'),ez,ew] at bz
  have zt := le_antisymm hz.2 (ht.2.trans bz)
  have tb := le_antisymm ht.2 (bz.trans hz.2)
  have fw : f b = w := by rwa [zt,tb] at ez
  have bw : b ≤ w := by rw [← fw, ← tb, et,tb]; exact e
  rw [le_antisymm wb bw] at fw ew
  exact p.apart b hb ⟨fw,ew⟩

theorem Pair.left (p : Pair f g) (ha : a ∈ J) (hb : b ∈ J)
    (fb : b ≤ f b) (gb : b ≤ g b) (sg : ∀ x ∈ Icc a b, x ≤ f (g x))
    (F : Band f a b l r) (G : Band g a b c d) (reach : l ≤ a) : a < c := by
  by_contra! e
  obtain ⟨t,ht,et⟩ := G.low
  obtain ⟨y,hy,ey⟩ := F.low
  have sub : Icc a b ⊆ J := Icc_subset_Icc ha.1 hb.2
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc hy.2
    (p.cf.mono (Icc_subset_Icc (sub hy).1 hb.2))
    (show a ∈ Icc (f y) (f b) from ⟨ey.symm ▸ reach,(hy.1.trans hy.2).trans fb⟩)
  have aw := hy.1.trans hw.1
  obtain ⟨z,hz,ez⟩ := intermediate_value_Icc ht.2
    (p.cg.mono (Icc_subset_Icc (sub ht).1 hb.2))
    (show w ∈ Icc (g t) (g b) from ⟨et.symm ▸ e.trans aw,hw.2.trans gb⟩)
  have za := sg z ⟨ht.1.trans hz.1,hz.2⟩
  rw [ez,ew] at za
  have zt := le_antisymm (za.trans ht.1) hz.1
  have ta := le_antisymm (hz.1.trans za) ht.1
  have gw : g a = w := by rwa [zt,ta] at ez
  have wa : w ≤ a := by rw [← gw, ← ta, et,ta]; exact e
  rw [le_antisymm wa aw] at gw ew
  exact p.apart a ha ⟨ew,gw⟩

open OMA.S_mo_200568

/-- A further composition fixed point would contribute at least two
unmarked points, since g carries the marked set into itself. -/
theorem Pair.onlyNine (p : Pair f g) (finite : (fixComp f g).Finite)
    (ten : (fixComp f g).ncard ≤ 10) {x : ℕ → ℝ} (xs : StrictMono x)
    (fixed : ∀ i ∈ Icc 1 9, x i ∈ fixComp f g)
    (stable : ∀ i ∈ Icc 1 9, g (x i) ∈ x '' Icc 1 9)
    (ha : a ∈ J) (out : a ∉ x '' Icc 1 9) : f (g a) ≠ a := by
  intro e
  have efa := (p.comm a ha).symm.trans e
  have fa : f a ∉ insert a (x '' Icc 1 9) := by
    rintro (h | ⟨i,hi,ei⟩)
    · exact p.apart a ha ⟨h,by rwa [h] at efa⟩
    · have k := stable i hi
      rw [ei,efa] at k
      exact out k
  have sub : insert (f a) (insert a (x '' Icc 1 9)) ⊆ fixComp f g := by
    rintro _ (rfl | rfl | ⟨i,hi,rfl⟩)
    · exact ⟨p.mf ha,congrArg f efa⟩
    · exact ⟨ha,e⟩
    · exact fixed i hi
  have k := (ncard_le_ncard sub finite).trans ten
  rw [ncard_insert_of_notMem fa, ncard_insert_of_notMem out,
    xs.injective.injOn.ncard_image, ncard_Icc_nat] at k
  omega

end OMA.Mo200568Bounds

namespace OMA.Mo200568Bounds

open Set OMA.S_mo_200568

structure Config (n : ℕ) (f g : ℝ → ℝ) (x : ℕ → ℝ) : Prop extends Pair f g where
  xs : StrictMono x
  unit : ∀ i, 1 ≤ i → i ≤ n → x i ∈ J
  sg : ∀ i, 1 ≤ i → i < n → ∀ t ∈ Icc (x i) (x (i+1)),
    if i % 2 = 0 then t ≤ f (g t) else f (g t) ≤ t
  first : ∀ t ∈ Icc 0 (x 1), t ≤ f (g t)
  last : ∀ t ∈ Icc (x n) 1, f (g t) ≤ t
  thin : n = 9 → ∀ a ∈ J, a ∉ x '' Icc 1 9 → f (g a) ≠ a

theorem Config.swap {n f g x} (c : Config n f g x) (pos : 1 ≤ n) : Config n g f x := by
  refine ⟨⟨c.cg,c.cf,c.mg,c.mf,fun t h => (c.comm t h).symm,
    fun t h e => c.apart t h e.symm⟩,c.xs,c.unit,?_,?_,?_,?_⟩
  · intro i hi hin t ht
    have u : t ∈ J := Icc_subset_Icc (c.unit i hi hin.le).1
      (c.unit (i+1) (by omega) hin).2 ht
    rw [← c.comm t u]
    exact c.sg i hi hin t ht
  · intro t ht
    rw [← c.comm t ⟨ht.1,ht.2.trans (c.unit 1 le_rfl pos).2⟩]
    exact c.first t ht
  · intro t ht
    rw [← c.comm t ⟨(c.unit n pos le_rfl).1.trans ht.1,ht.2⟩]
    exact c.last t ht
  · intro hn a ha out
    rw [← c.comm a ha]
    exact c.thin hn a ha out

end OMA.Mo200568Bounds

namespace OMA.Mo200568Bounds

open Set

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem exclude1 {f g x} (c : Config 9 f g x)
    (ef1 : f (x 1) = x 5) (eg1 : g (x 1) = x 7)
    (ef2 : f (x 2) = x 6) (eg2 : g (x 2) = x 8)
    (ef3 : f (x 3) = x 7) (eg3 : g (x 3) = x 9)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 6)
    (ef5 : f (x 5) = x 9) (eg5 : g (x 5) = x 1)
    (ef6 : f (x 6) = x 4) (eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 1) (eg7 : g (x 7) = x 3)
    (ef8 : f (x 8) = x 2) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 3) (eg9 : g (x 9) = x 5) : False := by
  have p := c.toPair
  have xs := c.xs
  have u1 := c.unit 1 (by decide) (by decide)
  have u2 := c.unit 2 (by decide) (by decide)
  have u3 := c.unit 3 (by decide) (by decide)
  have u4 := c.unit 4 (by decide) (by decide)
  have u5 := c.unit 5 (by decide) (by decide)
  have u6 := c.unit 6 (by decide) (by decide)
  have u7 := c.unit 7 (by decide) (by decide)
  have u8 := c.unit 8 (by decide) (by decide)
  have u9 := c.unit 9 (by decide) (by decide)
  obtain ⟨f1,F1,g1,G1,h1,H1,I1⟩ := p.frame u1 u2 (xs.monotone (show 1 ≤ 2 by decide))
  have sg1 : ∀ t ∈ Icc (x 1) (x 2), f (g t) ≤ t := c.sg 1 (by decide) (by decide)
  obtain ⟨f2,F2,g2,G2,h2,H2,I2⟩ := p.frame u2 u3 (xs.monotone (show 2 ≤ 3 by decide))
  have sg2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ f (g t) := c.sg 2 (by decide) (by decide)
  obtain ⟨f3,F3,g3,G3,h3,H3,I3⟩ := p.frame u3 u4 (xs.monotone (show 3 ≤ 4 by decide))
  have sg3 : ∀ t ∈ Icc (x 3) (x 4), f (g t) ≤ t := c.sg 3 (by decide) (by decide)
  obtain ⟨f4,F4,g4,G4,h4,H4,I4⟩ := p.frame u4 u5 (xs.monotone (show 4 ≤ 5 by decide))
  have sg4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ f (g t) := c.sg 4 (by decide) (by decide)
  obtain ⟨f5,F5,g5,G5,h5,H5,I5⟩ := p.frame u5 u6 (xs.monotone (show 5 ≤ 6 by decide))
  have sg5 : ∀ t ∈ Icc (x 5) (x 6), f (g t) ≤ t := c.sg 5 (by decide) (by decide)
  obtain ⟨f6,F6,g6,G6,h6,H6,I6⟩ := p.frame u6 u7 (xs.monotone (show 6 ≤ 7 by decide))
  have sg6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ f (g t) := c.sg 6 (by decide) (by decide)
  obtain ⟨f7,F7,g7,G7,h7,H7,I7⟩ := p.frame u7 u8 (xs.monotone (show 7 ≤ 8 by decide))
  have sg7 : ∀ t ∈ Icc (x 7) (x 8), f (g t) ≤ t := c.sg 7 (by decide) (by decide)
  obtain ⟨f8,F8,g8,G8,h8,H8,I8⟩ := p.frame u8 u9 (xs.monotone (show 8 ≤ 9 by decide))
  have sg8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ f (g t) := c.sg 8 (by decide) (by decide)
  have uA := inJ u4 u5 p.mf I4.fI.high
  have v1 : x 9 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fI.below contra) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  obtain ⟨fR,FR,gR,GR,hR,HR,IR⟩ := p.frame u9 uA v1
  have sgR : ∀ t ∈ Icc (x 9) F4, f (g t) ≤ t := fun t ht => c.last t ⟨ht.1,ht.2.trans uA.2⟩
  have uB := inJ u5 u6 p.mg I5.gI.low
  have v2 : g5 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gI.above contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  obtain ⟨fL,FL,gL,GLeft,hL,HL,IL⟩ := p.frame uB u1 v2
  have sgL : ∀ t ∈ Icc g5 (x 1), t ≤ f (g t) := fun t ht => c.first t ⟨uB.1.trans ht.1,ht.2⟩
  have v3 : x 5 < h6 := lt_of_lt_of_le (xs (show 5 < 6 by decide)) (I6.hI.up sg6)
  have v4 : f6 ≤ x 2 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 1 < 2 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v5 : x 3 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below (lt_trans contra (xs (show 3 < 4 by decide)))) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v6 : x 5 < g2 := lt_of_not_ge fun contra => conflict I2.gI.low (I6.gf.above (lt_of_le_of_lt contra v3)) v4 v5
  have v7 : gR ≤ g2 := le_of_not_gt fun contra => conflict (Band.point eg9).low (IR.gI.above (lt_trans v6 contra)) le_rfl v1
  have v8 : x 1 < h2 := lt_of_lt_of_le (xs (show 1 < 2 by decide)) (I2.hI.up sg2)
  have v9 : g4 ≤ h2 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans v8 contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v10 : f2 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point ef2).low (I2.fI.above contra) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v11 : x 7 ≤ F2 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I2.fI.below contra) (xs.monotone (show 2 ≤ 3 by decide)) le_rfl
  have v12 : g4 ≤ g6 := le_of_not_gt fun contra => conflict I6.gI.low (I2.gf.above (lt_of_lt_of_le contra v9)) v10 v11
  have v13 : f5 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 6 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v14 : x 7 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 7 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v15 : G6 ≤ x 6 := le_of_not_gt fun contra => conflict I6.gI.high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v13 v14
  have v16 : x 6 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v17 : G6 ≤ G4 := le_trans v15 v16
  have v18 : H6 ≤ H4 := le_of_not_gt fun contra => conflict I6.fg.high (I4.fg.below contra) v12 v17
  have v19 : x 8 ≤ H8 := le_trans (I8.hI.up sg8) I8.hI.ord
  have v20 : x 7 < H8 := lt_of_lt_of_le (xs (show 7 < 8 by decide)) v19
  have v21 : x 6 < H8 := lt_trans (xs (show 6 < 7 by decide)) v20
  have v22 : H5 < H8 := lt_of_le_of_lt (I5.hI.down sg5) v21
  have v23 : f5 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v24 : x 5 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 5 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v25 : G4 < H8 := lt_of_not_ge fun contra => conflict I4.gI.high (I5.gf.below (lt_of_lt_of_le v22 contra)) v23 v24
  have v26 : H7 < x 9 := lt_of_le_of_lt (I7.hI.down sg7) (xs (show 8 < 9 by decide))
  have v27 : f7 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I7.fI.above contra) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v28 : x 2 ≤ F7 := le_of_not_gt fun contra => conflict (Band.point ef8).high (I7.fI.below contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v29 : G1 < x 9 := lt_of_not_ge fun contra => conflict I1.gI.high (I7.gf.below (lt_of_lt_of_le v26 contra)) v27 v28
  have v30 : f6 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 1 < 3 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v31 : G1 ≤ H6 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I6.gf.below (lt_trans contra v29)) v30 v5
  have v32 : x 6 ≤ H6 := le_trans (I6.hI.up sg6) I6.hI.ord
  have v33 : x 4 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v34 : x 7 < h8 := lt_of_lt_of_le (xs (show 7 < 8 by decide)) (I8.hI.up sg8)
  have v35 : x 1 ≤ F8 := le_of_not_gt fun contra => conflict (Band.point ef8).high (I8.fI.below (lt_trans contra (xs (show 1 < 2 by decide)))) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v36 : x 1 < f8 := before (Band.point eg1).low (I8.gf.above v34) v35
  have v37 : x 6 < h8 := lt_trans (xs (show 6 < 7 by decide)) v34
  have v38 : f8 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I8.fI.above (lt_trans (xs (show 2 < 4 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v39 : F8 < x 4 := beyond (Band.point eg4).low (I8.gf.above v37) v38
  have v40 : H8 ≤ H6 := le_of_not_gt fun contra => conflict I8.gf.high (Miss.join (Miss.join (I1.gI.below (lt_of_le_of_lt v31 contra)) (I6.gf.below contra) v4) ((Band.point eg4).below (lt_of_le_of_lt v32 contra)) v33) (le_of_lt v36) (le_of_lt v39)
  have v41 : G4 < H6 := lt_of_lt_of_le v25 v40
  have v42 : x 6 < H6 := lt_of_le_of_lt v16 v41
  have v43 : H5 < H6 := lt_of_le_of_lt (I5.hI.down sg5) v42
  have v44 : x 9 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v45 : f4 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v46 : h4 ≤ g8 := le_of_not_gt fun contra => conflict I8.gI.low (I4.gf.above contra) v45 v1
  have v47 : g8 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point eg8).low (I8.gI.above contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v48 : x 4 ≤ G7 := le_of_not_gt fun contra => conflict (Band.point eg8).high (I7.gI.below contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v49 : H3 < x 5 := lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide))
  have v50 : H3 < x 6 := lt_trans v49 (xs (show 5 < 6 by decide))
  have v51 : f3 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above contra) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v52 : x 8 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I3.fI.below contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v53 : G7 < x 6 := lt_of_not_ge fun contra => conflict I7.gI.high (I3.gf.below (lt_of_lt_of_le v50 contra)) v51 v52
  have v54 : x 4 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 4 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v55 : x 6 ≤ H5 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I5.gf.below contra) v23 v54
  have v56 : G7 < H5 := lt_of_lt_of_le v53 v55
  have v57 : x 4 < H5 := lt_of_le_of_lt v48 v56
  have v58 : g8 < H5 := lt_of_le_of_lt v47 v57
  have v59 : H5 ≤ h6 := le_trans (I5.hI.down sg5) (I6.hI.up sg6)
  have v60 : g8 < h6 := lt_of_lt_of_le v58 v59
  have v61 : h4 < h6 := lt_of_le_of_lt v46 v60
  have v62 : f6 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 1 < 4 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v63 : h6 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I6.gf.above contra) v62 v33
  have v64 : h4 < x 6 := lt_of_lt_of_le v61 v63
  have v65 : h4 < G4 := lt_of_lt_of_le v64 v16
  have v66 : x 4 < G4 := lt_of_le_of_lt (I4.hI.up sg4) v65
  have v67 : f5 < G4 := lt_of_le_of_lt v23 v66
  have v68 : H5 < x 7 := lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 7 by decide))
  have v69 : G4 < x 7 := lt_of_not_ge fun contra => conflict I4.gI.high (I5.gf.below (lt_of_lt_of_le v68 contra)) v23 v24
  have v70 : x 3 < h4 := lt_of_lt_of_le (xs (show 3 < 4 by decide)) (I4.hI.up sg4)
  have v71 : x 7 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fI.below (lt_trans contra (xs (show 7 < 8 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v72 : x 7 < f4 := before (Band.point eg7).low (I4.gf.above v70) v71
  have v73 : G4 < f4 := lt_trans v69 v72
  have v74 : f5 < f4 := lt_trans v67 v73
  have v75 : H6 ≤ GR := le_of_not_gt fun contra => conflict I4.gf.high (Miss.join (I5.gf.below (lt_of_lt_of_le v43 v18)) (IR.gI.below (lt_of_lt_of_le contra v18)) v44) (le_of_lt v74) le_rfl
  have v76 : G2 ≤ GR := le_of_not_gt fun contra => conflict I2.gI.high (I6.gf.below (lt_of_le_of_lt v75 contra)) v4 v5
  have v77 : H2 ≤ HR := le_of_not_gt fun contra => conflict I2.fg.high (IR.fg.below contra) v7 v76
  have v78 : g4 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans (xs (show 1 < 3 by decide)) contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v79 : x 3 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra (xs (show 3 < 6 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v80 : x 6 ≤ H4 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I4.fg.below (lt_trans contra (xs (show 6 < 7 by decide)))) v78 v79
  have v81 : x 5 < h8 := lt_trans (xs (show 5 < 6 by decide)) v37
  have v82 : x 4 < h8 := lt_trans (xs (show 4 < 5 by decide)) v81
  have v83 : g8 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg8).low (I8.gI.above (lt_trans (xs (show 4 < 6 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v84 : G8 < x 6 := beyond (Band.point ef6).low (I8.fg.above v82) v83
  have v85 : x 5 ≤ G8 := le_of_not_gt fun contra => conflict (Band.point eg9).high (I8.gI.below contra) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
  have v86 : x 8 ≤ f4 := le_of_not_gt fun contra => conflict I4.fI.low (I8.fg.above (lt_of_lt_of_le contra (I8.hI.up sg8))) v47 v85
  have v87 : x 9 < F4 := beyond I4.gf.high (I8.gI.below (lt_of_lt_of_le v84 v80)) v86
  have v88 : HR < F4 := IR.hI.strictDown sgR (c.thin rfl _ uA (by
    rintro ⟨k,hk,e⟩
    rcases le_or_gt k 9 with h | h
    · exact v87.not_ge (e ▸ xs.monotone h : F4 ≤ x 9)
    · exact h.not_ge hk.2))
  have v89 : F4 ≤ H8 := le_of_not_gt fun contra => conflict I4.fI.high (I8.fg.below contra) v47 v85
  have v90 : x 2 < h4 := lt_trans (xs (show 2 < 3 by decide)) v70
  have v91 : x 1 < h4 := lt_trans (xs (show 1 < 2 by decide)) v90
  have v92 : x 1 < g8 := lt_of_not_ge fun contra => conflict I8.gI.low (I4.gf.above (lt_of_le_of_lt contra v91)) v45 v1
  have v93 : g4 ≤ g8 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans v92 contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v94 : f5 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 8 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v95 : G8 ≤ x 6 := le_of_not_gt fun contra => conflict I8.gI.high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v94 v44
  have v96 : G8 ≤ G4 := le_trans v95 v16
  have v97 : H8 ≤ H4 := le_of_not_gt fun contra => conflict I8.fg.high (I4.fg.below contra) v93 v96
  have v98 : H8 ≤ GR := le_of_not_gt fun contra => conflict I4.gf.high (Miss.join (I5.gf.below (lt_of_lt_of_le v22 v97)) (IR.gI.below (lt_of_lt_of_le contra v97)) v44) (le_of_lt v74) le_rfl
  have v99 : F4 ≤ GR := le_trans v89 v98
  have v100 : HR < GR := lt_of_lt_of_le v88 v99
  have v101 : H2 < GR := lt_of_le_of_lt v77 v100
  have v102 : f4 ≤ x 9 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above (lt_trans (xs (show 8 < 9 by decide)) contra)) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v103 : GR ≤ H4 := le_of_not_gt fun contra => conflict IR.gI.high (I4.gf.below contra) v102 le_rfl
  have v104 : H2 < H4 := lt_of_lt_of_le v101 v103
  have v105 : f2 ≤ H5 := le_trans v10 v55
  have v106 : h6 ≤ H5 := le_trans v63 v55
  have v107 : h6 < x 7 := lt_of_le_of_lt v106 v68
  have v108 : h6 < f4 := lt_trans v107 v72
  have v109 : H5 < f4 := lt_of_le_of_lt v59 v108
  have v110 : f2 < f4 := lt_of_le_of_lt v105 v109
  have v111 : F2 < F4 := beyond I4.gf.high (I2.gf.below v104) (le_of_lt v110)
  have v112 : F4 ≤ H6 := le_of_not_gt fun contra => conflict I4.fI.high (I8.fg.below (lt_of_le_of_lt v40 contra)) v47 v85
  have v113 : F2 < H6 := lt_of_lt_of_le v111 v112
  have v114 : x 2 ≤ g6 := le_of_not_gt fun contra => conflict I6.gI.low (I2.gf.above (lt_of_lt_of_le contra (I2.hI.up sg2))) v10 v11
  have v115 : g3 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I3.gI.above contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v116 : g3 ≤ H5 := le_trans v115 v55
  have v117 : g3 ≤ h6 := le_trans v116 v59
  have v118 : f6 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above contra) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v119 : x 2 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below (lt_trans contra (xs (show 2 < 4 by decide)))) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v120 : h6 ≤ g1 := le_of_not_gt fun contra => conflict I1.gI.low (I6.gf.above contra) v118 v119
  have v121 : g3 ≤ g1 := le_trans v117 v120
  have v122 : G1 ≤ G3 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I3.gI.below (lt_trans contra v29)) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v123 : h3 ≤ h1 := le_of_not_gt fun contra => conflict I1.fg.low (I3.fg.above contra) v121 v122
  have v124 : f1 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef1).low (I1.fI.above contra) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v125 : x 6 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef2).high (I1.fI.below contra) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
  have v126 : h3 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I1.gf.above (lt_of_lt_of_le contra v123)) v124 v125
  have v127 : f8 ≤ x 2 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I8.fI.above contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v128 : x 2 ≤ G5 := le_of_not_gt fun contra => conflict (Band.point eg6).high (I5.gI.below contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v129 : f8 ≤ G5 := le_trans v127 v128
  have v130 : G5 ≤ H1 := le_of_not_gt fun contra => conflict I5.gI.high (I1.gf.below contra) v124 v125
  have v131 : f8 ≤ H1 := le_trans v129 v130
  have v132 : x 1 < H1 := lt_of_lt_of_le v36 v131
  have v133 : g5 < H1 := lt_of_le_of_lt v2 v132
  have v134 : H1 ≤ G5 := le_trans (I1.hI.down sg1) v128
  have v135 : g5 < G5 := lt_of_lt_of_le v133 v134
  have v136 : H1 ≤ h2 := le_trans (I1.hI.down sg1) (I2.hI.up sg2)
  have v137 : G5 ≤ h2 := le_trans v130 v136
  have v138 : h2 ≤ g6 := le_of_not_gt fun contra => conflict I6.gI.low (I2.gf.above contra) v10 v11
  have v139 : G5 ≤ g6 := le_trans v137 v138
  have v140 : g5 < g6 := lt_of_lt_of_le v135 v139
  have v141 : f5 ≤ G7 := le_trans v23 v48
  have v142 : G7 ≤ x 4 := le_of_not_gt fun contra => conflict I7.gI.high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) contra)) v51 v52
  have v143 : x 4 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef1).high (I1.fI.below (lt_trans contra (xs (show 4 < 5 by decide)))) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v144 : x 4 < f1 := before (Band.point eg4).high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 6 by decide)))) v143
  have v145 : G7 < f1 := lt_of_le_of_lt v142 v144
  have v146 : f5 < f1 := lt_of_le_of_lt v141 v145
  have v147 : f1 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef1).low (I1.fI.above (lt_trans (xs (show 5 < 8 by decide)) contra)) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v148 : F1 < x 8 := beyond (Band.point eg8).high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 4 by decide)))) v147
  have v149 : x 8 ≤ G1 := le_of_not_gt fun contra => conflict (Band.point eg2).high (I1.gI.below contra) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
  have v150 : G1 < F5 := lt_of_lt_of_le v29 v44
  have v151 : x 8 < F5 := lt_of_le_of_lt v149 v150
  have v152 : F1 < F5 := lt_trans v148 v151
  have v153 : h5 ≤ h1 := le_of_not_gt fun contra => conflict I1.gf.low (I5.gf.above contra) (le_of_lt v146) (le_of_lt v152)
  have v154 : h1 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I1.gf.above contra) v124 v125
  have v155 : f5 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 5 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v156 : h5 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gf.above contra) v155 v24
  have v157 : x 1 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef1).high (I1.fI.below (lt_trans contra (xs (show 1 < 5 by decide)))) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v158 : x 1 < f1 := before (Band.point eg1).high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 7 by decide)))) v157
  have v159 : G5 ≤ x 2 := le_of_not_gt fun contra => conflict I5.gI.high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) contra)) v124 v125
  have v160 : g5 < x 1 := before I5.fg.low (I1.fI.above (lt_of_le_of_lt v156 v158)) v159
  have v161 : g5 < hL := IL.hI.strictUp sgL (c.thin rfl _ uB (by
    rintro ⟨k,hk,e⟩
    rcases le_or_gt 1 k with h | h
    · exact v160.not_ge (e ▸ xs.monotone h : x 1 ≤ g5)
    · exact h.not_ge hk.1))
  have v162 : x 6 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 6 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v163 : h5 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I5.gf.above contra) v155 v162
  have v164 : H1 < x 3 := lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 3 by decide))
  have v165 : H1 ≤ F8 := le_of_not_gt fun contra => conflict (Band.point ef9).high (I8.fI.below (lt_trans contra v164)) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
  have v166 : G5 ≤ F8 := le_trans v130 v165
  have v167 : g5 ≤ F8 := le_trans I5.gI.ord v166
  have v168 : h5 ≤ F8 := le_trans v163 v167
  have v169 : h5 < x 4 := lt_of_le_of_lt v168 v39
  have v170 : h5 < f1 := lt_trans v169 v144
  have v171 : fL ≤ h5 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above contra) (I1.fI.above v170) le_rfl) le_rfl v159
  have v172 : x 5 ≤ FL := le_of_not_gt fun contra => conflict (Band.point ef1).high (IL.fI.below contra) v2 le_rfl
  have v173 : fL ≤ f1 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above (lt_trans v170 contra)) (I1.fI.above v170) le_rfl) le_rfl v159
  have v174 : F1 ≤ x 6 := le_of_not_gt fun contra => conflict I1.fI.high (I5.fg.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v2 v128
  have v175 : g5 ≤ h1 := le_of_not_gt fun contra => conflict I1.gf.low (Miss.join (IL.gf.above (lt_of_lt_of_le contra (IL.hI.up sgL))) (I5.gI.above contra) v172) v173 v174
  have v176 : g1 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point eg1).low (I1.gI.above contra) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v177 : h1 ≤ f7 := le_of_not_gt fun contra => conflict I7.fI.low (I1.fg.above contra) v176 v149
  have v178 : g5 ≤ f7 := le_trans v175 v177
  have v179 : h5 ≤ f7 := le_trans v163 v178
  have v180 : fL ≤ f7 := le_trans v171 v179
  have v181 : f8 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I8.fI.above (lt_trans (xs (show 2 < 3 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v182 : x 3 ≤ F8 := le_of_not_gt fun contra => conflict (Band.point ef9).high (I8.fI.below contra) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
  have v183 : x 9 ≤ H8 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I8.gf.below contra) v181 v182
  have v184 : F7 < F8 := beyond I8.gf.high (Miss.join ((Band.point eg1).below (lt_of_lt_of_le (xs (show 7 < 9 by decide)) v183)) (I7.gf.below (lt_of_lt_of_le v26 v183)) v27) (le_of_lt v36)
  have v185 : x 3 < h8 := lt_trans (xs (show 3 < 4 by decide)) v82
  have v186 : x 2 < h8 := lt_trans (xs (show 2 < 3 by decide)) v185
  have v187 : x 1 < h8 := lt_trans (xs (show 1 < 2 by decide)) v186
  have v188 : f8 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I8.fI.above (lt_trans (xs (show 2 < 5 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v189 : F8 < x 5 := beyond (Band.point eg5).low (I8.gf.above v187) v188
  have v190 : F7 < x 5 := lt_trans v184 v189
  have v191 : F7 ≤ FL := le_of_not_gt fun contra => conflict (Band.point ef1).high (IL.fI.below (lt_trans contra v190)) v2 le_rfl
  have v192 : hL ≤ h7 := le_of_not_gt fun contra => conflict I7.gf.low (IL.gf.above contra) v180 v191
  have v193 : g5 < h7 := lt_of_lt_of_le v161 v192
  have v194 : h1 < h7 := lt_of_le_of_lt v154 v193
  have v195 : G5 < x 3 := lt_of_not_ge fun contra => conflict I5.gI.high (I1.gf.below (lt_of_lt_of_le v164 contra)) v124 v125
  have v196 : G5 ≤ G7 := le_of_not_gt fun contra => conflict (Band.point eg7).high (I7.gI.below (lt_trans contra v195)) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v197 : g5 < g7 := before I5.fg.low (I7.fg.above (lt_of_le_of_lt v153 v194)) v196
  have v198 : g7 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I7.gI.above contra) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v199 : F3 ≤ x 8 := le_of_not_gt fun contra => conflict I3.fI.high (I7.fg.below (lt_of_le_of_lt (I7.hI.down sg7) contra)) v198 v48
  have v200 : f3 < x 6 := before I3.gf.low (Miss.join (I6.gI.above (lt_of_le_of_lt v126 v140)) (I7.gI.above (lt_of_le_of_lt v126 v197)) le_rfl) v199
  have v201 : x 7 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I3.fI.below (lt_trans contra (xs (show 7 < 8 by decide)))) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v202 : G6 ≤ x 4 := le_of_not_gt fun contra => conflict I6.gI.high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) contra)) (le_of_lt v200) v201
  have v203 : F2 ≤ F3 := le_of_not_gt fun contra => conflict I6.fg.high (Miss.join (I2.fI.below v113) (I3.fI.below (lt_trans contra v113)) le_rfl) v114 v202
  have v204 : f3 ≤ x 9 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above (lt_trans (xs (show 7 < 9 by decide)) contra)) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v205 : F3 < x 9 := beyond (Band.point eg9).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide)))) v204
  have v206 : F3 < H8 := lt_of_lt_of_le v205 v183
  have v207 : F3 < H6 := lt_of_lt_of_le v206 v40
  have clash : H6 ≤ F3 := le_of_not_gt fun contra => conflict I6.fg.high (Miss.join (I2.fI.below (lt_of_le_of_lt v203 contra)) (I3.fI.below contra) le_rfl) v114 v202
  exact not_lt_of_ge clash v207

end OMA.Mo200568Bounds

namespace OMA.Mo200568Bounds

open Set

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem exclude2 {f g x} (c : Config 9 f g x)
    (ef1 : f (x 1) = x 5) (eg1 : g (x 1) = x 9)
    (ef2 : f (x 2) = x 6) (eg2 : g (x 2) = x 8)
    (ef3 : f (x 3) = x 7) (eg3 : g (x 3) = x 7)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 6)
    (ef5 : f (x 5) = x 9) (eg5 : g (x 5) = x 1)
    (ef6 : f (x 6) = x 4) (eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 3) (eg7 : g (x 7) = x 3)
    (ef8 : f (x 8) = x 2) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 1) (eg9 : g (x 9) = x 5) : False := by
  have p := c.toPair
  have xs := c.xs
  have u1 := c.unit 1 (by decide) (by decide)
  have u2 := c.unit 2 (by decide) (by decide)
  have u3 := c.unit 3 (by decide) (by decide)
  have u4 := c.unit 4 (by decide) (by decide)
  have u5 := c.unit 5 (by decide) (by decide)
  have u6 := c.unit 6 (by decide) (by decide)
  have u7 := c.unit 7 (by decide) (by decide)
  have u8 := c.unit 8 (by decide) (by decide)
  have u9 := c.unit 9 (by decide) (by decide)
  obtain ⟨f1,F1,g1,G1,h1,H1,I1⟩ := p.frame u1 u2 (xs.monotone (show 1 ≤ 2 by decide))
  have sg1 : ∀ t ∈ Icc (x 1) (x 2), f (g t) ≤ t := c.sg 1 (by decide) (by decide)
  obtain ⟨f2,F2,g2,G2,h2,H2,I2⟩ := p.frame u2 u3 (xs.monotone (show 2 ≤ 3 by decide))
  obtain ⟨f3,F3,g3,G3,h3,H3,I3⟩ := p.frame u3 u4 (xs.monotone (show 3 ≤ 4 by decide))
  have sg3 : ∀ t ∈ Icc (x 3) (x 4), f (g t) ≤ t := c.sg 3 (by decide) (by decide)
  obtain ⟨f4,F4,g4,G4,h4,H4,I4⟩ := p.frame u4 u5 (xs.monotone (show 4 ≤ 5 by decide))
  have sg4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ f (g t) := c.sg 4 (by decide) (by decide)
  obtain ⟨f5,F5,g5,G5,h5,H5,I5⟩ := p.frame u5 u6 (xs.monotone (show 5 ≤ 6 by decide))
  have sg5 : ∀ t ∈ Icc (x 5) (x 6), f (g t) ≤ t := c.sg 5 (by decide) (by decide)
  obtain ⟨f6,F6,g6,G6,h6,H6,I6⟩ := p.frame u6 u7 (xs.monotone (show 6 ≤ 7 by decide))
  have sg6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ f (g t) := c.sg 6 (by decide) (by decide)
  obtain ⟨f7,F7,g7,G7,h7,H7,I7⟩ := p.frame u7 u8 (xs.monotone (show 7 ≤ 8 by decide))
  have sg7 : ∀ t ∈ Icc (x 7) (x 8), f (g t) ≤ t := c.sg 7 (by decide) (by decide)
  obtain ⟨f8,F8,g8,G8,h8,H8,I8⟩ := p.frame u8 u9 (xs.monotone (show 8 ≤ 9 by decide))
  have sg8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ f (g t) := c.sg 8 (by decide) (by decide)
  have uA := inJ u4 u5 p.mf I4.fI.high
  have v1 : x 9 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fI.below contra) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  obtain ⟨fR,FR,gR,GR,hR,HR,IR⟩ := p.frame u9 uA v1
  have sgR : ∀ t ∈ Icc (x 9) F4, f (g t) ≤ t := fun t ht => c.last t ⟨ht.1,ht.2.trans uA.2⟩
  have uB := inJ u5 u6 p.mg I5.gI.low
  have v2 : g5 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gI.above contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  obtain ⟨fL,FL,gL,GLeft,hL,HL,IL⟩ := p.frame uB u1 v2
  have sgL : ∀ t ∈ Icc g5 (x 1), t ≤ f (g t) := fun t ht => c.first t ⟨uB.1.trans ht.1,ht.2⟩
  have split0 : g5 < fR := by
    apply lt_of_not_ge
    intro opp
    have v3 : f1 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef1).low (I1.fI.above contra) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
    have v4 : x 6 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef2).high (I1.fI.below contra) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
    have v5 : h1 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I1.gf.above contra) v3 v4
    have v6 : f5 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 5 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
    have v7 : x 5 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 5 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
    have v8 : h5 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gf.above contra) v6 v7
    have v9 : x 1 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef1).high (I1.fI.below (lt_trans contra (xs (show 1 < 5 by decide)))) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
    have v10 : x 1 < f1 := before (Band.point eg1).high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 9 by decide)))) v9
    have v11 : G5 ≤ x 2 := le_of_not_gt fun contra => conflict I5.gI.high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) contra)) v3 v4
    have v12 : g5 < x 1 := before I5.fg.low (I1.fI.above (lt_of_le_of_lt v8 v10)) v11
    have v13 : g5 < hL := IL.hI.strictUp sgL (c.thin rfl _ uB (by
      rintro ⟨k,hk,e⟩
      rcases le_or_gt 1 k with h | h
      · exact v12.not_ge (e ▸ xs.monotone h : x 1 ≤ g5)
      · exact h.not_ge hk.1))
    have v14 : h1 < hL := lt_of_le_of_lt v5 v13
    have v15 : f5 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
    have v16 : x 4 ≤ G7 := le_of_not_gt fun contra => conflict (Band.point eg8).high (I7.gI.below contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
    have v17 : f5 ≤ G7 := le_trans v15 v16
    have v18 : f3 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above contra) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
    have v19 : x 8 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I3.fI.below contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
    have v20 : G7 ≤ x 4 := le_of_not_gt fun contra => conflict I7.gI.high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) contra)) v18 v19
    have v21 : x 4 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef1).high (I1.fI.below (lt_trans contra (xs (show 4 < 5 by decide)))) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
    have v22 : x 4 < f1 := before (Band.point eg4).high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 6 by decide)))) v21
    have v23 : G7 < f1 := lt_of_le_of_lt v20 v22
    have v24 : f5 < f1 := lt_of_le_of_lt v17 v23
    have v25 : f1 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef1).low (I1.fI.above (lt_trans (xs (show 5 < 8 by decide)) contra)) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
    have v26 : F1 < x 8 := beyond (Band.point eg8).high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 4 by decide)))) v25
    have v27 : x 8 ≤ G2 := le_of_not_gt fun contra => conflict (Band.point eg2).high (I2.gI.below contra) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
    have v28 : H7 < x 9 := lt_of_le_of_lt (I7.hI.down sg7) (xs (show 8 < 9 by decide))
    have v29 : f7 ≤ x 2 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I7.fI.above contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
    have v30 : x 3 ≤ F7 := le_of_not_gt fun contra => conflict (Band.point ef7).high (I7.fI.below contra) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
    have v31 : G2 < x 9 := lt_of_not_ge fun contra => conflict I2.gI.high (I7.gf.below (lt_of_lt_of_le v28 contra)) v29 v30
    have v32 : x 9 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
    have v33 : G2 < F5 := lt_of_lt_of_le v31 v32
    have v34 : x 8 < F5 := lt_of_le_of_lt v27 v33
    have v35 : F1 < F5 := lt_trans v26 v34
    have v36 : h5 ≤ h1 := le_of_not_gt fun contra => conflict I1.gf.low (I5.gf.above contra) (le_of_lt v24) (le_of_lt v35)
    have v37 : g1 ≤ x 9 := le_of_not_gt fun contra => conflict (Band.point eg2).low (I1.gI.above (lt_trans (xs (show 8 < 9 by decide)) contra)) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
    have v38 : g8 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point eg8).low (I8.gI.above contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
    have v39 : x 5 ≤ G8 := le_of_not_gt fun contra => conflict (Band.point eg9).high (I8.gI.below contra) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
    have v40 : F4 ≤ H8 := le_of_not_gt fun contra => conflict I4.fI.high (I8.fg.below contra) v38 v39
    have v41 : g4 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans (xs (show 1 < 3 by decide)) contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
    have v42 : x 3 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra (xs (show 3 < 6 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
    have v43 : x 6 ≤ H4 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I4.fg.below (lt_trans contra (xs (show 6 < 7 by decide)))) v41 v42
    have v44 : x 7 < h8 := lt_of_lt_of_le (xs (show 7 < 8 by decide)) (I8.hI.up sg8)
    have v45 : x 6 < h8 := lt_trans (xs (show 6 < 7 by decide)) v44
    have v46 : x 5 < h8 := lt_trans (xs (show 5 < 6 by decide)) v45
    have v47 : x 4 < h8 := lt_trans (xs (show 4 < 5 by decide)) v46
    have v48 : g8 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg8).low (I8.gI.above (lt_trans (xs (show 4 < 6 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
    have v49 : G8 < x 6 := beyond (Band.point ef6).low (I8.fg.above v47) v48
    have v50 : x 8 ≤ f4 := le_of_not_gt fun contra => conflict I4.fI.low (I8.fg.above (lt_of_lt_of_le contra (I8.hI.up sg8))) v38 v39
    have v51 : x 9 < F4 := beyond I4.gf.high (I8.gI.below (lt_of_lt_of_le v49 v43)) v50
    have v52 : HR < F4 := IR.hI.strictDown sgR (c.thin rfl _ uA (by
      rintro ⟨k,hk,e⟩
      rcases le_or_gt k 9 with h | h
      · exact v51.not_ge (e ▸ xs.monotone h : F4 ≤ x 9)
      · exact h.not_ge hk.2))
    have v53 : HR < H8 := lt_of_lt_of_le v52 v40
    have v54 : x 1 ≤ FR := le_of_not_gt fun contra => conflict (Band.point ef9).high (IR.fI.below contra) le_rfl v1
    have v55 : x 5 ≤ FL := le_of_not_gt fun contra => conflict (Band.point ef1).high (IL.fI.below contra) v2 le_rfl
    have v56 : x 6 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 6 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
    have v57 : h5 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I5.gf.above contra) v6 v56
    have v58 : G5 ≤ H1 := le_of_not_gt fun contra => conflict I5.gI.high (I1.gf.below contra) v3 v4
    have v59 : g5 ≤ H1 := le_trans I5.gI.ord v58
    have v60 : h5 ≤ H1 := le_trans v57 v59
    have v61 : H1 < x 3 := lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 3 by decide))
    have v62 : H1 < x 4 := lt_trans v61 (xs (show 3 < 4 by decide))
    have v63 : h5 < x 4 := lt_of_le_of_lt v60 v62
    have v64 : h5 < f1 := lt_trans v63 v22
    have v65 : fL ≤ f1 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above (lt_trans v64 contra)) (I1.fI.above v64) le_rfl) le_rfl v11
    have v66 : x 2 ≤ G5 := le_of_not_gt fun contra => conflict (Band.point eg6).high (I5.gI.below contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
    have v67 : F1 ≤ x 6 := le_of_not_gt fun contra => conflict I1.fI.high (I5.fg.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v2 v66
    have v68 : g5 ≤ h1 := le_of_not_gt fun contra => conflict I1.gf.low (Miss.join (IL.gf.above (lt_of_lt_of_le contra (IL.hI.up sgL))) (I5.gI.above contra) v55) v65 v67
    have v69 : g1 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point eg2).low (I1.gI.above contra) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
    have v70 : x 9 ≤ G1 := le_of_not_gt fun contra => conflict (Band.point eg1).high (I1.gI.below contra) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
    have v71 : h1 ≤ f8 := le_of_not_gt fun contra => conflict I8.fI.low (I1.fg.above contra) v69 v70
    have v72 : g5 ≤ f8 := le_trans v68 v71
    have v73 : fR ≤ f8 := le_trans opp v72
    have v74 : F8 ≤ x 2 := le_of_not_gt fun contra => conflict I8.fI.high (I1.fg.below (lt_of_le_of_lt (I1.hI.down sg1) contra)) v69 v70
    have v75 : H8 ≤ G1 := le_of_not_gt fun contra => conflict I8.gf.high (Miss.join (IR.gf.below v53) (I1.gI.below contra) v54) v73 v74
    have v76 : F4 ≤ G1 := le_trans v40 v75
    have v77 : h5 ≤ fR := le_of_not_gt fun contra => conflict IR.fI.low (I1.fg.above (lt_of_lt_of_le contra v36)) v37 v76
    have v78 : x 1 ≤ F7 := le_of_not_gt fun contra => conflict (Band.point ef7).high (I7.fI.below (lt_trans contra (xs (show 1 < 3 by decide)))) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
    have v79 : x 1 < f7 := before (Band.point eg1).high (I7.gf.below (lt_of_le_of_lt (I7.hI.down sg7) (xs (show 8 < 9 by decide)))) v78
    have v80 : fR ≤ f7 := le_of_not_gt fun contra => conflict (Band.point ef9).low (IR.fI.above (lt_trans v79 contra)) le_rfl v1
    have v81 : f7 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I7.fI.above (lt_trans (xs (show 2 < 3 by decide)) contra)) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
    have v82 : x 3 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 3 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
    have v83 : x 3 < f5 := before (Band.point eg3).high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 7 by decide)))) v82
    have v84 : f7 < f5 := lt_of_le_of_lt v81 v83
    have v85 : f7 < x 4 := lt_of_lt_of_le v84 v15
    have v86 : f7 < f1 := lt_trans v85 v22
    have v87 : fR < f1 := lt_of_le_of_lt v80 v86
    have v88 : fL ≤ fR := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above (lt_of_le_of_lt v77 contra)) (I1.fI.above (lt_of_le_of_lt v77 v87)) le_rfl) le_rfl v11
    have v89 : FR < F8 := beyond I8.gf.high (IR.gf.below v53) v73
    have v90 : f8 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I8.fI.above (lt_trans (xs (show 2 < 4 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
    have v91 : F8 < x 4 := beyond (Band.point eg4).low (I8.gf.above v45) v90
    have v92 : F8 < G7 := lt_of_lt_of_le v91 v16
    have v93 : G7 ≤ H3 := le_of_not_gt fun contra => conflict I7.gI.high (I3.gf.below contra) v18 v19
    have v94 : H3 ≤ h4 := le_trans (I3.hI.down sg3) (I4.hI.up sg4)
    have v95 : G7 ≤ h4 := le_trans v93 v94
    have v96 : f4 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
    have v97 : h4 ≤ g8 := le_of_not_gt fun contra => conflict I8.gI.low (I4.gf.above contra) v96 v1
    have v98 : G7 ≤ g8 := le_trans v95 v97
    have v99 : F8 < g8 := lt_of_lt_of_le v92 v98
    have v100 : g8 ≤ G7 := le_trans v38 v16
    have v101 : g8 ≤ h4 := le_trans v100 v95
    have v102 : f4 ≤ x 9 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above (lt_trans (xs (show 8 < 9 by decide)) contra)) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
    have v103 : g8 ≤ gR := le_of_not_gt fun contra => conflict IR.gI.low (I4.gf.above (lt_of_lt_of_le contra v101)) v102 le_rfl
    have v104 : F8 < gR := lt_of_lt_of_le v99 v103
    have v105 : gR ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point eg9).low (IR.gI.above contra) le_rfl v1
    have v106 : gR ≤ FL := le_trans v105 v55
    have v107 : F8 < FL := lt_of_lt_of_le v104 v106
    have v108 : FR < FL := lt_trans v89 v107
    have v109 : f8 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point ef9).low (I8.fI.above contra) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
    have v110 : x 2 ≤ F8 := le_of_not_gt fun contra => conflict (Band.point ef8).high (I8.fI.below contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
    have v111 : x 5 < g1 := lt_of_not_ge fun contra => conflict I1.gI.low (I8.gf.above (lt_of_le_of_lt contra v46)) v109 v110
    have v112 : gR ≤ g1 := le_of_not_gt fun contra => conflict (Band.point eg9).low (IR.gI.above (lt_trans v111 contra)) le_rfl v1
    have v113 : x 3 < h4 := lt_of_lt_of_le (xs (show 3 < 4 by decide)) (I4.hI.up sg4)
    have v114 : x 2 < h4 := lt_trans (xs (show 2 < 3 by decide)) v113
    have v115 : x 1 < h4 := lt_trans (xs (show 1 < 2 by decide)) v114
    have v116 : x 1 < g8 := lt_of_not_ge fun contra => conflict I8.gI.low (I4.gf.above (lt_of_le_of_lt contra v115)) v96 v1
    have v117 : g4 ≤ g8 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans v116 contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
    have v118 : f5 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 8 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
    have v119 : G8 ≤ x 6 := le_of_not_gt fun contra => conflict I8.gI.high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v118 v32
    have v120 : x 6 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
    have v121 : G8 ≤ G4 := le_trans v119 v120
    have v122 : H8 ≤ H4 := le_of_not_gt fun contra => conflict I8.fg.high (I4.fg.below contra) v117 v121
    have v123 : x 8 ≤ H8 := le_trans (I8.hI.up sg8) I8.hI.ord
    have v124 : x 7 < H8 := lt_of_lt_of_le (xs (show 7 < 8 by decide)) v123
    have v125 : x 6 < H8 := lt_trans (xs (show 6 < 7 by decide)) v124
    have v126 : H5 < H8 := lt_of_le_of_lt (I5.hI.down sg5) v125
    have v127 : H3 < x 5 := lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide))
    have v128 : H3 < x 6 := lt_trans v127 (xs (show 5 < 6 by decide))
    have v129 : G7 < x 6 := lt_of_not_ge fun contra => conflict I7.gI.high (I3.gf.below (lt_of_lt_of_le v128 contra)) v18 v19
    have v130 : x 4 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 4 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
    have v131 : x 6 ≤ H5 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I5.gf.below contra) v15 v130
    have v132 : G7 < H5 := lt_of_lt_of_le v129 v131
    have v133 : x 4 < H5 := lt_of_le_of_lt v16 v132
    have v134 : g8 < H5 := lt_of_le_of_lt v38 v133
    have v135 : H5 ≤ h6 := le_trans (I5.hI.down sg5) (I6.hI.up sg6)
    have v136 : g8 < h6 := lt_of_lt_of_le v134 v135
    have v137 : h4 < h6 := lt_of_le_of_lt v97 v136
    have v138 : f6 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 3 < 4 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
    have v139 : x 4 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
    have v140 : h6 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I6.gf.above contra) v138 v139
    have v141 : h4 < x 6 := lt_of_lt_of_le v137 v140
    have v142 : h4 < G4 := lt_of_lt_of_le v141 v120
    have v143 : x 4 < G4 := lt_of_le_of_lt (I4.hI.up sg4) v142
    have v144 : f5 < G4 := lt_of_le_of_lt v15 v143
    have v145 : H5 < x 7 := lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 7 by decide))
    have v146 : G4 < x 7 := lt_of_not_ge fun contra => conflict I4.gI.high (I5.gf.below (lt_of_lt_of_le v145 contra)) v15 v7
    have v147 : x 7 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fI.below (lt_trans contra (xs (show 7 < 8 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
    have v148 : x 7 < f4 := before (Band.point eg7).low (I4.gf.above v113) v147
    have v149 : G4 < f4 := lt_trans v146 v148
    have v150 : f5 < f4 := lt_trans v144 v149
    have v151 : H8 ≤ GR := le_of_not_gt fun contra => conflict I4.gf.high (Miss.join (I5.gf.below (lt_of_lt_of_le v126 v122)) (IR.gI.below (lt_of_lt_of_le contra v122)) v32) (le_of_lt v150) le_rfl
    have v152 : G1 ≤ GR := le_of_not_gt fun contra => conflict I1.gI.high (I8.gf.below (lt_of_le_of_lt v151 contra)) v109 v110
    have v153 : hR ≤ h1 := le_of_not_gt fun contra => conflict I1.fg.low (IR.fg.above contra) v112 v152
    have clash : h1 < hR := lt_of_not_ge fun contra => conflict IR.gf.low (IL.gf.above (lt_of_le_of_lt contra v14)) v88 (le_of_lt v108)
    exact clash.not_ge v153
  have v154 : f1 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef1).low (I1.fI.above contra) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v155 : x 6 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef2).high (I1.fI.below contra) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
  have v156 : h1 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I1.gf.above contra) v154 v155
  have v157 : g8 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point eg8).low (I8.gI.above contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v158 : x 5 ≤ G8 := le_of_not_gt fun contra => conflict (Band.point eg9).high (I8.gI.below contra) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
  have v159 : F4 ≤ H8 := le_of_not_gt fun contra => conflict I4.fI.high (I8.fg.below contra) v157 v158
  have v160 : f5 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 5 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v161 : x 6 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 6 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v162 : h5 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I5.gf.above contra) v160 v161
  have v163 : G5 ≤ H1 := le_of_not_gt fun contra => conflict I5.gI.high (I1.gf.below contra) v154 v155
  have v164 : g5 ≤ H1 := le_trans I5.gI.ord v163
  have v165 : h5 ≤ H1 := le_trans v162 v164
  have v166 : H1 < x 3 := lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 3 by decide))
  have v167 : H1 < x 4 := lt_trans v166 (xs (show 3 < 4 by decide))
  have v168 : h5 < x 4 := lt_of_le_of_lt v165 v167
  have v169 : x 4 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef1).high (I1.fI.below (lt_trans contra (xs (show 4 < 5 by decide)))) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v170 : x 4 < f1 := before (Band.point eg4).high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 6 by decide)))) v169
  have v171 : h5 < f1 := lt_trans v168 v170
  have v172 : G5 ≤ x 2 := le_of_not_gt fun contra => conflict I5.gI.high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) contra)) v154 v155
  have v173 : fL ≤ h5 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above contra) (I1.fI.above v171) le_rfl) le_rfl v172
  have v174 : x 5 ≤ FL := le_of_not_gt fun contra => conflict (Band.point ef1).high (IL.fI.below contra) v2 le_rfl
  have v175 : fL ≤ f1 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above (lt_trans v171 contra)) (I1.fI.above v171) le_rfl) le_rfl v172
  have v176 : x 2 ≤ G5 := le_of_not_gt fun contra => conflict (Band.point eg6).high (I5.gI.below contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v177 : F1 ≤ x 6 := le_of_not_gt fun contra => conflict I1.fI.high (I5.fg.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v2 v176
  have v178 : g5 ≤ h1 := le_of_not_gt fun contra => conflict I1.gf.low (Miss.join (IL.gf.above (lt_of_lt_of_le contra (IL.hI.up sgL))) (I5.gI.above contra) v174) v175 v177
  have v179 : g1 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point eg2).low (I1.gI.above contra) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
  have v180 : x 9 ≤ G1 := le_of_not_gt fun contra => conflict (Band.point eg1).high (I1.gI.below contra) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v181 : h1 ≤ f8 := le_of_not_gt fun contra => conflict I8.fI.low (I1.fg.above contra) v179 v180
  have v182 : g5 ≤ f8 := le_trans v178 v181
  have v183 : h5 ≤ f8 := le_trans v162 v182
  have v184 : fL ≤ f8 := le_trans v173 v183
  have v185 : x 7 < h8 := lt_of_lt_of_le (xs (show 7 < 8 by decide)) (I8.hI.up sg8)
  have v186 : x 6 < h8 := lt_trans (xs (show 6 < 7 by decide)) v185
  have v187 : x 5 < h8 := lt_trans (xs (show 5 < 6 by decide)) v186
  have v188 : x 4 < h8 := lt_trans (xs (show 4 < 5 by decide)) v187
  have v189 : x 3 < h8 := lt_trans (xs (show 3 < 4 by decide)) v188
  have v190 : x 2 < h8 := lt_trans (xs (show 2 < 3 by decide)) v189
  have v191 : x 1 < h8 := lt_trans (xs (show 1 < 2 by decide)) v190
  have v192 : f8 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I8.fI.above (lt_trans (xs (show 2 < 5 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v193 : F8 < x 5 := beyond (Band.point eg5).low (I8.gf.above v191) v192
  have v194 : F8 ≤ FL := le_of_not_gt fun contra => conflict (Band.point ef1).high (IL.fI.below (lt_trans contra v193)) v2 le_rfl
  have v195 : H8 ≤ HL := le_of_not_gt fun contra => conflict I8.gf.high (IL.gf.below contra) v184 v194
  have v196 : F4 ≤ HL := le_trans v159 v195
  have v197 : f4 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v198 : x 8 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fI.below (lt_trans contra (xs (show 8 < 9 by decide)))) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v199 : h4 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point eg8).low (I4.gf.above contra) v197 v198
  have v200 : f8 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I8.fI.above (lt_trans (xs (show 2 < 4 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v201 : g4 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above contra) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v202 : x 3 < h4 := lt_of_lt_of_le (xs (show 3 < 4 by decide)) (I4.hI.up sg4)
  have v203 : x 2 < h4 := lt_trans (xs (show 2 < 3 by decide)) v202
  have v204 : x 1 < h4 := lt_trans (xs (show 1 < 2 by decide)) v203
  have v205 : x 5 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fI.below (lt_trans contra (xs (show 5 < 8 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v206 : x 4 < f4 := before I4.gI.low (I4.gf.above (lt_of_le_of_lt v201 v204)) v205
  have v207 : F8 < F4 := beyond I4.gf.low (Miss.join ((Band.point eg4).above (lt_of_le_of_lt v199 (xs (show 4 < 6 by decide)))) (I8.gf.above (lt_of_le_of_lt v199 v188)) v200) (le_of_lt v206)
  have v208 : g4 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans (xs (show 1 < 3 by decide)) contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v209 : x 3 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra (xs (show 3 < 6 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v210 : x 6 ≤ H4 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I4.fg.below (lt_trans contra (xs (show 6 < 7 by decide)))) v208 v209
  have v211 : g8 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg8).low (I8.gI.above (lt_trans (xs (show 4 < 6 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v212 : G8 < x 6 := beyond (Band.point ef6).low (I8.fg.above v188) v211
  have v213 : x 8 ≤ f4 := le_of_not_gt fun contra => conflict I4.fI.low (I8.fg.above (lt_of_lt_of_le contra (I8.hI.up sg8))) v157 v158
  have v214 : x 9 < F4 := beyond I4.gf.high (I8.gI.below (lt_of_lt_of_le v212 v210)) v213
  have v215 : HR < F4 := IR.hI.strictDown sgR (c.thin rfl _ uA (by
    rintro ⟨k,hk,e⟩
    rcases le_or_gt k 9 with h | h
    · exact v214.not_ge (e ▸ xs.monotone h : F4 ≤ x 9)
    · exact h.not_ge hk.2))
  have v216 : gR ≤ x 9 := le_of_not_gt fun contra => conflict (Band.point eg9).low (IR.gI.above (lt_trans (xs (show 5 < 9 by decide)) contra)) le_rfl v1
  have v217 : h1 < fR := lt_of_le_of_lt v156 split0
  have v218 : f8 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point ef9).low (I8.fI.above contra) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
  have v219 : x 2 ≤ F8 := le_of_not_gt fun contra => conflict (Band.point ef8).high (I8.fI.below contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v220 : x 8 ≤ g1 := le_of_not_gt fun contra => conflict I1.gI.low (I8.gf.above (lt_of_lt_of_le contra (I8.hI.up sg8))) v218 v219
  have v221 : G1 ≤ H8 := le_of_not_gt fun contra => conflict I1.gI.high (I8.gf.below contra) v218 v219
  have v222 : g4 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans (xs (show 1 < 4 by decide)) contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v223 : x 4 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra (xs (show 4 < 6 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v224 : x 7 ≤ H4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fg.below (lt_trans contra (xs (show 7 < 8 by decide)))) v222 v223
  have v225 : H5 < x 7 := lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 7 by decide))
  have v226 : f5 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v227 : h4 ≤ g8 := le_of_not_gt fun contra => conflict I8.gI.low (I4.gf.above contra) v197 v1
  have v228 : x 4 ≤ G7 := le_of_not_gt fun contra => conflict (Band.point eg8).high (I7.gI.below contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v229 : H3 < x 5 := lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide))
  have v230 : H3 < x 6 := lt_trans v229 (xs (show 5 < 6 by decide))
  have v231 : f3 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above contra) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v232 : x 8 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I3.fI.below contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v233 : G7 < x 6 := lt_of_not_ge fun contra => conflict I7.gI.high (I3.gf.below (lt_of_lt_of_le v230 contra)) v231 v232
  have v234 : x 4 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 4 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v235 : x 6 ≤ H5 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I5.gf.below contra) v226 v234
  have v236 : G7 < H5 := lt_of_lt_of_le v233 v235
  have v237 : x 4 < H5 := lt_of_le_of_lt v228 v236
  have v238 : g8 < H5 := lt_of_le_of_lt v157 v237
  have v239 : H5 ≤ h6 := le_trans (I5.hI.down sg5) (I6.hI.up sg6)
  have v240 : g8 < h6 := lt_of_lt_of_le v238 v239
  have v241 : h4 < h6 := lt_of_le_of_lt v227 v240
  have v242 : f6 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 3 < 4 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v243 : x 4 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v244 : h6 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I6.gf.above contra) v242 v243
  have v245 : h4 < x 6 := lt_of_lt_of_le v241 v244
  have v246 : x 6 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v247 : h4 < G4 := lt_of_lt_of_le v245 v246
  have v248 : x 4 < G4 := lt_of_le_of_lt (I4.hI.up sg4) v247
  have v249 : f5 < G4 := lt_of_le_of_lt v226 v248
  have v250 : x 5 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 5 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v251 : G4 < x 7 := lt_of_not_ge fun contra => conflict I4.gI.high (I5.gf.below (lt_of_lt_of_le v225 contra)) v226 v250
  have v252 : x 7 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fI.below (lt_trans contra (xs (show 7 < 8 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v253 : x 7 < f4 := before (Band.point eg7).low (I4.gf.above v202) v252
  have v254 : G4 < f4 := lt_trans v251 v253
  have v255 : f5 < f4 := lt_trans v249 v254
  have v256 : F5 < F4 := beyond I4.gf.high (I5.gf.below (lt_of_lt_of_le v225 v224)) (le_of_lt v255)
  have v257 : x 4 ≤ g8 := le_of_not_gt fun contra => conflict I8.gI.low (I4.gf.above (lt_of_lt_of_le contra (I4.hI.up sg4))) v197 v1
  have v258 : f5 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 8 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v259 : x 9 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v260 : G8 ≤ x 6 := le_of_not_gt fun contra => conflict I8.gI.high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v258 v259
  have v261 : H8 ≤ F4 := le_of_not_gt fun contra => conflict I8.fg.high (Miss.join (I4.fI.below contra) (I5.fI.below (lt_of_le_of_lt (le_of_lt v256) contra)) le_rfl) v257 v260
  have v262 : G1 ≤ F4 := le_trans v221 v261
  have v263 : f8 ≤ h1 := le_of_not_gt fun contra => conflict I1.fg.low (Miss.join (I8.fI.above contra) (IR.fI.above v217) le_rfl) v220 v262
  have v264 : h5 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gf.above contra) v160 v250
  have v265 : x 1 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef1).high (I1.fI.below (lt_trans contra (xs (show 1 < 5 by decide)))) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v266 : x 1 < f1 := before (Band.point eg1).high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 9 by decide)))) v265
  have v267 : g5 < x 1 := before I5.fg.low (I1.fI.above (lt_of_le_of_lt v264 v266)) v172
  have v268 : g5 < hL := IL.hI.strictUp sgL (c.thin rfl _ uB (by
    rintro ⟨k,hk,e⟩
    rcases le_or_gt 1 k with h | h
    · exact v267.not_ge (e ▸ xs.monotone h : x 1 ≤ g5)
    · exact h.not_ge hk.1))
  have v269 : h1 < hL := lt_of_le_of_lt v156 v268
  have v270 : x 9 ≤ GLeft := le_of_not_gt fun contra => conflict (Band.point eg1).high (IL.gI.below contra) v2 le_rfl
  have v271 : x 8 < gL := before I8.fI.low (IL.fg.above (lt_of_le_of_lt v263 v269)) v270
  have v272 : GR < GLeft := beyond IL.fg.high (Miss.join (I8.fI.below (lt_of_lt_of_le v207 v196)) (IR.fg.below (lt_of_lt_of_le v215 v196)) v216) (le_of_lt v271)
  have v273 : x 1 < g8 := lt_of_not_ge fun contra => conflict I8.gI.low (I4.gf.above (lt_of_le_of_lt contra v204)) v197 v1
  have v274 : g4 ≤ g8 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans v273 contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v275 : G8 ≤ G4 := le_trans v260 v246
  have v276 : H8 ≤ H4 := le_of_not_gt fun contra => conflict I8.fg.high (I4.fg.below contra) v274 v275
  have v277 : x 8 ≤ H8 := le_trans (I8.hI.up sg8) I8.hI.ord
  have v278 : x 7 < H8 := lt_of_lt_of_le (xs (show 7 < 8 by decide)) v277
  have v279 : x 6 < H8 := lt_trans (xs (show 6 < 7 by decide)) v278
  have v280 : H5 < H8 := lt_of_le_of_lt (I5.hI.down sg5) v279
  have v281 : H8 ≤ GR := le_of_not_gt fun contra => conflict I4.gf.high (Miss.join (I5.gf.below (lt_of_lt_of_le v280 v276)) (IR.gI.below (lt_of_lt_of_le contra v276)) v259) (le_of_lt v255) le_rfl
  have v282 : x 1 ≤ F8 := le_of_not_gt fun contra => conflict (Band.point ef8).high (I8.fI.below (lt_trans contra (xs (show 1 < 2 by decide)))) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v283 : g5 < f8 := before IL.gI.high (I8.gf.below (lt_of_le_of_lt v281 v272)) v282
  have clash : h1 < f8 := lt_of_le_of_lt v156 v283
  exact clash.not_ge v263

end OMA.Mo200568Bounds

namespace OMA.Mo200568Bounds

open Set

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem exclude3 {f g x} (c : Config 9 f g x)
    (_ef1 : f (x 1) = x 5) (_eg1 : g (x 1) = x 7)
    (ef2 : f (x 2) = x 6) (eg2 : g (x 2) = x 8)
    (ef3 : f (x 3) = x 9) (eg3 : g (x 3) = x 9)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 6)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 1)
    (ef6 : f (x 6) = x 4) (eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 1) (eg7 : g (x 7) = x 5)
    (ef8 : f (x 8) = x 2) (_eg8 : g (x 8) = x 4)
    (_ef9 : f (x 9) = x 3) (eg9 : g (x 9) = x 3) : False := by
  have p := c.toPair
  have xs := c.xs
  have u1 := c.unit 1 (by decide) (by decide)
  have u2 := c.unit 2 (by decide) (by decide)
  have u3 := c.unit 3 (by decide) (by decide)
  have u4 := c.unit 4 (by decide) (by decide)
  have u5 := c.unit 5 (by decide) (by decide)
  have u6 := c.unit 6 (by decide) (by decide)
  have u7 := c.unit 7 (by decide) (by decide)
  have u8 := c.unit 8 (by decide) (by decide)
  have u9 := c.unit 9 (by decide) (by decide)
  obtain ⟨f1,F1,g1,G1,h1,H1,I1⟩ := p.frame u1 u2 (xs.monotone (show 1 ≤ 2 by decide))
  obtain ⟨f2,F2,g2,G2,h2,H2,I2⟩ := p.frame u2 u3 (xs.monotone (show 2 ≤ 3 by decide))
  have sg2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ f (g t) := c.sg 2 (by decide) (by decide)
  obtain ⟨f3,F3,g3,G3,h3,H3,I3⟩ := p.frame u3 u4 (xs.monotone (show 3 ≤ 4 by decide))
  have sg3 : ∀ t ∈ Icc (x 3) (x 4), f (g t) ≤ t := c.sg 3 (by decide) (by decide)
  obtain ⟨f4,F4,g4,G4,h4,H4,I4⟩ := p.frame u4 u5 (xs.monotone (show 4 ≤ 5 by decide))
  have sg4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ f (g t) := c.sg 4 (by decide) (by decide)
  obtain ⟨f5,F5,g5,G5,h5,H5,I5⟩ := p.frame u5 u6 (xs.monotone (show 5 ≤ 6 by decide))
  have sg5 : ∀ t ∈ Icc (x 5) (x 6), f (g t) ≤ t := c.sg 5 (by decide) (by decide)
  obtain ⟨f6,F6,g6,G6,h6,H6,I6⟩ := p.frame u6 u7 (xs.monotone (show 6 ≤ 7 by decide))
  have sg6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ f (g t) := c.sg 6 (by decide) (by decide)
  obtain ⟨f7,F7,g7,G7,h7,H7,I7⟩ := p.frame u7 u8 (xs.monotone (show 7 ≤ 8 by decide))
  have sg7 : ∀ t ∈ Icc (x 7) (x 8), f (g t) ≤ t := c.sg 7 (by decide) (by decide)
  obtain ⟨f8,F8,g8,G8,h8,H8,I8⟩ := p.frame u8 u9 (xs.monotone (show 8 ≤ 9 by decide))
  have uB := inJ u5 u6 p.mg I5.gI.low
  have v1 : g5 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gI.above contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  obtain ⟨fL,FL,gL,GLeft,hL,HL,IL⟩ := p.frame uB u1 v1
  have v2 : x 2 ≤ H2 := le_trans (I2.hI.up sg2) I2.hI.ord
  have v3 : f2 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point ef2).low (I2.fI.above contra) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v4 : f2 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef2).low (I2.fI.above (lt_trans (xs (show 6 < 7 by decide)) contra)) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v5 : x 7 ≤ F2 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I2.fI.below (lt_trans contra (xs (show 7 < 9 by decide)))) (xs.monotone (show 2 ≤ 3 by decide)) le_rfl
  have v6 : x 3 ≤ H2 := le_of_not_gt fun contra => conflict (Band.point eg7).high (I2.gf.below (lt_trans contra (xs (show 3 < 5 by decide)))) v4 v5
  have v7 : x 9 ≤ F2 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I2.fI.below contra) (xs.monotone (show 2 ≤ 3 by decide)) le_rfl
  have v8 : x 3 < h4 := lt_of_lt_of_le (xs (show 3 < 4 by decide)) (I4.hI.up sg4)
  have v9 : x 2 < h4 := lt_trans (xs (show 2 < 3 by decide)) v8
  have v10 : x 6 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fI.below (lt_trans contra (xs (show 6 < 8 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v11 : x 6 < f4 := before (Band.point eg6).low (I4.gf.above v9) v10
  have v12 : f4 ≤ x 9 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above (lt_trans (xs (show 8 < 9 by decide)) contra)) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v13 : F4 < x 9 := beyond (Band.point eg9).low (I4.gf.above v8) v12
  have v14 : H4 ≤ H2 := le_of_not_gt fun contra => conflict I4.gf.high (Miss.join (Miss.join ((Band.point eg6).below (lt_of_le_of_lt v2 contra)) (I2.gf.below contra) v3) ((Band.point eg9).below (lt_of_le_of_lt v6 contra)) v7) (le_of_lt v11) (le_of_lt v13)
  have v15 : x 1 < h2 := lt_of_lt_of_le (xs (show 1 < 2 by decide)) (I2.hI.up sg2)
  have v16 : g4 ≤ h2 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans v15 contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v17 : g4 ≤ g6 := le_of_not_gt fun contra => conflict I6.gI.low (I2.gf.above (lt_of_lt_of_le contra v16)) v3 v5
  have v18 : f5 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 6 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v19 : x 7 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v20 : G6 ≤ x 6 := le_of_not_gt fun contra => conflict I6.gI.high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v18 v19
  have v21 : x 6 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v22 : G6 ≤ G4 := le_trans v20 v21
  have v23 : H6 ≤ H2 := le_of_not_gt fun contra => conflict I6.fg.high (I4.fg.below (lt_of_le_of_lt v14 contra)) v17 v22
  have v24 : f6 ≤ x 2 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 1 < 2 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v25 : x 3 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below (lt_trans contra (xs (show 3 < 4 by decide)))) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v26 : G6 ≤ H5 := le_of_not_gt fun contra => conflict I6.gI.high (I5.gf.below contra) v18 v19
  have v27 : H5 ≤ h6 := le_trans (I5.hI.down sg5) (I6.hI.up sg6)
  have v28 : f6 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above contra) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v29 : x 2 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below (lt_trans contra (xs (show 2 < 4 by decide)))) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v30 : h6 ≤ g1 := le_of_not_gt fun contra => conflict I1.gI.low (I6.gf.above contra) v28 v29
  have v31 : f7 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I7.fI.above contra) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v32 : x 2 ≤ F7 := le_of_not_gt fun contra => conflict (Band.point ef8).high (I7.fI.below contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v33 : G1 ≤ H7 := le_of_not_gt fun contra => conflict I1.gI.high (I7.gf.below contra) v31 v32
  have v34 : g1 ≤ H7 := le_trans I1.gI.ord v33
  have v35 : h6 ≤ H7 := le_trans v30 v34
  have v36 : H7 < x 9 := lt_of_le_of_lt (I7.hI.down sg7) (xs (show 8 < 9 by decide))
  have v37 : h6 < x 9 := lt_of_le_of_lt v35 v36
  have v38 : x 9 ≤ G2 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I2.gI.below contra) (xs.monotone (show 2 ≤ 3 by decide)) le_rfl
  have v39 : h6 < G2 := lt_of_lt_of_le v37 v38
  have v40 : H5 < G2 := lt_of_le_of_lt v27 v39
  have v41 : G6 < G2 := lt_of_le_of_lt v26 v40
  have v42 : g4 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans (xs (show 1 < 3 by decide)) contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v43 : x 4 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra (xs (show 4 < 6 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v44 : F3 ≤ H2 := le_of_not_gt fun contra => conflict I3.fI.high (I4.fg.below (lt_of_le_of_lt v14 contra)) v42 v43
  have v45 : x 8 ≤ G1 := le_of_not_gt fun contra => conflict (Band.point eg2).high (I1.gI.below contra) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
  have v46 : G1 < x 9 := lt_of_not_ge fun contra => conflict I1.gI.high (I7.gf.below (lt_of_lt_of_le v36 contra)) v31 v32
  have v47 : x 9 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I3.fI.below contra) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v48 : G1 < F3 := lt_of_lt_of_le v46 v47
  have v49 : x 8 < F3 := lt_of_le_of_lt v45 v48
  have v50 : H7 < F3 := lt_of_le_of_lt (I7.hI.down sg7) v49
  have v51 : x 5 < h6 := lt_of_lt_of_le (xs (show 5 < 6 by decide)) (I6.hI.up sg6)
  have v52 : x 5 < g2 := lt_of_not_ge fun contra => conflict I2.gI.low (I6.gf.above (lt_of_le_of_lt contra v51)) v24 v25
  have v53 : g7 ≤ g2 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I7.gI.above (lt_trans v52 contra)) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v54 : G7 < G2 := beyond I2.fg.high (I7.fg.below (lt_of_lt_of_le v50 v44)) v53
  have v55 : H3 ≤ h4 := le_trans (I3.hI.down sg3) (I4.hI.up sg4)
  have v56 : f4 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef5).low (I4.fI.above contra) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v57 : x 8 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fI.below contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v58 : h4 ≤ g7 := le_of_not_gt fun contra => conflict I7.gI.low (I4.gf.above contra) v56 v57
  have v59 : x 5 < g1 := lt_of_not_ge fun contra => conflict I1.gI.low (I6.gf.above (lt_of_le_of_lt contra v51)) v28 v29
  have v60 : g7 ≤ g1 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I7.gI.above (lt_trans v59 contra)) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v61 : g7 ≤ H7 := le_trans v60 v34
  have v62 : g7 < x 9 := lt_of_le_of_lt v61 v36
  have v63 : h4 < x 9 := lt_of_le_of_lt v58 v62
  have v64 : h4 < G2 := lt_of_lt_of_le v63 v38
  have v65 : H3 < G2 := lt_of_le_of_lt v55 v64
  have v66 : f3 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I3.fI.above contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v67 : g6 ≤ x 2 := le_of_not_gt fun contra => conflict (Band.point eg6).low (I6.gI.above contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v68 : x 3 ≤ G6 := le_of_not_gt fun contra => conflict (Band.point eg7).high (I6.gI.below (lt_trans contra (xs (show 3 < 5 by decide)))) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v69 : x 6 ≤ f2 := le_of_not_gt fun contra => conflict I2.fI.low (I6.fg.above (lt_of_lt_of_le contra (I6.hI.up sg6))) v67 v68
  have v70 : g3 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I3.gI.above (lt_trans (xs (show 6 < 7 by decide)) contra)) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v71 : x 7 ≤ G3 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I3.gI.below (lt_trans contra (xs (show 7 < 9 by decide)))) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v72 : h3 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I3.fg.above contra) v70 v71
  have v73 : f5 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v74 : x 4 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 4 < 7 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v75 : x 6 ≤ H5 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I5.gf.below contra) v73 v74
  have v76 : f2 ≤ H5 := le_trans v3 v75
  have v77 : f6 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 1 < 4 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v78 : x 4 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v79 : h6 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I6.gf.above contra) v77 v78
  have v80 : h6 ≤ H5 := le_trans v79 v75
  have v81 : H5 < x 7 := lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 7 by decide))
  have v82 : h6 < x 7 := lt_of_le_of_lt v80 v81
  have v83 : x 7 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I3.fI.below (lt_trans contra (xs (show 7 < 9 by decide)))) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v84 : x 7 < f3 := before (Band.point eg7).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide)))) v83
  have v85 : h6 < f3 := lt_trans v82 v84
  have v86 : H5 < f3 := lt_of_le_of_lt v27 v85
  have v87 : f2 < f3 := lt_of_le_of_lt v76 v86
  have v88 : F2 < F3 := beyond I3.gf.low (I2.gf.above (lt_of_le_of_lt v72 v15)) (le_of_lt v87)
  have v89 : H2 < G2 := lt_of_not_ge fun contra => conflict I2.gf.high (Miss.join (Miss.join (I6.gI.below (lt_of_lt_of_le v41 contra)) (I7.gI.below (lt_of_lt_of_le v54 contra)) le_rfl) (I3.gf.below (lt_of_lt_of_le v65 contra)) v66) v69 (le_of_lt v88)
  have clash : G2 ≤ H2 := le_of_not_gt fun contra => conflict I2.gI.high (I6.gf.below (lt_of_le_of_lt v23 contra)) v24 v25
  exact not_lt_of_ge clash v89

end OMA.Mo200568Bounds

namespace OMA.Mo200568Bounds

open Set

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem exclude4 {f g x} (c : Config 9 f g x)
    (ef1 : f (x 1) = x 5) (eg1 : g (x 1) = x 9)
    (ef2 : f (x 2) = x 6) (eg2 : g (x 2) = x 8)
    (ef3 : f (x 3) = x 9) (eg3 : g (x 3) = x 7)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 6)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 1)
    (ef6 : f (x 6) = x 4) (eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 3) (eg7 : g (x 7) = x 5)
    (ef8 : f (x 8) = x 2) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 1) (eg9 : g (x 9) = x 3) : False := by
  have p := c.toPair
  have xs := c.xs
  have u1 := c.unit 1 (by decide) (by decide)
  have u2 := c.unit 2 (by decide) (by decide)
  have u3 := c.unit 3 (by decide) (by decide)
  have u4 := c.unit 4 (by decide) (by decide)
  have u5 := c.unit 5 (by decide) (by decide)
  have u6 := c.unit 6 (by decide) (by decide)
  have u7 := c.unit 7 (by decide) (by decide)
  have u8 := c.unit 8 (by decide) (by decide)
  have u9 := c.unit 9 (by decide) (by decide)
  obtain ⟨f1,F1,g1,G1,h1,H1,I1⟩ := p.frame u1 u2 (xs.monotone (show 1 ≤ 2 by decide))
  have sg1 : ∀ t ∈ Icc (x 1) (x 2), f (g t) ≤ t := c.sg 1 (by decide) (by decide)
  obtain ⟨f2,F2,g2,G2,h2,H2,I2⟩ := p.frame u2 u3 (xs.monotone (show 2 ≤ 3 by decide))
  have sg2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ f (g t) := c.sg 2 (by decide) (by decide)
  obtain ⟨f3,F3,g3,G3,h3,H3,I3⟩ := p.frame u3 u4 (xs.monotone (show 3 ≤ 4 by decide))
  have sg3 : ∀ t ∈ Icc (x 3) (x 4), f (g t) ≤ t := c.sg 3 (by decide) (by decide)
  obtain ⟨f4,F4,g4,G4,h4,H4,I4⟩ := p.frame u4 u5 (xs.monotone (show 4 ≤ 5 by decide))
  have sg4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ f (g t) := c.sg 4 (by decide) (by decide)
  obtain ⟨f5,F5,g5,G5,h5,H5,I5⟩ := p.frame u5 u6 (xs.monotone (show 5 ≤ 6 by decide))
  have sg5 : ∀ t ∈ Icc (x 5) (x 6), f (g t) ≤ t := c.sg 5 (by decide) (by decide)
  obtain ⟨f6,F6,g6,G6,h6,H6,I6⟩ := p.frame u6 u7 (xs.monotone (show 6 ≤ 7 by decide))
  have sg6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ f (g t) := c.sg 6 (by decide) (by decide)
  obtain ⟨f7,F7,g7,G7,h7,H7,I7⟩ := p.frame u7 u8 (xs.monotone (show 7 ≤ 8 by decide))
  have sg7 : ∀ t ∈ Icc (x 7) (x 8), f (g t) ≤ t := c.sg 7 (by decide) (by decide)
  obtain ⟨f8,F8,g8,G8,h8,H8,I8⟩ := p.frame u8 u9 (xs.monotone (show 8 ≤ 9 by decide))
  have sg8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ f (g t) := c.sg 8 (by decide) (by decide)
  have uB := inJ u5 u6 p.mg I5.gI.low
  have v1 : g5 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gI.above contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  obtain ⟨fL,FL,gL,GLeft,hL,HL,IL⟩ := p.frame uB u1 v1
  have v2 : f7 ≤ x 2 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I7.fI.above contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v3 : x 3 ≤ F7 := le_of_not_gt fun contra => conflict (Band.point ef7).high (I7.fI.below contra) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v4 : G2 ≤ x 8 := le_of_not_gt fun contra => conflict I2.gI.high (I7.gf.below (lt_of_le_of_lt (I7.hI.down sg7) contra)) v2 v3
  have v5 : f7 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I7.fI.above (lt_trans (xs (show 2 < 3 by decide)) contra)) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v6 : x 8 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fI.below contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v7 : g7 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point eg8).low (I7.gI.above contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v8 : x 5 ≤ G7 := le_of_not_gt fun contra => conflict (Band.point eg7).high (I7.gI.below contra) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v9 : F4 ≤ x 8 := le_of_not_gt fun contra => conflict I4.fI.high (I7.fg.below (lt_of_le_of_lt (I7.hI.down sg7) contra)) v7 v8
  have v10 : x 4 ≤ G7 := le_of_not_gt fun contra => conflict (Band.point eg7).high (I7.gI.below (lt_trans contra (xs (show 4 < 5 by decide)))) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v11 : F4 ≤ H7 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I7.fg.below (lt_of_lt_of_le contra v9)) v7 v10
  have v12 : H7 ≤ h8 := le_trans (I7.hI.down sg7) (I8.hI.up sg8)
  have v13 : f8 ≤ x 2 := le_of_not_gt fun contra => conflict (Band.point ef9).low (I8.fI.above (lt_trans (xs (show 1 < 2 by decide)) contra)) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
  have v14 : x 2 ≤ F8 := le_of_not_gt fun contra => conflict (Band.point ef8).high (I8.fI.below contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v15 : h8 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point eg2).low (I8.gf.above contra) v13 v14
  have v16 : x 8 ≤ G2 := le_of_not_gt fun contra => conflict (Band.point eg2).high (I2.gI.below contra) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v17 : H7 < x 9 := lt_of_le_of_lt (I7.hI.down sg7) (xs (show 8 < 9 by decide))
  have v18 : G2 < x 9 := lt_of_not_ge fun contra => conflict I2.gI.high (I7.gf.below (lt_of_lt_of_le v17 contra)) v2 v3
  have v19 : f8 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point ef9).low (I8.fI.above contra) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
  have v20 : x 1 ≤ F8 := le_of_not_gt fun contra => conflict (Band.point ef8).high (I8.fI.below (lt_trans contra (xs (show 1 < 2 by decide)))) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v21 : x 9 ≤ H8 := le_of_not_gt fun contra => conflict (Band.point eg1).high (I8.gf.below contra) v19 v20
  have v22 : G2 < H8 := lt_of_lt_of_le v18 v21
  have v23 : x 8 < H8 := lt_of_le_of_lt v16 v22
  have v24 : h8 < H8 := lt_of_le_of_lt v15 v23
  have v25 : x 1 < h2 := lt_of_lt_of_le (xs (show 1 < 2 by decide)) (I2.hI.up sg2)
  have v26 : g4 ≤ h2 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans v25 contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v27 : f2 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef2).low (I2.fI.above (lt_trans (xs (show 6 < 8 by decide)) contra)) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v28 : x 9 ≤ F2 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I2.fI.below contra) (xs.monotone (show 2 ≤ 3 by decide)) le_rfl
  have v29 : g4 ≤ g8 := le_of_not_gt fun contra => conflict I8.gI.low (I2.gf.above (lt_of_lt_of_le contra v26)) v27 v28
  have v30 : H3 < x 5 := lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide))
  have v31 : H3 < x 6 := lt_trans v30 (xs (show 5 < 6 by decide))
  have v32 : H3 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra v31)) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v33 : f3 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I3.fI.above contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v34 : x 9 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I3.fI.below contra) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v35 : G8 ≤ G4 := le_of_not_gt fun contra => conflict I8.gI.high (I3.gf.below (lt_of_le_of_lt v32 contra)) v33 v34
  have v36 : H8 ≤ H4 := le_of_not_gt fun contra => conflict I8.fg.high (I4.fg.below contra) v29 v35
  have v37 : x 8 ≤ H8 := le_trans (I8.hI.up sg8) I8.hI.ord
  have v38 : x 7 < H8 := lt_of_lt_of_le (xs (show 7 < 8 by decide)) v37
  have v39 : x 6 < H8 := lt_trans (xs (show 6 < 7 by decide)) v38
  have v40 : H5 < H8 := lt_of_le_of_lt (I5.hI.down sg5) v39
  have v41 : x 7 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v42 : f5 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v43 : f4 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef5).low (I4.fI.above contra) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v44 : h4 ≤ g7 := le_of_not_gt fun contra => conflict I7.gI.low (I4.gf.above contra) v43 v6
  have v45 : x 4 ≤ G8 := le_of_not_gt fun contra => conflict (Band.point eg8).high (I8.gI.below contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v46 : G8 < x 6 := lt_of_not_ge fun contra => conflict I8.gI.high (I3.gf.below (lt_of_lt_of_le v31 contra)) v33 v34
  have v47 : x 4 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 4 < 7 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v48 : x 6 ≤ H5 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I5.gf.below contra) v42 v47
  have v49 : G8 < H5 := lt_of_lt_of_le v46 v48
  have v50 : x 4 < H5 := lt_of_le_of_lt v45 v49
  have v51 : g7 < H5 := lt_of_le_of_lt v7 v50
  have v52 : H5 ≤ h6 := le_trans (I5.hI.down sg5) (I6.hI.up sg6)
  have v53 : g7 < h6 := lt_of_lt_of_le v51 v52
  have v54 : h4 < h6 := lt_of_le_of_lt v44 v53
  have v55 : f6 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 3 < 4 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v56 : x 4 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v57 : h6 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I6.gf.above contra) v55 v56
  have v58 : h4 < x 6 := lt_of_lt_of_le v54 v57
  have v59 : x 6 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v60 : h4 < G4 := lt_of_lt_of_le v58 v59
  have v61 : x 4 < G4 := lt_of_le_of_lt (I4.hI.up sg4) v60
  have v62 : f5 < G4 := lt_of_le_of_lt v42 v61
  have v63 : x 5 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 5 < 7 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v64 : G4 ≤ x 6 := le_of_not_gt fun contra => conflict I4.gI.high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v42 v63
  have v65 : f5 < x 6 := lt_of_lt_of_le v62 v64
  have v66 : x 3 < h4 := lt_of_lt_of_le (xs (show 3 < 4 by decide)) (I4.hI.up sg4)
  have v67 : x 2 < h4 := lt_trans (xs (show 2 < 3 by decide)) v66
  have v68 : x 6 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fI.below (lt_trans contra (xs (show 6 < 8 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v69 : x 6 < f4 := before (Band.point eg6).low (I4.gf.above v67) v68
  have v70 : f5 < f4 := lt_trans v65 v69
  have v71 : H8 ≤ G7 := le_of_not_gt fun contra => conflict I4.gf.high (Miss.join (I5.gf.below (lt_of_lt_of_le v40 v36)) (I7.gI.below (lt_of_lt_of_le contra v36)) v41) (le_of_lt v70) v9
  have v72 : h8 < G7 := lt_of_lt_of_le v24 v71
  have v73 : G7 ≤ H4 := le_of_not_gt fun contra => conflict I7.gI.high (I4.gf.below contra) v43 v6
  have v74 : h8 < H4 := lt_of_lt_of_le v72 v73
  have v75 : H7 < H4 := lt_of_le_of_lt v12 v74
  have v76 : F4 < H4 := lt_of_le_of_lt v11 v75
  have v77 : x 2 ≤ H2 := le_trans (I2.hI.up sg2) I2.hI.ord
  have v78 : f2 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point ef2).low (I2.fI.above contra) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v79 : f2 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef2).low (I2.fI.above (lt_trans (xs (show 6 < 7 by decide)) contra)) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v80 : x 7 ≤ F2 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I2.fI.below (lt_trans contra (xs (show 7 < 9 by decide)))) (xs.monotone (show 2 ≤ 3 by decide)) le_rfl
  have v81 : x 3 ≤ H2 := le_of_not_gt fun contra => conflict (Band.point eg7).high (I2.gf.below (lt_trans contra (xs (show 3 < 5 by decide)))) v79 v80
  have v82 : f4 ≤ x 9 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above (lt_trans (xs (show 8 < 9 by decide)) contra)) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v83 : F4 < x 9 := beyond (Band.point eg9).low (I4.gf.above v66) v82
  have v84 : H4 ≤ H2 := le_of_not_gt fun contra => conflict I4.gf.high (Miss.join (Miss.join ((Band.point eg6).below (lt_of_le_of_lt v77 contra)) (I2.gf.below contra) v78) ((Band.point eg9).below (lt_of_le_of_lt v81 contra)) v28) (le_of_lt v69) (le_of_lt v83)
  have v85 : F4 < H2 := lt_of_lt_of_le v76 v84
  have v86 : x 8 < H2 := lt_of_le_of_lt v6 v85
  have v87 : G2 < G7 := lt_of_lt_of_le v22 v71
  have v88 : g2 < x 4 := before I2.fg.high (Miss.join ((Band.point ef4).below v86) (I7.fg.below (lt_of_le_of_lt (I7.hI.down sg7) v86)) v7) (le_of_lt v87)
  have v89 : x 5 < h6 := lt_of_lt_of_le (xs (show 5 < 6 by decide)) (I6.hI.up sg6)
  have v90 : x 4 < h6 := lt_trans (xs (show 4 < 5 by decide)) v89
  have v91 : x 3 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below (lt_trans contra (xs (show 3 < 4 by decide)))) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v92 : x 2 < f6 := before I2.gI.low (I6.gf.above (lt_of_lt_of_le v88 (le_of_lt v90))) v91
  have v93 : x 7 < h8 := lt_of_lt_of_le (xs (show 7 < 8 by decide)) (I8.hI.up sg8)
  have v94 : x 6 < h8 := lt_trans (xs (show 6 < 7 by decide)) v93
  have v95 : x 5 < h8 := lt_trans (xs (show 5 < 6 by decide)) v94
  have v96 : x 5 < g1 := lt_of_not_ge fun contra => conflict I1.gI.low (I8.gf.above (lt_of_le_of_lt contra v95)) v19 v14
  have v97 : g7 ≤ g1 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I7.gI.above (lt_trans v96 contra)) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v98 : G1 ≤ H8 := le_of_not_gt fun contra => conflict I1.gI.high (I8.gf.below contra) v19 v14
  have v99 : G1 ≤ G7 := le_trans v98 v71
  have v100 : h7 ≤ h1 := le_of_not_gt fun contra => conflict I1.fg.low (I7.fg.above contra) v97 v99
  have v101 : f1 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef1).low (I1.fI.above contra) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v102 : x 6 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef2).high (I1.fI.below contra) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
  have v103 : h1 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I1.gf.above contra) v101 v102
  have v104 : f5 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 5 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v105 : h5 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gf.above contra) v104 v63
  have v106 : H1 < x 3 := lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 3 by decide))
  have v107 : H1 < x 4 := lt_trans v106 (xs (show 3 < 4 by decide))
  have v108 : H1 < x 5 := lt_trans v107 (xs (show 4 < 5 by decide))
  have v109 : H1 < x 6 := lt_trans v108 (xs (show 5 < 6 by decide))
  have v110 : H1 < x 7 := lt_trans v109 (xs (show 6 < 7 by decide))
  have v111 : H1 < x 8 := lt_trans v110 (xs (show 7 < 8 by decide))
  have v112 : H1 ≤ G2 := le_of_not_gt fun contra => conflict (Band.point eg2).high (I2.gI.below (lt_trans contra v111)) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v113 : G5 ≤ G2 := le_of_not_gt fun contra => conflict I5.gI.high (I1.gf.below (lt_of_le_of_lt v112 contra)) v101 v102
  have v114 : g5 < g2 := before I5.fg.low (I2.fg.above (lt_of_le_of_lt v105 v25)) v113
  have v115 : h1 < g2 := lt_of_le_of_lt v103 v114
  have v116 : x 3 < h6 := lt_trans (xs (show 3 < 4 by decide)) v90
  have v117 : x 2 < h6 := lt_trans (xs (show 2 < 3 by decide)) v116
  have v118 : H1 < h6 := lt_of_le_of_lt (I1.hI.down sg1) v117
  have v119 : h1 < h6 := lt_of_le_of_lt I1.hI.ord v118
  have v120 : f6 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above contra) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v121 : g2 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point eg3).low (I2.gI.above contra) (xs.monotone (show 2 ≤ 3 by decide)) le_rfl
  have v122 : x 2 ≤ f7 := le_of_not_gt fun contra => conflict I7.fI.low (I2.fg.above (lt_of_lt_of_le contra (I2.hI.up sg2))) v121 v16
  have v123 : F6 < F7 := beyond I7.gf.low (Miss.join (I2.gI.above (lt_of_le_of_lt v100 v115)) (I6.gf.above (lt_of_le_of_lt v100 v119)) v120) v122
  have v124 : x 9 ≤ G1 := le_of_not_gt fun contra => conflict (Band.point eg1).high (I1.gI.below contra) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v125 : G2 < G1 := lt_of_lt_of_le v18 v124
  have v126 : x 8 < G1 := lt_of_le_of_lt v16 v125
  have v127 : g6 ≤ x 2 := le_of_not_gt fun contra => conflict (Band.point eg6).low (I6.gI.above contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v128 : x 2 ≤ G5 := le_of_not_gt fun contra => conflict (Band.point eg6).high (I5.gI.below contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v129 : g6 ≤ G5 := le_trans v127 v128
  have v130 : G5 ≤ H1 := le_of_not_gt fun contra => conflict I5.gI.high (I1.gf.below contra) v101 v102
  have v131 : H1 ≤ h2 := le_trans (I1.hI.down sg1) (I2.hI.up sg2)
  have v132 : G5 ≤ h2 := le_trans v130 v131
  have v133 : h2 ≤ g8 := le_of_not_gt fun contra => conflict I8.gI.low (I2.gf.above contra) v27 v28
  have v134 : G5 ≤ g8 := le_trans v132 v133
  have v135 : g6 ≤ g8 := le_trans v129 v134
  have v136 : H3 ≤ G6 := le_of_not_gt fun contra => conflict (Band.point eg7).high (I6.gI.below (lt_trans contra v30)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v137 : G8 ≤ G6 := le_of_not_gt fun contra => conflict I8.gI.high (I3.gf.below (lt_of_le_of_lt v136 contra)) v33 v34
  have v138 : H8 ≤ H6 := le_of_not_gt fun contra => conflict I8.fg.high (I6.fg.below contra) v135 v137
  have v139 : G1 ≤ H6 := le_of_not_gt fun contra => conflict I1.gI.high (I8.gf.below (lt_of_le_of_lt v138 contra)) v19 v14
  have v140 : x 8 < H6 := lt_of_lt_of_le v126 v139
  have clash : H6 ≤ x 8 := le_of_not_gt fun contra => conflict I6.gf.high (Miss.join (I2.gI.below (lt_of_le_of_lt v4 contra)) (I7.gf.below (lt_of_le_of_lt (I7.hI.down sg7) contra)) v5) (le_of_lt v92) (le_of_lt v123)
  exact not_lt_of_ge clash v140

end OMA.Mo200568Bounds

namespace OMA.Mo200568Bounds

open Set

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem exclude5 {f g x} (c : Config 9 f g x)
    (ef1 : f (x 1) = x 7) (eg1 : g (x 1) = x 7)
    (ef2 : f (x 2) = x 6) (eg2 : g (x 2) = x 8)
    (ef3 : f (x 3) = x 5) (eg3 : g (x 3) = x 9)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 6)
    (ef5 : f (x 5) = x 9) (_eg5 : g (x 5) = x 3)
    (ef6 : f (x 6) = x 4) (eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 1) (eg7 : g (x 7) = x 1)
    (ef8 : f (x 8) = x 2) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 3) (_eg9 : g (x 9) = x 5) : False := by
  have p := c.toPair
  have xs := c.xs
  have u1 := c.unit 1 (by decide) (by decide)
  have u2 := c.unit 2 (by decide) (by decide)
  have u3 := c.unit 3 (by decide) (by decide)
  have u4 := c.unit 4 (by decide) (by decide)
  have u5 := c.unit 5 (by decide) (by decide)
  have u6 := c.unit 6 (by decide) (by decide)
  have u7 := c.unit 7 (by decide) (by decide)
  have u8 := c.unit 8 (by decide) (by decide)
  have u9 := c.unit 9 (by decide) (by decide)
  obtain ⟨f1,F1,g1,G1,h1,H1,I1⟩ := p.frame u1 u2 (xs.monotone (show 1 ≤ 2 by decide))
  have sg1 : ∀ t ∈ Icc (x 1) (x 2), f (g t) ≤ t := c.sg 1 (by decide) (by decide)
  obtain ⟨f2,F2,g2,G2,h2,H2,I2⟩ := p.frame u2 u3 (xs.monotone (show 2 ≤ 3 by decide))
  have sg2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ f (g t) := c.sg 2 (by decide) (by decide)
  obtain ⟨f3,F3,g3,G3,h3,H3,I3⟩ := p.frame u3 u4 (xs.monotone (show 3 ≤ 4 by decide))
  have sg3 : ∀ t ∈ Icc (x 3) (x 4), f (g t) ≤ t := c.sg 3 (by decide) (by decide)
  obtain ⟨f4,F4,g4,G4,h4,H4,I4⟩ := p.frame u4 u5 (xs.monotone (show 4 ≤ 5 by decide))
  have sg4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ f (g t) := c.sg 4 (by decide) (by decide)
  obtain ⟨f5,F5,g5,G5,h5,H5,I5⟩ := p.frame u5 u6 (xs.monotone (show 5 ≤ 6 by decide))
  have sg5 : ∀ t ∈ Icc (x 5) (x 6), f (g t) ≤ t := c.sg 5 (by decide) (by decide)
  obtain ⟨f6,F6,g6,G6,h6,H6,I6⟩ := p.frame u6 u7 (xs.monotone (show 6 ≤ 7 by decide))
  have sg6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ f (g t) := c.sg 6 (by decide) (by decide)
  obtain ⟨f7,F7,g7,G7,h7,H7,I7⟩ := p.frame u7 u8 (xs.monotone (show 7 ≤ 8 by decide))
  have sg7 : ∀ t ∈ Icc (x 7) (x 8), f (g t) ≤ t := c.sg 7 (by decide) (by decide)
  obtain ⟨f8,F8,g8,G8,h8,H8,I8⟩ := p.frame u8 u9 (xs.monotone (show 8 ≤ 9 by decide))
  have sg8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ f (g t) := c.sg 8 (by decide) (by decide)
  have uA := inJ u4 u5 p.mf I4.fI.high
  have v1 : x 9 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fI.below contra) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  obtain ⟨fR,FR,gR,GR,hR,HR,IR⟩ := p.frame u9 uA v1
  have v2 : f5 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 7 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v3 : x 8 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 8 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v4 : h5 ≤ g7 := le_of_not_gt fun contra => conflict I7.gI.low (I5.gf.above contra) v2 v3
  have v5 : g7 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I7.gI.above contra) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v6 : x 1 < h2 := lt_of_lt_of_le (xs (show 1 < 2 by decide)) (I2.hI.up sg2)
  have v7 : f2 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I2.fI.above contra) (xs.monotone (show 2 ≤ 3 by decide)) le_rfl
  have v8 : x 6 ≤ F2 := le_of_not_gt fun contra => conflict (Band.point ef2).high (I2.fI.below contra) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v9 : x 1 < g5 := lt_of_not_ge fun contra => conflict I5.gI.low (I2.gf.above (lt_of_le_of_lt contra v6)) v7 v8
  have v10 : f3 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above contra) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v11 : x 6 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I3.fI.below (lt_trans contra (xs (show 6 < 8 by decide)))) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v12 : G5 ≤ H3 := le_of_not_gt fun contra => conflict I5.gI.high (I3.gf.below contra) v10 v11
  have v13 : g5 ≤ H3 := le_trans I5.gI.ord v12
  have v14 : x 1 < H3 := lt_of_lt_of_le v9 v13
  have v15 : g7 < H3 := lt_of_le_of_lt v5 v14
  have v16 : H3 ≤ h4 := le_trans (I3.hI.down sg3) (I4.hI.up sg4)
  have v17 : g7 < h4 := lt_of_lt_of_le v15 v16
  have v18 : f4 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v19 : h4 ≤ g8 := le_of_not_gt fun contra => conflict I8.gI.low (I4.gf.above contra) v18 v1
  have v20 : g7 < g8 := lt_of_lt_of_le v17 v19
  have v21 : h5 < g8 := lt_of_le_of_lt v4 v20
  have v22 : g8 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point eg8).low (I8.gI.above contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v23 : h5 < x 4 := lt_of_lt_of_le v21 v22
  have v24 : x 4 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I3.fI.below (lt_trans contra (xs (show 4 < 5 by decide)))) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v25 : x 4 < f3 := before (Band.point eg4).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 6 by decide)))) v24
  have v26 : h5 < f3 := lt_trans v23 v25
  have v27 : x 2 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I2.gf.above (lt_of_lt_of_le contra (I2.hI.up sg2))) v7 v8
  have v28 : G5 ≤ x 4 := le_of_not_gt fun contra => conflict I5.gI.high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) contra)) v10 v11
  have v29 : f2 ≤ h5 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (I2.fI.above contra) (I3.fI.above v26) le_rfl) v27 v28
  have v30 : f5 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 6 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v31 : x 7 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 7 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v32 : h5 ≤ g6 := le_of_not_gt fun contra => conflict I6.gI.low (I5.gf.above contra) v30 v31
  have v33 : x 7 < h8 := lt_of_lt_of_le (xs (show 7 < 8 by decide)) (I8.hI.up sg8)
  have v34 : x 1 ≤ F8 := le_of_not_gt fun contra => conflict (Band.point ef8).high (I8.fI.below (lt_trans contra (xs (show 1 < 2 by decide)))) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v35 : x 1 < f8 := before (Band.point eg1).low (I8.gf.above v33) v34
  have v36 : f8 ≤ x 2 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I8.fI.above contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v37 : x 2 ≤ G6 := le_of_not_gt fun contra => conflict (Band.point eg6).high (I6.gI.below contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v38 : f8 ≤ G6 := le_trans v36 v37
  have v39 : f1 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point ef2).low (I1.fI.above contra) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
  have v40 : x 7 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef1).high (I1.fI.below contra) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v41 : G6 ≤ H1 := le_of_not_gt fun contra => conflict I6.gI.high (I1.gf.below contra) v39 v40
  have v42 : f8 ≤ H1 := le_trans v38 v41
  have v43 : x 1 < H1 := lt_of_lt_of_le v35 v42
  have v44 : g7 < H1 := lt_of_le_of_lt v5 v43
  have v45 : H1 ≤ G6 := le_trans (I1.hI.down sg1) v37
  have v46 : g7 < G6 := lt_of_lt_of_le v44 v45
  have v47 : h5 < G6 := lt_of_le_of_lt v4 v46
  have v48 : G6 ≤ x 2 := le_of_not_gt fun contra => conflict I6.gI.high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) contra)) v39 v40
  have v49 : h5 < x 2 := lt_of_lt_of_le v47 v48
  have v50 : x 2 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I3.fI.below (lt_trans contra (xs (show 2 < 5 by decide)))) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v51 : x 2 < f3 := before (Band.point eg2).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 8 by decide)))) v50
  have v52 : f2 ≤ x 2 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (I2.fI.above (lt_trans v49 contra)) (I3.fI.above (lt_of_lt_of_le v49 (le_of_lt v51))) le_rfl) v27 v28
  have v53 : x 3 < h4 := lt_of_lt_of_le (xs (show 3 < 4 by decide)) (I4.hI.up sg4)
  have v54 : x 2 < h4 := lt_trans (xs (show 2 < 3 by decide)) v53
  have v55 : x 3 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra (xs (show 3 < 6 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v56 : x 2 < g4 := before I2.fI.low (I4.fg.above (lt_of_le_of_lt v52 v54)) v55
  have v57 : g6 ≤ g4 := le_of_not_gt fun contra => conflict (Band.point eg6).low (I6.gI.above (lt_trans v56 contra)) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v58 : g6 ≤ g5 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I6.gI.above (lt_trans v9 contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v59 : x 8 ≤ G1 := le_of_not_gt fun contra => conflict (Band.point eg2).high (I1.gI.below contra) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
  have v60 : H7 < x 9 := lt_of_le_of_lt (I7.hI.down sg7) (xs (show 8 < 9 by decide))
  have v61 : f7 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I7.fI.above contra) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v62 : x 2 ≤ F7 := le_of_not_gt fun contra => conflict (Band.point ef8).high (I7.fI.below contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v63 : G1 < x 9 := lt_of_not_ge fun contra => conflict I1.gI.high (I7.gf.below (lt_of_lt_of_le v60 contra)) v61 v62
  have v64 : f8 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I8.fI.above (lt_trans (xs (show 2 < 3 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v65 : x 3 ≤ F8 := le_of_not_gt fun contra => conflict (Band.point ef9).high (I8.fI.below contra) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
  have v66 : x 9 ≤ H8 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I8.gf.below contra) v64 v65
  have v67 : G1 < H8 := lt_of_lt_of_le v63 v66
  have v68 : x 8 < H8 := lt_of_le_of_lt v59 v67
  have v69 : f6 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 1 < 3 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v70 : x 3 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below (lt_trans contra (xs (show 3 < 4 by decide)))) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v71 : G1 ≤ H6 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I6.gf.below (lt_trans contra v63)) v69 v70
  have v72 : f6 ≤ x 2 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 1 < 2 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v73 : x 6 ≤ H6 := le_trans (I6.hI.up sg6) I6.hI.ord
  have v74 : x 4 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v75 : x 6 < h8 := lt_trans (xs (show 6 < 7 by decide)) v33
  have v76 : f8 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I8.fI.above (lt_trans (xs (show 2 < 4 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v77 : F8 < x 4 := beyond (Band.point eg4).low (I8.gf.above v75) v76
  have v78 : H8 ≤ H6 := le_of_not_gt fun contra => conflict I8.gf.high (Miss.join (Miss.join (I1.gI.below (lt_of_le_of_lt v71 contra)) (I6.gf.below contra) v72) ((Band.point eg4).below (lt_of_le_of_lt v73 contra)) v74) (le_of_lt v35) (le_of_lt v77)
  have v79 : x 8 < H6 := lt_of_lt_of_le v68 v78
  have v80 : H1 < x 3 := lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 3 by decide))
  have v81 : H1 < x 4 := lt_trans v80 (xs (show 3 < 4 by decide))
  have v82 : G6 < x 4 := lt_of_not_ge fun contra => conflict I6.gI.high (I1.gf.below (lt_of_lt_of_le v81 contra)) v39 v40
  have v83 : G6 ≤ G7 := le_of_not_gt fun contra => conflict (Band.point eg8).high (I7.gI.below (lt_trans contra v82)) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v84 : g6 < g7 := before I6.fg.high (I7.fg.below (lt_of_le_of_lt (I7.hI.down sg7) v79)) v83
  have v85 : g7 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I7.gI.above (lt_trans (xs (show 1 < 3 by decide)) contra)) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v86 : x 4 ≤ G7 := le_of_not_gt fun contra => conflict (Band.point eg8).high (I7.gI.below contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v87 : F3 ≤ x 8 := le_of_not_gt fun contra => conflict I3.fI.high (I7.fg.below (lt_of_le_of_lt (I7.hI.down sg7) contra)) v85 v86
  have v88 : g6 ≤ h3 := le_of_not_gt fun contra => conflict I3.gf.low (Miss.join (Miss.join (Miss.join (I4.gI.above (lt_of_lt_of_le contra v57)) (I5.gI.above (lt_of_lt_of_le contra v58)) le_rfl) (I6.gI.above contra) le_rfl) (I7.gI.above (lt_of_lt_of_le contra (le_of_lt v84))) le_rfl) (le_of_lt v25) v87
  have v89 : g3 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I3.gI.above contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v90 : f5 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v91 : x 4 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 4 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v92 : x 6 ≤ H5 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I5.gf.below contra) v90 v91
  have v93 : g3 ≤ H5 := le_trans v89 v92
  have v94 : H5 ≤ h6 := le_trans (I5.hI.down sg5) (I6.hI.up sg6)
  have v95 : g3 ≤ h6 := le_trans v93 v94
  have v96 : f6 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above contra) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v97 : x 2 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below (lt_trans contra (xs (show 2 < 4 by decide)))) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v98 : h6 ≤ g1 := le_of_not_gt fun contra => conflict I1.gI.low (I6.gf.above contra) v96 v97
  have v99 : g3 ≤ g1 := le_trans v95 v98
  have v100 : G1 ≤ G3 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I3.gI.below (lt_trans contra v63)) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v101 : h3 ≤ h1 := le_of_not_gt fun contra => conflict I1.fg.low (I3.fg.above contra) v99 v100
  have v102 : g1 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point eg1).low (I1.gI.above contra) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v103 : h3 ≤ f7 := le_of_not_gt fun contra => conflict I7.fI.low (I1.fg.above (lt_of_lt_of_le contra v101)) v102 v59
  have v104 : g6 ≤ f7 := le_trans v88 v103
  have v105 : h5 ≤ f7 := le_trans v32 v104
  have v106 : h5 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I5.gf.above contra) v2 v31
  have v107 : g7 ≤ g5 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I7.gI.above (lt_trans v9 contra)) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v108 : G5 ≤ G7 := le_trans v28 v86
  have v109 : h7 ≤ x 1 := le_of_not_gt fun contra => conflict I5.fg.low (I7.fg.above (lt_of_le_of_lt v106 contra)) v107 v108
  have v110 : f7 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I7.fI.above (lt_trans (xs (show 1 < 3 by decide)) contra)) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v111 : F7 < x 3 := beyond (Band.point eg3).high (I7.gf.below (lt_of_le_of_lt (I7.hI.down sg7) (xs (show 8 < 9 by decide)))) v110
  have v112 : x 3 < g8 := lt_of_not_ge fun contra => conflict I8.gI.low (I4.gf.above (lt_of_le_of_lt contra v53)) v18 v1
  have v113 : f5 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 8 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v114 : x 9 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v115 : G8 ≤ H5 := le_of_not_gt fun contra => conflict I8.gI.high (I5.gf.below contra) v113 v114
  have v116 : g8 ≤ H5 := le_trans I8.gI.ord v115
  have v117 : x 3 < H5 := lt_of_lt_of_le v112 v116
  have v118 : F7 < H5 := lt_trans v111 v117
  have v119 : F7 < x 6 := lt_of_lt_of_le v118 (I5.hI.down sg5)
  have v120 : F7 < F2 := lt_of_lt_of_le v119 v8
  have v121 : f7 < f2 := before I7.gf.low (I2.gf.above (lt_of_le_of_lt v109 v6)) (le_of_lt v120)
  have clash : f2 ≤ f7 := le_trans v29 v105
  exact not_lt_of_ge clash v121

end OMA.Mo200568Bounds

namespace OMA.Mo200568Bounds

open Set

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem exclude6 {f g x} (c : Config 9 f g x)
    (ef1 : f (x 1) = x 7) (eg1 : g (x 1) = x 9)
    (ef2 : f (x 2) = x 6) (eg2 : g (x 2) = x 8)
    (ef3 : f (x 3) = x 5) (eg3 : g (x 3) = x 7)
    (ef4 : f (x 4) = x 8) (eg4 : g (x 4) = x 6)
    (ef5 : f (x 5) = x 9) (eg5 : g (x 5) = x 3)
    (ef6 : f (x 6) = x 4) (_eg6 : g (x 6) = x 2)
    (ef7 : f (x 7) = x 3) (eg7 : g (x 7) = x 1)
    (ef8 : f (x 8) = x 2) (eg8 : g (x 8) = x 4)
    (ef9 : f (x 9) = x 1) (eg9 : g (x 9) = x 5) : False := by
  have p := c.toPair
  have xs := c.xs
  have u1 := c.unit 1 (by decide) (by decide)
  have u2 := c.unit 2 (by decide) (by decide)
  have u3 := c.unit 3 (by decide) (by decide)
  have u4 := c.unit 4 (by decide) (by decide)
  have u5 := c.unit 5 (by decide) (by decide)
  have u6 := c.unit 6 (by decide) (by decide)
  have u7 := c.unit 7 (by decide) (by decide)
  have u8 := c.unit 8 (by decide) (by decide)
  have u9 := c.unit 9 (by decide) (by decide)
  obtain ⟨f1,F1,g1,G1,h1,H1,I1⟩ := p.frame u1 u2 (xs.monotone (show 1 ≤ 2 by decide))
  have sg1 : ∀ t ∈ Icc (x 1) (x 2), f (g t) ≤ t := c.sg 1 (by decide) (by decide)
  obtain ⟨f2,F2,g2,G2,h2,H2,I2⟩ := p.frame u2 u3 (xs.monotone (show 2 ≤ 3 by decide))
  have sg2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ f (g t) := c.sg 2 (by decide) (by decide)
  obtain ⟨f3,F3,g3,G3,h3,H3,I3⟩ := p.frame u3 u4 (xs.monotone (show 3 ≤ 4 by decide))
  have sg3 : ∀ t ∈ Icc (x 3) (x 4), f (g t) ≤ t := c.sg 3 (by decide) (by decide)
  obtain ⟨f4,F4,g4,G4,h4,H4,I4⟩ := p.frame u4 u5 (xs.monotone (show 4 ≤ 5 by decide))
  have sg4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ f (g t) := c.sg 4 (by decide) (by decide)
  obtain ⟨f5,F5,g5,G5,h5,H5,I5⟩ := p.frame u5 u6 (xs.monotone (show 5 ≤ 6 by decide))
  have sg5 : ∀ t ∈ Icc (x 5) (x 6), f (g t) ≤ t := c.sg 5 (by decide) (by decide)
  obtain ⟨f6,F6,g6,G6,h6,H6,I6⟩ := p.frame u6 u7 (xs.monotone (show 6 ≤ 7 by decide))
  have sg6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ f (g t) := c.sg 6 (by decide) (by decide)
  obtain ⟨f7,F7,g7,G7,h7,H7,I7⟩ := p.frame u7 u8 (xs.monotone (show 7 ≤ 8 by decide))
  have sg7 : ∀ t ∈ Icc (x 7) (x 8), f (g t) ≤ t := c.sg 7 (by decide) (by decide)
  obtain ⟨f8,F8,g8,G8,h8,H8,I8⟩ := p.frame u8 u9 (xs.monotone (show 8 ≤ 9 by decide))
  have sg8 : ∀ t ∈ Icc (x 8) (x 9), t ≤ f (g t) := c.sg 8 (by decide) (by decide)
  have uA := inJ u4 u5 p.mf I4.fI.high
  have v1 : x 9 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fI.below contra) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  obtain ⟨fR,FR,gR,GR,hR,HR,IR⟩ := p.frame u9 uA v1
  have v2 : f5 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 7 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v3 : x 8 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 8 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v4 : h5 ≤ g7 := le_of_not_gt fun contra => conflict I7.gI.low (I5.gf.above contra) v2 v3
  have v5 : g7 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I7.gI.above contra) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v6 : x 1 < h2 := lt_of_lt_of_le (xs (show 1 < 2 by decide)) (I2.hI.up sg2)
  have v7 : f2 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I2.fI.above contra) (xs.monotone (show 2 ≤ 3 by decide)) le_rfl
  have v8 : x 6 ≤ F2 := le_of_not_gt fun contra => conflict (Band.point ef2).high (I2.fI.below contra) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v9 : x 1 < g5 := lt_of_not_ge fun contra => conflict I5.gI.low (I2.gf.above (lt_of_le_of_lt contra v6)) v7 v8
  have v10 : f3 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above contra) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v11 : x 6 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I3.fI.below (lt_trans contra (xs (show 6 < 8 by decide)))) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v12 : G5 ≤ H3 := le_of_not_gt fun contra => conflict I5.gI.high (I3.gf.below contra) v10 v11
  have v13 : g5 ≤ H3 := le_trans I5.gI.ord v12
  have v14 : x 1 < H3 := lt_of_lt_of_le v9 v13
  have v15 : g7 < H3 := lt_of_le_of_lt v5 v14
  have v16 : H3 ≤ h4 := le_trans (I3.hI.down sg3) (I4.hI.up sg4)
  have v17 : g7 < h4 := lt_of_lt_of_le v15 v16
  have v18 : f4 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v19 : h4 ≤ g8 := le_of_not_gt fun contra => conflict I8.gI.low (I4.gf.above contra) v18 v1
  have v20 : g7 < g8 := lt_of_lt_of_le v17 v19
  have v21 : h5 < g8 := lt_of_le_of_lt v4 v20
  have v22 : g8 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point eg8).low (I8.gI.above contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v23 : h5 < x 4 := lt_of_lt_of_le v21 v22
  have v24 : x 4 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I3.fI.below (lt_trans contra (xs (show 4 < 5 by decide)))) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v25 : x 4 < f3 := before (Band.point eg4).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 6 by decide)))) v24
  have v26 : h5 < f3 := lt_trans v23 v25
  have v27 : x 2 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I2.gf.above (lt_of_lt_of_le contra (I2.hI.up sg2))) v7 v8
  have v28 : G5 ≤ x 4 := le_of_not_gt fun contra => conflict I5.gI.high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) contra)) v10 v11
  have v29 : f2 ≤ h5 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (I2.fI.above contra) (I3.fI.above v26) le_rfl) v27 v28
  have v30 : f5 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v31 : x 4 ≤ G7 := le_of_not_gt fun contra => conflict (Band.point eg8).high (I7.gI.below contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v32 : f5 ≤ G7 := le_trans v30 v31
  have v33 : f3 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above (lt_trans (xs (show 5 < 7 by decide)) contra)) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v34 : x 8 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I3.fI.below contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v35 : G7 ≤ x 4 := le_of_not_gt fun contra => conflict I7.gI.high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) contra)) v33 v34
  have v36 : G7 < f3 := lt_of_le_of_lt v35 v25
  have v37 : f5 < f3 := lt_of_le_of_lt v32 v36
  have v38 : f3 ≤ x 9 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above (lt_trans (xs (show 5 < 9 by decide)) contra)) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v39 : F3 < x 9 := beyond (Band.point eg9).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide)))) v38
  have v40 : x 9 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v41 : F3 < F5 := lt_of_lt_of_le v39 v40
  have v42 : h5 ≤ h3 := le_of_not_gt fun contra => conflict I3.gf.low (I5.gf.above contra) (le_of_lt v37) (le_of_lt v41)
  have v43 : f2 ≤ h3 := le_trans v29 v42
  have v44 : x 5 ≤ F1 := le_of_not_gt fun contra => conflict (Band.point ef1).high (I1.fI.below (lt_trans contra (xs (show 5 < 7 by decide)))) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v45 : x 5 < f1 := before (Band.point eg5).high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 3 by decide)))) v44
  have v46 : f3 < f1 := lt_of_le_of_lt v10 v45
  have v47 : f1 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef1).low (I1.fI.above (lt_trans (xs (show 7 < 8 by decide)) contra)) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v48 : F1 < x 8 := beyond (Band.point eg8).high (I1.gf.below (lt_of_le_of_lt (I1.hI.down sg1) (xs (show 2 < 4 by decide)))) v47
  have v49 : x 8 ≤ G2 := le_of_not_gt fun contra => conflict (Band.point eg2).high (I2.gI.below contra) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v50 : F1 < G2 := lt_of_lt_of_le v48 v49
  have v51 : f7 ≤ x 2 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I7.fI.above contra) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v52 : x 3 ≤ F7 := le_of_not_gt fun contra => conflict (Band.point ef7).high (I7.fI.below contra) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v53 : G2 ≤ x 8 := le_of_not_gt fun contra => conflict I2.gI.high (I7.gf.below (lt_of_le_of_lt (I7.hI.down sg7) contra)) v51 v52
  have v54 : G2 ≤ F3 := le_trans v53 v34
  have v55 : F1 < F3 := lt_of_lt_of_le v50 v54
  have v56 : h3 ≤ h1 := le_of_not_gt fun contra => conflict I1.gf.low (I3.gf.above contra) (le_of_lt v46) (le_of_lt v55)
  have v57 : f2 ≤ h1 := le_trans v43 v56
  have v58 : g1 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point eg2).low (I1.gI.above contra) (xs.monotone (show 1 ≤ 2 by decide)) le_rfl
  have v59 : x 9 ≤ G1 := le_of_not_gt fun contra => conflict (Band.point eg1).high (I1.gI.below contra) le_rfl (xs.monotone (show 1 ≤ 2 by decide))
  have v60 : h1 ≤ f8 := le_of_not_gt fun contra => conflict I8.fI.low (I1.fg.above contra) v58 v59
  have v61 : f2 ≤ f8 := le_trans v57 v60
  have v62 : x 7 < h8 := lt_of_lt_of_le (xs (show 7 < 8 by decide)) (I8.hI.up sg8)
  have v63 : f8 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I8.fI.above (lt_trans (xs (show 2 < 3 by decide)) contra)) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v64 : F8 < x 3 := beyond (Band.point eg3).low (I8.gf.above v62) v63
  have v65 : x 3 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 3 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v66 : x 3 < f5 := before (Band.point eg3).high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 7 by decide)))) v65
  have v67 : H3 < x 5 := lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide))
  have v68 : H3 < x 6 := lt_trans v67 (xs (show 5 < 6 by decide))
  have v69 : G7 < x 6 := lt_of_not_ge fun contra => conflict I7.gI.high (I3.gf.below (lt_of_lt_of_le v68 contra)) v33 v34
  have v70 : x 4 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 4 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v71 : x 6 ≤ H5 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I5.gf.below contra) v30 v70
  have v72 : G7 < H5 := lt_of_lt_of_le v69 v71
  have v73 : x 4 < H5 := lt_of_le_of_lt v31 v72
  have v74 : g8 < H5 := lt_of_le_of_lt v22 v73
  have v75 : H5 ≤ h6 := le_trans (I5.hI.down sg5) (I6.hI.up sg6)
  have v76 : g8 < h6 := lt_of_lt_of_le v74 v75
  have v77 : h4 < h6 := lt_of_le_of_lt v19 v76
  have v78 : f6 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 3 < 4 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v79 : x 4 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v80 : h6 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I6.gf.above contra) v78 v79
  have v81 : h4 < x 6 := lt_of_lt_of_le v77 v80
  have v82 : x 6 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v83 : h4 < G4 := lt_of_lt_of_le v81 v82
  have v84 : x 4 < G4 := lt_of_le_of_lt (I4.hI.up sg4) v83
  have v85 : f5 < G4 := lt_of_le_of_lt v30 v84
  have v86 : x 5 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 5 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v87 : G4 ≤ x 6 := le_of_not_gt fun contra => conflict I4.gI.high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v30 v86
  have v88 : f5 < x 6 := lt_of_lt_of_le v85 v87
  have v89 : f5 < F2 := lt_of_lt_of_le v88 v8
  have v90 : x 3 < F2 := lt_trans v66 v89
  have v91 : F8 < F2 := lt_trans v64 v90
  have v92 : x 5 < h6 := lt_of_lt_of_le (xs (show 5 < 6 by decide)) (I6.hI.up sg6)
  have v93 : x 4 < h6 := lt_trans (xs (show 4 < 5 by decide)) v92
  have v94 : x 3 < h6 := lt_trans (xs (show 3 < 4 by decide)) v93
  have v95 : f6 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I6.fI.above (lt_trans (xs (show 4 < 5 by decide)) contra)) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v96 : F6 < x 5 := beyond (Band.point eg5).low (I6.gf.above v94) v95
  have v97 : x 5 ≤ G8 := le_of_not_gt fun contra => conflict (Band.point eg9).high (I8.gI.below contra) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
  have v98 : f5 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 8 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v99 : G8 ≤ H5 := le_of_not_gt fun contra => conflict I8.gI.high (I5.gf.below contra) v98 v40
  have v100 : x 6 < h8 := lt_trans (xs (show 6 < 7 by decide)) v62
  have v101 : H5 < h8 := lt_of_le_of_lt (I5.hI.down sg5) v100
  have v102 : G8 < h8 := lt_of_le_of_lt v99 v101
  have v103 : f8 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point ef9).low (I8.fI.above contra) (xs.monotone (show 8 ≤ 9 by decide)) le_rfl
  have v104 : x 2 ≤ F8 := le_of_not_gt fun contra => conflict (Band.point ef8).high (I8.fI.below contra) le_rfl (xs.monotone (show 8 ≤ 9 by decide))
  have v105 : h8 ≤ g1 := le_of_not_gt fun contra => conflict I1.gI.low (I8.gf.above contra) v103 v104
  have v106 : G8 < g1 := lt_of_lt_of_le v102 v105
  have v107 : G8 < G1 := lt_of_lt_of_le v106 I1.gI.ord
  have v108 : x 5 < G1 := lt_of_le_of_lt v97 v107
  have v109 : F6 < G1 := lt_trans v96 v108
  have v110 : G1 ≤ H8 := le_of_not_gt fun contra => conflict I1.gI.high (I8.gf.below contra) v103 v104
  have v111 : F6 < H8 := lt_of_lt_of_le v109 v110
  have v112 : g4 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans (xs (show 3 < 5 by decide)) contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v113 : x 5 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra (xs (show 5 < 6 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v114 : x 9 ≤ H4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fg.below contra) v112 v113
  have v115 : H7 < x 9 := lt_of_le_of_lt (I7.hI.down sg7) (xs (show 8 < 9 by decide))
  have v116 : x 3 < h4 := lt_of_lt_of_le (xs (show 3 < 4 by decide)) (I4.hI.up sg4)
  have v117 : g5 ≤ h4 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gI.above (lt_trans v116 contra)) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v118 : g5 ≤ g8 := le_of_not_gt fun contra => conflict I8.gI.low (I4.gf.above (lt_of_lt_of_le contra v117)) v18 v1
  have v119 : g8 ≤ H5 := le_trans I8.gI.ord v99
  have v120 : g5 ≤ H5 := le_trans v118 v119
  have v121 : H5 < x 7 := lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 7 by decide))
  have v122 : g5 < x 7 := lt_of_le_of_lt v120 v121
  have v123 : x 2 < h4 := lt_trans (xs (show 2 < 3 by decide)) v116
  have v124 : x 1 < h4 := lt_trans (xs (show 1 < 2 by decide)) v123
  have v125 : x 7 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fI.below (lt_trans contra (xs (show 7 < 8 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v126 : x 7 < f4 := before (Band.point eg7).low (I4.gf.above v124) v125
  have v127 : g5 < f4 := lt_trans v122 v126
  have v128 : x 2 < f4 := lt_of_le_of_lt v27 v127
  have v129 : f7 < f4 := lt_of_le_of_lt v51 v128
  have v130 : F7 < F4 := beyond I4.gf.high (I7.gf.below (lt_of_lt_of_le v115 v114)) (le_of_lt v129)
  have v131 : F4 ≤ H8 := le_of_not_gt fun contra => conflict I4.fI.high (I8.fg.below contra) v22 v97
  have v132 : F7 < H8 := lt_of_lt_of_le v130 v131
  have v133 : x 7 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I3.fI.below (lt_trans contra (xs (show 7 < 8 by decide)))) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v134 : h3 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I3.gf.above contra) v33 v133
  have v135 : g2 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point eg3).low (I2.gI.above contra) (xs.monotone (show 2 ≤ 3 by decide)) le_rfl
  have v136 : f6 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above contra) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v137 : x 6 ≤ g3 := le_of_not_gt fun contra => conflict I3.gI.low (I6.gf.above (lt_of_lt_of_le contra (I6.hI.up sg6))) v136 v79
  have v138 : H7 ≤ G2 := le_trans (I7.hI.down sg7) v49
  have v139 : f7 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef8).low (I7.fI.above (lt_trans (xs (show 2 < 3 by decide)) contra)) (xs.monotone (show 7 ≤ 8 by decide)) le_rfl
  have v140 : x 7 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 7 < 9 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v141 : h5 ≤ x 1 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I5.gf.above contra) v2 v140
  have v142 : g7 ≤ g5 := le_of_not_gt fun contra => conflict (Band.point eg7).low (I7.gI.above (lt_trans v9 contra)) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v143 : G5 ≤ G7 := le_trans v28 v31
  have v144 : h7 ≤ x 1 := le_of_not_gt fun contra => conflict I5.fg.low (I7.fg.above (lt_of_le_of_lt v141 contra)) v142 v143
  have v145 : x 4 ≤ F2 := le_of_not_gt fun contra => conflict (Band.point ef2).high (I2.fI.below (lt_trans contra (xs (show 4 < 6 by decide)))) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v146 : x 1 ≤ F7 := le_of_not_gt fun contra => conflict (Band.point ef7).high (I7.fI.below (lt_trans contra (xs (show 1 < 3 by decide)))) le_rfl (xs.monotone (show 7 ≤ 8 by decide))
  have v147 : x 1 < f7 := before (Band.point eg1).high (I7.gf.below (lt_of_le_of_lt (I7.hI.down sg7) (xs (show 8 < 9 by decide)))) v146
  have v148 : h5 < f7 := lt_of_le_of_lt v141 v147
  have v149 : f7 < f5 := lt_of_le_of_lt v139 v66
  have v150 : f7 < x 4 := lt_of_lt_of_le v149 v30
  have v151 : f7 < f3 := lt_trans v150 v25
  have v152 : f2 ≤ f7 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (I2.fI.above (lt_trans v148 contra)) (I3.fI.above (lt_of_lt_of_le v148 (le_of_lt v151))) le_rfl) v27 v28
  have v153 : x 4 < F7 := beyond I7.gf.low (Miss.join (I2.gf.above (lt_of_le_of_lt v144 v6)) ((Band.point eg4).above (lt_of_le_of_lt v144 (xs (show 1 < 6 by decide)))) v145) v152
  have v154 : G3 ≤ G2 := le_of_not_gt fun contra => conflict I3.gI.high (I7.gf.below (lt_of_le_of_lt v138 contra)) v139 (le_of_lt v153)
  have v155 : f6 ≤ x 1 := le_of_not_gt fun contra => conflict I3.fg.low (Miss.join (I6.fI.above (lt_of_le_of_lt v134 contra)) (I2.fg.above (lt_of_le_of_lt v134 v6)) v135) v137 v154
  have v156 : x 7 ≤ G2 := le_of_not_gt fun contra => conflict (Band.point eg2).high (I2.gI.below (lt_trans contra (xs (show 7 < 8 by decide)))) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v157 : x 6 < g2 := before I6.fI.low (I2.fg.above (lt_of_le_of_lt v155 v6)) v156
  have v158 : H2 < H8 := lt_of_not_ge fun contra => conflict I2.fg.high (Miss.join (I6.fI.below (lt_of_lt_of_le v111 contra)) (I7.fI.below (lt_of_lt_of_le v132 contra)) le_rfl) (le_of_lt v157) v53
  have clash : H8 ≤ H2 := le_of_not_gt fun contra => conflict I8.gf.high (I2.gf.below contra) v61 (le_of_lt v91)
  exact not_lt_of_ge clash v158

end OMA.Mo200568Bounds

namespace OMA.Mo200568Bounds

open Set

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem exclude10 {f g x} (c : Config 9 f g x)
    (_ef1 : f (x 1) = x 9) (_eg1 : g (x 1) = x 9)
    (ef2 : f (x 2) = x 8) (_eg2 : g (x 2) = x 8)
    (ef3 : f (x 3) = x 5) (eg3 : g (x 3) = x 7)
    (ef4 : f (x 4) = x 6) (eg4 : g (x 4) = x 6)
    (ef5 : f (x 5) = x 7) (eg5 : g (x 5) = x 3)
    (ef6 : f (x 6) = x 4) (eg6 : g (x 6) = x 4)
    (ef7 : f (x 7) = x 3) (eg7 : g (x 7) = x 5)
    (_ef8 : f (x 8) = x 2) (eg8 : g (x 8) = x 2)
    (_ef9 : f (x 9) = x 1) (_eg9 : g (x 9) = x 1) : False := by
  have p := c.toPair
  have xs := c.xs
  have u1 := c.unit 1 (by decide) (by decide)
  have u2 := c.unit 2 (by decide) (by decide)
  have u3 := c.unit 3 (by decide) (by decide)
  have u4 := c.unit 4 (by decide) (by decide)
  have u5 := c.unit 5 (by decide) (by decide)
  have u6 := c.unit 6 (by decide) (by decide)
  have u7 := c.unit 7 (by decide) (by decide)
  have u8 := c.unit 8 (by decide) (by decide)
  have u9 := c.unit 9 (by decide) (by decide)
  obtain ⟨f1,F1,g1,G1,h1,H1,I1⟩ := p.frame u1 u2 (xs.monotone (show 1 ≤ 2 by decide))
  obtain ⟨f2,F2,g2,G2,h2,H2,I2⟩ := p.frame u2 u3 (xs.monotone (show 2 ≤ 3 by decide))
  have sg2 : ∀ t ∈ Icc (x 2) (x 3), t ≤ f (g t) := c.sg 2 (by decide) (by decide)
  obtain ⟨f3,F3,g3,G3,h3,H3,I3⟩ := p.frame u3 u4 (xs.monotone (show 3 ≤ 4 by decide))
  have sg3 : ∀ t ∈ Icc (x 3) (x 4), f (g t) ≤ t := c.sg 3 (by decide) (by decide)
  obtain ⟨f4,F4,g4,G4,h4,H4,I4⟩ := p.frame u4 u5 (xs.monotone (show 4 ≤ 5 by decide))
  have sg4 : ∀ t ∈ Icc (x 4) (x 5), t ≤ f (g t) := c.sg 4 (by decide) (by decide)
  obtain ⟨f5,F5,g5,G5,h5,H5,I5⟩ := p.frame u5 u6 (xs.monotone (show 5 ≤ 6 by decide))
  have sg5 : ∀ t ∈ Icc (x 5) (x 6), f (g t) ≤ t := c.sg 5 (by decide) (by decide)
  obtain ⟨f6,F6,g6,G6,h6,H6,I6⟩ := p.frame u6 u7 (xs.monotone (show 6 ≤ 7 by decide))
  have sg6 : ∀ t ∈ Icc (x 6) (x 7), t ≤ f (g t) := c.sg 6 (by decide) (by decide)
  obtain ⟨f7,F7,g7,G7,h7,H7,I7⟩ := p.frame u7 u8 (xs.monotone (show 7 ≤ 8 by decide))
  have sg7 : ∀ t ∈ Icc (x 7) (x 8), f (g t) ≤ t := c.sg 7 (by decide) (by decide)
  obtain ⟨f8,F8,g8,G8,h8,H8,I8⟩ := p.frame u8 u9 (xs.monotone (show 8 ≤ 9 by decide))
  have uA := inJ u4 u5 p.mf I4.fI.high
  have v1 : x 7 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fI.below contra) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  obtain ⟨fR,FR,gR,GR,hR,HR,IR⟩ := p.frame u7 uA v1
  have v2 : x 3 < h4 := lt_of_lt_of_le (xs (show 3 < 4 by decide)) (I4.hI.up sg4)
  have v3 : x 2 < h4 := lt_trans (xs (show 2 < 3 by decide)) v2
  have v4 : f4 ≤ x 8 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above (lt_trans (xs (show 6 < 8 by decide)) contra)) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v5 : F4 < x 8 := beyond (Band.point eg8).low (I4.gf.above v3) v4
  have sgR : ∀ t ∈ Icc (x 7) F4, f (g t) ≤ t := fun t ht => sg7 t ⟨ht.1,ht.2.trans (le_of_lt v5)⟩
  have uB := inJ u5 u6 p.mg I5.gI.low
  have v6 : g5 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gI.above contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  obtain ⟨fL,FL,gL,GLeft,hL,HL,IL⟩ := p.frame uB u3 v6
  have v7 : f2 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I2.fI.above contra) (xs.monotone (show 2 ≤ 3 by decide)) le_rfl
  have v8 : x 6 ≤ F2 := le_of_not_gt fun contra => conflict (Band.point ef2).high (I2.fI.below (lt_trans contra (xs (show 6 < 8 by decide)))) le_rfl (xs.monotone (show 2 ≤ 3 by decide))
  have v9 : x 2 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I2.gf.above (lt_of_lt_of_le contra (I2.hI.up sg2))) v7 v8
  have sgL : ∀ t ∈ Icc g5 (x 3), t ≤ f (g t) := fun t ht => sg2 t ⟨le_trans v9 ht.1,ht.2⟩
  have split0 : g5 < fR := by
    apply lt_of_not_ge
    intro opp
    have v10 : f3 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above contra) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
    have v11 : x 6 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I3.fI.below contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
    have v12 : h3 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I3.gf.above contra) v10 v11
    have v13 : f5 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 5 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
    have v14 : x 5 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 5 < 7 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
    have v15 : h5 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gf.above contra) v13 v14
    have v16 : x 3 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I3.fI.below (lt_trans contra (xs (show 3 < 5 by decide)))) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
    have v17 : x 3 < f3 := before (Band.point eg3).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 7 by decide)))) v16
    have v18 : G5 ≤ x 4 := le_of_not_gt fun contra => conflict I5.gI.high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) contra)) v10 v11
    have v19 : g5 < x 3 := before I5.fg.low (I3.fI.above (lt_of_le_of_lt v15 v17)) v18
    have v20 : x 2 ≤ G5 := le_of_not_gt fun contra => conflict (Band.point eg5).high (I5.gI.below (lt_trans contra (xs (show 2 < 3 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
    have v21 : x 2 < g5 := before (Band.point ef2).high (I5.fg.below (lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 8 by decide)))) v20
    have v22 : g5 < hL := IL.hI.strictUp sgL (c.thin rfl _ uB (by
      rintro ⟨k,hk,e⟩
      rcases le_or_gt 3 k with h | h
      · exact v19.not_ge (e ▸ xs.monotone h : x 3 ≤ g5)
      · exact v21.not_ge (e ▸ xs.monotone (show k ≤ 2 by omega) : g5 ≤ x 2)))
    have v23 : h3 < hL := lt_of_le_of_lt v12 v22
    have v24 : f5 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
    have v25 : x 4 ≤ G5 := le_of_not_gt fun contra => conflict (Band.point eg6).high (I5.gI.below contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
    have v26 : f5 ≤ G5 := le_trans v24 v25
    have v27 : x 4 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I3.fI.below (lt_trans contra (xs (show 4 < 5 by decide)))) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
    have v28 : x 4 < f3 := before (Band.point eg4).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 6 by decide)))) v27
    have v29 : G5 < f3 := lt_of_le_of_lt v18 v28
    have v30 : f5 < f3 := lt_of_le_of_lt v26 v29
    have v31 : f3 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above (lt_trans (xs (show 5 < 7 by decide)) contra)) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
    have v32 : F3 < x 7 := beyond (Band.point eg7).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide)))) v31
    have v33 : x 7 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
    have v34 : F3 < F5 := lt_of_lt_of_le v32 v33
    have v35 : h5 ≤ h3 := le_of_not_gt fun contra => conflict I3.gf.low (I5.gf.above contra) (le_of_lt v30) (le_of_lt v34)
    have v36 : g3 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I3.gI.above (lt_trans (xs (show 6 < 7 by decide)) contra)) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
    have v37 : g6 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point eg6).low (I6.gI.above contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
    have v38 : x 5 ≤ G6 := le_of_not_gt fun contra => conflict (Band.point eg7).high (I6.gI.below contra) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
    have v39 : F4 ≤ H6 := le_of_not_gt fun contra => conflict I4.fI.high (I6.fg.below contra) v37 v38
    have v40 : f4 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
    have v41 : x 3 < g6 := lt_of_not_ge fun contra => conflict I6.gI.low (I4.gf.above (lt_of_le_of_lt contra v2)) v40 v1
    have v42 : g4 ≤ g6 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans v41 contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
    have v43 : f5 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 6 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
    have v44 : G6 ≤ x 6 := le_of_not_gt fun contra => conflict I6.gI.high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v43 v33
    have v45 : x 6 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
    have v46 : G6 ≤ G4 := le_trans v44 v45
    have v47 : H6 ≤ H4 := le_of_not_gt fun contra => conflict I6.fg.high (I4.fg.below contra) v42 v46
    have v48 : H5 < x 7 := lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 7 by decide))
    have v49 : G4 < x 7 := lt_of_not_ge fun contra => conflict I4.gI.high (I5.gf.below (lt_of_lt_of_le v48 contra)) v24 v14
    have v50 : f6 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above contra) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
    have v51 : x 3 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below (lt_trans contra (xs (show 3 < 4 by decide)))) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
    have v52 : x 7 ≤ H6 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I6.gf.below contra) v50 v51
    have v53 : G4 < H6 := lt_of_lt_of_le v49 v52
    have v54 : x 6 < H6 := lt_of_le_of_lt v45 v53
    have v55 : H5 < H6 := lt_of_le_of_lt (I5.hI.down sg5) v54
    have v56 : H3 < x 5 := lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide))
    have v57 : G5 < x 5 := lt_of_not_ge fun contra => conflict I5.gI.high (I3.gf.below (lt_of_lt_of_le v56 contra)) v10 v11
    have v58 : x 5 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fI.below (lt_trans contra (xs (show 5 < 6 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
    have v59 : x 5 < f4 := before (Band.point eg5).low (I4.gf.above v2) v58
    have v60 : G5 < f4 := lt_trans v57 v59
    have v61 : f5 < f4 := lt_of_le_of_lt v26 v60
    have v62 : H6 ≤ GR := le_of_not_gt fun contra => conflict I4.gf.high (Miss.join (I5.gf.below (lt_of_lt_of_le v55 v47)) (IR.gI.below (lt_of_lt_of_le contra v47)) v33) (le_of_lt v61) le_rfl
    have v63 : F4 ≤ GR := le_trans v39 v62
    have v64 : H5 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fI.below (lt_trans contra v48)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
    have v65 : x 3 ≤ G5 := le_of_not_gt fun contra => conflict (Band.point eg6).high (I5.gI.below (lt_trans contra (xs (show 3 < 4 by decide)))) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
    have v66 : FL ≤ F4 := le_of_not_gt fun contra => conflict IL.fI.high (I5.fg.below (lt_of_le_of_lt v64 contra)) le_rfl v65
    have v67 : f4 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above (lt_trans (xs (show 6 < 7 by decide)) contra)) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
    have v68 : x 5 ≤ H4 := le_of_not_gt fun contra => conflict (Band.point eg7).high (I4.gf.below contra) v67 v1
    have v69 : F3 < F4 := beyond I4.gf.high (Miss.join ((Band.point eg5).below (lt_of_lt_of_le (xs (show 3 < 5 by decide)) v68)) (I3.gf.below (lt_of_lt_of_le v56 v68)) v10) (le_of_lt v59)
    have v70 : g4 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans (xs (show 3 < 5 by decide)) contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
    have v71 : x 5 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra (xs (show 5 < 6 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
    have v72 : x 7 ≤ H4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fg.below contra) v70 v71
    have v73 : F5 < F4 := beyond I4.gf.high (I5.gf.below (lt_of_lt_of_le v48 v72)) (le_of_lt v61)
    have v74 : H3 < x 6 := lt_trans v56 (xs (show 5 < 6 by decide))
    have v75 : H3 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra v74)) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
    have v76 : G5 ≤ G4 := le_of_not_gt fun contra => conflict I5.gI.high (I3.gf.below (lt_of_le_of_lt v75 contra)) v10 v11
    have v77 : g5 < g4 := before I5.fg.low (I4.fg.above (lt_of_le_of_lt v15 v2)) v76
    have v78 : G4 ≤ x 6 := le_of_not_gt fun contra => conflict I4.gI.high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v24 v14
    have v79 : H4 ≤ F4 := le_of_not_gt fun contra => conflict I4.fg.high (Miss.join (Miss.join (Miss.join (IL.fI.below (lt_of_le_of_lt v66 contra)) (I3.fI.below (lt_of_le_of_lt (le_of_lt v69) contra)) le_rfl) (I4.fI.below contra) le_rfl) (I5.fI.below (lt_of_le_of_lt (le_of_lt v73) contra)) le_rfl) (le_of_lt v77) v78
    have v80 : H4 ≤ H6 := le_of_not_gt fun contra => conflict I4.fI.high (I6.fg.below (lt_of_lt_of_le contra v79)) v37 v38
    have v81 : GR ≤ H6 := le_of_not_gt fun contra => conflict IR.gI.high (I4.gf.below (lt_of_le_of_lt v80 contra)) v67 le_rfl
    have v82 : x 3 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 3 < 7 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
    have v83 : x 3 < f5 := before (Band.point eg3).high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 7 by decide)))) v82
    have v84 : h5 < f5 := lt_of_le_of_lt v15 v83
    have v85 : h5 < x 4 := lt_of_lt_of_le v84 v24
    have v86 : h5 < f3 := lt_trans v85 v28
    have v87 : fL ≤ h5 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above contra) (I3.fI.above v86) le_rfl) le_rfl v18
    have v88 : x 6 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 6 < 7 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
    have v89 : h5 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I5.gf.above contra) v13 v88
    have v90 : x 5 ≤ FL := le_of_not_gt fun contra => conflict (Band.point ef3).high (IL.fI.below contra) v6 le_rfl
    have v91 : fL ≤ f3 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above (lt_trans v86 contra)) (I3.fI.above v86) le_rfl) le_rfl v18
    have v92 : F3 ≤ x 6 := le_of_not_gt fun contra => conflict I3.fI.high (I5.fg.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v6 v25
    have v93 : g5 ≤ h3 := le_of_not_gt fun contra => conflict I3.gf.low (Miss.join (IL.gf.above (lt_of_lt_of_le contra (IL.hI.up sgL))) (I5.gI.above contra) v90) v91 v92
    have v94 : g3 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I3.gI.above contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
    have v95 : x 7 ≤ G3 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I3.gI.below contra) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
    have v96 : h3 ≤ f6 := le_of_not_gt fun contra => conflict I6.fI.low (I3.fg.above contra) v94 v95
    have v97 : g5 ≤ f6 := le_trans v93 v96
    have v98 : h5 ≤ f6 := le_trans v89 v97
    have v99 : fL ≤ f6 := le_trans v87 v98
    have v100 : x 5 < h6 := lt_of_lt_of_le (xs (show 5 < 6 by decide)) (I6.hI.up sg6)
    have v101 : x 4 < h6 := lt_trans (xs (show 4 < 5 by decide)) v100
    have v102 : x 3 < h6 := lt_trans (xs (show 3 < 4 by decide)) v101
    have v103 : f6 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I6.fI.above (lt_trans (xs (show 4 < 5 by decide)) contra)) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
    have v104 : F6 < x 5 := beyond (Band.point eg5).low (I6.gf.above v102) v103
    have v105 : F6 ≤ FL := le_of_not_gt fun contra => conflict (Band.point ef3).high (IL.fI.below (lt_trans contra v104)) v6 le_rfl
    have v106 : GR ≤ HL := le_of_not_gt fun contra => conflict I6.gf.high (IL.gf.below (lt_of_lt_of_le contra v81)) v99 v105
    have v107 : F4 ≤ HL := le_trans v63 v106
    have v108 : x 6 ≤ H6 := le_trans (I6.hI.up sg6) I6.hI.ord
    have v109 : H5 ≤ H6 := le_trans (I5.hI.down sg5) v108
    have v110 : FL ≤ H6 := le_of_not_gt fun contra => conflict IL.fI.high (I5.fg.below (lt_of_le_of_lt v109 contra)) le_rfl v65
    have v111 : g4 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above contra) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
    have v112 : HR ≤ H6 := le_trans (IR.hI.down sgR) v39
    have v113 : gR ≤ h6 := le_of_not_gt fun contra => conflict (Band.point eg7).low (IR.gI.above (lt_trans v100 contra)) le_rfl v1
    have v114 : f6 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above (lt_trans (xs (show 3 < 4 by decide)) contra)) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
    have v115 : x 4 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
    have v116 : h6 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I6.gf.above contra) v114 v115
    have v117 : h6 ≤ G4 := le_trans v116 v45
    have v118 : gR ≤ G4 := le_trans v113 v117
    have v119 : gR ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point eg7).low (IR.gI.above (lt_trans (xs (show 5 < 7 by decide)) contra)) le_rfl v1
    have v120 : FR ≤ H6 := le_of_not_gt fun contra => conflict IR.fI.high (IR.fg.below (lt_of_le_of_lt v112 contra)) v119 v63
    have v121 : x 7 ≤ GR := le_of_not_gt fun contra => conflict I4.gf.high (Miss.join (I5.gf.below (lt_of_lt_of_le v48 v72)) (IR.gI.below (lt_of_lt_of_le contra v72)) v33) (le_of_lt v61) le_rfl
    have v122 : fL ≤ h3 := le_trans v87 v35
    have v123 : fL ≤ g5 := le_trans v122 v12
    have v124 : x 3 ≤ FL := le_of_not_gt fun contra => conflict (Band.point ef3).high (IL.fI.below (lt_trans contra (xs (show 3 < 5 by decide)))) v6 le_rfl
    have v125 : g5 ≤ gL := le_of_not_gt fun contra => conflict IL.gI.low (IL.gf.above (lt_of_lt_of_le contra (IL.hI.up sgL))) v123 v124
    have v126 : fR ≤ h3 := le_trans opp v93
    have v127 : gL ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point eg3).low (IL.gI.above contra) v6 le_rfl
    have v128 : GLeft < F4 := beyond IR.fI.low (IL.fg.above (lt_of_le_of_lt v126 v23)) v127
    have v129 : HL ≤ H6 := le_of_not_gt fun contra => conflict IL.fg.high (Miss.join (Miss.join (Miss.join (IL.fI.below (lt_of_le_of_lt v110 contra)) (I4.fg.below (lt_of_le_of_lt v80 contra)) v111) (IR.fg.below (lt_of_le_of_lt v112 contra)) v118) (IR.fI.below (lt_of_le_of_lt v120 contra)) v121) v125 (le_of_lt v128)
    have v130 : x 6 ≤ H4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fg.below (lt_trans contra (xs (show 6 < 7 by decide)))) v70 v71
    have v131 : g6 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg6).low (I6.gI.above (lt_trans (xs (show 4 < 6 by decide)) contra)) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
    have v132 : G6 < x 6 := beyond (Band.point ef6).low (I6.fg.above v101) v131
    have v133 : x 6 ≤ f4 := le_of_not_gt fun contra => conflict I4.fI.low (I6.fg.above (lt_of_lt_of_le contra (I6.hI.up sg6))) v37 v38
    have v134 : x 7 < F4 := beyond I4.gf.high (I6.gI.below (lt_of_lt_of_le v132 v130)) v133
    have v135 : HR < F4 := IR.hI.strictDown sgR (c.thin rfl _ uA (by
      rintro ⟨k,hk,e⟩
      rcases le_or_gt k 7 with h | h
      · exact v134.not_ge (e ▸ xs.monotone h : F4 ≤ x 7)
      · exact v5.not_ge (e ▸ xs.monotone h : x 8 ≤ F4)))
    have v136 : HR < HL := lt_of_lt_of_le v135 v107
    have v137 : x 3 ≤ FR := le_of_not_gt fun contra => conflict (Band.point ef7).high (IR.fI.below contra) le_rfl v1
    have v138 : fR ≤ f6 := le_trans opp v97
    have v139 : F6 ≤ x 4 := le_of_not_gt fun contra => conflict I6.fI.high (I3.fg.below (lt_of_le_of_lt (I3.hI.down sg3) contra)) v94 v95
    have v140 : HL ≤ G3 := le_of_not_gt fun contra => conflict I6.gf.high (Miss.join (IR.gf.below (lt_of_lt_of_le v136 v129)) (I3.gI.below (lt_of_lt_of_le contra v129)) v137) v138 v139
    have v141 : F4 ≤ G3 := le_trans v107 v140
    have v142 : h5 ≤ fR := le_of_not_gt fun contra => conflict IR.fI.low (I3.fg.above (lt_of_lt_of_le contra v35)) v36 v141
    have v143 : fR ≤ f5 := le_of_not_gt fun contra => conflict (Band.point ef7).low (IR.fI.above (lt_trans v83 contra)) le_rfl v1
    have v144 : fR < f3 := lt_of_le_of_lt v143 v30
    have v145 : fL ≤ fR := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above (lt_of_le_of_lt v142 contra)) (I3.fI.above (lt_of_le_of_lt v142 v144)) le_rfl) le_rfl v18
    have v146 : H4 ≤ HL := le_of_not_gt fun contra => conflict I6.gf.high (IL.gf.below (lt_of_lt_of_le contra v80)) v99 v105
    have v147 : g4 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans (xs (show 3 < 4 by decide)) contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
    have v148 : F4 ≤ H4 := le_of_not_gt fun contra => conflict I4.fI.high (I4.fg.below contra) v147 v71
    have v149 : HR < H4 := lt_of_lt_of_le v135 v148
    have v150 : g5 ≤ h4 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gI.above (lt_trans v2 contra)) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
    have v151 : fL ≤ f5 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above (lt_trans v84 contra)) (I3.fI.above (lt_of_lt_of_le v84 (le_of_lt v30))) le_rfl) le_rfl v18
    have v152 : g5 ≤ h5 := le_of_not_gt fun contra => conflict I5.gf.low (Miss.join (Miss.join (IL.gf.above (lt_of_lt_of_le contra (IL.hI.up sgL))) (I5.gI.above contra) v90) (I4.gf.above (lt_of_lt_of_le contra v150)) v40) v151 (le_of_lt v73)
    have v153 : h5 ≤ fL := le_of_not_gt fun contra => conflict IL.fI.low (I5.fg.above contra) le_rfl v65
    have v154 : g5 ≤ fL := le_trans v152 v153
    have v155 : fR ≤ fL := le_trans opp v154
    have v156 : FR < FL := beyond IL.gf.high (IR.gf.below (lt_of_lt_of_le v149 v146)) v155
    have v157 : x 5 < g3 := lt_of_not_ge fun contra => conflict I3.gI.low (I6.gf.above (lt_of_le_of_lt contra v100)) v50 v115
    have v158 : gR ≤ g3 := le_of_not_gt fun contra => conflict (Band.point eg7).low (IR.gI.above (lt_trans v157 contra)) le_rfl v1
    have v159 : G3 ≤ GR := le_of_not_gt fun contra => conflict I3.gI.high (I6.gf.below (lt_of_le_of_lt v62 contra)) v50 v115
    have v160 : hR ≤ h3 := le_of_not_gt fun contra => conflict I3.fg.low (IR.fg.above contra) v158 v159
    have clash : h3 < hR := lt_of_not_ge fun contra => conflict IR.gf.low (IL.gf.above (lt_of_le_of_lt contra v23)) v145 (le_of_lt v156)
    exact clash.not_ge v160
  have v161 : g6 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point eg6).low (I6.gI.above contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v162 : x 5 ≤ G6 := le_of_not_gt fun contra => conflict (Band.point eg7).high (I6.gI.below contra) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v163 : F4 ≤ H6 := le_of_not_gt fun contra => conflict I4.fI.high (I6.fg.below contra) v161 v162
  have v164 : f4 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v165 : x 3 < g6 := lt_of_not_ge fun contra => conflict I6.gI.low (I4.gf.above (lt_of_le_of_lt contra v2)) v164 v1
  have v166 : g4 ≤ g6 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans v165 contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v167 : f5 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 6 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v168 : x 7 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below contra) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v169 : G6 ≤ x 6 := le_of_not_gt fun contra => conflict I6.gI.high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v167 v168
  have v170 : x 6 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below contra) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v171 : G6 ≤ G4 := le_trans v169 v170
  have v172 : H6 ≤ H4 := le_of_not_gt fun contra => conflict I6.fg.high (I4.fg.below contra) v166 v171
  have v173 : H5 < x 7 := lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 7 by decide))
  have v174 : f5 ≤ x 4 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v175 : x 5 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 5 < 7 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v176 : G4 < x 7 := lt_of_not_ge fun contra => conflict I4.gI.high (I5.gf.below (lt_of_lt_of_le v173 contra)) v174 v175
  have v177 : f6 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point ef7).low (I6.fI.above contra) (xs.monotone (show 6 ≤ 7 by decide)) le_rfl
  have v178 : x 3 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below (lt_trans contra (xs (show 3 < 4 by decide)))) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v179 : x 7 ≤ H6 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I6.gf.below contra) v177 v178
  have v180 : G4 < H6 := lt_of_lt_of_le v176 v179
  have v181 : x 6 < H6 := lt_of_le_of_lt v170 v180
  have v182 : H5 < H6 := lt_of_le_of_lt (I5.hI.down sg5) v181
  have v183 : x 4 ≤ G5 := le_of_not_gt fun contra => conflict (Band.point eg6).high (I5.gI.below contra) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v184 : f5 ≤ G5 := le_trans v174 v183
  have v185 : H3 < x 5 := lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide))
  have v186 : f3 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above contra) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v187 : x 6 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I3.fI.below contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v188 : G5 < x 5 := lt_of_not_ge fun contra => conflict I5.gI.high (I3.gf.below (lt_of_lt_of_le v185 contra)) v186 v187
  have v189 : x 5 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef4).high (I4.fI.below (lt_trans contra (xs (show 5 < 6 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v190 : x 5 < f4 := before (Band.point eg5).low (I4.gf.above v2) v189
  have v191 : G5 < f4 := lt_trans v188 v190
  have v192 : f5 < f4 := lt_of_le_of_lt v184 v191
  have v193 : H6 ≤ GR := le_of_not_gt fun contra => conflict I4.gf.high (Miss.join (I5.gf.below (lt_of_lt_of_le v182 v172)) (IR.gI.below (lt_of_lt_of_le contra v172)) v168) (le_of_lt v192) le_rfl
  have v194 : F4 ≤ GR := le_trans v163 v193
  have v195 : H5 ≤ F4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fI.below (lt_trans contra v173)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v196 : x 3 ≤ G5 := le_of_not_gt fun contra => conflict (Band.point eg6).high (I5.gI.below (lt_trans contra (xs (show 3 < 4 by decide)))) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v197 : FL ≤ F4 := le_of_not_gt fun contra => conflict IL.fI.high (I5.fg.below (lt_of_le_of_lt v195 contra)) le_rfl v196
  have v198 : f4 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef4).low (I4.fI.above (lt_trans (xs (show 6 < 7 by decide)) contra)) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v199 : x 5 ≤ H4 := le_of_not_gt fun contra => conflict (Band.point eg7).high (I4.gf.below contra) v198 v1
  have v200 : F3 < F4 := beyond I4.gf.high (Miss.join ((Band.point eg5).below (lt_of_lt_of_le (xs (show 3 < 5 by decide)) v199)) (I3.gf.below (lt_of_lt_of_le v185 v199)) v186) (le_of_lt v190)
  have v201 : g4 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I4.gI.above (lt_trans (xs (show 3 < 5 by decide)) contra)) (xs.monotone (show 4 ≤ 5 by decide)) le_rfl
  have v202 : x 5 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra (xs (show 5 < 6 by decide)))) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v203 : x 7 ≤ H4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fg.below contra) v201 v202
  have v204 : F5 < F4 := beyond I4.gf.high (I5.gf.below (lt_of_lt_of_le v173 v203)) (le_of_lt v192)
  have v205 : f5 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I5.fI.above (lt_trans (xs (show 4 < 5 by decide)) contra)) (xs.monotone (show 5 ≤ 6 by decide)) le_rfl
  have v206 : h5 ≤ x 3 := le_of_not_gt fun contra => conflict (Band.point eg5).low (I5.gf.above contra) v205 v175
  have v207 : H3 < x 6 := lt_trans v185 (xs (show 5 < 6 by decide))
  have v208 : H3 ≤ G4 := le_of_not_gt fun contra => conflict (Band.point eg4).high (I4.gI.below (lt_trans contra v207)) le_rfl (xs.monotone (show 4 ≤ 5 by decide))
  have v209 : G5 ≤ G4 := le_of_not_gt fun contra => conflict I5.gI.high (I3.gf.below (lt_of_le_of_lt v208 contra)) v186 v187
  have v210 : g5 < g4 := before I5.fg.low (I4.fg.above (lt_of_le_of_lt v206 v2)) v209
  have v211 : G4 ≤ x 6 := le_of_not_gt fun contra => conflict I4.gI.high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v174 v175
  have v212 : H4 ≤ F4 := le_of_not_gt fun contra => conflict I4.fg.high (Miss.join (Miss.join (Miss.join (IL.fI.below (lt_of_le_of_lt v197 contra)) (I3.fI.below (lt_of_le_of_lt (le_of_lt v200) contra)) le_rfl) (I4.fI.below contra) le_rfl) (I5.fI.below (lt_of_le_of_lt (le_of_lt v204) contra)) le_rfl) (le_of_lt v210) v211
  have v213 : H4 ≤ H6 := le_of_not_gt fun contra => conflict I4.fI.high (I6.fg.below (lt_of_lt_of_le contra v212)) v161 v162
  have v214 : GR ≤ H6 := le_of_not_gt fun contra => conflict IR.gI.high (I4.gf.below (lt_of_le_of_lt v213 contra)) v198 le_rfl
  have v215 : x 3 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 3 < 7 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v216 : x 3 < f5 := before (Band.point eg3).high (I5.gf.below (lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 7 by decide)))) v215
  have v217 : h5 < f5 := lt_of_le_of_lt v206 v216
  have v218 : h5 < x 4 := lt_of_lt_of_le v217 v174
  have v219 : x 4 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I3.fI.below (lt_trans contra (xs (show 4 < 5 by decide)))) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v220 : x 4 < f3 := before (Band.point eg4).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 6 by decide)))) v219
  have v221 : h5 < f3 := lt_trans v218 v220
  have v222 : G5 ≤ x 4 := le_of_not_gt fun contra => conflict I5.gI.high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) contra)) v186 v187
  have v223 : fL ≤ h5 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above contra) (I3.fI.above v221) le_rfl) le_rfl v222
  have v224 : x 6 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra (xs (show 6 < 7 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v225 : h5 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I5.gf.above contra) v205 v224
  have v226 : x 5 ≤ FL := le_of_not_gt fun contra => conflict (Band.point ef3).high (IL.fI.below contra) v6 le_rfl
  have v227 : fL ≤ f3 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above (lt_trans v221 contra)) (I3.fI.above v221) le_rfl) le_rfl v222
  have v228 : F3 ≤ x 6 := le_of_not_gt fun contra => conflict I3.fI.high (I5.fg.below (lt_of_le_of_lt (I5.hI.down sg5) contra)) v6 v183
  have v229 : g5 ≤ h3 := le_of_not_gt fun contra => conflict I3.gf.low (Miss.join (IL.gf.above (lt_of_lt_of_le contra (IL.hI.up sgL))) (I5.gI.above contra) v226) v227 v228
  have v230 : g3 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg4).low (I3.gI.above contra) (xs.monotone (show 3 ≤ 4 by decide)) le_rfl
  have v231 : x 7 ≤ G3 := le_of_not_gt fun contra => conflict (Band.point eg3).high (I3.gI.below contra) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v232 : h3 ≤ f6 := le_of_not_gt fun contra => conflict I6.fI.low (I3.fg.above contra) v230 v231
  have v233 : g5 ≤ f6 := le_trans v229 v232
  have v234 : h5 ≤ f6 := le_trans v225 v233
  have v235 : fL ≤ f6 := le_trans v223 v234
  have v236 : x 5 < h6 := lt_of_lt_of_le (xs (show 5 < 6 by decide)) (I6.hI.up sg6)
  have v237 : x 4 < h6 := lt_trans (xs (show 4 < 5 by decide)) v236
  have v238 : x 3 < h6 := lt_trans (xs (show 3 < 4 by decide)) v237
  have v239 : f6 ≤ x 5 := le_of_not_gt fun contra => conflict (Band.point ef6).low (I6.fI.above (lt_trans (xs (show 4 < 5 by decide)) contra)) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v240 : F6 < x 5 := beyond (Band.point eg5).low (I6.gf.above v238) v239
  have v241 : F6 ≤ FL := le_of_not_gt fun contra => conflict (Band.point ef3).high (IL.fI.below (lt_trans contra v240)) v6 le_rfl
  have v242 : GR ≤ HL := le_of_not_gt fun contra => conflict I6.gf.high (IL.gf.below (lt_of_lt_of_le contra v214)) v235 v241
  have v243 : F4 ≤ HL := le_trans v194 v242
  have v244 : x 6 ≤ H4 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I4.fg.below (lt_trans contra (xs (show 6 < 7 by decide)))) v201 v202
  have v245 : g6 ≤ x 6 := le_of_not_gt fun contra => conflict (Band.point eg6).low (I6.gI.above (lt_trans (xs (show 4 < 6 by decide)) contra)) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v246 : G6 < x 6 := beyond (Band.point ef6).low (I6.fg.above v237) v245
  have v247 : x 6 ≤ f4 := le_of_not_gt fun contra => conflict I4.fI.low (I6.fg.above (lt_of_lt_of_le contra (I6.hI.up sg6))) v161 v162
  have v248 : x 7 < F4 := beyond I4.gf.high (I6.gI.below (lt_of_lt_of_le v246 v244)) v247
  have v249 : HR < F4 := IR.hI.strictDown sgR (c.thin rfl _ uA (by
    rintro ⟨k,hk,e⟩
    rcases le_or_gt k 7 with h | h
    · exact v248.not_ge (e ▸ xs.monotone h : F4 ≤ x 7)
    · exact v5.not_ge (e ▸ xs.monotone h : x 8 ≤ F4)))
  have v250 : gR ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point eg7).low (IR.gI.above (lt_trans (xs (show 5 < 7 by decide)) contra)) le_rfl v1
  have v251 : FR ≤ HR := le_of_not_gt fun contra => conflict IR.fI.high (IR.fg.below contra) v250 v194
  have v252 : FR < F4 := lt_of_le_of_lt v251 v249
  have v253 : x 7 ≤ GR := le_of_not_gt fun contra => conflict I4.gf.high (Miss.join (I5.gf.below (lt_of_lt_of_le v173 v203)) (IR.gI.below (lt_of_lt_of_le contra v203)) v168) (le_of_lt v192) le_rfl
  have v254 : x 4 ≤ F6 := le_of_not_gt fun contra => conflict (Band.point ef6).high (I6.fI.below contra) le_rfl (xs.monotone (show 6 ≤ 7 by decide))
  have v255 : x 5 < g3 := lt_of_not_ge fun contra => conflict I3.gI.low (I6.gf.above (lt_of_le_of_lt contra v236)) v177 v254
  have v256 : gR ≤ g3 := le_of_not_gt fun contra => conflict (Band.point eg7).low (IR.gI.above (lt_trans v255 contra)) le_rfl v1
  have v257 : G3 ≤ GR := le_of_not_gt fun contra => conflict I3.gI.high (I6.gf.below (lt_of_le_of_lt v193 contra)) v177 v254
  have v258 : hR ≤ h3 := le_of_not_gt fun contra => conflict I3.fg.low (IR.fg.above contra) v256 v257
  have v259 : h3 ≤ g5 := le_of_not_gt fun contra => conflict I5.gI.low (I3.gf.above contra) v186 v187
  have v260 : x 3 ≤ F3 := le_of_not_gt fun contra => conflict (Band.point ef3).high (I3.fI.below (lt_trans contra (xs (show 3 < 5 by decide)))) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v261 : x 3 < f3 := before (Band.point eg3).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 7 by decide)))) v260
  have v262 : g5 < x 3 := before I5.fg.low (I3.fI.above (lt_of_le_of_lt v206 v261)) v222
  have v263 : x 2 ≤ G5 := le_of_not_gt fun contra => conflict (Band.point eg5).high (I5.gI.below (lt_trans contra (xs (show 2 < 3 by decide)))) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v264 : x 2 < g5 := before (Band.point ef2).high (I5.fg.below (lt_of_le_of_lt (I5.hI.down sg5) (xs (show 6 < 8 by decide)))) v263
  have v265 : g5 < hL := IL.hI.strictUp sgL (c.thin rfl _ uB (by
    rintro ⟨k,hk,e⟩
    rcases le_or_gt 3 k with h | h
    · exact v262.not_ge (e ▸ xs.monotone h : x 3 ≤ g5)
    · exact v264.not_ge (e ▸ xs.monotone (show k ≤ 2 by omega) : g5 ≤ x 2)))
  have v266 : h3 < hL := lt_of_le_of_lt v259 v265
  have v267 : h3 < fR := lt_of_le_of_lt v259 split0
  have v268 : x 7 ≤ GLeft := le_of_not_gt fun contra => conflict (Band.point eg3).high (IL.gI.below contra) v6 le_rfl
  have v269 : x 4 ≤ g6 := le_of_not_gt fun contra => conflict I6.gI.low (I4.gf.above (lt_of_lt_of_le contra (I4.hI.up sg4))) v164 v1
  have v270 : H6 ≤ F4 := le_of_not_gt fun contra => conflict I6.fg.high (Miss.join (I4.fI.below contra) (I5.fI.below (lt_of_le_of_lt (le_of_lt v204) contra)) le_rfl) v269 v169
  have v271 : GR ≤ F4 := le_trans v214 v270
  have v272 : gR < gL := before IR.fg.low (Miss.join (IL.fg.above (lt_of_le_of_lt v258 v266)) (IR.fI.above (lt_of_le_of_lt v258 v267)) v268) v271
  have v273 : F4 < GLeft := beyond IL.fg.high (Miss.join (IR.fg.below (lt_of_lt_of_le v249 v243)) (IR.fI.below (lt_of_lt_of_le v252 v243)) v253) (le_of_lt v272)
  have v274 : G5 < f3 := lt_of_le_of_lt v222 v220
  have v275 : f5 < f3 := lt_of_le_of_lt v184 v274
  have v276 : f3 ≤ x 7 := le_of_not_gt fun contra => conflict (Band.point ef3).low (I3.fI.above (lt_trans (xs (show 5 < 7 by decide)) contra)) le_rfl (xs.monotone (show 3 ≤ 4 by decide))
  have v277 : F3 < x 7 := beyond (Band.point eg7).high (I3.gf.below (lt_of_le_of_lt (I3.hI.down sg3) (xs (show 4 < 5 by decide)))) v276
  have v278 : F3 < F5 := lt_of_lt_of_le v277 v168
  have v279 : h5 ≤ h3 := le_of_not_gt fun contra => conflict I3.gf.low (I5.gf.above contra) (le_of_lt v275) (le_of_lt v278)
  have v280 : fL ≤ h3 := le_trans v223 v279
  have v281 : fL ≤ g5 := le_trans v280 v259
  have v282 : x 3 ≤ FL := le_of_not_gt fun contra => conflict (Band.point ef3).high (IL.fI.below (lt_trans contra (xs (show 3 < 5 by decide)))) v6 le_rfl
  have v283 : GLeft ≤ HL := le_of_not_gt fun contra => conflict IL.gI.high (IL.gf.below contra) v281 v282
  have v284 : H5 < GLeft := lt_of_lt_of_le v173 v268
  have v285 : G5 ≤ F6 := le_trans v222 v254
  have v286 : f5 ≤ F6 := le_trans v184 v285
  have v287 : h3 ≤ hL := le_trans v259 (IL.hI.up sgL)
  have v288 : H3 ≤ h4 := le_trans (I3.hI.down sg3) (I4.hI.up sg4)
  have v289 : h3 ≤ h4 := le_trans I3.hI.ord v288
  have v290 : fL ≤ f5 := le_of_not_gt fun contra => conflict I5.fg.low (Miss.join (IL.fI.above (lt_trans v217 contra)) (I3.fI.above (lt_of_lt_of_le v217 (le_of_lt v275))) le_rfl) le_rfl v222
  have v291 : h3 ≤ h5 := le_of_not_gt fun contra => conflict I5.gf.low (Miss.join (Miss.join (IL.gf.above (lt_of_lt_of_le contra v287)) (I5.gI.above (lt_of_lt_of_le contra v259)) v226) (I4.gf.above (lt_of_lt_of_le contra v289)) v164) v290 (le_of_lt v204)
  have v292 : h5 < fR := lt_of_le_of_lt v225 split0
  have v293 : x 6 ≤ g3 := le_of_not_gt fun contra => conflict I3.gI.low (I6.gf.above (lt_of_lt_of_le contra (I6.hI.up sg6))) v177 v254
  have v294 : G3 ≤ F4 := le_trans v257 v271
  have v295 : f6 ≤ h5 := le_of_not_gt fun contra => conflict I3.fg.low (Miss.join (I6.fI.above (lt_of_le_of_lt v291 contra)) (IR.fI.above (lt_of_le_of_lt v291 v292)) le_rfl) v293 v294
  have v296 : f6 ≤ fL := le_of_not_gt fun contra => conflict IL.fI.low (I5.fg.above (lt_of_lt_of_le contra v295)) le_rfl v196
  have v297 : H5 ≤ F5 := le_of_not_gt fun contra => conflict (Band.point ef5).high (I5.fI.below (lt_trans contra v173)) le_rfl (xs.monotone (show 5 ≤ 6 by decide))
  have v298 : FL ≤ F5 := le_of_not_gt fun contra => conflict IL.fI.high (I5.fg.below (lt_of_le_of_lt v297 contra)) le_rfl v196
  have v299 : GLeft ≤ H6 := le_of_not_gt fun contra => conflict IL.gf.high (Miss.join (I6.gf.below (lt_of_lt_of_le contra v283)) (I5.gf.below (lt_of_lt_of_le v284 v283)) v286) v296 v298
  have clash : F4 < H6 := lt_of_lt_of_le v273 v299
  exact clash.not_ge v270

end OMA.Mo200568Bounds

namespace OMA.Mo200568Bounds
open Set

set_option maxHeartbeats 4000000 in
theorem nine : OMA.R_mo_200568_R1.H3 := by
  intro f g cf cg mf mg comm finite ten w hw x xs data signs first last
  by_contra never
  have p : Pair f g := ⟨cf,cg,mf,mg,comm,fun t ht e => never ⟨t,ht,e⟩⟩
  have c : Config 9 f g x := by
    refine ⟨p,xs,fun i h h' => (data i h h').1,signs,first,last,?_⟩
    intro _ t ht out
    have index : ∀ i, 1 ≤ i → i ≤ 9 →
        w.idxOf i + 1 ∈ Icc 1 9 ∧ w.getD (w.idxOf i) 0 = i := by
      intro i h h'
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> interval_cases i <;> decide
    apply p.onlyNine finite ten xs _ _ ht out
    · intro i hi
      have k := index i hi.1 hi.2
      refine ⟨(data i hi.1 hi.2).1,?_⟩
      rw [(data i hi.1 hi.2).2.2,(data _ k.1.1 k.1.2).2.1,Nat.add_sub_cancel,k.2]
    · intro i hi
      exact ⟨_,(index i hi.1 hi.2).1,(data i hi.1 hi.2).2.2.symm⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact exclude1 c
      (data 1 (by decide) (by decide)).2.1 (data 1 (by decide) (by decide)).2.2
      (data 2 (by decide) (by decide)).2.1 (data 2 (by decide) (by decide)).2.2
      (data 3 (by decide) (by decide)).2.1 (data 3 (by decide) (by decide)).2.2
      (data 4 (by decide) (by decide)).2.1 (data 4 (by decide) (by decide)).2.2
      (data 5 (by decide) (by decide)).2.1 (data 5 (by decide) (by decide)).2.2
      (data 6 (by decide) (by decide)).2.1 (data 6 (by decide) (by decide)).2.2
      (data 7 (by decide) (by decide)).2.1 (data 7 (by decide) (by decide)).2.2
      (data 8 (by decide) (by decide)).2.1 (data 8 (by decide) (by decide)).2.2
      (data 9 (by decide) (by decide)).2.1 (data 9 (by decide) (by decide)).2.2
  · exact exclude2 c
      (data 1 (by decide) (by decide)).2.1 (data 1 (by decide) (by decide)).2.2
      (data 2 (by decide) (by decide)).2.1 (data 2 (by decide) (by decide)).2.2
      (data 3 (by decide) (by decide)).2.1 (data 3 (by decide) (by decide)).2.2
      (data 4 (by decide) (by decide)).2.1 (data 4 (by decide) (by decide)).2.2
      (data 5 (by decide) (by decide)).2.1 (data 5 (by decide) (by decide)).2.2
      (data 6 (by decide) (by decide)).2.1 (data 6 (by decide) (by decide)).2.2
      (data 7 (by decide) (by decide)).2.1 (data 7 (by decide) (by decide)).2.2
      (data 8 (by decide) (by decide)).2.1 (data 8 (by decide) (by decide)).2.2
      (data 9 (by decide) (by decide)).2.1 (data 9 (by decide) (by decide)).2.2
  · exact exclude3 c
      (data 1 (by decide) (by decide)).2.1 (data 1 (by decide) (by decide)).2.2
      (data 2 (by decide) (by decide)).2.1 (data 2 (by decide) (by decide)).2.2
      (data 3 (by decide) (by decide)).2.1 (data 3 (by decide) (by decide)).2.2
      (data 4 (by decide) (by decide)).2.1 (data 4 (by decide) (by decide)).2.2
      (data 5 (by decide) (by decide)).2.1 (data 5 (by decide) (by decide)).2.2
      (data 6 (by decide) (by decide)).2.1 (data 6 (by decide) (by decide)).2.2
      (data 7 (by decide) (by decide)).2.1 (data 7 (by decide) (by decide)).2.2
      (data 8 (by decide) (by decide)).2.1 (data 8 (by decide) (by decide)).2.2
      (data 9 (by decide) (by decide)).2.1 (data 9 (by decide) (by decide)).2.2
  · exact exclude4 c
      (data 1 (by decide) (by decide)).2.1 (data 1 (by decide) (by decide)).2.2
      (data 2 (by decide) (by decide)).2.1 (data 2 (by decide) (by decide)).2.2
      (data 3 (by decide) (by decide)).2.1 (data 3 (by decide) (by decide)).2.2
      (data 4 (by decide) (by decide)).2.1 (data 4 (by decide) (by decide)).2.2
      (data 5 (by decide) (by decide)).2.1 (data 5 (by decide) (by decide)).2.2
      (data 6 (by decide) (by decide)).2.1 (data 6 (by decide) (by decide)).2.2
      (data 7 (by decide) (by decide)).2.1 (data 7 (by decide) (by decide)).2.2
      (data 8 (by decide) (by decide)).2.1 (data 8 (by decide) (by decide)).2.2
      (data 9 (by decide) (by decide)).2.1 (data 9 (by decide) (by decide)).2.2
  · exact exclude5 c
      (data 1 (by decide) (by decide)).2.1 (data 1 (by decide) (by decide)).2.2
      (data 2 (by decide) (by decide)).2.1 (data 2 (by decide) (by decide)).2.2
      (data 3 (by decide) (by decide)).2.1 (data 3 (by decide) (by decide)).2.2
      (data 4 (by decide) (by decide)).2.1 (data 4 (by decide) (by decide)).2.2
      (data 5 (by decide) (by decide)).2.1 (data 5 (by decide) (by decide)).2.2
      (data 6 (by decide) (by decide)).2.1 (data 6 (by decide) (by decide)).2.2
      (data 7 (by decide) (by decide)).2.1 (data 7 (by decide) (by decide)).2.2
      (data 8 (by decide) (by decide)).2.1 (data 8 (by decide) (by decide)).2.2
      (data 9 (by decide) (by decide)).2.1 (data 9 (by decide) (by decide)).2.2
  · exact exclude6 c
      (data 1 (by decide) (by decide)).2.1 (data 1 (by decide) (by decide)).2.2
      (data 2 (by decide) (by decide)).2.1 (data 2 (by decide) (by decide)).2.2
      (data 3 (by decide) (by decide)).2.1 (data 3 (by decide) (by decide)).2.2
      (data 4 (by decide) (by decide)).2.1 (data 4 (by decide) (by decide)).2.2
      (data 5 (by decide) (by decide)).2.1 (data 5 (by decide) (by decide)).2.2
      (data 6 (by decide) (by decide)).2.1 (data 6 (by decide) (by decide)).2.2
      (data 7 (by decide) (by decide)).2.1 (data 7 (by decide) (by decide)).2.2
      (data 8 (by decide) (by decide)).2.1 (data 8 (by decide) (by decide)).2.2
      (data 9 (by decide) (by decide)).2.1 (data 9 (by decide) (by decide)).2.2
  · exact exclude1 (c.swap (by decide))
      (data 1 (by decide) (by decide)).2.2 (data 1 (by decide) (by decide)).2.1
      (data 2 (by decide) (by decide)).2.2 (data 2 (by decide) (by decide)).2.1
      (data 3 (by decide) (by decide)).2.2 (data 3 (by decide) (by decide)).2.1
      (data 4 (by decide) (by decide)).2.2 (data 4 (by decide) (by decide)).2.1
      (data 5 (by decide) (by decide)).2.2 (data 5 (by decide) (by decide)).2.1
      (data 6 (by decide) (by decide)).2.2 (data 6 (by decide) (by decide)).2.1
      (data 7 (by decide) (by decide)).2.2 (data 7 (by decide) (by decide)).2.1
      (data 8 (by decide) (by decide)).2.2 (data 8 (by decide) (by decide)).2.1
      (data 9 (by decide) (by decide)).2.2 (data 9 (by decide) (by decide)).2.1
  · exact exclude3 (c.swap (by decide))
      (data 1 (by decide) (by decide)).2.2 (data 1 (by decide) (by decide)).2.1
      (data 2 (by decide) (by decide)).2.2 (data 2 (by decide) (by decide)).2.1
      (data 3 (by decide) (by decide)).2.2 (data 3 (by decide) (by decide)).2.1
      (data 4 (by decide) (by decide)).2.2 (data 4 (by decide) (by decide)).2.1
      (data 5 (by decide) (by decide)).2.2 (data 5 (by decide) (by decide)).2.1
      (data 6 (by decide) (by decide)).2.2 (data 6 (by decide) (by decide)).2.1
      (data 7 (by decide) (by decide)).2.2 (data 7 (by decide) (by decide)).2.1
      (data 8 (by decide) (by decide)).2.2 (data 8 (by decide) (by decide)).2.1
      (data 9 (by decide) (by decide)).2.2 (data 9 (by decide) (by decide)).2.1
  · exact exclude5 (c.swap (by decide))
      (data 1 (by decide) (by decide)).2.2 (data 1 (by decide) (by decide)).2.1
      (data 2 (by decide) (by decide)).2.2 (data 2 (by decide) (by decide)).2.1
      (data 3 (by decide) (by decide)).2.2 (data 3 (by decide) (by decide)).2.1
      (data 4 (by decide) (by decide)).2.2 (data 4 (by decide) (by decide)).2.1
      (data 5 (by decide) (by decide)).2.2 (data 5 (by decide) (by decide)).2.1
      (data 6 (by decide) (by decide)).2.2 (data 6 (by decide) (by decide)).2.1
      (data 7 (by decide) (by decide)).2.2 (data 7 (by decide) (by decide)).2.1
      (data 8 (by decide) (by decide)).2.2 (data 8 (by decide) (by decide)).2.1
      (data 9 (by decide) (by decide)).2.2 (data 9 (by decide) (by decide)).2.1
  · exact exclude10 c
      (data 1 (by decide) (by decide)).2.1 (data 1 (by decide) (by decide)).2.2
      (data 2 (by decide) (by decide)).2.1 (data 2 (by decide) (by decide)).2.2
      (data 3 (by decide) (by decide)).2.1 (data 3 (by decide) (by decide)).2.2
      (data 4 (by decide) (by decide)).2.1 (data 4 (by decide) (by decide)).2.2
      (data 5 (by decide) (by decide)).2.1 (data 5 (by decide) (by decide)).2.2
      (data 6 (by decide) (by decide)).2.1 (data 6 (by decide) (by decide)).2.2
      (data 7 (by decide) (by decide)).2.1 (data 7 (by decide) (by decide)).2.2
      (data 8 (by decide) (by decide)).2.1 (data 8 (by decide) (by decide)).2.2
      (data 9 (by decide) (by decide)).2.1 (data 9 (by decide) (by decide)).2.2
  · exact exclude2 (c.swap (by decide))
      (data 1 (by decide) (by decide)).2.2 (data 1 (by decide) (by decide)).2.1
      (data 2 (by decide) (by decide)).2.2 (data 2 (by decide) (by decide)).2.1
      (data 3 (by decide) (by decide)).2.2 (data 3 (by decide) (by decide)).2.1
      (data 4 (by decide) (by decide)).2.2 (data 4 (by decide) (by decide)).2.1
      (data 5 (by decide) (by decide)).2.2 (data 5 (by decide) (by decide)).2.1
      (data 6 (by decide) (by decide)).2.2 (data 6 (by decide) (by decide)).2.1
      (data 7 (by decide) (by decide)).2.2 (data 7 (by decide) (by decide)).2.1
      (data 8 (by decide) (by decide)).2.2 (data 8 (by decide) (by decide)).2.1
      (data 9 (by decide) (by decide)).2.2 (data 9 (by decide) (by decide)).2.1
  · exact exclude4 (c.swap (by decide))
      (data 1 (by decide) (by decide)).2.2 (data 1 (by decide) (by decide)).2.1
      (data 2 (by decide) (by decide)).2.2 (data 2 (by decide) (by decide)).2.1
      (data 3 (by decide) (by decide)).2.2 (data 3 (by decide) (by decide)).2.1
      (data 4 (by decide) (by decide)).2.2 (data 4 (by decide) (by decide)).2.1
      (data 5 (by decide) (by decide)).2.2 (data 5 (by decide) (by decide)).2.1
      (data 6 (by decide) (by decide)).2.2 (data 6 (by decide) (by decide)).2.1
      (data 7 (by decide) (by decide)).2.2 (data 7 (by decide) (by decide)).2.1
      (data 8 (by decide) (by decide)).2.2 (data 8 (by decide) (by decide)).2.1
      (data 9 (by decide) (by decide)).2.2 (data 9 (by decide) (by decide)).2.1
  · exact exclude6 (c.swap (by decide))
      (data 1 (by decide) (by decide)).2.2 (data 1 (by decide) (by decide)).2.1
      (data 2 (by decide) (by decide)).2.2 (data 2 (by decide) (by decide)).2.1
      (data 3 (by decide) (by decide)).2.2 (data 3 (by decide) (by decide)).2.1
      (data 4 (by decide) (by decide)).2.2 (data 4 (by decide) (by decide)).2.1
      (data 5 (by decide) (by decide)).2.2 (data 5 (by decide) (by decide)).2.1
      (data 6 (by decide) (by decide)).2.2 (data 6 (by decide) (by decide)).2.1
      (data 7 (by decide) (by decide)).2.2 (data 7 (by decide) (by decide)).2.1
      (data 8 (by decide) (by decide)).2.2 (data 8 (by decide) (by decide)).2.1
      (data 9 (by decide) (by decide)).2.2 (data 9 (by decide) (by decide)).2.1
  · exact exclude10 (c.swap (by decide))
      (data 1 (by decide) (by decide)).2.2 (data 1 (by decide) (by decide)).2.1
      (data 2 (by decide) (by decide)).2.2 (data 2 (by decide) (by decide)).2.1
      (data 3 (by decide) (by decide)).2.2 (data 3 (by decide) (by decide)).2.1
      (data 4 (by decide) (by decide)).2.2 (data 4 (by decide) (by decide)).2.1
      (data 5 (by decide) (by decide)).2.2 (data 5 (by decide) (by decide)).2.1
      (data 6 (by decide) (by decide)).2.2 (data 6 (by decide) (by decide)).2.1
      (data 7 (by decide) (by decide)).2.2 (data 7 (by decide) (by decide)).2.1
      (data 8 (by decide) (by decide)).2.2 (data 8 (by decide) (by decide)).2.1
      (data 9 (by decide) (by decide)).2.2 (data 9 (by decide) (by decide)).2.1

end OMA.Mo200568Bounds

theorem result : OMA.R_mo_200568_R1.H3 := by
  exact OMA.Mo200568Bounds.nine

end Child2

theorem OMA.solution : type_of% @OMA.S_mo_200568.main := OMA.R_mo_200568_R1.main Child0.result Child1.result Child2.result
