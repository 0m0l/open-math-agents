import FormalConjectures.GreensOpenProblems.«16»

/-
Reduction R3 for Green16.zhao_question (Ben Green's Open Problem 16, Yufei Zhao's question).

Strategy (directly in Icc 1 N, orthogonal to R1 and R2, with zero loss of generality):
1. Classify nontrivial solutions to x + 2*y + 3*z = x' + 2*y' + 3*z' by net-weight balance:
   a solution is balanced if at least two distinct values have strictly larger LHS weight than
   RHS weight and at least two distinct values have strictly larger RHS weight than LHS weight.
   Every balanced solution automatically has support size at least 4. Unbalanced nontrivial
   solutions are precisely the 1-to-(k-1) convex relations eliminated by Behrend's sphere
   construction.
2. Intersecting a sparse set S of size N^(1/3 - o(1)) with a translate of a dense set B of
   size N^(1 - o(1)) avoiding unbalanced nontrivial solutions (H1, a Behrend-type milestone)
   yields a subset T_0 <= S of size >= |S|*|B|/(2*N + 1) whose every nontrivial Zhao solution
   is balanced and therefore has support size >= 4.
3. Exact finite hypergraph alteration (averaging over r-element subsets in T_0.powersetCard r)
   shows that if T_0 has size m and E nontrivial solutions of support size >= 4, then for any
   6 <= r <= m with 2 * E * r^3 <= m^4 there is a ZhaoSolutionFree subset A <= T_0 of size
   at least r / 2. Combined with H2 (a set S of size N^(1/3 - o(1)) with at most |S|^(1 + o(1))
   balanced nontrivial solutions), optimizing r yields g(N) >= N^(1/3 - o(1)).
-/

namespace Green16R3Helpers

open Finset Filter Topology Real

private def wLHS (x y z a : ℕ) : ℕ :=
  (if x = a then 1 else 0) + (if y = a then 2 else 0) + (if z = a then 3 else 0)

private def IsBalanced (x y z x' y' z' : ℕ) : Prop :=
  (∃ a₁ ∈ ({x, y, z} : Finset ℕ), ∃ a₂ ∈ ({x, y, z} : Finset ℕ),
    a₁ ≠ a₂ ∧ wLHS x' y' z' a₁ < wLHS x y z a₁ ∧ wLHS x' y' z' a₂ < wLHS x y z a₂) ∧
  (∃ b₁ ∈ ({x', y', z'} : Finset ℕ), ∃ b₂ ∈ ({x', y', z'} : Finset ℕ),
    b₁ ≠ b₂ ∧ wLHS x y z b₁ < wLHS x' y' z' b₁ ∧ wLHS x y z b₂ < wLHS x' y' z' b₂)

private def tupSupp (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Finset ℕ :=
  {t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2}

private def allTuples (S : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  S ×ˢ S ×ˢ S ×ˢ S ×ˢ S ×ˢ S

private noncomputable def badTuples (S : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := by
  classical
  exact (allTuples S).filter fun t =>
    let (x, y, z, x', y', z') := t
    x + 2 * y + 3 * z = x' + 2 * y' + 3 * z' ∧ ¬ Green16.IsTrivialZhaoSolution x y z x' y' z'

private noncomputable def balTuples (S : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := by
  classical
  exact (allTuples S).filter fun t =>
    let (x, y, z, x', y', z') := t
    x + 2 * y + 3 * z = x' + 2 * y' + 3 * z' ∧ IsBalanced x y z x' y' z'

private lemma mem_balTuples {S : Finset ℕ} {x y z x' y' z' : ℕ} :
    (x, y, z, x', y', z') ∈ balTuples S ↔
      (x, y, z, x', y', z') ∈ allTuples S ∧
      x + 2 * y + 3 * z = x' + 2 * y' + 3 * z' ∧ IsBalanced x y z x' y' z' := by
  classical
  simp only [balTuples, mem_filter]

private lemma mem_allTuples_iff {S : Finset ℕ} {t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} :
    t ∈ allTuples S ↔ tupSupp t ⊆ S := by
  rcases t with ⟨x, y, z, x', y', z'⟩
  simp only [allTuples, tupSupp, mem_product, insert_subset_iff, singleton_subset_iff]

private lemma card_tupSupp_le_six (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    (tupSupp t).card ≤ 6 := by
  rcases t with ⟨x, y, z, x', y', z'⟩
  dsimp [tupSupp]
  calc
    ({x, y, z, x', y', z'} : Finset ℕ).card
        ≤ ({y, z, x', y', z'} : Finset ℕ).card + 1 := card_insert_le _ _
    _ ≤ ({z, x', y', z'} : Finset ℕ).card + 1 + 1 := by gcongr; exact card_insert_le _ _
    _ ≤ ({x', y', z'} : Finset ℕ).card + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
    _ ≤ ({y', z'} : Finset ℕ).card + 1 + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
    _ ≤ ({z'} : Finset ℕ).card + 1 + 1 + 1 + 1 + 1 := by gcongr; exact card_insert_le _ _
    _ = 6 := by simp

private lemma four_le_card_tupSupp_of_balanced {x y z x' y' z' : ℕ}
    (h : IsBalanced x y z x' y' z') :
    4 ≤ (tupSupp (x, y, z, x', y', z')).card := by
  rcases h with ⟨⟨a₁, ha₁, a₂, ha₂, ha12, ha₁lt, ha₂lt⟩, ⟨b₁, hb₁, b₂, hb₂, hb12, hb₁lt, hb₂lt⟩⟩
  have hsub : ({a₁, a₂, b₁, b₂} : Finset ℕ) ⊆ tupSupp (x, y, z, x', y', z') := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu ha₁ ha₂ hb₁ hb₂
    simp only [tupSupp, mem_insert, mem_singleton]
    rcases hu with rfl | rfl | rfl | rfl
    · rcases ha₁ with rfl | rfl | rfl <;> simp
    · rcases ha₂ with rfl | rfl | rfl <;> simp
    · rcases hb₁ with rfl | rfl | rfl <;> simp
    · rcases hb₂ with rfl | rfl | rfl <;> simp
  have hne1 : a₁ ≠ b₁ := fun he => by subst he; exact lt_asymm ha₁lt hb₁lt
  have hne2 : a₁ ≠ b₂ := fun he => by subst he; exact lt_asymm ha₁lt hb₂lt
  have hne3 : a₂ ≠ b₁ := fun he => by subst he; exact lt_asymm ha₂lt hb₁lt
  have hne4 : a₂ ≠ b₂ := fun he => by subst he; exact lt_asymm ha₂lt hb₂lt
  have hcard : ({a₁, a₂, b₁, b₂} : Finset ℕ).card = 4 := by
    have h1 : a₁ ∉ ({a₂, b₁, b₂} : Finset ℕ) := by simp [ha12, hne1, hne2]
    have h2 : a₂ ∉ ({b₁, b₂} : Finset ℕ) := by simp [hne3, hne4]
    have h3 : b₁ ∉ ({b₂} : Finset ℕ) := by simp [hb12]
    rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3, card_singleton]
  calc
    4 = ({a₁, a₂, b₁, b₂} : Finset ℕ).card := hcard.symm
    _ ≤ (tupSupp (x, y, z, x', y', z')).card := card_le_card hsub

private lemma wLHS_shift {x y z x₀ y₀ z₀ a a₀ : ℕ} {t : ℤ}
    (hx : (x : ℤ) = (x₀ : ℤ) + t) (hy : (y : ℤ) = (y₀ : ℤ) + t)
    (hz : (z : ℤ) = (z₀ : ℤ) + t) (ha : (a : ℤ) = (a₀ : ℤ) + t) :
    wLHS x y z a = wLHS x₀ y₀ z₀ a₀ := by
  have ex : x = a ↔ x₀ = a₀ := by omega
  have ey : y = a ↔ y₀ = a₀ := by omega
  have ez : z = a ↔ z₀ = a₀ := by omega
  simp [wLHS, ex, ey, ez]

private lemma trivial_of_shift {x y z x' y' z' x₀ y₀ z₀ x₀' y₀' z₀' : ℕ} {t : ℤ}
    (hx : (x : ℤ) = (x₀ : ℤ) + t) (hy : (y : ℤ) = (y₀ : ℤ) + t)
    (hz : (z : ℤ) = (z₀ : ℤ) + t) (hx' : (x' : ℤ) = (x₀' : ℤ) + t)
    (hy' : (y' : ℤ) = (y₀' : ℤ) + t) (hz' : (z' : ℤ) = (z₀' : ℤ) + t)
    (htriv : Green16.IsTrivialZhaoSolution x₀ y₀ z₀ x₀' y₀' z₀') :
    Green16.IsTrivialZhaoSolution x y z x' y' z' := by
  intro a
  by_cases ha : ∃ a₀ : ℕ, (a : ℤ) = (a₀ : ℤ) + t
  · rcases ha with ⟨a₀, ha₀⟩
    have hL := wLHS_shift hx hy hz ha₀
    have hR := wLHS_shift hx' hy' hz' ha₀
    simpa [wLHS] using hL.trans ((htriv a₀).trans hR.symm)
  · have hnx : x ≠ a := fun h => ha ⟨x₀, by omega⟩
    have hny : y ≠ a := fun h => ha ⟨y₀, by omega⟩
    have hnz : z ≠ a := fun h => ha ⟨z₀, by omega⟩
    have hnx' : x' ≠ a := fun h => ha ⟨x₀', by omega⟩
    have hny' : y' ≠ a := fun h => ha ⟨y₀', by omega⟩
    have hnz' : z' ≠ a := fun h => ha ⟨z₀', by omega⟩
    simp [hnx, hny, hnz, hnx', hny', hnz']

private lemma balanced_of_shift {x y z x' y' z' x₀ y₀ z₀ x₀' y₀' z₀' : ℕ} {t : ℤ}
    (hx : (x : ℤ) = (x₀ : ℤ) + t) (hy : (y : ℤ) = (y₀ : ℤ) + t)
    (hz : (z : ℤ) = (z₀ : ℤ) + t) (hx' : (x' : ℤ) = (x₀' : ℤ) + t)
    (hy' : (y' : ℤ) = (y₀' : ℤ) + t) (hz' : (z' : ℤ) = (z₀' : ℤ) + t)
    (hbal : IsBalanced x₀ y₀ z₀ x₀' y₀' z₀') :
    IsBalanced x y z x' y' z' := by
  have liftL : ∀ a₀ ∈ ({x₀, y₀, z₀} : Finset ℕ),
      ∃ a ∈ ({x, y, z} : Finset ℕ), (a : ℤ) = (a₀ : ℤ) + t := by
    intro a₀ ha₀
    simp only [mem_insert, mem_singleton] at ha₀
    rcases ha₀ with rfl | rfl | rfl
    · exact ⟨x, by simp, hx⟩
    · exact ⟨y, by simp, hy⟩
    · exact ⟨z, by simp, hz⟩
  have liftR : ∀ b₀ ∈ ({x₀', y₀', z₀'} : Finset ℕ),
      ∃ b ∈ ({x', y', z'} : Finset ℕ), (b : ℤ) = (b₀ : ℤ) + t := by
    intro b₀ hb₀
    simp only [mem_insert, mem_singleton] at hb₀
    rcases hb₀ with rfl | rfl | rfl
    · exact ⟨x', by simp, hx'⟩
    · exact ⟨y', by simp, hy'⟩
    · exact ⟨z', by simp, hz'⟩
  rcases hbal with ⟨⟨a₁₀, ha₁₀, a₂₀, ha₂₀, ha12, hlt₁, hlt₂⟩,
    ⟨b₁₀, hb₁₀, b₂₀, hb₂₀, hb12, hlt₃, hlt₄⟩⟩
  rcases liftL a₁₀ ha₁₀ with ⟨a₁, ha₁, heq₁⟩
  rcases liftL a₂₀ ha₂₀ with ⟨a₂, ha₂, heq₂⟩
  rcases liftR b₁₀ hb₁₀ with ⟨b₁, hb₁, heq₃⟩
  rcases liftR b₂₀ hb₂₀ with ⟨b₂, hb₂, heq₄⟩
  refine ⟨⟨a₁, ha₁, a₂, ha₂, by omega, ?_, ?_⟩, ⟨b₁, hb₁, b₂, hb₂, by omega, ?_, ?_⟩⟩
  · rw [wLHS_shift hx' hy' hz' heq₁, wLHS_shift hx hy hz heq₁]; exact hlt₁
  · rw [wLHS_shift hx' hy' hz' heq₂, wLHS_shift hx hy hz heq₂]; exact hlt₂
  · rw [wLHS_shift hx hy hz heq₃, wLHS_shift hx' hy' hz' heq₃]; exact hlt₃
  · rw [wLHS_shift hx hy hz heq₄, wLHS_shift hx' hy' hz' heq₄]; exact hlt₄

/-- Translate-intersection averaging in Icc 1 N: there is a shift t in [-N, N] whose
intersection T_0 = S cap (B + t) has size at least |S| * |B| / (2 * N + 1). -/
private lemma exists_large_translate_inter {N : ℕ} {S B : Finset ℕ}
    (hS : S ⊆ Icc 1 N) (hB : B ⊆ Icc 1 N) :
    ∃ t : ℤ, ∃ T₀ : Finset ℕ, T₀ ⊆ S ∧
      (∀ x ∈ T₀, ∃ b ∈ B, (x : ℤ) = (b : ℤ) + t) ∧
      S.card * B.card ≤ (2 * N + 1) * T₀.card := by
  classical
  let shifts : Finset ℤ := Icc (-(N : ℤ)) (N : ℤ)
  have hshifts_card : shifts.card = 2 * N + 1 := by
    dsimp [shifts]
    rw [Int.card_Icc]
    omega
  let f : ℕ × ℕ → ℤ := fun p => (p.1 : ℤ) - (p.2 : ℤ)
  have hmaps : ∀ p ∈ S ×ˢ B, f p ∈ shifts := by
    intro p hp
    rcases mem_product.mp hp with ⟨hp1, hp2⟩
    have h1 := mem_Icc.mp (hS hp1)
    have h2 := mem_Icc.mp (hB hp2)
    dsimp [f, shifts]
    rw [mem_Icc]
    omega
  have hsum : ∑ t ∈ shifts, ((S ×ˢ B).filter fun p => f p = t).card = S.card * B.card := by
    rw [← card_product, card_eq_sum_card_fiberwise hmaps]
  have hne : shifts.Nonempty := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hex : ∃ t ∈ shifts, S.card * B.card ≤
      shifts.card * ((S ×ˢ B).filter fun p => f p = t).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ t ∈ shifts, shifts.card * ((S ×ˢ B).filter fun p => f p = t).card <
        ∑ _t ∈ shifts, (S.card * B.card) :=
      sum_lt_sum_of_nonempty hne (fun t ht => hall t ht)
    rw [← mul_sum, hsum, sum_const, smul_eq_mul] at hlt
    omega
  rcases hex with ⟨t, _, ht⟩
  let F := (S ×ˢ B).filter fun p => f p = t
  let T₀ := F.image Prod.fst
  have hT₀_sub : T₀ ⊆ S := by
    intro x hx
    rcases mem_image.mp hx with ⟨⟨u, v⟩, huv, rfl⟩
    exact (mem_product.mp (mem_filter.mp huv).1).1
  have hT₀_shift : ∀ x ∈ T₀, ∃ b ∈ B, (x : ℤ) = (b : ℤ) + t := by
    intro x hx
    rcases mem_image.mp hx with ⟨⟨u, v⟩, huv, rfl⟩
    rcases mem_filter.mp huv with ⟨hp, hft⟩
    have hv : v ∈ B := (mem_product.mp hp).2
    dsimp [f] at hft
    exact ⟨v, hv, by omega⟩
  have hcard : T₀.card = F.card := by
    apply card_image_of_injOn
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    have hf₁ : (u₁ : ℤ) - (v₁ : ℤ) = t := (mem_filter.mp h₁).2
    have hf₂ : (u₂ : ℤ) - (v₂ : ℤ) = t := (mem_filter.mp h₂).2
    change u₁ = u₂ at heq
    subst heq
    exact Prod.ext rfl (by omega)
  refine ⟨t, T₀, hT₀_sub, hT₀_shift, ?_⟩
  rw [hcard, ← hshifts_card]
  exact ht

/-- Exact integer binomial ratio bound: C(m-k, r-k) * m^k <= C(m, r) * r^k for k <= r <= m. -/
private lemma choose_sub_mul_pow_le {m r : ℕ} :
    ∀ {k : ℕ}, k ≤ r → r ≤ m →
      Nat.choose (m - k) (r - k) * m ^ k ≤ Nat.choose m r * r ^ k
  | 0, _, _ => by simp
  | k + 1, hk, hr => by
    have ih := choose_sub_mul_pow_le (k := k) (by omega) hr
    set a := m - k
    set b := r - k
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    have hstep_id : a * Nat.choose (a - 1) (b - 1) = Nat.choose a b * b := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : b - 1 ≤ a - 1)
      have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : b ≤ a)
      have hab : a - 1 - (b - 1) = a - b := by omega
      rw [hab] at h1
      have hfa : a * (a - 1).factorial = a.factorial := by
        rcases Nat.exists_eq_succ_of_ne_zero ha_pos.ne' with ⟨n, hn⟩
        rw [hn]
        simp [Nat.factorial_succ]
      have hfb : b * (b - 1).factorial = b.factorial := by
        rcases Nat.exists_eq_succ_of_ne_zero hb_pos.ne' with ⟨n, hn⟩
        rw [hn]
        simp [Nat.factorial_succ]
      have hpos : 0 < b.factorial * (a - b).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hmul : a * Nat.choose (a - 1) (b - 1) * (b.factorial * (a - b).factorial) =
          Nat.choose a b * b * (b.factorial * (a - b).factorial) := by
        calc
          a * Nat.choose (a - 1) (b - 1) * (b.factorial * (a - b).factorial)
              = a * Nat.choose (a - 1) (b - 1) * ((b * (b - 1).factorial) * (a - b).factorial) := by
                rw [hfb]
          _ = b * (a * (Nat.choose (a - 1) (b - 1) * (b - 1).factorial * (a - b).factorial)) := by
                ring
          _ = b * (a * (a - 1).factorial) := by rw [h1]
          _ = b * a.factorial := by rw [hfa]
          _ = b * (Nat.choose a b * b.factorial * (a - b).factorial) := by rw [h2]
          _ = Nat.choose a b * b * (b.factorial * (a - b).factorial) := by ring
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    have hbm_le : b * m ≤ a * r := by
      have hkr : k * r ≤ k * m := Nat.mul_le_mul_left k hr
      have h1 : (r - k) * m + k * m = r * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      have h2 : (m - k) * r + k * r = m * r := by
        rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      dsimp [a, b]
      nlinarith
    have hstep_mul : a * (Nat.choose (a - 1) (b - 1) * m) ≤ a * (Nat.choose a b * r) := by
      calc
        a * (Nat.choose (a - 1) (b - 1) * m)
            = (a * Nat.choose (a - 1) (b - 1)) * m := by ring
        _ = (Nat.choose a b * b) * m := by rw [hstep_id]
        _ = Nat.choose a b * (b * m) := by ring
        _ ≤ Nat.choose a b * (a * r) := Nat.mul_le_mul_left _ hbm_le
        _ = a * (Nat.choose a b * r) := by ring
    have hstep : Nat.choose (a - 1) (b - 1) * m ≤ Nat.choose a b * r :=
      Nat.le_of_mul_le_mul_left hstep_mul ha_pos
    have hmk : m - (k + 1) = a - 1 := by omega
    have hrk : r - (k + 1) = b - 1 := by omega
    rw [hmk, hrk, pow_succ, pow_succ]
    calc
      Nat.choose (a - 1) (b - 1) * (m ^ k * m)
          = (Nat.choose (a - 1) (b - 1) * m) * m ^ k := by ring
      _ ≤ (Nat.choose a b * r) * m ^ k := Nat.mul_le_mul_right _ hstep
      _ = (Nat.choose a b * m ^ k) * r := by ring
      _ ≤ (Nat.choose m r * r ^ k) * r := Nat.mul_le_mul_right _ ih
      _ = Nat.choose m r * (r ^ k * r) := by ring

/-- When 4 <= k <= r <= m, C(m-k, r-k) * m^4 <= C(m, r) * r^4. -/
private lemma choose_sub_mul_pow_four_le {m r k : ℕ} (hk4 : 4 ≤ k) (hkr : k ≤ r) (hr : r ≤ m) :
    Nat.choose (m - k) (r - k) * m ^ 4 ≤ Nat.choose m r * r ^ 4 := by
  have hm_pos : 0 < m ^ (k - 4) := pow_pos (by omega) _
  have h1 := choose_sub_mul_pow_le hkr hr
  have hk_eq : 4 + (k - 4) = k := by omega
  have hrm : r ^ (k - 4) ≤ m ^ (k - 4) := Nat.pow_le_pow_left hr _
  have h2 : Nat.choose (m - k) (r - k) * m ^ 4 * m ^ (k - 4) ≤
      Nat.choose m r * r ^ 4 * m ^ (k - 4) := by
    calc
      Nat.choose (m - k) (r - k) * m ^ 4 * m ^ (k - 4)
          = Nat.choose (m - k) (r - k) * m ^ (4 + (k - 4)) := by rw [pow_add]; ring
      _ = Nat.choose (m - k) (r - k) * m ^ k := by rw [hk_eq]
      _ ≤ Nat.choose m r * r ^ k := h1
      _ = Nat.choose m r * r ^ (4 + (k - 4)) := by rw [hk_eq]
      _ = Nat.choose m r * r ^ 4 * r ^ (k - 4) := by rw [pow_add]; ring
      _ ≤ Nat.choose m r * r ^ 4 * m ^ (k - 4) := Nat.mul_le_mul_left _ hrm
  exact Nat.le_of_mul_le_mul_right h2 hm_pos

/-- Exact count of r-subsets of T_0 containing a fixed subset K <= T_0. -/
private lemma card_powersetCard_filter_subset {T₀ K : Finset ℕ} {r : ℕ}
    (hK : K ⊆ T₀) (hkr : K.card ≤ r) :
    ((T₀.powersetCard r).filter fun U => K ⊆ U).card =
      Nat.choose (T₀.card - K.card) (r - K.card) := by
  classical
  have hbij : ((T₀ \ K).powersetCard (r - K.card)).card =
      ((T₀.powersetCard r).filter fun U => K ⊆ U).card := by
    refine Finset.card_bij (fun V _ => V ∪ K) ?_ ?_ ?_
    · intro V hV
      rcases mem_powersetCard.mp hV with ⟨hVsub, hVcard⟩
      have hdisj : Disjoint V K := disjoint_of_subset_left hVsub sdiff_disjoint
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨union_subset (hVsub.trans sdiff_subset) hK, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint hdisj, hVcard]
      omega
    · intro V₁ hV₁ V₂ hV₂ heq
      have hd₁ : Disjoint V₁ K := disjoint_of_subset_left (mem_powersetCard.mp hV₁).1 sdiff_disjoint
      have hd₂ : Disjoint V₂ K := disjoint_of_subset_left (mem_powersetCard.mp hV₂).1 sdiff_disjoint
      have hs₁ : (V₁ ∪ K) \ K = V₁ := union_sdiff_cancel_right hd₁
      have hs₂ : (V₂ ∪ K) \ K = V₂ := union_sdiff_cancel_right hd₂
      rw [← hs₁, ← hs₂, heq]
    · intro U hU
      rcases mem_filter.mp hU with ⟨hUp, hKU⟩
      rcases mem_powersetCard.mp hUp with ⟨hUT, hUcard⟩
      refine ⟨U \ K, ?_, sdiff_union_of_subset hKU⟩
      rw [mem_powersetCard]
      refine ⟨sdiff_subset_sdiff hUT Subset.rfl, ?_⟩
      rw [card_sdiff, inter_eq_left.mpr hKU, hUcard]
  rw [← hbij, card_powersetCard, card_sdiff, inter_eq_left.mpr hK]

/-- Exact finite hypergraph alteration lemma: if every nontrivial Zhao solution in T_0 has
support size at least 4, then for any 6 <= r <= |T_0| with 2 * |badTuples T_0| * r^3 <= |T_0|^4,
there exists a ZhaoSolutionFree subset A <= T_0 of size at least r / 2. -/
private lemma alteration_zhao_free {T₀ : Finset ℕ} {r : ℕ}
    (hsupp : ∀ t ∈ badTuples T₀, 4 ≤ (tupSupp t).card)
    (hr6 : 6 ≤ r) (hrm : r ≤ T₀.card)
    (hbound : 2 * (badTuples T₀).card * r ^ 3 ≤ T₀.card ^ 4) :
    ∃ A : Finset ℕ, A ⊆ T₀ ∧ Green16.ZhaoSolutionFree A ∧ r / 2 ≤ A.card := by
  classical
  set m := T₀.card
  set E := (badTuples T₀).card
  set P := T₀.powersetCard r
  have hm_pos : 0 < m := by omega
  have hP_card : P.card = Nat.choose m r := card_powersetCard r T₀
  have hP_ne : P.Nonempty := by
    rw [← card_pos, hP_card]
    exact Nat.choose_pos hrm
  have hbad_sub : ∀ U ∈ P, (badTuples U).card =
      ∑ t ∈ badTuples T₀, (if tupSupp t ⊆ U then 1 else 0) := by
    intro U hU
    have hUT : U ⊆ T₀ := (mem_powersetCard.mp hU).1
    rw [← card_filter]
    congr 1
    ext t
    simp only [badTuples, mem_filter, mem_allTuples_iff]
    constructor
    · rintro ⟨htU, hcond⟩
      exact ⟨⟨htU.trans hUT, hcond⟩, htU⟩
    · rintro ⟨⟨_, hcond⟩, htU⟩
      exact ⟨htU, hcond⟩
  have hsum_eq : ∑ U ∈ P, (badTuples U).card =
      ∑ t ∈ badTuples T₀, Nat.choose (m - (tupSupp t).card) (r - (tupSupp t).card) := by
    calc
      ∑ U ∈ P, (badTuples U).card
          = ∑ U ∈ P, ∑ t ∈ badTuples T₀, (if tupSupp t ⊆ U then 1 else 0) :=
            sum_congr rfl hbad_sub
      _ = ∑ t ∈ badTuples T₀, ∑ U ∈ P, (if tupSupp t ⊆ U then 1 else 0) := sum_comm
      _ = ∑ t ∈ badTuples T₀, (P.filter fun U => tupSupp t ⊆ U).card := by
            refine sum_congr rfl fun t _ => ?_
            rw [card_filter]
      _ = ∑ t ∈ badTuples T₀, Nat.choose (m - (tupSupp t).card) (r - (tupSupp t).card) := by
            refine sum_congr rfl fun t ht => ?_
            have hK : tupSupp t ⊆ T₀ := mem_allTuples_iff.mp (mem_filter.mp ht).1
            have hk6 : (tupSupp t).card ≤ 6 := card_tupSupp_le_six t
            exact card_powersetCard_filter_subset hK (by omega)
  have hsum_le : (∑ U ∈ P, (badTuples U).card) * m ^ 4 ≤ E * (Nat.choose m r * r ^ 4) := by
    rw [hsum_eq, sum_mul]
    calc
      ∑ t ∈ badTuples T₀, Nat.choose (m - (tupSupp t).card) (r - (tupSupp t).card) * m ^ 4
          ≤ ∑ _t ∈ badTuples T₀, (Nat.choose m r * r ^ 4) := by
            refine sum_le_sum fun t ht => ?_
            have hk4 : 4 ≤ (tupSupp t).card := hsupp t ht
            have hk6 : (tupSupp t).card ≤ 6 := card_tupSupp_le_six t
            exact choose_sub_mul_pow_four_le hk4 (by omega) hrm
      _ = E * (Nat.choose m r * r ^ 4) := by rw [sum_const, smul_eq_mul]
  have h2sum_le : (∑ U ∈ P, 2 * (badTuples U).card) * m ^ 4 ≤ (P.card * r) * m ^ 4 := by
    rw [← mul_sum, hP_card]
    calc
      2 * (∑ U ∈ P, (badTuples U).card) * m ^ 4
          = 2 * ((∑ U ∈ P, (badTuples U).card) * m ^ 4) := by ring
      _ ≤ 2 * (E * (Nat.choose m r * r ^ 4)) := Nat.mul_le_mul_left 2 hsum_le
      _ = (2 * E * r ^ 3) * (Nat.choose m r * r) := by ring
      _ ≤ m ^ 4 * (Nat.choose m r * r) := Nat.mul_le_mul_right _ hbound
      _ = Nat.choose m r * r * m ^ 4 := by ring
  have havg : ∑ U ∈ P, 2 * (badTuples U).card ≤ P.card * r :=
    Nat.le_of_mul_le_mul_right h2sum_le (pow_pos hm_pos 4)
  have hexU : ∃ U ∈ P, 2 * (badTuples U).card ≤ r := by
    by_contra hall
    push Not at hall
    have hlt : ∑ _U ∈ P, r < ∑ U ∈ P, 2 * (badTuples U).card :=
      sum_lt_sum_of_nonempty hP_ne hall
    rw [sum_const, smul_eq_mul] at hlt
    omega
  rcases hexU with ⟨U, hUP, hUbad⟩
  rcases mem_powersetCard.mp hUP with ⟨hUT, hUcard⟩
  let D := (badTuples U).image Prod.fst
  let A := U \ D
  have hA_sub : A ⊆ T₀ := sdiff_subset.trans hUT
  have hA_free : Green16.ZhaoSolutionFree A := by
    intro x hx y hy z hz x' hx' y' hy' z' hz' heq
    by_contra hnt
    have ht_mem : (x, y, z, x', y', z') ∈ badTuples U := by
      simp only [badTuples, mem_filter, mem_allTuples_iff, tupSupp, insert_subset_iff,
        singleton_subset_iff]
      refine ⟨⟨sdiff_subset hx, sdiff_subset hy, sdiff_subset hz, sdiff_subset hx',
        sdiff_subset hy', sdiff_subset hz'⟩, heq, hnt⟩
    have hxD : x ∈ D := mem_image.mpr ⟨(x, y, z, x', y', z'), ht_mem, rfl⟩
    exact (mem_sdiff.mp hx).2 hxD
  have hD_le : D.card ≤ (badTuples U).card := card_image_le
  have hA_card : r / 2 ≤ A.card := by
    have h1 : U.card - D.card ≤ A.card := le_card_sdiff D U
    omega
  exact ⟨A, hA_sub, hA_free, hA_card⟩

private lemma card_le_green16_g {N : ℕ} {A : Finset ℕ}
    (hA_sub : A ⊆ Icc 1 N) (hA_free : Green16.ZhaoSolutionFree A) :
    A.card ≤ Green16.g N := by
  unfold Green16.g
  apply le_csSup
  · refine ⟨(Icc 1 N).card, ?_⟩
    rintro k ⟨T, hT, _, rfl⟩
    exact card_le_card hT
  · exact ⟨A, hA_sub, hA_free, rfl⟩

private lemma exp_neg_six_le : Real.exp (-6 : ℝ) ≤ (1 : ℝ) / 42 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have h64 : (64 : ℝ) ≤ Real.exp 6 := by
    have heq : Real.exp (6 : ℝ) = (Real.exp 1) ^ 6 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [heq]
    calc
      (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (Real.exp 1) ^ 6 := pow_le_pow_left₀ (by norm_num) h2 6
  rw [Real.exp_neg]
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Pure arithmetic choice of subsample size r and lower bound on r / 2. -/
private lemma opt_subsample_size {N s b m E : ℕ} {d₁ d₂ : ℝ}
    (hN2 : 2 ≤ N) (hd₁_nn : 0 ≤ d₁) (hd₂_nn : 0 ≤ d₂)
    (hd₁s : d₁ ≤ (1 : ℝ) / 20) (hd₂s : d₂ ≤ (1 : ℝ) / 20)
    (hpowN : (84 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10))
    (hb_card : (N : ℝ) ^ (1 - d₁) ≤ (b : ℝ))
    (hs_card : (N : ℝ) ^ (1 / 3 - d₂) ≤ (s : ℝ))
    (hsize : s * b ≤ (2 * N + 1) * m)
    (hE_bal : (E : ℝ) ≤ (s : ℝ) ^ (1 + d₂)) :
    ∃ r : ℕ, 6 ≤ r ∧ r ≤ m ∧ 2 * E * r ^ 3 ≤ m ^ 4 ∧
      (N : ℝ) ^ (1 / 3 - (2 * d₁ + 2 * d₂ + 6 / Real.log (N : ℝ))) ≤ ((r / 2 : ℕ) : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by
    calc
      (1 : ℝ) = (N : ℝ) ^ (0 : ℝ) := (rpow_zero _).symm
      _ ≤ (N : ℝ) ^ (1 / 3 - d₂) := rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
      _ ≤ (s : ℝ) := hs_card
  have hs_pos : (0 : ℝ) < (s : ℝ) := by linarith
  have hm_low_S : (s : ℝ) * (N : ℝ) ^ (-d₁) / 3 ≤ (m : ℝ) := by
    have h2N : (2 * (N : ℝ) + 1) ≤ 3 * (N : ℝ) := by linarith
    have hmul : (s : ℝ) * (b : ℝ) ≤ (2 * (N : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hsize
    have hmul2 : (s : ℝ) * (N : ℝ) ^ (1 - d₁) ≤ 3 * (N : ℝ) * (m : ℝ) := by
      calc
        (s : ℝ) * (N : ℝ) ^ (1 - d₁)
            ≤ (s : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_left hb_card (by positivity)
        _ ≤ (2 * (N : ℝ) + 1) * (m : ℝ) := hmul
        _ ≤ 3 * (N : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right h2N (by positivity)
    have hpow_split : (N : ℝ) ^ (1 - d₁) = (N : ℝ) * (N : ℝ) ^ (-d₁) := by
      rw [sub_eq_add_neg, rpow_add hN_pos, rpow_one]
    rw [hpow_split] at hmul2
    have hmul3 : (N : ℝ) * ((s : ℝ) * (N : ℝ) ^ (-d₁)) ≤ (N : ℝ) * (3 * (m : ℝ)) := by linarith
    have hmul4 : (s : ℝ) * (N : ℝ) ^ (-d₁) ≤ 3 * (m : ℝ) := le_of_mul_le_mul_left hmul3 hN_pos
    linarith
  have hm_low_N : (1 / 7 : ℝ) * (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) ≤ (m : ℝ) := by
    calc
      (1 / 7 : ℝ) * (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂)
          ≤ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 - d₁ - d₂) := by
            have h1 : (1 / 7 : ℝ) ≤ 1 / 3 := by norm_num
            have h2 : (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) ≤ (N : ℝ) ^ (1 / 3 - d₁ - d₂) :=
              rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
            exact mul_le_mul h1 h2 (rpow_nonneg hN_pos.le _) (by norm_num)
      _ = (N : ℝ) ^ (1 / 3 - d₂) * (N : ℝ) ^ (-d₁) / 3 := by
            rw [← rpow_add hN_pos]
            ring_nf
      _ ≤ (s : ℝ) * (N : ℝ) ^ (-d₁) / 3 := by
            have hnn : 0 ≤ (N : ℝ) ^ (-d₁) := rpow_nonneg hN_pos.le _
            nlinarith
      _ ≤ (m : ℝ) := hm_low_S
  have hE_le : 2 * ((E : ℝ) + 1) ≤ 4 * (s : ℝ) ^ (1 + d₂) := by
    have h1S : (1 : ℝ) ≤ (s : ℝ) ^ (1 + d₂) := by
      calc
        (1 : ℝ) = (s : ℝ) ^ (0 : ℝ) := (rpow_zero _).symm
        _ ≤ (s : ℝ) ^ (1 + d₂) := rpow_le_rpow_of_exponent_le hs_ge1 (by linarith)
    linarith
  let X : ℝ := ((m : ℝ) ^ 4 / (2 * ((E : ℝ) + 1))) ^ ((1 : ℝ) / 3)
  have hX_nn : 0 ≤ X := rpow_nonneg (by positivity) _
  have hX_low : (1 / 7 : ℝ) * (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) ≤ X := by
    have hbase_ge :
        (1 / 343 : ℝ) * (N : ℝ) ^ (1 - 6 * d₁ - 6 * d₂) ≤
          (m : ℝ) ^ 4 / (2 * ((E : ℝ) + 1)) := by
      have hm4 : ((s : ℝ) * (N : ℝ) ^ (-d₁) / 3) ^ 4 ≤ (m : ℝ) ^ 4 :=
        pow_le_pow_left₀ (by positivity) hm_low_S 4
      have hdenom_pos : (0 : ℝ) < 2 * ((E : ℝ) + 1) := by positivity
      have hSdenom_pos : (0 : ℝ) < 4 * (s : ℝ) ^ (1 + d₂) := by positivity
      have hdiv :
          ((s : ℝ) * (N : ℝ) ^ (-d₁) / 3) ^ 4 / (4 * (s : ℝ) ^ (1 + d₂)) ≤
            (m : ℝ) ^ 4 / (2 * ((E : ℝ) + 1)) := by
        calc
          ((s : ℝ) * (N : ℝ) ^ (-d₁) / 3) ^ 4 / (4 * (s : ℝ) ^ (1 + d₂))
              ≤ (m : ℝ) ^ 4 / (4 * (s : ℝ) ^ (1 + d₂)) :=
                div_le_div_of_nonneg_right hm4 hSdenom_pos.le
          _ ≤ (m : ℝ) ^ 4 / (2 * ((E : ℝ) + 1)) :=
                div_le_div_of_nonneg_left (by positivity) hdenom_pos hE_le
      have hsimp :
          ((s : ℝ) * (N : ℝ) ^ (-d₁) / 3) ^ 4 / (4 * (s : ℝ) ^ (1 + d₂)) =
            (1 / 324 : ℝ) * (s : ℝ) ^ (3 - d₂) * (N : ℝ) ^ (-4 * d₁) := by
        have hS4 : (s : ℝ) ^ 4 = (s : ℝ) ^ (4 : ℝ) := (rpow_natCast _ 4).symm
        have hN4 : ((N : ℝ) ^ (-d₁)) ^ 4 = (N : ℝ) ^ (-4 * d₁) := by
          rw [← rpow_natCast, ← rpow_mul hN_pos.le]
          congr 1
          ring
        have hSdiv : (s : ℝ) ^ (4 : ℝ) / (s : ℝ) ^ (1 + d₂) = (s : ℝ) ^ (3 - d₂) := by
          rw [← rpow_sub hs_pos]
          congr 1
          ring
        calc
          ((s : ℝ) * (N : ℝ) ^ (-d₁) / 3) ^ 4 / (4 * (s : ℝ) ^ (1 + d₂))
              = (1 / 324 : ℝ) * ((s : ℝ) ^ 4 / (s : ℝ) ^ (1 + d₂)) *
                  ((N : ℝ) ^ (-d₁)) ^ 4 := by ring
          _ = (1 / 324 : ℝ) * (s : ℝ) ^ (3 - d₂) * (N : ℝ) ^ (-4 * d₁) := by
                rw [hS4, hSdiv, hN4]
      have hS_pow : (N : ℝ) ^ (1 - 4 * d₂) ≤ (s : ℝ) ^ (3 - d₂) := by
        calc
          (N : ℝ) ^ (1 - 4 * d₂)
              ≤ (N : ℝ) ^ ((1 / 3 - d₂) * (3 - d₂)) := by
                apply rpow_le_rpow_of_exponent_le hN_ge1
                nlinarith
          _ = ((N : ℝ) ^ (1 / 3 - d₂)) ^ (3 - d₂) := rpow_mul hN_pos.le _ _
          _ ≤ (s : ℝ) ^ (3 - d₂) :=
                rpow_le_rpow (rpow_nonneg hN_pos.le _) hs_card (by linarith)
      calc
        (1 / 343 : ℝ) * (N : ℝ) ^ (1 - 6 * d₁ - 6 * d₂)
            ≤ (1 / 324 : ℝ) * (N : ℝ) ^ (1 - 4 * d₁ - 4 * d₂) := by
              apply mul_le_mul (by norm_num)
              · exact rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
              · exact rpow_nonneg hN_pos.le _
              · norm_num
        _ = (1 / 324 : ℝ) * (N : ℝ) ^ (1 - 4 * d₂) * (N : ℝ) ^ (-4 * d₁) := by
              rw [mul_assoc, ← rpow_add hN_pos]
              ring_nf
        _ ≤ (1 / 324 : ℝ) * (s : ℝ) ^ (3 - d₂) * (N : ℝ) ^ (-4 * d₁) := by
              have hnn : 0 ≤ (N : ℝ) ^ (-4 * d₁) := rpow_nonneg hN_pos.le _
              nlinarith
        _ = ((s : ℝ) * (N : ℝ) ^ (-d₁) / 3) ^ 4 / (4 * (s : ℝ) ^ (1 + d₂)) := hsimp.symm
        _ ≤ (m : ℝ) ^ 4 / (2 * ((E : ℝ) + 1)) := hdiv
    have hroot := rpow_le_rpow (by positivity) hbase_ge (by norm_num : (0 : ℝ) ≤ 1 / 3)
    have hlhs : ((1 / 343 : ℝ) * (N : ℝ) ^ (1 - 6 * d₁ - 6 * d₂)) ^ ((1 : ℝ) / 3) =
        (1 / 7 : ℝ) * (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) := by
      rw [mul_rpow (by norm_num) (rpow_nonneg hN_pos.le _), ← rpow_mul hN_pos.le]
      have h7 : ((1 / 343 : ℝ)) ^ ((1 : ℝ) / 3) = 1 / 7 := by
        have h343 : (1 / 343 : ℝ) = (1 / 7 : ℝ) ^ (3 : ℝ) := by norm_num
        rw [h343, ← rpow_mul (by norm_num)]
        norm_num
      rw [h7]
      congr 2
      ring
    rw [← hlhs]
    exact hroot
  have hpow_ge12 : (12 : ℝ) ≤ (1 / 7 : ℝ) * (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) :=
      rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
    linarith
  let r : ℕ := min m (Nat.floor X)
  have hrm : r ≤ m := min_le_left _ _
  have hr_le_X : (r : ℝ) ≤ X := by
    have h1 : r ≤ Nat.floor X := min_le_right _ _
    exact (by exact_mod_cast h1 : (r : ℝ) ≤ (Nat.floor X : ℝ)).trans (Nat.floor_le hX_nn)
  have hX_ge12 : (12 : ℝ) ≤ X := hpow_ge12.trans hX_low
  have hm_ge12 : (12 : ℝ) ≤ (m : ℝ) := hpow_ge12.trans hm_low_N
  have hr_ge12 : 12 ≤ r := by
    apply le_min
    · exact_mod_cast hm_ge12
    · exact Nat.le_floor hX_ge12
  have hbound : 2 * E * r ^ 3 ≤ m ^ 4 := by
    have hcube : (r : ℝ) ^ 3 ≤ (m : ℝ) ^ 4 / (2 * ((E : ℝ) + 1)) := by
      calc
        (r : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hr_le_X 3
        _ = (((m : ℝ) ^ 4 / (2 * ((E : ℝ) + 1))) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by
              dsimp only [X]
              rw [← rpow_natCast]
              norm_num
        _ = (m : ℝ) ^ 4 / (2 * ((E : ℝ) + 1)) := by
              rw [← rpow_mul (by positivity)]
              norm_num
    have hdenom_pos : (0 : ℝ) < 2 * ((E : ℝ) + 1) := by positivity
    have hmul := (le_div_iff₀ hdenom_pos).mp hcube
    have hreal : (2 * (E : ℝ) * (r : ℝ) ^ 3) ≤ (m : ℝ) ^ 4 := by
      have hnn : 0 ≤ (r : ℝ) ^ 3 := by positivity
      nlinarith
    exact_mod_cast hreal
  have hr_low : (1 / 14 : ℝ) * (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) ≤ (r : ℝ) := by
    have hfloor_low : (1 / 14 : ℝ) * (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) ≤ (Nat.floor X : ℝ) := by
      have hfl := Nat.sub_one_lt_floor X
      linarith
    rcases le_total m (Nat.floor X) with hle | hle
    · have hr_eq : r = m := min_eq_left hle
      rw [hr_eq]
      have hnn : 0 ≤ (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) := rpow_nonneg hN_pos.le _
      linarith
    · have hr_eq : r = Nat.floor X := min_eq_right hle
      rw [hr_eq]
      exact hfloor_low
  have hr2_low : (1 / 42 : ℝ) * (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) ≤ ((r / 2 : ℕ) : ℝ) := by
    have hdiv_nat : (r : ℝ) ≤ 2 * ((r / 2 : ℕ) : ℝ) + 1 := by
      have : r ≤ 2 * (r / 2) + 1 := by omega
      exact_mod_cast this
    have hr_ge : (12 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge12
    linarith
  have hN_err : (N : ℝ) ^ (-(6 / Real.log (N : ℝ))) ≤ (1 / 42 : ℝ) := by
    rw [rpow_def_of_pos hN_pos]
    have hsimp : Real.log (N : ℝ) * -(6 / Real.log (N : ℝ)) = -6 := by
      field_simp [hlog_pos.ne']
    rw [hsimp]
    exact exp_neg_six_le
  refine ⟨r, by omega, hrm, hbound, ?_⟩
  calc
    (N : ℝ) ^ (1 / 3 - (2 * d₁ + 2 * d₂ + 6 / Real.log (N : ℝ)))
        = (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) * (N : ℝ) ^ (-(6 / Real.log (N : ℝ))) := by
          rw [← rpow_add hN_pos]
          congr 1
          ring
    _ ≤ (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) * (1 / 42 : ℝ) :=
          mul_le_mul_of_nonneg_left hN_err (rpow_nonneg hN_pos.le _)
    _ = (1 / 42 : ℝ) * (N : ℝ) ^ (1 / 3 - 2 * d₁ - 2 * d₂) := by ring
    _ ≤ ((r / 2 : ℕ) : ℝ) := hr2_low

end Green16R3Helpers

namespace OMA.R_Green16_zhao_question_R3

open Finset Filter Topology Real Green16R3Helpers

/-- Dense subsets of {1, ..., N} avoiding all unbalanced (convex / one-sided) nontrivial Zhao
solutions; provable unconditionally via Behrend's sphere construction. -/
def H1 : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop, ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧ (N : ℝ) ^ (1 - e N) ≤ B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ x' ∈ B, ∀ y' ∈ B, ∀ z' ∈ B,
        x + 2 * y + 3 * z = x' + 2 * y' + 3 * z' →
        ¬ Green16.IsTrivialZhaoSolution x y z x' y' z' →
        let wL := fun a =>
          (if x = a then 1 else 0) + (if y = a then 2 else 0) + (if z = a then 3 else 0)
        let wR := fun a =>
          (if x' = a then 1 else 0) + (if y' = a then 2 else 0) + (if z' = a then 3 else 0)
        (∃ a₁ ∈ ({x, y, z} : Finset ℕ), ∃ a₂ ∈ ({x, y, z} : Finset ℕ),
          a₁ ≠ a₂ ∧ wR a₁ < wL a₁ ∧ wR a₂ < wL a₂) ∧
        (∃ b₁ ∈ ({x', y', z'} : Finset ℕ), ∃ b₂ ∈ ({x', y', z'} : Finset ℕ),
          b₁ ≠ b₂ ∧ wL b₁ < wR b₁ ∧ wL b₂ < wR b₂)

/-- Sparse subsets of {1, ..., N} of size N^(1/3 - o(1)) with at most |S|^(1 + o(1)) balanced
nontrivial Zhao solutions (no restriction on unbalanced/convex collisions, and subpolynomial
balanced collision excess is permitted). -/
def H2 : Prop :=
  ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧ (N : ℝ) ^ (1 / 3 - e N) ≤ S.card ∧
      (((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter fun t =>
        let (x, y, z, x', y', z') := t
        let wL := fun a =>
          (if x = a then 1 else 0) + (if y = a then 2 else 0) + (if z = a then 3 else 0)
        let wR := fun a =>
          (if x' = a then 1 else 0) + (if y' = a then 2 else 0) + (if z' = a then 3 else 0)
        x + 2 * y + 3 * z = x' + 2 * y' + 3 * z' ∧
        (∃ a₁ ∈ ({x, y, z} : Finset ℕ), ∃ a₂ ∈ ({x, y, z} : Finset ℕ),
          a₁ ≠ a₂ ∧ wR a₁ < wL a₁ ∧ wR a₂ < wL a₂) ∧
        (∃ b₁ ∈ ({x', y', z'} : Finset ℕ), ∃ b₂ ∈ ({x', y', z'} : Finset ℕ),
          b₁ ≠ b₂ ∧ wL b₁ < wR b₁ ∧ wL b₂ < wR b₂)).card : ℝ) ≤
      (S.card : ℝ) ^ (1 + e N)

theorem main : H1 → H2 → type_of% @Green16.zhao_question := by
  rintro ⟨e₁, he₁, hB_ev⟩ ⟨e₂, he₂, hS_ev⟩
  let δ₁ : ℕ → ℝ := fun N => max 0 (e₁ N)
  let δ₂ : ℕ → ℝ := fun N => max 0 (e₂ N)
  have hδ₁ : Tendsto δ₁ atTop (𝓝 0) := by
    simpa [δ₁] using (tendsto_const_nhds (x := (0 : ℝ))).max he₁
  have hδ₂ : Tendsto δ₂ atTop (𝓝 0) := by
    simpa [δ₂] using (tendsto_const_nhds (x := (0 : ℝ))).max he₂
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_err : Tendsto (fun N : ℕ => (6 : ℝ) / Real.log (N : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (6 : ℝ))).div_atTop hlog
  let h : ℕ → ℝ := fun N => 2 * δ₁ N + 2 * δ₂ N + 6 / Real.log (N : ℝ)
  refine ⟨h, ?_, ?_⟩
  · have hsum : Tendsto (fun N => 2 * δ₁ N + 2 * δ₂ N + 6 / Real.log (N : ℝ)) atTop
        (𝓝 (2 * 0 + 2 * 0 + 0)) :=
      ((tendsto_const_nhds.mul hδ₁).add (tendsto_const_nhds.mul hδ₂)).add hlog_err
    simpa [h] using hsum
  · have hδ₁_small : ∀ᶠ N in atTop, δ₁ N ≤ (1 : ℝ) / 20 :=
      hδ₁.eventually (Iic_mem_nhds (by norm_num))
    have hδ₂_small : ∀ᶠ N in atTop, δ₂ N ≤ (1 : ℝ) / 20 :=
      hδ₂.eventually (Iic_mem_nhds (by norm_num))
    have hpow_large : ∀ᶠ N : ℕ in atTop, (84 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) := by
      have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
      exact ht.eventually (eventually_ge_atTop (84 : ℝ))
    filter_upwards [hB_ev, hS_ev, hδ₁_small, hδ₂_small, hpow_large,
      eventually_ge_atTop 2] with N hB_ex hS_ex hδ₁s hδ₂s hpowN hN2
    rcases hB_ex with ⟨B, hB_sub, hB_card, hB_bal⟩
    rcases hS_ex with ⟨S, hS_sub, hS_card, hS_bal⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hδ₁_nn : 0 ≤ δ₁ N := le_max_left 0 (e₁ N)
    have hδ₂_nn : 0 ≤ δ₂ N := le_max_left 0 (e₂ N)
    have hB_card' : (N : ℝ) ^ (1 - δ₁ N) ≤ B.card :=
      (rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [δ₁]; linarith [le_max_right 0 (e₁ N)])).trans
        hB_card
    have hS_card' : (N : ℝ) ^ (1 / 3 - δ₂ N) ≤ S.card :=
      (rpow_le_rpow_of_exponent_le hN_ge1 (by dsimp [δ₂]; linarith [le_max_right 0 (e₂ N)])).trans
        hS_card
    have hS_ge1 : (1 : ℝ) ≤ S.card := by
      calc
        (1 : ℝ) = (N : ℝ) ^ (0 : ℝ) := (rpow_zero _).symm
        _ ≤ (N : ℝ) ^ (1 / 3 - δ₂ N) := rpow_le_rpow_of_exponent_le hN_ge1 (by linarith)
        _ ≤ S.card := hS_card'
    have hS_bal' : ((balTuples S).card : ℝ) ≤ (S.card : ℝ) ^ (1 + δ₂ N) := by
      have hsame : (balTuples S).card =
          ((S ×ˢ S ×ˢ S ×ˢ S ×ˢ S ×ˢ S).filter fun t =>
            let (x, y, z, x', y', z') := t
            let wL := fun a =>
              (if x = a then 1 else 0) + (if y = a then 2 else 0) + (if z = a then 3 else 0)
            let wR := fun a =>
              (if x' = a then 1 else 0) + (if y' = a then 2 else 0) + (if z' = a then 3 else 0)
            x + 2 * y + 3 * z = x' + 2 * y' + 3 * z' ∧
            (∃ a₁ ∈ ({x, y, z} : Finset ℕ), ∃ a₂ ∈ ({x, y, z} : Finset ℕ),
              a₁ ≠ a₂ ∧ wR a₁ < wL a₁ ∧ wR a₂ < wL a₂) ∧
            (∃ b₁ ∈ ({x', y', z'} : Finset ℕ), ∃ b₂ ∈ ({x', y', z'} : Finset ℕ),
              b₁ ≠ b₂ ∧ wL b₁ < wR b₁ ∧ wL b₂ < wR b₂)).card := by
        congr 1
        ext ⟨x, y, z, x', y', z'⟩
        rw [mem_balTuples, mem_filter]
        simp only [allTuples, IsBalanced, wLHS]
      rw [hsame]
      exact hS_bal.trans
        (rpow_le_rpow_of_exponent_le hS_ge1 (by dsimp [δ₂]; linarith [le_max_right 0 (e₂ N)]))
    obtain ⟨t, T₀, hT₀_sub, hT₀_shift, hT₀_size⟩ := exists_large_translate_inter hS_sub hB_sub
    have hT₀_bal : ∀ τ ∈ badTuples T₀, IsBalanced τ.1 τ.2.1 τ.2.2.1 τ.2.2.2.1 τ.2.2.2.2.1
        τ.2.2.2.2.2 := by
      intro τ hτ
      rcases τ with ⟨x, y, z, x', y', z'⟩
      have hτm : (x, y, z, x', y', z') ∈ allTuples T₀ ∧
          x + 2 * y + 3 * z = x' + 2 * y' + 3 * z' ∧
          ¬ Green16.IsTrivialZhaoSolution x y z x' y' z' := by
        simpa [badTuples] using hτ
      rcases hτm with ⟨hall, heq, hnt⟩
      have hsub := mem_allTuples_iff.mp hall
      simp only [tupSupp, insert_subset_iff, singleton_subset_iff] at hsub
      rcases hsub with ⟨hx, hy, hz, hx', hy', hz'⟩
      rcases hT₀_shift x hx with ⟨x₀, hx₀, hxs⟩
      rcases hT₀_shift y hy with ⟨y₀, hy₀, hys⟩
      rcases hT₀_shift z hz with ⟨z₀, hz₀, hzs⟩
      rcases hT₀_shift x' hx' with ⟨x₀', hx₀', hxs'⟩
      rcases hT₀_shift y' hy' with ⟨y₀', hy₀', hys'⟩
      rcases hT₀_shift z' hz' with ⟨z₀', hz₀', hzs'⟩
      have heq₀ : x₀ + 2 * y₀ + 3 * z₀ = x₀' + 2 * y₀' + 3 * z₀' := by omega
      have hnt₀ : ¬ Green16.IsTrivialZhaoSolution x₀ y₀ z₀ x₀' y₀' z₀' :=
        fun htriv => hnt (trivial_of_shift hxs hys hzs hxs' hys' hzs' htriv)
      have hbal₀ : IsBalanced x₀ y₀ z₀ x₀' y₀' z₀' :=
        hB_bal x₀ hx₀ y₀ hy₀ z₀ hz₀ x₀' hx₀' y₀' hy₀' z₀' hz₀' heq₀ hnt₀
      exact balanced_of_shift hxs hys hzs hxs' hys' hzs' hbal₀
    have hT₀_supp : ∀ τ ∈ badTuples T₀, 4 ≤ (tupSupp τ).card := by
      intro τ hτ
      rcases τ with ⟨x, y, z, x', y', z'⟩
      exact four_le_card_tupSupp_of_balanced (hT₀_bal (x, y, z, x', y', z') hτ)
    have hbad_le_bal : (badTuples T₀).card ≤ (balTuples S).card := by
      apply card_le_card
      intro τ hτ
      have hbal := hT₀_bal τ hτ
      rcases τ with ⟨x, y, z, x', y', z'⟩
      have hτm : (x, y, z, x', y', z') ∈ allTuples T₀ ∧
          x + 2 * y + 3 * z = x' + 2 * y' + 3 * z' ∧
          ¬ Green16.IsTrivialZhaoSolution x y z x' y' z' := by
        simpa [badTuples] using hτ
      have hallS : (x, y, z, x', y', z') ∈ allTuples S :=
        mem_allTuples_iff.mpr ((mem_allTuples_iff.mp hτm.1).trans hT₀_sub)
      simpa [balTuples] using ⟨hallS, hτm.2.1, hbal⟩
    have hE_bal : ((badTuples T₀).card : ℝ) ≤ (S.card : ℝ) ^ (1 + δ₂ N) :=
      (by exact_mod_cast hbad_le_bal : ((badTuples T₀).card : ℝ) ≤ (balTuples S).card).trans hS_bal'
    obtain ⟨r, hr6, hrm, hbound, hr2_low⟩ :=
      opt_subsample_size hN2 hδ₁_nn hδ₂_nn hδ₁s hδ₂s hpowN hB_card' hS_card' hT₀_size hE_bal
    obtain ⟨A, hA_subT, hA_free, hA_card⟩ := alteration_zhao_free hT₀_supp hr6 hrm hbound
    have hA_Icc : A ⊆ Icc 1 N := hA_subT.trans (hT₀_sub.trans hS_sub)
    have hAg : A.card ≤ Green16.g N := card_le_green16_g hA_Icc hA_free
    calc
      (N : ℝ) ^ (1 / 3 - h N)
          ≤ ((r / 2 : ℕ) : ℝ) := hr2_low
      _ ≤ (A.card : ℝ) := by exact_mod_cast hA_card
      _ ≤ (Green16.g N : ℝ) := by exact_mod_cast hAg

end OMA.R_Green16_zhao_question_R3
