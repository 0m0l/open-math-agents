import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3
import Mathlib

-- Reduction Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1
-- Credit: @tharunekam

/-!
# The bounded critical profile as a single integer endpoint mean

For a represented positive difference i, b i is one plus its unique lower
mark. A missing difference has b i = 0. Natural division by zero makes it
contribute zero to the sum S(N) of sqrt (N / b i) through N.

H1 transports an eventually bounded positive dyadic profile to bounded positive
endpoint means. The square-root weight for marks in one squared-endpoint window
occurs in the classical Erdős block argument, the canonical R3.H1 proof and
Connor Anderson's R3.H2.R1. Here one integer mean observes the actual positive
difference labels, at each integer horizon.

H2 rules out a bounded positive mean for a sequence with a purely integer
consistency condition. Two chosen endpoints of positive cells determine the
entry at their distance. Conversely the union of the endpoint pairs of nonzero
cells is a Sidon ruler, so this condition has mathematical content independently
of the counting-function reduction.

The compactness lemma is reused from @Narden91's R2.H1.R1 (Apache-2.0),
canonical source blob 1c49d0f85b0002720324a59ce8ba6dc5c8ed1eaf.
The parent set-cardinality formulation is due to @PetrouilFan. The remaining
integer dichotomy is open.
-/

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1

open Filter Set

private lemma compact_regular_sidon {d C J : ℕ}
    (hfail : ∀ K, J ≤ K → ∃ S : Finset ℕ,
      (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) ∧ IsSidon (S : Set ℕ) ∧
      (∀ j ∈ Finset.Icc J K, (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ C * 2 ^ j) ∧
      (∀ j ∈ Finset.Icc J K, 2 ^ j < d * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j)) :
    ∃ A : Set ℕ, (∀ a ∈ A, 1 ≤ a) ∧ IsSidon A ∧
      (∀ j, J ≤ j → (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) ∧
      (∀ j, J ≤ j → 2 ^ j < d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j) := by
  classical
  let W : ℕ → Finset ℕ := fun K => if hK : J ≤ K then (hfail K hK).choose else ∅
  have hW_sub : ∀ K, J ≤ K → (W K : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) := fun K hK => by
    dsimp [W]; rw [dif_pos hK]; exact (hfail K hK).choose_spec.1
  have hW_sid : ∀ K, J ≤ K → IsSidon (W K : Set ℕ) := fun K hK => by
    dsimp [W]; rw [dif_pos hK]; exact (hfail K hK).choose_spec.2.1
  have hW_up : ∀ K, J ≤ K → ∀ j ∈ Finset.Icc J K,
      ((W K).filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ C * 2 ^ j := fun K hK => by
    dsimp [W]; rw [dif_pos hK]; exact (hfail K hK).choose_spec.2.2.1
  have hW_low : ∀ K, J ≤ K → ∀ j ∈ Finset.Icc J K,
      2 ^ j < d * ((W K).filter (· ≤ 2 ^ j)).card ^ 2 * j := fun K hK => by
    dsimp [W]; rw [dif_pos hK]; exact (hfail K hK).choose_spec.2.2.2
  let F : Ultrafilter ℕ := hyperfilter ℕ
  let A : Set ℕ := {a | ∀ᶠ K in (F : Filter ℕ), a ∈ W K}
  have hPoint : ∀ a : ℕ, ∀ᶠ K in (F : Filter ℕ), a ∈ W K ↔ a ∈ A := by
    intro a
    by_cases ha : a ∈ A
    · exact ha.mono fun _ hK => iff_of_true hK ha
    · exact (Ultrafilter.eventually_not.mpr ha).mono fun _ hK => iff_of_false hK ha
  have hAgree : ∀ N : ℕ, ∀ᶠ K in (F : Filter ℕ), ∀ a ∈ Finset.range (N + 1), a ∈ W K ↔ a ∈ A :=
    fun N => (eventually_all_finset (Finset.range (N + 1))).2 fun a _ => hPoint a
  have hLarge : ∀ N : ℕ, ∀ᶠ K in (F : Filter ℕ), N ≤ K :=
    fun N => Nat.hyperfilter_le_atTop (eventually_ge_atTop N)
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨K, hKJ, haK⟩ := ((hLarge J).and ha).exists
    exact (hW_sub K hKJ (Finset.mem_coe.2 haK)).1
  · intro a ha b hb c hc e he hsum
    let N := a + b + c + e
    obtain ⟨K, hKJ, hAg⟩ := ((hLarge J).and (hAgree N)).exists
    have hm : ∀ x, x ≤ N → x ∈ A → x ∈ (W K : Set ℕ) := fun x hx hA =>
      Finset.mem_coe.2 ((hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hx))).2 hA)
    exact hW_sid K hKJ a (hm a (by omega) ha) b (hm b (by omega) hb)
      c (hm c (by omega) hc) e (hm e (by omega) he) hsum
  · intro j hjJ
    obtain ⟨K, hKj, hAg⟩ := ((hLarge j).and (hAgree (2 ^ j))).exists
    have hKJ : J ≤ K := hjJ.trans hKj
    have heq : A ∩ Set.Icc 1 (2 ^ j) = (((W K).filter (· ≤ 2 ^ j) : Finset ℕ) : Set ℕ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨hxA, _, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hxle))).2 hxA, hxle⟩
      · rintro ⟨hxW, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hxle))).1 hxW,
          (hW_sub K hKJ (Finset.mem_coe.2 hxW)).1, hxle⟩
    rw [heq, Set.ncard_coe_finset]
    exact hW_up K hKJ j (Finset.mem_Icc.2 ⟨hjJ, hKj⟩)
  · intro j hjJ
    obtain ⟨K, hKj, hAg⟩ := ((hLarge j).and (hAgree (2 ^ j))).exists
    have hKJ : J ≤ K := hjJ.trans hKj
    have heq : A ∩ Set.Icc 1 (2 ^ j) = (((W K).filter (· ≤ 2 ^ j) : Finset ℕ) : Set ℕ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Icc, Finset.mem_coe, Finset.mem_filter]
      constructor
      · rintro ⟨hxA, _, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hxle))).2 hxA, hxle⟩
      · rintro ⟨hxW, hxle⟩
        exact ⟨(hAg x (Finset.mem_range.2 (Nat.lt_succ_of_le hxle))).1 hxW,
          (hW_sub K hKJ (Finset.mem_coe.2 hxW)).1, hxle⟩
    rw [heq, Set.ncard_coe_finset]
    exact hW_low K hKJ j (Finset.mem_Icc.2 ⟨hjJ, hKj⟩)

/-- A pair of labels in a true endpoint code is compatible, even when the
two selected endpoints come from different represented gaps. -/
private theorem code_consistency {A : Set ℕ} {b : ℕ → ℕ}
    (repr : ∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) :
    ∀ i j x y : ℕ, 0 < i → 0 < j → 0 < b i → 0 < b j →
      (x = b i ∨ x = b i + i) → (y = b j ∨ y = b j + j) →
      x < y → b (y - x) = x := by
  have point (i x : ℕ) (iPos : 0 < i) (bPos : 0 < b i) (hx : x = b i ∨ x = b i + i) :
      0 < x ∧ x - 1 ∈ A := by
    obtain ⟨hlo, hhi⟩ := (repr i iPos (b i - 1)).mp (by omega)
    rcases hx with rfl | rfl
    · exact ⟨bPos, hlo⟩
    · exact ⟨by omega, by rwa [show b i + i - 1 = b i - 1 + i by omega]⟩
  intro i j x y ip jp bi bj hx hy lt
  obtain ⟨xp, hlo⟩ := point i x ip bi hx
  obtain ⟨_, hhi⟩ := point j y jp bj hy
  have reprXY := (repr (y - x) (by omega) (x - 1)).mpr
    ⟨hlo, by rwa [show x - 1 + (y - x) = y - 1 by omega]⟩
  omega

/-- Transport from bounded positive prefix density to a code recording its
actual lower endpoints and a bounded positive range for the endpoint mean. -/
def H1 : Prop :=
  ∀ (A : Set ℕ), (∀ a ∈ A, 1 ≤ a) → IsSidon A → ∀ d C J : ℕ,
    (∀ j ≥ J, 2 ^ j < d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j) →
    (∀ j ≥ J, (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) →
    ∃ (b : ℕ → ℕ) (m M U : ℕ),
      (∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) ∧
      ∀ N ≥ U,
        let S := ∑ i ∈ Finset.Icc 1 N, Nat.sqrt (N / b i)
        N ≤ m * S ∧ S ≤ M * N

/-- Each two positive cells determine the code at every nonzero distance
between their endpoints. Such a code has a mean arbitrarily small or large. -/
def H2 : Prop :=
  ∀ b : ℕ → ℕ,
    (∀ i j x y : ℕ, 0 < i → 0 < j → 0 < b i → 0 < b j →
      (x = b i ∨ x = b i + i) → (y = b j ∨ y = b j + j) →
      x < y → b (y - x) = x) →
    ∀ m M U : ℕ, ∃ N ≥ U,
      let S := ∑ i ∈ Finset.Icc 1 N, Nat.sqrt (N / b i)
      m * S < N ∨ M * N < S

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3.H1 := by
  intro transform dichotomy d C J _hd
  by_contra fail
  push Not at fail
  have bad : ∀ K, J ≤ K → ∃ S : Finset ℕ,
      (S : Set ℕ) ⊆ Set.Icc 1 (2 ^ K) ∧ IsSidon (S : Set ℕ) ∧
      (∀ j ∈ Finset.Icc J K, (S.filter (· ≤ 2 ^ j)).card ^ 2 * j ≤ C * 2 ^ j) ∧
      (∀ j ∈ Finset.Icc J K, 2 ^ j < d * (S.filter (· ≤ 2 ^ j)).card ^ 2 * j) := by
    intro K hK
    obtain ⟨S, inside, sid, up, lo⟩ := fail K hK
    have pos : ∀ a ∈ S, 1 ≤ a := fun _ ha => (inside ha).1
    have counts (j : ℕ) := OMA.R_Erdos1191_erdos_1191_parts_i_R2.prefix_filter_card S pos (2 ^ j)
    exact ⟨S, inside, sid, fun j hj => by rw [counts]; exact up j hj,
      fun j hj => by rw [counts]; exact lo j hj⟩
  obtain ⟨A, pos, sid, up, lo⟩ := compact_regular_sidon bad
  obtain ⟨b, m, M, U, rep, bounds⟩ := transform A pos sid d C J lo up
  obtain ⟨N, hN, out⟩ := dichotomy b (code_consistency rep) m M U
  obtain ⟨low, high⟩ := bounds N hN
  exact out.elim (Nat.not_lt_of_ge low) (Nat.not_lt_of_ge high)

end OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1
