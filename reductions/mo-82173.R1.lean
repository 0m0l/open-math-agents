import OMAStatements.S_mo_82173
import Mathlib.Algebra.Order.Group.Unbundled.Int

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_82173_R1

open OMA.S_mo_82173 (wordValue wordDist IsAutomaticStructure WordHyperbolic)

private theorem wordValue_cons {A G : Type} [Group G] (gen : A → G) (a : A) (w : List A) :
    wordValue gen (a :: w) = gen a * wordValue gen w := by
  simp only [wordValue, List.map_cons, List.prod_cons]

/-- For the standard infinite cyclic generating set, the word distance is exactly
 the absolute difference of exponents. Repeated letters for either generator are allowed. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (A : Type) (gen : A → G) (e : G ≃* Multiplicative ℤ),
    Set.range (fun a => (e (gen a)).toAdd) = ({1, -1} : Set ℤ) →
    ∀ g h : G, wordDist gen g h = ((e h).toAdd - (e g).toAdd).natAbs

/-- The automatic-group problem for inputs that do not have the standard cyclic
 word metric presentation singled out above. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (A : Type) [Finite A] (gen : A → G) (L : Language A),
    IsAutomaticStructure gen L →
    (¬ ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f) →
    (¬ ∃ e : G ≃* Multiplicative ℤ,
      Set.range (fun a => (e (gen a)).toAdd) = ({1, -1} : Set ℤ)) →
    WordHyperbolic gen

/-- Each letter changes the exponent by one, and repeating a letter of the
 appropriate sign realizes the lower bound on length. -/
theorem standardCyclicMetric : H1 := by
  intro G _ A gen e hgen g h
  have hletter (a : A) : (e (gen a)).toAdd.natAbs = 1 := by
    have hm : (e (gen a)).toAdd ∈ ({1, -1} : Set ℤ) := hgen ▸ ⟨a, rfl⟩
    rcases (show (e (gen a)).toAdd = 1 ∨ (e (gen a)).toAdd = -1 by
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm) with hp | hn
    · rw [hp]
      rfl
    · rw [hn]
      rfl
  have hbound (w : List A) : (e (wordValue gen w)).toAdd.natAbs ≤ w.length := by
    induction w with
    | nil => simp [wordValue]
    | cons a w ih =>
      rw [wordValue_cons, map_mul, toAdd_mul, List.length_cons]
      calc
        _ ≤ (e (gen a)).toAdd.natAbs + (e (wordValue gen w)).toAdd.natAbs :=
          Int.natAbs_add_le _ _
        _ = 1 + (e (wordValue gen w)).toAdd.natAbs := by rw [hletter]
        _ ≤ w.length + 1 := by simpa only [Nat.add_comm 1] using Nat.add_le_add_left ih 1
  have hrep (a : A) (n : ℕ) :
      (e (wordValue gen (List.replicate n a))).toAdd = (n : ℤ) * (e (gen a)).toAdd := by
    induction n with
    | zero => simp [wordValue]
    | succ n ih =>
      simp only [List.replicate_succ, wordValue_cons, map_mul, toAdd_mul,
        ih, Nat.cast_succ, add_mul, one_mul, add_comm]
  let z : ℤ := (e h).toAdd - (e g).toAdd
  have hz : (e (g⁻¹ * h)).toAdd = z := by
    simp only [z, map_mul, map_inv, toAdd_mul, toAdd_inv, sub_eq_add_neg, add_comm]
  have hsign : ∃ a : A, (z.natAbs : ℤ) * (e (gen a)).toAdd = z := by
    by_cases hnonneg : 0 ≤ z
    · have hm : (1 : ℤ) ∈ Set.range (fun a => (e (gen a)).toAdd) := by rw [hgen]; simp
      obtain ⟨a, ha⟩ := hm
      change (e (gen a)).toAdd = 1 at ha
      exact ⟨a, by rw [ha, mul_one, Int.natCast_natAbs, abs_of_nonneg hnonneg]⟩
    · have hm : (-1 : ℤ) ∈ Set.range (fun a => (e (gen a)).toAdd) := by rw [hgen]; simp
      obtain ⟨a, ha⟩ := hm
      change (e (gen a)).toAdd = -1 at ha
      exact ⟨a, by rw [ha, mul_neg, mul_one, Int.natCast_natAbs,
        abs_of_nonpos (le_of_not_ge hnonneg), neg_neg]⟩
  obtain ⟨a, ha⟩ := hsign
  let lengths : Set ℕ := {n | ∃ w : List A, w.length = n ∧ wordValue gen w = g⁻¹ * h}
  have hwitness : z.natAbs ∈ lengths := by
    refine ⟨List.replicate z.natAbs a, List.length_replicate, e.injective ?_⟩
    change (e (wordValue gen (List.replicate z.natAbs a))).toAdd = (e (g⁻¹ * h)).toAdd
    exact (hrep a z.natAbs).trans (ha.trans hz.symm)
  change sInf lengths = z.natAbs
  refine le_antisymm (Nat.sInf_le hwitness) ?_
  have hleast : sInf lengths ∈ lengths := Nat.sInf_mem ⟨_, hwitness⟩
  obtain ⟨w, hw, hval⟩ := hleast
  rw [← hw, ← hz, ← hval]
  exact hbound w

/-- Orienting the two differences on the left determines a cross-pairing on
 the right whose absolute differences dominate their sum. -/
private theorem integerFourPoint (a b c d : ℤ) :
    (b - a).natAbs + (d - c).natAbs ≤
      max ((c - a).natAbs + (d - b).natAbs) ((d - a).natAbs + (c - b).natAbs) := by
  simp only [le_max_iff, ← Int.ofNat_le, Int.natCast_add, Int.natCast_natAbs]
  have pos (x y : ℤ) : x - y ≤ |x - y| := le_abs_self _
  have neg (x y : ℤ) : y - x ≤ |x - y| := by
    simpa only [neg_sub] using neg_le_abs (x - y)
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonneg (sub_nonneg.mpr hcd)]
    right
    have h₁ := pos d a
    have h₂ := neg c b
    omega
  · rw [abs_of_nonneg (sub_nonneg.mpr hab), abs_of_nonpos (sub_nonpos.mpr hdc)]
    left
    have h₁ := pos c a
    have h₂ := neg d b
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr hba), abs_of_nonneg (sub_nonneg.mpr hcd)]
    left
    have h₁ := neg c a
    have h₂ := pos d b
    omega
  · rw [abs_of_nonpos (sub_nonpos.mpr hba), abs_of_nonpos (sub_nonpos.mpr hdc)]
    right
    have h₁ := neg d a
    have h₂ := pos c b
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_82173.main := by
  classical
  intro h₁ h₂ G _ A _ gen L hauto hnz
  by_cases hc : ∃ e : G ≃* Multiplicative ℤ,
      Set.range (fun a => (e (gen a)).toAdd) = ({1, -1} : Set ℤ)
  · obtain ⟨e, he⟩ := hc
    refine ⟨0, ?_⟩
    intro a b c d
    simp only [Nat.add_zero, h₁ G A gen e he]
    exact integerFourPoint _ _ _ _
  · exact h₂ G A gen L hauto hnz hc

end OMA.R_mo_82173_R1
