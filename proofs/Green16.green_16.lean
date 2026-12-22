import FormalConjectures.GreensOpenProblems.«16»
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log

/-!
An exact finite formula by inclusion-exclusion on the forbidden four-element sets.
At base `2 ^ N + 1` the coefficients of the size generating polynomial do not
carry, so the floor logarithm extracts its degree. This is a finite formula,
not an asymptotic estimate.
-/

section
open Finset
open scoped BigOperators

namespace OMA

def edges (V : Finset ℕ) : Finset (Finset ℕ) :=
  ((V ×ˢ (V ×ˢ (V ×ˢ V))).filter fun t : ℕ × ℕ × ℕ × ℕ =>
    [t.1, t.2.1, t.2.2.1, t.2.2.2].Nodup ∧
    t.1 + 3 * t.2.1 = 2 * t.2.2.1 + 2 * t.2.2.2).image
    fun t => {t.1, t.2.1, t.2.2.1, t.2.2.2}

lemma edge_sub {V e : Finset ℕ} (he : e ∈ edges V) : e ⊆ V := by
  obtain ⟨⟨x, y, z, w⟩, ht, rfl⟩ := mem_image.mp he
  have hv := (mem_filter.mp ht).1
  simp only [mem_product] at hv
  simpa only [insert_subset_iff, singleton_subset_iff] using hv

lemma edge_free {A V : Finset ℕ} (hA : A ⊆ V) :
    Green16.SolutionFree A ↔ (edges V).filter (fun e => e ⊆ A) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_filter]
  constructor
  · intro h e ⟨he, hs⟩
    obtain ⟨⟨x, y, z, w⟩, ht, rfl⟩ := mem_image.mp he
    simp only [insert_subset_iff, singleton_subset_iff] at hs
    exact h x hs.1 y hs.2.1 z hs.2.2.1 w hs.2.2.2 (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2
  · intro h x hx y hy z hz w hw hd he
    apply h {x,y,z,w}
    constructor
    · exact mem_image.mpr ⟨(x,y,z,w), mem_filter.mpr ⟨
        mem_product.mpr ⟨hA hx, mem_product.mpr ⟨hA hy, mem_product.mpr ⟨hA hz, hA hw⟩⟩⟩,
        hd, he⟩, rfl⟩
    · simp only [insert_subset_iff, singleton_subset_iff]
      exact ⟨hx, hy, hz, hw⟩

def cover (S : Finset (Finset ℕ)) : Finset ℕ := S.biUnion id

lemma cover_sub (S : Finset (Finset ℕ)) (A : Finset ℕ) :
    cover S ⊆ A ↔ ∀ e ∈ S, e ⊆ A := by
  simp [cover]

lemma sum_above (V U : Finset ℕ) (hU : U ⊆ V) (b : ℤ) :
    (∑ A ∈ V.powerset, if U ⊆ A then b ^ A.card else 0) =
      b ^ U.card * (b + 1) ^ (V.card - U.card) := by
  let g : ℕ → ℤ := fun x => if x ∈ U then 0 else 1
  have hprod := Finset.prod_add (fun _ : ℕ => b) g V
  have hleft : (∏ x ∈ V, (b + g x)) = b ^ U.card * (b + 1) ^ (V.card - U.card) := by
    rw [← Finset.prod_sdiff (f := fun x => b + g x) hU]
    have h1 : (∏ x ∈ V \ U, (b + g x)) = (b + 1) ^ (V.card - U.card) := by
      rw [← card_sdiff_of_subset hU, ← Finset.prod_const]
      exact Finset.prod_congr rfl (fun x hx => by simp [g, (mem_sdiff.mp hx).2])
    have h2 : (∏ x ∈ U, (b + g x)) = b ^ U.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl (fun x hx => by simp [g, hx])
    rw [h1, h2, mul_comm]
  rw [← hleft, hprod]
  apply sum_congr rfl
  intro A hA
  rw [Finset.prod_const]
  by_cases hs : U ⊆ A
  · rw [if_pos hs]
    have hg : (∏ x ∈ V \ A, g x) = 1 := by
      apply Finset.prod_eq_one
      intro x hx
      exact if_neg (fun hu => (mem_sdiff.mp hx).2 (hs hu))
    rw [hg, mul_one]
  · rw [if_neg hs]
    obtain ⟨x, hx, hxa⟩ := not_subset.mp hs
    have hx' : x ∈ V \ A := mem_sdiff.mpr ⟨hU hx, hxa⟩
    have hg : (∏ x ∈ V \ A, g x) = 0 := by
      rw [← Finset.mul_prod_erase _ _ hx', show g x = 0 from if_pos hx, zero_mul]
    rw [hg, mul_zero]

def evalCount (V : Finset ℕ) (b : ℤ) : ℤ :=
  ∑ S ∈ (edges V).powerset,
    (-1) ^ S.card * (b ^ (cover S).card * (b + 1) ^ (V.card - (cover S).card))

lemma restricted (A V : Finset ℕ) :
    ((edges V).powerset.filter fun S => cover S ⊆ A) =
      ((edges V).filter fun e => e ⊆ A).powerset := by
  ext S
  simp only [mem_filter, mem_powerset, cover_sub]
  constructor
  · intro ⟨h1,h2⟩ e he
    exact mem_filter.mpr ⟨h1 he, h2 e he⟩
  · intro h
    exact ⟨fun _ he => (mem_filter.mp (h he)).1, fun _ he => (mem_filter.mp (h he)).2⟩

lemma evalCount_eq (V : Finset ℕ) (b : ℤ) :
    evalCount V b = ∑ A ∈ V.powerset, if (edges V).filter (fun e => e ⊆ A) = ∅ then b ^ A.card else 0 := by
  unfold evalCount
  calc
    _ = ∑ S ∈ (edges V).powerset, ∑ A ∈ V.powerset,
        if cover S ⊆ A then (-1 : ℤ) ^ S.card * b ^ A.card else 0 := by
      apply sum_congr rfl
      intro S hS
      have ht : cover S ⊆ V := (cover_sub S V).mpr (fun e he => edge_sub (mem_powerset.mp hS he))
      rw [← sum_above V (cover S) ht b, mul_sum]
      apply sum_congr rfl
      intro A _
      split <;> simp_all
    _ = ∑ A ∈ V.powerset, ∑ S ∈ (edges V).powerset,
        if cover S ⊆ A then (-1 : ℤ) ^ S.card * b ^ A.card else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro A _
      rw [← sum_filter, restricted, ← sum_mul, sum_powerset_neg_one_pow_card]
      split <;> simp_all

def admissible (V : Finset ℕ) : Finset (Finset ℕ) :=
  V.powerset.filter fun A => (edges V).filter (fun e => e ⊆ A) = ∅

lemma mem_admissible {A V : Finset ℕ} :
    A ∈ admissible V ↔ A ⊆ V ∧ Green16.SolutionFree A := by
  simp only [admissible, mem_filter, mem_powerset]
  exact and_congr_right (fun h => (edge_free h).symm)

lemma toNat_count (V : Finset ℕ) (b : ℕ) :
    (evalCount V b).toNat = ∑ A ∈ admissible V, b ^ A.card := by
  rw [evalCount_eq, ← sum_filter]
  norm_cast

end OMA

def OMA.answer : ℕ → ℕ := fun N =>
  let b : ℕ := 2 ^ N + 1
  Nat.log b (OMA.evalCount (Icc 1 N) b).toNat

theorem OMA.solution : Green16.green_16.answer = OMA.answer → type_of% @Green16.green_16 := by
  intro h
  rw [h]
  intro N
  let V : Finset ℕ := Icc 1 N
  let b : ℕ := 2 ^ N + 1
  let s := OMA.admissible V
  have hn : s.Nonempty := ⟨∅, OMA.mem_admissible.mpr ⟨empty_subset _, by simp [Green16.SolutionFree]⟩⟩
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image s Finset.card hn
  have hb : 1 < b := by
    have hp : 0 < (2 : ℕ) ^ N := by positivity
    dsimp [b]
    omega
  have hcard : s.card ≤ 2 ^ N := by
    have hc := Finset.card_le_card (Finset.filter_subset (s := V.powerset)
      (fun A => (OMA.edges V).filter (fun e => e ⊆ A) = ∅))
    simpa [s, OMA.admissible, V, Nat.card_Icc] using hc
  have hlo : b ^ A.card ≤ ∑ B ∈ s, b ^ B.card :=
    Finset.single_le_sum (fun B _ => Nat.zero_le (b ^ B.card)) hA
  have hhi : (∑ B ∈ s, b ^ B.card) < b ^ (A.card + 1) := by
    calc
      _ ≤ ∑ _B ∈ s, b ^ A.card := Finset.sum_le_sum (fun B hB =>
        Nat.pow_le_pow_right hb.le (hmax B hB))
      _ = s.card * b ^ A.card := by simp [Finset.sum_const]
      _ < b ^ (A.card + 1) := by
        rw [pow_succ, mul_comm (b ^ A.card) b]
        exact Nat.mul_lt_mul_of_pos_right (by dsimp [b]; omega) (by positivity)
  have hc : A.card = OMA.answer N := by
    change A.card = Nat.log b (OMA.evalCount V b).toNat
    rw [OMA.toNat_count]
    exact (Nat.log_eq_of_pow_le_of_lt_pow hlo hhi).symm
  have ha := OMA.mem_admissible.mp hA
  refine ⟨A, ha.1, ha.2, hc, ⟨ha, ?_⟩⟩
  intro B hB _
  exact hmax B (OMA.mem_admissible.mpr hB)

end
