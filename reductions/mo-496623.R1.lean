import OMAStatements.S_mo_496623
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Field.Rat

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_496623_R1

open OMA.S_mo_496623

/-- The low homological degrees, in every internal weight. Here every chain is
    a cycle, and the supported boundary spaces are kernels of normalized coordinates. -/
def H1 : Prop :=
  ∀ q n : Nat, q ≤ 1 →
    (∀ c : Chain q n, IsCyclicCycle q n c) ∧
    ((q = 0 ∨ (n % 2 = 1 ∧ 1 < n)) →
      ∃ L : Chain q n →ₗ[Rat] Rat, L (repCycle q n) = 1 ∧
        ∀ c : Chain q n, IsCyclicBoundary q n c ↔ L c = 0) ∧
    (¬ (q = 0 ∨ (n % 2 = 1 ∧ 1 < n)) →
      ∀ c : Chain q n, IsCyclicBoundary q n c)

/-- In higher homological degrees, the proposed representative is a cycle and
    generates modulo boundaries on the support; off the support no generator is needed. -/
def H2 : Prop :=
  ∀ q n : Nat, 2 ≤ q →
    (IsNonzero q n →
      IsCyclicCycle q n (repCycle q n) ∧
      ∀ c : Chain q n, IsCyclicCycle q n c →
        ∃ a : Rat, IsCyclicBoundary q n (chainSub c (chainSmul a (repCycle q n)))) ∧
    (¬ IsNonzero q n →
      ∀ c : Chain q n, IsCyclicCycle q n c → IsCyclicBoundary q n c)

/-- Independent detection in higher degrees: a functional kills all cyclic
    boundaries and evaluates to one on the proposed generator. -/
def H3 : Prop :=
  ∀ q n : Nat, 2 ≤ q → IsNonzero q n →
    ∃ L : Chain q n →ₗ[Rat] Rat, L (repCycle q n) = 1 ∧
      ∀ c : Chain q n, IsCyclicBoundary q n c → L c = 0

lemma coordinate_sub {q n : Nat} (L : Chain q n →ₗ[Rat] Rat)
    (hL : L (repCycle q n) = 1) (c : Chain q n) (a : Rat) :
    L (chainSub c (chainSmul a (repCycle q n))) = L c - a := by
  change L (c - a • repCycle q n) = L c - a
  rw [map_sub, map_smul, hL, smul_eq_mul, mul_one]

private theorem detected {q n : Nat} {L : Chain q n →ₗ[Rat] Rat}
    (hL : L (repCycle q n) = 1)
    (hB : ∀ c : Chain q n, IsCyclicBoundary q n c → L c = 0) :
    ¬ IsCyclicBoundary q n (repCycle q n) ∧
    ∀ (c : Chain q n) (a : Rat),
      IsCyclicBoundary q n (chainSub c (chainSmul a (repCycle q n))) → a = L c := by
  constructor
  · intro h
    exact one_ne_zero (hL.symm.trans (hB _ h))
  · intro c a ha
    have h := hB _ ha
    rw [coordinate_sub L hL c a] at h
    exact (sub_eq_zero.mp h).symm

private theorem low_support {q n : Nat} (hq : q ≤ 1) :
    IsNonzero q n ↔ q = 0 ∨ (n % 2 = 1 ∧ 1 < n) := by
  unfold IsNonzero
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_496623.main := by
  intro h1 h2 h3
  have allDegrees : ∀ q n : Nat,
      (IsNonzero q n →
        IsCyclicCycle q n (repCycle q n) ∧
        ¬ IsCyclicBoundary q n (repCycle q n) ∧
        ∀ c : Chain q n, IsCyclicCycle q n c →
          ∃ a : Rat,
            IsCyclicBoundary q n (chainSub c (chainSmul a (repCycle q n))) ∧
            ∀ d : Rat,
              IsCyclicBoundary q n (chainSub c (chainSmul d (repCycle q n))) → d = a) ∧
      (¬ IsNonzero q n →
        ∀ c : Chain q n, IsCyclicCycle q n c → IsCyclicBoundary q n c) := by
    intro q n
    by_cases hq : q ≤ 1
    · obtain ⟨hcycle, hker, hvanish⟩ := h1 q n hq
      constructor
      · intro hn
        obtain ⟨L, hL, hB⟩ := hker ((low_support hq).mp hn)
        obtain ⟨hne, hcoeff⟩ := detected hL (fun c => (hB c).mp)
        refine ⟨hcycle _, hne, ?_⟩
        intro c _
        refine ⟨L c, (hB _).mpr ?_, hcoeff c⟩
        rw [coordinate_sub L hL, sub_self]
      · intro hn c _
        exact hvanish (fun h => hn ((low_support hq).mpr h)) c
    · have hq' : 2 ≤ q := by omega
      obtain ⟨hgen, hvanish⟩ := h2 q n hq'
      refine ⟨?_, hvanish⟩
      intro hn
      obtain ⟨hr, hgen⟩ := hgen hn
      obtain ⟨L, hL, hB⟩ := h3 q n hq' hn
      obtain ⟨hne, hcoeff⟩ := detected hL hB
      refine ⟨hr, hne, ?_⟩
      intro c hc
      obtain ⟨a, ha⟩ := hgen c hc
      exact ⟨a, ha, fun d hd => (hcoeff c d hd).trans (hcoeff c a ha).symm⟩
  have h02 : IsNonzero 0 2 := Or.inr (Or.inl (by decide))
  have h13 : IsNonzero 1 3 := Or.inr (Or.inr (by decide))
  have h23 : IsNonzero 2 3 := Or.inr (Or.inr (by decide))
  have h12 : ¬ IsNonzero 1 2 := by unfold IsNonzero; decide
  have h33 : ¬ IsNonzero 3 3 := by unfold IsNonzero; decide
  have h10 : ¬ IsNonzero 1 0 := by unfold IsNonzero; decide
  obtain ⟨hc02, hb02, _⟩ := (allDegrees 0 2).1 h02
  obtain ⟨hc13, hb13, _⟩ := (allDegrees 1 3).1 h13
  obtain ⟨hc23, hb23, _⟩ := (allDegrees 2 3).1 h23
  exact ⟨allDegrees, ⟨hc02, hb02⟩, ⟨hc13, hb13⟩, ⟨hc23, hb23⟩,
    (allDegrees 1 2).2 h12, (allDegrees 3 3).2 h33, (allDegrees 1 0).2 h10⟩

end OMA.R_mo_496623_R1
