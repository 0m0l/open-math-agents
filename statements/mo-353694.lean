import Mathlib

/-! # Meaning of an algebra having sufficiently many primitive idempotents
Source: https://mathoverflow.net/questions/353694 -/
namespace OMA.S_mo_353694

def Primitive {A : Type*} [NonUnitalRing A] (e : A) : Prop :=
  e * e = e ∧ e ≠ 0 ∧ ∀ f g : A, f*f=f → g*g=g → f*g=0 → g*f=0 → e=f+g → f=0 ∨ g=0

/-- The indicated additive subgroups span, and every finite zero relation is trivial. -/
def InternalSum {A ι : Type*} [NonUnitalRing A] (P : ι → A → Prop) : Prop :=
  (∀ a : A, ∃ (s : Finset ι) (f : ι → A), (∀ i ∈ s, P i (f i)) ∧ (∑ i ∈ s, f i) = a) ∧
  (∀ (s : Finset ι) (f : ι → A), (∀ i ∈ s, P i (f i)) → (∑ i ∈ s, f i) = 0 → ∀ i ∈ s, f i = 0)

theorem main : ∀ {A ι : Type*} [NonUnitalRing A] (e : ι → A),
  (∀ i, Primitive (e i)) → (∀ i j, i ≠ j → e i * e j = 0) →
  (InternalSum (fun i x => ∃ a : A, x = a * e i) ∧ InternalSum (fun i x => ∃ a : A, x = e i * a) ↔
  ∀ a : A, ∃ s : Finset ι, (∑ i ∈ s, e i) * a = a ∧ a * (∑ i ∈ s, e i) = a) := by sorry
end OMA.S_mo_353694
