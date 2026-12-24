import OMAStatements.S_mo_307035
import Mathlib
-- Credit: @pankajarm

namespace OMA.W307035

open OMA.S_mo_307035

variable {X M : Type*} {φ : ℝ → X → X} {π : X → M}

theorem orbit_eq (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s+t) x = φ s (φ t x))
    (x : X) (t : ℝ) : Set.range (fun s => φ s (φ t x)) = Set.range (fun s => φ s x) := by
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s + t, hadd s t x⟩
  · rintro ⟨s, rfl⟩
    refine ⟨s - t, ?_⟩
    simp only
    rw [← hadd]
    simp

theorem mem_self (h0 : ∀ x, φ 0 x = x) (p : PrimeOrbit φ π) :
    p.property.1.choose ∈ p.val := by
  have e := p.property.1.choose_spec.1
  exact (Set.ext_iff.mp e _).mpr ⟨0, h0 _⟩

theorem eq_of_mem (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s+t) x = φ s (φ t x))
    (p q : PrimeOrbit φ π) (y : X) (hp : y ∈ p.val) (hq : y ∈ q.val) : p = q := by
  apply Subtype.ext
  have key : ∀ r : PrimeOrbit φ π, y ∈ r.val → r.val = Set.range (fun s => φ s y) := by
    intro r hr
    have e := r.property.1.choose_spec.1
    rw [e] at hr ⊢
    obtain ⟨t, rfl⟩ := hr
    rw [orbit_eq h0 hadd]
  rw [key p hp, key q hq]

theorem w_const (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s+t) x = φ s (φ t x))
    (w : X → ℕ) (hw : ∀ t x, w (φ t x) = w x) (p : PrimeOrbit φ π) (x y : X)
    (hx : x ∈ p.val) (hy : y ∈ p.val) : w x = w y := by
  have e := p.property.1.choose_spec.1
  rw [e] at hx hy
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  rw [hw, hw]

theorem passage_of_mem (h0 : ∀ x, φ 0 x = x) (hadd : ∀ s t x, φ (s+t) x = φ s (φ t x))
    (c : PrimeOrbit φ π →₀ ℕ) (p : PrimeOrbit φ π) (x : X) (hx : x ∈ p.val) :
    passage c x = c p := by
  classical
  unfold passage
  rw [Finsupp.sum]
  rw [Finset.sum_eq_single p]
  · simp [hx]
  · intro q _ hqp
    rw [if_neg]
    intro hq
    exact hqp (eq_of_mem h0 hadd q p x hq hx)
  · intro hp
    rw [Finsupp.notMem_support_iff] at hp
    simp [hp]

theorem passage_of_not_mem (c : PrimeOrbit φ π →₀ ℕ) (x : X)
    (hx : ∀ p : PrimeOrbit φ π, x ∉ p.val) : passage c x = 0 := by
  classical
  unfold passage
  rw [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro q _
  convert if_neg (hx q)

end OMA.W307035

theorem OMA.solution : type_of% @OMA.S_mo_307035.main := by
  classical
  intro X M φ π h0 hadd w hw ⟨S, hS⟩
  let rep : OMA.S_mo_307035.PrimeOrbit φ π → X := fun p => p.property.1.choose
  have hrep : ∀ p, rep p ∈ p.val := fun p => OMA.W307035.mem_self h0 p
  have hsupp : ∀ p, w (rep p) ≠ 0 → p ∈ S := by
    intro p hp
    obtain ⟨q, hqS, hq⟩ := hS (rep p) hp
    rw [OMA.W307035.eq_of_mem h0 hadd p q (rep p) (hrep p) hq]
    exact hqS
  let c : OMA.S_mo_307035.PrimeOrbit φ π →₀ ℕ := Finsupp.onFinset S (fun p => w (rep p)) hsupp
  have hc : ∀ p, c p = w (rep p) := fun p => Finsupp.onFinset_apply
  refine ⟨c, ?_, ?_⟩
  · intro x
    by_cases hx : ∃ p : OMA.S_mo_307035.PrimeOrbit φ π, x ∈ p.val
    · obtain ⟨p, hp⟩ := hx
      rw [OMA.W307035.passage_of_mem h0 hadd c p x hp, hc]
      exact OMA.W307035.w_const h0 hadd w hw p _ _ (hrep p) hp
    · push Not at hx
      rw [OMA.W307035.passage_of_not_mem c x hx]
      by_contra hne
      obtain ⟨p, _, hp⟩ := hS x (Ne.symm hne)
      exact hx p hp
  · intro c' hc'
    ext p
    rw [hc, ← hc' (rep p), OMA.W307035.passage_of_mem h0 hadd c' p _ (hrep p)]
