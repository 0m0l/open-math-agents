import OMAStatements.S_oeis_a219963
import Mathlib

-- Credit: @ECqwq

/-!
# Adjacent pairs from quadratic lifts and finite positive orbit certificates

The first step consists of four short paths whose root labels follow from
consecutive-square inequalities. The second step asks for unbounded
parameters with finite certificates. Every datum for a single parameter,
including the two closed floor orbits, can be checked by finite computation.
A certificate at one parameter does not establish unboundedness.
-/

namespace OMA.R_oeis_a219963_R1

open OMA.S_oeis_a219963

private theorem safe_of_cert {f : ℕ → ℕ} {x : ℕ}
    (h : ∃ w : List ℕ, x ∈ w ∧ 0 ∉ w ∧ ∀ y ∈ w, f y ∈ w) :
    ∀ k : ℕ, f^[k] x ≠ 0 := by
  obtain ⟨w,hx,hz,hc⟩ := h
  intro k
  have hm : f^[k] x ∈ w := by
    induction k with
    | zero => exact hx
    | succ k ih => simpa only [Function.iterate_succ_apply'] using hc _ ih
  exact fun e => hz (e ▸ hm)

private theorem safe_before_path {f : ℕ → ℕ} (hf : f 0=0) {x y : ℕ}
    (n : ℕ) (he : f^[n] x = y) (hs : ∀ k : ℕ, f^[k] y ≠ 0) :
    ∀ k : ℕ, f^[k] x ≠ 0 := by
  intro k hk
  apply hs k
  rw [← he,← Function.iterate_add_apply, Nat.add_comm k n, Function.iterate_add_apply,hk]
  exact (show Function.IsFixedPt f 0 from hf).iterate n

/-- Exact ceiling and floor paths from the two adjacent lifts. -/
def H1 : Prop :=
  let L := fun t : ℕ => t*t+t+2
  ∀ t ≥ 4, gCeil^[2] (L t) = t ∧ gCeil^[3] (L t+1) = t+1 ∧
    gFloor^[2] (L t) = 2*t^2 ∧ gFloor^[3] (L t+1) = 2*(t-1)^2

/-- Finite positive closed lists at unbounded parameters of the lift. The ceiling
certificates are needed only at the base, even after arbitrarily many lifts. -/
def H2 : Prop :=
  let L := fun t : ℕ => t*t+t+2
  let cert := fun (f : ℕ → ℕ) (x : ℕ) =>
    ∃ w : List ℕ, x ∈ w ∧ 0 ∉ w ∧ ∀ y ∈ w, f y ∈ w
  ∀ B : ℕ, ∃ b j : ℕ, 4 ≤ b ∧ cert gCeil b ∧ cert gCeil (b+1) ∧
    let t := L^[j] b
    B < t ∧ cert gFloor (2*t^2) ∧ cert gFloor (2*(t-1)^2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219963.main := by
  intro h1 h2
  let L := fun t : ℕ => t*t+t+2
  let safe := fun (f : ℕ → ℕ) (x : ℕ) => ∀ k : ℕ, f^[k] x ≠ 0
  have hc0 : gCeil 0=0 := by decide
  have hf0 : gFloor 0=0 := by decide
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨b,j,hb,cb,cb',hB,cf,cf'⟩ := h2 B
  have tower (i : ℕ) : 4 ≤ L^[i] b ∧ safe gCeil (L^[i] b) ∧ safe gCeil (L^[i] b+1) := by
    induction i with
    | zero => exact ⟨hb,safe_of_cert cb,safe_of_cert cb'⟩
    | succ i ih =>
      let t := L^[i] b
      change 4 ≤ t ∧ safe gCeil t ∧ safe gCeil (t+1) at ih
      obtain ⟨ht,hc,hc'⟩ := ih
      obtain ⟨ha,hd,_,_⟩ := h1 t ht
      simp only [Function.iterate_succ_apply']
      change 4 ≤ L t ∧ safe gCeil (L t) ∧ safe gCeil (L t+1)
      exact ⟨by dsimp only [L]; omega, safe_before_path hc0 2 ha hc, safe_before_path hc0 3 hd hc'⟩
  let t := L^[j] b
  have hh := tower (j+1)
  simp only [Function.iterate_succ_apply'] at hh
  obtain ⟨_,hc,hc'⟩ := hh
  have ht : 4 ≤ t := (tower j).1
  obtain ⟨_,_,ha,hd⟩ := h1 t ht
  have hlarge : B<t := hB
  refine ⟨L t,?_,?_⟩
  · exact ⟨⟨safe_before_path hf0 2 ha (safe_of_cert cf),hc⟩,
      ⟨safe_before_path hf0 3 hd (safe_of_cert cf'),hc'⟩⟩
  · dsimp only [L]
    omega

end OMA.R_oeis_a219963_R1
