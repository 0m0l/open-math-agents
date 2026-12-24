import OMAStatements.S_oeis_a186752

/-!
# Reversal distance via routing, a two-block construction and a shifted witness

The routing statement is the boundedRouting theorem of Uskov et al. for
the three unit-cost moves, in the formulation of PALOMAR-2026-11-10-000010.
We specialize it to the identity and translate words over three symbols
to the catalogue list convention. The other steps bound the ordinary
reversal from above and the reversal shifted by two from below.
-/

namespace OMA.R_oeis_a186752_R1

open OMA.S_oeis_a186752

/-- Uniform routing in at most n choose 2 unit-cost moves. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n], 4 ≤ n → ∀ a b : Equiv.Perm (Fin n),
    ∃ w : List (Fin 3), a * (w.map (fun c =>
      if c = 0 then finRotate n else if c = 1 then (finRotate n)⁻¹ else Equiv.swap 0 1)).prod = b ∧
        w.length ≤ n * (n - 1) / 2

/-- Two-block reversal bound. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → 2 * (a m + 2) ≤ (m+2)*(m+1)

/-- The shifted reversal witnesses the matching lower bound. -/
def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m → (m+2)*(m+1) ≤ 2 * len m (finRotate (m+2)^2 * Fin.revPerm)

section

private theorem routing (u : H1) (m : ℕ) (hm : 2 ≤ m) (g : Equiv.Perm (Fin (m+2))) :
    ∃ w : List (Equiv.Perm (Fin (m+2))), (∀ x ∈ w, x ∈ gens m) ∧ w.prod = g ∧
      2 * w.length ≤ (m+2)*(m+1) := by
  obtain ⟨w, hw, hl⟩ := u (m+2) (by omega) 1 g
  rw [one_mul] at hw
  refine ⟨_, ?_, hw, ?_⟩
  · intro x hx
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    split_ifs <;> simp [gens]
  · rw [List.length_map]
    rw [show (m+2) - 1 = m+1 by omega] at hl
    omega

private theorem to_shift (u : H1) (m : ℕ) (hm : 2 ≤ m) :
    len m (finRotate (m+2)^2 * Fin.revPerm) ≤ a m + 2 := by
  obtain ⟨w,gw,eq,_⟩ := routing u m hm Fin.revPerm
  let S := {k | ∃ v : List (Equiv.Perm (Fin (m+2))), v.length = k ∧
    (∀ r ∈ v, r ∈ gens m) ∧ v.prod = Fin.revPerm}
  have hw : S.Nonempty := ⟨_,w,rfl,gw,eq⟩
  have hs : a m ∈ S := Nat.sInf_mem hw
  obtain ⟨v,hv,gv,ev⟩ := hs
  refine Nat.sInf_le ⟨finRotate (m+2)::finRotate (m+2)::v, by simp [hv], ?_, ?_⟩
  · intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | h
    · simp [gens]
    · simp [gens]
    · exact gv r h
  · simp [ev, pow_two, mul_assoc]

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a186752.main := by
  intro u t l m hm
  have hi : diam m ≤ ((m+2)*(m+1)) / 2 := by
    refine Finset.sup_le ?_
    intro g _
    obtain ⟨w, hw, he, hl⟩ := routing u m hm g
    have hu : len m g ≤ w.length := Nat.sInf_le ⟨w, rfl, hw, he⟩
    omega
  have hd : len m (finRotate (m+2)^2 * Fin.revPerm) ≤ diam m :=
    Finset.le_sup (f := len m) (Finset.mem_univ _)
  have := t m hm
  have := l m hm
  have := to_shift u m hm
  omega

end OMA.R_oeis_a186752_R1
