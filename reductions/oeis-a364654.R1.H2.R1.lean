import OMAReductions.R_oeis_a364654_R1

/-!
# Three modular obstructions for A364654

Reduce signed seventh powers in ZMod, test their pair sums, and intersect
the allowed residues for t and 3t.
-/

-- Credit: @kimihiro64

namespace OMA.R_oeis_a364654_R1_H2_R1

open OMA.S_oeis_a364654

private theorem term_residue (m : ℕ) [NeZero m] (pw sums : List ℕ) {t : ℕ}
    (ht : IsTerm t)
    (hp : ∀ i : Fin m, i.val^7 % m ∈ pw)
    (ha : ∀ i j : Fin m, i.val ∈ pw → j.val ∈ pw → (i.val+j.val)%m ∈ sums) :
    t % m ∈ sums := by
  obtain ⟨x, y, he⟩ := ht
  have powRes (u : ℤ) : ((u : ZMod m)^7).val ∈ pw := by
    let i : Fin m := ⟨(u : ZMod m).val, ZMod.val_lt _⟩
    have h := hp i
    change (u : ZMod m).val^7 % m ∈ pw at h
    rwa [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val] at h
  have he' : (t : ZMod m) = (x : ZMod m)^7 + (y : ZMod m)^7 := by
    simpa only [Int.cast_natCast, Int.cast_add, Int.cast_pow] using
      congrArg (fun z : ℤ => (z : ZMod m)) he
  rw [← ZMod.val_natCast, he', ZMod.val_add]
  let i : Fin m := ⟨((x : ZMod m)^7).val, ZMod.val_lt _⟩
  let j : Fin m := ⟨((y : ZMod m)^7).val, ZMod.val_lt _⟩
  exact ha i j (powRes x) (powRes y)

private theorem readout (m t : ℕ) [NeZero m] (pw sums good : List ℕ)
    (ht : IsTerm t) (hs : IsTerm (3*t))
    (hp : ∀ i : Fin m, i.val^7 % m ∈ pw)
    (ha : ∀ i j : Fin m, i.val ∈ pw → j.val ∈ pw → (i.val+j.val)%m ∈ sums)
    (hc : ∀ i : Fin m, i.val ∈ sums → (3*i.val)%m ∈ sums → i.val ∈ good) :
    t % m ∈ good := by
  have hx := term_residue m pw sums ht hp ha
  have hy := term_residue m pw sums hs hp ha
  have hrem : (3*(t % m)) % m = (3*t)%m := by
    exact (Nat.mul_mod_mod 3 t m)
  let i : Fin m := ⟨t % m, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne m))⟩
  exact hc i hx (hrem.symm ▸ hy)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem mod29 (t : ℕ) (ht : IsTerm t) (hs : IsTerm (3*t)) :
    t % 29 ∈ ([0] : List ℕ) := by
  exact readout 29 t [0, 1, 12, 17, 28]
    [0, 1, 2, 5, 11, 12, 13, 16, 17, 18, 24, 27, 28]
    [0] ht hs (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem mod43 (t : ℕ) (ht : IsTerm t) (hs : IsTerm (3*t)) :
    t % 43 ∈ ([0, 2, 12, 14, 29, 31, 41] : List ℕ) := by
  exact readout 43 t [0, 1, 6, 7, 36, 37, 42]
    [0, 1, 2, 5, 6, 7, 8, 12, 13, 14, 29, 30, 31, 35, 36, 37, 38, 41, 42]
    [0, 2, 12, 14, 29, 31, 41] ht hs (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem mod49 (t : ℕ) (ht : IsTerm t) (hs : IsTerm (3*t)) :
    t % 49 ∈ ([0, 12, 17, 20, 29, 32, 37] : List ℕ) := by
  exact readout 49 t [0, 1, 18, 19, 30, 31, 48]
    [0, 1, 2, 11, 12, 13, 17, 18, 19, 20, 29, 30, 31, 32, 36, 37, 38, 47, 48]
    [0, 12, 17, 20, 29, 32, 37] ht hs (by decide +kernel) (by decide +kernel) (by decide +kernel)


/-- Residual inputs divisible by 49. -/
def H1 : Prop :=
  ∀ t : ℕ, 25 < t → 29 ∣ t →
    t % 43 ∈ ([0, 2, 12, 14, 29, 31, 41] : List ℕ) → 49 ∣ t →
    IsTerm t → ¬ IsTerm (3*t)

/-- Residual inputs in the six nonzero compatible classes modulo 49. -/
def H2 : Prop :=
  ∀ t : ℕ, 25 < t → 29 ∣ t →
    t % 43 ∈ ([0, 2, 12, 14, 29, 31, 41] : List ℕ) →
    t % 49 ∈ ([12, 17, 20, 29, 32, 37] : List ℕ) →
    IsTerm t → ¬ IsTerm (3*t)

theorem main : H1 → H2 → OMA.R_oeis_a364654_R1.H2 := by
  intro h1 h2 s t hlarge hs ht _ he
  subst s
  have h29 : 29 ∣ t := Nat.dvd_of_mod_eq_zero (by simpa using mod29 t ht hs)
  have h43 := mod43 t ht hs
  have h49 := mod49 t ht hs
  rcases List.mem_cons.mp h49 with h | h
  · exact h1 t hlarge h29 h43 (Nat.dvd_of_mod_eq_zero h) ht hs
  · exact h2 t hlarge h29 h43 h ht hs

end OMA.R_oeis_a364654_R1_H2_R1
