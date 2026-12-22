import OMAReductions.R_oeis_a273875_R1_H2_R1

/-!
For the factor-four version, certify every primitive input through 160.
Two infinite families have witnesses with zero middle coordinate. In the
remaining classes 3 and 7 modulo eight, the even coordinate is forced.
Dividing that coordinate and the quadratic equation exposes an ordinary
cube condition in each class.
-/

namespace OMA.R_oeis_a273875_R1_H2_R1_H3_R1

/-- A representation with four times a cube in the quadratic constraint. -/
private def FourthWitness (m : ℕ) : Prop :=
  ∃ (w x y z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧
    w^2 + x^2 + y^2 + z^2 = (m : ℤ) ∧
    x*y + 2*y*z + 4*z*x = 4*(t : ℤ)^3

private abbrev Entry := ℤ × ℤ × ℤ × ℤ × ℕ

private def smallTable : Array Entry :=
  #[
    ⟨0, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0⟩, ⟨0, 1, 0, 1, 1⟩, ⟨1, 1, 0, 1, 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨1, 2, 0, 0, 0⟩, ⟨0, 2, (-1), 1, 1⟩, ⟨1, 2, (-1), 1, 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨0, 2, (-2), 1, 0⟩, ⟨1, 2, (-2), 1, 0⟩, ⟨3, 1, 0, 1, 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨1, 2, (-2), 2, 1⟩, ⟨0, 2, 1, 3, 2⟩, ⟨1, 2, 1, 3, 2⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨3, 2, 2, 0, 1⟩, ⟨3, 3, 0, 0, 0⟩, ⟨1, 1, (-4), (-1), 0⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨3, 2, (-2), 2, 1⟩, ⟨0, 2, (-3), 3, 0⟩, ⟨1, 2, (-3), 3, 0⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨3, 4, 0, 0, 0⟩, ⟨2, 2, (-3), 3, 0⟩, ⟨1, 3, 4, 1, 2⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨3, 2, 0, 4, 2⟩, ⟨2, 3, 4, 1, 2⟩, ⟨3, 2, (-3), 3, 0⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨4, 1, 4, 0, 1⟩, ⟨0, 3, (-4), 3, 0⟩, ⟨1, 3, (-4), 3, 0⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨1, 4, (-4), 2, 0⟩, ⟨2, 3, (-4), 3, 0⟩, ⟨1, 2, (-3), 5, 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨0, 3, (-4), 4, 1⟩, ⟨1, 3, (-4), 4, 1⟩, ⟨3, 3, (-4), 3, 0⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨2, 3, (-4), 4, 1⟩, ⟨1, 4, 2, 5, 3⟩, ⟨3, 2, (-3), 5, 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨2, 4, 2, 5, 3⟩, ⟨3, 3, (-4), 4, 1⟩, ⟨5, 3, 4, 1, 2⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨6, 1, 4, 0, 1⟩, ⟨0, 2, (-5), (-5), 0⟩, ⟨1, 2, (-5), (-5), 0⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨4, 3, (-4), 4, 1⟩, ⟨1, 4, (-5), 4, 1⟩, ⟨5, 3, (-4), 3, 0⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨2, 4, (-5), 4, 1⟩, ⟨1, 4, 6, 3, 3⟩, ⟨3, 2, (-5), (-5), 0⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨2, 4, 6, 3, 3⟩, ⟨3, 4, (-5), 4, 1⟩, ⟨7, 1, (-4), (-1), 0⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨1, 4, (-4), 6, 2⟩, ⟨4, 2, (-5), (-5), 0⟩, ⟨5, 6, (-3), 1, 0⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨4, 4, (-5), 4, 1⟩, ⟨1, 6, 6, (-1), 0⟩, ⟨1, 7, (-4), 3, 2⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨1, 6, (-2), 6, 3⟩, ⟨0, 2, (-5), (-7), 1⟩, ⟨5, 2, (-5), (-5), 0⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨0, 6, (-6), 3, 0⟩, ⟨5, 4, (-5), 4, 1⟩, ⟨3, 7, (-4), 3, 2⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨2, 6, (-6), 3, 0⟩, ⟨5, 4, 6, 3, 3⟩, ⟨1, 6, 7, (-1), 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨1, 4, (-6), 6, 0⟩, ⟨3, 6, (-6), 3, 0⟩, ⟨1, 1, 8, 5, 3⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨5, 4, (-4), 6, 2⟩, ⟨0, 6, (-3), 7, 3⟩, ⟨1, 6, (-3), 7, 3⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨3, 4, (-6), 6, 0⟩, ⟨5, 6, 6, (-1), 0⟩, ⟨5, 7, (-4), 3, 2⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨5, 6, (-2), 6, 3⟩, ⟨1, 4, (-6), 7, 1⟩, ⟨3, 6, (-3), 7, 3⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨2, 4, (-6), 7, 1⟩, ⟨5, 6, (-6), 3, 0⟩, ⟨5, 3, 8, 3, 3⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨6, 6, 6, (-1), 0⟩, ⟨3, 4, (-6), 7, 1⟩, ⟨5, 6, 7, (-1), 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨5, 4, (-6), 6, 0⟩, ⟨6, 2, (-5), (-7), 1⟩, ⟨7, 1, (-8), (-1), 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨6, 6, (-6), 3, 0⟩, ⟨3, 3, (-8), (-6), 0⟩, ⟨5, 6, (-3), 7, 3⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨7, 2, (-8), (-2), 0⟩, ⟨6, 6, 7, (-1), 1⟩, ⟨7, 7, (-4), 3, 2⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨7, 6, (-2), 6, 3⟩, ⟨5, 4, (-6), 7, 1⟩, ⟨7, 2, (-5), (-7), 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨1, 8, 0, 8, 4⟩, ⟨6, 6, (-3), 7, 3⟩, ⟨3, 3, (-8), (-7), 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨2, 4, 8, 7, 4⟩, ⟨3, 5, 8, 6, 4⟩, ⟨7, 6, 7, (-1), 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨6, 4, (-6), 7, 1⟩, ⟨0, 7, (-8), 5, 1⟩, ⟨1, 7, (-8), 5, 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨4, 5, 8, 6, 4⟩, ⟨2, 7, (-8), 5, 1⟩, ⟨7, 6, (-3), 7, 3⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨1, 8, (-8), 4, 0⟩, ⟨8, 3, 8, 3, 3⟩, ⟨3, 7, (-8), 5, 1⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨9, 4, (-4), 6, 2⟩, ⟨7, 4, (-6), 7, 1⟩, ⟨1, 10, (-1), 7, 4⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨5, 8, 0, 8, 4⟩, ⟨8, 1, 8, 5, 3⟩, ⟨9, 7, (-4), 3, 2⟩,
    ⟨0, 0, 0, 0, 0⟩, ⟨8, 8, (-5), 2, 1⟩, ⟨6, 3, (-8), (-7), 1⟩, ⟨7, 2, (-9), (-5), 2⟩,
    ⟨0, 0, 0, 0, 0⟩
  ]

private def validEntry (m : ℕ) (e : Entry) : Prop :=
  0 ≤ e.1 ∧ 0 < e.2.1 ∧
  e.1^2 + e.2.1^2 + e.2.2.1^2 + e.2.2.2.1^2 = (m : ℤ) ∧
  e.2.1*e.2.2.1 + 2*e.2.2.1*e.2.2.2.1 + 4*e.2.2.2.1*e.2.1 =
    4*(e.2.2.2.2 : ℤ)^3

private instance (m : ℕ) (e : Entry) : Decidable (validEntry m e) := by
  unfold validEntry
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem small_certificate :
    ∀ i : Fin 161, 0 < i.val → ¬ 4 ∣ i.val → validEntry i.val smallTable[i.val]! := by
  decide

private theorem small_witness {m : ℕ} (hm : 0 < m) (hfour : ¬ 4 ∣ m) (hb : m ≤ 160) :
    FourthWitness m := by
  let e := smallTable[m]!
  have h : validEntry m e := small_certificate ⟨m, by omega⟩ hm hfour
  exact ⟨e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2, h⟩

private theorem two_square_witness {m : ℕ} (hm : 0 < m)
    (h : ∃ a b : ℕ, m = a^2 + b^2) : FourthWitness m := by
  obtain ⟨a, b, he⟩ := h
  have build (w x : ℕ) (hx : 0 < x) (hfx : m = w^2+x^2) : FourthWitness m := by
    have hs : (m : ℤ) = (w : ℤ)^2 + (x : ℤ)^2 := by exact_mod_cast hfx
    refine ⟨w, x, 0, 0, 0, by positivity, by exact_mod_cast hx, ?_, by ring⟩
    simpa using hs.symm
  by_cases hb : 0 < b
  · exact build a b hb he
  · have hb0 : b = 0 := by omega
    subst b
    have ha : 0 < a := by
      by_contra! hle
      have ha0 : a = 0 := by omega
      simp [ha0] at he
      omega
    exact build 0 a ha (by simpa [add_comm] using he)

private theorem sixth_power_witness {m : ℕ}
    (h : ∃ w a b : ℕ, 0 < a ∧ m = w^2 + a^6 + b^6) : FourthWitness m := by
  obtain ⟨w, a, b, ha, he⟩ := h
  have heZ : (m : ℤ) = (w : ℤ)^2 + (a : ℤ)^6 + (b : ℤ)^6 := by exact_mod_cast he
  refine ⟨w, (a : ℤ)^3, 0, (b : ℤ)^3, a*b, by positivity, by positivity, ?_, ?_⟩
  · linear_combination -heZ
  · push_cast
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem forced_residues (w x y z : ZMod 8) :
    (x*y+2*y*z+4*z*x = 0 ∨ x*y+2*y*z+4*z*x = 4) →
    (w^2+x^2+y^2+z^2 = 3 →
      w.val % 2 = 1 ∧ x.val % 2 = 1 ∧ y.val % 4 = 0 ∧ z.val % 2 = 1) ∧
    (w^2+x^2+y^2+z^2 = 7 →
      w.val % 2 = 1 ∧ x.val % 4 = 2 ∧ y.val % 2 = 1 ∧ z.val % 2 = 1) := by
  decide +revert

private theorem cast_residue (a : ℤ) {k r : ℕ} (hk : k = 2 ∨ k = 4)
    (h : (a : ZMod 8).val % k = r) : a % (k : ℤ) = (r : ℤ) := by
  have hZ : ((a : ZMod 8).val : ℤ) % (k : ℤ) = (r : ℤ) := by exact_mod_cast h
  rw [ZMod.val_intCast] at hZ
  rcases hk with rfl | rfl <;> omega

private theorem witness_residues {m t : ℕ} {w x y z : ℤ}
    (hs : w^2+x^2+y^2+z^2 = (m : ℤ))
    (hq : x*y+2*y*z+4*z*x = 4*(t : ℤ)^3) :
    (m % 8 = 3 → w % 2 = 1 ∧ x % 2 = 1 ∧ y % 4 = 0 ∧ z % 2 = 1) ∧
    (m % 8 = 7 → w % 2 = 1 ∧ x % 4 = 2 ∧ y % 2 = 1 ∧ z % 2 = 1) := by
  have hsZ := congrArg (fun a : ℤ => (a : ZMod 8)) hs
  have hqZ := congrArg (fun a : ℤ => (a : ZMod 8)) hq
  push_cast at hsZ hqZ
  have hc (v : ZMod 8) : 4*v^3 = 0 ∨ 4*v^3 = 4 := by decide +revert
  have h := forced_residues (w : ZMod 8) (x : ZMod 8) (y : ZMod 8) (z : ZMod 8)
    (by rw [hqZ]; exact hc _)
  have hcNat (r : ℕ) (hr : r < 8) (he : m % 8 = r) : (m : ZMod 8) = (r : ZMod 8) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (he.trans (Nat.mod_eq_of_lt hr).symm)
  constructor
  · intro hm
    obtain ⟨hw, hx, hy, hz⟩ := h.1 (hsZ.trans (hcNat 3 (by decide) hm))
    exact ⟨cast_residue w (Or.inl rfl) hw, cast_residue x (Or.inl rfl) hx,
      cast_residue y (Or.inr rfl) hy, cast_residue z (Or.inl rfl) hz⟩
  · intro hm
    obtain ⟨hw, hx, hy, hz⟩ := h.2 (hsZ.trans (hcNat 7 (by decide) hm))
    exact ⟨cast_residue w (Or.inl rfl) hw, cast_residue x (Or.inr rfl) hx,
      cast_residue y (Or.inl rfl) hy, cast_residue z (Or.inl rfl) hz⟩

/-- The factor-four equation for the residue class 3, with `y = 4u`. -/
private def WitnessThree (m : ℕ) : Prop :=
  ∃ (w x u z : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < x ∧
    w % 2 = 1 ∧ x % 2 = 1 ∧ z % 2 = 1 ∧
    w^2 + x^2 + 16*u^2 + z^2 = (m : ℤ) ∧
    x*u + 2*u*z + z*x = (t : ℤ)^3

/-- The factor-four equation for the residue class 7, with `x = 2u` and `u+z = 2v`. -/
private def WitnessSeven (m : ℕ) : Prop :=
  ∃ (w u y z v : ℤ) (t : ℕ), 0 ≤ w ∧ 0 < u ∧
    w % 2 = 1 ∧ u % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧
    u+z = 2*v ∧ w^2 + 4*u^2 + y^2 + z^2 = (m : ℤ) ∧
    y*v + 2*z*u = (t : ℤ)^3

theorem witness_three_iff {m : ℕ} (hm : m % 8 = 3) : FourthWitness m ↔ WitnessThree m := by
  constructor
  · rintro ⟨w, x, y, z, t, hw, hx, hs, hq⟩
    obtain ⟨hwodd, hxodd, hy4, hzodd⟩ := (witness_residues hs hq).1 hm
    let u := y/4
    have hy : y = 4*u := by dsimp [u]; omega
    rw [hy] at hs hq
    refine ⟨w, x, u, z, t, hw, hx, hwodd, hxodd, hzodd, ?_, ?_⟩
    · linear_combination hs
    · apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
      linear_combination hq
  · rintro ⟨w, x, u, z, t, hw, hx, _, _, _, hs, hq⟩
    exact ⟨w, x, 4*u, z, t, hw, hx, by linear_combination hs, by linear_combination 4 * hq⟩

theorem witness_seven_iff {m : ℕ} (hm : m % 8 = 7) : FourthWitness m ↔ WitnessSeven m := by
  constructor
  · rintro ⟨w, x, y, z, t, hw, hx, hs, hq⟩
    obtain ⟨hwodd, hx4, hyodd, hzodd⟩ := (witness_residues hs hq).2 hm
    let u := x/2
    let v := (u+z)/2
    have hxu : x = 2*u := by dsimp [u]; omega
    have huodd : u % 2 = 1 := by omega
    have hv : u+z = 2*v := by dsimp [v]; omega
    rw [hxu] at hs hq
    refine ⟨w, u, y, z, v, t, hw, by omega, hwodd, huodd, hyodd, hzodd, hv, ?_, ?_⟩
    · linear_combination hs
    · apply mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by norm_num)
      linear_combination hq - 2*y*hv
  · rintro ⟨w, u, y, z, v, t, hw, hu, _, _, _, _, hv, hs, hq⟩
    refine ⟨w, 2*u, y, z, t, hw, by positivity, ?_, ?_⟩
    · linear_combination hs
    · linear_combination 4*hq + 2*y*hv

/-- The remaining inputs outside the residue class 3 modulo four. -/
def H1 : Prop := ∀ m : ℕ, 160 < m → ¬ 4 ∣ m → m % 4 ≠ 3 →
  (¬ ∃ a b : ℕ, m = a^2+b^2) →
  (¬ ∃ w a b : ℕ, 0 < a ∧ m = w^2+a^6+b^6) → FourthWitness m

/-- The remaining inputs congruent to 3 modulo eight. -/
def H2 : Prop := ∀ m : ℕ, 160 < m → m % 8 = 3 →
  (¬ ∃ w a b : ℕ, 0 < a ∧ m = w^2+a^6+b^6) → WitnessThree m

/-- The remaining inputs congruent to 7 modulo eight. -/
def H3 : Prop := ∀ m : ℕ, 160 < m → m % 8 = 7 →
  (¬ ∃ w a b : ℕ, 0 < a ∧ m = w^2+a^6+b^6) → WitnessSeven m

theorem main : H1 → H2 → H3 → OMA.R_oeis_a273875_R1_H2_R1.H3 := by
  intro hOne hThree hSeven m hm hfour
  change FourthWitness m
  by_cases hb : m ≤ 160
  · exact small_witness hm hfour hb
  by_cases hsq : ∃ a b : ℕ, m = a^2+b^2
  · exact two_square_witness hm hsq
  by_cases hsix : ∃ w a b : ℕ, 0 < a ∧ m = w^2+a^6+b^6
  · exact sixth_power_witness hsix
  by_cases hmod : m % 4 = 3
  · rcases (show m % 8 = 3 ∨ m % 8 = 7 by omega) with h3 | h7
    · exact (witness_three_iff h3).mpr (hThree m (by omega) h3 hsix)
    · exact (witness_seven_iff h7).mpr (hSeven m (by omega) h7 hsix)
  · exact hOne m (by omega) hfour hmod hsq hsix

end OMA.R_oeis_a273875_R1_H2_R1_H3_R1
