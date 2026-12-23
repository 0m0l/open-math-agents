import OMAStatements.S_mo_405856
import Mathlib
-- Credit: @pankajarm

namespace OMA.X405

open OMA.S_mo_405856

section Act

variable {F : Type} [Field F]

def act (u : Fˣ) (E : ShortWeierstrass F) : ShortWeierstrass F :=
  ⟨((u : F) ^ 4 * E.1.1, (u : F) ^ 6 * E.1.2), by
    have h := E.2
    have hu : (u : F) ≠ 0 := u.ne_zero
    intro h0
    apply h
    have : (u : F) ^ 12 * (4 * E.1.1 ^ 3 + 27 * E.1.2 ^ 2) = 0 := by
      linear_combination h0
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 (pow_ne_zero _ hu)
    · exact h1⟩

instance swMulAction : MulAction Fˣ (ShortWeierstrass F) where
  smul := act
  one_smul E := by
    apply Subtype.ext
    show (((1 : Fˣ) : F) ^ 4 * E.1.1, ((1 : Fˣ) : F) ^ 6 * E.1.2) = E.1
    simp
  mul_smul u v E := by
    apply Subtype.ext
    show (((u * v : Fˣ) : F) ^ 4 * E.1.1, ((u * v : Fˣ) : F) ^ 6 * E.1.2) =
      ((u : F) ^ 4 * ((v : F) ^ 4 * E.1.1), (u : F) ^ 6 * ((v : F) ^ 6 * E.1.2))
    simp only [Units.val_mul, mul_pow, mul_assoc]

theorem smul_val (u : Fˣ) (E : ShortWeierstrass F) :
    (u • E).1 = ((u : F) ^ 4 * E.1.1, (u : F) ^ 6 * E.1.2) := rfl

theorem smul_eq_iff (u : Fˣ) (E : ShortWeierstrass F) :
    u • E = E ↔ (u : F) ^ 4 * E.1.1 = E.1.1 ∧ (u : F) ^ 6 * E.1.2 = E.1.2 := by
  constructor
  · intro h
    have := congrArg Subtype.val h
    rw [smul_val] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rintro ⟨h1, h2⟩
    apply Subtype.ext
    rw [smul_val, h1, h2]

theorem iso_iff (E₁ E₂ : ShortWeierstrass F) :
    (ellipticIsoSetoid F) E₁ E₂ ↔ (MulAction.orbitRel Fˣ (ShortWeierstrass F)) E₁ E₂ := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · intro h
    obtain ⟨u, hA, hB⟩ := (ellipticIsoSetoid F).symm h
    refine ⟨u, Subtype.ext ?_⟩
    rw [smul_val, ← hA, ← hB]
  · rintro ⟨u, hu⟩
    apply (ellipticIsoSetoid F).symm
    refine ⟨u, ?_, ?_⟩
    · rw [← hu]; rfl
    · rw [← hu]; rfl

def modEquiv : EllipticModuli F ≃ Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F)) :=
  Quotient.congr (Equiv.refl _) iso_iff

end Act

section Count

variable {F : Type} [Field F] [Fintype F]

open Classical in
noncomputable def singEquiv (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    F ≃ {p : F × F // 4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0} where
  toFun t := ⟨(-3 * t ^ 2, 2 * t ^ 3), by ring⟩
  invFun p := if p.1.1 = 0 then 0 else -3 * p.1.2 / (2 * p.1.1)
  left_inv t := by
    by_cases ht : t = 0
    · subst ht; simp
    · have : -3 * t ^ 2 ≠ 0 := by
        apply mul_ne_zero (neg_ne_zero.2 h3) (pow_ne_zero _ ht)
      simp only [this, if_false]
      field_simp
  right_inv p := by
    obtain ⟨⟨A, B⟩, h⟩ := p
    simp only at h
    apply Subtype.ext
    by_cases hA : A = 0
    · subst hA
      have hB : B = 0 := by
        have : (27 : F) * B ^ 2 = 0 := by linear_combination h
        have h27 : (27 : F) ≠ 0 := by
          have : (27 : F) = 3 ^ 3 := by norm_num
          rw [this]; exact pow_ne_zero _ h3
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ((mul_eq_zero.1 this).resolve_left h27)
      subst hB
      simp
    · simp only [hA, if_false]
      ext
      · show -3 * (-3 * B / (2 * A)) ^ 2 = A
        field_simp
        linear_combination (-1 : F) * h
      · show 2 * (-3 * B / (2 * A)) ^ 3 = B
        field_simp
        linear_combination (-B) * h

theorem card_sw (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    Nat.card (ShortWeierstrass F) = Fintype.card F ^ 2 - Fintype.card F := by
  classical
  have e1 : Nat.card (ShortWeierstrass F) =
      Fintype.card {p : F × F // ¬ (4 * p.1 ^ 3 + 27 * p.2 ^ 2 = 0)} := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [e1, Fintype.card_subtype_compl, Fintype.card_prod, ← Fintype.card_congr (singEquiv h2 h3),
    sq]

theorem card_ne_zero_sub : Nat.card {a : F // a ≠ 0} = Fintype.card F - 1 := by
  classical
  rw [← Nat.card_congr unitsEquivNeZero, Nat.card_eq_fintype_card, Fintype.card_units]

theorem units_pow_iff (u : Fˣ) (k : ℕ) : u ^ k = 1 ↔ (u : F) ^ k = 1 := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]

theorem fix_all (u : Fˣ) (h4 : (u : F) ^ 4 = 1) (h6 : (u : F) ^ 6 = 1) (h2 : (2 : F) ≠ 0)
    (h3 : (3 : F) ≠ 0) :
    Nat.card {E : ShortWeierstrass F // u • E = E} = Fintype.card F ^ 2 - Fintype.card F := by
  rw [← card_sw h2 h3]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun E => (smul_eq_iff u E).2 (by simp [h4, h6]))

theorem fix_A (u : Fˣ) (h4 : (u : F) ^ 4 = 1) (h6 : (u : F) ^ 6 ≠ 1) (h2 : (2 : F) ≠ 0) :
    Nat.card {E : ShortWeierstrass F // u • E = E} = Fintype.card F - 1 := by
  rw [← card_ne_zero_sub]
  have hB : ∀ E : ShortWeierstrass F, u • E = E → E.1.2 = 0 := by
    intro E hE
    have := ((smul_eq_iff u E).1 hE).2
    have : ((u : F) ^ 6 - 1) * E.1.2 = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h6)
  have h4' : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  refine Nat.card_congr
    { toFun := fun E => ⟨E.1.1.1, fun h0 => E.1.2 (by rw [hB E.1 E.2, h0]; ring)⟩
      invFun := fun a => ⟨⟨(a.1, 0), by
          show 4 * a.1 ^ 3 + 27 * 0 ^ 2 ≠ 0
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
          exact mul_ne_zero h4' (pow_ne_zero _ a.2)⟩,
        (smul_eq_iff u _).2 ⟨by show (u : F) ^ 4 * a.1 = a.1; rw [h4, one_mul],
          by show (u : F) ^ 6 * 0 = 0; rw [mul_zero]⟩⟩
      left_inv := fun E => by
        apply Subtype.ext; apply Subtype.ext
        exact Prod.ext rfl (hB E.1 E.2).symm
      right_inv := fun a => rfl }

theorem fix_B (u : Fˣ) (h4 : (u : F) ^ 4 ≠ 1) (h6 : (u : F) ^ 6 = 1) (h3 : (3 : F) ≠ 0) :
    Nat.card {E : ShortWeierstrass F // u • E = E} = Fintype.card F - 1 := by
  rw [← card_ne_zero_sub]
  have hA : ∀ E : ShortWeierstrass F, u • E = E → E.1.1 = 0 := by
    intro E hE
    have := ((smul_eq_iff u E).1 hE).1
    have : ((u : F) ^ 4 - 1) * E.1.1 = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h4)
  have h27 : (27 : F) ≠ 0 := by
    have : (27 : F) = 3 ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero _ h3
  refine Nat.card_congr
    { toFun := fun E => ⟨E.1.1.2, fun h0 => E.1.2 (by rw [hA E.1 E.2, h0]; ring)⟩
      invFun := fun b => ⟨⟨(0, b.1), by
          show 4 * 0 ^ 3 + 27 * b.1 ^ 2 ≠ 0
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
          exact mul_ne_zero h27 (pow_ne_zero _ b.2)⟩,
        (smul_eq_iff u _).2 ⟨by show (u : F) ^ 4 * 0 = 0; rw [mul_zero],
          by show (u : F) ^ 6 * b.1 = b.1; rw [h6, one_mul]⟩⟩
      left_inv := fun E => by
        apply Subtype.ext; apply Subtype.ext
        exact Prod.ext (hA E.1 E.2).symm rfl
      right_inv := fun a => rfl }

theorem fix_none (u : Fˣ) (h4 : (u : F) ^ 4 ≠ 1) (h6 : (u : F) ^ 6 ≠ 1) :
    Nat.card {E : ShortWeierstrass F // u • E = E} = 0 := by
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨E, hE⟩
  obtain ⟨h1, h2⟩ := (smul_eq_iff u E).1 hE
  have hA : E.1.1 = 0 := by
    have : ((u : F) ^ 4 - 1) * E.1.1 = 0 := by linear_combination h1
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h4)
  have hB : E.1.2 = 0 := by
    have : ((u : F) ^ 6 - 1) * E.1.2 = 0 := by linear_combination h2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 h6)
  apply E.2
  rw [hA, hB]; ring

theorem odd_card (h2 : (2 : F) ≠ 0) : Fintype.card F % 2 = 1 := by
  have hc : ringChar F ≠ 2 := by
    intro h
    apply h2
    have := ringChar.Nat.cast_ringChar (R := F)
    rw [h] at this
    exact_mod_cast this
  have := FiniteField.even_card_iff_char_two (F := F)
  omega

theorem card_roots [DecidableEq F] (k : ℕ) :
    (Finset.univ.filter (fun u : Fˣ => u ^ k = 1)).card = Nat.gcd (Fintype.card F - 1) k := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Fintype.card_units,
    ← Nat.card_eq_fintype_card (α := Fˣ), ← IsCyclic.card_powMonoidHom_ker]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun u => by rw [MonoidHom.mem_ker, powMonoidHom_apply]

end Count

section Main

variable {F : Type} [Field F] [Fintype F]

instance swFinite : Finite (ShortWeierstrass F) := Subtype.finite

theorem fixcard_int (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (g : Fˣ) [Decidable (g ^ 2 = 1)]
    [Decidable (g ^ 4 = 1)] [Decidable (g ^ 6 = 1)] :
    (Nat.card {E : ShortWeierstrass F // g • E = E} : ℤ) =
      ((Fintype.card F : ℤ) - 1) * ((if g ^ 4 = 1 then 1 else 0) + (if g ^ 6 = 1 then 1 else 0)) +
        ((Fintype.card F : ℤ) - 1) * ((Fintype.card F : ℤ) - 2) *
          (if g ^ 2 = 1 then 1 else 0) := by
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  by_cases g2 : g ^ 2 = 1
  · have g4 : g ^ 4 = 1 := by rw [show 4 = 2 * 2 by rfl, pow_mul, g2, one_pow]
    have g6 : g ^ 6 = 1 := by rw [show 6 = 2 * 3 by rfl, pow_mul, g2, one_pow]
    rw [fix_all g ((units_pow_iff g 4).1 g4) ((units_pow_iff g 6).1 g6) h2 h3]
    simp only [g2, g4, g6, if_true]
    rw [Nat.cast_sub (Nat.le_self_pow (by norm_num) _)]
    push_cast; ring
  · by_cases g4 : g ^ 4 = 1
    · have g6 : ¬ g ^ 6 = 1 := by
        intro g6
        apply g2
        have : g ^ 6 = g ^ 4 * g ^ 2 := by rw [← pow_add]
        rw [g6, g4, one_mul] at this
        exact this.symm
      rw [fix_A g ((units_pow_iff g 4).1 g4) (fun h => g6 ((units_pow_iff g 6).2 h)) h2]
      simp only [g2, g4, g6, if_true, if_false]
      rw [Nat.cast_sub hq]; push_cast; ring
    · by_cases g6 : g ^ 6 = 1
      · rw [fix_B g (fun h => g4 ((units_pow_iff g 4).2 h)) ((units_pow_iff g 6).1 g6) h3]
        simp only [g2, g4, g6, if_true, if_false]
        rw [Nat.cast_sub hq]; push_cast; ring
      · rw [fix_none g (fun h => g4 ((units_pow_iff g 4).2 h)) (fun h => g6 ((units_pow_iff g 6).2 h))]
        simp only [g2, g4, g6, if_false]
        ring

theorem count (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ellipticModuliCard F =
      2 * Fintype.card F - 4 + Nat.gcd 4 (Fintype.card F - 1) + Nat.gcd 6 (Fintype.card F - 1) := by
  classical
  haveI : Fintype (ShortWeierstrass F) := Fintype.ofFinite _
  haveI : Fintype (Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F))) := Fintype.ofFinite _
  have hB := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group Fˣ (ShortWeierstrass F)
  have hfix : ∀ g : Fˣ, Fintype.card (MulAction.fixedBy (ShortWeierstrass F) g) =
      Nat.card {E : ShortWeierstrass F // g • E = E} := by
    intro g
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun E => MulAction.mem_fixedBy)
  simp only [hfix] at hB
  have hBz := congrArg (fun n : ℕ => (n : ℤ)) hB
  simp only [Nat.cast_sum, Nat.cast_mul] at hBz
  simp only [fixcard_int h2 h3] at hBz
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_boole, Finset.sum_boole, Finset.sum_boole, card_roots, card_roots, card_roots,
    Fintype.card_units] at hBz
  have hodd := odd_card h2
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hg2 : Nat.gcd (Fintype.card F - 1) 2 = 2 := Nat.gcd_eq_right (by omega)
  rw [hg2] at hBz
  have hM : ellipticModuliCard F = Fintype.card (Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F))) := by
    rw [ellipticModuliCard, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr modEquiv
  rw [hM, Nat.gcd_comm 4, Nat.gcd_comm 6]
  set N := Fintype.card (Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F)))
  set q := Fintype.card F
  set a := Nat.gcd (q - 1) 4
  set b := Nat.gcd (q - 1) 6
  rw [Nat.cast_sub (by omega)] at hBz
  push_cast at hBz
  have hq1 : ((q : ℤ) - 1) ≠ 0 := by
    have : (2 : ℤ) ≤ q := by exact_mod_cast hq2
    linarith
  have key : (N : ℤ) = a + b + 2 * q - 4 := by
    apply mul_right_cancel₀ hq1
    linear_combination -hBz
  omega

theorem mass (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) [Fintype (EllipticModuli F)] :
    ∑ C : EllipticModuli F, (1 : ℚ) / (ellipticClassAutCard F C : ℚ) = (Fintype.card F : ℚ) := by
  classical
  haveI : Fintype (ShortWeierstrass F) := Fintype.ofFinite _
  haveI : Fintype (Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F))) := Fintype.ofFinite _
  have hcf := MulAction.card_eq_sum_card_group_div_card_stabilizer Fˣ (ShortWeierstrass F)
  have key : ∀ ω : Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F)),
      ellipticClassAutCard F (modEquiv.symm ω) =
        Fintype.card (MulAction.stabilizer Fˣ ω.out) := by
    intro ω
    have h1 : modEquiv.symm ω = Quotient.mk (ellipticIsoSetoid F) ω.out := by
      conv_lhs => rw [← Quotient.out_eq ω]
      rfl
    rw [h1, ← Nat.card_eq_fintype_card]
    show ellipticAutCard F ω.out = _
    exact Nat.card_congr (Equiv.subtypeEquivRight fun u =>
      (MulAction.mem_stabilizer_iff.trans (smul_eq_iff u ω.out)).symm)
  rw [← Equiv.sum_comp modEquiv.symm]
  simp only [key]
  have hG : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hdvd : ∀ ω : Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F)),
      Fintype.card (MulAction.stabilizer Fˣ ω.out) ∣ Fintype.card Fˣ := by
    intro ω
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact Subgroup.card_subgroup_dvd_card _
  have hpos : ∀ ω : Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F)),
      (Fintype.card (MulAction.stabilizer Fˣ ω.out) : ℚ) ≠ 0 := by
    intro ω
    exact_mod_cast Fintype.card_ne_zero
  have hcfq := congrArg (fun n : ℕ => (n : ℚ)) hcf
  simp only [Nat.cast_sum] at hcfq
  rw [Finset.sum_congr rfl (fun ω _ => Nat.cast_div (hdvd ω) (hpos ω))] at hcfq
  have hS : Fintype.card (ShortWeierstrass F) = Fintype.card F ^ 2 - Fintype.card F := by
    rw [← Nat.card_eq_fintype_card]; exact card_sw h2 h3
  rw [hS, hG, Nat.cast_sub (Nat.le_self_pow (by norm_num) _), Nat.cast_sub (by omega)] at hcfq
  push_cast at hcfq
  have hq1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ Fintype.card F := by exact_mod_cast hq2
    linarith
  have e : ∑ ω : Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F)),
      ((Fintype.card F : ℚ) - 1) / (Fintype.card (MulAction.stabilizer Fˣ ω.out) : ℚ) =
      ((Fintype.card F : ℚ) - 1) * ∑ ω : Quotient (MulAction.orbitRel Fˣ (ShortWeierstrass F)),
        1 / (Fintype.card (MulAction.stabilizer Fˣ ω.out) : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [mul_one_div]
  rw [e] at hcfq
  apply mul_left_cancel₀ hq1
  linear_combination -hcfq

end Main

end OMA.X405

namespace OMA.X405

open OMA.S_mo_405856

theorem char_ne {F : Type} [Field F] [Fintype F] (k : ℕ) (hk : k.Prime)
    (hkq : ¬ k ∣ Fintype.card F) : (k : F) ≠ 0 := by
  intro h
  have h1 : ringChar F ∣ k := ringChar.dvd h
  have h2 : ringChar F ∣ Fintype.card F := ringChar.dvd (FiniteField.cast_card_eq_zero F)
  have h3 : ringChar F ≠ 1 := CharP.ringChar_ne_one
  rcases (Nat.dvd_prime hk).1 h1 with h4 | h4
  · exact h3 h4
  · exact hkq (h4 ▸ h2)

theorem ex_card {F : Type} [Field F] [Fintype F] (n : ℕ) (hn : Fintype.card F = n)
    (h2n : ¬ 2 ∣ n) (h3n : ¬ 3 ∣ n) :
    ellipticModuliCard F = 2 * n - 4 + Nat.gcd 4 (n - 1) + Nat.gcd 6 (n - 1) := by
  have h2 : (2 : F) ≠ 0 := by
    have := char_ne (F := F) 2 Nat.prime_two (by rw [hn]; exact h2n)
    exact_mod_cast this
  have h3 : (3 : F) ≠ 0 := by
    have := char_ne (F := F) 3 Nat.prime_three (by rw [hn]; exact h3n)
    exact_mod_cast this
  rw [count h2 h3, hn]

end OMA.X405

open OMA.S_mo_405856 OMA.X405 in
theorem OMA.solution : type_of% @OMA.S_mo_405856.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ _ h2 h3
    exact count h2 h3
  · intro F _ _ h2 h3
    have hc := count h2 h3
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    rw [hc, Nat.gcd_rec 4, Nat.gcd_rec 6]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [show (Fintype.card F - 1) % 4 = 0 by omega, show (Fintype.card F - 1) % 6 = 0 by omega]
      norm_num; omega
    · rw [show (Fintype.card F - 1) % 4 = 0 by omega, show (Fintype.card F - 1) % 6 = 4 by omega]
      norm_num; omega
    · rw [show (Fintype.card F - 1) % 4 = 2 by omega, show (Fintype.card F - 1) % 6 = 0 by omega]
      norm_num; omega
    · rw [show (Fintype.card F - 1) % 4 = 2 by omega, show (Fintype.card F - 1) % 6 = 4 by omega]
      norm_num; omega
  · intro F _ _ _ h2 h3
    exact mass h2 h3
  · intro F _ _
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [ex_card 5 h (by norm_num) (by norm_num)]; norm_num
    · rw [ex_card 7 h (by norm_num) (by norm_num)]; norm_num
    · rw [ex_card 11 h (by norm_num) (by norm_num)]; norm_num
    · rw [ex_card 13 h (by norm_num) (by norm_num)]; norm_num
