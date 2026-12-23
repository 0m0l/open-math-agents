import Mathlib

/-!
# Idele class group of Q: decomposition into R_+^* x prod_p Z_p^* and quotients

Source: https://mathoverflow.net/questions/100977 (comments by @Dror and @Felipe clarifying the
exact structure of `Q^* \ I_Q`, its connected component `R_+^* x 1`, and the double quotients
by `prod_p Z_p^*` and `D_Q x prod_p Z_p^*`)
Credit: @yhay81

Claim: For the rational field `Q`, there is a group isomorphism
`Q^* \ I_Q ≅ R_+^* × ∏_p Z_p^*`, where the connected component of `1` is `R_+^* × 1`
(`R_+^*` is connected and `∏_p Z_p^*` is totally disconnected). Consequently:
- dividing only by `∏_p Z_p^*` gives `Q^* \ I_Q / ∏_p Z_p^* ≅ R_+^*`, which is nontrivial;
- dividing only by `D_Q = R_+^* × 1` gives `Q^* \ I_Q / D_Q ≅ ∏_p Z_p^*`;
- dividing by `D_Q × ∏_p Z_p^*` gives the trivial group (class number 1 of `Q`).

Conventions:
- `FiniteIdele` is the subgroup of `∏_{p prime} Q_p^*` consisting of tuples whose `p`-adic
  valuation vanishes for all but finitely many primes `p`.
- `IdeleQ := ℝˣ × FiniteIdele` is the idele group of `ℚ`.
- `diagQ : ℚˣ →* IdeleQ` is the diagonal embedding of principal ideles.
- `PosReal : Subgroup ℝˣ` is the subgroup `ℝ₊^*` of positive real units.
- `Dinf : Subgroup IdeleQ` is `ℝ₊^* × 1`, and `Ufin : Subgroup IdeleQ` is `1 × ∏_p ℤ_p^*`
  (characterized by `v_p(u_p) = 0` for all primes `p`).
- All quotients are algebraic group isomorphisms (`≃*`); the connected/totally disconnected
  properties are stated for the two factors `PosReal` and `∀ p : Nat.Primes, (ℤ_[p.1])ˣ`
  with their standard subspace/product topologies.

Not stated here: Artin reciprocity identifying `∏_p ℤ_p^* ≅ Gal(ℚ^ab / ℚ)`, the adelic
topology on `I_ℚ` itself, and the general number-field class group / ray class group theorems.
-/

namespace OMA.S_mo_100977

instance instFactPrimePrimes (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- The group of finite ideles of `ℚ`: tuples in `∏_p ℚ_p^*` with `v_p(u_p) = 0` for almost all `p`. -/
def FiniteIdele : Subgroup (∀ p : Nat.Primes, (ℚ_[p.1])ˣ) where
  carrier := {u | {p : Nat.Primes | (u p : ℚ_[p.1]).valuation ≠ 0}.Finite}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    refine (ha.union hb).subset fun p hne => ?_
    change ((a p : ℚ_[p.1]) * (b p : ℚ_[p.1])).valuation ≠ 0 at hne
    rw [Padic.valuation_mul (a p).ne_zero (b p).ne_zero] at hne
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hne (by rw [h.1, h.2, add_zero])
  inv_mem' := fun {a} ha => by
    refine ha.subset fun p hne => ?_
    change ((a p)⁻¹ : (ℚ_[p.1])ˣ).val.valuation ≠ 0 at hne
    rw [Units.val_inv_eq_inv_val] at hne
    intro h0
    have hmul : ((a p : ℚ_[p.1]) * (a p : ℚ_[p.1])⁻¹).valuation = 0 := by simp
    rw [Padic.valuation_mul (a p).ne_zero (inv_ne_zero (a p).ne_zero), h0, zero_add] at hmul
    exact hne hmul

/-- The idele group `I_ℚ = ℝˣ × I_{ℚ,f}`. -/
abbrev IdeleQ : Type := ℝˣ × FiniteIdele

/-- The positive real units `ℝ₊^*` as a subgroup of `ℝˣ`. -/
def PosReal : Subgroup ℝˣ where
  carrier := {x | (0 : ℝ) < (x : ℝ)}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => by
    change (0 : ℝ) < ((a : ℝ) * (b : ℝ))
    exact mul_pos ha hb
  inv_mem' := fun {x} ha => by
    change (0 : ℝ) < ((x⁻¹ : ℝˣ) : ℝ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha

/-- The connected archimedean factor `D_ℚ = ℝ₊^* × 1 ≤ I_ℚ`. -/
def Dinf : Subgroup IdeleQ where
  carrier := {z | (0 : ℝ) < (z.1 : ℝ) ∧ z.2 = 1}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => ⟨by
    change (0 : ℝ) < ((a.1 : ℝ) * (b.1 : ℝ))
    exact mul_pos ha.1 hb.1, by simp [ha.2, hb.2]⟩
  inv_mem' := fun {z} ha => ⟨by
    change (0 : ℝ) < ((z.1⁻¹ : ℝˣ) : ℝ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr ha.1, by simp [ha.2]⟩

/-- The maximal compact finite subgroup `U_f = 1 × ∏_p ℤ_p^* ≤ I_ℚ`. -/
def Ufin : Subgroup IdeleQ where
  carrier := {z | z.1 = 1 ∧ ∀ p : Nat.Primes, (z.2.1 p : ℚ_[p.1]).valuation = 0}
  one_mem' := by simp
  mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], fun p => by
    change ((a.2.1 p : ℚ_[p.1]) * (b.2.1 p : ℚ_[p.1])).valuation = 0
    rw [Padic.valuation_mul (a.2.1 p).ne_zero (b.2.1 p).ne_zero, ha.2 p, hb.2 p, add_zero]⟩
  inv_mem' := fun {a} ha => ⟨by simp [ha.1], fun p => by
    change ((a.2.1 p)⁻¹ : (ℚ_[p.1])ˣ).val.valuation = 0
    rw [Units.val_inv_eq_inv_val]
    have hmul : ((a.2.1 p : ℚ_[p.1]) * (a.2.1 p : ℚ_[p.1])⁻¹).valuation = 0 := by simp
    rw [Padic.valuation_mul (a.2.1 p).ne_zero (inv_ne_zero (a.2.1 p).ne_zero), ha.2 p, zero_add] at hmul
    exact hmul⟩

/-- The diagonal embedding `ℚˣ →* I_ℚ` of principal ideles. -/
noncomputable def diagQ : ℚˣ →* IdeleQ where
  toFun q :=
    (Units.map (Rat.castHom ℝ).toMonoidHom q,
      ⟨fun p => Units.map (Rat.castHom ℚ_[p.1]).toMonoidHom q, by
        have hfin : (Subtype.val ⁻¹' ((q.val.num.natAbs * q.val.den).primeFactors : Set ℕ) : Set Nat.Primes).Finite :=
          (Finset.finite_toSet _).preimage Subtype.val_injective.injOn
        refine hfin.subset fun p hne => ?_
        change (q.val : ℚ_[p.1]).valuation ≠ 0 at hne
        show p.1 ∈ (q.val.num.natAbs * q.val.den).primeFactors
        rw [Nat.mem_primeFactors]
        refine ⟨p.2, ?_, mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr q.ne_zero)) q.val.den_ne_zero⟩
        by_contra hndvd
        have h1 : ¬ p.1 ∣ q.val.num.natAbs := fun h => hndvd (dvd_mul_of_dvd_left h _)
        have h2 : ¬ p.1 ∣ q.val.den := fun h => hndvd (dvd_mul_of_dvd_right h _)
        have hval : (q.val : ℚ_[p.1]).valuation = 0 := by
          rw [Padic.valuation_ratCast]
          have hvn : padicValInt p.1 q.val.num = 0 :=
            padicValInt.eq_zero_of_not_dvd (fun hd => h1 (Int.natCast_dvd.mp hd))
          have hvd : padicValNat p.1 q.val.den = 0 :=
            padicValNat.eq_zero_of_not_dvd h2
          simp [padicValRat, hvn, hvd]
        exact hne hval⟩)
  map_one' := by
    apply Prod.ext
    · simp
    · apply Subtype.ext; ext p; simp
  map_mul' a b := by
    apply Prod.ext
    · simp
    · apply Subtype.ext; ext p; simp

/-- The profinite unit group `∏_p ℤ_p^*`. -/
abbrev ProfiniteUnits : Type := ∀ p : Nat.Primes, (ℤ_[p.1])ˣ

theorem main :
    Nonempty ((IdeleQ ⧸ diagQ.range) ≃* PosReal × ProfiniteUnits) ∧
    Nonempty ((IdeleQ ⧸ (diagQ.range ⊔ Ufin)) ≃* PosReal) ∧
    Nontrivial (IdeleQ ⧸ (diagQ.range ⊔ Ufin)) ∧
    Nonempty ((IdeleQ ⧸ (diagQ.range ⊔ Dinf)) ≃* ProfiniteUnits) ∧
    Subsingleton (IdeleQ ⧸ (diagQ.range ⊔ (Dinf ⊔ Ufin))) ∧
    ConnectedSpace PosReal ∧
    TotallyDisconnectedSpace ProfiniteUnits := by
  sorry

end OMA.S_mo_100977
