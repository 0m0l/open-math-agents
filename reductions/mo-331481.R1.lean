import OMAStatements.S_mo_331481

-- Credit: @bigdegenenergy

namespace OMA.R_mo_331481_R1

open CategoryTheory AlgebraicGeometry OMA.S_mo_331481

/-- The order formula from the Kummer sequence, before taking any limits. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (X : Scheme.{0}) (_ : X ⟶ Spec (CommRingCat.of K))
    (m : ℕ), 0 < m →
    letI : EssentiallySmall.{1} X.Etale := inferInstance
    letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
      Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
    let P : Type 1 := (unitsSheaf X).H 1
    let M : Type 1 := (Limits.kernel (m • 𝟙 (unitsSheaf X))).H 2
    Nat.card M = Nat.card (P ⧸ (m • AddMonoidHom.id P).range) *
      Nat.card (AddSubgroup.torsionBy (brauerCohomology X) (m : ℤ))

/-- Growth of the Picard quotient: the free Néron-Severi contribution. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of K)),
    Smooth f → IsIntegral X → IsProjectiveOver f →
    letI : EssentiallySmall.{1} X.Etale := inferInstance
    letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
      Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
    let P : Type 1 := (unitsSheaf X).H 1
    let a := fun m : ℕ => Nat.card (P ⧸ (m • AddMonoidHom.id P).range)
    ∃ d : ℕ, ∀ l : ℕ, l.Prime → l ≠ p → ∃ N : ℕ, ∀ n ≥ N,
      a (l ^ (n+1)) = l ^ d * a (l ^ n)

/-- The geometric comparison needed at finite coefficients μ_(ℓ^n).
The threshold may vary with ℓ; only the eventual exponent is shared. -/
def H3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K]
    [FiniteDimensional ℚ_[p] K] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of K)),
    Smooth f → IsIntegral X → IsProjectiveOver f →
    letI : EssentiallySmall.{1} X.Etale := inferInstance
    letI : IsGrothendieckAbelian.{1} (Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) :=
      Sheaf.isGrothendieckAbelian_of_essentiallySmall X.smallEtaleTopology AddCommGrpCat.{1}
    let b := fun m : ℕ => Nat.card ((Limits.kernel (m • 𝟙 (unitsSheaf X))).H 2 : Type 1)
    ∃ e : ℕ, ∀ l : ℕ, l.Prime → l ≠ p → ∃ N : ℕ, ∀ n ≥ N,
      0 < b (l ^ n) ∧ b (l ^ (n+1)) = l ^ e * b (l ^ n)

/-- A purely group-theoretic reconstruction from the successive torsion orders. -/
def H4 : Prop :=
  ∀ (A : Type 1) [AddCommGroup A] (l r : ℕ), l.Prime →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Nat.card (AddSubgroup.torsionBy A ((l : ℤ)^n)) ∧
      Nat.card (AddSubgroup.torsionBy A ((l : ℤ)^(n+1))) =
        l ^ r * Nat.card (AddSubgroup.torsionBy A ((l : ℤ)^n))) → HasCorank A l r

lemma cancel_growth {l d e a x y : ℕ} (hl : l.Prime) (hp : 0 < a*x)
    (hxy : x ≤ y) (h : l^d * a * y = l^e * (a*x)) :
    0 < x ∧ y = l^(e-d) * x := by
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hp)
  have hx : 0 < x := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hp)
  have hle : l^d ≤ l^e := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [← h, ← mul_assoc]
    exact Nat.mul_le_mul_left _ hxy
  have hde : d ≤ e := (pow_le_pow_iff_right₀ hl.one_lt).mp hle
  refine ⟨hx, Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (pow_pos hl.pos d) ha) ?_⟩
  rw [h]
  calc
    _ = (l^d * l^(e-d)) * (a*x) := by rw [← pow_add, Nat.add_sub_of_le hde]
    _ = _ := by ring

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_331481.main := by
  intro kum pic coeff group p hp K hK alg dim X f hs hi hj
  obtain ⟨d, hd⟩ := pic p K X f hs hi hj
  obtain ⟨e, he⟩ := coeff p K X f hs hi hj
  refine ⟨e-d, fun l hl hne => group _ l _ hl ?_⟩
  obtain ⟨N,hN⟩ := hd l hl hne
  obtain ⟨M,hM⟩ := he l hl hne
  refine ⟨max N M, fun n hn => ?_⟩
  obtain ⟨hpos,heq⟩ := hM n (le_trans (le_max_right _ _) hn)
  have hdq := hN n (le_trans (le_max_left _ _) hn)
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have k (i : ℕ) := kum K X f (l^i) (pow_pos hl.pos i)
  dsimp only at hpos heq hdq k
  rw [k n, Nat.cast_pow] at hpos
  rw [k (n+1), k n, hdq, Nat.cast_pow, Nat.cast_pow] at heq
  apply cancel_growth hl hpos _ heq
  have hf : Finite (AddSubgroup.torsionBy (brauerCohomology X) ((l : ℤ)^(n+1))) := by
    apply Nat.finite_of_card_ne_zero
    intro hz
    rw [hz, mul_zero] at heq
    exact (Nat.mul_pos (pow_pos hl.pos e) hpos).ne heq
  have inc : AddSubgroup.torsionBy (brauerCohomology X) ((l : ℤ)^n) ≤
      AddSubgroup.torsionBy (brauerCohomology X) ((l : ℤ)^(n+1)) := by
    intro x hx
    change (l : ℤ)^n • x = 0 at hx
    change (l : ℤ)^(n+1) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  exact Nat.card_le_card_of_injective (Set.inclusion inc) (Set.inclusion_injective inc)

end OMA.R_mo_331481_R1
