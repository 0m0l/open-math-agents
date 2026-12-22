import OMAStatements.S_mo_328391

namespace MO328391Character
open CategoryTheory CategoryTheory.MonoidalCategory

abbrev G := alternatingGroup (Fin 4)

/-- The action on the four vertices, with the constant summand removed. -/
def chi (g : G) : ℤ :=
  ((Finset.univ.filter (fun i : Fin 4 => g.val i = i)).card : ℤ) - 1

/-- The integral matrix on the basis e₀-e₃, e₁-e₃, e₂-e₃. -/
def mat (g : G) : Matrix (Fin 3) (Fin 3) ℤ := fun i j =>
  (if g.val j.castSucc = i.castSucc then 1 else 0) -
    (if g.val 3 = i.castSucc then 1 else 0)



set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem card_group : Nat.card G = 12 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem trace_mat : ∀ g : G, (mat g).trace = chi g := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem sum_square : (∑ g : G, chi g * chi g⁻¹) = 12 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem sum_cube : (∑ g : G, chi g * chi g * chi g⁻¹) = 24 := by decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private def intRep : G →* Matrix (Fin 3) (Fin 3) ℤ where
  toFun := mat
  map_one' := by decide +kernel
  map_mul' := by decide +kernel

/-- Complexification of the integral action in the difference basis. -/
noncomputable def rho : Representation ℂ G (Fin 3 → ℂ) :=
  Matrix.toLinAlgEquiv'.toMonoidHom.comp
    ((Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp intRep)

noncomputable def tetra : FDRep ℂ G := FDRep.of rho

theorem character (g : G) : tetra.character g = (chi g : ℂ) := by
  change LinearMap.trace ℂ (Fin 3 → ℂ)
    (((Int.castRingHom ℂ).mapMatrix (mat g)).toLin') = (chi g : ℂ)
  rw [Matrix.trace_toLin'_eq, ← trace_mat]
  simp [Matrix.trace, Matrix.diag, RingHom.mapMatrix_apply]

private noncomputable instance : Invertible (Nat.card G : ℂ) :=
  invertibleOfNonzero (by rw [card_group]; norm_num)

theorem tetra_simple : Simple tetra := by
  apply (FDRep.simple_iff_end_is_rank_one tetra).mpr
  have h := FDRep.scalar_product_char_eq_finrank_equivariant tetra tetra
  simp only [character, ← Int.cast_mul, ← Int.cast_sum, sum_square, card_group] at h
  norm_num at h
  exact_mod_cast h.symm

end MO328391Character

namespace MO328391.Centralizers
abbrev G := alternatingGroup (Fin 4)
def fixedCount (g : G) : ℕ :=
  (Finset.univ.filter fun i : Fin 4 => g.val i = i).card

def fixedChar (g : G) : ℤ := fixedCount g - 1

abbrev H (g : G) := Subgroup.centralizer ({g} : Set G)

instance decCentral (g h : G) : Decidable (h ∈ H g) :=
  decidable_of_iff (h * g = g * h) Subgroup.mem_centralizer_singleton_iff.symm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem centralizer_square_bound : ∀ g : G,
    (∑ h : H g, (fixedChar h.val)^2) ≤ 3 * (Fintype.card (H g) : ℤ) := by
  decide +kernel

end MO328391.Centralizers


open Matrix
open scoped Matrix ComplexOrder ComplexConjugate
namespace MO328391Interface

/-- Unitarize a finite group action by averaging the ordinary Gram matrices. -/
theorem trace_inv_eq_conj {H ι : Type} [Group H] [Fintype H] [Fintype ι] [DecidableEq ι]
    (A : H →* Matrix ι ι ℂ) (g : H) :
    (A g⁻¹).trace = star (A g).trace := by
  classical
  let P (h : H) : Matrix ι ι ℂ := (A h)ᴴ * A h
  let S := ∑ h : H, P h
  have pos : S.PosDef := by
    change (∑ h : H, P h).PosDef
    rw [← Finset.add_sum_erase Finset.univ P (Finset.mem_univ 1)]
    apply Matrix.PosDef.add_posSemidef
    · simpa [P] using (Matrix.PosDef.one : (1 : Matrix ι ι ℂ).PosDef)
    · exact Matrix.posSemidef_sum _ fun h _ => Matrix.posSemidef_conjTranspose_mul_self _
  have invS : (A g)ᴴ * S * A g = S := by
    change (A g)ᴴ * (∑ h : H, P h) * A g = ∑ h : H, P h
    rw [Finset.mul_sum, Finset.sum_mul, ← Equiv.sum_comp (Equiv.mulRight g) P]
    apply Finset.sum_congr rfl
    intro h _
    simp [P, Matrix.conjTranspose_mul, mul_assoc]
  have eq : (A g)ᴴ * S = S * A g⁻¹ := by
    have he := congrArg (fun M => M * A g⁻¹) invS
    simpa only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one] using he
  obtain ⟨u, hu⟩ := pos.isUnit
  rw [← hu] at eq
  calc
    _ = (((u : Matrix ι ι ℂ) * A g⁻¹) * (↑u⁻¹ : Matrix ι ι ℂ)).trace :=
      (Matrix.trace_units_conj u _).symm
    _ = _ := by rw [← eq, mul_assoc, u.mul_inv, mul_one, Matrix.trace_conjTranspose]

theorem char_inv_eq_conj {H : Type} [Group H] [Fintype H] (V : FDRep ℂ H) (g : H) :
    V.character g⁻¹ = star (V.character g) := by
  classical
  let b := Module.finBasis ℂ V
  let A := (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp V.ρ
  have h := trace_inv_eq_conj A g
  have hA (x : H) : A x = LinearMap.toMatrix b b (V.ρ x) := by
    ext i j
    change LinearMap.toMatrixAlgEquiv b (V.ρ x) i j = _
    rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  simpa only [hA, FDRep.character, LinearMap.trace_eq_matrix_trace ℂ b] using h

theorem simple_iff_character_norm {H : Type} [Group H] [Fintype H] (V : FDRep ℂ H) :
    CategoryTheory.Simple V ↔ (∑ g : H, Complex.normSq (V.character g)) = Fintype.card H := by
  rw [FDRep.simple_iff_char_is_norm_one]
  have eq (g : H) : V.character g * V.character g⁻¹ =
      (Complex.normSq (V.character g) : ℂ) := by
    rw [char_inv_eq_conj, Complex.normSq_eq_conj_mul_self, mul_comm]
    rfl
  simp only [eq, ← Complex.ofReal_sum, Nat.card_eq_fintype_card]
  norm_cast

end MO328391Interface


namespace OMA.S_mo_328391
/-- If χ has normalized squared norm at most three, its pairing with a norm-one
character cannot be two. The conclusion applies even to arbitrary functions with these bounds. -/
theorem multiplicity_ne_two {H : Type} [Group H] [Fintype H] (ψ χ : H → ℂ)
    (hψ : (∑ h : H, Complex.normSq (ψ h)) = Fintype.card H)
    (hχ : (∑ h : H, Complex.normSq (χ h)) ≤ 3 * (Fintype.card H : ℝ)) :
    multiplicity ψ χ ≠ 2 := by
  intro h
  have hcard : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcardC : (Fintype.card H : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum := (div_eq_iff hcardC).mp h
  have hnorm : 2 * (Fintype.card H : ℝ) ≤ ∑ g : H, ‖ψ g⁻¹‖ * ‖χ g‖ := by
    have htri := norm_sum_le (Finset.univ : Finset H) (fun g => ψ g⁻¹ * χ g)
    rw [hsum] at htri
    simpa [norm_mul] using htri
  have hinv : (∑ g : H, Complex.normSq (ψ g⁻¹)) = ∑ g : H, Complex.normSq (ψ g) :=
    Equiv.sum_comp (Equiv.inv H) (fun g => Complex.normSq (ψ g))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset H)
    (fun g => ‖ψ g⁻¹‖) (fun g => ‖χ g‖)
  simp only [← Complex.normSq_eq_norm_sq, hinv, hψ] at hcs
  have hsq := mul_self_le_mul_self (by positivity : 0 ≤ 2 * (Fintype.card H : ℝ)) hnorm
  nlinarith [mul_le_mul_of_nonneg_left hχ hcard.le, sq_pos_of_pos hcard]


end OMA.S_mo_328391

namespace MO328391Result
open MO328391Character
open OMA.S_mo_328391

private noncomputable def theta : IrrChar G :=
  ⟨(fun g => (chi g : ℂ)), tetra, tetra_simple, funext character⟩

private theorem fusion_two : OMA.S_mo_328391.multiplicity theta.val (theta.val * theta.val) = 2 := by
  change (∑ g : G, (chi g⁻¹ : ℂ) * ((chi g : ℂ) * (chi g : ℂ))) / _ = _
  have hcard : Fintype.card G = 12 := Nat.card_eq_fintype_card.symm.trans card_group
  simp only [mul_comm (chi _⁻¹ : ℂ), ← Int.cast_mul, ← Int.cast_sum, sum_cube, hcard]
  norm_num

private theorem no_center_two (l : CenterLabel G) : centerEntry theta l ≠ 2 := by
  rcases l with ⟨c, ψ⟩
  let g := representative c
  let _ := centralFintype g
  obtain ⟨V, hV, hval⟩ := ψ.property
  apply multiplicity_ne_two
  · rw [← hval]
    exact (MO328391Interface.simple_iff_character_norm V).mp hV
  have h := MO328391.Centralizers.centralizer_square_bound g
  change (∑ x : central g, Complex.normSq (chi x.val : ℂ)) ≤ 3 * _
  simp only [Complex.normSq_apply, Complex.intCast_re, Complex.intCast_im, mul_zero, add_zero]
  have h' : (∑ x : central g, chi x.val ^ 2) ≤ 3 * (Fintype.card (central g) : ℤ) := by
    convert! h
  exact_mod_cast (by simpa [pow_two] using h' :
    (∑ x : central g, chi x.val * chi x.val) ≤ 3 * (Fintype.card (central g) : ℤ))

theorem group_counterexample : ¬ GroupEquality := by
  intro heq
  obtain ⟨e⟩ := heq G theta 2 (by decide)
  let l := e ⟨(theta, theta), fusion_two⟩
  exact no_center_two l.val l.property

end MO328391Result

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328391.main) :=
  fun h => MO328391Result.group_counterexample h.1
