import OMAStatements.S_mo_348469
import Mathlib

namespace OMA_H_S
open OMA.S_mo_348469

lemma cd (n : ℕ) : Function.Bijective (constDeg n) := by
  constructor
  · intro a b h
    exact congrFun (congrArg Subtype.val h) 0
  · rintro ⟨d, hd⟩
    refine ⟨d 0, Subtype.ext (funext fun i => ?_)⟩
    change d 0 = d i
    by_cases h : (0 : Fin (n+1)) = i
    · rw [h]
    · exact hd 0 i h

lemma top (n : ℕ) (G : Type) [CommGroup G] (hn : 3 ≤ n) : Cobound1 n G = ⊤ := by
  rw [eq_top_iff]
  intro c _
  refine ⟨fun i => c.g 0 i, fun i j hij => ?_⟩
  change c.g i j = c.g 0 j * (c.g 0 i)⁻¹
  by_cases hi : i = 0
  · subst hi
    simp [c.diag]
  by_cases hj : j = 0
  · subst hj
    rw [c.diag, one_mul, c.symm 0 i]
  have hm : ∃ m : Fin (n+1), m ≠ 0 ∧ m ≠ i ∧ m ≠ j := by
    have : (({0, i, j} : Finset (Fin (n+1)))ᶜ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
      have := Finset.card_le_three (a := (0 : Fin (n+1))) (b := i) (c := j)
      omega
    obtain ⟨m, hm⟩ := this
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    exact ⟨m, hm⟩
  rw [← c.cocycle 0 i j (Ne.symm hi) hij (Ne.symm hj) hm]
  rw [mul_comm (c.g 0 i), mul_inv_cancel_right]

lemma sub (n : ℕ) (G : Type) [CommGroup G] (hn : 3 ≤ n) : Subsingleton (H1Bdry n G) :=
  QuotientGroup.subsingleton_iff.mpr (top n G hn)

lemma res (n : ℕ) (G : Type) [CommGroup G] (hn : 3 ≤ n) : Function.Bijective (resMap n G) := by
  have := sub n G hn
  constructor
  · intro a b h
    have h1 := congrArg (fun x => Multiplicative.toAdd x.1) h
    exact Multiplicative.toAdd.injective ((cd n).1 h1)
  · rintro ⟨d, q⟩
    obtain ⟨m, hm⟩ := (cd n).2 (Multiplicative.toAdd d)
    refine ⟨Multiplicative.ofAdd m, Prod.ext ?_ (Subsingleton.elim _ _)⟩
    change Multiplicative.ofAdd (constDeg n m) = d
    rw [hm]
    rfl

def hol (G : Type) [CommGroup G] : Cocycle1 2 G →* G where
  toFun c := c.g 0 1 * c.g 1 2 * c.g 2 0
  map_one' := by
    change (1:G) * 1 * 1 = 1
    simp
  map_mul' a b := by
    change (a.g 0 1 * b.g 0 1) * (a.g 1 2 * b.g 1 2) * (a.g 2 0 * b.g 2 0) = _
    ac_rfl

lemma ker (G : Type) [CommGroup G] : (hol G).ker = Cobound1 2 G := by
  ext c
  rw [MonoidHom.mem_ker]
  change c.g 0 1 * c.g 1 2 * c.g 2 0 = 1 ↔ ∃ β : Fin 3 → G, ∀ i j : Fin 3, i ≠ j → c.g i j = β j * (β i)⁻¹
  constructor
  · intro h
    have h12 : c.g 1 2 = c.g 0 2 * (c.g 0 1)⁻¹ := by
      rw [c.symm 0 2, mul_inv_eq_one] at h
      rw [← h, mul_comm (c.g 0 1), mul_inv_cancel_right]
    refine ⟨fun i => c.g 0 i, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    all_goals simp at hij ⊢
    all_goals simp [c.diag, h12, c.symm 0 1, c.symm 0 2, c.symm 1 2]
  · rintro ⟨β, hβ⟩
    rw [hβ 0 1 (by decide), hβ 1 2 (by decide), hβ 2 0 (by decide)]
    rw [mul_comm (β 1), mul_comm (β 2) (β 1)⁻¹, mul_assoc (β 0)⁻¹, mul_inv_cancel_left]
    rw [mul_comm (β 0)⁻¹, mul_assoc, inv_mul_cancel_left, mul_inv_cancel]

lemma surj (G : Type) [CommGroup G] : Function.Surjective (hol G) := by
  intro x
  refine ⟨⟨fun i j => if i = 0 ∧ j = 1 then x else if i = 1 ∧ j = 0 then x⁻¹ else 1, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> simp
  · intro i j
    fin_cases i <;> fin_cases j <;> simp
  · rintro i j l hij hjl hil ⟨m, h1, h2, h3⟩
    exfalso
    rw [Ne, Fin.ext_iff] at hij hjl hil h1 h2 h3
    omega
  · change _ * _ * _ = x
    simp

noncomputable def iso (G : Type) [CommGroup G] : H1Bdry 2 G ≃* G :=
  (QuotientGroup.quotientMulEquivOfEq (ker G).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (hol G) (surj G))

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_348469.main := by
  open OMA.S_mo_348469 OMA_H_S in
  refine ⟨fun n _ => ⟨cd n, ⟨(AddEquiv.ofBijective _ (cd n)).symm⟩⟩,
    fun n G _ hn => ⟨top n G hn, sub n G hn, res n G hn, ?_, ?_⟩,
    fun k _ => ⟨MulEquiv.ofBijective _ (res 3 kˣ le_rfl)⟩,
    fun G _ => ⟨iso G⟩, ?_, fun k _ => ⟨?_, ?_⟩⟩
  · intro a b h
    exact congrFun (congrArg Subtype.val h) 0
  · rintro ⟨β, h⟩
    exact ⟨β 0, Subtype.ext (funext fun i => h 0 i)⟩
  · intro h
    obtain ⟨m, hm⟩ := h (1, (iso ℚˣ).symm (-1))
    have h2 : (1 : H1Bdry 2 ℚˣ) = (iso ℚˣ).symm (-1) := congrArg Prod.snd hm
    have h3 := congrArg (iso ℚˣ) h2
    rw [map_one, MulEquiv.apply_symm_apply] at h3
    have h4 := congrArg Units.val h3
    norm_num at h4
  · intro i j
    apply MvPolynomial.algHom_ext
    intro v
    by_cases h1 : v = i <;> by_cases h2 : v = j <;> simp [evalFace, h1, h2] <;> split_ifs <;> simp_all
  · intro σ p
    rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
    constructor
    · rintro ⟨r, hr, h⟩
      exact ⟨hr.unit, h⟩
    · rintro ⟨c, h⟩
      exact ⟨c, c.isUnit, h⟩
