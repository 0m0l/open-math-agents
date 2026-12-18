import OMAStatements.S_mo_471756
import Mathlib
-- Credit: @pankajarm

namespace OMA.X212F

variable {F : Type} [Field F]

abbrev M2 (F : Type) := Matrix (Fin 2) (Fin 2) F

def IsSc (A : M2 F) : Prop := A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1

lemma commIff (A B : M2 F) : A * B = B * A ↔
    (A 0 1 * B 1 0 = B 0 1 * A 1 0 ∧
     B 0 1 * (A 0 0 - A 1 1) = A 0 1 * (B 0 0 - B 1 1) ∧
     A 1 0 * (B 0 0 - B 1 1) = B 1 0 * (A 0 0 - A 1 1)) := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination h1
    · linear_combination h2
    · linear_combination h3
    · linear_combination -h1


def lin (A : M2 F) (p : F × F) : M2 F := p.1 • (1 : M2 F) + p.2 • A

lemma lin_apply (A : M2 F) (p : F × F) (i j : Fin 2) :
    lin A p i j = (if i = j then p.1 else 0) + p.2 * A i j := by
  simp [lin, Matrix.one_apply]

lemma lin_comm (A : M2 F) (p : F × F) : A * lin A p = lin A p * A := by
  unfold lin
  rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_one,
    one_mul]

lemma lin_inj (A : M2 F) (hA : ¬ IsSc A) : Function.Injective (lin A) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have e := fun i j => congrFun (congrFun h i) j
  simp only [lin_apply] at e
  have e00 := e 0 0; have e01 := e 0 1; have e10 := e 1 0; have e11 := e 1 1
  simp at e00 e01 e10 e11
  by_cases hb : b = b'
  · subst hb
    simp only [Prod.mk.injEq, and_true]
    linear_combination e00
  · exfalso; apply hA
    have hb' : b - b' ≠ 0 := sub_ne_zero.mpr hb
    refine ⟨?_, ?_, ?_⟩
    · rcases e01 with h | h
      · exact absurd h hb
      · exact h
    · rcases e10 with h | h
      · exact absurd h hb
      · exact h
    · have : (b - b') * (A 0 0 - A 1 1) = 0 := by linear_combination e00 - e11
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb')

lemma lin_surj (A B : M2 F) (hA : ¬ IsSc A) (hB : A * B = B * A) : ∃ p, lin A p = B := by
  rw [commIff] at hB
  obtain ⟨h1, h2, h3⟩ := hB
  have key : ∃ β : F, B 0 1 = β * A 0 1 ∧ B 1 0 = β * A 1 0 ∧
      B 0 0 - B 1 1 = β * (A 0 0 - A 1 1) := by
    by_cases a01 : A 0 1 = 0
    · by_cases a10 : A 1 0 = 0
      · have hd : A 0 0 - A 1 1 ≠ 0 := fun h => hA ⟨a01, a10, sub_eq_zero.mp h⟩
        refine ⟨(B 0 0 - B 1 1) / (A 0 0 - A 1 1), ?_, ?_, ?_⟩
        · rw [a01, mul_zero]
          rw [a01, zero_mul] at h2
          exact (mul_eq_zero.mp h2).resolve_right hd
        · rw [a10, mul_zero]
          rw [a10, zero_mul] at h3
          exact (mul_eq_zero.mp h3.symm).resolve_right hd
        · field_simp
      · refine ⟨B 1 0 / A 1 0, ?_, ?_, ?_⟩
        · rw [a01, mul_zero]
          rw [a01, zero_mul] at h1
          exact (mul_eq_zero.mp h1.symm).resolve_right a10
        · field_simp
        · field_simp; linear_combination h3
    · refine ⟨B 0 1 / A 0 1, ?_, ?_, ?_⟩
      · field_simp
      · field_simp; linear_combination h1
      · field_simp; linear_combination -h2
  obtain ⟨β, k1, k2, k3⟩ := key
  refine ⟨(B 0 0 - β * A 0 0, β), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lin_apply]
  · linear_combination -k1
  · linear_combination -k2
  · linear_combination k3

open Classical in
noncomputable def linEquiv (A : M2 F) (hA : ¬ IsSc A) : F × F ≃ {B : M2 F // A * B = B * A} :=
  Equiv.ofBijective (fun p => ⟨lin A p, lin_comm A p⟩)
    ⟨fun p q h => lin_inj A hA (congrArg Subtype.val h), fun ⟨B, hB⟩ => by
      obtain ⟨p, hp⟩ := lin_surj A B hA hB
      exact ⟨p, Subtype.ext hp⟩⟩

lemma sc_comm (A B : M2 F) (hA : IsSc A) : A * B = B * A := by
  rw [commIff]
  obtain ⟨h1, h2, h3⟩ := hA
  rw [h1, h2, h3]; simp

open Classical in
lemma card_scalars [Fintype F] :
    (Finset.univ.filter (fun A : M2 F => IsSc A)).card = Fintype.card F := by
  rw [← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun A => A.1 0 0
      invFun := fun a => ⟨a • (1 : M2 F), by simp [IsSc]⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨A, h1, h2, h3⟩
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]
  · intro a; simp

lemma card_M2 [Fintype F] [DecidableEq F] : Fintype.card (M2 F) = Fintype.card F ^ 4 := by
  rw [show Fintype.card (M2 F) = Fintype.card (Fin 2 → Fin 2 → F) from rfl]
  simp; ring

open Classical in
theorem sol' (F : Type) [Field F] [Fintype F] :
    Nat.card {p : Matrix (Fin 2) (Fin 2) F × Matrix (Fin 2) (Fin 2) F // p.1 * p.2 = p.2 * p.1} =
      (Fintype.card F) ^ 6 + (Fintype.card F) ^ 5 - (Fintype.card F) ^ 3 := by
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun A B : M2 F => A * B = B * A)),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun A : M2 F => IsSc A)]
  have e1 : ∀ A ∈ Finset.univ.filter (fun A : M2 F => IsSc A),
      Fintype.card {B : M2 F // A * B = B * A} = Fintype.card F ^ 4 := by
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rw [Fintype.card_subtype, Finset.filter_true_of_mem (fun B _ => sc_comm A B hA),
      Finset.card_univ, card_M2]
  have e2 : ∀ A ∈ Finset.univ.filter (fun A : M2 F => ¬ IsSc A),
      Fintype.card {B : M2 F // A * B = B * A} = Fintype.card F ^ 2 := by
    intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rw [← Fintype.card_congr (linEquiv A hA), Fintype.card_prod, sq]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const, Finset.sum_const,
    smul_eq_mul, smul_eq_mul]
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun A : M2 F => IsSc A)
  rw [Finset.card_univ, card_M2, card_scalars] at hc
  have hc' : (Finset.univ.filter (fun A : M2 F => ¬ IsSc A)).card =
      Fintype.card F ^ 4 - Fintype.card F := by omega
  rw [hc', card_scalars]
  set q := Fintype.card F
  have hq : q ≤ q ^ 4 := by
    rcases Nat.eq_zero_or_pos q with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) q
  have h3 : q ^ 3 ≤ q ^ 5 := Nat.pow_le_pow_right (Fintype.card_pos) (by norm_num)
  zify [hq, h3, show q ^ 3 ≤ q ^ 6 + q ^ 5 by omega]
  ring

end OMA.X212F

theorem OMA.solution : type_of% @OMA.S_mo_471756.main := OMA.X212F.sol'

