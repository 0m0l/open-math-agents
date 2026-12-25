import OMAStatements.S_mo_509112
import Mathlib

open OMA.S_mo_509112

namespace OMA509112

lemma part1 (R : Type) [CommRing R] (f g : R) :
    (koszulD1 f g).comp (koszulD2 f g) = 0 ∧
    ((∃ a b : R, a * f + b * g = 1) →
      Function.Injective (koszulD2 f g) ∧
      LinearMap.ker (koszulD1 f g) = LinearMap.range (koszulD2 f g) ∧
      Function.Surjective (koszulD1 f g)) := by
  have hcomp : (koszulD1 f g).comp (koszulD2 f g) = 0 := by
    apply LinearMap.ext; intro r
    change f * (-g * r) + g * (f * r) = 0
    ring
  refine ⟨hcomp, ?_⟩
  rintro ⟨a, b, hab⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r₁ r₂ h
    have h1 : -g * r₁ = -g * r₂ := congrArg Prod.fst h
    have h2 : f * r₁ = f * r₂ := congrArg Prod.snd h
    calc r₁ = (a * f + b * g) * r₁ := by rw [hab, one_mul]
      _ = a * (f * r₁) - b * (-g * r₁) := by ring
      _ = a * (f * r₂) - b * (-g * r₂) := by rw [h1, h2]
      _ = (a * f + b * g) * r₂ := by ring
      _ = r₂ := by rw [hab, one_mul]
  · apply le_antisymm
    · intro ⟨x, y⟩ hxy
      rw [LinearMap.mem_ker] at hxy
      change f * x + g * y = 0 at hxy
      refine ⟨-b * x + a * y, ?_⟩
      apply Prod.ext
      · change -g * (-b * x + a * y) = x
        calc -g * (-b * x + a * y) = -a * (f * x + g * y) + (a * f + b * g) * x := by ring
          _ = x := by rw [hxy, hab]; ring
      · change f * (-b * x + a * y) = y
        calc f * (-b * x + a * y) = -b * (f * x + g * y) + (a * f + b * g) * y := by ring
          _ = y := by rw [hxy, hab]; ring
    · rintro _ ⟨r, rfl⟩
      rw [LinearMap.mem_ker]
      exact LinearMap.congr_fun hcomp r
  · intro r
    refine ⟨(a * r, b * r), ?_⟩
    change f * (a * r) + g * (b * r) = r
    calc f * (a * r) + g * (b * r) = (a * f + b * g) * r := by ring
      _ = r := by rw [hab, one_mul]

lemma part2 (bs : List ℕ) (a : ℤ) (T : ℤ → Prop)
    (hpos : ∀ b ∈ bs, 0 < b)
    (hwin : ∀ μ : ℤ, a ≤ μ → μ < a + (bs.sum : ℤ) → T μ)
    (hdown : ∀ μ : ℤ, a + (bs.sum : ℤ) ≤ μ →
      (∀ S : Finset (Fin bs.length), S.Nonempty → T (μ - ∑ i ∈ S, (bs[i.1]'i.2 : ℤ))) → T μ)
    (hup : ∀ μ : ℤ, μ < a →
      (∀ S : Finset (Fin bs.length), S.Nonempty → T (μ + ∑ i ∈ S, (bs[i.1]'i.2 : ℤ))) → T μ)
    (μ : ℤ) : T μ := by
  have hsum_all : (∑ i : Fin bs.length, (bs[i.1]'i.2 : ℤ)) = (bs.sum : ℤ) := by
    have : ∀ (l : List ℕ), (∑ i : Fin l.length, l[i.1]'i.2) = l.sum := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        change (∑ i : Fin (xs.length + 1), (x :: xs)[i.1]'i.2) = x + xs.sum
        rw [Fin.sum_univ_succ]
        exact congrArg (x + ·) ih
    rw [← Nat.cast_sum, this bs]
  have hbound : ∀ (S : Finset (Fin bs.length)), S.Nonempty →
      1 ≤ (∑ i ∈ S, (bs[i.1]'i.2 : ℤ)) ∧ (∑ i ∈ S, (bs[i.1]'i.2 : ℤ)) ≤ (bs.sum : ℤ) := by
    intro S ⟨i₀, hi₀⟩
    constructor
    · have h0 : 1 ≤ (bs[i₀.1]'i₀.2 : ℤ) := by
        have := hpos (bs[i₀.1]'i₀.2) (List.getElem_mem i₀.2); omega
      have hle : (bs[i₀.1]'i₀.2 : ℤ) ≤ ∑ i ∈ S, (bs[i.1]'i.2 : ℤ) :=
        Finset.single_le_sum (f := fun i : Fin bs.length => (bs[i.1]'i.2 : ℤ))
          (fun i _ => Nat.cast_nonneg _) hi₀
      omega
    · calc ∑ i ∈ S, (bs[i.1]'i.2 : ℤ)
          ≤ ∑ i : Fin bs.length, (bs[i.1]'i.2 : ℤ) :=
            Finset.sum_le_univ_sum_of_nonneg fun i => by omega
        _ = (bs.sum : ℤ) := hsum_all
  have hge : ∀ (d : ℕ) (ν : ℤ), ν = a + (bs.sum : ℤ) + d → T ν := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro ν hν
      apply hdown ν (by omega)
      intro S hS
      have ⟨h1, h2⟩ := hbound S hS
      by_cases hw : ν - ∑ i ∈ S, (bs[i.1]'i.2 : ℤ) < a + (bs.sum : ℤ)
      · exact hwin _ (by omega) hw
      · exact ih (ν - ∑ i ∈ S, (bs[i.1]'i.2 : ℤ) - (a + (bs.sum : ℤ))).toNat (by omega) _ (by omega)
  have hlt : ∀ (d : ℕ) (ν : ℤ), ν = a - 1 - d → T ν := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro ν hν
      apply hup ν (by omega)
      intro S hS
      have ⟨h1, h2⟩ := hbound S hS
      by_cases hw : a ≤ ν + ∑ i ∈ S, (bs[i.1]'i.2 : ℤ)
      · exact hwin _ hw (by omega)
      · exact ih (a - 1 - (ν + ∑ i ∈ S, (bs[i.1]'i.2 : ℤ))).toNat (by omega) _ (by omega)
  by_cases h1 : μ < a
  · exact hlt (a - 1 - μ).toNat μ (by omega)
  · by_cases h2 : μ < a + (bs.sum : ℤ)
    · exact hwin μ (by omega) h2
    · exact hge (μ - (a + (bs.sum : ℤ))).toNat μ (by omega)

lemma part3 (A : Type) [AddCommGroup A] (k : ℕ) (b : Fin k → ℤ) (K : ℤ → A) (μ : ℤ)
    (hsum : (∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
      (-1 : ℤ) ^ S.card • K (μ - ∑ i ∈ S, b i)) = 0) :
    K μ = ∑ S ∈ ((Finset.univ : Finset (Fin k)).powerset.erase ∅),
      (-1 : ℤ) ^ (S.card + 1) • K (μ - ∑ i ∈ S, b i) := by
  have hempty : (∅ : Finset (Fin k)) ∈ (Finset.univ : Finset (Fin k)).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ hempty] at hsum
  simp only [Finset.card_empty, pow_zero, one_smul, Finset.sum_empty, sub_zero] at hsum
  have hneg : ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
      (-1 : ℤ) ^ (S.card + 1) • K (μ - ∑ i ∈ S, b i) =
      - ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset.erase ∅,
        (-1 : ℤ) ^ S.card • K (μ - ∑ i ∈ S, b i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [pow_succ, mul_neg, mul_one, neg_smul]
  rw [hneg]
  exact eq_neg_of_add_eq_zero_left hsum

lemma part4 :
    (Finset.univ.filter (fun i : Fin 6 => 0 < pairLam (sym2Weights i))) = {1, 2} ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin 6 => 0 < pairLam (sym2Weights i)), sym2Weights i) = (1, 3) ∧
    (∑ i ∈ Finset.univ.filter (fun i : Fin 6 => 0 < pairLam (sym2Weights i)), pairLam (sym2Weights i)) = 3 ∧
    ((-1 : ℤ) ≤ pairLam (((-1, -2) : ℤ × ℤ) + (1, 1)) ∧ pairLam (((-1, -2) : ℤ × ℤ) + (1, 1)) < 2) ∧
    ((-1 : ℤ) ≤ pairLam (((-1, -2) : ℤ × ℤ) + (0, 2)) ∧ pairLam (((-1, -2) : ℤ × ℤ) + (0, 2)) < 2) ∧
    ((-1 : ℤ) ≤ pairLam (((-1, -2) : ℤ × ℤ) + (1, 3)) ∧ pairLam (((-1, -2) : ℤ × ℤ) + (1, 3)) < 2) := by
  have hf : Finset.univ.filter (fun i : Fin 6 => 0 < pairLam (sym2Weights i)) = {1, 2} := by
    decide
  rw [hf]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

end OMA509112

theorem OMA.solution : type_of% @OMA.S_mo_509112.main :=
  ⟨OMA509112.part1, OMA509112.part2, OMA509112.part3, OMA509112.part4⟩
