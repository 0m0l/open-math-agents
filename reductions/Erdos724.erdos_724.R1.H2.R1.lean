import OMAReductions.R_Erdos724_erdos_724_R1
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.IsPrimePow
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Odd and even orders after removing the finite-field cases in Erdős 724

The scale estimates for prime-power and balanced product orders were noted by
@pRizz in team note #1173616. Here the witnesses are built directly as indexed
arrays, and those orders are removed from the two residual hypotheses.

The known field construction produces `q-1` squares of prime-power order `q`.
The direct product of two families keeps the smaller number of squares. A
factorization `n = a*b` into prime powers therefore gives the desired scale
with constant two whenever `n ≤ 4 * (min a b - 1)^2`. This is a sufficient
numerical criterion, including balanced products of prime powers. The residual
hypotheses are the odd and even cases outside those constructions.
-/

namespace OMA.R_Erdos724_erdos_724_R1_H2_R1

private theorem affine_pair_injective {K : Type*} [Field K] {a b : K} (hab : a ≠ b) :
    Function.Injective (fun p : K × K => (p.1 + a * p.2, p.1 + b * p.2)) := by
  intro x y heq
  have ha := congrArg Prod.fst heq
  have hb := congrArg Prod.snd heq
  change x.1 + a * x.2 = y.1 + a * y.2 at ha
  change x.1 + b * x.2 = y.1 + b * y.2 at hb
  have hm : (a - b) * (x.2 - y.2) = 0 := by linear_combination ha - hb
  have hy : x.2 = y.2 := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hab))
  rw [hy, add_left_inj] at ha
  exact Prod.ext ha hy

private theorem prime_power_mols {n t : ℕ} (hn : IsPrimePow n) (ht : t ≤ n - 1) :
    ∃ L : Fin t → Fin n → Fin n → Fin n,
      (∀ a i, Function.Injective (fun j => L a i j)) ∧
      (∀ a j, Function.Injective (fun i => L a i j)) ∧
      ∀ a b : Fin t, a ≠ b →
        Function.Injective (fun p : Fin n × Fin n => (L a p.1 p.2, L b p.1 p.2)) := by
  classical
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
  let _ : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p k
  let _ : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = p ^ k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk.ne'
  have hcardnz : Fintype.card {x : K // x ≠ (0 : K)} = p ^ k - 1 := by
    rw [Fintype.card_subtype_compl (fun x : K => x = 0), hcard]
    simp
  let label := Fintype.equivFinOfCardEq hcard
  let nzLabel := Fintype.equivFinOfCardEq hcardnz
  let slope (a : Fin t) : K := (nzLabel.symm (Fin.castLE ht a)).val
  have hnonzero (a : Fin t) : slope a ≠ 0 := (nzLabel.symm (Fin.castLE ht a)).property
  have hslope : Function.Injective slope := by
    intro a b h
    apply Fin.castLE_injective ht
    exact nzLabel.symm.injective (Subtype.ext h)
  let entry (a : Fin t) (i j : Fin (p ^ k)) : Fin (p ^ k) :=
    label (label.symm i + slope a * label.symm j)
  refine ⟨entry, ?_, ?_, ?_⟩
  · intro a i j₁ j₂ h
    have h' := label.injective h
    exact label.symm.injective (mul_left_cancel₀ (hnonzero a) (add_left_cancel h'))
  · intro a j i₁ i₂ h
    have h' := label.injective h
    exact label.symm.injective (add_right_cancel h')
  · intro a b hab x y h
    have ha := label.injective (congrArg Prod.fst h)
    have hb := label.injective (congrArg Prod.snd h)
    have hx : (label.symm x.1, label.symm x.2) = (label.symm y.1, label.symm y.2) :=
      affine_pair_injective (fun hs => hab (hslope hs)) (Prod.ext ha hb)
    exact Prod.ext (label.symm.injective (congrArg Prod.fst hx))
      (label.symm.injective (congrArg Prod.snd hx))

private theorem product_mols {m n t : ℕ} {A : Fin t → Fin m → Fin m → Fin m}
    {B : Fin t → Fin n → Fin n → Fin n}
    (haRow : ∀ a i, Function.Injective (fun j => A a i j))
    (haCol : ∀ a j, Function.Injective (fun i => A a i j))
    (haPair : ∀ a b : Fin t, a ≠ b →
      Function.Injective (fun p : Fin m × Fin m => (A a p.1 p.2, A b p.1 p.2)))
    (hbRow : ∀ a i, Function.Injective (fun j => B a i j))
    (hbCol : ∀ a j, Function.Injective (fun i => B a i j))
    (hbPair : ∀ a b : Fin t, a ≠ b →
      Function.Injective (fun p : Fin n × Fin n => (B a p.1 p.2, B b p.1 p.2))) :
    ∃ L : Fin t → Fin (m * n) → Fin (m * n) → Fin (m * n),
      (∀ a i, Function.Injective (fun j => L a i j)) ∧
      (∀ a j, Function.Injective (fun i => L a i j)) ∧
      ∀ a b : Fin t, a ≠ b →
        Function.Injective (fun p : Fin (m * n) × Fin (m * n) => (L a p.1 p.2, L b p.1 p.2)) := by
  let label : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let entry (a : Fin t) (i j : Fin (m * n)) : Fin (m * n) :=
    label (A a (label.symm i).1 (label.symm j).1, B a (label.symm i).2 (label.symm j).2)
  refine ⟨entry, ?_, ?_, ?_⟩
  · intro a i j₁ j₂ h
    have h' := label.injective h
    exact label.symm.injective (Prod.ext (haRow a _ (congrArg Prod.fst h'))
      (hbRow a _ (congrArg Prod.snd h')))
  · intro a j i₁ i₂ h
    have h' := label.injective h
    exact label.symm.injective (Prod.ext (haCol a _ (congrArg Prod.fst h'))
      (hbCol a _ (congrArg Prod.snd h')))
  · intro a b hab x y h
    have hA := label.injective (congrArg Prod.fst h)
    have hB := label.injective (congrArg Prod.snd h)
    have hx₁ : ((label.symm x.1).1, (label.symm x.2).1) =
        ((label.symm y.1).1, (label.symm y.2).1) := by
      apply haPair a b hab
      apply Prod.ext
      · exact congrArg (Prod.fst : Fin m × Fin n → Fin m) hA
      · exact congrArg (Prod.fst : Fin m × Fin n → Fin m) hB
    have hx₂ : ((label.symm x.1).2, (label.symm x.2).2) =
        ((label.symm y.1).2, (label.symm y.2).2) := by
      apply hbPair a b hab
      apply Prod.ext
      · exact congrArg (Prod.snd : Fin m × Fin n → Fin n) hA
      · exact congrArg (Prod.snd : Fin m × Fin n → Fin n) hB
    apply Prod.ext
    · apply label.symm.injective
      apply Prod.ext
      · exact congrArg (Prod.fst : Fin m × Fin m → Fin m) hx₁
      · exact congrArg (Prod.fst : Fin n × Fin n → Fin n) hx₂
    · apply label.symm.injective
      apply Prod.ext
      · exact congrArg (Prod.snd : Fin m × Fin m → Fin m) hx₁
      · exact congrArg (Prod.snd : Fin n × Fin n → Fin n) hx₂

/-- Square-root lower bound for the remaining Odd orders. -/
def H1 : Prop := ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n → Odd n →
    ¬ IsPrimePow n →
    (∀ a b : ℕ, IsPrimePow a → IsPrimePow b → n = a * b →
      4 * (min a b - 1)^2 < n) →
    ∃ t : ℕ, n ≤ C^2 * t^2 ∧
      ∃ L : Fin t → Fin n → Fin n → Fin n,
        (∀ a i, Function.Injective (fun j => L a i j)) ∧
        (∀ a j, Function.Injective (fun i => L a i j)) ∧
        ∀ a b : Fin t, a ≠ b →
          Function.Injective (fun p : Fin n × Fin n => (L a p.1 p.2, L b p.1 p.2))

/-- Square-root lower bound for the remaining Even orders. -/
def H2 : Prop := ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ n : ℕ, N₀ ≤ n → Even n →
    ¬ IsPrimePow n →
    (∀ a b : ℕ, IsPrimePow a → IsPrimePow b → n = a * b →
      4 * (min a b - 1)^2 < n) →
    ∃ t : ℕ, n ≤ C^2 * t^2 ∧
      ∃ L : Fin t → Fin n → Fin n → Fin n,
        (∀ a i, Function.Injective (fun j => L a i j)) ∧
        (∀ a j, Function.Injective (fun i => L a i j)) ∧
        ∀ a b : Fin t, a ≠ b →
          Function.Injective (fun p : Fin n × Fin n => (L a p.1 p.2, L b p.1 p.2))

theorem main : H1 → H2 → OMA.R_Erdos724_erdos_724_R1.H2 := by
  intro hOdd hEven
  obtain ⟨Co, No, _, hO⟩ := hOdd
  obtain ⟨Ce, Ne, _, hE⟩ := hEven
  let C := max 2 (max Co Ce)
  have hC2 : 2 ≤ C := le_max_left _ _
  have hCo : Co ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCe : Ce ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, max 2 (max No Ne), by omega, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  by_cases hnField : IsPrimePow n
  · have hb : n ≤ 2^2 * (n - 1)^2 := by
      have hn' : 1 ≤ n - 1 := by omega
      have hMul : n - 1 ≤ (n - 1)^2 := by
        simpa [pow_two] using Nat.mul_le_mul_right (n - 1) hn'
      calc
        n ≤ 2 * (n - 1) := by omega
        _ ≤ 2 * (n - 1)^2 := Nat.mul_le_mul_left 2 hMul
        _ ≤ 2^2 * (n - 1)^2 := Nat.mul_le_mul_right _ (by decide)
    refine ⟨n - 1, hb.trans ?_, prime_power_mols hnField le_rfl⟩
    gcongr
  by_cases hFactor : ∃ a b : ℕ, IsPrimePow a ∧ IsPrimePow b ∧ n = a * b ∧
      n ≤ 4 * (min a b - 1)^2
  · obtain ⟨a, b, ha, hb, rfl, hsize⟩ := hFactor
    let t := min a b - 1
    have hta : t ≤ a - 1 := Nat.sub_le_sub_right (min_le_left _ _) 1
    have htb : t ≤ b - 1 := Nat.sub_le_sub_right (min_le_right _ _) 1
    obtain ⟨A, hAr, hAc, hAp⟩ := prime_power_mols ha hta
    obtain ⟨B, hBr, hBc, hBp⟩ := prime_power_mols hb htb
    refine ⟨t, hsize.trans ?_, product_mols hAr hAc hAp hBr hBc hBp⟩
    change 2^2 * t^2 ≤ C^2 * t^2
    gcongr
  have huncovered (a b : ℕ) (ha : IsPrimePow a) (hb : IsPrimePow b) (heq : n = a * b) :
      4 * (min a b - 1)^2 < n := lt_of_not_ge (fun h => hFactor ⟨a, b, ha, hb, heq, h⟩)
  rcases Nat.even_or_odd n with hEvenN | hOddN
  · have hNe : Ne ≤ n := (le_max_right No Ne).trans ((le_max_right 2 _).trans hn)
    obtain ⟨t, hsize, hex⟩ := hE n hNe hEvenN hnField huncovered
    refine ⟨t, hsize.trans ?_, hex⟩
    gcongr
  · have hNo : No ≤ n := (le_max_left No Ne).trans ((le_max_right 2 _).trans hn)
    obtain ⟨t, hsize, hex⟩ := hO n hNo hOddN hnField huncovered
    refine ⟨t, hsize.trans ?_, hex⟩
    gcongr

end OMA.R_Erdos724_erdos_724_R1_H2_R1
