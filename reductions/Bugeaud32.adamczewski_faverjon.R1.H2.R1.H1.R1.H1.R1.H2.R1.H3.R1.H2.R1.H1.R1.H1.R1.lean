import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

open Polynomial

private noncomputable abbrev K := algebraicClosure ℚ ℂ
private abbrev PS (ι : Type) := MvPowerSeries ι K
private abbrev RationalFunctions (ι : Type) := FractionRing (MvPolynomial ι K)

private noncomputable instance (ι : Type) : Algebra (RationalFunctions ι) (FractionRing (PS ι)) :=
  let g := (algebraMap (PS ι) (FractionRing (PS ι))).comp
    (MvPolynomial.coeToMvPowerSeries.ringHom (σ := ι) (R := K))
  (IsFractionRing.lift (g := g)
    ((IsFractionRing.injective (PS ι) (FractionRing (PS ι))).comp
      (MvPolynomial.coe_injective ι K))).toAlgebra

private noncomputable def functionDegree {ι η : Type} (f : η → PS ι) : Cardinal :=
  Algebra.trdeg (RationalFunctions ι)
    (IntermediateField.adjoin (RationalFunctions ι)
      (Set.range (fun t => algebraMap (PS ι) (FractionRing (PS ι)) (f t))))

private noncomputable def valueDegree {η : Type} (v : η → ℂ) : Cardinal :=
  Algebra.trdeg K (IntermediateField.adjoin K (Set.range v))

private noncomputable def liftSeries {ι : Type} (i : ι) (f : PS Unit) : PS ι :=
  MvPowerSeries.rename (fun _ : Unit => i) f

private noncomputable def coeffSeries (a : ℕ → ℕ) : PS Unit :=
  fun d => (a (d ()) : K)

private theorem liftSeries_unit (f : PS Unit) : liftSeries () f = f := by
  have h : (fun _ : Unit => ()) = id := by funext u; cases u; rfl
  simp [liftSeries, h]

/-- Diagonal specialization of transcendence degree at a regular point.
This is the equal-power case of Adamczewski and Faverjon, Corollary 2.5. -/
def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] (q : ℕ) (β : ι → ℚ) (m B : ι → ℕ)
    (a : ∀ i, Fin (m i) → ℕ → ℕ) (D : ι → Polynomial ℚ)
    (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) (Polynomial ℚ)),
    let G := fun i j (z : ℂ) => ∑' n : ℕ, (a i j n : ℂ) * z ^ n
    2 ≤ q → (∀ i, 0 < β i ∧ β i < 1) →
    (∀ e : ι → ℤ, (∏ i, (β i : ℝ) ^ e i) = 1 → ∀ i, e i = 0) →
    (∀ i j n, a i j n ≤ B i) →
    (∀ i j (z : ℂ), ‖z‖ < 1 → aeval z (D i) * G i j (z ^ q) =
      ∑ t, aeval z (A i j t) * G i t z) →
    (∀ i k, (D i).eval (β i ^ (q ^ k)) ≠ 0 ∧
      (A i).det.eval (β i ^ (q ^ k)) ≠ 0) →
    valueDegree (fun p : Σ i, Fin (m i) => G p.1 p.2 (β p.1 : ℂ)) =
      functionDegree (fun p : Σ i, Fin (m i) => liftSeries p.1 (coeffSeries (a p.1 p.2)))

/-- Transcendence degrees add for formal series in separate variables.
This is the one-variable-per-block case of Lemma 9.2. -/
def H2 : Prop :=
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (f : ∀ i, Fin (m i) → PS Unit),
    functionDegree (fun p : Σ i, Fin (m i) => liftSeries p.1 (f p.1 p.2)) =
      Cardinal.sum (fun i => functionDegree (f i))

section
private theorem functionDegree_congr {ι η κ : Type} (e : η ≃ κ) (f : κ → PS ι) :
    functionDegree (f ∘ e) = functionDegree f := by
  unfold functionDegree
  rw [show (fun t => algebraMap (PS ι) (FractionRing (PS ι)) ((f ∘ e) t)) =
    (fun t => algebraMap (PS ι) (FractionRing (PS ι)) (f t)) ∘ e from rfl,
    e.surjective.range_comp]

private theorem valueDegree_congr {η κ : Type} (e : η ≃ κ) (v : κ → ℂ) :
    valueDegree (v ∘ e) = valueDegree v := by
  unfold valueDegree
  rw [e.surjective.range_comp]

private theorem specializeOne (h1 : H1) (q : ℕ) (β : ℚ) (m B : ℕ)
    (a : Fin m → ℕ → ℕ) (D : Polynomial ℚ) (A : Matrix (Fin m) (Fin m) (Polynomial ℚ))
    (hq : 2 ≤ q) (hβ : 0 < β ∧ β < 1) (hB : ∀ j n, a j n ≤ B)
    (hstep : ∀ j (z : ℂ), ‖z‖ < 1 →
      aeval z D * (∑' n : ℕ, (a j n : ℂ) * (z ^ q) ^ n) =
        ∑ t, aeval z (A j t) * ∑' n : ℕ, (a t n : ℂ) * z ^ n)
    (hreg : ∀ k, D.eval (β ^ (q ^ k)) ≠ 0 ∧ A.det.eval (β ^ (q ^ k)) ≠ 0) :
    valueDegree (fun j => ∑' n : ℕ, (a j n : ℂ) * (β : ℂ) ^ n) =
      functionDegree (fun j => coeffSeries (a j)) := by
  have hind (e : Unit → ℤ) (he : (∏ _i : Unit, (β : ℝ) ^ e _i) = 1) (i : Unit) :
      e i = 0 := by
    cases i
    have hp : (0 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ.1.le
    have hne : (β : ℝ) ≠ 1 := ne_of_lt (by exact_mod_cast hβ.2)
    exact (zpow_eq_one_iff_right₀ hp hne).mp (by simpa using he)
  have hs := h1 Unit q (fun _ => β) (fun _ => m) (fun _ => B) (fun _ => a)
    (fun _ => D) (fun _ => A) hq (fun _ => hβ) hind (fun _ => hB)
    (fun _ => hstep) (fun _ => hreg)
  let e : (Σ _ : Unit, Fin m) ≃ Fin m :=
    { toFun := Sigma.snd
      invFun := fun j => ⟨(), j⟩
      left_inv := by rintro ⟨⟨⟩, j⟩; rfl
      right_inv := fun _ => rfl }
  change valueDegree ((fun j => ∑' n : ℕ, (a j n : ℂ) * (β : ℂ) ^ n) ∘ e) =
    functionDegree (fun p : Σ _ : Unit, Fin m => liftSeries p.1 (coeffSeries (a p.2))) at hs
  have hf : (fun p : Σ _ : Unit, Fin m => liftSeries p.1 (coeffSeries (a p.2))) =
      (fun j => coeffSeries (a j)) ∘ e := by
    funext p
    rcases p with ⟨⟨⟩, j⟩
    exact liftSeries_unit _
  rwa [hf, valueDegree_congr, functionDegree_congr] at hs

end

theorem main : H1 → H2 → OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 ι _ q β m B a D A G hq hβ hind hB hstep hreg
  change valueDegree (fun p : Σ i, Fin (m i) => G p.1 p.2 (β p.1 : ℂ)) =
    Cardinal.sum (fun i => valueDegree (fun j => G i j (β i : ℂ)))
  calc
    _ = functionDegree (fun p : Σ i, Fin (m i) => liftSeries p.1 (coeffSeries (a p.1 p.2))) :=
      h1 ι q β m B a D A hq hβ hind hB hstep hreg
    _ = Cardinal.sum (fun i => functionDegree (fun j => coeffSeries (a i j))) :=
      h2 ι m (fun i j => coeffSeries (a i j))
    _ = _ := congrArg Cardinal.sum (funext fun i =>
      (specializeOne h1 q (β i) (m i) (B i) (a i) (D i) (A i)
        hq (hβ i) (hB i) (hstep i) (hreg i)).symm)

end OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
