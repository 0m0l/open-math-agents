import OMAStatements.S_mo_406910
import Mathlib

open Filter MeasureTheory
open scoped BigOperators Topology

namespace OMA.P406910

open OMA.S_mo_406910

local instance : MeasurableSpace LatticeSpace := borel LatticeSpace

local instance : MeasurableSpace RealGroup := borel RealGroup

/-! ## Basic one-parameter subgroups of SL(2,R) -/

/-- upper unipotent `[[1,x],[0,1]]` -/
def uu (x : ℝ) : RealGroup := ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- lower unipotent `[[1,0],[x,1]]` -/
def ll (x : ℝ) : RealGroup := ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two]⟩

/-- diagonal `diag(exp t, exp (-t))` -/
noncomputable def dd (t : ℝ) : RealGroup :=
  ⟨!![Real.exp t, 0; 0, Real.exp (-t)], by
    simp [Matrix.det_fin_two, ← Real.exp_add]⟩

/-- base point of the quotient -/
def x0 : LatticeSpace := QuotientGroup.mk 1

/-! ## Part HECKE : explicit description of the Hecke points -/

namespace hecke_formula

abbrev IntGroup := Matrix.SpecialLinearGroup (Fin 2) ℤ

lemma eq_mul_of_mk_eq (a b : RealGroup)
    (h : (QuotientGroup.mk a : LatticeSpace) = QuotientGroup.mk b) :
    ∃ γ : IntGroup, (b : Matrix (Fin 2) (Fin 2) ℝ) =
      (a : Matrix (Fin 2) (Fin 2) ℝ) * (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast) := by
  rw [QuotientGroup.eq] at h
  obtain ⟨γ, hγ⟩ := h
  refine ⟨γ, ?_⟩
  have h2 : a * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ = b := by
    rw [hγ]; group
  rw [← h2, Matrix.SpecialLinearGroup.coe_mul]
  rfl

lemma mk_mul_int (g : RealGroup) (γ : IntGroup) :
    (QuotientGroup.mk (g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) : LatticeSpace)
      = QuotientGroup.mk g :=
  QuotientGroup.mk_mul_of_mem g ⟨γ, rfl⟩

lemma coe_A (r x : ℝ) (hr : 0 < r) :
    ((uu x * dd (Real.log r) : RealGroup) : Matrix (Fin 2) (Fin 2) ℝ) = !![r, x * r⁻¹; 0, r⁻¹] := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  have h1 : Real.exp (Real.log r) = r := Real.exp_log hr
  have h2 : Real.exp (-Real.log r) = r⁻¹ := by rw [Real.exp_neg, h1]
  show !![1, x; 0, 1] * !![Real.exp (Real.log r), 0; 0, Real.exp (-Real.log r)] = _
  rw [h1, h2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma coe_D (r : ℝ) (hr : 0 < r) :
    ((dd (-Real.log r) : RealGroup) : Matrix (Fin 2) (Fin 2) ℝ) = !![r⁻¹, 0; 0, r] := by
  have h1 : Real.exp (Real.log r) = r := Real.exp_log hr
  have h2 : Real.exp (-Real.log r) = r⁻¹ := by rw [Real.exp_neg, h1]
  show !![Real.exp (-Real.log r), 0; 0, Real.exp (- -Real.log r)] = _
  rw [neg_neg, h1, h2]


lemma sqrt_facts (p : ℕ) (hp : p.Prime) :
    0 < Real.sqrt p ∧ Real.sqrt p * Real.sqrt p = p := by
  refine ⟨Real.sqrt_pos.2 (by exact_mod_cast hp.pos), Real.mul_self_sqrt (by positivity)⟩

lemma inj_AA (p : ℕ) (hp : p.Prime) (b b' : ℕ) (hb : b < p) (hb' : b' < p)
    (h : (QuotientGroup.mk (uu b * dd (Real.log (Real.sqrt p))) : LatticeSpace) =
      QuotientGroup.mk (uu b' * dd (Real.log (Real.sqrt p)))) : b = b' := by
  obtain ⟨hr, hrr⟩ := sqrt_facts p hp
  set r := Real.sqrt p
  obtain ⟨γ, hγ⟩ := eq_mul_of_mk_eq _ _ h
  rw [coe_A r _ hr, coe_A r _ hr] at hγ
  have e01 := congrFun (congrFun hγ 0) 1
  have e10 := congrFun (congrFun hγ 1) 0
  have e11 := congrFun (congrFun hγ 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e01 e10 e11
  have hr0 : r ≠ 0 := hr.ne'
  have g11 : ((γ 1 1 : ℤ) : ℝ) = 1 := by
    field_simp at e11; linarith
  rw [g11, mul_one] at e01
  have key : (b' : ℝ) = (p : ℝ) * (γ 0 1 : ℤ) + b := by
    calc (b' : ℝ) = (b' * r⁻¹) * r := by field_simp
      _ = (r * ((γ 0 1 : ℤ) : ℝ) + b * r⁻¹) * r := by rw [e01]
      _ = (r * r) * ((γ 0 1 : ℤ) : ℝ) + b := by field_simp
      _ = _ := by rw [hrr]
  have keyZ : (b' : ℤ) = (p : ℤ) * (γ 0 1) + b := by exact_mod_cast key
  rcases lt_trichotomy (γ 0 1) 0 with hneg | hz | hpos
  · nlinarith
  · rw [hz] at keyZ; omega
  · nlinarith

lemma inj_AD (p : ℕ) (hp : p.Prime) (b : ℕ)
    (h : (QuotientGroup.mk (uu b * dd (Real.log (Real.sqrt p))) : LatticeSpace) =
      QuotientGroup.mk (dd (-Real.log (Real.sqrt p)))) : False := by
  obtain ⟨hr, hrr⟩ := sqrt_facts p hp
  set r := Real.sqrt p
  obtain ⟨γ, hγ⟩ := eq_mul_of_mk_eq _ _ h
  rw [coe_A r _ hr, coe_D r hr] at hγ
  have e00 := congrFun (congrFun hγ 0) 0
  have e10 := congrFun (congrFun hγ 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at e00 e10
  have hr0 : r ≠ 0 := hr.ne'
  have g10 : γ 1 0 = 0 := e10.resolve_left hr0
  rw [g10] at e00
  simp at e00
  have key : (1 : ℝ) = (p : ℝ) * (γ 0 0 : ℤ) := by
    calc (1 : ℝ) = r⁻¹ * r := by field_simp
      _ = (r * ((γ 0 0 : ℤ) : ℝ)) * r := by rw [e00]
      _ = (r * r) * ((γ 0 0 : ℤ) : ℝ) := by ring
      _ = _ := by rw [hrr]
  have keyZ : (1 : ℤ) = (p : ℤ) * (γ 0 0) := by exact_mod_cast key
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  rcases lt_trichotomy (γ 0 0) 0 with hneg | hz | hpos
  · nlinarith
  · rw [hz] at keyZ; omega
  · nlinarith


lemma map_entry (γ : IntGroup) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ : RealGroup) :
      Matrix (Fin 2) (Fin 2) ℝ) i j = ((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := rfl

lemma mk_eq_of_mul (g h : RealGroup) (γ : IntGroup)
    (H : (g : Matrix (Fin 2) (Fin 2) ℝ) * (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast) =
      (h : Matrix (Fin 2) (Fin 2) ℝ)) :
    (QuotientGroup.mk g : LatticeSpace) = QuotientGroup.mk h := by
  rw [← mk_mul_int g γ]
  congr 1
  exact Subtype.ext (by rw [Matrix.SpecialLinearGroup.coe_mul]; exact H)

lemma surj (p : ℕ) (hp : p.Prime) (y : LatticeSpace) (hy : y ∈ primeIndexLattices p) :
    (∃ b : ℕ, b < p ∧ y = QuotientGroup.mk (uu b * dd (Real.log (Real.sqrt p)))) ∨
      y = QuotientGroup.mk (dd (-Real.log (Real.sqrt p))) := by
  obtain ⟨hr, hrr⟩ := sqrt_facts p hp
  set r := Real.sqrt p
  have hr0 : r ≠ 0 := hr.ne'
  obtain ⟨g, rfl, hg⟩ := hy
  choose M hM using hg
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe; rwa [Matrix.det_fin_two] at this
  have hgij : ∀ i j, g i j = (M i j : ℝ) / r := by
    intro i j; rw [eq_div_iff hr0, ← hM i j]; ring
  have hMdetR : ((M 0 0 * M 1 1 - M 0 1 * M 1 0 : ℤ) : ℝ) = ((p : ℤ) : ℝ) := by
    push_cast
    rw [← hM, ← hM, ← hM, ← hM]
    linear_combination (r * r) * hdet + hrr
  have hMdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = (p : ℤ) := by exact_mod_cast hMdetR
  have hMdR : ((M 0 0 : ℤ) : ℝ) * (M 1 1 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) = (p : ℝ) := by
    push_cast at hMdetR; exact hMdetR
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  by_cases hcd : (p : ℤ) ∣ M 1 0 ∧ (p : ℤ) ∣ M 1 1
  · obtain ⟨⟨c', hc'⟩, ⟨d', hd'⟩⟩ := hcd
    have h1 : M 0 0 * d' - M 0 1 * c' = 1 := by
      apply mul_left_cancel₀ hp0
      linear_combination hMdet - M 0 0 * hd' + M 0 1 * hc'
    right
    apply mk_eq_of_mul g _ ⟨!![d', -M 0 1; -c', M 0 0], by
      simp [Matrix.det_fin_two]; linear_combination h1⟩
    have hc'R : ((M 1 0 : ℤ) : ℝ) = (p : ℝ) * (c' : ℝ) := by exact_mod_cast hc'
    have hd'R : ((M 1 1 : ℤ) : ℝ) = (p : ℝ) * (d' : ℝ) := by exact_mod_cast hd'
    have h1R : ((M 0 0 : ℤ) : ℝ) * d' - (M 0 1 : ℝ) * c' = 1 := by exact_mod_cast h1
    rw [coe_D r hr]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hgij] <;> field_simp <;>
      first
        | linear_combination h1R
        | linear_combination
        | linear_combination (d' : ℝ) * hc'R - (c' : ℝ) * hd'R
        | linear_combination hMdR - hrr
  · left
    have hG : Int.gcd (M 1 0) (M 1 1) = 1 := by
      have hdvd : ((Int.gcd (M 1 0) (M 1 1) : ℕ) : ℤ) ∣ (p : ℤ) := by
        rw [← hMdet]
        exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
          (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
      rcases hp.eq_one_or_self_of_dvd _ (Int.natCast_dvd_natCast.mp hdvd) with h | h
      · exact h
      · exfalso; apply hcd
        rw [← h]
        exact ⟨Int.gcd_dvd_left _ _, Int.gcd_dvd_right _ _⟩
    have hbez := Int.gcd_eq_gcd_ab (M 1 0) (M 1 1)
    rw [hG] at hbez
    set x := Int.gcdA (M 1 0) (M 1 1)
    set y := Int.gcdB (M 1 0) (M 1 1)
    set e := M 0 0 * x + M 0 1 * y with he
    set k := -(e / (p : ℤ)) with hk
    set β := e % (p : ℤ) with hβ
    have hβe : β = e + p * k := by rw [hβ, hk, Int.emod_def]; ring
    have hpZ : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hβ0 : 0 ≤ β := Int.emod_nonneg _ hp0
    have hβp : β < p := Int.emod_lt_of_pos _ hpZ
    refine ⟨β.toNat, by omega, ?_⟩
    have hβR : (((β.toNat : ℕ) : ℝ)) = (β : ℝ) := by
      have : ((β.toNat : ℕ) : ℤ) = β := Int.toNat_of_nonneg hβ0
      exact_mod_cast this
    rw [hβR]
    apply mk_eq_of_mul g _ ⟨!![M 1 1, M 1 1 * k + x; -M 1 0, -(M 1 0) * k + y], by
      simp [Matrix.det_fin_two]; linear_combination (-1 : ℤ) * hbez⟩
    rw [coe_A r _ hr]
    have hbezR : (1 : ℝ) = (M 1 0 : ℝ) * (x : ℝ) + (M 1 1 : ℝ) * (y : ℝ) := by exact_mod_cast hbez
    have hβeR : (β : ℝ) = (M 0 0 : ℝ) * (x : ℝ) + (M 0 1 : ℝ) * (y : ℝ) + (p : ℝ) * (k : ℝ) := by
      rw [hβe, he]; push_cast; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hgij] <;> field_simp <;>
      first
        | linear_combination
        | linear_combination hMdR - hrr
        | linear_combination (k : ℝ) * hMdR - hβeR
        | linear_combination (-1 : ℝ) * hbezR


lemma smul_x0 (g : RealGroup) : g • x0 = (QuotientGroup.mk g : LatticeSpace) := by
  rw [x0, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]

lemma mem_A (p : ℕ) (hp : p.Prime) (b : ℕ) :
    (QuotientGroup.mk (uu b * dd (Real.log (Real.sqrt p))) : LatticeSpace) ∈
      primeIndexLattices p := by
  obtain ⟨hr, hrr⟩ := sqrt_facts p hp
  refine ⟨_, rfl, ?_⟩
  intro i j
  rw [coe_A _ _ hr]
  have hr0 : Real.sqrt p ≠ 0 := hr.ne'
  fin_cases i <;> fin_cases j
  · exact ⟨p, by simp [hrr]⟩
  · exact ⟨b, by simp; field_simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp; field_simp⟩

lemma mem_D (p : ℕ) (hp : p.Prime) :
    (QuotientGroup.mk (dd (-Real.log (Real.sqrt p))) : LatticeSpace) ∈
      primeIndexLattices p := by
  obtain ⟨hr, hrr⟩ := sqrt_facts p hp
  refine ⟨_, rfl, ?_⟩
  intro i j
  rw [coe_D _ hr]
  have hr0 : Real.sqrt p ≠ 0 := hr.ne'
  fin_cases i <;> fin_cases j
  · exact ⟨1, by simp; field_simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨0, by simp⟩
  · exact ⟨p, by simp [hrr]⟩

/-- the explicit list of Hecke points -/
noncomputable def pt (p : ℕ) (i : Fin (p + 1)) : LatticeSpace :=
  if (i : ℕ) < p then (uu ((i : ℕ) : ℝ) * dd (Real.log (Real.sqrt p))) • x0
  else dd (-Real.log (Real.sqrt p)) • x0

lemma pt_inj (p : ℕ) (hp : p.Prime) : Function.Injective (pt p) := by
  intro i j h
  simp only [pt, smul_x0] at h
  split_ifs at h with hi hj hj
  · exact Fin.ext (inj_AA p hp _ _ hi hj h)
  · exact (inj_AD p hp _ h).elim
  · exact (inj_AD p hp _ h.symm).elim
  · apply Fin.ext; omega

lemma range_pt (p : ℕ) (hp : p.Prime) : Set.range (pt p) = primeIndexLattices p := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    unfold pt
    split_ifs
    · rw [smul_x0]; exact mem_A p hp _
    · rw [smul_x0]; exact mem_D p hp
  · intro hy
    rcases surj p hp y hy with ⟨b, hb, rfl⟩ | rfl
    · exact ⟨⟨b, by omega⟩, by simp [pt, hb, smul_x0]⟩
    · exact ⟨Fin.last p, by simp [pt, smul_x0]⟩

end hecke_formula

/-- the p+1 Hecke points are `uu b * dd s • x0` (b < p) and `dd (-s) • x0`, `s = log √p`. -/
theorem hecke_formula (p : ℕ) (hp : p.Prime) (f : LatticeSpace → ℝ) :
    primeIndexAverage f p =
      ((∑ b ∈ Finset.range p, f ((uu b * dd (Real.log (Real.sqrt p))) • x0)) +
        f (dd (-Real.log (Real.sqrt p)) • x0)) / ((p : ℝ) + 1) := by
  unfold primeIndexAverage
  rw [← hecke_formula.range_pt p hp, tsum_range (fun y => f y) (hecke_formula.pt_inj p hp),
    tsum_fintype, Fin.sum_univ_castSucc, Finset.sum_range]
  congr 2
  · apply Finset.sum_congr rfl
    intro i _
    simp [hecke_formula.pt, i.isLt]
  · simp [hecke_formula.pt]

/-! ## Part MEASURE : the invariant probability measure and its properties -/

/-- `G`-invariant `L²` functions are constant. -/
def InvConst (μ : Measure LatticeSpace) : Prop :=
  ∀ v : LatticeSpace → ℝ, MemLp v 2 μ → (∀ g : RealGroup, (fun x ↦ v (g • x)) =ᵐ[μ] v) →
    ∃ c : ℝ, v =ᵐ[μ] fun _ ↦ c

/-- thickening of the closed horocycle `{uu s • x0}` by small elements of `G` gives a
measure dominated by `μ`. -/
def Thick (μ : Measure LatticeSpace) : Prop :=
  ∀ W ∈ 𝓝 (1 : RealGroup), ∃ κ : Measure RealGroup, IsProbabilityMeasure κ ∧ κ Wᶜ = 0 ∧
    ∃ C : NNReal, ∀ E : Set LatticeSpace, MeasurableSet E →
      ∫⁻ h, ∫⁻ s in Set.Icc (0 : ℝ) 1, E.indicator 1 ((h * uu s) • x0) ∂volume ∂κ ≤ C * μ E

def Good (μ : Measure LatticeSpace) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) ∧
    InvConst μ ∧ Thick μ

namespace EG

/-! Instances on `RealGroup` -/

instance instBorelG : BorelSpace RealGroup := ⟨rfl⟩
instance instBorelX : BorelSpace LatticeSpace := ⟨rfl⟩

instance instLCG : LocallyCompactSpace RealGroup := by
  haveI : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

instance instSCG : SecondCountableTopology RealGroup := by
  haveI : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-- Haar measure on `SL(2,ℝ)`. -/
noncomputable def ν : Measure RealGroup := Measure.haar

instance instHaarν : ν.IsHaarMeasure := by unfold ν; infer_instance
instance instSFν : SigmaFinite ν := by unfold ν; infer_instance
instance instIRν : ν.InnerRegular := by unfold ν; infer_instance

/-! Unimodularity -/

theorem det_eq' (g : RealGroup) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

theorem coe_uu (x : ℝ) : ((uu x : RealGroup) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := rfl
theorem coe_ll (x : ℝ) : ((ll x : RealGroup) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; x, 1] := rfl
theorem coe_dd (x : ℝ) : ((dd x : RealGroup) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![Real.exp x, 0; 0, Real.exp (-x)] := rfl

theorem uu_mul_uu (x y : ℝ) : uu x * uu y = uu (x + y) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_uu, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem ll_mul_ll (x y : ℝ) : ll x * ll y = ll (x + y) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_ll, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

noncomputable def a2 : RealGroup := dd (Real.log 2 / 2)

theorem exp_half_log_two : Real.exp (Real.log 2 / 2) = 2 * Real.exp (-(Real.log 2 / 2)) := by
  rw [show Real.log 2 / 2 = Real.log 2 + -(Real.log 2 / 2) by ring, Real.exp_add,
    Real.exp_log (by norm_num)]
  ring_nf

theorem a2_uu (x : ℝ) : a2 * uu x = uu (2 * x) * a2 := by
  have h := exp_half_log_two
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [a2, coe_dd, coe_uu, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h]; ring

theorem ll_a2 (x : ℝ) : ll x * a2 = a2 * ll (2 * x) := by
  have h := exp_half_log_two
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [a2, coe_dd, coe_ll, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  rw [h]; ring

theorem modChar_pos (g : RealGroup) : 0 < Measure.modularCharacter g :=
  Measure.modularCharacterFun_pos g

theorem eq_one_of_sq {a : NNReal} (ha : 0 < a) (h : a = a * a) : a = 1 := by
  have : a * 1 = a * a := by rw [mul_one]; exact h
  exact (mul_left_cancel₀ ha.ne' this).symm

theorem modChar_uu (x : ℝ) : Measure.modularCharacter (uu x) = 1 := by
  have h1 := congrArg Measure.modularCharacter (a2_uu x)
  simp only [map_mul] at h1
  rw [mul_comm] at h1
  have h2 := mul_right_cancel₀ (modChar_pos a2).ne' h1
  rw [show 2 * x = x + x by ring, ← uu_mul_uu, map_mul] at h2
  exact eq_one_of_sq (modChar_pos _) h2

theorem modChar_ll (x : ℝ) : Measure.modularCharacter (ll x) = 1 := by
  have h1 := congrArg Measure.modularCharacter (ll_a2 x)
  simp only [map_mul] at h1
  rw [mul_comm (Measure.modularCharacter a2)] at h1
  have h2 := mul_right_cancel₀ (modChar_pos a2).ne' h1
  rw [show 2 * x = x + x by ring, ← ll_mul_ll, map_mul] at h2
  exact eq_one_of_sq (modChar_pos _) h2

theorem decomp (g : RealGroup) (hc : g 1 0 ≠ 0) :
    g = uu ((g 0 0 - 1) / g 1 0) * ll (g 1 0) * uu ((g 1 1 - 1) / g 1 0) := by
  have h := det_eq' g
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_uu, coe_ll, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    (try field_simp) <;> first | ring1 | linear_combination h | linear_combination (-1 : ℝ) * h

theorem modChar_eq_one_aux (g : RealGroup) (hc : g 1 0 ≠ 0) :
    Measure.modularCharacter g = 1 := by
  rw [decomp g hc, map_mul, map_mul, modChar_uu, modChar_uu, modChar_ll]; simp

theorem modChar_eq_one (g : RealGroup) : Measure.modularCharacter g = 1 := by
  by_cases hc : g 1 0 = 0
  · have h := det_eq' g
    rw [hc, mul_zero, sub_zero] at h
    have hc' : (g * ll 1) 1 0 ≠ 0 := by
      simp [coe_ll, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hc]
      intro h0; rw [h0] at h; simp at h
    have : g = (g * ll 1) * ll (-1) := by
      rw [mul_assoc, ll_mul_ll]; norm_num
      ext i j; fin_cases i <;> fin_cases j <;> simp [coe_ll]
    rw [this, map_mul, modChar_eq_one_aux _ hc', modChar_ll, mul_one]
  · exact modChar_eq_one_aux g hc

instance instRightInv : ν.IsMulRightInvariant := by
  constructor
  intro g
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul ν g]
  have : Measure.modularCharacterFun g = 1 := modChar_eq_one g
  rw [this, one_smul]

/-! Coordinates `qq g = g⁻¹ • I = Xc g + i Yc g` -/

theorem det_eq (g : RealGroup) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have := g.det_coe
  rwa [Matrix.det_fin_two] at this

theorem den_pos (g : RealGroup) : 0 < g 0 0 ^ 2 + g 1 0 ^ 2 := by
  have h := det_eq g
  by_contra hc
  push_neg at hc
  have h1 : g 0 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)]
  have h2 : g 1 0 = 0 := by nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0)]
  rw [h1, h2] at h
  simp at h

noncomputable def Xc (g : RealGroup) : ℝ :=
  -(g 0 0 * g 0 1 + g 1 0 * g 1 1) / (g 0 0 ^ 2 + g 1 0 ^ 2)

noncomputable def Yc (g : RealGroup) : ℝ := 1 / (g 0 0 ^ 2 + g 1 0 ^ 2)

theorem mul_uu_apply (g : RealGroup) (t : ℝ) :
    (g * uu t) 0 0 = g 0 0 ∧ (g * uu t) 0 1 = g 0 0 * t + g 0 1 ∧
    (g * uu t) 1 0 = g 1 0 ∧ (g * uu t) 1 1 = g 1 0 * t + g 1 1 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  simp [uu, Matrix.mul_apply, Fin.sum_univ_two]

theorem mul_dd_apply (g : RealGroup) (t : ℝ) :
    (g * dd t) 0 0 = g 0 0 * Real.exp t ∧ (g * dd t) 0 1 = g 0 1 * Real.exp (-t) ∧
    (g * dd t) 1 0 = g 1 0 * Real.exp t ∧ (g * dd t) 1 1 = g 1 1 * Real.exp (-t) := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  simp [dd, Matrix.mul_apply, Fin.sum_univ_two]

theorem Xc_mul_uu (g : RealGroup) (t : ℝ) : Xc (g * uu t) = Xc g - t := by
  obtain ⟨h1, h2, h3, h4⟩ := mul_uu_apply g t
  have := den_pos g
  simp only [Xc, h1, h2, h3, h4]
  field_simp
  ring

theorem Yc_mul_uu (g : RealGroup) (t : ℝ) : Yc (g * uu t) = Yc g := by
  obtain ⟨h1, h2, h3, h4⟩ := mul_uu_apply g t
  simp only [Yc, h1, h3]

theorem exp_neg_two_mul (t : ℝ) : Real.exp (-2 * t) = (Real.exp t ^ 2)⁻¹ := by
  rw [← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf

theorem Xc_mul_dd (g : RealGroup) (t : ℝ) : Xc (g * dd t) = Xc g * Real.exp (-2 * t) := by
  obtain ⟨h1, h2, h3, h4⟩ := mul_dd_apply g t
  have := den_pos g
  have he := Real.exp_pos t
  simp only [Xc, h1, h2, h3, h4, exp_neg_two_mul, Real.exp_neg]
  field_simp

theorem Yc_mul_dd (g : RealGroup) (t : ℝ) : Yc (g * dd t) = Yc g * Real.exp (-2 * t) := by
  obtain ⟨h1, h2, h3, h4⟩ := mul_dd_apply g t
  have := den_pos g
  have he := Real.exp_pos t
  simp only [Yc, h1, h3, exp_neg_two_mul]
  field_simp

theorem continuous_Xc : Continuous Xc := by
  unfold Xc
  exact Continuous.div (by fun_prop) (by fun_prop) (fun g => (den_pos g).ne')

theorem continuous_Yc : Continuous Yc := by
  unfold Yc
  exact Continuous.div (by fun_prop) (by fun_prop) (fun g => (den_pos g).ne')

theorem Yc_pos (g : RealGroup) : 0 < Yc g := by
  unfold Yc; have := den_pos g; positivity

noncomputable def qq (g : RealGroup) : UpperHalfPlane := g⁻¹ • UpperHalfPlane.I

theorem coe_qq (g : RealGroup) : (qq g : ℂ) =
    ((g 1 1 : ℂ) * Complex.I - g 0 1) / (-(g 1 0 : ℂ) * Complex.I + g 0 0) := by
  rw [qq, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  ring

theorem qq_re (g : RealGroup) : (qq g).re = Xc g := by
  rw [← UpperHalfPlane.coe_re, coe_qq]
  have := den_pos g
  simp [Complex.div_re, Complex.normSq_apply, Xc]
  field_simp
  ring

theorem qq_im (g : RealGroup) : (qq g).im = Yc g := by
  rw [← UpperHalfPlane.coe_im, coe_qq]
  have := den_pos g
  have h := det_eq g
  simp [Complex.div_im, Complex.normSq_apply, Yc]
  field_simp
  linear_combination h

theorem smul_map_int (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : UpperHalfPlane) :
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) • z = γ • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

theorem qq_mul (g : RealGroup) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    qq (g * Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ) = γ⁻¹ • qq g := by
  rw [qq, qq, mul_inv_rev, mul_smul, ← map_inv, smul_map_int]

theorem mem_fdo_iff (g : RealGroup) :
    qq g ∈ ModularGroup.fdo ↔ 1 < Xc g ^ 2 + Yc g ^ 2 ∧ |Xc g| < 1 / 2 := by
  simp only [ModularGroup.fdo, Set.mem_ofPred_eq, Complex.normSq_apply, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im, qq_re, qq_im, sq]

theorem mem_fd_iff (g : RealGroup) :
    qq g ∈ ModularGroup.fd ↔ 1 ≤ Xc g ^ 2 + Yc g ^ 2 ∧ |Xc g| ≤ 1 / 2 := by
  simp only [ModularGroup.fd, Set.mem_ofPred_eq, Complex.normSq_apply, UpperHalfPlane.coe_re,
    UpperHalfPlane.coe_im, qq_re, qq_im, sq]


/-! The fundamental domain -/

def FD : Set RealGroup :=
  {g | 1 < Xc g ^ 2 + Yc g ^ 2 ∧ |Xc g| < 1 / 2 ∧ (0 < g 0 0 ∨ (g 0 0 = 0 ∧ 0 < g 1 0))}

theorem measurableSet_FD : MeasurableSet FD := by
  have hX := continuous_Xc.measurable
  have hY := continuous_Yc.measurable
  have h00 : Measurable fun g : RealGroup => g 0 0 := by
    apply Continuous.measurable; fun_prop
  have h10 : Measurable fun g : RealGroup => g 1 0 := by
    apply Continuous.measurable; fun_prop
  exact (measurableSet_lt measurable_const
      ((continuous_Xc.pow 2).add (continuous_Yc.pow 2)).measurable).inter
    ((measurableSet_lt continuous_Xc.abs.measurable measurable_const).inter
      ((measurableSet_lt measurable_const h00).union
        ((measurableSet_eq_fun h00 measurable_const).inter (measurableSet_lt measurable_const h10))))

theorem null_of_family (A : ℝ → Set RealGroup) (hm : ∀ t, MeasurableSet (A t))
    (hd : Pairwise (Function.onFun Disjoint A)) (he : ∀ t, ν (A t) = ν (A 0)) (t : ℝ) : ν (A t) = 0 := by
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) hm hd
  rw [he]
  by_contra h
  have hpos : 0 < ν (A 0) := pos_iff_ne_zero.mpr h
  apply Cardinal.not_countable_real
  refine hc.mono fun s _ => ?_
  simp only [Set.mem_ofPred_eq]
  rw [he]; exact hpos

theorem null_level_X (c : ℝ) : ν {g | Xc g = c} = 0 := by
  refine null_of_family (fun t => {g | Xc g = t}) (fun t => ?_) ?_ (fun t => ?_) c
  · exact measurableSet_eq_fun continuous_Xc.measurable measurable_const
  · intro s t hst
    rw [Function.onFun, Set.disjoint_left]
    intro g h1 h2
    exact hst (h1.symm.trans h2)
  · have : {g | Xc g = t} = (fun h => h * uu t) ⁻¹' {g | Xc g = 0} := by
      ext g; simp [Xc_mul_uu, sub_eq_zero]
    rw [this, measure_preimage_mul_right]

theorem null_level_N : ν {g | Xc g ^ 2 + Yc g ^ 2 = 1} = 0 := by
  have := null_of_family (fun t => {g | Xc g ^ 2 + Yc g ^ 2 = Real.exp (4 * t)}) (fun t => ?_) ?_
    (fun t => ?_) 0
  · simpa using this
  · exact measurableSet_eq_fun ((continuous_Xc.pow 2).add (continuous_Yc.pow 2)).measurable
      measurable_const
  · intro s t hst
    rw [Function.onFun, Set.disjoint_left]
    intro g h1 h2
    have h3 : Real.exp (4 * s) = Real.exp (4 * t) := h1.symm.trans h2
    rw [Real.exp_eq_exp] at h3
    exact hst (by linarith)
  · have : {g | Xc g ^ 2 + Yc g ^ 2 = Real.exp (4 * t)} =
        (fun h => h * dd t) ⁻¹' {g | Xc g ^ 2 + Yc g ^ 2 = Real.exp (4 * 0)} := by
      ext g
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Xc_mul_dd, Yc_mul_dd, mul_zero, Real.exp_zero]
      have e1 : Real.exp (-2 * t) ^ 2 * Real.exp (4 * t) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; simp
      constructor
      · intro h
        linear_combination (Real.exp (-2 * t) ^ 2) * h + e1
      · intro h
        linear_combination (-(Xc g ^ 2 + Yc g ^ 2)) * e1 + Real.exp (4 * t) * h
    rw [this, measure_preimage_mul_right]

instance instCountableSL2Z : Countable (Matrix.SpecialLinearGroup (Fin 2) ℤ) := by
  haveI : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact inferInstanceAs (Countable (Subtype _))

instance instCountableΓ : Countable integralSubgroup :=
  (MonoidHom.rangeRestrict_surjective
    (Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ))).countable

instance instCountableΓop : Countable integralSubgroup.op := by
  refine Function.Injective.countable (f := fun x : integralSubgroup.op =>
    (⟨x.1.unop, Subgroup.mem_op.mp x.2⟩ : integralSubgroup)) ?_
  intro x y h
  apply Subtype.ext
  apply MulOpposite.unop_injective
  exact congrArg Subtype.val h

/-- the embedding of `SL(2,ℤ)` -/
noncomputable abbrev ιZ : Matrix.SpecialLinearGroup (Fin 2) ℤ →* RealGroup :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

noncomputable def opElt (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : integralSubgroup.op :=
  ⟨MulOpposite.op (ιZ δ), Subgroup.mem_op.mpr ⟨δ, rfl⟩⟩

theorem opElt_smul (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (g : RealGroup) :
    opElt δ • g = g * ιZ δ := rfl

theorem op_smul (γ : integralSubgroup.op) (g : RealGroup) : γ • g = g * γ.1.unop := rfl

theorem mul_negone_apply (g : RealGroup) (i j : Fin 2) : (g * ιZ (-1)) i j = - g i j := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg]

theorem Xc_neg (g : RealGroup) : Xc (g * ιZ (-1)) = Xc g := by
  simp only [Xc, mul_negone_apply]; ring_nf

theorem Yc_neg (g : RealGroup) : Yc (g * ιZ (-1)) = Yc g := by
  simp only [Yc, mul_negone_apply]; ring_nf

theorem sign_or (g : RealGroup) : (0 < g 0 0 ∨ (g 0 0 = 0 ∧ 0 < g 1 0)) ∨
    (0 < (g * ιZ (-1)) 0 0 ∨ ((g * ιZ (-1)) 0 0 = 0 ∧ 0 < (g * ιZ (-1)) 1 0)) := by
  simp only [mul_negone_apply]
  have := den_pos g
  rcases lt_trichotomy (g 0 0) 0 with h | h | h
  · right; left; linarith
  · rcases lt_trichotomy (g 1 0) 0 with h' | h' | h'
    · right; right; exact ⟨by rw [h]; simp, by linarith⟩
    · rw [h, h'] at this; simp at this
    · left; right; exact ⟨h, h'⟩
  · left; left; exact h

theorem sign_not_both (g : RealGroup) (h1 : 0 < g 0 0 ∨ (g 0 0 = 0 ∧ 0 < g 1 0))
    (h2 : 0 < (g * ιZ (-1)) 0 0 ∨ ((g * ιZ (-1)) 0 0 = 0 ∧ 0 < (g * ιZ (-1)) 1 0)) : False := by
  simp only [mul_negone_apply] at h2
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩ <;> linarith

theorem isFD : IsFundamentalDomain integralSubgroup.op FD ν where
  nullMeasurableSet := measurableSet_FD.nullMeasurableSet
  ae_covers := by
    set Zb : Set RealGroup :=
      {g | Xc g = 1 / 2} ∪ {g | Xc g = -(1 / 2)} ∪ {g | Xc g ^ 2 + Yc g ^ 2 = 1} with hZb
    have hZ : ν Zb = 0 := by
      refine measure_union_null (measure_union_null (null_level_X _) (null_level_X _)) null_level_N
    have hbad : ν (⋃ δ : Matrix.SpecialLinearGroup (Fin 2) ℤ, (fun h => h * ιZ δ) ⁻¹' Zb) = 0 := by
      refine measure_iUnion_null fun δ => ?_
      rw [measure_preimage_mul_right]; exact hZ
    refine measure_mono_null (fun g hg => ?_) hbad
    obtain ⟨δ, hδ⟩ := ModularGroup.exists_smul_mem_fd (qq g)
    set h := g * ιZ δ⁻¹ with hh
    have hq : qq h = δ • qq g := by rw [hh, qq_mul, inv_inv]
    rw [← hq, mem_fd_iff] at hδ
    by_contra hnot
    have hhZ : h ∉ Zb := fun hz => hnot (Set.mem_iUnion.mpr ⟨δ⁻¹, hz⟩)
    simp only [hZb, Set.mem_union, Set.mem_ofPred_eq, not_or] at hhZ
    obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hhZ
    have hlt : 1 < Xc h ^ 2 + Yc h ^ 2 := lt_of_le_of_ne hδ.1 (Ne.symm hz3)
    have habs : |Xc h| < 1 / 2 := by
      rcases lt_or_eq_of_le hδ.2 with h' | h'
      · exact h'
      · exfalso
        rcases abs_eq (by norm_num : (0:ℝ) ≤ 1 / 2) |>.mp h' with h'' | h''
        · exact hz1 h''
        · exact hz2 h''
    rcases sign_or h with hs | hs
    · exact hg ⟨opElt δ⁻¹, hlt, habs, hs⟩
    · refine hg ⟨opElt (δ⁻¹ * (-1)), ?_⟩
      rw [opElt_smul, map_mul, ← mul_assoc]
      exact ⟨by rw [Xc_neg, Yc_neg]; exact hlt, by rw [Xc_neg]; exact habs, hs⟩
  aedisjoint := by
    intro γ₁ γ₂ hne
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr ?_)
    rintro x ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, he⟩
    obtain ⟨δ₁, hδ₁⟩ := Subgroup.mem_op.mp γ₁.2
    obtain ⟨δ₂, hδ₂⟩ := Subgroup.mem_op.mp γ₂.2
    simp only [op_smul] at he
    rw [← hδ₁, ← hδ₂] at he
    have hf : f₂ = f₁ * ιZ (δ₁ * δ₂⁻¹) := by
      rw [map_mul, map_inv, ← mul_assoc, ← he]; group
    have hq : qq f₂ = (δ₁ * δ₂⁻¹)⁻¹ • qq f₁ := by rw [hf, qq_mul]
    have h1 : qq f₁ ∈ ModularGroup.fdo := (mem_fdo_iff f₁).mpr ⟨hf₁.1, hf₁.2.1⟩
    have h2 : (δ₁ * δ₂⁻¹)⁻¹ • qq f₁ ∈ ModularGroup.fdo := by
      rw [← hq]; exact (mem_fdo_iff f₂).mpr ⟨hf₂.1, hf₂.2.1⟩
    rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo h1 h2 with h | h
    · apply hne
      have : δ₁ = δ₂ := by
        have := inv_eq_one.mp h
        exact mul_inv_eq_one.mp this
      apply Subtype.ext
      apply MulOpposite.unop_injective
      rw [← hδ₁, ← hδ₂, this]
    · have h' : δ₁ * δ₂⁻¹ = -1 := by
        rw [← inv_inv (δ₁ * δ₂⁻¹), h]; simp
      rw [h'] at hf
      apply sign_not_both f₁ hf₁.2.2
      rw [← hf]; exact hf₂.2.2

/-! Finite volume -/

theorem isCompact_box (R : ℝ) : IsCompact {g : RealGroup | ∀ i j, |g i j| ≤ R} := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Set.Icc (-R) R : Set (Fin 2 → Fin 2 → ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have := Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
    (K := (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Set.Icc (-R) R : Set (Fin 2 → Fin 2 → ℝ))) hK
  have e : {g : RealGroup | ∀ i j, |g i j| ≤ R} = Subtype.val ⁻¹'
      (Set.pi Set.univ fun _ : Fin 2 => Set.pi Set.univ fun _ : Fin 2 =>
      Set.Icc (-R) R : Set (Fin 2 → Fin 2 → ℝ)) := by
    ext g
    constructor
    · intro h i _ j _; exact abs_le.mp (h i j)
    · intro h i j; exact abs_le.mpr (h i (Set.mem_univ _) j (Set.mem_univ _))
  rw [e]; exact this

theorem entry01 (g : RealGroup) : g 0 1 = -g 0 0 * Xc g - g 1 0 * Yc g := by
  have h := det_eq g
  have hd := den_pos g
  simp only [Xc, Yc]
  field_simp
  linear_combination (-(g 1 0)) * h

theorem entry11 (g : RealGroup) : g 1 1 = -g 1 0 * Xc g + g 0 0 * Yc g := by
  have h := det_eq g
  have hd := den_pos g
  simp only [Xc, Yc]
  field_simp
  linear_combination (g 0 0) * h

theorem den_eq (g : RealGroup) : g 0 0 ^ 2 + g 1 0 ^ 2 = 1 / Yc g := by
  simp [Yc]

def B0 : Set RealGroup := {g | |Xc g| ≤ 5 ∧ 1 ≤ Yc g ∧ Yc g ≤ Real.exp 1}

theorem B0_subset : B0 ⊆ {g : RealGroup | ∀ i j, |g i j| ≤ 10} := by
  rintro g ⟨hX, hY1, hY2⟩
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hd := den_eq g
  have hYp := Yc_pos g
  have h1 : g 0 0 ^ 2 + g 1 0 ^ 2 ≤ 1 := by
    rw [hd, div_le_one hYp]; exact hY1
  have ha : |g 0 0| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (g 1 0), sq_nonneg (g 0 0 + 1),
      sq_nonneg (g 0 0 - 1)]
  have hc : |g 1 0| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (g 0 0), sq_nonneg (g 1 0 + 1),
      sq_nonneg (g 1 0 - 1)]
  have hY' : |Yc g| ≤ 3 := by rw [abs_of_pos hYp]; linarith
  have key : ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 → |u * Xc g + v * Yc g| ≤ 10 := by
    intro u v hu hv
    calc |u * Xc g + v * Yc g| ≤ |u * Xc g| + |v * Yc g| := abs_add_le _ _
      _ = |u| * |Xc g| + |v| * |Yc g| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 5 + 1 * 3 := by
        gcongr
      _ ≤ 10 := by norm_num
  intro i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue]; linarith
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]
    rw [entry01, show -g 0 0 * Xc g - g 1 0 * Yc g = (-g 0 0) * Xc g + (-g 1 0) * Yc g by ring]
    exact key _ _ (by rwa [abs_neg]) (by rwa [abs_neg])
  · simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one]; linarith
  · simp only [Fin.isValue, Fin.mk_one]
    rw [entry11]
    exact key _ _ (by rwa [abs_neg]) ha

theorem measurableSet_strip (a b c d : ℝ) :
    MeasurableSet {g : RealGroup | a ≤ Xc g ∧ Xc g ≤ b ∧ c ≤ Yc g ∧ Yc g ≤ d} := by
  have hX := continuous_Xc.measurable
  have hY := continuous_Yc.measurable
  exact (measurableSet_le measurable_const hX).inter ((measurableSet_le hX measurable_const).inter
    ((measurableSet_le measurable_const hY).inter (measurableSet_le hY measurable_const)))

theorem measurableSet_strip' (δ c d : ℝ) :
    MeasurableSet {g : RealGroup | |Xc g| ≤ δ ∧ c ≤ Yc g ∧ Yc g ≤ d} := by
  have hX := continuous_Xc.measurable
  have hY := continuous_Yc.measurable
  exact (measurableSet_le hX.abs measurable_const).inter
    ((measurableSet_le measurable_const hY).inter (measurableSet_le hY measurable_const))

theorem vol_B0_lt_top : ν B0 < ⊤ :=
  lt_of_le_of_lt (measure_mono B0_subset) (isCompact_box 10).measure_lt_top

theorem vol_strip (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    ν {g | |Xc g| ≤ δ ∧ 1 ≤ Yc g ∧ Yc g ≤ Real.exp 1} ≤ ENNReal.ofReal δ * ν B0 := by
  set T := {g : RealGroup | |Xc g| ≤ δ ∧ 1 ≤ Yc g ∧ Yc g ≤ Real.exp 1} with hT
  set M := ⌈1 / δ⌉₊ with hM
  have hM1 : 1 / δ ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  set A : ℕ → Set RealGroup := fun m => (fun h => h * uu (3 * δ * m)) ⁻¹' T with hA
  have hAm : ∀ m, A m = {g | |Xc g - 3 * δ * m| ≤ δ ∧ 1 ≤ Yc g ∧ Yc g ≤ Real.exp 1} := by
    intro m; ext g; simp [hA, hT, Xc_mul_uu, Yc_mul_uu]
  have hmeasT : MeasurableSet T := measurableSet_strip' _ _ _
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range M)) A := by
    intro m _ n _ hmn
    rw [Function.onFun, Set.disjoint_left]
    intro g h1 h2
    rw [hAm] at h1 h2
    have e1 := abs_le.mp h1.1
    have e2 := abs_le.mp h2.1
    rcases lt_or_gt_of_ne hmn with h | h
    · have : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      nlinarith
    · have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      nlinarith
  have hsub : (⋃ m ∈ Finset.range M, A m) ⊆ B0 := by
    intro g hg
    simp only [Set.mem_iUnion, Finset.mem_range] at hg
    obtain ⟨m, hm, hg⟩ := hg
    rw [hAm] at hg
    have e := abs_le.mp hg.1
    have hm' : (m : ℝ) + 1 ≤ M := by exact_mod_cast hm
    have h3 : δ * M < 1 + δ := by
      have := mul_lt_mul_of_pos_left hM2 hδ
      rwa [mul_add, mul_one_div_cancel hδ.ne', mul_one] at this
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, hg.2⟩
    · have : (0 : ℝ) ≤ m := by positivity
      nlinarith
    · nlinarith
  have hsum : (M : ENNReal) * ν T ≤ ν B0 := by
    calc (M : ENNReal) * ν T = ∑ m ∈ Finset.range M, ν (A m) := by
          simp [hA, measure_preimage_mul_right]
      _ = ν (⋃ m ∈ Finset.range M, A m) :=
          (measure_biUnion_finset hdisj fun m _ => hmeasT.preimage (measurable_mul_const _)).symm
      _ ≤ ν B0 := measure_mono hsub
  have hone : (1 : ENNReal) ≤ ENNReal.ofReal δ * M := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have := mul_le_mul_of_nonneg_left hM1 hδ.le
    rwa [mul_one_div_cancel hδ.ne'] at this
  calc ν T = 1 * ν T := (one_mul _).symm
    _ ≤ (ENNReal.ofReal δ * M) * ν T := by gcongr
    _ = ENNReal.ofReal δ * (M * ν T) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal δ * ν B0 := by gcongr

def piece (j : ℕ) : Set RealGroup :=
  {g | |Xc g| ≤ 1 / 2 ∧ Real.exp ((j : ℝ) - 1) ≤ Yc g ∧ Yc g ≤ Real.exp j}

theorem vol_piece (j : ℕ) : ν (piece j) ≤ ENNReal.ofReal (Real.exp (1 - (j : ℝ)) / 2) * ν B0 := by
  set t : ℝ := ((j : ℝ) - 1) / 2
  have ht : Real.exp (-2 * t) = Real.exp (1 - (j : ℝ)) := by congr 1; ring
  have hsub : piece j ⊆ (fun h => h * dd t) ⁻¹'
      {g | |Xc g| ≤ Real.exp (1 - (j : ℝ)) / 2 ∧ 1 ≤ Yc g ∧ Yc g ≤ Real.exp 1} := by
    rintro g ⟨h1, h2, h3⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Xc_mul_dd, Yc_mul_dd, ht]
    have hp : 0 < Real.exp (1 - (j : ℝ)) := Real.exp_pos _
    have e1 : Real.exp ((j : ℝ) - 1) * Real.exp (1 - (j : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have e2 : Real.exp (j : ℝ) * Real.exp (1 - (j : ℝ)) = Real.exp 1 := by
      rw [← Real.exp_add]; congr 1; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos hp]
      nlinarith
    · have := mul_le_mul_of_nonneg_right h2 hp.le; rwa [e1] at this
    · have := mul_le_mul_of_nonneg_right h3 hp.le; rwa [e2] at this
  calc ν (piece j) ≤ ν ((fun h => h * dd t) ⁻¹'
      {g | |Xc g| ≤ Real.exp (1 - (j : ℝ)) / 2 ∧ 1 ≤ Yc g ∧ Yc g ≤ Real.exp 1}) := measure_mono hsub
    _ = ν {g | |Xc g| ≤ Real.exp (1 - (j : ℝ)) / 2 ∧ 1 ≤ Yc g ∧ Yc g ≤ Real.exp 1} :=
        measure_preimage_mul_right _ _ _
    _ ≤ _ := by
      apply vol_strip _ (by positivity)
      have : Real.exp (1 - (j : ℝ)) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by
        have : (0 : ℝ) ≤ j := by positivity
        linarith)
      have := Real.exp_one_lt_d9
      linarith

theorem FD_subset_pieces : FD ⊆ ⋃ j : ℕ, piece j := by
  rintro g ⟨hN, hX, -⟩
  have hY := Yc_pos g
  have hX2 : Xc g ^ 2 < 1 / 4 := by
    have := abs_lt.mp hX
    nlinarith
  have hY2 : 1 / 2 < Yc g := by nlinarith
  have he : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    have := Real.exp_one_gt_d9
    rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  set j := ⌈Real.log (Yc g)⌉₊ with hj
  refine Set.mem_iUnion.mpr ⟨j, hX.le, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, zero_sub]; linarith
    · have hlog : 0 < Real.log (Yc g) := Nat.ceil_pos.mp h0
      have : (j : ℝ) < Real.log (Yc g) + 1 := Nat.ceil_lt_add_one hlog.le
      calc Real.exp ((j : ℝ) - 1) ≤ Real.exp (Real.log (Yc g)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = Yc g := Real.exp_log hY
  · calc Yc g = Real.exp (Real.log (Yc g)) := (Real.exp_log hY).symm
      _ ≤ Real.exp j := Real.exp_le_exp.mpr (Nat.le_ceil _)

theorem vol_FD_lt_top : ν FD < ⊤ := by
  have hr : ENNReal.ofReal (Real.exp (-1)) < 1 := by
    rw [ENNReal.ofReal_lt_one]; rw [Real.exp_lt_one_iff]; norm_num
  have hterm : ∀ j : ℕ, ENNReal.ofReal (Real.exp (1 - (j : ℝ)) / 2) =
      ENNReal.ofReal (Real.exp 1 / 2) * ENNReal.ofReal (Real.exp (-1)) ^ j := by
    intro j
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
      ← Real.exp_nat_mul]
    congr 1
    rw [div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
  calc ν FD ≤ ν (⋃ j : ℕ, piece j) := measure_mono FD_subset_pieces
    _ ≤ ∑' j : ℕ, ν (piece j) := measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (Real.exp (1 - (j : ℝ)) / 2) * ν B0 :=
        ENNReal.tsum_le_tsum vol_piece
    _ = ENNReal.ofReal (Real.exp 1 / 2) * (∑' j : ℕ, ENNReal.ofReal (Real.exp (-1)) ^ j) * ν B0 := by
        simp_rw [hterm]; rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_) vol_B0_lt_top
        simp [hr]

theorem Xc_one : Xc 1 = 0 := by simp [Xc]
theorem Yc_one : Yc 1 = 1 := by simp [Yc]

theorem vol_FD_pos : 0 < ν FD := by
  set U : Set RealGroup := {g | 1 < Xc g ^ 2 + Yc g ^ 2 ∧ |Xc g| < 1 / 2 ∧ 0 < g 0 0} with hU
  have hUo : IsOpen U := by
    have h00 : Continuous fun g : RealGroup => g 0 0 := by fun_prop
    exact (isOpen_lt continuous_const ((continuous_Xc.pow 2).add (continuous_Yc.pow 2))).inter
      ((isOpen_lt continuous_Xc.abs continuous_const).inter (isOpen_lt continuous_const h00))
  have hmem : dd (-1) ∈ U := by
    have hx := Xc_mul_dd 1 (-1)
    have hy := Yc_mul_dd 1 (-1)
    rw [one_mul] at hx hy
    rw [Xc_one] at hx
    rw [Yc_one] at hy
    refine ⟨?_, ?_, ?_⟩
    · rw [hx, hy]
      have : (1 : ℝ) < Real.exp (-2 * -1) := Real.one_lt_exp_iff.mpr (by norm_num)
      nlinarith
    · rw [hx]; norm_num
    · show 0 < (dd (-1) : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [coe_dd]; simp [Real.exp_pos]
  have hsub : U ⊆ FD := fun g ⟨h1, h2, h3⟩ => ⟨h1, h2, Or.inl h3⟩
  exact lt_of_lt_of_le (hUo.measure_pos ν ⟨_, hmem⟩) (measure_mono hsub)

/-! The quotient measure -/

noncomputable def μ0 : Measure LatticeSpace :=
  (ν FD)⁻¹ • (ν.restrict FD).map (QuotientGroup.mk : RealGroup → LatticeSpace)

theorem measurable_mk : Measurable (QuotientGroup.mk : RealGroup → LatticeSpace) :=
  Continuous.measurable QuotientGroup.continuous_mk

theorem μ0_apply (A : Set LatticeSpace) (hA : MeasurableSet A) :
    μ0 A = (ν FD)⁻¹ * ν ((QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' A ∩ FD) := by
  rw [μ0, Measure.smul_apply, Measure.map_apply measurable_mk hA,
    Measure.restrict_apply (measurable_mk hA), smul_eq_mul]

theorem prob : IsProbabilityMeasure μ0 := ⟨by
  rw [μ0_apply _ MeasurableSet.univ, Set.preimage_univ, Set.univ_inter]
  exact ENNReal.inv_mul_cancel vol_FD_pos.ne' vol_FD_lt_top.ne⟩

theorem preimage_inv (A : Set LatticeSpace) (γ : integralSubgroup.op) :
    (fun x => γ • x) ⁻¹' ((QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' A) =
      (QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' A := by
  ext x
  simp only [Set.mem_preimage, op_smul]
  rw [QuotientGroup.mk_mul_of_mem x (Subgroup.mem_op.mp γ.2)]

theorem inv (g : RealGroup) : Measure.map (fun y : LatticeSpace ↦ g • y) μ0 = μ0 := by
  ext A hA
  rw [Measure.map_apply (measurable_const_smul g) hA, μ0_apply _ (measurable_const_smul g hA),
    μ0_apply _ hA]
  congr 1
  have h1 : (QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' ((fun y => g • y) ⁻¹' A) =
      (fun x => g * x) ⁻¹' ((QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' A) := by
    ext x; rfl
  rw [h1]
  have h2 : (fun x => g * x) ⁻¹' ((QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' A) ∩ FD =
      (fun x => g * x) ⁻¹' ((QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' A ∩
        (fun x => g⁻¹ • x) ⁻¹' FD) := by
    ext x; simp
  rw [h2, measure_preimage_mul, Set.preimage_smul_inv]
  exact (isFD.measure_set_eq (isFD.smul_of_comm g) (measurable_mk hA) (preimage_inv A)).symm

theorem null_pullback (A : Set LatticeSpace) (hA : MeasurableSet A) (h : μ0 A = 0) :
    ν ((QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' A) = 0 := by
  rw [μ0_apply _ hA, mul_eq_zero] at h
  rcases h with h | h
  · exact absurd h (ENNReal.inv_ne_zero.mpr vol_FD_lt_top.ne)
  · refine isFD.measure_zero_of_invariant _ (fun γ => ?_) h
    rw [← Set.preimage_smul_inv]; exact preimage_inv A γ⁻¹

theorem ν_ne_zero : ν ≠ 0 := by
  intro h
  have := vol_FD_pos
  rw [h] at this
  simp at this

theorem invConst : InvConst μ0 := by
  intro v hv hinv
  have hvm := hv.1
  set w := hvm.mk v with hw_def
  have hw : StronglyMeasurable w := hvm.stronglyMeasurable_mk
  have hvw : v =ᵐ[μ0] w := hvm.ae_eq_mk
  have hmp : ∀ g : RealGroup, MeasurePreserving (fun y : LatticeSpace => g • y) μ0 μ0 :=
    fun g => ⟨measurable_const_smul g, inv g⟩
  have hwinv : ∀ g : RealGroup, (fun x => w (g • x)) =ᵐ[μ0] w := by
    intro g
    have h1 : (fun x => v (g • x)) =ᵐ[μ0] (fun x => w (g • x)) :=
      (hmp g).quasiMeasurePreserving.ae_eq hvw
    exact h1.symm.trans ((hinv g).trans hvw)
  set W : RealGroup → ℝ := fun h => w (QuotientGroup.mk h) with hW_def
  have hWm : Measurable W := hw.measurable.comp measurable_mk
  have hW : ∀ g : RealGroup, ν {h | W (g * h) ≠ W h} = 0 := by
    intro g
    have hm : MeasurableSet {x : LatticeSpace | w (g • x) ≠ w x} :=
      (measurableSet_eq_fun (hw.measurable.comp (measurable_const_smul g)) hw.measurable).compl
    have h0 : μ0 {x : LatticeSpace | w (g • x) ≠ w x} = 0 := hwinv g
    exact null_pullback _ hm h0
  set S : Set (RealGroup × RealGroup) := {p | W (p.2 * p.1) ≠ W p.1} with hS_def
  have hSm : MeasurableSet S :=
    (measurableSet_eq_fun (hWm.comp (measurable_snd.mul measurable_fst))
      (hWm.comp measurable_fst)).compl
  have hS : (ν.prod ν) S = 0 := by
    rw [Measure.prod_apply_symm hSm]
    have : ∀ y : RealGroup, ν ((fun x => (x, y)) ⁻¹' S) = 0 := fun y => hW y
    simp [this]
  have hae := Measure.measure_ae_null_of_prod_null hS
  haveI : (ae ν).NeBot := ae_neBot.mpr ν_ne_zero
  obtain ⟨h0, hh0⟩ := hae.exists
  refine ⟨W h0, ?_⟩
  have hc : ν {g | W g ≠ W h0} = 0 := by
    rw [← measure_preimage_mul_right ν h0]
    exact hh0
  have hmc : MeasurableSet {x : LatticeSpace | w x ≠ W h0} :=
    (measurableSet_eq_fun hw.measurable measurable_const).compl
  have hμ : μ0 {x : LatticeSpace | w x ≠ W h0} = 0 := by
    rw [μ0_apply _ hmc]
    apply mul_eq_zero_of_right
    exact measure_mono_null Set.inter_subset_left hc
  exact hvw.trans hμ

theorem exists_entry_bound (S : Set RealGroup) (hS : IsCompact S) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ g ∈ S, ∀ i j, |g i j| ≤ R := by
  have hf : Continuous fun g : RealGroup => |g 0 0| + |g 0 1| + |g 1 0| + |g 1 1| := by fun_prop
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun g hg i j => ?_⟩
  have h1 := hC g hg
  rw [Real.norm_eq_abs] at h1
  have h4 : |g i j| ≤ |g 0 0| + |g 0 1| + |g 1 0| + |g 1 1| := by
    have := abs_nonneg (g 0 0); have := abs_nonneg (g 0 1)
    have := abs_nonneg (g 1 0); have := abs_nonneg (g 1 1)
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  calc |g i j| ≤ _ := h4
    _ ≤ |(|g 0 0| + |g 0 1| + |g 1 0| + |g 1 1|)| := le_abs_self _
    _ ≤ C := h1
    _ ≤ max C 0 := le_max_left _ _

theorem inv_entry_bound (s : RealGroup) (R : ℝ) (hs : ∀ i j, |s i j| ≤ R) (i j : Fin 2) :
    |s⁻¹ i j| ≤ R := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [abs_neg, hs]

theorem inv_mul_bound (s t : RealGroup) (R : ℝ) (hR : 0 ≤ R) (hs : ∀ i j, |s i j| ≤ R)
    (ht : ∀ i j, |t i j| ≤ R) (i j : Fin 2) : |(s⁻¹ * t) i j| ≤ 2 * R ^ 2 := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 := inv_entry_bound s R hs
  calc |s⁻¹ i 0 * t 0 j + s⁻¹ i 1 * t 1 j|
      ≤ |s⁻¹ i 0 * t 0 j| + |s⁻¹ i 1 * t 1 j| := abs_add_le _ _
    _ = |s⁻¹ i 0| * |t 0 j| + |s⁻¹ i 1| * |t 1 j| := by rw [abs_mul, abs_mul]
    _ ≤ R * R + R * R := by
        gcongr
        · exact h1 _ _
        · exact ht _ _
        · exact h1 _ _
        · exact ht _ _
    _ = 2 * R ^ 2 := by ring

def boxZ (K : ℕ) : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ) := {δ | ∀ i j, |δ i j| ≤ (K : ℤ)}

theorem boxZ_finite (K : ℕ) : (boxZ K).Finite := by
  have hfin : {f : Fin 2 → Fin 2 → ℤ | ∀ i, f i ∈ {r : Fin 2 → ℤ | ∀ j, r j ∈ Set.Icc (-(K : ℤ)) K}}.Finite :=
    Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc _ _
  refine (hfin.preimage (f := fun δ : Matrix.SpecialLinearGroup (Fin 2) ℤ => (δ : Fin 2 → Fin 2 → ℤ))
    Subtype.val_injective.injOn).subset ?_
  intro δ hδ i j
  exact abs_le.mp (hδ i j)

theorem ιZ_apply (δ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (i j : Fin 2) :
    ιZ δ i j = (δ i j : ℝ) := by
  simp [ιZ]

theorem count_bound (S : Set RealGroup) (hS : IsCompact S) : ∃ N : ℕ, ∀ E : Set LatticeSpace,
    MeasurableSet E → ν (S ∩ (QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' E) ≤
      N * ν ((QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' E ∩ FD) := by
  obtain ⟨R, hR0, hR⟩ := exists_entry_bound S hS
  set K : ℕ := ⌈2 * R ^ 2⌉₊ with hK
  set Fset : Set RealGroup := ιZ '' boxZ K with hFset
  have hFfin : Fset.Finite := (boxZ_finite K).image _
  refine ⟨ENat.toNat Fset.encard, fun E hE => ?_⟩
  set P := (QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' E with hP
  have hPm : MeasurableSet P := measurable_mk hE
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  -- pointwise counting bound
  have hcount : ∀ y : RealGroup,
      ∑' γ : integralSubgroup.op, ((fun x => γ⁻¹ • x) ⁻¹' S).indicator (1 : RealGroup → ENNReal) y
        ≤ (ENat.toNat Fset.encard : ENNReal) := by
    intro y
    set T : Set integralSubgroup.op := {γ | γ⁻¹ • y ∈ S} with hT
    have e1 : ∀ γ : integralSubgroup.op,
        ((fun x => γ⁻¹ • x) ⁻¹' S).indicator (1 : RealGroup → ENNReal) y =
          T.indicator (1 : integralSubgroup.op → ENNReal) γ := by
      intro γ
      unfold Set.indicator
      rfl
    simp_rw [e1]
    rw [← tsum_subtype]
    simp only [Pi.one_apply]
    rw [ENNReal.tsum_set_one]
    have hTle : T.encard ≤ Fset.encard := by
      rcases T.eq_empty_or_nonempty with hTe | ⟨γ₁, hγ₁⟩
      · rw [hTe, Set.encard_empty]; exact bot_le
      refine Set.encard_le_encard_of_injOn
        (f := fun γ : integralSubgroup.op => (γ₁⁻¹ • y)⁻¹ * (γ⁻¹ • y)) ?_ ?_
      · intro γ hγ
        obtain ⟨δ₁, hδ₁⟩ := Subgroup.mem_op.mp γ₁.2
        obtain ⟨δ, hδ⟩ := Subgroup.mem_op.mp γ.2
        have heq : (γ₁⁻¹ • y)⁻¹ * (γ⁻¹ • y) = ιZ (δ₁ * δ⁻¹) := by
          simp only [op_smul, map_mul, map_inv]
          rw [hδ₁, hδ]
          simp only [InvMemClass.coe_inv, MulOpposite.unop_inv]
          group
        refine ⟨δ₁ * δ⁻¹, fun i j => ?_, heq.symm⟩
        have hb := inv_mul_bound _ _ R hR0 (hR _ hγ₁) (hR _ hγ) i j
        rw [heq, ιZ_apply] at hb
        have hb2 : ((|(δ₁ * δ⁻¹) i j| : ℤ) : ℝ) ≤ (K : ℝ) := by
          rw [Int.cast_abs]
          exact hb.trans (Nat.le_ceil _)
        exact_mod_cast hb2
      · intro γ _ γ' _ h
        have h' : γ⁻¹ • y = γ'⁻¹ • y := mul_left_cancel h
        simp only [op_smul] at h'
        have h'' := mul_left_cancel h'
        have : γ⁻¹ = γ'⁻¹ := by
          apply Subtype.ext; apply MulOpposite.unop_injective; exact h''
        exact inv_injective this
    have hFe := hFfin.encard_eq_coe
    calc (T.encard : ENNReal) ≤ (Fset.encard : ENNReal) := ENat.toENNReal_le.mpr hTle
      _ = (ENat.toNat Fset.encard : ENNReal) := by rw [hFe]; simp
  -- main computation
  rw [isFD.measure_eq_tsum]
  simp_rw [← Set.preimage_smul_inv]
  have e2 : ∀ γ : integralSubgroup.op, ν ((fun x => γ⁻¹ • x) ⁻¹' (S ∩ P) ∩ FD) =
      ∫⁻ y, ((fun x => γ⁻¹ • x) ⁻¹' S).indicator 1 y ∂(ν.restrict (P ∩ FD)) := by
    intro γ
    rw [Set.preimage_inter, preimage_inv E γ⁻¹,
      lintegral_indicator_one (hSm.preimage (measurable_const_smul _)),
      Measure.restrict_apply (hSm.preimage (measurable_const_smul _)), Set.inter_assoc]
  simp_rw [e2]
  rw [← lintegral_tsum (fun γ => ((measurable_one.indicator
    (hSm.preimage (measurable_const_smul _))).aemeasurable))]
  calc ∫⁻ y, ∑' γ : integralSubgroup.op, ((fun x => γ⁻¹ • x) ⁻¹' S).indicator 1 y
        ∂(ν.restrict (P ∩ FD))
      ≤ ∫⁻ _y, (ENat.toNat Fset.encard : ENNReal) ∂(ν.restrict (P ∩ FD)) :=
        lintegral_mono hcount
    _ = (ENat.toNat Fset.encard : ENNReal) * ν (P ∩ FD) := by
        rw [lintegral_const, Measure.restrict_apply_univ]

theorem continuous_uu : Continuous uu := by
  apply continuous_induced_rng.2
  show Continuous (fun x : ℝ => (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ))
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem smul_x0 (g : RealGroup) : g • x0 = (QuotientGroup.mk g : LatticeSpace) := by
  show (QuotientGroup.mk (g * 1) : LatticeSpace) = _
  rw [mul_one]

theorem thick : Thick μ0 := by
  intro W hW
  obtain ⟨V, hVn, hVW, hVc⟩ := local_compact_nhds hW
  have hVm : MeasurableSet V := hVc.isClosed.measurableSet
  have hVpos : 0 < ν V := Measure.measure_pos_of_mem_nhds ν hVn
  have hVfin : ν V < ⊤ := hVc.measure_lt_top
  set κ : Measure RealGroup := (ν V)⁻¹ • ν.restrict V with hκ
  have hκp : IsProbabilityMeasure κ := ⟨by
    rw [hκ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hVpos.ne' hVfin.ne⟩
  refine ⟨κ, hκp, ?_, ?_⟩
  · rw [hκ, Measure.smul_apply, Measure.restrict_apply' hVm, smul_eq_mul]
    have : Wᶜ ∩ V = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hx hxV; exact hx (hVW hxV)
    rw [this, measure_empty, mul_zero]
  · set S : Set RealGroup := (fun p : RealGroup × ℝ => p.1 * uu p.2) '' (V ×ˢ Set.Icc 0 1) with hS
    have hSc : IsCompact S :=
      (hVc.prod isCompact_Icc).image (continuous_fst.mul (continuous_uu.comp continuous_snd))
    obtain ⟨N, hN⟩ := count_bound S hSc
    set C : ENNReal := (ν V)⁻¹ * N * ν FD with hC
    have hCfin : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.inv_ne_top.mpr hVpos.ne') (ENNReal.natCast_ne_top N)) vol_FD_lt_top.ne
    refine ⟨C.toNNReal, fun E hE => ?_⟩
    rw [ENNReal.coe_toNNReal hCfin]
    set P := (QuotientGroup.mk : RealGroup → LatticeSpace) ⁻¹' E with hP
    have hPm : MeasurableSet P := measurable_mk hE
    have hind : ∀ (h : RealGroup) (s : ℝ),
        E.indicator (1 : LatticeSpace → ENNReal) ((h * uu s) • x0) =
          ((fun h => h * uu s) ⁻¹' P).indicator 1 h := by
      intro h s
      rw [smul_x0]
      unfold Set.indicator
      rfl
    simp_rw [hind]
    rw [hκ, lintegral_smul_measure, smul_eq_mul]
    have hmeasF : Measurable (Function.uncurry fun (h : RealGroup) (s : ℝ) =>
        ((fun h => h * uu s) ⁻¹' P).indicator (1 : RealGroup → ENNReal) h) := by
      have : (Function.uncurry fun (h : RealGroup) (s : ℝ) =>
          ((fun h => h * uu s) ⁻¹' P).indicator (1 : RealGroup → ENNReal) h) =
          P.indicator 1 ∘ (fun p : RealGroup × ℝ => p.1 * uu p.2) := by
        funext p; rfl
      rw [this]
      exact (measurable_one.indicator hPm).comp
        (measurable_fst.mul (continuous_uu.measurable.comp measurable_snd))
    rw [lintegral_lintegral_swap hmeasF.aemeasurable]
    have hinner : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∫⁻ h in V, ((fun h => h * uu s) ⁻¹' P).indicator 1 h ∂ν ≤ ν (S ∩ P) := by
      intro s hs
      rw [lintegral_indicator_one (hPm.preimage (measurable_mul_const _)),
        Measure.restrict_apply (hPm.preimage (measurable_mul_const _))]
      calc ν ((fun h => h * uu s) ⁻¹' P ∩ V) ≤ ν ((fun h => h * uu s) ⁻¹' (S ∩ P)) :=
            measure_mono fun h ⟨h1, h2⟩ => ⟨⟨(h, s), ⟨h2, hs⟩, rfl⟩, h1⟩
        _ = ν (S ∩ P) := measure_preimage_mul_right _ _ _
    calc (ν V)⁻¹ * ∫⁻ s in Set.Icc (0 : ℝ) 1, ∫⁻ h in V,
          ((fun h => h * uu s) ⁻¹' P).indicator 1 h ∂ν
        ≤ (ν V)⁻¹ * ∫⁻ _s in Set.Icc (0 : ℝ) 1, ν (S ∩ P) := by
          exact mul_le_mul_right (setLIntegral_mono measurable_const hinner) _
      _ = (ν V)⁻¹ * ν (S ∩ P) := by
          rw [setLIntegral_const, Real.volume_Icc]; simp
      _ ≤ (ν V)⁻¹ * (N * ν (P ∩ FD)) := by gcongr; exact hN E hE
      _ = (ν V)⁻¹ * N * (ν FD * (ν FD)⁻¹) * ν (P ∩ FD) := by
          rw [ENNReal.mul_inv_cancel vol_FD_pos.ne' vol_FD_lt_top.ne]; ring
      _ = C * μ0 E := by rw [μ0_apply _ hE, hC]; ring

end EG

theorem exists_good : ∃ μ : Measure LatticeSpace, Good μ := by
  exact ⟨EG.μ0, EG.prob, EG.inv, EG.invConst, EG.thick⟩

/-! ## Part HM : Howe-Moore type facts for an abstract unitary representation -/

section HM
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace hm_mixing

def jj : RealGroup := ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
def jjinv : RealGroup := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

theorem jj_inv : jj⁻¹ = jjinv := by
  apply inv_eq_of_mul_eq_one_right
  ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]; fin_cases i <;> fin_cases j <;> simp [jj, jjinv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem conj_uu (r : ℝ) : jj * uu r * jj⁻¹ = ll (-r) := by
  rw [jj_inv]
  ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]; fin_cases i <;> fin_cases j <;> simp [jj, jjinv, uu, ll, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem conj_ll (r : ℝ) : jj * ll r * jj⁻¹ = uu (-r) := by
  rw [jj_inv]
  ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]; fin_cases i <;> fin_cases j <;> simp [jj, jjinv, uu, ll, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem conj_dd (t : ℝ) : jj * dd t * jj⁻¹ = dd (-t) := by
  rw [jj_inv]
  ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]; fin_cases i <;> fin_cases j <;> simp [jj, jjinv, dd, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem ll_inv (c : ℝ) : (ll c)⁻¹ = ll (-c) := by
  apply inv_eq_of_mul_eq_one_right
  ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]; fin_cases i <;> fin_cases j <;> simp [ll, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem uu_inv (c : ℝ) : (uu c)⁻¹ = uu (-c) := by
  apply inv_eq_of_mul_eq_one_right
  ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]; fin_cases i <;> fin_cases j <;> simp [uu, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

theorem uu_dd (a t : ℝ) : uu a * dd t = dd t * uu (a * Real.exp (-t) * Real.exp (-t)) := by
  have h0 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul]; fin_cases i <;> fin_cases j <;>
    simp [uu, dd, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_neg] <;> field_simp <;> ring

theorem ll_dd (c t : ℝ) : ll c = dd (-t) * ll (c * Real.exp (-t) * Real.exp (-t)) * dd t := by
  have h0 : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul]; fin_cases i <;> fin_cases j <;>
    simp [ll, dd, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_neg] <;> field_simp <;> ring

theorem decomp (c t : ℝ) (hc : c ≠ 0) :
    uu ((Real.exp t - 1) / c) * ll c * uu ((Real.exp (-t) - 1) / c) =
      ll (c * Real.exp (-t)) * dd t := by
  have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]; fin_cases i <;> fin_cases j <;> simp [uu, ll, dd, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp; ring
  · field_simp; linear_combination h1
  · rw [mul_assoc, mul_comm (Real.exp (-t)), h1, mul_one]
  · field_simp; ring

theorem gen (g : RealGroup) (hg : g 1 0 ≠ 0) :
    g = uu ((g 0 0 - 1) / g 1 0) * ll (g 1 0) * uu ((g 1 1 - 1) / g 1 0) := by
  have hd := g.2
  rw [Matrix.det_fin_two] at hd
  ext i j; simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]; fin_cases i <;> fin_cases j <;> simp [uu, ll, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp; ring
  · field_simp; linear_combination -hd
  · field_simp; ring

theorem gen2 (g : RealGroup) (hg : g 1 0 = 0) : (ll 1 * g) 1 0 ≠ 0 := by
  have hd := g.2
  rw [Matrix.det_fin_two, hg] at hd
  have : (ll 1 * g) 1 0 = g 0 0 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul]; simp [ll, Matrix.mul_apply, Fin.sum_univ_two, hg]
  rw [this]
  rintro h; rw [h] at hd; simp at hd

section
variable (π : RealGroup →* (E →L[ℝ] E)) (hπ : ∀ g v, ‖π g v‖ = ‖v‖)
include hπ

theorem inner_map (g : RealGroup) (x y : E) : inner ℝ (π g x) (π g y) = inner ℝ x y := by
  let L : E →ₗᵢ[ℝ] E := { toLinearMap := (π g : E →ₗ[ℝ] E), norm_map' := hπ g }
  exact L.inner_map_map x y

omit hπ in
theorem map_inv_map (g : RealGroup) (y : E) : π g (π g⁻¹ y) = y := by
  rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

theorem adj (g : RealGroup) (x y : E) : inner ℝ (π g x) y = inner ℝ x (π g⁻¹ y) := by
  conv_lhs => rw [← map_inv_map π g y]
  exact inner_map π hπ g x _

omit hπ in
theorem fix_inv (g : RealGroup) (x : E) (h : π g x = x) : π g⁻¹ x = x := by
  conv_lhs => rw [← h]
  rw [← ContinuousLinearMap.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl

theorem eq_of_inner (x y : E) (h : inner ℝ x y = inner ℝ y y) (hn : ‖x‖ = ‖y‖) : x = y := by
  have : ‖x - y‖ ^ 2 = 0 := by
    rw [@norm_sub_sq_real, hn, real_inner_self_eq_norm_sq] at *
    rw [h]; ring
  exact sub_eq_zero.mp (by simpa using this)

/-- HM1 a: `uu`-invariant vectors are `dd`-invariant -/
theorem uu_fix_dd (hl : ∀ v, Tendsto (fun r ↦ π (ll r) v) (𝓝 0) (𝓝 v))
    (x : E) (hx : ∀ r, π (uu r) x = x) (t : ℝ) : π (dd t) x = x := by
  have key : ∀ c : ℝ, c ≠ 0 → inner ℝ (π (ll c) x) x =
      inner ℝ (π (dd t) x) (π (ll (-(c * Real.exp (-t)))) x) := by
    intro c hc
    have e := decomp c t hc
    have h1 : inner ℝ (π (ll c) x) x =
        inner ℝ (π (uu ((Real.exp t - 1) / c) * ll c * uu ((Real.exp (-t) - 1) / c)) x) x := by
      rw [map_mul, map_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
        hx, adj π hπ (uu _), fix_inv π _ _ (hx _)]
    rw [h1, e, map_mul, ContinuousLinearMap.mul_apply, adj π hπ, ll_inv]
  have hA : Tendsto (fun c ↦ inner ℝ (π (ll c) x) x) (𝓝[≠] 0) (𝓝 (inner ℝ x x)) :=
    ((hl x).inner tendsto_const_nhds).mono_left nhdsWithin_le_nhds
  have hc : Tendsto (fun c : ℝ ↦ -(c * Real.exp (-t))) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun c : ℝ ↦ -(c * Real.exp (-t))) := by fun_prop
    simpa using this.tendsto 0
  have hB : Tendsto (fun c ↦ inner ℝ (π (dd t) x) (π (ll (-(c * Real.exp (-t)))) x)) (𝓝[≠] 0)
      (𝓝 (inner ℝ (π (dd t) x) x)) :=
    ((tendsto_const_nhds.inner ((hl x).comp hc))).mono_left nhdsWithin_le_nhds
  have hA' : Tendsto (fun c ↦ inner ℝ (π (ll c) x) x) (𝓝[≠] 0) (𝓝 (inner ℝ (π (dd t) x) x)) :=
    hB.congr' (eventually_nhdsWithin_of_forall fun c hc ↦ (key c hc).symm)
  have := tendsto_nhds_unique hA' hA
  exact eq_of_inner π hπ _ _ this (hπ _ _)

/-- Mautner: `dd`-invariant vectors are `ll`-invariant -/
theorem dd_fix_ll (hl : ∀ v, Tendsto (fun r ↦ π (ll r) v) (𝓝 0) (𝓝 v))
    (x : E) (hx : ∀ t, π (dd t) x = x) (c : ℝ) : π (ll c) x = x := by
  have hF : ∀ t, π (ll c) x = π (dd (-t)) (π (ll (c * Real.exp (-t) * Real.exp (-t))) x) := by
    intro t
    conv_lhs => rw [ll_dd c t]
    rw [map_mul, map_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hx]
  have he : Tendsto (fun t : ℝ ↦ c * Real.exp (-t) * Real.exp (-t)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c).mul
      Real.tendsto_exp_neg_atTop_nhds_zero
    simpa using this
  have hT : Tendsto (fun t : ℝ ↦ π (dd (-t)) (π (ll (c * Real.exp (-t) * Real.exp (-t))) x))
      atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp ((hl x).comp he))
    refine h2.congr (fun t ↦ ?_)
    simp only [Function.comp]
    have : π (dd (-t)) (π (ll (c * Real.exp (-t) * Real.exp (-t))) x) - x =
        π (dd (-t)) (π (ll (c * Real.exp (-t) * Real.exp (-t))) x - x) := by rw [map_sub, hx]
    rw [this, hπ]
  have hT' : Tendsto (fun _ : ℝ ↦ π (ll c) x) atTop (𝓝 x) := hT.congr (fun t ↦ (hF t).symm)
  exact tendsto_nhds_unique tendsto_const_nhds hT'

omit hπ in
theorem uu_ll_fix (x : E) (hu : ∀ r, π (uu r) x = x) (hl : ∀ r, π (ll r) x = x) (g : RealGroup) :
    π g x = x := by
  have main : ∀ g : RealGroup, g 1 0 ≠ 0 → π g x = x := by
    intro g hg
    rw [gen g hg, map_mul, map_mul, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
      hu, hl, hu]
  by_cases hg : g 1 0 = 0
  · have h2 := main _ (gen2 g hg)
    have : g = (ll 1)⁻¹ * (ll 1 * g) := by group
    rw [this, map_mul, ContinuousLinearMap.mul_apply, h2, fix_inv π _ _ (hl 1)]
  · exact main g hg

theorem fix_all (hl : ∀ v, Tendsto (fun r ↦ π (ll r) v) (𝓝 0) (𝓝 v))
    (x : E) (hx : ∀ r, π (uu r) x = x) (g : RealGroup) : π g x = x :=
  uu_ll_fix π x hx (dd_fix_ll π hπ hl x (uu_fix_dd π hπ hl x hx)) g

theorem first (hu : ∀ v, Tendsto (fun r ↦ π (uu r) v) (𝓝 0) (𝓝 v))
    (hl : ∀ v, Tendsto (fun r ↦ π (ll r) v) (𝓝 0) (𝓝 v))
    (v : E) (hv : ∀ x : E, (∀ g, π g x = x) → inner ℝ v x = 0) (w : E) :
    Tendsto (fun t ↦ inner ℝ (π (dd t) v) w) atTop (𝓝 0) := by
  let S : Submodule ℝ E :=
    { carrier := {w | Tendsto (fun t ↦ inner ℝ (π (dd t) v) w) atTop (𝓝 0)}
      add_mem' := fun {a b} ha hb ↦ by
        simpa [inner_add_right] using (Tendsto.add ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx ↦ by
        simpa [inner_smul_right] using (Tendsto.const_mul c hx) }
  have memS : ∀ w, w ∈ S ↔ Tendsto (fun t ↦ inner ℝ (π (dd t) v) w) atTop (𝓝 0) :=
    fun w ↦ Iff.rfl
  have hS : IsClosed (S : Set E) := by
    apply isClosed_of_closure_subset
    intro w hw
    rw [Metric.mem_closure_iff] at hw
    show w ∈ S
    rw [memS, Metric.tendsto_atTop]
    intro ε hε
    have hδ : 0 < ε / (2 * (‖v‖ + 1)) := by positivity
    obtain ⟨b, hb, hwb⟩ := hw _ hδ
    have hb' := (memS b).mp hb
    rw [Metric.tendsto_atTop] at hb'
    obtain ⟨N, hN⟩ := hb' (ε / 2) (by positivity)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero] at h1 ⊢
    have h2 : inner ℝ (π (dd n) v) w = inner ℝ (π (dd n) v) b + inner ℝ (π (dd n) v) (w - b) := by
      rw [inner_sub_right]; ring
    have h3 := abs_real_inner_le_norm (π (dd n) v) (w - b)
    rw [hπ, ← dist_eq_norm] at h3
    have h4 : ‖v‖ * dist w b ≤ ‖v‖ * (ε / (2 * (‖v‖ + 1))) :=
      mul_le_mul_of_nonneg_left hwb.le (norm_nonneg _)
    have h5 : ‖v‖ * (ε / (2 * (‖v‖ + 1))) < ε / 2 := by
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [norm_nonneg v]
    rw [h2]
    calc |inner ℝ (π (dd n) v) b + inner ℝ (π (dd n) v) (w - b)|
        ≤ |inner ℝ (π (dd n) v) b| + |inner ℝ (π (dd n) v) (w - b)| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  have hmaut : ∀ r y, π (uu r) y - y ∈ S := by
    intro r y
    rw [memS]
    have eq : ∀ t, inner ℝ (π (dd t) v) (π (uu r) y - y) =
        inner ℝ (π (dd t) (π (uu (-r * Real.exp (-t) * Real.exp (-t))) v - v)) y := by
      intro t
      rw [inner_sub_right, map_sub, inner_sub_left]
      congr 1
      have : π (dd t) (π (uu (-r * Real.exp (-t) * Real.exp (-t))) v) =
          π (uu (-r)) (π (dd t) v) := by
        rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← uu_dd, map_mul,
          ContinuousLinearMap.mul_apply]
      rw [this, adj π hπ (uu (-r)), uu_inv, neg_neg]
    have he : Tendsto (fun t : ℝ ↦ -r * Real.exp (-t) * Real.exp (-t)) atTop (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (-r)).mul
        Real.tendsto_exp_neg_atTop_nhds_zero
      simpa using this
    have h0 : Tendsto (fun t ↦ π (dd t) (π (uu (-r * Real.exp (-t) * Real.exp (-t))) v - v))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp ((hu v).comp he))
      refine h2.congr (fun t ↦ ?_)
      simp only [Function.comp, hπ]
    have := Filter.Tendsto.inner (𝕜 := ℝ) h0 (tendsto_const_nhds (x := y))
    rw [inner_zero_left] at this
    exact this.congr (fun t ↦ (eq t).symm)
  have horth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    rw [Submodule.mem_orthogonal] at hz
    have hfix : ∀ r, π (uu r) z = z := by
      intro r
      have h1 := hz _ (hmaut (-r) (π (uu r) z - z))
      rw [inner_sub_left, adj π hπ, uu_inv, neg_neg, ← inner_sub_right] at h1
      exact sub_eq_zero.mp (inner_self_eq_zero.mp h1)
    have hG := fix_all π hπ hl z hfix
    have hzS : z ∈ S := by
      rw [memS]
      have : ∀ t, inner ℝ (π (dd t) v) z = 0 := by
        intro t
        rw [adj π hπ, hG, hv z hG]
      simp only [this]
      exact tendsto_const_nhds
    exact inner_self_eq_zero.mp (hz z hzS)
  have hcl : S.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
  have hw : w ∈ S.topologicalClosure := by rw [hcl]; trivial
  rw [hS.submodule_topologicalClosure_eq] at hw
  exact hw

theorem both (hu : ∀ v, Tendsto (fun r ↦ π (uu r) v) (𝓝 0) (𝓝 v))
    (hl : ∀ v, Tendsto (fun r ↦ π (ll r) v) (𝓝 0) (𝓝 v))
    (v w : E) (hv : ∀ x : E, (∀ g, π g x = x) → inner ℝ v x = 0) :
    Tendsto (fun t ↦ inner ℝ (π (dd t) v) w) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ inner ℝ (π (dd (-t)) v) w) atTop (𝓝 0) := by
  refine ⟨first π hπ hu hl v hv w, ?_⟩
  let π' : RealGroup →* (E →L[ℝ] E) := π.comp (MulAut.conj jj).toMonoidHom
  have hπ' : ∀ g, π' g = π (jj * g * jj⁻¹) := fun g ↦ rfl
  have hneg : Tendsto (fun r : ℝ ↦ -r) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0 : ℝ))
  have h := first π' (fun g x ↦ by rw [hπ']; exact hπ _ x)
    (fun x ↦ by simpa only [hπ', conj_uu, Function.comp_def] using (hl x).comp hneg)
    (fun x ↦ by simpa only [hπ', conj_ll, Function.comp_def] using (hu x).comp hneg) v
    (fun x hx ↦ hv x (fun g ↦ by
      have := hx (jj⁻¹ * g * jj)
      rwa [hπ', show jj * (jj⁻¹ * g * jj) * jj⁻¹ = g by group] at this)) w
  simpa only [hπ', conj_dd] using h

end

end hm_mixing

theorem hm_mixing (π : RealGroup →* (E →L[ℝ] E)) (hπ : ∀ g v, ‖π g v‖ = ‖v‖)
    (hu : ∀ v, Tendsto (fun r ↦ π (uu r) v) (𝓝 0) (𝓝 v))
    (hl : ∀ v, Tendsto (fun r ↦ π (ll r) v) (𝓝 0) (𝓝 v))
    (v w : E) (hv : ∀ x : E, (∀ g, π g x = x) → inner ℝ v x = 0) :
    Tendsto (fun t ↦ inner ℝ (π (dd t) v) w) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ inner ℝ (π (dd (-t)) v) w) atTop (𝓝 0) := by
  exact hm_mixing.both π hπ hu hl v w hv

end HM

namespace hm_unipotent

open OMA.S_mo_406910

/-- the matrix `[[0,1],[-1,0]]` -/
def jj : RealGroup := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

lemma coe_uu (x : ℝ) : ((uu x : RealGroup) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := rfl

lemma coe_ll (x : ℝ) : ((ll x : RealGroup) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; x, 1] := rfl

lemma coe_dd (t : ℝ) : ((dd t : RealGroup) : Matrix (Fin 2) (Fin 2) ℝ) =
    !![Real.exp t, 0; 0, Real.exp (-t)] := rfl

lemma coe_jj : ((jj : RealGroup) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -1, 0] := rfl

lemma ll_mul_neg (c : ℝ) : ll c * ll (-c) = 1 := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, coe_ll]
  simp [Matrix.one_fin_two]

lemma uu_add (x y : ℝ) : uu (x + y) = uu x * uu y := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_uu]
  simp [add_comm]

lemma uu_decomp (n : ℝ) (hn : 0 < n) :
    uu n = ll (1 / n) * dd (Real.log n) * uu (-(1 / n)) * jj := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_uu, coe_ll, coe_dd, coe_jj]
  simp [Real.exp_neg, Real.exp_log hn, hn.ne']

end hm_unipotent

section HM
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

namespace hm_unipotent

lemma inner_pi (π : RealGroup →* (E →L[ℝ] E)) (hπ : ∀ g v, ‖π g v‖ = ‖v‖) (g : RealGroup)
    (a b : E) : inner ℝ (π g a) (π g b) = inner ℝ a b :=
  ({ toLinearMap := (π g : E →ₗ[ℝ] E), norm_map' := hπ g } : E →ₗᵢ[ℝ] E).inner_map_map a b

lemma pi_mul_apply (π : RealGroup →* (E →L[ℝ] E)) (g h : RealGroup) (a : E) :
    π (g * h) a = π g (π h a) := by
  rw [map_mul, ContinuousLinearMap.mul_apply]

end hm_unipotent

theorem hm_unipotent (π : RealGroup →* (E →L[ℝ] E)) (hπ : ∀ g v, ‖π g v‖ = ‖v‖)
    (hu : ∀ v, Tendsto (fun r ↦ π (uu r) v) (𝓝 0) (𝓝 v))
    (hl : ∀ v, Tendsto (fun r ↦ π (ll r) v) (𝓝 0) (𝓝 v))
    (v : E) (hv : π (uu 1) v = v) : ∀ g, π g v = v := by
  -- the closed subspace of `G`-invariant vectors
  let K : Submodule ℝ E :=
    { carrier := {x | ∀ g, π g x = x}
      add_mem' := fun {a b} ha hb g => by simp [map_add, ha g, hb g]
      zero_mem' := fun g => by simp
      smul_mem' := fun c x hx g => by simp [hx g] }
  have hKc : IsClosed (K : Set E) := by
    have : (K : Set E) = ⋂ g, {x | π g x = x} := by ext x; simp [K]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (π g).continuous continuous_id
  have : CompleteSpace K := hKc.completeSpace_coe
  obtain ⟨a, ha, hw⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := K) v
  set w := v - a with hwdef
  have hw' : ∀ x, (∀ g, π g x = x) → inner ℝ w x = 0 := fun x hx =>
    (K.mem_orthogonal' w).1 hw x hx
  -- `w` is invariant under `uu n`
  have hvn : ∀ n : ℕ, π (uu n) v = v := by
    intro n
    induction n with
    | zero =>
      have : uu ((0 : ℕ) : ℝ) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [uu]
      rw [this, map_one, ContinuousLinearMap.one_apply]
    | succ n ih =>
      rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, OMA.P406910.hm_unipotent.uu_add,
        OMA.P406910.hm_unipotent.pi_mul_apply, hv, ih]
  have hwn : ∀ n : ℕ, π (uu n) w = w := by
    intro n
    have hai : π (uu n) a = a := ha (uu n)
    simp only [hwdef, map_sub, hvn n, hai]
  set y := π OMA.P406910.hm_unipotent.jj w with hydef
  have hy : ∀ x : E, (∀ g, π g x = x) → inner ℝ y x = 0 := by
    intro x hx
    rw [hydef, ← hx OMA.P406910.hm_unipotent.jj, OMA.P406910.hm_unipotent.inner_pi π hπ]
    exact hw' x hx
  have mix := (hm_mixing π hπ hu hl y w hy).1
  have hlogn : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have mix' : Tendsto (fun n : ℕ => inner ℝ (π (dd (Real.log n)) y) w) atTop (𝓝 0) :=
    mix.comp hlogn
  have hseq : Tendsto (fun n : ℕ => -(1 / (n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).neg
  have hU : Tendsto (fun n : ℕ => ‖π (uu (-(1 / (n : ℝ)))) y - y‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 ((hu y).comp hseq))
  have hL : Tendsto (fun n : ℕ => ‖π (ll (-(1 / (n : ℝ)))) w - w‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.1 ((hl w).comp hseq))
  let F : ℕ → ℝ := fun n => inner ℝ (π (dd (Real.log n)) (π (uu (-(1 / (n : ℝ)))) y))
    (π (ll (-(1 / (n : ℝ)))) w)
  have hF : ∀ n : ℕ, 0 < n → F n = ‖w‖ ^ 2 := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : inner ℝ (π (uu n) w) w = ‖w‖ ^ 2 := by
      rw [hwn n, real_inner_self_eq_norm_sq]
    rw [← h1, OMA.P406910.hm_unipotent.uu_decomp _ hn']
    simp only [F, OMA.P406910.hm_unipotent.pi_mul_apply]
    have hw1 : π (ll (1 / (n : ℝ))) (π (ll (-(1 / (n : ℝ)))) w) = w := by
      rw [← OMA.P406910.hm_unipotent.pi_mul_apply, OMA.P406910.hm_unipotent.ll_mul_neg, map_one,
        ContinuousLinearMap.one_apply]
    have h2 := OMA.P406910.hm_unipotent.inner_pi π hπ (ll (1 / (n : ℝ)))
      (π (dd (Real.log n)) (π (uu (-(1 / (n : ℝ)))) y)) (π (ll (-(1 / (n : ℝ)))) w)
    rw [hw1] at h2
    rw [← h2, hydef]
  have hdiff : ∀ n : ℕ, |F n - inner ℝ (π (dd (Real.log n)) y) w| ≤
      ‖π (uu (-(1 / (n : ℝ)))) y - y‖ * ‖w‖ + ‖y‖ * ‖π (ll (-(1 / (n : ℝ)))) w - w‖ := by
    intro n
    have e : F n - inner ℝ (π (dd (Real.log n)) y) w =
        inner ℝ (π (dd (Real.log n)) (π (uu (-(1 / (n : ℝ)))) y - y)) (π (ll (-(1 / (n : ℝ)))) w)
        + inner ℝ (π (dd (Real.log n)) y) (π (ll (-(1 / (n : ℝ)))) w - w) := by
      simp only [F, map_sub, inner_sub_left, inner_sub_right]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [hπ, hπ]
    · refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [hπ]
  have hFlim : Tendsto F atTop (𝓝 0) := by
    have hbound : Tendsto (fun n : ℕ => ‖π (uu (-(1 / (n : ℝ)))) y - y‖ * ‖w‖ +
        ‖y‖ * ‖π (ll (-(1 / (n : ℝ)))) w - w‖) atTop (𝓝 0) := by
      simpa using (hU.mul_const ‖w‖).add (hL.const_mul ‖y‖)
    have hsub : Tendsto (fun n => F n - inner ℝ (π (dd (Real.log n)) y) w) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hdiff n) hbound
    simpa using hsub.add mix'
  have hconst : Tendsto F atTop (𝓝 (‖w‖ ^ 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (hF n hn).symm
  have hw0 : ‖w‖ ^ 2 = 0 := tendsto_nhds_unique hconst hFlim
  have hw00 : w = 0 := by
    have : ‖w‖ = 0 := by simpa using hw0
    exact norm_eq_zero.1 this
  have hva : v = a := sub_eq_zero.1 hw00
  intro g
  rw [hva]
  exact ha g

end HM

/-! ## Part DYN : dynamics on the quotient -/

namespace unif_cont

theorem near_one (f : LatticeSpace → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝 (1 : RealGroup), ∀ y ∈ tsupport f, |f (h • y) - f y| < ε := by
  refine hc.isCompact.eventually_forall_of_forall_eventually fun y _ => ?_
  have hcont : Continuous fun z : RealGroup × LatticeSpace => f (z.1 • z.2) - f z.2 :=
    (hf.comp continuous_smul).sub (hf.comp continuous_snd)
  have h0 : f (((1 : RealGroup), y).1 • ((1 : RealGroup), y).2) - f ((1 : RealGroup), y).2 = 0 := by
    simp
  have := hcont.continuousAt (x := ((1 : RealGroup), y))
  rw [ContinuousAt, h0] at this
  exact this.eventually (Metric.ball_mem_nhds 0 hε) |>.mono fun z hz => by
    simpa [Real.dist_eq] using hz

end unif_cont

/-- uniform continuity of compactly supported functions under the left action. -/
theorem unif_cont (f : LatticeSpace → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (ε : ℝ) (hε : 0 < ε) : ∃ W ∈ 𝓝 (1 : RealGroup), ∀ h ∈ W, ∀ x, |f (h • x) - f x| < ε := by
  have h1 := unif_cont.near_one f hf hc ε hε
  have h2 : ∀ᶠ h in 𝓝 (1 : RealGroup), ∀ y ∈ tsupport f, |f (h⁻¹ • y) - f y| < ε := by
    have ht : Tendsto (fun h : RealGroup => h⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_inv.tendsto (1 : RealGroup))
    exact ht.eventually h1
  refine ⟨_, h1.and h2, fun h hh x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact hh.1 x hx
  by_cases hhx : h • x ∈ tsupport f
  · have := hh.2 _ hhx
    rw [inv_smul_smul, abs_sub_comm] at this
    exact this
  · rw [image_eq_zero_of_notMem_tsupport hx, image_eq_zero_of_notMem_tsupport hhx]
    simpa using hε

namespace BL

variable {μ : Measure LatticeSpace}

theorem borelSpace : BorelSpace LatticeSpace := ⟨rfl⟩

theorem meas_smul (g : RealGroup) : Measurable (fun x : LatticeSpace ↦ g • x) := by
  haveI := borelSpace
  exact (continuous_const_smul g).measurable

theorem mp (hμ : Good μ) (g : RealGroup) : MeasurePreserving (fun x : LatticeSpace ↦ g • x) μ μ :=
  ⟨meas_smul g, hμ.2.1 g⟩

theorem comp_ae (hμ : Good μ) (g : RealGroup) {F G : LatticeSpace → ℝ} (h : F =ᵐ[μ] G) :
    (fun x ↦ F (g • x)) =ᵐ[μ] fun x ↦ G (g • x) :=
  ae_eq_comp (meas_smul g).aemeasurable (by rw [hμ.2.1 g]; exact h)

theorem uu_zero : uu 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [uu]

theorem uu_mul (a b : ℝ) : uu a * uu b = uu (a + b) := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [uu, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem uu_inv (a : ℝ) : (uu a)⁻¹ = uu (-a) := by
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [uu_mul, neg_add_cancel, uu_zero]

theorem ll_zero : ll 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ll]

theorem uu_cont : Continuous uu := by
  refine continuous_induced_rng.2 ?_
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [uu] <;> fun_prop

theorem ll_cont : Continuous ll := by
  refine continuous_induced_rng.2 ?_
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [ll] <;> fun_prop

noncomputable def piF (hμ : Good μ) (g : RealGroup) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun x : LatticeSpace ↦ g⁻¹ • x) (mp hμ g⁻¹)).toContinuousLinearMap

theorem piF_apply (hμ : Good μ) (g : RealGroup) (v : Lp ℝ 2 μ) :
    piF hμ g v = Lp.compMeasurePreserving _ (mp hμ g⁻¹) v := rfl

theorem piF_ae (hμ : Good μ) (g : RealGroup) (v : Lp ℝ 2 μ) :
    piF hμ g v =ᵐ[μ] fun x ↦ v (g⁻¹ • x) := by
  rw [piF_apply]; exact Lp.coeFn_compMeasurePreserving _ _

theorem norm_piF (hμ : Good μ) (g : RealGroup) (v : Lp ℝ 2 μ) : ‖piF hμ g v‖ = ‖v‖ := by
  rw [piF_apply, Lp.norm_compMeasurePreserving]

noncomputable def piL (hμ : Good μ) : RealGroup →* (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) where
  toFun g := piF hμ g
  map_one' := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.one_apply]
    refine Lp.ext ?_
    filter_upwards [piF_ae hμ 1 v] with x hx
    rw [hx, inv_one, one_smul]
  map_mul' g h := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    rw [ContinuousLinearMap.mul_apply]
    refine Lp.ext ?_
    filter_upwards [piF_ae hμ (g * h) v, piF_ae hμ g (piF hμ h v),
      comp_ae hμ g⁻¹ (piF_ae hμ h v)] with x h1 h2 h3
    rw [h1, h2, h3, mul_inv_rev, mul_smul]

theorem piL_apply (hμ : Good μ) (g : RealGroup) (v : Lp ℝ 2 μ) : piL hμ g v = piF hμ g v := rfl

theorem norm_piL (hμ : Good μ) (g : RealGroup) (v : Lp ℝ 2 μ) : ‖piL hμ g v‖ = ‖v‖ :=
  norm_piF hμ g v

def Sset (hμ : Good μ) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {v | Tendsto (fun g ↦ piL hμ g v) (𝓝 1) (𝓝 v)}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, map_add] at *
    exact ha.add hb
  zero_mem' := by
    simp only [Set.mem_setOf_eq, map_zero]; exact tendsto_const_nhds
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq, map_smul] at *
    exact ha.const_smul c

theorem mem_Sset (hμ : Good μ) (v : Lp ℝ 2 μ) :
    v ∈ Sset hμ ↔ Tendsto (fun g ↦ piL hμ g v) (𝓝 1) (𝓝 v) := Iff.rfl

theorem Sset_closed (hμ : Good μ) : IsClosed (Sset hμ : Set (Lp ℝ 2 μ)) := by
  refine isClosed_of_closure_subset fun v hv ↦ ?_
  show Tendsto _ _ _
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨w, hw, hvw⟩ := Metric.mem_closure_iff.1 hv (ε / 3) (by positivity)
  have hw' : Tendsto (fun g ↦ piL hμ g w) (𝓝 1) (𝓝 w) := hw
  filter_upwards [Metric.tendsto_nhds.1 hw' (ε / 3) (by positivity)] with g hg
  have h1 : dist (piL hμ g v) (piL hμ g w) = dist v w := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_piL]
  have h4 := dist_triangle4 (piL hμ g v) (piL hμ g w) w v
  rw [dist_comm w v] at h4
  linarith

theorem Sset_inv (hμ : Good μ) (h : RealGroup) {v : Lp ℝ 2 μ} (hv : v ∈ Sset hμ) :
    piL hμ h v ∈ Sset hμ := by
  rw [mem_Sset] at hv ⊢
  have hc : Tendsto (fun g : RealGroup ↦ h⁻¹ * g * h) (𝓝 1) (𝓝 1) := by
    have : Continuous (fun g : RealGroup ↦ h⁻¹ * g * h) :=
      (continuous_const.mul continuous_id).mul continuous_const
    simpa using this.tendsto 1
  have := hv.comp hc
  rw [tendsto_iff_norm_sub_tendsto_zero] at this ⊢
  refine this.congr fun g ↦ ?_
  simp only [Function.comp_apply]
  have key : piL hμ h (piL hμ (h⁻¹ * g * h) v) = piL hμ g (piL hμ h v) := by
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← ContinuousLinearMap.mul_apply, ← map_mul]
    congr 2; group
  rw [← key, ← map_sub, norm_piL]

noncomputable def piS (hμ : Good μ) : RealGroup →* (Sset hμ →L[ℝ] Sset hμ) where
  toFun g := ((piL hμ g).comp (Sset hμ).subtypeL).codRestrict (Sset hμ)
    (fun v ↦ Sset_inv hμ g v.2)
  map_one' := by
    refine ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_
    simp
  map_mul' g h := by
    refine ContinuousLinearMap.ext fun v ↦ Subtype.ext ?_
    show piL hμ (g * h) v = piL hμ g (piL hμ h v)
    rw [map_mul]; rfl

theorem piS_coe (hμ : Good μ) (g : RealGroup) (v : Sset hμ) :
    ((piS hμ g v : Sset hμ) : Lp ℝ 2 μ) = piL hμ g v := rfl

theorem norm_piS (hμ : Good μ) (g : RealGroup) (v : Sset hμ) : ‖piS hμ g v‖ = ‖v‖ := by
  rw [← Submodule.norm_coe, piS_coe, norm_piL, Submodule.norm_coe]

theorem hu_S (hμ : Good μ) (v : Sset hμ) :
    Tendsto (fun r ↦ piS hμ (uu r) v) (𝓝 0) (𝓝 v) := by
  rw [tendsto_subtype_rng]
  have ht : Tendsto uu (𝓝 0) (𝓝 1) := by simpa [uu_zero] using uu_cont.tendsto 0
  exact ((mem_Sset hμ _).1 v.2).comp ht

theorem hl_S (hμ : Good μ) (v : Sset hμ) :
    Tendsto (fun r ↦ piS hμ (ll r) v) (𝓝 0) (𝓝 v) := by
  rw [tendsto_subtype_rng]
  have ht : Tendsto ll (𝓝 0) (𝓝 1) := by simpa [ll_zero] using ll_cont.tendsto 0
  exact ((mem_Sset hμ _).1 v.2).comp ht

theorem coeFn_fsum (s : Finset ℕ) (F : ℕ → Lp ℝ 2 μ) :
    ⇑(∑ k ∈ s, F k) =ᵐ[μ] fun x ↦ ∑ k ∈ s, F k x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ k ∈ s, F k), ih] with x h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

end BL

/-- `L¹` mean ergodic theorem for `uu 1` (uses `hm_unipotent`, `InvConst`). -/
theorem birkhoff_L1 (μ : Measure LatticeSpace) (hμ : Good μ) (f : LatticeSpace → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun N : ℕ ↦ ∫ x, |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (uu n • x) - ∫ y, f y ∂μ| ∂μ)
      atTop (𝓝 0) := by
  classical
  haveI := hμ.1
  haveI := BL.borelSpace
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖f x‖ ≤ C := hf.bounded_above_of_compact_support hc
  have fmem : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
  set fL : Lp ℝ 2 μ := fmem.toLp f with hfL
  -- fL is a continuous vector
  have fS : fL ∈ BL.Sset hμ := by
    rw [BL.mem_Sset, tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨W, hW, hWf⟩ := unif_cont f hf hc (ε / 2) (by positivity)
    have hinv : Tendsto (fun g : RealGroup ↦ g⁻¹) (𝓝 1) (𝓝 1) := by
      simpa using (continuous_inv (G := RealGroup)).tendsto 1
    filter_upwards [hinv hW] with g hg
    rw [Real.dist_0_eq_abs, abs_norm]
    have hb : ‖BL.piL hμ g fL - fL‖ ≤ measureUnivNNReal μ ^ (2 : ENNReal).toReal⁻¹ * (ε / 2) := by
      refine Lp.norm_le_of_ae_bound (by positivity) ?_
      filter_upwards [Lp.coeFn_sub (BL.piL hμ g fL) fL, BL.piF_ae hμ g fL,
        BL.comp_ae hμ g⁻¹ (fmem.coeFn_toLp), fmem.coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, BL.piL_apply, h2, h3, h4, Real.norm_eq_abs]
      exact (hWf _ hg x).le
    have h1 : measureUnivNNReal μ = 1 := by simp [measureUnivNNReal]
    rw [h1] at hb
    simp only [NNReal.coe_one, Real.one_rpow, one_mul] at hb
    linarith
  set S := BL.Sset hμ
  haveI : CompleteSpace S := (BL.Sset_closed hμ).completeSpace_coe
  set v0 : S := ⟨fL, fS⟩
  set T := BL.piS hμ (uu (-1))
  have hT : ‖T‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v ↦ by rw [one_mul, BL.norm_piS])
  have hlim := T.tendsto_birkhoffAverage_orthogonalProjection hT v0
  set w : S := (((T.eqLocus (1 : S →L[ℝ] S)).orthogonalProjectionOnto v0 :
    T.eqLocus (1 : S →L[ℝ] S)) : S) with hw_def
  have hTw : T w = w := ((T.eqLocus (1 : S →L[ℝ] S)).orthogonalProjectionOnto v0).2
  have hw1 : BL.piS hμ (uu 1) w = w := by
    conv_lhs => rw [← hTw]
    rw [← ContinuousLinearMap.mul_apply, ← map_mul, BL.uu_mul]
    norm_num [BL.uu_zero]
  have hwG := hm_unipotent (BL.piS hμ) (BL.norm_piS hμ) (BL.hu_S hμ) (BL.hl_S hμ) w hw1
  have hinvw : ∀ g : RealGroup, (fun x ↦ (w : Lp ℝ 2 μ) (g • x)) =ᵐ[μ] (w : Lp ℝ 2 μ) := by
    intro g
    have h1 : BL.piL hμ g⁻¹ (w : Lp ℝ 2 μ) = w := congrArg Subtype.val (hwG g⁻¹)
    have h2 := BL.piF_ae hμ g⁻¹ (w : Lp ℝ 2 μ)
    rw [← BL.piL_apply, h1] at h2
    simp only [inv_inv] at h2
    exact h2.symm
  obtain ⟨c, hc'⟩ := hμ.2.2.1 _ (Lp.memLp _) hinvw
  -- the averages
  set A : ℕ → LatticeSpace → ℝ := fun N x ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (uu n • x)
    with hA
  set a : ℕ → Lp ℝ 2 μ := fun N ↦ ((birkhoffAverage ℝ T _root_.id N v0 : S) : Lp ℝ 2 μ) with ha
  have hiter : ∀ k : ℕ, ((T^[k] v0 : S) : Lp ℝ 2 μ) = BL.piL hμ (uu (-(k : ℝ))) fL := by
    intro k
    induction k with
    | zero => simp [BL.uu_zero]; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', BL.piS_coe, ih, ← ContinuousLinearMap.mul_apply,
        ← map_mul, BL.uu_mul]
      congr 3; push_cast; ring
  have hk : ∀ k : ℕ, (BL.piL hμ (uu (-(k : ℝ))) fL) =ᵐ[μ] fun x ↦ f (uu k • x) := by
    intro k
    filter_upwards [BL.piF_ae hμ (uu (-(k : ℝ))) fL,
      BL.comp_ae hμ (uu (-(k : ℝ)))⁻¹ fmem.coeFn_toLp] with x h1 h2
    rw [BL.piL_apply, h1, h2, BL.uu_inv, neg_neg]
  have haeA : ∀ N, a N =ᵐ[μ] A N := by
    intro N
    have he : a N = (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, BL.piL hμ (uu (-(k : ℝ))) fL := by
      simp only [ha, birkhoffAverage, birkhoffSum, id, Submodule.coe_smul, Submodule.coe_sum,
        hiter]
    rw [he]
    filter_upwards [Lp.coeFn_smul (N : ℝ)⁻¹ (∑ k ∈ Finset.range N, BL.piL hμ (uu (-(k : ℝ))) fL),
      BL.coeFn_fsum (Finset.range N) (fun k ↦ BL.piL hμ (uu (-(k : ℝ))) fL),
      ae_all_iff.2 hk] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    simp only [hA, h3]
  have hconv : Tendsto (fun N ↦ ‖a N - (w : Lp ℝ 2 μ)‖) atTop (𝓝 0) := by
    rw [← tendsto_iff_norm_sub_tendsto_zero]
    exact (continuous_subtype_val.tendsto _).comp hlim
  have hbound : ∀ N, ∫ x, |A N x - c| ∂μ ≤ ‖a N - (w : Lp ℝ 2 μ)‖ := by
    intro N
    have hae : ⇑(a N - (w : Lp ℝ 2 μ)) =ᵐ[μ] fun x ↦ A N x - c := by
      filter_upwards [Lp.coeFn_sub (a N) (w : Lp ℝ 2 μ), haeA N, hc'] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hsm : AEStronglyMeasurable (fun x ↦ A N x - c) μ :=
      (Lp.aestronglyMeasurable _).congr hae
    have hfin : eLpNorm (fun x ↦ A N x - c) 2 μ ≠ ⊤ := by
      rw [← eLpNorm_congr_ae hae]; exact Lp.eLpNorm_ne_top _
    calc ∫ x, |A N x - c| ∂μ = ∫ x, ‖A N x - c‖ ∂μ := by simp only [Real.norm_eq_abs]
      _ = (eLpNorm (fun x ↦ A N x - c) 1 μ).toReal := by
        rw [integral_norm_eq_lintegral_enorm hsm, eLpNorm_one_eq_lintegral_enorm]
      _ ≤ (eLpNorm (fun x ↦ A N x - c) 2 μ).toReal :=
        ENNReal.toReal_mono hfin (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) hsm)
      _ = ‖a N - (w : Lp ℝ 2 μ)‖ := by rw [Lp.norm_def, eLpNorm_congr_ae hae]
  have hL1 : Tendsto (fun N ↦ ∫ x, |A N x - c| ∂μ) atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ integral_nonneg fun x ↦ abs_nonneg _) hbound hconv
  -- identify the constant
  have hint : ∀ N, Integrable (A N) μ := fun N ↦
    ((Lp.memLp (a N)).integrable (by norm_num)).congr (haeA N)
  have hfint : ∀ g : RealGroup, ∫ x, f (g • x) ∂μ = ∫ x, f x ∂μ := by
    intro g
    rw [← integral_map (BL.meas_smul g).aemeasurable, hμ.2.1 g]
    rw [hμ.2.1 g]; exact hf.aestronglyMeasurable
  have hAint : ∀ N, 1 ≤ N → ∫ x, A N x ∂μ = ∫ x, f x ∂μ := by
    intro N hN
    simp only [hA]
    rw [integral_const_mul, integral_finset_sum]
    · simp only [hfint, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp
    · intro i _
      exact (fmem.comp_measurePreserving (BL.mp hμ _)).integrable (by norm_num)
  have hcf : c = ∫ y, f y ∂μ := by
    have hle : ∀ᶠ N in atTop, |∫ y, f y ∂μ - c| ≤ ∫ x, |A N x - c| ∂μ := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      rw [← hAint N hN]
      have : ∫ x, A N x ∂μ - c = ∫ x, (A N x - c) ∂μ := by
        rw [integral_sub (hint N) (integrable_const c)]; simp
      rw [this]
      exact abs_integral_le_integral_abs
    have := ge_of_tendsto hL1 hle
    have h0 : |∫ y, f y ∂μ - c| = 0 := le_antisymm this (abs_nonneg _)
    rw [abs_eq_zero, sub_eq_zero] at h0
    exact h0.symm
  rw [← hcf]
  exact hL1

namespace mixing

theorem borelL : BorelSpace LatticeSpace := ⟨rfl⟩

theorem mpS (μ : Measure LatticeSpace)
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) (g : RealGroup) :
    MeasurePreserving (fun y : LatticeSpace ↦ g • y) μ μ := by
  have := borelL
  exact ⟨(continuous_const_smul g).measurable, hμ g⟩

noncomputable def T (μ : Measure LatticeSpace)
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) (g : RealGroup) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ (fun y : LatticeSpace ↦ g⁻¹ • y)
    (mpS μ hμ g⁻¹)).toContinuousLinearMap

theorem T_apply (μ : Measure LatticeSpace)
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) (g : RealGroup)
    (v : Lp ℝ 2 μ) :
    T μ hμ g v = Lp.compMeasurePreserving (fun y : LatticeSpace ↦ g⁻¹ • y) (mpS μ hμ g⁻¹) v :=
  rfl

theorem cmp_congr {μ : Measure LatticeSpace} {f f' : LatticeSpace → LatticeSpace} (h : f = f')
    (hf : MeasurePreserving f μ μ) (hf' : MeasurePreserving f' μ μ) (v : Lp ℝ 2 μ) :
    Lp.compMeasurePreserving f hf v = Lp.compMeasurePreserving f' hf' v := by
  subst h; rfl

noncomputable def rep (μ : Measure LatticeSpace)
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) :
    RealGroup →* (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) where
  toFun := T μ hμ
  map_one' := by
    ext1 v
    rw [T_apply, cmp_congr (f' := id) (by funext y; simp) _ (MeasurePreserving.id μ)]
    simp
  map_mul' g h := by
    ext1 v
    change T μ hμ (g * h) v = T μ hμ g (T μ hμ h v)
    simp only [T_apply]
    rw [← Lp.compMeasurePreserving_comp_apply]
    exact cmp_congr (by funext y; simp [mul_inv_rev, mul_smul]) _ _ v

theorem rep_apply (μ : Measure LatticeSpace)
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) (g : RealGroup)
    (v : Lp ℝ 2 μ) :
    rep μ hμ g v = Lp.compMeasurePreserving (fun y : LatticeSpace ↦ g⁻¹ • y) (mpS μ hμ g⁻¹) v :=
  rfl

theorem rep_norm (μ : Measure LatticeSpace)
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) (g : RealGroup)
    (v : Lp ℝ 2 μ) : ‖rep μ hμ g v‖ = ‖v‖ := by
  rw [rep_apply, Lp.norm_compMeasurePreserving]

/-- vectors along which a curve acts continuously at 0 -/
def Sg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → F →L[ℝ] F) : Set F :=
  {w | Tendsto (fun r ↦ A r w) (𝓝 0) (𝓝 w)}

theorem Sg_closed {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → F →L[ℝ] F)
    (hA : ∀ r w, ‖A r w‖ = ‖w‖) : IsClosed (Sg A) := by
  refine isClosed_of_closure_subset fun w hw ↦ ?_
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨w', hw', hd⟩ := Metric.mem_closure_iff.1 hw (ε / 3) (by linarith)
  filter_upwards [Metric.tendsto_nhds.1 hw' (ε / 3) (by linarith)] with r hr
  have h1 : dist (A r w) (A r w') = dist w w' := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hA]
  calc dist (A r w) w ≤ dist (A r w) (A r w') + dist (A r w') w' + dist w' w :=
        dist_triangle4 _ _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [h1, dist_comm w' w]; gcongr
    _ = ε := by ring

theorem Sg_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → F →L[ℝ] F)
    {v w : F} (hv : v ∈ Sg A) (hw : w ∈ Sg A) : v + w ∈ Sg A := by
  simp only [Sg, Set.mem_ofPred_eq, map_add] at *
  exact hv.add hw

theorem Sg_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → F →L[ℝ] F)
    (a : ℝ) {v : F} (hv : v ∈ Sg A) : a • v ∈ Sg A := by
  simp only [Sg, Set.mem_ofPred_eq, map_smul] at *
  exact hv.const_smul a

theorem Sg_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : ℝ → F →L[ℝ] F) :
    (0 : F) ∈ Sg A := by
  simp [Sg]

theorem uu_cont : Continuous uu := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem ll_cont : Continuous ll := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem uu_zero : uu 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [uu]

theorem ll_zero : ll 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ll]

theorem dd_neg_inv (t : ℝ) : (dd (-t))⁻¹ = dd t := by
  refine inv_eq_of_mul_eq_one_right ?_
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;> simp [dd, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]


theorem memLpB (μ : Measure LatticeSpace) [IsFiniteMeasure μ] (F : LatticeSpace → ℝ)
    (hF : Continuous F) (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C) : MemLp F 2 μ := by
  have := borelL
  exact MemLp.of_bound hF.aestronglyMeasurable C (ae_of_all _ hC)

theorem normsq (μ : Measure LatticeSpace) (u : Lp ℝ 2 μ) (φ : LatticeSpace → ℝ)
    (h : (u : LatticeSpace → ℝ) =ᵐ[μ] φ) : ‖u‖ ^ 2 = ∫ x, φ x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  simp [hx, sq]

theorem cont_vec (μ : Measure LatticeSpace) [IsFiniteMeasure μ]
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ)
    (γ : ℝ → RealGroup) (hγ : Continuous γ) (h0 : γ 0 = 1)
    (F : LatticeSpace → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C) :
    (memLpB μ F hF C hC).toLp F ∈ Sg (fun r ↦ rep μ hμ (γ r)) := by
  have := borelL
  set v := (memLpB μ F hF C hC).toLp F
  have hG : ∀ r, MemLp (fun x ↦ F ((γ r)⁻¹ • x)) 2 μ := fun r ↦
    memLpB μ _ (hF.comp (continuous_const_smul _)) C (fun x ↦ hC _)
  have hrep : ∀ r, rep μ hμ (γ r) v = (hG r).toLp (fun x ↦ F ((γ r)⁻¹ • x)) := fun r ↦ rfl
  have hae : ∀ r, ((rep μ hμ (γ r) v - v : Lp ℝ 2 μ) : LatticeSpace → ℝ) =ᵐ[μ]
      fun x ↦ F ((γ r)⁻¹ • x) - F x := by
    intro r
    filter_upwards [Lp.coeFn_sub (rep μ hμ (γ r) v) v, (hG r).coeFn_toLp,
      (memLpB μ F hF C hC).coeFn_toLp] with x h1 h2 h3
    rw [h1, Pi.sub_apply, hrep, h2, h3]
  have hsq : Tendsto (fun r ↦ ‖rep μ hμ (γ r) v - v‖ ^ 2) (𝓝 0) (𝓝 0) := by
    simp_rw [fun r ↦ normsq μ _ _ (hae r)]
    have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := 𝓝 (0 : ℝ))
      (F := fun r x ↦ (F ((γ r)⁻¹ • x) - F x) ^ 2) (f := fun _ ↦ 0) (fun _ ↦ (C + C) ^ 2)
      (Eventually.of_forall fun r ↦
        (((hF.comp (continuous_const_smul _)).sub hF).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun r ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · simpa [Real.norm_eq_abs] using hC ((γ r)⁻¹ • x)
        · simpa [Real.norm_eq_abs] using hC x)
      (integrable_const _)
      (ae_of_all _ fun x ↦ by
        have hc : Continuous fun r ↦ (F ((γ r)⁻¹ • x) - F x) ^ 2 :=
          ((hF.comp ((hγ.inv).smul continuous_const)).sub continuous_const).pow 2
        simpa [h0] using hc.tendsto 0)
    simpa using hlim
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have := (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this

/-- continuous vectors -/
def E0 (μ : Measure LatticeSpace)
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) :
    Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {v | ∀ g, rep μ hμ g v ∈ Sg (fun r ↦ rep μ hμ (uu r)) ∧
    rep μ hμ g v ∈ Sg (fun r ↦ rep μ hμ (ll r))}
  add_mem' {a b} ha hb g := by
    simp only [map_add]
    exact ⟨Sg_add _ (ha g).1 (hb g).1, Sg_add _ (ha g).2 (hb g).2⟩
  zero_mem' g := by
    simp only [map_zero]
    exact ⟨Sg_zero _, Sg_zero _⟩
  smul_mem' a b hb g := by
    simp only [map_smul]
    exact ⟨Sg_smul _ a (hb g).1, Sg_smul _ a (hb g).2⟩

theorem E0_closed (μ : Measure LatticeSpace)
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) :
    IsClosed (E0 μ hμ : Set (Lp ℝ 2 μ)) := by
  have h : (E0 μ hμ : Set (Lp ℝ 2 μ)) = ⋂ g, ((rep μ hμ g) ⁻¹' Sg (fun r ↦ rep μ hμ (uu r)) ∩
      (rep μ hμ g) ⁻¹' Sg (fun r ↦ rep μ hμ (ll r))) := by
    ext v
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    rfl
  rw [h]
  exact isClosed_iInter fun g ↦
    ((Sg_closed _ fun r w ↦ rep_norm μ hμ _ w).preimage (rep μ hμ g).continuous).inter
      ((Sg_closed _ fun r w ↦ rep_norm μ hμ _ w).preimage (rep μ hμ g).continuous)

theorem E0_inv (μ : Measure LatticeSpace)
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) (h : RealGroup)
    (v : Lp ℝ 2 μ) (hv : v ∈ E0 μ hμ) : rep μ hμ h v ∈ E0 μ hμ := by
  intro g
  have : rep μ hμ g (rep μ hμ h v) = rep μ hμ (g * h) v := by rw [map_mul]; rfl
  rw [this]
  exact hv (g * h)

noncomputable def rep0 (μ : Measure LatticeSpace)
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) :
    RealGroup →* (E0 μ hμ →L[ℝ] E0 μ hμ) where
  toFun g := ((rep μ hμ g).comp (E0 μ hμ).subtypeL).codRestrict (E0 μ hμ)
    (fun v ↦ E0_inv μ hμ g v.1 v.2)
  map_one' := by
    ext v
    simp
  map_mul' g h := by
    ext v
    simp only [map_mul]
    rfl

theorem rep0_coe (μ : Measure LatticeSpace)
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ) (g : RealGroup)
    (v : E0 μ hμ) : ((rep0 μ hμ g v : E0 μ hμ) : Lp ℝ 2 μ) = rep μ hμ g v := rfl

theorem toLp_mem_E0 (μ : Measure LatticeSpace) [IsFiniteMeasure μ]
    (hμ : ∀ g : RealGroup, Measure.map (fun y : LatticeSpace ↦ g • y) μ = μ)
    (F : LatticeSpace → ℝ) (hF : Continuous F) (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C) :
    (memLpB μ F hF C hC).toLp F ∈ E0 μ hμ := by
  intro g
  have hFg : Continuous fun x ↦ F (g⁻¹ • x) := hF.comp (continuous_const_smul _)
  exact ⟨cont_vec μ hμ uu uu_cont uu_zero _ hFg C (fun x ↦ hC _),
    cont_vec μ hμ ll ll_cont ll_zero _ hFg C (fun x ↦ hC _)⟩

end mixing

/-- mixing of the diagonal flow against bounded densities (uses `hm_mixing`, `InvConst`). -/
theorem mixing (μ : Measure LatticeSpace) (hμ : Good μ) (f : LatticeSpace → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) (ρ : LatticeSpace → ℝ) (hρ : MemLp ρ 2 μ) :
    Tendsto (fun t ↦ ∫ x, f (dd t • x) * ρ x ∂μ) atTop
      (𝓝 ((∫ x, f x ∂μ) * ∫ x, ρ x ∂μ)) := by
  have hB := mixing.borelL
  obtain ⟨hprob, hinv, hconst, -⟩ := hμ
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hc
  set c := ∫ x, f x ∂μ with hcdef
  set F : LatticeSpace → ℝ := fun x ↦ f x - c with hFdef
  have hFc : Continuous F := hf.sub continuous_const
  have hFb : ∀ x, ‖F x‖ ≤ C + ‖c‖ := fun x ↦ (norm_sub_le _ _).trans (by gcongr; exact hC x)
  have hfint : Integrable f μ :=
    (mixing.memLpB μ f hf C hC).integrable one_le_two
  have hρint : Integrable ρ μ := hρ.integrable one_le_two
  set K := mixing.E0 μ hinv
  have : CompleteSpace K := (mixing.E0_closed μ hinv).completeSpace_coe
  set v := (mixing.memLpB μ F hFc _ hFb).toLp F
  let v0 : K := ⟨v, mixing.toLp_mem_E0 μ hinv F hFc _ hFb⟩
  let w0 : K := K.orthogonalProjectionOnto (hρ.toLp ρ)
  have hv0 : ∀ x : K, (∀ g, mixing.rep0 μ hinv g x = x) → inner ℝ v0 x = 0 := by
    intro x hx
    rw [Submodule.coe_inner]
    have hx' : ∀ g, mixing.rep μ hinv g x = x := fun g ↦ congrArg Subtype.val (hx g)
    have hae : ∀ g : RealGroup,
        (fun y ↦ ((x : Lp ℝ 2 μ) : LatticeSpace → ℝ) (g • y)) =ᵐ[μ] (x : Lp ℝ 2 μ) := by
      intro g
      have h1 := Lp.coeFn_compMeasurePreserving (x : Lp ℝ 2 μ) (mixing.mpS μ hinv g⁻¹⁻¹)
      rw [← mixing.rep_apply μ hinv g⁻¹, hx'] at h1
      filter_upwards [h1] with y hy
      simp only [Function.comp, inv_inv] at hy
      exact hy.symm
    obtain ⟨c', hc'⟩ := hconst _ (Lp.memLp _) hae
    rw [L2.inner_def]
    calc ∫ a, inner ℝ ((v0 : Lp ℝ 2 μ) a) ((x : Lp ℝ 2 μ) a) ∂μ = ∫ a, F a * c' ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hc', (mixing.memLpB μ F hFc _ hFb).coeFn_toLp] with a h1 h2
          change inner ℝ (v a) _ = _
          rw [h1, h2, Real.inner_apply]
      _ = (∫ a, F a ∂μ) * c' := integral_mul_const _ _
      _ = 0 := by
          rw [hFdef, integral_sub hfint (integrable_const c)]
          simp [hcdef]
  have hm := (hm_mixing (mixing.rep0 μ hinv) (fun g w ↦ by
      rw [← Submodule.norm_coe, mixing.rep0_coe, mixing.rep_norm, Submodule.norm_coe])
    (fun w ↦ tendsto_subtype_rng.2 (by simpa [mixing.rep0_coe, mixing.Sg] using (w.2 1).1))
    (fun w ↦ tendsto_subtype_rng.2 (by simpa [mixing.rep0_coe, mixing.Sg] using (w.2 1).2))
    v0 w0 hv0).2
  have key : ∀ t : ℝ, inner ℝ (mixing.rep0 μ hinv (dd (-t)) v0) w0 =
      ∫ x, f (dd t • x) * ρ x ∂μ - c * ∫ x, ρ x ∂μ := by
    intro t
    show inner ℝ (mixing.rep0 μ hinv (dd (-t)) v0) (K.orthogonalProjectionOnto (hρ.toLp ρ)) = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, mixing.rep0_coe,
      L2.inner_def]
    have hG : MemLp (fun x ↦ F ((dd (-t))⁻¹ • x)) 2 μ :=
      mixing.memLpB μ _ (hFc.comp (continuous_const_smul _)) _ (fun x ↦ hFb _)
    have hrep : mixing.rep μ hinv (dd (-t)) v = hG.toLp (fun x ↦ F ((dd (-t))⁻¹ • x)) := rfl
    have hfb : Integrable (fun x ↦ f (dd t • x) * ρ x) μ :=
      hρint.bdd_mul (hf.comp (continuous_const_smul _)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ hC _)
    calc ∫ a, inner ℝ ((mixing.rep μ hinv (dd (-t)) (v0 : Lp ℝ 2 μ)) a) ((hρ.toLp ρ) a) ∂μ
        = ∫ a, f (dd t • a) * ρ a - c * ρ a ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hG.coeFn_toLp, hρ.coeFn_toLp] with a h1 h2
          change inner ℝ ((mixing.rep μ hinv (dd (-t)) v) a) _ = _
          rw [hrep, h1, h2, Real.inner_apply, mixing.dd_neg_inv]
          simp only [hFdef]
          ring
      _ = _ := by
          rw [integral_sub hfb (hρint.const_mul c), integral_const_mul]
  have := hm.add_const (c * ∫ x, ρ x ∂μ)
  simp only [key, sub_add_cancel, zero_add] at this
  exact this


namespace HO

theorem mval (A B : RealGroup) : ((A * B : RealGroup) : Matrix (Fin 2) (Fin 2) ℝ) =
    (A : Matrix (Fin 2) (Fin 2) ℝ) * (B : Matrix (Fin 2) (Fin 2) ℝ) := rfl

theorem app (A : RealGroup) (i j : Fin 2) : A i j = (A : Matrix (Fin 2) (Fin 2) ℝ) i j := rfl

theorem uu_val (x : ℝ) : (uu x : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := rfl

theorem dd_val (x : ℝ) :
    (dd x : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.exp x, 0; 0, Real.exp (-x)] := rfl

theorem one_val : ((1 : RealGroup) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := rfl

theorem mapv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g : RealGroup) :
      Matrix (Fin 2) (Fin 2) ℝ) = (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast) := rfl

theorem uu_add (a b : ℝ) : uu a * uu b = uu (a + b) := by
  apply Subtype.ext
  rw [mval, uu_val, uu_val, uu_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem dd_mul_neg (t : ℝ) : dd (-t) * dd t = 1 := by
  apply Subtype.ext
  rw [mval, dd_val, dd_val, one_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]

theorem uu_one_mem : uu 1 ∈ integralSubgroup := by
  refine ⟨⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, ?_⟩
  apply Subtype.ext
  refine (mapv _).trans ?_
  rw [uu_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem mul_uu_one_smul (g : RealGroup) : (g * uu 1) • x0 = g • x0 := by
  rw [mul_smul]
  congr 1
  show (uu 1 : RealGroup) • (QuotientGroup.mk 1 : LatticeSpace) = QuotientGroup.mk 1
  rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq]
  simpa using integralSubgroup.inv_mem uu_one_mem

theorem continuous_uu : Continuous uu := by
  refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

/-- the correction element `dd t * h * uu (-r) * dd (-t)` -/
noncomputable def kk (h : RealGroup) (t : ℝ) : RealGroup :=
  dd t * h * uu (-(h 0 1 / h 0 0)) * dd (-t)

theorem kk_spec (h : RealGroup) (t s : ℝ) :
    kk h t * (dd t * uu (s + h 0 1 / h 0 0)) = dd t * h * uu s := by
  simp only [kk, mul_assoc]
  rw [← mul_assoc (dd (-t)), dd_mul_neg, one_mul, uu_add]
  congr 3; ring

theorem kk_entries (h : RealGroup) (t : ℝ) (h0 : (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0) :
    (kk h t : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ∧
    (kk h t : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
    (kk h t : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      Real.exp (-t) * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 * Real.exp (-t) ∧
    (kk h t : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = ((h : Matrix (Fin 2) (Fin 2) ℝ) 0 0)⁻¹ := by
  have hdet := h.2
  rw [Matrix.det_fin_two] at hdet
  have hk : (kk h t : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.exp t, 0; 0, Real.exp (-t)] *
      (h : Matrix (Fin 2) (Fin 2) ℝ) * !![1, -((h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 /
        (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0); 0, 1] * !![Real.exp (-t), 0; 0, Real.exp (- -t)] := rfl
  rw [hk]; clear hk
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp
  have e : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have hd : (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1 - (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
      ((h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0) =
      ((h : Matrix (Fin 2) (Fin 2) ℝ) 0 0)⁻¹ := by
    field_simp; linear_combination hdet
  refine ⟨?_, ?_, ?_⟩
  · linear_combination ((h : Matrix (Fin 2) (Fin 2) ℝ) 0 0) * e
  · field_simp; ring
  · rw [← hd]; linear_combination (-((h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 *
      ((h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 / (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0)) +
      (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1) * e

theorem box_of_nhds (W0 : Set RealGroup) (hW0 : W0 ∈ 𝓝 (1 : RealGroup)) :
    ∃ η > 0, ∀ g : RealGroup, |g 0 0 - 1| < η → |g 0 1| < η → |g 1 0| < η →
      |g 1 1 - 1| < η → g ∈ W0 := by
  obtain ⟨U, hU, hUW⟩ := (mem_nhds_subtype _ _ _).1 hW0
  have hU' : U ∈ 𝓝 ((1 : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → Fin 2 → ℝ) := by
    simpa using hU
  obtain ⟨η, hη, hball⟩ := (Metric.mem_nhds_iff (α := Fin 2 → Fin 2 → ℝ)).1 hU'
  refine ⟨η, hη, fun g h00 h01 h10 h11 => hUW (hball ?_)⟩
  have key : ∀ i j, dist ((g : Matrix (Fin 2) (Fin 2) ℝ) i j)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) < η := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [Real.dist_eq] at * <;> assumption
  exact Metric.mem_ball.2 ((dist_pi_lt_iff hη).2 fun i => (dist_pi_lt_iff hη).2 fun j => key i j)

theorem near (W0 : Set RealGroup) (hW0 : W0 ∈ 𝓝 (1 : RealGroup)) :
    ∃ W ∈ 𝓝 (1 : RealGroup), ∀ h ∈ W, ∀ t : ℝ, 0 ≤ t → kk h t ∈ W0 := by
  obtain ⟨η, hη, hbox⟩ := box_of_nhds W0 hW0
  set η' := min (η / 2) (1 / 2) with hη'def
  have hη' : 0 < η' := lt_min (by linarith) (by norm_num)
  have hη'1 : η' ≤ η / 2 := min_le_left _ _
  have hη'2 : η' ≤ 1 / 2 := min_le_right _ _
  have c00 : Continuous fun h : RealGroup => h 0 0 := continuous_subtype_val.matrix_elem 0 0
  have c10 : Continuous fun h : RealGroup => h 1 0 := continuous_subtype_val.matrix_elem 1 0
  refine ⟨{h | |h 0 0 - 1| < η'} ∩ {h | |h 1 0| < η'}, Filter.inter_mem ?_ ?_, ?_⟩
  · exact (isOpen_lt (continuous_abs.comp (c00.sub continuous_const)) continuous_const).mem_nhds
      (by simp [one_val, hη'])
  · exact (isOpen_lt (continuous_abs.comp c10) continuous_const).mem_nhds
      (by simp [one_val, hη'])
  · rintro h ⟨h00, h10⟩ t ht
    simp only [Set.mem_ofPred_eq] at h00 h10
    have ha : 1 / 2 < h 0 0 := by have := (abs_lt.1 h00).1; linarith
    have hne : h 0 0 ≠ 0 := by intro h'; rw [h'] at ha; norm_num at ha
    obtain ⟨e00, e01, e10, e11⟩ := kk_entries h t hne
    have e00 : kk h t 0 0 = h 0 0 := e00
    have e01 : kk h t 0 1 = 0 := e01
    have e10 : kk h t 1 0 = Real.exp (-t) * h 1 0 * Real.exp (-t) := e10
    have e11 : kk h t 1 1 = (h 0 0)⁻¹ := e11
    have he : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have he0 : 0 < Real.exp (-t) := Real.exp_pos _
    apply hbox
    · rw [e00]; linarith
    · rw [e01]; simpa using hη
    · rw [e10, abs_mul, abs_mul, abs_of_pos he0]
      have h1 : Real.exp (-t) * |h 1 0| ≤ |h 1 0| := by
        nlinarith [abs_nonneg (h 1 0)]
      have h2 : Real.exp (-t) * |h 1 0| * Real.exp (-t) ≤ Real.exp (-t) * |h 1 0| := by
        nlinarith [abs_nonneg (h 1 0)]
      linarith
    · rw [e11]
      have ha0 : 0 < h 0 0 := by linarith
      rw [show (h 0 0)⁻¹ - 1 = (1 - h 0 0) / h 0 0 by field_simp, abs_div, abs_of_pos ha0,
        div_lt_iff₀ ha0, abs_sub_comm]
      nlinarith

end HO

/-- equidistribution of expanding closed horocycles (uses `mixing`, `Thick`, `unif_cont`). -/
theorem horocycle (μ : Measure LatticeSpace) (hμ : Good μ) (f : LatticeSpace → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..1, f ((dd t * uu s) • x0)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  haveI : BorelSpace RealGroup := ⟨rfl⟩
  haveI : BorelSpace LatticeSpace := ⟨rfl⟩
  haveI : IsProbabilityMeasure μ := hμ.1
  obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hc
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨W0, hW0, hfW0⟩ := unif_cont f hf hc (ε / 3) (by linarith)
  obtain ⟨W, hW, hWk⟩ := HO.near W0 hW0
  obtain ⟨κ, hκ, hκW, C, hC⟩ := hμ.2.2.2 W hW
  let lam : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  haveI : IsProbabilityMeasure lam := ⟨by simp [lam]⟩
  let P : Measure (RealGroup × ℝ) := κ.prod lam
  let F : RealGroup × ℝ → LatticeSpace := fun q => (q.1 * uu q.2) • x0
  have hFc : Continuous F :=
    Continuous.smul (f := fun q : RealGroup × ℝ => q.1 * uu q.2) (g := fun _ => x0)
      (continuous_fst.mul (HO.continuous_uu.comp continuous_snd)) continuous_const
  have hFm : Measurable F := hFc.measurable
  let ν : Measure LatticeSpace := P.map F
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hFm.aemeasurable
  have hνE : ∀ E, MeasurableSet E → ν E ≤ C * μ E := by
    intro E hE
    refine le_trans (le_of_eq ?_) (hC E hE)
    rw [Measure.map_apply hFm hE, Measure.prod_apply (hFm hE)]
    refine lintegral_congr fun h => ?_
    rw [← lintegral_indicator_one (s := Prod.mk h ⁻¹' (F ⁻¹' E)) (measurable_prodMk_left (hFm hE))]
    refine lintegral_congr fun s => ?_
    by_cases hx : (h * uu s) • x0 ∈ E
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show s ∈ Prod.mk h ⁻¹' (F ⁻¹' E) from hx)]
      rfl
    · rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show s ∉ Prod.mk h ⁻¹' (F ⁻¹' E) from hx)]
  have hνμ : ν ≪ μ := Measure.AbsolutelyContinuous.mk fun s hs h0 => by
    have := hνE s hs
    rw [h0, mul_zero] at this
    exact le_antisymm this bot_le
  let ρ : LatticeSpace → ℝ := fun x => (ν.rnDeriv μ x).toReal
  have hρle : ∀ᵐ x ∂μ, ν.rnDeriv μ x ≤ C :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      fun s hs _ => by
        rw [Measure.setLIntegral_rnDeriv hνμ, setLIntegral_const]
        exact hνE s hs
  have hρ : MemLp ρ 2 μ := by
    refine MemLp.of_bound (Measure.measurable_rnDeriv _ _).ennreal_toReal.aestronglyMeasurable
      C ?_
    filter_upwards [hρle] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal C.coe_nonneg (by simpa using hx)
  have hint1 : ∫ x, ρ x ∂μ = 1 := by
    simp only [ρ]
    rw [Measure.integral_toReal_rnDeriv hνμ]
    simp
  have hmix := mixing μ hμ f hf hc ρ hρ
  rw [hint1, mul_one] at hmix
  have hGc : ∀ t, Continuous fun q : RealGroup × ℝ => f (dd t • F q) := fun t =>
    hf.comp ((continuous_const_smul _).comp hFc)
  have hGi : ∀ t, Integrable (fun q : RealGroup × ℝ => f (dd t • F q)) P := fun t =>
    Integrable.of_bound (hGc t).aestronglyMeasurable M (ae_of_all _ fun q => hM _)
  have hJ : ∀ t, ∫ x, f (dd t • x) * ρ x ∂μ =
      ∫ h, (∫ s in Set.Icc (0 : ℝ) 1, f (dd t • ((h * uu s) • x0))) ∂κ := by
    intro t
    have hgc : Continuous fun y : LatticeSpace => f (dd t • y) :=
      hf.comp (continuous_const_smul _)
    rw [show (fun x => f (dd t • x) * ρ x) = fun x => ρ x * f (dd t • x) from
      funext fun x => mul_comm _ _]
    rw [integral_toReal_rnDeriv_mul hνμ,
      integral_map hFm.aemeasurable hgc.aestronglyMeasurable, integral_prod _ (hGi t)]
  have hkey : ∀ t : ℝ, 0 ≤ t → ∀ h ∈ W,
      |(∫ s in Set.Icc (0 : ℝ) 1, f (dd t • ((h * uu s) • x0))) -
        ∫ s in (0 : ℝ)..1, f ((dd t * uu s) • x0)| ≤ ε / 3 := by
    intro t ht h hh
    set r := h 0 1 / h 0 0 with hr
    set φ : ℝ → ℝ := fun s => f ((dd t * uu s) • x0) with hφ
    have hφc : Continuous φ :=
      hf.comp (Continuous.smul (f := fun s => dd t * uu s) (g := fun _ => x0)
        (continuous_const.mul HO.continuous_uu) continuous_const)
    have hφp : Function.Periodic φ 1 := fun s => by
      simp only [φ]
      rw [← HO.uu_add, ← mul_assoc, HO.mul_uu_one_smul]
    have h1 : ∫ s in (0 : ℝ)..1, φ (s + r) = ∫ s in (0 : ℝ)..1, φ s := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 r]
      simpa using hφp.intervalIntegral_add_eq r 0
    have h2 : ∀ s, f (dd t • ((h * uu s) • x0)) = f (HO.kk h t • ((dd t * uu (s + r)) • x0)) :=
      fun s => by
        rw [← mul_smul, ← mul_smul, HO.kk_spec, mul_assoc]
    have hc1 : Continuous fun s => f (dd t • ((h * uu s) • x0)) :=
      hf.comp ((continuous_const_smul _).comp
        (Continuous.smul (f := fun s => h * uu s) (g := fun _ => x0)
          (continuous_const.mul HO.continuous_uu) continuous_const))
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, ← h1]
    have hsub := intervalIntegral.integral_sub (hc1.intervalIntegrable 0 1)
        (show IntervalIntegrable (fun s => φ (s + r)) volume 0 1 from
          (hφc.comp (continuous_add_const r)).intervalIntegrable _ _)
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := ε / 3)
      (f := fun s => f (dd t • ((h * uu s) • x0)) - φ (s + r)) (fun s _ => by
        rw [h2, Real.norm_eq_abs]
        exact (hfW0 _ (hWk h hh t ht) _).le)
    rw [hsub] at this
    simpa using this
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hmix (ε / 3) (by linarith)
  refine ⟨max T 0, fun t ht => ?_⟩
  have hT' := hT t (le_of_max_le_left ht)
  have ht0 : 0 ≤ t := le_of_max_le_right ht
  rw [hJ t, Real.dist_eq] at hT'
  rw [Real.dist_eq]
  have hAi : Integrable (fun h => ∫ s in Set.Icc (0 : ℝ) 1, f (dd t • ((h * uu s) • x0))) κ :=
    (hGi t).integral_prod_left
  have hJI : |(∫ h, (∫ s in Set.Icc (0 : ℝ) 1, f (dd t • ((h * uu s) • x0))) ∂κ) -
      ∫ s in (0 : ℝ)..1, f ((dd t * uu s) • x0)| ≤ ε / 3 := by
    have hc : ∫ _h, (∫ s in (0 : ℝ)..1, f ((dd t * uu s) • x0)) ∂κ =
        ∫ s in (0 : ℝ)..1, f ((dd t * uu s) • x0) := by simp
    have hs := integral_sub hAi
      (integrable_const (μ := κ) (∫ s in (0 : ℝ)..1, f ((dd t * uu s) • x0)))
    rw [hc] at hs
    rw [← hs]
    have := norm_integral_le_of_norm_le_const (μ := κ) (C := ε / 3)
      (f := fun h => (∫ s in Set.Icc (0 : ℝ) 1, f (dd t • ((h * uu s) • x0))) -
        ∫ s in (0 : ℝ)..1, f ((dd t * uu s) • x0))
      (by
        filter_upwards [mem_ae_iff.2 hκW] with h hh
        rw [Real.norm_eq_abs]
        exact hkey t ht0 h hh)
    simpa using this
  have := abs_sub_le (∫ s in (0 : ℝ)..1, f ((dd t * uu s) • x0))
    (∫ h, (∫ s in Set.Icc (0 : ℝ) 1, f (dd t • ((h * uu s) • x0))) ∂κ) (∫ x, f x ∂μ)
  have h3 := abs_sub_comm (∫ s in (0 : ℝ)..1, f ((dd t * uu s) • x0))
    (∫ h, (∫ s in Set.Icc (0 : ℝ) 1, f (dd t • ((h * uu s) • x0))) ∂κ)
  linarith

/-! ## Part FINAL -/

def primesF : Filter ℕ := atTop ⊓ Filter.principal {p : ℕ | p.Prime}

namespace CC

lemma coe_uu (x : ℝ) : (uu x : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := rfl

lemma coe_dd (t : ℝ) :
    (dd t : Matrix (Fin 2) (Fin 2) ℝ) = !![Real.exp t, 0; 0, Real.exp (-t)] := rfl

lemma uu_add (a b : ℝ) : uu a * uu b = uu (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_uu, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma uu_zero : uu 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_uu]

lemma uu_cont : Continuous uu := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.mpr ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [uu] <;> fun_prop

def uuZ (z : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, z; 0, 1], by simp [Matrix.det_fin_two]⟩

lemma coe_uuZ (z : ℤ) : (uuZ z : Matrix (Fin 2) (Fin 2) ℤ) = !![1, z; 0, 1] := rfl

lemma uu_int_mem (z : ℤ) : uu z ∈ integralSubgroup := by
  refine ⟨uuZ z, ?_⟩
  refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
  rw [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, coe_uuZ, coe_uu]
  fin_cases i <;> fin_cases j <;> simp

lemma smul_x0_of_mem (g h : RealGroup) (hh : h ∈ integralSubgroup) :
    (g * h) • x0 = g • x0 := by
  simp only [x0, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  exact QuotientGroup.mk_mul_of_mem g hh

lemma exp_log_sqrt (p : ℕ) (hp : 0 < p) :
    Real.exp (Real.log (Real.sqrt p)) = Real.sqrt p :=
  Real.exp_log (Real.sqrt_pos.2 (by exact_mod_cast hp))

lemma uu_dd (p : ℕ) (hp : 0 < p) (t : ℝ) :
    uu t * dd (Real.log (Real.sqrt p)) = dd (Real.log (Real.sqrt p)) * uu (t / p) := by
  have h1 := exp_log_sqrt p hp
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_uu, coe_dd, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Real.exp_neg, h1]
  field_simp
  linear_combination (-t) * hsq

lemma uu1_dd_neg (p : ℕ) (hp : 0 < p) :
    uu 1 * dd (-Real.log (Real.sqrt p)) = dd (-Real.log (Real.sqrt p)) * uu p := by
  have h1 := exp_log_sqrt p hp
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 (by exact_mod_cast hp)
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt (by positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_uu, coe_dd, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Real.exp_neg, h1]
  field_simp
  linear_combination hsq

/-- the (unnormalised) Hecke sum -/
noncomputable def hk (p : ℕ) (g : LatticeSpace → ℝ) : ℝ :=
  (∑ b ∈ Finset.range p, g ((uu b * dd (Real.log (Real.sqrt p))) • x0)) +
    g (dd (-Real.log (Real.sqrt p)) • x0)

lemma hk_uu1 (p : ℕ) (hp : 0 < p) (g : LatticeSpace → ℝ) :
    hk p (fun x => g (uu 1 • x)) = hk p g := by
  unfold hk
  congr 1
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have e1 : ∀ b : ℕ, uu 1 • (uu b * dd (Real.log (Real.sqrt ((q + 1 : ℕ) : ℝ)))) • x0 =
        (uu ((b + 1 : ℕ) : ℝ) * dd (Real.log (Real.sqrt ((q + 1 : ℕ) : ℝ)))) • x0 := by
      intro b
      rw [smul_smul, ← mul_assoc, uu_add]
      push_cast; ring_nf
    simp_rw [e1]
    rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun b =>
      g ((uu (b : ℝ) * dd (Real.log (Real.sqrt ((q + 1 : ℕ) : ℝ)))) • x0))]
    congr 1
    rw [uu_dd _ hp, div_self (by positivity), smul_x0_of_mem _ _ (by
      have := uu_int_mem 1
      simpa using this)]
    have : uu ((0 : ℕ) : ℝ) = 1 := by simp [uu_zero]
    rw [this, one_mul]
  · dsimp only
    rw [smul_smul, uu1_dd_neg p hp, smul_x0_of_mem _ _ (by
      have := uu_int_mem p
      simpa using this)]

lemma hk_uun (p : ℕ) (hp : 0 < p) (n : ℕ) (g : LatticeSpace → ℝ) :
    hk p (fun x => g (uu n • x)) = hk p g := by
  induction n with
  | zero => simp [uu_zero]
  | succ n ih =>
    have e : (fun x => g (uu ((n + 1 : ℕ) : ℝ) • x)) =
        fun x => (fun y => g (uu (n : ℝ) • y)) (uu 1 • x) := by
      funext x
      simp only [smul_smul, uu_add]
      push_cast; rfl
    rw [e]
    exact (hk_uu1 p hp (fun y => g (uu (n : ℝ) • y))).trans ih

lemma hk_sum (p : ℕ) {ι : Type*} (s : Finset ι) (g : ι → LatticeSpace → ℝ) :
    hk p (fun x => ∑ i ∈ s, g i x) = ∑ i ∈ s, hk p (g i) := by
  unfold hk
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]

lemma hk_mul (p : ℕ) (c : ℝ) (g : LatticeSpace → ℝ) :
    hk p (fun x => c * g x) = c * hk p g := by
  unfold hk
  rw [mul_add, Finset.mul_sum]

lemma hk_avg (p : ℕ) (hp : 0 < p) (N : ℕ) (hN : N ≠ 0) (g : LatticeSpace → ℝ) :
    hk p (fun x => (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, g (uu n • x)) = hk p g := by
  rw [hk_mul, hk_sum]
  simp_rw [hk_uun p hp]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hN), one_mul]

lemma hk_mono (p : ℕ) (g h : LatticeSpace → ℝ) (hgh : ∀ x, g x ≤ h x) : hk p g ≤ hk p h := by
  unfold hk
  exact add_le_add (Finset.sum_le_sum fun b _ => hgh _) (hgh _)

lemma hk_abs (p : ℕ) (g : LatticeSpace → ℝ) : |hk p g| ≤ hk p (fun x => |g x|) := by
  unfold hk
  exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) le_rfl)

lemma hk_sub_const (p : ℕ) (g : LatticeSpace → ℝ) (c : ℝ) :
    hk p (fun x => g x - c) = hk p g - ((p : ℝ) + 1) * c := by
  unfold hk
  rw [Finset.sum_sub_distrib]
  simp
  ring

lemma act_cont (y : LatticeSpace) : Continuous fun g : RealGroup => g • y :=
  continuous_id.smul continuous_const

lemma hk_integral (p : ℕ) (hp : 0 < p) (H : LatticeSpace → ℝ) (hH : Continuous H) :
    ∫ r in (0 : ℝ)..1, hk p (fun x => H (uu r • x)) =
      (p : ℝ) * (∫ u in (0 : ℝ)..1, H ((dd (Real.log (Real.sqrt p)) * uu u) • x0)) +
        ∫ r in (0 : ℝ)..1, H (uu r • dd (-Real.log (Real.sqrt p)) • x0) := by
  have hc1 : ∀ y, Continuous fun r => H (uu r • y) := fun y =>
    hH.comp ((act_cont y).comp uu_cont)
  have hφ : Continuous fun u => H ((dd (Real.log (Real.sqrt p)) * uu u) • x0) :=
    hH.comp ((act_cont x0).comp (continuous_const.mul uu_cont))
  have hpne : (p : ℝ) ≠ 0 := by positivity
  unfold hk
  rw [intervalIntegral.integral_add
    ((continuous_finset_sum _ fun b _ => hc1 _).intervalIntegrable _ _)
    ((hc1 _).intervalIntegrable _ _)]
  congr 1
  rw [intervalIntegral.integral_finsetSum (fun b _ => (hc1 _).intervalIntegrable _ _)]
  have key : ∀ b : ℕ, (∫ r in (0 : ℝ)..1,
      H (uu r • (uu (b : ℝ) * dd (Real.log (Real.sqrt p))) • x0)) =
      (p : ℝ) * ∫ u in ((b : ℝ) / p)..(((b + 1 : ℕ) : ℝ) / p),
        H ((dd (Real.log (Real.sqrt p)) * uu u) • x0) := by
    intro b
    have e : ∀ r : ℝ, H (uu r • (uu (b : ℝ) * dd (Real.log (Real.sqrt p))) • x0) =
        (fun u => H ((dd (Real.log (Real.sqrt p)) * uu u) • x0)) ((b : ℝ) / p + r / p) := by
      intro r
      rw [smul_smul, ← mul_assoc, uu_add, uu_dd _ hp]
      congr 4
      ring
    simp_rw [e]
    have h := intervalIntegral.integral_comp_add_div
      (fun u => H ((dd (Real.log (Real.sqrt p)) * uu u) • x0)) (a := 0) (b := 1) hpne ((b : ℝ) / p)
    beta_reduce at h
    rw [h, smul_eq_mul]
    congr 2
    · simp
    · push_cast; ring
  rw [Finset.sum_congr rfl (fun b _ => key b), ← Finset.mul_sum]
  congr 1
  rw [intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ) / p)
    (fun k _ => hφ.intervalIntegrable _ _)]
  simp [div_self hpne]

lemma hk_cont (p : ℕ) (H : LatticeSpace → ℝ) (hH : Continuous H) :
    Continuous fun r : ℝ => hk p (fun x => H (uu r • x)) := by
  unfold hk
  exact (continuous_finset_sum _ fun b _ => hH.comp ((act_cont _).comp uu_cont)).add
    (hH.comp ((act_cont _).comp uu_cont))

lemma hcs_sum {ι : Type*} (s : Finset ι) (g : ι → LatticeSpace → ℝ)
    (h : ∀ i ∈ s, HasCompactSupport (g i)) : HasCompactSupport (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (HasCompactSupport.zero : HasCompactSupport (0 : LatticeSpace → ℝ))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma horo_abs (μ : Measure LatticeSpace) (hμ : Good μ) (g : LatticeSpace → ℝ)
    (hg : Continuous g) (hgc : HasCompactSupport g) (c : ℝ) :
    Tendsto (fun t => ∫ s in (0 : ℝ)..1, |g ((dd t * uu s) • x0) - c|) atTop
      (𝓝 (∫ x, |g x - c| ∂μ)) := by
  haveI : IsProbabilityMeasure μ := hμ.1
  haveI : BorelSpace LatticeSpace := ⟨rfl⟩
  let k : LatticeSpace → ℝ := fun x => |g x - c| - |c|
  have k_cont : Continuous k := ((hg.sub continuous_const).abs).sub continuous_const
  have k_cs : HasCompactSupport k := by
    refine hgc.mono ?_
    intro x hx
    simp only [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [k, h0]
  have h := horocycle μ hμ k k_cont k_cs
  have e1 : ∀ t, ∫ s in (0 : ℝ)..1, |g ((dd t * uu s) • x0) - c| =
      (∫ s in (0 : ℝ)..1, k ((dd t * uu s) • x0)) + |c| := by
    intro t
    have hkc : Continuous fun s => k ((dd t * uu s) • x0) :=
      k_cont.comp ((act_cont x0).comp (continuous_const.mul uu_cont))
    calc ∫ s in (0 : ℝ)..1, |g ((dd t * uu s) • x0) - c|
        = ∫ s in (0 : ℝ)..1, (k ((dd t * uu s) • x0) + |c|) := by
          congr 1; funext s; simp [k]
      _ = (∫ s in (0 : ℝ)..1, k ((dd t * uu s) • x0)) + ∫ s in (0 : ℝ)..1, |c| :=
          intervalIntegral.integral_add (hkc.intervalIntegrable _ _) intervalIntegrable_const
      _ = _ := by simp
  have e2 : ∫ x, |g x - c| ∂μ = (∫ x, k x ∂μ) + |c| := by
    calc ∫ x, |g x - c| ∂μ = ∫ x, (k x + |c|) ∂μ := by congr 1; funext x; simp [k]
      _ = (∫ x, k x ∂μ) + ∫ _, |c| ∂μ :=
          integral_add (k_cont.integrable_of_hasCompactSupport k_cs) (integrable_const _)
      _ = _ := by simp
  simp_rw [e1]
  rw [e2]
  exact h.add_const _

end CC

/-- compactly supported test functions (uses hecke_formula, birkhoff_L1, horocycle,
unif_cont). -/
theorem cc_case (μ : Measure LatticeSpace) (hμ : Good μ) (f : LatticeSpace → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (primeIndexAverage f) primesF (𝓝 (∫ y, f y ∂μ)) := by
  classical
  have : IsProbabilityMeasure μ := hμ.1
  have : BorelSpace LatticeSpace := ⟨rfl⟩
  have hinv := hμ.2.1
  obtain ⟨c, hc_def⟩ : ∃ c, c = ∫ y, f y ∂μ := ⟨_, rfl⟩
  rw [← hc_def]
  obtain ⟨F, hF⟩ := hf.bounded_above_of_compact_support hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_def⟩ : ∃ δ, δ = ε / 4 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδ_def]; positivity
  obtain ⟨W, hW, hWf⟩ := unif_cont f hf hc δ hδ
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), uu r ∈ W := by
    have := CC.uu_cont.tendsto 0
    rw [CC.uu_zero] at this
    exact this hW
  obtain ⟨η, hη, hηW⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
  have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
  let fi : ℕ → LatticeSpace → ℝ := fun i x => f (uu (-((i : ℝ) / M)) • x)
  have fi_cont : ∀ i, Continuous (fi i) := fun i => hf.comp (continuous_const_smul _)
  have fi_cs : ∀ i, HasCompactSupport (fi i) := fun i =>
    hc.comp_homeomorph (Homeomorph.smul (uu (-((i : ℝ) / M))))
  have fi_int : ∀ i, ∫ y, fi i y ∂μ = c := by
    intro i
    have hmeas : Measurable (fun y : LatticeSpace => uu (-((i : ℝ) / M)) • y) :=
      (continuous_const_smul _).measurable
    show ∫ y, f (uu (-((i : ℝ) / M)) • y) ∂μ = c
    rw [hc_def, ← integral_map hmeas.aemeasurable hf.aestronglyMeasurable, hinv]
  have hB : Tendsto (fun N : ℕ => ∑ i ∈ Finset.range (M + 1),
      ∫ x, |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, fi i (uu n • x) - c| ∂μ) atTop (𝓝 0) := by
    have := tendsto_finset_sum (Finset.range (M + 1))
      (fun i _ => birkhoff_L1 μ hμ (fi i) (fi_cont i) (fi_cs i))
    simp only [fi_int, Finset.sum_const_zero] at this
    exact this
  obtain ⟨N, hNsmall, hN1⟩ :=
    ((hB.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop 1)).exists
  let g : ℕ → LatticeSpace → ℝ := fun i x =>
    (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, fi i (uu n • x)
  have g_cont : ∀ i, Continuous (g i) := fun i =>
    continuous_const.mul (continuous_finset_sum _ fun n _ =>
      (fi_cont i).comp (continuous_const_smul _))
  have g_cs : ∀ i, HasCompactSupport (g i) := fun i =>
    HasCompactSupport.mul_left (f := fun _ => (N : ℝ)⁻¹)
      (CC.hcs_sum _ _ (fun n _ => (fi_cs i).comp_homeomorph (Homeomorph.smul (uu (n : ℝ)))))
  let H : LatticeSpace → ℝ := fun y => δ + ∑ i ∈ Finset.range (M + 1), |g i y - c|
  have H_cont : Continuous H := continuous_const.add
    (continuous_finset_sum _ fun i _ => ((g_cont i).sub continuous_const).abs)
  have H_nonneg : ∀ y, 0 ≤ H y := fun y =>
    add_nonneg hδ.le (Finset.sum_nonneg fun i _ => abs_nonneg _)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hg_bd : ∀ i y, |g i y| ≤ F := by
    intro i y
    calc |g i y| = (N : ℝ)⁻¹ * |∑ n ∈ Finset.range N, fi i (uu n • y)| := by
          simp only [g, abs_mul, abs_inv, Nat.abs_cast]
      _ ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, F := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun n _ => hF _)) (by positivity)
      _ = F := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN0.ne', one_mul]
  have hc_bd : |c| ≤ F := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (Filter.Eventually.of_forall hF)
    rw [hc_def]
    simpa using this
  obtain ⟨B, hB_def⟩ : ∃ B, B = δ + ((M : ℝ) + 1) * (F + F) := ⟨_, rfl⟩
  have H_bd : ∀ y, H y ≤ B := by
    intro y
    rw [hB_def]
    have : ∑ i ∈ Finset.range (M + 1), |g i y - c| ≤ ∑ i ∈ Finset.range (M + 1), (F + F) :=
      Finset.sum_le_sum fun i _ => (abs_sub _ _).trans (add_le_add (hg_bd i y) hc_bd)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    push_cast at this
    simp only [H]
    linarith
  have key : ∀ x, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (uu n • x) - c| ≤ H (uu r • x) := by
    intro x r hr
    obtain ⟨i, hi_def⟩ : ∃ i, i = ⌊r * M⌋₊ := ⟨_, rfl⟩
    have hrM : 0 ≤ r * M := mul_nonneg hr.1 hMpos.le
    have hi : i ∈ Finset.range (M + 1) := by
      rw [Finset.mem_range, hi_def]
      exact Nat.lt_succ_of_le (Nat.floor_le_of_le (by nlinarith [hr.2]))
    have hi1 : (i : ℝ) ≤ r * M := by rw [hi_def]; exact Nat.floor_le hrM
    have hi2 : r * M < i + 1 := by rw [hi_def]; exact Nat.lt_floor_add_one _
    have hdist : |r - i / M| < η := by
      have h1 : (i : ℝ) / M ≤ r := by rw [div_le_iff₀ hMpos]; linarith
      have h2 : r - i / M < 1 / M := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hMpos]; linarith
      have h3 : 1 / (M : ℝ) < η := by
        rw [div_lt_iff₀ hMpos]; rw [div_lt_iff₀ hη] at hM; linarith
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hclose : ∀ z, |f (uu (r - i / M) • z) - f z| < δ := fun z =>
      hWf _ (hηW (by simpa [Real.dist_eq] using hdist)) z
    have hgi : g i (uu r • x) =
        (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (uu (r - i / M) • uu (n : ℝ) • x) := by
      simp only [g, fi, smul_smul, CC.uu_add]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      congr 3
      ring
    have hdiff : |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (uu n • x) - g i (uu r • x)| ≤ δ := by
      rw [hgi, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_inv, Nat.abs_cast]
      calc (N : ℝ)⁻¹ * |∑ n ∈ Finset.range N,
              (f (uu (n : ℝ) • x) - f (uu (r - i / M) • uu (n : ℝ) • x))|
          ≤ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, δ := by
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun n _ => ?_)) (by positivity)
            rw [abs_sub_comm]
            exact (hclose _).le
        _ = δ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hN0.ne', one_mul]
    calc |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (uu n • x) - c|
        ≤ |(N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (uu n • x) - g i (uu r • x)| +
          |g i (uu r • x) - c| := abs_sub_le _ _ _
      _ ≤ δ + ∑ j ∈ Finset.range (M + 1), |g j (uu r • x) - c| :=
          add_le_add hdiff (Finset.single_le_sum (f := fun j => |g j (uu r • x) - c|)
            (fun j _ => abs_nonneg _) hi)
  have hhoro : Tendsto (fun t => ∫ s in (0 : ℝ)..1, H ((dd t * uu s) • x0)) atTop
      (𝓝 (δ + ∑ i ∈ Finset.range (M + 1), ∫ x, |g i x - c| ∂μ)) := by
    have h1 := tendsto_finset_sum (Finset.range (M + 1))
      (fun i _ => CC.horo_abs μ hμ (g i) (g_cont i) (g_cs i) c)
    have h2 := (tendsto_const_nhds (x := δ)).add h1
    refine h2.congr (fun t => ?_)
    have hci : ∀ i, Continuous fun s => |g i ((dd t * uu s) • x0) - c| := fun i =>
      (((g_cont i).comp ((CC.act_cont x0).comp (continuous_const.mul CC.uu_cont))).sub
        continuous_const).abs
    simp only [H]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_finset_sum _ fun i _ => hci i).intervalIntegrable _ _),
      intervalIntegral.integral_finsetSum (fun i _ => (hci i).intervalIntegrable _ _)]
    simp
  have hL : δ + ∑ i ∈ Finset.range (M + 1), ∫ x, |g i x - c| ∂μ < 2 * δ := by
    have : ∑ i ∈ Finset.range (M + 1), ∫ x, |g i x - c| ∂μ < δ := hNsmall
    linarith
  have hs_tend : Tendsto (fun p : ℕ => Real.log (Real.sqrt p)) primesF atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.mono_left inf_le_left))
  have ev1 : ∀ᶠ p : ℕ in primesF,
      ∫ s in (0 : ℝ)..1, H ((dd (Real.log (Real.sqrt p)) * uu s) • x0) < 2 * δ :=
    hs_tend.eventually (hhoro.eventually (gt_mem_nhds hL))
  have ev2 : ∀ᶠ p : ℕ in primesF, B / δ < (p : ℝ) :=
    (tendsto_natCast_atTop_atTop.mono_left inf_le_left).eventually (eventually_gt_atTop _)
  have ev3 : ∀ᶠ p : ℕ in primesF, p.Prime :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [ev1, ev2, ev3] with p h1 h2 h3
  have hp0 : 0 < p := h3.pos
  rw [hecke_formula p h3 f]
  change dist (CC.hk p f / ((p : ℝ) + 1)) c < ε
  have hD : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      |CC.hk p f - ((p : ℝ) + 1) * c| ≤ CC.hk p (fun x => H (uu r • x)) := by
    intro r hr
    rw [← CC.hk_avg p hp0 N (by omega) f, ← CC.hk_sub_const]
    exact (CC.hk_abs _ _).trans (CC.hk_mono _ _ _ fun x => key x r hr)
  have hint : |CC.hk p f - ((p : ℝ) + 1) * c| ≤
      ∫ r in (0 : ℝ)..1, CC.hk p (fun x => H (uu r • x)) := by
    have := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (μ := volume))
      ((CC.hk_cont p H H_cont).intervalIntegrable _ _) hD
    simpa using this
  rw [CC.hk_integral p hp0 H H_cont] at hint
  have hlast : ∫ r in (0 : ℝ)..1, H (uu r • dd (-Real.log (Real.sqrt p)) • x0) ≤ B := by
    have := intervalIntegral.integral_mono_on
      (f := fun r => H (uu r • dd (-Real.log (Real.sqrt p)) • x0)) zero_le_one
      ((H_cont.comp ((CC.act_cont (dd (-Real.log (Real.sqrt p)) • x0)).comp
        CC.uu_cont)).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) (fun r _ => H_bd _)
    simpa using this
  have hp1 : (0 : ℝ) < p + 1 := by positivity
  have hpr : (0 : ℝ) ≤ p := by positivity
  have hBlt : B < δ * p := by rwa [div_lt_iff₀ hδ, mul_comm] at h2
  have hmul := mul_le_mul_of_nonneg_left h1.le hpr
  rw [Real.dist_eq, show CC.hk p f / ((p : ℝ) + 1) - c =
      (CC.hk p f - ((p : ℝ) + 1) * c) / ((p : ℝ) + 1) by field_simp,
    abs_div, abs_of_pos hp1, div_lt_iff₀ hp1]
  rw [hδ_def] at hmul hBlt
  nlinarith

namespace bc_case

/-- the explicit Hecke average -/
noncomputable def av (p : ℕ) (g : LatticeSpace → ℝ) : ℝ :=
  ((∑ b ∈ Finset.range p, g ((uu b * dd (Real.log (Real.sqrt p))) • x0)) +
    g (dd (-Real.log (Real.sqrt p)) • x0)) / ((p : ℝ) + 1)

theorem av_mono (p : ℕ) {g h : LatticeSpace → ℝ} (hgh : ∀ x, g x ≤ h x) : av p g ≤ av p h := by
  unfold av
  gcongr with b hb
  · exact hgh _
  · exact hgh _

theorem av_const (p : ℕ) (c : ℝ) : av p (fun _ ↦ c) = c := by
  unfold av
  have : (p : ℝ) + 1 ≠ 0 := by positivity
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

theorem av_sub (p : ℕ) (g h : LatticeSpace → ℝ) :
    av p (fun x ↦ g x - h x) = av p g - av p h := by
  unfold av
  rw [Finset.sum_sub_distrib]
  ring

theorem av_mul_left (p : ℕ) (c : ℝ) (g : LatticeSpace → ℝ) :
    av p (fun x ↦ c * g x) = c * av p g := by
  unfold av
  rw [← Finset.mul_sum]
  ring

theorem av_tail (p : ℕ) (f φ : LatticeSpace → ℝ) (M : ℝ) (hM : ∀ y, |f y| ≤ M)
    (h1 : ∀ y, φ y ≤ 1) :
    |av p f - av p (fun x ↦ f x * φ x)| ≤ M * (1 - av p φ) := by
  have e1 : av p f - av p (fun x ↦ f x * φ x) = av p (fun x ↦ f x - f x * φ x) :=
    (av_sub p _ _).symm
  have e2 : M * (1 - av p φ) = av p (fun x ↦ M * (1 - φ x)) := by
    rw [av_mul_left, av_sub, av_const]
  have e3 : -(M * (1 - av p φ)) = av p (fun x ↦ (-M) * (1 - φ x)) := by
    rw [av_mul_left, av_sub, av_const]; ring
  rw [e1, abs_le, e3, e2]
  constructor
  · apply av_mono
    intro x
    have h2 : 0 ≤ 1 - φ x := by linarith [h1 x]
    nlinarith [h2, (abs_le.mp (hM x)).1, (abs_le.mp (hM x)).2]
  · apply av_mono
    intro x
    have h2 : 0 ≤ 1 - φ x := by linarith [h1 x]
    nlinarith [h2, (abs_le.mp (hM x)).1, (abs_le.mp (hM x)).2]

theorem closedInt : IsClosed (integralSubgroup : Set RealGroup) := by
  have hR : IsClosed (Set.range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
  have : (integralSubgroup : Set RealGroup) = ⋂ i : Fin 2, ⋂ j : Fin 2,
      (fun g : RealGroup ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) i j) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_range, SetLike.mem_coe, integralSubgroup,
      MonoidHom.mem_range]
    constructor
    · rintro ⟨γ, rfl⟩ i j
      exact ⟨γ i j, by simp⟩
    · intro h
      choose z hz using h
      let M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of z
      have hM : M.map ((↑) : ℤ → ℝ) = (g : Matrix (Fin 2) (Fin 2) ℝ) := by
        ext i j; simp [M, hz]
      have hdet : M.det = 1 := by
        have h1 := (Int.castRingHom ℝ).map_det M
        have h2 : ((Int.castRingHom ℝ).mapMatrix M).det = 1 := by
          rw [show (Int.castRingHom ℝ).mapMatrix M = M.map ((↑) : ℤ → ℝ) from rfl, hM]
          exact g.2
        rw [h2] at h1
        have h3 : ((M.det : ℤ) : ℝ) = 1 := h1
        exact_mod_cast h3
      refine ⟨⟨M, hdet⟩, ?_⟩
      ext i j
      exact congrFun (congrFun hM i) j
  rw [this]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    hR.preimage ((continuous_apply j).comp ((continuous_apply i).comp
      Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous))

theorem pia_eq {p : ℕ} (hp : p.Prime) (g : LatticeSpace → ℝ) :
    primeIndexAverage g p = av p g :=
  hecke_formula p hp g

theorem integrable_of_bdd (μ : Measure LatticeSpace) [IsProbabilityMeasure μ]
    (g : LatticeSpace → ℝ) (hg : Continuous g) (B : ℝ) (hB : ∀ y, |g y| ≤ B) :
    Integrable g μ := by
  have : BorelSpace LatticeSpace := ⟨rfl⟩
  exact Integrable.of_bound hg.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hB x)

theorem exists_cutoff (μ : Measure LatticeSpace) [IsProbabilityMeasure μ] (δ : ℝ) (hδ : 0 < δ) :
    ∃ φ : LatticeSpace → ℝ, Continuous φ ∧ HasCompactSupport φ ∧
      (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧ 1 - δ ≤ ∫ x, φ x ∂μ := by
  have : BorelSpace LatticeSpace := ⟨rfl⟩
  have : IsClosed (integralSubgroup : Set RealGroup) := closedInt
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  have : SecondCountableTopology RealGroup :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing.secondCountableTopology
  have : LocallyCompactSpace RealGroup :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  have ht : Tendsto (fun n ↦ μ (compactCovering LatticeSpace n)) atTop
      (𝓝 (μ (⋃ n, compactCovering LatticeSpace n))) :=
    tendsto_measure_iUnion_atTop (fun m n h ↦ compactCovering_subset LatticeSpace h)
  rw [iUnion_compactCovering, measure_univ] at ht
  have hlt : ENNReal.ofReal (1 - δ) < 1 := by
    rw [ENNReal.ofReal_lt_one]; linarith
  obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds hlt)).exists
  set K := compactCovering LatticeSpace n with hKdef
  have hK : IsCompact K := isCompact_compactCovering LatticeSpace n
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨φ, hφ1, -, hφc, hφr⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty K)
  refine ⟨φ, φ.continuous, hφc, fun y ↦ ⟨(hφr y).1, (hφr y).2⟩, ?_⟩
  have hle : K.indicator (1 : LatticeSpace → ℝ) ≤ fun x ↦ φ x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]; exact le_of_eq (hφ1 hx).symm
    · rw [Set.indicator_of_notMem hx]; exact (hφr x).1
  have h1 : ∫ x, K.indicator (1 : LatticeSpace → ℝ) x ∂μ ≤ ∫ x, φ x ∂μ :=
    integral_mono ((integrable_const (1 : ℝ)).indicator hKm)
      (integrable_of_bdd μ φ φ.continuous 1 fun y ↦ by
        rw [abs_le]; constructor <;> linarith [(hφr y).1, (hφr y).2]) hle
  rw [integral_indicator_one hKm] at h1
  have h2 : 1 - δ ≤ μ.real K := by
    have := ENNReal.toReal_mono (measure_ne_top μ K) hn.le
    rw [ENNReal.toReal_ofReal'] at this
    exact (le_max_left _ _).trans this
  linarith

theorem int_tail (μ : Measure LatticeSpace) [IsProbabilityMeasure μ] (f φ : LatticeSpace → ℝ)
    (hf : Continuous f) (hφ : Continuous φ) (M : ℝ) (hM : ∀ y, |f y| ≤ M)
    (h0 : ∀ y, 0 ≤ φ y) (h1 : ∀ y, φ y ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x * φ x ∂μ| ≤ M * (1 - ∫ x, φ x ∂μ) := by
  have hM0 : ∀ y, 0 ≤ M := fun y ↦ (abs_nonneg _).trans (hM y)
  have Iφ : Integrable φ μ := integrable_of_bdd μ φ hφ 1 fun y ↦ by
    rw [abs_le]; constructor <;> linarith [h0 y, h1 y]
  have If : Integrable f μ := integrable_of_bdd μ f hf M hM
  have Ifφ : Integrable (fun x ↦ f x * φ x) μ :=
    integrable_of_bdd μ _ (hf.mul hφ) M fun y ↦ by
      rw [abs_mul, abs_of_nonneg (h0 y)]
      calc |f y| * φ y ≤ M * 1 := mul_le_mul (hM y) (h1 y) (h0 y) (hM0 y)
        _ = M := mul_one M
  rw [← integral_sub If Ifφ]
  have e : ∫ x, M * (1 - φ x) ∂μ = M * (1 - ∫ x, φ x ∂μ) := by
    rw [integral_const_mul, integral_sub (integrable_const 1) Iφ, integral_const]
    simp
  rw [← e, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((((integrable_const (1 : ℝ)).sub Iφ).const_mul M)) ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_eq_abs, show f x - f x * φ x = f x * (1 - φ x) by ring, abs_mul,
    abs_of_nonneg (by linarith [h1 x] : (0 : ℝ) ≤ 1 - φ x)]
  exact mul_le_mul_of_nonneg_right (hM x) (by linarith [h1 x])

end bc_case

/-- tightness upgrade from compactly supported to bounded continuous test functions. -/
theorem bc_case (μ : Measure LatticeSpace) (hμ : Good μ)
    (hcc : ∀ f : LatticeSpace → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (primeIndexAverage f) primesF (𝓝 (∫ y, f y ∂μ)))
    (f : LatticeSpace → ℝ) (hf : Continuous f) (hb : ∃ C : ℝ, ∀ y, |f y| ≤ C) :
    Tendsto (primeIndexAverage f) primesF (𝓝 (∫ y, f y ∂μ)) := by
  obtain ⟨C, hC⟩ := hb
  have hM : ∀ y, |f y| ≤ |C| := fun y ↦ (hC y).trans (le_abs_self C)
  have hM0 : 0 ≤ |C| := abs_nonneg C
  have := hμ.1
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (4 * (|C| + 1)) := by positivity
  obtain ⟨φ, hφc, hφs, hφ01, hφint⟩ := bc_case.exists_cutoff μ _ hδ
  have hfφ := hcc (fun x ↦ f x * φ x) (hf.mul hφc) hφs.mul_left
  have hφ' := hcc φ hφc hφs
  have hP : ∀ᶠ p in primesF, p.Prime := mem_inf_of_right (mem_principal_self _)
  filter_upwards [Metric.tendsto_nhds.mp hfφ _ hδ, Metric.tendsto_nhds.mp hφ' _ hδ, hP]
    with p h1 h2 hp
  rw [Real.dist_eq] at h1 h2 ⊢
  rw [bc_case.pia_eq hp] at h1 h2 ⊢
  have t1 := bc_case.av_tail p f φ |C| hM (fun y ↦ (hφ01 y).2)
  have t2 := bc_case.int_tail μ f φ hf hφc |C| hM (fun y ↦ (hφ01 y).1) (fun y ↦ (hφ01 y).2)
  set δ := ε / (4 * (|C| + 1)) with hδdef
  have hεδ : ε = 4 * (|C| + 1) * δ := by rw [hδdef]; field_simp
  rw [abs_lt] at h1 h2
  rw [abs_le] at t1 t2
  have hc : 1 - bc_case.av p φ ≤ 2 * δ := by linarith
  have m1 : |C| * (1 - bc_case.av p φ) ≤ |C| * (2 * δ) := mul_le_mul_of_nonneg_left hc hM0
  have m2 : |C| * (1 - ∫ x, φ x ∂μ) ≤ |C| * δ :=
    mul_le_mul_of_nonneg_left (by linarith) hM0
  rw [abs_lt]
  constructor <;> nlinarith

end OMA.P406910

open OMA.P406910 in
theorem OMA.solution : type_of% @OMA.S_mo_406910.main := by
  obtain ⟨μ, hμ⟩ := exists_good
  refine ⟨μ, hμ.1, hμ.2.1, fun f hf hb => ?_⟩
  exact bc_case μ hμ (fun g hg hgc => cc_case μ hμ g hg hgc) f hf hb
