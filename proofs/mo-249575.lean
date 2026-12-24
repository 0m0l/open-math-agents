import OMAStatements.S_mo_249575
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.InjectiveDimension
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.LocalCohomology
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.CategoryTheory.Limits.Preserves.Opposites
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Regular.RegularSequence
noncomputable section
namespace MO249575Proof
open OMA.S_mo_249575 CategoryTheory Opposite
open CategoryTheory.Limits (IsZero cokernel colimit comp_zero zero_comp)
open CategoryTheory.ShortComplex (moduleCat_exact_iff)
open CategoryTheory.Category (assoc comp_id)
open CategoryTheory.Iso (hom_inv_id hom_inv_id_assoc inv_hom_id inv_hom_id_assoc)
open RingTheory.Sequence (IsRegular isRegular_cons_iff)
open Finset (add_sum_erase antidiagonal card_erase_of_mem card_univ cons_induction disjoint_left dvd_prod_of_mem erase_insert erase_right_comm erase_subset filter_subset_filter mem_antidiagonal mem_erase mem_filter mem_image mem_image_of_mem mem_insert mem_range mem_sigma mem_singleton mem_union mem_univ mul_prod_erase mul_sum ne_of_mem_erase notMem_empty prod_congr prod_cons prod_dvd_prod_of_subset prod_empty prod_ne_zero_iff prod_singleton range smul_sum subset_union_left subset_union_right subset_univ sum_add_distrib sum_attach sum_bij' sum_comm sum_congr sum_cons sum_const sum_const_zero sum_empty sum_eq_single sum_eq_zero sum_filter sum_ite_eq sum_ite_eq' sum_mul sum_sigma' sum_singleton sum_smul sum_sub_distrib sum_subset sum_union univ)
open Finsupp (coe_finset_sum degree_apply equivFunOnFinite linearCombination linearCombination_apply linearCombination_single mapDomain_add mapDomain_apply mapDomain_notin_range prod_of_support_subset single single_add single_apply single_eq_of_ne single_eq_same single_le_iff single_zero smul_single smul_single' sub_add_single_one_cancel sum_fintype tsub_apply weight weight_apply)
open Submonoid (coe_mul powers powers_le smul_def)
open LocalizedModule (induction_on liftOn liftOn_mk mkLinearMap mk_add_mk mk_eq smul'_mk zero_mk)
open Submodule (iSup_induction liftQ mapQ mem_annihilator mem_iSup_of_mem mem_sup mkQ span_induction span_le subset_span)
open Submodule.Quotient (mk_add mk_eq_zero mk_smul mk_sub)
open Localization (AtPrime Away)
open IsLocalization (eq_iff_exists map_units)
open HomologicalComplex (homologyMap homologyUnop pOpcycles)
open LinearMap (coe_mk ker toSpanSingleton toSpanSingleton_apply)
open Ideal.Quotient (eq_zero_iff_mem isDomain_iff_prime mk_surjective nontrivial_iff)
open Ideal (bot_prime eq_top_of_isUnit_mem mem_map_of_mem mem_span_singleton ofList quotEquivOfEq quotientEquiv)
open IsLocalRing (maximalIdeal)
open DFunLike (congr_fun)
open Fin (castSucc_inj castSucc_injective isValue prod_univ_three reduceEq sum_univ_six sum_univ_three)
open PowerSeries (X_dvd_iff X_pow_order_dvd coeff_X_pow_mul coeff_mk coeff_order order_eq_top)
open TensorProduct (smul_tmul tmul)
open Derivation (leibniz)
open PrimeSpectrum (zeroLocus)
open ModuleCat (hom_ext ofHom)
open Set (singleton_subset_iff)
abbrev MvP := MvPolynomial
abbrev MvS := MvPowerSeries
section Sec1
open MvPowerSeries (C X coeff coeff_C coeff_C_mul coeff_X coeff_monomial coeff_mul coeff_one coeff_zero_eq_constantCoeff constantCoeff constantCoeff_C constantCoeff_X monomial monomial_mul_monomial)
theorem fgDimEqSupp (R : Type*) [CommRing R]
  (M : Type*) [AddCommGroup M] [Module R M] :
  fgSubmoduleKrullDim R M = Module.supportDim R M := by
 apply le_antisymm
 · refine iSup₂_le fun N hN => ?_
   have hfin : Module.Finite R N := Module.Finite.iff_fg.mpr hN
   have hann : Module.annihilator R N = N.annihilator := by
    ext r; simp [Module.mem_annihilator]
   rw [← hann, ← Module.supportDim_eq_ringKrullDim_quotient_annihilator]; exact Module.supportDim_le_of_injective N.subtype Subtype.val_injective
 · by_cases hM : Subsingleton M
   · rw [Module.supportDim_eq_bot_of_subsingleton]
     exact bot_le
   · rw [Module.supportDim, Order.krullDim, iSup_le_iff]
     intro p
     have hp0 : Nontrivial (LocalizedModule (p 0).1.asIdeal.primeCompl M) := Module.mem_support_iff.mp (p 0).2
     obtain ⟨x, hx⟩ := exists_ne (0 : LocalizedModule (p 0).1.asIdeal.primeCompl M)
     induction x using induction_on with
     | h m s =>
      have hm : (Submodule.span R ({m} : Set M)).annihilator ≤ (p 0).1.asIdeal := by
       intro r hr
       by_contra hrp
       apply hx
       rw [← zero_mk 1, mk_eq]
       refine ⟨⟨r, hrp⟩, ?_⟩
       simp only [smul_zero, one_smul]; exact mem_annihilator.mp hr m (subset_span rfl)
      let N : Submodule R M := Submodule.span R ({m} : Set M)
      have hfg : N.FG := Submodule.fg_span_singleton m
      have hchain : ((p.length : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ N.annihilator) := by
       rw [ringKrullDim_quotient, Order.krullDim]
       let q : LTSeries (zeroLocus (N.annihilator : Set R)) :=
        { length := p.length
          toFun := fun j => ⟨(p j).1, le_trans hm (show (p 0).1.asIdeal ≤ (p j).1.asIdeal from
           p.monotone (Fin.zero_le j))⟩
          step := fun j => p.step j }
       exact le_iSup (fun s : LTSeries (zeroLocus (N.annihilator : Set R)) =>
        ((s.length : ℕ∞) : WithBot ℕ∞)) q
      exact le_trans hchain (le_iSup₂ (f := fun (N : Submodule R M) (_ : N.FG) =>
       ringKrullDim (R ⧸ N.annihilator)) N hfg)
def InvPoly (_T : Type*) (m : ℕ) (E : Type*) [Zero E] : Type _ := (Fin m →₀ ℕ) →₀ E
instance instAddCommGroupInversePoly (T : Type*) (m : ℕ) (E : Type*)
  [AddCommGroup E] : AddCommGroup (InvPoly T m E) :=
 inferInstanceAs (AddCommGroup ((Fin m →₀ ℕ) →₀ E))
def ipAct {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (F : MvS (Fin m) T)
  (β : Fin m →₀ ℕ) (c : E) : (Fin m →₀ ℕ) →₀ E :=
 (Finset.Iic β).sum fun γ => single (β - γ) (coeff γ F • c)
theorem ipAct0 {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (F : MvS (Fin m) T) (β : Fin m →₀ ℕ) :
  ipAct F β (0 : E) = 0 := by
 simp [ipAct]
theorem ipAcA {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (F : MvS (Fin m) T) (β : Fin m →₀ ℕ) (c₁ c₂ : E) :
  ipAct F β (c₁ + c₂) = ipAct F β c₁ + ipAct F β c₂ := by
 simp [ipAct, smul_add, sum_add_distrib]
def ipSMul {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (F : MvS (Fin m) T)
  (v : (Fin m →₀ ℕ) →₀ E) : (Fin m →₀ ℕ) →₀ E :=
 v.sum (ipAct F)
theorem ipZeroR {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (F : MvS (Fin m) T) :
  ipSMul F (0 : (Fin m →₀ ℕ) →₀ E) = 0 :=
 Finsupp.sum_zero_index
theorem ipAddR {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (F : MvS (Fin m) T)
  (v₁ v₂ : (Fin m →₀ ℕ) →₀ E) :
  ipSMul F (v₁ + v₂) = ipSMul F v₁ + ipSMul F v₂ :=
 Finsupp.sum_add_index' (ipAct0 F) (ipAcA F)
theorem ipSingle {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (F : MvS (Fin m) T) (β : Fin m →₀ ℕ) (c : E) :
  ipSMul F (single β c) = ipAct F β c :=
 Finsupp.sum_single_index (ipAct0 F β)
theorem ipZeroL {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (v : (Fin m →₀ ℕ) →₀ E) :
  ipSMul (0 : MvS (Fin m) T) v = 0 := by
 induction v using Finsupp.induction_linear with
 | zero => exact ipZeroR 0
 | add a b ha hb => rw [ipAddR, ha, hb, add_zero]
 | single β c => simp [ipSingle, ipAct]
theorem ipAddL {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (F G : MvS (Fin m) T)
  (v : (Fin m →₀ ℕ) →₀ E) :
  ipSMul (F + G) v = ipSMul F v + ipSMul G v := by
 induction v using Finsupp.induction_linear with
 | zero => simp [ipZeroR]
 | add a b ha hb =>
  rw [ipAddR, ipAddR, ipAddR, ha, hb]; abel
 | single β c =>
  simp [ipSingle, ipAct, add_smul, sum_add_distrib]
theorem invPolySMul_one_left {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (v : (Fin m →₀ ℕ) →₀ E) :
  ipSMul (1 : MvS (Fin m) T) v = v := by
 induction v using Finsupp.induction_linear with
 | zero => exact ipZeroR 1
 | add a b ha hb => rw [ipAddR, ha, hb]
 | single β c =>
  rw [ipSingle, ipAct]; rw [sum_eq_single (0 : Fin m →₀ ℕ)]
  · simp [coeff_one]
  · intro γ _ hγ
    simp [coeff_one, hγ]
  · intro h0
    exact absurd (Finset.mem_Iic.mpr bot_le) h0
theorem ipSCf {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (F : MvS (Fin m) T)
  (β δ : Fin m →₀ ℕ) (c : E) :
  (ipSMul F (single β c)) δ =
   if δ ≤ β then coeff (β - δ) F • c else 0 := by
 rw [ipSingle, ipAct, Finsupp.finsetSum_apply]
 split_ifs with hδ
 · rw [sum_eq_single (β - δ)]
   · have hsub : β - (β - δ) = δ := by
      ext j; exact Nat.sub_sub_self (hδ j)
     simp [hsub]
   · intro γ hγ hne
     have hne' : δ ≠ β - γ := by
      intro heq
      apply hne
      ext j
      have hle : γ j ≤ β j := Finset.mem_Iic.mp hγ j
      have hj : δ j = β j - γ j := congrArg (fun f : Fin m →₀ ℕ => f j) heq
      change γ j = β j - δ j
      omega
     simp [hne'.symm]
   · intro hmem
     refine absurd (Finset.mem_Iic.mpr fun j => Nat.sub_le _ _) hmem
 · refine sum_eq_zero fun γ _ => ?_
   have hne : β - γ ≠ δ := by
    intro heq
    apply hδ
    rw [← heq]; intro j; exact Nat.sub_le _ _
   simp [hne]
theorem invPolySMul_finsetSum {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] {ι : Type*} (F : MvS (Fin m) T)
  (s : Finset ι) (f : ι → (Fin m →₀ ℕ) →₀ E) :
  ipSMul F (s.sum f) = s.sum (fun i => ipSMul F (f i)) := by
 induction s using cons_induction with
 | empty => exact ipZeroR F
 | cons a s ha ih => rw [sum_cons, sum_cons, ipAddR, ih]
theorem invPolySMul_mul_left {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (F G : MvS (Fin m) T)
  (v : (Fin m →₀ ℕ) →₀ E) :
  ipSMul (F * G) v = ipSMul F (ipSMul G v) := by
 induction v using Finsupp.induction_linear with
 | zero => simp [ipZeroR]
 | add a b ha hb => simp [ipAddR, ha, hb]
 | single β c =>
  ext δ
  rw [ipSCf]; rw [ipSingle, ipAct, invPolySMul_finsetSum, Finsupp.finsetSum_apply]
  simp_rw [ipSCf]
  split_ifs with hδ
  · rw [coeff_mul, sum_smul]
    symm
    calc
     ∑ x ∈ Finset.Iic β, (if δ ≤ β - x then coeff (β - x - δ) F •
        (coeff x G • c) else 0)
       = ∑ x ∈ Finset.Iic (β - δ), (coeff (β - δ - x) F * coeff x G) • c := by
        rw [← sum_subset (show Finset.Iic (β - δ) ⊆ Finset.Iic β from fun x hx =>
         Finset.mem_Iic.mpr (le_trans (Finset.mem_Iic.mp hx) tsub_le_self))]
        · refine sum_congr rfl fun x hx => ?_
          have hxle : x ≤ β - δ := Finset.mem_Iic.mp hx
          have hle' : δ ≤ β - x := fun j => by
           have h1 : δ j ≤ β j := hδ j
           have h2 : x j ≤ β j - δ j := hxle j
           change δ j ≤ β j - x j
           omega
          have hsub : β - x - δ = β - δ - x := by
           ext j
           change β j - x j - δ j = β j - δ j - x j
           omega
          rw [if_pos hle', hsub, mul_smul]
        · intro x hx hxnot
          rw [if_neg]; intro hle'
          apply hxnot
          refine Finset.mem_Iic.mpr fun j => ?_
          have h0 : x j ≤ β j := Finset.mem_Iic.mp hx j
          have h1 : δ j ≤ β j - x j := hle' j
          change x j ≤ β j - δ j
          omega
     _ = ∑ p ∈ antidiagonal (β - δ), (coeff p.1 F * coeff p.2 G) • c := by
        refine Finset.sum_bij (fun x _ => (β - δ - x, x)) ?_ ?_ ?_ ?_
        · intro x hx
          rw [mem_antidiagonal]; exact tsub_add_cancel_of_le (Finset.mem_Iic.mp hx)
        · intro x₁ _ x₂ _ h
          exact congrArg Prod.snd h
        · intro p hp
          rw [mem_antidiagonal] at hp
          refine ⟨p.2, Finset.mem_Iic.mpr (hp ▸ le_add_left le_rfl), ?_⟩
          ext1
          · dsimp; rw [← hp, add_tsub_cancel_right]
          · rfl
        · intro _ _; rfl
  · symm
    refine sum_eq_zero fun x _ => ?_
    rw [if_neg]; intro hle'; exact hδ (le_trans hle' tsub_le_self)
instance instModuleInversePoly (T : Type*) [CommRing T] (m : ℕ) (E : Type*)
  [AddCommGroup E] [Module T E] :
  Module (MvS (Fin m) T) (InvPoly T m E) where
 smul F (v : (Fin m →₀ ℕ) →₀ E) := v.sum fun β c => (Finset.Iic β).sum fun γ =>
   single (β - γ) (coeff γ F • c)
 one_smul v := by exact invPolySMul_one_left v
 mul_smul F G v := by exact invPolySMul_mul_left F G v
 smul_zero F := by exact ipZeroR F
 smul_add F u v := by exact ipAddR F u v
 add_smul F G v := by exact ipAddL F G v
 zero_smul v := by exact ipZeroL v
instance instModuleBaseInversePoly (T : Type*) [CommRing T] (m : ℕ) (E : Type*)
  [AddCommGroup E] [Module T E] : Module T (InvPoly T m E) :=
 inferInstanceAs (Module T ((Fin m →₀ ℕ) →₀ E))
theorem invPoly_C_smul_aux {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (t : T) (v : (Fin m →₀ ℕ) →₀ E) :
  ipSMul (C t : MvS (Fin m) T) v = t • v := by
 induction v using Finsupp.induction_linear with
 | zero => simp [ipZeroR]
 | add a b ha hb => rw [ipAddR, ha, hb, smul_add]
 | single β c =>
  rw [ipSingle, ipAct, sum_eq_single (0 : Fin m →₀ ℕ)]
  · simp [MvPowerSeries.coeff_zero_C]
  · intro γ _ hγ; simp [coeff_C, hγ]
  · intro h0; exact absurd (Finset.mem_Iic.mpr bot_le) h0
theorem invPoly_C_smul {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (t : T) (v : InvPoly T m E) :
  (C t : MvS (Fin m) T) • v = t • v :=
 invPoly_C_smul_aux t v
instance instIsScalarTowerInversePoly (T : Type*) [CommRing T] (m : ℕ)
  (E : Type*) [AddCommGroup E] [Module T E] :
  IsScalarTower T (MvS (Fin m) T) (InvPoly T m E) where
 smul_assoc t F v := by
  rw [Algebra.smul_def, mul_smul]; exact invPoly_C_smul t (F • v)
def mDeg {m : ℕ} (β : Fin m →₀ ℕ) : ℕ := β.sum fun _ k => k
theorem monDeg_add {m : ℕ} (α β : Fin m →₀ ℕ) :
  mDeg (α + β) = mDeg α + mDeg β :=
 Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
theorem monDeg_zero (m : ℕ) : mDeg (0 : Fin m →₀ ℕ) = 0 := Finsupp.sum_zero_index
theorem mDegLe {m : ℕ} {α β : Fin m →₀ ℕ} (h : α ≤ β) :
  mDeg α ≤ mDeg β := by
 have hEq : α + (β - α) = β := add_tsub_cancel_of_le h
 rw [← hEq, monDeg_add]; exact Nat.le_add_right _ _
theorem monDeg_sub {m : ℕ} {α β : Fin m →₀ ℕ} (h : α ≤ β) :
  mDeg (β - α) = mDeg β - mDeg α := by
 have h1 := monDeg_add α (β - α)
 rw [add_tsub_cancel_of_le h] at h1; omega
def varsI (T : Type*) [CommRing T] (m : ℕ) :
  Ideal (MvS (Fin m) T) :=
 Ideal.span (Set.range (X : Fin m → MvS (Fin m) T))
theorem coeff0VarsPow {T : Type*} [CommRing T] {m : ℕ}
  {F : MvS (Fin m) T} {N : ℕ} (hF : F ∈ varsI T m ^ N)
  {β : Fin m →₀ ℕ} (hβ : mDeg β < N) :
  coeff β F = 0 := by
 induction N generalizing F β with
 | zero => omega
 | succ N ih =>
  rw [pow_succ'] at hF
  refine Submodule.mul_induction_on hF ?_ ?_
  · intro a ha b hb
    rw [varsI] at ha
    have ha0 : constantCoeff a = 0 := by
     refine span_induction ?_ ?_ ?_ ?_ ha
     · rintro _ ⟨j, rfl⟩
       exact constantCoeff_X j
     · simp
     · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
     · intro r x _ hx; rw [smul_eq_mul, map_mul, hx, mul_zero]
    rw [coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, coeff_zero_eq_constantCoeff, ha0, zero_mul]
    · have hpos : 0 < mDeg p.1 := by
       obtain ⟨j, hj⟩ : ∃ j, p.1 j ≠ 0 := by
        by_contra hall
        apply hp1
        ext j
        by_contra hj
        exact hall ⟨j, hj⟩
       have hle : single j 1 ≤ p.1 := by
        intro k
        by_cases hjk : j = k
        · subst hjk; simp; omega
        · simp [hjk]
       have h1 : mDeg (single j 1) = 1 := by simp [mDeg]
       linarith [mDegLe hle]
      have hdeg : mDeg p.2 < N := by
       have := monDeg_add p.1 p.2
       rw [hp] at this; omega
      rw [ih hb hdeg, mul_zero]
  · intro x y hx hy
    simp [hx, hy]
theorem memVarsPow {T : Type*} [CommRing T] {m : ℕ}
  {F : MvS (Fin m) T} {N : ℕ}
  (hF : ∀ β : Fin m →₀ ℕ, mDeg β < N → coeff β F = 0) :
  F ∈ varsI T m ^ N := by
 induction N generalizing F with
 | zero => simp
 | succ N ih =>
  let fIx : (Fin m →₀ ℕ) → Option (Fin m) := fun β =>
   if h : (univ.filter fun j : Fin m => 1 ≤ β j).Nonempty then
    some ((univ.filter fun j : Fin m => 1 ≤ β j).min' h)
   else none
  let G : Fin m → MvS (Fin m) T := fun j α =>
   if fIx (α + single j 1) = some j then
    coeff (α + single j 1) F
   else 0
  have hEq : F = ∑ j : Fin m, X j * G j := by
   ext β
   rw [map_sum]
   by_cases hβ0 : β = 0
   · subst hβ0
     rw [hF 0 (by simp [mDeg])]
     symm
     refine sum_eq_zero fun j _ => ?_
     exact MvPowerSeries.coeff_zero_X_mul (G j) j
   · have hne : (univ.filter fun j : Fin m => 1 ≤ β j).Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
       by_contra hall; apply hβ0; ext j; by_contra hj; exact hall ⟨j, hj⟩
      exact ⟨j, mem_filter.mpr ⟨mem_univ j, Nat.one_le_iff_ne_zero.mpr hj⟩⟩
     let j₀ : Fin m := (univ.filter fun j : Fin m => 1 ≤ β j).min' hne
     have hj₀ : 1 ≤ β j₀ := (mem_filter.mp (Finset.min'_mem _ hne)).2
     have hfirst : fIx β = some j₀ := by simp [fIx, hne, j₀]
     rw [sum_eq_single j₀]
     · have hle : single j₀ 1 ≤ β := fun k => by
        by_cases h : j₀ = k
        · subst h; simpa using hj₀
        · simp [h]
       have hsub : β - single j₀ 1 + single j₀ 1 = β := tsub_add_cancel_of_le hle
       have hcoeff : coeff β (X j₀ * G j₀) = coeff (β - single j₀ 1) (G j₀) := by
        rw [← hsub, coeff_mul, sum_eq_single (single j₀ 1, β - single j₀ 1)]
        · simp [coeff_X]
        · intro p hp hne_p
          by_cases hp1 : p.1 = single j₀ 1
          · exfalso; apply hne_p
            rw [mem_antidiagonal] at hp
            ext1
            · exact hp1
            · dsimp; rw [hp1, add_comm] at hp
              exact add_right_cancel hp
          · simp [coeff_X, hp1]
        · intro hmem
          exact absurd (mem_antidiagonal.mpr (add_comm _ _)) hmem
       rw [hcoeff]
       change coeff β F =
        if fIx (β - single j₀ 1 + single j₀ 1) = some j₀ then
         coeff (β - single j₀ 1 + single j₀ 1) F else 0
       rw [hsub, if_pos hfirst]
     · intro j _ hne_j
       by_cases hj : 1 ≤ β j
       · have hle : single j 1 ≤ β := fun k => by
          by_cases h : j = k
          · subst h; simpa using hj
          · simp [h]
         have hsub : β - single j 1 + single j 1 = β := tsub_add_cancel_of_le hle
         have hcoeff : coeff β (X j * G j) = coeff (β - single j 1) (G j) := by
          rw [← hsub, coeff_mul]; rw [sum_eq_single (single j 1, β - single j 1)]
          · simp [coeff_X]
          · intro p hp hne_p
            by_cases hp1 : p.1 = single j 1
            · exfalso; apply hne_p
              rw [mem_antidiagonal] at hp
              ext1
              · exact hp1
              · dsimp; rw [hp1, add_comm] at hp
                exact add_right_cancel hp
            · simp [coeff_X, hp1]
          · intro hmem
            refine absurd (mem_antidiagonal.mpr (add_comm _ _)) hmem
         rw [hcoeff]
         change (if fIx (β - single j 1 + single j 1) = some j then _
          else 0) = 0
         rw [hsub, hfirst, if_neg (fun h => hne_j (Option.some.inj h).symm)]
       · rw [coeff_mul]
         refine sum_eq_zero fun p hp => ?_
         by_cases hp1 : p.1 = single j 1
         · exfalso; apply hj
           rw [mem_antidiagonal] at hp
           have := congrArg (fun f : Fin m →₀ ℕ => f j) hp
           rw [hp1] at this; simp at this; omega
         · simp [coeff_X, hp1]
     · intro hmem; exact absurd (mem_univ j₀) hmem
  rw [hEq, pow_succ']
  refine Submodule.sum_mem _ fun j _ => Submodule.mul_mem_mul
   (Ideal.subset_span ⟨j, rfl⟩) (ih fun α hα => ?_)
  change (if fIx (α + single j 1) = some j then
   coeff (α + single j 1) F else 0) = 0
  split_ifs
  · refine hF _ ?_
    rw [monDeg_add]
    have : mDeg (single j 1) = 1 := by simp [mDeg]
    omega
  · rfl
theorem ipVP0 {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (v : InvPoly T m E) :
  ∃ k : ℕ, ∀ F ∈ varsI T m ^ k, F • v = 0 := by
 let w : (Fin m →₀ ℕ) →₀ E := v
 refine ⟨w.support.sup mDeg + 1, fun F hF => ?_⟩
 refine Finsupp.ext fun δ => ?_
 change (ipSMul F w) δ = 0
 rw [ipSMul, Finsupp.sum, Finsupp.finsetSum_apply]
 refine sum_eq_zero fun β hβ => ?_
 have hdeg : mDeg β ≤ w.support.sup mDeg := Finset.le_sup hβ
 have hrow : (ipAct F β (w β)) δ = 0 := by
  rw [← ipSingle, ipSCf]
  split_ifs with hδ
  · rw [coeff0VarsPow hF, zero_smul]
    have := mDegLe (show β - δ ≤ β from tsub_le_self)
    omega
  · rfl
 exact hrow
def fDegL (m N : ℕ) : Finset (Fin m →₀ ℕ) := ((equivFunOnFinite.symm : (Fin m → ℕ) → (Fin m →₀ ℕ)) ''
  ((Fintype.piFinset fun _ : Fin m => range N) : Set (Fin m → ℕ))).toFinset.filter
  fun β => mDeg β < N
theorem memFDL {m N : ℕ} {β : Fin m →₀ ℕ} :
  β ∈ fDegL m N ↔ mDeg β < N := by
 simp only [fDegL, mem_filter, Set.mem_toFinset, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
 intro hβ
 refine ⟨β, fun j => ?_, by ext k; rfl⟩
 have hle : single j (β j) ≤ β := fun k => by
  by_cases h : j = k
  · subst h; simp
  · simp [h]
 have h1 : mDeg (single j (β j)) = β j := by simp [mDeg]
 linarith [mDegLe hle]
def invPolyTrace (T : Type*) [CommRing T] (m : ℕ) (E : Type*)
  [AddCommGroup E] [Module T E] : InvPoly T m E →ₗ[T] E where
 toFun (v : (Fin m →₀ ℕ) →₀ E) := v 0
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
def invPolyCoinduce {T : Type*} [CommRing T] {m : ℕ} {E : Type*}
  [AddCommGroup E] [Module T E] (N : ℕ)
  (φ : MvS (Fin m) T →ₗ[T] E)
  (hφ : ∀ F ∈ varsI T m ^ N, φ F = 0) :
  MvS (Fin m) T →ₗ[MvS (Fin m) T] InvPoly T m E where
 toFun G := (fDegL m N).sum fun β =>
  single β (φ (monomial β 1 * G))
 map_add' G₁ G₂ := by
  change ((fDegL m N).sum fun β =>
   single β (φ (monomial β 1 * (G₁ + G₂)))) =
   ((fDegL m N).sum fun β => single β (φ (monomial β 1 * G₁))) +
   ((fDegL m N).sum fun β => single β (φ (monomial β 1 * G₂)))
  simp [mul_add, sum_add_distrib]
 map_smul' H G := by
  dsimp
  have htrunc : ∀ β ∈ fDegL m N, φ (monomial β 1 * (H * G)) = (fDegL m N).sum fun γ =>
      if β ≤ γ then coeff (γ - β) H •
       φ (monomial γ 1 * G) else 0 := by
   intro β hβ
   have hβN : mDeg β < N := memFDL.mp hβ
   let H₀ : MvS (Fin m) T := (fDegL m (N - mDeg β)).sum fun α =>
     monomial α (coeff α H)
   have hdiff : monomial β 1 * ((H - H₀) * G) ∈ varsI T m ^ N := by
    refine memVarsPow fun δ hδ => ?_
    rw [← mul_assoc, coeff_mul]
    refine sum_eq_zero fun p hp => ?_
    rw [mem_antidiagonal] at hp; rw [coeff_mul]
    have hzero : coeff p.1 (monomial β 1 * (H - H₀)) = 0 := by
     rw [coeff_mul]
     refine sum_eq_zero fun q hq => ?_
     rw [mem_antidiagonal] at hq
     by_cases hq1 : q.1 = β
     · have hq2 : mDeg q.2 < N - mDeg β := by
        have h1 := monDeg_add p.1 p.2
        have h2 := monDeg_add q.1 q.2
        rw [hp] at h1; rw [hq, hq1] at h2; omega
       have hc : coeff q.2 (H - H₀) = 0 := by
        simp only [H₀, map_sub, map_sum, coeff_monomial]; rw [sum_eq_single q.2]
        · simp
        · intro α _ hne; exact if_neg hne.symm
        · intro hmem; exact absurd (memFDL.mpr hq2) hmem
       rw [hc, mul_zero]
     · simp [coeff_monomial, hq1]
    rw [← coeff_mul, hzero, zero_mul]
   have heq : φ (monomial β 1 * (H * G)) = φ (monomial β 1 * (H₀ * G)) := by
    rw [← sub_eq_zero, ← map_sub]
    have : monomial β 1 * (H * G) - monomial β 1 * (H₀ * G) = monomial β 1 * ((H - H₀) * G) := by ring
    rw [this]; exact hφ _ hdiff
   rw [heq]; simp only [H₀, sum_mul, mul_sum, map_sum]
   have hterm : ∀ α : Fin m →₀ ℕ, monomial β (1 : T) * (monomial α (coeff α H) * G) = coeff α H • (monomial (β + α) (1 : T) * G) := by
    intro α
    rw [← mul_assoc, monomial_mul_monomial, one_mul, Algebra.smul_def, ← mul_assoc]; congr 1
    ext ξ
    change coeff ξ (monomial (β + α) (coeff α H)) = coeff ξ (C (coeff α H) * monomial (β + α) 1)
    simp [coeff_C_mul, coeff_monomial]
   simp_rw [hterm, map_smul]
   rw [← sum_filter]
   refine Finset.sum_bij (fun α _ => β + α) ?_ ?_ ?_ ?_
   · intro α hα
     rw [mem_filter, memFDL]
     have hα' := memFDL.mp hα
     rw [monDeg_add]; exact ⟨by omega, le_self_add⟩
   · intro α₁ _ α₂ _ h; exact add_left_cancel h
   · intro γ hγ
     rw [mem_filter, memFDL] at hγ
     refine ⟨γ - β, memFDL.mpr ?_, add_tsub_cancel_of_le hγ.2⟩
     rw [monDeg_sub hγ.2]; omega
   · intro α _
     have hsub : β + α - β = α := add_tsub_cancel_left β α
     rw [hsub]
  refine Finsupp.ext fun β => ?_
  change ((fDegL m N).sum fun ξ =>
   single ξ (φ (monomial ξ 1 * (H * G)))) β =
   (ipSMul H ((fDegL m N).sum fun γ =>
    single γ (φ (monomial γ 1 * G)))) β
  rw [invPolySMul_finsetSum, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
  simp_rw [ipSCf]
  by_cases hβ : β ∈ fDegL m N
  · rw [sum_eq_single β]
    · simp only [single_eq_same]
      exact htrunc β hβ
    · intro ξ _ hne; exact single_eq_of_ne hne.symm
    · intro hmem; exact absurd hβ hmem
  · rw [sum_eq_zero fun ξ hξ =>
     single_eq_of_ne (fun h : β = ξ => hβ (h ▸ hξ))]
    symm
    refine sum_eq_zero fun γ hγ => ?_
    rw [if_neg]; intro hle; exact hβ (memFDL.mpr (lt_of_le_of_lt (mDegLe hle)
     (memFDL.mp hγ)))
theorem ipInj.{u} (T : Type u) [CommRing T] [IsNoetherianRing T] (m : ℕ)
  (E : Type u) [AddCommGroup E] [Module T E] [Module.Injective T E] :
  Module.Injective (MvS (Fin m) T) (InvPoly T m E) := by
 let R : Type u := MvS (Fin m) T
 let P : Ideal R := varsI T m
 refine Module.Baer.injective fun J g => ?_
 have hfg : J.FG := IsNoetherian.noetherian J
 obtain ⟨S, hS⟩ := hfg
 have hmemS : ∀ {s : R}, s ∈ S → s ∈ J := fun hs => hS ▸ Ideal.subset_span hs
 have hkill_gen : ∃ k : ℕ, ∀ (s : R) (hs : s ∈ S), ∀ F ∈ P ^ k, F • g ⟨s, hmemS hs⟩ = 0 := by
  choose k hk using fun s : S =>
   ipVP0 (g ⟨s.1, hmemS s.2⟩)
  refine ⟨S.attach.sup k, fun s hs F hF => ?_⟩
  exact hk ⟨s, hs⟩ F (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_attach S ⟨s, hs⟩)) hF)
 obtain ⟨k, hk⟩ := hkill_gen
 have hkill_p : ∀ p ∈ P ^ k, ∀ (b : R) (hb : b ∈ J), p • g ⟨b, hb⟩ = 0 := by
  intro p hp b hb
  have hb' : b ∈ Ideal.span (S : Set R) := by rwa [hS]
  refine span_induction (p := fun x hx => p • g ⟨x, hS ▸ hx⟩ = 0)
   ?_ ?_ ?_ ?_ hb'
  · intro s hs; exact hk s hs p hp
  · have h0 : (⟨0, J.zero_mem⟩ : J) = 0 := rfl
    rw [h0, map_zero, smul_zero]
  · intro u v hu hv ihu ihv
    have hEq : (⟨u + v, J.add_mem (hS ▸ hu) (hS ▸ hv)⟩ : J) = ⟨u, hS ▸ hu⟩ + ⟨v, hS ▸ hv⟩ := rfl
    rw [hEq, map_add, smul_add, ihu, ihv, add_zero]
  · intro r u hu ihu
    have hEq : (⟨r • u, J.smul_mem r (hS ▸ hu)⟩ : J) = r • ⟨u, hS ▸ hu⟩ := rfl
    rw [hEq, map_smul, smul_comm, ihu, smul_zero]
 have hkill : ∀ x ∈ P ^ k • (J : Submodule R R), ∃ hx : x ∈ J, g ⟨x, hx⟩ = 0 := by
  intro x hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro p hp a ha
    refine ⟨J.smul_mem p ha, ?_⟩
    have hEq : (⟨p • a, J.smul_mem p ha⟩ : J) = p • ⟨a, ha⟩ := rfl
    rw [hEq, map_smul]; exact hkill_p p hp a ha
  · rintro u v ⟨hu, hgu⟩ ⟨hv, hgv⟩
    refine ⟨J.add_mem hu hv, ?_⟩
    have hEq : (⟨u + v, J.add_mem hu hv⟩ : J) = ⟨u, hu⟩ + ⟨v, hv⟩ := rfl
    rw [hEq, map_add, hgu, hgv, add_zero]
 obtain ⟨k₀, hk₀⟩ := Ideal.exists_pow_inf_eq_pow_smul P (J : Submodule R R)
 let N : ℕ := k₀ + k
 have hAR : P ^ N • (⊤ : Submodule R R) ⊓ J ≤ P ^ k • J := by
  have h1 := hk₀ N (Nat.le_add_right k₀ k)
  have hsub : N - k₀ = k := Nat.add_sub_cancel_left k₀ k
  rw [h1, hsub]; exact Submodule.smul_mono le_rfl inf_le_right
 have hvan : ∀ (x : R) (hxJ : x ∈ J), x ∈ P ^ N → g ⟨x, hxJ⟩ = 0 := by
  intro x hxJ hxP
  have hmem : x ∈ P ^ N • (⊤ : Submodule R R) ⊓ J := ⟨by simpa [Ideal.smul_eq_mul, Ideal.mul_top] using hxP, hxJ⟩
  obtain ⟨_, hg0⟩ := hkill x (hAR hmem)
  exact hg0
 let J_T : Submodule T R := J.restrictScalars T
 let PN_T : Submodule T R := (P ^ N).restrictScalars T
 let f_T : J_T →ₗ[T] R ⧸ PN_T := PN_T.mkQ.comp J_T.subtype
 let g_trace : J_T →ₗ[T] E := (invPolyTrace T m E).comp (g.restrictScalars T)
 have g_ker : ker f_T ≤ ker g_trace := by
  rintro ⟨x, hxJ⟩ hxP
  simp only [f_T, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, Submodule.mkQ_apply, mk_eq_zero] at hxP; rw [LinearMap.mem_ker]
  change invPolyTrace T m E (g ⟨x, hxJ⟩) = 0
  rw [hvan x hxJ hxP, map_zero]
 let g_bar : LinearMap.range f_T →ₗ[T] E := ((ker f_T).liftQ g_trace g_ker).comp f_T.quotKerEquivRange.symm.toLinearMap
 obtain ⟨φ_bar, hφ_bar⟩ := Module.Injective.out
  (LinearMap.range f_T).subtype Subtype.val_injective g_bar
 let φ : R →ₗ[T] E := φ_bar.comp PN_T.mkQ
 have hφ_van : ∀ F ∈ P ^ N, φ F = 0 := by
  intro F hF
  change φ_bar (Submodule.Quotient.mk F) = 0
  have h0 : (Submodule.Quotient.mk F : R ⧸ PN_T) = 0 := (mk_eq_zero PN_T).mpr hF
  rw [h0, map_zero]
 have hφ_ext : ∀ (x : R) (hx : x ∈ J), φ x = invPolyTrace T m E (g ⟨x, hx⟩) := by
  intro x hx
  let a : J_T := ⟨x, hx⟩
  let y : LinearMap.range f_T := ⟨f_T a, ⟨a, rfl⟩⟩
  have hy : φ_bar y.1 = g_bar y := hφ_bar y
  have hgb : g_bar y = g_trace a := by
   change (ker f_T).liftQ g_trace g_ker (f_T.quotKerEquivRange.symm ⟨f_T a, ⟨a, rfl⟩⟩)
    = g_trace a
   have hqk : f_T.quotKerEquivRange.symm ⟨f_T a, ⟨a, rfl⟩⟩ = Submodule.Quotient.mk a := f_T.quotKerEquivRange.injective (f_T.quotKerEquivRange.apply_symm_apply _)
   rw [hqk, Submodule.liftQ_apply]
  exact hy.trans hgb
 refine ⟨invPolyCoinduce N φ hφ_van, fun x hx => ?_⟩
 refine Finsupp.ext fun β => ?_
 let gx : (Fin m →₀ ℕ) →₀ E := g ⟨x, hx⟩
 change ((fDegL m N).sum fun ξ =>
  single ξ (φ (monomial ξ 1 * x))) β = gx β
 rw [Finsupp.finsetSum_apply]
 have hmon_apply : ∀ ξ : Fin m →₀ ℕ, invPolyTrace T m E (g ⟨monomial ξ 1 * x, J.mul_mem_left _ hx⟩) = gx ξ := by
  intro ξ
  have hEq : (⟨monomial ξ 1 * x, J.mul_mem_left _ hx⟩ : J) = monomial ξ (1 : T) • ⟨x, hx⟩ := rfl
  rw [hEq, map_smul]
  let w : (Fin m →₀ ℕ) →₀ E := g ⟨x, hx⟩
  change (ipSMul (monomial ξ 1) w) 0 = w ξ
  rw [ipSMul, Finsupp.sum, Finsupp.finsetSum_apply]
  by_cases hξ : ξ ∈ w.support
  · rw [sum_eq_single ξ]
    · rw [← ipSingle, ipSCf, if_pos (zero_le (a := ξ)), tsub_zero, MvPowerSeries.coeff_monomial_same, one_smul]
    · intro γ _ hne
      rw [← ipSingle, ipSCf, if_pos (zero_le (a := γ)), tsub_zero, coeff_monomial, if_neg hne, zero_smul]
    · intro hmem; exact absurd hξ hmem
  · rw [Finsupp.notMem_support_iff.mp hξ]
    refine sum_eq_zero fun γ hγ => ?_
    have hne : γ ≠ ξ := fun h => hξ (h ▸ hγ)
    rw [← ipSingle, ipSCf, if_pos (zero_le (a := γ)), tsub_zero, coeff_monomial, if_neg hne, zero_smul]
 by_cases hβ : β ∈ fDegL m N
 · rw [sum_eq_single β]
   · rw [single_eq_same, hφ_ext _ (J.mul_mem_left _ hx), hmon_apply]
   · intro ξ _ hne; exact single_eq_of_ne hne.symm
   · intro hmem; exact absurd hβ hmem
 · rw [sum_eq_zero fun ξ hξ =>
    single_eq_of_ne (fun h : β = ξ => hβ (h ▸ hξ))]
   symm; rw [← hmon_apply β]
   have hmemP : monomial β (1 : T) ∈ P ^ N := by
    refine memVarsPow fun δ hδ => ?_
    rw [coeff_monomial, if_neg]
    intro heq; subst heq; exact hβ (memFDL.mpr hδ)
   rw [hvan _ (J.mul_mem_left _ hx) (Ideal.mul_mem_right x _ hmemP), map_zero]
theorem inversePoly_nontrivial {T : Type*} (m : ℕ) {E : Type*} [AddCommGroup E]
  [Nontrivial E] : Nontrivial (InvPoly T m E) := by
 obtain ⟨e, he⟩ := exists_ne (0 : E)
 refine ⟨⟨(single 0 e : (Fin m →₀ ℕ) →₀ E), 0, fun h => he ?_⟩⟩
 have h0 : ((single (0 : Fin m →₀ ℕ) e : (Fin m →₀ ℕ) →₀ E)) 0 = 0 := congrArg (fun f : (Fin m →₀ ℕ) →₀ E => f 0) h
 simpa using h0
theorem ipInjDim0.{u} (T : Type u) [CommRing T] [IsNoetherianRing T]
  (m : ℕ) (E : Type u) [AddCommGroup E] [Module T E] [Nontrivial E] [Module.Injective T E] :
  injectiveDimension
   (ModuleCat.of (MvS (Fin m) T) (InvPoly T m E)) = 0 := by
 let R : Type u := MvS (Fin m) T
 let M : ModuleCat.{u} R := ModuleCat.of R (InvPoly T m E)
 have hinj_mod : Module.Injective R (InvPoly T m E) := ipInj T m E
 have hinj : Injective M := (Module.injective_iff_injective_object R (InvPoly T m E)).mp hinj_mod
 have hle : injectiveDimension M ≤ (0 : ℕ) := (injectiveDimension_le_iff M 0).mpr inferInstance
 have hntr : Nontrivial (InvPoly T m E) := inversePoly_nontrivial m
 have hne : injectiveDimension M ≠ ⊥ := by
  rw [ne_eq, injectiveDimension_eq_bot_iff]; intro hz
  have h0 : CategoryStruct.id M = 0 := hz.eq_of_src (CategoryStruct.id M) 0
  have hsub : Subsingleton M := ⟨fun x y =>
   (congrArg (fun k : M ⟶ M => k x) h0).trans
    (congrArg (fun k : M ⟶ M => k y) h0).symm⟩
  exact not_subsingleton M hsub
 cases h : injectiveDimension M with
 | bot => exact absurd h hne
 | coe a =>
  rw [h] at hle
  have ha : a ≤ (0 : ℕ∞) := WithBot.coe_le_coe.mp hle
  exact congrArg WithBot.some (le_antisymm ha (zero_le (a := a)))
theorem memVCC {T : Type*} [CommRing T] {m : ℕ}
  (F : MvS (Fin m) T) :
  F ∈ varsI T m ↔ constantCoeff F = 0 := by
 refine ⟨fun hF => ?_, fun h0 => ?_⟩
 · rw [← coeff_zero_eq_constantCoeff]
   exact coeff0VarsPow (N := 1) (by simpa using hF) (by simp [mDeg])
 · simpa using memVarsPow (F := F) (N := 1) fun β hβ => by
    have hβ0 : β = 0 := by
     ext j; by_contra hj
     have hle : single j 1 ≤ β := fun k => by
      by_cases h : j = k
      · subst h; simpa using Nat.one_le_iff_ne_zero.mpr hj
      · simp [h]
     have h1 : mDeg (single j 1) = 1 := by simp [mDeg]
     linarith [mDegLe hle]
    rw [hβ0, coeff_zero_eq_constantCoeff, h0]
theorem ker_constantCoeff_eq_varsIdeal (T : Type*) [CommRing T] (m : ℕ) :
  varsI T m = RingHom.ker (constantCoeff : MvS (Fin m) T →+* T) :=
 Ideal.ext fun F => memVCC F
theorem ccSurj (T : Type*) [CommRing T] (m : ℕ) :
  Function.Surjective (constantCoeff : MvS (Fin m) T →+* T) :=
 fun t => ⟨C t, constantCoeff_C t⟩
def mvPowerSeriesQuotVarsEquiv (T : Type*) [CommRing T] (m : ℕ) :
  (MvS (Fin m) T ⧸ varsI T m) ≃+* T :=
 (quotEquivOfEq (ker_constantCoeff_eq_varsIdeal T m)).trans
  (RingHom.quotientKerEquivOfSurjective (ccSurj T m))
theorem ipSupp (T : Type*) [CommRing T] [IsDomain T] (m : ℕ)
  (E : Type*) [AddCommGroup E] [Module T E] [Nontrivial E] [Module.IsTorsionFree T E] :
  Module.support (MvS (Fin m) T) (InvPoly T m E) = zeroLocus (varsI T m : Set (MvS (Fin m) T)) := by
 let R := MvS (Fin m) T
 ext p; rw [Module.mem_support_iff, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
 refine ⟨fun hntr => ?_, fun hle => ?_⟩
 · by_contra hnot
   have hex : ∃ j : Fin m, (X j : R) ∉ p.asIdeal := by
    by_contra hall
    apply hnot
    rw [varsI, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_contra hj
    exact hall ⟨j, hj⟩
   obtain ⟨j, hj⟩ := hex
   obtain ⟨x, hx⟩ := exists_ne (0 : LocalizedModule p.asIdeal.primeCompl (InvPoly T m E))
   apply hx
   induction x using induction_on with
   | h v s =>
    obtain ⟨k, hk⟩ := ipVP0 v
    have hXmem : (X j : R) ^ k ∈ varsI T m ^ k := Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) k
    have hXnot : (X j : R) ^ k ∈ p.asIdeal.primeCompl := p.asIdeal.primeCompl.pow_mem hj k
    rw [← zero_mk 1, mk_eq]
    refine ⟨⟨(X j : R) ^ k, hXnot⟩, ?_⟩
    simp only [smul_zero, one_smul]; exact hk _ hXmem
 · obtain ⟨e, he⟩ := exists_ne (0 : E)
   let e₀ : InvPoly T m E := (single 0 e : (Fin m →₀ ℕ) →₀ E)
   refine ⟨⟨LocalizedModule.mk e₀ 1, 0, fun h => ?_⟩⟩
   rw [← zero_mk 1, mk_eq] at h
   obtain ⟨⟨F, hFp⟩, hFe⟩ := h
   simp only [smul_zero, one_smul] at hFe
   have hc0 : constantCoeff F ≠ 0 := by
    intro hc
    apply hFp
    exact hle ((memVCC F).mpr hc)
   have h0 : (ipSMul F (single 0 e)) 0 = 0 := congrArg (invPolyTrace T m E) hFe
   rw [ipSCf, if_pos le_rfl, tsub_self, coeff_zero_eq_constantCoeff] at h0; exact he ((smul_eq_zero.mp h0).resolve_left hc0)
theorem ipFgDim (T : Type*) [CommRing T] [IsDomain T] (m : ℕ)
  (E : Type*) [AddCommGroup E] [Module T E] [Nontrivial E] [Module.IsTorsionFree T E] :
  fgSubmoduleKrullDim (MvS (Fin m) T) (InvPoly T m E) = ringKrullDim T := by
 rw [fgDimEqSupp, Module.supportDim, ipSupp T m E, ← ringKrullDim_quotient]; exact RingEquiv.ringKrullDim (mvPowerSeriesQuotVarsEquiv T m)
def rDep (S : Type*) [CommRing S] : WithBot ℕ∞ := ⨆ (rs : List S) (_ : IsRegular S rs), ((rs.length : ℕ∞) : WithBot ℕ∞)
theorem regMax {S : Type*} [CommRing S] [IsLocalRing S]
  {rs : List S} (hrs : IsRegular S rs) :
  ∀ r ∈ rs, r ∈ maximalIdeal S := by
 intro r hr
 by_contra hnot
 have hunit : IsUnit r := IsLocalRing.notMem_maximalIdeal.mp hnot
 apply hrs.top_ne_smul
 symm; rw [Ideal.smul_eq_mul, Ideal.mul_top]; exact eq_top_of_isUnit_mem (ofList rs) (Ideal.subset_span hr) hunit
theorem ofList_map_eq {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (l : List R) :
  ofList (l.map f) = Ideal.map f (ofList l) := by
 have hset : {s : S | s ∈ l.map f} = f '' {r : R | r ∈ l} := by
  ext s; simp
 rw [ofList, ofList, Ideal.map_span, hset]
open Pointwise in
theorem memSpanSmul {S : Type*} [CommRing S] (x a : S) :
  a ∈ (x • (⊤ : Submodule S S)) ↔ a ∈ Ideal.span ({x} : Set S) := by
 rw [mem_span_singleton]; exact ⟨fun ⟨b, _, hb⟩ => ⟨b, by simpa [smul_eq_mul] using hb.symm⟩,
  fun ⟨b, hb⟩ => ⟨b, trivial, by simpa [smul_eq_mul] using hb.symm⟩⟩
theorem regREq {R S : Type*} [CommRing R] [CommRing S]
  (e : R ≃+* S) {rs : List R} (hrs : IsRegular R rs) :
  IsRegular S (rs.map e) := by
 have hmem_map : ∀ (l : List R) (a : R), e a ∈ ofList (l.map e) ↔ a ∈ ofList l := fun l a => by
  change e.toRingHom a ∈ ofList (l.map e.toRingHom) ↔ a ∈ ofList l
  rw [ofList_map_eq, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]; exact ⟨fun ⟨b, hb, hbe⟩ => e.injective hbe ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩
 refine ⟨(RingTheory.Sequence.isWeaklyRegular_iff S (rs.map e)).mpr fun j hj => ?_,
  fun htop => hrs.top_ne_smul ?_⟩
 · rw [List.length_map] at hj
   have hj' := (RingTheory.Sequence.isWeaklyRegular_iff R rs).mp hrs.1 j hj
   intro u v huv
   induction u using Submodule.Quotient.induction_on with
   | H u =>
    induction v using Submodule.Quotient.induction_on with
    | H v =>
     obtain ⟨a, rfl⟩ := e.surjective u
     obtain ⟨b, rfl⟩ := e.surjective v
     have h1 : e (rs[j] * (a - b)) ∈ ofList ((rs.take j).map e) := by
      have h0 := (Submodule.Quotient.eq _).mp huv
      rw [Ideal.smul_eq_mul, Ideal.mul_top, ← List.map_take] at h0; simpa [map_mul, map_sub, mul_sub] using h0
     have h2 : rs[j] * (a - b) ∈ ofList (rs.take j) := (hmem_map _ _).mp h1
     have h3 : rs[j] • (Submodule.Quotient.mk a :
       R ⧸ (ofList (rs.take j) • (⊤ : Submodule R R))) =
       rs[j] • Submodule.Quotient.mk b :=
      (Submodule.Quotient.eq _).mpr
       (by simpa [Ideal.smul_eq_mul, Ideal.mul_top, mul_sub] using h2)
     have h4 : a - b ∈ ofList (rs.take j) := by
      simpa [Ideal.smul_eq_mul, Ideal.mul_top] using (Submodule.Quotient.eq _).mp (hj' h3)
     refine (Submodule.Quotient.eq _).mpr ?_
     rw [Ideal.smul_eq_mul, Ideal.mul_top, ← List.map_take, ← map_sub]; exact (hmem_map _ _).mpr h4
 · symm; rw [eq_top_iff]; rintro a -
   have ha : e a ∈ ofList (rs.map e) • (⊤ : Submodule S S) := htop ▸ trivial
   rw [Ideal.smul_eq_mul, Ideal.mul_top] at ha ⊢; exact (hmem_map rs a).mp ha
theorem regCQ {S : Type*} [CommRing S] (x : S) (rs : List S) :
    IsRegular S (x :: rs) ↔
      IsSMulRegular S x ∧ IsRegular (S ⧸ Ideal.span ({x} : Set S))
          (rs.map (Ideal.Quotient.mk (Ideal.span ({x} : Set S)))) := by
  rw [isRegular_cons_iff]
  refine and_congr_right fun _ => ?_
  let I : Ideal S := Ideal.span ({x} : Set S)
  let Q := S ⧸ I
  have hmod : ∀ (l : List S) (u : S), u ∈ I ⊔ ofList l ↔
        (Submodule.Quotient.mk u : QuotSMulTop x S) ∈
          ofList l • (⊤ : Submodule S (QuotSMulTop x S)) := fun l u => by
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_sup.mp hu
      have hmk1 : (Submodule.Quotient.mk u₁ : QuotSMulTop x S) = 0 := (mk_eq_zero _).mpr
          ((memSpanSmul x u₁).mpr hu₁)
      rw [mk_add, hmk1, zero_add]
      have hsm : u₂ • (Submodule.Quotient.mk (1 : S) : QuotSMulTop x S) ∈
          ofList l • (⊤ : Submodule S (QuotSMulTop x S)) :=
        Submodule.smul_mem_smul hu₂ trivial
      have hmk : u₂ • (Submodule.Quotient.mk (1 : S) : QuotSMulTop x S) = Submodule.Quotient.mk u₂ := by
        change Submodule.Quotient.mk (u₂ * 1) = Submodule.Quotient.mk u₂; rw [mul_one]
      rwa [hmk] at hsm
    · refine Submodule.smul_induction_on
        (p := fun w => ∀ v : S, (Submodule.Quotient.mk v : QuotSMulTop x S) = w → v ∈ I ⊔ ofList l) hu
        (fun r hr m _ v hv => by
          induction m using Submodule.Quotient.induction_on with
          | H m₀ =>
            have hvm : v - r * m₀ ∈ I := (memSpanSmul x _).mp ((Submodule.Quotient.eq _).mp hv)
            have hEq : v = (v - r * m₀) + r * m₀ := by ring
            rw [hEq]; exact Submodule.add_mem_sup hvm (Ideal.mul_mem_right m₀ (ofList l) hr))
        (fun w₁ w₂ ih₁ ih₂ v hv => by
          induction w₁ using Submodule.Quotient.induction_on with
          | H v₁ =>
            induction w₂ using Submodule.Quotient.induction_on with
            | H v₂ =>
              have hdiff : v - (v₁ + v₂) ∈ I := (memSpanSmul x _).mp ((Submodule.Quotient.eq _).mp hv)
              have hEq : v = (v - (v₁ + v₂)) + (v₁ + v₂) := by ring
              rw [hEq]; exact add_mem (Submodule.mem_sup_left hdiff)
                (add_mem (ih₁ v₁ rfl) (ih₂ v₂ rfl)))
        u rfl
  have hmodQ : ∀ (l : List S) (u : S), u ∈ I ⊔ ofList l ↔
        Ideal.Quotient.mk I u ∈
          ofList (l.map (Ideal.Quotient.mk I)) • (⊤ : Submodule Q Q) :=
    fun l u => by
      rw [Ideal.smul_eq_mul, Ideal.mul_top, ofList_map_eq, Ideal.mem_map_iff_of_surjective _ mk_surjective]
      refine ⟨fun hu => ?_, fun ⟨c, hc, hce⟩ => ?_⟩
      · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_sup.mp hu
        refine ⟨u₂, hu₂, ?_⟩
        rw [map_add, eq_zero_iff_mem.mpr hu₁, zero_add]
      · have hdiff : u - c ∈ I := Ideal.Quotient.eq.mp hce.symm
        have hEq : u = (u - c) + c := by ring
        rw [hEq]; exact Submodule.add_mem_sup hdiff hc
  have hwr_iff : RingTheory.Sequence.IsWeaklyRegular (QuotSMulTop x S) rs ↔
      RingTheory.Sequence.IsWeaklyRegular Q (rs.map (Ideal.Quotient.mk I)) := by
    simp only [RingTheory.Sequence.isWeaklyRegular_iff, List.length_map]
    refine forall₂_congr fun j hj => ⟨fun hj' a b hab => ?_, fun hj' a b hab => ?_⟩
    · induction a using Submodule.Quotient.induction_on with
      | H a =>
        induction b using Submodule.Quotient.induction_on with
        | H b =>
          obtain ⟨a₀, rfl⟩ := mk_surjective a
          obtain ⟨b₀, rfl⟩ := mk_surjective b
          have h1 : rs[j] * (a₀ - b₀) ∈ I ⊔ ofList (rs.take j) := by
            refine (hmodQ (rs.take j) _).mpr ?_
            have h0 := (Submodule.Quotient.eq _).mp hab
            rw [← List.map_take] at h0; simpa [map_mul, map_sub, mul_sub] using h0
          have h2 : rs[j] • (Submodule.Quotient.mk
              (Submodule.Quotient.mk a₀ : QuotSMulTop x S) :
              QuotSMulTop x S ⧸ (ofList (rs.take j) •
                (⊤ : Submodule S (QuotSMulTop x S)))) =
              rs[j] • Submodule.Quotient.mk (Submodule.Quotient.mk b₀) := by
            refine (Submodule.Quotient.eq _).mpr ?_
            have hm := (hmod (rs.take j) _).mp h1
            rwa [mul_sub, mk_sub] at hm
          have h3 : a₀ - b₀ ∈ I ⊔ ofList (rs.take j) := (hmod (rs.take j) _).mpr ((Submodule.Quotient.eq _).mp (hj' h2))
          refine (Submodule.Quotient.eq _).mpr ?_
          rw [← List.map_take, ← map_sub]; exact (hmodQ (rs.take j) _).mp h3
    · induction a using Submodule.Quotient.induction_on with
      | H a =>
        induction b using Submodule.Quotient.induction_on with
        | H b =>
          induction a using Submodule.Quotient.induction_on with
          | H a₀ =>
            induction b using Submodule.Quotient.induction_on with
            | H b₀ =>
              have hj_map : j < (rs.map (Ideal.Quotient.mk I)).length := by
                rw [List.length_map]; exact hj
              have h1 : rs[j] * (a₀ - b₀) ∈ I ⊔ ofList (rs.take j) := by
                refine (hmod (rs.take j) _).mpr ?_
                have hm := (Submodule.Quotient.eq _).mp hab
                have hmk : rs[j] • (Submodule.Quotient.mk a₀ : QuotSMulTop x S) -
                    rs[j] • Submodule.Quotient.mk b₀ =
                    Submodule.Quotient.mk (rs[j] * (a₀ - b₀)) := by
                  change Submodule.Quotient.mk (rs[j] * a₀ - rs[j] * b₀) = _; rw [mul_sub]
                rwa [hmk] at hm
              have h2 : (rs.map (Ideal.Quotient.mk I))[j] •
                  (Submodule.Quotient.mk (Ideal.Quotient.mk I a₀) :
                    Q ⧸ (ofList ((rs.map (Ideal.Quotient.mk I)).take j) •
                      (⊤ : Submodule Q Q))) =
                  (rs.map (Ideal.Quotient.mk I))[j] •
                    Submodule.Quotient.mk (Ideal.Quotient.mk I b₀) := by
                refine (Submodule.Quotient.eq _).mpr ?_
                have h0 := (hmodQ (rs.take j) _).mp h1
                rw [List.map_take] at h0; simpa [List.getElem_map, map_mul, map_sub, smul_eq_mul, mul_sub] using h0
              have h3 : a₀ - b₀ ∈ I ⊔ ofList (rs.take j) := by
                refine (hmodQ (rs.take j) _).mpr ?_
                have h0 := (Submodule.Quotient.eq _).mp (hj' h2)
                rw [← List.map_take] at h0; simpa [map_sub] using h0
              exact (Submodule.Quotient.eq _).mpr ((hmod (rs.take j) _).mp h3)
  have htop_iff : (⊤ : Submodule S (QuotSMulTop x S)) = ofList rs • ⊤ ↔
      (⊤ : Submodule Q Q) = ofList (rs.map (Ideal.Quotient.mk I)) • ⊤ :=
    ⟨fun h => by
      symm; rw [eq_top_iff]; rintro q -
      obtain ⟨a, rfl⟩ := mk_surjective q
      exact (hmodQ rs a).mp ((hmod rs a).mpr (h ▸ trivial)),
     fun h => by
      symm; rw [eq_top_iff]; rintro m -
      induction m using Submodule.Quotient.induction_on with
      | H a => exact (hmod rs a).mp ((hmodQ rs a).mpr (h ▸ trivial))⟩
  exact ⟨fun h => ⟨hwr_iff.mp h.1, fun ht => h.2 (htop_iff.mpr ht)⟩,
    fun h => ⟨hwr_iff.mpr h.1, fun ht => h.2 (htop_iff.mp ht)⟩⟩
theorem dimLeQSucc {S : Type*} [CommRing S]
  [IsNoetherianRing S] [IsLocalRing S] {x : S} (hx : x ∈ maximalIdeal S) :
  ringKrullDim S ≤ ringKrullDim (S ⧸ Ideal.span ({x} : Set S)) + 1 := by
 have hjac : x ∈ (Module.annihilator S S).jacobson := by
  have hann : Module.annihilator S S = ⊥ := Module.annihilator_eq_bot.mpr
    ((faithfulSMul_iff_algebraMap_injective S S).mpr Function.injective_id)
  rw [hann]; exact IsLocalRing.maximalIdeal_le_jacobson ⊥ hx
 have hle : Module.supportDim S S ≤ Module.supportDim S (QuotSMulTop x S) + 1 := Module.supportDim_le_supportDim_quotSMulTop_succ_of_mem_jacobson hjac
 let e : QuotSMulTop x S ≃ₗ[S] (S ⧸ Ideal.span ({x} : Set S)) := Submodule.quotEquivOfEq _ _ (Submodule.ext (memSpanSmul x))
 rwa [Module.supportDim_self_eq_ringKrullDim, Module.supportDim_eq_of_equiv e, Module.supportDim_quotient_eq_ringKrullDim] at hle
theorem regLenA.{u} :
  ∀ (n : ℕ) {S : Type u} [CommRing S] [IsNoetherianRing S] [IsLocalRing S]
   {rs : List S}, rs.length = n → IsRegular S rs →
   ∀ {q : Ideal S}, q ∈ associatedPrimes S S → ((n : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ q)
 | 0, S, _, _, _, _, _, _, q, hq => by
  have hqp : q.IsPrime := hq.isPrime
  have _ : IsDomain (S ⧸ q) := (isDomain_iff_prime q).mpr hqp
  exact ringKrullDim_nonneg_of_nontrivial
 | n + 1, _, _, _, _, [], hlen, _, _, _ => by simp at hlen
 | n + 1, S, _, _, _, x :: tail, hlen, hrs, q, hq => by
  have htL : tail.length = n := Nat.succ.inj hlen
  have hx_mem : x ∈ maximalIdeal S := regMax hrs x List.mem_cons_self
  obtain ⟨hx_reg, htailQ⟩ := (regCQ x tail).mp hrs
  let I : Ideal S := Ideal.span ({x} : Set S)
  have hI_ne : I ≠ ⊤ := fun htop =>
   (maximalIdeal.isMaximal S).ne_top
    (eq_top_iff.mpr (le_trans (le_of_eq htop.symm)
     (Ideal.span_le.mpr (singleton_subset_iff.mpr hx_mem))))
  let Q : Type u := S ⧸ I
  have _ : Nontrivial Q := nontrivial_iff.mpr hI_ne
  have _ : IsLocalRing Q := IsLocalRing.of_surjective' _ mk_surjective
  have hqp : q.IsPrime := hq.isPrime
  obtain ⟨_, s, hq_eq⟩ := isAssociatedPrime_iff.mp hq
  have hs0 : s ≠ 0 := by
   intro hs; apply hqp.ne_top; rw [hq_eq, eq_top_iff]; rintro r -
   simp [Submodule.mem_colon_singleton, hs]
  have hx_not_q : x ∉ q := by
   intro hxq
   have hxs : x • s = 0 := by
    have hm : x ∈ (⊥ : Submodule S S).colon {s} := hq_eq ▸ hxq
    rwa [Submodule.mem_colon_singleton, Submodule.mem_bot] at hm
   exact hs0 (hx_reg (by simpa using hxs))
  have hkrull : ⨅ n : ℕ, I ^ n = ⊥ := Ideal.iInf_pow_eq_bot_of_isLocalRing I hI_ne
  have hnot_all : ¬ ∀ n : ℕ, s ∈ I ^ n := fun hall =>
   hs0 (Ideal.mem_bot.mp (hkrull ▸ Ideal.mem_iInf.mpr hall))
  obtain ⟨m, hm_not⟩ : ∃ m : ℕ, s ∈ I ^ m ∧ s ∉ I ^ (m + 1) := by
   obtain ⟨n, hn⟩ := not_forall.mp hnot_all
   induction n with
   | zero => simp at hn
   | succ n ihn =>
    by_cases hsn : s ∈ I ^ n
    · exact ⟨n, hsn, hn⟩
    · exact ihn hsn
  have hIm : I ^ m = Ideal.span ({x ^ m} : Set S) := Ideal.span_singleton_pow x m
  obtain ⟨t, ht⟩ := mem_span_singleton.mp (hIm ▸ hm_not.1)
  have ht_not_I : t ∉ I := by
   intro htI
   apply hm_not.2
   rw [Ideal.span_singleton_pow, mem_span_singleton]
   obtain ⟨u, hu⟩ := mem_span_singleton.mp htI
   exact ⟨u, by rw [ht, hu]; ring⟩
  let tbar : Q := Ideal.Quotient.mk I t
  have htbar0 : tbar ≠ 0 := fun h0 => ht_not_I (eq_zero_iff_mem.mp h0)
  have hq_kill : ∀ r ∈ q, Ideal.Quotient.mk I r * tbar = 0 := by
   intro r hr
   have hrs0 : r * s = 0 := by
    have hm : r ∈ (⊥ : Submodule S S).colon {s} := hq_eq ▸ hr
    have h1 : r • s = 0 := by
     rwa [Submodule.mem_colon_singleton, Submodule.mem_bot] at hm
    simpa using h1
   have hxm : x ^ m * (r * t) = 0 := by
    calc
     x ^ m * (r * t) = r * (x ^ m * t) := by ring
     _ = r * s := by rw [← ht]
     _ = 0 := hrs0
   have hrt : r * t = 0 := (hx_reg.pow m) (by simpa using hxm)
   change Ideal.Quotient.mk I (r * t) = 0
   rw [hrt, map_zero]
  let N : Submodule Q Q := Submodule.span Q ({tbar} : Set Q)
  have hN_ntr : Nontrivial N := ⟨⟨⟨tbar, subset_span rfl⟩, 0,
   fun h => htbar0 (congrArg Subtype.val h)⟩⟩
  obtain ⟨Pbar, hPbar⟩ := associatedPrimes.nonempty Q N
  obtain ⟨hPbar_p, ⟨y, hyN⟩, hPeq⟩ := isAssociatedPrime_iff.mp hPbar
  have hPbar_Q : Pbar ∈ associatedPrimes Q Q := by
   refine isAssociatedPrime_iff.mpr ⟨hPbar_p, y, ?_⟩
   rw [hPeq]; ext u; simp only [Submodule.mem_colon_singleton, Submodule.mem_bot]; exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hq_le_P : q ≤ Pbar.comap (Ideal.Quotient.mk I) := by
   obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyN
   intro r hr; rw [Ideal.mem_comap, hPeq, Submodule.mem_colon_singleton, Submodule.mem_bot]
   apply Subtype.ext
   change Ideal.Quotient.mk I r * (c * tbar) = 0
   rw [mul_left_comm, hq_kill r hr, mul_zero]
  let P : Ideal S := Pbar.comap (Ideal.Quotient.mk I)
  have hPp : P.IsPrime := hPbar_Q.isPrime.comap (Ideal.Quotient.mk I)
  have hq_lt_P : q < P := lt_of_le_of_ne hq_le_P fun heq =>
   hx_not_q (heq ▸ (show Ideal.Quotient.mk I x ∈ Pbar by
    have hxI : Ideal.Quotient.mk I x = 0 := eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hxI]; exact Pbar.zero_mem))
  have hih := regLenA n
   (by rw [List.length_map, htL]) htailQ hPbar_Q
  have hIP : I ≤ P := fun a ha => by
   change Ideal.Quotient.mk I a ∈ Pbar
   rw [eq_zero_iff_mem.mpr ha]; exact Pbar.zero_mem
  have hPbar_eq : Pbar = Ideal.map (Ideal.Quotient.mk I) P := by
   ext y; obtain ⟨a, rfl⟩ := mk_surjective y
   rw [Ideal.mem_map_iff_of_surjective _ mk_surjective]
   refine ⟨fun h => ⟨a, h, rfl⟩, fun ⟨b, hb, hbe⟩ => ?_⟩
   have hd : a - b ∈ P := hIP (Ideal.Quotient.eq.mp hbe.symm)
   have h1 : Ideal.Quotient.mk I a = Ideal.Quotient.mk I ((a - b) + b) := by congr 1; ring
   rw [h1, map_add]; exact add_mem hd hb
  have hquot_eq : ringKrullDim (Q ⧸ Pbar) = ringKrullDim (S ⧸ P) := RingEquiv.ringKrullDim
    ((quotEquivOfEq hPbar_eq).trans (DoubleQuot.quotQuotEquivQuotOfLE hIP))
  rw [hquot_eq] at hih
  have hstep : ringKrullDim (S ⧸ P) + 1 ≤ ringKrullDim (S ⧸ q) := by
   let _ : Nonempty (zeroLocus (P : Set S)) := ⟨⟨⟨P, hPp⟩, Set.Subset.rfl⟩⟩
   let _ : Nonempty (zeroLocus (q : Set S)) := ⟨⟨⟨q, hqp⟩, Set.Subset.rfl⟩⟩
   rw [ringKrullDim_quotient, ringKrullDim_quotient, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe, ENat.iSup_add, iSup_le_iff]
   intro s
   let s' : LTSeries (zeroLocus (q : Set S)) :=
    { length := s.length + 1
      toFun := Fin.cases ⟨⟨q, hqp⟩, Set.Subset.rfl⟩
       (fun j => ⟨(s j).1, Set.Subset.trans hq_le_P (s j).2⟩)
      step := Fin.cases (show (⟨q, hqp⟩ : PrimeSpectrum S) < (s 0).1 from
       lt_of_lt_of_le (show (⟨q, hqp⟩ : PrimeSpectrum S) < ⟨P, hPp⟩ from hq_lt_P)
        (show (⟨P, hPp⟩ : PrimeSpectrum S) ≤ (s 0).1 from (s 0).2))
       (fun j => s.step j) }
   exact le_iSup (fun t : LTSeries (zeroLocus (q : Set S)) => (t.length : ℕ∞)) s'
  simp only [Nat.cast_add, Nat.cast_one]; exact le_trans (add_le_add_left hih 1) hstep
theorem regLenLe {S : Type*} [CommRing S] [IsNoetherianRing S]
  [IsLocalRing S] {rs : List S} (hrs : IsRegular S rs)
  {q : Ideal S} (hq : q ∈ associatedPrimes S S) :
  ((rs.length : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ q) :=
 regLenA rs.length rfl hrs hq
theorem rDepLe (S : Type*) [CommRing S] [IsNoetherianRing S] [IsLocalRing S] :
  rDep S ≤ ringKrullDim S := by
 obtain ⟨q, hq⟩ := associatedPrimes.nonempty S S
 refine iSup₂_le fun rs hrs =>
  le_trans (regLenLe hrs hq) (ringKrullDim_quotient_le _)
theorem cmMinP {S : Type*} [CommRing S]
  (hCM : IsCohenMacaulayLocalRing S) {q : Ideal S} (hq : q ∈ associatedPrimes S S) :
  ringKrullDim (S ⧸ q) = ringKrullDim S ∧ q ∈ minimalPrimes S := by
 obtain ⟨hN, hL, hdep⟩ := hCM
 have hdE : ringKrullDim (S ⧸ q) = ringKrullDim S := le_antisymm (ringKrullDim_quotient_le _)
   (hdep ▸ iSup₂_le fun rs hrs => regLenLe hrs hq)
 refine ⟨hdE, ⟨⟨hq.isPrime, bot_le⟩, fun p ⟨hpp, _⟩ hpq => ?_⟩⟩
 by_contra hnot
 have hlt : p < q := lt_of_le_of_ne hpq fun he => hnot (he ▸ le_rfl)
 have hfin : ringKrullDim S ≠ ⊤ := ringKrullDim_ne_top
 have hbot : ringKrullDim S ≠ ⊥ := ringKrullDim_ne_bot
 have hstep : ringKrullDim (S ⧸ q) + 1 ≤ ringKrullDim (S ⧸ p) := by
  have hqp : q.IsPrime := hq.isPrime
  let _ : Nonempty (zeroLocus (q : Set S)) := ⟨⟨⟨q, hqp⟩, Set.Subset.rfl⟩⟩
  let _ : Nonempty (zeroLocus (p : Set S)) := ⟨⟨⟨p, hpp⟩, Set.Subset.rfl⟩⟩
  rw [ringKrullDim_quotient, ringKrullDim_quotient, Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe, ENat.iSup_add, iSup_le_iff]
  intro s
  let s' : LTSeries (zeroLocus (p : Set S)) :=
   { length := s.length + 1
     toFun := Fin.cases ⟨⟨p, hpp⟩, Set.Subset.rfl⟩
      (fun j => ⟨(s j).1, Set.Subset.trans hpq (s j).2⟩)
     step := Fin.cases (show (⟨p, hpp⟩ : PrimeSpectrum S) < (s 0).1 from
      lt_of_lt_of_le (show (⟨p, hpp⟩ : PrimeSpectrum S) < ⟨q, hqp⟩ from hlt)
       (show (⟨q, hqp⟩ : PrimeSpectrum S) ≤ (s 0).1 from (s 0).2))
      (fun j => s.step j) }
  exact le_iSup (fun t : LTSeries (zeroLocus (p : Set S)) => (t.length : ℕ∞)) s'
 have hle : ringKrullDim S + 1 ≤ ringKrullDim S := by
  calc
   ringKrullDim S + 1 = ringKrullDim (S ⧸ q) + 1 := by rw [hdE]
   _ ≤ ringKrullDim (S ⧸ p) := hstep
   _ ≤ ringKrullDim S := ringKrullDim_quotient_le p
 cases hd : ringKrullDim S with
 | bot => exact hbot hd
 | coe a =>
  cases a with
  | top => exact hfin hd
  | coe d =>
   rw [hd, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe] at hle
   norm_cast at hle
   omega
theorem dimEqNat (S : Type*) [CommRing S] [IsNoetherianRing S]
  [IsLocalRing S] : ∃ d : ℕ, ringKrullDim S = d := by
 cases h : ringKrullDim S with
 | bot => exact absurd h ringKrullDim_ne_bot
 | coe a =>
  cases a with
  | top => exact absurd h ringKrullDim_ne_top
  | coe d => exact ⟨d, rfl⟩
theorem cmQReg.{u} {S : Type u} [CommRing S]
  (hCM : IsCohenMacaulayLocalRing S) {x : S}
  (hx_mem : x ∈ let _ := hCM.2.1; maximalIdeal S)
  (hx_reg : IsSMulRegular S x) :
  IsCohenMacaulayLocalRing (S ⧸ Ideal.span ({x} : Set S)) := by
 obtain ⟨hN, hL, hdep⟩ := hCM
 let I : Ideal S := Ideal.span ({x} : Set S)
 let Q : Type u := S ⧸ I
 have hI_ne : I ≠ ⊤ := fun htop =>
  (maximalIdeal.isMaximal _).ne_top
   (eq_top_iff.mpr (le_trans (le_of_eq htop.symm)
    ((Ideal.span_le.mpr (singleton_subset_iff.mpr hx_mem)))))
 have hQ_ntr : Nontrivial Q := nontrivial_iff.mpr hI_ne
 have hQ_loc : IsLocalRing Q := IsLocalRing.of_surjective' _ mk_surjective
 obtain ⟨d, hd⟩ := dimEqNat S
 have hd_pos : 1 ≤ d := by
  have h1 : IsRegular S [x] := (regCQ x []).mpr
    ⟨hx_reg, ⟨fun i hi => by simp at hi⟩, by
     change (⊤ : Submodule Q Q) ≠ _; simp [ofList]⟩
  have hle : ((1 : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim S := hdep ▸ le_iSup₂ (f := fun (rs : List S) (_ : IsRegular S rs) =>
    ((rs.length : ℕ∞) : WithBot ℕ∞)) [x] h1
  rw [hd] at hle; exact Nat.cast_le.mp hle
 obtain ⟨rs, hrs, hrs_len⟩ :
   ∃ rs : List S, IsRegular S rs ∧ rs.length = d := by
  by_contra hall
  have hle : rDep S ≤ (((d - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
   refine iSup₂_le fun rs hrs => ?_
   have h1 : ((rs.length : ℕ∞) : WithBot ℕ∞) ≤ d := hd ▸ le_trans (le_iSup₂ (f := fun (l : List S) (_ : IsRegular S l) =>
     ((l.length : ℕ∞) : WithBot ℕ∞)) rs hrs) (rDepLe S)
   have h2 : rs.length ≤ d := Nat.cast_le.mp h1
   have h3 : rs.length ≠ d := fun he => hall ⟨rs, hrs, he⟩
   exact Nat.cast_le.mpr (by omega)
  have hEq : (((d : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (((d - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
   calc
    (((d : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim S := hd.symm
    _ = rDep S := hdep.symm
    _ ≤ (((d - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := hle
  have : d ≤ d - 1 := Nat.cast_le.mp hEq
  omega
 let mS : Ideal S := maximalIdeal S
 have hsmul_S : mS • (⊤ : Submodule S (ModuleCat.of S S)) < ⊤ := by
  rw [lt_top_iff_ne_top, Ideal.smul_eq_mul, Ideal.mul_top]; exact (maximalIdeal.isMaximal _).ne_top
 have hext_S : ∀ i < d, Subsingleton (Abelian.Ext
    (ModuleCat.of S (Shrink.{u} (S ⧸ mS))) (ModuleCat.of S S) i) :=
  ((ModuleCat.exists_isRegular_tfae mS d (ModuleCat.of S S) hsmul_S).out 3 1).mp
   (⟨rs, hrs_len, regMax hrs, hrs⟩ :
    ∃ l : List S, l.length = d ∧ (∀ r ∈ l, r ∈ mS) ∧ IsRegular (ModuleCat.of S S) l)
 let mulX : ModuleCat.of S S ⟶ ModuleCat.of S S := ofHom (LinearMap.lsmul S S x)
 let mkI : ModuleCat.of S S ⟶ ModuleCat.of S Q := ofHom (I.mkQ)
 let SC : ShortComplex (ModuleCat.{u} S) := ShortComplex.mk mulX mkI (hom_ext (LinearMap.ext fun a =>
   eq_zero_iff_mem.mpr (mem_span_singleton.mpr ⟨a, rfl⟩)))
 have hSC : SC.ShortExact :=
  { exact := (moduleCat_exact_iff SC).mpr fun a ha => by
     obtain ⟨b, hb⟩ := mem_span_singleton.mp (eq_zero_iff_mem.mp ha)
     exact ⟨b, hb.symm⟩
    mono_f := (ModuleCat.mono_iff_injective mulX).mpr hx_reg
    epi_g := (ModuleCat.epi_iff_surjective mkI).mpr mk_surjective }
 have hext_Q : ∀ i < d - 1, Subsingleton (Abelian.Ext
    (ModuleCat.of S (Shrink.{u} (S ⧸ mS))) (ModuleCat.of S Q) i) := by
  intro i hi
  have h1 : Subsingleton (Abelian.Ext
    (ModuleCat.of S (Shrink.{u} (S ⧸ mS))) (ModuleCat.of S S) i) :=
   hext_S i (by omega)
  have h2 : Subsingleton (Abelian.Ext
    (ModuleCat.of S (Shrink.{u} (S ⧸ mS))) (ModuleCat.of S S) (i + 1)) :=
   hext_S (i + 1) (by omega)
  refine Subsingleton.intro fun e₁ e₂ => ?_
  rw [← sub_eq_zero]
  obtain ⟨e₀, he₀⟩ := Abelian.Ext.covariant_sequence_exact₃
   (ModuleCat.of S (Shrink.{u} (S ⧸ mS))) hSC (e₁ - e₂) rfl (Subsingleton.elim _ 0)
  rw [← he₀, Subsingleton.elim e₀ 0, Abelian.Ext.zero_comp]
 have hsmul_Q : mS • (⊤ : Submodule S (ModuleCat.of S Q)) < ⊤ := by
  rw [lt_top_iff_ne_top]; intro htop
  have h1 : (1 : Q) ∈ mS • (⊤ : Submodule S Q) := htop.symm ▸ trivial
  have hmem : ∀ q ∈ mS • (⊤ : Submodule S Q), q ∈ maximalIdeal Q := fun q hq =>
   Submodule.smul_induction_on hq
    (fun r hr y _ => by
     change Ideal.Quotient.mk I r * y ∈ maximalIdeal Q
     refine Ideal.mul_mem_right y _ ?_
     by_contra hnot
     obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp (IsLocalRing.notMem_maximalIdeal.mp hnot)
     obtain ⟨v₀, hv₀⟩ := mk_surjective v
     rw [← hv₀] at hv
     have hsub : 1 - r * v₀ ∈ I := Ideal.Quotient.eq.mp hv.symm
     have hrv : r * v₀ ∈ mS := Ideal.mul_mem_right v₀ _ hr
     have hI_le : I ≤ mS := (Ideal.span_le.mpr (singleton_subset_iff.mpr hx_mem))
     have h1m : (1 : S) ∈ mS := by
      have : (1 : S) = (1 - r * v₀) + r * v₀ := by ring
      rw [this]; exact add_mem (hI_le hsub) hrv
     exact (maximalIdeal.isMaximal _).ne_top
      (eq_top_of_isUnit_mem mS h1m isUnit_one))
    (fun _ _ h₁ h₂ => add_mem h₁ h₂)
  exact (maximalIdeal.isMaximal _).ne_top
   (eq_top_of_isUnit_mem _ (hmem 1 h1) isUnit_one)
 obtain ⟨ts, hts_len, _, hts_reg⟩ := ((ModuleCat.exists_isRegular_tfae mS (d - 1) (ModuleCat.of S Q) hsmul_Q).out 1 3).mp hext_Q
 have hts_Q : IsRegular Q (ts.map (Ideal.Quotient.mk I)) := by
  refine ⟨?_, ?_⟩
  · rw [RingTheory.Sequence.isWeaklyRegular_iff]
    intro j hj; rw [List.length_map] at hj
    have hj' := (RingTheory.Sequence.isWeaklyRegular_iff Q ts).mp hts_reg.1 j hj
    have heq_sub : (ofList ((ts.map (Ideal.Quotient.mk I)).take j) •
      (⊤ : Submodule Q Q)).restrictScalars S =
      ofList (ts.take j) • (⊤ : Submodule S Q) := by
     ext q; rw [Submodule.restrictScalars_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← List.map_take, ofList_map_eq, Ideal.map]
     refine ⟨fun hq => ?_, fun hq => Submodule.smul_induction_on hq
      (fun r hr y _ => by
       change Ideal.Quotient.mk I r * y ∈ _
       exact Ideal.mul_mem_right y _ (Ideal.subset_span ⟨r, hr, rfl⟩))
      (fun _ _ => add_mem)⟩
     refine span_induction ?_ ?_ ?_ ?_ hq
     · rintro _ ⟨r, hr, rfl⟩
       have hsm : r • (1 : Q) ∈ ofList (ts.take j) • (⊤ : Submodule S Q) := Submodule.smul_mem_smul hr trivial
       have h1 : r • (1 : Q) = Ideal.Quotient.mk I r := by
        change Ideal.Quotient.mk I r * 1 = _; rw [mul_one]
       rwa [h1] at hsm
     · exact Submodule.zero_mem _
     · intro _ _ _ _; exact add_mem
     · intro y z _ hz
       obtain ⟨y₀, rfl⟩ := mk_surjective y
       exact Submodule.smul_mem _ y₀ hz
    intro a b hab
    induction a using Submodule.Quotient.induction_on with
    | H a =>
     induction b using Submodule.Quotient.induction_on with
     | H b =>
      have h1 : ts[j] • (Submodule.Quotient.mk a : Q ⧸
        (ofList (ts.take j) • (⊤ : Submodule S Q))) =
        ts[j] • Submodule.Quotient.mk b := by
       refine (Submodule.Quotient.eq _).mpr ?_
       rw [← heq_sub]
       have h0 : (ts.map (Ideal.Quotient.mk I))[j] • a -
         (ts.map (Ideal.Quotient.mk I))[j] • b ∈
         ofList ((ts.map (Ideal.Quotient.mk I)).take j) • (⊤ : Submodule Q Q) :=
        (Submodule.Quotient.eq _).mp hab
       change Ideal.Quotient.mk I ts[j] * a -
        Ideal.Quotient.mk I ts[j] * b ∈ _
       simpa [List.getElem_map, smul_eq_mul] using h0
      exact (Submodule.Quotient.eq _).mpr (by
       change a - b ∈ (ofList ((ts.map (Ideal.Quotient.mk I)).take j) •
        (⊤ : Submodule Q Q)).restrictScalars S
       rw [heq_sub]; exact (Submodule.Quotient.eq _).mp (hj' h1))
  · intro htop
    apply hts_reg.top_ne_smul
    symm; rw [eq_top_iff]
    rintro q -
    have hq : q ∈ ofList (ts.map (Ideal.Quotient.mk I)) • (⊤ : Submodule Q Q) := by
     rw [← htop]; trivial
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ofList_map_eq, Ideal.map] at hq
    refine span_induction ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨r, hr, rfl⟩
      have hsm : r • (1 : Q) ∈ ofList ts • (⊤ : Submodule S Q) := Submodule.smul_mem_smul hr trivial
      have h1 : r • (1 : Q) = Ideal.Quotient.mk I r := by
       change Ideal.Quotient.mk I r * 1 = _; rw [mul_one]
      rwa [h1] at hsm
    · exact Submodule.zero_mem _
    · intro _ _ _ _; exact add_mem
    · intro y z _ hz
      obtain ⟨y₀, rfl⟩ := mk_surjective y
      exact Submodule.smul_mem _ y₀ hz
 have hdim_Q_le : ringKrullDim Q ≤ (((d - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by
  have hle1 : ringKrullDim Q + 1 ≤ ringKrullDim S := ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_iff_right.mpr
    fun a ha => hx_reg (by simpa [mul_comm] using ha))
  rw [hd] at hle1
  obtain ⟨dQ, hdQ⟩ := dimEqNat Q
  rw [hdQ] at hle1 ⊢
  have : dQ + 1 ≤ d := by
   exact_mod_cast hle1
  exact Nat.cast_le.mpr (by omega)
 have hdep_Q_ge : (((d - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ rDep Q := by
  have h := le_iSup₂ (f := fun (l : List Q) (_ : IsRegular Q l) =>
   ((l.length : ℕ∞) : WithBot ℕ∞)) (ts.map (Ideal.Quotient.mk I)) hts_Q
  rwa [List.length_map, hts_len] at h
 have hdep_Q_le : rDep Q ≤ ringKrullDim Q := rDepLe Q
 refine ⟨inferInstance, hQ_loc, ?_⟩
 exact le_antisymm hdep_Q_le (le_trans hdim_Q_le hdep_Q_ge)
theorem cmRIffL.{u} (S : Type u) [CommRing S]
    [IsNoetherianRing S] [IsLocalRing S] :
    IsCohenMacaulayRing S ↔ IsCohenMacaulayLocalRing S := by
  refine ⟨fun ⟨_, hall⟩ => ?_, fun hCM => ⟨inferInstance, fun P hP => ?_⟩⟩
  · let mS : Ideal S := maximalIdeal S
    have hloc := hall mS
    let e : AtPrime mS ≃+* S := (IsLocalization.atUnits S mS.primeCompl
        (fun s hs => IsLocalRing.notMem_maximalIdeal.mp hs)).toRingEquiv.symm
    refine ⟨inferInstance, inferInstance, ?_⟩
    rw [← RingEquiv.ringKrullDim e, ← hloc.2.2]; apply le_antisymm
    · refine iSup₂_le fun rs hrs => ?_
      have hrs' := regREq e.symm hrs
      have h := le_iSup₂ (f := fun (l : List (AtPrime mS))
          (_ : IsRegular (AtPrime mS) l) =>
        ((l.length : ℕ∞) : WithBot ℕ∞)) (rs.map e.symm) hrs'
      rwa [List.length_map] at h
    · refine iSup₂_le fun rs hrs => ?_
      have hrs' : IsRegular S (rs.map e) := regREq e hrs
      have h := le_iSup₂ (f := fun (l : List S) (_ : IsRegular S l) =>
        ((l.length : ℕ∞) : WithBot ℕ∞)) (rs.map e) hrs'
      rwa [List.length_map] at h
  · obtain ⟨k, hk⟩ := dimEqNat (AtPrime P)
    induction k generalizing S with
    | zero =>
      refine ⟨inferInstance, inferInstance, le_antisymm (rDepLe _) ?_⟩
      rw [hk]
      have hnil : IsRegular (AtPrime P) [] := ⟨⟨fun i hi => by simp at hi⟩, by
          change (⊤ : Submodule (AtPrime P) _) ≠ _; simp [ofList]⟩
      have hle0 := le_iSup₂ (f := fun (l : List (AtPrime P))
          (_ : IsRegular (AtPrime P) l) =>
        ((l.length : ℕ∞) : WithBot ℕ∞)) [] hnil
      simpa using hle0
    | succ k ih =>
      have hnot_min : P ∉ minimalPrimes S := by
        intro hmin
        have h0 : ringKrullDim (AtPrime P) = 0 := by
          refine le_antisymm ?_ ringKrullDim_nonneg_of_nontrivial
          rw [ringKrullDim, Order.krullDim, iSup_le_iff]; intro s
          suffices hs0 : s.length = 0 by simp [hs0]
          by_contra hne
          have hpos : 0 < s.length := Nat.pos_of_ne_zero hne
          have hlt : s 0 < s ⟨1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hpos)⟩ := s.step ⟨0, hpos⟩
          let q₀ := (s 0).asIdeal.comap (algebraMap S (AtPrime P))
          let q₁ := (s ⟨1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hpos)⟩).asIdeal.comap
            (algebraMap S (AtPrime P))
          have hq₀P : q₀ ≤ P := fun r hr => by
            by_contra hrP
            exact (s 0).isPrime.ne_top (eq_top_of_isUnit_mem _ hr
              (map_units (AtPrime P) (⟨r, hrP⟩ : P.primeCompl)))
          have hq₁P : q₁ ≤ P := fun r hr => by
            by_contra hrP
            exact (s ⟨1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hpos)⟩).isPrime.ne_top
              (eq_top_of_isUnit_mem _ hr
                (map_units (AtPrime P) (⟨r, hrP⟩ : P.primeCompl)))
          have hP_le_q₀ : P ≤ q₀ := hmin.2 ⟨(s 0).isPrime.comap _, bot_le⟩ hq₀P
          have hq₀_eq : q₀ = q₁ := le_antisymm
            (fun r (hr : algebraMap S _ r ∈ (s 0).asIdeal) => hlt.le hr) (le_trans hq₁P hP_le_q₀)
          apply hlt.ne
          ext z
          obtain ⟨r, u, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
          have hu : IsUnit (algebraMap S (AtPrime P) (u : S)) :=
            map_units _ u
          have hiff : ∀ J : Ideal (AtPrime P), IsLocalization.mk' (AtPrime P) r u ∈ J ↔
                algebraMap S (AtPrime P) r ∈ J := fun J =>
            ⟨fun hz => by
              have h := J.mul_mem_left (algebraMap S (AtPrime P) (u : S)) hz
              rwa [IsLocalization.mk'_spec'] at h,
             fun hr => by
              obtain ⟨v, hv⟩ := hu.exists_left_inv
              have h1 : IsLocalization.mk' (AtPrime P) r u = v * algebraMap S (AtPrime P) r := by
                apply hu.mul_left_cancel
                rw [← mul_assoc, mul_comm _ v, hv, one_mul, IsLocalization.mk'_spec']
              rw [h1]; exact J.mul_mem_left v hr⟩
          rw [hiff, hiff]; exact SetLike.ext_iff.mp hq₀_eq r
        rw [hk] at h0
        norm_cast at h0
      have hex_reg : ∃ x ∈ P, IsSMulRegular S x := by
        by_contra hall
        have hsub : (P : Set S) ⊆ ⋃ q ∈ associatedPrimes S S, (q : Set S) := by
          rw [biUnion_associatedPrimes_eq_compl_regular S S]; exact fun x hx hreg => hall ⟨x, hx, hreg⟩
        obtain ⟨q₀, hq₀⟩ := associatedPrimes.nonempty S S
        obtain ⟨q, hq_ass, hPq⟩ := (Ideal.subset_union_prime_finite (associatedPrimes.finite S S)
            (f := id) q₀ q₀ (fun _ h _ _ => h.isPrime)).mp hsub
        have hq_min := (cmMinP hCM hq_ass).2
        have hPq_eq : P = q := le_antisymm hPq (hq_min.2 ⟨hP, bot_le⟩ hPq)
        exact hnot_min (hPq_eq ▸ hq_min)
      obtain ⟨x, hxP, hx_reg⟩ := hex_reg
      have hx_max : x ∈ maximalIdeal S := IsLocalRing.le_maximalIdeal hP.ne_top hxP
      let I : Ideal S := Ideal.span ({x} : Set S)
      let Q : Type u := S ⧸ I
      have hQ_CM : IsCohenMacaulayLocalRing Q := cmQReg hCM hx_max hx_reg
      have hI_ne : I ≠ ⊤ := fun htop =>
        hP.ne_top (eq_top_iff.mpr (le_trans (le_of_eq htop.symm)
          ((Ideal.span_le.mpr (singleton_subset_iff.mpr hxP)))))
      have _ : Nontrivial Q := nontrivial_iff.mpr hI_ne
      have _ : IsLocalRing Q := hQ_CM.2.1
      let Pbar : Ideal Q := Ideal.map (Ideal.Quotient.mk I) P
      have hPbar_comap : Pbar.comap (Ideal.Quotient.mk I) = P := by
        ext r; rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective _ mk_surjective]
        refine ⟨fun ⟨a, ha, hae⟩ => ?_, fun hr => ⟨r, hr, rfl⟩⟩
        have hdiff : r - a ∈ I := Ideal.Quotient.eq.mp hae.symm
        have : r = (r - a) + a := by ring
        rw [this]; exact add_mem ((Ideal.span_le.mpr (singleton_subset_iff.mpr hxP)) hdiff) ha
      have hPbar_prime : Pbar.IsPrime := by
        refine Ideal.map_isPrime_of_surjective mk_surjective ?_
        rw [Ideal.mk_ker]; exact (Ideal.span_le.mpr (singleton_subset_iff.mpr hxP))
      let xloc : AtPrime P := algebraMap S (AtPrime P) x
      have hxloc_reg : IsSMulRegular (AtPrime P) xloc := by
        intro a b hab
        obtain ⟨ra, ua, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl a
        obtain ⟨rb, ub, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl b
        have h1 : IsLocalization.mk' (AtPrime P) (x * ra) ua = IsLocalization.mk' (AtPrime P) (x * rb) ub := by
          simpa [xloc, IsLocalization.mul_mk'_eq_mk'_of_mul] using hab
        rw [IsLocalization.mk'_eq_iff_eq] at h1 ⊢
        obtain ⟨c, hc⟩ := (eq_iff_exists P.primeCompl _).mp h1
        refine (eq_iff_exists P.primeCompl _).mpr ⟨c, ?_⟩
        exact hx_reg (by linear_combination hc)
      have hxloc_max : xloc ∈ maximalIdeal (AtPrime P) := (IsLocalization.AtPrime.to_map_mem_maximal_iff (AtPrime P) P x).mpr hxP
      let Iloc : Ideal (AtPrime P) := Ideal.span ({xloc} : Set _)
      let eLoc : AtPrime Pbar ≃+* (AtPrime P ⧸ Iloc) := by
        let toQuot : Q →+* (AtPrime P ⧸ Iloc) := Ideal.Quotient.lift I
            ((Ideal.Quotient.mk Iloc).comp (algebraMap S (AtPrime P)))
            (fun r hr => by
              obtain ⟨c, rfl⟩ := mem_span_singleton.mp hr
              simp only [RingHom.comp_apply, map_mul]; exact eq_zero_iff_mem.mpr
                (mem_span_singleton.mpr ⟨_, rfl⟩))
        have hinv : ∀ y : Pbar.primeCompl, IsUnit (toQuot y.1) := by
          rintro ⟨y, hy⟩
          obtain ⟨r, rfl⟩ := mk_surjective y
          have hrP : r ∉ P := fun hr => hy (mem_map_of_mem _ hr)
          exact (map_units (AtPrime P) (⟨r, hrP⟩ : P.primeCompl)).map
            (Ideal.Quotient.mk Iloc)
        let f1 : AtPrime Pbar →+* (AtPrime P ⧸ Iloc) := IsLocalization.lift hinv
        have hinv2 : ∀ u : P.primeCompl, IsUnit (((algebraMap Q (AtPrime Pbar)).comp (Ideal.Quotient.mk I)) u.1) :=
          fun u => by
            have hu' : Ideal.Quotient.mk I u.1 ∉ Pbar := fun h => by
              have hmem : u.1 ∈ Pbar.comap (Ideal.Quotient.mk I) := h
              rw [hPbar_comap] at hmem; exact u.2 hmem
            exact map_units (AtPrime Pbar)
              (⟨Ideal.Quotient.mk I u.1, hu'⟩ : Pbar.primeCompl)
        let fromLoc : AtPrime P →+* AtPrime Pbar := IsLocalization.lift (M := P.primeCompl) hinv2
        let f2 : (AtPrime P ⧸ Iloc) →+* AtPrime Pbar := Ideal.Quotient.lift Iloc fromLoc (fun z hz => by
            obtain ⟨c, rfl⟩ := mem_span_singleton.mp hz
            rw [map_mul]
            have hx0 : fromLoc xloc = 0 := by
              change IsLocalization.lift hinv2 (algebraMap S (AtPrime P) x) = 0
              rw [IsLocalization.lift_eq]
              have hmk0 : Ideal.Quotient.mk I x = 0 := eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
              simp [hmk0]
            rw [hx0, zero_mul])
        refine RingEquiv.ofRingHom f1 f2 ?_ ?_
        · apply Ideal.Quotient.ringHom_ext
          apply IsLocalization.ringHom_ext P.primeCompl
          ext r
          change f1 (fromLoc (algebraMap S (AtPrime P) r)) = Ideal.Quotient.mk Iloc (algebraMap S (AtPrime P) r)
          rw [IsLocalization.lift_eq]
          change f1 (algebraMap Q (AtPrime Pbar) (Ideal.Quotient.mk I r)) = _
          rw [IsLocalization.lift_eq]; rfl
        · apply IsLocalization.ringHom_ext Pbar.primeCompl
          apply Ideal.Quotient.ringHom_ext
          ext r
          change f2 (f1 (algebraMap Q (AtPrime Pbar) (Ideal.Quotient.mk I r))) = algebraMap Q (AtPrime Pbar) (Ideal.Quotient.mk I r)
          rw [IsLocalization.lift_eq]
          change fromLoc (algebraMap S (AtPrime P) r) = _
          rw [IsLocalization.lift_eq]; rfl
      have hdim_sub : ringKrullDim (AtPrime Pbar) = (k : ℕ) := by
        rw [RingEquiv.ringKrullDim eLoc]
        have hle1 : ringKrullDim (AtPrime P ⧸ Iloc) + 1 ≤
            ringKrullDim (AtPrime P) :=
          ringKrullDim_quotient_succ_le_of_nonZeroDivisor
            (mem_nonZeroDivisors_iff_right.mpr fun a ha =>
              hxloc_reg (by simpa [mul_comm] using ha))
        have hge1 : ringKrullDim (AtPrime P) ≤
            ringKrullDim (AtPrime P ⧸ Iloc) + 1 :=
          dimLeQSucc hxloc_max
        have _ : Nontrivial (AtPrime P ⧸ Iloc) := nontrivial_iff.mpr fun htop =>
            (maximalIdeal.isMaximal _).ne_top
              (eq_top_iff.mpr (le_trans (le_of_eq htop.symm)
                ((Ideal.span_le.mpr (singleton_subset_iff.mpr hxloc_max)))))
        have _ : IsLocalRing (AtPrime P ⧸ Iloc) := IsLocalRing.of_surjective' _ mk_surjective
        obtain ⟨d₀, hd₀⟩ := dimEqNat (AtPrime P ⧸ Iloc)
        rw [hk, hd₀] at hle1 hge1; rw [hd₀]
        have h1 : d₀ + 1 ≤ k + 1 := by exact_mod_cast hle1
        have h2 : k + 1 ≤ d₀ + 1 := by exact_mod_cast hge1
        exact congrArg Nat.cast (by omega : d₀ = k)
      have hloc_bar := ih Q hQ_CM Pbar hPbar_prime hdim_sub
      obtain ⟨rs_bar, hrs_bar, hlen_bar⟩ :
          ∃ l : List (AtPrime P ⧸ Iloc), IsRegular (AtPrime P ⧸ Iloc) l ∧ l.length = k := by
        have hdep_eq : rDep (AtPrime Pbar) = (k : ℕ) := hloc_bar.2.2.trans hdim_sub
        obtain ⟨l₀, hl₀, hlen₀⟩ :
            ∃ l₀ : List (AtPrime Pbar), IsRegular (AtPrime Pbar) l₀ ∧ l₀.length = k := by
          cases k with
          | zero =>
            exact ⟨[], ⟨⟨fun i hi => by simp at hi⟩, by simp [ofList]⟩, rfl⟩
          | succ k' =>
            by_contra hall
            have hle : rDep (AtPrime Pbar) ≤ (k' : ℕ) := by
              refine iSup₂_le fun l hl => ?_
              have h1 : ((l.length : ℕ∞) : WithBot ℕ∞) ≤ ((k' + 1 : ℕ) : ℕ) := hdep_eq ▸ le_iSup₂ (f := fun (l' : List (AtPrime Pbar))
                    (_ : IsRegular (AtPrime Pbar) l') =>
                  ((l'.length : ℕ∞) : WithBot ℕ∞)) l hl
              have h2 : l.length ≤ k' + 1 := Nat.cast_le.mp h1
              have h3 : l.length ≠ k' + 1 := fun he => hall ⟨l, hl, he⟩
              exact Nat.cast_le.mpr (by omega)
            rw [hdep_eq] at hle
            have : k' + 1 ≤ k' := Nat.cast_le.mp hle
            omega
        exact ⟨l₀.map eLoc, regREq eLoc hl₀, by rw [List.length_map, hlen₀]⟩
      choose liftFn hliftFn using fun q : AtPrime P ⧸ Iloc =>
        mk_surjective q
      let rs_lift : List (AtPrime P) := rs_bar.map liftFn
      have hmap_lift : rs_lift.map (Ideal.Quotient.mk Iloc) = rs_bar := by
        simp [rs_lift, List.map_map, Function.comp_def, hliftFn]
      have hfull : IsRegular (AtPrime P) (xloc :: rs_lift) := by
        rw [regCQ]; exact ⟨hxloc_reg, hmap_lift.symm ▸ hrs_bar⟩
      refine ⟨inferInstance, inferInstance, le_antisymm (rDepLe _) ?_⟩
      rw [hk]
      have h := le_iSup₂ (f := fun (l : List (AtPrime P))
          (_ : IsRegular (AtPrime P) l) =>
        ((l.length : ℕ∞) : WithBot ℕ∞)) (xloc :: rs_lift) hfull
      simpa [rs_lift, hlen_bar] using h
theorem cmOfRegQuot0.{u} (S : Type u) [CommRing S]
  [IsNoetherianRing S] [IsLocalRing S] (rs : List S)
  (hrs : IsRegular S rs)
  (hdim0 : ringKrullDim (S ⧸ ofList rs) = 0) :
  ringKrullDim S = rs.length ∧ IsCohenMacaulayLocalRing S ∧ IsCohenMacaulayRing S := by
 have hdim_aux : ∀ (m : ℕ) (T : Type u) [CommRing T] [IsNoetherianRing T] [IsLocalRing T]
   (l : List T), l.length = m → IsRegular T l →
   ringKrullDim (T ⧸ ofList l) = 0 → ringKrullDim T ≤ m := by
  intro m
  induction m with
  | zero =>
   intro T _ _ _ l hlm _ hd0; rw [List.eq_nil_of_length_eq_zero hlm] at hd0
   have hbot : ofList ([] : List T) = ⊥ := by simp [ofList]
   rw [hbot, RingEquiv.ringKrullDim (RingEquiv.quotientBot T)] at hd0; simp [hd0]
  | succ m ihm =>
   intro T _ _ _ l hlm hrl hd0
   cases l with
   | nil => simp at hlm
   | cons x tail =>
    have htm : tail.length = m := Nat.succ.inj hlm
    have hx_max : x ∈ maximalIdeal T := regMax hrl x List.mem_cons_self
    obtain ⟨_, htail⟩ := (regCQ x tail).mp hrl
    let I : Ideal T := Ideal.span ({x} : Set T)
    let Q : Type u := T ⧸ I
    have hI_ne : I ≠ ⊤ := fun htop =>
     (maximalIdeal.isMaximal T).ne_top
      (eq_top_iff.mpr (le_trans (le_of_eq htop.symm)
       (Ideal.span_le.mpr (singleton_subset_iff.mpr hx_max))))
    have _ : Nontrivial Q := nontrivial_iff.mpr hI_ne
    have _ : IsLocalRing Q := IsLocalRing.of_surjective' _ mk_surjective
    have hQ_dim0 : ringKrullDim (Q ⧸ ofList (tail.map (Ideal.Quotient.mk I))) = 0 := by
     have heq_id : ofList (tail.map (Ideal.Quotient.mk I)) = Ideal.map (Ideal.Quotient.mk I) (ofList tail) := by
      exact ofList_map_eq _ _
     have hsup : I ⊔ ofList tail = ofList (x :: tail) := by
      have hset : {r : T | r ∈ x :: tail} = {x} ∪ {r : T | r ∈ tail} := by ext r; simp
      rw [ofList, ofList, hset, Ideal.span_union]
     let e : (Q ⧸ ofList (tail.map (Ideal.Quotient.mk I))) ≃+* (T ⧸ ofList (x :: tail)) := (quotEquivOfEq heq_id).trans
       ((DoubleQuot.quotQuotEquivQuotSup I (ofList tail)).trans
        (quotEquivOfEq hsup))
     rw [RingEquiv.ringKrullDim e, hd0]
    have hih := ihm Q (tail.map (Ideal.Quotient.mk I)) (by rw [List.length_map, htm])
     htail hQ_dim0
    have hstep : ringKrullDim T ≤ ringKrullDim Q + 1 := dimLeQSucc hx_max
    simp only [Nat.cast_add, Nat.cast_one]; exact le_trans hstep (add_le_add_left hih 1)
 have hdim_le : ringKrullDim S ≤ rs.length := hdim_aux rs.length S rs rfl hrs hdim0
 have hdep_ge : ((rs.length : ℕ∞) : WithBot ℕ∞) ≤ rDep S := le_iSup₂ (f := fun (l : List S) (_ : IsRegular S l) =>
   ((l.length : ℕ∞) : WithBot ℕ∞)) rs hrs
 have hdep_le : rDep S ≤ ringKrullDim S := rDepLe S
 have hdE : ringKrullDim S = rs.length := le_antisymm hdim_le (le_trans hdep_ge hdep_le)
 have hCML : IsCohenMacaulayLocalRing S := ⟨inferInstance, inferInstance, le_antisymm hdep_le (hdE ▸ hdep_ge)⟩
 exact ⟨hdE, hCML, (cmRIffL S).mpr hCML⟩
end Sec1
section Sec2A
def iTors {R : Type*} [CommRing R] (I : Ideal R) (M : Type*) [AddCommGroup M]
  [Module R M] : Submodule R M where
 carrier := {x : M | ∃ t : ℕ, ∀ r ∈ I ^ t, r • x = 0}
 zero_mem' := ⟨0, fun _ _ => smul_zero _⟩
 add_mem' := fun {_ _} ⟨tx, hx⟩ ⟨ty, hy⟩ =>
  ⟨max tx ty, fun r hr =>
   (smul_add r _ _).trans
    ((congrArg₂ (· + ·) (hx r (Ideal.pow_le_pow_right (le_max_left tx ty) hr))
     (hy r (Ideal.pow_le_pow_right (le_max_right tx ty) hr))).trans (add_zero 0))⟩
 smul_mem' := fun c {_} ⟨t, hx⟩ =>
  ⟨t, fun r hr =>
   (smul_comm r c _).trans ((congrArg (c • ·) (hx r hr)).trans (smul_zero c))⟩
def torsFun {R : Type} [CommRing R] (I : Ideal R) :
  ModuleCat.{0} R ⥤ ModuleCat.{0} R where
 obj M := ModuleCat.of R (iTors I M)
 map f := ofHom
  { toFun := fun x => ⟨f.hom x.1, let ⟨t, ht⟩ := x.2; ⟨t, fun r hr => by
     rw [← map_smul, ht r hr, map_zero]⟩⟩
    map_add' := fun x y => Subtype.ext (map_add f.hom x.1 y.1)
    map_smul' := fun r x => Subtype.ext (map_smul f.hom r x.1) }
 map_id _ := by ext x; rfl
 map_comp _ _ := by ext x; rfl
instance instAdditiveIdealTorsionFunctor {R : Type} [CommRing R] (I : Ideal R) :
  (torsFun I).Additive where
 map_add := by intros; ext x; rfl
theorem torsInj {R : Type} [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (E : Type) [AddCommGroup E] [Module R E] [Module.Injective R E] :
  Module.Injective R (iTors I E) := by
 refine Module.Baer.injective fun J g => ?_
 obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
 have hmemS : ∀ s ∈ S, s ∈ J := fun s hs => hS ▸ subset_span hs
 choose tk htk using fun s : S => (g ⟨s.1, hmemS s.1 s.2⟩).2
 let k : ℕ := S.attach.sup tk
 have hkJ : ∀ a : J, ∀ r ∈ I ^ k, r • (g a).1 = 0 := by
  rintro ⟨a, ha⟩
  rw [← hS] at ha
  refine span_induction
   (p := fun a ha => ∀ r ∈ I ^ k, r • (g ⟨a, hS ▸ ha⟩).1 = 0) ?_ ?_ ?_ ?_ ha
  · intro s hs r hr
    exact htk ⟨s, hs⟩ r
     (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_attach S ⟨s, hs⟩)) hr)
  · intro r _
    have h0 : (⟨0, hS ▸ Submodule.zero_mem _⟩ : J) = 0 := rfl
    rw [h0, map_zero, Submodule.coe_zero, smul_zero]
  · intro x y hx hy ihx ihy r hr
    have hadd : (⟨x + y, hS ▸ Submodule.add_mem _ hx hy⟩ : J) = ⟨x, hS ▸ hx⟩ + ⟨y, hS ▸ hy⟩ := rfl
    rw [hadd, map_add, Submodule.coe_add, smul_add, ihx r hr, ihy r hr, add_zero]
  · intro c x hx ih r hr
    have hsm : (⟨c • x, hS ▸ Submodule.smul_mem _ c hx⟩ : J) = c • ⟨x, hS ▸ hx⟩ := rfl
    rw [hsm, map_smul, Submodule.coe_smul_of_tower, smul_comm, ih r hr, smul_zero]
 obtain ⟨n₀, hn₀⟩ := Ideal.exists_pow_inf_eq_pow_smul I J
 let N : ℕ := n₀ + k
 let g₁ : J →ₗ[R] E := (iTors I E).subtype.comp g
 have hvan : ∀ a : R, (ha : a ∈ J) → a ∈ I ^ N → g₁ ⟨a, ha⟩ = 0 := by
  intro a ha haN
  have hmem : a ∈ I ^ k • J := by
   have h1 : a ∈ I ^ (k + n₀) • (⊤ : Submodule R R) ⊓ J := ⟨by rw [Ideal.smul_eq_mul, Ideal.mul_top, add_comm]; exact haN, ha⟩
   rw [hn₀ (k + n₀) (Nat.le_add_left n₀ k), Nat.add_sub_cancel] at h1; exact Submodule.smul_mono le_rfl inf_le_right h1
  have hsub : I ^ k • J ≤ (ker g₁).map J.subtype := by
   rw [Submodule.smul_le]; intro r hr b hb
   refine ⟨r • ⟨b, hb⟩, ?_, rfl⟩
   change g₁ (r • ⟨b, hb⟩) = 0; rw [map_smul]; exact hkJ ⟨b, hb⟩ r hr
  obtain ⟨⟨b, hb⟩, hker, hba⟩ := hsub hmem
  have heq : (⟨a, ha⟩ : J) = ⟨b, hb⟩ := Subtype.ext hba.symm
  rw [heq]; exact hker
 let K : Ideal R := J ⊔ I ^ N
 let hK : K →ₗ[R] E :=
  { toFun := fun z =>
     g₁ ⟨(mem_sup.mp z.2).choose, (mem_sup.mp z.2).choose_spec.1⟩
    map_add' := fun z₁ z₂ => by
     have p₁ := (mem_sup.mp z₁.2).choose_spec
     have p₂ := (mem_sup.mp z₂.2).choose_spec
     have p₃ := (mem_sup.mp (z₁ + z₂).2).choose_spec
     set a₁ := (mem_sup.mp z₁.2).choose
     set a₂ := (mem_sup.mp z₂.2).choose
     set a₃ := (mem_sup.mp (z₁ + z₂).2).choose
     obtain ⟨b₁, hb₁, he₁⟩ := p₁.2
     obtain ⟨b₂, hb₂, he₂⟩ := p₂.2
     obtain ⟨b₃, hb₃, he₃⟩ := p₃.2
     have hdJ : a₃ - (a₁ + a₂) ∈ J := J.sub_mem p₃.1 (J.add_mem p₁.1 p₂.1)
     have hdI : a₃ - (a₁ + a₂) ∈ I ^ N := by
      have heq : a₃ - (a₁ + a₂) = b₁ + b₂ - b₃ := by
       have hz12 : (z₁ + z₂ : K).1 = z₁.1 + z₂.1 := rfl
       calc
        a₃ - (a₁ + a₂) = (a₃ + b₃) - ((a₁ + b₁) + (a₂ + b₂)) + (b₁ + b₂ - b₃) := by ring
        _ = (z₁ + z₂ : K).1 - (z₁.1 + z₂.1) + (b₁ + b₂ - b₃) := by rw [he₃, he₁, he₂]
        _ = b₁ + b₂ - b₃ := by rw [hz12, sub_self, zero_add]
      rw [heq]; exact (I ^ N).sub_mem ((I ^ N).add_mem hb₁ hb₂) hb₃
     have h0 := hvan _ hdJ hdI
     have hsub : (⟨a₃ - (a₁ + a₂), hdJ⟩ : J) = ⟨a₃, p₃.1⟩ - (⟨a₁, p₁.1⟩ + ⟨a₂, p₂.1⟩) := rfl
     rwa [hsub, map_sub, map_add, sub_eq_zero] at h0
    map_smul' := fun r z => by
     have p₁ := (mem_sup.mp z.2).choose_spec
     have p₂ := (mem_sup.mp (r • z).2).choose_spec
     set a₁ := (mem_sup.mp z.2).choose
     set a₂ := (mem_sup.mp (r • z).2).choose
     obtain ⟨b₁, hb₁, he₁⟩ := p₁.2
     obtain ⟨b₂, hb₂, he₂⟩ := p₂.2
     have hdJ : a₂ - r * a₁ ∈ J := J.sub_mem p₂.1 (J.mul_mem_left r p₁.1)
     have hdI : a₂ - r * a₁ ∈ I ^ N := by
      have heq : a₂ - r * a₁ = r * b₁ - b₂ := by
       have : (r • z : K).1 = r * z.1 := rfl
       calc
        a₂ - r * a₁ = (a₂ + b₂) - r * (a₁ + b₁) + (r * b₁ - b₂) := by ring
        _ = (r • z : K).1 - r * z.1 + (r * b₁ - b₂) := by rw [he₂, he₁]
        _ = r * b₁ - b₂ := by rw [this, sub_self, zero_add]
      rw [heq]; exact (I ^ N).sub_mem ((I ^ N).mul_mem_left r hb₁) hb₂
     have h0 := hvan _ hdJ hdI
     have hsub : (⟨a₂ - r * a₁, hdJ⟩ : J) = ⟨a₂, p₂.1⟩ - r • ⟨a₁, p₁.1⟩ := rfl
     rwa [hsub, map_sub, map_smul, sub_eq_zero] at h0 }
 obtain ⟨ψK, hψK⟩ := Module.Injective.out K.subtype Subtype.val_injective hK
 let e : E := ψK 1
 have he : ∀ y (hy : y ∈ K), y • e = hK ⟨y, hy⟩ := fun y hy => by
  have h := hψK ⟨y, hy⟩
  change ψK y = hK ⟨y, hy⟩ at h
  rw [← h, ← map_smul, smul_eq_mul, mul_one]
 have he_tors : e ∈ iTors I E := ⟨N, fun r hr => by
  have hrK : r ∈ K := Submodule.mem_sup_right hr
  have h1 := he r hrK
  have hp := (mem_sup.mp hrK).choose_spec
  set a := (mem_sup.mp hrK).choose
  obtain ⟨b, hb, hab⟩ := hp.2
  have haI : a ∈ I ^ N := (eq_sub_of_add_eq hab).symm ▸ (I ^ N).sub_mem hr hb
  exact h1.trans (hvan a hp.1 haI)⟩
 refine ⟨toSpanSingleton R _ ⟨e, he_tors⟩, fun x hx => Subtype.ext ?_⟩
 change x • e = g₁ ⟨x, hx⟩
 have hxK : x ∈ K := Submodule.mem_sup_left hx
 rw [he x hxK]
 have hp := (mem_sup.mp hxK).choose_spec
 set a := (mem_sup.mp hxK).choose
 obtain ⟨b, hb, hab⟩ := hp.2
 have hdJ : a - x ∈ J := J.sub_mem hp.1 hx
 have hdI : a - x ∈ I ^ N := by
  have : a - x = -b := by
   calc
    a - x = (a + b) - x - b := by ring
    _ = -b := by rw [hab, sub_self, zero_sub]
  rw [this]; exact (I ^ N).neg_mem hb
 have h0 := hvan _ hdJ hdI
 have hsub : (⟨a - x, hdJ⟩ : J) = ⟨a, hp.1⟩ - ⟨x, hx⟩ := rfl
 rwa [hsub, map_sub, sub_eq_zero] at h0
theorem idealTorsion_loc_surjective {R : Type} [CommRing R] [IsNoetherianRing R]
  (I : Ideal R) (s : R) (E : Type) [AddCommGroup E] [Module R E] [Module.Injective R E] :
  ∀ z ∈ iTors I (LocalizedModule (powers s) E), ∃ e ∈ iTors I E, LocalizedModule.mk e (1 : powers s) = z := by
 have _ : Module.Injective R (iTors I E) := torsInj I E
 let annPow : ℕ →o Ideal R :=
  { toFun := fun n =>
     { carrier := {r : R | r * s ^ n = 0}
       zero_mem' := zero_mul _
       add_mem' := fun {a b} (ha : a * s ^ n = 0) (hb : b * s ^ n = 0) => by
        change (a + b) * s ^ n = 0; rw [add_mul, ha, hb, add_zero]
       smul_mem' := fun c {r} (hr : r * s ^ n = 0) => by
        change (c * r) * s ^ n = 0; rw [mul_assoc, hr, mul_zero] }
    monotone' := fun m n hmn r (hr : r * s ^ m = 0) => by
     change r * s ^ n = 0
     rw [← Nat.add_sub_of_le hmn, pow_add, ← mul_assoc, hr, zero_mul] }
 obtain ⟨n₀, hn₀⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance annPow
 intro z hz
 induction z using induction_on with
 | h y p =>
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, (⟨s ^ m, ⟨m, rfl⟩⟩ : powers s) = p := by
   obtain ⟨m, hm⟩ := p.2; exact ⟨m, Subtype.ext hm⟩
  obtain ⟨t, ht⟩ := hz
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (I ^ t) : (I ^ t).FG)
  have hkillG : ∀ a ∈ G, ∃ k : ℕ, (s ^ k * a) • y = 0 := fun a ha => by
   have h0 : a • LocalizedModule.mk y (⟨s ^ m, ⟨m, rfl⟩⟩ : powers s) = 0 := ht a (hG ▸ subset_span ha)
   rw [smul'_mk, ← zero_mk (1 : powers s), mk_eq] at h0
   obtain ⟨⟨_, ⟨k, rfl⟩⟩, hk⟩ := h0
   exact ⟨k, by simpa [smul_def, smul_smul] using hk⟩
  choose kg hkg using fun a : G => hkillG a.1 a.2
  let K : ℕ := max n₀ (G.attach.sup kg)
  have hstab : ∀ u : R, u * s ^ (K + m) = 0 → u * s ^ K = 0 := fun u hu => by
   have h1 : annPow n₀ = annPow K := hn₀ K (le_max_left _ _)
   have h2 : annPow n₀ = annPow (K + m) := hn₀ (K + m) (le_trans (le_max_left _ _) (Nat.le_add_right K m))
   exact (h1 ▸ h2.symm ▸ (hu : u ∈ annPow (K + m)) : u ∈ annPow K)
  have hsy_tors : (s ^ K) • y ∈ iTors I E := ⟨t, fun r hr => by
   rw [← hG] at hr
   refine span_induction ?_ ?_ ?_ ?_ hr
   · intro a ha
     have hle : kg ⟨a, ha⟩ ≤ K := le_trans (Finset.le_sup (Finset.mem_attach G ⟨a, ha⟩)) (le_max_right _ _)
     rw [smul_smul]
     have hmul : a * s ^ K = s ^ (K - kg ⟨a, ha⟩) * (s ^ kg ⟨a, ha⟩ * a) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle, mul_comm a]
     rw [hmul, mul_smul, hkg ⟨a, ha⟩, smul_zero]
   · simp
   · intro u v _ _ ihu ihv; rw [add_smul, ihu, ihv, add_zero]
   · intro c u _ ihu; rw [smul_eq_mul, mul_smul, ihu, smul_zero]⟩
  let J : Ideal R := Ideal.span ({s ^ (K + m)} : Set R)
  let φ : J →ₗ[R] iTors I E :=
   { toFun := fun x => (mem_span_singleton.mp x.2).choose • ⟨(s ^ K) • y, hsy_tors⟩
     map_add' := fun x₁ x₂ => by
      set c₁ := (mem_span_singleton.mp x₁.2).choose
      set c₂ := (mem_span_singleton.mp x₂.2).choose
      set c₃ := (mem_span_singleton.mp (x₁ + x₂).2).choose
      have h₁ : x₁.1 = s ^ (K + m) * c₁ := (mem_span_singleton.mp x₁.2).choose_spec
      have h₂ : x₂.1 = s ^ (K + m) * c₂ := (mem_span_singleton.mp x₂.2).choose_spec
      have h₃ : (x₁ + x₂).1 = s ^ (K + m) * c₃ := (mem_span_singleton.mp (x₁ + x₂).2).choose_spec
      have hk0 : (c₃ - (c₁ + c₂)) * s ^ K = 0 := hstab _ (by
       have hx12 : (x₁ + x₂ : J).1 = x₁.1 + x₂.1 := rfl
       calc
        (c₃ - (c₁ + c₂)) * s ^ (K + m)
         = s ^ (K + m) * c₃ - (s ^ (K + m) * c₁ + s ^ (K + m) * c₂) := by ring
        _ = (x₁ + x₂ : J).1 - (x₁.1 + x₂.1) := by rw [← h₃, ← h₁, ← h₂]
        _ = 0 := by rw [hx12, sub_self])
      apply Subtype.ext
      change c₃ • (s ^ K) • y = c₁ • (s ^ K) • y + c₂ • (s ^ K) • y
      rw [← sub_eq_zero, ← add_smul, ← sub_smul, smul_smul, hk0, zero_smul]
     map_smul' := fun r x => by
      set c₁ := (mem_span_singleton.mp x.2).choose
      set c₂ := (mem_span_singleton.mp (r • x).2).choose
      have h₁ : x.1 = s ^ (K + m) * c₁ := (mem_span_singleton.mp x.2).choose_spec
      have h₂ : (r • x).1 = s ^ (K + m) * c₂ := (mem_span_singleton.mp (r • x).2).choose_spec
      have hk0 : (c₂ - r * c₁) * s ^ K = 0 := hstab _ (by
       have : (r • x : J).1 = r * x.1 := rfl
       calc
        (c₂ - r * c₁) * s ^ (K + m)
         = s ^ (K + m) * c₂ - r * (s ^ (K + m) * c₁) := by ring
        _ = (r • x : J).1 - r * x.1 := by rw [← h₂, ← h₁]
        _ = 0 := by rw [this, sub_self])
      apply Subtype.ext
      change c₂ • (s ^ K) • y = r • c₁ • (s ^ K) • y
      rw [← sub_eq_zero, smul_smul r c₁, ← sub_smul, smul_smul, hk0, zero_smul] }
  obtain ⟨ψJ, hψJ⟩ := Module.Injective.out J.subtype Subtype.val_injective φ
  let e : iTors I E := ψJ 1
  have he : ∀ x (hx : x ∈ J), x • e = φ ⟨x, hx⟩ := fun x hx => by
   have h := hψJ ⟨x, hx⟩
   change ψJ x = φ ⟨x, hx⟩ at h
   rw [← h, ← map_smul, smul_eq_mul, mul_one]
  refine ⟨e.1, e.2, ?_⟩
  have hmem : s ^ (K + m) ∈ J := Ideal.subset_span rfl
  have heq := congrArg Subtype.val (he (s ^ (K + m)) hmem)
  set c := (mem_span_singleton.mp hmem).choose
  have hc : s ^ (K + m) = s ^ (K + m) * c := (mem_span_singleton.mp hmem).choose_spec
  have hk0 : (c - 1) * s ^ K = 0 := hstab _ (by
   calc
    (c - 1) * s ^ (K + m) = s ^ (K + m) * c - s ^ (K + m) := by ring
    _ = 0 := by rw [← hc, sub_self])
  have hcy : c • (s ^ K) • y = (s ^ K) • y := by
   have h1 : (c - 1) • (s ^ K) • y = 0 := by rw [smul_smul, hk0, zero_smul]
   rwa [sub_smul, one_smul, sub_eq_zero] at h1
  change (s ^ (K + m)) • e.1 = c • (s ^ K) • y at heq
  rw [hcy] at heq
  refine mk_eq.mpr ⟨⟨s ^ K, ⟨K, rfl⟩⟩, ?_⟩
  simp only [smul_def, one_smul]; rw [smul_smul, ← pow_add, heq]
theorem homUnopNat {R : Type} [CommRing R]
  {A B : ChainComplex (ModuleCat.{0} R)ᵒᵖ ℕ} (ψ : A ⟶ B) (n : ℕ) :
  Quiver.Hom.unop (homologyMap ψ n) ≫ (A.homologyUnop n).inv = (B.homologyUnop n).inv ≫ homologyMap
    ((HomologicalComplex.unopFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ)).map ψ.op) n := by
 let φ := (HomologicalComplex.unopFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ)).map ψ.op
 have h : (B.homologyUnop n).hom ≫ Quiver.Hom.unop (homologyMap ψ n) = homologyMap φ n ≫ (A.homologyUnop n).hom := congrArg Quiver.Hom.unop (HomologicalComplex.homologyOp_hom_naturality φ n)
 apply (cancel_epi (B.homologyUnop n).hom).mp
 erw [← assoc, h, assoc, hom_inv_id, comp_id, hom_inv_id_assoc]
def lyCMap {R : Type} [CommRing R]
  {X : ModuleCat.{0} R} (P : ProjectiveResolution X)
  {M N : ModuleCat.{0} R} (f : M ⟶ N) :
  P.complex.linearYonedaObj R M ⟶ P.complex.linearYonedaObj R N :=
 (HomologicalComplex.unopFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ)).map
  ((NatTrans.mapHomologicalComplex
   (((linearYoneda R (ModuleCat.{0} R)).map f).rightOp)
   (ComplexShape.down ℕ)).app P.complex).op
theorem isoExtMapR {R : Type} [CommRing R]
  {X : ModuleCat.{0} R} (P : ProjectiveResolution X)
  {M N : ModuleCat.{0} R} (f : M ⟶ N) (i : ℕ) :
  (((Ext R (ModuleCat.{0} R) i).obj (op X)).map f) ≫ (P.isoExt i N).hom = (P.isoExt i M).hom ≫ homologyMap (lyCMap P f) i := by
 let α := (((linearYoneda R (ModuleCat.{0} R)).map f).rightOp)
 have hup := congrArg Quiver.Hom.unop
  (ProjectiveResolution.leftDerived_app_eq α P i)
 have h1 : (((Ext R (ModuleCat.{0} R) i).obj (op X)).map f) = Quiver.Hom.unop ((NatTrans.leftDerived α i).app X) := rfl
 rw [h1, hup]
 let FN := ((linearYoneda R (ModuleCat.{0} R)).obj N).rightOp
 let FM := ((linearYoneda R (ModuleCat.{0} R)).obj M).rightOp
 have hN : (P.isoExt i N).hom = (P.isoLeftDerivedObj FN i).inv.unop ≫ (homologyUnop _ i).inv := rfl
 have hM : (P.isoExt i M).hom = (P.isoLeftDerivedObj FM i).inv.unop ≫ (homologyUnop _ i).inv := rfl
 rw [hN, hM]
 have aux {C : Type 1} [Category.{0} C] {W₁ W₂ W₃ W₄ W₅ : C}
   (u : W₁ ⟶ W₂) (m : W₂ ⟶ W₃) (h : W₃ ⟶ W₄) (v : W₄ ⟶ W₃) (w : W₃ ⟶ W₅)
   (q : W₁ ⟶ W₅) (r : W₂ ⟶ W₅) (hv : h ≫ v = 𝟙 W₃) (hm : m ≫ w = r) (hq : u ≫ r = q) :
   ((u ≫ m) ≫ h) ≫ (v ≫ w) = q := by
  simp [Category.assoc, ← Category.assoc h, hv, hm, hq]
 exact aux (P.isoLeftDerivedObj FM i).inv.unop
  (Quiver.Hom.unop (homologyMap
   ((NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex) i))
  (P.isoLeftDerivedObj FN i).hom.unop (P.isoLeftDerivedObj FN i).inv.unop
  (homologyUnop _ i).inv _ _
  (congrArg Quiver.Hom.unop (P.isoLeftDerivedObj FN i).inv_hom_id)
  (homUnopNat _ i) (Category.assoc _ _ _).symm
def lySC {R : Type} [CommRing R]
  {X : ModuleCat.{0} R} (P : ProjectiveResolution X)
  (S : ShortComplex (ModuleCat.{0} R)) :
  ShortComplex (CochainComplex (ModuleCat.{0} R) ℕ) :=
 ShortComplex.mk (lyCMap P S.f) (lyCMap P S.g) (by
  apply HomologicalComplex.Hom.ext; funext n
  apply hom_ext; apply LinearMap.ext; intro (g : P.complex.X n ⟶ S.X₁)
  change (g ≫ S.f) ≫ S.g = 0
  rw [assoc, S.zero, comp_zero])
theorem lySCEx {R : Type} [CommRing R]
  {X : ModuleCat.{0} R} (P : ProjectiveResolution X)
  {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) :
  (lySC P S).ShortExact := by
 rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]; intro n
 have _ : Projective (P.complex.X n) := P.projective n
 have hmono : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
 have hex := (moduleCat_exact_iff S).mp hS.exact
 refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
 · rw [moduleCat_exact_iff]
   intro φ hφ
   let φ' : P.complex.X n ⟶ S.X₂ := φ
   have hcomp : φ' ≫ S.g = 0 := hφ
   have h0 : ∀ x, S.g.hom (φ'.hom x) = 0 := fun x =>
    congrArg (fun k : P.complex.X n ⟶ S.X₃ => k.hom x) hcomp
   have hsp : ∀ x, S.f.hom (hex (φ'.hom x) (h0 x)).choose = φ'.hom x := fun x =>
    (hex (φ'.hom x) (h0 x)).choose_spec
   let cfn : P.complex.X n → S.X₁ := fun x => (hex (φ'.hom x) (h0 x)).choose
   have hcf : ∀ x, S.f.hom (cfn x) = φ'.hom x := hsp
   let ξ : P.complex.X n ⟶ S.X₁ := ofHom
    { toFun := cfn
      map_add' := fun x y => hmono (by rw [map_add, hcf, hcf, hcf, map_add])
      map_smul' := fun r x => hmono (by rw [RingHom.id_apply, map_smul, hcf, hcf, map_smul]) }
   refine ⟨(ξ : (lySC P S).X₁.X n), ?_⟩
   exact hom_ext (LinearMap.ext hcf)
 · rw [ModuleCat.mono_iff_injective]
   intro φ₁ φ₂ h
   have h' : (φ₁ : P.complex.X n ⟶ S.X₁) ≫ S.f = (φ₂ : P.complex.X n ⟶ S.X₁) ≫ S.f := h
   exact hom_ext (LinearMap.ext fun x =>
    hmono (congrArg (fun k : P.complex.X n ⟶ S.X₂ => k.hom x) h'))
 · rw [ModuleCat.epi_iff_surjective]
   intro ψ
   have _ : Epi S.g := hS.epi_g
   let ψ' : P.complex.X n ⟶ S.X₃ := ψ
   let ξ : P.complex.X n ⟶ S.X₂ := Projective.factorThru ψ' S.g
   exact ⟨(ξ : (lySC P S).X₂.X n), Projective.factorThru_comp ψ' S.g⟩
def cExtD {R : Type} [CommRing R]
  (X : ModuleCat.{0} R) {S : ShortComplex (ModuleCat.{0} R)}
  (hS : S.ShortExact) (i : ℕ) :
  (((Ext R (ModuleCat.{0} R) i).obj (op X)).obj S.X₃) ⟶
   (((Ext R (ModuleCat.{0} R) (i + 1)).obj (op X)).obj S.X₁) :=
 let P := CategoryTheory.projectiveResolution X
 (P.isoExt i S.X₃).hom ≫
  (lySCEx P hS).δ i (i + 1) rfl ≫
   (P.isoExt (i + 1) S.X₁).inv
theorem cExtDN {R : Type} [CommRing R]
  {X Y : ModuleCat.{0} R} (α : X ⟶ Y)
  {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) (i : ℕ) :
  (((Ext R (ModuleCat.{0} R) i).map α.op).app S.X₃) ≫ cExtD X hS i = cExtD Y hS i ≫ (((Ext R (ModuleCat.{0} R) (i + 1)).map α.op).app S.X₁) := by
 let PX := CategoryTheory.projectiveResolution X
 let PY := CategoryTheory.projectiveResolution Y
 let lfA : PX.complex ⟶ PY.complex := ProjectiveResolution.lift α PX PY
 have hcomm0 : lfA.f 0 ≫ PY.π.f 0 = PX.π.f 0 ≫ α := ProjectiveResolution.lift_commutes_zero α PX PY
 let mpL (M : ModuleCat.{0} R) :
   PY.complex.linearYonedaObj R M ⟶ PX.complex.linearYonedaObj R M :=
  (HomologicalComplex.unopFunctor (ModuleCat.{0} R) (ComplexShape.down ℕ)).map
   ((((linearYoneda R (ModuleCat.{0} R)).obj M).rightOp.mapHomologicalComplex
    (ComplexShape.down ℕ)).map lfA).op
 have hmN : ∀ (M : ModuleCat.{0} R) (n : ℕ), (((Ext R (ModuleCat.{0} R) n).map α.op).app M) ≫ (PX.isoExt n M).hom = (PY.isoExt n M).hom ≫ homologyMap (mpL M) n := by
  intro M n
  let FM := ((linearYoneda R (ModuleCat.{0} R)).obj M).rightOp
  have hup := congrArg Quiver.Hom.unop
   (ProjectiveResolution.isoLeftDerivedObj_inv_naturality
    α PX PY lfA hcomm0 FM n)
  have hPX : (PX.isoExt n M).hom = (PX.isoLeftDerivedObj FM n).inv.unop ≫
    (homologyUnop _ n).inv := rfl
  have hPY : (PY.isoExt n M).hom = (PY.isoLeftDerivedObj FM n).inv.unop ≫
    (homologyUnop _ n).inv := rfl
  have hL : (((Ext R (ModuleCat.{0} R) n).map α.op).app M) ≫ (PX.isoExt n M).hom = Quiver.Hom.unop ((PX.isoLeftDerivedObj FM n).inv ≫ (FM.leftDerived n).map α) ≫
     (homologyUnop _ n).inv :=
   (assoc _ _ _).symm
  have hR : Quiver.Hom.unop (homologyMap
    (((FM.mapHomologicalComplex (ComplexShape.down ℕ)).map lfA)) n ≫
     (PY.isoLeftDerivedObj FM n).inv) ≫ (homologyUnop _ n).inv =
    (PY.isoLeftDerivedObj FM n).inv.unop ≫
     (Quiver.Hom.unop (homologyMap
      (((FM.mapHomologicalComplex (ComplexShape.down ℕ)).map lfA)) n) ≫
      (homologyUnop _ n).inv) := assoc _ _ _
  rw [hL, hup, hPY]; exact hR.trans
   (congrArg ((PY.isoLeftDerivedObj FM n).inv.unop ≫ ·) (homUnopNat _ n) |>.trans
    (assoc _ _ _).symm)
 let Φ : lySC PY S ⟶ lySC PX S :=
  { τ₁ := mpL S.X₁
    τ₂ := mpL S.X₂
    τ₃ := mpL S.X₃
    comm₁₂ := by
     apply HomologicalComplex.Hom.ext; funext n
     apply hom_ext; apply LinearMap.ext; intro (g : PY.complex.X n ⟶ S.X₁)
     exact assoc (lfA.f n) g S.f
    comm₂₃ := by
     apply HomologicalComplex.Hom.ext; funext n
     apply hom_ext; apply LinearMap.ext; intro (g : PY.complex.X n ⟶ S.X₂)
     exact assoc (lfA.f n) g S.g }
 have hδ := HomologicalComplex.HomologySequence.δ_naturality Φ
  (lySCEx PY hS) (lySCEx PX hS)
  i (i + 1) rfl
 have aux {C : Type 1} [Category.{0} C] {A₁ A₂ B₁ B₂ D₁ D₂ E₁ E₂ : C}
   (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) (f₁ : D₁ ≅ E₁) (f₂ : D₂ ≅ E₂)
   (a : A₁ ⟶ D₁) (b : A₂ ⟶ D₂) (p₁ : B₁ ⟶ E₁) (p₂ : B₂ ⟶ E₂)
   (d₁ : B₁ ⟶ B₂) (d₂ : E₁ ⟶ E₂)
   (h₁ : a ≫ f₁.hom = e₁.hom ≫ p₁) (h₂ : b ≫ f₂.hom = e₂.hom ≫ p₂)
   (hd : d₁ ≫ p₂ = p₁ ≫ d₂) :
   a ≫ (f₁.hom ≫ d₂ ≫ f₂.inv) = (e₁.hom ≫ d₁ ≫ e₂.inv) ≫ b := by
  simp [← cancel_mono f₂.hom, Category.assoc, h₂, ← hd, ← Category.assoc a, h₁]
 exact aux (PY.isoExt i S.X₃) (PY.isoExt (i + 1) S.X₁)
  (PX.isoExt i S.X₃) (PX.isoExt (i + 1) S.X₁) _ _ _ _ _ _
  (hmN S.X₃ i) (hmN S.X₁ (i + 1)) hδ
theorem cExtDC {R : Type} [CommRing R]
  (X : ModuleCat.{0} R) {S : ShortComplex (ModuleCat.{0} R)}
  (hS : S.ShortExact) (i : ℕ) :
  cExtD X hS i ≫
   (((Ext R (ModuleCat.{0} R) (i + 1)).obj (op X)).map S.f) = 0 := by
 let P := CategoryTheory.projectiveResolution X
 have aux {C : Type 1} [Category.{0} C] [Limits.HasZeroMorphisms C] {A B₁ B₂ D₁ D₂ E : C}
   (u : A ⟶ B₁) (d : B₁ ⟶ B₂) (e₁ : D₁ ≅ B₂) (e₂ : D₂ ≅ E)
   (m : D₁ ⟶ D₂) (p : B₂ ⟶ E) (hm : m ≫ e₂.hom = e₁.hom ≫ p) (hz : d ≫ p = 0) :
   (u ≫ d ≫ e₁.inv) ≫ m = 0 := by
  simp [← cancel_mono e₂.hom, Category.assoc, hm, hz]
 exact aux (P.isoExt i S.X₃).hom
  ((lySCEx P hS).δ i (i + 1) rfl)
  (P.isoExt (i + 1) S.X₁) (P.isoExt (i + 1) S.X₂) _ _
  (isoExtMapR P S.f (i + 1))
  ((lySCEx P hS).δ_comp i (i + 1) rfl)
theorem cExtCD {R : Type} [CommRing R]
  (X : ModuleCat.{0} R) {S : ShortComplex (ModuleCat.{0} R)}
  (hS : S.ShortExact) (i : ℕ) :
  (((Ext R (ModuleCat.{0} R) i).obj (op X)).map S.g) ≫
   cExtD X hS i = 0 := by
 let P := CategoryTheory.projectiveResolution X
 have aux {C : Type 1} [Category.{0} C] [Limits.HasZeroMorphisms C] {A₁ A₂ B₁ B₂ D F : C}
   (m : A₁ ⟶ A₂) (u : A₁ ⟶ B₁) (v : A₂ ⟶ B₂) (p : B₁ ⟶ B₂) (d : B₂ ⟶ D)
   (w : D ⟶ F) (hm : m ≫ v = u ≫ p) (hz : p ≫ d = 0) :
   m ≫ (v ≫ d ≫ w) = 0 := by
  rw [← Category.assoc m, hm, Category.assoc, ← Category.assoc p, hz, zero_comp, comp_zero]
 exact aux _ (P.isoExt i S.X₂).hom (P.isoExt i S.X₃).hom _
  ((lySCEx P hS).δ i (i + 1) rfl) (P.isoExt (i + 1) S.X₁).inv
  (isoExtMapR P S.g i)
  ((lySCEx P hS).comp_δ i (i + 1) rfl)
theorem cExtEx1 {R : Type} [CommRing R]
  (X : ModuleCat.{0} R) {S : ShortComplex (ModuleCat.{0} R)}
  (hS : S.ShortExact) (i : ℕ) :
  (ShortComplex.mk (cExtD X hS i)
   (((Ext R (ModuleCat.{0} R) (i + 1)).obj (op X)).map S.f)
   (cExtDC X hS i)).Exact := by
 let P := CategoryTheory.projectiveResolution X
 let hSP := lySCEx P hS
 refine ShortComplex.exact_of_iso ?_ (hSP.homology_exact₁ i (i + 1) rfl)
 refine ShortComplex.isoMk (P.isoExt i S.X₃).symm
  (P.isoExt (i + 1) S.X₁).symm (P.isoExt (i + 1) S.X₂).symm ?_ ?_
 · symm; change hSP.δ i (i + 1) rfl ≫ (P.isoExt (i + 1) S.X₁).inv = (P.isoExt i S.X₃).inv ≫ cExtD X hS i
   have hd : cExtD X hS i = (P.isoExt i S.X₃).hom ≫
     hSP.δ i (i + 1) rfl ≫ (P.isoExt (i + 1) S.X₁).inv := rfl
   erw [hd, inv_hom_id_assoc]; rfl
 · symm; change homologyMap (lyCMap P S.f) (i + 1) ≫
     (P.isoExt (i + 1) S.X₂).inv =
    (P.isoExt (i + 1) S.X₁).inv ≫ ((Ext R (ModuleCat.{0} R) (i + 1)).obj (op X)).map S.f
   rw [← cancel_epi (P.isoExt (i + 1) S.X₁).hom, ← cancel_mono (P.isoExt (i + 1) S.X₂).hom, assoc, assoc, inv_hom_id, comp_id, hom_inv_id_assoc, (isoExtMapR P S.f (i + 1)).symm]
theorem cExtEx3 {R : Type} [CommRing R]
  (X : ModuleCat.{0} R) {S : ShortComplex (ModuleCat.{0} R)}
  (hS : S.ShortExact) (i : ℕ) :
  (ShortComplex.mk
   (((Ext R (ModuleCat.{0} R) i).obj (op X)).map S.g)
   (cExtD X hS i) (cExtCD X hS i)).Exact := by
 let P := CategoryTheory.projectiveResolution X
 let hSP := lySCEx P hS
 refine ShortComplex.exact_of_iso ?_ (hSP.homology_exact₃ i (i + 1) rfl)
 refine ShortComplex.isoMk (P.isoExt i S.X₂).symm
  (P.isoExt i S.X₃).symm (P.isoExt (i + 1) S.X₁).symm ?_ ?_
 · symm; change homologyMap (lyCMap P S.g) i ≫ (P.isoExt i S.X₃).inv = (P.isoExt i S.X₂).inv ≫ ((Ext R (ModuleCat.{0} R) i).obj (op X)).map S.g
   rw [← cancel_epi (P.isoExt i S.X₂).hom, ← cancel_mono (P.isoExt i S.X₃).hom, assoc, assoc, inv_hom_id, comp_id, hom_inv_id_assoc, (isoExtMapR P S.g i).symm]
 · symm; change hSP.δ i (i + 1) rfl ≫ (P.isoExt (i + 1) S.X₁).inv = (P.isoExt i S.X₃).inv ≫ cExtD X hS i
   have hd : cExtD X hS i = (P.isoExt i S.X₃).hom ≫
     hSP.δ i (i + 1) rfl ≫ (P.isoExt (i + 1) S.X₁).inv := rfl
   erw [hd, inv_hom_id_assoc]; rfl
theorem cExt0Inj {R : Type} [CommRing R]
  (X E : ModuleCat.{0} R) [Injective E] (i : ℕ) :
  IsZero
   (((Ext R (ModuleCat.{0} R) (i + 1)).obj (op X)).obj E) := by
 let P := CategoryTheory.projectiveResolution X
 refine IsZero.of_iso ?_ (P.isoExt (i + 1) E)
 rw [← HomologicalComplex.exactAt_iff_isZero_homology, HomologicalComplex.exactAt_iff' _ i (i + 1) (i + 2) (by simp) (by simp), moduleCat_exact_iff]
 have hexP := (moduleCat_exact_iff _).mp (P.exact_succ i)
 have hinjE : Module.Injective R E := (Module.injective_iff_injective_object R E).mpr inferInstance
 intro φ hφ
 let φ' : P.complex.X (i + 1) ⟶ E := φ
 have hcomp : P.complex.d (i + 2) (i + 1) ≫ φ' = 0 := hφ
 have hker : ∀ x, (P.complex.d (i + 1) i).hom x = 0 → φ'.hom x = 0 := fun x hx => by
  obtain ⟨y, hy⟩ := hexP x hx
  change (P.complex.d (i + 2) (i + 1)).hom y = x at hy
  rw [← hy]; exact congrArg (fun k : P.complex.X (i + 2) ⟶ E => k.hom y) hcomp
 let K : Submodule R (P.complex.X i) := LinearMap.range (P.complex.d (i + 1) i).hom
 have hKsp : ∀ z : K, (P.complex.d (i + 1) i).hom z.2.choose = z.1 := fun z => z.2.choose_spec
 let ψ₀ : K →ₗ[R] E :=
  { toFun := fun z => φ'.hom z.2.choose
    map_add' := fun z₁ z₂ => by
     rw [← sub_eq_zero, ← map_add, ← map_sub]; exact hker _ (by rw [map_sub, map_add, hKsp, hKsp, hKsp]; exact sub_self _)
    map_smul' := fun r z => by
     rw [← sub_eq_zero, RingHom.id_apply, ← map_smul, ← map_sub]
     exact hker _ (by rw [map_sub, map_smul, hKsp, hKsp]; exact sub_self _) }
 obtain ⟨ψ, hψ⟩ := hinjE.out K.subtype Subtype.val_injective ψ₀
 let ξ : P.complex.X i ⟶ E := ofHom ψ
 refine ⟨(ξ : (P.complex.linearYonedaObj R E).X i), ?_⟩
 apply hom_ext; apply LinearMap.ext; intro x
 have h1 : ψ ((P.complex.d (i + 1) i).hom x) = ψ₀ ⟨(P.complex.d (i + 1) i).hom x, ⟨x, rfl⟩⟩ := hψ ⟨(P.complex.d (i + 1) i).hom x, ⟨x, rfl⟩⟩
 change ψ ((P.complex.d (i + 1) i).hom x) = φ.hom x
 rw [h1]
 let ex : ∃ y, (P.complex.d (i + 1) i).hom y = (P.complex.d (i + 1) i).hom x := ⟨x, rfl⟩
 change φ.hom ex.choose = φ.hom x
 rw [← sub_eq_zero, ← map_sub]; exact hker _ (by rw [map_sub, ex.choose_spec, sub_self])
def cExt0Iso {R : Type} [CommRing R]
  (X Y : ModuleCat.{0} R) :
  (((Ext R (ModuleCat.{0} R) 0).obj (op X)).obj Y) ≅
   (((linearYoneda R (ModuleCat.{0} R)).obj Y).obj (op X)) := by
 let FY := ((linearYoneda R (ModuleCat.{0} R)).obj Y).rightOp
 have _ : Limits.PreservesLimits
   ((linearYoneda R (ModuleCat.{0} R)).obj Y ⋙
    CategoryTheory.forget (ModuleCat.{0} R)) :=
  Limits.preservesLimits_of_natIso
   (NatIso.ofComponents (fun _ => Iso.refl _)
    (fun _ => rfl) : CategoryTheory.yoneda.obj Y ≅ _)
 have _ : Limits.PreservesLimits
   ((linearYoneda R (ModuleCat.{0} R)).obj Y) :=
  Limits.preservesLimits_of_reflects_of_preserves _
   (CategoryTheory.forget (ModuleCat.{0} R))
 have _ : Limits.PreservesFiniteColimits FY := Limits.preservesFiniteColimits_rightOp
   ((linearYoneda R (ModuleCat.{0} R)).obj Y)
 exact ((Functor.leftDerivedZeroIsoSelf FY).app X).unop.symm
theorem lDer0C
  {C D : Type*} [Category C] [Abelian C]
  [EnoughProjectives C] [Category D] [Abelian D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G) (X : C) :
  (NatTrans.leftDerived α 0).app X ≫ G.fromLeftDerivedZero.app X = F.fromLeftDerivedZero.app X ≫ α.app X := by
 let P := CategoryTheory.projectiveResolution X
 let φ := (NatTrans.mapHomologicalComplex α (ComplexShape.down ℕ)).app P.complex
 have h2 : HomologicalComplex.opcyclesMap φ 0 ≫ P.fromLeftDerivedZero' G = P.fromLeftDerivedZero' F ≫ α.app X := by
  rw [← cancel_epi
   (pOpcycles ((F.mapHomologicalComplex _).obj P.complex) 0),
   HomologicalComplex.p_opcyclesMap_assoc,
   ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
   ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc]
  exact (α.naturality (P.π.f 0)).symm
 have h1 : homologyMap φ 0 ≫
   (ChainComplex.isoHomologyι₀ _).hom ≫ P.fromLeftDerivedZero' G =
   (ChainComplex.isoHomologyι₀ _).hom ≫ P.fromLeftDerivedZero' F ≫ α.app X := by
  rw [← assoc,
   show (ChainComplex.isoHomologyι₀ ((G.mapHomologicalComplex _).obj P.complex)).hom = ((G.mapHomologicalComplex _).obj P.complex).homologyι 0 from rfl,
   show (ChainComplex.isoHomologyι₀ ((F.mapHomologicalComplex _).obj P.complex)).hom = ((F.mapHomologicalComplex _).obj P.complex).homologyι 0 from rfl,
   HomologicalComplex.homologyι_naturality, assoc, h2]
 rw [P.fromLeftDerivedZero_eq F, P.fromLeftDerivedZero_eq G, ProjectiveResolution.leftDerived_app_eq α P 0, assoc, assoc, inv_hom_id_assoc]
 exact (congrArg ((P.isoLeftDerivedObj F 0).hom ≫ ·) h1).trans
  ((congrArg ((P.isoLeftDerivedObj F 0).hom ≫ ·)
   (assoc _ _ _).symm).trans
   (assoc _ _ _).symm)
theorem classicalExtZeroIsoHom_map_right {R : Type} [CommRing R]
  (X : ModuleCat.{0} R) {M N : ModuleCat.{0} R} (f : M ⟶ N) :
  (((Ext R (ModuleCat.{0} R) 0).obj (op X)).map f) ≫
    (cExt0Iso X N).hom =
   (cExt0Iso X M).hom ≫
    (((linearYoneda R (ModuleCat.{0} R)).map f).app (op X)) := by
 have hu : (cExt0Iso X M).inv ≫
   (((Ext R (ModuleCat.{0} R) 0).obj (op X)).map f) =
   (((linearYoneda R (ModuleCat.{0} R)).map f).app (op X)) ≫
    (cExt0Iso X N).inv :=
  congrArg Quiver.Hom.unop (lDer0C
   (((linearYoneda R (ModuleCat.{0} R)).map f).rightOp) X)
 rw [← cancel_epi (cExt0Iso X M).inv, ← assoc, hu, assoc, inv_hom_id, comp_id, inv_hom_id_assoc]
theorem moduleCat_colimit_surj {R : Type} [CommRing R]
  {D : Type} [SmallCategory D] [IsFiltered D]
  (F : D ⥤ ModuleCat.{0} R) (x : (colimit F : ModuleCat.{0} R)) :
  ∃ (d : D) (y : F.obj d), (colimit.ι F d).hom y = x := by
 let t := (CategoryTheory.forget (ModuleCat.{0} R)).mapCocone
  (colimit.cocone F)
 have hc : Limits.IsColimit t := Limits.isColimitOfPreserves (CategoryTheory.forget (ModuleCat.{0} R))
   (colimit.isColimit F)
 exact Limits.Types.jointly_surjective_of_isColimit hc (x : t.pt)
theorem moduleCat_colimit_eq_zero {R : Type} [CommRing R]
  {D : Type} [SmallCategory D] [IsFiltered D]
  (F : D ⥤ ModuleCat.{0} R) {d : D} (y : F.obj d)
  (h : (colimit.ι F d).hom y = 0) :
  ∃ (d' : D) (u : d ⟶ d'), (F.map u).hom y = 0 := by
 let t := (CategoryTheory.forget (ModuleCat.{0} R)).mapCocone
  (colimit.cocone F)
 have hc : Limits.IsColimit t := Limits.isColimitOfPreserves (CategoryTheory.forget (ModuleCat.{0} R))
   (colimit.isColimit F)
 have h0 : t.ι.app d y = t.ι.app d (0 : F.obj d) := by
  change (colimit.ι F d).hom y = (colimit.ι F d).hom 0
  rw [h, map_zero]
 obtain ⟨d', u, hu⟩ := (Limits.Types.FilteredColimit.isColimit_eq_iff' hc y (0 : F.obj d)).mp h0
 exact ⟨d', u, (show (F.map u).hom y = (F.map u).hom 0 from hu).trans (map_zero _)⟩
theorem modFCEx {R : Type} [CommRing R]
  {D : Type} [SmallCategory D] [IsFiltered D]
  {F₁ F₂ F₃ : D ⥤ ModuleCat.{0} R} (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) (hzero : α ≫ β = 0)
  (hex : ∀ d : D, (ShortComplex.mk (α.app d) (β.app d)
   (by rw [← NatTrans.comp_app, hzero, NatTrans.app_zero])).Exact) :
  (ShortComplex.mk (Limits.colimMap α)
   (Limits.colimMap β) (by
    apply colimit.hom_ext; intro d; simp only [Limits.ι_colimMap_assoc, Limits.ι_colimMap, comp_zero]
    rw [← assoc, ← NatTrans.comp_app, hzero, NatTrans.app_zero, zero_comp])).Exact := by
 rw [moduleCat_exact_iff]; intro x hx
 obtain ⟨d, y, rfl⟩ := moduleCat_colimit_surj F₂ x
 have hβ : (colimit.ι F₃ d).hom ((β.app d).hom y) = 0 := (congrArg (fun k => k.hom y) (Limits.ι_colimMap β d)).symm.trans hx
 obtain ⟨d', u, hu⟩ := moduleCat_colimit_eq_zero F₃ _ hβ
 have hβ' : (β.app d').hom ((F₂.map u).hom y) = 0 := (congrArg (fun k => k.hom y) (β.naturality u)).trans hu
 obtain ⟨w, hw⟩ := ((moduleCat_exact_iff _).mp (hex d'))
  ((F₂.map u).hom y) hβ'
 refine ⟨(colimit.ι F₁ d').hom w, ?_⟩
 have h1 : (Limits.colimMap α).hom
   ((colimit.ι F₁ d').hom w) =
   (colimit.ι F₂ d').hom ((α.app d').hom w) :=
  congrArg (fun k => k.hom w) (Limits.ι_colimMap α d')
 rw [h1, hw]; exact congrArg (fun k : F₂.obj d ⟶ colimit F₂ => k.hom y)
  (colimit.w F₂ u)
instance instIsFilteredNatOpOp : IsFiltered (ℕᵒᵖ)ᵒᵖ where
 cocone_objs X Y := ⟨op (op (max X.unop.unop Y.unop.unop)), (CategoryTheory.homOfLE (le_max_left X.unop.unop Y.unop.unop)).op.op,
   (CategoryTheory.homOfLE (le_max_right X.unop.unop Y.unop.unop)).op.op, trivial⟩
 cocone_maps {_ Y} _ _ := ⟨Y, CategoryStruct.id Y, Subsingleton.elim _ _⟩
 nonempty := ⟨op (op 0)⟩
def lcDiag {R : Type} [CommRing R]
  (I : Ideal R) (i : ℕ) (M : ModuleCat.{0} R) : (ℕᵒᵖ)ᵒᵖ ⥤ ModuleCat.{0} R :=
 localCohomology.diagram (localCohomology.idealPowersDiagram I) i ⋙
  ((CategoryTheory.evaluation (ModuleCat.{0} R) (ModuleCat.{0} R)).obj M)
def lcColIso {R : Type} [CommRing R]
  (I : Ideal R) (i : ℕ) (M : ModuleCat.{0} R) :
  (localCohomology I i).obj M ≅ colimit (lcDiag I i M) :=
 Limits.colimitObjIsoColimitCompEvaluation
  (localCohomology.diagram (localCohomology.idealPowersDiagram I) i) M
def lcMDi {R : Type} [CommRing R]
  (I : Ideal R) (i : ℕ) {M N : ModuleCat.{0} R} (f : M ⟶ N) :
  lcDiag I i M ⟶ lcDiag I i N where
 app d := (((Ext R (ModuleCat.{0} R) i).obj
  (op ((localCohomology.ringModIdeals
   (localCohomology.idealPowersDiagram I)).obj d.unop))).map f)
 naturality _ _ u := ((((Ext R (ModuleCat.{0} R) i).map
   ((localCohomology.ringModIdeals
    (localCohomology.idealPowersDiagram I)).map u.unop).op)).naturality f).symm
theorem lcMIso {R : Type} [CommRing R]
  (I : Ideal R) (i : ℕ) {M N : ModuleCat.{0} R} (f : M ⟶ N) :
  (localCohomology I i).map f ≫ (lcColIso I i N).hom = (lcColIso I i M).hom ≫ Limits.colimMap (lcMDi I i f) := by
 let D := localCohomology.diagram (localCohomology.idealPowersDiagram I) i
 rw [← cancel_epi (lcColIso I i M).inv, inv_hom_id_assoc]
 apply colimit.hom_ext; intro d
 have hL : colimit.ι (lcDiag I i M) d ≫
   (lcColIso I i M).inv ≫ (localCohomology I i).map f ≫ (lcColIso I i N).hom =
   (D.obj d).map f ≫ colimit.ι (lcDiag I i N) d :=
  (Limits.colimitObjIsoColimitCompEvaluation_ι_inv_assoc D d M _).trans
   ((assoc _ _ _).symm.trans
    ((congrArg (· ≫ (lcColIso I i N).hom)
      ((colimit.ι D d).naturality f).symm).trans
     ((assoc _ _ _).trans
      (congrArg ((D.obj d).map f ≫ ·)
       (Limits.colimitObjIsoColimitCompEvaluation_ι_app_hom D d N)))))
 exact hL.trans (Limits.ι_colimMap (lcMDi I i f) d).symm
def lcDeltaNat {R : Type} [CommRing R]
  (I : Ideal R) {S : ShortComplex (ModuleCat.{0} R)}
  (hS : S.ShortExact) (i : ℕ) :
  lcDiag I i S.X₃ ⟶ lcDiag I (i + 1) S.X₁ where
 app d := cExtD ((localCohomology.ringModIdeals (localCohomology.idealPowersDiagram I)).obj d.unop) hS i
 naturality _ _ u := cExtDN
   ((localCohomology.ringModIdeals (localCohomology.idealPowersDiagram I)).map u.unop) hS i
def lcDelta {R : Type} [CommRing R]
  (I : Ideal R) {S : ShortComplex (ModuleCat.{0} R)}
  (hS : S.ShortExact) (i : ℕ) :
  (localCohomology I i).obj S.X₃ ⟶ (localCohomology I (i + 1)).obj S.X₁ :=
 (lcColIso I i S.X₃).hom ≫
  Limits.colimMap (lcDeltaNat I hS i) ≫
   (lcColIso I (i + 1) S.X₁).inv
theorem lcDelta_comp {R : Type} [CommRing R]
  (I : Ideal R) {S : ShortComplex (ModuleCat.{0} R)}
  (hS : S.ShortExact) (i : ℕ) :
  lcDelta I hS i ≫ (localCohomology I (i + 1)).map S.f = 0 := by
 rw [← cancel_mono (lcColIso I (i + 1) S.X₂).hom, zero_comp]; dsimp only [lcDelta]; rw [assoc, assoc, lcMIso, assoc, inv_hom_id_assoc]
 have hz : Limits.colimMap (lcDeltaNat I hS i) ≫
   Limits.colimMap (lcMDi I (i + 1) S.f) = 0 := by
  apply colimit.hom_ext; intro d; rw [Limits.ι_colimMap_assoc, comp_zero, Limits.ι_colimMap]; exact (assoc _ _ _).symm.trans
   ((congrArg (· ≫ colimit.ι (lcDiag I (i + 1) S.X₂) d)
    (cExtDC _ hS i)).trans zero_comp)
 rw [hz, comp_zero]
theorem lc_comp_delta {R : Type} [CommRing R]
  (I : Ideal R) {S : ShortComplex (ModuleCat.{0} R)}
  (hS : S.ShortExact) (i : ℕ) :
  (localCohomology I i).map S.g ≫ lcDelta I hS i = 0 := by
 rw [← cancel_mono (lcColIso I (i + 1) S.X₁).hom, zero_comp]; dsimp only [lcDelta]; rw [← assoc, lcMIso, assoc, assoc, assoc, inv_hom_id, comp_id]
 have hz : Limits.colimMap (lcMDi I i S.g) ≫
   Limits.colimMap (lcDeltaNat I hS i) = 0 := by
  apply colimit.hom_ext; intro d; rw [Limits.ι_colimMap_assoc, comp_zero, Limits.ι_colimMap]; exact (assoc _ _ _).symm.trans
   ((congrArg (· ≫ colimit.ι (lcDiag I (i + 1) S.X₁) d)
    (cExtCD _ hS i)).trans zero_comp)
 rw [hz, comp_zero]
theorem lc_exact₁ {R : Type} [CommRing R]
  (I : Ideal R) {S : ShortComplex (ModuleCat.{0} R)}
  (hS : S.ShortExact) (i : ℕ) :
  (ShortComplex.mk (lcDelta I hS i)
   ((localCohomology I (i + 1)).map S.f) (lcDelta_comp I hS i)).Exact := by
 have hex := modFCEx (lcDeltaNat I hS i)
  (lcMDi I (i + 1) S.f)
  (NatTrans.ext (funext fun d => cExtDC _ hS i))
  (fun d => cExtEx1 _ hS i)
 refine ShortComplex.exact_of_iso ?_ hex
 refine ShortComplex.isoMk (lcColIso I i S.X₃).symm
  (lcColIso I (i + 1) S.X₁).symm (lcColIso I (i + 1) S.X₂).symm ?_ ?_
 · exact inv_hom_id_assoc _ _
 · dsimp only [Iso.symm_hom]
   rw [← cancel_epi (lcColIso I (i + 1) S.X₁).hom, ← cancel_mono (lcColIso I (i + 1) S.X₂).hom, hom_inv_id_assoc, assoc, assoc, inv_hom_id, comp_id]; exact lcMIso I (i + 1) S.f
theorem lc_exact₃ {R : Type} [CommRing R]
  (I : Ideal R) {S : ShortComplex (ModuleCat.{0} R)}
  (hS : S.ShortExact) (i : ℕ) :
  (ShortComplex.mk ((localCohomology I i).map S.g)
   (lcDelta I hS i) (lc_comp_delta I hS i)).Exact := by
 have hex := modFCEx (lcMDi I i S.g) (lcDeltaNat I hS i)
  (NatTrans.ext (funext fun d => cExtCD _ hS i))
  (fun d => cExtEx3 _ hS i)
 refine ShortComplex.exact_of_iso ?_ hex
 refine ShortComplex.isoMk (lcColIso I i S.X₂).symm
  (lcColIso I i S.X₃).symm (lcColIso I (i + 1) S.X₁).symm ?_ ?_
 · dsimp only [Iso.symm_hom]
   rw [← cancel_epi (lcColIso I i S.X₂).hom, ← cancel_mono (lcColIso I i S.X₃).hom, hom_inv_id_assoc, assoc, assoc, inv_hom_id, comp_id]; exact lcMIso I i S.g
 · exact inv_hom_id_assoc _ _
theorem lc0Inj {R : Type} [CommRing R]
  (I : Ideal R) (E : ModuleCat.{0} R) [Injective E] (i : ℕ) :
  IsZero ((localCohomology I (i + 1)).obj E) := by
 refine IsZero.of_iso ?_ (lcColIso I (i + 1) E)
 rw [IsZero.iff_id_eq_zero]
 apply colimit.hom_ext
 intro d; exact (cExt0Inj
  (ModuleCat.of R (R ⧸ I ^ d.unop.unop)) E i).eq_of_src _ _
def lcZeroEvalHom {R : Type} [CommRing R] (I : Ideal R)
  (M : ModuleCat.{0} R) (t : ℕ) :
  ModuleCat.of R (ModuleCat.of R (R ⧸ I ^ t) ⟶ M) ⟶ (torsFun I).obj M :=
 ofHom
  { toFun := fun (f : ModuleCat.of R (R ⧸ I ^ t) ⟶ M) =>
     ⟨f.hom (Ideal.Quotient.mk (I ^ t) 1), ⟨t, fun r hr => by
       rw [← map_smul]
       have hq : r • Ideal.Quotient.mk (I ^ t) 1 = 0 := by
        change Ideal.Quotient.mk _ (r * 1) = 0
        rw [mul_one, eq_zero_iff_mem.mpr hr]
       rw [hq, map_zero]⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
theorem lc0TW {R : Type} [CommRing R] (I : Ideal R)
  (M : ModuleCat.{0} R) {d₁ d₂ : (ℕᵒᵖ)ᵒᵖ} (u : d₁ ⟶ d₂) :
  (lcDiag I 0 M).map u ≫
    (cExt0Iso (ModuleCat.of R (R ⧸ I ^ d₂.unop.unop)) M).hom ≫
     lcZeroEvalHom I M d₂.unop.unop =
   (cExt0Iso (ModuleCat.of R (R ⧸ I ^ d₁.unop.unop)) M).hom ≫
    lcZeroEvalHom I M d₁.unop.unop := by
 let FM := ((linearYoneda R (ModuleCat.{0} R)).obj M).rightOp
 let α := (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram I)).map u.unop
 have hnat := congrArg Quiver.Hom.unop
  ((Functor.fromLeftDerivedZero FM).naturality α)
 let e₁ := cExt0Iso (ModuleCat.of R (R ⧸ I ^ d₁.unop.unop)) M
 let e₂ := cExt0Iso (ModuleCat.of R (R ⧸ I ^ d₂.unop.unop)) M
 have hnat' : e₁.inv ≫ (lcDiag I 0 M).map u = (((linearYoneda R (ModuleCat.{0} R)).obj M).map α.op) ≫ e₂.inv := hnat
 have hhom : (lcDiag I 0 M).map u ≫ e₂.hom = e₁.hom ≫ (((linearYoneda R (ModuleCat.{0} R)).obj M).map α.op) := by
  apply (cancel_epi e₁.inv).mp
  erw [← assoc, hnat', assoc, inv_hom_id, comp_id, inv_hom_id_assoc]; rfl
 apply hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
 exact congrArg (fun k => (k.hom x).hom (Ideal.Quotient.mk (I ^ d₂.unop.unop) 1)) hhom
def lc0Iso {R : Type} [CommRing R] (I : Ideal R) :
  localCohomology I 0 ≅ torsFun I := by
 let tTr (M : ModuleCat.{0} R) (d : (ℕᵒᵖ)ᵒᵖ) :
   (lcDiag I 0 M).obj d ⟶ (torsFun I).obj M :=
  (cExt0Iso (ModuleCat.of R (R ⧸ I ^ d.unop.unop)) M).hom ≫
   lcZeroEvalHom I M d.unop.unop
 let coconeT (M : ModuleCat.{0} R) : Limits.Cocone (lcDiag I 0 M) :=
  { pt := (torsFun I).obj M
    ι := { app := tTr M, naturality := fun _ _ u =>
     (lc0TW I M u).trans (comp_id _).symm } }
 let appHom (M : ModuleCat.{0} R) :
   (localCohomology I 0).obj M ⟶ (torsFun I).obj M :=
  (lcColIso I 0 M).hom ≫ colimit.desc _ (coconeT M)
 refine NatIso.ofComponents (fun M => ?_) (fun {M N} f => ?_)
 · have _ : IsIso (appHom M) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨fun x₁ x₂ h => ?_, fun ⟨m, t, ht⟩ => ?_⟩
    · obtain ⟨d, y, hy⟩ := moduleCat_colimit_surj (lcDiag I 0 M)
       ((lcColIso I 0 M).hom.hom x₁ - (lcColIso I 0 M).hom.hom x₂)
      have hy0 : (tTr M d).hom y = 0 := by
       have h' : (colimit.desc _ (coconeT M)).hom
         ((colimit.ι (lcDiag I 0 M) d).hom y) = 0 := by
        rw [hy, map_sub, sub_eq_zero]; exact h
       exact (congrArg (fun k => k.hom y)
        (colimit.ι_desc (coconeT M) d)).symm.trans h'
      let e0 := cExt0Iso (ModuleCat.of R (R ⧸ I ^ d.unop.unop)) M
      have hf0 : e0.hom.hom y = 0 := by
       apply hom_ext; apply LinearMap.ext; intro q
       induction q using Submodule.Quotient.induction_on with
       | H r =>
        change (e0.hom.hom y).hom (Ideal.Quotient.mk (I ^ d.unop.unop) r) = 0
        have h1 : Ideal.Quotient.mk (I ^ d.unop.unop) r = r • Ideal.Quotient.mk (I ^ d.unop.unop) 1 := by
         change _ = Ideal.Quotient.mk _ (r * 1); rw [mul_one]
        rw [h1, map_smul, show (e0.hom.hom y).hom (Ideal.Quotient.mk _ 1) = 0 from
         congrArg Subtype.val hy0, smul_zero]
      have hyz : y = 0 := ((ConcreteCategory.isIso_iff_bijective e0.hom).mp inferInstance).1
       (hf0.trans e0.hom.hom.map_zero.symm)
      rw [hyz, map_zero, eq_comm, sub_eq_zero] at hy; exact ((ConcreteCategory.isIso_iff_bijective (lcColIso I 0 M).hom).mp
       inferInstance).1 hy
    · let d : (ℕᵒᵖ)ᵒᵖ := op (op t)
      let e0 := cExt0Iso (ModuleCat.of R (R ⧸ I ^ t)) M
      let φ : ModuleCat.of R (R ⧸ I ^ t) ⟶ M := ofHom
       (liftQ (I ^ t) (toSpanSingleton R M m) (fun r hr => ht r hr))
      refine ⟨(lcColIso I 0 M).inv.hom
       ((colimit.ι (lcDiag I 0 M) d).hom (e0.inv.hom φ)), ?_⟩
      apply Subtype.ext
      have hι : colimit.ι (lcDiag I 0 M) d ≫
        (lcColIso I 0 M).inv ≫ appHom M = tTr M d := by
       dsimp only [appHom]; rw [inv_hom_id_assoc, colimit.ι_desc]
      have h1 : (appHom M).hom ((lcColIso I 0 M).inv.hom
        ((colimit.ι (lcDiag I 0 M) d).hom (e0.inv.hom φ))) =
        (tTr M d).hom (e0.inv.hom φ) := congrArg (fun k => k.hom (e0.inv.hom φ)) hι
      rw [h1]
      change (e0.hom.hom (e0.inv.hom φ)).hom (Ideal.Quotient.mk (I ^ t) 1) = m
      rw [show e0.hom.hom (e0.inv.hom φ) = φ from congrArg (fun k => k.hom φ) e0.inv_hom_id]; exact one_smul R m
   exact CategoryTheory.asIso (appHom M)
 · change (localCohomology I 0).map f ≫ appHom N = appHom M ≫ (torsFun I).map f
   dsimp only [appHom]
   have hcd : Limits.colimMap (lcMDi I 0 f) ≫
     colimit.desc _ (coconeT N) =
     colimit.desc _ (coconeT M) ≫ (torsFun I).map f := by
    apply colimit.hom_ext; intro d; rw [Limits.ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]; exact (assoc _ _ _).symm.trans
     ((congrArg (· ≫ lcZeroEvalHom I N d.unop.unop)
      (classicalExtZeroIsoHom_map_right (ModuleCat.of R (R ⧸ I ^ d.unop.unop)) f)).trans
      (assoc _ _ _))
   rw [← assoc, lcMIso, assoc, hcd, assoc]
def effDIso {R : Type} [CommRing R]
  (F G : ℕ → ModuleCat.{0} R ⥤ ModuleCat.{0} R) (e₀ : F 0 ≅ G 0)
  (hFinj : ∀ (E : ModuleCat.{0} R) [Injective E] (i : ℕ), IsZero ((F (i + 1)).obj E))
  (hGinj : ∀ (E : ModuleCat.{0} R) [Injective E] (i : ℕ), IsZero ((G (i + 1)).obj E))
  (δF : ∀ {S : ShortComplex (ModuleCat.{0} R)}, S.ShortExact → ∀ i : ℕ, (F i).obj S.X₃ ⟶ (F (i + 1)).obj S.X₁)
  (δG : ∀ {S : ShortComplex (ModuleCat.{0} R)}, S.ShortExact → ∀ i : ℕ, (G i).obj S.X₃ ⟶ (G (i + 1)).obj S.X₁)
  (hF₁ : ∀ {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) (i : ℕ), Function.Exact (δF hS i).hom ((F (i + 1)).map S.f).hom)
  (hF₃ : ∀ {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) (i : ℕ), Function.Exact ((F i).map S.g).hom (δF hS i).hom)
  (hG₁ : ∀ {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) (i : ℕ), Function.Exact (δG hS i).hom ((G (i + 1)).map S.f).hom)
  (hG₃ : ∀ {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) (i : ℕ), Function.Exact ((G i).map S.g).hom (δG hS i).hom)
  (i : ℕ) : ∀ M : ModuleCat.{0} R, (F i).obj M ≅ (G i).obj M :=
 Nat.rec (motive := fun k => ∀ M : ModuleCat.{0} R, (F k).obj M ≅ (G k).obj M)
  (fun M => e₀.app M)
  (fun i ih M => by
   let E : ModuleCat.{0} R := (EnoughInjectives.presentation M).some.J
   let f : M ⟶ E := (EnoughInjectives.presentation M).some.f
   have _ : Injective E := (EnoughInjectives.presentation M).some.injective
   have _ : Mono f := (EnoughInjectives.presentation M).some.mono
   let S : ShortComplex (ModuleCat.{0} R) := ShortComplex.mk f (cokernel.π f)
     (cokernel.condition f)
   have hS : S.ShortExact :=
    { exact := ShortComplex.exact_cokernel f
      mono_f := inferInstance
      epi_g := inferInstance }
   have hsurjF : Function.Surjective (δF hS i).hom := fun y =>
    (hF₁ hS i y).mp (congrArg (fun k => k.hom y)
     ((hFinj E i).eq_of_tgt ((F (i + 1)).map S.f) 0))
   have hsurjG : Function.Surjective (δG hS i).hom := fun y =>
    (hG₁ hS i y).mp (congrArg (fun k => k.hom y)
     ((hGinj E i).eq_of_tgt ((G (i + 1)).map S.f) 0))
   exact Nat.casesOn (motive := fun k =>
     ∀ (hS : S.ShortExact)
      (_ : Function.Surjective (δF hS k).hom)
      (_ : Function.Surjective (δG hS k).hom)
      (_ : ∀ N : ModuleCat.{0} R, (F k).obj N ≅ (G k).obj N),
      (F (k + 1)).obj M ≅ (G (k + 1)).obj M) i
    (fun hS hsurjF hsurjG _ => by
     have hker_iff : ∀ x : (F 0).obj S.X₃, (δF hS 0).hom x = 0 ↔ (δG hS 0).hom ((e₀.app S.X₃).hom.hom x) = 0 := fun x => by
      rw [hF₃ hS 0 x, hG₃ hS 0 ((e₀.app S.X₃).hom.hom x)]
      refine ⟨fun ⟨u, hu⟩ => ⟨(e₀.app E).hom.hom u, ?_⟩,
       fun ⟨v, hv⟩ => ⟨(e₀.app E).inv.hom v, ?_⟩⟩
      · rw [show ((G 0).map S.g).hom ((e₀.app E).hom.hom u) = (e₀.app S.X₃).hom.hom (((F 0).map S.g).hom u) from
         congrArg (fun k => k.hom u) (e₀.hom.naturality S.g).symm, hu]
      · apply ((ConcreteCategory.isIso_iff_bijective (e₀.app S.X₃).hom).mp inferInstance).1
        rw [show (e₀.app S.X₃).hom.hom (((F 0).map S.g).hom ((e₀.app E).inv.hom v)) = ((G 0).map S.g).hom ((e₀.app E).hom.hom ((e₀.app E).inv.hom v)) from
         congrArg (fun k => k.hom ((e₀.app E).inv.hom v)) (e₀.hom.naturality S.g),
         show (e₀.app E).hom.hom ((e₀.app E).inv.hom v) = v from
         congrArg (fun k => k.hom v) (e₀.app E).inv_hom_id, hv]
     exact (LinearEquiv.ofBijective
      { toFun := fun y => (δG hS 0).hom ((e₀.app S.X₃).hom.hom (hsurjF y).choose)
        map_add' := fun y₁ y₂ => by
         rw [← sub_eq_zero, ← map_add, ← map_sub, ← map_add, ← map_sub, ← hker_iff,
          map_sub, map_add, (hsurjF (y₁ + y₂)).choose_spec, (hsurjF y₁).choose_spec,
          (hsurjF y₂).choose_spec, sub_self]
        map_smul' := fun r y => by
         rw [RingHom.id_apply, ← sub_eq_zero, ← map_smul, ← map_sub, ← map_smul, ← map_sub, ← hker_iff, map_sub, map_smul]; exact sub_eq_zero.mpr ((hsurjF (r • y)).choose_spec.trans
          (congrArg (r • ·) (hsurjF y).choose_spec.symm)) }
      ⟨fun y₁ y₂ h => by
        rw [← sub_eq_zero]
        have h0 : (δG hS 0).hom ((e₀.app S.X₃).hom.hom
          ((hsurjF y₁).choose - (hsurjF y₂).choose)) = 0 := by
         rw [map_sub, map_sub, sub_eq_zero]; exact h
        rwa [← hker_iff, map_sub, (hsurjF y₁).choose_spec, (hsurjF y₂).choose_spec] at h0,
       fun z => by
        obtain ⟨w, rfl⟩ := hsurjG z
        let x := (e₀.app S.X₃).inv.hom w
        refine ⟨(δF hS 0).hom x, ?_⟩
        have h0 : (δF hS 0).hom ((hsurjF ((δF hS 0).hom x)).choose - x) = 0 := by
         rw [map_sub, (hsurjF _).choose_spec, sub_self]
        rw [hker_iff, map_sub, map_sub, sub_eq_zero] at h0
        rwa [show (e₀.app S.X₃).hom.hom x = w from
         congrArg (fun k => k.hom w) (e₀.app S.X₃).inv_hom_id] at h0⟩).toModuleIso)
    (fun j hS hsurjF hsurjG ih' => by
     have _ : IsIso (δF hS (j + 1)) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨fun a b h => ?_, hsurjF⟩
      rw [← sub_eq_zero]
      obtain ⟨u, hu⟩ := (hF₃ hS (j + 1) (a - b)).mp (by rw [map_sub, sub_eq_zero]; exact h)
      rw [← hu]; exact congrArg (fun k => k.hom u) ((hFinj E j).eq_of_src ((F (j + 1)).map S.g) 0)
     have _ : IsIso (δG hS (j + 1)) := by
      rw [ConcreteCategory.isIso_iff_bijective]
      refine ⟨fun a b h => ?_, hsurjG⟩
      rw [← sub_eq_zero]
      obtain ⟨u, hu⟩ := (hG₃ hS (j + 1) (a - b)).mp (by rw [map_sub, sub_eq_zero]; exact h)
      rw [← hu]; exact congrArg (fun k => k.hom u) ((hGinj E j).eq_of_src ((G (j + 1)).map S.g) 0)
     exact (CategoryTheory.asIso (δF hS (j + 1))).symm ≪≫
      ih' S.X₃ ≪≫ CategoryTheory.asIso (δG hS (j + 1)))
    hS hsurjF hsurjG ih)
  i
end Sec2A
section Sec2B
open MvPowerSeries (C X coeff coeff_C_mul coeff_monomial_mul coeff_mul monomial monomial_mul_monomial)
theorem pMem {M : Type*} [Monoid M] (a : M) (k : ℕ) : a ^ k ∈ powers a := ⟨k, rfl⟩
def lRes {R : Type} [CommRing R] {a b : R} (h : a ∣ b)
  (M : Type) [AddCommGroup M] [Module R M] :
  LocalizedModule (powers a) M →ₗ[R] LocalizedModule (powers b) M where
 toFun := fun z => liftOn z (fun p =>
   let k := p.2.2.choose
   LocalizedModule.mk ((h.choose ^ k) • p.1) ⟨b ^ k, pMem _ k⟩)
  (fun p₁ p₂ heq => by
   obtain ⟨⟨_, r, rfl⟩, hr⟩ := heq
   set k₁ := p₁.2.2.choose
   set k₂ := p₂.2.2.choose
   set c := h.choose
   have hk₁ : a ^ k₁ = p₁.2.1 := p₁.2.2.choose_spec
   have hk₂ : a ^ k₂ = p₂.2.1 := p₂.2.2.choose_spec
   have hc : b = a * c := h.choose_spec
   have hr' : (a ^ r * a ^ k₂) • p₁.1 = (a ^ r * a ^ k₁) • p₂.1 := by
    simpa [smul_def, smul_smul, hk₁, hk₂] using hr
   refine mk_eq.mpr ⟨⟨b ^ r, pMem _ r⟩, ?_⟩
   simp only [smul_def, ← mul_smul]
   have hL : b ^ r * (b ^ k₂ * c ^ k₁) = c ^ (r + k₁ + k₂) * (a ^ r * a ^ k₂) := by
    rw [hc]; ring
   have hR : b ^ r * (b ^ k₁ * c ^ k₂) = c ^ (r + k₁ + k₂) * (a ^ r * a ^ k₁) := by
    rw [hc]; ring
   rw [hL, hR, mul_smul (c ^ _), mul_smul (c ^ _), hr'])
 map_add' x y := by
  induction x using induction_on with
  | h m₁ s₁ =>
   induction y using induction_on with
   | h m₂ s₂ =>
    rw [mk_add_mk]; simp only [liftOn_mk, mk_add_mk, coe_mul, smul_def]
    set k₁ := s₁.2.choose
    set k₂ := s₂.2.choose
    set k₁₂ := (s₁ * s₂).2.choose
    set c := h.choose
    have hk₁ : a ^ k₁ = s₁.1 := s₁.2.choose_spec
    have hk₂ : a ^ k₂ = s₂.1 := s₂.2.choose_spec
    have hk₁₂ : a ^ k₁₂ = s₁.1 * s₂.1 := (s₁ * s₂).2.choose_spec
    have hc : b = a * c := h.choose_spec
    refine mk_eq.mpr ⟨1, ?_⟩
    simp only [smul_def, one_smul, smul_add, ← mul_smul]; congr 1
    · congr 1
      calc
       b ^ k₁ * b ^ k₂ * (c ^ k₁₂ * s₂.1)
        = (a ^ k₁ * a ^ k₂) * c ^ (k₁ + k₂ + k₁₂) * a ^ k₂ := by rw [hc, ← hk₂]; ring
       _ = a ^ k₁₂ * c ^ (k₁ + k₂ + k₁₂) * a ^ k₂ := by rw [hk₁₂, hk₁, hk₂]
       _ = b ^ k₁₂ * (b ^ k₂ * c ^ k₁) := by rw [hc]; ring
    · congr 1
      calc
       b ^ k₁ * b ^ k₂ * (c ^ k₁₂ * s₁.1)
        = (a ^ k₁ * a ^ k₂) * c ^ (k₁ + k₂ + k₁₂) * a ^ k₁ := by rw [hc, ← hk₁]; ring
       _ = a ^ k₁₂ * c ^ (k₁ + k₂ + k₁₂) * a ^ k₁ := by rw [hk₁₂, hk₁, hk₂]
       _ = b ^ k₁₂ * (b ^ k₁ * c ^ k₂) := by rw [hc]; ring
 map_smul' r x := by
  induction x using induction_on with
  | h m s =>
   simp only [smul'_mk, liftOn_mk, RingHom.id_apply]; rw [smul_comm]
theorem lResM {R : Type} [CommRing R] {a b c : R} (h : a ∣ b)
  (hc : b = a * c) (M : Type) [AddCommGroup M] [Module R M] (m : M) (k : ℕ) :
  lRes h M (LocalizedModule.mk m ⟨a ^ k, pMem a k⟩) = LocalizedModule.mk ((c ^ k) • m) ⟨b ^ k, pMem b k⟩ := by
 change LocalizedModule.mk _ _ = LocalizedModule.mk _ _
 set k' := (pMem a k).choose
 have hk' : a ^ k' = a ^ k := (pMem a k).choose_spec
 set d := h.choose
 have hc' : b = a * d := h.choose_spec
 refine mk_eq.mpr ⟨1, ?_⟩
 simp only [smul_def, one_smul, ← mul_smul]; congr 1
 calc
  b ^ k * d ^ k' = a ^ k' * d ^ k' * c ^ k := by
    rw [show b ^ k = a ^ k * c ^ k by rw [hc, mul_pow], hk']; ring
  _ = b ^ k' * c ^ k := by rw [← mul_pow, ← hc']
theorem lResC {R : Type} [CommRing R] {a b d : R}
  (h₁ : a ∣ b) (h₂ : b ∣ d) (M : Type) [AddCommGroup M] [Module R M] :
  (lRes h₂ M).comp (lRes h₁ M) = lRes (dvd_trans h₁ h₂) M := by
 ext x
 induction x using induction_on with
 | h m s =>
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (⟨a ^ k, ⟨k, rfl⟩⟩ : powers a) = s := by
   obtain ⟨k, hk⟩ := s.2; exact ⟨k, Subtype.ext hk⟩
  rcases h₁ with ⟨c₁, hc₁⟩
  rcases h₂ with ⟨c₂, hc₂⟩
  simp only [LinearMap.comp_apply, lResM _ hc₁, lResM _ hc₂, lResM _ (show d = a * (c₁ * c₂) by rw [hc₂, hc₁, mul_assoc])]
  rw [smul_smul, mul_comm (c₂ ^ k), ← mul_pow]
def locFM {R : Type} [CommRing R] (a : R)
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N) :
  LocalizedModule (powers a) M →ₗ[R] LocalizedModule (powers a) N :=
 IsLocalizedModule.map (powers a)
  (mkLinearMap (powers a) M)
  (mkLinearMap (powers a) N) f
theorem locFMk {R : Type} [CommRing R] (a : R)
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N) (m : M) (s : powers a) :
  locFM a f (LocalizedModule.mk m s) = LocalizedModule.mk (f m) s := by
 simp [locFM, IsLocalizedModule.mk_eq_mk']
theorem locRes_natural {R : Type} [CommRing R] {a b : R} (h : a ∣ b)
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N) (x : LocalizedModule (powers a) M) :
  locFM b f (lRes h M x) = lRes h N (locFM a f x) := by
 induction x using induction_on with
 | h m s =>
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (⟨a ^ k, ⟨k, rfl⟩⟩ : powers a) = s := by
   obtain ⟨k, hk⟩ := s.2; exact ⟨k, Subtype.ext hk⟩
  rcases h with ⟨c, hc⟩
  rw [lResM _ hc, locFMk, locFMk, lResM _ hc, map_smul]
def cPrd {R : Type*} [CommRing R] {m : ℕ} (g : Fin m → R) (A : Finset (Fin m)) : R := ∏ j ∈ A, g j
theorem cechProdDvd {R : Type*} [CommRing R] {m : ℕ} (g : Fin m → R)
  {A B : Finset (Fin m)} (h : A ⊆ B) : cPrd g A ∣ cPrd g B :=
 prod_dvd_prod_of_subset A B g h
abbrev CIdx (m p : ℕ) : Type := {A : Finset (Fin m) // A.card = p}
abbrev CTrm {R : Type} [CommRing R] {m : ℕ} (g : Fin m → R) (p : ℕ)
  (M : Type) [AddCommGroup M] [Module R M] : Type :=
 ∀ A : CIdx m p, LocalizedModule (powers (cPrd g A.1)) M
def cSgn {m : ℕ} (A : Finset (Fin m)) (j : Fin m) : ℤ := (-1 : ℤ) ^ (A.filter (· < j)).card
def cechD {R : Type} [CommRing R] {m : ℕ} (g : Fin m → R)
  (p : ℕ) (M : Type) [AddCommGroup M] [Module R M] :
  CTrm g p M →ₗ[R] CTrm g (p + 1) M where
 toFun c B := ∑ j ∈ B.1.attach, cSgn B.1 j.1 •
   lRes (cechProdDvd g (erase_subset j.1 B.1)) M
    (c ⟨B.1.erase j.1, by rw [card_erase_of_mem j.2, B.2]; omega⟩)
 map_add' _ _ := funext fun B => by
  simp only [Pi.add_apply, map_add, zsmul_add, sum_add_distrib]
 map_smul' r _ := funext fun B => by
  simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_sum]
  refine sum_congr rfl fun j _ => (smul_comm r (cSgn B.1 j.1) _).symm
theorem cechDiff_comp_eq_zero {R : Type} [CommRing R] {m : ℕ} (g : Fin m → R)
  (p : ℕ) (M : Type) [AddCommGroup M] [Module R M] :
  (cechD g (p + 1) M).comp (cechD g p M) = 0 := by
 apply LinearMap.ext; intro c; funext U
 simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply, cechD, coe_mk, AddHom.coe_mk, map_sum, map_zsmul, ← mul_smul, sum_sigma']
 let S := U.1.attach.sigma (fun j => (U.1.erase j.1).attach)
 let term : (Σ j : {x // x ∈ U.1}, {y // y ∈ U.1.erase j.1}) → LocalizedModule (powers (cPrd g U.1)) M := fun x =>
  (cSgn U.1 x.1.1 * cSgn (U.1.erase x.1.1) x.2.1) •
   lRes (cechProdDvd g
    (Set.Subset.trans (erase_subset x.2.1 _) (erase_subset x.1.1 U.1))) M
    (c ⟨(U.1.erase x.1.1).erase x.2.1, by
     rw [card_erase_of_mem x.2.2, card_erase_of_mem x.1.2, U.2]; omega⟩)
 have hsum_eq : (∑ x ∈ S, (cSgn U.1 x.1.1 * cSgn (U.1.erase x.1.1) x.2.1) •
    lRes (cechProdDvd g (erase_subset x.1.1 U.1)) M
     (lRes (cechProdDvd g (erase_subset x.2.1 (U.1.erase x.1.1))) M
      (c ⟨(U.1.erase x.1.1).erase x.2.1, by
       rw [card_erase_of_mem x.2.2, card_erase_of_mem x.1.2, U.2]; omega⟩))) = ∑ x ∈ S, term x :=
  sum_congr rfl fun x _ => congrArg (_ • ·) (LinearMap.congr_fun (lResC _ _ M) _)
 have hsum_eq' : ∑ x ∈ S, cSgn U.1 x.1.1 • cSgn (U.1.erase x.1.1) x.2.1 •
   lRes (cechProdDvd g (erase_subset x.1.1 U.1)) M
    (lRes (cechProdDvd g (erase_subset x.2.1 (U.1.erase x.1.1))) M
     (c ⟨(U.1.erase x.1.1).erase x.2.1, by
      rw [card_erase_of_mem x.2.2, card_erase_of_mem x.1.2, U.2]; omega⟩)) =
   ∑ x ∈ S, term x :=
  (sum_congr rfl fun x _ => (mul_smul _ _ _).symm).trans hsum_eq
 have hzsum : ∀ {α : Type} (n : ℤ) (A : Finset α)
   (f : α → LocalizedModule (powers (cPrd g U.1)) M),
   n • ∑ x ∈ A, f x = ∑ x ∈ A, n • f x := fun n A f =>
  cons_induction (by rw [sum_empty, sum_empty, zsmul_zero])
   (fun a B ha ih => by rw [sum_cons ha, sum_cons ha, zsmul_add, ih]) A
 have hsig : (∑ j ∈ U.1.attach, cSgn U.1 j.1 • ∑ k ∈ (U.1.erase j.1).attach, cSgn (U.1.erase j.1) k.1 •
    lRes (cechProdDvd g (erase_subset j.1 U.1)) M
     (lRes (cechProdDvd g (erase_subset k.1 (U.1.erase j.1))) M
      (c ⟨(U.1.erase j.1).erase k.1, by
       rw [card_erase_of_mem k.2, card_erase_of_mem j.2, U.2]; omega⟩))) =
   ∑ x ∈ S, term x :=
  ((sum_congr rfl fun j _ => hzsum (cSgn U.1 j.1) _ _).trans
   (sum_sigma' U.1.attach (fun j => (U.1.erase j.1).attach) _)).trans hsum_eq'
 exact hsig.trans (by
 let swap : (Σ j : {x // x ∈ U.1}, {y // y ∈ U.1.erase j.1}) → (Σ j : {x // x ∈ U.1}, {y // y ∈ U.1.erase j.1}) := fun x =>
  ⟨⟨x.2.1, Finset.mem_of_mem_erase x.2.2⟩, ⟨x.1.1, mem_erase.mpr ⟨(mem_erase.mp x.2.2).1.symm, x.1.2⟩⟩⟩
 have hsign : ∀ a b : Fin m, a ∈ U.1 → b ∈ U.1 → b < a → cSgn U.1 a * cSgn (U.1.erase a) b + cSgn U.1 b * cSgn (U.1.erase b) a = 0 := fun a b _ hb hba => by
  have hf1 : (U.1.erase a).filter (· < b) = U.1.filter (· < b) := by
   ext z; simp only [mem_filter, mem_erase]; exact ⟨fun ⟨⟨_, hz⟩, hzb⟩ => ⟨hz, hzb⟩,
    fun ⟨hz, hzb⟩ => ⟨⟨ne_of_lt (lt_trans hzb hba), hz⟩, hzb⟩⟩
  have hf2 : U.1.filter (· < a) = insert b ((U.1.erase b).filter (· < a)) := by
   ext z; simp only [mem_filter, mem_insert, mem_erase]
   refine ⟨fun ⟨hz, hza⟩ => ?_, fun h => ?_⟩
   · by_cases hzb : z = b
     · exact Or.inl hzb
     · exact Or.inr ⟨⟨hzb, hz⟩, hza⟩
   · rcases h with rfl | ⟨⟨_, hz⟩, hza⟩
     · exact ⟨hb, hba⟩
     · exact ⟨hz, hza⟩
  simp only [cSgn, hf1, hf2]; rw [Finset.card_insert_of_notMem (by simp), pow_succ]; ring
 refine Finset.sum_involution (fun x _ => swap x) (fun x _ => ?_)
  (fun x _ _ h => (mem_erase.mp x.2.2).1
   (congrArg (fun z : Σ j : {x // x ∈ U.1}, {y // y ∈ U.1.erase j.1} => z.1.1) h))
  (fun x _ => mem_sigma.mpr ⟨Finset.mem_attach _ _, Finset.mem_attach _ _⟩)
  (fun x _ => by cases x; rfl)
 have hne : x.2.1 ≠ x.1.1 := (mem_erase.mp x.2.2).1
 have herase : (U.1.erase x.2.1).erase x.1.1 = (U.1.erase x.1.1).erase x.2.1 := erase_right_comm
 have hloc : lRes (cechProdDvd g
    (Set.Subset.trans (erase_subset x.1.1 _) (erase_subset x.2.1 U.1))) M
    (c ⟨(U.1.erase x.2.1).erase x.1.1, by
     rw [herase, card_erase_of_mem x.2.2, card_erase_of_mem x.1.2, U.2]; omega⟩) =
   lRes (cechProdDvd g
    (Set.Subset.trans (erase_subset x.2.1 _) (erase_subset x.1.1 U.1))) M
    (c ⟨(U.1.erase x.1.1).erase x.2.1, by
     rw [card_erase_of_mem x.2.2, card_erase_of_mem x.1.2, U.2]; omega⟩) := by
  have hlc : ∀ (A B : CIdx m p), A = B → ∀ (hA : cPrd g A.1 ∣ cPrd g U.1) (hB : cPrd g B.1 ∣ cPrd g U.1), lRes hA M (c A) = lRes hB M (c B) := by rintro _ _ rfl _ _; rfl
  exact hlc ⟨(U.1.erase x.2.1).erase x.1.1, _⟩ ⟨(U.1.erase x.1.1).erase x.2.1, _⟩
   (Subtype.ext herase) _ _
 dsimp only [term, swap]; rw [hloc, ← add_smul]
 have hs0 : cSgn U.1 x.1.1 * cSgn (U.1.erase x.1.1) x.2.1 + cSgn U.1 x.2.1 * cSgn (U.1.erase x.2.1) x.1.1 = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hsign x.1.1 x.2.1 x.1.2 (Finset.mem_of_mem_erase x.2.2) hlt
  · rw [add_comm]; exact hsign x.2.1 x.1.1 (Finset.mem_of_mem_erase x.2.2) x.1.2 hgt
 rw [hs0, zero_smul]
)
def cechCO {R : Type} [CommRing R] {m : ℕ}
  (g : Fin m → R) (M : ModuleCat.{0} R) : CochainComplex (ModuleCat.{0} R) ℕ :=
 CochainComplex.of (fun p => ModuleCat.of R (CTrm g p M))
  (fun p => ofHom (cechD g p M))
  (fun p => hom_ext (cechDiff_comp_eq_zero g p M))
def cechFn {R : Type} [CommRing R] {m : ℕ}
  (g : Fin m → R) : ModuleCat.{0} R ⥤ CochainComplex (ModuleCat.{0} R) ℕ where
 obj M := cechCO g M
 map f :=
  { f := fun p => ofHom
     { toFun := fun c A => locFM (cPrd g A.1) f.hom (c A)
       map_add' := fun c₁ c₂ => funext fun A => map_add _ (c₁ A) (c₂ A)
       map_smul' := fun r c => funext fun A => map_smul _ r (c A) }
    comm' := fun p q hpq => by
     have hq : p + 1 = q := hpq
     subst hq
     apply hom_ext; apply LinearMap.ext; intro c; funext B
     simp only [cechCO, CochainComplex.of_d]
     change cechD g p _ (fun A => locFM (cPrd g A.1) f.hom (c A)) B = locFM (cPrd g B.1) f.hom (cechD g p _ c B)
     dsimp only [cechD, coe_mk, AddHom.coe_mk]
     rw [map_sum]; refine sum_congr rfl fun j _ => ?_
     rw [map_zsmul, locRes_natural] }
 map_id M := by
  apply HomologicalComplex.Hom.ext; funext p
  apply hom_ext; apply LinearMap.ext; intro c; funext A
  change locFM (cPrd g A.1) (ModuleCat.Hom.hom (𝟙 M)) (c A) = c A
  induction (c A) using induction_on with
  | h x s => rw [locFMk]; rfl
 map_comp f₁ f₂ := by
  apply HomologicalComplex.Hom.ext; funext p
  apply hom_ext; apply LinearMap.ext; intro c; funext A
  change locFM (cPrd g A.1) (f₁ ≫ f₂).hom (c A) = locFM (cPrd g A.1) f₂.hom (locFM (cPrd g A.1) f₁.hom (c A))
  induction (c A) using induction_on with
  | h x s => rw [locFMk, locFMk, locFMk]; rfl
instance instAdditiveCechComplexFunctor {R : Type} [CommRing R] {m : ℕ}
  (g : Fin m → R) : (cechFn g).Additive where
 map_add {M N} f₁ f₂ := by
  apply HomologicalComplex.Hom.ext; funext p
  apply hom_ext; apply LinearMap.ext; intro c; funext A
  change locFM (cPrd g A.1) (f₁ + f₂).hom (c A) = locFM (cPrd g A.1) f₁.hom (c A) + locFM (cPrd g A.1) f₂.hom (c A)
  induction (c A) using induction_on with
  | h x s =>
   rw [locFMk, locFMk, locFMk, mk_add_mk]; exact mk_eq.mpr ⟨1, by
    simp [smul_def, smul_add, mul_smul]⟩
theorem cechMapSE {R : Type} [CommRing R] {m : ℕ}
  (g : Fin m → R) {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) :
  (S.map (cechFn g)).ShortExact := by
 rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]; intro p
 have hmono : Function.Injective S.f.hom := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
 have hepi : Function.Surjective S.g.hom := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
 have hex := (moduleCat_exact_iff S).mp hS.exact
 refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
 · rw [moduleCat_exact_iff]
   intro c hc
   have hA : ∀ A : CIdx m p, ∃ x : LocalizedModule (powers (cPrd g A.1)) S.X₁, locFM (cPrd g A.1) S.f.hom x = c A := fun A => by
    have h0 : locFM (cPrd g A.1) S.g.hom (c A) = 0 := congrFun hc A
    induction hca : c A using induction_on with
    | h y s =>
     rw [hca, locFMk, ← zero_mk 1] at h0
     obtain ⟨t, ht⟩ := mk_eq.mp h0
     simp only [one_smul, smul_zero, smul_def, ← map_smul] at ht
     obtain ⟨x, hx⟩ := hex (t.1 • y) ht
     refine ⟨LocalizedModule.mk x (t * s), ?_⟩
     rw [locFMk, hx]; exact mk_eq.mpr ⟨1, by
      simp only [smul_def, coe_mul, one_smul, ← mul_smul]
      congr 1; ring⟩
   exact ⟨fun A => (hA A).choose, funext fun A => (hA A).choose_spec⟩
 · rw [ModuleCat.mono_iff_injective]
   intro c₁ c₂ h; funext A
   have hA : locFM (cPrd g A.1) S.f.hom (c₁ A - c₂ A) = 0 := by
    rw [map_sub, sub_eq_zero]; exact congrFun h A
   rw [← sub_eq_zero]
   induction hd : c₁ A - c₂ A using induction_on with
   | h x s =>
    rw [hd, locFMk] at hA; rw [← zero_mk 1] at hA
    obtain ⟨t, ht⟩ := mk_eq.mp hA
    simp only [one_smul, smul_zero, smul_def, ← map_smul] at ht
    have htx : t.1 • x = 0 := hmono (ht.trans S.f.hom.map_zero.symm)
    rw [← zero_mk 1]; exact mk_eq.mpr ⟨t, by
     simp only [smul_def, one_smul, smul_zero, htx]⟩
 · rw [ModuleCat.epi_iff_surjective]
   intro c
   have hA : ∀ A : CIdx m p, ∃ y : LocalizedModule (powers (cPrd g A.1)) S.X₂, locFM (cPrd g A.1) S.g.hom y = c A := fun A => by
    induction (c A) using induction_on with
    | h z s =>
     obtain ⟨y, rfl⟩ := hepi z
     exact ⟨LocalizedModule.mk y s, locFMk _ S.g.hom y s⟩
   exact ⟨fun A => (hA A).choose, funext fun A => (hA A).choose_spec⟩
def cech0Eqv {R : Type} [CommRing R] {m : ℕ}
  (g : Fin m → R) (M : Type) [AddCommGroup M] [Module R M] :
  CTrm g 0 M ≃ₗ[R] M where
 toFun c := liftOn (c ⟨∅, Finset.card_empty⟩) (fun p => p.1) (fun p₁ p₂ h => by
   obtain ⟨t, ht⟩ := h
   have h1 : ∀ s : powers (cPrd g ∅), s.1 = 1 := fun s => by
    obtain ⟨k, hk⟩ := s.2; rw [← hk]; simp [cPrd]
   simpa [smul_def, h1 t, h1 p₁.2, h1 p₂.2] using ht)
 map_add' c₁ c₂ := by
  change liftOn (c₁ _ + c₂ _) _ _ = _
  induction (c₁ ⟨∅, Finset.card_empty⟩) using induction_on with
  | h x₁ s₁ =>
   induction (c₂ ⟨∅, Finset.card_empty⟩) using induction_on with
   | h x₂ s₂ =>
    have hs1 : s₁.1 = 1 := by obtain ⟨k, hk⟩ := s₁.2; rw [← hk]; simp [cPrd]
    have hs2 : s₂.1 = 1 := by obtain ⟨k, hk⟩ := s₂.2; rw [← hk]; simp [cPrd]
    simp only [mk_add_mk, liftOn_mk, smul_def, hs1, hs2, one_smul]
 map_smul' r c := by
  change (r • c ⟨∅, Finset.card_empty⟩).liftOn _ _ = r • (c ⟨∅, Finset.card_empty⟩).liftOn _ _
  induction (c ⟨∅, Finset.card_empty⟩) using induction_on with
  | h x s => simp only [smul'_mk, liftOn_mk]
 invFun x _ := LocalizedModule.mk x 1
 left_inv c := funext fun A => by
  have hA : A = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp A.2)
  subst hA
  change LocalizedModule.mk ((c ⟨∅, Finset.card_empty⟩).liftOn _ _) 1 = c ⟨∅, Finset.card_empty⟩
  induction (c ⟨∅, Finset.card_empty⟩) using induction_on with
  | h x s =>
   have hs : s = 1 := Subtype.ext (by obtain ⟨k, hk⟩ := s.2; rw [← hk]; simp [cPrd])
   subst hs; rfl
 right_inv _ := rfl
theorem cD0Iff {R : Type} [CommRing R] {m : ℕ}
  (g : Fin m → R) (M : Type) [AddCommGroup M] [Module R M] (c : CTrm g 0 M) :
  cechD g 0 M c = 0 ↔
   cech0Eqv g M c ∈ iTors (Ideal.span (Set.range g)) M := by
 set x : M := cech0Eqv g M c
 have hc : c = (cech0Eqv g M).symm x := ((cech0Eqv g M).symm_apply_apply c).symm
 have hsingle : ∀ j : Fin m, cechD g 0 M c ⟨{j}, Finset.card_singleton j⟩ = LocalizedModule.mk x (1 : powers (cPrd g {j})) := fun j => by
  rw [hc]
  have hatt : ({j} : Finset (Fin m)).attach = {⟨j, Finset.mem_singleton_self j⟩} := by
   ext a; exact ⟨fun _ => mem_singleton.mpr (Subtype.ext (mem_singleton.mp a.2)),
    fun _ => Finset.mem_attach _ _⟩
  change ∑ a ∈ ({j} : Finset (Fin m)).attach, _ = _
  rw [hatt, sum_singleton]
  have hfilt : (({j} : Finset (Fin m)).filter (· < j)) = ∅ := by
   ext a; simp only [mem_filter, mem_singleton, notMem_empty, iff_false]
   rintro ⟨rfl, h⟩; exact lt_irrefl _ h
  simp only [cSgn, hfilt, Finset.card_empty, pow_zero, one_smul]
  have h1eq : (1 : powers (cPrd g (({j} : Finset (Fin m)).erase j))) = ⟨(cPrd g (({j} : Finset (Fin m)).erase j)) ^ 0, pMem _ 0⟩ := Subtype.ext (pow_zero _).symm
  change lRes _ M (LocalizedModule.mk x 1) = _
  rw [h1eq, lResM _ (show cPrd g {j} = cPrd g (({j} : Finset (Fin m)).erase j) * g j
   by simp [cPrd]) M x 0, pow_zero, one_smul]
  exact congrArg (LocalizedModule.mk x) (Subtype.ext (pow_zero _))
 refine ⟨fun h0 => ?_, fun ⟨t, ht⟩ => funext fun B => ?_⟩
 · have hkill : ∀ j : Fin m, ∃ k : ℕ, (g j ^ k) • x = 0 := fun j => by
    have hj : LocalizedModule.mk x (1 : powers (cPrd g {j})) = 0 := by
     rw [← hsingle j, h0]; rfl
    rw [← zero_mk 1] at hj
    obtain ⟨t, hk⟩ := mk_eq.mp hj
    obtain ⟨k, htk⟩ := t.2
    exact ⟨k, by
     simp only [smul_def, one_smul, smul_zero] at hk
     rwa [← htk, show cPrd g {j} = g j by simp [cPrd]] at hk⟩
   choose kj hkj using hkill
   let K : ℕ := univ.sup kj
   let J := Ideal.span (Set.range g)
   have hgen : ∀ (d : ℕ) (f : Fin d → Fin m), m * K < d → (∏ i : Fin d, g (f i)) • x = 0 := by
    intro d f hd
    by_contra hne
    have hlt : ∀ j : Fin m, (univ.filter (fun i : Fin d => f i = j)).card ≤ K := by
     intro j; by_contra hgt
     have hkj_le : kj j ≤ (univ.filter (fun i : Fin d => f i = j)).card := le_trans (Finset.le_sup (mem_univ j)) (Nat.lt_of_not_ge hgt).le
     have hdvd : g j ^ kj j ∣ ∏ i : Fin d, g (f i) := dvd_trans (pow_dvd_pow (g j) hkj_le) (by
       have hpeq : g j ^ (univ.filter (fun i : Fin d => f i = j)).card = ∏ i ∈ univ.filter (fun i : Fin d => f i = j), g (f i) := by
        rw [← Finset.prod_const]; exact prod_congr rfl fun i hi => congrArg g ((mem_filter.mp hi).2).symm
       rw [hpeq]; exact prod_dvd_prod_of_subset _ _ (fun i => g (f i)) (subset_univ _))
     obtain ⟨q, hq⟩ := hdvd
     exact hne (by rw [hq, mul_comm, mul_smul, hkj j, smul_zero])
    have hcard : d = ∑ j : Fin m, (univ.filter (fun i : Fin d => f i = j)).card := by
     simp [Finset.sum_card_fiberwise_eq_card_filter]
    have hle : d ≤ m * K := hcard ▸ le_trans (Finset.sum_le_sum fun j _ => hlt j) (by simp)
    omega
   let Ann : Ideal R :=
    { carrier := {a : R | a • x = 0}
      zero_mem' := zero_smul R x
      add_mem' := fun {a b} (ha : a • x = 0) (hb : b • x = 0) => by
       change (a + b) • x = 0; rw [add_smul, ha, hb, add_zero]
      smul_mem' := fun c {a} (ha : a • x = 0) => by
       change (c • a) • x = 0; rw [smul_eq_mul, mul_smul, ha, smul_zero] }
   have hsub : ∀ (d : ℕ) (u : R), u ∈ J ^ d → ∀ (e : ℕ) (f : Fin e → Fin m), m * K < d + e → (u * ∏ i : Fin e, g (f i)) ∈ Ann := by
    intro d
    induction d with
    | zero =>
     intro u _ e f hde
     change (u * _) • x = 0; rw [mul_smul, hgen e f (by omega), smul_zero]
    | succ d ihd =>
     intro u hu e f hde; rw [pow_succ'] at hu
     refine Submodule.mul_induction_on hu (fun a ha b hb => ?_) (fun v₁ v₂ h₁ h₂ => ?_)
     · refine span_induction
        (p := fun a _ => (a * b * ∏ i : Fin e, g (f i)) ∈ Ann) ?_ ?_ ?_ ?_ ha
       · rintro _ ⟨j, rfl⟩
         have heq : g j * b * ∏ i : Fin e, g (f i) = b * ∏ i : Fin (e + 1), g (Fin.cases j f i) := by
          rw [Fin.prod_univ_succ, Fin.cases_zero]; simp only [Fin.cases_succ]; ring
         rw [heq]; exact ihd b hb (e + 1) (Fin.cases j f) (by omega)
       · simp
       · intro a₁ a₂ _ _ h₁ h₂; rw [add_mul, add_mul]; exact Ann.add_mem h₁ h₂
       · intro c a₁ _ h₁
         have hc' : c • a₁ * b * ∏ i : Fin e, g (f i) = c • (a₁ * b * ∏ i : Fin e, g (f i)) := by simp [smul_eq_mul, mul_assoc]
         rw [hc']; exact Ann.smul_mem c h₁
     · rw [add_mul]; exact Ann.add_mem h₁ h₂
   refine ⟨m * K + 1, fun r hr => ?_⟩
   have h1 : (r * ∏ i : Fin 0, g (Fin.elim0 i)) • x = 0 := hsub (m * K + 1) r hr 0 Fin.elim0 (by omega)
   simpa using h1
 · obtain ⟨j, hjB⟩ := Finset.card_eq_one.mp B.2
   have hBeq : B = ⟨{j}, Finset.card_singleton j⟩ := Subtype.ext hjB
   rw [hBeq, hsingle j]
   change LocalizedModule.mk x 1 = (0 : LocalizedModule (powers (cPrd g {j})) M)
   rw [← zero_mk (1 : powers (cPrd g {j}))]
   let s0 : powers (cPrd g {j}) := ⟨cPrd g {j} ^ t, pMem (cPrd g {j}) t⟩
   refine mk_eq.mpr ⟨s0, ?_⟩
   change cPrd g {j} ^ t • (1 : R) • x = cPrd g {j} ^ t • (1 : R) • 0
   rw [one_smul, smul_zero, smul_zero, show cPrd g {j} = g j by simp [cPrd]]
   exact ht (g j ^ t) (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self j)) t)
def cechCF {R : Type} [CommRing R] {m : ℕ}
  (g : Fin m → R) (i : ℕ) : ModuleCat.{0} R ⥤ ModuleCat.{0} R :=
 cechFn g ⋙
  HomologicalComplex.homologyFunctor (ModuleCat.{0} R) (ComplexShape.up ℕ) i
def cech0Iso {R : Type} [CommRing R] {m : ℕ}
  (g : Fin m → R) :
  cechCF g 0 ≅ torsFun (Ideal.span (Set.range g)) := by
 let I := Ideal.span (Set.range g)
 let appInv (M : ModuleCat.{0} R) :
   (torsFun I).obj M ⟶ (cechCF g 0).obj M :=
  let K := cechCO g M
  let ι : (torsFun I).obj M ⟶ K.X 0 := ofHom
   { toFun := fun x => (cech0Eqv g M).symm x.1
     map_add' := fun x y => map_add _ x.1 y.1
     map_smul' := fun r x => map_smul _ r x.1 }
  have h0 : ι ≫ K.d 0 1 = 0 := by
   ext x; exact (cD0Iff g M ((cech0Eqv g M).symm x.1)).mpr
    (by simpa using x.2)
  K.liftCycles ι 1 (by simp) h0 ≫ K.homologyπ 0
 have happ_iso : ∀ M : ModuleCat.{0} R, IsIso (appInv M) := fun M => by
  let K := cechCO g M
  letI : IsIso (K.homologyπ 0) := CochainComplex.isIso_homologyπ₀ K
  let ι : (torsFun I).obj M ⟶ K.X 0 := ofHom
   { toFun := fun x => (cech0Eqv g M).symm x.1
     map_add' := fun x y => map_add _ x.1 y.1
     map_smul' := fun r x => map_smul _ r x.1 }
  have h0 : ι ≫ K.d 0 1 = 0 := by
   apply hom_ext; apply LinearMap.ext; intro x; exact (cD0Iff g M ((cech0Eqv g M).symm x.1)).mpr
    (by simpa using x.2)
  suffices hL : IsIso (K.liftCycles ι 1 (by simp) h0) from
   @CategoryTheory.IsIso.comp_isIso' _ _ _ _ _ _ _ hL (CochainComplex.isIso_homologyπ₀ K)
  rw [ConcreteCategory.isIso_iff_bijective]
  have hmono_i : Function.Injective (K.iCycles 0).hom := (ModuleCat.mono_iff_injective (K.iCycles 0)).mp inferInstance
  have hli : ∀ z : (torsFun (Ideal.span (Set.range g))).obj M, (K.iCycles 0).hom ((K.liftCycles ι 1 (by simp) h0).hom z) = ι.hom z := fun z =>
   congrArg (fun k => k.hom z) (K.liftCycles_i ι 1 (by simp) h0)
  refine ⟨fun x₁ x₂ h => Subtype.ext ?_, fun c => ?_⟩
  · have h1 := congrArg (fun z => cech0Eqv g M ((K.iCycles 0).hom z)) h
    rw [hli x₁, hli x₂] at h1; exact ((cech0Eqv g M).apply_symm_apply x₁.1).symm.trans
     (h1.trans ((cech0Eqv g M).apply_symm_apply x₂.1))
  · have hc0 : cechD g 0 M ((K.iCycles 0).hom c) = 0 := congrArg (fun k => k.hom c) (K.iCycles_d 0 1)
    have ht := (cD0Iff g M _).mp hc0
    refine ⟨⟨cech0Eqv g M ((K.iCycles 0).hom c), ht⟩, hmono_i ?_⟩
    exact (hli _).trans ((cech0Eqv g M).symm_apply_apply ((K.iCycles 0).hom c))
 exact (NatIso.ofComponents
  (fun M => @CategoryTheory.asIso _ _ _ _ (appInv M) (happ_iso M))
  (fun {M N} f => by
   have hnat := HomologicalComplex.homologyπ_naturality ((cechFn g).map f) 0
   refine (assoc ((torsFun I).map f) _ _).symm.trans
    (((assoc _ _ ((cechCF g 0).map f)).trans
     ((congrArg (_ ≫ ·) hnat).trans (assoc _ _ _).symm)).symm ▸
    congrArg (· ≫ _) ?_)
   refine (cancel_mono ((cechCO g N).iCycles 0)).mp ?_
   apply Eq.trans ((assoc _ _ _).trans
    (congrArg (_ ≫ ·) (HomologicalComplex.liftCycles_i (cechCO g N) _ 1 _ _)))
   symm
   apply Eq.trans ((assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (HomologicalComplex.cyclesMap_i ((cechFn g).map f) 0)).trans
     ((assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (HomologicalComplex.liftCycles_i (cechCO g M) _ 1 _ _)))))
   apply hom_ext; apply LinearMap.ext; intro x; funext A
   exact locFMk _ f.hom x.1 1
  )).symm
def locMulEqv {R : Type} [CommRing R] (a b : R)
  (M : Type) [AddCommGroup M] [Module R M] :
  LocalizedModule (powers (a * b)) M ≃ₗ[R]
   LocalizedModule (powers a) (LocalizedModule (powers b) M) where
 toFun := fun z => liftOn z (fun p =>
   let k := p.2.2.choose
   LocalizedModule.mk (LocalizedModule.mk p.1 ⟨b ^ k, pMem _ k⟩) ⟨a ^ k, pMem _ k⟩)
  (fun p₁ p₂ heq => by
   obtain ⟨⟨_, r, rfl⟩, hr⟩ := heq
   set k₁ := p₁.2.2.choose
   set k₂ := p₂.2.2.choose
   have hk₁ : (a * b) ^ k₁ = p₁.2.1 := p₁.2.2.choose_spec
   have hk₂ : (a * b) ^ k₂ = p₂.2.1 := p₂.2.2.choose_spec
   refine mk_eq.mpr ⟨⟨a ^ r, pMem _ r⟩, ?_⟩
   simp only [smul_def, smul'_mk]
   refine mk_eq.mpr ⟨⟨b ^ r, pMem _ r⟩, ?_⟩
   simp only [smul_def, ← mul_smul]
   have hr' : ((a * b) ^ r * (a * b) ^ k₂) • p₁.1 = ((a * b) ^ r * (a * b) ^ k₁) • p₂.1 := by
    simpa [smul_def, ← mul_smul, hk₁, hk₂] using hr
   have hL : b ^ r * (b ^ k₂ * (a ^ r * a ^ k₂)) = (a * b) ^ r * (a * b) ^ k₂ := by ring
   have hR : b ^ r * (b ^ k₁ * (a ^ r * a ^ k₁)) = (a * b) ^ r * (a * b) ^ k₁ := by ring
   rw [hL, hR, hr'])
 map_add' x y := by
  induction x using induction_on with
  | h m₁ s₁ =>
   induction y using induction_on with
   | h m₂ s₂ =>
    rw [mk_add_mk]; simp only [liftOn_mk, mk_add_mk, smul_def, smul'_mk, coe_mul]
    set k₁ := s₁.2.choose
    set k₂ := s₂.2.choose
    set k₁₂ := (s₁ * s₂).2.choose
    have hk₁ : (a * b) ^ k₁ = s₁.1 := s₁.2.choose_spec
    have hk₂ : (a * b) ^ k₂ = s₂.1 := s₂.2.choose_spec
    have hk₁₂ : (a * b) ^ k₁₂ = s₁.1 * s₂.1 := (s₁ * s₂).2.choose_spec
    refine mk_eq.mpr ⟨1, ?_⟩
    simp only [smul_def, one_smul, smul'_mk, mk_add_mk]
    refine mk_eq.mpr ⟨1, ?_⟩
    simp only [smul_def, coe_mul, one_smul, smul_add, ← mul_smul]
    have h12 : (a * b) ^ k₁₂ = (a * b) ^ (k₁ + k₂) := by rw [hk₁₂, pow_add, hk₁, hk₂]
    congr 1
    · congr 1
      calc
       b ^ k₁ * b ^ k₂ * (a ^ k₁ * a ^ k₂ * s₂.1)
        = (a * b) ^ (k₁ + k₂) * s₂.1 := by ring
       _ = (a * b) ^ k₁₂ * (a * b) ^ k₂ := by rw [← h12, ← hk₂]
       _ = b ^ k₁₂ * (a ^ k₁₂ * (b ^ k₂ * a ^ k₂)) := by ring
    · congr 1
      calc
       b ^ k₁ * b ^ k₂ * (a ^ k₁ * a ^ k₂ * s₁.1)
        = (a * b) ^ (k₁ + k₂) * s₁.1 := by ring
       _ = (a * b) ^ k₁₂ * (a * b) ^ k₁ := by rw [← h12, ← hk₁]
       _ = b ^ k₁₂ * (a ^ k₁₂ * (b ^ k₁ * a ^ k₁)) := by ring
 map_smul' r x := by
  induction x using induction_on with
  | h m s =>
   simp only [smul'_mk, liftOn_mk, RingHom.id_apply, smul_comm]
 invFun := fun z => liftOn z (fun q =>
   liftOn q.1 (fun p =>
    let ka := q.2.2.choose
    let kb := p.2.2.choose
    LocalizedModule.mk ((b ^ ka * a ^ kb) • p.1)
     ⟨(a * b) ^ (ka + kb), pMem _ (ka + kb)⟩)
   (fun p₁ p₂ hp => by
    obtain ⟨⟨_, rb, rfl⟩, hrb⟩ := hp
    set ka := q.2.2.choose
    set kb₁ := p₁.2.2.choose
    set kb₂ := p₂.2.2.choose
    have hrb' : (b ^ rb * b ^ kb₂) • p₁.1 = (b ^ rb * b ^ kb₁) • p₂.1 := by
     have hk1 : b ^ kb₁ = p₁.2.1 := p₁.2.2.choose_spec
     have hk2 : b ^ kb₂ = p₂.2.1 := p₂.2.2.choose_spec
     simpa only [smul_def, ← mul_smul, ← hk1, ← hk2] using hrb
    refine mk_eq.mpr ⟨⟨(a * b) ^ rb, pMem _ rb⟩, ?_⟩
    simp only [smul_def]; rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
    have hL : (a * b) ^ rb * (a * b) ^ (ka + kb₂) * (b ^ ka * a ^ kb₁) = (a ^ (rb + ka + kb₁ + kb₂) * b ^ (2 * ka)) * (b ^ rb * b ^ kb₂) := by ring
    have hR : (a * b) ^ rb * (a * b) ^ (ka + kb₁) * (b ^ ka * a ^ kb₂) = (a ^ (rb + ka + kb₁ + kb₂) * b ^ (2 * ka)) * (b ^ rb * b ^ kb₁) := by ring
    rw [hL, hR, mul_smul, hrb', ← mul_smul]))
  (fun q₁ q₂ hq => by
   obtain ⟨⟨_, ra, rfl⟩, hra⟩ := hq
   set ka₁ := q₁.2.2.choose
   set ka₂ := q₂.2.2.choose
   induction h1 : q₁.1 using induction_on with
   | h m₁ sb₁ =>
    induction h2 : q₂.1 using induction_on with
    | h m₂ sb₂ =>
     rw [h1, h2] at hra; simp only [smul_def, smul'_mk] at hra
     obtain ⟨⟨_, rb, rfl⟩, hrb⟩ := mk_eq.mp hra
     set kb₁ := sb₁.2.choose
     set kb₂ := sb₂.2.choose
     have hka₁ : a ^ ka₁ = q₁.2.1 := q₁.2.2.choose_spec
     have hka₂ : a ^ ka₂ = q₂.2.1 := q₂.2.2.choose_spec
     have hkb₁ : b ^ kb₁ = sb₁.1 := sb₁.2.choose_spec
     have hkb₂ : b ^ kb₂ = sb₂.1 := sb₂.2.choose_spec
     have hrb' : (b ^ rb * b ^ kb₂ * (a ^ ra * a ^ ka₂)) • m₁ = (b ^ rb * b ^ kb₁ * (a ^ ra * a ^ ka₁)) • m₂ := by
      simp only [smul_def, ← hka₁, ← hka₂, ← hkb₁, ← hkb₂] at hrb; simpa only [← mul_smul, mul_assoc] using hrb
     simp only [liftOn_mk]
     refine mk_eq.mpr ⟨⟨(a * b) ^ (ra + rb), pMem _ (ra + rb)⟩, ?_⟩
     simp only [smul_def]; rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul]
     change ((a * b) ^ (ra + rb) * (a * b) ^ (ka₂ + kb₂) * (b ^ ka₁ * a ^ kb₁)) • m₁ = ((a * b) ^ (ra + rb) * (a * b) ^ (ka₁ + kb₁) * (b ^ ka₂ * a ^ kb₂)) • m₂
     have hL : (a * b) ^ (ra + rb) * (a * b) ^ (ka₂ + kb₂) * (b ^ ka₁ * a ^ kb₁) = (a ^ (rb + kb₁ + kb₂) * b ^ (ra + ka₁ + ka₂)) * (b ^ rb * b ^ kb₂ * (a ^ ra * a ^ ka₂)) := by ring
     have hR : (a * b) ^ (ra + rb) * (a * b) ^ (ka₁ + kb₁) * (b ^ ka₂ * a ^ kb₂) = (a ^ (rb + kb₁ + kb₂) * b ^ (ra + ka₁ + ka₂)) * (b ^ rb * b ^ kb₁ * (a ^ ra * a ^ ka₁)) := by ring
     rw [hL, hR, mul_smul, hrb', ← mul_smul])
 left_inv x := by
  induction x using induction_on with
  | h m s =>
   simp only [liftOn_mk]
   set k := s.2.choose
   set ka := (pMem _ k : a ^ k ∈ powers a).choose
   set kb := (pMem _ k : b ^ k ∈ powers b).choose
   refine mk_eq.mpr ⟨1, ?_⟩
   simp only [smul_def, one_smul, ← mul_smul]; congr 1
   calc
    s.1 * (b ^ ka * a ^ kb) = a ^ k * b ^ k * b ^ ka * a ^ kb := by
      rw [← s.2.choose_spec]; ring
    _ = (a * b) ^ (ka + kb) := by
      rw [← (pMem _ k : a ^ k ∈ powers a).choose_spec, ← (pMem _ k : b ^ k ∈ powers b).choose_spec]; ring
 right_inv y := by
  induction y using induction_on with
  | h z sa =>
   induction z using induction_on with
   | h m sb =>
    simp only [liftOn_mk]
    set ka := sa.2.choose
    set kb := sb.2.choose
    set k := (pMem _ (ka + kb) : (a * b) ^ (ka + kb) ∈ powers (a * b)).choose
    refine mk_eq.mpr ⟨1, ?_⟩
    simp only [smul_def, one_smul, smul'_mk]
    refine mk_eq.mpr ⟨1, ?_⟩
    simp only [smul_def, one_smul, ← mul_smul]; congr 1
    calc
     sb.1 * (sa.1 * (b ^ ka * a ^ kb))
      = (a * b) ^ (ka + kb) := by rw [← sa.2.choose_spec, ← sb.2.choose_spec]; ring
     _ = b ^ k * a ^ k := by
      rw [← (pMem _ (ka + kb) : (a * b) ^ (ka + kb) ∈
       powers (a * b)).choose_spec]; ring
theorem locMulEquiv_mk {R : Type} [CommRing R] (a b : R)
  (M : Type) [AddCommGroup M] [Module R M] (m : M) (k : ℕ) :
  locMulEqv a b M (LocalizedModule.mk m ⟨(a * b) ^ k, pMem _ k⟩) = LocalizedModule.mk (LocalizedModule.mk m ⟨b ^ k, pMem _ k⟩) ⟨a ^ k, pMem _ k⟩ := by
 change LocalizedModule.mk (LocalizedModule.mk m _) _ = _
 set k' := (pMem _ k : (a * b) ^ k ∈ powers (a * b)).choose
 refine mk_eq.mpr ⟨1, ?_⟩
 simp only [smul_def, one_smul, smul'_mk]
 refine mk_eq.mpr ⟨1, ?_⟩
 simp only [smul_def, one_smul, ← mul_smul]; congr 1
 calc
  b ^ k * a ^ k = (a * b) ^ k := by ring
  _ = b ^ k' * a ^ k' := by
   rw [← (pMem _ k : (a * b) ^ k ∈ powers (a * b)).choose_spec]; ring
theorem locMulEquiv_res_left {R : Type} [CommRing R] {a₁ a₂ : R} (b : R)
  (h : a₁ ∣ a₂) (M : Type) [AddCommGroup M] [Module R M]
  (x : LocalizedModule (powers (a₁ * b)) M) :
  locMulEqv a₂ b M (lRes (mul_dvd_mul_right h b) M x) = lRes h (LocalizedModule (powers b) M) (locMulEqv a₁ b M x) := by
 induction x using induction_on with
 | h m s =>
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (⟨(a₁ * b) ^ k, pMem _ k⟩ : powers (a₁ * b)) = s := by
   obtain ⟨k, hk⟩ := s.2; exact ⟨k, Subtype.ext hk⟩
  rcases h with ⟨c, hc⟩
  rw [lResM _ (show a₂ * b = a₁ * b * c by rw [hc]; ring), locMulEquiv_mk, locMulEquiv_mk, lResM _ hc, smul'_mk]
theorem locMulEquiv_res_base {R : Type} [CommRing R] (a b : R)
  (M : Type) [AddCommGroup M] [Module R M]
  (x : LocalizedModule (powers a) M) :
  locMulEqv a b M (lRes (dvd_mul_right a b) M x) = locFM a (mkLinearMap (powers b) M) x := by
 induction x using induction_on with
 | h m s =>
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (⟨a ^ k, ⟨k, rfl⟩⟩ : powers a) = s := by
   obtain ⟨k, hk⟩ := s.2; exact ⟨k, Subtype.ext hk⟩
  rw [lResM _ rfl, locMulEquiv_mk, locFMk]; congr 1; exact mk_eq.mpr ⟨1, by simp [smul_def]⟩
theorem injLocPow {R : Type} [CommRing R] [IsNoetherianRing R]
    (s : R) (E : Type) [AddCommGroup E] [Module R E] [Module.Injective R E] :
    Module.Injective R (LocalizedModule (powers s) E) := by
  let S0 := powers s
  let Es := LocalizedModule S0 E
  refine Module.Baer.injective fun I φ => ?_
  obtain ⟨F, hF⟩ := IsNoetherian.noetherian I
  have hexk : ∀ a : F, ∃ (k : ℕ) (e : E), φ ⟨a.1, hF ▸ subset_span a.2⟩ = LocalizedModule.mk e ⟨s ^ k, pMem s k⟩ :=
    fun a => by
      induction φ ⟨a.1, hF ▸ subset_span a.2⟩ using induction_on with
      | h e t => obtain ⟨k, hk⟩ := t.2; exact ⟨k, e, congrArg (LocalizedModule.mk e) (Subtype.ext hk.symm)⟩
  choose kf ef hef using hexk
  let K : ℕ := univ.sup kf
  let eK (a : F) : E := s ^ (K - kf a) • ef a
  have heK : ∀ a : F, φ ⟨a.1, hF ▸ subset_span a.2⟩ = LocalizedModule.mk (eK a) ⟨s ^ K, pMem s K⟩ :=
    fun a => by
      have hle : kf a ≤ K := Finset.le_sup (mem_univ a)
      rw [hef a]; exact mk_eq.mpr ⟨1, by
        simp only [eK, smul_def, one_smul, ← mul_smul, ← pow_add,
          show kf a + (K - kf a) = K by omega]⟩
  have hsum_mk : ∀ (A : Finset F) (f : F → E) (m : ℕ), (∑ a ∈ A, (LocalizedModule.mk (f a) ⟨s ^ m, pMem s m⟩ : Es)) = LocalizedModule.mk (∑ a ∈ A, f a) ⟨s ^ m, pMem s m⟩ := fun A f m => by
    classical
    induction A using Finset.induction_on with
    | empty => simp [zero_mk]
    | insert a B ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, mk_add_mk]; exact mk_eq.mpr ⟨1, by simp [smul_def, smul_add, ← mul_smul]⟩
  let genI (a : F) : I := ⟨a.1, by rw [← hF]; exact subset_span a.2⟩
  let rel : (F → R) →ₗ[R] I :=
    { toFun := fun c => ∑ a : F, c a • genI a
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply] }
  have hrel_surj : Function.Surjective rel := fun y => by
    have hy : (y : R) ∈ Submodule.span R (F : Set R) := hF.symm ▸ y.2
    obtain ⟨c, hc⟩ := span_induction
      (p := fun x _ => ∃ c : F → R, ∑ a : F, c a * a.1 = x)
      (fun x hx => by
        classical
        exact ⟨fun a => if a = ⟨x, hx⟩ then 1 else 0, by simp⟩)
      ⟨0, by simp⟩
      (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ =>
        ⟨c₁ + c₂, by simp only [Pi.add_apply, add_mul, sum_add_distrib, h₁, h₂]⟩)
      (fun r _ _ ⟨c, h⟩ =>
        ⟨r • c, by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum, h]⟩) hy
    exact ⟨c, Subtype.ext (by
      simpa only [rel, genI, coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finset_sum, SetLike.val_smul, smul_eq_mul] using hc)⟩
  let evE : (F → R) →ₗ[R] E :=
    { toFun := fun c => ∑ a : F, c a • eK a
      map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply] }
  have hrel_kill : ∀ c ∈ ker rel, ∃ t : ℕ, s ^ t • evE c = 0 := fun c hc => by
    have h0 : φ (rel c) = 0 := by rw [LinearMap.mem_ker.mp hc, map_zero]
    simp only [rel, genI, coe_mk, AddHom.coe_mk, map_sum, map_smul, heK, smul'_mk] at h0; rw [hsum_mk, ← zero_mk 1] at h0
    obtain ⟨u, hu⟩ := mk_eq.mp h0
    obtain ⟨t, htu⟩ := u.2
    exact ⟨t, by simp only [smul_def, one_smul, smul_zero] at hu; rwa [← htu] at hu⟩
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (ker rel)
  choose tg htg using fun g : G => hrel_kill g.1 (hG ▸ subset_span g.2)
  let T : ℕ := univ.sup tg
  have hkill : ∀ c ∈ ker rel, s ^ T • evE c = 0 := fun c hc => by
    have hcG : c ∈ Submodule.span R (G : Set (F → R)) := hG.symm ▸ hc
    refine span_induction ?_ (by simp)
      (fun u v _ _ hu hv => by rw [map_add, smul_add, hu, hv, add_zero])
      (fun r u _ hu => by rw [map_smul, smul_comm, hu, smul_zero]) hcG
    intro z hz
    have hle : tg ⟨z, hz⟩ ≤ T := Finset.le_sup (mem_univ (⟨z, hz⟩ : G))
    rw [show T = (T - tg ⟨z, hz⟩) + tg ⟨z, hz⟩ by omega, pow_add, mul_smul, htg ⟨z, hz⟩, smul_zero]
  let φE : I →ₗ[R] E :=
    { toFun := fun y => s ^ T • evE (hrel_surj y).choose
      map_add' := fun y₁ y₂ => by
        rw [← smul_add, ← map_add, ← sub_eq_zero, ← smul_sub, ← map_sub]
        refine hkill _ (LinearMap.mem_ker.mpr ?_)
        rw [map_sub, map_add, (hrel_surj _).choose_spec, (hrel_surj _).choose_spec, (hrel_surj _).choose_spec, sub_self]
      map_smul' := fun r y => by
        rw [RingHom.id_apply, smul_comm r (s ^ T), ← sub_eq_zero, ← smul_sub, ← map_smul, ← map_sub]; exact hkill _ (LinearMap.mem_ker.mpr (by
          rw [map_sub, map_smul, (hrel_surj _).choose_spec, (hrel_surj _).choose_spec, sub_self])) }
  obtain ⟨ψ, hψ⟩ := Module.Baer.of_injective (inferInstance : Module.Injective R E) I φE
  refine ⟨{ toFun := fun r => LocalizedModule.mk (ψ r) ⟨s ^ (K + T), pMem s (K + T)⟩
            map_add' := fun r₁ r₂ => by
              rw [map_add, mk_add_mk]; exact mk_eq.mpr ⟨1, by simp [smul_def, smul_add, ← mul_smul]⟩
            map_smul' := fun a r => by
              rw [RingHom.id_apply, map_smul, smul'_mk] }, fun x hx => ?_⟩
  rw [coe_mk, AddHom.coe_mk, hψ x hx]
  set c := (hrel_surj ⟨x, hx⟩).choose
  have hc : φ (rel c) = φ ⟨x, hx⟩ := congrArg φ (hrel_surj ⟨x, hx⟩).choose_spec
  simp only [rel, genI, coe_mk, AddHom.coe_mk, map_sum, map_smul, heK, smul'_mk] at hc
  rw [hsum_mk] at hc; rw [← hc]; exact mk_eq.mpr ⟨1, by
    simp only [φE, evE, coe_mk, AddHom.coe_mk, smul_def, one_smul, ← mul_smul, pow_add]; rfl⟩
set_option maxHeartbeats 800000 in
theorem cechExInj {R : Type} [CommRing R] [IsNoetherianRing R] :
  ∀ {m : ℕ} (g : Fin m → R) (E : Type) [AddCommGroup E] [Module R E] [Module.Injective R E]
   (p : ℕ) (c : CTrm g (p + 1) E),
   cechD g (p + 1) E c = 0 → ∃ u : CTrm g p E, cechD g p E u = c
 | 0, _, _, _, _, _, p, _, _ =>
  ⟨fun A => by
    cases p with
    | zero => exact 0
    | succ _ => exact False.elim (by have := Finset.card_le_univ A.1; simp [A.2] at this),
   funext fun B => False.elim (by have := Finset.card_le_univ B.1; simp [B.2] at this)⟩
 | m + 1, g, E, _, _, _, p, c, hc => by
  let g' : Fin m → R := fun j => g j.castSucc
  let s : R := g (Fin.last m)
  let Es := LocalizedModule (powers s) E
  have _ : Module.Injective R Es := injLocPow s E
  let liftNo : ∀ {q : ℕ}, CIdx m q → CIdx (m + 1) q := fun A =>
   ⟨A.1.map Fin.castSuccEmb, by rw [Finset.card_map, A.2]⟩
  let liftYes : ∀ {q : ℕ}, CIdx m q → CIdx (m + 1) (q + 1) := fun A =>
   ⟨insert (Fin.last m) (A.1.map Fin.castSuccEmb), by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, A.2]⟩
  have hprodNo : ∀ A : Finset (Fin m), cPrd g (A.map Fin.castSuccEmb) = cPrd g' A := fun A => by simp [cPrd, g']
  have hprodYes : ∀ A : Finset (Fin m), cPrd g (insert (Fin.last m) (A.map Fin.castSuccEmb)) = cPrd g' A * s := fun A => by
   rw [cPrd, Finset.prod_insert (by simp), mul_comm]; simp [cPrd, g', s]
  let castLoc : ∀ {a b : R}, a = b → LocalizedModule (powers a) E ≃ₗ[R] LocalizedModule (powers b) E :=
   fun h =>
    { toFun := lRes (dvd_of_eq h) E
      map_add' := map_add _
      map_smul' := map_smul _
      invFun := lRes (dvd_of_eq h.symm) E
      left_inv := fun x => by
       change ((lRes _ E).comp (lRes _ E)) x = x; rw [lResC]
       induction x using induction_on with
       | h y t =>
        obtain ⟨k, rfl⟩ : ∃ k, (⟨_ ^ k, ⟨k, rfl⟩⟩ : powers _) = t := by
         obtain ⟨k, hk⟩ := t.2; exact ⟨k, Subtype.ext hk⟩
        rw [lResM _ (mul_one _).symm, one_pow, one_smul]
      right_inv := fun x => by
       change ((lRes _ E).comp (lRes _ E)) x = x; rw [lResC]
       induction x using induction_on with
       | h y t =>
        obtain ⟨k, rfl⟩ : ∃ k, (⟨_ ^ k, ⟨k, rfl⟩⟩ : powers _) = t := by
         obtain ⟨k, hk⟩ := t.2; exact ⟨k, Subtype.ext hk⟩
        rw [lResM _ (mul_one _).symm, one_pow, one_smul] }
  let projNo : ∀ {q : ℕ}, CTrm g q E → CTrm g' q E := fun w A =>
   castLoc (hprodNo A.1) (w (liftNo A))
  let projYes : ∀ {q : ℕ}, CTrm g (q + 1) E → CTrm g' q Es := fun w A =>
   locMulEqv (cPrd g' A.1) s E (castLoc (hprodYes A.1) (w (liftYes A)))
  let locCech : ∀ {q : ℕ}, CTrm g' q E → CTrm g' q Es := fun x A =>
   locFM (cPrd g' A.1) (mkLinearMap (powers s) E) (x A)
  let combine : ∀ {q : ℕ}, CTrm g' (q + 1) E → CTrm g' q Es → CTrm g (q + 1) E :=
   fun {q} x y B =>
    if hlast : Fin.last m ∈ B.1 then
     let A : Finset (Fin m) := B.1.preimage Fin.castSucc
      (Set.injOn_of_injective (castSucc_injective m))
     have hB : insert (Fin.last m) (A.map Fin.castSuccEmb) = B.1 := by
      ext i; simp only [mem_insert, Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply, A]
      refine ⟨fun h => by rcases h with rfl | ⟨j, hj, rfl⟩; exacts [hlast, hj], fun hi => ?_⟩
      cases i using Fin.lastCases with
      | last => exact Or.inl rfl
      | cast j => exact Or.inr ⟨j, hi, rfl⟩
     have hcard : A.card = q := by
      have := congrArg Finset.card hB
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, B.2] at this; omega
     castLoc ((hprodYes A).symm.trans (congrArg (cPrd g) hB))
      ((locMulEqv (cPrd g' A) s E).symm (y ⟨A, hcard⟩))
    else
     let A : Finset (Fin m) := B.1.preimage Fin.castSucc
      (Set.injOn_of_injective (castSucc_injective m))
     have hB : A.map Fin.castSuccEmb = B.1 := by
      ext i; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply, A]
      refine ⟨fun h => by rcases h with ⟨j, hj, rfl⟩; exact hj, fun hi => ?_⟩
      cases i using Fin.lastCases with
      | last => exact absurd hi hlast
      | cast j => exact ⟨j, hi, rfl⟩
     have hcard : A.card = q + 1 := by
      have := congrArg Finset.card hB; rwa [Finset.card_map, B.2] at this
     castLoc ((hprodNo A).symm.trans (congrArg (cPrd g) hB)) (x ⟨A, hcard⟩)
  have hproj_eq : ∀ {q : ℕ} (w₁ w₂ : CTrm g (q + 1) E), projNo w₁ = projNo w₂ → projYes w₁ = projYes w₂ → w₁ = w₂ := by
   intro q w₁ w₂ hno hyes; funext B
   by_cases hlast : Fin.last m ∈ B.1
   · let A : Finset (Fin m) := B.1.preimage Fin.castSucc
      (Set.injOn_of_injective (castSucc_injective m))
     have hB : insert (Fin.last m) (A.map Fin.castSuccEmb) = B.1 := by
      ext i; simp only [mem_insert, Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply, A]
      refine ⟨fun h => by rcases h with rfl | ⟨j, hj, rfl⟩; exacts [hlast, hj], fun hi => ?_⟩
      cases i using Fin.lastCases with
      | last => exact Or.inl rfl
      | cast j => exact Or.inr ⟨j, hi, rfl⟩
     have hcard : A.card = q := by
      have := congrArg Finset.card hB
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, B.2] at this; omega
     rw [show B = liftYes ⟨A, hcard⟩ from Subtype.ext hB.symm]; exact (castLoc (hprodYes A)).injective
      ((locMulEqv _ s E).injective (congrFun hyes ⟨A, hcard⟩))
   · let A : Finset (Fin m) := B.1.preimage Fin.castSucc
      (Set.injOn_of_injective (castSucc_injective m))
     have hB : A.map Fin.castSuccEmb = B.1 := by
      ext i; simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply, A]
      refine ⟨fun h => by rcases h with ⟨j, hj, rfl⟩; exact hj, fun hi => ?_⟩
      cases i using Fin.lastCases with
      | last => exact absurd hi hlast
      | cast j => exact ⟨j, hi, rfl⟩
     have hcard : A.card = q + 1 := by
      have := congrArg Finset.card hB; rwa [Finset.card_map, B.2] at this
     rw [show B = liftNo ⟨A, hcard⟩ from Subtype.ext hB.symm]; exact (castLoc (hprodNo A)).injective (congrFun hno ⟨A, hcard⟩)
  have hproj_combine : ∀ {q : ℕ} (x : CTrm g' (q + 1) E) (y : CTrm g' q Es), projNo (combine x y) = x ∧ projYes (combine x y) = y := by
   intro q x y
   have hres_id : ∀ {a : R} (z : LocalizedModule (powers a) E), lRes (dvd_of_eq (rfl : a = a)) E z = z := fun z => by
    induction z using induction_on with
    | h u t =>
     obtain ⟨k, rfl⟩ : ∃ k, (⟨_ ^ k, pMem _ k⟩ : powers _) = t := by
      obtain ⟨k, hk⟩ := t.2; exact ⟨k, Subtype.ext hk⟩
     rw [lResM _ (mul_one _).symm E, one_pow, one_smul]
   refine ⟨funext fun A => ?_, funext fun A => ?_⟩
   · dsimp only [projNo, combine, liftNo]
     rw [dif_neg (by simp)]
     change ((lRes _ E).comp (lRes _ E)) _ = x A
     rw [lResC]
     have hlc : ∀ (A' : CIdx m (q + 1)), A' = A → ∀ hd : cPrd g' A'.1 ∣ cPrd g' A.1, lRes hd E (x A') = x A := by
      rintro _ rfl _; exact hres_id _
     exact hlc ⟨(A.1.map Fin.castSuccEmb).preimage Fin.castSucc
      (Set.injOn_of_injective (castSucc_injective m)), _⟩
      (Subtype.ext (by ext j; simp)) _
   · dsimp only [projYes, combine, liftYes]
     rw [dif_pos (Finset.mem_insert_self _ _)]
     change locMulEqv _ s E (((lRes _ E).comp (lRes _ E)) _) = y A
     rw [lResC]
     have hlc : ∀ (A' : CIdx m q), A' = A → ∀ hd : cPrd g' A'.1 * s ∣ cPrd g' A.1 * s, locMulEqv _ s E (lRes hd E ((locMulEqv _ s E).symm (y A'))) = y A := by
      rintro _ rfl _; rw [hres_id, LinearEquiv.apply_symm_apply]
     exact hlc ⟨(insert (Fin.last m) (A.1.map Fin.castSuccEmb)).preimage Fin.castSucc
      (Set.injOn_of_injective (castSucc_injective m)), _⟩
      (Subtype.ext (by ext j; simp [Fin.castSucc_ne_last])) _
  have hdiff_no : ∀ {q : ℕ} (w : CTrm g q E), projNo (cechD g q E w) = cechD g' q E (projNo w) := by
   intro q w; funext B
   simp only [projNo, cechD, coe_mk, AddHom.coe_mk, map_sum, map_zsmul, liftNo]; symm
   refine Finset.sum_bij (fun b _ => ⟨b.1.castSucc, Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩⟩)
    (fun _ _ => Finset.mem_attach _ _)
    (fun b₁ _ b₂ _ h => Subtype.ext (castSucc_injective m (congrArg Subtype.val h)))
    (fun a _ => by
     obtain ⟨j, hj, hja⟩ := Finset.mem_map.mp a.2
     exact ⟨⟨j, hj⟩, Finset.mem_attach _ _, Subtype.ext hja⟩)
    (fun b _ => ?_)
   symm; set j := b.1; have hj : j ∈ B.1 := b.2
   have hsign : cSgn (B.1.map Fin.castSuccEmb) j.castSucc = cSgn B.1 j := by
    simp only [cSgn]
    have hfeq : (B.1.map Fin.castSuccEmb).filter (· < j.castSucc) = (B.1.filter (· < j)).map Fin.castSuccEmb := by
     ext i; simp only [mem_filter, Finset.mem_map, Fin.castSuccEmb_apply]; exact ⟨fun ⟨⟨k, hk, hki⟩, hlt⟩ =>
       ⟨k, ⟨hk, Fin.castSucc_lt_castSucc_iff.mp (by rwa [hki])⟩, hki⟩,
      fun ⟨k, ⟨hk, hlt⟩, hki⟩ =>
       ⟨⟨k, hk, hki⟩, by rw [← hki]; exact Fin.castSucc_lt_castSucc_iff.mpr hlt⟩⟩
    rw [hfeq, Finset.card_map]
   have her : (B.1.map Fin.castSuccEmb).erase j.castSucc = (B.1.erase j).map Fin.castSuccEmb := by
    ext i; simp only [mem_erase, Finset.mem_map, Fin.castSuccEmb_apply]; exact ⟨fun ⟨hne, k, hk, hki⟩ =>
      ⟨k, ⟨fun hkj => hne (hki.symm.trans (congrArg _ hkj)), hk⟩, hki⟩,
     fun ⟨k, hk, hki⟩ =>
      ⟨fun hi => hk.1 (castSucc_injective m (hki.trans hi)), k, hk.2, hki⟩⟩
   rw [hsign]; congr 1
   change ((lRes _ E).comp (lRes _ E)) _ = ((lRes _ E).comp (lRes _ E)) _
   rw [lResC, lResC]
   have hlc : ∀ (A₁ A₂ : CIdx (m + 1) q), A₁ = A₂ → ∀ (h1 : cPrd g A₁.1 ∣ cPrd g' B.1) (h2 : cPrd g A₂.1 ∣ cPrd g' B.1), lRes h1 E (w A₁) = lRes h2 E (w A₂) := by rintro _ _ rfl _ _; rfl
   exact hlc ⟨(B.1.map Fin.castSuccEmb).erase j.castSucc, _⟩
    (liftNo ⟨B.1.erase j, by rw [card_erase_of_mem hj, B.2]; omega⟩)
    (Subtype.ext her) _ _
  have hdiff_yes_zero : ∀ w : CTrm g 0 E, projYes (cechD g 0 E w) = locCech (projNo w) := by
   intro w; funext B
   have hB : B = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp B.2)
   subst hB; simp only [projYes, liftYes, Finset.map_empty, Finset.insert_empty, cechD, coe_mk, AddHom.coe_mk, cSgn, locCech, projNo, liftNo, ← locMulEquiv_res_base]; congr 1
   have h1 : ∑ j ∈ ({Fin.last m} : Finset (Fin (m + 1))).attach, (-1 : ℤ) ^ (({Fin.last m} : Finset (Fin (m + 1))).filter (· < j.1)).card •
      lRes (cechProdDvd g (erase_subset j.1 _)) E
       (w ⟨({Fin.last m} : Finset (Fin (m + 1))).erase j.1, by rw [card_erase_of_mem j.2, Finset.card_singleton]⟩) = _ :=
    sum_eq_single ⟨Fin.last m, Finset.mem_singleton_self _⟩
     (fun z _ hne => absurd (Subtype.ext (mem_singleton.mp z.2)) hne)
     (fun h => absurd (Finset.mem_attach _ _) h)
   refine (congrArg (castLoc (hprodYes ∅)) h1).trans ?_
   have hf0 : (({Fin.last m} : Finset (Fin (m + 1))).filter (· < Fin.last m)) = ∅ := by
    ext i; simp only [mem_filter, mem_singleton, notMem_empty, iff_false]
    rintro ⟨rfl, h⟩; exact lt_irrefl _ h
   dsimp only
   rw [hf0, Finset.card_empty, pow_zero, one_smul]
   have hlc : ∀ (A' : CIdx (m + 1) 0), A' = ⟨∅, Finset.card_empty⟩ → ∀ (h1 : cPrd g A'.1 ∣ cPrd g' ∅ * s) (h2 : cPrd g ∅ ∣ cPrd g' ∅ * s), lRes h1 E (w A') = lRes h2 E (w ⟨∅, Finset.card_empty⟩) := by
    rintro _ rfl _ _; rfl
   exact (LinearMap.congr_fun (lResC _ _ E) _).trans
    ((hlc ⟨({Fin.last m} : Finset (Fin (m + 1))).erase (Fin.last m), _⟩
     (Subtype.ext (by simp)) _ _).trans
     (LinearMap.congr_fun (lResC _ _ E) _).symm)
  have hdiff_yes_succ : ∀ {q : ℕ} (w : CTrm g (q + 1) E), projYes (cechD g (q + 1) E w) = ((-1 : ℤ) ^ (q + 1)) • locCech (projNo w) + cechD g' q Es (projYes w) := by
   intro q w; funext B
   simp only [projYes, liftYes, cechD, coe_mk, AddHom.coe_mk, map_sum, map_zsmul, Pi.add_apply, Pi.smul_apply]
   let SB : Finset (Fin (m + 1)) := insert (Fin.last m) (B.1.map Fin.castSuccEmb)
   let aL : {x // x ∈ SB} := ⟨Fin.last m, Finset.mem_insert_self _ _⟩
   rw [← add_sum_erase SB.attach _ (Finset.mem_attach SB aL)]; congr 1
   · have hsign : cSgn SB (Fin.last m) = (-1 : ℤ) ^ (q + 1) := by
      simp only [cSgn, SB]
      have hf : (insert (Fin.last m) (B.1.map Fin.castSuccEmb)).filter (· < Fin.last m) = B.1.map Fin.castSuccEmb := by
       ext i; simp only [mem_filter, mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]; exact ⟨fun ⟨h, hlt⟩ => h.resolve_left (ne_of_lt hlt),
        fun ⟨j, hj, hji⟩ => ⟨Or.inr ⟨j, hj, hji⟩, hji ▸ Fin.castSucc_lt_last j⟩⟩
      rw [hf, Finset.card_map, B.2]
     change cSgn SB (Fin.last m) • _ = _
     rw [hsign]; congr 1; simp only [locCech, projNo, liftNo, ← locMulEquiv_res_base]; congr 1
     change ((lRes _ E).comp (lRes _ E)) _ = ((lRes _ E).comp (lRes _ E)) _
     rw [lResC, lResC]
     have hlc : ∀ (A₁ A₂ : CIdx (m + 1) (q + 1)), A₁ = A₂ → ∀ (h1 : cPrd g A₁.1 ∣ cPrd g' B.1 * s)
        (h2 : cPrd g A₂.1 ∣ cPrd g' B.1 * s),
        lRes h1 E (w A₁) = lRes h2 E (w A₂) := by rintro _ _ rfl _ _; rfl
     exact hlc ⟨SB.erase (Fin.last m), _⟩
      ⟨B.1.map Fin.castSuccEmb, by rw [Finset.card_map, B.2]⟩
      (Subtype.ext (erase_insert (by simp))) _ _
   · symm
     refine Finset.sum_bij
      (fun b _ => ⟨b.1.castSucc, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩)⟩)
      (fun b _ => mem_erase.mpr
       ⟨fun h => Fin.castSucc_ne_last b.1 (congrArg Subtype.val h), Finset.mem_attach _ _⟩)
      (fun b₁ _ b₂ _ h => Subtype.ext (castSucc_injective m (congrArg Subtype.val h)))
      (fun a ha => by
       have hne : a.1 ≠ Fin.last m := fun h => (mem_erase.mp ha).1 (Subtype.ext h)
       obtain ⟨j, hj, hja⟩ := Finset.mem_map.mp ((mem_insert.mp a.2).resolve_left hne)
       exact ⟨⟨j, hj⟩, Finset.mem_attach _ _, Subtype.ext hja⟩)
      (fun b _ => ?_)
     symm; set j := b.1; have hj : j ∈ B.1 := b.2
     have hsign : cSgn (insert (Fin.last m) (B.1.map Fin.castSuccEmb)) j.castSucc = cSgn B.1 j := by
      simp only [cSgn]
      have hfeq : (insert (Fin.last m) (B.1.map Fin.castSuccEmb)).filter (· < j.castSucc) = (B.1.filter (· < j)).map Fin.castSuccEmb := by
       ext i; simp only [mem_filter, mem_insert, Finset.mem_map, Fin.castSuccEmb_apply]; exact ⟨fun ⟨h, hlt⟩ =>
         let ⟨k, hk, hki⟩ := h.resolve_left (fun hi =>
          not_lt_of_gt (Fin.castSucc_lt_last j) (hi ▸ hlt))
         ⟨k, ⟨hk, Fin.castSucc_lt_castSucc_iff.mp (by rwa [hki])⟩, hki⟩,
        fun ⟨k, ⟨hk, hkj⟩, hki⟩ =>
         ⟨Or.inr ⟨k, hk, hki⟩, by
          rw [← hki]; exact Fin.castSucc_lt_castSucc_iff.mpr hkj⟩⟩
      rw [hfeq, Finset.card_map]
     rw [hsign]; congr 1; rw [← locMulEquiv_res_left s (cechProdDvd g' (erase_subset j B.1)) E]; congr 1
     change ((lRes _ E).comp (lRes _ E)) _ = ((lRes _ E).comp (lRes _ E)) _
     rw [lResC, lResC]
     have her : (insert (Fin.last m) (B.1.map Fin.castSuccEmb)).erase j.castSucc = insert (Fin.last m) ((B.1.erase j).map Fin.castSuccEmb) := by
      rw [Finset.erase_insert_of_ne (Fin.castSucc_ne_last j).symm]
      congr 1; ext i; simp only [mem_erase, Finset.mem_map, Fin.castSuccEmb_apply]; exact ⟨fun ⟨hne, k, hk, hki⟩ =>
        ⟨k, ⟨fun hkj => hne (hki.symm.trans (congrArg _ hkj)), hk⟩, hki⟩,
       fun ⟨k, hk, hki⟩ =>
        ⟨fun hi => hk.1 (castSucc_injective m (hki.trans hi)), k, hk.2, hki⟩⟩
     have hlc : ∀ (A₁ A₂ : CIdx (m + 1) (q + 1)), A₁ = A₂ → ∀ (h1 : cPrd g A₁.1 ∣ cPrd g' B.1 * s)
        (h2 : cPrd g A₂.1 ∣ cPrd g' B.1 * s),
        lRes h1 E (w A₁) = lRes h2 E (w A₂) := by rintro _ _ rfl _ _; rfl
     exact hlc ⟨(insert (Fin.last m) (B.1.map Fin.castSuccEmb)).erase j.castSucc, _⟩
      (liftYes ⟨B.1.erase j, by rw [card_erase_of_mem hj, B.2]; omega⟩)
      (Subtype.ext her) _ _
  have hloc_diff : ∀ {q : ℕ} (x : CTrm g' q E), cechD g' q Es (locCech x) = locCech (cechD g' q E x) := fun x =>
   funext fun B => by
    simp only [locCech, cechD, coe_mk, AddHom.coe_mk, map_sum, map_zsmul]; exact sum_congr rfl fun _ _ => congrArg (_ • ·) (locRes_natural _ _ _).symm
  have hc_no : cechD g' (p + 1) E (projNo c) = 0 := by
   rw [← hdiff_no c, hc]; funext A; exact map_zero (castLoc (hprodNo A.1))
  have hc_yes :
    ((-1 : ℤ) ^ (p + 1)) • locCech (projNo c) + cechD g' p Es (projYes c) = 0 := by
   rw [← hdiff_yes_succ c, hc]; funext A
   simp only [projYes, Pi.zero_apply, map_zero]
  obtain ⟨u, hu⟩ := cechExInj g' E p (projNo c) hc_no
  cases p with
  | zero =>
   have hdiff0 : cechD g' 0 Es (projYes c - locCech u) = 0 := by
    rw [map_sub, hloc_diff, hu]; simpa [sub_eq_add_neg, add_comm] using hc_yes
   obtain ⟨v₀, hv₀_t, hv₀_eq⟩ := idealTorsion_loc_surjective
    (Ideal.span (Set.range g')) s E _
    ((cD0Iff g' Es (projYes c - locCech u)).mp hdiff0)
   let v : CTrm g' 0 E := (cech0Eqv g' E).symm v₀
   have hv_diff : cechD g' 0 E v = 0 := (cD0Iff g' E v).mpr (by simpa [v] using hv₀_t)
   have hv_loc : locCech v = projYes c - locCech u := by
    apply (cech0Eqv g' Es).injective
    rw [← hv₀_eq]
    have hveq : locCech v = (cech0Eqv g' Es).symm (LocalizedModule.mk v₀ 1) :=
     funext fun A => by
      have hA : A = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp A.2)
      subst hA; exact locFMk (cPrd g' ∅)
       (mkLinearMap (powers s) E) v₀ 1
    rw [hveq]; rfl
   let w : CTrm g 0 E := (cech0Eqv g E).symm (cech0Eqv g' E (u + v))
   have hw_no : projNo w = u + v := by
    apply (cech0Eqv g' E).injective
    have h1eq : (1 : powers (cPrd g ∅)) = ⟨(cPrd g ∅) ^ 0, pMem _ 0⟩ := Subtype.ext (pow_zero _).symm
    have hdvd0 : cPrd g ∅ ∣ cPrd g' ∅ := dvd_of_eq (hprodNo ∅)
    have hmk : projNo w ⟨∅, Finset.card_empty⟩ = LocalizedModule.mk (cech0Eqv g' E (u + v)) 1 := by
     refine (congrArg (fun t => lRes hdvd0 E
      (LocalizedModule.mk (cech0Eqv g' E (u + v)) t)) h1eq).trans ?_
     rw [lResM hdvd0 (show cPrd g' ∅ = cPrd g ∅ * 1 by simp [cPrd]) E, one_pow, one_smul]
     exact congrArg (LocalizedModule.mk _) (Subtype.ext (pow_zero _))
    have hweq : projNo w = (cech0Eqv g' E).symm (cech0Eqv g' E (u + v)) :=
     funext fun A => by
      have hA : A = ⟨∅, Finset.card_empty⟩ := Subtype.ext (Finset.card_eq_zero.mp A.2)
      subst hA; exact hmk
    rw [hweq, LinearEquiv.apply_symm_apply]
   refine ⟨w, hproj_eq _ _ ?_ ?_⟩
   · rw [hdiff_no, hw_no, map_add, hu, hv_diff, add_zero]
   · rw [hdiff_yes_zero, hw_no,
      show locCech (u + v) = locCech u + locCech v from funext fun _ => map_add _ _ _,
      hv_loc, add_sub_cancel]
  | succ q =>
   have hdiffq :
     cechD g' (q + 1) Es (projYes c + ((-1 : ℤ) ^ (q + 2)) • locCech u) = 0 := by
    rw [map_add, map_zsmul, hloc_diff, hu]; exact (add_comm _ _).trans hc_yes
   obtain ⟨v, hv⟩ := cechExInj g' Es q _ hdiffq
   obtain ⟨hw_no, hw_yes⟩ := hproj_combine u v
   refine ⟨combine u v, hproj_eq _ _ ?_ ?_⟩
   · rw [hdiff_no, hw_no, hu]
   · rw [hdiff_yes_succ, hw_no, hw_yes, hv]
     have hsign : (-1 : ℤ) ^ (q + 1) + (-1 : ℤ) ^ (q + 2) = 0 := by
      rw [show q + 2 = (q + 1) + 1 by omega, pow_succ]; ring
     rw [add_left_comm, ← add_smul, hsign, zero_smul, add_zero]
theorem cech_isZero_succ_of_injective {R : Type} [CommRing R] [IsNoetherianRing R]
  {m : ℕ} (g : Fin m → R) (E : ModuleCat.{0} R) [Injective E] (i : ℕ) :
  IsZero ((cechCF g (i + 1)).obj E) := by
 have _ : Module.Injective R E := (Module.injective_iff_injective_object R E).mpr inferInstance
 dsimp [cechCF]
 refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ?_
 rw [HomologicalComplex.exactAt_iff' _ i (i + 1) ((i + 1) + 1) (by simp) (by simp), moduleCat_exact_iff]; intro c hc
 have hd : (cechCO g E).d (i + 1) ((i + 1) + 1) = ofHom (cechD g (i + 1) E) := CochainComplex.of_d (fun p => ModuleCat.of R (CTrm g p E))
   (fun p => ofHom (cechD g p E)) (i + 1)
 have hf : (cechCO g E).d i (i + 1) = ofHom (cechD g i E) := CochainComplex.of_d (fun p => ModuleCat.of R (CTrm g p E))
   (fun p => ofHom (cechD g p E)) i
 have hc' : ((cechCO g E).d (i + 1) ((i + 1) + 1)).hom c = 0 := hc
 rw [hd] at hc'
 obtain ⟨u, hu⟩ := cechExInj g E i c hc'
 refine ⟨u, ?_⟩
 change ((cechCO g E).d i (i + 1)).hom u = c
 rwa [hf]
def lcIsoCech {R : Type} [CommRing R]
  [IsNoetherianRing R] {m : ℕ} (g : Fin m → R) (I : Ideal R)
  (hI : I = Ideal.span (Set.range g)) (i : ℕ) (M : ModuleCat.{0} R) :
  (localCohomology I i).obj M ≅ (cechCF g i).obj M := by
 subst hI
 have fnEx : ∀ {S : ShortComplex (ModuleCat.{0} R)}, S.Exact → Function.Exact S.f.hom S.g.hom := fun {S} h x =>
  ⟨(moduleCat_exact_iff S).mp h x,
   fun ⟨y, hy⟩ => by rw [← hy]; exact congrArg (fun k => k.hom y) S.zero⟩
 exact effDIso (localCohomology (Ideal.span (Set.range g)))
  (cechCF g)
  (lc0Iso _ ≪≫ (cech0Iso g).symm)
  (lc0Inj _)
  (cech_isZero_succ_of_injective g)
  (fun hS j => lcDelta _ hS j)
  (fun hS j => (cechMapSE g hS).δ j (j + 1) rfl)
  (fun hS j => fnEx (lc_exact₁ _ hS j))
  (fun hS j => fnEx (lc_exact₃ _ hS j))
  (fun hS j => fnEx ((cechMapSE g hS).homology_exact₁ j (j + 1) rfl))
  (fun hS j => fnEx ((cechMapSE g hS).homology_exact₃ j (j + 1) rfl))
  i M
def topCechSub {R : Type} [CommRing R] {m : ℕ} (g : Fin m → R)
  (M : Type) [AddCommGroup M] [Module R M] :
  Submodule R (LocalizedModule (powers (∏ j : Fin m, g j)) M) :=
 ⨆ j : Fin m, LinearMap.range
   (lRes (prod_dvd_prod_of_subset (univ.erase j) univ g
    (subset_univ _)) M)
abbrev TopCech {R : Type} [CommRing R] {m : ℕ} (g : Fin m → R)
  (M : Type) [AddCommGroup M] [Module R M] : Type :=
 LocalizedModule (powers (∏ j : Fin m, g j)) M ⧸ topCechSub g M
def lcTopEqvCech {R : Type} [CommRing R]
  [IsNoetherianRing R] {m : ℕ} (hm : 1 ≤ m) (g : Fin m → R) (I : Ideal R)
  (hI : I = Ideal.span (Set.range g)) (M : Type) [AddCommGroup M] [Module R M] :
  ((localCohomology I m).obj (ModuleCat.of R M)) ≃ₗ[R] TopCech g M := by
 match m, hm, g, hI with
 | m' + 1, _, g, hI =>
 let m := m' + 1
 let eCech := (lcIsoCech g I hI m (ModuleCat.of R M)).toLinearEquiv
 let K := cechCO g (ModuleCat.of R M)
 have hd_out : K.d m (m + 1) = 0 := by
  apply hom_ext; apply LinearMap.ext; intro c; funext B
  exact False.elim (by have := Finset.card_le_univ B.1; simp [B.2, m] at this)
 have hdFrom : K.dFrom m = 0 := by
  rw [K.dFrom_eq (rfl : (ComplexShape.up ℕ).Rel m (m + 1)), hd_out, zero_comp]
 have _ : IsIso (K.homologyι m) := ShortComplex.isIso_homologyι (K.sc m) hdFrom
 let eTop : CTrm g m M ≃ₗ[R] LocalizedModule (powers (∏ j : Fin m, g j)) M :=
  { toFun := fun c => c ⟨univ, Finset.card_fin m⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun x A => by
     have hA : A = ⟨univ, Finset.card_fin m⟩ := Subtype.ext (Finset.eq_univ_of_card A.1 (A.2.trans (Finset.card_fin m).symm))
     exact hA ▸ x
    left_inv := fun c => funext fun A => by
     have hA : A = ⟨univ, Finset.card_fin m⟩ := Subtype.ext (Finset.eq_univ_of_card A.1 (A.2.trans (Finset.card_fin m).symm))
     subst hA; rfl
    right_inv := fun _ => rfl }
 have hrange : LinearMap.range (eTop.toLinearMap.comp (cechD g m' M)) = topCechSub g M := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    change ∑ j ∈ (univ : Finset (Fin m)).attach, _ ∈ topCechSub g M
    refine Submodule.sum_mem (topCechSub g M)
     fun (j : {x // x ∈ (univ : Finset (Fin m))}) _ =>
      zsmul_mem (mem_iSup_of_mem j.1 ?_) (cSgn univ j.1)
    exact ⟨c ⟨univ.erase j.1, by simp [m]⟩, rfl⟩
  · refine iSup_le fun j => ?_
    rintro _ ⟨y, rfl⟩
    let A₀ : CIdx m m' := ⟨univ.erase j, by simp [m]⟩
    let c : CTrm g m' M := fun A =>
     if h : A = A₀ then h ▸ (cSgn univ j • y) else 0
    refine ⟨c, ?_⟩
    change ∑ a ∈ (univ : Finset (Fin m)).attach, cSgn univ a.1 •
      lRes (cechProdDvd g (erase_subset a.1 univ)) M
       (c ⟨univ.erase a.1, _⟩) = _
    rw [sum_eq_single (⟨j, mem_univ j⟩ : {x // x ∈ (univ : Finset (Fin m))})]
    · dsimp only
      have heqA : (⟨univ.erase j, by
        rw [card_erase_of_mem (mem_univ j), Finset.card_fin]; omega⟩ :
        CIdx m m') = A₀ := Subtype.ext rfl
      have hs2 : cSgn univ j * cSgn univ j = 1 := by
       simp [cSgn, ← pow_add, ← two_mul]
      refine (congrArg (fun z => cSgn univ j • lRes _ M z)
       (dif_pos heqA : c ⟨univ.erase j, _⟩ = _)).trans ?_
      exact (congrArg (cSgn univ j • ·)
       (map_zsmul (lRes _ M).toAddMonoidHom (cSgn univ j) y)).trans
       ((mul_smul (cSgn univ j) (cSgn univ j) _).symm.trans
        (hs2.symm ▸ one_zsmul _))
    · intro k _ hne
      have hneA : ∀ hk', (⟨univ.erase k.1, hk'⟩ : CIdx m m') ≠ A₀ := fun _ h => by
       have hk : k.1 ∉ univ.erase k.1 := Finset.notMem_erase k.1 univ
       have h' : univ.erase k.1 = univ.erase j := congrArg Subtype.val h
       rw [h'] at hk; exact hk (mem_erase.mpr ⟨fun hkj => hne (Subtype.ext hkj), mem_univ _⟩)
      refine (congrArg (fun z => cSgn univ k.1 • lRes _ M z)
       (dif_neg (hneA _) : c ⟨univ.erase k.1, _⟩ = 0)).trans ?_
      exact (congrArg (cSgn univ k.1 • ·) (map_zero (lRes _ M))).trans
       (zsmul_zero _)
    · intro h; exact absurd (Finset.mem_attach _ _) h
 let toQuot : K.X m ⟶ ModuleCat.of R (TopCech g M) := ofHom ((topCechSub g M).mkQ.comp eTop.toLinearMap)
 have hd_in : K.d m' m = ofHom (cechD g m' M) := CochainComplex.of_d (fun p => ModuleCat.of R (CTrm g p M))
   (fun p => ofHom (cechD g p M)) m'
 have hcomp0 : K.d m' m ≫ toQuot = 0 := by
  rw [hd_in]; apply hom_ext; apply LinearMap.ext; intro c; exact (mk_eq_zero _).mpr (hrange ▸ ⟨c, rfl⟩)
 let desc : K.opcycles m ⟶ ModuleCat.of R (TopCech g M) := K.descOpcycles toQuot m' (by simp [m]) hcomp0
 have hbij : Function.Bijective desc.hom := by
  have hepi_p : Function.Surjective (K.pOpcycles m).hom := (ModuleCat.epi_iff_surjective (K.pOpcycles m)).mp inferInstance
  refine ⟨fun a b h => ?_, fun q => ?_⟩
  · rw [← sub_eq_zero]
    obtain ⟨c, hc⟩ := hepi_p (a - b)
    rw [← hc]
    have h0 : toQuot.hom c = 0 := by
     have h1 : desc.hom ((K.pOpcycles m).hom c) = 0 := by rwa [hc, map_sub, sub_eq_zero]
     exact (congrArg (fun k => k.hom c)
      (K.p_descOpcycles toQuot m' (by simp [m]) hcomp0)).symm.trans h1
    have hmem0 : eTop c ∈ topCechSub g M := (mk_eq_zero _).mp h0
    rw [← hrange] at hmem0
    obtain ⟨u, hu⟩ := hmem0
    have hd_eq : (K.d m' m).hom u = c := by rw [hd_in]; exact eTop.injective hu
    rw [← hd_eq]; exact congrArg (fun k => k.hom u) (K.d_pOpcycles m' m)
  · induction q using Submodule.Quotient.induction_on with
    | H x =>
     refine ⟨(K.pOpcycles m).hom (eTop.symm x), ?_⟩
     exact (congrArg (fun k => k.hom (eTop.symm x))
      (K.p_descOpcycles toQuot m' (by simp [m]) hcomp0)).trans
      (congrArg (topCechSub g M).mkQ (eTop.apply_symm_apply x))
 exact eCech.trans ((CategoryTheory.asIso (K.homologyι m)).toLinearEquiv.trans
  (LinearEquiv.ofBijective desc.hom hbij))
def tensLocEqv (S : Type) [CommRing S] (R : Type)
  [CommRing R] [Algebra S R] (a : S) :
  TensorProduct S R (LocalizedModule (powers a) S) ≃ₗ[R]
   LocalizedModule (powers (algebraMap S R a)) R := by
 let toLocBil : R →ₗ[S] LocalizedModule (powers a) S →ₗ[S]
   LocalizedModule (powers (algebraMap S R a)) R :=
  { toFun := fun r =>
     { toFun := fun z => liftOn z (fun p =>
         let k := p.2.2.choose
         LocalizedModule.mk (algebraMap S R p.1 * r)
          ⟨algebraMap S R a ^ k, pMem _ k⟩)
        (fun p₁ p₂ heq => by
         obtain ⟨⟨_, t, rfl⟩, ht⟩ := heq
         set k₁ := p₁.2.2.choose
         set k₂ := p₂.2.2.choose
         have ht' : a ^ t * a ^ k₂ * p₁.1 = a ^ t * a ^ k₁ * p₂.1 := by
          have hk1 : a ^ k₁ = p₁.2.1 := p₁.2.2.choose_spec
          have hk2 : a ^ k₂ = p₂.2.1 := p₂.2.2.choose_spec
          simpa only [smul_def, smul_eq_mul, ← mul_assoc, ← hk1, ← hk2] using ht
         refine mk_eq.mpr ⟨⟨algebraMap S R a ^ t, pMem _ t⟩, ?_⟩
         simp only [smul_def, smul_eq_mul]
         have hmap := congrArg (fun z => algebraMap S R z * r) ht'
         simp only [map_mul, map_pow] at hmap
         calc
          algebraMap S R a ^ t * (algebraMap S R a ^ k₂ * (algebraMap S R p₁.1 * r))
           = algebraMap S R a ^ t * algebraMap S R a ^ k₂ * algebraMap S R p₁.1 * r := by
            ring
          _ = algebraMap S R a ^ t * algebraMap S R a ^ k₁ * algebraMap S R p₂.1 * r := hmap
          _ = algebraMap S R a ^ t * (algebraMap S R a ^ k₁ * (algebraMap S R p₂.1 * r)) := by ring)
       map_add' := fun x y => by
        induction x using induction_on with
        | h s₁ p₁ =>
         induction y using induction_on with
         | h s₂ p₂ =>
          rw [mk_add_mk]; simp only [liftOn_mk, mk_add_mk, smul_def, smul_eq_mul, coe_mul, map_add, map_mul]
          set k₁ := p₁.2.choose
          set k₂ := p₂.2.choose
          set k₁₂ := (p₁ * p₂).2.choose
          have hk₁ : a ^ k₁ = p₁.1 := p₁.2.choose_spec
          have hk₂ : a ^ k₂ = p₂.1 := p₂.2.choose_spec
          have hk₁₂ : a ^ k₁₂ = (p₁ * p₂).1 := (p₁ * p₂).2.choose_spec
          have h12 : algebraMap S R a ^ k₁₂ = algebraMap S R a ^ k₁ * algebraMap S R a ^ k₂ := by
           rw [← map_pow, hk₁₂, coe_mul, map_mul, ← hk₁, ← hk₂, map_pow, map_pow]
          refine mk_eq.mpr ⟨1, ?_⟩
          simp only [smul_def, coe_mul, one_smul, smul_eq_mul]
          rw [h12, ← hk₁, ← hk₂, map_pow, map_pow]; ring
       map_smul' := fun s x => by
        induction x using induction_on with
        | h s₁ p₁ =>
         rw [smul'_mk, RingHom.id_apply]; simp only [liftOn_mk]; rw [← IsScalarTower.algebraMap_smul R s (LocalizedModule.mk _ _), smul'_mk]
         simp only [smul_eq_mul, map_mul, mul_assoc] }
    map_add' := fun r₁ r₂ => LinearMap.ext fun x => by
     induction x using induction_on with
     | h s₁ p₁ =>
      simp only [coe_mk, AddHom.coe_mk, LinearMap.add_apply, liftOn_mk, mk_add_mk, smul_def, smul_eq_mul]; exact mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul]; ring⟩
    map_smul' := fun s r => LinearMap.ext fun x => by
     induction x using induction_on with
     | h s₁ p₁ =>
      simp only [coe_mk, AddHom.coe_mk, LinearMap.smul_apply, liftOn_mk, RingHom.id_apply]; rw [← IsScalarTower.algebraMap_smul R s (LocalizedModule.mk _ _), smul'_mk, Algebra.smul_def s r]
      simp only [smul_eq_mul]; congr 1; ring }
 let fwd : TensorProduct S R (LocalizedModule (powers a) S) →ₗ[R]
   LocalizedModule (powers (algebraMap S R a)) R :=
  { toFun := TensorProduct.lift toLocBil
    map_add' := map_add _
    map_smul' := fun r z => by
     refine TensorProduct.induction_on z (by simp) (fun r' x => ?_)
      (fun u v hu hv => by rw [smul_add, map_add, hu, hv, map_add, smul_add])
     induction x using induction_on with
     | h s₁ p₁ =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.lift.tmul, toLocBil, coe_mk, AddHom.coe_mk, liftOn_mk, smul'_mk, RingHom.id_apply]
      congr 1; ring }
 let inv : LocalizedModule (powers (algebraMap S R a)) R → TensorProduct S R (LocalizedModule (powers a) S) :=
  fun z => liftOn z (fun q =>
    let k := q.2.2.choose
    tmul S q.1 (LocalizedModule.mk (1 : S) ⟨a ^ k, pMem _ k⟩))
   (fun q₁ q₂ heq => by
    obtain ⟨⟨_, t, rfl⟩, ht⟩ := heq
    set k₁ := q₁.2.2.choose
    set k₂ := q₂.2.2.choose
    have ht' : (a ^ (t + k₂)) • q₁.1 = (a ^ (t + k₁)) • q₂.1 := by
     have hk1 : algebraMap S R a ^ k₁ = q₁.2.1 := q₁.2.2.choose_spec
     have hk2 : algebraMap S R a ^ k₂ = q₂.2.1 := q₂.2.2.choose_spec
     simp only [smul_def, smul_eq_mul, ← hk1, ← hk2] at ht
     rw [Algebra.smul_def, Algebra.smul_def, pow_add, pow_add, map_mul, map_mul,
      map_pow, map_pow, map_pow, mul_assoc, mul_assoc]; exact ht
    have hsplit : ∀ (r : R) (k m : ℕ), tmul S r (LocalizedModule.mk (1 : S) ⟨a ^ k, pMem a k⟩) = tmul S ((a ^ m) • r)
        (LocalizedModule.mk (1 : S) ⟨a ^ (k + m), pMem a (k + m)⟩) := fun r k m => by
     rw [smul_tmul, smul'_mk]; congr 1; exact mk_eq.mpr ⟨1, by simp [smul_def, pow_add, mul_comm]⟩
    rw [hsplit q₁.1 k₁ (t + k₂), hsplit q₂.1 k₂ (t + k₁), ht']
    have heq_k : k₁ + (t + k₂) = k₂ + (t + k₁) := by omega
    rw [heq_k])
 refine LinearEquiv.ofLinear fwd
  { toFun := inv
    map_add' := fun x y => by
     induction x using induction_on with
     | h r₁ q₁ =>
      induction y using induction_on with
      | h r₂ q₂ =>
       rw [mk_add_mk]; simp only [inv, liftOn_mk, smul_def, smul_eq_mul, coe_mul]
       set k₁ := q₁.2.choose
       set k₂ := q₂.2.choose
       set k₁₂ := (q₁ * q₂).2.choose
       have hk₁ : algebraMap S R a ^ k₁ = q₁.1 := q₁.2.choose_spec
       have hk₂ : algebraMap S R a ^ k₂ = q₂.1 := q₂.2.choose_spec
       have hk₁₂ : algebraMap S R a ^ k₁₂ = q₁.1 * q₂.1 := (q₁ * q₂).2.choose_spec
       have hred : ∀ (r : R) (u v : ℕ), algebraMap S R a ^ k₁₂ = algebraMap S R a ^ (u + v) → tmul S (algebraMap S R a ^ v * r)
          (LocalizedModule.mk (1 : S) ⟨a ^ k₁₂, pMem a k₁₂⟩) =
         tmul S r
          (LocalizedModule.mk (1 : S) ⟨a ^ u, pMem a u⟩) := fun r u v huv => by
        have hup : LocalizedModule.mk (1 : S) ⟨a ^ k₁₂, pMem a k₁₂⟩ = (a ^ u) • LocalizedModule.mk (1 : S) ⟨a ^ (k₁₂ + u), pMem a (k₁₂ + u)⟩ := by
         rw [smul'_mk]; exact mk_eq.mpr ⟨1, by
          simp only [smul_def, smul_eq_mul, pow_add, one_mul]; ring⟩
        rw [hup, ← smul_tmul, Algebra.smul_def, map_pow, ← mul_assoc, ← pow_add, ← huv, ← map_pow, ← Algebra.smul_def, smul_tmul, smul'_mk]; congr 1; exact mk_eq.mpr ⟨1, by
         simp only [smul_def, smul_eq_mul, pow_add, one_mul]; ring⟩
       rw [TensorProduct.add_tmul, ← hk₁, ← hk₂]; congr 1
       · exact hred r₁ k₁ k₂ (by rw [hk₁₂, pow_add, hk₁, hk₂])
       · exact hred r₂ k₂ k₁ (by rw [hk₁₂, pow_add, hk₁, hk₂, mul_comm])
    map_smul' := fun r x => by
     induction x using induction_on with
     | h r₁ q₁ =>
      simp only [inv, smul'_mk, liftOn_mk, smul_eq_mul, RingHom.id_apply, TensorProduct.smul_tmul'] }
  (LinearMap.ext fun x => by
   induction x using induction_on with
   | h r q =>
    simp only [LinearMap.comp_apply, coe_mk, AddHom.coe_mk, inv, fwd, liftOn_mk, TensorProduct.lift.tmul, toLocBil, map_one, one_mul, LinearMap.id_apply]
    set k := q.2.choose
    set k' := (pMem a k).choose
    refine mk_eq.mpr ⟨1, ?_⟩
    simp only [smul_def, one_smul, smul_eq_mul]
    have hkq : algebraMap S R a ^ k = q.1 := q.2.choose_spec
    have hkk' : a ^ k' = a ^ k := (pMem a k).choose_spec
    change q.1 * r = algebraMap S R a ^ k' * r
    rw [← hkq, ← map_pow, ← hkk', map_pow])
  (LinearMap.ext fun z => by
   refine TensorProduct.induction_on z (by simp only [map_zero]) (fun r x => ?_)
    (fun u v hu hv => by simp only [map_add] at hu hv ⊢; rw [hu, hv])
   induction x using induction_on with
   | h s p =>
    simp only [LinearMap.comp_apply, coe_mk, AddHom.coe_mk, fwd, inv, TensorProduct.lift.tmul, toLocBil, liftOn_mk, LinearMap.id_apply]
    set k := p.2.choose
    set k' := (pMem (algebraMap S R a) k).choose
    have hk' : algebraMap S R a ^ k' = algebraMap S R a ^ k := (pMem (algebraMap S R a) k).choose_spec
    have hkp : a ^ k = p.1 := p.2.choose_spec
    have hup : LocalizedModule.mk (1 : S) ⟨a ^ k', pMem a k'⟩ = (a ^ k) • LocalizedModule.mk (1 : S) ⟨a ^ (k' + k), pMem a (k' + k)⟩ := by
     rw [smul'_mk]; exact mk_eq.mpr ⟨1, by
      simp only [smul_def, smul_eq_mul, pow_add, one_mul]; ring⟩
    rw [hup, ← smul_tmul, show algebraMap S R s * r = s • r by
      rw [Algebra.smul_def], Algebra.smul_def (a ^ k), map_pow, ← hk', ← map_pow,
     ← Algebra.smul_def, smul_tmul, smul_tmul,
     smul'_mk, smul'_mk]
    congr 1
    refine mk_eq.mpr ⟨1, ?_⟩
    simp only [smul_def, one_smul, smul_eq_mul]
    rw [← hkp]; ring)
theorem tLocMk (S : Type) [CommRing S] (R : Type)
  [CommRing R] [Algebra S R] (a : S) (r : R) (s : S) (k : ℕ) :
  tensLocEqv S R a (tmul S r (LocalizedModule.mk s ⟨a ^ k, pMem _ k⟩)) = LocalizedModule.mk (algebraMap S R s * r) ⟨algebraMap S R a ^ k, pMem _ k⟩ := by
 change LocalizedModule.mk _ _ = LocalizedModule.mk _ _
 refine mk_eq.mpr ⟨1, ?_⟩
 simp only [smul_def, one_smul, smul_eq_mul]
 set m := (pMem a k).choose
 have hkk' : a ^ m = a ^ k := (pMem a k).choose_spec
 change algebraMap S R a ^ k * _ = algebraMap S R a ^ m * _
 rw [← map_pow, ← hkk', map_pow]
def topCechBaseChg (S : Type) [CommRing S] (R : Type)
  [CommRing R] [Algebra S R] {m : ℕ} (g : Fin m → S) :
  TopCech (fun j => algebraMap S R (g j)) R ≃ₗ[R] TensorProduct S R (TopCech g S) := by
 let gR : Fin m → R := fun j => algebraMap S R (g j)
 let P : S := ∏ j : Fin m, g j
 let PR : R := ∏ j : Fin m, gR j
 have hPR : algebraMap S R P = PR := map_prod (algebraMap S R) g univ
 have heP_ex : ∃ eP : TensorProduct S R (LocalizedModule (powers P) S) ≃ₗ[R]
   LocalizedModule (powers PR) R,
   ∀ (r : R) (s : S) (k : ℕ), eP (tmul S r (LocalizedModule.mk s ⟨P ^ k, pMem P k⟩)) = LocalizedModule.mk (algebraMap S R s * r) ⟨PR ^ k, pMem PR k⟩ := by
  refine ⟨(tensLocEqv S R P).trans
   { toFun := lRes (dvd_of_eq hPR) R
     map_add' := map_add _
     map_smul' := map_smul _
     invFun := lRes (dvd_of_eq hPR.symm) R
     left_inv := fun x => by
      change ((lRes _ R).comp (lRes _ R)) x = x; rw [lResC]
      induction x using induction_on with
      | h y t =>
       obtain ⟨k, rfl⟩ : ∃ k, (⟨_ ^ k, pMem _ k⟩ : powers _) = t := by
        obtain ⟨k, hk⟩ := t.2; exact ⟨k, Subtype.ext hk⟩
       rw [lResM _ (mul_one _).symm R, one_pow, one_smul]
     right_inv := fun x => by
      change ((lRes _ R).comp (lRes _ R)) x = x; rw [lResC]
      induction x using induction_on with
      | h y t =>
       obtain ⟨k, rfl⟩ : ∃ k, (⟨_ ^ k, pMem _ k⟩ : powers _) = t := by
        obtain ⟨k, hk⟩ := t.2; exact ⟨k, Subtype.ext hk⟩
       rw [lResM _ (mul_one _).symm R, one_pow, one_smul] }, fun r s k => ?_⟩
  dsimp only [LinearEquiv.trans_apply, LinearEquiv.coe_mk, coe_mk, AddHom.coe_mk]; rw [tLocMk, lResM _ (hPR.symm.trans (mul_one _).symm) R, one_pow, one_smul]
 let eP := heP_ex.choose
 have heP_mk := heP_ex.choose_spec
 have hfwd_ker : ∀ (r : R) (x : LocalizedModule (powers P) S), x ∈ topCechSub g S → eP (tmul S r x) ∈ topCechSub gR R := by
  intro r x hx
  refine iSup_induction (fun j : Fin m =>
   LinearMap.range (lRes (prod_dvd_prod_of_subset (univ.erase j)
    univ g (subset_univ _)) S))
   (motive := fun x => eP (tmul S r x) ∈ topCechSub gR R) hx
   (fun j z hz => ?_) (by rw [TensorProduct.tmul_zero, map_zero]; exact zero_mem _)
   (fun u v hu hv => by rw [TensorProduct.tmul_add, map_add]; exact add_mem hu hv)
  obtain ⟨y, rfl⟩ := hz
  induction y using induction_on with
  | h s t =>
   let Pj : S := ∏ l ∈ univ.erase j, g l
   obtain ⟨k, rfl⟩ : ∃ k, (⟨Pj ^ k, pMem Pj k⟩ : powers Pj) = t := by
    obtain ⟨k, hk⟩ := t.2; exact ⟨k, Subtype.ext hk⟩
   have hP_eq : P = Pj * g j := (Finset.prod_erase_mul univ g (mem_univ j)).symm
   have hPR_eq : PR = (∏ l ∈ univ.erase j, gR l) * gR j := (Finset.prod_erase_mul univ gR (mem_univ j)).symm
   rw [lResM _ hP_eq S, heP_mk]
   refine mem_iSup_of_mem j
    ⟨LocalizedModule.mk (algebraMap S R s * r) ⟨_ ^ k, pMem _ k⟩, ?_⟩
   rw [lResM _ hPR_eq R]
   simp only [smul_eq_mul, map_mul, map_pow, gR]; congr 1; ring
 let fwdMap (r : R) : LocalizedModule (powers P) S →ₗ[S] TopCech gR R :=
  { toFun := fun x => (topCechSub gR R).mkQ (eP (tmul S r x))
    map_add' := fun x y => by rw [TensorProduct.tmul_add, map_add, map_add]
    map_smul' := fun s x => by
     rw [RingHom.id_apply, ← smul_tmul, Algebra.smul_def s r, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul, IsScalarTower.algebraMap_smul] }
 let fwdBil : R →ₗ[S] TopCech g S →ₗ[S] TopCech gR R :=
  { toFun := fun r => liftQ (topCechSub g S) (fwdMap r) fun x hx =>
     (mk_eq_zero _).mpr (hfwd_ker r x hx)
    map_add' := fun r₁ r₂ => LinearMap.ext fun q =>
     Submodule.Quotient.induction_on _ q fun x => by
      change fwdMap (r₁ + r₂) x = fwdMap r₁ x + fwdMap r₂ x
      dsimp only [fwdMap, coe_mk, AddHom.coe_mk]; rw [TensorProduct.add_tmul, map_add, map_add]
    map_smul' := fun s r => LinearMap.ext fun q =>
     Submodule.Quotient.induction_on _ q fun x => by
      change fwdMap (s • r) x = s • fwdMap r x
      dsimp only [fwdMap, coe_mk, AddHom.coe_mk]
      rw [Algebra.smul_def s r, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul,
       map_smul, IsScalarTower.algebraMap_smul] }
 let rev : TensorProduct S R (TopCech g S) →ₗ[R] TopCech gR R :=
  { toFun := TensorProduct.lift fwdBil
    map_add' := map_add _
    map_smul' := fun r z => by
     refine TensorProduct.induction_on z (by rw [smul_zero, map_zero, smul_zero])
      (fun r' q => Submodule.Quotient.induction_on _ q fun x => ?_)
      (fun u v hu hv => by rw [smul_add, map_add, hu, hv, map_add, smul_add])
     change fwdMap (r * r') x = r • fwdMap r' x
     dsimp only [fwdMap, coe_mk, AddHom.coe_mk]
     rw [← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul] }
 let mkQR : TensorProduct S R (LocalizedModule (powers P) S) →ₗ[R]
   TensorProduct S R (TopCech g S) :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id (topCechSub g S).mkQ
 let fwd : TopCech gR R →ₗ[R] TensorProduct S R (TopCech g S) := liftQ (topCechSub gR R) (mkQR.comp eP.symm.toLinearMap) (fun z hz => by
   rw [LinearMap.mem_ker]
   refine iSup_induction (fun j : Fin m =>
    LinearMap.range (lRes (prod_dvd_prod_of_subset (univ.erase j)
     univ gR (subset_univ _)) R))
    (motive := fun z => mkQR (eP.symm z) = 0) hz
    (fun j z hz => ?_) (by rw [map_zero, map_zero])
    (fun u v hu hv => by rw [map_add, map_add, hu, hv, add_zero])
   obtain ⟨y, rfl⟩ := hz
   induction y using induction_on with
   | h r t =>
    let Pj : S := ∏ l ∈ univ.erase j, g l
    let PRj : R := ∏ l ∈ univ.erase j, gR l
    obtain ⟨k, rfl⟩ : ∃ k, (⟨PRj ^ k, ⟨k, rfl⟩⟩ : powers PRj) = t := by
     obtain ⟨k, hk⟩ := t.2; exact ⟨k, Subtype.ext hk⟩
    have hx : eP (tmul S r
      (lRes (prod_dvd_prod_of_subset (univ.erase j) univ g
       (subset_univ _)) S (LocalizedModule.mk 1 ⟨Pj ^ k, pMem _ k⟩))) =
      lRes (prod_dvd_prod_of_subset (univ.erase j) univ gR
       (subset_univ _)) R (LocalizedModule.mk r ⟨PRj ^ k, pMem _ k⟩) := by
     rw [lResM _ (Finset.prod_erase_mul univ g (mem_univ j)).symm S, lResM _ (Finset.prod_erase_mul univ gR (mem_univ j)).symm R, heP_mk]
     simp only [smul_eq_mul, map_mul, map_pow, map_one, gR]; congr 1; ring
    rw [← hx, eP.symm_apply_apply]; simp only [mkQR, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_apply, Submodule.mkQ_apply]
    have hjmem : lRes (prod_dvd_prod_of_subset (univ.erase j) univ g
      (subset_univ _)) S (LocalizedModule.mk 1 ⟨Pj ^ k, pMem _ k⟩) ∈
      topCechSub g S := mem_iSup_of_mem j ⟨_, rfl⟩
    rw [(mk_eq_zero _).mpr hjmem, TensorProduct.tmul_zero])
 refine LinearEquiv.ofLinear fwd rev ?_ ?_
 · apply LinearMap.ext; intro z
   refine TensorProduct.induction_on z (by simp only [map_zero, LinearMap.comp_apply, LinearMap.id_apply]) (fun r q => ?_)
    (fun u v hu hv => by simp only [map_add] at hu hv ⊢; rw [hu, hv])
   induction q using Submodule.Quotient.induction_on with
   | H x =>
    change mkQR (eP.symm (eP (tmul S r x))) = _
    rw [eP.symm_apply_apply]; rfl
 · apply LinearMap.ext; intro q
   induction q using Submodule.Quotient.induction_on with
   | H z =>
    change rev (mkQR (eP.symm z)) = (topCechSub gR R).mkQ z
    have hrm : ∀ w, rev (mkQR w) = (topCechSub gR R).mkQ (eP w) := fun w =>
     TensorProduct.induction_on w (by simp only [map_zero]) (fun _ _ => rfl)
      (fun _ _ hu hv => by simp only [map_add] at hu hv ⊢; rw [hu, hv])
    rw [hrm, eP.apply_symm_apply]
def shiftVars (T : Type) [CommRing T] (z : T) (m : ℕ) :
  Fin m → MvS (Fin m) T :=
 fun j => if j.1 < 2 then C z * X j else X j
def onesExp (m k : ℕ) : Fin m →₀ ℕ := equivFunOnFinite.symm (fun _ => k)
def eBox (m k : ℕ) : Finset (Fin m →₀ ℕ) := (Fintype.piFinset fun _ : Fin m => range k).map
  equivFunOnFinite.symm.toEmbedding
theorem memBox {m k : ℕ} (β : Fin m →₀ ℕ) :
  β ∈ eBox m k ↔ ∀ j : Fin m, β j < k := by
 simp only [eBox, Finset.mem_map, Fintype.mem_piFinset, mem_range, Equiv.toEmbedding_apply]; exact ⟨fun ⟨_, hf, hβ⟩ j => hβ ▸ hf j,
  fun h => ⟨β, h, equivFunOnFinite.symm_apply_apply β⟩⟩
def bCmp {m : ℕ} (k : ℕ) (β : Fin m →₀ ℕ) : Fin m →₀ ℕ := equivFunOnFinite.symm (fun j => k - 1 - β j)
@[simp] private theorem allOnesExp_apply (m k : ℕ) (j : Fin m) : onesExp m k j = k := rfl
@[simp] private theorem bCmpA {m : ℕ} (k : ℕ) (β : Fin m →₀ ℕ) (j : Fin m) :
  bCmp k β j = k - 1 - β j := rfl
theorem prdXM (T : Type*) [CommRing T] {m : ℕ} (A : Finset (Fin m))
  (k : ℕ) :
  (∏ j ∈ A, (X j : MvS (Fin m) T)) ^ k = monomial
    (equivFunOnFinite.symm (fun j => if j ∈ A then k else 0)) (1 : T) := by
 have h1 : ∏ j ∈ A, (X j : MvS (Fin m) T) = monomial
    (equivFunOnFinite.symm (fun j => if j ∈ A then 1 else 0)) (1 : T) := by
  induction A using cons_induction with
  | empty =>
   simp only [prod_empty, notMem_empty, ↓reduceIte]
   have h0 : equivFunOnFinite.symm (fun _ : Fin m => (0 : ℕ)) = 0 := by ext j; simp
   rw [h0, MvPowerSeries.monomial_zero_eq_C_apply, map_one]
  | cons a B ha ih =>
   rw [prod_cons, ih, MvPowerSeries.X_def, monomial_mul_monomial, mul_one]
   refine congrArg (monomial · (1 : T)) (Finsupp.ext fun j => ?_)
   change (single a 1 : Fin m →₀ ℕ) j + (if j ∈ B then 1 else 0) =
    if j ∈ Finset.cons a B ha then 1 else 0
   by_cases hja : j = a
   · subst hja; simp [ha]
   · simp [hja, single_eq_of_ne (Ne.symm hja)]
 rw [h1]
 induction k with
 | zero =>
  simp only [pow_zero, ite_self]
  have h0 : equivFunOnFinite.symm (fun _ : Fin m => (0 : ℕ)) = 0 := by ext j; simp
  rw [h0, MvPowerSeries.monomial_zero_eq_C_apply, map_one]
 | succ k ih =>
  rw [pow_succ, ih, monomial_mul_monomial, mul_one]
  refine congrArg (monomial · (1 : T)) (Finsupp.ext fun j => ?_)
  change (if j ∈ A then k else 0) + (if j ∈ A then 1 else 0) = if j ∈ A then k + 1 else 0
  by_cases hj : j ∈ A <;> simp [hj]
theorem cfCMM {T : Type*} [CommRing T] {m : ℕ} (c : T)
  (δ α : Fin m →₀ ℕ) (F : MvS (Fin m) T) :
  coeff α (C c * monomial δ 1 * F) =
   if δ ≤ α then c * coeff (α - δ) F else 0 := by
 rw [mul_assoc, coeff_C_mul, coeff_monomial_mul]
 split_ifs <;> simp
theorem shPrdP (T : Type) [CommRing T] (z : T) {m : ℕ} (hm : 2 ≤ m)
  (k : ℕ) :
  (∏ j : Fin m, shiftVars T z m j) ^ k = C (z ^ (2 * k)) * monomial (onesExp m k) 1 := by
 have hbase : (∏ j : Fin m, shiftVars T z m j) = C (z ^ 2) * monomial (onesExp m 1) 1 := by
  let j0 : Fin m := ⟨0, by omega⟩
  let j1 : Fin m := ⟨1, by omega⟩
  have hsplit : ∀ j : Fin m, shiftVars T z m j = (if j.1 < 2 then C z else 1) * X j := fun j => by
   simp only [shiftVars]; split_ifs <;> simp
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  have h1 := prdXM T (univ : Finset (Fin m)) 1
  simp only [pow_one, mem_univ, ↓reduceIte] at h1
  rw [h1]; congr 1
  have hfilt : (univ.filter (fun j : Fin m => j.1 < 2)) = {j0, j1} := by
   ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff, j0, j1]; omega
  rw [← Finset.prod_filter, hfilt, Finset.prod_pair (by simp [Fin.ext_iff, j0, j1]), sq, map_mul]
 rw [hbase, mul_pow, ← map_pow, ← pow_mul]; congr 1
 have hk := prdXM T (univ : Finset (Fin m)) k
 have h1 := prdXM T (univ : Finset (Fin m)) 1
 simp only [mem_univ, ↓reduceIte, pow_one] at hk h1; dsimp only [onesExp]; rw [← h1, hk]
def topCechShiftInv (T : Type) [CommRing T] (z : T)
  (hz : z ∈ nonZeroDivisors T) {m : ℕ} (hm : 2 ≤ m) :
  TopCech (shiftVars T z m) (MvS (Fin m) T) ≃ₗ[MvS (Fin m) T]
   InvPoly T m (Away z) := by
 let R := MvS (Fin m) T
 let L := Away z
 let g := shiftVars T z m
 let P : R := ∏ j : Fin m, g j
 have hz_reg : ∀ (k : ℕ) (t : T), z ^ k * t = 0 → t = 0 := fun k t h =>
  (mem_nonZeroDivisors_iff.mp (Submonoid.pow_mem (nonZeroDivisors T) hz k)).1 t h
 have hmk_add : ∀ (a b : T) (n : ℕ), IsLocalization.mk' L (a + b) ⟨z ^ n, pMem z n⟩ = IsLocalization.mk' L a ⟨z ^ n, pMem z n⟩ + IsLocalization.mk' L b ⟨z ^ n, pMem z n⟩ := fun a b n => by
  rw [← IsLocalization.mk'_add, IsLocalization.mk'_eq_iff_eq]
  simp only [coe_mul, ← map_mul]; congr 1; ring
 have hP_reg : ∀ (k : ℕ) (F : R), P ^ k * F = 0 → F = 0 := fun k F h => by
  ext α
  have hc := congrArg (coeff (α + onesExp m k)) h
  rw [shPrdP T z hm k, cfCMM, if_pos le_add_self, add_tsub_cancel_right, map_zero] at hc; exact hz_reg (2 * k) _ hc
 let evalRaw (F : R) (k : ℕ) : (Fin m →₀ ℕ) →₀ L := (∑ β ∈ eBox m k, single β (IsLocalization.mk' L (coeff (bCmp k β) F)
    ⟨z ^ (2 * k), pMem _ (2 * k)⟩) : (Fin m →₀ ℕ) →₀ L)
 have heval_coeff : ∀ (F : R) (k : ℕ) (β : Fin m →₀ ℕ), ((evalRaw F k : (Fin m →₀ ℕ) →₀ L) β) =
    if β ∈ eBox m k then
     IsLocalization.mk' L (coeff (bCmp k β) F)
      ⟨z ^ (2 * k), pMem _ (2 * k)⟩
    else 0 := fun F k β => by
  simp only [evalRaw, Finsupp.finsetSum_apply, single_apply]
  by_cases hβ : β ∈ eBox m k
  · rw [if_pos hβ, sum_eq_single β (fun _ _ hne => if_neg hne)
     (fun h => absurd hβ h), if_pos rfl]
  · rw [if_neg hβ]
    exact sum_eq_zero fun γ hγ => if_neg (fun h : γ = β => hβ (h ▸ hγ))
 have heval_scale : ∀ (F : R) (k d : ℕ), evalRaw (P ^ d * F) (d + k) = evalRaw F k := by
  intro F k d; refine Finsupp.ext fun β => ?_
  change ((evalRaw (P ^ d * F) (d + k) : (Fin m →₀ ℕ) →₀ L) β) = ((evalRaw F k : (Fin m →₀ ℕ) →₀ L) β)
  rw [heval_coeff, heval_coeff, shPrdP T z hm d, cfCMM]
  by_cases hβk : β ∈ eBox m k
  · have hβdk : β ∈ eBox m (d + k) := (memBox β).mpr fun j =>
     lt_of_lt_of_le ((memBox β).mp hβk j) (Nat.le_add_left k d)
    have hle : onesExp m d ≤ bCmp (d + k) β := fun j => by
     have := (memBox β).mp hβk j; simp only [allOnesExp_apply, bCmpA]; omega
    have hsub : bCmp (d + k) β - onesExp m d = bCmp k β := by
     ext j; have := (memBox β).mp hβk j
     simp only [tsub_apply, allOnesExp_apply, bCmpA]; omega
    rw [if_pos hβdk, if_pos hβk, if_pos hle, hsub, IsLocalization.mk'_eq_iff_eq]
    simp only [← map_mul, ← pow_add]; congr 1; ring
  · rw [if_neg hβk]
    by_cases hβdk : β ∈ eBox m (d + k)
    · rw [if_pos hβdk, if_neg (fun hle => hβk ((memBox β).mpr fun j => by
       have := hle j; have := (memBox β).mp hβdk j
       simp only [allOnesExp_apply, bCmpA] at *; omega)),
       IsLocalization.mk'_zero]
    · rw [if_neg hβdk]
 have heval_eq : ∀ (F₁ F₂ : R) (k₁ k₂ : ℕ), P ^ k₂ * F₁ = P ^ k₁ * F₂ → evalRaw F₁ k₁ = evalRaw F₂ k₂ := fun F₁ F₂ k₁ k₂ h => by
  rw [← heval_scale F₁ k₁ k₂, h, add_comm, heval_scale F₂ k₂ k₁]
 let Φ : LocalizedModule (powers P) R →ₗ[R] InvPoly T m L :=
  { toFun := fun z => liftOn z (fun p => evalRaw p.1 p.2.2.choose)
     (fun p₁ p₂ heq => by
      obtain ⟨⟨_, r, rfl⟩, hr⟩ := heq
      have hk1 : P ^ p₁.2.2.choose = p₁.2.1 := p₁.2.2.choose_spec
      have hk2 : P ^ p₂.2.2.choose = p₂.2.1 := p₂.2.2.choose_spec
      have h0 : P ^ r * (P ^ p₂.2.2.choose * p₁.1 - P ^ p₁.2.2.choose * p₂.1) = 0 := by
       rw [mul_sub, sub_eq_zero]; simp only [smul_def, smul_eq_mul] at hr
       rw [← hk1, ← hk2] at hr; exact hr
      exact heval_eq _ _ _ _ (sub_eq_zero.mp (hP_reg r _ h0)))
    map_add' := fun x y => by
     induction x using induction_on with
     | h F₁ s₁ =>
      induction y using induction_on with
      | h F₂ s₂ =>
       rw [mk_add_mk]
       change evalRaw (s₂.1 * F₁ + s₁.1 * F₂) _ = evalRaw F₁ _ + evalRaw F₂ _
       have hadd : ∀ (A B : R) (k : ℕ), evalRaw (A + B) k = evalRaw A k + evalRaw B k :=
        fun A B k => Finsupp.ext fun β => by
         change ((evalRaw (A + B) k : (Fin m →₀ ℕ) →₀ L) β) = ((evalRaw A k : (Fin m →₀ ℕ) →₀ L) β) + ((evalRaw B k : (Fin m →₀ ℕ) →₀ L) β)
         simp only [heval_coeff, map_add]
         split_ifs <;> simp [hmk_add]
       set k1 := s₁.2.choose
       set k2 := s₂.2.choose
       set k12 := (s₁ * s₂).2.choose
       have hk1 : P ^ k1 = s₁.1 := s₁.2.choose_spec
       have hk2 : P ^ k2 = s₂.1 := s₂.2.choose_spec
       have hk12 : P ^ k12 = s₁.1 * s₂.1 := (s₁ * s₂).2.choose_spec
       rw [hadd]; congr 1
       · refine heval_eq _ _ _ _ ?_
         change P ^ k1 * (s₂.1 * F₁) = P ^ k12 * F₁
         rw [hk1, hk12]; ring
       · refine heval_eq _ _ _ _ ?_
         change P ^ k2 * (s₁.1 * F₂) = P ^ k12 * F₂
         rw [hk2, hk12]; ring
    map_smul' := fun G x => by
     induction x using induction_on with
     | h F s =>
      simp only [smul'_mk, smul_eq_mul, liftOn_mk, RingHom.id_apply]
      set k := s.2.choose
      let ipSMul : MvS (Fin m) T → ((Fin m →₀ ℕ) →₀ L) → (Fin m →₀ ℕ) →₀ L :=
       fun A v => (instModuleInversePoly T m L).smul A v
      have hsmul1 : ∀ (γ β : Fin m →₀ ℕ) (c : L), ipSMul G (single γ c) β =
         if β ≤ γ then coeff (γ - β) G • c else 0 := fun γ β c => by
       change ((single γ c).sum fun γ' c' =>
        (Finset.Iic γ').sum fun δ =>
         single (γ' - δ) (coeff δ G • c')) β = _
       rw [Finsupp.sum_single_index (by simp), Finsupp.finsetSum_apply]
       split_ifs with hβ
       · rw [sum_eq_single (γ - β)]
         · have hsub : γ - (γ - β) = β := by ext j; exact Nat.sub_sub_self (hβ j)
           simp [hsub]
         · intro δ hδ hne
           have hne' : β ≠ γ - δ := fun heq => hne (by
            ext j; have := Finset.mem_Iic.mp hδ j
            have := congrArg (fun f : Fin m →₀ ℕ => f j) heq
            simp only [tsub_apply] at *; omega)
           simp [hne'.symm]
         · intro hmem; exact absurd (Finset.mem_Iic.mpr fun j => Nat.sub_le _ _) hmem
       · refine sum_eq_zero fun δ _ => ?_
         have hne : γ - δ ≠ β := fun heq => hβ (heq ▸ fun j => Nat.sub_le _ _)
         simp [hne]
      refine Finsupp.ext fun β => ?_
      change ((evalRaw (G * F) k : (Fin m →₀ ℕ) →₀ L) β) = ipSMul G (evalRaw F k) β
      have hrhs : ipSMul G (evalRaw F k) β = ∑ γ ∈ (eBox m k).filter (fun γ => β ≤ γ), coeff (γ - β) G •
          IsLocalization.mk' L (coeff (bCmp k γ) F)
           ⟨z ^ (2 * k), pMem _ (2 * k)⟩ := by
       have hsum_smul : ∀ (A : Finset (Fin m →₀ ℕ)) (f : (Fin m →₀ ℕ) → (Fin m →₀ ℕ) →₀ L), ipSMul G (∑ γ ∈ A, f γ) = ∑ γ ∈ A, ipSMul G (f γ) := fun A f => by
        induction A using cons_induction with
        | empty => exact (instModuleInversePoly T m L).smul_zero G
        | cons a B ha ih =>
         have hsc : (∑ γ ∈ Finset.cons a B ha, f γ) = f a + ∑ γ ∈ B, f γ := sum_cons ha
         rw [hsc, sum_cons ha, ← ih]; exact (instModuleInversePoly T m L).smul_add G _ _
       dsimp only [evalRaw]
       rw [hsum_smul (eBox m k) (fun γ => single γ
        (IsLocalization.mk' L (coeff (bCmp k γ) F)
         ⟨z ^ (2 * k), pMem _ (2 * k)⟩)), Finsupp.finsetSum_apply]
       simp_rw [hsmul1, sum_filter]
      rw [heval_coeff, hrhs]
      by_cases hβ : β ∈ eBox m k
      · rw [if_pos hβ, coeff_mul]
        have hsum_mk : ∀ (S : Finset ((Fin m →₀ ℕ) × (Fin m →₀ ℕ)))
          (f : (Fin m →₀ ℕ) × (Fin m →₀ ℕ) → T),
          IsLocalization.mk' L (∑ p ∈ S, f p) ⟨z ^ (2 * k), pMem _ (2 * k)⟩ = ∑ p ∈ S, IsLocalization.mk' L (f p) ⟨z ^ (2 * k), pMem _ (2 * k)⟩ := by
         intro S f
         induction S using cons_induction with
         | empty => simp
         | cons a B ha ih =>
          rw [sum_cons, sum_cons, ← ih, hmk_add]
        rw [hsum_mk]; symm
        refine Finset.sum_bij (fun γ _ => (γ - β, bCmp k γ))
         (fun γ hγ => by
          obtain ⟨hγb, hle⟩ := mem_filter.mp hγ
          rw [mem_antidiagonal]; ext j
          have := (memBox γ).mp hγb j; have := hle j
          simp only [Finsupp.add_apply, tsub_apply, bCmpA]; omega)
         (fun γ₁ h₁ γ₂ h₂ heq => by
          ext j
          have := congrArg (fun f : Fin m →₀ ℕ => f j) (congrArg Prod.fst heq)
          have := (mem_filter.mp h₁).2 j; have := (mem_filter.mp h₂).2 j
          simp only [tsub_apply] at *; omega)
         (fun p hp => by
          rw [mem_antidiagonal] at hp
          refine ⟨β + p.1, mem_filter.mpr ⟨(memBox _).mpr fun j => ?_, le_self_add⟩, Prod.ext (add_tsub_cancel_left β p.1) ?_⟩
          · have := (memBox β).mp hβ j
            have := congrArg (fun f : Fin m →₀ ℕ => f j) hp
            simp only [Finsupp.add_apply, bCmpA] at *; omega
          · ext j
            have := (memBox β).mp hβ j
            have := congrArg (fun f : Fin m →₀ ℕ => f j) hp
            simp only [Finsupp.add_apply, bCmpA] at *
            omega)
         (fun _ _ => by rw [IsLocalization.smul_mk'])
      · rw [if_neg hβ]; symm; apply sum_eq_zero
        intro γ hγ
        obtain ⟨hγb, hle⟩ := mem_filter.mp hγ
        exact absurd ((memBox β).mpr fun j =>
         lt_of_le_of_lt (hle j) ((memBox γ).mp hγb j)) hβ }
 have hΦ_mk : ∀ (F : R) (k : ℕ), Φ (LocalizedModule.mk F ⟨P ^ k, pMem _ k⟩) = evalRaw F k :=
  fun F k => heval_eq F F _ k (by
   have hk : P ^ (pMem P k).choose = P ^ k := (pMem P k).choose_spec
   rw [hk])
 have hXk : ∀ (j : Fin m) (k : ℕ), (X j : R) ^ k = monomial (single j k) 1 := fun j k => by
  have := prdXM T ({j} : Finset (Fin m)) k
  rw [prod_singleton] at this; rw [this]
  refine congrArg (fun d => monomial d (1 : T)) (Finsupp.ext fun l => ?_)
  change (if l ∈ ({j} : Finset (Fin m)) then k else 0) = single j k l
  by_cases hlj : l = j
  · subst hlj; simp
  · simp [hlj, single_eq_of_ne (Ne.symm hlj)]
 have hle_ker : topCechSub g R ≤ ker Φ := by
  refine iSup_le fun j => ?_
  rintro _ ⟨y, rfl⟩
  induction y using induction_on with
  | h H s =>
   let Pj : R := ∏ l ∈ univ.erase j, g l
   obtain ⟨k, rfl⟩ : ∃ k, (⟨Pj ^ k, ⟨k, rfl⟩⟩ : powers Pj) = s := by
    obtain ⟨k, hk⟩ := s.2; exact ⟨k, Subtype.ext hk⟩
   rw [LinearMap.mem_ker, lResM _
    (Finset.prod_erase_mul univ g (mem_univ j)).symm, smul_eq_mul, hΦ_mk]
   refine Finsupp.ext fun β => ?_
   change ((evalRaw (g j ^ k * H) k : (Fin m →₀ ℕ) →₀ L) β) = 0
   rw [heval_coeff]
   split_ifs with hβ
   · have hg_pow : ∃ c : T, g j ^ k = C c * monomial (single j k) 1 := by
      dsimp only [g, shiftVars]; split_ifs
      · exact ⟨z ^ k, by rw [mul_pow, ← map_pow, hXk j k]⟩
      · exact ⟨1, by rw [map_one, one_mul, hXk j k]⟩
     obtain ⟨c, hc⟩ := hg_pow
     rw [hc, cfCMM, if_neg (fun hle => by
      have := hle j; have := (memBox β).mp hβ j
      simp only [single_eq_same, bCmpA] at *; omega), IsLocalization.mk'_zero]
   · rfl
 have hker_le : ker Φ ≤ topCechSub g R := by
  intro x hx
  induction x using induction_on with
  | h F s =>
   obtain ⟨k, rfl⟩ : ∃ k, (⟨P ^ k, pMem P k⟩ : powers P) = s := by
    obtain ⟨k, hk⟩ := s.2; exact ⟨k, Subtype.ext hk⟩
   rw [LinearMap.mem_ker, hΦ_mk] at hx
   have hcoeff0 : ∀ α : Fin m →₀ ℕ, (∀ j : Fin m, α j < k) → coeff α F = 0 := by
    intro α hα
    let β : Fin m →₀ ℕ := bCmp k α
    have hβ : β ∈ eBox m k := (memBox β).mpr fun j => by
     have := hα j; simp only [β, bCmpA]; omega
    have hcomp : bCmp k β = α := by
     ext j; have := hα j; simp only [β, bCmpA]; omega
    have h0 := congrArg (fun f : (Fin m →₀ ℕ) →₀ L => f β)
     (show (evalRaw F k : (Fin m →₀ ℕ) →₀ L) = 0 from hx)
    rw [heval_coeff, if_pos hβ, hcomp, Finsupp.zero_apply, IsLocalization.mk'_eq_zero_iff] at h0
    obtain ⟨⟨_, r, rfl⟩, hr⟩ := h0
    exact hz_reg r _ hr
   let Hj (j : Fin m) : R := fun γ =>
    if ∀ l < j, (γ + single j k) l < k then
     coeff (γ + single j k) F
    else 0
   have hF_sum : F = ∑ j : Fin m, monomial (single j k) 1 * Hj j := by
    ext α; rw [map_sum]
    by_cases hall : ∀ j : Fin m, α j < k
    · rw [hcoeff0 α hall]; symm; apply sum_eq_zero; intro j _
      rw [coeff_monomial_mul, if_neg (fun hle => by have := hle j; have := hall j; simp at *; omega)]
    · have hex : ∃ j : Fin m, k ≤ α j := by
       by_contra h; exact hall fun j => Nat.lt_of_not_ge fun hge => h ⟨j, hge⟩
      let Sge : Finset (Fin m) := univ.filter (fun j => k ≤ α j)
      have hSne : Sge.Nonempty :=
       let ⟨j, hj⟩ := hex; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
      let j₀ : Fin m := Sge.min' hSne
      have hj₀_ge : k ≤ α j₀ := (mem_filter.mp (Finset.min'_mem Sge hSne)).2
      have hj₀_min : ∀ l < j₀, α l < k := fun l hl => Nat.lt_of_not_ge fun hge =>
       not_lt_of_ge (Finset.min'_le Sge l
        (mem_filter.mpr ⟨mem_univ l, hge⟩)) hl
      rw [sum_eq_single j₀]
      · have hle : single j₀ k ≤ α := fun l => by
         by_cases hlj : l = j₀
         · subst hlj; simpa using hj₀_ge
         · rw [single_eq_of_ne hlj]; exact Nat.zero_le _
        rw [coeff_monomial_mul, if_pos hle, one_mul]
        change coeff α F =
         if ∀ l < j₀, (α - single j₀ k + single j₀ k) l < k then _ else 0
        rw [tsub_add_cancel_of_le hle, if_pos hj₀_min]
      · intro j _ hne
        rw [coeff_monomial_mul]
        split_ifs with hle
        · rw [one_mul]
          have hj₀_lt : j₀ < j := lt_of_le_of_ne (Finset.min'_le Sge j
           (mem_filter.mpr ⟨mem_univ j, by simpa using hle j⟩)) hne.symm
          change (if ∀ l < j, (α - single j k + single j k) l < k then _
           else 0) = 0
          rw [tsub_add_cancel_of_le hle, if_neg (fun h => not_lt_of_ge hj₀_ge (h j₀ hj₀_lt))]
        · rfl
      · intro h; exact absurd (mem_univ j₀) h
   have hmk_sum : ∀ (A : Finset (Fin m)) (f : Fin m → R), LocalizedModule.mk (∑ j ∈ A, f j) ⟨P ^ k, pMem _ k⟩ = ∑ j ∈ A, LocalizedModule.mk (f j) ⟨P ^ k, pMem _ k⟩ := by
    intro A f
    induction A using cons_induction with
    | empty =>
     rw [sum_empty, sum_empty, ← zero_mk 1]; exact mk_eq.mpr ⟨1, by simp [smul_def]⟩
    | cons a B ha ih =>
     rw [sum_cons, sum_cons, ← ih, mk_add_mk]; exact mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul]; ring⟩
   rw [hF_sum, hmk_sum]
   refine Submodule.sum_mem _ fun j _ => mem_iSup_of_mem j ?_
   let Pj : R := ∏ l ∈ univ.erase j, g l
   have hP_eq : P = Pj * g j := (Finset.prod_erase_mul univ g (mem_univ j)).symm
   by_cases hj2 : j.1 < 2
   · have hgj : g j = C z * X j := if_pos hj2
     refine ⟨LocalizedModule.mk
      ((∏ l ∈ univ.erase j, (X l : R)) ^ k * Hj j)
      ⟨Pj ^ (2 * k), pMem _ (2 * k)⟩, ?_⟩
     rw [lResM _ hP_eq R, smul_eq_mul]
     refine mk_eq.mpr ⟨1, ?_⟩
     simp only [smul_def, one_smul, smul_eq_mul]
     have hXall : (∏ l ∈ univ.erase j, (X l : R)) ^ k * (X j : R) ^ k = monomial (onesExp m k) 1 := by
      rw [← mul_pow, Finset.prod_erase_mul univ _ (mem_univ j), prdXM]; exact congrArg (fun d => monomial d (1 : T))
       (Finsupp.ext fun l => if_pos (mem_univ l))
     have hkey : g j ^ (2 * k) * (∏ l ∈ univ.erase j, (X l : R)) ^ k = P ^ k * (X j : R) ^ k := by
      have h1 : g j ^ (2 * k) * (∏ l ∈ univ.erase j, (X l : R)) ^ k = C (z ^ (2 * k)) * ((∏ l ∈ univ.erase j, (X l : R)) ^ k * (X j : R) ^ k) * (X j : R) ^ k := by
       rw [hgj, mul_pow, ← map_pow, show 2 * k = k + k by omega, pow_add (X j)]; ring
      rw [h1, hXall, ← shPrdP T z hm k]
     rw [← hXk j k, ← mul_assoc (g j ^ (2 * k)), hkey]; ring
   · refine ⟨LocalizedModule.mk (Hj j) ⟨Pj ^ k, pMem _ k⟩, ?_⟩
     rw [lResM _ hP_eq R, smul_eq_mul, ← hXk j k, show g j = X j from if_neg hj2]
 have hsurj : Function.Surjective Φ := fun w => by
  change ∃ x, Φ x = (w : (Fin m →₀ ℕ) →₀ L)
  refine Finsupp.induction (w : (Fin m →₀ ℕ) →₀ L) ⟨0, map_zero Φ⟩ ?_
  intro β q _ _ _ ⟨x₂, hx₂⟩
  obtain ⟨t, ⟨_, r, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (powers z) q
  let k : ℕ := max r (univ.sup β + 1)
  have hβ : β ∈ eBox m k := (memBox β).mpr fun j =>
   lt_of_lt_of_le (Nat.lt_succ_self (β j))
    (le_trans (Nat.add_le_add_right (Finset.le_sup (mem_univ j)) 1) (le_max_right _ _))
  let F : R := monomial (bCmp k β) (z ^ (2 * k - r) * t)
  have hF : evalRaw F k = (single β
    (IsLocalization.mk' L t ⟨z ^ r, pMem _ r⟩) : (Fin m →₀ ℕ) →₀ L) := by
   refine Finsupp.ext fun γ => ?_
   change ((evalRaw F k : (Fin m →₀ ℕ) →₀ L) γ) = _
   rw [heval_coeff, single_apply]
   by_cases hγβ : γ = β
   · subst hγβ
     rw [if_pos hβ, if_pos rfl, MvPowerSeries.coeff_monomial_same, IsLocalization.mk'_eq_iff_eq]
     simp only [← map_mul, ← pow_add]; congr 1
     have hrk : r ≤ k := le_max_left _ _
     rw [← mul_assoc, ← pow_add, show r + (2 * k - r) = 2 * k by omega]
   · rw [if_neg (Ne.symm hγβ)]
     split_ifs with hγ
     · rw [MvPowerSeries.coeff_monomial_ne (fun heq => hγβ (by
        ext j
        have := (memBox γ).mp hγ j; have := (memBox β).mp hβ j
        have := congrArg (fun f : Fin m →₀ ℕ => f j) heq
        simp only [bCmpA] at *; omega)),
        IsLocalization.mk'_zero]
     · rfl
  exact ⟨LocalizedModule.mk F ⟨P ^ k, pMem _ k⟩ + x₂, by rw [map_add, hΦ_mk, hF, hx₂]; rfl⟩
 exact LinearEquiv.ofBijective (liftQ (topCechSub g R) Φ hle_ker)
  ⟨fun q₁ q₂ h => by
    induction q₁ using Submodule.Quotient.induction_on with
    | H x₁ =>
     induction q₂ using Submodule.Quotient.induction_on with
     | H x₂ =>
      refine (Submodule.Quotient.eq _).mpr (hker_le ?_)
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]; exact h,
   fun w => let ⟨x, hx⟩ := hsurj w; ⟨Submodule.Quotient.mk x, hx⟩⟩
end Sec2B
section Sec3A
open MvPolynomial (C IsHomogeneous X X_ne_zero X_pow_eq_monomial aeval aeval_C aeval_X algebraMap_eq coeff coeff_C coeff_monomial coeff_monomial_mul coeff_monomial_mul' coeff_pderiv coeff_smul coeff_sum coeff_zero isHomogeneous_C isHomogeneous_X le_totalDegree mem_support_iff monomial monomial_eq monomial_mul notMem_support_iff pderiv pderiv_C pderiv_X pderiv_monomial rename smul_monomial support_add)
def minors2 {R : Type} [CommRing R] (A : Fin 2 → Fin 3 → R) : Fin 3 → R := ![A 0 1 * A 1 2 - A 0 2 * A 1 1, A 0 2 * A 1 0 - A 0 0 * A 1 2, A 0 0 * A 1 1 - A 0 1 * A 1 0]
def entries1 {R : Type} [CommRing R] (A : Fin 2 → Fin 3 → R) : Fin 6 → R := ![A 0 0, A 1 0, A 0 1, A 0 2, A 1 1, A 1 2]
abbrev S0 : Type := MvP (Fin 6) ℚ
def gMat : Fin 2 → Fin 3 → S0
 | 0, 0 => X 0
 | 0, 1 => X 2
 | 0, 2 => X 3
 | 1, 0 => X 1
 | 1, 1 => X 4
 | 1, 2 => X 5
abbrev gD : Fin 3 → S0 := minors2 gMat
abbrev gP : S0 := cPrd gD univ
theorem entries1_genMat : entries1 gMat = (X : Fin 6 → S0) := by
 funext i; fin_cases i <;> rfl
theorem gPEq : gP = gD 0 * gD 1 * gD 2 := by
 simp [gP, cPrd, prod_univ_three, mul_assoc]
theorem genDHom (j : Fin 3) : (gD j).IsHomogeneous 2 := by
 have hX : ∀ a : Fin 6, (X a : S0).IsHomogeneous 1 := isHomogeneous_X ℚ
 have hmul : ∀ a b : Fin 6, (X a * X b : S0).IsHomogeneous 2 :=
  fun a b => (hX a).mul (hX b)
 fin_cases j
 · exact (hmul 2 5).sub (hmul 3 4)
 · exact (hmul 3 1).sub (hmul 0 5)
 · exact (hmul 0 4).sub (hmul 2 1)
theorem genPHom : gP.IsHomogeneous 6 := by
 rw [gPEq]; exact ((genDHom 0).mul (genDHom 1)).mul (genDHom 2)
theorem cramerSyz (a : Fin 6) :
  ∃ (j j₁ j₂ : Fin 3) (c₁ c₂ : S0), j₁ ≠ j ∧ j₂ ≠ j ∧ X a * gD j = c₁ * gD j₁ + c₂ * gD j₂ := by
 have hr (x y z d0 d1 d2 : S0) (h : x * d0 + y * d1 + z * d2 = 0) :
   x * d0 = (-y) * d1 + (-z) * d2 := by linear_combination h
 have h0 : X 0 * gD 0 + X 2 * gD 1 + X 3 * gD 2 = 0 := by
  dsimp [gD, minors2, gMat]; ring
 have h1 : X 1 * gD 0 + X 4 * gD 1 + X 5 * gD 2 = 0 := by
  dsimp [gD, minors2, gMat]; ring
 fin_cases a
 all_goals dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
 · exact ⟨0, 1, 2, -X 2, -X 3, by omega, by omega, by linear_combination h0⟩
 · exact ⟨0, 1, 2, -X 4, -X 5, by omega, by omega, by linear_combination h1⟩
 · exact ⟨1, 0, 2, -X 0, -X 3, by omega, by omega, by linear_combination h0⟩
 · exact ⟨2, 0, 1, -X 0, -X 2, by omega, by omega, by linear_combination h0⟩
 · exact ⟨1, 0, 2, -X 1, -X 5, by omega, by omega, by linear_combination h1⟩
 · exact ⟨2, 0, 1, -X 1, -X 4, by omega, by omega, by linear_combination h1⟩
def sE : Derivation ℚ S0 S0 := (X 0 : S0) • pderiv 1 + (X 2 : S0) • pderiv 4 + (X 3 : S0) • pderiv 5
def sF : Derivation ℚ S0 S0 := (X 1 : S0) • pderiv 0 + (X 4 : S0) • pderiv 2 + (X 5 : S0) • pderiv 3
def sH : Derivation ℚ S0 S0 := ((X 0 : S0) • pderiv 0 - (X 1 : S0) • pderiv 1) + ((X 2 : S0) • pderiv 2 - (X 4 : S0) • pderiv 4) + ((X 3 : S0) • pderiv 3 - (X 5 : S0) • pderiv 5)
theorem slXV (a : Fin 6) :
  sE (X a) = (![0, X 0, 0, 0, X 2, X 3] : Fin 6 → S0) a ∧
  sF (X a) = (![X 1, 0, X 4, X 5, 0, 0] : Fin 6 → S0) a ∧
  sH (X a) = (![X 0, -X 1, X 2, X 3, -X 4, -X 5] : Fin 6 → S0) a := by
 fin_cases a <;> simp [sE, sF, sH, pderiv_X, Pi.single_apply, smul_eq_mul]
theorem dExS0 {d₁ d₂ : Derivation ℚ S0 S0}
  (h : ∀ a : Fin 6, d₁ (X a) = d₂ (X a)) : d₁ = d₂ := by
 apply Derivation.ext; intro p; exact MvPolynomial.induction_on (motive := fun p => d₁ p = d₂ p) p
  (fun c => by
   change d₁ (algebraMap ℚ S0 c) = d₂ (algebraMap ℚ S0 c)
   rw [d₁.map_algebraMap, d₂.map_algebraMap])
  (fun f g hf hg => by rw [map_add, map_add, hf, hg])
  (fun f a hf => by rw [d₁.leibniz, d₂.leibniz, hf, h a])
def derivComm (d₁ d₂ : Derivation ℚ S0 S0) : Derivation ℚ S0 S0 where
 toLinearMap := d₁.toLinearMap ∘ₗ d₂.toLinearMap - d₂.toLinearMap ∘ₗ d₁.toLinearMap
 map_one_eq_zero' := by simp
 leibniz' f g := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe, leibniz, smul_eq_mul, map_add]; ring
theorem sl_comm_EF (p : S0) : sE (sF p) - sF (sE p) = sH p := congr_fun (dExS0 (d₁ := derivComm sE sF) (d₂ := sH) fun a => by
  fin_cases a <;> simp [derivComm, (slXV _).1, (slXV _).2.1, (slXV _).2.2]) p
theorem sl_comm_HE (p : S0) : sH (sE p) - sE (sH p) = (2 : ℚ) • sE p := congr_fun (dExS0 (d₁ := derivComm sH sE) (d₂ := (2 : ℚ) • sE) fun a => by
  fin_cases a <;> simp [derivComm, (slXV _).1, (slXV _).2.2, two_smul]) p
theorem sl_comm_HF (p : S0) : sH (sF p) - sF (sH p) = (-2 : ℚ) • sF p := congr_fun (dExS0 (d₁ := derivComm sH sF) (d₂ := (-2 : ℚ) • sF) fun a => by
  fin_cases a <;> simp [derivComm, (slXV _).2.1, (slXV _).2.2, neg_smul, two_smul] <;> abel) p
theorem slGD0 (j : Fin 3) :
  sE (gD j) = 0 ∧ sF (gD j) = 0 ∧ sH (gD j) = 0 := by
 fin_cases j <;>
  simp [gD, minors2, gMat, leibniz, smul_eq_mul, (slXV _).1, (slXV _).2.1, (slXV _).2.2] <;>
  exact ⟨by ring, by ring, by ring⟩
theorem slGenP0 : sE gP = 0 ∧ sF gP = 0 ∧ sH gP = 0 := by
 rw [gPEq]
 exact ⟨by simp [leibniz, (slGD0 0).1, (slGD0 1).1, (slGD0 2).1], by simp [leibniz, (slGD0 0).2.1, (slGD0 1).2.1, (slGD0 2).2.1], by simp [leibniz, (slGD0 0).2.2, (slGD0 1).2.2, (slGD0 2).2.2]⟩
def sC : Module.End ℚ S0 := (4 : ℚ) • (sF.toLinearMap ∘ₗ sE.toLinearMap) + sH.toLinearMap ∘ₗ sH.toLinearMap + (2 : ℚ) • sH.toLinearMap
theorem slCA (p : S0) :
  sC p = (4 : ℚ) • sF (sE p) + sH (sH p) + (2 : ℚ) • sH p := rfl
theorem slCA' (p : S0) :
  sC p = (4 : ℚ) • sE (sF p) + sH (sH p) - (2 : ℚ) • sH p := by
 rw [slCA, eq_add_of_sub_eq (sl_comm_EF p), smul_add]; module
theorem derMS (D : Derivation ℚ S0 S0) (c : ℚ) (p : S0) : D (c • p) = c • D p := D.toLinearMap.map_smul c p
theorem isHom_eq_C {p : S0} (hp : p.IsHomogeneous 0) : ∃ c : ℚ, p = C c := by
 refine ⟨coeff 0 p, MvPolynomial.ext _ _ fun α => ?_⟩
 by_cases h0 : α = 0
 · subst h0; simp
 · rw [coeff_C, if_neg (Ne.symm h0)]
   by_contra hne
   have hsum : ∑ a : Fin 6, α a = 0 := by
    simpa [weight_apply, sum_fintype] using hp hne
   exact h0 (Finsupp.ext fun i => Nat.eq_zero_of_le_zero
    ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hsum.le))
theorem hSml {d : ℕ} {p : S0} (hp : p.IsHomogeneous d) (c : ℚ) : (c • p).IsHomogeneous d := by
 rw [Algebra.smul_def, algebraMap_eq]; simpa using (isHomogeneous_C (σ := Fin 6) c).mul hp
theorem hPdv {d : ℕ} {p : S0} (hp : p.IsHomogeneous (d + 1)) (b : Fin 6) :
  (pderiv b p).IsHomogeneous d := by
 intro α hα
 rw [coeff_pderiv] at hα
 have hmem : coeff (α + single b 1) p ≠ 0 := fun h => by simp [h] at hα
 have hd : ∑ i : Fin 6, (α + single b 1 : Fin 6 →₀ ℕ) i = d + 1 := by
  simpa [weight_apply, sum_fintype] using hp hmem
 have hgl : (weight 1 α : ℕ) = ∑ i : Fin 6, α i := by
  simp [weight_apply, sum_fintype]
 rw [hgl]; simp only [Finsupp.add_apply, sum_add_distrib, single_apply, sum_ite_eq, mem_univ, if_true] at hd; omega
theorem hRen {d : ℕ} {p : S0} (hp : p.IsHomogeneous d) (σ : Equiv.Perm (Fin 6)) :
  (rename σ p).IsHomogeneous d := by
 rw [show p = ∑ α ∈ p.support, monomial α (coeff α p) from p.as_sum,
  map_sum]
 refine IsHomogeneous.sum _ _ _ fun α hα => ?_
 rw [MvPolynomial.rename_monomial]
 intro β hβ
 rw [coeff_monomial] at hβ
 split_ifs at hβ with heq
 · subst heq
   rw [weight_apply, Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp)]; simpa [weight_apply] using hp (mem_support_iff.mp hα)
 · exact absurd rfl hβ
theorem slC_comm_E (p : S0) : sC (sE p) = sE (sC p) := by
 have hFE : sF (sE (sE p)) = sE (sF (sE p)) - sH (sE p) := by
  rw [← sl_comm_EF (sE p)]; abel
 have hHE : sH (sE p) = sE (sH p) + (2 : ℚ) • sE p := by rw [← sl_comm_HE p]; abel
 have hHHE : sH (sH (sE p)) = sE (sH (sH p)) + (4 : ℚ) • sE (sH p) + (4 : ℚ) • sE p := by
  rw [hHE, map_add, derMS, eq_add_of_sub_eq (sl_comm_HE (sH p)), hHE, smul_add, smul_smul]
  module
 rw [slCA, slCA, hFE, hHHE, hHE, map_add, map_add, derMS, derMS, smul_sub]
 module
theorem slC_mul_genD (j : Fin 3) (p : S0) : sC (gD j * p) = gD j * sC p := by
 have hE : ∀ q, sE (gD j * q) = gD j * sE q := fun q => by
  rw [sE.leibniz, (slGD0 j).1]; simp [smul_eq_mul]
 have hF : ∀ q, sF (gD j * q) = gD j * sF q := fun q => by
  rw [sF.leibniz, (slGD0 j).2.1]; simp [smul_eq_mul]
 have hH : ∀ q, sH (gD j * q) = gD j * sH q := fun q => by
  rw [sH.leibniz, (slGD0 j).2.2]; simp [smul_eq_mul]
 simp only [slCA, hE, hF, hH, Algebra.mul_smul_comm, mul_add]
def slWt (α : Fin 6 →₀ ℕ) : ℤ := (α 0 + α 2 + α 3 : ℤ) - (α 1 + α 4 + α 5 : ℤ)
theorem slH_monomial (α : Fin 6 →₀ ℕ) (c : ℚ) :
  sH (monomial α c) = (slWt α : ℚ) • monomial α c := by
 rw [show monomial α c = c • monomial α 1 by
  simp [smul_monomial], derMS, smul_comm]
 congr 1
 induction α using Finsupp.induction with
 | zero => simp [slWt]
 | single_add a n β _ _ ih =>
  have hmul : (monomial (single a n + β) (1 : ℚ) : S0) = X a ^ n * monomial β 1 := by
   rw [X_pow_eq_monomial, monomial_mul, one_mul]
  have hpow : ∀ k : ℕ, sH (X a ^ k) = (slWt (single a k) : ℚ) • X a ^ k := fun k => by
   have hXa : sH (X a) = (slWt (single a 1) : ℚ) • X a := by
    fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
     simp [(slXV _).2.2, slWt, single_apply]
   have hwk : ∀ m : ℕ, (slWt (single a m) : ℚ) = (m : ℚ) * (slWt (single a 1) : ℚ) := fun m => by
    fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
     simp [slWt, single_apply]
   induction k with
   | zero => simp [slWt]
   | succ k ihk =>
    rw [pow_succ, sH.leibniz, ihk, hXa, hwk (k + 1), hwk k]; simp only [smul_eq_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← pow_succ, ← pow_succ']
    rw [← add_smul]; congr 1; push_cast; ring
  have hwt : slWt (single a n + β) = slWt (single a n) + slWt β := by
   simp only [slWt, Finsupp.add_apply]; push_cast; ring
  rw [hmul, sH.leibniz, hpow n, ih, hwt, Int.cast_add, add_smul]; simp only [smul_eq_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]; rw [mul_comm (monomial β 1), add_comm]
def WHm (d : ℕ) (w : ℤ) (p : S0) : Prop := p.IsHomogeneous d ∧ sH p = (w : ℚ) • p
theorem slE_wtHom {d : ℕ} {w : ℤ} {p : S0} (hp : WHm d w p) :
  WHm d (w + 2) (sE p) := by
 have hterm : ∀ a b : Fin 6, ((X a : S0) * pderiv b p).IsHomogeneous d :=
  fun a b => by
   cases d with
   | zero =>
    obtain ⟨c, rfl⟩ := isHom_eq_C hp.1
    simp [pderiv_C, MvPolynomial.isHomogeneous_zero]
   | succ d => simpa [Nat.add_comm 1 d] using (isHomogeneous_X ℚ a).mul (hPdv hp.1 b)
 exact ⟨by simpa [sE, smul_eq_mul] using ((hterm 0 1).add (hterm 2 4)).add (hterm 3 5), by rw [eq_add_of_sub_eq (sl_comm_HE p), hp.2, derMS, Int.cast_add, Int.cast_ofNat, add_smul]; abel⟩
theorem slF_wtHom {d : ℕ} {w : ℤ} {p : S0} (hp : WHm d w p) :
  WHm d (w - 2) (sF p) := by
 have hterm : ∀ a b : Fin 6, ((X a : S0) * pderiv b p).IsHomogeneous d :=
  fun a b => by
   cases d with
   | zero =>
    obtain ⟨c, rfl⟩ := isHom_eq_C hp.1
    simp [pderiv_C, MvPolynomial.isHomogeneous_zero]
   | succ d => simpa [Nat.add_comm 1 d] using (isHomogeneous_X ℚ a).mul (hPdv hp.1 b)
 exact ⟨by simpa [sF, smul_eq_mul] using ((hterm 1 0).add (hterm 4 2)).add (hterm 5 3), by rw [eq_add_of_sub_eq (sl_comm_HF p), hp.2, derMS, Int.cast_sub, Int.cast_ofNat, sub_smul, neg_smul]; abel⟩
theorem wtH0Gt {d : ℕ} {w : ℤ} {p : S0} (hp : WHm d w p)
  (hw : (d : ℤ) < w) : p = 0 := by
 by_contra hne
 obtain ⟨α, hα⟩ : ∃ α, coeff α p ≠ 0 := by
  by_contra hall; push Not at hall; exact hne (MvPolynomial.ext _ _ fun α => by simp [hall α])
 have hdeg : ∑ a : Fin 6, α a = d := by
  simpa [weight_apply, sum_fintype] using hp.1 hα
 have hslH_eq : sH p = ∑ β ∈ p.support, (slWt β : ℚ) • monomial β (coeff β p) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]; exact sum_congr rfl fun β _ => slH_monomial β _
 have hc1 := congrArg (coeff α) hp.2
 rw [hslH_eq, coeff_sum] at hc1; simp only [coeff_smul, coeff_monomial, smul_eq_mul] at hc1
 rw [sum_eq_single α (fun β _ hβ => by simp [hβ])
  (fun hnot => absurd (mem_support_iff.mpr hα) hnot), if_pos rfl] at hc1
 have hweq : slWt α = w := by exact_mod_cast mul_right_cancel₀ hα hc1
 simp only [slWt, sum_univ_six] at hweq hdeg; omega
theorem slCWH {d : ℕ} {w : ℤ} {p : S0} (hp : WHm d w p) :
  WHm d w (sC p) := by
 have h1 := slF_wtHom (slE_wtHom hp)
 rw [show w + 2 - 2 = w by ring] at h1
 have hHH : (sH (sH p)).IsHomogeneous d := by
  rw [hp.2, derMS, hp.2, smul_smul]; exact hSml hp.1 _
 have hH1 : (sH p).IsHomogeneous d := by rw [hp.2]; exact hSml hp.1 _
 exact ⟨by rw [slCA]; exact ((hSml h1.1 4).add hHH).add (hSml hH1 2), by simp only [slCA, map_add, derMS, h1.2, hp.2, smul_add, smul_smul, mul_comm (w : ℚ)]⟩
theorem slE_iter_wtHom {d : ℕ} {w : ℤ} {p : S0} (hp : WHm d w p) (m : ℕ) :
  WHm d (w + 2 * (m : ℤ)) ((sE.toLinearMap ^ m) p) := by
 induction m with
 | zero => simpa using hp
 | succ m ih =>
  have h1 := slE_wtHom ih
  rw [show w + 2 * (m : ℤ) + 2 = w + 2 * ((m + 1 : ℕ) : ℤ) by push_cast; ring] at h1
  simpa [pow_succ'] using h1
theorem slE_eq_zero_of_slC_eigen {d l : ℕ} {z : S0} (hz : WHm d (l : ℤ) z)
  (heig : sC (sE z) = ((l * (l + 2) : ℕ) : ℚ) • sE z) : sE z = 0 := by
 have hstep : ∀ m : ℕ, 1 ≤ m → (sE.toLinearMap ^ (m + 1)) z = 0 → (sE.toLinearMap ^ m) z = 0 := fun m hm hnext => by
  have hnext' : sE ((sE.toLinearMap ^ m) z) = 0 := by rwa [pow_succ'] at hnext
  have hce : sC ((sE.toLinearMap ^ m) z) = ((l * (l + 2) : ℕ) : ℚ) • (sE.toLinearMap ^ m) z := by
   obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
   clear hm hnext hnext'
   induction r with
   | zero => simpa using heig
   | succ r ihr =>
    have hstep' : (sE.toLinearMap ^ (r + 1 + 1)) z = sE ((sE.toLinearMap ^ (r + 1)) z) := by
     rw [pow_succ']; rfl
    exact (congrArg sC hstep').trans
     ((slC_comm_E _).trans ((congrArg sE ihr).trans
      ((derMS sE _ _).trans (congrArg (_ • ·) hstep'.symm))))
  have hwtm := slE_iter_wtHom hz m
  have hcm : sC ((sE.toLinearMap ^ m) z) = (((l + 2 * m) * (l + 2 * m + 2) : ℕ) : ℚ) • (sE.toLinearMap ^ m) z := by
   rw [slCA, hnext', map_zero, smul_zero, zero_add, hwtm.2, derMS, hwtm.2, smul_smul, smul_smul, ← add_smul]; congr 1; push_cast; ring
  rw [hce] at hcm
  have hdiff : ((((l + 2 * m) * (l + 2 * m + 2) : ℕ) : ℚ) -
    ((l * (l + 2) : ℕ) : ℚ)) • (sE.toLinearMap ^ m) z = 0 := by
   rw [sub_smul, ← hcm, sub_self]
  have hlt : l * (l + 2) < (l + 2 * m) * (l + 2 * m + 2) := by nlinarith
  exact (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hlt.ne'))
 have hdesc : ∀ t : ℕ, (sE.toLinearMap ^ (d - t + 1)) z = 0 := fun t => by
  induction t with
  | zero => exact wtH0Gt (slE_iter_wtHom hz (d + 1)) (by push_cast; omega)
  | succ t iht =>
   by_cases htd : d ≤ t
   · rwa [show d - (t + 1) = 0 by omega, ← show d - t = 0 by omega]
   · exact hstep (d - (t + 1) + 1) (by omega)
      (by rwa [show d - (t + 1) + 1 + 1 = d - t + 1 by omega])
 simpa using hdesc d
def rSw : S0 →ₐ[ℚ] S0 := aeval (![X 1, X 0, X 4, X 5, X 2, X 3] : Fin 6 → S0)
theorem rSwIn (p : S0) : rSw (rSw p) = p := congr_fun (show rSw.comp rSw = AlgHom.id ℚ S0 by
  apply MvPolynomial.algHom_ext; intro a; fin_cases a <;> simp [rSw]) p
theorem rSwSl (p : S0) :
  sE (rSw p) = rSw (sF p) ∧ sF (rSw p) = rSw (sE p) ∧
  sH (rSw p) = -rSw (sH p) := by
 let mkD (d : Derivation ℚ S0 S0) : Derivation ℚ S0 S0 :=
  { toLinearMap := rSw.toLinearMap ∘ₗ d.toLinearMap ∘ₗ rSw.toLinearMap
    map_one_eq_zero' := by simp [map_one]
    leibniz' := fun f g => by
     simp [leibniz, smul_eq_mul, map_mul, map_add, rSwIn] }
 have hE : sE = mkD sF := dExS0 fun a => by
  fin_cases a <;> simp [mkD, rSw, (slXV _).1, (slXV _).2.1]
 have hF : sF = mkD sE := dExS0 fun a => by
  fin_cases a <;> simp [mkD, rSw, (slXV _).1, (slXV _).2.1]
 have hH : sH = -mkD sH := dExS0 fun a => by
  fin_cases a <;> simp [mkD, rSw, (slXV _).2.2]
 have happ : ∀ d : Derivation ℚ S0 S0, mkD d (rSw p) = rSw (d p) := fun d => by
  change rSw (d (rSw (rSw p))) = _; rw [rSwIn]
 exact ⟨(congr_fun hE (rSw p)).trans (happ sF), (congr_fun hF (rSw p)).trans (happ sE), (congr_fun hH (rSw p)).trans (congrArg Neg.neg (happ sH))⟩
theorem rSwC (p : S0) : sC (rSw p) = rSw (sC p) := by
 rw [slCA, slCA', (rSwSl p).1, (rSwSl (sF p)).2.1, (rSwSl p).2.2,
  map_neg, (rSwSl (sH p)).2.2]
 simp only [map_add, map_sub, map_smul]; module
theorem rSwWH {d : ℕ} {w : ℤ} {p : S0} (hp : WHm d w p) :
  WHm d (-w) (rSw p) := by
 let σ : Equiv.Perm (Fin 6) :=
  { toFun := ![1, 0, 4, 5, 2, 3], invFun := ![1, 0, 4, 5, 2, 3],
    left_inv := fun a => by fin_cases a <;> rfl,
    right_inv := fun a => by fin_cases a <;> rfl }
 have heq : rSw p = rename σ p := congr_fun (show rSw = rename σ by
   apply MvPolynomial.algHom_ext; intro a; fin_cases a <;> simp [rSw, σ]) p
 exact ⟨heq ▸ hRen hp.1 σ, by rw [(rSwSl p).2.2, hp.2, map_smul, Int.cast_neg, neg_smul]⟩
def ryF (l : ℕ) : Module.End ℚ S0 := (1 : Module.End ℚ S0) - (((l * (l + 2) : ℕ) : ℚ)⁻¹) • sC
theorem reyFComm (a b : ℕ) : ryF a * ryF b = ryF b * ryF a := by
 apply LinearMap.ext; intro p
 set ca : ℚ := ((a * (a + 2) : ℕ) : ℚ)⁻¹; set cb : ℚ := ((b * (b + 2) : ℕ) : ℚ)⁻¹
 change (p - cb • sC p) - ca • sC (p - cb • sC p) = (p - ca • sC p) - cb • sC (p - ca • sC p)
 rw [map_sub, map_sub, map_smul, map_smul, smul_sub, smul_sub, smul_smul, smul_smul, mul_comm ca cb]; abel
theorem reyLExt : ∀ (L : List ℕ) {l : ℕ}, l ∈ L → (L.map ryF).prod = ryF l * ((L.erase l).map ryF).prod
 | [], _, h => nomatch h
 | a :: s, l, h => by
  by_cases hla : l = a
  · subst hla; simp
  · have hmem : l ∈ s := (List.mem_cons.mp h).resolve_left hla
    rw [List.erase_cons_tail (by simpa [beq_iff_eq] using Ne.symm hla), List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, reyLExt s hmem, ← mul_assoc, reyFComm a l, mul_assoc]
theorem reyLProps (d : ℕ) (L : List ℕ) :
  (∀ {w : ℤ} {p : S0}, WHm d w p → WHm d w ((L.map ryF).prod p)) ∧
  (∀ p : S0, (L.map ryF).prod (sE p) = sE ((L.map ryF).prod p)) ∧
  (∀ p : S0, (L.map ryF).prod (rSw p) = rSw ((L.map ryF).prod p)) ∧
  (∀ (j : Fin 3) (p : S0), (L.map ryF).prod (gD j * p) = gD j * (L.map ryF).prod p) ∧
  (∀ {p : S0}, sC p = 0 → (L.map ryF).prod p = p) := by
 induction L with
 | nil => exact ⟨fun h => h, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
 | cons a s ih =>
  rw [List.map_cons, List.prod_cons]
  refine ⟨fun hp => ?_, fun p => ?_, fun p => ?_, fun j p => ?_, fun hp => ?_⟩
  · have h1 := ih.1 hp
    exact ⟨h1.1.sub (hSml (slCWH h1).1 _), by
     simp only [ryF, Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, map_sub, derMS, h1.2, (slCWH h1).2, smul_sub, smul_smul, mul_comm (_ : ℚ)]⟩
  · simp [ryF, Module.End.mul_apply, ih.2.1 p, slC_comm_E, derMS]
  · simp [ryF, Module.End.mul_apply, ih.2.2.1 p, rSwC]
  · simp [ryF, Module.End.mul_apply, ih.2.2.2.1 j p, slC_mul_genD, mul_sub, Algebra.mul_smul_comm]
  · simp [ryF, Module.End.mul_apply, ih.2.2.2.2 hp, hp]
def reyRange (d : ℕ) : List ℕ := (List.range d).map (· + 1)
theorem mem_reyRange {d l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ d) : l ∈ reyRange d := List.mem_map.mpr ⟨l - 1, List.mem_range.mpr (by omega), by omega⟩
def reyOp (d : ℕ) : Module.End ℚ S0 := ((reyRange d).map ryF).prod
theorem reyProps (d : ℕ) :
  (∀ {w : ℤ} {p : S0}, WHm d w p → WHm d w (reyOp d p)) ∧
  (∀ p : S0, reyOp d (sE p) = sE (reyOp d p)) ∧
  (∀ p : S0, reyOp d (rSw p) = rSw (reyOp d p)) ∧
  (∀ (j : Fin 3) (p : S0), reyOp d (gD j * p) = gD j * reyOp d p) ∧
  (∀ {p : S0}, sC p = 0 → reyOp d p = p) :=
 reyLProps d (reyRange d)
theorem reyPos0 (d : ℕ) :
  ∀ (l : ℕ), 1 ≤ l → ∀ {q : S0}, WHm d (l : ℤ) q → reyOp d q = 0 := by
 suffices hmain : ∀ (t l' : ℕ), l' = d - t → 1 ≤ l' → ∀ (q : S0), WHm d (l' : ℤ) q → reyOp d q = 0 from fun l hl q hq => by
  by_cases hgt : d < l
  · rw [wtH0Gt hq (by exact_mod_cast hgt), map_zero]
  · exact hmain (d - l) l (by omega) hl q hq
 intro t
 induction t using Nat.strong_induction_on with
 | h t iht =>
  intro l hl' hl q hq
  have hmem : l ∈ reyRange d := mem_reyRange hl (by omega)
  have heq : reyOp d = ryF l * (((reyRange d).erase l).map ryF).prod := reyLExt (reyRange d) hmem
  let Q : Module.End ℚ S0 := (((reyRange d).erase l).map ryF).prod
  have hQp : (∀ {w : ℤ} {p : S0}, WHm d w p → WHm d w (Q p)) ∧ (∀ p : S0, Q (sE p) = sE (Q p)) := ⟨(reyLProps d _).1, (reyLProps d _).2.1⟩
  have hreE : reyOp d (sE q) = 0 := by
   have hEq : WHm d (((l + 2 : ℕ) : ℤ)) (sE q) := by
    simpa [Nat.cast_add] using slE_wtHom hq
   by_cases hgt2 : d < l + 2
   · rw [wtH0Gt hEq (by exact_mod_cast hgt2), map_zero]
   · exact iht (t - 2) (by omega) (l + 2) (by omega) (by omega) _ hEq
  have hfacE : ryF l (sE (Q q)) = 0 := by
   rw [← hQp.2 q]; change (ryF l * Q) (sE q) = 0; rw [← heq]; exact hreE
  have hne : ((l * (l + 2) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (show l * (l + 2) ≠ 0 by nlinarith)
  have heig : sC (sE (Q q)) = ((l * (l + 2) : ℕ) : ℚ) • sE (Q q) := by
   have h1 : sE (Q q) = (((l * (l + 2) : ℕ) : ℚ)⁻¹) • sC (sE (Q q)) := eq_of_sub_eq_zero hfacE
   have h2 := congrArg (((l * (l + 2) : ℕ) : ℚ) • ·) h1
   rw [smul_smul, mul_inv_cancel₀ hne, one_smul] at h2; exact h2.symm
  have hz : WHm d (l : ℤ) (Q q) := hQp.1 hq
  have hEz : sE (Q q) = 0 := slE_eq_zero_of_slC_eigen hz heig
  have hCz : sC (Q q) = ((l * (l + 2) : ℕ) : ℚ) • Q q := by
   rw [slCA, hEz, map_zero, smul_zero, zero_add, hz.2, derMS, hz.2, smul_smul, smul_smul, ← add_smul]; congr 1; push_cast; ring
  rw [heq]; change Q q - (((l * (l + 2) : ℕ) : ℚ)⁻¹) • sC (Q q) = 0
  rw [hCz, smul_smul, inv_mul_cancel₀ hne, one_smul, sub_self]
theorem reyInv (d : ℕ) {p : S0} (hp : p.IsHomogeneous d) :
  (reyOp d p).IsHomogeneous d ∧ sE (reyOp d p) = 0 ∧ sF (reyOp d p) = 0 ∧ sH (reyOp d p) = 0 := by
 have hwt : ∀ (w : ℤ) (q : S0), WHm d w q → (reyOp d q).IsHomogeneous d ∧ sE (reyOp d q) = 0 ∧ sF (reyOp d q) = 0 ∧ sH (reyOp d q) = 0 := by
  intro w q hq
  rcases lt_trichotomy w 0 with hneg | rfl | hpos
  · have hsw : WHm d ((-w).toNat : ℤ) (rSw q) := by
     simpa [Int.toNat_of_nonneg (by omega : 0 ≤ -w)] using rSwWH hq
    have h0 : reyOp d q = 0 := by
     rw [← rSwIn (reyOp d q), ← (reyProps d).2.2.1, reyPos0 d (-w).toNat (by omega) hsw, map_zero]
    simp [h0, MvPolynomial.isHomogeneous_zero]
  · have hrq := (reyProps d).1 hq
    have hE0 : sE (reyOp d q) = 0 := by
     rw [← (reyProps d).2.1]; exact reyPos0 d 2 (by omega) (by simpa using slE_wtHom hq)
    have hF0 : sF (reyOp d q) = 0 := by
     rw [← rSwIn (sF (reyOp d q)), ← (rSwSl _).1, ← (reyProps d).2.2.1, ← (reyProps d).2.1]
     have hsw0 : WHm d 0 (rSw q) := by simpa using rSwWH hq
     rw [reyPos0 d 2 (by omega) (by simpa using slE_wtHom hsw0), map_zero]
    exact ⟨hrq.1, hE0, hF0, by simpa using hrq.2⟩
  · have hq' : WHm d (w.toNat : ℤ) q := by
     simpa [Int.toNat_of_nonneg (by omega : 0 ≤ w)] using hq
    rw [reyPos0 d w.toNat (by omega) hq']; simp [MvPolynomial.isHomogeneous_zero]
 have hsum : p = ∑ β ∈ p.support, monomial β (coeff β p) := p.as_sum
 have hmon : ∀ β ∈ p.support, WHm d (slWt β) (monomial β (coeff β p)) := fun β hβ =>
  ⟨fun α hα => by
   rw [coeff_monomial] at hα
   split_ifs at hα with h
   · exact h ▸ hp (mem_support_iff.mp hβ)
   · exact absurd rfl hα, slH_monomial β _⟩
 have hre_sum : reyOp d p = ∑ β ∈ p.support, reyOp d (monomial β (coeff β p)) := by
  conv_lhs => rw [hsum]
  exact map_sum (reyOp d) _ _
 rw [hre_sum]
 refine ⟨?_, ?_, ?_, ?_⟩
 · refine IsHomogeneous.sum _ _ _ fun β hβ => (hwt _ _ (hmon β hβ)).1
 · rw [map_sum]; exact sum_eq_zero fun β hβ => (hwt _ _ (hmon β hβ)).2.1
 · rw [map_sum]; exact sum_eq_zero fun β hβ => (hwt _ _ (hmon β hβ)).2.2.1
 · rw [map_sum]; exact sum_eq_zero fun β hβ => (hwt _ _ (hmon β hβ)).2.2.2
theorem comp_aeval_eq {σ : Type*} {B : Type*} [CommRing B] [Algebra ℚ B]
  (ψ : S0 →ₐ[ℚ] B) (f : σ → S0) (P : MvP σ ℚ) :
  ψ (aeval f P) = aeval (ψ ∘ f) P :=
 congr_fun (show ψ.comp (aeval f) = aeval (ψ ∘ f) from
  MvPolynomial.algHom_ext fun i => by simp) P
theorem aevalGenDInj :
  Function.Injective (aeval gD : MvP (Fin 3) ℚ →ₐ[ℚ] S0) := by
 intro P₁ P₂ heq; rw [← sub_eq_zero]
 set P := P₁ - P₂
 have hP : aeval gD P = 0 := by rw [map_sub, heq, sub_self]
 let ψ : S0 →ₐ[ℚ] MvP (Fin 3) ℚ := aeval (![1, 0, X 1, 0, X 2, -X 0])
 have hψD : ψ ∘ gD = ![-X 0 * X 1, X 0, X 2] := by
  funext j; fin_cases j <;> simp [ψ, gD, minors2, gMat] <;> ring
 have h0 : aeval
   (![-X 0 * X 1, X 0, X 2] :
    Fin 3 → MvP (Fin 3) ℚ) P = 0 := by
  have := congrArg ψ hP
  rw [map_zero] at this; rwa [show ψ (aeval gD P) = aeval (ψ ∘ gD) P from comp_aeval_eq ψ gD P, hψD] at this
 ext γ
 rw [coeff_zero]
 let τ : Fin 3 →₀ ℕ := single 0 (γ 0 + γ 1) + single 1 (γ 0) + single 2 (γ 2)
 have hc := congrArg (coeff τ) h0
 simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', algebraMap_eq, algebraMap_eq, coeff_sum, coeff_zero] at hc
 have hterm : ∀ δ : Fin 3 →₀ ℕ, (∏ j : Fin 3, ((![-X 0 * X 1, X 0, X 2] :
     Fin 3 → MvP (Fin 3) ℚ) j) ^ δ j) =
   monomial
    (single 0 (δ 0 + δ 1) + single 1 (δ 0) + single 2 (δ 2))
    ((-1 : ℚ) ^ δ 0) := fun δ => by
  rw [prod_univ_three]
  change (-X 0 * X 1) ^ δ 0 * X 0 ^ δ 1 * X 2 ^ δ 2 = _
  rw [show (-X 0 * X 1 : MvP (Fin 3) ℚ) = C (-1) * (X 0 * X 1) by simp [mul_assoc], mul_pow, mul_pow, ← map_pow]
  simp only [X_pow_eq_monomial, monomial_mul, MvPolynomial.C_mul_monomial, mul_one, one_mul]
  refine congrArg (fun e => monomial e ((-1 : ℚ) ^ δ 0)) (Finsupp.ext fun i => ?_)
  fin_cases i <;> simp [single_apply] <;> omega
 have hsingle : ∀ δ ∈ P.support, δ ≠ γ → coeff τ (C (coeff δ P) * ∏ j : Fin 3, ((![-X 0 * X 1, X 0, X 2] :
      Fin 3 → MvP (Fin 3) ℚ) j) ^ δ j) = 0 := fun δ _ hδ => by
  rw [hterm δ, MvPolynomial.C_mul_monomial, coeff_monomial, if_neg]; intro he
  apply hδ; ext i
  have h0' := congr_fun he 0; have h1' := congr_fun he 1; have h2' := congr_fun he 2
  simp only [τ, Finsupp.add_apply, single_apply, isValue] at h0' h1' h2'; simp only [isValue, reduceEq, ↓reduceIte, if_false, add_zero, zero_add] at h0' h1' h2'
  fin_cases i <;> dsimp <;> omega
 by_cases hmem : γ ∈ P.support
 · rw [sum_eq_single γ hsingle (fun h => absurd hmem h), hterm γ, MvPolynomial.C_mul_monomial, coeff_monomial, if_pos rfl] at hc
   exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ (by norm_num))
 · exact notMem_support_iff.mp hmem
set_option maxHeartbeats 800000 in
theorem slInvGenD {F : S0}
  (hE : sE F = 0) (hF : sF F = 0) (hH : sH F = 0) :
  ∃ P : MvP (Fin 3) ℚ, aeval gD P = F := by
 let kl3 : S0 →ₐ[ℚ] S0 := aeval (![X 0, X 1, X 2, 0, X 4, X 5])
 let sub4 : Fin 4 → S0 := ![X 0, X 2, gD 2, X 4]
 have hsub4_inj : Function.Injective (aeval sub4 : MvP (Fin 4) ℚ →ₐ[ℚ] S0) := by
  intro Q₁ Q₂ heq
  rw [← sub_eq_zero]; set Q := Q₁ - Q₂
  have hQ : aeval sub4 Q = 0 := by rw [map_sub, heq, sub_self]
  let ρ : S0 →ₐ[ℚ] MvP (Fin 4) ℚ := aeval (![X 0 * X 1, X 0 * X 3 - X 2, X 1, 0, X 3, 0])
  have hρ : ρ ∘ sub4 = ![X 0 * X 1, X 1, X 1 * X 2, X 3] := by
   funext i; fin_cases i <;> simp [ρ, sub4, gD, minors2, gMat] <;> ring
  have h0 : aeval (ρ ∘ sub4) Q = 0 := by
   rw [← comp_aeval_eq, hQ, map_zero]
  rw [hρ] at h0
  ext γ; rw [coeff_zero]
  let τ : Fin 4 →₀ ℕ := single 0 (γ 0) + single 1 (γ 0 + γ 1 + γ 2) + single 2 (γ 2) + single 3 (γ 3)
  have hc := congrArg (coeff τ) h0
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', algebraMap_eq, algebraMap_eq, coeff_sum, coeff_zero] at hc
  have hterm : ∀ δ : Fin 4 →₀ ℕ, (∏ i : Fin 4, ((![X 0 * X 1, X 1, X 1 * X 2, X 3] :
     Fin 4 → MvP (Fin 4) ℚ) i) ^ δ i) =
    monomial (single 0 (δ 0) + single 1 (δ 0 + δ 1 + δ 2) + single 2 (δ 2) + single 3 (δ 3)) 1 := fun δ => by
   rw [Fin.prod_univ_four]
   change (X 0 * X 1) ^ δ 0 * X 1 ^ δ 1 * (X 1 * X 2) ^ δ 2 * X 3 ^ δ 3 = _
   simp only [mul_pow, X_pow_eq_monomial, monomial_mul, one_mul]
   refine congrArg (fun e => monomial e (1 : ℚ)) (Finsupp.ext fun i => ?_)
   fin_cases i <;> simp [single_apply] <;> omega
  by_cases hmem : γ ∈ Q.support
  · rw [sum_eq_single γ (fun δ _ hδ => by
     rw [hterm δ, MvPolynomial.C_mul_monomial, mul_one, coeff_monomial, if_neg]
     intro he; apply hδ; ext i
     have e0 := congr_fun he 0; have e1 := congr_fun he 1
     have e2 := congr_fun he 2; have e3 := congr_fun he 3
     simp only [τ, Finsupp.add_apply, single_apply, isValue] at e0 e1 e2 e3; simp only [isValue, reduceEq, ↓reduceIte, if_false, add_zero, zero_add] at e0 e1 e2 e3
     fin_cases i <;> dsimp <;> omega) (fun h => absurd hmem h),
     hterm γ, MvPolynomial.C_mul_monomial, mul_one, coeff_monomial, if_pos rfl] at hc
    exact hc
  · exact notMem_support_iff.mp hmem
 let sb3 : Fin 3 → S0 := ![X 0, X 2, gD 2]
 have h4var : ∀ u : S0, (∀ α ∈ u.support, α 3 = 0 ∧ α 5 = 0) → sE u = 0 → ∃ R3 : MvP (Fin 3) ℚ, aeval sb3 R3 = u := by
  intro u hsupp hEu
  let N : ℕ := u.support.sup (fun α => α 1)
  have hmulQ : ∃ Q : MvP (Fin 4) ℚ, aeval sub4 Q = X 2 ^ N * u := by
   rw [u.as_sum, mul_sum]
   have hmon : ∀ α ∈ u.support, ∃ Qα : MvP (Fin 4) ℚ, aeval sub4 Qα = X 2 ^ N * monomial α (coeff α u) := by
    intro α hα
    have hle : α 1 ≤ N := Finset.le_sup (f := fun α : Fin 6 →₀ ℕ => α 1) hα
    obtain ⟨h3, h5⟩ := hsupp α hα
    refine ⟨C (coeff α u) * X 0 ^ α 0 * X 1 ^ (N - α 1 + α 2) * (X 0 * X 3 - X 2) ^ α 1 * X 3 ^ α 4, ?_⟩
    simp only [map_mul, map_pow, map_sub, aeval_C, aeval_X, algebraMap_eq, sub4, Matrix.cons_val_zero, Matrix.cons_val_one,
     Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hrel : X 0 * X 4 - gD 2 = X 2 * X 1 := by
     dsimp [gD, minors2, gMat]; ring
    have hexp : monomial α (coeff α u) = C (coeff α u) * (X 0 ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2 * X 4 ^ α 4) := by
     rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six, h3, h5, pow_zero, pow_zero]; ring
    rw [hrel, hexp, mul_pow, show N - α 1 + α 2 = (N - α 1) + α 2 from rfl, pow_add]
    have hN : (X 2 : S0) ^ (N - α 1) * X 2 ^ α 1 = X 2 ^ N := by rw [← pow_add, Nat.sub_add_cancel hle]
    rw [← hN]; ring
   choose Qα hQα using hmon
   exact ⟨u.support.attach.sum (fun x => Qα x.1 x.2), by
     rw [map_sum, ← sum_attach u.support]; exact sum_congr rfl fun x _ => hQα x.1 x.2⟩
  obtain ⟨Q, hQ⟩ := hmulQ
  have hslE_sub4 : ∀ R : MvP (Fin 4) ℚ, sE (aeval sub4 R) = aeval sub4 (X 1 * pderiv 3 R) := by
   intro R
   induction R using MvPolynomial.induction_on with
   | C c =>
    simp only [pderiv_C, mul_zero, map_zero, aeval_C, Derivation.map_algebraMap]
   | add f g hf hg => simp [map_add, mul_add, hf, hg]
   | mul_X f i hf =>
    rw [map_mul, sE.leibniz, hf, leibniz, aeval_X]
    fin_cases i <;>
     simp [sub4, (slXV _).1, (slGD0 2).1, pderiv_X, Pi.single_apply, smul_eq_mul, map_add, map_mul] <;> ring
  have hp3 : pderiv 3 Q = 0 := by
   have h0 : aeval sub4 (X 1 * pderiv 3 Q) = 0 := by
    rw [← hslE_sub4, hQ]
    have hX2 : sE (X 2 ^ N) = 0 := by
     induction N with
     | zero => simp
     | succ k ih => rw [pow_succ, sE.leibniz, ih, (slXV 2).1]; simp
    rw [sE.leibniz, hX2, hEu]; simp
   have h1 : X 1 * pderiv 3 Q = 0 := hsub4_inj (by rwa [map_zero])
   exact (mul_eq_zero.mp h1).resolve_left (X_ne_zero 1)
  let drop3 : MvP (Fin 4) ℚ →ₐ[ℚ] MvP (Fin 3) ℚ := aeval (![X 0, X 1, X 2, 0])
  have hQ3 : aeval sb3 (drop3 Q) = X 2 ^ N * u := by
   rw [← hQ]
   have hQs := Q.as_sum
   conv_lhs => rw [hQs]
   conv_rhs => rw [hQs]
   rw [map_sum, map_sum, map_sum]
   refine sum_congr rfl fun δ hδ => ?_
   have hd3 : δ 3 = 0 := by
    by_contra hne
    have hc := congrArg (coeff (δ - single 3 1)) hp3
    rw [coeff_pderiv, coeff_zero, sub_add_single_one_cancel hne] at hc
    have hne' : (((δ - single 3 1 : Fin 4 →₀ ℕ) 3 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    exact mem_support_iff.mp hδ ((mul_eq_zero.mp hc).resolve_right hne')
   rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four, hd3, pow_zero, mul_one]; simp [drop3, sb3, sub4]
  clear hQ hp3
  set M := N; clear_value M
  induction M generalizing u Q with
  | zero => exact ⟨drop3 Q, by simpa only [pow_zero, one_mul] using hQ3⟩
  | succ k ih =>
   set R := drop3 Q
   let kill2 : S0 →ₐ[ℚ] S0 := aeval (![X 0, X 1, 0, X 3, X 4, X 5])
   have hk0 : aeval (![X 0, 0, X 0 * X 4] :
     Fin 3 → S0) R = 0 := by
    have := congrArg kill2 hQ3
    rw [show kill2 (X 2 ^ (k + 1) * u) = 0 by simp [kill2, pow_succ], comp_aeval_eq] at this
    rwa [show kill2 ∘ sb3 = (![X 0, 0, X 0 * X 4] : Fin 3 → S0) from by
     funext i; fin_cases i <;> dsimp [kill2, sb3, gD, minors2, gMat] <;> simp] at this
   have hd1_pos : ∀ δ ∈ R.support, 1 ≤ δ 1 := by
    intro δ hδ; by_contra h0; have hd1 : δ 1 = 0 := by omega
    let τ : Fin 6 →₀ ℕ := single 0 (δ 0 + δ 2) + single 4 (δ 2)
    have hc := congrArg (coeff τ) hk0
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', algebraMap_eq, coeff_sum, coeff_zero, sum_eq_single δ (fun ε hε hne => by
      rw [prod_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
      by_cases he1 : ε 1 = 0
      · simp only [he1, pow_zero, mul_one, mul_pow, X_pow_eq_monomial, MvPolynomial.C_mul_monomial, monomial_mul, mul_one, one_mul, coeff_monomial]
        rw [if_neg]; intro he; apply hne; ext i
        have e0 := congr_fun he 0; have e4 := congr_fun he 4
        simp only [τ, Finsupp.add_apply, single_apply, isValue] at e0 e4; simp only [isValue, reduceEq, ↓reduceIte, if_false, add_zero, zero_add] at e0 e4
        fin_cases i <;> dsimp <;> omega
      · simp [zero_pow he1]) (fun h => absurd hδ h),
     prod_univ_three] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hd1, pow_zero, mul_one, mul_pow,
     X_pow_eq_monomial, MvPolynomial.C_mul_monomial, monomial_mul,
     mul_one, one_mul, coeff_monomial] at hc
    have hteq : single (0 : Fin 6) (δ 0) + (single 0 (δ 2) + single 4 (δ 2)) = τ := by
     ext i; simp [τ, single_apply]; omega
    rw [if_pos hteq] at hc; exact mem_support_iff.mp hδ hc
   let R' : MvP (Fin 3) ℚ := ∑ δ ∈ R.support, monomial (δ - single 1 1) (coeff δ R)
   have hRfact : R = X 1 * R' := by
    conv_lhs => rw [R.as_sum]
    rw [mul_sum]
    refine sum_congr rfl fun δ hδ => ?_
    rw [X, monomial_mul, one_mul, add_comm, (show δ - single 1 1 + single 1 1 = δ from tsub_add_cancel_of_le fun i => by
      by_cases hi : i = 1
      · subst hi; simpa using hd1_pos δ hδ
      · rw [single_eq_of_ne hi]; exact Nat.zero_le _)]
   have hQ3' : aeval sb3 R' = X 2 ^ k * u := by
    apply mul_left_cancel₀ (X_ne_zero (2 : Fin 6) (R := ℚ))
    calc
     X 2 * aeval sb3 R'
      = aeval sb3 (X 1 * R') := by simp [sb3, mul_comm]
     _ = X 2 ^ (k + 1) * u := by rw [← hRfact, hQ3]
     _ = X 2 * (X 2 ^ k * u) := by rw [pow_succ']; ring
   clear hRfact hQ3 hd1_pos hk0; exact (by
    have hstep_cancel : ∀ (m : ℕ) (S : MvP (Fin 3) ℚ), aeval sb3 S = X 2 ^ m * u → ∃ T : MvP (Fin 3) ℚ, aeval sb3 T = u := by
     intro m
     induction m with
     | zero => intro S hS; exact ⟨S, by simpa using hS⟩
     | succ m ihm =>
      intro S hS
      have hs0 : aeval (![X 0, 0, X 0 * X 4] :
        Fin 3 → S0) S = 0 := by
       have := congrArg kill2 hS
       rw [show kill2 (X 2 ^ (m + 1) * u) = 0 by simp [kill2, pow_succ], comp_aeval_eq] at this
       rwa [show kill2 ∘ sb3 = (![X 0, 0, X 0 * X 4] : Fin 3 → S0) from by
     funext i; fin_cases i <;> dsimp [kill2, sb3, gD, minors2, gMat] <;> simp] at this
      have hpos : ∀ δ ∈ S.support, 1 ≤ δ 1 := fun δ hδ => by
       by_contra h0; have hd1 : δ 1 = 0 := by omega
       let τ : Fin 6 →₀ ℕ := single 0 (δ 0 + δ 2) + single 4 (δ 2)
       have hc := congrArg (coeff τ) hs0
       rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', algebraMap_eq, coeff_sum, coeff_zero, sum_eq_single δ (fun ε _ hne => by
         rw [prod_univ_three]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
         by_cases he1 : ε 1 = 0
         · simp only [he1, pow_zero, mul_one, mul_pow, X_pow_eq_monomial, MvPolynomial.C_mul_monomial, monomial_mul, mul_one, one_mul, coeff_monomial]
           rw [if_neg]; intro he; apply hne; ext i
           have e0 := congr_fun he 0; have e4 := congr_fun he 4
           simp only [τ, Finsupp.add_apply, single_apply, isValue] at e0 e4; simp only [isValue, reduceEq, ↓reduceIte, if_false, add_zero, zero_add] at e0 e4
           fin_cases i <;> dsimp <;> omega
         · simp [zero_pow he1]) (fun h => absurd hδ h), prod_univ_three] at hc
       simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hd1, pow_zero, mul_one, mul_pow,
        X_pow_eq_monomial, MvPolynomial.C_mul_monomial, monomial_mul,
        mul_one, one_mul, coeff_monomial,
        if_pos (show single (0 : Fin 6) (δ 0) + (single 0 (δ 2) + single 4 (δ 2)) = τ by
         ext i; simp [τ, single_apply]; omega)] at hc
       exact mem_support_iff.mp hδ hc
      let S' : MvP (Fin 3) ℚ := ∑ δ ∈ S.support, monomial (δ - single 1 1) (coeff δ S)
      have hSf : S = X 1 * S' := by
       conv_lhs => rw [S.as_sum]
       dsimp only [S']; rw [mul_sum]
       refine sum_congr rfl fun δ hδ => ?_
       rw [X, monomial_mul, one_mul, add_comm, (show δ - single 1 1 + single 1 1 = δ from tsub_add_cancel_of_le fun i => by
        by_cases hi : i = 1
        · subst hi; simpa using hpos δ hδ
        · rw [single_eq_of_ne hi]; exact Nat.zero_le _)]
      refine ihm S' (mul_left_cancel₀ (X_ne_zero (2 : Fin 6) (R := ℚ)) ?_)
      calc
       X 2 * aeval sb3 S'
        = aeval sb3 S := by rw [hSf]; simp [sb3]
       _ = X 2 * (X 2 ^ m * u) := by rw [hS, pow_succ']; ring
    exact hstep_cancel k R' hQ3')
 let F0 : S0 := kl3 F
 let slice (s : ℕ) : S0 := ∑ α ∈ F0.support.filter (fun α => α 5 = s), monomial (α - single 5 s) (coeff α F0)
 have hF0_supp : ∀ α ∈ F0.support, α 3 = 0 := fun α hα => by
  by_contra h3
  have hkill : kl3 F0 = F0 := by
   have : kl3.comp kl3 = kl3 := by
    apply MvPolynomial.algHom_ext; intro a; fin_cases a <;> simp [kl3]
   exact congr_fun this F
  have hc := congrArg (coeff α) hkill
  conv_lhs at hc => rw [F0.as_sum]
  rw [map_sum, coeff_sum] at hc
  have hz : ∀ β ∈ F0.support, coeff α (kl3 (monomial β (coeff β F0))) = 0 := by
   intro β _
   rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod]
   by_cases hb3 : β 3 = 0
   · have hmon : C (coeff β F0) * ∏ a : Fin 6, kl3 (X a) ^ β a = monomial β (coeff β F0) := by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      refine congrArg (_ * ·) (prod_congr rfl fun a _ => ?_)
      fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> simp [kl3, hb3]
     simp only [map_pow]; rw [aeval_C, algebraMap_eq, hmon, coeff_monomial, if_neg (fun h : β = α => h3 (h ▸ hb3))]
   · rw [Fin.prod_univ_six]; simp [kl3, zero_pow hb3]
  rw [sum_eq_zero hz] at hc; exact mem_support_iff.mp hα hc.symm
 have hslice_supp : ∀ s α, α ∈ (slice s).support → α 3 = 0 ∧ α 5 = 0 := fun s α hα => by
  simp only [slice] at hα
  have ⟨β, hβ, hne⟩ : ∃ β ∈ F0.support.filter (fun α => α 5 = s), coeff α (monomial (β - single 5 s)
     (coeff β F0)) ≠ 0 := by
   by_contra hall; push Not at hall
   have := mem_support_iff.mp hα
   rw [coeff_sum, sum_eq_zero hall] at this; exact this rfl
  rw [coeff_monomial] at hne
  split_ifs at hne with heq
  · obtain ⟨hβF, hβ5⟩ := mem_filter.mp hβ
    rw [← heq]; simp [hF0_supp β hβF, hβ5]
  · exact absurd rfl hne
 let M5 : ℕ := F0.support.sup (fun α => α 5)
 have hF0_sum : F0 = ∑ s ∈ range (M5 + 1), slice s * X 5 ^ s := by
  conv_lhs => rw [F0.as_sum]
  simp only [slice, sum_mul, X_pow_eq_monomial, monomial_mul, mul_one]
  have hrhs : (∑ x ∈ range (M5 + 1), ∑ β ∈ F0.support.filter (fun α => α 5 = x), monomial (β - single 5 x + single 5 x)
     (coeff β F0)) =
    ∑ x ∈ range (M5 + 1), ∑ β ∈ F0.support.filter (fun α => α 5 = x), monomial β (coeff β F0) :=
   sum_congr rfl fun x _ => sum_congr rfl fun β hβ => by
    have hx5 : β 5 = x := (mem_filter.mp hβ).2
    rw [tsub_add_cancel_of_le (fun i => by
     by_cases hi : i = 5
     · subst hi; simp [hx5]
     · rw [single_eq_of_ne hi]; exact Nat.zero_le _)]
  rw [hrhs, ← Finset.sum_biUnion]
  · exact (sum_congr (by
     ext α; simp only [Finset.mem_biUnion, mem_range, mem_filter]; exact ⟨fun ⟨_, _, h, _⟩ => h, fun h => ⟨α 5, Nat.lt_succ_of_le
       (Finset.le_sup (f := fun α : Fin 6 →₀ ℕ => α 5) h), h, rfl⟩⟩)
     fun _ _ => rfl).symm
  · intro s₁ _ s₂ _ hne
    exact disjoint_left.mpr fun α h₁ h₂ =>
     hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
 have hkill3_E : kl3 (sE F0) = 0 := by
  have hcomm : ∀ p : S0, kl3 (sE (kl3 p)) = kl3 (sE p) := fun p => by
   induction p using MvPolynomial.induction_on with
   | C c => simp [kl3, algebraMap_eq]
   | add f g hf hg => simp [map_add, hf, hg]
   | mul_X f a hf =>
    have hk2 : ∀ q, kl3 (kl3 q) = kl3 q := fun q =>
     congr_fun (show kl3.comp kl3 = kl3 from
      MvPolynomial.algHom_ext fun b => by fin_cases b <;> simp [kl3]) q
    rw [map_mul, sE.leibniz, sE.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
     map_add, map_add, map_mul, map_mul, map_mul, map_mul, hk2, hf]
    fin_cases a <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
     simp [kl3, (slXV _).1]
  rw [hcomm F, hE, map_zero]
 have hkill3_H : sH F0 = 0 := by
  have hcomm : ∀ p : S0, sH (kl3 p) = kl3 (sH p) := fun p => by
   induction p using MvPolynomial.induction_on with
   | C c => simp [kl3, algebraMap_eq]
   | add f g hf hg => simp [map_add, hf, hg]
   | mul_X f a hf =>
    rw [map_mul, sH.leibniz, sH.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hf]
    fin_cases a <;> simp [kl3, (slXV _).2.2, smul_eq_mul]
  rw [hcomm F, hH, map_zero]
 have hslE_no5 : ∀ u : S0, (∀ α ∈ u.support, α 3 = 0 ∧ α 5 = 0) → ∀ α ∈ (sE u).support, α 3 = 0 ∧ α 5 = 0 := fun u hu α hα => by
  have hterm : ∀ (a b : Fin 6), a ≠ 3 → a ≠ 5 → ∀ γ ∈ (X a * pderiv b u).support, γ 3 = 0 ∧ γ 5 = 0 := by
   intro a b ha3 ha5 γ hγ
   rw [u.as_sum, map_sum, mul_sum] at hγ
   have ⟨β, hβ, hne⟩ : ∃ β ∈ u.support, coeff γ (X a * pderiv b (monomial β (coeff β u))) ≠ 0 := by
    by_contra hall; push Not at hall
    have := mem_support_iff.mp hγ
    rw [coeff_sum, sum_eq_zero hall] at this; exact this rfl
   rw [X, pderiv_monomial, monomial_mul, one_mul, coeff_monomial] at hne
   split_ifs at hne with he
   · obtain ⟨hb3, hb5⟩ := hu β hβ
     rw [← he]; simp [single_apply, ha3, ha5, hb3, hb5]
   · exact absurd rfl hne
  have h3z : pderiv 5 u = 0 := by
   rw [u.as_sum, map_sum]; refine sum_eq_zero fun β hβ => ?_
   rw [pderiv_monomial, (hu β hβ).2]; simp
  have heq : sE u = X 0 * pderiv 1 u + X 2 * pderiv 4 u := by
   simp [sE, smul_eq_mul, h3z, add_assoc]
  rw [heq] at hα
  rcases mem_union.mp (support_add hα) with h | h
  · exact hterm 0 1 (by omega) (by omega) α h
  · exact hterm 2 4 (by omega) (by omega) α h
 have hslice_E : ∀ s ∈ range (M5 + 1), sE (slice s) = 0 := by
  have hsumE : ∑ t ∈ range (M5 + 1), sE (slice t) * X 5 ^ t = 0 := by
   have h0 : kl3 (sE F0) = 0 := hkill3_E
   rw [← h0]; conv_rhs => rw [hF0_sum]
   rw [map_sum, map_sum]; symm; refine sum_congr rfl fun t _ => ?_
   have hX5 : ∀ n : ℕ, kl3 (sE (X 5 ^ n)) = 0 := fun n => by
    induction n with
    | zero => simp
    | succ n iht =>
     have hE5 : sE (X 5) = X 3 := by simp [(slXV 5).1]
     have hk3 : kl3 (X 3) = 0 := by simp [kl3]
     rw [pow_succ, sE.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, iht, hE5, hk3]; ring
   have hfix : ∀ u : S0, (∀ α ∈ u.support, α 3 = 0 ∧ α 5 = 0) → kl3 u = u := fun u hu => by
    have hus := u.as_sum
    conv_lhs => rw [hus]
    conv_rhs => rw [hus]
    rw [map_sum]; refine sum_congr rfl fun β hβ => ?_
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six, (hu β hβ).1, pow_zero]; simp [kl3]
   rw [sE.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hX5 t, mul_zero, zero_add, hfix _ (hslE_no5 _ (hslice_supp t)), map_pow]
   have hk5 : kl3 (X 5) = X 5 := by simp [kl3]
   rw [hk5, mul_comm]
  intro s hs; ext α; rw [coeff_zero]
  by_cases ha5 : α 5 = 0
  · have hc := congrArg (coeff (α + single 5 s)) hsumE
    rw [coeff_sum, coeff_zero, sum_eq_single s (fun t _ hne => by
      rw [X_pow_eq_monomial, mul_comm, coeff_monomial_mul']
      split_ifs with hle
      · by_contra hnz
        have ht0 := (hslE_no5 _ (hslice_supp t) _ (mem_support_iff.mpr (by simpa using hnz))).2
        have hlet := hle 5; simp [ha5] at ht0 hlet; omega
      · rfl) (fun h => absurd hs h),
     X_pow_eq_monomial, mul_comm, coeff_monomial_mul',
     if_pos le_add_self, add_tsub_cancel_right, one_mul] at hc
    exact hc
  · by_contra hnz
    exact ha5 (hslE_no5 _ (hslice_supp s) α (mem_support_iff.mpr (by simpa using hnz))).2
 have hslice_H : ∀ s ∈ range (M5 + 1), sH (slice s) = (s : ℚ) • slice s := by
  intro s _; simp only [slice, map_sum, smul_sum]
  refine sum_congr rfl fun α hα => ?_
  obtain ⟨hαF, hα5⟩ := mem_filter.mp hα
  rw [slH_monomial]; congr 1
  have hwt0 : slWt α = 0 := by
   have hc := congrArg (coeff α) hkill3_H
   have hsum : sH F0 = ∑ β ∈ F0.support, (slWt β : ℚ) • monomial β (coeff β F0) := by
    conv_lhs => rw [F0.as_sum]; rw [map_sum]
    exact sum_congr rfl fun β _ => slH_monomial β _
   rw [hsum, coeff_sum, coeff_zero, sum_eq_single α (fun β _ hne => by simp [coeff_monomial, hne])
     (fun h => absurd hαF h)] at hc
   simp only [coeff_smul, coeff_monomial, if_pos rfl, smul_eq_mul] at hc
   exact_mod_cast (mul_eq_zero.mp hc).resolve_right (mem_support_iff.mp hαF)
  have h1 : slWt (α - single 5 s) = (s : ℤ) := by
   simp only [slWt, tsub_apply, single_apply] at hwt0 ⊢
   have := hα5; simp only [show ¬((0 : Fin 6) = 5) by omega, show ¬((1 : Fin 6) = 5) by omega,
    show ¬((2 : Fin 6) = 5) by omega, show ¬((3 : Fin 6) = 5) by omega,
    show ¬((4 : Fin 6) = 5) by omega, if_false, if_true, tsub_zero, hα5, tsub_self]
   push_cast; omega
  exact_mod_cast h1
 have hslice_lift : ∀ s ∈ range (M5 + 1), ∃ Ps : MvP (Fin 3) ℚ, kl3 (aeval gD Ps) = slice s * X 5 ^ s := by
  intro s hs
  obtain ⟨R3, hR3⟩ := h4var (slice s) (hslice_supp s) (hslice_E s hs)
  have hslH_sub3 : ∀ δ : Fin 3 →₀ ℕ, sH (aeval sb3 (monomial δ (1 : ℚ))) = ((δ 0 + δ 1 : ℕ) : ℚ) • aeval sb3 (monomial δ (1 : ℚ)) := by
   intro δ
   rw [monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), prod_univ_three]
   simp only [map_mul, map_pow, aeval_X, sb3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
   have hpow0 : ∀ k : ℕ, sH (X 0 ^ k) = (k : ℚ) • X 0 ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
     rw [pow_succ, sH.leibniz, ih, (slXV 0).2.2]
     simp [Algebra.smul_def, algebraMap_eq]; push_cast; ring
   have hpow2 : ∀ k : ℕ, sH (X 2 ^ k) = (k : ℚ) • X 2 ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
     rw [pow_succ, sH.leibniz, ih, (slXV 2).2.2]
     simp [Algebra.smul_def, algebraMap_eq]; push_cast; ring
   have hpowD : ∀ k : ℕ, sH (gD 2 ^ k) = 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, sH.leibniz, ih, (slGD0 2).2.2]; simp
   change sH (X 0 ^ δ 0 * X 2 ^ δ 1 * gD 2 ^ δ 2) = ((δ 0 + δ 1 : ℕ) : ℚ) • (X 0 ^ δ 0 * X 2 ^ δ 1 * gD 2 ^ δ 2)
   simp only [sH.leibniz, hpow0, hpow2, hpowD, smul_zero, add_zero, smul_eq_mul, Algebra.smul_def, algebraMap_eq, Nat.cast_add, map_add, map_natCast]; ring
  let R3s : MvP (Fin 3) ℚ := ∑ δ ∈ R3.support.filter (fun δ => δ 0 + δ 1 = s), monomial δ (coeff δ R3)
  have hR3s : aeval sb3 R3s = slice s := by
   have hlin : ∀ δ ∈ R3.support, δ 0 + δ 1 ≠ s → coeff δ R3 = 0 := by
    intro δ hδ hne
    have hsub3_inj : Function.Injective
      (aeval sb3 : MvP (Fin 3) ℚ →ₐ[ℚ] S0) := fun A B hab => by
     let emb : MvP (Fin 3) ℚ →ₐ[ℚ] MvP (Fin 4) ℚ := aeval (![X 0, X 1, X 2])
     have hemb : Function.Injective emb := fun A B h => by
      let pr : MvP (Fin 4) ℚ →ₐ[ℚ] MvP (Fin 3) ℚ := aeval (![X 0, X 1, X 2, 0])
      have hcomp : pr.comp emb = AlgHom.id ℚ _ := by
       apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [pr, emb]
      have h1 := congr_fun hcomp A; have h2 := congr_fun hcomp B
      exact h1.symm.trans ((congrArg pr h).trans h2)
     refine hemb (hsub4_inj ?_)
     have hmv : ∀ C, aeval sub4 (emb C) = aeval sb3 C := fun C => by
      change ((aeval sub4).comp emb) C = _; congr 1; apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [emb, sub4, sb3]
     rw [hmv, hmv, hab]
    have heqH : aeval sb3
      (∑ ε ∈ R3.support, (((ε 0 + ε 1 : ℕ) : ℚ) - (s : ℚ)) •
       monomial ε (coeff ε R3)) = 0 := by
     rw [map_sum]
     calc
      ∑ ε ∈ R3.support, aeval sb3 _
       = sH (aeval sb3 R3) - (s : ℚ) • aeval sb3 R3 := by
        conv_rhs => rw [R3.as_sum]
        simp only [map_sum, smul_sum, ← sum_sub_distrib, map_smul, sub_smul]
        refine sum_congr rfl fun ε _ => ?_
        have hm : monomial ε (coeff ε R3) = coeff ε R3 • monomial ε 1 := by
         simp [smul_monomial]
        rw [hm]; simp only [map_sub, map_smul, derMS]; exact congrArg (· - _)
         ((smul_comm _ _ _).trans (congrArg (_ • ·) (hslH_sub3 ε).symm))
      _ = 0 := by rw [hR3, hslice_H s hs, sub_self]
    have h0p := hsub3_inj (heqH.trans (map_zero _).symm)
    have hc := congrArg (coeff δ) h0p
    simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, coeff_zero] at hc
    rw [sum_eq_single δ (fun ε _ h => by simp [h]) (fun h => absurd hδ h), if_pos rfl] at hc
    exact (mul_eq_zero.mp hc).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hne))
   rw [← hR3]; conv_rhs => rw [R3.as_sum]
   simp only [R3s, map_sum]; exact sum_subset (Finset.filter_subset _ _) fun δ hδ hnot => by
    have hne : δ 0 + δ 1 ≠ s := fun h => hnot (mem_filter.mpr ⟨hδ, h⟩)
    simp [hlin δ hδ hne]
  refine ⟨∑ δ ∈ R3.support.filter (fun δ => δ 0 + δ 1 = s), C (coeff δ R3) * ((-X 1) ^ δ 0 * X 0 ^ δ 1 * X 2 ^ δ 2), ?_⟩
  rw [← hR3s]; simp only [R3s, map_sum, sum_mul]
  refine sum_congr rfl fun δ hδ => ?_
  have hds : δ 0 + δ 1 = s := (mem_filter.mp hδ).2
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), prod_univ_three, ← hds, pow_add]; simp only [map_mul, map_pow, map_neg, aeval_C, aeval_X, algebraMap_eq]
  dsimp [sb3, gD, minors2, gMat]
  simp only [map_sub, map_mul, aeval_C, algebraMap_eq, aeval_X, kl3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]; ring
 choose Ps hPs using hslice_lift
 let P : MvP (Fin 3) ℚ := (range (M5 + 1)).attach.sum (fun x => Ps x.1 x.2)
 have hkill_eq : kl3 (F - aeval gD P) = 0 := by
  rw [map_sub, sub_eq_zero]; change F0 = _
  simp only [P, map_sum]; rw [hF0_sum, ← sum_attach (range (M5 + 1))]; exact sum_congr rfl fun x _ => (hPs x.1 x.2).symm
 set G := F - aeval gD P
 have hFG : sF G = 0 := by
  have hFP : ∀ R : MvP (Fin 3) ℚ, sF (aeval gD R) = 0 := fun R => by
   induction R using MvPolynomial.induction_on with
   | C c => simp [algebraMap_eq]
   | add f g hf hg => simp [map_add, hf, hg]
   | mul_X f j hf => rw [map_mul, sF.leibniz, hf, aeval_X, (slGD0 j).2.1]; simp
  simp [G, map_sub, hF, hFP P]
 have hG0 : G = 0 := by
  by_contra hne
  have hdvd : ∀ q : S0, kl3 q = 0 → ∃ r : S0, q = X 3 * r := fun q hq => by
   have hpos : ∀ α ∈ q.support, 1 ≤ α 3 := fun α hα => by
    by_contra h0; have ha3 : α 3 = 0 := by omega
    have hc := congrArg (coeff α) hq
    rw [q.as_sum, map_sum, coeff_sum, coeff_zero, sum_eq_single α (fun β _ hne' => by
      by_cases hb3 : β 3 = 0
      · have hm : kl3 (monomial β (coeff β q)) = monomial β (coeff β q) := by
         rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six, hb3]; simp [kl3]
        rw [hm, coeff_monomial, if_neg hne']
      · rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six]
        simp [kl3, zero_pow hb3]) (fun h => absurd hα h)] at hc
    have hm : kl3 (monomial α (coeff α q)) = monomial α (coeff α q) := by
     rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_six, ha3]; simp [kl3]
    rw [hm, coeff_monomial, if_pos rfl] at hc; exact mem_support_iff.mp hα hc
   refine ⟨∑ α ∈ q.support, monomial (α - single 3 1) (coeff α q), ?_⟩
   conv_lhs => rw [q.as_sum]
   rw [mul_sum]
   refine sum_congr rfl fun α hα => ?_
   rw [X, monomial_mul, one_mul, add_comm, (show α - single 3 1 + single 3 1 = α from tsub_add_cancel_of_le fun i => by
      by_cases hi : i = 3
      · subst hi; simpa using hpos α hα
      · rw [single_eq_of_ne hi]; exact Nat.zero_le _)]
  have hpow_all : ∀ m : ℕ, ∃ H : S0, G = X 3 ^ (m + 1) * H := fun m => by
   induction m with
   | zero => simpa using hdvd G hkill_eq
   | succ m ihm =>
    obtain ⟨H, hH'⟩ := ihm
    have hFpow : ∀ n : ℕ, sF (X 3 ^ (n + 1)) = (((n + 1 : ℕ) : ℚ) • X 5) * X 3 ^ n := fun n => by
     induction n with
     | zero => simp [(slXV 3).2.1]
     | succ k ihk =>
      have hF3 : sF (X 3) = X 5 := by simp [(slXV 3).2.1]
      rw [pow_succ (X 3) (k + 1), sF.leibniz, smul_eq_mul, smul_eq_mul, ihk, hF3]
      have hsc : ∀ (r : ℚ) (x : S0), r • x = C r * x := fun r x => by
       rw [Algebra.smul_def, algebraMap_eq]
      rw [hsc ((k + 1 : ℕ) : ℚ), hsc ((k + 1 + 1 : ℕ) : ℚ), pow_succ (X 3) k]
      simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
    have h0 : sF (X 3 ^ (m + 1) * H) = 0 := hH' ▸ hFG
    rw [sF.leibniz, hFpow m, smul_eq_mul] at h0
    have hfact : X 3 ^ m * (X 3 * sF H + (((m + 1 : ℕ) : ℚ) • X 5) * H) = 0 := by
     linear_combination h0
    have hlin := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero m (X_ne_zero 3))
    have hkH : kl3 H = 0 := by
     have := congrArg kl3 hlin
     simp only [map_add, map_mul, map_smul, map_zero, kl3, aeval_X, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add] at this
     have h1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
     have h2 := (smul_eq_zero.mp (show ((m + 1 : ℕ) : ℚ) • (X 5 * kl3 H) = 0 by
      simpa [smul_mul_assoc] using this)).resolve_left h1
     exact (mul_eq_zero.mp h2).resolve_left (X_ne_zero 5)
    obtain ⟨H', rfl⟩ := hdvd H hkH
    exact ⟨H', by rw [hH', pow_succ]; ring⟩
  set dG := G.totalDegree with hdG
  obtain ⟨H, hH'⟩ := hpow_all dG
  have hHne : H ≠ 0 := fun h => hne (by rw [h, mul_zero] at hH'; exact hH')
  obtain ⟨α, hα⟩ : ∃ α, coeff α H ≠ 0 := by
   by_contra hall; push Not at hall; exact hHne (MvPolynomial.ext _ _ fun α => by rw [hall α, coeff_zero])
  have hGne : coeff (single 3 (dG + 1) + α) G ≠ 0 := by
   rw [hH', X_pow_eq_monomial, coeff_monomial_mul, one_mul]; exact hα
  have hle : (single (3 : Fin 6) (dG + 1) + α).sum (fun _ e => e) ≤ dG := hdG ▸ le_totalDegree (mem_support_iff.mpr hGne)
  rw [sum_fintype _ _ (fun _ => rfl)] at hle
  have hge := Finset.single_le_sum (f := fun i : Fin 6 =>
   (single (3 : Fin 6) (dG + 1) + α) i)
   (fun _ _ => Nat.zero_le _) (mem_univ (3 : Fin 6))
  simp only [Finsupp.add_apply, single_eq_same] at hge hle; omega
 exact ⟨P, (sub_eq_zero.mp hG0).symm⟩
end Sec3A
section Sec3B
open MvPolynomial (C X X_pow_eq_monomial aeval aeval_X aeval_monomial algebraMap_eq coeff coeff_homogeneousComponent coeff_monomial coeff_monomial_mul' coeff_pderiv coeff_sum coeff_zero homogeneousComponent homogeneousComponent_eq_zero homogeneousComponent_isHomogeneous isHomogeneous_C mem_support_iff monomial monomial_mul notMem_support_iff pderiv pderiv_X pderiv_monomial smul_monomial sum_homogeneousComponent support_add)
theorem genPPowInj {m k : ℕ} (h : gP ^ m = gP ^ k) : m = k := by
 let ev : S0 →ₐ[ℚ] ℚ := aeval (![1, 1, 0, 2, 1, 0] : Fin 6 → ℚ)
 have hevP : ev gP = -4 := by
  rw [gPEq]; simp [ev, gD, minors2, gMat]; norm_num
 have h1 : (-4 : ℚ) ^ m = (-4 : ℚ) ^ k := by
  simpa [map_pow, hevP] using congrArg ev h
 have h2 : (4 : ℚ) ^ m = (4 : ℚ) ^ k := by
  simpa [abs_pow] using congrArg abs h1
 by_contra hne
 rcases lt_or_gt_of_ne hne with hlt | hgt
 · exact absurd h2 (pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 4) hlt).ne
 · exact absurd h2.symm (pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 4) hgt).ne
theorem isHom_mon (α : Fin 6 →₀ ℕ) (c : ℚ) :
  (monomial α c : S0).IsHomogeneous (weight 1 α) := fun β hβ => by
 rw [coeff_monomial] at hβ
 split_ifs at hβ with h
 · exact h ▸ rfl
 · exact absurd rfl hβ
theorem homCompEq {d : ℕ} {f : S0} (hf : f.IsHomogeneous d) (n : ℕ) :
  homogeneousComponent n f = if d = n then f else 0 := by
 have hw : ∀ α : Fin 6 →₀ ℕ, (weight 1 α : ℕ) = Finsupp.degree α := fun α => by
  simp [weight_apply, degree_apply, Finsupp.sum]
 ext α; rw [coeff_homogeneousComponent]
 by_cases hdn : d = n
 · subst hdn; rw [if_pos rfl]
   by_cases hc : coeff α f = 0
   · simp [hc]
   · exact if_pos ((hw α).symm.trans (hf hc))
 · rw [if_neg hdn, coeff_zero]
   split_ifs with h
   · by_contra hc; exact hdn ((hf hc).symm.trans ((hw α).trans h))
   · rfl
def dLF (a : Fin 6)
  (z : LocalizedModule (powers gP) S0) :
  LocalizedModule (powers gP) S0 :=
 liftOn z
  (fun p =>
   let k := p.2.2.choose
   LocalizedModule.mk
    (gP * pderiv a p.1 - ((k : ℕ) : ℚ) • (pderiv a gP * p.1))
    ⟨gP ^ (k + 1), pMem gP (k + 1)⟩)
  (fun p₁ p₂ heq => by
   obtain ⟨⟨_, r, rfl⟩, hr⟩ := heq
   set k₁ := p₁.2.2.choose; set k₂ := p₂.2.2.choose
   have hk₁ : gP ^ k₁ = p₁.2.1 := p₁.2.2.choose_spec
   have hk₂ : gP ^ k₂ = p₂.2.1 := p₂.2.2.choose_spec
   have hr' : gP ^ (r + k₂) * p₁.1 = gP ^ (r + k₁) * p₂.1 := by
    simp only [smul_def, smul_eq_mul] at hr
    rw [← hk₁, ← hk₂] at hr; simpa only [pow_add, mul_assoc] using hr
   have hpdP : ∀ n : ℕ, pderiv a (gP ^ n) = C (n : ℚ) * pderiv a gP * gP ^ (n - 1) := fun n => by
    induction n with
    | zero => simp [one_smul]
    | succ n ihn =>
     rw [pow_succ, leibniz, ihn]
     cases n <;> simp [smul_eq_mul, pow_succ] <;> ring
   have hd := congrArg (pderiv a) hr'
   simp only [leibniz, hpdP, smul_eq_mul] at hd
   have hd' := congrArg (gP * ·) hd
   have hpow_cancel : ∀ n : ℕ, 1 ≤ n → gP * gP ^ (n - 1) = gP ^ n := fun n hn => by
    rw [← pow_succ', Nat.sub_add_cancel hn]
   refine mk_eq.mpr ⟨⟨gP ^ r, pMem gP r⟩, ?_⟩
   simp only [smul_def, smul_eq_mul, Algebra.smul_def, algebraMap_eq,
    map_natCast]
   have hL : gP * (gP ^ (r + k₂) * pderiv a p₁.1 + p₁.1 * (C ((r + k₂ : ℕ) : ℚ) * pderiv a gP * gP ^ (r + k₂ - 1))) = gP ^ (r + k₂ + 1) * pderiv a p₁.1 + C ((r + k₂ : ℕ) : ℚ) * pderiv a gP *
       (gP ^ (r + k₂) * p₁.1) := by
    by_cases hz : r + k₂ = 0
    · simp [hz]
    · calc gP * _ = gP * gP ^ (r + k₂) * pderiv a p₁.1 + C ((r + k₂ : ℕ) : ℚ) * pderiv a gP * ((gP * gP ^ (r + k₂ - 1)) * p₁.1) := by ring
       _ = _ := by rw [← pow_succ', hpow_cancel _ (by omega)]
   have hR : gP * (gP ^ (r + k₁) * pderiv a p₂.1 + p₂.1 * (C ((r + k₁ : ℕ) : ℚ) * pderiv a gP * gP ^ (r + k₁ - 1))) = gP ^ (r + k₁ + 1) * pderiv a p₂.1 + C ((r + k₁ : ℕ) : ℚ) * pderiv a gP *
       (gP ^ (r + k₁) * p₂.1) := by
    by_cases hz : r + k₁ = 0
    · simp [hz]
    · calc gP * _ = gP * gP ^ (r + k₁) * pderiv a p₂.1 + C ((r + k₁ : ℕ) : ℚ) * pderiv a gP * ((gP * gP ^ (r + k₁ - 1)) * p₂.1) := by ring
       _ = _ := by rw [← pow_succ', hpow_cancel _ (by omega)]
   rw [hL, hR] at hd'; simp only [Nat.cast_add, map_add] at hd'
   calc
    gP ^ r * (gP ^ (k₂ + 1) * (gP * pderiv a p₁.1 -
      C (k₁ : ℚ) * (pderiv a gP * p₁.1)))
     = gP * (gP ^ (r + k₂ + 1) * pderiv a p₁.1 + (C (r : ℚ) + C (k₂ : ℚ)) * pderiv a gP * (gP ^ (r + k₂) * p₁.1)) -
      gP * (C (r : ℚ) + C (k₁ : ℚ) + C (k₂ : ℚ)) * pderiv a gP * (gP ^ (r + k₂) * p₁.1) := by
      simp only [pow_add, pow_one]; ring
    _ = gP * (gP ^ (r + k₁ + 1) * pderiv a p₂.1 + (C (r : ℚ) + C (k₁ : ℚ)) * pderiv a gP * (gP ^ (r + k₁) * p₂.1)) -
      gP * (C (r : ℚ) + C (k₁ : ℚ) + C (k₂ : ℚ)) * pderiv a gP * (gP ^ (r + k₁) * p₂.1) := by rw [hd', hr']
    _ = gP ^ r * (gP ^ (k₁ + 1) * (gP * pderiv a p₂.1 -
      C (k₂ : ℚ) * (pderiv a gP * p₂.1))) := by
      simp only [pow_add, pow_one]; ring)
theorem dLocFMk (a : Fin 6) (u : S0) (k : ℕ) :
  dLF a (LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩) = LocalizedModule.mk
    (gP * pderiv a u - (k : ℚ) • (pderiv a gP * u))
    ⟨gP ^ (k + 1), pMem gP (k + 1)⟩ := by
 have hm : (pMem gP k).choose = k := genPPowInj (pMem gP k).choose_spec
 exact congrArg₂ (fun (k₁ k₂ : ℕ) => LocalizedModule.mk
  (gP * pderiv a u - (k₁ : ℚ) • (pderiv a gP * u))
  ⟨gP ^ (k₂ + 1), pMem gP (k₂ + 1)⟩) hm hm
def dLoc (a : Fin 6) :
    LocalizedModule (powers gP) S0 →ₗ[ℚ]
      LocalizedModule (powers gP) S0 where
  toFun := dLF a
  map_add' x y := by
    have hmk := dLocFMk a
    induction x using induction_on with
    | h u₁ s₁ =>
      induction y using induction_on with
      | h u₂ s₂ =>
        obtain ⟨k₁, hk₁⟩ := s₁.2; obtain ⟨k₂, hk₂⟩ := s₂.2
        have hs₁ : s₁ = ⟨gP ^ k₁, pMem gP k₁⟩ := Subtype.ext hk₁.symm
        have hs₂ : s₂ = ⟨gP ^ k₂, pMem gP k₂⟩ := Subtype.ext hk₂.symm
        subst hs₁ hs₂
        have hmul_s : (⟨gP ^ k₁, pMem gP k₁⟩ * ⟨gP ^ k₂, pMem gP k₂⟩ :
            powers gP) = ⟨gP ^ (k₁ + k₂), pMem gP (k₁ + k₂)⟩ :=
          Subtype.ext (pow_add gP k₁ k₂).symm
        rw [mk_add_mk]
        have hml : LocalizedModule.mk
              ((⟨gP ^ k₂, pMem gP k₂⟩ : powers gP) • u₁ + (⟨gP ^ k₁, pMem gP k₁⟩ : powers gP) • u₂)
            (⟨gP ^ k₁, pMem gP k₁⟩ * ⟨gP ^ k₂, pMem gP k₂⟩) =
            LocalizedModule.mk (gP ^ k₂ * u₁ + gP ^ k₁ * u₂)
              ⟨gP ^ (k₁ + k₂), pMem gP (k₁ + k₂)⟩ := by
          rw [hmul_s]; rfl
        rw [hml, hmk, hmk, hmk, mk_add_mk]; simp only [map_add, leibniz, smul_eq_mul]
        have hpdP : ∀ n : ℕ, pderiv a (gP ^ (n + 1)) = C ((n + 1 : ℕ) : ℚ) * pderiv a gP * gP ^ n := fun n => by
          induction n with
          | zero => simp [one_smul]
          | succ n ihn =>
            rw [pow_succ (gP) (n + 1), leibniz, ihn]
            simp only [smul_eq_mul, pow_succ, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
        refine mk_eq.mpr ⟨1, ?_⟩
        simp only [smul_def, coe_mul, one_smul, smul_eq_mul]
        have hpd1 : pderiv a (1 : S0) = 0 := Derivation.map_one_eq_zero _
        cases k₁ <;> cases k₂ <;>
          (simp only [zero_add, add_zero, pow_zero, hpdP, hpd1]
           simp only [Nat.cast_zero, map_zero, map_one, mul_zero, zero_mul, add_zero, zero_add, sub_zero, one_mul, mul_one, pow_add, pow_succ, pow_one, Algebra.smul_def, algebraMap_eq, map_natCast]
           push_cast; ring)
  map_smul' c x := by
    induction x using induction_on with
    | h u s =>
      have hsm : c • LocalizedModule.mk u s = LocalizedModule.mk (c • u) s := by
        rw [← IsScalarTower.algebraMap_smul S0 c, smul'_mk, IsScalarTower.algebraMap_smul]
      rw [hsm, RingHom.id_apply]
      obtain ⟨k, hk⟩ := s.2
      have hs : s = ⟨gP ^ k, pMem gP k⟩ := Subtype.ext hk.symm; subst hs
      change dLF a _ = c • dLF a _
      rw [dLocFMk, dLocFMk, ← IsScalarTower.algebraMap_smul S0 c (LocalizedModule.mk _ _), smul'_mk, IsScalarTower.algebraMap_smul]; congr 1
      have hpc : pderiv a (c • u) = c • pderiv a u := (pderiv a).map_smul_of_tower c u
      rw [hpc]
      simp only [Algebra.smul_def, algebraMap_eq, map_natCast]; ring
theorem gPNe0 : gP ≠ 0 := by
 intro h0
 have h1 : (X 0 * X 1 * X 2 : MvP (Fin 3) ℚ) = 0 := aevalGenDInj (by simpa [gPEq] using h0)
 have hc := congrArg
  (coeff (single 0 1 + single 1 1 + single 2 1)) h1
 simp [X, monomial_mul] at hc
theorem dLoc_mk (a : Fin 6) (u : S0) (k : ℕ) :
  dLoc a (LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩) = LocalizedModule.mk
    (gP * pderiv a u - ((k : ℕ) : ℚ) • (pderiv a gP * u))
    ⟨gP ^ (k + 1), pMem gP (k + 1)⟩ := by
 exact dLocFMk a u k
theorem dLocSub (a : Fin 6)
  {z : LocalizedModule (powers (∏ j : Fin 3, gD j)) S0}
  (hz : z ∈ topCechSub gD S0) : dLoc a z ∈ topCechSub gD S0 := by
 refine iSup_induction _
  (motive := fun z => dLoc a z ∈ topCechSub gD S0) hz
  (fun j _ ⟨y, hy⟩ => ?_) (by rw [map_zero]; exact zero_mem _)
  (fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
 subst hy
 induction y using induction_on with
 | h v s =>
  let Qj : S0 := ∏ i ∈ univ.erase j, gD i
  obtain ⟨k, hk⟩ := s.2
  have hs : s = ⟨Qj ^ k, pMem Qj k⟩ := Subtype.ext hk.symm; subst hs
  have hPfact : gP = Qj * gD j := by
   simpa [gP, Qj, cPrd, mul_comm] using
    (mul_prod_erase univ gD (mem_univ j)).symm
  have hPf : (∏ i : Fin 3, gD i) = Qj * gD j := hPfact
  rw [lResM (prod_dvd_prod_of_subset (univ.erase j) univ gD
   (subset_univ _)) hPf S0 v k]
  change dLoc a (LocalizedModule.mk (gD j ^ k • v) ⟨gP ^ k, pMem gP k⟩) ∈ _
  rw [dLoc_mk]
  have hnum : gP * pderiv a (gD j ^ k • v) -
    (k : ℚ) • (pderiv a gP * (gD j ^ k • v)) =
    gD j ^ (k + 1) • (Qj * pderiv a v -
     (k : ℚ) • (pderiv a Qj * v)) := by
   have hpd : ∀ m : ℕ, pderiv a (gD j ^ m) = C (m : ℚ) * pderiv a (gD j) * gD j ^ (m - 1) := fun m => by
    induction m with
    | zero => simp [one_smul]
    | succ n ihn =>
     rw [pow_succ, leibniz, ihn]; cases n <;> simp [smul_eq_mul, pow_succ] <;> ring
   have hcancel : gD j * (C (k : ℚ) * pderiv a (gD j) * gD j ^ (k - 1)) = C (k : ℚ) * pderiv a (gD j) * gD j ^ k := by cases k with | zero => simp [one_smul] | succ n => simp [pow_succ']; ring
   have halg {A : Type} [CommRing A] (q d dv dd dq c dk dk1 w : A)
     (hc : d * (c * dd * dk1) = c * dd * dk) :
     q * d * (dk * dv + w * (c * dd * dk1)) - c * ((q * dd + d * dq) * (dk * w)) = dk * d * (q * dv - c * (dq * w)) := by linear_combination q * w * hc
   simp only [smul_eq_mul, hPfact, leibniz, hpd k, Algebra.smul_def, algebraMap_eq, pow_succ]; exact halg Qj (gD j) _ _ _ (C (k : ℚ)) _ _ v hcancel
  rw [hnum]
  change LocalizedModule.mk _ ⟨(∏ i : Fin 3, gD i) ^ (k + 1), pMem _ (k + 1)⟩ ∈ _
  rw [← lResM (prod_dvd_prod_of_subset (univ.erase j) univ gD
   (subset_univ _)) hPf S0 _ (k + 1)]
  exact mem_iSup_of_mem j ⟨_, rfl⟩
def dTop (a : Fin 6) : Module.End ℚ (TopCech gD S0) := mapQ ((topCechSub gD S0).restrictScalars ℚ)
  ((topCechSub gD S0).restrictScalars ℚ) (dLoc a) (fun _ h => dLocSub a h)
theorem dTopLeib (a : Fin 6) (f : S0) (v : TopCech gD S0) :
  dTop a (f • v) = f • dTop a v + pderiv a f • v := by
 induction v using Submodule.Quotient.induction_on with
 | H z =>
  induction z using induction_on with
  | h u s =>
   obtain ⟨k, hk⟩ := s.2
   have hs : s = ⟨gP ^ k, pMem gP k⟩ := Subtype.ext hk.symm; subst hs
   change Submodule.Quotient.mk (p := topCechSub gD S0)
     (dLoc a (f • LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩)) =
    Submodule.Quotient.mk
     (f • dLoc a (LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩) + pderiv a f • LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩)
   congr 1; simp only [smul'_mk, smul_eq_mul, dLoc_mk, mk_add_mk, leibniz, smul_def]; exact mk_eq.mpr ⟨1, by
    simp only [smul_def, coe_mul, one_smul, smul_eq_mul, Algebra.smul_def, algebraMap_eq, map_natCast, pow_succ]; ring⟩
theorem dTopX (a b : Fin 6) (v : TopCech gD S0) :
  (X b : S0) • dTop a v = dTop a ((X b : S0) • v) - (if b = a then v else 0) := by
 rw [dTopLeib, pderiv_X, Pi.single_apply]
 split_ifs <;> simp
theorem dTopComm (a b : Fin 6) : Commute (dTop a) (dTop b) := by
 apply LinearMap.ext; intro v
 induction v using Submodule.Quotient.induction_on with
 | H z =>
  induction z using induction_on with
  | h u s =>
   obtain ⟨k, hk⟩ := s.2
   have hs : s = ⟨gP ^ k, pMem gP k⟩ := Subtype.ext hk.symm; subst hs
   change Submodule.Quotient.mk (p := topCechSub gD S0)
     (dLoc a (dLoc b (LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩))) =
    Submodule.Quotient.mk
     (dLoc b (dLoc a (LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩)))
   congr 1
   have hpc : ∀ p : S0, pderiv a (pderiv b p) = pderiv b (pderiv a p) := fun p => by
    by_cases hab : a = b
    · subst hab; rfl
    · ext α; simp only [coeff_pderiv, add_assoc, add_comm (single b 1) (single a 1), Finsupp.add_apply, single_eq_of_ne hab, single_eq_of_ne (Ne.symm hab), Nat.cast_add, Nat.cast_zero, add_zero]; ring
   simp only [dLoc_mk, map_sub, leibniz, smul_eq_mul, hpc u, hpc gP,
    show ∀ (r : ℚ) (q : S0), pderiv a (r • q) = r • pderiv a q from fun r q => (pderiv a).toLinearMap.map_smul r q,
    show ∀ (r : ℚ) (q : S0), pderiv b (r • q) = r • pderiv b q from fun r q => (pderiv b).toLinearMap.map_smul r q]
   refine mk_eq.mpr ⟨1, ?_⟩
   simp only [smul_def, one_smul, smul_eq_mul, Algebra.smul_def, algebraMap_eq, map_natCast, Nat.cast_add, Nat.cast_one, map_add, map_one]; ring
theorem mkMemGenDPow (j : Fin 3) (w : S0) (k : ℕ) :
  Submodule.Quotient.mk (p := topCechSub gD S0)
   (LocalizedModule.mk (gD j ^ k * w) ⟨gP ^ k, pMem gP k⟩) = 0 := by
 rw [mk_eq_zero]
 have hPfact : (∏ i : Fin 3, gD i) = cPrd gD (univ.erase j) * gD j := by
  simpa [cPrd, mul_comm] using
   (mul_prod_erase univ gD (mem_univ j)).symm
 change LocalizedModule.mk (gD j ^ k • w) ⟨(∏ i : Fin 3, gD i) ^ k, pMem _ k⟩ ∈ _
 rw [← lResM (prod_dvd_prod_of_subset (univ.erase j) univ gD (subset_univ _)) hPfact S0]; exact mem_iSup_of_mem j ⟨_, rfl⟩
theorem genDTors (v : TopCech gD S0) :
    ∃ N : ℕ, ∀ a : Fin 6, ((X a : S0) ^ N) • v = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | H z =>
    induction z using induction_on with
    | h u s =>
      obtain ⟨k, hk⟩ := s.2
      have hs : s = ⟨gP ^ k, pMem gP k⟩ := Subtype.ext hk.symm; subst hs
      refine ⟨2 * k, fun a => ?_⟩
      obtain ⟨j, j₁, j₂, c₁, c₂, hj₁, hj₂, hcr⟩ := cramerSyz a
      have hpow : ∃ A B : S0, (X a * gD j) ^ (2 * k) = gD j₁ ^ k * A + gD j₂ ^ k * B := by
        rw [hcr, add_pow]
        let hi := (range (2 * k + 1)).filter (fun i => k ≤ i)
        let lo := (range (2 * k + 1)).filter (fun i => ¬ k ≤ i)
        have hsplit : range (2 * k + 1) = hi ∪ lo := by
          ext i; simp only [hi, lo, mem_union, mem_filter]; by_cases h : k ≤ i <;> simp [h]
        have hdisj : Disjoint hi lo := disjoint_left.mpr fun i h₁ h₂ => (mem_filter.mp h₂).2 (mem_filter.mp h₁).2
        rw [hsplit, sum_union hdisj]
        have h1 : ∀ i ∈ hi, ∃ q, (c₁ * gD j₁) ^ i * (c₂ * gD j₂) ^ (2 * k - i) * ((2 * k).choose i : S0) = gD j₁ ^ k * q := fun i h => by
          have hki : k ≤ i := (mem_filter.mp h).2
          refine ⟨gD j₁ ^ (i - k) * c₁ ^ i * (c₂ * gD j₂) ^ (2 * k - i) * ((2 * k).choose i : S0), ?_⟩
          rw [mul_pow, show gD j₁ ^ i = gD j₁ ^ k * gD j₁ ^ (i - k) by
            rw [← pow_add, Nat.add_sub_of_le hki]]; ring
        have h2 : ∀ i ∈ lo, ∃ q, (c₁ * gD j₁) ^ i * (c₂ * gD j₂) ^ (2 * k - i) * ((2 * k).choose i : S0) = gD j₂ ^ k * q := fun i h => by
          have hki : k ≤ 2 * k - i := by have := (mem_filter.mp h).2; omega
          refine ⟨gD j₂ ^ (2 * k - i - k) * c₂ ^ (2 * k - i) * (c₁ * gD j₁) ^ i * ((2 * k).choose i : S0), ?_⟩
          rw [mul_pow c₂, show gD j₂ ^ (2 * k - i) = gD j₂ ^ k * gD j₂ ^ (2 * k - i - k) by
            rw [← pow_add, Nat.add_sub_of_le hki]]; ring
        choose q1 hq1 using h1; choose q2 hq2 using h2
        exact ⟨hi.attach.sum fun x => q1 x.1 x.2, lo.attach.sum fun x => q2 x.1 x.2, by
          rw [mul_sum, mul_sum, ← sum_attach hi, ← sum_attach lo]; exact congrArg₂ (· + ·) (sum_congr rfl fun x _ => hq1 x.1 x.2)
            (sum_congr rfl fun x _ => hq2 x.1 x.2)⟩
      obtain ⟨A, B, hAB⟩ := hpow
      set Qj := cPrd gD (univ.erase j)
      have hPfact : gP = gD j * Qj := (mul_prod_erase univ gD (mem_univ j)).symm
      have hdvd1 : gD j₁ ∣ Qj := dvd_prod_of_mem gD (by simp [hj₁])
      have hdvd2 : gD j₂ ∣ Qj := dvd_prod_of_mem gD (by simp [hj₂])
      obtain ⟨r₁, hr₁⟩ := hdvd1; obtain ⟨r₂, hr₂⟩ := hdvd2
      have hrewrite : LocalizedModule.mk ((X a : S0) ^ (2 * k) • u) ⟨gP ^ k, pMem gP k⟩ = LocalizedModule.mk (gD j₁ ^ (3 * k) * (A * r₁ ^ (2 * k) * u))
            ⟨gP ^ (3 * k), pMem gP (3 * k)⟩ +
          LocalizedModule.mk (gD j₂ ^ (3 * k) * (B * r₂ ^ (2 * k) * u))
            ⟨gP ^ (3 * k), pMem gP (3 * k)⟩ := by
        rw [mk_add_mk]
        refine mk_eq.mpr ⟨1, ?_⟩
        simp only [smul_def, coe_mul, one_smul, smul_eq_mul]
        calc gP ^ (3 * k) * gP ^ (3 * k) * (X a ^ (2 * k) * u)
            = gP ^ (3 * k) * gP ^ k * ((X a * gD j) ^ (2 * k) * Qj ^ (2 * k) * u) := by
              rw [show 3 * k = k + 2 * k by omega, pow_add gP k (2 * k), hPfact]; ring
          _ = gP ^ (3 * k) * gP ^ k * (gD j₁ ^ k * A * (gD j₁ * r₁) ^ (2 * k) * u + gD j₂ ^ k * B * (gD j₂ * r₂) ^ (2 * k) * u) := by
              rw [hAB, add_mul, add_mul]; congr 2
              · rw [← hr₁]
              · rw [← hr₂]
          _ = _ := by
              have h3 : ∀ d : S0, d ^ k * d ^ (2 * k) = d ^ (3 * k) := fun d => by
                rw [← pow_add, show k + 2 * k = 3 * k by omega]
              simp only [mul_pow]
              have h1' : gD j₁ ^ k * A * (gD j₁ ^ (2 * k) * r₁ ^ (2 * k)) = gD j₁ ^ (3 * k) * (A * r₁ ^ (2 * k)) := by rw [← h3]; ring
              have h2' : gD j₂ ^ k * B * (gD j₂ ^ (2 * k) * r₂ ^ (2 * k)) = gD j₂ ^ (3 * k) * (B * r₂ ^ (2 * k)) := by rw [← h3]; ring
              rw [h1', h2']; ring
      rw [← mk_smul, smul'_mk]; rw [mk_eq_zero]
      have hmem : (LocalizedModule.mk (gD j₁ ^ (3 * k) * (A * r₁ ^ (2 * k) * u))
            ⟨gP ^ (3 * k), pMem gP (3 * k)⟩ +
          LocalizedModule.mk (gD j₂ ^ (3 * k) * (B * r₂ ^ (2 * k) * u))
            ⟨gP ^ (3 * k), pMem gP (3 * k)⟩ :
          LocalizedModule (powers (∏ i : Fin 3, gD i)) S0) ∈
          topCechSub gD S0 :=
        add_mem ((mk_eq_zero _).mp (mkMemGenDPow j₁ _ _))
          ((mk_eq_zero _).mp (mkMemGenDPow j₂ _ _))
      exact hrewrite.symm ▸ hmem
def e0Top : TopCech gD S0 := Submodule.Quotient.mk (LocalizedModule.mk 1 ⟨gP ^ 1, pMem gP 1⟩)
theorem X_e0 (a : Fin 6) : (X a : S0) • e0Top = 0 := by
 obtain ⟨j, j₁, j₂, c₁, c₂, hj₁, hj₂, hcr⟩ := cramerSyz a
 set Qj := cPrd gD (univ.erase j)
 have hPfact : gP = gD j * Qj := (mul_prod_erase univ gD (mem_univ j)).symm
 obtain ⟨r₁, hr₁⟩ := (dvd_prod_of_mem gD (by simp [hj₁]) : gD j₁ ∣ Qj)
 obtain ⟨r₂, hr₂⟩ := (dvd_prod_of_mem gD (by simp [hj₂]) : gD j₂ ∣ Qj)
 have heq : LocalizedModule.mk ((X a : S0) • (1 : S0)) ⟨gP ^ 1, pMem gP 1⟩ = LocalizedModule.mk (gD j₁ ^ 2 * (c₁ * r₁)) ⟨gP ^ 2, pMem gP 2⟩ +
   LocalizedModule.mk (gD j₂ ^ 2 * (c₂ * r₂)) ⟨gP ^ 2, pMem gP 2⟩ := by
  rw [mk_add_mk]; refine mk_eq.mpr ⟨1, ?_⟩
  simp only [smul_def, coe_mul, one_smul, smul_eq_mul, mul_one, pow_one]
  calc
   gP ^ 2 * gP ^ 2 * (X a : S0)
    = gP ^ 2 * gP * (((X a : S0) * gD j) * Qj) := by
     conv_lhs => arg 1; arg 2; rw [sq gP]; arg 2; rw [hPfact]
     ring
   _ = gP ^ 2 * gP * (c₁ * gD j₁ * (gD j₁ * r₁) + c₂ * gD j₂ * (gD j₂ * r₂)) := by
     rw [hcr, add_mul]; congr 2
     · exact congrArg (c₁ * gD j₁ * ·) hr₁
     · exact congrArg (c₂ * gD j₂ * ·) hr₂
   _ = _ := by ring
 dsimp only [e0Top]; rw [← mk_smul, smul'_mk]; rw [mk_eq_zero]
 have hmem : (LocalizedModule.mk (gD j₁ ^ 2 * (c₁ * r₁)) ⟨gP ^ 2, pMem gP 2⟩ + LocalizedModule.mk (gD j₂ ^ 2 * (c₂ * r₂)) ⟨gP ^ 2, pMem gP 2⟩ :
   LocalizedModule (powers (∏ i : Fin 3, gD i)) S0) ∈
   topCechSub gD S0 :=
  add_mem ((mk_eq_zero _).mp (mkMemGenDPow j₁ _ _))
   ((mk_eq_zero _).mp (mkMemGenDPow j₂ _ _))
 exact heq.symm ▸ hmem
theorem topCechElim {z : LocalizedModule (powers gP) S0}
  (hz : z ∈ topCechSub gD S0) :
  ∃ (t : ℕ) (C : Fin 3 → S0), z = LocalizedModule.mk (∑ j : Fin 3, gD j ^ t * C j) ⟨gP ^ t, pMem gP t⟩ := by
 refine iSup_induction _
  (motive := fun z => ∃ (t : ℕ) (C : Fin 3 → S0), z = LocalizedModule.mk (∑ j : Fin 3, gD j ^ t * C j) ⟨gP ^ t, pMem gP t⟩) hz
  ?_ ⟨0, 0, by simp only [Pi.zero_apply, mul_zero, sum_const_zero]; exact (zero_mk _).symm⟩ ?_
 · rintro j₀ _ ⟨y, rfl⟩
   induction y using induction_on with
   | h v s =>
    obtain ⟨k, hk⟩ := s.2
    have hs : s = ⟨(∏ i ∈ univ.erase j₀, gD i) ^ k, pMem _ k⟩ := Subtype.ext hk.symm
    subst hs
    have hPfact : (∏ i : Fin 3, gD i) = (∏ i ∈ univ.erase j₀, gD i) * gD j₀ := by
     simpa [mul_comm] using
      (mul_prod_erase univ gD (mem_univ j₀)).symm
    refine ⟨k, fun j => if j = j₀ then v else 0, ?_⟩
    rw [lResM (prod_dvd_prod_of_subset (univ.erase j₀) univ gD
     (subset_univ _)) hPfact S0 v k]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, smul_eq_mul]; rfl
 · rintro _ _ ⟨t₁, C₁, rfl⟩ ⟨t₂, C₂, rfl⟩
   have hPdiv : ∀ j : Fin 3, ∃ Rj : S0, gP = gD j * Rj := fun j =>
    ⟨cPrd gD (univ.erase j), (mul_prod_erase univ gD (mem_univ j)).symm⟩
   choose Rj hRj using hPdiv
   refine ⟨t₁ + t₂, fun j => Rj j ^ t₂ * C₁ j + Rj j ^ t₁ * C₂ j, ?_⟩
   rw [mk_add_mk]; refine mk_eq.mpr ⟨1, ?_⟩
   simp only [smul_def, coe_mul, one_smul, smul_eq_mul]; rw [mul_sum, mul_sum, ← sum_add_distrib, pow_add gP t₁ t₂]
   calc
    gP ^ t₁ * gP ^ t₂ * ∑ x : Fin 3, (gP ^ t₂ * (gD x ^ t₁ * C₁ x) + gP ^ t₁ * (gD x ^ t₂ * C₂ x))
     = gP ^ t₁ * gP ^ t₂ * ∑ x : Fin 3, gD x ^ (t₁ + t₂) * (Rj x ^ t₂ * C₁ x + Rj x ^ t₁ * C₂ x) := by
      congr 1; refine sum_congr rfl fun j _ => ?_
      have h1 : gP ^ t₂ = gD j ^ t₂ * Rj j ^ t₂ := by rw [hRj j, mul_pow]
      have h2 : gP ^ t₁ = gD j ^ t₁ * Rj j ^ t₁ := by rw [hRj j, mul_pow]
      rw [h1, h2, pow_add]; ring
theorem topCechClr (u : S0) (k : ℕ)
  (hz : LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩ ∈ topCechSub gD S0) :
  ∃ (m : ℕ) (B : Fin 3 → S0), gP ^ m * u = ∑ j : Fin 3, gD j ^ (k + m) * B j := by
 obtain ⟨t, C, ht⟩ := topCechElim hz
 obtain ⟨⟨_, r, rfl⟩, hr⟩ := mk_eq.mp ht
 simp only [smul_def, smul_eq_mul] at hr
 have hPdiv : ∀ j : Fin 3, ∃ Rj : S0, gP = gD j * Rj := fun j =>
  ⟨cPrd gD (univ.erase j), (mul_prod_erase univ gD (mem_univ j)).symm⟩
 choose Rj hRj using hPdiv
 refine ⟨r + t, fun j => Rj j ^ (r + k) * C j, ?_⟩
 calc
  gP ^ (r + t) * u = gP ^ r * (gP ^ t * u) := by rw [pow_add, mul_assoc]
  _ = gP ^ (r + k) * ∑ j : Fin 3, gD j ^ t * C j := by rw [hr, pow_add, mul_assoc]
  _ = _ := by
    rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
    have h1 : gP ^ (r + k) = gD j ^ (r + k) * Rj j ^ (r + k) := by rw [hRj j, mul_pow]
    rw [h1, show k + (r + t) = (r + k) + t by omega, pow_add]; ring
theorem homCompMul {d n : ℕ} {f : S0} (hf : f.IsHomogeneous d) (g : S0)
  (hdn : d ≤ n) :
  homogeneousComponent n (f * g) = f * homogeneousComponent (n - d) g := by
 have hgs := g.as_sum
 conv_lhs => rw [hgs, mul_sum, map_sum]
 conv_rhs => rw [hgs, map_sum, mul_sum]
 refine sum_congr rfl fun α _ => ?_
 by_cases hα : coeff α g = 0
 · simp [hα]
 · have hmh := isHom_mon α (coeff α g)
   rw [homCompEq (hf.mul hmh), homCompEq hmh]
   by_cases he : d + weight 1 α = n
   · rw [if_pos he, if_pos (by omega)]
   · rw [if_neg he, if_neg (by omega), mul_zero]
theorem e0Ne0 : e0Top ≠ 0 := by
 intro h0
 obtain ⟨m, B, hm⟩ := topCechClr 1 1 ((mk_eq_zero _).mp h0)
 rw [mul_one] at hm
 have hhom := congrArg (homogeneousComponent (6 * m)) hm
 rw [homCompEq (genPHom.pow m), if_pos rfl, map_sum] at hhom
 cases m with
 | zero =>
  rw [sum_eq_zero fun j _ => by
   rw [add_zero, pow_one, (B j).as_sum, mul_sum, map_sum]
   refine sum_eq_zero fun α _ => ?_
   by_cases hc : coeff α (B j) = 0
   · simp [hc]
   · rw [homCompEq ((genDHom j).mul (isHom_mon α _)), if_neg (by omega)]] at hhom
  exact (one_ne_zero (α := S0)) (by simpa using hhom)
 | succ m' =>
  set m := m' + 1
  have hle : 2 * (1 + m) ≤ 6 * m := by omega
  have hrey := congrArg (reyOp (6 * m)) hhom
  have hPm_C : sC (gP ^ m) = 0 := by
   have hEp : ∀ n : ℕ, sE (gP ^ n) = 0 := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, sE.leibniz, ih, slGenP0.1]; simp
   have hHp : ∀ n : ℕ, sH (gP ^ n) = 0 := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, sH.leibniz, ih, slGenP0.2.2]; simp
   have hE : sE (gP ^ m) = 0 := hEp m
   have hH : sH (gP ^ m) = 0 := hHp m
   simp [slCA, hE, hH]
  have hrey_Dpow : ∀ (j : Fin 3) (n : ℕ) (p : S0), reyOp (6 * m) (gD j ^ n * p) = gD j ^ n * reyOp (6 * m) p := fun j n p => by
   induction n with
   | zero => simp [one_smul]
   | succ n ihn => rw [pow_succ', mul_assoc, (reyProps (6 * m)).2.2.2.1, ihn, mul_assoc]
  rw [(reyProps (6 * m)).2.2.2.2 hPm_C, map_sum] at hrey
  have hBj : ∀ j : Fin 3, ∃ Pj : MvP (Fin 3) ℚ, reyOp (6 * m) (homogeneousComponent (6 * m) (gD j ^ (1 + m) * B j)) = aeval gD (X j ^ (1 + m) * Pj) := fun j => by
   have hinv := reyInv (6 * m - 2 * (1 + m))
    (homogeneousComponent_isHomogeneous (6 * m - 2 * (1 + m)) (B j))
   have hcj_hom : (homogeneousComponent (6 * m - 2 * (1 + m)) (B j)).IsHomogeneous
     (6 * m - 2 * (1 + m)) := homogeneousComponent_isHomogeneous _ _
   set cj := homogeneousComponent (6 * m - 2 * (1 + m)) (B j)
   have hrcj_inv : sE (reyOp (6 * m) cj) = 0 ∧ sF (reyOp (6 * m) cj) = 0 ∧ sH (reyOp (6 * m) cj) = 0 := by
    have htot := reyInv (6 * m) (show (gD j ^ (1 + m) * cj).IsHomogeneous (6 * m) by
     simpa [Nat.add_sub_of_le hle] using ((genDHom j).pow (1 + m)).mul hcj_hom)
    rw [hrey_Dpow] at htot
    have hDne : gD j ^ (1 + m) ≠ 0 := pow_ne_zero _ fun h0 =>
     gPNe0 (by change ∏ i : Fin 3, gD i = 0; rw [← mul_prod_erase univ gD (mem_univ j), h0, zero_mul])
    have hcancel : ∀ d : Derivation ℚ S0 S0, d (gD j) = 0 → d (gD j ^ (1 + m) * reyOp (6 * m) cj) = 0 → d (reyOp (6 * m) cj) = 0 := by
     intro d hd h0'
     have hdp : ∀ n : ℕ, d (gD j ^ n) = 0 := fun n => by
      induction n with | zero => simp [one_smul] | succ n ih => rw [pow_succ, d.leibniz, ih, hd]; simp
     rw [d.leibniz, hdp, smul_zero, add_zero, smul_eq_mul] at h0'; exact (mul_eq_zero.mp h0').resolve_left hDne
    exact ⟨hcancel sE (slGD0 j).1 htot.2.1, hcancel sF (slGD0 j).2.1 htot.2.2.1, hcancel sH (slGD0 j).2.2 htot.2.2.2⟩
   obtain ⟨Pj, hPj⟩ := slInvGenD hrcj_inv.1 hrcj_inv.2.1 hrcj_inv.2.2
   refine ⟨Pj, ?_⟩
   rw [homCompMul ((genDHom j).pow (1 + m)) (B j) hle, hrey_Dpow, ← hPj]; simp [map_mul, map_pow]
  choose Pj hPj using hBj
  have haev : aeval gD
    (((X 0 * X 1 * X 2 : MvP (Fin 3) ℚ)) ^ m) =
    aeval gD (∑ j : Fin 3, X j ^ (1 + m) * Pj j) := by
   rw [map_sum]
   calc
    _ = gP ^ m := by simp [gPEq, map_pow, map_mul]
    _ = _ := by rw [hrey]; exact sum_congr rfl fun j _ => hPj j
  have hpoly := aevalGenDInj haev
  let μ : Fin 3 →₀ ℕ := single 0 m + single 1 m + single 2 m
  have hc := congrArg (coeff μ) hpoly
  have hLHS : coeff μ
    ((X 0 * X 1 * X 2 :
     MvP (Fin 3) ℚ) ^ m) = 1 := by
   simp only [mul_pow, X_pow_eq_monomial, monomial_mul, one_mul, coeff_monomial, μ, if_pos rfl, if_true]
  have hRHS : coeff μ (∑ j : Fin 3, X j ^ (1 + m) * Pj j) = 0 := by
   rw [coeff_sum]; refine sum_eq_zero fun j _ => ?_
   rw [X_pow_eq_monomial, coeff_monomial_mul', if_neg]; intro hle'
   have := hle' j
   fin_cases j <;> simp [μ, single_apply] at this <;> omega
  rw [hLHS, hRHS] at hc; exact one_ne_zero hc
theorem genDSocHom (v : TopCech gD S0)
  (hv : ∀ a : Fin 6, (X a : S0) • v = 0) :
  ∃ (k : ℕ) (u₀ : S0), u₀.IsHomogeneous (6 * k) ∧ v = Submodule.Quotient.mk (p := topCechSub gD S0)
    (LocalizedModule.mk u₀ ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) := by
 let eulerTop : Module.End ℚ (TopCech gD S0) :=
  { toFun := fun w => ∑ a : Fin 6, (X a : S0) • dTop a w
    map_add' := fun w₁ w₂ => by simp [map_add, smul_add, sum_add_distrib]
    map_smul' := fun c w => by
     simp only [map_smul, RingHom.id_apply, smul_sum]
     refine sum_congr rfl fun a _ => ?_
     rw [← IsScalarTower.algebraMap_smul S0 c (dTop a w), ← IsScalarTower.algebraMap_smul S0 c ((X a : S0) • dTop a w), smul_comm] }
 have heuler_v : eulerTop v = (-6 : ℚ) • v := by
  change ∑ a : Fin 6, (X a : S0) • dTop a v = _
  simp only [dTopX, if_pos rfl, hv, map_zero, zero_sub, sum_const, card_univ, Fintype.card_fin]
  have hite : (if True then v else 0) = v := if_pos trivial
  rw [hite, ← Nat.cast_smul_eq_nsmul ℚ 6 (-v), smul_neg, ← neg_smul]; congr 1
 have heuler_hom : ∀ (d k : ℕ) (u : S0), u.IsHomogeneous d → eulerTop (Submodule.Quotient.mk (p := topCechSub gD S0)
    (LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩)) =
    ((d : ℚ) - 6 * (k : ℚ)) •
     Submodule.Quotient.mk (p := topCechSub gD S0)
      (LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩) := by
  intro d k u hu
  have heuler_poly : ∀ (n : ℕ) (p : S0), p.IsHomogeneous n → ∑ a : Fin 6, X a * pderiv a p = (n : ℚ) • p := fun n p hp => by
   have hps := p.as_sum
   conv_lhs => rw [hps]
   conv_rhs => rw [hps]
   simp only [map_sum, mul_sum, smul_sum]; rw [sum_comm]
   refine sum_congr rfl fun α hα => ?_
   have hdeg : ∑ a : Fin 6, α a = n := by
    simpa [weight_apply, sum_fintype] using hp (mem_support_iff.mp hα)
   have hterm : ∀ a : Fin 6, X a * pderiv a (monomial α (coeff α p)) = (α a : ℚ) • monomial α (coeff α p) := fun a => by
    by_cases ha : α a = 0
    · simp [pderiv_monomial, ha]
    · rw [X, pderiv_monomial, monomial_mul, one_mul, add_comm, sub_add_single_one_cancel ha, smul_monomial, smul_eq_mul, mul_comm]
   simp only [hterm, ← sum_smul, ← hdeg, Nat.cast_sum]
  change ∑ a : Fin 6, Submodule.Quotient.mk
   ((X a : S0) • dLoc a (LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩)) = _
  simp only [dLoc_mk, smul'_mk, smul_eq_mul]
  have hsum_q : ∀ f : Fin 6 → S0, ∑ a : Fin 6, Submodule.Quotient.mk (p := topCechSub gD S0)
     (LocalizedModule.mk (f a) ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) =
    Submodule.Quotient.mk (p := topCechSub gD S0)
     (LocalizedModule.mk (∑ a : Fin 6, f a) ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) := fun f => by
   suffices ∀ S : Finset (Fin 6), ∑ a ∈ S, Submodule.Quotient.mk (p := topCechSub gD S0)
      (LocalizedModule.mk (f a) ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) =
     Submodule.Quotient.mk (p := topCechSub gD S0)
      (LocalizedModule.mk (∑ a ∈ S, f a) ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) from
    this univ
   intro S; induction S using cons_induction with
   | empty => simp only [sum_empty, zero_mk]; rfl
   | cons a s _ ih =>
    rw [sum_cons, sum_cons, ih, ← mk_add, mk_add_mk]; congr 1; exact mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul]; ring⟩
  refine (hsum_q _).trans ?_
  have hnum : ∑ a : Fin 6, X a * (gP * pderiv a u - (k : ℚ) • (pderiv a gP * u)) = gP * (((d : ℚ) - 6 * (k : ℚ)) • u) := by
   have h1 : ∑ a : Fin 6, X a * (gP * pderiv a u -
     (k : ℚ) • (pderiv a gP * u)) =
     gP * (∑ a : Fin 6, X a * pderiv a u) -
      (k : ℚ) • ((∑ a : Fin 6, X a * pderiv a gP) * u) := by
    simp only [mul_sub, sum_sub_distrib, mul_sum, sum_mul, smul_sum, Algebra.smul_def, algebraMap_eq]; exact congrArg₂ Sub.sub (sum_congr rfl fun a _ => by ring)
     (sum_congr rfl fun a _ => by ring)
   rw [h1, heuler_poly d u hu, heuler_poly 6 gP genPHom]
   simp only [Algebra.smul_def, algebraMap_eq, map_sub, map_mul,
    map_natCast, map_ofNat]; ring
  rw [hnum]
  have hsmr : ((d : ℚ) - 6 * (k : ℚ)) •
    Submodule.Quotient.mk (p := topCechSub gD S0)
     (LocalizedModule.mk u ⟨gP ^ k, pMem gP k⟩) =
    Submodule.Quotient.mk (p := topCechSub gD S0)
     (LocalizedModule.mk (((d : ℚ) - 6 * (k : ℚ)) • u) ⟨gP ^ k, pMem gP k⟩) := by
   rw [← IsScalarTower.algebraMap_smul S0 ((d : ℚ) - 6 * (k : ℚ)) (Submodule.Quotient.mk _), ← mk_smul, smul'_mk, IsScalarTower.algebraMap_smul]
  rw [hsmr]; refine congrArg (Submodule.Quotient.mk (p := topCechSub gD S0))
   (mk_eq.mpr ⟨1, ?_⟩)
  simp only [smul_def, one_smul, smul_eq_mul, pow_succ]; ring
 obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
 obtain ⟨k, u, rfl⟩ : ∃ (k : ℕ) (u : S0), z = LocalizedModule.mk u ⟨gP ^ (k + 1), pMem gP (k + 1)⟩ := by
  induction z using induction_on with
  | h u₀ s =>
   obtain ⟨k, hk⟩ := s.2
   refine ⟨k, gP * u₀, mk_eq.mpr ⟨1, ?_⟩⟩
   have hgp : (∏ j : Fin 3, gD j) = gP := rfl
   change (1 : S0) * (gP ^ (k + 1) * u₀) = 1 * (s.1 * (gP * u₀))
   rw [← hk, hgp, pow_succ]; ring
 let vd (d : ℕ) : TopCech gD S0 := Submodule.Quotient.mk (LocalizedModule.mk (homogeneousComponent d u)
   ⟨gP ^ (k + 1), pMem gP (k + 1)⟩)
 have hsum_v : Submodule.Quotient.mk (p := topCechSub gD S0)
   (LocalizedModule.mk u ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) =
   ∑ d ∈ range (u.totalDegree + 1), vd d := by
  have hu_sum : u = ∑ d ∈ range (u.totalDegree + 1), homogeneousComponent d u := (sum_homogeneousComponent u).symm
  conv_lhs => rw [hu_sum]
  dsimp only [vd]
  induction (range (u.totalDegree + 1)) using cons_induction with
  | empty => simp only [sum_empty, zero_mk]; rfl
  | cons d s _ ih =>
   rw [sum_cons, sum_cons, ← ih, ← mk_add, mk_add_mk]
   congr 1; exact mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul]; ring⟩
 have hvd_eq : Submodule.Quotient.mk (p := topCechSub gD S0)
   (LocalizedModule.mk u ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) = vd (6 * k) := by
  have he0 : eulerTop (∑ d ∈ range (u.totalDegree + 1), vd d) + (6 : ℚ) • (∑ d ∈ range (u.totalDegree + 1), vd d) = 0 := by
   rw [← hsum_v]
   have hev : eulerTop (Submodule.Quotient.mk (p := topCechSub gD S0)
     (LocalizedModule.mk u ⟨gP ^ (k + 1), pMem gP (k + 1)⟩)) =
     (-6 : ℚ) • Submodule.Quotient.mk (p := topCechSub gD S0)
      (LocalizedModule.mk u ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) := heuler_v
   rw [hev, ← add_smul]; norm_num
  rw [map_sum, smul_sum, ← sum_add_distrib] at he0
  have hvd_zero : ∀ d : ℕ, d ≠ 6 * k → vd d = 0 := fun d hne => by
   have hprojD_ex : ∃ projD : LocalizedModule (powers gP) S0 →ₗ[ℚ]
     LocalizedModule (powers gP) S0,
     ∀ (m : ℕ) (a : S0), k + 1 ≤ m → projD (LocalizedModule.mk a ⟨gP ^ m, pMem gP m⟩) = LocalizedModule.mk (homogeneousComponent (d + 6 * (m - (k + 1))) a)
        ⟨gP ^ m, pMem gP m⟩ := by
    refine ⟨
    { toFun := fun w => liftOn w
       (fun p =>
        let m := p.2.2.choose
        if k + 1 ≤ m then
         LocalizedModule.mk (homogeneousComponent (d + 6 * (m - (k + 1))) p.1)
          ⟨gP ^ m, pMem gP m⟩
        else
         LocalizedModule.mk
          (homogeneousComponent d (gP ^ (k + 1 - m) * p.1))
          ⟨gP ^ (k + 1), pMem gP (k + 1)⟩)
       (fun p₁ p₂ heq => by
        obtain ⟨⟨_, r, rfl⟩, hr⟩ := heq
        set m₁ := p₁.2.2.choose; set m₂ := p₂.2.2.choose
        have hm₁ : gP ^ m₁ = p₁.2.1 := p₁.2.2.choose_spec
        have hm₂ : gP ^ m₂ = p₂.2.1 := p₂.2.2.choose_spec
        have hr' : gP ^ (r + m₂) * p₁.1 = gP ^ (r + m₁) * p₂.1 := by
         simpa [smul_def, smul_eq_mul, ← mul_assoc, ← pow_add, ← hm₁, ← hm₂] using hr
        have hlift : ∀ (m : ℕ) (a : S0), m ≤ m₁ + m₂ → (if k + 1 ≤ m then
           LocalizedModule.mk (homogeneousComponent (d + 6 * (m - (k + 1))) a)
            ⟨gP ^ m, pMem gP m⟩
          else
           LocalizedModule.mk (homogeneousComponent d (gP ^ (k + 1 - m) * a))
            ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) =
          LocalizedModule.mk
           (homogeneousComponent (d + 6 * (r + m₁ + m₂))
            (gP ^ (r + m₁ + m₂ + (k + 1) - m) * a))
           ⟨gP ^ (r + m₁ + m₂ + (k + 1)), pMem _ _⟩ := fun m a (hml : m ≤ m₁ + m₂) => by
         split_ifs with hkm
         · refine mk_eq.mpr ⟨1, ?_⟩
           simp only [smul_def, one_smul, smul_eq_mul]
           have : m ≤ r + m₁ + m₂ + (k + 1) := by omega
           rw [homCompMul (genPHom.pow _) a (by omega),
            show d + 6 * (r + m₁ + m₂) - 6 * (r + m₁ + m₂ + (k + 1) - m) = d + 6 * (m - (k + 1)) by omega,
            ← mul_assoc, ← pow_add, show m + (r + m₁ + m₂ + (k + 1) - m) = r + m₁ + m₂ + (k + 1) by omega]
         · refine mk_eq.mpr ⟨1, ?_⟩
           simp only [smul_def, one_smul, smul_eq_mul]
           rw [show r + m₁ + m₂ + (k + 1) - m = (r + m₁ + m₂) + (k + 1 - m) by omega, pow_add gP (r + m₁ + m₂) (k + 1 - m), mul_assoc,
            homCompMul (show (gP ^ (r + m₁ + m₂)).IsHomogeneous (6 * (r + m₁ + m₂))
             from genPHom.pow _) _ (Nat.le_add_left _ d),
            Nat.add_sub_cancel_right, ← mul_assoc, ← pow_add,
            show k + 1 + (r + m₁ + m₂) = r + m₁ + m₂ + (k + 1) by omega]
        have he1 : m₁ ≤ m₁ + m₂ := Nat.le_add_right _ _
        have he2 : m₂ ≤ m₁ + m₂ := Nat.le_add_left _ _
        rw [hlift m₁ p₁.1 he1, hlift m₂ p₂.1 he2]; congr 2
        rw [show r + m₁ + m₂ + (k + 1) - m₁ = (k + 1) + (r + m₂) by omega,
         show r + m₁ + m₂ + (k + 1) - m₂ = (k + 1) + (r + m₁) by omega,
         pow_add gP (k + 1) (r + m₂), pow_add gP (k + 1) (r + m₁), mul_assoc, mul_assoc, hr'])
      map_add' := fun x y => by
       induction x using induction_on with
       | h a₁ s₁ =>
        induction y using induction_on with
        | h a₂ s₂ =>
         obtain ⟨m₁, hm₁⟩ := s₁.2; obtain ⟨m₂, hm₂⟩ := s₂.2
         have hx : LocalizedModule.mk a₁ s₁ = LocalizedModule.mk (gP ^ (k + 1) * a₁) ⟨gP ^ (m₁ + (k + 1)), pMem _ _⟩ := mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul, ← hm₁, pow_add]; ring⟩
         have hy : LocalizedModule.mk a₂ s₂ = LocalizedModule.mk (gP ^ (k + 1) * a₂) ⟨gP ^ (m₂ + (k + 1)), pMem _ _⟩ := mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul, ← hm₂, pow_add]; ring⟩
         rw [hx, hy]
         have hmul : (⟨gP ^ (m₁ + (k + 1)), pMem _ _⟩ * ⟨gP ^ (m₂ + (k + 1)), pMem _ _⟩ : powers gP) = ⟨gP ^ (m₁ + (k + 1) + (m₂ + (k + 1))), pMem _ _⟩ := Subtype.ext (pow_add _ _ _).symm
         rw [mk_add_mk, hmul]
         simp only [liftOn_mk, genPPowInj (pMem gP _).choose_spec, if_pos (Nat.le_add_left (k + 1) m₁), if_pos (Nat.le_add_left (k + 1) m₂),
          if_pos (show k + 1 ≤ m₁ + (k + 1) + (m₂ + (k + 1)) by omega),
          smul_def, smul_eq_mul, map_add,
          homCompMul (show (gP ^ (m₂ + (k + 1))).IsHomogeneous (6 * (m₂ + (k + 1)))
           from genPHom.pow _) _
           (show 6 * (m₂ + (k + 1)) ≤ d + 6 * (m₁ + (k + 1) + (m₂ + (k + 1)) - (k + 1)) by omega),
          homCompMul (show (gP ^ (m₁ + (k + 1))).IsHomogeneous (6 * (m₁ + (k + 1)))
           from genPHom.pow _) _
           (show 6 * (m₁ + (k + 1)) ≤ d + 6 * (m₁ + (k + 1) + (m₂ + (k + 1)) - (k + 1)) by omega),
          show d + 6 * (m₁ + (k + 1) + (m₂ + (k + 1)) - (k + 1)) - 6 * (m₂ + (k + 1)) = d + 6 * (m₁ + (k + 1) - (k + 1)) by omega,
          show d + 6 * (m₁ + (k + 1) + (m₂ + (k + 1)) - (k + 1)) - 6 * (m₁ + (k + 1)) = d + 6 * (m₂ + (k + 1) - (k + 1)) by omega,
          mk_add_mk, hmul]
      map_smul' := fun c x => by
       induction x using induction_on with
       | h a s =>
        have hsm : ∀ (w : S0) (t : powers gP), c • LocalizedModule.mk w t = LocalizedModule.mk (c • w) t := fun w t => by
         rw [← IsScalarTower.algebraMap_smul S0 c, smul'_mk, IsScalarTower.algebraMap_smul]
        rw [hsm, RingHom.id_apply]; simp only [liftOn_mk, mul_smul_comm, map_smul]
        split_ifs <;> rw [hsm] }
    , fun m a hkm => by
      change (if k + 1 ≤ (pMem gP m).choose then _ else _) = _
      simp only [genPPowInj (pMem gP m).choose_spec, if_pos hkm]⟩
   obtain ⟨projD, hprojD_mk⟩ := hprojD_ex
   have hprojD_sub : ∀ w ∈ topCechSub gD S0, projD w ∈ topCechSub gD S0 := by
    intro w hw; obtain ⟨t, C, rfl⟩ := topCechElim hw
    have hrw : LocalizedModule.mk (∑ j : Fin 3, gD j ^ t * C j) ⟨gP ^ t, pMem gP t⟩ = LocalizedModule.mk (gP ^ (k + 1) * ∑ j : Fin 3, gD j ^ t * C j)
       ⟨gP ^ (t + (k + 1)), pMem _ _⟩ :=
     mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul, pow_add]; ring⟩
    rw [hrw]; rw [hprojD_mk (t + (k + 1)) _ (Nat.le_add_left _ _)]; simp only [Nat.add_sub_cancel, mul_sum, map_sum]
    have hPdiv : ∀ j : Fin 3, ∃ Rj : S0, gP = gD j * Rj := fun j =>
     ⟨cPrd gD (univ.erase j), (mul_prod_erase univ gD (mem_univ j)).symm⟩
    choose Rj hRj using hPdiv
    have hsum_mk : ∀ (S : Finset (Fin 3)) (f : Fin 3 → S0), LocalizedModule.mk (∑ j ∈ S, f j) ⟨gP ^ (t + (k + 1)), pMem _ _⟩ =
       ∑ j ∈ S, LocalizedModule.mk (f j) ⟨gP ^ (t + (k + 1)), pMem _ _⟩ := fun S f => by
     induction S using cons_induction with
     | empty => simp only [sum_empty, zero_mk]
     | cons j s _ ih =>
      rw [sum_cons, sum_cons, ← ih, mk_add_mk]; exact mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul]; ring⟩
    rw [hsum_mk]; refine Submodule.sum_mem _ fun j _ => ?_
    have hfj : gP ^ (k + 1) * (gD j ^ t * C j) = gD j ^ (t + (k + 1)) * (Rj j ^ (k + 1) * C j) := by
     rw [hRj j, mul_pow, pow_add]; ring
    rw [hfj]
    by_cases hle : 2 * (t + (k + 1)) ≤ d + 6 * t
    · rw [homCompMul ((genDHom j).pow _) _ hle]
      exact (mk_eq_zero _).mp (mkMemGenDPow j _ _)
    ·
     have h0 : homogeneousComponent (d + 6 * t)
       (gD j ^ (t + (k + 1)) * (Rj j ^ (k + 1) * C j)) = 0 := by
      set q := Rj j ^ (k + 1) * C j
      rw [q.as_sum, mul_sum, map_sum]; refine sum_eq_zero fun α _ => ?_
      by_cases ha : coeff α q = 0
      · simp [ha]
      · rw [homCompEq (((genDHom j).pow _).mul (isHom_mon α _)), if_neg (by omega)]
     rw [h0, zero_mk]; exact Submodule.zero_mem _
   let pTop : Module.End ℚ (TopCech gD S0) := mapQ ((topCechSub gD S0).restrictScalars ℚ)
     ((topCechSub gD S0).restrictScalars ℚ) projD hprojD_sub
   have hp_vd : ∀ n : ℕ, pTop (vd n) = if n = d then vd d else 0 := fun n => by
    refine (congrArg (Submodule.Quotient.mk (p := topCechSub gD S0))
     (hprojD_mk (k + 1) (homogeneousComponent n u) le_rfl)).trans ?_
    simp only [tsub_self, mul_zero, add_zero, homCompEq (homogeneousComponent_isHomogeneous n u)]
    by_cases hn : n = d
    · rw [if_pos hn, if_pos hn, hn]; rfl
    · rw [if_neg hn, if_neg hn, zero_mk]; rfl
   by_cases hmem : d ∈ range (u.totalDegree + 1)
   · have hp0 := congrArg pTop he0
     rw [map_zero, map_sum] at hp0
     have hterm : ∀ n ∈ range (u.totalDegree + 1), pTop (eulerTop (vd n) + (6 : ℚ) • vd n) =
        if n = d then ((d : ℚ) - 6 * (k : ℚ)) • vd d else 0 := fun n _ => by
      rw [heuler_hom n (k + 1) _ (homogeneousComponent_isHomogeneous n u), ← add_smul, map_smul, hp_vd n]
      split_ifs with hn
      · subst hn; congr 1; push_cast; ring
      · rw [smul_zero]
     rw [sum_congr rfl hterm, sum_ite_eq' _ _ (fun _ => _), if_pos hmem] at hp0
     have hcoef : (d : ℚ) - 6 * (k : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
     exact (smul_eq_zero.mp hp0).resolve_left hcoef
   · simp only [mem_range, not_lt] at hmem
     have h0 : homogeneousComponent d u = 0 := homogeneousComponent_eq_zero d u (by omega)
     simp only [vd, h0, zero_mk]; rfl
  rw [hsum_v]
  by_cases hmem : 6 * k ∈ range (u.totalDegree + 1)
  · exact sum_eq_single (6 * k) (fun d _ hd => hvd_zero d hd) (fun h => absurd hmem h)
  · rw [sum_eq_zero fun d hd => hvd_zero d (fun h => hmem (h ▸ hd))]
    simp only [mem_range, not_lt] at hmem
    have h0 : homogeneousComponent (6 * k) u = 0 := homogeneousComponent_eq_zero _ u (by omega)
    symm; simp only [vd, h0, zero_mk]; rfl
 exact ⟨k, homogeneousComponent (6 * k) u, homogeneousComponent_isHomogeneous _ u, hvd_eq⟩
theorem derTopMk (k : ℕ) (d : Derivation ℚ S0 S0) {n : ℕ}
  (f : Fin n → S0 × Fin 6)
  (hd : ∀ p, d p = ∑ i : Fin n, (f i).1 * pderiv (f i).2 p)
  (hdP : d gP = 0) (w : S0) :
  (∑ i : Fin n, (f i).1 • dTop (f i).2
   (Submodule.Quotient.mk (LocalizedModule.mk w ⟨gP ^ (k + 1), pMem gP (k + 1)⟩))) =
   Submodule.Quotient.mk (p := topCechSub gD S0)
    (LocalizedModule.mk (d w) ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) := by
  change ∑ i : Fin n, Submodule.Quotient.mk (p := topCechSub gD S0)
   ((f i).1 • dLoc (f i).2 (LocalizedModule.mk w ⟨gP ^ (k + 1), pMem gP (k + 1)⟩)) = _
  simp only [dLoc_mk, smul'_mk, smul_eq_mul]
  have hsum_q : ∀ (S : Finset (Fin n)) (g : Fin n → S0), ∑ i ∈ S, Submodule.Quotient.mk (p := topCechSub gD S0)
     (LocalizedModule.mk (g i) ⟨gP ^ (k + 1 + 1), pMem gP (k + 1 + 1)⟩) =
    Submodule.Quotient.mk (p := topCechSub gD S0)
     (LocalizedModule.mk (∑ i ∈ S, g i) ⟨gP ^ (k + 1 + 1), pMem gP (k + 1 + 1)⟩) := fun S g => by
   induction S using cons_induction with
   | empty => simp only [sum_empty, zero_mk]; rfl
   | cons i s _ ih =>
    rw [sum_cons, sum_cons, ih, ← mk_add, mk_add_mk]; congr 1; exact mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul]; ring⟩
  refine (hsum_q univ _).trans ?_
  have hnum : ∑ i : Fin n, (f i).1 * (gP * pderiv (f i).2 w -
     ((k + 1 : ℕ) : ℚ) • (pderiv (f i).2 gP * w)) = gP * d w := by
   calc
    _ = gP * (∑ i : Fin n, (f i).1 * pderiv (f i).2 w) -
      ((k + 1 : ℕ) : ℚ) • ((∑ i : Fin n, (f i).1 * pderiv (f i).2 gP) * w) := by
      simp only [mul_sub, sum_sub_distrib, mul_sum, sum_mul, smul_sum, Algebra.smul_def, algebraMap_eq]
      congr 1 <;> (refine sum_congr rfl fun _ _ => by ring)
    _ = gP * d w := by rw [← hd w, ← hd gP, hdP, zero_mul, smul_zero, sub_zero]
  rw [hnum]; refine congrArg (Submodule.Quotient.mk (p := topCechSub gD S0))
   (mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul, pow_succ]; ring⟩)
theorem genDSoc (v : TopCech gD S0)
  (hv : ∀ a : Fin 6, (X a : S0) • v = 0) :
  ∃ c : ℚ, v = c • e0Top := by
 obtain ⟨k, u₀, hu₀, rfl⟩ := genDSocHom v hv
 let u : S0 := u₀
 have hv_eq : Submodule.Quotient.mk (p := topCechSub gD S0)
   (LocalizedModule.mk u₀ ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) =
   Submodule.Quotient.mk (p := topCechSub gD S0)
    (LocalizedModule.mk u ⟨gP ^ (k + 1), pMem gP (k + 1)⟩) := rfl
 have hderTop := @derTopMk k
 let mkV (w : S0) : TopCech gD S0 := Submodule.Quotient.mk (LocalizedModule.mk w ⟨gP ^ (k + 1), pMem gP (k + 1)⟩)
 have hmk_add : ∀ w₁ w₂, mkV (w₁ + w₂) = mkV w₁ + mkV w₂ := fun w₁ w₂ => by
  dsimp only [mkV]; rw [← mk_add, mk_add_mk]; congr 1; exact mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul]; ring⟩
 have hmk_smul : ∀ (c : ℚ) w, mkV (c • w) = c • mkV w := fun c w => by
  dsimp only [mkV]; rw [← IsScalarTower.algebraMap_smul S0 c (Submodule.Quotient.mk _), ← mk_smul, smul'_mk, IsScalarTower.algebraMap_smul]
 have hmk_sub : ∀ w₁ w₂, mkV (w₁ - w₂) = mkV w₁ - mkV w₂ := fun w₁ w₂ => by
  rw [sub_eq_add_neg, show -w₂ = (-1 : ℚ) • w₂ by simp, hmk_add, hmk_smul]; simp [sub_eq_add_neg]
 have hv' : ∀ a : Fin 6, (X a : S0) • mkV u = 0 := hv
 have hslE_v : mkV (sE u₀) = 0 := by
  have h1 := hderTop sE ![(X 0, 1), (X 2, 4), (X 3, 5)]
   (fun p => by simp [sE, sum_univ_three, smul_eq_mul, add_assoc]) slGenP0.1 u₀
  change (∑ i : Fin 3, _ • dTop _ (mkV u₀)) = mkV (sE u₀) at h1
  rw [← h1, show mkV u₀ = mkV u from hv_eq]; simp [sum_univ_three, dTopX, hv']
 have hslH_v : ∀ w, mkV w = mkV u₀ → mkV (sH w) = 0 := fun w hw => by
  have h1 := hderTop sH
   ![(X 0, 0), (-X 1, 1), (X 2, 2), (-X 4, 4), (X 3, 3), (-X 5, 5)]
   (fun p => by simp [sH, sum_univ_six, smul_eq_mul, sub_eq_add_neg]; ring)
   slGenP0.2.2 w
  change (∑ i : Fin 6, _ • dTop _ (mkV w)) = mkV (sH w) at h1
  rw [← h1, hw, show mkV u₀ = mkV u from hv_eq]; rw [sum_univ_six]
  change (X 0 : S0) • dTop 0 (mkV u) + (-(X 1 : S0)) • dTop 1 (mkV u) + (X 2 : S0) • dTop 2 (mkV u) + (-(X 4 : S0)) • dTop 4 (mkV u) + (X 3 : S0) • dTop 3 (mkV u) + (-(X 5 : S0)) • dTop 5 (mkV u) = 0
  simp only [neg_smul, dTopX, if_pos rfl, hv', map_zero, zero_sub, neg_neg]; abel
 have hslF_zero : ∀ w, mkV w = 0 → mkV (sF w) = 0 := fun w hw => by
  have h1 := hderTop sF ![(X 1, 0), (X 4, 2), (X 5, 3)]
   (fun p => by simp [sF, sum_univ_three, smul_eq_mul, add_assoc]) slGenP0.2.1 w
  change (∑ i : Fin 3, _ • dTop _ (mkV w)) = mkV (sF w) at h1; rw [← h1, hw]; simp
 have hslH_zero : ∀ w, mkV w = 0 → mkV (sH w) = 0 := fun w hw => by
  have h1 := hderTop sH
   ![(X 0, 0), (-X 1, 1), (X 2, 2), (-X 4, 4), (X 3, 3), (-X 5, 5)]
   (fun p => by simp [sH, sum_univ_six, smul_eq_mul, sub_eq_add_neg]; ring)
   slGenP0.2.2 w
  change (∑ i : Fin 6, _ • dTop _ (mkV w)) = mkV (sH w) at h1; rw [← h1, hw]; simp
 have hslC_v : ∀ w, mkV w = mkV u₀ → mkV (sC w) = 0 := fun w hw => by
  have hEw : mkV (sE w) = 0 := by
   have h1 := hderTop sE ![(X 0, 1), (X 2, 4), (X 3, 5)]
    (fun p => by simp [sE, sum_univ_three, smul_eq_mul, add_assoc]) slGenP0.1 w
   change (∑ i : Fin 3, _ • dTop _ (mkV w)) = mkV (sE w) at h1; rw [← h1, hw, ← hslE_v]
   have h2 := hderTop sE ![(X 0, 1), (X 2, 4), (X 3, 5)]
    (fun p => by simp [sE, sum_univ_three, smul_eq_mul, add_assoc]) slGenP0.1 u₀
   exact h2
  rw [slCA, hmk_add, hmk_add, hmk_smul, hmk_smul, hslF_zero _ hEw, hslH_zero _ (hslH_v w hw), hslH_v w hw]; simp
 have hrey_v : mkV (reyOp (6 * k) u₀) = mkV u₀ := by
  change mkV (((reyRange (6 * k)).map ryF).prod u₀) = mkV u₀
  induction (reyRange (6 * k)) with
  | nil => rfl
  | cons a s ih =>
   rw [List.map_cons, List.prod_cons, Module.End.mul_apply]; dsimp only [ryF]
   rw [LinearMap.sub_apply, Module.End.one_apply, LinearMap.smul_apply, hmk_sub, hmk_smul, hslC_v _ ih, smul_zero, sub_zero, ih]
 have hinv := reyInv (6 * k) hu₀
 obtain ⟨Q, hQ⟩ := slInvGenD hinv.2.1 hinv.2.2.1 hinv.2.2.2
 refine ⟨coeff (single 0 k + single 1 k + single 2 k) Q, ?_⟩
 have hQs := Q.as_sum; have hve : mkV u = mkV u₀ := hv_eq.symm
 change mkV u = _; rw [hve, ← hrey_v, ← hQ]; conv_lhs => rw [hQs, map_sum]
 have hmk_fsum : ∀ (S : Finset (Fin 3 →₀ ℕ)) (g : (Fin 3 →₀ ℕ) → S0), mkV (∑ γ ∈ S, g γ) = ∑ γ ∈ S, mkV (g γ) := fun S g => by
  induction S using cons_induction with
  | empty => simp only [sum_empty, mkV, zero_mk]; rfl
  | cons γ s _ ih => rw [sum_cons, sum_cons, hmk_add, ih]
 rw [hmk_fsum]
 let κ : Fin 3 →₀ ℕ := single 0 k + single 1 k + single 2 k
 have hdegQ : ∀ γ ∈ Q.support, γ 0 + γ 1 + γ 2 = 3 * k := fun γ hγ => by
  have hne : coeff γ Q ≠ 0 := mem_support_iff.mp hγ
  have hhomD : ∀ δ : Fin 3 →₀ ℕ, (aeval gD (monomial δ (coeff δ Q))).IsHomogeneous
     (2 * (δ 0 + δ 1 + δ 2)) := fun δ => by
   rw [aeval_monomial, prod_of_support_subset δ (subset_univ _)
    (fun (i : Fin 3) (e : ℕ) => gD i ^ e) (fun _ _ => pow_zero _), prod_univ_three, algebraMap_eq]
   have h1 := (isHomogeneous_C (Fin 6) (coeff δ Q)).mul
    ((((genDHom 0).pow (δ 0)).mul ((genDHom 1).pow (δ 1))).mul
     ((genDHom 2).pow (δ 2)))
   convert h1 using 1; omega
  by_contra hne_d
  have hcomp := congrArg (homogeneousComponent (2 * (γ 0 + γ 1 + γ 2))) hQ
  rw [homCompEq hinv.1, if_neg (by omega)] at hcomp
  let Qd : MvP (Fin 3) ℚ := ∑ δ ∈ Q.support.filter (fun δ => δ 0 + δ 1 + δ 2 = γ 0 + γ 1 + γ 2), monomial δ (coeff δ Q)
  have hcompL : homogeneousComponent (2 * (γ 0 + γ 1 + γ 2))
    (aeval gD Q) = aeval gD Qd := by
   conv_lhs => rw [Q.as_sum]
   simp only [Qd, map_sum]
   rw [sum_filter]; refine sum_congr rfl fun δ _ => ?_
   rw [homCompEq (hhomD δ)]
   by_cases he : δ 0 + δ 1 + δ 2 = γ 0 + γ 1 + γ 2
   · rw [if_pos (by omega), if_pos he]
   · rw [if_neg (by omega), if_neg he]
  rw [hcompL] at hcomp
  have hQd0 := aevalGenDInj (hcomp.trans (map_zero _).symm)
  have hc := congrArg (coeff γ) hQd0
  simp only [Qd, coeff_sum, coeff_monomial, coeff_zero] at hc
  have hmf : γ ∈ Q.support.filter (fun δ => δ 0 + δ 1 + δ 2 = γ 0 + γ 1 + γ 2) := mem_filter.mpr ⟨hγ, rfl⟩
  simp only [sum_ite_eq, sum_ite_eq', hmf, if_true] at hc; exact hne hc
 have hkill_ne : ∀ γ ∈ Q.support, γ ≠ κ → mkV (aeval gD (monomial γ (coeff γ Q))) = 0 := by
  intro γ hγ hne
  have hsum := hdegQ γ hγ
  have ⟨j, hj⟩ : ∃ j : Fin 3, k + 1 ≤ γ j := by
   by_contra hall; push Not at hall
   have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
   apply hne; ext i; fin_cases i <;> simp [κ, single_apply] <;> omega
  obtain ⟨w, hw⟩ : ∃ w : S0, aeval gD (monomial γ (coeff γ Q)) = gD j ^ (k + 1) * w := by
   rw [aeval_monomial, prod_of_support_subset γ (subset_univ _)
    (fun (i : Fin 3) (e : ℕ) => gD i ^ e) (fun _ _ => pow_zero _)]
   have hdvd : gD j ^ (k + 1) ∣ ∏ i : Fin 3, gD i ^ γ i := dvd_trans (pow_dvd_pow (gD j) hj)
     (dvd_prod_of_mem (fun i : Fin 3 => gD i ^ γ i) (mem_univ j))
   obtain ⟨q, hq⟩ := hdvd
   exact ⟨algebraMap ℚ S0 (coeff γ Q) * q, by rw [hq]; ring⟩
  rw [hw]; exact mkMemGenDPow j w (k + 1)
 have hκ_val : mkV (aeval gD (monomial κ (coeff κ Q))) = coeff κ Q • e0Top := by
  have ha : aeval gD (monomial κ (coeff κ Q)) = coeff κ Q • gP ^ k := by
   rw [aeval_monomial, prod_of_support_subset κ (subset_univ _)
    (fun (i : Fin 3) (e : ℕ) => gD i ^ e) (fun _ _ => pow_zero _), prod_univ_three, gPEq]
   have hκi : ∀ i : Fin 3, κ i = k := fun i => by fin_cases i <;> simp [κ, single_apply]
   simp only [hκi, Algebra.smul_def, mul_pow]
  rw [ha, hmk_smul]; congr 1
  dsimp only [mkV, e0Top]; congr 1; exact mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul, pow_succ]; ring⟩
 by_cases hmem : κ ∈ Q.support
 · rw [sum_eq_single κ hkill_ne (fun h => absurd hmem h), hκ_val]
 · rw [sum_eq_zero fun γ hγ => hkill_ne γ hγ (fun h => hmem (h ▸ hγ)), notMem_support_iff.mp hmem, zero_smul]
theorem exMinBasisD :
  ∃ (basisD : (Fin 6 →₀ ℕ) → TopCech gD S0)
   (φD : ((Fin 6 →₀ ℕ) →₀ ℚ) →ₗ[ℚ] TopCech gD S0),
   (∀ (a : Fin 6) (α : Fin 6 →₀ ℕ), (X a : S0) • basisD α =
     if α a = 0 then 0 else basisD (α - single a 1)) ∧
   (∀ (α : Fin 6 →₀ ℕ) (c : ℚ), φD (single α c) = c • basisD α) ∧
   Function.Injective φD ∧
   Function.Surjective φD := by
 let dList (L : List (Fin 6)) (α : Fin 6 →₀ ℕ) : Module.End ℚ (TopCech gD S0) := (L.map fun b => dTop b ^ α b).prod
 let dMon (α : Fin 6 →₀ ℕ) : Module.End ℚ (TopCech gD S0) := dList (List.finRange 6) α
 have hdList_mul : ∀ (L : List (Fin 6)) (hnd : L.Nodup) (a : Fin 6) (ha : a ∈ L)
   (α : Fin 6 →₀ ℕ), dTop a * dList L α = dList L (α + single a 1) := by
  intro L; induction L with
  | nil => intro _ _ ha; exact nomatch ha
  | cons b s ih =>
   intro hnd a ha α
   obtain ⟨hb_not, hnd_s⟩ := List.nodup_cons.mp hnd
   simp only [dList, List.map_cons, List.prod_cons]
   by_cases hab : a = b
   · subst hab
     rw [← mul_assoc, ← pow_succ', Finsupp.add_apply, single_eq_same]
     congr 2; refine List.map_congr_left fun c hc => ?_
     have hca : c ≠ a := fun h => hb_not (h ▸ hc)
     rw [Finsupp.add_apply, single_eq_of_ne hca, add_zero]
   · have has : a ∈ s := (List.mem_cons.mp ha).resolve_left hab
     rw [← mul_assoc, ((dTopComm a b).pow_right (α b)).eq, mul_assoc, ih hnd_s a has α, Finsupp.add_apply, single_eq_of_ne (Ne.symm hab), add_zero]
 have hdMon_mul : ∀ (a : Fin 6) (α : Fin 6 →₀ ℕ), dTop a * dMon α = dMon (α + single a 1) := fun a α =>
  hdList_mul (List.finRange 6) (List.nodup_finRange 6) a (List.mem_finRange a) α
 have hX_dPow : ∀ (a b : Fin 6) (n : ℕ) (w : TopCech gD S0), (X a : S0) • (dTop b ^ n) w =
    if a = b then
     (dTop a ^ n) ((X a : S0) • w) - (n : ℚ) • (if n = 0 then 0 else (dTop a ^ (n - 1)) w)
    else (dTop b ^ n) ((X a : S0) • w) := by
  intro a b n; induction n with
  | zero => intro w; split_ifs <;> simp
  | succ n ih =>
   intro w; rw [pow_succ', Module.End.mul_apply]; rw [dTopX, ih]
   by_cases hab : a = b
   · subst hab; simp only [if_true, map_sub, map_smul, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
     cases n with
     | zero => simp [one_smul]
     | succ m =>
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      change _ - _ • dTop a ((dTop a ^ m) w) - (dTop a ^ (m + 1)) w = _ - ((m + 1 + 1 : ℕ) : ℚ) • (dTop a ^ (m + 1)) w
      have hp : dTop a ((dTop a ^ m) w) = (dTop a ^ (m + 1)) w := by rw [pow_succ']; rfl
      rw [hp, sub_sub]; congr 1; · (rw [pow_succ' (dTop a) (m + 1)]; rfl)
      · push_cast; simp only [add_smul, one_smul]
   · simp [if_neg hab]
 let scale (α : Fin 6 →₀ ℕ) : ℚ := (-1 : ℚ) ^ (∑ a : Fin 6, α a) / (∏ a : Fin 6, ((α a).factorial : ℚ))
 let basisD (α : Fin 6 →₀ ℕ) : TopCech gD S0 := scale α • dMon α e0Top
 have hX_basisD : ∀ (a : Fin 6) (α : Fin 6 →₀ ℕ), (X a : S0) • basisD α =
    if α a = 0 then 0 else basisD (α - single a 1) := fun a α => by
  have hsm : ∀ (c : ℚ) (w : TopCech gD S0), (X a : S0) • (c • w) = c • ((X a : S0) • w) := fun c w => by
   rw [← IsScalarTower.algebraMap_smul S0 c w, ← IsScalarTower.algebraMap_smul S0 c ((X a : S0) • w), smul_comm]
  dsimp only [basisD]; rw [hsm]
  have hdList_ext : ∀ (L : List (Fin 6)) (a : Fin 6), a ∈ L → ∀ β : Fin 6 →₀ ℕ, dList L β = dTop a ^ β a * dList (L.erase a) β := by
   intro L a; induction L with
   | nil => intro h; exact nomatch h
   | cons b s ih =>
    intro ha β
    by_cases hab : a = b
    · subst hab; simp [dList]
    · have has : a ∈ s := (List.mem_cons.mp ha).resolve_left hab
      rw [List.erase_cons_tail (by simpa [beq_iff_eq] using Ne.symm hab)]
      simp only [dList, List.map_cons, List.prod_cons]
      change dTop b ^ β b * dList s β = dTop a ^ β a * (dTop b ^ β b * dList (s.erase a) β)
      rw [ih has β, ← mul_assoc, (((dTopComm b a).pow_left (β b)).pow_right (β a)).eq, mul_assoc]
  let La : List (Fin 6) := (List.finRange 6).erase a
  have haLa : a ∉ La := by dsimp [La]; rw [(List.nodup_finRange 6).erase_eq_filter]; simp
  have hfact : dMon α = dTop a ^ α a * dList La α := hdList_ext (List.finRange 6) a (List.mem_finRange a) α
  have hrest : (X a : S0) • (dList La α) e0Top = 0 := by
   have : ∀ L : List (Fin 6), a ∉ L → (X a : S0) • (dList L α) e0Top = 0 := by
    intro L; induction L with
    | nil => intro _; exact X_e0 a
    | cons b s ih =>
     intro haL; simp only [dList, List.map_cons, List.prod_cons, Module.End.mul_apply]
     rw [hX_dPow, if_neg (fun h : a = b => haL (h ▸ List.mem_cons_self ..)), ih (fun h => haL (List.mem_cons_of_mem b h)), map_zero]
   exact this La haLa
  rw [hfact, Module.End.mul_apply, hX_dPow, if_pos rfl, hrest, map_zero, zero_sub]
  by_cases ha0 : α a = 0
  · simp [ha0]
  · obtain ⟨m, hm⟩ : ∃ m, α a = m + 1 := ⟨α a - 1, by omega⟩
    simp only [if_neg ha0, hm, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, smul_neg, smul_smul, ← neg_smul]
    have hd_eq : (dTop a ^ m) ((dList La α) e0Top) = dMon (α - single a 1) e0Top := by
     dsimp only [dMon]; rw [hdList_ext (List.finRange 6) a (List.mem_finRange a) (α - single a 1), Module.End.mul_apply]; simp only [tsub_apply, single_eq_same, hm, Nat.add_sub_cancel]
     congr 2; dsimp only [dList]; congr 1
     refine List.map_congr_left fun b hb => ?_
     have hba : b ≠ a := fun h => haLa (h ▸ hb)
     rw [tsub_apply, single_eq_of_ne hba, tsub_zero]
    rw [hd_eq]; congr 1; dsimp only [scale]
    let α' : Fin 6 →₀ ℕ := α - single a 1
    have hα'_ne : ∀ b : Fin 6, b ≠ a → α' b = α b := fun b hba => by
     simp [α', tsub_apply, single_apply, hba.symm]
    have hα'_eq : α' a = m := by
     rw [tsub_apply, single_eq_same, hm]; omega
    have hsum_eq : ∑ b : Fin 6, α b = (∑ b : Fin 6, α' b) + 1 := by
     have h1 := (add_sum_erase univ (fun b : Fin 6 => α b) (mem_univ a)).symm
     have h2 := (add_sum_erase univ (fun b : Fin 6 => α' b) (mem_univ a)).symm
     have h3 : ∑ b ∈ univ.erase a, α' b = ∑ b ∈ univ.erase a, α b := sum_congr rfl fun b hb => hα'_ne b (ne_of_mem_erase hb)
     rw [h1, h2, h3, hα'_eq, hm]; omega
    have hprod_eq : ∏ b : Fin 6, ((α b).factorial : ℚ) = ((m + 1 : ℕ) : ℚ) * ∏ b : Fin 6, ((α' b).factorial : ℚ) := by
     have h1 := (mul_prod_erase univ (fun b : Fin 6 => ((α b).factorial : ℚ))
      (mem_univ a)).symm
     have h2 := (mul_prod_erase univ (fun b : Fin 6 => ((α' b).factorial : ℚ))
      (mem_univ a)).symm
     have h3 : ∏ b ∈ univ.erase a, ((α' b).factorial : ℚ) = ∏ b ∈ univ.erase a, ((α b).factorial : ℚ) := prod_congr rfl fun b hb => by rw [hα'_ne b (ne_of_mem_erase hb)]
     rw [h1, h2, h3, hα'_eq, hm, Nat.factorial_succ]; push_cast; ring
    have hne1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hne2 : (∏ b : Fin 6, ((α' b).factorial : ℚ)) ≠ 0 := prod_ne_zero_iff.mpr fun b _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hsum_eq, pow_succ, hprod_eq]; field_simp; ring
 have hmon_basisD : ∀ (β α : Fin 6 →₀ ℕ), monomial β (1 : ℚ) • basisD α =
    if β ≤ α then basisD (α - β) else 0 := fun β => by
  induction β using Finsupp.induction with
  | zero => intro α; change (1 : S0) • basisD α = _; simp
  | single_add a n γ ha hn ih =>
   intro α
   have hmul : (monomial (single a n + γ) (1 : ℚ) : S0) = X a ^ n * monomial γ 1 := by
    rw [X_pow_eq_monomial, monomial_mul, one_mul]
   have hXpow : ∀ (k : ℕ) (δ : Fin 6 →₀ ℕ), (X a : S0) ^ k • basisD δ =
      if k ≤ δ a then basisD (δ - single a k) else 0 := fun k => by
    induction k with
    | zero => intro δ; simp [pow_zero, one_smul, single_zero]
    | succ k ihk =>
     intro δ; rw [pow_succ', mul_smul, ihk δ]
     by_cases hk : k ≤ δ a
     · rw [if_pos hk, hX_basisD]
       by_cases hk1 : k + 1 ≤ δ a
       · rw [if_neg (by simp [tsub_apply]; omega), if_pos hk1]; congr 1
         ext b; by_cases hb : b = a <;> simp [tsub_apply, hb]; omega
       · rw [if_pos (by simp [tsub_apply]; omega), if_neg hk1]
     · rw [if_neg hk, smul_zero, if_neg (by omega)]
   rw [hmul, mul_smul, ih]
   by_cases hγ : γ ≤ α
   · rw [if_pos hγ, hXpow]
     have hga : γ a = 0 := Finsupp.notMem_support_iff.mp ha
     have hiff : n ≤ (α - γ) a ↔ single a n + γ ≤ α := by
      simp only [tsub_apply, hga, tsub_zero]
      refine ⟨fun h b => ?_, fun h => by simpa [hga] using h a⟩
      by_cases hb : b = a
      · subst hb; simpa [hga] using h
      · simp [single_apply, Ne.symm hb, hγ b]
     by_cases hn' : n ≤ (α - γ) a
     · rw [if_pos hn', if_pos (hiff.mp hn')]; congr 1; ext b; simp; omega
     · rw [if_neg hn', if_neg (mt hiff.mpr hn')]
   · rw [if_neg hγ, smul_zero, if_neg (fun h => hγ (le_trans le_add_self h))]
 let φD : ((Fin 6 →₀ ℕ) →₀ ℚ) →ₗ[ℚ] TopCech gD S0 := linearCombination ℚ basisD
 have hφD_inj : Function.Injective φD := by
  intro w₁ w₂ heq; rw [← sub_eq_zero]; set w := w₁ - w₂
  have hw : φD w = 0 := by rw [map_sub, heq, sub_self]
  by_contra hne
  have hsupp : w.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  obtain ⟨β, hβ, hmax⟩ := Finset.exists_max_image w.support (fun α => ∑ a : Fin 6, α a) hsupp
  have hact := congrArg (monomial β (1 : ℚ) • ·) hw
  rw [smul_zero, show φD w = ∑ α ∈ w.support, w α • basisD α from linearCombination_apply _ w, smul_sum] at hact
  have hsm : ∀ (c : ℚ) (α : Fin 6 →₀ ℕ), monomial β (1 : ℚ) • (c • basisD α) = c • (monomial β (1 : ℚ) • basisD α) := fun c α => by
   rw [← IsScalarTower.algebraMap_smul S0 c (basisD α), ← IsScalarTower.algebraMap_smul S0 c (_ • basisD α), smul_comm]
  simp only [hsm, hmon_basisD] at hact
  rw [sum_eq_single β (fun α hα hne' => by
   rw [if_neg, smul_zero]; intro hle
   have hsum_le := hmax α hα
   have hlt : ∑ a : Fin 6, β a < ∑ a : Fin 6, α a := Finset.sum_lt_sum (fun a _ => hle a) (by
     by_contra hall; push Not at hall; exact hne' (Finsupp.ext fun a => le_antisymm (hall a (mem_univ a)) (hle a)))
   omega) (fun h => absurd hβ h), if_pos le_rfl, tsub_self] at hact
  have hb0 : basisD 0 = e0Top := by simp [basisD, scale, dMon, dList]
  rw [hb0] at hact; exact (Finsupp.mem_support_iff.mp hβ) ((smul_eq_zero.mp hact).resolve_right e0Ne0)
 have hφD_surj : Function.Surjective φD := by
  let W : Submodule ℚ (TopCech gD S0) := LinearMap.range φD
  have he0W : e0Top ∈ W := ⟨single 0 1, by simp [φD, basisD, scale, dMon, dList]⟩
  have hdTopW : ∀ (a : Fin 6) {v}, v ∈ W → dTop a v ∈ W := by
   rintro a _ ⟨w, rfl⟩
   have hsingle : ∀ α : Fin 6 →₀ ℕ, dTop a (basisD α) ∈ W := fun α => by
    dsimp only [basisD]
    rw [map_smul, show dTop a (dMon α e0Top) = dMon (α + single a 1) e0Top by
     rw [← hdMon_mul]; rfl]
    have hsc : scale (α + single a 1) ≠ 0 := by
     dsimp only [scale]; exact div_ne_zero (pow_ne_zero _ (by norm_num))
      (prod_ne_zero_iff.mpr fun b _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    refine ⟨single (α + single a 1)
     (scale α / scale (α + single a 1)), ?_⟩
    simp [φD, basisD, smul_smul, div_mul_cancel₀ _ hsc]
   change dTop a (w.sum fun α c => c • basisD α) ∈ W
   rw [Finsupp.sum, map_sum]; exact Submodule.sum_mem W fun α _ => by rw [map_smul]; exact W.smul_mem _ (hsingle α)
  have hdPowW : ∀ (a : Fin 6) (m : ℕ) {v}, v ∈ W → (dTop a ^ m) v ∈ W := fun a m => by
   induction m with
   | zero => intro _ h; simpa using h
   | succ m ih => intro _ h; rw [pow_succ']; exact hdTopW a (ih h)
  have hXpow_dPow : ∀ (a : Fin 6) (m : ℕ) {u : TopCech gD S0}, (X a : S0) • u = 0 → ((X a : S0) ^ m) • (dTop a ^ m) u = ((-1 : ℚ) ^ m * (m.factorial : ℚ)) • u := fun a m => by
   induction m with
   | zero => intro _ _; simp
   | succ m ih =>
    intro u hu; rw [pow_succ', mul_comm, mul_smul, hX_dPow, if_pos rfl, hu, map_zero, zero_sub, if_neg (Nat.succ_ne_zero m), Nat.add_sub_cancel]
    have hsm : ∀ (c : ℚ) (y : TopCech gD S0), (X a : S0) ^ m • (c • y) = c • ((X a : S0) ^ m • y) := fun c y => by
     rw [← IsScalarTower.algebraMap_smul S0 c y, ← IsScalarTower.algebraMap_smul S0 c (_ • y), smul_comm]
    rw [smul_neg, hsm, ih hu, smul_smul, ← neg_smul]; congr 1
    rw [pow_succ, Nat.factorial_succ]; push_cast; ring
  have hind : ∀ (S : ℕ) (n : Fin 6 → ℕ) (v : TopCech gD S0), (∑ a : Fin 6, n a = S) → (∀ a : Fin 6, ((X a : S0) ^ n a) • v = 0) → v ∈ W := by
   intro S
   induction S using Nat.strong_induction_on with
   | h S ih =>
    intro n v hS hkill
    by_cases hzero : ∃ a : Fin 6, n a = 0
    · obtain ⟨a, ha⟩ := hzero
      have := hkill a; rw [ha, pow_zero, one_smul] at this; rw [this]; exact W.zero_mem
    · by_cases hone : ∀ a : Fin 6, n a ≤ 1
      · obtain ⟨c, rfl⟩ := genDSoc v fun a => by
         have ha1 : n a = 1 := by have := hone a; push Not at hzero; have := hzero a; omega
         simpa [ha1] using hkill a
        exact W.smul_mem c he0W
      · push Not at hone hzero
        obtain ⟨a, ha⟩ := hone
        set m := n a - 1
        have hm1 : 1 ≤ m := by omega
        have hna : n a = m + 1 := by omega
        let u := ((X a : S0) ^ m) • v
        have hu_a : (X a : S0) • u = 0 := by
         dsimp only [u]; rw [← mul_smul, ← pow_succ', ← hna]; exact hkill a
        let nu : Fin 6 → ℕ := Function.update n a 1
        have huW : u ∈ W := ih (∑ b : Fin 6, nu b) (by
         rw [← hS]; refine Finset.sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ a, by simp [nu]; omega⟩
         by_cases hb : b = a <;> simp [nu, hb]; omega) nu u rfl fun b => by
         by_cases hb : b = a
         · subst hb; simpa [nu] using hu_a
         · simp only [nu, Function.update_of_ne hb]; dsimp only [u]
           rw [← mul_smul, mul_comm, mul_smul, hkill b, smul_zero]
        let c : ℚ := (-1 : ℚ) ^ m / (m.factorial : ℚ)
        let w := c • (dTop a ^ m) u
        have hwW : w ∈ W := W.smul_mem c (hdPowW a m huW)
        let nv : Fin 6 → ℕ := Function.update n a m
        have hvwW : v - w ∈ W := ih (∑ b : Fin 6, nv b) (by
         rw [← hS]; refine Finset.sum_lt_sum (fun b _ => ?_) ⟨a, mem_univ a, by simp [nv]; omega⟩
         by_cases hb : b = a <;> simp [nv, hb]; omega) nv (v - w) rfl fun b => by
         have hsm : ∀ (r : S0) (q : ℚ) (y : TopCech gD S0), r • (q • y) = q • (r • y) := fun r q y => by
          rw [← IsScalarTower.algebraMap_smul S0 q y, ← IsScalarTower.algebraMap_smul S0 q (r • y), smul_comm]
         by_cases hb : b = a
         · subst hb; simp only [nv, Function.update_self, smul_sub]
           dsimp only [w]; rw [hsm, hXpow_dPow b m hu_a, smul_smul]
           have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
           have hc1 : c * ((-1 : ℚ) ^ m * (m.factorial : ℚ)) = 1 := by
            dsimp only [c]; field_simp; rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
           rw [hc1, one_smul]; exact sub_self u
         · simp only [nv, Function.update_of_ne hb, smul_sub, hkill b, zero_sub, neg_eq_zero]
           dsimp only [w]; rw [hsm]
           have hcomm_pow : ∀ k : ℕ, ((X b : S0) ^ k) • (dTop a ^ m) u = (dTop a ^ m) (((X b : S0) ^ k) • u) := fun k => by
            induction k with
            | zero => simp [one_smul]
            | succ k ihk =>
             rw [pow_succ', mul_smul, ihk, hX_dPow, if_neg hb, ← mul_smul, ← pow_succ']
           have hbu : ((X b : S0) ^ n b) • u = 0 := by
            dsimp only [u]; rw [← mul_smul, mul_comm, mul_smul, hkill b, smul_zero]
           rw [hcomm_pow, hbu, map_zero, smul_zero]
        have : v = (v - w) + w := (sub_add_cancel v w).symm
        rw [this]; exact W.add_mem hvwW hwW
  intro v
  obtain ⟨N, hN⟩ := genDTors v
  exact hind (6 * N) (fun _ => N) v (by simp) hN
 exact ⟨basisD, φD, hX_basisD, fun α c => linearCombination_single _ _ _, hφD_inj, hφD_surj⟩
theorem exVarsEval :
  ∃ (PX : S0) (evalPoly : ℕ → S0 → ((Fin 6 →₀ ℕ) →₀ ℚ))
   (evalLoc : LocalizedModule (powers (∏ j : Fin 6, (X j : S0))) S0 →ₗ[ℚ]
    ((Fin 6 →₀ ℕ) →₀ ℚ)),
   PX = (∏ j : Fin 6, (X j : S0)) ∧
   (∀ (k : ℕ) (p : S0), evalPoly k p = ∑ β ∈ p.support.filter (fun β => ∀ a : Fin 6, β a < k), single (bCmp k β) (coeff β p)) ∧
   (∀ (k : ℕ) (u : S0), evalLoc (LocalizedModule.mk u ⟨(∏ j : Fin 6, (X j : S0)) ^ k, pMem _ k⟩) = evalPoly k u) ∧
   (topCechSub (X : Fin 6 → S0) S0).restrictScalars ℚ = ker evalLoc ∧
   Function.Surjective evalLoc := by
 let PX : S0 := cPrd (X : Fin 6 → S0) univ
 have hPX_mon : ∀ k : ℕ, PX ^ k = monomial (onesExp 6 k) 1 := fun k => by
  induction k with
  | zero =>
   have h0 : onesExp 6 0 = 0 := Finsupp.ext fun _ => rfl
   simp [h0]
  | succ k ih =>
   rw [pow_succ, ih]
   have h1 : PX = monomial (onesExp 6 1) 1 := by
    simp only [PX, cPrd, Fin.prod_univ_six, X, monomial_mul, one_mul]
    refine congrArg (fun e => monomial e (1 : ℚ)) (Finsupp.ext fun a => ?_)
    fin_cases a <;> simp [onesExp, single_apply]
   rw [h1, monomial_mul, one_mul]; exact congrArg (fun e => monomial e (1 : ℚ)) (Finsupp.ext fun _ => rfl)
 have hPX_inj : ∀ {m k : ℕ}, PX ^ m = PX ^ k → m = k := fun {m k} h => by
  rw [hPX_mon, hPX_mon] at h
  have hc := congrArg (coeff (onesExp 6 m)) h
  simp only [coeff_monomial, if_pos rfl] at hc
  by_cases he : onesExp 6 k = onesExp 6 m
  · exact congr_fun he.symm 0
  · rw [if_neg he] at hc; exact absurd hc one_ne_zero
 let evalPoly (k : ℕ) (p : S0) : (Fin 6 →₀ ℕ) →₀ ℚ := ∑ β ∈ p.support.filter (fun β => ∀ a : Fin 6, β a < k), single (bCmp k β) (coeff β p)
 have heval_shift : ∀ (r k : ℕ) (p : S0), evalPoly (r + k) (PX ^ r * p) = evalPoly k p := by
  intro r k p
  have hcoeff : ∀ γ : Fin 6 →₀ ℕ, coeff γ (PX ^ r * p) =
     if onesExp 6 r ≤ γ then coeff (γ - onesExp 6 r) p else 0 := fun γ => by
   rw [hPX_mon r, coeff_monomial_mul']; simp
  dsimp only [evalPoly]
  refine sum_bij'
   (fun γ _ => γ - onesExp 6 r)
   (fun β _ => β + onesExp 6 r)
   (fun γ hγ => by
    obtain ⟨hγs, hlt⟩ := mem_filter.mp hγ
    have hne := mem_support_iff.mp hγs
    rw [hcoeff] at hne; split_ifs at hne with hle
    · exact mem_filter.mpr ⟨mem_support_iff.mpr hne, fun a => by
      have h1 : γ a < r + k := hlt a; have h2 : r ≤ γ a := hle a; simp [tsub_apply, onesExp]; omega⟩
    · exact absurd rfl hne)
   (fun β hβ => by
    obtain ⟨hβs, hlt⟩ := mem_filter.mp hβ
    refine mem_filter.mpr ⟨mem_support_iff.mpr ?_, fun a => by
     have := hlt a; simp [onesExp]; omega⟩
    rw [hcoeff, if_pos le_add_self, add_tsub_cancel_right]; exact mem_support_iff.mp hβs)
   (fun γ hγ => by
    have hne := mem_support_iff.mp (mem_filter.mp hγ).1
    rw [hcoeff] at hne; split_ifs at hne with hle
    · exact tsub_add_cancel_of_le hle
    · exact absurd rfl hne)
   (fun β _ => add_tsub_cancel_right _ _)
   (fun γ hγ => by
    obtain ⟨hγs, hlt⟩ := mem_filter.mp hγ
    have hne := mem_support_iff.mp hγs
    rw [hcoeff] at hne; split_ifs at hne with hle
    · rw [hcoeff, if_pos hle]; congr 1; ext a
      have h1 : γ a < r + k := hlt a; have h2 : r ≤ γ a := hle a
      simp [bCmp, tsub_apply, onesExp]; omega
    · exact absurd rfl hne)
 have heval_ex : ∃ evalLoc : LocalizedModule (powers PX) S0 →ₗ[ℚ] ((Fin 6 →₀ ℕ) →₀ ℚ), (∀ (k : ℕ) (u : S0), evalLoc (LocalizedModule.mk u ⟨PX ^ k, pMem PX k⟩) = evalPoly k u) := by
  refine ⟨
  { toFun := fun z => liftOn z
     (fun p => evalPoly p.2.2.choose p.1)
     (fun p₁ p₂ heq => by
      obtain ⟨⟨_, r, rfl⟩, hr⟩ := heq
      set k₁ := p₁.2.2.choose; set k₂ := p₂.2.2.choose
      have hr' : PX ^ (r + k₂) * p₁.1 = PX ^ (r + k₁) * p₂.1 := by
       have hk1 : PX ^ k₁ = p₁.2.1 := p₁.2.2.choose_spec
       have hk2 : PX ^ k₂ = p₂.2.1 := p₂.2.2.choose_spec
       simp only [smul_def, smul_eq_mul] at hr
       rw [← hk1, ← hk2] at hr; simpa only [pow_add, mul_assoc] using hr
      rw [← heval_shift (r + k₂) k₁ p₁.1, ← heval_shift (r + k₁) k₂ p₂.1, hr',
       show r + k₂ + k₁ = r + k₁ + k₂ by omega])
    map_add' := fun x y => by
     have heval_add : ∀ k p q, evalPoly k (p + q) = evalPoly k p + evalPoly k q := fun k p q => by
      let S := (p.support ∪ q.support).filter (fun β => ∀ a : Fin 6, β a < k)
      have hsub : ∀ f : S0, f.support ⊆ p.support ∪ q.support → evalPoly k f = ∑ β ∈ S, single (bCmp k β) (coeff β f) := by
       intro f hf; dsimp only [evalPoly, S]; exact sum_subset (filter_subset_filter _ hf) fun β hβ hnot => by
        have hns : β ∉ f.support := fun h => hnot (mem_filter.mpr ⟨h, (mem_filter.mp hβ).2⟩)
        simp [notMem_support_iff.mp hns]
      rw [hsub (p + q) support_add, hsub p subset_union_left, hsub q subset_union_right, ← sum_add_distrib]; exact sum_congr rfl fun β _ => by simp [single_add]
     induction x using induction_on with
     | h u₁ s₁ =>
      induction y using induction_on with
      | h u₂ s₂ =>
       obtain ⟨k₁, hk₁⟩ := s₁.2; obtain ⟨k₂, hk₂⟩ := s₂.2
       have hs₁ : s₁ = ⟨PX ^ k₁, pMem PX k₁⟩ := Subtype.ext hk₁.symm
       have hs₂ : s₂ = ⟨PX ^ k₂, pMem PX k₂⟩ := Subtype.ext hk₂.symm
       subst hs₁ hs₂
       have hmul : (⟨PX ^ k₁, pMem PX k₁⟩ * ⟨PX ^ k₂, pMem PX k₂⟩ : powers PX) = ⟨PX ^ (k₁ + k₂), pMem _ _⟩ := Subtype.ext (pow_add _ _ _).symm
       rw [mk_add_mk, hmul]; simp only [liftOn_mk, hPX_inj (pMem PX _).choose_spec, smul_def, smul_eq_mul, heval_add]; rw [heval_shift k₁ k₂, add_comm k₁ k₂, heval_shift k₂ k₁]
    map_smul' := fun c x => by
     induction x using induction_on with
     | h u s =>
      have hsm : c • LocalizedModule.mk u s = LocalizedModule.mk (c • u) s := by
       rw [← IsScalarTower.algebraMap_smul S0 c, smul'_mk, IsScalarTower.algebraMap_smul]
      rw [hsm, RingHom.id_apply]; simp only [liftOn_mk]
      dsimp only [evalPoly]; rw [smul_sum]
      by_cases hc : c = 0
      · simp [hc]
      · have hsupp : (c • u).support = u.support := by
         ext β; simp [mem_support_iff, hc]
        rw [hsupp]; exact sum_congr rfl fun β _ => by simp [smul_single'] }
  , fun k u => by
    change evalPoly (pMem PX k).choose u = evalPoly k u
    rw [hPX_inj (pMem PX k).choose_spec]⟩
 obtain ⟨evalLoc, hevalLoc_mk⟩ := heval_ex
 have heval_ker : (topCechSub (X : Fin 6 → S0) S0).restrictScalars ℚ = ker evalLoc := by
  apply le_antisymm
  · intro z hz
    refine iSup_induction _ (motive := fun w => w ∈ ker evalLoc) hz
     ?_ (ker evalLoc).zero_mem (fun _ _ => (ker evalLoc).add_mem)
    rintro j _ ⟨y, rfl⟩
    induction y using induction_on with
    | h v s =>
     obtain ⟨k, hk⟩ := s.2
     have hs : s = ⟨(∏ i ∈ univ.erase j, (X i : S0)) ^ k, pMem _ k⟩ := Subtype.ext hk.symm; subst hs
     have hPf : (∏ i : Fin 6, (X i : S0)) = (∏ i ∈ univ.erase j, (X i : S0)) * X j := by
      simpa [mul_comm] using
       (mul_prod_erase univ (X : Fin 6 → S0) (mem_univ j)).symm
     change evalLoc _ = 0
     rw [lResM (prod_dvd_prod_of_subset (univ.erase j) univ
      (X : Fin 6 → S0) (subset_univ _)) hPf S0 v k]
     change evalLoc (LocalizedModule.mk _ ⟨PX ^ k, pMem PX k⟩) = 0; rw [hevalLoc_mk]
     dsimp only [evalPoly]; refine sum_eq_zero fun β hβ => ?_
     obtain ⟨hβs, hlt⟩ := mem_filter.mp hβ
     have hne := mem_support_iff.mp hβs
     rw [smul_eq_mul, X_pow_eq_monomial, coeff_monomial_mul'] at hne
     split_ifs at hne with hle
     · have h1 := hle j; have h2 := hlt j; simp at h1 h2; omega
     · exact absurd rfl hne
  · intro z hz
    induction z using induction_on with
    | h u s =>
     obtain ⟨k, hk⟩ := s.2
     have hs : s = ⟨PX ^ k, pMem PX k⟩ := Subtype.ext hk.symm; subst hs
     change evalLoc (LocalizedModule.mk u ⟨PX ^ k, pMem PX k⟩) = 0 at hz; rw [hevalLoc_mk] at hz
     have hgood0 : ∀ β ∈ u.support, (∀ a : Fin 6, β a < k) → coeff β u = 0 := by
      intro β hβ hlt
      have hc := congrArg (fun f : (Fin 6 →₀ ℕ) →₀ ℚ => f (bCmp k β)) hz
      simp only [evalPoly, coe_finset_sum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply] at hc
      rw [sum_eq_single β (fun γ hγ hne => by
       rw [single_eq_of_ne]
       intro he; apply hne; ext a
       have h1 := (mem_filter.mp hγ).2 a; have h2 := hlt a
       have := congrArg (· a) he; simp [bCmp] at this; omega)
       (fun h => absurd (mem_filter.mpr ⟨hβ, hlt⟩) h), single_eq_same] at hc
      exact hc
     rw [u.as_sum]
     have hsum_mk : ∀ (S : Finset (Fin 6 →₀ ℕ)) (f : (Fin 6 →₀ ℕ) → S0), LocalizedModule.mk (∑ β ∈ S, f β) ⟨PX ^ k, pMem PX k⟩ = ∑ β ∈ S, LocalizedModule.mk (f β) ⟨PX ^ k, pMem PX k⟩ := fun S f => by
      induction S using cons_induction with
      | empty => simp only [sum_empty, zero_mk]
      | cons β s _ ih =>
       rw [sum_cons, sum_cons, ← ih, mk_add_mk]; exact mk_eq.mpr ⟨1, by simp [smul_def, smul_eq_mul]; ring⟩
     have hsmk := hsum_mk u.support (fun v => monomial v (coeff v u))
     change (LocalizedModule.mk _ ⟨PX ^ k, pMem PX k⟩ :
      LocalizedModule (powers PX) S0) ∈
      (topCechSub (X : Fin 6 → S0) S0).restrictScalars ℚ
     rw [hsmk]
     refine Submodule.sum_mem _ fun β hβ => ?_
     by_cases hall : ∀ a : Fin 6, β a < k
     · rw [hgood0 β hβ hall, map_zero, zero_mk]
       exact (topCechSub (X : Fin 6 → S0) S0).zero_mem
     · push Not at hall; obtain ⟨j, hj⟩ := hall
       have hPf : (∏ i : Fin 6, (X i : S0)) = (∏ i ∈ univ.erase j, (X i : S0)) * X j := by
        simpa [mul_comm] using
         (mul_prod_erase univ (X : Fin 6 → S0) (mem_univ j)).symm
       have hfact : monomial β (coeff β u) = ((X j : S0) ^ k) • monomial (β - single j k)
          (coeff β u) := by
        rw [smul_eq_mul, X_pow_eq_monomial, monomial_mul, one_mul]
        refine congrArg (fun e => monomial e (coeff β u))
         (Finsupp.ext fun a => ?_)
        by_cases ha : a = j
        · subst ha; simp [tsub_apply]; omega
        · simp [tsub_apply, single_apply, Ne.symm ha]
       rw [hfact]
       change LocalizedModule.mk _ ⟨(∏ i : Fin 6, (X i : S0)) ^ k, pMem _ k⟩ ∈
        topCechSub (X : Fin 6 → S0) S0
       rw [← lResM (prod_dvd_prod_of_subset (univ.erase j) univ
        (X : Fin 6 → S0) (subset_univ _)) hPf S0 _ k]
       exact mem_iSup_of_mem j ⟨_, rfl⟩
 have heval_surj : Function.Surjective evalLoc := fun w => by
  suffices ∀ α : Fin 6 →₀ ℕ, ∃ z, evalLoc z = single α 1 by
   choose z hz using this
   refine ⟨w.sum fun α c => c • z α, ?_⟩
   rw [Finsupp.sum, map_sum]
   conv_rhs => rw [← Finsupp.sum_single w, Finsupp.sum]
   exact sum_congr rfl fun α _ => by
    rw [map_smul, hz α, smul_single, smul_eq_mul, mul_one]
  intro α
  let k := (univ.sup fun a : Fin 6 => α a) + 1
  have hlt : ∀ a : Fin 6, α a < k := fun a =>
   Nat.lt_succ_of_le (Finset.le_sup (f := fun b : Fin 6 => α b) (mem_univ a))
  refine ⟨LocalizedModule.mk (monomial (bCmp k α) 1) ⟨PX ^ k, pMem PX k⟩, ?_⟩
  rw [hevalLoc_mk]; dsimp only [evalPoly]
  rw [MvPolynomial.support_monomial, if_neg one_ne_zero, Finset.filter_singleton, if_pos (fun a => by have := hlt a; simp [bCmp]; omega), sum_singleton, coeff_monomial, if_pos rfl]
  congr 1; ext a; have := hlt a; simp [bCmp]; omega
 exact ⟨PX, evalPoly, evalLoc, rfl, fun _ _ => rfl, hevalLoc_mk, heval_ker, heval_surj⟩
theorem neTopCechVarsMin :
    Nonempty (TopCech (X : Fin 6 → S0) S0 ≃ₗ[S0] TopCech gD S0) := by
  obtain ⟨basisD, φD, hX_basisD, hφD_single, hφD_inj, hφD_surj⟩ := exMinBasisD
  obtain ⟨_, evalPoly, evalLoc, rfl, hevalPoly_def, hevalLoc_mk, heval_ker, heval_surj⟩ := exVarsEval
  let PX : S0 := ∏ j : Fin 6, X j
  let compQ : TopCech (X : Fin 6 → S0) S0 →ₗ[ℚ] TopCech gD S0 := φD.comp (liftQ ((topCechSub X S0).restrictScalars ℚ)
      evalLoc (le_of_eq heval_ker))
  have hcomp_bij : Function.Bijective compQ := by
    refine ⟨fun x₁ x₂ h => ?_, fun y => ?_⟩
    · have h1 := hφD_inj h
      induction x₁ using Submodule.Quotient.induction_on with
      | H z₁ =>
        induction x₂ using Submodule.Quotient.induction_on with
        | H z₂ =>
          refine (Submodule.Quotient.eq _).mpr ?_
          have h1' : evalLoc z₁ = evalLoc z₂ := h1
          have hsub : evalLoc (z₁ - z₂) = 0 := (evalLoc.map_sub z₁ z₂).trans (sub_eq_zero.mpr h1')
          have hm' : (z₁ - z₂ : LocalizedModule (powers PX) S0) ∈ ker evalLoc := hsub
          exact (SetLike.ext_iff.mp heval_ker _).mpr hm'
    · obtain ⟨w, hw⟩ := hφD_surj y
      obtain ⟨z, hz⟩ := heval_surj w
      exact ⟨Submodule.Quotient.mk z, (congrArg φD hz).trans hw⟩
  obtain ⟨compQ', hcompQ'_mk, hcomp'_bij⟩ :
      ∃ compQ' : TopCech (X : Fin 6 → S0) S0 →ₗ[ℚ] TopCech gD S0, (∀ (k : ℕ) (u : S0), compQ' (Submodule.Quotient.mk (LocalizedModule.mk u ⟨PX ^ k, pMem PX k⟩)) = φD (evalPoly k u)) ∧
        Function.Bijective compQ' :=
    ⟨compQ, fun k u =>
      let z : LocalizedModule (powers PX) S0 := LocalizedModule.mk u ⟨PX ^ k, pMem PX k⟩
      have hcq : compQ (Submodule.Quotient.mk z) = φD (evalLoc z) := rfl
      hcq.trans (congrArg φD (hevalLoc_mk k u)), hcomp_bij⟩
  have hcomp_smul : ∀ (f : S0) (x : TopCech (X : Fin 6 → S0) S0), compQ' (f • x) = f • compQ' x := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c =>
      intro x
      have h1 : (C c : S0) • x = c • x := by
        rw [← algebraMap_eq, IsScalarTower.algebraMap_smul]
      have h2 : (C c : S0) • compQ' x = c • compQ' x := by
        rw [← algebraMap_eq, IsScalarTower.algebraMap_smul]
      rw [h1, h2]; exact compQ'.map_smul c x
    | add f₁ f₂ h₁ h₂ => intro x; simp [add_smul, map_add, h₁, h₂]
    | mul_X f a hf =>
      suffices hX : ∀ x, compQ' ((X a : S0) • x) = (X a : S0) • compQ' x by
        intro x; rw [mul_comm f (X a), mul_smul, hX, hf x, ← mul_smul]
      clear hf f; intro x
      induction x using Submodule.Quotient.induction_on with
      | H z =>
        induction z using induction_on with
        | h u s =>
          obtain ⟨k, hk⟩ := s.2
          have hs : s = ⟨PX ^ k, pMem PX k⟩ := Subtype.ext hk.symm; subst hs
          have heval_X : evalPoly k (X a * u) = ∑ β ∈ u.support.filter (fun β => ∀ b : Fin 6, β b < k),
                if (bCmp k β) a = 0 then 0
                else single (bCmp k β - single a 1) (coeff β u) := by
            simp only [hevalPoly_def]
            have hcoeff : ∀ γ : Fin 6 →₀ ℕ, coeff γ (X a * u) =
                if 1 ≤ γ a then coeff (γ - single a 1) u else 0 := fun γ => by
              rw [X, coeff_monomial_mul']
              by_cases h1 : 1 ≤ γ a
              · have hle1 : single a 1 ≤ γ := fun b => by
                  by_cases hb : b = a
                  · subst hb; simpa using h1
                  · simp [single_apply, Ne.symm hb]
                rw [if_pos hle1, if_pos h1, one_mul]
              · rw [if_neg (fun h => h1 (by simpa using h a)), if_neg h1]
            let good := (u.support.filter (fun β => ∀ b : Fin 6, β b < k)).filter
              (fun β => (bCmp k β) a ≠ 0)
            have hite_flip : ∀ β : Fin 6 →₀ ℕ, (if bCmp k β a = 0 then (0 : (Fin 6 →₀ ℕ) →₀ ℚ)
                 else single (bCmp k β - single a 1) (coeff β u)) =
                (if ¬ bCmp k β a = 0 then
                  single (bCmp k β - single a 1) (coeff β u)
                 else 0) := fun β => by
                by_cases h : bCmp k β a = 0
                · rw [if_pos h, if_neg (not_not.mpr h)]
                · rw [if_neg h, if_pos h]
            simp_rw [hite_flip]; conv_rhs => rw [← sum_filter]
            change _ = ∑ β ∈ good, _
            refine sum_bij'
              (fun γ _ => γ - single a 1)
              (fun β _ => β + single a 1)
              (fun γ hγ => by
                obtain ⟨hγs, hlt⟩ := mem_filter.mp hγ
                have hne := mem_support_iff.mp hγs
                rw [hcoeff] at hne; split_ifs at hne with h1
                · refine mem_filter.mpr ⟨mem_filter.mpr
                    ⟨mem_support_iff.mpr hne, fun b => by
                      have hb1 := hlt b; by_cases hb : b = a
                      · subst hb; simp [tsub_apply]; omega
                      · simp [tsub_apply, single_apply, Ne.symm hb]; omega⟩, ?_⟩
                  have ha1 := hlt a; simp [bCmp, tsub_apply]; omega
                · exact absurd rfl hne)
              (fun β hβ => by
                obtain ⟨hβf, hba⟩ := mem_filter.mp hβ
                obtain ⟨hβs, hlt⟩ := mem_filter.mp hβf
                have hba' : k - 1 - β a ≠ 0 := by simpa [bCmp] using hba
                refine mem_filter.mpr ⟨mem_support_iff.mpr ?_, fun b => by
                  have hb1 := hlt b; by_cases hb : b = a
                  · subst hb; simp; omega
                  · simp [single_apply, Ne.symm hb, hb1]⟩
                rw [hcoeff, if_pos (by simp), add_tsub_cancel_right]; exact mem_support_iff.mp hβs)
              (fun γ hγ => by
                have hne := mem_support_iff.mp (mem_filter.mp hγ).1
                rw [hcoeff] at hne; split_ifs at hne with h1
                · ext b; by_cases hb : b = a
                  · subst hb; simp [tsub_apply]; omega
                  · simp [tsub_apply, single_apply, Ne.symm hb]
                · exact absurd rfl hne)
              (fun β _ => add_tsub_cancel_right _ _)
              (fun γ hγ => by
                obtain ⟨hγs, hlt⟩ := mem_filter.mp hγ
                have hne := mem_support_iff.mp hγs
                rw [hcoeff] at hne; split_ifs at hne with h1
                · rw [hcoeff, if_pos h1]; congr 1; ext b
                  have hb1 := hlt b; by_cases hb : b = a
                  · subst hb; simp [bCmp, tsub_apply]; omega
                  · simp [bCmp, tsub_apply, single_apply, Ne.symm hb]
                · exact absurd rfl hne)
          have hsmx : (X a : S0) •
              (Submodule.Quotient.mk (LocalizedModule.mk u ⟨PX ^ k, pMem PX k⟩) :
                TopCech (X : Fin 6 → S0) S0) =
              Submodule.Quotient.mk (LocalizedModule.mk (X a * u) ⟨PX ^ k, pMem PX k⟩) := by
            rw [← mk_smul, smul'_mk, smul_eq_mul]
          rw [hsmx, hcompQ'_mk k (X a * u), hcompQ'_mk k u]
          rw [heval_X]; simp only [hevalPoly_def]; simp only [map_sum, smul_sum]
          refine sum_congr rfl fun β _ => ?_
          have hsm : ∀ (c : ℚ) (y : TopCech gD S0), (X a : S0) • (c • y) = c • ((X a : S0) • y) := fun c y => by
            rw [← IsScalarTower.algebraMap_smul S0 c y, ← IsScalarTower.algebraMap_smul S0 c (_ • y), smul_comm]
          simp only [hφD_single, hsm, hX_basisD]
          split_ifs <;> simp [hφD_single]
  exact ⟨LinearEquiv.ofBijective
    { toFun := compQ', map_add' := compQ'.map_add, map_smul' := hcomp_smul } hcomp'_bij⟩
def topCechVarsMin :
  TopCech (X : Fin 6 → S0) S0 ≃ₗ[S0] TopCech gD S0 :=
 Classical.choice neTopCechVarsMin
def topCechMin2Ent1 {R : Type} [CommRing R] [Algebra ℚ R]
  (A : Fin 2 → Fin 3 → R) :
  TopCech (minors2 A) R ≃ₗ[R] TopCech (entries1 A) R := by
 let ψ : S0 →ₐ[ℚ] R := aeval (entries1 A)
 let φ : S0 →+* R := ψ.toRingHom
 letI : Algebra S0 R := φ.toAlgebra
 have hE : φ ∘ (X : Fin 6 → S0) = entries1 A := by
  funext a; exact aeval_X (entries1 A) a
 have hD : φ ∘ gD = minors2 A := by
  funext j; fin_cases j <;>
   simp [φ, ψ, gD, minors2, gMat, entries1, map_sub, map_mul]
 let e1 : TopCech (minors2 A) R ≃ₗ[R] TensorProduct S0 R (TopCech gD S0) := hD ▸ topCechBaseChg S0 R gD
 let e2 : TopCech (entries1 A) R ≃ₗ[R]
   TensorProduct S0 R (TopCech (X : Fin 6 → S0) S0) :=
  hE ▸ topCechBaseChg S0 R (X : Fin 6 → S0)
 let eMid : TensorProduct S0 R (TopCech gD S0) ≃ₗ[R]
   TensorProduct S0 R (TopCech (X : Fin 6 → S0) S0) :=
  LinearEquiv.baseChange S0 R _ _ topCechVarsMin.symm
 exact e1.trans (eMid.trans e2.symm)
end Sec3B
section Sec4CM
open MvPowerSeries (HasSubst X coeff coeff_X coeff_monomial coeff_monomial_mul coeff_mul coeff_one coeff_subst constantCoeff constantCoeff_X isUnit_iff_constantCoeff monomial monomial_mul_monomial subst)
def minors2' {R : Type} [CommRing R] (A : Fin 2 → Fin 3 → R) : Fin 3 → R := ![A 0 1 * A 1 2 - A 0 2 * A 1 1, A 0 2 * A 1 0 - A 0 0 * A 1 2, A 0 0 * A 1 1 - A 0 1 * A 1 0]
abbrev R7 : Type := MvS (Fin 7) ℚ
def cexM : Fin 2 → Fin 3 → R7
 | 0, 0 => X 6 * X 0
 | 0, 1 => X 2
 | 0, 2 => X 3
 | 1, 0 => X 6 * X 1
 | 1, 1 => X 4
 | 1, 2 => X 5
def cexI : Ideal R7 := Ideal.span (Set.range (minors2' cexM))
theorem psXMul {n : ℕ} (i : Fin n) (α : Fin n →₀ ℕ)
  (F : MvS (Fin n) ℚ) :
  coeff α (X i * F) =
   if 1 ≤ α i then coeff (α - single i 1) F else 0 := by
 rw [MvPowerSeries.X_def, coeff_monomial_mul]
 by_cases h : 1 ≤ α i
 · have hle : single i 1 ≤ α := single_le_iff.mpr h
   rw [if_pos hle, if_pos h, one_mul]
 · have hnle : ¬ single i 1 ≤ α := fun hle => h (single_le_iff.mp hle)
   rw [if_neg hnle, if_neg h]
theorem cm4_2 {n : ℕ} (i : Fin n) :
  (X i : MvS (Fin n) ℚ) ≠ 0 := fun h =>
 one_ne_zero (by
  have hc := congrArg (coeff (single i 1)) h
  rwa [coeff_X, if_pos rfl, map_zero] at hc)
theorem cm4_3 {n : ℕ} (α β : Fin n →₀ ℕ) (a b : ℚ) :
  (monomial α a * monomial β b : MvS (Fin n) ℚ) = monomial (α + β) (a * b) := monomial_mul_monomial α β a b
theorem cm4_4 {n : ℕ} (i : Fin n) :
  (monomial (single i 1) (1 : ℚ) : MvS (Fin n) ℚ) = X i := (MvPowerSeries.X_def i).symm
theorem cm4_5 {n : ℕ} (i : Fin n) (F : MvS (Fin n) ℚ) :
  (∀ α : Fin n →₀ ℕ, α i = 0 → coeff α F = 0) ↔
   F ∈ Ideal.span ({(X i : MvS (Fin n) ℚ)} : Set _) := by
 refine ⟨fun h => ?_, fun h α hα => ?_⟩
 · rw [mem_span_singleton]
   let G : MvS (Fin n) ℚ := fun β => coeff (β + single i 1) F
   refine ⟨G, ?_⟩
   ext α; rw [psXMul]
   by_cases ha : α i = 0
   · rw [if_neg (by omega), h α ha]
   · have h1 : 1 ≤ α i := by omega
     rw [if_pos h1]
     change _ = coeff (α - single i 1 + single i 1) F
     rw [tsub_add_cancel_of_le (single_le_iff.mpr h1)]
 · obtain ⟨G, rfl⟩ := mem_span_singleton.mp h
   rw [psXMul, if_neg (by omega)]
theorem psMonMem {n k : ℕ} (μ : Fin k → (Fin n →₀ ℕ))
  (F : MvS (Fin n) ℚ) :
  F ∈ Ideal.span (Set.range fun j : Fin k => monomial (μ j) (1 : ℚ)) ↔
   ∀ α : Fin n →₀ ℕ, coeff α F ≠ 0 → ∃ j : Fin k, μ j ≤ α := by
 refine ⟨fun h => span_induction
  (p := fun F _ => ∀ α, coeff α F ≠ 0 → ∃ j, μ j ≤ α)
  (by rintro _ ⟨j, rfl⟩ α hα; rw [coeff_monomial] at hα
      split_ifs at hα with he; exact ⟨j, he.symm.le⟩; exact absurd rfl hα)
  (by simp)
  (fun f g _ _ hf hg α hα => by
   rw [map_add] at hα
   by_cases h1 : coeff α f = 0
   · exact hg α (by simpa [h1] using hα)
   · exact hf α h1)
  (fun r f _ hf α hα => by
   rw [smul_eq_mul, coeff_mul] at hα
   obtain ⟨p, hp, hne⟩ : ∃ p ∈ antidiagonal α, coeff p.1 r * coeff p.2 f ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (sum_eq_zero hall)
   obtain ⟨j, hj⟩ := hf p.2 (right_ne_zero_of_mul hne)
   exact ⟨j, le_trans hj (by rw [← mem_antidiagonal.mp hp]; exact le_add_left le_rfl)⟩) h,
  fun h => ?_⟩
 let pick (α : Fin n →₀ ℕ) (j : Fin k) : Prop := μ j ≤ α ∧ ∀ i : Fin k, i < j → ¬ μ i ≤ α
 let Q (j : Fin k) : MvS (Fin n) ℚ := fun β =>
  if pick (β + μ j) j then coeff (β + μ j) F else 0
 have heq : F = ∑ j : Fin k, Q j * monomial (μ j) 1 := by
  ext α; rw [map_sum]
  have hterm : ∀ j : Fin k, coeff α (Q j * monomial (μ j) 1) =
    if pick α j then coeff α F else 0 := fun j => by
   rw [mul_comm, coeff_monomial_mul]
   by_cases hle : μ j ≤ α
   · rw [if_pos hle, one_mul]
     change (if pick (α - μ j + μ j) j then _ else 0) = _
     rw [tsub_add_cancel_of_le hle]
   · rw [if_neg hle, if_neg (fun hp => hle hp.1)]
  simp only [hterm]
  by_cases hne : coeff α F = 0
  · simp [hne]
  · have hex := h α hne
    let j₀ : Fin k := Finset.min' (univ.filter fun j => μ j ≤ α)
     (let ⟨j, hj⟩ := hex; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩)
    let S0 := univ.filter (fun j : Fin k => μ j ≤ α)
    have hS0 : S0.Nonempty := let ⟨j, hj⟩ := hex; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
    have hp0 : pick α j₀ := ⟨(mem_filter.mp (Finset.min'_mem S0 hS0)).2, fun i hi hle =>
      not_le_of_gt hi (Finset.min'_le S0 i (mem_filter.mpr ⟨mem_univ i, hle⟩))⟩
    rw [sum_eq_single j₀ (fun j _ hnj => if_neg fun hp => by
     rcases lt_or_gt_of_ne hnj with hlt | hgt
     · exact hp0.2 j hlt hp.1
     · exact hp.2 j₀ hgt hp0.1) (fun h => absurd (mem_univ j₀) h), if_pos hp0]
 rw [heq]; exact Submodule.sum_mem _ fun j _ =>
  Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
theorem cm4_7 {n k : ℕ} (i : Fin n) (g : Fin k → MvS (Fin n) ℚ)
  (hg : ∀ (j : Fin k) (α : Fin n →₀ ℕ), α i ≠ 0 → coeff α (g j) = 0)
  {F : MvS (Fin n) ℚ}
  (hF : X i * F ∈ Ideal.span (Set.range g)) :
  F ∈ Ideal.span (Set.range g) := by
 let J := Ideal.span (Set.range g)
 let sl (m : ℕ) (H : MvS (Fin n) ℚ) : MvS (Fin n) ℚ := fun β =>
  if β i = 0 then coeff (β + single i m) H else 0
 have hsM : ∀ H ∈ J, ∀ m : ℕ, sl m H ∈ J := fun H hH => by
  refine span_induction (p := fun H _ => ∀ m, sl m H ∈ J)
   (by rintro _ ⟨j, rfl⟩ m
       by_cases hm : m = 0
       · subst hm
         have : sl 0 (g j) = g j := by
          ext β; change (if β i = 0 then _ else 0) = _
          by_cases hbi : β i = 0
          · rw [if_pos hbi]; simp
          · rw [if_neg hbi, hg j β hbi]
         rw [this]; exact Ideal.subset_span ⟨j, rfl⟩
       · have : sl m (g j) = 0 := by
          ext β; change (if β i = 0 then _ else 0) = 0
          split_ifs with hbi
          · exact hg j _ (by simp [hbi, hm])
          · rfl
         rw [this]; exact J.zero_mem)
   (fun m => by
    have : sl m 0 = 0 := by ext β; change (if _ then (0 : ℚ) else 0) = 0; simp
    rw [this]; exact J.zero_mem)
   (fun f₁ f₂ _ _ h₁ h₂ m => by
    have : sl m (f₁ + f₂) = sl m f₁ + sl m f₂ := by
     ext β; change (if _ then coeff _ (f₁ + f₂) else 0) = (if _ then _ else 0) + (if _ then _ else 0); split_ifs <;> simp
    rw [this]; exact J.add_mem (h₁ m) (h₂ m))
   (fun r f _ hf m => by
    have : sl m (r * f) = ∑ p ∈ antidiagonal m, sl p.1 r * sl p.2 f := by
     ext β; change (if β i = 0 then _ else 0) = coeff β (∑ p ∈ _, _)
     rw [map_sum]
     by_cases hbi : β i = 0
     · rw [if_pos hbi, coeff_mul]
       simp only [coeff_mul, sum_sigma']
       refine sum_bij'
        (fun q _ => ⟨(q.1 i, q.2 i), (q.1 - single i (q.1 i), q.2 - single i (q.2 i))⟩)
        (fun s _ => (s.2.1 + single i s.1.1, s.2.2 + single i s.1.2))
        (fun q hq => by
         have hqa := mem_antidiagonal.mp hq
         refine mem_sigma.mpr ⟨mem_antidiagonal.mpr (by
           have := congrArg (· i) hqa; simpa [hbi] using this),
          mem_antidiagonal.mpr ?_⟩
         ext l; have := congrArg (· l) hqa; by_cases hl : l = i <;> simp [hl, hbi] at this ⊢; omega)
        (fun s hs => by
         obtain ⟨h1, h2⟩ := mem_sigma.mp hs
         rw [mem_antidiagonal] at h1 h2 ⊢
         dsimp only
         rw [← h1, ← h2, single_add]; abel)
        (fun q _ => Prod.ext (by ext l; by_cases hl : l = i <;> simp [hl]) (by ext l; by_cases hl : l = i <;> simp [hl]))
        (fun s hs => by
         obtain ⟨_, h2⟩ := mem_sigma.mp hs
         have := congrArg (· i) (mem_antidiagonal.mp h2)
         have hs1 : s.2.1 i = 0 := by simp [hbi] at this; omega
         have hs2 : s.2.2 i = 0 := by simp [hbi] at this; omega
         exact Sigma.ext (Prod.ext (by simp [hs1]) (by simp [hs2]))
          (heq_of_eq (Prod.ext (by ext l; by_cases hl : l = i <;> simp [hl, hs1])
           (by ext l; by_cases hl : l = i <;> simp [hl, hs2]))))
        (fun q _ => by
         change _ = (if (q.1 - _) i = 0 then _ else 0) * (if (q.2 - _) i = 0 then _ else 0)
         rw [if_pos (by simp), if_pos (by simp)]; dsimp only
         have hq1 : q.1 - single i (q.1 i) + single i (q.1 i) = q.1 := by
          ext l; by_cases hl : l = i <;> simp [hl]
         have hq2 : q.2 - single i (q.2 i) + single i (q.2 i) = q.2 := by
          ext l; by_cases hl : l = i <;> simp [hl]
         rw [hq1, hq2])
     · rw [if_neg hbi]; symm; refine sum_eq_zero fun p _ => ?_
       rw [coeff_mul]; refine sum_eq_zero fun q hq => ?_
       have : q.1 i ≠ 0 ∨ q.2 i ≠ 0 := by
        have := congrArg (· i) (mem_antidiagonal.mp hq); simp at this; omega
       rcases this with h1 | h2
       · change (if q.1 i = 0 then _ else 0) * _ = 0; rw [if_neg h1, zero_mul]
       · change _ * (if q.2 i = 0 then _ else 0) = 0; rw [if_neg h2, mul_zero]
    rw [smul_eq_mul, this]; exact J.sum_mem fun p _ => J.mul_mem_left _ (hf p.2)) hH
 have hall : ∀ m : ℕ, sl m F ∈ J := fun m => by
  have h1 := hsM _ hF (m + 1)
  have heq : sl (m + 1) (X i * F) = sl m F := by
   ext β; change (if β i = 0 then coeff _ (X i * F) else 0) =
    if β i = 0 then _ else 0
   split_ifs with hbi
   · have hpos : 1 ≤ (β + single i (m + 1)) i := by simp [hbi]
     rw [psXMul, if_pos hpos, single_add, ← add_assoc, add_tsub_cancel_right]
   · rfl
  rwa [heq] at h1
 have hex_c : ∀ m : ℕ, ∃ a : Fin k → MvS (Fin n) ℚ, sl m F = ∑ j, a j * g j := fun m => by
  refine span_induction ?_ ?_ ?_ ?_ (hall m)
  · rintro _ ⟨j₀, rfl⟩; exact ⟨fun j => if j = j₀ then 1 else 0, by simp⟩
  · exact ⟨0, by simp⟩
  · rintro _ _ _ _ ⟨a₁, h₁⟩ ⟨a₂, h₂⟩
    exact ⟨a₁ + a₂, by simp [h₁, h₂, add_mul, sum_add_distrib]⟩
  · rintro r _ _ ⟨a, ha⟩
    exact ⟨fun j => r * a j, by simp [ha, smul_eq_mul, mul_sum, mul_assoc]⟩
 choose c hc using hex_c
 let A (j : Fin k) : MvS (Fin n) ℚ := fun α =>
  coeff (α - single i (α i)) (c (α i) j)
 have hF_eq : F = ∑ j : Fin k, A j * g j := by
  ext α; set m := α i; let β := α - single i m
  have hbi : β i = 0 := by simp [β, m]
  have hα : β + single i m = α := by ext l; by_cases hl : l = i <;> simp [β, m, hl]
  have h1 : coeff α F = coeff β (sl m F) := by
   change _ = if β i = 0 then _ else 0; rw [if_pos hbi, hα]
  rw [h1, hc m, map_sum, map_sum]; refine sum_congr rfl fun j _ => ?_
  rw [coeff_mul, coeff_mul]; symm
  rw [← sum_subset (Finset.filter_subset (fun q : (Fin n →₀ ℕ) × (Fin n →₀ ℕ) => q.2 i = 0)
   (antidiagonal α)) (fun q hq hnot => by
    rw [hg j q.2 (fun h => hnot (mem_filter.mpr ⟨hq, h⟩)), mul_zero])]
  refine sum_bij'
   (fun q _ => (q.1 - single i m, q.2))
   (fun p _ => (p.1 + single i m, p.2))
   (fun q hq => by
    obtain ⟨hqa, hq2⟩ := mem_filter.mp hq
    refine mem_antidiagonal.mpr ?_; ext l
    have := congrArg (· l) (mem_antidiagonal.mp hqa)
    by_cases hl : l = i
    · subst hl; simp [β, m, hq2] at this ⊢; omega
    · simp [β, hl] at this ⊢; exact this)
   (fun p hp => mem_filter.mpr ⟨mem_antidiagonal.mpr (by
     dsimp only; rw [← hα, ← mem_antidiagonal.mp hp]; abel),
    by have := congrArg (· i) (mem_antidiagonal.mp hp); dsimp only; simp [hbi] at this; omega⟩)
   (fun q hq => by
    obtain ⟨hqa, hq2⟩ := mem_filter.mp hq
    refine Prod.ext (by
     ext l; have := congrArg (· l) (mem_antidiagonal.mp hqa)
     by_cases hl : l = i
     · subst hl; simp [m, hq2] at this ⊢; omega
     · simp [hl]) rfl)
   (fun p _ => by simp)
   (fun q hq => by
    obtain ⟨hqa, hq2⟩ := mem_filter.mp hq
    have hq1 : q.1 i = m := by
     have := congrArg (· i) (mem_antidiagonal.mp hqa); simp [m, hq2] at this; omega
    change coeff (q.1 - single i (q.1 i)) (c (q.1 i) j) * _ = _
    rw [hq1])
 rw [hF_eq]; exact J.sum_mem fun j _ => J.mul_mem_left _ (Ideal.subset_span ⟨j, rfl⟩)
theorem cm4_8 {n : ℕ} (a b c d e : Fin n)
  (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
  {F : MvS (Fin n) ℚ}
  (hF : X e * F ∈
   Ideal.span ({X a * X d -
    X b * X c} : Set (MvS (Fin n) ℚ))) :
  F ∈ Ideal.span ({X a * X d -
   X b * X c} : Set (MvS (Fin n) ℚ)) := by
 obtain ⟨G, hG⟩ := mem_span_singleton.mp hF
 set det : MvS (Fin n) ℚ := X a * X d - X b * X c
 have hdiv : X e ∣ G := by
  rw [← mem_span_singleton, ← cm4_5 e]
  intro α hα
  let pr (H : MvS (Fin n) ℚ) : MvS (Fin n) ℚ := fun β =>
   if β e = 0 then coeff β H else 0
  have hpr_mul : pr G * pr det = 0 := by
   ext β; rw [map_zero, coeff_mul]
   by_cases hbe : β e = 0
   · have h1 : coeff β (G * det) = 0 := by
      rw [mul_comm, ← hG, psXMul, if_neg (by omega)]
     rw [← h1, coeff_mul]; refine sum_congr rfl fun p hp => ?_
     have := congrArg (· e) (mem_antidiagonal.mp hp)
     have h1e : p.1 e = 0 := by simp [hbe] at this; omega
     have h2e : p.2 e = 0 := by simp [hbe] at this; omega
     change (if p.1 e = 0 then _ else 0) * (if p.2 e = 0 then _ else 0) = _
     rw [if_pos h1e, if_pos h2e]
   · refine sum_eq_zero fun p hp => ?_
     have := congrArg (· e) (mem_antidiagonal.mp hp)
     have : p.1 e ≠ 0 ∨ p.2 e ≠ 0 := by simp at this; omega
     rcases this with h1 | h2
     · change (if p.1 e = 0 then _ else 0) * _ = 0; rw [if_neg h1, zero_mul]
     · change _ * (if p.2 e = 0 then _ else 0) = 0; rw [if_neg h2, mul_zero]
  have hdet_ne : pr det ≠ 0 := by
   by_cases h1 : e ≠ a ∧ e ≠ d
   · intro h0
     have hc := congrArg (coeff (single a 1 + single d 1)) h0
     change (if (single a 1 + single d 1 : Fin n →₀ ℕ) e = 0 then _ else 0) = 0 at hc
     rw [if_pos (by simp [h1.1, h1.2])] at hc
     simp only [det, map_sub] at hc
     rw [psXMul, if_pos (by simp), add_tsub_cancel_left, coeff_X, if_pos rfl, psXMul, if_neg (by simp [hab.symm, hbd.symm]), sub_zero] at hc
     exact one_ne_zero hc
   · have h2 : e ≠ b ∧ e ≠ c := by
      rcases not_and_or.mp h1 with h | h <;> simp only [not_ne_iff] at h <;> subst h
      · exact ⟨hab, hac⟩
      · exact ⟨hbd.symm, hcd.symm⟩
     intro h0
     have hc := congrArg (coeff (single b 1 + single c 1)) h0
     change (if (single b 1 + single c 1 : Fin n →₀ ℕ) e = 0 then _ else 0) = 0 at hc
     rw [if_pos (by simp [h2.1, h2.2])] at hc
     simp only [det, map_sub] at hc
     rw [psXMul, if_neg (by simp [hab, hac]), psXMul, if_pos (by simp), add_tsub_cancel_left, coeff_X, if_pos rfl, zero_sub, neg_eq_zero] at hc
     exact one_ne_zero hc
  have hG0 : pr G = 0 := (mul_eq_zero.mp hpr_mul).resolve_right hdet_ne
  have hc := congrArg (coeff α) hG0
  change (if α e = 0 then coeff α G else 0) = 0 at hc
  rwa [if_pos hα] at hc
 obtain ⟨H, rfl⟩ := hdiv
 refine mem_span_singleton.mpr ⟨H, ?_⟩
 exact mul_left_cancel₀ (cm4_2 e) (by rw [hG]; ring)
theorem cm4_9 (a b c d : Fin 7)
  (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
  (H : R7) :
  let u : Fin 7 →₀ ℕ := single a 1 + single b 1
  let v : Fin 7 →₀ ℕ := single c 1 + single d 1
  ∃ E Q : R7, H - E = (X a * X b -
    X c * X d) * Q ∧
   (∀ α : Fin 7 →₀ ℕ, coeff α E ≠ 0 → (α a = 0 ∨ α b = 0) ∧ ∃ r ≤ min (α c) (α d), coeff (α - r • v + r • u) H ≠ 0) := by
 intro u v
 let E : R7 := fun α => if α a = 0 ∨ α b = 0 then
  ∑ r ∈ range (min (α c) (α d) + 1), coeff (α - r • v + r • u) H else 0
 let Q : R7 := fun δ =>
  ∑ r ∈ range (min (δ c) (δ d) + 1), coeff (δ - r • v + (r + 1) • u) H
 have hpair : ∀ (i j : Fin 7), i ≠ j → ∀ (α : Fin 7 →₀ ℕ) (G : R7), coeff α (X i * X j * G) =
    if 1 ≤ α i ∧ 1 ≤ α j then
     coeff (α - (single i 1 + single j 1)) G else 0 := by
  intro i j hij α G
  rw [mul_assoc, psXMul]
  by_cases hi : 1 ≤ α i
  · rw [if_pos hi, psXMul]
    have hj_eq : (α - single i 1 : Fin 7 →₀ ℕ) j = α j := by
     simp [single_eq_of_ne hij.symm]
    rw [hj_eq, tsub_tsub]
    by_cases hj : 1 ≤ α j
    · rw [if_pos hj, if_pos ⟨hi, hj⟩]
    · rw [if_neg hj, if_neg (fun h => hj h.2)]
  · rw [if_neg hi, if_neg (fun h => hi h.1)]
 refine ⟨E, Q, ?_, fun α hne => ?_⟩
 · ext α
   let M := min (α c) (α d)
   let f (r : ℕ) : ℚ := coeff (α - r • v + r • u) H
   have hf0 : f 0 = coeff α H := by simp [f]
   have hsplit : ∑ r ∈ range (M + 1), f r = f 0 + ∑ r ∈ range M, f (r + 1) := (Finset.sum_range_succ' f M).trans (add_comm _ _)
   have h1 : coeff α (X a * X b * Q) =
     if α a = 0 ∨ α b = 0 then 0 else f 0 + ∑ r ∈ range M, f (r + 1) := by
    rw [hpair a b hab]
    by_cases h0 : α a = 0 ∨ α b = 0
    · rw [if_pos h0, if_neg (by rcases h0 with h | h <;> omega)]
    · have hpos : 1 ≤ α a ∧ 1 ≤ α b := by omega
      rw [if_neg h0, if_pos hpos, ← hsplit]
      have hM : min ((α - u : Fin 7 →₀ ℕ) c) ((α - u : Fin 7 →₀ ℕ) d) = M := by
       simp [u, M, hac.symm, had.symm, hbc.symm, hbd.symm]
      change ∑ r ∈ range (min ((α - u : Fin 7 →₀ ℕ) c) ((α - u : Fin 7 →₀ ℕ) d) + 1), coeff (α - u - r • v + (r + 1) • u) H = _
      rw [hM]; refine sum_congr rfl fun r _ => ?_
      have heq_exp : α - u - r • v + (r + 1) • u = α - r • v + r • u := by
       ext j
       by_cases hja : j = a
       · subst hja; simp [u, v, hab.symm, hac.symm, had.symm]; omega
       · by_cases hjb : j = b
         · subst hjb; simp [u, v, hab, hbc.symm, hbd.symm]; omega
         · simp [u, hja, hjb]
      exact congrArg (coeff · H) heq_exp
   have h2 : coeff α (X c * X d * Q) = ∑ r ∈ range M, f (r + 1) := by
    rw [hpair c d hcd]
    by_cases hpos : 1 ≤ α c ∧ 1 ≤ α d
    · rw [if_pos hpos]
      have hM : min ((α - v : Fin 7 →₀ ℕ) c) ((α - v : Fin 7 →₀ ℕ) d) + 1 = M := by
       have hc' : (α - v : Fin 7 →₀ ℕ) c = α c - 1 := by simp [v, hcd.symm]
       have hd' : (α - v : Fin 7 →₀ ℕ) d = α d - 1 := by simp [v, hcd]
       rw [hc', hd']; dsimp only [M]; omega
      change ∑ r ∈ range (min ((α - v : Fin 7 →₀ ℕ) c) ((α - v : Fin 7 →₀ ℕ) d) + 1), coeff (α - v - r • v + (r + 1) • u) H = _
      rw [hM]; refine sum_congr rfl fun r _ => ?_
      have heq_exp : α - v - r • v + (r + 1) • u = α - (r + 1) • v + (r + 1) • u := by
       ext j
       simp only [Finsupp.add_apply, tsub_apply, Finsupp.smul_apply, smul_eq_mul, add_mul, one_mul]; omega
      exact congrArg (coeff · H) heq_exp
    · have hM0 : M = 0 := by dsimp only [M]; omega
      rw [if_neg hpos, hM0, Finset.range_zero, sum_empty]
   rw [map_sub, sub_mul, map_sub, h1, h2]
   change coeff α H - (if α a = 0 ∨ α b = 0 then ∑ r ∈ range (M + 1), f r else 0) = _
   rw [hsplit, ← hf0]; split_ifs <;> ring
 · change (if α a = 0 ∨ α b = 0 then _ else 0) ≠ 0 at hne
   by_cases h0 : α a = 0 ∨ α b = 0
   · rw [if_pos h0] at hne
     obtain ⟨r, hr, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
     exact ⟨h0, r, Nat.lt_succ_iff.mp (mem_range.mp hr), hrne⟩
   · exact absurd (if_neg h0) hne
theorem cm4_10 {F : R7}
    (hF : X 3 * F ∈ Ideal.span
      (Set.range (minors2' (fun i j : _ =>
        (![![X 0, X 2, X 3], ![X 1, X 4, X 5]] :
          Fin 2 → Fin 3 → R7) i j)))) :
    F ∈ Ideal.span
      (Set.range (minors2' (fun i j : _ =>
        (![![X 0, X 2, X 3], ![X 1, X 4, X 5]] :
          Fin 2 → Fin 3 → R7) i j))) := by
  let P := Ideal.span (Set.range (minors2' (fun i j : _ =>
    (![![X 0, X 2, X 3], ![X 1, X 4, X 5]] :
      Fin 2 → Fin 3 → R7) i j)))
  have hm0 : X 2 * X 5 - X 3 * X 4 ∈ P := Ideal.subset_span ⟨0, rfl⟩
  have hm1 : X 3 * X 1 - X 0 * X 5 ∈ P := Ideal.subset_span ⟨1, rfl⟩
  have hm2 : X 0 * X 4 - X 2 * X 1 ∈ P := Ideal.subset_span ⟨2, rfl⟩
  let Y : Fin 6 → MvS (Fin 6) ℚ := X
  let g : Fin 7 → MvS (Fin 6) ℚ := ![Y 0 * Y 2, Y 1 * Y 2, Y 0 * Y 3, Y 0 * Y 4, Y 1 * Y 3, Y 1 * Y 4, Y 5]
  have hs : HasSubst g := MvPowerSeries.hasSubst_of_constantCoeff_zero fun j => by
    fin_cases j <;> simp [g, Y]
  let φ : R7 →ₐ[ℚ] MvS (Fin 6) ℚ := MvPowerSeries.substAlgHom hs
  have hφP : ∀ H ∈ P, φ H = 0 := fun H hH => span_induction
    (by rintro _ ⟨j, rfl⟩
        fin_cases j <;>
          (change φ (X _ * X _ -
              X _ * X _) = 0
           simp only [map_sub, map_mul, φ, MvPowerSeries.substAlgHom_X]
           dsimp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring))
    (map_zero φ) (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
    (fun r _ _ h => by rw [smul_eq_mul, map_mul, h, mul_zero]) hH
  have hφ3 : φ (X 3) ≠ 0 := by
    rw [show φ (X 3) = Y 0 * Y 4 from MvPowerSeries.substAlgHom_X hs 3]; exact mul_ne_zero (cm4_2 0) (cm4_2 4)
  have hφF : φ F = 0 := (mul_eq_zero.mp (by rw [← map_mul]; exact hφP _ hF)).resolve_left hφ3
  obtain ⟨F₁, Q₂, hE₁, hS₁⟩ := cm4_9 0 4 2 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) F
  obtain ⟨F₂, Q₁, hE₂, hS₂⟩ := cm4_9 0 5 3 1
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) F₁
  obtain ⟨F₃, Q₀, hE₃, hS₃⟩ := cm4_9 2 5 3 4
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) F₂
  have hdiffP : F - F₃ ∈ P := by
    have h1 : F - F₁ ∈ P := hE₁ ▸ P.mul_mem_right Q₂ hm2
    have h2 : F₁ - F₂ ∈ P := hE₂ ▸ ((show (X 0 * X 5 - X 3 * X 1) * Q₁ = -((X 3 * X 1 - X 0 * X 5) * Q₁) by ring) ▸
        P.neg_mem (P.mul_mem_right Q₁ hm1))
    have h3 : F₂ - F₃ ∈ P := hE₃ ▸ P.mul_mem_right Q₀ hm0
    have heq : F - F₃ = (F - F₁) + (F₁ - F₂) + (F₂ - F₃) := by abel
    exact heq ▸ P.add_mem (P.add_mem h1 h2) h3
  have hstd₃ : ∀ α : Fin 7 →₀ ℕ, coeff α F₃ ≠ 0 → (α 0 = 0 ∨ (α 4 = 0 ∧ α 5 = 0)) ∧ (α 2 = 0 ∨ α 5 = 0) := fun α hne => by
    obtain ⟨h25, r, _, hr⟩ := hS₃ α hne
    obtain ⟨h05, s, _, hs'⟩ := hS₂ _ hr
    obtain ⟨h04, _, _, _⟩ := hS₁ _ hs'
    simp only [Finsupp.add_apply, tsub_apply, Finsupp.smul_apply, single_apply, smul_eq_mul, isValue, ↓reduceIte, reduceEq, mul_one, mul_zero, add_zero, zero_add]
      at h05 h04
    exact ⟨by omega, h25⟩
  have hφF₃ : φ F₃ = 0 := by
    have := hφP _ hdiffP; rwa [map_sub, hφF, zero_sub, neg_eq_zero] at this
  have hF₃ : F₃ = 0 := by
    ext α₀; rw [map_zero]; by_contra hne
    let seg (α : Fin 7 →₀ ℕ) : Fin 6 →₀ ℕ := single 0 (α 0 + α 2 + α 3) + single 1 (α 1 + α 4 + α 5) + single 2 (α 0 + α 1) + single 3 (α 2 + α 4) + single 4 (α 3 + α 5) + single 5 (α 6)
    have hprod : ∀ α : Fin 7 →₀ ℕ, (∏ j : Fin 7, g j ^ α j) = monomial (seg α) (1 : ℚ) := fun α => by
      have hY : ∀ (i : Fin 6) (k : ℕ), Y i ^ k = monomial (single i k) 1 := by
        intro i k; induction k with
        | zero => simp [MvPowerSeries.monomial_zero_eq_C_apply]
        | succ k ih =>
          rw [pow_succ, ih, show Y i = monomial (single i 1) 1 from
            MvPowerSeries.X_def i, monomial_mul_monomial, one_mul,
            ← single_add]
      have h0 : g 0 ^ α 0 = monomial (single 0 (α 0) + single 2 (α 0)) 1 := by
        change (Y 0 * Y 2) ^ α 0 = _; rw [mul_pow, hY, hY, monomial_mul_monomial, one_mul]
      have h1 : g 1 ^ α 1 = monomial (single 1 (α 1) + single 2 (α 1)) 1 := by
        change (Y 1 * Y 2) ^ α 1 = _; rw [mul_pow, hY, hY, monomial_mul_monomial, one_mul]
      have h2 : g 2 ^ α 2 = monomial (single 0 (α 2) + single 3 (α 2)) 1 := by
        change (Y 0 * Y 3) ^ α 2 = _; rw [mul_pow, hY, hY, monomial_mul_monomial, one_mul]
      have h3 : g 3 ^ α 3 = monomial (single 0 (α 3) + single 4 (α 3)) 1 := by
        change (Y 0 * Y 4) ^ α 3 = _; rw [mul_pow, hY, hY, monomial_mul_monomial, one_mul]
      have h4 : g 4 ^ α 4 = monomial (single 1 (α 4) + single 3 (α 4)) 1 := by
        change (Y 1 * Y 3) ^ α 4 = _; rw [mul_pow, hY, hY, monomial_mul_monomial, one_mul]
      have h5 : g 5 ^ α 5 = monomial (single 1 (α 5) + single 4 (α 5)) 1 := by
        change (Y 1 * Y 4) ^ α 5 = _; rw [mul_pow, hY, hY, monomial_mul_monomial, one_mul]
      have h6 : g 6 ^ α 6 = monomial (single 5 (α 6)) 1 := hY 5 (α 6)
      rw [Fin.prod_univ_seven, h0, h1, h2, h3, h4, h5, h6]; simp only [monomial_mul_monomial, one_mul]
      congr 1; simp only [seg, single_add]; abel
    have hc : coeff (seg α₀) (subst g F₃) = 0 := by
      have h0 : coeff (seg α₀) (φ F₃) = 0 := by rw [hφF₃, map_zero]
      rwa [MvPowerSeries.coe_substAlgHom] at h0
    rw [coeff_subst hs, finsum_eq_single _ α₀] at hc
    · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hprod α₀, MvPowerSeries.coeff_monomial_same, smul_eq_mul, mul_one] at hc
      exact hne hc
    · intro α hα; by_cases hca : coeff α F₃ = 0
      · rw [hca, zero_smul]
      · rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hprod α, coeff_monomial, if_neg, smul_eq_mul, mul_zero]
        intro he; apply hα
        have hst := hstd₃ α hca; have hst₀ := hstd₃ α₀ hne
        have e0 : α 0 + α 2 + α 3 = α₀ 0 + α₀ 2 + α₀ 3 := by simpa [seg] using congrArg (· 0) he.symm
        have e1 : α 1 + α 4 + α 5 = α₀ 1 + α₀ 4 + α₀ 5 := by simpa [seg] using congrArg (· 1) he.symm
        have e2 : α 0 + α 1 = α₀ 0 + α₀ 1 := by simpa [seg] using congrArg (· 2) he.symm
        have e3 : α 2 + α 4 = α₀ 2 + α₀ 4 := by simpa [seg] using congrArg (· 3) he.symm
        have e4 : α 3 + α 5 = α₀ 3 + α₀ 5 := by simpa [seg] using congrArg (· 4) he.symm
        have e5 : α 6 = α₀ 6 := by simpa [seg] using congrArg (· 5) he.symm
        have h7 : α 0 = α₀ 0 ∧ α 1 = α₀ 1 ∧ α 2 = α₀ 2 ∧ α 3 = α₀ 3 ∧ α 4 = α₀ 4 ∧ α 5 = α₀ 5 ∧ α 6 = α₀ 6 := by omega
        ext j; fin_cases j <;> simp [h7]
  have hF : F - 0 ∈ P := hF₃ ▸ hdiffP
  rwa [sub_zero] at hF
theorem cm4_11 (S M : Type) [CommRing S] [AddCommGroup M] [Module S M] :
    IsRegular (R := S) M [] ↔ Nontrivial M :=
  ⟨fun h => not_subsingleton_iff_nontrivial.mp fun hs => h.2 (Subsingleton.elim _ _),
   fun _ => IsRegular.nil S M⟩
theorem cm4_12 {S : Type} [CommRing S] :
    ∀ (l : List S) {M N : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
      (f : M ≃ₗ[S] N),
      IsRegular M l ↔ IsRegular N l
  | [], M, N, _, _, _, _, f => by
    rw [cm4_11 S M, cm4_11 S N]; exact ⟨fun hM => by letI := hM; exact f.injective.nontrivial,
      fun hN => by letI := hN; exact f.symm.injective.nontrivial⟩
  | r :: l, M, N, _, _, _, _, f => by
    simp only [isRegular_cons_iff]
    have h1 : IsSMulRegular M r ↔ IsSMulRegular N r := ⟨fun h a b hab => f.symm.injective (h (by simpa [map_smul] using congrArg f.symm hab)),
       fun h a b hab => f.injective (h (by simpa [map_smul] using congrArg f hab))⟩
    let fq : QuotSMulTop r M ≃ₗ[S] QuotSMulTop r N := LinearEquiv.ofBijective
        (liftQ _ ((mkQ _).comp f.toLinearMap) (by
          rintro _ ⟨x, _, rfl⟩
          exact (mk_eq_zero _).mpr ⟨f x, trivial, (map_smul f r x).symm⟩))
        ⟨fun a b h => by
            induction a using Submodule.Quotient.induction_on with
            | H xa =>
              induction b using Submodule.Quotient.induction_on with
              | H xb =>
                rw [← sub_eq_zero, ← mk_sub, mk_eq_zero]
                have h0 : Submodule.Quotient.mk (f (xa - xb)) = (0 : QuotSMulTop r N) := by
                  simpa [map_sub, sub_eq_zero] using h
                obtain ⟨y, _, hy⟩ := (mk_eq_zero _).mp h0
                exact ⟨f.symm y, trivial, f.injective (by simpa [map_smul] using hy)⟩,
          fun z => by
            induction z using Submodule.Quotient.induction_on with
            | H y => exact ⟨Submodule.Quotient.mk (f.symm y), by simp⟩⟩
    exact and_congr h1 (cm4_12 l fq)
set_option maxHeartbeats 800000 in
theorem cexIsCM : IsCohenMacaulayRing (R7 ⧸ cexI) := by
  let X : Fin 7 → R7 := X
  let rs : List R7 := [X 3, X 4, X 0 - X 5, X 1 - X 2, X 6 - X 2 - X 5]
  let Q := R7 ⧸ cexI
  let rsQ : List Q := rs.map (Ideal.Quotient.mk cexI)
  have hstep : ∀ (I : Ideal R7) (r : R7) (l : List R7), (∀ x : R7, r * x ∈ I → x ∈ I) → IsRegular (R7 ⧸ (I ⊔ Ideal.span ({r} : Set R7)))
        (l.map (Ideal.Quotient.mk (I ⊔ Ideal.span ({r} : Set R7)))) →
      IsRegular (R7 ⧸ I) (r :: l) := fun I r l h1 h2 => by
    rw [isRegular_cons_iff]
    refine ⟨fun q₁ q₂ hq => ?_, ?_⟩
    · obtain ⟨x₁, rfl⟩ := mk_surjective q₁
      obtain ⟨x₂, rfl⟩ := mk_surjective q₂
      rw [← sub_eq_zero, ← map_sub, eq_zero_iff_mem]; exact h1 _ (eq_zero_iff_mem.mp (by
        rw [mul_sub, map_sub]; exact sub_eq_zero.mpr hq))
    · let J := I ⊔ Ideal.span ({r} : Set R7)
      let e : QuotSMulTop r (R7 ⧸ I) ≃ₗ[R7] (R7 ⧸ J) := LinearEquiv.ofBijective
          (liftQ _
            { toFun := Ideal.Quotient.factor (le_sup_left : I ≤ J)
              map_add' := map_add _
              map_smul' := fun a q => by
                obtain ⟨x, rfl⟩ := mk_surjective q; rfl }
            (by rintro _ ⟨q, _, rfl⟩; obtain ⟨x, rfl⟩ := mk_surjective q
                exact eq_zero_iff_mem.mpr
                  (Submodule.mem_sup_right (Ideal.mul_mem_right x _ (Ideal.subset_span rfl)))))
          ⟨fun a b hab => by
              induction a using Submodule.Quotient.induction_on with
              | H qa =>
                induction b using Submodule.Quotient.induction_on with
                | H qb =>
                  obtain ⟨xa, rfl⟩ := mk_surjective qa
                  obtain ⟨xb, rfl⟩ := mk_surjective qb
                  rw [← sub_eq_zero, ← mk_sub, mk_eq_zero]
                  obtain ⟨u, hu, v, hv, huv⟩ := mem_sup.mp
                    (eq_zero_iff_mem.mp (by
                      change Ideal.Quotient.mk J xa - Ideal.Quotient.mk J xb = 0
                      exact sub_eq_zero.mpr hab))
                  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv
                  exact ⟨Ideal.Quotient.mk I c, trivial, by
                    change Ideal.Quotient.mk I (r * c) = Ideal.Quotient.mk I (xa - xb)
                    have heq : xa - xb = u + r * c := huv.symm
                    rw [heq, map_add, eq_zero_iff_mem.mpr hu, zero_add]⟩,
            fun z => by obtain ⟨x, rfl⟩ := mk_surjective z
                        exact ⟨Submodule.Quotient.mk (Ideal.Quotient.mk I x), rfl⟩⟩
      have hres : ∀ (M : Type) [AddCommGroup M] [Module (R7 ⧸ J) M] (ll : List R7), letI : Module R7 M := Module.compHom M (Ideal.Quotient.mk J)
          IsRegular M (ll.map (Ideal.Quotient.mk J)) → IsRegular (R := R7) M ll := by
        intro M _ _ ll; induction ll generalizing M with
        | nil =>
          letI : Module R7 M := Module.compHom M (Ideal.Quotient.mk J)
          intro h; have _ := (cm4_11 (R7 ⧸ J) M).mp h
          exact (cm4_11 R7 M).mpr inferInstance
        | cons a ll ih =>
          intro h; rw [List.map_cons, isRegular_cons_iff] at h
          letI : Module R7 M := Module.compHom M (Ideal.Quotient.mk J)
          rw [isRegular_cons_iff]; exact ⟨h.1, ih (QuotSMulTop (Ideal.Quotient.mk J a) M) h.2⟩
      exact (cm4_12 l e).mpr (hres (R7 ⧸ J) l h2)
  have htoQ : ∀ (I : Ideal R7) (ll : List R7), IsRegular (R := R7) (R7 ⧸ I) ll → IsRegular (R := R7 ⧸ I) (R7 ⧸ I) (ll.map (Ideal.Quotient.mk I)) := by
    intro I ll
    have : ∀ (M : Type) [AddCommGroup M] [Module (R7 ⧸ I) M] (l : List R7), letI : Module R7 M := Module.compHom M (Ideal.Quotient.mk I)
        IsRegular (R := R7) M l → IsRegular (R := R7 ⧸ I) M (l.map (Ideal.Quotient.mk I)) := by
      intro M _ _ l; induction l generalizing M with
      | nil =>
        letI : Module R7 M := Module.compHom M (Ideal.Quotient.mk I)
        intro h; have _ := (cm4_11 R7 M).mp h
        exact (cm4_11 (R7 ⧸ I) M).mpr inferInstance
      | cons a l ih =>
        letI : Module R7 M := Module.compHom M (Ideal.Quotient.mk I)
        intro h; rw [isRegular_cons_iff] at h; rw [List.map_cons, isRegular_cons_iff]; exact ⟨h.1, ih (QuotSMulTop (Ideal.Quotient.mk I a) M) h.2⟩
    exact this (R7 ⧸ I) ll
  have hlinAut : ∀ (i j₀ : Fin 7), j₀ ≠ i →
      let f := X j₀
      ∃ σ : R7 ≃+* R7, (∀ j : Fin 7, σ (X j) = if j = i then X i + f else X j) ∧ (∀ j : Fin 7, σ.symm (X j) = if j = i then X i - f else X j) := by
    intro i j₀ hji f
    have hnil : ∀ g : Fin 7 → R7, (∀ j, constantCoeff (g j) = 0) → HasSubst g := fun g hg =>
      MvPowerSeries.hasSubst_of_constantCoeff_zero hg
    have hf0 : constantCoeff f = 0 := constantCoeff_X j₀
    let g1 : Fin 7 → R7 := fun j => if j = i then X i + f else X j
    let g2 : Fin 7 → R7 := fun j => if j = i then X i - f else X j
    have hccX : ∀ j : Fin 7, constantCoeff (X j) = 0 := fun j =>
      constantCoeff_X j
    have hs1 : HasSubst g1 := hnil g1 fun j => by
      dsimp only [g1]; split_ifs <;> simp [hccX, hf0]
    have hs2 : HasSubst g2 := hnil g2 fun j => by
      dsimp only [g2]; split_ifs <;> simp [hccX, hf0]
    have hfix : ∀ (g : Fin 7 → R7) (hs : HasSubst g), (∀ j ≠ i, g j = X j) → MvPowerSeries.substAlgHom hs f = f := fun g hs hg => by
      change MvPowerSeries.substAlgHom hs (X j₀) = X j₀; rw [MvPowerSeries.substAlgHom_X, hg j₀ hji]
    let φ1 : R7 →+* R7 := (MvPowerSeries.substAlgHom (R := ℚ) hs1).toRingHom
    let φ2 : R7 →+* R7 := (MvPowerSeries.substAlgHom (R := ℚ) hs2).toRingHom
    have hc1 : ∀ F : R7, φ2 (φ1 F) = F := fun F => by
      have hid : ∀ j : Fin 7, MvPowerSeries.substAlgHom (R := ℚ) hs2 (g1 j) = X j := fun j => by
        dsimp only [g1]; split_ifs with hj
        · rw [map_add, MvPowerSeries.substAlgHom_X, hfix g2 hs2 (fun l hl => if_neg hl)]
          simp [g2, hj]
        · rw [MvPowerSeries.substAlgHom_X]; simp [g2, hj]
      have hcomp : subst g2 (subst g1 F) = F := by
        rw [MvPowerSeries.subst_comp_subst_apply hs1 hs2 F,
          show (fun j => subst g2 (g1 j)) = X from funext fun j => by
            rw [← MvPowerSeries.coe_substAlgHom hs2]; exact hid j,
          ← MvPowerSeries.map_algebraMap_eq_subst_X (S := ℚ)]
        ext α; simp
      simpa only [φ1, φ2, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom] using hcomp
    have hc2 : ∀ F : R7, φ1 (φ2 F) = F := fun F => by
      have hid : ∀ j : Fin 7, MvPowerSeries.substAlgHom (R := ℚ) hs1 (g2 j) = X j := fun j => by
        dsimp only [g2]; split_ifs with hj
        · rw [map_sub, MvPowerSeries.substAlgHom_X, hfix g1 hs1 (fun l hl => if_neg hl)]
          simp [g1, hj]
        · rw [MvPowerSeries.substAlgHom_X]; simp [g1, hj]
      have hcomp : subst g1 (subst g2 F) = F := by
        rw [MvPowerSeries.subst_comp_subst_apply hs2 hs1 F,
          show (fun j => subst g1 (g2 j)) = X from funext fun j => by
            rw [← MvPowerSeries.coe_substAlgHom hs1]; exact hid j,
          ← MvPowerSeries.map_algebraMap_eq_subst_X (S := ℚ)]
        ext α; simp
      simpa only [φ1, φ2, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.coe_substAlgHom] using hcomp
    exact ⟨{ toFun := φ1, invFun := φ2, left_inv := hc1, right_inv := hc2,
             map_mul' := φ1.map_mul, map_add' := φ1.map_add },
      fun j => MvPowerSeries.substAlgHom_X hs1 j,
      fun j => MvPowerSeries.substAlgHom_X hs2 j⟩
  let I0 : Ideal R7 := cexI
  have hI0 : I0 = Ideal.span ({X 2 * X 5 - X 3 * X 4, X 6 * (X 3 * X 1 - X 0 * X 5), X 6 * (X 0 * X 4 - X 2 * X 1)} : Set R7) := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_; rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Ideal.subset_span (Or.inl rfl)
      · exact Ideal.subset_span (Or.inr (Or.inl (by simp [minors2', cexM, X]; ring)))
      · exact Ideal.subset_span (Or.inr (Or.inr (by simp [minors2', cexM, X]; ring)))
    · refine Ideal.span_le.mpr ?_; rintro _ (rfl | rfl | rfl)
      · exact Ideal.subset_span ⟨0, rfl⟩
      · exact Ideal.subset_span ⟨1, by simp [minors2', cexM, X]; ring⟩
      · exact Ideal.subset_span ⟨2, by simp [minors2', cexM, X]; ring⟩
  have hreg1 : ∀ x : R7, X 3 * x ∈ I0 → x ∈ I0 := fun x hx => by
    let Pext : Ideal R7 := Ideal.span (Set.range (minors2'
      (![![X 0, X 2, X 3], ![X 1, X 4, X 5]] : Fin 2 → Fin 3 → R7)))
    let Qz : Ideal R7 := Ideal.span ({X 2 * X 5 - X 3 * X 4, X 6} : Set R7)
    have hsubP : I0 ≤ Pext := by
      rw [hI0]; refine Ideal.span_le.mpr ?_; rintro _ (rfl | rfl | rfl)
      · exact Ideal.subset_span ⟨0, rfl⟩
      · exact Pext.mul_mem_left _ (Ideal.subset_span ⟨1, rfl⟩)
      · exact Pext.mul_mem_left _ (Ideal.subset_span ⟨2, rfl⟩)
    have hsubQ : I0 ≤ Qz := by
      rw [hI0]; refine Ideal.span_le.mpr ?_; rintro _ (rfl | rfl | rfl)
      · exact Ideal.subset_span (Or.inl rfl)
      · exact Qz.mul_mem_right _ (Ideal.subset_span (Or.inr rfl))
      · exact Qz.mul_mem_right _ (Ideal.subset_span (Or.inr rfl))
    have hxP : x ∈ Pext := cm4_10 (hsubP hx)
    have hxQ : x ∈ Qz := by
      have hQsplit : ∀ y : R7, y ∈ Qz ↔
          (fun α : Fin 7 →₀ ℕ => if α 6 = 0 then coeff α y else 0 : R7) ∈
            Ideal.span ({X 2 * X 5 - X 3 * X 4} : Set R7) := by
        let k6 : R7 →+* R7 :=
          { toFun := fun y α => if α 6 = 0 then coeff α y else 0
            map_zero' := by ext α; change (if _ then (0 : ℚ) else 0) = 0; simp
            map_one' := by
              ext α; change (if α 6 = 0 then coeff α 1 else 0) = coeff α 1
              split_ifs with h; · rfl
              · symm; rw [coeff_one, if_neg]; rintro rfl; exact h rfl
            map_add' := fun a b => by
              ext α
              change (if α 6 = 0 then coeff α (a + b) else 0) = (if α 6 = 0 then coeff α a else 0) + (if α 6 = 0 then coeff α b else 0)
              split_ifs <;> simp
            map_mul' := fun a b => by
              let ka : R7 := fun β => if β 6 = 0 then coeff β a else 0
              let kb : R7 := fun β => if β 6 = 0 then coeff β b else 0
              ext α; change (if α 6 = 0 then coeff α (a * b) else 0) = coeff α (ka * kb)
              rw [coeff_mul, coeff_mul]
              by_cases h6 : α 6 = 0
              · rw [if_pos h6]; refine sum_congr rfl fun p hp => ?_
                have := congrArg (· 6) (mem_antidiagonal.mp hp)
                have h1 : p.1 6 = 0 := by simp [h6] at this; omega
                have h2 : p.2 6 = 0 := by simp [h6] at this; omega
                change _ = (if p.1 6 = 0 then _ else 0) * (if p.2 6 = 0 then _ else 0)
                rw [if_pos h1, if_pos h2]
              · rw [if_neg h6]; symm; refine sum_eq_zero fun p hp => ?_
                have := congrArg (· 6) (mem_antidiagonal.mp hp)
                have : p.1 6 ≠ 0 ∨ p.2 6 ≠ 0 := by simp at this; omega
                rcases this with h1 | h2
                · change (if p.1 6 = 0 then _ else 0) * _ = 0; rw [if_neg h1, zero_mul]
                · change _ * (if p.2 6 = 0 then _ else 0) = 0; rw [if_neg h2, mul_zero] }
        have hk6_fix : ∀ j : Fin 7, j ≠ 6 → k6 (X j) = X j := fun j hj => by
          ext α; change (if α 6 = 0 then _ else 0) = _; split_ifs with h6
          · rfl
          · symm; rw [coeff_X, if_neg]; rintro rfl; simp [hj.symm] at h6
        have hk6_6 : k6 (X 6) = 0 := by
          ext α; change (if α 6 = 0 then _ else 0) = 0; split_ifs with h6
          · rw [coeff_X, if_neg]; rintro rfl; simp at h6
          · rfl
        have hk6_d : k6 (X 2 * X 5 - X 3 * X 4) = X 2 * X 5 - X 3 * X 4 := by
          simp [map_sub, map_mul, hk6_fix 2 (by omega), hk6_fix 5 (by omega), hk6_fix 3 (by omega), hk6_fix 4 (by omega)]
        intro y; refine ⟨fun h => span_induction (p := fun y _ => k6 y ∈ _)
          (by rintro _ (rfl | rfl)
              · rw [hk6_d]; exact Ideal.subset_span rfl
              · rw [hk6_6]; exact Submodule.zero_mem _)
          (by simp) (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
          (fun r _ _ h => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ h) h,
          fun h => ?_⟩
        have hdiff : y - k6 y ∈ Ideal.span ({X 6} : Set R7) := by
          rw [← cm4_5 6]; intro α h6
          rw [map_sub]; change _ - (if α 6 = 0 then _ else 0) = 0; rw [if_pos h6, sub_self]
        have : y = k6 y + (y - k6 y) := by abel
        rw [this]; exact Qz.add_mem
          (Ideal.span_mono (singleton_subset_iff.mpr (by simp)) h)
          (Ideal.span_mono (singleton_subset_iff.mpr (by simp)) hdiff)
      let k6_3x : R7 := fun α => if α 6 = 0 then coeff α (X 3 * x) else 0
      let k6_x : R7 := fun α => if α 6 = 0 then coeff α x else 0
      have h1 : k6_3x ∈ Ideal.span ({X 2 * X 5 - X 3 * X 4} : Set R7) := (hQsplit (X 3 * x)).mp (hsubQ hx)
      have hmul3 : k6_3x = X 3 * k6_x := by
        ext α; change (if α 6 = 0 then _ else 0) = _; rw [psXMul, psXMul]
        by_cases h6 : α 6 = 0
        · rw [if_pos h6]; split_ifs with h3
          · change _ = if (α - single 3 1 : Fin 7 →₀ ℕ) 6 = 0 then _ else 0
            rw [if_pos (by simp [h6])]
          · rfl
        · rw [if_neg h6]; split_ifs with h3
          · change 0 = if (α - single 3 1 : Fin 7 →₀ ℕ) 6 = 0 then _ else 0
            rw [if_neg (by simp [h6])]
          · rfl
      rw [hmul3] at h1; exact (hQsplit x).mpr (cm4_8 2 3 4 5 3
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1)
    have hQz_eq : Qz = Ideal.span ({X 2 * X 5 - X 3 * X 4} : Set R7) ⊔ Ideal.span ({X 6} : Set R7) := by
      rw [← Ideal.span_union]; congr 1
    rw [hQz_eq] at hxQ
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hxQ
    have huI : u ∈ I0 := by
      rw [hI0]; exact Ideal.span_mono (singleton_subset_iff.mpr (by simp)) hu
    obtain ⟨w, rfl⟩ := mem_span_singleton.mp hv
    have hzwP : X 6 * w ∈ Pext := by
      have := Pext.sub_mem hxP (hsubP huI); rwa [add_sub_cancel_left] at this
    have hwP : w ∈ Pext := cm4_7 6 _ (fun j α h6 => by
      have hno6 : ∀ a b : Fin 7, a ≠ 6 → b ≠ 6 → coeff α (X a * X b) = 0 := by
        intro a b ha hb; rw [psXMul]; split_ifs with h
        · rw [coeff_X, if_neg]; intro he
          have := congrArg (· 6) he; simp [h6, ha.symm, hb.symm] at this
        · rfl
      fin_cases j <;> (change coeff α (X _ * X _ - X _ * X _) = 0; rw [map_sub, hno6 _ _ (by omega) (by omega), hno6 _ _ (by omega) (by omega), sub_zero])) hzwP
    have hzwI : X 6 * w ∈ I0 := by
      refine span_induction (p := fun w _ => X 6 * w ∈ I0)
        (by rintro _ ⟨j, rfl⟩; rw [hI0]; fin_cases j
            · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl rfl))
            · exact Ideal.subset_span (Or.inr (Or.inl rfl))
            · exact Ideal.subset_span (Or.inr (Or.inr rfl)))
        (by simp) (fun _ _ _ _ h₁ h₂ => by rw [mul_add]; exact I0.add_mem h₁ h₂)
        (fun r a _ ha => by rw [smul_eq_mul, mul_left_comm]; exact I0.mul_mem_left r ha) hwP
    exact I0.add_mem huI hzwI
  let I1 := I0 ⊔ Ideal.span ({X 3} : Set R7)
  have hI1 : I1 = Ideal.span ({X 3, X 2 * X 5, X 6 * X 0 * X 5, X 6 * (X 0 * X 4 - X 2 * X 1)} : Set R7) := by
    change I0 ⊔ _ = _; rw [hI0, ← Ideal.span_union]; apply le_antisymm <;> (refine Ideal.span_le.mpr ?_)
    · rintro _ ((rfl | rfl | rfl) | rfl)
      · have : X 2 * X 5 - X 3 * X 4 = X 2 * X 5 - X 4 * X 3 := by ring
        rw [this]; exact sub_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · have : X 6 * (X 3 * X 1 - X 0 * X 5) = (X 6 * X 1) * X 3 - X 6 * X 0 * X 5 := by ring
        rw [this]; exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.subset_span (by simp))
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
    · rintro _ (rfl | rfl | rfl | rfl)
      · exact Ideal.subset_span (Or.inr rfl)
      · have h25eq : X 2 * X 5 = (X 2 * X 5 - X 3 * X 4) + X 4 * X 3 := by ring
        have hm0' : X 2 * X 5 - X 3 * X 4 ∈
            ({X 2 * X 5 - X 3 * X 4, X 6 * (X 3 * X 1 - X 0 * X 5), X 6 * (X 0 * X 4 - X 2 * X 1)} : Set R7) ∪ {X 3} := Or.inl (Set.mem_insert _ _)
        have hsum_mem : (X 2 * X 5 - X 3 * X 4) + X 4 * X 3 ∈
            Ideal.span (({X 2 * X 5 - X 3 * X 4, X 6 * (X 3 * X 1 - X 0 * X 5), X 6 * (X 0 * X 4 - X 2 * X 1)} : Set R7) ∪ {X 3}) :=
          add_mem (Ideal.subset_span hm0')
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inr rfl)))
        rwa [← h25eq] at hsum_mem
      · have : X 6 * X 0 * X 5 = (X 6 * X 1) * X 3 - X 6 * (X 3 * X 1 - X 0 * X 5) := by ring
        rw [this]; exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.subset_span (by simp))
      · exact Ideal.subset_span (by simp)
  have hmon_var_reg : ∀ (i : Fin 7) {k : ℕ} (μ : Fin k → (Fin 7 →₀ ℕ)), (∀ j : Fin k, μ j i = 0) → ∀ x : R7, X i * x ∈ Ideal.span (Set.range fun j => monomial (μ j) (1 : ℚ)) →
        x ∈ Ideal.span (Set.range fun j => monomial (μ j) (1 : ℚ)) := by
    intro i k μ hμ x hx
    rw [psMonMem] at hx ⊢
    intro α hα
    have hne : coeff (α + single i 1) (X i * x) ≠ 0 := by
      rwa [psXMul, if_pos (by simp), add_tsub_cancel_right]
    obtain ⟨j, hj⟩ := hx _ hne
    exact ⟨j, fun l => by
      have hjl : μ j l ≤ α l + (single i 1 : Fin 7 →₀ ℕ) l := hj l
      by_cases hl : l = i
      · subst hl; simp [hμ j]
      · rwa [single_eq_of_ne hl, add_zero] at hjl⟩
  have hpair_eq_mon : ∀ a : Fin 7, (X a : R7) = monomial (single a 1) 1 :=
    fun a => (cm4_4 a).symm
  have hreg2 : ∀ x : R7, X 4 * x ∈ I1 → x ∈ I1 := fun x hx => by
    let P1 : Ideal R7 := Ideal.span (Set.range fun j : Fin 3 =>
      monomial (single (![3, 2, 6] j) 1) (1 : ℚ))
    let P2 : Ideal R7 := Ideal.span (Set.range fun j : Fin 3 =>
      monomial (single (![3, 5, 6] j) 1) (1 : ℚ))
    let P3 : Ideal R7 := Ideal.span (Set.range fun j : Fin 3 =>
      monomial (single (![3, 2, 0] j) 1) (1 : ℚ))
    let P4 : Ideal R7 := Ideal.span ({X 3, X 5, X 0 * X 4 - X 2 * X 1} : Set R7)
    have hXmem : ∀ (a : Fin 7) (v : Fin 3 → Fin 7) (j : Fin 3), v j = a → X a ∈ Ideal.span (Set.range fun i : Fin 3 =>
          monomial (single (v i) 1) (1 : ℚ)) := fun a v j hj => by
      rw [hpair_eq_mon a, ← hj]; exact Ideal.subset_span ⟨j, rfl⟩
    have hs1 : I1 ≤ P1 := by
      rw [hI1]; refine Ideal.span_le.mpr ?_; rintro _ (rfl | rfl | rfl | rfl)
      · exact hXmem 3 _ 0 rfl
      · exact P1.mul_mem_right _ (hXmem 2 _ 1 rfl)
      · exact P1.mul_mem_right _ (P1.mul_mem_right _ (hXmem 6 _ 2 rfl))
      · exact P1.mul_mem_right _ (hXmem 6 _ 2 rfl)
    have hs2 : I1 ≤ P2 := by
      rw [hI1]; refine Ideal.span_le.mpr ?_; rintro _ (rfl | rfl | rfl | rfl)
      · exact hXmem 3 _ 0 rfl
      · exact P2.mul_mem_left _ (hXmem 5 _ 1 rfl)
      · exact P2.mul_mem_left _ (hXmem 5 _ 1 rfl)
      · exact P2.mul_mem_right _ (hXmem 6 _ 2 rfl)
    have hs3 : I1 ≤ P3 := by
      rw [hI1]; refine Ideal.span_le.mpr ?_; rintro _ (rfl | rfl | rfl | rfl)
      · exact hXmem 3 _ 0 rfl
      · exact P3.mul_mem_right _ (hXmem 2 _ 1 rfl)
      · exact P3.mul_mem_right _ (P3.mul_mem_left _ (hXmem 0 _ 2 rfl))
      · exact P3.mul_mem_left _ (P3.sub_mem (P3.mul_mem_right _ (hXmem 0 _ 2 rfl))
          (P3.mul_mem_right _ (hXmem 2 _ 1 rfl)))
    have hs4 : I1 ≤ P4 := by
      rw [hI1]; refine Ideal.span_le.mpr ?_; rintro _ (rfl | rfl | rfl | rfl)
      · exact Ideal.subset_span (Or.inl rfl)
      · exact P4.mul_mem_left _ (Ideal.subset_span (Or.inr (Or.inl rfl)))
      · exact P4.mul_mem_left _ (Ideal.subset_span (Or.inr (Or.inl rfl)))
      · exact P4.mul_mem_left _ (Ideal.subset_span (Or.inr (Or.inr rfl)))
    have hx1 : x ∈ P1 := hmon_var_reg 4 _ (fun j => by fin_cases j <;> simp) x (hs1 hx)
    have hx2 : x ∈ P2 := hmon_var_reg 4 _ (fun j => by fin_cases j <;> simp) x (hs2 hx)
    have hx3 : x ∈ P3 := hmon_var_reg 4 _ (fun j => by fin_cases j <;> simp) x (hs3 hx)
    have hP4_iff : ∀ y : R7, y ∈ P4 ↔
        (fun α : Fin 7 →₀ ℕ => if α 3 = 0 ∧ α 5 = 0 then coeff α y else 0 : R7) ∈
          Ideal.span ({X 0 * X 4 - X 2 * X 1} : Set R7) := by
      let k35 : R7 →+* R7 :=
        { toFun := fun y α => if α 3 = 0 ∧ α 5 = 0 then coeff α y else 0
          map_zero' := by ext α; change (if _ then (0 : ℚ) else 0) = 0; simp
          map_one' := by
            ext α; change (if α 3 = 0 ∧ α 5 = 0 then coeff α 1 else 0) = coeff α 1
            split_ifs with h; · rfl
            · symm; rw [coeff_one, if_neg]; rintro rfl; exact h ⟨rfl, rfl⟩
          map_add' := fun a b => by
            ext α
            change (if _ then coeff α (a + b) else 0) = (if _ then _ else 0) + (if _ then _ else 0)
            split_ifs <;> simp
          map_mul' := fun a b => by
            let ka : R7 := fun β => if β 3 = 0 ∧ β 5 = 0 then coeff β a else 0
            let kb : R7 := fun β => if β 3 = 0 ∧ β 5 = 0 then coeff β b else 0
            ext α; change (if α 3 = 0 ∧ α 5 = 0 then coeff α (a * b) else 0) = coeff α (ka * kb)
            rw [coeff_mul, coeff_mul]
            by_cases h : α 3 = 0 ∧ α 5 = 0
            · rw [if_pos h]; refine sum_congr rfl fun p hp => ?_
              have e3 := congrArg (· 3) (mem_antidiagonal.mp hp)
              have e5 := congrArg (· 5) (mem_antidiagonal.mp hp)
              simp only [Finsupp.add_apply, h.1, h.2] at e3 e5
              change _ = (if p.1 3 = 0 ∧ p.1 5 = 0 then _ else 0) * (if p.2 3 = 0 ∧ p.2 5 = 0 then _ else 0)
              rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
            · rw [if_neg h]; symm; refine sum_eq_zero fun p hp => ?_
              have e3 := congrArg (· 3) (mem_antidiagonal.mp hp)
              have e5 := congrArg (· 5) (mem_antidiagonal.mp hp)
              simp only [Finsupp.add_apply] at e3 e5
              by_cases h1 : p.1 3 = 0 ∧ p.1 5 = 0
              · have h2 : ¬(p.2 3 = 0 ∧ p.2 5 = 0) := by omega
                change coeff p.1 ka * (if p.2 3 = 0 ∧ p.2 5 = 0 then _ else 0) = 0
                rw [if_neg h2, mul_zero]
              · change (if p.1 3 = 0 ∧ p.1 5 = 0 then _ else 0) * coeff p.2 kb = 0
                rw [if_neg h1, zero_mul] }
      have hkX : ∀ j : Fin 7, k35 (X j) = if j = 3 ∨ j = 5 then 0 else X j := fun j => by
        ext α; change (if α 3 = 0 ∧ α 5 = 0 then coeff α (X j) else 0) = _
        by_cases hj : j = 3 ∨ j = 5
        · rw [if_pos hj, map_zero]; split_ifs with h
          · rw [coeff_X, if_neg]; rintro rfl; rcases hj with rfl | rfl <;> simp at h
          · rfl
        · rw [if_neg hj]; split_ifs with h
          · rfl
          · symm; rw [coeff_X, if_neg]; rintro rfl
            push Not at hj; exact h ⟨by simp [hj.1.symm], by simp [hj.2.symm]⟩
      intro y; refine ⟨fun h => span_induction (p := fun y _ => k35 y ∈ _)
        (by rintro _ (rfl | rfl | rfl)
            · simp [hkX 3]
            · simp [hkX 5]
            · have : k35 (X 0 * X 4 - X 2 * X 1) = X 0 * X 4 - X 2 * X 1 := by
                simp [map_sub, map_mul, hkX 0, hkX 4, hkX 2, hkX 1]
              rw [this]; exact Ideal.subset_span rfl)
        (by simp) (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun r _ _ h => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ h) h,
        fun h => ?_⟩
      have hd : y - k35 y ∈ Ideal.span ({X 3, X 5} : Set R7) := by
        have hsp : Ideal.span ({X 3, X 5} : Set R7) = Ideal.span (Set.range fun j : Fin 2 =>
            monomial (single (![3, 5] j) 1) (1 : ℚ)) := by
          apply le_antisymm <;> (refine Ideal.span_le.mpr ?_)
          · rintro _ (rfl | rfl)
            · rw [hpair_eq_mon 3]; exact Ideal.subset_span ⟨0, rfl⟩
            · rw [hpair_eq_mon 5]; exact Ideal.subset_span ⟨1, rfl⟩
          · rintro _ ⟨j, rfl⟩; fin_cases j <;> (dsimp; rw [← hpair_eq_mon]; exact Ideal.subset_span (by simp))
        rw [hsp, psMonMem]; intro α hne
        rw [map_sub] at hne; change _ - (if α 3 = 0 ∧ α 5 = 0 then _ else 0) ≠ 0 at hne
        by_cases h3 : 1 ≤ α 3
        · exact ⟨0, fun l => by by_cases hl : l = 3 <;> simp [hl]; omega⟩
        · have h5 : 1 ≤ α 5 := by
            by_contra h5; rw [if_pos ⟨by omega, by omega⟩, sub_self] at hne; exact hne rfl
          exact ⟨1, fun l => by by_cases hl : l = 5 <;> simp [hl]; omega⟩
      have : y = k35 y + (y - k35 y) := by abel
      rw [this]; exact P4.add_mem
        (Ideal.span_mono (by intro _ h'; simp at h'; simp [h']) h)
        (Ideal.span_mono (by rintro _ (rfl | rfl) <;> simp) hd)
    have hx4 : x ∈ P4 := by
      let k35_4x : R7 := fun α => if α 3 = 0 ∧ α 5 = 0 then coeff α (X 4 * x) else 0
      let k35_x : R7 := fun α => if α 3 = 0 ∧ α 5 = 0 then coeff α x else 0
      have h1 : k35_4x ∈ Ideal.span ({X 0 * X 4 - X 2 * X 1} : Set R7) := (hP4_iff (X 4 * x)).mp (hs4 hx)
      have hm4 : k35_4x = X 4 * k35_x := by
        ext α
        change (if α 3 = 0 ∧ α 5 = 0 then coeff α (X 4 * x) else 0) = coeff α (X 4 * k35_x)
        rw [psXMul, psXMul]
        by_cases h : α 3 = 0 ∧ α 5 = 0
        · rw [if_pos h]; split_ifs with h4
          · change _ = if (α - single 4 1 : Fin 7 →₀ ℕ) 3 = 0 ∧ (α - single 4 1 : Fin 7 →₀ ℕ) 5 = 0 then _ else 0
            rw [if_pos (by simp [h.1, h.2])]
          · rfl
        · rw [if_neg h]; split_ifs with h4
          · change 0 = if (α - single 4 1 : Fin 7 →₀ ℕ) 3 = 0 ∧ (α - single 4 1 : Fin 7 →₀ ℕ) 5 = 0 then _ else 0
            rw [if_neg (by simpa using h)]
          · rfl
      rw [hm4] at h1; exact (hP4_iff x).mpr (cm4_8 0 2 1 4 4
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h1)
    have hx12 : x ∈ Ideal.span ({X 3, X 2 * X 5} : Set R7) ⊔ Ideal.span ({X 6} : Set R7) := by
      rw [← Ideal.span_union]
      have hsp : Ideal.span ({X 3, X 2 * X 5} ∪ {X 6} : Set R7) = Ideal.span (Set.range fun j : Fin 3 => monomial
            (![single 3 1, single 2 1 + single 5 1, single 6 1] j) 1) := by
        have h25 : (X 2 * X 5 : R7) = monomial (single 2 1 + single 5 1) 1 := by
          rw [hpair_eq_mon 2, hpair_eq_mon 5, cm4_3, one_mul]
        apply le_antisymm <;> (refine Ideal.span_le.mpr ?_)
        · rintro _ ((rfl | rfl) | rfl)
          · rw [hpair_eq_mon 3]; exact Ideal.subset_span ⟨0, rfl⟩
          · rw [h25]; exact Ideal.subset_span ⟨1, rfl⟩
          · rw [hpair_eq_mon 6]; exact Ideal.subset_span ⟨2, rfl⟩
        · rintro _ ⟨j, rfl⟩
          fin_cases j
          · change monomial (single 3 1) 1 ∈ _
            rw [← hpair_eq_mon 3]; exact Ideal.subset_span (by simp)
          · change monomial (single 2 1 + single 5 1) 1 ∈ _
            rw [← h25]; exact Ideal.subset_span (by simp)
          · change monomial (single 6 1) 1 ∈ _
            rw [← hpair_eq_mon 6]; exact Ideal.subset_span (by simp)
      rw [hsp, psMonMem]; intro α hα
      obtain ⟨j₁, hj₁⟩ := (psMonMem _ x).mp hx1 α hα
      obtain ⟨j₂, hj₂⟩ := (psMonMem _ x).mp hx2 α hα
      by_cases h3 : 1 ≤ α 3
      · exact ⟨0, single_le_iff.mpr h3⟩
      · by_cases h6 : 1 ≤ α 6
        · exact ⟨2, single_le_iff.mpr h6⟩
        · have h2 : 1 ≤ α 2 := by
            fin_cases j₁
            · exact absurd (single_le_iff.mp hj₁) h3
            · exact single_le_iff.mp hj₁
            · exact absurd (single_le_iff.mp hj₁) h6
          have h5 : 1 ≤ α 5 := by
            fin_cases j₂
            · exact absurd (single_le_iff.mp hj₂) h3
            · exact single_le_iff.mp hj₂
            · exact absurd (single_le_iff.mp hj₂) h6
          exact ⟨1, fun l => by
            by_cases hl2 : l = 2
            · subst hl2; simpa using h2
            · by_cases hl5 : l = 5
              · subst hl5; simpa using h5
              · simp [hl2, hl5]⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hx12
    have huI : u ∈ I1 := by rw [hI1]; exact Ideal.span_mono (by rintro _ (rfl | rfl) <;> simp) hu
    obtain ⟨w, rfl⟩ := mem_span_singleton.mp hv
    have hw3 : w ∈ P3 := hmon_var_reg 6 _ (fun j => by fin_cases j <;> simp) w
      (by have := P3.sub_mem hx3 (hs3 huI); rwa [add_sub_cancel_left] at this)
    have hw4 : w ∈ P4 := by
      have hzw4 : X 6 * w ∈ P4 := by have := P4.sub_mem hx4 (hs4 huI); rwa [add_sub_cancel_left] at this
      have hP4r : P4 = Ideal.span (Set.range (![X 3, X 5, X 0 * X 4 - X 2 * X 1] : Fin 3 → R7)) := by
        apply le_antisymm <;> (refine Ideal.span_le.mpr ?_)
        · rintro _ (rfl | rfl | rfl); exact Ideal.subset_span ⟨0, rfl⟩; exact Ideal.subset_span ⟨1, rfl⟩
          exact Ideal.subset_span ⟨2, rfl⟩
        · rintro _ ⟨j, rfl⟩; fin_cases j <;> exact Ideal.subset_span (by simp)
      rw [hP4r] at hzw4 ⊢; exact cm4_7 6 _ (fun j α h6 => by
        have hno6 : ∀ a : Fin 7, a ≠ 6 → coeff α (X a) = 0 := fun a ha => by
          rw [coeff_X, if_neg]; intro he; have := congrArg (· 6) he; simp [h6, ha.symm] at this
        have hno62 : ∀ a b : Fin 7, a ≠ 6 → b ≠ 6 → coeff α (X a * X b) = 0 := fun a b ha hb => by
          rw [psXMul]; split_ifs
          · rw [coeff_X, if_neg]; intro he; have := congrArg (· 6) he
            simp [h6, ha.symm, hb.symm] at this
          · rfl
        fin_cases j
        · exact hno6 3 (by omega)
        · exact hno6 5 (by omega)
        · change coeff α (X 0 * X 4 - X 2 * X 1) = 0
          rw [map_sub, hno62 0 4 (by omega) (by omega), hno62 2 1 (by omega) (by omega), sub_zero]) hzw4
    have hP4s : P4 = Ideal.span ({X 3, X 0 * X 4 - X 2 * X 1} : Set R7) ⊔ Ideal.span ({X 5} : Set R7) := by
      rw [← Ideal.span_union]; apply le_antisymm <;> (refine Ideal.span_le.mpr ?_)
      · rintro _ (rfl | rfl | rfl) <;> exact Ideal.subset_span (by simp)
      · rintro _ ((rfl | rfl) | rfl) <;> exact Ideal.subset_span (by simp)
    rw [hP4s] at hw4
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := mem_sup.mp hw4
    have hzw₁I : X 6 * w₁ ∈ I1 := by
      refine span_induction (p := fun y _ => X 6 * y ∈ I1)
        (by rintro _ (rfl | rfl)
            · rw [hI1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
            · rw [hI1]; exact Ideal.subset_span (by simp))
        (by simp) (fun _ _ _ _ h₁ h₂ => by rw [mul_add]; exact I1.add_mem h₁ h₂)
        (fun r a _ ha => by rw [smul_eq_mul, mul_left_comm]; exact I1.mul_mem_left r ha) hw₁
    have hw₁3 : w₁ ∈ P3 := Ideal.span_le.mpr (by
      rintro _ (rfl | rfl)
      · exact hXmem 3 _ 0 rfl
      · exact P3.sub_mem (P3.mul_mem_right (X 4) (hXmem 0 _ 2 rfl))
          (P3.mul_mem_right (X 1) (hXmem 2 _ 1 rfl))) hw₁
    obtain ⟨t, rfl⟩ := mem_span_singleton.mp hw₂
    have ht3 : t ∈ P3 := hmon_var_reg 5 _ (fun j => by fin_cases j <;> simp) t
      (by have := P3.sub_mem hw3 hw₁3; rwa [add_sub_cancel_left] at this)
    have hztI : X 6 * (X 5 * t) ∈ I1 := by
      refine span_induction (p := fun t _ => X 6 * (X 5 * t) ∈ I1)
        (by rintro _ ⟨j, rfl⟩; rw [hI1]; fin_cases j
            · change X 6 * (X 5 * monomial (single 3 1) 1) ∈ _
              rw [← hpair_eq_mon 3, show X 6 * (X 5 * X 3) = (X 6 * X 5) * X 3 by ring]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
            · change X 6 * (X 5 * monomial (single 2 1) 1) ∈ _
              rw [← hpair_eq_mon 2, show X 6 * (X 5 * X 2) = X 6 * (X 2 * X 5) by ring]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
            · change X 6 * (X 5 * monomial (single 0 1) 1) ∈ _
              rw [← hpair_eq_mon 0, show X 6 * (X 5 * X 0) = X 6 * X 0 * X 5 by ring]; exact Ideal.subset_span (by simp))
        (by simp) (fun _ _ _ _ h₁ h₂ => by rw [mul_add, mul_add]; exact I1.add_mem h₁ h₂)
        (fun r a _ ha => by
          rw [smul_eq_mul, show X 6 * (X 5 * (r * a)) = r * (X 6 * (X 5 * a)) by ring]; exact I1.mul_mem_left r ha) ht3
    rw [mul_add]; exact I1.add_mem huI (I1.add_mem hzw₁I hztI)
  let I2 := I1 ⊔ Ideal.span ({X 4} : Set R7)
  have hI2 : I2 = Ideal.span ({X 3, X 4, X 2 * X 5, X 6 * X 0 * X 5, X 6 * X 2 * X 1} : Set R7) := by
    change I1 ⊔ _ = _; rw [hI1, ← Ideal.span_union]; apply le_antisymm <;> (refine Ideal.span_le.mpr ?_)
    · rintro _ ((rfl | rfl | rfl | rfl) | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · have : X 6 * (X 0 * X 4 - X 2 * X 1) = (X 6 * X 0) * X 4 - X 6 * X 2 * X 1 := by ring
        rw [this]; exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.subset_span (by simp))
      · exact Ideal.subset_span (by simp)
    · rintro _ (rfl | rfl | rfl | rfl | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · have : X 6 * X 2 * X 1 = (X 6 * X 0) * X 4 - X 6 * (X 0 * X 4 - X 2 * X 1) := by ring
        rw [this]; exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
          (Ideal.subset_span (by simp))
  let s1 : Fin 7 → (Fin 7 →₀ ℕ) := fun a => single a 1
  let deg7 (α : Fin 7 →₀ ℕ) : ℕ := ∑ j : Fin 7, α j
  have hpick_max : ∀ (E : (Fin 7 →₀ ℕ) → Prop) (i : Fin 7) (x : R7), (∃ α, coeff α x ≠ 0 ∧ ¬ E α) → ∃ α, coeff α x ≠ 0 ∧ ¬ E α ∧ (∀ β, deg7 β = deg7 α → α i < β i → ¬ E β → coeff β x = 0) := by
    intro E i x hex
    classical
    have hd_ex : ∃ d : ℕ, ∃ α, deg7 α = d ∧ coeff α x ≠ 0 ∧ ¬ E α :=
      let ⟨α, h1, h2⟩ := hex; ⟨deg7 α, α, rfl, h1, h2⟩
    let d := Nat.find hd_ex
    have hbd : ∀ m : ℕ, (∃ α, deg7 α = d ∧ α i = d - m ∧ coeff α x ≠ 0 ∧ ¬ E α) ∨ True := fun _ => Or.inr trivial; clear hbd
    have hm_ex : ∃ m : ℕ, ∃ α, deg7 α = d ∧ d - α i = m ∧ coeff α x ≠ 0 ∧ ¬ E α :=
      let ⟨α, h1, h2, h3⟩ := Nat.find_spec hd_ex; ⟨d - α i, α, h1, rfl, h2, h3⟩
    obtain ⟨α, hda, hma, hca, hEa⟩ := Nat.find_spec hm_ex
    refine ⟨α, hca, hEa, fun β hdb hlt hEb => ?_⟩
    by_contra hcb
    have hle : β i ≤ d := by
      rw [← hda, ← hdb]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact Nat.find_min hm_ex (show d - β i < Nat.find hm_ex by rw [← hma]; omega)
      ⟨β, hdb.trans hda, rfl, hcb, hEb⟩
  have hshift_coeff : ∀ (a b : Fin 7) (α : Fin 7 →₀ ℕ) (x : R7), a ≠ b → coeff (α + s1 a) (X b * x) =
        if 1 ≤ α b then coeff (α + s1 a - s1 b) x else 0 := by
    intro a b α x hab
    rw [psXMul]
    have hb : (α + s1 a) b = α b := by simp [s1, single_eq_of_ne hab.symm]
    rw [hb]
  have hsame_coeff : ∀ (a : Fin 7) (α : Fin 7 →₀ ℕ) (x : R7), coeff (α + s1 a) (X a * x) = coeff α x := fun a α x => by
    rw [psXMul, if_pos (by simp [s1]), add_tsub_cancel_right]
  have hshift_deg : ∀ (a b : Fin 7) (α : Fin 7 →₀ ℕ), a ≠ b → 1 ≤ α b → deg7 (α + s1 a - s1 b) = deg7 α ∧ (α + s1 a - s1 b : Fin 7 →₀ ℕ) a = α a + 1 := by
    intro a b α hab hb
    have hval : ∀ j : Fin 7, (α + s1 a - s1 b : Fin 7 →₀ ℕ) j = α j + (if j = a then 1 else 0) - (if j = b then 1 else 0) := fun j => by
      simp only [s1, tsub_apply, Finsupp.add_apply, single_apply, eq_comm]
    refine ⟨?_, by rw [hval a, if_pos rfl, if_neg hab]; omega⟩
    have h1 : deg7 (α + s1 a - s1 b) + 1 = deg7 α + 1 := by
      calc (∑ j : Fin 7, (α + s1 a - s1 b : Fin 7 →₀ ℕ) j) + 1
          = (∑ j : Fin 7, (α + s1 a - s1 b : Fin 7 →₀ ℕ) j) + ∑ j : Fin 7, (if j = b then 1 else 0) := by simp
        _ = ∑ j : Fin 7, ((α + s1 a - s1 b : Fin 7 →₀ ℕ) j + (if j = b then 1 else 0)) := (sum_add_distrib).symm
        _ = ∑ j : Fin 7, (α j + (if j = a then 1 else 0)) := sum_congr rfl fun j _ => by
            rw [hval j]; by_cases hjb : j = b
            · subst hjb; rw [if_pos rfl]; omega
            · rw [if_neg hjb]; omega
        _ = deg7 α + 1 := by rw [sum_add_distrib]; simp [deg7]
    omega
  have hmon2 : ∀ a b : Fin 7, (X a * X b : R7) = monomial (s1 a + s1 b) 1 :=
    fun a b => by rw [hpair_eq_mon a, hpair_eq_mon b, cm4_3, one_mul]
  have hmon3 : ∀ a b c : Fin 7, (X a * X b * X c : R7) = monomial (s1 a + s1 b + s1 c) 1 :=
    fun a b c => by rw [hmon2 a b, hpair_eq_mon c, cm4_3, one_mul]
  have hmon_sq : ∀ a b : Fin 7, (X a * X b ^ 2 : R7) = monomial (s1 a + (s1 b + s1 b)) 1 :=
    fun a b => by rw [sq, hpair_eq_mon a, hmon2 b b, cm4_3, one_mul]
  have hle_pair : ∀ {a b : Fin 7} {α : Fin 7 →₀ ℕ}, a ≠ b → (s1 a + s1 b ≤ α ↔ 1 ≤ α a ∧ 1 ≤ α b) := fun {a b α} hab =>
    ⟨fun h => ⟨by simpa [s1, hab.symm] using h a, by simpa [s1, hab] using h b⟩,
     fun ⟨ha, hb⟩ j => by
      by_cases hja : j = a
      · subst hja; simp [s1, hab.symm]; omega
      · by_cases hjb : j = b
        · subst hjb; simp [s1, hab]; omega
        · simp [s1, hja, hjb]⟩
  have hle_tri : ∀ {a b c : Fin 7} {α : Fin 7 →₀ ℕ}, a ≠ b → a ≠ c → b ≠ c → (s1 a + s1 b + s1 c ≤ α ↔ 1 ≤ α a ∧ 1 ≤ α b ∧ 1 ≤ α c) := fun {a b c α} hab hac hbc =>
    ⟨fun h => ⟨by simpa [s1, hab.symm, hac.symm] using h a, by simpa [s1, hab, hbc.symm] using h b, by simpa [s1, hac, hbc] using h c⟩,
     fun ⟨ha, hb, hc⟩ j => by
      by_cases hja : j = a
      · subst hja; simp [s1, hab.symm, hac.symm]; omega
      · by_cases hjb : j = b
        · subst hjb; simp [s1, hab, hbc.symm]; omega
        · by_cases hjc : j = c
          · subst hjc; simp [s1, hac, hbc]; omega
          · simp [s1, hja, hjb, hjc]⟩
  have hle_sq : ∀ {a b : Fin 7} {α : Fin 7 →₀ ℕ}, a ≠ b → (s1 a + (s1 b + s1 b) ≤ α ↔ 1 ≤ α a ∧ 2 ≤ α b) := fun {a b α} hab =>
    ⟨fun h => ⟨by simpa [s1, hab.symm] using h a, by have := h b; simp [s1, hab] at this; omega⟩,
     fun ⟨ha, hb⟩ j => by
      by_cases hja : j = a
      · subst hja; simp [s1, hab.symm]; omega
      · by_cases hjb : j = b
        · subst hjb; simp [s1, hab]; omega
        · simp [s1, hja, hjb]⟩
  let E2 (α : Fin 7 →₀ ℕ) : Prop := 1 ≤ α 3 ∨ 1 ≤ α 4 ∨ (1 ≤ α 2 ∧ 1 ≤ α 5) ∨ (1 ≤ α 6 ∧ 1 ≤ α 0 ∧ 1 ≤ α 5) ∨ (1 ≤ α 6 ∧ 1 ≤ α 2 ∧ 1 ≤ α 1)
  have hI2_mem : ∀ y : R7, y ∈ I2 ↔ ∀ α, coeff α y ≠ 0 → E2 α := by
    let μ : Fin 5 → (Fin 7 →₀ ℕ) := ![s1 3, s1 4, s1 2 + s1 5, s1 6 + s1 0 + s1 5, s1 6 + s1 2 + s1 1]
    have hsp : I2 = Ideal.span (Set.range fun j => monomial (μ j) (1 : ℚ)) := by
      rw [hI2]; apply le_antisymm <;> (refine Ideal.span_le.mpr ?_)
      · rintro _ (rfl | rfl | rfl | rfl | rfl)
        · rw [hpair_eq_mon 3]; exact Ideal.subset_span ⟨0, rfl⟩
        · rw [hpair_eq_mon 4]; exact Ideal.subset_span ⟨1, rfl⟩
        · rw [hmon2 2 5]; exact Ideal.subset_span ⟨2, rfl⟩
        · rw [hmon3 6 0 5]; exact Ideal.subset_span ⟨3, rfl⟩
        · rw [hmon3 6 2 1]; exact Ideal.subset_span ⟨4, rfl⟩
      · rintro _ ⟨j, rfl⟩; fin_cases j
        · change monomial (s1 3) 1 ∈ _; rw [← hpair_eq_mon 3]; exact Ideal.subset_span (by simp)
        · change monomial (s1 4) 1 ∈ _; rw [← hpair_eq_mon 4]; exact Ideal.subset_span (by simp)
        · change monomial (s1 2 + s1 5) 1 ∈ _; rw [← hmon2 2 5]; exact Ideal.subset_span (by simp)
        · change monomial (s1 6 + s1 0 + s1 5) 1 ∈ _; rw [← hmon3 6 0 5]; exact Ideal.subset_span (by simp)
        · change monomial (s1 6 + s1 2 + s1 1) 1 ∈ _; rw [← hmon3 6 2 1]; exact Ideal.subset_span (by simp)
    have hμ : ∀ α, (∃ j : Fin 5, μ j ≤ α) ↔ E2 α := fun α =>
      ⟨fun ⟨j, hj⟩ => by
        fin_cases j
        · exact Or.inl (single_le_iff.mp hj)
        · exact Or.inr (Or.inl (single_le_iff.mp hj))
        · exact Or.inr (Or.inr (Or.inl ((hle_pair (by omega)).mp hj)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((hle_tri (by omega) (by omega) (by omega)).mp hj))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ((hle_tri (by omega) (by omega) (by omega)).mp hj)))),
       fun h => by
        rcases h with h | h | h | h | h
        · exact ⟨0, single_le_iff.mpr h⟩
        · exact ⟨1, single_le_iff.mpr h⟩
        · exact ⟨2, (hle_pair (by omega)).mpr h⟩
        · exact ⟨3, (hle_tri (by omega) (by omega) (by omega)).mpr h⟩
        · exact ⟨4, (hle_tri (by omega) (by omega) (by omega)).mpr h⟩⟩
    intro y; rw [hsp, psMonMem]; exact forall_congr' fun α => imp_congr_right fun _ => hμ α
  have hreg3 : ∀ x : R7, (X 0 - X 5) * x ∈ I2 → x ∈ I2 := fun x hx => by
    have h0 := (hI2_mem _).mp hx
    rw [hI2_mem]; by_contra hnot; push Not at hnot
    obtain ⟨α, hca, hEa, hmax⟩ := hpick_max E2 0 x hnot
    by_cases ha05 : α 0 = 0 ∧ 1 ≤ α 5
    · have hne : coeff (α + s1 5) ((X 0 - X 5) * x) ≠ 0 := by
        rw [sub_mul, map_sub, hshift_coeff 5 0 α x (by omega), if_neg (by omega), hsame_coeff 5 α x, zero_sub, neg_ne_zero]; exact hca
      have hE := h0 _ hne; dsimp only [E2] at hEa hE
      simp only [s1, Finsupp.add_apply, single_apply, isValue, ↓reduceIte, reduceEq] at hE; omega
    · have hnEβ : ¬ E2 (α + s1 0) := by
        dsimp only [E2] at hEa ⊢
        simp only [s1, Finsupp.add_apply, single_apply, isValue, ↓reduceIte, reduceEq]; omega
      have hc0 : coeff (α + s1 0) ((X 0 - X 5) * x) = 0 :=
        by_contra fun h => hnEβ (h0 _ h)
      rw [sub_mul, map_sub, hsame_coeff 0 α x, hshift_coeff 0 5 α x (by omega)] at hc0
      by_cases h5 : 1 ≤ α 5
      · rw [if_pos h5] at hc0
        have hnE' : ¬ E2 (α + s1 0 - s1 5) := by
          dsimp only [E2] at hEa ⊢
          simp only [s1, tsub_apply, Finsupp.add_apply, single_apply, isValue, ↓reduceIte, reduceEq]; omega
        obtain ⟨hd, hlt⟩ := hshift_deg 0 5 α (by omega) h5
        rw [hmax _ hd (by omega) hnE', sub_zero] at hc0; exact hca hc0
      · rw [if_neg h5, sub_zero] at hc0; exact hca hc0
  have helim_reg : ∀ (i : Fin 7) (f : R7) (σ : R7 ≃+* R7) (J : Ideal R7), σ (X i) = X i + f → σ.symm (X i) = X i - f → (∀ z, z ∈ J → σ z ∈ J ∧ σ.symm z ∈ J) → ∀ r : R7, σ r = r →
      (∀ y : R7, r * y ∈ J ⊔ Ideal.span ({X i} : Set R7) → y ∈ J ⊔ Ideal.span ({X i} : Set R7)) →
      ∀ x : R7, r * x ∈ J ⊔ Ideal.span ({X i - f} : Set R7) → x ∈ J ⊔ Ideal.span ({X i - f} : Set R7) := by
    intro i f σ J hσi hσsi hJ r hσr hreg x hx
    have hmap1 : ∀ z ∈ J ⊔ Ideal.span ({X i - f} : Set R7), σ z ∈ J ⊔ Ideal.span ({X i} : Set R7) := fun z hz => by
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hz
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv
      rw [map_add, map_mul]
      have hif : σ (X i - f) = X i := σ.symm.injective (by rw [σ.symm_apply_apply, hσsi])
      rw [hif]; exact Submodule.add_mem _ (Submodule.mem_sup_left (hJ u hu).1)
        (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
    have hmap2 : ∀ z ∈ J ⊔ Ideal.span ({X i} : Set R7), σ.symm z ∈ J ⊔ Ideal.span ({X i - f} : Set R7) := fun z hz => by
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hz
      obtain ⟨c, rfl⟩ := mem_span_singleton.mp hv
      rw [map_add, map_mul, hσsi]; exact Submodule.add_mem _ (Submodule.mem_sup_left (hJ u hu).2)
        (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
    have h1 := hmap1 _ hx; rw [map_mul, hσr] at h1
    simpa using hmap2 _ (hreg (σ x) h1)
  have hstab_span : ∀ (S : Set R7) (τ : R7 →+* R7), (∀ s ∈ S, τ s = s) → ∀ z ∈ Ideal.span S, τ z ∈ Ideal.span S := fun S τ hS z hz =>
    span_induction (fun s hs => (hS s hs).symm ▸ Ideal.subset_span hs)
      (by simp) (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
      (fun r _ _ h => by rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ h) hz
  have hX_ne : ∀ a b : Fin 7, a ≠ b → X a ≠ X b := fun a b hab h => by
    have hc := congrArg (coeff (s1 a)) h
    rw [coeff_X, if_pos rfl, coeff_X, if_neg (fun he => hab (Finsupp.single_left_injective one_ne_zero he))] at hc; exact one_ne_zero hc
  obtain ⟨σ0, hσ0, hσ0s⟩ := hlinAut 0 5 (by omega)
  obtain ⟨σ1, hσ1, hσ1s⟩ := hlinAut 1 2 (by omega)
  let I3 := I2 ⊔ Ideal.span ({X 0 - X 5} : Set R7)
  let I3m : Ideal R7 := Ideal.span ({X 3, X 4, X 2 * X 5, X 6 * X 5 ^ 2, X 6 * X 2 * X 1} : Set R7)
  have hI3 : I3 = I3m ⊔ Ideal.span ({X 0 - X 5} : Set R7) := by
    change I2 ⊔ _ = _; rw [hI2, ← Ideal.span_union, ← Ideal.span_union]
    apply le_antisymm <;> (refine Ideal.span_le.mpr ?_)
    · rintro _ ((rfl | rfl | rfl | rfl | rfl) | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · have : X 6 * X 0 * X 5 = X 6 * X 5 ^ 2 + (X 6 * X 5) * (X 0 - X 5) := by ring
        rw [this]; exact add_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
    · rintro _ ((rfl | rfl | rfl | rfl | rfl) | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · have : X 6 * X 5 ^ 2 = X 6 * X 0 * X 5 - (X 6 * X 5) * (X 0 - X 5) := by ring
        rw [this]; exact sub_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
  have hreg4 : ∀ x : R7, (X 1 - X 2) * x ∈ I3 → x ∈ I3 := by
    rw [hI3]
    refine helim_reg 0 (X 5) σ0 I3m (by simpa using hσ0 0) (by simpa using hσ0s 0)
      (fun z hz => ⟨hstab_span _ σ0.toRingHom
          (by rintro _ (rfl | rfl | rfl | rfl | rfl) <;>
                simp [RingHom.coe_coe, map_mul, map_pow, hσ0 1, hσ0 2, hσ0 3, hσ0 4, hσ0 5, hσ0 6]) z hz,
        hstab_span _ σ0.symm.toRingHom
          (by rintro _ (rfl | rfl | rfl | rfl | rfl) <;>
                simp [RingHom.coe_coe, map_mul, map_pow, hσ0s 1, hσ0s 2, hσ0s 3, hσ0s 4, hσ0s 5, hσ0s 6]) z hz⟩)
      (X 1 - X 2) (by simp [map_sub, hσ0 1, hσ0 2]) fun x hx => ?_
    let E3 (α : Fin 7 →₀ ℕ) : Prop := 1 ≤ α 0 ∨ 1 ≤ α 3 ∨ 1 ≤ α 4 ∨ (1 ≤ α 2 ∧ 1 ≤ α 5) ∨ (1 ≤ α 6 ∧ 2 ≤ α 5) ∨ (1 ≤ α 6 ∧ 1 ≤ α 2 ∧ 1 ≤ α 1)
    have hI3_mem : ∀ y : R7, y ∈ I3m ⊔ Ideal.span ({X 0} : Set R7) ↔
        ∀ α, coeff α y ≠ 0 → E3 α := by
      let μ : Fin 6 → (Fin 7 →₀ ℕ) := ![s1 0, s1 3, s1 4, s1 2 + s1 5, s1 6 + (s1 5 + s1 5), s1 6 + s1 2 + s1 1]
      have hsp : I3m ⊔ Ideal.span ({X 0} : Set R7) = Ideal.span (Set.range fun j => monomial (μ j) (1 : ℚ)) := by
        change Ideal.span _ ⊔ _ = _; rw [← Ideal.span_union]
        apply le_antisymm <;> (refine Ideal.span_le.mpr ?_)
        · rintro _ ((rfl | rfl | rfl | rfl | rfl) | rfl)
          · rw [hpair_eq_mon 3]; exact Ideal.subset_span ⟨1, rfl⟩
          · rw [hpair_eq_mon 4]; exact Ideal.subset_span ⟨2, rfl⟩
          · rw [hmon2 2 5]; exact Ideal.subset_span ⟨3, rfl⟩
          · rw [hmon_sq 6 5]; exact Ideal.subset_span ⟨4, rfl⟩
          · rw [hmon3 6 2 1]; exact Ideal.subset_span ⟨5, rfl⟩
          · rw [hpair_eq_mon 0]; exact Ideal.subset_span ⟨0, rfl⟩
        · rintro _ ⟨j, rfl⟩; fin_cases j
          · change monomial (s1 0) 1 ∈ _; rw [← hpair_eq_mon 0]; exact Ideal.subset_span (by simp)
          · change monomial (s1 3) 1 ∈ _; rw [← hpair_eq_mon 3]; exact Ideal.subset_span (by simp)
          · change monomial (s1 4) 1 ∈ _; rw [← hpair_eq_mon 4]; exact Ideal.subset_span (by simp)
          · change monomial (s1 2 + s1 5) 1 ∈ _; rw [← hmon2 2 5]; exact Ideal.subset_span (by simp)
          · change monomial (s1 6 + (s1 5 + s1 5)) 1 ∈ _; rw [← hmon_sq 6 5]; exact Ideal.subset_span (by simp)
          · change monomial (s1 6 + s1 2 + s1 1) 1 ∈ _; rw [← hmon3 6 2 1]; exact Ideal.subset_span (by simp)
      intro y; rw [hsp, psMonMem]
      refine forall_congr' fun α => imp_congr_right fun _ => ⟨fun ⟨j, hj⟩ => ?_, fun h => ?_⟩
      · fin_cases j
        · exact Or.inl (single_le_iff.mp hj)
        · exact Or.inr (Or.inl (single_le_iff.mp hj))
        · exact Or.inr (Or.inr (Or.inl (single_le_iff.mp hj)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ((hle_pair (by omega)).mp hj))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hle_sq (by omega)).mp hj)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hle_tri (by omega) (by omega) (by omega)).mp hj)))))
      · rcases h with h | h | h | h | h | h
        · exact ⟨0, single_le_iff.mpr h⟩
        · exact ⟨1, single_le_iff.mpr h⟩
        · exact ⟨2, single_le_iff.mpr h⟩
        · exact ⟨3, (hle_pair (by omega)).mpr h⟩
        · exact ⟨4, (hle_sq (by omega)).mpr h⟩
        · exact ⟨5, (hle_tri (by omega) (by omega) (by omega)).mpr h⟩
    have h0 := (hI3_mem _).mp hx
    rw [hI3_mem]; by_contra hnot; push Not at hnot
    obtain ⟨α, hca, hEa, hmax⟩ := hpick_max E3 1 x hnot
    by_cases ha12 : α 1 = 0 ∧ 1 ≤ α 2
    · have hne : coeff (α + s1 2) ((X 1 - X 2) * x) ≠ 0 := by
        rw [sub_mul, map_sub, hshift_coeff 2 1 α x (by omega), if_neg (by omega), hsame_coeff 2 α x, zero_sub, neg_ne_zero]; exact hca
      have hE := h0 _ hne; dsimp only [E3] at hEa hE
      simp only [s1, Finsupp.add_apply, single_apply, isValue, ↓reduceIte, reduceEq] at hE; omega
    · have hnEβ : ¬ E3 (α + s1 1) := by
        dsimp only [E3] at hEa ⊢
        simp only [s1, Finsupp.add_apply, single_apply, isValue, ↓reduceIte, reduceEq]; omega
      have hc0 : coeff (α + s1 1) ((X 1 - X 2) * x) = 0 :=
        by_contra fun h => hnEβ (h0 _ h)
      rw [sub_mul, map_sub, hsame_coeff 1 α x, hshift_coeff 1 2 α x (by omega)] at hc0
      by_cases h2 : 1 ≤ α 2
      · rw [if_pos h2] at hc0
        have hnE' : ¬ E3 (α + s1 1 - s1 2) := by
          dsimp only [E3] at hEa ⊢
          simp only [s1, tsub_apply, Finsupp.add_apply, single_apply, isValue, ↓reduceIte, reduceEq]; omega
        obtain ⟨hd, hlt⟩ := hshift_deg 1 2 α (by omega) h2
        rw [hmax _ hd (by omega) hnE', sub_zero] at hc0; exact hca hc0
      · rw [if_neg h2, sub_zero] at hc0; exact hca hc0
  let I4 := I3 ⊔ Ideal.span ({X 1 - X 2} : Set R7)
  let I4m : Ideal R7 := Ideal.span ({X 3, X 4, X 2 * X 5, X 6 * X 5 ^ 2, X 6 * X 2 ^ 2} : Set R7)
  have hI4 : I4 = (I4m ⊔ Ideal.span ({X 1 - X 2} : Set R7)) ⊔ Ideal.span ({X 0 - X 5} : Set R7) := by
    change I3 ⊔ _ = _; rw [hI3]; simp only [I3m, I4m, ← Ideal.span_union]
    apply le_antisymm <;> (refine Ideal.span_le.mpr ?_)
    · rintro _ (((rfl | rfl | rfl | rfl | rfl) | rfl) | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · have : X 6 * X 2 * X 1 = X 6 * X 2 ^ 2 + (X 6 * X 2) * (X 1 - X 2) := by ring
        rw [this]; exact add_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
    · rintro _ (((rfl | rfl | rfl | rfl | rfl) | rfl) | rfl)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
      · have : X 6 * X 2 ^ 2 = X 6 * X 2 * X 1 - (X 6 * X 2) * (X 1 - X 2) := by ring
        rw [this]; exact sub_mem (Ideal.subset_span (by simp))
          (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
  have hreg5 : ∀ x : R7, (X 6 - X 2 - X 5) * x ∈ I4 → x ∈ I4 := by
    rw [hI4]
    refine helim_reg 0 (X 5) σ0 _ (by simpa using hσ0 0) (by simpa using hσ0s 0)
      (fun z hz => by
        change z ∈ I4m ⊔ _ at hz; rw [show I4m ⊔ Ideal.span ({X 1 - X 2} : Set R7) = Ideal.span ({X 3, X 4, X 2 * X 5, X 6 * X 5 ^ 2, X 6 * X 2 ^ 2} ∪ {X 1 - X 2}) from
          (Ideal.span_union _ _).symm] at hz ⊢
        exact ⟨hstab_span _ σ0.toRingHom
            (by rintro _ ((rfl | rfl | rfl | rfl | rfl) | rfl) <;>
                  simp [RingHom.coe_coe, map_sub, map_mul, map_pow, hσ0 1, hσ0 2, hσ0 3, hσ0 4, hσ0 5, hσ0 6]) z hz,
          hstab_span _ σ0.symm.toRingHom
            (by rintro _ ((rfl | rfl | rfl | rfl | rfl) | rfl) <;>
                  simp [RingHom.coe_coe, map_sub, map_mul, map_pow, hσ0s 1, hσ0s 2, hσ0s 3, hσ0s 4, hσ0s 5, hσ0s 6]) z hz⟩)
      (X 6 - X 2 - X 5) (by simp [map_sub, hσ0 6, hσ0 2, hσ0 5]) fun y hy => ?_
    have hsw : ∀ A : Ideal R7, (I4m ⊔ A) ⊔ Ideal.span ({X 0} : Set R7) = (I4m ⊔ Ideal.span ({X 0} : Set R7)) ⊔ A := fun A => by
      rw [sup_assoc, sup_comm A, ← sup_assoc]
    have hy' : (X 6 - X 2 - X 5) * y ∈
        (I4m ⊔ Ideal.span ({X 0} : Set R7)) ⊔ Ideal.span ({X 1 - X 2} : Set R7) :=
      hsw (Ideal.span ({X 1 - X 2} : Set R7)) ▸ hy
    have hreg41 : ∀ w : R7, (X 6 - X 2 - X 5) * w ∈
        (I4m ⊔ Ideal.span ({X 0} : Set R7)) ⊔ Ideal.span ({X 1 - X 2} : Set R7) →
        w ∈ (I4m ⊔ Ideal.span ({X 0} : Set R7)) ⊔ Ideal.span ({X 1 - X 2} : Set R7) :=
      helim_reg 1 (X 2) σ1 (I4m ⊔ Ideal.span ({X 0} : Set R7))
        (by simpa using hσ1 1) (by simpa using hσ1s 1)
      (fun z hz => by
        rw [show I4m ⊔ Ideal.span ({X 0} : Set R7) = Ideal.span ({X 3, X 4, X 2 * X 5, X 6 * X 5 ^ 2, X 6 * X 2 ^ 2} ∪ {X 0}) from
          (Ideal.span_union _ _).symm] at hz ⊢
        exact ⟨hstab_span _ σ1.toRingHom
            (by rintro _ ((rfl | rfl | rfl | rfl | rfl) | rfl) <;>
                  simp [RingHom.coe_coe, map_mul, map_pow, hσ1 0, hσ1 2, hσ1 3, hσ1 4, hσ1 5, hσ1 6]) z hz,
          hstab_span _ σ1.symm.toRingHom
            (by rintro _ ((rfl | rfl | rfl | rfl | rfl) | rfl) <;>
                  simp [RingHom.coe_coe, map_mul, map_pow, hσ1s 0, hσ1s 2, hσ1s 3, hσ1s 4, hσ1s 5, hσ1s 6]) z hz⟩)
      (X 6 - X 2 - X 5) (by simp [map_sub, hσ1 6, hσ1 2, hσ1 5]) (fun x hx => by
    let E4 (α : Fin 7 →₀ ℕ) : Prop := 1 ≤ α 0 ∨ 1 ≤ α 1 ∨ 1 ≤ α 3 ∨ 1 ≤ α 4 ∨ (1 ≤ α 2 ∧ 1 ≤ α 5) ∨ (1 ≤ α 6 ∧ 2 ≤ α 5) ∨ (1 ≤ α 6 ∧ 2 ≤ α 2)
    have hI4_mem : ∀ w : R7, w ∈ (I4m ⊔ Ideal.span ({X 0} : Set R7)) ⊔ Ideal.span ({X 1} : Set R7) ↔
        ∀ α, coeff α w ≠ 0 → E4 α := by
      let μ : Fin 7 → (Fin 7 →₀ ℕ) := ![s1 0, s1 1, s1 3, s1 4, s1 2 + s1 5, s1 6 + (s1 5 + s1 5), s1 6 + (s1 2 + s1 2)]
      have hsp : (I4m ⊔ Ideal.span ({X 0} : Set R7)) ⊔ Ideal.span ({X 1} : Set R7) = Ideal.span (Set.range fun j => monomial (μ j) (1 : ℚ)) := by
        change (Ideal.span _ ⊔ _) ⊔ _ = _; rw [← Ideal.span_union, ← Ideal.span_union]
        apply le_antisymm <;> (refine Ideal.span_le.mpr ?_)
        · rintro _ (((rfl | rfl | rfl | rfl | rfl) | rfl) | rfl)
          · rw [hpair_eq_mon 3]; exact Ideal.subset_span ⟨2, rfl⟩
          · rw [hpair_eq_mon 4]; exact Ideal.subset_span ⟨3, rfl⟩
          · rw [hmon2 2 5]; exact Ideal.subset_span ⟨4, rfl⟩
          · rw [hmon_sq 6 5]; exact Ideal.subset_span ⟨5, rfl⟩
          · rw [hmon_sq 6 2]; exact Ideal.subset_span ⟨6, rfl⟩
          · rw [hpair_eq_mon 0]; exact Ideal.subset_span ⟨0, rfl⟩
          · rw [hpair_eq_mon 1]; exact Ideal.subset_span ⟨1, rfl⟩
        · rintro _ ⟨j, rfl⟩; fin_cases j
          · change monomial (s1 0) 1 ∈ _; rw [← hpair_eq_mon 0]; exact Ideal.subset_span (by simp)
          · change monomial (s1 1) 1 ∈ _; rw [← hpair_eq_mon 1]; exact Ideal.subset_span (by simp)
          · change monomial (s1 3) 1 ∈ _; rw [← hpair_eq_mon 3]; exact Ideal.subset_span (by simp)
          · change monomial (s1 4) 1 ∈ _; rw [← hpair_eq_mon 4]; exact Ideal.subset_span (by simp)
          · change monomial (s1 2 + s1 5) 1 ∈ _; rw [← hmon2 2 5]; exact Ideal.subset_span (by simp)
          · change monomial (s1 6 + (s1 5 + s1 5)) 1 ∈ _; rw [← hmon_sq 6 5]; exact Ideal.subset_span (by simp)
          · change monomial (s1 6 + (s1 2 + s1 2)) 1 ∈ _; rw [← hmon_sq 6 2]; exact Ideal.subset_span (by simp)
      intro w; rw [hsp, psMonMem]
      refine forall_congr' fun α => imp_congr_right fun _ => ⟨fun ⟨j, hj⟩ => ?_, fun h => ?_⟩
      · fin_cases j
        · exact Or.inl (single_le_iff.mp hj)
        · exact Or.inr (Or.inl (single_le_iff.mp hj))
        · exact Or.inr (Or.inr (Or.inl (single_le_iff.mp hj)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (single_le_iff.mp hj))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hle_pair (by omega)).mp hj)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((hle_sq (by omega)).mp hj))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((hle_sq (by omega)).mp hj))))))
      · rcases h with h | h | h | h | h | h | h
        · exact ⟨0, single_le_iff.mpr h⟩
        · exact ⟨1, single_le_iff.mpr h⟩
        · exact ⟨2, single_le_iff.mpr h⟩
        · exact ⟨3, single_le_iff.mpr h⟩
        · exact ⟨4, (hle_pair (by omega)).mpr h⟩
        · exact ⟨5, (hle_sq (by omega)).mpr h⟩
        · exact ⟨6, (hle_sq (by omega)).mpr h⟩
    have h0 := (hI4_mem _).mp hx
    rw [hI4_mem]; by_contra hnot; push Not at hnot
    obtain ⟨α, hca, hEa, hmax⟩ := hpick_max E4 6 x hnot
    by_cases h2ge : 2 ≤ α 2
    · have h65 : α 6 = 0 ∧ α 5 = 0 := by dsimp only [E4] at hEa; omega
      have hne : coeff (α + s1 2) ((X 6 - X 2 - X 5) * x) ≠ 0 := by
        rw [sub_mul, sub_mul, map_sub, map_sub, hshift_coeff 2 6 α x (by omega), if_neg (by omega), hsame_coeff 2 α x, hshift_coeff 2 5 α x (by omega),
          if_neg (by omega), zero_sub, sub_zero, neg_ne_zero]; exact hca
      have hE := h0 _ hne; dsimp only [E4] at hEa hE
      simp only [s1, Finsupp.add_apply, single_apply, isValue, ↓reduceIte, reduceEq] at hE; omega
    · by_cases h5ge : 2 ≤ α 5
      · have h62 : α 6 = 0 ∧ α 2 = 0 := by dsimp only [E4] at hEa; omega
        have hne : coeff (α + s1 5) ((X 6 - X 2 - X 5) * x) ≠ 0 := by
          rw [sub_mul, sub_mul, map_sub, map_sub, hshift_coeff 5 6 α x (by omega), if_neg (by omega), hshift_coeff 5 2 α x (by omega), if_neg (by omega),
            hsame_coeff 5 α x, sub_zero, zero_sub, neg_ne_zero]; exact hca
        have hE := h0 _ hne; dsimp only [E4] at hEa hE
        simp only [s1, Finsupp.add_apply, single_apply, isValue, ↓reduceIte, reduceEq] at hE; omega
      · have hnEβ : ¬ E4 (α + s1 6) := by
          dsimp only [E4] at hEa ⊢
          simp only [s1, Finsupp.add_apply, single_apply, isValue, ↓reduceIte, reduceEq]; omega
        have hc0 : coeff (α + s1 6) ((X 6 - X 2 - X 5) * x) = 0 :=
          by_contra fun h => hnEβ (h0 _ h)
        rw [sub_mul, sub_mul, map_sub, map_sub, hsame_coeff 6 α x, hshift_coeff 6 2 α x (by omega), hshift_coeff 6 5 α x (by omega)] at hc0
        have ht2 : (if 1 ≤ α 2 then coeff (α + s1 6 - s1 2) x else 0) = 0 := by
          split_ifs with h2
          · obtain ⟨hd, hlt⟩ := hshift_deg 6 2 α (by omega) h2
            refine hmax _ hd (by omega) ?_
            dsimp only [E4] at hEa ⊢
            simp only [s1, tsub_apply, Finsupp.add_apply, single_apply, isValue, ↓reduceIte, reduceEq]; omega
          · rfl
        have ht5 : (if 1 ≤ α 5 then coeff (α + s1 6 - s1 5) x else 0) = 0 := by
          split_ifs with h5
          · obtain ⟨hd, hlt⟩ := hshift_deg 6 5 α (by omega) h5
            refine hmax _ hd (by omega) ?_
            dsimp only [E4] at hEa ⊢
            simp only [s1, tsub_apply, Finsupp.add_apply, single_apply, isValue, ↓reduceIte, reduceEq]; omega
          · rfl
        rw [ht2, ht5, sub_zero, sub_zero] at hc0; exact hca hc0)
    exact (hsw (Ideal.span ({X 1 - X 2} : Set R7))).symm ▸ hreg41 y hy'
  let I5 := I4 ⊔ Ideal.span ({X 6 - X 2 - X 5} : Set R7)
  have hI5_ne_top : I5 ≠ ⊤ := fun htop => by
    have h1 : (1 : R7) ∈ I5 := htop ▸ Submodule.mem_top
    have hccI1 : I1 ≤ RingHom.ker (constantCoeff (σ := Fin 7) (R := ℚ)) := by
      rw [hI1]; refine Ideal.span_le.mpr ?_
      rintro _ (rfl | rfl | rfl | rfl) <;> simp [RingHom.mem_ker, X]
    have h1s : ∀ r : R7, constantCoeff r = 0 → Ideal.span ({r} : Set R7) ≤ RingHom.ker (constantCoeff (σ := Fin 7) (R := ℚ)) :=
      fun _ hr => Ideal.span_le.mpr (singleton_subset_iff.mpr hr)
    have hsub : I5 ≤ RingHom.ker (constantCoeff (σ := Fin 7) (R := ℚ)) := sup_le (sup_le (sup_le (sup_le hccI1 (h1s _ (by simp [X]))) (h1s _ (by simp [X])))
        (h1s _ (by simp [X]))) (h1s _ (by simp [X]))
    have h10 : constantCoeff (1 : R7) = 0 := hsub h1
    exact one_ne_zero ((map_one (constantCoeff (σ := Fin 7) (R := ℚ))).symm.trans h10)
  have hI5_cube : ∀ j : Fin 7, X j ^ 3 ∈ I5 := fun j => by
    have hI4_le : I4 ≤ I5 := le_sup_left
    have hm4 : I4m ≤ I5 := le_trans (le_trans le_sup_left le_sup_left) (hI4 ▸ hI4_le)
    have h05 : X 0 - X 5 ∈ I5 := hI4_le (hI4.symm ▸ Submodule.mem_sup_right (Ideal.subset_span rfl))
    have h12 : X 1 - X 2 ∈ I5 := hI4_le (Submodule.mem_sup_right (Ideal.subset_span rfl))
    have h625 : X 6 - X 2 - X 5 ∈ I5 := Submodule.mem_sup_right (Ideal.subset_span rfl)
    have hx3 : X 3 ∈ I5 := hm4 (Ideal.subset_span (by simp))
    have hx4 : X 4 ∈ I5 := hm4 (Ideal.subset_span (by simp))
    have hx25 : X 2 * X 5 ∈ I5 := hm4 (Ideal.subset_span (by simp))
    have hzx5 : X 6 * X 5 ^ 2 ∈ I5 := hm4 (Ideal.subset_span (by simp))
    have hzx2 : X 6 * X 2 ^ 2 ∈ I5 := hm4 (Ideal.subset_span (by simp))
    have hx2_3 : X 2 ^ 3 ∈ I5 := by
      have : X 2 ^ 3 = X 6 * X 2 ^ 2 - X 2 ^ 2 * (X 6 - X 2 - X 5) - X 2 * (X 2 * X 5) := by ring
      rw [this]; exact I5.sub_mem (I5.sub_mem hzx2 (I5.mul_mem_left _ h625)) (I5.mul_mem_left _ hx25)
    have hx5_3 : X 5 ^ 3 ∈ I5 := by
      have : X 5 ^ 3 = X 6 * X 5 ^ 2 - X 5 ^ 2 * (X 6 - X 2 - X 5) - X 5 * (X 2 * X 5) := by ring
      rw [this]; exact I5.sub_mem (I5.sub_mem hzx5 (I5.mul_mem_left _ h625)) (I5.mul_mem_left _ hx25)
    fin_cases j
    · change X 0 ^ 3 ∈ I5
      rw [show X 0 ^ 3 = (X 0 ^ 2 + X 0 * X 5 + X 5 ^ 2) * (X 0 - X 5) + X 5 ^ 3 by ring]; exact I5.add_mem (I5.mul_mem_left _ h05) hx5_3
    · change X 1 ^ 3 ∈ I5
      rw [show X 1 ^ 3 = (X 1 ^ 2 + X 1 * X 2 + X 2 ^ 2) * (X 1 - X 2) + X 2 ^ 3 by ring]; exact I5.add_mem (I5.mul_mem_left _ h12) hx2_3
    · exact hx2_3
    · change X 3 ^ 3 ∈ I5; rw [pow_succ]; exact I5.mul_mem_left _ hx3
    · change X 4 ^ 3 ∈ I5; rw [pow_succ]; exact I5.mul_mem_left _ hx4
    · exact hx5_3
    · change X 6 ^ 3 ∈ I5
      rw [show X 6 ^ 3 = (X 6 ^ 2 + X 6 * (X 2 + X 5) + (X 2 + X 5) ^ 2) * (X 6 - X 2 - X 5) + X 2 ^ 3 + X 5 ^ 3 + (3 * X 2 + 3 * X 5) * (X 2 * X 5) by ring]
      exact I5.add_mem (I5.add_mem (I5.add_mem (I5.mul_mem_left _ h625) hx2_3) hx5_3)
        (I5.mul_mem_left _ hx25)
  have _ : Nontrivial (R7 ⧸ I5) := nontrivial_iff.mpr hI5_ne_top
  have hreg_rsQ : IsRegular Q rsQ := htoQ I0 rs (hstep I0 (X 3) _ hreg1
      (htoQ I1 _ (hstep I1 (X 4) _ hreg2
        (htoQ I2 _ (hstep I2 (X 0 - X 5) _ hreg3
          (htoQ I3 _ (hstep I3 (X 1 - X 2) _ hreg4
            (htoQ I4 _ (hstep I4 (X 6 - X 2 - X 5) [] hreg5
              ((cm4_11 (R7 ⧸ I5) (R7 ⧸ I5)).mpr inferInstance))))))))))
  have hdim0 : ringKrullDim (Q ⧸ ofList rsQ) = 0 := by
    have hprime_unique : ∀ P : PrimeSpectrum (R7 ⧸ I5), P.asIdeal = Ideal.map (Ideal.Quotient.mk I5)
          (RingHom.ker (constantCoeff (σ := Fin 7) (R := ℚ))) := fun P => by
      let mR : Ideal R7 := RingHom.ker (constantCoeff (σ := Fin 7) (R := ℚ))
      apply le_antisymm
      · intro q hq; obtain ⟨f, rfl⟩ := mk_surjective q
        have hf0 : constantCoeff f = 0 := by
          by_contra hne
          have hu : IsUnit f := isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ hne)
          exact P.isPrime.ne_top (eq_top_of_isUnit_mem P.asIdeal hq (hu.map _))
        exact mem_map_of_mem _ hf0
      · refine Ideal.map_le_iff_le_comap.mpr fun f hf => ?_
        have hmR : f ∈ Ideal.span (Set.range X) := by
          let A (j : Fin 7) : R7 := fun β =>
            if (∀ i : Fin 7, i < j → (β + s1 j) i = 0) then coeff (β + s1 j) f else 0
          have hfeq : f = ∑ j : Fin 7, X j * A j := by
            ext α; rw [map_sum]
            by_cases ha0 : α = 0
            · subst ha0
              have : coeff 0 f = 0 := hf
              rw [this]; symm; refine sum_eq_zero fun j _ => ?_
              rw [psXMul, if_neg (by simp)]
            · have hex : ∃ j : Fin 7, 1 ≤ α j := by
                by_contra hall; push Not at hall; apply ha0; ext j
                have hj := hall j; change α j = 0; omega
              let Sα : Finset (Fin 7) := univ.filter fun j : Fin 7 => 1 ≤ α j
              have hSα : Sα.Nonempty :=
                let ⟨j, hj⟩ := hex; ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
              let j₀ := Finset.min' Sα hSα
              have hj0 : 1 ≤ α j₀ := (mem_filter.mp (Finset.min'_mem Sα hSα)).2
              have hmin : ∀ i < j₀, α i = 0 := fun i hi => by
                by_contra hne; exact not_le_of_gt hi (Finset.min'_le Sα i
                  (mem_filter.mpr ⟨mem_univ i, by omega⟩))
              have hcan : ∀ j : Fin 7, 1 ≤ α j → α - s1 j + s1 j = α := fun j hj => by
                ext l; by_cases hl : l = j <;> simp [s1, hl]; omega
              rw [sum_eq_single j₀ (fun j _ hne => by
                rw [psXMul]; split_ifs with hj
                · have hAj : coeff (α - s1 j) (A j) =
                      if (∀ i : Fin 7, i < j → (α - s1 j + s1 j) i = 0) then
                        coeff (α - s1 j + s1 j) f else 0 := rfl
                  rw [hAj, hcan j hj, if_neg]; intro hall
                  rcases lt_or_gt_of_ne hne with hlt | hgt
                  · have := hmin j hlt; omega
                  · have := hall j₀ hgt; omega
                · rfl) (fun h => absurd (mem_univ j₀) h),
                psXMul, if_pos hj0]
              have hA0 : coeff (α - s1 j₀) (A j₀) =
                  if (∀ i : Fin 7, i < j₀ → (α - s1 j₀ + s1 j₀) i = 0) then
                    coeff (α - s1 j₀ + s1 j₀) f else 0 := rfl
              rw [hA0, hcan j₀ hj0, if_pos hmin]
          rw [hfeq]; exact Submodule.sum_mem _ fun j _ =>
            Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, rfl⟩)
        refine span_induction (p := fun f _ => Ideal.Quotient.mk I5 f ∈ P.asIdeal)
          (by rintro _ ⟨j, rfl⟩
              refine P.isPrime.mem_of_pow_mem 3 ?_
              rw [← map_pow, eq_zero_iff_mem.mpr (hI5_cube j)]; exact P.asIdeal.zero_mem)
          (by simp) (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact P.asIdeal.add_mem h₁ h₂)
          (fun r _ _ h => by rw [smul_eq_mul, map_mul]; exact P.asIdeal.mul_mem_left _ h) hmR
    have _ : Subsingleton (PrimeSpectrum (R7 ⧸ I5)) := ⟨fun P₁ P₂ => PrimeSpectrum.ext ((hprime_unique P₁).trans (hprime_unique P₂).symm)⟩
    have _ : Nonempty (PrimeSpectrum (R7 ⧸ I5)) := by
      obtain ⟨M, hM⟩ := Ideal.exists_maximal (R7 ⧸ I5)
      exact ⟨⟨M, hM.isPrime⟩⟩
    have hdI5 : ringKrullDim (R7 ⧸ I5) = 0 := by
      apply le_antisymm
      · rw [ringKrullDim, Order.krullDim, iSup_le_iff]; intro s
        have hs0 : s.length = 0 := by
          by_contra hne
          have h01 : (⟨0, by omega⟩ : Fin (s.length + 1)) < (⟨1, by omega⟩ : Fin (s.length + 1)) := Fin.mk_lt_mk.mpr Nat.zero_lt_one
          exact lt_irrefl (s ⟨0, by omega⟩)
            (Subsingleton.elim (s ⟨1, by omega⟩) (s ⟨0, by omega⟩) ▸ s.strictMono h01)
        simp [hs0]
      · obtain ⟨P⟩ := ‹Nonempty (PrimeSpectrum (R7 ⧸ I5))›
        let s : LTSeries (PrimeSpectrum (R7 ⧸ I5)) :=
          { length := 0, toFun := ![P], step := fun i => Fin.elim0 i }
        exact le_iSup (fun t : LTSeries (PrimeSpectrum (R7 ⧸ I5)) => ((t.length : ℕ∞) : WithBot ℕ∞)) s
    have hquot : (Q ⧸ ofList rsQ) ≃+* (R7 ⧸ I5) := by
      have hmap : ofList rsQ = Ideal.map (Ideal.Quotient.mk I0) (I0 ⊔ ofList rs) := by
        apply le_antisymm
        · rw [ofList, Ideal.span_le]; intro q hq
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
          exact mem_map_of_mem _ (Submodule.mem_sup_right (Ideal.subset_span hr))
        · rw [Ideal.map_le_iff_le_comap, sup_le_iff]
          refine ⟨fun x hx => by
              rw [Ideal.mem_comap, eq_zero_iff_mem.mpr hx]; exact Submodule.zero_mem _,
            Ideal.span_le.mpr fun r hr => Ideal.subset_span (List.mem_map_of_mem (f := Ideal.Quotient.mk I0) hr)⟩
      have hI0_le_I5 : I0 ≤ I5 := le_trans le_sup_left (le_trans le_sup_left (le_trans le_sup_left (le_trans le_sup_left le_sup_left)))
      have hI5_eq : I0 ⊔ ofList rs = I5 := by
        apply le_antisymm
        · refine sup_le hI0_le_I5 (Ideal.span_le.mpr ?_)
          rintro _ h; simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl
          · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
              (Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.subset_span rfl)))))
          · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
              (Submodule.mem_sup_right (Ideal.subset_span rfl))))
          · exact Submodule.mem_sup_left (Submodule.mem_sup_left
              (Submodule.mem_sup_right (Ideal.subset_span rfl)))
          · exact Submodule.mem_sup_left (Submodule.mem_sup_right (Ideal.subset_span rfl))
          · exact Submodule.mem_sup_right (Ideal.subset_span rfl)
        · have hmem : ∀ r ∈ rs, Ideal.span ({r} : Set R7) ≤ I0 ⊔ ofList rs := fun r hr =>
            le_trans (Ideal.span_mono (singleton_subset_iff.mpr hr)) le_sup_right
          exact sup_le (sup_le (sup_le (sup_le (sup_le le_sup_left
            (hmem _ (by simp [rs]))) (hmem _ (by simp [rs]))) (hmem _ (by simp [rs])))
            (hmem _ (by simp [rs]))) (hmem _ (by simp [rs]))
      exact (quotEquivOfEq hmap).trans
        ((DoubleQuot.quotQuotEquivQuotOfLE (le_sup_left : I0 ≤ I0 ⊔ ofList rs)).trans
          (quotEquivOfEq hI5_eq))
    rw [ringKrullDim_eq_of_ringEquiv hquot, hdI5]
  have _ : IsLocalRing Q := by
    have _ : Nontrivial Q := ⟨Ideal.Quotient.mk cexI 0, Ideal.Quotient.mk cexI 1, fun h =>
        (hI5_ne_top (eq_top_of_isUnit_mem I5
          ((le_trans le_sup_left (le_trans le_sup_left (le_trans le_sup_left
            (le_trans le_sup_left le_sup_left))) : I0 ≤ I5)
              (eq_zero_iff_mem.mp h.symm)) isUnit_one))⟩
    exact IsLocalRing.of_surjective' (Ideal.Quotient.mk cexI) mk_surjective
  exact (cmOfRegQuot0 Q rsQ hreg_rsQ hdim0).2.2
end Sec4CM
section Sec4A
def spE7 (α : Fin 6 →₀ ℕ) (k : ℕ) : Fin 7 →₀ ℕ := α.mapDomain Fin.castSucc + single 6 k
def inE7 (β : Fin 7 →₀ ℕ) : Fin 6 →₀ ℕ := equivFunOnFinite.symm fun i : Fin 6 => β i.castSucc
theorem sp7Init (β : Fin 7 →₀ ℕ) : spE7 (inE7 β) (β 6) = β := by
 ext j; simp only [spE7, inE7, Finsupp.add_apply]
 by_cases hj : j = 6
 · subst hj
   have hnr : (6 : Fin 7) ∉ Set.range (Fin.castSucc : Fin 6 → Fin 7) := by
    rintro ⟨i, hi⟩; have h1 : i.1 = 6 := congrArg Fin.val hi; omega
   rw [mapDomain_notin_range _ _ hnr, zero_add, single_eq_same]
 · have hjlt : j.1 < 6 := by have := j.2; have : j.1 ≠ 6 := fun h => hj (Fin.ext h); omega
   let i : Fin 6 := ⟨j.1, hjlt⟩
   have hij : i.castSucc = j := Fin.ext rfl
   rw [← hij, mapDomain_apply (castSucc_injective 6),
    show (single (6 : Fin 7) (β 6)) i.castSucc = 0 by
     simp [single_apply, show i.castSucc ≠ (6 : Fin 7) from hij.symm ▸ hj],
    add_zero]; rfl
theorem csNe6 (i : Fin 6) : i.castSucc ≠ (6 : Fin 7) := fun h => by
 have h1 : i.1 = 6 := congrArg Fin.val h; omega
theorem init7Sp (α : Fin 6 →₀ ℕ) (k : ℕ) :
  inE7 (spE7 α k) = α ∧ (spE7 α k) 6 = k := by
 refine ⟨?_, ?_⟩
 · ext i; change (spE7 α k) i.castSucc = α i
   simp [spE7, mapDomain_apply (castSucc_injective 6), single_apply, csNe6 i]
 · simp only [spE7, Finsupp.add_apply, single_eq_same]
   rw [mapDomain_notin_range _ _ (by rintro ⟨i, hi⟩; exact csNe6 i hi), zero_add]
def r7Equiv : R7 ≃+* MvS (Fin 6) (PowerSeries ℚ) where
 toFun F α := PowerSeries.mk fun k => MvPowerSeries.coeff (spE7 α k) F
 invFun G β := PowerSeries.coeff (β 6) (MvPowerSeries.coeff (inE7 β) G)
 left_inv F := by
  ext β
  change PowerSeries.coeff (β 6) (PowerSeries.mk fun k => MvPowerSeries.coeff (spE7 (inE7 β) k) F) = _
  rw [coeff_mk, sp7Init]
 right_inv G := funext fun α => PowerSeries.ext fun k => by
  rw [coeff_mk]
  change PowerSeries.coeff ((spE7 α k) 6)
   (MvPowerSeries.coeff (inE7 (spE7 α k)) G) =
   PowerSeries.coeff k (MvPowerSeries.coeff α G)
  rw [(init7Sp α k).1, (init7Sp α k).2]
 map_add' F₁ F₂ := MvPowerSeries.ext fun α => PowerSeries.ext fun k => by
  let fn (F : R7) : MvS (Fin 6) (PowerSeries ℚ) :=
   fun α' => PowerSeries.mk fun k' => MvPowerSeries.coeff (spE7 α' k') F
  have hmk : ∀ F : R7, MvPowerSeries.coeff α (fn F) = PowerSeries.mk fun k' => MvPowerSeries.coeff (spE7 α k') F := fun _ => rfl
  change PowerSeries.coeff k (MvPowerSeries.coeff α (fn (F₁ + F₂))) = PowerSeries.coeff k (MvPowerSeries.coeff α (fn F₁ + fn F₂))
  rw [map_add, map_add, hmk, hmk, hmk, coeff_mk, coeff_mk, coeff_mk, map_add]
 map_mul' F₁ F₂ := MvPowerSeries.ext fun α => PowerSeries.ext fun k => by
  let fn (F : R7) : MvS (Fin 6) (PowerSeries ℚ) :=
   fun α' => PowerSeries.mk fun k' => MvPowerSeries.coeff (spE7 α' k') F
  have hmk : ∀ β F, MvPowerSeries.coeff β (fn F) = PowerSeries.mk fun k' => MvPowerSeries.coeff (spE7 β k') F := fun _ _ => rfl
  change PowerSeries.coeff k (MvPowerSeries.coeff α (fn (F₁ * F₂))) = PowerSeries.coeff k (MvPowerSeries.coeff α (fn F₁ * fn F₂))
  rw [hmk, coeff_mk, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, map_sum]; simp only [PowerSeries.coeff_mul, sum_sigma']
  refine sum_bij'
   (fun p _ => ⟨(inE7 p.1, inE7 p.2), (p.1 6, p.2 6)⟩)
   (fun q _ => (spE7 q.1.1 q.2.1, spE7 q.1.2 q.2.2))
   (fun p hp => by
    have h := mem_antidiagonal.mp hp
    refine mem_sigma.mpr ⟨mem_antidiagonal.mpr ?_, mem_antidiagonal.mpr ?_⟩
    · ext i; change (p.1 + p.2) i.castSucc = α i
      rw [h]; exact (congrArg (· i) (init7Sp α k).1)
    · change (p.1 + p.2) 6 = k; rw [h, (init7Sp α k).2])
   (fun q hq => by
    obtain ⟨h1, h2⟩ := mem_sigma.mp hq
    rw [mem_antidiagonal] at h1 h2 ⊢
    simp only [spE7, ← h1, ← h2, mapDomain_add, single_add]; abel)
   (fun p _ => Prod.ext (sp7Init p.1) (sp7Init p.2))
   (fun q _ => Sigma.ext
    (Prod.ext (init7Sp q.1.1 q.2.1).1 (init7Sp q.1.2 q.2.2).1)
    (heq_of_eq (Prod.ext (init7Sp q.1.1 q.2.1).2 (init7Sp q.1.2 q.2.2).2)))
   (fun p _ => by
    simp only [hmk, coeff_mk, sp7Init])
theorem r7Ent :
    r7Equiv ∘ entries1 cexM = shiftVars (PowerSeries ℚ) (PowerSeries.X : PowerSeries ℚ) 6 := by
  have hX : ∀ i : Fin 6, r7Equiv ((MvPowerSeries.X i.castSucc : R7)) = (MvPowerSeries.X i : MvS (Fin 6) (PowerSeries ℚ)) := fun i =>
    MvPowerSeries.ext fun α => PowerSeries.ext fun k => by
    have hl : MvPowerSeries.coeff α (r7Equiv ((MvPowerSeries.X i.castSucc : R7))) = PowerSeries.mk fun k' => MvPowerSeries.coeff (spE7 α k') ((MvPowerSeries.X i.castSucc : R7)) := rfl
    rw [hl, coeff_mk, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
    by_cases h : α = single i 1 ∧ k = 0
    · rcases h with ⟨rfl, rfl⟩
      rw [if_pos (by simp [spE7]), if_pos rfl, PowerSeries.coeff_zero_eq_constantCoeff, map_one]
    · rw [if_neg (fun he => h ⟨by
        have := (init7Sp α k).1; rw [he] at this; rw [← this]
        ext j; change (single i.castSucc 1 : Fin 7 →₀ ℕ) j.castSucc = _
        simp [single_apply, castSucc_inj],
        by have h2 := (init7Sp α k).2; rw [he] at h2
           simpa [single_apply, (csNe6 i).symm] using h2.symm⟩)]
      by_cases ha : α = single i 1
      · have hk : k ≠ 0 := fun hk0 => h ⟨ha, hk0⟩
        rw [if_pos ha, show (1 : PowerSeries ℚ) = PowerSeries.C 1 from rfl, PowerSeries.coeff_C, if_neg hk]
      · rw [if_neg ha, map_zero]
  have hZ : r7Equiv (MvPowerSeries.X 6) = MvPowerSeries.C (PowerSeries.X : PowerSeries ℚ) := MvPowerSeries.ext fun α => PowerSeries.ext fun k => by
    have hl : MvPowerSeries.coeff α (r7Equiv (MvPowerSeries.X 6)) = PowerSeries.mk fun k' => MvPowerSeries.coeff (spE7 α k') (MvPowerSeries.X 6) := rfl
    rw [hl, coeff_mk, MvPowerSeries.coeff_X, MvPowerSeries.coeff_C]
    by_cases ha : α = 0
    · subst ha; rw [if_pos rfl, PowerSeries.coeff_X]
      by_cases hk1 : k = 1
      · subst hk1; simp [spE7]
      · rw [if_neg (fun he => hk1 (by simpa [spE7] using congrArg (· (6 : Fin 7)) he)), if_neg hk1]
    · rw [if_neg ha, map_zero, if_neg (fun he => ha (by
        have := (init7Sp α k).1; rw [he] at this; rw [← this]
        ext j; change (single (6 : Fin 7) 1) j.castSucc = 0
        simp [single_apply, csNe6 j]))]
  funext a; fin_cases a
  · change r7Equiv (MvPowerSeries.X 6 * MvPowerSeries.X 0) = MvPowerSeries.C PowerSeries.X * MvPowerSeries.X 0
    rw [map_mul, hZ]; exact congrArg _ (hX 0)
  · change r7Equiv (MvPowerSeries.X 6 * MvPowerSeries.X 1) = MvPowerSeries.C PowerSeries.X * MvPowerSeries.X 1
    rw [map_mul, hZ]; exact congrArg _ (hX 1)
  · exact hX 2
  · exact hX 3
  · exact hX 4
  · exact hX 5
theorem psQInj :
  Module.Injective (PowerSeries ℚ) (Away (PowerSeries.X : PowerSeries ℚ)) := by
 let T := PowerSeries ℚ
 let z : T := PowerSeries.X
 let L := Away z
 have hunit : ∀ a : T, a ≠ 0 → IsUnit (algebraMap T L a) := fun a ha => by
  obtain ⟨u, hu⟩ := X_pow_order_dvd (φ := a)
  have hord_ne : a.order ≠ ⊤ := by rwa [ne_eq, order_eq_top]
  set n := a.order.toNat
  have ha_eq : a = z ^ n * u := by
   simpa [z, n, ENat.coe_toNat hord_ne] using hu
  have hu_unit : IsUnit u := by
   rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
   have hc := congrArg (PowerSeries.coeff n) ha_eq
   have hcx : PowerSeries.coeff n (z ^ n * u) = PowerSeries.coeff 0 u := by
    simpa [z] using coeff_X_pow_mul u n 0
   rw [hcx] at hc
   have hne : PowerSeries.coeff n a ≠ 0 := by
    simpa [n, ENat.coe_toNat hord_ne] using coeff_order ha
   rwa [← PowerSeries.coeff_zero_eq_constantCoeff, ← hc]
  rw [ha_eq, map_mul, map_pow]; exact ((map_units L (⟨z, 1, pow_one z⟩ : powers z)).pow n).mul (hu_unit.map _)
 refine Module.Baer.injective fun J g => ?_
 obtain ⟨a, rfl⟩ := IsPrincipalIdealRing.principal J
 by_cases ha : a = 0
 · refine ⟨0, fun x hx => ?_⟩
   obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
   subst ha
   have hx0 : (⟨0 * c, hx⟩ : Ideal.span ({(0 : T)} : Set T)) = 0 := Subtype.ext (zero_mul c)
   rw [hx0, map_zero]; rfl
 · obtain ⟨u, hu⟩ := hunit a ha
   let e : L := (↑u⁻¹ : L) * g ⟨a, Ideal.subset_span rfl⟩
   refine ⟨toSpanSingleton T L e, fun x hx => ?_⟩
   obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx
   have hsub : (⟨a * c, hx⟩ : Ideal.span ({a} : Set T)) = c • ⟨a, Ideal.subset_span rfl⟩ := Subtype.ext (mul_comm a c)
   rw [toSpanSingleton_apply, hsub, map_smul]; simp only [e, Algebra.smul_def, map_mul]
   calc
    algebraMap T L a * algebraMap T L c * (↑u⁻¹ * g ⟨a, Ideal.subset_span rfl⟩)
     = algebraMap T L c * ((↑u * ↑u⁻¹ : L) * g ⟨a, Ideal.subset_span rfl⟩) := by rw [hu]; ring
    _ = _ := by rw [Units.mul_inv, one_mul]
theorem psQDim : ringKrullDim (PowerSeries ℚ) = 1 := by
 let T := PowerSeries ℚ
 let m : Ideal T := Ideal.span ({(PowerSeries.X : T)} : Set T)
 have hm_prime : m.IsPrime := by
  have hker : RingHom.ker (PowerSeries.constantCoeff (R := ℚ)) = m := by
   ext f; simp only [RingHom.mem_ker, m, mem_span_singleton, X_dvd_iff]
  rw [← hker]; exact (isDomain_iff_prime _).mp <| (RingHom.quotientKerEquivOfSurjective (f := PowerSeries.constantCoeff (R := ℚ))
     (fun c => ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩)).toMulEquiv.isDomain ℚ
 have hbot_prime : (⊥ : Ideal T).IsPrime := bot_prime
 have hprime_dich : ∀ P : PrimeSpectrum T, P.asIdeal = ⊥ ∨ P.asIdeal = m := fun P => by
  by_cases h0 : P.asIdeal = ⊥
  · exact Or.inl h0
  · refine Or.inr (le_antisymm (fun f hf => ?_) ?_)
    · by_contra hfm
      have hunit : IsUnit f := by
       rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
       dsimp only [m] at hfm; rwa [mem_span_singleton, X_dvd_iff] at hfm
      exact P.isPrime.ne_top (eq_top_of_isUnit_mem P.asIdeal hf hunit)
    · obtain ⟨f, hfP, hf0⟩ : ∃ f ∈ P.asIdeal, f ≠ 0 := by
       by_contra hall; push Not at hall; exact h0 (le_antisymm (fun x hx => hall x hx) bot_le)
      have hord : f.order ≠ ⊤ := by rwa [ne_eq, order_eq_top]
      obtain ⟨u, hu⟩ := X_pow_order_dvd (φ := f)
      have hfeq : f = PowerSeries.X ^ f.order.toNat * u := by
       simpa [ENat.coe_toNat hord] using hu
      have hu_unit : IsUnit u := by
       rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
       have hc := congrArg (PowerSeries.coeff f.order.toNat) hfeq
       have hcx : PowerSeries.coeff f.order.toNat (PowerSeries.X ^ f.order.toNat * u) = PowerSeries.coeff 0 u := by simpa using coeff_X_pow_mul u f.order.toNat 0
       rw [hcx] at hc
       have hne : PowerSeries.coeff f.order.toNat f ≠ 0 := by
        simpa [ENat.coe_toNat hord] using coeff_order hf0
       rwa [← PowerSeries.coeff_zero_eq_constantCoeff, ← hc]
      have hn0 : f.order.toNat ≠ 0 := fun hz => by
       have hfP' := hfP; rw [hfeq, hz, pow_zero, one_mul] at hfP'
       exact P.isPrime.ne_top (eq_top_of_isUnit_mem P.asIdeal hfP' hu_unit)
      rw [hfeq] at hfP
      have hXP : PowerSeries.X ∈ P.asIdeal := P.isPrime.mem_of_pow_mem f.order.toNat
       ((P.isPrime.mul_mem_iff_mem_or_mem.mp hfP).resolve_right
        fun huP => P.isPrime.ne_top (eq_top_of_isUnit_mem P.asIdeal huP hu_unit))
      exact Ideal.span_le.mpr (singleton_subset_iff.mpr hXP)
 apply le_antisymm
 · rw [ringKrullDim, Order.krullDim, iSup_le_iff]
   intro s
   have hlen : s.length ≤ 1 := by
    by_contra hgt
    have h01 : (s ⟨0, by omega⟩).asIdeal < (s ⟨1, by omega⟩).asIdeal := s.strictMono (show (⟨0, by omega⟩ : Fin (s.length + 1)) < ⟨1, by omega⟩ by simp [Fin.lt_def])
    have h12 : (s ⟨1, by omega⟩).asIdeal < (s ⟨2, by omega⟩).asIdeal := s.strictMono (show (⟨1, by omega⟩ : Fin (s.length + 1)) < ⟨2, by omega⟩ by simp [Fin.lt_def])
    rcases hprime_dich (s ⟨0, by omega⟩) with h0 | h0 <;>
     rcases hprime_dich (s ⟨1, by omega⟩) with h1 | h1 <;>
     rcases hprime_dich (s ⟨2, by omega⟩) with h2 | h2
    all_goals
     rw [h0, h1] at h01; rw [h1, h2] at h12
     first | exact lt_irrefl _ h01 | exact lt_irrefl _ h12
           | exact not_lt_bot h01 | exact not_lt_bot h12
   exact WithBot.coe_le_coe.mpr (by exact_mod_cast hlen)
 · let p0 : PrimeSpectrum T := ⟨⊥, hbot_prime⟩
   let p1 : PrimeSpectrum T := ⟨m, hm_prime⟩
   have hlt : p0 < p1 := lt_of_le_of_ne bot_le fun h =>
    (PowerSeries.X_ne_zero (R := ℚ)) (by
     have hm0 : m = ⊥ := (congrArg PrimeSpectrum.asIdeal h).symm
     have hx : (PowerSeries.X : T) ∈ m := Ideal.subset_span rfl
     rw [hm0] at hx; simpa using hx)
   let s : LTSeries (PrimeSpectrum T) :=
    { length := 1, toFun := ![p0, p1],
      step := fun i => by fin_cases i; exact hlt }
   exact le_iSup (fun t : LTSeries (PrimeSpectrum T) => ((t.length : ℕ∞) : WithBot ℕ∞)) s
theorem rEqvDims {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {M₁ M₂ : Type} [AddCommGroup M₁] [Module R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂]
    (f : M₁ ≃+ M₂) (hf : ∀ (r : R₁) (x : M₁), f (r • x) = e r • f x)
    (hinj : Module.Injective R₂ M₂) (hnt : Nontrivial M₂) :
    injectiveDimension (ModuleCat.of R₁ M₁) = 0 ∧ fgSubmoduleKrullDim R₁ M₁ = fgSubmoduleKrullDim R₂ M₂ := by
  have hfsym : ∀ (r : R₂) (y : M₂), f.symm (r • y) = e.symm r • f.symm y := fun r y =>
    f.injective (by rw [f.apply_symm_apply, hf, e.apply_symm_apply, f.apply_symm_apply])
  have hinj1 : Module.Injective R₁ M₁ := Module.Baer.injective fun J g => by
    let J₂ : Ideal R₂ := J.map e.toRingHom
    have hmem : ∀ y : R₂, y ∈ J₂ ↔ e.symm y ∈ J := fun y => by
      refine ⟨fun h => span_induction (p := fun y _ => e.symm y ∈ J)
        (by rintro _ ⟨x, hx, rfl⟩; simpa using hx) (by simp)
        (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact J.add_mem h₁ h₂)
        (fun r x _ hx => by rw [smul_eq_mul, map_mul]; exact J.mul_mem_left _ hx) h,
        fun h => by dsimp only [J₂]; rw [← e.apply_symm_apply y]; exact mem_map_of_mem e.toRingHom h⟩
    let g₂ : J₂ →ₗ[R₂] M₂ :=
      { toFun := fun y => f (g ⟨e.symm y.1, (hmem y.1).mp y.2⟩)
        map_add' := fun y₁ y₂ => by
          rw [← map_add, ← map_add]; congr 2; ext; simp
        map_smul' := fun r y => by
          simp only [RingHom.id_apply]
          have hsub : (⟨e.symm (r • y).1, (hmem (r • y).1).mp (r • y).2⟩ : J) = e.symm r • ⟨e.symm y.1, (hmem y.1).mp y.2⟩ := Subtype.ext (map_mul e.symm r y.1)
          rw [hsub, g.map_smul, hf, e.apply_symm_apply] }
    obtain ⟨ψ, hψ⟩ := hinj.out J₂.subtype Subtype.val_injective g₂
    refine ⟨{ toFun := fun r => f.symm (ψ (e r))
              map_add' := fun r₁ r₂ => by simp [map_add]
              map_smul' := fun r₁ r₂ => by
                change f.symm (ψ (e (r₁ * r₂))) = r₁ • f.symm (ψ (e r₂))
                rw [map_mul, show e r₁ * e r₂ = e r₁ • e r₂ from rfl, ψ.map_smul, hfsym, e.symm_apply_apply] },
      fun x hx => ?_⟩
    have hx₂ : e x ∈ J₂ := (hmem (e x)).mpr (by simpa using hx)
    have h1 : ψ (e x) = g₂ ⟨e x, hx₂⟩ := hψ ⟨e x, hx₂⟩
    change f.symm (ψ (e x)) = g ⟨x, hx⟩
    rw [h1]; change f.symm (f _) = _; rw [f.symm_apply_apply]; exact congrArg g (Subtype.ext (e.symm_apply_apply x))
  have _ : Nontrivial M₁ := f.symm.injective.nontrivial
  have _ : Injective (ModuleCat.of R₁ M₁) := (Module.injective_iff_injective_object R₁ M₁).mp hinj1
  have hle : injectiveDimension (ModuleCat.of R₁ M₁) ≤ (0 : ℕ) := (injectiveDimension_le_iff _ 0).mpr inferInstance
  have hne : injectiveDimension (ModuleCat.of R₁ M₁) ≠ ⊥ := fun hb => by
    have hiz : IsZero (ModuleCat.of R₁ M₁) := (injectiveDimension_eq_bot_iff (ModuleCat.of R₁ M₁)).mp hb
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M₁
    have hid := hiz.eq_of_src (CategoryStruct.id (ModuleCat.of R₁ M₁)) 0
    exact hxy (by
      have hlin := congrArg ModuleCat.Hom.hom hid
      have hx : x = 0 := congr_fun hlin x
      have hy : y = 0 := congr_fun hlin y
      exact hx.trans hy.symm)
  have hd0 : injectiveDimension (ModuleCat.of R₁ M₁) = 0 := by
    cases h : injectiveDimension (ModuleCat.of R₁ M₁) with
    | bot => exact absurd h hne
    | coe a =>
      rw [h] at hle; exact congrArg WithBot.some (nonpos_iff_eq_zero.mp (WithBot.coe_le_coe.mp hle))
  refine ⟨hd0, ?_⟩
  have hmap : ∀ (A B : Type) [CommRing A] [CommRing B] (ea : A ≃+* B)
      (X Y : Type) [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module B Y]
      (fa : X ≃+ Y) (hfa : ∀ r x, fa (r • x) = ea r • fa x),
      fgSubmoduleKrullDim A X ≤ fgSubmoduleKrullDim B Y := by
    intro A B _ _ ea X Y _ _ _ _ fa hfa
    refine iSup₂_le fun N hN => ?_
    letI : DecidableEq Y := Classical.decEq Y
    obtain ⟨S, hS⟩ := hN
    let NB : Submodule B Y :=
      { carrier := fa '' (N : Set X)
        zero_mem' := ⟨0, N.zero_mem, map_zero fa⟩
        add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, N.add_mem ha hb, map_add fa a b⟩
        smul_mem' := by
          rintro r _ ⟨a, ha, rfl⟩
          exact ⟨ea.symm r • a, N.smul_mem _ ha, by rw [hfa, ea.apply_symm_apply]⟩ }
    have hNB_fg : NB.FG := ⟨S.image (fa : X → Y), le_antisymm
      (span_le.mpr fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact ⟨x, hS ▸ subset_span hx, rfl⟩)
      (by
        rintro _ ⟨x, hx, rfl⟩; rw [← hS] at hx
        refine span_induction (p := fun x _ => fa x ∈ Submodule.span B ↑(S.image (fa : X → Y)))
          (fun s hs => subset_span (mem_image_of_mem (fa : X → Y) hs))
          (by simp) (fun _ _ _ _ h₁ h₂ => by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
          (fun r a _ ha => by rw [hfa]; exact Submodule.smul_mem _ (ea r) ha) hx)⟩
    have hquot : (A ⧸ N.annihilator) ≃+* (B ⧸ NB.annihilator) := quotEquivOfEq (show N.annihilator.map ea.toRingHom = NB.annihilator by
        ext r; simp only [mem_annihilator, NB]
        refine ⟨fun h y hy => ?_, fun h => ?_⟩
        · obtain ⟨x, hx, rfl⟩ := hy
          refine span_induction (p := fun r _ => r • fa x = 0)
            (by rintro _ ⟨a, ha, rfl⟩; change ea a • fa x = 0; rw [← hfa, mem_annihilator.mp ha x hx, map_zero])
            (by simp) (fun _ _ _ _ h₁ h₂ => by rw [add_smul, h₁, h₂, add_zero])
            (fun b a _ ha => by rw [smul_eq_mul, mul_smul, ha, smul_zero]) h
        · have : ea.symm r ∈ N.annihilator := mem_annihilator.mpr fun x hx =>
            fa.injective (by rw [hfa, ea.apply_symm_apply, map_zero]; exact h (fa x) ⟨x, hx, rfl⟩)
          have hm : ea (ea.symm r) ∈ Ideal.map ea.toRingHom N.annihilator := mem_map_of_mem ea.toRingHom this
          rwa [ea.apply_symm_apply] at hm) |> fun hq =>
      (quotientEquiv N.annihilator (N.annihilator.map ea.toRingHom) ea rfl).trans hq
    rw [ringKrullDim_eq_of_ringEquiv hquot]; exact le_iSup₂ (f := fun (M : Submodule B Y) (_ : M.FG) => ringKrullDim (B ⧸ M.annihilator))
      NB hNB_fg
  exact le_antisymm (hmap R₁ R₂ e M₁ M₂ f hf) (hmap R₂ R₁ e.symm M₂ M₁ f.symm hfsym)
theorem topCechREqv {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (e : R₁ ≃+* R₂) {m : ℕ} (g : Fin m → R₁) {g₂ : Fin m → R₂} (hg : e ∘ g = g₂) :
    ∃ f : TopCech g R₁ ≃+ TopCech g₂ R₂, ∀ (r : R₁) (x : TopCech g R₁), f (r • x) = e r • f x := by
  subst hg
  have hP : e (∏ j : Fin m, g j) = ∏ j : Fin m, (e ∘ g) j := map_prod e g univ
  have hmemF : ∀ s : powers (∏ j : Fin m, g j), e s.1 ∈ powers (∏ j : Fin m, (e ∘ g) j) := fun s => by
    obtain ⟨k, hk⟩ := s.2; exact ⟨k, by rw [← hk, map_pow, hP]⟩
  have hmemG : ∀ s : powers (∏ j : Fin m, (e ∘ g) j), e.symm s.1 ∈ powers (∏ j : Fin m, g j) := fun s => by
    obtain ⟨k, hk⟩ := s.2; exact ⟨k, by rw [← hk, map_pow, ← hP, e.symm_apply_apply]⟩
  let lcF : LocalizedModule (powers (∏ j : Fin m, g j)) R₁ →+ LocalizedModule (powers (∏ j : Fin m, (e ∘ g) j)) R₂ :=
    { toFun := fun z => liftOn z
        (fun p => LocalizedModule.mk (e p.1) ⟨e p.2.1, hmemF p.2⟩)
        (fun p₁ p₂ ⟨t, ht⟩ => mk_eq.mpr ⟨⟨e t.1, hmemF t⟩, by
          simpa [smul_def, smul_eq_mul, ← map_mul] using congrArg e ht⟩)
      map_zero' := by
        rw [← zero_mk 1, liftOn_mk, map_zero, zero_mk]
      map_add' := fun x y => by
        induction x using induction_on with
        | h a₁ s₁ =>
          induction y using induction_on with
          | h a₂ s₂ =>
            rw [mk_add_mk]; simp only [liftOn_mk, mk_add_mk]
            refine mk_eq.mpr ⟨1, ?_⟩
            simp only [smul_def, coe_mul, one_smul, smul_eq_mul,
              map_add, map_mul] }
  let locG : LocalizedModule (powers (∏ j : Fin m, (e ∘ g) j)) R₂ →+ LocalizedModule (powers (∏ j : Fin m, g j)) R₁ :=
    { toFun := fun z => liftOn z
        (fun p => LocalizedModule.mk (e.symm p.1) ⟨e.symm p.2.1, hmemG p.2⟩)
        (fun p₁ p₂ ⟨t, ht⟩ => mk_eq.mpr ⟨⟨e.symm t.1, hmemG t⟩, by
          simpa [smul_def, smul_eq_mul, ← map_mul] using congrArg e.symm ht⟩)
      map_zero' := by
        rw [← zero_mk 1, liftOn_mk, map_zero, zero_mk]
      map_add' := fun x y => by
        induction x using induction_on with
        | h a₁ s₁ =>
          induction y using induction_on with
          | h a₂ s₂ =>
            rw [mk_add_mk]; simp only [liftOn_mk, mk_add_mk]
            refine mk_eq.mpr ⟨1, ?_⟩
            simp only [smul_def, coe_mul, one_smul, smul_eq_mul,
              map_add, map_mul] }
  have hsF : ∀ z ∈ topCechSub g R₁, lcF z ∈ topCechSub (e ∘ g) R₂ := fun z hz => by
    refine iSup_induction _ (motive := fun w => lcF w ∈ topCechSub (e ∘ g) R₂) hz
      ?_ (by rw [map_zero]; exact zero_mem _) (fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
    rintro j _ ⟨y, rfl⟩
    induction y using induction_on with
    | h v s =>
      obtain ⟨k, hk⟩ := s.2
      have hs : s = ⟨(∏ i ∈ univ.erase j, g i) ^ k, pMem _ k⟩ := Subtype.ext hk.symm
      subst hs
      have hPf1 : (∏ i : Fin m, g i) = (∏ i ∈ univ.erase j, g i) * g j := by
        simpa [mul_comm] using (mul_prod_erase univ g (mem_univ j)).symm
      have hPf2 : (∏ i : Fin m, (e ∘ g) i) = (∏ i ∈ univ.erase j, (e ∘ g) i) * (e ∘ g) j := by
        simpa [mul_comm] using (mul_prod_erase univ (e ∘ g) (mem_univ j)).symm
      rw [lResM _ hPf1 R₁ v k]
      have hmk : lcF (LocalizedModule.mk (g j ^ k • v) ⟨(∏ i : Fin m, g i) ^ k, pMem _ k⟩) = LocalizedModule.mk ((e ∘ g) j ^ k • e v)
            ⟨(∏ i : Fin m, (e ∘ g) i) ^ k, pMem _ k⟩ := by
        change LocalizedModule.mk _ _ = _
        exact mk_eq.mpr ⟨1, by
          simp only [smul_def, one_smul, smul_eq_mul, map_mul, map_pow, hP]; rfl⟩
      rw [hmk, ← lResM (prod_dvd_prod_of_subset (univ.erase j) univ
        (e ∘ g) (subset_univ _)) hPf2 R₂ (e v) k]
      exact mem_iSup_of_mem j ⟨_, rfl⟩
  have hsubG : ∀ z ∈ topCechSub (e ∘ g) R₂, locG z ∈ topCechSub g R₁ := fun z hz => by
    refine iSup_induction _ (motive := fun w => locG w ∈ topCechSub g R₁) hz
      ?_ (by rw [map_zero]; exact zero_mem _) (fun _ _ h₁ h₂ => by rw [map_add]; exact add_mem h₁ h₂)
    rintro j _ ⟨y, rfl⟩
    induction y using induction_on with
    | h v s =>
      obtain ⟨k, hk⟩ := s.2
      have hs : s = ⟨(∏ i ∈ univ.erase j, (e ∘ g) i) ^ k, pMem _ k⟩ := Subtype.ext hk.symm
      subst hs
      have hPf1 : (∏ i : Fin m, g i) = (∏ i ∈ univ.erase j, g i) * g j := by
        simpa [mul_comm] using (mul_prod_erase univ g (mem_univ j)).symm
      have hPf2 : (∏ i : Fin m, (e ∘ g) i) = (∏ i ∈ univ.erase j, (e ∘ g) i) * (e ∘ g) j := by
        simpa [mul_comm] using (mul_prod_erase univ (e ∘ g) (mem_univ j)).symm
      rw [lResM _ hPf2 R₂ v k]
      have hmk : locG (LocalizedModule.mk ((e ∘ g) j ^ k • v)
            ⟨(∏ i : Fin m, (e ∘ g) i) ^ k, pMem _ k⟩) =
          LocalizedModule.mk (g j ^ k • e.symm v) ⟨(∏ i : Fin m, g i) ^ k, pMem _ k⟩ := by
        change LocalizedModule.mk _ _ = _
        exact mk_eq.mpr ⟨1, by
          have hPk : e.symm ((∏ i : Fin m, (e ∘ g) i) ^ k) = (∏ i : Fin m, g i) ^ k := by
            rw [map_pow, ← hP, e.symm_apply_apply]
          have hgk : e.symm ((e ∘ g) j ^ k • v) = g j ^ k • e.symm v := by
            simp only [smul_eq_mul, map_mul, map_pow, Function.comp_apply, e.symm_apply_apply]
          simp only [smul_def, one_smul, hPk, hgk]⟩
      rw [hmk, ← lResM (prod_dvd_prod_of_subset (univ.erase j) univ g
        (subset_univ _)) hPf1 R₁ (e.symm v) k]
      exact mem_iSup_of_mem j ⟨_, rfl⟩
  refine ⟨{ toFun := QuotientAddGroup.map (topCechSub g R₁).toAddSubgroup
              (topCechSub (e ∘ g) R₂).toAddSubgroup lcF hsF
            invFun := QuotientAddGroup.map (topCechSub (e ∘ g) R₂).toAddSubgroup
              (topCechSub g R₁).toAddSubgroup locG hsubG
            left_inv := fun x => by
              induction x using Submodule.Quotient.induction_on with
              | H z =>
                induction z using induction_on with
                | h a s =>
                  refine congrArg (Submodule.Quotient.mk (p := topCechSub g R₁))
                    (mk_eq.mpr ⟨1, ?_⟩)
                  simp [smul_def, smul_eq_mul]
            right_inv := fun y => by
              induction y using Submodule.Quotient.induction_on with
              | H z =>
                induction z using induction_on with
                | h a s =>
                  refine congrArg (Submodule.Quotient.mk (p := topCechSub (e ∘ g) R₂))
                    (mk_eq.mpr ⟨1, ?_⟩)
                  simp [smul_def, smul_eq_mul]
            map_add' := map_add _ }, fun r x => by
    induction x using Submodule.Quotient.induction_on with
    | H z =>
      induction z using induction_on with
      | h a s =>
        rw [← mk_smul, smul'_mk, smul_eq_mul]
        change Submodule.Quotient.mk (p := topCechSub (e ∘ g) R₂)
            (LocalizedModule.mk (e (r * a)) ⟨e s.1, hmemF s⟩) =
          e r • Submodule.Quotient.mk (p := topCechSub (e ∘ g) R₂)
            (LocalizedModule.mk (e a) ⟨e s.1, hmemF s⟩)
        rw [← mk_smul, smul'_mk, smul_eq_mul, map_mul]⟩
theorem cexH3Ne :
  injectiveDimension
   ((localCohomology cexI 3).obj (ModuleCat.of R7 R7)) ≠
  fgSubmoduleKrullDim R7
   ((localCohomology cexI 3).obj (ModuleCat.of R7 R7)) := by
 let T := PowerSeries ℚ
 let z : T := PowerSeries.X
 let L := Away z
 let R6 := MvS (Fin 6) T
 let E6 := InvPoly T 6 L
 have hz : z ∈ nonZeroDivisors T := mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero
 have _ : Module.Injective T L := psQInj
 have hinjTL : Function.Injective (algebraMap T L) := IsLocalization.injective L (powers_le.mpr hz)
 have _ : Nontrivial L := ⟨0, 1, fun h => zero_ne_one (hinjTL (by simpa using h))⟩
 have _ : Module.IsTorsionFree T L := Module.IsTorsionFree.of_smul_eq_zero fun a x hax => by
   by_cases ha : a = 0
   · exact Or.inl ha
   · refine Or.inr ?_
     obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj (powers z) x
     have h0 : algebraMap T L (a * r) = algebraMap T L 0 := by
      rw [map_mul, map_zero, ← hrs, ← mul_assoc]
      have hax' : algebraMap T L a * x = 0 := by rwa [Algebra.smul_def] at hax
      rw [hax', zero_mul]
     have hr0 : r = 0 := (mul_eq_zero.mp (hinjTL h0)).resolve_left ha
     rw [hr0, map_zero] at hrs; exact (map_units L s).mul_left_eq_zero.mp hrs
 have hinjE : Module.Injective R6 E6 := ipInj T 6 L
 have hntE : Nontrivial E6 := ⟨0, (single 0 (1 : L) : (Fin 6 →₀ ℕ) →₀ L), fun h =>
   (one_ne_zero (α := L)) (by
    have hc : (0 : L) = (single (0 : Fin 6 →₀ ℕ) (1 : L)) 0 := congrArg (fun f : (Fin 6 →₀ ℕ) →₀ L => f 0) h
    rw [single_eq_same] at hc; exact hc.symm)⟩
 let eLC : (((localCohomology cexI 3).obj (ModuleCat.of R7 R7)) : Type) ≃ₗ[R7]
   TopCech (entries1 cexM) R7 :=
  (lcTopEqvCech (by omega) (minors2 cexM) cexI rfl R7).trans
   (topCechMin2Ent1 cexM)
 obtain ⟨eTop, heTop_smul⟩ := topCechREqv r7Equiv (entries1 cexM) r7Ent
 let eSh : TopCech (shiftVars T z 6) R6 ≃ₗ[R6] E6 := topCechShiftInv T z hz (by omega)
 let fullAdd : (((localCohomology cexI 3).obj (ModuleCat.of R7 R7)) : Type) ≃+ E6 := eLC.toAddEquiv.trans (eTop.trans eSh.toAddEquiv)
 have hfull_smul : ∀ r x, fullAdd (r • x) = r7Equiv r • fullAdd x := fun r x => by
  dsimp only [fullAdd, AddEquiv.trans_apply]
  rw [show eLC.toAddEquiv (r • x) = r • eLC.toAddEquiv x from eLC.map_smul r x, heTop_smul, show eSh.toAddEquiv (r7Equiv r • _) = r7Equiv r • eSh.toAddEquiv _ from
    eSh.map_smul _ _]
 obtain ⟨hinj0, hdE⟩ := rEqvDims r7Equiv fullAdd hfull_smul hinjE hntE
 rw [hinj0, hdE, ipFgDim T 6 L, psQDim]; exact zero_ne_one
end Sec4A
end MO249575Proof
end
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_249575.main) := fun h =>
  MO249575Proof.cexH3Ne
    (h ℚ 7 MO249575Proof.cexI MO249575Proof.cexIsCM 3)
