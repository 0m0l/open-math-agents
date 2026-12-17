import OMAReductions.R_mo_181518_R1_H2_R1_H4_R1_H1_R1

open scoped BigOperators
open MvPolynomial

namespace MO181518

section PowerEvaluation
noncomputable def GPoly (N : ℕ) : Polynomial (MvPolynomial (Fin (N + 1)) ℂ) :=
  ∑ j : Fin (N + 1), Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ (N - j.1)
noncomputable def cCoeff (m N : ℕ) (r : Fin (N * m + 1)) : MvPolynomial (Fin (N + 1)) ℂ :=
  ((GPoly N) ^ m).coeff (N * m - r.1)
lemma coeff_GPoly_isHomogeneous (N k : ℕ) :
    ((GPoly N).coeff k).IsHomogeneous 1 := by
  dsimp [GPoly]
  rw [Polynomial.finsetSum_coeff]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact MvPolynomial.isHomogeneous_X ℂ j
  · exact MvPolynomial.isHomogeneous_zero _ _ _
lemma coeff_GPoly_pow_isHomogeneous (m N k : ℕ) :
    (((GPoly N) ^ m).coeff k).IsHomogeneous m := by
  induction m generalizing k with
  | zero =>
    simp only [pow_zero, Polynomial.coeff_one]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  | succ m ih =>
    rw [pow_succ, Polynomial.coeff_mul]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ => ?_
    exact (ih x.1).mul (coeff_GPoly_isHomogeneous N x.2)
lemma cCoeff_isHomogeneous (m N : ℕ) (r : Fin (N * m + 1)) :
    (cCoeff m N r).IsHomogeneous m :=
  coeff_GPoly_pow_isHomogeneous m N (N * m - r.1)
end PowerEvaluation

section HomogPoly
def Homog (b : ℕ) (m : ℤ) : Submodule ℂ (MvPolynomial (Fin (b + 1)) ℂ) where
  carrier := {p | ∀ s ∈ p.support, (∑ i : Fin (b + 1), (s i : ℤ)) = m}
  zero_mem' s hs := by simp at hs
  add_mem' {p q} hp hq s hs := by
    rcases Finset.mem_union.mp (MvPolynomial.support_add hs) with hsp | hsq
    · exact hp s hsp
    · exact hq s hsq
  smul_mem' c {p} hp s hs := by
    have hsp : s ∈ p.support := by
      have hc : coeff s (c • p) ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_smul, smul_eq_mul] at hc
      exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hc)
    exact hp s hsp
lemma mem_Homog {b : ℕ} {m : ℤ} {p : MvPolynomial (Fin (b + 1)) ℂ} :
    p ∈ Homog b m ↔ ∀ s ∈ p.support, (∑ i : Fin (b + 1), (s i : ℤ)) = m := Iff.rfl
lemma isHomogeneous_iff_mem_Homog {b n : ℕ} {p : MvPolynomial (Fin (b + 1)) ℂ} :
    p.IsHomogeneous n ↔ p ∈ Homog b (n : ℤ) := by
  rw [mem_Homog]
  constructor
  · intro h s hs
    have hd := h (MvPolynomial.mem_support_iff.mp hs)
    have hnat : (∑ i : Fin (b + 1), s i) = n := by
      simpa [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum_fintype] using hd
    exact_mod_cast hnat
  · intro h s hcs
    have hs : s ∈ p.support := MvPolynomial.mem_support_iff.mpr hcs
    have hint := h s hs
    have hnat : (∑ i : Fin (b + 1), s i) = n := by exact_mod_cast hint
    simpa [Finsupp.weight_apply, Finsupp.degree, Finsupp.sum_fintype] using hnat
end HomogPoly
section GradedModules
structure GradedMod (b : ℕ) where
  comp : ℤ → Type
  addCommGroup : ∀ n, AddCommGroup (comp n)
  module : ∀ n, Module ℂ (comp n)
  mulZ : ∀ (_k : Fin (b + 1)) (n : ℤ),
    letI := addCommGroup n; letI := module n
    letI := addCommGroup (n + 1); letI := module (n + 1)
    comp n →ₗ[ℂ] comp (n + 1)
  mulZ_comm : ∀ (i j : Fin (b + 1)) (n : ℤ) (x : comp n),
    mulZ i (n + 1) (mulZ j n x) = mulZ j (n + 1) (mulZ i n x)
instance instAddCommGroupGradedMod {b : ℕ} (M : GradedMod b) (n : ℤ) :
    AddCommGroup (M.comp n) := M.addCommGroup n
instance instModuleGradedMod {b : ℕ} (M : GradedMod b) (n : ℤ) :
    Module ℂ (M.comp n) := M.module n
def castComp {b : ℕ} (M : GradedMod b) {n₁ n₂ : ℤ} (h : n₁ = n₂) :
    M.comp n₁ →ₗ[ℂ] M.comp n₂ :=
  h ▸ LinearMap.id
lemma castComp_rfl {b : ℕ} (M : GradedMod b) (n : ℤ) (x : M.comp n) :
    castComp M rfl x = x := rfl
lemma castComp_self {b : ℕ} (M : GradedMod b) {n : ℤ} (h : n = n) (x : M.comp n) :
    castComp M h x = x := rfl
lemma castComp_trans {b : ℕ} (M : GradedMod b) {n₁ n₂ n₃ : ℤ} (h₁ : n₁ = n₂) (h₂ : n₂ = n₃)
    (x : M.comp n₁) : castComp M h₂ (castComp M h₁ x) = castComp M (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl
lemma castComp_mulZ {b : ℕ} (M : GradedMod b) (k : Fin (b + 1)) {n₁ n₂ : ℤ} (h : n₁ = n₂)
    (x : M.comp n₁) :
    M.mulZ k n₂ (castComp M h x) = castComp M (congrArg (· + 1) h) (M.mulZ k n₁ x) := by
  subst h; rfl
structure GradedHom {b : ℕ} (M N : GradedMod b) where
  toFun : ∀ n : ℤ, M.comp n →ₗ[ℂ] N.comp n
  comm_mulZ : ∀ (k : Fin (b + 1)) (n : ℤ) (x : M.comp n),
    toFun (n + 1) (M.mulZ k n x) = N.mulZ k n (toFun n x)
namespace GradedHom
def id {b : ℕ} (M : GradedMod b) : GradedHom M M where
  toFun _ := LinearMap.id
  comm_mulZ _ _ _ := rfl
def comp {b : ℕ} {M N P : GradedMod b} (g : GradedHom N P) (f : GradedHom M N) :
    GradedHom M P where
  toFun n := (g.toFun n).comp (f.toFun n)
  comm_mulZ k n x := by
    simp only [LinearMap.comp_apply, f.comm_mulZ, g.comm_mulZ]
def zero {b : ℕ} (M N : GradedMod b) : GradedHom M N where
  toFun _ := 0
  comm_mulZ _ _ _ := by simp
def neg {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) : GradedHom M N where
  toFun n := -f.toFun n
  comm_mulZ k n x := by
    simp only [LinearMap.neg_apply, map_neg, f.comm_mulZ]
end GradedHom
end GradedModules
section Localization
def mulList {b : ℕ} (M : GradedMod b) :
    ∀ (l : List (Fin (b + 1))) (n : ℤ), M.comp n →ₗ[ℂ] M.comp (n + l.length)
  | [], n => castComp M (by simp)
  | k :: l, n =>
    (castComp M (by simp; omega)).comp ((M.mulZ k (n + l.length)).comp (mulList M l n))
lemma mulList_castComp {b : ℕ} (M : GradedMod b) (l : List (Fin (b + 1)))
    {n₁ n₂ : ℤ} (h : n₁ = n₂) (x : M.comp n₁) :
    mulList M l n₂ (castComp M h x) = castComp M (by omega) (mulList M l n₁ x) := by
  subst h; rfl
lemma mulList_append {b : ℕ} (M : GradedMod b) (l₁ l₂ : List (Fin (b + 1))) (n : ℤ)
    (x : M.comp n) :
    mulList M (l₁ ++ l₂) n x =
      castComp M (by simp; omega) (mulList M l₁ (n + l₂.length) (mulList M l₂ n x)) := by
  induction l₁ with
  | nil =>
    simp [mulList, castComp_trans, castComp_rfl]
  | cons k l₁ ih =>
    simp only [List.cons_append, mulList, LinearMap.comp_apply, ih, castComp_mulZ, castComp_trans]
lemma mulList_eq_of_eq {b : ℕ} (M : GradedMod b) {l₁ l₂ : List (Fin (b + 1))} (h : l₁ = l₂)
    (n : ℤ) (x : M.comp n) :
    mulList M l₁ n x = castComp M (by rw [h]) (mulList M l₂ n x) := by
  subst h; rfl
def listOf {b : ℕ} (I : Finset (Fin (b + 1))) : List (Fin (b + 1)) :=
  I.sort (· ≤ ·)
lemma length_listOf {b : ℕ} (I : Finset (Fin (b + 1))) : (listOf I).length = I.card :=
  Finset.length_sort _
def repList {α : Type*} : ℕ → List α → List α
  | 0, _ => []
  | t + 1, l => l ++ repList t l
lemma length_repList {α : Type*} (t : ℕ) (l : List α) :
    (repList t l).length = t * l.length := by
  induction t with
  | zero => simp [repList]
  | succ t ih => simp [repList, ih, add_mul, add_comm]
lemma repList_add {α : Type*} (t₁ t₂ : ℕ) (l : List α) :
    repList (t₁ + t₂) l = repList t₁ l ++ repList t₂ l := by
  induction t₁ with
  | zero => simp [repList]
  | succ t₁ ih =>
    rw [Nat.succ_add]
    simp [repList, ih, List.append_assoc]
def locStep {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) {t₁ N : ℕ} (h : t₁ ≤ N) :
    M.comp ((t₁ : ℤ) * I.card) →ₗ[ℂ] M.comp ((N : ℤ) * I.card) :=
  (castComp M (by
    rw [length_repList, length_listOf]
    have hnat : t₁ * I.card + (N - t₁) * I.card = N * I.card := by
      rw [← add_mul, Nat.add_sub_of_le h]
    exact_mod_cast hnat)).comp (mulList M (repList (N - t₁) (listOf I)) ((t₁ : ℤ) * I.card))
lemma locStep_refl {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) (t : ℕ)
    (x : M.comp ((t : ℤ) * I.card)) :
    locStep M I (le_refl t) x = x := by
  dsimp [locStep]
  have hsub : t - t = 0 := Nat.sub_self t
  have hnil : repList (t - t) (listOf I) = [] := by rw [hsub]; rfl
  rw [mulList_eq_of_eq M hnil, mulList, castComp_trans, castComp_trans, castComp_self]
lemma locStep_trans {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1)))
    {t₁ t₂ t₃ : ℕ} (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ t₃) (x : M.comp ((t₁ : ℤ) * I.card)) :
    locStep M I h₂ (locStep M I h₁ x) = locStep M I (le_trans h₁ h₂) x := by
  simp only [locStep, LinearMap.comp_apply, mulList_castComp, castComp_trans]
  have hrep : repList (t₃ - t₂) (listOf I) ++ repList (t₂ - t₁) (listOf I) =
      repList (t₃ - t₁) (listOf I) := by
    rw [← repList_add]; congr 1; omega
  have happ := mulList_append M (repList (t₃ - t₂) (listOf I))
    (repList (t₂ - t₁) (listOf I)) ((t₁ : ℤ) * I.card) x
  have heq := mulList_eq_of_eq M hrep ((t₁ : ℤ) * I.card) x
  have hlen : (t₁ : ℤ) * I.card + (repList (t₃ - t₂) (listOf I) ++ repList (t₂ - t₁) (listOf I)).length =
      (t₃ : ℤ) * I.card := by
    rw [hrep, length_repList, length_listOf]
    have hnat : t₁ * I.card + (t₃ - t₁) * I.card = t₃ * I.card := by
      rw [← add_mul, Nat.add_sub_of_le (le_trans h₁ h₂)]
    exact_mod_cast hnat
  calc
    _ = castComp M hlen (mulList M (repList (t₃ - t₂) (listOf I) ++
          repList (t₂ - t₁) (listOf I)) ((t₁ : ℤ) * I.card) x) := by
      rw [happ, castComp_trans]
    _ = _ := by
      rw [heq, castComp_trans]
abbrev PreLoc {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) :=
  Σ t : ℕ, M.comp ((t : ℤ) * I.card)
def locRel {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1)))
    (a c : PreLoc M I) : Prop :=
  ∃ N : ℕ, ∃ h₁ : a.1 ≤ N, ∃ h₂ : c.1 ≤ N, locStep M I h₁ a.2 = locStep M I h₂ c.2
def locSetoid {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) : Setoid (PreLoc M I) where
  r := locRel M I
  iseqv :=
    { refl := fun a => ⟨a.1, le_rfl, le_rfl, rfl⟩
      symm := fun ⟨N, h₁, h₂, heq⟩ => ⟨N, h₂, h₁, heq.symm⟩
      trans := fun {a c e} ⟨N₁, h₁, h₂, heq₁⟩ ⟨N₂, h₃, h₄, heq₂⟩ => by
        refine ⟨max N₁ N₂, le_trans h₁ (le_max_left _ _), le_trans h₄ (le_max_right _ _), ?_⟩
        rw [← locStep_trans M I h₁ (le_max_left N₁ N₂), heq₁,
            locStep_trans M I h₂ (le_max_left N₁ N₂),
            ← locStep_trans M I h₃ (le_max_right N₁ N₂), heq₂,
            locStep_trans M I h₄ (le_max_right N₁ N₂)] }
def Loc0 {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) : Type :=
  Quotient (locSetoid M I)
def locMk {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1)))
    (t : ℕ) (x : M.comp ((t : ℤ) * I.card)) : Loc0 M I :=
  Quotient.mk (locSetoid M I) ⟨t, x⟩
lemma locMk_eq_iff {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1)))
    {t₁ t₂ : ℕ} {x₁ : M.comp ((t₁ : ℤ) * I.card)} {x₂ : M.comp ((t₂ : ℤ) * I.card)} :
    locMk M I t₁ x₁ = locMk M I t₂ x₂ ↔
      ∃ N : ℕ, ∃ h₁ : t₁ ≤ N, ∃ h₂ : t₂ ≤ N, locStep M I h₁ x₁ = locStep M I h₂ x₂ :=
  Quotient.eq (r := locSetoid M I)
lemma locMk_step {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1)))
    {t N : ℕ} (h : t ≤ N) (x : M.comp ((t : ℤ) * I.card)) :
    locMk M I N (locStep M I h x) = locMk M I t x := by
  rw [locMk_eq_iff]
  exact ⟨N, le_rfl, h, locStep_refl M I N _⟩
instance instZeroLoc0 {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) :
    Zero (Loc0 M I) := ⟨locMk M I 0 0⟩
instance instAddLoc0 {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) :
    Add (Loc0 M I) :=
  ⟨Quotient.lift₂
    (fun a c : PreLoc M I =>
      locMk M I (max a.1 c.1) (locStep M I (le_max_left _ _) a.2 + locStep M I (le_max_right _ _) c.2))
    (fun a₁ c₁ a₂ c₂ ⟨N₁, ha₁, ha₂, hha⟩ ⟨N₂, hc₁, hc₂, hhc⟩ => by
      rw [locMk_eq_iff]
      refine ⟨max N₁ N₂, max_le (le_trans ha₁ (le_max_left _ _)) (le_trans hc₁ (le_max_right _ _)),
        max_le (le_trans ha₂ (le_max_left _ _)) (le_trans hc₂ (le_max_right _ _)), ?_⟩
      simp only [map_add, locStep_trans]
      rw [← locStep_trans M I ha₁ (le_max_left N₁ N₂), hha, locStep_trans,
          ← locStep_trans M I hc₁ (le_max_right N₁ N₂), hhc, locStep_trans])⟩
instance instNegLoc0 {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) :
    Neg (Loc0 M I) :=
  ⟨Quotient.lift (fun a : PreLoc M I => locMk M I a.1 (-a.2))
    (fun a₁ a₂ ⟨N, h₁, h₂, hh⟩ => by
      rw [locMk_eq_iff]
      exact ⟨N, h₁, h₂, by simp only [map_neg, hh]⟩)⟩
instance instSMulLoc0 {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) :
    SMul ℂ (Loc0 M I) :=
  ⟨fun c => Quotient.lift (fun a : PreLoc M I => locMk M I a.1 (c • a.2))
    (fun a₁ a₂ ⟨N, h₁, h₂, hh⟩ => by
      rw [locMk_eq_iff]
      exact ⟨N, h₁, h₂, by simp only [map_smul, hh]⟩)⟩
lemma locMk_add_same {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1)))
    (t : ℕ) (x y : M.comp ((t : ℤ) * I.card)) :
    locMk M I t x + locMk M I t y = locMk M I t (x + y) := by
  change locMk M I (max t t) _ = locMk M I t (x + y)
  rw [locMk_eq_iff]
  refine ⟨t, max_le le_rfl le_rfl, le_rfl, ?_⟩
  simp [map_add, locStep_trans, locStep_refl]
lemma locMk_zero {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) (t : ℕ) :
    locMk M I t 0 = (0 : Loc0 M I) := by
  change locMk M I t 0 = locMk M I 0 0
  rw [locMk_eq_iff]
  exact ⟨t, le_rfl, Nat.zero_le t, by simp⟩
lemma locMk_neg {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1)))
    (t : ℕ) (x : M.comp ((t : ℤ) * I.card)) :
    -(locMk M I t x) = locMk M I t (-x) := rfl
lemma locMk_smul {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1)))
    (c : ℂ) (t : ℕ) (x : M.comp ((t : ℤ) * I.card)) :
    c • (locMk M I t x) = locMk M I t (c • x) := rfl
instance instAddCommGroupLoc0 {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) :
    AddCommGroup (Loc0 M I) where
  add_assoc x y z := by
    induction x using Quotient.inductionOn' with | h a =>
    induction y using Quotient.inductionOn' with | h c =>
    induction z using Quotient.inductionOn' with | h e =>
    let N := max (max a.1 c.1) e.1
    have ha : a.1 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hc : c.1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    have he : e.1 ≤ N := le_max_right _ _
    change locMk M I a.1 a.2 + locMk M I c.1 c.2 + locMk M I e.1 e.2 =
      locMk M I a.1 a.2 + (locMk M I c.1 c.2 + locMk M I e.1 e.2)
    rw [← locMk_step M I ha, ← locMk_step M I hc, ← locMk_step M I he]
    simp only [locMk_add_same, add_assoc]
  zero_add x := by
    induction x using Quotient.inductionOn' with | h a =>
    change locMk M I 0 0 + locMk M I a.1 a.2 = locMk M I a.1 a.2
    rw [← locMk_step M I (Nat.zero_le a.1), map_zero, locMk_add_same, zero_add]
  add_zero x := by
    induction x using Quotient.inductionOn' with | h a =>
    change locMk M I a.1 a.2 + locMk M I 0 0 = locMk M I a.1 a.2
    rw [← locMk_step M I (Nat.zero_le a.1), map_zero, locMk_add_same, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by
    induction x using Quotient.inductionOn' with | h a =>
    change -(locMk M I a.1 a.2) + locMk M I a.1 a.2 = 0
    rw [locMk_neg, locMk_add_same, neg_add_cancel, locMk_zero]
  add_comm x y := by
    induction x using Quotient.inductionOn' with | h a =>
    induction y using Quotient.inductionOn' with | h c =>
    change locMk M I a.1 a.2 + locMk M I c.1 c.2 = locMk M I c.1 c.2 + locMk M I a.1 a.2
    rw [← locMk_step M I (le_max_left a.1 c.1), ← locMk_step M I (le_max_right a.1 c.1)]
    simp only [locMk_add_same, add_comm]
instance instModuleLoc0 {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) :
    Module ℂ (Loc0 M I) where
  one_smul x := by
    induction x using Quotient.inductionOn' with | h a =>
    change locMk M I a.1 ((1 : ℂ) • a.2) = locMk M I a.1 a.2; rw [one_smul]
  mul_smul c₁ c₂ x := by
    induction x using Quotient.inductionOn' with | h a =>
    change locMk M I a.1 ((c₁ * c₂) • a.2) = locMk M I a.1 (c₁ • (c₂ • a.2)); rw [mul_smul]
  smul_zero c := by
    change locMk M I 0 (c • (0 : M.comp _)) = locMk M I 0 0; rw [smul_zero]
  smul_add c x y := by
    induction x using Quotient.inductionOn' with | h a =>
    induction y using Quotient.inductionOn' with | h e =>
    change c • (locMk M I a.1 a.2 + locMk M I e.1 e.2) =
      c • locMk M I a.1 a.2 + c • locMk M I e.1 e.2
    rw [← locMk_step M I (le_max_left a.1 e.1), ← locMk_step M I (le_max_right a.1 e.1)]
    simp only [locMk_add_same, locMk_smul, smul_add]
  add_smul c₁ c₂ x := by
    induction x using Quotient.inductionOn' with | h a =>
    change locMk M I a.1 ((c₁ + c₂) • a.2) = locMk M I a.1 (c₁ • a.2) + locMk M I a.1 (c₂ • a.2)
    rw [locMk_add_same, add_smul]
  zero_smul x := by
    induction x using Quotient.inductionOn' with | h a =>
    change locMk M I a.1 ((0 : ℂ) • a.2) = 0
    rw [zero_smul, locMk_zero]
end Localization

section StandardBinaryForm
noncomputable def GPolyStd (b : ℕ) : Polynomial (MvPolynomial (Fin (b + 1)) ℂ) :=
  ∑ j : Fin (b + 1), Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ j.1
noncomputable def cStd (a b : ℕ) (r : Fin (b * a + 1)) : MvPolynomial (Fin (b + 1)) ℂ :=
  ((GPolyStd b) ^ a).coeff r.1
lemma GPolyStd_map_rev (b : ℕ) :
    Polynomial.map (MvPolynomial.rename (Fin.rev : Fin (b + 1) → Fin (b + 1))).toRingHom
      (GPolyStd b) = GPoly b := by
  dsimp [GPolyStd, GPoly]
  rw [Polynomial.map_sum]
  refine Fintype.sum_equiv (Fin.revPerm (n := b + 1)) _ _ fun j => ?_
  simp only [Fin.revPerm_apply, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, RingHom.coe_coe, MvPolynomial.rename_X]
  congr 2
  simp [Fin.val_rev]
  omega
lemma rename_rev_cStd (a b : ℕ) (r : Fin (b * a + 1)) :
    MvPolynomial.rename (Fin.rev : Fin (b + 1) → Fin (b + 1)) (cStd a b r) =
      cCoeff a b (Fin.rev r) := by
  change MvPolynomial.rename Fin.rev (((GPolyStd b) ^ a).coeff r.1) =
    ((GPoly b) ^ a).coeff (b * a - (Fin.rev r).1)
  have hmap := congrArg (fun f : Polynomial (MvPolynomial (Fin (b + 1)) ℂ) => f.coeff r.1)
    (congrArg (· ^ a) (GPolyStd_map_rev b))
  rw [← Polynomial.map_pow, Polynomial.coeff_map] at hmap
  have hrev : b * a - (Fin.rev r).1 = r.1 := by simp [Fin.val_rev]; omega
  rw [hrev]
  exact hmap
lemma isHomogeneous_rename_rev {n d : ℕ} {P : MvPolynomial (Fin n) ℂ} (hP : P.IsHomogeneous d) :
    (MvPolynomial.rename (Fin.rev : Fin n → Fin n) P).IsHomogeneous d := by
  intro s hs
  obtain ⟨t, ht_eq, ht_ne⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hs
  have hdeg := hP ht_ne
  have hsum : ∀ u : Fin n →₀ ℕ, (Finsupp.weight (1 : Fin n → ℕ)) u = ∑ i : Fin n, u i := by
    intro u; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [hsum] at hdeg ⊢
  rw [← ht_eq, ← Equiv.sum_comp (Fin.revPerm (n := n))]
  simpa [Fin.revPerm_apply, Finsupp.mapDomain_apply Fin.rev_injective] using hdeg
lemma rename_rev_involutive {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.rename (Fin.rev : Fin n → Fin n) (MvPolynomial.rename Fin.rev P) = P := by
  rw [MvPolynomial.rename_rename]
  have hcomp : (Fin.rev : Fin n → Fin n) ∘ Fin.rev = id := by
    funext i; exact Fin.rev_rev i
  rw [hcomp, MvPolynomial.rename_id]
  rfl
lemma cStd_isHomogeneous (a b : ℕ) (r : Fin (b * a + 1)) :
    (cStd a b r).IsHomogeneous a := by
  have h1 := isHomogeneous_rename_rev (cCoeff_isHomogeneous a b (Fin.rev r))
  rw [← rename_rev_cStd, rename_rev_involutive] at h1
  exact h1
lemma cStd_mem_Homog (a b : ℕ) (r : Fin (b * a + 1)) :
    cStd a b r ∈ Homog b (a : ℤ) :=
  isHomogeneous_iff_mem_Homog.mp (cStd_isHomogeneous a b r)
lemma coeff_GPolyStd (b : ℕ) (k : ℕ) :
    (GPolyStd b).coeff k = if hk : k < b + 1 then MvPolynomial.X ⟨k, hk⟩ else 0 := by
  dsimp [GPolyStd]
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k < b + 1
  · rw [dif_pos hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin (b + 1))]
    · simp
    · intro j _ hne
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      exact fun h => hne (Fin.ext h.symm)
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  · rw [dif_neg hk]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    omega
lemma GPolyStd_pow_coeff_gt (a b k : ℕ) (hk : b * a < k) :
    ((GPolyStd b) ^ a).coeff k = 0 := by
  induction a generalizing k with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one, if_neg (by omega)]
  | succ a ih =>
    have hba : b * (a + 1) = b * a + b := Nat.mul_succ b a
    rw [pow_succ, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = k := by simpa using hx
    by_cases h1 : b * a < x.1
    · rw [ih x.1 h1, zero_mul]
    · have h2 : b < x.2 := by omega
      rw [coeff_GPolyStd, dif_neg (by omega), mul_zero]
end StandardBinaryForm
section WronskianMatrix
noncomputable def Wmat (a b : ℕ) (m : Fin (b * a + b - 1)) (r : Fin (b * a + 1)) :
    MvPolynomial (Fin (b + 1)) ℂ :=
  if h : r.1 ≤ m.1 + 1 ∧ m.1 + 1 - r.1 ≤ b then
    (((b * r.1 : ℤ) - ((b * a) * (m.1 + 1 - r.1) : ℤ) : ℂ)) •
      MvPolynomial.X ⟨m.1 + 1 - r.1, Nat.lt_succ_of_le h.2⟩
  else 0
lemma aeval_Wmat {S : Type*} [CommRing S] [Algebra ℂ S]
    (a b : ℕ) (g : Fin (b + 1) → S) (m : Fin (b * a + b - 1)) (r : Fin (b * a + 1)) :
    MvPolynomial.aeval g (Wmat a b m r) =
      if h : r.1 ≤ m.1 + 1 ∧ m.1 + 1 - r.1 ≤ b then
        (((b * r.1 : ℤ) - ((b * a) * (m.1 + 1 - r.1) : ℤ) : S)) *
          g ⟨m.1 + 1 - r.1, Nat.lt_succ_of_le h.2⟩
      else 0 := by
  dsimp [Wmat]
  split_ifs with h
  · rw [map_smul, MvPolynomial.aeval_X, Algebra.smul_def]
    congr 1
    simp
  · exact map_zero _
private lemma coeff_deriv_monom_mul {S : Type*} [CommRing S]
    (c d : S) (r j k : ℕ) :
    (Polynomial.derivative (Polynomial.C c * Polynomial.X ^ r) *
      (Polynomial.C d * Polynomial.X ^ j)).coeff k =
      if r + j = k + 1 then (r : S) * c * d else 0 := by
  cases r with
  | zero =>
    simp only [pow_zero, mul_one, Polynomial.derivative_C, zero_mul, Polynomial.coeff_zero,
      Nat.cast_zero, zero_mul, ite_self]
  | succ r =>
    have hder : Polynomial.derivative (Polynomial.C c * Polynomial.X ^ (r + 1)) =
        Polynomial.C (c * ((r + 1 : ℕ) : S)) * Polynomial.X ^ r := by
      rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, Polynomial.C_mul]
    rw [hder]
    have hmul : Polynomial.C (c * ((r + 1 : ℕ) : S)) * Polynomial.X ^ r *
        (Polynomial.C d * Polynomial.X ^ j) =
        Polynomial.C (((r + 1 : ℕ) : S) * c * d) * Polynomial.X ^ (r + j) := by
      rw [Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul, pow_add]
      ring
    rw [hmul, Polynomial.coeff_C_mul_X_pow]
    have hiff : k = r + j ↔ r + 1 + j = k + 1 := by omega
    by_cases h : r + 1 + j = k + 1
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun hk => h (hiff.mp hk)), if_neg h]
theorem wronskian_coeff_eq {S : Type*} [CommRing S] [Algebra ℂ S]
    (a b : ℕ) (g : Fin (b + 1) → S) (f : Fin (b * a + 1) → S) :
    let G : Polynomial S := ∑ j : Fin (b + 1), Polynomial.C (g j) * Polynomial.X ^ j.1
    let F : Polynomial S := ∑ r : Fin (b * a + 1), Polynomial.C (f r) * Polynomial.X ^ r.1
    let W : Polynomial S :=
      Polynomial.C (b : S) * Polynomial.derivative F * G -
        Polynomial.C ((b * a : ℕ) : S) * F * Polynomial.derivative G
    (∀ m : Fin (b * a + b - 1),
      W.coeff m.1 = ∑ r : Fin (b * a + 1), MvPolynomial.aeval g (Wmat a b m r) * f r) ∧
    (∀ k : ℕ, b * a + b - 1 ≤ k → W.coeff k = 0) := by
  intro G F W
  have hW_double : ∀ k : ℕ, W.coeff k =
      ∑ r : Fin (b * a + 1), ∑ j : Fin (b + 1),
        if r.1 + j.1 = k + 1 then
          (((b * r.1 : ℤ) - ((b * a) * j.1 : ℤ) : S) * g j) * f r
        else 0 := by
    intro k
    have h1 : (Polynomial.C (b : S) * Polynomial.derivative F * G).coeff k =
        ∑ r : Fin (b * a + 1), ∑ j : Fin (b + 1),
          if r.1 + j.1 = k + 1 then (b : S) * ((r.1 : S) * f r * g j) else 0 := by
      rw [mul_assoc, Polynomial.coeff_C_mul]
      dsimp [F, G]
      rw [map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_deriv_monom_mul]
      split_ifs <;> simp
    have h2 : (Polynomial.C ((b * a : ℕ) : S) * F * Polynomial.derivative G).coeff k =
        ∑ r : Fin (b * a + 1), ∑ j : Fin (b + 1),
          if r.1 + j.1 = k + 1 then ((b * a : ℕ) : S) * ((j.1 : S) * g j * f r) else 0 := by
      rw [mul_assoc, Polynomial.coeff_C_mul]
      dsimp [F, G]
      rw [map_sum, Finset.sum_mul, Polynomial.finsetSum_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum, Polynomial.finsetSum_coeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm (Polynomial.C (f r) * Polynomial.X ^ r.1), coeff_deriv_monom_mul]
      have hcomm : j.1 + r.1 = k + 1 ↔ r.1 + j.1 = k + 1 := by omega
      by_cases h : r.1 + j.1 = k + 1
      · rw [if_pos (hcomm.mpr h), if_pos h]
      · rw [if_neg (fun hj => h (hcomm.mp hj)), if_neg h, mul_zero]
    dsimp [W]
    rw [Polynomial.coeff_sub, h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h
    · push_cast; ring
    · simp
  refine ⟨fun m => ?_, fun k hk => ?_⟩
  · rw [hW_double m.1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [aeval_Wmat]
    by_cases h : r.1 ≤ m.1 + 1 ∧ m.1 + 1 - r.1 ≤ b
    · rw [dif_pos h]
      rw [Finset.sum_eq_single (⟨m.1 + 1 - r.1, Nat.lt_succ_of_le h.2⟩ : Fin (b + 1))]
      · rw [if_pos (by dsimp; omega)]
        push_cast [Nat.cast_sub h.1]
        ring
      · intro j _ hne
        rw [if_neg]
        intro heq; apply hne; apply Fin.ext; dsimp; omega
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [dif_neg h, zero_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro heq
      apply h
      exact ⟨by omega, by have := j.2; omega⟩
  · rw [hW_double k]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · have hr : r.1 = b * a := by have := r.2; have := j.2; omega
      have hj : j.1 = b := by have := r.2; have := j.2; omega
      rw [hr, hj]
      push_cast
      ring
    · rfl
lemma Wmat_mul_cStd (a b : ℕ) (m : Fin (b * a + b - 1)) :
    ∑ r : Fin (b * a + 1), Wmat a b m r * cStd a b r = 0 := by
  have hG : (∑ j : Fin (b + 1), Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ j.1) =
      GPolyStd b := rfl
  have hF : (∑ r : Fin (b * a + 1), Polynomial.C (cStd a b r) * Polynomial.X ^ r.1) =
      (GPolyStd b) ^ a := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.finsetSum_coeff]
    by_cases hk : k < b * a + 1
    · rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (b * a + 1))]
      · simp [cStd]
      · intro r _ hne
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        exact fun h => hne (Fin.ext h.symm)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · rw [GPolyStd_pow_coeff_gt a b k (by omega)]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]; omega
  have hwr := (wronskian_coeff_eq a b
    (fun j : Fin (b + 1) => (MvPolynomial.X j : MvPolynomial (Fin (b + 1)) ℂ))
    (cStd a b)).1 m
  have hae : ∀ r : Fin (b * a + 1),
      MvPolynomial.aeval (fun j : Fin (b + 1) => (MvPolynomial.X j : MvPolynomial (Fin (b + 1)) ℂ))
        (Wmat a b m r) = Wmat a b m r := by
    intro r
    have hid : MvPolynomial.aeval (MvPolynomial.X : Fin (b + 1) → MvPolynomial (Fin (b + 1)) ℂ) =
        AlgHom.id ℂ (MvPolynomial (Fin (b + 1)) ℂ) := by
      apply MvPolynomial.algHom_ext; intro j; simp
    exact DFunLike.congr_fun hid (Wmat a b m r)
  simp_rw [hae] at hwr
  rw [← hwr, hG, hF]
  have hW0 :
      Polynomial.C (b : MvPolynomial (Fin (b + 1)) ℂ) * Polynomial.derivative ((GPolyStd b) ^ a) *
        GPolyStd b -
      Polynomial.C ((b * a : ℕ) : MvPolynomial (Fin (b + 1)) ℂ) * (GPolyStd b) ^ a *
        Polynomial.derivative (GPolyStd b) = 0 := by
    cases a with
    | zero => simp
    | succ a =>
      rw [Polynomial.derivative_pow]
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Polynomial.C_mul]
      rw [show (GPolyStd b) ^ (a + 1) = (GPolyStd b) ^ a * GPolyStd b by rw [pow_succ]]
      ring
  rw [hW0, Polynomial.coeff_zero]
end WronskianMatrix

section KoszulSigns
def leftPos {E V : Type*} {r : ℕ} (f : Fin r → E ⊕ V) : Finset (Fin r) :=
  Finset.univ.filter (fun j => (f j).isLeft)
def leftRank {r : ℕ} (S : Finset (Fin r)) (j : Fin r) : ℕ :=
  (S.filter (fun t => t < j)).card
abbrev TIdx (E V : Type) (r i : ℕ) : Type :=
  { f : Fin r → E ⊕ V // (leftPos f).card = i }
def unitSign (L : Type*) [Ring L] (u : ℤˣ) : L :=
  ((u : ℤ) : L)
lemma unitSign_one (L : Type*) [Ring L] : unitSign L 1 = 1 := by simp [unitSign]
lemma unitSign_neg_one (L : Type*) [Ring L] : unitSign L (-1) = -1 := by simp [unitSign]
lemma unitSign_mul (L : Type*) [Ring L] (u v : ℤˣ) :
    unitSign L (u * v) = unitSign L u * unitSign L v := by simp [unitSign]
lemma unitSign_pow (L : Type*) [Ring L] (u : ℤˣ) (n : ℕ) :
    unitSign L (u ^ n) = (unitSign L u) ^ n := by simp [unitSign]
def shiftUp {i : ℕ} (a : Fin (i + 1)) : Equiv.Perm (Fin (i + 1)) where
  toFun := Fin.cons a a.succAbove
  invFun := Fin.succAboveCases a 0 Fin.succ
  left_inv x := Fin.cases (by simp) (fun t => by simp) x
  right_inv z := Fin.succAboveCases a (by simp) (fun t => by simp) z
lemma shiftUp_zero {i : ℕ} : shiftUp (0 : Fin (i + 1)) = 1 := by
  apply Equiv.Perm.ext; intro x
  refine Fin.cases ?_ (fun t => ?_) x
  · simp [shiftUp]
  · simp [shiftUp, Fin.succAbove_zero]
lemma shiftUp_step {i : ℕ} (k : ℕ) (hk : k + 1 < i + 1) :
    shiftUp (⟨k + 1, hk⟩ : Fin (i + 1)) =
      Equiv.swap (⟨k, by omega⟩ : Fin (i + 1)) ⟨k + 1, hk⟩ *
      shiftUp (⟨k, by omega⟩ : Fin (i + 1)) := by
  apply Equiv.Perm.ext; intro x
  refine Fin.cases ?_ (fun t => ?_) x
  · simp [shiftUp, Equiv.Perm.mul_apply]
  · simp only [shiftUp, Equiv.Perm.mul_apply, Equiv.coe_fn_mk, Fin.cons_succ]
    by_cases htk : t.1 < k
    · have h1 : (⟨k + 1, hk⟩ : Fin (i + 1)).succAbove t = t.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (by show t.1 < k + 1; omega)
      have h2 : (⟨k, by omega⟩ : Fin (i + 1)).succAbove t = t.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (by show t.1 < k; omega)
      rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · by_cases hteq : t.1 = k
      · have h1 : (⟨k + 1, hk⟩ : Fin (i + 1)).succAbove t = t.castSucc :=
          Fin.succAbove_of_castSucc_lt _ _ (by show t.1 < k + 1; omega)
        have h2 : (⟨k, by omega⟩ : Fin (i + 1)).succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by show k ≤ t.1; omega)
        have ht1 : t.castSucc = (⟨k, by omega⟩ : Fin (i + 1)) := Fin.ext hteq
        have ht2 : t.succ = (⟨k + 1, hk⟩ : Fin (i + 1)) := Fin.ext (by dsimp; omega)
        rw [h1, h2, ht1, ht2, Equiv.swap_apply_right]
      · have h1 : (⟨k + 1, hk⟩ : Fin (i + 1)).succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by show k + 1 ≤ t.1; omega)
        have h2 : (⟨k, by omega⟩ : Fin (i + 1)).succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by show k ≤ t.1; omega)
        rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
        · intro h; have := congrArg Fin.val h; dsimp at this; omega
lemma sign_shiftUp {i : ℕ} (a : Fin (i + 1)) :
    Equiv.Perm.sign (shiftUp a) = (-1 : ℤˣ) ^ a.1 := by
  rcases a with ⟨k, hk⟩
  induction k with
  | zero =>
    change Equiv.Perm.sign (shiftUp (0 : Fin (i + 1))) = 1
    rw [shiftUp_zero, map_one]
  | succ k ih =>
    rw [shiftUp_step k hk, map_mul, ih (by omega), Equiv.Perm.sign_swap]
    · rw [pow_succ, mul_comm]
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
def liftPermSucc {i : ℕ} (π : Equiv.Perm (Fin i)) : Equiv.Perm (Fin (i + 1)) where
  toFun := Fin.cons 0 (fun t => (π t).succ)
  invFun := Fin.cons 0 (fun t => (π.symm t).succ)
  left_inv x := Fin.cases rfl (fun t => by simp) x
  right_inv x := Fin.cases rfl (fun t => by simp) x
lemma liftPermSucc_one {i : ℕ} : liftPermSucc (1 : Equiv.Perm (Fin i)) = 1 := by
  apply Equiv.Perm.ext; intro x
  refine Fin.cases (by simp [liftPermSucc]) (fun t => by simp [liftPermSucc]) x
lemma liftPermSucc_mul {i : ℕ} (σ τ : Equiv.Perm (Fin i)) :
    liftPermSucc (σ * τ) = liftPermSucc σ * liftPermSucc τ := by
  apply Equiv.Perm.ext; intro x
  refine Fin.cases (by simp [liftPermSucc]) (fun t => by simp [liftPermSucc]) x
lemma liftPermSucc_swap {i : ℕ} (x y : Fin i) :
    liftPermSucc (Equiv.swap x y) = Equiv.swap x.succ y.succ := by
  apply Equiv.Perm.ext; intro z
  refine Fin.cases ?_ (fun t => ?_) z
  · simp only [liftPermSucc, Equiv.coe_fn_mk, Fin.cons_zero]
    symm
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero x).symm (Fin.succ_ne_zero y).symm
  · simp only [liftPermSucc, Equiv.coe_fn_mk, Fin.cons_succ]
    by_cases htx : t = x
    · subst htx; simp
    · by_cases hty : t = y
      · subst hty; simp
      · rw [Equiv.swap_apply_of_ne_of_ne htx hty,
            Equiv.swap_apply_of_ne_of_ne (fun h => htx (Fin.succ_inj.mp h))
              (fun h => hty (Fin.succ_inj.mp h))]
lemma sign_liftPermSucc {i : ℕ} (π : Equiv.Perm (Fin i)) :
    Equiv.Perm.sign (liftPermSucc π) = Equiv.Perm.sign π := by
  induction π using Equiv.Perm.swap_induction_on with
  | one => rw [liftPermSucc_one, map_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [liftPermSucc_mul, liftPermSucc_swap, map_mul, map_mul, ih,
        Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap (fun h => hxy (Fin.succ_inj.mp h))]
lemma sign_of_succAbove {i : ℕ} (π : Equiv.Perm (Fin (i + 1))) (π₀ : Equiv.Perm (Fin i))
    (a b : Fin (i + 1)) (hab : π a = b)
    (hs : ∀ t : Fin i, π (a.succAbove t) = b.succAbove (π₀ t)) :
    Equiv.Perm.sign π = (-1 : ℤˣ) ^ (a.1 + b.1) * Equiv.Perm.sign π₀ := by
  have hconj : (shiftUp b)⁻¹ * π * shiftUp a = liftPermSucc π₀ := by
    apply Equiv.Perm.ext
    intro x
    apply (shiftUp b).injective
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    refine Fin.cases ?_ (fun t => ?_) x
    · simp [shiftUp, liftPermSucc, hab]
    · simp [shiftUp, liftPermSucc, hs]
  have hmul : π = shiftUp b * liftPermSucc π₀ * (shiftUp a)⁻¹ := by
    rw [← hconj]; group
  rw [hmul, map_mul, map_mul, map_inv, sign_shiftUp, sign_shiftUp, sign_liftPermSucc]
  have hinv : ((-1 : ℤˣ) ^ a.1)⁻¹ = (-1 : ℤˣ) ^ a.1 := by rw [← inv_pow]; simp
  rw [hinv, pow_add]
  ac_rfl
private lemma orderEmbedding_eq_of_range_eq {i r : ℕ} (e₁ e₂ : Fin i ↪o Fin r)
    (hrange : Set.range e₁ = Set.range e₂) : e₁ = e₂ := by
  apply RelEmbedding.ext; intro t
  suffices h : ∀ n : ℕ, ∀ t : Fin i, t.1 = n → e₁ t = e₂ t from h t.1 t rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t ht
    have h1 : e₁ t ∈ Set.range e₂ := hrange ▸ ⟨t, rfl⟩
    rcases h1 with ⟨s, hs⟩
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have heq := ih s.1 (by omega) s rfl
      rw [← heq] at hs
      exact absurd (e₁.injective hs) (ne_of_lt hlt)
    · exact hs.symm
    · have h2 : e₂ t ∈ Set.range e₁ := hrange.symm ▸ ⟨t, rfl⟩
      rcases h2 with ⟨u, hu⟩
      have hut : t ≤ u := by
        by_contra hlt'
        push Not at hlt'
        have heq := ih u.1 (by omega) u rfl
        rw [heq] at hu
        exact absurd (e₂.injective hu) (ne_of_lt hlt')
      have hle : e₁ t ≤ e₁ u := e₁.monotone hut
      rw [← hs, hu] at hle
      have hst : s ≤ t := e₂.le_iff_le.mp hle
      exact absurd hst (not_le_of_gt hgt)
def koszulPermSet {r i : ℕ} (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r)) (hS : S.card = i) :
    Equiv.Perm (Fin i) :=
  let e1 : Fin i ≃o S := S.orderIsoOfFin hS
  let e2 : Fin i ≃o (S.map σ.toEmbedding) :=
    (S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map, hS])
  let hσ : S ≃ (S.map σ.toEmbedding) :=
    { toFun := fun x => ⟨σ x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨σ⁻¹ y.1, by
        rcases Finset.mem_map.mp y.2 with ⟨x, hx, hxy⟩
        have : σ⁻¹ y.1 = x := by rw [← hxy]; exact σ.symm_apply_apply x
        exact this ▸ hx⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (σ.apply_symm_apply y.1) }
  (e1.toEquiv.trans hσ).trans e2.toEquiv.symm
def koszulSignSet {r i : ℕ} (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r)) (hS : S.card = i) : ℤˣ :=
  Equiv.Perm.sign (koszulPermSet σ S hS)
lemma koszulSignSet_congr {r i : ℕ} (σ : Equiv.Perm (Fin r)) {S₁ S₂ : Finset (Fin r)}
    (hS₁ : S₁.card = i) (hS₂ : S₂.card = i) (h : S₁ = S₂) :
    koszulSignSet σ S₁ hS₁ = koszulSignSet σ S₂ hS₂ := by
  subst h; rfl
lemma koszulSignSet_one {r i : ℕ} (S : Finset (Fin r)) (hS : S.card = i) :
    koszulSignSet 1 S hS = 1 := by
  have h1 : koszulPermSet (1 : Equiv.Perm (Fin r)) S hS = 1 := by
    apply Equiv.Perm.ext; intro t
    dsimp [koszulPermSet]
    apply ((S.map (1 : Equiv.Perm (Fin r)).toEmbedding).orderIsoOfFin _).injective
    rw [OrderIso.apply_symm_apply]
    have hmap : S.map (1 : Equiv.Perm (Fin r)).toEmbedding = S := by
      ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.one_apply, exists_eq_right]
    apply Subtype.ext
    have hval : ∀ (T₁ T₂ : Finset (Fin r)) (h₁ : T₁.card = i) (h₂ : T₂.card = i) (hT : T₁ = T₂),
        ((T₁.orderIsoOfFin h₁ t) : Fin r) = ((T₂.orderIsoOfFin h₂ t) : Fin r) := by
      intro T₁ T₂ h₁ h₂ hT; subst hT; rfl
    exact (hval _ _ _ hS hmap).symm
  rw [koszulSignSet, h1, map_one]
lemma koszulSignSet_mul {r i : ℕ} (τ σ : Equiv.Perm (Fin r)) (S : Finset (Fin r)) (hS : S.card = i) :
    koszulSignSet (τ * σ) S hS =
      koszulSignSet τ (S.map σ.toEmbedding) (by rw [Finset.card_map, hS]) *
      koszulSignSet σ S hS := by
  have hperm : koszulPermSet (τ * σ) S hS =
      koszulPermSet τ (S.map σ.toEmbedding) (by rw [Finset.card_map, hS]) *
      koszulPermSet σ S hS := by
    apply Equiv.Perm.ext; intro t
    dsimp [koszulPermSet]
    have hmap : (S.map σ.toEmbedding).map τ.toEmbedding = S.map (τ * σ).toEmbedding := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, Function.comp_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact ⟨σ z, ⟨z, hz, rfl⟩, rfl⟩
    have hval : ∀ (T₁ T₂ : Finset (Fin r)) (h₁ : T₁.card = i) (h₂ : T₂.card = i) (hT : T₁ = T₂)
        (a : T₁) (b : T₂), a.1 = b.1 →
        (T₁.orderIsoOfFin h₁).symm a = (T₂.orderIsoOfFin h₂).symm b := by
      intro T₁ T₂ h₁ h₂ hT a b hab
      subst hT
      exact congrArg _ (Subtype.ext hab)
    apply hval (S.map (τ * σ).toEmbedding) ((S.map σ.toEmbedding).map τ.toEmbedding)
      (by rw [Finset.card_map, hS]) (by rw [Finset.card_map, Finset.card_map, hS]) hmap.symm
    change τ (σ (S.orderIsoOfFin hS t).1) =
      τ (((S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map, hS])
        (((S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map, hS])).symm _)).1)
    simp
  rw [koszulSignSet, koszulSignSet, koszulSignSet, hperm, map_mul]
private lemma orderIsoOfFin_insert_rank {r i : ℕ} {S : Finset (Fin r)} (hS : S.card = i)
    {j : Fin r} (hj : j ∉ S) :
    let hS' : (insert j S).card = i + 1 := by rw [Finset.card_insert_of_notMem hj, hS]
    let pos : Fin (i + 1) := ⟨leftRank S j, by
      have : leftRank S j ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega⟩
    (((insert j S).orderIsoOfFin hS' pos).1) = j ∧
    ∀ t : Fin i,
      (((insert j S).orderIsoOfFin hS' (pos.succAbove t)).1) =
        ((S.orderIsoOfFin hS t).1) := by
  intro hS' pos
  let e : Fin (i + 1) ≃o ↥(insert j S) := (insert j S).orderIsoOfFin hS'
  let e₀ : Fin i ≃o ↥S := S.orderIsoOfFin hS
  have he_lt : ∀ x y : Fin (i + 1), x < y ↔ (e x : Fin r) < (e y : Fin r) :=
    fun x y => e.lt_iff_lt.symm
  have hpos_eq : (e pos : Fin r) = j := by
    let a : Fin (i + 1) := e.symm ⟨j, Finset.mem_insert_self j S⟩
    have ha_val : (e a : Fin r) = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, Finset.mem_insert_self j S⟩)
    have ha_card : a.1 = leftRank S j := by
      have h1 : (Finset.univ.filter (fun x : Fin (i + 1) => x < a)).card = a.1 := by
        have hset : Finset.univ.filter (fun x : Fin (i + 1) => x < a) = Finset.Iio a := by
          ext x; simp
        rw [hset, Fin.card_Iio]
      rw [← h1]
      dsimp [leftRank]
      refine Finset.card_bij (fun x _ => (e x : Fin r)) ?_ ?_ ?_
      · intro x hx
        have hxa : x < a := (Finset.mem_filter.mp hx).2
        have hlt : (e x : Fin r) < j := by
          have h := (he_lt x a).mp hxa
          rw [ha_val] at h
          exact h
        have hmem : (e x : Fin r) ∈ S := by
          rcases Finset.mem_insert.mp (e x).2 with hxj | hxS
          · exact absurd hxj (ne_of_lt hlt)
          · exact hxS
        exact Finset.mem_filter.mpr ⟨hmem, hlt⟩
      · intro x₁ _ x₂ _ h
        exact e.injective (Subtype.ext h)
      · intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hyS, hylt⟩
        let x := e.symm ⟨y, Finset.mem_insert_of_mem hyS⟩
        have hxval : (e x : Fin r) = y := congrArg Subtype.val (e.apply_symm_apply _)
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he_lt x a).mpr (by rw [hxval, ha_val]; exact hylt)⟩, hxval⟩
    have hpos_a : pos = a := Fin.ext ha_card.symm
    rw [hpos_a, ha_val]
  refine ⟨hpos_eq, ?_⟩
  let emb1 : Fin i ↪o Fin r :=
    { toFun := fun t => (e (pos.succAbove t) : Fin r)
      inj' := fun t₁ t₂ h => Fin.succAbove_right_injective (e.injective (Subtype.ext h))
      map_rel_iff' := by
        intro t₁ t₂
        change (e (pos.succAbove t₁) : Fin r) ≤ (e (pos.succAbove t₂) : Fin r) ↔ t₁ ≤ t₂
        rw [show ((e (pos.succAbove t₁) : Fin r) ≤ (e (pos.succAbove t₂) : Fin r)) ↔
            e (pos.succAbove t₁) ≤ e (pos.succAbove t₂) from Iff.rfl, e.le_iff_le]
        exact Fin.succAbove_le_succAbove_iff }
  let emb2 : Fin i ↪o Fin r :=
    { toFun := fun t => (e₀ t : Fin r)
      inj' := fun t₁ t₂ h => e₀.injective (Subtype.ext h)
      map_rel_iff' := by
        intro t₁ t₂
        change (e₀ t₁ : Fin r) ≤ (e₀ t₂ : Fin r) ↔ t₁ ≤ t₂
        exact e₀.le_iff_le }
  have hrange : Set.range emb1 = Set.range emb2 := by
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      have hne : (e (pos.succAbove t) : Fin r) ≠ j := by
        intro h
        have heq := e.injective (Subtype.ext (h.trans hpos_eq.symm))
        exact Fin.succAbove_ne pos t heq
      have hyS : (e (pos.succAbove t) : Fin r) ∈ S :=
        (Finset.mem_insert.mp (e (pos.succAbove t)).2).resolve_left hne
      exact ⟨e₀.symm ⟨_, hyS⟩, congrArg Subtype.val (e₀.apply_symm_apply ⟨_, hyS⟩)⟩
    · rintro ⟨t, rfl⟩
      let x := e.symm ⟨(e₀ t : Fin r), Finset.mem_insert_of_mem (e₀ t).2⟩
      have hx_ne : x ≠ pos := by
        intro h
        have hval : (e x : Fin r) = j := by rw [h, hpos_eq]
        have hval2 : (e x : Fin r) = (e₀ t : Fin r) := congrArg Subtype.val (e.apply_symm_apply _)
        exact hj (hval ▸ hval2 ▸ (e₀ t).2)
      obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hx_ne
      exact ⟨s, by
        change (e (pos.succAbove s) : Fin r) = (e₀ t : Fin r)
        rw [hs]; exact congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hemb := orderEmbedding_eq_of_range_eq emb1 emb2 hrange
  intro t
  exact congrFun (congrArg DFunLike.coe hemb) t
lemma koszulSignSet_insert {r i : ℕ} (σ : Equiv.Perm (Fin r)) {S : Finset (Fin r)}
    (hS : S.card = i) {j : Fin r} (hj : j ∉ S) :
    (-1 : ℤˣ) ^ leftRank S j *
      koszulSignSet σ (insert j S) (by rw [Finset.card_insert_of_notMem hj, hS]) =
    (-1 : ℤˣ) ^ leftRank (S.map σ.toEmbedding) (σ j) * koszulSignSet σ S hS := by
  have hσj : σ j ∉ S.map σ.toEmbedding := by
    intro h; rcases Finset.mem_map.mp h with ⟨x, hx, hxj⟩
    exact hj (σ.injective hxj ▸ hx)
  have hmap_ins : (insert j S).map σ.toEmbedding = insert (σ j) (S.map σ.toEmbedding) := by
    ext x; simp [Finset.mem_map]
  have hS1 : (insert j S).card = i + 1 := by rw [Finset.card_insert_of_notMem hj, hS]
  have hS2 : (S.map σ.toEmbedding).card = i := by rw [Finset.card_map, hS]
  have hS2' : (insert (σ j) (S.map σ.toEmbedding)).card = i + 1 := by
    rw [Finset.card_insert_of_notMem hσj, hS2]
  have hr1 := orderIsoOfFin_insert_rank hS hj
  have hr2 := orderIsoOfFin_insert_rank hS2 hσj
  let a : Fin (i + 1) := ⟨leftRank S j, by
    have : leftRank S j ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega⟩
  let b : Fin (i + 1) := ⟨leftRank (S.map σ.toEmbedding) (σ j), by
    have : leftRank (S.map σ.toEmbedding) (σ j) ≤ (S.map σ.toEmbedding).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega⟩
  have heq_val : ∀ (T₁ T₂ : Finset (Fin r)) (h₁ : T₁.card = i + 1) (h₂ : T₂.card = i + 1)
      (hT : T₁ = T₂) (t : Fin (i + 1)),
      ((T₁.orderIsoOfFin h₁ t : T₁) : Fin r) = ((T₂.orderIsoOfFin h₂ t : T₂) : Fin r) := by
    intro T₁ T₂ h₁ h₂ hT t; subst hT; rfl
  have hab : koszulPermSet σ (insert j S) hS1 a = b := by
    dsimp [koszulPermSet]
    apply (((insert j S).map σ.toEmbedding).orderIsoOfFin _).injective
    rw [OrderIso.apply_symm_apply]
    apply Subtype.ext
    change σ (((insert j S).orderIsoOfFin hS1 a).1) =
      ((((insert j S).map σ.toEmbedding).orderIsoOfFin _ b).1)
    rw [hr1.1, heq_val _ _ _ hS2' hmap_ins b, hr2.1]
  have hs : ∀ t : Fin i, koszulPermSet σ (insert j S) hS1 (a.succAbove t) =
      b.succAbove (koszulPermSet σ S hS t) := by
    intro t
    dsimp [koszulPermSet]
    apply (((insert j S).map σ.toEmbedding).orderIsoOfFin _).injective
    rw [OrderIso.apply_symm_apply]
    apply Subtype.ext
    change σ (((insert j S).orderIsoOfFin hS1 (a.succAbove t)).1) =
      ((((insert j S).map σ.toEmbedding).orderIsoOfFin _
        (b.succAbove (((S.map σ.toEmbedding).orderIsoOfFin hS2).symm _))).1)
    rw [hr1.2 t, heq_val _ _ _ hS2' hmap_ins, hr2.2]
    change σ ((S.orderIsoOfFin hS t).1) =
      (((S.map σ.toEmbedding).orderIsoOfFin hS2 (((S.map σ.toEmbedding).orderIsoOfFin hS2).symm _)).1)
    simp
  have hsign := sign_of_succAbove (koszulPermSet σ (insert j S) hS1) (koszulPermSet σ S hS) a b hab hs
  change (-1 : ℤˣ) ^ a.1 * Equiv.Perm.sign (koszulPermSet σ (insert j S) hS1) =
    (-1 : ℤˣ) ^ b.1 * Equiv.Perm.sign (koszulPermSet σ S hS)
  rw [hsign, pow_add]
  have hsq : (-1 : ℤˣ) ^ a.1 * (-1 : ℤˣ) ^ a.1 = 1 := by rw [← mul_pow]; simp
  calc (-1 : ℤˣ) ^ a.1 * ((-1 : ℤˣ) ^ a.1 * (-1 : ℤˣ) ^ b.1 * Equiv.Perm.sign (koszulPermSet σ S hS))
      = ((-1 : ℤˣ) ^ a.1 * (-1 : ℤˣ) ^ a.1) * ((-1 : ℤˣ) ^ b.1 * Equiv.Perm.sign (koszulPermSet σ S hS)) := by ac_rfl
    _ = (-1 : ℤˣ) ^ b.1 * Equiv.Perm.sign (koszulPermSet σ S hS) := by rw [hsq, one_mul]
def permAct {E V : Type} {r i : ℕ} (σ : Equiv.Perm (Fin r)) (f : TIdx E V r i) : TIdx E V r i :=
  ⟨fun j => f.1 (σ⁻¹ j), by
    have hmap : leftPos (fun j => f.1 (σ⁻¹ j)) = (leftPos f.1).map σ.toEmbedding := by
      ext j
      dsimp only [leftPos]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding]
      constructor
      · intro hj; exact ⟨σ⁻¹ j, hj, σ.apply_symm_apply j⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [hmap, Finset.card_map, f.2]⟩
lemma leftPos_permAct {E V : Type} {r i : ℕ} (σ : Equiv.Perm (Fin r)) (f : TIdx E V r i) :
    leftPos (permAct σ f).1 = (leftPos f.1).map σ.toEmbedding := by
  ext j
  unfold leftPos permAct
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hj; exact ⟨σ⁻¹ j, hj, σ.apply_symm_apply j⟩
  · rintro ⟨x, hx, rfl⟩; simpa using hx
lemma permAct_one {E V : Type} {r i : ℕ} (f : TIdx E V r i) :
    permAct 1 f = f := by
  apply Subtype.ext; funext j; rfl
lemma permAct_mul {E V : Type} {r i : ℕ} (τ σ : Equiv.Perm (Fin r)) (f : TIdx E V r i) :
    permAct (τ * σ) f = permAct τ (permAct σ f) := by
  apply Subtype.ext; funext j; rfl
def updateLeft {E V : Type} {r i : ℕ} (g : TIdx E V r i) (j : Fin r) (hj : ¬ (g.1 j).isLeft)
    (e : E) : TIdx E V r (i + 1) :=
  ⟨Function.update g.1 j (Sum.inl e), by
    have hjnot : j ∉ leftPos g.1 := by simp [leftPos, hj]
    have hins : leftPos (Function.update g.1 j (Sum.inl e)) = insert j (leftPos g.1) := by
      ext t
      by_cases htj : t = j
      · subst htj; simp [leftPos]
      · simp [leftPos, htj]
    rw [hins, Finset.card_insert_of_notMem hjnot, g.2]⟩
lemma leftPos_updateLeft {E V : Type} {r i : ℕ} (g : TIdx E V r i) (j : Fin r)
    (hj : ¬ (g.1 j).isLeft) (e : E) :
    leftPos (updateLeft g j hj e).1 = insert j (leftPos g.1) := by
  ext t
  unfold leftPos updateLeft
  by_cases htj : t = j
  · subst htj; simp
  · simp [htj]
end KoszulSigns
section TensorAndSymComplex
variable (L : Type*) [CommRing L] [Algebra ℂ L]
abbrev TMod (E V : Type) (r i : ℕ) : Type _ :=
  TIdx E V r i → L
def diffT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) :
    TMod L E V r (i + 1) →ₗ[L] TMod L E V r i where
  toFun u g :=
    ∑ j : Fin r,
      match hg : g.1 j with
      | Sum.inl _ => 0
      | Sum.inr v =>
        ((-1 : L) ^ leftRank (leftPos g.1) j) *
          ∑ e : E, φ v e * u (updateLeft g j (by rw [hg]; simp) e)
  map_add' u₁ u₂ := by
    funext g
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · simp
    · simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext g
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · simp
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
def permT {E V : Type} {r i : ℕ} (σ : Equiv.Perm (Fin r)) :
    TMod L E V r i →ₗ[L] TMod L E V r i where
  toFun u f := unitSign L (koszulSignSet σ⁻¹ (leftPos f.1) f.2) * u (permAct σ⁻¹ f)
  map_add' _ _ := by funext f; simp [mul_add]
  map_smul' c u := by funext f; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma permT_one {E V : Type} {r i : ℕ} (u : TMod L E V r i) :
    permT L (1 : Equiv.Perm (Fin r)) u = u := by
  funext f
  dsimp [permT]
  rw [inv_one, koszulSignSet_one, unitSign_one, one_mul, permAct_one]
lemma permT_mul {E V : Type} {r i : ℕ} (τ σ : Equiv.Perm (Fin r)) (u : TMod L E V r i) :
    permT L (τ * σ) u = permT L τ (permT L σ u) := by
  funext f
  dsimp [permT]
  rw [mul_inv_rev, koszulSignSet_mul, unitSign_mul, permAct_mul]
  have hcongr := koszulSignSet_congr σ⁻¹ (S₁ := (leftPos f.1).map τ⁻¹.toEmbedding)
    (S₂ := leftPos (permAct τ⁻¹ f).1) (by rw [Finset.card_map, f.2]) (permAct τ⁻¹ f).2
    (leftPos_permAct τ⁻¹ f).symm
  rw [hcongr]
  ring
lemma diffT_permT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) (σ : Equiv.Perm (Fin r)) (u : TMod L E V r (i + 1)) :
    diffT L φ r i (permT L σ u) = permT L σ (diffT L φ r i u) := by
  funext g
  dsimp [diffT, permT]
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg_act : (permAct σ⁻¹ g).1 j = g.1 (σ j) := by simp [permAct]
  split
  · rename_i e₀ hgj
    have hact : (permAct σ⁻¹ g).1 j = Sum.inl e₀ := by rw [hg_act, hgj]
    split
    · simp
    · rename_i _ ha; rw [hact] at ha; cases ha
  · rename_i v hgj
    have hact : (permAct σ⁻¹ g).1 j = Sum.inr v := by rw [hg_act, hgj]
    split
    · rename_i _ ha; rw [hact] at ha; cases ha
    · rename_i v' ha; rw [hact] at ha; injection ha with hv'; subst hv'
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hupd_act : permAct σ⁻¹ (updateLeft g (σ j) (by rw [hgj]; simp) e) =
          updateLeft (permAct σ⁻¹ g) j (by rw [hact]; simp) e := by
        apply Subtype.ext
        funext t
        change (Function.update g.1 (σ j) (Sum.inl e)) (σ t) =
          Function.update (fun s => g.1 (σ s)) j (Sum.inl e) t
        by_cases htj : t = j
        · subst htj; simp
        · have hne : σ t ≠ σ j := fun h => htj (σ.injective h)
          simp [Function.update, htj, hne]
      rw [hupd_act]
      have hsign_eq := koszulSignSet_insert σ⁻¹ g.2 (j := σ j) (by simp [leftPos, hgj])
      have hcongr1 := koszulSignSet_congr σ⁻¹
        (S₁ := leftPos (updateLeft g (σ j) (by rw [hgj]; simp) e).1)
        (S₂ := insert (σ j) (leftPos g.1))
        (updateLeft g (σ j) (by rw [hgj]; simp) e).2
        (by rw [Finset.card_insert_of_notMem (by simp [leftPos, hgj]), g.2])
        (leftPos_updateLeft g (σ j) (by rw [hgj]; simp) e)
      have hrank_eq : leftRank ((leftPos g.1).map σ⁻¹.toEmbedding) (σ⁻¹ (σ j)) =
          leftRank (leftPos (permAct σ⁻¹ g).1) j := by
        rw [← leftPos_permAct σ⁻¹ g]
        exact congrArg (leftRank _) (by rw [Equiv.Perm.inv_def]; exact σ.symm_apply_apply j)
      rw [hrank_eq] at hsign_eq
      have hLsign := congrArg (unitSign L) hsign_eq
      simp only [unitSign_mul, unitSign_pow, unitSign_neg_one] at hLsign
      rw [hcongr1]
      calc (-1 : L) ^ leftRank (leftPos g.1) (σ j) *
              (φ v e * (unitSign L (koszulSignSet σ⁻¹ (insert (σ j) (leftPos g.1)) _) *
                u (updateLeft (permAct σ⁻¹ g) j (by rw [hact]; simp) e)))
          = ((-1 : L) ^ leftRank (leftPos g.1) (σ j) *
              unitSign L (koszulSignSet σ⁻¹ (insert (σ j) (leftPos g.1)) _)) *
              (φ v e * u (updateLeft (permAct σ⁻¹ g) j (by rw [hact]; simp) e)) := by ring
        _ = ((-1 : L) ^ leftRank (leftPos (permAct σ⁻¹ g).1) j *
              unitSign L (koszulSignSet σ⁻¹ (leftPos g.1) g.2)) *
              (φ v e * u (updateLeft (permAct σ⁻¹ g) j (by rw [hact]; simp) e)) := by rw [hLsign]
        _ = unitSign L (koszulSignSet σ⁻¹ (leftPos g.1) g.2) *
              ((-1 : L) ^ leftRank (leftPos (permAct σ⁻¹ g).1) j *
                (φ v e * u (updateLeft (permAct σ⁻¹ g) j (by rw [hact]; simp) e))) := by ring
def SymMod (E V : Type) (r i : ℕ) : Submodule L (TMod L E V r i) where
  carrier := { u | ∀ σ : Equiv.Perm (Fin r), permT L σ u = u }
  zero_mem' σ := map_zero _
  add_mem' {u v} hu hv σ := by rw [map_add, hu σ, hv σ]
  smul_mem' c {u} hu σ := by rw [map_smul, hu σ]
noncomputable def reynoldsT (E V : Type) (r i : ℕ) :
    TMod L E V r i →ₗ[L] SymMod L E V r i where
  toFun u :=
    ⟨algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin r), permT L σ u, by
      intro τ
      rw [map_smul, map_sum]
      congr 1
      simp_rw [← permT_mul]
      exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => permT L σ u)⟩
  map_add' u v := Subtype.ext (by simp [Finset.sum_add_distrib])
  map_smul' c u := Subtype.ext (by
    simp only [RingHom.id_apply, map_smul, ← Finset.smul_sum]
    exact smul_comm _ c _)
lemma reynoldsT_incl {E V : Type} {r i : ℕ} (u : SymMod L E V r i) :
    reynoldsT L E V r i u.1 = u := by
  apply Subtype.ext
  change algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin r), permT L σ u.1 = u.1
  have hsum : (∑ σ : Equiv.Perm (Fin r), permT L σ u.1) = (Nat.factorial r : ℕ) • u.1 := by
    calc ∑ σ : Equiv.Perm (Fin r), permT L σ u.1
        = ∑ _σ : Equiv.Perm (Fin r), u.1 := Finset.sum_congr rfl fun σ _ => u.2 σ
      _ = Fintype.card (Equiv.Perm (Fin r)) • u.1 := by simp
      _ = (Nat.factorial r : ℕ) • u.1 := by rw [Fintype.card_perm, Fintype.card_fin]
  rw [hsum, ← Nat.cast_smul_eq_nsmul L, smul_smul]
  have h1 : algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) * (Nat.factorial r : L) = 1 := by
    have hnat : (Nat.factorial r : L) = algebraMap ℂ L (Nat.factorial r : ℂ) := by simp
    have hne : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    rw [hnat, ← map_mul, inv_mul_cancel₀ hne, map_one]
  rw [h1, one_smul]
def diffSym {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) :
    SymMod L E V r (i + 1) →ₗ[L] SymMod L E V r i where
  toFun u := ⟨diffT L φ r i u.1, fun σ => by rw [← diffT_permT, u.2 σ]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
lemma reynoldsT_comm_diff {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) (u : TMod L E V r (i + 1)) :
    diffSym L φ r i (reynoldsT L E V r (i + 1) u) = reynoldsT L E V r i (diffT L φ r i u) := by
  apply Subtype.ext
  change diffT L φ r i (algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) • ∑ σ, permT L σ u) =
    algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) • ∑ σ, permT L σ (diffT L φ r i u)
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => diffT_permT L φ r i σ u
end TensorAndSymComplex
section FunctorialityAndHomotopy
variable (L : Type*) [CommRing L] [Algebra ℂ L]
def pairWeight {E₁ V₁ E₂ V₂ : Type} (FE : E₂ → E₁ → L) (FV : V₂ → V₁ → L) :
    (E₂ ⊕ V₂) → (E₁ ⊕ V₁) → L
  | Sum.inl e₂, Sum.inl e₁ => FE e₂ e₁
  | Sum.inr v₂, Sum.inr v₁ => FV v₂ v₁
  | _, _ => 0
def mapT {E₁ V₁ E₂ V₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (FE : E₂ → E₁ → L) (FV : V₂ → V₁ → L) (r i : ℕ) :
    TMod L E₁ V₁ r i →ₗ[L] TMod L E₂ V₂ r i where
  toFun u g := ∑ f : TIdx E₁ V₁ r i, (∏ j : Fin r, pairWeight L FE FV (g.1 j) (f.1 j)) * u f
  map_add' _ _ := by funext g; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext g; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => by ring
lemma pairWeight_eq_zero_of_isLeft_ne {E₁ V₁ E₂ V₂ : Type}
    (FE : E₂ → E₁ → L) (FV : V₂ → V₁ → L) (x : E₂ ⊕ V₂) (y : E₁ ⊕ V₁)
    (h : x.isLeft ≠ y.isLeft) : pairWeight L FE FV x y = 0 := by
  cases x <;> cases y <;> simp_all [pairWeight]
lemma prod_pairWeight_eq_zero_of_leftPos_ne {E₁ V₁ E₂ V₂ : Type} {r : ℕ}
    (FE : E₂ → E₁ → L) (FV : V₂ → V₁ → L) (g : Fin r → E₂ ⊕ V₂) (f : Fin r → E₁ ⊕ V₁)
    (h : leftPos g ≠ leftPos f) :
    (∏ j : Fin r, pairWeight L FE FV (g j) (f j)) = 0 := by
  have hex : ∃ j : Fin r, (g j).isLeft ≠ (f j).isLeft := by
    by_contra hall
    push Not at hall
    apply h
    ext j; simp [leftPos, hall j]
  rcases hex with ⟨j, hj⟩
  exact Finset.prod_eq_zero (Finset.mem_univ j) (pairWeight_eq_zero_of_isLeft_ne L FE FV _ _ hj)
lemma mapT_permT {E₁ V₁ E₂ V₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (FE : E₂ → E₁ → L) (FV : V₂ → V₁ → L) (r i : ℕ) (σ : Equiv.Perm (Fin r))
    (u : TMod L E₁ V₁ r i) :
    mapT L FE FV r i (permT L σ u) = permT L σ (mapT L FE FV r i u) := by
  funext g
  dsimp [mapT, permT]
  rw [Finset.mul_sum]
  let eAct : TIdx E₁ V₁ r i ≃ TIdx E₁ V₁ r i :=
    { toFun := permAct σ
      invFun := permAct σ⁻¹
      left_inv := fun f => by rw [← permAct_mul, inv_mul_cancel, permAct_one]
      right_inv := fun f => by rw [← permAct_mul, mul_inv_cancel, permAct_one] }
  rw [← Equiv.sum_comp eAct]
  refine Finset.sum_congr rfl fun f _ => ?_
  dsimp [eAct]
  rw [← permAct_mul, inv_mul_cancel, permAct_one]
  have hprod : (∏ j : Fin r, pairWeight L FE FV (g.1 j) ((permAct σ f).1 j)) =
      ∏ j : Fin r, pairWeight L FE FV ((permAct σ⁻¹ g).1 j) (f.1 j) := by
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun j _ => by simp [permAct]
  rw [hprod]
  by_cases hlp : leftPos (permAct σ⁻¹ g).1 = leftPos f.1
  · have hlp' : leftPos g.1 = leftPos (permAct σ f).1 := by
      have h1 := congrArg (Finset.map σ.toEmbedding) hlp
      rw [leftPos_permAct] at h1
      rw [leftPos_permAct]
      have hcomp : ((leftPos g.1).map σ⁻¹.toEmbedding).map σ.toEmbedding = leftPos g.1 := by
        ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
        · intro hx; exact ⟨σ⁻¹ x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩
      rw [hcomp] at h1
      exact h1
    have hsign := koszulSignSet_congr σ⁻¹ (S₁ := leftPos (permAct σ f).1) (S₂ := leftPos g.1)
      (permAct σ f).2 g.2 hlp'.symm
    rw [hsign]; ring
  · rw [prod_pairWeight_eq_zero_of_leftPos_ne L FE FV _ _ hlp, zero_mul, zero_mul, mul_zero]
lemma mapT_id {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (r i : ℕ) (u : TMod L E V r i) :
    mapT L (1 : Matrix E E L) (1 : Matrix V V L) r i u = u := by
  funext g
  dsimp [mapT]
  rw [Finset.sum_eq_single g]
  · have h1 : (∏ j : Fin r, pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (g.1 j) (g.1 j)) = 1 :=
      Finset.prod_eq_one fun j _ => by cases g.1 j <;> simp [pairWeight, Matrix.one_apply]
    rw [h1, one_mul]
  · intro f _ hne
    have hex : ∃ j : Fin r, g.1 j ≠ f.1 j := by
      by_contra hall; push Not at hall
      exact hne (Subtype.ext (funext fun j => (hall j).symm))
    rcases hex with ⟨j, hj⟩
    have h0 : pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (g.1 j) (f.1 j) = 0 := by
      cases hg : g.1 j <;> cases hf : f.1 j <;> simp_all [pairWeight, Matrix.one_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ g) hnot
lemma mapT_comp {E₁ V₁ E₂ V₂ E₃ V₃ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    [Fintype E₃] [DecidableEq E₃] [Fintype V₃] [DecidableEq V₃]
    (GE : Matrix E₃ E₂ L) (GV : Matrix V₃ V₂ L)
    (FE : Matrix E₂ E₁ L) (FV : Matrix V₂ V₁ L) (r i : ℕ) (u : TMod L E₁ V₁ r i) :
    mapT L GE GV r i (mapT L FE FV r i u) = mapT L (GE * FE) (GV * FV) r i u := by
  funext h
  dsimp [mapT]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hcoef :
      (∑ g : TIdx E₂ V₂ r i,
        (∏ j : Fin r, pairWeight L GE GV (h.1 j) (g.1 j)) *
        (∏ j : Fin r, pairWeight L FE FV (g.1 j) (f.1 j))) =
      ∏ j : Fin r, pairWeight L (GE * FE) (GV * FV) (h.1 j) (f.1 j) := by
    have hprod_mul : ∀ g : Fin r → E₂ ⊕ V₂,
        (∏ j : Fin r, pairWeight L GE GV (h.1 j) (g j)) *
        (∏ j : Fin r, pairWeight L FE FV (g j) (f.1 j)) =
        ∏ j : Fin r, (pairWeight L GE GV (h.1 j) (g j) * pairWeight L FE FV (g j) (f.1 j)) :=
      fun g => (Finset.prod_mul_distrib).symm
    have hfull :
        (∑ g : TIdx E₂ V₂ r i,
          ∏ j : Fin r, (pairWeight L GE GV (h.1 j) (g.1 j) * pairWeight L FE FV (g.1 j) (f.1 j))) =
        ∑ g : Fin r → E₂ ⊕ V₂,
          ∏ j : Fin r, (pairWeight L GE GV (h.1 j) (g j) * pairWeight L FE FV (g j) (f.1 j)) := by
      have hsub :
          (∑ g : TIdx E₂ V₂ r i,
            ∏ j : Fin r, (pairWeight L GE GV (h.1 j) (g.1 j) * pairWeight L FE FV (g.1 j) (f.1 j))) =
          ∑ g ∈ Finset.univ.filter (fun g : Fin r → E₂ ⊕ V₂ => (leftPos g).card = i),
            ∏ j : Fin r, (pairWeight L GE GV (h.1 j) (g j) * pairWeight L FE FV (g j) (f.1 j)) :=
        Finset.sum_bij (fun g _ => g.1)
          (fun g _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩)
          (fun _ _ _ _ heq => Subtype.ext heq)
          (fun g hg => ⟨⟨g, (Finset.mem_filter.mp hg).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [hsub]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun g _ hg => ?_
      have hcard_ne : (leftPos g).card ≠ i := by simpa using hg
      have hlp_ne : leftPos h.1 ≠ leftPos g := fun heq => hcard_ne (heq ▸ h.2)
      rw [Finset.prod_mul_distrib, prod_pairWeight_eq_zero_of_leftPos_ne L GE GV _ _ hlp_ne, zero_mul]
    simp_rw [hprod_mul]
    rw [hfull]
    symm
    calc ∏ j : Fin r, pairWeight L (GE * FE) (GV * FV) (h.1 j) (f.1 j)
        = ∏ j : Fin r, ∑ x : E₂ ⊕ V₂,
            pairWeight L GE GV (h.1 j) x * pairWeight L FE FV x (f.1 j) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Fintype.sum_sum_type]
          cases hh : h.1 j <;> cases hf : f.1 j <;> simp [pairWeight, Matrix.mul_apply]
      _ = ∑ g : Fin r → E₂ ⊕ V₂,
            ∏ j : Fin r, (pairWeight L GE GV (h.1 j) (g j) * pairWeight L FE FV (g j) (f.1 j)) :=
          Fintype.prod_sum (fun j x => pairWeight L GE GV (h.1 j) x * pairWeight L FE FV x (f.1 j))
  calc ∑ g : TIdx E₂ V₂ r i,
        (∏ j : Fin r, pairWeight L GE GV (h.1 j) (g.1 j)) *
        ((∏ j : Fin r, pairWeight L FE FV (g.1 j) (f.1 j)) * u f)
      = (∑ g : TIdx E₂ V₂ r i,
          (∏ j : Fin r, pairWeight L GE GV (h.1 j) (g.1 j)) *
          (∏ j : Fin r, pairWeight L FE FV (g.1 j) (f.1 j))) * u f := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun g _ => by ring
    _ = (∏ j : Fin r, pairWeight L (GE * FE) (GV * FV) (h.1 j) (f.1 j)) * u f := by rw [hcoef]
lemma mapT_comm_diff {E₁ V₁ E₂ V₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (φ₁ : Matrix V₁ E₁ L) (φ₂ : Matrix V₂ E₂ L)
    (FE : Matrix E₂ E₁ L) (FV : Matrix V₂ V₁ L) (hcomm : φ₂ * FE = FV * φ₁)
    (r i : ℕ) (u : TMod L E₁ V₁ r (i + 1)) :
    diffT L φ₂ r i (mapT L FE FV r (i + 1) u) = mapT L FE FV r i (diffT L φ₁ r i u) := by
  funext g
  dsimp [diffT, mapT]
  have hLHS :
      (∑ j : Fin r,
        match hg : g.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v₂ =>
          ((-1 : L) ^ leftRank (leftPos g.1) j) *
            ∑ e₂ : E₂, φ₂ v₂ e₂ *
              ∑ f : TIdx E₁ V₁ r (i + 1),
                (∏ t : Fin r, pairWeight L FE FV ((updateLeft g j (by rw [hg]; simp) e₂).1 t) (f.1 t)) * u f) =
      ∑ j : Fin r, ∑ f : TIdx E₁ V₁ r (i + 1),
        match hg : g.1 j, hf : f.1 j with
        | Sum.inr v₂, Sum.inl e₁ =>
          ((-1 : L) ^ leftRank (leftPos g.1) j) *
            (∏ t ∈ Finset.univ.erase j, pairWeight L FE FV (g.1 t) (f.1 t)) *
            ((φ₂ * FE) v₂ e₁) * u f
        | _, _ => 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · rename_i e₀ hg
      symm
      refine Finset.sum_eq_zero fun f _ => ?_
      split
      · rename_i _ _ hg' _; rw [hg] at hg'; cases hg'
      · rfl
    · rename_i v₂ hg
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      split
      · rename_i v₂' e₁ hg' hf
        rw [hg] at hg'; injection hg' with hg'; subst hg'
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun e₂ _ => ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hupd : (updateLeft g j (by rw [hg]; simp) e₂).1 j = Sum.inl e₂ := by simp [updateLeft]
        have her : (∏ t ∈ Finset.univ.erase j,
            pairWeight L FE FV ((updateLeft g j (by rw [hg]; simp) e₂).1 t) (f.1 t)) =
            ∏ t ∈ Finset.univ.erase j, pairWeight L FE FV (g.1 t) (f.1 t) :=
          Finset.prod_congr rfl fun t ht => by
            simp [updateLeft, Finset.ne_of_mem_erase ht]
        rw [hupd, hf, her]
        change (-1 : L) ^ leftRank (leftPos g.1) j *
          (φ₂ v₂ e₂ * ((FE e₂ e₁ * ∏ t ∈ Finset.univ.erase j, pairWeight L FE FV (g.1 t) (f.1 t)) * u f)) = _
        ring
      · rename_i hnot
        refine Finset.sum_eq_zero fun e₂ _ => ?_
        cases hf : f.1 j with
        | inl e₁ => exact (hnot v₂ e₁ hg hf).elim
        | inr v₁ =>
          have hupd : (updateLeft g j (by rw [hg]; simp) e₂).1 j = Sum.inl e₂ := by simp [updateLeft]
          have h0 : pairWeight L FE FV (Sum.inl e₂) (Sum.inr v₁) = 0 := rfl
          have hp0 : (∏ t : Fin r, pairWeight L FE FV ((updateLeft g j (by rw [hg]; simp) e₂).1 t) (f.1 t)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hupd, hf]; exact h0)
          rw [hp0, zero_mul, mul_zero, mul_zero]
  have hRHS :
      (∑ f₀ : TIdx E₁ V₁ r i,
        (∏ t : Fin r, pairWeight L FE FV (g.1 t) (f₀.1 t)) *
          ∑ j : Fin r,
            match hf₀ : f₀.1 j with
            | Sum.inl _ => (0 : L)
            | Sum.inr v₁ =>
              ((-1 : L) ^ leftRank (leftPos f₀.1) j) *
                ∑ e₁ : E₁, φ₁ v₁ e₁ * u (updateLeft f₀ j (by rw [hf₀]; simp) e₁)) =
      ∑ j : Fin r, ∑ f : TIdx E₁ V₁ r (i + 1),
        match hg : g.1 j, hf : f.1 j with
        | Sum.inr v₂, Sum.inl e₁ =>
          ((-1 : L) ^ leftRank (leftPos g.1) j) *
            (∏ t ∈ Finset.univ.erase j, pairWeight L FE FV (g.1 t) (f.1 t)) *
            ((FV * φ₁) v₂ e₁) * u f
        | _, _ => 0 := by
    have hswap :
        (∑ f₀ : TIdx E₁ V₁ r i,
          (∏ t : Fin r, pairWeight L FE FV (g.1 t) (f₀.1 t)) *
            ∑ j : Fin r,
              match hf₀ : f₀.1 j with
              | Sum.inl _ => (0 : L)
              | Sum.inr v₁ =>
                ((-1 : L) ^ leftRank (leftPos f₀.1) j) *
                  ∑ e₁ : E₁, φ₁ v₁ e₁ * u (updateLeft f₀ j (by rw [hf₀]; simp) e₁)) =
        ∑ j : Fin r, ∑ f₀ : TIdx E₁ V₁ r i,
          (∏ t : Fin r, pairWeight L FE FV (g.1 t) (f₀.1 t)) *
            match hf₀ : f₀.1 j with
            | Sum.inl _ => (0 : L)
            | Sum.inr v₁ =>
              ((-1 : L) ^ leftRank (leftPos f₀.1) j) *
                ∑ e₁ : E₁, φ₁ v₁ e₁ * u (updateLeft f₀ j (by rw [hf₀]; simp) e₁) := by
      conv_lhs =>
        arg 2; ext f₀
        rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hg : g.1 j with
    | inl e₂ =>
      have hr0 : (∑ f : TIdx E₁ V₁ r (i + 1),
          match hg' : (Sum.inl e₂ : E₂ ⊕ V₂), hf : f.1 j with
          | Sum.inr v₂, Sum.inl e₁ =>
            ((-1 : L) ^ leftRank (leftPos g.1) j) *
              (∏ t ∈ Finset.univ.erase j, pairWeight L FE FV (g.1 t) (f.1 t)) *
              ((FV * φ₁) v₂ e₁) * u f
          | _, _ => (0 : L)) = 0 := Finset.sum_const_zero
      rw [hr0]
      refine Finset.sum_eq_zero fun f₀ _ => ?_
      split
      · simp
      · rename_i v₁ hf₀
        have hp0 : (∏ t : Fin r, pairWeight L FE FV (g.1 t) (f₀.1 t)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hg, hf₀]; rfl)
        rw [hp0, zero_mul]
    | inr v₂ =>
      let G : TIdx E₁ V₁ r (i + 1) → L := fun f =>
        match hf : f.1 j with
        | Sum.inl e₁ =>
          ((-1 : L) ^ leftRank (leftPos g.1) j) *
            (∏ t ∈ Finset.univ.erase j, pairWeight L FE FV (g.1 t) (f.1 t)) *
            ((FV * φ₁) v₂ e₁) * u f
        | Sum.inr _ => 0
      have hG_eq : (∑ f : TIdx E₁ V₁ r (i + 1),
          match hg' : (Sum.inr v₂ : E₂ ⊕ V₂), hf : f.1 j with
          | Sum.inr v₂', Sum.inl e₁ =>
            ((-1 : L) ^ leftRank (leftPos g.1) j) *
              (∏ t ∈ Finset.univ.erase j, pairWeight L FE FV (g.1 t) (f.1 t)) *
              ((FV * φ₁) v₂' e₁) * u f
          | _, _ => (0 : L)) = ∑ f : TIdx E₁ V₁ r (i + 1), G f :=
        Finset.sum_congr rfl fun f _ => by dsimp [G]; cases f.1 j <;> rfl
      rw [hG_eq]
      have hsum_f0 :
          (∑ f₀ : TIdx E₁ V₁ r i,
            (∏ t : Fin r, pairWeight L FE FV (g.1 t) (f₀.1 t)) *
              match hf₀ : f₀.1 j with
              | Sum.inl _ => (0 : L)
              | Sum.inr v₁ =>
                ((-1 : L) ^ leftRank (leftPos f₀.1) j) *
                  ∑ e₁ : E₁, φ₁ v₁ e₁ * u (updateLeft f₀ j (by rw [hf₀]; simp) e₁)) =
          ∑ f₀ : TIdx E₁ V₁ r i,
            ∑ e₁ : E₁,
              match hf₀ : f₀.1 j with
              | Sum.inl _ => (0 : L)
              | Sum.inr v₁ =>
                ((-1 : L) ^ leftRank (leftPos g.1) j) *
                  (∏ t ∈ Finset.univ.erase j, pairWeight L FE FV (g.1 t) (f₀.1 t)) *
                  (FV v₂ v₁ * φ₁ v₁ e₁) * u (updateLeft f₀ j (by rw [hf₀]; simp) e₁) := by
        refine Finset.sum_congr rfl fun f₀ _ => ?_
        split
        · simp
        · rename_i v₁ hf₀
          by_cases hlp : leftPos g.1 = leftPos f₀.1
          · rw [← hlp, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e₁ _ => ?_
            have hpw_j : pairWeight L FE FV (g.1 j) (f₀.1 j) = FV v₂ v₁ := by rw [hg, hf₀]; rfl
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hpw_j]
            ring
          · rw [prod_pairWeight_eq_zero_of_leftPos_ne L FE FV _ _ hlp, zero_mul]
            symm
            refine Finset.sum_eq_zero fun e₁ _ => ?_
            have hex : ∃ t ∈ Finset.univ.erase j, (g.1 t).isLeft ≠ (f₀.1 t).isLeft := by
              by_contra hall
              push Not at hall
              apply hlp
              ext t
              by_cases htj : t = j
              · subst htj; simp [leftPos, hg, hf₀]
              · simp [leftPos, hall t (Finset.mem_erase.mpr ⟨htj, Finset.mem_univ t⟩)]
            rcases hex with ⟨t, ht, hne⟩
            rw [Finset.prod_eq_zero ht (pairWeight_eq_zero_of_isLeft_ne L FE FV _ _ hne),
                mul_zero, zero_mul, zero_mul]
      rw [hsum_f0]
      rw [← Fintype.sum_prod_type']
      have hG_exp : (∑ f : TIdx E₁ V₁ r (i + 1), G f) =
          ∑ p : TIdx E₁ V₁ r (i + 1) × V₁,
            match hf : p.1.1 j with
            | Sum.inl e₁ =>
              ((-1 : L) ^ leftRank (leftPos g.1) j) *
                (∏ t ∈ Finset.univ.erase j, pairWeight L FE FV (g.1 t) (p.1.1 t)) *
                (FV v₂ p.2 * φ₁ p.2 e₁) * u p.1
            | Sum.inr _ => 0 := by
        symm
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun f _ => ?_
        dsimp [G]
        cases hf : f.1 j with
        | inr _ => simp
        | inl e₁ =>
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      rw [hG_exp]
      rw [← Finset.sum_subset (Finset.filter_subset (fun p : TIdx E₁ V₁ r i × E₁ => ¬ (p.1.1 j).isLeft) Finset.univ)
            (fun p _ hp => by
              have hL : (p.1.1 j).isLeft := by simpa using hp
              split
              · rfl
              · rename_i _ hf₀; simp [hf₀] at hL)]
      rw [← Finset.sum_subset (Finset.filter_subset (fun p : TIdx E₁ V₁ r (i + 1) × V₁ => (p.1.1 j).isLeft) Finset.univ)
            (fun p _ hp => by
              have hR : ¬ (p.1.1 j).isLeft := by simpa using hp
              cases hf : p.1.1 j with
              | inr _ => rfl
              | inl _ => simp [hf] at hR)]
      refine Finset.sum_bij
        (fun p hp =>
          let hR : ¬ (p.1.1 j).isLeft := (Finset.mem_filter.mp hp).2
          (updateLeft p.1 j hR p.2,
            match hm : p.1.1 j with
            | Sum.inr v₁ => v₁
            | Sum.inl _ => (hR (by simp [hm])).elim))
        (fun p hp => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp [updateLeft])
        (fun p₁ hp₁ p₂ hp₂ heq => by
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          dsimp only at h2
          have hR₁ : ¬ (p₁.1.1 j).isLeft := (Finset.mem_filter.mp hp₁).2
          have hR₂ : ¬ (p₂.1.1 j).isLeft := (Finset.mem_filter.mp hp₂).2
          have hval_j : p₁.1.1 j = p₂.1.1 j := by
            split at h2
            · rename_i v₁ hm₁
              split at h2
              · rename_i v₂ hm₂; rw [hm₁, hm₂, h2]
              · rename_i _ hm₂; exact (hR₂ (by simp [hm₂])).elim
            · rename_i _ hm₁; exact (hR₁ (by simp [hm₁])).elim
          have he_eq : p₁.2 = p₂.2 := by
            have hj := congrFun (congrArg Subtype.val h1) j
            simp [updateLeft] at hj
            exact hj
          apply Prod.ext
          · apply Subtype.ext
            funext t
            by_cases htj : t = j
            · subst htj; exact hval_j
            · have ht := congrFun (congrArg Subtype.val h1) t
              simpa [updateLeft, htj] using ht
          · exact he_eq)
        (fun q hq => by
          have hL : (q.1.1 j).isLeft := (Finset.mem_filter.mp hq).2
          cases hm : q.1.1 j with
          | inr _ => simp [hm] at hL
          | inl e₁ =>
            let f₀ : TIdx E₁ V₁ r i := ⟨Function.update q.1.1 j (Sum.inr q.2), by
              have hjmem : j ∈ leftPos q.1.1 := by simp [leftPos, hm]
              have her : leftPos (Function.update q.1.1 j (Sum.inr q.2)) = (leftPos q.1.1).erase j := by
                ext t
                by_cases htj : t = j
                · subst htj; simp [leftPos]
                · simp [leftPos, htj]
              rw [her, Finset.card_erase_of_mem hjmem, q.1.2]
              omega⟩
            refine ⟨(f₀, e₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f₀]⟩, ?_⟩
            apply Prod.ext
            · apply Subtype.ext; funext t
              by_cases htj : t = j
              · subst htj; simp [updateLeft, hm]
              · simp [updateLeft, f₀, htj]
            · change (match hm' : f₀.1 j with | Sum.inr v₁ => v₁ | Sum.inl _ => _) = q.2
              have hf0j : f₀.1 j = Sum.inr q.2 := by simp [f₀]
              split
              · rename_i v₁ h'; rw [hf0j] at h'; injection h' with h'; exact h'.symm
              · rename_i _ h'; rw [hf0j] at h'; cases h')
        (fun p hp => by
          have hR : ¬ (p.1.1 j).isLeft := (Finset.mem_filter.mp hp).2
          split
          · rename_i _ hm; exact (hR (by simp [hm])).elim
          · rename_i v₁ hm
            have hupd : (updateLeft p.1 j hR p.2).1 j = Sum.inl p.2 := by simp [updateLeft]
            dsimp only
            split
            · rename_i e' he'
              rw [hupd] at he'; injection he' with he'; subst he'
              have hval : (match hm' : p.1.1 j with | Sum.inr v => v | Sum.inl _ => (hR (by simp [hm'])).elim) = v₁ := by
                split
                · rename_i v' h'; rw [hm] at h'; injection h' with h'; exact h'.symm
                · rename_i _ h'; rw [hm] at h'; cases h'
              rw [hval]
              have hprod : (∏ t ∈ Finset.univ.erase j, pairWeight L FE FV (g.1 t) (p.1.1 t)) =
                  ∏ t ∈ Finset.univ.erase j, pairWeight L FE FV (g.1 t) ((updateLeft p.1 j hR p.2).1 t) :=
                Finset.prod_congr rfl fun t ht => by simp [updateLeft, Finset.ne_of_mem_erase ht]
              rw [hprod]
            · rename_i _ he'; rw [hupd] at he'; cases he')
  rw [hLHS, hRHS, hcomm]
def mapSym {E₁ V₁ E₂ V₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (FE : Matrix E₂ E₁ L) (FV : Matrix V₂ V₁ L) (r i : ℕ) :
    SymMod L E₁ V₁ r i →ₗ[L] SymMod L E₂ V₂ r i where
  toFun u := ⟨mapT L FE FV r i u.1, fun σ => by rw [← mapT_permT L FE FV r i σ u.1, u.2 σ]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
lemma mapSym_id {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (r i : ℕ) (u : SymMod L E V r i) :
    mapSym L (1 : Matrix E E L) (1 : Matrix V V L) r i u = u :=
  Subtype.ext (mapT_id L r i u.1)
lemma mapSym_comp {E₁ V₁ E₂ V₂ E₃ V₃ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    [Fintype E₃] [DecidableEq E₃] [Fintype V₃] [DecidableEq V₃]
    (GE : Matrix E₃ E₂ L) (GV : Matrix V₃ V₂ L)
    (FE : Matrix E₂ E₁ L) (FV : Matrix V₂ V₁ L) (r i : ℕ) (u : SymMod L E₁ V₁ r i) :
    mapSym L GE GV r i (mapSym L FE FV r i u) = mapSym L (GE * FE) (GV * FV) r i u :=
  Subtype.ext (mapT_comp L GE GV FE FV r i u.1)
lemma mapSym_comm_diff {E₁ V₁ E₂ V₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (φ₁ : Matrix V₁ E₁ L) (φ₂ : Matrix V₂ E₂ L)
    (FE : Matrix E₂ E₁ L) (FV : Matrix V₂ V₁ L) (hcomm : φ₂ * FE = FV * φ₁)
    (r i : ℕ) (u : SymMod L E₁ V₁ r (i + 1)) :
    diffSym L φ₂ r i (mapSym L FE FV r (i + 1) u) = mapSym L FE FV r i (diffSym L φ₁ r i u) :=
  Subtype.ext (mapT_comm_diff L φ₁ φ₂ FE FV hcomm r i u.1)
def updateRight {E V : Type} {r i : ℕ} (f : TIdx E V r (i + 1)) (j : Fin r) (hj : (f.1 j).isLeft)
    (v : V) : TIdx E V r i :=
  ⟨Function.update f.1 j (Sum.inr v), by
    have hjmem : j ∈ leftPos f.1 := by simp [leftPos, hj]
    have her : leftPos (Function.update f.1 j (Sum.inr v)) = (leftPos f.1).erase j := by
      ext t
      by_cases htj : t = j
      · subst htj; simp [leftPos]
      · simp [leftPos, htj]
    rw [her, Finset.card_erase_of_mem hjmem, f.2]
    omega⟩
def homotopyT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L) (r i : ℕ) :
    TMod L E V r i →ₗ[L] TMod L E V r (i + 1) where
  toFun u f :=
    ∑ j : Fin r,
      match hf : f.1 j with
      | Sum.inr _ => 0
      | Sum.inl e =>
        ((-1 : L) ^ leftRank (leftPos f.1) j) *
          ∑ g : TIdx E V r i,
            match hg : g.1 j with
            | Sum.inl _ => 0
            | Sum.inr v =>
              (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
              Hmat e v *
              (∏ t ∈ Finset.univ.filter (j < ·),
                pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) *
              u g
  map_add' _ _ := by
    funext f
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases f.1 j with
    | inr _ => simp
    | inl e =>
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
      cases g.1 j with
      | inl _ => simp
      | inr v => ring
  map_smul' c u := by
    funext f
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases f.1 j with
    | inr _ => exact (mul_zero c).symm
    | inl e =>
      simp only
      rw [← mul_assoc, mul_comm c, mul_assoc]
      refine congrArg (((-1 : L) ^ leftRank (leftPos f.1) j) * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      cases g.1 j with
      | inl _ => exact (mul_zero c).symm
      | inr v => ring
def partialMapT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) (r i k : ℕ) :
    TMod L E V r i →ₗ[L] TMod L E V r i where
  toFun u f :=
    ∑ g : TIdx E V r i,
      (∏ t : Fin r,
        if t.1 < k then pairWeight L QE QV (f.1 t) (g.1 t)
        else pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) * u g
  map_add' _ _ := by funext f; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext f; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by ring
lemma partialMapT_zero {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) (r i : ℕ) (u : TMod L E V r i) :
    partialMapT L QE QV r i 0 u = u := by
  have h : partialMapT L QE QV r i 0 u = mapT L (1 : Matrix E E L) (1 : Matrix V V L) r i u := by
    funext f
    change (∑ g : TIdx E V r i, (∏ t : Fin r,
      if t.1 < 0 then pairWeight L QE QV (f.1 t) (g.1 t)
      else pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) * u g) =
      ∑ g : TIdx E V r i, (∏ t : Fin r, pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) * u g
    refine Finset.sum_congr rfl fun g _ => ?_
    refine congrArg (· * u g) (Finset.prod_congr rfl fun t _ => by simp)
  rw [h, mapT_id]
lemma partialMapT_full {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) (r i : ℕ) (u : TMod L E V r i) :
    partialMapT L QE QV r i r u = mapT L QE QV r i u := by
  funext f
  change (∑ g : TIdx E V r i, (∏ t : Fin r,
    if t.1 < r then pairWeight L QE QV (f.1 t) (g.1 t)
    else pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) * u g) =
    ∑ g : TIdx E V r i, (∏ t : Fin r, pairWeight L QE QV (f.1 t) (g.1 t)) * u g
  refine Finset.sum_congr rfl fun g _ => ?_
  refine congrArg (· * u g) (Finset.prod_congr rfl fun t _ => if_pos t.2)
def slotH {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L) (r i : ℕ) (j : Fin r) :
    TMod L E V r i →ₗ[L] TMod L E V r (i + 1) where
  toFun u f :=
    match hf : f.1 j with
    | Sum.inr _ => 0
    | Sum.inl e =>
      ((-1 : L) ^ leftRank (leftPos f.1) j) *
        ∑ g : TIdx E V r i,
          match hg : g.1 j with
          | Sum.inl _ => 0
          | Sum.inr v =>
            (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
            Hmat e v *
            (∏ t ∈ Finset.univ.filter (j < ·),
              pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) *
            u g
  map_add' _ _ := by
    funext f
    simp only [Pi.add_apply]
    cases f.1 j with
    | inr _ => simp
    | inl e =>
      simp only
      rw [← mul_add, ← Finset.sum_add_distrib]
      refine congrArg (((-1 : L) ^ leftRank (leftPos f.1) j) * ·) (Finset.sum_congr rfl fun g _ => ?_)
      cases g.1 j with
      | inl _ => simp
      | inr v => ring
  map_smul' c u := by
    funext f
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    cases f.1 j with
    | inr _ => exact (mul_zero c).symm
    | inl e =>
      simp only
      rw [← mul_assoc, mul_comm c, mul_assoc]
      refine congrArg (((-1 : L) ^ leftRank (leftPos f.1) j) * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      cases g.1 j with
      | inl _ => exact (mul_zero c).symm
      | inr v => ring
lemma homotopyT_eq_sum_slotH {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L) (r i : ℕ) (u : TMod L E V r i) :
    homotopyT L QE QV Hmat r i u = ∑ j : Fin r, slotH L QE QV Hmat r i j u := by
  funext f
  rw [Finset.sum_apply f Finset.univ (fun j => slotH L QE QV Hmat r i j u)]
  rfl
def slotD {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) (k : Fin r) :
    TMod L E V r (i + 1) →ₗ[L] TMod L E V r i where
  toFun u g :=
    match hg : g.1 k with
    | Sum.inl _ => 0
    | Sum.inr v =>
      ((-1 : L) ^ leftRank (leftPos g.1) k) *
        ∑ e : E, φ v e * u (updateLeft g k (by rw [hg]; simp) e)
  map_add' _ _ := by
    funext g
    simp only [Pi.add_apply]
    split
    · simp
    · simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext g
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split
    · exact (mul_zero c).symm
    · rw [← mul_assoc, mul_comm c, mul_assoc]
      refine congrArg _ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
lemma diffT_eq_sum_slotD {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) (u : TMod L E V r (i + 1)) :
    diffT L φ r i u = ∑ k : Fin r, slotD L φ r i k u := by
  funext g
  rw [Finset.sum_apply g Finset.univ (fun k => slotD L φ r i k u)]
  rfl
private lemma leftRank_insert_of_lt {r : ℕ} (S : Finset (Fin r)) {j k : Fin r}
    (hk : k ∉ S) (hkj : k < j) :
    leftRank (insert k S) j = leftRank S j + 1 := by
  dsimp [leftRank]
  have hins : (insert k S).filter (· < j) = insert k (S.filter (· < j)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun hs => Or.inr ⟨hs, h2⟩),
           fun h => h.elim (fun he => ⟨Or.inl he, he ▸ hkj⟩) (fun ⟨hs, hlt⟩ => ⟨Or.inr hs, hlt⟩)⟩
  rw [hins, Finset.card_insert_of_notMem (fun h => hk (Finset.mem_filter.mp h).1)]
private lemma leftRank_insert_of_le {r : ℕ} (S : Finset (Fin r)) {j k : Fin r}
    (hjk : j ≤ k) :
    leftRank (insert k S) j = leftRank S j := by
  dsimp [leftRank]
  refine congrArg Finset.card ?_
  ext t; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun he => not_lt_of_ge hjk (he ▸ h2)), h2⟩,
         fun ⟨hs, hlt⟩ => ⟨Or.inr hs, hlt⟩⟩
private lemma leftRank_erase_of_le {r : ℕ} (S : Finset (Fin r)) {j k : Fin r}
    (hkj : k ≤ j) :
    leftRank (S.erase j) k = leftRank S k := by
  dsimp [leftRank]
  refine congrArg Finset.card ?_
  ext t; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hs⟩, hlt⟩ => ⟨hs, hlt⟩,
         fun ⟨hs, hlt⟩ => ⟨⟨ne_of_lt (lt_of_lt_of_le hlt hkj), hs⟩, hlt⟩⟩
private lemma leftRank_erase_of_lt {r : ℕ} (S : Finset (Fin r)) {j k : Fin r}
    (hj : j ∈ S) (hjk : j < k) :
    leftRank (S.erase j) k + 1 = leftRank S k := by
  dsimp [leftRank]
  have her : (S.erase j).filter (· < k) = (S.filter (· < k)).erase j := by
    ext t; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  rw [her]
  have hmem : j ∈ S.filter (· < k) := Finset.mem_filter.mpr ⟨hj, hjk⟩
  have hpos : 0 < (S.filter (· < k)).card := Finset.card_pos.mpr ⟨j, hmem⟩
  rw [Finset.card_erase_of_mem hmem]
  omega
private lemma neg_one_pow_sign_anti {r : ℕ} (S : Finset (Fin r)) {j k : Fin r}
    (hj : j ∈ S) (hk : k ∉ S) (hkj : k ≠ j) :
    ((-1 : L) ^ leftRank S k) * ((-1 : L) ^ leftRank (insert k S) j) +
    ((-1 : L) ^ leftRank S j) * ((-1 : L) ^ leftRank (S.erase j) k) = 0 := by
  rw [← pow_add, ← pow_add]
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · rw [leftRank_insert_of_lt S hk hlt, leftRank_erase_of_le S (le_of_lt hlt)]
    have hexp : leftRank S k + (leftRank S j + 1) = (leftRank S j + leftRank S k) + 1 := by omega
    rw [hexp, pow_succ]; ring
  · rw [leftRank_insert_of_le S (le_of_lt hgt)]
    have heq : leftRank S k = leftRank (S.erase j) k + 1 := (leftRank_erase_of_lt S hj hgt).symm
    have hexp : leftRank S k + leftRank S j = (leftRank S j + leftRank (S.erase j) k) + 1 := by omega
    rw [hexp, pow_succ]; ring
private lemma leftPos_eq_erase_of_prod_ne_zero
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) {r : ℕ} (j : Fin r)
    (f g : Fin r → E ⊕ V) (hfg_r : ¬ (g j).isLeft)
    (hprod : (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f t) (g t)) *
             (∏ t ∈ Finset.univ.filter (j < ·),
               pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f t) (g t)) ≠ 0) :
    leftPos g = (leftPos f).erase j := by
  have h1 : (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f t) (g t)) ≠ 0 :=
    left_ne_zero_of_mul hprod
  have h2 : (∏ t ∈ Finset.univ.filter (j < ·),
      pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f t) (g t)) ≠ 0 :=
    right_ne_zero_of_mul hprod
  ext t
  simp only [Finset.mem_erase, leftPos, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases htj : t = j
  · subst htj; simp [hfg_r]
  · simp only [htj, ne_eq, not_false_eq_true, true_and]
    rcases lt_or_gt_of_ne htj with hlt | hgt
    · have hpw : pairWeight L QE QV (f t) (g t) ≠ 0 :=
        fun h0 => h1 (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩) h0)
      cases hf : f t <;> cases hg : g t <;> simp [hf, hg, pairWeight] at hpw ⊢
    · have hpw : pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f t) (g t) ≠ 0 :=
        fun h0 => h2 (Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hgt⟩) h0)
      cases hf : f t <;> cases hg : g t <;> simp [hf, hg, pairWeight] at hpw ⊢
private def prodExcept {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) {r : ℕ} (j k : Fin r) (f g : Fin r → E ⊕ V) : L :=
  (∏ t ∈ (Finset.univ.filter (· < j)).erase k, pairWeight L QE QV (f t) (g t)) *
  (∏ t ∈ (Finset.univ.filter (j < ·)).erase k,
    pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f t) (g t))
private lemma prod_lt_mul_prod_gt_eq {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) {r : ℕ} {j k : Fin r} (hkj : k ≠ j)
    (f g : Fin r → E ⊕ V) :
    (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f t) (g t)) *
    (∏ t ∈ Finset.univ.filter (j < ·),
      pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f t) (g t)) =
    pairWeight L (if k < j then QE else (1 : Matrix E E L))
      (if k < j then QV else (1 : Matrix V V L)) (f k) (g k) *
      prodExcept L QE QV j k f g := by
  dsimp [prodExcept]
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · simp only [hlt, ↓reduceIte]
    have hmem : k ∈ Finset.univ.filter (· < j) := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩
    have hnot : k ∉ Finset.univ.filter (j < ·) := by
      intro h; exact lt_asymm hlt (Finset.mem_filter.mp h).2
    rw [← Finset.mul_prod_erase _ _ hmem, Finset.erase_eq_of_notMem hnot, mul_assoc]
  · simp only [not_lt_of_gt hgt, ↓reduceIte]
    have hmem : k ∈ Finset.univ.filter (j < ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
    have hnot : k ∉ Finset.univ.filter (· < j) := by
      intro h; exact lt_asymm hgt (Finset.mem_filter.mp h).2
    rw [← Finset.mul_prod_erase _ _ hmem, Finset.erase_eq_of_notMem hnot]; ring
private lemma sum_tidx_inr_sum_E {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (j : Fin r) (F : TIdx E V r (i + 1) → V → L) :
    (∑ g : TIdx E V r i,
      match hg : g.1 j with
      | Sum.inl _ => (0 : L)
      | Sum.inr v => ∑ e : E, F (updateLeft g j (by rw [hg]; simp) e) v) =
    ∑ g' : TIdx E V r (i + 1),
      match g'.1 j with
      | Sum.inr _ => (0 : L)
      | Sum.inl _ => ∑ v : V, F g' v := by
  have hLHS :
      (∑ g : TIdx E V r i,
        match hg : g.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v => ∑ e : E, F (updateLeft g j (by rw [hg]; simp) e) v) =
      ∑ p ∈ (Finset.univ : Finset (TIdx E V r i × E)).filter (fun p => ¬ (p.1.1 j).isLeft),
        match hp : p.1.1 j with
        | Sum.inl _ => 0
        | Sum.inr v => F (updateLeft p.1 j (by rw [hp]; simp) p.2) v := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    split
    · rename_i e hg; simp [hg]
    · rename_i v hg
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [if_pos (by simp [hg])]
      split
      · rename_i _ h'; rw [hg] at h'; cases h'
      · rename_i v' h'; rw [hg] at h'; injection h' with h'; subst h'; rfl
  have hRHS :
      (∑ g' : TIdx E V r (i + 1),
        match g'.1 j with
        | Sum.inr _ => (0 : L)
        | Sum.inl _ => ∑ v : V, F g' v) =
      ∑ q ∈ (Finset.univ : Finset (TIdx E V r (i + 1) × V)).filter (fun q => (q.1.1 j).isLeft),
        F q.1 q.2 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g' _ => ?_
    cases hg' : g'.1 j with
    | inr v => simp [hg']
    | inl e => simp [hg']
  rw [hLHS, hRHS]
  refine Finset.sum_bij
    (fun p hp =>
      let hR : ¬ (p.1.1 j).isLeft := (Finset.mem_filter.mp hp).2
      (updateLeft p.1 j hR p.2,
        match hp' : p.1.1 j with
        | Sum.inr v => v
        | Sum.inl _ => (hR (by rw [hp']; simp)).elim))
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [updateLeft]⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have hR₁ : ¬ (p₁.1.1 j).isLeft := (Finset.mem_filter.mp hp₁).2
      have hR₂ : ¬ (p₂.1.1 j).isLeft := (Finset.mem_filter.mp hp₂).2
      have h1 : updateLeft p₁.1 j hR₁ p₁.2 = updateLeft p₂.1 j hR₂ p₂.2 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have he : p₁.2 = p₂.2 := by
        have hj := congrFun (congrArg Subtype.val h1) j
        simp only [updateLeft, Function.update_self, Sum.inl.injEq] at hj
        exact hj
      apply Prod.ext _ he
      apply Subtype.ext; funext t
      by_cases htj : t = j
      · subst htj
        cases hp₁' : p₁.1.1 t with
        | inl _ => exact (hR₁ (by rw [hp₁']; simp)).elim
        | inr v₁ =>
          cases hp₂' : p₂.1.1 t with
          | inl _ => exact (hR₂ (by rw [hp₂']; simp)).elim
          | inr v₂ =>
            have hv : v₁ = v₂ := by
              have h2' : (match hp' : p₁.1.1 t with | Sum.inr v => v | Sum.inl _ => _) =
                  (match hp' : p₂.1.1 t with | Sum.inr v => v | Sum.inl _ => _) := h2
              have hl : (match hp' : p₁.1.1 t with | Sum.inr v => v | Sum.inl _ => (hR₁ (by rw [hp']; simp)).elim) = v₁ := by
                split
                · rename_i v h'; rw [hp₁'] at h'; injection h' with h'; exact h'.symm
                · rename_i _ h'; rw [hp₁'] at h'; cases h'
              have hr : (match hp' : p₂.1.1 t with | Sum.inr v => v | Sum.inl _ => (hR₂ (by rw [hp']; simp)).elim) = v₂ := by
                split
                · rename_i v h'; rw [hp₂'] at h'; injection h' with h'; exact h'.symm
                · rename_i _ h'; rw [hp₂'] at h'; cases h'
              rw [← hl, ← hr]; exact h2'
            rw [hv]
      · have ht := congrFun (congrArg Subtype.val h1) t
        simp only [updateLeft, Function.update_of_ne htj] at ht
        exact ht)
    (fun q hq => by
      have hL : (q.1.1 j).isLeft := (Finset.mem_filter.mp hq).2
      cases hqj : q.1.1 j with
      | inr _ => exact (by simp [hqj] at hL)
      | inl e₁ =>
        let g₀ : TIdx E V r i := updateRight q.1 j hL q.2
        have hg₀j : g₀.1 j = Sum.inr q.2 := by simp [g₀, updateRight]
        refine ⟨(g₀, e₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hg₀j]⟩, ?_⟩
        apply Prod.ext
        · apply Subtype.ext; funext t
          by_cases htj : t = j
          · subst htj; simp [updateLeft, hqj]
          · simp [updateLeft, g₀, updateRight, htj]
        · split
          · rename_i v h'; rw [hg₀j] at h'; injection h' with h'; exact h'.symm
          · rename_i _ h'; rw [hg₀j] at h'; cases h')
    (fun p hp => by
      have hR : ¬ (p.1.1 j).isLeft := (Finset.mem_filter.mp hp).2
      split
      · rename_i _ hm; exact (hR (by rw [hm]; simp)).elim
      · rename_i v hm
        have hval : (match hp' : p.1.1 j with | Sum.inr v' => v' | Sum.inl _ => (hR (by rw [hp']; simp)).elim) = v := by
          split
          · rename_i v' h'; rw [hm] at h'; injection h' with h'; exact h'.symm
          · rename_i _ h'; rw [hm] at h'; cases h'
        dsimp only
        rw [hval])
private lemma slotD_slotH_same {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : Matrix V E L) (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L)
    (hH_E : Hmat * φ + QE = 1) (hH_V : φ * Hmat + QV = 1)
    (r i : ℕ) (j : Fin r) (u : TMod L E V r i) :
    slotD L φ r i j (slotH L QE QV Hmat r i j u) +
      (match i, u with
       | 0, _ => 0
       | i' + 1, u => slotH L QE QV Hmat r i' j (slotD L φ r i' j u)) =
    partialMapT L QE QV r i j.1 u - partialMapT L QE QV r i (j.1 + 1) u := by
  have hHE' : Hmat * φ = 1 - QE := eq_sub_of_add_eq hH_E
  have hHV' : φ * Hmat = 1 - QV := eq_sub_of_add_eq hH_V
  funext f
  have hdiff_rhs :
      (partialMapT L QE QV r i j.1 u - partialMapT L QE QV r i (j.1 + 1) u) f =
      ∑ g : TIdx E V r i,
        (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
        pairWeight L (1 - QE) (1 - QV) (f.1 j) (g.1 j) *
        (∏ t ∈ Finset.univ.filter (j < ·),
          pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) * u g := by
    change (partialMapT L QE QV r i j.1 u f) - (partialMapT L QE QV r i (j.1 + 1) u f) = _
    simp only [partialMapT, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hsplit : ∀ (P : Fin r → L),
        (∏ t : Fin r, P t) =
        (∏ t ∈ Finset.univ.filter (· < j), P t) * P j *
        (∏ t ∈ Finset.univ.filter (j < ·), P t) := by
      intro P
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hdisj : Disjoint (Finset.univ.filter (· < j)) (Finset.univ.filter (j < ·)) := by
        rw [Finset.disjoint_left]; intro t ht1 ht2
        exact lt_asymm (Finset.mem_filter.mp ht1).2 (Finset.mem_filter.mp ht2).2
      have hunion : Finset.univ.erase j =
          (Finset.univ.filter (· < j)) ∪ (Finset.univ.filter (j < ·)) := by
        ext t; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ⟨lt_or_gt_of_ne, fun h => h.elim ne_of_lt ne_of_gt⟩
      rw [hunion, Finset.prod_union hdisj]; ring
    rw [hsplit, hsplit]
    have hlt1 : (∏ t ∈ Finset.univ.filter (· < j),
        if t.1 < j.1 then pairWeight L QE QV (f.1 t) (g.1 t)
        else pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) =
      ∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t) :=
      Finset.prod_congr rfl fun t ht => if_pos (Finset.mem_filter.mp ht).2
    have hlt2 : (∏ t ∈ Finset.univ.filter (· < j),
        if t.1 < j.1 + 1 then pairWeight L QE QV (f.1 t) (g.1 t)
        else pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) =
      ∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t) :=
      Finset.prod_congr rfl fun t ht => if_pos (Nat.lt_succ_of_lt (Finset.mem_filter.mp ht).2)
    have hgt1 : (∏ t ∈ Finset.univ.filter (j < ·),
        if t.1 < j.1 then pairWeight L QE QV (f.1 t) (g.1 t)
        else pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) =
      ∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t) :=
      Finset.prod_congr rfl fun t ht => if_neg (not_lt_of_gt (Finset.mem_filter.mp ht).2)
    have hgt2 : (∏ t ∈ Finset.univ.filter (j < ·),
        if t.1 < j.1 + 1 then pairWeight L QE QV (f.1 t) (g.1 t)
        else pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) =
      ∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t) :=
      Finset.prod_congr rfl fun t ht => if_neg (by
        have hlt : j.1 < t.1 := (Finset.mem_filter.mp ht).2; omega)
    have hmid1 : (if j.1 < j.1 then pairWeight L QE QV (f.1 j) (g.1 j)
        else pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 j) (g.1 j)) =
        pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 j) (g.1 j) :=
      if_neg (lt_irrefl _)
    have hmid2 : (if j.1 < j.1 + 1 then pairWeight L QE QV (f.1 j) (g.1 j)
        else pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 j) (g.1 j)) =
        pairWeight L QE QV (f.1 j) (g.1 j) :=
      if_pos (Nat.lt_succ_self _)
    have hpw_sub : pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 j) (g.1 j) -
        pairWeight L QE QV (f.1 j) (g.1 j) =
        pairWeight L (1 - QE) (1 - QV) (f.1 j) (g.1 j) := by
      cases f.1 j <;> cases g.1 j
      · rfl
      · simp [pairWeight]
      · simp [pairWeight]
      · rfl
    rw [hlt1, hlt2, hgt1, hgt2, hmid1, hmid2, ← hpw_sub]
    ring
  rw [hdiff_rhs]
  simp only [Pi.add_apply]
  cases hfj : f.1 j with
  | inr v =>
    suffices h1main : slotD L φ r i j (slotH L QE QV Hmat r i j u) f =
        ∑ g : TIdx E V r i,
          (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
          pairWeight L (1 - QE) (1 - QV) (Sum.inr v) (g.1 j) *
          (∏ t ∈ Finset.univ.filter (j < ·),
            pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) * u g by
      cases i with
      | zero => simpa using h1main
      | succ i' =>
        dsimp only
        have hz : slotH L QE QV Hmat r i' j (slotD L φ r i' j u) f = 0 := by
          change (match hf' : f.1 j with | Sum.inr _ => (0 : L) | Sum.inl _ => _) = 0
          split
          · rfl
          · rename_i _ h'; rw [hfj] at h'; cases h'
        rw [hz, add_zero]; exact h1main
    have h1 : slotD L φ r i j (slotH L QE QV Hmat r i j u) f =
        ((-1 : L) ^ leftRank (leftPos f.1) j) *
          ∑ e : E, φ v e * (slotH L QE QV Hmat r i j u) (updateLeft f j (by simp [hfj]) e) := by
      change (match hf' : f.1 j with | Sum.inl _ => (0 : L) | Sum.inr _ => _) = _
      split
      · rename_i _ h'; rw [hfj] at h'; cases h'
      · rename_i v' h'; rw [hfj] at h'; injection h' with h'; subst h'; rfl
    rw [h1]
    have hterm : ∀ e : E,
        (slotH L QE QV Hmat r i j u) (updateLeft f j (by simp [hfj]) e) =
        ((-1 : L) ^ leftRank (leftPos f.1) j) *
          ∑ g : TIdx E V r i,
            match g.1 j with
            | Sum.inl _ => 0
            | Sum.inr vg =>
              (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
              Hmat e vg *
              (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) * u g := by
      intro e
      have hupdj : (updateLeft f j (by simp [hfj]) e).1 j = Sum.inl e := by simp [updateLeft]
      change (match hf' : (updateLeft f j (by simp [hfj]) e).1 j with
        | Sum.inr _ => (0 : L) | Sum.inl _ => _) = _
      split
      · rename_i _ h'; rw [hupdj] at h'; cases h'
      · rename_i e' h'
        rw [hupdj] at h'; injection h' with h'; subst h'
        rw [leftPos_updateLeft, leftRank_insert_of_le (leftPos f.1) (le_refl j)]
        refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
        cases g.1 j with
        | inl _ => rfl
        | inr vg =>
          have hp1 : (∏ t ∈ Finset.univ.filter (· < j),
              pairWeight L QE QV ((updateLeft f j (by simp [hfj]) e).1 t) (g.1 t)) =
            ∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t) :=
            Finset.prod_congr rfl fun t ht => by
              simp [updateLeft, ne_of_lt (Finset.mem_filter.mp ht).2]
          have hp2 : (∏ t ∈ Finset.univ.filter (j < ·),
              pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) ((updateLeft f j (by simp [hfj]) e).1 t) (g.1 t)) =
            ∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t) :=
            Finset.prod_congr rfl fun t ht => by
              simp [updateLeft, ne_of_gt (Finset.mem_filter.mp ht).2]
          rw [hp1, hp2]
    simp_rw [hterm]
    have hsign_sq : ((-1 : L) ^ leftRank (leftPos f.1) j) * ((-1 : L) ^ leftRank (leftPos f.1) j) = 1 := by
      rw [← mul_pow]; norm_num
    trans (∑ e : E, ∑ g : TIdx E V r i,
        match g.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr vg =>
          (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
          (φ v e * Hmat e vg) *
          (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) * u g)
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hmove : ((-1 : L) ^ leftRank (leftPos f.1) j) *
          (φ v e * (((-1 : L) ^ leftRank (leftPos f.1) j) *
            ∑ g : TIdx E V r i, match g.1 j with
              | Sum.inl _ => 0
              | Sum.inr vg =>
                (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                Hmat e vg *
                (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) * u g)) =
          φ v e * ∑ g : TIdx E V r i, match g.1 j with
            | Sum.inl _ => 0
            | Sum.inr vg =>
              (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
              Hmat e vg *
              (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) * u g := by
        rw [mul_left_comm (φ v e), ← mul_assoc, hsign_sq, one_mul]
      rw [hmove, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      cases g.1 j with
      | inl _ => exact mul_zero _
      | inr vg => ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      cases hgj : g.1 j with
      | inl _ => simp [pairWeight]
      | inr vg =>
        have hpw : pairWeight L (1 - QE) (1 - QV) (Sum.inr v) (Sum.inr vg) = (1 - QV) v vg := rfl
        rw [hpw]
        have hmat : (∑ e : E, φ v e * Hmat e vg) = (1 - QV) v vg := by
          rw [← hHV']; rfl
        rw [← hmat]
        simp only [Finset.mul_sum, Finset.sum_mul]
  | inl e =>
    have h1 : slotD L φ r i j (slotH L QE QV Hmat r i j u) f = 0 := by
      change (match hf' : f.1 j with | Sum.inl _ => (0 : L) | Sum.inr _ => _) = 0
      split
      · rfl
      · rename_i _ h'; rw [hfj] at h'; cases h'
    rw [h1, zero_add]
    cases i with
    | zero =>
      have hjmem : j ∈ leftPos f.1 := by simp [leftPos, hfj]
      have hpos : 0 < (leftPos f.1).card := Finset.card_pos.mpr ⟨j, hjmem⟩
      have h0 := f.2; omega
    | succ i' =>
      change (slotH L QE QV Hmat r i' j (slotD L φ r i' j u) f) = _
      have hslotH : slotH L QE QV Hmat r i' j (slotD L φ r i' j u) f =
          ((-1 : L) ^ leftRank (leftPos f.1) j) *
            ∑ g : TIdx E V r i',
              match hg : g.1 j with
              | Sum.inl _ => 0
              | Sum.inr v =>
                (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                Hmat e v *
                (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) *
                (((-1 : L) ^ leftRank (leftPos g.1) j) *
                  ∑ e' : E, φ v e' * u (updateLeft g j (by rw [hg]; simp) e')) := by
        change (match hf' : f.1 j with | Sum.inr _ => (0 : L) | Sum.inl _ => _) = _
        split
        · rename_i _ h'; rw [hfj] at h'; cases h'
        · rename_i e₀ h'
          rw [hfj] at h'; injection h' with h'; subst h'
          refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
          split
          · rfl
          · rename_i v hg
            congr 1
            change (match hg' : g.1 j with | Sum.inl _ => (0 : L) | Sum.inr _ => _) = _
            split
            · rename_i _ h''; rw [hg] at h''; cases h''
            · rename_i v' h''; rw [hg] at h''; injection h'' with h''; subst h''; rfl
      rw [hslotH, Finset.mul_sum]
      let F : TIdx E V r (i' + 1) → V → L := fun g' v =>
        match g'.1 j with
        | Sum.inr _ => 0
        | Sum.inl e' =>
          (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g'.1 t)) *
          (Hmat e v * φ v e') *
          (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g'.1 t)) * u g'
      have hrew : (∑ g : TIdx E V r i',
          ((-1 : L) ^ leftRank (leftPos f.1) j) *
            match hg : g.1 j with
            | Sum.inl _ => 0
            | Sum.inr v =>
              (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
              Hmat e v *
              (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) *
              (((-1 : L) ^ leftRank (leftPos g.1) j) *
                ∑ e' : E, φ v e' * u (updateLeft g j (by rw [hg]; simp) e'))) =
        ∑ g : TIdx E V r i',
          match hg : g.1 j with
          | Sum.inl _ => 0
          | Sum.inr v => ∑ e' : E, F (updateLeft g j (by rw [hg]; simp) e') v := by
        refine Finset.sum_congr rfl fun g _ => ?_
        split
        · exact mul_zero _
        · rename_i v hg
          have hsign_cancel :
              ((-1 : L) ^ leftRank (leftPos f.1) j) *
              ((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
               (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t))) *
              ((-1 : L) ^ leftRank (leftPos g.1) j) =
              (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
              (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) := by
            by_cases h0 : (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) = 0
            · rw [h0]; ring
            · have hlp := leftPos_eq_erase_of_prod_ne_zero L QE QV j f.1 g.1 (by simp [hg]) h0
              have hrk : leftRank (leftPos g.1) j = leftRank (leftPos f.1) j := by
                rw [hlp, leftRank_erase_of_le (leftPos f.1) (le_refl j)]
              rw [hrk]
              have hsq : ((-1 : L) ^ leftRank (leftPos f.1) j) *
                  ((-1 : L) ^ leftRank (leftPos f.1) j) = 1 := by
                rw [← mul_pow]; norm_num
              calc ((-1 : L) ^ leftRank (leftPos f.1) j) *
                    ((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                     (∏ t ∈ Finset.univ.filter (j < ·),
                       pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t))) *
                    ((-1 : L) ^ leftRank (leftPos f.1) j)
                  = (((-1 : L) ^ leftRank (leftPos f.1) j) *
                      ((-1 : L) ^ leftRank (leftPos f.1) j)) *
                    ((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                     (∏ t ∈ Finset.univ.filter (j < ·),
                       pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t))) := by ring
                _ = 1 * ((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                     (∏ t ∈ Finset.univ.filter (j < ·),
                       pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t))) := by rw [hsq]
                _ = _ := one_mul _
          have hpull : ((-1 : L) ^ leftRank (leftPos f.1) j) *
              ((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
               Hmat e v *
               (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) *
               (((-1 : L) ^ leftRank (leftPos g.1) j) *
                 ∑ e' : E, φ v e' * u (updateLeft g j (by rw [hg]; simp) e'))) =
              ∑ e' : E,
                (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                (Hmat e v * φ v e') *
                (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) *
                u (updateLeft g j (by rw [hg]; simp) e') := by
            calc _ = (((-1 : L) ^ leftRank (leftPos f.1) j) *
                  ((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                   (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t))) *
                  ((-1 : L) ^ leftRank (leftPos g.1) j)) *
                  (Hmat e v * ∑ e' : E, φ v e' * u (updateLeft g j (by rw [hg]; simp) e')) := by ring
              _ = ((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                   (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t))) *
                  (Hmat e v * ∑ e' : E, φ v e' * u (updateLeft g j (by rw [hg]; simp) e')) := by
                    rw [hsign_cancel]
              _ = _ := by
                simp only [Finset.mul_sum]
                refine Finset.sum_congr rfl fun e' _ => by ring
          rw [hpull]
          refine Finset.sum_congr rfl fun e' _ => ?_
          dsimp [F]
          have hupdj : (updateLeft g j (by rw [hg]; simp) e').1 j = Sum.inl e' := by simp [updateLeft]
          rw [hupdj]
          have hp1 : (∏ t ∈ Finset.univ.filter (· < j),
              pairWeight L QE QV (f.1 t) ((updateLeft g j (by rw [hg]; simp) e').1 t)) =
            ∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t) :=
            Finset.prod_congr rfl fun t ht => by
              simp [updateLeft, ne_of_lt (Finset.mem_filter.mp ht).2]
          have hp2 : (∏ t ∈ Finset.univ.filter (j < ·),
              pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) ((updateLeft g j (by rw [hg]; simp) e').1 t)) =
            ∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t) :=
            Finset.prod_congr rfl fun t ht => by
              simp [updateLeft, ne_of_gt (Finset.mem_filter.mp ht).2]
          rw [hp1, hp2]
      rw [hrew, sum_tidx_inr_sum_E L j F]
      refine Finset.sum_congr rfl fun g' _ => ?_
      cases hg' : g'.1 j with
      | inr _ => simp [pairWeight]
      | inl e' =>
        dsimp only [F]
        rw [hg']
        have hpw : pairWeight L (1 - QE) (1 - QV) (Sum.inl e) (Sum.inl e') = (1 - QE) e e' := rfl
        rw [hpw]
        have hmat : (∑ v : V, Hmat e v * φ v e') = (1 - QE) e e' := by
          rw [← hHE']; rfl
        rw [← hmat]
        simp only [Finset.mul_sum, Finset.sum_mul]
private lemma slotD_slotH_ne {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : Matrix V E L) (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L)
    (hQcomm : φ * QE = QV * φ)
    (r i : ℕ) {j k : Fin r} (hkj : k ≠ j) (u : TMod L E V r i) :
    slotD L φ r i k (slotH L QE QV Hmat r i j u) +
      (match i, u with
       | 0, _ => 0
       | i' + 1, u => slotH L QE QV Hmat r i' j (slotD L φ r i' k u)) = 0 := by
  let ME : Matrix E E L := if k < j then QE else 1
  let MV : Matrix V V L := if k < j then QV else 1
  have hMcomm : φ * ME = MV * φ := by
    dsimp [ME, MV]; split_ifs <;> simp [hQcomm]
  funext f
  simp only [Pi.add_apply, Pi.zero_apply]
  cases hfj : f.1 j with
  | inr vj =>
    have h1 : slotD L φ r i k (slotH L QE QV Hmat r i j u) f = 0 := by
      change (match hf' : f.1 k with | Sum.inl _ => (0 : L) | Sum.inr _ => _) = 0
      split
      · rfl
      · rename_i vk hfk
        have hsum0 : (∑ ek : E, φ vk ek *
            (slotH L QE QV Hmat r i j u) (updateLeft f k (by rw [hfk]; simp) ek)) = 0 := by
          refine Finset.sum_eq_zero fun ek _ => ?_
          have hupdj : (updateLeft f k (by rw [hfk]; simp) ek).1 j = Sum.inr vj := by
            simp [updateLeft, hkj.symm, hfj]
          have hsh0 : (slotH L QE QV Hmat r i j u) (updateLeft f k (by rw [hfk]; simp) ek) = 0 := by
            change (match hf' : (updateLeft f k (by rw [hfk]; simp) ek).1 j with
              | Sum.inr _ => (0 : L) | Sum.inl _ => _) = 0
            split
            · rfl
            · rename_i _ h'; rw [hupdj] at h'; cases h'
          rw [hsh0, mul_zero]
        rw [hsum0, mul_zero]
    rw [h1, zero_add]
    cases i with
    | zero => rfl
    | succ i' =>
      change (match hf' : f.1 j with | Sum.inr _ => (0 : L) | Sum.inl _ => _) = 0
      split
      · rfl
      · rename_i _ h'; rw [hfj] at h'; cases h'
  | inl ej =>
    cases i with
    | zero =>
      have hjmem : j ∈ leftPos f.1 := by simp [leftPos, hfj]
      have hpos : 0 < (leftPos f.1).card := Finset.card_pos.mpr ⟨j, hjmem⟩
      have h0 := f.2; omega
    | succ i' =>
      dsimp only
      cases hfk : f.1 k with
      | inl ek =>
        have h1 : slotD L φ r (i' + 1) k (slotH L QE QV Hmat r (i' + 1) j u) f = 0 := by
          change (match hf' : f.1 k with | Sum.inl _ => (0 : L) | Sum.inr _ => _) = 0
          split
          · rfl
          · rename_i _ h'; rw [hfk] at h'; cases h'
        have h2 : slotH L QE QV Hmat r i' j (slotD L φ r i' k u) f = 0 := by
          change (match hf' : f.1 j with | Sum.inr _ => (0 : L) | Sum.inl _ => _) = 0
          split
          · rfl
          · rename_i e' h'
            have hsum0 : (∑ g : TIdx E V r i',
                match hg : g.1 j with
                | Sum.inl _ => (0 : L)
                | Sum.inr v =>
                  (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                  Hmat e' v *
                  (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) *
                  (slotD L φ r i' k u) g) = 0 := by
              refine Finset.sum_eq_zero fun g _ => ?_
              split
              · rfl
              · rename_i v hgj
                cases hgk : g.1 k with
                | inl _ =>
                  have hsd0 : (slotD L φ r i' k u) g = 0 := by
                    change (match hg' : g.1 k with | Sum.inl _ => (0 : L) | Sum.inr _ => _) = 0
                    split
                    · rfl
                    · rename_i _ h''; rw [hgk] at h''; cases h''
                  rw [hsd0, mul_zero]
                | inr _ =>
                  have hp0 : (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                      (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) = 0 := by
                    rw [prod_lt_mul_prod_gt_eq L QE QV hkj f.1 g.1, hfk, hgk]
                    simp [pairWeight]
                  calc _ = ((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                        (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t))) *
                        (Hmat e' v * (slotD L φ r i' k u) g) := by ring
                    _ = 0 * _ := by rw [hp0]
                    _ = 0 := zero_mul _
            rw [hsum0, mul_zero]
        rw [h1, h2, add_zero]
      | inr vk =>
        let S : L :=
          ∑ g : TIdx E V r (i' + 1),
            match g.1 j, g.1 k with
            | Sum.inr vj, Sum.inl ek' =>
              (φ * ME) vk ek' * prodExcept L QE QV j k f.1 g.1 * Hmat ej vj * u g
            | _, _ => 0
        have h1 : slotD L φ r (i' + 1) k (slotH L QE QV Hmat r (i' + 1) j u) f =
            (((-1 : L) ^ leftRank (leftPos f.1) k) *
             ((-1 : L) ^ leftRank (insert k (leftPos f.1)) j)) * S := by
          have hsd : slotD L φ r (i' + 1) k (slotH L QE QV Hmat r (i' + 1) j u) f =
              ((-1 : L) ^ leftRank (leftPos f.1) k) *
                ∑ ek : E, φ vk ek *
                  (slotH L QE QV Hmat r (i' + 1) j u) (updateLeft f k (by simp [hfk]) ek) := by
            change (match hf' : f.1 k with | Sum.inl _ => (0 : L) | Sum.inr _ => _) = _
            split
            · rename_i _ h'; rw [hfk] at h'; cases h'
            · rename_i v' h'; rw [hfk] at h'; injection h' with h'; subst h'; rfl
          rw [hsd]
          have hsh : ∀ ek : E,
              (slotH L QE QV Hmat r (i' + 1) j u) (updateLeft f k (by simp [hfk]) ek) =
              ((-1 : L) ^ leftRank (insert k (leftPos f.1)) j) *
                ∑ g : TIdx E V r (i' + 1),
                  match g.1 j, g.1 k with
                  | Sum.inr vj, Sum.inl ek' =>
                    ME ek ek' * prodExcept L QE QV j k f.1 g.1 * Hmat ej vj * u g
                  | _, _ => 0 := by
            intro ek
            have hupdj : (updateLeft f k (by simp [hfk]) ek).1 j = Sum.inl ej := by
              simp [updateLeft, hkj.symm, hfj]
            change (match hf' : (updateLeft f k (by simp [hfk]) ek).1 j with
              | Sum.inr _ => (0 : L) | Sum.inl _ => _) = _
            split
            · rename_i _ h'; rw [hupdj] at h'; cases h'
            · rename_i e' h'
              rw [hupdj] at h'; injection h' with h'; subst h'
              rw [leftPos_updateLeft]
              refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
              cases hgj : g.1 j with
              | inl _ => rfl
              | inr vj =>
                have hpe : prodExcept L QE QV j k (updateLeft f k (by simp [hfk]) ek).1 g.1 =
                    prodExcept L QE QV j k f.1 g.1 := by
                  dsimp [prodExcept]
                  congr 1
                  · exact Finset.prod_congr rfl fun t ht => by
                      simp [updateLeft, Finset.ne_of_mem_erase ht]
                  · exact Finset.prod_congr rfl fun t ht => by
                      simp [updateLeft, Finset.ne_of_mem_erase ht]
                have hupdk : (updateLeft f k (by simp [hfk]) ek).1 k = Sum.inl ek := by
                  simp [updateLeft]
                have hprod := prod_lt_mul_prod_gt_eq L QE QV hkj
                  (updateLeft f k (by simp [hfk]) ek).1 g.1
                rw [hupdk, hpe] at hprod
                cases hgk : g.1 k with
                | inr _ =>
                  have hp0 : (∏ t ∈ Finset.univ.filter (· < j),
                      pairWeight L QE QV ((updateLeft f k (by simp [hfk]) ek).1 t) (g.1 t)) *
                    (∏ t ∈ Finset.univ.filter (j < ·),
                      pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) ((updateLeft f k (by simp [hfk]) ek).1 t) (g.1 t)) = 0 := by
                    rw [hprod, hgk]; simp [pairWeight]
                  calc _ = ((∏ t ∈ Finset.univ.filter (· < j),
                        pairWeight L QE QV ((updateLeft f k (by simp [hfk]) ek).1 t) (g.1 t)) *
                      (∏ t ∈ Finset.univ.filter (j < ·),
                        pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) ((updateLeft f k (by simp [hfk]) ek).1 t) (g.1 t))) *
                      (Hmat ej vj * u g) := by ring
                    _ = 0 * _ := by rw [hp0]
                    _ = 0 := zero_mul _
                | inl ek' =>
                  have hpw : pairWeight L (if k < j then QE else (1 : Matrix E E L))
                      (if k < j then QV else (1 : Matrix V V L))
                      (Sum.inl ek) (Sum.inl ek') = ME ek ek' := by
                    dsimp [ME, pairWeight]; by_cases hlt : k < j <;> simp [hlt]
                  calc _ = ((∏ t ∈ Finset.univ.filter (· < j),
                        pairWeight L QE QV ((updateLeft f k (by simp [hfk]) ek).1 t) (g.1 t)) *
                      (∏ t ∈ Finset.univ.filter (j < ·),
                        pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) ((updateLeft f k (by simp [hfk]) ek).1 t) (g.1 t))) *
                      (Hmat ej vj * u g) := by ring
                    _ = (ME ek ek' * prodExcept L QE QV j k f.1 g.1) * (Hmat ej vj * u g) := by
                      rw [hprod, hgk, hpw]
                    _ = _ := by ring
          simp_rw [hsh]
          have hpull : ((-1 : L) ^ leftRank (leftPos f.1) k) *
              (∑ ek : E, φ vk ek * (((-1 : L) ^ leftRank (insert k (leftPos f.1)) j) *
                ∑ g : TIdx E V r (i' + 1), match g.1 j, g.1 k with
                  | Sum.inr vj, Sum.inl ek' =>
                    ME ek ek' * prodExcept L QE QV j k f.1 g.1 * Hmat ej vj * u g
                  | _, _ => 0)) =
              (((-1 : L) ^ leftRank (leftPos f.1) k) *
               ((-1 : L) ^ leftRank (insert k (leftPos f.1)) j)) *
              (∑ ek : E, ∑ g : TIdx E V r (i' + 1), match g.1 j, g.1 k with
                | Sum.inr vj, Sum.inl ek' =>
                  (φ vk ek * ME ek ek') * prodExcept L QE QV j k f.1 g.1 * Hmat ej vj * u g
                | _, _ => 0) := by
            rw [mul_assoc]; congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ek _ => ?_
            rw [← mul_assoc, mul_comm (φ vk ek), mul_assoc]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            cases g.1 j with
            | inl _ => exact mul_zero _
            | inr vj =>
              cases g.1 k with
              | inr _ => exact mul_zero _
              | inl ek' => ring
          rw [hpull]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ => ?_
          cases g.1 j with
          | inl _ => simp
          | inr vj =>
            cases g.1 k with
            | inr _ => simp
            | inl ek' =>
              change (∑ ek : E, (φ vk ek * ME ek ek') * prodExcept L QE QV j k f.1 g.1 * Hmat ej vj * u g) =
                (∑ ek : E, φ vk ek * ME ek ek') * prodExcept L QE QV j k f.1 g.1 * Hmat ej vj * u g
              simp only [Finset.sum_mul]
        have h2 : slotH L QE QV Hmat r i' j (slotD L φ r i' k u) f =
            (((-1 : L) ^ leftRank (leftPos f.1) j) *
             ((-1 : L) ^ leftRank ((leftPos f.1).erase j) k)) * S := by
          have hsh : slotH L QE QV Hmat r i' j (slotD L φ r i' k u) f =
              ((-1 : L) ^ leftRank (leftPos f.1) j) *
                ∑ g : TIdx E V r i',
                  match hgj : g.1 j with
                  | Sum.inl _ => 0
                  | Sum.inr vj =>
                    (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                    Hmat ej vj *
                    (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) *
                    (slotD L φ r i' k u) g := by
            change (match hf' : f.1 j with | Sum.inr _ => (0 : L) | Sum.inl _ => _) = _
            split
            · rename_i _ h'; rw [hfj] at h'; cases h'
            · rename_i e' h'; rw [hfj] at h'; injection h' with h'; subst h'; rfl
          rw [hsh, mul_assoc]
          congr 1
          let F : TIdx E V r (i' + 1) → V → L := fun g' vk' =>
            match g'.1 j, g'.1 k with
            | Sum.inr vj, Sum.inl ek' =>
              (MV vk vk' * φ vk' ek') * prodExcept L QE QV j k f.1 g'.1 * Hmat ej vj * u g'
            | _, _ => 0
          have hrew : (∑ g : TIdx E V r i',
              match hgj : g.1 j with
              | Sum.inl _ => (0 : L)
              | Sum.inr vj =>
                (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                Hmat ej vj *
                (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) *
                (slotD L φ r i' k u) g) =
              ((-1 : L) ^ leftRank ((leftPos f.1).erase j) k) *
              ∑ g : TIdx E V r i',
                match hgk : g.1 k with
                | Sum.inl _ => 0
                | Sum.inr vk' => ∑ ek' : E, F (updateLeft g k (by rw [hgk]; simp) ek') vk' := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            split
            · rename_i e_j hgj
              split
              · exact (mul_zero _).symm
              · rename_i vk' hgk
                have hs0 : (∑ ek' : E, F (updateLeft g k (by rw [hgk]; simp) ek') vk') = 0 := by
                  refine Finset.sum_eq_zero fun ek' _ => ?_
                  have hupdj : (updateLeft g k (by rw [hgk]; simp) ek').1 j = Sum.inl e_j := by
                    simp [updateLeft, hkj.symm, hgj]
                  dsimp [F]; rw [hupdj]
                rw [hs0, mul_zero]
            · rename_i vj hgj
              have hsd : (slotD L φ r i' k u) g =
                  match hgk : g.1 k with
                  | Sum.inl _ => 0
                  | Sum.inr vk' =>
                    ((-1 : L) ^ leftRank (leftPos g.1) k) *
                      ∑ ek' : E, φ vk' ek' * u (updateLeft g k (by rw [hgk]; simp) ek') := rfl
              rw [hsd]
              split
              · rw [mul_zero, mul_zero]
              · rename_i vk' hgk
                have hprod_sign :
                    ((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                     (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t))) *
                    ((-1 : L) ^ leftRank (leftPos g.1) k) =
                    ((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                     (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t))) *
                    ((-1 : L) ^ leftRank ((leftPos f.1).erase j) k) := by
                  by_cases h0 : (∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                      (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t)) = 0
                  · rw [h0]; ring
                  · rw [leftPos_eq_erase_of_prod_ne_zero L QE QV j f.1 g.1 (by simp [hgj]) h0]
                have hsplit := prod_lt_mul_prod_gt_eq L QE QV hkj f.1 g.1
                rw [hfk, hgk] at hsplit
                have hpw : pairWeight L (if k < j then QE else (1 : Matrix E E L))
                    (if k < j then QV else (1 : Matrix V V L))
                    (Sum.inr vk) (Sum.inr vk') = MV vk vk' := by
                  dsimp [MV, pairWeight]; by_cases hlt : k < j <;> simp [hlt]
                rw [hpw] at hsplit
                calc _ = (((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                      (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t))) *
                      ((-1 : L) ^ leftRank (leftPos g.1) k)) *
                      (Hmat ej vj * ∑ ek' : E, φ vk' ek' * u (updateLeft g k (by rw [hgk]; simp) ek')) := by ring
                  _ = (((∏ t ∈ Finset.univ.filter (· < j), pairWeight L QE QV (f.1 t) (g.1 t)) *
                      (∏ t ∈ Finset.univ.filter (j < ·), pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (f.1 t) (g.1 t))) *
                      ((-1 : L) ^ leftRank ((leftPos f.1).erase j) k)) *
                      (Hmat ej vj * ∑ ek' : E, φ vk' ek' * u (updateLeft g k (by rw [hgk]; simp) ek')) := by
                        rw [hprod_sign]
                  _ = ((-1 : L) ^ leftRank ((leftPos f.1).erase j) k) *
                      ∑ ek' : E, (MV vk vk' * φ vk' ek') * prodExcept L QE QV j k f.1 g.1 *
                        Hmat ej vj * u (updateLeft g k (by rw [hgk]; simp) ek') := by
                        rw [hsplit]
                        simp only [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun ek' _ => by ring
                  _ = ((-1 : L) ^ leftRank ((leftPos f.1).erase j) k) *
                      ∑ ek' : E, F (updateLeft g k (by rw [hgk]; simp) ek') vk' := by
                        congr 1
                        refine Finset.sum_congr rfl fun ek' _ => ?_
                        dsimp [F]
                        have hupdj : (updateLeft g k (by rw [hgk]; simp) ek').1 j = Sum.inr vj := by
                          simp [updateLeft, hkj.symm, hgj]
                        have hupdk : (updateLeft g k (by rw [hgk]; simp) ek').1 k = Sum.inl ek' := by
                          simp [updateLeft]
                        have hpe : prodExcept L QE QV j k f.1 (updateLeft g k (by rw [hgk]; simp) ek').1 =
                            prodExcept L QE QV j k f.1 g.1 := by
                          dsimp [prodExcept]
                          congr 1
                          · exact Finset.prod_congr rfl fun t ht => by
                              simp [updateLeft, Finset.ne_of_mem_erase ht]
                          · exact Finset.prod_congr rfl fun t ht => by
                              simp [updateLeft, Finset.ne_of_mem_erase ht]
                        rw [hupdj, hupdk, hpe]
          rw [hrew, sum_tidx_inr_sum_E L k F]
          congr 1
          refine Finset.sum_congr rfl fun g' _ => ?_
          cases hg'j : g'.1 j with
          | inl _ =>
            cases hg'k : g'.1 k with
            | inr _ => rfl
            | inl _ => simp [F, hg'j]
          | inr vj =>
            cases hg'k : g'.1 k with
            | inr _ => rfl
            | inl ek' =>
              simp only [F, hg'j, hg'k]
              have hmat : (∑ vk' : V, MV vk vk' * φ vk' ek') = (φ * ME) vk ek' := by
                rw [hMcomm]; rfl
              rw [← hmat]
              simp only [Finset.sum_mul]
        rw [h1, h2, ← add_mul]
        have hjmem : j ∈ leftPos f.1 := by simp [leftPos, hfj]
        have hknot : k ∉ leftPos f.1 := by simp [leftPos, hfk]
        rw [neg_one_pow_sign_anti L (leftPos f.1) hjmem hknot hkj, zero_mul]
lemma diffT_slotH_add_slotH_diffT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : Matrix V E L) (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L)
    (hQcomm : φ * QE = QV * φ)
    (hH_E : Hmat * φ + QE = 1) (hH_V : φ * Hmat + QV = 1)
    (r i : ℕ) (j : Fin r) (u : TMod L E V r i) :
    diffT L φ r i (slotH L QE QV Hmat r i j u) +
      (match i, u with
       | 0, _ => 0
       | i' + 1, u => slotH L QE QV Hmat r i' j (diffT L φ r i' u)) =
    partialMapT L QE QV r i j.1 u - partialMapT L QE QV r i (j.1 + 1) u := by
  cases i with
  | zero =>
    rw [diffT_eq_sum_slotD L φ, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_zero]
    have hrest : (∑ k ∈ Finset.univ.erase j, slotD L φ r 0 k (slotH L QE QV Hmat r 0 j u)) = 0 :=
      Finset.sum_eq_zero fun k hk => by
        simpa using slotD_slotH_ne L φ QE QV Hmat hQcomm r 0 (Finset.ne_of_mem_erase hk) u
    rw [hrest, add_zero]
    simpa using slotD_slotH_same L φ QE QV Hmat hH_E hH_V r 0 j u
  | succ i' =>
    dsimp only
    rw [diffT_eq_sum_slotD L φ, diffT_eq_sum_slotD L φ, map_sum, ← Finset.sum_add_distrib,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : (∑ k ∈ Finset.univ.erase j,
        (slotD L φ r (i' + 1) k (slotH L QE QV Hmat r (i' + 1) j u) +
         slotH L QE QV Hmat r i' j (slotD L φ r i' k u))) = 0 :=
      Finset.sum_eq_zero fun k hk =>
        slotD_slotH_ne L φ QE QV Hmat hQcomm r (i' + 1) (Finset.ne_of_mem_erase hk) u
    rw [hrest, add_zero]
    exact slotD_slotH_same L φ QE QV Hmat hH_E hH_V r (i' + 1) j u
theorem homotopyT_eq {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : Matrix V E L) (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L)
    (hQcomm : φ * QE = QV * φ)
    (hH_E : Hmat * φ + QE = 1) (hH_V : φ * Hmat + QV = 1)
    (r i : ℕ) (u : TMod L E V r i) :
    diffT L φ r i (homotopyT L QE QV Hmat r i u) +
      (match i, u with
       | 0, _ => 0
       | i' + 1, u => homotopyT L QE QV Hmat r i' (diffT L φ r i' u)) =
    u - mapT L QE QV r i u := by
  have hsum :
      diffT L φ r i (homotopyT L QE QV Hmat r i u) +
        (match i, u with
         | 0, _ => 0
         | i' + 1, u => homotopyT L QE QV Hmat r i' (diffT L φ r i' u)) =
      ∑ j : Fin r, (partialMapT L QE QV r i j.1 u - partialMapT L QE QV r i (j.1 + 1) u) := by
    rw [homotopyT_eq_sum_slotH, map_sum]
    cases i with
    | zero =>
      simp only [add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa using diffT_slotH_add_slotH_diffT L φ QE QV Hmat hQcomm hH_E hH_V r 0 j u
    | succ i' =>
      dsimp only
      rw [homotopyT_eq_sum_slotH, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ =>
        diffT_slotH_add_slotH_diffT L φ QE QV Hmat hQcomm hH_E hH_V r (i' + 1) j u
  rw [hsum, Fin.sum_univ_eq_sum_range (fun k => partialMapT L QE QV r i k u - partialMapT L QE QV r i (k + 1) u) r]
  have htele : ∀ n : ℕ,
      (∑ k ∈ Finset.range n, (partialMapT L QE QV r i k u - partialMapT L QE QV r i (k + 1) u)) =
      partialMapT L QE QV r i 0 u - partialMapT L QE QV r i n u := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; abel
  rw [htele r, partialMapT_zero, partialMapT_full]
noncomputable def homotopySym {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L) (r i : ℕ) :
    SymMod L E V r i →ₗ[L] SymMod L E V r (i + 1) :=
  (reynoldsT L E V r (i + 1)).comp ((homotopyT L QE QV Hmat r i).comp (SymMod L E V r i).subtype)
theorem homotopySym_eq {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : Matrix V E L) (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L)
    (hQcomm : φ * QE = QV * φ)
    (hH_E : Hmat * φ + QE = 1) (hH_V : φ * Hmat + QV = 1)
    (r i : ℕ) (u : SymMod L E V r i) :
    diffSym L φ r i (homotopySym L QE QV Hmat r i u) +
      (match i, u with
       | 0, _ => 0
       | i' + 1, u => homotopySym L QE QV Hmat r i' (diffSym L φ r i' u)) =
    u - mapSym L QE QV r i u := by
  have h := congrArg (reynoldsT L E V r i) (homotopyT_eq L φ QE QV Hmat hQcomm hH_E hH_V r i u.1)
  rw [map_add, map_sub, reynoldsT_incl] at h
  have hmap_rey : reynoldsT L E V r i (mapT L QE QV r i u.1) = mapSym L QE QV r i u :=
    reynoldsT_incl L (mapSym L QE QV r i u)
  rw [hmap_rey] at h
  rw [← reynoldsT_comm_diff L φ r i] at h
  cases i with
  | zero => simpa [homotopySym] using h
  | succ i' => simpa [homotopySym, diffSym] using h
end FunctorialityAndHomotopy
section ContractionAndSplitModel
variable (L : Type*) [CommRing L] [Algebra ℂ L]
def snocRight {E V : Type} {r i : ℕ} (g : TIdx E V r i) (v : V) : TIdx E V (r + 1) i :=
  ⟨Fin.snoc g.1 (Sum.inr v), by
    have hmap : leftPos (Fin.snoc g.1 (Sum.inr v)) = (leftPos g.1).map Fin.castSuccEmb := by
      ext j
      refine Fin.lastCases ?_ (fun t => ?_) j
      · simp [leftPos, Fin.snoc_last]
      · simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc,
          Finset.mem_map, Fin.castSuccEmb_apply]
        exact ⟨fun h => ⟨t, h, rfl⟩, by rintro ⟨s, hs, hst⟩; exact Fin.castSucc_inj.mp hst ▸ hs⟩
    rw [hmap, Finset.card_map, g.2]⟩
def contractT {E V : Type} [Fintype V] (θ : V → L) (r i : ℕ) :
    TMod L E V (r + 1) i →ₗ[L] TMod L E V r i where
  toFun u g := ∑ v : V, θ v * u (snocRight g v)
  map_add' _ _ := by funext g; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    funext g; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by ring
def liftPermLast {r : ℕ} (σ : Equiv.Perm (Fin r)) : Equiv.Perm (Fin (r + 1)) where
  toFun := Fin.lastCases (Fin.last r) (fun t => (σ t).castSucc)
  invFun := Fin.lastCases (Fin.last r) (fun t => (σ.symm t).castSucc)
  left_inv x := Fin.lastCases (by simp) (fun t => by simp) x
  right_inv x := Fin.lastCases (by simp) (fun t => by simp) x
lemma liftPermLast_inv {r : ℕ} (σ : Equiv.Perm (Fin r)) :
    (liftPermLast σ)⁻¹ = liftPermLast σ⁻¹ := by
  apply Equiv.Perm.ext; intro x
  apply (liftPermLast σ).injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  refine Fin.lastCases (by simp [liftPermLast]) (fun t => by simp [liftPermLast]) x
lemma koszulSignSet_liftPermLast {r i : ℕ} (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r))
    (hS : S.card = i) :
    koszulSignSet (liftPermLast σ) (S.map Fin.castSuccEmb) (by rw [Finset.card_map, hS]) =
      koszulSignSet σ S hS := by
  have hperm : koszulPermSet (liftPermLast σ) (S.map Fin.castSuccEmb) (by rw [Finset.card_map, hS]) =
      koszulPermSet σ S hS := by
    have hord : ∀ (T : Finset (Fin r)) (hT : T.card = i) (t : Fin i),
        (((T.map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map, hT]) t).1) =
        ((T.orderIsoOfFin hT t).1).castSucc := by
      intro T hT t
      let hT' : (T.map Fin.castSuccEmb).card = i := by rw [Finset.card_map, hT]
      let e1 : Fin i ↪o Fin (r + 1) :=
        { toFun := fun k => (((T.map Fin.castSuccEmb).orderIsoOfFin hT' k).1)
          inj' := fun a b h => ((T.map Fin.castSuccEmb).orderIsoOfFin hT').injective (Subtype.ext h)
          map_rel_iff' := fun {a b} => ((T.map Fin.castSuccEmb).orderIsoOfFin hT').le_iff_le }
      let e2 : Fin i ↪o Fin (r + 1) :=
        { toFun := fun k => ((T.orderIsoOfFin hT k).1).castSucc
          inj' := fun a b h => (T.orderIsoOfFin hT).injective (Subtype.ext (Fin.castSucc_inj.mp h))
          map_rel_iff' := fun {a b} => by
            change ((T.orderIsoOfFin hT a).1).castSucc ≤ ((T.orderIsoOfFin hT b).1).castSucc ↔ a ≤ b
            rw [Fin.castSucc_le_castSucc_iff]
            exact (T.orderIsoOfFin hT).le_iff_le }
      have hr : Set.range e1 = Set.range e2 := by
        ext x
        constructor
        · rintro ⟨k, rfl⟩
          have hx := ((T.map Fin.castSuccEmb).orderIsoOfFin hT' k).2
          rcases Finset.mem_map.mp hx with ⟨y, hy, hyx⟩
          refine ⟨(T.orderIsoOfFin hT).symm ⟨y, hy⟩, ?_⟩
          have : ((T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm ⟨y, hy⟩)).1) = y :=
            congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨y, hy⟩)
          change ((T.orderIsoOfFin hT ((T.orderIsoOfFin hT).symm ⟨y, hy⟩)).1).castSucc = _
          rw [this]; exact hyx
        · rintro ⟨k, rfl⟩
          have hx : ((T.orderIsoOfFin hT k).1).castSucc ∈ T.map Fin.castSuccEmb :=
            Finset.mem_map.mpr ⟨_, (T.orderIsoOfFin hT k).2, rfl⟩
          refine ⟨((T.map Fin.castSuccEmb).orderIsoOfFin hT').symm ⟨_, hx⟩, ?_⟩
          exact congrArg Subtype.val (((T.map Fin.castSuccEmb).orderIsoOfFin hT').apply_symm_apply ⟨_, hx⟩)
      exact congrFun (congrArg DFunLike.coe (orderEmbedding_eq_of_range_eq e1 e2 hr)) t
    apply Equiv.Perm.ext; intro t
    dsimp [koszulPermSet]
    have hmap : (S.map Fin.castSuccEmb).map (liftPermLast σ).toEmbedding =
        (S.map σ.toEmbedding).map Fin.castSuccEmb := by
      ext x
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨σ z, ⟨z, hz, rfl⟩, by simp [liftPermLast]⟩
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z.castSucc, ⟨z, hz, rfl⟩, by simp [liftPermLast]⟩
    apply Fin.castSucc_inj.mp
    have hval_eq : ∀ (T₁ T₂ : Finset (Fin (r + 1))) (h₁ : T₁.card = i) (h₂ : T₂.card = i)
        (hT : T₁ = T₂) (a : Fin i),
        ((T₁.orderIsoOfFin h₁ a).1) = ((T₂.orderIsoOfFin h₂ a).1) := by
      intro T₁ T₂ h₁ h₂ hT a; subst hT; rfl
    have hord2 := hord (S.map σ.toEmbedding) (by rw [Finset.card_map, hS])
    have h1 : (((S.map σ.toEmbedding).map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map, Finset.card_map, hS])
        ((((S.map Fin.castSuccEmb).map (liftPermLast σ).toEmbedding).orderIsoOfFin (by rw [Finset.card_map, Finset.card_map, hS])).symm
          ⟨(liftPermLast σ) (((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map, hS]) t).1),
           Finset.mem_map.mpr ⟨_, ((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map, hS]) t).2, rfl⟩⟩)).1 =
        (liftPermLast σ) (((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map, hS]) t).1) := by
      rw [← hval_eq _ _ _ _ hmap]
      exact congrArg Subtype.val (((S.map Fin.castSuccEmb).map (liftPermLast σ).toEmbedding).orderIsoOfFin (by rw [Finset.card_map, Finset.card_map, hS]) |>.apply_symm_apply _)
    have h2 : (((S.map σ.toEmbedding).map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map, Finset.card_map, hS])
        (((S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map, hS])).symm
          ⟨σ ((S.orderIsoOfFin hS t).1), Finset.mem_map.mpr ⟨_, (S.orderIsoOfFin hS t).2, rfl⟩⟩)).1 =
        (σ ((S.orderIsoOfFin hS t).1)).castSucc := by
      rw [hord2]
      congr 1
      exact congrArg Subtype.val ((S.map σ.toEmbedding).orderIsoOfFin _ |>.apply_symm_apply _)
    have h3 : (liftPermLast σ) (((S.map Fin.castSuccEmb).orderIsoOfFin (by rw [Finset.card_map, hS]) t).1) =
        (σ ((S.orderIsoOfFin hS t).1)).castSucc := by
      rw [hord S hS t]; simp [liftPermLast]
    have h4 := (h1.trans h3).trans h2.symm
    exact congrArg Fin.castSucc
      ((((S.map σ.toEmbedding).map Fin.castSuccEmb).orderIsoOfFin
        (by rw [Finset.card_map, Finset.card_map, hS])).injective (Subtype.ext h4))
  rw [koszulSignSet, koszulSignSet, hperm]
def contractSym {E V : Type} [Fintype V] (θ : V → L) (r i : ℕ) :
    SymMod L E V (r + 1) i →ₗ[L] SymMod L E V r i where
  toFun u := ⟨contractT L θ r i u.1, fun σ => by
    funext g
    dsimp [contractT, permT]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hu := congrFun (u.2 (liftPermLast σ)) (snocRight g v)
    dsimp [permT] at hu
    have hact : permAct (liftPermLast σ)⁻¹ (snocRight g v) = snocRight (permAct σ⁻¹ g) v := by
      apply Subtype.ext; funext t
      dsimp only [permAct, snocRight]
      rw [inv_inv, inv_inv]
      refine Fin.lastCases (by simp [liftPermLast]) (fun s => by simp [liftPermLast]) t
    have hlp : leftPos (snocRight g v).1 = (leftPos g.1).map Fin.castSuccEmb := by
      ext t
      unfold leftPos snocRight
      refine Fin.lastCases (by simp [Fin.snoc_last]) (fun s => ?_) t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc,
        Finset.mem_map, Fin.castSuccEmb_apply]
      exact ⟨fun h => ⟨s, h, rfl⟩, by rintro ⟨s', hs', he⟩; exact Fin.castSucc_inj.mp he ▸ hs'⟩
    have hsign : koszulSignSet (liftPermLast σ)⁻¹ (leftPos (snocRight g v).1) (snocRight g v).2 =
        koszulSignSet σ⁻¹ (leftPos g.1) g.2 := by
      rw [liftPermLast_inv]
      have hc := koszulSignSet_congr (liftPermLast σ⁻¹) (S₁ := leftPos (snocRight g v).1)
        (S₂ := (leftPos g.1).map Fin.castSuccEmb) (snocRight g v).2 (by rw [Finset.card_map, g.2]) hlp
      rw [hc, koszulSignSet_liftPermLast]
    rw [hact, hsign] at hu
    calc unitSign L (koszulSignSet σ⁻¹ (leftPos g.1) g.2) * (θ v * u.1 (snocRight (permAct σ⁻¹ g) v))
        = θ v * (unitSign L (koszulSignSet σ⁻¹ (leftPos g.1) g.2) * u.1 (snocRight (permAct σ⁻¹ g) v)) := by ring
      _ = θ v * u.1 (snocRight g v) := by rw [hu]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
lemma contractSym_comm_diff {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : Matrix V E L) (θ : V → L) (hθφ : ∀ e : E, ∑ v : V, θ v * φ v e = 0)
    (r i : ℕ) (u : SymMod L E V (r + 1) (i + 1)) :
    contractSym L θ r i (diffSym L φ (r + 1) i u) = diffSym L φ r i (contractSym L θ r (i + 1) u) := by
  apply Subtype.ext; funext g
  change (∑ v : V, θ v *
      ∑ j : Fin (r + 1),
        match hg : (snocRight g v).1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v' =>
          ((-1 : L) ^ leftRank (leftPos (snocRight g v).1) j) *
            ∑ e : E, φ v' e * u.1 (updateLeft (snocRight g v) j (by rw [hg]; simp) e)) =
    ∑ j : Fin r,
      match hg : g.1 j with
      | Sum.inl _ => (0 : L)
      | Sum.inr v' =>
        ((-1 : L) ^ leftRank (leftPos g.1) j) *
          ∑ e : E, φ v' e * ∑ v : V, θ v * u.1 (snocRight (updateLeft g j (by rw [hg]; simp) e) v)
  have hsplit : ∀ v : V,
      (∑ j : Fin (r + 1),
        match hg : (snocRight g v).1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v' =>
          ((-1 : L) ^ leftRank (leftPos (snocRight g v).1) j) *
            ∑ e : E, φ v' e * u.1 (updateLeft (snocRight g v) j (by rw [hg]; simp) e)) =
      (∑ j : Fin r,
        match hg : g.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v' =>
          ((-1 : L) ^ leftRank (leftPos g.1) j) *
            ∑ e : E, φ v' e * u.1 (snocRight (updateLeft g j (by rw [hg]; simp) e) v)) +
      ((-1 : L) ^ i) * ∑ e : E, φ v e * u.1 (updateLeft (snocRight g v) (Fin.last r) (by simp [snocRight]) e) := by
    intro v
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hgj : (snocRight g v).1 j.castSucc = g.1 j := by simp [snocRight]
      split
      · rename_i e₀ hsn
        have hg : g.1 j = Sum.inl e₀ := by rw [← hgj, hsn]
        split
        · rfl
        · rename_i _ hg'; rw [hg] at hg'; cases hg'
      · rename_i v' hsn
        have hg : g.1 j = Sum.inr v' := by rw [← hgj, hsn]
        split
        · rename_i _ hg'; rw [hg] at hg'; cases hg'
        · rename_i v'' hg'; rw [hg] at hg'; injection hg' with hg'; subst hg'
          have hrk : leftRank (leftPos (snocRight g v).1) j.castSucc = leftRank (leftPos g.1) j := by
            dsimp [leftRank]
            refine Finset.card_bij (fun t _ => t.castSucc) ?_ (fun _ _ _ _ h => Fin.castSucc_inj.mp h) ?_ |>.symm
            · intro t ht
              rcases Finset.mem_filter.mp ht with ⟨htL, htj⟩
              refine Finset.mem_filter.mpr ⟨?_, Fin.castSucc_lt_castSucc_iff.mpr htj⟩
              unfold leftPos snocRight
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc]
              exact (Finset.mem_filter.mp htL).2
            · intro x hx
              rcases Finset.mem_filter.mp hx with ⟨hxL, hxj⟩
              refine Fin.lastCases (fun h _ => absurd h (not_lt_of_gt (Fin.castSucc_lt_last j)))
                (fun t ht htL => ⟨t, Finset.mem_filter.mpr ⟨?_, Fin.castSucc_lt_castSucc_iff.mp ht⟩, rfl⟩) x hxj hxL
              have htL' := (Finset.mem_filter.mp htL).2
              unfold leftPos
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              simpa [snocRight] using htL'
          rw [hrk]
          congr 1; refine Finset.sum_congr rfl fun e _ => ?_
          congr 1
          have heq : updateLeft (snocRight g v) j.castSucc (by rw [hsn]; simp) e =
              snocRight (updateLeft g j (by rw [hg]; simp) e) v := by
            apply Subtype.ext; funext t
            refine Fin.lastCases (by simp [updateLeft, snocRight, (Fin.castSucc_lt_last j).ne'])
              (fun s => by
                by_cases hsj : s = j
                · subst hsj; simp [updateLeft, snocRight]
                · simp [updateLeft, snocRight, hsj, fun h => hsj (Fin.castSucc_inj.mp h)]) t
          rw [heq]
    · have hlast : (snocRight g v).1 (Fin.last r) = Sum.inr v := by simp [snocRight]
      split
      · rename_i _ hl; rw [hlast] at hl; cases hl
      · rename_i v' hl; rw [hlast] at hl; injection hl with hv'; subst hv'
        have hrk : leftRank (leftPos (snocRight g v).1) (Fin.last r) = i := by
          dsimp [leftRank]
          have hfilt : (leftPos (snocRight g v).1).filter (· < Fin.last r) = leftPos (snocRight g v).1 := by
            ext t; simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro ht
            refine Fin.lastCases (fun h => ?_) (fun s _ => Fin.castSucc_lt_last s) t ht
            unfold leftPos snocRight at h
            simp [Fin.snoc_last] at h
          rw [hfilt, (snocRight g v).2]
        rw [hrk]
  simp_rw [hsplit]
  simp_rw [mul_add, Finset.sum_add_distrib]
  have hlast0 :
      (∑ v : V, θ v * (((-1 : L) ^ i) *
        ∑ e : E, φ v e * u.1 (updateLeft (snocRight g v) (Fin.last r) (by simp [snocRight]) e))) = 0 := by
    have hindep : ∀ (v₁ v₂ : V) (e : E),
        updateLeft (snocRight g v₁) (Fin.last r) (by simp [snocRight]) e =
        updateLeft (snocRight g v₂) (Fin.last r) (by simp [snocRight]) e := by
      intro v₁ v₂ e; apply Subtype.ext; funext t
      refine Fin.lastCases (by simp [updateLeft]) (fun s => by simp [updateLeft, snocRight, (Fin.castSucc_lt_last s).ne]) t
    by_cases hV : Nonempty V
    · obtain ⟨v₀⟩ := hV
      simp_rw [fun v e => hindep v v₀ e]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      calc ∑ v : V, θ v * ((-1 : L) ^ i * (φ v e * u.1 (updateLeft (snocRight g v₀) (Fin.last r) (by simp [snocRight]) e)))
          = (∑ v : V, θ v * φ v e) *
            ((-1 : L) ^ i * u.1 (updateLeft (snocRight g v₀) (Fin.last r) (by simp [snocRight]) e)) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
        _ = 0 := by rw [hθφ e, zero_mul]
    · rw [Finset.sum_eq_zero]; intro v; exact (hV ⟨v⟩).elim
  rw [hlast0, add_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · simp
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine Finset.sum_congr rfl fun v _ => by ring
lemma contractSym_natural {E₁ V₁ E₂ V₂ : Type}
    [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (FE : Matrix E₂ E₁ L) (FV : Matrix V₂ V₁ L) (θ₁ : V₁ → L) (θ₂ : V₂ → L)
    (hθ : ∀ v₁ : V₁, ∑ v₂ : V₂, θ₂ v₂ * FV v₂ v₁ = θ₁ v₁)
    (r i : ℕ) (u : SymMod L E₁ V₁ (r + 1) i) :
    contractSym L θ₂ r i (mapSym L FE FV (r + 1) i u) =
      mapSym L FE FV r i (contractSym L θ₁ r i u) := by
  apply Subtype.ext; funext g
  change (∑ v₂ : V₂, θ₂ v₂ *
      ∑ f : TIdx E₁ V₁ (r + 1) i, (∏ t : Fin (r + 1), pairWeight L FE FV ((snocRight g v₂).1 t) (f.1 t)) * u.1 f) =
    ∑ f : TIdx E₁ V₁ r i, (∏ t : Fin r, pairWeight L FE FV (g.1 t) (f.1 t)) * (∑ v₁ : V₁, θ₁ v₁ * u.1 (snocRight f v₁))
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.sum_subset (Finset.filter_subset (fun f : TIdx E₁ V₁ (r + 1) i => ¬ (f.1 (Fin.last r)).isLeft) Finset.univ)
        (fun f _ hf => by
          have hL : (f.1 (Fin.last r)).isLeft := by simpa using hf
          refine Finset.sum_eq_zero fun v₂ _ => ?_
          have hp0 : (∏ t : Fin (r + 1), pairWeight L FE FV ((snocRight g v₂).1 t) (f.1 t)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ (Fin.last r))
              (pairWeight_eq_zero_of_isLeft_ne L FE FV _ _ (by simp [snocRight, hL]))
          rw [hp0, zero_mul, mul_zero])]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_bij
    (fun f hf =>
      let hR : ¬ (f.1 (Fin.last r)).isLeft := (Finset.mem_filter.mp hf).2
      (⟨fun t => f.1 t.castSucc, by
        have hmap : leftPos f.1 = (leftPos (fun t => f.1 t.castSucc)).map Fin.castSuccEmb := by
          ext x
          refine Fin.lastCases (by simp [leftPos, hR]) (fun t => ?_) x
          simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply]
          exact ⟨fun h => ⟨t, h, rfl⟩, by rintro ⟨s, hs, hst⟩; exact Fin.castSucc_inj.mp hst ▸ hs⟩
        have hc := f.2; rw [hmap, Finset.card_map] at hc; exact hc⟩,
       match hm : f.1 (Fin.last r) with | Sum.inr v₁ => v₁ | Sum.inl _ => (hR (by simp [hm])).elim))
    (fun _ _ => Finset.mem_univ _)
    (fun f₁ hf₁ f₂ hf₂ heq => by
      have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      dsimp only at h2
      have hR₁ : ¬ (f₁.1 (Fin.last r)).isLeft := (Finset.mem_filter.mp hf₁).2
      have hR₂ : ¬ (f₂.1 (Fin.last r)).isLeft := (Finset.mem_filter.mp hf₂).2
      have hlast_eq : f₁.1 (Fin.last r) = f₂.1 (Fin.last r) := by
        split at h2
        · rename_i v₁ hm₁
          split at h2
          · rename_i v₂ hm₂; rw [hm₁, hm₂, h2]
          · rename_i _ hm₂; exact (hR₂ (by simp [hm₂])).elim
        · rename_i _ hm₁; exact (hR₁ (by simp [hm₁])).elim
      apply Subtype.ext; funext x
      refine Fin.lastCases hlast_eq (fun t => congrFun (congrArg Subtype.val h1) t) x)
    (fun p _ => ⟨snocRight p.1 p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [snocRight]⟩,
      Prod.ext (Subtype.ext (funext fun t => by simp [snocRight])) (by
        have hs : (snocRight p.1 p.2).1 (Fin.last r) = Sum.inr p.2 := by simp [snocRight]
        change (match hm : (snocRight p.1 p.2).1 (Fin.last r) with | Sum.inr v₁ => v₁ | Sum.inl _ => _) = p.2
        split
        · rename_i v₁ h'; rw [hs] at h'; injection h' with h'; exact h'.symm
        · rename_i _ h'; rw [hs] at h'; cases h')⟩)
    (fun f hf => by
      have hR : ¬ (f.1 (Fin.last r)).isLeft := (Finset.mem_filter.mp hf).2
      have hcard_cast : (leftPos (fun t : Fin r => f.1 t.castSucc)).card = i := by
        have hmap : leftPos f.1 = (leftPos (fun t => f.1 t.castSucc)).map Fin.castSuccEmb := by
          ext x
          refine Fin.lastCases (by simp [leftPos, hR]) (fun t => ?_) x
          simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply]
          exact ⟨fun h => ⟨t, h, rfl⟩, by rintro ⟨s, hs, hst⟩; exact Fin.castSucc_inj.mp hst ▸ hs⟩
        have hc := f.2; rw [hmap, Finset.card_map] at hc; exact hc
      dsimp only
      split
      · rename_i v₁ hm
        have hsnoc : snocRight (⟨fun t => f.1 t.castSucc, hcard_cast⟩ : TIdx E₁ V₁ r i) v₁ = f := by
          apply Subtype.ext; funext x
          refine Fin.lastCases (by simp [snocRight, hm]) (fun t => by simp [snocRight]) x
        rw [hsnoc]
        calc ∑ v₂ : V₂, θ₂ v₂ * ((∏ t : Fin (r + 1), pairWeight L FE FV ((snocRight g v₂).1 t) (f.1 t)) * u.1 f)
            = (∏ t : Fin r, pairWeight L FE FV (g.1 t) (f.1 t.castSucc)) *
              ((∑ v₂ : V₂, θ₂ v₂ * FV v₂ v₁) * u.1 f) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v₂ _ => ?_
              rw [Fin.prod_univ_castSucc]
              have hlast : pairWeight L FE FV ((snocRight g v₂).1 (Fin.last r)) (f.1 (Fin.last r)) = FV v₂ v₁ := by
                simp [snocRight, hm, pairWeight]
              have hcast : (∏ t : Fin r, pairWeight L FE FV ((snocRight g v₂).1 t.castSucc) (f.1 t.castSucc)) =
                  ∏ t : Fin r, pairWeight L FE FV (g.1 t) (f.1 t.castSucc) :=
                Finset.prod_congr rfl fun t _ => by simp [snocRight]
              rw [hlast, hcast]; ring
          _ = _ := by rw [hθ v₁]
      · rename_i _ hm; exact (hR (by simp [hm])).elim)
end ContractionAndSplitModel
section LocalQisAndHomotopyTransfer
def IsQisTrip {A : Type*} [CommRing A]
    {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
    [AddCommGroup C₀] [Module A C₀] [AddCommGroup C₁] [Module A C₁] [AddCommGroup C₂] [Module A C₂]
    [AddCommGroup D₀] [Module A D₀] [AddCommGroup D₁] [Module A D₁] [AddCommGroup D₂] [Module A D₂]
    (dC₀ : C₀ →ₗ[A] C₁) (dC₁ : C₁ →ₗ[A] C₂)
    (dD₀ : D₀ →ₗ[A] D₁) (dD₁ : D₁ →ₗ[A] D₂) (f₁ : C₁ →ₗ[A] D₁) : Prop :=
  (∀ y : D₁, dD₁ y = 0 → ∃ (x : C₁) (w : D₀), dC₁ x = 0 ∧ f₁ x + dD₀ w = y) ∧
  (∀ (x : C₁) (w : D₀), dC₁ x = 0 → f₁ x = dD₀ w → ∃ v : C₀, dC₀ v = x)
structure SplitModelData (L : Type*) [CommRing L] [Algebra ℂ L]
    (E V E' V' : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
    (φ : Matrix V E L) where
  pE : Matrix E' E L
  iE : Matrix E E' L
  pV : Matrix V' V L
  iV : Matrix V V' L
  H : Matrix E V L
  hp : pV * φ = 0
  hi : φ * iE = 0
  hpiE : pE * iE = 1
  hpiV : pV * iV = 1
  hHE : H * φ + iE * pE = 1
  hHV : φ * H + iV * pV = 1
namespace SplitModelData
variable {L : Type*} [CommRing L] [Algebra ℂ L]
  {E V E' V' : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
  [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
  {φ : Matrix V E L} (S : SplitModelData L E V E' V' φ)
lemma hQcomm : φ * (S.iE * S.pE) = (S.iV * S.pV) * φ := by
  rw [← Matrix.mul_assoc, S.hi, Matrix.zero_mul, Matrix.mul_assoc, S.hp, Matrix.mul_zero]
lemma diffSym_zero (r i : ℕ) : diffSym L (0 : Matrix V' E' L) r i = 0 := by
  apply LinearMap.ext; intro u; apply Subtype.ext; funext f
  change (∑ j : Fin r,
      match hg : f.1 j with
      | Sum.inl _ => (0 : L)
      | Sum.inr v =>
        ((-1 : L) ^ leftRank (leftPos f.1) j) *
          ∑ e : E', (0 : Matrix V' E' L) v e * u.1 (updateLeft f j (by rw [hg]; simp) e)) = 0
  refine Finset.sum_eq_zero fun j _ => ?_
  split
  · rfl
  · simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]
lemma mapP_comm_diff (r i : ℕ) (u : SymMod L E V r (i + 1)) :
    mapSym L S.pE S.pV r i (diffSym L φ r i u) = 0 := by
  have h := mapSym_comm_diff L φ (0 : Matrix V' E' L) S.pE S.pV (by simp [S.hp]) r i u
  rw [diffSym_zero (L := L) (E' := E') (V' := V') r i] at h
  exact h.symm
lemma mapI_comm_diff (r i : ℕ) (u : SymMod L E' V' r (i + 1)) :
    diffSym L φ r i (mapSym L S.iE S.iV r (i + 1) u) = 0 := by
  have h := mapSym_comm_diff L (0 : Matrix V' E' L) φ S.iE S.iV (by simp [S.hi]) r i u
  rw [diffSym_zero (L := L) (E' := E') (V' := V') r i, LinearMap.zero_apply, map_zero] at h
  exact h
lemma mapP_comp_mapI (r i : ℕ) (u : SymMod L E' V' r i) :
    mapSym L S.pE S.pV r i (mapSym L S.iE S.iV r i u) = u := by
  rw [mapSym_comp, S.hpiE, S.hpiV, mapSym_id]
lemma homotopy_eq (r i : ℕ) (u : SymMod L E V r i) :
    diffSym L φ r i (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H r i u) +
      (match i, u with
       | 0, _ => 0
       | i' + 1, u => homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H r i' (diffSym L φ r i' u)) =
    u - mapSym L S.iE S.iV r i (mapSym L S.pE S.pV r i u) := by
  rw [mapSym_comp]
  exact homotopySym_eq L φ (S.iE * S.pE) (S.iV * S.pV) S.H S.hQcomm S.hHE S.hHV r i u
end SplitModelData
end LocalQisAndHomotopyTransfer

section SymDualAndEval
variable (L : Type*) [CommRing L] [Algebra ℂ L]
def dotT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (u v : TMod L E V r i) : L :=
  ∑ f : TIdx E V r i, u f * v f
lemma dotT_comm {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (u v : TMod L E V r i) :
    dotT L u v = dotT L v u :=
  Finset.sum_congr rfl fun f _ => mul_comm _ _
lemma dotT_single_right {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (u : TMod L E V r i) (f : TIdx E V r i) :
    dotT L u (Pi.single f 1) = u f := by
  dsimp [dotT]
  rw [Finset.sum_eq_single f]
  · simp
  · intro g _ hne; simp [Pi.single_eq_of_ne hne]
  · intro h; exact absurd (Finset.mem_univ f) h
lemma eq_of_dotT_eq {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} {u₁ u₂ : TMod L E V r i} (h : ∀ v, dotT L u₁ v = dotT L u₂ v) :
    u₁ = u₂ := by
  funext f
  have hf := h (Pi.single f 1)
  simpa [dotT_single_right] using hf
lemma koszulSignSet_inv_permAct {E V : Type} {r i : ℕ}
    (σ : Equiv.Perm (Fin r)) (f : TIdx E V r i) :
    koszulSignSet σ⁻¹ (leftPos (permAct σ f).1) (permAct σ f).2 =
      koszulSignSet σ (leftPos f.1) f.2 := by
  have h1 := koszulSignSet_mul σ⁻¹ σ (leftPos f.1) f.2
  rw [inv_mul_cancel, koszulSignSet_one] at h1
  have hcongr := koszulSignSet_congr σ⁻¹
    (S₁ := (leftPos f.1).map σ.toEmbedding) (S₂ := leftPos (permAct σ f).1)
    (by rw [Finset.card_map, f.2]) (permAct σ f).2 (leftPos_permAct σ f).symm
  rw [hcongr] at h1
  have hsq : koszulSignSet σ (leftPos f.1) f.2 * koszulSignSet σ (leftPos f.1) f.2 = 1 := by
    rcases Int.units_eq_one_or (koszulSignSet σ (leftPos f.1) f.2) with h | h <;> simp [h]
  calc koszulSignSet σ⁻¹ (leftPos (permAct σ f).1) (permAct σ f).2
      = koszulSignSet σ⁻¹ (leftPos (permAct σ f).1) (permAct σ f).2 *
          (koszulSignSet σ (leftPos f.1) f.2 * koszulSignSet σ (leftPos f.1) f.2) := by
          rw [hsq, mul_one]
    _ = (koszulSignSet σ⁻¹ (leftPos (permAct σ f).1) (permAct σ f).2 *
          koszulSignSet σ (leftPos f.1) f.2) * koszulSignSet σ (leftPos f.1) f.2 := by
          rw [mul_assoc]
    _ = 1 * koszulSignSet σ (leftPos f.1) f.2 := by rw [← h1]
    _ = koszulSignSet σ (leftPos f.1) f.2 := one_mul _
lemma dotT_permT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (σ : Equiv.Perm (Fin r)) (u v : TMod L E V r i) :
    dotT L (permT L σ u) v = dotT L u (permT L σ⁻¹ v) := by
  dsimp [dotT, permT]
  let e : TIdx E V r i ≃ TIdx E V r i :=
    { toFun := permAct σ⁻¹
      invFun := permAct σ
      left_inv := fun f => by rw [← permAct_mul, mul_inv_cancel, permAct_one]
      right_inv := fun f => by rw [← permAct_mul, inv_mul_cancel, permAct_one] }
  rw [← Equiv.sum_comp e.symm]
  refine Finset.sum_congr rfl fun f _ => ?_
  change unitSign L (koszulSignSet σ⁻¹ (leftPos (permAct σ f).1) (permAct σ f).2) *
      u (permAct σ⁻¹ (permAct σ f)) * v (permAct σ f) =
      u f * (unitSign L (koszulSignSet σ⁻¹⁻¹ (leftPos f.1) f.2) * v (permAct σ⁻¹⁻¹ f))
  rw [← permAct_mul, inv_mul_cancel, permAct_one, inv_inv, koszulSignSet_inv_permAct]
  ring
def diffTDual {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) :
    TMod L E V r i →ₗ[L] TMod L E V r (i + 1) where
  toFun w f :=
    ∑ j : Fin r,
      match hf : f.1 j with
      | Sum.inr _ => 0
      | Sum.inl e =>
        ((-1 : L) ^ leftRank (leftPos f.1) j) *
          ∑ v : V, φ v e * w (updateRight f j (by rw [hf]; simp) v)
  map_add' _ _ := by
    funext f; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · simp
    · simp [mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    funext f; simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split
    · exact (mul_zero c).symm
    · rw [← mul_assoc, mul_comm c, mul_assoc]
      refine congrArg _ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
lemma dotT_diffTDual {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) (u : TMod L E V r (i + 1)) (w : TMod L E V r i) :
    dotT L (diffT L φ r i u) w = dotT L u (diffTDual L φ r i w) := by
  change (∑ g : TIdx E V r i, (∑ j : Fin r, match hg : g.1 j with
      | Sum.inl _ => (0 : L)
      | Sum.inr v => ((-1 : L) ^ leftRank (leftPos g.1) j) *
          ∑ e : E, φ v e * u (updateLeft g j (by rw [hg]; simp) e)) * w g) =
    ∑ f : TIdx E V r (i + 1), u f * (∑ j : Fin r, match hf : f.1 j with
      | Sum.inr _ => (0 : L)
      | Sum.inl e => ((-1 : L) ^ leftRank (leftPos f.1) j) *
          ∑ v : V, φ v e * w (updateRight f j (by rw [hf]; simp) v))
  have hLout : ∀ g : TIdx E V r i,
      (∑ j : Fin r, match hg : g.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v => ((-1 : L) ^ leftRank (leftPos g.1) j) *
            ∑ e : E, φ v e * u (updateLeft g j (by rw [hg]; simp) e)) * w g =
      ∑ j : Fin r, (match hg : g.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v => ((-1 : L) ^ leftRank (leftPos g.1) j) *
            ∑ e : E, φ v e * u (updateLeft g j (by rw [hg]; simp) e)) * w g :=
    fun g => Finset.sum_mul _ _ _
  have hRout : ∀ f : TIdx E V r (i + 1),
      u f * (∑ j : Fin r, match hf : f.1 j with
        | Sum.inr _ => (0 : L)
        | Sum.inl e => ((-1 : L) ^ leftRank (leftPos f.1) j) *
            ∑ v : V, φ v e * w (updateRight f j (by rw [hf]; simp) v)) =
      ∑ j : Fin r, u f * (match hf : f.1 j with
        | Sum.inr _ => (0 : L)
        | Sum.inl e => ((-1 : L) ^ leftRank (leftPos f.1) j) *
            ∑ v : V, φ v e * w (updateRight f j (by rw [hf]; simp) v)) :=
    fun f => Finset.mul_sum _ _ _
  simp_rw [hLout, hRout]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hLHS :
      (∑ g : TIdx E V r i,
        (match hg : g.1 j with
          | Sum.inl _ => (0 : L)
          | Sum.inr v => ((-1 : L) ^ leftRank (leftPos g.1) j) *
              ∑ e : E, φ v e * u (updateLeft g j (by rw [hg]; simp) e)) * w g) =
      ∑ p ∈ (Finset.univ : Finset (TIdx E V r i × E)).filter (fun p => ¬ (p.1.1 j).isLeft),
        match hp : p.1.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v => ((-1 : L) ^ leftRank (leftPos p.1.1) j) *
            φ v p.2 * u (updateLeft p.1 j (by rw [hp]; simp) p.2) * w p.1 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    split
    · rename_i e hg; simp [hg]
    · rename_i v hg
      rw [mul_comm _ (w g), ← mul_assoc, mul_comm (w g), mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [if_pos (by simp [hg])]
      split
      · rename_i _ h'; rw [hg] at h'; cases h'
      · rename_i v' h'; rw [hg] at h'; injection h' with h'; subst h'; ring
  have hRHS :
      (∑ f : TIdx E V r (i + 1),
        u f * match hf : f.1 j with
          | Sum.inr _ => (0 : L)
          | Sum.inl e => ((-1 : L) ^ leftRank (leftPos f.1) j) *
              ∑ v : V, φ v e * w (updateRight f j (by rw [hf]; simp) v)) =
      ∑ q ∈ (Finset.univ : Finset (TIdx E V r (i + 1) × V)).filter (fun q => (q.1.1 j).isLeft),
        match hq : q.1.1 j with
        | Sum.inr _ => (0 : L)
        | Sum.inl e => ((-1 : L) ^ leftRank (leftPos q.1.1) j) *
            φ q.2 e * u q.1 * w (updateRight q.1 j (by rw [hq]; simp) q.2) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    split
    · rename_i v hf; simp [hf]
    · rename_i e hf
      rw [← mul_assoc, mul_comm (u f), mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [if_pos (by simp [hf])]
      split
      · rename_i _ h'; rw [hf] at h'; cases h'
      · rename_i e' h'; rw [hf] at h'; injection h' with h'; subst h'; ring
  rw [hLHS, hRHS]
  refine Finset.sum_bij
    (fun p hp =>
      let hR : ¬ (p.1.1 j).isLeft := (Finset.mem_filter.mp hp).2
      (updateLeft p.1 j hR p.2,
        match hp' : p.1.1 j with
        | Sum.inr v => v
        | Sum.inl _ => (hR (by rw [hp']; simp)).elim))
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [updateLeft]⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have hR₁ : ¬ (p₁.1.1 j).isLeft := (Finset.mem_filter.mp hp₁).2
      have hR₂ : ¬ (p₂.1.1 j).isLeft := (Finset.mem_filter.mp hp₂).2
      have h1 : updateLeft p₁.1 j hR₁ p₁.2 = updateLeft p₂.1 j hR₂ p₂.2 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      have he : p₁.2 = p₂.2 := by
        have hj := congrFun (congrArg Subtype.val h1) j
        simp only [updateLeft, Function.update_self, Sum.inl.injEq] at hj; exact hj
      apply Prod.ext _ he; apply Subtype.ext; funext t
      by_cases htj : t = j
      · subst htj
        cases hp₁' : p₁.1.1 t with
        | inl _ => exact (hR₁ (by rw [hp₁']; simp)).elim
        | inr v₁ =>
          cases hp₂' : p₂.1.1 t with
          | inl _ => exact (hR₂ (by rw [hp₂']; simp)).elim
          | inr v₂ =>
            have hl : (match hp' : p₁.1.1 t with | Sum.inr v => v | Sum.inl _ => (hR₁ (by rw [hp']; simp)).elim) = v₁ := by
              split
              · rename_i v h'; rw [hp₁'] at h'; injection h' with h'; exact h'.symm
              · rename_i _ h'; rw [hp₁'] at h'; cases h'
            have hr : (match hp' : p₂.1.1 t with | Sum.inr v => v | Sum.inl _ => (hR₂ (by rw [hp']; simp)).elim) = v₂ := by
              split
              · rename_i v h'; rw [hp₂'] at h'; injection h' with h'; exact h'.symm
              · rename_i _ h'; rw [hp₂'] at h'; cases h'
            rw [hl.symm.trans (h2.trans hr)]
      · have ht := congrFun (congrArg Subtype.val h1) t
        simp only [updateLeft, Function.update_of_ne htj] at ht; exact ht)
    (fun q hq => by
      have hL : (q.1.1 j).isLeft := (Finset.mem_filter.mp hq).2
      cases hqj : q.1.1 j with
      | inr _ => exact (by simp [hqj] at hL)
      | inl e₁ =>
        let g₀ : TIdx E V r i := updateRight q.1 j hL q.2
        have hg₀j : g₀.1 j = Sum.inr q.2 := by simp [g₀, updateRight]
        refine ⟨(g₀, e₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hg₀j]⟩, ?_⟩
        apply Prod.ext
        · apply Subtype.ext; funext t
          by_cases htj : t = j
          · subst htj; simp [updateLeft, hqj]
          · simp [updateLeft, g₀, updateRight, htj]
        · split
          · rename_i v h'; rw [hg₀j] at h'; injection h' with h'; exact h'.symm
          · rename_i _ h'; rw [hg₀j] at h'; cases h')
    (fun p hp => by
      have hR : ¬ (p.1.1 j).isLeft := (Finset.mem_filter.mp hp).2
      dsimp only
      split
      · rename_i _ hm; exact (hR (by rw [hm]; simp)).elim
      · rename_i v hm
        have hupdj : (updateLeft p.1 j hR p.2).1 j = Sum.inl p.2 := by simp [updateLeft]
        split
        · rename_i _ h'; rw [hupdj] at h'; cases h'
        · rename_i e' h'
          rw [hupdj] at h'; injection h' with h'; subst h'
          have hval : (match hp' : p.1.1 j with | Sum.inr v' => v' | Sum.inl _ => (hR (by rw [hp']; simp)).elim) = v := by
            split
            · rename_i v' h'; rw [hm] at h'; injection h' with h'; exact h'.symm
            · rename_i _ h'; rw [hm] at h'; cases h'
          have hback : updateRight (updateLeft p.1 j hR p.2) j (by simp [updateLeft]) v = p.1 := by
            apply Subtype.ext; funext t
            by_cases htj : t = j
            · subst htj; simp [updateRight, hm]
            · simp [updateRight, updateLeft, htj]
          have hrk : leftRank (leftPos (updateLeft p.1 j hR p.2).1) j = leftRank (leftPos p.1.1) j := by
            rw [leftPos_updateLeft]
            dsimp [leftRank]
            refine congrArg Finset.card ?_
            ext t; simp only [Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun he => lt_irrefl j (he ▸ h2)), h2⟩,
                   fun ⟨hs, hlt⟩ => ⟨Or.inr hs, hlt⟩⟩
          rw [hval, hback, hrk])
lemma diffTDual_permT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) (σ : Equiv.Perm (Fin r)) (w : TMod L E V r i) :
    diffTDual L φ r i (permT L σ w) = permT L σ (diffTDual L φ r i w) := by
  apply eq_of_dotT_eq L; intro u
  rw [dotT_comm, ← dotT_diffTDual, dotT_comm, dotT_permT, dotT_comm, ← diffT_permT,
      dotT_diffTDual, dotT_comm, ← dotT_permT]
def diffSymDual {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) :
    SymMod L E V r i →ₗ[L] SymMod L E V r (i + 1) where
  toFun w := ⟨diffTDual L φ r i w.1, fun σ => by rw [← diffTDual_permT, w.2 σ]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
def initRight {E V : Type} {r i : ℕ} (g : TIdx E V (r + 1) i)
    (hlast : ¬ (g.1 (Fin.last r)).isLeft) : TIdx E V r i :=
  ⟨fun t => g.1 t.castSucc, by
    have hmap : leftPos g.1 = (leftPos (fun t : Fin r => g.1 t.castSucc)).map Fin.castSuccEmb := by
      ext j
      refine Fin.lastCases ?_ (fun t => ?_) j
      · simp [leftPos, hlast]
      · simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        exact ⟨fun h => ⟨t, h, rfl⟩, by rintro ⟨s, hs, hst⟩; exact Fin.castSucc_inj.mp hst ▸ hs⟩
    have hc := g.2
    rw [hmap, Finset.card_map] at hc
    exact hc⟩
end SymDualAndEval

section ChartAndGradedOps
abbrev EIdx (a b : ℕ) := Fin (b * a + b - 1)
abbrev VIdx (a b : ℕ) := Fin (b * a + 1)
end ChartAndGradedOps

section PairingCore
variable (L : Type*) [CommRing L]
def Bcoeff {E V : Type} [DecidableEq E] [DecidableEq V] (θ : V → L) :
    (E ⊕ V) → (E ⊕ V) → (E ⊕ V) → L
  | Sum.inl e, Sum.inr v, Sum.inl e' => if e' = e then θ v else 0
  | Sum.inr v, Sum.inl e, Sum.inl e' => if e' = e then -θ v else 0
  | Sum.inr v₁, Sum.inr v₂, Sum.inr v' =>
      (if v' = v₁ then θ v₂ else 0) - (if v' = v₂ then θ v₁ else 0)
  | _, _, _ => 0
lemma Bcoeff_contract_sum {E V : Type} [Fintype V] [DecidableEq E] [DecidableEq V]
    (θ : V → L) (x y : E ⊕ V) :
    ∑ v₀ : V, θ v₀ * Bcoeff L θ x y (Sum.inr v₀) = 0 := by
  cases x with
  | inl e =>
    cases y with
    | inl e' => simp [Bcoeff]
    | inr v => simp [Bcoeff]
  | inr v₁ =>
    cases y with
    | inl e => simp [Bcoeff]
    | inr v₂ =>
      simp only [Bcoeff, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
def matEntry {E₁ V₁ E₂ V₂ : Type} (fE : Matrix E₂ E₁ L) (fV : Matrix V₂ V₁ L) :
    (E₂ ⊕ V₂) → (E₁ ⊕ V₁) → L
  | Sum.inl e₂, Sum.inl e₁ => fE e₂ e₁
  | Sum.inr v₂, Sum.inr v₁ => fV v₂ v₁
  | _, _ => 0
lemma Bcoeff_natural {E₁ V₁ E₂ V₂ : Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (fE : Matrix E₂ E₁ L) (fV : Matrix V₂ V₁ L) (θ₁ : V₁ → L) (θ₂ : V₂ → L)
    (hθ : ∀ v₁ : V₁, ∑ v₂ : V₂, θ₂ v₂ * fV v₂ v₁ = θ₁ v₁)
    (x y : E₁ ⊕ V₁) (z' : E₂ ⊕ V₂) :
    ∑ z : E₁ ⊕ V₁, matEntry L fE fV z' z * Bcoeff L θ₁ x y z =
      ∑ x' : E₂ ⊕ V₂, ∑ y' : E₂ ⊕ V₂,
        matEntry L fE fV x' x * matEntry L fE fV y' y * Bcoeff L θ₂ x' y' z' := by
  cases x with
  | inl e₁ =>
    cases y with
    | inl e₂ =>
      simp only [Bcoeff, mul_zero, Finset.sum_const_zero]
      symm
      refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
      cases x' <;> cases y' <;> simp [matEntry]
    | inr v =>
      cases z' with
      | inl e' =>
        conv_lhs =>
          rw [Fintype.sum_sum_type]
          simp only [matEntry, Bcoeff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, Finset.sum_const_zero, add_zero]
        conv_rhs => rw [Fintype.sum_sum_type]
        have h0 : (∑ v₁' : V₂, ∑ y' : E₂ ⊕ V₂,
            matEntry L fE fV (Sum.inr v₁') (Sum.inl e₁) * matEntry L fE fV y' (Sum.inr v) *
              Bcoeff L θ₂ (Sum.inr v₁') y' (Sum.inl e')) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [matEntry]
        rw [h0, add_zero]
        have h1 : ∀ e₁' : E₂,
            (∑ y' : E₂ ⊕ V₂, matEntry L fE fV (Sum.inl e₁') (Sum.inl e₁) * matEntry L fE fV y' (Sum.inr v) *
              Bcoeff L θ₂ (Sum.inl e₁') y' (Sum.inl e')) =
            if e' = e₁' then fE e₁' e₁ * θ₁ v else 0 := by
          intro e₁'
          rw [Fintype.sum_sum_type]
          simp only [matEntry, Bcoeff, mul_zero, Finset.sum_const_zero, zero_add]
          split_ifs with he
          · subst he
            calc ∑ v₂ : V₂, fE e' e₁ * fV v₂ v * θ₂ v₂
                = fE e' e₁ * ∑ v₂ : V₂, θ₂ v₂ * fV v₂ v := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v₂ _ => by ring
              _ = fE e' e₁ * θ₁ v := by rw [hθ v]
          · simp
        rw [Finset.sum_congr rfl fun e₁' _ => h1 e₁', Finset.sum_eq_single e']
        · simp
        · intro _ _ hne; exact if_neg hne.symm
        · intro h; exact absurd (Finset.mem_univ _) h
      | inr v' =>
        rw [Fintype.sum_sum_type]
        simp only [matEntry, Bcoeff, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
        symm
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
        cases x' <;> cases y' <;> simp
  | inr v =>
    cases y with
    | inl e₂ =>
      cases z' with
      | inl e' =>
        conv_lhs =>
          rw [Fintype.sum_sum_type]
          simp only [matEntry, Bcoeff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, Finset.sum_const_zero, add_zero]
        conv_rhs => rw [Fintype.sum_sum_type]
        have h0 : (∑ e₁' : E₂, ∑ y' : E₂ ⊕ V₂,
            matEntry L fE fV (Sum.inl e₁') (Sum.inr v) * matEntry L fE fV y' (Sum.inl e₂) *
              Bcoeff L θ₂ (Sum.inl e₁') y' (Sum.inl e')) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [matEntry]
        rw [h0, zero_add]
        have h1 : ∀ v₁' : V₂,
            (∑ y' : E₂ ⊕ V₂, matEntry L fE fV (Sum.inr v₁') (Sum.inr v) * matEntry L fE fV y' (Sum.inl e₂) *
              Bcoeff L θ₂ (Sum.inr v₁') y' (Sum.inl e')) =
            -(θ₂ v₁' * fV v₁' v) * fE e' e₂ := by
          intro v₁'
          rw [Fintype.sum_sum_type]
          simp only [matEntry, Bcoeff, mul_zero, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single e']
          · rw [if_pos rfl]; ring
          · intro _ _ hne; rw [if_neg hne.symm, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun v₁' _ => h1 v₁', ← Finset.sum_mul, Finset.sum_neg_distrib, hθ v]
        ring
      | inr v' =>
        rw [Fintype.sum_sum_type]
        simp only [matEntry, Bcoeff, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
        symm
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
        cases x' <;> cases y' <;> simp
    | inr v₂ =>
      cases z' with
      | inl e' =>
        rw [Fintype.sum_sum_type]
        simp only [matEntry, Bcoeff, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
        symm
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
        cases x' <;> cases y' <;> simp
      | inr v' =>
        conv_lhs =>
          rw [Fintype.sum_sum_type]
          simp only [matEntry, Bcoeff, Finset.sum_const_zero, zero_add,
            mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
        conv_rhs => rw [Fintype.sum_sum_type]
        have h0 : (∑ e₁' : E₂, ∑ y' : E₂ ⊕ V₂,
            matEntry L fE fV (Sum.inl e₁') (Sum.inr v) * matEntry L fE fV y' (Sum.inr v₂) *
              Bcoeff L θ₂ (Sum.inl e₁') y' (Sum.inr v')) = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [matEntry]
        rw [h0, zero_add]
        have h1 : ∀ v₁' : V₂,
            (∑ y' : E₂ ⊕ V₂, matEntry L fE fV (Sum.inr v₁') (Sum.inr v) * matEntry L fE fV y' (Sum.inr v₂) *
              Bcoeff L θ₂ (Sum.inr v₁') y' (Sum.inr v')) =
            (if v' = v₁' then fV v₁' v * θ₁ v₂ else 0) - fV v₁' v * (fV v' v₂ * θ₂ v₁') := by
          intro v₁'
          rw [Fintype.sum_sum_type]
          simp only [matEntry, Bcoeff, mul_zero, Finset.sum_const_zero, zero_add,
            mul_sub, Finset.sum_sub_distrib]
          congr 1
          · split_ifs with hv
            · subst hv
              calc ∑ v₂' : V₂, fV v' v * fV v₂' v₂ * θ₂ v₂'
                  = fV v' v * ∑ v₂' : V₂, θ₂ v₂' * fV v₂' v₂ := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v₂' _ => by ring
                _ = fV v' v * θ₁ v₂ := by rw [hθ v₂]
            · simp
          · rw [Finset.sum_eq_single v']
            · rw [if_pos rfl]; ring
            · intro _ _ hne; rw [if_neg hne.symm, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun v₁' _ => h1 v₁', Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single v']
          · rw [if_pos rfl]
          · intro _ _ hne; exact if_neg hne.symm
          · intro h; exact absurd (Finset.mem_univ _) h
        · calc fV v' v₂ * θ₁ v
              = fV v' v₂ * ∑ v₁' : V₂, θ₂ v₁' * fV v₁' v := by rw [hθ v]
            _ = ∑ v₁' : V₂, fV v₁' v * (fV v' v₂ * θ₂ v₁') := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v₁' _ => by ring
def interleaveCount {E V : Type} {r : ℕ} (f g : Fin r → E ⊕ V) : ℕ :=
  (Finset.univ.filter fun p : Fin r × Fin r => p.2 < p.1 ∧ (f p.1).isLeft ∧ (g p.2).isLeft).card
def interleaveSign {E V : Type} {r : ℕ} (f g : Fin r → E ⊕ V) : L :=
  (-1 : L) ^ interleaveCount f g
def pairT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r j i : ℕ) (u : TMod L E V r j) (v : TMod L E V r i) :
    TMod L E V r (i + j) :=
  fun h =>
    ∑ f : TIdx E V r j, ∑ g : TIdx E V r i,
      interleaveSign L f.1 g.1 *
        (∏ t : Fin r, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t)) * u f * v g
lemma Bcoeff_left_iff {E V : Type} [DecidableEq E] [DecidableEq V] (θ : V → L)
    (x y z : E ⊕ V) (h : Bcoeff L θ x y z ≠ 0) :
    (z.isLeft ↔ x.isLeft ∨ y.isLeft) ∧ ¬(x.isLeft ∧ y.isLeft) := by
  cases x <;> cases y <;> cases z <;> simp [Bcoeff] at h ⊢
lemma prod_Bcoeff_ne_zero_leftPos {E V : Type} [DecidableEq E] [DecidableEq V] {r : ℕ}
    (θ : V → L) (f g h : Fin r → E ⊕ V)
    (hne : (∏ t : Fin r, Bcoeff L θ (f t) (g t) (h t)) ≠ 0) :
    leftPos h = leftPos f ∪ leftPos g ∧ Disjoint (leftPos f) (leftPos g) := by
  have hall : ∀ t : Fin r, Bcoeff L θ (f t) (g t) (h t) ≠ 0 := by
    intro t ht; exact hne (Finset.prod_eq_zero (Finset.mem_univ t) ht)
  constructor
  · ext t; simp only [leftPos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (Bcoeff_left_iff L θ (f t) (g t) (h t) (hall t)).1
  · rw [Finset.disjoint_left]
    intro t htf htg
    simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and] at htf htg
    exact (Bcoeff_left_iff L θ (f t) (g t) (h t) (hall t)).2 ⟨htf, htg⟩
private lemma inv_parity_disjoint_union {r : ℕ} (σ : Equiv.Perm (Fin r))
    (S T : Finset (Fin r)) (hdisj : Disjoint S T) :
    ((-1 : ℤ) ^ (Finset.univ.filter fun p : Fin r × Fin r =>
        p.1 < p.2 ∧ p.1 ∈ S ∪ T ∧ p.2 ∈ S ∪ T ∧ σ p.2 < σ p.1).card) =
    ((-1 : ℤ) ^ (Finset.univ.filter fun p : Fin r × Fin r =>
        p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S ∧ σ p.2 < σ p.1).card) *
    ((-1 : ℤ) ^ (Finset.univ.filter fun p : Fin r × Fin r =>
        p.1 < p.2 ∧ p.1 ∈ T ∧ p.2 ∈ T ∧ σ p.2 < σ p.1).card) *
    ((-1 : ℤ) ^ (Finset.univ.filter fun p : Fin r × Fin r =>
        p.2 < p.1 ∧ p.1 ∈ S ∧ p.2 ∈ T).card) *
    ((-1 : ℤ) ^ (Finset.univ.filter fun p : Fin r × Fin r =>
        σ p.2 < σ p.1 ∧ p.1 ∈ S ∧ p.2 ∈ T).card) := by
  let invAll := Finset.univ.filter fun p : Fin r × Fin r =>
    p.1 < p.2 ∧ p.1 ∈ S ∪ T ∧ p.2 ∈ S ∪ T ∧ σ p.2 < σ p.1
  let invSS := Finset.univ.filter fun p : Fin r × Fin r =>
    p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S ∧ σ p.2 < σ p.1
  let invTT := Finset.univ.filter fun p : Fin r × Fin r =>
    p.1 < p.2 ∧ p.1 ∈ T ∧ p.2 ∈ T ∧ σ p.2 < σ p.1
  let invST := Finset.univ.filter fun p : Fin r × Fin r =>
    p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ T ∧ σ p.2 < σ p.1
  let invTS := Finset.univ.filter fun p : Fin r × Fin r =>
    p.1 < p.2 ∧ p.1 ∈ T ∧ p.2 ∈ S ∧ σ p.2 < σ p.1
  have hpart : invAll = invSS ∪ invTT ∪ invST ∪ invTS := by
    ext ⟨a, b⟩
    simp only [invAll, invSS, invTT, invST, invTS, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    tauto
  have hd_ST_mem : ∀ x, x ∈ S → x ∈ T → False := fun x hxS hxT =>
    Finset.disjoint_left.mp hdisj hxS hxT
  have hcardAll : invAll.card = invSS.card + invTT.card + invST.card + invTS.card := by
    rw [hpart, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
    · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [invSS, invTT, Finset.mem_filter] at h1 h2
      exact hd_ST_mem a h1.2.2.1 h2.2.2.1
    · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [invSS, invTT, invST, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1
      · exact hd_ST_mem b h1.2.2.2.1 h2.2.2.2.1
      · exact hd_ST_mem a h2.2.2.1 h1.2.2.1
    · rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [invSS, invTT, invST, invTS, Finset.mem_union, Finset.mem_filter] at h1 h2
      rcases h1 with (h1 | h1) | h1
      · exact hd_ST_mem a h1.2.2.1 h2.2.2.1
      · exact hd_ST_mem b h2.2.2.2.1 h1.2.2.2.1
      · exact hd_ST_mem a h1.2.2.1 h2.2.2.1
  let A := Finset.univ.filter fun p : Fin r × Fin r => p.2 < p.1 ∧ p.1 ∈ S ∧ p.2 ∈ T
  let B := Finset.univ.filter fun p : Fin r × Fin r => σ p.2 < σ p.1 ∧ p.1 ∈ S ∧ p.2 ∈ T
  let AB := Finset.univ.filter fun p : Fin r × Fin r => p.2 < p.1 ∧ σ p.2 < σ p.1 ∧ p.1 ∈ S ∧ p.2 ∈ T
  have hcardA : A.card = invTS.card + AB.card := by
    let A1 := Finset.univ.filter fun p : Fin r × Fin r => p.2 < p.1 ∧ σ p.1 < σ p.2 ∧ p.1 ∈ S ∧ p.2 ∈ T
    have hAu : A = A1 ∪ AB := by
      ext ⟨a, b⟩
      simp only [A, A1, AB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hba, haS, hbT⟩
        have hne : σ a ≠ σ b := fun h => hd_ST_mem a haS (σ.injective h ▸ hbT)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hba, h, haS, hbT⟩
        · exact Or.inr ⟨hba, h, haS, hbT⟩
      · rintro (⟨hba, _, haS, hbT⟩ | ⟨hba, _, haS, hbT⟩) <;> exact ⟨hba, haS, hbT⟩
    have hAdisj : Disjoint A1 AB := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [A1, AB, Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2.2.1 h2.2.2.1
    have hA1eq : A1.card = invTS.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simp only [A1, invTS, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact ⟨h.1, h.2.2.2, h.2.2.1, h.2.1⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; cases h; rfl
      · intro ⟨a, b⟩ h; refine ⟨(b, a), ?_, rfl⟩
        simp only [A1, invTS, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact ⟨h.1, h.2.2.2, h.2.2.1, h.2.1⟩
    rw [hAu, Finset.card_union_of_disjoint hAdisj, hA1eq]
  have hcardB : B.card = invST.card + AB.card := by
    let B1 := Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ σ p.2 < σ p.1 ∧ p.1 ∈ S ∧ p.2 ∈ T
    have hBu : B = B1 ∪ AB := by
      ext ⟨a, b⟩
      simp only [B, B1, AB, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hsba, haS, hbT⟩
        have hne : a ≠ b := fun h => hd_ST_mem a haS (h ▸ hbT)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨h, hsba, haS, hbT⟩
        · exact Or.inr ⟨h, hsba, haS, hbT⟩
      · rintro (⟨_, hsba, haS, hbT⟩ | ⟨_, hsba, haS, hbT⟩) <;> exact ⟨hsba, haS, hbT⟩
    have hBdisj : Disjoint B1 AB := by
      rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
      simp only [B1, AB, Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2.1 h2.2.1
    have hB1eq : B1 = invST := by
      ext ⟨a, b⟩; simp only [B1, invST, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hBu, Finset.card_union_of_disjoint hBdisj, hB1eq]
  rw [hcardAll, pow_add, pow_add, pow_add, hcardA, hcardB]
  have hsq : ((-1 : ℤ) ^ AB.card) * ((-1 : ℤ) ^ AB.card) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℤ) ^ invSS.card * (-1) ^ invTT.card * (-1) ^ invST.card * (-1) ^ invTS.card
      = (-1) ^ invSS.card * (-1) ^ invTT.card * (-1) ^ invTS.card * (-1) ^ invST.card *
          ((-1) ^ AB.card * (-1) ^ AB.card) := by rw [hsq, mul_one]; ring
    _ = (-1) ^ invSS.card * (-1) ^ invTT.card * ((-1) ^ (invTS.card + AB.card)) *
          ((-1) ^ (invST.card + AB.card)) := by rw [pow_add, pow_add]; ring
private lemma koszulPermSet_spec {r k : ℕ} (σ : Equiv.Perm (Fin r)) (S : Finset (Fin r))
    (hS : S.card = k) (a : Fin k) :
    (((S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map, hS])) (koszulPermSet σ S hS a) : Fin r) =
      σ ((S.orderIsoOfFin hS a) : Fin r) := by
  dsimp only [koszulPermSet, Equiv.trans_apply]
  exact congrArg Subtype.val (((S.map σ.toEmbedding).orderIsoOfFin _).apply_symm_apply _)
private lemma koszulSignSet_eq_inv_parity {r k : ℕ} (τ : Equiv.Perm (Fin r))
    (S : Finset (Fin r)) (hS : S.card = k) :
    ((koszulSignSet τ S hS : ℤ)) =
      (-1 : ℤ) ^ (Finset.univ.filter fun p : Fin r × Fin r =>
        p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S ∧ τ p.2 < τ p.1).card := by
  let eS := S.orderIsoOfFin hS
  let eT := (S.map τ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map, hS])
  let π := koszulPermSet τ S hS
  have hπ : ∀ a b : Fin k, π a < π b ↔ τ (eS a : Fin r) < τ (eS b : Fin r) := fun a b => by
    have h1 : (eT (π a) : Fin r) = τ (eS a : Fin r) := koszulPermSet_spec τ S hS a
    have h2 : (eT (π b) : Fin r) = τ (eS b : Fin r) := koszulPermSet_spec τ S hS b
    rw [← h1, ← h2]
    exact eT.lt_iff_lt.symm
  have hcard : (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ π p.2 < π p.1).card =
      (Finset.univ.filter fun p : Fin r × Fin r =>
        p.1 < p.2 ∧ p.1 ∈ S ∧ p.2 ∈ S ∧ τ p.2 < τ p.1).card := by
    refine Finset.card_bij (fun p _ => ((eS p.1 : Fin r), (eS p.2 : Fin r))) ?_ ?_ ?_
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact ⟨eS.lt_iff_lt.mpr h.1, (eS a).2, (eS b).2, (hπ b a).mp h.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      have h1 : a₁ = a₂ := eS.injective (Subtype.ext (Prod.mk.inj h).1)
      have h2 : b₁ = b₂ := eS.injective (Subtype.ext (Prod.mk.inj h).2)
      exact Prod.ext h1 h2
    · intro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      let a := eS.symm ⟨x, h.2.1⟩
      let b := eS.symm ⟨y, h.2.2.1⟩
      have ha : (eS a : Fin r) = x := congrArg Subtype.val (eS.apply_symm_apply ⟨x, h.2.1⟩)
      have hb : (eS b : Fin r) = y := congrArg Subtype.val (eS.apply_symm_apply ⟨y, h.2.2.1⟩)
      refine ⟨(a, b), ?_, Prod.ext ha hb⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← ha, ← hb] at h
      exact ⟨eS.lt_iff_lt.mp h.1, (hπ b a).mpr h.2.2.2⟩
  have hsign_inv : ∀ (π : Equiv.Perm (Fin k)),
      ((Equiv.Perm.sign π : ℤ)) =
        (-1 : ℤ) ^ (Finset.univ.filter fun p : Fin k × Fin k => p.1 < p.2 ∧ π p.2 < π p.1).card := by
    intro π
    have hprod : ((Equiv.Perm.sign π : ℤ)) =
        ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2),
          if π p.2 < π p.1 then (-1 : ℤ) else 1 := by
      induction π using Equiv.Perm.swap_induction_on with
      | one =>
        simp only [map_one, Units.val_one, Equiv.Perm.coe_one, id_eq]
        symm
        refine Finset.prod_eq_one fun p hp => ?_
        have hlt := (Finset.mem_filter.mp hp).2
        simp [not_lt.mpr (le_of_lt hlt)]
      | swap_mul π' a b hab ih =>
        rw [map_mul, Equiv.Perm.sign_swap hab, Units.val_mul, Units.val_neg, Units.val_one,
          neg_one_mul, ih]
        let P := Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)
        let sgn : Equiv.Perm (Fin k) → ℤ := fun ρ =>
          ∏ p ∈ P, if ρ p.2 < ρ p.1 then (-1 : ℤ) else 1
        suffices hflip : sgn (Equiv.swap a b * π') = -sgn π' by exact hflip.symm
        let V : Equiv.Perm (Fin k) → ℤ := fun ρ => ∏ p ∈ P, ((ρ p.2 : ℤ) - (ρ p.1 : ℤ))
        have hV_eq : ∀ ρ : Equiv.Perm (Fin k),
            V ρ = sgn ρ * ∏ p ∈ P, |((ρ p.2 : ℤ) - (ρ p.1 : ℤ))| := fun ρ => by
          dsimp only [V, sgn]
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun p _ => ?_
          split_ifs with hlt
          · have hlt' : (ρ p.2 : ℤ) < (ρ p.1 : ℤ) := Int.ofNat_lt.mpr hlt
            rw [abs_of_neg (sub_neg.mpr hlt')]; ring
          · have hle' : (ρ p.1 : ℤ) ≤ (ρ p.2 : ℤ) := Int.ofNat_le.mpr (not_lt.mp hlt)
            rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hle')]
        have hV_ne : (∏ p ∈ P, |((π' p.2 : ℤ) - (π' p.1 : ℤ))|) ≠ 0 := by
          rw [Finset.prod_ne_zero_iff]
          intro p hp
          have hlt := (Finset.mem_filter.mp hp).2
          have hne : π' p.2 ≠ π' p.1 := fun h => ne_of_gt hlt (π'.injective h)
          exact abs_ne_zero.mpr (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hne))
        have hVflip : V (Equiv.swap a b * π') = -V π' := by
          wlog hxy : π'⁻¹ a < π'⁻¹ b generalizing a b
          · have hne : π'⁻¹ a ≠ π'⁻¹ b := fun h => hab (π'⁻¹.injective h)
            have hlt : π'⁻¹ b < π'⁻¹ a := lt_of_le_of_ne (not_lt.mp hxy) hne.symm
            rw [Equiv.swap_comm]
            exact this b a hab.symm hlt
          let x := π'⁻¹ a
          let y := π'⁻¹ b
          let τ : Equiv.Perm (Fin k) := Equiv.swap x y
          have hτ_eq : ∀ z, (Equiv.swap a b * π') z = π' (τ z) := fun z => by
            dsimp only [τ, x, y, Equiv.Perm.mul_apply]
            by_cases hz1 : z = π'⁻¹ a
            · subst hz1; simp
            · by_cases hz2 : z = π'⁻¹ b
              · subst hz2; simp
              · have h1 : π' z ≠ a := fun h => hz1 (by rw [← h]; exact (π'.symm_apply_apply z).symm)
                have h2 : π' z ≠ b := fun h => hz2 (by rw [← h]; exact (π'.symm_apply_apply z).symm)
                rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hz1 hz2]
          have hxy_mem : (x, y) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          dsimp only [V]
          rw [← Finset.mul_prod_erase _ _ hxy_mem, ← Finset.mul_prod_erase _ _ hxy_mem]
          have hpair : (((Equiv.swap a b * π') y : ℤ) - ((Equiv.swap a b * π') x : ℤ)) =
              -(((π' y : ℤ) - (π' x : ℤ))) := by
            rw [hτ_eq, hτ_eq]; simp [τ]
          rw [hpair, neg_mul]
          congr 1
          congr 1
          let Mid := Finset.univ.filter fun i : Fin k => x < i ∧ i < y
          let Pmid := Mid.biUnion fun i => {(x, i), (i, y)}
          let Prest := (P.erase (x, y)) \ Pmid
          have hPmid_sub : Pmid ⊆ P.erase (x, y) := by
            intro p hp
            rcases Finset.mem_biUnion.mp hp with ⟨i, hi, hp'⟩
            have hi' := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
            rcases hp' with rfl | rfl
            · exact Finset.mem_erase.mpr ⟨by intro h; cases h; exact ne_of_lt hi'.2 rfl,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.1⟩⟩
            · exact Finset.mem_erase.mpr ⟨by intro h; cases h; exact ne_of_lt hi'.1 rfl,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'.2⟩⟩
          rw [← Finset.prod_sdiff hPmid_sub, ← Finset.prod_sdiff hPmid_sub]
          have hRest : (∏ p ∈ P.erase (x, y) \ Pmid, (((Equiv.swap a b * π') p.2 : ℤ) - ((Equiv.swap a b * π') p.1 : ℤ))) =
              ∏ p ∈ P.erase (x, y) \ Pmid, ((π' p.2 : ℤ) - (π' p.1 : ℤ)) := by
            refine Finset.prod_bij (fun (p : Fin k × Fin k) _ => (τ p.1, τ p.2)) ?_ ?_ ?_ ?_
            · intro ⟨u, v⟩ hp
              have hmem := (Finset.mem_sdiff.mp hp).1
              have hnot := (Finset.mem_sdiff.mp hp).2
              have hne : (u, v) ≠ (x, y) := (Finset.mem_erase.mp hmem).1
              have hlt : u < v := (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).2
              have hnotmid : ∀ i, x < i → i < y → (u, v) ≠ (x, i) ∧ (u, v) ≠ (i, y) := by
                intro i h1 h2
                refine ⟨fun h => hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, by simp [h]⟩),
                  fun h => hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, by simp [h]⟩)⟩
              have hτlt : τ u < τ v := by
                by_cases hu : u = x
                · subst hu
                  have hvy : v ≠ y := fun h => hne (Prod.ext rfl h)
                  have hgv : y < v := by
                    by_contra hle; exact (hnotmid v hlt (lt_of_le_of_ne (not_lt.mp hle) hvy)).1 rfl
                  dsimp only [τ]
                  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hgv)) (ne_of_gt hgv)]
                  exact hgv
                · by_cases hu2 : u = y
                  · subst hu2
                    dsimp only [τ]
                    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hlt)) (ne_of_gt hlt)]
                    exact lt_trans hxy hlt
                  · by_cases hv : v = x
                    · subst hv
                      dsimp only [τ]
                      rw [Equiv.swap_apply_of_ne_of_ne hu hu2, Equiv.swap_apply_left]
                      exact lt_trans hlt hxy
                    · by_cases hv2 : v = y
                      · subst hv2
                        have hux : u < x := by
                          by_contra hle; exact (hnotmid u (lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hu)) hlt).2 rfl
                        dsimp only [τ]
                        rw [Equiv.swap_apply_of_ne_of_ne hu hu2, Equiv.swap_apply_right]
                        exact hux
                      · dsimp only [τ]
                        rw [Equiv.swap_apply_of_ne_of_ne hu hu2, Equiv.swap_apply_of_ne_of_ne hv hv2]
                        exact hlt
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτlt⟩⟩, ?_⟩
              · intro h
                have h1 : u = y := by have := congrArg τ (Prod.mk.inj h).1; simpa [τ] using this
                have h2 : v = x := by have := congrArg τ (Prod.mk.inj h).2; simpa [τ] using this
                omega
              · intro hmid
                rcases Finset.mem_biUnion.mp hmid with ⟨i, hi, hp'⟩
                have hi' := (Finset.mem_filter.mp hi).2
                have hi_ne : i ≠ x ∧ i ≠ y := ⟨ne_of_gt hi'.1, ne_of_lt hi'.2⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
                rcases hp' with h1 | h1
                · have hu : u = y := by
                    have := congrArg τ (Prod.mk.inj h1).1; simpa [τ] using this
                  have hv : v = i := by
                    have := congrArg τ (Prod.mk.inj h1).2
                    simpa [τ, Equiv.swap_apply_of_ne_of_ne hi_ne.1 hi_ne.2] using this
                  omega
                · have hu : u = i := by
                    have := congrArg τ (Prod.mk.inj h1).1
                    simpa [τ, Equiv.swap_apply_of_ne_of_ne hi_ne.1 hi_ne.2] using this
                  have hv : v = x := by
                    have := congrArg τ (Prod.mk.inj h1).2; simpa [τ] using this
                  omega
            · intro p₁ _ p₂ _ h
              exact Prod.ext (τ.injective (Prod.mk.inj h).1) (τ.injective (Prod.mk.inj h).2)
            · intro q hq
              refine ⟨(τ q.1, τ q.2), ?_, by simp [τ]⟩
              have hmem := (Finset.mem_sdiff.mp hq).1
              have hnot := (Finset.mem_sdiff.mp hq).2
              have hne : q ≠ (x, y) := (Finset.mem_erase.mp hmem).1
              have hlt : q.1 < q.2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hmem).2).2
              have hnotmid : ∀ i, x < i → i < y → q ≠ (x, i) ∧ q ≠ (i, y) := by
                intro i h1 h2
                refine ⟨fun h => hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, by simp [h]⟩),
                  fun h => hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, by simp [h]⟩)⟩
              rcases q with ⟨u, v⟩
              dsimp only at hlt
              have hτlt : τ u < τ v := by
                by_cases hu : u = x
                · subst hu
                  have hvy : v ≠ y := fun h => hne (Prod.ext rfl h)
                  have hgv : y < v := by
                    by_contra hle; exact (hnotmid v hlt (lt_of_le_of_ne (not_lt.mp hle) hvy)).1 rfl
                  dsimp only [τ]
                  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hgv)) (ne_of_gt hgv)]
                  exact hgv
                · by_cases hu2 : u = y
                  · subst hu2
                    dsimp only [τ]
                    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hxy hlt)) (ne_of_gt hlt)]
                    exact lt_trans hxy hlt
                  · by_cases hv : v = x
                    · subst hv
                      dsimp only [τ]
                      rw [Equiv.swap_apply_of_ne_of_ne hu hu2, Equiv.swap_apply_left]
                      exact lt_trans hlt hxy
                    · by_cases hv2 : v = y
                      · subst hv2
                        have hux : u < x := by
                          by_contra hle; exact (hnotmid u (lt_of_le_of_ne (not_lt.mp hle) (Ne.symm hu)) hlt).2 rfl
                        dsimp only [τ]
                        rw [Equiv.swap_apply_of_ne_of_ne hu hu2, Equiv.swap_apply_right]
                        exact hux
                      · dsimp only [τ]
                        rw [Equiv.swap_apply_of_ne_of_ne hu hu2, Equiv.swap_apply_of_ne_of_ne hv hv2]
                        exact hlt
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτlt⟩⟩, ?_⟩
              · intro h
                have h1 : u = y := by have := congrArg τ (Prod.mk.inj h).1; simpa [τ] using this
                have h2 : v = x := by have := congrArg τ (Prod.mk.inj h).2; simpa [τ] using this
                omega
              · intro hmid
                rcases Finset.mem_biUnion.mp hmid with ⟨i, hi, hp'⟩
                have hi' := (Finset.mem_filter.mp hi).2
                have hi_ne : i ≠ x ∧ i ≠ y := ⟨ne_of_gt hi'.1, ne_of_lt hi'.2⟩
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp'
                rcases hp' with h1 | h1
                · have hu : u = y := by have := congrArg τ (Prod.mk.inj h1).1; simpa [τ] using this
                  have hv : v = i := by
                    have := congrArg τ (Prod.mk.inj h1).2
                    simpa [τ, Equiv.swap_apply_of_ne_of_ne hi_ne.1 hi_ne.2] using this
                  omega
                · have hu : u = i := by
                    have := congrArg τ (Prod.mk.inj h1).1
                    simpa [τ, Equiv.swap_apply_of_ne_of_ne hi_ne.1 hi_ne.2] using this
                  have hv : v = x := by have := congrArg τ (Prod.mk.inj h1).2; simpa [τ] using this
                  omega
            · intro p _; simp only [hτ_eq]
          have hMid : (∏ p ∈ Pmid, (((Equiv.swap a b * π') p.2 : ℤ) - ((Equiv.swap a b * π') p.1 : ℤ))) =
              ∏ p ∈ Pmid, ((π' p.2 : ℤ) - (π' p.1 : ℤ)) := by
            have hdisjMid : (Mid : Set (Fin k)).PairwiseDisjoint (fun i => ({(x, i), (i, y)} : Finset (Fin k × Fin k))) := by
              intro i₁ hi₁ i₂ hi₂ hne
              have h1 := (Finset.mem_filter.mp hi₁).2
              have h2 := (Finset.mem_filter.mp hi₂).2
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro p hp1 hp2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
              rcases hp1 with rfl | rfl <;> rcases hp2 with h | h
              · exact hne (Prod.mk.inj h).2
              · exact ne_of_lt h2.1 (Prod.mk.inj h).1
              · exact ne_of_lt h1.1 (Prod.mk.inj h).1.symm
              · exact hne (Prod.mk.inj h).1
            rw [Finset.prod_biUnion hdisjMid, Finset.prod_biUnion hdisjMid]
            refine Finset.prod_congr rfl fun i hi => ?_
            have hi' := (Finset.mem_filter.mp hi).2
            have hne_pair : (x, i) ≠ (i, y) := fun h => ne_of_lt hi'.1 (Prod.mk.inj h).1
            rw [Finset.prod_pair hne_pair, Finset.prod_pair hne_pair]
            simp only [hτ_eq, τ, Equiv.swap_apply_left, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne (ne_of_gt hi'.1) (ne_of_lt hi'.2)]
            ring
          exact congrArg₂ (· * ·) hRest hMid
        have habs : (∏ p ∈ P, |(((Equiv.swap a b * π') p.2 : ℤ) - ((Equiv.swap a b * π') p.1 : ℤ))|) =
            ∏ p ∈ P, |((π' p.2 : ℤ) - (π' p.1 : ℤ))| := by
          let τ : Equiv.Perm (Fin k) := π'⁻¹ * Equiv.swap a b * π'
          have hτ : ∀ x, (Equiv.swap a b * π') x = π' (τ x) := fun x => by
            simp [τ, Equiv.Perm.mul_apply]
          refine Finset.prod_bij (fun (p : Fin k × Fin k) _ => if τ p.1 < τ p.2 then (τ p.1, τ p.2) else (τ p.2, τ p.1))
            ?_ ?_ ?_ ?_
          · intro p hp
            have hne : τ p.1 ≠ τ p.2 := fun h => ne_of_lt (Finset.mem_filter.mp hp).2 (τ.injective h)
            simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs with h
            · exact h
            · exact lt_of_le_of_ne (not_lt.mp h) hne.symm
          · intro p₁ hp₁ p₂ hp₂ heq
            have hne1 : τ p₁.1 ≠ τ p₁.2 := fun h => ne_of_lt (Finset.mem_filter.mp hp₁).2 (τ.injective h)
            have hne2 : τ p₂.1 ≠ τ p₂.2 := fun h => ne_of_lt (Finset.mem_filter.mp hp₂).2 (τ.injective h)
            split_ifs at heq with h1 h2
            · exact Prod.ext (τ.injective (congrArg Prod.fst heq)) (τ.injective (congrArg Prod.snd heq))
            · exfalso
              have hfst := τ.injective (congrArg Prod.fst heq)
              have hsnd := τ.injective (congrArg Prod.snd heq)
              have hp1' := (Finset.mem_filter.mp hp₁).2
              have hp2' := (Finset.mem_filter.mp hp₂).2
              omega
            · exfalso
              have hfst := τ.injective (congrArg Prod.fst heq)
              have hsnd := τ.injective (congrArg Prod.snd heq)
              have hp1' := (Finset.mem_filter.mp hp₁).2
              have hp2' := (Finset.mem_filter.mp hp₂).2
              omega
            · exact Prod.ext (τ.injective (congrArg Prod.snd heq)) (τ.injective (congrArg Prod.fst heq))
          · intro q hq
            have hltq := (Finset.mem_filter.mp hq).2
            have hne : τ⁻¹ q.1 ≠ τ⁻¹ q.2 := fun h => ne_of_lt hltq (τ⁻¹.injective h)
            rcases lt_or_gt_of_ne hne with h | h
            · refine ⟨(τ⁻¹ q.1, τ⁻¹ q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
              simp [hltq]
            · refine ⟨(τ⁻¹ q.2, τ⁻¹ q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
              simp [not_lt.mpr (le_of_lt hltq)]
          · intro p _
            simp only [hτ]
            split_ifs
            · rfl
            · exact abs_sub_comm _ _
        have hmul : sgn (Equiv.swap a b * π') * (∏ p ∈ P, |((π' p.2 : ℤ) - (π' p.1 : ℤ))|) =
            (-sgn π') * (∏ p ∈ P, |((π' p.2 : ℤ) - (π' p.1 : ℤ))|) := by
          calc sgn (Equiv.swap a b * π') * (∏ p ∈ P, |((π' p.2 : ℤ) - (π' p.1 : ℤ))|)
              = sgn (Equiv.swap a b * π') *
                  (∏ p ∈ P, |(((Equiv.swap a b * π') p.2 : ℤ) - ((Equiv.swap a b * π') p.1 : ℤ))|) := by
                rw [habs]
            _ = V (Equiv.swap a b * π') := (hV_eq _).symm
            _ = -V π' := hVflip
            _ = (-sgn π') * (∏ p ∈ P, |((π' p.2 : ℤ) - (π' p.1 : ℤ))|) := by rw [hV_eq, neg_mul]
        exact mul_right_cancel₀ hV_ne hmul
    rw [hprod]
    let P := Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2)
    let Q := Finset.univ.filter (fun p : Fin k × Fin k => p.1 < p.2 ∧ π p.2 < π p.1)
    have hQP : Q ⊆ P := fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩
    rw [← Finset.prod_sdiff hQP]
    have h1 : (∏ p ∈ P \ Q, if π p.2 < π p.1 then (-1 : ℤ) else 1) = 1 :=
      Finset.prod_eq_one fun p hp => by
        have hlt := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
        have hnot : ¬ (π p.2 < π p.1) := fun h => (Finset.mem_sdiff.mp hp).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, h⟩)
        rw [if_neg hnot]
    have h2 : (∏ p ∈ Q, if π p.2 < π p.1 then (-1 : ℤ) else 1) = (-1 : ℤ) ^ Q.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun p hp => if_pos (Finset.mem_filter.mp hp).2.2
    rw [h1, one_mul, h2]
  rw [← hcard]
  exact hsign_inv π
private def permActEquiv {E V : Type} {r k : ℕ} (σ : Equiv.Perm (Fin r)) :
    TIdx E V r k ≃ TIdx E V r k where
  toFun := permAct σ
  invFun := permAct σ⁻¹
  left_inv f := by apply Subtype.ext; funext t; simp [permAct]
  right_inv f := by apply Subtype.ext; funext t; simp [permAct]
lemma pairT_permT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r j i : ℕ) (σ : Equiv.Perm (Fin r))
    (u : TMod L E V r j) (v : TMod L E V r i) :
    permT L σ (pairT L θ r j i u v) =
      pairT L θ r j i (permT L σ u) (permT L σ v) := by
  funext h
  dsimp only [permT, pairT, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (permActEquiv σ⁻¹)]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (permActEquiv σ⁻¹)]
  refine Finset.sum_congr rfl fun g _ => ?_
  dsimp only [permActEquiv, Equiv.coe_fn_mk]
  have hprod_eq : (∏ t : Fin r, Bcoeff L θ ((permAct σ⁻¹ f).1 t) ((permAct σ⁻¹ g).1 t) ((permAct σ⁻¹ h).1 t)) =
      ∏ t : Fin r, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t) := by
    change (∏ t : Fin r, Bcoeff L θ (f.1 (σ t)) (g.1 (σ t)) (h.1 (σ t))) = _
    exact Equiv.prod_comp σ (fun t => Bcoeff L θ (f.1 t) (g.1 t) (h.1 t))
  rw [hprod_eq]
  by_cases hprod0 : (∏ t : Fin r, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t)) = 0
  · simp [hprod0]
  · obtain ⟨hunion, hdisj⟩ := prod_Bcoeff_ne_zero_leftPos L θ f.1 g.1 h.1 hprod0
    have hsign_int := inv_parity_disjoint_union σ⁻¹ (leftPos f.1) (leftPos g.1) hdisj
    have hkosz_h := koszulSignSet_eq_inv_parity σ⁻¹ (leftPos h.1) h.2
    have hkosz_f := koszulSignSet_eq_inv_parity σ⁻¹ (leftPos f.1) f.2
    have hkosz_g := koszulSignSet_eq_inv_parity σ⁻¹ (leftPos g.1) g.2
    conv_rhs at hkosz_h => rw [hunion]
    have hint_f : (Finset.univ.filter fun p : Fin r × Fin r =>
        p.2 < p.1 ∧ p.1 ∈ leftPos f.1 ∧ p.2 ∈ leftPos g.1).card = interleaveCount f.1 g.1 := by
      congr 1; ext ⟨a, b⟩; simp [leftPos]
    have hint_perm : (Finset.univ.filter fun p : Fin r × Fin r =>
        σ⁻¹ p.2 < σ⁻¹ p.1 ∧ p.1 ∈ leftPos f.1 ∧ p.2 ∈ leftPos g.1).card =
        interleaveCount (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1 := by
      refine Finset.card_bij (fun p _ => (σ⁻¹ p.1, σ⁻¹ p.2)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, leftPos] at hp ⊢
        refine ⟨hp.1, ?_, ?_⟩
        · change (f.1 (σ (σ⁻¹ a))).isLeft = true; simpa using hp.2.1
        · change (g.1 (σ (σ⁻¹ b))).isLeft = true; simpa using hp.2.2
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        exact Prod.ext (σ⁻¹.injective (Prod.mk.inj heq).1) (σ⁻¹.injective (Prod.mk.inj heq).2)
      · intro ⟨a, b⟩ hp
        refine ⟨(σ a, σ b), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, leftPos] at hp ⊢
        simpa [permAct] using hp
    have huSign : ∀ s : ℤˣ, unitSign L s = ((s : ℤ) : L) := fun s => by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp [unitSign]
    have hcast := congrArg (Int.cast (R := L)) hsign_int
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hcast
    rw [← hkosz_h, ← hkosz_f, ← hkosz_g, hint_f, hint_perm] at hsign_int
    have hcast' := congrArg (Int.cast (R := L)) hsign_int
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hcast'
    rw [huSign, huSign, huSign]
    dsimp only [interleaveSign]
    have hsq : ((-1 : L) ^ interleaveCount (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1) *
        ((-1 : L) ^ interleaveCount (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hrel : ((koszulSignSet σ⁻¹ (leftPos h.1) h.2 : ℤ) : L) *
          (-1 : L) ^ interleaveCount (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1 =
        (-1 : L) ^ interleaveCount f.1 g.1 *
          ((koszulSignSet σ⁻¹ (leftPos f.1) f.2 : ℤ) : L) *
          ((koszulSignSet σ⁻¹ (leftPos g.1) g.2 : ℤ) : L) := by
      rw [hcast']
      calc ((koszulSignSet σ⁻¹ (leftPos f.1) f.2 : ℤ) : L) *
            ((koszulSignSet σ⁻¹ (leftPos g.1) g.2 : ℤ) : L) *
            (-1 : L) ^ interleaveCount f.1 g.1 *
            (-1 : L) ^ interleaveCount (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1 *
            (-1 : L) ^ interleaveCount (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1
          = (-1 : L) ^ interleaveCount f.1 g.1 *
            ((koszulSignSet σ⁻¹ (leftPos f.1) f.2 : ℤ) : L) *
            ((koszulSignSet σ⁻¹ (leftPos g.1) g.2 : ℤ) : L) *
            ((-1 : L) ^ interleaveCount (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1 *
             (-1 : L) ^ interleaveCount (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1) := by ring
        _ = _ := by rw [hsq, mul_one]
    calc ((koszulSignSet σ⁻¹ (leftPos h.1) h.2 : ℤ) : L) *
          ((-1 : L) ^ interleaveCount (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1 *
            (∏ t : Fin r, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t)) *
            u (permAct σ⁻¹ f) * v (permAct σ⁻¹ g))
        = (((koszulSignSet σ⁻¹ (leftPos h.1) h.2 : ℤ) : L) *
            (-1 : L) ^ interleaveCount (permAct σ⁻¹ f).1 (permAct σ⁻¹ g).1) *
            (∏ t : Fin r, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t)) *
            u (permAct σ⁻¹ f) * v (permAct σ⁻¹ g) := by ring
      _ = _ := by rw [hrel]; ring
def pairSym {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r j i : ℕ) :
    SymMod L E V r j →ₗ[L] SymMod L E V r i →ₗ[L] SymMod L E V r (i + j) where
  toFun u :=
    { toFun := fun v =>
        ⟨pairT L θ r j i u.1 v.1, fun σ => by
          rw [pairT_permT, u.2 σ, v.2 σ]⟩
      map_add' := fun v₁ v₂ => Subtype.ext (funext fun h => by
        change (∑ f : TIdx E V r j, ∑ g : TIdx E V r i, (_ : L)) =
          (∑ f : TIdx E V r j, ∑ g : TIdx E V r i, (_ : L)) + (∑ f : TIdx E V r j, ∑ g : TIdx E V r i, (_ : L))
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun g _ => by
          change _ * (v₁.1 g + v₂.1 g) = _; ring)
      map_smul' := fun c v => Subtype.ext (funext fun h => by
        change (∑ f : TIdx E V r j, ∑ g : TIdx E V r i, (_ : L)) =
          c * (∑ f : TIdx E V r j, ∑ g : TIdx E V r i, (_ : L))
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by
          change _ * (c * v.1 g) = _; ring) }
  map_add' u₁ u₂ := LinearMap.ext fun v => Subtype.ext (funext fun h => by
    change (∑ f : TIdx E V r j, ∑ g : TIdx E V r i, (_ : L)) =
      (∑ f : TIdx E V r j, ∑ g : TIdx E V r i, (_ : L)) + (∑ f : TIdx E V r j, ∑ g : TIdx E V r i, (_ : L))
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => by
      change _ * (u₁.1 f + u₂.1 f) * v.1 g = _; ring)
  map_smul' c u := LinearMap.ext fun v => Subtype.ext (funext fun h => by
    change (∑ f : TIdx E V r j, ∑ g : TIdx E V r i, (_ : L)) =
      c * (∑ f : TIdx E V r j, ∑ g : TIdx E V r i, (_ : L))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => by
      change _ * (c * u.1 f) * v.1 g = _; ring)
lemma contractSym_pairSym {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r j i : ℕ)
    (u : SymMod L E V (r + 1) j) (v : SymMod L E V (r + 1) i) :
    contractSym L θ r (i + j) (pairSym L θ (r + 1) j i u v) = 0 := by
  apply Subtype.ext; funext h
  change ∑ v₀ : V, θ v₀ *
      (∑ f : TIdx E V (r + 1) j, ∑ g : TIdx E V (r + 1) i,
        interleaveSign L f.1 g.1 *
          (∏ t : Fin (r + 1), Bcoeff L θ (f.1 t) (g.1 t) ((snocRight h v₀).1 t)) *
          u.1 f * v.1 g) = 0
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun g _ => ?_
  have hfact : ∀ v₀ : V,
      θ v₀ * (interleaveSign L f.1 g.1 *
        (∏ t : Fin (r + 1), Bcoeff L θ (f.1 t) (g.1 t) ((snocRight h v₀).1 t)) *
        u.1 f * v.1 g) =
      (interleaveSign L f.1 g.1 *
        (∏ t : Fin r, Bcoeff L θ (f.1 t.castSucc) (g.1 t.castSucc) (h.1 t)) *
        u.1 f * v.1 g) *
        (θ v₀ * Bcoeff L θ (f.1 (Fin.last r)) (g.1 (Fin.last r)) (Sum.inr v₀)) := by
    intro v₀
    rw [Fin.prod_univ_castSucc]
    have hsn : ∀ t : Fin r, (snocRight h v₀).1 t.castSucc = h.1 t := fun t => by
      simp [snocRight]
    have hlast : (snocRight h v₀).1 (Fin.last r) = Sum.inr v₀ := by simp [snocRight]
    simp_rw [hsn, hlast]; ring
  simp_rw [hfact]
  rw [← Finset.mul_sum, Bcoeff_contract_sum, mul_zero]
lemma pairSym_natural [Algebra ℂ L] {E₁ V₁ E₂ V₂ : Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (fE : Matrix E₂ E₁ L) (fV : Matrix V₂ V₁ L) (θ₁ : V₁ → L) (θ₂ : V₂ → L)
    (hθ : ∀ v₁ : V₁, ∑ v₂ : V₂, θ₂ v₂ * fV v₂ v₁ = θ₁ v₁)
    (r j i : ℕ) (u : SymMod L E₁ V₁ r j) (v : SymMod L E₁ V₁ r i) :
    mapSym L fE fV r (i + j) (pairSym L θ₁ r j i u v) =
      pairSym L θ₂ r j i (mapSym L fE fV r j u) (mapSym L fE fV r i v) := by
  apply Subtype.ext; funext h'
  have hmap_val : ∀ {k : ℕ} (w : TMod L E₁ V₁ r k) (q' : TIdx E₂ V₂ r k),
      mapT L fE fV r k w q' =
        ∑ q : TIdx E₁ V₁ r k, (∏ t : Fin r, matEntry L fE fV (q'.1 t) (q.1 t)) * w q := by
    intro k w q'; rfl
  change mapT L fE fV r (i + j) (pairT L θ₁ r j i u.1 v.1) h' =
    pairT L θ₂ r j i (mapT L fE fV r j u.1) (mapT L fE fV r i v.1) h'
  rw [hmap_val]
  dsimp only [pairT]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext f; rw [Finset.sum_comm]
  have hRHS : (∑ f' : TIdx E₂ V₂ r j, ∑ g' : TIdx E₂ V₂ r i,
      interleaveSign L f'.1 g'.1 *
        (∏ t : Fin r, Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t)) *
        mapT L fE fV r j u.1 f' * mapT L fE fV r i v.1 g') =
      ∑ f : TIdx E₁ V₁ r j, ∑ g : TIdx E₁ V₁ r i,
        (∑ f' : TIdx E₂ V₂ r j, ∑ g' : TIdx E₂ V₂ r i,
          interleaveSign L f'.1 g'.1 *
            (∏ t : Fin r, matEntry L fE fV (f'.1 t) (f.1 t) *
              matEntry L fE fV (g'.1 t) (g.1 t) *
              Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t))) * u.1 f * v.1 g := by
    let F : TIdx E₂ V₂ r j → TIdx E₂ V₂ r i → TIdx E₁ V₁ r j → TIdx E₁ V₁ r i → L :=
      fun f' g' f g =>
        (interleaveSign L f'.1 g'.1 * (∏ t : Fin r, Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t))) *
          ((∏ t : Fin r, matEntry L fE fV (f'.1 t) (f.1 t)) * u.1 f) *
          ((∏ t : Fin r, matEntry L fE fV (g'.1 t) (g.1 t)) * v.1 g)
    have h1 : (∑ f' : TIdx E₂ V₂ r j, ∑ g' : TIdx E₂ V₂ r i,
        interleaveSign L f'.1 g'.1 *
          (∏ t : Fin r, Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t)) *
          mapT L fE fV r j u.1 f' * mapT L fE fV r i v.1 g') =
        ∑ f' : TIdx E₂ V₂ r j, ∑ g' : TIdx E₂ V₂ r i, ∑ f : TIdx E₁ V₁ r j, ∑ g : TIdx E₁ V₁ r i,
          F f' g' f g := by
      simp_rw [hmap_val, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hswap : (∑ f' : TIdx E₂ V₂ r j, ∑ g' : TIdx E₂ V₂ r i, ∑ f : TIdx E₁ V₁ r j, ∑ g : TIdx E₁ V₁ r i,
          F f' g' f g) =
        ∑ f : TIdx E₁ V₁ r j, ∑ g : TIdx E₁ V₁ r i, ∑ f' : TIdx E₂ V₂ r j, ∑ g' : TIdx E₂ V₂ r i,
          F f' g' f g := by
      calc (∑ f', ∑ g', ∑ f, ∑ g, F f' g' f g)
          = ∑ f', ∑ f, ∑ g', ∑ g, F f' g' f g := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ f, ∑ f', ∑ g', ∑ g, F f' g' f g := Finset.sum_comm
        _ = ∑ f, ∑ f', ∑ g, ∑ g', F f' g' f g :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ f, ∑ g, ∑ f', ∑ g', F f' g' f g := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h1, hswap]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f' _ => Finset.sum_congr rfl fun g' _ => ?_
    dsimp only [F]; simp only [Finset.prod_mul_distrib]; ring
  rw [hRHS]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  have hL : (∑ h : TIdx E₁ V₁ r (i + j),
      (∏ t : Fin r, matEntry L fE fV (h'.1 t) (h.1 t)) *
        (interleaveSign L f.1 g.1 *
          (∏ t : Fin r, Bcoeff L θ₁ (f.1 t) (g.1 t) (h.1 t)) * u.1 f * v.1 g)) =
      interleaveSign L f.1 g.1 *
        (∑ h : Fin r → E₁ ⊕ V₁,
          ∏ t : Fin r, matEntry L fE fV (h'.1 t) (h t) * Bcoeff L θ₁ (f.1 t) (g.1 t) (h t)) *
        u.1 f * v.1 g := by
    have hsub : (∑ h : Fin r → E₁ ⊕ V₁,
        ∏ t : Fin r, matEntry L fE fV (h'.1 t) (h t) * Bcoeff L θ₁ (f.1 t) (g.1 t) (h t)) =
      ∑ h : TIdx E₁ V₁ r (i + j),
        ∏ t : Fin r, matEntry L fE fV (h'.1 t) (h.1 t) * Bcoeff L θ₁ (f.1 t) (g.1 t) (h.1 t) := by
      symm
      refine Finset.sum_bij_ne_zero (fun h _ _ => h.1) (fun _ _ _ => Finset.mem_univ _)
        (fun _ _ _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ _ => rfl)
      intro h _ hne
      have hcard : (leftPos h).card = i + j := by
        have hleft : ∀ t : Fin r, (h t).isLeft = (h'.1 t).isLeft := fun t => by
          have ht : matEntry L fE fV (h'.1 t) (h t) ≠ 0 := fun hz =>
            hne (Finset.prod_eq_zero (Finset.mem_univ t) (by rw [hz, zero_mul]))
          cases h1 : h'.1 t <;> cases h2 : h t <;> simp [matEntry, h1, h2] at ht ⊢
        have hl : leftPos h = leftPos h'.1 := by ext t; simp [leftPos, hleft]
        rw [hl, h'.2]
      exact ⟨⟨h, hcard⟩, Finset.mem_univ _, hne, rfl⟩
    rw [hsub, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  have hR_collapse : (∑ f' : TIdx E₂ V₂ r j, ∑ g' : TIdx E₂ V₂ r i,
      interleaveSign L f'.1 g'.1 *
        (∏ t : Fin r, matEntry L fE fV (f'.1 t) (f.1 t) *
          matEntry L fE fV (g'.1 t) (g.1 t) *
          Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t))) =
      interleaveSign L f.1 g.1 *
        ∑ f' : Fin r → E₂ ⊕ V₂, ∑ g' : Fin r → E₂ ⊕ V₂,
          ∏ t : Fin r, matEntry L fE fV (f' t) (f.1 t) *
            matEntry L fE fV (g' t) (g.1 t) *
            Bcoeff L θ₂ (f' t) (g' t) (h'.1 t) := by
    have hinner : ∀ (f' : Fin r → E₂ ⊕ V₂) (g' : Fin r → E₂ ⊕ V₂),
        (∏ t : Fin r, matEntry L fE fV (f' t) (f.1 t) *
          matEntry L fE fV (g' t) (g.1 t) *
          Bcoeff L θ₂ (f' t) (g' t) (h'.1 t)) ≠ 0 →
        (leftPos f' = leftPos f.1 ∧ leftPos g' = leftPos g.1) := by
      intro f' g' hne
      constructor <;> (ext t; simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and])
      · have ht : matEntry L fE fV (f' t) (f.1 t) ≠ 0 := fun hz =>
          hne (Finset.prod_eq_zero (Finset.mem_univ t) (by rw [hz, zero_mul, zero_mul]))
        cases h1 : f' t <;> cases h2 : f.1 t <;> simp [matEntry, h1, h2] at ht ⊢
      · have ht : matEntry L fE fV (g' t) (g.1 t) ≠ 0 := fun hz =>
          hne (Finset.prod_eq_zero (Finset.mem_univ t) (by rw [hz, mul_zero, zero_mul]))
        cases h1 : g' t <;> cases h2 : g.1 t <;> simp [matEntry, h1, h2] at ht ⊢
    have hsign_eq : ∀ (f' : TIdx E₂ V₂ r j) (g' : TIdx E₂ V₂ r i),
        interleaveSign L f'.1 g'.1 *
          (∏ t : Fin r, matEntry L fE fV (f'.1 t) (f.1 t) *
            matEntry L fE fV (g'.1 t) (g.1 t) *
            Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t)) =
        interleaveSign L f.1 g.1 *
          (∏ t : Fin r, matEntry L fE fV (f'.1 t) (f.1 t) *
            matEntry L fE fV (g'.1 t) (g.1 t) *
            Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t)) := by
      intro f' g'
      by_cases h0 : (∏ t : Fin r, matEntry L fE fV (f'.1 t) (f.1 t) *
          matEntry L fE fV (g'.1 t) (g.1 t) * Bcoeff L θ₂ (f'.1 t) (g'.1 t) (h'.1 t)) = 0
      · simp [h0]
      · obtain ⟨hf', hg'⟩ := hinner f'.1 g'.1 h0
        congr 1; dsimp only [interleaveSign, interleaveCount]; congr 2
        ext ⟨a, b⟩
        have ha : (f'.1 a).isLeft = (f.1 a).isLeft := by
          have := Finset.ext_iff.mp hf' a; simpa [leftPos] using this
        have hb : (g'.1 b).isLeft = (g.1 b).isLeft := by
          have := Finset.ext_iff.mp hg' b; simpa [leftPos] using this
        simp [ha, hb]
    simp_rw [hsign_eq, ← Finset.mul_sum]
    congr 1
    have hsub : ∀ f' : Fin r → E₂ ⊕ V₂,
        (∑ g' : Fin r → E₂ ⊕ V₂, ∏ t : Fin r, matEntry L fE fV (f' t) (f.1 t) *
            matEntry L fE fV (g' t) (g.1 t) * Bcoeff L θ₂ (f' t) (g' t) (h'.1 t)) =
        ∑ g' : TIdx E₂ V₂ r i, ∏ t : Fin r, matEntry L fE fV (f' t) (f.1 t) *
            matEntry L fE fV (g'.1 t) (g.1 t) * Bcoeff L θ₂ (f' t) (g'.1 t) (h'.1 t) := by
      intro f'; symm
      refine Finset.sum_bij_ne_zero (fun g' _ _ => g'.1) (fun _ _ _ => Finset.mem_univ _)
        (fun _ _ _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ _ => rfl)
      intro g' _ hne
      exact ⟨⟨g', (hinner f' g' hne).2 ▸ g.2⟩, Finset.mem_univ _, hne, rfl⟩
    simp_rw [hsub]
    refine Finset.sum_bij_ne_zero (fun f' _ _ => f'.1) (fun _ _ _ => Finset.mem_univ _)
      (fun _ _ _ _ _ _ h => Subtype.ext h) ?_ (fun _ _ _ => rfl)
    intro f' _ hne
    obtain ⟨g', _, hg'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨⟨f', (hinner f' g'.1 hg').1 ▸ f.2⟩, Finset.mem_univ _, hne, rfl⟩
  rw [hL, hR_collapse]
  congr 3
  rw [← Fintype.prod_sum (fun t z => matEntry L fE fV (h'.1 t) z * Bcoeff L θ₁ (f.1 t) (g.1 t) z)]
  have hRHS_prod : (∑ f' : Fin r → E₂ ⊕ V₂, ∑ g' : Fin r → E₂ ⊕ V₂,
      ∏ t : Fin r, matEntry L fE fV (f' t) (f.1 t) *
        matEntry L fE fV (g' t) (g.1 t) * Bcoeff L θ₂ (f' t) (g' t) (h'.1 t)) =
      ∏ t : Fin r, ∑ x' : E₂ ⊕ V₂, ∑ y' : E₂ ⊕ V₂,
        matEntry L fE fV x' (f.1 t) * matEntry L fE fV y' (g.1 t) * Bcoeff L θ₂ x' y' (h'.1 t) := by
    have h1 : ∀ f' : Fin r → E₂ ⊕ V₂,
        (∑ g' : Fin r → E₂ ⊕ V₂, ∏ t : Fin r, matEntry L fE fV (f' t) (f.1 t) *
          matEntry L fE fV (g' t) (g.1 t) * Bcoeff L θ₂ (f' t) (g' t) (h'.1 t)) =
        ∏ t : Fin r, ∑ y' : E₂ ⊕ V₂, matEntry L fE fV (f' t) (f.1 t) *
          matEntry L fE fV y' (g.1 t) * Bcoeff L θ₂ (f' t) y' (h'.1 t) := fun f' =>
      (Fintype.prod_sum (fun t y' => matEntry L fE fV (f' t) (f.1 t) *
        matEntry L fE fV y' (g.1 t) * Bcoeff L θ₂ (f' t) y' (h'.1 t))).symm
    simp_rw [h1]
    exact (Fintype.prod_sum (fun t x' => ∑ y' : E₂ ⊕ V₂, matEntry L fE fV x' (f.1 t) *
      matEntry L fE fV y' (g.1 t) * Bcoeff L θ₂ x' y' (h'.1 t))).symm
  rw [hRHS_prod]
  exact Finset.prod_congr rfl fun t _ => Bcoeff_natural L fE fV θ₁ θ₂ hθ (f.1 t) (g.1 t) (h'.1 t)
lemma Bcoeff_leibniz_slot {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : Matrix V E L) (θ : V → L) (hθφ : ∀ e : E, ∑ v : V, θ v * φ v e = 0)
    (x y : E ⊕ V) (z : E ⊕ V) :
    (match z with
      | Sum.inl _ => (0 : L)
      | Sum.inr vz => ∑ e : E, φ vz e * Bcoeff L θ x y (Sum.inl e)) =
    (match x with
      | Sum.inl ex => ∑ v : V, φ v ex * Bcoeff L θ (Sum.inr v) y z
      | Sum.inr _ => (0 : L)) +
    (if x.isLeft then (-1 : L) else 1) *
      (match y with
        | Sum.inl ey => ∑ v : V, φ v ey * Bcoeff L θ x (Sum.inr v) z
        | Sum.inr _ => (0 : L)) := by
  cases x with
  | inl ex =>
    cases y with
    | inl ey =>
      cases z with
      | inl ez =>
        simp only [Sum.isLeft_inl, ↓reduceIte, Bcoeff, mul_ite, mul_zero, mul_neg]
        split_ifs with h1 h2
        · calc (0 : L) = - (∑ v : V, θ v * φ v ex) + (-1) * (∑ v : V, θ v * φ v ey) := by
                rw [hθφ ex, hθφ ey]; ring
            _ = _ := by
                refine congrArg₂ (· + ·) ?_ ?_
                · rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
                · congr 1; refine Finset.sum_congr rfl fun v _ => by ring
        · simp only [Finset.sum_const_zero, mul_zero, add_zero]
          calc (0 : L) = -(∑ v : V, θ v * φ v ex) := by rw [hθφ ex, neg_zero]
            _ = ∑ v : V, -(φ v ex * θ v) := by
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
        · simp only [Finset.sum_const_zero, zero_add]
          calc (0 : L) = (-1 : L) * ∑ v : V, θ v * φ v ey := by rw [hθφ ey, mul_zero]
            _ = (-1 : L) * ∑ v : V, φ v ey * θ v := by
                congr 1; refine Finset.sum_congr rfl fun v _ => by ring
        · simp
      | inr vz =>
        simp [Bcoeff]
    | inr vy =>
      cases z with
      | inl ez => simp [Bcoeff]
      | inr vz =>
        simp only [Bcoeff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          mul_sub, Finset.sum_sub_distrib, add_zero]
        have h1 : (∑ v : V, if vz = v then φ v ex * θ vy else 0) = φ vz ex * θ vy := by
          simp
        have h2 : (∑ v : V, if vz = vy then φ v ex * θ v else 0) = 0 := by
          split_ifs
          · calc ∑ v : V, φ v ex * θ v = ∑ v : V, θ v * φ v ex :=
                  Finset.sum_congr rfl fun v _ => mul_comm _ _
              _ = 0 := hθφ ex
          · simp
        rw [h1, h2, sub_zero]
  | inr vx =>
    cases y with
    | inl ey =>
      cases z with
      | inl ez => simp [Bcoeff]
      | inr vz =>
        simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, one_mul, zero_add,
          Bcoeff, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, mul_sub,
          Finset.sum_sub_distrib, mul_neg]
        have h1 : (∑ v : V, if vz = vx then φ v ey * θ v else 0) = 0 := by
          split_ifs
          · calc ∑ v : V, φ v ey * θ v = ∑ v : V, θ v * φ v ey :=
                  Finset.sum_congr rfl fun v _ => mul_comm _ _
              _ = 0 := hθφ ey
          · simp
        have h2 : (∑ v : V, if vz = v then φ v ey * θ vx else 0) = φ vz ey * θ vx := by
          simp
        rw [h1, h2]; ring
    | inr vy =>
      cases z <;> simp [Bcoeff]
private lemma sum_updateLeft_reindex {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r j' : ℕ} (s : Fin r) (F : TIdx E V r (j' + 1) → V → E → L) :
    (∑ f' : TIdx E V r j', match hs : f'.1 s with
      | Sum.inl _ => (0 : L)
      | Sum.inr vx => ∑ ex : E, F (updateLeft f' s (by rw [hs]; simp) ex) vx ex) =
    ∑ f : TIdx E V r (j' + 1), match _hs : f.1 s with
      | Sum.inl ex => ∑ vx : V, F f vx ex
      | Sum.inr _ => (0 : L) := by
  let A : Finset (TIdx E V r j' × E) := Finset.univ.filter fun p => (p.1.1 s).isLeft = false
  let B : Finset (TIdx E V r (j' + 1) × V) := Finset.univ.filter fun q => (q.1.1 s).isLeft = true
  have hLHS : (∑ f' : TIdx E V r j', match hs : f'.1 s with
      | Sum.inl _ => (0 : L)
      | Sum.inr vx => ∑ ex : E, F (updateLeft f' s (by rw [hs]; simp) ex) vx ex) =
      ∑ p ∈ A, match hs : p.1.1 s with
        | Sum.inl _ => (0 : L)
        | Sum.inr vx => F (updateLeft p.1 s (by rw [hs]; simp) p.2) vx p.2 := by
    have h1 : (∑ f' : TIdx E V r j', match hs : f'.1 s with
        | Sum.inl _ => (0 : L)
        | Sum.inr vx => ∑ ex : E, F (updateLeft f' s (by rw [hs]; simp) ex) vx ex) =
        ∑ f' : TIdx E V r j', ∑ ex : E, match hs : f'.1 s with
          | Sum.inl _ => (0 : L)
          | Sum.inr vx => F (updateLeft f' s (by rw [hs]; simp) ex) vx ex :=
      Finset.sum_congr rfl fun f' _ => by
        split
        · rename_i e hs; simp
        · rename_i vx hs; refine Finset.sum_congr rfl fun ex _ => by simp
    rw [h1, ← Finset.sum_product', Finset.univ_product_univ]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot => ?_
    have hL : (p.1.1 s).isLeft = true := by
      have := mt (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩) hnot
      cases hb : (p.1.1 s).isLeft <;> simp_all
    split
    · rfl
    · rename_i vx hs; simp [hs] at hL
  have hRHS : (∑ f : TIdx E V r (j' + 1), match _hs : f.1 s with
      | Sum.inl ex => ∑ vx : V, F f vx ex
      | Sum.inr _ => (0 : L)) =
      ∑ q ∈ B, match _hs : q.1.1 s with
        | Sum.inl ex => F q.1 q.2 ex
        | Sum.inr _ => (0 : L) := by
    have h1 : (∑ f : TIdx E V r (j' + 1), match _hs : f.1 s with
        | Sum.inl ex => ∑ vx : V, F f vx ex
        | Sum.inr _ => (0 : L)) =
        ∑ f : TIdx E V r (j' + 1), ∑ vx : V, match _hs : f.1 s with
          | Sum.inl ex => F f vx ex
          | Sum.inr _ => (0 : L) :=
      Finset.sum_congr rfl fun f _ => by
        split
        · rename_i ex hs; refine Finset.sum_congr rfl fun vx _ => by simp
        · rename_i v hs; simp
    rw [h1, ← Finset.sum_product', Finset.univ_product_univ]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot => ?_
    have hR : (q.1.1 s).isLeft = false := by
      have := mt (fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩) hnot
      cases hb : (q.1.1 s).isLeft <;> simp_all
    split
    · rename_i ex hs; simp [hs] at hR
    · rfl
  rw [hLHS, hRHS]
  refine Finset.sum_bij
    (fun p hp =>
      let hf' : (p.1.1 s).isLeft = false := (Finset.mem_filter.mp hp).2
      (updateLeft p.1 s (by rw [hf']; simp) p.2,
       match hs : p.1.1 s with
       | Sum.inr vx => vx
       | Sum.inl _ => (by simp [hs] at hf' : False).elim))
    ?_ ?_ ?_ ?_
  · intro p hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    simp [updateLeft]
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    have hfst := Prod.mk.inj heq |>.1
    have hsnd := Prod.mk.inj heq |>.2
    have he_eq : p₁.2 = p₂.2 := by
      have := congrFun (congrArg Subtype.val hfst) s
      simp only [updateLeft, Function.update_self] at this
      exact Sum.inl.inj this
    have hf_eq : p₁.1 = p₂.1 := by
      apply Subtype.ext; funext t
      by_cases ht : t = s
      · subst ht
        have hv1 : ∃ v1, p₁.1.1 t = Sum.inr v1 := by
          cases h : p₁.1.1 t with
          | inl _ => simp [h] at h1
          | inr v1 => exact ⟨v1, rfl⟩
        have hv2 : ∃ v2, p₂.1.1 t = Sum.inr v2 := by
          cases h : p₂.1.1 t with
          | inl _ => simp [h] at h2
          | inr v2 => exact ⟨v2, rfl⟩
        rcases hv1 with ⟨v1, hs1⟩; rcases hv2 with ⟨v2, hs2⟩
        split at hsnd
        · rename_i v1' h1'; rw [hs1] at h1'; cases h1'
          split at hsnd
          · rename_i v2' h2'; rw [hs2] at h2'; cases h2'; rw [hs1, hs2, hsnd]
          · rename_i _ h2'; simp [h2'] at h2
        · rename_i _ h1'; simp [h1'] at h1
      · have := congrFun (congrArg Subtype.val hfst) t
        simpa [updateLeft, Function.update_of_ne ht] using this
    exact Prod.ext hf_eq he_eq
  · intro q hq
    have hqL : (q.1.1 s).isLeft = true := (Finset.mem_filter.mp hq).2
    let ex : E := match hs : q.1.1 s with
      | Sum.inl e => e
      | Sum.inr _ => (by simp [hs] at hqL : False).elim
    let f' : TIdx E V r j' := updateRight q.1 s hqL q.2
    refine ⟨(f', ex), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f', updateRight]⟩, ?_⟩
    apply Prod.ext
    · apply Subtype.ext; funext t
      by_cases ht : t = s
      · subst ht
        simp only [updateLeft, Function.update_self]
        dsimp only [ex]
        split
        · rename_i e hs; exact hs.symm
        · rename_i _ hs; simp [hs] at hqL
      · simp [f', updateLeft, updateRight, Function.update_of_ne ht]
    · dsimp only
      split
      · rename_i vx hfx
        have hself : (f'.1 s) = Sum.inr q.2 := by simp [f', updateRight]
        rw [hself] at hfx; exact (Sum.inr.inj hfx).symm
      · rename_i _ hfx
        have hself : (f'.1 s) = Sum.inr q.2 := by simp [f', updateRight]
        rw [hself] at hfx; cases hfx
  · intro p hp
    have hf' : (p.1.1 s).isLeft = false := (Finset.mem_filter.mp hp).2
    split
    · rename_i _ hs; simp [hs] at hf'
    · rename_i vx hs
      dsimp only
      have hupd : (updateLeft p.1 s (by rw [hf']; simp) p.2).1 s = Sum.inl p.2 := by simp [updateLeft]
      split
      · rename_i ex' hupd'
        rw [hupd] at hupd'; cases hupd'
        have hvx : (match hs' : p.1.1 s with
            | Sum.inr vx' => vx'
            | Sum.inl _ => (by simp [hs'] at hf' : False).elim) = vx := by
          split
          · rename_i vx' hs'; rw [hs] at hs'; exact (Sum.inr.inj hs').symm
          · rename_i _ hs'; simp [hs'] at hf'
        rw [hvx]
      · rename_i _ hupd'; rw [hupd] at hupd'; cases hupd'
private lemma interleaveCount_updateLeft_left {E V : Type} {r j' : ℕ}
    (f' : TIdx E V r j') (s : Fin r) (hs : ¬ (f'.1 s).isLeft = true) (ex : E)
    (g : Fin r → E ⊕ V) :
    interleaveCount (updateLeft f' s hs ex).1 g =
      interleaveCount f'.1 g +
        (Finset.univ.filter fun t : Fin r => t < s ∧ (g t).isLeft = true).card := by
  let S1 := Finset.univ.filter fun p : Fin r × Fin r =>
    p.2 < p.1 ∧ ((updateLeft f' s hs ex).1 p.1).isLeft = true ∧ (g p.2).isLeft = true
  let S0 := Finset.univ.filter fun p : Fin r × Fin r =>
    p.2 < p.1 ∧ (f'.1 p.1).isLeft = true ∧ (g p.2).isLeft = true
  let Snew := Finset.univ.filter fun p : Fin r × Fin r =>
    p.1 = s ∧ p.2 < s ∧ (g p.2).isLeft = true
  have hpart : S1 = S0 ∪ Snew := by
    ext ⟨a, b⟩
    simp only [S1, S0, Snew, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases ha : a = s
    · subst ha; simp [updateLeft, hs]
    · simp [updateLeft, ha]
  have hdisj : Disjoint S0 Snew := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h0 hn
    simp only [S0, Snew, Finset.mem_filter] at h0 hn
    rw [hn.2.1] at h0; exact hs h0.2.2.1
  have hcard_new : Snew.card = (Finset.univ.filter fun t : Fin r => t < s ∧ (g t).isLeft = true).card := by
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro ⟨a, b⟩ h; simp only [Snew, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h.2
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [Snew, Finset.mem_filter] at h1 h2
      exact Prod.ext (h1.2.1.trans h2.2.1.symm) heq
    · intro t ht; refine ⟨(s, t), ?_, rfl⟩
      simp only [Snew, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
  change S1.card = S0.card + _
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_new]
private lemma interleaveCount_updateLeft_right {E V : Type} {r i' : ℕ}
    (f : Fin r → E ⊕ V) (g' : TIdx E V r i') (s : Fin r) (hs : ¬ (g'.1 s).isLeft = true) (ey : E) :
    interleaveCount f (updateLeft g' s hs ey).1 =
      interleaveCount f g'.1 +
        (Finset.univ.filter fun t : Fin r => s < t ∧ (f t).isLeft = true).card := by
  let S1 := Finset.univ.filter fun p : Fin r × Fin r =>
    p.2 < p.1 ∧ (f p.1).isLeft = true ∧ ((updateLeft g' s hs ey).1 p.2).isLeft = true
  let S0 := Finset.univ.filter fun p : Fin r × Fin r =>
    p.2 < p.1 ∧ (f p.1).isLeft = true ∧ (g'.1 p.2).isLeft = true
  let Snew := Finset.univ.filter fun p : Fin r × Fin r =>
    p.2 = s ∧ s < p.1 ∧ (f p.1).isLeft = true
  have hpart : S1 = S0 ∪ Snew := by
    ext ⟨a, b⟩
    simp only [S1, S0, Snew, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hb : b = s
    · subst hb; simp [updateLeft, hs]
    · simp [updateLeft, hb]
  have hdisj : Disjoint S0 Snew := by
    rw [Finset.disjoint_left]; intro ⟨a, b⟩ h0 hn
    simp only [S0, Snew, Finset.mem_filter] at h0 hn
    rw [hn.2.1] at h0; exact hs h0.2.2.2
  have hcard_new : Snew.card = (Finset.univ.filter fun t : Fin r => s < t ∧ (f t).isLeft = true).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro ⟨a, b⟩ h; simp only [Snew, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢; exact h.2
    · intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [Snew, Finset.mem_filter] at h1 h2
      exact Prod.ext heq (h1.2.1.trans h2.2.1.symm)
    · intro t ht; refine ⟨(t, s), ?_, rfl⟩
      simp only [Snew, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht
  change S1.card = S0.card + _
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard_new]
private lemma leftRank_split_of_prod_ne_zero {E V : Type} [DecidableEq E] [DecidableEq V] {r : ℕ}
    (θ : V → L) (f g h : Fin r → E ⊕ V) (s : Fin r)
    (hne : (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f t) (g t) (h t)) ≠ 0) :
    leftRank (leftPos h) s =
      (Finset.univ.filter fun t : Fin r => t < s ∧ (f t).isLeft = true).card +
      (Finset.univ.filter fun t : Fin r => t < s ∧ (g t).isLeft = true).card := by
  have hall : ∀ t : Fin r, t ≠ s → Bcoeff L θ (f t) (g t) (h t) ≠ 0 := fun t ht hz =>
    hne (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩) hz)
  let A := Finset.univ.filter fun t : Fin r => t < s ∧ (f t).isLeft = true
  let B := Finset.univ.filter fun t : Fin r => t < s ∧ (g t).isLeft = true
  have hunion : (leftPos h).filter (· < s) = A ∪ B := by
    ext t
    simp only [leftPos, A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hts : t < s
    · have htne : t ≠ s := ne_of_lt hts
      have hiff := (Bcoeff_left_iff L θ (f t) (g t) (h t) (hall t htne)).1
      simp only [hts, true_and, and_true]; exact hiff
    · simp [hts]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro t hA hB
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hA hB
    exact (Bcoeff_left_iff L θ (f t) (g t) (h t) (hall t (ne_of_lt hA.1))).2 ⟨hA.2, hB.2⟩
  change ((leftPos h).filter (· < s)).card = A.card + B.card
  rw [hunion, Finset.card_union_of_disjoint hdisj]
theorem diffT_pairT_univ {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : Matrix V E L) (θ : V → L) (hθφ : ∀ e : E, ∑ v : V, θ v * φ v e = 0)
    (r j i k : ℕ) (hk : k + 1 = i + j) (u : TMod L E V r j) (v : TMod L E V r i)
    (h : TIdx E V r k) :
    diffT L φ r k (hk ▸ pairT L θ r j i u v) h =
    (match _hj : j, u with
      | 0, _ => (0 : L)
      | j' + 1, u =>
        pairT L θ r j' i (diffT L φ r j' u) v ⟨h.1, by omega⟩) +
    ((-1 : L) ^ j) *
      (match _hi : i, v with
        | 0, _ => (0 : L)
        | i' + 1, v =>
          pairT L θ r j i' u (diffT L φ r i' v) ⟨h.1, by omega⟩) := by
  have hcast : ∀ {n m : ℕ} (hnm : n = m) (w : TMod L E V r m) (q : TIdx E V r n),
      (hnm ▸ w) q = w ⟨q.1, hnm ▸ q.2⟩ := by
    intro n m hnm; subst hnm; intro w q; rfl
  have hL_expand : diffT L φ r k (hk ▸ pairT L θ r j i u v) h =
      ∑ f : TIdx E V r j, ∑ g : TIdx E V r i, ∑ s : Fin r,
        (interleaveSign L f.1 g.1 *
          ((-1 : L) ^ leftRank (leftPos h.1) s) *
          (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t)) *
          (match h.1 s with
            | Sum.inl _ => (0 : L)
            | Sum.inr vz => ∑ e : E, φ vz e * Bcoeff L θ (f.1 s) (g.1 s) (Sum.inl e))) *
        u f * v g := by
    change ∑ s : Fin r, (match hs : h.1 s with
      | Sum.inl _ => (0 : L)
      | Sum.inr vz => ((-1 : L) ^ leftRank (leftPos h.1) s) *
          ∑ e : E, φ vz e * (hk ▸ pairT L θ r j i u v) (updateLeft h s (by rw [hs]; simp) e)) = _
    have hstep : ∀ s : Fin r,
        (match hs : h.1 s with
          | Sum.inl _ => (0 : L)
          | Sum.inr vz => ((-1 : L) ^ leftRank (leftPos h.1) s) *
              ∑ e : E, φ vz e * (hk ▸ pairT L θ r j i u v) (updateLeft h s (by rw [hs]; simp) e)) =
        ∑ f : TIdx E V r j, ∑ g : TIdx E V r i,
          (interleaveSign L f.1 g.1 *
            ((-1 : L) ^ leftRank (leftPos h.1) s) *
            (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t)) *
            (match h.1 s with
              | Sum.inl _ => (0 : L)
              | Sum.inr vz => ∑ e : E, φ vz e * Bcoeff L θ (f.1 s) (g.1 s) (Sum.inl e))) *
          u f * v g := by
      intro s
      split
      · rename_i e hs; simp [hs]
      · rename_i vz hs
        simp only [hs, hcast hk, pairT, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hterm : ∀ e : E,
            ((-1 : L) ^ leftRank (leftPos h.1) s) *
              (φ vz e * (interleaveSign L f.1 g.1 *
                (∏ t : Fin r, Bcoeff L θ (f.1 t) (g.1 t) ((updateLeft h s (by rw [hs]; simp) e).1 t)) *
                u f * v g)) =
            (interleaveSign L f.1 g.1 * ((-1 : L) ^ leftRank (leftPos h.1) s) *
              (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t)) *
              (φ vz e * Bcoeff L θ (f.1 s) (g.1 s) (Sum.inl e))) * u f * v g := by
          intro e
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
          have hsame : (updateLeft h s (by rw [hs]; simp) e).1 s = Sum.inl e := by simp [updateLeft]
          have hoth : (∏ t ∈ Finset.univ.erase s,
              Bcoeff L θ (f.1 t) (g.1 t) ((updateLeft h s (by rw [hs]; simp) e).1 t)) =
              ∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t) :=
            Finset.prod_congr rfl fun t ht => by simp [updateLeft, Finset.ne_of_mem_erase ht]
          rw [hsame, hoth]; ring
        simp_rw [hterm]
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_comm
  have hT1_expand :
      (match hj : j, u with
        | 0, _ => (0 : L)
        | j' + 1, u => pairT L θ r j' i (diffT L φ r j' u) v ⟨h.1, by omega⟩) =
      ∑ f : TIdx E V r j, ∑ g : TIdx E V r i, ∑ s : Fin r,
        (interleaveSign L f.1 g.1 *
          ((-1 : L) ^ leftRank (leftPos h.1) s) *
          (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t)) *
          (match f.1 s with
            | Sum.inl ex => ∑ vx : V, φ vx ex * Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s)
            | Sum.inr _ => (0 : L))) *
        u f * v g := by
    cases j with
    | zero =>
      symm; refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ =>
        Finset.sum_eq_zero fun s _ => ?_
      cases hf : f.1 s with
      | inr _ => simp
      | inl _ =>
        have hpos : 0 < (leftPos f.1).card := Finset.card_pos.mpr ⟨s, by simp [leftPos, hf]⟩
        have := f.2; omega
    | succ j' =>
      dsimp only [pairT]
      rw [Finset.sum_comm]
      symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hexp : ∀ f' : TIdx E V r j',
          interleaveSign L f'.1 g.1 * (∏ t : Fin r, Bcoeff L θ (f'.1 t) (g.1 t) (h.1 t)) *
            diffT L φ r j' u f' * v g =
          ∑ s : Fin r, match hs : f'.1 s with
            | Sum.inl _ => (0 : L)
            | Sum.inr vx => ∑ ex : E,
                (interleaveSign L (updateLeft f' s (by rw [hs]; simp) ex).1 g.1 *
                  ((-1 : L) ^ leftRank (leftPos h.1) s) *
                  (∏ t ∈ Finset.univ.erase s, Bcoeff L θ ((updateLeft f' s (by rw [hs]; simp) ex).1 t) (g.1 t) (h.1 t)) *
                  (φ vx ex * Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s))) *
                u (updateLeft f' s (by rw [hs]; simp) ex) * v g := by
        intro f'
        change _ * (∑ s : Fin r, match hs : f'.1 s with
          | Sum.inl _ => (0 : L)
          | Sum.inr vx => ((-1 : L) ^ leftRank (leftPos f'.1) s) *
              ∑ ex : E, φ vx ex * u (updateLeft f' s (by rw [hs]; simp) ex)) * v g = _
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        split
        · rename_i _ hs; simp
        · rename_i vx hs
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ex _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
          have hBc : Bcoeff L θ (f'.1 s) (g.1 s) (h.1 s) = Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s) := by rw [hs]
          rw [hBc]
          have hoth : (∏ t ∈ Finset.univ.erase s,
              Bcoeff L θ ((updateLeft f' s (by rw [hs]; simp) ex).1 t) (g.1 t) (h.1 t)) =
              ∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f'.1 t) (g.1 t) (h.1 t) :=
            Finset.prod_congr rfl fun t ht => by simp [updateLeft, Finset.ne_of_mem_erase ht]
          rw [hoth]
          by_cases hprod0 : (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f'.1 t) (g.1 t) (h.1 t)) = 0
          · simp [hprod0]
          · have hlr := leftRank_split_of_prod_ne_zero L θ f'.1 g.1 h.1 s hprod0
            have hic := interleaveCount_updateLeft_left f' s (by rw [hs]; simp) ex g.1
            have hlf : leftRank (leftPos f'.1) s =
                (Finset.univ.filter fun t : Fin r => t < s ∧ (f'.1 t).isLeft = true).card := by
              dsimp only [leftRank]; congr 1; ext t; simp [leftPos, and_comm]
            dsimp only [interleaveSign]
            rw [hic, hlr, ← hlf, pow_add, pow_add]
            have hsq : ((-1 : L) ^ (Finset.univ.filter fun t : Fin r => t < s ∧ (g.1 t).isLeft = true).card) *
                ((-1 : L) ^ (Finset.univ.filter fun t : Fin r => t < s ∧ (g.1 t).isLeft = true).card) = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            calc (-1 : L) ^ interleaveCount f'.1 g.1 *
                  (Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s) *
                    ∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f'.1 t) (g.1 t) (h.1 t)) *
                  ((-1 : L) ^ leftRank (leftPos f'.1) s *
                    (φ vx ex * u (updateLeft f' s (by rw [hs]; simp) ex))) * v g
                = (-1 : L) ^ interleaveCount f'.1 g.1 *
                  (((-1 : L) ^ (Finset.univ.filter fun t : Fin r => t < s ∧ (g.1 t).isLeft = true).card) *
                   ((-1 : L) ^ (Finset.univ.filter fun t : Fin r => t < s ∧ (g.1 t).isLeft = true).card)) *
                  ((-1 : L) ^ leftRank (leftPos f'.1) s) *
                  (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f'.1 t) (g.1 t) (h.1 t)) *
                  (φ vx ex * Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s)) *
                  u (updateLeft f' s (by rw [hs]; simp) ex) * v g := by rw [hsq]; ring
              _ = _ := by ring
      symm
      simp_rw [hexp]
      rw [Finset.sum_comm]
      symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      symm
      have hre' := sum_updateLeft_reindex L s (fun (f : TIdx E V r (j' + 1)) (vx : V) (ex : E) =>
        (interleaveSign L f.1 g.1 * ((-1 : L) ^ leftRank (leftPos h.1) s) *
          (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t)) *
          (φ vx ex * Bcoeff L θ (Sum.inr vx) (g.1 s) (h.1 s))) * u f * v g)
      rw [hre']
      refine Finset.sum_congr rfl fun f _ => ?_
      cases hf : f.1 s with
      | inr _ => simp
      | inl ex =>
        simp only [Finset.mul_sum, Finset.sum_mul]
  have hT2_expand :
      ((-1 : L) ^ j) *
        (match hi : i, v with
          | 0, _ => (0 : L)
          | i' + 1, v => pairT L θ r j i' u (diffT L φ r i' v) ⟨h.1, by omega⟩) =
      ∑ f : TIdx E V r j, ∑ g : TIdx E V r i, ∑ s : Fin r,
        (interleaveSign L f.1 g.1 *
          ((-1 : L) ^ leftRank (leftPos h.1) s) *
          (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t)) *
          ((if (f.1 s).isLeft then (-1 : L) else 1) *
            (match g.1 s with
              | Sum.inl ey => ∑ vy : V, φ vy ey * Bcoeff L θ (f.1 s) (Sum.inr vy) (h.1 s)
              | Sum.inr _ => (0 : L)))) *
        u f * v g := by
    cases i with
    | zero =>
      rw [mul_zero]; symm
      refine Finset.sum_eq_zero fun f _ => Finset.sum_eq_zero fun g _ =>
        Finset.sum_eq_zero fun s _ => ?_
      cases hg : g.1 s with
      | inr _ => simp
      | inl _ =>
        have hpos : 0 < (leftPos g.1).card := Finset.card_pos.mpr ⟨s, by simp [leftPos, hg]⟩
        have := g.2; omega
    | succ i' =>
      dsimp only [pairT]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.mul_sum]
      have hexp : ∀ g' : TIdx E V r i',
          ((-1 : L) ^ j) *
            (interleaveSign L f.1 g'.1 * (∏ t : Fin r, Bcoeff L θ (f.1 t) (g'.1 t) (h.1 t)) *
              u f * diffT L φ r i' v g') =
          ∑ s : Fin r, match hs : g'.1 s with
            | Sum.inl _ => (0 : L)
            | Sum.inr vy => ∑ ey : E,
                (interleaveSign L f.1 (updateLeft g' s (by rw [hs]; simp) ey).1 *
                  ((-1 : L) ^ leftRank (leftPos h.1) s) *
                  (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f.1 t) ((updateLeft g' s (by rw [hs]; simp) ey).1 t) (h.1 t)) *
                  ((if (f.1 s).isLeft then (-1 : L) else 1) * (φ vy ey * Bcoeff L θ (f.1 s) (Sum.inr vy) (h.1 s)))) *
                u f * v (updateLeft g' s (by rw [hs]; simp) ey) := by
        intro g'
        change _ * (_ * (∑ s : Fin r, match hs : g'.1 s with
          | Sum.inl _ => (0 : L)
          | Sum.inr vy => ((-1 : L) ^ leftRank (leftPos g'.1) s) *
              ∑ ey : E, φ vy ey * v (updateLeft g' s (by rw [hs]; simp) ey))) = _
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        split
        · rename_i _ hs; simp
        · rename_i vy hs
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ey _ => ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
          have hBc : Bcoeff L θ (f.1 s) (g'.1 s) (h.1 s) = Bcoeff L θ (f.1 s) (Sum.inr vy) (h.1 s) := by rw [hs]
          rw [hBc]
          have hoth : (∏ t ∈ Finset.univ.erase s,
              Bcoeff L θ (f.1 t) ((updateLeft g' s (by rw [hs]; simp) ey).1 t) (h.1 t)) =
              ∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f.1 t) (g'.1 t) (h.1 t) :=
            Finset.prod_congr rfl fun t ht => by simp [updateLeft, Finset.ne_of_mem_erase ht]
          rw [hoth]
          by_cases hprod0 : (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f.1 t) (g'.1 t) (h.1 t)) = 0
          · simp [hprod0]
          · have hlr := leftRank_split_of_prod_ne_zero L θ f.1 g'.1 h.1 s hprod0
            have hic := interleaveCount_updateLeft_right f.1 g' s (by rw [hs]; simp) ey
            have hlg : leftRank (leftPos g'.1) s =
                (Finset.univ.filter fun t : Fin r => t < s ∧ (g'.1 t).isLeft = true).card := by
              dsimp only [leftRank]; congr 1; ext t; simp [leftPos, and_comm]
            let FL := Finset.univ.filter fun t : Fin r => t < s ∧ (f.1 t).isLeft = true
            let FR := Finset.univ.filter fun t : Fin r => s < t ∧ (f.1 t).isLeft = true
            have hFLR_disj : Disjoint FL FR := by
              rw [Finset.disjoint_left]; intro t h1 h2
              simp only [FL, FR, Finset.mem_filter] at h1 h2; exact lt_asymm h1.2.1 h2.2.1
            have hsign_f : ((-1 : L) ^ j) =
                ((-1 : L) ^ FR.card) * ((-1 : L) ^ FL.card) * (if (f.1 s).isLeft then (-1 : L) else 1) := by
              have hcard_f : (leftPos f.1).card = j := f.2
              by_cases hfs : (f.1 s).isLeft = true
              · have hunion : leftPos f.1 = insert s (FL ∪ FR) := by
                  ext t; simp only [leftPos, FL, FR, Finset.mem_insert, Finset.mem_union,
                    Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases lt_trichotomy t s with hlt | rfl | hgt
                  · simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
                  · simp [hfs]
                  · simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]
                have hnot : s ∉ FL ∪ FR := by
                  simp [FL, FR]
                have hj_eq : j = (FR.card + FL.card) + 1 := by
                  rw [← hcard_f, hunion, Finset.card_insert_of_notMem hnot,
                    Finset.card_union_of_disjoint hFLR_disj]; omega
                conv_lhs => rw [hj_eq]
                rw [hfs, if_pos rfl, pow_succ, pow_add]
              · have hunion : leftPos f.1 = FL ∪ FR := by
                  ext t; simp only [leftPos, FL, FR, Finset.mem_union,
                    Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases lt_trichotomy t s with hlt | rfl | hgt
                  · simp [hlt, not_lt.mpr (le_of_lt hlt)]
                  · simp [hfs]
                  · simp [hgt, not_lt.mpr (le_of_lt hgt)]
                have hj_eq : j = FR.card + FL.card := by
                  rw [← hcard_f, hunion, Finset.card_union_of_disjoint hFLR_disj]; omega
                conv_lhs => rw [hj_eq]
                rw [if_neg hfs, mul_one, pow_add]
            dsimp only [interleaveSign]
            rw [hic, hlr, ← hlg, pow_add, pow_add]
            have hsign_f' : ((-1 : L) ^ j) =
                ((-1 : L) ^ (Finset.univ.filter fun t : Fin r => s < t ∧ (f.1 t).isLeft = true).card) *
                ((-1 : L) ^ (Finset.univ.filter fun t : Fin r => t < s ∧ (f.1 t).isLeft = true).card) *
                (if (f.1 s).isLeft then (-1 : L) else 1) := hsign_f
            rw [hsign_f']; ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      symm; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      symm
      have hre' := sum_updateLeft_reindex L s (fun (g : TIdx E V r (i' + 1)) (vy : V) (ey : E) =>
        (interleaveSign L f.1 g.1 * ((-1 : L) ^ leftRank (leftPos h.1) s) *
          (∏ t ∈ Finset.univ.erase s, Bcoeff L θ (f.1 t) (g.1 t) (h.1 t)) *
          ((if (f.1 s).isLeft then (-1 : L) else 1) * (φ vy ey * Bcoeff L θ (f.1 s) (Sum.inr vy) (h.1 s)))) *
        u f * v g)
      rw [hre']
      refine Finset.sum_congr rfl fun g _ => ?_
      cases hg : g.1 s with
      | inr _ => simp
      | inl ey =>
        simp only [Finset.mul_sum, Finset.sum_mul]
  have hT1_m : (match hj : j, u, hk with
        | 0, _, _ => (0 : L)
        | j' + 1, u, _ => pairT L θ r j' i (diffT L φ r j' u) v ⟨h.1, by omega⟩) =
      (match hj : j, u with
        | 0, _ => (0 : L)
        | j' + 1, u => pairT L θ r j' i (diffT L φ r j' u) v ⟨h.1, by omega⟩) := by
    cases j <;> rfl
  have hT2_m : (match hi : i, v, hk with
        | 0, _, _ => (0 : L)
        | i' + 1, v, _ => pairT L θ r j i' u (diffT L φ r i' v) ⟨h.1, by omega⟩) =
      (match hi : i, v with
        | 0, _ => (0 : L)
        | i' + 1, v => pairT L θ r j i' u (diffT L φ r i' v) ⟨h.1, by omega⟩) := by
    cases i <;> rfl
  rw [hL_expand, hT1_m, hT2_m, hT1_expand, hT2_expand, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hslot := Bcoeff_leibniz_slot L φ θ hθφ (f.1 s) (g.1 s) (h.1 s)
  rw [hslot]; ring
def topIdx (n : ℕ) : TIdx (Fin n) Unit n n :=
  ⟨fun t => Sum.inl t, by simp [leftPos]⟩
def topFun {n : ℕ} (f : TIdx (Fin n) Unit n n) : Fin n → Fin n := fun t =>
  match hf : f.1 t with
  | Sum.inl e => e
  | Sum.inr _ =>
    have hlt : (leftPos f.1).card < Fintype.card (Fin n) :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => by
          have ht : t ∈ leftPos f.1 := h ▸ Finset.mem_univ t
          simp [leftPos, hf] at ht⟩)
    (by rw [Fintype.card_fin, f.2] at hlt; omega : False).elim
lemma topFun_spec {n : ℕ} (f : TIdx (Fin n) Unit n n) (t : Fin n) :
    f.1 t = Sum.inl (topFun f t) := by
  dsimp only [topFun]
  split
  · rename_i e hf; exact hf
  · rename_i _ hf
    have hlt : (leftPos f.1).card < Fintype.card (Fin n) :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => by
          have ht : t ∈ leftPos f.1 := h ▸ Finset.mem_univ t
          simp [leftPos, hf] at ht⟩)
    rw [Fintype.card_fin, f.2] at hlt; omega
lemma koszulSignSet_top {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : (leftPos (topIdx n).1).card = n) :
    koszulSignSet σ (leftPos (topIdx n).1) h = Equiv.Perm.sign σ := by
  have huniv : leftPos (topIdx n).1 = Finset.univ := by ext t; simp [leftPos, topIdx]
  have hmap : (leftPos (topIdx n).1).map σ.toEmbedding = Finset.univ := by
    rw [huniv]; ext t; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨σ⁻¹ t, by simp⟩
  have hord_univ : ∀ (S : Finset (Fin n)) (hS : S.card = n) (hU : S = Finset.univ) (t : Fin n),
      (S.orderIsoOfFin hS t : Fin n) = t := by
    intro S hS hU t
    subst hU
    have heq := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n))) (h := hS)
      (f := RelEmbedding.refl (· ≤ ·)) (fun _ => Finset.mem_univ _) (fun _ _ h => h)
    exact (congrFun heq t).symm
  have hperm : koszulPermSet σ (leftPos (topIdx n).1) h = σ := by
    apply Equiv.Perm.ext; intro t
    have hsp := koszulPermSet_spec σ (leftPos (topIdx n).1) h t
    rw [hord_univ _ _ hmap, hord_univ _ _ huniv] at hsp
    exact hsp
  rw [koszulSignSet, hperm]
noncomputable def topGenSym (n : ℕ) : SymMod L (Fin n) Unit n n :=
  ⟨fun f => if h : Function.Bijective (topFun f) then unitSign L (Equiv.Perm.sign (Equiv.ofBijective (topFun f) h)) else 0,
   by
     intro σ; funext f
     dsimp only [permT, LinearMap.coe_mk, AddHom.coe_mk]
     have htop_left : leftPos f.1 = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin, f.2])
     have htop_eq : leftPos f.1 = leftPos (topIdx n).1 := by
       rw [htop_left]; ext t; simp [leftPos, topIdx]
     have hks : koszulSignSet σ⁻¹ (leftPos f.1) f.2 = Equiv.Perm.sign σ⁻¹ := by
       have hgen : ∀ (S : Finset (Fin n)) (hS : S.card = n), S = leftPos (topIdx n).1 →
           koszulSignSet σ⁻¹ S hS = Equiv.Perm.sign σ⁻¹ := by
         intro S hS hEq; subst hEq; exact koszulSignSet_top σ⁻¹ hS
       exact hgen (leftPos f.1) f.2 htop_eq
     rw [hks, Equiv.Perm.sign_inv]
     have htf : topFun (permAct σ⁻¹ f) = topFun f ∘ σ := by
       funext t
       have h1 := topFun_spec (permAct σ⁻¹ f) t
       have h2 := topFun_spec f (σ t)
       change f.1 (σ t) = Sum.inl (topFun (permAct σ⁻¹ f) t) at h1
       rw [h2] at h1; exact (Sum.inl.inj h1).symm
     by_cases hb : Function.Bijective (topFun f)
     · have hb' : Function.Bijective (topFun (permAct σ⁻¹ f)) := by
         rw [htf]; exact hb.comp σ.bijective
       rw [dif_pos hb, dif_pos hb']
       have hperm_eq : Equiv.ofBijective (topFun (permAct σ⁻¹ f)) hb' =
           (Equiv.ofBijective (topFun f) hb) * σ := by
         apply Equiv.Perm.ext; intro t; simp [htf, Equiv.Perm.mul_apply]
       rw [hperm_eq, map_mul, mul_comm (Equiv.Perm.sign _),
         unitSign_mul, ← mul_assoc, ← unitSign_mul]
       have hsq : Equiv.Perm.sign σ * Equiv.Perm.sign σ = 1 := Int.units_mul_self _
       rw [hsq, unitSign_one, one_mul]
     · have hb' : ¬ Function.Bijective (topFun (permAct σ⁻¹ f)) := by
         intro h; apply hb
         rw [htf] at h
         have : topFun f = (topFun f ∘ ⇑σ) ∘ ⇑σ⁻¹ := by funext t; simp
         rw [this]; exact h.comp σ⁻¹.bijective
       rw [dif_neg hb, dif_neg hb', mul_zero]⟩
lemma topGenSym_topIdx (n : ℕ) : (topGenSym L n).1 (topIdx n) = 1 := by
  have hb : Function.Bijective (topFun (topIdx n)) := by
    have : topFun (topIdx n) = id := by
      funext t; have := topFun_spec (topIdx n) t; exact (Sum.inl.inj this).symm
    rw [this]; exact Function.bijective_id
  change (if h : Function.Bijective (topFun (topIdx n)) then _ else 0) = 1
  rw [dif_pos hb]
  have hid : Equiv.ofBijective (topFun (topIdx n)) hb = 1 := by
    apply Equiv.Perm.ext; intro t
    change topFun (topIdx n) t = t
    have := topFun_spec (topIdx n) t; exact (Sum.inl.inj this).symm
  rw [hid, map_one, unitSign_one]
lemma eq_smul_topGenSym [Algebra ℂ L] (n : ℕ) (u : SymMod L (Fin n) Unit n n) :
    u = u.1 (topIdx n) • topGenSym L n := by
  apply Subtype.ext; funext f
  change u.1 f = u.1 (topIdx n) * (topGenSym L n).1 f
  by_cases hb : Function.Bijective (topFun f)
  · let π : Equiv.Perm (Fin n) := Equiv.ofBijective (topFun f) hb
    have hf_eq : f = permAct π⁻¹ (topIdx n) := by
      apply Subtype.ext; funext t
      exact topFun_spec f t
    have hperm := congrFun (u.2 π) (topIdx n)
    dsimp only [permT, LinearMap.coe_mk, AddHom.coe_mk] at hperm
    rw [koszulSignSet_top, Equiv.Perm.sign_inv, ← hf_eq] at hperm
    have hu : u.1 f = unitSign L (Equiv.Perm.sign π) * u.1 (topIdx n) := by
      have hmul := congrArg (unitSign L (Equiv.Perm.sign π) * ·) hperm
      rw [← mul_assoc, ← unitSign_mul, Int.units_mul_self, unitSign_one, one_mul] at hmul
      exact hmul
    rw [hu]
    change _ = u.1 (topIdx n) * (if h : Function.Bijective (topFun f) then unitSign L (Equiv.Perm.sign (Equiv.ofBijective (topFun f) h)) else 0)
    rw [dif_pos hb, mul_comm]
  · 
    have hnotinj : ¬ Function.Injective (topFun f) := fun hi => hb (Finite.injective_iff_bijective.mp hi)
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨t₁, t₂, heq, hne⟩ := hnotinj
    let τ : Equiv.Perm (Fin n) := Equiv.swap t₁ t₂
    have hfix : permAct τ⁻¹ f = f := by
      apply Subtype.ext; funext t
      change f.1 (τ t) = f.1 t
      rw [topFun_spec f (τ t), topFun_spec f t]
      by_cases h1 : t = t₁
      · subst h1; simp [τ, heq]
      · by_cases h2 : t = t₂
        · subst h2; simp [τ, heq]
        · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hperm := congrFun (u.2 τ) f
    dsimp only [permT, LinearMap.coe_mk, AddHom.coe_mk] at hperm
    have htop_left : leftPos f.1 = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin, f.2])
    have htop_eq : leftPos f.1 = leftPos (topIdx n).1 := by
      rw [htop_left]; ext t; simp [leftPos, topIdx]
    have hks : koszulSignSet τ⁻¹ (leftPos f.1) f.2 = Equiv.Perm.sign τ⁻¹ := by
      have hgen : ∀ (S : Finset (Fin n)) (hS : S.card = n), S = leftPos (topIdx n).1 →
          koszulSignSet τ⁻¹ S hS = Equiv.Perm.sign τ⁻¹ := by
        intro S hS hEq; subst hEq; exact koszulSignSet_top τ⁻¹ hS
      exact hgen (leftPos f.1) f.2 htop_eq
    rw [hks, hfix, Equiv.Perm.sign_inv, Equiv.Perm.sign_swap hne, unitSign_neg_one, neg_one_mul] at hperm
    have h2u : (2 : L) * u.1 f = 0 := by
      calc (2 : L) * u.1 f = u.1 f + u.1 f := two_mul _
        _ = (-u.1 f) + u.1 f := congrArg (· + u.1 f) hperm.symm
        _ = 0 := neg_add_cancel _
    have hu0 : u.1 f = 0 := by
      have hinv := congrArg (algebraMap ℂ L (2⁻¹ : ℂ) * ·) h2u
      simp only [mul_zero] at hinv
      have h2eq : (2 : L) = algebraMap ℂ L (2 : ℂ) := by rw [map_ofNat]
      rw [h2eq, ← mul_assoc, ← map_mul] at hinv
      norm_num at hinv
      exact hinv
    change u.1 f = u.1 (topIdx n) * (if h : Function.Bijective (topFun f) then _ else 0)
    rw [hu0, dif_neg hb, mul_zero]
theorem pairSym_split_bijective [Algebra ℂ L] (n j i : ℕ) (hij : i + j = n) :
    Function.Bijective
      ({ toFun := fun u =>
          { toFun := fun v => (pairSym L (fun _ => (1 : L)) n j i u v).1 ⟨(topIdx n).1, by rw [hij]; exact (topIdx n).2⟩
            map_add' := fun v₁ v₂ => by rw [map_add]; rfl
            map_smul' := fun c v => by rw [map_smul]; rfl }
         map_add' := fun u₁ u₂ => LinearMap.ext fun v => by rw [map_add, LinearMap.add_apply]; rfl
         map_smul' := fun c u => LinearMap.ext fun v => by rw [map_smul, LinearMap.smul_apply]; rfl } :
        SymMod L (Fin n) Unit n j →ₗ[L] Module.Dual L (SymMod L (Fin n) Unit n i)) := by
  let indT : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → TIdx (Fin n) Unit n k :=
    fun k S hS => ⟨fun t => if t ∈ S then Sum.inl t else Sum.inr (), by
      have : leftPos (fun t : Fin n => if t ∈ S then (Sum.inl t : Fin n ⊕ Unit) else Sum.inr ()) = S := by
        ext t; simp [leftPos]; split_ifs <;> simp_all
      rw [this, hS]⟩
  let powJ : Finset (Finset (Fin n)) := Finset.univ.filter fun S : Finset (Fin n) => S.card = j
  let signS : ∀ S ∈ powJ, L := fun S hS =>
    ((-1 : L) ^ i) * interleaveSign L (indT j S (Finset.mem_filter.mp hS).2).1
      (indT i Sᶜ (by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp hS).2]; omega)).1
  have hsignS_sq : ∀ S (hS : S ∈ powJ), signS S hS * signS S hS = 1 := fun S hS => by
    dsimp only [signS, interleaveSign]
    have hpow_sq : ∀ m : ℕ, ((-1 : L) ^ m) * ((-1 : L) ^ m) = 1 := fun m => by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    set c := interleaveCount (indT j S (Finset.mem_filter.mp hS).2).1
      (indT i Sᶜ (by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp hS).2]; omega)).1
    calc ((-1 : L) ^ i * (-1 : L) ^ c) * ((-1 : L) ^ i * (-1 : L) ^ c)
        = ((-1 : L) ^ i * (-1 : L) ^ i) * ((-1 : L) ^ c * (-1 : L) ^ c) := by ring
      _ = 1 := by rw [hpow_sq i, hpow_sq c, mul_one]
  have hpair_eval : ∀ (u : SymMod L (Fin n) Unit n j) (v : SymMod L (Fin n) Unit n i),
      (pairSym L (fun _ => (1 : L)) n j i u v).1 ⟨(topIdx n).1, by rw [hij]; exact (topIdx n).2⟩ =
        ∑ S ∈ powJ.attach, signS S.1 S.2 *
          u.1 (indT j S.1 (Finset.mem_filter.mp S.2).2) *
          v.1 (indT i S.1ᶜ (by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp S.2).2]; omega)) := by
    intro u v
    change ∑ f : TIdx (Fin n) Unit n j, ∑ g : TIdx (Fin n) Unit n i,
        interleaveSign L f.1 g.1 *
          (∏ t : Fin n, Bcoeff L (fun _ => (1 : L)) (f.1 t) (g.1 t) (Sum.inl t)) *
          u.1 f * v.1 g = _
    have hprod_char : ∀ (f : TIdx (Fin n) Unit n j) (g : TIdx (Fin n) Unit n i),
        (∏ t : Fin n, Bcoeff L (fun _ => (1 : L)) (f.1 t) (g.1 t) (Sum.inl t)) =
          if f = indT j (leftPos f.1) f.2 ∧
             g = indT i (leftPos f.1)ᶜ (by rw [Finset.card_compl, Fintype.card_fin, f.2]; omega)
          then (-1 : L) ^ i else 0 := by
      intro f g
      by_cases hfg : f = indT j (leftPos f.1) f.2 ∧
          g = indT i (leftPos f.1)ᶜ (by rw [Finset.card_compl, Fintype.card_fin, f.2]; omega)
      · rw [if_pos hfg]
        rcases hfg with ⟨hf, hg⟩
        have hterm : ∀ t : Fin n,
            Bcoeff L (fun _ => (1 : L)) (f.1 t) (g.1 t) (Sum.inl t) =
              if t ∈ (leftPos f.1)ᶜ then (-1 : L) else 1 := fun t => by
          have hft : f.1 t = if t ∈ leftPos f.1 then Sum.inl t else Sum.inr () := by
            simpa [indT] using congrFun (congrArg Subtype.val hf) t
          have hgt : g.1 t = if t ∈ (leftPos f.1)ᶜ then Sum.inl t else Sum.inr () := by
            simpa [indT] using congrFun (congrArg Subtype.val hg) t
          by_cases ht : t ∈ leftPos f.1
          · rw [hft, hgt, if_pos ht, if_neg (by simp [ht])]; simp [Bcoeff, ht]
          · rw [hft, hgt, if_neg ht, if_pos (by simp [ht])]; simp [Bcoeff, ht]
        simp_rw [hterm, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        have hc : (Finset.univ.filter (· ∈ (leftPos f.1)ᶜ)).card = i := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_compl, Fintype.card_fin, f.2]; omega
        rw [hc]
      · rw [if_neg hfg]
        by_contra hne
        apply hfg
        have hall : ∀ t : Fin n, Bcoeff L (fun _ => (1 : L)) (f.1 t) (g.1 t) (Sum.inl t) ≠ 0 :=
          fun t ht => hne (Finset.prod_eq_zero (Finset.mem_univ t) ht)
        constructor
        · apply Subtype.ext; funext t
          have h := hall t
          cases hft : f.1 t with
          | inl e =>
            cases hgt : g.1 t with
            | inl _ => simp [Bcoeff, hft, hgt] at h
            | inr _ =>
              have het : e = t := by
                by_contra hc; apply h; simp [Bcoeff, hft, hgt, Ne.symm hc]
              simp [indT, leftPos, hft, het]
          | inr u₀ =>
            cases u₀; simp [indT, leftPos, hft]
        · apply Subtype.ext; funext t
          have h := hall t
          cases hft : f.1 t with
          | inl e =>
            cases hgt : g.1 t with
            | inl _ => simp [Bcoeff, hft, hgt] at h
            | inr u₀ => cases u₀; simp [indT, leftPos, hft]
          | inr u₀ =>
            cases hgt : g.1 t with
            | inl e =>
              have het : e = t := by
                by_contra hc; apply h; simp [Bcoeff, hft, hgt, Ne.symm hc]
              simp [indT, leftPos, hft, het]
            | inr _ => simp [Bcoeff, hft, hgt] at h
    simp_rw [hprod_char]
    have hinner : ∀ f : TIdx (Fin n) Unit n j,
        (∑ g : TIdx (Fin n) Unit n i,
          interleaveSign L f.1 g.1 *
            (if f = indT j (leftPos f.1) f.2 ∧
                g = indT i (leftPos f.1)ᶜ (by rw [Finset.card_compl, Fintype.card_fin, f.2]; omega)
             then (-1 : L) ^ i else 0) * u.1 f * v.1 g) =
        if f = indT j (leftPos f.1) f.2 then
          ((-1 : L) ^ i) *
            interleaveSign L f.1 (indT i (leftPos f.1)ᶜ (by rw [Finset.card_compl, Fintype.card_fin, f.2]; omega)).1 *
            u.1 f * v.1 (indT i (leftPos f.1)ᶜ (by rw [Finset.card_compl, Fintype.card_fin, f.2]; omega))
        else 0 := by
      intro f
      by_cases hf : f = indT j (leftPos f.1) f.2
      · rw [if_pos hf]
        rw [Finset.sum_eq_single (indT i (leftPos f.1)ᶜ (by rw [Finset.card_compl, Fintype.card_fin, f.2]; omega))]
        · rw [if_pos ⟨hf, rfl⟩]; ring
        · intro g _ hne; rw [if_neg (fun hc => hne hc.2)]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hf]
        refine Finset.sum_eq_zero fun g _ => by rw [if_neg (fun hc => hf hc.1)]; ring
    simp_rw [hinner]
    have hind_left : ∀ (k : ℕ) (S : Finset (Fin n)) (hS : S.card = k),
        leftPos (indT k S hS).1 = S := fun k S hS => by
      ext t; simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and]
      dsimp only [indT]; by_cases ht : t ∈ S <;> simp [ht]
    symm
    refine Finset.sum_bij_ne_zero (fun S _ _ => indT j S.1 (Finset.mem_filter.mp S.2).2)
      (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro S₁ _ _ S₂ _ _ heq
      apply Subtype.ext
      have h1 := hind_left j S₁.1 (Finset.mem_filter.mp S₁.2).2
      have h2 := hind_left j S₂.1 (Finset.mem_filter.mp S₂.2).2
      rw [← h1, ← h2, heq]
    · intro f _ hne
      have hf : f = indT j (leftPos f.1) f.2 := by
        by_contra hc; exact hne (if_neg hc)
      refine ⟨⟨leftPos f.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩⟩, Finset.mem_attach _ _, ?_, hf.symm⟩
      intro hz; apply hne; rw [if_pos hf]
      dsimp only [signS] at hz
      rw [← hf] at hz; exact hz
    · intro S _ _
      have hl := hind_left j S.1 (Finset.mem_filter.mp S.2).2
      have hfeq : indT j S.1 (Finset.mem_filter.mp S.2).2 =
          indT j (leftPos (indT j S.1 (Finset.mem_filter.mp S.2).2).1)
            (indT j S.1 (Finset.mem_filter.mp S.2).2).2 := by
        apply Subtype.ext; funext t; dsimp only [indT]; rw [hl]
      rw [if_pos hfeq]
      dsimp only [signS]
      have hcomp : indT i (leftPos (indT j S.1 (Finset.mem_filter.mp S.2).2).1)ᶜ
            (by rw [Finset.card_compl, Fintype.card_fin, (indT j S.1 (Finset.mem_filter.mp S.2).2).2]; omega) =
          indT i S.1ᶜ (by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp S.2).2]; omega) := by
        apply Subtype.ext; funext t; dsimp only [indT]; rw [hl]
      rw [hcomp]
  let basisSym : ∀ (k : ℕ) (S : Finset (Fin n)) (hS : S.card = k), SymMod L (Fin n) Unit n k :=
    fun k S hS =>
      algebraMap ℂ L ((Nat.factorial n : ℂ) / (Nat.factorial (n - k) : ℂ)) •
        reynoldsT L (Fin n) Unit n k (Pi.single (M := fun _ => L) (indT k S hS) (1 : L))
  have hbasis_ind : ∀ (k : ℕ) (S T : Finset (Fin n)) (hS : S.card = k) (hT : T.card = k),
      (basisSym k S hS).1 (indT k T hT) = if T = S then 1 else 0 := by
    intro k S T hS hT
    dsimp only [basisSym]
    simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, reynoldsT, LinearMap.coe_mk,
      AddHom.coe_mk, Finset.sum_apply, permT]
    rw [← mul_assoc, ← map_mul]
    have hfac_ne : (Nat.factorial n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hcoef : ((Nat.factorial n : ℂ) / (Nat.factorial (n - k) : ℂ)) * (Nat.factorial n : ℂ)⁻¹ =
        (Nat.factorial (n - k) : ℂ)⁻¹ := by field_simp [hfac_ne]
    rw [hcoef]
    have hperm_eq : ∀ σ : Equiv.Perm (Fin n),
        permAct σ⁻¹ (indT k T hT) = indT k S hS ↔ T = S ∧ ∀ t ∈ S, σ t = t := by
      intro σ
      constructor
      · intro heq
        have hpt : ∀ t : Fin n, (indT k T hT).1 (σ t) = (indT k S hS).1 t := fun t =>
          congrFun (congrArg Subtype.val heq) t
        have hfix : ∀ t ∈ S, σ t = t ∧ t ∈ T := fun t ht => by
          have h := hpt t
          simp only [indT, if_pos ht] at h
          split_ifs at h with hσt
          exact ⟨Sum.inl.inj h, by rwa [Sum.inl.inj h] at hσt⟩
        have hsub : S ⊆ T := fun t ht => (hfix t ht).2
        have hTS : T = S := (Finset.eq_of_subset_of_card_le hsub (by rw [hS, hT])).symm
        exact ⟨hTS, fun t ht => (hfix t ht).1⟩
      · rintro ⟨rfl, hfix⟩
        apply Subtype.ext; funext t
        change (indT k T hT).1 (σ t) = (indT k T hT).1 t
        by_cases ht : t ∈ T
        · rw [hfix t ht]
        · have hσnot : σ t ∉ T := fun h => by
            have := hfix (σ t) h
            have heq := σ.injective this
            exact ht (heq ▸ h)
          simp [indT, ht, hσnot]
    by_cases hTS : T = S
    · subst hTS
      rw [if_pos rfl]
      let Stab := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ∀ t ∈ T, σ t = t
      have hsum : (∑ σ : Equiv.Perm (Fin n),
          unitSign L (koszulSignSet σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2) *
            Pi.single (M := fun _ => L) (indT k T hT) (1 : L) (permAct σ⁻¹ (indT k T hT))) = (Stab.card : L) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun σ : Equiv.Perm (Fin n) => ∀ t ∈ T, σ t = t) Finset.univ)]
        · have hterm : ∀ σ ∈ Stab,
              unitSign L (koszulSignSet σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2) *
                Pi.single (M := fun _ => L) (indT k T hT) (1 : L) (permAct σ⁻¹ (indT k T hT)) = 1 := by
            intro σ hσ
            have hfix : ∀ t ∈ T, σ t = t := (Finset.mem_filter.mp hσ).2
            have heq := (hperm_eq σ).mpr ⟨rfl, hfix⟩
            rw [heq, Pi.single_eq_same, mul_one]
            have hlT : leftPos (indT k T hT).1 = T := by
              ext t; simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and]
              dsimp only [indT]; by_cases ht : t ∈ T <;> simp [ht]
            have hks1 : koszulSignSet σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2 = 1 := by
              have hinv_fix : ∀ t ∈ leftPos (indT k T hT).1, σ⁻¹ t = t := fun t ht => by
                rw [hlT] at ht; exact σ.injective (by simp [hfix t ht])
              have hkp : koszulPermSet σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2 = 1 := by
                apply Equiv.Perm.ext; intro a
                have hmap : (leftPos (indT k T hT).1).map σ⁻¹.toEmbedding = leftPos (indT k T hT).1 := by
                  ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
                  constructor
                  · rintro ⟨y, hy, rfl⟩; rwa [hinv_fix y hy]
                  · intro hx; exact ⟨x, hx, hinv_fix x hx⟩
                have hval : (((leftPos (indT k T hT).1).map σ⁻¹.toEmbedding).orderIsoOfFin
                      (by rw [Finset.card_map]; exact (indT k T hT).2))
                    (koszulPermSet σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2 a) =
                    ((leftPos (indT k T hT).1).orderIsoOfFin (indT k T hT).2 a : Fin n) := by
                  rw [koszulPermSet_spec, hinv_fix _ ((leftPos (indT k T hT).1).orderIsoOfFin (indT k T hT).2 a).2]
                have hord : ∀ (S₁ S₂ : Finset (Fin n)) (h1 : S₁.card = k) (h2 : S₂.card = k)
                    (hEq : S₁ = S₂) (x y : Fin k),
                    (S₁.orderIsoOfFin h1 x : Fin n) = (S₂.orderIsoOfFin h2 y : Fin n) → x = y := by
                  intro S₁ S₂ h1 h2 hEq x y hxy; subst hEq; exact (S₁.orderIsoOfFin h1).injective (Subtype.ext hxy)
                exact hord _ _ _ _ hmap _ _ hval
              rw [koszulSignSet, hkp, map_one]
            rw [hks1, unitSign_one]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
        · intro σ _ hnot
          have hne : permAct σ⁻¹ (indT k T hT) ≠ indT k T hT := fun heq =>
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ((hperm_eq σ).mp heq).2⟩)
          rw [Pi.single_eq_of_ne hne, mul_zero]
      have hstab_card : Stab.card = Nat.factorial (n - k) := by
        have hcard_c : Fintype.card {t : Fin n // t ∉ T} = n - k := by
          have : Fintype.card {t : Fin n // t ∉ T} = Tᶜ.card := by
            rw [Fintype.card_subtype]; congr 1; ext t; simp
          rw [this, Finset.card_compl, Fintype.card_fin, hT]
        rw [← hcard_c, ← Fintype.card_perm]
        refine Finset.card_bij
          (fun σ hσ =>
            let hfix : ∀ t ∈ T, σ t = t := (Finset.mem_filter.mp hσ).2
            { toFun := fun x => ⟨σ x.1, fun hx => x.2 (by
                have := hfix (σ x.1) hx; have := σ.injective this; rwa [← this])⟩
              invFun := fun x => ⟨σ⁻¹ x.1, fun hx => x.2 (by
                have := hfix (σ⁻¹ x.1) hx; rw [show σ (σ⁻¹ x.1) = x.1 from σ.apply_symm_apply x.1] at this; exact this ▸ hx)⟩
              left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.1)
              right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.1) })
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro σ₁ h1 σ₂ h2 heq
          apply Equiv.Perm.ext; intro t
          by_cases ht : t ∈ T
          · rw [(Finset.mem_filter.mp h1).2 t ht, (Finset.mem_filter.mp h2).2 t ht]
          · exact congrArg Subtype.val (Equiv.congr_fun heq ⟨t, ht⟩)
        · intro τ _
          let σ : Equiv.Perm (Fin n) :=
            { toFun := fun t => if ht : t ∈ T then t else (τ ⟨t, ht⟩).1
              invFun := fun t => if ht : t ∈ T then t else (τ⁻¹ ⟨t, ht⟩).1
              left_inv := fun t => by
                by_cases ht : t ∈ T
                · simp [ht]
                · simp only [dif_neg ht]
                  have hnot : (τ ⟨t, ht⟩).1 ∉ T := (τ ⟨t, ht⟩).2
                  rw [dif_neg hnot]; exact congrArg Subtype.val (τ.symm_apply_apply ⟨t, ht⟩)
              right_inv := fun t => by
                by_cases ht : t ∈ T
                · simp [ht]
                · simp only [dif_neg ht]
                  have hnot : (τ⁻¹ ⟨t, ht⟩).1 ∉ T := (τ⁻¹ ⟨t, ht⟩).2
                  rw [dif_neg hnot]; exact congrArg Subtype.val (τ.apply_symm_apply ⟨t, ht⟩) }
          refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, fun t ht => by simp [σ, ht]⟩, ?_⟩
          ext ⟨t, ht⟩; simp [σ, ht]
      rw [hsum, hstab_card]
      have hcast : ((Nat.factorial (n - k) : ℕ) : L) = algebraMap ℂ L (Nat.factorial (n - k) : ℂ) := by simp
      rw [hcast, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), map_one]
    · rw [if_neg hTS]
      have hsum0 : (∑ σ : Equiv.Perm (Fin n),
          unitSign L (koszulSignSet σ⁻¹ (leftPos (indT k T hT).1) (indT k T hT).2) *
            Pi.single (M := fun _ => L) (indT k S hS) (1 : L) (permAct σ⁻¹ (indT k T hT))) = 0 :=
        Finset.sum_eq_zero fun σ _ => by
          have hne : permAct σ⁻¹ (indT k T hT) ≠ indT k S hS := fun heq => hTS ((hperm_eq σ).mp heq).1
          rw [Pi.single_eq_of_ne hne, mul_zero]
      rw [hsum0, mul_zero]
  have hspan_basis : ∀ (k : ℕ) (u : SymMod L (Fin n) Unit n k),
      u = ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => S.card = k).attach,
        u.1 (indT k S.1 (Finset.mem_filter.mp S.2).2) • basisSym k S.1 (Finset.mem_filter.mp S.2).2 := by
    intro k u
    let w : SymMod L (Fin n) Unit n k := u -
      ∑ S ∈ (Finset.univ.filter fun S : Finset (Fin n) => S.card = k).attach,
        u.1 (indT k S.1 (Finset.mem_filter.mp S.2).2) • basisSym k S.1 (Finset.mem_filter.mp S.2).2
    suffices hw0 : w = 0 from sub_eq_zero.mp hw0
    have hw_ind : ∀ (S : Finset (Fin n)) (hS : S.card = k), w.1 (indT k S hS) = 0 := by
      intro S hS
      simp only [w, AddSubgroupClass.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
        Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hbasis_ind]
      rw [Finset.sum_eq_single ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩⟩]
      · simp
      · intro T _ hne
        have hST : S ≠ T.1 := fun h => hne (Subtype.ext h.symm)
        rw [if_neg hST, mul_zero]
      · intro h; exact absurd (Finset.mem_attach _ _) h
    apply Subtype.ext; funext f
    by_cases hdup : ∃ t₁ t₂ : Fin n, t₁ ≠ t₂ ∧ ∃ e : Fin n, f.1 t₁ = Sum.inl e ∧ f.1 t₂ = Sum.inl e
    · rcases hdup with ⟨t₁, t₂, hne, e, ht1, ht2⟩
      let τ : Equiv.Perm (Fin n) := Equiv.swap t₁ t₂
      have hfix : permAct τ⁻¹ f = f := by
        apply Subtype.ext; funext t
        change f.1 (τ t) = f.1 t
        by_cases h1 : t = t₁
        · subst h1; simp [τ, ht1, ht2]
        · by_cases h2 : t = t₂
          · subst h2; simp [τ, ht1, ht2]
          · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hperm := congrFun (w.2 τ) f
      dsimp only [permT, LinearMap.coe_mk, AddHom.coe_mk] at hperm
      rw [hfix] at hperm
      have ht1m : t₁ ∈ leftPos f.1 := by simp [leftPos, ht1]
      have ht2m : t₂ ∈ leftPos f.1 := by simp [leftPos, ht2]
      have hmap : (leftPos f.1).map τ⁻¹.toEmbedding = leftPos f.1 := by
        ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, hy, rfl⟩
          change τ y ∈ leftPos f.1
          by_cases h1 : y = t₁
          · subst h1; simpa [τ] using ht2m
          · by_cases h2 : y = t₂
            · subst h2; simpa [τ] using ht1m
            · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        · intro hx
          refine ⟨τ x, ?_, by simp [τ]⟩
          by_cases h1 : x = t₁
          · subst h1; simpa [τ] using ht2m
          · by_cases h2 : x = t₂
            · subst h2; simpa [τ] using ht1m
            · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
      let eL := (leftPos f.1).orderIsoOfFin f.2
      let a₁ := eL.symm ⟨t₁, ht1m⟩
      let a₂ := eL.symm ⟨t₂, ht2m⟩
      have ha₁ : (eL a₁ : Fin n) = t₁ := congrArg Subtype.val (eL.apply_symm_apply ⟨t₁, ht1m⟩)
      have ha₂ : (eL a₂ : Fin n) = t₂ := congrArg Subtype.val (eL.apply_symm_apply ⟨t₂, ht2m⟩)
      have ha_ne : a₁ ≠ a₂ := fun h => hne (by rw [← ha₁, ← ha₂, h])
      have hkp : koszulPermSet τ⁻¹ (leftPos f.1) f.2 = Equiv.swap a₁ a₂ := by
        apply Equiv.Perm.ext; intro a
        have hval := koszulPermSet_spec τ⁻¹ (leftPos f.1) f.2 a
        have hrhs : (eL (Equiv.swap a₁ a₂ a) : Fin n) = τ⁻¹ (eL a : Fin n) := by
          change _ = τ (eL a : Fin n)
          by_cases h1 : a = a₁
          · subst h1; rw [Equiv.swap_apply_left, ha₁, ha₂]; simp [τ]
          · by_cases h2 : a = a₂
            · subst h2; rw [Equiv.swap_apply_right, ha₁, ha₂]; simp [τ]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
                Equiv.swap_apply_of_ne_of_ne (fun h => h1 (eL.injective (Subtype.ext (h.trans ha₁.symm))))
                  (fun h => h2 (eL.injective (Subtype.ext (h.trans ha₂.symm))))]
        have hord : ∀ (S₁ S₂ : Finset (Fin n)) (h1 : S₁.card = k) (h2 : S₂.card = k)
            (hEq : S₁ = S₂) (x y : Fin k),
            (S₁.orderIsoOfFin h1 x : Fin n) = (S₂.orderIsoOfFin h2 y : Fin n) → x = y := by
          intro S₁ S₂ h1 h2 hEq x y hxy; subst hEq; exact (S₁.orderIsoOfFin h1).injective (Subtype.ext hxy)
        exact hord _ _ _ _ hmap _ _ (hval.trans hrhs.symm)
      rw [koszulSignSet, hkp, Equiv.Perm.sign_swap ha_ne, unitSign_neg_one, neg_one_mul] at hperm
      have h2w : (2 : L) * w.1 f = 0 := by
        calc (2 : L) * w.1 f = w.1 f + w.1 f := two_mul _
          _ = (-w.1 f) + w.1 f := congrArg (· + w.1 f) hperm.symm
          _ = 0 := neg_add_cancel _
      have hinv := congrArg (algebraMap ℂ L (2⁻¹ : ℂ) * ·) h2w
      simp only [mul_zero] at hinv
      have h2eq : (2 : L) = algebraMap ℂ L (2 : ℂ) := by rw [map_ofNat]
      rw [h2eq, ← mul_assoc, ← map_mul] at hinv
      norm_num at hinv; exact hinv
    · push Not at hdup
      let valOf : {t : Fin n // t ∈ leftPos f.1} → Fin n := fun t =>
        match hf : f.1 t.1 with
        | Sum.inl e => e
        | Sum.inr _ => (by have := t.2; simp [leftPos, hf] at this : False).elim
      have hval_spec : ∀ t : {t : Fin n // t ∈ leftPos f.1}, f.1 t.1 = Sum.inl (valOf t) := fun t => by
        dsimp only [valOf]; split
        · rename_i e hf; exact hf
        · rename_i _ hf; exfalso; have := t.2; simp [leftPos, hf] at this
      have hval_inj : Function.Injective valOf := by
        intro t₁ t₂ heq
        by_contra hne
        exact hdup t₁.1 t₂.1 (fun h => hne (Subtype.ext h)) (valOf t₁)
          (hval_spec t₁) (heq ▸ hval_spec t₂)
      let S : Finset (Fin n) := Finset.univ.image valOf
      have hScard : S.card = k := by
        rw [Finset.card_image_of_injective _ hval_inj, Finset.card_univ, Fintype.card_coe, f.2]
      let eL : {t : Fin n // t ∈ leftPos f.1} ≃ {e : Fin n // e ∈ S} :=
        Equiv.ofBijective (fun t => ⟨valOf t, Finset.mem_image_of_mem valOf (Finset.mem_univ t)⟩)
          ⟨fun t₁ t₂ h => hval_inj (congrArg Subtype.val h),
           fun ⟨e, he⟩ => by
             rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩⟩
      have hcardR : Fintype.card {t : Fin n // t ∉ leftPos f.1} = Fintype.card {e : Fin n // e ∉ S} := by
        simp only [Fintype.card_subtype_compl, Fintype.card_coe, f.2, hScard]
      let eR : {t : Fin n // t ∉ leftPos f.1} ≃ {e : Fin n // e ∉ S} := Fintype.equivOfCardEq hcardR
      let σ : Equiv.Perm (Fin n) :=
        (Equiv.sumCompl (· ∈ leftPos f.1)).symm.trans ((Equiv.sumCongr eL eR).trans (Equiv.sumCompl (· ∈ S)))
      have hperm_ind : permAct σ f = indT k S hScard := by
        apply Subtype.ext; funext e
        change f.1 (σ⁻¹ e) = if e ∈ S then Sum.inl e else Sum.inr ()
        by_cases he : e ∈ S
        · rw [if_pos he]
          have hσ : σ⁻¹ e = (eL.symm ⟨e, he⟩).1 := by
            change ((Equiv.sumCompl (· ∈ leftPos f.1)).symm.trans _).symm e = _
            simp [Equiv.sumCompl_symm_apply_of_pos he]
          rw [hσ, hval_spec]
          exact congrArg Sum.inl (congrArg Subtype.val (eL.apply_symm_apply ⟨e, he⟩))
        · rw [if_neg he]
          have hσ : σ⁻¹ e = (eR.symm ⟨e, he⟩).1 := by
            simp [σ, Equiv.sumCompl_symm_apply_of_neg he]
          rw [hσ]
          have hnot : (eR.symm ⟨e, he⟩).1 ∉ leftPos f.1 := (eR.symm ⟨e, he⟩).2
          cases hf : f.1 (eR.symm ⟨e, he⟩).1 with
          | inl _ => exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hf]; rfl⟩)
          | inr u₀ => cases u₀; rfl
      have hperm := congrFun (w.2 σ⁻¹) f
      dsimp only [permT, LinearMap.coe_mk, AddHom.coe_mk] at hperm
      rw [inv_inv, hperm_ind, hw_ind S hScard, mul_zero] at hperm
      exact hperm.symm
  have hcS : ∀ U : {S // S ∈ powJ}, U.1ᶜ.card = i := fun U => by
    rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp U.2).2]; omega
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun α => ∑ S ∈ powJ.attach,
        (signS S.1 S.2 * α (basisSym i S.1ᶜ (hcS S))) •
        basisSym j S.1 (Finset.mem_filter.mp S.2).2,
     ?_, ?_⟩
  · intro u
    conv_rhs => rw [hspan_basis j u]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hpair_eval u (basisSym i S.1ᶜ (hcS S))]
    have hterm : ∀ T : {S // S ∈ powJ},
        signS T.1 T.2 * u.1 (indT j T.1 (Finset.mem_filter.mp T.2).2) *
          (basisSym i S.1ᶜ (hcS S)).1 (indT i T.1ᶜ (hcS T)) =
        if T = S then signS S.1 S.2 * u.1 (indT j S.1 (Finset.mem_filter.mp S.2).2) else 0 := by
      intro T
      rw [hbasis_ind i S.1ᶜ T.1ᶜ (hcS S) (hcS T)]
      by_cases hTS : T = S
      · subst hTS; simp
      · have hc : T.1ᶜ ≠ S.1ᶜ := fun h => hTS (Subtype.ext (compl_inj_iff.mp h))
        rw [if_neg hc, if_neg hTS, mul_zero]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_attach, ↓reduceIte]
    rw [← mul_assoc, hsignS_sq S.1 S.2, one_mul]
  · intro α
    apply LinearMap.ext; intro v
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hpair_eval _ v]
    conv_rhs => rw [hspan_basis i v, map_sum]
    have hcoeff : ∀ T : {S // S ∈ powJ},
        (∑ S ∈ powJ.attach,
          (signS S.1 S.2 * α (basisSym i S.1ᶜ (hcS S))) • basisSym j S.1 (Finset.mem_filter.mp S.2).2).1
            (indT j T.1 (Finset.mem_filter.mp T.2).2) =
        signS T.1 T.2 * α (basisSym i T.1ᶜ (hcS T)) := by
      intro T
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hbasis_ind]
      rw [Finset.sum_eq_single T]
      · simp
      · intro S _ hne
        have hTS : T.1 ≠ S.1 := fun h => hne (Subtype.ext h.symm)
        rw [if_neg hTS, mul_zero]
      · intro h; exact absurd (Finset.mem_attach _ _) h
    simp_rw [hcoeff]
    refine Finset.sum_bij
      (fun S _ => ⟨S.1ᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp S.2).2]; omega⟩⟩)
      (fun _ _ => Finset.mem_attach _ _) ?_ ?_ ?_
    · intro S₁ _ S₂ _ heq; exact Subtype.ext (compl_inj_iff.mp (congrArg Subtype.val heq))
    · intro T _
      refine ⟨⟨T.1ᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp T.2).2]; omega⟩⟩,
        Finset.mem_attach _ _, Subtype.ext (compl_compl T.1)⟩
    · intro S _
      change signS S.1 S.2 * (signS S.1 S.2 * α (basisSym i S.1ᶜ (hcS S))) * v.1 (indT i S.1ᶜ (hcS S)) =
        α (v.1 (indT i S.1ᶜ (hcS S)) • basisSym i S.1ᶜ (hcS S))
      rw [← mul_assoc, hsignS_sq S.1 S.2, one_mul]
      conv_rhs => rw [map_smul, smul_eq_mul]
      exact mul_comm _ _
end PairingCore
section KernelHomotopy
variable (L : Type*) [CommRing L] [Algebra ℂ L]
theorem contractSym_homotopySym_eq_zero {E V : Type} [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L)
    (θ : V → L) (hθQV : ∀ v' : V, ∑ v : V, θ v * QV v v' = θ v')
    (r i : ℕ) (u : SymMod L E V (r + 1) i)
    (hu : contractSym L θ r i u = 0) :
    contractSym L θ r (i + 1) (homotopySym L QE QV Hmat (r + 1) i u) = 0 := by
  have hcontract_at : ∀ (k : Fin (r + 1)) (f0 : Fin (r + 1) → E ⊕ V)
      (hcard : ((leftPos f0).erase k).card = i),
      (∑ v : V, θ v * u.1 ⟨Function.update f0 k (Sum.inr v), by
        have : leftPos (Function.update f0 k (Sum.inr v)) = (leftPos f0).erase k := by
          ext t; by_cases ht : t = k
          · subst ht; simp [leftPos]
          · simp [leftPos, ht]
        rw [this, hcard]⟩) = 0 := by
    intro k f0 hcard
    have hl_upd : ∀ v : V, leftPos (Function.update f0 k (Sum.inr v)) = (leftPos f0).erase k := fun v => by
      ext t; by_cases ht : t = k
      · subst ht; simp [leftPos]
      · simp [leftPos, ht]
    have hcard_upd : ∀ v : V, (leftPos (Function.update f0 k (Sum.inr v))).card = i := fun v => by
      rw [hl_upd v, hcard]
    let τ : Equiv.Perm (Fin (r + 1)) := Equiv.swap k (Fin.last r)
    let g0 : TIdx E V r i := ⟨fun t => f0 (τ t.castSucc), by
      have hcard_g : (leftPos (fun t : Fin r => f0 (τ t.castSucc))).card = ((leftPos f0).erase k).card := by
        refine Finset.card_bij (fun t _ => τ t.castSucc) ?_ ?_ ?_
        · intro t ht
          simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
          intro heq
          have := τ.injective (heq.trans (by simp [τ] : k = τ (Fin.last r)))
          exact Fin.castSucc_ne_last t this
        · intro t₁ _ t₂ _ heq; exact Fin.castSucc_injective r (τ.injective heq)
        · intro s hs
          have hsne : s ≠ k := (Finset.mem_erase.mp hs).1
          have hsl : (f0 s).isLeft = true := (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).2
          have hτne : τ s ≠ Fin.last r := fun h =>
            hsne (τ.injective (h.trans (by simp [τ] : Fin.last r = τ k)))
          refine ⟨(τ s).castPred hτne, ?_, ?_⟩
          · simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_castPred]
            simpa [τ] using hsl
          · simp [Fin.castSucc_castPred, τ]
      rw [hcard_g, hcard]⟩
    have hperm_snoc : ∀ v : V,
        permAct τ⁻¹ ⟨Function.update f0 k (Sum.inr v), hcard_upd v⟩ = snocRight g0 v := by
      intro v; apply Subtype.ext; funext t
      change Function.update f0 k (Sum.inr v) (τ t) = (snocRight g0 v).1 t
      refine Fin.lastCases ?_ ?_ t
      · simp [τ, snocRight]
      · intro s
        have hne : τ s.castSucc ≠ k := fun h =>
          Fin.castSucc_ne_last s (τ.injective (h.trans (by simp [τ] : k = τ (Fin.last r))))
        simp [Function.update_of_ne hne, snocRight, g0]
    have hks_indep : ∀ v : V,
        u.1 ⟨Function.update f0 k (Sum.inr v), hcard_upd v⟩ =
          unitSign L (koszulSignSet τ⁻¹ ((leftPos f0).erase k) hcard) * u.1 (snocRight g0 v) := by
      intro v
      have hp := congrFun (u.2 τ) ⟨Function.update f0 k (Sum.inr v), hcard_upd v⟩
      dsimp only [permT, LinearMap.coe_mk, AddHom.coe_mk] at hp
      rw [hperm_snoc v] at hp
      have hks_eq : koszulSignSet τ⁻¹ (leftPos (Function.update f0 k (Sum.inr v))) (hcard_upd v) =
          koszulSignSet τ⁻¹ ((leftPos f0).erase k) hcard := by
        have hgen : ∀ (S : Finset (Fin (r + 1))) (hS : S.card = i),
            S = (leftPos f0).erase k → koszulSignSet τ⁻¹ S hS = koszulSignSet τ⁻¹ ((leftPos f0).erase k) hcard := by
          intro S hS hEq; subst hEq; rfl
        exact hgen _ _ (hl_upd v)
      rw [hks_eq] at hp; exact hp.symm
    simp_rw [hks_indep]
    calc ∑ v : V, θ v * (unitSign L (koszulSignSet τ⁻¹ ((leftPos f0).erase k) hcard) * u.1 (snocRight g0 v))
        = unitSign L (koszulSignSet τ⁻¹ ((leftPos f0).erase k) hcard) *
            ∑ v : V, θ v * u.1 (snocRight g0 v) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      _ = unitSign L (koszulSignSet τ⁻¹ ((leftPos f0).erase k) hcard) * (contractSym L θ r i u).1 g0 := rfl
      _ = 0 := by rw [hu]; simp
  apply Subtype.ext; funext g
  simp only [contractSym, contractT, homotopySym, LinearMap.coe_comp, Function.comp_apply,
    Submodule.coe_subtype, reynoldsT, LinearMap.coe_mk, AddHom.coe_mk,
    Submodule.coe_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, permT]
  simp_rw [mul_left_comm (θ _)]
  rw [← Finset.mul_sum]; refine mul_eq_zero_of_right _ ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  let Sg : Finset (Fin (r + 1)) := (leftPos g.1).map ⟨Fin.castSucc, Fin.castSucc_injective r⟩
  have hSg_eq : ∀ v : V, leftPos (snocRight g v).1 = Sg := fun v => by
    ext t; refine Fin.lastCases ?_ ?_ t
    · dsimp only [leftPos, snocRight, Sg]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.snoc_last, Sum.isLeft_inr, Bool.false_eq_true,
        false_iff, not_exists, not_and]
      intro s _; exact Fin.castSucc_ne_last s
    · intro s
      dsimp only [leftPos, snocRight, Sg]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.snoc_castSucc]
      exact ⟨fun hs => ⟨s, hs, rfl⟩, by rintro ⟨s', hs', h⟩; exact Fin.castSucc_injective r h ▸ hs'⟩
  have hSg_card : Sg.card = i + 1 := by rw [Finset.card_map, g.2]
  have hks_const : ∀ v : V,
      koszulSignSet σ⁻¹ (leftPos (snocRight g v).1) (snocRight g v).2 =
        koszulSignSet σ⁻¹ Sg hSg_card := fun v => by
    have hgen : ∀ (S : Finset (Fin (r + 1))) (hS : S.card = i + 1),
        S = Sg → koszulSignSet σ⁻¹ S hS = koszulSignSet σ⁻¹ Sg hSg_card := by
      intro S hS hEq; subst hEq; rfl
    exact hgen _ _ (hSg_eq v)
  simp_rw [hks_const]
  have hpull : (∑ v : V, θ v * (unitSign L (koszulSignSet σ⁻¹ Sg hSg_card) *
      homotopyT L QE QV Hmat (r + 1) i u.1 (permAct σ⁻¹ (snocRight g v)))) =
      unitSign L (koszulSignSet σ⁻¹ Sg hSg_card) *
        ∑ v : V, θ v * homotopyT L QE QV Hmat (r + 1) i u.1 (permAct σ⁻¹ (snocRight g v)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
  rw [hpull]
  refine mul_eq_zero_of_right _ ?_
  simp_rw [homotopyT_eq_sum_slotH, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  let k : Fin (r + 1) := σ⁻¹ (Fin.last r)
  by_cases hkj : k = j
  · 
    refine Finset.sum_eq_zero fun v _ => ?_
    have hval : (permAct σ⁻¹ (snocRight g v)).1 j = Sum.inr v := by
      change (snocRight g v).1 (σ j) = Sum.inr v
      rw [← hkj, show σ k = Fin.last r from σ.apply_symm_apply _]; simp [snocRight]
    have hslot0 : slotH L QE QV Hmat (r + 1) i j u.1 (permAct σ⁻¹ (snocRight g v)) = 0 := by
      change (match hf : (permAct σ⁻¹ (snocRight g v)).1 j with
        | Sum.inr _ => (0 : L)
        | Sum.inl _ => _) = 0
      rw [hval]
    rw [hslot0, mul_zero]
  · by_cases hV : Nonempty V
    swap
    · exact Finset.sum_eq_zero fun v _ => (hV ⟨v⟩).elim
    have : Nonempty V := hV
    have hfj_indep : ∀ v : V, (permAct σ⁻¹ (snocRight g v)).1 j =
        (snocRight g (Classical.arbitrary V)).1 (σ j) := fun v => by
      have hne : σ j ≠ Fin.last r := fun h => hkj (by dsimp only [k]; rw [← h]; exact σ.symm_apply_apply j)
      change (snocRight g v).1 (σ j) = _
      obtain ⟨s, hs⟩ := Fin.exists_castSucc_eq.mpr hne
      rw [← hs]; simp [snocRight]
    cases hfj : (snocRight g (Classical.arbitrary V)).1 (σ j) with
    | inr _ =>
      refine Finset.sum_eq_zero fun v _ => ?_
      have hval : (permAct σ⁻¹ (snocRight g v)).1 j = Sum.inr _ := (hfj_indep v).trans hfj
      have hslot0 : slotH L QE QV Hmat (r + 1) i j u.1 (permAct σ⁻¹ (snocRight g v)) = 0 := by
        change (match hf : (permAct σ⁻¹ (snocRight g v)).1 j with
          | Sum.inr _ => (0 : L)
          | Sum.inl _ => _) = 0
        rw [hval]
      rw [hslot0, mul_zero]
    | inl ej =>
      let Sg' : Finset (Fin (r + 1)) := Sg.map σ⁻¹.toEmbedding
      have hl_eq : ∀ v : V, leftPos (permAct σ⁻¹ (snocRight g v)).1 = Sg' := fun v => by
        ext t
        simp only [leftPos, Sg', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding]
        constructor
        · intro ht
          refine ⟨σ t, ?_, σ.symm_apply_apply t⟩
          rw [← hSg_eq v]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
        · rintro ⟨x, hx, rfl⟩
          rw [← hSg_eq v] at hx
          change ((snocRight g v).1 (σ (σ⁻¹ x))).isLeft = true
          rw [show σ (σ⁻¹ x) = x from σ.apply_symm_apply x]
          exact (Finset.mem_filter.mp hx).2
      have hslot_val : ∀ v : V,
          slotH L QE QV Hmat (r + 1) i j u.1 (permAct σ⁻¹ (snocRight g v)) =
          ((-1 : L) ^ leftRank Sg' j) *
            ∑ q : TIdx E V (r + 1) i,
              match q.1 j with
              | Sum.inl _ => 0
              | Sum.inr vj =>
                (∏ t ∈ Finset.univ.filter (· < j),
                  pairWeight L QE QV ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) *
                Hmat ej vj *
                (∏ t ∈ Finset.univ.filter (j < ·),
                  pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) *
                u.1 q := by
        intro v
        have hval : (permAct σ⁻¹ (snocRight g v)).1 j = Sum.inl ej := (hfj_indep v).trans hfj
        change (match hf : (permAct σ⁻¹ (snocRight g v)).1 j with
          | Sum.inr _ => (0 : L)
          | Sum.inl e => ((-1 : L) ^ leftRank (leftPos (permAct σ⁻¹ (snocRight g v)).1) j) * _) = _
        rw [hval, hl_eq v]; dsimp only
        congr 1; refine Finset.sum_congr rfl fun q _ => ?_
        cases q.1 j <;> rfl
      simp_rw [hslot_val]
      let termVQ : V → TIdx E V (r + 1) i → L := fun v q =>
        match q.1 j with
        | Sum.inl _ => 0
        | Sum.inr vj =>
          (∏ t ∈ Finset.univ.filter (· < j),
            pairWeight L QE QV ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) *
          Hmat ej vj *
          (∏ t ∈ Finset.univ.filter (j < ·),
            pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) *
          u.1 q
      have hpull2 : (∑ v : V, θ v * (((-1 : L) ^ leftRank Sg' j) * ∑ q : TIdx E V (r + 1) i, termVQ v q)) =
          ((-1 : L) ^ leftRank Sg' j) * ∑ q : TIdx E V (r + 1) i, ∑ v : V, θ v * termVQ v q := by
        calc (∑ v : V, θ v * (((-1 : L) ^ leftRank Sg' j) * ∑ q : TIdx E V (r + 1) i, termVQ v q))
            = ∑ v : V, ((-1 : L) ^ leftRank Sg' j) * (θ v * ∑ q : TIdx E V (r + 1) i, termVQ v q) :=
              Finset.sum_congr rfl fun v _ => by ring
          _ = ((-1 : L) ^ leftRank Sg' j) * ∑ v : V, ∑ q : TIdx E V (r + 1) i, θ v * termVQ v q := by
              rw [← Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun v _ => Finset.mul_sum _ _ _
          _ = _ := by rw [Finset.sum_comm]
      rw [hpull2]
      refine mul_eq_zero_of_right _ ?_
      let v₀ : V := Classical.arbitrary V
      let fBase : Fin (r + 1) → E ⊕ V := fun t => (snocRight g v₀).1 (σ t)
      have hf_off_k : ∀ (v : V) (t : Fin (r + 1)), t ≠ k →
          (permAct σ⁻¹ (snocRight g v)).1 t = fBase t := fun v t ht => by
        have hne : σ t ≠ Fin.last r := fun h => ht (by dsimp only [k]; rw [← h]; exact (σ.symm_apply_apply t).symm)
        change (snocRight g v).1 (σ t) = (snocRight g v₀).1 (σ t)
        obtain ⟨s, hs⟩ := Fin.exists_castSucc_eq.mpr hne
        rw [← hs]; simp [snocRight]
      have hf_at_k : ∀ v : V, (permAct σ⁻¹ (snocRight g v)).1 k = Sum.inr v := fun v => by
        change (snocRight g v).1 (σ (σ⁻¹ (Fin.last r))) = Sum.inr v
        rw [show σ (σ⁻¹ (Fin.last r)) = Fin.last r from σ.apply_symm_apply _]; simp [snocRight]
      let Woff : TIdx E V (r + 1) i → L := fun q =>
        match q.1 j with
        | Sum.inl _ => 0
        | Sum.inr vj =>
          (∏ t ∈ (Finset.univ.filter (· < j)).erase k, pairWeight L QE QV (fBase t) (q.1 t)) *
          Hmat ej vj *
          (∏ t ∈ (Finset.univ.filter (j < ·)).erase k,
            pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (fBase t) (q.1 t))
      have hinner_v : ∀ q : TIdx E V (r + 1) i,
          (∑ v : V, θ v *
            match q.1 j with
            | Sum.inl _ => 0
            | Sum.inr vj =>
              (∏ t ∈ Finset.univ.filter (· < j),
                pairWeight L QE QV ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) *
              Hmat ej vj *
              (∏ t ∈ Finset.univ.filter (j < ·),
                pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) *
              u.1 q) =
          Woff q * (match q.1 k with | Sum.inl _ => 0 | Sum.inr vk => θ vk) * u.1 q := by
        intro q
        cases hqj : q.1 j with
        | inl _ => simp [Woff, hqj]
        | inr vj =>
          rcases lt_or_gt_of_ne hkj with hlt | hgt
          · 
            have hk_mem : k ∈ Finset.univ.filter (· < j) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
            have hk_not : k ∉ Finset.univ.filter (j < ·) := by
              simp [not_lt.mpr (le_of_lt hlt)]
            have hterm : ∀ v : V,
                θ v * ((∏ t ∈ Finset.univ.filter (· < j),
                    pairWeight L QE QV ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) *
                  Hmat ej vj *
                  (∏ t ∈ Finset.univ.filter (j < ·),
                    pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) *
                  u.1 q) =
                (Woff q * u.1 q) * (θ v * pairWeight L QE QV (Sum.inr v) (q.1 k)) := by
              intro v
              rw [← Finset.mul_prod_erase _ _ hk_mem, hf_at_k v]
              have hp1 : (∏ t ∈ (Finset.univ.filter (· < j)).erase k,
                  pairWeight L QE QV ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) =
                  ∏ t ∈ (Finset.univ.filter (· < j)).erase k, pairWeight L QE QV (fBase t) (q.1 t) :=
                Finset.prod_congr rfl fun t ht => by rw [hf_off_k v t (Finset.ne_of_mem_erase ht)]
              have hp2 : (∏ t ∈ Finset.univ.filter (j < ·),
                  pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) =
                  ∏ t ∈ (Finset.univ.filter (j < ·)).erase k,
                    pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (fBase t) (q.1 t) := by
                rw [Finset.erase_eq_of_notMem hk_not]
                refine Finset.prod_congr rfl fun t ht => ?_
                have hne : t ≠ k := fun h => hk_not (h ▸ ht)
                rw [hf_off_k v t hne]
              rw [hp1, hp2]; dsimp only [Woff]; rw [hqj]; ring
            simp_rw [hterm, ← Finset.mul_sum]
            cases hqk : q.1 k with
            | inl _ => simp [pairWeight]
            | inr vk =>
              have hs : (∑ v : V, θ v * pairWeight L QE QV (Sum.inr v) (Sum.inr vk)) = θ vk := hθQV vk
              rw [hs]; ring
          · 
            have hk_mem : k ∈ Finset.univ.filter (j < ·) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
            have hk_not : k ∉ Finset.univ.filter (· < j) := by
              simp [not_lt.mpr (le_of_lt hgt)]
            have hterm : ∀ v : V,
                θ v * ((∏ t ∈ Finset.univ.filter (· < j),
                    pairWeight L QE QV ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) *
                  Hmat ej vj *
                  (∏ t ∈ Finset.univ.filter (j < ·),
                    pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) *
                  u.1 q) =
                (Woff q * u.1 q) * (θ v * pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (Sum.inr v) (q.1 k)) := by
              intro v
              rw [← Finset.mul_prod_erase _ _ hk_mem, hf_at_k v]
              have hp1 : (∏ t ∈ Finset.univ.filter (· < j),
                  pairWeight L QE QV ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) =
                  ∏ t ∈ (Finset.univ.filter (· < j)).erase k, pairWeight L QE QV (fBase t) (q.1 t) := by
                rw [Finset.erase_eq_of_notMem hk_not]
                refine Finset.prod_congr rfl fun t ht => ?_
                have hne : t ≠ k := fun h => hk_not (h ▸ ht)
                rw [hf_off_k v t hne]
              have hp2 : (∏ t ∈ (Finset.univ.filter (j < ·)).erase k,
                  pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) ((permAct σ⁻¹ (snocRight g v)).1 t) (q.1 t)) =
                  ∏ t ∈ (Finset.univ.filter (j < ·)).erase k,
                    pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (fBase t) (q.1 t) :=
                Finset.prod_congr rfl fun t ht => by rw [hf_off_k v t (Finset.ne_of_mem_erase ht)]
              rw [hp1, hp2]; dsimp only [Woff]; rw [hqj]; ring
            simp_rw [hterm, ← Finset.mul_sum]
            cases hqk : q.1 k with
            | inl _ => simp [pairWeight]
            | inr vk =>
              have hs : (∑ v : V, θ v * pairWeight L (1 : Matrix E E L) (1 : Matrix V V L) (Sum.inr v) (Sum.inr vk)) = θ vk := by
                change ∑ v : V, θ v * (1 : Matrix V V L) v vk = θ vk
                simp [Matrix.one_apply]
              rw [hs]; ring
      dsimp only [termVQ]
      simp_rw [hinner_v]
      let proj : TIdx E V (r + 1) i → (Fin (r + 1) → E ⊕ V) := fun q => Function.update q.1 k (Sum.inr v₀)
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ.image proj)
        (fun q _ => Finset.mem_image_of_mem proj (Finset.mem_univ q))]
      refine Finset.sum_eq_zero fun f0 hf0 => ?_
      rcases Finset.mem_image.mp hf0 with ⟨q₀, _, rfl⟩
      by_cases hex : ∃ q : TIdx E V (r + 1) i, proj q = proj q₀ ∧ (q.1 k).isLeft = false
      · rcases hex with ⟨q₁, hq1_proj, hq1_right⟩
        have hcard0 : ((leftPos (proj q₀)).erase k).card = i := by
          have hl : leftPos q₁.1 = (leftPos (proj q₀)).erase k := by
            ext t; by_cases ht : t = k
            · subst ht; simp [leftPos, hq1_right]
            · have hpt : q₁.1 t = proj q₀ t := by
                rw [← hq1_proj]; simp [proj, Function.update_of_ne ht]
              simp [leftPos, ht, hpt]
          rw [← hl, q₁.2]
        have hW_const : ∀ q : TIdx E V (r + 1) i, proj q = proj q₀ → Woff q = Woff q₁ := fun q hqp => by
          have hpt : ∀ t ≠ k, q.1 t = q₁.1 t := fun t ht => by
            have h1 : proj q t = q.1 t := by simp [proj, Function.update_of_ne ht]
            have h2 : proj q₁ t = q₁.1 t := by simp [proj, Function.update_of_ne ht]
            rw [← h1, ← h2, hqp, hq1_proj]
          dsimp only [Woff]
          rw [hpt j (Ne.symm hkj)]
          cases q₁.1 j with
          | inl _ => rfl
          | inr vj =>
            dsimp only
            congr 1
            · congr 1
              exact Finset.prod_congr rfl fun t ht => by rw [hpt t (Finset.ne_of_mem_erase ht)]
            · exact Finset.prod_congr rfl fun t ht => by rw [hpt t (Finset.ne_of_mem_erase ht)]
        let mkQ : V → TIdx E V (r + 1) i := fun vk =>
          ⟨Function.update (proj q₀) k (Sum.inr vk), by
            have : leftPos (Function.update (proj q₀) k (Sum.inr vk)) = (leftPos (proj q₀)).erase k := by
              ext t; by_cases ht : t = k
              · subst ht; simp [leftPos]
              · simp [leftPos, ht]
            rw [this, hcard0]⟩
        have hfib_sum : (∑ q ∈ Finset.univ.filter (fun q : TIdx E V (r + 1) i => proj q = proj q₀),
            Woff q * (match q.1 k with | Sum.inl _ => 0 | Sum.inr vk => θ vk) * u.1 q) =
            Woff q₁ * ∑ vk : V, θ vk * u.1 (mkQ vk) := by
          rw [Finset.mul_sum]
          have hsub : (∑ q ∈ Finset.univ.filter (fun q : TIdx E V (r + 1) i => proj q = proj q₀),
              Woff q * (match q.1 k with | Sum.inl _ => 0 | Sum.inr vk => θ vk) * u.1 q) =
              ∑ q ∈ Finset.univ.filter (fun q : TIdx E V (r + 1) i => proj q = proj q₀ ∧ (q.1 k).isLeft = false),
                Woff q * (match q.1 k with | Sum.inl _ => 0 | Sum.inr vk => θ vk) * u.1 q := by
            symm
            refine Finset.sum_subset (fun q hq => by
              have h := (Finset.mem_filter.mp hq).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩) fun q hq hnot => ?_
            have hqp := (Finset.mem_filter.mp hq).2
            cases hqk : q.1 k with
            | inl _ => simp
            | inr vk =>
              exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp, by simp [hqk]⟩)
          rw [hsub]
          symm
          refine Finset.sum_bij (fun vk _ => mkQ vk) ?_ ?_ ?_ ?_
          · intro vk _
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by simp [mkQ]⟩
            funext t; by_cases ht : t = k
            · subst ht; simp [proj, mkQ]
            · simp [proj, mkQ, Function.update_of_ne ht]
          · intro v1 _ v2 _ heq
            have := congrFun (congrArg Subtype.val heq) k
            simp only [mkQ, Function.update_self] at this
            exact Sum.inr.inj this
          · intro q hq
            have hq2 := (Finset.mem_filter.mp hq).2
            cases hqk : q.1 k with
            | inl _ => exfalso; have := hq2.2; simp [hqk] at this
            | inr vk =>
              refine ⟨vk, Finset.mem_univ _, ?_⟩
              apply Subtype.ext; funext t
              by_cases ht : t = k
              · subst ht; simp [mkQ, hqk]
              · simp only [mkQ, Function.update_of_ne ht]
                rw [← hq2.1]; simp [proj, Function.update_of_ne ht]
          · intro vk _
            have hqp : proj (mkQ vk) = proj q₀ := by
              funext t; by_cases ht : t = k
              · subst ht; simp [proj, mkQ]
              · simp [proj, mkQ, Function.update_of_ne ht]
            rw [hW_const (mkQ vk) hqp]
            simp only [mkQ, Function.update_self]; ring
        rw [hfib_sum, hcontract_at k (proj q₀) hcard0, mul_zero]
      · push Not at hex
        refine Finset.sum_eq_zero fun q hq => ?_
        have hqp := (Finset.mem_filter.mp hq).2
        have hL : (q.1 k).isLeft = true := by
          have := hex q hqp; cases hb : (q.1 k).isLeft <;> simp_all
        cases hqk : q.1 k with
        | inl _ => simp
        | inr _ => simp [hqk] at hL
end KernelHomotopy

section HomologicalHelpers
lemma isQisTrip_of_proj_bijective {L : Type*} [CommRing L]
    {C₀ C₁ C₂ D₀ D₁ D₂ C'₁ D'₁ : Type*}
    [AddCommGroup C₀] [Module L C₀] [AddCommGroup C₁] [Module L C₁] [AddCommGroup C₂] [Module L C₂]
    [AddCommGroup D₀] [Module L D₀] [AddCommGroup D₁] [Module L D₁] [AddCommGroup D₂] [Module L D₂]
    [AddCommGroup C'₁] [Module L C'₁] [AddCommGroup D'₁] [Module L D'₁]
    {dC₀ : C₀ →ₗ[L] C₁} {dC₁ : C₁ →ₗ[L] C₂}
    {dD₀ : D₀ →ₗ[L] D₁} {dD₁ : D₁ →ₗ[L] D₂}
    {f₁ : C₁ →ₗ[L] D₁} {f'₁ : C'₁ →ₗ[L] D'₁}
    (pC₁ : C₁ →ₗ[L] C'₁) (iC₁ : C'₁ →ₗ[L] C₁) (hC₁ : C₁ →ₗ[L] C₀) (hC₂ : C₂ →ₗ[L] C₁)
    (pD₁ : D₁ →ₗ[L] D'₁) (iD₁ : D'₁ →ₗ[L] D₁) (hD₁ : D₁ →ₗ[L] D₀) (hD₂ : D₂ →ₗ[L] D₁)
    (hdC_iC : ∀ x', dC₁ (iC₁ x') = 0)
    (hpC_iC : ∀ x', pC₁ (iC₁ x') = x')
    (hhC : ∀ x, dC₀ (hC₁ x) + hC₂ (dC₁ x) = x - iC₁ (pC₁ x))
    (hpD_dD : ∀ w, pD₁ (dD₀ w) = 0)
    (hhD : ∀ y, dD₀ (hD₁ y) + hD₂ (dD₁ y) = y - iD₁ (pD₁ y))
    (hf_ker : ∀ x, dC₁ x = 0 → dD₁ (f₁ x) = 0)
    (hp_comm : ∀ x, pD₁ (f₁ x) = f'₁ (pC₁ x))
    (hbij : Function.Bijective f'₁) :
    IsQisTrip dC₀ dC₁ dD₀ dD₁ f₁ := by
  constructor
  · intro y hy
    obtain ⟨x', hx'⟩ := hbij.2 (pD₁ y)
    let x := iC₁ x'
    have hdx : dC₁ x = 0 := hdC_iC x'
    have hdz : dD₁ (y - f₁ x) = 0 := by rw [map_sub, hy, hf_ker x hdx, sub_self]
    have hpz : pD₁ (y - f₁ x) = 0 := by rw [map_sub, hp_comm, hpC_iC, hx', sub_self]
    have hh := hhD (y - f₁ x)
    rw [hdz, hpz, map_zero, map_zero, add_zero, sub_zero] at hh
    exact ⟨x, hD₁ (y - f₁ x), hdx, by rw [hh, add_sub_cancel]⟩
  · intro x w hdx hfw
    have hpx0 : f'₁ (pC₁ x) = 0 := by rw [← hp_comm, hfw, hpD_dD]
    have hp0 : pC₁ x = 0 := hbij.1 (hpx0.trans (map_zero f'₁).symm)
    have hh := hhC x
    rw [hdx, hp0, map_zero, map_zero, add_zero, sub_zero] at hh
    exact ⟨hC₁ x, hh⟩
def intSignL (L : Type*) [CommRing L] (q : ℤ) : L :=
  if q % 2 = 0 then 1 else -1
lemma intSignL_sq (L : Type*) [CommRing L] (q : ℤ) :
    intSignL L q * intSignL L q = 1 := by
  dsimp only [intSignL]; split_ifs <;> ring
lemma intSignL_add_one (L : Type*) [CommRing L] (q : ℤ) :
    intSignL L (q + 1) = -intSignL L q := by
  dsimp only [intSignL]
  by_cases h1 : q % 2 = 0
  · rw [if_neg (by omega), if_pos h1]
  · rw [if_pos (by omega), if_neg h1]; ring
lemma intSignL_sub_one (L : Type*) [CommRing L] (q : ℤ) :
    intSignL L (q - 1) = -intSignL L q := by
  have h := intSignL_add_one L (q - 1)
  rw [sub_add_cancel] at h
  calc intSignL L (q - 1) = -(-intSignL L (q - 1)) := (neg_neg _).symm
    _ = -intSignL L q := by rw [← h]
lemma intSignL_neg_nat (L : Type*) [CommRing L] (j : ℕ) :
    intSignL L (-(j : ℤ)) = (-1 : L) ^ j := by
  induction j with
  | zero => simp [intSignL]
  | succ j ih =>
    have h : -((j + 1 : ℕ) : ℤ) = -(j : ℤ) - 1 := by omega
    rw [h, intSignL_sub_one, ih, pow_succ]; ring
end HomologicalHelpers
section KernelComplex
variable (L : Type) [CommRing L] [Algebra ℂ L]
def castSymMod {E V : Type} {r i₁ i₂ : ℕ} (h : i₁ = i₂) :
    SymMod L E V r i₁ ≃ₗ[L] SymMod L E V r i₂ :=
  h ▸ LinearEquiv.refl L _
omit [Algebra ℂ L] in
lemma castSymMod_val {E V : Type} {r i₁ i₂ : ℕ} (h : i₁ = i₂)
    (u : SymMod L E V r i₁) (f : TIdx E V r i₂) :
    (castSymMod L h u).1 f = u.1 ⟨f.1, h ▸ f.2⟩ := by
  subst h; rfl
abbrev KMod (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r' k : ℕ) : Submodule L (SymMod L E V (r' + 1) k) :=
  LinearMap.ker (contractSym L θ r' k)
def castKMod {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {r' k₁ k₂ : ℕ} (h : k₁ = k₂) :
    KMod L E V θ r' k₁ ≃ₗ[L] KMod L E V θ r' k₂ :=
  h ▸ LinearEquiv.refl L _
def diffK {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (r' k : ℕ) :
    KMod L E V θ r' (k + 1) →ₗ[L] KMod L E V θ r' k where
  toFun u :=
    ⟨diffSym L φ (r' + 1) k u.1, by
      rw [LinearMap.mem_ker, contractSym_comm_diff L φ θ hθφ r' k u.1,
        LinearMap.mem_ker.mp u.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
def mapK {E₁ V₁ E₂ V₂ : Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (fE : Matrix E₂ E₁ L) (fV : Matrix V₂ V₁ L) (θ₁ : V₁ → L) (θ₂ : V₂ → L)
    (hθ : ∀ v₁ : V₁, ∑ v₂ : V₂, θ₂ v₂ * fV v₂ v₁ = θ₁ v₁) (r' k : ℕ) :
    KMod L E₁ V₁ θ₁ r' k →ₗ[L] KMod L E₂ V₂ θ₂ r' k where
  toFun u :=
    ⟨mapSym L fE fV (r' + 1) k u.1, by
      rw [LinearMap.mem_ker, contractSym_natural L fE fV θ₁ θ₂ hθ r' k u.1,
        LinearMap.mem_ker.mp u.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
noncomputable def homotopyK {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L)
    (θ : V → L) (hθQV : ∀ v' : V, ∑ v : V, θ v * QV v v' = θ v') (r' k : ℕ) :
    KMod L E V θ r' k →ₗ[L] KMod L E V θ r' (k + 1) where
  toFun u :=
    ⟨homotopySym L QE QV Hmat (r' + 1) k u.1,
      contractSym_homotopySym_eq_zero L QE QV Hmat θ hθQV r' k u.1 (LinearMap.mem_ker.mp u.2)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
omit [Algebra ℂ L] in
lemma KMod_split_subsingleton (r' k : ℕ) (hk : k ≤ r') :
    Subsingleton (KMod L (Fin (r' + 1)) Unit (fun _ => 1) r' k) := by
  refine ⟨fun u v => Subtype.ext (Subtype.ext (funext fun f => ?_))⟩
  have hzero : ∀ w : KMod L (Fin (r' + 1)) Unit (fun _ => 1) r' k, w.1.1 f = 0 := by
    intro w
    have hex : ∃ t₀ : Fin (r' + 1), ¬ (f.1 t₀).isLeft = true := by
      by_contra hall; push Not at hall
      have huniv : leftPos f.1 = Finset.univ := by ext t; simp [leftPos, hall t]
      have hc : (leftPos f.1).card = r' + 1 := by rw [huniv, Finset.card_univ, Fintype.card_fin]
      rw [f.2] at hc; omega
    obtain ⟨t₀, ht₀⟩ := hex
    let σ : Equiv.Perm (Fin (r' + 1)) := Equiv.swap t₀ (Fin.last r')
    have hlast : ¬ ((permAct σ⁻¹ f).1 (Fin.last r')).isLeft = true := by
      change ¬ (f.1 (σ (Fin.last r'))).isLeft = true
      rw [show σ (Fin.last r') = t₀ from Equiv.swap_apply_right t₀ (Fin.last r')]
      exact ht₀
    have hlast_eq : (permAct σ⁻¹ f).1 (Fin.last r') = Sum.inr () := by
      cases h : (permAct σ⁻¹ f).1 (Fin.last r') with
      | inl _ => exfalso; exact hlast (by simp [h])
      | inr u => cases u; rfl
    let g : TIdx (Fin (r' + 1)) Unit r' k := initRight (permAct σ⁻¹ f) (by simpa using hlast)
    have hsnoc : snocRight g () = permAct σ⁻¹ f := by
      apply Subtype.ext; funext t
      refine Fin.lastCases ?_ ?_ t
      · simp [snocRight, hlast_eq]
      · intro s; simp [snocRight, g, initRight]
    have hcw := congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp w.2)) g
    change ∑ _v : Unit, (1 : L) * w.1.1 (snocRight g ()) = 0 at hcw
    simp only [Fintype.sum_unique, one_mul, hsnoc] at hcw
    have hsym := congrFun (w.1.2 σ) f
    dsimp only [permT, LinearMap.coe_mk, AddHom.coe_mk] at hsym
    rw [hcw, mul_zero] at hsym
    exact hsym.symm
  rw [hzero u, hzero v]
noncomputable def KMod_split_topEquiv (r' : ℕ) :
    KMod L (Fin (r' + 1)) Unit (fun _ => 1) r' (r' + 1) ≃ₗ[L] L where
  toFun u := u.1.1 (topIdx (r' + 1))
  invFun c :=
    ⟨c • topGenSym L (r' + 1), by
      rw [LinearMap.mem_ker]
      apply Subtype.ext; funext g
      have hle : (leftPos g.1).card ≤ Fintype.card (Fin r') := Finset.card_le_univ _
      rw [Fintype.card_fin, g.2] at hle; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := Subtype.ext (eq_smul_topGenSym L (r' + 1) u.1).symm
  right_inv c := by
    change (c • topGenSym L (r' + 1)).1 (topIdx (r' + 1)) = c
    simp [topGenSym_topIdx]
def KObj (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r' : ℕ) (p : ℤ) : Type :=
  PLift (-((r' + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0) → KMod L E V θ r' (-p).toNat
instance instAddCommGroupKObj (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r' : ℕ) (p : ℤ) : AddCommGroup (KObj L E V θ r' p) :=
  Pi.addCommGroup
instance instModuleKObj (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r' : ℕ) (p : ℤ) : Module L (KObj L E V θ r' p) :=
  Pi.module _ _ _
def castKObj {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {r' : ℕ} {p₁ p₂ : ℤ} (h : p₁ = p₂) :
    KObj L E V θ r' p₁ ≃ₗ[L] KObj L E V θ r' p₂ :=
  h ▸ LinearEquiv.refl L _
omit [Algebra ℂ L] in
lemma castKObj_rfl {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {r' : ℕ} {p : ℤ} (h : p = p) (x : KObj L E V θ r' p) :
    castKObj L h x = x := rfl
omit [Algebra ℂ L] in
lemma castKObj_trans {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {r' : ℕ} {p₁ p₂ p₃ : ℤ} (h₁ : p₁ = p₂) (h₂ : p₂ = p₃)
    (x : KObj L E V θ r' p₁) :
    castKObj L h₂ (castKObj L h₁ x) = castKObj L (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl
def kObjEquiv {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r' k : ℕ) {p : ℤ} (hp : -((r' + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0)
    (hk : (-p).toNat = k) :
    KObj L E V θ r' p ≃ₗ[L] KMod L E V θ r' k where
  toFun x := castKMod L hk (x (PLift.up hp))
  invFun u _ := castKMod L hk.symm u
  map_add' _ _ := map_add _ _ _
  map_smul' c x := by
    change castKMod L hk (c • x (PLift.up hp)) = c • castKMod L hk (x (PLift.up hp))
    exact map_smul _ _ _
  left_inv x := funext fun _ => by subst hk; rfl
  right_inv u := by subst hk; rfl
omit [Algebra ℂ L] in
lemma kObjEquiv_symm_comp {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r' k₁ k₂ : ℕ) {p : ℤ} (hp : -((r' + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0)
    (hk₁ : (-p).toNat = k₁) (hk₂ : (-p).toNat = k₂) (u : KMod L E V θ r' k₁) :
    kObjEquiv L θ r' k₂ hp hk₂ ((kObjEquiv L θ r' k₁ hp hk₁).symm u) =
      castKMod L (hk₁.symm.trans hk₂) u := by
  subst hk₁; subst hk₂
  exact (kObjEquiv L θ r' (-p).toNat hp rfl).apply_symm_apply u
omit [Algebra ℂ L] in
lemma kObjEquiv_castKObj {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r' k : ℕ) {p₁ p₂ : ℤ} (hp : p₁ = p₂)
    (h1 : -((r' + 1 : ℕ) : ℤ) ≤ p₁ ∧ p₁ ≤ 0) (h2 : -((r' + 1 : ℕ) : ℤ) ≤ p₂ ∧ p₂ ≤ 0)
    (hk1 : (-p₁).toNat = k) (hk2 : (-p₂).toNat = k) (x : KObj L E V θ r' p₁) :
    kObjEquiv L θ r' k h2 hk2 (castKObj L hp x) = kObjEquiv L θ r' k h1 hk1 x := by
  subst hp; rfl
omit [Algebra ℂ L] in
lemma kObj_subsingleton_of_not {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r' : ℕ) {p : ℤ} (hp : ¬ (-((r' + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0)) :
    Subsingleton (KObj L E V θ r' p) :=
  ⟨fun _ _ => funext fun h => absurd h.down hp⟩
omit [Algebra ℂ L] in
lemma KObj_split_subsingleton (r' : ℕ) {p : ℤ} (hp : p ≠ -((r' + 1 : ℕ) : ℤ)) :
    Subsingleton (KObj L (Fin (r' + 1)) Unit (fun _ => 1) r' p) := by
  by_cases hrg : -((r' + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0
  · let e := kObjEquiv L (E := Fin (r' + 1)) (V := Unit) (fun _ => 1) r' (-p).toNat hrg rfl
    have := KMod_split_subsingleton L r' (-p).toNat (by omega)
    exact e.injective.subsingleton
  · exact kObj_subsingleton_of_not L (fun _ => 1) r' hrg
def KDiff {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (r' : ℕ) (p : ℤ) :
    KObj L E V θ r' p →ₗ[L] KObj L E V θ r' (p + 1) :=
  if h : -((r' + 1 : ℕ) : ℤ) ≤ p ∧ p < 0 then
    (kObjEquiv L θ r' (-(p + 1)).toNat (by omega) rfl).symm.toLinearMap.comp
      ((diffK L φ θ hθφ r' (-(p + 1)).toNat).comp
        (kObjEquiv L θ r' ((-(p + 1)).toNat + 1) (by omega) (by omega)).toLinearMap)
  else 0
lemma KDiff_kObjEquiv {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (r' k : ℕ) {p : ℤ}
    (hp : -((r' + 1 : ℕ) : ℤ) ≤ p ∧ p < 0) (hk : (-(p + 1)).toNat = k) (x : KObj L E V θ r' p) :
    kObjEquiv L θ r' k (by omega) hk (KDiff L φ θ hθφ r' p x) =
      diffK L φ θ hθφ r' k (kObjEquiv L θ r' (k + 1) (by omega) (by omega) x) := by
  subst hk
  unfold KDiff; rw [dif_pos hp]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
lemma KDiff_castKObj {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (r' : ℕ) {p₁ p₂ : ℤ}
    (h : p₁ = p₂) (x : KObj L E V θ r' p₁) :
    KDiff L φ θ hθφ r' p₂ (castKObj L h x) = castKObj L (congrArg (· + 1) h) (KDiff L φ θ hθφ r' p₁ x) := by
  subst h; rfl
def KMap {E₁ V₁ E₂ V₂ : Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (fE : Matrix E₂ E₁ L) (fV : Matrix V₂ V₁ L) (θ₁ : V₁ → L) (θ₂ : V₂ → L)
    (hθ : ∀ v₁ : V₁, ∑ v₂ : V₂, θ₂ v₂ * fV v₂ v₁ = θ₁ v₁) (r' : ℕ) (p : ℤ) :
    KObj L E₁ V₁ θ₁ r' p →ₗ[L] KObj L E₂ V₂ θ₂ r' p :=
  if h : -((r' + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 then
    (kObjEquiv L θ₂ r' (-p).toNat h rfl).symm.toLinearMap.comp
      ((mapK L fE fV θ₁ θ₂ hθ r' (-p).toNat).comp
        (kObjEquiv L θ₁ r' (-p).toNat h rfl).toLinearMap)
  else 0
lemma KMap_kObjEquiv {E₁ V₁ E₂ V₂ : Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (fE : Matrix E₂ E₁ L) (fV : Matrix V₂ V₁ L) (θ₁ : V₁ → L) (θ₂ : V₂ → L)
    (hθ : ∀ v₁ : V₁, ∑ v₂ : V₂, θ₂ v₂ * fV v₂ v₁ = θ₁ v₁) (r' k : ℕ) {p : ℤ}
    (hp : -((r' + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0) (hk : (-p).toNat = k) (x : KObj L E₁ V₁ θ₁ r' p) :
    kObjEquiv L θ₂ r' k hp hk (KMap L fE fV θ₁ θ₂ hθ r' p x) =
      mapK L fE fV θ₁ θ₂ hθ r' k (kObjEquiv L θ₁ r' k hp hk x) := by
  subst hk
  unfold KMap; rw [dif_pos hp]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
lemma KMap_castKObj {E₁ V₁ E₂ V₂ : Type} [Fintype E₁] [DecidableEq E₁] [Fintype V₁] [DecidableEq V₁]
    [Fintype E₂] [DecidableEq E₂] [Fintype V₂] [DecidableEq V₂]
    (fE : Matrix E₂ E₁ L) (fV : Matrix V₂ V₁ L) (θ₁ : V₁ → L) (θ₂ : V₂ → L)
    (hθ : ∀ v₁ : V₁, ∑ v₂ : V₂, θ₂ v₂ * fV v₂ v₁ = θ₁ v₁) (r' : ℕ) {p₁ p₂ : ℤ}
    (h : p₁ = p₂) (x : KObj L E₁ V₁ θ₁ r' p₁) :
    KMap L fE fV θ₁ θ₂ hθ r' p₂ (castKObj L h x) = castKObj L h (KMap L fE fV θ₁ θ₂ hθ r' p₁ x) := by
  subst h; rfl
noncomputable def KHomotopy {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L)
    (θ : V → L) (hθQV : ∀ v' : V, ∑ v : V, θ v * QV v v' = θ v') (r' : ℕ) (p : ℤ) :
    KObj L E V θ r' p →ₗ[L] KObj L E V θ r' (p - 1) :=
  if h : -((r' + 1 : ℕ) : ℤ) < p ∧ p ≤ 0 then
    (kObjEquiv L θ r' ((-p).toNat + 1) (by omega) (by omega)).symm.toLinearMap.comp
      ((homotopyK L QE QV Hmat θ hθQV r' (-p).toNat).comp
        (kObjEquiv L θ r' (-p).toNat (by omega) rfl).toLinearMap)
  else 0
lemma KHomotopy_castKObj {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (QE : Matrix E E L) (QV : Matrix V V L) (Hmat : Matrix E V L)
    (θ : V → L) (hθQV : ∀ v' : V, ∑ v : V, θ v * QV v v' = θ v') (r' : ℕ) {p₁ p₂ : ℤ}
    (h : p₁ = p₂) (x : KObj L E V θ r' p₁) :
    KHomotopy L QE QV Hmat θ hθQV r' p₂ (castKObj L h x) =
      castKObj L (congrArg (· - 1) h) (KHomotopy L QE QV Hmat θ hθQV r' p₁ x) := by
  subst h; rfl
lemma split_mapI_comm_diff {E V E' V' : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
    {φ : V → E → L} (S : SplitModelData L E V E' V' (Matrix.of φ)) (r i : ℕ) (u : SymMod L E' V' r (i + 1)) :
    diffSym L φ r i (mapSym L S.iE S.iV r (i + 1) u) = 0 := S.mapI_comm_diff r i u
lemma split_homotopy_eq {E V E' V' : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
    {φ : V → E → L} (S : SplitModelData L E V E' V' (Matrix.of φ)) (r i : ℕ) (u : SymMod L E V r i) :
    diffSym L φ r i (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H r i u) +
      (match i, u with
       | 0, _ => 0
       | i' + 1, u => homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H r i' (diffSym L φ r i' u)) =
    u - mapSym L S.iE S.iV r i (mapSym L S.pE S.pV r i u) := S.homotopy_eq r i u
lemma KObj_split_identities {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : V → E → L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit (Matrix.of φ))
    (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0)
    (hθL : ∀ v, S.pV () v = θ v) :
    let hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v := fun v => by simp [hθL]
    let hθI : ∀ _ : Unit, ∑ v : V, θ v * S.iV v () = (1 : L) := fun _ => by
      have := congrFun (congrFun S.hpiV ()) (); simpa [Matrix.mul_apply, hθL] using this
    let hθQV : ∀ v' : V, ∑ v : V, θ v * (S.iV * S.pV) v v' = θ v' := fun v' => by
      calc ∑ v : V, θ v * (S.iV * S.pV) v v'
          = ∑ v : V, (θ v * S.iV v ()) * θ v' :=
            Finset.sum_congr rfl fun v _ => by simp [Matrix.mul_apply, hθL]; ring
        _ = (∑ v : V, θ v * S.iV v ()) * θ v' := (Finset.sum_mul _ _ _).symm
        _ = θ v' := by rw [hθI (), one_mul]
    (∀ p x, KMap L S.pE S.pV θ (fun _ => 1) hθP r' (p + 1) (KDiff L φ θ hθφ r' p x) = 0) ∧
    (∀ p x', KDiff L φ θ hθφ r' p (KMap L S.iE S.iV (fun _ => 1) θ hθI r' p x') = 0) ∧
    (∀ p x,
      castKObj L (sub_add_cancel p 1) (KDiff L φ θ hθφ r' (p - 1)
        (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' p x)) +
      castKObj L (add_sub_cancel_right p 1) (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' (p + 1)
        (KDiff L φ θ hθφ r' p x)) =
      x - KMap L S.iE S.iV (fun _ => 1) θ hθI r' p (KMap L S.pE S.pV θ (fun _ => 1) hθP r' p x)) := by
  intro hθP hθI hθQV
  refine ⟨?_, ?_, ?_⟩
  · intro p x
    by_cases h : -((r' + 1 : ℕ) : ℤ) ≤ p ∧ p < 0
    · apply (kObjEquiv L (fun _ => 1) r' (-(p + 1)).toNat (by omega) rfl).injective
      rw [map_zero, KMap_kObjEquiv L S.pE S.pV θ (fun _ => 1) hθP r' _ (by omega) rfl,
          KDiff_kObjEquiv L φ θ hθφ r' _ h rfl]
      exact Subtype.ext (S.mapP_comm_diff (r' + 1) (-(p + 1)).toNat _)
    · unfold KDiff; rw [dif_neg h, LinearMap.zero_apply, map_zero]
  · intro p x'
    by_cases h : -((r' + 1 : ℕ) : ℤ) ≤ p ∧ p < 0
    · apply (kObjEquiv L θ r' (-(p + 1)).toNat (by omega) rfl).injective
      rw [map_zero, KDiff_kObjEquiv L φ θ hθφ r' _ h rfl,
          KMap_kObjEquiv L S.iE S.iV (fun _ => 1) θ hθI r' _ (by omega) (by omega)]
      exact Subtype.ext (S.mapI_comm_diff (r' + 1) (-(p + 1)).toNat _)
    · unfold KDiff; rw [dif_neg h]; rfl
  · intro p x
    by_cases hrg : -((r' + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0
    · have hmain : ∀ (k : ℕ) (hk : (-p).toNat = k),
          kObjEquiv L θ r' k hrg hk
            (castKObj L (sub_add_cancel p 1) (KDiff L φ θ hθφ r' (p - 1)
              (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' p x)) +
            castKObj L (add_sub_cancel_right p 1) (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' (p + 1)
              (KDiff L φ θ hθφ r' p x))) =
          kObjEquiv L θ r' k hrg hk
            (x - KMap L S.iE S.iV (fun _ => 1) θ hθI r' p (KMap L S.pE S.pV θ (fun _ => 1) hθP r' p x)) := by
        intro k hk
        rw [map_add, map_sub,
            kObjEquiv_castKObj L θ r' k (sub_add_cancel p 1) (by omega) hrg (by omega) hk,
            kObjEquiv_castKObj L θ r' k (add_sub_cancel_right p 1) (by omega) hrg (by omega) hk,
            KMap_kObjEquiv L S.iE S.iV (fun _ => 1) θ hθI r' k hrg hk,
            KMap_kObjEquiv L S.pE S.pV θ (fun _ => 1) hθP r' k hrg hk]
        let u : KMod L E V θ r' k := kObjEquiv L θ r' k hrg hk x
        have hT1 : kObjEquiv L θ r' k (by omega) (by omega)
            (KDiff L φ θ hθφ r' (p - 1) (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' p x)) =
            diffK L φ θ hθφ r' k (homotopyK L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' k u) := by
          by_cases hgt : -((r' + 1 : ℕ) : ℤ) < p
          · rw [KDiff_kObjEquiv L φ θ hθφ r' k (by omega) (by omega)]
            congr 1
            unfold KHomotopy; rw [dif_pos ⟨hgt, hrg.2⟩]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            rw [kObjEquiv_symm_comp L θ r' ((-p).toNat + 1) (k + 1) (by omega) (by omega) (by omega)]
            subst hk; rfl
          · have hp_top : p = -((r' + 1 : ℕ) : ℤ) := by omega
            have hsub : Subsingleton (KObj L E V θ r' (p - 1)) := kObj_subsingleton_of_not L θ r' (by omega)
            rw [hsub.elim (KHomotopy _ _ _ _ _ _ _ _ x) 0, map_zero, map_zero]
            symm
            apply Subtype.ext
            have h0 : homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) k u.1 = 0 := by
              apply Subtype.ext; funext f
              have hle : (leftPos f.1).card ≤ Fintype.card (Fin (r' + 1)) := Finset.card_le_univ _
              rw [Fintype.card_fin, f.2] at hle; omega
            change diffSym L φ (r' + 1) k (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) k u.1) = 0
            rw [h0, map_zero]
        rw [hT1]
        cases k with
        | zero =>
          have hp0 : p = 0 := by omega
          have hT2 : kObjEquiv L θ r' 0 (by omega) (by omega)
              (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' (p + 1) (KDiff L φ θ hθφ r' p x)) = 0 := by
            unfold KDiff; rw [dif_neg (by omega), LinearMap.zero_apply, map_zero, map_zero]
          rw [hT2]
          apply Subtype.ext
          exact S.homotopy_eq (r' + 1) 0 u.1
        | succ k' =>
          have hp_lt : p < 0 := by omega
          have h1 : -((r' + 1 : ℕ) : ℤ) < p + 1 ∧ p + 1 ≤ 0 := by omega
          have hT2 : kObjEquiv L θ r' (k' + 1) (by omega) (by omega)
              (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' (p + 1) (KDiff L φ θ hθφ r' p x)) =
              homotopyK L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' k' (diffK L φ θ hθφ r' k' u) := by
            unfold KHomotopy; rw [dif_pos h1]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            rw [kObjEquiv_symm_comp L θ r' ((-(p + 1)).toNat + 1) (k' + 1) (by omega) (by omega) (by omega)]
            have hk' : (-(p + 1)).toNat = k' := by omega
            subst hk'
            dsimp only [castKMod, LinearEquiv.refl_apply]
            congr 1
            exact KDiff_kObjEquiv L φ θ hθφ r' (-(p + 1)).toNat ⟨hrg.1, hp_lt⟩ rfl x
          rw [hT2]
          apply Subtype.ext
          exact S.homotopy_eq (r' + 1) (k' + 1) u.1
      exact (kObjEquiv L θ r' (-p).toNat hrg rfl).injective (hmain (-p).toNat rfl)
    · exact (kObj_subsingleton_of_not L θ r' hrg).elim _ _
end KernelComplex
section SymValAndHomMod
variable (L : Type) [CommRing L] [Algebra ℂ L]
def SymValMod (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (r i : ℕ) (M : Type*) [AddCommGroup M] [Module L M] : Submodule L (TIdx E V r i → M) where
  carrier := { α | ∀ (σ : Equiv.Perm (Fin r)) (f : TIdx E V r i),
    unitSign L (koszulSignSet σ⁻¹ (leftPos f.1) f.2) • α (permAct σ⁻¹ f) = α f }
  zero_mem' _ _ := smul_zero _
  add_mem' {α β} hα hβ σ f := by
    simp only [Pi.add_apply, smul_add, hα σ f, hβ σ f]
  smul_mem' c {α} hα σ f := by
    simp only [Pi.smul_apply, smul_comm _ c, hα σ f]
lemma permT_single {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (σ : Equiv.Perm (Fin r)) (g : TIdx E V r i) :
    permT L σ (Pi.single g (1 : L)) =
      unitSign L (koszulSignSet σ (leftPos g.1) g.2) • Pi.single (permAct σ g) (1 : L) := by
  funext h
  dsimp only [permT, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
  by_cases hh : h = permAct σ g
  · subst hh
    rw [← permAct_mul, inv_mul_cancel, permAct_one, Pi.single_eq_same, Pi.single_eq_same,
        mul_one, mul_one, koszulSignSet_inv_permAct]
  · have hne : permAct σ⁻¹ h ≠ g := fun heq => hh (by rw [← heq, ← permAct_mul, mul_inv_cancel, permAct_one])
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hh, mul_zero, mul_zero]
lemma reynoldsT_permT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (σ : Equiv.Perm (Fin r)) (u : TMod L E V r i) :
    reynoldsT L E V r i (permT L σ u) = reynoldsT L E V r i u := by
  apply Subtype.ext; funext f
  change (algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) • ∑ τ : Equiv.Perm (Fin r), permT L τ (permT L σ u)) f =
    (algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) • ∑ τ : Equiv.Perm (Fin r), permT L τ u) f
  simp only [Pi.smul_apply, Finset.sum_apply]
  congr 1
  simp_rw [← permT_mul]
  exact Equiv.sum_comp (Equiv.mulRight σ) (fun τ => permT L τ u f)
noncomputable def symValEquiv (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (r i : ℕ) (M : Type*) [AddCommGroup M] [Module L M] :
    SymValMod L E V r i M ≃ₗ[L] (SymMod L E V r i →ₗ[L] M) where
  toFun α :=
    { toFun := fun u => ∑ f : TIdx E V r i, u.1 f • α.1 f
      map_add' := fun u₁ u₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
          Finset.smul_sum, mul_smul] }
  invFun Φ :=
    ⟨fun f => Φ (reynoldsT L E V r i (Pi.single f (1 : L))), fun σ f => by
      have h1 := reynoldsT_permT L σ (Pi.single (permAct σ⁻¹ f) (1 : L))
      rw [permT_single, map_smul, ← permAct_mul, mul_inv_cancel, permAct_one] at h1
      have hks : koszulSignSet σ (leftPos (permAct σ⁻¹ f).1) (permAct σ⁻¹ f).2 =
          koszulSignSet σ⁻¹ (leftPos f.1) f.2 := by
        have := koszulSignSet_inv_permAct σ⁻¹ f
        simpa using this
      rw [hks] at h1
      have h2 := congrArg Φ h1
      rw [map_smul] at h2
      have hsq : unitSign L (koszulSignSet σ⁻¹ (leftPos f.1) f.2) *
          unitSign L (koszulSignSet σ⁻¹ (leftPos f.1) f.2) = 1 := by
        rw [← unitSign_mul, Int.units_mul_self, unitSign_one]
      calc unitSign L (koszulSignSet σ⁻¹ (leftPos f.1) f.2) • Φ (reynoldsT L E V r i (Pi.single (permAct σ⁻¹ f) 1))
          = unitSign L (koszulSignSet σ⁻¹ (leftPos f.1) f.2) •
              (unitSign L (koszulSignSet σ⁻¹ (leftPos f.1) f.2) • Φ (reynoldsT L E V r i (Pi.single f 1))) := by
              rw [h2]
        _ = (unitSign L (koszulSignSet σ⁻¹ (leftPos f.1) f.2) *
              unitSign L (koszulSignSet σ⁻¹ (leftPos f.1) f.2)) • Φ (reynoldsT L E V r i (Pi.single f 1)) := by
              rw [smul_smul]
        _ = Φ (reynoldsT L E V r i (Pi.single f 1)) := by rw [hsq, one_smul]⟩
  map_add' α₁ α₂ := LinearMap.ext fun u => by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c α := LinearMap.ext fun u => by
    simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_smul_of_tower, Pi.smul_apply, Finset.smul_sum, smul_comm _ c]
  left_inv α := by
    apply Subtype.ext; funext f
    change ∑ g : TIdx E V r i, (reynoldsT L E V r i (Pi.single f (1 : L))).1 g • α.1 g = α.1 f
    have hrey : ∀ g, (reynoldsT L E V r i (Pi.single f (1 : L))).1 g =
        algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin r), permT L σ (Pi.single f 1) g := fun g => by
      change (algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin r), permT L σ (Pi.single f 1)) g = _
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    simp_rw [hrey, mul_smul, ← Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin r),
        (∑ g : TIdx E V r i, permT L σ (Pi.single f (1 : L)) g • α.1 g) = α.1 f := fun σ => by
      simp_rw [permT_single, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (permAct σ f)]
      · rw [Pi.single_eq_same, mul_one]
        have := α.2 σ⁻¹ f
        simpa using this
      · intro g _ hne; rw [Pi.single_eq_of_ne hne, mul_zero, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul L, smul_smul]
    have h1 : algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) * (Nat.factorial r : L) = 1 := by
      have hnat : (Nat.factorial r : L) = algebraMap ℂ L (Nat.factorial r : ℂ) := by simp
      rw [hnat, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)), map_one]
    rw [h1, one_smul]
  right_inv Φ := by
    apply LinearMap.ext; intro u
    change ∑ f : TIdx E V r i, u.1 f • Φ (reynoldsT L E V r i (Pi.single f (1 : L))) = Φ u
    have hlin : (∑ f : TIdx E V r i, u.1 f • Φ (reynoldsT L E V r i (Pi.single f (1 : L)))) =
        Φ (reynoldsT L E V r i (∑ f : TIdx E V r i, u.1 f • Pi.single f (1 : L))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun f _ => by rw [map_smul, map_smul]
    rw [hlin]
    have hu : (∑ f : TIdx E V r i, u.1 f • Pi.single f (1 : L)) = u.1 := by
      funext g
      rw [Finset.sum_apply, Finset.sum_eq_single g]
      · simp
      · intro f _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ g) h
    rw [hu, reynoldsT_incl]
lemma symValEquiv_symm_comp_diffSym {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {M : Type*} [AddCommGroup M] [Module L M]
    (φ : V → E → L) (r i : ℕ) (Φ : SymMod L E V r i →ₗ[L] M) (f : TIdx E V r (i + 1)) :
    ((symValEquiv L E V r (i + 1) M).symm (Φ.comp (diffSym L φ r i))).1 f =
      ∑ j : Fin r, match hf : f.1 j with
        | Sum.inr _ => (0 : M)
        | Sum.inl e => ((-1 : L) ^ leftRank (leftPos f.1) j) •
            ∑ v : V, φ v e • ((symValEquiv L E V r i M).symm Φ).1 (updateRight f j (by rw [hf]; simp) v) := by
  let α := (symValEquiv L E V r i M).symm Φ
  have hΦ : Φ = symValEquiv L E V r i M α := ((symValEquiv L E V r i M).apply_symm_apply Φ).symm
  change Φ (diffSym L φ r i (reynoldsT L E V r (i + 1) (Pi.single f 1))) = _
  rw [hΦ]
  change ∑ g : TIdx E V r i, (diffT L φ r i (reynoldsT L E V r (i + 1) (Pi.single f 1)).1 g) • α.1 g = _
  have hcomm : diffT L φ r i (reynoldsT L E V r (i + 1) (Pi.single f 1)).1 =
      (reynoldsT L E V r i (diffT L φ r i (Pi.single f 1))).1 := by
    have hrey : ∀ (k : ℕ) (w : TMod L E V r k),
        (reynoldsT L E V r k w).1 =
        algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin r), permT L σ w := fun _ _ => rfl
    rw [hrey, hrey, map_smul, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun σ _ => diffT_permT L φ r i σ (Pi.single f 1)
  rw [hcomm]
  have hrey_drop : ∀ w : TMod L E V r i,
      (∑ g : TIdx E V r i, (reynoldsT L E V r i w).1 g • α.1 g) = ∑ g : TIdx E V r i, w g • α.1 g := by
    intro w
    have hw : w = ∑ h : TIdx E V r i, w h • Pi.single h (1 : L) := by
      funext g; rw [Finset.sum_apply, Finset.sum_eq_single g]
      · simp
      · intro h _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ g) h
    conv_lhs => rw [hw, map_sum]
    simp_rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp_rw [map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    congr 1
    exact congrFun (congrArg Subtype.val ((symValEquiv L E V r i M).left_inv α)) h
  rw [hrey_drop]
  have hsingle : ∀ g : TIdx E V r i,
      diffT L φ r i (Pi.single (M := fun _ => L) f (1 : L)) g =
        ∑ j : Fin r, match hg : g.1 j with
          | Sum.inl _ => (0 : L)
          | Sum.inr v => ((-1 : L) ^ leftRank (leftPos g.1) j) *
              ∑ e : E, φ v e * (Pi.single (M := fun _ => L) f (1 : L) (updateLeft g j (by rw [hg]; simp) e)) :=
    fun _ => rfl
  simp_rw [hsingle, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · rename_i _ hfj
    refine Finset.sum_eq_zero fun g _ => ?_
    split
    · exact zero_smul L _
    · rename_i v hg
      have h0 : ∑ e : E, φ v e * Pi.single (M := fun _ => L) f (1 : L) (updateLeft g j (by rw [hg]; simp) e) = 0 := by
        refine Finset.sum_eq_zero fun e _ => ?_
        have hne : updateLeft g j (by rw [hg]; simp) e ≠ f := fun heq => by
          have := congrFun (congrArg Subtype.val heq) j
          simp only [updateLeft, Function.update_self, hfj] at this; cases this
        rw [Pi.single_eq_of_ne hne, mul_zero]
      rw [h0, mul_zero, zero_smul]
  · rename_i e₀ hfj
    rw [Finset.smul_sum]
    have hterm : ∀ g : TIdx E V r i,
        (match hg : g.1 j with
          | Sum.inl _ => (0 : L)
          | Sum.inr v => ((-1 : L) ^ leftRank (leftPos g.1) j) *
              ∑ e : E, φ v e * Pi.single (M := fun _ => L) f (1 : L) (updateLeft g j (by rw [hg]; simp) e)) • α.1 g =
        match hg : g.1 j with
          | Sum.inl _ => (0 : M)
          | Sum.inr v =>
            if g = updateRight f j (by rw [hfj]; simp) v then
              ((-1 : L) ^ leftRank (leftPos f.1) j) • (φ v e₀ • α.1 (updateRight f j (by rw [hfj]; simp) v))
            else 0 := fun g => by
      split
      · exact zero_smul L _
      · rename_i v hg
        by_cases hgf : g = updateRight f j (by rw [hfj]; simp) v
        · rw [if_pos hgf]
          have hupd : updateLeft g j (by rw [hg]; simp) e₀ = f := by
            apply Subtype.ext; funext t
            by_cases htj : t = j
            · subst htj; simp [updateLeft, hfj]
            · have hgt : g.1 t = (updateRight f j (by rw [hfj]; simp) v).1 t := congrFun (congrArg Subtype.val hgf) t
              simp only [updateLeft, Function.update_of_ne htj, hgt, updateRight]
          have hrk : leftRank (leftPos g.1) j = leftRank (leftPos f.1) j := by
            rw [← hupd, leftPos_updateLeft]
            dsimp only [leftRank]
            refine congrArg Finset.card ?_
            ext t; simp only [Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩,
              fun ⟨h1, h2⟩ => ⟨h1.resolve_left (fun he => lt_irrefl j (he ▸ h2)), h2⟩⟩
          rw [Finset.sum_eq_single e₀]
          · rw [hupd, Pi.single_eq_same, mul_one, hrk, hgf, mul_smul]
          · intro e _ hne
            have hne' : updateLeft g j (by rw [hg]; simp) e ≠ f := fun heq => by
              have := congrFun (congrArg Subtype.val heq) j
              simp only [updateLeft, Function.update_self, hfj] at this
              exact hne (Sum.inl.inj this)
            rw [Pi.single_eq_of_ne hne', mul_zero]
          · intro h; exact absurd (Finset.mem_univ e₀) h
        · rw [if_neg hgf]
          have h0 : ∑ e : E, φ v e * Pi.single (M := fun _ => L) f (1 : L) (updateLeft g j (by rw [hg]; simp) e) = 0 := by
            refine Finset.sum_eq_zero fun e _ => ?_
            have hne : updateLeft g j (by rw [hg]; simp) e ≠ f := fun heq => hgf (by
              apply Subtype.ext; funext t
              by_cases htj : t = j
              · subst htj; simp [updateRight, hg]
              · have := congrFun (congrArg Subtype.val heq) t
                simp only [updateLeft, Function.update_of_ne htj] at this
                simp [updateRight, htj, this])
            rw [Pi.single_eq_of_ne hne, mul_zero]
          rw [h0, mul_zero, zero_smul]
    simp_rw [hterm]
    let upd : V → TIdx E V r i := fun v => updateRight f j (by rw [hfj]; simp) v
    have hupd_inj : Function.Injective upd := fun v₁ v₂ heq => by
      have := congrFun (congrArg Subtype.val heq) j
      simp only [upd, updateRight, Function.update_self] at this
      exact Sum.inr.inj this
    have hsub : (∑ g : TIdx E V r i, match hg : g.1 j with
        | Sum.inl _ => (0 : M)
        | Sum.inr v =>
          if g = upd v then
            ((-1 : L) ^ leftRank (leftPos f.1) j) • (φ v e₀ • α.1 (upd v))
          else 0) =
        ∑ g ∈ Finset.univ.image upd, match hg : g.1 j with
          | Sum.inl _ => (0 : M)
          | Sum.inr v =>
            if g = upd v then
              ((-1 : L) ^ leftRank (leftPos f.1) j) • (φ v e₀ • α.1 (upd v))
            else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun g _ hnot => ?_
      split
      · rfl
      · rename_i v hg
        rw [if_neg (fun heq => hnot (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, heq.symm⟩))]
    rw [hsub]
    symm
    refine Finset.sum_bij (fun v _ => upd v) (fun v _ => Finset.mem_image_of_mem upd (Finset.mem_univ v))
      (fun _ _ _ _ h => hupd_inj h)
      (fun g hg => by rcases Finset.mem_image.mp hg with ⟨v, _, rfl⟩; exact ⟨v, Finset.mem_univ _, rfl⟩)
      fun v _ => ?_
    have hgj : (upd v).1 j = Sum.inr v := by simp [upd, updateRight]
    split
    · rename_i _ h; rw [hgj] at h; cases h
    · rename_i v' h; rw [hgj] at h; injection h with hv; subst hv
      rw [if_pos rfl, LinearEquiv.symm_apply_apply]
abbrev HomMod (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r' : ℕ) (q : ℤ) : Type :=
  ∀ i : Fin (r' + 2), SymMod L E V (r' + 1) i.1 →ₗ[L] KObj L E V θ r' (q - (i.1 : ℤ))
def HomModDiff {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (r' : ℕ) (q : ℤ) :
    HomMod L E V θ r' q →ₗ[L] HomMod L E V θ r' (q + 1) where
  toFun α i :=
    (castKObj L (by omega : (q - (i.1 : ℤ)) + 1 = (q + 1) - (i.1 : ℤ))).toLinearMap.comp
      ((KDiff L φ θ hθφ r' (q - (i.1 : ℤ))).comp (α i)) -
    (intSignL L q) •
      (if hi : 0 < i.1 then
        (castKObj L (by omega : q - ((i.1 - 1 : ℕ) : ℤ) = (q + 1) - (i.1 : ℤ))).toLinearMap.comp
          ((α ⟨i.1 - 1, by omega⟩).comp
            ((diffSym L φ (r' + 1) (i.1 - 1)).comp (castSymMod L (by omega : i.1 = (i.1 - 1) + 1)).toLinearMap))
      else 0)
  map_add' α β := by
    funext i; apply LinearMap.ext; intro u
    simp only [Pi.add_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_add]
    split_ifs <;> simp [smul_add]; abel
  map_smul' c α := by
    funext i; apply LinearMap.ext; intro u
    simp only [RingHom.id_apply, Pi.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul, smul_sub]
    congr 1
    split_ifs
    · simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_comm _ c]
    · simp
def HomModP {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : Matrix V E L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit φ)
    (θ : V → L) (hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v) (q : ℤ) :
    HomMod L E V θ r' q →ₗ[L] HomMod L (Fin (r' + 1)) Unit (fun _ => 1) r' q where
  toFun α i :=
    (KMap L S.pE S.pV θ (fun _ => 1) hθP r' (q - (i.1 : ℤ))).comp
      ((α i).comp (mapSym L S.iE S.iV (r' + 1) i.1))
  map_add' _ _ := by funext i; apply LinearMap.ext; intro u; simp
  map_smul' _ _ := by funext i; apply LinearMap.ext; intro u; simp
def HomModI {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : Matrix V E L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit φ)
    (θ : V → L) (hθI : ∀ _ : Unit, ∑ v : V, θ v * S.iV v () = (1 : L)) (q : ℤ) :
    HomMod L (Fin (r' + 1)) Unit (fun _ => 1) r' q →ₗ[L] HomMod L E V θ r' q where
  toFun β i :=
    (KMap L S.iE S.iV (fun _ => 1) θ hθI r' (q - (i.1 : ℤ))).comp
      ((β i).comp (mapSym L S.pE S.pV (r' + 1) i.1))
  map_add' _ _ := by funext i; apply LinearMap.ext; intro u; simp
  map_smul' _ _ := by funext i; apply LinearMap.ext; intro u; simp
noncomputable def HomModH {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : Matrix V E L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit φ)
    (θ : V → L) (hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v)
    (hθI : ∀ _ : Unit, ∑ v : V, θ v * S.iV v () = (1 : L))
    (hθQV : ∀ v' : V, ∑ v : V, θ v * (S.iV * S.pV) v v' = θ v') (q : ℤ) :
    HomMod L E V θ r' q →ₗ[L] HomMod L E V θ r' (q - 1) where
  toFun α i :=
    (castKObj L (by omega : (q - (i.1 : ℤ)) - 1 = (q - 1) - (i.1 : ℤ))).toLinearMap.comp
      ((KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' (q - (i.1 : ℤ))).comp (α i)) +
    (intSignL L q) •
      (if hi : i.1 + 1 < r' + 2 then
        (castKObj L (by omega : q - ((i.1 + 1 : ℕ) : ℤ) = (q - 1) - (i.1 : ℤ))).toLinearMap.comp
          ((KMap L S.iE S.iV (fun _ => 1) θ hθI r' (q - ((i.1 + 1 : ℕ) : ℤ))).comp
            ((KMap L S.pE S.pV θ (fun _ => 1) hθP r' (q - ((i.1 + 1 : ℕ) : ℤ))).comp
              ((α ⟨i.1 + 1, hi⟩).comp
                (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i.1))))
      else 0)
  map_add' α β := by
    funext i; apply LinearMap.ext; intro u
    simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_add]
    split_ifs <;> simp [smul_add]; abel
  map_smul' c α := by
    funext i; apply LinearMap.ext; intro u
    simp only [RingHom.id_apply, Pi.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, map_smul, smul_add]
    congr 1
    split_ifs
    · simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, smul_comm _ c]
    · simp
lemma HomModP_comp_HomModDiff {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : V → E → L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit (Matrix.of φ))
    (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (hθL : ∀ v, S.pV () v = θ v)
    (hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v) (q : ℤ) (α : HomMod L E V θ r' q) :
    HomModP L S θ hθP (q + 1) (HomModDiff L φ θ hθφ r' q α) = 0 := by
  have hK := (KObj_split_identities L S θ hθφ hθL).1
  funext i; apply LinearMap.ext; intro u'
  change KMap L S.pE S.pV θ (fun _ => 1) hθP r' ((q + 1) - (i.1 : ℤ))
    (HomModDiff L φ θ hθφ r' q α i (mapSym L S.iE S.iV (r' + 1) i.1 u')) = 0
  change KMap L S.pE S.pV θ (fun _ => 1) hθP r' _
    (castKObj L _ (KDiff L φ θ hθφ r' _ _) - intSignL L q • _) = 0
  rw [map_sub, map_smul, KMap_castKObj, hK, map_zero, zero_sub]
  have h2 : (if hi : 0 < i.1 then
      ((castKObj L (by omega : q - ((i.1 - 1 : ℕ) : ℤ) = (q + 1) - (i.1 : ℤ))).toLinearMap.comp
        ((α ⟨i.1 - 1, by omega⟩).comp
          ((diffSym L φ (r' + 1) (i.1 - 1)).comp (castSymMod L (by omega : i.1 = (i.1 - 1) + 1)).toLinearMap)))
      else 0) (mapSym L S.iE S.iV (r' + 1) i.1 u') = 0 := by
    split_ifs with hi
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hcomm : diffSym L φ (r' + 1) (i.1 - 1)
          (castSymMod L (by omega : i.1 = (i.1 - 1) + 1) (mapSym L S.iE S.iV (r' + 1) i.1 u')) = 0 := by
        have hgen : ∀ (k : ℕ) (hk : k = (i.1 - 1) + 1) (w : SymMod L (Fin (r' + 1)) Unit (r' + 1) k),
            diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L hk (mapSym L S.iE S.iV (r' + 1) k w)) = 0 := by
          intro k hk w; subst hk; exact S.mapI_comm_diff (r' + 1) (i.1 - 1) w
        exact hgen i.1 (by omega) u'
      rw [hcomm, map_zero, map_zero]
    · rfl
  rw [h2, map_zero, smul_zero, neg_zero]
def castHomMod {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {r' : ℕ} {q₁ q₂ : ℤ} (h : q₁ = q₂) :
    HomMod L E V θ r' q₁ ≃ₗ[L] HomMod L E V θ r' q₂ where
  toFun α i := (castKObj L (by omega : q₁ - (i.1 : ℤ) = q₂ - (i.1 : ℤ))).toLinearMap.comp (α i)
  invFun α i := (castKObj L (by omega : q₂ - (i.1 : ℤ) = q₁ - (i.1 : ℤ))).toLinearMap.comp (α i)
  map_add' _ _ := by funext i; apply LinearMap.ext; intro u; simp
  map_smul' _ _ := by funext i; apply LinearMap.ext; intro u; simp
  left_inv α := by funext i; apply LinearMap.ext; intro u; simp [castKObj_trans, castKObj_rfl]
  right_inv α := by funext i; apply LinearMap.ext; intro u; simp [castKObj_trans, castKObj_rfl]
lemma castHomMod_HomModDiff {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (r' : ℕ)
    {q₁ q₂ : ℤ} (h : q₁ = q₂) (α : HomMod L E V θ r' q₁) :
    HomModDiff L φ θ hθφ r' q₂ (castHomMod L h α) =
      castHomMod L (congrArg (· + 1) h) (HomModDiff L φ θ hθφ r' q₁ α) := by
  subst h; funext i; apply LinearMap.ext; intro u; rfl
private lemma HomModH_eq_term1 {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : V → E → L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit (Matrix.of φ))
    (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (hθL : ∀ v, S.pV () v = θ v)
    (hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v)
    (hθI : ∀ _ : Unit, ∑ v : V, θ v * S.iV v () = (1 : L))
    (hθQV : ∀ v' : V, ∑ v : V, θ v * (S.iV * S.pV) v v' = θ v')
    (q : ℤ) (α : HomMod L E V θ r' q) (i : Fin (r' + 2)) (u : SymMod L E V (r' + 1) i.1) :
    castKObj L (by omega : (q - 1 + 1) - (i.1 : ℤ) = q - (i.1 : ℤ))
      (HomModDiff L φ θ hθφ r' (q - 1) (HomModH L S θ hθP hθI hθQV q α) i u) =
      castKObj L (by omega : ((q - (i.1 : ℤ)) - 1) + 1 = q - (i.1 : ℤ))
        (KDiff L φ θ hθφ r' ((q - (i.1 : ℤ)) - 1)
          (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' (q - (i.1 : ℤ)) (α i u))) +
      intSignL L q • (if hi : 0 < i.1 then
        castKObj L (by omega : (q - ((i.1 - 1 : ℕ) : ℤ)) - 1 = q - (i.1 : ℤ))
          (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' (q - ((i.1 - 1 : ℕ) : ℤ))
            (α ⟨i.1 - 1, by omega⟩ (diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L (by omega) u))))
      else 0) +
      (if hi : 0 < i.1 then
        ((KMap L S.iE S.iV (fun _ => 1) θ hθI r' (q - (i.1 : ℤ))).comp
          (KMap L S.pE S.pV θ (fun _ => 1) hθP r' (q - (i.1 : ℤ))))
          (α i (castSymMod L (by omega : (i.1 - 1) + 1 = i.1)
            (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) (i.1 - 1)
              (diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L (by omega) u)))))
      else 0) := by
  have hK_di := (KObj_split_identities L S θ hθφ hθL).2.1
  let QK : ∀ p, KObj L E V θ r' p →ₗ[L] KObj L E V θ r' p := fun p =>
    (KMap L S.iE S.iV (fun _ => 1) θ hθI r' p).comp (KMap L S.pE S.pV θ (fun _ => 1) hθP r' p)
  change castKObj L _ (castKObj L _ (KDiff L φ θ hθφ r' _ (castKObj L _ (KHomotopy _ _ _ _ _ _ _ _ (α i u)) + intSignL L q • _)) -
      intSignL L (q - 1) • _) = _
  rw [map_sub, castKObj_trans, map_add, map_add, map_smul, map_smul, map_smul, KDiff_castKObj, castKObj_trans]
  have hkill : (KDiff L φ θ hθφ r' ((q - 1) - (i.1 : ℤ))
      ((show SymMod L E V (r' + 1) i.1 →ₗ[L] KObj L E V θ r' ((q - 1) - (i.1 : ℤ)) from
        if hi : i.1 + 1 < r' + 2 then
          (castKObj L (by omega : q - ((i.1 + 1 : ℕ) : ℤ) = (q - 1) - (i.1 : ℤ))).toLinearMap.comp
            ((KMap L S.iE S.iV (fun _ => 1) θ hθI r' (q - ((i.1 + 1 : ℕ) : ℤ))).comp
              ((KMap L S.pE S.pV θ (fun _ => 1) hθP r' (q - ((i.1 + 1 : ℕ) : ℤ))).comp
                ((α ⟨i.1 + 1, hi⟩).comp
                  (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i.1))))
        else 0) u)) = 0 := by
    split_ifs with hi
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [KDiff_castKObj, hK_di, map_zero]
    · exact map_zero _
  rw [hkill, map_zero, smul_zero, add_zero, intSignL_sub_one, neg_smul, sub_neg_eq_add]
  by_cases hi : 0 < i.1
  · rw [dif_pos hi, dif_pos hi, dif_pos hi]
    have hsucc : (i.1 - 1) + 1 < r' + 2 := by omega
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.add_apply, LinearMap.smul_apply, HomModH, map_add, map_smul, castKObj_trans,
      smul_add, smul_smul]
    rw [dif_pos hsucc, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        castKObj_trans, intSignL_sq, one_smul]
    rw [add_assoc]
    congr 2
    have hfin : (⟨(i.1 - 1) + 1, hsucc⟩ : Fin (r' + 2)) = i := Fin.ext (by dsimp; omega)
    have hgen : ∀ (j : Fin (r' + 2)) (hj : j = i) (w : SymMod L E V (r' + 1) j.1),
        castKObj L (by rw [hj] : q - (j.1 : ℤ) = q - (i.1 : ℤ)) (QK (q - (j.1 : ℤ)) (α j w)) =
        QK (q - (i.1 : ℤ)) (α i (castSymMod L (congrArg Fin.val hj) w)) := by
      intro j hj w; subst hj; rfl
    exact hgen ⟨(i.1 - 1) + 1, hsucc⟩ hfin _
  · rw [dif_neg hi, dif_neg hi, dif_neg hi]; simp
private lemma HomModH_eq_term2 {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : V → E → L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit (Matrix.of φ))
    (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (hθL : ∀ v, S.pV () v = θ v)
    (hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v)
    (hθI : ∀ _ : Unit, ∑ v : V, θ v * S.iV v () = (1 : L))
    (hθQV : ∀ v' : V, ∑ v : V, θ v * (S.iV * S.pV) v v' = θ v')
    (q : ℤ) (α : HomMod L E V θ r' q) (i : Fin (r' + 2)) (u : SymMod L E V (r' + 1) i.1) :
    castKObj L (by omega : ((q + 1) - 1) - (i.1 : ℤ) = q - (i.1 : ℤ))
      (HomModH L S θ hθP hθI hθQV (q + 1) (HomModDiff L φ θ hθφ r' q α) i u) =
      castKObj L (by omega : ((q - (i.1 : ℤ)) + 1) - 1 = q - (i.1 : ℤ))
        (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' ((q - (i.1 : ℤ)) + 1)
          (KDiff L φ θ hθφ r' (q - (i.1 : ℤ)) (α i u))) -
      intSignL L q • (if hi : 0 < i.1 then
        castKObj L (by omega : (q - ((i.1 - 1 : ℕ) : ℤ)) - 1 = q - (i.1 : ℤ))
          (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' (q - ((i.1 - 1 : ℕ) : ℤ))
            (α ⟨i.1 - 1, by omega⟩ (diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L (by omega) u))))
      else 0) +
      ((KMap L S.iE S.iV (fun _ => 1) θ hθI r' (q - (i.1 : ℤ))).comp
        (KMap L S.pE S.pV θ (fun _ => 1) hθP r' (q - (i.1 : ℤ))))
        (α i (diffSym L φ (r' + 1) i.1
          (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i.1 u))) := by
  have hK_pd := (KObj_split_identities L S θ hθφ hθL).1
  let QK : ∀ p, KObj L E V θ r' p →ₗ[L] KObj L E V θ r' p := fun p =>
    (KMap L S.iE S.iV (fun _ => 1) θ hθI r' p).comp (KMap L S.pE S.pV θ (fun _ => 1) hθP r' p)
  change castKObj L _ (castKObj L _ (KHomotopy _ _ _ _ _ _ _ _ (HomModDiff _ _ _ _ _ _ α i u)) +
      intSignL L (q + 1) • _) = _
  rw [map_add, castKObj_trans, map_smul]
  have hA : castKObj L (by omega : (((q + 1) - (i.1 : ℤ)) - 1) = q - (i.1 : ℤ))
      (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' ((q + 1) - (i.1 : ℤ))
        (HomModDiff L φ θ hθφ r' q α i u)) =
      castKObj L (by omega : ((q - (i.1 : ℤ)) + 1) - 1 = q - (i.1 : ℤ))
        (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' ((q - (i.1 : ℤ)) + 1)
          (KDiff L φ θ hθφ r' (q - (i.1 : ℤ)) (α i u))) -
      intSignL L q • (if hi : 0 < i.1 then
        castKObj L (by omega : (q - ((i.1 - 1 : ℕ) : ℤ)) - 1 = q - (i.1 : ℤ))
          (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' (q - ((i.1 - 1 : ℕ) : ℤ))
            (α ⟨i.1 - 1, by omega⟩ (diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L (by omega) u))))
      else 0) := by
    change castKObj L _ (KHomotopy _ _ _ _ _ _ _ _ (castKObj L _ (KDiff _ _ _ _ _ _ (α i u)) - intSignL L q • _)) = _
    rw [map_sub, map_sub, KHomotopy_castKObj, castKObj_trans, map_smul, map_smul]
    congr 1; congr 1
    split_ifs with hi
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [KHomotopy_castKObj, castKObj_trans]
    · simp
  have hB : intSignL L (q + 1) • castKObj L (by omega : ((q + 1) - 1) - (i.1 : ℤ) = q - (i.1 : ℤ))
      ((show SymMod L E V (r' + 1) i.1 →ₗ[L] KObj L E V θ r' ((q + 1) - 1 - (i.1 : ℤ)) from
        if hi : i.1 + 1 < r' + 2 then
          (castKObj L (by omega : (q + 1) - ((i.1 + 1 : ℕ) : ℤ) = ((q + 1) - 1) - (i.1 : ℤ))).toLinearMap.comp
            ((KMap L S.iE S.iV (fun _ => 1) θ hθI r' ((q + 1) - ((i.1 + 1 : ℕ) : ℤ))).comp
              ((KMap L S.pE S.pV θ (fun _ => 1) hθP r' ((q + 1) - ((i.1 + 1 : ℕ) : ℤ))).comp
                ((HomModDiff L φ θ hθφ r' q α ⟨i.1 + 1, hi⟩).comp
                  (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i.1))))
        else 0) u) =
      QK (q - (i.1 : ℤ)) (α i (diffSym L φ (r' + 1) i.1
        (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i.1 u))) := by
    by_cases hi : i.1 + 1 < r' + 2
    · rw [dif_pos hi]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, castKObj_trans]
      have hpos : 0 < i.1 + 1 := Nat.succ_pos _
      let hu := homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i.1 u
      have hHD : HomModDiff L φ θ hθφ r' q α ⟨i.1 + 1, hi⟩ hu =
          castKObj L (by omega : (q - ((i.1 + 1 : ℕ) : ℤ)) + 1 = (q + 1) - ((i.1 + 1 : ℕ) : ℤ))
            (KDiff L φ θ hθφ r' (q - ((i.1 + 1 : ℕ) : ℤ)) (α ⟨i.1 + 1, hi⟩ hu)) -
          intSignL L q •
            castKObj L (by omega : q - (i.1 : ℤ) = (q + 1) - ((i.1 + 1 : ℕ) : ℤ))
              (α i (diffSym L φ (r' + 1) i.1 hu)) := by
        dsimp only [HomModDiff, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sub_apply,
          LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap]
        rw [dif_pos hpos]; rfl
      have hQK0 : KMap L S.iE S.iV (fun _ => 1) θ hθI r' ((q + 1) - ((i.1 + 1 : ℕ) : ℤ))
          (KMap L S.pE S.pV θ (fun _ => 1) hθP r' ((q + 1) - ((i.1 + 1 : ℕ) : ℤ))
            (castKObj L (by omega : (q - ((i.1 + 1 : ℕ) : ℤ)) + 1 = (q + 1) - ((i.1 + 1 : ℕ) : ℤ))
              (KDiff L φ θ hθφ r' (q - ((i.1 + 1 : ℕ) : ℤ)) (α ⟨i.1 + 1, hi⟩ hu)))) = 0 := by
        rw [KMap_castKObj, hK_pd, map_zero, map_zero]
      change intSignL L (q + 1) • castKObj L (by omega : (q + 1) - ((i.1 + 1 : ℕ) : ℤ) = q - (i.1 : ℤ))
          (KMap L S.iE S.iV (fun _ => 1) θ hθI r' ((q + 1) - ((i.1 + 1 : ℕ) : ℤ))
            (KMap L S.pE S.pV θ (fun _ => 1) hθP r' ((q + 1) - ((i.1 + 1 : ℕ) : ℤ))
              (HomModDiff L φ θ hθφ r' q α ⟨i.1 + 1, hi⟩ hu))) = _
      rw [hHD, map_sub, map_sub, hQK0, zero_sub, map_smul, map_smul, map_neg, map_smul,
          smul_neg, smul_smul, intSignL_add_one, neg_mul, intSignL_sq, neg_smul, one_smul, neg_neg]
      dsimp only [QK]; rw [LinearMap.comp_apply, KMap_castKObj, KMap_castKObj, castKObj_trans, castKObj_rfl]
    · rw [dif_neg hi, LinearMap.zero_apply, map_zero, smul_zero]
      have htop0 : homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i.1 u = 0 := by
        apply Subtype.ext; funext f
        have hle : (leftPos f.1).card ≤ Fintype.card (Fin (r' + 1)) := Finset.card_le_univ _
        rw [Fintype.card_fin, f.2] at hle; omega
      rw [htop0, map_zero, map_zero, map_zero]
  rw [hA, hB]
lemma HomModH_eq {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : V → E → L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit (Matrix.of φ))
    (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (hθL : ∀ v, S.pV () v = θ v)
    (hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v)
    (hθI : ∀ _ : Unit, ∑ v : V, θ v * S.iV v () = (1 : L))
    (hθQV : ∀ v' : V, ∑ v : V, θ v * (S.iV * S.pV) v v' = θ v')
    (q : ℤ) (α : HomMod L E V θ r' q) :
    castHomMod L (sub_add_cancel q 1)
      (HomModDiff L φ θ hθφ r' (q - 1) (HomModH L S θ hθP hθI hθQV q α)) +
    castHomMod L (add_sub_cancel_right q 1)
      (HomModH L S θ hθP hθI hθQV (q + 1) (HomModDiff L φ θ hθφ r' q α)) =
    α - HomModI L S θ hθI q (HomModP L S θ hθP q α) := by
  have hK_hh := (KObj_split_identities L S θ hθφ hθL).2.2
  let QK : ∀ p, KObj L E V θ r' p →ₗ[L] KObj L E V θ r' p := fun p =>
    (KMap L S.iE S.iV (fun _ => 1) θ hθI r' p).comp (KMap L S.pE S.pV θ (fun _ => 1) hθP r' p)
  funext i; apply LinearMap.ext; intro u
  have hL1 := HomModH_eq_term1 L S θ hθφ hθL hθP hθI hθQV q α i u
  have hL2 := HomModH_eq_term2 L S θ hθφ hθL hθP hθI hθQV q α i u
  change castKObj L (by omega : (q - 1 + 1) - (i.1 : ℤ) = q - (i.1 : ℤ))
      (HomModDiff L φ θ hθφ r' (q - 1) (HomModH L S θ hθP hθI hθQV q α) i u) +
      castKObj L (by omega : ((q + 1) - 1) - (i.1 : ℤ) = q - (i.1 : ℤ))
        (HomModH L S θ hθP hθI hθQV (q + 1) (HomModDiff L φ θ hθφ r' q α) i u) =
      α i u - QK (q - (i.1 : ℤ)) (α i (mapSym L S.iE S.iV (r' + 1) i.1 (mapSym L S.pE S.pV (r' + 1) i.1 u)))
  rw [hL1, hL2]
  have hS_term : (if hi : 0 < i.1 then
        QK (q - (i.1 : ℤ)) (α i (castSymMod L (by omega : (i.1 - 1) + 1 = i.1)
          (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) (i.1 - 1)
            (diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L (by omega) u)))))
      else 0) +
      QK (q - (i.1 : ℤ)) (α i (diffSym L φ (r' + 1) i.1
        (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i.1 u))) =
      QK (q - (i.1 : ℤ)) (α i u) -
        QK (q - (i.1 : ℤ)) (α i (mapSym L S.iE S.iV (r' + 1) i.1 (mapSym L S.pE S.pV (r' + 1) i.1 u))) := by
    have hsum_eq : (if hi : 0 < i.1 then
          castSymMod L (by omega : (i.1 - 1) + 1 = i.1)
            (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) (i.1 - 1)
              (diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L (by omega) u)))
        else 0) +
        diffSym L φ (r' + 1) i.1 (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i.1 u) =
        u - mapSym L S.iE S.iV (r' + 1) i.1 (mapSym L S.pE S.pV (r' + 1) i.1 u) := by
      have hgen : ∀ (k : ℕ) (w : SymMod L E V (r' + 1) k),
          (if hi : 0 < k then
            castSymMod L (by omega : (k - 1) + 1 = k)
              (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) (k - 1)
                (diffSym L φ (r' + 1) (k - 1) (castSymMod L (by omega) w)))
          else 0) +
          diffSym L φ (r' + 1) k (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) k w) =
          w - mapSym L S.iE S.iV (r' + 1) k (mapSym L S.pE S.pV (r' + 1) k w) := by
        intro k w
        have hSh := split_homotopy_eq L S (r' + 1) k w
        cases k with
        | zero =>
          rw [dif_neg (Nat.lt_irrefl 0), zero_add]
          exact (add_zero _).symm.trans hSh
        | succ k' => exact (add_comm _ _).trans hSh
      exact hgen i.1 u
    have hif_pull : (if hi : 0 < i.1 then
          QK (q - (i.1 : ℤ)) (α i (castSymMod L (by omega : (i.1 - 1) + 1 = i.1)
            (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) (i.1 - 1)
              (diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L (by omega) u)))))
        else 0) =
        QK (q - (i.1 : ℤ)) (α i (if hi : 0 < i.1 then
          castSymMod L (by omega : (i.1 - 1) + 1 = i.1)
            (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) (i.1 - 1)
              (diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L (by omega) u)))
        else 0)) := by
      split_ifs <;> simp
    rw [hif_pull, ← map_add, ← map_add, hsum_eq, map_sub, map_sub]
  have hK_term : castKObj L (sub_add_cancel (q - (i.1 : ℤ)) 1)
        (KDiff L φ θ hθφ r' ((q - (i.1 : ℤ)) - 1)
          (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' (q - (i.1 : ℤ)) (α i u))) +
      castKObj L (add_sub_cancel_right (q - (i.1 : ℤ)) 1)
        (KHomotopy L (S.iE * S.pE) (S.iV * S.pV) S.H θ hθQV r' ((q - (i.1 : ℤ)) + 1)
          (KDiff L φ θ hθφ r' (q - (i.1 : ℤ)) (α i u))) =
      α i u - QK (q - (i.1 : ℤ)) (α i u) :=
    hK_hh (q - (i.1 : ℤ)) (α i u)
  have hab : ∀ a b c d e : KObj L E V θ r' (q - (i.1 : ℤ)),
      (a + b + c) + (d - b + e) = (a + d) + (c + e) := fun _ _ _ _ _ => by abel
  rw [hab, hK_term, hS_term]; abel
end SymValAndHomMod
section PhiMapsAndSplitBijectivity
variable (L : Type) [CommRing L] [Algebra ℂ L]
def phiS_Mod {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r' j : ℕ) (_hj : j ≤ r' + 1) :
    SymMod L E V (r' + 1) j →ₗ[L] HomMod L E V θ r' (-(j : ℤ)) where
  toFun u i :=
    if h : i.1 + j ≤ r' + 1 then
      (kObjEquiv L θ r' (i.1 + j) (by omega) (by omega)).symm.toLinearMap.comp
        (show SymMod L E V (r' + 1) i.1 →ₗ[L] KMod L E V θ r' (i.1 + j) from
          { toFun := fun v =>
              ⟨pairSym L θ (r' + 1) j i.1 u v, contractSym_pairSym L θ r' j i.1 u v⟩
            map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) })
    else 0
  map_add' u₁ u₂ := by
    funext i; apply LinearMap.ext; intro v
    dsimp only [Pi.add_apply, LinearMap.add_apply]
    split_ifs with h
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap,
        ← map_add]
      congr 1; apply Subtype.ext; exact map_add (pairSym L θ (r' + 1) j i.1) u₁ u₂ |> fun he => LinearMap.congr_fun he v
    · simp
  map_smul' c u := by
    funext i; apply LinearMap.ext; intro v
    dsimp only [RingHom.id_apply, Pi.smul_apply, LinearMap.smul_apply]
    split_ifs with h
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap,
        ← map_smul]
      congr 1; apply Subtype.ext; exact map_smul (pairSym L θ (r' + 1) j i.1) c u |> fun he => LinearMap.congr_fun he v
    · simp
lemma HomModDiff_phiS_Mod {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0)
    (r' j' : ℕ) (hj : j' + 1 ≤ r' + 1) (u : SymMod L E V (r' + 1) (j' + 1)) :
    HomModDiff L φ θ hθφ r' (-((j' + 1 : ℕ) : ℤ)) (phiS_Mod L θ r' (j' + 1) hj u) =
      (fun i => (castKObj L (by omega : -(j' : ℤ) - (i.1 : ℤ) = (-((j' + 1 : ℕ) : ℤ) + 1) - (i.1 : ℤ))).toLinearMap.comp
        (phiS_Mod L θ r' j' (by omega) (diffSym L φ (r' + 1) j' u) i)) := by
  funext i; apply LinearMap.ext; intro v
  by_cases hrg : i.1 + j' ≤ r' + 1
  · apply (kObjEquiv L θ r' (i.1 + j') (by omega) (by omega)).injective
    have hR : kObjEquiv L θ r' (i.1 + j') (by omega) (by omega)
        (castKObj L (by omega : -(j' : ℤ) - (i.1 : ℤ) = (-((j' + 1 : ℕ) : ℤ) + 1) - (i.1 : ℤ))
          (phiS_Mod L θ r' j' (by omega) (diffSym L φ (r' + 1) j' u) i v)) =
        ⟨pairSym L θ (r' + 1) j' i.1 (diffSym L φ (r' + 1) j' u) v,
          contractSym_pairSym L θ r' j' i.1 _ v⟩ := by
      rw [kObjEquiv_castKObj L θ r' (i.1 + j') (by omega) (by omega) (by omega) (by omega) (by omega)]
      simp only [phiS_Mod, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hrg, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hR]
    have hmain : ∀ (k : ℕ) (hk : k ≤ r' + 1) (hkj : k + j' ≤ r' + 1) (w : SymMod L E V (r' + 1) k)
        (h : TIdx E V (r' + 1) (k + j')),
        (kObjEquiv L θ r' (k + j') (p := (-((j' + 1 : ℕ) : ℤ) + 1) - (k : ℤ)) (by omega) (by omega)
          (HomModDiff L φ θ hθφ r' (-((j' + 1 : ℕ) : ℤ)) (phiS_Mod L θ r' (j' + 1) hj u) ⟨k, by omega⟩ w)).1.1 h =
          pairT L θ (r' + 1) j' k (diffT L φ (r' + 1) j' u.1) w.1 h := by
      intro k hk hkj w h
      have hT1 : (kObjEquiv L θ r' (k + j') (p := (-((j' + 1 : ℕ) : ℤ) - (k : ℤ)) + 1) (by omega) (by omega)
          (KDiff L φ θ hθφ r' (-((j' + 1 : ℕ) : ℤ) - (k : ℤ)) (phiS_Mod L θ r' (j' + 1) hj u ⟨k, by omega⟩ w))).1.1 h =
          diffT L φ (r' + 1) (k + j') ((by omega : (k + j') + 1 = k + (j' + 1)) ▸
            pairT L θ (r' + 1) (j' + 1) k u.1 w.1) h := by
        by_cases htop : k + (j' + 1) ≤ r' + 1
        · rw [KDiff_kObjEquiv L φ θ hθφ r' (k + j') (by omega) (by omega)]
          have h1 : kObjEquiv L θ r' (k + j' + 1) (p := -((j' + 1 : ℕ) : ℤ) - (k : ℤ)) (by omega) (by omega)
              (phiS_Mod L θ r' (j' + 1) hj u ⟨k, by omega⟩ w) =
              castKMod L (by omega : k + (j' + 1) = k + j' + 1)
                ⟨pairSym L θ (r' + 1) (j' + 1) k u w, contractSym_pairSym L θ r' (j' + 1) k u w⟩ := by
            simp only [phiS_Mod, LinearMap.coe_mk, AddHom.coe_mk, dif_pos htop, LinearMap.comp_apply,
              LinearEquiv.coe_toLinearMap]
            exact kObjEquiv_symm_comp L θ r' (k + (j' + 1)) (k + j' + 1) (by omega) (by omega) (by omega) _
          rw [h1]; rfl
        · have hsub : Subsingleton (KObj L E V θ r' (-((j' + 1 : ℕ) : ℤ) - (k : ℤ))) :=
            kObj_subsingleton_of_not L θ r' (by omega)
          rw [hsub.elim (phiS_Mod L θ r' (j' + 1) hj u ⟨k, by omega⟩ w) 0, map_zero, map_zero]
          symm
          have h0 : ((by omega : (k + j') + 1 = k + (j' + 1)) ▸ pairT L θ (r' + 1) (j' + 1) k u.1 w.1) = 0 := by
            funext f
            have hle : (leftPos f.1).card ≤ Fintype.card (Fin (r' + 1)) := Finset.card_le_univ _
            rw [Fintype.card_fin, f.2] at hle; omega
          rw [h0, map_zero]; rfl
      have hleib := diffT_pairT_univ L φ θ hθφ (r' + 1) (j' + 1) k (k + j') (by omega) u.1 w.1 h
      have hHD : (kObjEquiv L θ r' (k + j') (p := (-((j' + 1 : ℕ) : ℤ) + 1) - (k : ℤ)) (by omega) (by omega)
            (HomModDiff L φ θ hθφ r' (-((j' + 1 : ℕ) : ℤ)) (phiS_Mod L θ r' (j' + 1) hj u) ⟨k, by omega⟩ w)).1.1 h =
          (kObjEquiv L θ r' (k + j') (p := (-((j' + 1 : ℕ) : ℤ) - (k : ℤ)) + 1) (by omega) (by omega)
            (KDiff L φ θ hθφ r' (-((j' + 1 : ℕ) : ℤ) - (k : ℤ)) (phiS_Mod L θ r' (j' + 1) hj u ⟨k, by omega⟩ w))).1.1 h -
          (-1 : L) ^ (j' + 1) * (kObjEquiv L θ r' (k + j') (p := (-((j' + 1 : ℕ) : ℤ) + 1) - (k : ℤ)) (by omega) (by omega)
            ((show SymMod L E V (r' + 1) k →ₗ[L] KObj L E V θ r' ((-((j' + 1 : ℕ) : ℤ) + 1) - (k : ℤ)) from
              if hi : 0 < k then
                (castKObj L (by omega : -((j' + 1 : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ) = (-((j' + 1 : ℕ) : ℤ) + 1) - (k : ℤ))).toLinearMap.comp
                  ((phiS_Mod L θ r' (j' + 1) hj u ⟨k - 1, by omega⟩).comp
                    ((diffSym L φ (r' + 1) (k - 1)).comp (castSymMod L (by omega : k = (k - 1) + 1)).toLinearMap))
              else 0) w)).1.1 h := by
        change (kObjEquiv L θ r' (k + j') (p := (-((j' + 1 : ℕ) : ℤ) + 1) - (k : ℤ)) (by omega) (by omega)
          (castKObj L (by omega : (-((j' + 1 : ℕ) : ℤ) - (k : ℤ)) + 1 = (-((j' + 1 : ℕ) : ℤ) + 1) - (k : ℤ))
            (KDiff L φ θ hθφ r' (-((j' + 1 : ℕ) : ℤ) - (k : ℤ)) (phiS_Mod L θ r' (j' + 1) hj u ⟨k, by omega⟩ w)) -
           intSignL L (-((j' + 1 : ℕ) : ℤ)) • _)).1.1 h = _
        rw [map_sub, map_smul,
            kObjEquiv_castKObj L θ r' (k + j') (by omega) (by omega) (by omega) (by omega) (by omega),
            intSignL_neg_nat]
        rfl
      rw [hHD, hT1, hleib]
      cases k with
      | zero =>
        simp only [Nat.lt_irrefl, ↓reduceDIte, LinearMap.zero_apply, map_zero, Submodule.coe_zero,
          Pi.zero_apply, mul_zero, sub_zero, add_zero]
      | succ i' =>
        have hpos : 0 < i' + 1 := Nat.succ_pos _
        rw [dif_pos hpos]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [kObjEquiv_castKObj L θ r' (i' + 1 + j') (by omega) (by omega) (by omega) (by omega) (by omega)]
        have hle' : i' + (j' + 1) ≤ r' + 1 := by omega
        have hphi : (kObjEquiv L θ r' (i' + 1 + j') (p := -((j' + 1 : ℕ) : ℤ) - (i' : ℤ)) (by omega) (by omega)
            (phiS_Mod L θ r' (j' + 1) hj u ⟨i', by omega⟩ (diffSym L φ (r' + 1) i' w))).1.1 h =
            pairT L θ (r' + 1) (j' + 1) i' u.1 (diffT L φ (r' + 1) i' w.1) ⟨h.1, by omega⟩ := by
          simp only [phiS_Mod, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hle', LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap]
          rw [kObjEquiv_symm_comp L θ r' (i' + (j' + 1)) (i' + 1 + j') (by omega) (by omega) (by omega)]
          have hcv : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (z : KMod L E V θ r' m₁) (q : TIdx E V (r' + 1) m₂),
              (castKMod L hm z).1.1 q = z.1.1 ⟨q.1, hm ▸ q.2⟩ := by
            intro m₁ m₂ hm; subst hm; intro z q; rfl
          rw [hcv]; rfl
        have heq_t : kObjEquiv L θ r' (i' + 1 + j') (p := -((j' + 1 : ℕ) : ℤ) - ((i' + 1 - 1 : ℕ) : ℤ)) (by omega) (by omega)
            (phiS_Mod L θ r' (j' + 1) hj u ⟨i' + 1 - 1, by omega⟩
              (diffSym L φ (r' + 1) (i' + 1 - 1) (castSymMod L (by omega : i' + 1 = (i' + 1 - 1) + 1) w))) =
            kObjEquiv L θ r' (i' + 1 + j') (p := -((j' + 1 : ℕ) : ℤ) - (i' : ℤ)) (by omega) (by omega)
              (phiS_Mod L θ r' (j' + 1) hj u ⟨i', by omega⟩ (diffSym L φ (r' + 1) i' w)) := rfl
        rw [heq_t, hphi]; ring
    apply Subtype.ext; apply Subtype.ext; funext h
    exact hmain i.1 (by omega) hrg v h
  · exact (kObj_subsingleton_of_not L θ r' (by omega)).elim _ _
lemma HomModDiff_phiS_Mod_zero {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0)
    (r' : ℕ) (u : SymMod L E V (r' + 1) 0) :
    HomModDiff L φ θ hθφ r' 0 (phiS_Mod L θ r' 0 (Nat.zero_le _) u) = 0 := by
  funext i; apply LinearMap.ext; intro v
  by_cases hi0 : i.1 = 0
  · exact (kObj_subsingleton_of_not L θ r' (by omega)).elim _ _
  · obtain ⟨i', hi'⟩ : ∃ i', i.1 = i' + 1 := ⟨i.1 - 1, by omega⟩
    have hrg : -((r' + 1 : ℕ) : ℤ) ≤ (0 + 1 : ℤ) - (i.1 : ℤ) ∧ (0 + 1 : ℤ) - (i.1 : ℤ) ≤ 0 := by omega
    apply (kObjEquiv L θ r' i' hrg (by omega)).injective
    rw [Pi.zero_apply, LinearMap.zero_apply, map_zero]
    change kObjEquiv L θ r' i' hrg (by omega)
      (castKObj L _ (KDiff L φ θ hθφ r' _ (phiS_Mod L θ r' 0 (Nat.zero_le _) u i v)) -
       intSignL L 0 • _) = 0
    rw [map_sub, map_smul,
        kObjEquiv_castKObj L θ r' i' (by omega) (by omega) hrg (by omega) (by omega),
        KDiff_kObjEquiv L φ θ hθφ r' i' (by omega) (by omega),
        show intSignL L 0 = 1 by rfl, one_smul]
    have hmem : castSymMod L (by omega : i.1 + 0 = i' + 1) (pairSym L θ (r' + 1) 0 i.1 u v) ∈ KMod L E V θ r' (i' + 1) := by
      rw [LinearMap.mem_ker]
      have hgen : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (z : SymMod L E V (r' + 1) m₁),
          contractSym L θ r' m₁ z = 0 → contractSym L θ r' m₂ (castSymMod L hm z) = 0 := by
        intro m₁ m₂ hm; subst hm; intro z hz; exact hz
      exact hgen (i.1 + 0) (i' + 1) (by omega) _ (contractSym_pairSym L θ r' 0 i.1 u v)
    have h1 : kObjEquiv L θ r' (i' + 1) (by omega) (by omega) (phiS_Mod L θ r' 0 (Nat.zero_le _) u i v) =
        ⟨castSymMod L (by omega : i.1 + 0 = i' + 1) (pairSym L θ (r' + 1) 0 i.1 u v), hmem⟩ := by
      simp only [phiS_Mod, LinearMap.coe_mk, AddHom.coe_mk, dif_pos (by omega : i.1 + 0 ≤ r' + 1),
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [kObjEquiv_symm_comp L θ r' (i.1 + 0) (i' + 1) (by omega) (by omega) (by omega)]
      apply Subtype.ext; apply Subtype.ext; funext h
      have hcv : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (z : KMod L E V θ r' m₁) (q : TIdx E V (r' + 1) m₂),
          (castKMod L hm z).1.1 q = z.1.1 ⟨q.1, hm ▸ q.2⟩ := by
        intro m₁ m₂ hm; subst hm; intro z q; rfl
      rw [hcv, castSymMod_val]
    have h2 : kObjEquiv L θ r' i' hrg (by omega)
        ((if hi : 0 < i.1 then
          (castKObj L (by omega : (0 : ℤ) - ((i.1 - 1 : ℕ) : ℤ) = (0 + 1 : ℤ) - (i.1 : ℤ))).toLinearMap.comp
            ((phiS_Mod L θ r' 0 (Nat.zero_le _) u ⟨i.1 - 1, by omega⟩).comp
              ((diffSym L φ (r' + 1) (i.1 - 1)).comp (castSymMod L (by omega : i.1 = (i.1 - 1) + 1)).toLinearMap))
        else 0) v) =
        ⟨pairSym L θ (r' + 1) 0 i' u (diffSym L φ (r' + 1) i' (castSymMod L hi' v)),
          contractSym_pairSym L θ r' 0 i' u _⟩ := by
      rw [dif_pos (by omega : 0 < i.1)]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [kObjEquiv_castKObj L θ r' i' (by omega) (by omega) hrg (by omega) (by omega)]
      have hi'_eq : i.1 - 1 = i' := by omega
      have hsub_fin : (⟨i.1 - 1, by omega⟩ : Fin (r' + 2)) = ⟨i', by omega⟩ := Fin.ext hi'_eq
      have hstep : ∀ (k : ℕ) (hk : k = i') (w : SymMod L E V (r' + 1) k),
          kObjEquiv L θ r' i' (by dsimp; omega) (by dsimp; omega) (phiS_Mod L θ r' 0 (Nat.zero_le _) u ⟨k, by omega⟩ w) =
          ⟨pairSym L θ (r' + 1) 0 i' u (castSymMod L hk w), contractSym_pairSym L θ r' 0 i' u _⟩ := by
        intro k hk w; subst hk
        simp only [phiS_Mod, LinearMap.coe_mk, AddHom.coe_mk, dif_pos (by omega : k + 0 ≤ r' + 1),
          LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        rw [kObjEquiv_symm_comp L θ r' (k + 0) k (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
        rfl
      have := hstep (i.1 - 1) hi'_eq (diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L (by omega) v))
      have hdiff_eq : castSymMod L hi'_eq (diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L (by omega) v)) =
          diffSym L φ (r' + 1) i' (castSymMod L hi' v) := by
        have hgen : ∀ (k : ℕ) (hk : k = i'),
            castSymMod L hk (diffSym L φ (r' + 1) k (castSymMod L (by omega : i.1 = k + 1) v)) =
            diffSym L φ (r' + 1) i' (castSymMod L hi' v) := by
          intro k hk; subst hk; rfl
        exact hgen (i.1 - 1) hi'_eq
      simpa [hdiff_eq] using this
    rw [h1, h2]
    apply Subtype.ext; apply Subtype.ext; funext h
    have hleib : diffT L φ (r' + 1) i' ((by omega : i' + 1 = (i' + 1) + 0) ▸
        pairT L θ (r' + 1) 0 (i' + 1) u.1 (castSymMod L hi' v).1) h =
        pairT L θ (r' + 1) 0 i' u.1 (diffT L φ (r' + 1) i' (castSymMod L hi' v).1) h := by
      have hl := diffT_pairT_univ L φ θ hθφ (r' + 1) 0 (i' + 1) i' (by omega) u.1 (castSymMod L hi' v).1 h
      simpa using hl
    have hLHS_eq : (diffK L φ θ hθφ r' i'
        ⟨castSymMod L (by omega : i.1 + 0 = i' + 1) (pairSym L θ (r' + 1) 0 i.1 u v), hmem⟩).1.1 h =
        diffT L φ (r' + 1) i' ((by omega : i' + 1 = (i' + 1) + 0) ▸
          pairT L θ (r' + 1) 0 (i' + 1) u.1 (castSymMod L hi' v).1) h := by
      have hgen : ∀ (k : ℕ) (hk : k = i' + 1) (w : SymMod L E V (r' + 1) k),
          (diffSym L φ (r' + 1) i' (castSymMod L (by omega : k + 0 = i' + 1) (pairSym L θ (r' + 1) 0 k u w))).1 h =
          diffT L φ (r' + 1) i' ((by omega : i' + 1 = (i' + 1) + 0) ▸
            pairT L θ (r' + 1) 0 (i' + 1) u.1 (castSymMod L hk w).1) h := by
        intro k hk w; subst hk; rfl
      exact hgen i.1 hi' v
    change (diffK L φ θ hθφ r' i' _).1.1 h - pairT L θ (r' + 1) 0 i' u.1 (diffT L φ (r' + 1) i' (castSymMod L hi' v).1) h = 0
    rw [hLHS_eq, hleib, sub_self]
noncomputable def splitHomEquiv (r' j : ℕ) (hj : j ≤ r' + 1) :
    HomMod L (Fin (r' + 1)) Unit (fun _ => 1) r' (-(j : ℤ)) ≃ₗ[L]
      Module.Dual L (SymMod L (Fin (r' + 1)) Unit (r' + 1) (r' + 1 - j)) where
  toFun β :=
    (KMod_split_topEquiv L r').toLinearMap.comp
      ((kObjEquiv L (fun _ => 1) r' (r' + 1) (by dsimp; omega) (by dsimp; omega)).toLinearMap.comp
        (β ⟨r' + 1 - j, by omega⟩))
  invFun α i :=
    if hi : i.1 = r' + 1 - j then
      (kObjEquiv L (fun _ => 1) r' (r' + 1) (by omega) (by omega)).symm.toLinearMap.comp
        ((KMod_split_topEquiv L r').symm.toLinearMap.comp
          (α.comp (castSymMod L hi).toLinearMap))
    else 0
  map_add' _ _ := LinearMap.ext fun _ => by simp
  map_smul' _ _ := LinearMap.ext fun _ => by simp
  left_inv β := by
    funext i; apply LinearMap.ext; intro v
    dsimp only
    by_cases hi : i.1 = r' + 1 - j
    · rw [dif_pos hi]
      have hfin : (⟨r' + 1 - j, by omega⟩ : Fin (r' + 2)) = i := Fin.ext hi.symm
      have hgen : ∀ (m : Fin (r' + 2)) (hm : m = i) (hm' : m.1 = r' + 1 - j),
          (kObjEquiv L (fun _ => 1) r' (r' + 1) (by omega) (by omega)).symm
            ((KMod_split_topEquiv L r').symm
              ((KMod_split_topEquiv L r')
                ((kObjEquiv L (fun _ => 1) r' (r' + 1) (by omega) (by omega))
                  (β m (castSymMod L (congrArg Fin.val hm.symm) v))))) = β i v := by
        intro m hm hm'; subst hm; simp [castSymMod]
      exact hgen ⟨r' + 1 - j, by omega⟩ hfin rfl
    · rw [dif_neg hi, LinearMap.zero_apply]
      exact (KObj_split_subsingleton L r' (by omega)).elim _ _
  right_inv α := by
    apply LinearMap.ext; intro v
    change (KMod_split_topEquiv L r')
      ((kObjEquiv L (fun _ => 1) r' (r' + 1) (by dsimp; omega) (by dsimp; omega))
        ((if hi : (r' + 1 - j : ℕ) = r' + 1 - j then
          (kObjEquiv L (fun _ => 1) r' (r' + 1) (by dsimp; omega) (by dsimp; omega)).symm.toLinearMap.comp
            ((KMod_split_topEquiv L r').symm.toLinearMap.comp
              (α.comp (castSymMod L hi).toLinearMap))
        else 0) v)) = α v
    rw [dif_pos rfl]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rfl
lemma phiS_split_bijective (r' j : ℕ) (hj : j ≤ r' + 1) :
    Function.Bijective (phiS_Mod L (E := Fin (r' + 1)) (V := Unit) (fun _ => 1) r' j hj) := by
  have hcomp : (splitHomEquiv L r' j hj).toLinearMap.comp (phiS_Mod L (fun _ => 1) r' j hj) =
      { toFun := fun u =>
          { toFun := fun v => (pairSym L (fun _ => 1) (r' + 1) j (r' + 1 - j) u v).1
              ⟨(topIdx (r' + 1)).1, by rw [(topIdx (r' + 1)).2]; omega⟩
            map_add' := fun _ _ => by simp
            map_smul' := fun _ _ => by simp }
        map_add' := fun _ _ => LinearMap.ext fun _ => by simp
        map_smul' := fun _ _ => LinearMap.ext fun _ => by simp } := by
    apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, splitHomEquiv, phiS_Mod,
      LinearMap.coe_mk, AddHom.coe_mk, KMod_split_topEquiv]
    change ((kObjEquiv L (fun _ => 1) r' (r' + 1) (by omega) (by omega))
      ((if h : (r' + 1 - j) + j ≤ r' + 1 then
        (kObjEquiv L (fun _ => 1) r' ((r' + 1 - j) + j) (by omega) (by omega)).symm.toLinearMap.comp
          (show SymMod L (Fin (r' + 1)) Unit (r' + 1) (r' + 1 - j) →ₗ[L]
              KMod L (Fin (r' + 1)) Unit (fun _ => 1) r' ((r' + 1 - j) + j) from
            { toFun := fun v => ⟨pairSym L (fun _ => 1) (r' + 1) j (r' + 1 - j) u v,
                contractSym_pairSym L (fun _ => 1) r' j (r' + 1 - j) u v⟩
              map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
              map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) })
      else 0) v)).1.1 (topIdx (r' + 1)) = _
    rw [dif_pos (by omega : (r' + 1 - j) + j ≤ r' + 1)]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [kObjEquiv_symm_comp L (fun _ => 1) r' ((r' + 1 - j) + j) (r' + 1) (by omega) (by omega) (by omega)]
    have hcv : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (z : KMod L (Fin (r' + 1)) Unit (fun _ => 1) r' m₁)
        (q : TIdx (Fin (r' + 1)) Unit (r' + 1) m₂),
        (castKMod L hm z).1.1 q = z.1.1 ⟨q.1, hm ▸ q.2⟩ := by
      intro m₁ m₂ hm; subst hm; intro z q; rfl
    exact hcv ((r' + 1 - j) + j) (r' + 1) (by omega) _ (topIdx (r' + 1))
  have hbij := pairSym_split_bijective L (r' + 1) j (r' + 1 - j) (by omega)
  rw [← hcomp] at hbij
  exact ((Function.Bijective.of_comp_iff' (splitHomEquiv L r' j hj).bijective _).mp hbij)
lemma HomModP_comp_phiS_Mod {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : Matrix V E L} {r' j : ℕ} (hj : j ≤ r' + 1)
    (S : SplitModelData L E V (Fin (r' + 1)) Unit φ)
    (θ : V → L) (hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v)
    (u : SymMod L E V (r' + 1) j) :
    HomModP L S θ hθP (-(j : ℤ)) (phiS_Mod L θ r' j hj u) =
      phiS_Mod L (fun _ => 1) r' j hj (mapSym L S.pE S.pV (r' + 1) j u) := by
  funext i; apply LinearMap.ext; intro v'
  by_cases hrg : i.1 + j ≤ r' + 1
  · apply (kObjEquiv L (fun _ => 1) r' (i.1 + j) (by omega) (by omega)).injective
    simp only [HomModP, phiS_Mod, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, dif_pos hrg]
    rw [KMap_kObjEquiv L S.pE S.pV θ (fun _ => 1) hθP r' (i.1 + j) (by omega) (by omega),
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    change mapSym L S.pE S.pV (r' + 1) (i.1 + j) (pairSym L θ (r' + 1) j i.1 u (mapSym L S.iE S.iV (r' + 1) i.1 v')) =
      pairSym L (fun _ => 1) (r' + 1) j i.1 (mapSym L S.pE S.pV (r' + 1) j u) v'
    rw [pairSym_natural L S.pE S.pV θ (fun _ => 1) hθP (r' + 1) j i.1 u, S.mapP_comp_mapI]
  · exact (kObj_subsingleton_of_not L (fun _ => 1) r' (by omega)).elim _ _
end PhiMapsAndSplitBijectivity
section AffineQisTheorems
lemma HomModH_eq_cast (L : Type) [CommRing L] [Algebra ℂ L]
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : V → E → L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit (Matrix.of φ))
    (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (hθL : ∀ v, S.pV () v = θ v)
    (hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v)
    (hθI : ∀ _ : Unit, ∑ v : V, θ v * S.iV v () = (1 : L))
    (hθQV : ∀ v' : V, ∑ v : V, θ v * (S.iV * S.pV) v v' = θ v')
    (p : ℤ) (y : HomMod L E V θ r' (p + 1)) :
    HomModDiff L φ θ hθφ r' p (castHomMod L (by omega : (p + 1) - 1 = p) (HomModH L S θ hθP hθI hθQV (p + 1) y)) +
    castHomMod L (by omega : (p + 1 + 1) - 1 = p + 1)
      (HomModH L S θ hθP hθI hθQV (p + 1 + 1) (HomModDiff L φ θ hθφ r' (p + 1) y)) =
    y - HomModI L S θ hθI (p + 1) (HomModP L S θ hθP (p + 1) y) := by
  rw [castHomMod_HomModDiff]
  exact HomModH_eq L S θ hθφ hθL hθP hθI hθQV (p + 1) y
lemma HomMod_split_exact_below (L : Type) [CommRing L] [Algebra ℂ L]
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : V → E → L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit (Matrix.of φ))
    (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (hθL : ∀ v, S.pV () v = θ v)
    (p : ℤ) (hp : p + 1 < -((r' + 1 : ℕ) : ℤ)) :
    IsQisTrip
      (0 : PUnit →ₗ[L] PUnit) (0 : PUnit →ₗ[L] PUnit)
      (HomModDiff L φ θ hθφ r' p) (HomModDiff L φ θ hθφ r' (p + 1))
      (0 : PUnit →ₗ[L] HomMod L E V θ r' (p + 1)) := by
  have hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v := fun v => by simp [hθL]
  have hθI : ∀ _ : Unit, ∑ v : V, θ v * S.iV v () = (1 : L) := fun _ => by
    have := congrFun (congrFun S.hpiV ()) (); simpa [Matrix.mul_apply, hθL] using this
  have hθQV : ∀ v' : V, ∑ v : V, θ v * (S.iV * S.pV) v v' = θ v' := fun v' => by
    calc ∑ v, θ v * (S.iV * S.pV) v v'
        = ∑ v, (θ v * S.iV v ()) * θ v' :=
          Finset.sum_congr rfl fun v _ => by simp [Matrix.mul_apply, hθL]; ring
      _ = (∑ v, θ v * S.iV v ()) * θ v' := (Finset.sum_mul _ _ _).symm
      _ = θ v' := by rw [hθI (), one_mul]
  have hsubD' : Subsingleton (HomMod L (Fin (r' + 1)) Unit (fun _ => 1) r' (p + 1)) :=
    ⟨fun α β => funext fun i => LinearMap.ext fun u =>
      (KObj_split_subsingleton L r' (by omega)).elim _ _⟩
  exact isQisTrip_of_proj_bijective
    (f'₁ := (0 : PUnit →ₗ[L] HomMod L (Fin (r' + 1)) Unit (fun _ => 1) r' (p + 1)))
    LinearMap.id LinearMap.id 0 0
    (HomModP L S θ hθP (p + 1))
    (HomModI L S θ hθI (p + 1))
    ((castHomMod L (by omega : (p + 1) - 1 = p)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p + 1)))
    ((castHomMod L (by omega : (p + 1 + 1) - 1 = p + 1)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p + 1 + 1)))
    (fun _ => rfl) (fun _ => rfl) (fun _ => Subsingleton.elim _ _)
    (fun w => HomModP_comp_HomModDiff L S θ hθφ hθL hθP p w)
    (fun y => HomModH_eq_cast L S θ hθφ hθL hθP hθI hθQV p y)
    (fun _ _ => map_zero _) (fun _ => map_zero _)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, hsubD'.elim _ _⟩⟩
lemma phiS_split_qis (L : Type) [CommRing L] [Algebra ℂ L]
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : V → E → L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit (Matrix.of φ))
    (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (hθL : ∀ v, S.pV () v = θ v)
    (p : ℤ) (j' : ℕ) (hp : p + 1 = -((j' + 1 : ℕ) : ℤ)) (hj : j' + 1 ≤ r' + 1) :
    IsQisTrip
      (diffSym L φ (r' + 1) (j' + 1))
      (diffSym L φ (r' + 1) j')
      (HomModDiff L φ θ hθφ r' p)
      (HomModDiff L φ θ hθφ r' (p + 1))
      ((castHomMod L hp.symm).toLinearMap.comp (phiS_Mod L θ r' (j' + 1) hj)) := by
  have hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v := fun v => by simp [hθL]
  have hθI : ∀ _ : Unit, ∑ v : V, θ v * S.iV v () = (1 : L) := fun _ => by
    have := congrFun (congrFun S.hpiV ()) (); simpa [Matrix.mul_apply, hθL] using this
  have hθQV : ∀ v' : V, ∑ v : V, θ v * (S.iV * S.pV) v v' = θ v' := fun v' => by
    calc ∑ v, θ v * (S.iV * S.pV) v v'
        = ∑ v, (θ v * S.iV v ()) * θ v' :=
          Finset.sum_congr rfl fun v _ => by simp [Matrix.mul_apply, hθL]; ring
      _ = (∑ v, θ v * S.iV v ()) * θ v' := (Finset.sum_mul _ _ _).symm
      _ = θ v' := by rw [hθI (), one_mul]
  refine isQisTrip_of_proj_bijective
    (f'₁ := (castHomMod L hp.symm).toLinearMap.comp (phiS_Mod L (fun _ => 1) r' (j' + 1) hj))
    (mapSym L S.pE S.pV (r' + 1) (j' + 1))
    (mapSym L S.iE S.iV (r' + 1) (j' + 1))
    (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) (j' + 1))
    (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) j')
    (HomModP L S θ hθP (p + 1))
    (HomModI L S θ hθI (p + 1))
    ((castHomMod L (by omega : (p + 1) - 1 = p)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p + 1)))
    ((castHomMod L (by omega : (p + 1 + 1) - 1 = p + 1)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p + 1 + 1)))
    (fun x' => split_mapI_comm_diff L S (r' + 1) j' x')
    (fun x' => S.mapP_comp_mapI (r' + 1) (j' + 1) x')
    (fun x => split_homotopy_eq L S (r' + 1) (j' + 1) x)
    (fun w => HomModP_comp_HomModDiff L S θ hθφ hθL hθP p w)
    (fun y => HomModH_eq_cast L S θ hθφ hθL hθP hθI hθQV p y)
    (fun x hx => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [castHomMod_HomModDiff, HomModDiff_phiS_Mod L φ θ hθφ r' j' hj x, hx, map_zero]
      funext i; apply LinearMap.ext; intro v; simp [castHomMod])
    (fun x => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      have hpc : ∀ (q₁ q₂ : ℤ) (hq : q₁ = q₂) (α : HomMod L E V θ r' q₁),
          HomModP L S θ hθP q₂ (castHomMod L hq α) = castHomMod L hq (HomModP L S θ hθP q₁ α) := by
        intro q₁ q₂ hq; subst hq; intro α; funext i; apply LinearMap.ext; intro v'; rfl
      rw [hpc, HomModP_comp_phiS_Mod L hj S θ hθP x])
    ((castHomMod L hp.symm).bijective.comp (phiS_split_bijective L r' (j' + 1) hj))
end AffineQisTheorems

section H4Bridge
open Finset Matrix
section SymVecBridge

lemma koszulSignSet_adj_swap {b i : ℕ} (s : Fin b) (S : Finset (Fin (b + 1))) (hS : S.card = i) :
    koszulSignSet (Equiv.swap s.castSucc s.succ) S hS =
      if s.castSucc ∈ S ∧ s.succ ∈ S then -1 else 1 := by
  let σ : Equiv.Perm (Fin (b + 1)) := Equiv.swap s.castSucc s.succ
  have hne : s.castSucc ≠ s.succ := ne_of_lt Fin.castSucc_lt_succ
  by_cases hboth : s.castSucc ∈ S ∧ s.succ ∈ S
  · rw [if_pos hboth]
    have hmap : S.map σ.toEmbedding = S := by
      ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨y, hy, rfl⟩
        by_cases hy1 : y = s.castSucc
        · subst hy1; simp [σ, hboth.2]
        · by_cases hy2 : y = s.succ
          · subst hy2; simp [σ, hboth.1]
          · rwa [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
      · intro hx
        refine ⟨σ x, ?_, by simp [σ]⟩
        by_cases hx1 : x = s.castSucc
        · subst hx1; simp [σ, hboth.2]
        · by_cases hx2 : x = s.succ
          · subst hx2; simp [σ, hboth.1]
          · rwa [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
    let eS := S.orderIsoOfFin hS
    let p₁ : Fin i := eS.symm ⟨s.castSucc, hboth.1⟩
    let p₂ : Fin i := eS.symm ⟨s.succ, hboth.2⟩
    have hpne : p₁ ≠ p₂ := fun h => hne (congrArg Subtype.val (eS.symm.injective h))
    have hperm : koszulPermSet σ S hS = Equiv.swap p₁ p₂ := by
      apply Equiv.Perm.ext; intro t
      have hval : ∀ (T₁ T₂ : Finset (Fin (b + 1))) (h₁ : T₁.card = i) (h₂ : T₂.card = i) (hT : T₁ = T₂) (q : Fin i),
          ((T₁.orderIsoOfFin h₁ q) : Fin (b + 1)) = ((T₂.orderIsoOfFin h₂ q) : Fin (b + 1)) := by
        intro _ _ _ _ hT _; subst hT; rfl
      apply eS.injective
      apply Subtype.ext
      have hL : ((eS (koszulPermSet σ S hS t)) : Fin (b + 1)) = σ (eS t).1 := by
        have h1 := hval (S.map σ.toEmbedding) S (by rw [Finset.card_map, hS]) hS hmap (koszulPermSet σ S hS t)
        rw [← h1]
        exact congrArg Subtype.val (((S.map σ.toEmbedding).orderIsoOfFin (by rw [Finset.card_map, hS])).apply_symm_apply _)
      rw [hL]
      by_cases ht1 : t = p₁
      · subst ht1
        rw [Equiv.swap_apply_left]
        dsimp [p₁, p₂]
        rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
        exact Equiv.swap_apply_left _ _
      · by_cases ht2 : t = p₂
        · subst ht2
          rw [Equiv.swap_apply_right]
          dsimp [p₁, p₂]
          rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
          exact Equiv.swap_apply_right _ _
        · rw [Equiv.swap_apply_of_ne_of_ne ht1 ht2]
          have h1 : (eS t).1 ≠ s.castSucc := fun h => ht1 (eS.injective (Subtype.ext (by dsimp [p₁]; rw [OrderIso.apply_symm_apply]; exact h)))
          have h2 : (eS t).1 ≠ s.succ := fun h => ht2 (eS.injective (Subtype.ext (by dsimp [p₂]; rw [OrderIso.apply_symm_apply]; exact h)))
          exact Equiv.swap_apply_of_ne_of_ne h1 h2
    rw [koszulSignSet, hperm, Equiv.Perm.sign_swap hpne]
  · rw [if_neg hboth]
    have hmono : StrictMono (koszulPermSet σ S hS) := by
      intro t₁ t₂ hlt
      have h1lt : (S.orderIsoOfFin hS t₁).1 < (S.orderIsoOfFin hS t₂).1 := (S.orderIsoOfFin hS).strictMono hlt
      have hσlt : σ (S.orderIsoOfFin hS t₁).1 < σ (S.orderIsoOfFin hS t₂).1 := by
        let x := (S.orderIsoOfFin hS t₁).1
        let y := (S.orderIsoOfFin hS t₂).1
        have hxS : x ∈ S := (S.orderIsoOfFin hS t₁).2
        have hyS : y ∈ S := (S.orderIsoOfFin hS t₂).2
        have hxy : x.1 < y.1 := Fin.lt_def.mp h1lt
        have hnot : ¬ (x = s.castSucc ∧ y = s.succ) := fun ⟨hx, hy⟩ => hboth ⟨hx ▸ hxS, hy ▸ hyS⟩
        refine Fin.lt_def.mpr ?_
        change (σ x).1 < (σ y).1
        by_cases hx1 : x = s.castSucc
        · have hy2 : y ≠ s.succ := fun hy => hnot ⟨hx1, hy⟩
          have hy1 : y ≠ s.castSucc := fun hy => by have := congrArg Fin.val hx1; have := congrArg Fin.val hy; omega
          rw [hx1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
          have : y.1 ≠ s.1 + 1 := fun h => hy2 (Fin.ext h)
          have : x.1 = s.1 := congrArg Fin.val hx1
          simp only [Fin.val_succ]; omega
        · by_cases hx2 : x = s.succ
          · have hy1 : y ≠ s.castSucc := fun hy => by have : x.1 = s.1 + 1 := congrArg Fin.val hx2; have : y.1 = s.1 := congrArg Fin.val hy; omega
            have hy2 : y ≠ s.succ := fun hy => by have := congrArg Fin.val hx2; have := congrArg Fin.val hy; omega
            rw [hx2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
            have : x.1 = s.1 + 1 := congrArg Fin.val hx2
            simp only [Fin.val_castSucc]; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
            by_cases hy1 : y = s.castSucc
            · rw [hy1, Equiv.swap_apply_left]
              have : y.1 = s.1 := congrArg Fin.val hy1
              simp only [Fin.val_succ]; omega
            · by_cases hy2 : y = s.succ
              · rw [hy2, Equiv.swap_apply_right]
                have : x.1 ≠ s.1 := fun h => hx1 (Fin.ext h)
                have : y.1 = s.1 + 1 := congrArg Fin.val hy2
                simp only [Fin.val_castSucc]; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hy1 hy2]; exact hxy
      exact ((S.map σ.toEmbedding).orderIsoOfFin _).symm.strictMono hσlt
    have hid : koszulPermSet σ S hS = 1 := by
      let π : Equiv.Perm (Fin i) := koszulPermSet σ S hS
      have hge : ∀ k : ℕ, ∀ t : Fin i, t.1 = k → t ≤ π t := by
        intro k; induction k using Nat.strong_induction_on with
        | h k ih =>
          intro t htk
          cases k with
          | zero => exact Fin.le_def.mpr (by omega)
          | succ k' =>
            let t' : Fin i := ⟨k', by omega⟩
            have hlt : t' < t := Fin.lt_def.mpr (by dsimp [t']; omega)
            have h1 : t' ≤ π t' := ih k' (Nat.lt_succ_self k') t' rfl
            have h2 : π t' < π t := hmono hlt
            have h1' : k' ≤ (π t').1 := Fin.le_def.mp h1
            have h2' : (π t').1 < (π t).1 := Fin.lt_def.mp h2
            exact Fin.le_def.mpr (by omega)
      have hle : ∀ t : Fin i, π t ≤ t := by
        intro t
        have hlt_inv : StrictMono π.symm := fun a b hab => by
          by_contra h
          have hba : π.symm b ≤ π.symm a := not_lt.mp h
          rcases eq_or_lt_of_le hba with heq | hlt'
          · exact ne_of_lt hab (π.symm.injective heq).symm
          · have hlt'' : π (π.symm b) < π (π.symm a) := hmono hlt'
            simp only [Equiv.apply_symm_apply] at hlt''
            exact not_lt.mpr (le_of_lt hab) hlt''
        have hge_inv : ∀ k : ℕ, ∀ q : Fin i, q.1 = k → q ≤ π.symm q := by
          intro k; induction k using Nat.strong_induction_on with
          | h k ih =>
            intro q hqk
            cases k with
            | zero => exact Fin.le_def.mpr (by omega)
            | succ k' =>
              let q' : Fin i := ⟨k', by omega⟩
              have hlt : q' < q := Fin.lt_def.mpr (by dsimp [q']; omega)
              have h1 : q' ≤ π.symm q' := ih k' (Nat.lt_succ_self k') q' rfl
              have h2 : π.symm q' < π.symm q := hlt_inv hlt
              have h1' : k' ≤ (π.symm q').1 := Fin.le_def.mp h1
              have h2' : (π.symm q').1 < (π.symm q).1 := Fin.lt_def.mp h2
              exact Fin.le_def.mpr (by omega)
        have h1 : π t ≤ π.symm (π t) := hge_inv (π t).1 (π t) rfl
        simpa using h1
      apply Equiv.Perm.ext; intro t
      exact le_antisymm (hle t) (hge t.1 t rfl)
    rw [koszulSignSet, hid, map_one]

lemma permT_all_of_adj_swaps {L E V : Type} [CommRing L] [Algebra ℂ L] {b i : ℕ} (u : TMod L E V (b + 1) i)
    (hadj : ∀ s : Fin b, permT L (Equiv.swap s.castSucc s.succ) u = u) :
    ∀ σ : Equiv.Perm (Fin (b + 1)), permT L σ u = u := by
  have hmul : ∀ τ σ, permT L τ u = u → permT L σ u = u → permT L (τ * σ) u = u := fun τ σ hτ hσ => by
    rw [permT_mul, hσ, hτ]
  have hswap_lt : ∀ (d : ℕ) (x y : Fin (b + 1)), x.1 < y.1 → y.1 - x.1 = d → permT L (Equiv.swap x y) u = u := by
    intro d; induction d using Nat.strong_induction_on with
    | h d ih =>
      intro x y hxy hd
      by_cases hd1 : y.1 = x.1 + 1
      · let s : Fin b := ⟨x.1, by omega⟩
        have hx : x = s.castSucc := Fin.ext rfl
        have hy : y = s.succ := Fin.ext (by dsimp [s]; omega)
        rw [hx, hy]; exact hadj s
      · let z : Fin (b + 1) := ⟨x.1 + 1, by omega⟩
        have hxz : permT L (Equiv.swap x z) u = u := by
          let s : Fin b := ⟨x.1, by omega⟩
          have hx : x = s.castSucc := Fin.ext rfl
          have hz : z = s.succ := Fin.ext rfl
          rw [hx, hz]; exact hadj s
        have hzy : permT L (Equiv.swap z y) u = u :=
          ih (y.1 - z.1) (by dsimp [z]; omega) z y (by dsimp [z]; omega) rfl
        have hconj : Equiv.swap x y = Equiv.swap x z * Equiv.swap z y * Equiv.swap x z := by
          apply Equiv.Perm.ext; intro t
          have h1 : x ≠ z := fun h => by have := congrArg Fin.val h; dsimp [z] at this; omega
          have h2 : z ≠ y := fun h => by have := congrArg Fin.val h; dsimp [z] at this; omega
          have h3 : x ≠ y := fun h => by have := congrArg Fin.val h; omega
          simp only [Equiv.Perm.mul_apply]
          by_cases ht1 : t = x
          · subst ht1; simp [Equiv.swap_apply_of_ne_of_ne, h3.symm, h2.symm]
          · by_cases ht2 : t = y
            · subst ht2; simp [Equiv.swap_apply_of_ne_of_ne, h3.symm, h2.symm]
            · by_cases ht3 : t = z
              · subst ht3; simp [Equiv.swap_apply_of_ne_of_ne, h1.symm, h2, h1, h3]
              · simp [Equiv.swap_apply_of_ne_of_ne, ht1, ht2, ht3]
        rw [hconj]; exact hmul _ _ (hmul _ _ hxz hzy) hxz
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact permT_one L u
  | swap_mul f x y hne ih =>
    refine hmul (Equiv.swap x y) f ?_ ih
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hswap_lt (y.1 - x.1) x y hlt rfl
    · rw [Equiv.swap_comm]; exact hswap_lt (x.1 - y.1) y x hgt rfl

def symToVec {L E V : Type} [CommRing L] [Algebra ℂ L] {b i : ℕ} :
    SymMod L E V (b + 1) i →ₗ[L] ((Fin (b + 1) → E ⊕ V) → L) where
  toFun u f := if h : (leftPos f).card = i then u.1 ⟨f, h⟩ else 0
  map_add' u v := funext fun f => by by_cases h : (leftPos f).card = i <;> simp [h]
  map_smul' c u := funext fun f => by by_cases h : (leftPos f).card = i <;> simp [h]

lemma symToVec_injective {L E V : Type} [CommRing L] [Algebra ℂ L] {b i : ℕ} :
    Function.Injective (symToVec (L := L) (E := E) (V := V) (b := b) (i := i)) := by
  intro u v h
  apply Subtype.ext; funext f
  have hf := congrFun h f.1
  dsimp [symToVec] at hf
  rwa [dif_pos f.2, dif_pos f.2] at hf

lemma symToVec_mem_SL {L E V : Type} [CommRing L] [Algebra ℂ L] {b i : ℕ} (u : SymMod L E V (b + 1) i) :
    (∀ f, (leftPos f).card ≠ i → symToVec u f = 0) ∧
    (∀ f (s : Fin b), symToVec u (f ∘ Equiv.swap s.castSucc s.succ) =
      if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -symToVec u f else symToVec u f) := by
  constructor
  · intro f hf; dsimp [symToVec]; rw [dif_neg hf]
  · intro f s
    let σ : Equiv.Perm (Fin (b + 1)) := Equiv.swap s.castSucc s.succ
    have hcard : (leftPos (f ∘ σ)).card = (leftPos f).card := by
      refine Finset.card_bij (fun t _ => σ t) ?_ ?_ ?_
      · intro t ht; simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ht ⊢; exact ht
      · intro _ _ _ _ h; exact σ.injective h
      · intro t ht; simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        exact ⟨σ t, by simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Equiv.swap_apply_self, σ]; exact ht, by simp [σ]⟩
    dsimp [symToVec]
    by_cases hfi : (leftPos f).card = i
    · have hfi' : (leftPos (f ∘ σ)).card = i := hcard.trans hfi
      rw [dif_pos hfi', dif_pos hfi]
      have hpu := congrFun (u.2 σ) ⟨f, hfi⟩
      dsimp [permT] at hpu
      have hinv : σ⁻¹ = σ := Equiv.swap_inv _ _
      rw [hinv, koszulSignSet_adj_swap s (leftPos f) hfi] at hpu
      have hmem : (s.castSucc ∈ leftPos f ∧ s.succ ∈ leftPos f) ↔ ((f s.castSucc).isLeft ∧ (f s.succ).isLeft) := by
        simp [leftPos]
      have hpa : permAct σ ⟨f, hfi⟩ = ⟨f ∘ σ, hfi'⟩ := by
        apply Subtype.ext; funext t; simp [permAct, σ]
      rw [hpa] at hpu
      by_cases hboth : (f s.castSucc).isLeft ∧ (f s.succ).isLeft
      · rw [if_pos hboth]; rw [if_pos (hmem.mpr hboth), unitSign_neg_one, neg_one_mul] at hpu
        exact neg_eq_iff_eq_neg.mp hpu
      · rw [if_neg hboth]; rw [if_neg (mt hmem.mp hboth), unitSign_one, one_mul] at hpu
        exact hpu
    · have hfi' : (leftPos (f ∘ σ)).card ≠ i := fun h => hfi (hcard.symm.trans h)
      rw [dif_neg hfi', dif_neg hfi]; split_ifs <;> simp

lemma vec_mem_SL_iff {L E V : Type} [CommRing L] [Algebra ℂ L] {b i : ℕ} (v : (Fin (b + 1) → E ⊕ V) → L) :
    ((∀ f, (leftPos f).card ≠ i → v f = 0) ∧
     (∀ f (s : Fin b), v (f ∘ Equiv.swap s.castSucc s.succ) =
       if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -v f else v f)) ↔
    ∃ u : SymMod L E V (b + 1) i, symToVec u = v := by
  constructor
  · rintro ⟨hsupp, hsym⟩
    have hperm : ∀ σ : Equiv.Perm (Fin (b + 1)), permT L σ (fun f : TIdx E V (b + 1) i => v f.1) = (fun f => v f.1) := by
      refine permT_all_of_adj_swaps _ fun s => ?_
      funext f
      let σ : Equiv.Perm (Fin (b + 1)) := Equiv.swap s.castSucc s.succ
      change unitSign L (koszulSignSet σ⁻¹ (leftPos f.1) f.2) * v (permAct σ⁻¹ f).1 = v f.1
      have hinv : σ⁻¹ = σ := Equiv.swap_inv _ _
      rw [hinv, koszulSignSet_adj_swap s (leftPos f.1) f.2]
      have hpa : (permAct σ f).1 = f.1 ∘ σ := funext fun t => by simp [permAct, σ]
      rw [hpa, hsym f.1 s]
      have hmem : (s.castSucc ∈ leftPos f.1 ∧ s.succ ∈ leftPos f.1) ↔ ((f.1 s.castSucc).isLeft ∧ (f.1 s.succ).isLeft) := by
        simp [leftPos]
      by_cases hboth : (f.1 s.castSucc).isLeft ∧ (f.1 s.succ).isLeft
      · rw [if_pos (hmem.mpr hboth), if_pos hboth, unitSign_neg_one]; ring
      · rw [if_neg (mt hmem.mp hboth), if_neg hboth, unitSign_one, one_mul]
    refine ⟨⟨fun f => v f.1, hperm⟩, funext fun f => ?_⟩
    dsimp [symToVec]
    split_ifs with h
    · rfl
    · exact (hsupp f h).symm
  · rintro ⟨u, rfl⟩
    exact symToVec_mem_SL u

def Mmat {L E V : Type} [CommRing L] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {b : ℕ} (φ : V → E → L) : Matrix (Fin (b + 1) → E ⊕ V) (Fin (b + 1) → E ⊕ V) L :=
  fun f f' => ∑ t : Fin (b + 1), match f t, f' t with
    | .inr v, .inl e => if f' = Function.update f t (.inl e) then
        (-1 : L) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card * φ v e else 0
    | _, _ => 0

lemma Mmat_mulVec_symToVec {L E V : Type} [CommRing L] [Algebra ℂ L] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {b i : ℕ} (φ : V → E → L) (u : SymMod L E V (b + 1) (i + 1)) :
    Matrix.mulVecLin (Mmat φ) (symToVec u) = symToVec (diffSym L φ (b + 1) i u) := by
  funext f
  change ∑ f' : Fin (b + 1) → E ⊕ V, Mmat φ f f' * symToVec u f' = symToVec (diffSym L φ (b + 1) i u) f
  have hM : ∀ f' : Fin (b + 1) → E ⊕ V, Mmat φ f f' * symToVec u f' =
      ∑ t : Fin (b + 1), (match f t, f' t with
        | .inr v, .inl e => if f' = Function.update f t (.inl e) then
            (-1 : L) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card * φ v e else 0
        | _, _ => 0) * symToVec u f' := fun f' => Finset.sum_mul _ _ _
  simp_rw [hM]; rw [Finset.sum_comm]
  have hinner : ∀ t : Fin (b + 1), (∑ f' : Fin (b + 1) → E ⊕ V, (match f t, f' t with
      | .inr v, .inl e => if f' = Function.update f t (.inl e) then
          (-1 : L) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card * φ v e else 0
      | _, _ => 0) * symToVec u f') =
      match f t with
      | .inl _ => 0
      | .inr v => (-1 : L) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card *
          ∑ e : E, φ v e * symToVec u (Function.update f t (.inl e)) := by
    intro t; cases hft : f t with
    | inl _ => simp
    | inr v =>
      dsimp only; rw [Finset.mul_sum]
      have hterm : ∀ f' : Fin (b + 1) → E ⊕ V, (match (Sum.inr v : E ⊕ V), f' t with
          | .inr v, .inl e => if f' = Function.update f t (.inl e) then
              (-1 : L) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card * φ v e else 0
          | _, _ => 0) * symToVec u f' =
          ∑ e : E, if f' = Function.update f t (.inl e) then
            (-1 : L) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card * (φ v e * symToVec u (Function.update f t (.inl e))) else 0 := by
        intro f'; cases hf't : f' t with
        | inr _ =>
          dsimp only; rw [zero_mul]; symm; refine Finset.sum_eq_zero fun e _ => ?_
          rw [if_neg]; intro h; have h0 := congrFun h t; rw [hf't, Function.update_self] at h0; cases h0
        | inl e0 =>
          dsimp only; rw [Finset.sum_eq_single e0]
          · by_cases hupd : f' = Function.update f t (.inl e0)
            · rw [if_pos hupd, if_pos hupd]; subst hupd; ring
            · rw [if_neg hupd, if_neg hupd, zero_mul]
          · intro e _ hne; rw [if_neg]; intro h; have h0 := congrFun h t; rw [hf't, Function.update_self] at h0; exact hne (Sum.inl.inj h0).symm
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      refine (Finset.sum_congr rfl fun f' _ => hterm f').trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (Function.update f t (.inl e))]
      · rw [if_pos rfl]
      · intro f' _ hne; exact if_neg hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [Finset.sum_congr rfl fun t _ => hinner t]
  dsimp [symToVec]
  by_cases hfi : (leftPos f).card = i
  · rw [dif_pos hfi]
    dsimp [diffSym, diffT]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases hft : f t with
    | inl e =>
      dsimp only; split
      · rfl
      · rename_i v h'; rw [hft] at h'; cases h'
    | inr v =>
      dsimp only; split
      · rename_i e h'; rw [hft] at h'; cases h'
      · rename_i v' h'; rw [hft] at h'; cases Sum.inr.inj h'
        have hcard_upd : ∀ e : E, (leftPos (Function.update f t (.inl e))).card = i + 1 := fun e => by
          have hnot : t ∉ leftPos f := by simp [leftPos, hft]
          have heq : leftPos (Function.update f t (.inl e)) = insert t (leftPos f) := by
            ext s; simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hs : s = t
            · subst hs; simp
            · simp [hs]
          rw [heq, Finset.card_insert_of_notMem hnot, hfi]
        have hrank : (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card = leftRank (leftPos f) t := by
          dsimp [leftRank, leftPos]; congr 1; ext s; simp [and_comm]
        rw [hrank]; congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [dif_pos (hcard_upd e)]; rfl
  · rw [dif_neg hfi]
    refine Finset.sum_eq_zero fun t _ => ?_
    cases hft : f t with
    | inl _ => rfl
    | inr v =>
      dsimp only
      rw [Finset.sum_eq_zero, mul_zero]; intro e _
      have hcard_upd : (leftPos (Function.update f t (.inl e))).card ≠ i + 1 := by
        have hnot : t ∉ leftPos f := by simp [leftPos, hft]
        have heq : leftPos (Function.update f t (.inl e)) = insert t (leftPos f) := by
          ext s; simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hs : s = t
          · subst hs; simp
          · simp [hs]
        rw [heq, Finset.card_insert_of_notMem hnot]; omega
      rw [dif_neg hcard_upd, mul_zero]

lemma Mmat_transpose_mulVec_symToVec {L E V : Type} [CommRing L] [Algebra ℂ L] [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {b i : ℕ} (φ : V → E → L) (u : SymMod L E V (b + 1) i) :
    Matrix.mulVecLin (Mmat φ).transpose (symToVec u) = symToVec (diffSymDual L φ (b + 1) i u) := by
  funext f
  change ∑ f' : Fin (b + 1) → E ⊕ V, Mmat φ f' f * symToVec u f' = symToVec (diffSymDual L φ (b + 1) i u) f
  have hM : ∀ f' : Fin (b + 1) → E ⊕ V, Mmat φ f' f * symToVec u f' =
      ∑ t : Fin (b + 1), (match f' t, f t with
        | .inr v, .inl e => if f = Function.update f' t (.inl e) then
            (-1 : L) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f' s).isLeft).card * φ v e else 0
        | _, _ => 0) * symToVec u f' := fun f' => Finset.sum_mul _ _ _
  simp_rw [hM]; rw [Finset.sum_comm]
  have hinner : ∀ t : Fin (b + 1), (∑ f' : Fin (b + 1) → E ⊕ V, (match f' t, f t with
      | .inr v, .inl e => if f = Function.update f' t (.inl e) then
          (-1 : L) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f' s).isLeft).card * φ v e else 0
      | _, _ => 0) * symToVec u f') =
      match f t with
      | .inr _ => 0
      | .inl e => (-1 : L) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card *
          ∑ v : V, φ v e * symToVec u (Function.update f t (.inr v)) := by
    intro t; cases hft : f t with
    | inr _ => refine Finset.sum_eq_zero fun f' _ => by cases f' t <;> simp
    | inl e =>
      dsimp only; rw [Finset.mul_sum]
      have hterm : ∀ f' : Fin (b + 1) → E ⊕ V, (match f' t, (Sum.inl e : E ⊕ V) with
          | .inr v, .inl e => if f = Function.update f' t (.inl e) then
              (-1 : L) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f' s).isLeft).card * φ v e else 0
          | _, _ => 0) * symToVec u f' =
          ∑ v : V, if f' = Function.update f t (.inr v) then
            (-1 : L) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card * (φ v e * symToVec u (Function.update f t (.inr v))) else 0 := by
        intro f'; cases hf't : f' t with
        | inl _ =>
          dsimp only; rw [zero_mul]; symm; refine Finset.sum_eq_zero fun v _ => ?_
          rw [if_neg]; intro h; have h0 := congrFun h t; rw [hf't, Function.update_self] at h0; cases h0
        | inr v0 =>
          dsimp only; rw [Finset.sum_eq_single v0]
          · have hiff : f = Function.update f' t (.inl e) ↔ f' = Function.update f t (.inr v0) := by
              constructor
              · intro hf; ext s; by_cases hs : s = t
                · subst hs; rw [Function.update_self, hf't]
                · rw [Function.update_of_ne hs, hf, Function.update_of_ne hs]
              · intro hf'; ext s; by_cases hs : s = t
                · subst hs; rw [Function.update_self, hft]
                · rw [Function.update_of_ne hs, hf', Function.update_of_ne hs]
            by_cases hupd : f' = Function.update f t (.inr v0)
            · rw [if_pos (hiff.mpr hupd), if_pos hupd]
              have hcard : (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f' s).isLeft).card = (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card := by
                congr 1; ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor <;> rintro ⟨hlt, hl⟩ <;> exact ⟨hlt, by rw [hupd, Function.update_of_ne (ne_of_lt hlt)] at *; exact hl⟩
              rw [hcard]; subst hupd; ring
            · rw [if_neg (fun h => hupd (hiff.mp h)), if_neg hupd, zero_mul]
          · intro v _ hne; rw [if_neg]; intro h; have h0 := congrFun h t; rw [hf't, Function.update_self] at h0; exact hne (Sum.inr.inj h0).symm
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
      refine (Finset.sum_congr rfl fun f' _ => hterm f').trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single (Function.update f t (.inr v))]
      · rw [if_pos rfl]
      · intro f' _ hne; exact if_neg hne
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [Finset.sum_congr rfl fun t _ => hinner t]
  dsimp [symToVec]
  by_cases hfi : (leftPos f).card = i + 1
  · rw [dif_pos hfi]
    dsimp [diffSymDual, diffTDual]
    refine Finset.sum_congr rfl fun t _ => ?_
    cases hft : f t with
    | inr v =>
      dsimp only; split
      · rfl
      · rename_i e h'; rw [hft] at h'; cases h'
    | inl e =>
      dsimp only; split
      · rename_i v h'; rw [hft] at h'; cases h'
      · rename_i e' h'; rw [hft] at h'; cases Sum.inl.inj h'
        have hcard_upd : ∀ v : V, (leftPos (Function.update f t (.inr v))).card = i := fun v => by
          have hmem : t ∈ leftPos f := by simp [leftPos, hft]
          have heq : leftPos (Function.update f t (.inr v)) = (leftPos f).erase t := by
            ext s; simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
            by_cases hs : s = t
            · subst hs; simp
            · simp [hs]
          rw [heq, Finset.card_erase_of_mem hmem, hfi]; omega
        have hrank : (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card = leftRank (leftPos f) t := by
          dsimp [leftRank, leftPos]; congr 1; ext s; simp [and_comm]
        rw [hrank]; congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [dif_pos (hcard_upd v)]; rfl
  · rw [dif_neg hfi]
    refine Finset.sum_eq_zero fun t _ => ?_
    cases hft : f t with
    | inr _ => rfl
    | inl e =>
      dsimp only
      rw [Finset.sum_eq_zero, mul_zero]; intro v _
      have hcard_upd : (leftPos (Function.update f t (.inr v))).card ≠ i := by
        have hmem : t ∈ leftPos f := by simp [leftPos, hft]
        have heq : leftPos (Function.update f t (.inr v)) = (leftPos f).erase t := by
          ext s; simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hs : s = t
          · subst hs; simp
          · simp [hs]
        rw [heq, Finset.card_erase_of_mem hmem]
        have hpos : 0 < (leftPos f).card := Finset.card_pos.mpr ⟨t, hmem⟩
        omega
      rw [dif_neg hcard_upd, mul_zero]

end SymVecBridge


section HomMatBridge

lemma intSignL_eq_neg_one_pow_natAbs (L : Type*) [CommRing L] (q : ℤ) :
    intSignL L q = (-1 : L) ^ q.natAbs := by
  dsimp [intSignL]
  by_cases h : q % 2 = 0
  · rw [if_pos h]
    exact (even_iff_two_dvd.mpr (by omega : 2 ∣ q.natAbs)).neg_one_pow.symm
  · rw [if_neg h]
    exact (Nat.odd_iff.mpr (by omega : q.natAbs % 2 = 1)).neg_one_pow.symm

lemma strictMono_perm_eq_one {n : ℕ} (π : Equiv.Perm (Fin n)) (hmono : StrictMono π) : π = 1 := by
  have hge : ∀ k : ℕ, ∀ t : Fin n, t.1 = k → t ≤ π t := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t htk
      cases k with
      | zero => exact Fin.le_def.mpr (by omega)
      | succ k' =>
        let t' : Fin n := ⟨k', by omega⟩
        have hlt : t' < t := Fin.lt_def.mpr (by dsimp [t']; omega)
        have h1 : k' ≤ (π t').1 := Fin.le_def.mp (ih k' (Nat.lt_succ_self k') t' rfl)
        have h2 : (π t').1 < (π t).1 := Fin.lt_def.mp (hmono hlt)
        exact Fin.le_def.mpr (by omega)
  have hlt_inv : StrictMono π.symm := fun a b hab => by
    by_contra h
    rcases eq_or_lt_of_le (not_lt.mp h) with heq | hlt'
    · exact ne_of_lt hab (π.symm.injective heq).symm
    · have hlt'' : π (π.symm b) < π (π.symm a) := hmono hlt'
      simp only [Equiv.apply_symm_apply] at hlt''
      exact not_lt.mpr (le_of_lt hab) hlt''
  have hge_inv : ∀ k : ℕ, ∀ q : Fin n, q.1 = k → q ≤ π.symm q := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro q hqk
      cases k with
      | zero => exact Fin.le_def.mpr (by omega)
      | succ k' =>
        let q' : Fin n := ⟨k', by omega⟩
        have hlt : q' < q := Fin.lt_def.mpr (by dsimp [q']; omega)
        have h1 : k' ≤ (π.symm q').1 := Fin.le_def.mp (ih k' (Nat.lt_succ_self k') q' rfl)
        have h2 : (π.symm q').1 < (π.symm q).1 := Fin.lt_def.mp (hlt_inv hlt)
        exact Fin.le_def.mpr (by omega)
  apply Equiv.Perm.ext; intro t
  have hle : π t ≤ t := by simpa using hge_inv (π t).1 (π t) rfl
  exact le_antisymm hle (hge t.1 t rfl)

lemma leftPos_cons_inr {E V : Type} {b : ℕ} (v : V) (g : Fin b → E ⊕ V) :
    (leftPos (Fin.cons (.inr v) g)).card = (leftPos g).card := by
  refine Finset.card_bij (fun t _ => t.pred (by
    intro h0; subst h0; simp [leftPos] at *)) ?_ ?_ ?_
  · intro t ht
    simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    cases t using Fin.cases with
    | zero => simp at ht
    | succ s => simpa using ht
  · intro t₁ h1 t₂ h2 heq
    cases t₁ using Fin.cases with
    | zero => simp [leftPos] at h1
    | succ s₁ =>
      cases t₂ using Fin.cases with
      | zero => simp [leftPos] at h2
      | succ s₂ => simp only [Fin.pred_succ] at heq; rw [heq]
  · intro s hs
    simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact ⟨s.succ, by simp [leftPos, hs], Fin.pred_succ s⟩

lemma symMod_cons_inr_eq_snocRight {L E V : Type} [CommRing L] [Algebra ℂ L]
    {b j : ℕ} (w : SymMod L E V (b + 1) j) (g : TIdx E V b j) (v : V) :
    w.1 ⟨Fin.cons (.inr v) g.1, (leftPos_cons_inr v g.1).trans g.2⟩ = w.1 (snocRight g v) := by
  let σ : Equiv.Perm (Fin (b + 1)) :=
    { toFun := Fin.lastCases 0 Fin.succ
      invFun := Fin.cases (Fin.last b) Fin.castSucc
      left_inv := Fin.lastCases (by simp) (fun i => by simp)
      right_inv := Fin.cases (by simp) (fun i => by simp) }
  let f : TIdx E V (b + 1) j := ⟨Fin.cons (.inr v) g.1, (leftPos_cons_inr v g.1).trans g.2⟩
  have hact : permAct σ⁻¹ f = snocRight g v := by
    apply Subtype.ext; funext t
    change f.1 (σ t) = (snocRight g v).1 t
    refine Fin.lastCases ?_ (fun s => ?_) t
    · simp [σ, f, snocRight]
    · simp [σ, f, snocRight]
  have hmono : StrictMono (koszulPermSet σ⁻¹ (leftPos f.1) f.2) := by
    intro t₁ t₂ hlt
    have h1lt : (leftPos f.1).orderIsoOfFin f.2 t₁ < (leftPos f.1).orderIsoOfFin f.2 t₂ :=
      (leftPos f.1).orderIsoOfFin f.2 |>.strictMono hlt
    have hxne : ∀ t : Fin j, ((leftPos f.1).orderIsoOfFin f.2 t).1 ≠ 0 := fun t h0 => by
      have hm := ((leftPos f.1).orderIsoOfFin f.2 t).2
      rw [h0] at hm; simp [leftPos, f] at hm
    have hσlt : σ⁻¹ ((leftPos f.1).orderIsoOfFin f.2 t₁).1 < σ⁻¹ ((leftPos f.1).orderIsoOfFin f.2 t₂).1 := by
      generalize hx1 : ((leftPos f.1).orderIsoOfFin f.2 t₁).1 = x₁
      generalize hx2 : ((leftPos f.1).orderIsoOfFin f.2 t₂).1 = x₂
      have h12 : x₁ < x₂ := by rw [← hx1, ← hx2]; exact h1lt
      have hne1 : x₁ ≠ 0 := hx1 ▸ hxne t₁
      have hne2 : x₂ ≠ 0 := hx2 ▸ hxne t₂
      cases x₁ using Fin.cases with
      | zero => exact absurd rfl hne1
      | succ s₁ =>
        cases x₂ using Fin.cases with
        | zero => exact absurd rfl hne2
        | succ s₂ =>
          have hs : s₁ < s₂ := Fin.succ_lt_succ_iff.mp h12
          change s₁.castSucc < s₂.castSucc
          exact Fin.castSucc_lt_castSucc_iff.mpr hs
    exact (((leftPos f.1).map σ⁻¹.toEmbedding).orderIsoOfFin _).symm.strictMono hσlt
  have hks : koszulSignSet σ⁻¹ (leftPos f.1) f.2 = 1 := by
    rw [koszulSignSet, strictMono_perm_eq_one _ hmono, map_one]
  have hsym := congrFun (w.2 σ) f
  dsimp [permT] at hsym
  rw [hks, unitSign_one, one_mul, hact] at hsym
  exact hsym.symm

def IsHomL {L E V : Type} [CommRing L] [Fintype V] {b : ℕ}
    (θ : V → L) (q : ℤ) (α : Matrix (Fin (b + 1) → E ⊕ V) (Fin (b + 1) → E ⊕ V) L) : Prop :=
  (∀ f' f, ((leftPos f').card : ℤ) ≠ ((leftPos f).card : ℤ) - q → α f' f = 0) ∧
  (∀ f f' (s : Fin b), α (f' ∘ Equiv.swap s.castSucc s.succ) f =
    if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -α f' f else α f' f) ∧
  (∀ f' f (s : Fin b), α f' (f ∘ Equiv.swap s.castSucc s.succ) =
    if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -α f' f else α f' f) ∧
  (∀ f (g : Fin b → E ⊕ V), ∑ v : V, θ v * α (Fin.cons (.inr v) g) f = 0)

noncomputable def homModToMat {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b : ℕ} {q : ℤ} :
    HomMod L E V θ b q →ₗ[L] Matrix (Fin (b + 1) → E ⊕ V) (Fin (b + 1) → E ⊕ V) L where
  toFun ψ := Matrix.of fun f' f =>
    if h : ((leftPos f').card : ℤ) = ((leftPos f).card : ℤ) - q then
      let i : ℕ := (leftPos f).card
      have hi : i < b + 2 := by
        have : i ≤ Fintype.card (Fin (b + 1)) := Finset.card_le_univ _
        rw [Fintype.card_fin] at this; omega
      let j : ℕ := (leftPos f').card
      have hj : j ≤ b + 1 := by
        have : j ≤ Fintype.card (Fin (b + 1)) := Finset.card_le_univ _
        rwa [Fintype.card_fin] at this
      let u : SymMod L E V (b + 1) i := reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L))
      (kObjEquiv L θ b j (p := q - (i : ℤ)) (by omega) (by omega) (ψ ⟨i, hi⟩ u)).1.1 ⟨f', rfl⟩
    else 0
  map_add' ψ₁ ψ₂ := by
    ext f' f
    simp only [Matrix.add_apply, Matrix.of_apply]
    split_ifs with h
    · simp only [Pi.add_apply, LinearMap.add_apply, map_add]; rfl
    · simp
  map_smul' c ψ := by
    ext f' f
    simp only [Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs with h
    · simp only [Pi.smul_apply, LinearMap.smul_apply, map_smul]; rfl
    · simp

lemma homModToMat_apply_eq {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b i j : ℕ} {q : ℤ} (ψ : HomMod L E V θ b q)
    (f : TIdx E V (b + 1) i) (f' : TIdx E V (b + 1) j)
    (hi : i < b + 2) (h : (j : ℤ) = (i : ℤ) - q) (hrg : -((b + 1 : ℕ) : ℤ) ≤ q - (i : ℤ) ∧ q - (i : ℤ) ≤ 0) :
    homModToMat ψ f'.1 f.1 =
      (kObjEquiv L θ b j hrg (by omega) (ψ ⟨i, hi⟩ (reynoldsT L E V (b + 1) i (Pi.single f (1 : L))))).1.1 f' := by
  have hgen : ∀ (i₁ i₂ j₁ j₂ : ℕ) (hi₁ : i₁ = i₂) (hj₁ : j₁ = j₂)
      (f₁ : TIdx E V (b + 1) i₁) (f₂ : TIdx E V (b + 1) i₂) (hf : f₁.1 = f₂.1)
      (g₁ : TIdx E V (b + 1) j₁) (g₂ : TIdx E V (b + 1) j₂) (hg : g₁.1 = g₂.1)
      (hi1 : i₁ < b + 2) (hi2 : i₂ < b + 2)
      (hrg1 : -((b + 1 : ℕ) : ℤ) ≤ q - (i₁ : ℤ) ∧ q - (i₁ : ℤ) ≤ 0)
      (hrg2 : -((b + 1 : ℕ) : ℤ) ≤ q - (i₂ : ℤ) ∧ q - (i₂ : ℤ) ≤ 0)
      (hk1 : (-(q - (i₁ : ℤ))).toNat = j₁) (hk2 : (-(q - (i₂ : ℤ))).toNat = j₂),
      (kObjEquiv L θ b j₁ hrg1 hk1 (ψ ⟨i₁, hi1⟩ (reynoldsT L E V (b + 1) i₁ (Pi.single f₁ (1 : L))))).1.1 g₁ =
      (kObjEquiv L θ b j₂ hrg2 hk2 (ψ ⟨i₂, hi2⟩ (reynoldsT L E V (b + 1) i₂ (Pi.single f₂ (1 : L))))).1.1 g₂ := by
    intro i₁ i₂ j₁ j₂ hi₁ hj₁; subst hi₁; subst hj₁
    intro f₁ f₂ hf g₁ g₂ hg _ _ _ _ _ _
    have hf' : f₁ = f₂ := Subtype.ext hf
    have hg' : g₁ = g₂ := Subtype.ext hg
    subst hf'; subst hg'; rfl
  simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  rw [dif_pos (by rw [f'.2, f.2]; exact h)]
  exact hgen _ i _ j f.2 f'.2 ⟨f.1, rfl⟩ f rfl ⟨f'.1, rfl⟩ f' rfl _ hi _ hrg _ (by omega)

lemma homModToMat_mulVec_symToVec {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b : ℕ} {q : ℤ} (ψ : HomMod L E V θ b q)
    (i : Fin (b + 2)) (u : SymMod L E V (b + 1) i.1)
    (hrg : -((b + 1 : ℕ) : ℤ) ≤ q - (i.1 : ℤ) ∧ q - (i.1 : ℤ) ≤ 0) :
    Matrix.mulVecLin (homModToMat ψ) (symToVec u) =
      symToVec (kObjEquiv L θ b (-(q - (i.1 : ℤ))).toNat hrg rfl (ψ i u)).1 := by
  let j : ℕ := (-(q - (i.1 : ℤ))).toNat
  have hj_eq : (j : ℤ) = (i.1 : ℤ) - q := by omega
  funext f'
  change ∑ f : Fin (b + 1) → E ⊕ V, homModToMat ψ f' f * symToVec u f = symToVec _ f'
  by_cases hf' : (leftPos f').card = j
  · dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_pos hf']
    let f't : TIdx E V (b + 1) j := ⟨f', hf'⟩
    have hsub : (∑ f : Fin (b + 1) → E ⊕ V, homModToMat ψ f' f *
        (if h : (leftPos f).card = i.1 then u.1 ⟨f, h⟩ else 0)) =
        ∑ f : TIdx E V (b + 1) i.1, homModToMat ψ f' f.1 * u.1 f := by
      have h1 : (∑ f : Fin (b + 1) → E ⊕ V, homModToMat ψ f' f *
          (if h : (leftPos f).card = i.1 then u.1 ⟨f, h⟩ else 0)) =
          ∑ f ∈ Finset.univ.filter (fun f : Fin (b + 1) → E ⊕ V => (leftPos f).card = i.1),
            homModToMat ψ f' f * (if h : (leftPos f).card = i.1 then u.1 ⟨f, h⟩ else 0) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun f _ hnot => ?_
        have hne : (leftPos f).card ≠ i.1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [dif_neg hne, mul_zero]
      rw [h1]
      refine Finset.sum_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun f _ => ⟨f.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.2⟩, rfl⟩)
        (fun f hf => by rw [dif_pos (Finset.mem_filter.mp hf).2])
    rw [hsub]
    have hval : ∀ f : TIdx E V (b + 1) i.1,
        homModToMat ψ f' f.1 * u.1 f =
          u.1 f * (kObjEquiv L θ b j hrg rfl (ψ i (reynoldsT L E V (b + 1) i.1 (Pi.single f (1 : L))))).1.1 f't := fun f => by
      rw [mul_comm, homModToMat_apply_eq ψ f f't i.2 hj_eq hrg]
    simp_rw [hval]
    let Φ : SymMod L E V (b + 1) i.1 →ₗ[L] L :=
      { toFun := fun v => (kObjEquiv L θ b j hrg rfl (ψ i v)).1.1 f't
        map_add' := fun v₁ v₂ => by simp only [map_add]; rfl
        map_smul' := fun c v => by simp only [map_smul, RingHom.id_apply]; rfl }
    exact LinearMap.congr_fun ((symValEquiv L E V (b + 1) i.1 L).right_inv Φ) u
  · dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_neg hf']
    refine Finset.sum_eq_zero fun f _ => ?_
    by_cases hf : (leftPos f).card = i.1
    · have hne : ((leftPos f').card : ℤ) ≠ ((leftPos f).card : ℤ) - q := by omega
      simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      rw [dif_neg hne, zero_mul]
    · rw [dif_neg hf, mul_zero]

lemma homModToMat_mulVec_symToVec_zero {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b : ℕ} {q : ℤ} (ψ : HomMod L E V θ b q)
    (i : Fin (b + 2)) (u : SymMod L E V (b + 1) i.1)
    (hrg : ¬ (-((b + 1 : ℕ) : ℤ) ≤ q - (i.1 : ℤ) ∧ q - (i.1 : ℤ) ≤ 0)) :
    Matrix.mulVecLin (homModToMat ψ) (symToVec u) = 0 := by
  funext f'
  change ∑ f : Fin (b + 1) → E ⊕ V, homModToMat ψ f' f * symToVec u f = 0
  refine Finset.sum_eq_zero fun f _ => ?_
  dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hf : (leftPos f).card = i.1
  · have hle : (leftPos f').card ≤ b + 1 := by
      have := Finset.card_le_univ (leftPos f'); rwa [Fintype.card_fin] at this
    have hne : ((leftPos f').card : ℤ) ≠ ((leftPos f).card : ℤ) - q := by omega
    simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [dif_neg hne, zero_mul]
  · rw [dif_neg hf, mul_zero]

lemma homModToMat_mem_IsHomL {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b : ℕ} {q : ℤ} (ψ : HomMod L E V θ b q) :
    IsHomL θ q (homModToMat ψ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f' f hne
    simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [dif_neg hne]
  · intro f
    let i : ℕ := (leftPos f).card
    have hi : i < b + 2 := by
      have : i ≤ Fintype.card (Fin (b + 1)) := Finset.card_le_univ _
      rw [Fintype.card_fin] at this; omega
    by_cases hrg : -((b + 1 : ℕ) : ℤ) ≤ q - (i : ℤ) ∧ q - (i : ℤ) ≤ 0
    · let j : ℕ := (-(q - (i : ℤ))).toNat
      let w : SymMod L E V (b + 1) j :=
        (kObjEquiv L θ b j hrg rfl (ψ ⟨i, hi⟩ (reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L))))).1
      have hcol : (fun f' => homModToMat ψ f' f) = symToVec w := funext fun f' => by
        by_cases hf' : (leftPos f').card = j
        · dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_pos hf']
          exact homModToMat_apply_eq ψ ⟨f, rfl⟩ ⟨f', hf'⟩ hi (by omega) hrg
        · dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_neg hf']
          simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
          rw [dif_neg (by omega)]
      intro f' s
      have := (symToVec_mem_SL w).2 f' s
      rwa [← hcol] at this
    · have hcol0 : ∀ f', homModToMat ψ f' f = 0 := fun f' => by
        have hle : (leftPos f').card ≤ b + 1 := by
          have := Finset.card_le_univ (leftPos f'); rwa [Fintype.card_fin] at this
        simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        rw [dif_neg (by omega)]
      intro f' s; simp [hcol0]
  · intro f'
    let j : ℕ := (leftPos f').card
    have hj : j ≤ b + 1 := by
      have := Finset.card_le_univ (leftPos f'); rwa [Fintype.card_fin] at this
    by_cases hrg : 0 ≤ (j : ℤ) + q ∧ (j : ℤ) + q ≤ b + 1
    · let i : ℕ := ((j : ℤ) + q).toNat
      have hi : i < b + 2 := by omega
      have hrg' : -((b + 1 : ℕ) : ℤ) ≤ q - (i : ℤ) ∧ q - (i : ℤ) ≤ 0 := by omega
      let Φ : SymMod L E V (b + 1) i →ₗ[L] L :=
        { toFun := fun v => (kObjEquiv L θ b j hrg' (by omega) (ψ ⟨i, hi⟩ v)).1.1 ⟨f', rfl⟩
          map_add' := fun v₁ v₂ => by simp only [map_add]; rfl
          map_smul' := fun c v => by simp only [map_smul, RingHom.id_apply]; rfl }
      let αv := (symValEquiv L E V (b + 1) i L).symm Φ
      let w : SymMod L E V (b + 1) i := ⟨αv.1, fun σ => funext fun g => αv.2 σ g⟩
      have hrow : (fun f => homModToMat ψ f' f) = symToVec w := funext fun f => by
        by_cases hf : (leftPos f).card = i
        · dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_pos hf]
          exact homModToMat_apply_eq ψ ⟨f, hf⟩ ⟨f', rfl⟩ hi (by omega) hrg'
        · dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_neg hf]
          simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
          rw [dif_neg (by omega)]
      intro f s
      have := (symToVec_mem_SL w).2 f s
      rwa [← hrow] at this
    · have hrow0 : ∀ f, homModToMat ψ f' f = 0 := fun f => by
        have hle : (leftPos f).card ≤ b + 1 := by
          have := Finset.card_le_univ (leftPos f); rwa [Fintype.card_fin] at this
        simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
        rw [dif_neg (by omega)]
      intro f s; simp [hrow0]
  · intro f g
    let i : ℕ := (leftPos f).card
    have hi : i < b + 2 := by
      have := Finset.card_le_univ (leftPos f); rw [Fintype.card_fin] at this; omega
    let j : ℕ := (leftPos g).card
    by_cases hj_eq : (j : ℤ) = (i : ℤ) - q
    · have hj : j ≤ b + 1 := by
        have := Finset.card_le_univ (leftPos g); rw [Fintype.card_fin] at this; omega
      have hrg : -((b + 1 : ℕ) : ℤ) ≤ q - (i : ℤ) ∧ q - (i : ℤ) ≤ 0 := by omega
      let wK : KMod L E V θ b j :=
        kObjEquiv L θ b j hrg (by omega) (ψ ⟨i, hi⟩ (reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L))))
      have hterm : ∀ v : V, homModToMat ψ (Fin.cons (.inr v) g) f = wK.1.1 (snocRight ⟨g, rfl⟩ v) := fun v => by
        have h1 := homModToMat_apply_eq ψ ⟨f, rfl⟩ ⟨Fin.cons (.inr v) g, leftPos_cons_inr v g⟩ hi hj_eq hrg
        exact h1.trans (symMod_cons_inr_eq_snocRight wK.1 ⟨g, rfl⟩ v)
      simp_rw [hterm]
      exact congrFun (congrArg Subtype.val (LinearMap.mem_ker.mp wK.2)) ⟨g, rfl⟩
    · refine Finset.sum_eq_zero fun v _ => ?_
      simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      rw [dif_neg (by rw [leftPos_cons_inr]; exact hj_eq), mul_zero]

noncomputable def matToHomMod {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b : ℕ} {q : ℤ}
    (α : Matrix (Fin (b + 1) → E ⊕ V) (Fin (b + 1) → E ⊕ V) L) (hα : IsHomL θ q α) :
    HomMod L E V θ b q := fun i =>
  if hrg : -((b + 1 : ℕ) : ℤ) ≤ q - (i.1 : ℤ) ∧ q - (i.1 : ℤ) ≤ 0 then
    let j : ℕ := (-(q - (i.1 : ℤ))).toNat
    have hj_eq : (j : ℤ) = (i.1 : ℤ) - q := by omega
    have hmem : ∀ u : SymMod L E V (b + 1) i.1,
        (∀ f', (leftPos f').card ≠ j → Matrix.mulVecLin α (symToVec u) f' = 0) ∧
        (∀ f' (s : Fin b), Matrix.mulVecLin α (symToVec u) (f' ∘ Equiv.swap s.castSucc s.succ) =
          if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -Matrix.mulVecLin α (symToVec u) f'
          else Matrix.mulVecLin α (symToVec u) f') := fun u => by
      constructor
      · intro f' hf'
        change ∑ f, α f' f * symToVec u f = 0
        refine Finset.sum_eq_zero fun f _ => ?_
        by_cases hf : (leftPos f).card = i.1
        · rw [hα.1 f' f (by omega), zero_mul]
        · rw [(symToVec_mem_SL u).1 f hf, mul_zero]
      · intro f' s
        change ∑ f, α (f' ∘ Equiv.swap s.castSucc s.succ) f * symToVec u f =
          if (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft then -(∑ f, α f' f * symToVec u f)
          else ∑ f, α f' f * symToVec u f
        by_cases hb : (f' s.castSucc).isLeft ∧ (f' s.succ).isLeft
        · rw [if_pos hb, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hα.2.1 f f' s, if_pos hb, neg_mul]
        · rw [if_neg hb]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [hα.2.1 f f' s, if_neg hb]
    have hsym_u : ∀ u : SymMod L E V (b + 1) i.1,
        ∃ w : SymMod L E V (b + 1) j, symToVec w = Matrix.mulVecLin α (symToVec u) :=
      fun u => (vec_mem_SL_iff _).mp (hmem u)
    let toSym : SymMod L E V (b + 1) i.1 →ₗ[L] SymMod L E V (b + 1) j :=
      { toFun := fun u => Classical.choose (hsym_u u)
        map_add' := fun u₁ u₂ => symToVec_injective (by
          have h12 := Classical.choose_spec (hsym_u (u₁ + u₂))
          have h1 := Classical.choose_spec (hsym_u u₁)
          have h2 := Classical.choose_spec (hsym_u u₂)
          rw [h12, map_add, map_add, map_add, h1, h2])
        map_smul' := fun c u => symToVec_injective (by
          have hcu := Classical.choose_spec (hsym_u (c • u))
          have hu := Classical.choose_spec (hsym_u u)
          rw [RingHom.id_apply, hcu, map_smul, map_smul, map_smul, hu]) }
    (kObjEquiv L θ b j hrg rfl).symm.toLinearMap.comp
      (show SymMod L E V (b + 1) i.1 →ₗ[L] KMod L E V θ b j from
        { toFun := fun u => ⟨toSym u, by
            rw [LinearMap.mem_ker]; apply Subtype.ext; funext g
            change ∑ v : V, θ v * (toSym u).1 (snocRight g v) = 0
            have hterm : ∀ v : V, (toSym u).1 (snocRight g v) =
                Matrix.mulVecLin α (symToVec u) (Fin.cons (.inr v) g.1) := fun v => by
              rw [← symMod_cons_inr_eq_snocRight (toSym u) g v]
              have hspec := congrFun (Classical.choose_spec (hsym_u u)) (Fin.cons (.inr v) g.1)
              dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk] at hspec
              rw [dif_pos ((leftPos_cons_inr v g.1).trans g.2)] at hspec
              exact hspec
            simp_rw [hterm]
            change ∑ v : V, θ v * (∑ f, α (Fin.cons (.inr v) g.1) f * symToVec u f) = 0
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun f _ => ?_
            have hpull : (∑ v : V, θ v * (α (Fin.cons (.inr v) g.1) f * symToVec u f)) =
                (∑ v : V, θ v * α (Fin.cons (.inr v) g.1) f) * symToVec u f := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => by ring
            rw [hpull, hα.2.2.2 f g.1, zero_mul]⟩
          map_add' := fun u₁ u₂ => Subtype.ext (map_add toSym u₁ u₂)
          map_smul' := fun c u => Subtype.ext (by simp [map_smul]) })
  else 0

lemma symToVec_matToHomMod {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b : ℕ} {q : ℤ}
    (α : Matrix (Fin (b + 1) → E ⊕ V) (Fin (b + 1) → E ⊕ V) L) (hα : IsHomL θ q α)
    (i : Fin (b + 2)) (u : SymMod L E V (b + 1) i.1)
    (hrg : -((b + 1 : ℕ) : ℤ) ≤ q - (i.1 : ℤ) ∧ q - (i.1 : ℤ) ≤ 0) :
    symToVec (kObjEquiv L θ b (-(q - (i.1 : ℤ))).toNat hrg rfl (matToHomMod α hα i u)).1 =
      Matrix.mulVecLin α (symToVec u) := by
  dsimp only [matToHomMod]
  rw [dif_pos hrg]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  exact Classical.choose_spec (p := fun w => symToVec w = Matrix.mulVecLin α (symToVec u)) _

lemma matToHomMod_homModToMat {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b : ℕ} {q : ℤ} (ψ : HomMod L E V θ b q) :
    matToHomMod (homModToMat ψ) (homModToMat_mem_IsHomL ψ) = ψ := by
  funext i; apply LinearMap.ext; intro u
  by_cases hrg : -((b + 1 : ℕ) : ℤ) ≤ q - (i.1 : ℤ) ∧ q - (i.1 : ℤ) ≤ 0
  · apply (kObjEquiv L θ b (-(q - (i.1 : ℤ))).toNat hrg rfl).injective
    apply Subtype.ext; apply symToVec_injective
    rw [symToVec_matToHomMod, homModToMat_mulVec_symToVec ψ i u hrg]
  · exact (kObj_subsingleton_of_not L θ b hrg).elim _ _

lemma homModToMat_matToHomMod {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b : ℕ} {q : ℤ}
    (α : Matrix (Fin (b + 1) → E ⊕ V) (Fin (b + 1) → E ⊕ V) L) (hα : IsHomL θ q α) :
    homModToMat (matToHomMod α hα) = α := by
  ext f' f
  by_cases h : ((leftPos f').card : ℤ) = ((leftPos f).card : ℤ) - q
  · let i : ℕ := (leftPos f).card
    have hi : i < b + 2 := by
      have := Finset.card_le_univ (leftPos f); rw [Fintype.card_fin] at this; omega
    let j : ℕ := (leftPos f').card
    have hj : j ≤ b + 1 := by
      have := Finset.card_le_univ (leftPos f'); rwa [Fintype.card_fin] at this
    have hrg : -((b + 1 : ℕ) : ℤ) ≤ q - (i : ℤ) ∧ q - (i : ℤ) ≤ 0 := by omega
    have h1 := homModToMat_apply_eq (matToHomMod α hα) ⟨f, rfl⟩ ⟨f', rfl⟩ hi h hrg
    rw [h1]
    have hmul : (kObjEquiv L θ b j hrg (by omega)
        (matToHomMod α hα ⟨i, hi⟩ (reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L))))).1.1 ⟨f', rfl⟩ =
        Matrix.mulVecLin α (symToVec (reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L)))) f' := by
      have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
          (h1 : (-(q - (i : ℤ))).toNat = k₁) (h2 : (-(q - (i : ℤ))).toNat = k₂)
          (g₁ : TIdx E V (b + 1) k₁) (g₂ : TIdx E V (b + 1) k₂) (hg : g₁.1 = g₂.1)
          (x : KObj L E V θ b (q - (i : ℤ))),
          (kObjEquiv L θ b k₁ hrg h1 x).1.1 g₁ = (kObjEquiv L θ b k₂ hrg h2 x).1.1 g₂ := by
        intro k₁ k₂ hk; subst hk; intro _ _ g₁ g₂ hg x
        have : g₁ = g₂ := Subtype.ext hg; subst this; rfl
      rw [hgen j (-(q - (i : ℤ))).toNat (by omega) (by omega) rfl ⟨f', rfl⟩ ⟨f', by omega⟩ rfl]
      have hspec := congrFun (symToVec_matToHomMod α hα ⟨i, hi⟩ (reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L))) hrg) f'
      dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk] at hspec
      rw [dif_pos (by omega)] at hspec
      exact hspec
    rw [hmul]
    -- Now `∑ g, α f' g * symToVec (reynoldsT (Pi.single ⟨f, rfl⟩ 1)) g = α f' f` by `symValEquiv.left_inv`!
    let rVec : (Fin (b + 1) → E ⊕ V) → L := fun g => if (leftPos g).card = i then α f' g else 0
    have hr_mem : (∀ g, (leftPos g).card ≠ i → rVec g = 0) ∧
        (∀ g (s : Fin b), rVec (g ∘ Equiv.swap s.castSucc s.succ) =
          if (g s.castSucc).isLeft ∧ (g s.succ).isLeft then -rVec g else rVec g) := by
      refine ⟨fun g hg => if_neg hg, fun g s => ?_⟩
      let σ : Equiv.Perm (Fin (b + 1)) := Equiv.swap s.castSucc s.succ
      have hcard : (leftPos (g ∘ σ)).card = (leftPos g).card := by
        refine Finset.card_bij (fun t _ => σ t)
          (fun t ht => by simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at ht ⊢; exact ht)
          (fun _ _ _ _ h => σ.injective h)
          (fun t ht => ⟨σ t, by simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, Equiv.swap_apply_self, σ] at ht ⊢; exact ht, by simp [σ]⟩)
      dsimp only [rVec]
      by_cases hg : (leftPos g).card = i
      · rw [if_pos (hcard.trans hg), if_pos hg]; exact hα.2.2.1 f' g s
      · rw [if_neg (fun h' => hg (hcard.symm.trans h')), if_neg hg]; split_ifs <;> simp
    obtain ⟨w, hw⟩ := (vec_mem_SL_iff rVec).mp hr_mem
    have hwf : w.1 ⟨f, rfl⟩ = α f' f := by
      have := congrFun hw f
      dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk, rVec] at this
      rwa [dif_pos rfl, if_pos rfl] at this
    have hsum : Matrix.mulVecLin α (symToVec (reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L)))) f' =
        ∑ g : TIdx E V (b + 1) i, (reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L))).1 g • w.1 g := by
      change ∑ g : Fin (b + 1) → E ⊕ V, α f' g * symToVec (reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L))) g = _
      have h1 : (∑ g : Fin (b + 1) → E ⊕ V, α f' g * symToVec (reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L))) g) =
          ∑ g ∈ Finset.univ.filter (fun g : Fin (b + 1) → E ⊕ V => (leftPos g).card = i),
            α f' g * symToVec (reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L))) g := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun g _ hnot => ?_
        have hne : (leftPos g).card ≠ i := fun h' => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
        dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_neg hne, mul_zero]
      rw [h1]
      refine Finset.sum_bij (fun g hg => ⟨g, (Finset.mem_filter.mp hg).2⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h' => congrArg Subtype.val h')
        (fun g _ => ⟨g.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩, rfl⟩)
        (fun g hg => ?_)
      have hg' : (leftPos g).card = i := (Finset.mem_filter.mp hg).2
      have hwg : w.1 ⟨g, hg'⟩ = α f' g := by
        have := congrFun hw g
        dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk, rVec] at this
        rwa [dif_pos hg', if_pos hg'] at this
      dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_pos hg', hwg, smul_eq_mul, mul_comm]
    rw [hsum, ← hwf]
    let wVal : SymValMod L E V (b + 1) i L := ⟨w.1, fun σ g => by simpa [permT, smul_eq_mul] using congrFun (w.2 σ) g⟩
    exact congrFun (congrArg Subtype.val ((symValEquiv L E V (b + 1) i L).left_inv wVal)) ⟨f, rfl⟩
  · simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
    rw [dif_neg h, hα.1 f' f h]

lemma dH_homModToMat {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0)
    {b : ℕ} (q : ℤ) (ψ : HomMod L E V θ b q) :
    Mmat (b := b) φ * homModToMat ψ - (-1 : L) ^ q.natAbs • (homModToMat ψ * Mmat (b := b) φ) =
      homModToMat (HomModDiff L φ θ hθφ b q ψ) := by
  ext f' f
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ← intSignL_eq_neg_one_pow_natAbs]
  let i : ℕ := (leftPos f).card
  let j : ℕ := (leftPos f').card
  have hi : i < b + 2 := by
    have := Finset.card_le_univ (leftPos f); rw [Fintype.card_fin] at this; omega
  have hj : j ≤ b + 1 := by
    have := Finset.card_le_univ (leftPos f'); rwa [Fintype.card_fin] at this
  let u_f : SymMod L E V (b + 1) i := reynoldsT L E V (b + 1) i (Pi.single ⟨f, rfl⟩ (1 : L))
  -- Compute `(Mmat (b := b) φ * homModToMat ψ) f' f`:
  have hT1 : (Mmat (b := b) φ * homModToMat ψ) f' f =
      if h : (j : ℤ) = (i : ℤ) - (q + 1) then
        (kObjEquiv L θ b j (p := (q - (i : ℤ)) + 1) (by omega) (by omega)
          (KDiff L φ θ hθφ b (q - (i : ℤ)) (ψ ⟨i, hi⟩ u_f))).1.1 ⟨f', rfl⟩
      else 0 := by
    change Matrix.mulVecLin (Mmat (b := b) φ) (fun h => homModToMat ψ h f) f' = _
    by_cases hrg : -((b + 1 : ℕ) : ℤ) ≤ q - (i : ℤ) ∧ q - (i : ℤ) ≤ 0
    · let j₀ : ℕ := (-(q - (i : ℤ))).toNat
      have hcol : (fun h => homModToMat ψ h f) = symToVec (kObjEquiv L θ b j₀ hrg rfl (ψ ⟨i, hi⟩ u_f)).1 := by
        funext h
        by_cases hh : (leftPos h).card = j₀
        · dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_pos hh]
          exact homModToMat_apply_eq ψ ⟨f, rfl⟩ ⟨h, hh⟩ hi (by omega) hrg
        · dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_neg hh]
          simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]; rw [dif_neg (by omega)]
      rw [hcol]
      by_cases hj0 : j₀ = 0
      · have h0 : Matrix.mulVecLin (Mmat (b := b) φ) (symToVec (kObjEquiv L θ b j₀ hrg rfl (ψ ⟨i, hi⟩ u_f)).1) f' = 0 := by
          change ∑ h, Mmat (b := b) φ f' h * symToVec _ h = 0
          refine Finset.sum_eq_zero fun h _ => ?_
          by_cases hh : (leftPos h).card = 0
          · have hM0 : Mmat (b := b) φ f' h = 0 := by
              dsimp only [Mmat]; refine Finset.sum_eq_zero fun t _ => ?_
              cases f' t <;> cases hht : h t <;> try rfl
              rename_i e
              have hpos : 0 < (leftPos h).card := Finset.card_pos.mpr ⟨t, by simp [leftPos, hht]⟩
              omega
            rw [hM0, zero_mul]
          · dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_neg (by omega), mul_zero]
        rw [h0]; split_ifs with h
        · omega
        · rfl
      · let j₁ : ℕ := j₀ - 1
        have hj1_eq : j₀ = j₁ + 1 := by omega
        have hcast : symToVec (kObjEquiv L θ b j₀ hrg rfl (ψ ⟨i, hi⟩ u_f)).1 =
            symToVec (kObjEquiv L θ b (j₁ + 1) hrg hj1_eq (ψ ⟨i, hi⟩ u_f)).1 := by
          have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : (-(q - (i : ℤ))).toNat = k₁) (h2 : (-(q - (i : ℤ))).toNat = k₂),
              symToVec (kObjEquiv L θ b k₁ hrg h1 (ψ ⟨i, hi⟩ u_f)).1 =
              symToVec (kObjEquiv L θ b k₂ hrg h2 (ψ ⟨i, hi⟩ u_f)).1 := by
            intro k₁ k₂ hk; subst hk; intro _ _; rfl
          exact hgen j₀ (j₁ + 1) hj1_eq rfl hj1_eq
        rw [hcast, Mmat_mulVec_symToVec]
        dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h : (j : ℤ) = (i : ℤ) - (q + 1)
        · have hj1 : j = j₁ := by omega
          rw [dif_pos h, dif_pos hj1]
          have hkd := KDiff_kObjEquiv L φ θ hθφ b j₁ (p := q - (i : ℤ)) (by omega) (by omega) (ψ ⟨i, hi⟩ u_f)
          have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
              (h1 : (-((q - (i : ℤ)) + 1)).toNat = k₁) (h2 : (-((q - (i : ℤ)) + 1)).toNat = k₂)
              (g₁ : TIdx E V (b + 1) k₁) (g₂ : TIdx E V (b + 1) k₂) (hg : g₁.1 = g₂.1)
              (x : KObj L E V θ b ((q - (i : ℤ)) + 1)),
              (kObjEquiv L θ b k₁ (by omega) h1 x).1.1 g₁ = (kObjEquiv L θ b k₂ (by omega) h2 x).1.1 g₂ := by
            intro k₁ k₂ hk; subst hk; intro _ _ g₁ g₂ hg x
            have : g₁ = g₂ := Subtype.ext hg; subst this; rfl
          rw [hgen j j₁ hj1 (by omega) (by omega) ⟨f', rfl⟩ ⟨f', hj1⟩ rfl, hkd]; rfl
        · rw [dif_neg h, dif_neg (by omega)]
    · have hcol0 : (fun h => homModToMat ψ h f) = 0 := funext fun h => by
        have hle : (leftPos h).card ≤ b + 1 := by
          have := Finset.card_le_univ (leftPos h); rwa [Fintype.card_fin] at this
        simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]; rw [dif_neg (by omega)]; rfl
      rw [hcol0, map_zero, Pi.zero_apply]
      split_ifs with h
      · symm
        have hsub : Subsingleton (KObj L E V θ b (q - (i : ℤ))) := kObj_subsingleton_of_not L θ b hrg
        rw [hsub.elim (ψ ⟨i, hi⟩ u_f) 0, map_zero, map_zero]; rfl
      · rfl
  -- Compute `(homModToMat ψ * Mmat (b := b) φ) f' f`:
  have hT2 : (homModToMat ψ * Mmat (b := b) φ) f' f =
      if h : (j : ℤ) = (i : ℤ) - (q + 1) then
        if hi0 : 0 < i then
          (kObjEquiv L θ b j (p := q - ((i - 1 : ℕ) : ℤ)) (by omega) (by omega)
            (ψ ⟨i - 1, by omega⟩ (diffSym L φ (b + 1) (i - 1) (castSymMod L (by omega : i = (i - 1) + 1) u_f)))).1.1 ⟨f', rfl⟩
        else 0
      else 0 := by
    have hmul_tr : (homModToMat ψ * Mmat (b := b) φ) f' f =
        Matrix.mulVecLin (Mmat (b := b) φ).transpose (fun h => homModToMat ψ f' h) f := by
      change ∑ h, homModToMat ψ f' h * Mmat (b := b) φ h f = ∑ h, Mmat (b := b) φ h f * homModToMat ψ f' h
      exact Finset.sum_congr rfl fun h _ => mul_comm _ _
    rw [hmul_tr]
    by_cases hrg : 0 ≤ (j : ℤ) + q ∧ (j : ℤ) + q ≤ b + 1
    · let i₀ : ℕ := ((j : ℤ) + q).toNat
      have hi0 : i₀ < b + 2 := by omega
      have hrg' : -((b + 1 : ℕ) : ℤ) ≤ q - (i₀ : ℤ) ∧ q - (i₀ : ℤ) ≤ 0 := by omega
      let Φ : SymMod L E V (b + 1) i₀ →ₗ[L] L :=
        { toFun := fun v => (kObjEquiv L θ b j hrg' (by omega) (ψ ⟨i₀, hi0⟩ v)).1.1 ⟨f', rfl⟩
          map_add' := fun v₁ v₂ => by simp only [map_add]; rfl
          map_smul' := fun c v => by simp only [map_smul, RingHom.id_apply]; rfl }
      let αv := (symValEquiv L E V (b + 1) i₀ L).symm Φ
      let rSym : SymMod L E V (b + 1) i₀ := ⟨αv.1, fun σ => funext fun g => αv.2 σ g⟩
      have hrow : (fun h => homModToMat ψ f' h) = symToVec rSym := funext fun h => by
        by_cases hh : (leftPos h).card = i₀
        · dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_pos hh]
          exact homModToMat_apply_eq ψ ⟨h, hh⟩ ⟨f', rfl⟩ hi0 (by omega) hrg'
        · dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]; rw [dif_neg hh]
          simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]; rw [dif_neg (by omega)]
      rw [hrow, Mmat_transpose_mulVec_symToVec]
      dsimp only [symToVec, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases h : (j : ℤ) = (i : ℤ) - (q + 1)
      · have hi_succ : i = i₀ + 1 := by omega
        have hi_pos : 0 < i := by omega
        rw [dif_pos hi_succ, dif_pos h, dif_pos hi_pos]
        have hcomp := symValEquiv_symm_comp_diffSym L φ (b + 1) i₀ Φ ⟨f, hi_succ⟩
        have hdiff_eq : (diffSymDual L φ (b + 1) i₀ rSym).1 ⟨f, hi_succ⟩ =
            ((symValEquiv L E V (b + 1) (i₀ + 1) L).symm (Φ.comp (diffSym L φ (b + 1) i₀))).1 ⟨f, hi_succ⟩ := by
          rw [hcomp]; rfl
        rw [hdiff_eq]
        change (kObjEquiv L θ b j hrg' (by omega)
          (ψ ⟨i₀, hi0⟩ (diffSym L φ (b + 1) i₀ (reynoldsT L E V (b + 1) (i₀ + 1) (Pi.single ⟨f, hi_succ⟩ (1 : L)))))).1.1 ⟨f', rfl⟩ = _
        have hgen : ∀ (k₁ k₂ k₃ : ℕ) (hk1 : k₁ = k₃) (hk2 : k₂ = k₃ + 1)
            (f₁ : TIdx E V (b + 1) (k₁ + 1)) (f₂ : TIdx E V (b + 1) k₂) (hf : f₁.1 = f₂.1)
            (h1 : k₁ < b + 2) (h3 : k₃ < b + 2)
            (hrg1 : -((b + 1 : ℕ) : ℤ) ≤ q - (k₁ : ℤ) ∧ q - (k₁ : ℤ) ≤ 0)
            (hrg3 : -((b + 1 : ℕ) : ℤ) ≤ q - (k₃ : ℤ) ∧ q - (k₃ : ℤ) ≤ 0)
            (heq1 : (-(q - (k₁ : ℤ))).toNat = j) (heq3 : (-(q - (k₃ : ℤ))).toNat = j),
            (kObjEquiv L θ b j hrg1 heq1
              (ψ ⟨k₁, h1⟩ (diffSym L φ (b + 1) k₁ (reynoldsT L E V (b + 1) (k₁ + 1) (Pi.single f₁ (1 : L)))))).1.1 ⟨f', rfl⟩ =
            (kObjEquiv L θ b j hrg3 heq3
              (ψ ⟨k₃, h3⟩ (diffSym L φ (b + 1) k₃ (castSymMod L hk2 (reynoldsT L E V (b + 1) k₂ (Pi.single f₂ (1 : L))))))).1.1 ⟨f', rfl⟩ := by
          intro k₁ k₂ k₃ hk1 hk2
          subst hk1; subst hk2
          intro f₁ f₂ hf _ _ _ _ _ _
          have hfeq : f₁ = f₂ := Subtype.ext hf; subst hfeq
          rfl
        exact hgen i₀ i (i - 1) (by omega) (by omega) ⟨f, hi_succ⟩ ⟨f, rfl⟩ rfl hi0 (by omega) hrg' (by omega) (by omega) (by omega)
      · rw [dif_neg (by omega), dif_neg h]
    · have hrow0 : (fun h => homModToMat ψ f' h) = 0 := funext fun h => by
        have hle : (leftPos h).card ≤ b + 1 := by
          have := Finset.card_le_univ (leftPos h); rwa [Fintype.card_fin] at this
        simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]; rw [dif_neg (by omega)]; rfl
      rw [hrow0, map_zero, Pi.zero_apply]
      split_ifs with h hi0
      · omega
      · rfl
      · rfl
  -- Combine `hT1` and `hT2` and compare with `homModToMat (HomModDiff ...) f' f`:
  rw [hT1, hT2]
  by_cases h : (j : ℤ) = (i : ℤ) - (q + 1)
  · rw [dif_pos h, dif_pos h]
    have hrg : -((b + 1 : ℕ) : ℤ) ≤ (q + 1) - (i : ℤ) ∧ (q + 1) - (i : ℤ) ≤ 0 := by omega
    rw [homModToMat_apply_eq (HomModDiff L φ θ hθφ b q ψ) ⟨f, rfl⟩ ⟨f', rfl⟩ hi h hrg]
    change _ - _ = (kObjEquiv L θ b j hrg (by omega)
      (castKObj L (by omega : (q - (i : ℤ)) + 1 = (q + 1) - (i : ℤ)) (KDiff L φ θ hθφ b (q - (i : ℤ)) (ψ ⟨i, hi⟩ u_f)) -
       intSignL L q • (if hi0 : 0 < i then
         (castKObj L (by omega : q - ((i - 1 : ℕ) : ℤ) = (q + 1) - (i : ℤ))).toLinearMap.comp
           ((ψ ⟨i - 1, by omega⟩).comp
             ((diffSym L φ (b + 1) (i - 1)).comp (castSymMod L (by omega : i = (i - 1) + 1)).toLinearMap))
       else 0) u_f)).1.1 ⟨f', rfl⟩
    rw [map_sub, map_smul, kObjEquiv_castKObj L θ b j (by omega) (by omega) hrg (by omega) (by omega)]
    change _ - intSignL L q * _ = _ - intSignL L q * _
    congr 2
    by_cases hi0 : 0 < i
    · rw [dif_pos hi0, dif_pos hi0]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [kObjEquiv_castKObj L θ b j (by omega) (by omega) hrg (by omega) (by omega)]
    · rw [dif_neg hi0, dif_neg hi0, LinearMap.zero_apply, map_zero]; rfl
  · rw [dif_neg h, dif_neg h, mul_zero, sub_zero]
    simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]; rw [dif_neg h]

end HomMatBridge


section PhiSSplitLeaf

def restrictToTIdx {L E V : Type} [CommRing L] {b i : ℕ} :
    ((Fin (b + 1) → E ⊕ V) → L) →ₗ[L] TMod L E V (b + 1) i where
  toFun u f := u f.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma reynoldsT_restrict_symToVec {L E V : Type} [CommRing L] [Algebra ℂ L]
    {b i : ℕ} (u : SymMod L E V (b + 1) i) :
    reynoldsT L E V (b + 1) i (restrictToTIdx (symToVec u)) = u := by
  have h : restrictToTIdx (symToVec u) = u.1 := by
    funext f; dsimp [restrictToTIdx, symToVec]; rw [dif_pos f.2]
  rw [h, reynoldsT_incl]

lemma permT_mapRing_hom {L₁ L₂ : Type*} [CommRing L₁] [CommRing L₂] (σ : L₁ →+* L₂)
    {E V : Type} {r i : ℕ} (τ : Equiv.Perm (Fin r)) (u : TMod L₁ E V r i) (f : TIdx E V r i) :
    permT L₂ τ (fun g => σ (u g)) f = σ (permT L₁ τ u f) := by
  dsimp [permT]; rw [map_mul]; congr 1
  rcases Int.units_eq_one_or (koszulSignSet τ⁻¹ (leftPos f.1) f.2) with h | h
  · rw [h, unitSign_one, unitSign_one, map_one]
  · rw [h, unitSign_neg_one, unitSign_neg_one, map_neg, map_one]

lemma reynoldsT_mapAlg {L₁ L₂ : Type*} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
    (σ : L₁ →ₐ[ℂ] L₂) {E V : Type} {r i : ℕ} (u : TMod L₁ E V r i) (f : TIdx E V r i) :
    (reynoldsT L₂ E V r i (fun g => σ (u g))).1 f = σ ((reynoldsT L₁ E V r i u).1 f) := by
  change (algebraMap ℂ L₂ ((Nat.factorial r : ℂ)⁻¹) • ∑ τ : Equiv.Perm (Fin r), permT L₂ τ (fun g => σ (u g))) f =
    σ ((algebraMap ℂ L₁ ((Nat.factorial r : ℂ)⁻¹) • ∑ τ : Equiv.Perm (Fin r), permT L₁ τ u) f)
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_mul, map_sum, AlgHom.commutes]
  congr 1; refine Finset.sum_congr rfl fun τ _ => permT_mapRing_hom σ.toRingHom τ u f

lemma Bcoeff_mapRing {L₁ L₂ : Type*} [CommRing L₁] [CommRing L₂] (σ : L₁ →+* L₂)
    {E V : Type} [DecidableEq E] [DecidableEq V] (θ : V → L₁) (x y z : E ⊕ V) :
    σ (Bcoeff L₁ θ x y z) = Bcoeff L₂ (fun v => σ (θ v)) x y z := by
  cases x <;> cases y <;> cases z <;> simp only [Bcoeff]
  all_goals first | exact map_zero σ | (split_ifs <;> simp)

lemma pairT_mapRing {L₁ L₂ : Type*} [CommRing L₁] [CommRing L₂] (σ : L₁ →+* L₂)
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L₁) (r j i : ℕ) (u : TMod L₁ E V r j) (v : TMod L₁ E V r i)
    (h : TIdx E V r (i + j)) :
    σ (pairT L₁ θ r j i u v h) = pairT L₂ (fun w => σ (θ w)) r j i (fun f => σ (u f)) (fun g => σ (v g)) h := by
  dsimp only [pairT]
  rw [map_sum]; refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun g _ => ?_
  simp only [map_mul, map_prod, interleaveSign, map_pow, map_neg, map_one, Bcoeff_mapRing]

lemma kObjEquiv_castHomMod_val {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b j : ℕ} {q₁ q₂ : ℤ} (hq : q₁ = q₂) (i : Fin (b + 2))
    (hrg₁ : -((b + 1 : ℕ) : ℤ) ≤ q₁ - (i.1 : ℤ) ∧ q₁ - (i.1 : ℤ) ≤ 0)
    (hrg₂ : -((b + 1 : ℕ) : ℤ) ≤ q₂ - (i.1 : ℤ) ∧ q₂ - (i.1 : ℤ) ≤ 0)
    (hk₁ : (-(q₁ - (i.1 : ℤ))).toNat = j) (hk₂ : (-(q₂ - (i.1 : ℤ))).toNat = j)
    (ψ : HomMod L E V θ b q₁) (u : SymMod L E V (b + 1) i.1) :
    kObjEquiv L θ b j hrg₂ hk₂ (castHomMod L hq ψ i u) = kObjEquiv L θ b j hrg₁ hk₁ (ψ i u) := by
  subst hq; rfl

lemma homModToMat_castHomMod {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b : ℕ} {q₁ q₂ : ℤ} (hq : q₁ = q₂) (ψ : HomMod L E V θ b q₁) :
    homModToMat (castHomMod L hq ψ) = homModToMat ψ := by
  subst hq; rfl

noncomputable def phiS_mat {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (b : ℕ) (q : ℤ) :
    ((Fin (b + 1) → E ⊕ V) → L) →ₗ[L] Matrix (Fin (b + 1) → E ⊕ V) (Fin (b + 1) → E ⊕ V) L :=
  if h : -((b + 1 : ℕ) : ℤ) ≤ q ∧ q ≤ 0 then
    homModToMat.comp
      ((castHomMod L (by omega : -((-q).toNat : ℤ) = q)).toLinearMap.comp
        ((phiS_Mod L θ b (-q).toNat (by omega)).comp
          ((reynoldsT L E V (b + 1) (-q).toNat).comp restrictToTIdx)))
  else 0

lemma phiS_mat_symToVec {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (b j : ℕ) (hj : j ≤ b + 1) (q : ℤ) (hq : -(j : ℤ) = q)
    (u : SymMod L E V (b + 1) j) :
    phiS_mat θ b q (symToVec u) = homModToMat (castHomMod L hq (phiS_Mod L θ b j hj u)) := by
  have hrg : -((b + 1 : ℕ) : ℤ) ≤ q ∧ q ≤ 0 := by omega
  dsimp only [phiS_mat]; rw [dif_pos hrg]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [homModToMat_castHomMod, homModToMat_castHomMod]
  have hgen : ∀ (j₁ j₂ : ℕ) (hj12 : j₁ = j₂) (h1 : j₁ ≤ b + 1) (h2 : j₂ ≤ b + 1)
      (w : SymMod L E V (b + 1) j₂),
      homModToMat (phiS_Mod L θ b j₁ h1 (reynoldsT L E V (b + 1) j₁ (restrictToTIdx (symToVec w)))) =
      homModToMat (phiS_Mod L θ b j₂ h2 w) := by
    intro j₁ j₂ hj12; subst hj12; intro _ _ w
    rw [reynoldsT_restrict_symToVec]
  exact hgen (-q).toNat j (by omega) (by omega) hj u

lemma phiS_mat_apply_entry {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (b : ℕ) (q : ℤ) (u : (Fin (b + 1) → E ⊕ V) → L) (f' g : Fin (b + 1) → E ⊕ V) :
    phiS_mat θ b q u f' g =
      if h : -((b + 1 : ℕ) : ℤ) ≤ q ∧ q ≤ 0 ∧ ((leftPos f').card : ℤ) = ((leftPos g).card : ℤ) - q then
        let j : ℕ := (-q).toNat
        let i : ℕ := (leftPos g).card
        pairT L θ (b + 1) j i
          (reynoldsT L E V (b + 1) j (restrictToTIdx u)).1
          (reynoldsT L E V (b + 1) i (Pi.single ⟨g, rfl⟩ (1 : L))).1
          ⟨f', by omega⟩
      else 0 := by
  by_cases hrg : -((b + 1 : ℕ) : ℤ) ≤ q ∧ q ≤ 0
  · dsimp only [phiS_mat]; rw [dif_pos hrg]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [homModToMat_castHomMod]
    by_cases hdeg : ((leftPos f').card : ℤ) = ((leftPos g).card : ℤ) - q
    · rw [dif_pos ⟨hrg.1, hrg.2, hdeg⟩]
      let j : ℕ := (-q).toNat
      let i : ℕ := (leftPos g).card
      have hi : i < b + 2 := by
        have := Finset.card_le_univ (leftPos g); rw [Fintype.card_fin] at this; omega
      have hcard' : (leftPos f').card = i + j := by omega
      have hij : i + j ≤ b + 1 := by
        have := Finset.card_le_univ (leftPos f'); rw [Fintype.card_fin] at this; omega
      have hrgK : -((b + 1 : ℕ) : ℤ) ≤ -(j : ℤ) - (i : ℤ) ∧ -(j : ℤ) - (i : ℤ) ≤ 0 := by omega
      rw [homModToMat_apply_eq _ ⟨g, rfl⟩ ⟨f', hcard'⟩ hi (by omega) hrgK]
      simp only [phiS_Mod, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_pos (by omega : (leftPos g).card + (-q).toNat ≤ b + 1)]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
      rw [kObjEquiv_symm_comp L θ b (i + j) (i + j) hrgK (by omega) (by omega)]
      rfl
    · rw [dif_neg (fun h => hdeg h.2.2)]
      simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      rw [dif_neg (by omega)]
  · dsimp only [phiS_mat]; rw [dif_neg hrg, dif_neg (fun h => hrg ⟨h.1, h.2.1⟩)]; rfl

lemma phiS_mat_single_map {L₁ L₂ E V : Type} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (σ : L₁ →ₐ[ℂ] L₂) (θ : V → L₁) (b : ℕ) (q : ℤ) (f : Fin (b + 1) → E ⊕ V) :
    (phiS_mat θ b q (Pi.single f (1 : L₁))).map σ =
      phiS_mat (fun v => σ (θ v)) b q (Pi.single f (1 : L₂)) := by
  refine Matrix.ext fun f' g => ?_
  rw [Matrix.map_apply, phiS_mat_apply_entry, phiS_mat_apply_entry]
  split_ifs with h
  · dsimp only
    change σ.toRingHom (pairT L₁ θ (b + 1) _ _ _ _ _) = _
    rw [pairT_mapRing σ.toRingHom]
    congr 1
    · funext h₁; change σ _ = _; rw [← reynoldsT_mapAlg σ]
      refine congrFun (congrArg Subtype.val (congrArg (reynoldsT L₂ E V (b + 1) (-q).toNat) ?_)) h₁
      funext x; dsimp [restrictToTIdx]
      by_cases hx : x.1 = f
      · subst hx; simp
      · simp [Pi.single_eq_of_ne hx]
    · funext h₁; change σ _ = _; rw [← reynoldsT_mapAlg σ]
      refine congrFun (congrArg Subtype.val (congrArg (reynoldsT L₂ E V (b + 1) (leftPos g).card) ?_)) h₁
      funext x
      by_cases hx : x = ⟨g, rfl⟩
      · subst hx; simp
      · simp [Pi.single_eq_of_ne hx]
  · exact map_zero σ

lemma phiS_mat_sum_single {L₁ L₂ E V : Type} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (σ : L₁ →ₐ[ℂ] L₂) (θ : V → L₁) (b : ℕ) (q : ℤ) (u : (Fin (b + 1) → E ⊕ V) → L₂) :
    (∑ f, u f • (phiS_mat θ b q (Pi.single f (1 : L₁))).map σ) = phiS_mat (fun v => σ (θ v)) b q u := by
  have hu : u = ∑ f, u f • Pi.single f (1 : L₂) := by
    funext g; rw [Finset.sum_apply, Finset.sum_eq_single g]
    · simp
    · intro f _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ g) h
  conv_rhs => rw [hu, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, phiS_mat_single_map]

lemma isHomogeneous_reynoldsT_zero {m : ℕ} {E V : Type} {r i : ℕ}
    (u : TMod (MvPolynomial (Fin (m + 1)) ℂ) E V r i)
    (hu : ∀ f, (u f).IsHomogeneous 0) (g : TIdx E V r i) :
    ((reynoldsT (MvPolynomial (Fin (m + 1)) ℂ) E V r i u).1 g).IsHomogeneous 0 := by
  have hval : (reynoldsT (MvPolynomial (Fin (m + 1)) ℂ) E V r i u).1 g =
      MvPolynomial.C ((Nat.factorial r : ℂ)⁻¹) *
        ∑ τ : Equiv.Perm (Fin r), permT (MvPolynomial (Fin (m + 1)) ℂ) τ u g := by
    simp only [reynoldsT, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, MvPolynomial.algebraMap_eq]
  rw [hval, show (0 : ℕ) = 0 + 0 from rfl]
  refine (MvPolynomial.isHomogeneous_C _ _).mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _ => ?_)
  dsimp only [permT, LinearMap.coe_mk, AddHom.coe_mk]
  rcases Int.units_eq_one_or (koszulSignSet τ⁻¹ (leftPos g.1) g.2) with h | h
  · rw [h, unitSign_one, one_mul]; exact hu _
  · rw [h, unitSign_neg_one, neg_one_mul]; exact (hu _).neg

lemma isHomogeneous_Bcoeff_cStd (a m : ℕ) (x y z : EIdx a m ⊕ VIdx a m) :
    (Bcoeff (MvPolynomial (Fin (m + 1)) ℂ) (cStd a m) x y z).IsHomogeneous a := by
  have hc : ∀ v : VIdx a m, (cStd a m v).IsHomogeneous a :=
    fun v => isHomogeneous_iff_mem_Homog.mpr (cStd_mem_Homog a m v)
  cases x <;> cases y <;> cases z <;> simp only [Bcoeff]
  all_goals try exact MvPolynomial.isHomogeneous_zero _ _ _
  all_goals try (split_ifs <;> first | exact hc _ | exact (hc _).neg | exact MvPolynomial.isHomogeneous_zero _ _ _)
  rename_i v₁ v₂ v₃
  have hA : (if v₃ = v₂ then cStd a m v₁ else 0).IsHomogeneous a := by
    split_ifs; exact hc _; exact MvPolynomial.isHomogeneous_zero _ _ _
  have hB : (if v₃ = v₁ then cStd a m v₂ else 0).IsHomogeneous a := by
    split_ifs; exact hc _; exact MvPolynomial.isHomogeneous_zero _ _ _
  exact hB.sub hA

lemma phiS_mat_cStd_isHomogeneous (a b : ℕ) (p : ℤ)
    (f f' g : Fin (b + 1) → EIdx a (b + 2) ⊕ VIdx a (b + 2)) :
    (phiS_mat (cStd a (b + 2)) b p (Pi.single f 1) f' g).IsHomogeneous ((b + 1) * a) := by
  let R := MvPolynomial (Fin ((b + 2) + 1)) ℂ
  rw [phiS_mat_apply_entry]
  split_ifs with h
  · dsimp only [pairT]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun f₁ _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun g₁ _ => ?_
    have h1 : (interleaveSign R f₁.1 g₁.1).IsHomogeneous 0 := by
      dsimp only [interleaveSign]
      rcases Nat.even_or_odd (interleaveCount f₁.1 g₁.1) with hev | hodd
      · rw [hev.neg_one_pow]; exact MvPolynomial.isHomogeneous_one _ _
      · rw [hodd.neg_one_pow]; exact (MvPolynomial.isHomogeneous_one _ _).neg
    have hprod : (∏ t : Fin (b + 1), Bcoeff R (cStd a (b + 2)) (f₁.1 t) (g₁.1 t) (f' t)).IsHomogeneous ((b + 1) * a) := by
      have := MvPolynomial.IsHomogeneous.prod (Finset.univ : Finset (Fin (b + 1)))
        (fun t => Bcoeff R (cStd a (b + 2)) (f₁.1 t) (g₁.1 t) (f' t)) (fun _ => a)
        (fun t _ => isHomogeneous_Bcoeff_cStd a (b + 2) _ _ _)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
    have hu : ((reynoldsT R (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) (-p).toNat
        (restrictToTIdx (Pi.single f (1 : R)))).1 f₁).IsHomogeneous 0 :=
      isHomogeneous_reynoldsT_zero _ (fun x => by
        dsimp [restrictToTIdx]; by_cases hx : x.1 = f
        · subst hx; simp [MvPolynomial.isHomogeneous_one]
        · simp [Pi.single_eq_of_ne hx, MvPolynomial.isHomogeneous_zero]) f₁
    have hv : ((reynoldsT R (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) (leftPos g).card
        (Pi.single ⟨g, rfl⟩ (1 : R))).1 g₁).IsHomogeneous 0 :=
      isHomogeneous_reynoldsT_zero _ (fun x => by
        by_cases hx : x = ⟨g, rfl⟩
        · subst hx; simp [MvPolynomial.isHomogeneous_one]
        · simp [Pi.single_eq_of_ne hx, MvPolynomial.isHomogeneous_zero]) g₁
    have hm1 := h1.mul hprod
    have hm2 := hm1.mul hu
    have hm3 := hm2.mul hv
    simpa using hm3
  · exact MvPolynomial.isHomogeneous_zero _ _ _

lemma Wmat_eq_M_entry_H4 (a b : ℕ) (e : EIdx a (b + 2)) (v : VIdx a (b + 2)) :
    let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
    Wmat a m e v =
      let q := e.1 + 1 - v.1
      if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then
        (((m * v.1 : R) - K * q) * (MvPolynomial.X ⟨q, by omega⟩ : R))
      else 0 := by
  intro m K R
  dsimp [Wmat]
  split_ifs with h
  · rw [← MvPolynomial.C_mul']
    congr 1
    rw [Nat.cast_sub h.1]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast,
      map_sub, map_mul, map_add, map_one, map_natCast, m, K]
    push_cast; ring
  · rfl

lemma Mmat_mapRing_H4 {L₁ L₂ E V : Type} [CommRing L₁] [CommRing L₂]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] {b : ℕ}
    (σ : L₁ →+* L₂) (φ : V → E → L₁) :
    (Mmat (b := b) φ).map σ = Mmat (b := b) (fun v e => σ (φ v e)) := by
  refine Matrix.ext fun f f' => ?_
  rw [Matrix.map_apply]
  dsimp only [Mmat]; rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases f t <;> cases f' t <;> try exact map_zero σ
  dsimp only
  split_ifs
  · simp [map_mul, map_pow, map_neg, map_one]
  · exact map_zero σ

end PhiSSplitLeaf


end H4Bridge

end MO181518

open Finset Matrix in
theorem OMA.solution : OMA.R_mo_181518_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro a b ha
  dsimp only
  let m := b + 2
  let K := m * a
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let E := Fin (K + b + 1)
  let V := Fin (K + 1)
  let I := Fin (b + 1) → E ⊕ V
  let φR : V → E → R := fun v e => MO181518.Wmat a m e v
  let cR : V → R := MO181518.cStd a m
  have hθφR : ∀ e : E, ∑ v : V, cR v * φR v e = 0 := fun e => by
    have h := MO181518.Wmat_mul_cStd a m e
    calc ∑ v : V, cR v * φR v e = ∑ v : V, φR v e * cR v := Finset.sum_congr rfl fun v _ => mul_comm _ _
      _ = 0 := h
  have hW_eq : (fun (v : Fin (K + 1)) (e : Fin (K + b + 1)) => let q := e.1 + 1 - v.1
      if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (MvPolynomial.X ⟨q, by omega⟩ : R) else 0) =
      Matrix.of φR := by
    refine Matrix.ext fun v e => (MO181518.Wmat_eq_M_entry_H4 a b e v).symm
  have hM_eq : (fun f f' : I => ∑ t : Fin (b + 1), match f t, f' t with
      | .inr v, .inl e => if f' = Function.update f t (.inl e) then
          (-1 : R) ^ #{s : Fin (b + 1) | s < t ∧ (f s).isLeft} *
            (let q := e.1 + 1 - v.1
             if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (MvPolynomial.X ⟨q, by omega⟩ : R) else 0) else 0
      | _, _ => 0) = MO181518.Mmat (b := b) φR := by
    refine Matrix.ext fun f f' => Finset.sum_congr rfl fun t _ => ?_
    cases f t with
    | inl _ => cases f' t <;> rfl
    | inr v =>
      cases f' t with
      | inr _ => rfl
      | inl e =>
        dsimp only
        by_cases hupd : f' = Function.update f t (.inl e)
        · rw [if_pos hupd, if_pos hupd, ← MO181518.Wmat_eq_M_entry_H4 a b e v]
        · rw [if_neg hupd, if_neg hupd]
  refine ⟨MO181518.phiS_mat cR b, MO181518.phiS_mat_cStd_isHomogeneous a b, ?_, ?_⟩
  · -- Chain-map property over `R`:
    intro p u hu
    by_cases hrg : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0
    · rw [if_pos hrg] at hu
      obtain ⟨u₀, rfl⟩ := (MO181518.vec_mem_SL_iff u).mp hu
      let j : ℕ := (-p).toNat
      have hj : j ≤ b + 1 := by omega
      have hΦu := MO181518.phiS_mat_symToVec cR b j hj p (by omega) u₀
      refine ⟨?_, ?_⟩
      · rw [hΦu]
        exact MO181518.homModToMat_mem_IsHomL _
      · change _ * MO181518.phiS_mat cR b p (MO181518.symToVec u₀) - _ = _
        have hch_congr : ∀ (M₁ : Matrix I I R), M₁ = MO181518.Mmat (b := b) φR →
            (M₁ * MO181518.phiS_mat cR b p (MO181518.symToVec u₀) -
              (-1 : R) ^ p.natAbs • (MO181518.phiS_mat cR b p (MO181518.symToVec u₀) * M₁) =
              MO181518.phiS_mat cR b (p + 1) (M₁ *ᵥ MO181518.symToVec u₀)) := by
          intro M₁ hM₁; subst hM₁
          rw [hΦu, MO181518.dH_homModToMat φR cR hθφR p]
          by_cases hj0 : j = 0
          · have hp0 : p = 0 := by omega
            subst hp0
            have h0 := MO181518.HomModDiff_phiS_Mod_zero R φR cR hθφR b u₀
            have heq0 : MO181518.castHomMod R (by omega : -(((- (0 : ℤ)).toNat : ℕ) : ℤ) = 0)
                (MO181518.phiS_Mod R cR b (- (0 : ℤ)).toNat hj u₀) =
                MO181518.phiS_Mod R cR b 0 (Nat.zero_le _) u₀ := rfl
            rw [heq0, h0, map_zero]
            dsimp only [MO181518.phiS_mat]; rw [dif_neg (by omega)]; rfl
          · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            have hgen : ∀ (k : ℕ) (hk : k = j' + 1) (hk_le : k ≤ b + 1) (w : MO181518.SymMod R E V (b + 1) k)
                (hq : -(k : ℤ) = p),
                MO181518.homModToMat (MO181518.HomModDiff R φR cR hθφR b p
                  (MO181518.castHomMod R hq (MO181518.phiS_Mod R cR b k hk_le w))) =
                MO181518.phiS_mat cR b (p + 1) (MO181518.Mmat (b := b) φR *ᵥ MO181518.symToVec w) := by
              intro k hk hk_le w hq; subst hk; subst hq
              have hcm := MO181518.HomModDiff_phiS_Mod R φR cR hθφR b j' hk_le w
              change MO181518.homModToMat (MO181518.HomModDiff R φR cR hθφR b (-((j' + 1 : ℕ) : ℤ))
                (MO181518.phiS_Mod R cR b (j' + 1) hk_le w)) = _
              rw [hcm]
              have hmul : MO181518.Mmat (b := b) φR *ᵥ MO181518.symToVec w =
                  MO181518.symToVec (MO181518.diffSym R φR (b + 1) j' w) :=
                MO181518.Mmat_mulVec_symToVec φR w
              rw [hmul, MO181518.phiS_mat_symToVec cR b j' (by omega) (-((j' + 1 : ℕ) : ℤ) + 1) (by omega)]
              congr 1
            exact hgen j hj' hj u₀ (by omega)
        exact hch_congr _ hM_eq
    · rw [if_neg hrg, Set.mem_singleton_iff] at hu; subst hu
      refine ⟨?_, ?_⟩
      · rw [map_zero]
        exact ⟨fun _ _ _ => rfl, fun _ _ _ => by split_ifs <;> simp, fun _ _ _ => by split_ifs <;> simp, fun _ _ => by simp⟩
      · have h0 : ∀ (M₁ : Matrix I I R), M₁ * (MO181518.phiS_mat cR b p 0) -
            (-1 : R) ^ p.natAbs • ((MO181518.phiS_mat cR b p 0) * M₁) =
            MO181518.phiS_mat cR b (p + 1) (M₁ *ᵥ 0) := fun M₁ => by
          simp only [map_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, Matrix.mulVec_zero]
        exact h0 _
  · -- Split-local quasi-isomorphism over ANY `ℂ`-algebra `L`:
    intro L _ _ σ pE iE iV H hp1 hp2 hp3 hp4 hp5 hp6
    let φL : V → E → L := fun v e => σ (φR v e)
    let cL : V → L := fun v => σ (cR v)
    have hθφL : ∀ e : E, ∑ v : V, cL v * φL v e = 0 := fun e => by
      have := congrArg σ (hθφR e); simpa [φL, cL, map_sum, map_mul] using this
    have hWL_eq : Matrix.map (fun (v : Fin (K + 1)) (e : Fin (K + b + 1)) => let q := e.1 + 1 - v.1
        if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (MvPolynomial.X ⟨q, by omega⟩ : R) else 0) σ =
        Matrix.of φL := by
      rw [hW_eq]; refine Matrix.ext fun v e => by rw [Matrix.map_apply]; rfl
    have hML_eq : Matrix.map (fun f f' : I => ∑ t : Fin (b + 1), match f t, f' t with
        | .inr v, .inl e => if f' = Function.update f t (.inl e) then
            (-1 : R) ^ #{s : Fin (b + 1) | s < t ∧ (f s).isLeft} *
              (let q := e.1 + 1 - v.1
               if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (MvPolynomial.X ⟨q, by omega⟩ : R) else 0) else 0
        | _, _ => 0) σ = MO181518.Mmat (b := b) φL := by
      rw [hM_eq]; exact MO181518.Mmat_mapRing_H4 σ.toRingHom φR
    let S : MO181518.SplitModelData L E V (Fin (b + 1)) Unit (Matrix.of φL) :=
      { pE := pE, iE := iE, pV := fun _ => cL, iV := iV, H := H
        hp := by rwa [hWL_eq] at hp1
        hi := by rwa [hWL_eq] at hp2
        hpiE := hp3, hpiV := hp4
        hHE := by rwa [hWL_eq] at hp5
        hHV := by rwa [hWL_eq] at hp6 }
    have hQis_congr : ∀ (N : Matrix I I L), N = MO181518.Mmat (b := b) φL →
        (∀ p ≤ -2,
          (∀ u ∈ (if -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ (-(p + 1)).toNat → u f = 0) ∧
              ∀ f (s : Fin b), u (f ∘ Equiv.swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}),
            ∀ β ∈ {α : Matrix I I L | MO181518.IsHomL cL p α},
            N *ᵥ u = 0 → MO181518.phiS_mat cL b (p + 1) u = N * β - (-1 : L) ^ p.natAbs • (β * N) →
            ∃ w ∈ (if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ (-p).toNat → u f = 0) ∧
              ∀ f (s : Fin b), u (f ∘ Equiv.swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}),
              u = N *ᵥ w) ∧
          (∀ γ ∈ {α : Matrix I I L | MO181518.IsHomL cL (p + 1) α},
            N * γ - (-1 : L) ^ (p + 1).natAbs • (γ * N) = 0 →
            ∃ u ∈ (if -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ (-(p + 1)).toNat → u f = 0) ∧
              ∀ f (s : Fin b), u (f ∘ Equiv.swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}),
            ∃ β ∈ {α : Matrix I I L | MO181518.IsHomL cL p α},
              N *ᵥ u = 0 ∧ γ = MO181518.phiS_mat cL b (p + 1) u + (N * β - (-1 : L) ^ p.natAbs • (β * N)))) := by
      intro N hN; subst hN
      intro p hp
      by_cases hrg1 : -(b + 1 : ℤ) ≤ p + 1
      · let j' : ℕ := (-(p + 1)).toNat - 1
        have hp_eq : p + 1 = -((j' + 1 : ℕ) : ℤ) := by omega
        have hj : j' + 1 ≤ b + 1 := by omega
        have hqis := MO181518.phiS_split_qis L S cL hθφL (fun _ => rfl) p j' hp_eq hj
        constructor
        · intro u hu β hβ hMu hΦu
          rw [if_pos (by omega : -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0)] at hu
          obtain ⟨u₀, rfl⟩ := (MO181518.vec_mem_SL_iff u).mp hu
          let u₁ : MO181518.SymMod L E V (b + 1) (j' + 1) := MO181518.castSymMod L (by omega) u₀
          have hu_eq : MO181518.symToVec u₀ = MO181518.symToVec u₁ := by
            have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (z : MO181518.SymMod L E V (b + 1) k₁),
                MO181518.symToVec z = MO181518.symToVec (MO181518.castSymMod L hk z) := by
              intro k₁ k₂ hk; subst hk; intro z; rfl
            exact hgen _ _ (by omega) u₀
          rw [hu_eq] at hMu hΦu ⊢
          have hdu : MO181518.diffSym L φL (b + 1) j' u₁ = 0 :=
            MO181518.symToVec_injective (by rw [← MO181518.Mmat_mulVec_symToVec φL u₁, map_zero]; exact hMu)
          let β₀ := MO181518.matToHomMod β hβ
          have hβ_eq : MO181518.homModToMat β₀ = β := MO181518.homModToMat_matToHomMod β hβ
          have hΦ_eq : MO181518.castHomMod L hp_eq.symm (MO181518.phiS_Mod L cL b (j' + 1) hj u₁) =
              MO181518.HomModDiff L φL cL hθφL b p β₀ := by
            rw [← MO181518.matToHomMod_homModToMat (MO181518.castHomMod L hp_eq.symm (MO181518.phiS_Mod L cL b (j' + 1) hj u₁)),
                ← MO181518.matToHomMod_homModToMat (MO181518.HomModDiff L φL cL hθφL b p β₀)]
            have hmat : MO181518.homModToMat (MO181518.castHomMod L hp_eq.symm (MO181518.phiS_Mod L cL b (j' + 1) hj u₁)) =
                MO181518.homModToMat (MO181518.HomModDiff L φL cL hθφL b p β₀) := by
              rw [← MO181518.phiS_mat_symToVec cL b (j' + 1) hj (p + 1) hp_eq.symm u₁,
                  ← MO181518.dH_homModToMat φL cL hθφL p β₀, hβ_eq]
              exact hΦu
            congr 1
          obtain ⟨w₁, hw₁⟩ := hqis.2 u₁ β₀ hdu hΦ_eq
          by_cases hrg0 : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0
          · rw [if_pos hrg0]
            have hcard0 : j' + 2 = (-p).toNat := by omega
            let w₀ : MO181518.SymMod L E V (b + 1) (-p).toNat := MO181518.castSymMod L hcard0 w₁
            refine ⟨MO181518.symToVec w₀, MO181518.symToVec_mem_SL w₀, ?_⟩
            have hw_eq : MO181518.symToVec w₀ = MO181518.symToVec w₁ := by
              have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (z : MO181518.SymMod L E V (b + 1) k₁),
                  MO181518.symToVec (MO181518.castSymMod L hk z) = MO181518.symToVec z := by
                intro k₁ k₂ hk; subst hk; intro z; rfl
              exact hgen _ _ hcard0 w₁
            rw [hw_eq, ← hw₁]
            exact (MO181518.Mmat_mulVec_symToVec φL w₁).symm
          · rw [if_neg hrg0]
            have hw1_0 : w₁ = 0 := by
              apply Subtype.ext; funext f
              have hle : (MO181518.leftPos f.1).card ≤ Fintype.card (Fin (b + 1)) := Finset.card_le_univ _
              rw [Fintype.card_fin, f.2] at hle; omega
            rw [hw1_0, map_zero] at hw₁
            refine ⟨0, rfl, ?_⟩
            rw [← hw₁, map_zero, Matrix.mulVec_zero]
        · intro γ hγ hdγ
          let γ₀ := MO181518.matToHomMod γ hγ
          have hγ_eq : MO181518.homModToMat γ₀ = γ := MO181518.homModToMat_matToHomMod γ hγ
          have hdγ₀ : MO181518.HomModDiff L φL cL hθφL b (p + 1) γ₀ = 0 := by
            have h1 : MO181518.homModToMat (MO181518.HomModDiff L φL cL hθφL b (p + 1) γ₀) =
                MO181518.homModToMat (0 : MO181518.HomMod L E V cL b (p + 1 + 1)) := by
              rw [← MO181518.dH_homModToMat φL cL hθφL (p + 1) γ₀, hγ_eq, map_zero]; exact hdγ
            rw [← MO181518.matToHomMod_homModToMat (MO181518.HomModDiff L φL cL hθφL b (p + 1) γ₀),
                ← MO181518.matToHomMod_homModToMat (0 : MO181518.HomMod L E V cL b (p + 1 + 1))]
            congr 1
          obtain ⟨u₁, β₀, hdu₁, hγ_dec⟩ := hqis.1 γ₀ hdγ₀
          have hcard1 : j' + 1 = (-(p + 1)).toNat := by omega
          let u₀ : MO181518.SymMod L E V (b + 1) (-(p + 1)).toNat := MO181518.castSymMod L hcard1 u₁
          have hu_eq : MO181518.symToVec u₀ = MO181518.symToVec u₁ := by
            have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (z : MO181518.SymMod L E V (b + 1) k₁),
                MO181518.symToVec (MO181518.castSymMod L hk z) = MO181518.symToVec z := by
              intro k₁ k₂ hk; subst hk; intro z; rfl
            exact hgen _ _ hcard1 u₁
          refine ⟨MO181518.symToVec u₀, ?_, MO181518.homModToMat β₀, MO181518.homModToMat_mem_IsHomL β₀, ?_, ?_⟩
          · rw [if_pos (by omega : -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0)]
            exact MO181518.symToVec_mem_SL u₀
          · rw [hu_eq]
            change (MO181518.Mmat (b := b) φL).mulVecLin (MO181518.symToVec u₁) = 0
            rw [MO181518.Mmat_mulVec_symToVec, hdu₁, map_zero]
          · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hγ_dec
            rw [hu_eq, MO181518.phiS_mat_symToVec cL b (j' + 1) hj (p + 1) hp_eq.symm u₁,
                MO181518.dH_homModToMat φL cL hθφL p β₀, ← map_add, hγ_dec, hγ_eq]
      · -- Below `-(b + 1)`: `SL L (p + 1) = {0}` and `HomMod_split_exact_below`!
        have hex := MO181518.HomMod_split_exact_below L S cL hθφL (fun _ => rfl) p (by omega)
        constructor
        · intro u hu β hβ hMu hΦu
          rw [if_neg (by omega : ¬ (-(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0)), Set.mem_singleton_iff] at hu
          rw [if_neg (by omega : ¬ (-(b + 1 : ℤ) ≤ p ∧ p ≤ 0))]
          exact ⟨0, rfl, by rw [hu, Matrix.mulVec_zero]⟩
        · intro γ hγ hdγ
          let γ₀ := MO181518.matToHomMod γ hγ
          have hγ_eq : MO181518.homModToMat γ₀ = γ := MO181518.homModToMat_matToHomMod γ hγ
          have hdγ₀ : MO181518.HomModDiff L φL cL hθφL b (p + 1) γ₀ = 0 := by
            have h1 : MO181518.homModToMat (MO181518.HomModDiff L φL cL hθφL b (p + 1) γ₀) =
                MO181518.homModToMat (0 : MO181518.HomMod L E V cL b (p + 1 + 1)) := by
              rw [← MO181518.dH_homModToMat φL cL hθφL (p + 1) γ₀, hγ_eq, map_zero]; exact hdγ
            rw [← MO181518.matToHomMod_homModToMat (MO181518.HomModDiff L φL cL hθφL b (p + 1) γ₀),
                ← MO181518.matToHomMod_homModToMat (0 : MO181518.HomMod L E V cL b (p + 1 + 1))]
            congr 1
          obtain ⟨_, β₀, _, hγ_dec⟩ := hex.1 γ₀ hdγ₀
          rw [LinearMap.zero_apply, zero_add] at hγ_dec
          refine ⟨0, by rw [if_neg (by omega)]; rfl, MO181518.homModToMat β₀, MO181518.homModToMat_mem_IsHomL β₀,
            by simp, ?_⟩
          rw [map_zero, zero_add, MO181518.dH_homModToMat φL cL hθφL p β₀, hγ_dec, hγ_eq]
    intro p hp
    have hq := hQis_congr _ hML_eq p hp
    refine ⟨fun u hu β hβ hMu hΦu => hq.1 u hu β hβ hMu ?_, fun γ hγ hdγ => ?_⟩
    · rw [← MO181518.phiS_mat_sum_single σ cR b (p + 1) u]; exact hΦu
    · obtain ⟨u, hu, β, hβ, hMu, hγ_eq⟩ := hq.2 γ hγ hdγ
      refine ⟨u, hu, β, hβ, hMu, ?_⟩
      rw [MO181518.phiS_mat_sum_single σ cR b (p + 1) u]; exact hγ_eq
