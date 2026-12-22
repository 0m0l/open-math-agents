import OMAReductions.R_mo_181518_R1_H2_R1_H4_R1_H2_R1

open scoped BigOperators
open MvPolynomial

namespace MO181518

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
section CharZeroDerivative
private lemma poly_eq_C_of_deriv_eq_zero {κ : Type*} [Field κ] [CharZero κ]
    {F : Polynomial κ} (hF : Polynomial.derivative F = 0) :
    F = Polynomial.C (F.coeff 0) := by
  apply Polynomial.ext
  intro n
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.coeff_C, if_neg (Nat.succ_ne_zero n)]
    have hc := congrArg (fun p : Polynomial κ => p.coeff n) hF
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative] at hc
    have hne : (n : κ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (mul_eq_zero.mp hc).resolve_right hne
private lemma exists_max_pow_dvd {κ : Type*} [Field κ] {p F : Polynomial κ}
    (hp : 0 < p.natDegree) (hF : F ≠ 0) :
    ∃ r : ℕ, p ^ r ∣ F ∧ ¬ p ^ (r + 1) ∣ F := by
  classical
  have hex : ∃ n : ℕ, ¬ p ^ (n + 1) ∣ F := by
    refine ⟨F.natDegree, fun hdvd => ?_⟩
    have hle := Polynomial.natDegree_le_of_dvd hdvd hF
    have hpow : (p ^ (F.natDegree + 1)).natDegree = (F.natDegree + 1) * p.natDegree :=
      Polynomial.natDegree_pow p (F.natDegree + 1)
    rw [hpow] at hle
    have h1 : F.natDegree + 1 ≤ (F.natDegree + 1) * p.natDegree :=
      Nat.le_mul_of_pos_right _ hp
    omega
  let r := Nat.find hex
  refine ⟨r, ?_, Nat.find_spec hex⟩
  cases hr : r with
  | zero => simp
  | succ m =>
    have hlt : m < Nat.find hex := by omega
    exact not_not.mp (Nat.find_min hex hlt)
theorem poly_deriv_eq_mul_pow {κ : Type*} [Field κ] [CharZero κ]
    (a : ℕ) {F G : Polynomial κ} (hG : G ≠ 0)
    (h : Polynomial.derivative F * G = Polynomial.C (a : κ) * F * Polynomial.derivative G) :
    ∃ c : κ, F = Polynomial.C c * G ^ a := by
  classical
  induction a generalizing F with
  | zero =>
    simp only [Nat.cast_zero, map_zero, zero_mul] at h
    have hF' : Polynomial.derivative F = 0 := (mul_eq_zero.mp h).resolve_right hG
    refine ⟨F.coeff 0, ?_⟩
    rw [pow_zero, mul_one]
    exact poly_eq_C_of_deriv_eq_zero hF'
  | succ a ih =>
    by_cases hF0 : F = 0
    · exact ⟨0, by rw [hF0, map_zero, zero_mul]⟩
    have hGdvdF : G ∣ F := by
      let D := EuclideanDomain.gcd F G
      have hDF : D ∣ F := EuclideanDomain.gcd_dvd_left F G
      have hDG : D ∣ G := EuclideanDomain.gcd_dvd_right F G
      rcases hDF with ⟨F₀, hF₀⟩
      rcases hDG with ⟨G₀, hG₀⟩
      have hD0 : D ≠ 0 := fun h0 => hG (by rw [hG₀, h0, zero_mul])
      have hG₀0 : G₀ ≠ 0 := fun h0 => hG (by rw [hG₀, h0, mul_zero])
      by_cases hunit : IsUnit G₀
      · rcases hunit.exists_left_inv with ⟨u, hu⟩
        refine ⟨u * F₀, ?_⟩
        rw [hF₀, hG₀]
        calc D * F₀ = (D * (u * G₀)) * F₀ := by rw [hu, mul_one]
          _ = D * G₀ * (u * F₀) := by ring
      · exfalso
        have hposG₀ : 0 < G₀.degree := by
          have hnd : 0 < G₀.natDegree := by
            by_contra h0
            have h0' : G₀.natDegree = 0 := by omega
            have hC := Polynomial.eq_C_of_natDegree_eq_zero h0'
            apply hunit
            rw [hC]
            have hc0 : G₀.coeff 0 ≠ 0 := by
              intro hz; apply hG₀0; rw [hC, hz, map_zero]
            exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
          rw [Polynomial.degree_eq_natDegree hG₀0]
          exact_mod_cast hnd
        obtain ⟨p, hp_irr, hp_dvd_G₀⟩ := Polynomial.exists_irreducible_of_degree_pos hposG₀
        have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
        have hp_deg : 0 < p.natDegree := by
          by_contra h0
          have h0' : p.natDegree = 0 := by omega
          have hC := Polynomial.eq_C_of_natDegree_eq_zero h0'
          apply hp_irr.not_isUnit
          rw [hC]
          have hc0 : p.coeff 0 ≠ 0 := fun hz => hp_irr.ne_zero (by rw [hC, hz, map_zero])
          exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
        have hp_not_F₀ : ¬ p ∣ F₀ := by
          intro hpF₀
          have hbez := EuclideanDomain.gcd_eq_gcd_ab F G
          have h1 : D * (1 : Polynomial κ) = D * (F₀ * EuclideanDomain.gcdA F G + G₀ * EuclideanDomain.gcdB F G) := by
            calc D * 1 = D := mul_one D
              _ = F * EuclideanDomain.gcdA F G + G * EuclideanDomain.gcdB F G := hbez
              _ = D * (F₀ * EuclideanDomain.gcdA F G + G₀ * EuclideanDomain.gcdB F G) := by
                rw [hF₀, hG₀]; ring
          have hcop : F₀ * EuclideanDomain.gcdA F G + G₀ * EuclideanDomain.gcdB F G = 1 :=
            (mul_left_cancel₀ hD0 h1).symm
          have hp1 : p ∣ 1 := by
            rw [← hcop]
            exact dvd_add (dvd_mul_of_dvd_left hpF₀ _) (dvd_mul_of_dvd_left hp_dvd_G₀ _)
          exact hp_irr.not_isUnit (isUnit_of_dvd_one hp1)
        obtain ⟨r, ⟨F₁, hF₁⟩, hr_max⟩ := exists_max_pow_dvd hp_deg hF0
        obtain ⟨e, ⟨G₁, hG₁⟩, he_max⟩ := exists_max_pow_dvd hp_deg hG
        have hp_not_F₁ : ¬ p ∣ F₁ := fun ⟨q, hq⟩ => hr_max ⟨q, by rw [hF₁, hq, pow_succ]; ring⟩
        have hp_not_G₁ : ¬ p ∣ G₁ := fun ⟨q, hq⟩ => he_max ⟨q, by rw [hG₁, hq, pow_succ]; ring⟩
        have hr_lt_e : r < e := by
          by_contra hge
          have he_le_r : e ≤ r := Nat.le_of_not_lt hge
          obtain ⟨d, ⟨D₁, hD₁⟩, hd_max⟩ := exists_max_pow_dvd hp_deg hD0
          have hp_not_D₁ : ¬ p ∣ D₁ := fun ⟨q, hq⟩ => hd_max ⟨q, by rw [hD₁, hq, pow_succ]; ring⟩
          have hr_eq_d : r = d := by
            have hd_le_r : d ≤ r := by
              by_contra hlt
              have hr1 : r + 1 ≤ d := by omega
              apply hr_max
              exact dvd_trans (pow_dvd_pow p hr1) (dvd_trans ⟨D₁, hD₁⟩ ⟨F₀, hF₀⟩)
            have hr_le_d : r ≤ d := by
              by_contra hlt
              have hd1 : d + 1 ≤ r := by omega
              have hdvd : p ^ (d + 1) ∣ D * F₀ := by
                rw [← hF₀]; exact dvd_trans (pow_dvd_pow p hd1) ⟨F₁, hF₁⟩
              rw [hD₁, pow_succ, mul_assoc] at hdvd
              have hdvd' : p ∣ D₁ * F₀ := by
                rcases hdvd with ⟨q, hq⟩
                refine ⟨q, mul_left_cancel₀ (pow_ne_zero d hp_irr.ne_zero) ?_⟩
                calc p ^ d * (D₁ * F₀) = p ^ d * p * q := hq
                  _ = p ^ d * (p * q) := by ring
              rcases hp_prime.dvd_or_dvd hdvd' with h1 | h2
              · exact hp_not_D₁ h1
              · exact hp_not_F₀ h2
            omega
          have hd1_dvd_G : p ^ (d + 1) ∣ G := by
            rw [hG₀, hD₁, pow_succ]
            rcases hp_dvd_G₀ with ⟨q, hq⟩
            refine ⟨D₁ * q, ?_⟩
            rw [hq]; ring
          have hd1_le_e : d + 1 ≤ e := by
            by_contra hlt
            have he1 : e + 1 ≤ d + 1 := by omega
            exact he_max (dvd_trans (pow_dvd_pow p he1) hd1_dvd_G)
          omega
        have he_pos : 1 ≤ e := by omega
        have hderiv_pow : ∀ (n : ℕ) (Q : Polynomial κ),
            Polynomial.derivative (p ^ n * Q) =
              Polynomial.C (n : κ) * p ^ (n - 1) * Polynomial.derivative p * Q +
              p ^ n * Polynomial.derivative Q := by
          intro n Q
          rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
        have hstep :
            p ^ (r + e - 1) * (p * (Polynomial.derivative F₁ * G₁ -
              Polynomial.C ((a + 1 : ℕ) : κ) * F₁ * Polynomial.derivative G₁)) =
            p ^ (r + e - 1) * (Polynomial.C (((a + 1) * e - r : ℕ) : κ) *
              Polynomial.derivative p * F₁ * G₁) := by
          have hsub_cast : ((((a + 1) * e - r : ℕ) : κ)) =
              ((a + 1 : ℕ) : κ) * (e : κ) - (r : κ) := by
            have hle : r ≤ (a + 1) * e := by
              have : e ≤ (a + 1) * e := Nat.le_mul_of_pos_left e (Nat.succ_pos a)
              omega
            rw [Nat.cast_sub hle, Nat.cast_mul]
          rw [hsub_cast, map_sub, map_mul]
          have hL : Polynomial.derivative F * G =
              p ^ (r + e - 1) * (Polynomial.C (r : κ) * Polynomial.derivative p * F₁ * G₁ +
                p * (Polynomial.derivative F₁ * G₁)) := by
            rw [hF₁, hG₁, hderiv_pow r F₁]
            cases r with
            | zero =>
              have heq : (0 + e - 1) + 1 = e := by omega
              simp only [Nat.cast_zero, map_zero, zero_mul, zero_add, pow_zero, one_mul]
              have heq' : e = (e - 1) + 1 := by omega
              conv_lhs => rw [heq']
              rw [pow_succ]; ring
            | succ r' =>
              have h1 : (r' + 1 - 1) + e = (r' + 1) + e - 1 := by omega
              have h2 : (r' + 1) + e = ((r' + 1) + e - 1) + 1 := by omega
              set K : ℕ := (r' + 1) + e - 1
              calc (Polynomial.C ((r' + 1 : ℕ) : κ) * p ^ (r' + 1 - 1) * Polynomial.derivative p * F₁ +
                    p ^ (r' + 1) * Polynomial.derivative F₁) * (p ^ e * G₁)
                  = p ^ ((r' + 1 - 1) + e) * (Polynomial.C ((r' + 1 : ℕ) : κ) * Polynomial.derivative p * F₁ * G₁) +
                    p ^ ((r' + 1) + e) * (Polynomial.derivative F₁ * G₁) := by
                      rw [pow_add, pow_add]; ring
                _ = p ^ K * (Polynomial.C ((r' + 1 : ℕ) : κ) * Polynomial.derivative p * F₁ * G₁ +
                    p * (Polynomial.derivative F₁ * G₁)) := by
                      rw [h1, h2, pow_succ]; ring
          have hR : Polynomial.C ((a + 1 : ℕ) : κ) * F * Polynomial.derivative G =
              p ^ (r + e - 1) * (Polynomial.C ((a + 1 : ℕ) : κ) * Polynomial.C (e : κ) *
                Polynomial.derivative p * F₁ * G₁ +
                p * (Polynomial.C ((a + 1 : ℕ) : κ) * F₁ * Polynomial.derivative G₁)) := by
            rw [hF₁, hG₁, hderiv_pow e G₁]
            have h1 : r + (e - 1) = r + e - 1 := by omega
            have h2 : r + e = (r + e - 1) + 1 := by omega
            set K : ℕ := r + e - 1
            calc Polynomial.C ((a + 1 : ℕ) : κ) * (p ^ r * F₁) *
                  (Polynomial.C (e : κ) * p ^ (e - 1) * Polynomial.derivative p * G₁ +
                    p ^ e * Polynomial.derivative G₁)
                = p ^ (r + (e - 1)) * (Polynomial.C ((a + 1 : ℕ) : κ) * Polynomial.C (e : κ) *
                    Polynomial.derivative p * F₁ * G₁) +
                  p ^ (r + e) * (Polynomial.C ((a + 1 : ℕ) : κ) * F₁ * Polynomial.derivative G₁) := by
                    rw [pow_add, pow_add]; ring
              _ = p ^ K * (Polynomial.C ((a + 1 : ℕ) : κ) * Polynomial.C (e : κ) *
                    Polynomial.derivative p * F₁ * G₁ +
                  p * (Polynomial.C ((a + 1 : ℕ) : κ) * F₁ * Polynomial.derivative G₁)) := by
                    rw [h1, h2, pow_succ]; ring
          rw [hL, hR] at h
          have hcanc := mul_left_cancel₀ (pow_ne_zero (r + e - 1) hp_irr.ne_zero) h
          congr 1
          calc p * (Polynomial.derivative F₁ * G₁ -
                Polynomial.C ((a + 1 : ℕ) : κ) * F₁ * Polynomial.derivative G₁)
              = (Polynomial.C (r : κ) * Polynomial.derivative p * F₁ * G₁ +
                  p * (Polynomial.derivative F₁ * G₁)) -
                Polynomial.C (r : κ) * Polynomial.derivative p * F₁ * G₁ -
                p * (Polynomial.C ((a + 1 : ℕ) : κ) * F₁ * Polynomial.derivative G₁) := by ring
            _ = (Polynomial.C ((a + 1 : ℕ) : κ) * Polynomial.C (e : κ) *
                  Polynomial.derivative p * F₁ * G₁ +
                p * (Polynomial.C ((a + 1 : ℕ) : κ) * F₁ * Polynomial.derivative G₁)) -
                Polynomial.C (r : κ) * Polynomial.derivative p * F₁ * G₁ -
                p * (Polynomial.C ((a + 1 : ℕ) : κ) * F₁ * Polynomial.derivative G₁) := by rw [hcanc]
            _ = (Polynomial.C ((a + 1 : ℕ) : κ) * Polynomial.C (e : κ) - Polynomial.C (r : κ)) *
                Polynomial.derivative p * F₁ * G₁ := by ring
        have hcanc2 := mul_left_cancel₀ (pow_ne_zero (r + e - 1) hp_irr.ne_zero) hstep
        have hp_dvd_rhs : p ∣ Polynomial.C (((a + 1) * e - r : ℕ) : κ) *
            Polynomial.derivative p * F₁ * G₁ :=
          ⟨Polynomial.derivative F₁ * G₁ - Polynomial.C ((a + 1 : ℕ) : κ) * F₁ * Polynomial.derivative G₁,
            hcanc2.symm⟩
        have hpos_coeff : 0 < (a + 1) * e - r := by
          have : e ≤ (a + 1) * e := Nat.le_mul_of_pos_left e (Nat.succ_pos a)
          omega
        have hcoeff_ne : (((a + 1) * e - r : ℕ) : κ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos_coeff)
        have hp_dvd_prod : p ∣ Polynomial.derivative p * F₁ * G₁ := by
          rcases hp_dvd_rhs with ⟨q, hq⟩
          refine ⟨Polynomial.C (((((a + 1) * e - r : ℕ) : κ))⁻¹) * q, ?_⟩
          have h1 : Polynomial.C (((((a + 1) * e - r : ℕ) : κ))⁻¹) *
              Polynomial.C (((a + 1) * e - r : ℕ) : κ) = 1 := by
            rw [← map_mul, inv_mul_cancel₀ hcoeff_ne, map_one]
          calc Polynomial.derivative p * F₁ * G₁
              = (Polynomial.C (((((a + 1) * e - r : ℕ) : κ))⁻¹) *
                  Polynomial.C (((a + 1) * e - r : ℕ) : κ)) *
                (Polynomial.derivative p * F₁ * G₁) := by rw [h1, one_mul]
            _ = Polynomial.C (((((a + 1) * e - r : ℕ) : κ))⁻¹) *
                (Polynomial.C (((a + 1) * e - r : ℕ) : κ) * Polynomial.derivative p * F₁ * G₁) := by ring
            _ = Polynomial.C (((((a + 1) * e - r : ℕ) : κ))⁻¹) * (p * q) := by rw [hq]
            _ = p * (Polynomial.C (((((a + 1) * e - r : ℕ) : κ))⁻¹) * q) := by ring
        rcases hp_prime.dvd_or_dvd hp_dvd_prod with h1 | hpG₁
        · rcases hp_prime.dvd_or_dvd h1 with hp_der | hpF₁
          · have hder_ne : Polynomial.derivative p ≠ 0 := by
              intro h0
              have hC := poly_eq_C_of_deriv_eq_zero h0
              have : p.natDegree = 0 := by rw [hC, Polynomial.natDegree_C]
              omega
            have hle := Polynomial.natDegree_le_of_dvd hp_der hder_ne
            have hlt : (Polynomial.derivative p).natDegree < p.natDegree := by
              have h1 := Polynomial.natDegree_derivative_le p
              omega
            omega
          · exact hp_not_F₁ hpF₁
        · exact hp_not_G₁ hpG₁
    rcases hGdvdF with ⟨Q, hQ⟩
    have hQ_eq : Polynomial.derivative Q * G = Polynomial.C (a : κ) * Q * Polynomial.derivative G := by
      rw [hQ, Polynomial.derivative_mul] at h
      have h1 : G * (Polynomial.derivative Q * G) =
          G * (Polynomial.C (a : κ) * Q * Polynomial.derivative G) := by
        have hcast : Polynomial.C ((a + 1 : ℕ) : κ) = Polynomial.C (a : κ) + 1 := by
          push_cast; rw [map_add, map_one]
        rw [hcast] at h
        calc G * (Polynomial.derivative Q * G)
            = (Polynomial.derivative G * Q + G * Polynomial.derivative Q) * G -
              Polynomial.derivative G * Q * G := by ring
          _ = (Polynomial.C (a : κ) + 1) * (G * Q) * Polynomial.derivative G -
              Polynomial.derivative G * Q * G := by rw [h]
          _ = G * (Polynomial.C (a : κ) * Q * Polynomial.derivative G) := by ring
      exact mul_left_cancel₀ hG h1
    obtain ⟨c, hc⟩ := ih hQ_eq
    refine ⟨c, ?_⟩
    rw [hQ, hc, pow_succ]
    ring
theorem ker_Wmat_field {κ : Type*} [Field κ] [Algebra ℂ κ]
    {a b : ℕ} (hb : 1 ≤ b) (g : Fin (b + 1) → κ) (hg : ∃ j, g j ≠ 0) :
    let cκ : Fin (b * a + 1) → κ := fun r => MvPolynomial.aeval g (cStd a b r)
    (∃ r₀, cκ r₀ ≠ 0) ∧
    (∀ f : Fin (b * a + 1) → κ,
      (∀ m : Fin (b * a + b - 1), ∑ r : Fin (b * a + 1), MvPolynomial.aeval g (Wmat a b m r) * f r = 0) →
      ∃ c : κ, f = c • cκ) := by
  intro cκ
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap ℂ κ).injective
  let G : Polynomial κ := ∑ j : Fin (b + 1), Polynomial.C (g j) * Polynomial.X ^ j.1
  have hG_coeff : ∀ k : ℕ, G.coeff k = if hk : k < b + 1 then g ⟨k, hk⟩ else 0 := by
    intro k
    dsimp [G]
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
      rw [Polynomial.coeff_C_mul_X_pow, if_neg]; omega
  have hG_ne : G ≠ 0 := by
    rcases hg with ⟨j, hj⟩
    intro h0
    have hc := congrArg (fun p : Polynomial κ => p.coeff j.1) h0
    rw [hG_coeff, dif_pos j.2, Polynomial.coeff_zero] at hc
    exact hj hc
  have hG_map : Polynomial.map (MvPolynomial.aeval g).toRingHom (GPolyStd b) = G := by
    dsimp [GPolyStd, G]
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  have hcκ_eq : ∀ r : Fin (b * a + 1), cκ r = (G ^ a).coeff r.1 := by
    intro r
    dsimp [cκ, cStd]
    have h1 := congrArg (fun p : Polynomial κ => p.coeff r.1)
      (congrArg (· ^ a) hG_map)
    rw [← Polynomial.map_pow, Polynomial.coeff_map] at h1
    exact h1
  have hGa_gt : ∀ k : ℕ, b * a < k → (G ^ a).coeff k = 0 := by
    intro k hk
    have h1 := congrArg (fun p : Polynomial κ => p.coeff k)
      (congrArg (· ^ a) hG_map)
    rw [← Polynomial.map_pow, Polynomial.coeff_map, GPolyStd_pow_coeff_gt a b k hk, map_zero] at h1
    exact h1.symm
  refine ⟨?_, ?_⟩
  · have hGa_ne : G ^ a ≠ 0 := pow_ne_zero a hG_ne
    by_contra hall
    push Not at hall
    apply hGa_ne
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < b * a + 1
    · rw [← hcκ_eq ⟨k, hk⟩]; exact hall ⟨k, hk⟩
    · exact hGa_gt k (by omega)
  · intro f hf
    let F : Polynomial κ := ∑ r : Fin (b * a + 1), Polynomial.C (f r) * Polynomial.X ^ r.1
    have hW0 : Polynomial.C (b : κ) * Polynomial.derivative F * G -
        Polynomial.C ((b * a : ℕ) : κ) * F * Polynomial.derivative G = 0 := by
      have hwr := wronskian_coeff_eq a b g f
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_zero]
      by_cases hk : k < b * a + b - 1
      · rw [hwr.1 ⟨k, hk⟩, hf ⟨k, hk⟩]
      · exact hwr.2 k (by omega)
    have hderiv : Polynomial.derivative F * G = Polynomial.C (a : κ) * F * Polynomial.derivative G := by
      have hb_ne : Polynomial.C (b : κ) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
      apply mul_left_cancel₀ hb_ne
      have h1 := sub_eq_zero.mp hW0
      simpa only [Nat.cast_mul, Polynomial.C_mul, mul_assoc] using h1
    obtain ⟨c, hc⟩ := poly_deriv_eq_mul_pow a hG_ne hderiv
    refine ⟨c, ?_⟩
    funext r
    have hFc : F.coeff r.1 = f r := by
      dsimp [F]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single r]
      · simp
      · intro r' _ hne
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        exact fun h => hne (Fin.ext h.symm)
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have hcoeff := congrArg (fun p : Polynomial κ => p.coeff r.1) hc
    rw [hFc, Polynomial.coeff_C_mul, ← hcκ_eq r] at hcoeff
    exact hcoeff
end CharZeroDerivative
section Dehomogenization
abbrev AffRing (b : ℕ) := MvPolynomial (Fin b) ℂ
end Dehomogenization
section LocalSplitting
structure LocalSplittingData (a b : ℕ) (L : Type*) [CommRing L] [Algebra ℂ L]
    (g : Fin (b + 1) → L) where
  φL : (Fin (b * a + b - 1) → L) →ₗ[L] (Fin (b * a + 1) → L)
  θL : (Fin (b * a + 1) → L) →ₗ[L] L
  r₀ : Fin (b * a + 1)
  hc_unit : IsUnit (MvPolynomial.aeval g (cStd a b r₀))
  eCol : Fin (b - 1) ⊕ Fin (b * a) ≃ Fin (b * a + b - 1)
  M_sub : Matrix (Fin (b * a)) (Fin (b * a)) L
  hM_sub_eq : ∀ (i j : Fin (b * a)),
    M_sub i j = MvPolynomial.aeval g (Wmat a b (eCol (Sum.inr j)) (r₀.succAbove i))
  hM_unit : IsUnit M_sub.det
  p1 : (Fin (b * a + b - 1) → L) →ₗ[L] (Fin (b - 1) → L)
  i1 : (Fin (b - 1) → L) →ₗ[L] (Fin (b * a + b - 1) → L)
  p0 : (Fin (b * a + 1) → L) →ₗ[L] L
  i0 : L →ₗ[L] (Fin (b * a + 1) → L)
  h : (Fin (b * a + 1) → L) →ₗ[L] (Fin (b * a + b - 1) → L)
  hp0_eq : p0 = θL
  hφ_def : ∀ u r, φL u r = ∑ m : Fin (b * a + b - 1), MvPolynomial.aeval g (Wmat a b m r) * u m
  hθ_def : ∀ v, θL v = ∑ r : Fin (b * a + 1), MvPolynomial.aeval g (cStd a b r) * v r
  hθ_comp_φ : ∀ u, θL (φL u) = 0
  hφ_comp_i1 : ∀ u, φL (i1 u) = 0
  hp1_comp_i1 : ∀ u, p1 (i1 u) = u
  hp0_comp_i0 : ∀ t, p0 (i0 t) = t
  hhomotopy_neg1 : ∀ u, h (φL u) + i1 (p1 u) = u
  hhomotopy_0 : ∀ v, φL (h v) + i0 (p0 v) = v
private lemma exists_det_ne_zero_submatrix {κ : Type*} [Field κ] {m d : ℕ}
    (M : Matrix (Fin d) (Fin m) κ) (hsurj : Function.Surjective M.mulVec) :
    ∃ (k : ℕ) (hk : k + d = m) (e : Fin k ⊕ Fin d ≃ Fin m),
      (M.submatrix id (fun j : Fin d => e (Sum.inr j))).det ≠ 0 := by
  classical
  have hspan : Submodule.span κ (Set.range (fun j : Fin m => fun i : Fin d => M i j)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨u, hu⟩ := hsurj v
    have hv : v = ∑ j : Fin m, u j • (fun i : Fin d => M i j) := by
      funext i
      rw [← congrFun hu i, Matrix.mulVec, dotProduct]
      simp [Finset.sum_apply, mul_comm]
    rw [hv]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let col : Fin m → (Fin d → κ) := fun j i => M i j
  obtain ⟨bSet, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent κ (Set.range col)
  have hb_top : ⊤ ≤ Submodule.span κ bSet := by rw [hb_span, hspan]
  have hb_fin : bSet.Finite := Set.Finite.subset (Set.finite_range col) hb_sub
  let bFin : Finset (Fin d → κ) := hb_fin.toFinset
  have hbFin_eq : (bFin : Set (Fin d → κ)) = bSet := Set.Finite.coe_toFinset hb_fin
  let pickCol : bFin → Fin m := fun v => Classical.choose (hb_sub (hb_fin.mem_toFinset.mp v.2))
  have hpick_spec : ∀ v : bFin, col (pickCol v) = v.1 :=
    fun v => Classical.choose_spec (hb_sub (hb_fin.mem_toFinset.mp v.2))
  have hpick_inj : Function.Injective pickCol := by
    intro v₁ v₂ h
    apply Subtype.ext
    rw [← hpick_spec v₁, ← hpick_spec v₂, h]
  let Ifin : Finset (Fin m) := Finset.univ.image pickCol
  let eB : bFin ≃ Ifin := Equiv.ofBijective
    (fun v => ⟨pickCol v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun v₁ v₂ h => hpick_inj (congrArg Subtype.val h),
     fun ⟨j, hj⟩ => by
       obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hj
       exact ⟨v, Subtype.ext hv⟩⟩
  have hli_Ifin : LinearIndependent κ (fun j : Ifin => col j.1) := by
    have hcomp : (fun j : Ifin => col j.1) = (fun v : bFin => v.1) ∘ eB.symm := by
      funext j
      have heq : (eB (eB.symm j)).1 = j.1 := congrArg Subtype.val (eB.apply_symm_apply j)
      rw [← heq]
      exact hpick_spec (eB.symm j)
    rw [hcomp]
    have hli' : LinearIndependent κ (fun v : bFin => v.1) := by
      have : (fun v : bFin => v.1) = Subtype.val ∘ (Equiv.setCongr hbFin_eq) := rfl
      rw [this]
      exact hb_li.comp _ (Equiv.setCongr hbFin_eq).injective
    exact hli'.comp eB.symm eB.symm.injective
  let hbas : Module.Basis Ifin κ (Fin d → κ) :=
    Module.Basis.mk hli_Ifin
      (by
        have hrange : Set.range (fun j : Ifin => col j.1) = bSet := by
          ext w
          constructor
          · rintro ⟨j, rfl⟩
            dsimp only
            have heq : (eB (eB.symm j)).1 = j.1 := congrArg Subtype.val (eB.apply_symm_apply j)
            have hval : (eB (eB.symm j)).1 = pickCol (eB.symm j) := rfl
            rw [← heq, hval, hpick_spec (eB.symm j)]
            exact hb_fin.mem_toFinset.mp (eB.symm j).2
          · intro hw
            let v : bFin := ⟨w, hb_fin.mem_toFinset.mpr hw⟩
            exact ⟨eB v, hpick_spec v⟩
        rw [hrange]
        exact hb_top)
  have hcard : Ifin.card = d := by
    have h1 := Module.finrank_eq_card_basis hbas
    rw [Module.finrank_fin_fun] at h1
    simpa [Fintype.card_coe] using h1.symm
  have hle : d ≤ m := by
    rw [← hcard]
    calc Ifin.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ _
      _ = m := Fintype.card_fin m
  refine ⟨m - d, Nat.sub_add_cancel hle, ?_, ?_⟩
  · let eI : Fin d ≃ Ifin := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let IfinC : Finset (Fin m) := Ifinᶜ
    have hcardC : IfinC.card = m - d := by
      have := Finset.card_compl Ifin
      rw [Fintype.card_fin, hcard] at this
      exact this
    let eC : Fin (m - d) ≃ IfinC := (Fintype.equivFinOfCardEq (by simp [hcardC])).symm
    refine
      { toFun := Sum.elim (fun i => (eC i).1) (fun j => (eI j).1)
        invFun := fun x =>
          if hx : x ∈ Ifin then Sum.inr (eI.symm ⟨x, hx⟩)
          else Sum.inl (eC.symm ⟨x, Finset.mem_compl.mpr hx⟩)
        left_inv := fun s => by
          cases s with
          | inl i =>
            have hni : (eC i).1 ∉ Ifin := Finset.mem_compl.mp (eC i).2
            simp [hni]
          | inr j =>
            have hi : (eI j).1 ∈ Ifin := (eI j).2
            simp [hi]
        right_inv := fun x => by
          by_cases hx : x ∈ Ifin
          · simp [hx]
          · simp [hx] }
  · let eI : Fin d ≃ Ifin := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let B : Matrix (Fin d) (Fin d) κ := M.submatrix id (fun j : Fin d => (eI j).1)
    change B.det ≠ 0
    have hli : LinearIndependent κ (fun j : Fin d => fun i : Fin d => B i j) :=
      hli_Ifin.comp eI eI.injective
    have hker : B.mulVecLin.ker = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      have hsum : (∑ j : Fin d, u j • (fun i : Fin d => B i j)) = 0 := by
        funext i
        have hi := congrFun hu i
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using hi
      have hz := Fintype.linearIndependent_iff.mp hli u hsum
      funext j; exact hz j
    have hinj : Function.Injective B.mulVecLin := LinearMap.ker_eq_bot.mp hker
    have hsurjB : Function.Surjective B.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
    let eBlin : (Fin d → κ) ≃ₗ[κ] (Fin d → κ) := LinearEquiv.ofBijective B.mulVecLin ⟨hinj, hsurjB⟩
    let C : Matrix (Fin d) (Fin d) κ := LinearMap.toMatrix' eBlin.symm.toLinearMap
    have hBC : B * C = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext; intro u; funext i
      have h := congrFun (eBlin.apply_symm_apply u) i
      simp only [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply,
        C, Matrix.toLin'_toMatrix', LinearEquiv.coe_toLinearMap]
      exact h
    intro hdet0
    have h1 := congrArg Matrix.det hBC
    rw [Matrix.det_mul, hdet0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
noncomputable def buildLocalSplitting {a b : ℕ} (_ha : 1 ≤ a) (hb : 2 ≤ b)
    (k : Fin (b + 1)) (𝔪 : Ideal (AffRing b)) [𝔪.IsMaximal] :
    LocalSplittingData a b (Localization.AtPrime 𝔪)
      (fun j => algebraMap (AffRing b) (Localization.AtPrime 𝔪)
        (k.insertNth (α := fun _ => AffRing b) (1 : AffRing b) (fun i : Fin b => MvPolynomial.X i) j)) := by
  classical
  let L := Localization.AtPrime 𝔪
  let gA : Fin (b + 1) → AffRing b :=
    k.insertNth (1 : AffRing b) (fun i : Fin b => MvPolynomial.X i)
  let gL : Fin (b + 1) → L := fun j => algebraMap (AffRing b) L (gA j)
  let κ := IsLocalRing.ResidueField L
  let res : L →+* κ := IsLocalRing.residue L
  letI : Algebra ℂ κ := RingHom.toAlgebra (res.comp (algebraMap ℂ L))
  let gκ : Fin (b + 1) → κ := fun j => res (gL j)
  have hgk : gκ k = 1 := by
    dsimp [gκ, gL, gA]
    rw [Fin.insertNth_apply_same, map_one, map_one]
  have haeval_res : ∀ P : MvPolynomial (Fin (b + 1)) ℂ,
      res (MvPolynomial.aeval (R := ℂ) (S₁ := L) gL P) = MvPolynomial.aeval gκ P := by
    intro P
    have hcomp : res.comp (MvPolynomial.aeval (R := ℂ) (S₁ := L) gL).toRingHom =
        (MvPolynomial.aeval gκ).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [RingHom.algebraMap_toAlgebra]
      · intro j; simp [gκ]
    exact DFunLike.congr_fun hcomp P
  have hker := ker_Wmat_field (a := a) (b := b) (by omega) gκ ⟨k, by rw [hgk]; exact one_ne_zero⟩
  let r₀ : Fin (b * a + 1) := Classical.choose hker.1
  have hr₀_ne : MvPolynomial.aeval gκ (cStd a b r₀) ≠ 0 := Classical.choose_spec hker.1
  have hc_unit : IsUnit (MvPolynomial.aeval gL (cStd a b r₀)) := by
    have hres_ne : res (MvPolynomial.aeval gL (cStd a b r₀)) ≠ 0 := by
      rw [haeval_res]; exact hr₀_ne
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres_ne
  let cL : Fin (b * a + 1) → L := fun r => MvPolynomial.aeval gL (cStd a b r)
  let cκ : Fin (b * a + 1) → κ := fun r => MvPolynomial.aeval gκ (cStd a b r)
  let Mκ : Matrix (Fin (b * a)) (Fin (b * a + b - 1)) κ :=
    fun i m => MvPolynomial.aeval gκ (Wmat a b m (r₀.succAbove i))
  have hMκ_surj : Function.Surjective Mκ.mulVec := by
    let Wκ : Matrix (Fin (b * a + b - 1)) (Fin (b * a + 1)) κ :=
      fun m r => MvPolynomial.aeval gκ (Wmat a b m r)
    have hkerW : ∀ v : Fin (b * a + 1) → κ, Wκ.mulVec v = 0 → ∃ c : κ, v = c • cκ :=
      fun v hv => hker.2 v (fun m => congrFun hv m)
    have hT_inj : Function.Injective Mκ.transpose.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      let yExt : Fin (b * a + 1) → κ := r₀.insertNth (0 : κ) y
      have hWy : Wκ.mulVec yExt = 0 := by
        funext m
        have hm := congrFun hy m
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          Mκ, Pi.zero_apply] at hm
        change ∑ r : Fin (b * a + 1), MvPolynomial.aeval gκ (Wmat a b m r) * yExt r = 0
        rw [Fin.sum_univ_succAbove _ r₀]
        simp only [yExt, Fin.insertNth_apply_same, mul_zero, zero_add,
          Fin.insertNth_apply_succAbove]
        exact hm
      obtain ⟨c, hc⟩ := hkerW yExt hWy
      have hc0 : c = 0 := by
        have h0 := congrFun hc r₀
        simp only [yExt, Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul] at h0
        exact (mul_eq_zero.mp h0.symm).resolve_right hr₀_ne
      funext i
      have hi := congrFun hc (r₀.succAbove i)
      simp only [yExt, Fin.insertNth_apply_succAbove, hc0, zero_smul, Pi.zero_apply] at hi
      exact hi
    have hrankT : Mκ.transpose.rank = b * a := by
      have := LinearMap.finrank_range_of_inj hT_inj
      simpa [Matrix.rank, Module.finrank_fin_fun] using this
    have hrank : Module.finrank κ (LinearMap.range Mκ.mulVecLin) = b * a := by
      change Mκ.rank = b * a
      rw [← Matrix.rank_transpose, hrankT]
    have htop : LinearMap.range Mκ.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
    exact LinearMap.range_eq_top.mp htop
  have hex_sub := exists_det_ne_zero_submatrix Mκ hMκ_surj
  let kcol : ℕ := Classical.choose hex_sub
  have hex_sub1 := Classical.choose_spec hex_sub
  have hkcol : kcol + b * a = b * a + b - 1 := Classical.choose hex_sub1
  have hex_sub2 := Classical.choose_spec hex_sub1
  let eCol0 : Fin kcol ⊕ Fin (b * a) ≃ Fin (b * a + b - 1) := Classical.choose hex_sub2
  have hdetκ : (Mκ.submatrix id (fun j : Fin (b * a) => eCol0 (Sum.inr j))).det ≠ 0 :=
    Classical.choose_spec hex_sub2
  have hk_eq : kcol = b - 1 := by omega
  let eCol : Fin (b - 1) ⊕ Fin (b * a) ≃ Fin (b * a + b - 1) :=
    (Equiv.sumCongr (finCongr hk_eq.symm) (Equiv.refl _)).trans eCol0
  let M_sub : Matrix (Fin (b * a)) (Fin (b * a)) L :=
    fun i j => MvPolynomial.aeval gL (Wmat a b (eCol (Sum.inr j)) (r₀.succAbove i))
  have hM_unit : IsUnit M_sub.det := by
    have hres_det : res M_sub.det ≠ 0 := by
      rw [RingHom.map_det]
      have hmat : res.mapMatrix M_sub = Mκ.submatrix id (fun j => eCol0 (Sum.inr j)) := by
        ext i j
        simp only [M_sub, Mκ, eCol, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
        exact haeval_res _
      rw [hmat]
      exact hdetκ
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hres_det
  let φL : (Fin (b * a + b - 1) → L) →ₗ[L] (Fin (b * a + 1) → L) :=
    (Matrix.of (fun r m => MvPolynomial.aeval gL (Wmat a b m r))).mulVecLin
  let θL : (Fin (b * a + 1) → L) →ₗ[L] L :=
    { toFun := fun v => ∑ r : Fin (b * a + 1), cL r * v r
      map_add' := fun v₁ v₂ => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t v => by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring }
  have hθ_comp_φ : ∀ u, θL (φL u) = 0 := by
    intro u
    dsimp [θL, φL, cL]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hsyz := congrArg (MvPolynomial.aeval gL) (Wmat_mul_cStd a b m)
    rw [map_sum, map_zero] at hsyz
    calc ∑ r : Fin (b * a + 1), MvPolynomial.aeval gL (cStd a b r) *
            (MvPolynomial.aeval gL (Wmat a b m r) * u m)
        = (∑ r : Fin (b * a + 1), MvPolynomial.aeval gL (Wmat a b m r) *
            MvPolynomial.aeval gL (cStd a b r)) * u m := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = 0 * u m := by rw [← hsyz]; congr 1; refine Finset.sum_congr rfl fun r _ => (map_mul _ _ _).symm
      _ = 0 := zero_mul _
  let M_left : Matrix (Fin (b * a)) (Fin (b - 1)) L :=
    fun i j => MvPolynomial.aeval gL (Wmat a b (eCol (Sum.inl j)) (r₀.succAbove i))
  let M_inv : Matrix (Fin (b * a)) (Fin (b * a)) L := M_sub⁻¹
  have hM_mul_inv : M_sub * M_inv = 1 := Matrix.mul_nonsing_inv M_sub hM_unit
  have hM_inv_mul : M_inv * M_sub = 1 := Matrix.nonsing_inv_mul M_sub hM_unit
  let c₀_inv : L := (hc_unit.unit⁻¹ : Lˣ)
  have hc₀_mul : cL r₀ * c₀_inv = 1 := hc_unit.mul_val_inv
  have hφ_rest : ∀ u i, φL u (r₀.succAbove i) =
      M_left.mulVec (fun j => u (eCol (Sum.inl j))) i +
      M_sub.mulVec (fun j => u (eCol (Sum.inr j))) i := by
    intro u i
    change ∑ m : Fin (b * a + b - 1), MvPolynomial.aeval gL (Wmat a b m (r₀.succAbove i)) * u m = _
    rw [← Equiv.sum_comp eCol, Fintype.sum_sum_type]
    rfl
  have hzero_of_rest_and_θ : ∀ w : Fin (b * a + 1) → L,
      θL w = 0 → (∀ i : Fin (b * a), w (r₀.succAbove i) = 0) → w = 0 := by
    intro w hθw hrest
    funext r
    refine Fin.succAboveCases r₀ ?_ ?_ r
    · have h1 := hθw
      dsimp [θL] at h1
      rw [Fin.sum_univ_succAbove _ r₀] at h1
      have hsum0 : (∑ i : Fin (b * a), cL (r₀.succAbove i) * w (r₀.succAbove i)) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hrest i, mul_zero]
      rw [hsum0, add_zero] at h1
      calc w r₀ = 1 * w r₀ := (one_mul _).symm
        _ = (c₀_inv * cL r₀) * w r₀ := by rw [mul_comm c₀_inv, hc₀_mul]
        _ = c₀_inv * (cL r₀ * w r₀) := by ring
        _ = 0 := by rw [h1, mul_zero]
    · exact hrest
  let splitVec : (Fin (b - 1) → L) → (Fin (b * a) → L) → (Fin (b * a + b - 1) → L) :=
    fun uL uR m => Sum.elim uL uR (eCol.symm m)
  let p1 : (Fin (b * a + b - 1) → L) →ₗ[L] (Fin (b - 1) → L) :=
    { toFun := fun u j => u (eCol (Sum.inl j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let i1 : (Fin (b - 1) → L) →ₗ[L] (Fin (b * a + b - 1) → L) :=
    { toFun := fun u => splitVec u (-(M_inv.mulVec (M_left.mulVec u)))
      map_add' := fun u₁ u₂ => by
        funext m; dsimp [splitVec]
        cases eCol.symm m with
        | inl j => rfl
        | inr j =>
          simp only [Sum.elim_inr, Matrix.mulVec_add, Pi.neg_apply, Pi.add_apply]
          ring
      map_smul' := fun t u => by
        funext m; dsimp [splitVec]
        cases eCol.symm m with
        | inl j => rfl
        | inr j =>
          simp only [Sum.elim_inr, Matrix.mulVec_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
          ring }
  let i0 : L →ₗ[L] (Fin (b * a + 1) → L) :=
    { toFun := fun t => (t * c₀_inv) • Pi.single r₀ (1 : L)
      map_add' := fun t₁ t₂ => by simp [add_mul, add_smul]
      map_smul' := fun s t => by simp [mul_assoc, mul_smul] }
  let h : (Fin (b * a + 1) → L) →ₗ[L] (Fin (b * a + b - 1) → L) :=
    { toFun := fun v => splitVec 0 (M_inv.mulVec (fun i => (v - i0 (θL v)) (r₀.succAbove i)))
      map_add' := fun v₁ v₂ => by
        funext m; dsimp [splitVec]
        cases eCol.symm m with
        | inl j => simp
        | inr j =>
          simp only [Sum.elim_inr]
          have hsub : (fun i => v₁ (r₀.succAbove i) + v₂ (r₀.succAbove i) -
                i0 (θL (v₁ + v₂)) (r₀.succAbove i)) =
              (fun i => v₁ (r₀.succAbove i) - i0 (θL v₁) (r₀.succAbove i)) +
              (fun i => v₂ (r₀.succAbove i) - i0 (θL v₂) (r₀.succAbove i)) := by
            funext i; simp only [map_add, Pi.add_apply]; ring
          rw [hsub, Matrix.mulVec_add]; rfl
      map_smul' := fun t v => by
        funext m; dsimp [splitVec]
        cases eCol.symm m with
        | inl j => simp
        | inr j =>
          simp only [Sum.elim_inr]
          have hsub : (fun i => t * v (r₀.succAbove i) - i0 (θL (t • v)) (r₀.succAbove i)) =
              t • (fun i => v (r₀.succAbove i) - i0 (θL v) (r₀.succAbove i)) := by
            funext i
            rw [map_smul, map_smul]
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          rw [hsub, Matrix.mulVec_smul]; rfl }
  have hp0_comp_i0 : ∀ t, θL (i0 t) = t := by
    intro t
    dsimp [θL, i0]
    rw [Finset.sum_eq_single r₀]
    · simp only [Pi.single_eq_same]
      calc cL r₀ * (t * c₀_inv * 1) = t * (cL r₀ * c₀_inv) := by ring
        _ = t := by rw [hc₀_mul, mul_one]
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  refine
    { φL := φL
      θL := θL
      r₀ := r₀
      hc_unit := hc_unit
      eCol := eCol
      M_sub := M_sub
      hM_sub_eq := fun _ _ => rfl
      hM_unit := hM_unit
      p1 := p1
      i1 := i1
      p0 := θL
      i0 := i0
      h := h
      hp0_eq := rfl
      hφ_def := fun _ _ => rfl
      hθ_def := fun _ => rfl
      hθ_comp_φ := hθ_comp_φ
      hφ_comp_i1 := fun u => by
        apply hzero_of_rest_and_θ _ (hθ_comp_φ _)
        intro i
        rw [hφ_rest]
        have hL_eq : (fun j => i1 u (eCol (Sum.inl j))) = u := by
          funext j; simp [i1, splitVec]
        have hR_eq : (fun j => i1 u (eCol (Sum.inr j))) = -(M_inv.mulVec (M_left.mulVec u)) := by
          funext j; simp [i1, splitVec]
        rw [hL_eq, hR_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
        simp
      hp1_comp_i1 := fun u => by funext j; simp [p1, i1, splitVec]
      hp0_comp_i0 := hp0_comp_i0
      hhomotopy_neg1 := fun u => by
        funext m
        have hrest_eq : (fun i => (φL u - i0 (θL (φL u))) (r₀.succAbove i)) =
            M_left.mulVec (fun j => u (eCol (Sum.inl j))) +
            M_sub.mulVec (fun j => u (eCol (Sum.inr j))) := by
          funext i
          rw [hθ_comp_φ, map_zero, sub_zero, hφ_rest]
          rfl
        have hmul : M_inv.mulVec (fun i => (φL u - i0 (θL (φL u))) (r₀.succAbove i)) =
            M_inv.mulVec (M_left.mulVec (fun j => u (eCol (Sum.inl j)))) +
            (fun j => u (eCol (Sum.inr j))) := by
          rw [hrest_eq, Matrix.mulVec_add]
          congr 1
          rw [Matrix.mulVec_mulVec, hM_inv_mul, Matrix.one_mulVec]
        simp only [Pi.add_apply, h, i1, p1, LinearMap.coe_mk, AddHom.coe_mk, splitVec, hmul]
        cases he : eCol.symm m with
        | inl j =>
          have hm : m = eCol (Sum.inl j) := (Equiv.symm_apply_eq eCol).mp he
          subst hm; simp
        | inr j =>
          have hm : m = eCol (Sum.inr j) := (Equiv.symm_apply_eq eCol).mp he
          subst hm; simp
      hhomotopy_0 := fun v => by
        have hdiff : φL (h v) - (v - i0 (θL v)) = 0 := by
          apply hzero_of_rest_and_θ
          · rw [map_sub, map_sub, hθ_comp_φ, hp0_comp_i0]; ring
          · intro i
            rw [Pi.sub_apply, hφ_rest]
            have hL0 : (fun j => h v (eCol (Sum.inl j))) = 0 := by
              funext j; simp [h, splitVec]
            have hR : (fun j => h v (eCol (Sum.inr j))) =
                M_inv.mulVec (fun i' => (v - i0 (θL v)) (r₀.succAbove i')) := by
              funext j; simp [h, splitVec]
            rw [hL0, Matrix.mulVec_zero, hR, Matrix.mulVec_mulVec, hM_mul_inv, Matrix.one_mulVec]
            simp
        have := sub_eq_zero.mp hdiff
        rw [this]; abel }
end LocalSplitting

section LocalQisAndHomotopyTransfer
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
noncomputable def ofLocalSplitting {a b : ℕ} {g : Fin (b + 1) → L}
    (D : LocalSplittingData a b L g) :
    SplitModelData L (Fin (b * a + b - 1)) (Fin (b * a + 1)) (Fin (b - 1)) Unit
      (fun r m => MvPolynomial.aeval g (Wmat a b m r)) where
  pE := LinearMap.toMatrix' D.p1
  iE := LinearMap.toMatrix' D.i1
  pV := fun _ r => D.p0 (Pi.single r 1)
  iV := fun r _ => D.i0 1 r
  H := LinearMap.toMatrix' D.h
  hp := by
    ext _ m
    change ∑ r : Fin (b * a + 1), D.p0 (Pi.single r 1) * MvPolynomial.aeval g (Wmat a b m r) = 0
    have hφ : D.φL (Pi.single m 1) = fun r => MvPolynomial.aeval g (Wmat a b m r) := by
      funext r; rw [D.hφ_def, Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ m) h
    have h0 := D.hθ_comp_φ (Pi.single m 1)
    rw [← D.hp0_eq, hφ] at h0
    have hsum : (fun r => MvPolynomial.aeval g (Wmat a b m r)) =
        ∑ r : Fin (b * a + 1), MvPolynomial.aeval g (Wmat a b m r) • Pi.single r (1 : L) := by
      funext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
      · simp
      · intro r' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ r) h
    rw [hsum, map_sum] at h0
    simpa [map_smul, smul_eq_mul, mul_comm] using h0
  hi := by
    ext r j
    change ∑ m : Fin (b * a + b - 1),
      MvPolynomial.aeval g (Wmat a b m r) * D.i1 (Pi.single j 1) m = 0
    rw [← D.hφ_def]
    exact congrFun (D.hφ_comp_i1 (Pi.single j 1)) r
  hpiE := by
    rw [← LinearMap.toMatrix'_comp]
    have hcomp : D.p1.comp D.i1 = LinearMap.id := LinearMap.ext D.hp1_comp_i1
    rw [hcomp, LinearMap.toMatrix'_id]
  hpiV := by
    ext _ _
    change ∑ r : Fin (b * a + 1), D.p0 (Pi.single r 1) * D.i0 1 r = 1
    have hsum : D.i0 1 = ∑ r : Fin (b * a + 1), D.i0 1 r • Pi.single r (1 : L) := by
      funext r; rw [Finset.sum_apply, Finset.sum_eq_single r]
      · simp
      · intro r' _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ r) h
    have h1 := D.hp0_comp_i0 1
    rw [hsum, map_sum] at h1
    simpa [map_smul, smul_eq_mul, mul_comm] using h1
  hHE := by
    have hφmat : (fun r m => MvPolynomial.aeval g (Wmat a b m r)) = LinearMap.toMatrix' D.φL := by
      ext r m; simp only [LinearMap.toMatrix'_apply, D.hφ_def]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ m) h
    rw [hφmat, ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp, ← map_add]
    have h1 : D.h.comp D.φL + D.i1.comp D.p1 = LinearMap.id := LinearMap.ext D.hhomotopy_neg1
    rw [h1, LinearMap.toMatrix'_id]
  hHV := by
    ext r₁ r₂
    have h1 := congrFun (D.hhomotopy_0 (Pi.single r₂ 1)) r₁
    simp only [Pi.add_apply, D.hφ_def] at h1
    change (∑ m : Fin (b * a + b - 1), MvPolynomial.aeval g (Wmat a b m r₁) * D.h (Pi.single r₂ 1) m) +
      (∑ _ : Unit, D.i0 1 r₁ * D.p0 (Pi.single r₂ 1)) = (1 : Matrix (Fin (b * a + 1)) (Fin (b * a + 1)) L) r₁ r₂
    have hio : D.i0 (D.p0 (Pi.single r₂ 1)) r₁ = D.i0 1 r₁ * D.p0 (Pi.single r₂ 1) := by
      have : D.p0 (Pi.single r₂ 1) = D.p0 (Pi.single r₂ 1) • (1 : L) := by simp
      conv_lhs => rw [this, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_unique, one_smul, ← hio, h1]
    by_cases h : r₁ = r₂
    · subst h; simp
    · simp [Matrix.one_apply_ne h, Pi.single_eq_of_ne h]
end SplitModelData
end LocalQisAndHomotopyTransfer

lemma Wmat_eq_M_entry (a b : ℕ) (e : Fin ((b + 2) * a + b + 1)) (v : Fin ((b + 2) * a + 1)) :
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

end MO181518

theorem OMA.solution : OMA.R_mo_181518_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro a b ha k 𝔪 hmax
  dsimp only
  let m := b + 2
  let K := m * a
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let A := MO181518.AffRing m
  let L := Localization.AtPrime 𝔪
  let σ : R →ₐ[ℂ] L := (IsScalarTower.toAlgHom ℂ A L).comp (MvPolynomial.aeval (k.insertNth (α := fun _ => A) 1 MvPolynomial.X))
  let D := MO181518.buildLocalSplitting (a := a) (b := m) ha (by omega) k 𝔪
  let S := MO181518.SplitModelData.ofLocalSplitting D
  have hσ_eq : ∀ P : R, MvPolynomial.aeval (R := ℂ)
      (fun j => algebraMap A L (k.insertNth (α := fun _ => A) (1 : A) (fun i : Fin m => MvPolynomial.X i) j)) P = σ P := by
    intro P
    have hcomp : MvPolynomial.aeval (R := ℂ)
        (fun j => algebraMap A L (k.insertNth (α := fun _ => A) (1 : A) (fun i : Fin m => MvPolynomial.X i) j)) = σ := by
      apply MvPolynomial.algHom_ext; intro j
      simp [σ]; rfl
    exact congrArg (fun f => f P) hcomp
  have hW_eq : (fun (r : Fin (m * a + 1)) (m_1 : Fin (m * a + m - 1)) =>
      MvPolynomial.aeval (R := ℂ)
        (fun j => algebraMap A L (k.insertNth (α := fun _ => A) (1 : A) (fun i : Fin m => MvPolynomial.X i) j))
        (MO181518.Wmat a m m_1 r) : Matrix (Fin (m * a + 1)) (Fin (m * a + m - 1)) L) =
      (fun (v : Fin (K + 1)) (e : Fin (K + b + 1)) => let q := e.1 + 1 - v.1
        if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then σ (((m * v.1 : R) - K * q) * (MvPolynomial.X ⟨q, by omega⟩ : R)) else 0) := by
    refine Matrix.ext fun v e => ?_
    rw [hσ_eq, MO181518.Wmat_eq_M_entry a b e v]
    dsimp only; split_ifs with h
    · rfl
    · exact map_zero σ
  have hpV_eq : S.pV = (fun (_ : Unit) (v : Fin (K + 1)) =>
      σ (((∑ j : Fin (m + 1), Polynomial.C (MvPolynomial.X j : R) * Polynomial.X ^ j.1) ^ a).coeff v.1)) := by
    refine Matrix.ext fun _ v => ?_
    change D.p0 (Pi.single v 1) = _
    rw [D.hp0_eq, D.hθ_def, Finset.sum_eq_single v]
    · simp only [Pi.single_eq_same, mul_one]
      rw [hσ_eq]; rfl
    · intro r _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ v) h
  have hsub_eq : Matrix.submatrix (fun (v : Fin (K + 1)) (e : Fin (K + b + 1)) => let q := e.1 + 1 - v.1
      if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then σ (((m * v.1 : R) - K * q) * (MvPolynomial.X ⟨q, by omega⟩ : R)) else 0 :
      Matrix (Fin (K + 1)) (Fin (K + b + 1)) L) D.r₀.succAbove (D.eCol ∘ .inr) = D.M_sub := by
    refine Matrix.ext fun i j => ?_
    have h1 := congrFun (congrFun hW_eq (D.r₀.succAbove i)) (D.eCol (.inr j))
    exact h1.symm.trans (D.hM_sub_eq i j)
  have hcongr : ∀ {W₁ W₂ : Matrix (Fin (m * a + 1)) (Fin (m * a + m - 1)) L} {p₁ p₂ : Matrix Unit (Fin (m * a + 1)) L},
      W₁ = W₂ → p₁ = p₂ →
      (p₁ * W₁ = 0 ∧ W₁ * S.iE = 0 ∧ S.pE * S.iE = 1 ∧ p₁ * S.iV = 1 ∧ S.H * W₁ + S.iE * S.pE = 1 ∧ W₁ * S.H + S.iV * p₁ = 1) →
      (p₂ * W₂ = 0 ∧ W₂ * S.iE = 0 ∧ S.pE * S.iE = 1 ∧ p₂ * S.iV = 1 ∧ S.H * W₂ + S.iE * S.pE = 1 ∧ W₂ * S.H + S.iV * p₂ = 1) := by
    intro W₁ W₂ p₁ p₂ h1 h2; subst h1; subst h2; exact id
  have hall := hcongr hW_eq hpV_eq ⟨S.hp, S.hi, S.hpiE, S.hpiV, S.hHE, S.hHV⟩
  exact ⟨S.pE, S.iE, S.iV, S.H, D.eCol, D.r₀, hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1, hall.2.2.2.2.2,
    by rw [hsub_eq]; exact D.hM_unit⟩
