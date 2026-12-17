import OMAReductions.R_mo_181518_R1_H2_R1_H4_R1_H2_R1

open scoped BigOperators
open MvPolynomial

namespace MO181518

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
lemma mul_mem_Homog {b : ℕ} {m₁ m₂ : ℤ} {p q : MvPolynomial (Fin (b + 1)) ℂ}
    (hp : p ∈ Homog b m₁) (hq : q ∈ Homog b m₂) : p * q ∈ Homog b (m₁ + m₂) := by
  classical
  intro s hs
  have hcoeff : coeff s (p * q) ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_mul] at hcoeff
  obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
  have h1 := hp x.1 (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hxne))
  have h2 := hq x.2 (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hxne))
  have hsum : x.1 + x.2 = s := by simpa using hx
  have hsplit : (∑ i : Fin (b + 1), (s i : ℤ)) =
      (∑ i : Fin (b + 1), (x.1 i : ℤ)) + (∑ i : Fin (b + 1), (x.2 i : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := DFunLike.congr_fun hsum i
    simp only [Finsupp.add_apply] at hi
    rw [← hi]; push_cast; rfl
  omega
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
lemma cStd_zero (a b : ℕ) :
    cStd a b 0 = MvPolynomial.X (0 : Fin (b + 1)) ^ a := by
  dsimp [cStd]
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero,
      coeff_GPolyStd, dif_pos (Nat.zero_lt_succ b)]
  rfl
lemma cStd_last (a b : ℕ) :
    cStd a b (Fin.last (b * a)) = MvPolynomial.X (Fin.last b) ^ a := by
  dsimp [cStd]
  induction a with
  | zero => simp
  | succ a ih =>
    have hba : b * (a + 1) = b * a + b := Nat.mul_succ b a
    rw [pow_succ, Polynomial.coeff_mul, Finset.sum_eq_single (b * a, b)]
    · rw [ih, coeff_GPolyStd, dif_pos (Nat.lt_succ_self b), pow_succ]
      rfl
    · intro x hx hne
      have hsum : x.1 + x.2 = b * (a + 1) := by simpa using hx
      by_cases h1 : b * a < x.1
      · rw [GPolyStd_pow_coeff_gt a b x.1 h1, zero_mul]
      · by_cases h2 : b < x.2
        · rw [coeff_GPolyStd, dif_neg (by omega), mul_zero]
        · exfalso
          apply hne
          ext <;> dsimp <;> omega
    · intro hnot
      exfalso
      apply hnot
      simp [hba]
end StandardBinaryForm
section WronskianMatrix
noncomputable def Wmat (a b : ℕ) (m : Fin (b * a + b - 1)) (r : Fin (b * a + 1)) :
    MvPolynomial (Fin (b + 1)) ℂ :=
  if h : r.1 ≤ m.1 + 1 ∧ m.1 + 1 - r.1 ≤ b then
    (((b * r.1 : ℤ) - ((b * a) * (m.1 + 1 - r.1) : ℤ) : ℂ)) •
      MvPolynomial.X ⟨m.1 + 1 - r.1, Nat.lt_succ_of_le h.2⟩
  else 0
lemma Wmat_mem_Homog (a b : ℕ) (m : Fin (b * a + b - 1)) (r : Fin (b * a + 1)) :
    Wmat a b m r ∈ Homog b 1 := by
  dsimp [Wmat]
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    have hX : (MvPolynomial.X (⟨m.1 + 1 - r.1, Nat.lt_succ_of_le h.2⟩ : Fin (b + 1)) :
        MvPolynomial (Fin (b + 1)) ℂ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X ℂ _
    exact isHomogeneous_iff_mem_Homog.mp hX
  · exact Submodule.zero_mem _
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
lemma dual_homotopy_eq (r i : ℕ) (α : Module.Dual L (SymMod L E V r i)) :
    (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H r i).dualMap ((diffSym L φ r i).dualMap α) +
      (match i, α with
       | 0, _ => 0
       | i' + 1, α => (diffSym L φ r i').dualMap
           ((homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H r i').dualMap α)) =
    α - (mapSym L S.pE S.pV r i).dualMap ((mapSym L S.iE S.iV r i).dualMap α) := by
  apply LinearMap.ext; intro u
  have h := congrArg α (S.homotopy_eq r i u)
  cases i with
  | zero =>
    simp only [LinearMap.add_apply, LinearMap.dualMap_apply, LinearMap.zero_apply,
      LinearMap.sub_apply, add_zero] at h ⊢
    rw [map_sub] at h; exact h
  | succ i' =>
    simp only [LinearMap.add_apply, LinearMap.dualMap_apply, LinearMap.sub_apply] at h ⊢
    rw [map_add, map_sub] at h; exact h
end SplitModelData
end LocalQisAndHomotopyTransfer

section SymDualAndEval
variable (L : Type*) [CommRing L] [Algebra ℂ L]
def dotT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (u v : TMod L E V r i) : L :=
  ∑ f : TIdx E V r i, u f * v f
lemma dotT_add_left {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (u₁ u₂ v : TMod L E V r i) :
    dotT L (u₁ + u₂) v = dotT L u₁ v + dotT L u₂ v := by
  simp [dotT, add_mul, Finset.sum_add_distrib]
lemma dotT_add_right {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (u v₁ v₂ : TMod L E V r i) :
    dotT L u (v₁ + v₂) = dotT L u v₁ + dotT L u v₂ := by
  simp [dotT, mul_add, Finset.sum_add_distrib]
lemma dotT_smul_left {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (c : L) (u v : TMod L E V r i) :
    dotT L (c • u) v = c * dotT L u v := by
  simp only [dotT, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => by ring
lemma dotT_smul_right {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (c : L) (u v : TMod L E V r i) :
    dotT L u (c • v) = c * dotT L u v := by
  simp only [dotT, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => by ring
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
lemma dotT_reynoldsT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {r i : ℕ} (u v : TMod L E V r i) :
    dotT L (reynoldsT L E V r i u).1 v = dotT L u (reynoldsT L E V r i v).1 := by
  change dotT L (algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin r), permT L σ u) v =
    dotT L u (algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin r), permT L σ v)
  rw [dotT_smul_left, dotT_smul_right]
  congr 1
  simp only [dotT, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin r)))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact dotT_permT L σ⁻¹ u v
noncomputable def symDualEquiv (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (r i : ℕ) : SymMod L E V r i ≃ₗ[L] Module.Dual L (SymMod L E V r i) where
  toFun α :=
    { toFun := fun u => dotT L α.1 u.1
      map_add' := fun u₁ u₂ => dotT_add_right L α.1 u₁.1 u₂.1
      map_smul' := fun c u => by simpa [smul_eq_mul] using dotT_smul_right L c α.1 u.1 }
  invFun φ := reynoldsT L E V r i (fun f => φ (reynoldsT L E V r i (Pi.single f 1)))
  map_add' α₁ α₂ := by
    apply LinearMap.ext; intro u; exact dotT_add_left L α₁.1 α₂.1 u.1
  map_smul' c α := by
    apply LinearMap.ext; intro u
    simpa [smul_eq_mul] using dotT_smul_left L c α.1 u.1
  left_inv α := by
    have hfun : (fun f => dotT L α.1 (reynoldsT L E V r i (Pi.single f 1)).1) = α.1 := by
      funext f
      rw [← dotT_reynoldsT, reynoldsT_incl, dotT_single_right]
    change reynoldsT L E V r i (fun f => dotT L α.1 (reynoldsT L E V r i (Pi.single f 1)).1) = α
    rw [hfun, reynoldsT_incl]
  right_inv φ := by
    apply LinearMap.ext; intro u
    change dotT L (reynoldsT L E V r i (fun f => φ (reynoldsT L E V r i (Pi.single f 1)))).1 u.1 = φ u
    rw [dotT_reynoldsT, reynoldsT_incl]
    dsimp [dotT]
    have hlin : (∑ f : TIdx E V r i, φ (reynoldsT L E V r i (Pi.single f 1)) * u.1 f) =
        φ (reynoldsT L E V r i (∑ f : TIdx E V r i, u.1 f • Pi.single f 1)) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rw [hlin]
    have hu : (∑ f : TIdx E V r i, u.1 f • Pi.single f (1 : L)) = u.1 := by
      funext g
      rw [Finset.sum_apply, Finset.sum_eq_single g]
      · simp
      · intro f _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ g) h
    rw [hu, reynoldsT_incl]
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
lemma symDualEquiv_diffSymDual {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) (w : SymMod L E V r i) :
    symDualEquiv L E V r (i + 1) (diffSymDual L φ r i w) =
      (diffSym L φ r i).dualMap (symDualEquiv L E V r i w) := by
  apply LinearMap.ext; intro u
  change dotT L (diffTDual L φ r i w.1) u.1 = dotT L w.1 (diffT L φ r i u.1)
  rw [dotT_comm, ← dotT_diffTDual, dotT_comm]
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
section SymGradedSection
lemma permT_mapRing {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    {E V : Type} {r i : ℕ} (σ : Equiv.Perm (Fin r)) (u : TMod R E V r i) (f : TIdx E V r i) :
    permT S σ (fun g => ψ (u g)) f = ψ (permT R σ u f) := by
  dsimp [permT]
  rw [map_mul]
  congr 1
  rcases Int.units_eq_one_or (koszulSignSet σ⁻¹ (leftPos f.1) f.2) with h | h
  · rw [h, unitSign_one, unitSign_one, map_one]
  · rw [h, unitSign_neg_one, unitSign_neg_one, map_neg, map_one]
end SymGradedSection

section ChartAndGradedOps
abbrev EIdx (a b : ℕ) := Fin (b * a + b - 1)
abbrev VIdx (a b : ℕ) := Fin (b * a + 1)
end ChartAndGradedOps

section PairingCore
variable (L : Type*) [CommRing L]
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
section DetGenerator
noncomputable def divByX0Pow {b : ℕ} (a : ℕ) (p : MvPolynomial (Fin (b + 1)) ℂ) :
    MvPolynomial (Fin (b + 1)) ℂ :=
  ∑ μ ∈ p.support, MvPolynomial.monomial (μ - Finsupp.single 0 a) (p.coeff μ)
lemma X0_pow_mul_divByX0Pow {b : ℕ} (a : ℕ) (p : MvPolynomial (Fin (b + 1)) ℂ)
    (hdiv : ∀ μ ∈ p.support, a ≤ μ 0) :
    (MvPolynomial.X (0 : Fin (b + 1))) ^ a * divByX0Pow a p = p := by
  dsimp only [divByX0Pow]
  rw [Finset.mul_sum]
  conv_rhs => rw [p.as_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
  apply congrArg (fun e => MvPolynomial.monomial e (p.coeff μ))
  ext j
  by_cases hj : j = 0
  · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_eq_same]; have := hdiv μ hμ; omega
  · simp only [Finsupp.add_apply, Finsupp.tsub_apply,
      Finsupp.single_apply, if_neg (Ne.symm hj), zero_add, Nat.sub_zero]
lemma divByX0Pow_mem_Homog {b : ℕ} (a d : ℕ) (p : MvPolynomial (Fin (b + 1)) ℂ)
    (hp : p ∈ Homog b (d : ℤ)) (hdiv : ∀ μ ∈ p.support, a ≤ μ 0) :
    divByX0Pow a p ∈ Homog b ((d : ℤ) - (a : ℤ)) := by
  by_cases had : a ≤ d
  · have heq : ((d : ℤ) - (a : ℤ)) = ((d - a : ℕ) : ℤ) := by omega
    rw [heq, ← isHomogeneous_iff_mem_Homog]
    have hpH : p.IsHomogeneous d := isHomogeneous_iff_mem_Homog.mpr hp
    dsimp only [divByX0Pow]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    intro m hm
    rw [MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with hmeq
    · subst hmeq
      have hdeg := hpH (MvPolynomial.mem_support_iff.mp hμ)
      have hsum : (μ.sum fun _ k => k) = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
      have h0 : a ≤ μ 0 := hdiv μ hμ
      have hadd : (μ - Finsupp.single 0 a) + Finsupp.single 0 a = μ := by
        ext j; by_cases hj : j = 0
        · subst hj; simp only [Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_eq_same]; omega
        · simp only [Finsupp.add_apply, Finsupp.tsub_apply,
            Finsupp.single_apply, if_neg (Ne.symm hj), add_zero, Nat.sub_zero]
      have hs := Finsupp.sum_add_index' (f := μ - Finsupp.single 0 a) (g := Finsupp.single 0 a)
        (h := fun (_ : Fin (b + 1)) (k : ℕ) => k) (fun _ => rfl) (fun _ _ _ => rfl)
      rw [hadd, hsum, Finsupp.sum_single_index rfl] at hs
      have : ((μ - Finsupp.single 0 a).sum fun _ k => k) = d - a := by omega
      simpa [Finsupp.weight_apply, Finsupp.sum, Finsupp.tsub_apply] using this
    · exact absurd rfl hm
  · 
    have hp0 : p = 0 := by
      by_contra hne
      obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hne
      have hpH : p.IsHomogeneous d := isHomogeneous_iff_mem_Homog.mpr hp
      have hdeg := hpH (MvPolynomial.mem_support_iff.mp hμ)
      have hsum : (μ.sum fun _ k => k) = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
      have hle : μ 0 ≤ μ.sum (fun _ k => k) := by
        by_cases h0 : (0 : Fin (b + 1)) ∈ μ.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
        · simp [Finsupp.notMem_support_iff.mp h0]
      have := hdiv μ hμ
      omega
    rw [hp0]; simp [divByX0Pow]
def topEOf {a b : ℕ} (f : TIdx (EIdx a b) (VIdx a b) (b - 1) (b - 1)) : Fin (b - 1) → EIdx a b :=
  fun t => match hf : f.1 t with
  | Sum.inl e => e
  | Sum.inr _ =>
    have hlt : (leftPos f.1).card < Fintype.card (Fin (b - 1)) :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => by
          have ht : t ∈ leftPos f.1 := h ▸ Finset.mem_univ t
          simp [leftPos, hf] at ht⟩)
    (by rw [Fintype.card_fin, f.2] at hlt; omega : False).elim
lemma topEOf_spec {a b : ℕ} (f : TIdx (EIdx a b) (VIdx a b) (b - 1) (b - 1)) (t : Fin (b - 1)) :
    f.1 t = Sum.inl (topEOf f t) := by
  dsimp only [topEOf]; split
  · rename_i e hf; exact hf
  · rename_i _ hf
    have hlt : (leftPos f.1).card < Fintype.card (Fin (b - 1)) :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => by
          have ht : t ∈ leftPos f.1 := h ▸ Finset.mem_univ t
          simp [leftPos, hf] at ht⟩)
    rw [Fintype.card_fin, f.2] at hlt; omega
def canonESplit (a b : ℕ) (hb : 2 ≤ b) : Fin (b - 1) ⊕ Fin (b * a) ≃ EIdx a b :=
  finSumFinEquiv.trans (finCongr (by omega))
noncomputable def compEmb {a b : ℕ} (hb : 2 ≤ b) (e : Fin (b - 1) → EIdx a b)
    (he : Function.Injective e) : Fin (b * a) ↪o EIdx a b :=
  (Finset.univ.image e)ᶜ.orderEmbOfFin (by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ he, Finset.card_univ,
      Fintype.card_fin]; omega)
noncomputable def shufEquiv {a b : ℕ} (hb : 2 ≤ b) (e : Fin (b - 1) → EIdx a b)
    (he : Function.Injective e) : Fin (b - 1) ⊕ Fin (b * a) ≃ EIdx a b :=
  Equiv.ofBijective (Sum.elim e (compEmb hb e he))
    (by
      have hinj : Function.Injective (Sum.elim e (compEmb hb e he)) := by
        intro x y hxy
        cases x with
        | inl i =>
          cases y with
          | inl j => exact congrArg Sum.inl (he hxy)
          | inr j =>
            exfalso
            have hj := Finset.orderEmbOfFin_mem (Finset.univ.image e)ᶜ
              (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ he,
                Finset.card_univ, Fintype.card_fin]; omega) j
            rw [Finset.mem_compl] at hj
            dsimp only [Sum.elim_inl, Sum.elim_inr] at hxy
            exact hj (hxy ▸ Finset.mem_image_of_mem e (Finset.mem_univ i))
        | inr i =>
          cases y with
          | inl j =>
            exfalso
            have hi := Finset.orderEmbOfFin_mem (Finset.univ.image e)ᶜ
              (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ he,
                Finset.card_univ, Fintype.card_fin]; omega) i
            rw [Finset.mem_compl] at hi
            dsimp only [Sum.elim_inl, Sum.elim_inr] at hxy
            exact hi (hxy.symm ▸ Finset.mem_image_of_mem e (Finset.mem_univ j))
          | inr j => exact congrArg Sum.inr ((compEmb hb e he).injective hxy)
      have hcard : Fintype.card (Fin (b - 1) ⊕ Fin (b * a)) = Fintype.card (EIdx a b) := by
        simp only [Fintype.card_sum, Fintype.card_fin]; omega
      exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)
noncomputable def shufSign {a b : ℕ} (hb : 2 ≤ b) (e : Fin (b - 1) → EIdx a b)
    (he : Function.Injective e) : ℤˣ :=
  Equiv.Perm.sign ((canonESplit a b hb).symm.trans (shufEquiv hb e he))
noncomputable def minorMat {a b : ℕ} (hb : 2 ≤ b) (e : Fin (b - 1) → EIdx a b)
    (he : Function.Injective e) (r : Fin (b * a + 1)) :
    Matrix (Fin (b * a)) (Fin (b * a)) (MvPolynomial (Fin (b + 1)) ℂ) :=
  fun i j => Wmat a b (compEmb hb e he j) (r.succAbove i)
lemma cramer_minorMat {a b : ℕ} (hb : 2 ≤ b) (e : Fin (b - 1) → EIdx a b)
    (he : Function.Injective e) (r₁ r₂ : Fin (b * a + 1)) :
    cStd a b r₁ * ((-1 : MvPolynomial (Fin (b + 1)) ℂ) ^ (r₂ : ℕ) * (minorMat hb e he r₂).det) =
    cStd a b r₂ * ((-1 : MvPolynomial (Fin (b + 1)) ℂ) ^ (r₁ : ℕ) * (minorMat hb e he r₁).det) := by
  let R := MvPolynomial (Fin (b + 1)) ℂ
  let v : Fin (b * a + 1) → R := fun r =>
    (if r = r₂ then cStd a b r₁ else 0) - (if r = r₁ then cStd a b r₂ else 0)
  let B : Matrix (Fin (b * a + 1)) (Fin (b * a + 1)) R :=
    fun r => Fin.cases (v r) (fun j => Wmat a b (compEmb hb e he j) r)
  let E : Matrix (Fin (b * a + 1)) (Fin (b * a + 1)) R :=
    Fin.cases (cStd a b) (fun i r => if r = i.succ then 1 else 0)
  have hE_det : E.det = cStd a b 0 := by
    have htri : E.BlockTriangular id := by
      intro r s
      refine Fin.cases ?_ ?_ r
      · intro hrs; exfalso; exact not_lt_of_ge (Fin.zero_le s) hrs
      · intro i hrs
        dsimp only [id] at hrs
        change (if s = i.succ then (1 : R) else 0) = 0
        rw [if_neg (ne_of_lt hrs)]
    rw [Matrix.det_of_isUpperTriangular htri, Fin.prod_univ_succ]
    have hrest : (∏ i : Fin (b * a), E i.succ i.succ) = 1 :=
      Finset.prod_eq_one fun i _ => by simp [E]
    rw [hrest, mul_one]; rfl
  have hEB_row0 : ∀ j : Fin (b * a + 1), (E * B) 0 j = 0 := fun j => by
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ ?_ j
    · change ∑ r : Fin (b * a + 1), cStd a b r *
        ((if r = r₂ then cStd a b r₁ else 0) - (if r = r₁ then cStd a b r₂ else 0)) = 0
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    · intro k
      change ∑ r : Fin (b * a + 1), cStd a b r * Wmat a b (compEmb hb e he k) r = 0
      have hsyz := Wmat_mul_cStd a b (compEmb hb e he k)
      calc ∑ r : Fin (b * a + 1), cStd a b r * Wmat a b (compEmb hb e he k) r
          = ∑ r : Fin (b * a + 1), Wmat a b (compEmb hb e he k) r * cStd a b r :=
            Finset.sum_congr rfl fun r _ => mul_comm _ _
        _ = 0 := hsyz
  have hEB_det0 : (E * B).det = 0 := Matrix.det_eq_zero_of_row_eq_zero 0 hEB_row0
  rw [Matrix.det_mul, hE_det] at hEB_det0
  have hc0_ne : cStd a b 0 ≠ 0 := by
    rw [cStd_zero]; exact pow_ne_zero a (MvPolynomial.X_ne_zero 0)
  have hB_det0 : B.det = 0 := (mul_eq_zero.mp hEB_det0).resolve_left hc0_ne
  rw [Matrix.det_succ_column_zero] at hB_det0
  have hsub_eq : ∀ r : Fin (b * a + 1),
      (B.submatrix r.succAbove Fin.succ).det = (minorMat hb e he r).det := fun r => by
    congr 1
  simp_rw [hsub_eq] at hB_det0
  have hexp : (∑ r : Fin (b * a + 1),
      (-1 : R) ^ (r : ℕ) * B r 0 * (minorMat hb e he r).det) =
      cStd a b r₁ * ((-1 : R) ^ (r₂ : ℕ) * (minorMat hb e he r₂).det) -
      cStd a b r₂ * ((-1 : R) ^ (r₁ : ℕ) * (minorMat hb e he r₁).det) := by
    have hB0 : ∀ r : Fin (b * a + 1), B r 0 = v r := fun _ => rfl
    simp only [hB0, v, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hexp] at hB_det0
  exact sub_eq_zero.mp hB_det0
lemma minorMat_zero_divByX0Pow {a b : ℕ} (hb : 2 ≤ b) (e : Fin (b - 1) → EIdx a b)
    (he : Function.Injective e) :
    ∀ μ ∈ (minorMat hb e he 0).det.support, a ≤ μ 0 := by
  intro μ hμ
  have hcr := cramer_minorMat hb e he 0 (Fin.last (b * a))
  rw [cStd_zero, cStd_last] at hcr
  simp only [Fin.val_zero, pow_zero, one_mul] at hcr
  have hcoeff := congrArg (MvPolynomial.coeff (μ + Finsupp.single (Fin.last b) a)) hcr
  have h0ne : (0 : Fin (b + 1)) ≠ Fin.last b := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hR : MvPolynomial.coeff (μ + Finsupp.single (Fin.last b) a)
      (MvPolynomial.X (Fin.last b) ^ a * (minorMat hb e he 0).det) =
      (minorMat hb e he 0).det.coeff μ := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    have hle : Finsupp.single (Fin.last b) a ≤ μ + Finsupp.single (Fin.last b) a := le_add_self
    rw [if_pos hle, add_tsub_cancel_right, one_mul]
  rw [hR] at hcoeff
  by_contra hlt
  have hlt' : μ 0 < a := not_le.mp hlt
  have hL0 : MvPolynomial.coeff (μ + Finsupp.single (Fin.last b) a)
      (MvPolynomial.X (0 : Fin (b + 1)) ^ a *
        ((-1 : MvPolynomial (Fin (b + 1)) ℂ) ^ (Fin.last (b * a) : ℕ) *
          (minorMat hb e he (Fin.last (b * a))).det)) = 0 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    have hnotle : ¬ (Finsupp.single (0 : Fin (b + 1)) a ≤ μ + Finsupp.single (Fin.last b) a) := by
      intro hle
      have h0 := hle 0
      simp only [Finsupp.single_eq_same, Finsupp.coe_add, Pi.add_apply,
        Finsupp.single_apply, if_neg h0ne.symm, add_zero] at h0
      omega
    rw [if_neg hnotle]
  rw [hL0] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hμ) hcoeff.symm
noncomputable def ηPoly (a b : ℕ) (hb : 2 ≤ b)
    (f : TIdx (EIdx a b) (VIdx a b) (b - 1) (b - 1)) : MvPolynomial (Fin (b + 1)) ℂ :=
  if he : Function.Injective (topEOf f) then
    unitSign (MvPolynomial (Fin (b + 1)) ℂ) (shufSign hb (topEOf f) he) *
      divByX0Pow a (minorMat hb (topEOf f) he 0).det
  else 0
lemma cStd_mul_ηPoly {a b : ℕ} (hb : 2 ≤ b)
    (f : TIdx (EIdx a b) (VIdx a b) (b - 1) (b - 1))
    (he : Function.Injective (topEOf f)) (r : Fin (b * a + 1)) :
    cStd a b r * ηPoly a b hb f =
      unitSign (MvPolynomial (Fin (b + 1)) ℂ) (shufSign hb (topEOf f) he) *
        ((-1 : MvPolynomial (Fin (b + 1)) ℂ) ^ (r : ℕ) * (minorMat hb (topEOf f) he r).det) := by
  dsimp only [ηPoly]
  rw [dif_pos he]
  have hc0_ne : cStd a b 0 ≠ 0 := by rw [cStd_zero]; exact pow_ne_zero a (MvPolynomial.X_ne_zero 0)
  apply mul_left_cancel₀ hc0_ne
  have hdiv := X0_pow_mul_divByX0Pow a (minorMat hb (topEOf f) he 0).det (minorMat_zero_divByX0Pow hb (topEOf f) he)
  rw [← cStd_zero a b] at hdiv
  have hcr := cramer_minorMat hb (topEOf f) he 0 r
  simp only [Fin.val_zero, pow_zero, one_mul] at hcr
  calc cStd a b 0 * (cStd a b r * (unitSign _ (shufSign hb (topEOf f) he) * divByX0Pow a (minorMat hb (topEOf f) he 0).det))
      = unitSign _ (shufSign hb (topEOf f) he) * (cStd a b r * (cStd a b 0 * divByX0Pow a (minorMat hb (topEOf f) he 0).det)) := by ring
    _ = unitSign _ (shufSign hb (topEOf f) he) * (cStd a b r * (minorMat hb (topEOf f) he 0).det) := by rw [hdiv]
    _ = unitSign _ (shufSign hb (topEOf f) he) * (cStd a b 0 * ((-1) ^ (r : ℕ) * (minorMat hb (topEOf f) he r).det)) := by rw [← hcr]
    _ = cStd a b 0 * (unitSign _ (shufSign hb (topEOf f) he) * ((-1) ^ (r : ℕ) * (minorMat hb (topEOf f) he r).det)) := by ring
lemma ηPoly_mem_Homog {a b : ℕ} (hb : 2 ≤ b)
    (f : TIdx (EIdx a b) (VIdx a b) (b - 1) (b - 1)) :
    ηPoly a b hb f ∈ Homog b (((b - 1) * a : ℕ) : ℤ) := by
  dsimp only [ηPoly]
  split_ifs with he
  · have hdet_mem : (minorMat hb (topEOf f) he 0).det ∈ Homog b ((b * a : ℕ) : ℤ) := by
      rw [Matrix.det_apply]
      refine Submodule.sum_mem _ fun σ _ => ?_
      have hprod : (∏ i : Fin (b * a), minorMat hb (topEOf f) he 0 (σ i) i) ∈ Homog b ((b * a : ℕ) : ℤ) := by
        have hgen : ∀ (S : Finset (Fin (b * a))),
            (∏ i ∈ S, minorMat hb (topEOf f) he 0 (σ i) i) ∈ Homog b (S.card : ℤ) := by
          intro S
          induction S using Finset.induction_on with
          | empty =>
            simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero]
            exact isHomogeneous_iff_mem_Homog.mp (MvPolynomial.isHomogeneous_one _ _)
          | @insert i S hi ih =>
            rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
            have hmul := mul_mem_Homog (Wmat_mem_Homog a b (compEmb hb (topEOf f) he i) ((0 : Fin (b * a + 1)).succAbove (σ i))) ih
            have hdeg : (1 : ℤ) + (S.card : ℤ) = ((S.card + 1 : ℕ) : ℤ) := by push_cast; ring
            exact hdeg ▸ hmul
        simpa using hgen Finset.univ
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · rw [h]; simpa using hprod
      · rw [h]; simpa using Submodule.neg_mem _ hprod
    have hdiv_mem := divByX0Pow_mem_Homog a (b * a) _ hdet_mem (minorMat_zero_divByX0Pow hb (topEOf f) he)
    have hdeg : ((b * a : ℕ) : ℤ) - (a : ℤ) = (((b - 1) * a : ℕ) : ℤ) := by
      have : b * a = (b - 1) * a + a := by
        calc b * a = ((b - 1) + 1) * a := by congr 1; omega
          _ = (b - 1) * a + a := by ring
      omega
    rw [hdeg] at hdiv_mem
    rcases Int.units_eq_one_or (shufSign hb (topEOf f) he) with h | h
    · rw [h, unitSign_one, one_mul]; exact hdiv_mem
    · rw [h, unitSign_neg_one, neg_one_mul]; exact Submodule.neg_mem _ hdiv_mem
  · exact Submodule.zero_mem _
noncomputable def ηSym (a b : ℕ) (hb : 2 ≤ b) :
    SymMod (MvPolynomial (Fin (b + 1)) ℂ) (EIdx a b) (VIdx a b) (b - 1) (b - 1) :=
  ⟨ηPoly a b hb, by
    intro σ; funext f
    dsimp only [permT, LinearMap.coe_mk, AddHom.coe_mk]
    have htop_left : leftPos f.1 = Finset.univ := Finset.eq_univ_of_card _ (by rw [Fintype.card_fin, f.2])
    have htop_eq : leftPos f.1 = leftPos (topIdx (b - 1)).1 := by
      rw [htop_left]; ext t; simp [leftPos, topIdx]
    have hks : koszulSignSet σ⁻¹ (leftPos f.1) f.2 = Equiv.Perm.sign σ⁻¹ := by
      have hgen : ∀ (S : Finset (Fin (b - 1))) (hS : S.card = b - 1), S = leftPos (topIdx (b - 1)).1 →
          koszulSignSet σ⁻¹ S hS = Equiv.Perm.sign σ⁻¹ := by
        intro S hS hEq; subst hEq; exact koszulSignSet_top σ⁻¹ hS
      exact hgen (leftPos f.1) f.2 htop_eq
    rw [hks, Equiv.Perm.sign_inv]
    have hte : topEOf (permAct σ⁻¹ f) = topEOf f ∘ σ := by
      funext t
      have h1 := topEOf_spec (permAct σ⁻¹ f) t
      have h2 := topEOf_spec f (σ t)
      change f.1 (σ t) = Sum.inl (topEOf (permAct σ⁻¹ f) t) at h1
      rw [h2] at h1; exact (Sum.inl.inj h1).symm
    by_cases he : Function.Injective (topEOf f)
    · have he' : Function.Injective (topEOf (permAct σ⁻¹ f)) := by
        rw [hte]; exact he.comp σ.injective
      dsimp only [ηPoly]
      rw [dif_pos he, dif_pos he']
      have himg : Finset.univ.image (topEOf (permAct σ⁻¹ f)) = Finset.univ.image (topEOf f) := by
        rw [hte]; ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨t, ht⟩ => ⟨σ t, ht⟩, fun ⟨t, ht⟩ => ⟨σ⁻¹ t, by simpa using ht⟩⟩
      have hcomp_eq : compEmb hb (topEOf (permAct σ⁻¹ f)) he' = compEmb hb (topEOf f) he := by
        have hgen : ∀ (S₁ S₂ : Finset (EIdx a b)) (h1 : S₁.card = b * a) (h2 : S₂.card = b * a),
            S₁ = S₂ → S₁.orderEmbOfFin h1 = S₂.orderEmbOfFin h2 := by
          intro S₁ S₂ h1 h2 hEq; subst hEq; rfl
        exact hgen _ _ _ _ (congrArg compl himg)
      have hminor_eq : minorMat hb (topEOf (permAct σ⁻¹ f)) he' 0 = minorMat hb (topEOf f) he 0 := by
        ext i j; simp only [minorMat, hcomp_eq]
      let τE : Equiv.Perm (EIdx a b) :=
        Equiv.permCongr (canonESplit a b hb) (Equiv.sumCongr σ (Equiv.refl (Fin (b * a))))
      have hshuf_eq : (canonESplit a b hb).symm.trans (shufEquiv hb (topEOf (permAct σ⁻¹ f)) he') =
          ((canonESplit a b hb).symm.trans (shufEquiv hb (topEOf f) he)) * τE := by
        apply Equiv.Perm.ext; intro x
        simp only [Equiv.Perm.mul_apply, Equiv.trans_apply, τE, Equiv.permCongr_apply]
        have h1 : (canonESplit a b hb).symm x = (canonESplit a b hb).symm x := rfl
        cases hx : (canonESplit a b hb).symm x with
        | inl t =>
          simp only [Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply]
          change topEOf (permAct σ⁻¹ f) t = topEOf f (σ t); rw [hte]; rfl
        | inr j =>
          simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, Equiv.symm_apply_apply]
          change compEmb hb (topEOf (permAct σ⁻¹ f)) he' j = compEmb hb (topEOf f) he j; rw [hcomp_eq]
      have hsgn_τE : Equiv.Perm.sign τE = Equiv.Perm.sign σ := by
        dsimp only [τE]
        rw [Equiv.Perm.sign_permCongr]
        change Equiv.Perm.sign (Equiv.sumCongr σ (1 : Equiv.Perm (Fin (b * a)))) = Equiv.Perm.sign σ
        rw [Equiv.Perm.sign_sumCongr, map_one, mul_one]
      have hshuf_sgn : shufSign hb (topEOf (permAct σ⁻¹ f)) he' =
          Equiv.Perm.sign σ * shufSign hb (topEOf f) he := by
        dsimp only [shufSign]
        rw [hshuf_eq, map_mul, hsgn_τE, mul_comm]
      rw [hminor_eq, hshuf_sgn, unitSign_mul, ← mul_assoc, ← mul_assoc, ← unitSign_mul,
        Int.units_mul_self, unitSign_one, one_mul]
    · have he' : ¬ Function.Injective (topEOf (permAct σ⁻¹ f)) := by
        intro h; apply he
        rw [hte] at h
        intro t₁ t₂ h12
        have := h (by simpa using h12 : (topEOf f ∘ σ) (σ⁻¹ t₁) = (topEOf f ∘ σ) (σ⁻¹ t₂))
        exact σ⁻¹.injective this
      dsimp only [ηPoly]
      rw [dif_neg he, dif_neg he', mul_zero]⟩
def castSymI {L : Type*} [CommRing L] {E V : Type} {r i₁ i₂ : ℕ} (h : i₁ = i₂)
    (u : SymMod L E V r i₁) : SymMod L E V r i₂ :=
  ⟨fun f => u.1 ⟨f.1, h ▸ f.2⟩, fun σ => by
    subst h; exact u.2 σ⟩
theorem diffSym_ηSym_eq_zero {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    diffSym (MvPolynomial (Fin (b + 1)) ℂ) (fun v e => Wmat a b e v) (b - 1) (b - 2)
      (castSymI (by omega : b - 1 = (b - 2) + 1) (ηSym a b hb)) = 0 := by
  let R := MvPolynomial (Fin (b + 1)) ℂ
  have hbm : b - 1 = (b - 2) + 1 := by omega
  apply Subtype.ext; funext g
  have hex_r : ∃ j₀ : Fin (b - 1), ¬ (g.1 j₀).isLeft = true := by
    by_contra hall; push Not at hall
    have huniv : leftPos g.1 = Finset.univ := by ext t; simp [leftPos, hall t]
    have hcard : (leftPos g.1).card = b - 1 := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    rw [g.2] at hcard; omega
  obtain ⟨j₀, hj₀⟩ := hex_r
  have hj₀_uniq : ∀ j : Fin (b - 1), j ≠ j₀ → (g.1 j).isLeft = true := by
    intro j hj
    by_contra hnot
    have hsub : leftPos g.1 ⊆ (Finset.univ.erase j₀).erase j := by
      intro t ht
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ t⟩⟩
      · intro h; subst h; exact hnot (Finset.mem_filter.mp ht).2
      · intro h; subst h; exact hj₀ (Finset.mem_filter.mp ht).2
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, g.2] at hle
    omega
  simp only [diffSym, diffT, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero, Pi.zero_apply]
  rw [Finset.sum_eq_single j₀]
  · split
    · rename_i _ hgs; exfalso; exact hj₀ (by simp [hgs])
    · rename_i s hgs
      refine mul_eq_zero_of_right _ ?_
      have hcast' : ∀ e : EIdx a b,
          (castSymI hbm (ηSym a b hb)).1 (updateLeft g j₀ (by rw [hgs]; simp) e) =
          ηPoly a b hb ⟨(updateLeft g j₀ (by rw [hgs]; simp) e).1, by
            have hc := (updateLeft g j₀ (by rw [hgs]; simp) e).2; omega⟩ :=
        fun _ => rfl
      simp_rw [hcast']
      let j₀' : Fin ((b - 2) + 1) := j₀.cast hbm
      let succJ : Fin (b - 2) → Fin (b - 1) := fun i => (j₀'.succAbove i).cast hbm.symm
      have hsuccJ_ne : ∀ i : Fin (b - 2), succJ i ≠ j₀ := fun i h =>
        Fin.succAbove_ne j₀' i (by simpa [succJ, j₀'] using congrArg (Fin.cast hbm) h)
      have hsuccJ_inj : Function.Injective succJ := fun i₁ i₂ h =>
        Fin.succAbove_right_injective (p := j₀') (by simpa [succJ] using congrArg (Fin.cast hbm) h)
      have hsuccJ_cases : ∀ {P : Fin (b - 1) → Prop}, P j₀ → (∀ i, P (succJ i)) → ∀ t, P t := by
        intro P h0 hs t
        by_cases ht : t = j₀
        · exact ht ▸ h0
        · have hne : t.cast hbm ≠ j₀' := fun h => ht (by simpa [j₀'] using congrArg (Fin.cast hbm.symm) h)
          obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
          have hti : t = succJ i := by simpa [succJ] using congrArg (Fin.cast hbm.symm) hi.symm
          exact hti ▸ hs i
      let eRest : Fin (b - 2) → EIdx a b := fun i =>
        match h : g.1 (succJ i) with
        | Sum.inl e => e
        | Sum.inr _ =>
          have hL := hj₀_uniq (succJ i) (hsuccJ_ne i)
          (by simp [h] at hL : False).elim
      by_cases hRest_inj : Function.Injective eRest
      · 
        let r₀ : Fin (b * a + 1) := if s = 0 then Fin.last (b * a) else 0
        have hr₀_ne_s : r₀ ≠ s := by
          dsimp only [r₀]; split_ifs with hs
          · subst hs; intro h
            have hpos : 0 < b * a := by nlinarith
            have hval : b * a = 0 := by simpa using congrArg Fin.val h
            omega
          · exact Ne.symm hs
        have hcr0_ne : cStd a b r₀ ≠ 0 := by
          dsimp only [r₀]; split_ifs
          · rw [cStd_last]; exact pow_ne_zero a (MvPolynomial.X_ne_zero _)
          · rw [cStd_zero]; exact pow_ne_zero a (MvPolynomial.X_ne_zero _)
        apply mul_left_cancel₀ hcr0_ne
        rw [mul_zero, Finset.mul_sum]
        have hUcard : (Finset.univ.image eRest)ᶜ.card = b * a + 1 := by
          rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hRest_inj,
            Finset.card_univ, Fintype.card_fin]; omega
        let uEmb : Fin (b * a + 1) ↪o EIdx a b := (Finset.univ.image eRest)ᶜ.orderEmbOfFin hUcard
        let C : Matrix (Fin (b * a + 1)) (Fin (b * a + 1)) R :=
          Fin.cases (fun q => Wmat a b (uEmb q) s) (fun i q => Wmat a b (uEmb q) (r₀.succAbove i))
        have hC_det0 : C.det = 0 := by
          obtain ⟨i₀, hi₀⟩ := Fin.exists_succAbove_eq hr₀_ne_s.symm
          exact Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i₀).symm (funext fun q => by
            simp only [C, Fin.cases_zero, Fin.cases_succ, hi₀])
        rw [Matrix.det_succ_row_zero] at hC_det0
        let fOf : EIdx a b → TIdx (EIdx a b) (VIdx a b) (b - 1) (b - 1) := fun e =>
          ⟨(updateLeft g j₀ (by rw [hgs]; simp) e).1, by
            have hc := (updateLeft g j₀ (by rw [hgs]; simp) e).2; omega⟩
        have htop_j0 : ∀ e, topEOf (fOf e) j₀ = e := fun e => by
          have := topEOf_spec (fOf e) j₀
          simp only [fOf, updateLeft, Function.update_self] at this
          exact (Sum.inl.inj this).symm
        have htop_rest : ∀ (e : EIdx a b) (i : Fin (b - 2)), topEOf (fOf e) (succJ i) = eRest i := fun e i => by
          have := topEOf_spec (fOf e) (succJ i)
          simp only [fOf, updateLeft, Function.update_of_ne (hsuccJ_ne i)] at this
          dsimp only [eRest]
          split
          · rename_i e' hh; rw [hh] at this; exact (Sum.inl.inj this).symm
          · rename_i _ hh; exfalso; have hL := hj₀_uniq (succJ i) (hsuccJ_ne i); simp [hh] at hL
        have hinj_iff : ∀ e : EIdx a b, Function.Injective (topEOf (fOf e)) ↔ e ∈ (Finset.univ.image eRest)ᶜ := fun e => by
          rw [Finset.mem_compl, Finset.mem_image]
          constructor
          · rintro hinj ⟨i, _, hi⟩
            have h1 := hinj (by rw [htop_rest e i, htop_j0 e, hi] : topEOf (fOf e) (succJ i) = topEOf (fOf e) j₀)
            exact hsuccJ_ne i h1
          · intro hnot t₁ t₂ h12
            refine hsuccJ_cases (P := fun t₁ => topEOf (fOf e) t₁ = topEOf (fOf e) t₂ → t₁ = t₂) ?_ ?_ t₁ h12
            · refine hsuccJ_cases (P := fun t₂ => topEOf (fOf e) j₀ = topEOf (fOf e) t₂ → j₀ = t₂) ?_ ?_ t₂
              · intro _; rfl
              · intro i h12; exfalso; rw [htop_j0, htop_rest] at h12; exact hnot ⟨i, Finset.mem_univ _, h12.symm⟩
            · intro i₁
              refine hsuccJ_cases (P := fun t₂ => topEOf (fOf e) (succJ i₁) = topEOf (fOf e) t₂ → succJ i₁ = t₂) ?_ ?_ t₂
              · intro h12; exfalso; rw [htop_j0, htop_rest] at h12; exact hnot ⟨i₁, Finset.mem_univ _, h12⟩
              · intro i₂ h12; rw [htop_rest, htop_rest] at h12; rw [hRest_inj h12]
        let eBase : Fin (b - 2) ⊕ Fin (b * a + 1) ≃ EIdx a b :=
          Equiv.ofBijective (Sum.elim eRest uEmb) (by
            have hinj : Function.Injective (Sum.elim eRest uEmb) := by
              intro x y hxy
              cases x with
              | inl i =>
                cases y with
                | inl j => exact congrArg Sum.inl (hRest_inj hxy)
                | inr j =>
                  exfalso
                  have hxy' : eRest i = uEmb j := hxy
                  have hj := Finset.orderEmbOfFin_mem (Finset.univ.image eRest)ᶜ hUcard j
                  rw [Finset.mem_compl] at hj
                  exact hj (hxy' ▸ Finset.mem_image_of_mem eRest (Finset.mem_univ i))
              | inr i =>
                cases y with
                | inl j =>
                  exfalso
                  have hxy' : uEmb i = eRest j := hxy
                  have hi := Finset.orderEmbOfFin_mem (Finset.univ.image eRest)ᶜ hUcard i
                  rw [Finset.mem_compl] at hi
                  exact hi (hxy'.symm ▸ Finset.mem_image_of_mem eRest (Finset.mem_univ j))
                | inr j => exact congrArg Sum.inr (uEmb.injective hxy)
            have hcard : Fintype.card (Fin (b - 2) ⊕ Fin (b * a + 1)) = Fintype.card (EIdx a b) := by
              simp only [Fintype.card_sum, Fintype.card_fin]; omega
            exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩)
        let π₀ : Fin (b - 1) ⊕ Fin (b * a) ≃ Fin (b - 2) ⊕ Fin (b * a + 1) :=
          { toFun := Sum.elim (fun t => Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl (t.cast hbm)) (fun k => Sum.inr k.succ)
            invFun := Sum.elim (fun i => Sum.inl (succJ i)) (Fin.cases (Sum.inl j₀) Sum.inr)
            left_inv := fun x => by
              cases x with
              | inl t =>
                refine hsuccJ_cases
                  (P := fun t => Sum.elim (fun i => Sum.inl (succJ i)) (Fin.cases (Sum.inl j₀) Sum.inr)
                    (Sum.elim (fun t => Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl (t.cast hbm))
                      (fun (k : Fin (b * a)) => Sum.inr k.succ) (Sum.inl t)) = Sum.inl t) ?_ ?_ t
                · change Sum.elim (fun i => Sum.inl (succJ i)) (Fin.cases (Sum.inl j₀) Sum.inr)
                    (Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl j₀') = Sum.inl j₀
                  simp
                · intro i
                  have hc : (succJ i).cast hbm = j₀'.succAbove i := by simp [succJ]
                  simp only [Sum.elim_inl, hc]
                  simp
              | inr k => simp
            right_inv := fun y => by
              cases y with
              | inl i =>
                have hc : (succJ i).cast hbm = j₀'.succAbove i := by simp [succJ]
                simp [hc]
              | inr q =>
                cases q using Fin.cases with
                | zero =>
                  change Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl j₀' = Sum.inr 0
                  simp
                | succ k => simp }
        let cycleQ : Fin (b * a + 1) → Equiv.Perm (Fin (b * a + 1)) := fun q =>
          Equiv.ofBijective (Fin.cases q q.succAbove) (by
            have hinj : Function.Injective (Fin.cases q q.succAbove) := by
              intro x y
              refine Fin.cases ?_ ?_ x <;> refine Fin.cases ?_ ?_ y
              · intro _; rfl
              · intro j hxy; exfalso; exact Fin.succAbove_ne q j hxy.symm
              · intro i hxy; exfalso; exact Fin.succAbove_ne q i hxy
              · intro i j hxy; exact congrArg Fin.succ (Fin.succAbove_right_injective hxy)
            exact Finite.injective_iff_bijective.mp hinj)
        have hcycleQ_sign : ∀ q : Fin (b * a + 1),
            unitSign R (Equiv.Perm.sign (cycleQ q)) = (-1 : R) ^ (q : ℕ) := fun q => by
          have hinv := koszulSignSet_eq_inv_parity (cycleQ q) (leftPos (topIdx (b * a + 1)).1) (topIdx (b * a + 1)).2
          rw [koszulSignSet_top] at hinv
          have huniv : ∀ x : Fin (b * a + 1), x ∈ leftPos (topIdx (b * a + 1)).1 := fun x => by simp [leftPos, topIdx]
          have hcard_inv : (Finset.univ.filter fun p : Fin (b * a + 1) × Fin (b * a + 1) =>
              p.1 < p.2 ∧ p.1 ∈ leftPos (topIdx (b * a + 1)).1 ∧ p.2 ∈ leftPos (topIdx (b * a + 1)).1 ∧
              cycleQ q p.2 < cycleQ q p.1).card = (q : ℕ) := by
            rw [← Finset.card_range (q : ℕ)]
            refine Finset.card_bij (fun p _ => p.2.1 - 1) ?_ ?_ ?_
            · intro ⟨x, y⟩ hp
              have h := (Finset.mem_filter.mp hp).2
              dsimp only at h
              have hx0 : x = 0 := by
                cases x using Fin.cases with
                | zero => rfl
                | succ i =>
                  cases y using Fin.cases with
                  | zero => exfalso; exact not_lt_of_ge (Fin.zero_le _) h.1
                  | succ j =>
                    exfalso
                    have hlt : i < j := Fin.succ_lt_succ_iff.mp h.1
                    have hc : q.succAbove j < q.succAbove i := h.2.2.2
                    exact not_lt_of_gt hc ((Fin.succAboveOrderEmb q).lt_iff_lt.mpr hlt)
              subst hx0
              cases y using Fin.cases with
              | zero => exfalso; exact not_lt_of_ge (Fin.zero_le _) h.1
              | succ j =>
                have hc : q.succAbove j < q := h.2.2.2
                have hjlt : (j : ℕ) < (q : ℕ) := by
                  by_contra hge
                  have hle : q ≤ j.castSucc := not_lt.mp hge
                  have hsq : q.succAbove j = j.succ := Fin.succAbove_of_le_castSucc q j hle
                  rw [hsq] at hc
                  have : (q : ℕ) < (j : ℕ) + 1 := Nat.lt_succ_of_le (not_lt.mp hge)
                  exact not_lt_of_gt hc this
                simp only [Fin.val_succ, Nat.add_sub_cancel, Finset.mem_range]
                exact hjlt
            · intro ⟨x₁, y₁⟩ hp1 ⟨x₂, y₂⟩ hp2 heq
              have h1 := (Finset.mem_filter.mp hp1).2
              have h2 := (Finset.mem_filter.mp hp2).2
              dsimp only at h1 h2
              have hx1 : x₁ = 0 := by
                cases x₁ using Fin.cases with
                | zero => rfl
                | succ i =>
                  cases y₁ using Fin.cases with
                  | zero => exfalso; exact not_lt_of_ge (Fin.zero_le _) h1.1
                  | succ j =>
                    exfalso
                    exact not_lt_of_gt h1.2.2.2 ((Fin.succAboveOrderEmb q).lt_iff_lt.mpr (Fin.succ_lt_succ_iff.mp h1.1))
              have hx2 : x₂ = 0 := by
                cases x₂ using Fin.cases with
                | zero => rfl
                | succ i =>
                  cases y₂ using Fin.cases with
                  | zero => exfalso; exact not_lt_of_ge (Fin.zero_le _) h2.1
                  | succ j =>
                    exfalso
                    exact not_lt_of_gt h2.2.2.2 ((Fin.succAboveOrderEmb q).lt_iff_lt.mpr (Fin.succ_lt_succ_iff.mp h2.1))
              have hy1 : 1 ≤ y₁.1 := Nat.pos_of_ne_zero fun h0 => by
                have hy : y₁ = 0 := Fin.ext h0; rw [hx1, hy] at h1; exact lt_irrefl _ h1.1
              have hy2 : 1 ≤ y₂.1 := Nat.pos_of_ne_zero fun h0 => by
                have hy : y₂ = 0 := Fin.ext h0; rw [hx2, hy] at h2; exact lt_irrefl _ h2.1
              have heq' : y₁.1 - 1 = y₂.1 - 1 := heq
              have hyeq : y₁.1 = y₂.1 := by omega
              exact Prod.ext (hx1.trans hx2.symm) (Fin.ext hyeq)
            · intro m hm
              have hmq : m < (q : ℕ) := Finset.mem_range.mp hm
              have hq_le : (q : ℕ) ≤ b * a := Nat.lt_succ_iff.mp q.2
              let j : Fin (b * a) := ⟨m, lt_of_lt_of_le hmq hq_le⟩
              refine ⟨(0, j.succ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos j, huniv _, huniv _, ?_⟩, ?_⟩
              · change q.succAbove j < q
                have hlt : j.castSucc < q := hmq
                rw [Fin.succAbove_of_castSucc_lt q j hlt]; exact hlt
              · simp [j]
          rw [hcard_inv] at hinv
          have huSign : ∀ s : ℤˣ, unitSign R s = ((s : ℤ) : R) := fun s => by
            rcases Int.units_eq_one_or s with rfl | rfl <;> simp [unitSign]
          rw [huSign, hinv]; push_cast; rfl
        have hcomp_uEmb : ∀ q : Fin (b * a + 1),
            compEmb hb (topEOf (fOf (uEmb q))) ((hinj_iff (uEmb q)).mpr (Finset.orderEmbOfFin_mem _ hUcard q)) =
              (Fin.succAboveOrderEmb q).trans uEmb := fun q => by
          have hset : (Finset.univ.image (topEOf (fOf (uEmb q))))ᶜ =
              (Finset.univ.image eRest)ᶜ.erase (uEmb q) := by
            ext x; simp only [Finset.mem_compl, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · intro h
              refine ⟨fun hxq => h ⟨j₀, by rw [htop_j0, hxq]⟩, ?_⟩
              rintro ⟨i, rfl⟩; exact h ⟨succJ i, htop_rest _ i⟩
            · rintro ⟨hne, hnot⟩ ⟨t, ht⟩
              refine hsuccJ_cases (P := fun t => topEOf (fOf (uEmb q)) t = x → False) ?_ ?_ t ht
              · intro h0; rw [htop_j0] at h0; exact hne h0.symm
              · intro i hi; rw [htop_rest] at hi; exact hnot ⟨i, hi⟩
          apply RelEmbedding.ext; intro k
          have huniq := Finset.orderEmbOfFin_unique
            (s := (Finset.univ.image (topEOf (fOf (uEmb q))))ᶜ)
            (h := by rw [Finset.card_compl, Fintype.card_fin,
              Finset.card_image_of_injective _ ((hinj_iff (uEmb q)).mpr (Finset.orderEmbOfFin_mem _ hUcard q)),
              Finset.card_univ, Fintype.card_fin]; omega)
            (f := ⇑((Fin.succAboveOrderEmb q).trans uEmb))
            (fun i => by
              rw [hset]
              exact Finset.mem_erase.mpr ⟨fun h => Fin.succAbove_ne q i (uEmb.injective h),
                Finset.orderEmbOfFin_mem _ hUcard (q.succAbove i)⟩)
            (OrderEmbedding.strictMono ((Fin.succAboveOrderEmb q).trans uEmb))
          exact (congrFun huniq k).symm
        have hshuf_rel : ∀ q : Fin (b * a + 1),
            shufEquiv hb (topEOf (fOf (uEmb q))) ((hinj_iff (uEmb q)).mpr (Finset.orderEmbOfFin_mem _ hUcard q)) =
            (π₀.trans (Equiv.sumCongr (Equiv.refl (Fin (b - 2))) (cycleQ q))).trans eBase := fun q => by
          apply Equiv.ext; intro x; cases x with
          | inl t =>
            refine hsuccJ_cases
              (P := fun t => (shufEquiv hb (topEOf (fOf (uEmb q)))
                  ((hinj_iff (uEmb q)).mpr (Finset.orderEmbOfFin_mem _ hUcard q))) (Sum.inl t) =
                ((π₀.trans (Equiv.sumCongr (Equiv.refl (Fin (b - 2))) (cycleQ q))).trans eBase) (Sum.inl t))
              ?_ ?_ t
            · change topEOf (fOf (uEmb q)) j₀ =
                eBase ((Equiv.sumCongr (Equiv.refl (Fin (b - 2))) (cycleQ q))
                  (Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl j₀'))
              rw [htop_j0]; simp [eBase, cycleQ]
            · intro i
              have hc : (succJ i).cast hbm = j₀'.succAbove i := by simp [succJ]
              change topEOf (fOf (uEmb q)) (succJ i) =
                eBase ((Equiv.sumCongr (Equiv.refl (Fin (b - 2))) (cycleQ q))
                  (Fin.succAboveCases j₀' (Sum.inr 0) Sum.inl ((succJ i).cast hbm)))
              rw [hc, htop_rest]; simp [eBase]
          | inr k =>
            change compEmb hb (topEOf (fOf (uEmb q)))
                ((hinj_iff (uEmb q)).mpr (Finset.orderEmbOfFin_mem _ hUcard q)) k = uEmb (cycleQ q k.succ)
            rw [hcomp_uEmb q]; rfl
        let baseSign : ℤˣ := Equiv.Perm.sign ((canonESplit a b hb).symm.trans (π₀.trans eBase))
        have hshuf_sgn_q : ∀ q : Fin (b * a + 1),
            unitSign R (shufSign hb (topEOf (fOf (uEmb q)))
              ((hinj_iff (uEmb q)).mpr (Finset.orderEmbOfFin_mem _ hUcard q))) =
            unitSign R baseSign * (-1 : R) ^ (q : ℕ) := fun q => by
          have hperm : (canonESplit a b hb).symm.trans
                (shufEquiv hb (topEOf (fOf (uEmb q))) ((hinj_iff (uEmb q)).mpr (Finset.orderEmbOfFin_mem _ hUcard q))) =
              (eBase.symm.trans ((Equiv.sumCongr (Equiv.refl _) (cycleQ q)).trans eBase)) *
                ((canonESplit a b hb).symm.trans (π₀.trans eBase)) := by
            apply Equiv.ext; intro x; simp [Equiv.Perm.mul_apply, hshuf_rel q]
          dsimp only [shufSign]
          rw [hperm, map_mul, mul_comm (Equiv.Perm.sign _), unitSign_mul]
          congr 1
          have hconj : Equiv.Perm.sign (eBase.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin (b - 2))) (cycleQ q)).trans eBase)) =
              Equiv.Perm.sign (cycleQ q) := by
            change Equiv.Perm.sign (eBase.permCongr (Equiv.sumCongr (1 : Equiv.Perm (Fin (b - 2))) (cycleQ q))) = _
            rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, one_mul]
          rw [hconj, hcycleQ_sign q]
        have hsum_eq : (∑ e : EIdx a b, cStd a b r₀ * (Wmat a b e s * ηPoly a b hb (fOf e))) =
            (unitSign R baseSign * (-1 : R) ^ (r₀ : ℕ)) *
              ∑ q : Fin (b * a + 1), (-1 : R) ^ (q : ℕ) * C 0 q * (C.submatrix Fin.succ q.succAbove).det := by
          rw [Finset.mul_sum]
          have hsub : (∑ e : EIdx a b, cStd a b r₀ * (Wmat a b e s * ηPoly a b hb (fOf e))) =
              ∑ e ∈ (Finset.univ.image eRest)ᶜ, cStd a b r₀ * (Wmat a b e s * ηPoly a b hb (fOf e)) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun e _ hnot => ?_
            have hni : ¬ Function.Injective (topEOf (fOf e)) := fun hi => hnot ((hinj_iff e).mp hi)
            simp [ηPoly, hni]
          rw [hsub]
          symm
          refine Finset.sum_bij (fun q _ => uEmb q) (fun q _ => Finset.orderEmbOfFin_mem _ hUcard q)
            (fun _ _ _ _ h => uEmb.injective h) ?_ ?_
          · intro e he
            have he' : e ∈ Set.range uEmb := by
              rw [Finset.range_orderEmbOfFin]; exact he
            obtain ⟨q, hq⟩ := he'
            exact ⟨q, Finset.mem_univ _, hq⟩
          · intro q _
            have hq_inj := (hinj_iff (uEmb q)).mpr (Finset.orderEmbOfFin_mem _ hUcard q)
            have hcm := cStd_mul_ηPoly hb (fOf (uEmb q)) hq_inj r₀
            have hC0 : C 0 q = Wmat a b (uEmb q) s := rfl
            have hCsub : C.submatrix Fin.succ q.succAbove = minorMat hb (topEOf (fOf (uEmb q))) hq_inj r₀ := by
              ext i k; simp only [C, minorMat, hcomp_uEmb q]; rfl
            rw [hC0, hCsub, mul_left_comm (cStd a b r₀), hcm, hshuf_sgn_q q]; ring
        rw [hsum_eq, hC_det0, mul_zero]
      · 
        refine Finset.sum_eq_zero fun e _ => ?_
        let fe : TIdx (EIdx a b) (VIdx a b) (b - 1) (b - 1) :=
          ⟨(updateLeft g j₀ (by rw [hgs]; simp) e).1, by
            have hc := (updateLeft g j₀ (by rw [hgs]; simp) e).2; omega⟩
        have hnotinj : ¬ Function.Injective (topEOf fe) := by
          intro hi; apply hRest_inj; intro i₁ i₂ h12
          have h1 : topEOf fe (succJ i₁) = eRest i₁ := by
            have := topEOf_spec fe (succJ i₁)
            simp only [fe, updateLeft, Function.update_of_ne (hsuccJ_ne i₁)] at this
            dsimp only [eRest]; split
            · rename_i e' hh; rw [hh] at this; exact (Sum.inl.inj this).symm
            · rename_i _ hh; exfalso; have hL := hj₀_uniq (succJ i₁) (hsuccJ_ne i₁); simp [hh] at hL
          have h2 : topEOf fe (succJ i₂) = eRest i₂ := by
            have := topEOf_spec fe (succJ i₂)
            simp only [fe, updateLeft, Function.update_of_ne (hsuccJ_ne i₂)] at this
            dsimp only [eRest]; split
            · rename_i e' hh; rw [hh] at this; exact (Sum.inl.inj this).symm
            · rename_i _ hh; exfalso; have hL := hj₀_uniq (succJ i₂) (hsuccJ_ne i₂); simp [hh] at hL
          exact hsuccJ_inj (hi (by rw [h1, h2, h12]))
        dsimp only [ηPoly]; rw [dif_neg hnotinj, mul_zero]
  · intro j _ hne
    have hL := hj₀_uniq j hne
    split
    · rfl
    · rename_i _ hg; simp [hg] at hL
  · intro h; exact absurd (Finset.mem_univ j₀) h
noncomputable def ηSymMap {a b : ℕ} (hb : 2 ≤ b) {L : Type*} [CommRing L]
    (ψ : MvPolynomial (Fin (b + 1)) ℂ →+* L) :
    SymMod L (EIdx a b) (VIdx a b) (b - 1) (b - 1) :=
  ⟨fun f => ψ (ηPoly a b hb f), fun σ => by
    have h := (ηSym a b hb).2 σ
    funext f
    have hf := congrFun h f
    have h1 := congrArg ψ hf
    rw [← permT_mapRing ψ σ (ηSym a b hb).1] at h1
    exact h1⟩
end DetGenerator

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
def triSign (L : Type*) [CommRing L] (j : ℕ) : L :=
  (-1 : L) ^ (j * (j - 1) / 2)
lemma triSign_mapRing {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (j : ℕ) :
    f (triSign R j) = triSign S j := by
  simp [triSign]
lemma neg_intSignL_mul_triSign (L : Type*) [CommRing L] (j' : ℕ) :
    -(intSignL L (-((j' + 1 : ℕ) : ℤ)) * triSign L (j' + 1)) = triSign L j' := by
  rw [intSignL_neg_nat]
  dsimp only [triSign]
  have h1 : (j' + 1) * (j' + 1 - 1) / 2 = j' * (j' - 1) / 2 + j' := by
    have hmul : (j' + 1) * j' = j' * (j' - 1) + 2 * j' := by
      cases j' with
      | zero => rfl
      | succ m => simp only [Nat.add_sub_cancel]; ring
    have hev : Even (j' * (j' - 1)) := by
      cases j' with
      | zero => exact ⟨0, rfl⟩
      | succ m =>
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by simp only [Nat.add_sub_cancel]; ring⟩
    rcases hev with ⟨m, hm⟩
    have hm' : j' * (j' - 1) = 2 * m := by omega
    simp only [Nat.add_sub_cancel]
    rw [hmul, hm']; omega
  rw [h1, pow_succ (-1 : L) j', pow_add (-1 : L) (j' * (j' - 1) / 2) j']
  have hsq : (-1 : L) ^ j' * (-1 : L) ^ j' = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc -((-1 : L) ^ j' * (-1 : L) * ((-1 : L) ^ (j' * (j' - 1) / 2) * (-1 : L) ^ j'))
      = ((-1 : L) ^ j' * (-1 : L) ^ j') * (-1 : L) ^ (j' * (j' - 1) / 2) := by ring
    _ = (-1 : L) ^ (j' * (j' - 1) / 2) := by rw [hsq, one_mul]
lemma isUnit_triSign (L : Type*) [CommRing L] (j : ℕ) : IsUnit (triSign L j) :=
  ((isUnit_one (M := L)).neg).pow _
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
lemma split_mapP_comm_diff {E V E' V' : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
    {φ : V → E → L} (S : SplitModelData L E V E' V' (Matrix.of φ)) (r i : ℕ) (u : SymMod L E V r (i + 1)) :
    mapSym L S.pE S.pV r i (diffSym L φ r i u) = 0 := S.mapP_comm_diff r i u
lemma split_homotopy_eq {E V E' V' : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
    {φ : V → E → L} (S : SplitModelData L E V E' V' (Matrix.of φ)) (r i : ℕ) (u : SymMod L E V r i) :
    diffSym L φ r i (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H r i u) +
      (match i, u with
       | 0, _ => 0
       | i' + 1, u => homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H r i' (diffSym L φ r i' u)) =
    u - mapSym L S.iE S.iV r i (mapSym L S.pE S.pV r i u) := S.homotopy_eq r i u
lemma split_dual_homotopy_eq {E V E' V' : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [Fintype E'] [DecidableEq E'] [Fintype V'] [DecidableEq V']
    {φ : V → E → L} (S : SplitModelData L E V E' V' (Matrix.of φ)) (r i : ℕ) (α : Module.Dual L (SymMod L E V r i)) :
    (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H r i).dualMap ((diffSym L φ r i).dualMap α) +
      (match i, α with
       | 0, _ => 0
       | i' + 1, α => (diffSym L φ r i').dualMap
           ((homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H r i').dualMap α)) =
    α - (mapSym L S.pE S.pV r i).dualMap ((mapSym L S.iE S.iV r i).dualMap α) := S.dual_homotopy_eq r i α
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
def phiW_Mod {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r' j : ℕ) (hj : j ≤ r' + 1) (η : SymMod L E V (r' + 1) (r' + 1)) :
    SymMod L E V (r' + 1) (r' + 1 - j) →ₗ[L] HomMod L E V θ r' (-(j : ℤ)) where
  toFun w i :=
    if hi : i.1 = r' + 1 - j then
      let ηK : KMod L E V θ r' (r' + 1) :=
        ⟨η, by
          rw [LinearMap.mem_ker]; apply Subtype.ext; funext g
          have hle : (leftPos g.1).card ≤ Fintype.card (Fin r') := Finset.card_le_univ _
          rw [Fintype.card_fin, g.2] at hle; omega⟩
      (kObjEquiv L θ r' (r' + 1) (by omega) (by omega)).symm.toLinearMap.comp
        (show SymMod L E V (r' + 1) i.1 →ₗ[L] KMod L E V θ r' (r' + 1) from
          { toFun := fun v => (triSign L j * dotT L w.1 (castSymMod L hi v).1) • ηK
            map_add' := fun v₁ v₂ => by
              rw [map_add]; change (triSign L j * dotT L w.1 (_ + _)) • ηK = _
              rw [dotT_add_right, mul_add, add_smul]
            map_smul' := fun c v => by
              rw [RingHom.id_apply, map_smul]; change (triSign L j * dotT L w.1 (c • _)) • ηK = _
              rw [dotT_smul_right, mul_left_comm, mul_smul] })
    else 0
  map_add' w₁ w₂ := by
    funext i; apply LinearMap.ext; intro v
    dsimp only [Pi.add_apply, LinearMap.add_apply]
    split_ifs with hi
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_toLinearMap,
        ← map_add]
      congr 1
      apply Subtype.ext
      change (triSign L j * dotT L (w₁.1 + w₂.1) (castSymMod L hi v).1) • η =
        (triSign L j * dotT L w₁.1 (castSymMod L hi v).1) • η +
        (triSign L j * dotT L w₂.1 (castSymMod L hi v).1) • η
      rw [dotT_add_left, mul_add, add_smul]
    · simp
  map_smul' c w := by
    funext i; apply LinearMap.ext; intro v
    dsimp only [RingHom.id_apply, Pi.smul_apply, LinearMap.smul_apply]
    split_ifs with hi
    · simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
        LinearEquiv.coe_toLinearMap, ← map_smul]
      congr 1
      apply Subtype.ext
      change (triSign L j * dotT L (c • w.1) (castSymMod L hi v).1) • η =
        c • (triSign L j * dotT L w.1 (castSymMod L hi v).1) • η
      rw [dotT_smul_left, mul_left_comm, mul_smul]
    · simp
lemma HomModDiff_phiW_Mod {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0)
    (r' j' : ℕ) (hj : j' + 1 ≤ r' + 1)
    (η : SymMod L E V (r' + 1) (r' + 1)) (hη0 : diffSym L φ (r' + 1) r' η = 0)
    (w : SymMod L E V (r' + 1) (r' + 1 - (j' + 1))) :
    HomModDiff L φ θ hθφ r' (-((j' + 1 : ℕ) : ℤ)) (phiW_Mod L θ r' (j' + 1) hj η w) =
      (fun i => (castKObj L (by omega : -(j' : ℤ) - (i.1 : ℤ) = (-((j' + 1 : ℕ) : ℤ) + 1) - (i.1 : ℤ))).toLinearMap.comp
        (phiW_Mod L θ r' j' (by omega) η
          (castSymMod L (by omega : (r' + 1 - (j' + 1)) + 1 = r' + 1 - j')
            (diffSymDual L φ (r' + 1) (r' + 1 - (j' + 1)) w)) i)) := by
  funext i; apply LinearMap.ext; intro v
  have hT1 : KDiff L φ θ hθφ r' (-((j' + 1 : ℕ) : ℤ) - (i.1 : ℤ))
      (phiW_Mod L θ r' (j' + 1) hj η w i v) = 0 := by
    by_cases hi : i.1 = r' + 1 - (j' + 1)
    · apply (kObjEquiv L θ r' r' (by omega) (by omega)).injective
      rw [map_zero, KDiff_kObjEquiv L φ θ hθφ r' r' (by omega) (by omega)]
      simp only [phiW_Mod, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hi, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, map_smul]
      have hηK : η ∈ KMod L E V θ r' (r' + 1) := by
        rw [LinearMap.mem_ker]; apply Subtype.ext; funext g
        have hle : (leftPos g.1).card ≤ Fintype.card (Fin r') := Finset.card_le_univ _
        rw [Fintype.card_fin, g.2] at hle; omega
      have hd0 : diffK L φ θ hθφ r' r' ⟨η, hηK⟩ = 0 := Subtype.ext hη0
      rw [hd0, smul_zero]
    · simp only [phiW_Mod, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hi, LinearMap.zero_apply, map_zero]
  change castKObj L _ (KDiff L φ θ hθφ r' _ (phiW_Mod L θ r' (j' + 1) hj η w i v)) -
      intSignL L (-((j' + 1 : ℕ) : ℤ)) • _ = _
  rw [hT1, map_zero, zero_sub]
  by_cases hi : i.1 = r' + 1 - j'
  · have hpos : 0 < i.1 := by omega
    have hipred : i.1 - 1 = r' + 1 - (j' + 1) := by omega
    apply (kObjEquiv L θ r' (r' + 1) (by omega) (by omega)).injective
    rw [map_neg, map_smul, dif_pos hpos]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [kObjEquiv_castKObj L θ r' (r' + 1) (by omega) (by omega) (by omega) (by omega) (by omega),
        kObjEquiv_castKObj L θ r' (r' + 1) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp only [phiW_Mod, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hipred, dif_pos hi,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [← neg_one_smul L, smul_smul, smul_smul, neg_one_mul, ← mul_assoc, neg_mul, neg_intSignL_mul_triSign]
    congr 1; congr 1
    have hdot : dotT L w.1 (castSymMod L hipred (diffSym L φ (r' + 1) (i.1 - 1) (castSymMod L (by omega) v))).1 =
        dotT L (castSymMod L (by omega : (r' + 1 - (j' + 1)) + 1 = r' + 1 - j')
          (diffSymDual L φ (r' + 1) (r' + 1 - (j' + 1)) w)).1 (castSymMod L hi v).1 := by
      have hgen : ∀ (k m : ℕ) (hk1 : k = r' + 1 - (j' + 1)) (hk2 : k + 1 = m)
          (hm : (r' + 1 - (j' + 1)) + 1 = m) (u : SymMod L E V (r' + 1) (k + 1)),
          dotT L w.1 (castSymMod L hk1 (diffSym L φ (r' + 1) k u)).1 =
          dotT L (castSymMod L hm
            (diffSymDual L φ (r' + 1) (r' + 1 - (j' + 1)) w)).1 (castSymMod L hk2 u).1 := by
        intro k m hk1 hk2 hm u; subst hk1; subst hk2
        simp only [castSymMod, LinearEquiv.refl_apply]
        rw [dotT_comm]
        change dotT L (diffT L φ (r' + 1) (r' + 1 - (j' + 1)) u.1) w.1 =
          dotT L (diffTDual L φ (r' + 1) (r' + 1 - (j' + 1)) w.1) u.1
        rw [dotT_diffTDual, dotT_comm]
      have h := hgen (i.1 - 1) (r' + 1 - j') hipred (by omega) (by omega) (castSymMod L (by omega : i.1 = (i.1 - 1) + 1) v)
      have hcast_v : castSymMod L (by omega : (i.1 - 1) + 1 = r' + 1 - j')
          (castSymMod L (by omega : i.1 = (i.1 - 1) + 1) v) = castSymMod L hi v := by
        apply Subtype.ext; funext f; rw [castSymMod_val, castSymMod_val, castSymMod_val]
      rwa [hcast_v] at h
    exact hdot
  · simp only [LinearMap.comp_apply, phiW_Mod, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hi,
      LinearMap.zero_apply, map_zero]
    by_cases hpos : 0 < i.1
    · rw [dif_pos hpos]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      rw [dif_neg (by omega), LinearMap.zero_apply, map_zero, smul_zero, neg_zero]
    · rw [dif_neg hpos]; simp
lemma HomModDiff_phiW_Mod_zero {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0)
    (r' : ℕ) (η : SymMod L E V (r' + 1) (r' + 1)) (hη0 : diffSym L φ (r' + 1) r' η = 0)
    (w : SymMod L E V (r' + 1) (r' + 1 - 0)) :
    HomModDiff L φ θ hθφ r' 0 (phiW_Mod L θ r' 0 (Nat.zero_le _) η w) = 0 := by
  funext i; apply LinearMap.ext; intro v
  have hT1 : KDiff L φ θ hθφ r' (-((0 : ℕ) : ℤ) - (i.1 : ℤ))
      (phiW_Mod L θ r' 0 (Nat.zero_le _) η w i v) = 0 := by
    by_cases hi : i.1 = r' + 1 - 0
    · apply (kObjEquiv L θ r' r' (by omega) (by omega)).injective
      rw [map_zero, KDiff_kObjEquiv L φ θ hθφ r' r' (by omega) (by omega)]
      simp only [phiW_Mod, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hi, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, map_smul]
      have hηK : η ∈ KMod L E V θ r' (r' + 1) := by
        rw [LinearMap.mem_ker]; apply Subtype.ext; funext g
        have hle : (leftPos g.1).card ≤ Fintype.card (Fin r') := Finset.card_le_univ _
        rw [Fintype.card_fin, g.2] at hle; omega
      have hd0 : diffK L φ θ hθφ r' r' ⟨η, hηK⟩ = 0 := Subtype.ext hη0
      rw [hd0, smul_zero]
    · simp only [phiW_Mod, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hi, LinearMap.zero_apply, map_zero]
  change castKObj L _ (KDiff L φ θ hθφ r' _ (phiW_Mod L θ r' 0 (Nat.zero_le _) η w i v)) -
      intSignL L 0 • _ = 0
  rw [hT1, map_zero, zero_sub]
  by_cases hpos : 0 < i.1
  · rw [dif_pos hpos]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, phiW_Mod, LinearMap.coe_mk,
      AddHom.coe_mk]
    rw [dif_neg (by omega), LinearMap.zero_apply, map_zero, smul_zero, neg_zero]
  · rw [dif_neg hpos]; simp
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
lemma phiW_split_bijective (r' j : ℕ) (hj : j ≤ r' + 1)
    (η' : SymMod L (Fin (r' + 1)) Unit (r' + 1) (r' + 1))
    (hunit : IsUnit (η'.1 (topIdx (r' + 1)))) :
    Function.Bijective (phiW_Mod L (E := Fin (r' + 1)) (V := Unit) (fun _ => 1) r' j hj η') := by
  let c : L := triSign L j * η'.1 (topIdx (r' + 1))
  have hc : IsUnit c := (isUnit_triSign L j).mul hunit
  have hcomp : ∀ w : SymMod L (Fin (r' + 1)) Unit (r' + 1) (r' + 1 - j),
      splitHomEquiv L r' j hj (phiW_Mod L (fun _ => 1) r' j hj η' w) =
        c • symDualEquiv L (Fin (r' + 1)) Unit (r' + 1) (r' + 1 - j) w := fun w => by
    apply LinearMap.ext; intro v
    simp only [splitHomEquiv, phiW_Mod, LinearEquiv.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      smul_eq_mul, symDualEquiv, KMod_split_topEquiv, dite_true, LinearEquiv.apply_symm_apply]
    change (triSign L j * dotT L w.1 (castSymMod L rfl v).1) * η'.1 (topIdx (r' + 1)) =
      (triSign L j * η'.1 (topIdx (r' + 1))) * dotT L w.1 v.1
    change (triSign L j * dotT L w.1 v.1) * η'.1 (topIdx (r' + 1)) = _
    ring
  obtain ⟨u, hu⟩ := hc
  have hbij_comp : Function.Bijective (fun w => splitHomEquiv L r' j hj (phiW_Mod L (fun _ => 1) r' j hj η' w)) := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun α => (symDualEquiv L (Fin (r' + 1)) Unit (r' + 1) (r' + 1 - j)).symm (((u⁻¹ : Lˣ) : L) • α),
       fun w => by
        dsimp only
        rw [hcomp, ← hu, smul_smul, Units.inv_mul, one_smul, LinearEquiv.symm_apply_apply],
       fun α => by
        dsimp only
        rw [hcomp, LinearEquiv.apply_symm_apply, ← hu, smul_smul, Units.mul_inv, one_smul]⟩
  exact ((Function.Bijective.of_comp_iff' (splitHomEquiv L r' j hj).bijective _).mp hbij_comp)
lemma HomModP_comp_phiW_Mod {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : Matrix V E L} {r' j : ℕ} (hj : j ≤ r' + 1)
    (S : SplitModelData L E V (Fin (r' + 1)) Unit φ)
    (θ : V → L) (hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v)
    (η : SymMod L E V (r' + 1) (r' + 1)) (w : SymMod L E V (r' + 1) (r' + 1 - j)) :
    HomModP L S θ hθP (-(j : ℤ)) (phiW_Mod L θ r' j hj η w) =
      phiW_Mod L (fun _ => 1) r' j hj (mapSym L S.pE S.pV (r' + 1) (r' + 1) η)
        ((symDualEquiv L (Fin (r' + 1)) Unit (r' + 1) (r' + 1 - j)).symm
          ((mapSym L S.iE S.iV (r' + 1) (r' + 1 - j)).dualMap
            (symDualEquiv L E V (r' + 1) (r' + 1 - j) w))) := by
  funext i; apply LinearMap.ext; intro v'
  by_cases hi : i.1 = r' + 1 - j
  · apply (kObjEquiv L (fun _ => 1) r' (r' + 1) (by omega) (by omega)).injective
    simp only [HomModP, phiW_Mod, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, dif_pos hi]
    rw [KMap_kObjEquiv L S.pE S.pV θ (fun _ => 1) hθP r' (r' + 1) (by omega) (by omega),
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, map_smul]
    congr 1
    have hdot : dotT L w.1 (castSymMod L hi (mapSym L S.iE S.iV (r' + 1) i.1 v')).1 =
        dotT L ((symDualEquiv L (Fin (r' + 1)) Unit (r' + 1) (r' + 1 - j)).symm
          ((mapSym L S.iE S.iV (r' + 1) (r' + 1 - j)).dualMap
            (symDualEquiv L E V (r' + 1) (r' + 1 - j) w))).1 (castSymMod L hi v').1 := by
      have happly := LinearMap.congr_fun
        ((symDualEquiv L (Fin (r' + 1)) Unit (r' + 1) (r' + 1 - j)).apply_symm_apply
          ((mapSym L S.iE S.iV (r' + 1) (r' + 1 - j)).dualMap
            (symDualEquiv L E V (r' + 1) (r' + 1 - j) w))) (castSymMod L hi v')
      have hcast_map : castSymMod L hi (mapSym L S.iE S.iV (r' + 1) i.1 v') =
          mapSym L S.iE S.iV (r' + 1) (r' + 1 - j) (castSymMod L hi v') := by
        have hgen : ∀ (k : ℕ) (hk : k = r' + 1 - j) (u : SymMod L (Fin (r' + 1)) Unit (r' + 1) k),
            castSymMod L hk (mapSym L S.iE S.iV (r' + 1) k u) =
            mapSym L S.iE S.iV (r' + 1) (r' + 1 - j) (castSymMod L hk u) := by
          intro k hk u; subst hk; rfl
        exact hgen i.1 hi v'
      rw [hcast_map]
      exact happly.symm
    rw [hdot]
  · simp only [HomModP, phiW_Mod, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      dif_neg hi, LinearMap.zero_apply, map_zero]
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
lemma phiW_split_qis (L : Type) [CommRing L] [Algebra ℂ L]
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φ : V → E → L} {r' : ℕ} (S : SplitModelData L E V (Fin (r' + 1)) Unit (Matrix.of φ))
    (θ : V → L) (hθφ : ∀ e, ∑ v, θ v * φ v e = 0) (hθL : ∀ v, S.pV () v = θ v)
    (p : ℤ) (j' : ℕ) (hp : p + 1 = -((j' + 1 : ℕ) : ℤ)) (hj : j' + 1 ≤ r' + 1)
    (ηL : SymMod L E V (r' + 1) (r' + 1)) (hη0 : diffSym L φ (r' + 1) r' ηL = 0)
    (hunit_η : IsUnit ((mapSym L S.pE S.pV (r' + 1) (r' + 1) ηL).1 (topIdx (r' + 1)))) :
    IsQisTrip
      (if h : j' + 1 < r' + 1 then
        (castSymMod L (by omega : (r' + 1 - (j' + 2)) + 1 = r' + 1 - (j' + 1))).toLinearMap.comp
          (diffSymDual L φ (r' + 1) (r' + 1 - (j' + 2)))
      else 0)
      ((castSymMod L (by omega : (r' + 1 - (j' + 1)) + 1 = r' + 1 - j')).toLinearMap.comp
        (diffSymDual L φ (r' + 1) (r' + 1 - (j' + 1))))
      (HomModDiff L φ θ hθφ r' p)
      (HomModDiff L φ θ hθφ r' (p + 1))
      ((castHomMod L hp.symm).toLinearMap.comp (phiW_Mod L θ r' (j' + 1) hj ηL)) := by
  have hθP : ∀ v, ∑ _ : Unit, (1 : L) * S.pV () v = θ v := fun v => by simp [hθL]
  have hθI : ∀ _ : Unit, ∑ v : V, θ v * S.iV v () = (1 : L) := fun _ => by
    have := congrFun (congrFun S.hpiV ()) (); simpa [Matrix.mul_apply, hθL] using this
  have hθQV : ∀ v' : V, ∑ v : V, θ v * (S.iV * S.pV) v v' = θ v' := fun v' => by
    calc ∑ v, θ v * (S.iV * S.pV) v v'
        = ∑ v, (θ v * S.iV v ()) * θ v' :=
          Finset.sum_congr rfl fun v _ => by simp [Matrix.mul_apply, hθL]; ring
      _ = (∑ v, θ v * S.iV v ()) * θ v' := (Finset.sum_mul _ _ _).symm
      _ = θ v' := by rw [hθI (), one_mul]
  let i0 : ℕ := r' + 1 - (j' + 2)
  let i1 : ℕ := r' + 1 - (j' + 1)
  let i2 : ℕ := r' + 1 - j'
  have hi2 : i1 + 1 = i2 := by omega
  let eW := fun m => symDualEquiv L E V (r' + 1) m
  let eW' := fun m => symDualEquiv L (Fin (r' + 1)) Unit (r' + 1) m
  let pW : SymMod L E V (r' + 1) i1 →ₗ[L] SymMod L (Fin (r' + 1)) Unit (r' + 1) i1 :=
    (eW' i1).symm.toLinearMap.comp ((mapSym L S.iE S.iV (r' + 1) i1).dualMap.comp (eW i1).toLinearMap)
  let iW : SymMod L (Fin (r' + 1)) Unit (r' + 1) i1 →ₗ[L] SymMod L E V (r' + 1) i1 :=
    (eW i1).symm.toLinearMap.comp ((mapSym L S.pE S.pV (r' + 1) i1).dualMap.comp (eW' i1).toLinearMap)
  let hW1 : SymMod L E V (r' + 1) i1 →ₗ[L] SymMod L E V (r' + 1) i0 :=
    if h : j' + 1 < r' + 1 then
      (eW i0).symm.toLinearMap.comp
        ((homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i0).dualMap.comp
          ((eW (i0 + 1)).toLinearMap.comp (castSymMod L (by omega : i1 = i0 + 1)).toLinearMap))
    else 0
  let hW2 : SymMod L E V (r' + 1) i2 →ₗ[L] SymMod L E V (r' + 1) i1 :=
    (eW i1).symm.toLinearMap.comp
      ((homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i1).dualMap.comp
        ((eW (i1 + 1)).toLinearMap.comp (castSymMod L hi2.symm).toLinearMap))
  refine isQisTrip_of_proj_bijective
    (f'₁ := (castHomMod L hp.symm).toLinearMap.comp
      (phiW_Mod L (fun _ => 1) r' (j' + 1) hj (mapSym L S.pE S.pV (r' + 1) (r' + 1) ηL)))
    pW iW hW1 hW2
    (HomModP L S θ hθP (p + 1))
    (HomModI L S θ hθI (p + 1))
    ((castHomMod L (by omega : (p + 1) - 1 = p)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p + 1)))
    ((castHomMod L (by omega : (p + 1 + 1) - 1 = p + 1)).toLinearMap.comp (HomModH L S θ hθP hθI hθQV (p + 1 + 1)))
    ?_ ?_ ?_
    (fun w => HomModP_comp_HomModDiff L S θ hθφ hθL hθP p w)
    (fun y => HomModH_eq_cast L S θ hθφ hθL hθP hθI hθQV p y)
    ?_ ?_
    ((castHomMod L hp.symm).bijective.comp (phiW_split_bijective L r' (j' + 1) hj _ hunit_η))
  · intro x'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, iW]
    apply (castSymMod L hi2).symm.injective
    rw [map_zero, LinearEquiv.symm_apply_apply]
    apply (eW (i1 + 1)).injective
    rw [map_zero, symDualEquiv_diffSymDual, LinearEquiv.apply_symm_apply]
    apply LinearMap.ext; intro u
    change (eW' i1 x') (mapSym L S.pE S.pV (r' + 1) i1 (diffSym L φ (r' + 1) i1 u)) = 0
    rw [split_mapP_comm_diff L S, map_zero]
  · intro x'
    simp only [pW, iW, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    apply (eW' i1).injective; rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext; intro u'
    change (eW' i1 x') (mapSym L S.pE S.pV (r' + 1) i1 (mapSym L S.iE S.iV (r' + 1) i1 u')) = _
    rw [S.mapP_comp_mapI]
  · intro x
    apply (eW i1).injective
    rw [map_add, map_sub]
    have h2 : eW i1 (hW2 ((castSymMod L hi2).toLinearMap.comp (diffSymDual L φ (r' + 1) i1) x)) =
        (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i1).dualMap
          ((diffSym L φ (r' + 1) i1).dualMap (eW i1 x)) := by
      simp only [hW2, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      have hcast_id : castSymMod L hi2.symm (castSymMod L hi2 (diffSymDual L φ (r' + 1) i1 x)) =
          diffSymDual L φ (r' + 1) i1 x := by
        apply Subtype.ext; funext f; rw [castSymMod_val, castSymMod_val]
      rw [hcast_id, symDualEquiv_diffSymDual]
    have hpi : eW i1 (iW (pW x)) =
        (mapSym L S.pE S.pV (r' + 1) i1).dualMap ((mapSym L S.iE S.iV (r' + 1) i1).dualMap (eW i1 x)) := by
      simp only [iW, pW, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [h2, hpi]
    have hgen : ∀ (k : ℕ) (hk : k = i1) (z : SymMod L E V (r' + 1) k),
        eW k ((if h : j' + 1 < r' + 1 then
          (castSymMod L (by omega : i0 + 1 = k)).toLinearMap.comp (diffSymDual L φ (r' + 1) i0)
        else 0) ((if h : j' + 1 < r' + 1 then
          (eW i0).symm.toLinearMap.comp
            ((homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i0).dualMap.comp
              ((eW (i0 + 1)).toLinearMap.comp (castSymMod L (by omega : k = i0 + 1)).toLinearMap))
        else 0) z)) +
        (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) k).dualMap ((diffSym L φ (r' + 1) k).dualMap (eW k z)) =
        eW k z - (mapSym L S.pE S.pV (r' + 1) k).dualMap ((mapSym L S.iE S.iV (r' + 1) k).dualMap (eW k z)) := by
      intro k hk z
      have hdh := split_dual_homotopy_eq L S (r' + 1) k (eW k z)
      cases k with
      | zero =>
        have hnot : ¬ (j' + 1 < r' + 1) := by omega
        rw [dif_neg hnot]; simpa [add_comm] using hdh
      | succ k' =>
        have hlt : j' + 1 < r' + 1 := by omega
        have hi0k : i0 = k' := by omega
        rw [dif_pos hlt, dif_pos hlt]
        have hstep : ∀ (m : ℕ) (hm : m = k'),
            eW (k' + 1) ((castSymMod L (by rw [hm])).toLinearMap
              (diffSymDual L φ (r' + 1) m
                ((eW m).symm ((homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) m).dualMap
                  (eW (m + 1) ((castSymMod L (by rw [hm])).toLinearMap z)))))) =
            (diffSym L φ (r' + 1) k').dualMap
              ((homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) k').dualMap (eW (k' + 1) z)) := by
          intro m hm; subst hm
          dsimp only [eW, castSymMod, LinearEquiv.refl_toLinearMap, LinearMap.id_apply]
          rw [symDualEquiv_diffSymDual, LinearEquiv.apply_symm_apply]
        change eW (k' + 1) ((castSymMod L (by omega : i0 + 1 = k' + 1)).toLinearMap
            (diffSymDual L φ (r' + 1) i0
              ((eW i0).symm ((homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (r' + 1) i0).dualMap
                (eW (i0 + 1) ((castSymMod L (by omega : k' + 1 = i0 + 1)).toLinearMap z)))))) + _ = _
        rw [hstep i0 hi0k]
        exact (add_comm _ _).trans hdh
    exact hgen i1 rfl x
  · intro x hx
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hx ⊢
    rw [castHomMod_HomModDiff, HomModDiff_phiW_Mod L φ θ hθφ r' j' hj ηL hη0 x, hx, map_zero]
    funext i; apply LinearMap.ext; intro v; simp [castHomMod]
  · intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hpc : ∀ (q₁ q₂ : ℤ) (hq : q₁ = q₂) (α : HomMod L E V θ r' q₁),
        HomModP L S θ hθP q₂ (castHomMod L hq α) = castHomMod L hq (HomModP L S θ hθP q₁ α) := by
      intro q₁ q₂ hq; subst hq; intro α; funext i; apply LinearMap.ext; intro v'; rfl
    rw [hpc, HomModP_comp_phiW_Mod L hj S θ hθP ηL x]; rfl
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


section PhiWSplitLeaf

def restrictToTIdxW {L E V : Type} [CommRing L] {b i : ℕ} :
    ((Fin (b + 1) → E ⊕ V) → L) →ₗ[L] TMod L E V (b + 1) i where
  toFun u f := u f.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma reynoldsT_restrict_symToVecW {L E V : Type} [CommRing L] [Algebra ℂ L]
    {b i : ℕ} (u : SymMod L E V (b + 1) i) :
    reynoldsT L E V (b + 1) i (restrictToTIdxW (symToVec u)) = u := by
  have h : restrictToTIdxW (symToVec u) = u.1 := by
    funext f; dsimp [restrictToTIdxW, symToVec]; rw [dif_pos f.2]
  rw [h, reynoldsT_incl]

lemma permT_mapRing_homW {L₁ L₂ : Type*} [CommRing L₁] [CommRing L₂] (σ : L₁ →+* L₂)
    {E V : Type} {r i : ℕ} (τ : Equiv.Perm (Fin r)) (u : TMod L₁ E V r i) (f : TIdx E V r i) :
    permT L₂ τ (fun g => σ (u g)) f = σ (permT L₁ τ u f) := by
  dsimp [permT]; rw [map_mul]; congr 1
  rcases Int.units_eq_one_or (koszulSignSet τ⁻¹ (leftPos f.1) f.2) with h | h
  · rw [h, unitSign_one, unitSign_one, map_one]
  · rw [h, unitSign_neg_one, unitSign_neg_one, map_neg, map_one]

lemma reynoldsT_mapAlgW {L₁ L₂ : Type*} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
    (σ : L₁ →ₐ[ℂ] L₂) {E V : Type} {r i : ℕ} (u : TMod L₁ E V r i) (f : TIdx E V r i) :
    (reynoldsT L₂ E V r i (fun g => σ (u g))).1 f = σ ((reynoldsT L₁ E V r i u).1 f) := by
  change (algebraMap ℂ L₂ ((Nat.factorial r : ℂ)⁻¹) • ∑ τ : Equiv.Perm (Fin r), permT L₂ τ (fun g => σ (u g))) f =
    σ ((algebraMap ℂ L₁ ((Nat.factorial r : ℂ)⁻¹) • ∑ τ : Equiv.Perm (Fin r), permT L₁ τ u) f)
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, map_mul, map_sum, AlgHom.commutes]
  congr 1; refine Finset.sum_congr rfl fun τ _ => permT_mapRing_homW σ.toRingHom τ u f

lemma dotT_mapRingW {L₁ L₂ : Type*} [CommRing L₁] [CommRing L₂] (σ : L₁ →+* L₂)
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] {r i : ℕ}
    (u v : TMod L₁ E V r i) :
    σ (dotT L₁ u v) = dotT L₂ (fun f => σ (u f)) (fun f => σ (v f)) := by
  simp only [dotT, map_sum, map_mul]

lemma homModToMat_castHomModW {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {θ : V → L} {b : ℕ} {q₁ q₂ : ℤ} (hq : q₁ = q₂) (ψ : HomMod L E V θ b q₁) :
    homModToMat (castHomMod L hq ψ) = homModToMat ψ := by
  subst hq; rfl

noncomputable def phiW_mat {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (b : ℕ) (η : SymMod L E V (b + 1) (b + 1)) (q : ℤ) :
    ((Fin (b + 1) → E ⊕ V) → L) →ₗ[L] Matrix (Fin (b + 1) → E ⊕ V) (Fin (b + 1) → E ⊕ V) L :=
  if h : -((b + 1 : ℕ) : ℤ) ≤ q ∧ q ≤ 0 then
    homModToMat.comp
      ((castHomMod L (by omega : -((-q).toNat : ℤ) = q)).toLinearMap.comp
        ((phiW_Mod L θ b (-q).toNat (by omega) η).comp
          ((reynoldsT L E V (b + 1) (b + 1 - (-q).toNat)).comp restrictToTIdxW)))
  else 0

lemma phiW_mat_symToVec {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (b j : ℕ) (hj : j ≤ b + 1) (η : SymMod L E V (b + 1) (b + 1))
    (q : ℤ) (hq : -(j : ℤ) = q) (w : SymMod L E V (b + 1) (b + 1 - j)) :
    phiW_mat θ b η q (symToVec w) = homModToMat (castHomMod L hq (phiW_Mod L θ b j hj η w)) := by
  have hrg : -((b + 1 : ℕ) : ℤ) ≤ q ∧ q ≤ 0 := by omega
  dsimp only [phiW_mat]; rw [dif_pos hrg]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [homModToMat_castHomModW, homModToMat_castHomModW]
  have hgen : ∀ (j₁ j₂ : ℕ) (hj12 : j₁ = j₂) (h1 : j₁ ≤ b + 1) (h2 : j₂ ≤ b + 1)
      (u : SymMod L E V (b + 1) (b + 1 - j₂)),
      homModToMat (phiW_Mod L θ b j₁ h1 η (reynoldsT L E V (b + 1) (b + 1 - j₁) (restrictToTIdxW (symToVec u)))) =
      homModToMat (phiW_Mod L θ b j₂ h2 η u) := by
    intro j₁ j₂ hj12; subst hj12; intro _ _ u
    rw [reynoldsT_restrict_symToVecW]
  exact hgen (-q).toNat j (by omega) (by omega) hj w

lemma phiW_mat_apply_entry {L E V : Type} [CommRing L] [Algebra ℂ L]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (b : ℕ) (η : SymMod L E V (b + 1) (b + 1)) (q : ℤ)
    (u : (Fin (b + 1) → E ⊕ V) → L) (f' g : Fin (b + 1) → E ⊕ V) :
    phiW_mat θ b η q u f' g =
      if h : -((b + 1 : ℕ) : ℤ) ≤ q ∧ q ≤ 0 ∧ (leftPos f').card = b + 1 ∧ (leftPos g).card = b + 1 - (-q).toNat then
        let j : ℕ := (-q).toNat
        (triSign L j *
          dotT L (reynoldsT L E V (b + 1) (b + 1 - j) (restrictToTIdxW u)).1
            (reynoldsT L E V (b + 1) (b + 1 - j) (Pi.single ⟨g, h.2.2.2⟩ (1 : L))).1) *
          η.1 ⟨f', h.2.2.1⟩
      else 0 := by
  by_cases hrg : -((b + 1 : ℕ) : ℤ) ≤ q ∧ q ≤ 0
  · dsimp only [phiW_mat]; rw [dif_pos hrg]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [homModToMat_castHomModW]
    let j : ℕ := (-q).toNat
    let i : ℕ := (leftPos g).card
    have hi : i < b + 2 := by
      have := Finset.card_le_univ (leftPos g); rw [Fintype.card_fin] at this; omega
    by_cases hdeg : ((leftPos f').card : ℤ) = (i : ℤ) - -(j : ℤ)
    · have hrgK : -((b + 1 : ℕ) : ℤ) ≤ -(j : ℤ) - (i : ℤ) ∧ -(j : ℤ) - (i : ℤ) ≤ 0 := by
        have := Finset.card_le_univ (leftPos f'); rw [Fintype.card_fin] at this; omega
      rw [homModToMat_apply_eq _ ⟨g, rfl⟩ ⟨f', rfl⟩ hi hdeg hrgK]
      by_cases hi_top : i = b + 1 - j
      · have hf'_top : (leftPos f').card = b + 1 := by omega
        rw [dif_pos ⟨hrg.1, hrg.2, hf'_top, hi_top⟩]
        simp only [phiW_Mod, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_pos (by omega : (leftPos g).card = b + 1 - (-q).toNat)]
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
        rw [kObjEquiv_symm_comp L θ b (b + 1) (leftPos f').card hrgK (by omega) (by omega)]
        have hcv : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (z : KMod L E V θ b m₁) (q' : TIdx E V (b + 1) m₂),
            (castKMod L hm z).1.1 q' = z.1.1 ⟨q'.1, hm ▸ q'.2⟩ := by
          intro m₁ m₂ hm; subst hm; intro z q'; rfl
        rw [hcv]
        have hcast_v : ∀ (i₁ i₂ : ℕ) (hi12 : i₁ = i₂) (g₁ : TIdx E V (b + 1) i₁) (g₂ : TIdx E V (b + 1) i₂)
            (hg : g₁.1 = g₂.1),
            castSymMod L hi12 (reynoldsT L E V (b + 1) i₁ (Pi.single g₁ (1 : L))) =
            reynoldsT L E V (b + 1) i₂ (Pi.single g₂ (1 : L)) := by
          intro i₁ i₂ hi12; subst hi12; intro g₁ g₂ hg
          have : g₁ = g₂ := Subtype.ext hg; subst this; rfl
        change (triSign L j * dotT L (reynoldsT L E V (b + 1) (b + 1 - j) (restrictToTIdxW u)).1
            (castSymMod L hi_top (reynoldsT L E V (b + 1) i (Pi.single ⟨g, rfl⟩ (1 : L)))).1) *
            η.1 ⟨f', hf'_top⟩ = _
        rw [hcast_v i (b + 1 - j) hi_top ⟨g, rfl⟩ ⟨g, hi_top⟩ rfl]
      · rw [dif_neg (fun h => hi_top h.2.2.2)]
        simp only [phiW_Mod, LinearMap.coe_mk, AddHom.coe_mk]
        rw [dif_neg (by omega : ¬ (leftPos g).card = b + 1 - (-q).toNat)]
        simp only [LinearMap.zero_apply, map_zero]; rfl
    · rw [dif_neg (fun h => hdeg (by omega))]
      simp only [homModToMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
      rw [dif_neg hdeg]
  · dsimp only [phiW_mat]; rw [dif_neg hrg, dif_neg (fun h => hrg ⟨h.1, h.2.1⟩)]; rfl

lemma phiW_mat_single_map {L₁ L₂ E V : Type} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (σ : L₁ →ₐ[ℂ] L₂) (θ : V → L₁) (b : ℕ)
    (η₁ : SymMod L₁ E V (b + 1) (b + 1)) (η₂ : SymMod L₂ E V (b + 1) (b + 1))
    (hη : ∀ h, η₂.1 h = σ (η₁.1 h)) (q : ℤ) (f : Fin (b + 1) → E ⊕ V) :
    (phiW_mat θ b η₁ q (Pi.single f (1 : L₁))).map σ =
      phiW_mat (fun v => σ (θ v)) b η₂ q (Pi.single f (1 : L₂)) := by
  refine Matrix.ext fun f' g => ?_
  rw [Matrix.map_apply, phiW_mat_apply_entry, phiW_mat_apply_entry]
  split_ifs with h
  · dsimp only
    rw [map_mul, map_mul,
      show σ (triSign L₁ (-q).toNat) = triSign L₂ (-q).toNat from triSign_mapRing σ.toRingHom _,
      show σ (dotT L₁ _ _) = _ from dotT_mapRingW σ.toRingHom _ _, ← hη]
    congr 2; congr 1
    · funext h₁; change σ _ = _; rw [← reynoldsT_mapAlgW σ]
      refine congrFun (congrArg Subtype.val (congrArg (reynoldsT L₂ E V (b + 1) (b + 1 - (-q).toNat)) ?_)) h₁
      funext x; dsimp [restrictToTIdxW]
      by_cases hx : x.1 = f
      · subst hx; simp
      · simp [Pi.single_eq_of_ne hx]
    · funext h₁; change σ _ = _; rw [← reynoldsT_mapAlgW σ]
      refine congrFun (congrArg Subtype.val (congrArg (reynoldsT L₂ E V (b + 1) (b + 1 - (-q).toNat)) ?_)) h₁
      funext x
      by_cases hx : x = ⟨g, h.2.2.2⟩
      · subst hx; simp
      · simp [Pi.single_eq_of_ne hx]
  · exact map_zero σ

lemma phiW_mat_sum_single {L₁ L₂ E V : Type} [CommRing L₁] [Algebra ℂ L₁] [CommRing L₂] [Algebra ℂ L₂]
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (σ : L₁ →ₐ[ℂ] L₂) (θ : V → L₁) (b : ℕ)
    (η₁ : SymMod L₁ E V (b + 1) (b + 1)) (η₂ : SymMod L₂ E V (b + 1) (b + 1))
    (hη : ∀ h, η₂.1 h = σ (η₁.1 h)) (q : ℤ) (u : (Fin (b + 1) → E ⊕ V) → L₂) :
    (∑ f, u f • (phiW_mat θ b η₁ q (Pi.single f (1 : L₁))).map σ) =
      phiW_mat (fun v => σ (θ v)) b η₂ q u := by
  have hu : u = ∑ f, u f • Pi.single f (1 : L₂) := by
    funext g; rw [Finset.sum_apply, Finset.sum_eq_single g]
    · simp
    · intro f _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
    · intro h; exact absurd (Finset.mem_univ g) h
  conv_rhs => rw [hu, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, phiW_mat_single_map σ θ b η₁ η₂ hη]

lemma isHomogeneous_reynoldsT_zeroW {m : ℕ} {E V : Type} {r i : ℕ}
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

lemma phiW_mat_cStd_isHomogeneous (a b : ℕ) (p : ℤ)
    (f f' g : Fin (b + 1) → EIdx a (b + 2) ⊕ VIdx a (b + 2)) :
    (phiW_mat (cStd a (b + 2)) b (ηSym a (b + 2) (by omega)) p (Pi.single f 1) f' g).IsHomogeneous ((b + 1) * a) := by
  let R := MvPolynomial (Fin ((b + 2) + 1)) ℂ
  rw [phiW_mat_apply_entry]
  split_ifs with h
  · have ht : (triSign R (-p).toNat).IsHomogeneous 0 := by
      dsimp only [triSign]
      rcases Nat.even_or_odd ((-p).toNat * ((-p).toNat - 1) / 2) with hev | hodd
      · rw [hev.neg_one_pow]; exact MvPolynomial.isHomogeneous_one _ _
      · rw [hodd.neg_one_pow]; exact (MvPolynomial.isHomogeneous_one _ _).neg
    have hdot : (dotT R
        (reynoldsT R (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) (b + 1 - (-p).toNat)
          (restrictToTIdxW (Pi.single f (1 : R)))).1
        (reynoldsT R (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) (b + 1 - (-p).toNat)
          (Pi.single ⟨g, h.2.2.2⟩ (1 : R))).1).IsHomogeneous 0 := by
      dsimp only [dotT]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ => ?_
      have h1 : ((reynoldsT R (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) (b + 1 - (-p).toNat)
          (restrictToTIdxW (Pi.single f (1 : R)))).1 x).IsHomogeneous 0 :=
        isHomogeneous_reynoldsT_zeroW _ (fun y => by
          dsimp [restrictToTIdxW]; by_cases hy : y.1 = f
          · subst hy; simp [MvPolynomial.isHomogeneous_one]
          · simp [Pi.single_eq_of_ne hy, MvPolynomial.isHomogeneous_zero]) x
      have h2 : ((reynoldsT R (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) (b + 1 - (-p).toNat)
          (Pi.single ⟨g, h.2.2.2⟩ (1 : R))).1 x).IsHomogeneous 0 :=
        isHomogeneous_reynoldsT_zeroW _ (fun y => by
          by_cases hy : y = ⟨g, h.2.2.2⟩
          · subst hy; simp [MvPolynomial.isHomogeneous_one]
          · simp [Pi.single_eq_of_ne hy, MvPolynomial.isHomogeneous_zero]) x
      simpa using h1.mul h2
    have hη : ((ηSym a (b + 2) (by omega)).1 ⟨f', h.2.2.1⟩).IsHomogeneous ((b + 1) * a) := by
      have hm := ηPoly_mem_Homog (a := a) (b := b + 2) (by omega) ⟨f', h.2.2.1⟩
      exact isHomogeneous_iff_mem_Homog.mpr hm
    have hm := (ht.mul hdot).mul hη
    simpa using hm
  · exact MvPolynomial.isHomogeneous_zero _ _ _

lemma Wmat_eq_M_entry_H4W (a b : ℕ) (e : EIdx a (b + 2)) (v : VIdx a (b + 2)) :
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

lemma Mmat_mapRing_H4W {L₁ L₂ E V : Type} [CommRing L₁] [CommRing L₂]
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

lemma diffSym_ηSymMap_zero {a b : ℕ} (ha : 1 ≤ a) {L : Type} [CommRing L] [Algebra ℂ L]
    (σ : MvPolynomial (Fin ((b + 2) + 1)) ℂ →+* L) :
    diffSym L (fun v e => σ (Wmat a (b + 2) e v)) (b + 1) b (ηSymMap (by omega) σ) = 0 := by
  apply Subtype.ext; funext g
  have hglob := congrFun (congrArg Subtype.val (diffSym_ηSym_eq_zero ha (by omega : 2 ≤ b + 2))) g
  have hσ0 := congrArg σ hglob
  simp only [Submodule.coe_zero, Pi.zero_apply, map_zero] at hσ0
  change (diffSym L (fun v e => σ (Wmat a (b + 2) e v)) (b + 1) b (ηSymMap (by omega) σ)).1 g = 0
  rw [← hσ0]
  simp only [diffSym, diffT, LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split
  · rename_i _ hg
    split
    · exact (map_zero σ).symm
    · rename_i _ hg'; rw [hg] at hg'; cases hg'
  · rename_i v hg
    split
    · rename_i _ hg'; rw [hg] at hg'; cases hg'
    · rename_i v' hg'; rw [hg] at hg'; injection hg' with hv; subst hv
      simp only [map_mul, map_pow, map_neg, map_one, map_sum]; rfl

lemma isUnit_mapSym_ηSymMap_top {a b : ℕ} (ha : 1 ≤ a) {L : Type} [CommRing L] [Algebra ℂ L]
    (σ : MvPolynomial (Fin ((b + 2) + 1)) ℂ →+* L)
    (S : SplitModelData L (EIdx a (b + 2)) (VIdx a (b + 2)) (Fin (b + 1)) Unit
      (Matrix.of (fun v e => σ (Wmat a (b + 2) e v))))
    (eC : Fin (b + 1) ⊕ Fin ((b + 2) * a) ≃ EIdx a (b + 2)) (r₀ : VIdx a (b + 2))
    (hunit : IsUnit ((Matrix.of (fun v e => σ (Wmat a (b + 2) e v))).submatrix r₀.succAbove (eC ∘ .inr)).det) :
    IsUnit ((mapSym L S.pE S.pV (b + 1) (b + 1) (ηSymMap (by omega) σ)).1 (topIdx (b + 1))) := by
  let m := b + 2
  let ηL := ηSymMap (a := a) (b := m) (by omega) σ
  let f₀ : TIdx (EIdx a m) (VIdx a m) (b + 1) (b + 1) :=
    ⟨fun t => Sum.inl (eC (Sum.inl t)), by simp [leftPos]⟩
  have htop_f0 : topEOf f₀ = fun t => eC (Sum.inl t) := by
    funext t; exact (Sum.inl.inj (topEOf_spec f₀ t)).symm
  have hf0_inj : Function.Injective (topEOf f₀) := by
    rw [htop_f0]; intro t₁ t₂ h; exact Sum.inl.inj (eC.injective h)
  have hηf0_unit : IsUnit (ηL.1 f₀) := by
    have hcm := congrArg σ (cStd_mul_ηPoly (a := a) (b := m) (by omega) f₀ hf0_inj r₀)
    simp only [map_mul, map_pow, map_neg, map_one] at hcm
    have hcomp_img : ∀ j : Fin (m * a), ∃ j' : Fin (m * a), compEmb (by omega) (topEOf f₀) hf0_inj j = eC (Sum.inr j') := by
      intro j
      have hmem := Finset.orderEmbOfFin_mem (Finset.univ.image (topEOf f₀))ᶜ
        (by rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hf0_inj,
          Finset.card_univ, Fintype.card_fin]; omega) j
      rw [Finset.mem_compl, Finset.mem_image] at hmem
      cases hx : eC.symm (compEmb (by omega) (topEOf f₀) hf0_inj j) with
      | inl t =>
        exfalso; apply hmem; refine ⟨t, Finset.mem_univ _, ?_⟩
        rw [congrFun htop_f0 t]; simpa [compEmb] using (congrArg eC hx).symm
      | inr j' => exact ⟨j', by simpa using congrArg eC hx⟩
    let πFun : Fin (m * a) → Fin (m * a) := fun j => Classical.choose (hcomp_img j)
    have hπSpec : ∀ j, compEmb (by omega) (topEOf f₀) hf0_inj j = eC (Sum.inr (πFun j)) :=
      fun j => Classical.choose_spec (hcomp_img j)
    have hπInj : Function.Injective πFun := fun j₁ j₂ h12 =>
      (compEmb (by omega) (topEOf f₀) hf0_inj).injective (by rw [hπSpec j₁, hπSpec j₂, h12])
    let π : Equiv.Perm (Fin (m * a)) := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπInj)
    have hmat_eq : σ.mapMatrix (minorMat (by omega) (topEOf f₀) hf0_inj r₀) =
        ((Matrix.of (fun v e => σ (Wmat a m e v))).submatrix r₀.succAbove (eC ∘ .inr)).submatrix id π := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, minorMat, Matrix.submatrix_apply,
        Function.comp_apply, id_eq, Matrix.of_apply, hπSpec j]
      rfl
    have hdet_eq : σ (minorMat (by omega) (topEOf f₀) hf0_inj r₀).det =
        (Equiv.Perm.sign π : ℤ) • ((Matrix.of (fun v e => σ (Wmat a m e v))).submatrix r₀.succAbove (eC ∘ .inr)).det := by
      rw [RingHom.map_det, hmat_eq, Matrix.det_permute', zsmul_eq_mul]
    have hunit_rhs : IsUnit (σ (unitSign (MvPolynomial (Fin (m + 1)) ℂ) (shufSign (by omega) (topEOf f₀) hf0_inj)) *
        ((-1 : L) ^ (r₀ : ℕ) * σ (minorMat (by omega) (topEOf f₀) hf0_inj r₀).det)) := by
      have hu1 : IsUnit (σ (unitSign (MvPolynomial (Fin (m + 1)) ℂ) (shufSign (by omega) (topEOf f₀) hf0_inj))) := by
        rcases Int.units_eq_one_or (shufSign (by omega) (topEOf f₀) hf0_inj) with h | h
        · rw [h, unitSign_one, map_one]; exact isUnit_one
        · rw [h, unitSign_neg_one, map_neg, map_one]; exact (isUnit_one (M := L)).neg
      have hu2 : IsUnit ((-1 : L) ^ (r₀ : ℕ)) := ((isUnit_one (M := L)).neg).pow _
      have hu3 : IsUnit (σ (minorMat (by omega) (topEOf f₀) hf0_inj r₀).det) := by
        rw [hdet_eq]
        rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
        · rw [h, Units.val_one, one_zsmul]; exact hunit
        · rw [h, Units.val_neg, Units.val_one, neg_one_zsmul]; exact hunit.neg
      exact hu1.mul (hu2.mul hu3)
    rw [← hcm] at hunit_rhs
    exact isUnit_of_mul_isUnit_right hunit_rhs
  have hdiff0 : diffSym L (Matrix.of (fun v e => σ (Wmat a (b + 2) e v))) (b + 1) b ηL = 0 :=
    diffSym_ηSymMap_zero ha σ
  have hretract : ηL = mapSym L S.iE S.iV (b + 1) (b + 1) (mapSym L S.pE S.pV (b + 1) (b + 1) ηL) := by
    have hh := S.homotopy_eq (b + 1) (b + 1) ηL
    have htop0 : homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (b + 1) (b + 1) ηL = 0 := by
      apply Subtype.ext; funext f
      have hle : (leftPos f.1).card ≤ Fintype.card (Fin (b + 1)) := Finset.card_le_univ _
      rw [Fintype.card_fin, f.2] at hle; omega
    dsimp only at hh
    rw [htop0, map_zero, hdiff0, map_zero, add_zero] at hh
    exact sub_eq_zero.mp hh.symm
  let c : L := (mapSym L S.pE S.pV (b + 1) (b + 1) ηL).1 (topIdx (b + 1))
  have hsmul := eq_smul_topGenSym L (b + 1) (mapSym L S.pE S.pV (b + 1) (b + 1) ηL)
  have hfactor : ηL.1 f₀ = c * (mapSym L S.iE S.iV (b + 1) (b + 1) (topGenSym L (b + 1))).1 f₀ := by
    have h1 := congrArg (fun z : SymMod L (EIdx a m) (VIdx a m) (b + 1) (b + 1) => z.1 f₀) hretract
    rw [hsmul, map_smul] at h1; exact h1
  rw [hfactor] at hηf0_unit
  exact isUnit_of_mul_isUnit_left hηf0_unit

end PhiWSplitLeaf


end H4Bridge

end MO181518

open Finset Matrix in
theorem OMA.solution : OMA.R_mo_181518_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  let ηR : MO181518.SymMod R E V (b + 1) (b + 1) := MO181518.ηSym a m (by omega)
  have hηR0 : MO181518.diffSym R φR (b + 1) b ηR = 0 := MO181518.diffSym_ηSym_eq_zero ha (by omega)
  have hθφR : ∀ e : E, ∑ v : V, cR v * φR v e = 0 := fun e => by
    have h := MO181518.Wmat_mul_cStd a m e
    calc ∑ v : V, cR v * φR v e = ∑ v : V, φR v e * cR v := Finset.sum_congr rfl fun v _ => mul_comm _ _
      _ = 0 := h
  have hW_eq : (fun (v : Fin (K + 1)) (e : Fin (K + b + 1)) => let q := e.1 + 1 - v.1
      if h : v.1 ≤ e.1 + 1 ∧ q ≤ m then ((m * v.1 : R) - K * q) * (MvPolynomial.X ⟨q, by omega⟩ : R) else 0) =
      Matrix.of φR := by
    refine Matrix.ext fun v e => (MO181518.Wmat_eq_M_entry_H4W a b e v).symm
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
        · rw [if_pos hupd, if_pos hupd, ← MO181518.Wmat_eq_M_entry_H4W a b e v]
        · rw [if_neg hupd, if_neg hupd]
  refine ⟨MO181518.phiW_mat cR b ηR, MO181518.phiW_mat_cStd_isHomogeneous a b, ?_, ?_⟩
  · -- Chain-map property over `R`:
    intro p u hu
    by_cases hrg : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0
    · rw [if_pos hrg] at hu
      obtain ⟨u₀, rfl⟩ := (MO181518.vec_mem_SL_iff u).mp hu
      let j : ℕ := (-p).toNat
      have hj : j ≤ b + 1 := by omega
      have hΦu := MO181518.phiW_mat_symToVec cR b j hj ηR p (by omega) u₀
      refine ⟨?_, ?_⟩
      · rw [hΦu]; exact MO181518.homModToMat_mem_IsHomL _
      · change _ * MO181518.phiW_mat cR b ηR p (MO181518.symToVec u₀) - _ = _
        have hch_congr : ∀ (M₁ : Matrix I I R), M₁ = MO181518.Mmat (b := b) φR →
            (M₁ * MO181518.phiW_mat cR b ηR p (MO181518.symToVec u₀) -
              (-1 : R) ^ p.natAbs • (MO181518.phiW_mat cR b ηR p (MO181518.symToVec u₀) * M₁) =
              MO181518.phiW_mat cR b ηR (p + 1) (M₁.transpose *ᵥ MO181518.symToVec u₀)) := by
          intro M₁ hM₁; subst hM₁
          rw [hΦu, MO181518.dH_homModToMat φR cR hθφR p]
          by_cases hj0 : j = 0
          · have hp0 : p = 0 := by omega
            subst hp0
            have h0 := MO181518.HomModDiff_phiW_Mod_zero R φR cR hθφR b ηR hηR0 u₀
            have heq0 : MO181518.castHomMod R (by omega : -(((- (0 : ℤ)).toNat : ℕ) : ℤ) = 0)
                (MO181518.phiW_Mod R cR b (- (0 : ℤ)).toNat hj ηR u₀) =
                MO181518.phiW_Mod R cR b 0 (Nat.zero_le _) ηR u₀ := rfl
            rw [heq0, h0, map_zero]
            dsimp only [MO181518.phiW_mat]; rw [dif_neg (by omega)]; rfl
          · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
            have hgen : ∀ (k : ℕ) (hk : k = j' + 1) (hk_le : k ≤ b + 1)
                (w : MO181518.SymMod R E V (b + 1) (b + 1 - k)) (hq : -(k : ℤ) = p),
                MO181518.homModToMat (MO181518.HomModDiff R φR cR hθφR b p
                  (MO181518.castHomMod R hq (MO181518.phiW_Mod R cR b k hk_le ηR w))) =
                MO181518.phiW_mat cR b ηR (p + 1) ((MO181518.Mmat (b := b) φR).transpose *ᵥ MO181518.symToVec w) := by
              intro k hk hk_le w hq; subst hk; subst hq
              have hcm := MO181518.HomModDiff_phiW_Mod R φR cR hθφR b j' hk_le ηR hηR0 w
              change MO181518.homModToMat (MO181518.HomModDiff R φR cR hθφR b (-((j' + 1 : ℕ) : ℤ))
                (MO181518.phiW_Mod R cR b (j' + 1) hk_le ηR w)) = _
              rw [hcm]
              have hmul : (MO181518.Mmat (b := b) φR).transpose *ᵥ MO181518.symToVec w =
                  MO181518.symToVec (MO181518.castSymMod R (by omega : (b + 1 - (j' + 1)) + 1 = b + 1 - j')
                    (MO181518.diffSymDual R φR (b + 1) (b + 1 - (j' + 1)) w)) := by
                have h1 := MO181518.Mmat_transpose_mulVec_symToVec φR w
                have h2 : ∀ (k₁ k₂ : ℕ) (hk12 : k₁ = k₂) (z : MO181518.SymMod R E V (b + 1) k₁),
                    MO181518.symToVec z = MO181518.symToVec (MO181518.castSymMod R hk12 z) := by
                  intro k₁ k₂ hk12; subst hk12; intro z; rfl
                exact h1.trans (h2 _ _ (by omega) _)
              rw [hmul, MO181518.phiW_mat_symToVec cR b j' (by omega) ηR (-((j' + 1 : ℕ) : ℤ) + 1) (by omega)]
              congr 1
            exact hgen j hj' hj u₀ (by omega)
        exact hch_congr _ hM_eq
    · rw [if_neg hrg, Set.mem_singleton_iff] at hu; subst hu
      refine ⟨?_, ?_⟩
      · rw [map_zero]
        exact ⟨fun _ _ _ => rfl, fun _ _ _ => by split_ifs <;> simp, fun _ _ _ => by split_ifs <;> simp, fun _ _ => by simp⟩
      · have h0 : ∀ (M₁ : Matrix I I R), M₁ * (MO181518.phiW_mat cR b ηR p 0) -
            (-1 : R) ^ p.natAbs • ((MO181518.phiW_mat cR b ηR p 0) * M₁) =
            MO181518.phiW_mat cR b ηR (p + 1) (M₁.transpose *ᵥ 0) := fun M₁ => by
          simp only [map_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, Matrix.mulVec_zero]
        exact h0 _
  · -- Split-local quasi-isomorphism over ANY `ℂ`-algebra `L`:
    intro L _ _ σ pE iE iV H eC r₀ hp1 hp2 hp3 hp4 hp5 hp6 hp7
    let φL : V → E → L := fun v e => σ (φR v e)
    let cL : V → L := fun v => σ (cR v)
    let ηL : MO181518.SymMod L E V (b + 1) (b + 1) := MO181518.ηSymMap (by omega) σ.toRingHom
    have hηL0 : MO181518.diffSym L φL (b + 1) b ηL = 0 := MO181518.diffSym_ηSymMap_zero ha σ.toRingHom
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
      rw [hM_eq]; exact MO181518.Mmat_mapRing_H4W σ.toRingHom φR
    let S : MO181518.SplitModelData L E V (Fin (b + 1)) Unit (Matrix.of φL) :=
      { pE := pE, iE := iE, pV := fun _ => cL, iV := iV, H := H
        hp := by rwa [hWL_eq] at hp1
        hi := by rwa [hWL_eq] at hp2
        hpiE := hp3, hpiV := hp4
        hHE := by rwa [hWL_eq] at hp5
        hHV := by rwa [hWL_eq] at hp6 }
    have hunit_sub : IsUnit ((Matrix.of φL).submatrix r₀.succAbove (eC ∘ .inr)).det := by
      rwa [hWL_eq] at hp7
    have hunit_η : IsUnit ((MO181518.mapSym L S.pE S.pV (b + 1) (b + 1) ηL).1 (MO181518.topIdx (b + 1))) :=
      MO181518.isUnit_mapSym_ηSymMap_top ha σ.toRingHom S eC r₀ hunit_sub
    have hQis_congr : ∀ (N : Matrix I I L), N = MO181518.Mmat (b := b) φL →
        (∀ p ≤ -2,
          (∀ u ∈ (if -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-(p + 1)).toNat → u f = 0) ∧
              ∀ f (s : Fin b), u (f ∘ Equiv.swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}),
            ∀ β ∈ {α : Matrix I I L | MO181518.IsHomL cL p α},
            N.transpose *ᵥ u = 0 → MO181518.phiW_mat cL b ηL (p + 1) u = N * β - (-1 : L) ^ p.natAbs • (β * N) →
            ∃ w ∈ (if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-p).toNat → u f = 0) ∧
              ∀ f (s : Fin b), u (f ∘ Equiv.swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}),
              u = N.transpose *ᵥ w) ∧
          (∀ γ ∈ {α : Matrix I I L | MO181518.IsHomL cL (p + 1) α},
            N * γ - (-1 : L) ^ (p + 1).natAbs • (γ * N) = 0 →
            ∃ u ∈ (if -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then {u : I → L | (∀ f, #{t | (f t).isLeft} ≠ b + 1 - (-(p + 1)).toNat → u f = 0) ∧
              ∀ f (s : Fin b), u (f ∘ Equiv.swap s.castSucc s.succ) = if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f} else {0}),
            ∃ β ∈ {α : Matrix I I L | MO181518.IsHomL cL p α},
              N.transpose *ᵥ u = 0 ∧ γ = MO181518.phiW_mat cL b ηL (p + 1) u + (N * β - (-1 : L) ^ p.natAbs • (β * N)))) := by
      intro N hN; subst hN
      intro p hp
      by_cases hrg1 : -(b + 1 : ℤ) ≤ p + 1
      · let j' : ℕ := (-(p + 1)).toNat - 1
        have hp_eq : p + 1 = -((j' + 1 : ℕ) : ℤ) := by omega
        have hj : j' + 1 ≤ b + 1 := by omega
        have hqis := MO181518.phiW_split_qis L S cL hθφL (fun _ => rfl) p j' hp_eq hj ηL hηL0 hunit_η
        constructor
        · intro u hu β hβ hMu hΦu
          rw [if_pos (by omega : -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0)] at hu
          obtain ⟨u₀, rfl⟩ := (MO181518.vec_mem_SL_iff u).mp hu
          let u₁ : MO181518.SymMod L E V (b + 1) (b + 1 - (j' + 1)) := MO181518.castSymMod L (by omega) u₀
          have hu_eq : MO181518.symToVec u₀ = MO181518.symToVec u₁ := by
            have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (z : MO181518.SymMod L E V (b + 1) k₁),
                MO181518.symToVec z = MO181518.symToVec (MO181518.castSymMod L hk z) := by
              intro k₁ k₂ hk; subst hk; intro z; rfl
            exact hgen _ _ (by omega) u₀
          rw [hu_eq] at hMu hΦu ⊢
          have hdu : (MO181518.castSymMod L (by omega : (b + 1 - (j' + 1)) + 1 = b + 1 - j')).toLinearMap.comp
              (MO181518.diffSymDual L φL (b + 1) (b + 1 - (j' + 1))) u₁ = 0 := by
            have h1 : MO181518.diffSymDual L φL (b + 1) (b + 1 - (j' + 1)) u₁ = 0 :=
              MO181518.symToVec_injective (by rw [← MO181518.Mmat_transpose_mulVec_symToVec φL u₁, map_zero]; exact hMu)
            simp [h1]
          let β₀ := MO181518.matToHomMod β hβ
          have hβ_eq : MO181518.homModToMat β₀ = β := MO181518.homModToMat_matToHomMod β hβ
          have hΦ_eq : MO181518.castHomMod L hp_eq.symm (MO181518.phiW_Mod L cL b (j' + 1) hj ηL u₁) =
              MO181518.HomModDiff L φL cL hθφL b p β₀ := by
            rw [← MO181518.matToHomMod_homModToMat (MO181518.castHomMod L hp_eq.symm (MO181518.phiW_Mod L cL b (j' + 1) hj ηL u₁)),
                ← MO181518.matToHomMod_homModToMat (MO181518.HomModDiff L φL cL hθφL b p β₀)]
            have hmat : MO181518.homModToMat (MO181518.castHomMod L hp_eq.symm (MO181518.phiW_Mod L cL b (j' + 1) hj ηL u₁)) =
                MO181518.homModToMat (MO181518.HomModDiff L φL cL hθφL b p β₀) := by
              rw [← MO181518.phiW_mat_symToVec cL b (j' + 1) hj ηL (p + 1) hp_eq.symm u₁,
                  ← MO181518.dH_homModToMat φL cL hθφL p β₀, hβ_eq]
              exact hΦu
            congr 1
          obtain ⟨w₁, hw₁⟩ := hqis.2 u₁ β₀ hdu hΦ_eq
          by_cases hlt : j' + 1 < b + 1
          · rw [if_pos (by omega : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0)]
            rw [dif_pos hlt] at hw₁
            have hcard0 : b + 1 - (j' + 2) = b + 1 - (-p).toNat := by omega
            let w₀ : MO181518.SymMod L E V (b + 1) (b + 1 - (-p).toNat) := MO181518.castSymMod L hcard0 w₁
            refine ⟨MO181518.symToVec w₀, MO181518.symToVec_mem_SL w₀, ?_⟩
            have hw_eq : MO181518.symToVec w₀ = MO181518.symToVec w₁ := by
              have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (z : MO181518.SymMod L E V (b + 1) k₁),
                  MO181518.symToVec (MO181518.castSymMod L hk z) = MO181518.symToVec z := by
                intro k₁ k₂ hk; subst hk; intro z; rfl
              exact hgen _ _ hcard0 w₁
            have hcast_eq : MO181518.symToVec u₁ =
                MO181518.symToVec (MO181518.diffSymDual L φL (b + 1) (b + 1 - (j' + 2)) w₁) := by
              rw [← hw₁]
              simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
              have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (z : MO181518.SymMod L E V (b + 1) k₁),
                  MO181518.symToVec (MO181518.castSymMod L hk z) = MO181518.symToVec z := by
                intro k₁ k₂ hk; subst hk; intro z; rfl
              exact hgen _ _ (by omega) _
            rw [hw_eq, hcast_eq]
            exact (MO181518.Mmat_transpose_mulVec_symToVec φL w₁).symm
          · rw [if_neg (by omega : ¬ (-(b + 1 : ℤ) ≤ p ∧ p ≤ 0))]
            rw [dif_neg hlt, LinearMap.zero_apply] at hw₁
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
          have hcard1 : b + 1 - (j' + 1) = b + 1 - (-(p + 1)).toNat := by omega
          let u₀ : MO181518.SymMod L E V (b + 1) (b + 1 - (-(p + 1)).toNat) := MO181518.castSymMod L hcard1 u₁
          have hu_eq : MO181518.symToVec u₀ = MO181518.symToVec u₁ := by
            have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (z : MO181518.SymMod L E V (b + 1) k₁),
                MO181518.symToVec (MO181518.castSymMod L hk z) = MO181518.symToVec z := by
              intro k₁ k₂ hk; subst hk; intro z; rfl
            exact hgen _ _ hcard1 u₁
          have hdu₁' : MO181518.diffSymDual L φL (b + 1) (b + 1 - (j' + 1)) u₁ = 0 := by
            apply (MO181518.castSymMod L (by omega : (b + 1 - (j' + 1)) + 1 = b + 1 - j')).injective
            rw [map_zero]; exact hdu₁
          refine ⟨MO181518.symToVec u₀, ?_, MO181518.homModToMat β₀, MO181518.homModToMat_mem_IsHomL β₀, ?_, ?_⟩
          · rw [if_pos (by omega : -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0)]
            exact MO181518.symToVec_mem_SL u₀
          · rw [hu_eq]
            change (MO181518.Mmat (b := b) φL).transpose.mulVecLin (MO181518.symToVec u₁) = 0
            rw [MO181518.Mmat_transpose_mulVec_symToVec, hdu₁', map_zero]
          · simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hγ_dec
            rw [hu_eq, MO181518.phiW_mat_symToVec cL b (j' + 1) hj ηL (p + 1) hp_eq.symm u₁,
                MO181518.dH_homModToMat φL cL hθφL p β₀, ← map_add, hγ_dec, hγ_eq]
      · have hex := MO181518.HomMod_split_exact_below L S cL hθφL (fun _ => rfl) p (by omega)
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
    · rw [← MO181518.phiW_mat_sum_single σ cR b ηR ηL (fun _ => rfl) (p + 1) u]; exact hΦu
    · obtain ⟨u, hu, β, hβ, hMu, hγ_eq⟩ := hq.2 γ hγ hdγ
      refine ⟨u, hu, β, hβ, hMu, ?_⟩
      rw [MO181518.phiW_mat_sum_single σ cR b ηR ηL (fun _ => rfl) (p + 1) u]; exact hγ_eq
