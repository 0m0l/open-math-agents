import OMAReductions.R_mo_181518_R1_H2_R1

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
lemma Homog_subsingleton_of_neg {b : ℕ} {m : ℤ} (hm : m < 0) : Subsingleton (Homog b m) := by
  refine ⟨fun p q => Subtype.ext ?_⟩
  have hzero : ∀ x : Homog b m, x.1 = 0 := by
    intro x
    by_contra hne
    have hne_supp : x.1.support ≠ ∅ := fun hemp =>
      hne (MvPolynomial.support_eq_empty.mp hemp)
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hne_supp
    have heq := x.2 s hs
    have hnn : (0 : ℤ) ≤ ∑ i : Fin (b + 1), (s i : ℤ) :=
      Finset.sum_nonneg fun i _ => Int.natCast_nonneg (s i)
    omega
  rw [hzero p, hzero q]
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
lemma X_mul_mem_Homog {b : ℕ} (k : Fin (b + 1)) {m : ℤ} {p : MvPolynomial (Fin (b + 1)) ℂ}
    (hp : p ∈ Homog b m) : MvPolynomial.X k * p ∈ Homog b (m + 1) := by
  classical
  intro s hs
  have hcoeff : coeff s (MvPolynomial.X k * p) ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_X_mul'] at hcoeff
  split_ifs at hcoeff with hk
  · have hmem : s - Finsupp.single k 1 ∈ p.support := MvPolynomial.mem_support_iff.mpr hcoeff
    have hsum := hp (s - Finsupp.single k 1) hmem
    have hsk : 1 ≤ s k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk)
    have hsplit : (∑ i : Fin (b + 1), (s i : ℤ)) =
        (∑ i : Fin (b + 1), ((s - Finsupp.single k (1 : ℕ)) i : ℤ)) +
        (∑ i : Fin (b + 1), ((Finsupp.single k (1 : ℕ)) i : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with hik
      · subst hik; omega
      · simp
    have h1 : (∑ i : Fin (b + 1), ((Finsupp.single k (1 : ℕ)) i : ℤ)) = 1 := by
      simp [Finsupp.single_apply]
    omega
  · exact absurd rfl hcoeff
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
def castHomog {b : ℕ} {m₁ m₂ : ℤ} (h : m₁ = m₂) : Homog b m₁ →ₗ[ℂ] Homog b m₂ where
  toFun p := ⟨p.1, h ▸ p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def homogMulZ (b : ℕ) (k : Fin (b + 1)) (m : ℤ) :
    Homog b m →ₗ[ℂ] Homog b (m + 1) where
  toFun p := ⟨MvPolynomial.X k * p.1, X_mul_mem_Homog k p.2⟩
  map_add' p q := Subtype.ext (mul_add _ p.1 q.1)
  map_smul' c p := Subtype.ext (by
    change MvPolynomial.X k * (c • p.1) = c • (MvPolynomial.X k * p.1)
    rw [mul_smul_comm])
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
lemma comm_castComp {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) {n₁ n₂ : ℤ} (h : n₁ = n₂)
    (x : M.comp n₁) :
    f.toFun n₂ (castComp M h x) = castComp N h (f.toFun n₁ x) := by
  subst h; rfl
end GradedHom
noncomputable def RMod (b : ℕ) (k : ℤ) : GradedMod b where
  comp n := Homog b (n + k)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  mulZ j n := (castHomog (by omega : (n + k) + 1 = (n + 1) + k)).comp (homogMulZ b j (n + k))
  mulZ_comm i j n x := Subtype.ext (mul_left_comm _ _ _)
lemma RMod_mulZ_val {b : ℕ} (k : ℤ) (j : Fin (b + 1)) (n : ℤ) (x : (RMod b k).comp n) :
    ((RMod b k).mulZ j n x).1 = MvPolynomial.X j * x.1 := rfl
lemma castComp_RMod_val {b : ℕ} (k : ℤ) {n₁ n₂ : ℤ} (h : n₁ = n₂) (x : (RMod b k).comp n₁) :
    (castComp (RMod b k) h x).1 = x.1 := by
  subst h; rfl
def zeroGraded (b : ℕ) : GradedMod b where
  comp _ := PUnit
  addCommGroup _ := inferInstance
  module _ := inferInstance
  mulZ _ _ := 0
  mulZ_comm _ _ _ _ := rfl
def shiftGraded {b : ℕ} (M : GradedMod b) (k : ℤ) : GradedMod b where
  comp n := M.comp (n + k)
  addCommGroup n := M.addCommGroup (n + k)
  module n := M.module (n + k)
  mulZ j n := (castComp M (by omega)).comp (M.mulZ j (n + k))
  mulZ_comm i j n x := by
    simp only [LinearMap.comp_apply, castComp_mulZ, castComp_trans]
    rw [M.mulZ_comm i j (n + k) x]
def shiftHom {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) (k : ℤ) :
    GradedHom (shiftGraded M k) (shiftGraded N k) where
  toFun n := f.toFun (n + k)
  comm_mulZ j n x := by
    change f.toFun ((n + 1) + k) (castComp M (by omega) (M.mulZ j (n + k) x)) =
      castComp N (by omega) (N.mulZ j (n + k) (f.toFun (n + k) x))
    rw [f.comm_castComp]
    exact congrArg (castComp N _) (f.comm_mulZ j (n + k) x)
def piGraded {b : ℕ} (ι : Type) (F : ι → GradedMod b) : GradedMod b where
  comp n := ∀ i : ι, (F i).comp n
  addCommGroup _ := inferInstance
  module _ := inferInstance
  mulZ k n :=
    { toFun := fun x i => (F i).mulZ k n (x i)
      map_add' := fun x y => by ext i; exact map_add _ _ _
      map_smul' := fun c x => by ext i; exact map_smul _ _ _ }
  mulZ_comm i j n x := by
    funext idx
    exact (F idx).mulZ_comm i j n (x idx)
def cokerGraded {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) : GradedMod b where
  comp n := N.comp n ⧸ LinearMap.range (f.toFun n)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  mulZ k n := Submodule.mapQ (LinearMap.range (f.toFun n)) (LinearMap.range (f.toFun (n + 1)))
    (N.mulZ k n) (by
      rintro y ⟨x, rfl⟩
      exact ⟨M.mulZ k n x, f.comm_mulZ k n x⟩)
  mulZ_comm i j n x := by
    induction x using Quotient.inductionOn' with
    | h y =>
      change Submodule.Quotient.mk (N.mulZ i (n + 1) (N.mulZ j n y)) =
        Submodule.Quotient.mk (N.mulZ j (n + 1) (N.mulZ i n y))
      rw [N.mulZ_comm i j n y]
def cokerProj {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) : GradedHom N (cokerGraded f) where
  toFun n := Submodule.mkQ (LinearMap.range (f.toFun n))
  comm_mulZ _ _ _ := rfl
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
lemma mulList_comm_hom {b : ℕ} {M N : GradedMod b} (f : GradedHom M N)
    (l : List (Fin (b + 1))) (n : ℤ) (x : M.comp n) :
    f.toFun (n + l.length) (mulList M l n x) = mulList N l n (f.toFun n x) := by
  induction l with
  | nil =>
    simpa [mulList] using f.comm_castComp (by simp) x
  | cons k l ih =>
    simp only [mulList, LinearMap.comp_apply]
    rw [f.comm_castComp, f.comm_mulZ, ih]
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
lemma locStep_comm_hom {b : ℕ} {M N : GradedMod b} (f : GradedHom M N)
    (I : Finset (Fin (b + 1))) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (x : M.comp ((t₁ : ℤ) * I.card)) :
    f.toFun ((t₂ : ℤ) * I.card) (locStep M I h x) = locStep N I h (f.toFun ((t₁ : ℤ) * I.card) x) := by
  simp only [locStep, LinearMap.comp_apply]
  rw [f.comm_castComp, mulList_comm_hom]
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
def locMap {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) (I : Finset (Fin (b + 1))) :
    Loc0 M I →ₗ[ℂ] Loc0 N I where
  toFun := Quotient.lift (fun a : PreLoc M I => locMk N I a.1 (f.toFun ((a.1 : ℤ) * I.card) a.2))
    (fun a₁ a₂ ⟨t, h₁, h₂, hh⟩ => by
      rw [locMk_eq_iff]
      exact ⟨t, h₁, h₂, by rw [← locStep_comm_hom, ← locStep_comm_hom, hh]⟩)
  map_add' x y := by
    induction x using Quotient.inductionOn' with | h a =>
    induction y using Quotient.inductionOn' with | h c =>
    let t := max a.1 c.1
    change Quotient.lift _ _ (locMk M I a.1 a.2 + locMk M I c.1 c.2) =
      locMk N I a.1 _ + locMk N I c.1 _
    rw [← locMk_step M I (le_max_left a.1 c.1), ← locMk_step M I (le_max_right a.1 c.1),
        locMk_add_same, ← locMk_step N I (le_max_left a.1 c.1),
        ← locMk_step N I (le_max_right a.1 c.1), locMk_add_same]
    change locMk N I t (f.toFun _ _) = locMk N I t _
    simp only [map_add, locStep_comm_hom]
  map_smul' c x := by
    induction x using Quotient.inductionOn' with | h a =>
    change locMk N I a.1 (f.toFun _ (c • a.2)) = locMk N I a.1 (c • f.toFun _ a.2)
    rw [map_smul]
lemma locMap_locMk {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) (I : Finset (Fin (b + 1)))
    (t : ℕ) (x : M.comp ((t : ℤ) * I.card)) :
    locMap f I (locMk M I t x) = locMk N I t (f.toFun ((t : ℤ) * I.card) x) := rfl
lemma locMap_id {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) :
    locMap (GradedHom.id M) I = LinearMap.id := by
  ext x
  induction x using Quotient.inductionOn' with | h a => rfl
lemma locMap_comp {b : ℕ} {M N P : GradedMod b} (g : GradedHom N P) (f : GradedHom M N)
    (I : Finset (Fin (b + 1))) :
    locMap (g.comp f) I = (locMap g I).comp (locMap f I) := by
  ext x
  induction x using Quotient.inductionOn' with | h a => rfl
end Localization
section RModCechCohomology
lemma finsupp_symm_apply {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (Finsupp.equivFunOnFinite.symm f) i = f i := rfl
def piProjHom {b : ℕ} {ι : Type} (F : ι → GradedMod b) (i : ι) :
    GradedHom (piGraded ι F) (F i) where
  toFun _ := LinearMap.proj i
  comm_mulZ _ _ _ := rfl
lemma loc0_pi_ext {b : ℕ} {ι : Type} [Fintype ι] (F : ι → GradedMod b)
    (I : Finset (Fin (b + 1))) {x y : Loc0 (piGraded ι F) I}
    (h : ∀ i : ι, locMap (piProjHom F i) I x = locMap (piProjHom F i) I y) : x = y := by
  classical
  induction x using Quotient.inductionOn' with | h a =>
  induction y using Quotient.inductionOn' with | h c =>
  have hi : ∀ i : ι, ∃ N : ℕ, ∃ h₁ : a.1 ≤ N, ∃ h₂ : c.1 ≤ N,
      locStep (F i) I h₁ (a.2 i) = locStep (F i) I h₂ (c.2 i) := fun i =>
    (locMk_eq_iff (F i) I).mp (h i)
  let Nfun : ι → ℕ := fun i => Classical.choose (hi i)
  let N := max (max a.1 c.1) (Finset.univ.sup Nfun)
  have haN : a.1 ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hcN : c.1 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
  change locMk (piGraded ι F) I a.1 a.2 = locMk (piGraded ι F) I c.1 c.2
  rw [locMk_eq_iff]
  refine ⟨N, haN, hcN, ?_⟩
  funext i
  obtain ⟨h₁, h₂, heq⟩ := Classical.choose_spec (hi i)
  have hNi : Nfun i ≤ N := le_trans (Finset.le_sup (f := Nfun) (Finset.mem_univ i)) (le_max_right _ _)
  have hproj : ∀ (t : ℕ) (ht : t ≤ N) (z : (piGraded ι F).comp ((t : ℤ) * I.card)),
      locStep (piGraded ι F) I ht z i = locStep (F i) I ht (z i) := fun t ht z =>
    locStep_comm_hom (piProjHom F i) I ht z
  rw [hproj a.1 haN a.2, hproj c.1 hcN c.2,
      ← locStep_trans (F i) I h₁ hNi, heq, locStep_trans (F i) I h₂ hNi]
lemma loc0_pi_surj {b : ℕ} {ι : Type} [Fintype ι] (F : ι → GradedMod b)
    (I : Finset (Fin (b + 1))) (y : ∀ i : ι, Loc0 (F i) I) :
    ∃ x : Loc0 (piGraded ι F) I, ∀ i : ι, locMap (piProjHom F i) I x = y i := by
  classical
  let tfun : ι → ℕ := fun i => (Quotient.out (y i)).1
  let N := Finset.univ.sup tfun
  have hle : ∀ i : ι, tfun i ≤ N := fun i => Finset.le_sup (f := tfun) (Finset.mem_univ i)
  let xcomp : (piGraded ι F).comp ((N : ℤ) * I.card) :=
    fun i => locStep (F i) I (hle i) (Quotient.out (y i)).2
  refine ⟨locMk (piGraded ι F) I N xcomp, fun i => ?_⟩
  rw [locMap_locMk]
  change locMk (F i) I N (locStep (F i) I (hle i) (Quotient.out (y i)).2) = y i
  rw [locMk_step]
  exact Quotient.out_eq (y i)
end RModCechCohomology
section TotalComplex
structure GradedCpx (b : ℕ) where
  obj : ℤ → GradedMod b
  d : ∀ p : ℤ, GradedHom (obj p) (obj (p + 1))
  d_comp_d : ∀ (p n : ℤ) (x : (obj p).comp n),
    (d (p + 1)).toFun n ((d p).toFun n x) = 0
structure CpxHom {b : ℕ} (C D : GradedCpx b) where
  f : ∀ p : ℤ, GradedHom (C.obj p) (D.obj p)
  comm : ∀ (p n : ℤ) (x : (C.obj p).comp n),
    (D.d p).toFun n ((f p).toFun n x) = (f (p + 1)).toFun n ((C.d p).toFun n x)
def CpxHom.id {b : ℕ} (C : GradedCpx b) : CpxHom C C where
  f p := GradedHom.id (C.obj p)
  comm _ _ _ := rfl
def CpxHom.comp {b : ℕ} {C D E : GradedCpx b} (ψ : CpxHom D E) (φ : CpxHom C D) :
    CpxHom C E where
  f p := (ψ.f p).comp (φ.f p)
  comm p n x := by
    simp only [GradedHom.comp, LinearMap.comp_apply, ψ.comm, φ.comm]
def shiftCpx {b : ℕ} (C : GradedCpx b) (k : ℤ) : GradedCpx b where
  obj p := shiftGraded (C.obj p) k
  d p := shiftHom (C.d p) k
  d_comp_d p n x := C.d_comp_d p (n + k) x
def IsQisOn {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) (I : Finset (Fin (b + 1))) : Prop :=
  ∀ p : ℤ,
    (∀ y : Loc0 (D.obj (p + 1)) I, locMap (D.d (p + 1)) I y = 0 →
      ∃ (x : Loc0 (C.obj (p + 1)) I) (w : Loc0 (D.obj p) I),
        locMap (C.d (p + 1)) I x = 0 ∧ locMap (φ.f (p + 1)) I x + locMap (D.d p) I w = y) ∧
    (∀ (x : Loc0 (C.obj (p + 1)) I) (w : Loc0 (D.obj p) I),
      locMap (C.d (p + 1)) I x = 0 →
      locMap (φ.f (p + 1)) I x = locMap (D.d p) I w →
      ∃ v : Loc0 (C.obj p) I, locMap (C.d p) I v = x)
def IsLocalQis {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) : Prop :=
  ∀ k : Fin (b + 1), IsQisOn φ {k}
lemma locMap_comm_cpxHom {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) (I : Finset (Fin (b + 1)))
    (p : ℤ) (x : Loc0 (C.obj p) I) :
    locMap (D.d p) I (locMap (φ.f p) I x) = locMap (φ.f (p + 1)) I (locMap (C.d p) I x) := by
  induction x using Quotient.inductionOn' with | h a =>
  change locMk (D.obj (p + 1)) I a.1 ((D.d p).toFun _ ((φ.f p).toFun _ a.2)) =
    locMk (D.obj (p + 1)) I a.1 ((φ.f (p + 1)).toFun _ ((C.d p).toFun _ a.2))
  rw [φ.comm]
end TotalComplex

section StandardBinaryForm
noncomputable def GPolyStd (b : ℕ) : Polynomial (MvPolynomial (Fin (b + 1)) ℂ) :=
  ∑ j : Fin (b + 1), Polynomial.C (MvPolynomial.X j) * Polynomial.X ^ j.1
noncomputable def cStd (a b : ℕ) (r : Fin (b * a + 1)) : MvPolynomial (Fin (b + 1)) ℂ :=
  ((GPolyStd b) ^ a).coeff r.1
noncomputable def psiStd (a b : ℕ) :
    MvPolynomial (Fin (b * a + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (b + 1)) ℂ :=
  MvPolynomial.aeval (cStd a b)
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
noncomputable def dehomRing (b : ℕ) (k : Fin (b + 1)) :
    MvPolynomial (Fin (b + 1)) ℂ →ₐ[ℂ] AffRing b :=
  MvPolynomial.aeval (k.insertNth (1 : AffRing b) (fun j : Fin b => MvPolynomial.X j))
lemma dehomRing_X_self (b : ℕ) (k : Fin (b + 1)) :
    dehomRing b k (MvPolynomial.X k) = 1 := by
  simp [dehomRing]
lemma dehomRing_mulList_singleton {b : ℕ} (k : Fin (b + 1)) (m : ℤ) (s : ℕ) (n : ℤ)
    (p : (RMod b m).comp n) :
    dehomRing b k (mulList (RMod b m) (repList s (listOf ({k} : Finset (Fin (b + 1))))) n p).1 =
      dehomRing b k p.1 := by
  have hlist : listOf ({k} : Finset (Fin (b + 1))) = [k] := by simp [listOf]
  rw [hlist]
  induction s generalizing n p with
  | zero =>
    change dehomRing b k (castComp (RMod b m) _ p).1 = _
    rw [castComp_RMod_val]
  | succ s ih =>
    rw [repList, List.singleton_append, mulList, LinearMap.comp_apply, LinearMap.comp_apply,
        castComp_RMod_val, RMod_mulZ_val, map_mul, dehomRing_X_self, one_mul]
    exact ih n p
noncomputable def dehomLoc (b : ℕ) (k : Fin (b + 1)) (m : ℤ) :
    Loc0 (RMod b m) {k} →ₗ[ℂ] AffRing b where
  toFun := Quotient.lift (fun a : PreLoc (RMod b m) {k} => dehomRing b k a.2.1)
    (fun a₁ a₂ ⟨N, h₁, h₂, hh⟩ => by
      have hstep : ∀ (t : ℕ) (ht : t ≤ N) (p : (RMod b m).comp ((t : ℤ) * ({k} : Finset _).card)),
          dehomRing b k (locStep (RMod b m) {k} ht p).1 = dehomRing b k p.1 := by
        intro t ht p
        simp only [locStep, LinearMap.comp_apply, castComp_RMod_val]
        exact dehomRing_mulList_singleton k m (N - t) _ p
      rw [← hstep a₁.1 h₁ a₁.2, hh, hstep a₂.1 h₂ a₂.2])
  map_add' x y := by
    induction x using Quotient.inductionOn' with | h a =>
    induction y using Quotient.inductionOn' with | h c =>
    change Quotient.lift _ _ (locMk _ {k} a.1 a.2 + locMk _ {k} c.1 c.2) =
      dehomRing b k a.2.1 + dehomRing b k c.2.1
    rw [← locMk_step _ {k} (le_max_left a.1 c.1), ← locMk_step _ {k} (le_max_right a.1 c.1),
        locMk_add_same]
    change dehomRing b k ((locStep (RMod b m) {k} (le_max_left a.1 c.1) a.2).1 +
      (locStep (RMod b m) {k} (le_max_right a.1 c.1) c.2).1) = _
    rw [map_add]
    simp only [locStep, LinearMap.comp_apply, castComp_RMod_val, dehomRing_mulList_singleton]
  map_smul' c x := by
    induction x using Quotient.inductionOn' with | h a =>
    change dehomRing b k (c • a.2.1) = c • dehomRing b k a.2.1
    exact map_smul _ c a.2.1
lemma dehomLoc_locMk (b : ℕ) (k : Fin (b + 1)) (m : ℤ) (t : ℕ)
    (p : (RMod b m).comp ((t : ℤ) * ({k} : Finset (Fin (b + 1))).card)) :
    dehomLoc b k m (locMk (RMod b m) {k} t p) = dehomRing b k p.1 := rfl
noncomputable def homogPoly (b : ℕ) (k : Fin (b + 1)) (d : ℕ) (q : AffRing b) :
    MvPolynomial (Fin (b + 1)) ℂ :=
  ∑ s ∈ q.support,
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm
        (k.insertNth (d - ∑ j : Fin b, s j) (fun j : Fin b => s j)))
      (coeff s q)
lemma homogPoly_mem_Homog (b : ℕ) (k : Fin (b + 1)) (d : ℕ) (q : AffRing b)
    (hd : q.totalDegree ≤ d) :
    homogPoly b k d q ∈ Homog b (d : ℤ) := by
  refine Submodule.sum_mem _ fun s hs => ?_
  intro u hu
  have hu_eq : u = Finsupp.equivFunOnFinite.symm
      (k.insertNth (d - ∑ j : Fin b, s j) (fun j : Fin b => s j)) := by
    by_contra hne
    have hc0 : coeff u (MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm
          (k.insertNth (d - ∑ j : Fin b, s j) (fun j : Fin b => s j)))
        (coeff s q)) = 0 := by
      rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
    exact (MvPolynomial.mem_support_iff.mp hu) hc0
  subst hu_eq
  have hle : (∑ j : Fin b, s j) ≤ d := by
    have h1 : (s.sum fun _ e => e) ≤ q.totalDegree :=
      Finset.le_sup (f := fun s : Fin b →₀ ℕ => s.sum fun _ e => e) hs
    have h2 : (∑ j : Fin b, s j) = s.sum fun _ e => e := by
      simp [Finsupp.sum_fintype]
    omega
  have hsum_nat : (∑ i : Fin (b + 1),
      (k.insertNth (d - ∑ j : Fin b, s j) (fun j : Fin b => s j)) i) = d := by
    rw [Fin.sum_univ_succAbove _ k, Fin.insertNth_apply_same]
    simp_rw [Fin.insertNth_apply_succAbove]
    omega
  have hsum_int : (∑ i : Fin (b + 1),
      ((Finsupp.equivFunOnFinite.symm
        (k.insertNth (d - ∑ j : Fin b, s j) (fun j : Fin b => s j)) i : ℕ) : ℤ)) = (d : ℤ) := by
    exact_mod_cast hsum_nat
  exact hsum_int
lemma dehomRing_homogPoly (b : ℕ) (k : Fin (b + 1)) (d : ℕ) (q : AffRing b) :
    dehomRing b k (homogPoly b k d q) = q := by
  dsimp [homogPoly]
  rw [map_sum]
  conv_rhs => rw [q.as_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [dehomRing, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rw [Fin.prod_univ_succAbove _ k]
  simp only [finsupp_symm_apply, Fin.insertNth_apply_same, one_pow, one_mul,
    Fin.insertNth_apply_succAbove]
lemma homogPoly_dehomRing_eq (b : ℕ) (k : Fin (b + 1)) (d : ℕ) (p : MvPolynomial (Fin (b + 1)) ℂ)
    (hp : p ∈ Homog b (d : ℤ)) :
    homogPoly b k d (dehomRing b k p) = p := by
  have hdehom_mon : ∀ s : Fin (b + 1) →₀ ℕ,
      dehomRing b k (MvPolynomial.monomial s (coeff s p)) =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun j : Fin b => s (k.succAbove j))
          (coeff s p) := by
    intro s
    rw [dehomRing, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    rw [Fin.prod_univ_succAbove _ k]
    simp only [Fin.insertNth_apply_same, one_pow, one_mul, Fin.insertNth_apply_succAbove,
      finsupp_symm_apply]
  have hcoeff_dehom : ∀ u : Fin b →₀ ℕ,
      coeff u (dehomRing b k p) =
        if hle : (∑ j : Fin b, u j) ≤ d then
          coeff (Finsupp.equivFunOnFinite.symm
            (k.insertNth (d - ∑ j : Fin b, u j) (fun j : Fin b => u j))) p
        else 0 := by
    intro u
    conv_lhs => rw [p.as_sum, map_sum]
    simp_rw [hdehom_mon, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hle : (∑ j : Fin b, u j) ≤ d
    · rw [dif_pos hle]
      let s₀ : Fin (b + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (k.insertNth (d - ∑ j : Fin b, u j) (fun j : Fin b => u j))
      by_cases hs₀ : s₀ ∈ p.support
      · rw [Finset.sum_eq_single s₀]
        · rw [if_pos]
          ext j; simp [s₀]
        · intro s hs hne
          rw [if_neg]
          intro heq
          apply hne
          have hsum_s : (∑ i : Fin (b + 1), s i) = d := by exact_mod_cast hp s hs
          ext i
          refine Fin.succAboveCases k ?_ ?_ i
          · simp only [s₀, finsupp_symm_apply, Fin.insertNth_apply_same]
            have h1 := hsum_s
            rw [Fin.sum_univ_succAbove _ k] at h1
            have h2 : (∑ j : Fin b, s (k.succAbove j)) = ∑ j : Fin b, u j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj := DFunLike.congr_fun heq j
              simpa [finsupp_symm_apply] using hj
            omega
          · intro j
            simp only [s₀, finsupp_symm_apply, Fin.insertNth_apply_succAbove]
            have hj := DFunLike.congr_fun heq j
            simpa [finsupp_symm_apply] using hj
        · intro hnot; exact absurd hs₀ hnot
      · rw [MvPolynomial.notMem_support_iff.mp hs₀]
        refine Finset.sum_eq_zero fun s hs => ?_
        rw [if_neg]
        intro heq
        apply hs₀
        have hs_eq : s = s₀ := by
          have hsum_s : (∑ i : Fin (b + 1), s i) = d := by exact_mod_cast hp s hs
          ext i
          refine Fin.succAboveCases k ?_ ?_ i
          · simp only [s₀, finsupp_symm_apply, Fin.insertNth_apply_same]
            have h1 := hsum_s
            rw [Fin.sum_univ_succAbove _ k] at h1
            have h2 : (∑ j : Fin b, s (k.succAbove j)) = ∑ j : Fin b, u j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              have hj := DFunLike.congr_fun heq j
              simpa [finsupp_symm_apply] using hj
            omega
          · intro j
            simp only [s₀, finsupp_symm_apply, Fin.insertNth_apply_succAbove]
            have hj := DFunLike.congr_fun heq j
            simpa [finsupp_symm_apply] using hj
        exact hs_eq ▸ hs
    · rw [dif_neg hle]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [if_neg]
      intro heq
      apply hle
      have hsum_s : (∑ i : Fin (b + 1), s i) = d := by exact_mod_cast hp s hs
      rw [Fin.sum_univ_succAbove _ k] at hsum_s
      have h2 : (∑ j : Fin b, s (k.succAbove j)) = ∑ j : Fin b, u j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := DFunLike.congr_fun heq j
        simpa [finsupp_symm_apply] using hj
      omega
  apply MvPolynomial.ext
  intro s
  dsimp [homogPoly]
  rw [MvPolynomial.coeff_sum]
  by_cases hs : s ∈ p.support
  · have hsum_s : (∑ i : Fin (b + 1), s i) = d := by exact_mod_cast hp s hs
    let u₀ : Fin b →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j : Fin b => s (k.succAbove j)
    have hu₀_le : (∑ j : Fin b, u₀ j) ≤ d := by
      have h1 := hsum_s; rw [Fin.sum_univ_succAbove _ k] at h1
      have h2 : (∑ j : Fin b, u₀ j) = ∑ j : Fin b, s (k.succAbove j) := by simp [u₀]
      omega
    have hs_rec : Finsupp.equivFunOnFinite.symm
        (k.insertNth (d - ∑ j : Fin b, u₀ j) (fun j : Fin b => u₀ j)) = s := by
      ext i
      refine Fin.succAboveCases k ?_ ?_ i
      · simp only [finsupp_symm_apply, Fin.insertNth_apply_same]
        have h1 := hsum_s; rw [Fin.sum_univ_succAbove _ k] at h1
        have h2 : (∑ j : Fin b, u₀ j) = ∑ j : Fin b, s (k.succAbove j) := by simp [u₀]
        omega
      · intro j; simp [u₀]
    have hu₀_mem : u₀ ∈ (dehomRing b k p).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff_dehom, dif_pos hu₀_le, hs_rec]
      exact MvPolynomial.mem_support_iff.mp hs
    rw [Finset.sum_eq_single u₀]
    · rw [MvPolynomial.coeff_monomial, if_pos hs_rec, hcoeff_dehom, dif_pos hu₀_le, hs_rec]
    · intro u _ hne
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      apply hne
      ext j
      have hj := DFunLike.congr_fun heq (k.succAbove j)
      simpa [u₀, finsupp_symm_apply] using hj
    · intro hnot; exact absurd hu₀_mem hnot
  · rw [MvPolynomial.notMem_support_iff.mp hs]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with heq
    · rw [hcoeff_dehom]
      split_ifs with hle
      · rw [heq]; exact MvPolynomial.notMem_support_iff.mp hs
      · rfl
    · rfl
lemma dehomLoc_bijective (b : ℕ) (k : Fin (b + 1)) (m : ℤ) :
    Function.Bijective (dehomLoc b k m) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Quotient.inductionOn' with | h a =>
    change dehomRing b k a.2.1 = 0 at hx
    change locMk (RMod b m) {k} a.1 a.2 = locMk (RMod b m) {k} 0 0
    rw [locMk_eq_iff]
    let N := a.1 + m.natAbs
    have haN : a.1 ≤ N := Nat.le_add_right _ _
    have h0N : 0 ≤ N := Nat.zero_le _
    refine ⟨N, haN, h0N, ?_⟩
    rw [map_zero]
    apply Subtype.ext
    have hdeg_nonneg : 0 ≤ ((N : ℤ) * ({k} : Finset (Fin (b + 1))).card) + m := by
      simp only [Finset.card_singleton, Nat.cast_one, mul_one]; dsimp [N]; omega
    let d : ℕ := (((N : ℤ) * ({k} : Finset (Fin (b + 1))).card) + m).toNat
    have hd_eq : (d : ℤ) = ((N : ℤ) * ({k} : Finset (Fin (b + 1))).card) + m :=
      Int.toNat_of_nonneg hdeg_nonneg
    have hmem : (locStep (RMod b m) {k} haN a.2).1 ∈ Homog b (d : ℤ) := by
      rw [hd_eq]; exact (locStep (RMod b m) {k} haN a.2).2
    have hdeh : dehomRing b k (locStep (RMod b m) {k} haN a.2).1 = 0 := by
      simp only [locStep, LinearMap.comp_apply, castComp_RMod_val, dehomRing_mulList_singleton]
      exact hx
    calc (locStep (RMod b m) {k} haN a.2).1
        = homogPoly b k d (dehomRing b k (locStep (RMod b m) {k} haN a.2).1) :=
          (homogPoly_dehomRing_eq b k d _ hmem).symm
      _ = homogPoly b k d 0 := by rw [hdeh]
      _ = 0 := by simp [homogPoly]
  · intro q
    let t : ℕ := q.totalDegree + m.natAbs
    have hd_nn : 0 ≤ ((t : ℤ) * ({k} : Finset (Fin (b + 1))).card) + m := by
      simp only [Finset.card_singleton, Nat.cast_one, mul_one]; dsimp [t]; omega
    let d : ℕ := (((t : ℤ) * ({k} : Finset (Fin (b + 1))).card) + m).toNat
    have hd_eq : (d : ℤ) = ((t : ℤ) * ({k} : Finset (Fin (b + 1))).card) + m :=
      Int.toNat_of_nonneg hd_nn
    have hd_ge : q.totalDegree ≤ d := by
      have : (q.totalDegree : ℤ) ≤ (d : ℤ) := by
        rw [hd_eq]; simp only [Finset.card_singleton, Nat.cast_one, mul_one]; dsimp [t]; omega
      exact_mod_cast this
    have hp : homogPoly b k d q ∈ Homog b (((t : ℤ) * ({k} : Finset (Fin (b + 1))).card) + m) := by
      rw [← hd_eq]; exact homogPoly_mem_Homog b k d q hd_ge
    let p : (RMod b m).comp ((t : ℤ) * ({k} : Finset (Fin (b + 1))).card) := ⟨homogPoly b k d q, hp⟩
    refine ⟨locMk (RMod b m) {k} t p, ?_⟩
    rw [dehomLoc_locMk]
    exact dehomRing_homogPoly b k d q
noncomputable def dehomEquiv (b : ℕ) (k : Fin (b + 1)) (m : ℤ) :
    Loc0 (RMod b m) {k} ≃ₗ[ℂ] AffRing b :=
  LinearEquiv.ofBijective (dehomLoc b k m) (dehomLoc_bijective b k m)
theorem qis_of_localized_maximal {A : Type*} [CommRing A]
    {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
    [AddCommGroup C₀] [Module A C₀] [AddCommGroup C₁] [Module A C₁] [AddCommGroup C₂] [Module A C₂]
    [AddCommGroup D₀] [Module A D₀] [AddCommGroup D₁] [Module A D₁] [AddCommGroup D₂] [Module A D₂]
    (dC₀ : C₀ →ₗ[A] C₁) (dC₁ : C₁ →ₗ[A] C₂)
    (dD₀ : D₀ →ₗ[A] D₁) (dD₁ : D₁ →ₗ[A] D₂)
    (φ₁ : C₁ →ₗ[A] D₁)
    (hloc : ∀ (𝔪 : Ideal A) [𝔪.IsMaximal],
      (∀ y : LocalizedModule 𝔪.primeCompl D₁,
        LocalizedModule.map 𝔪.primeCompl dD₁ y = 0 →
        ∃ (x : LocalizedModule 𝔪.primeCompl C₁) (w : LocalizedModule 𝔪.primeCompl D₀),
          LocalizedModule.map 𝔪.primeCompl dC₁ x = 0 ∧
          LocalizedModule.map 𝔪.primeCompl φ₁ x + LocalizedModule.map 𝔪.primeCompl dD₀ w = y) ∧
      (∀ (x : LocalizedModule 𝔪.primeCompl C₁) (w : LocalizedModule 𝔪.primeCompl D₀),
        LocalizedModule.map 𝔪.primeCompl dC₁ x = 0 →
        LocalizedModule.map 𝔪.primeCompl φ₁ x = LocalizedModule.map 𝔪.primeCompl dD₀ w →
        ∃ v : LocalizedModule 𝔪.primeCompl C₀,
          LocalizedModule.map 𝔪.primeCompl dC₀ v = x)) :
    (∀ y : D₁, dD₁ y = 0 → ∃ (x : C₁) (w : D₀), dC₁ x = 0 ∧ φ₁ x + dD₀ w = y) ∧
    (∀ (x : C₁) (w : D₀), dC₁ x = 0 → φ₁ x = dD₀ w → ∃ v : C₀, dC₀ v = x) := by
  constructor
  · intro y hy
    let I : Ideal A :=
      { carrier := { s : A | ∃ (x : C₁) (w : D₀), dC₁ x = 0 ∧ φ₁ x + dD₀ w = s • y }
        zero_mem' := ⟨0, 0, map_zero _, by simp⟩
        add_mem' := fun {s₁ s₂} ⟨x₁, w₁, h1, e1⟩ ⟨x₂, w₂, h2, e2⟩ =>
          ⟨x₁ + x₂, w₁ + w₂, by rw [map_add, h1, h2, add_zero], by
            rw [map_add, map_add, add_smul, ← e1, ← e2]; abel⟩
        smul_mem' := fun r {s} ⟨x, w, h1, e1⟩ =>
          ⟨r • x, r • w, by rw [map_smul, h1, smul_zero], by
            rw [map_smul, map_smul, ← smul_add, e1, smul_smul, smul_eq_mul]⟩ }
    have h1I : (1 : A) ∈ I := by
      by_contra h1
      have hne : I ≠ ⊤ := fun htop => h1 (htop.symm ▸ Submodule.mem_top)
      obtain ⟨𝔪, h𝔪_max, hI𝔪⟩ := Ideal.exists_le_maximal I hne
      have := h𝔪_max
      have hyL : LocalizedModule.map 𝔪.primeCompl dD₁ (LocalizedModule.mk y 1) = 0 := by
        rw [LocalizedModule.map_mk, hy, LocalizedModule.zero_mk]
      obtain ⟨xL, wL, hdxL, heqL⟩ := (hloc 𝔪).1 (LocalizedModule.mk y 1) hyL
      induction xL using LocalizedModule.induction_on with | h x s₁ =>
      induction wL using LocalizedModule.induction_on with | h w s₂ =>
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : 𝔪.primeCompl),
          LocalizedModule.mk_eq] at hdxL
      rcases hdxL with ⟨u₁, hu₁⟩
      simp only [one_smul, smul_zero] at hu₁
      have heq_mk : LocalizedModule.mk (s₂.1 • φ₁ x + s₁.1 • dD₀ w) (s₁ * s₂) =
          LocalizedModule.mk y 1 := by
        simpa [LocalizedModule.map_mk, LocalizedModule.mk_add_mk, Submonoid.smul_def] using heqL
      rw [LocalizedModule.mk_eq] at heq_mk
      rcases heq_mk with ⟨u₂, hu₂⟩
      simp only [one_smul, Submonoid.smul_def] at hu₂
      let s_tot : 𝔪.primeCompl := u₁ * u₂ * s₁ * s₂
      have hs_mem : s_tot.1 ∈ I := by
        refine ⟨(u₁ * u₂ * s₂).1 • x, (u₁ * u₂ * s₁).1 • w, ?_, ?_⟩
        · rw [map_smul]
          change ((u₁.1 * u₂.1 * s₂.1) • dC₁ x) = 0
          rw [show u₁.1 * u₂.1 * s₂.1 = (u₂.1 * s₂.1) * u₁.1 by ring, mul_smul]
          have : u₁.1 • dC₁ x = 0 := by simpa [Submonoid.smul_def] using hu₁
          rw [this, smul_zero]
        · rw [map_smul, map_smul]
          calc (u₁ * u₂ * s₂).1 • φ₁ x + (u₁ * u₂ * s₁).1 • dD₀ w
              = u₁.1 • (u₂.1 • (s₂.1 • φ₁ x + s₁.1 • dD₀ w)) := by
                simp only [Submonoid.coe_mul, smul_add, mul_smul]
            _ = u₁.1 • (u₂.1 • (s₁ * s₂).1 • y) := by rw [hu₂]
            _ = s_tot.1 • y := by simp only [s_tot, Submonoid.coe_mul, mul_smul]
      exact s_tot.2 (hI𝔪 hs_mem)
    rcases h1I with ⟨x, w, hdx, heq⟩
    rw [one_smul] at heq
    exact ⟨x, w, hdx, heq⟩
  · intro x w hdx hfw
    let I : Ideal A :=
      { carrier := { s : A | ∃ v : C₀, dC₀ v = s • x }
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun {s₁ s₂} ⟨v₁, e1⟩ ⟨v₂, e2⟩ =>
          ⟨v₁ + v₂, by rw [map_add, e1, e2, add_smul]⟩
        smul_mem' := fun r {s} ⟨v, e⟩ =>
          ⟨r • v, by rw [map_smul, e, smul_smul, smul_eq_mul]⟩ }
    have h1I : (1 : A) ∈ I := by
      by_contra h1
      have hne : I ≠ ⊤ := fun htop => h1 (htop.symm ▸ Submodule.mem_top)
      obtain ⟨𝔪, h𝔪_max, hI𝔪⟩ := Ideal.exists_le_maximal I hne
      have := h𝔪_max
      have hdxL : LocalizedModule.map 𝔪.primeCompl dC₁ (LocalizedModule.mk x 1) = 0 := by
        rw [LocalizedModule.map_mk, hdx, LocalizedModule.zero_mk]
      have hfwL : LocalizedModule.map 𝔪.primeCompl φ₁ (LocalizedModule.mk x 1) =
          LocalizedModule.map 𝔪.primeCompl dD₀ (LocalizedModule.mk w 1) := by
        rw [LocalizedModule.map_mk, LocalizedModule.map_mk, hfw]
      obtain ⟨vL, hvL⟩ := (hloc 𝔪).2 (LocalizedModule.mk x 1) (LocalizedModule.mk w 1) hdxL hfwL
      induction vL using LocalizedModule.induction_on with | h v s =>
      rw [LocalizedModule.map_mk, LocalizedModule.mk_eq] at hvL
      rcases hvL with ⟨u, hu⟩
      simp only [one_smul, Submonoid.smul_def] at hu
      let s_tot : 𝔪.primeCompl := u * s
      have hs_mem : s_tot.1 ∈ I := by
        refine ⟨u.1 • v, ?_⟩
        rw [map_smul]
        change u.1 • dC₀ v = (u.1 * s.1) • x
        rw [mul_smul]
        exact hu
      exact s_tot.2 (hI𝔪 hs_mem)
    rcases h1I with ⟨v, hv⟩
    rw [one_smul] at hv
    exact ⟨v, hv⟩
noncomputable def localizedPiEquiv {A : Type*} [CommRing A] (S : Submonoid A)
    (ι : Type*) [Fintype ι] [DecidableEq ι] :
    LocalizedModule S (ι → A) ≃ₗ[Localization S] (ι → Localization S) := by
  let toF : LocalizedModule S (ι → A) →ₗ[Localization S] (ι → Localization S) :=
    { toFun := fun x i =>
        LocalizedModule.liftOn x (fun p => Localization.mk (p.1 i) p.2)
          (fun p₁ p₂ h => by
            rcases h with ⟨u, hu⟩
            rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
            refine ⟨u, ?_⟩
            have hi := congrFun hu i
            simp only [Pi.smul_apply, Submonoid.smul_def, smul_eq_mul] at hi
            linear_combination hi)
      map_add' := fun x y => by
        induction x using LocalizedModule.induction_on with | h f₁ s₁ =>
        induction y using LocalizedModule.induction_on with | h f₂ s₂ =>
        funext i
        simp only [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, Pi.add_apply,
          Pi.smul_apply, Submonoid.smul_def, smul_eq_mul, Localization.add_mk]
        congr 1; ring
      map_smul' := fun r x => by
        induction r using Localization.induction_on with | H r =>
        rcases r with ⟨a, s₁⟩
        induction x using LocalizedModule.induction_on with | h f s₂ =>
        funext i
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, LocalizedModule.mk_smul_mk,
          LocalizedModule.liftOn_mk, Localization.mk_mul] }
  refine LinearEquiv.ofBijective toF ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using LocalizedModule.induction_on with | h f s =>
    have hpt : ∀ i : ι, ∃ u : S, u.1 * f i = 0 := by
      intro i
      have hi := congrFun hx i
      simp only [toF, LinearMap.coe_mk, AddHom.coe_mk, LocalizedModule.liftOn_mk,
        Pi.zero_apply] at hi
      rw [← Localization.mk_zero (1 : S), Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hi
      rcases hi with ⟨u, hu⟩
      exact ⟨u, by simpa using hu⟩
    let uAll : S := ∏ i : ι, Classical.choose (hpt i)
    rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
    refine ⟨uAll, ?_⟩
    funext i
    simp only [one_smul, Pi.smul_apply, Submonoid.smul_def, smul_eq_mul, Pi.zero_apply, mul_zero]
    have hdvd : (Classical.choose (hpt i)).1 ∣ uAll.1 := by
      have : (∏ j : ι, (Classical.choose (hpt j)).1) = uAll.1 := by
        simp [uAll]
      rw [← this]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rcases hdvd with ⟨q, hq⟩
    rw [hq, mul_comm (Classical.choose (hpt i)).1 q, mul_assoc, Classical.choose_spec (hpt i), mul_zero]
  · intro g
    have hrep : ∀ i : ι, ∃ p : A × S, Localization.mk p.1 p.2 = g i := by
      intro i
      induction g i using Localization.induction_on with | H p => exact ⟨p, rfl⟩
    let sAll : S := ∏ i : ι, (Classical.choose (hrep i)).2
    let f : ι → A := fun i =>
      (∏ j ∈ Finset.univ.erase i, (Classical.choose (hrep j)).2.1) * (Classical.choose (hrep i)).1
    refine ⟨LocalizedModule.mk f sAll, ?_⟩
    funext i
    simp only [toF, LinearMap.coe_mk, AddHom.coe_mk, LocalizedModule.liftOn_mk]
    rw [← Classical.choose_spec (hrep i), Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    simp only [Submonoid.coe_one, one_mul, f]
    have hprod : sAll.1 = (Classical.choose (hrep i)).2.1 *
        ∏ j ∈ Finset.univ.erase i, (Classical.choose (hrep j)).2.1 := by
      have : sAll.1 = ∏ j : ι, (Classical.choose (hrep j)).2.1 := by simp [sAll]
      rw [this, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [hprod]; ring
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
lemma diffT_comp_diffT {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (r i : ℕ) (u : TMod L E V r (i + 2)) :
    diffT L φ r i (diffT L φ r (i + 1) u) = 0 := by
  funext h
  dsimp [diffT]
  let ltBit : Fin r → Fin r → ℕ := fun a b => if a < b then 1 else 0
  let F : Fin r → Fin r → L := fun j₁ j₂ =>
    if h12 : j₁ ≠ j₂ then
      match h1 : h.1 j₁, h2 : h.1 j₂ with
      | Sum.inr v₁, Sum.inr v₂ =>
        ((-1 : L) ^ (leftRank (leftPos h.1) j₁ + leftRank (leftPos h.1) j₂ + ltBit j₁ j₂)) *
          ∑ e₁ : E, ∑ e₂ : E,
            φ v₁ e₁ * φ v₂ e₂ *
              u (updateLeft (updateLeft h j₁ (by rw [h1]; simp) e₁) j₂
                  (by simp [updateLeft, h12.symm, h2]) e₂)
      | _, _ => 0
    else 0
  have hrew : (∑ j₁ : Fin r,
      match hg : h.1 j₁ with
      | Sum.inl _ => (0 : L)
      | Sum.inr v₁ =>
        ((-1 : L) ^ leftRank (leftPos h.1) j₁) *
          ∑ e₁ : E, φ v₁ e₁ *
            (∑ j₂ : Fin r,
              match hg₂ : (updateLeft h j₁ (by rw [hg]; simp) e₁).1 j₂ with
              | Sum.inl _ => 0
              | Sum.inr v₂ =>
                ((-1 : L) ^ leftRank (leftPos (updateLeft h j₁ (by rw [hg]; simp) e₁).1) j₂) *
                  ∑ e₂ : E, φ v₂ e₂ *
                    u (updateLeft (updateLeft h j₁ (by rw [hg]; simp) e₁) j₂
                        (by rw [hg₂]; simp) e₂))) =
      ∑ j₁ : Fin r, ∑ j₂ : Fin r, F j₁ j₂ := by
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    split
    · rename_i e₀ h1
      symm
      refine Finset.sum_eq_zero fun j₂ _ => ?_
      dsimp [F]
      by_cases h12 : j₁ ≠ j₂
      · rw [dif_pos h12]
        split
        · rename_i _ _ he _; rw [h1] at he; cases he
        · rfl
      · rw [dif_neg h12]
    · rename_i v₁ h1
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      by_cases h12 : j₁ = j₂
      · subst h12
        have hF0 : F j₁ j₁ = 0 := by simp [F]
        rw [hF0]
        refine Finset.sum_eq_zero fun e₁ _ => ?_
        have hupd : (updateLeft h j₁ (by rw [h1]; simp) e₁).1 j₁ = Sum.inl e₁ := by
          simp [updateLeft]
        split
        · simp
        · rename_i _ hu; rw [hupd] at hu; cases hu
      · dsimp [F]
        rw [dif_pos h12]
        split
        · rename_i v₁' v₂ h1' h2'
          rw [h1] at h1'; injection h1' with h1'; subst h1'
          have hrank : ∀ e₁ : E,
              leftRank (leftPos (updateLeft h j₁ (by rw [h1]; simp) e₁).1) j₂ =
                leftRank (leftPos h.1) j₂ + ltBit j₁ j₂ := by
            intro e₁
            rw [leftPos_updateLeft]
            dsimp [leftRank, ltBit]
            have hj1_not : j₁ ∉ leftPos h.1 := by simp [leftPos, h1]
            by_cases hlt : j₁ < j₂
            · rw [if_pos hlt]
              have hins : (insert j₁ (leftPos h.1)).filter (fun t => t < j₂) =
                  insert j₁ ((leftPos h.1).filter (fun t => t < j₂)) := by
                ext t
                simp only [Finset.mem_filter, Finset.mem_insert]
                constructor
                · rintro ⟨rfl | ht, htj⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨ht, htj⟩
                · rintro (rfl | ⟨ht, htj⟩)
                  · exact ⟨Or.inl rfl, hlt⟩
                  · exact ⟨Or.inr ht, htj⟩
              rw [hins, Finset.card_insert_of_notMem (fun hm => hj1_not (Finset.mem_filter.mp hm).1)]
            · rw [if_neg hlt, add_zero]
              congr 1
              ext t
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | ht, htj⟩
                · exact absurd htj hlt
                · exact ⟨ht, htj⟩
              · rintro ⟨ht, htj⟩
                exact ⟨Or.inr ht, htj⟩
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₁ _ => ?_
          have hupd : (updateLeft h j₁ (by rw [h1]; simp) e₁).1 j₂ = Sum.inr v₂ := by
            simp [updateLeft, Ne.symm h12, h2']
          split
          · rename_i _ hu; rw [hupd] at hu; cases hu
          · rename_i v₂' hu; rw [hupd] at hu; injection hu with hu; subst hu
            simp only [hrank e₁, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e₂ _ => ?_
            rw [pow_add, pow_add]
            ring
        · rename_i hnot
          refine Finset.sum_eq_zero fun e₁ _ => ?_
          split
          · simp
          · rename_i v₂ hu
            have h2 : h.1 j₂ = Sum.inr v₂ := by simpa [updateLeft, Ne.symm h12] using hu
            exact (hnot v₁ v₂ h1 h2).elim
  rw [hrew]
  have hanti : ∀ j₁ j₂ : Fin r, F j₁ j₂ + F j₂ j₁ = 0 := by
    intro j₁ j₂
    by_cases h12 : j₁ = j₂
    · subst h12; simp [F]
    · dsimp [F]
      rw [dif_pos h12, dif_pos (Ne.symm h12)]
      split
      · rename_i v₁ v₂ h1 h2
        split
        · rename_i v₂' v₁' h2' h1'
          rw [h1] at h1'; injection h1' with h1'; subst h1'
          rw [h2] at h2'; injection h2' with h2'; subst h2'
          have hsum_eq :
              (∑ e₁ : E, ∑ e₂ : E, φ v₁ e₁ * φ v₂ e₂ *
                u (updateLeft (updateLeft h j₁ (by rw [h1]; simp) e₁) j₂
                  (by simp [updateLeft, Ne.symm h12, h2]) e₂)) =
              ∑ e₂ : E, ∑ e₁ : E, φ v₂ e₂ * φ v₁ e₁ *
                u (updateLeft (updateLeft h j₂ (by rw [h2]; simp) e₂) j₁
                  (by simp [updateLeft, h12, h1]) e₁) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun e₁ _ => ?_
            have hupd_comm :
                updateLeft (updateLeft h j₁ (by rw [h1]; simp) e₁) j₂
                  (by simp [updateLeft, Ne.symm h12, h2]) e₂ =
                updateLeft (updateLeft h j₂ (by rw [h2]; simp) e₂) j₁
                  (by simp [updateLeft, h12, h1]) e₁ := by
              apply Subtype.ext
              exact Function.update_comm h12 (Sum.inl e₁) (Sum.inl e₂) h.1
            rw [hupd_comm]; ring
          rw [hsum_eq, ← add_mul]
          have hsign0 :
              (-1 : L) ^ (leftRank (leftPos h.1) j₁ + leftRank (leftPos h.1) j₂ + ltBit j₁ j₂) +
              (-1 : L) ^ (leftRank (leftPos h.1) j₂ + leftRank (leftPos h.1) j₁ + ltBit j₂ j₁) = 0 := by
            dsimp [ltBit]
            rcases lt_or_gt_of_ne h12 with hlt | hgt
            · rw [if_pos hlt, if_neg (not_lt_of_gt hlt), add_zero, add_comm (leftRank _ j₂),
                  pow_succ]; ring
            · rw [if_neg (not_lt_of_gt hgt), if_pos hgt, add_zero, add_comm (leftRank _ j₂),
                  pow_succ]; ring
          rw [hsign0, zero_mul]
        · rename_i hnot; exact (hnot v₂ v₁ h2 h1).elim
      · rename_i hnot
        split
        · rename_i v₂ v₁ h2 h1; exact (hnot v₁ v₂ h1 h2).elim
        · simp
  have h2 : (2 : L) * (∑ j₁ : Fin r, ∑ j₂ : Fin r, F j₁ j₂) = 0 := by
    rw [two_mul]
    conv_rhs =>
      rw [show (0 : L) = ∑ j₁ : Fin r, ∑ j₂ : Fin r, (F j₁ j₂ + F j₂ j₁) by simp [hanti]]
    simp only [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  have hinv2 : algebraMap ℂ L (2 : ℂ)⁻¹ * (2 : L) = 1 := by
    have : (2 : L) = algebraMap ℂ L (2 : ℂ) := by rw [map_ofNat]
    rw [this, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  calc ∑ j₁ : Fin r, ∑ j₂ : Fin r, F j₁ j₂
      = (algebraMap ℂ L (2 : ℂ)⁻¹ * (2 : L)) * (∑ j₁ : Fin r, ∑ j₂ : Fin r, F j₁ j₂) := by
        rw [hinv2, one_mul]
    _ = algebraMap ℂ L (2 : ℂ)⁻¹ * ((2 : L) * ∑ j₁ : Fin r, ∑ j₂ : Fin r, F j₁ j₂) := by ring
    _ = 0 := by rw [h2, mul_zero]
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
theorem contractSym_split_bijective (m r i : ℕ) (hi : i ≤ r) :
    Function.Bijective (contractSym L (E := Fin m) (V := Unit) (fun _ => 1) r i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    apply Subtype.ext; funext f
    have hcard_lt : (leftPos f.1).card < r + 1 := by rw [f.2]; omega
    have hex : ∃ j₀ : Fin (r + 1), ¬ (f.1 j₀).isLeft := by
      by_contra hall; push Not at hall
      have huniv : leftPos f.1 = Finset.univ := by ext j; simp [leftPos, hall j]
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hcard_lt
      omega
    rcases hex with ⟨j₀, hj₀⟩
    let τ : Equiv.Perm (Fin (r + 1)) := Equiv.swap j₀ (Fin.last r)
    have hτ_inv : τ⁻¹ = τ := Equiv.swap_inv j₀ (Fin.last r)
    have hlastR : ¬ ((permAct τ f).1 (Fin.last r)).isLeft := by
      simp [permAct, hτ_inv, τ, hj₀]
    let g : TIdx (Fin m) Unit r i := ⟨fun t => (permAct τ f).1 t.castSucc, by
      have hmap : leftPos (permAct τ f).1 =
          (leftPos (fun t => (permAct τ f).1 t.castSucc)).map Fin.castSuccEmb := by
        ext x
        refine Fin.lastCases (by simp [leftPos, hlastR]) (fun t => ?_) x
        simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        exact ⟨fun h => ⟨t, h, rfl⟩, by rintro ⟨s, hs, hst⟩; exact Fin.castSucc_inj.mp hst ▸ hs⟩
      have hc := (permAct τ f).2; rw [hmap, Finset.card_map] at hc; exact hc⟩
    have hsnoc : snocRight g () = permAct τ f := by
      apply Subtype.ext; funext x
      refine Fin.lastCases ?_ (fun t => by simp [snocRight, g]) x
      cases hval : (permAct τ f).1 (Fin.last r) with
      | inl _ => exact (hlastR (by simp [hval])).elim
      | inr u0 => simp [snocRight]
    have hg0 : u.1 (permAct τ f) = 0 := by
      have h := congrFun (congrArg Subtype.val hu) g
      simpa [contractSym, contractT, hsnoc] using h
    have huτ := congrFun (u.2 τ) f
    dsimp [permT] at huτ
    rw [hτ_inv, hg0, mul_zero] at huτ
    exact huτ.symm
  · intro w
    let u₀ : TMod L (Fin m) Unit (r + 1) i := fun f =>
      if h : (f.1 (Fin.last r)).isLeft then 0
      else w.1 ⟨fun t => f.1 t.castSucc, by
        have hmap : leftPos f.1 = (leftPos (fun t => f.1 t.castSucc)).map Fin.castSuccEmb := by
          ext x
          refine Fin.lastCases (by simp [leftPos, h]) (fun t => ?_) x
          simp only [leftPos, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Fin.castSuccEmb_apply]
          exact ⟨fun h' => ⟨t, h', rfl⟩, by rintro ⟨s, hs, hst⟩; exact Fin.castSucc_inj.mp hst ▸ hs⟩
        have hc := f.2; rw [hmap, Finset.card_map] at hc; exact hc⟩
    have hri_pos : 0 < r + 1 - i := by omega
    let scale : L := algebraMap ℂ L (((r + 1 : ℂ)) * (((r + 1 - i : ℕ) : ℂ)⁻¹))
    refine ⟨scale • reynoldsT L (Fin m) Unit (r + 1) i u₀, ?_⟩
    apply Subtype.ext; funext g
    change ∑ v : Unit, (1 : L) * (scale • reynoldsT L (Fin m) Unit (r + 1) i u₀).1 (snocRight g v) = w.1 g
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul,
      Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    have hrey : (reynoldsT L (Fin m) Unit (r + 1) i u₀).1 (snocRight g ()) =
        algebraMap ℂ L ((Nat.factorial (r + 1) : ℂ)⁻¹) *
        ∑ σ : Equiv.Perm (Fin (r + 1)), permT L σ u₀ (snocRight g ()) := by
      change (algebraMap ℂ L ((Nat.factorial (r + 1) : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin (r + 1)), permT L σ u₀) (snocRight g ()) = _
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [hrey]
    let Rpos : Finset (Fin (r + 1)) := Finset.univ.filter (fun j => ¬ ((snocRight g ()).1 j).isLeft)
    have hRpos_card : Rpos.card = r + 1 - i := by
      have hdisj : Disjoint (leftPos (snocRight g ()).1) Rpos := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : leftPos (snocRight g ()).1 ∪ Rpos = Finset.univ := by
        ext j; simp only [Finset.mem_union, leftPos, Rpos, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact em _
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, (snocRight g ()).2] at hc
      omega
    have hsum_part :
        (∑ σ : Equiv.Perm (Fin (r + 1)), permT L σ u₀ (snocRight g ())) =
        ∑ j₀ ∈ Rpos, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (r + 1)) => σ (Fin.last r) = j₀),
          permT L σ u₀ (snocRight g ()) := by
      rw [← Finset.sum_biUnion]
      · refine (Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_).symm
        have hL : ((snocRight g ()).1 (σ (Fin.last r))).isLeft := by
          by_contra hR
          apply hnot
          exact Finset.mem_biUnion.mpr ⟨σ (Fin.last r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        dsimp [permT, u₀]
        have hact : ((permAct σ⁻¹ (snocRight g ())).1 (Fin.last r)).isLeft := by
          simpa [permAct] using hL
        rw [dif_pos hact, mul_zero]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hcoset : ∀ j₀ ∈ Rpos,
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (r + 1)) => σ (Fin.last r) = j₀),
          permT L σ u₀ (snocRight g ())) =
        (Nat.factorial r : L) * w.1 g := by
      intro j₀ hj₀
      have hj₀R : ¬ ((snocRight g ()).1 j₀).isLeft := (Finset.mem_filter.mp hj₀).2
      let τ₀ : Equiv.Perm (Fin (r + 1)) := Equiv.swap j₀ (Fin.last r)
      have hbij :
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (r + 1)) => σ (Fin.last r) = j₀),
            permT L σ u₀ (snocRight g ())) =
          ∑ π : Equiv.Perm (Fin r), permT L (τ₀ * liftPermLast π) u₀ (snocRight g ()) := by
        refine (Finset.sum_bij (fun (π : Equiv.Perm (Fin r)) _ => τ₀ * liftPermLast π) ?_ ?_ ?_ ?_).symm
        · intro π _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp [τ₀, liftPermLast]
        · intro π₁ _ π₂ _ heq
          have hl : liftPermLast π₁ = liftPermLast π₂ := mul_left_cancel heq
          apply Equiv.Perm.ext; intro t
          have ht := Equiv.Perm.congr_fun hl t.castSucc
          simpa [liftPermLast] using ht
        · intro σ hσ
          have hσj : σ (Fin.last r) = j₀ := (Finset.mem_filter.mp hσ).2
          let σ' := τ₀ * σ
          have hfix : σ' (Fin.last r) = Fin.last r := by simp [σ', τ₀, hσj]
          let π : Equiv.Perm (Fin r) :=
            Equiv.ofBijective
              (fun t => ⟨(σ' t.castSucc).1, by
                have hne : σ' t.castSucc ≠ Fin.last r := by
                  rw [← hfix]; intro h; exact (Fin.castSucc_lt_last t).ne (σ'.injective h)
                have hlt := (σ' t.castSucc).2
                have hval : (σ' t.castSucc).1 ≠ r := fun h => hne (Fin.ext h)
                omega⟩)
              ⟨fun a b h => Fin.castSucc_inj.mp (σ'.injective (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))),
               fun y => by
                have hne : σ'⁻¹ y.castSucc ≠ Fin.last r := by
                  intro h
                  have : y.castSucc = Fin.last r := by
                    rw [← σ'.apply_symm_apply y.castSucc, ← Equiv.Perm.inv_def, h, hfix]
                  exact (Fin.castSucc_lt_last y).ne this
                have hlt : (σ'⁻¹ y.castSucc).1 < r := by
                  have h1 := (σ'⁻¹ y.castSucc).2
                  have h2 : (σ'⁻¹ y.castSucc).1 ≠ r := fun h => hne (Fin.ext h)
                  omega
                refine ⟨⟨(σ'⁻¹ y.castSucc).1, hlt⟩, Fin.ext ?_⟩
                have hcs : (⟨(σ'⁻¹ y.castSucc).1, hlt⟩ : Fin r).castSucc = σ'⁻¹ y.castSucc := Fin.ext rfl
                change (σ' _).1 = y.1
                rw [hcs, Equiv.Perm.inv_def, σ'.apply_symm_apply]; rfl⟩
          refine ⟨π, Finset.mem_univ _, ?_⟩
          have hl : liftPermLast π = σ' := by
            apply Equiv.Perm.ext; intro x
            refine Fin.lastCases (by simp [liftPermLast, hfix]) (fun t => ?_) x
            have hπ : π t = ⟨(σ' t.castSucc).1, _⟩ := Equiv.ofBijective_apply _ _ t
            simp only [liftPermLast, Equiv.coe_fn_mk, Fin.lastCases_castSucc, hπ]
            exact Fin.ext rfl
          rw [hl]; dsimp [σ']; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
        · intro _ _; rfl
      rw [hbij]
      have hτ_inv : τ₀⁻¹ = τ₀ := Equiv.swap_inv j₀ (Fin.last r)
      have hτ_fix_left : ∀ x ∈ leftPos (snocRight g ()).1, τ₀ x = x := by
        intro x hx
        have hxL : ((snocRight g ()).1 x).isLeft := (Finset.mem_filter.mp hx).2
        have hne1 : x ≠ j₀ := fun h => hj₀R (h ▸ hxL)
        have hne2 : x ≠ Fin.last r := fun h => by subst h; simp [snocRight] at hxL
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      have hτ_act_eq : permAct τ₀ (snocRight g ()) = snocRight g () := by
        apply Subtype.ext; funext x
        dsimp [permAct]; rw [← Equiv.Perm.inv_def, hτ_inv]
        by_cases hxL : ((snocRight g ()).1 x).isLeft
        · rw [hτ_fix_left x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL⟩)]
        · have h1 : ¬ ((snocRight g ()).1 (τ₀ x)).isLeft := by
            intro hL
            have hfx := hτ_fix_left (τ₀ x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩)
            rw [Equiv.swap_apply_self] at hfx
            exact hxL (hfx ▸ hL)
          cases hA : (snocRight g ()).1 (τ₀ x) with
          | inl _ => exact (h1 (by simp [hA])).elim
          | inr _ =>
            cases hB : (snocRight g ()).1 x with
            | inl _ => exact (hxL (by simp [hB])).elim
            | inr _ => rfl
      have hτ_sign : koszulSignSet τ₀ (leftPos (snocRight g ()).1) (snocRight g ()).2 = 1 := by
        have hperm1 : koszulPermSet τ₀ (leftPos (snocRight g ()).1) (snocRight g ()).2 = 1 := by
          apply Equiv.Perm.ext; intro t; dsimp [koszulPermSet]
          apply (((leftPos (snocRight g ()).1).map τ₀.toEmbedding).orderIsoOfFin _).injective
          rw [OrderIso.apply_symm_apply]
          have hmap : (leftPos (snocRight g ()).1).map τ₀.toEmbedding = leftPos (snocRight g ()).1 := by
            ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
            exact ⟨by rintro ⟨y, hy, rfl⟩; rw [hτ_fix_left y hy]; exact hy,
                   fun hx => ⟨x, hx, hτ_fix_left x hx⟩⟩
          apply Subtype.ext
          have hval : ∀ (T₁ T₂ : Finset (Fin (r + 1))) (h₁ : T₁.card = i) (h₂ : T₂.card = i),
              T₁ = T₂ → ((T₁.orderIsoOfFin h₁ t) : Fin (r + 1)) = ((T₂.orderIsoOfFin h₂ t) : Fin (r + 1)) := by
            intro T₁ T₂ h₁ h₂ hT; subst hT; rfl
          change τ₀ (((leftPos (snocRight g ()).1).orderIsoOfFin (snocRight g ()).2 t) : Fin (r + 1)) = _
          rw [hτ_fix_left _ (((leftPos (snocRight g ()).1).orderIsoOfFin (snocRight g ()).2 t).2)]
          exact (hval _ _ _ (snocRight g ()).2 hmap).symm
        rw [koszulSignSet, hperm1, map_one]
      have hlp_snoc : leftPos (snocRight g ()).1 = (leftPos g.1).map Fin.castSuccEmb := by
        ext t
        unfold leftPos snocRight
        refine Fin.lastCases (by simp [Fin.snoc_last]) (fun s => ?_) t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_castSucc,
          Finset.mem_map, Fin.castSuccEmb_apply]
        exact ⟨fun h => ⟨s, h, rfl⟩, by rintro ⟨s', hs', he⟩; exact Fin.castSucc_inj.mp he ▸ hs'⟩
      have hterm : ∀ π : Equiv.Perm (Fin r),
          permT L (τ₀ * liftPermLast π) u₀ (snocRight g ()) = w.1 g := by
        intro π
        rw [permT_mul]
        have hstep1 : permT L τ₀ (permT L (liftPermLast π) u₀) (snocRight g ()) =
            permT L (liftPermLast π) u₀ (snocRight g ()) := by
          dsimp [permT]
          rw [hτ_inv, hτ_sign, hτ_act_eq, unitSign_one, one_mul]
        rw [hstep1]
        dsimp [permT]
        have hact : permAct (liftPermLast π)⁻¹ (snocRight g ()) = snocRight (permAct π⁻¹ g) () := by
          apply Subtype.ext; funext x
          dsimp only [permAct, snocRight]
          rw [inv_inv, inv_inv]
          refine Fin.lastCases (by simp [liftPermLast]) (fun t => by simp [liftPermLast]) x
        have hsign : koszulSignSet (liftPermLast π)⁻¹ (leftPos (snocRight g ()).1) (snocRight g ()).2 =
            koszulSignSet π⁻¹ (leftPos g.1) g.2 := by
          rw [liftPermLast_inv]
          rw [koszulSignSet_congr (liftPermLast π⁻¹) (S₁ := leftPos (snocRight g ()).1)
            (S₂ := (leftPos g.1).map Fin.castSuccEmb) (snocRight g ()).2 (by rw [Finset.card_map, g.2]) hlp_snoc]
          exact koszulSignSet_liftPermLast π⁻¹ (leftPos g.1) g.2
        have hu0_eq : u₀ (snocRight (permAct π⁻¹ g) ()) = w.1 (permAct π⁻¹ g) := by
          dsimp [u₀]
          have hnotL : ¬ ((snocRight (permAct π⁻¹ g) ()).1 (Fin.last r)).isLeft := by simp [snocRight]
          rw [dif_neg hnotL]
          exact congrArg w.1 (Subtype.ext (funext fun t => by simp [snocRight]))
        rw [hact, hsign, hu0_eq]
        exact congrFun (w.2 π) g
      calc (∑ π : Equiv.Perm (Fin r), permT L (τ₀ * liftPermLast π) u₀ (snocRight g ()))
          = ∑ _π : Equiv.Perm (Fin r), w.1 g := Finset.sum_congr rfl fun π _ => hterm π
        _ = (Nat.factorial r : L) * w.1 g := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum_part, Finset.sum_congr rfl hcoset, Finset.sum_const, hRpos_card, nsmul_eq_mul]
    have hscale : scale * algebraMap ℂ L ((Nat.factorial (r + 1) : ℂ)⁻¹) *
        ((r + 1 - i : ℕ) : L) * (Nat.factorial r : L) = 1 := by
      have h1 : ((r + 1 - i : ℕ) : L) = algebraMap ℂ L ((r + 1 - i : ℕ) : ℂ) := by simp
      have h2 : (Nat.factorial r : L) = algebraMap ℂ L (Nat.factorial r : ℂ) := by simp
      rw [h1, h2]; dsimp [scale]
      rw [← map_mul, ← map_mul, ← map_mul]
      have hne1 : ((r + 1 - i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne2 : (Nat.factorial r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      have hne3 : (r + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      have hfac : (Nat.factorial (r + 1) : ℂ) = (r + 1 : ℂ) * (Nat.factorial r : ℂ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac, mul_inv]
      have hcalc : ((r + 1 : ℂ) * ((r + 1 - i : ℕ) : ℂ)⁻¹) *
          ((r + 1 : ℂ)⁻¹ * (Nat.factorial r : ℂ)⁻¹) *
          ((r + 1 - i : ℕ) : ℂ) * (Nat.factorial r : ℂ) = 1 := by field_simp
      rw [hcalc, map_one]
    calc scale * (algebraMap ℂ L ((Nat.factorial (r + 1) : ℂ)⁻¹) *
          (((r + 1 - i : ℕ) : L) * ((Nat.factorial r : L) * w.1 g)))
        = (scale * algebraMap ℂ L ((Nat.factorial (r + 1) : ℂ)⁻¹) *
          ((r + 1 - i : ℕ) : L) * (Nat.factorial r : L)) * w.1 g := by ring
      _ = w.1 g := by rw [hscale, one_mul]
lemma symMod_top_eq_zero_of_eq {m r : ℕ} (u : SymMod L (Fin m) Unit r r)
    (f : TIdx (Fin m) Unit r r) {j₁ j₂ : Fin r} (hne : j₁ ≠ j₂) (heq : f.1 j₁ = f.1 j₂) :
    u.1 f = 0 := by
  let τ : Equiv.Perm (Fin r) := Equiv.swap j₁ j₂
  have hτ_inv : τ⁻¹ = τ := Equiv.swap_inv j₁ j₂
  have hact : permAct τ f = f := by
    apply Subtype.ext; funext j; dsimp [permAct]
    rw [← Equiv.Perm.inv_def, hτ_inv]
    by_cases h1 : j = j₁
    · subst h1; simp [τ, heq]
    · by_cases h2 : j = j₂
      · subst h2; simp [τ, heq]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have huniv : leftPos f.1 = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [f.2, Fintype.card_fin])
  have hsign : koszulSignSet τ (leftPos f.1) f.2 = -1 := by
    rw [koszulSignSet_congr τ (S₁ := leftPos f.1) (S₂ := Finset.univ) f.2 (by simp) huniv]
    have hperm : koszulPermSet τ (Finset.univ : Finset (Fin r)) (by simp) = τ := by
      have hord : ∀ (T : Finset (Fin r)) (hT : T = Finset.univ) (hcard : T.card = r) (x : Fin r),
          ((T.orderIsoOfFin hcard x).1) = x := by
        intro T hT hcard x; subst hT
        let e1 : Fin r ↪o Fin r :=
          { toFun := fun y => (Finset.univ.orderIsoOfFin hcard y).1
            inj' := fun a b h => (Finset.univ.orderIsoOfFin hcard).injective (Subtype.ext h)
            map_rel_iff' := fun {a b} => (Finset.univ.orderIsoOfFin hcard).le_iff_le }
        let e2 : Fin r ↪o Fin r := RelEmbedding.refl (· ≤ ·)
        have hr : Set.range e1 = Set.range e2 := by
          ext y; simp only [Set.mem_range, e2, RelEmbedding.refl_apply, exists_eq, iff_true]
          exact ⟨(Finset.univ.orderIsoOfFin hcard).symm ⟨y, Finset.mem_univ y⟩,
            congrArg Subtype.val ((Finset.univ.orderIsoOfFin hcard).apply_symm_apply _)⟩
        exact congrFun (congrArg DFunLike.coe (orderEmbedding_eq_of_range_eq e1 e2 hr)) x
      have hmap : (Finset.univ : Finset (Fin r)).map τ.toEmbedding = Finset.univ :=
        Finset.eq_univ_of_card _ (by simp)
      have hc1 : ((Finset.univ : Finset (Fin r)).map τ.toEmbedding).card = r := by simp
      have hc0 : (Finset.univ : Finset (Fin r)).card = r := by simp
      apply Equiv.Perm.ext; intro j; dsimp [koszulPermSet]
      have h1 := hord _ hmap hc1
        (((Finset.univ.map τ.toEmbedding).orderIsoOfFin hc1).symm
          ⟨τ ((Finset.univ.orderIsoOfFin hc0 j).1),
            Finset.mem_map.mpr ⟨_, (Finset.univ.orderIsoOfFin hc0 j).2, rfl⟩⟩)
      have h2 := hord _ rfl hc0 j
      have h3 : (((Finset.univ.map τ.toEmbedding).orderIsoOfFin hc1)
          (((Finset.univ.map τ.toEmbedding).orderIsoOfFin hc1).symm
            ⟨τ ((Finset.univ.orderIsoOfFin hc0 j).1),
              Finset.mem_map.mpr ⟨_, (Finset.univ.orderIsoOfFin hc0 j).2, rfl⟩⟩)).1 =
          τ ((Finset.univ.orderIsoOfFin hc0 j).1) :=
        congrArg Subtype.val (((Finset.univ.map τ.toEmbedding).orderIsoOfFin hc1).apply_symm_apply _)
      exact (h1.symm.trans h3).trans (congrArg τ h2)
    rw [koszulSignSet, hperm, Equiv.Perm.sign_swap hne]
  have hu := congrFun (u.2 τ) f
  dsimp [permT] at hu
  rw [hτ_inv, hsign, hact, unitSign_neg_one] at hu
  have h2 : (2 : L) * u.1 f = 0 := by linear_combination -hu
  have h2inv : algebraMap ℂ L (2⁻¹ : ℂ) * (2 : L) = 1 := by
    have : (2 : L) = algebraMap ℂ L (2 : ℂ) := by rw [map_ofNat]
    rw [this, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one]
  calc u.1 f = (algebraMap ℂ L (2⁻¹ : ℂ) * (2 : L)) * u.1 f := by rw [h2inv, one_mul]
    _ = algebraMap ℂ L (2⁻¹ : ℂ) * ((2 : L) * u.1 f) := by ring
    _ = 0 := by rw [h2, mul_zero]
theorem symMod_split_top_subsingleton {m r : ℕ} (hm : m < r) :
    Subsingleton (SymMod L (Fin m) Unit r r) := by
  refine ⟨fun u v => ?_⟩
  suffices h0 : ∀ w : SymMod L (Fin m) Unit r r, w = 0 by rw [h0 u, h0 v]
  intro w; apply Subtype.ext; funext f
  have huniv : leftPos f.1 = Finset.univ := Finset.eq_univ_of_card _ (by rw [f.2, Fintype.card_fin])
  have hallL : ∀ j : Fin r, (f.1 j).isLeft := fun j => by
    have hj : j ∈ leftPos f.1 := by rw [huniv]; exact Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  let e : Fin r → Fin m := fun j =>
    match hm' : f.1 j with
    | Sum.inl x => x
    | Sum.inr _ => ((hallL j) |> fun h => by simp [hm'] at h)
  have he_inl : ∀ j x, f.1 j = Sum.inl x → e j = x := fun j x hx => by
    dsimp [e]; split
    · rename_i x' hx'; rw [hx] at hx'; cases hx'; rfl
    · rename_i _ hx'; rw [hx] at hx'; cases hx'
  have hlt : Fintype.card (Fin m) < Fintype.card (Fin r) := by simpa using hm
  obtain ⟨j₁, j₂, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt e hlt
  have hfeq : f.1 j₁ = f.1 j₂ := by
    cases h1 : f.1 j₁ with
    | inr _ => have := hallL j₁; simp [h1] at this
    | inl x₁ =>
      cases h2 : f.1 j₂ with
      | inr _ => have := hallL j₂; simp [h2] at this
      | inl x₂ =>
        rw [he_inl j₁ x₁ h1, he_inl j₂ x₂ h2] at he
        rw [he]
  exact symMod_top_eq_zero_of_eq L w f hne hfeq
def symMod_split_zero_equiv (m r : ℕ) : SymMod L (Fin m) Unit r 0 ≃ₗ[L] L := by
  let fR : TIdx (Fin m) Unit r 0 := ⟨fun _ => Sum.inr (), by simp [leftPos]⟩
  have huniq : ∀ f : TIdx (Fin m) Unit r 0, f = fR := fun f => by
    apply Subtype.ext; funext j
    have h0 : leftPos f.1 = ∅ := Finset.card_eq_zero.mp f.2
    cases hf : f.1 j with
    | inr _ => rfl
    | inl x =>
      have : j ∈ leftPos f.1 := by simp [leftPos, hf]
      rw [h0] at this; exact absurd this (Finset.notMem_empty _)
  refine
    { toFun := fun u => u.1 fR
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun c => ⟨fun _ => c, fun σ => by
        funext f; dsimp [permT]
        have h0 : leftPos f.1 = ∅ := Finset.card_eq_zero.mp f.2
        have hs : koszulSignSet σ⁻¹ (leftPos f.1) f.2 = 1 := by
          have hp : koszulPermSet σ⁻¹ (leftPos f.1) f.2 = 1 := by ext t; exact Fin.elim0 t
          rw [koszulSignSet, hp, map_one]
        rw [hs, unitSign_one, one_mul]⟩
      left_inv := fun u => Subtype.ext (funext fun f => by rw [huniq f])
      right_inv := fun _ => rfl }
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
lemma isQisTrip_of_homotopyRetract {A : Type*} [CommRing A]
    {C₀ C₁ C₂ D₀ D₁ D₂ C'₀ C'₁ C'₂ D'₀ D'₁ D'₂ : Type*}
    [AddCommGroup C₀] [Module A C₀] [AddCommGroup C₁] [Module A C₁] [AddCommGroup C₂] [Module A C₂]
    [AddCommGroup D₀] [Module A D₀] [AddCommGroup D₁] [Module A D₁] [AddCommGroup D₂] [Module A D₂]
    [AddCommGroup C'₀] [Module A C'₀] [AddCommGroup C'₁] [Module A C'₁] [AddCommGroup C'₂] [Module A C'₂]
    [AddCommGroup D'₀] [Module A D'₀] [AddCommGroup D'₁] [Module A D'₁] [AddCommGroup D'₂] [Module A D'₂]
    {dC₀ : C₀ →ₗ[A] C₁} {dC₁ : C₁ →ₗ[A] C₂} {dD₀ : D₀ →ₗ[A] D₁} {dD₁ : D₁ →ₗ[A] D₂} {f₁ : C₁ →ₗ[A] D₁}
    {dC'₀ : C'₀ →ₗ[A] C'₁} {dC'₁ : C'₁ →ₗ[A] C'₂} {dD'₀ : D'₀ →ₗ[A] D'₁} {dD'₁ : D'₁ →ₗ[A] D'₂} {f'₁ : C'₁ →ₗ[A] D'₁}
    (pC₁ : C₁ →ₗ[A] C'₁) (pC₂ : C₂ →ₗ[A] C'₂) (iC₀ : C'₀ →ₗ[A] C₀) (iC₁ : C'₁ →ₗ[A] C₁) (iC₂ : C'₂ →ₗ[A] C₂)
    (hC₁ : C₁ →ₗ[A] C₀) (hC₂ : C₂ →ₗ[A] C₁)
    (pD₀ : D₀ →ₗ[A] D'₀) (pD₁ : D₁ →ₗ[A] D'₁) (pD₂ : D₂ →ₗ[A] D'₂) (iD₀ : D'₀ →ₗ[A] D₀) (iD₁ : D'₁ →ₗ[A] D₁)
    (hD₁ : D₁ →ₗ[A] D₀) (hD₂ : D₂ →ₗ[A] D₁)
    (hdC_i0 : ∀ v', dC₀ (iC₀ v') = iC₁ (dC'₀ v'))
    (hdC_i1 : ∀ x', dC₁ (iC₁ x') = iC₂ (dC'₁ x'))
    (hdC_p1 : ∀ x, pC₂ (dC₁ x) = dC'₁ (pC₁ x))
    (hhC : ∀ x, dC₀ (hC₁ x) + hC₂ (dC₁ x) = x - iC₁ (pC₁ x))
    (hdD_i0 : ∀ w', dD₀ (iD₀ w') = iD₁ (dD'₀ w'))
    (hdD_p0 : ∀ w, pD₁ (dD₀ w) = dD'₀ (pD₀ w))
    (hdD_p1 : ∀ y, pD₂ (dD₁ y) = dD'₁ (pD₁ y))
    (hhD : ∀ y, dD₀ (hD₁ y) + hD₂ (dD₁ y) = y - iD₁ (pD₁ y))
    (hf_i : ∀ x', f₁ (iC₁ x') = iD₁ (f'₁ x'))
    (hf_p : ∀ x, pD₁ (f₁ x) = f'₁ (pC₁ x))
    (hqis' : IsQisTrip dC'₀ dC'₁ dD'₀ dD'₁ f'₁) :
    IsQisTrip dC₀ dC₁ dD₀ dD₁ f₁ := by
  constructor
  · intro y hy
    have hy' : dD'₁ (pD₁ y) = 0 := by rw [← hdD_p1, hy, map_zero]
    obtain ⟨x', w', hdx', hxy'⟩ := hqis'.1 (pD₁ y) hy'
    refine ⟨iC₁ x', iD₀ w' + hD₁ y, by rw [hdC_i1, hdx', map_zero], ?_⟩
    have hh := hhD y; rw [hy, map_zero, add_zero] at hh
    rw [hf_i, map_add, hdD_i0, hh]
    calc iD₁ (f'₁ x') + (iD₁ (dD'₀ w') + (y - iD₁ (pD₁ y)))
        = iD₁ (f'₁ x' + dD'₀ w') + (y - iD₁ (pD₁ y)) := by rw [map_add]; abel
      _ = y := by rw [hxy']; abel
  · intro x w hdx hfw
    have hdx' : dC'₁ (pC₁ x) = 0 := by rw [← hdC_p1, hdx, map_zero]
    have hfw' : f'₁ (pC₁ x) = dD'₀ (pD₀ w) := by rw [← hf_p, hfw, hdD_p0]
    obtain ⟨v', hv'⟩ := hqis'.2 (pC₁ x) (pD₀ w) hdx' hfw'
    refine ⟨iC₀ v' + hC₁ x, ?_⟩
    have hh := hhC x; rw [hdx, map_zero, add_zero] at hh
    rw [map_add, hdC_i0, hv', hh]; abel
lemma isQisTrip_of_bijective_zero {A : Type*} [CommRing A]
    {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
    [AddCommGroup C₀] [Module A C₀] [AddCommGroup C₁] [Module A C₁] [AddCommGroup C₂] [Module A C₂]
    [AddCommGroup D₀] [Module A D₀] [AddCommGroup D₁] [Module A D₁] [AddCommGroup D₂] [Module A D₂]
    (f₁ : C₁ →ₗ[A] D₁) (hbij : Function.Bijective f₁) :
    IsQisTrip (0 : C₀ →ₗ[A] C₁) (0 : C₁ →ₗ[A] C₂) (0 : D₀ →ₗ[A] D₁) (0 : D₁ →ₗ[A] D₂) f₁ := by
  constructor
  · intro y _; obtain ⟨x, hx⟩ := hbij.2 y; exact ⟨x, 0, rfl, by simp [hx]⟩
  · intro x _ _ hfx
    have hx0 : x = 0 := hbij.1 (by simpa using hfx)
    exact ⟨0, by simp [hx0]⟩
lemma isQisTrip_of_subsingleton {A : Type*} [CommRing A]
    {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
    [AddCommGroup C₀] [Module A C₀] [AddCommGroup C₁] [Module A C₁] [AddCommGroup C₂] [Module A C₂]
    [AddCommGroup D₀] [Module A D₀] [AddCommGroup D₁] [Module A D₁] [AddCommGroup D₂] [Module A D₂]
    (dC₀ : C₀ →ₗ[A] C₁) (dC₁ : C₁ →ₗ[A] C₂) (dD₀ : D₀ →ₗ[A] D₁) (dD₁ : D₁ →ₗ[A] D₂) (f₁ : C₁ →ₗ[A] D₁)
    [Subsingleton C₁] [Subsingleton D₁] :
    IsQisTrip dC₀ dC₁ dD₀ dD₁ f₁ :=
  ⟨fun y _ => ⟨0, 0, map_zero _, Subsingleton.elim _ _⟩,
   fun x _ _ _ => ⟨0, Subsingleton.elim _ _⟩⟩
lemma isQisTrip_of_equiv {A : Type*} [CommRing A]
    {C₀ C₁ C₂ D₀ D₁ D₂ C'₀ C'₁ C'₂ D'₀ D'₁ D'₂ : Type*}
    [AddCommGroup C₀] [Module A C₀] [AddCommGroup C₁] [Module A C₁] [AddCommGroup C₂] [Module A C₂]
    [AddCommGroup D₀] [Module A D₀] [AddCommGroup D₁] [Module A D₁] [AddCommGroup D₂] [Module A D₂]
    [AddCommGroup C'₀] [Module A C'₀] [AddCommGroup C'₁] [Module A C'₁] [AddCommGroup C'₂] [Module A C'₂]
    [AddCommGroup D'₀] [Module A D'₀] [AddCommGroup D'₁] [Module A D'₁] [AddCommGroup D'₂] [Module A D'₂]
    {dC₀ : C₀ →ₗ[A] C₁} {dC₁ : C₁ →ₗ[A] C₂} {dD₀ : D₀ →ₗ[A] D₁} {dD₁ : D₁ →ₗ[A] D₂} {f₁ : C₁ →ₗ[A] D₁}
    {dC'₀ : C'₀ →ₗ[A] C'₁} {dC'₁ : C'₁ →ₗ[A] C'₂} {dD'₀ : D'₀ →ₗ[A] D'₁} {dD'₁ : D'₁ →ₗ[A] D'₂} {f'₁ : C'₁ →ₗ[A] D'₁}
    (eC₀ : C₀ ≃ₗ[A] C'₀) (eC₁ : C₁ ≃ₗ[A] C'₁) (eC₂ : C₂ ≃ₗ[A] C'₂)
    (eD₀ : D₀ ≃ₗ[A] D'₀) (eD₁ : D₁ ≃ₗ[A] D'₁) (eD₂ : D₂ ≃ₗ[A] D'₂)
    (hdC0 : ∀ v, eC₁ (dC₀ v) = dC'₀ (eC₀ v)) (hdC1 : ∀ x, eC₂ (dC₁ x) = dC'₁ (eC₁ x))
    (hdD0 : ∀ w, eD₁ (dD₀ w) = dD'₀ (eD₀ w)) (hdD1 : ∀ y, eD₂ (dD₁ y) = dD'₁ (eD₁ y))
    (hf1 : ∀ x, eD₁ (f₁ x) = f'₁ (eC₁ x))
    (hqis' : IsQisTrip dC'₀ dC'₁ dD'₀ dD'₁ f'₁) :
    IsQisTrip dC₀ dC₁ dD₀ dD₁ f₁ :=
  isQisTrip_of_homotopyRetract
    eC₁.toLinearMap eC₂.toLinearMap eC₀.symm.toLinearMap eC₁.symm.toLinearMap eC₂.symm.toLinearMap
    0 0
    eD₀.toLinearMap eD₁.toLinearMap eD₂.toLinearMap eD₀.symm.toLinearMap eD₁.symm.toLinearMap
    0 0
    (fun v' => eC₁.injective (by simp [hdC0]))
    (fun x' => eC₂.injective (by simp [hdC1]))
    (fun x => hdC1 x)
    (fun x => by simp)
    (fun w' => eD₁.injective (by simp [hdD0]))
    (fun w => hdD0 w)
    (fun y => hdD1 y)
    (fun y => by simp)
    (fun x' => eD₁.injective (by simp [hf1]))
    (fun x => hf1 x)
    hqis'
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

section SymDualAndEval
variable (L : Type*) [CommRing L] [Algebra ℂ L]
def evalSym0 {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → L) (r : ℕ) : SymMod L E V r 0 →ₗ[L] L where
  toFun u :=
    ∑ f : TIdx E V r 0,
      (∏ t : Fin r, match f.1 t with | Sum.inl _ => 0 | Sum.inr v => θ v) * u.1 f
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => by ring
lemma evalSym0_comp_diffSym {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → L) (θ : V → L) (hθφ : ∀ e : E, ∑ v : V, θ v * φ v e = 0)
    (r : ℕ) (u : SymMod L E V r 1) :
    evalSym0 L θ r (diffSym L φ r 0 u) = 0 := by
  change ∑ f : TIdx E V r 0,
    (∏ t : Fin r, match f.1 t with | Sum.inl _ => 0 | Sum.inr v => θ v) *
    (∑ j : Fin r, match hf : f.1 j with
      | Sum.inl _ => (0 : L)
      | Sum.inr v => ((-1 : L) ^ leftRank (leftPos f.1) j) *
          ∑ e : E, φ v e * u.1 (updateLeft f j (by rw [hf]; simp) e)) = 0
  have hEout : ∀ f : TIdx E V r 0,
      (∏ t : Fin r, match f.1 t with | Sum.inl _ => 0 | Sum.inr v => θ v) *
      (∑ j : Fin r, match hf : f.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v => ((-1 : L) ^ leftRank (leftPos f.1) j) *
            ∑ e : E, φ v e * u.1 (updateLeft f j (by rw [hf]; simp) e)) =
      ∑ j : Fin r, (∏ t : Fin r, match f.1 t with | Sum.inl _ => 0 | Sum.inr v => θ v) *
        match hf : f.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v => ((-1 : L) ^ leftRank (leftPos f.1) j) *
            ∑ e : E, φ v e * u.1 (updateLeft f j (by rw [hf]; simp) e) :=
    fun f => Finset.mul_sum _ _ _
  simp_rw [hEout]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hfilter_all : ∀ f : TIdx E V r 0, ¬ (f.1 j).isLeft := fun f h => by
    have hmem : j ∈ leftPos f.1 := by simp [leftPos, h]
    have hpos : 0 < (leftPos f.1).card := Finset.card_pos.mpr ⟨j, hmem⟩
    have := f.2; omega
  have hterm :
      (∑ f : TIdx E V r 0,
        (∏ t : Fin r, match f.1 t with | Sum.inl _ => 0 | Sum.inr v => θ v) *
        match hf : f.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v => ((-1 : L) ^ leftRank (leftPos f.1) j) *
            ∑ e : E, φ v e * u.1 (updateLeft f j (by rw [hf]; simp) e)) =
      ∑ p : TIdx E V r 0 × E,
        match hp : p.1.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v =>
          (∏ t ∈ Finset.univ.erase j, match p.1.1 t with | Sum.inl _ => 0 | Sum.inr vt => θ vt) *
          (θ v * φ v p.2) * u.1 (updateLeft p.1 j (by rw [hp]; simp) p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun f _ => ?_
    have h0 : leftPos f.1 = ∅ := Finset.card_eq_zero.mp f.2
    have hlr : leftRank (leftPos f.1) j = 0 := by simp [leftRank, h0]
    split
    · rename_i _ hf; exact (hfilter_all f (by rw [hf]; simp)).elim
    · rename_i v hf
      rw [hlr, pow_zero, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      split
      · rename_i _ h'; rw [hf] at h'; cases h'
      · rename_i v' h'
        rw [hf] at h'; injection h' with h'; subst h'
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        have hfj : (match f.1 j with | Sum.inl _ => 0 | Sum.inr v'' => θ v'') = θ v := by rw [hf]
        rw [hfj]; ring
  rw [hterm]
  let F : TIdx E V r 1 → V → L := fun g v =>
    match g.1 j with
    | Sum.inr _ => 0
    | Sum.inl e =>
      (∏ t ∈ Finset.univ.erase j, match g.1 t with | Sum.inl _ => 0 | Sum.inr vt => θ vt) *
      (θ v * φ v e) * u.1 g
  have hL : (∑ p : TIdx E V r 0 × E,
      match hp : p.1.1 j with
      | Sum.inl _ => (0 : L)
      | Sum.inr v =>
        (∏ t ∈ Finset.univ.erase j, match p.1.1 t with | Sum.inl _ => 0 | Sum.inr vt => θ vt) *
        (θ v * φ v p.2) * u.1 (updateLeft p.1 j (by rw [hp]; simp) p.2)) =
      ∑ q ∈ (Finset.univ : Finset (TIdx E V r 1 × V)).filter (fun q => (q.1.1 j).isLeft),
        F q.1 q.2 := by
    refine Finset.sum_bij
      (fun p _ =>
        (updateLeft p.1 j (hfilter_all p.1) p.2,
          match hp' : p.1.1 j with
          | Sum.inr v => v
          | Sum.inl _ => (hfilter_all p.1 (by rw [hp']; simp)).elim))
      (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [updateLeft]⟩)
      (fun p₁ _ p₂ _ heq => by
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        have he : p₁.2 = p₂.2 := by
          have hj := congrFun (congrArg Subtype.val h1) j
          simp only [updateLeft, Function.update_self, Sum.inl.injEq] at hj; exact hj
        apply Prod.ext _ he; apply Subtype.ext; funext t
        by_cases htj : t = j
        · subst htj
          cases hp₁ : p₁.1.1 t with
          | inl _ => exact (hfilter_all p₁.1 (by rw [hp₁]; simp)).elim
          | inr v₁ =>
            cases hp₂ : p₂.1.1 t with
            | inl _ => exact (hfilter_all p₂.1 (by rw [hp₂]; simp)).elim
            | inr v₂ =>
              have hl : (match hp' : p₁.1.1 t with | Sum.inr v => v | Sum.inl _ => (hfilter_all p₁.1 (by rw [hp']; simp)).elim) = v₁ := by
                split
                · rename_i v h'; rw [hp₁] at h'; injection h' with h'; exact h'.symm
                · rename_i _ h'; rw [hp₁] at h'; cases h'
              have hr : (match hp' : p₂.1.1 t with | Sum.inr v => v | Sum.inl _ => (hfilter_all p₂.1 (by rw [hp']; simp)).elim) = v₂ := by
                split
                · rename_i v h'; rw [hp₂] at h'; injection h' with h'; exact h'.symm
                · rename_i _ h'; rw [hp₂] at h'; cases h'
              rw [hl.symm.trans (h2.trans hr)]
        · have ht := congrFun (congrArg Subtype.val h1) t
          simp only [updateLeft, Function.update_of_ne htj] at ht; exact ht)
      (fun q hq => by
        have hL' : (q.1.1 j).isLeft := (Finset.mem_filter.mp hq).2
        cases hqj : q.1.1 j with
        | inr _ => exact (by simp [hqj] at hL')
        | inl e₁ =>
          let g₀ : TIdx E V r 0 := updateRight q.1 j hL' q.2
          have hg₀j : g₀.1 j = Sum.inr q.2 := by simp [g₀, updateRight]
          refine ⟨(g₀, e₁), Finset.mem_univ _, ?_⟩
          apply Prod.ext
          · apply Subtype.ext; funext t
            by_cases htj : t = j
            · subst htj; simp [updateLeft, hqj]
            · simp [updateLeft, g₀, updateRight, htj]
          · split
            · rename_i v h'; rw [hg₀j] at h'; injection h' with h'; exact h'.symm
            · rename_i _ h'; rw [hg₀j] at h'; cases h')
      (fun p _ => by
        dsimp only
        split
        · rename_i _ hm; exact (hfilter_all p.1 (by rw [hm]; simp)).elim
        · rename_i v hm
          have hval : (match hp' : p.1.1 j with | Sum.inr v' => v' | Sum.inl _ => (hfilter_all p.1 (by rw [hp']; simp)).elim) = v := by
            split
            · rename_i v' h'; rw [hm] at h'; injection h' with h'; exact h'.symm
            · rename_i _ h'; rw [hm] at h'; cases h'
          rw [hval]; dsimp [F]
          have hupdj : (updateLeft p.1 j (hfilter_all p.1) p.2).1 j = Sum.inl p.2 := by simp [updateLeft]
          rw [hupdj]
          have hpr : (∏ t ∈ Finset.univ.erase j,
              match (updateLeft p.1 j (hfilter_all p.1) p.2).1 t with
              | Sum.inl _ => 0 | Sum.inr vt => θ vt) =
              ∏ t ∈ Finset.univ.erase j, match p.1.1 t with | Sum.inl _ => 0 | Sum.inr vt => θ vt :=
            Finset.prod_congr rfl fun t ht => by simp [updateLeft, Finset.ne_of_mem_erase ht]
          rw [hpr])
  rw [hL, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun g _ => ?_
  cases hgj : g.1 j with
  | inr _ => simp [F, hgj]
  | inl e =>
    simp only [hgj, Sum.isLeft_inl, ↓reduceIte, F]
    calc (∑ v : V, (∏ t ∈ Finset.univ.erase j,
            match g.1 t with | Sum.inl _ => 0 | Sum.inr vt => θ vt) * (θ v * φ v e) * u.1 g)
        = (∏ t ∈ Finset.univ.erase j, match g.1 t with | Sum.inl _ => 0 | Sum.inr vt => θ vt) *
          (∑ v : V, θ v * φ v e) * u.1 g := by
            simp only [Finset.mul_sum, Finset.sum_mul]
      _ = 0 := by rw [hθφ e, mul_zero, zero_mul]
lemma evalSym0_eq_split_zero {E V : Type} [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V] {m : ℕ}
    {φ : Matrix V E L} (S : SplitModelData L E V (Fin m) Unit φ)
    (θ : V → L) (hθ : ∀ v : V, S.pV () v = θ v) (r : ℕ) (u : SymMod L E V r 0) :
    evalSym0 L θ r u = symMod_split_zero_equiv L m r (mapSym L S.pE S.pV r 0 u) := by
  change (∑ f : TIdx E V r 0,
      (∏ t : Fin r, match f.1 t with | Sum.inl _ => 0 | Sum.inr v => θ v) * u.1 f) =
    ∑ g : TIdx E V r 0,
      (∏ t : Fin r, pairWeight L S.pE S.pV (Sum.inr ()) (g.1 t)) * u.1 g
  refine Finset.sum_congr rfl fun g _ => ?_
  refine congrArg (· * u.1 g) (Finset.prod_congr rfl fun t _ => ?_)
  cases g.1 t with
  | inl _ => rfl
  | inr v => simp [pairWeight, hθ]
lemma evalSym0_surj_and_ker {E V : Type} [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V] {m : ℕ}
    {φ : Matrix V E L} (S : SplitModelData L E V (Fin m) Unit φ)
    (θ : V → L) (hθ : ∀ v : V, S.pV () v = θ v) (r : ℕ) :
    Function.Surjective (evalSym0 L (E := E) θ r) ∧
    ∀ u : SymMod L E V r 0, evalSym0 L θ r u = 0 → ∃ w : SymMod L E V r 1, diffSym L φ r 0 w = u := by
  constructor
  · intro y
    refine ⟨mapSym L S.iE S.iV r 0 ((symMod_split_zero_equiv L m r).symm y), ?_⟩
    rw [evalSym0_eq_split_zero L (E := E) (V := V) S θ hθ r, S.mapP_comp_mapI, LinearEquiv.apply_symm_apply]
  · intro u hu
    have hp0 : mapSym L S.pE S.pV r 0 u = 0 := by
      apply (symMod_split_zero_equiv L m r).injective
      rw [map_zero, ← evalSym0_eq_split_zero L S θ hθ r u, hu]
    have hh := S.homotopy_eq r 0 u
    simp only [add_zero, hp0, map_zero, sub_zero] at hh
    exact ⟨homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H r 0 u, hh⟩
end SymDualAndEval
section GradedTools
lemma locMap_cokerProj_surj {b : ℕ} {M N : GradedMod b} (f : GradedHom M N)
    (k : Fin (b + 1)) : Function.Surjective (locMap (cokerProj f) {k}) := by
  intro y
  induction y using Quotient.inductionOn' with | h a =>
  rcases a with ⟨t, q⟩
  induction q using Quotient.inductionOn' with | h x =>
  exact ⟨locMk N {k} t x, rfl⟩
lemma ker_locMap_cokerProj {b : ℕ} {M N : GradedMod b} (f : GradedHom M N)
    (k : Fin (b + 1)) (y : Loc0 N {k}) (hy : locMap (cokerProj f) {k} y = 0) :
    ∃ x : Loc0 M {k}, locMap f {k} x = y := by
  induction y using Quotient.inductionOn' with | h a =>
  rcases Quotient.exact (s := locSetoid (cokerGraded f) {k}) hy with ⟨N₀, h₁, _, hstep⟩
  dsimp only at hstep
  rw [map_zero] at hstep
  have hcomm : locStep (cokerGraded f) {k} h₁ ((cokerProj f).toFun _ a.2) =
      Submodule.Quotient.mk (locStep N {k} h₁ a.2) :=
    (locStep_comm_hom (cokerProj f) {k} h₁ a.2).symm
  rw [hcomm] at hstep
  change (Submodule.Quotient.mk (locStep N {k} h₁ a.2) : (N.comp _ ⧸ LinearMap.range (f.toFun _))) = 0 at hstep
  rw [Submodule.Quotient.mk_eq_zero] at hstep
  rcases hstep with ⟨x, hx⟩
  refine ⟨locMk M {k} N₀ x, ?_⟩
  change locMk N {k} N₀ (f.toFun _ x) = locMk N {k} a.1 a.2
  rw [hx, locMk_step]
def eqGradedHom {b : ℕ} {M N : GradedMod b} (h : M = N) : GradedHom M N :=
  h ▸ GradedHom.id M
lemma eqGradedHom_rfl {b : ℕ} (M : GradedMod b) : eqGradedHom (rfl : M = M) = GradedHom.id M := rfl
lemma eqGradedHom_comp {b : ℕ} {M N P : GradedMod b} (h₁ : M = N) (h₂ : N = P) :
    (eqGradedHom h₂).comp (eqGradedHom h₁) = eqGradedHom (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl
lemma eqGradedHom_comp_apply {b : ℕ} {M N P : GradedMod b} (h₁ : M = N) (h₂ : N = P)
    (n : ℤ) (x : M.comp n) :
    (eqGradedHom h₂).toFun n ((eqGradedHom h₁).toFun n x) = (eqGradedHom (h₁.trans h₂)).toFun n x := by
  subst h₁; subst h₂; rfl
lemma gradedHom_comp_apply {b : ℕ} {M N P : GradedMod b} (g : GradedHom N P) (f : GradedHom M N)
    (n : ℤ) (x : M.comp n) :
    (g.comp f).toFun n x = g.toFun n (f.toFun n x) := rfl
lemma shiftGraded_mulZ_apply {b : ℕ} (M : GradedMod b) (s : ℤ) (j : Fin (b + 1)) (n : ℤ)
    (x : (shiftGraded M s).comp n) :
    (shiftGraded M s).mulZ j n x = castComp M (by omega) (M.mulZ j (n + s) x) := rfl
lemma locMap_eqGradedHom_comp {b : ℕ} {M N : GradedMod b} (h : M = N) (I : Finset (Fin (b + 1)))
    (x : Loc0 M I) :
    locMap (eqGradedHom h.symm) I (locMap (eqGradedHom h) I x) = x := by
  subst h; simp [eqGradedHom, locMap_id]
lemma listOf_singleton {b : ℕ} (k : Fin (b + 1)) :
    listOf ({k} : Finset (Fin (b + 1))) = [k] := by
  unfold listOf
  exact Finset.sort_singleton _ k
lemma locStep_singleton_succ {b : ℕ} (M : GradedMod b) (k : Fin (b + 1)) (t : ℕ)
    (x : M.comp ((t : ℤ) * ({k} : Finset (Fin (b + 1))).card)) :
    locStep M {k} (Nat.le_succ t) x =
      castComp M (by simp) (M.mulZ k _ x) := by
  dsimp [locStep]
  have hsub : t + 1 - t = 1 := by omega
  have hrep : repList (t + 1 - t) (listOf ({k} : Finset (Fin (b + 1)))) = [k] := by
    rw [hsub, listOf_singleton]; rfl
  rw [mulList_eq_of_eq M hrep]
  simp [mulList, castComp_mulZ, castComp_trans]
def extCpx {b : ℕ} (C : GradedCpx b) : GradedCpx b where
  obj p := if p = 1 then cokerGraded (C.d (-1)) else C.obj p
  d p :=
    if h0 : p = 0 then
      (eqGradedHom (by rw [if_pos (by omega : p + 1 = 1)])).comp
        ((cokerProj (C.d (-1))).comp
          (eqGradedHom (by rw [if_neg (by omega : p ≠ 1), h0]; norm_num)))
    else if h1 : p = 1 then
      GradedHom.zero _ _
    else
      (eqGradedHom (by rw [if_neg (by omega : p + 1 ≠ 1)])).comp
        ((C.d p).comp (eqGradedHom (by rw [if_neg h1])))
  d_comp_d p n x := by
    by_cases hneg1 : p = -1
    · subst hneg1
      simp only [show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceDIte,
        show (-1 : ℤ) + 1 = 0 by omega, GradedHom.comp, LinearMap.comp_apply]
      change (eqGradedHom _).toFun n ((cokerProj (C.d (-1))).toFun n ((C.d (-1)).toFun n x)) = 0
      have hz : (cokerProj (C.d (-1))).toFun n ((C.d (-1)).toFun n x) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨x, rfl⟩
      rw [hz, map_zero]
    · by_cases h0 : p = 0
      · subst h0
        simp only [↓reduceDIte, show (0 : ℤ) + 1 = 1 by omega, show (1 : ℤ) ≠ 0 by omega]
        rfl
      · by_cases h1 : p = 1
        · subst h1
          simp only [show (1 : ℤ) ≠ 0 by omega, ↓reduceDIte, GradedHom.zero]
          exact map_zero _
        · have hp1_0 : p + 1 ≠ 0 := by omega
          have hp1_1 : p + 1 ≠ 1 := by omega
          simp only [h0, h1, hp1_0, hp1_1, ↓reduceDIte, GradedHom.comp, LinearMap.comp_apply]
          have hmid : (eqGradedHom (by rw [if_neg hp1_1] :
              (if p + 1 = 1 then cokerGraded (C.d (-1)) else C.obj (p + 1)) = C.obj (p + 1))).toFun n
              ((eqGradedHom (by rw [if_neg hp1_1] :
                C.obj (p + 1) = if p + 1 = 1 then cokerGraded (C.d (-1)) else C.obj (p + 1))).toFun n
                ((C.d p).toFun n ((eqGradedHom (by rw [if_neg h1])).toFun n x))) =
              (C.d p).toFun n ((eqGradedHom (by rw [if_neg h1])).toFun n x) := by
            have hc := eqGradedHom_comp (by rw [if_neg hp1_1] :
                C.obj (p + 1) = if p + 1 = 1 then cokerGraded (C.d (-1)) else C.obj (p + 1))
              (by rw [if_neg hp1_1] :
                (if p + 1 = 1 then cokerGraded (C.d (-1)) else C.obj (p + 1)) = C.obj (p + 1))
            exact congrFun (congrArg DFunLike.coe (congrFun (congrArg GradedHom.toFun hc) n)) _
          rw [hmid, C.d_comp_d, map_zero]
def cokerMapCpx {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) :
    GradedHom (cokerGraded (C.d (-1))) (cokerGraded (D.d (-1))) where
  toFun n := Submodule.mapQ (LinearMap.range ((C.d (-1)).toFun n))
    (LinearMap.range ((D.d (-1)).toFun n)) ((φ.f (-1 + 1)).toFun n) (by
      rintro y ⟨x, rfl⟩
      exact ⟨(φ.f (-1)).toFun n x, φ.comm (-1) n x⟩)
  comm_mulZ j n x := by
    induction x using Quotient.inductionOn' with | h y =>
    change Submodule.Quotient.mk ((φ.f (-1 + 1)).toFun (n + 1) ((C.obj (-1 + 1)).mulZ j n y)) =
      Submodule.Quotient.mk ((D.obj (-1 + 1)).mulZ j n ((φ.f (-1 + 1)).toFun n y))
    rw [(φ.f (-1 + 1)).comm_mulZ]
def extCpxHom {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D)
    (hD2 : ∀ n, Subsingleton ((D.obj 2).comp n)) :
    CpxHom (extCpx C) (extCpx D) where
  f p :=
    if h1 : p = 1 then
      (eqGradedHom (by simp [extCpx, h1])).comp
        ((cokerMapCpx φ).comp (eqGradedHom (by simp [extCpx, h1])))
    else
      (eqGradedHom (by simp [extCpx, h1])).comp
        ((φ.f p).comp (eqGradedHom (by simp [extCpx, h1])))
  comm p n x := by
    by_cases h0 : p = 0
    · subst h0
      simp only [extCpx, ↓reduceDIte, show (0 : ℤ) ≠ 1 by omega, show (0 : ℤ) + 1 = 1 by omega,
        GradedHom.comp, LinearMap.comp_apply]
      rfl
    · by_cases h1 : p = 1
      · subst h1
        have hsub : Subsingleton (((extCpx D).obj (1 + 1)).comp n) := by
          change Subsingleton ((if (1 : ℤ) + 1 = 1 then cokerGraded (D.d (-1)) else D.obj (1 + 1)).comp n)
          rw [if_neg (by omega)]
          exact hD2 n
        exact hsub.elim _ _
      · have hp1_1 : p + 1 ≠ 1 := by omega
        have hDp : (extCpx D).d p = (eqGradedHom (by simp [extCpx, hp1_1] : D.obj (p + 1) = (extCpx D).obj (p + 1))).comp
            ((D.d p).comp (eqGradedHom (by simp [extCpx, h1] : (extCpx D).obj p = D.obj p))) := by
          simp only [extCpx, h0, h1, ↓reduceDIte]
        have hCp : (extCpx C).d p = (eqGradedHom (by simp [extCpx, hp1_1] : C.obj (p + 1) = (extCpx C).obj (p + 1))).comp
            ((C.d p).comp (eqGradedHom (by simp [extCpx, h1] : (extCpx C).obj p = C.obj p))) := by
          simp only [extCpx, h0, h1, ↓reduceDIte]
        simp only [h1, hp1_1, ↓reduceDIte]
        rw [hDp, hCp]
        simp only [gradedHom_comp_apply, eqGradedHom_comp_apply, eqGradedHom_rfl]
        change (eqGradedHom _).toFun n ((D.d p).toFun n ((φ.f p).toFun n ((eqGradedHom _).toFun n x))) =
          (eqGradedHom _).toFun n ((φ.f (p + 1)).toFun n ((C.d p).toFun n ((eqGradedHom _).toFun n x)))
        rw [φ.comm]
lemma isLocalQis_extCpxHom {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D)
    (hCpos : ∀ p > 0, ∀ n, Subsingleton ((C.obj p).comp n))
    (hDpos : ∀ p > 0, ∀ n, Subsingleton ((D.obj p).comp n))
    (hneg : ∀ (k : Fin (b + 1)) (p : ℤ), p ≤ -2 →
      IsQisTrip (locMap (C.d p) {k}) (locMap (C.d (p + 1)) {k})
        (locMap (D.d p) {k}) (locMap (D.d (p + 1)) {k}) (locMap (φ.f (p + 1)) {k})) :
    IsLocalQis (extCpxHom φ (hDpos 2 (by omega))) := by
  have hsubLoc : ∀ (M : GradedMod b) (k : Fin (b + 1)),
      (∀ n, Subsingleton (M.comp n)) → Subsingleton (Loc0 M {k}) := fun M k hs =>
    ⟨fun x y => by
      induction x using Quotient.inductionOn' with | h a =>
      induction y using Quotient.inductionOn' with | h c =>
      change locMk M {k} a.1 a.2 = locMk M {k} c.1 c.2
      rw [locMk_eq_iff M {k}]
      exact ⟨max a.1 c.1, le_max_left _ _, le_max_right _ _, (hs _).elim _ _⟩⟩
  let heqEquiv : ∀ {M N : GradedMod b} (_ : M = N) (k : Fin (b + 1)),
      Loc0 M {k} ≃ₗ[ℂ] Loc0 N {k} := fun h k =>
    { toFun := locMap (eqGradedHom h) {k}
      invFun := locMap (eqGradedHom h.symm) {k}
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := locMap_eqGradedHom_comp h {k}
      right_inv := locMap_eqGradedHom_comp h.symm {k} }
  have hcancel : ∀ {M₁ M₂ N₁ N₂ : GradedMod b} (h₁ : M₁ = N₁) (h₂ : N₂ = M₂) (f : GradedHom N₁ N₂)
      (k : Fin (b + 1)) (x : Loc0 M₁ {k}),
      locMap (eqGradedHom h₂.symm) {k} (locMap ((eqGradedHom h₂).comp (f.comp (eqGradedHom h₁))) {k} x) =
        locMap f {k} (locMap (eqGradedHom h₁) {k} x) := by
    intro M₁ M₂ N₁ N₂ h₁ h₂ f k x
    subst h₁; subst h₂
    simp only [eqGradedHom, locMap_comp, locMap_id, LinearMap.comp_apply, LinearMap.id_apply]
  intro k p
  by_cases hp_le : p ≤ -2
  · have hp0 : p ≠ 0 := by omega
    have hp1 : p ≠ 1 := by omega
    have hpp1_0 : p + 1 ≠ 0 := by omega
    have hpp1_1 : p + 1 ≠ 1 := by omega
    have hpp2_1 : p + 1 + 1 ≠ 1 := by omega
    refine isQisTrip_of_equiv
      (heqEquiv (by change (if p = 1 then _ else C.obj p) = C.obj p; rw [if_neg hp1]) k)
      (heqEquiv (by change (if p + 1 = 1 then _ else C.obj (p + 1)) = C.obj (p + 1); rw [if_neg hpp1_1]) k)
      (heqEquiv (by change (if p + 1 + 1 = 1 then _ else C.obj (p + 1 + 1)) = C.obj (p + 1 + 1); rw [if_neg hpp2_1]) k)
      (heqEquiv (by change (if p = 1 then _ else D.obj p) = D.obj p; rw [if_neg hp1]) k)
      (heqEquiv (by change (if p + 1 = 1 then _ else D.obj (p + 1)) = D.obj (p + 1); rw [if_neg hpp1_1]) k)
      (heqEquiv (by change (if p + 1 + 1 = 1 then _ else D.obj (p + 1 + 1)) = D.obj (p + 1 + 1); rw [if_neg hpp2_1]) k)
      (fun v => by simp only [extCpx, hp0, hp1, ↓reduceDIte]; exact hcancel _ _ (C.d p) k v)
      (fun x => by simp only [extCpx, hpp1_0, hpp1_1, ↓reduceDIte]; exact hcancel _ _ (C.d (p + 1)) k x)
      (fun w => by simp only [extCpx, hp0, hp1, ↓reduceDIte]; exact hcancel _ _ (D.d p) k w)
      (fun y => by simp only [extCpx, hpp1_0, hpp1_1, ↓reduceDIte]; exact hcancel _ _ (D.d (p + 1)) k y)
      (fun x => by simp only [extCpxHom, hpp1_1, ↓reduceDIte]; exact hcancel _ _ (φ.f (p + 1)) k x)
      (hneg k p hp_le)
  · by_cases hp_m1 : p = -1
    · subst hp_m1
      have h0D : (extCpx D).obj (-1 + 1) = D.obj (-1 + 1) := by simp [extCpx]
      have h0C : (extCpx C).obj (-1 + 1) = C.obj (-1 + 1) := by simp [extCpx]
      have h1D : (extCpx D).obj (-1 + 1 + 1) = cokerGraded (D.d (-1)) := by simp [extCpx]
      have h1C : (extCpx C).obj (-1 + 1 + 1) = cokerGraded (C.d (-1)) := by simp [extCpx]
      have hdD : ∀ y, locMap (eqGradedHom h1D) {k} (locMap ((extCpx D).d (-1 + 1)) {k} y) =
          locMap (cokerProj (D.d (-1))) {k} (locMap (eqGradedHom h0D) {k} y) := by
        intro y
        have hd0 : (extCpx D).d (-1 + 1) =
            (eqGradedHom h1D.symm).comp ((cokerProj (D.d (-1))).comp (eqGradedHom h0D)) := by
          simp only [extCpx, show (-1 : ℤ) + 1 = 0 by omega, ↓reduceDIte]
        rw [hd0]; exact hcancel h0D h1D.symm (cokerProj (D.d (-1))) k y
      have hdC : ∀ x, locMap (eqGradedHom h1C) {k} (locMap ((extCpx C).d (-1 + 1)) {k} x) =
          locMap (cokerProj (C.d (-1))) {k} (locMap (eqGradedHom h0C) {k} x) := by
        intro x
        have hd0 : (extCpx C).d (-1 + 1) =
            (eqGradedHom h1C.symm).comp ((cokerProj (C.d (-1))).comp (eqGradedHom h0C)) := by
          simp only [extCpx, show (-1 : ℤ) + 1 = 0 by omega, ↓reduceDIte]
        rw [hd0]; exact hcancel h0C h1C.symm (cokerProj (C.d (-1))) k x
      have hdm1D_eq : (extCpx D).d (-1) =
          (eqGradedHom h0D.symm).comp ((D.d (-1)).comp (eqGradedHom (by simp [extCpx] : (extCpx D).obj (-1) = D.obj (-1)))) := by
        simp only [extCpx, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceDIte]
      have hdm1C_eq : (extCpx C).d (-1) =
          (eqGradedHom h0C.symm).comp ((C.d (-1)).comp (eqGradedHom (by simp [extCpx] : (extCpx C).obj (-1) = C.obj (-1)))) := by
        simp only [extCpx, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceDIte]
      constructor
      · intro y hy
        obtain ⟨w, hw⟩ := ker_locMap_cokerProj (D.d (-1)) k (locMap (eqGradedHom h0D) {k} y) (by
          rw [← hdD, hy, map_zero])
        refine ⟨0, locMap (eqGradedHom (by simp [extCpx] : D.obj (-1) = (extCpx D).obj (-1))) {k} w,
          map_zero _, ?_⟩
        rw [map_zero, zero_add]
        apply (heqEquiv h0D k).injective
        change locMap (eqGradedHom h0D) {k} (locMap ((extCpx D).d (-1)) {k} _) =
          locMap (eqGradedHom h0D) {k} y
        rw [hdm1D_eq, hcancel _ h0D.symm (D.d (-1)) k, locMap_eqGradedHom_comp, hw]
      · intro x _ hdx _
        obtain ⟨v, hv⟩ := ker_locMap_cokerProj (C.d (-1)) k (locMap (eqGradedHom h0C) {k} x) (by
          rw [← hdC, hdx, map_zero])
        refine ⟨locMap (eqGradedHom (by simp [extCpx] : C.obj (-1) = (extCpx C).obj (-1))) {k} v, ?_⟩
        apply (heqEquiv h0C k).injective
        change locMap (eqGradedHom h0C) {k} (locMap ((extCpx C).d (-1)) {k} _) =
          locMap (eqGradedHom h0C) {k} x
        rw [hdm1C_eq, hcancel _ h0C.symm (C.d (-1)) k, locMap_eqGradedHom_comp, hv]
    · by_cases hp_0 : p = 0
      · subst hp_0
        have h0D : (extCpx D).obj 0 = D.obj (-1 + 1) := by simp [extCpx]
        have h0C : (extCpx C).obj 0 = C.obj (-1 + 1) := by simp [extCpx]
        have heqD : (extCpx D).obj (0 + 1) = cokerGraded (D.d (-1)) := by simp [extCpx]
        have heqC : (extCpx C).obj (0 + 1) = cokerGraded (C.d (-1)) := by simp [extCpx]
        have hd0D : (extCpx D).d 0 = (eqGradedHom heqD.symm).comp ((cokerProj (D.d (-1))).comp (eqGradedHom h0D)) := by
          simp only [extCpx, ↓reduceDIte]
        have hd0C : (extCpx C).d 0 = (eqGradedHom heqC.symm).comp ((cokerProj (C.d (-1))).comp (eqGradedHom h0C)) := by
          simp only [extCpx, ↓reduceDIte]
        constructor
        · intro y _
          obtain ⟨w, hw⟩ := locMap_cokerProj_surj (D.d (-1)) k (locMap (eqGradedHom heqD) {k} y)
          refine ⟨0, locMap (eqGradedHom h0D.symm) {k} w, map_zero _, ?_⟩
          rw [map_zero (locMap ((extCpxHom φ (hDpos 2 (by omega))).f (0 + 1)) {k}),
              zero_add (locMap ((extCpx D).d 0) {k} (locMap (eqGradedHom h0D.symm) {k} w))]
          apply (heqEquiv heqD k).injective
          change locMap (eqGradedHom heqD) {k} (locMap ((extCpx D).d 0) {k} _) =
            locMap (eqGradedHom heqD) {k} y
          rw [hd0D, hcancel h0D heqD.symm (cokerProj (D.d (-1))) k, locMap_eqGradedHom_comp, hw]
        · intro x _ _ _
          obtain ⟨v, hv⟩ := locMap_cokerProj_surj (C.d (-1)) k (locMap (eqGradedHom heqC) {k} x)
          refine ⟨locMap (eqGradedHom h0C.symm) {k} v, ?_⟩
          apply (heqEquiv heqC k).injective
          change locMap (eqGradedHom heqC) {k} (locMap ((extCpx C).d 0) {k} _) =
            locMap (eqGradedHom heqC) {k} x
          rw [hd0C, hcancel h0C heqC.symm (cokerProj (C.d (-1))) k, locMap_eqGradedHom_comp, hv]
      · haveI : Subsingleton (Loc0 ((extCpx C).obj (p + 1)) {k}) := by
          apply hsubLoc; intro n
          change Subsingleton ((if p + 1 = 1 then cokerGraded (C.d (-1)) else C.obj (p + 1)).comp n)
          rw [if_neg (by omega)]; exact hCpos (p + 1) (by omega) n
        haveI : Subsingleton (Loc0 ((extCpx D).obj (p + 1)) {k}) := by
          apply hsubLoc; intro n
          change Subsingleton ((if p + 1 = 1 then cokerGraded (D.d (-1)) else D.obj (p + 1)).comp n)
          rw [if_neg (by omega)]; exact hDpos (p + 1) (by omega) n
        exact isQisTrip_of_subsingleton _ _ _ _ _
end GradedTools
section SymGradedSection
def symGradedSubmodule (b : ℕ) (E V : Type) (r i : ℕ) (m n : ℤ) :
    Submodule ℂ (TIdx E V r i → Homog b (n + m)) where
  carrier := { u | ∀ σ : Equiv.Perm (Fin r),
    permT (MvPolynomial (Fin (b + 1)) ℂ) σ (fun f => (u f).1) = (fun f => (u f).1) }
  zero_mem' σ := by
    have h : (fun f : TIdx E V r i => ((0 : TIdx E V r i → Homog b (n + m)) f).1) = 0 := rfl
    rw [h, map_zero]
  add_mem' {u v} hu hv σ := by
    have h : (fun f => ((u + v) f).1) = (fun f => (u f).1) + (fun f => (v f).1) := rfl
    rw [h, map_add, hu σ, hv σ]
  smul_mem' c {u} hu σ := by
    have h : (fun f => ((c • u) f).1) =
        (MvPolynomial.C c : MvPolynomial (Fin (b + 1)) ℂ) • (fun f => (u f).1) := by
      funext f; simp [Algebra.smul_def]
    rw [h, map_smul, hu σ]
noncomputable abbrev SymGraded (b : ℕ) (E V : Type) (r i : ℕ) (m : ℤ) : GradedMod b where
  comp n := symGradedSubmodule b E V r i m n
  addCommGroup _ := inferInstance
  module _ := inferInstance
  mulZ k n :=
    { toFun := fun u => ⟨fun f => (RMod b m).mulZ k n (u.1 f), fun σ => by
        have h : (fun f => ((RMod b m).mulZ k n (u.1 f)).1) =
            (MvPolynomial.X k : MvPolynomial (Fin (b + 1)) ℂ) • (fun f => (u.1 f).1) := by
          funext f; exact RMod_mulZ_val m k n (u.1 f)
        rw [h, map_smul, u.2 σ]⟩
      map_add' := fun u v => Subtype.ext (funext fun f => ((RMod b m).mulZ k n).map_add (u.1 f) (v.1 f))
      map_smul' := fun c u => Subtype.ext (funext fun f => ((RMod b m).mulZ k n).map_smul c (u.1 f)) }
  mulZ_comm i' j n u := Subtype.ext (funext fun f => (RMod b m).mulZ_comm i' j n (u.1 f))
def symGradedToSymMod {b : ℕ} {E V : Type} {r i : ℕ} {m n : ℤ}
    (u : (SymGraded b E V r i m).comp n) :
    SymMod (MvPolynomial (Fin (b + 1)) ℂ) E V r i :=
  ⟨fun f => (u.1 f).1, u.2⟩
noncomputable def inclSymGraded (b : ℕ) (E V : Type) (r i : ℕ) (m : ℤ) :
    GradedHom (SymGraded b E V r i m) (piGraded (TIdx E V r i) (fun _ => RMod b m)) where
  toFun n := (symGradedSubmodule b E V r i m n).subtype
  comm_mulZ _ _ _ := rfl
noncomputable def reynoldsSymGraded (b : ℕ) (E V : Type) (r i : ℕ) (m : ℤ) :
    GradedHom (piGraded (TIdx E V r i) (fun _ => RMod b m)) (SymGraded b E V r i m) where
  toFun n :=
    { toFun := fun u =>
        ⟨fun f => ⟨(reynoldsT (MvPolynomial (Fin (b + 1)) ℂ) E V r i (fun g => (u g).1)).1 f, by
          change ((MvPolynomial.C ((Nat.factorial r : ℂ)⁻¹) •
            ∑ σ : Equiv.Perm (Fin r), permT (MvPolynomial (Fin (b + 1)) ℂ) σ (fun g => (u g).1)) f) ∈ Homog b (n + m)
          simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
          rw [← MvPolynomial.smul_eq_C_mul]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => ?_)
          change unitSign (MvPolynomial (Fin (b + 1)) ℂ) (koszulSignSet σ⁻¹ (leftPos f.1) f.2) *
            (u (permAct σ⁻¹ f)).1 ∈ Homog b (n + m)
          rcases Int.units_eq_one_or (koszulSignSet σ⁻¹ (leftPos f.1) f.2) with h | h
          · rw [h, unitSign_one, one_mul]; exact (u _).2
          · rw [h, unitSign_neg_one, neg_one_mul]; exact Submodule.neg_mem _ (u _).2⟩,
         (reynoldsT (MvPolynomial (Fin (b + 1)) ℂ) E V r i (fun g => (u g).1)).2⟩
      map_add' := fun u v => Subtype.ext (funext fun f => Subtype.ext (by
        exact congrFun (congrArg Subtype.val
          (map_add (reynoldsT (MvPolynomial (Fin (b + 1)) ℂ) E V r i) (fun g => (u g).1) (fun g => (v g).1))) f))
      map_smul' := fun c u => Subtype.ext (funext fun f => Subtype.ext (by
        have hsm : (fun g => ((c • u) g).1) =
            (MvPolynomial.C c : MvPolynomial (Fin (b + 1)) ℂ) • (fun g => (u g).1) := by
          funext g; exact MvPolynomial.smul_eq_C_mul _ c
        have h := congrFun (congrArg Subtype.val
          (map_smul (reynoldsT (MvPolynomial (Fin (b + 1)) ℂ) E V r i)
            (MvPolynomial.C c : MvPolynomial (Fin (b + 1)) ℂ) (fun g => (u g).1))) f
        change (reynoldsT (MvPolynomial (Fin (b + 1)) ℂ) E V r i (fun g => ((c • u) g).1)).1 f =
          c • (reynoldsT (MvPolynomial (Fin (b + 1)) ℂ) E V r i (fun g => (u g).1)).1 f
        rw [hsm, h, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, ← MvPolynomial.smul_eq_C_mul])) }
  comm_mulZ k n u := Subtype.ext (funext fun f => Subtype.ext (by
    have hmul : (fun g => ((RMod b m).mulZ k n (u g)).1) =
        (MvPolynomial.X k : MvPolynomial (Fin (b + 1)) ℂ) • (fun g => (u g).1) := by
      funext g; exact RMod_mulZ_val m k n (u g)
    have h := congrFun (congrArg Subtype.val
      (map_smul (reynoldsT (MvPolynomial (Fin (b + 1)) ℂ) E V r i) (MvPolynomial.X k) (fun g => (u g).1))) f
    change (reynoldsT (MvPolynomial (Fin (b + 1)) ℂ) E V r i (fun g => ((RMod b m).mulZ k n (u g)).1)).1 f =
      ((RMod b m).mulZ k n ⟨(reynoldsT (MvPolynomial (Fin (b + 1)) ℂ) E V r i (fun g => (u g).1)).1 f, _⟩).1
    rw [hmul, h]
    exact (RMod_mulZ_val m k n
      ⟨(reynoldsT (MvPolynomial (Fin (b + 1)) ℂ) E V r i (fun g => (u g).1)).1 f, _⟩).symm))
lemma reynoldsSymGraded_incl {b : ℕ} {E V : Type} {r i : ℕ} {m : ℤ} (n : ℤ)
    (u : (SymGraded b E V r i m).comp n) :
    (reynoldsSymGraded b E V r i m).toFun n ((inclSymGraded b E V r i m).toFun n u) = u := by
  apply Subtype.ext; funext f; apply Subtype.ext
  exact congrFun (congrArg Subtype.val (reynoldsT_incl (MvPolynomial (Fin (b + 1)) ℂ) (symGradedToSymMod u))) f
noncomputable def dehomPiEquiv (b : ℕ) (k : Fin (b + 1)) (ι : Type) [Fintype ι] (m : ℤ) :
    Loc0 (piGraded ι (fun _ => RMod b m)) {k} ≃ₗ[ℂ] (ι → AffRing b) := by
  let toF : Loc0 (piGraded ι (fun _ => RMod b m)) {k} →ₗ[ℂ] (ι → AffRing b) :=
    { toFun := fun x f => dehomLoc b k m (locMap (piProjHom (fun _ => RMod b m) f) {k} x)
      map_add' := fun x y => by funext f; simp
      map_smul' := fun c x => by funext f; simp }
  refine LinearEquiv.ofBijective toF ⟨?_, ?_⟩
  · intro x y hxy
    apply loc0_pi_ext
    intro f
    exact (dehomLoc_bijective b k m).1 (congrFun hxy f)
  · intro g
    obtain ⟨x, hx⟩ := loc0_pi_surj (fun _ : ι => RMod b m) {k} (fun f => (dehomEquiv b k m).symm (g f))
    refine ⟨x, funext fun f => ?_⟩
    change dehomLoc b k m (locMap (piProjHom (fun _ => RMod b m) f) {k} x) = g f
    rw [hx f]
    exact (dehomEquiv b k m).apply_symm_apply (g f)
lemma dehomPiEquiv_locMk {b : ℕ} (k : Fin (b + 1)) {ι : Type} [Fintype ι] (m : ℤ)
    (t : ℕ) (u : (piGraded ι (fun _ => RMod b m)).comp ((t : ℤ) * ({k} : Finset (Fin (b + 1))).card))
    (f : ι) :
    dehomPiEquiv b k ι m (locMk _ {k} t u) f = dehomRing b k (u f).1 :=
  dehomLoc_locMk b k m t (u f)
lemma permT_mapRing {R S : Type*} [CommRing R] [CommRing S] (ψ : R →+* S)
    {E V : Type} {r i : ℕ} (σ : Equiv.Perm (Fin r)) (u : TMod R E V r i) (f : TIdx E V r i) :
    permT S σ (fun g => ψ (u g)) f = ψ (permT R σ u f) := by
  dsimp [permT]
  rw [map_mul]
  congr 1
  rcases Int.units_eq_one_or (koszulSignSet σ⁻¹ (leftPos f.1) f.2) with h | h
  · rw [h, unitSign_one, unitSign_one, map_one]
  · rw [h, unitSign_neg_one, unitSign_neg_one, map_neg, map_one]
noncomputable def dehomSymEquiv (b : ℕ) (k : Fin (b + 1))
    (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] (r i : ℕ) (m : ℤ) :
    Loc0 (SymGraded b E V r i m) {k} ≃ₗ[ℂ] SymMod (AffRing b) E V r i := by
  let toF : Loc0 (SymGraded b E V r i m) {k} →ₗ[ℂ] SymMod (AffRing b) E V r i :=
    { toFun := fun x =>
        ⟨dehomPiEquiv b k (TIdx E V r i) m (locMap (inclSymGraded b E V r i m) {k} x), by
          induction x using Quotient.inductionOn' with | h a =>
          intro σ; funext f
          have heq : dehomPiEquiv b k (TIdx E V r i) m
              (locMap (inclSymGraded b E V r i m) {k} (Quotient.mk'' a)) =
              fun g => (dehomRing b k).toRingHom (a.2.1 g).1 :=
            funext fun g => by
              change dehomPiEquiv b k (TIdx E V r i) m
                (locMk (piGraded (TIdx E V r i) (fun _ => RMod b m)) {k} a.1 a.2.1) g = _
              exact dehomPiEquiv_locMk k m a.1 a.2.1 g
          rw [heq, permT_mapRing (dehomRing b k).toRingHom]
          exact congrArg (dehomRing b k) (congrFun (a.2.2 σ) f)⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by
        funext f; simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower,
          Pi.smul_apply, Algebra.smul_def]; rfl) }
  have hrey : ∀ y : Loc0 (piGraded (TIdx E V r i) (fun _ => RMod b m)) {k},
      toF (locMap (reynoldsSymGraded b E V r i m) {k} y) =
        reynoldsT (AffRing b) E V r i (dehomPiEquiv b k (TIdx E V r i) m y) := by
    intro y
    induction y using Quotient.inductionOn' with | h a =>
    apply Subtype.ext; funext f
    have hrey_val : ∀ (L : Type) [CommRing L] [Algebra ℂ L] (u : TMod L E V r i),
        (reynoldsT L E V r i u).1 f =
        algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) * ∑ σ : Equiv.Perm (Fin r), permT L σ u f := by
      intro L _ _ u
      change (algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) • ∑ σ : Equiv.Perm (Fin r), permT L σ u) f = _
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hL : (toF (locMap (reynoldsSymGraded b E V r i m) {k} (Quotient.mk'' a))).1 f =
        dehomRing b k ((reynoldsT (MvPolynomial (Fin (b + 1)) ℂ) E V r i (fun g => (a.2 g).1)).1 f) := by
      change dehomPiEquiv b k (TIdx E V r i) m
        (locMk (piGraded (TIdx E V r i) (fun _ => RMod b m)) {k} a.1 ((reynoldsSymGraded b E V r i m).toFun _ a.2).1) f = _
      exact dehomPiEquiv_locMk k m a.1 ((reynoldsSymGraded b E V r i m).toFun _ a.2).1 f
    have hR : dehomPiEquiv b k (TIdx E V r i) m (Quotient.mk'' a) =
        fun g => (dehomRing b k).toRingHom (a.2 g).1 :=
      funext fun g => by
        change dehomPiEquiv b k (TIdx E V r i) m
          (locMk (piGraded (TIdx E V r i) (fun _ => RMod b m)) {k} a.1 a.2) g = _
        exact dehomPiEquiv_locMk k m a.1 a.2 g
    rw [hL, hR, hrey_val, hrey_val, map_mul, AlgHom.commutes, map_sum]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    exact (permT_mapRing (dehomRing b k).toRingHom σ (fun g => (a.2 g).1) f).symm
  refine LinearEquiv.ofBijective toF ⟨?_, ?_⟩
  · intro x₁ x₂ h
    have hval : (toF x₁).1 = (toF x₂).1 := congrArg Subtype.val h
    have hincl : locMap (inclSymGraded b E V r i m) {k} x₁ = locMap (inclSymGraded b E V r i m) {k} x₂ :=
      (dehomPiEquiv b k (TIdx E V r i) m).injective hval
    have hcomp : ∀ x : Loc0 (SymGraded b E V r i m) {k},
        locMap (reynoldsSymGraded b E V r i m) {k} (locMap (inclSymGraded b E V r i m) {k} x) = x := by
      intro x; induction x using Quotient.inductionOn' with | h a =>
      change locMk (SymGraded b E V r i m) {k} a.1
        ((reynoldsSymGraded b E V r i m).toFun _ ((inclSymGraded b E V r i m).toFun _ a.2)) =
        locMk (SymGraded b E V r i m) {k} a.1 a.2
      rw [reynoldsSymGraded_incl]
    rw [← hcomp x₁, ← hcomp x₂, hincl]
  · intro w
    refine ⟨locMap (reynoldsSymGraded b E V r i m) {k} ((dehomPiEquiv b k (TIdx E V r i) m).symm w.1), ?_⟩
    rw [hrey, LinearEquiv.apply_symm_apply, reynoldsT_incl]
lemma dehomSymEquiv_locMk {b : ℕ} (k : Fin (b + 1))
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] {r i : ℕ} {m : ℤ}
    (t : ℕ) (u : (SymGraded b E V r i m).comp ((t : ℤ) * ({k} : Finset (Fin (b + 1))).card))
    (f : TIdx E V r i) :
    (dehomSymEquiv b k E V r i m (locMk _ {k} t u)).1 f = dehomRing b k (u.1 f).1 := by
  change dehomPiEquiv b k (TIdx E V r i) m
    (locMk (piGraded (TIdx E V r i) (fun _ => RMod b m)) {k} t u.1) f = _
  exact dehomPiEquiv_locMk k m t u.1 f
lemma castHomog_val {b : ℕ} {m₁ m₂ : ℤ} (h : m₁ = m₂) (x : Homog b m₁) :
    (castHomog h x).1 = x.1 := by subst h; rfl
lemma castComp_SymGraded_val {b : ℕ} {E V : Type} {r i : ℕ} {m n₁ n₂ : ℤ} (h : n₁ = n₂)
    (u : (SymGraded b E V r i m).comp n₁) (f : TIdx E V r i) :
    ((castComp (SymGraded b E V r i m) h u).1 f).1 = (u.1 f).1 := by subst h; rfl
noncomputable def shiftSymGradedHom (b : ℕ) (E V : Type) (r i : ℕ) (m s : ℤ) :
    GradedHom (shiftGraded (SymGraded b E V r i m) s) (SymGraded b E V r i (m + s)) where
  toFun n :=
    { toFun := fun u => ⟨fun f => castHomog (by omega) (u.1 f), fun σ => by
        have h : (fun f => (castHomog (by omega : (n + s) + m = n + (m + s)) (u.1 f)).1) =
            fun f => (u.1 f).1 := funext fun f => castHomog_val _ (u.1 f)
        rw [h]; exact u.2 σ⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => Subtype.ext (by simp only [castHomog_val]; rfl))
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => Subtype.ext (by simp only [castHomog_val]; rfl)) }
  comm_mulZ j n u := Subtype.ext (funext fun f => Subtype.ext (by
    change (castHomog _ (((shiftGraded (SymGraded b E V r i m) s).mulZ j n u).1 f)).1 =
      ((RMod b (m + s)).mulZ j n (castHomog _ (u.1 f))).1
    erw [shiftGraded_mulZ_apply]
    rw [castHomog_val, castComp_SymGraded_val]
    exact (RMod_mulZ_val m j (n + s) (u.1 f)).trans
      ((RMod_mulZ_val (m + s) j n (castHomog _ (u.1 f))).trans (by rw [castHomog_val])).symm))
noncomputable def shiftSymGradedInv (b : ℕ) (E V : Type) (r i : ℕ) (m s : ℤ) :
    GradedHom (SymGraded b E V r i (m + s)) (shiftGraded (SymGraded b E V r i m) s) where
  toFun n :=
    { toFun := fun u => ⟨fun f => castHomog (by omega) (u.1 f), fun σ => by
        have h : (fun f => (castHomog (by omega : n + (m + s) = (n + s) + m) (u.1 f)).1) =
            fun f => (u.1 f).1 := funext fun f => castHomog_val _ (u.1 f)
        rw [h]; exact u.2 σ⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => Subtype.ext (by simp only [castHomog_val]; rfl))
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => Subtype.ext (by simp only [castHomog_val]; rfl)) }
  comm_mulZ j n u := Subtype.ext (funext fun f => Subtype.ext (by
    change (castHomog (by omega : n + 1 + (m + s) = n + 1 + s + m) ((RMod b (m + s)).mulZ j n (u.1 f))).1 =
      (((shiftGraded (SymGraded b E V r i m) s).mulZ j n ⟨fun g => castHomog (by omega) (u.1 g), _⟩).1 f).1
    erw [shiftGraded_mulZ_apply]
    rw [castComp_SymGraded_val]
    exact (castHomog_val (by omega : n + 1 + (m + s) = n + 1 + s + m) ((RMod b (m + s)).mulZ j n (u.1 f))).trans
      ((RMod_mulZ_val (m + s) j n (u.1 f)).trans
        ((RMod_mulZ_val m j (n + s) (castHomog _ (u.1 f))).trans (by rw [castHomog_val])).symm)))
lemma shiftSymGradedHom_val {b : ℕ} {E V : Type} {r i : ℕ} {m s n : ℤ}
    (u : (shiftGraded (SymGraded b E V r i m) s).comp n) (f : TIdx E V r i) :
    (((shiftSymGradedHom b E V r i m s).toFun n u).1 f).1 = (u.1 f).1 :=
  castHomog_val _ (u.1 f)
lemma shiftSymGradedInv_val {b : ℕ} {E V : Type} {r i : ℕ} {m s n : ℤ}
    (u : (SymGraded b E V r i (m + s)).comp n) (f : TIdx E V r i) :
    (((shiftSymGradedInv b E V r i m s).toFun n u).1 f).1 = (u.1 f).1 :=
  castHomog_val _ (u.1 f)
noncomputable def dehomShiftSymEquiv (b : ℕ) (k : Fin (b + 1))
    (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] (r i : ℕ) (m s : ℤ) :
    Loc0 (shiftGraded (SymGraded b E V r i m) s) {k} ≃ₗ[ℂ] SymMod (AffRing b) E V r i :=
  LinearEquiv.trans
    { toFun := locMap (shiftSymGradedHom b E V r i m s) {k}
      invFun := locMap (shiftSymGradedInv b E V r i m s) {k}
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x => by
        induction x using Quotient.inductionOn' with | h a =>
        exact congrArg (locMk (shiftGraded (SymGraded b E V r i m) s) {k} a.1)
          (Subtype.ext (funext fun f => Subtype.ext (by rw [shiftSymGradedInv_val, shiftSymGradedHom_val])))
      right_inv := fun x => by
        induction x using Quotient.inductionOn' with | h a =>
        exact congrArg (locMk (SymGraded b E V r i (m + s)) {k} a.1)
          (Subtype.ext (funext fun f => Subtype.ext (by rw [shiftSymGradedHom_val, shiftSymGradedInv_val]))) }
    (dehomSymEquiv b k E V r i (m + s))
lemma dehomShiftSymEquiv_locMk {b : ℕ} (k : Fin (b + 1))
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] {r i : ℕ} {m s : ℤ}
    (t : ℕ) (u : (shiftGraded (SymGraded b E V r i m) s).comp ((t : ℤ) * ({k} : Finset (Fin (b + 1))).card))
    (f : TIdx E V r i) :
    (dehomShiftSymEquiv b k E V r i m s (locMk _ {k} t u)).1 f = dehomRing b k (u.1 f).1 := by
  change (dehomSymEquiv b k E V r i (m + s)
    (locMk (SymGraded b E V r i (m + s)) {k} t ((shiftSymGradedHom b E V r i m s).toFun _ u))).1 f = _
  rw [dehomSymEquiv_locMk, shiftSymGradedHom_val]
noncomputable def localizedSymEquiv {A : Type*} [CommRing A] [Algebra ℂ A] (S : Submonoid A)
    (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] (r i : ℕ) :
    LocalizedModule S (SymMod A E V r i) ≃ₗ[Localization S] SymMod (Localization S) E V r i := by
  let L := Localization S
  let toF : LocalizedModule S (SymMod A E V r i) →ₗ[L] SymMod L E V r i :=
    { toFun := fun x =>
        ⟨localizedPiEquiv S (TIdx E V r i) (LocalizedModule.map S (SymMod A E V r i).subtype x), by
          induction x using LocalizedModule.induction_on with | h u s =>
          intro σ; funext f
          have hmk : ∀ g, localizedPiEquiv S (TIdx E V r i)
              (LocalizedModule.map S (SymMod A E V r i).subtype (LocalizedModule.mk u s)) g =
              Localization.mk (u.1 g) s := fun _ => by
            rw [LocalizedModule.map_mk]; rfl
          have hscal : (fun g => Localization.mk (u.1 g) s) =
              Localization.mk (1 : A) s • (fun g => algebraMap A L (u.1 g)) := by
            funext g
            change Localization.mk (u.1 g) s = Localization.mk (1 : A) s * algebraMap A L (u.1 g)
            rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
          have hfun : localizedPiEquiv S (TIdx E V r i)
              (LocalizedModule.map S (SymMod A E V r i).subtype (LocalizedModule.mk u s)) =
              Localization.mk (1 : A) s • (fun g => algebraMap A L (u.1 g)) := by
            funext g; rw [hmk g]; exact congrFun hscal g
          rw [hfun, map_smul, Pi.smul_apply, Pi.smul_apply]
          congr 1
          rw [permT_mapRing (algebraMap A L), u.2 σ]⟩
      map_add' := fun x y => Subtype.ext (by simp)
      map_smul' := fun c x => Subtype.ext (by simp) }
  have hrey : ∀ y : LocalizedModule S (TMod A E V r i),
      toF (LocalizedModule.map S (reynoldsT A E V r i) y) =
        reynoldsT L E V r i (localizedPiEquiv S (TIdx E V r i) y) := by
    intro y
    induction y using LocalizedModule.induction_on with | h u s =>
    apply Subtype.ext; funext f
    have hLHS : (toF (LocalizedModule.map S (reynoldsT A E V r i) (LocalizedModule.mk u s))).1 f =
        Localization.mk ((reynoldsT A E V r i u).1 f) s := by
      dsimp [toF]; rw [LocalizedModule.map_mk, LocalizedModule.map_mk]; rfl
    have hscal : localizedPiEquiv S (TIdx E V r i) (LocalizedModule.mk u s) =
        Localization.mk (1 : A) s • (fun g => algebraMap A L (u g)) := by
      funext g
      change Localization.mk (u g) s = Localization.mk (1 : A) s * algebraMap A L (u g)
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
    rw [hLHS, hscal, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
    have hmk : Localization.mk ((reynoldsT A E V r i u).1 f) s =
        Localization.mk (1 : A) s * algebraMap A L ((reynoldsT A E V r i u).1 f) := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
    rw [hmk]; congr 1
    change algebraMap A L (algebraMap ℂ A ((Nat.factorial r : ℂ)⁻¹) •
        (∑ σ : Equiv.Perm (Fin r), permT A σ u) f) =
      algebraMap ℂ L ((Nat.factorial r : ℂ)⁻¹) •
        (∑ σ : Equiv.Perm (Fin r), permT L σ (fun g => algebraMap A L (u g))) f
    simp only [smul_eq_mul, Finset.sum_apply]
    rw [map_mul, ← IsScalarTower.algebraMap_apply ℂ A L, map_sum]
    congr 1; refine Finset.sum_congr rfl fun σ _ => (permT_mapRing (algebraMap A L) σ u f).symm
  refine LinearEquiv.ofBijective toF ⟨?_, ?_⟩
  · intro x₁ x₂ h
    have hval : (toF x₁).1 = (toF x₂).1 := congrArg Subtype.val h
    have hincl : LocalizedModule.map S (SymMod A E V r i).subtype x₁ =
        LocalizedModule.map S (SymMod A E V r i).subtype x₂ :=
      (localizedPiEquiv S (TIdx E V r i)).injective hval
    have hcomp : ∀ x : LocalizedModule S (SymMod A E V r i),
        LocalizedModule.map S (reynoldsT A E V r i)
          (LocalizedModule.map S (SymMod A E V r i).subtype x) = x := by
      intro x; induction x using LocalizedModule.induction_on with | h u s =>
      simp only [LocalizedModule.map_mk, Submodule.coe_subtype, reynoldsT_incl]
    rw [← hcomp x₁, ← hcomp x₂, hincl]
  · intro w
    refine ⟨LocalizedModule.map S (reynoldsT A E V r i) ((localizedPiEquiv S (TIdx E V r i)).symm w.1), ?_⟩
    rw [hrey, LinearEquiv.apply_symm_apply, reynoldsT_incl]
lemma localizedSymEquiv_mk {A : Type*} [CommRing A] [Algebra ℂ A] (S : Submonoid A)
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] {r i : ℕ}
    (u : SymMod A E V r i) (s : S) (f : TIdx E V r i) :
    (localizedSymEquiv S E V r i (LocalizedModule.mk u s)).1 f = Localization.mk (u.1 f) s := by
  change localizedPiEquiv S (TIdx E V r i)
    (LocalizedModule.map S (SymMod A E V r i).subtype (LocalizedModule.mk u s)) f = _
  rw [LocalizedModule.map_mk]
  rfl
lemma localizedSymEquiv_diffSym {A : Type*} [CommRing A] [Algebra ℂ A] (S : Submonoid A)
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (φ : V → E → A) (r i : ℕ) (x : LocalizedModule S (SymMod A E V r (i + 1))) :
    localizedSymEquiv S E V r i (LocalizedModule.map S (diffSym A φ r i) x) =
      diffSym (Localization S) (fun v e => algebraMap A (Localization S) (φ v e)) r i
        (localizedSymEquiv S E V r (i + 1) x) := by
  induction x using LocalizedModule.induction_on with | h u s =>
  apply Subtype.ext; funext g
  rw [LocalizedModule.map_mk, localizedSymEquiv_mk]
  have hL : (diffSym (Localization S) (fun v e => algebraMap A (Localization S) (φ v e)) r i
      (localizedSymEquiv S E V r (i + 1) (LocalizedModule.mk u s))).1 g =
    ∑ j : Fin r, match hg : g.1 j with
      | Sum.inl _ => 0
      | Sum.inr v => ((-1 : Localization S) ^ leftRank (leftPos g.1) j) *
          ∑ e : E, algebraMap A (Localization S) (φ v e) *
            Localization.mk (u.1 (updateLeft g j (by rw [hg]; simp) e)) s := by
    change (∑ j : Fin r, match hg : g.1 j with
      | Sum.inl _ => (0 : Localization S)
      | Sum.inr v => ((-1 : Localization S) ^ leftRank (leftPos g.1) j) *
          ∑ e : E, algebraMap A (Localization S) (φ v e) *
            (localizedSymEquiv S E V r (i + 1) (LocalizedModule.mk u s)).1 (updateLeft g j (by rw [hg]; simp) e)) = _
    simp_rw [localizedSymEquiv_mk]
  rw [hL]
  change Localization.mk (∑ j : Fin r, match hg : g.1 j with
      | Sum.inl _ => (0 : A)
      | Sum.inr v => ((-1 : A) ^ leftRank (leftPos g.1) j) *
          ∑ e : E, φ v e * u.1 (updateLeft g j (by rw [hg]; simp) e)) s = _
  have hmk : ∀ a : A, Localization.mk a s = Localization.mk (1 : A) s * algebraMap A (Localization S) a :=
    fun a => by rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
  rw [hmk, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · simp
  · rename_i v hg
    rw [map_mul, map_pow, map_neg, map_one, map_sum, ← mul_assoc, mul_comm (Localization.mk (1 : A) s),
        mul_assoc, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun e _ => ?_)
    rw [map_mul, hmk (u.1 _)]; ring
lemma localizedSymEquiv_contractSym {A : Type*} [CommRing A] [Algebra ℂ A] (S : Submonoid A)
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (θ : V → A) (r i : ℕ) (x : LocalizedModule S (SymMod A E V (r + 1) i)) :
    localizedSymEquiv S E V r i (LocalizedModule.map S (contractSym A θ r i) x) =
      contractSym (Localization S) (fun v => algebraMap A (Localization S) (θ v)) r i
        (localizedSymEquiv S E V (r + 1) i x) := by
  induction x using LocalizedModule.induction_on with | h u s =>
  apply Subtype.ext; funext g
  rw [LocalizedModule.map_mk, localizedSymEquiv_mk]
  have hL : (contractSym (Localization S) (fun v => algebraMap A (Localization S) (θ v)) r i
      (localizedSymEquiv S E V (r + 1) i (LocalizedModule.mk u s))).1 g =
    ∑ v : V, algebraMap A (Localization S) (θ v) * Localization.mk (u.1 (snocRight g v)) s := by
    change ∑ v : V, algebraMap A (Localization S) (θ v) *
      (localizedSymEquiv S E V (r + 1) i (LocalizedModule.mk u s)).1 (snocRight g v) = _
    simp_rw [localizedSymEquiv_mk]
  rw [hL]
  change Localization.mk (∑ v : V, θ v * u.1 (snocRight g v)) s = _
  have hmk : ∀ a : A, Localization.mk a s = Localization.mk (1 : A) s * algebraMap A (Localization S) a :=
    fun a => by rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
  rw [hmk, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_mul, hmk (u.1 _)]; ring
end SymGradedSection

section ChartAndGradedOps
abbrev EIdx (a b : ℕ) := Fin (b * a + b - 1)
abbrev VIdx (a b : ℕ) := Fin (b * a + 1)
noncomputable def chartPt (b : ℕ) (k : Fin (b + 1)) : Fin (b + 1) → AffRing b :=
  k.insertNth (α := fun _ => AffRing b) (1 : AffRing b) (fun i : Fin b => MvPolynomial.X i)
lemma algebraMap_dehomRing (b : ℕ) (k : Fin (b + 1)) (𝔪 : Ideal (AffRing b)) [𝔪.IsPrime]
    (P : MvPolynomial (Fin (b + 1)) ℂ) :
    algebraMap (AffRing b) (Localization.AtPrime 𝔪) (dehomRing b k P) =
      MvPolynomial.aeval (R := ℂ)
        (fun j => algebraMap (AffRing b) (Localization.AtPrime 𝔪) (chartPt b k j)) P := by
  let f₁ : MvPolynomial (Fin (b + 1)) ℂ →ₐ[ℂ] Localization.AtPrime 𝔪 :=
    (IsScalarTower.toAlgHom ℂ (AffRing b) (Localization.AtPrime 𝔪)).comp (dehomRing b k)
  let f₂ : MvPolynomial (Fin (b + 1)) ℂ →ₐ[ℂ] Localization.AtPrime 𝔪 :=
    MvPolynomial.aeval (fun j => algebraMap (AffRing b) (Localization.AtPrime 𝔪) (chartPt b k j))
  have h : f₁ = f₂ := by
    apply MvPolynomial.algHom_ext; intro j
    simp [f₁, f₂, dehomRing, chartPt]
  exact AlgHom.congr_fun h P
lemma diffSym_apply_val {L : Type*} [CommRing L] [Algebra ℂ L] {E V : Type} [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V] (φ : V → E → L) (r i : ℕ)
    (u : SymMod L E V r (i + 1)) (g : TIdx E V r i) :
    (diffSym L φ r i u).1 g =
      ∑ j : Fin r, match hg : g.1 j with
        | Sum.inl _ => (0 : L)
        | Sum.inr v => ((-1 : L) ^ leftRank (leftPos g.1) j) *
            ∑ e : E, φ v e * u.1 (updateLeft g j (by rw [hg]; simp) e) := rfl
lemma evalSym0_apply_val {L : Type*} [CommRing L] {E V : Type} [Fintype E] [DecidableEq E]
    [Fintype V] [DecidableEq V] (θ : V → L) (r : ℕ) (u : SymMod L E V r 0) :
    evalSym0 L θ r u =
      ∑ f : TIdx E V r 0,
        (∏ t : Fin r, match f.1 t with | Sum.inl _ => (0 : L) | Sum.inr v => θ v) * u.1 f := rfl
lemma zeroGraded_comp_subsingleton (b : ℕ) (n : ℤ) : Subsingleton ((zeroGraded b).comp n) :=
  inferInstanceAs (Subsingleton PUnit)
lemma eqGradedHom_rfl_apply {b : ℕ} {M : GradedMod b} (h : M = M) (n : ℤ) (x : M.comp n) :
    (eqGradedHom h).toFun n x = x := rfl
lemma GradedHom.ext' {b : ℕ} {M N : GradedMod b} {f g : GradedHom M N}
    (h : ∀ n x, f.toFun n x = g.toFun n x) : f = g := by
  cases f; cases g; congr; funext n; exact LinearMap.ext (h n)
lemma SymGraded_congr {b : ℕ} {E V : Type} {r i₁ i₂ : ℕ} {m₁ m₂ : ℤ}
    (hi : i₁ = i₂) (hm : m₁ = m₂) :
    SymGraded b E V r i₁ m₁ = SymGraded b E V r i₂ m₂ := by
  subst hi; subst hm; rfl
lemma SymGraded_congr₃ {b : ℕ} {E V : Type} {r₁ r₂ i₁ i₂ : ℕ} {m₁ m₂ : ℤ}
    (hr : r₁ = r₂) (hi : i₁ = i₂) (hm : m₁ = m₂) :
    SymGraded b E V r₁ i₁ m₁ = SymGraded b E V r₂ i₂ m₂ := by
  subst hr; subst hi; subst hm; rfl
lemma subsingleton_loc0_of_comp {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1)))
    (hs : ∀ n, Subsingleton (M.comp n)) : Subsingleton (Loc0 M I) :=
  ⟨fun x y => by
    induction x using Quotient.inductionOn' with | h s =>
    induction y using Quotient.inductionOn' with | h t =>
    change locMk M I s.1 s.2 = locMk M I t.1 t.2
    rw [locMk_eq_iff M I]
    exact ⟨max s.1 t.1, le_max_left _ _, le_max_right _ _, (hs _).elim _ _⟩⟩
noncomputable def eqLocEquiv {b : ℕ} {M N : GradedMod b} (h : M = N) (k : Fin (b + 1)) :
    Loc0 M {k} ≃ₗ[ℂ] Loc0 N {k} where
  toFun := locMap (eqGradedHom h) {k}
  invFun := locMap (eqGradedHom h.symm) {k}
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := locMap_eqGradedHom_comp h {k}
  right_inv := locMap_eqGradedHom_comp h.symm {k}
lemma eqLocEquiv_apply {b : ℕ} {M N : GradedMod b} (h : M = N) (k : Fin (b + 1)) (x : Loc0 M {k}) :
    eqLocEquiv h k x = locMap (eqGradedHom h) {k} x := rfl
lemma shiftHom_conj_eqGradedHom {b : ℕ} {M₁ M₂ N₁ N₂ : GradedMod b}
    (h₁ : M₁ = M₂) (h₂ : N₁ = N₂) (f : GradedHom M₂ N₁) (s : ℤ) :
    shiftHom ((eqGradedHom h₂).comp (f.comp (eqGradedHom h₁))) s =
      (eqGradedHom (congrArg (fun X => shiftGraded X s) h₂)).comp
        ((shiftHom f s).comp (eqGradedHom (congrArg (fun X => shiftGraded X s) h₁))) := by
  subst h₁; subst h₂; rfl
lemma locMap_conj_eqGradedHom {b : ℕ} {M₁ M₂ N₁ N₂ : GradedMod b}
    (h₁ : M₁ = M₂) (h₂ : N₁ = N₂) (f : GradedHom M₂ N₁) (k : Fin (b + 1)) (x : Loc0 M₁ {k}) :
    locMap (eqGradedHom h₂.symm) {k} (locMap ((eqGradedHom h₂).comp (f.comp (eqGradedHom h₁))) {k} x) =
      locMap f {k} (locMap (eqGradedHom h₁) {k} x) := by
  subst h₁; subst h₂
  simp only [eqGradedHom, locMap_comp, locMap_id, LinearMap.comp_apply, LinearMap.id_apply]
lemma localizedModule_map_zero {R : Type*} [CommRing R] (S : Submonoid R)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (x : LocalizedModule S M) :
    LocalizedModule.map S (0 : M →ₗ[R] N) x = 0 := by
  induction x using LocalizedModule.induction_on with | h m s =>
  rw [LocalizedModule.map_mk, LinearMap.zero_apply, LocalizedModule.zero_mk]
lemma isQisTrip_of_addEquiv {A B : Type*} [CommRing A] [CommRing B]
    {C₀ C₁ C₂ D₀ D₁ D₂ C'₀ C'₁ C'₂ D'₀ D'₁ D'₂ : Type*}
    [AddCommGroup C₀] [Module A C₀] [AddCommGroup C₁] [Module A C₁] [AddCommGroup C₂] [Module A C₂]
    [AddCommGroup D₀] [Module A D₀] [AddCommGroup D₁] [Module A D₁] [AddCommGroup D₂] [Module A D₂]
    [AddCommGroup C'₀] [Module B C'₀] [AddCommGroup C'₁] [Module B C'₁] [AddCommGroup C'₂] [Module B C'₂]
    [AddCommGroup D'₀] [Module B D'₀] [AddCommGroup D'₁] [Module B D'₁] [AddCommGroup D'₂] [Module B D'₂]
    {dC₀ : C₀ →ₗ[A] C₁} {dC₁ : C₁ →ₗ[A] C₂} {dD₀ : D₀ →ₗ[A] D₁} {dD₁ : D₁ →ₗ[A] D₂} {f₁ : C₁ →ₗ[A] D₁}
    {dC'₀ : C'₀ →ₗ[B] C'₁} {dC'₁ : C'₁ →ₗ[B] C'₂} {dD'₀ : D'₀ →ₗ[B] D'₁} {dD'₁ : D'₁ →ₗ[B] D'₂} {f'₁ : C'₁ →ₗ[B] D'₁}
    (eC₀ : C₀ ≃+ C'₀) (eC₁ : C₁ ≃+ C'₁) (eC₂ : C₂ ≃+ C'₂)
    (eD₀ : D₀ ≃+ D'₀) (eD₁ : D₁ ≃+ D'₁) (eD₂ : D₂ ≃+ D'₂)
    (hdC0 : ∀ v, eC₁ (dC₀ v) = dC'₀ (eC₀ v)) (hdC1 : ∀ x, eC₂ (dC₁ x) = dC'₁ (eC₁ x))
    (hdD0 : ∀ w, eD₁ (dD₀ w) = dD'₀ (eD₀ w)) (hdD1 : ∀ y, eD₂ (dD₁ y) = dD'₁ (eD₁ y))
    (hf1 : ∀ x, eD₁ (f₁ x) = f'₁ (eC₁ x))
    (hqis' : IsQisTrip dC'₀ dC'₁ dD'₀ dD'₁ f'₁) :
    IsQisTrip dC₀ dC₁ dD₀ dD₁ f₁ := by
  constructor
  · intro y hy
    have hy' : dD'₁ (eD₁ y) = 0 := by rw [← hdD1, hy, map_zero]
    obtain ⟨x', w', hdx', hxy'⟩ := hqis'.1 (eD₁ y) hy'
    refine ⟨eC₁.symm x', eD₀.symm w', eC₂.injective (by rw [hdC1, eC₁.apply_symm_apply, hdx', map_zero]),
      eD₁.injective (by rw [map_add, hf1, hdD0, eC₁.apply_symm_apply, eD₀.apply_symm_apply, hxy'])⟩
  · intro x w hdx hfw
    have hdx' : dC'₁ (eC₁ x) = 0 := by rw [← hdC1, hdx, map_zero]
    have hfw' : f'₁ (eC₁ x) = dD'₀ (eD₀ w) := by rw [← hf1, hfw, hdD0]
    obtain ⟨v', hv'⟩ := hqis'.2 (eC₁ x) (eD₀ w) hdx' hfw'
    exact ⟨eC₀.symm v', eC₁.injective (by rw [hdC0, eC₀.apply_symm_apply, hv'])⟩
noncomputable def diffSymGraded (a b r i : ℕ) :
    GradedHom (SymGraded b (EIdx a b) (VIdx a b) r (i + 1) (-(i + 1 : ℤ)))
      (SymGraded b (EIdx a b) (VIdx a b) r i (-(i : ℤ))) where
  toFun n :=
    { toFun := fun u =>
        ⟨fun g => ⟨(diffSym (MvPolynomial (Fin (b + 1)) ℂ) (fun v e => Wmat a b e v) r i
              (symGradedToSymMod u)).1 g, by
            rw [diffSym_apply_val]
            refine Submodule.sum_mem _ fun j _ => ?_
            split
            · exact Submodule.zero_mem _
            · rename_i v hg
              have hsign : ∀ (m : ℕ) (p : MvPolynomial (Fin (b + 1)) ℂ),
                  p ∈ Homog b (n + -(i : ℤ)) →
                  ((-1 : MvPolynomial (Fin (b + 1)) ℂ) ^ m) * p ∈ Homog b (n + -(i : ℤ)) := by
                intro m p hp
                induction m with
                | zero => simpa using hp
                | succ m ih => rw [pow_succ', mul_assoc, neg_one_mul]; exact Submodule.neg_mem _ ih
              refine hsign _ _ (Submodule.sum_mem _ fun e _ => ?_)
              have hmul := mul_mem_Homog (Wmat_mem_Homog a b e v) (u.1 (updateLeft g j (by rw [hg]; simp) e)).2
              have hdeg : (1 : ℤ) + (n + -(i + 1 : ℤ)) = n + -(i : ℤ) := by omega
              exact hdeg ▸ hmul⟩,
          (diffSym (MvPolynomial (Fin (b + 1)) ℂ) (fun v e => Wmat a b e v) r i
            (symGradedToSymMod u)).2⟩
      map_add' := fun u v => Subtype.ext (funext fun g => Subtype.ext (
        congrFun (congrArg Subtype.val
          (map_add (diffSym (MvPolynomial (Fin (b + 1)) ℂ) (fun v e => Wmat a b e v) r i)
            (symGradedToSymMod u) (symGradedToSymMod v))) g))
      map_smul' := fun c u => Subtype.ext (funext fun g => Subtype.ext (by
        have hsm : symGradedToSymMod (c • u) =
            (MvPolynomial.C c : MvPolynomial (Fin (b + 1)) ℂ) • symGradedToSymMod u := by
          apply Subtype.ext; funext f; exact MvPolynomial.smul_eq_C_mul _ c
        have h := congrFun (congrArg Subtype.val
          (map_smul (diffSym (MvPolynomial (Fin (b + 1)) ℂ) (fun v e => Wmat a b e v) r i)
            (MvPolynomial.C c : MvPolynomial (Fin (b + 1)) ℂ) (symGradedToSymMod u))) g
        change (diffSym _ _ r i (symGradedToSymMod (c • u))).1 g = c • (diffSym _ _ r i (symGradedToSymMod u)).1 g
        rw [hsm, h, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, ← MvPolynomial.smul_eq_C_mul])) }
  comm_mulZ k n u := Subtype.ext (funext fun g => Subtype.ext (by
    have hmul : symGradedToSymMod ((SymGraded b (EIdx a b) (VIdx a b) r (i + 1) (-(i + 1 : ℤ))).mulZ k n u) =
        (MvPolynomial.X k : MvPolynomial (Fin (b + 1)) ℂ) • symGradedToSymMod u := by
      apply Subtype.ext; funext f; exact RMod_mulZ_val _ k n (u.1 f)
    have h := congrFun (congrArg Subtype.val
      (map_smul (diffSym (MvPolynomial (Fin (b + 1)) ℂ) (fun v e => Wmat a b e v) r i)
        (MvPolynomial.X k : MvPolynomial (Fin (b + 1)) ℂ) (symGradedToSymMod u))) g
    change (diffSym _ _ r i (symGradedToSymMod ((SymGraded _ _ _ r (i + 1) _).mulZ k n u))).1 g =
      ((RMod b (-(i : ℤ))).mulZ k n ⟨(diffSym _ _ r i (symGradedToSymMod u)).1 g, _⟩).1
    rw [hmul, h]
    exact (RMod_mulZ_val _ k n ⟨(diffSym _ _ r i (symGradedToSymMod u)).1 g, _⟩).symm))
lemma dehomSymEquiv_diffSymGraded (a b r i : ℕ) (k : Fin (b + 1))
    (x : Loc0 (SymGraded b (EIdx a b) (VIdx a b) r (i + 1) (-(i + 1 : ℤ))) {k}) :
    dehomSymEquiv b k (EIdx a b) (VIdx a b) r i (-(i : ℤ)) (locMap (diffSymGraded a b r i) {k} x) =
      diffSym (AffRing b) (fun v e => dehomRing b k (Wmat a b e v)) r i
        (dehomSymEquiv b k (EIdx a b) (VIdx a b) r (i + 1) (-(i + 1 : ℤ)) x) := by
  induction x using Quotient.inductionOn' with | h s =>
  apply Subtype.ext; funext g
  have hL : (dehomSymEquiv b k (EIdx a b) (VIdx a b) r i (-(i : ℤ))
      (locMap (diffSymGraded a b r i) {k} (locMk _ {k} s.1 s.2))).1 g =
      dehomRing b k ((diffSym (MvPolynomial (Fin (b + 1)) ℂ) (fun v e => Wmat a b e v) r i
        (symGradedToSymMod s.2)).1 g) :=
    dehomSymEquiv_locMk k s.1 ((diffSymGraded a b r i).toFun _ s.2) g
  change (dehomSymEquiv b k (EIdx a b) (VIdx a b) r i (-(i : ℤ))
      (locMap (diffSymGraded a b r i) {k} (locMk _ {k} s.1 s.2))).1 g =
    (diffSym (AffRing b) (fun v e => dehomRing b k (Wmat a b e v)) r i
      (dehomSymEquiv b k (EIdx a b) (VIdx a b) r (i + 1) (-(i + 1 : ℤ)) (locMk _ {k} s.1 s.2))).1 g
  rw [hL, diffSym_apply_val, diffSym_apply_val, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · exact map_zero _
  · rw [map_mul, map_pow, map_neg, map_one, map_sum]
    congr 1; refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, dehomSymEquiv_locMk]; rfl
lemma dehomShiftSymEquiv_diffSymGraded (a b r i : ℕ) (s' : ℤ) (k : Fin (b + 1))
    (x : Loc0 (shiftGraded (SymGraded b (EIdx a b) (VIdx a b) r (i + 1) (-(i + 1 : ℤ))) s') {k}) :
    dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) r i (-(i : ℤ)) s'
        (locMap (shiftHom (diffSymGraded a b r i) s') {k} x) =
      diffSym (AffRing b) (fun v e => dehomRing b k (Wmat a b e v)) r i
        (dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) r (i + 1) (-(i + 1 : ℤ)) s' x) := by
  induction x using Quotient.inductionOn' with | h s =>
  apply Subtype.ext; funext g
  have hL : (dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) r i (-(i : ℤ)) s'
      (locMap (shiftHom (diffSymGraded a b r i) s') {k} (locMk _ {k} s.1 s.2))).1 g =
      dehomRing b k ((diffSym (MvPolynomial (Fin (b + 1)) ℂ) (fun v e => Wmat a b e v) r i
        (symGradedToSymMod s.2)).1 g) :=
    dehomShiftSymEquiv_locMk k s.1 ((diffSymGraded a b r i).toFun _ s.2) g
  change (dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) r i (-(i : ℤ)) s'
      (locMap (shiftHom (diffSymGraded a b r i) s') {k} (locMk _ {k} s.1 s.2))).1 g =
    (diffSym (AffRing b) (fun v e => dehomRing b k (Wmat a b e v)) r i
      (dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) r (i + 1) (-(i + 1 : ℤ)) s' (locMk _ {k} s.1 s.2))).1 g
  rw [hL, diffSym_apply_val, diffSym_apply_val, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · exact map_zero _
  · rw [map_mul, map_pow, map_neg, map_one, map_sum]
    congr 1; refine Finset.sum_congr rfl fun e _ => ?_
    rw [map_mul, dehomShiftSymEquiv_locMk]; rfl
noncomputable def contractSymGraded (a b r i : ℕ) :
    GradedHom (SymGraded b (EIdx a b) (VIdx a b) (r + 1) i (-(i : ℤ)))
      (shiftGraded (SymGraded b (EIdx a b) (VIdx a b) r i (-(i : ℤ))) (a : ℤ)) where
  toFun n :=
    { toFun := fun u =>
        ⟨fun g => ⟨(contractSym (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) r i (symGradedToSymMod u)).1 g, by
            change (∑ v : VIdx a b, cStd a b v * (u.1 (snocRight g v)).1) ∈ Homog b ((n + (a : ℤ)) + -(i : ℤ))
            refine Submodule.sum_mem _ fun v _ => ?_
            have hmul := mul_mem_Homog (cStd_mem_Homog a b v) (u.1 (snocRight g v)).2
            have hdeg : (a : ℤ) + (n + -(i : ℤ)) = (n + (a : ℤ)) + -(i : ℤ) := by omega
            exact hdeg ▸ hmul⟩,
          (contractSym (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) r i (symGradedToSymMod u)).2⟩
      map_add' := fun u v => Subtype.ext (funext fun g => Subtype.ext (
        congrFun (congrArg Subtype.val
          (map_add (contractSym (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) r i)
            (symGradedToSymMod u) (symGradedToSymMod v))) g))
      map_smul' := fun c u => Subtype.ext (funext fun g => Subtype.ext (by
        have hsm : symGradedToSymMod (c • u) =
            (MvPolynomial.C c : MvPolynomial (Fin (b + 1)) ℂ) • symGradedToSymMod u := by
          apply Subtype.ext; funext f; exact MvPolynomial.smul_eq_C_mul _ c
        have h := congrFun (congrArg Subtype.val
          (map_smul (contractSym (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) r i)
            (MvPolynomial.C c : MvPolynomial (Fin (b + 1)) ℂ) (symGradedToSymMod u))) g
        change (contractSym _ _ r i (symGradedToSymMod (c • u))).1 g = c • (contractSym _ _ r i (symGradedToSymMod u)).1 g
        rw [hsm, h, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, ← MvPolynomial.smul_eq_C_mul])) }
  comm_mulZ k n u := Subtype.ext (funext fun g => Subtype.ext (by
    have hmul : symGradedToSymMod ((SymGraded b (EIdx a b) (VIdx a b) (r + 1) i (-(i : ℤ))).mulZ k n u) =
        (MvPolynomial.X k : MvPolynomial (Fin (b + 1)) ℂ) • symGradedToSymMod u := by
      apply Subtype.ext; funext f; exact RMod_mulZ_val _ k n (u.1 f)
    have h := congrFun (congrArg Subtype.val
      (map_smul (contractSym (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) r i)
        (MvPolynomial.X k : MvPolynomial (Fin (b + 1)) ℂ) (symGradedToSymMod u))) g
    change (contractSym _ _ r i (symGradedToSymMod ((SymGraded _ _ _ (r + 1) i _).mulZ k n u))).1 g =
      (((shiftGraded (SymGraded b (EIdx a b) (VIdx a b) r i (-(i : ℤ))) (a : ℤ)).mulZ k n ⟨_, _⟩).1 g).1
    erw [shiftGraded_mulZ_apply]
    rw [castComp_SymGraded_val, hmul, h]
    exact (RMod_mulZ_val _ k (n + a) ⟨(contractSym _ _ r i (symGradedToSymMod u)).1 g, _⟩).symm))
lemma dehomShiftSymEquiv_contractSymGraded (a b r i : ℕ) (k : Fin (b + 1))
    (x : Loc0 (SymGraded b (EIdx a b) (VIdx a b) (r + 1) i (-(i : ℤ))) {k}) :
    dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) r i (-(i : ℤ)) a (locMap (contractSymGraded a b r i) {k} x) =
      contractSym (AffRing b) (fun v => dehomRing b k (cStd a b v)) r i
        (dehomSymEquiv b k (EIdx a b) (VIdx a b) (r + 1) i (-(i : ℤ)) x) := by
  induction x using Quotient.inductionOn' with | h s =>
  apply Subtype.ext; funext g
  have hL := dehomShiftSymEquiv_locMk k s.1 ((contractSymGraded a b r i).toFun _ s.2) g
  change (dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) r i (-(i : ℤ)) a
    (locMk _ {k} s.1 ((contractSymGraded a b r i).toFun _ s.2))).1 g = _
  rw [hL]
  have hR : (contractSym (AffRing b) (fun v => dehomRing b k (cStd a b v)) r i
      (dehomSymEquiv b k (EIdx a b) (VIdx a b) (r + 1) i (-(i : ℤ)) (locMk _ {k} s.1 s.2))).1 g =
    ∑ v : VIdx a b, dehomRing b k (cStd a b v) * dehomRing b k (s.2.1 (snocRight g v)).1 := by
    change (∑ v : VIdx a b, dehomRing b k (cStd a b v) *
      (dehomSymEquiv b k (EIdx a b) (VIdx a b) (r + 1) i (-(i : ℤ)) (locMk _ {k} s.1 s.2)).1 (snocRight g v)) = _
    simp_rw [dehomSymEquiv_locMk]
  change _ = (contractSym (AffRing b) (fun v => dehomRing b k (cStd a b v)) r i
      (dehomSymEquiv b k (EIdx a b) (VIdx a b) (r + 1) i (-(i : ℤ)) (locMk _ {k} s.1 s.2))).1 g
  rw [hR]
  change dehomRing b k (∑ v : VIdx a b, cStd a b v * (s.2.1 (snocRight g v)).1) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun v _ => map_mul _ _ _
noncomputable def evalSym0Graded (a b r : ℕ) :
    GradedHom (SymGraded b (EIdx a b) (VIdx a b) r 0 0) (RMod b ((r * a : ℕ) : ℤ)) where
  toFun n :=
    { toFun := fun u =>
        ⟨evalSym0 (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) r (symGradedToSymMod u), by
          rw [evalSym0_apply_val]
          refine Submodule.sum_mem _ fun f _ => ?_
          have hprod : (∏ t : Fin r, match f.1 t with
              | Sum.inl _ => (0 : MvPolynomial (Fin (b + 1)) ℂ) | Sum.inr v => cStd a b v) ∈
              Homog b ((r * a : ℕ) : ℤ) := by
            have hgen : ∀ (S : Finset (Fin r)),
                (∏ t ∈ S, match f.1 t with
                  | Sum.inl _ => (0 : MvPolynomial (Fin (b + 1)) ℂ) | Sum.inr v => cStd a b v) ∈
                Homog b ((S.card * a : ℕ) : ℤ) := by
              intro S
              induction S using Finset.induction_on with
              | empty =>
                simp only [Finset.prod_empty, Finset.card_empty, zero_mul, Nat.cast_zero]
                exact isHomogeneous_iff_mem_Homog.mp (MvPolynomial.isHomogeneous_one _ _)
              | @insert j S hj ih =>
                rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
                have hjmem : (match f.1 j with
                    | Sum.inl _ => (0 : MvPolynomial (Fin (b + 1)) ℂ) | Sum.inr v => cStd a b v) ∈
                    Homog b (a : ℤ) := by
                  cases f.1 j with
                  | inl _ => exact Submodule.zero_mem _
                  | inr v => exact cStd_mem_Homog a b v
                have hmul := mul_mem_Homog hjmem ih
                have hdeg : (a : ℤ) + ((S.card * a : ℕ) : ℤ) = (((S.card + 1) * a : ℕ) : ℤ) := by
                  push_cast; ring
                exact hdeg ▸ hmul
            simpa using hgen Finset.univ
          have huf : (symGradedToSymMod u).1 f = (u.1 f).1 := rfl
          rw [huf]
          have hdeg : ((r * a : ℕ) : ℤ) + (n + 0) = n + ((r * a : ℕ) : ℤ) := by omega
          rw [← hdeg]
          have hprod' : (∏ t : Fin r, match f.1 t with
              | Sum.inl _ => (0 : MvPolynomial (Fin (b + 1)) ℂ) | Sum.inr v => cStd a b v) * (u.1 f).1 ∈
              Homog b (((r * a : ℕ) : ℤ) + (n + 0)) :=
            mul_mem_Homog hprod (u.1 f).2
          convert hprod' using 2
          exact Finset.prod_congr rfl fun t _ => by cases f.1 t <;> rfl⟩
      map_add' := fun u v => Subtype.ext (map_add (evalSym0 _ (cStd a b) r) (symGradedToSymMod u) (symGradedToSymMod v))
      map_smul' := fun c u => Subtype.ext (by
        have hsm : symGradedToSymMod (c • u) =
            (MvPolynomial.C c : MvPolynomial (Fin (b + 1)) ℂ) • symGradedToSymMod u := by
          apply Subtype.ext; funext f; exact MvPolynomial.smul_eq_C_mul _ c
        have h := map_smul (evalSym0 (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) r)
          (MvPolynomial.C c : MvPolynomial (Fin (b + 1)) ℂ) (symGradedToSymMod u)
        change evalSym0 _ _ r (symGradedToSymMod (c • u)) = c • evalSym0 _ _ r (symGradedToSymMod u)
        rw [hsm, h, smul_eq_mul, ← MvPolynomial.smul_eq_C_mul]) }
  comm_mulZ k n u := Subtype.ext (by
    have hmul : symGradedToSymMod ((SymGraded b (EIdx a b) (VIdx a b) r 0 0).mulZ k n u) =
        (MvPolynomial.X k : MvPolynomial (Fin (b + 1)) ℂ) • symGradedToSymMod u := by
      apply Subtype.ext; funext f; exact RMod_mulZ_val _ k n (u.1 f)
    have h := map_smul (evalSym0 (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) r)
      (MvPolynomial.X k : MvPolynomial (Fin (b + 1)) ℂ) (symGradedToSymMod u)
    change evalSym0 _ _ r (symGradedToSymMod ((SymGraded _ _ _ r 0 0).mulZ k n u)) =
      ((RMod b ((r * a : ℕ) : ℤ)).mulZ k n ⟨evalSym0 _ _ r (symGradedToSymMod u), _⟩).1
    rw [hmul, h]
    exact (RMod_mulZ_val _ k n ⟨evalSym0 _ _ r (symGradedToSymMod u), _⟩).symm)
lemma evalSym0Graded_comp_diffSymGraded (a b r : ℕ) (n : ℤ)
    (u : (SymGraded b (EIdx a b) (VIdx a b) r 1 (-1)).comp n) :
    (evalSym0Graded a b r).toFun n ((diffSymGraded a b r 0).toFun n u) = 0 := by
  apply Subtype.ext
  exact evalSym0_comp_diffSym (MvPolynomial (Fin (b + 1)) ℂ)
    (fun v e => Wmat a b e v) (cStd a b)
    (fun e => by simpa [mul_comm] using Wmat_mul_cStd a b e) r (symGradedToSymMod u)
lemma dehomEquiv_evalSym0Graded (a b r : ℕ) (k : Fin (b + 1))
    (x : Loc0 (SymGraded b (EIdx a b) (VIdx a b) r 0 0) {k}) :
    dehomEquiv b k ((r * a : ℕ) : ℤ) (locMap (evalSym0Graded a b r) {k} x) =
      evalSym0 (AffRing b) (fun v => dehomRing b k (cStd a b v)) r
        (dehomSymEquiv b k (EIdx a b) (VIdx a b) r 0 0 x) := by
  induction x using Quotient.inductionOn' with | h s =>
  have hL : dehomEquiv b k ((r * a : ℕ) : ℤ) (locMap (evalSym0Graded a b r) {k} (locMk _ {k} s.1 s.2)) =
      dehomRing b k (evalSym0 (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) r (symGradedToSymMod s.2)) :=
    dehomLoc_locMk b k _ s.1 _
  change dehomEquiv b k ((r * a : ℕ) : ℤ) (locMap (evalSym0Graded a b r) {k} (locMk _ {k} s.1 s.2)) =
    evalSym0 (AffRing b) (fun v => dehomRing b k (cStd a b v)) r
      (dehomSymEquiv b k (EIdx a b) (VIdx a b) r 0 0 (locMk _ {k} s.1 s.2))
  rw [hL, evalSym0_apply_val, evalSym0_apply_val, map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_mul, map_prod, dehomSymEquiv_locMk]
  congr 1; refine Finset.prod_congr rfl fun t _ => ?_
  cases f.1 t with
  | inl _ => exact map_zero _
  | inr _ => rfl
end ChartAndGradedOps
section BinaryFormComplexes
noncomputable def S_cpx (a b r : ℕ) : GradedCpx b where
  obj p := if -(r : ℤ) ≤ p ∧ p ≤ 0 then SymGraded b (EIdx a b) (VIdx a b) r (-p).toNat p else zeroGraded b
  d p :=
    if h : -(r : ℤ) ≤ p ∧ p < 0 then
      (eqGradedHom (by
        rw [if_pos (by omega : -(r : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0)]
        exact SymGraded_congr rfl (by omega))).comp
        ((diffSymGraded a b r (-(p + 1)).toNat).comp
          (eqGradedHom (by
            rw [if_pos (by omega : -(r : ℤ) ≤ p ∧ p ≤ 0)]
            exact SymGraded_congr (by omega) (by omega))))
    else GradedHom.zero _ _
  d_comp_d p n x := by
    by_cases h1 : -(r : ℤ) ≤ p ∧ p < 0
    · by_cases h2 : -(r : ℤ) ≤ p + 1 ∧ p + 1 < 0
      · rw [dif_pos h1, dif_pos h2]
        simp only [GradedHom.comp, LinearMap.comp_apply]
        rw [eqGradedHom_comp_apply]
        have hdd : ∀ (i₀ i₁ : ℕ) (hi : i₁ = i₀ + 1)
            (u : (SymGraded b (EIdx a b) (VIdx a b) r (i₁ + 1) (-((i₁ + 1 : ℕ) : ℤ))).comp n),
            (diffSymGraded a b r i₀).toFun n
              ((eqGradedHom (SymGraded_congr hi (by omega))).toFun n
                ((diffSymGraded a b r i₁).toFun n u)) = 0 := by
          intro i₀ i₁ hi u; subst hi
          apply Subtype.ext; funext g; apply Subtype.ext
          exact congrFun (diffT_comp_diffT (MvPolynomial (Fin (b + 1)) ℂ) (fun v e => Wmat a b e v) r i₀
            (symGradedToSymMod u).1) g
        have hi : (-(p + 1)).toNat = (-(p + 1 + 1)).toNat + 1 := by omega
        rw [hdd (-(p + 1 + 1)).toNat (-(p + 1)).toNat hi, map_zero]
      · rw [dif_neg h2]; rfl
    · rw [dif_neg h1]; exact map_zero _
lemma S_cpx_d_eq {a b r r' i : ℕ} {p : ℤ} (hr : r = r')
    (hp : -(r : ℤ) ≤ p ∧ p < 0) (hi : (-(p + 1)).toNat = i)
    (h1 : (S_cpx a b r).obj p = SymGraded b (EIdx a b) (VIdx a b) r' (i + 1) (-((i + 1 : ℕ) : ℤ)))
    (h2 : (S_cpx a b r).obj (p + 1) = SymGraded b (EIdx a b) (VIdx a b) r' i (-(i : ℤ))) :
    (S_cpx a b r).d p = (eqGradedHom h2.symm).comp ((diffSymGraded a b r' i).comp (eqGradedHom h1)) := by
  subst hr; subst hi
  change (if h : -(r : ℤ) ≤ p ∧ p < 0 then _ else GradedHom.zero _ _) = _
  rw [dif_pos hp]; rfl
lemma S_cpx_d_zero_apply {a b r : ℕ} {p : ℤ} (hp : ¬ (-(r : ℤ) ≤ p ∧ p < 0))
    (n : ℤ) (x : ((S_cpx a b r).obj p).comp n) :
    ((S_cpx a b r).d p).toFun n x = 0 := by
  unfold S_cpx; dsimp only; rw [dif_neg hp]; rfl
noncomputable def S_hat (a b : ℕ) : GradedCpx b where
  obj p := if p = 1 then RMod b ((b * a : ℕ) : ℤ) else (S_cpx a b b).obj p
  d p :=
    if h0 : p = 0 then
      (eqGradedHom (by rw [if_pos (by omega : p + 1 = 1)])).comp
        ((evalSym0Graded a b b).comp
          (eqGradedHom (by
            rw [if_neg (by omega : p ≠ 1)]
            simp only [S_cpx, h0, show -(b : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 by omega, and_self, ↓reduceIte,
              neg_zero, Int.toNat_zero])))
    else if h1 : p = 1 then GradedHom.zero _ _
    else
      (eqGradedHom (by rw [if_neg (by omega : p + 1 ≠ 1)])).comp
        (((S_cpx a b b).d p).comp (eqGradedHom (by rw [if_neg h1])))
  d_comp_d p n x := by
    by_cases hneg1 : p = -1
    · subst hneg1
      simp only [show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceDIte,
        show (-1 : ℤ) + 1 = 0 by omega, gradedHom_comp_apply]
      rw [eqGradedHom_comp_apply]
      by_cases hb : 1 ≤ b
      · have hdm1 := S_cpx_d_eq (a := a) (b := b) (r := b) rfl (p := -1) (by omega) (by decide : (-((-1 : ℤ) + 1)).toNat = 0)
          (by simp [S_cpx, show -(b : ℤ) ≤ -1 by omega]) (by simp [S_cpx])
        have hev : (evalSym0Graded a b b).toFun n
            ((eqGradedHom (by simp [S_cpx] :
              (S_cpx a b b).obj 0 = SymGraded b (EIdx a b) (VIdx a b) b 0 0)).toFun n
              (((S_cpx a b b).d (-1)).toFun n
                ((eqGradedHom (by simp : (if (-1 : ℤ) = 1 then RMod b ((b * a : ℕ) : ℤ) else (S_cpx a b b).obj (-1)) =
                  (S_cpx a b b).obj (-1))).toFun n x))) = 0 := by
          rw [hdm1]
          simp only [GradedHom.comp, LinearMap.comp_apply]
          rw [eqGradedHom_comp_apply, eqGradedHom_rfl_apply, evalSym0Graded_comp_diffSymGraded]
        rw [hev, map_zero]
      · have h0b : b = 0 := by omega
        subst h0b
        rw [S_cpx_d_zero_apply (by omega), map_zero, map_zero, map_zero]
    · by_cases h0 : p = 0
      · subst h0; simp only [↓reduceDIte, show (0 : ℤ) + 1 = 1 by omega, show (1 : ℤ) ≠ 0 by omega]; rfl
      · by_cases h1 : p = 1
        · subst h1; simp only [show (1 : ℤ) ≠ 0 by omega, ↓reduceDIte, GradedHom.zero]; exact map_zero _
        · have hp1_0 : p + 1 ≠ 0 := by omega
          have hp1_1 : p + 1 ≠ 1 := by omega
          simp only [h0, h1, hp1_0, hp1_1, ↓reduceDIte, gradedHom_comp_apply]
          rw [eqGradedHom_comp_apply, eqGradedHom_rfl_apply, (S_cpx a b b).d_comp_d, map_zero]
lemma S_cpx_pos_subsingleton (a b r : ℕ) : ∀ p > 0, ∀ n, Subsingleton (((S_cpx a b r).obj p).comp n) := by
  intro p hp n
  change Subsingleton ((if -(r : ℤ) ≤ p ∧ p ≤ 0 then _ else zeroGraded b).comp n)
  rw [if_neg (by omega)]
  exact zeroGraded_comp_subsingleton b n
lemma sHat_neg_comp0_subsingleton (a b : ℕ) :
    ∀ p : ℤ, p < 0 → Subsingleton (((S_hat a b).obj p).comp 0) := by
  intro p hp
  change Subsingleton ((if p = 1 then RMod b ((b * a : ℕ) : ℤ) else (S_cpx a b b).obj p).comp 0)
  rw [if_neg (by omega)]
  by_cases hrg : -(b : ℤ) ≤ p ∧ p ≤ 0
  · change Subsingleton ((if -(b : ℤ) ≤ p ∧ p ≤ 0 then _ else zeroGraded b).comp 0)
    rw [if_pos hrg]
    have hs : Subsingleton (Homog b (0 + p)) := Homog_subsingleton_of_neg (by omega)
    exact ⟨fun u v => Subtype.ext (funext fun f => hs.elim _ _)⟩
  · change Subsingleton ((if -(b : ℤ) ≤ p ∧ p ≤ 0 then _ else zeroGraded b).comp 0)
    rw [if_neg hrg]; exact zeroGraded_comp_subsingleton b 0
theorem psiStd_inj_of_sHat_d0_inj (a b : ℕ)
    (hinj : Function.Injective (((S_hat a b).d 0).toFun 0))
    (P : MvPolynomial (Fin (b * a + 1)) ℂ) (hP : P.IsHomogeneous b)
    (h0 : psiStd a b P = 0) : P = 0 := by
  let vOf : TIdx (EIdx a b) (VIdx a b) b 0 → (Fin b → VIdx a b) := fun f t =>
    match hf : f.1 t with
    | Sum.inr v => v
    | Sum.inl _ =>
      have hmem : t ∈ leftPos f.1 := by simp [leftPos, hf]
      have hpos : 0 < (leftPos f.1).card := Finset.card_pos.mpr ⟨t, hmem⟩
      (by have := f.2; omega : False).elim
  let mOf : (Fin b → VIdx a b) → (VIdx a b →₀ ℕ) := fun w => ∑ t : Fin b, Finsupp.single (w t) 1
  let mult : (VIdx a b →₀ ℕ) → ℕ := fun μ => (Finset.univ.filter (fun w : Fin b → VIdx a b => mOf w = μ)).card
  have hex : ∀ (n : ℕ) (ν : VIdx a b →₀ ℕ), ν.sum (fun _ k => k) = n →
      ∃ w : Fin n → VIdx a b, (∑ t : Fin n, Finsupp.single (w t) 1) = ν := by
    intro n
    induction n with
    | zero =>
      intro ν hν
      refine ⟨Fin.elim0, ?_⟩
      ext r; simp only [Finset.univ_eq_empty, Finset.sum_empty, Finsupp.coe_zero, Pi.zero_apply]
      have hle : ν r ≤ ν.sum (fun _ k => k) := by
        by_cases hr : r ∈ ν.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
        · simp [Finsupp.notMem_support_iff.mp hr]
      omega
    | succ n ih =>
      intro ν hν
      have hne : ν.support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have : ν.sum (fun _ k => k) = 0 := by simp [Finsupp.sum, hempty]
        omega
      obtain ⟨r₀, hr₀⟩ := hne
      have hpos : 0 < ν r₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr₀)
      let ν' : VIdx a b →₀ ℕ := ν - Finsupp.single r₀ 1
      have hadd : ν' + Finsupp.single r₀ 1 = ν := by
        ext r; by_cases hr : r = r₀
        · subst hr; simp only [ν', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]; omega
        · simp only [ν', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply, if_neg (Ne.symm hr), Nat.sub_zero, add_zero]
      have hsum' : ν'.sum (fun _ k => k) = n := by
        have hs : (ν' + Finsupp.single r₀ 1).sum (fun _ k => k) =
            ν'.sum (fun _ k => k) + (Finsupp.single r₀ 1).sum (fun _ k => k) :=
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
        rw [hadd, hν, Finsupp.sum_single_index rfl] at hs; omega
      obtain ⟨w', hw'⟩ := ih ν' hsum'
      refine ⟨Fin.snoc w' r₀, ?_⟩
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, hw', hadd]
  have hvOf_bij : Function.Bijective vOf := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun w => ⟨fun t => Sum.inr (w t), by simp [leftPos]⟩, ?_, ?_⟩
    · intro f; apply Subtype.ext; funext t
      dsimp only [vOf]
      split
      · rename_i v hf; exact hf.symm
      · rename_i _ hf
        have hmem : t ∈ leftPos f.1 := by simp [leftPos, hf]
        have hpos : 0 < (leftPos f.1).card := Finset.card_pos.mpr ⟨t, hmem⟩
        have := f.2; omega
    · intro w; funext t; rfl
  let uSym : (SymGraded b (EIdx a b) (VIdx a b) b 0 0).comp 0 :=
    ⟨fun f => ⟨MvPolynomial.C (P.coeff (mOf (vOf f)) / (mult (mOf (vOf f)) : ℂ)), by
        rw [show (0 : ℤ) + 0 = (0 : ℕ) by rfl, ← isHomogeneous_iff_mem_Homog]
        exact MvPolynomial.isHomogeneous_C _ _⟩, by
      intro σ; funext f
      dsimp [permT]
      have hsign1 : koszulSignSet σ⁻¹ (leftPos f.1) f.2 = 1 := by
        have hperm : koszulPermSet σ⁻¹ (leftPos f.1) f.2 = 1 := by
          apply Equiv.Perm.ext; intro t; exact t.elim0
        rw [koszulSignSet, hperm, map_one]
      rw [hsign1, unitSign_one, one_mul]
      have hm_eq : mOf (vOf (permAct σ⁻¹ f)) = mOf (vOf f) := by
        have hv : ∀ t, vOf (permAct σ⁻¹ f) t = vOf f (σ t) := fun t => by
          dsimp [vOf, permAct]
          have hinv : (Equiv.symm σ⁻¹) t = σ t := rfl
          split
          · rename_i v h1
            rw [hinv] at h1
            split
            · rename_i v' h2; rw [h1] at h2; injection h2
            · rename_i _ h2; rw [h1] at h2; cases h2
          · rename_i _ h1
            rw [hinv] at h1
            have hmem : σ t ∈ leftPos f.1 := by simp [leftPos, h1]
            have hpos : 0 < (leftPos f.1).card := Finset.card_pos.mpr ⟨σ t, hmem⟩
            have := f.2; omega
        dsimp [mOf]
        simp_rw [hv]
        exact Equiv.sum_comp σ (fun t => Finsupp.single (vOf f t) 1)
      rw [hm_eq]⟩
  have heval_eq : ((evalSym0Graded a b b).toFun 0 uSym).1 = psiStd a b P := by
    change evalSym0 (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) b (symGradedToSymMod uSym) = psiStd a b P
    rw [evalSym0_apply_val]
    have hprod_v : ∀ f : TIdx (EIdx a b) (VIdx a b) b 0,
        (∏ t : Fin b, match f.1 t with | Sum.inl _ => (0 : MvPolynomial (Fin (b + 1)) ℂ) | Sum.inr v => cStd a b v) =
        ∏ t : Fin b, cStd a b (vOf f t) := fun f => Finset.prod_congr rfl fun t _ => by
      cases hf : f.1 t with
      | inl _ =>
        have hmem : t ∈ leftPos f.1 := by simp [leftPos, hf]
        have hpos : 0 < (leftPos f.1).card := Finset.card_pos.mpr ⟨t, hmem⟩
        have := f.2; omega
      | inr v =>
        dsimp only [vOf]
        split
        · rename_i v' h2; rw [hf] at h2; injection h2 with hv; rw [hv]
        · rename_i _ h2; rw [hf] at h2; cases h2
    refine (Finset.sum_congr rfl fun f _ => congrArg (· * (symGradedToSymMod uSym).1 f)
      ((Finset.prod_congr rfl fun t _ => by cases f.1 t <;> rfl).trans (hprod_v f))).trans ?_
    rw [← Equiv.sum_comp (Equiv.ofBijective vOf hvOf_bij).symm]
    have hrew : (∑ w : Fin b → VIdx a b,
        (∏ t : Fin b, cStd a b (vOf ((Equiv.ofBijective vOf hvOf_bij).symm w) t)) *
        (symGradedToSymMod uSym).1 ((Equiv.ofBijective vOf hvOf_bij).symm w)) =
        ∑ w : Fin b → VIdx a b,
          (P.coeff (mOf w) / (mult (mOf w) : ℂ)) • ∏ t : Fin b, cStd a b (w t) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have hvw : vOf ((Equiv.ofBijective vOf hvOf_bij).symm w) = w :=
        (Equiv.ofBijective vOf hvOf_bij).apply_symm_apply w
      change (∏ t : Fin b, cStd a b (vOf ((Equiv.ofBijective vOf hvOf_bij).symm w) t)) *
        MvPolynomial.C (P.coeff (mOf (vOf ((Equiv.ofBijective vOf hvOf_bij).symm w))) /
          (mult (mOf (vOf ((Equiv.ofBijective vOf hvOf_bij).symm w))) : ℂ)) = _
      rw [hvw, mul_comm, ← MvPolynomial.smul_eq_C_mul]
    rw [hrew]
    have hprod_m : ∀ w : Fin b → VIdx a b,
        (∏ t : Fin b, cStd a b (w t)) = (mOf w).prod (fun r k => cStd a b r ^ k) := by
      intro w
      have h1 : ∀ (S : Finset (Fin b)),
          (∏ t ∈ S, cStd a b (w t)) = (∑ t ∈ S, Finsupp.single (w t) 1).prod (fun r k => cStd a b r ^ k) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert j S hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj,
              Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
              Finsupp.prod_single_index (h := fun x k => cStd a b x ^ k) (pow_zero _), pow_one, ih]
      exact h1 Finset.univ
    simp_rw [hprod_m]
    have hfib : (∑ w : Fin b → VIdx a b,
        (P.coeff (mOf w) / (mult (mOf w) : ℂ)) • (mOf w).prod (fun r k => cStd a b r ^ k)) =
      ∑ μ ∈ Finset.univ.image mOf,
        ∑ w ∈ Finset.univ.filter (fun w : Fin b → VIdx a b => mOf w = μ),
          (P.coeff (mOf w) / (mult (mOf w) : ℂ)) • (mOf w).prod (fun r k => cStd a b r ^ k) :=
      (Finset.sum_fiberwise_of_maps_to (fun w _ => Finset.mem_image_of_mem mOf (Finset.mem_univ w)) _).symm
    rw [hfib]
    have hcollapse : (∑ μ ∈ Finset.univ.image mOf,
        ∑ w ∈ Finset.univ.filter (fun w : Fin b → VIdx a b => mOf w = μ),
          (P.coeff (mOf w) / (mult (mOf w) : ℂ)) • (mOf w).prod (fun r k => cStd a b r ^ k)) =
      ∑ μ ∈ Finset.univ.image mOf, P.coeff μ • μ.prod (fun r k => cStd a b r ^ k) := by
      refine Finset.sum_congr rfl fun μ hμ => ?_
      rcases Finset.mem_image.mp hμ with ⟨w₀, _, rfl⟩
      have hpos : 0 < mult (mOf w₀) :=
        Finset.card_pos.mpr ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hne : (mult (mOf w₀) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
      calc (∑ w ∈ Finset.univ.filter (fun w : Fin b → VIdx a b => mOf w = mOf w₀),
              (P.coeff (mOf w) / (mult (mOf w) : ℂ)) • (mOf w).prod (fun r k => cStd a b r ^ k))
          = ∑ _w ∈ Finset.univ.filter (fun w : Fin b → VIdx a b => mOf w = mOf w₀),
              (P.coeff (mOf w₀) / (mult (mOf w₀) : ℂ)) • (mOf w₀).prod (fun r k => cStd a b r ^ k) :=
            Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        _ = mult (mOf w₀) • ((P.coeff (mOf w₀) / (mult (mOf w₀) : ℂ)) • (mOf w₀).prod (fun r k => cStd a b r ^ k)) := by
            rw [Finset.sum_const]
        _ = ((mult (mOf w₀) : ℂ) * (P.coeff (mOf w₀) / (mult (mOf w₀) : ℂ))) • (mOf w₀).prod (fun r k => cStd a b r ^ k) := by
            rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        _ = P.coeff (mOf w₀) • (mOf w₀).prod (fun r k => cStd a b r ^ k) := by
            rw [mul_div_cancel₀ _ hne]
    rw [hcollapse]
    have hpsi : psiStd a b P = ∑ μ ∈ P.support, P.coeff μ • μ.prod (fun r k => cStd a b r ^ k) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [psiStd, MvPolynomial.aeval_monomial, Algebra.smul_def]
    rw [hpsi]
    have hsub : P.support ⊆ Finset.univ.image mOf := by
      intro μ hμ
      have hdeg : μ.sum (fun _ k => k) = b := by
        have hw := hP (MvPolynomial.mem_support_iff.mp hμ)
        simpa [Finsupp.weight_apply, Finsupp.sum] using hw
      obtain ⟨w, hw⟩ := hex b μ hdeg
      exact Finset.mem_image.mpr ⟨w, Finset.mem_univ _, hw⟩
    symm
    refine Finset.sum_subset hsub fun μ _ hnot => ?_
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul]
  have h0eq : SymGraded b (EIdx a b) (VIdx a b) b 0 0 = (S_hat a b).obj 0 := by
    simp only [S_hat, show (0 : ℤ) ≠ 1 by omega, ↓reduceIte, S_cpx,
      show -(b : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 by omega, and_self, neg_zero, Int.toNat_zero]
  let uHat : ((S_hat a b).obj 0).comp 0 := (eqGradedHom h0eq).toFun 0 uSym
  have huHat0 : ((S_hat a b).d 0).toFun 0 uHat = 0 := by
    have hd : ((S_hat a b).d 0).toFun 0 uHat =
        (eqGradedHom (by simp [S_hat] : RMod b ((b * a : ℕ) : ℤ) = (S_hat a b).obj (0 + 1))).toFun 0
          ((evalSym0Graded a b b).toFun 0 uSym) := by
      change ((eqGradedHom _).comp ((evalSym0Graded a b b).comp (eqGradedHom _))).toFun 0
        ((eqGradedHom h0eq).toFun 0 uSym) = _
      simp only [gradedHom_comp_apply]
      erw [eqGradedHom_comp_apply, eqGradedHom_rfl_apply]
    rw [hd]
    have hev0 : (evalSym0Graded a b b).toFun 0 uSym = 0 := Subtype.ext (heval_eq.trans h0)
    rw [hev0, map_zero]
  have hu0 : uHat = 0 := hinj (huHat0.trans (map_zero _).symm)
  have huSym0 : uSym = 0 := by
    have hback := congrArg ((eqGradedHom h0eq.symm).toFun 0) hu0
    dsimp only [uHat] at hback
    rw [eqGradedHom_comp_apply, eqGradedHom_rfl_apply, map_zero] at hback
    exact hback
  ext μ
  by_cases hdeg : μ.sum (fun _ k => k) = b
  · obtain ⟨w, hw⟩ := hex b μ hdeg
    let f : TIdx (EIdx a b) (VIdx a b) b 0 := ⟨fun t => Sum.inr (w t), by simp [leftPos]⟩
    have hf0 : ((uSym.1 f).1) = 0 := congrArg (fun z => (z.1 f).1) huSym0
    have hv : vOf f = w := by funext t; rfl
    have hmw : mOf w = μ := hw
    have hC0 : MvPolynomial.C (P.coeff μ / (mult μ : ℂ)) = (0 : MvPolynomial (Fin (b + 1)) ℂ) := by
      change MvPolynomial.C (P.coeff (mOf (vOf f)) / (mult (mOf (vOf f)) : ℂ)) = 0 at hf0
      rwa [hv, hmw] at hf0
    have hdiv0 : P.coeff μ / (mult μ : ℂ) = 0 := MvPolynomial.C_injective _ _ (hC0.trans (map_zero _).symm)
    have hpos : 0 < mult μ := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    have hne : (mult μ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
    rw [MvPolynomial.coeff_zero]
    exact (div_eq_zero_iff.mp hdiv0).resolve_right hne
  · rw [MvPolynomial.coeff_zero]
    by_contra hne
    have hw := hP hne
    have hsum : μ.sum (fun _ k => k) = b := by simpa [Finsupp.weight_apply, Finsupp.sum] using hw
    exact hdeg hsum
end BinaryFormComplexes
section LocalQisProofs
private noncomputable def sHatEvalQ (a b : ℕ) :
    GradedHom (cokerGraded ((S_cpx a b b).d (-1))) (RMod b ((b * a : ℕ) : ℤ)) where
  toFun n :=
    Submodule.liftQ (LinearMap.range (((S_cpx a b b).d (-1)).toFun n))
      (((evalSym0Graded a b b).toFun n).comp
        ((eqGradedHom (by simp [S_cpx])).toFun n))
      (by
        rintro y ⟨x, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        by_cases hb : 1 ≤ b
        · have hdm1 := S_cpx_d_eq (a := a) (b := b) (r := b) rfl (p := -1) (by omega)
            (by decide : (-((-1 : ℤ) + 1)).toNat = 0)
            (by simp [S_cpx, show -(b : ℤ) ≤ -1 by omega]) (by simp [S_cpx])
          rw [hdm1]
          simp only [GradedHom.comp, LinearMap.comp_apply]
          rw [eqGradedHom_comp_apply, eqGradedHom_rfl_apply, evalSym0Graded_comp_diffSymGraded]
        · have h0b : b = 0 := by omega
          subst h0b
          rw [S_cpx_d_zero_apply (by omega), map_zero, map_zero])
  comm_mulZ j n q := by
    induction q using Quotient.inductionOn' with | h y =>
    change (evalSym0Graded a b b).toFun (n + 1)
        ((eqGradedHom _).toFun (n + 1) (((S_cpx a b b).obj (-1 + 1)).mulZ j n y)) =
      (RMod b ((b * a : ℕ) : ℤ)).mulZ j n
        ((evalSym0Graded a b b).toFun n ((eqGradedHom _).toFun n y))
    rw [← (evalSym0Graded a b b).comm_mulZ j n, (eqGradedHom _).comm_mulZ j n]
noncomputable def sHatMap (a b : ℕ) : CpxHom (extCpx (S_cpx a b b)) (S_hat a b) where
  f p :=
    if h1 : p = 1 then
      (eqGradedHom (by simp [S_hat, h1])).comp ((sHatEvalQ a b).comp (eqGradedHom (by simp [extCpx, h1])))
    else eqGradedHom (by simp [extCpx, S_hat, h1])
  comm p n x := by
    by_cases h0 : p = 0
    · subst h0
      simp only [extCpx, S_hat, ↓reduceDIte, show (0 : ℤ) ≠ 1 by omega, show (0 : ℤ) + 1 = 1 by omega]
      rfl
    · by_cases h1 : p = 1
      · subst h1
        have hL : ∀ y, ((S_hat a b).d 1).toFun n y = 0 := fun y => by
          unfold S_hat; dsimp only; rw [dif_neg (by omega), dif_pos rfl]; rfl
        have hR : ((extCpx (S_cpx a b b)).d 1).toFun n x = 0 := by
          unfold extCpx; dsimp only; rw [dif_neg (by omega), dif_pos rfl]; rfl
        rw [hL, hR, map_zero]
      · have hp1_1 : p + 1 ≠ 1 := by omega
        have h1eq : (extCpx (S_cpx a b b)).obj p = (S_hat a b).obj p := by simp [extCpx, S_hat, h1]
        have h2eq : (extCpx (S_cpx a b b)).obj (p + 1) = (S_hat a b).obj (p + 1) := by simp [extCpx, S_hat, hp1_1]
        have hS1 : (S_hat a b).obj p = (S_cpx a b b).obj p := by simp [S_hat, h1]
        have hS2 : (S_cpx a b b).obj (p + 1) = (S_hat a b).obj (p + 1) := by simp [S_hat, hp1_1]
        have hE1 : (extCpx (S_cpx a b b)).obj p = (S_cpx a b b).obj p := by simp [extCpx, h1]
        have hE2 : (S_cpx a b b).obj (p + 1) = (extCpx (S_cpx a b b)).obj (p + 1) := by simp [extCpx, hp1_1]
        have hdS : (S_hat a b).d p = (eqGradedHom hS2).comp (((S_cpx a b b).d p).comp (eqGradedHom hS1)) := by
          unfold S_hat; dsimp only; rw [dif_neg h0, dif_neg h1]
        have hdE : (extCpx (S_cpx a b b)).d p = (eqGradedHom hE2).comp (((S_cpx a b b).d p).comp (eqGradedHom hE1)) := by
          unfold extCpx; dsimp only; rw [dif_neg h0, dif_neg h1]
        have hf1 : (if h1' : p = 1 then
            (eqGradedHom (by simp [S_hat, h1'])).comp ((sHatEvalQ a b).comp (eqGradedHom (by simp [extCpx, h1'])))
          else eqGradedHom (by simp [extCpx, S_hat, h1'])) = eqGradedHom h1eq := dif_neg h1
        have hf2 : (if h2' : p + 1 = 1 then
            (eqGradedHom (by simp [S_hat, h2'])).comp ((sHatEvalQ a b).comp (eqGradedHom (by simp [extCpx, h2'])))
          else eqGradedHom (by simp [extCpx, S_hat, h2'])) = eqGradedHom h2eq := dif_neg hp1_1
        rw [hf1, hf2, hdS, hdE]
        simp only [GradedHom.comp, LinearMap.comp_apply]
        rw [eqGradedHom_comp_apply, eqGradedHom_comp_apply]
theorem isLocalQis_sHatMap {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    IsLocalQis (sHatMap a b) := by
  intro k
  let φA : Matrix (VIdx a b) (EIdx a b) (AffRing b) := fun v e => dehomRing b k (Wmat a b e v)
  let θA : VIdx a b → AffRing b := fun v => dehomRing b k (cStd a b v)
  have hAff_exact : Function.Surjective (evalSym0 (AffRing b) (E := EIdx a b) θA b) ∧
      ∀ u : SymMod (AffRing b) (EIdx a b) (VIdx a b) b 0,
        evalSym0 (AffRing b) θA b u = 0 →
        ∃ w : SymMod (AffRing b) (EIdx a b) (VIdx a b) b 1, diffSym (AffRing b) φA b 0 w = u := by
    have hq0 := qis_of_localized_maximal
      (dC₀ := diffSym (AffRing b) φA b 0) (dC₁ := evalSym0 (AffRing b) θA b)
      (dD₀ := (0 : PUnit →ₗ[AffRing b] PUnit)) (dD₁ := (0 : PUnit →ₗ[AffRing b] PUnit))
      (φ₁ := (0 : SymMod (AffRing b) (EIdx a b) (VIdx a b) b 0 →ₗ[AffRing b] PUnit))
      (fun 𝔪 _ => by
        let L := Localization.AtPrime 𝔪
        let S := SplitModelData.ofLocalSplitting (buildLocalSplitting ha hb k 𝔪)
        let φL : Matrix (VIdx a b) (EIdx a b) L := fun v e => algebraMap (AffRing b) L (φA v e)
        let θL : VIdx a b → L := fun v => algebraMap (AffRing b) L (θA v)
        have hφL : (fun r m => MvPolynomial.aeval (R := ℂ)
            (fun j => algebraMap (AffRing b) L (k.insertNth (α := fun _ => AffRing b) (1 : AffRing b)
              (fun i : Fin b => MvPolynomial.X i) j)) (Wmat a b m r)) = φL := by
          ext v e; exact (algebraMap_dehomRing b k 𝔪 (Wmat a b e v)).symm
        have hθL : ∀ v, S.pV () v = θL v := fun v => by
          change (buildLocalSplitting ha hb k 𝔪).p0 (Pi.single v 1) = algebraMap (AffRing b) L (dehomRing b k (cStd a b v))
          rw [(buildLocalSplitting ha hb k 𝔪).hp0_eq, (buildLocalSplitting ha hb k 𝔪).hθ_def,
              Finset.sum_eq_single v]
          · simp only [Pi.single_eq_same, mul_one]
            exact (algebraMap_dehomRing b k 𝔪 (cStd a b v)).symm
          · intro r _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ v) h
        have hkerL := (evalSym0_surj_and_ker L S θL hθL b).2
        rw [hφL] at hkerL
        constructor
        · intro y _; exact ⟨0, 0, map_zero _, Subsingleton.elim _ _⟩
        · intro x _ hdx _
          have hx0 : evalSym0 L θL b (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) b 0 x) = 0 := by
            have hevL : ∀ z : LocalizedModule 𝔪.primeCompl (SymMod (AffRing b) (EIdx a b) (VIdx a b) b 0),
                localizedPiEquiv 𝔪.primeCompl Unit
                  (LocalizedModule.map 𝔪.primeCompl
                    ({ toFun := fun u _ => evalSym0 (AffRing b) θA b u
                       map_add' := fun _ _ => funext fun _ => map_add _ _ _
                       map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ } :
                      SymMod (AffRing b) (EIdx a b) (VIdx a b) b 0 →ₗ[AffRing b] (Unit → AffRing b)) z) () =
                evalSym0 L θL b (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) b 0 z) := by
              intro z; induction z using LocalizedModule.induction_on with | h u s =>
              rw [LocalizedModule.map_mk]
              have hmk : ∀ a' : AffRing b, Localization.mk a' s = Localization.mk (1 : AffRing b) s * algebraMap (AffRing b) L a' :=
                fun a' => by rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
              change Localization.mk (evalSym0 (AffRing b) θA b u) s = _
              rw [hmk, evalSym0_apply_val, evalSym0_apply_val, map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [map_mul, map_prod, localizedSymEquiv_mk, hmk (u.1 f), mul_left_comm]
              congr 1
              exact Finset.prod_congr rfl fun t _ => by cases f.1 t <;> simp [θL]
            have h0' : LocalizedModule.map 𝔪.primeCompl
                ({ toFun := fun u _ => evalSym0 (AffRing b) θA b u
                   map_add' := fun _ _ => funext fun _ => map_add _ _ _
                   map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ } :
                  SymMod (AffRing b) (EIdx a b) (VIdx a b) b 0 →ₗ[AffRing b] (Unit → AffRing b)) x = 0 := by
              induction x using LocalizedModule.induction_on with | h u s =>
              rw [LocalizedModule.map_mk] at hdx ⊢
              rw [← LocalizedModule.zero_mk (1 : 𝔪.primeCompl), LocalizedModule.mk_eq] at hdx ⊢
              rcases hdx with ⟨t, ht⟩
              exact ⟨t, funext fun _ => by simpa [Submonoid.smul_def] using ht⟩
            rw [← hevL x, h0', map_zero]; rfl
          obtain ⟨wL, hwL⟩ := hkerL _ hx0
          refine ⟨(localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) b 1).symm wL, ?_⟩
          apply (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) b 0).injective
          rw [localizedSymEquiv_diffSym, LinearEquiv.apply_symm_apply, hwL])
    have hq1 := qis_of_localized_maximal
      (dC₀ := (0 : PUnit →ₗ[AffRing b] PUnit)) (dC₁ := (0 : PUnit →ₗ[AffRing b] PUnit))
      (dD₀ := evalSym0 (AffRing b) (E := EIdx a b) θA b) (dD₁ := (0 : AffRing b →ₗ[AffRing b] PUnit))
      (φ₁ := (0 : PUnit →ₗ[AffRing b] AffRing b))
      (fun 𝔪 _ => by
        let L := Localization.AtPrime 𝔪
        let S := SplitModelData.ofLocalSplitting (buildLocalSplitting ha hb k 𝔪)
        let θL : VIdx a b → L := fun v => algebraMap (AffRing b) L (θA v)
        have hθL : ∀ v, S.pV () v = θL v := fun v => by
          change (buildLocalSplitting ha hb k 𝔪).p0 (Pi.single v 1) = algebraMap (AffRing b) L (dehomRing b k (cStd a b v))
          rw [(buildLocalSplitting ha hb k 𝔪).hp0_eq, (buildLocalSplitting ha hb k 𝔪).hθ_def,
              Finset.sum_eq_single v]
          · simp only [Pi.single_eq_same, mul_one]
            exact (algebraMap_dehomRing b k 𝔪 (cStd a b v)).symm
          · intro r _ hne; simp [Pi.single_eq_of_ne hne]
          · intro h; exact absurd (Finset.mem_univ v) h
        have hsurjL := (evalSym0_surj_and_ker L S θL hθL b).1
        constructor
        · intro y _
          induction y using LocalizedModule.induction_on with | h c s =>
          obtain ⟨uL, huL⟩ := hsurjL (Localization.mk c s)
          refine ⟨0, (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) b 0).symm uL, map_zero _, ?_⟩
          rw [map_zero, zero_add]
          set z := (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) b 0).symm uL
          have hz : localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) b 0 z = uL :=
            LinearEquiv.apply_symm_apply _ uL
          clear_value z
          induction z using LocalizedModule.induction_on with | h u t =>
          rw [LocalizedModule.map_mk]
          have hmk : ∀ a' : AffRing b, ∀ r' : 𝔪.primeCompl,
              Localization.mk a' r' = Localization.mk (1 : AffRing b) r' * algebraMap (AffRing b) L a' :=
            fun a' r' => by rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, one_mul, mul_one]
          have hval : Localization.mk (evalSym0 (AffRing b) θA b u) t = Localization.mk c s := by
            rw [← huL, ← hz, hmk, evalSym0_apply_val, evalSym0_apply_val, map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [map_mul, map_prod, localizedSymEquiv_mk, hmk (u.1 f) t, mul_left_comm]
            congr 1
            exact Finset.prod_congr rfl fun j _ => by cases f.1 j <;> simp [θL]
          rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists] at hval
          rcases hval with ⟨r, hr⟩
          rw [LocalizedModule.mk_eq]
          refine ⟨r, ?_⟩
          simpa [Submonoid.smul_def, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hr
        · intro _ _ _ _; exact ⟨0, Subsingleton.elim _ _⟩)
    exact ⟨fun y => by obtain ⟨_, w, _, hw⟩ := hq1.1 y rfl; exact ⟨w, by simpa using hw⟩,
           fun u hu => hq0.2 u 0 hu rfl⟩
  intro p
  by_cases hp_le : p ≤ -2
  · have hp1 : p ≠ 1 := by omega
    have hpp1_1 : p + 1 ≠ 1 := by omega
    have hpp2_1 : p + 1 + 1 ≠ 1 := by omega
    have h0 : (extCpx (S_cpx a b b)).obj p = (S_hat a b).obj p := by simp [extCpx, S_hat, hp1]
    have h1 : (extCpx (S_cpx a b b)).obj (p + 1) = (S_hat a b).obj (p + 1) := by simp [extCpx, S_hat, hpp1_1]
    have h2 : (extCpx (S_cpx a b b)).obj (p + 1 + 1) = (S_hat a b).obj (p + 1 + 1) := by simp [extCpx, S_hat, hpp2_1]
    refine isQisTrip_of_equiv
      (dC'₀ := locMap ((S_hat a b).d p) {k}) (dC'₁ := locMap ((S_hat a b).d (p + 1)) {k})
      (dD'₀ := locMap ((S_hat a b).d p) {k}) (dD'₁ := locMap ((S_hat a b).d (p + 1)) {k})
      (f'₁ := LinearMap.id)
      (eqLocEquiv h0 k) (eqLocEquiv h1 k) (eqLocEquiv h2 k)
      (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _)
      (fun v => by
        change locMap (eqGradedHom h1) {k} (locMap ((extCpx (S_cpx a b b)).d p) {k} v) = _
        have h := (locMap_comm_cpxHom (sHatMap a b) {k} p v).symm
        simpa [sHatMap, eqLocEquiv_apply, hp1, hpp1_1] using h)
      (fun x => by
        change locMap (eqGradedHom h2) {k} (locMap ((extCpx (S_cpx a b b)).d (p + 1)) {k} x) = _
        have h := (locMap_comm_cpxHom (sHatMap a b) {k} (p + 1) x).symm
        simpa [sHatMap, eqLocEquiv_apply, hpp1_1, hpp2_1] using h)
      (fun _ => rfl) (fun _ => rfl)
      (fun x => by
        change locMap ((sHatMap a b).f (p + 1)) {k} x = locMap (eqGradedHom h1) {k} x
        simp only [sHatMap, hpp1_1, ↓reduceDIte])
      ⟨fun y hy => ⟨y, 0, hy, by simp⟩, fun x w _ hxw => ⟨w, by simpa using hxw.symm⟩⟩
  · by_cases hp_m1 : p = -1
    · subst hp_m1
      have h0eq : (S_hat a b).obj (-1 + 1) = SymGraded b (EIdx a b) (VIdx a b) b 0 0 := by
        simp [S_hat, S_cpx]
      have h1eq : (S_hat a b).obj (-1 + 1 + 1) = RMod b ((b * a : ℕ) : ℤ) := by simp [S_hat]
      have hm1eq : (S_hat a b).obj (-1) = SymGraded b (EIdx a b) (VIdx a b) b 1 (-1) := by
        simp [S_hat, S_cpx, show -(b : ℤ) ≤ -1 by omega]
      constructor
      · intro y hy
        have hev0 : evalSym0 (AffRing b) θA b (dehomSymEquiv b k (EIdx a b) (VIdx a b) b 0 0
            (locMap (eqGradedHom h0eq) {k} y)) = 0 := by
          rw [← dehomEquiv_evalSym0Graded]
          have hd0 : (S_hat a b).d (-1 + 1) =
              (eqGradedHom h1eq.symm).comp ((evalSym0Graded a b b).comp (eqGradedHom h0eq)) := by
            simp only [S_hat, show (-1 : ℤ) + 1 = 0 by omega, ↓reduceDIte]
          have h1 : locMap (evalSym0Graded a b b) {k} (locMap (eqGradedHom h0eq) {k} y) =
              locMap (eqGradedHom h1eq) {k} (locMap ((S_hat a b).d (-1 + 1)) {k} y) := by
            rw [hd0, locMap_conj_eqGradedHom h0eq h1eq.symm]
          rw [h1, hy, map_zero, map_zero]
        obtain ⟨wA, hwA⟩ := hAff_exact.2 _ hev0
        let w : Loc0 ((S_hat a b).obj (-1)) {k} :=
          locMap (eqGradedHom hm1eq.symm) {k} ((dehomSymEquiv b k (EIdx a b) (VIdx a b) b 1 (-1)).symm wA)
        refine ⟨0, w, map_zero _, ?_⟩
        rw [map_zero, zero_add]
        apply (eqLocEquiv h0eq k).injective
        apply (dehomSymEquiv b k (EIdx a b) (VIdx a b) b 0 0).injective
        have hdm1 : (S_hat a b).d (-1) =
            (eqGradedHom h0eq.symm).comp ((diffSymGraded a b b 0).comp (eqGradedHom hm1eq)) := by
          have hs1 : (S_hat a b).d (-1) =
              (eqGradedHom (by simp [S_hat] : (S_cpx a b b).obj (-1 + 1) = (S_hat a b).obj (-1 + 1))).comp
                (((S_cpx a b b).d (-1)).comp
                  (eqGradedHom (by simp [S_hat] : (S_hat a b).obj (-1) = (S_cpx a b b).obj (-1)))) := by
            simp only [S_hat, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceDIte]
          have hsc := S_cpx_d_eq (a := a) (b := b) (r := b) (r' := b) (i := 0) rfl (p := -1) (by omega)
            (by decide : (-((-1 : ℤ) + 1)).toNat = 0)
            (by simp [S_cpx, show -(b : ℤ) ≤ -1 by omega]) (by simp [S_cpx])
          apply GradedHom.ext'; intro n x
          rw [hs1, hsc]
          simp only [GradedHom.comp, LinearMap.comp_apply]
          rw [eqGradedHom_comp_apply, eqGradedHom_comp_apply]
        change dehomSymEquiv b k (EIdx a b) (VIdx a b) b 0 0
          (locMap (eqGradedHom h0eq) {k} (locMap ((S_hat a b).d (-1)) {k} w)) =
          dehomSymEquiv b k (EIdx a b) (VIdx a b) b 0 0 (locMap (eqGradedHom h0eq) {k} y)
        rw [hdm1, locMap_conj_eqGradedHom hm1eq h0eq.symm]
        dsimp only [w]
        rw [locMap_eqGradedHom_comp]
        have hdiff := dehomSymEquiv_diffSymGraded a b b 0 k
          ((dehomSymEquiv b k (EIdx a b) (VIdx a b) b 1 (-1)).symm wA)
        simpa [φA, hwA] using hdiff
      · intro x _ hdx _
        have h0C : (extCpx (S_cpx a b b)).obj (-1 + 1) = (S_cpx a b b).obj (-1 + 1) := by simp [extCpx]
        have h1C : (extCpx (S_cpx a b b)).obj (-1 + 1 + 1) = cokerGraded ((S_cpx a b b).d (-1)) := by simp [extCpx]
        have hd0C : (extCpx (S_cpx a b b)).d (-1 + 1) =
            (eqGradedHom h1C.symm).comp ((cokerProj ((S_cpx a b b).d (-1))).comp (eqGradedHom h0C)) := by
          simp only [extCpx, show (-1 : ℤ) + 1 = 0 by omega, ↓reduceDIte]
        have hker := ker_locMap_cokerProj ((S_cpx a b b).d (-1)) k (locMap (eqGradedHom h0C) {k} x) (by
          have h1 : locMap (cokerProj ((S_cpx a b b).d (-1))) {k} (locMap (eqGradedHom h0C) {k} x) =
              locMap (eqGradedHom h1C) {k} (locMap ((extCpx (S_cpx a b b)).d (-1 + 1)) {k} x) := by
            rw [hd0C, locMap_conj_eqGradedHom h0C h1C.symm]
          rw [h1, hdx, map_zero])
        obtain ⟨v, hv⟩ := hker
        refine ⟨locMap (eqGradedHom (by simp [extCpx] : (S_cpx a b b).obj (-1) = (extCpx (S_cpx a b b)).obj (-1))) {k} v, ?_⟩
        apply (eqLocEquiv h0C k).injective
        have hdm1C : (extCpx (S_cpx a b b)).d (-1) =
            (eqGradedHom h0C.symm).comp (((S_cpx a b b).d (-1)).comp (eqGradedHom (by simp [extCpx]))) := by
          simp only [extCpx, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceDIte]
        change locMap (eqGradedHom h0C) {k} (locMap ((extCpx (S_cpx a b b)).d (-1)) {k} _) =
          locMap (eqGradedHom h0C) {k} x
        rw [hdm1C, locMap_conj_eqGradedHom _ h0C.symm, locMap_eqGradedHom_comp, hv]
    · by_cases hp_0 : p = 0
      · subst hp_0
        have h0eq : (S_hat a b).obj 0 = SymGraded b (EIdx a b) (VIdx a b) b 0 0 := by simp [S_hat, S_cpx]
        have h1eq : (S_hat a b).obj (0 + 1) = RMod b ((b * a : ℕ) : ℤ) := by simp [S_hat]
        have hd0 : (S_hat a b).d 0 =
            (eqGradedHom h1eq.symm).comp ((evalSym0Graded a b b).comp (eqGradedHom h0eq)) := by
          simp only [S_hat, ↓reduceDIte]
        have h0C : (extCpx (S_cpx a b b)).obj 0 = (S_cpx a b b).obj (-1 + 1) := by simp [extCpx]
        have h1C : (extCpx (S_cpx a b b)).obj (0 + 1) = cokerGraded ((S_cpx a b b).d (-1)) := by simp [extCpx]
        have hd0C : (extCpx (S_cpx a b b)).d 0 =
            (eqGradedHom h1C.symm).comp ((cokerProj ((S_cpx a b b).d (-1))).comp (eqGradedHom h0C)) := by
          simp only [extCpx, ↓reduceDIte]
        constructor
        · intro y _
          obtain ⟨wA, hwA⟩ := hAff_exact.1 (dehomEquiv b k ((b * a : ℕ) : ℤ) (locMap (eqGradedHom h1eq) {k} y))
          let w : Loc0 ((S_hat a b).obj 0) {k} :=
            locMap (eqGradedHom h0eq.symm) {k} ((dehomSymEquiv b k (EIdx a b) (VIdx a b) b 0 0).symm wA)
          refine ⟨0, w, map_zero _, ?_⟩
          rw [map_zero (locMap ((sHatMap a b).f (0 + 1)) {k}), zero_add (locMap ((S_hat a b).d 0) {k} w)]
          apply (eqLocEquiv h1eq k).injective
          apply (dehomEquiv b k ((b * a : ℕ) : ℤ)).injective
          change dehomEquiv b k ((b * a : ℕ) : ℤ) (locMap (eqGradedHom h1eq) {k} (locMap ((S_hat a b).d 0) {k} w)) =
            dehomEquiv b k ((b * a : ℕ) : ℤ) (locMap (eqGradedHom h1eq) {k} y)
          rw [hd0, locMap_conj_eqGradedHom h0eq h1eq.symm]
          dsimp only [w]
          rw [locMap_eqGradedHom_comp, dehomEquiv_evalSym0Graded, LinearEquiv.apply_symm_apply, hwA]
        · intro x _ _ _
          obtain ⟨v, hv⟩ := locMap_cokerProj_surj ((S_cpx a b b).d (-1)) k (locMap (eqGradedHom h1C) {k} x)
          refine ⟨locMap (eqGradedHom h0C.symm) {k} v, ?_⟩
          apply (eqLocEquiv h1C k).injective
          change locMap (eqGradedHom h1C) {k} (locMap ((extCpx (S_cpx a b b)).d 0) {k} _) =
            locMap (eqGradedHom h1C) {k} x
          rw [hd0C, locMap_conj_eqGradedHom h0C h1C.symm, locMap_eqGradedHom_comp, hv]
      · have hS1 : Subsingleton (Loc0 ((extCpx (S_cpx a b b)).obj (p + 1)) {k}) :=
          subsingleton_loc0_of_comp _ {k} fun n => by
            change Subsingleton ((if p + 1 = 1 then _ else (S_cpx a b b).obj (p + 1)).comp n)
            rw [if_neg (by omega)]; exact S_cpx_pos_subsingleton a b b (p + 1) (by omega) n
        have hS2 : Subsingleton (Loc0 ((S_hat a b).obj (p + 1)) {k}) :=
          subsingleton_loc0_of_comp _ {k} fun n => by
            change Subsingleton ((if p + 1 = 1 then _ else (S_cpx a b b).obj (p + 1)).comp n)
            rw [if_neg (by omega)]; exact S_cpx_pos_subsingleton a b b (p + 1) (by omega) n
        exact isQisTrip_of_subsingleton _ _ _ _ _
noncomputable def prop36Map (a b : ℕ) (hb : 2 ≤ b) :
    CpxHom (S_cpx a b b) (shiftCpx (S_cpx a b (b - 1)) (a : ℤ)) where
  f p :=
    if h : -((b - 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 then
      (eqGradedHom (by
        simp only [shiftCpx, S_cpx, h, and_self, ↓reduceIte]
        exact congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr rfl (by omega)))).comp
        ((contractSymGraded a b (b - 1) (-p).toNat).comp
          (eqGradedHom (by
            simp only [S_cpx, show -(b : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte]
            exact SymGraded_congr₃ (by omega) rfl (by omega))))
    else GradedHom.zero _ _
  comm p n x := by
    by_cases h1 : -((b - 1 : ℕ) : ℤ) ≤ p ∧ p < 0
    · have h1le : -((b - 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 := ⟨h1.1, le_of_lt h1.2⟩
      have h2le : -((b - 1 : ℕ) : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 := ⟨by omega, by omega⟩
      have hb1 : -(b : ℤ) ≤ p ∧ p < 0 := ⟨by omega, h1.2⟩
      change ((shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).d p).toFun n
          ((if h : -((b - 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 then _ else GradedHom.zero _ _).toFun n x) =
        (if h : -((b - 1 : ℕ) : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then _ else GradedHom.zero _ _).toFun n
          (((S_cpx a b b).d p).toFun n x)
      rw [dif_pos h1le, dif_pos h2le]
      have htr : ∀ {M₁ M₂ : GradedMod b} (h : M₁ = M₂) (y : M₁.comp (n + a)),
          (eqGradedHom h).toFun (n + a) y = (eqGradedHom (congrArg (fun X => shiftGraded X (a : ℤ)) h)).toFun n y := by
        intro _ _ h y; subst h; rfl
      set i₀ : ℕ := (-(p + 1)).toNat
      have hi1 : (-p).toNat = i₀ + 1 := by omega
      have hbr : b = (b - 1) + 1 := by omega
      have hdD : (shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).d p =
          (eqGradedHom (by simp only [shiftCpx, S_cpx, h2le]; exact congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr rfl (by omega)))).comp
            ((shiftHom (diffSymGraded a b (b - 1) i₀) (a : ℤ)).comp
              (eqGradedHom (by simp only [shiftCpx, S_cpx, h1le]; exact congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr hi1 (by omega))))) := by
        change shiftHom ((S_cpx a b (b - 1)).d p) (a : ℤ) = _
        have hs := S_cpx_d_eq (a := a) (b := b) (r := b - 1) (r' := b - 1) (i := i₀) rfl h1 rfl
          (by simp only [S_cpx, h1le]; exact SymGraded_congr hi1 (by omega))
          (by simp only [S_cpx, h2le]; exact SymGraded_congr rfl (by omega))
        rw [hs, shiftHom_conj_eqGradedHom]; rfl
      have hdC := S_cpx_d_eq (a := a) (b := b) (r := b) (r' := (b - 1) + 1) (i := i₀) hbr hb1 rfl
        (by simp only [S_cpx, show -(b : ℤ) ≤ p ∧ p ≤ 0 by omega]; exact SymGraded_congr₃ hbr hi1 (by omega))
        (by simp only [S_cpx, show -(b : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 by omega]; exact SymGraded_congr₃ hbr rfl (by omega))
      rw [hdD, hdC]
      simp only [GradedHom.comp, LinearMap.comp_apply]
      rw [eqGradedHom_comp_apply, eqGradedHom_comp_apply]
      have hL : ∀ (i₁ : ℕ) (hi : i₁ = i₀ + 1)
          (u : (SymGraded b (EIdx a b) (VIdx a b) ((b - 1) + 1) i₁ (-(i₁ : ℤ))).comp n),
          ((shiftHom (diffSymGraded a b (b - 1) i₀) (a : ℤ)).toFun n
            ((eqGradedHom (congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr hi (by omega)))).toFun n
              ((contractSymGraded a b (b - 1) i₁).toFun n u))) =
          ((contractSymGraded a b (b - 1) i₀).toFun n
            ((diffSymGraded a b ((b - 1) + 1) i₀).toFun n
              ((eqGradedHom (SymGraded_congr hi (by omega))).toFun n u))) := by
        intro i₁ hi u; subst hi
        apply Subtype.ext; funext g; apply Subtype.ext
        exact congrFun (congrArg Subtype.val
          (contractSym_comm_diff (MvPolynomial (Fin (b + 1)) ℂ)
            (fun v e => Wmat a b e v) (cStd a b)
            (fun e => by simpa [mul_comm] using Wmat_mul_cStd a b e) (b - 1) i₀ (symGradedToSymMod u)).symm) g
      have hX : (S_cpx a b b).obj p = SymGraded b (EIdx a b) (VIdx a b) ((b - 1) + 1) (-p).toNat (-((-p).toNat : ℤ)) := by
        simp only [S_cpx, show -(b : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte]
        exact SymGraded_congr₃ hbr rfl (by omega)
      have hres := hL (-p).toNat hi1 ((eqGradedHom hX).toFun n x)
      rw [eqGradedHom_comp_apply] at hres
      have hD_obj : shiftGraded (SymGraded b (EIdx a b) (VIdx a b) (b - 1) i₀ (-(i₀ : ℤ))) (a : ℤ) =
          (shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).obj (p + 1) := by
        simp only [shiftCpx, S_cpx, h2le, and_self, ↓reduceIte]
        exact congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr rfl (by omega))
      exact congrArg ((eqGradedHom hD_obj).toFun n) hres
    · by_cases hnegb : p = -(b : ℤ)
      · subst hnegb
        have h1f : ¬ (-((b - 1 : ℕ) : ℤ) ≤ -(b : ℤ) ∧ -(b : ℤ) ≤ 0) := by omega
        have h2t : -((b - 1 : ℕ) : ℤ) ≤ -(b : ℤ) + 1 ∧ -(b : ℤ) + 1 ≤ 0 := by omega
        have hbt : -(b : ℤ) ≤ -(b : ℤ) ∧ -(b : ℤ) < 0 := by omega
        change ((shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).d (-(b : ℤ))).toFun n
            ((if h : -((b - 1 : ℕ) : ℤ) ≤ -(b : ℤ) ∧ -(b : ℤ) ≤ 0 then _ else GradedHom.zero _ _).toFun n x) =
          (if h : -((b - 1 : ℕ) : ℤ) ≤ -(b : ℤ) + 1 ∧ -(b : ℤ) + 1 ≤ 0 then _ else GradedHom.zero _ _).toFun n
            (((S_cpx a b b).d (-(b : ℤ))).toFun n x)
        rw [dif_neg h1f, dif_pos h2t]
        have hL0 : ((shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).d (-(b : ℤ))).toFun n ((GradedHom.zero _ _).toFun n x) = 0 :=
          map_zero _
        rw [hL0]; symm
        have hbr : b = (b - 1) + 1 := by omega
        have hi0 : (-(-(b : ℤ) + 1)).toNat = b - 1 := by omega
        have hi1 : (-(-(b : ℤ))).toNat = (b - 1) + 1 := by omega
        have hdC := S_cpx_d_eq (a := a) (b := b) (r := b) (r' := (b - 1) + 1) (i := b - 1) hbr hbt hi0
          (by simp only [S_cpx, show -(b : ℤ) ≤ -(b : ℤ) ∧ -(b : ℤ) ≤ 0 by omega]; exact SymGraded_congr₃ hbr hi1 (by omega))
          (by simp only [S_cpx, show -(b : ℤ) ≤ -(b : ℤ) + 1 ∧ -(b : ℤ) + 1 ≤ 0 by omega]; exact SymGraded_congr₃ hbr hi0 (by omega))
        rw [hdC]
        simp only [GradedHom.comp, LinearMap.comp_apply]
        rw [eqGradedHom_comp_apply]
        have htop : ∀ (i₁ : ℕ) (hi : i₁ = b - 1)
            (u : (SymGraded b (EIdx a b) (VIdx a b) ((b - 1) + 1) (b - 1 + 1) (-((b - 1 + 1 : ℕ) : ℤ))).comp n),
            (contractSymGraded a b (b - 1) i₁).toFun n
              ((eqGradedHom (SymGraded_congr hi.symm (by omega))).toFun n
                ((diffSymGraded a b ((b - 1) + 1) (b - 1)).toFun n u)) = 0 := by
          intro i₁ hi u; subst hi
          apply Subtype.ext; funext g; apply Subtype.ext
          change (contractSym (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) (b - 1) (b - 1)
            (diffSym (MvPolynomial (Fin (b + 1)) ℂ) (fun v e => Wmat a b e v) ((b - 1) + 1) (b - 1)
              (symGradedToSymMod u))).1 g = 0
          rw [contractSym_comm_diff (MvPolynomial (Fin (b + 1)) ℂ)
            (fun v e => Wmat a b e v) (cStd a b)
            (fun e => by simpa [mul_comm] using Wmat_mul_cStd a b e) (b - 1) (b - 1) (symGradedToSymMod u)]
          have h0 : contractSym (MvPolynomial (Fin (b + 1)) ℂ) (cStd a b) (b - 1) ((b - 1) + 1)
              (symGradedToSymMod u) = 0 := by
            apply Subtype.ext; funext f
            have hle : (leftPos f.1).card ≤ Fintype.card (Fin (b - 1)) := Finset.card_le_univ _
            rw [Fintype.card_fin, f.2] at hle; omega
          rw [h0, map_zero]; rfl
        rw [htop (-(-(b : ℤ) + 1)).toNat hi0, map_zero]
      · by_cases hp0 : p = 0
        · subst hp0
          have hL : ∀ y, ((shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).d 0).toFun n y = 0 := fun y =>
            S_cpx_d_zero_apply (by omega) (n + a) y
          have hR : ((S_cpx a b b).d 0).toFun n x = 0 := S_cpx_d_zero_apply (by omega) n x
          rw [hL, hR, map_zero]
        · have h1f : ¬ (-((b - 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0) := by omega
          have h2f : ¬ (-((b - 1 : ℕ) : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0) := by omega
          change ((shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).d p).toFun n
              ((if h : -((b - 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 then _ else GradedHom.zero _ _).toFun n x) =
            (if h : -((b - 1 : ℕ) : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then _ else GradedHom.zero _ _).toFun n
              (((S_cpx a b b).d p).toFun n x)
          rw [dif_neg h1f, dif_neg h2f]
          exact map_zero _
private lemma prop36_local_split_qis {L : Type*} [CommRing L] [Algebra ℂ L]
    {E V : Type} [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    {φL : Matrix V E L} {m i' : ℕ} (hi_le : i' + 1 ≤ m)
    (S : SplitModelData L E V (Fin m) Unit φL) (θL : V → L)
    (hθL : ∀ v, S.pV () v = θL v) :
    IsQisTrip
      (diffSym L φL (m + 1) (i' + 1))
      (diffSym L φL (m + 1) i')
      (diffSym L φL m (i' + 1))
      (diffSym L φL m i')
      (contractSym L θL m (i' + 1)) := by
  have hθi : ∀ u : Unit, ∑ v : V, θL v * S.iV v u = (1 : L) := fun _ => by
    have := congrFun (congrFun S.hpiV ()) ()
    simpa [Matrix.mul_apply, hθL] using this
  exact isQisTrip_of_homotopyRetract
    (mapSym L S.pE S.pV (m + 1) (i' + 1))
    (mapSym L S.pE S.pV (m + 1) i')
    (mapSym L S.iE S.iV (m + 1) (i' + 1 + 1))
    (mapSym L S.iE S.iV (m + 1) (i' + 1))
    (mapSym L S.iE S.iV (m + 1) i')
    (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (m + 1) (i' + 1))
    (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H (m + 1) i')
    (mapSym L S.pE S.pV m (i' + 1 + 1))
    (mapSym L S.pE S.pV m (i' + 1))
    (mapSym L S.pE S.pV m i')
    (mapSym L S.iE S.iV m (i' + 1 + 1))
    (mapSym L S.iE S.iV m (i' + 1))
    (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H m (i' + 1))
    (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H m i')
    (fun v' => by rw [S.mapI_comm_diff]; simp)
    (fun x' => by rw [S.mapI_comm_diff]; simp)
    (fun x => S.mapP_comm_diff (m + 1) i' x)
    (fun x => S.homotopy_eq (m + 1) (i' + 1) x)
    (fun w' => by rw [S.mapI_comm_diff]; simp)
    (fun w => S.mapP_comm_diff m (i' + 1) w)
    (fun y => S.mapP_comm_diff m i' y)
    (fun y => S.homotopy_eq m (i' + 1) y)
    (fun x' => contractSym_natural L S.iE S.iV (fun _ => (1 : L)) θL (fun _ => by simpa using hθi ()) m (i' + 1) x')
    (fun x => (contractSym_natural L S.pE S.pV θL (fun _ => (1 : L)) (fun v => by simpa [Fintype.sum_unique] using hθL v) m (i' + 1) x).symm)
    (isQisTrip_of_bijective_zero _ (contractSym_split_bijective L m m (i' + 1) (by omega)))
private lemma prop36_aff_qis {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (k : Fin (b + 1)) (i' : ℕ)
    (hi_le : i' + 1 ≤ b - 1) :
    IsQisTrip
      (diffSym (AffRing b) (fun v e => dehomRing b k (Wmat a b e v)) ((b - 1) + 1) (i' + 1))
      (diffSym (AffRing b) (fun v e => dehomRing b k (Wmat a b e v)) ((b - 1) + 1) i')
      (diffSym (AffRing b) (fun v e => dehomRing b k (Wmat a b e v)) (b - 1) (i' + 1))
      (diffSym (AffRing b) (fun v e => dehomRing b k (Wmat a b e v)) (b - 1) i')
      (contractSym (AffRing b) (fun v => dehomRing b k (cStd a b v)) (b - 1) (i' + 1)) := by
  let φA : VIdx a b → EIdx a b → AffRing b := fun v e => dehomRing b k (Wmat a b e v)
  let θA : VIdx a b → AffRing b := fun v => dehomRing b k (cStd a b v)
  exact qis_of_localized_maximal _ _ _ _ _ (fun 𝔪 _ => by
    let L := Localization 𝔪.primeCompl
    let S := SplitModelData.ofLocalSplitting (buildLocalSplitting ha hb k 𝔪)
    let φL : VIdx a b → EIdx a b → L := fun v e => algebraMap (AffRing b) L (φA v e)
    let θL : VIdx a b → L := fun v => algebraMap (AffRing b) L (θA v)
    have hφL : φL = fun r m => MvPolynomial.aeval (R := ℂ)
        (fun j => algebraMap (AffRing b) L (k.insertNth (α := fun _ => AffRing b) (1 : AffRing b)
          (fun i : Fin b => MvPolynomial.X i) j)) (Wmat a b m r) := by
      ext v e; exact algebraMap_dehomRing b k 𝔪 (Wmat a b e v)
    have hθL : ∀ v, S.pV () v = θL v := fun v => by
      change (buildLocalSplitting ha hb k 𝔪).p0 (Pi.single v 1) = algebraMap (AffRing b) L (dehomRing b k (cStd a b v))
      rw [(buildLocalSplitting ha hb k 𝔪).hp0_eq, (buildLocalSplitting ha hb k 𝔪).hθ_def, Finset.sum_eq_single v]
      · simp only [Pi.single_eq_same, mul_one]; exact (algebraMap_dehomRing b k 𝔪 (cStd a b v)).symm
      · intro r _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ v) h
    refine isQisTrip_of_addEquiv
      (dC'₀ := diffSym L φL ((b - 1) + 1) (i' + 1))
      (dC'₁ := diffSym L φL ((b - 1) + 1) i')
      (dD'₀ := diffSym L φL (b - 1) (i' + 1))
      (dD'₁ := diffSym L φL (b - 1) i')
      (f'₁ := contractSym L θL (b - 1) (i' + 1))
      (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) ((b - 1) + 1) (i' + 1 + 1)).toAddEquiv
      (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) ((b - 1) + 1) (i' + 1)).toAddEquiv
      (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) ((b - 1) + 1) i').toAddEquiv
      (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) (b - 1) (i' + 1 + 1)).toAddEquiv
      (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) (b - 1) (i' + 1)).toAddEquiv
      (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) (b - 1) i').toAddEquiv
      (localizedSymEquiv_diffSym 𝔪.primeCompl φA ((b - 1) + 1) (i' + 1))
      (localizedSymEquiv_diffSym 𝔪.primeCompl φA ((b - 1) + 1) i')
      (localizedSymEquiv_diffSym 𝔪.primeCompl φA (b - 1) (i' + 1))
      (localizedSymEquiv_diffSym 𝔪.primeCompl φA (b - 1) i')
      (localizedSymEquiv_contractSym 𝔪.primeCompl θA (b - 1) (i' + 1)) ?_
    rw [hφL]
    exact prop36_local_split_qis hi_le S θL hθL)
private lemma prop36_top_inj {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) (k : Fin (b + 1)) :
    Function.Injective (diffSym (AffRing b) (fun v e => dehomRing b k (Wmat a b e v)) b (b - 1)) := by
  let φA : Matrix (VIdx a b) (EIdx a b) (AffRing b) := fun v e => dehomRing b k (Wmat a b e v)
  rw [injective_iff_map_eq_zero]
  have hq := qis_of_localized_maximal
    (dC₀ := (0 : PUnit →ₗ[AffRing b] SymMod (AffRing b) (EIdx a b) (VIdx a b) b ((b - 1) + 1)))
    (dC₁ := diffSym (AffRing b) φA b (b - 1))
    (dD₀ := (0 : PUnit →ₗ[AffRing b] PUnit)) (dD₁ := (0 : PUnit →ₗ[AffRing b] PUnit))
    (φ₁ := (0 : SymMod (AffRing b) (EIdx a b) (VIdx a b) b ((b - 1) + 1) →ₗ[AffRing b] PUnit))
    (fun 𝔪 _ => by
      let L := Localization 𝔪.primeCompl
      let S := SplitModelData.ofLocalSplitting (buildLocalSplitting ha hb k 𝔪)
      have hφL : (fun v e => algebraMap (AffRing b) L (φA v e)) =
          fun r m => MvPolynomial.aeval (R := ℂ)
            (fun j => algebraMap (AffRing b) L (k.insertNth (α := fun _ => AffRing b) (1 : AffRing b)
              (fun i : Fin b => MvPolynomial.X i) j)) (Wmat a b m r) := by
        ext v e; exact algebraMap_dehomRing b k 𝔪 (Wmat a b e v)
      refine isQisTrip_of_addEquiv
        (dC'₀ := (0 : LocalizedModule 𝔪.primeCompl PUnit →ₗ[L] SymMod L (EIdx a b) (VIdx a b) b ((b - 1) + 1)))
        (dC'₁ := diffSym L (fun v e => algebraMap (AffRing b) L (φA v e)) b (b - 1))
        (dD'₀ := (0 : LocalizedModule 𝔪.primeCompl PUnit →ₗ[L] LocalizedModule 𝔪.primeCompl PUnit))
        (dD'₁ := (0 : LocalizedModule 𝔪.primeCompl PUnit →ₗ[L] LocalizedModule 𝔪.primeCompl PUnit))
        (f'₁ := (0 : SymMod L (EIdx a b) (VIdx a b) b ((b - 1) + 1) →ₗ[L] LocalizedModule 𝔪.primeCompl PUnit))
        (AddEquiv.refl _)
        (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) b ((b - 1) + 1)).toAddEquiv
        (localizedSymEquiv 𝔪.primeCompl (EIdx a b) (VIdx a b) b (b - 1)).toAddEquiv
        (AddEquiv.refl _) (AddEquiv.refl _) (AddEquiv.refl _)
        (fun v => by rw [localizedModule_map_zero]; exact AddEquiv.map_zero _)
        (localizedSymEquiv_diffSym 𝔪.primeCompl φA b (b - 1))
        (fun w => by rw [localizedModule_map_zero]; rfl)
        (fun y => by rw [localizedModule_map_zero]; rfl)
        (fun x => by rw [localizedModule_map_zero]; rfl) ?_
      rw [hφL]
      have hbr : b = (b - 1) + 1 := by omega
      have : Subsingleton (SymMod L (Fin (b - 1)) Unit b ((b - 1) + 1)) := by
        have hsub : Subsingleton (SymMod L (Fin (b - 1)) Unit b b) :=
          symMod_split_top_subsingleton (L := L) (by omega)
        exact hbr ▸ hsub
      refine isQisTrip_of_homotopyRetract
        (dC'₀ := (0 : PUnit →ₗ[L] SymMod L (Fin (b - 1)) Unit b ((b - 1) + 1)))
        (dC'₁ := (0 : SymMod L (Fin (b - 1)) Unit b ((b - 1) + 1) →ₗ[L] SymMod L (Fin (b - 1)) Unit b (b - 1)))
        (dD'₀ := (0 : PUnit →ₗ[L] PUnit)) (dD'₁ := (0 : PUnit →ₗ[L] PUnit))
        (f'₁ := (0 : SymMod L (Fin (b - 1)) Unit b ((b - 1) + 1) →ₗ[L] PUnit))
        (mapSym L S.pE S.pV b ((b - 1) + 1)) (mapSym L S.pE S.pV b (b - 1))
        (0 : PUnit →ₗ[L] _) (mapSym L S.iE S.iV b ((b - 1) + 1)) (mapSym L S.iE S.iV b (b - 1))
        (0 : _ →ₗ[L] _)
        (homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H b (b - 1))
        (0 : _ →ₗ[L] PUnit) (0 : _ →ₗ[L] PUnit) (0 : _ →ₗ[L] PUnit)
        (0 : PUnit →ₗ[L] _) (0 : PUnit →ₗ[L] _)
        (0 : _ →ₗ[L] _) (0 : _ →ₗ[L] _)
        (fun _ => (map_zero _).symm) (fun x' => (S.mapI_comm_diff b (b - 1) x').trans (map_zero _).symm)
        (fun x => S.mapP_comm_diff b (b - 1) x)
        (fun x => by
          have hh := S.homotopy_eq b ((b - 1) + 1) x
          have htop0 : homotopySym L (S.iE * S.pE) (S.iV * S.pV) S.H b ((b - 1) + 1) x = 0 := by
            apply Subtype.ext; funext f
            have hle : (leftPos f.1).card ≤ Fintype.card (Fin b) := Finset.card_le_univ _
            rw [Fintype.card_fin, f.2] at hle; omega
          rw [htop0, map_zero, zero_add] at hh
          simpa using hh)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun y => by
          induction y using LocalizedModule.induction_on with | h u s =>
          simp only [LinearMap.zero_apply, add_zero, sub_zero]
          rw [Subsingleton.elim u 0, LocalizedModule.zero_mk])
        (fun _ => rfl) (fun _ => rfl)
        (isQisTrip_of_subsingleton _ _ _ _ _))
  intro x hx
  obtain ⟨v, hv⟩ := hq.2 x 0 hx rfl
  simpa using hv.symm
theorem isLocalQis_prop36_ext {a b : ℕ} (ha : 1 ≤ a) (hb : 2 ≤ b) :
    IsLocalQis (extCpxHom (prop36Map a b hb) (fun n => S_cpx_pos_subsingleton a b (b - 1) 2 (by omega) (n + a))) := by
  refine isLocalQis_extCpxHom (prop36Map a b hb)
    (S_cpx_pos_subsingleton a b b)
    (fun p hp n => S_cpx_pos_subsingleton a b (b - 1) p hp (n + a)) ?_
  intro k p hp_le
  let φA : Matrix (VIdx a b) (EIdx a b) (AffRing b) := fun v e => dehomRing b k (Wmat a b e v)
  let θA : VIdx a b → AffRing b := fun v => dehomRing b k (cStd a b v)
  by_cases hrg : -((b - 1 : ℕ) : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0
  · set i' : ℕ := (-(p + 1)).toNat - 1
    have hi_eq : (-(p + 1)).toNat = i' + 1 := by omega
    have hi_le : i' + 1 ≤ b - 1 := by omega
    have hbr : b = (b - 1) + 1 := by omega
    have hqisAff := prop36_aff_qis ha hb k i' hi_le
    have hC0 : (S_cpx a b b).obj p = SymGraded b (EIdx a b) (VIdx a b) ((b - 1) + 1) (i' + 1 + 1) (-((i' + 1 + 1 : ℕ) : ℤ)) := by
      simp only [S_cpx, show -(b : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte]
      exact SymGraded_congr₃ hbr (by omega) (by omega)
    have hC1 : (S_cpx a b b).obj (p + 1) = SymGraded b (EIdx a b) (VIdx a b) ((b - 1) + 1) (i' + 1) (-((i' + 1 : ℕ) : ℤ)) := by
      simp only [S_cpx, show -(b : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 by omega, and_self, ↓reduceIte]
      exact SymGraded_congr₃ hbr hi_eq (by omega)
    have hC2 : (S_cpx a b b).obj (p + 1 + 1) = SymGraded b (EIdx a b) (VIdx a b) ((b - 1) + 1) i' (-(i' : ℤ)) := by
      simp only [S_cpx, show -(b : ℤ) ≤ p + 1 + 1 ∧ p + 1 + 1 ≤ 0 by omega, and_self, ↓reduceIte]
      exact SymGraded_congr₃ hbr (by omega) (by omega)
    have hD1 : (shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).obj (p + 1) =
        shiftGraded (SymGraded b (EIdx a b) (VIdx a b) (b - 1) (i' + 1) (-((i' + 1 : ℕ) : ℤ))) (a : ℤ) := by
      simp only [shiftCpx, S_cpx, hrg, and_self, ↓reduceIte]
      exact congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr hi_eq (by omega))
    have hD2 : (shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).obj (p + 1 + 1) =
        shiftGraded (SymGraded b (EIdx a b) (VIdx a b) (b - 1) i' (-(i' : ℤ))) (a : ℤ) := by
      simp only [shiftCpx, S_cpx, show -((b - 1 : ℕ) : ℤ) ≤ p + 1 + 1 ∧ p + 1 + 1 ≤ 0 by omega, and_self, ↓reduceIte]
      exact congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr (by omega) (by omega))
    let eC0 := (eqLocEquiv hC0 k).trans (dehomSymEquiv b k (EIdx a b) (VIdx a b) ((b - 1) + 1) (i' + 1 + 1) (-((i' + 1 + 1 : ℕ) : ℤ)))
    let eC1 := (eqLocEquiv hC1 k).trans (dehomSymEquiv b k (EIdx a b) (VIdx a b) ((b - 1) + 1) (i' + 1) (-((i' + 1 : ℕ) : ℤ)))
    let eC2 := (eqLocEquiv hC2 k).trans (dehomSymEquiv b k (EIdx a b) (VIdx a b) ((b - 1) + 1) i' (-(i' : ℤ)))
    let eD1 := (eqLocEquiv hD1 k).trans (dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) (b - 1) (i' + 1) (-((i' + 1 : ℕ) : ℤ)) a)
    let eD2 := (eqLocEquiv hD2 k).trans (dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) (b - 1) i' (-(i' : ℤ)) a)
    have hdC0 : ∀ v, eC1 (locMap ((S_cpx a b b).d p) {k} v) = diffSym (AffRing b) φA ((b - 1) + 1) (i' + 1) (eC0 v) := fun v => by
      have hd := S_cpx_d_eq (a := a) (b := b) hbr (p := p) (by omega) hi_eq hC0 hC1
      simp only [eC0, eC1, LinearEquiv.trans_apply, eqLocEquiv_apply, φA]
      rw [hd, locMap_conj_eqGradedHom hC0 hC1.symm, dehomSymEquiv_diffSymGraded]; rfl
    have hdC1 : ∀ x, eC2 (locMap ((S_cpx a b b).d (p + 1)) {k} x) = diffSym (AffRing b) φA ((b - 1) + 1) i' (eC1 x) := fun x => by
      have hd := S_cpx_d_eq (a := a) (b := b) hbr (p := p + 1) (by omega) (by omega) hC1 hC2
      simp only [eC1, eC2, LinearEquiv.trans_apply, eqLocEquiv_apply, φA]
      rw [hd, locMap_conj_eqGradedHom hC1 hC2.symm, dehomSymEquiv_diffSymGraded]; rfl
    have hdD1 : ∀ y, eD2 (locMap ((shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).d (p + 1)) {k} y) =
        diffSym (AffRing b) φA (b - 1) i' (eD1 y) := fun y => by
      have hs := S_cpx_d_eq (a := a) (b := b) (r := b - 1) rfl (p := p + 1) (by omega) (by omega : (-(p + 1 + 1)).toNat = i')
        (by simp only [S_cpx, hrg]; exact SymGraded_congr hi_eq (by omega))
        (by simp only [S_cpx, show -((b - 1 : ℕ) : ℤ) ≤ p + 1 + 1 ∧ p + 1 + 1 ≤ 0 by omega]; exact SymGraded_congr (by omega) (by omega))
      have hd : (shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).d (p + 1) =
          (eqGradedHom hD2.symm).comp ((shiftHom (diffSymGraded a b (b - 1) i') (a : ℤ)).comp (eqGradedHom hD1)) := by
        change shiftHom ((S_cpx a b (b - 1)).d (p + 1)) (a : ℤ) = _; rw [hs, shiftHom_conj_eqGradedHom]; rfl
      simp only [eD1, eD2, LinearEquiv.trans_apply, eqLocEquiv_apply, φA]
      rw [hd, locMap_conj_eqGradedHom hD1 hD2.symm, dehomShiftSymEquiv_diffSymGraded]; rfl
    have hf1 : ∀ x, eD1 (locMap ((prop36Map a b hb).f (p + 1)) {k} x) =
        contractSym (AffRing b) θA (b - 1) (i' + 1) (eC1 x) := fun x => by
      have hf : (prop36Map a b hb).f (p + 1) =
          (eqGradedHom hD1.symm).comp ((contractSymGraded a b (b - 1) (i' + 1)).comp (eqGradedHom hC1)) := by
        change (if h : -((b - 1 : ℕ) : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then _ else GradedHom.zero _ _) = _
        rw [dif_pos hrg]
        generalize_proofs _ _ _ _ _ _
        have htrans : ∀ (j : ℕ) (hj : j = i' + 1)
            (h1 : (S_cpx a b b).obj (p + 1) = SymGraded b (EIdx a b) (VIdx a b) ((b - 1) + 1) j (-(j : ℤ)))
            (h2 : shiftGraded (SymGraded b (EIdx a b) (VIdx a b) (b - 1) j (-(j : ℤ))) (a : ℤ) =
              (shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).obj (p + 1)),
            (eqGradedHom h2).comp ((contractSymGraded a b (b - 1) j).comp (eqGradedHom h1)) =
            (eqGradedHom hD1.symm).comp ((contractSymGraded a b (b - 1) (i' + 1)).comp (eqGradedHom hC1)) := by
          intro j hj h1 h2; subst hj; rfl
        exact htrans (-(p + 1)).toNat hi_eq _ _
      simp only [eC1, eD1, LinearEquiv.trans_apply, eqLocEquiv_apply, θA]
      rw [hf, locMap_conj_eqGradedHom hC1 hD1.symm, dehomShiftSymEquiv_contractSymGraded]
    by_cases hp_in : -((b - 1 : ℕ) : ℤ) ≤ p
    · have hD0 : (shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).obj p =
          shiftGraded (SymGraded b (EIdx a b) (VIdx a b) (b - 1) (i' + 1 + 1) (-((i' + 1 + 1 : ℕ) : ℤ))) (a : ℤ) := by
        simp only [shiftCpx, S_cpx, show -((b - 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte]
        exact congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr (by omega) (by omega))
      let eD0 := (eqLocEquiv hD0 k).trans (dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) (b - 1) (i' + 1 + 1) (-((i' + 1 + 1 : ℕ) : ℤ)) a)
      refine isQisTrip_of_addEquiv eC0.toAddEquiv eC1.toAddEquiv eC2.toAddEquiv eD0.toAddEquiv eD1.toAddEquiv eD2.toAddEquiv hdC0 hdC1 ?_ hdD1 hf1 hqisAff
      intro w
      have hs := S_cpx_d_eq (a := a) (b := b) (r := b - 1) rfl (p := p) (by omega) hi_eq
        (by simp only [S_cpx, show -((b - 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 by omega]; exact SymGraded_congr (by omega) (by omega))
        (by simp only [S_cpx, hrg]; exact SymGraded_congr hi_eq (by omega))
      have hd : (shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).d p =
          (eqGradedHom hD1.symm).comp ((shiftHom (diffSymGraded a b (b - 1) (i' + 1)) (a : ℤ)).comp (eqGradedHom hD0)) := by
        change shiftHom ((S_cpx a b (b - 1)).d p) (a : ℤ) = _; rw [hs, shiftHom_conj_eqGradedHom]; rfl
      change dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) (b - 1) (i' + 1) (-((i' + 1 : ℕ) : ℤ)) a
          (locMap (eqGradedHom hD1) {k} (locMap ((shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).d p) {k} w)) =
        diffSym (AffRing b) φA (b - 1) (i' + 1)
          (dehomShiftSymEquiv b k (EIdx a b) (VIdx a b) (b - 1) (i' + 1 + 1) (-((i' + 1 + 1 : ℕ) : ℤ)) a
            (locMap (eqGradedHom hD0) {k} w))
      rw [hd, locMap_conj_eqGradedHom hD0 hD1.symm, dehomShiftSymEquiv_diffSymGraded]; rfl
    · have hD0_sub : Subsingleton (Loc0 ((shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).obj p) {k}) :=
        subsingleton_loc0_of_comp _ {k} fun n => by
          change Subsingleton ((if -((b - 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 then _ else zeroGraded b).comp (n + a))
          rw [if_neg (by omega)]; exact zeroGraded_comp_subsingleton b (n + a)
      have hSym0_sub : Subsingleton (SymMod (AffRing b) (EIdx a b) (VIdx a b) (b - 1) (i' + 1 + 1)) :=
        ⟨fun u v => Subtype.ext (funext fun f => by
          have hle : (leftPos f.1).card ≤ Fintype.card (Fin (b - 1)) := Finset.card_le_univ _
          rw [Fintype.card_fin, f.2] at hle; omega)⟩
      let eD0 : Loc0 ((shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).obj p) {k} ≃ₗ[ℂ]
          SymMod (AffRing b) (EIdx a b) (VIdx a b) (b - 1) (i' + 1 + 1) :=
        { toFun := 0, invFun := 0, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp,
          left_inv := fun _ => hD0_sub.elim _ _, right_inv := fun _ => hSym0_sub.elim _ _ }
      refine isQisTrip_of_addEquiv eC0.toAddEquiv eC1.toAddEquiv eC2.toAddEquiv eD0.toAddEquiv eD1.toAddEquiv eD2.toAddEquiv hdC0 hdC1 ?_ hdD1 hf1 hqisAff
      intro w; rw [hD0_sub.elim w 0, map_zero, map_zero, map_zero, map_zero]
  · by_cases htop : p + 1 = -(b : ℤ)
    · have hD_sub : Subsingleton (Loc0 ((shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).obj (p + 1)) {k}) :=
        subsingleton_loc0_of_comp _ {k} fun n => by
          change Subsingleton ((if -((b - 1 : ℕ) : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then _ else zeroGraded b).comp (n + a))
          rw [if_neg (by omega)]; exact zeroGraded_comp_subsingleton b (n + a)
      have hC_inj : Function.Injective (locMap ((S_cpx a b b).d (p + 1)) {k}) := by
        rw [injective_iff_map_eq_zero]
        have hbr : (b - 1) + 1 = b := by omega
        have hC1 : (S_cpx a b b).obj (p + 1) = SymGraded b (EIdx a b) (VIdx a b) b ((b - 1) + 1) (-(((b - 1) + 1 : ℕ) : ℤ)) := by
          simp only [S_cpx, show -(b : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 by omega, and_self, ↓reduceIte]
          exact SymGraded_congr (by omega) (by omega)
        have hC2 : (S_cpx a b b).obj (p + 1 + 1) = SymGraded b (EIdx a b) (VIdx a b) b (b - 1) (-((b - 1 : ℕ) : ℤ)) := by
          simp only [S_cpx, show -(b : ℤ) ≤ p + 1 + 1 ∧ p + 1 + 1 ≤ 0 by omega, and_self, ↓reduceIte]
          exact SymGraded_congr (by omega) (by omega)
        have hAff_inj := prop36_top_inj ha hb k
        intro x hx
        have hhd := S_cpx_d_eq (a := a) (b := b) (r := b) rfl (p := p + 1) (by omega) (by omega : (-(p + 1 + 1)).toNat = b - 1) hC1 hC2
        have h0 : diffSym (AffRing b) (fun v e => dehomRing b k (Wmat a b e v)) b (b - 1)
            (dehomSymEquiv b k (EIdx a b) (VIdx a b) b ((b - 1) + 1) (-(((b - 1) + 1 : ℕ) : ℤ))
              (locMap (eqGradedHom hC1) {k} x)) = 0 := by
          change diffSym (AffRing b) (fun v e => dehomRing b k (Wmat a b e v)) b (b - 1)
            (dehomSymEquiv b k (EIdx a b) (VIdx a b) b ((b - 1) + 1) (-((b - 1 : ℕ) + 1 : ℤ))
              (locMap (eqGradedHom hC1) {k} x)) = 0
          rw [← dehomSymEquiv_diffSymGraded]
          have h1 : locMap (diffSymGraded a b b (b - 1)) {k} (locMap (eqGradedHom hC1) {k} x) =
              locMap (eqGradedHom hC2) {k} (locMap ((S_cpx a b b).d (p + 1)) {k} x) := by
            rw [hhd, locMap_conj_eqGradedHom hC1 hC2.symm]
          rw [h1, hx, map_zero, map_zero]
        have hx0 := (dehomSymEquiv b k (EIdx a b) (VIdx a b) b ((b - 1) + 1) (-(((b - 1) + 1 : ℕ) : ℤ))).injective
          ((hAff_inj (h0.trans (map_zero _).symm)).trans (map_zero _).symm)
        have := congrArg (locMap (eqGradedHom hC1.symm) {k}) hx0
        simpa [locMap_eqGradedHom_comp] using this
      exact ⟨fun y _ => ⟨0, 0, map_zero _, hD_sub.elim _ _⟩,
             fun x _ hdx _ => ⟨0, (hC_inj (hdx.trans (map_zero _).symm)).symm ▸ map_zero _⟩⟩
    · have hS1 : Subsingleton (Loc0 ((S_cpx a b b).obj (p + 1)) {k}) :=
        subsingleton_loc0_of_comp _ {k} fun n => by
          change Subsingleton ((if -(b : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then _ else zeroGraded b).comp n)
          rw [if_neg (by omega)]; exact zeroGraded_comp_subsingleton b n
      have hS2 : Subsingleton (Loc0 ((shiftCpx (S_cpx a b (b - 1)) (a : ℤ)).obj (p + 1)) {k}) :=
        subsingleton_loc0_of_comp _ {k} fun n => by
          change Subsingleton ((if -((b - 1 : ℕ) : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 then _ else zeroGraded b).comp (n + a))
          rw [if_neg (by omega)]; exact zeroGraded_comp_subsingleton b (n + a)
      exact isQisTrip_of_subsingleton _ _ _ _ _
end LocalQisProofs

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

end SymVecBridge


section EQBridge

lemma H_iff_mem_Homog {m : ℕ} (n : ℤ) (q : MvPolynomial (Fin (m + 1)) ℂ) :
    (q = 0 ∨ 0 ≤ n ∧ q.IsHomogeneous n.toNat) ↔ q ∈ Homog m n := by
  by_cases hn : 0 ≤ n
  · have hnt : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn
    constructor
    · rintro (rfl | ⟨_, hq⟩)
      · exact Submodule.zero_mem _
      · rw [← hnt]; exact isHomogeneous_iff_mem_Homog.mp hq
    · intro hq
      rw [← hnt] at hq
      exact Or.inr ⟨hn, isHomogeneous_iff_mem_Homog.mpr hq⟩
  · constructor
    · rintro (rfl | ⟨h, _⟩); exact Submodule.zero_mem _; exact absurd h hn
    · intro hq
      haveI := Homog_subsingleton_of_neg (b := m) (m := n) (by omega)
      exact Or.inl (congrArg Subtype.val (Subsingleton.elim (⟨q, hq⟩ : Homog m n) 0))

structure GradedRep (m : ℕ) (M : GradedMod m)
    (O : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)) (g : ℤ → Set O) where
  val : ∀ n, M.comp n → O
  mem : ∀ n (x : M.comp n), val n x ∈ g n
  inj : ∀ n, Function.Injective (val n)
  surj : ∀ n (y : O), y ∈ g n → ∃ x : M.comp n, val n x = y
  map_zero : ∀ n, val n 0 = 0
  map_add : ∀ n (x y : M.comp n), val n (x + y) = val n x + val n y
  map_mulZ : ∀ k n (x : M.comp n),
    val (n + 1) (M.mulZ k n x) = (MvPolynomial.X k : MvPolynomial (Fin (m + 1)) ℂ) • val n x

lemma GradedRep.val_castComp {m : ℕ} {M : GradedMod m}
    {O : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)} {g : ℤ → Set O}
    (R : GradedRep m M O g) {n₁ n₂ : ℤ} (h : n₁ = n₂) (x : M.comp n₁) :
    R.val n₂ (castComp M h x) = R.val n₁ x := by
  subst h; rfl

lemma GradedRep.val_locStep {m : ℕ} {M : GradedMod m}
    {O : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)} {g : ℤ → Set O}
    (R : GradedRep m M O g) (k : Fin (m + 1)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (x : M.comp ((t₁ : ℤ) * ({k} : Finset (Fin (m + 1))).card)) :
    R.val ((t₂ : ℤ) * ({k} : Finset (Fin (m + 1))).card) (locStep M {k} h x) =
      (MvPolynomial.X k : MvPolynomial (Fin (m + 1)) ℂ) ^ (t₂ - t₁) •
        R.val ((t₁ : ℤ) * ({k} : Finset (Fin (m + 1))).card) x := by
  induction h with
  | refl => rw [locStep_refl, Nat.sub_self, pow_zero, one_smul]
  | @step t hm ih =>
    rw [← locStep_trans M {k} hm (Nat.le_succ t) x, locStep_singleton_succ M k t,
        R.val_castComp, R.map_mulZ, ih, smul_smul, ← pow_succ', Nat.succ_sub hm]

lemma GradedRep.pow_smul_mem {m : ℕ} {M : GradedMod m}
    {O : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)} {g : ℤ → Set O}
    (R : GradedRep m M O g) (k : Fin (m + 1)) (s : ℕ) {n : ℤ} {y : O} (hy : y ∈ g n) :
    (MvPolynomial.X k : MvPolynomial (Fin (m + 1)) ℂ) ^ s • y ∈ g (n + (s : ℤ)) := by
  induction s with
  | zero => simpa using hy
  | succ s ih =>
    obtain ⟨x, hx⟩ := R.surj (n + (s : ℤ)) _ ih
    have hmem := R.mem ((n + (s : ℤ)) + 1) (M.mulZ k (n + (s : ℤ)) x)
    rw [R.map_mulZ, hx, smul_smul, ← pow_succ'] at hmem
    have heq : (n + (s : ℤ)) + 1 = n + ((s + 1 : ℕ) : ℤ) := by push_cast; ring
    exact heq ▸ hmem

def GradedRep.ofEq {m : ℕ} {M₁ M₂ : GradedMod m} (h : M₁ = M₂)
    {O : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)} {g : ℤ → Set O}
    (R : GradedRep m M₂ O g) : GradedRep m M₁ O g := by
  subst h; exact R

lemma GradedRep.val_ofEq {m : ℕ} {M₁ M₂ : GradedMod m} (h : M₁ = M₂)
    {O : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)} {g : ℤ → Set O}
    (R : GradedRep m M₂ O g) (n : ℤ) (x : M₁.comp n) :
    (GradedRep.ofEq h R).val n x = R.val n ((eqGradedHom h).toFun n x) := by
  subst h; rfl

def GradedRep.ofEqBoth {m : ℕ} {M₁ M₂ : GradedMod m} (hM : M₁ = M₂)
    {O : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)} {g₁ g₂ : ℤ → Set O} (hG : g₁ = g₂)
    (R : GradedRep m M₂ O g₂) : GradedRep m M₁ O g₁ := by
  subst hM; subst hG; exact R

lemma GradedRep.val_ofEqBoth {m : ℕ} {M₁ M₂ : GradedMod m} (hM : M₁ = M₂)
    {O : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)} {g₁ g₂ : ℤ → Set O} (hG : g₁ = g₂)
    (R : GradedRep m M₂ O g₂) (n : ℤ) (x : M₁.comp n) :
    (GradedRep.ofEqBoth hM hG R).val n x = R.val n ((eqGradedHom hM).toFun n x) := by
  subst hM; subst hG; rfl

def GradedRep.shift {m : ℕ} {M : GradedMod m}
    {O : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)} {g : ℤ → Set O}
    (R : GradedRep m M O g) (s : ℤ) :
    GradedRep m (shiftGraded M s) O (fun n => g (n + s)) where
  val n x := R.val (n + s) x
  mem n x := R.mem (n + s) x
  inj n := R.inj (n + s)
  surj n := R.surj (n + s)
  map_zero n := R.map_zero (n + s)
  map_add n := R.map_add (n + s)
  map_mulZ k n x := by
    let x' : M.comp (n + s) := x
    change R.val ((n + 1) + s) (castComp M _ (M.mulZ k (n + s) x')) = _
    rw [R.val_castComp, R.map_mulZ]

lemma EQ_of_isQisTrip {m : ℕ} {C D : GradedCpx m} (φ : CpxHom C D) (p : ℤ) (k : Fin (m + 1))
    {O₁₀ O₁₁ O₁₂ O₂₀ O₂₁ O₂₂ : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)}
    {g₁₀ : ℤ → Set O₁₀} {g₁₁ : ℤ → Set O₁₁} {g₁₂ : ℤ → Set O₁₂}
    {g₂₀ : ℤ → Set O₂₀} {g₂₁ : ℤ → Set O₂₁} {g₂₂ : ℤ → Set O₂₂}
    (R₁₀ : GradedRep m (C.obj p) O₁₀ g₁₀)
    (R₁₁ : GradedRep m (C.obj (p + 1)) O₁₁ g₁₁)
    (R₁₂ : GradedRep m (C.obj (p + 1 + 1)) O₁₂ g₁₂)
    (R₂₀ : GradedRep m (D.obj p) O₂₀ g₂₀)
    (R₂₁ : GradedRep m (D.obj (p + 1)) O₂₁ g₂₁)
    (R₂₂ : GradedRep m (D.obj (p + 1 + 1)) O₂₂ g₂₂)
    (d₁₀ : O₁₀ →ₗ[MvPolynomial (Fin (m + 1)) ℂ] O₁₁)
    (d₁₁ : O₁₁ →ₗ[MvPolynomial (Fin (m + 1)) ℂ] O₁₂)
    (d₂₀ : O₂₀ →ₗ[MvPolynomial (Fin (m + 1)) ℂ] O₂₁)
    (d₂₁ : O₂₁ →ₗ[MvPolynomial (Fin (m + 1)) ℂ] O₂₂)
    (f₁ : O₁₁ →ₗ[MvPolynomial (Fin (m + 1)) ℂ] O₂₁)
    (hd₁₀ : ∀ n x, R₁₁.val n ((C.d p).toFun n x) = d₁₀ (R₁₀.val n x))
    (hd₁₁ : ∀ n x, R₁₂.val n ((C.d (p + 1)).toFun n x) = d₁₁ (R₁₁.val n x))
    (hd₂₀ : ∀ n x, R₂₁.val n ((D.d p).toFun n x) = d₂₀ (R₂₀.val n x))
    (hd₂₁ : ∀ n x, R₂₂.val n ((D.d (p + 1)).toFun n x) = d₂₁ (R₂₁.val n x))
    (hf₁ : ∀ n x, R₂₁.val n ((φ.f (p + 1)).toFun n x) = f₁ (R₁₁.val n x))
    (hqis : IsQisTrip (locMap (C.d p) {k}) (locMap (C.d (p + 1)) {k})
      (locMap (D.d p) {k}) (locMap (D.d (p + 1)) {k}) (locMap (φ.f (p + 1)) {k})) :
    let z : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.X k
    (∀ s : ℕ, ∀ n x y, z ^ s • d₁₁ x = 0 → z ^ s • f₁ x = d₂₀ y → x ∈ g₁₁ n → y ∈ g₂₀ (n + s) →
      ∃ s' : ℕ, ∃ w, z ^ s' • x = d₁₀ w ∧ w ∈ g₁₀ (n + s')) ∧
    (∀ s : ℕ, ∀ n y, z ^ s • d₂₁ y = 0 → y ∈ g₂₁ n →
      ∃ s' : ℕ, ∃ x w, z ^ s' • d₁₁ x = 0 ∧ z ^ s' • y = f₁ x + d₂₀ w ∧ x ∈ g₁₁ (n + s') ∧ w ∈ g₂₀ (n + s')) := by
  intro z
  have hcard1 : ({k} : Finset (Fin (m + 1))).card = 1 := Finset.card_singleton k
  constructor
  · intro s n x y hdx hfy hx hy
    let t₀ : ℕ := (-n).toNat
    let t₁ : ℕ := (n + (t₀ : ℤ)).toNat
    have ht₁ : (t₁ : ℤ) * ({k} : Finset (Fin (m + 1))).card = n + (t₀ : ℤ) := by
      rw [hcard1, Nat.cast_one, mul_one]; dsimp [t₁, t₀]; omega
    let t₂ : ℕ := t₁ + s
    have ht₂ : (t₂ : ℤ) * ({k} : Finset (Fin (m + 1))).card = (n + (s : ℤ)) + (t₀ : ℤ) := by
      rw [hcard1, Nat.cast_one, mul_one]; dsimp [t₂, t₁, t₀]; omega
    obtain ⟨x₀, hx₀⟩ := R₁₁.surj _ (z ^ t₀ • x) (ht₁.symm ▸ R₁₁.pow_smul_mem k t₀ hx)
    obtain ⟨y₀, hy₀⟩ := R₂₀.surj _ (z ^ t₀ • y) (ht₂.symm ▸ R₂₀.pow_smul_mem k t₀ hy)
    have hdx_loc : locMap (C.d (p + 1)) {k} (locMk (C.obj (p + 1)) {k} t₁ x₀) = 0 := by
      change locMk (C.obj (p + 1 + 1)) {k} t₁ ((C.d (p + 1)).toFun _ x₀) = locMk _ {k} 0 0
      rw [locMk_eq_iff]
      refine ⟨t₁ + s, Nat.le_add_right t₁ s, Nat.zero_le _, R₁₂.inj _ ?_⟩
      rw [R₁₂.val_locStep, R₁₂.val_locStep, hd₁₁, hx₀, R₁₂.map_zero, smul_zero, Nat.add_sub_cancel_left,
          map_smul, smul_smul, mul_comm (z ^ s), ← smul_smul, hdx, smul_zero]
    have hfy_loc : locMap (φ.f (p + 1)) {k} (locMk (C.obj (p + 1)) {k} t₁ x₀) =
        locMap (D.d p) {k} (locMk (D.obj p) {k} t₂ y₀) := by
      change locMk (D.obj (p + 1)) {k} t₁ ((φ.f (p + 1)).toFun _ x₀) =
        locMk (D.obj (p + 1)) {k} t₂ ((D.d p).toFun _ y₀)
      rw [locMk_eq_iff]
      refine ⟨t₂, Nat.le_add_right t₁ s, le_rfl, R₂₁.inj _ ?_⟩
      rw [R₂₁.val_locStep, R₂₁.val_locStep, hf₁, hd₂₀, hx₀, hy₀, Nat.sub_self, pow_zero, one_smul,
          Nat.add_sub_cancel_left, map_smul, map_smul, smul_smul, mul_comm (z ^ s), ← smul_smul, hfy]
    obtain ⟨u_loc, hu_loc⟩ := hqis.2 (locMk _ {k} t₁ x₀) (locMk _ {k} t₂ y₀) hdx_loc hfy_loc
    induction u_loc using Quotient.inductionOn' with | h a =>
    rcases a with ⟨t_u, u₀⟩
    have hu_eq : locMk (C.obj (p + 1)) {k} t_u ((C.d p).toFun _ u₀) = locMk (C.obj (p + 1)) {k} t₁ x₀ := hu_loc
    rw [locMk_eq_iff] at hu_eq
    rcases hu_eq with ⟨N, hNu, hNt₁, hst⟩
    have hv := congrArg (R₁₁.val _) hst
    rw [R₁₁.val_locStep, R₁₁.val_locStep, hd₁₀, hx₀, smul_smul, ← pow_add] at hv
    refine ⟨(N - t₁) + t₀, z ^ (N - t_u) • R₁₀.val _ u₀, ?_, ?_⟩
    · rw [map_smul, hv]
    · have hmem := R₁₀.pow_smul_mem k (N - t_u) (R₁₀.mem _ u₀)
      have hdeg : ((t_u : ℤ) * ({k} : Finset (Fin (m + 1))).card) + ((N - t_u : ℕ) : ℤ) =
          n + (((N - t₁) + t₀ : ℕ) : ℤ) := by
        rw [hcard1, Nat.cast_one, mul_one]; dsimp [t₁, t₀]; omega
      exact hdeg ▸ hmem
  · intro s n y hdy hy
    let t₀ : ℕ := (-n).toNat
    let t₁ : ℕ := (n + ((s + t₀ : ℕ) : ℤ)).toNat
    have ht₁ : (t₁ : ℤ) * ({k} : Finset (Fin (m + 1))).card = n + ((s + t₀ : ℕ) : ℤ) := by
      rw [hcard1, Nat.cast_one, mul_one]; dsimp [t₁, t₀]; omega
    obtain ⟨y₀, hy₀⟩ := R₂₁.surj _ (z ^ (s + t₀) • y) (ht₁.symm ▸ R₂₁.pow_smul_mem k (s + t₀) hy)
    have hdy_loc : locMap (D.d (p + 1)) {k} (locMk (D.obj (p + 1)) {k} t₁ y₀) = 0 := by
      change locMk (D.obj (p + 1 + 1)) {k} t₁ ((D.d (p + 1)).toFun _ y₀) = locMk _ {k} 0 0
      rw [locMk_eq_iff]
      refine ⟨t₁, le_rfl, Nat.zero_le _, R₂₂.inj _ ?_⟩
      rw [R₂₂.val_locStep, R₂₂.val_locStep, hd₂₁, hy₀, R₂₂.map_zero, smul_zero, Nat.sub_self, pow_zero, one_smul,
          map_smul, pow_add, mul_comm (z ^ s), mul_smul, hdy, smul_zero]
    obtain ⟨x_loc, w_loc, hdx_loc, hsum_loc⟩ := hqis.1 (locMk _ {k} t₁ y₀) hdy_loc
    induction x_loc using Quotient.inductionOn' with | h ax =>
    induction w_loc using Quotient.inductionOn' with | h aw =>
    rcases ax with ⟨t_x, x₀⟩; rcases aw with ⟨t_w, w₀⟩
    have hdx0 : locMk (C.obj (p + 1 + 1)) {k} t_x ((C.d (p + 1)).toFun _ x₀) = locMk _ {k} 0 0 := hdx_loc
    rw [locMk_eq_iff] at hdx0
    rcases hdx0 with ⟨N₁, hN₁x, _, hst₁⟩
    have hv₁ := congrArg (R₁₂.val _) hst₁
    rw [R₁₂.val_locStep, R₁₂.val_locStep, hd₁₁, R₁₂.map_zero, smul_zero] at hv₁
    have hsum0 : locMk (D.obj (p + 1)) {k} (max t_x t_w)
        (locStep (D.obj (p + 1)) {k} (le_max_left t_x t_w) ((φ.f (p + 1)).toFun _ x₀) +
         locStep (D.obj (p + 1)) {k} (le_max_right t_x t_w) ((D.d p).toFun _ w₀)) =
        locMk (D.obj (p + 1)) {k} t₁ y₀ := hsum_loc
    rw [locMk_eq_iff] at hsum0
    rcases hsum0 with ⟨N₂, hN₂m, hN₂t₁, hst₂⟩
    have hv₂ := congrArg (R₂₁.val _) hst₂
    rw [map_add, locStep_trans, locStep_trans, R₂₁.map_add, R₂₁.val_locStep, R₂₁.val_locStep,
        R₂₁.val_locStep, hf₁, hd₂₀, hy₀, smul_smul, ← pow_add] at hv₂
    let N := max N₁ N₂
    have hNx : t_x ≤ N := le_trans hN₁x (le_max_left _ _)
    have hNw : t_w ≤ N := le_trans (le_trans (le_max_right t_x t_w) hN₂m) (le_max_right _ _)
    have hNt₁ : t₁ ≤ N := le_trans hN₂t₁ (le_max_right _ _)
    let s' := (N - t₁) + (s + t₀)
    let x := z ^ (N - t_x) • R₁₁.val _ x₀
    let w := z ^ (N - t_w) • R₂₀.val _ w₀
    refine ⟨s', x, w, ?_, ?_, ?_, ?_⟩
    · have hdx' : d₁₁ x = 0 := by
        dsimp [x]; rw [map_smul]
        have hsub : N - t_x = (N - N₁) + (N₁ - t_x) := by omega
        rw [hsub, pow_add, mul_smul, hv₁, smul_zero]
      rw [hdx', smul_zero]
    · have hmul := congrArg (fun v => z ^ (N - N₂) • v) hv₂
      dsimp only [z] at hmul
      simp only [smul_add, smul_smul, ← pow_add] at hmul
      have h1 : (N - N₂) + (N₂ - t_x) = N - t_x := by
        have := le_trans (le_max_left t_x t_w) hN₂m; omega
      have h2 : (N - N₂) + (N₂ - t_w) = N - t_w := by
        have := le_trans (le_max_right t_x t_w) hN₂m; omega
      have h3 : (N - N₂) + ((N₂ - t₁) + (s + t₀)) = s' := by dsimp [s']; omega
      rw [h1, h2, h3] at hmul
      dsimp [x, w]; rw [map_smul, map_smul]; exact hmul.symm
    · have hmem := R₁₁.pow_smul_mem k (N - t_x) (R₁₁.mem _ x₀)
      have hdeg : ((t_x : ℤ) * ({k} : Finset (Fin (m + 1))).card) + ((N - t_x : ℕ) : ℤ) = n + (s' : ℤ) := by
        rw [hcard1, Nat.cast_one, mul_one]; dsimp [s', t₁, t₀]; omega
      exact hdeg ▸ hmem
    · have hmem := R₂₀.pow_smul_mem k (N - t_w) (R₂₀.mem _ w₀)
      have hdeg : ((t_w : ℤ) * ({k} : Finset (Fin (m + 1))).card) + ((N - t_w : ℕ) : ℤ) = n + (s' : ℤ) := by
        rw [hcard1, Nat.cast_one, mul_one]; dsimp [s', t₁, t₀]; omega
      exact hdeg ▸ hmem

lemma Exact_of_locExact {m : ℕ} {C : GradedCpx m} (p : ℤ) (k : Fin (m + 1))
    {O₀ O₁ O₂ : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)}
    {g₀ : ℤ → Set O₀} {g₁ : ℤ → Set O₁} {g₂ : ℤ → Set O₂}
    (R₀ : GradedRep m (C.obj p) O₀ g₀)
    (R₁ : GradedRep m (C.obj (p + 1)) O₁ g₁)
    (R₂ : GradedRep m (C.obj (p + 1 + 1)) O₂ g₂)
    (d₀ : O₀ →ₗ[MvPolynomial (Fin (m + 1)) ℂ] O₁)
    (d₁ : O₁ →ₗ[MvPolynomial (Fin (m + 1)) ℂ] O₂)
    (hd₀ : ∀ n x, R₁.val n ((C.d p).toFun n x) = d₀ (R₀.val n x))
    (hd₁ : ∀ n x, R₂.val n ((C.d (p + 1)).toFun n x) = d₁ (R₁.val n x))
    (hEx : ∀ y : Loc0 (C.obj (p + 1)) {k}, locMap (C.d (p + 1)) {k} y = 0 →
      ∃ w : Loc0 (C.obj p) {k}, locMap (C.d p) {k} w = y) :
    let z : MvPolynomial (Fin (m + 1)) ℂ := MvPolynomial.X k
    ∀ s : ℕ, ∀ n x, z ^ s • d₁ x = 0 → x ∈ g₁ n →
      ∃ s' : ℕ, ∃ w, z ^ s' • x = d₀ w ∧ w ∈ g₀ (n + s') := by
  intro z s n x hdx hx
  have hcard1 : ({k} : Finset (Fin (m + 1))).card = 1 := Finset.card_singleton k
  let t₀ : ℕ := (-n).toNat
  let t₁ : ℕ := (n + ((s + t₀ : ℕ) : ℤ)).toNat
  have ht₁ : (t₁ : ℤ) * ({k} : Finset (Fin (m + 1))).card = n + ((s + t₀ : ℕ) : ℤ) := by
    rw [hcard1, Nat.cast_one, mul_one]; dsimp [t₁, t₀]; omega
  obtain ⟨x₀, hx₀⟩ := R₁.surj _ (z ^ (s + t₀) • x) (ht₁.symm ▸ R₁.pow_smul_mem k (s + t₀) hx)
  have hdx_loc : locMap (C.d (p + 1)) {k} (locMk (C.obj (p + 1)) {k} t₁ x₀) = 0 := by
    change locMk (C.obj (p + 1 + 1)) {k} t₁ ((C.d (p + 1)).toFun _ x₀) = locMk _ {k} 0 0
    rw [locMk_eq_iff]
    refine ⟨t₁, le_rfl, Nat.zero_le _, R₂.inj _ ?_⟩
    rw [R₂.val_locStep, R₂.val_locStep, hd₁, hx₀, R₂.map_zero, smul_zero, Nat.sub_self, pow_zero, one_smul,
        map_smul, pow_add, mul_comm (z ^ s), mul_smul, hdx, smul_zero]
  obtain ⟨w_loc, hw_loc⟩ := hEx (locMk _ {k} t₁ x₀) hdx_loc
  induction w_loc using Quotient.inductionOn' with | h aw =>
  rcases aw with ⟨t_w, w₀⟩
  have hw0 : locMk (C.obj (p + 1)) {k} t_w ((C.d p).toFun _ w₀) = locMk (C.obj (p + 1)) {k} t₁ x₀ := hw_loc
  rw [locMk_eq_iff] at hw0
  rcases hw0 with ⟨N, hNw, hNt₁, hst⟩
  have hv := congrArg (R₁.val _) hst
  rw [R₁.val_locStep, R₁.val_locStep, hd₀, hx₀, smul_smul, ← pow_add] at hv
  refine ⟨(N - t₁) + (s + t₀), z ^ (N - t_w) • R₀.val _ w₀, ?_, ?_⟩
  · rw [map_smul, hv]
  · have hmem := R₀.pow_smul_mem k (N - t_w) (R₀.mem _ w₀)
    have hdeg : ((t_w : ℤ) * ({k} : Finset (Fin (m + 1))).card) + ((N - t_w : ℕ) : ℤ) =
        n + (((N - t₁) + (s + t₀) : ℕ) : ℤ) := by
      rw [hcard1, Nat.cast_one, mul_one]; dsimp [t₁, t₀]; omega
    exact hdeg ▸ hmem

lemma locExact_extCpx {m : ℕ} (C : GradedCpx m) (k : Fin (m + 1)) (p : ℤ) (hp : p = -1 ∨ p = 0) :
    ∀ y : Loc0 ((extCpx C).obj (p + 1)) {k}, locMap ((extCpx C).d (p + 1)) {k} y = 0 →
      ∃ w : Loc0 ((extCpx C).obj p) {k}, locMap ((extCpx C).d p) {k} w = y := by
  rcases hp with rfl | rfl
  · intro y hy
    induction y using Quotient.inductionOn' with | h a =>
    rcases a with ⟨t, y₀⟩
    have h0 : (extCpx C).obj (-1 + 1) = C.obj (-1 + 1) := by simp [extCpx]
    have h1 : (extCpx C).obj (-1 + 1 + 1) = cokerGraded (C.d (-1)) := by simp [extCpx]
    have hdm1 : (extCpx C).d (-1) = (eqGradedHom h0.symm).comp ((C.d (-1)).comp (eqGradedHom (by simp [extCpx]))) := by
      simp only [extCpx, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceDIte]
    have hd0 : (extCpx C).d (-1 + 1) = (eqGradedHom h1.symm).comp ((cokerProj (C.d (-1))).comp (eqGradedHom h0)) := by
      simp only [extCpx, show (-1 : ℤ) + 1 = 0 by omega, ↓reduceDIte]
    rw [hd0] at hy
    have hy' : locMk (cokerGraded (C.d (-1))) {k} t
        ((cokerProj (C.d (-1))).toFun _ ((eqGradedHom h0).toFun _ y₀)) = locMk _ {k} 0 0 := by
      have hcomp := congrArg (locMap (eqGradedHom h1) {k}) hy
      rw [map_zero] at hcomp
      change locMk (cokerGraded (C.d (-1))) {k} t
        ((eqGradedHom h1).toFun _ ((eqGradedHom h1.symm).toFun _ ((cokerProj (C.d (-1))).toFun _ ((eqGradedHom h0).toFun _ y₀)))) =
        locMk _ {k} 0 0 at hcomp
      rwa [eqGradedHom_comp_apply, eqGradedHom_rfl_apply] at hcomp
    rw [locMk_eq_iff] at hy'
    rcases hy' with ⟨N, hNt, _, hst⟩
    rw [map_zero] at hst
    have hstep : locStep (cokerGraded (C.d (-1))) {k} hNt ((cokerProj (C.d (-1))).toFun _ ((eqGradedHom h0).toFun _ y₀)) =
        (cokerProj (C.d (-1))).toFun _ (locStep (C.obj (-1 + 1)) {k} hNt ((eqGradedHom h0).toFun _ y₀)) :=
      (locStep_comm_hom (cokerProj (C.d (-1))) {k} hNt _).symm
    rw [hstep] at hst
    have hmem : locStep (C.obj (-1 + 1)) {k} hNt ((eqGradedHom h0).toFun _ y₀) ∈
        LinearMap.range ((C.d (-1)).toFun _) := Submodule.Quotient.mk_eq_zero _ |>.mp hst
    obtain ⟨u, hu⟩ := hmem
    refine ⟨locMk ((extCpx C).obj (-1)) {k} N ((eqGradedHom (by simp [extCpx] : C.obj (-1) = (extCpx C).obj (-1))).toFun _ u), ?_⟩
    rw [hdm1]
    change locMk ((extCpx C).obj (-1 + 1)) {k} N
      ((eqGradedHom h0.symm).toFun _ ((C.d (-1)).toFun _ ((eqGradedHom (by simp [extCpx])).toFun _ ((eqGradedHom _).toFun _ u)))) =
      locMk _ {k} t y₀
    rw [eqGradedHom_comp_apply, eqGradedHom_rfl_apply, hu]
    rw [locMk_eq_iff]
    refine ⟨N, le_rfl, hNt, ?_⟩
    rw [locStep_refl, locStep_comm_hom (eqGradedHom h0.symm) {k} hNt, eqGradedHom_comp_apply, eqGradedHom_rfl_apply]
  · intro y _
    induction y using Quotient.inductionOn' with | h a =>
    rcases a with ⟨t, y₀⟩
    have h0 : (extCpx C).obj 0 = C.obj (-1 + 1) := by simp [extCpx]
    have h1 : (extCpx C).obj (0 + 1) = cokerGraded (C.d (-1)) := by simp [extCpx]
    have hd0 : (extCpx C).d 0 = (eqGradedHom h1.symm).comp ((cokerProj (C.d (-1))).comp (eqGradedHom h0)) := by
      simp only [extCpx, ↓reduceDIte]
    obtain ⟨z0, hz0⟩ := Quotient.exists_rep ((eqGradedHom h1).toFun _ y₀)
    refine ⟨locMk ((extCpx C).obj 0) {k} t ((eqGradedHom h0.symm).toFun _ z0), ?_⟩
    rw [hd0]
    change locMk ((extCpx C).obj (0 + 1)) {k} t
      ((eqGradedHom h1.symm).toFun _ ((cokerProj (C.d (-1))).toFun _ ((eqGradedHom h0).toFun _ ((eqGradedHom h0.symm).toFun _ z0)))) =
      locMk _ {k} t y₀
    rw [eqGradedHom_comp_apply, eqGradedHom_rfl_apply]
    change locMk ((extCpx C).obj (0 + 1)) {k} t ((eqGradedHom h1.symm).toFun _ (Quotient.mk _ z0)) = _
    rw [hz0, eqGradedHom_comp_apply, eqGradedHom_rfl_apply]

lemma locExact_of_isLocalQis_right {m : ℕ} {C D : GradedCpx m} (φ : CpxHom C D)
    (hqis : IsLocalQis φ) (k : Fin (m + 1)) (p : ℤ)
    (hC : ∀ x : Loc0 (C.obj (p + 1)) {k}, locMap (C.d (p + 1)) {k} x = 0 →
      ∃ u : Loc0 (C.obj p) {k}, locMap (C.d p) {k} u = x) :
    ∀ y : Loc0 (D.obj (p + 1)) {k}, locMap (D.d (p + 1)) {k} y = 0 →
      ∃ w : Loc0 (D.obj p) {k}, locMap (D.d p) {k} w = y := by
  intro y hy
  obtain ⟨x, w, hdx, hsum⟩ := (hqis k p).1 y hy
  obtain ⟨u, hu⟩ := hC x hdx
  refine ⟨locMap (φ.f p) {k} u + w, ?_⟩
  have hcomm : (D.d p).comp (φ.f p) = (φ.f (p + 1)).comp (C.d p) := GradedHom.ext' fun n x => φ.comm p n x
  rw [map_add, ← LinearMap.comp_apply, ← locMap_comp, hcomm, locMap_comp, LinearMap.comp_apply, hu, hsum]

def repSymMod {m : ℕ} (E V : Type) (r i : ℕ) (t : ℤ) :
    GradedRep m (SymGraded m E V r i t)
      (ModuleCat.of (MvPolynomial (Fin (m + 1)) ℂ) (SymMod (MvPolynomial (Fin (m + 1)) ℂ) E V r i))
      (fun n => {u | ∀ f, (u.1 f = 0 ∨ 0 ≤ n + t ∧ (u.1 f).IsHomogeneous (n + t).toNat)}) where
  val _ x := ⟨fun f => (x.1 f).1, x.2⟩
  mem n x f := (H_iff_mem_Homog (n + t) (x.1 f).1).mpr (x.1 f).2
  inj _ _ _ hxy := Subtype.ext (funext fun f => Subtype.ext (congrFun (congrArg Subtype.val hxy) f))
  surj n u hu := ⟨⟨fun f => ⟨u.1 f, (H_iff_mem_Homog (n + t) (u.1 f)).mp (hu f)⟩, u.2⟩, rfl⟩
  map_zero _ := rfl
  map_add _ _ _ := rfl
  map_mulZ _ _ _ := rfl

noncomputable def repSymVec {m b : ℕ} (E V : Type) (i : ℕ) (t : ℤ) :
    GradedRep m (SymGraded m E V (b + 1) i t)
      (ModuleCat.of (MvPolynomial (Fin (m + 1)) ℂ) ((Fin (b + 1) → E ⊕ V) → MvPolynomial (Fin (m + 1)) ℂ))
      (fun n => {u | (∀ f, (leftPos f).card ≠ i → u f = 0) ∧
        (∀ f, u f = 0 ∨ 0 ≤ n + t ∧ (u f).IsHomogeneous (n + t).toNat) ∧
        ∀ f (s : Fin b), u (f ∘ Equiv.swap s.castSucc s.succ) =
          if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f}) where
  val n x := symToVec ((repSymMod E V (b + 1) i t).val n x)
  mem n x := by
    let u := (repSymMod E V (b + 1) i t).val n x
    have hsl := symToVec_mem_SL u
    refine ⟨hsl.1, fun f => ?_, hsl.2⟩
    dsimp [symToVec]
    split_ifs with h
    · exact (repSymMod E V (b + 1) i t).mem n x ⟨f, h⟩
    · exact Or.inl rfl
  inj n x y hxy := (repSymMod E V (b + 1) i t).inj n (symToVec_injective hxy)
  surj n v hv := by
    obtain ⟨u, rfl⟩ := (vec_mem_SL_iff v).mp ⟨hv.1, hv.2.2⟩
    obtain ⟨x, hx⟩ := (repSymMod E V (b + 1) i t).surj n u (fun f => by
      have hf := hv.2.1 f.1
      dsimp [symToVec] at hf; rwa [dif_pos f.2] at hf)
    exact ⟨x, congrArg symToVec hx⟩
  map_zero n := by rw [(repSymMod E V (b + 1) i t).map_zero, map_zero]
  map_add n x y := by rw [(repSymMod E V (b + 1) i t).map_add, map_add]
  map_mulZ k n x := by rw [(repSymMod E V (b + 1) i t).map_mulZ, map_smul]

def repRMod {m : ℕ} (t : ℤ) :
    GradedRep m (RMod m t)
      (ModuleCat.of (MvPolynomial (Fin (m + 1)) ℂ) (MvPolynomial (Fin (m + 1)) ℂ))
      (fun n => {q | q = 0 ∨ 0 ≤ n + t ∧ q.IsHomogeneous (n + t).toNat}) where
  val _ x := x.1
  mem n x := (H_iff_mem_Homog (n + t) x.1).mpr x.2
  inj _ _ _ h := Subtype.ext h
  surj n q hq := ⟨⟨q, (H_iff_mem_Homog (n + t) q).mp hq⟩, rfl⟩
  map_zero _ := rfl
  map_add _ _ _ := rfl
  map_mulZ _ _ _ := rfl

def repZeroMod {m : ℕ} (O : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)) :
    GradedRep m (zeroGraded m) O (fun _ => {0}) where
  val _ _ := 0
  mem _ _ := rfl
  inj n _ _ _ := (zeroGraded_comp_subsingleton m n).elim _ _
  surj _ y hy := ⟨PUnit.unit, hy.symm⟩
  map_zero _ := rfl
  map_add _ _ _ := (add_zero _).symm
  map_mulZ _ _ _ := (smul_zero _).symm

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

lemma Mmat_Wmat_eq (a b : ℕ) :
    let m := b + 2; let K := m * a; let R := MvPolynomial (Fin (m + 1)) ℂ
    let I := Fin (b + 1) → Fin (K + b + 1) ⊕ Fin (K + 1)
    Mmat (L := R) (E := EIdx a m) (V := VIdx a m) (b := b) (fun v e => Wmat a m e v) =
      (fun f f' : I => ∑ t : Fin (b + 1), match f t, f' t with
        | .inr v, .inl e =>
          let q := e.1 + 1 - v.1
          if h : f' = Function.update f t (.inl e) ∧ v.1 ≤ e.1 + 1 ∧ q ≤ m then
            (-1 : R) ^ (Finset.univ.filter fun s : Fin (b + 1) => s < t ∧ (f s).isLeft).card *
              (((m * v.1 : R) - K * q) * (MvPolynomial.X ⟨q, by omega⟩ : R))
          else 0
        | _, _ => 0) := by
  intro m K R I
  refine Matrix.ext fun f f' => ?_
  dsimp [Mmat]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases f t with
  | inl _ => rfl
  | inr v =>
    cases f' t with
    | inr _ => rfl
    | inl e =>
      dsimp only
      rw [Wmat_eq_M_entry a b e v]
      by_cases h1 : f' = Function.update f t (.inl e)
      · by_cases h2 : v.1 ≤ e.1 + 1 ∧ e.1 + 1 - v.1 ≤ m
        · rw [if_pos h1, dif_pos h2, dif_pos ⟨h1, h2⟩]
        · rw [if_pos h1, dif_neg h2, dif_neg (fun h => h2 h.2), mul_zero]
      · rw [if_neg h1, dif_neg (fun h => h1 h.1)]

lemma isQisTrip_of_isLocalQis_extCpxHom {m : ℕ} {C D : GradedCpx m} (φ : CpxHom C D)
    (hD2 : ∀ n, Subsingleton ((D.obj 2).comp n))
    (hqis : IsLocalQis (extCpxHom φ hD2)) (k : Fin (m + 1)) (p : ℤ) (hp : p ≤ -2) :
    IsQisTrip (locMap (C.d p) {k}) (locMap (C.d (p + 1)) {k})
      (locMap (D.d p) {k}) (locMap (D.d (p + 1)) {k}) (locMap (φ.f (p + 1)) {k}) := by
  have hc0 : C.obj p = (extCpx C).obj p := by simp [extCpx, show p ≠ 1 by omega]
  have hc1 : C.obj (p + 1) = (extCpx C).obj (p + 1) := by simp [extCpx, show p + 1 ≠ 1 by omega]
  have hc2 : C.obj (p + 1 + 1) = (extCpx C).obj (p + 1 + 1) := by simp [extCpx, show p + 1 + 1 ≠ 1 by omega]
  have hd0 : D.obj p = (extCpx D).obj p := by simp [extCpx, show p ≠ 1 by omega]
  have hd1 : D.obj (p + 1) = (extCpx D).obj (p + 1) := by simp [extCpx, show p + 1 ≠ 1 by omega]
  have hd2 : D.obj (p + 1 + 1) = (extCpx D).obj (p + 1 + 1) := by simp [extCpx, show p + 1 + 1 ≠ 1 by omega]
  have hconj : ∀ {M₁ M₂ N₁ N₂ : GradedMod m} (h₁ : M₁ = N₁) (h₂ : M₂ = N₂)
      (f : GradedHom M₁ M₂) (v : Loc0 M₁ {k}),
      eqLocEquiv h₂ k (locMap f {k} v) =
        locMap ((eqGradedHom h₂).comp (f.comp (eqGradedHom h₁.symm))) {k} (eqLocEquiv h₁ k v) := by
    intro _ _ _ _ h₁ h₂ f v
    subst h₁; subst h₂
    simp only [eqLocEquiv, eqGradedHom, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      locMap_comp, locMap_id, LinearMap.comp_apply, LinearMap.id_apply]
  refine isQisTrip_of_equiv
    (eqLocEquiv hc0 k) (eqLocEquiv hc1 k) (eqLocEquiv hc2 k)
    (eqLocEquiv hd0 k) (eqLocEquiv hd1 k) (eqLocEquiv hd2 k)
    ?_ ?_ ?_ ?_ ?_ (hqis k p)
  · intro v
    have hdp : (extCpx C).d p = (eqGradedHom hc1).comp ((C.d p).comp (eqGradedHom hc0.symm)) := by
      simp only [extCpx, show p ≠ 0 by omega, show p ≠ 1 by omega, ↓reduceDIte]
    rw [hdp]; exact hconj hc0 hc1 (C.d p) v
  · intro v
    have hdp : (extCpx C).d (p + 1) = (eqGradedHom hc2).comp ((C.d (p + 1)).comp (eqGradedHom hc1.symm)) := by
      simp only [extCpx, show p + 1 ≠ 0 by omega, show p + 1 ≠ 1 by omega, ↓reduceDIte]
    rw [hdp]; exact hconj hc1 hc2 (C.d (p + 1)) v
  · intro v
    have hdp : (extCpx D).d p = (eqGradedHom hd1).comp ((D.d p).comp (eqGradedHom hd0.symm)) := by
      simp only [extCpx, show p ≠ 0 by omega, show p ≠ 1 by omega, ↓reduceDIte]
    rw [hdp]; exact hconj hd0 hd1 (D.d p) v
  · intro v
    have hdp : (extCpx D).d (p + 1) = (eqGradedHom hd2).comp ((D.d (p + 1)).comp (eqGradedHom hd1.symm)) := by
      simp only [extCpx, show p + 1 ≠ 0 by omega, show p + 1 ≠ 1 by omega, ↓reduceDIte]
    rw [hdp]; exact hconj hd1 hd2 (D.d (p + 1)) v
  · intro v
    have hfp : (extCpxHom φ hD2).f (p + 1) = (eqGradedHom hd1).comp ((φ.f (p + 1)).comp (eqGradedHom hc1.symm)) := by
      simp only [extCpxHom, show p + 1 ≠ 1 by omega, ↓reduceDIte]
    rw [hfp]; exact hconj hc1 hd1 (φ.f (p + 1)) v

lemma retSymMod {m : ℕ} (E V : Type) [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    (r i : ℕ) (t : ℤ) :
    let R := MvPolynomial (Fin (m + 1)) ℂ
    ∃ (ι : ℕ) (iL : SymMod R E V r i →ₗ[R] Fin ι → R) (rL : (Fin ι → R) →ₗ[R] SymMod R E V r i),
      (∀ n (x : SymMod R E V r i), (∀ f, (x.1 f = 0 ∨ 0 ≤ n + t ∧ (x.1 f).IsHomogeneous (n + t).toNat)) →
        rL (iL x) = x ∧ ∀ j, (iL x j = 0 ∨ 0 ≤ n + t ∧ (iL x j).IsHomogeneous (n + t).toNat)) ∧
      (∀ n (y : Fin ι → R), (∀ j, (y j = 0 ∨ 0 ≤ n + t ∧ (y j).IsHomogeneous (n + t).toNat)) →
        ∀ f, ((rL y).1 f = 0 ∨ 0 ≤ n + t ∧ ((rL y).1 f).IsHomogeneous (n + t).toNat)) := by
  intro R
  let e : TIdx E V r i ≃ Fin (Fintype.card (TIdx E V r i)) := Fintype.equivFin (TIdx E V r i)
  let ι : ℕ := Fintype.card (TIdx E V r i)
  let iL : SymMod R E V r i →ₗ[R] (Fin ι → R) :=
    { toFun := fun u j => u.1 (e.symm j)
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  let pullE : (Fin ι → R) →ₗ[R] TMod R E V r i :=
    { toFun := fun y f => y (e f)
      map_add' := fun _ _ => funext fun _ => rfl
      map_smul' := fun _ _ => funext fun _ => rfl }
  let rL : (Fin ι → R) →ₗ[R] SymMod R E V r i := (reynoldsT R E V r i).comp pullE
  refine ⟨ι, iL, rL, ?_, ?_⟩
  · intro n x hx
    refine ⟨?_, fun j => hx (e.symm j)⟩
    have hcomp : pullE (iL x) = x.1 := funext fun f => by
      dsimp only [pullE, iL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Equiv.symm_apply_apply]
    change reynoldsT R E V r i (pullE (iL x)) = x
    rw [hcomp]; exact reynoldsT_incl R x
  · intro n y hy f
    rw [H_iff_mem_Homog]
    have hval : (rL y).1 f = (algebraMap ℂ R ((Nat.factorial r : ℂ)⁻¹) •
        ∑ σ : Equiv.Perm (Fin r), permT R σ (pullE y)) f := rfl
    rw [hval, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul']
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ => ?_)
    have hp : (permT R σ (pullE y)) f = unitSign R (koszulSignSet σ⁻¹ (leftPos f.1) f.2) * y (e (permAct σ⁻¹ f)) := rfl
    rw [hp]
    have hy' : y (e (permAct σ⁻¹ f)) ∈ Homog m (n + t) := (H_iff_mem_Homog (n + t) _).mp (hy _)
    rcases Int.units_eq_one_or (koszulSignSet σ⁻¹ (leftPos f.1) f.2) with h1 | hm1
    · rw [h1, unitSign_one, one_mul]; exact hy'
    · rw [hm1, unitSign_neg_one, neg_one_mul]; exact Submodule.neg_mem _ hy'

def restrictToTIdx {L E V : Type} [CommRing L] {r i : ℕ} :
    ((Fin r → E ⊕ V) → L) →ₗ[L] TMod L E V r i where
  toFun v f := v f.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma restrictToTIdx_symToVec {L E V : Type} [CommRing L] [Algebra ℂ L] {b i : ℕ}
    (u : SymMod L E V (b + 1) i) :
    restrictToTIdx (symToVec u) = u.1 := by
  funext f; dsimp [restrictToTIdx, symToVec]; rw [dif_pos f.2]

end EQBridge


section H2Bridge

def gSDef (a b : ℕ) (p n : ℤ) :
    Set ((Fin (b + 1) → Fin ((b + 2) * a + b + 1) ⊕ Fin ((b + 2) * a + 1)) → MvPolynomial (Fin (b + 2 + 1)) ℂ) :=
  if -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then
    {u | (∀ f, (Finset.univ.filter fun t : Fin (b + 1) => (f t).isLeft).card ≠ (-p).toNat → u f = 0) ∧
         (∀ f, u f = 0 ∨ 0 ≤ n + a + p ∧ (u f).IsHomogeneous (n + a + p).toNat) ∧
         ∀ f (s : Fin b), u (f ∘ Equiv.swap s.castSucc s.succ) =
           if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -u f else u f}
  else {0}

noncomputable def repShiftS (a b : ℕ) (p : ℤ) :
    GradedRep (b + 2) ((shiftCpx (S_cpx a (b + 2) (b + 1)) (a : ℤ)).obj p)
      (ModuleCat.of (MvPolynomial (Fin (b + 2 + 1)) ℂ)
        ((Fin (b + 1) → Fin ((b + 2) * a + b + 1) ⊕ Fin ((b + 2) * a + 1)) → MvPolynomial (Fin (b + 2 + 1)) ℂ))
      (gSDef a b p) :=
  if hr : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 then
    GradedRep.ofEqBoth
      (by simp only [shiftCpx, S_cpx, show -((b + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte])
      (funext fun n => by simp only [gSDef, hr, and_self, ↓reduceIte]; rfl)
      ((repSymVec (m := b + 2) (b := b) (EIdx a (b + 2)) (VIdx a (b + 2)) (-p).toNat p).shift (a : ℤ))
  else
    GradedRep.ofEqBoth
      (by simp only [shiftCpx, S_cpx, show ¬ (-((b + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0) by omega, ↓reduceIte])
      (funext fun n => by simp only [gSDef, hr, ↓reduceIte])
      ((repZeroMod (ModuleCat.of (MvPolynomial (Fin (b + 2 + 1)) ℂ) _)).shift (a : ℤ))

lemma repShiftS_val_eq (a b : ℕ) (p : ℤ) (hr : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0) (n : ℤ)
    (x : ((shiftCpx (S_cpx a (b + 2) (b + 1)) (a : ℤ)).obj p).comp n) :
    (repShiftS a b p).val n x =
      symToVec (L := MvPolynomial (Fin (b + 2 + 1)) ℂ) (E := EIdx a (b + 2)) (V := VIdx a (b + 2))
        (b := b) (i := (-p).toNat)
        ((repSymMod (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) (-p).toNat p).val (n + a)
          ((eqGradedHom (by simp only [shiftCpx, S_cpx, show -((b + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte] :
            (shiftCpx (S_cpx a (b + 2) (b + 1)) (a : ℤ)).obj p =
              shiftGraded (SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) (-p).toNat p) (a : ℤ))).toFun n x)) := by
  dsimp only [repShiftS]
  rw [dif_pos hr, GradedRep.val_ofEqBoth]
  rfl

lemma repShiftS_val_zero (a b : ℕ) (p : ℤ) (hr : ¬ (-(b + 1 : ℤ) ≤ p ∧ p ≤ 0)) (n : ℤ)
    (x : ((shiftCpx (S_cpx a (b + 2) (b + 1)) (a : ℤ)).obj p).comp n) :
    (repShiftS a b p).val n x = 0 := by
  dsimp only [repShiftS]
  rw [dif_neg hr, GradedRep.val_ofEqBoth]
  rfl

lemma repShiftS_d (a b : ℕ) (p : ℤ) (n : ℤ)
    (x : ((shiftCpx (S_cpx a (b + 2) (b + 1)) (a : ℤ)).obj p).comp n) :
    (repShiftS a b (p + 1)).val n (((shiftCpx (S_cpx a (b + 2) (b + 1)) (a : ℤ)).d p).toFun n x) =
      Matrix.mulVecLin (Mmat (L := MvPolynomial (Fin (b + 2 + 1)) ℂ) (E := EIdx a (b + 2)) (V := VIdx a (b + 2))
        (b := b) (fun v e => Wmat a (b + 2) e v))
        ((repShiftS a b p).val n x) := by
  by_cases hlt : -(b + 1 : ℤ) ≤ p ∧ p < 0
  · have hr1 : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0 := ⟨hlt.1, le_of_lt hlt.2⟩
    have hr2 : -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 := ⟨by omega, by omega⟩
    have hlt' : -((b + 1 : ℕ) : ℤ) ≤ p ∧ p < 0 := by omega
    rw [repShiftS_val_eq a b p hr1, repShiftS_val_eq a b (p + 1) hr2]
    set i₀ : ℕ := (-(p + 1)).toNat
    have hi1 : (-p).toNat = i₀ + 1 := by omega
    have hdp := S_cpx_d_eq (a := a) (b := b + 2) (r := b + 1) (r' := b + 1) (i := i₀) rfl hlt' rfl
      (by simp only [S_cpx, show -((b + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte]; exact SymGraded_congr hi1 (by omega))
      (by simp only [S_cpx, show -((b + 1 : ℕ) : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 by omega, and_self, ↓reduceIte]; exact SymGraded_congr rfl (by omega))
    have hshift : (shiftCpx (S_cpx a (b + 2) (b + 1)) (a : ℤ)).d p =
        (eqGradedHom (by simp only [shiftCpx, S_cpx, show -((b + 1 : ℕ) : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 by omega, and_self, ↓reduceIte]; exact congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr rfl (by omega)))).comp
          ((shiftHom (diffSymGraded a (b + 2) (b + 1) i₀) (a : ℤ)).comp
            (eqGradedHom (by simp only [shiftCpx, S_cpx, show -((b + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte]; exact congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr hi1 (by omega))))) := by
      change shiftHom ((S_cpx a (b + 2) (b + 1)).d p) (a : ℤ) = _
      rw [hdp, shiftHom_conj_eqGradedHom]; rfl
    rw [hshift]
    simp only [GradedHom.comp, LinearMap.comp_apply, eqGradedHom_comp_apply]
    have hCast : ∀ {i₁ : ℕ} (hi : i₁ = i₀ + 1) {t₁ : ℤ} (ht : t₁ = -(i₁ : ℤ))
        (y : (shiftGraded (SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) i₁ t₁) (a : ℤ)).comp n),
        symToVec ((repSymMod (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) i₀ (p + 1)).val (n + a)
          ((eqGradedHom (congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr rfl (by omega : -(i₀ : ℤ) = p + 1)))).toFun n
            ((shiftHom (diffSymGraded a (b + 2) (b + 1) i₀) (a : ℤ)).toFun n
              ((eqGradedHom (congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr hi (by omega : t₁ = -((i₀ + 1 : ℕ) : ℤ))))).toFun n y)))) =
        Matrix.mulVecLin (Mmat (fun v e => Wmat a (b + 2) e v))
          (symToVec ((repSymMod (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) i₁ t₁).val (n + a) y)) := by
      intro i₁ hi t₁ ht y
      subst hi; subst ht
      rw [Mmat_mulVec_symToVec]
      congr 1; apply Subtype.ext; funext g
      rw [eqGradedHom_rfl_apply]
      have h2 : ∀ (t' : ℤ) (ht' : -(i₀ : ℤ) = t')
          (z : (shiftGraded (SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) i₀ (-(i₀ : ℤ))) (a : ℤ)).comp n),
          ((repSymMod (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) i₀ t').val (n + a)
            ((eqGradedHom (congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr rfl ht'))).toFun n z)).1 g = (z.1 g).1 := by
        intro t' ht' z; subst ht'; rfl
      exact h2 (p + 1) (by omega) _
    have hA := hCast hi1 (by omega : p = -((-p).toNat : ℤ))
      ((eqGradedHom (by simp only [shiftCpx, S_cpx, show -((b + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte] :
        (shiftCpx (S_cpx a (b + 2) (b + 1)) (a : ℤ)).obj p =
          shiftGraded (SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) (-p).toNat p) (a : ℤ))).toFun n x)
    have heq_in : (eqGradedHom (by simp only [shiftCpx, S_cpx, show -((b + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte]; exact congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr hi1 (by omega)))).toFun n x =
        (eqGradedHom (congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr hi1 (by omega : p = -((i₀ + 1 : ℕ) : ℤ))))).toFun n
          ((eqGradedHom (by simp only [shiftCpx, S_cpx, show -((b + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte] :
            (shiftCpx (S_cpx a (b + 2) (b + 1)) (a : ℤ)).obj p =
              shiftGraded (SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) (-p).toNat p) (a : ℤ))).toFun n x) := by
      rw [eqGradedHom_comp_apply]
    rw [heq_in]
    exact hA
  · by_cases hp0 : p = 0
    · subst hp0
      rw [repShiftS_val_zero a b (0 + 1) (by omega), repShiftS_val_eq a b 0 (by omega)]
      symm
      funext f
      change ∑ f', Mmat (fun v e => Wmat a (b + 2) e v) f f' * symToVec _ f' = 0
      refine Finset.sum_eq_zero fun f' _ => ?_
      by_cases hcard : (leftPos f').card = 0
      · have hM0 : Mmat (L := MvPolynomial (Fin (b + 2 + 1)) ℂ) (fun v e => Wmat a (b + 2) e v) f f' = 0 := by
          dsimp [Mmat]
          refine Finset.sum_eq_zero fun t _ => ?_
          cases f t with
          | inl _ => rfl
          | inr v =>
            cases hf't : f' t with
            | inr _ => rfl
            | inl e =>
              exfalso
              have hmem : t ∈ leftPos f' := by simp [leftPos, hf't]
              have hpos : 0 < (leftPos f').card := Finset.card_pos.mpr ⟨t, hmem⟩
              omega
        rw [hM0, zero_mul]
      · rw [(symToVec_mem_SL _).1 f' hcard, mul_zero]
    · have hr1 : ¬ (-(b + 1 : ℤ) ≤ p ∧ p ≤ 0) := by omega
      rw [repShiftS_val_zero a b p hr1, map_zero]
      by_cases hr2 : -(b + 1 : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0
      · have hzero : ((shiftCpx (S_cpx a (b + 2) (b + 1)) (a : ℤ)).d p).toFun n x = 0 := by
          change ((S_cpx a (b + 2) (b + 1)).d p).toFun (n + a) x = 0
          exact S_cpx_d_zero_apply (by omega) (n + a) x
        rw [hzero, (repShiftS a b (p + 1)).map_zero]
      · exact repShiftS_val_zero a b (p + 1) hr2 n _

abbrev SHatVec (a b : ℕ) : Type :=
  MvPolynomial (Fin (b + 2 + 1)) ℂ ×
    ((Fin (b + 2) → EIdx a (b + 2) ⊕ VIdx a (b + 2)) → MvPolynomial (Fin (b + 2 + 1)) ℂ)

def sHatGVec (a b : ℕ) (p n : ℤ) : Set (SHatVec a b) :=
  if p = 1 then {x | (x.1 = 0 ∨ 0 ≤ n + (((b + 2) * a : ℕ) : ℤ) ∧ x.1.IsHomogeneous (n + (((b + 2) * a : ℕ) : ℤ)).toNat) ∧ x.2 = 0}
  else if -((b + 2 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 then
    {x | x.1 = 0 ∧ (∀ f, (leftPos f).card ≠ (-p).toNat → x.2 f = 0) ∧
         (∀ f, x.2 f = 0 ∨ 0 ≤ n + p ∧ (x.2 f).IsHomogeneous (n + p).toNat) ∧
         ∀ f (s : Fin (b + 1)), x.2 (f ∘ Equiv.swap s.castSucc s.succ) =
           if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -x.2 f else x.2 f}
  else {0}

noncomputable def sHatDVec (a b : ℕ) (p : ℤ) :
    SHatVec a b →ₗ[MvPolynomial (Fin (b + 2 + 1)) ℂ] SHatVec a b :=
  if p = 0 then
    { toFun := fun x => (evalSym0 (MvPolynomial (Fin (b + 2 + 1)) ℂ) (cStd a (b + 2)) (b + 2)
        (reynoldsT (MvPolynomial (Fin (b + 2 + 1)) ℂ) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) 0 (restrictToTIdx x.2)), 0)
      map_add' := fun x y => Prod.ext (by simp [map_add]) (by simp)
      map_smul' := fun c x => Prod.ext (by simp [map_smul]) (by simp) }
  else if -((b + 2 : ℕ) : ℤ) ≤ p ∧ p < 0 then
    { toFun := fun x => (0, Matrix.mulVecLin (Mmat (L := MvPolynomial (Fin (b + 2 + 1)) ℂ)
        (E := EIdx a (b + 2)) (V := VIdx a (b + 2)) (b := b + 1) (fun v e => Wmat a (b + 2) e v)) x.2)
      map_add' := fun x y => Prod.ext (by simp) (map_add _ _ _)
      map_smul' := fun c x => Prod.ext (by simp) (map_smul _ _ _) }
  else 0

noncomputable def sHatFVec (a b : ℕ) (p : ℤ) :
    SHatVec a b →ₗ[MvPolynomial (Fin (b + 2 + 1)) ℂ]
      ((Fin (b + 1) → Fin ((b + 2) * a + b + 1) ⊕ Fin ((b + 2) * a + 1)) → MvPolynomial (Fin (b + 2 + 1)) ℂ) :=
  if -((b + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 then
    { toFun := fun x => symToVec (L := MvPolynomial (Fin (b + 2 + 1)) ℂ) (E := EIdx a (b + 2)) (V := VIdx a (b + 2))
        (b := b) (i := (-p).toNat)
        (contractSym (MvPolynomial (Fin (b + 2 + 1)) ℂ) (cStd a (b + 2)) (b + 1) (-p).toNat
          (reynoldsT (MvPolynomial (Fin (b + 2 + 1)) ℂ) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat (restrictToTIdx x.2)))
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun c x => by simp [map_smul] }
  else 0

noncomputable def repSHatVec (a b : ℕ) (p : ℤ) :
    GradedRep (b + 2) ((S_hat a (b + 2)).obj p)
      (ModuleCat.of (MvPolynomial (Fin (b + 2 + 1)) ℂ) (SHatVec a b)) (sHatGVec a b p) :=
  if h1 : p = 1 then
    GradedRep.ofEqBoth
      (by simp only [S_hat, h1, ↓reduceIte])
      (funext fun n => by simp only [sHatGVec, h1, ↓reduceIte])
      ({ val := fun n x => ((repRMod (((b + 2) * a : ℕ) : ℤ)).val n x, 0)
         mem := fun n x => ⟨(repRMod (((b + 2) * a : ℕ) : ℤ)).mem n x, rfl⟩
         inj := fun n x y hxy => (repRMod (((b + 2) * a : ℕ) : ℤ)).inj n (congrArg Prod.fst hxy)
         surj := fun n y hy => by
           obtain ⟨x, hx⟩ := (repRMod (((b + 2) * a : ℕ) : ℤ)).surj n y.1 hy.1
           exact ⟨x, Prod.ext hx hy.2.symm⟩
         map_zero := fun n => Prod.ext ((repRMod (((b + 2) * a : ℕ) : ℤ)).map_zero n) rfl
         map_add := fun n x y => Prod.ext ((repRMod (((b + 2) * a : ℕ) : ℤ)).map_add n x y) (add_zero 0).symm
         map_mulZ := fun k n x => Prod.ext ((repRMod (((b + 2) * a : ℕ) : ℤ)).map_mulZ k n x) (smul_zero _).symm } :
        GradedRep (b + 2) (RMod (b + 2) (((b + 2) * a : ℕ) : ℤ))
          (ModuleCat.of (MvPolynomial (Fin (b + 2 + 1)) ℂ) (SHatVec a b))
          (fun n => {x | (x.1 = 0 ∨ 0 ≤ n + (((b + 2) * a : ℕ) : ℤ) ∧ x.1.IsHomogeneous (n + (((b + 2) * a : ℕ) : ℤ)).toNat) ∧ x.2 = 0}))
  else if hr : -((b + 2 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 then
    let rv := repSymVec (m := b + 2) (b := b + 1) (EIdx a (b + 2)) (VIdx a (b + 2)) (-p).toNat p
    GradedRep.ofEqBoth
      (by simp only [S_hat, S_cpx, h1, hr, and_self, ↓reduceIte])
      (funext fun n => by simp only [sHatGVec, h1, hr, and_self, ↓reduceIte])
      ({ val := fun n x => (0, rv.val n x)
         mem := fun n x => ⟨rfl, rv.mem n x⟩
         inj := fun n x y hxy => rv.inj n (congrArg Prod.snd hxy)
         surj := fun n y hy => by
           obtain ⟨x, hx⟩ := rv.surj n y.2 hy.2
           exact ⟨x, Prod.ext hy.1.symm hx⟩
         map_zero := fun n => Prod.ext rfl (rv.map_zero n)
         map_add := fun n x y => Prod.ext (add_zero 0).symm (rv.map_add n x y)
         map_mulZ := fun k n x => Prod.ext (smul_zero _).symm (rv.map_mulZ k n x) } :
        GradedRep (b + 2) (SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat p)
          (ModuleCat.of (MvPolynomial (Fin (b + 2 + 1)) ℂ) (SHatVec a b))
          (fun n => {x | x.1 = 0 ∧ (∀ f, (leftPos f).card ≠ (-p).toNat → x.2 f = 0) ∧
            (∀ f, x.2 f = 0 ∨ 0 ≤ n + p ∧ (x.2 f).IsHomogeneous (n + p).toNat) ∧
            ∀ f (s : Fin (b + 1)), x.2 (f ∘ Equiv.swap s.castSucc s.succ) =
              if (f s.castSucc).isLeft ∧ (f s.succ).isLeft then -x.2 f else x.2 f}))
  else
    GradedRep.ofEqBoth
      (by simp only [S_hat, S_cpx, h1, hr, ↓reduceIte])
      (funext fun n => by simp only [sHatGVec, h1, hr, ↓reduceIte])
      (repZeroMod (ModuleCat.of (MvPolynomial (Fin (b + 2 + 1)) ℂ) (SHatVec a b)))

lemma repSHatVec_val_1 (a b : ℕ) (n : ℤ) (x : ((S_hat a (b + 2)).obj 1).comp n) :
    (repSHatVec a b 1).val n x =
      (((eqGradedHom (by simp only [S_hat, ↓reduceIte] : (S_hat a (b + 2)).obj 1 = RMod (b + 2) (((b + 2) * a : ℕ) : ℤ))).toFun n x).1, 0) := by
  dsimp only [repSHatVec]
  rw [dif_pos rfl, GradedRep.val_ofEqBoth]
  rfl

lemma repSHatVec_val_rg (a b : ℕ) (p : ℤ) (hr : -((b + 2 : ℕ) : ℤ) ≤ p ∧ p ≤ 0) (n : ℤ)
    (x : ((S_hat a (b + 2)).obj p).comp n) :
    (repSHatVec a b p).val n x =
      (0, symToVec (L := MvPolynomial (Fin (b + 2 + 1)) ℂ) (E := EIdx a (b + 2)) (V := VIdx a (b + 2))
        (b := b + 1) (i := (-p).toNat)
        ((repSymMod (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat p).val n
          ((eqGradedHom (by simp only [S_hat, S_cpx, show p ≠ 1 by omega, hr, and_self, ↓reduceIte] :
            (S_hat a (b + 2)).obj p = SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat p)).toFun n x))) := by
  dsimp only [repSHatVec]
  rw [dif_neg (by omega), dif_pos hr, GradedRep.val_ofEqBoth]
  rfl

lemma repSHatVec_val_out (a b : ℕ) (p : ℤ) (h1 : p ≠ 1) (hr : ¬ (-((b + 2 : ℕ) : ℤ) ≤ p ∧ p ≤ 0)) (n : ℤ)
    (x : ((S_hat a (b + 2)).obj p).comp n) :
    (repSHatVec a b p).val n x = 0 := by
  dsimp only [repSHatVec]
  rw [dif_neg h1, dif_neg hr, GradedRep.val_ofEqBoth]
  rfl

lemma repSHatVec_d (a b : ℕ) (p : ℤ) (n : ℤ) (x : ((S_hat a (b + 2)).obj p).comp n) :
    (repSHatVec a b (p + 1)).val n (((S_hat a (b + 2)).d p).toFun n x) =
      sHatDVec a b p ((repSHatVec a b p).val n x) := by
  by_cases h0 : p = 0
  · subst h0
    change (repSHatVec a b 1).val n (((S_hat a (b + 2)).d 0).toFun n x) = sHatDVec a b 0 ((repSHatVec a b 0).val n x)
    rw [repSHatVec_val_1 a b n, repSHatVec_val_rg a b 0 (by omega) n]
    dsimp only [sHatDVec]; rw [if_pos rfl]
    refine Prod.ext ?_ rfl
    change _ = evalSym0 (MvPolynomial (Fin (b + 2 + 1)) ℂ) (cStd a (b + 2)) (b + 2)
      (reynoldsT _ _ _ (b + 2) 0 (restrictToTIdx (symToVec _)))
    rw [restrictToTIdx_symToVec, reynoldsT_incl]
    have hd0 : (S_hat a (b + 2)).d 0 =
        (eqGradedHom (by simp only [S_hat, show (0 : ℤ) + 1 = 1 by omega, ↓reduceIte] :
          RMod (b + 2) (((b + 2) * a : ℕ) : ℤ) = (S_hat a (b + 2)).obj (0 + 1))).comp
          ((evalSym0Graded a (b + 2) (b + 2)).comp
            (eqGradedHom (by simp only [S_hat, S_cpx, show (0 : ℤ) ≠ 1 by omega, show -((b + 2 : ℕ) : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 by omega, and_self, ↓reduceIte, neg_zero, Int.toNat_zero] : (S_hat a (b + 2)).obj 0 = SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) 0 0))) := by
      simp only [S_hat, ↓reduceDIte]
    rw [hd0]
    simp only [GradedHom.comp, LinearMap.comp_apply, eqGradedHom_comp_apply, eqGradedHom_rfl_apply]
    rfl
  · by_cases hlt : -((b + 2 : ℕ) : ℤ) ≤ p ∧ p < 0
    · have hr1 : -((b + 2 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 := ⟨hlt.1, le_of_lt hlt.2⟩
      have hr2 : -((b + 2 : ℕ) : ℤ) ≤ p + 1 ∧ p + 1 ≤ 0 := ⟨by omega, by omega⟩
      rw [repSHatVec_val_rg a b (p + 1) hr2 n, repSHatVec_val_rg a b p hr1 n]
      dsimp only [sHatDVec]; rw [if_neg h0, if_pos hlt]
      refine Prod.ext rfl ?_
      set i₀ : ℕ := (-(p + 1)).toNat
      have hi1 : (-p).toNat = i₀ + 1 := by omega
      have hdp0 : (S_hat a (b + 2)).d p =
          (eqGradedHom (by simp only [S_hat, show p + 1 ≠ 1 by omega, ↓reduceIte])).comp
            (((S_cpx a (b + 2) (b + 2)).d p).comp (eqGradedHom (by simp only [S_hat, show p ≠ 1 by omega, ↓reduceIte]))) := by
        simp only [S_hat, h0, show p ≠ 1 by omega, ↓reduceDIte]
      have hdp := S_cpx_d_eq (a := a) (b := b + 2) (r := b + 2) (r' := b + 2) (i := i₀) rfl hlt rfl
        (by simp only [S_cpx, hr1, and_self, ↓reduceIte]; exact SymGraded_congr hi1 (by omega))
        (by simp only [S_cpx, hr2, and_self, ↓reduceIte]; exact SymGraded_congr rfl (by omega))
      rw [hdp0, hdp]
      simp only [GradedHom.comp, LinearMap.comp_apply, eqGradedHom_comp_apply]
      have hCast : ∀ {i₁ : ℕ} (hi : i₁ = i₀ + 1) {t₁ : ℤ} (ht : t₁ = -(i₁ : ℤ))
          (y : (SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) i₁ t₁).comp n),
          symToVec (L := MvPolynomial (Fin (b + 2 + 1)) ℂ) (E := EIdx a (b + 2)) (V := VIdx a (b + 2)) (b := b + 1) (i := i₀)
            ((repSymMod (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) i₀ (p + 1)).val n
              ((eqGradedHom (SymGraded_congr rfl (by omega : -(i₀ : ℤ) = p + 1))).toFun n
                ((diffSymGraded a (b + 2) (b + 2) i₀).toFun n
                  ((eqGradedHom (SymGraded_congr hi (by omega : t₁ = -((i₀ + 1 : ℕ) : ℤ)))).toFun n y)))) =
          Matrix.mulVecLin (Mmat (L := MvPolynomial (Fin (b + 2 + 1)) ℂ) (E := EIdx a (b + 2)) (V := VIdx a (b + 2)) (b := b + 1) (fun v e => Wmat a (b + 2) e v))
            (symToVec (L := MvPolynomial (Fin (b + 2 + 1)) ℂ) (E := EIdx a (b + 2)) (V := VIdx a (b + 2)) (b := b + 1) (i := i₁)
              ((repSymMod (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) i₁ t₁).val n y)) := by
        intro i₁ hi t₁ ht y
        subst hi; subst ht
        rw [Mmat_mulVec_symToVec]
        congr 1; apply Subtype.ext; funext g
        rw [eqGradedHom_rfl_apply]
        have h2 : ∀ (t' : ℤ) (ht' : -(i₀ : ℤ) = t')
            (z : (SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) i₀ (-(i₀ : ℤ))).comp n),
            ((repSymMod (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) i₀ t').val n
              ((eqGradedHom (SymGraded_congr rfl ht')).toFun n z)).1 g = (z.1 g).1 := by
          intro t' ht' z; subst ht'; rfl
        exact h2 (p + 1) (by omega) _
      have hA := hCast hi1 (by omega : p = -((-p).toNat : ℤ))
        ((eqGradedHom (by simp only [S_hat, S_cpx, show p ≠ 1 by omega, hr1, and_self, ↓reduceIte] :
          (S_hat a (b + 2)).obj p = SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat p)).toFun n x)
      change _ = Matrix.mulVecLin (Mmat (L := MvPolynomial (Fin (b + 2 + 1)) ℂ) (E := EIdx a (b + 2)) (V := VIdx a (b + 2)) (b := b + 1) (fun v e => Wmat a (b + 2) e v))
        (symToVec _)
      rw [eqGradedHom_comp_apply, eqGradedHom_comp_apply, eqGradedHom_comp_apply]
      have hA' := hA
      rw [eqGradedHom_comp_apply] at hA'
      exact hA'
    · have hds : sHatDVec a b p = 0 := by
        dsimp only [sHatDVec]
        rw [if_neg h0, if_neg hlt]
      rw [hds, LinearMap.zero_apply]
      by_cases h1 : p = 1
      · subst h1
        exact repSHatVec_val_out a b (1 + 1) (by omega) (by omega) n _
      · have hdp0 : (S_hat a (b + 2)).d p =
            (eqGradedHom (by simp only [S_hat, show p + 1 ≠ 1 by omega, ↓reduceIte])).comp
              (((S_cpx a (b + 2) (b + 2)).d p).comp (eqGradedHom (by simp only [S_hat, h1, ↓reduceIte]))) := by
          simp only [S_hat, h0, h1, ↓reduceDIte]
        rw [hdp0]
        simp only [GradedHom.comp, LinearMap.comp_apply]
        rw [S_cpx_d_zero_apply hlt, map_zero, (repSHatVec a b (p + 1)).map_zero]

lemma repSHatVec_f (a b : ℕ) (p : ℤ) (hp : p ≤ 0) (n : ℤ) (x : ((S_cpx a (b + 2) (b + 2)).obj p).comp n) :
    (repShiftS a b p).val n (((prop36Map a (b + 2) (by omega)).f p).toFun n x) =
      sHatFVec a b p ((repSHatVec a b p).val n
        ((eqGradedHom (by simp only [S_hat, show p ≠ 1 by omega, ↓reduceIte] : (S_cpx a (b + 2) (b + 2)).obj p = (S_hat a (b + 2)).obj p)).toFun n x)) := by
  by_cases hr : -(b + 1 : ℤ) ≤ p ∧ p ≤ 0
  · have hrm : -((b + 2 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 := ⟨by omega, hr.2⟩
    have hr1 : -((b + 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 := by omega
    have hsf_val : ∀ v : SHatVec a b, sHatFVec a b p v =
        symToVec (L := MvPolynomial (Fin (b + 2 + 1)) ℂ) (E := EIdx a (b + 2)) (V := VIdx a (b + 2))
          (b := b) (i := (-p).toNat)
          (contractSym (MvPolynomial (Fin (b + 2 + 1)) ℂ) (cStd a (b + 2)) (b + 1) (-p).toNat
            (reynoldsT (MvPolynomial (Fin (b + 2 + 1)) ℂ) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat (restrictToTIdx v.2))) := by
      intro v; dsimp only [sHatFVec]; rw [if_pos hr1]; rfl
    rw [repShiftS_val_eq a b p hr n, repSHatVec_val_rg a b p hrm n, hsf_val]
    rw [restrictToTIdx_symToVec, reynoldsT_incl]
    have hfp : (prop36Map a (b + 2) (by omega)).f p =
        (eqGradedHom (by
          simp only [shiftCpx, S_cpx, show -((b + 2 - 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceIte]
          exact congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr rfl (by omega)))).comp
          ((contractSymGraded a (b + 2) (b + 1) (-p).toNat).comp
            (eqGradedHom (by
              simp only [S_cpx, hrm, and_self, ↓reduceIte]
              exact SymGraded_congr₃ rfl rfl (by omega)))) := by
      simp only [prop36Map, show -((b + 2 - 1 : ℕ) : ℤ) ≤ p ∧ p ≤ 0 by omega, and_self, ↓reduceDIte]; rfl
    rw [hfp]
    simp only [GradedHom.comp, LinearMap.comp_apply, eqGradedHom_comp_apply]
    congr 1; apply Subtype.ext; funext g
    have hCast : ∀ {t : ℤ} (ht : t = -((-p).toNat : ℤ))
        (y : (SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat t).comp n),
        ((repSymMod (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 1) (-p).toNat t).val (n + a)
          ((eqGradedHom (congrArg (fun X => shiftGraded X (a : ℤ)) (SymGraded_congr rfl ht.symm))).toFun n
            ((contractSymGraded a (b + 2) (b + 1) (-p).toNat).toFun n
              ((eqGradedHom (SymGraded_congr₃ rfl rfl ht)).toFun n y)))).1 g =
        (contractSym (MvPolynomial (Fin (b + 2 + 1)) ℂ) (cStd a (b + 2)) (b + 1) (-p).toNat
          ((repSymMod (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat t).val n y)).1 g := by
      intro t ht y; subst ht; rfl
    have hA := hCast (by omega : p = -((-p).toNat : ℤ))
      ((eqGradedHom (by simp only [S_cpx, hrm, and_self, ↓reduceIte] :
        (S_cpx a (b + 2) (b + 2)).obj p = SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat p)).toFun n x)
    have heq_in : (eqGradedHom (by simp only [S_cpx, hrm, and_self, ↓reduceIte]; exact SymGraded_congr₃ rfl rfl (by omega : p = -((-p).toNat : ℤ)))).toFun n x =
        (eqGradedHom (SymGraded_congr₃ rfl rfl (by omega : p = -((-p).toNat : ℤ)))).toFun n
          ((eqGradedHom (by simp only [S_cpx, hrm, and_self, ↓reduceIte] :
            (S_cpx a (b + 2) (b + 2)).obj p = SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat p)).toFun n x) := by
      rw [eqGradedHom_comp_apply]
    have hR : (eqGradedHom (by simp only [S_hat, S_cpx, show p ≠ 1 by omega, hrm, and_self, ↓reduceIte] :
        (S_hat a (b + 2)).obj p = SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat p)).toFun n
          ((eqGradedHom (by simp only [S_hat, show p ≠ 1 by omega, ↓reduceIte] :
            (S_cpx a (b + 2) (b + 2)).obj p = (S_hat a (b + 2)).obj p)).toFun n x) =
        (eqGradedHom (by simp only [S_cpx, hrm, and_self, ↓reduceIte] :
          (S_cpx a (b + 2) (b + 2)).obj p = SymGraded (b + 2) (EIdx a (b + 2)) (VIdx a (b + 2)) (b + 2) (-p).toNat p)).toFun n x := by
      rw [eqGradedHom_comp_apply]
    rw [heq_in, hR]
    exact hA
  · rw [repShiftS_val_zero a b p hr n]
    have hsf : sHatFVec a b p = 0 := by dsimp only [sHatFVec]; rw [if_neg (by omega)]
    rw [hsf, LinearMap.zero_apply]

end H2Bridge


end MO181518

theorem OMA.solution : OMA.R_mo_181518_R1_H2_R1.H2 := by
  intro a b ha m K R H I gS dS
  have hdS_eq : dS = Matrix.mulVecLin (MO181518.Mmat (L := R) (E := MO181518.EIdx a (b + 2))
      (V := MO181518.VIdx a (b + 2)) (b := b) (fun v e => MO181518.Wmat a (b + 2) e v)) := by
    dsimp only [dS]; rw [MO181518.Mmat_Wmat_eq a b]; rfl
  have hgS_eq : gS = MO181518.gSDef a b := rfl
  refine ⟨fun _ => ModuleCat.of R (MO181518.SHatVec a b), MO181518.sHatGVec a b,
    MO181518.sHatDVec a b, MO181518.sHatFVec a b, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: differential, d^2=0, vanishing for p > 1, chain map f
    intro p n x hx
    obtain ⟨x₀, rfl⟩ := (MO181518.repSHatVec a b p).surj n x hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← MO181518.repSHatVec_d]; exact (MO181518.repSHatVec a b (p + 1)).mem n _
    · rw [← MO181518.repSHatVec_d, ← MO181518.repSHatVec_d, (MO181518.S_hat a (b + 2)).d_comp_d,
          (MO181518.repSHatVec a b (p + 1 + 1)).map_zero]
    · intro hp1; exact MO181518.repSHatVec_val_out a b p (by omega) (by omega) n x₀
    · rw [hgS_eq]
      by_cases hp0 : p ≤ 0
      · have hEq : (MO181518.S_cpx a (b + 2) (b + 2)).obj p = (MO181518.S_hat a (b + 2)).obj p :=
          by simp only [MO181518.S_hat, show p ≠ 1 by omega, ↓reduceIte]
        let x₀' := (MO181518.eqGradedHom hEq.symm).toFun n x₀
        have hx' : (MO181518.eqGradedHom hEq).toFun n x₀' = x₀ := by
          simp [x₀', MO181518.eqGradedHom_comp_apply, MO181518.eqGradedHom_rfl_apply]
        rw [← hx', ← MO181518.repSHatVec_f a b p hp0 n x₀']
        exact (MO181518.repShiftS a b p).mem n _
      · have hsf : MO181518.sHatFVec a b p = 0 := by dsimp only [MO181518.sHatFVec]; rw [if_neg (by omega)]
        rw [hsf, LinearMap.zero_apply]
        simp only [MO181518.gSDef, show ¬ (-(b + 1 : ℤ) ≤ p ∧ p ≤ 0) by omega, ↓reduceIte, Set.mem_singleton_iff]
    · rw [hdS_eq]
      by_cases hp0 : p ≤ 0
      · have hEq : (MO181518.S_cpx a (b + 2) (b + 2)).obj p = (MO181518.S_hat a (b + 2)).obj p :=
          by simp only [MO181518.S_hat, show p ≠ 1 by omega, ↓reduceIte]
        let x₀' := (MO181518.eqGradedHom hEq.symm).toFun n x₀
        have hx' : (MO181518.eqGradedHom hEq).toFun n x₀' = x₀ := by
          simp [x₀', MO181518.eqGradedHom_comp_apply, MO181518.eqGradedHom_rfl_apply]
        have hcomm := (MO181518.prop36Map a (b + 2) (by omega)).comm p n x₀'
        rw [← hx', ← MO181518.repSHatVec_f a b p hp0 n x₀', ← MO181518.repShiftS_d a b p n]
        change (MO181518.repShiftS a b (p + 1)).val n (((MO181518.shiftCpx (MO181518.S_cpx a (b + 2) (b + 2 - 1)) (a : ℤ)).d p).toFun n
          (((MO181518.prop36Map a (b + 2) (by omega)).f p).toFun n x₀')) = _
        rw [hcomm]
        by_cases hp1 : p + 1 ≤ 0
        · rw [MO181518.repSHatVec_f a b (p + 1) hp1 n, ← MO181518.repSHatVec_d]
          congr 1
          have hd : (MO181518.S_hat a (b + 2)).d p =
              (MO181518.eqGradedHom (by simp only [MO181518.S_hat, show p + 1 ≠ 1 by omega, ↓reduceIte])).comp
                (((MO181518.S_cpx a (b + 2) (b + 2)).d p).comp (MO181518.eqGradedHom hEq.symm)) := by
            simp only [MO181518.S_hat, show p ≠ 0 by omega, show p ≠ 1 by omega, ↓reduceDIte]
          rw [hd]
          simp only [MO181518.GradedHom.comp, LinearMap.comp_apply, MO181518.eqGradedHom_comp_apply,
            MO181518.eqGradedHom_rfl_apply]
        · rw [MO181518.repShiftS_val_zero a b (p + 1) (by omega)]
          have hsf : MO181518.sHatFVec a b (p + 1) = 0 := by dsimp only [MO181518.sHatFVec]; rw [if_neg (by omega)]
          rw [hsf, LinearMap.zero_apply]
      · have hsf1 : MO181518.sHatFVec a b p = 0 := by dsimp only [MO181518.sHatFVec]; rw [if_neg (by omega)]
        have hsf2 : MO181518.sHatFVec a b (p + 1) = 0 := by dsimp only [MO181518.sHatFVec]; rw [if_neg (by omega)]
        rw [hsf1, hsf2, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · -- Part 2: EQ at p <= -2 and Exact at p = -1, 0
    intro k
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · rw [hgS_eq, hdS_eq]
      have hEq : ∀ q ≤ 0, (MO181518.S_cpx a (b + 2) (b + 2)).obj q = (MO181518.S_hat a (b + 2)).obj q :=
        fun q hq => by simp only [MO181518.S_hat, show q ≠ 1 by omega, ↓reduceIte]
      let repS : ∀ q ≤ 0, MO181518.GradedRep (b + 2) ((MO181518.S_cpx a (b + 2) (b + 2)).obj q)
          (ModuleCat.of R (MO181518.SHatVec a b)) (MO181518.sHatGVec a b q) :=
        fun q hq => MO181518.GradedRep.ofEq (hEq q hq) (MO181518.repSHatVec a b q)
      have hdS_rep : ∀ q (hq : q + 1 ≤ 0) n x,
          (repS (q + 1) hq).val n (((MO181518.S_cpx a (b + 2) (b + 2)).d q).toFun n x) =
            MO181518.sHatDVec a b q ((repS q (by omega)).val n x) := by
        intro q hq n x
        dsimp only [repS]
        rw [MO181518.GradedRep.val_ofEq, MO181518.GradedRep.val_ofEq, ← MO181518.repSHatVec_d]
        congr 1
        have hd : (MO181518.S_hat a (b + 2)).d q =
            (MO181518.eqGradedHom (hEq (q + 1) hq)).comp
              (((MO181518.S_cpx a (b + 2) (b + 2)).d q).comp (MO181518.eqGradedHom (hEq q (by omega)).symm)) := by
          simp only [MO181518.S_hat, show q ≠ 0 by omega, show q ≠ 1 by omega, ↓reduceDIte]
        rw [hd]
        simp only [MO181518.GradedHom.comp, LinearMap.comp_apply, MO181518.eqGradedHom_comp_apply,
          MO181518.eqGradedHom_rfl_apply]
      exact MO181518.EQ_of_isQisTrip (MO181518.prop36Map a (b + 2) (by omega)) p k
        (repS p (by omega)) (repS (p + 1) (by omega)) (repS (p + 1 + 1) (by omega))
        (MO181518.repShiftS a b p) (MO181518.repShiftS a b (p + 1)) (MO181518.repShiftS a b (p + 1 + 1))
        (MO181518.sHatDVec a b p) (MO181518.sHatDVec a b (p + 1))
        _ _ (MO181518.sHatFVec a b (p + 1))
        (hdS_rep p (by omega)) (hdS_rep (p + 1) (by omega))
        (MO181518.repShiftS_d a b p) (MO181518.repShiftS_d a b (p + 1))
        (fun n x => by dsimp only [repS]; rw [MO181518.GradedRep.val_ofEq]; exact MO181518.repSHatVec_f a b (p + 1) (by omega) n x)
        (MO181518.isQisTrip_of_isLocalQis_extCpxHom (MO181518.prop36Map a (b + 2) (by omega)) _
          (MO181518.isLocalQis_prop36_ext ha (by omega)) k p hp)
    · exact MO181518.Exact_of_locExact p k
        (MO181518.repSHatVec a b p) (MO181518.repSHatVec a b (p + 1)) (MO181518.repSHatVec a b (p + 1 + 1))
        (MO181518.sHatDVec a b p) (MO181518.sHatDVec a b (p + 1))
        (MO181518.repSHatVec_d a b p) (MO181518.repSHatVec_d a b (p + 1))
        (MO181518.locExact_of_isLocalQis_right (MO181518.sHatMap a (b + 2)) (MO181518.isLocalQis_sHatMap ha (by omega)) k p
          (MO181518.locExact_extCpx (MO181518.S_cpx a (b + 2) (b + 2)) k p hp))
  · -- Part 3: Ret for S_hat
    intro p
    by_cases h1 : p = 1
    · refine ⟨1, (((b + 2) * a : ℕ) : ℤ), by omega,
        { toFun := fun x _ => x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
        { toFun := fun y => (y 0, 0), map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm,
          map_smul' := fun _ _ => Prod.ext rfl (smul_zero _).symm }, ?_, ?_⟩
      · intro n x hx
        simp only [MO181518.sHatGVec, h1, ↓reduceIte, Set.mem_setOf_eq] at hx
        exact ⟨Prod.ext rfl hx.2.symm, fun _ => hx.1⟩
      · intro n y hy
        simp only [MO181518.sHatGVec, h1, ↓reduceIte, Set.mem_setOf_eq]
        exact ⟨hy 0, rfl⟩
    · by_cases hr : -((b + 2 : ℕ) : ℤ) ≤ p ∧ p ≤ 0
      · obtain ⟨ι, iL, rL, hi, hrL⟩ := MO181518.retSymMod (m := b + 2) (MO181518.EIdx a (b + 2)) (MO181518.VIdx a (b + 2)) (b + 2) (-p).toNat p
        let i' : MO181518.SHatVec a b →ₗ[R] Fin ι → R :=
          { toFun := fun x => iL (MO181518.reynoldsT R (MO181518.EIdx a (b + 2)) (MO181518.VIdx a (b + 2)) (b + 2) (-p).toNat (MO181518.restrictToTIdx x.2))
            map_add' := fun _ _ => by simp [map_add]
            map_smul' := fun _ _ => by simp [map_smul] }
        let r' : (Fin ι → R) →ₗ[R] MO181518.SHatVec a b :=
          { toFun := fun y => (0, MO181518.symToVec (L := R) (E := MO181518.EIdx a (b + 2)) (V := MO181518.VIdx a (b + 2)) (b := b + 1) (i := (-p).toNat) (rL y))
            map_add' := fun _ _ => Prod.ext (add_zero 0).symm (by simp [map_add])
            map_smul' := fun _ _ => Prod.ext (smul_zero _).symm (by simp [map_smul]) }
        refine ⟨ι, p, hr.1, i', r', ?_, ?_⟩
        · intro n x hx
          simp only [MO181518.sHatGVec, h1, hr, and_self, ↓reduceIte, Set.mem_setOf_eq] at hx
          obtain ⟨u, hu⟩ := (MO181518.vec_mem_SL_iff x.2).mp ⟨hx.2.1, hx.2.2.2⟩
          have hu_h : ∀ f, H (n + p) (u.1 f) := fun f => by
            have h := hx.2.2.1 f.1; rw [← hu] at h; dsimp [MO181518.symToVec] at h; rwa [dif_pos f.2] at h
          have hi_eq : i' x = iL u := by
            dsimp [i']; rw [← hu, MO181518.restrictToTIdx_symToVec, MO181518.reynoldsT_incl]
          rw [hi_eq]
          refine ⟨?_, (hi n u hu_h).2⟩
          dsimp [r']; rw [(hi n u hu_h).1, hu]; exact Prod.ext hx.1.symm rfl
        · intro n y hy
          simp only [MO181518.sHatGVec, h1, hr, and_self, ↓reduceIte, Set.mem_setOf_eq]
          have hsl := MO181518.symToVec_mem_SL (rL y)
          refine ⟨rfl, hsl.1, fun f => ?_, hsl.2⟩
          change (if h : (MO181518.leftPos f).card = (-p).toNat then (rL y).1 ⟨f, h⟩ else 0) = 0 ∨
            0 ≤ n + p ∧ (if h : (MO181518.leftPos f).card = (-p).toNat then (rL y).1 ⟨f, h⟩ else 0).IsHomogeneous (n + p).toNat
          split_ifs with h
          · exact hrL n y hy ⟨f, h⟩
          · exact Or.inl rfl
      · refine ⟨0, 0, by omega, 0, 0, ?_, ?_⟩
        · intro n x hx
          simp only [MO181518.sHatGVec, h1, hr, ↓reduceIte, Set.mem_singleton_iff] at hx
          exact ⟨by simp [hx], fun j => Fin.elim0 j⟩
        · intro n y _; simp only [MO181518.sHatGVec, h1, hr, ↓reduceIte, LinearMap.zero_apply, Set.mem_singleton_iff]
  · -- Part 4: negative degree 0 vanishing
    intro p hp x hx
    obtain ⟨x₀, rfl⟩ := (MO181518.repSHatVec a b p).surj 0 x hx
    rw [(MO181518.sHat_neg_comp0_subsingleton a (b + 2) p hp).elim x₀ 0, (MO181518.repSHatVec a b p).map_zero]
  · -- Part 5: psiStd injectivity
    intro hinj0 P hP h0
    have hinj : Function.Injective (((MO181518.S_hat a (b + 2)).d 0).toFun 0) := by
      intro x₁ x₂ hx
      have hdiff : ((MO181518.S_hat a (b + 2)).d 0).toFun 0 (x₁ - x₂) = 0 := by rw [map_sub, hx, sub_self]
      have hv0 : MO181518.sHatDVec a b 0 ((MO181518.repSHatVec a b 0).val 0 (x₁ - x₂)) = 0 := by
        rw [← MO181518.repSHatVec_d, hdiff, (MO181518.repSHatVec a b (0 + 1)).map_zero]
      have hx0 : (MO181518.repSHatVec a b 0).val 0 (x₁ - x₂) = (MO181518.repSHatVec a b 0).val 0 0 := by
        rw [(MO181518.repSHatVec a b 0).map_zero]
        exact hinj0 _ ((MO181518.repSHatVec a b 0).mem 0 (x₁ - x₂)) hv0
      exact sub_eq_zero.mp ((MO181518.repSHatVec a b 0).inj 0 hx0)
    exact MO181518.psiStd_inj_of_sHat_d0_inj a (b + 2) hinj P hP h0
