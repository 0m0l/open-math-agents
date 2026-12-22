import OMAReductions.R_mo_181518_R1_H2_R1

open scoped BigOperators
open MvPolynomial

namespace MO181518

/-!
# Module 2: Graded Polynomial Modules and Čech Hypercohomology on `ℙ^b`

Purely algebraic Čech cohomology over the `(b + 1)` standard coordinate localizations of
`R = ℂ[z_0, …, z_b]`:
1. `GradedMod b` and `GradedHom` (`RMod b k`, twists, finite products, kernels, cokernels).
2. Degree-0 direct-limit localizations `Loc0 M I`, restrictions `locRes`, and propagation of
   quasi-isomorphisms from singletons `{k}` to arbitrary `I ∋ k`.
3. Standard Čech complex `Cech M q` and Laurent-monomial computation of `H^*(Č(RMod b k))`
   for `k ≥ -b` (`H^{>0} = 0`, `H^0 ≅ Homog b k`, and total acyclicity for `-b ≤ k ≤ -1`).
4. Total complex `Tot C` of any complex `C : GradedCpx b`, proving:
   - `tot_qis_of_isLocalQis`: local quasi-isomorphisms at every `{k}` induce isomorphisms on `H^*(Tot)`.
   - `totAcyclicAt_of_rows_acyclic`: row-acyclic complexes have `H^*(Tot) = 0`.
   - `ker_d0_eq_bot_of_totAcyclicAt_neg_one`: for complexes with `IsCechAcyclicPos` rows and
     `(C.obj p).comp 0` subsingleton for `p < 0`, `TotAcyclicAt C (-1)` implies `Injective ((C.d 0).toFun 0)`.
-/

section HomogPoly

/-- Degree-`m` homogeneous polynomials in `b + 1` variables (equal to `⊥` when `m < 0`). -/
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

/-- Cast between equal `Homog` degrees without `Eq.rec` on `LinearMap`. -/
def castHomog {b : ℕ} {m₁ m₂ : ℤ} (h : m₁ = m₂) : Homog b m₁ →ₗ[ℂ] Homog b m₂ where
  toFun p := ⟨p.1, h ▸ p.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplication by `X k` as a linear map `Homog b m →ₗ[ℂ] Homog b (m + 1)`. -/
noncomputable def homogMulZ (b : ℕ) (k : Fin (b + 1)) (m : ℤ) :
    Homog b m →ₗ[ℂ] Homog b (m + 1) where
  toFun p := ⟨MvPolynomial.X k * p.1, X_mul_mem_Homog k p.2⟩
  map_add' p q := Subtype.ext (mul_add _ p.1 q.1)
  map_smul' c p := Subtype.ext (by
    change MvPolynomial.X k * (c • p.1) = c • (MvPolynomial.X k * p.1)
    rw [mul_smul_comm])

end HomogPoly

section GradedModules

/-- A `ℤ`-graded `ℂ[z_0, …, z_b]`-module in `Type`. -/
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

/-- Cast linear isomorphism between equal graded degrees. -/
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

/-- Degree-0 morphism of graded `ℂ[z_0, …, z_b]`-modules. -/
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

def add {b : ℕ} {M N : GradedMod b} (f g : GradedHom M N) : GradedHom M N where
  toFun n := f.toFun n + g.toFun n
  comm_mulZ k n x := by
    simp only [LinearMap.add_apply, map_add, f.comm_mulZ, g.comm_mulZ]

def neg {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) : GradedHom M N where
  toFun n := -f.toFun n
  comm_mulZ k n x := by
    simp only [LinearMap.neg_apply, map_neg, f.comm_mulZ]

def smul {b : ℕ} {M N : GradedMod b} (c : ℂ) (f : GradedHom M N) : GradedHom M N where
  toFun n := c • f.toFun n
  comm_mulZ k n x := by
    simp only [LinearMap.smul_apply, map_smul, f.comm_mulZ]

lemma comm_castComp {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) {n₁ n₂ : ℤ} (h : n₁ = n₂)
    (x : M.comp n₁) :
    f.toFun n₂ (castComp M h x) = castComp N h (f.toFun n₁ x) := by
  subst h; rfl

end GradedHom

/-- The twisted free polynomial module `R(k)`. -/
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

/-- The zero graded module. -/
def zeroGraded (b : ℕ) : GradedMod b where
  comp _ := PUnit
  addCommGroup _ := inferInstance
  module _ := inferInstance
  mulZ _ _ := 0
  mulZ_comm _ _ _ _ := rfl

/-- Twist `M(k)` with `M(k)_n = M_{n + k}`. -/
def shiftGraded {b : ℕ} (M : GradedMod b) (k : ℤ) : GradedMod b where
  comp n := M.comp (n + k)
  addCommGroup n := M.addCommGroup (n + k)
  module n := M.module (n + k)
  mulZ j n := (castComp M (by omega)).comp (M.mulZ j (n + k))
  mulZ_comm i j n x := by
    simp only [LinearMap.comp_apply, castComp_mulZ, castComp_trans]
    rw [M.mulZ_comm i j (n + k) x]

/-- Shift a `GradedHom` by `k`. -/
def shiftHom {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) (k : ℤ) :
    GradedHom (shiftGraded M k) (shiftGraded N k) where
  toFun n := f.toFun (n + k)
  comm_mulZ j n x := by
    change f.toFun ((n + 1) + k) (castComp M (by omega) (M.mulZ j (n + k) x)) =
      castComp N (by omega) (N.mulZ j (n + k) (f.toFun (n + k) x))
    rw [f.comm_castComp]
    exact congrArg (castComp N _) (f.comm_mulZ j (n + k) x)

/-- Indexed product of graded modules. -/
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

/-- Kernel of a `GradedHom`. -/
def kerGraded {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) : GradedMod b where
  comp n := LinearMap.ker (f.toFun n)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  mulZ k n :=
    { toFun := fun x => ⟨M.mulZ k n x.1, by
        rw [LinearMap.mem_ker, f.comm_mulZ, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun c x => Subtype.ext (map_smul _ _ _) }
  mulZ_comm i j n x := Subtype.ext (M.mulZ_comm i j n x.1)

def kerIncl {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) : GradedHom (kerGraded f) M where
  toFun n := (LinearMap.ker (f.toFun n)).subtype
  comm_mulZ _ _ _ := rfl

/-- Cokernel of a `GradedHom`. -/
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

/-- Iterated multiplication by a list of variables `z_{k_1} ⋯ z_{k_r}`. -/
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

lemma mulList_perm {b : ℕ} (M : GradedMod b) {l₁ l₂ : List (Fin (b + 1))} (hp : l₁.Perm l₂)
    (n : ℤ) (x : M.comp n) :
    mulList M l₁ n x = castComp M (by rw [hp.length_eq]) (mulList M l₂ n x) := by
  induction hp with
  | nil => rfl
  | cons k h ih =>
    simp only [mulList, LinearMap.comp_apply, ih, castComp_mulZ, castComp_trans]
  | swap j i l =>
    simp only [mulList, LinearMap.comp_apply, castComp_mulZ, castComp_trans]
    rw [M.mulZ_comm i j (n + l.length)]
  | trans h₁ h₂ ih₁ ih₂ =>
    rw [ih₁, ih₂, castComp_trans]

lemma mulList_eq_of_eq {b : ℕ} (M : GradedMod b) {l₁ l₂ : List (Fin (b + 1))} (h : l₁ = l₂)
    (n : ℤ) (x : M.comp n) :
    mulList M l₁ n x = castComp M (by rw [h]) (mulList M l₂ n x) := by
  subst h; rfl

/-- Canonical sorted list of elements of `I : Finset (Fin (b + 1))`. -/
def listOf {b : ℕ} (I : Finset (Fin (b + 1))) : List (Fin (b + 1)) :=
  I.sort (· ≤ ·)

lemma length_listOf {b : ℕ} (I : Finset (Fin (b + 1))) : (listOf I).length = I.card :=
  Finset.length_sort _

/-- Repeat a list `t` times. -/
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

lemma listOf_perm_sdiff_append {b : ℕ} {I J : Finset (Fin (b + 1))} (hIJ : I ⊆ J) :
    (listOf J).Perm (listOf (J \ I) ++ listOf I) := by
  have hnd1 : (listOf J).Nodup := Finset.sort_nodup _ _
  have hnd2 : (listOf (J \ I) ++ listOf I).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.sort_nodup _ _, Finset.sort_nodup _ _, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [listOf, Finset.mem_sort] at ha hb
    exact (Finset.mem_sdiff.mp ha).2 hb
  rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
  intro a
  simp only [listOf, List.mem_append, Finset.mem_sort, Finset.mem_sdiff]
  constructor
  · intro ha
    by_cases hI : a ∈ I
    · right; exact hI
    · left; exact ⟨ha, hI⟩
  · rintro (⟨ha, _⟩ | ha)
    · exact ha
    · exact hIJ ha

lemma repList_perm_of_perm {α : Type*} (t : ℕ) {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    (repList t l₁).Perm (repList t l₂) := by
  induction t with
  | zero => exact List.Perm.refl _
  | succ t ih => exact h.append ih

lemma repList_append_perm {α : Type*} (t : ℕ) (l₁ l₂ : List α) :
    (repList t (l₁ ++ l₂)).Perm (repList t l₁ ++ repList t l₂) := by
  induction t with
  | zero => exact List.Perm.refl _
  | succ t ih =>
    dsimp [repList]
    have h1 : ((l₁ ++ l₂) ++ repList t (l₁ ++ l₂)).Perm
        ((l₁ ++ l₂) ++ (repList t l₁ ++ repList t l₂)) := (List.Perm.refl _).append ih
    have h2 : (l₁ ++ l₂) ++ (repList t l₁ ++ repList t l₂) =
        l₁ ++ ((l₂ ++ repList t l₁) ++ repList t l₂) := by simp [List.append_assoc]
    have h3 : (l₁ ++ ((l₂ ++ repList t l₁) ++ repList t l₂)).Perm
        (l₁ ++ ((repList t l₁ ++ l₂) ++ repList t l₂)) :=
      (List.Perm.refl _).append (List.perm_append_comm.append (List.Perm.refl _))
    have h4 : l₁ ++ ((repList t l₁ ++ l₂) ++ repList t l₂) =
        (l₁ ++ repList t l₁) ++ (l₂ ++ repList t l₂) := by simp [List.append_assoc]
    exact h1.trans (h2 ▸ h3.trans (h4 ▸ List.Perm.refl _))

/-- Step map `M_{t₁ |I|} → M_{N |I|}` multiplying by `z_I^{N - t₁}` for `t₁ ≤ N`. -/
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

/-- Pre-localization pairs `⟨t, x⟩` representing `x / z_I^t`. -/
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

/-- Degree-0 localization `M_{(z_I)} = (M[1/z_I])_0`. -/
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

/-- Functoriality of `Loc0` on `GradedHom`. -/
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

lemma locMap_zero {b : ℕ} (M N : GradedMod b) (I : Finset (Fin (b + 1))) :
    locMap (GradedHom.zero M N) I = 0 := by
  ext x
  induction x using Quotient.inductionOn' with | h a =>
  change locMk N I a.1 0 = 0
  exact locMk_zero N I a.1

lemma locMap_subsingleton {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1)))
    (h : ∀ n, Subsingleton (M.comp n)) : Subsingleton (Loc0 M I) := by
  refine ⟨fun x y => ?_⟩
  induction x using Quotient.inductionOn' with | h a =>
  induction y using Quotient.inductionOn' with | h c =>
  change locMk M I a.1 a.2 = locMk M I c.1 c.2
  rw [locMk_eq_iff]
  exact ⟨max a.1 c.1, le_max_left _ _, le_max_right _ _, (h _).elim _ _⟩

lemma card_add_sdiff {b : ℕ} {I J : Finset (Fin (b + 1))} (hIJ : I ⊆ J) :
    I.card + (J \ I).card = J.card := by
  rw [add_comm]
  exact Finset.card_sdiff_add_card_eq_card hIJ

lemma locRes_deg_eq {b : ℕ} {I J : Finset (Fin (b + 1))} (hIJ : I ⊆ J) (t : ℕ) :
    (t : ℤ) * I.card + (repList t (listOf (J \ I))).length = (t : ℤ) * J.card := by
  rw [length_repList, length_listOf]
  have hnat : t * I.card + t * (J \ I).card = t * J.card := by
    rw [← mul_add, card_add_sdiff hIJ]
  exact_mod_cast hnat

/-- Pre-restriction map on `M.comp (t |I|) → M.comp (t |J|)` multiplying by `z_{J \ I}^t`. -/
def resComp {b : ℕ} (M : GradedMod b) {I J : Finset (Fin (b + 1))} (hIJ : I ⊆ J) (t : ℕ) :
    M.comp ((t : ℤ) * I.card) →ₗ[ℂ] M.comp ((t : ℤ) * J.card) :=
  (castComp M (locRes_deg_eq hIJ t)).comp (mulList M (repList t (listOf (J \ I))) ((t : ℤ) * I.card))

lemma locStep_resComp {b : ℕ} (M : GradedMod b) {I J : Finset (Fin (b + 1))} (hIJ : I ⊆ J)
    {t N : ℕ} (ht : t ≤ N) (x : M.comp ((t : ℤ) * I.card)) :
    locStep M J ht (resComp M hIJ t x) = resComp M hIJ N (locStep M I ht x) := by
  simp only [locStep, resComp, LinearMap.comp_apply, mulList_castComp, castComp_trans]
  have hperm :
      (repList (N - t) (listOf J) ++ repList t (listOf (J \ I))).Perm
        (repList N (listOf (J \ I)) ++ repList (N - t) (listOf I)) := by
    have h1 := (repList_perm_of_perm (N - t) (listOf_perm_sdiff_append hIJ)).append
      (List.Perm.refl (repList t (listOf (J \ I))))
    have h2 := (repList_append_perm (N - t) (listOf (J \ I)) (listOf I)).append
      (List.Perm.refl (repList t (listOf (J \ I))))
    have h3 : (repList (N - t) (listOf (J \ I)) ++ repList (N - t) (listOf I)) ++
        repList t (listOf (J \ I)) =
        repList (N - t) (listOf (J \ I)) ++
          (repList (N - t) (listOf I) ++ repList t (listOf (J \ I))) := by
      simp [List.append_assoc]
    have h4 : (repList (N - t) (listOf (J \ I)) ++
          (repList (N - t) (listOf I) ++ repList t (listOf (J \ I)))).Perm
        (repList (N - t) (listOf (J \ I)) ++
          (repList t (listOf (J \ I)) ++ repList (N - t) (listOf I))) :=
      (List.Perm.refl _).append List.perm_append_comm
    have h5 : repList (N - t) (listOf (J \ I)) ++
          (repList t (listOf (J \ I)) ++ repList (N - t) (listOf I)) =
        repList N (listOf (J \ I)) ++ repList (N - t) (listOf I) := by
      rw [← List.append_assoc, ← repList_add (N - t) t (listOf (J \ I)), Nat.sub_add_cancel ht]
    exact h1.trans (h2.trans (h3 ▸ h4.trans (h5 ▸ List.Perm.refl _)))
  have ha1 := mulList_append M (repList (N - t) (listOf J))
    (repList t (listOf (J \ I))) ((t : ℤ) * I.card) x
  have hp := mulList_perm M hperm ((t : ℤ) * I.card) x
  have ha2 := mulList_append M (repList N (listOf (J \ I)))
    (repList (N - t) (listOf I)) ((t : ℤ) * I.card) x
  have hlen1 : (t : ℤ) * I.card + (repList (N - t) (listOf J) ++ repList t (listOf (J \ I))).length =
      (N : ℤ) * J.card := by
    rw [List.length_append, length_repList, length_repList, length_listOf, length_listOf]
    have hnat : t * I.card + ((N - t) * J.card + t * (J \ I).card) = N * J.card := by
      calc t * I.card + ((N - t) * J.card + t * (J \ I).card)
          = t * (I.card + (J \ I).card) + (N - t) * J.card := by ring
        _ = t * J.card + (N - t) * J.card := by rw [card_add_sdiff hIJ]
        _ = N * J.card := by rw [← add_mul, Nat.add_sub_of_le ht]
    exact_mod_cast hnat
  have hlen2 : (t : ℤ) * I.card + (repList N (listOf (J \ I)) ++ repList (N - t) (listOf I)).length =
      (N : ℤ) * J.card := by
    rw [← hperm.length_eq]; exact hlen1
  calc
    _ = castComp M hlen1 (mulList M (repList (N - t) (listOf J) ++
          repList t (listOf (J \ I))) ((t : ℤ) * I.card) x) := by
      rw [ha1, castComp_trans]
    _ = castComp M hlen2 (mulList M (repList N (listOf (J \ I)) ++
          repList (N - t) (listOf I)) ((t : ℤ) * I.card) x) := by
      rw [hp, castComp_trans]
    _ = _ := by
      rw [ha2, castComp_trans]

/-- Restriction map `locRes M hIJ : Loc0 M I →ₗ[ℂ] Loc0 M J` for `I ⊆ J`. -/
def locRes {b : ℕ} (M : GradedMod b) {I J : Finset (Fin (b + 1))} (hIJ : I ⊆ J) :
    Loc0 M I →ₗ[ℂ] Loc0 M J where
  toFun := Quotient.lift (fun a : PreLoc M I => locMk M J a.1 (resComp M hIJ a.1 a.2))
    (fun a₁ a₂ ⟨N, h₁, h₂, hh⟩ => by
      rw [locMk_eq_iff]
      exact ⟨N, h₁, h₂, by rw [locStep_resComp, locStep_resComp, hh]⟩)
  map_add' x y := by
    induction x using Quotient.inductionOn' with | h a =>
    induction y using Quotient.inductionOn' with | h c =>
    let t := max a.1 c.1
    change Quotient.lift _ _ (locMk M I a.1 a.2 + locMk M I c.1 c.2) =
      Quotient.lift _ _ (locMk M I a.1 a.2) + Quotient.lift _ _ (locMk M I c.1 c.2)
    rw [← locMk_step M I (le_max_left a.1 c.1), ← locMk_step M I (le_max_right a.1 c.1),
        locMk_add_same]
    change locMk M J t _ = locMk M J t _ + locMk M J t _
    rw [locMk_add_same, map_add]
  map_smul' c x := by
    induction x using Quotient.inductionOn' with | h a =>
    change locMk M J a.1 _ = c • locMk M J a.1 _
    rw [locMk_smul, map_smul]

lemma locRes_locMk {b : ℕ} (M : GradedMod b) {I J : Finset (Fin (b + 1))} (hIJ : I ⊆ J)
    (t : ℕ) (x : M.comp ((t : ℤ) * I.card)) :
    locRes M hIJ (locMk M I t x) = locMk M J t (resComp M hIJ t x) := rfl

lemma locRes_refl {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) :
    locRes M (Finset.Subset.refl I) = LinearMap.id := by
  ext x
  induction x using Quotient.inductionOn' with | h a =>
  change locMk M I a.1 (resComp M (Finset.Subset.refl I) a.1 a.2) = locMk M I a.1 a.2
  congr 1
  dsimp [resComp]
  have hnil : repList a.1 (listOf (I \ I)) = [] := by
    have h0 : listOf (I \ I) = [] := by simp [listOf]
    rw [h0]
    induction a.1 with
    | zero => rfl
    | succ t ih => simp [repList, ih]
  rw [mulList_eq_of_eq M hnil, mulList, castComp_trans, castComp_trans, castComp_self]

lemma locRes_comp {b : ℕ} (M : GradedMod b) {I J K : Finset (Fin (b + 1))}
    (hIJ : I ⊆ J) (hJK : J ⊆ K) :
    (locRes M hJK).comp (locRes M hIJ) = locRes M (hIJ.trans hJK) := by
  ext x
  induction x using Quotient.inductionOn' with | h a =>
  change locMk M K a.1 (resComp M hJK a.1 (resComp M hIJ a.1 a.2)) =
    locMk M K a.1 (resComp M (hIJ.trans hJK) a.1 a.2)
  congr 1
  simp only [resComp, LinearMap.comp_apply, mulList_castComp, castComp_trans]
  have hperm1 : (listOf (K \ I)).Perm (listOf (K \ J) ++ listOf (J \ I)) := by
    have hsub : J \ I ⊆ K \ I := fun z hz =>
      Finset.mem_sdiff.mpr ⟨hJK (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩
    have hsdiff : (K \ I) \ (J \ I) = K \ J := by
      ext z; simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hk, hi⟩, hnot⟩
        exact ⟨hk, fun hj => hnot ⟨hj, hi⟩⟩
      · rintro ⟨hk, hj⟩
        exact ⟨⟨hk, fun hi => hj (hIJ hi)⟩, fun h => hj h.1⟩
    have := listOf_perm_sdiff_append hsub
    rwa [hsdiff] at this
  have hperm : (repList a.1 (listOf (K \ J)) ++ repList a.1 (listOf (J \ I))).Perm
      (repList a.1 (listOf (K \ I))) :=
    ((repList_perm_of_perm a.1 hperm1).trans (repList_append_perm a.1 _ _)).symm
  have happ := mulList_append M (repList a.1 (listOf (K \ J)))
    (repList a.1 (listOf (J \ I))) ((a.1 : ℤ) * I.card) a.2
  have hmp := mulList_perm M hperm ((a.1 : ℤ) * I.card) a.2
  have hlen : (a.1 : ℤ) * I.card + (repList a.1 (listOf (K \ J)) ++ repList a.1 (listOf (J \ I))).length =
      (a.1 : ℤ) * K.card := by
    rw [hperm.length_eq]; exact locRes_deg_eq (hIJ.trans hJK) a.1
  calc
    _ = castComp M hlen (mulList M (repList a.1 (listOf (K \ J)) ++
          repList a.1 (listOf (J \ I))) ((a.1 : ℤ) * I.card) a.2) := by
      rw [happ, castComp_trans]
    _ = _ := by
      rw [hmp, castComp_trans]

lemma locRes_natural {b : ℕ} {M N : GradedMod b} (f : GradedHom M N)
    {I J : Finset (Fin (b + 1))} (hIJ : I ⊆ J) :
    (locMap f J).comp (locRes M hIJ) = (locRes N hIJ).comp (locMap f I) := by
  ext x
  induction x using Quotient.inductionOn' with | h a =>
  change locMk N J a.1 (f.toFun _ (resComp M hIJ a.1 a.2)) =
    locMk N J a.1 (resComp N hIJ a.1 (f.toFun _ a.2))
  congr 1
  simp only [resComp, LinearMap.comp_apply]
  rw [f.comm_castComp, mulList_comm_hom]

lemma invU_deg_eq {b : ℕ} (I : Finset (Fin (b + 1))) (k : Fin (b + 1)) (s t : ℕ) :
    (s : ℤ) * I.card + (repList (t * I.card) [k]).length = ((s + t : ℕ) : ℤ) * I.card := by
  rw [length_repList]
  simp only [List.length_singleton, mul_one]
  push_cast; ring

/-- Pre-`invU` linear map `M_{s |I|} → M_{(s + t) |I|}` multiplying by `z_k^{t |I|}`. -/
def invUComp {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) (k : Fin (b + 1)) (s t : ℕ) :
    M.comp ((s : ℤ) * I.card) →ₗ[ℂ] M.comp (((s + t : ℕ) : ℤ) * I.card) :=
  (castComp M (invU_deg_eq I k s t)).comp
    (mulList M (repList (t * I.card) [k]) ((s : ℤ) * I.card))

lemma locStep_invUComp {b : ℕ} (M : GradedMod b) (I : Finset (Fin (b + 1))) (k : Fin (b + 1))
    {s N : ℕ} (hs : s ≤ N) (t : ℕ) (x : M.comp ((s : ℤ) * I.card)) :
    locStep M I (Nat.add_le_add_right hs t) (invUComp M I k s t x) =
      invUComp M I k N t (locStep M I hs x) := by
  simp only [locStep, invUComp, LinearMap.comp_apply, mulList_castComp, castComp_trans]
  have hsub : N + t - (s + t) = N - s := by omega
  have heq_l : repList (N + t - (s + t)) (listOf I) = repList (N - s) (listOf I) := by rw [hsub]
  have ha1 := mulList_append M (repList (N + t - (s + t)) (listOf I))
    (repList (t * I.card) [k]) ((s : ℤ) * I.card) x
  have hperm : (repList (N + t - (s + t)) (listOf I) ++ repList (t * I.card) [k]).Perm
      (repList (t * I.card) [k] ++ repList (N - s) (listOf I)) := by
    rw [heq_l]; exact List.perm_append_comm
  have hp := mulList_perm M hperm ((s : ℤ) * I.card) x
  have ha2 := mulList_append M (repList (t * I.card) [k])
    (repList (N - s) (listOf I)) ((s : ℤ) * I.card) x
  have hlen1 : (s : ℤ) * I.card + (repList (N + t - (s + t)) (listOf I) ++ repList (t * I.card) [k]).length =
      (((N + t : ℕ) : ℤ) * I.card) := by
    rw [List.length_append, length_repList, length_repList, length_listOf, List.length_singleton,
        mul_one, hsub]
    have hnat : s * I.card + ((N - s) * I.card + t * I.card) = (N + t) * I.card := by
      calc s * I.card + ((N - s) * I.card + t * I.card)
          = (s + (N - s) + t) * I.card := by ring
        _ = (N + t) * I.card := by rw [Nat.add_sub_of_le hs]
    exact_mod_cast hnat
  have hlen2 : (s : ℤ) * I.card + (repList (t * I.card) [k] ++ repList (N - s) (listOf I)).length =
      (((N + t : ℕ) : ℤ) * I.card) := by
    rw [← hperm.length_eq]; exact hlen1
  calc
    _ = castComp M hlen1 (mulList M (repList (N + t - (s + t)) (listOf I) ++
          repList (t * I.card) [k]) ((s : ℤ) * I.card) x) := by
      rw [ha1, castComp_trans]
    _ = castComp M hlen2 (mulList M (repList (t * I.card) [k] ++
          repList (N - s) (listOf I)) ((s : ℤ) * I.card) x) := by
      rw [hp, castComp_trans]
    _ = _ := by
      rw [ha2, castComp_trans]

/-- The key degree-0 automorphism `invU M hk t : Loc0 M I →ₗ[ℂ] Loc0 M I` sending
`x / z_I^s ↦ (z_k^{t |I|} x) / z_I^{s + t}`, inverting `locRes {k} ⊆ I` on level `t |I|`. -/
def invU {b : ℕ} (M : GradedMod b) {I : Finset (Fin (b + 1))} {k : Fin (b + 1)}
    (_hk : k ∈ I) (t : ℕ) : Loc0 M I →ₗ[ℂ] Loc0 M I where
  toFun := Quotient.lift (fun a : PreLoc M I => locMk M I (a.1 + t) (invUComp M I k a.1 t a.2))
    (fun a₁ a₂ ⟨N, h₁, h₂, hh⟩ => by
      rw [locMk_eq_iff]
      exact ⟨N + t, Nat.add_le_add_right h₁ t, Nat.add_le_add_right h₂ t, by
        rw [locStep_invUComp M I k h₁ t a₁.2, locStep_invUComp M I k h₂ t a₂.2, hh]⟩)
  map_add' x y := by
    induction x using Quotient.inductionOn' with | h a =>
    induction y using Quotient.inductionOn' with | h c =>
    let s := max a.1 c.1
    change Quotient.lift _ _ (locMk M I a.1 a.2 + locMk M I c.1 c.2) =
      Quotient.lift _ _ (locMk M I a.1 a.2) + Quotient.lift _ _ (locMk M I c.1 c.2)
    rw [← locMk_step M I (le_max_left a.1 c.1), ← locMk_step M I (le_max_right a.1 c.1),
        locMk_add_same]
    change locMk M I (s + t) _ = locMk M I (s + t) _ + locMk M I (s + t) _
    rw [locMk_add_same, map_add]
  map_smul' c x := by
    induction x using Quotient.inductionOn' with | h a =>
    change locMk M I (a.1 + t) _ = c • locMk M I (a.1 + t) _
    rw [locMk_smul, map_smul]

lemma invU_natural {b : ℕ} {M N : GradedMod b} (f : GradedHom M N)
    {I : Finset (Fin (b + 1))} {k : Fin (b + 1)} (hk : k ∈ I) (t : ℕ) :
    (locMap f I).comp (invU M hk t) = (invU N hk t).comp (locMap f I) := by
  ext x
  induction x using Quotient.inductionOn' with | h a =>
  change locMk N I (a.1 + t) (f.toFun _ (invUComp M I k a.1 t a.2)) =
    locMk N I (a.1 + t) (invUComp N I k a.1 t (f.toFun _ a.2))
  congr 1
  simp only [invUComp, LinearMap.comp_apply]
  rw [f.comm_castComp, mulList_comm_hom]

lemma invU_locRes_singleton {b : ℕ} (M : GradedMod b) {I : Finset (Fin (b + 1))}
    {k : Fin (b + 1)} (hk : k ∈ I) (t : ℕ) (x : M.comp ((t : ℤ) * I.card)) :
    invU M hk t (locRes M (Finset.singleton_subset_iff.mpr hk)
      (locMk M {k} (t * I.card) (castComp M (by simp) x))) = locMk M I t x := by
  have hsub : {k} ⊆ I := Finset.singleton_subset_iff.mpr hk
  change locMk M I (t * I.card + t) (invUComp M I k (t * I.card) t
    (resComp M hsub (t * I.card) (castComp M (by simp) x))) = locMk M I t x
  rw [locMk_eq_iff]
  refine ⟨t * I.card + t, le_rfl, Nat.le_add_left t (t * I.card), ?_⟩
  rw [locStep_refl]
  simp only [invUComp, resComp, locStep, LinearMap.comp_apply, mulList_castComp, castComp_trans]
  have hsub_eq : t * I.card + t - t = t * I.card := Nat.add_sub_cancel _ _
  have hlist_k : listOf ({k} : Finset (Fin (b + 1))) = [k] := by simp [listOf]
  have hpermI : (listOf I).Perm (listOf (I \ {k}) ++ [k]) := by
    simpa [hlist_k] using listOf_perm_sdiff_append hsub
  have hperm : (repList (t * I.card) [k] ++ repList (t * I.card) (listOf (I \ {k}))).Perm
      (repList (t * I.card + t - t) (listOf I)) := by
    rw [hsub_eq]
    exact (List.perm_append_comm.trans (repList_append_perm (t * I.card) _ _).symm).trans
      (repList_perm_of_perm (t * I.card) hpermI.symm)
  have h1 := mulList_append M (repList (t * I.card) [k])
    (repList (t * I.card) (listOf (I \ {k}))) ((t : ℤ) * I.card) x
  have h2 := mulList_perm M hperm ((t : ℤ) * I.card) x
  have hlen : (t : ℤ) * I.card + (repList (t * I.card) [k] ++ repList (t * I.card) (listOf (I \ {k}))).length =
      (((t * I.card + t : ℕ) : ℤ) * I.card) := by
    rw [hperm.length_eq, hsub_eq, length_repList, length_listOf]
    have hnat : t * I.card + t * I.card * I.card = (t * I.card + t) * I.card := by ring
    exact_mod_cast hnat
  calc
    _ = castComp M hlen (mulList M (repList (t * I.card) [k] ++
          repList (t * I.card) (listOf (I \ {k}))) ((t : ℤ) * I.card) x) := by
      rw [h1, castComp_trans]
    _ = _ := by
      rw [h2, castComp_trans]

end Localization

section CechComplex

/-- Index set of `(q + 1)`-element subsets of `Fin (b + 1)` with `0 ≤ q`. Empty if `q < 0` or `q > b`. -/
abbrev CechIdx (b : ℕ) (q : ℤ) := { I : Finset (Fin (b + 1)) // 0 ≤ q ∧ (I.card : ℤ) = q + 1 }

/-- The `q`-th Čech cochain group `Č^q(M) = ∏_{|I| = q + 1} M_{(z_I)}`. -/
abbrev Cech {b : ℕ} (M : GradedMod b) (q : ℤ) : Type :=
  ∀ I : CechIdx b q, Loc0 M I.1

lemma card_erase_int {α : Type*} [DecidableEq α] {S : Finset α} {a : α} (ha : a ∈ S) {n : ℤ}
    (hn : (S.card : ℤ) = n + 1) : ((S.erase a).card : ℤ) = n := by
  have hc := Finset.card_erase_of_mem ha
  have hpos : 0 < S.card := Finset.Nonempty.card_pos ⟨a, ha⟩
  omega

lemma card_insert_erase_int {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∉ S.erase a) {n : ℤ} (hn : (S.card : ℤ) = n) :
    ((insert b (S.erase a)).card : ℤ) = n := by
  rw [Finset.card_insert_of_notMem hb, Finset.card_erase_of_mem ha]
  have hpos : 0 < S.card := Finset.Nonempty.card_pos ⟨a, ha⟩
  omega

lemma locRes_apply_eq {b : ℕ} (M : GradedMod b) {q : ℤ} (α : Cech M q)
    {K : Finset (Fin (b + 1))} {I₁ I₂ : CechIdx b q} (hI : I₁.1 = I₂.1)
    (h₁ : I₁.1 ⊆ K) (h₂ : I₂.1 ⊆ K) :
    locRes M h₁ (α I₁) = locRes M h₂ (α I₂) := by
  have : I₁ = I₂ := Subtype.ext hI
  subst this
  rfl

lemma cech_subsingleton_of_lt {b : ℕ} (M : GradedMod b) {q : ℤ} (hq : q < 0) :
    Subsingleton (Cech M q) :=
  ⟨fun _ _ => funext fun I => (not_le_of_gt hq I.2.1).elim⟩

lemma cech_subsingleton_of_gt {b : ℕ} (M : GradedMod b) {q : ℤ} (hq : (b : ℤ) < q) :
    Subsingleton (Cech M q) := by
  refine ⟨fun α β => funext fun I => ?_⟩
  exfalso
  have hle : I.1.card ≤ b + 1 := by
    calc I.1.card ≤ (Finset.univ : Finset (Fin (b + 1))).card := Finset.card_le_univ _
    _ = b + 1 := Fintype.card_fin (b + 1)
  have hle' : (I.1.card : ℤ) ≤ (b : ℤ) + 1 := by exact_mod_cast hle
  have := I.2.2
  omega

/-- Simplicial sign `(-1)^{#{x ∈ I | x < j}}`. -/
def cechSign {b : ℕ} (I : Finset (Fin (b + 1))) (j : Fin (b + 1)) : ℂ :=
  (-1 : ℂ) ^ (I.filter (fun x => x < j)).card

lemma cechSign_erase_comm {b : ℕ} (K : Finset (Fin (b + 1))) {i j : Fin (b + 1)}
    (hi : i ∈ K) (hj : j ∈ K) (hne : i ≠ j) :
    cechSign (K.erase i) i * cechSign ((K.erase i).erase j) j +
    cechSign (K.erase j) j * cechSign ((K.erase j).erase i) i = 0 := by
  have hlt_case : ∀ {a c : Fin (b + 1)}, a ∈ K → c ∈ K → a < c →
      cechSign (K.erase a) a * cechSign ((K.erase a).erase c) c +
      cechSign (K.erase c) c * cechSign ((K.erase c).erase a) a = 0 := by
    intro a c ha hc hac
    have h1 : ((K.erase a).filter (fun x => x < a)) = ((K.erase c).erase a).filter (fun x => x < a) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hxa, hxK⟩, hlt⟩
        exact ⟨⟨hxa, ne_of_lt (lt_trans hlt hac), hxK⟩, hlt⟩
      · rintro ⟨⟨hxa, _, hxK⟩, hlt⟩
        exact ⟨⟨hxa, hxK⟩, hlt⟩
    have h2 : (K.erase c).filter (fun x => x < c) =
        insert a (((K.erase a).erase c).filter (fun x => x < c)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hxc, hxK⟩, hlt⟩
        by_cases hxa : x = a
        · left; exact hxa
        · right; exact ⟨⟨hxc, hxa, hxK⟩, hlt⟩
      · rintro (rfl | ⟨⟨hxc, _, hxK⟩, hlt⟩)
        · exact ⟨⟨ne_of_lt hac, ha⟩, hac⟩
        · exact ⟨⟨hxc, hxK⟩, hlt⟩
    have hna : a ∉ ((K.erase a).erase c).filter (fun x => x < c) := by simp
    have hc2 : ((K.erase c).filter (fun x => x < c)).card =
        (((K.erase a).erase c).filter (fun x => x < c)).card + 1 := by
      rw [h2, Finset.card_insert_of_notMem hna]
    dsimp [cechSign]
    rw [h1, hc2, pow_succ]
    ring
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hlt_case hi hj hij
  · rw [add_comm]
    exact hlt_case hj hi hji

/-- The Čech differential `d_Č : Č^q(M) →ₗ[ℂ] Č^{q+1}(M)`. -/
def cechDiff {b : ℕ} (M : GradedMod b) (q : ℤ) : Cech M q →ₗ[ℂ] Cech M (q + 1) where
  toFun α J := if hq : 0 ≤ q then
    ∑ j : J.1,
      cechSign (J.1.erase j.1) j.1 •
        locRes M (Finset.erase_subset j.1 J.1)
          (α ⟨J.1.erase j.1, hq, card_erase_int j.2 J.2.2⟩)
    else 0
  map_add' α β := by
    funext J
    by_cases hq : 0 ≤ q
    · simp only [Pi.add_apply, dif_pos hq, map_add, smul_add, Finset.sum_add_distrib]
    · simp only [Pi.add_apply, dif_neg hq, add_zero]
  map_smul' c α := by
    funext J
    by_cases hq : 0 ≤ q
    · simp only [Pi.smul_apply, dif_pos hq, map_smul, smul_comm _ c, Finset.smul_sum, RingHom.id_apply]
    · simp only [Pi.smul_apply, dif_neg hq, smul_zero, RingHom.id_apply]

lemma cechDiff_apply {b : ℕ} (M : GradedMod b) {q : ℤ} (hq : 0 ≤ q) (α : Cech M q)
    (J : CechIdx b (q + 1)) :
    cechDiff M q α J = ∑ j : J.1,
      cechSign (J.1.erase j.1) j.1 •
        locRes M (Finset.erase_subset j.1 J.1)
          (α ⟨J.1.erase j.1, hq, card_erase_int j.2 J.2.2⟩) := by
  change (if hq' : 0 ≤ q then _ else 0) = _
  rw [dif_pos hq]

lemma cechDiff_eq_zero_of_neg {b : ℕ} (M : GradedMod b) {q : ℤ} (hq : q < 0) (α : Cech M q) :
    cechDiff M q α = 0 := by
  funext J
  change (if hq' : 0 ≤ q then _ else 0) = 0
  rw [dif_neg (not_le_of_gt hq)]

lemma cechDiff_comp_cechDiff {b : ℕ} (M : GradedMod b) (q : ℤ) (α : Cech M q) :
    cechDiff M (q + 1) (cechDiff M q α) = 0 := by
  by_cases hq : 0 ≤ q
  · have hq1 : 0 ≤ q + 1 := by omega
    funext K
    rw [cechDiff_apply M hq1]
    simp_rw [cechDiff_apply M hq, map_sum, map_smul, Finset.smul_sum, smul_smul]
    let F : Fin (b + 1) → Fin (b + 1) → Loc0 M K.1 := fun i j =>
      if h : i ∈ K.1 ∧ j ∈ K.1 ∧ i ≠ j then
        (cechSign (K.1.erase i) i * cechSign ((K.1.erase i).erase j) j) •
          locRes M ((Finset.erase_subset j (K.1.erase i)).trans (Finset.erase_subset i K.1))
            (α ⟨(K.1.erase i).erase j, hq,
              card_erase_int (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩) (card_erase_int h.1 K.2.2)⟩)
      else 0
    have hrew : ∀ i : K.1,
        (∑ j : (K.1.erase i.1),
          (cechSign (K.1.erase i.1) i.1 * cechSign ((K.1.erase i.1).erase j.1) j.1) •
            locRes M (Finset.erase_subset i.1 K.1)
              (locRes M (Finset.erase_subset j.1 (K.1.erase i.1))
                (α ⟨(K.1.erase i.1).erase j.1, hq,
                  card_erase_int j.2 (card_erase_int i.2 K.2.2)⟩))) =
        ∑ j ∈ K.1.erase i.1, F i.1 j := by
      intro i
      rw [← Finset.sum_coe_sort (K.1.erase i.1) (fun j => F i.1 j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hjK : j.1 ∈ K.1 := Finset.mem_of_mem_erase j.2
      have hne : i.1 ≠ j.1 := (Finset.ne_of_mem_erase j.2).symm
      have hcond : i.1 ∈ K.1 ∧ j.1 ∈ K.1 ∧ i.1 ≠ j.1 := ⟨i.2, hjK, hne⟩
      dsimp only [F]
      rw [dif_pos hcond]
      congr 1
      exact DFunLike.congr_fun (locRes_comp M (Finset.erase_subset j.1 (K.1.erase i.1))
        (Finset.erase_subset i.1 K.1)) _
    have hsum_eq : (∑ i : K.1, ∑ j : (K.1.erase i.1),
        (cechSign (K.1.erase i.1) i.1 * cechSign ((K.1.erase i.1).erase j.1) j.1) •
          locRes M (Finset.erase_subset i.1 K.1)
            (locRes M (Finset.erase_subset j.1 (K.1.erase i.1))
              (α ⟨(K.1.erase i.1).erase j.1, hq,
                card_erase_int j.2 (card_erase_int i.2 K.2.2)⟩))) =
        ∑ i ∈ K.1, ∑ j ∈ K.1, F i j := by
      rw [← Finset.sum_coe_sort K.1 (fun i => ∑ j ∈ K.1, F i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hrew i, ← Finset.add_sum_erase _ _ i.2]
      have hdiag : F i.1 i.1 = 0 := by simp [F]
      rw [hdiag, zero_add]
    rw [hsum_eq]
    have hanti : ∀ i j, F i j + F j i = 0 := by
      intro i j
      by_cases h : i ∈ K.1 ∧ j ∈ K.1 ∧ i ≠ j
      · have h' : j ∈ K.1 ∧ i ∈ K.1 ∧ j ≠ i := ⟨h.2.1, h.1, h.2.2.symm⟩
        dsimp only [F]
        rw [dif_pos h, dif_pos h']
        have her : (K.1.erase i).erase j = (K.1.erase j).erase i := Finset.erase_right_comm
        have hterm := locRes_apply_eq M α (K := K.1)
          (I₁ := ⟨(K.1.erase i).erase j, hq,
            card_erase_int (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩) (card_erase_int h.1 K.2.2)⟩)
          (I₂ := ⟨(K.1.erase j).erase i, hq,
            card_erase_int (Finset.mem_erase.mpr ⟨h.2.2, h.1⟩) (card_erase_int h.2.1 K.2.2)⟩)
          her ((Finset.erase_subset j (K.1.erase i)).trans (Finset.erase_subset i K.1))
          ((Finset.erase_subset i (K.1.erase j)).trans (Finset.erase_subset j K.1))
        rw [hterm, ← add_smul, cechSign_erase_comm K.1 h.1 h.2.1 h.2.2, zero_smul]
      · have h' : ¬ (j ∈ K.1 ∧ i ∈ K.1 ∧ j ≠ i) := fun ⟨hj, hi, hne⟩ => h ⟨hi, hj, hne.symm⟩
        simp [F, h, h']
    have h2 : (2 : ℂ) • (∑ i ∈ K.1, ∑ j ∈ K.1, F i j) = 0 := by
      rw [two_smul]
      conv_rhs =>
        rw [show (0 : Loc0 M K.1) = ∑ i ∈ K.1, ∑ j ∈ K.1, (F i j + F j i) by simp [hanti]]
      simp only [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    calc
      ∑ i ∈ K.1, ∑ j ∈ K.1, F i j
          = (2 : ℂ)⁻¹ • ((2 : ℂ) • ∑ i ∈ K.1, ∑ j ∈ K.1, F i j) := by
            rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      _ = 0 := by rw [h2, smul_zero]
  · rw [cechDiff_eq_zero_of_neg M (lt_of_not_ge hq), map_zero]

/-- Functoriality of `Cech` on `GradedHom`. -/
def cechMap {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) (q : ℤ) :
    Cech M q →ₗ[ℂ] Cech N q where
  toFun α I := locMap f I.1 (α I)
  map_add' _ _ := by funext I; exact map_add _ _ _
  map_smul' c α := by funext I; exact map_smul (locMap f I.1) c (α I)

lemma cechMap_comm_diff {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) (q : ℤ) (α : Cech M q) :
    cechDiff N q (cechMap f q α) = cechMap f (q + 1) (cechDiff M q α) := by
  by_cases hq : 0 ≤ q
  · funext J
    change cechDiff N q (cechMap f q α) J = locMap f J.1 (cechDiff M q α J)
    rw [cechDiff_apply N hq, cechDiff_apply M hq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    congr 1
    exact (DFunLike.congr_fun (locRes_natural f (Finset.erase_subset j.1 J.1)) _).symm
  · rw [cechDiff_eq_zero_of_neg N (lt_of_not_ge hq),
        cechDiff_eq_zero_of_neg M (lt_of_not_ge hq), map_zero]

/-- Global-to-Čech augmentation `M_0 → Č^0(M)`. -/
def cechAug {b : ℕ} (M : GradedMod b) : M.comp 0 →ₗ[ℂ] Cech M 0 where
  toFun x I := locMk M I.1 0 (castComp M (by simp) x)
  map_add' x y := by
    funext I
    simp only [Pi.add_apply, map_add, locMk_add_same]
  map_smul' c x := by
    funext I
    simp only [Pi.smul_apply, map_smul, locMk_smul, RingHom.id_apply]

lemma cechDiff_comp_cechAug {b : ℕ} (M : GradedMod b) (x : M.comp 0) :
    cechDiff M 0 (cechAug M x) = 0 := by
  funext J
  have hcard : J.1.card = 2 := by have := J.2.2; omega
  obtain ⟨u, v, huv, hJeq⟩ := Finset.card_eq_two.mp hcard
  have hsum2 : ∀ a c : Fin (b + 1), a < c → J.1 = {a, c} →
      (cechDiff M 0 (cechAug M x)) J = 0 := by
    intro a c hac hJ
    rw [cechDiff_apply M le_rfl]
    change (∑ j : J.1, cechSign (J.1.erase j.1) j.1 •
        locRes M (Finset.erase_subset j.1 J.1)
          (locMk M (J.1.erase j.1) 0 (castComp M (by simp) x))) = 0
    have haJ : a ∈ J.1 := by rw [hJ]; simp
    have hcJ : c ∈ J.1 := by rw [hJ]; simp
    have hpair : (Finset.univ : Finset J.1) = {⟨a, haJ⟩, ⟨c, hcJ⟩} := by
      ext ⟨z, hz⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      rw [hJ] at hz
      simpa using hz
    rw [hpair, Finset.sum_pair (by intro h; exact ne_of_lt hac (congrArg Subtype.val h))]
    have hs1 : cechSign (J.1.erase a) a = 1 := by
      dsimp [cechSign]
      have hf : (J.1.erase a).filter (fun z => z < a) = ∅ := by
        ext z; rw [hJ]; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and, not_lt]
        rintro ⟨hza, rfl | rfl⟩
        · exact absurd rfl hza
        · exact le_of_lt hac
      rw [hf]; simp
    have hs2 : cechSign (J.1.erase c) c = -1 := by
      dsimp [cechSign]
      have hf : (J.1.erase c).filter (fun z => z < c) = {a} := by
        ext z; rw [hJ]; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hzc, rfl | rfl⟩, _⟩
          · rfl
          · exact absurd rfl hzc
        · rintro rfl; exact ⟨⟨ne_of_lt hac, Or.inl rfl⟩, hac⟩
      rw [hf]; simp
    have hres : ∀ z (hz : z ∈ J.1),
        locRes M (Finset.erase_subset z J.1)
          (locMk M (J.1.erase z) 0 (castComp M (by simp) x)) =
        locMk M J.1 0 (castComp M (by simp) x) := by
      intro z _
      rw [locRes_locMk]
      congr 1
      rw [resComp, LinearMap.comp_apply]
      have hm : mulList M (repList 0 (listOf (J.1 \ J.1.erase z)))
          (((0 : ℕ) : ℤ) * (J.1.erase z).card) (castComp M (by simp) x) =
          castComp M (by simp [repList] :
            ((0 : ℕ) : ℤ) * (J.1.erase z).card =
            ((0 : ℕ) : ℤ) * (J.1.erase z).card + (repList 0 (listOf (J.1 \ J.1.erase z))).length)
            (castComp M (by simp) x) := rfl
      rw [hm, castComp_trans, castComp_trans]
    rw [hs1, hs2, hres a haJ, hres c hcJ, one_smul, neg_one_smul, add_neg_cancel]
  rcases lt_or_gt_of_ne huv with h | h
  · exact hsum2 u v h hJeq
  · exact hsum2 v u h (by rw [hJeq, Finset.pair_comm])

lemma cechAug_natural {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) (x : M.comp 0) :
    cechMap f 0 (cechAug M x) = cechAug N (f.toFun 0 x) := by
  funext I
  change locMk N I.1 0 (f.toFun _ (castComp M (by simp) x)) = locMk N I.1 0 (castComp N (by simp) (f.toFun 0 x))
  rw [f.comm_castComp]

end CechComplex

section RModCechCohomology

/-- Exponent shift corresponding to multiplying by `l` on `Fin (b + 1) → ℤ`. -/
def listExp {b : ℕ} : List (Fin (b + 1)) → (Fin (b + 1) → ℤ)
  | [] => 0
  | k :: l => Pi.single k 1 + listExp l

lemma listExp_append {b : ℕ} (l₁ l₂ : List (Fin (b + 1))) :
    listExp (l₁ ++ l₂) = listExp l₁ + listExp l₂ := by
  induction l₁ with
  | nil => simp [listExp]
  | cons k l₁ ih => simp [listExp, ih, add_assoc]

lemma listExp_repList {b : ℕ} (t : ℕ) (l : List (Fin (b + 1))) :
    listExp (repList t l) = (t : ℤ) • listExp l := by
  induction t with
  | zero => simp [repList, listExp]
  | succ t ih => simp [repList, listExp_append, ih, add_smul, add_comm]

lemma listExp_listOf {b : ℕ} (I : Finset (Fin (b + 1))) (i : Fin (b + 1)) :
    listExp (listOf I) i = if i ∈ I then 1 else 0 := by
  have h : ∀ (l : List (Fin (b + 1))), l.Nodup →
      listExp l i = if i ∈ l then 1 else 0 := by
    intro l hnd
    induction l with
    | nil => simp [listExp]
    | cons k l ih =>
      rw [List.nodup_cons] at hnd
      simp only [listExp, Pi.add_apply, ih hnd.2, List.mem_cons]
      by_cases hik : i = k
      · subst hik; simp [hnd.1]
      · simp [hik]
  rw [h (listOf I) (Finset.sort_nodup _ _)]
  simp [listOf]

lemma finsupp_symm_apply {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (Finsupp.equivFunOnFinite.symm f) i = f i := rfl

/-- Action of `mulList (RMod b k) l` on polynomial coefficients: shifts exponents by `listExp l`. -/
lemma coeff_mulList_RMod {b : ℕ} (k : ℤ) (l : List (Fin (b + 1))) (n : ℤ)
    (p : (RMod b k).comp n) (s : Fin (b + 1) →₀ ℕ) :
    coeff s (mulList (RMod b k) l n p).1 =
      if ∀ i, listExp l i ≤ (s i : ℤ) then
        coeff (Finsupp.equivFunOnFinite.symm fun i => ((s i : ℤ) - listExp l i).toNat) p.1
      else 0 := by
  have hnonneg : ∀ (l : List (Fin (b + 1))) (i : Fin (b + 1)), 0 ≤ listExp l i := by
    intro l i
    induction l with
    | nil => simp [listExp]
    | cons j l ih =>
      simp only [listExp, Pi.add_apply, Pi.single_apply]
      split_ifs <;> omega
  induction l generalizing s with
  | nil =>
    simp only [mulList, listExp, Pi.zero_apply, Int.natCast_nonneg, implies_true, ↓reduceIte,
      sub_zero, Int.toNat_natCast, castComp_RMod_val]
    congr 1
    ext i; rfl
  | cons j l ih =>
    simp only [mulList, LinearMap.comp_apply, castComp_RMod_val, RMod_mulZ_val]
    rw [MvPolynomial.coeff_X_mul']
    by_cases hj : j ∈ s.support
    · rw [if_pos hj, ih (s - Finsupp.single j 1)]
      have hsj : 1 ≤ s j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
      have hiff : (∀ i, listExp l i ≤ ((s - Finsupp.single j (1 : ℕ)) i : ℤ)) ↔
          (∀ i, listExp (j :: l) i ≤ (s i : ℤ)) := by
        refine forall_congr' fun i => ?_
        simp only [listExp, Pi.add_apply, Pi.single_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; omega
        · simp only [hij, Ne.symm hij, ↓reduceIte, zero_add, Nat.sub_zero]
      by_cases hle' : ∀ i, listExp (j :: l) i ≤ (s i : ℤ)
      · rw [if_pos (hiff.mpr hle'), if_pos hle']
        congr 1
        ext i
        simp only [finsupp_symm_apply, Finsupp.tsub_apply, Finsupp.single_apply, listExp,
          Pi.add_apply, Pi.single_apply]
        by_cases hij : i = j
        · subst hij; simp only [↓reduceIte]; omega
        · simp only [hij, Ne.symm hij, ↓reduceIte, zero_add, Nat.sub_zero]
      · rw [if_neg (fun h => hle' (hiff.mp h)), if_neg hle']
    · rw [if_neg hj, if_neg]
      intro hle'
      apply hj
      rw [Finsupp.mem_support_iff]
      have h1 := hle' j
      have hnn := hnonneg l j
      simp only [listExp, Pi.add_apply, Pi.single_apply, ↓reduceIte] at h1
      omega

/-- Laurent coefficient of `x ∈ Loc0 (RMod b k) I` at exponent `α : Fin (b + 1) → ℤ`. -/
noncomputable def laurentCoeff {b : ℕ} (k : ℤ) (I : Finset (Fin (b + 1)))
    (α : Fin (b + 1) → ℤ) : Loc0 (RMod b k) I →ₗ[ℂ] ℂ where
  toFun := Quotient.lift
    (fun a : PreLoc (RMod b k) I =>
      if ∀ i, 0 ≤ α i + (a.1 : ℤ) * (if i ∈ I then 1 else 0) then
        coeff (Finsupp.equivFunOnFinite.symm fun i =>
          (α i + (a.1 : ℤ) * (if i ∈ I then 1 else 0)).toNat) a.2.1
      else 0)
    (fun a₁ a₂ ⟨N, h₁, h₂, hh⟩ => by
      have hstep : ∀ (t : ℕ) (ht : t ≤ N) (p : (RMod b k).comp ((t : ℤ) * I.card)),
          (if ∀ i, 0 ≤ α i + (N : ℤ) * (if i ∈ I then 1 else 0) then
            coeff (Finsupp.equivFunOnFinite.symm fun i =>
              (α i + (N : ℤ) * (if i ∈ I then 1 else 0)).toNat) (locStep (RMod b k) I ht p).1
          else 0) =
          if ∀ i, 0 ≤ α i + (t : ℤ) * (if i ∈ I then 1 else 0) then
            coeff (Finsupp.equivFunOnFinite.symm fun i =>
              (α i + (t : ℤ) * (if i ∈ I then 1 else 0)).toNat) p.1
          else 0 := by
        intro t ht p
        simp only [locStep, LinearMap.comp_apply, castComp_RMod_val, coeff_mulList_RMod]
        have hexp : ∀ i, listExp (repList (N - t) (listOf I)) i =
            ((N - t : ℕ) : ℤ) * (if i ∈ I then 1 else 0) := by
          intro i
          rw [listExp_repList, Pi.smul_apply, smul_eq_mul, listExp_listOf]
        by_cases hN : ∀ i, 0 ≤ α i + (N : ℤ) * (if i ∈ I then 1 else 0)
        · rw [if_pos hN]
          have hsub_iff : (∀ i, listExp (repList (N - t) (listOf I)) i ≤
              (((Finsupp.equivFunOnFinite.symm fun j =>
                (α j + (N : ℤ) * (if j ∈ I then 1 else 0)).toNat) i : ℕ) : ℤ)) ↔
              (∀ i, 0 ≤ α i + (t : ℤ) * (if i ∈ I then 1 else 0)) := by
            refine forall_congr' fun i => ?_
            rw [finsupp_symm_apply, Int.toNat_of_nonneg (hN i), hexp]
            by_cases hi : i ∈ I
            · simp [hi]; omega
            · simp [hi]
          by_cases ht' : ∀ i, 0 ≤ α i + (t : ℤ) * (if i ∈ I then 1 else 0)
          · rw [if_pos (hsub_iff.mpr ht'), if_pos ht']
            congr 1
            ext i
            rw [finsupp_symm_apply, finsupp_symm_apply, finsupp_symm_apply,
                Int.toNat_of_nonneg (hN i), hexp]
            by_cases hi : i ∈ I
            · simp [hi]; omega
            · simp [hi]
          · rw [if_neg (fun h => ht' (hsub_iff.mp h)), if_neg ht']
        · rw [if_neg hN, if_neg]
          intro ht'
          apply hN
          intro i
          have hti := ht' i
          by_cases hi : i ∈ I <;> simp [hi] at hti ⊢ <;> omega
      rw [← hstep a₁.1 h₁ a₁.2, hh, hstep a₂.1 h₂ a₂.2])
  map_add' x y := by
    induction x using Quotient.inductionOn' with | h a =>
    induction y using Quotient.inductionOn' with | h c =>
    let t := max a.1 c.1
    change Quotient.lift _ _ (locMk _ I a.1 a.2 + locMk _ I c.1 c.2) =
      Quotient.lift _ _ (locMk _ I a.1 a.2) + Quotient.lift _ _ (locMk _ I c.1 c.2)
    rw [← locMk_step _ I (le_max_left a.1 c.1), ← locMk_step _ I (le_max_right a.1 c.1),
        locMk_add_same]
    change (if ∀ i, 0 ≤ α i + (t : ℤ) * (if i ∈ I then 1 else 0) then coeff _ (_ + _) else 0) =
      (if ∀ i, 0 ≤ α i + (t : ℤ) * (if i ∈ I then 1 else 0) then coeff _ _ else 0) +
      (if ∀ i, 0 ≤ α i + (t : ℤ) * (if i ∈ I then 1 else 0) then coeff _ _ else 0)
    split_ifs <;> simp
  map_smul' c x := by
    induction x using Quotient.inductionOn' with | h a =>
    change (if ∀ i, 0 ≤ α i + (a.1 : ℤ) * (if i ∈ I then 1 else 0) then coeff _ (c • a.2.1) else 0) =
      c * (if ∀ i, 0 ≤ α i + (a.1 : ℤ) * (if i ∈ I then 1 else 0) then coeff _ a.2.1 else 0)
    split_ifs <;> simp [MvPolynomial.coeff_smul]

lemma laurentCoeff_locMk {b : ℕ} (k : ℤ) (I : Finset (Fin (b + 1))) (α : Fin (b + 1) → ℤ)
    (t : ℕ) (p : (RMod b k).comp ((t : ℤ) * I.card)) :
    laurentCoeff k I α (locMk (RMod b k) I t p) =
      if ∀ i, 0 ≤ α i + (t : ℤ) * (if i ∈ I then 1 else 0) then
        coeff (Finsupp.equivFunOnFinite.symm fun i =>
          (α i + (t : ℤ) * (if i ∈ I then 1 else 0)).toNat) p.1
      else 0 := rfl

lemma laurentCoeff_eq_zero_of_sum_ne {b : ℕ} (k : ℤ) (I : Finset (Fin (b + 1)))
    {α : Fin (b + 1) → ℤ} (hsum : (∑ i : Fin (b + 1), α i) ≠ k) (x : Loc0 (RMod b k) I) :
    laurentCoeff k I α x = 0 := by
  induction x using Quotient.inductionOn' with | h a =>
  change laurentCoeff k I α (locMk (RMod b k) I a.1 a.2) = 0
  rw [laurentCoeff_locMk]
  split_ifs with hpos
  · by_contra hne
    have hmem : (Finsupp.equivFunOnFinite.symm fun i =>
        (α i + (a.1 : ℤ) * (if i ∈ I then 1 else 0)).toNat) ∈ a.2.1.support :=
      MvPolynomial.mem_support_iff.mpr hne
    have hdeg := a.2.2 _ hmem
    have hcalc : (∑ i : Fin (b + 1),
        (((Finsupp.equivFunOnFinite.symm fun i =>
          (α i + (a.1 : ℤ) * (if i ∈ I then 1 else 0)).toNat) i : ℕ) : ℤ)) =
        (∑ i : Fin (b + 1), α i) + (a.1 : ℤ) * I.card := by
      have h1 : ∀ i, (((Finsupp.equivFunOnFinite.symm fun j =>
          (α j + (a.1 : ℤ) * (if j ∈ I then 1 else 0)).toNat) i : ℕ) : ℤ) =
          α i + (a.1 : ℤ) * (if i ∈ I then 1 else 0) := fun i => by
        rw [finsupp_symm_apply]; exact Int.toNat_of_nonneg (hpos i)
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      simp
    rw [hcalc] at hdeg
    omega
  · rfl

lemma laurentCoeff_eq_zero_of_not_mem {b : ℕ} (k : ℤ) (I : Finset (Fin (b + 1)))
    {α : Fin (b + 1) → ℤ} {i₀ : Fin (b + 1)} (hi₀ : i₀ ∉ I) (hneg : α i₀ < 0)
    (x : Loc0 (RMod b k) I) :
    laurentCoeff k I α x = 0 := by
  induction x using Quotient.inductionOn' with | h a =>
  change laurentCoeff k I α (locMk (RMod b k) I a.1 a.2) = 0
  rw [laurentCoeff_locMk, if_neg]
  intro hpos
  have := hpos i₀
  simp [hi₀] at this
  omega

lemma laurentCoeff_locRes {b : ℕ} (k : ℤ) {I J : Finset (Fin (b + 1))} (hIJ : I ⊆ J)
    (α : Fin (b + 1) → ℤ) (x : Loc0 (RMod b k) I) :
    laurentCoeff k J α (locRes (RMod b k) hIJ x) = laurentCoeff k I α x := by
  induction x using Quotient.inductionOn' with | h a =>
  change laurentCoeff k J α (locRes (RMod b k) hIJ (locMk (RMod b k) I a.1 a.2)) =
    laurentCoeff k I α (locMk (RMod b k) I a.1 a.2)
  rw [locRes_locMk, laurentCoeff_locMk, laurentCoeff_locMk]
  simp only [resComp, LinearMap.comp_apply, castComp_RMod_val, coeff_mulList_RMod]
  have hexp : ∀ i, listExp (repList a.1 (listOf (J \ I))) i =
      (a.1 : ℤ) * (if i ∈ J \ I then 1 else 0) := fun i => by
    rw [listExp_repList, Pi.smul_apply, smul_eq_mul, listExp_listOf]
  by_cases hJ : ∀ i, 0 ≤ α i + (a.1 : ℤ) * (if i ∈ J then 1 else 0)
  · rw [if_pos hJ]
    have hsub_iff : (∀ i, listExp (repList a.1 (listOf (J \ I))) i ≤
        (((Finsupp.equivFunOnFinite.symm fun j =>
          (α j + (a.1 : ℤ) * (if j ∈ J then 1 else 0)).toNat) i : ℕ) : ℤ)) ↔
        (∀ i, 0 ≤ α i + (a.1 : ℤ) * (if i ∈ I then 1 else 0)) := by
      refine forall_congr' fun i => ?_
      rw [finsupp_symm_apply, Int.toNat_of_nonneg (hJ i), hexp]
      by_cases hiI : i ∈ I
      · have hiJ : i ∈ J := hIJ hiI
        simp [hiI, hiJ, Finset.mem_sdiff]
      · by_cases hiJ : i ∈ J
        · simp [hiI, hiJ, Finset.mem_sdiff]
        · simp [hiI, hiJ, Finset.mem_sdiff]
    by_cases hI : ∀ i, 0 ≤ α i + (a.1 : ℤ) * (if i ∈ I then 1 else 0)
    · rw [if_pos (hsub_iff.mpr hI), if_pos hI]
      congr 1
      ext i
      rw [finsupp_symm_apply, finsupp_symm_apply, finsupp_symm_apply,
          Int.toNat_of_nonneg (hJ i), hexp]
      by_cases hiI : i ∈ I
      · have hiJ : i ∈ J := hIJ hiI
        simp [hiI, hiJ, Finset.mem_sdiff]
      · by_cases hiJ : i ∈ J
        · simp [hiI, hiJ, Finset.mem_sdiff]
        · simp [hiI, hiJ, Finset.mem_sdiff]
    · rw [if_neg (fun h => hI (hsub_iff.mp h)), if_neg hI]
  · rw [if_neg hJ, if_neg]
    intro hI
    apply hJ
    intro i
    have hIi := hI i
    by_cases hiI : i ∈ I
    · have hiJ : i ∈ J := hIJ hiI
      simpa [hiI, hiJ] using hIi
    · by_cases hiJ : i ∈ J
      · simp [hiI, hiJ] at hIi ⊢; omega
      · simpa [hiI, hiJ] using hIi

/-- `Loc0 (RMod b k) I` is uniquely determined by its Laurent coefficients. -/
lemma eq_of_laurentCoeff_eq {b : ℕ} (k : ℤ) (I : Finset (Fin (b + 1)))
    {x y : Loc0 (RMod b k) I} (h : ∀ α, laurentCoeff k I α x = laurentCoeff k I α y) :
    x = y := by
  induction x using Quotient.inductionOn' with | h a =>
  induction y using Quotient.inductionOn' with | h c =>
  let N := max a.1 c.1
  change locMk (RMod b k) I a.1 a.2 = locMk (RMod b k) I c.1 c.2
  rw [← locMk_step (RMod b k) I (le_max_left a.1 c.1),
      ← locMk_step (RMod b k) I (le_max_right a.1 c.1)]
  congr 1
  apply Subtype.ext
  apply MvPolynomial.ext
  intro s
  let α : Fin (b + 1) → ℤ := fun i => (s i : ℤ) - (N : ℤ) * (if i ∈ I then 1 else 0)
  have hpos : ∀ i, 0 ≤ α i + (N : ℤ) * (if i ∈ I then 1 else 0) := fun i => by dsimp [α]; omega
  have hs_eq : (Finsupp.equivFunOnFinite.symm fun i =>
      (α i + (N : ℤ) * (if i ∈ I then 1 else 0)).toNat) = s := by
    ext i; rw [finsupp_symm_apply]; dsimp [α]; simp
  have ha' : laurentCoeff k I α (locMk (RMod b k) I N (locStep (RMod b k) I (le_max_left a.1 c.1) a.2)) =
      coeff s (locStep (RMod b k) I (le_max_left a.1 c.1) a.2).1 := by
    rw [laurentCoeff_locMk, if_pos hpos, hs_eq]
  have hc' : laurentCoeff k I α (locMk (RMod b k) I N (locStep (RMod b k) I (le_max_right a.1 c.1) c.2)) =
      coeff s (locStep (RMod b k) I (le_max_right a.1 c.1) c.2).1 := by
    rw [laurentCoeff_locMk, if_pos hpos, hs_eq]
  rw [← ha', ← hc', locMk_step, locMk_step]
  exact h α

/-- Finite support of Laurent coefficients of `x : Loc0 (RMod b k) I`. -/
noncomputable def laurentSupport {b : ℕ} (k : ℤ) (I : Finset (Fin (b + 1)))
    (x : Loc0 (RMod b k) I) : Finset (Fin (b + 1) → ℤ) := by
  classical
  let a := Quotient.out x
  exact a.2.1.support.image (fun s i => (s i : ℤ) - (a.1 : ℤ) * (if i ∈ I then 1 else 0))

lemma laurentCoeff_eq_zero_of_notMem_support {b : ℕ} (k : ℤ) (I : Finset (Fin (b + 1)))
    (x : Loc0 (RMod b k) I) {α : Fin (b + 1) → ℤ} (hα : α ∉ laurentSupport k I x) :
    laurentCoeff k I α x = 0 := by
  classical
  have hx : x = locMk (RMod b k) I (Quotient.out x).1 (Quotient.out x).2 :=
    (Quotient.out_eq x).symm
  rw [hx, laurentCoeff_locMk]
  split_ifs with hpos
  · by_contra hne
    apply hα
    dsimp [laurentSupport]
    rw [Finset.mem_image]
    refine ⟨Finsupp.equivFunOnFinite.symm fun i =>
      (α i + ((Quotient.out x).1 : ℤ) * (if i ∈ I then 1 else 0)).toNat,
      MvPolynomial.mem_support_iff.mpr hne, ?_⟩
    funext i
    rw [finsupp_symm_apply]
    have := Int.toNat_of_nonneg (hpos i)
    omega
  · rfl

/-- Construct a single Laurent monomial `c • z^α ∈ Loc0 (RMod b k) I` when `∑ α = k` and
`∀ i ∉ I, 0 ≤ α i`. -/
noncomputable def laurentMonom {b : ℕ} (k : ℤ) (I : Finset (Fin (b + 1)))
    (α : Fin (b + 1) → ℤ) (hsum : (∑ i : Fin (b + 1), α i) = k)
    (hsupp : ∀ i, i ∉ I → 0 ≤ α i) (c : ℂ) : Loc0 (RMod b k) I := by
  let t : ℕ := Finset.univ.sup (fun i : Fin (b + 1) => (-α i).toNat)
  have hpos : ∀ i, 0 ≤ α i + (t : ℤ) * (if i ∈ I then 1 else 0) := by
    intro i
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, mul_one]
      have hle : (-α i).toNat ≤ t := Finset.le_sup (f := fun j => (-α j).toNat) (Finset.mem_univ i)
      omega
    · simp only [hi, ↓reduceIte, mul_zero, add_zero]
      exact hsupp i hi
  let s : Fin (b + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => (α i + (t : ℤ) * (if i ∈ I then 1 else 0)).toNat
  have hp : MvPolynomial.monomial s c ∈ Homog b ((t : ℤ) * I.card + k) :=
    mem_Homog.mpr fun u hu => by
      have hu_eq : u = s := by
        by_contra hne
        have hc0 : coeff u (MvPolynomial.monomial s c) = 0 := by
          rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
        exact (MvPolynomial.mem_support_iff.mp hu) hc0
      subst hu_eq
      have h1 : ∀ i, ((s i : ℕ) : ℤ) = α i + (t : ℤ) * (if i ∈ I then 1 else 0) := fun i => by
        dsimp [s]; exact Int.toNat_of_nonneg (hpos i)
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      simp [add_comm]
  exact locMk (RMod b k) I t (⟨MvPolynomial.monomial s c, hp⟩ : (RMod b k).comp ((t : ℤ) * I.card))

lemma laurentCoeff_laurentMonom {b : ℕ} (k : ℤ) (I : Finset (Fin (b + 1)))
    (α : Fin (b + 1) → ℤ) (hsum : (∑ i : Fin (b + 1), α i) = k)
    (hsupp : ∀ i, i ∉ I → 0 ≤ α i) (c : ℂ) (β : Fin (b + 1) → ℤ) :
    laurentCoeff k I β (laurentMonom k I α hsum hsupp c) = if α = β then c else 0 := by
  let t : ℕ := Finset.univ.sup (fun i : Fin (b + 1) => (-α i).toNat)
  have hposα : ∀ i, 0 ≤ α i + (t : ℤ) * (if i ∈ I then 1 else 0) := by
    intro i
    by_cases hi : i ∈ I
    · simp only [hi, ↓reduceIte, mul_one]
      have hle : (-α i).toNat ≤ t := Finset.le_sup (f := fun j => (-α j).toNat) (Finset.mem_univ i)
      omega
    · simp only [hi, ↓reduceIte, mul_zero, add_zero]
      exact hsupp i hi
  let s : Fin (b + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i => (α i + (t : ℤ) * (if i ∈ I then 1 else 0)).toNat
  have hp : MvPolynomial.monomial s c ∈ Homog b ((t : ℤ) * I.card + k) :=
    mem_Homog.mpr fun u hu => by
      have hu_eq : u = s := by
        by_contra hne
        have hc0 : coeff u (MvPolynomial.monomial s c) = 0 := by
          rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
        exact (MvPolynomial.mem_support_iff.mp hu) hc0
      subst hu_eq
      have h1 : ∀ i, ((s i : ℕ) : ℤ) = α i + (t : ℤ) * (if i ∈ I then 1 else 0) := fun i => by
        dsimp [s]; exact Int.toNat_of_nonneg (hposα i)
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      simp [add_comm]
  let p : (RMod b k).comp ((t : ℤ) * I.card) := ⟨MvPolynomial.monomial s c, hp⟩
  have hlm : laurentMonom k I α hsum hsupp c = locMk (RMod b k) I t p := rfl
  rw [hlm, laurentCoeff_locMk]
  dsimp only [p]
  by_cases hαβ : α = β
  · subst hαβ
    rw [if_pos hposα, if_pos rfl, MvPolynomial.coeff_monomial, if_pos rfl]
  · rw [if_neg hαβ]
    split_ifs with hposβ
    · rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq
      apply hαβ
      funext i
      have hi := DFunLike.congr_fun heq i
      dsimp only [s] at hi
      change (α i + (t : ℤ) * (if i ∈ I then 1 else 0)).toNat =
        (β i + (t : ℤ) * (if i ∈ I then 1 else 0)).toNat at hi
      have h1 := Int.toNat_of_nonneg (hposα i)
      have h2 := Int.toNat_of_nonneg (hposβ i)
      omega
    · rfl

/-- For `k ≥ -b`, every exponent `α` with `∑ α = k` has at least one index `j₀` with `0 ≤ α j₀`. -/
lemma exists_nonneg_of_sum_ge_neg {b : ℕ} {k : ℤ} (hk : -(b : ℤ) ≤ k)
    {α : Fin (b + 1) → ℤ} (hsum : (∑ i : Fin (b + 1), α i) = k) :
    ∃ j₀ : Fin (b + 1), 0 ≤ α j₀ := by
  by_contra hall
  push Not at hall
  have hle : (∑ i : Fin (b + 1), α i) ≤ ∑ _i : Fin (b + 1), (-1 : ℤ) :=
    Finset.sum_le_sum fun i _ => by have := hall i; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg_one] at hle
  omega

lemma laurentCoeff_cech_congr {b : ℕ} (k : ℤ) {q : ℤ} (αc : Cech (RMod b k) q)
    (α : Fin (b + 1) → ℤ) {I₁ I₂ : CechIdx b q} (h : I₁.1 = I₂.1) :
    laurentCoeff k I₁.1 α (αc I₁) = laurentCoeff k I₂.1 α (αc I₂) := by
  have : I₁ = I₂ := Subtype.ext h
  subst this
  rfl

/-- Pointwise contracting homotopy for `Č^{q+1}(RMod b k)` at `q ≥ 0` when `k ≥ -b`. -/
theorem cech_RMod_exact_succ {b : ℕ} (k : ℤ) (hk : -(b : ℤ) ≤ k) (q : ℤ) (hq : 0 ≤ q)
    (αc : Cech (RMod b k) (q + 1)) (hαc : cechDiff (RMod b k) (q + 1) αc = 0) :
    ∃ βc : Cech (RMod b k) q, cechDiff (RMod b k) q βc = αc := by
  classical
  have hq1 : 0 ≤ q + 1 := by omega
  let allExp : Finset (Fin (b + 1) → ℤ) :=
    Finset.univ.biUnion (fun I : CechIdx b (q + 1) => laurentSupport k I.1 (αc I))
  let pickJ : (Fin (b + 1) → ℤ) → Fin (b + 1) := fun α =>
    if h : ∃ j : Fin (b + 1), 0 ≤ α j then Classical.choose h else 0
  have hpick_nonneg : ∀ (α : Fin (b + 1) → ℤ), (∑ i : Fin (b + 1), α i) = k → 0 ≤ α (pickJ α) := by
    intro α hsum
    have hex := exists_nonneg_of_sum_ge_neg hk hsum
    dsimp [pickJ]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let βc : Cech (RMod b k) q := fun I =>
    ∑ α ∈ allExp,
      if h : (∑ i : Fin (b + 1), α i) = k ∧ (∀ i, i ∉ I.1 → 0 ≤ α i) ∧ pickJ α ∉ I.1 then
        laurentMonom k I.1 α h.1 h.2.1
          (cechSign I.1 (pickJ α) *
            laurentCoeff k (insert (pickJ α) I.1) α
              (αc ⟨insert (pickJ α) I.1, hq1, by
                rw [Finset.card_insert_of_notMem h.2.2]
                have := I.2.2; omega⟩))
      else 0
  refine ⟨βc, ?_⟩
  funext J
  apply eq_of_laurentCoeff_eq k J.1
  intro α
  by_cases hsum : (∑ i : Fin (b + 1), α i) = k
  · by_cases hsupp : ∀ i, i ∉ J.1 → 0 ≤ α i
    · by_cases hin : α ∈ allExp
      · let j₀ := pickJ α
        have hj₀_nn : 0 ≤ α j₀ := hpick_nonneg α hsum
        have hlhs : laurentCoeff k J.1 α (cechDiff (RMod b k) q βc J) =
            ∑ j : J.1,
              if hj : j₀ ∉ J.1.erase j.1 then
                (cechSign (J.1.erase j.1) j.1 * cechSign (J.1.erase j.1) j₀) *
                  laurentCoeff k (insert j₀ (J.1.erase j.1)) α
                    (αc ⟨insert j₀ (J.1.erase j.1), hq1, card_insert_erase_int j.2 hj J.2.2⟩)
              else 0 := by
          rw [cechDiff_apply (RMod b k) hq, map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, laurentCoeff_locRes, smul_eq_mul]
          dsimp [βc]
          rw [map_sum, Finset.sum_eq_single α]
          · have hterm_eq :
                laurentCoeff k (J.1.erase j.1) α
                  (if h : (∑ i : Fin (b + 1), α i) = k ∧ (∀ i, i ∉ J.1.erase j.1 → 0 ≤ α i) ∧
                      pickJ α ∉ J.1.erase j.1 then
                    laurentMonom k (J.1.erase j.1) α h.1 h.2.1
                      (cechSign (J.1.erase j.1) (pickJ α) *
                        laurentCoeff k (insert (pickJ α) (J.1.erase j.1)) α
                          (αc ⟨insert (pickJ α) (J.1.erase j.1), hq1,
                            card_insert_erase_int j.2 h.2.2 J.2.2⟩))
                  else 0) =
                if hj : j₀ ∉ J.1.erase j.1 then
                  cechSign (J.1.erase j.1) j₀ *
                    laurentCoeff k (insert j₀ (J.1.erase j.1)) α
                      (αc ⟨insert j₀ (J.1.erase j.1), hq1, card_insert_erase_int j.2 hj J.2.2⟩)
                else 0 := by
              by_cases hj : j₀ ∉ J.1.erase j.1
              · rw [dif_pos hj]
                by_cases hsupp_er : ∀ i, i ∉ J.1.erase j.1 → 0 ≤ α i
                · rw [dif_pos ⟨hsum, hsupp_er, hj⟩, laurentCoeff_laurentMonom, if_pos rfl]
                · rw [dif_neg (fun h => hsupp_er h.2.1), map_zero]
                  push Not at hsupp_er
                  obtain ⟨i₁, hi₁_not, hneg₁⟩ := hsupp_er
                  have hi₁_eq : i₁ = j.1 := by
                    by_contra hne
                    have hi₁_notJ : i₁ ∉ J.1 := fun hJ => hi₁_not (Finset.mem_erase.mpr ⟨hne, hJ⟩)
                    exact not_le_of_gt hneg₁ (hsupp i₁ hi₁_notJ)
                  subst hi₁_eq
                  have hj_ne_j0 : j.1 ≠ j₀ := by
                    intro heq; rw [heq] at hneg₁; exact not_le_of_gt hneg₁ hj₀_nn
                  have hj_not_ins : j.1 ∉ insert j₀ (J.1.erase j.1) := by simp [hj_ne_j0]
                  rw [laurentCoeff_eq_zero_of_not_mem k _ hj_not_ins hneg₁, mul_zero]
              · rw [dif_neg hj, dif_neg (fun h => hj h.2.2), map_zero]
            rw [hterm_eq]
            split_ifs with hj
            · ring
            · ring
          · intro α' _ hne
            split_ifs with h'
            · rw [laurentCoeff_laurentMonom, if_neg hne]
            · simp
          · intro hnot; exact absurd hin hnot
        rw [hlhs]
        by_cases hj₀J : j₀ ∈ J.1
        · rw [Finset.sum_eq_single (⟨j₀, hj₀J⟩ : J.1)]
          · have hj₀_not : j₀ ∉ J.1.erase j₀ := Finset.notMem_erase j₀ J.1
            rw [dif_pos hj₀_not]
            have hsign : cechSign (J.1.erase j₀) j₀ * cechSign (J.1.erase j₀) j₀ = 1 := by
              dsimp [cechSign]; rw [← mul_pow]; norm_num
            rw [hsign, one_mul]
            exact laurentCoeff_cech_congr k αc α
              (I₁ := ⟨insert j₀ (J.1.erase j₀), hq1, card_insert_erase_int hj₀J hj₀_not J.2.2⟩)
              (I₂ := J) (Finset.insert_erase hj₀J)
          · intro j _ hne
            have hj_ne : j.1 ≠ j₀ := fun h => hne (Subtype.ext h)
            have hj₀_in : j₀ ∈ J.1.erase j.1 := Finset.mem_erase.mpr ⟨hj_ne.symm, hj₀J⟩
            rw [dif_neg (not_not.mpr hj₀_in)]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · let K : CechIdx b (q + 1 + 1) := ⟨insert j₀ J.1, by omega, by
            rw [Finset.card_insert_of_notMem hj₀J]; have := J.2.2; omega⟩
          have hcoc := congrArg (fun f => laurentCoeff k K.1 α (f K)) hαc
          simp only [Pi.zero_apply, map_zero] at hcoc
          rw [cechDiff_apply (RMod b k) hq1, map_sum] at hcoc
          have hj₀K : j₀ ∈ K.1 := Finset.mem_insert_self j₀ J.1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j₀, hj₀K⟩ : K.1))] at hcoc
          have hker_j0 : K.1.erase j₀ = J.1 := Finset.erase_insert hj₀J
          have hfirst :
              laurentCoeff k K.1 α (cechSign (K.1.erase j₀) j₀ •
                locRes (RMod b k) (Finset.erase_subset j₀ K.1)
                  (αc ⟨K.1.erase j₀, hq1, card_erase_int hj₀K K.2.2⟩)) =
              cechSign J.1 j₀ * laurentCoeff k J.1 α (αc J) := by
            rw [map_smul, laurentCoeff_locRes, smul_eq_mul]
            congr 1
            · rw [hker_j0]
            · exact laurentCoeff_cech_congr k αc α (I₁ := ⟨K.1.erase j₀, hq1, card_erase_int hj₀K K.2.2⟩)
                (I₂ := J) hker_j0
          rw [hfirst] at hcoc
          have hrest :
              (∑ x ∈ Finset.univ.erase (⟨j₀, hj₀K⟩ : K.1),
                laurentCoeff k K.1 α (cechSign (K.1.erase x.1) x.1 •
                  locRes (RMod b k) (Finset.erase_subset x.1 K.1)
                    (αc ⟨K.1.erase x.1, hq1, card_erase_int x.2 K.2.2⟩))) =
              -(cechSign J.1 j₀ *
                ∑ j : J.1,
                  if hj : j₀ ∉ J.1.erase j.1 then
                    (cechSign (J.1.erase j.1) j.1 * cechSign (J.1.erase j.1) j₀) *
                      laurentCoeff k (insert j₀ (J.1.erase j.1)) α
                        (αc ⟨insert j₀ (J.1.erase j.1), hq1, card_insert_erase_int j.2 hj J.2.2⟩)
                  else 0) := by
            rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_bij
              (fun (x : K.1) (hx : x ∈ Finset.univ.erase ⟨j₀, hj₀K⟩) =>
                (⟨x.1, by
                  have hne : x.1 ≠ j₀ := fun h => (Finset.ne_of_mem_erase hx) (Subtype.ext h)
                  exact (Finset.mem_insert.mp x.2).resolve_left hne⟩ : J.1))
              (fun _ _ => Finset.mem_univ _)
              (fun a _ c _ h => Subtype.ext (congrArg (Subtype.val : J.1 → Fin (b + 1)) h))
              (fun j _ => ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩,
                Finset.mem_erase.mpr ⟨fun h =>
                  hj₀J (by have h' : j.1 = j₀ := congrArg (Subtype.val : K.1 → Fin (b + 1)) h; exact h' ▸ j.2),
                  Finset.mem_univ _⟩,
                rfl⟩)
              (fun x hx => ?_)
            have hx_ne : x.1 ≠ j₀ := fun h => (Finset.ne_of_mem_erase hx) (Subtype.ext h)
            have hj₀_not_er : j₀ ∉ J.1.erase x.1 := fun h => hj₀J (Finset.mem_of_mem_erase h)
            rw [dif_pos hj₀_not_er, map_smul, laurentCoeff_locRes, smul_eq_mul]
            have her_eq : K.1.erase x.1 = insert j₀ (J.1.erase x.1) := by
              ext z
              simp only [K, Finset.mem_erase, Finset.mem_insert]
              constructor
              · rintro ⟨hzx, rfl | hzJ⟩
                · left; rfl
                · right; exact ⟨hzx, hzJ⟩
              · rintro (rfl | ⟨hzx, hzJ⟩)
                · exact ⟨hx_ne.symm, Or.inl rfl⟩
                · exact ⟨hzx, Or.inr hzJ⟩
            have hsign_comm := cechSign_erase_comm K.1 hj₀K x.2 hx_ne.symm
            have hker_x' : (K.1.erase x.1).erase j₀ = J.1.erase x.1 := by
              rw [her_eq, Finset.erase_insert hj₀_not_er]
            rw [hker_j0, hker_x'] at hsign_comm
            have hcs_rel : cechSign (K.1.erase x.1) x.1 =
                -(cechSign J.1 j₀ * (cechSign (J.1.erase x.1) x.1 * cechSign (J.1.erase x.1) j₀)) := by
              have h1 : cechSign (K.1.erase x.1) x.1 * cechSign (J.1.erase x.1) j₀ =
                  -(cechSign J.1 j₀ * cechSign (J.1.erase x.1) x.1) :=
                eq_neg_of_add_eq_zero_right hsign_comm
              have hsq2 : cechSign (J.1.erase x.1) j₀ * cechSign (J.1.erase x.1) j₀ = 1 := by
                dsimp [cechSign]; rw [← mul_pow]; norm_num
              calc
                cechSign (K.1.erase x.1) x.1
                    = (cechSign (K.1.erase x.1) x.1 * cechSign (J.1.erase x.1) j₀) *
                        cechSign (J.1.erase x.1) j₀ := by rw [mul_assoc, hsq2, mul_one]
                _ = -(cechSign J.1 j₀ * cechSign (J.1.erase x.1) x.1) *
                        cechSign (J.1.erase x.1) j₀ := by rw [h1]
                _ = -(cechSign J.1 j₀ * (cechSign (J.1.erase x.1) x.1 * cechSign (J.1.erase x.1) j₀)) := by ring
            have hlc := laurentCoeff_cech_congr k αc α
              (I₁ := ⟨K.1.erase x.1, hq1, card_erase_int x.2 K.2.2⟩)
              (I₂ := ⟨insert j₀ (J.1.erase x.1), hq1,
                card_insert_erase_int ((Finset.mem_insert.mp x.2).resolve_left hx_ne) hj₀_not_er J.2.2⟩)
              her_eq
            rw [hcs_rel, hlc]
            ring
          rw [hrest] at hcoc
          have hcs_ne : cechSign J.1 j₀ ≠ 0 := by
            dsimp [cechSign]; exact pow_ne_zero _ (by norm_num)
          have hmul_eq : cechSign J.1 j₀ * (∑ j : J.1,
              if hj : j₀ ∉ J.1.erase j.1 then
                (cechSign (J.1.erase j.1) j.1 * cechSign (J.1.erase j.1) j₀) *
                  laurentCoeff k (insert j₀ (J.1.erase j.1)) α
                    (αc ⟨insert j₀ (J.1.erase j.1), hq1, card_insert_erase_int j.2 hj J.2.2⟩)
              else 0) = cechSign J.1 j₀ * laurentCoeff k J.1 α (αc J) :=
            (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hcoc)).symm
          exact mul_left_cancel₀ hcs_ne hmul_eq
      · have hr0 : laurentCoeff k J.1 α (αc J) = 0 :=
          laurentCoeff_eq_zero_of_notMem_support k J.1 (αc J) (fun hm =>
            hin (Finset.mem_biUnion.mpr ⟨J, Finset.mem_univ _, hm⟩))
        rw [hr0, cechDiff_apply (RMod b k) hq, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, laurentCoeff_locRes, smul_eq_mul]
        dsimp [βc]
        rw [map_sum]
        have hzero : (∑ x ∈ allExp, laurentCoeff k (J.1.erase j.1) α
            (if h : (∑ i : Fin (b + 1), x i) = k ∧ (∀ i, i ∉ J.1.erase j.1 → 0 ≤ x i) ∧
                pickJ x ∉ J.1.erase j.1 then
              laurentMonom k (J.1.erase j.1) x h.1 h.2.1
                (cechSign (J.1.erase j.1) (pickJ x) *
                  laurentCoeff k (insert (pickJ x) (J.1.erase j.1)) x
                    (αc ⟨insert (pickJ x) (J.1.erase j.1), hq1,
                      card_insert_erase_int j.2 h.2.2 J.2.2⟩))
            else 0)) = 0 := by
          refine Finset.sum_eq_zero fun α' hα' => ?_
          have hne : α' ≠ α := fun h => hin (h ▸ hα')
          split_ifs with h'
          · rw [laurentCoeff_laurentMonom, if_neg hne]
          · simp
        rw [hzero, mul_zero]
    · push Not at hsupp
      obtain ⟨i₀, hi₀, hneg⟩ := hsupp
      rw [laurentCoeff_eq_zero_of_not_mem k J.1 hi₀ hneg,
          laurentCoeff_eq_zero_of_not_mem k J.1 hi₀ hneg]
  · rw [laurentCoeff_eq_zero_of_sum_ne k J.1 hsum,
        laurentCoeff_eq_zero_of_sum_ne k J.1 hsum]

/-- `cechAug (RMod b k)` is injective for every `k : ℤ`. -/
theorem cech_RMod_H0_inj {b : ℕ} (k : ℤ) :
    Function.Injective (cechAug (RMod b k)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply Subtype.ext
  apply MvPolynomial.ext
  intro s
  let I₀ : CechIdx b 0 := ⟨{0}, le_rfl, by simp⟩
  have hI0 := congrArg (fun f => laurentCoeff k I₀.1 (fun i => (s i : ℤ)) (f I₀)) hx
  simp only [Pi.zero_apply, map_zero] at hI0
  dsimp [cechAug] at hI0
  rw [laurentCoeff_locMk] at hI0
  have hpos : ∀ i, 0 ≤ (s i : ℤ) + (0 : ℕ) * (if i ∈ I₀.1 then 1 else 0) := fun i => by simp
  rw [if_pos hpos] at hI0
  have hs_eq : (Finsupp.equivFunOnFinite.symm fun i =>
      ((s i : ℤ) + (0 : ℕ) * (if i ∈ I₀.1 then 1 else 0)).toNat) = s := by
    ext i; rw [finsupp_symm_apply]; simp
  rw [hs_eq, castComp_RMod_val] at hI0
  exact hI0

/-- Every `0`-cocycle in `Č^0(RMod b k)` comes from a global homogeneous polynomial `Homog b k`
(for `k ≥ -b`). -/
theorem cech_RMod_H0_surj {b : ℕ} (k : ℤ) (hk : -(b : ℤ) ≤ k)
    (αc : Cech (RMod b k) 0) (hαc : cechDiff (RMod b k) 0 αc = 0) :
    ∃ x : (RMod b k).comp 0, cechAug (RMod b k) x = αc := by
  classical
  have hagree : ∀ (i j : Fin (b + 1)) (α : Fin (b + 1) → ℤ),
      laurentCoeff k {i} α (αc ⟨{i}, le_rfl, by simp⟩) =
      laurentCoeff k {j} α (αc ⟨{j}, le_rfl, by simp⟩) := by
    intro i j α
    by_cases hij : i = j
    · subst hij; rfl
    · let K : CechIdx b 1 := ⟨{i, j}, by norm_num, by rw [Finset.card_pair hij]; norm_num⟩
      have hcoc := congrArg (fun f => laurentCoeff k K.1 α (f K)) hαc
      simp only [Pi.zero_apply, map_zero] at hcoc
      rw [cechDiff_apply (RMod b k) le_rfl, map_sum] at hcoc
      have hiK : i ∈ K.1 := by simp [K]
      have hjK : j ∈ K.1 := by simp [K]
      have hpair : (Finset.univ : Finset K.1) = {⟨i, hiK⟩, ⟨j, hjK⟩} := by
        ext ⟨z, hz⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
          true_iff, K] at hz ⊢
        exact hz
      rw [hpair, Finset.sum_pair (by intro h; exact hij (congrArg Subtype.val h))] at hcoc
      simp only [map_smul, laurentCoeff_locRes, smul_eq_mul] at hcoc
      have her_i : K.1.erase i = {j} := by
        ext z; simp only [K, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzi, rfl | rfl⟩; exact absurd rfl hzi; rfl
        · rintro rfl; exact ⟨Ne.symm hij, Or.inr rfl⟩
      have her_j : K.1.erase j = {i} := by
        ext z; simp only [K, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzj, rfl | rfl⟩; rfl; exact absurd rfl hzj
        · rintro rfl; exact ⟨hij, Or.inl rfl⟩
      have hsign_sum : cechSign (K.1.erase i) i + cechSign (K.1.erase j) j = 0 := by
        rw [her_i, her_j]
        dsimp [cechSign]
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hf1 : ({j} : Finset (Fin (b + 1))).filter (fun x => x < i) = ∅ := by
            ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and, not_lt]; rintro rfl; exact le_of_lt hlt
          have hf2 : ({i} : Finset (Fin (b + 1))).filter (fun x => x < j) = {i} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl; exact hlt
          rw [hf1, hf2]; norm_num
        · have hf1 : ({j} : Finset (Fin (b + 1))).filter (fun x => x < i) = {j} := by
            ext z; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
            rintro rfl; exact hgt
          have hf2 : ({i} : Finset (Fin (b + 1))).filter (fun x => x < j) = ∅ := by
            ext z; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
              iff_false, not_and, not_lt]; rintro rfl; exact le_of_lt hgt
          rw [hf1, hf2]; norm_num
      have hlc1 := laurentCoeff_cech_congr k αc α
        (I₁ := ⟨K.1.erase i, le_rfl, card_erase_int hiK K.2.2⟩)
        (I₂ := ⟨{j}, le_rfl, by simp⟩) her_i
      have hlc2 := laurentCoeff_cech_congr k αc α
        (I₁ := ⟨K.1.erase j, le_rfl, card_erase_int hjK K.2.2⟩)
        (I₂ := ⟨{i}, le_rfl, by simp⟩) her_j
      rw [hlc1, hlc2] at hcoc
      have hcs_ne : cechSign (K.1.erase i) i ≠ 0 := by
        dsimp [cechSign]; exact pow_ne_zero _ (by norm_num)
      have hcs_neg : cechSign (K.1.erase j) j = -cechSign (K.1.erase i) i :=
        eq_neg_of_add_eq_zero_right hsign_sum
      rw [hcs_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub] at hcoc
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hcoc).resolve_left hcs_ne)).symm
  have hnonneg : ∀ α : Fin (b + 1) → ℤ,
      laurentCoeff k {0} α (αc ⟨{0}, le_rfl, by simp⟩) ≠ 0 → ∀ i, 0 ≤ α i := by
    intro α hne i
    have hsum : (∑ j : Fin (b + 1), α j) = k := by
      by_contra hs
      exact hne (laurentCoeff_eq_zero_of_sum_ne k {0} hs _)
    by_cases hb0 : b = 0
    · subst hb0
      have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      rw [show (∑ j : Fin (0 + 1), α j) = α 0 from Fin.sum_univ_one α] at hsum
      omega
    · obtain ⟨j, hji⟩ : ∃ j : Fin (b + 1), j ≠ i := by
        by_cases hi0 : i = 0
        · refine ⟨⟨1, by omega⟩, ?_⟩
          intro h; have := congrArg Fin.val h; rw [hi0] at this; simp at this
        · exact ⟨0, Ne.symm hi0⟩
      by_contra hlt
      push Not at hlt
      rw [hagree 0 j α] at hne
      have hi_not : i ∉ ({j} : Finset (Fin (b + 1))) := by simp [Ne.symm hji]
      exact hne (laurentCoeff_eq_zero_of_not_mem k {j} hi_not hlt _)
  let supp0 := laurentSupport k {0} (αc ⟨{0}, le_rfl, by simp⟩)
  let p : MvPolynomial (Fin (b + 1)) ℂ :=
    ∑ α ∈ supp0,
      if ∀ i, 0 ≤ α i then
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => (α i).toNat)
          (laurentCoeff k {0} α (αc ⟨{0}, le_rfl, by simp⟩))
      else 0
  have hp_mem : p ∈ Homog b (0 + k) := by
    rw [zero_add]
    refine Submodule.sum_mem _ fun α _ => ?_
    split_ifs with hnn
    · intro s hs
      have hs_eq : s = Finsupp.equivFunOnFinite.symm fun i => (α i).toNat := by
        by_contra hne
        have hc0 : coeff s (MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm fun i => (α i).toNat)
            (laurentCoeff k {0} α (αc ⟨{0}, le_rfl, by simp⟩))) = 0 := by
          rw [MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
        exact (MvPolynomial.mem_support_iff.mp hs) hc0
      have hne : laurentCoeff k {0} α (αc ⟨{0}, le_rfl, by simp⟩) ≠ 0 := by
        intro hc0
        rw [hc0, MvPolynomial.monomial_zero] at hs
        simp at hs
      have hsum : (∑ i : Fin (b + 1), α i) = k := by
        by_contra hs'
        exact hne (laurentCoeff_eq_zero_of_sum_ne k {0} hs' _)
      rw [hs_eq]
      have h1 : ∀ i, (((Finsupp.equivFunOnFinite.symm fun j => (α j).toNat) i : ℕ) : ℤ) = α i :=
        fun i => by rw [finsupp_symm_apply]; exact Int.toNat_of_nonneg (hnn i)
      simp_rw [h1]
      exact hsum
    · exact Submodule.zero_mem _
  let pElt : (RMod b k).comp 0 := ⟨p, hp_mem⟩
  refine ⟨pElt, ?_⟩
  funext I
  have hcard1 : I.1.card = 1 := by have := I.2.2; omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
  have hI_eq : I = ⟨{j}, le_rfl, by simp⟩ := Subtype.ext hj
  rw [hI_eq]
  apply eq_of_laurentCoeff_eq k {j}
  intro α
  dsimp [cechAug]
  rw [laurentCoeff_locMk, ← hagree 0 j α]
  have hcval : (castComp (RMod b k)
      (by simp : (0 : ℤ) = ((0 : ℕ) : ℤ) * ({j} : Finset (Fin (b + 1))).card) pElt).1 = p :=
    castComp_RMod_val k _ pElt
  simp only [Nat.cast_zero, zero_mul, add_zero, hcval]
  by_cases hnn : ∀ i, 0 ≤ α i
  · rw [if_pos hnn]
    dsimp [p]
    rw [MvPolynomial.coeff_sum]
    by_cases hin : α ∈ supp0
    · rw [Finset.sum_eq_single α]
      · rw [if_pos hnn, MvPolynomial.coeff_monomial, if_pos rfl]
      · intro α' _ hne
        split_ifs with hnn'
        · rw [MvPolynomial.coeff_monomial, if_neg]
          intro heq
          apply hne
          funext i
          have hi := DFunLike.congr_fun heq i
          rw [finsupp_symm_apply, finsupp_symm_apply] at hi
          have h1 := Int.toNat_of_nonneg (hnn' i)
          have h2 := Int.toNat_of_nonneg (hnn i)
          omega
        · simp
      · intro hnot; exact absurd hin hnot
    · rw [laurentCoeff_eq_zero_of_notMem_support k {0} _ hin]
      refine Finset.sum_eq_zero fun α' hα' => ?_
      have hne : α' ≠ α := fun h => hin (h ▸ hα')
      split_ifs with hnn'
      · rw [MvPolynomial.coeff_monomial, if_neg]
        intro heq
        apply hne
        funext i
        have hi := DFunLike.congr_fun heq i
        rw [finsupp_symm_apply, finsupp_symm_apply] at hi
        have h1 := Int.toNat_of_nonneg (hnn' i)
        have h2 := Int.toNat_of_nonneg (hnn i)
        omega
      · simp
  · rw [if_neg hnn]
    symm
    by_contra hne
    exact hnn (hnonneg α hne)

/-- Čech cohomology predicates on any `M : GradedMod b` (cast-free using `q + 1`). -/
def IsCechAcyclicPos {b : ℕ} (M : GradedMod b) : Prop :=
  (∀ (q : ℤ), 0 ≤ q → ∀ α : Cech M (q + 1), cechDiff M (q + 1) α = 0 →
    ∃ β : Cech M q, cechDiff M q β = α) ∧
  Function.Injective (cechAug M) ∧
  (∀ α : Cech M 0, cechDiff M 0 α = 0 → ∃ x : M.comp 0, cechAug M x = α)

def IsCechAcyclic {b : ℕ} (M : GradedMod b) : Prop :=
  ∀ (q : ℤ) (α : Cech M (q + 1)), cechDiff M (q + 1) α = 0 →
    ∃ β : Cech M q, cechDiff M q β = α

/-- Total Čech acyclicity of `RMod b k` for `-b ≤ k ≤ -1`. -/
theorem isCechAcyclic_RMod {b : ℕ} (k : ℤ) (hk_lo : -(b : ℤ) ≤ k) (hk_hi : k < 0) :
    IsCechAcyclic (RMod b k) := by
  intro q αc hαc
  rcases lt_trichotomy (q + 1) 0 with hneg | hzero | hpos
  · exact ⟨0, (cech_subsingleton_of_lt (RMod b k) hneg).elim _ _⟩
  · have hq : q = -1 := by omega
    subst hq
    have hαc0 : cechDiff (RMod b k) 0 αc = 0 := hαc
    obtain ⟨x, hx⟩ := cech_RMod_H0_surj k hk_lo αc hαc0
    have hsub : Subsingleton ((RMod b k).comp 0) := by
      change Subsingleton (Homog b (0 + k))
      rw [zero_add]
      exact Homog_subsingleton_of_neg hk_hi
    have hx0 : x = 0 := hsub.elim x 0
    refine ⟨0, ?_⟩
    rw [map_zero, ← hx, hx0, map_zero]
  · exact cech_RMod_exact_succ k hk_lo q (by omega) αc hαc

lemma isCechAcyclicPos_RMod {b : ℕ} (k : ℤ) (hk : -(b : ℤ) ≤ k) :
    IsCechAcyclicPos (RMod b k) :=
  ⟨cech_RMod_exact_succ k hk, cech_RMod_H0_inj k, cech_RMod_H0_surj k hk⟩

lemma isCechAcyclic_zeroGraded (b : ℕ) : IsCechAcyclic (zeroGraded b) := by
  intro q α _
  refine ⟨0, ?_⟩
  funext I
  exact (locMap_subsingleton (zeroGraded b) I.1 (fun _ => inferInstanceAs (Subsingleton PUnit))).elim _ _

lemma isCechAcyclicPos_zeroGraded (b : ℕ) : IsCechAcyclicPos (zeroGraded b) := by
  refine ⟨fun q _ α h => isCechAcyclic_zeroGraded b q α h, fun _ _ _ => rfl, fun α _ => ⟨PUnit.unit, ?_⟩⟩
  funext I
  exact (locMap_subsingleton (zeroGraded b) I.1 (fun _ => inferInstanceAs (Subsingleton PUnit))).elim _ _

/-- Finite product projection `GradedHom (piGraded ι F) (F i)`. -/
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

lemma isCechAcyclic_piGraded {b : ℕ} {ι : Type} [Fintype ι] (F : ι → GradedMod b)
    (hF : ∀ i, IsCechAcyclic (F i)) : IsCechAcyclic (piGraded ι F) := by
  intro q α hα
  have hci : ∀ i : ι, ∃ βi : Cech (F i) q,
      cechDiff (F i) q βi = cechMap (piProjHom F i) (q + 1) α := fun i =>
    hF i q (cechMap (piProjHom F i) (q + 1) α) (by rw [cechMap_comm_diff, hα, map_zero])
  let βi : ∀ i : ι, Cech (F i) q := fun i => Classical.choose (hci i)
  have hβi : ∀ i : ι, cechDiff (F i) q (βi i) = cechMap (piProjHom F i) (q + 1) α :=
    fun i => Classical.choose_spec (hci i)
  have hglue : ∀ I : CechIdx b q, ∃ x : Loc0 (piGraded ι F) I.1,
      ∀ i, locMap (piProjHom F i) I.1 x = βi i I :=
    fun I => loc0_pi_surj F I.1 (fun i => βi i I)
  let β : Cech (piGraded ι F) q := fun I => Classical.choose (hglue I)
  have hβ : ∀ I i, locMap (piProjHom F i) I.1 (β I) = βi i I :=
    fun I => Classical.choose_spec (hglue I)
  refine ⟨β, ?_⟩
  funext J
  apply loc0_pi_ext F J.1
  intro i
  have h1 := congrFun (cechMap_comm_diff (piProjHom F i) q β) J
  have hβmap : cechMap (piProjHom F i) q β = βi i := funext fun I => hβ I i
  have h2 := congrFun (hβi i) J
  change (cechMap (piProjHom F i) (q + 1) (cechDiff (piGraded ι F) q β)) J =
    (cechMap (piProjHom F i) (q + 1) α) J
  rw [← h1, hβmap, h2]

lemma isCechAcyclicPos_piGraded {b : ℕ} {ι : Type} [Fintype ι] (F : ι → GradedMod b)
    (hF : ∀ i, IsCechAcyclicPos (F i)) : IsCechAcyclicPos (piGraded ι F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq α hα
    have hci : ∀ i : ι, ∃ βi : Cech (F i) q,
        cechDiff (F i) q βi = cechMap (piProjHom F i) (q + 1) α := fun i =>
      (hF i).1 q hq (cechMap (piProjHom F i) (q + 1) α) (by rw [cechMap_comm_diff, hα, map_zero])
    let βi : ∀ i : ι, Cech (F i) q := fun i => Classical.choose (hci i)
    have hβi : ∀ i : ι, cechDiff (F i) q (βi i) = cechMap (piProjHom F i) (q + 1) α :=
      fun i => Classical.choose_spec (hci i)
    have hglue : ∀ I : CechIdx b q, ∃ x : Loc0 (piGraded ι F) I.1,
        ∀ i, locMap (piProjHom F i) I.1 x = βi i I :=
      fun I => loc0_pi_surj F I.1 (fun i => βi i I)
    let β : Cech (piGraded ι F) q := fun I => Classical.choose (hglue I)
    have hβ : ∀ I i, locMap (piProjHom F i) I.1 (β I) = βi i I :=
      fun I => Classical.choose_spec (hglue I)
    refine ⟨β, ?_⟩
    funext J
    apply loc0_pi_ext F J.1
    intro i
    have h1 := congrFun (cechMap_comm_diff (piProjHom F i) q β) J
    have hβmap : cechMap (piProjHom F i) q β = βi i := funext fun I => hβ I i
    have h2 := congrFun (hβi i) J
    change (cechMap (piProjHom F i) (q + 1) (cechDiff (piGraded ι F) q β)) J =
      (cechMap (piProjHom F i) (q + 1) α) J
    rw [← h1, hβmap, h2]
  · intro x y hxy
    funext i
    apply (hF i).2.1
    have h := congrArg (cechMap (piProjHom F i) 0) hxy
    rw [cechAug_natural, cechAug_natural] at h
    exact h
  · intro α hα
    have hci : ∀ i : ι, ∃ xi : (F i).comp 0,
        cechAug (F i) xi = cechMap (piProjHom F i) 0 α := fun i =>
      (hF i).2.2 (cechMap (piProjHom F i) 0 α) (by rw [cechMap_comm_diff, hα, map_zero])
    let x : (piGraded ι F).comp 0 := fun i => Classical.choose (hci i)
    refine ⟨x, ?_⟩
    funext I
    apply loc0_pi_ext F I.1
    intro i
    have h1 := congrFun (cechAug_natural (piProjHom F i) x) I
    have h2 := congrFun (Classical.choose_spec (hci i)) I
    exact h1.trans h2

end RModCechCohomology

section TotalComplex

/-- A cochain complex of graded `ℂ[z_0, …, z_b]`-modules. -/
structure GradedCpx (b : ℕ) where
  obj : ℤ → GradedMod b
  d : ∀ p : ℤ, GradedHom (obj p) (obj (p + 1))
  d_comp_d : ∀ (p n : ℤ) (x : (obj p).comp n),
    (d (p + 1)).toFun n ((d p).toFun n x) = 0

/-- Morphism of complexes of graded modules. -/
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

/-- Twist every term of a complex by `k`. -/
def shiftCpx {b : ℕ} (C : GradedCpx b) (k : ℤ) : GradedCpx b where
  obj p := shiftGraded (C.obj p) k
  d p := shiftHom (C.d p) k
  d_comp_d p n x := C.d_comp_d p (n + k) x

def shiftCpxHom {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) (k : ℤ) :
    CpxHom (shiftCpx C k) (shiftCpx D k) where
  f p := shiftHom (φ.f p) k
  comm p n x := φ.comm p (n + k) x

/-- Clean cast-free quasi-isomorphism predicate on a localized open `I`. -/
def IsQisOn {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) (I : Finset (Fin (b + 1))) : Prop :=
  ∀ p : ℤ,
    (∀ y : Loc0 (D.obj (p + 1)) I, locMap (D.d (p + 1)) I y = 0 →
      ∃ (x : Loc0 (C.obj (p + 1)) I) (w : Loc0 (D.obj p) I),
        locMap (C.d (p + 1)) I x = 0 ∧ locMap (φ.f (p + 1)) I x + locMap (D.d p) I w = y) ∧
    (∀ (x : Loc0 (C.obj (p + 1)) I) (w : Loc0 (D.obj p) I),
      locMap (C.d (p + 1)) I x = 0 →
      locMap (φ.f (p + 1)) I x = locMap (D.d p) I w →
      ∃ v : Loc0 (C.obj p) I, locMap (C.d p) I v = x)

/-- Local quasi-isomorphism on all `(b + 1)` standard affine opens `D_+(z_k)`. -/
def IsLocalQis {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) : Prop :=
  ∀ k : Fin (b + 1), IsQisOn φ {k}

lemma locMap_d_comp_d {b : ℕ} (C : GradedCpx b) (I : Finset (Fin (b + 1)))
    (p : ℤ) (x : Loc0 (C.obj p) I) :
    locMap (C.d (p + 1)) I (locMap (C.d p) I x) = 0 := by
  induction x using Quotient.inductionOn' with | h a =>
  change locMk (C.obj (p + 1 + 1)) I a.1 ((C.d (p + 1)).toFun _ ((C.d p).toFun _ a.2)) = 0
  rw [C.d_comp_d, locMk_zero]

lemma locMap_comm_cpxHom {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) (I : Finset (Fin (b + 1)))
    (p : ℤ) (x : Loc0 (C.obj p) I) :
    locMap (D.d p) I (locMap (φ.f p) I x) = locMap (φ.f (p + 1)) I (locMap (C.d p) I x) := by
  induction x using Quotient.inductionOn' with | h a =>
  change locMk (D.obj (p + 1)) I a.1 ((D.d p).toFun _ ((φ.f p).toFun _ a.2)) =
    locMk (D.obj (p + 1)) I a.1 ((φ.f (p + 1)).toFun _ ((C.d p).toFun _ a.2))
  rw [φ.comm]

/-- Quasi-isomorphism on `{k}` propagates to every `I ∋ k` via the explicit inverse `invU`. -/
lemma isQisOn_of_mem {b : ℕ} {C D : GradedCpx b} {φ : CpxHom C D}
    {I : Finset (Fin (b + 1))} {k : Fin (b + 1)} (hk : k ∈ I) (h : IsQisOn φ {k}) :
    IsQisOn φ I := by
  have hsub : {k} ⊆ I := Finset.singleton_subset_iff.mpr hk
  intro p
  refine ⟨?_, ?_⟩
  · intro y hy
    induction y using Quotient.inductionOn' with | h a =>
    change locMap (D.d (p + 1)) I (locMk (D.obj (p + 1)) I a.1 a.2) = 0 at hy
    rw [locMap_locMk] at hy
    change locMk _ I a.1 _ = locMk _ I 0 0 at hy
    rw [locMk_eq_iff] at hy
    rcases hy with ⟨N, h1, _, hdy0⟩
    rw [map_zero] at hdy0
    let yN : (D.obj (p + 1)).comp ((N : ℤ) * I.card) := locStep (D.obj (p + 1)) I h1 a.2
    have hdyN : (D.d (p + 1)).toFun ((N : ℤ) * I.card) yN = 0 := by
      dsimp [yN]; rw [locStep_comm_hom]; exact hdy0
    let yk : Loc0 (D.obj (p + 1)) {k} :=
      locMk (D.obj (p + 1)) {k} (N * I.card) (castComp (D.obj (p + 1)) (by simp) yN)
    have hdyk : locMap (D.d (p + 1)) {k} yk = 0 := by
      dsimp [yk]
      rw [locMap_locMk, (D.d (p + 1)).comm_castComp, hdyN, map_zero, locMk_zero]
    obtain ⟨xk, wk, hdxk, heqk⟩ := (h p).1 yk hdyk
    refine ⟨invU (C.obj (p + 1)) hk N (locRes (C.obj (p + 1)) hsub xk),
            invU (D.obj p) hk N (locRes (D.obj p) hsub wk), ?_, ?_⟩
    · have h1 := DFunLike.congr_fun (invU_natural (C.d (p + 1)) hk N) (locRes (C.obj (p + 1)) hsub xk)
      have h2 := DFunLike.congr_fun (locRes_natural (C.d (p + 1)) hsub) xk
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h1, h2, hdxk, map_zero, map_zero]
    · have hstep1 :
          locMap (φ.f (p + 1)) I (invU (C.obj (p + 1)) hk N (locRes (C.obj (p + 1)) hsub xk)) +
          locMap (D.d p) I (invU (D.obj p) hk N (locRes (D.obj p) hsub wk)) =
          invU (D.obj (p + 1)) hk N (locRes (D.obj (p + 1)) hsub
            (locMap (φ.f (p + 1)) {k} xk + locMap (D.d p) {k} wk)) := by
        simp only [map_add]
        congr 1
        · have h1 := DFunLike.congr_fun (invU_natural (φ.f (p + 1)) hk N) (locRes (C.obj (p + 1)) hsub xk)
          have h2 := DFunLike.congr_fun (locRes_natural (φ.f (p + 1)) hsub) xk
          simp only [LinearMap.comp_apply] at h1 h2
          rw [h1, h2]
        · have h1 := DFunLike.congr_fun (invU_natural (D.d p) hk N) (locRes (D.obj p) hsub wk)
          have h2 := DFunLike.congr_fun (locRes_natural (D.d p) hsub) wk
          simp only [LinearMap.comp_apply] at h1 h2
          rw [h1, h2]
      rw [hstep1, heqk]
      dsimp [yk]
      rw [invU_locRes_singleton (D.obj (p + 1)) hk N yN]
      dsimp [yN]
      exact locMk_step (D.obj (p + 1)) I h1 a.2
  · intro x w hdx hfw
    induction x using Quotient.inductionOn' with | h a =>
    induction w using Quotient.inductionOn' with | h c =>
    change locMap (C.d (p + 1)) I (locMk (C.obj (p + 1)) I a.1 a.2) = 0 at hdx
    change locMap (φ.f (p + 1)) I (locMk (C.obj (p + 1)) I a.1 a.2) =
      locMap (D.d p) I (locMk (D.obj p) I c.1 c.2) at hfw
    rw [locMap_locMk] at hdx hfw
    rw [locMap_locMk] at hfw
    have hdx' : locMk (C.obj (p + 1 + 1)) I a.1 ((C.d (p + 1)).toFun _ a.2) = locMk _ I 0 0 := hdx
    rw [locMk_eq_iff] at hdx' hfw
    rcases hdx' with ⟨N₁, ha₁, _, hda0⟩
    rcases hfw with ⟨N₂, ha₂, hc₂, hfa⟩
    rw [map_zero] at hda0
    let N := max N₁ N₂
    have haN : a.1 ≤ N := le_trans ha₁ (le_max_left _ _)
    have hcN : c.1 ≤ N := le_trans hc₂ (le_max_right _ _)
    let xN : (C.obj (p + 1)).comp ((N : ℤ) * I.card) := locStep (C.obj (p + 1)) I haN a.2
    let wN : (D.obj p).comp ((N : ℤ) * I.card) := locStep (D.obj p) I hcN c.2
    have hdxN : (C.d (p + 1)).toFun ((N : ℤ) * I.card) xN = 0 := by
      dsimp [xN]
      rw [locStep_comm_hom, ← locStep_trans _ I ha₁ (le_max_left N₁ N₂), hda0, map_zero]
    have hfwN : (φ.f (p + 1)).toFun ((N : ℤ) * I.card) xN =
        (D.d p).toFun ((N : ℤ) * I.card) wN := by
      dsimp [xN, wN]
      rw [locStep_comm_hom, locStep_comm_hom,
          ← locStep_trans _ I ha₂ (le_max_right N₁ N₂), hfa,
          locStep_trans _ I hc₂ (le_max_right N₁ N₂)]
    let xk : Loc0 (C.obj (p + 1)) {k} :=
      locMk (C.obj (p + 1)) {k} (N * I.card) (castComp (C.obj (p + 1)) (by simp) xN)
    let wk : Loc0 (D.obj p) {k} :=
      locMk (D.obj p) {k} (N * I.card) (castComp (D.obj p) (by simp) wN)
    have hdxk : locMap (C.d (p + 1)) {k} xk = 0 := by
      dsimp [xk]; rw [locMap_locMk, (C.d (p + 1)).comm_castComp, hdxN, map_zero, locMk_zero]
    have hfwk : locMap (φ.f (p + 1)) {k} xk = locMap (D.d p) {k} wk := by
      dsimp [xk, wk]
      rw [locMap_locMk, locMap_locMk, (φ.f (p + 1)).comm_castComp, (D.d p).comm_castComp, hfwN]
    obtain ⟨vk, hvk⟩ := (h p).2 xk wk hdxk hfwk
    refine ⟨invU (C.obj p) hk N (locRes (C.obj p) hsub vk), ?_⟩
    have h1 := DFunLike.congr_fun (invU_natural (C.d p) hk N) (locRes (C.obj p) hsub vk)
    have h2 := DFunLike.congr_fun (locRes_natural (C.d p) hsub) vk
    simp only [LinearMap.comp_apply] at h1 h2
    rw [h1, h2, hvk]
    dsimp [xk]
    rw [invU_locRes_singleton (C.obj (p + 1)) hk N xN]
    dsimp [xN]
    exact locMk_step (C.obj (p + 1)) I haN a.2

/-- Columnwise quasi-isomorphism on `Cech (·) q` for every `q : ℤ` from `IsLocalQis`. -/
lemma isQis_cech_col {b : ℕ} {C D : GradedCpx b} {φ : CpxHom C D} (hφ : IsLocalQis φ) (q p : ℤ) :
    (∀ y : Cech (D.obj (p + 1)) q, cechMap (D.d (p + 1)) q y = 0 →
      ∃ (x : Cech (C.obj (p + 1)) q) (w : Cech (D.obj p) q),
        cechMap (C.d (p + 1)) q x = 0 ∧ cechMap (φ.f (p + 1)) q x + cechMap (D.d p) q w = y) ∧
    (∀ (x : Cech (C.obj (p + 1)) q) (w : Cech (D.obj p) q),
      cechMap (C.d (p + 1)) q x = 0 →
      cechMap (φ.f (p + 1)) q x = cechMap (D.d p) q w →
      ∃ v : Cech (C.obj p) q, cechMap (C.d p) q v = x) := by
  have hI : ∀ I : CechIdx b q, IsQisOn φ I.1 := by
    intro I
    have hpos : 0 < I.1.card := by
      have hq0 := I.2.1
      have hcard := I.2.2
      omega
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    exact isQisOn_of_mem hk (hφ k)
  refine ⟨?_, ?_⟩
  · intro y hy
    have hpt : ∀ I : CechIdx b q, ∃ xI : Loc0 (C.obj (p + 1)) I.1, ∃ wI : Loc0 (D.obj p) I.1,
        locMap (C.d (p + 1)) I.1 xI = 0 ∧ locMap (φ.f (p + 1)) I.1 xI + locMap (D.d p) I.1 wI = y I :=
      fun I => (hI I p).1 (y I) (congrFun hy I)
    refine ⟨fun I => Classical.choose (hpt I),
            fun I => Classical.choose (Classical.choose_spec (hpt I)), ?_, ?_⟩
    · funext I; exact (Classical.choose_spec (Classical.choose_spec (hpt I))).1
    · funext I; exact (Classical.choose_spec (Classical.choose_spec (hpt I))).2
  · intro x w hdx hfw
    have hpt : ∀ I : CechIdx b q, ∃ vI : Loc0 (C.obj p) I.1, locMap (C.d p) I.1 vI = x I :=
      fun I => (hI I p).2 (x I) (w I) (congrFun hdx I) (congrFun hfw I)
    refine ⟨fun I => Classical.choose (hpt I), ?_⟩
    funext I; exact Classical.choose_spec (hpt I)

/-- Degree-`n` total Čech cochain group `Tot C n = ∏_{p : ℤ} Č^{n - p}(C^p)`. -/
abbrev Tot {b : ℕ} (C : GradedCpx b) (n : ℤ) : Type :=
  ∀ p : ℤ, Cech (C.obj p) (n - p)

/-- Cast between equal Čech degrees `Cech M q₁ →ₗ[ℂ] Cech M q₂`. -/
def castCech {b : ℕ} (M : GradedMod b) {q₁ q₂ : ℤ} (h : q₁ = q₂) :
    Cech M q₁ →ₗ[ℂ] Cech M q₂ :=
  h ▸ LinearMap.id

lemma castCech_rfl {b : ℕ} (M : GradedMod b) (q : ℤ) (α : Cech M q) :
    castCech M rfl α = α := rfl

lemma castCech_trans {b : ℕ} (M : GradedMod b) {q₁ q₂ q₃ : ℤ} (h₁ : q₁ = q₂) (h₂ : q₂ = q₃)
    (α : Cech M q₁) : castCech M h₂ (castCech M h₁ α) = castCech M (h₁.trans h₂) α := by
  subst h₁; subst h₂; rfl

lemma castCech_cechMap {b : ℕ} {M N : GradedMod b} (f : GradedHom M N) {q₁ q₂ : ℤ} (h : q₁ = q₂)
    (α : Cech M q₁) :
    cechMap f q₂ (castCech M h α) = castCech N h (cechMap f q₁ α) := by
  subst h; rfl

lemma castCech_cechDiff {b : ℕ} (M : GradedMod b) {q₁ q₂ : ℤ} (h : q₁ = q₂) (α : Cech M q₁) :
    cechDiff M q₂ (castCech M h α) = castCech M (congrArg (· + 1) h) (cechDiff M q₁ α) := by
  subst h; rfl

lemma castCech_eq_zero_iff {b : ℕ} (M : GradedMod b) {q₁ q₂ : ℤ} (h : q₁ = q₂) (α : Cech M q₁) :
    castCech M h α = 0 ↔ α = 0 := by
  subst h; rfl

/-- Cast between equal complex object indices `Cech (C.obj p₁) q →ₗ[ℂ] Cech (C.obj p₂) q`. -/
def castObj {b : ℕ} (C : GradedCpx b) {p₁ p₂ : ℤ} (h : p₁ = p₂) (q : ℤ) :
    Cech (C.obj p₁) q →ₗ[ℂ] Cech (C.obj p₂) q :=
  h ▸ LinearMap.id

lemma castObj_rfl {b : ℕ} (C : GradedCpx b) (p q : ℤ) (x : Cech (C.obj p) q) :
    castObj C rfl q x = x := rfl

lemma castObj_castCech {b : ℕ} (C : GradedCpx b) {p₁ p₂ : ℤ} (hp : p₁ = p₂)
    {q₁ q₂ : ℤ} (hq : q₁ = q₂) (x : Cech (C.obj p₁) q₁) :
    castObj C hp q₂ (castCech (C.obj p₁) hq x) =
      castCech (C.obj p₂) hq (castObj C hp q₁ x) := by
  subst hp; subst hq; rfl

lemma castObj_cechMap_f {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) {p₁ p₂ : ℤ} (h : p₁ = p₂)
    (q : ℤ) (x : Cech (C.obj p₁) q) :
    castObj D h q (cechMap (φ.f p₁) q x) = cechMap (φ.f p₂) q (castObj C h q x) := by
  subst h; rfl

lemma castObj_eq_zero_iff {b : ℕ} (C : GradedCpx b) {p₁ p₂ : ℤ} (h : p₁ = p₂) (q : ℤ)
    (x : Cech (C.obj p₁) q) : castObj C h q x = 0 ↔ x = 0 := by
  subst h; rfl

lemma isQis_cech_col_eq {b : ℕ} {C D : GradedCpx b} {φ : CpxHom C D} (hφ : IsLocalQis φ)
    (q : ℤ) {p₁ p₂ : ℤ} (h : p₁ + 1 = p₂) :
    (∀ y : Cech (D.obj p₂) q, cechMap (D.d p₂) q y = 0 →
      ∃ (x : Cech (C.obj p₂) q) (w : Cech (D.obj p₁) q),
        cechMap (C.d p₂) q x = 0 ∧
        cechMap (φ.f p₂) q x + castObj D h q (cechMap (D.d p₁) q w) = y) ∧
    (∀ (x : Cech (C.obj p₂) q) (w : Cech (D.obj p₁) q),
      cechMap (C.d p₂) q x = 0 →
      cechMap (φ.f p₂) q x = castObj D h q (cechMap (D.d p₁) q w) →
      ∃ v : Cech (C.obj p₁) q,
        castObj C h q (cechMap (C.d p₁) q v) = x) := by
  subst h
  simpa [castObj_rfl] using isQis_cech_col hφ q p₁

lemma isQis_cech_col_at {b : ℕ} {C D : GradedCpx b} {φ : CpxHom C D} (hφ : IsLocalQis φ)
    (q p₀ : ℤ) :
    (∀ y : Cech (D.obj p₀) q, cechMap (D.d p₀) q y = 0 →
      ∃ (x : Cech (C.obj p₀) q) (w : Cech (D.obj (p₀ - 1)) q),
        cechMap (C.d p₀) q x = 0 ∧
        cechMap (φ.f p₀) q x + castObj D (sub_add_cancel p₀ 1) q (cechMap (D.d (p₀ - 1)) q w) = y) ∧
    (∀ (x : Cech (C.obj p₀) q) (w : Cech (D.obj (p₀ - 1)) q),
      cechMap (C.d p₀) q x = 0 →
      cechMap (φ.f p₀) q x = castObj D (sub_add_cancel p₀ 1) q (cechMap (D.d (p₀ - 1)) q w) →
      ∃ v : Cech (C.obj (p₀ - 1)) q,
        castObj C (sub_add_cancel p₀ 1) q (cechMap (C.d (p₀ - 1)) q v) = x) :=
  isQis_cech_col_eq hφ q (sub_add_cancel p₀ 1)

/-- Cast between equal total degrees `Tot C n₁ →ₗ[ℂ] Tot C n₂`. -/
def castTot {b : ℕ} (C : GradedCpx b) {n₁ n₂ : ℤ} (h : n₁ = n₂) :
    Tot C n₁ →ₗ[ℂ] Tot C n₂ where
  toFun α p := castCech (C.obj p) (by omega) (α p)
  map_add' _ _ := by funext p; exact map_add _ _ _
  map_smul' c α := by funext p; exact map_smul _ c (α p)

/-- Sign `(-1 : ℂ)^p` for `p : ℤ` (`1` if `2 ∣ p`, `-1` otherwise). -/
def intSign (p : ℤ) : ℂ :=
  if p % 2 = 0 then 1 else -1

lemma intSign_add_one (p : ℤ) : intSign (p + 1) = -intSign p := by
  dsimp [intSign]
  have h : (p + 1) % 2 = 0 ↔ p % 2 ≠ 0 := by omega
  by_cases hp : p % 2 = 0
  · have h1 : (p + 1) % 2 ≠ 0 := fun h' => (h.mp h') hp
    rw [if_neg h1, if_pos hp]
  · have h1 : (p + 1) % 2 = 0 := h.mpr hp
    rw [if_pos h1, if_neg hp]; norm_num

lemma intSign_sq (p : ℤ) : intSign p * intSign p = 1 := by
  dsimp [intSign]; split_ifs <;> norm_num

lemma intSign_ne_zero (p : ℤ) : intSign p ≠ 0 := by
  dsimp [intSign]; split_ifs <;> norm_num

lemma castObj_cech_step {b : ℕ} (C : GradedCpx b) (n : ℤ) {p₁ p₂ : ℤ} (h : p₁ = p₂)
    (α : Tot C n) :
    castObj C (by omega : p₁ + 1 = p₂ + 1) (n + 1 - (p₂ + 1))
      (castCech (C.obj (p₁ + 1)) (by omega) (cechMap (C.d p₁) (n - p₁) (α p₁))) =
    castCech (C.obj (p₂ + 1)) (by omega) (cechMap (C.d p₂) (n - p₂) (α p₂)) := by
  subst h; rfl

/-- Total differential `totDiff C n : Tot C n →ₗ[ℂ] Tot C (n + 1)`. -/
def totDiff {b : ℕ} (C : GradedCpx b) (n : ℤ) : Tot C n →ₗ[ℂ] Tot C (n + 1) where
  toFun α p :=
    castObj C (sub_add_cancel p 1) (n + 1 - p)
      (castCech (C.obj ((p - 1) + 1)) (by omega)
        (cechMap (C.d (p - 1)) (n - (p - 1)) (α (p - 1)))) +
    intSign p • castCech (C.obj p) (by omega) (cechDiff (C.obj p) (n - p) (α p))
  map_add' α β := by
    funext p
    simp only [Pi.add_apply, map_add, smul_add]
    abel
  map_smul' c α := by
    funext p
    simp only [Pi.smul_apply, map_smul, smul_add, RingHom.id_apply, smul_comm (intSign p) c]

/-- Coordinate formula for `totDiff C n α` at `p`. -/
lemma totDiff_apply {b : ℕ} (C : GradedCpx b) (n p : ℤ) (α : Tot C n) :
    totDiff C n α p =
      castObj C (sub_add_cancel p 1) (n + 1 - p)
        (castCech (C.obj ((p - 1) + 1)) (by omega)
          (cechMap (C.d (p - 1)) (n - (p - 1)) (α (p - 1)))) +
      intSign p • castCech (C.obj p) (by omega) (cechDiff (C.obj p) (n - p) (α p)) := rfl

/-- Coordinate formula for `totDiff C n α` at `p + 1` (cast-free in `obj`!). -/
lemma totDiff_apply_succ {b : ℕ} (C : GradedCpx b) (n p : ℤ) (α : Tot C n) :
    totDiff C n α (p + 1) =
      castCech (C.obj (p + 1)) (by omega) (cechMap (C.d p) (n - p) (α p)) +
      intSign (p + 1) • castCech (C.obj (p + 1)) (by omega)
        (cechDiff (C.obj (p + 1)) (n - (p + 1)) (α (p + 1))) := by
  dsimp [totDiff]
  congr 1
  exact castObj_cech_step C n (add_sub_cancel_right p 1) α

/-- Functoriality of `Tot` on `CpxHom`. -/
def totMap {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) (n : ℤ) :
    Tot C n →ₗ[ℂ] Tot D n where
  toFun α p := cechMap (φ.f p) (n - p) (α p)
  map_add' _ _ := by funext p; exact map_add _ _ _
  map_smul' c α := by funext p; exact map_smul (cechMap (φ.f p) (n - p)) c (α p)

lemma totMap_comm_diff {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) (n : ℤ) (α : Tot C n) :
    totDiff D n (totMap φ n α) = totMap φ (n + 1) (totDiff C n α) := by
  funext p'
  have hp' : p' = (p' - 1) + 1 := (sub_add_cancel p' 1).symm
  rw [hp']
  set p := p' - 1
  change totDiff D n (totMap φ n α) (p + 1) =
    cechMap (φ.f (p + 1)) (n + 1 - (p + 1)) (totDiff C n α (p + 1))
  rw [totDiff_apply_succ, totDiff_apply_succ]
  simp only [totMap, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, castCech_cechMap]
  congr 1
  · congr 1
    funext I
    exact locMap_comm_cpxHom φ I.1 p (α p I)
  · congr 2
    exact cechMap_comm_diff (φ.f (p + 1)) (n - (p + 1)) (α (p + 1))

lemma totDiff_comp_totDiff {b : ℕ} (C : GradedCpx b) (n : ℤ) (α : Tot C n) :
    totDiff C (n + 1) (totDiff C n α) = 0 := by
  funext p''
  have hp'' : p'' = ((p'' - 2) + 1) + 1 := by omega
  rw [hp'']
  set p := p'' - 2
  change totDiff C (n + 1) (totDiff C n α) (p + 1 + 1) = 0
  rw [totDiff_apply_succ, totDiff_apply_succ, totDiff_apply_succ]
  simp only [map_add, map_smul, castCech_cechMap, castCech_cechDiff, castCech_trans, smul_add,
    smul_smul]
  have hd2 : cechMap (C.d (p + 1)) (n - p) (cechMap (C.d p) (n - p) (α p)) = 0 := by
    funext I; exact locMap_d_comp_d C I.1 p (α p I)
  have hdv2 : cechDiff (C.obj (p + 1 + 1)) (n - (p + 1 + 1) + 1)
      (cechDiff (C.obj (p + 1 + 1)) (n - (p + 1 + 1)) (α (p + 1 + 1))) = 0 :=
    cechDiff_comp_cechDiff _ _ _
  have hcomm : cechDiff (C.obj (p + 1 + 1)) (n - (p + 1))
      (cechMap (C.d (p + 1)) (n - (p + 1)) (α (p + 1))) =
      cechMap (C.d (p + 1)) (n - (p + 1) + 1)
        (cechDiff (C.obj (p + 1)) (n - (p + 1)) (α (p + 1))) :=
    cechMap_comm_diff (C.d (p + 1)) (n - (p + 1)) (α (p + 1))
  rw [hd2, map_zero, zero_add, hdv2, map_zero, smul_zero, add_zero, hcomm,
      intSign_add_one (p + 1), neg_smul, add_neg_cancel]

/-- Cast-free total acyclicity at degree `n + 1` (`H^{n+1}(Tot C) = 0`). -/
def TotAcyclicAt {b : ℕ} (C : GradedCpx b) (n : ℤ) : Prop :=
  ∀ x : Tot C (n + 1), totDiff C (n + 1) x = 0 → ∃ v : Tot C n, totDiff C n v = x

/-- Single-coordinate update in `Tot C n` at index `p₀`. -/
def totSingle {b : ℕ} (C : GradedCpx b) (n p₀ : ℤ) (a : Cech (C.obj p₀) (n - p₀)) : Tot C n :=
  fun p => if hp : p = p₀ then hp.symm ▸ a else 0

lemma totSingle_apply_self {b : ℕ} (C : GradedCpx b) (n p₀ : ℤ) (a : Cech (C.obj p₀) (n - p₀)) :
    totSingle C n p₀ a p₀ = a := by
  simp [totSingle]

lemma totSingle_apply_ne {b : ℕ} (C : GradedCpx b) (n p₀ : ℤ) (a : Cech (C.obj p₀) (n - p₀))
    {p : ℤ} (hp : p ≠ p₀) : totSingle C n p₀ a p = 0 := by
  dsimp [totSingle]; rw [dif_neg hp]

lemma totDiff_castTot {b : ℕ} (C : GradedCpx b) {n₁ n₂ : ℤ} (h : n₁ = n₂) (α : Tot C n₁) :
    totDiff C n₂ (castTot C h α) = castTot C (congrArg (· + 1) h) (totDiff C n₁ α) := by
  subst h; funext p; rfl

lemma totDiff_totSingle_self {b : ℕ} (C : GradedCpx b) (n p₀ : ℤ)
    (a : Cech (C.obj p₀) (n - p₀)) :
    totDiff C n (totSingle C n p₀ a) p₀ =
      intSign p₀ • castCech (C.obj p₀) (by omega) (cechDiff (C.obj p₀) (n - p₀) a) := by
  dsimp [totDiff]
  rw [totSingle_apply_ne C n p₀ a (by omega), totSingle_apply_self,
      map_zero, map_zero, map_zero, zero_add]

lemma totDiff_totSingle_succ {b : ℕ} (C : GradedCpx b) (n p₀ : ℤ)
    (a : Cech (C.obj p₀) (n - p₀)) :
    totDiff C n (totSingle C n p₀ a) (p₀ + 1) =
      castCech (C.obj (p₀ + 1)) (by omega) (cechMap (C.d p₀) (n - p₀) a) := by
  rw [totDiff_apply_succ, totSingle_apply_self, totSingle_apply_ne C n p₀ a (by omega),
      map_zero, map_zero, smul_zero, add_zero]

lemma totDiff_totSingle_pred {b : ℕ} (C : GradedCpx b) (n p₀ : ℤ)
    (a : Cech (C.obj (p₀ - 1)) (n - (p₀ - 1))) :
    totDiff C n (totSingle C n (p₀ - 1) a) p₀ =
      castObj C (sub_add_cancel p₀ 1) (n + 1 - p₀)
        (castCech (C.obj ((p₀ - 1) + 1)) (by omega)
          (cechMap (C.d (p₀ - 1)) (n - (p₀ - 1)) a)) := by
  dsimp [totDiff]
  rw [totSingle_apply_self, totSingle_apply_ne C n (p₀ - 1) a (by omega),
      map_zero, map_zero, smul_zero, add_zero]

lemma totDiff_totSingle_other {b : ℕ} (C : GradedCpx b) (n p₀ : ℤ)
    (a : Cech (C.obj p₀) (n - p₀)) {p : ℤ} (hp1 : p ≠ p₀) (hp2 : p ≠ p₀ + 1) :
    totDiff C n (totSingle C n p₀ a) p = 0 := by
  have hpeq : p = (p - 1) + 1 := (sub_add_cancel p 1).symm
  rw [hpeq, totDiff_apply_succ,
      totSingle_apply_ne C n p₀ a (by omega),
      totSingle_apply_ne C n p₀ a (by omega),
      map_zero, map_zero, map_zero, map_zero, smul_zero, add_zero]

lemma cechDiff_eq_zero_of_totDiff_zero_pred {b : ℕ} (C : GradedCpx b) (n p₀ : ℤ)
    (α : Tot C n) (hprev : α (p₀ - 1) = 0) (htot : totDiff C n α p₀ = 0) :
    cechDiff (C.obj p₀) (n - p₀) (α p₀) = 0 := by
  dsimp [totDiff] at htot
  rw [hprev, map_zero, map_zero, map_zero, zero_add] at htot
  exact (castCech_eq_zero_iff _ _ _).mp
    ((smul_eq_zero.mp htot).resolve_left (intSign_ne_zero _))

/-- Surjectivity of `totMap φ` on `H^{n+1}(Tot)` from `IsLocalQis φ`. -/
theorem tot_surj_of_isLocalQis {b : ℕ} {C D : GradedCpx b} {φ : CpxHom C D}
    (hφ : IsLocalQis φ) (n : ℤ) (y : Tot D (n + 1)) (hy : totDiff D (n + 1) y = 0) :
    ∃ (x : Tot C (n + 1)) (w : Tot D n),
      totDiff C (n + 1) x = 0 ∧ totMap φ (n + 1) x + totDiff D n w = y := by
  have hind : ∀ k : ℕ, ∃ (x : Tot C (n + 1)) (w : Tot D n),
      (∀ p : ℤ, (n + 1) - p < (k : ℤ) → (totMap φ (n + 1) x + totDiff D n w) p = y p) ∧
      (∀ p : ℤ, (n + 1 + 1) - p < (k : ℤ) → totDiff C (n + 1) x p = 0) ∧
      (∀ p : ℤ, (k : ℤ) ≤ (n + 1) - p → x p = 0) ∧
      (∀ p : ℤ, (k : ℤ) ≤ n - p → w p = 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, 0, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
      · intro p hp; exact (cech_subsingleton_of_lt (D.obj p) hp).elim _ _
      · intro p hp; exact (cech_subsingleton_of_lt (C.obj p) hp).elim _ _
    | succ k ih =>
      rcases ih with ⟨x, w, hxy, hdx, hx0, hw0⟩
      let p₀ : ℤ := (n + 1) - (k : ℤ)
      let errX : Cech (C.obj (p₀ + 1)) (k : ℤ) :=
        castCech (C.obj (p₀ + 1)) (by dsimp [p₀]; omega) (totDiff C (n + 1) x (p₀ + 1))
      have hd_errX : cechMap (C.d (p₀ + 1)) (k : ℤ) errX = 0 := by
        have h0 := congrFun (totDiff_comp_totDiff C (n + 1) x) (p₀ + 1 + 1)
        rw [totDiff_apply_succ, hdx (p₀ + 1 + 1) (by dsimp [p₀]; omega),
            map_zero, map_zero, smul_zero, add_zero] at h0
        have h1 := (castCech_eq_zero_iff _ _ _).mp h0
        dsimp [errX]; rw [castCech_cechMap, h1, map_zero]
      let r0 : Cech (D.obj p₀) (k : ℤ) :=
        castCech (D.obj p₀) (by dsimp [p₀]; omega) (y p₀ - totDiff D n w p₀)
      have hphi_errX : cechMap (φ.f (p₀ + 1)) (k : ℤ) errX = cechMap (D.d p₀) (k : ℤ) (-r0) := by
        have hpt : totMap φ (n + 1 + 1) (totDiff C (n + 1) x) (p₀ + 1) =
            totDiff D (n + 1) (totMap φ (n + 1) x + totDiff D n w - y) (p₀ + 1) := by
          rw [← totMap_comm_diff, map_sub, map_add, totDiff_comp_totDiff, hy, add_zero, sub_zero]
        rw [totDiff_apply_succ] at hpt
        have hd1 : (totMap φ (n + 1) x + totDiff D n w - y) (p₀ + 1) = 0 := by
          simp only [Pi.sub_apply, Pi.add_apply]
          exact sub_eq_zero.mpr (hxy (p₀ + 1) (by dsimp [p₀]; omega))
        have hxp0 : x p₀ = 0 := hx0 p₀ (by dsimp [p₀]; omega)
        have hd0 : (totMap φ (n + 1) x + totDiff D n w - y) p₀ = -(y p₀ - totDiff D n w p₀) := by
          simp only [Pi.sub_apply, Pi.add_apply, totMap, LinearMap.coe_mk, AddHom.coe_mk,
            hxp0, map_zero, zero_add]
          abel
        rw [hd1, map_zero, map_zero, smul_zero, add_zero, hd0] at hpt
        have hpt' := congrArg
          (castCech (D.obj (p₀ + 1)) (by dsimp [p₀]; omega : (n + 1 + 1) - (p₀ + 1) = (k : ℤ))) hpt
        dsimp [errX, r0]
        simpa [totMap, castCech_trans, castCech_cechMap, map_neg] using hpt'
      obtain ⟨x₁, hx₁⟩ := (isQis_cech_col hφ (k : ℤ) p₀).2 errX (-r0) hd_errX hphi_errX
      let remY : Cech (D.obj p₀) (k : ℤ) := r0 + cechMap (φ.f p₀) (k : ℤ) x₁
      have hd_remY : cechMap (D.d p₀) (k : ℤ) remY = 0 := by
        dsimp [remY]; rw [map_add]
        have hcm : cechMap (D.d p₀) (k : ℤ) (cechMap (φ.f p₀) (k : ℤ) x₁) =
            cechMap (φ.f (p₀ + 1)) (k : ℤ) (cechMap (C.d p₀) (k : ℤ) x₁) := by
          funext I; exact locMap_comm_cpxHom φ I.1 p₀ (x₁ I)
        rw [hcm, hx₁, hphi_errX, map_neg, add_neg_cancel]
      obtain ⟨x₂, w₁, hdx₂, heq₂⟩ := (isQis_cech_col_at hφ (k : ℤ) p₀).1 remY hd_remY
      let dx : Tot C (n + 1) := totSingle C (n + 1) p₀
        (castCech (C.obj p₀) (by dsimp [p₀]; omega) (x₂ - x₁))
      let dw : Tot D n := totSingle D n (p₀ - 1)
        (castCech (D.obj (p₀ - 1)) (by dsimp [p₀]; omega) w₁)
      refine ⟨x + dx, w + dw, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases lt_or_eq_of_le (by omega : (n + 1) - p ≤ (k : ℤ)) with hlt | heq
        · have hp_ne : p ≠ p₀ := by dsimp [p₀]; omega
          have hp_ne_pm : p ≠ p₀ - 1 := by dsimp [p₀]; omega
          have hp_ne_pms : p ≠ (p₀ - 1) + 1 := by dsimp [p₀]; omega
          dsimp only [dx, dw]
          simp only [map_add, Pi.add_apply, totMap, LinearMap.coe_mk, AddHom.coe_mk,
            totSingle_apply_ne C (n + 1) p₀ _ hp_ne, map_zero, add_zero,
            totDiff_totSingle_other D n (p₀ - 1) _ hp_ne_pm hp_ne_pms]
          exact hxy p hlt
        · have hp0 : p = p₀ := by dsimp [p₀]; omega
          subst hp0
          have hxp0 : x p₀ = 0 := hx0 p₀ (by dsimp [p₀]; omega)
          have hdw_eval : totDiff D n dw p₀ =
              castCech (D.obj p₀) (by dsimp [p₀]; omega)
                (castObj D (sub_add_cancel p₀ 1) (k : ℤ) (cechMap (D.d (p₀ - 1)) (k : ℤ) w₁)) := by
            dsimp [dw]
            rw [totDiff_totSingle_pred, castCech_cechMap, castCech_trans, castObj_castCech]
          have hrem : castCech (D.obj p₀) (by dsimp [p₀]; omega) remY =
              (y p₀ - totDiff D n w p₀) +
              castCech (D.obj p₀) (by dsimp [p₀]; omega) (cechMap (φ.f p₀) (k : ℤ) x₁) := by
            dsimp [remY, r0]; rw [map_add, castCech_trans, castCech_rfl]
          have hkq : (k : ℤ) = (n + 1) - p₀ := by dsimp [p₀]; omega
          have heq₂' :
              castCech (D.obj p₀) hkq (cechMap (φ.f p₀) (k : ℤ) x₂) +
              castCech (D.obj p₀) hkq
                (castObj D (sub_add_cancel p₀ 1) (k : ℤ) (cechMap (D.d (p₀ - 1)) (k : ℤ) w₁)) =
              castCech (D.obj p₀) hkq remY := by
            rw [← map_add, heq₂]
          simp only [map_add, Pi.add_apply, totMap, LinearMap.coe_mk, AddHom.coe_mk,
            hxp0, map_zero, zero_add, hdw_eval, dx, totSingle_apply_self, castCech_cechMap, map_sub]
          calc
            (castCech (D.obj p₀) hkq (cechMap (φ.f p₀) (k : ℤ) x₂) -
              castCech (D.obj p₀) hkq (cechMap (φ.f p₀) (k : ℤ) x₁)) +
            (totDiff D n w p₀ +
              castCech (D.obj p₀) hkq
                (castObj D (sub_add_cancel p₀ 1) (k : ℤ) (cechMap (D.d (p₀ - 1)) (k : ℤ) w₁)))
                = (castCech (D.obj p₀) hkq (cechMap (φ.f p₀) (k : ℤ) x₂) +
                    castCech (D.obj p₀) hkq
                      (castObj D (sub_add_cancel p₀ 1) (k : ℤ) (cechMap (D.d (p₀ - 1)) (k : ℤ) w₁))) -
                  castCech (D.obj p₀) hkq (cechMap (φ.f p₀) (k : ℤ) x₁) +
                  totDiff D n w p₀ := by abel
            _ = castCech (D.obj p₀) hkq remY -
                  castCech (D.obj p₀) hkq (cechMap (φ.f p₀) (k : ℤ) x₁) +
                  totDiff D n w p₀ := by rw [heq₂']
            _ = y p₀ := by rw [hrem]; abel
      · intro p hp
        rcases lt_or_eq_of_le (by omega : (n + 1 + 1) - p ≤ (k : ℤ)) with hlt | heq
        · dsimp only [dx]
          rw [map_add, Pi.add_apply, hdx p hlt, zero_add]
          exact totDiff_totSingle_other C (n + 1) p₀ _ (by dsimp [p₀]; omega) (by dsimp [p₀]; omega)
        · have hp1 : p = p₀ + 1 := by dsimp [p₀]; omega
          subst hp1
          dsimp only [dx]
          rw [map_add, Pi.add_apply, totDiff_totSingle_succ, castCech_cechMap, castCech_trans,
              map_sub, hdx₂, zero_sub, map_neg, hx₁]
          dsimp [errX]
          rw [castCech_trans, castCech_rfl, add_neg_cancel]
      · intro p hp
        dsimp only [dx]
        rw [Pi.add_apply, hx0 p (by omega),
            totSingle_apply_ne C (n + 1) p₀ _ (by dsimp [p₀]; omega), add_zero]
      · intro p hp
        dsimp only [dw]
        rw [Pi.add_apply, hw0 p (by omega),
            totSingle_apply_ne D n (p₀ - 1) _ (by dsimp [p₀]; omega), add_zero]
  obtain ⟨x, w, hxy, hdx, _, _⟩ := hind (b + 1)
  refine ⟨x, w, ?_, ?_⟩
  · funext p
    by_cases hlt : (n + 1 + 1) - p < ((b + 1 : ℕ) : ℤ)
    · exact hdx p hlt
    · exact (cech_subsingleton_of_gt (C.obj p) (by omega)).elim _ _
  · funext p
    by_cases hlt : (n + 1) - p < ((b + 1 : ℕ) : ℤ)
    · exact hxy p hlt
    · exact (cech_subsingleton_of_gt (D.obj p) (by omega)).elim _ _

/-- Injectivity of `totMap φ` on `H^{m+2}(Tot)` from `IsLocalQis φ` (cast-free degrees `m, m+1, m+2`). -/
theorem tot_inj_of_isLocalQis {b : ℕ} {C D : GradedCpx b} {φ : CpxHom C D}
    (hφ : IsLocalQis φ) (m : ℤ) (x : Tot C (m + 1 + 1)) (w : Tot D (m + 1))
    (hdx : totDiff C (m + 1 + 1) x = 0) (hfw : totMap φ (m + 1 + 1) x = totDiff D (m + 1) w) :
    ∃ v : Tot C (m + 1), totDiff C (m + 1) v = x := by
  have hind : ∀ k : ℕ, ∃ (v : Tot C (m + 1)) (u : Tot D m),
      (∀ p : ℤ, (m + 1 + 1) - p < (k : ℤ) → totDiff C (m + 1) v p = x p) ∧
      (∀ p : ℤ, (m + 1) - p < (k : ℤ) → (totMap φ (m + 1) v + totDiff D m u) p = w p) ∧
      (∀ p : ℤ, (k : ℤ) ≤ (m + 1) - p → v p = 0) ∧
      (∀ p : ℤ, (k : ℤ) ≤ m - p → u p = 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, 0, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
      · intro p hp; exact (cech_subsingleton_of_lt (C.obj p) hp).elim _ _
      · intro p hp; exact (cech_subsingleton_of_lt (D.obj p) hp).elim _ _
    | succ k ih =>
      rcases ih with ⟨v, u, hvx, hvw, hv0, hu0⟩
      let p₀ : ℤ := (m + 1 + 1) - (k : ℤ)
      let errX : Cech (C.obj p₀) (k : ℤ) :=
        castCech (C.obj p₀) (by dsimp [p₀]; omega) (x p₀ - totDiff C (m + 1) v p₀)
      have hd_errX : cechMap (C.d p₀) (k : ℤ) errX = 0 := by
        have htot0 : totDiff C (m + 1 + 1) (x - totDiff C (m + 1) v) (p₀ + 1) = 0 := by
          rw [map_sub, hdx, totDiff_comp_totDiff, sub_self]; rfl
        rw [totDiff_apply_succ] at htot0
        have h1 : (x - totDiff C (m + 1) v) (p₀ + 1) = 0 := by
          simp only [Pi.sub_apply]
          exact sub_eq_zero.mpr (hvx (p₀ + 1) (by dsimp [p₀]; omega)).symm
        rw [h1, map_zero, map_zero, smul_zero, add_zero] at htot0
        have h2 := (castCech_eq_zero_iff _ _ _).mp htot0
        have h2' := congrArg
          (castCech (C.obj (p₀ + 1)) (by dsimp [p₀]; omega : (m + 1 + 1) - p₀ = (k : ℤ))) h2
        dsimp [errX]
        simpa [castCech_cechMap, map_zero] using h2'
      let errW : Cech (D.obj (p₀ - 1)) (k : ℤ) :=
        castCech (D.obj (p₀ - 1)) (by dsimp [p₀]; omega) (w (p₀ - 1) - totDiff D m u (p₀ - 1))
      have hphi_errX : cechMap (φ.f p₀) (k : ℤ) errX =
          castObj D (sub_add_cancel p₀ 1) (k : ℤ) (cechMap (D.d (p₀ - 1)) (k : ℤ) errW) := by
        have h1 : totMap φ (m + 1 + 1) (x - totDiff C (m + 1) v) p₀ =
            totDiff D (m + 1) (w - totMap φ (m + 1) v - totDiff D m u) p₀ := by
          rw [map_sub, hfw, ← totMap_comm_diff, map_sub, map_sub, totDiff_comp_totDiff, sub_zero]
        conv_rhs at h1 => rw [totDiff_apply]
        have hdiff_p0 : (w - totMap φ (m + 1) v - totDiff D m u) p₀ = 0 := by
          simp only [Pi.sub_apply]
          have := hvw p₀ (by dsimp [p₀]; omega)
          rw [← this]; simp
        have hvp : v (p₀ - 1) = 0 := hv0 (p₀ - 1) (by dsimp [p₀]; omega)
        have hdiff_pm : (w - totMap φ (m + 1) v - totDiff D m u) (p₀ - 1) =
            w (p₀ - 1) - totDiff D m u (p₀ - 1) := by
          simp only [Pi.sub_apply, totMap, LinearMap.coe_mk, AddHom.coe_mk, hvp, map_zero, sub_zero]
        rw [hdiff_p0, map_zero, map_zero, smul_zero, add_zero, hdiff_pm] at h1
        have h1' := congrArg
          (castCech (D.obj p₀) (by dsimp [p₀]; omega : (m + 1 + 1) - p₀ = (k : ℤ))) h1
        dsimp [errX, errW]
        simpa [totMap, castCech_cechMap, castObj_castCech, castCech_trans] using h1'
      obtain ⟨v₁, hv₁⟩ := (isQis_cech_col_at hφ (k : ℤ) p₀).2 errX errW hd_errX hphi_errX
      let remW : Cech (D.obj (p₀ - 1)) (k : ℤ) := errW - cechMap (φ.f (p₀ - 1)) (k : ℤ) v₁
      have hd_remW : cechMap (D.d (p₀ - 1)) (k : ℤ) remW = 0 := by
        dsimp [remW]; rw [map_sub]
        have hcm : cechMap (D.d (p₀ - 1)) (k : ℤ) (cechMap (φ.f (p₀ - 1)) (k : ℤ) v₁) =
            cechMap (φ.f ((p₀ - 1) + 1)) (k : ℤ) (cechMap (C.d (p₀ - 1)) (k : ℤ) v₁) := by
          funext I; exact locMap_comm_cpxHom φ I.1 (p₀ - 1) (v₁ I)
        rw [hcm]
        refine (castObj_eq_zero_iff D (sub_add_cancel p₀ 1) (k : ℤ) _).mp ?_
        rw [map_sub, castObj_cechMap_f φ (sub_add_cancel p₀ 1) (k : ℤ), hv₁, hphi_errX, sub_self]
      obtain ⟨v₂, u₁, hdv₂, heq₂⟩ := (isQis_cech_col_at hφ (k : ℤ) (p₀ - 1)).1 remW hd_remW
      let dv : Tot C (m + 1) := totSingle C (m + 1) (p₀ - 1)
        (castCech (C.obj (p₀ - 1)) (by dsimp [p₀]; omega) (v₁ + v₂))
      let du : Tot D m := totSingle D m (p₀ - 1 - 1)
        (castCech (D.obj (p₀ - 1 - 1)) (by dsimp [p₀]; omega) u₁)
      refine ⟨v + dv, u + du, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases lt_or_eq_of_le (by omega : (m + 1 + 1) - p ≤ (k : ℤ)) with hlt | heq
        · dsimp only [dv]
          rw [map_add, Pi.add_apply, hvx p hlt,
              totDiff_totSingle_other C (m + 1) (p₀ - 1) _ (by dsimp [p₀]; omega) (by dsimp [p₀]; omega),
              add_zero]
        · have hp0 : p = p₀ := by dsimp [p₀]; omega
          subst hp0
          rw [map_add, Pi.add_apply]
          have hdv_eval : totDiff C (m + 1) dv p₀ = x p₀ - totDiff C (m + 1) v p₀ := by
            dsimp [dv]
            rw [totDiff_totSingle_pred, castCech_cechMap, castCech_trans, castObj_castCech,
                map_add, map_add, hdv₂, map_zero, add_zero, hv₁]
            dsimp [errX]
            rw [castCech_trans, castCech_rfl]
          rw [hdv_eval, add_sub_cancel]
      · intro p hp
        rcases lt_or_eq_of_le (by omega : (m + 1) - p ≤ (k : ℤ)) with hlt | heq
        · have hdv0 : dv p = 0 :=
            totSingle_apply_ne C (m + 1) (p₀ - 1) _ (by dsimp [p₀]; omega)
          have hdu0 : totDiff D m du p = 0 :=
            totDiff_totSingle_other D m (p₀ - 1 - 1) _ (by dsimp [p₀]; omega) (by dsimp [p₀]; omega)
          have hstep : (totMap φ (m + 1) (v + dv) + totDiff D m (u + du)) p =
              (totMap φ (m + 1) v + totDiff D m u) p := by
            simp only [map_add, Pi.add_apply, totMap, LinearMap.coe_mk, AddHom.coe_mk,
              hdv0, hdu0, map_zero, add_zero]
          rw [hstep]
          exact hvw p hlt
        · have hpp : p = p₀ - 1 := by dsimp [p₀]; omega
          subst hpp
          have hvpm : v (p₀ - 1) = 0 := hv0 (p₀ - 1) (by dsimp [p₀]; omega)
          have hkq : (k : ℤ) = (m + 1) - (p₀ - 1) := by dsimp [p₀]; omega
          have hdu_eval : totDiff D m du (p₀ - 1) =
              castCech (D.obj (p₀ - 1)) hkq
                (castObj D (sub_add_cancel (p₀ - 1) 1) (k : ℤ)
                  (cechMap (D.d (p₀ - 1 - 1)) (k : ℤ) u₁)) := by
            dsimp [du]
            rw [totDiff_totSingle_pred, castCech_cechMap, castCech_trans, castObj_castCech]
          have heq₂' :
              castCech (D.obj (p₀ - 1)) hkq (cechMap (φ.f (p₀ - 1)) (k : ℤ) v₂) +
              castCech (D.obj (p₀ - 1)) hkq
                (castObj D (sub_add_cancel (p₀ - 1) 1) (k : ℤ)
                  (cechMap (D.d (p₀ - 1 - 1)) (k : ℤ) u₁)) =
              castCech (D.obj (p₀ - 1)) hkq remW := by
            rw [← map_add, heq₂]
          have hrem : castCech (D.obj (p₀ - 1)) hkq remW =
              (w (p₀ - 1) - totDiff D m u (p₀ - 1)) -
              castCech (D.obj (p₀ - 1)) hkq (cechMap (φ.f (p₀ - 1)) (k : ℤ) v₁) := by
            dsimp [remW, errW]; rw [map_sub, castCech_trans, castCech_rfl]
          simp only [map_add, Pi.add_apply, totMap, LinearMap.coe_mk, AddHom.coe_mk,
            hvpm, map_zero, zero_add, hdu_eval, dv, totSingle_apply_self, castCech_cechMap]
          calc
            (castCech (D.obj (p₀ - 1)) hkq (cechMap (φ.f (p₀ - 1)) (k : ℤ) v₁) +
              castCech (D.obj (p₀ - 1)) hkq (cechMap (φ.f (p₀ - 1)) (k : ℤ) v₂)) +
            (totDiff D m u (p₀ - 1) +
              castCech (D.obj (p₀ - 1)) hkq
                (castObj D (sub_add_cancel (p₀ - 1) 1) (k : ℤ)
                  (cechMap (D.d (p₀ - 1 - 1)) (k : ℤ) u₁)))
                = (castCech (D.obj (p₀ - 1)) hkq (cechMap (φ.f (p₀ - 1)) (k : ℤ) v₂) +
                    castCech (D.obj (p₀ - 1)) hkq
                      (castObj D (sub_add_cancel (p₀ - 1) 1) (k : ℤ)
                        (cechMap (D.d (p₀ - 1 - 1)) (k : ℤ) u₁))) +
                  castCech (D.obj (p₀ - 1)) hkq (cechMap (φ.f (p₀ - 1)) (k : ℤ) v₁) +
                  totDiff D m u (p₀ - 1) := by abel
            _ = castCech (D.obj (p₀ - 1)) hkq remW +
                  castCech (D.obj (p₀ - 1)) hkq (cechMap (φ.f (p₀ - 1)) (k : ℤ) v₁) +
                  totDiff D m u (p₀ - 1) := by rw [heq₂']
            _ = w (p₀ - 1) := by rw [hrem]; abel
      · intro p hp
        dsimp only [dv]
        rw [Pi.add_apply, hv0 p (by omega),
            totSingle_apply_ne C (m + 1) (p₀ - 1) _ (by dsimp [p₀]; omega), add_zero]
      · intro p hp
        dsimp only [du]
        rw [Pi.add_apply, hu0 p (by omega),
            totSingle_apply_ne D m (p₀ - 1 - 1) _ (by dsimp [p₀]; omega), add_zero]
  obtain ⟨v, _, hvx, _, _, _⟩ := hind (b + 1)
  refine ⟨v, ?_⟩
  funext p
  by_cases hlt : (m + 1 + 1) - p < ((b + 1 : ℕ) : ℤ)
  · exact hvx p hlt
  · exact (cech_subsingleton_of_gt (C.obj p) (by omega)).elim _ _

lemma totAcyclicAt_of_localQis_left {b : ℕ} {C D : GradedCpx b} {φ : CpxHom C D}
    (hφ : IsLocalQis φ) {n : ℤ} (hD : TotAcyclicAt D n) : TotAcyclicAt C n := by
  intro x hdx
  have hdy : totDiff D (n + 1) (totMap φ (n + 1) x) = 0 := by
    rw [totMap_comm_diff, hdx, map_zero]
  obtain ⟨w, hw⟩ := hD (totMap φ (n + 1) x) hdy
  clear hdy hD
  have hm : (n - 1) + 1 = n := sub_add_cancel n 1
  revert x hdx w hw
  generalize n - 1 = m at hm
  subst hm
  intro x hdx w hw
  exact tot_inj_of_isLocalQis hφ m x w hdx hw.symm

lemma totAcyclicAt_of_localQis_right {b : ℕ} {C D : GradedCpx b} {φ : CpxHom C D}
    (hφ : IsLocalQis φ) {n : ℤ} (hC : TotAcyclicAt C n) : TotAcyclicAt D n := by
  intro y hdy
  obtain ⟨x, w, hdx, hxy⟩ := tot_surj_of_isLocalQis hφ n y hdy
  obtain ⟨v, hv⟩ := hC x hdx
  refine ⟨totMap φ n v + w, ?_⟩
  rw [map_add, totMap_comm_diff, hv, hxy]

/-- If every row `C.obj p` is completely Čech-acyclic, then `TotAcyclicAt C n` holds for every `n`. -/
theorem totAcyclicAt_of_rows_acyclic {b : ℕ} (C : GradedCpx b)
    (hrows : ∀ p : ℤ, IsCechAcyclic (C.obj p)) (n : ℤ) : TotAcyclicAt C n := by
  intro x hdx
  have hind : ∀ k : ℕ, ∃ v : Tot C n,
      (∀ p : ℤ, p < ((n + 1) - (b : ℤ)) + (k : ℤ) → totDiff C n v p = x p) ∧
      (∀ p : ℤ, ((n + 1) - (b : ℤ)) + (k : ℤ) ≤ p → v p = 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, ?_, fun _ _ => rfl⟩
      intro p hp
      exact (cech_subsingleton_of_gt (C.obj p) (by omega)).elim _ _
    | succ k ih =>
      rcases ih with ⟨v, hvx, hv0⟩
      let p₀ : ℤ := ((n + 1) - (b : ℤ)) + (k : ℤ)
      let rem : Cech (C.obj p₀) ((n + 1) - p₀) := x p₀ - totDiff C n v p₀
      have hdv_rem : cechDiff (C.obj p₀) ((n + 1) - p₀) rem = 0 := by
        have htot0 : totDiff C (n + 1) (x - totDiff C n v) p₀ = 0 := by
          rw [map_sub, hdx, totDiff_comp_totDiff, sub_self]; rfl
        have hprev : (x - totDiff C n v) (p₀ - 1) = 0 := by
          simp only [Pi.sub_apply]
          exact sub_eq_zero.mpr (hvx (p₀ - 1) (by dsimp [p₀]; omega)).symm
        exact cechDiff_eq_zero_of_totDiff_zero_pred C (n + 1) p₀ (x - totDiff C n v) hprev htot0
      have hq_eq : (n - p₀) + 1 = (n + 1) - p₀ := by omega
      have hdv_cast : cechDiff (C.obj p₀) ((n - p₀) + 1) (castCech (C.obj p₀) hq_eq.symm rem) = 0 := by
        rw [castCech_cechDiff, hdv_rem, map_zero]
      obtain ⟨u₀, hu₀⟩ := hrows p₀ (n - p₀) (castCech (C.obj p₀) hq_eq.symm rem) hdv_cast
      let dv : Tot C n := totSingle C n p₀ (intSign p₀ • u₀)
      refine ⟨v + dv, ?_, ?_⟩
      · intro p hp
        rcases lt_or_eq_of_le (by omega : p ≤ p₀) with hlt | rfl
        · dsimp only [dv]
          rw [map_add, Pi.add_apply, hvx p hlt,
              totDiff_totSingle_other C n p₀ _ (by omega) (by omega), add_zero]
        · dsimp only [dv]
          rw [map_add, Pi.add_apply, totDiff_totSingle_self, map_smul, map_smul, smul_smul,
              intSign_sq, one_smul, hu₀, castCech_trans, castCech_rfl]
          dsimp [rem]; abel
      · intro p hp
        dsimp only [dv]
        rw [Pi.add_apply, hv0 p (by omega), totSingle_apply_ne C n p₀ _ (by dsimp [p₀]; omega),
            add_zero]
  obtain ⟨v, hvx, _⟩ := hind (b + 1)
  refine ⟨v, ?_⟩
  funext p
  by_cases hlt : p < ((n + 1) - (b : ℤ)) + ((b + 1 : ℕ) : ℤ)
  · exact hvx p hlt
  · exact (cech_subsingleton_of_lt (C.obj p) (by omega)).elim _ _

/-- If `C` has `IsCechAcyclicPos (C.obj p)` for all `p : ℤ`, `(C.obj p).comp 0` is `Subsingleton`
for all `p < 0`, and `TotAcyclicAt C (-1)` (`H^0(Tot C) = 0`), then `(C.d 0).toFun 0` is injective! -/
theorem ker_d0_eq_bot_of_totAcyclicAt_neg_one {b : ℕ} (C : GradedCpx b)
    (hpos : ∀ p : ℤ, IsCechAcyclicPos (C.obj p))
    (hneg : ∀ p : ℤ, p < 0 → Subsingleton ((C.obj p).comp 0))
    (h0 : TotAcyclicAt C (-1)) :
    Function.Injective ((C.d 0).toFun 0) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let α : Tot C (-1 + 1) := totSingle C (-1 + 1) 0
    (castCech (C.obj 0) (by norm_num) (cechAug (C.obj 0) x))
  have hdα : totDiff C (-1 + 1) α = 0 := by
    funext p
    by_cases hp0 : p = 0
    · subst hp0
      dsimp only [α]
      rw [totDiff_totSingle_self, castCech_cechDiff, cechDiff_comp_cechAug, map_zero, map_zero,
          smul_zero]
      rfl
    · by_cases hp1 : p = 0 + 1
      · subst hp1
        dsimp only [α]
        rw [totDiff_totSingle_succ, castCech_cechMap, cechAug_natural, hx, map_zero, map_zero,
            map_zero]
        rfl
      · exact totDiff_totSingle_other C (-1 + 1) 0 _ hp0 hp1
  obtain ⟨v, hv⟩ := h0 α hdα
  have hkill : ∀ k : ℕ, ∃ vk : Tot C (-1),
      totDiff C (-1) vk = α ∧ ∀ p : ℤ, p < (-1 - (b : ℤ)) + (k : ℤ) → vk p = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨v, hv, fun p hp => ?_⟩
      exact (cech_subsingleton_of_gt (C.obj p) (by omega)).elim _ _
    | succ k ih =>
      rcases ih with ⟨vk, hvk, hvk0⟩
      let p₀ : ℤ := (-1 - (b : ℤ)) + (k : ℤ)
      by_cases hneg_p0 : p₀ < 0
      · have hdv0 : cechDiff (C.obj p₀) (-1 - p₀) (vk p₀) = 0 := by
          have h1 : totDiff C (-1) vk p₀ = 0 := by
            rw [hvk]
            exact totSingle_apply_ne C (-1 + 1) 0 _ (ne_of_lt hneg_p0)
          exact cechDiff_eq_zero_of_totDiff_zero_pred C (-1) p₀ vk
            (hvk0 (p₀ - 1) (by dsimp [p₀]; omega)) h1
        by_cases hq_pos : 0 < -1 - p₀
        · have hq_eq : (-2 - p₀) + 1 = -1 - p₀ := by omega
          have hdv_cast : cechDiff (C.obj p₀) ((-2 - p₀) + 1)
              (castCech (C.obj p₀) hq_eq.symm (vk p₀)) = 0 := by
            rw [castCech_cechDiff, hdv0, map_zero]
          obtain ⟨u₀, hu₀⟩ := (hpos p₀).1 (-2 - p₀) (by omega)
            (castCech (C.obj p₀) hq_eq.symm (vk p₀)) hdv_cast
          let u : Tot C (-2) := totSingle C (-2) p₀ (intSign p₀ • u₀)
          let du : Tot C (-1) := castTot C (by norm_num : (-2 : ℤ) + 1 = -1) (totDiff C (-2) u)
          refine ⟨vk - du, ?_, ?_⟩
          · rw [map_sub]
            have hdd : totDiff C (-1) du = 0 := by
              dsimp [du]
              rw [totDiff_castTot]
              change castTot C _ (totDiff C (-2 + 1) (totDiff C (-2) u)) = 0
              rw [totDiff_comp_totDiff, map_zero]
            rw [hdd, sub_zero, hvk]
          · intro p hp
            rcases lt_or_eq_of_le (by omega : p ≤ p₀) with hlt | rfl
            · dsimp only [du, u, castTot, LinearMap.coe_mk, AddHom.coe_mk]
              rw [Pi.sub_apply, hvk0 p hlt,
                  totDiff_totSingle_other C (-2) p₀ _ (by omega) (by omega), map_zero, sub_zero]
            · dsimp only [du, u, castTot, LinearMap.coe_mk, AddHom.coe_mk]
              rw [Pi.sub_apply, totDiff_totSingle_self]
              simp only [map_smul, smul_smul, intSign_sq, one_smul, hu₀, castCech_trans,
                castCech_rfl, sub_self]
        · have hp0_eq : p₀ = -1 := by omega
          have hvk_p0 : vk p₀ = 0 := by
            have hdv0' : cechDiff (C.obj p₀) 0 (castCech (C.obj p₀) (by omega) (vk p₀)) = 0 := by
              rw [castCech_cechDiff, hdv0, map_zero]
            obtain ⟨z, hz⟩ := (hpos p₀).2.2 _ hdv0'
            have hz0 : z = 0 := (hneg p₀ hneg_p0).elim z 0
            rw [hz0, map_zero] at hz
            exact (castCech_eq_zero_iff _ _ _).mp hz.symm
          refine ⟨vk, hvk, fun p hp => ?_⟩
          rcases lt_or_eq_of_le (by omega : p ≤ p₀) with hlt | rfl
          · exact hvk0 p hlt
          · exact hvk_p0
      · refine ⟨vk, hvk, fun p hp => ?_⟩
        rcases lt_or_eq_of_le (by omega : p ≤ p₀) with hlt | rfl
        · exact hvk0 p hlt
        · exact (cech_subsingleton_of_lt (C.obj p₀) (by omega)).elim _ _
  obtain ⟨vk, hvk, hvk0⟩ := hkill (b + 1)
  have hvk_zero : vk = 0 := by
    funext p
    by_cases hp : p < 0
    · exact hvk0 p (by omega)
    · exact (cech_subsingleton_of_lt (C.obj p) (by omega)).elim _ _
  rw [hvk_zero, map_zero] at hvk
  have hα0 := congrFun hvk 0
  dsimp [α] at hα0
  rw [totSingle_apply_self] at hα0
  have haug0 : cechAug (C.obj 0) x = 0 := (castCech_eq_zero_iff _ _ _).mp hα0.symm
  exact (hpos 0).2.1 (haug0.trans (map_zero _).symm)

end TotalComplex

/-- Exact quasi-isomorphism predicate matching `qis_of_localized_maximal`. -/
def IsQisTrip {A : Type*} [CommRing A]
    {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
    [AddCommGroup C₀] [Module A C₀] [AddCommGroup C₁] [Module A C₁] [AddCommGroup C₂] [Module A C₂]
    [AddCommGroup D₀] [Module A D₀] [AddCommGroup D₁] [Module A D₁] [AddCommGroup D₂] [Module A D₂]
    (dC₀ : C₀ →ₗ[A] C₁) (dC₁ : C₁ →ₗ[A] C₂)
    (dD₀ : D₀ →ₗ[A] D₁) (dD₁ : D₁ →ₗ[A] D₂) (f₁ : C₁ →ₗ[A] D₁) : Prop :=
  (∀ y : D₁, dD₁ y = 0 → ∃ (x : C₁) (w : D₀), dC₁ x = 0 ∧ f₁ x + dD₀ w = y) ∧
  (∀ (x : C₁) (w : D₀), dC₁ x = 0 → f₁ x = dD₀ w → ∃ v : C₀, dC₀ v = x)

/-- Transport `IsQisTrip` from a homotopy-retract model `(C', D', f')` to `(C, D, f)`. -/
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


section GradedTools

/-- Direct summand (retract) of a Čech-acyclic graded module is Čech-acyclic. -/
lemma isCechAcyclic_of_retract {b : ℕ} {M N : GradedMod b}
    (i : GradedHom M N) (p : GradedHom N M)
    (hpi : ∀ n (x : M.comp n), p.toFun n (i.toFun n x) = x)
    (hN : IsCechAcyclic N) : IsCechAcyclic M := by
  have hcech_pi : ∀ q (α : Cech M q), cechMap p q (cechMap i q α) = α := by
    intro q α; funext I
    change locMap p I.1 (locMap i I.1 (α I)) = α I
    induction α I using Quotient.inductionOn' with | h a =>
    change locMk M I.1 a.1 (p.toFun _ (i.toFun _ a.2)) = locMk M I.1 a.1 a.2
    rw [hpi]
  intro q α hα
  have hdi : cechDiff N (q + 1) (cechMap i (q + 1) α) = 0 := by
    rw [cechMap_comm_diff, hα, map_zero]
  obtain ⟨β, hβ⟩ := hN q (cechMap i (q + 1) α) hdi
  refine ⟨cechMap p q β, ?_⟩
  rw [cechMap_comm_diff, hβ, hcech_pi]

/-- Direct summand (retract) of a positively Čech-acyclic graded module is positively Čech-acyclic. -/
lemma isCechAcyclicPos_of_retract {b : ℕ} {M N : GradedMod b}
    (i : GradedHom M N) (p : GradedHom N M)
    (hpi : ∀ n (x : M.comp n), p.toFun n (i.toFun n x) = x)
    (hN : IsCechAcyclicPos N) : IsCechAcyclicPos M := by
  have hcech_pi : ∀ q (α : Cech M q), cechMap p q (cechMap i q α) = α := by
    intro q α; funext I
    change locMap p I.1 (locMap i I.1 (α I)) = α I
    induction α I using Quotient.inductionOn' with | h a =>
    change locMk M I.1 a.1 (p.toFun _ (i.toFun _ a.2)) = locMk M I.1 a.1 a.2
    rw [hpi]
  refine ⟨?_, ?_, ?_⟩
  · intro q hq α hα
    have hdi : cechDiff N (q + 1) (cechMap i (q + 1) α) = 0 := by
      rw [cechMap_comm_diff, hα, map_zero]
    obtain ⟨β, hβ⟩ := hN.1 q hq (cechMap i (q + 1) α) hdi
    exact ⟨cechMap p q β, by rw [cechMap_comm_diff, hβ, hcech_pi]⟩
  · rw [injective_iff_map_eq_zero]; intro x hx
    have hi0 : cechAug N (i.toFun 0 x) = 0 := by
      rw [← cechAug_natural, hx, map_zero]
    have hix0 : i.toFun 0 x = 0 := hN.2.1 (hi0.trans (map_zero _).symm)
    rw [← hpi 0 x, hix0, map_zero]
  · intro α hα
    have hdi : cechDiff N 0 (cechMap i 0 α) = 0 := by
      rw [cechMap_comm_diff, hα, map_zero]
    obtain ⟨y, hy⟩ := hN.2.2 (cechMap i 0 α) hdi
    refine ⟨p.toFun 0 y, ?_⟩
    rw [← cechAug_natural, hy, hcech_pi]

/-- Exactness of `Loc0 (cokerGraded f) {k}`: `locMap (cokerProj f) {k}` is surjective with
kernel `range (locMap f {k})`. -/
lemma locMap_cokerProj_surj {b : ℕ} {M N : GradedMod b} (f : GradedHom M N)
    (k : Fin (b + 1)) : Function.Surjective (locMap (cokerProj f) {k}) := by
  intro y
  induction y using Quotient.inductionOn' with | h a =>
  rcases a with ⟨t, q⟩
  induction q using Quotient.inductionOn' with | h x =>
  exact ⟨locMk N {k} t x, rfl⟩

lemma locMap_cokerProj_comp {b : ℕ} {M N : GradedMod b} (f : GradedHom M N)
    (k : Fin (b + 1)) (x : Loc0 M {k}) :
    locMap (cokerProj f) {k} (locMap f {k} x) = 0 := by
  induction x using Quotient.inductionOn' with | h a =>
  change locMk (cokerGraded f) {k} a.1 (Submodule.Quotient.mk (f.toFun _ a.2)) = 0
  have hz : (Submodule.Quotient.mk (f.toFun _ a.2) : (cokerGraded f).comp _) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨a.2, rfl⟩
  rw [hz]
  exact locMk_zero (cokerGraded f) {k} a.1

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

/-- Exactness of `Loc0 (kerGraded f) {k}`: `locMap (kerIncl f) {k}` is injective with
range `ker (locMap f {k})`. -/
lemma locMap_kerIncl_inj {b : ℕ} {M N : GradedMod b} (f : GradedHom M N)
    (k : Fin (b + 1)) : Function.Injective (locMap (kerIncl f) {k}) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using Quotient.inductionOn' with | h a =>
  have hx' : locMk M {k} a.1 a.2.1 = locMk M {k} 0 0 := hx
  rw [locMk_eq_iff M {k}] at hx'
  rcases hx' with ⟨N₀, h₁, h₂, hstep⟩
  change locMk (kerGraded f) {k} a.1 a.2 = locMk (kerGraded f) {k} 0 0
  rw [locMk_eq_iff (kerGraded f) {k}]
  refine ⟨N₀, h₁, h₂, Subtype.ext ?_⟩
  rw [map_zero] at hstep
  have hcomm := locStep_comm_hom (kerIncl f) {k} h₁ a.2
  change ((kerIncl f).toFun _ (locStep (kerGraded f) {k} h₁ a.2)) = (locStep (kerGraded f) {k} h₂ 0).1
  rw [map_zero, hcomm]
  exact hstep

lemma locMap_comp_kerIncl {b : ℕ} {M N : GradedMod b} (f : GradedHom M N)
    (k : Fin (b + 1)) (x : Loc0 (kerGraded f) {k}) :
    locMap f {k} (locMap (kerIncl f) {k} x) = 0 := by
  induction x using Quotient.inductionOn' with | h a =>
  change locMk N {k} a.1 (f.toFun _ a.2.1) = 0
  rw [LinearMap.mem_ker.mp a.2.2]
  exact locMk_zero N {k} a.1

lemma ker_locMap_eq_range_kerIncl {b : ℕ} {M N : GradedMod b} (f : GradedHom M N)
    (k : Fin (b + 1)) (x : Loc0 M {k}) (hx : locMap f {k} x = 0) :
    ∃ z : Loc0 (kerGraded f) {k}, locMap (kerIncl f) {k} z = x := by
  induction x using Quotient.inductionOn' with | h a =>
  have hx' : locMk N {k} a.1 (f.toFun _ a.2) = locMk N {k} 0 0 := hx
  rw [locMk_eq_iff N {k}] at hx'
  rcases hx' with ⟨N₀, h₁, _, hstep⟩
  rw [map_zero, ← locStep_comm_hom f {k} h₁ a.2] at hstep
  refine ⟨locMk (kerGraded f) {k} N₀ ⟨locStep M {k} h₁ a.2, hstep⟩, ?_⟩
  change locMk M {k} N₀ (locStep M {k} h₁ a.2) = locMk M {k} a.1 a.2
  exact locMk_step M {k} h₁ a.2

/-- Transport `GradedHom` along a propositional equality of `GradedMod`. -/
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

lemma castComp_zero {b : ℕ} (M : GradedMod b) {n₁ n₂ : ℤ} (h : n₁ = n₂) :
    castComp M h 0 = 0 := by subst h; rfl

lemma locMap_eqGradedHom_comp {b : ℕ} {M N : GradedMod b} (h : M = N) (I : Finset (Fin (b + 1)))
    (x : Loc0 M I) :
    locMap (eqGradedHom h.symm) I (locMap (eqGradedHom h) I x) = x := by
  subst h; simp [eqGradedHom, locMap_id]

/-- Multiplication by `z_k` as a `GradedHom M (shiftGraded M 1)`. -/
def mulZHom {b : ℕ} (M : GradedMod b) (k : Fin (b + 1)) : GradedHom M (shiftGraded M 1) where
  toFun n := M.mulZ k n
  comm_mulZ j n x := by
    change M.mulZ k (n + 1) (M.mulZ j n x) = castComp M (by omega) (M.mulZ j (n + 1) (M.mulZ k n x))
    rw [castComp_self, M.mulZ_comm k j n x]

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

lemma castComp_shiftGraded {b : ℕ} (M : GradedMod b) (s : ℤ) {n₁ n₂ : ℤ} (h : n₁ = n₂)
    (x : (shiftGraded M s).comp n₁) :
    castComp (shiftGraded M s) h x = castComp M (by omega : n₁ + s = n₂ + s) x := by
  subst h; rfl

lemma locStep_shiftGraded_one_singleton {b : ℕ} (M : GradedMod b) (k : Fin (b + 1))
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (x : M.comp ((t₁ : ℤ) * ({k} : Finset (Fin (b + 1))).card + 1)) :
    locStep (shiftGraded M 1) {k} h x =
      castComp M (by simp)
        (locStep M {k} (Nat.add_le_add_right h 1) (castComp M (by simp) x)) := by
  induction h with
  | refl =>
    have h1 : locStep (shiftGraded M 1) {k} (le_refl t₁) x = x := locStep_refl (shiftGraded M 1) {k} t₁ x
    have h2 : locStep M {k} (le_refl (t₁ + 1)) (castComp M (by simp) x) = castComp M (by simp) x :=
      locStep_refl M {k} (t₁ + 1) _
    rw [h1, h2, castComp_trans, castComp_self]
  | @step m hm ih =>
    have htrans1 : locStep (shiftGraded M 1) {k} (Nat.le_step hm) x =
        locStep (shiftGraded M 1) {k} (Nat.le_succ m) (locStep (shiftGraded M 1) {k} hm x) :=
      (locStep_trans (shiftGraded M 1) {k} hm (Nat.le_succ m) x).symm
    have htrans2 : locStep M ({k} : Finset (Fin (b + 1))) (Nat.add_le_add_right (Nat.le_step hm) 1) (castComp M (by simp) x) =
        locStep M ({k} : Finset (Fin (b + 1))) (Nat.le_succ (m + 1))
          (locStep M ({k} : Finset (Fin (b + 1))) (Nat.add_le_add_right hm 1) (castComp M (by simp) x)) :=
      (locStep_trans M ({k} : Finset (Fin (b + 1))) (Nat.add_le_add_right hm 1) (Nat.le_succ (m + 1)) _).symm
    rw [htrans1, ih, htrans2]
    have hs1 := locStep_singleton_succ (shiftGraded M 1) k m
      (castComp M (by simp) (locStep M ({k} : Finset (Fin (b + 1))) (Nat.add_le_add_right hm 1) (castComp M (by simp) x)))
    have hs2 := locStep_singleton_succ M k (m + 1)
      (locStep M ({k} : Finset (Fin (b + 1))) (Nat.add_le_add_right hm 1) (castComp M (by simp) x))
    rw [hs1, hs2, castComp_shiftGraded]
    erw [shiftGraded_mulZ_apply]
    rw [castComp_mulZ, castComp_trans, castComp_trans, castComp_trans]
    rfl

lemma locMap_mulZHom_bijective {b : ℕ} (M : GradedMod b) (k : Fin (b + 1)) :
    Function.Bijective (locMap (mulZHom M k) {k}) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Quotient.inductionOn' with | h a =>
    rcases Quotient.exact (s := locSetoid (shiftGraded M 1) {k}) hx with ⟨N, h₁, _, hstep⟩
    dsimp only at h₁ hstep
    rw [map_zero] at hstep
    change locStep (shiftGraded M 1) {k} h₁ (M.mulZ k _ a.2) = 0 at hstep
    rw [locStep_shiftGraded_one_singleton] at hstep
    have hmul_step : castComp M (by simp) (M.mulZ k _ a.2) =
        locStep M {k} (Nat.le_succ a.1) a.2 := (locStep_singleton_succ M k a.1 a.2).symm
    rw [hmul_step, locStep_trans] at hstep
    have hle : a.1 ≤ N + 1 := Nat.le_succ_of_le h₁
    have hzero : locStep M {k} hle a.2 = 0 := by
      have hEq : (N : ℤ) * ({k} : Finset (Fin (b + 1))).card + 1 =
          ((N + 1 : ℕ) : ℤ) * ({k} : Finset (Fin (b + 1))).card := by simp
      have hc := congrArg (castComp M hEq) hstep
      have hl : castComp M hEq (castComp M hEq.symm (locStep M {k} hle a.2)) = locStep M {k} hle a.2 :=
        (castComp_trans M hEq.symm hEq _).trans (castComp_self M _ _)
      exact hl.symm.trans (hc.trans (map_zero _))
    change locMk M {k} a.1 a.2 = locMk M {k} 0 0
    rw [locMk_eq_iff M {k}]
    exact ⟨N + 1, hle, Nat.zero_le _, by rw [hzero, map_zero]⟩
  · intro y
    induction y using Quotient.inductionOn' with | h a =>
    let x : M.comp (((a.1 + 1 : ℕ) : ℤ) * ({k} : Finset (Fin (b + 1))).card) :=
      castComp M (by simp) a.2
    refine ⟨locMk M {k} (a.1 + 1) x, ?_⟩
    change locMk (shiftGraded M 1) {k} (a.1 + 1) (M.mulZ k _ x) = locMk (shiftGraded M 1) {k} a.1 a.2
    have hstep : locStep (shiftGraded M 1) {k} (Nat.le_succ a.1) a.2 = M.mulZ k _ x := by
      rw [locStep_singleton_succ, castComp_shiftGraded]
      erw [shiftGraded_mulZ_apply]
      rw [castComp_trans]; rfl
    rw [← hstep, locMk_step]

/-- `IsLocalQis` is invariant under internal grading shift `shiftCpx _ m` (both directions!). -/
lemma isLocalQis_shiftCpxHom_one_iff {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) :
    IsLocalQis (shiftCpxHom φ 1) ↔ IsLocalQis φ := by
  let e : ∀ (M : GradedMod b) (k : Fin (b + 1)), Loc0 M {k} ≃ₗ[ℂ] Loc0 (shiftGraded M 1) {k} :=
    fun M k => LinearEquiv.ofBijective (locMap (mulZHom M k) {k}) (locMap_mulZHom_bijective M k)
  have hnat : ∀ {M N : GradedMod b} (f : GradedHom M N) (k : Fin (b + 1)) (x : Loc0 M {k}),
      e N k (locMap f {k} x) = locMap (shiftHom f 1) {k} (e M k x) := by
    intro M N f k x
    induction x using Quotient.inductionOn' with | h a =>
    change locMk (shiftGraded N 1) {k} a.1 (N.mulZ k _ (f.toFun _ a.2)) =
      locMk (shiftGraded N 1) {k} a.1 (f.toFun _ (M.mulZ k _ a.2))
    rw [f.comm_mulZ]
  have hnat_symm : ∀ {M N : GradedMod b} (f : GradedHom M N) (k : Fin (b + 1))
      (x : Loc0 (shiftGraded M 1) {k}),
      (e N k).symm (locMap (shiftHom f 1) {k} x) = locMap f {k} ((e M k).symm x) := by
    intro M N f k x
    apply (e N k).injective
    rw [LinearEquiv.apply_symm_apply, hnat, LinearEquiv.apply_symm_apply]
  constructor <;> intro h k p
  · exact isQisTrip_of_equiv
      (e (C.obj p) k) (e (C.obj (p + 1)) k) (e (C.obj (p + 1 + 1)) k)
      (e (D.obj p) k) (e (D.obj (p + 1)) k) (e (D.obj (p + 1 + 1)) k)
      (hnat (C.d p) k) (hnat (C.d (p + 1)) k) (hnat (D.d p) k) (hnat (D.d (p + 1)) k)
      (hnat (φ.f (p + 1)) k) (h k p)
  · exact isQisTrip_of_equiv
      (e (C.obj p) k).symm (e (C.obj (p + 1)) k).symm (e (C.obj (p + 1 + 1)) k).symm
      (e (D.obj p) k).symm (e (D.obj (p + 1)) k).symm (e (D.obj (p + 1 + 1)) k).symm
      (hnat_symm (C.d p) k) (hnat_symm (C.d (p + 1)) k) (hnat_symm (D.d p) k)
      (hnat_symm (D.d (p + 1)) k) (hnat_symm (φ.f (p + 1)) k) (h k p)

/-- Isomorphism `shiftGraded (shiftGraded M m₁) m₂ ≅ shiftGraded M (m₁ + m₂)`. -/
def shiftAddHom {b : ℕ} (M : GradedMod b) (m₁ m₂ : ℤ) :
    GradedHom (shiftGraded (shiftGraded M m₁) m₂) (shiftGraded M (m₁ + m₂)) where
  toFun n := castComp M (by omega)
  comm_mulZ j n x := by
    change castComp M _ ((shiftGraded (shiftGraded M m₁) m₂).mulZ j n x) =
      (shiftGraded M (m₁ + m₂)).mulZ j n (castComp M _ x)
    erw [shiftGraded_mulZ_apply (shiftGraded M m₁) m₂ j n, castComp_shiftGraded,
        shiftGraded_mulZ_apply M m₁ j (n + m₂), shiftGraded_mulZ_apply M (m₁ + m₂) j n, castComp_mulZ]
    rw [castComp_trans, castComp_trans, castComp_trans]

def shiftAddInv {b : ℕ} (M : GradedMod b) (m₁ m₂ : ℤ) :
    GradedHom (shiftGraded M (m₁ + m₂)) (shiftGraded (shiftGraded M m₁) m₂) where
  toFun n := castComp M (by omega)
  comm_mulZ j n x := by
    change castComp M _ ((shiftGraded M (m₁ + m₂)).mulZ j n x) =
      (shiftGraded (shiftGraded M m₁) m₂).mulZ j n (castComp M _ x)
    erw [shiftGraded_mulZ_apply M (m₁ + m₂) j n,
        shiftGraded_mulZ_apply (shiftGraded M m₁) m₂ j n, castComp_shiftGraded,
        shiftGraded_mulZ_apply M m₁ j (n + m₂), castComp_mulZ]
    rw [castComp_trans, castComp_trans, castComp_trans]

lemma isLocalQis_shiftCpxHom_add_iff {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) (m₁ m₂ : ℤ) :
    IsLocalQis (shiftCpxHom φ (m₁ + m₂)) ↔ IsLocalQis (shiftCpxHom (shiftCpxHom φ m₁) m₂) := by
  let heq : ∀ (M : GradedMod b) (k : Fin (b + 1)),
      Loc0 (shiftGraded (shiftGraded M m₁) m₂) {k} ≃ₗ[ℂ] Loc0 (shiftGraded M (m₁ + m₂)) {k} := fun M k =>
    { toFun := locMap (shiftAddHom M m₁ m₂) {k}
      invFun := locMap (shiftAddInv M m₁ m₂) {k}
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x => by
        induction x using Quotient.inductionOn' with | h a =>
        change locMk (shiftGraded (shiftGraded M m₁) m₂) {k} a.1 (castComp M _ (castComp M _ a.2)) =
          locMk (shiftGraded (shiftGraded M m₁) m₂) {k} a.1 a.2
        congr 1; exact (castComp_trans M _ _ a.2).trans (castComp_self M _ a.2)
      right_inv := fun x => by
        induction x using Quotient.inductionOn' with | h a =>
        change locMk (shiftGraded M (m₁ + m₂)) {k} a.1 (castComp M _ (castComp M _ a.2)) =
          locMk (shiftGraded M (m₁ + m₂)) {k} a.1 a.2
        congr 1; exact (castComp_trans M _ _ a.2).trans (castComp_self M _ a.2) }
  have hnat : ∀ {M N : GradedMod b} (f : GradedHom M N) (k : Fin (b + 1)) (x : Loc0 _ {k}),
      heq N k (locMap (shiftHom (shiftHom f m₁) m₂) {k} x) =
        locMap (shiftHom f (m₁ + m₂)) {k} (heq M k x) := by
    intro M N f k x
    induction x using Quotient.inductionOn' with | h a =>
    change locMk (shiftGraded N (m₁ + m₂)) {k} a.1 (castComp N _ (f.toFun _ a.2)) =
      locMk (shiftGraded N (m₁ + m₂)) {k} a.1 (f.toFun _ (castComp M _ a.2))
    congr 1; exact (f.comm_castComp _ a.2).symm
  have hnat_symm : ∀ {M N : GradedMod b} (f : GradedHom M N) (k : Fin (b + 1)) (x : Loc0 _ {k}),
      (heq N k).symm (locMap (shiftHom f (m₁ + m₂)) {k} x) =
        locMap (shiftHom (shiftHom f m₁) m₂) {k} ((heq M k).symm x) := by
    intro M N f k x
    apply (heq N k).injective
    rw [LinearEquiv.apply_symm_apply, hnat, LinearEquiv.apply_symm_apply]
  constructor <;> intro h k p
  · exact isQisTrip_of_equiv
      (heq (C.obj p) k) (heq (C.obj (p + 1)) k) (heq (C.obj (p + 1 + 1)) k)
      (heq (D.obj p) k) (heq (D.obj (p + 1)) k) (heq (D.obj (p + 1 + 1)) k)
      (hnat (C.d p) k) (hnat (C.d (p + 1)) k) (hnat (D.d p) k) (hnat (D.d (p + 1)) k)
      (hnat (φ.f (p + 1)) k) (h k p)
  · exact isQisTrip_of_equiv
      (heq (C.obj p) k).symm (heq (C.obj (p + 1)) k).symm (heq (C.obj (p + 1 + 1)) k).symm
      (heq (D.obj p) k).symm (heq (D.obj (p + 1)) k).symm (heq (D.obj (p + 1 + 1)) k).symm
      (hnat_symm (C.d p) k) (hnat_symm (C.d (p + 1)) k) (hnat_symm (D.d p) k)
      (hnat_symm (D.d (p + 1)) k) (hnat_symm (φ.f (p + 1)) k) (h k p)

lemma isLocalQis_shiftCpxHom {b : ℕ} {C D : GradedCpx b} (φ : CpxHom C D) (hφ : IsLocalQis φ)
    (m : ℤ) : IsLocalQis (shiftCpxHom φ m) := by
  have h0 : IsLocalQis (shiftCpxHom φ 0) := by
    let hzeroF : ∀ M : GradedMod b, GradedHom (shiftGraded M 0) M := fun M =>
      { toFun := fun n => castComp M (by omega)
        comm_mulZ := fun j n x => by
          change castComp M _ ((shiftGraded M 0).mulZ j n x) = M.mulZ j n (castComp M _ x)
          erw [shiftGraded_mulZ_apply, castComp_mulZ]
          rw [castComp_trans] }
    let hzeroI : ∀ M : GradedMod b, GradedHom M (shiftGraded M 0) := fun M =>
      { toFun := fun n => castComp M (by omega)
        comm_mulZ := fun j n x => by
          change castComp M _ (M.mulZ j n x) = (shiftGraded M 0).mulZ j n (castComp M _ x)
          erw [shiftGraded_mulZ_apply, castComp_mulZ]
          rw [castComp_trans] }
    let hzero : ∀ (M : GradedMod b) (k : Fin (b + 1)),
        Loc0 (shiftGraded M 0) {k} ≃ₗ[ℂ] Loc0 M {k} := fun M k =>
      { toFun := locMap (hzeroF M) {k}
        invFun := locMap (hzeroI M) {k}
        map_add' := map_add _
        map_smul' := map_smul _
        left_inv := fun x => by
          induction x using Quotient.inductionOn' with | h a =>
          have hE : (a.1 : ℤ) * ({k} : Finset (Fin (b + 1))).card + 0 =
              (a.1 : ℤ) * ({k} : Finset (Fin (b + 1))).card := add_zero _
          exact congrArg (locMk (shiftGraded M 0) {k} a.1)
            ((castComp_trans M hE hE.symm a.2).trans (castComp_self M _ a.2))
        right_inv := fun x => by
          induction x using Quotient.inductionOn' with | h a =>
          have hE : (a.1 : ℤ) * ({k} : Finset (Fin (b + 1))).card =
              (a.1 : ℤ) * ({k} : Finset (Fin (b + 1))).card + 0 := (add_zero _).symm
          exact congrArg (locMk M {k} a.1)
            ((castComp_trans M hE hE.symm a.2).trans (castComp_self M _ a.2)) }
    have hnat0 : ∀ {M N : GradedMod b} (f : GradedHom M N) (k : Fin (b + 1)) (x : Loc0 _ {k}),
        hzero N k (locMap (shiftHom f 0) {k} x) = locMap f {k} (hzero M k x) := by
      intro M N f k x
      induction x using Quotient.inductionOn' with | h a =>
      have hE : (a.1 : ℤ) * ({k} : Finset (Fin (b + 1))).card + 0 =
          (a.1 : ℤ) * ({k} : Finset (Fin (b + 1))).card := add_zero _
      exact congrArg (locMk N {k} a.1) (f.comm_castComp hE a.2).symm
    intro k p
    exact isQisTrip_of_equiv
      (hzero (C.obj p) k) (hzero (C.obj (p + 1)) k) (hzero (C.obj (p + 1 + 1)) k)
      (hzero (D.obj p) k) (hzero (D.obj (p + 1)) k) (hzero (D.obj (p + 1 + 1)) k)
      (hnat0 (C.d p) k) (hnat0 (C.d (p + 1)) k) (hnat0 (D.d p) k) (hnat0 (D.d (p + 1)) k)
      (hnat0 (φ.f (p + 1)) k) (hφ k p)
  induction m using Int.induction_on with
  | zero => exact h0
  | succ n ih =>
    rw [isLocalQis_shiftCpxHom_add_iff, isLocalQis_shiftCpxHom_one_iff]
    exact ih
  | pred n ih =>
    have hstep : IsLocalQis (shiftCpxHom φ (-(n : ℤ) - 1 + 1)) := by
      have : (-(n : ℤ) - 1 + 1) = -(n : ℤ) := by omega
      rw [this]; exact ih
    rw [isLocalQis_shiftCpxHom_add_iff, isLocalQis_shiftCpxHom_one_iff] at hstep
    exact hstep

/-- Extended complex `extCpx C` attaching `cokerGraded (C.d (-1))` in degree `1`. -/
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

/-- Induced cokernel map `cokerGraded (C.d (-1)) → cokerGraded (D.d (-1))`. -/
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

/-- Functorial map `extCpxHom φ : CpxHom (extCpx C) (extCpx D)`. -/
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

/-- If `C, D` vanish in degrees `> 0` and `φ : CpxHom C D` is a local qis in all degrees `p ≤ -2`,
then `extCpxHom φ` is `IsLocalQis` in ALL degrees `p : ℤ`! -/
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

/-- Canonical isomorphism `extCpx (shiftCpx C k) → shiftCpx (extCpx C) k`. -/
def extShiftCokerHom {b : ℕ} (C : GradedCpx b) (k : ℤ) :
    GradedHom (cokerGraded (shiftHom (C.d (-1)) k)) (shiftGraded (cokerGraded (C.d (-1))) k) where
  toFun _ := LinearMap.id
  comm_mulZ j n x := by
    induction x using Quotient.inductionOn' with | h y =>
    change Submodule.Quotient.mk (castComp (C.obj 0) _ ((C.obj 0).mulZ j (n + k) y)) =
      castComp (cokerGraded (C.d (-1))) _ (Submodule.Quotient.mk ((C.obj 0).mulZ j (n + k) y))
    have hcast : ∀ (n₁ n₂ : ℤ) (he : n₁ = n₂) (z : (C.obj 0).comp n₁),
        (Submodule.Quotient.mk (castComp (C.obj 0) he z) : (cokerGraded (C.d (-1))).comp n₂) =
        castComp (cokerGraded (C.d (-1))) he (Submodule.Quotient.mk z) := by
      intro n₁ n₂ he z; subst he; rfl
    exact hcast _ _ _ _

def extShiftCokerInv {b : ℕ} (C : GradedCpx b) (k : ℤ) :
    GradedHom (shiftGraded (cokerGraded (C.d (-1))) k) (cokerGraded (shiftHom (C.d (-1)) k)) where
  toFun _ := LinearMap.id
  comm_mulZ j n x := by
    induction x using Quotient.inductionOn' with | h y =>
    change castComp (cokerGraded (C.d (-1))) _ (Submodule.Quotient.mk ((C.obj 0).mulZ j (n + k) y)) =
      Submodule.Quotient.mk (castComp (C.obj 0) _ ((C.obj 0).mulZ j (n + k) y))
    have hcast : ∀ (n₁ n₂ : ℤ) (he : n₁ = n₂) (z : (C.obj 0).comp n₁),
        castComp (cokerGraded (C.d (-1))) he (Submodule.Quotient.mk z) =
        (Submodule.Quotient.mk (castComp (C.obj 0) he z) : (cokerGraded (C.d (-1))).comp n₂) := by
      intro n₁ n₂ he z; subst he; rfl
    exact hcast _ _ _ _

def extShiftHom {b : ℕ} (C : GradedCpx b) (k : ℤ) :
    CpxHom (extCpx (shiftCpx C k)) (shiftCpx (extCpx C) k) where
  f p :=
    if h1 : p = 1 then
      (eqGradedHom (by simp [shiftCpx, extCpx, h1])).comp
        ((extShiftCokerHom C k).comp (eqGradedHom (by simp [shiftCpx, extCpx, h1])))
    else
      eqGradedHom (by simp [shiftCpx, extCpx, h1])
  comm p n x := by
    by_cases h0 : p = 0
    · subst h0; rfl
    · by_cases h1 : p = 1
      · subst h1; rfl
      · have hp1_1 : p + 1 ≠ 1 := by omega
        have htr : ∀ {M₁ M₂ : GradedMod b} (h : M₁ = M₂) (y : M₁.comp (n + k)),
            (eqGradedHom h).toFun (n + k) y = (eqGradedHom (congrArg (fun X => shiftGraded X k) h)).toFun n y := by
          intro _ _ h y; subst h; rfl
        have h1eq : (extCpx (shiftCpx C k)).obj p = shiftGraded (C.obj p) k := by simp [extCpx, shiftCpx, h1]
        have h2eq : shiftGraded (C.obj (p + 1)) k = (extCpx (shiftCpx C k)).obj (p + 1) := by simp [extCpx, shiftCpx, hp1_1]
        have h3eq : (extCpx C).obj p = C.obj p := by simp [extCpx, h1]
        have h4eq : C.obj (p + 1) = (extCpx C).obj (p + 1) := by simp [extCpx, hp1_1]
        have hD : (shiftCpx (extCpx C) k).d p = shiftHom ((eqGradedHom h4eq).comp ((C.d p).comp (eqGradedHom h3eq))) k := by
          simp only [shiftCpx, extCpx, h0, h1, ↓reduceDIte]
        have hC : (extCpx (shiftCpx C k)).d p = (eqGradedHom h2eq).comp ((shiftHom (C.d p) k).comp (eqGradedHom h1eq)) := by
          simp only [extCpx, shiftCpx, h0, h1, ↓reduceDIte]
        simp only [h1, hp1_1, ↓reduceDIte]
        rw [hD, hC]
        change (eqGradedHom h4eq).toFun (n + k) ((C.d p).toFun (n + k) ((eqGradedHom h3eq).toFun (n + k)
            ((eqGradedHom (h1eq.trans (congrArg (fun X => shiftGraded X k) h3eq.symm))).toFun n x))) =
          (eqGradedHom (h2eq.symm.trans (congrArg (fun X => shiftGraded X k) h4eq))).toFun n
            ((eqGradedHom h2eq).toFun n ((C.d p).toFun (n + k) ((eqGradedHom h1eq).toFun n x)))
        erw [htr h3eq, eqGradedHom_comp_apply, htr h4eq, eqGradedHom_comp_apply]

lemma isLocalQis_extShiftHom {b : ℕ} (C : GradedCpx b) (k : ℤ) :
    IsLocalQis (extShiftHom C k) := by
  have hbij : ∀ (p : ℤ) (j : Fin (b + 1)), Function.Bijective (locMap ((extShiftHom C k).f p) {j}) := by
    intro p j
    by_cases h1 : p = 1
    · subst h1
      let g : GradedHom ((shiftCpx (extCpx C) k).obj 1) ((extCpx (shiftCpx C k)).obj 1) :=
        (eqGradedHom (by simp [shiftCpx, extCpx])).comp
          ((extShiftCokerInv C k).comp (eqGradedHom (by simp [shiftCpx, extCpx])))
      refine Function.bijective_iff_has_inverse.mpr ⟨locMap g {j}, fun x => ?_, fun y => ?_⟩
      · induction x using Quotient.inductionOn' with | h a => rfl
      · induction y using Quotient.inductionOn' with | h a => rfl
    · refine Function.bijective_iff_has_inverse.mpr
        ⟨locMap (eqGradedHom (by simp [shiftCpx, extCpx, h1])) {j}, fun x => ?_, fun y => ?_⟩
      · simp only [extShiftHom, h1, ↓reduceDIte]
        exact locMap_eqGradedHom_comp _ {j} x
      · simp only [extShiftHom, h1, ↓reduceDIte]
        exact locMap_eqGradedHom_comp _ {j} y
  intro j p
  let e0 := LinearEquiv.ofBijective (locMap ((extShiftHom C k).f p) {j}) (hbij p j)
  let e1 := LinearEquiv.ofBijective (locMap ((extShiftHom C k).f (p + 1)) {j}) (hbij (p + 1) j)
  let e2 := LinearEquiv.ofBijective (locMap ((extShiftHom C k).f (p + 1 + 1)) {j}) (hbij (p + 1 + 1) j)
  refine isQisTrip_of_equiv e0 e1 e2
    (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _)
    (fun v => (locMap_comm_cpxHom (extShiftHom C k) {j} p v).symm)
    (fun x => (locMap_comm_cpxHom (extShiftHom C k) {j} (p + 1) x).symm)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ⟨fun y hy => ⟨y, 0, hy, by simp⟩, fun x w _ hxw => ⟨w, hxw.symm⟩⟩

/-- Cohomological shift `C[1]` (`obj p = C.obj (p + 1)`, `d p = C.d (p + 1)`). -/
def cohomShift1 {b : ℕ} (C : GradedCpx b) : GradedCpx b where
  obj p := C.obj (p + 1)
  d p := C.d (p + 1)
  d_comp_d p n x := C.d_comp_d (p + 1) n x

end GradedTools

section H1Bridge

lemma GradedHom.ext_toFun {b : ℕ} {M N : GradedMod b} {f g : GradedHom M N}
    (h : ∀ n x, f.toFun n x = g.toFun n x) : f = g := by
  cases f; cases g; congr; funext n; exact LinearMap.ext (h n)

lemma H_iff_mem_Homog (m : ℕ) (n : ℤ) (q : MvPolynomial (Fin (m + 1)) ℂ) :
    (q = 0 ∨ 0 ≤ n ∧ q.IsHomogeneous n.toNat) ↔ q ∈ Homog m n := by
  constructor
  · rintro (rfl | ⟨hn, hq⟩)
    · exact zero_mem _
    · have hm := isHomogeneous_iff_mem_Homog.mp hq
      rwa [Int.toNat_of_nonneg hn] at hm
  · intro hq
    by_cases hn : 0 ≤ n
    · refine Or.inr ⟨hn, isHomogeneous_iff_mem_Homog.mpr ?_⟩
      rwa [Int.toNat_of_nonneg hn]
    · exact Or.inl (congrArg Subtype.val ((Homog_subsingleton_of_neg (by omega)).elim ⟨q, hq⟩ 0))

lemma valid_of_Ret {m : ℕ}
    (O : ℤ → ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ))
    (g : ∀ p, ℤ → Set (O p)) (P : ℤ → Prop)
    (hRet : ∀ p, ∃ (ι : ℕ) (t : ℤ), -(m : ℤ) ≤ t ∧ P t ∧
      ∃ (i : O p →ₗ[MvPolynomial (Fin (m + 1)) ℂ] Fin ι → MvPolynomial (Fin (m + 1)) ℂ)
        (r : (Fin ι → MvPolynomial (Fin (m + 1)) ℂ) →ₗ[MvPolynomial (Fin (m + 1)) ℂ] O p),
        (∀ n x, x ∈ g p n → r (i x) = x ∧ ∀ j, (i x j = 0 ∨ 0 ≤ n + t ∧ (i x j).IsHomogeneous (n + t).toNat)) ∧
        (∀ n y, (∀ j, (y j = 0 ∨ 0 ≤ n + t ∧ (y j).IsHomogeneous (n + t).toNat)) → r y ∈ g p n)) :
    ∀ p n, (0 : O p) ∈ g p n ∧
      (∀ x ∈ g p n, ∀ c : ℂ, ∀ y ∈ g p n, (C c : MvPolynomial (Fin (m + 1)) ℂ) • x + y ∈ g p n) ∧
      (∀ x ∈ g p n, ∀ k : Fin (m + 1), (X k : MvPolynomial (Fin (m + 1)) ℂ) • x ∈ g p (n + 1)) := by
  intro p n
  obtain ⟨ι, t, _, _, i, r, hi, hr⟩ := hRet p
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hr n 0 (fun _ => Or.inl rfl)
    rwa [map_zero] at h0
  · intro x hx c y hy
    have hxy := hr n ((C c : MvPolynomial (Fin (m + 1)) ℂ) • i x + i y) (fun j => by
      rw [H_iff_mem_Homog]
      have hx' : i x j ∈ Homog m (n + t) := (H_iff_mem_Homog m _ _).mp ((hi n x hx).2 j)
      have hy' : i y j ∈ Homog m (n + t) := (H_iff_mem_Homog m _ _).mp ((hi n y hy).2 j)
      have hc : (C c : MvPolynomial (Fin (m + 1)) ℂ) * i x j ∈ Homog m (n + t) := by
        simpa [MvPolynomial.C_mul'] using (Homog m (n + t)).smul_mem c hx'
      exact (Homog m (n + t)).add_mem hc hy')
    rwa [map_add, map_smul, (hi n x hx).1, (hi n y hy).1] at hxy
  · intro x hx k
    have hkx := hr (n + 1) ((X k : MvPolynomial (Fin (m + 1)) ℂ) • i x) (fun j => by
      rw [H_iff_mem_Homog]
      have hx' : i x j ∈ Homog m (n + t) := (H_iff_mem_Homog m _ _).mp ((hi n x hx).2 j)
      have hmul := X_mul_mem_Homog k hx'
      rwa [show n + t + 1 = n + 1 + t by omega] at hmul)
    rwa [map_smul, (hi n x hx).1] at hkx

structure GCModData (m : ℕ) where
  O : ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)
  g : ℤ → Set O
  h0 : ∀ n, (0 : O) ∈ g n
  hlin : ∀ n x, x ∈ g n → ∀ c : ℂ, ∀ y ∈ g n, (C c : MvPolynomial (Fin (m + 1)) ℂ) • x + y ∈ g n
  hX : ∀ n x, x ∈ g n → ∀ k : Fin (m + 1), (X k : MvPolynomial (Fin (m + 1)) ℂ) • x ∈ g (n + 1)

noncomputable def gcSubmod {m : ℕ} (D : GCModData m) (n : ℤ) :
    @Submodule ℂ D.O _ _ (Module.compHom D.O (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (m + 1)) ℂ)) :=
  letI : Module ℂ D.O := Module.compHom D.O (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (m + 1)) ℂ)
  { carrier := D.g n
    add_mem' := fun {x y} hx hy => by
      have h := D.hlin n x hx 1 y hy; rwa [map_one, one_smul] at h
    zero_mem' := D.h0 n
    smul_mem' := fun c {x} hx => by
      have h := D.hlin n x hx c 0 (D.h0 n); rwa [add_zero] at h }

noncomputable def gcMod {m : ℕ} (D : GCModData m) : GradedMod m :=
  letI : Module ℂ D.O := Module.compHom D.O (MvPolynomial.C : ℂ →+* MvPolynomial (Fin (m + 1)) ℂ)
  { comp := fun n => gcSubmod D n
    addCommGroup := fun _ => inferInstance
    module := fun _ => inferInstance
    mulZ := fun k n =>
      { toFun := fun x => ⟨(X k : MvPolynomial (Fin (m + 1)) ℂ) • x.1, D.hX n x.1 x.2 k⟩
        map_add' := fun x y => Subtype.ext (smul_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (by
          change (X k : MvPolynomial (Fin (m + 1)) ℂ) • ((C c : MvPolynomial (Fin (m + 1)) ℂ) • x.1) =
            (C c : MvPolynomial (Fin (m + 1)) ℂ) • ((X k : MvPolynomial (Fin (m + 1)) ℂ) • x.1)
          rw [smul_smul, smul_smul, mul_comm]) }
    mulZ_comm := fun i j n x => Subtype.ext (by
      change (X i : MvPolynomial (Fin (m + 1)) ℂ) • ((X j : MvPolynomial (Fin (m + 1)) ℂ) • x.1) =
        (X j : MvPolynomial (Fin (m + 1)) ℂ) • ((X i : MvPolynomial (Fin (m + 1)) ℂ) • x.1)
      rw [smul_smul, smul_smul, mul_comm]) }

lemma castComp_gcMod_val {m : ℕ} (D : GCModData m) {n₁ n₂ : ℤ} (h : n₁ = n₂)
    (x : (gcMod D).comp n₁) : (castComp (gcMod D) h x).1 = x.1 := by
  subst h; rfl

lemma locStep_gcMod_val {m : ℕ} (D : GCModData m) (k : Fin (m + 1)) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (x : (gcMod D).comp ((t₁ : ℤ) * ({k} : Finset (Fin (m + 1))).card)) :
    (locStep (gcMod D) {k} h x).1 = (X k : MvPolynomial (Fin (m + 1)) ℂ) ^ (t₂ - t₁) • x.1 := by
  induction h with
  | refl => rw [locStep_refl, Nat.sub_self, pow_zero, one_smul]
  | @step t hm ih =>
    rw [← locStep_trans (gcMod D) {k} hm (Nat.le_succ t) x,
        locStep_singleton_succ (gcMod D) k t, castComp_gcMod_val]
    change (X k : MvPolynomial (Fin (m + 1)) ℂ) • (locStep (gcMod D) {k} hm x).1 = _
    rw [ih, smul_smul, ← pow_succ', Nat.succ_sub hm]

lemma locStep_shift_gcMod_val {m : ℕ} (D : GCModData m) (s : ℤ) (k : Fin (m + 1))
    {t₁ t₂ : ℕ} (h : t₁ ≤ t₂)
    (x : (shiftGraded (gcMod D) s).comp ((t₁ : ℤ) * ({k} : Finset (Fin (m + 1))).card)) :
    (locStep (shiftGraded (gcMod D) s) {k} h x).1 =
      (X k : MvPolynomial (Fin (m + 1)) ℂ) ^ (t₂ - t₁) • x.1 := by
  induction h with
  | refl => rw [locStep_refl, Nat.sub_self, pow_zero, one_smul]
  | @step t hm ih =>
    rw [← locStep_trans (shiftGraded (gcMod D) s) {k} hm (Nat.le_succ t) x,
        locStep_singleton_succ (shiftGraded (gcMod D) s) k t,
        castComp_shiftGraded]
    erw [shiftGraded_mulZ_apply]
    rw [castComp_gcMod_val]
    change (X k : MvPolynomial (Fin (m + 1)) ℂ) • (locStep (shiftGraded (gcMod D) s) {k} hm x).1 = _
    rw [ih, smul_smul, ← pow_succ', Nat.succ_sub hm]

structure GCCpxData (m : ℕ) where
  O : ℤ → ModuleCat.{0} (MvPolynomial (Fin (m + 1)) ℂ)
  g : ∀ p, ℤ → Set (O p)
  d : ∀ p, O p →ₗ[MvPolynomial (Fin (m + 1)) ℂ] O (p + 1)
  h0 : ∀ p n, (0 : O p) ∈ g p n
  hlin : ∀ p n x, x ∈ g p n → ∀ c : ℂ, ∀ y ∈ g p n, (C c : MvPolynomial (Fin (m + 1)) ℂ) • x + y ∈ g p n
  hX : ∀ p n x, x ∈ g p n → ∀ k : Fin (m + 1), (X k : MvPolynomial (Fin (m + 1)) ℂ) • x ∈ g p (n + 1)
  hd : ∀ p n x, x ∈ g p n → d p x ∈ g (p + 1) n
  hd2 : ∀ p n x, x ∈ g p n → d (p + 1) (d p x) = 0

def GCCpxData.modData {m : ℕ} (X : GCCpxData m) (p : ℤ) : GCModData m :=
  ⟨X.O p, X.g p, X.h0 p, X.hlin p, X.hX p⟩

noncomputable def mkGCCpx {m : ℕ} (X : GCCpxData m) : GradedCpx m where
  obj p := gcMod (X.modData p)
  d p :=
    { toFun := fun n =>
        { toFun := fun x => ⟨X.d p x.1, X.hd p n x.1 x.2⟩
          map_add' := fun x y => Subtype.ext (map_add (X.d p) x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul (X.d p) (MvPolynomial.C c : MvPolynomial (Fin (m + 1)) ℂ) x.1) }
      comm_mulZ := fun k n x => Subtype.ext (map_smul (X.d p) (MvPolynomial.X k : MvPolynomial (Fin (m + 1)) ℂ) x.1) }
  d_comp_d p n x := Subtype.ext (X.hd2 p n x.1 x.2)

noncomputable def gcHom {m : ℕ} (D₁ D₂ : GCModData m) (f : D₁.O →ₗ[MvPolynomial (Fin (m + 1)) ℂ] D₂.O)
    (s₁ s₂ : ℤ) (hf : ∀ n x, x ∈ D₁.g (n + s₁) → f x ∈ D₂.g (n + s₂)) :
    GradedHom (shiftGraded (gcMod D₁) s₁) (shiftGraded (gcMod D₂) s₂) where
  toFun n :=
    { toFun := fun x => ⟨f x.1, hf n x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add f x.1 y.1)
      map_smul' := fun c x => Subtype.ext (map_smul f (MvPolynomial.C c : MvPolynomial (Fin (m + 1)) ℂ) x.1) }
  comm_mulZ k n x := Subtype.ext (by
    change f (castComp (gcMod D₁) _ _).1 = (castComp (gcMod D₂) _ _).1
    rw [castComp_gcMod_val, castComp_gcMod_val]
    exact map_smul f (MvPolynomial.X k : MvPolynomial (Fin (m + 1)) ℂ) x.1)

lemma mem_cast_deg {α : Type*} {g : ℤ → Set α} {n₁ n₂ : ℤ} (h : n₁ = n₂) {x : α} (hx : x ∈ g n₁) :
    x ∈ g n₂ := h ▸ hx

lemma isQisTrip_of_EQ {m : ℕ} (C₁ C₂ : GCCpxData m) (s₁ s₂ : ℤ)
    (f : ∀ p, C₁.O p →ₗ[MvPolynomial (Fin (m + 1)) ℂ] C₂.O p)
    (hf : ∀ p n x, x ∈ C₁.g p (n + s₁) → f p x ∈ C₂.g p (n + s₂) ∧ C₂.d p (f p x) = f (p + 1) (C₁.d p x))
    (k : Fin (m + 1)) (p : ℤ)
    (hInj : ∀ s : ℕ, ∀ n x y, (X k : MvPolynomial (Fin (m + 1)) ℂ) ^ s • C₁.d (p + 1) x = 0 →
      (X k : MvPolynomial (Fin (m + 1)) ℂ) ^ s • f (p + 1) x = C₂.d p y →
      x ∈ C₁.g (p + 1) (n + s₁) → y ∈ C₂.g p ((n + s) + s₂) →
      ∃ s' : ℕ, ∃ w, (X k : MvPolynomial (Fin (m + 1)) ℂ) ^ s' • x = C₁.d p w ∧ w ∈ C₁.g p ((n + s') + s₁))
    (hSurj : ∀ s : ℕ, ∀ n y, (X k : MvPolynomial (Fin (m + 1)) ℂ) ^ s • C₂.d (p + 1) y = 0 →
      y ∈ C₂.g (p + 1) (n + s₂) →
      ∃ s' : ℕ, ∃ x w, (X k : MvPolynomial (Fin (m + 1)) ℂ) ^ s' • C₁.d (p + 1) x = 0 ∧
        (X k : MvPolynomial (Fin (m + 1)) ℂ) ^ s' • y = f (p + 1) x + C₂.d p w ∧
        x ∈ C₁.g (p + 1) ((n + s') + s₁) ∧ w ∈ C₂.g p ((n + s') + s₂)) :
    let C := shiftCpx (mkGCCpx C₁) s₁
    let D := shiftCpx (mkGCCpx C₂) s₂
    let φ : CpxHom C D :=
      { f := fun q => gcHom (C₁.modData q) (C₂.modData q) (f q) s₁ s₂ (fun n x hx => (hf q n x hx).1)
        comm := fun q n x => Subtype.ext (hf q n x.1 x.2).2 }
    IsQisTrip (locMap (C.d p) {k}) (locMap (C.d (p + 1)) {k})
      (locMap (D.d p) {k}) (locMap (D.d (p + 1)) {k}) (locMap (φ.f (p + 1)) {k}) := by
  intro C D φ
  let R := MvPolynomial (Fin (m + 1)) ℂ
  let z : R := X k
  have hcard1 : ({k} : Finset (Fin (m + 1))).card = 1 := Finset.card_singleton k
  have hmk_eq_zero : ∀ (M : GCModData m) (s : ℤ) (t : ℕ)
      (x : (shiftGraded (gcMod M) s).comp ((t : ℤ) * ({k} : Finset (Fin (m + 1))).card)),
      locMk (shiftGraded (gcMod M) s) {k} t x = 0 ↔ ∃ u : ℕ, z ^ u • x.1 = 0 := by
    intro M s t x
    change locMk _ {k} t x = locMk _ {k} 0 0 ↔ _
    rw [locMk_eq_iff]
    constructor
    · rintro ⟨N, h1, _, hst⟩
      refine ⟨N - t, ?_⟩
      have hv := congrArg Subtype.val hst
      rw [locStep_shift_gcMod_val, map_zero] at hv
      exact hv
    · rintro ⟨u, hu⟩
      refine ⟨t + u, Nat.le_add_right t u, Nat.zero_le _, Subtype.ext ?_⟩
      rw [locStep_shift_gcMod_val, Nat.add_sub_cancel_left, map_zero]
      exact hu
  constructor
  · intro y hy
    induction y using Quotient.inductionOn' with | h a =>
    rcases a with ⟨t, y0⟩
    have hy0 : locMk (D.obj (p + 1 + 1)) {k} t ((D.d (p + 1)).toFun _ y0) = 0 := hy
    obtain ⟨u, hu⟩ := (hmk_eq_zero (C₂.modData (p + 1 + 1)) s₂ t ((D.d (p + 1)).toFun _ y0)).mp hy0
    change z ^ u • C₂.d (p + 1) y0.1 = 0 at hu
    have hy_mem : y0.1 ∈ C₂.g (p + 1) ((t : ℤ) + s₂) :=
      mem_cast_deg (by rw [hcard1, Nat.cast_one, mul_one]) y0.2
    obtain ⟨s', x1, w1, hdx1, heq1, hx1, hw1⟩ := hSurj u (t : ℤ) y0.1 hu hy_mem
    let t' : ℕ := t + s'
    have ht'1 : ((t : ℤ) + (s' : ℤ)) + s₁ = ((t' : ℤ) * ({k} : Finset (Fin (m + 1))).card) + s₁ := by
      dsimp [t']; rw [hcard1]; push_cast; ring
    have ht'2 : ((t : ℤ) + (s' : ℤ)) + s₂ = ((t' : ℤ) * ({k} : Finset (Fin (m + 1))).card) + s₂ := by
      dsimp [t']; rw [hcard1]; push_cast; ring
    let x' : (C.obj (p + 1)).comp ((t' : ℤ) * ({k} : Finset (Fin (m + 1))).card) := ⟨x1, mem_cast_deg ht'1 hx1⟩
    let w' : (D.obj p).comp ((t' : ℤ) * ({k} : Finset (Fin (m + 1))).card) := ⟨w1, mem_cast_deg ht'2 hw1⟩
    refine ⟨locMk (C.obj (p + 1)) {k} t' x', locMk (D.obj p) {k} t' w', ?_, ?_⟩
    · exact (hmk_eq_zero (C₁.modData (p + 1 + 1)) s₁ t' ((C.d (p + 1)).toFun _ x')).mpr ⟨s', hdx1⟩
    · change locMk (D.obj (p + 1)) {k} t' ((φ.f (p + 1)).toFun _ x') +
        locMk (D.obj (p + 1)) {k} t' ((D.d p).toFun _ w') = locMk (D.obj (p + 1)) {k} t y0
      rw [locMk_add_same, locMk_eq_iff]
      refine ⟨t', le_refl t', Nat.le_add_right t s', Subtype.ext ?_⟩
      have hL := locStep_shift_gcMod_val (C₂.modData (p + 1)) s₂ k (le_refl t')
        (((φ.f (p + 1)).toFun _ x') + ((D.d p).toFun _ w'))
      have hR := locStep_shift_gcMod_val (C₂.modData (p + 1)) s₂ k (Nat.le_add_right t s') y0
      rw [Nat.sub_self, pow_zero, one_smul] at hL
      rw [Nat.add_sub_cancel_left] at hR
      exact hL.trans (heq1.symm.trans hR.symm)
  · intro x w hdx hfw
    induction x using Quotient.inductionOn' with | h a =>
    induction w using Quotient.inductionOn' with | h c =>
    rcases a with ⟨t₁, x0⟩; rcases c with ⟨t₂, w0⟩
    have hdx0 : locMk (C.obj (p + 1 + 1)) {k} t₁ ((C.d (p + 1)).toFun _ x0) = 0 := hdx
    obtain ⟨u₁, hu₁⟩ := (hmk_eq_zero (C₁.modData (p + 1 + 1)) s₁ t₁ ((C.d (p + 1)).toFun _ x0)).mp hdx0
    change z ^ u₁ • C₁.d (p + 1) x0.1 = 0 at hu₁
    have hfw0 : locMk (D.obj (p + 1)) {k} t₁ ((φ.f (p + 1)).toFun _ x0) =
        locMk (D.obj (p + 1)) {k} t₂ ((D.d p).toFun _ w0) := hfw
    rw [locMk_eq_iff] at hfw0
    rcases hfw0 with ⟨N, h1, h2, hst⟩
    let M0 : ℕ := max (t₁ + u₁) N
    let s : ℕ := M0 - t₁
    have hdx_s : z ^ s • C₁.d (p + 1) x0.1 = 0 := by
      have hge : u₁ ≤ s := by dsimp [s, M0]; omega
      rw [show s = (s - u₁) + u₁ by omega, pow_add, mul_smul, hu₁, smul_zero]
    let y1 : C₂.O p := z ^ (M0 - t₂) • w0.1
    have hfw_s : z ^ s • f (p + 1) x0.1 = C₂.d p y1 := by
      have hv := congrArg Subtype.val hst
      have hL := locStep_shift_gcMod_val (C₂.modData (p + 1)) s₂ k h1 ((φ.f (p + 1)).toFun _ x0)
      have hR := locStep_shift_gcMod_val (C₂.modData (p + 1)) s₂ k h2 ((D.d p).toFun _ w0)
      have hv' : z ^ (N - t₁) • f (p + 1) x0.1 = z ^ (N - t₂) • C₂.d p w0.1 := hL.symm.trans (hv.trans hR)
      have hmul := congrArg (fun v : C₂.O (p + 1) => z ^ (M0 - N) • v) hv'
      rw [smul_smul, smul_smul, ← pow_add, ← pow_add] at hmul
      have hs1 : M0 - N + (N - t₁) = s := by dsimp [s, M0]; omega
      have hs2 : M0 - N + (N - t₂) = M0 - t₂ := by dsimp [M0]; omega
      rw [hs1, hs2] at hmul
      exact hmul.trans (map_smul (C₂.d p) (z ^ (M0 - t₂)) w0.1).symm
    have hx_mem : x0.1 ∈ C₁.g (p + 1) ((t₁ : ℤ) + s₁) :=
      mem_cast_deg (by rw [hcard1, Nat.cast_one, mul_one]) x0.2
    have hy_mem : y1 ∈ C₂.g p (((t₁ : ℤ) + (s : ℤ)) + s₂) := by
      have hM0_ge : t₂ ≤ M0 := by dsimp [M0]; omega
      let hstep := locStep (D.obj p) {k} hM0_ge w0
      have hval : hstep.1 = y1 := locStep_shift_gcMod_val (C₂.modData p) s₂ k hM0_ge w0
      rw [← hval]
      exact mem_cast_deg (by rw [hcard1, Nat.cast_one, mul_one]; dsimp [s, M0]; omega) hstep.2
    obtain ⟨s', w1, heq1, hw1⟩ := hInj s (t₁ : ℤ) x0.1 y1 hdx_s hfw_s hx_mem hy_mem
    let t' : ℕ := t₁ + s'
    have ht' : ((t₁ : ℤ) + (s' : ℤ)) + s₁ = ((t' : ℤ) * ({k} : Finset (Fin (m + 1))).card) + s₁ := by
      dsimp [t']; rw [hcard1]; push_cast; ring
    let w' : (C.obj p).comp ((t' : ℤ) * ({k} : Finset (Fin (m + 1))).card) := ⟨w1, mem_cast_deg ht' hw1⟩
    refine ⟨locMk (C.obj p) {k} t' w', ?_⟩
    change locMk (C.obj (p + 1)) {k} t' ((C.d p).toFun _ w') = locMk (C.obj (p + 1)) {k} t₁ x0
    rw [locMk_eq_iff]
    refine ⟨t', le_refl t', Nat.le_add_right t₁ s', Subtype.ext ?_⟩
    have hL := locStep_shift_gcMod_val (C₁.modData (p + 1)) s₁ k (le_refl t') ((C.d p).toFun _ w')
    have hR := locStep_shift_gcMod_val (C₁.modData (p + 1)) s₁ k (Nat.le_add_right t₁ s') x0
    rw [Nat.sub_self, pow_zero, one_smul] at hL
    rw [Nat.add_sub_cancel_left] at hR
    exact hL.trans (heq1.symm.trans hR.symm)

lemma isExact_loc_of_gc {m : ℕ} (C₀ : GCCpxData m) (k : Fin (m + 1)) (p : ℤ)
    (hex : ∀ s : ℕ, ∀ n x, (X k : MvPolynomial (Fin (m + 1)) ℂ) ^ s • C₀.d (p + 1) x = 0 → x ∈ C₀.g (p + 1) n →
      ∃ s' : ℕ, ∃ w, (X k : MvPolynomial (Fin (m + 1)) ℂ) ^ s' • x = C₀.d p w ∧ w ∈ C₀.g p (n + s')) :
    let C := mkGCCpx C₀
    ∀ y : Loc0 (C.obj (p + 1)) {k}, locMap (C.d (p + 1)) {k} y = 0 →
      ∃ w : Loc0 (C.obj p) {k}, locMap (C.d p) {k} w = y := by
  intro C y hy
  have hcard1 : ({k} : Finset (Fin (m + 1))).card = 1 := Finset.card_singleton k
  induction y using Quotient.inductionOn' with | h a =>
  rcases a with ⟨t, y0⟩
  have hy0 : locMk (C.obj (p + 1 + 1)) {k} t ((C.d (p + 1)).toFun _ y0) = locMk _ {k} 0 0 := hy
  rw [locMk_eq_iff] at hy0
  rcases hy0 with ⟨N, h1, h2, hst⟩
  have hv := congrArg Subtype.val hst
  have hL := locStep_gcMod_val (C₀.modData (p + 1 + 1)) k h1 ((C.d (p + 1)).toFun _ y0)
  have hR : (locStep (C.obj (p + 1 + 1)) {k} h2 0).1 = (0 : C₀.O (p + 1 + 1)) := by rw [map_zero]; rfl
  have hv' : (X k : MvPolynomial (Fin (m + 1)) ℂ) ^ (N - t) • C₀.d (p + 1) y0.1 = 0 :=
    hL.symm.trans (hv.trans hR)
  have hy_mem : y0.1 ∈ C₀.g (p + 1) (t : ℤ) :=
    mem_cast_deg (by rw [hcard1, Nat.cast_one, mul_one]) y0.2
  obtain ⟨s', w1, heq1, hw1⟩ := hex (N - t) (t : ℤ) y0.1 hv' hy_mem
  let t' : ℕ := t + s'
  have ht' : (t : ℤ) + (s' : ℤ) = (t' : ℤ) * ({k} : Finset (Fin (m + 1))).card := by
    dsimp [t']; rw [hcard1]; push_cast; ring
  let w' : (C.obj p).comp ((t' : ℤ) * ({k} : Finset (Fin (m + 1))).card) := ⟨w1, mem_cast_deg ht' hw1⟩
  refine ⟨locMk (C.obj p) {k} t' w', ?_⟩
  change locMk (C.obj (p + 1)) {k} t' ((C.d p).toFun _ w') = locMk (C.obj (p + 1)) {k} t y0
  rw [locMk_eq_iff]
  refine ⟨t', le_refl t', Nat.le_add_right t s', Subtype.ext ?_⟩
  have hL2 := locStep_gcMod_val (C₀.modData (p + 1)) k (le_refl t') ((C.d p).toFun _ w')
  have hR2 := locStep_gcMod_val (C₀.modData (p + 1)) k (Nat.le_add_right t s') y0
  rw [Nat.sub_self, pow_zero, one_smul] at hL2
  rw [Nat.add_sub_cancel_left] at hR2
  exact hL2.trans (heq1.symm.trans hR2.symm)

def truncLe0 {m : ℕ} (C : GradedCpx m) : GradedCpx m where
  obj p := if p ≤ 0 then C.obj p else zeroGraded m
  d p :=
    if hp : p < 0 then
      (eqGradedHom (by rw [if_pos (by omega : p + 1 ≤ 0)])).comp
        ((C.d p).comp (eqGradedHom (by rw [if_pos (by omega : p ≤ 0)])))
    else
      GradedHom.zero _ _
  d_comp_d p n x := by
    by_cases hp1 : p + 1 < 0
    · have hp : p < 0 := by omega
      simp only [hp, hp1, ↓reduceDIte, gradedHom_comp_apply, eqGradedHom_comp_apply]
      change (eqGradedHom _).toFun n ((C.d (p + 1)).toFun n ((eqGradedHom (rfl : C.obj (p + 1) = C.obj (p + 1))).toFun n
        ((C.d p).toFun n ((eqGradedHom _).toFun n x)))) = 0
      rw [eqGradedHom_rfl]; change (eqGradedHom _).toFun n ((C.d (p + 1)).toFun n ((C.d p).toFun n _)) = 0
      rw [C.d_comp_d, map_zero]
    · simp only [hp1, ↓reduceDIte]; rfl

def extToOrig {m : ℕ} (C : GradedCpx m) (hC2 : ∀ p > 1, ∀ n, Subsingleton ((C.obj p).comp n)) :
    CpxHom (extCpx (truncLe0 C)) C where
  f p :=
    if h1 : p = 1 then
      let cokerTo1 : GradedHom (cokerGraded ((truncLe0 C).d (-1))) (C.obj 1) :=
        { toFun := fun n =>
            Submodule.liftQ (LinearMap.range (((truncLe0 C).d (-1)).toFun n))
              (((C.d 0).toFun n).comp ((eqGradedHom (by simp [truncLe0] : (truncLe0 C).obj (-1 + 1) = C.obj 0)).toFun n)) (by
                rintro y ⟨x, rfl⟩
                simp only [LinearMap.mem_ker, LinearMap.comp_apply]
                have hdm1 : (truncLe0 C).d (-1) =
                    (eqGradedHom (by simp [truncLe0] : C.obj (-1 + 1) = (truncLe0 C).obj (-1 + 1))).comp
                      ((C.d (-1)).comp (eqGradedHom (by simp [truncLe0] : (truncLe0 C).obj (-1) = C.obj (-1)))) := by
                  simp only [truncLe0, show (-1 : ℤ) < 0 by omega, ↓reduceDIte]
                rw [hdm1]
                simp only [gradedHom_comp_apply, eqGradedHom_comp_apply]
                exact C.d_comp_d (-1) n ((eqGradedHom (by simp [truncLe0] : (truncLe0 C).obj (-1) = C.obj (-1))).toFun n x))
          comm_mulZ := fun k n x => by
            induction x using Quotient.inductionOn' with | h y =>
            have h0eq : (truncLe0 C).obj (-1 + 1) = C.obj 0 := by simp [truncLe0]
            change (C.d 0).toFun (n + 1) ((eqGradedHom h0eq).toFun (n + 1) (((truncLe0 C).obj (-1 + 1)).mulZ k n y)) =
              (C.obj (0 + 1)).mulZ k n ((C.d 0).toFun n ((eqGradedHom h0eq).toFun n y))
            rw [(eqGradedHom h0eq).comm_mulZ, (C.d 0).comm_mulZ] }
      (eqGradedHom (by rw [h1])).comp
        (cokerTo1.comp (eqGradedHom (by simp [extCpx, h1])))
    else if hp : p ≤ 0 then
      eqGradedHom (by simp [extCpx, truncLe0, h1, hp])
    else
      GradedHom.zero _ _
  comm p n x := by
    by_cases hlt : p < 0
    · have hp1 : p ≠ 1 := by omega
      have hp0 : p ≠ 0 := by omega
      have hple : p ≤ 0 := by omega
      have hpp1 : p + 1 ≠ 1 := by omega
      have hpp1le : p + 1 ≤ 0 := by omega
      have h1 : (extCpx (truncLe0 C)).d p =
          (eqGradedHom (by simp [extCpx, truncLe0, hpp1, hpp1le] : C.obj (p + 1) = (extCpx (truncLe0 C)).obj (p + 1))).comp
            ((C.d p).comp (eqGradedHom (by simp [extCpx, truncLe0, hp1, hple] : (extCpx (truncLe0 C)).obj p = C.obj p))) := by
        have hA : (extCpx (truncLe0 C)).d p = (eqGradedHom (by simp [extCpx, hpp1])).comp
            (((truncLe0 C).d p).comp (eqGradedHom (by simp [extCpx, hp1]))) := by
          simp only [extCpx, hp0, hp1, ↓reduceDIte]
        have hB : (truncLe0 C).d p = (eqGradedHom (by simp [truncLe0, hpp1le])).comp
            ((C.d p).comp (eqGradedHom (by simp [truncLe0, hple]))) := by
          simp only [truncLe0, hlt, ↓reduceDIte]
        rw [hA, hB]; exact GradedHom.ext_toFun fun k y => by simp [gradedHom_comp_apply, eqGradedHom_comp_apply]
      simp only [hp1, hple, hpp1, hpp1le, ↓reduceDIte]
      rw [h1]
      simp only [gradedHom_comp_apply, eqGradedHom_comp_apply, eqGradedHom_rfl, GradedHom.id, LinearMap.id_apply]
    · by_cases hp0 : p = 0
      · subst hp0
        simp only [show (0 : ℤ) ≠ 1 by omega, show (0 : ℤ) ≤ 0 by omega,
          show (0 : ℤ) + 1 = 1 by omega, ↓reduceDIte]
        have hdext : (extCpx (truncLe0 C)).d 0 =
            (eqGradedHom (by simp [extCpx] : cokerGraded ((truncLe0 C).d (-1)) = (extCpx (truncLe0 C)).obj (0 + 1))).comp
              ((cokerProj ((truncLe0 C).d (-1))).comp
                (eqGradedHom (by simp [extCpx] : (extCpx (truncLe0 C)).obj 0 = (truncLe0 C).obj (-1 + 1)))) := by
          simp only [extCpx, ↓reduceDIte]
        rw [hdext]
        simp only [gradedHom_comp_apply, eqGradedHom_comp_apply, eqGradedHom_rfl, GradedHom.id, LinearMap.id_apply]
        rfl
      · exact (hC2 (p + 1) (by omega) n).elim _ _

lemma isLocalQis_extToOrig {m : ℕ} (C : GradedCpx m)
    (hC2 : ∀ p > 1, ∀ n, Subsingleton ((C.obj p).comp n))
    (hEx : ∀ k : Fin (m + 1), ∀ p : ℤ, p = -1 ∨ p = 0 →
      ∀ y : Loc0 (C.obj (p + 1)) {k}, locMap (C.d (p + 1)) {k} y = 0 →
        ∃ w : Loc0 (C.obj p) {k}, locMap (C.d p) {k} w = y) :
    IsLocalQis (extToOrig C hC2) := by
  have hsubLoc : ∀ (M : GradedMod m) (k : Fin (m + 1)),
      (∀ n, Subsingleton (M.comp n)) → Subsingleton (Loc0 M {k}) := fun M k hs =>
    ⟨fun x y => by
      induction x using Quotient.inductionOn' with | h a =>
      induction y using Quotient.inductionOn' with | h c =>
      change locMk M {k} a.1 a.2 = locMk M {k} c.1 c.2
      rw [locMk_eq_iff M {k}]
      exact ⟨max a.1 c.1, le_max_left _ _, le_max_right _ _, (hs _).elim _ _⟩⟩
  let heqEquiv : ∀ {M N : GradedMod m} (_ : M = N) (k : Fin (m + 1)),
      Loc0 M {k} ≃ₗ[ℂ] Loc0 N {k} := fun h k =>
    { toFun := locMap (eqGradedHom h) {k}
      invFun := locMap (eqGradedHom h.symm) {k}
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := locMap_eqGradedHom_comp h {k}
      right_inv := locMap_eqGradedHom_comp h.symm {k} }
  have hcancel : ∀ {M₁ M₂ N₁ N₂ : GradedMod m} (h₁ : M₁ = N₁) (h₂ : N₂ = M₂) (f : GradedHom N₁ N₂)
      (k : Fin (m + 1)) (x : Loc0 M₁ {k}),
      locMap (eqGradedHom h₂.symm) {k} (locMap ((eqGradedHom h₂).comp (f.comp (eqGradedHom h₁))) {k} x) =
        locMap f {k} (locMap (eqGradedHom h₁) {k} x) := by
    intro _ _ _ _ h₁ h₂ f k x
    subst h₁; subst h₂
    simp only [eqGradedHom, locMap_comp, locMap_id, LinearMap.comp_apply, LinearMap.id_apply]
  intro k p
  by_cases hp_le : p ≤ -2
  · have he0 : (extCpx (truncLe0 C)).obj p = C.obj p := by simp [extCpx, truncLe0, show p ≠ 1 by omega, show p ≤ 0 by omega]
    have he1 : (extCpx (truncLe0 C)).obj (p + 1) = C.obj (p + 1) := by simp [extCpx, truncLe0, show p + 1 ≠ 1 by omega, show p + 1 ≤ 0 by omega]
    have he2 : (extCpx (truncLe0 C)).obj (p + 1 + 1) = C.obj (p + 1 + 1) := by simp [extCpx, truncLe0, show p + 1 + 1 ≠ 1 by omega, show p + 1 + 1 ≤ 0 by omega]
    have htriv : IsQisTrip (locMap (C.d p) {k}) (locMap (C.d (p + 1)) {k})
        (locMap (C.d p) {k}) (locMap (C.d (p + 1)) {k}) LinearMap.id :=
      ⟨fun y hy => ⟨y, 0, hy, by simp⟩, fun x w _ hxw => ⟨w, hxw.symm⟩⟩
    refine isQisTrip_of_equiv
      (heqEquiv he0 k) (heqEquiv he1 k) (heqEquiv he2 k)
      (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _)
      ?_ ?_ (fun _ => rfl) (fun _ => rfl) ?_ htriv
    · intro v
      have h1 : (extCpx (truncLe0 C)).d p = (eqGradedHom he1.symm).comp ((C.d p).comp (eqGradedHom he0)) := by
        have hA : (extCpx (truncLe0 C)).d p = (eqGradedHom (by simp [extCpx, show p + 1 ≠ 1 by omega])).comp
            (((truncLe0 C).d p).comp (eqGradedHom (by simp [extCpx, show p ≠ 1 by omega]))) := by
          simp only [extCpx, show p ≠ 0 by omega, show p ≠ 1 by omega, ↓reduceDIte]
        have hB : (truncLe0 C).d p = (eqGradedHom (by simp [truncLe0, show p + 1 ≤ 0 by omega])).comp
            ((C.d p).comp (eqGradedHom (by simp [truncLe0, show p ≤ 0 by omega]))) := by
          simp only [truncLe0, show p < 0 by omega, ↓reduceDIte]
        rw [hA, hB]; exact GradedHom.ext_toFun fun n x => by simp [gradedHom_comp_apply, eqGradedHom_comp_apply]
      rw [h1]; exact hcancel he0 he1.symm (C.d p) k v
    · intro x
      have h1 : (extCpx (truncLe0 C)).d (p + 1) = (eqGradedHom he2.symm).comp ((C.d (p + 1)).comp (eqGradedHom he1)) := by
        have hA : (extCpx (truncLe0 C)).d (p + 1) = (eqGradedHom (by simp [extCpx, show p + 1 + 1 ≠ 1 by omega])).comp
            (((truncLe0 C).d (p + 1)).comp (eqGradedHom (by simp [extCpx, show p + 1 ≠ 1 by omega]))) := by
          simp only [extCpx, show p + 1 ≠ 0 by omega, show p + 1 ≠ 1 by omega, ↓reduceDIte]
        have hB : (truncLe0 C).d (p + 1) = (eqGradedHom (by simp [truncLe0, show p + 1 + 1 ≤ 0 by omega])).comp
            ((C.d (p + 1)).comp (eqGradedHom (by simp [truncLe0, show p + 1 ≤ 0 by omega]))) := by
          simp only [truncLe0, show p + 1 < 0 by omega, ↓reduceDIte]
        rw [hA, hB]; exact GradedHom.ext_toFun fun n x => by simp [gradedHom_comp_apply, eqGradedHom_comp_apply]
      rw [h1]; exact hcancel he1 he2.symm (C.d (p + 1)) k x
    · intro x
      simp only [extToOrig, show p + 1 ≠ 1 by omega, show p + 1 ≤ 0 by omega, ↓reduceDIte,
        LinearEquiv.refl_apply, LinearMap.id_apply]
      rfl
  · by_cases hpm1 : p = -1
    · subst hpm1
      constructor
      · intro y hy
        obtain ⟨w, hw⟩ := hEx k (-1) (Or.inl rfl) y hy
        exact ⟨0, w, map_zero _, (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans hw)⟩
      · intro x _ hdx _
        have hm1C : (extCpx (truncLe0 C)).obj (-1) = (truncLe0 C).obj (-1) := by simp [extCpx]
        have h0C : (extCpx (truncLe0 C)).obj (-1 + 1) = (truncLe0 C).obj (-1 + 1) := by simp [extCpx]
        have h1C : (extCpx (truncLe0 C)).obj (-1 + 1 + 1) = cokerGraded ((truncLe0 C).d (-1)) := by simp [extCpx]
        have hd0 : (extCpx (truncLe0 C)).d (-1 + 1) =
            (eqGradedHom h1C.symm).comp ((cokerProj ((truncLe0 C).d (-1))).comp (eqGradedHom h0C)) := by
          simp only [extCpx, show (-1 : ℤ) + 1 = 0 by omega, ↓reduceDIte]
        have hdm1 : (extCpx (truncLe0 C)).d (-1) =
            (eqGradedHom h0C.symm).comp (((truncLe0 C).d (-1)).comp (eqGradedHom hm1C)) := by
          simp only [extCpx, show (-1 : ℤ) ≠ 0 by omega, show (-1 : ℤ) ≠ 1 by omega, ↓reduceDIte]
        have hcp0 : locMap (cokerProj ((truncLe0 C).d (-1))) {k} (locMap (eqGradedHom h0C) {k} x) = 0 := by
          rw [← hcancel h0C h1C.symm (cokerProj ((truncLe0 C).d (-1))) k x, ← hd0, hdx, map_zero]
        obtain ⟨v, hv⟩ := ker_locMap_cokerProj ((truncLe0 C).d (-1)) k _ hcp0
        refine ⟨locMap (eqGradedHom hm1C.symm) {k} v, ?_⟩
        apply (heqEquiv h0C k).injective
        change locMap (eqGradedHom h0C) {k} (locMap ((extCpx (truncLe0 C)).d (-1)) {k} _) = _
        rw [hdm1, hcancel hm1C h0C.symm ((truncLe0 C).d (-1)) k, locMap_eqGradedHom_comp hm1C.symm {k} v, hv]; rfl
    · by_cases hp0 : p = 0
      · subst hp0
        constructor
        · intro y hy
          obtain ⟨w, hw⟩ := hEx k 0 (Or.inr rfl) y hy
          exact ⟨0, w, map_zero _, (congrArg (· + _) (map_zero _)).trans ((zero_add _).trans hw)⟩
        · intro x _ _ _
          have h0C : (extCpx (truncLe0 C)).obj 0 = (truncLe0 C).obj (-1 + 1) := by simp [extCpx]
          have heqC : (extCpx (truncLe0 C)).obj (0 + 1) = cokerGraded ((truncLe0 C).d (-1)) := by simp [extCpx]
          have hd0C : (extCpx (truncLe0 C)).d 0 = (eqGradedHom heqC.symm).comp ((cokerProj ((truncLe0 C).d (-1))).comp (eqGradedHom h0C)) := by
            simp only [extCpx, ↓reduceDIte]
          obtain ⟨v, hv⟩ := locMap_cokerProj_surj ((truncLe0 C).d (-1)) k (locMap (eqGradedHom heqC) {k} x)
          refine ⟨locMap (eqGradedHom h0C.symm) {k} v, ?_⟩
          apply (heqEquiv heqC k).injective
          change locMap (eqGradedHom heqC) {k} (locMap ((extCpx (truncLe0 C)).d 0) {k} _) = _
          rw [hd0C, hcancel h0C heqC.symm (cokerProj ((truncLe0 C).d (-1))) k, locMap_eqGradedHom_comp h0C.symm {k} v, hv]; rfl
      · haveI : Subsingleton (Loc0 ((extCpx (truncLe0 C)).obj (p + 1)) {k}) := by
          apply hsubLoc; intro n
          change Subsingleton ((if p + 1 = 1 then cokerGraded ((truncLe0 C).d (-1)) else (truncLe0 C).obj (p + 1)).comp n)
          rw [if_neg (by omega)]
          change Subsingleton ((if p + 1 ≤ 0 then C.obj (p + 1) else zeroGraded m).comp n)
          rw [if_neg (by omega)]; change Subsingleton PUnit; exact inferInstance
        haveI : Subsingleton (Loc0 (C.obj (p + 1)) {k}) := hsubLoc _ k (hC2 (p + 1) (by omega))
        exact isQisTrip_of_subsingleton _ _ _ _ _

def shiftZeroCpxHom {m : ℕ} (C : GradedCpx m) : CpxHom (shiftCpx C 0) C where
  f p :=
    { toFun := fun n => castComp (C.obj p) (add_zero n)
      comm_mulZ := fun j n x => by
        change castComp (C.obj p) _ ((shiftGraded (C.obj p) 0).mulZ j n x) = (C.obj p).mulZ j n (castComp (C.obj p) _ x)
        erw [shiftGraded_mulZ_apply, castComp_mulZ]
        rw [castComp_trans] }
  comm p n x := (C.d p).comm_castComp (add_zero n) x

lemma isLocalQis_shiftZeroCpxHom {m : ℕ} (C : GradedCpx m) : IsLocalQis (shiftZeroCpxHom C) := by
  let invH : ∀ M : GradedMod m, GradedHom M (shiftGraded M 0) := fun M =>
    { toFun := fun n => castComp M (add_zero n).symm
      comm_mulZ := fun j n x => by
        change castComp M _ (M.mulZ j n x) = (shiftGraded M 0).mulZ j n (castComp M _ x)
        erw [shiftGraded_mulZ_apply, castComp_mulZ]
        rw [castComp_trans] }
  let e : ∀ (p : ℤ) (k : Fin (m + 1)), Loc0 ((shiftCpx C 0).obj p) {k} ≃ₗ[ℂ] Loc0 (C.obj p) {k} := fun p k =>
    { toFun := locMap ((shiftZeroCpxHom C).f p) {k}
      invFun := locMap (invH (C.obj p)) {k}
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x => by
        induction x using Quotient.inductionOn' with | h a =>
        exact congrArg (locMk _ {k} a.1) ((castComp_trans (C.obj p) (add_zero _) (add_zero _).symm a.2).trans (castComp_self (C.obj p) _ a.2))
      right_inv := fun x => by
        induction x using Quotient.inductionOn' with | h a =>
        exact congrArg (locMk _ {k} a.1) ((castComp_trans (C.obj p) (add_zero _).symm (add_zero _) a.2).trans (castComp_self (C.obj p) _ a.2)) }
  intro k p
  refine isQisTrip_of_equiv (e p k) (e (p + 1) k) (e (p + 1 + 1) k)
    (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _)
    (fun v => (locMap_comm_cpxHom (shiftZeroCpxHom C) {k} p v).symm)
    (fun x => (locMap_comm_cpxHom (shiftZeroCpxHom C) {k} (p + 1) x).symm)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ⟨fun y hy => ⟨y, 0, hy, by simp⟩, fun x w _ h => ⟨w, h.symm⟩⟩

lemma totAcyclicAt_ext_shift0_iff {m : ℕ} (C : GradedCpx m) (n : ℤ) :
    TotAcyclicAt (extCpx (shiftCpx C 0)) n ↔ TotAcyclicAt (extCpx C) n := by
  have hext := isLocalQis_extShiftHom C 0
  have hsh0 := isLocalQis_shiftZeroCpxHom (extCpx C)
  constructor
  · intro h; exact totAcyclicAt_of_localQis_right hsh0 (totAcyclicAt_of_localQis_right hext h)
  · intro h; exact totAcyclicAt_of_localQis_left hext (totAcyclicAt_of_localQis_left hsh0 h)

lemma totAcyclicAt_shift_ext_shift0_iff {m : ℕ} (C : GradedCpx m) (a n : ℤ) :
    TotAcyclicAt (shiftCpx (extCpx (shiftCpx C 0)) a) n ↔ TotAcyclicAt (shiftCpx (extCpx C) a) n := by
  have hext := isLocalQis_shiftCpxHom _ (isLocalQis_extShiftHom C 0) a
  have hsh0 := isLocalQis_shiftCpxHom _ (isLocalQis_shiftZeroCpxHom (extCpx C)) a
  constructor
  · intro h; exact totAcyclicAt_of_localQis_right hsh0 (totAcyclicAt_of_localQis_right hext h)
  · intro h; exact totAcyclicAt_of_localQis_left hext (totAcyclicAt_of_localQis_left hsh0 h)

end H1Bridge

end MO181518

theorem OMA.solution : OMA.R_mo_181518_R1_H2_R1.H1 := by
  intro a b ha m R GC H V Ret EQ W0 W Z S Sh hW0_d hWV hZV hSV hSh_d hW0_Ret hW0_W hW_Z hS_Z hSh_S hSh_Ret hSh_neg hSh_ex
  have hW0_mod := MO181518.valid_of_Ret W0.1 W0.2.1 (· < 0) hW0_Ret
  have hSh_mod := MO181518.valid_of_Ret Sh.1 Sh.2.1 (fun _ => True) hSh_Ret
  let dW0 : MO181518.GCCpxData m :=
    ⟨W0.1, W0.2.1, W0.2.2, fun p n => (hW0_mod p n).1, fun p n x hx c y hy => (hW0_mod p n).2.1 x hx c y hy,
     fun p n x hx k => (hW0_mod p n).2.2 x hx k, fun p n x hx => (hW0_d p n x hx).1, fun p n x hx => (hW0_d p n x hx).2.1⟩
  let dW : MO181518.GCCpxData m :=
    ⟨W.1, W.2.1, W.2.2, fun p n => (hWV p n).1, fun p n x hx c y hy => ((hWV p n).2 x hx).1 c y hy,
     fun p n x hx k => ((hWV p n).2 x hx).2.1 k, fun p n x hx => ((hWV p n).2 x hx).2.2.1, fun p n x hx => ((hWV p n).2 x hx).2.2.2.1⟩
  let dZ : MO181518.GCCpxData m :=
    ⟨Z.1, Z.2.1, Z.2.2, fun p n => (hZV p n).1, fun p n x hx c y hy => ((hZV p n).2 x hx).1 c y hy,
     fun p n x hx k => ((hZV p n).2 x hx).2.1 k, fun p n x hx => ((hZV p n).2 x hx).2.2.1, fun p n x hx => ((hZV p n).2 x hx).2.2.2.1⟩
  let dS : MO181518.GCCpxData m :=
    ⟨S.1, S.2.1, S.2.2, fun p n => (hSV p n).1, fun p n x hx c y hy => ((hSV p n).2 x hx).1 c y hy,
     fun p n x hx k => ((hSV p n).2 x hx).2.1 k, fun p n x hx => ((hSV p n).2 x hx).2.2.1, fun p n x hx => ((hSV p n).2 x hx).2.2.2.1⟩
  let dSh : MO181518.GCCpxData m :=
    ⟨Sh.1, Sh.2.1, Sh.2.2, fun p n => (hSh_mod p n).1, fun p n x hx c y hy => (hSh_mod p n).2.1 x hx c y hy,
     fun p n x hx k => (hSh_mod p n).2.2 x hx k, fun p n x hx => (hSh_d p n x hx).1, fun p n x hx => (hSh_d p n x hx).2.1⟩
  let cW0 := MO181518.mkGCCpx dW0
  let cW := MO181518.mkGCCpx dW
  let cZ := MO181518.mkGCCpx dZ
  let cS := MO181518.mkGCCpx dS
  let cSh := MO181518.mkGCCpx dSh
  have hW0_rows : ∀ p : ℤ, MO181518.IsCechAcyclic ((MO181518.extCpx cW0).obj p) := by
    intro p
    by_cases hp1 : p = 1
    · subst hp1
      have hsub0 : ∀ n, Subsingleton ((cW0.obj (-1 + 1)).comp n) := fun n =>
        ⟨fun x y => Subtype.ext (by
          have hx := (hW0_d 0 n x.1 x.2).2.2 (by omega)
          have hy := (hW0_d 0 n y.1 y.2).2.2 (by omega)
          rw [hx, hy])⟩
      have hsub_c : ∀ n, Subsingleton ((MO181518.cokerGraded (cW0.d (-1))).comp n) := fun n =>
        ⟨fun x y => by
          induction x using Quotient.inductionOn' with | h x0 =>
          induction y using Quotient.inductionOn' with | h y0 =>
          exact congrArg Submodule.Quotient.mk ((hsub0 n).elim x0 y0)⟩
      intro q α _
      refine ⟨0, ?_⟩
      funext I
      have hsubLoc : Subsingleton (MO181518.Loc0 ((MO181518.extCpx cW0).obj 1) I.1) :=
        ⟨fun x y => by
          induction x using Quotient.inductionOn' with | h a0 =>
          induction y using Quotient.inductionOn' with | h c0 =>
          change MO181518.locMk _ I.1 a0.1 a0.2 = MO181518.locMk _ I.1 c0.1 c0.2
          rw [MO181518.locMk_eq_iff]
          exact ⟨max a0.1 c0.1, le_max_left _ _, le_max_right _ _, (hsub_c _).elim _ _⟩⟩
      exact hsubLoc.elim _ _
    · change MO181518.IsCechAcyclic (if p = 1 then MO181518.cokerGraded (cW0.d (-1)) else cW0.obj p)
      rw [if_neg hp1]
      obtain ⟨ι, t, ht_lo, ht_hi, i, r, hi, hr⟩ := hW0_Ret p
      let i_g : MO181518.GradedHom (cW0.obj p) (MO181518.piGraded (Fin ι) fun _ => MO181518.RMod m t) :=
        { toFun := fun n =>
            { toFun := fun x j => ⟨i x.1 j, (MO181518.H_iff_mem_Homog m (n + t) _).mp ((hi n x.1 x.2).2 j)⟩
              map_add' := fun x y => funext fun j => Subtype.ext (congrFun (map_add i x.1 y.1) j)
              map_smul' := fun c x => funext fun j => Subtype.ext (by
                have hsm : i ((MvPolynomial.C c : R) • x.1) = (MvPolynomial.C c : R) • i x.1 := map_smul i _ _
                change i ((MvPolynomial.C c : R) • x.1) j = c • i x.1 j
                rw [hsm, Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul']) }
          comm_mulZ := fun k n x => funext fun j => Subtype.ext (by
            have hsm : i ((MvPolynomial.X k : R) • x.1) = (MvPolynomial.X k : R) • i x.1 := map_smul i _ _
            change i ((MvPolynomial.X k : R) • x.1) j = MvPolynomial.X k * i x.1 j
            rw [hsm, Pi.smul_apply, smul_eq_mul]) }
      let r_g : MO181518.GradedHom (MO181518.piGraded (Fin ι) fun _ => MO181518.RMod m t) (cW0.obj p) :=
        { toFun := fun n =>
            { toFun := fun y => ⟨r (fun j => (y j).1), hr n (fun j => (y j).1) (fun j => (MO181518.H_iff_mem_Homog m (n + t) _).mpr (y j).2)⟩
              map_add' := fun x y => Subtype.ext (map_add r _ _)
              map_smul' := fun c x => Subtype.ext (by
                have hsm : (fun j => (c • x j).1) = (MvPolynomial.C c : R) • (fun j => (x j).1) :=
                  funext fun j => (MvPolynomial.C_mul' (a := c) (p := (x j).1)).symm
                change r (fun j => (c • x j).1) = (MvPolynomial.C c : R) • r (fun j => (x j).1)
                rw [hsm, map_smul]) }
          comm_mulZ := fun k n y => Subtype.ext (by
            have hsm : (fun j => (MvPolynomial.X k : R) * (y j).1) = (MvPolynomial.X k : R) • (fun j => (y j).1) := rfl
            change r (fun j => (MvPolynomial.X k : R) * (y j).1) = (MvPolynomial.X k : R) • r (fun j => (y j).1)
            rw [hsm, map_smul]) }
      exact MO181518.isCechAcyclic_of_retract i_g r_g (fun n x => Subtype.ext (hi n x.1 x.2).1)
        (MO181518.isCechAcyclic_piGraded _ fun _ => MO181518.isCechAcyclic_RMod t ht_lo ht_hi)
  have h1 : MO181518.TotAcyclicAt (MO181518.extCpx cW0) (-1) :=
    MO181518.totAcyclicAt_of_rows_acyclic _ hW0_rows (-1)
  have hW_pos : ∀ p > 0, ∀ n, Subsingleton ((cW.obj p).comp n) := fun p hp n =>
    ⟨fun x y => Subtype.ext (by rw [((hWV p n).2 x.1 x.2).2.2.2.2 hp, ((hWV p n).2 y.1 y.2).2.2.2.2 hp])⟩
  have hZ_pos : ∀ p > 0, ∀ n, Subsingleton ((cZ.obj p).comp n) := fun p hp n =>
    ⟨fun x y => Subtype.ext (by rw [((hZV p n).2 x.1 x.2).2.2.2.2 hp, ((hZV p n).2 y.1 y.2).2.2.2.2 hp])⟩
  have hS_pos : ∀ p > 0, ∀ n, Subsingleton ((cS.obj p).comp n) := fun p hp n =>
    ⟨fun x y => Subtype.ext (by rw [((hSV p n).2 x.1 x.2).2.2.2.2 hp, ((hSV p n).2 y.1 y.2).2.2.2.2 hp])⟩
  have hW0_pos : ∀ p > 0, ∀ n, Subsingleton ((cW0.obj p).comp n) := fun p hp n =>
    ⟨fun x y => Subtype.ext (by rw [(hW0_d p n x.1 x.2).2.2 (by omega), (hW0_d p n y.1 y.2).2.2 (by omega)])⟩
  have hSh_pos2 : ∀ p > 1, ∀ n, Subsingleton ((cSh.obj p).comp n) := fun p hp n =>
    ⟨fun x y => Subtype.ext (by rw [(hSh_d p n x.1 x.2).2.2 hp, (hSh_d p n y.1 y.2).2.2 hp])⟩
  have hSh0_pos : ∀ p > 0, ∀ n, Subsingleton (((MO181518.truncLe0 cSh).obj p).comp n) := fun p hp n => by
    change Subsingleton ((if p ≤ 0 then cSh.obj p else MO181518.zeroGraded m).comp n)
    rw [if_neg (by omega)]; change Subsingleton PUnit; exact inferInstance
  -- Step 2: extCpx (shiftCpx cW0 0) -> extCpx (shiftCpx cW a)
  obtain ⟨fW0, hfW0_cpx, hfW0_eq⟩ := hW0_W
  let φW0 : MO181518.CpxHom (MO181518.shiftCpx cW0 0) (MO181518.shiftCpx cW a) :=
    { f := fun p => MO181518.gcHom (dW0.modData p) (dW.modData p) (fW0 p) 0 (a : ℤ)
        (fun n x hx => (hfW0_cpx p n x (MO181518.mem_cast_deg (add_zero n) hx)).1)
      comm := fun p n x => Subtype.ext (hfW0_cpx p n x.1 (MO181518.mem_cast_deg (add_zero n) x.2)).2 }
  have hφW0_qis : MO181518.IsLocalQis (MO181518.extCpxHom φW0 (fun n => hW_pos 2 (by omega) (n + a))) :=
    MO181518.isLocalQis_extCpxHom φW0 (fun p hp n => hW0_pos p hp (n + 0)) (fun p hp n => hW_pos p hp (n + a))
      (fun k p hp => MO181518.isQisTrip_of_EQ dW0 dW 0 (a : ℤ) fW0
        (fun q n x hx => hfW0_cpx q n x (MO181518.mem_cast_deg (add_zero n) hx)) k p
        (fun s n x y h1 h2 hx hy => by
          obtain ⟨s', w, a1, a2⟩ := (hfW0_eq k p hp).1 s n x y h1 h2 (MO181518.mem_cast_deg (add_zero n) hx) hy
          exact ⟨s', w, a1, MO181518.mem_cast_deg (add_zero _).symm a2⟩)
        (fun s n y h1 hy => by
          obtain ⟨s', x, w, a1, a2, a3, a4⟩ := (hfW0_eq k p hp).2 s n y h1 hy
          exact ⟨s', x, w, a1, a2, MO181518.mem_cast_deg (add_zero _).symm a3, a4⟩))
  have h1' : MO181518.TotAcyclicAt (MO181518.extCpx (MO181518.shiftCpx cW0 0)) (-1) :=
    (MO181518.totAcyclicAt_ext_shift0_iff cW0 (-1)).mpr h1
  have h2 : MO181518.TotAcyclicAt (MO181518.extCpx (MO181518.shiftCpx cW a)) (-1) :=
    MO181518.totAcyclicAt_of_localQis_right hφW0_qis h1'
  -- Step 3: extCpx (shiftCpx cW a) -> shiftCpx (extCpx cW) a
  have h3 : MO181518.TotAcyclicAt (MO181518.shiftCpx (MO181518.extCpx cW) a) (-1) :=
    MO181518.totAcyclicAt_of_localQis_right (MO181518.isLocalQis_extShiftHom cW a) h2
  -- Step 4: extCpx cW -> extCpx cZ (shifted by a)
  obtain ⟨fWZ, hfWZ_cpx, hfWZ_eq⟩ := hW_Z
  let φWZ : MO181518.CpxHom (MO181518.shiftCpx cW 0) (MO181518.shiftCpx cZ 0) :=
    { f := fun p => MO181518.gcHom (dW.modData p) (dZ.modData p) (fWZ p) 0 0
        (fun n x hx => MO181518.mem_cast_deg (add_zero n).symm (hfWZ_cpx p n x (MO181518.mem_cast_deg (add_zero n) hx)).1)
      comm := fun p n x => Subtype.ext (hfWZ_cpx p n x.1 (MO181518.mem_cast_deg (add_zero n) x.2)).2 }
  have hφWZ_qis : MO181518.IsLocalQis (MO181518.extCpxHom φWZ (fun n => hZ_pos 2 (by omega) (n + 0))) :=
    MO181518.isLocalQis_extCpxHom φWZ (fun p hp n => hW_pos p hp (n + 0)) (fun p hp n => hZ_pos p hp (n + 0))
      (fun k p hp => MO181518.isQisTrip_of_EQ dW dZ 0 0 fWZ
        (fun q n x hx => let h := hfWZ_cpx q n x (MO181518.mem_cast_deg (add_zero n) hx); ⟨MO181518.mem_cast_deg (add_zero n).symm h.1, h.2⟩) k p
        (fun s n x y h1 h2 hx hy => by
          obtain ⟨s', w, a1, a2⟩ := (hfWZ_eq k p hp).1 s n x y h1 h2 (MO181518.mem_cast_deg (add_zero n) hx) (MO181518.mem_cast_deg (add_zero _) hy)
          exact ⟨s', w, a1, MO181518.mem_cast_deg (add_zero _).symm a2⟩)
        (fun s n y h1 hy => by
          obtain ⟨s', x, w, a1, a2, a3, a4⟩ := (hfWZ_eq k p hp).2 s n y h1 (MO181518.mem_cast_deg (add_zero n) hy)
          exact ⟨s', x, w, a1, a2, MO181518.mem_cast_deg (add_zero _).symm a3, MO181518.mem_cast_deg (add_zero _).symm a4⟩))
  have h3' : MO181518.TotAcyclicAt (MO181518.shiftCpx (MO181518.extCpx (MO181518.shiftCpx cW 0)) a) (-1) :=
    (MO181518.totAcyclicAt_shift_ext_shift0_iff cW a (-1)).mpr h3
  have h4 : MO181518.TotAcyclicAt (MO181518.shiftCpx (MO181518.extCpx (MO181518.shiftCpx cZ 0)) a) (-1) :=
    MO181518.totAcyclicAt_of_localQis_right (MO181518.isLocalQis_shiftCpxHom _ hφWZ_qis a) h3'
  -- Step 5: extCpx cS -> extCpx cZ (shifted by a)
  obtain ⟨fSZ, hfSZ_cpx, hfSZ_eq⟩ := hS_Z
  let φSZ : MO181518.CpxHom (MO181518.shiftCpx cS 0) (MO181518.shiftCpx cZ 0) :=
    { f := fun p => MO181518.gcHom (dS.modData p) (dZ.modData p) (fSZ p) 0 0
        (fun n x hx => MO181518.mem_cast_deg (add_zero n).symm (hfSZ_cpx p n x (MO181518.mem_cast_deg (add_zero n) hx)).1)
      comm := fun p n x => Subtype.ext (hfSZ_cpx p n x.1 (MO181518.mem_cast_deg (add_zero n) x.2)).2 }
  have hφSZ_qis : MO181518.IsLocalQis (MO181518.extCpxHom φSZ (fun n => hZ_pos 2 (by omega) (n + 0))) :=
    MO181518.isLocalQis_extCpxHom φSZ (fun p hp n => hS_pos p hp (n + 0)) (fun p hp n => hZ_pos p hp (n + 0))
      (fun k p hp => MO181518.isQisTrip_of_EQ dS dZ 0 0 fSZ
        (fun q n x hx => let h := hfSZ_cpx q n x (MO181518.mem_cast_deg (add_zero n) hx); ⟨MO181518.mem_cast_deg (add_zero n).symm h.1, h.2⟩) k p
        (fun s n x y h1 h2 hx hy => by
          obtain ⟨s', w, a1, a2⟩ := (hfSZ_eq k p hp).1 s n x y h1 h2 (MO181518.mem_cast_deg (add_zero n) hx) (MO181518.mem_cast_deg (add_zero _) hy)
          exact ⟨s', w, a1, MO181518.mem_cast_deg (add_zero _).symm a2⟩)
        (fun s n y h1 hy => by
          obtain ⟨s', x, w, a1, a2, a3, a4⟩ := (hfSZ_eq k p hp).2 s n y h1 (MO181518.mem_cast_deg (add_zero n) hy)
          exact ⟨s', x, w, a1, a2, MO181518.mem_cast_deg (add_zero _).symm a3, MO181518.mem_cast_deg (add_zero _).symm a4⟩))
  have h5' : MO181518.TotAcyclicAt (MO181518.shiftCpx (MO181518.extCpx (MO181518.shiftCpx cS 0)) a) (-1) :=
    MO181518.totAcyclicAt_of_localQis_left (MO181518.isLocalQis_shiftCpxHom _ hφSZ_qis a) h4
  have h5 : MO181518.TotAcyclicAt (MO181518.shiftCpx (MO181518.extCpx cS) a) (-1) :=
    (MO181518.totAcyclicAt_shift_ext_shift0_iff cS a (-1)).mp h5'
  -- Step 6: extCpx (shiftCpx cS a) -> shiftCpx (extCpx cS) a
  have h6 : MO181518.TotAcyclicAt (MO181518.extCpx (MO181518.shiftCpx cS a)) (-1) :=
    MO181518.totAcyclicAt_of_localQis_left (MO181518.isLocalQis_extShiftHom cS a) h5
  -- Step 7: extCpx (truncLe0 cSh) -> extCpx (shiftCpx cS a)
  obtain ⟨fShS, hfShS_cpx, hfShS_eq⟩ := hSh_S
  let trToSh : ∀ p ≤ 0, MO181518.GradedHom ((MO181518.truncLe0 cSh).obj p) (MO181518.shiftGraded (cSh.obj p) 0) :=
    fun p hp =>
      { toFun := fun n => (MO181518.castComp (cSh.obj p) (add_zero n).symm).comp ((MO181518.eqGradedHom (by simp [MO181518.truncLe0, hp])).toFun n)
        comm_mulZ := fun j n x => by
          change MO181518.castComp (cSh.obj p) _ ((MO181518.eqGradedHom _).toFun (n + 1) _) = _
          rw [(MO181518.eqGradedHom _).comm_mulZ]; erw [MO181518.shiftGraded_mulZ_apply, MO181518.castComp_mulZ]
          rw [MO181518.castComp_trans] }
  let shToTr : ∀ p ≤ 0, MO181518.GradedHom (MO181518.shiftGraded (cSh.obj p) 0) ((MO181518.truncLe0 cSh).obj p) :=
    fun p hp =>
      { toFun := fun n => ((MO181518.eqGradedHom (by simp [MO181518.truncLe0, hp])).toFun n).comp (MO181518.castComp (cSh.obj p) (add_zero n))
        comm_mulZ := fun j n x => by
          change (MO181518.eqGradedHom _).toFun (n + 1) (MO181518.castComp (cSh.obj p) _ _) = _
          erw [MO181518.shiftGraded_mulZ_apply, MO181518.castComp_trans, ← (MO181518.eqGradedHom _).comm_mulZ, MO181518.castComp_mulZ] }
  let φShS : MO181518.CpxHom (MO181518.truncLe0 cSh) (MO181518.shiftCpx cS a) :=
    { f := fun p =>
        if hp : p ≤ 0 then
          (MO181518.gcHom (dSh.modData p) (dS.modData p) (fShS p) 0 (a : ℤ)
            (fun n x hx => (hfShS_cpx p n x (MO181518.mem_cast_deg (add_zero n) hx)).1)).comp (trToSh p hp)
        else MO181518.GradedHom.zero _ _
      comm := fun p n x => by
        by_cases hp1 : p + 1 ≤ 0
        · have hp : p ≤ 0 := by omega
          have hplt : p < 0 := by omega
          simp only [hp, hp1, ↓reduceDIte]
          have hdtr : (MO181518.truncLe0 cSh).d p =
              (MO181518.eqGradedHom (by simp [MO181518.truncLe0, hp1])).comp
                ((cSh.d p).comp (MO181518.eqGradedHom (by simp [MO181518.truncLe0, hp]))) := by
            simp only [MO181518.truncLe0, hplt, ↓reduceDIte]
          rw [hdtr]
          refine Subtype.ext ?_
          let x' := (MO181518.eqGradedHom (by simp [MO181518.truncLe0, hp] : (MO181518.truncLe0 cSh).obj p = cSh.obj p)).toFun n x
          have hv1 := MO181518.castComp_gcMod_val (dSh.modData p) (add_zero n).symm x'
          have hv2 := MO181518.castComp_gcMod_val (dSh.modData (p + 1)) (add_zero n).symm
            ((MO181518.eqGradedHom (by simp [MO181518.truncLe0, hp1] : (MO181518.truncLe0 cSh).obj (p + 1) = cSh.obj (p + 1))).toFun n
              (((MO181518.eqGradedHom (by simp [MO181518.truncLe0, hp1])).comp ((cSh.d p).comp (MO181518.eqGradedHom (by simp [MO181518.truncLe0, hp])))).toFun n x))
          have hcomp : ((MO181518.eqGradedHom (by simp [MO181518.truncLe0, hp1] : (MO181518.truncLe0 cSh).obj (p + 1) = cSh.obj (p + 1))).toFun n
              (((MO181518.eqGradedHom (by simp [MO181518.truncLe0, hp1])).comp ((cSh.d p).comp (MO181518.eqGradedHom (by simp [MO181518.truncLe0, hp])))).toFun n x)) =
              (cSh.d p).toFun n x' := by
            simp only [MO181518.gradedHom_comp_apply, MO181518.eqGradedHom_comp_apply, MO181518.eqGradedHom_rfl,
              MO181518.GradedHom.id, LinearMap.id_apply, x']
          change S.2.2 p (fShS p (MO181518.castComp (MO181518.gcMod (dSh.modData p)) _ _).1) =
            fShS (p + 1) (MO181518.castComp (MO181518.gcMod (dSh.modData (p + 1))) _ _).1
          erw [hv1, hv2, hcomp]
          exact (hfShS_cpx p n x'.1 x'.2).2
        · exact (hS_pos (p + 1) (by omega) (n + a)).elim _ _ }
  have hφShS_qis : MO181518.IsLocalQis (MO181518.extCpxHom φShS (fun n => hS_pos 2 (by omega) (n + a))) := by
    refine MO181518.isLocalQis_extCpxHom φShS hSh0_pos (fun p hp n => hS_pos p hp (n + a)) (fun k p hp => ?_)
    have hq0 := MO181518.isQisTrip_of_EQ dSh dS 0 (a : ℤ) fShS
      (fun q n x hx => hfShS_cpx q n x (MO181518.mem_cast_deg (add_zero n) hx)) k p
      (fun s n x y h1 h2 hx hy => by
        obtain ⟨s', w, a1, a2⟩ := (hfShS_eq k p hp).1 s n x y h1 h2 (MO181518.mem_cast_deg (add_zero n) hx) hy
        exact ⟨s', w, a1, MO181518.mem_cast_deg (add_zero _).symm a2⟩)
      (fun s n y h1 hy => by
        obtain ⟨s', x, w, a1, a2, a3, a4⟩ := (hfShS_eq k p hp).2 s n y h1 hy
        exact ⟨s', x, w, a1, a2, MO181518.mem_cast_deg (add_zero _).symm a3, a4⟩)
    let eSh : ∀ q ≤ 0, MO181518.Loc0 ((MO181518.truncLe0 cSh).obj q) {k} ≃ₗ[ℂ] MO181518.Loc0 (MO181518.shiftGraded (cSh.obj q) 0) {k} :=
      fun q hq =>
        { toFun := MO181518.locMap (trToSh q hq) {k}
          invFun := MO181518.locMap (shToTr q hq) {k}
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun x => by
            induction x using Quotient.inductionOn' with | h a0 =>
            refine congrArg (MO181518.locMk _ {k} a0.1) ?_
            change (MO181518.eqGradedHom _).toFun _ (MO181518.castComp (cSh.obj q) (add_zero _)
              (MO181518.castComp (cSh.obj q) (add_zero _).symm ((MO181518.eqGradedHom _).toFun _ a0.2))) = a0.2
            rw [MO181518.castComp_trans, MO181518.castComp_self, MO181518.eqGradedHom_comp_apply, MO181518.eqGradedHom_rfl]; rfl
          right_inv := fun x => by
            induction x using Quotient.inductionOn' with | h a0 =>
            refine congrArg (MO181518.locMk _ {k} a0.1) ?_
            change MO181518.castComp (cSh.obj q) (add_zero _).symm ((MO181518.eqGradedHom _).toFun _
              ((MO181518.eqGradedHom _).toFun _ (MO181518.castComp (cSh.obj q) (add_zero _) a0.2))) = a0.2
            rw [MO181518.eqGradedHom_comp_apply, MO181518.eqGradedHom_rfl]
            exact (MO181518.castComp_trans (cSh.obj q) (add_zero _) (add_zero _).symm a0.2).trans (MO181518.castComp_self (cSh.obj q) _ a0.2) }
    refine MO181518.isQisTrip_of_equiv
      (eSh p (by omega)) (eSh (p + 1) (by omega)) (eSh (p + 1 + 1) (by omega))
      (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _) (LinearEquiv.refl ℂ _)
      ?_ ?_ (fun _ => rfl) (fun _ => rfl) ?_ hq0
    · intro v; induction v using Quotient.inductionOn' with | h a0 =>
      have hdtr : (MO181518.truncLe0 cSh).d p =
          (MO181518.eqGradedHom (by simp [MO181518.truncLe0, show p + 1 ≤ 0 by omega])).comp
            ((cSh.d p).comp (MO181518.eqGradedHom (by simp [MO181518.truncLe0, show p ≤ 0 by omega]))) := by
        simp only [MO181518.truncLe0, show p < 0 by omega, ↓reduceDIte]
      change MO181518.locMk _ {k} a0.1 ((trToSh (p + 1) (by omega)).toFun _ (((MO181518.truncLe0 cSh).d p).toFun _ a0.2)) =
        MO181518.locMk _ {k} a0.1 (((MO181518.shiftCpx cSh 0).d p).toFun _ ((trToSh p (by omega)).toFun _ a0.2))
      rw [hdtr]
      refine congrArg (MO181518.locMk _ {k} a0.1) (Subtype.ext ?_)
      let a0' := (MO181518.eqGradedHom (by simp [MO181518.truncLe0, show p ≤ 0 by omega] : (MO181518.truncLe0 cSh).obj p = cSh.obj p)).toFun _ a0.2
      change (MO181518.castComp (cSh.obj (p + 1)) (add_zero _).symm ((MO181518.eqGradedHom _).toFun _
        ((MO181518.eqGradedHom _).toFun _ ((cSh.d p).toFun _ a0')))).1 =
        (Sh.2.2 p (MO181518.castComp (cSh.obj p) (add_zero _).symm a0').1)
      rw [MO181518.eqGradedHom_comp_apply, MO181518.eqGradedHom_rfl]
      have h1 := MO181518.castComp_gcMod_val (dSh.modData (p + 1)) (add_zero _).symm ((cSh.d p).toFun _ a0')
      have h2 := MO181518.castComp_gcMod_val (dSh.modData p) (add_zero _).symm a0'
      exact h1.trans (congrArg (Sh.2.2 p) h2.symm)
    · intro v; induction v using Quotient.inductionOn' with | h a0 =>
      have hdtr : (MO181518.truncLe0 cSh).d (p + 1) =
          (MO181518.eqGradedHom (by simp [MO181518.truncLe0, show p + 1 + 1 ≤ 0 by omega])).comp
            ((cSh.d (p + 1)).comp (MO181518.eqGradedHom (by simp [MO181518.truncLe0, show p + 1 ≤ 0 by omega]))) := by
        simp only [MO181518.truncLe0, show p + 1 < 0 by omega, ↓reduceDIte]
      change MO181518.locMk _ {k} a0.1 ((trToSh (p + 1 + 1) (by omega)).toFun _ (((MO181518.truncLe0 cSh).d (p + 1)).toFun _ a0.2)) =
        MO181518.locMk _ {k} a0.1 (((MO181518.shiftCpx cSh 0).d (p + 1)).toFun _ ((trToSh (p + 1) (by omega)).toFun _ a0.2))
      rw [hdtr]
      refine congrArg (MO181518.locMk _ {k} a0.1) (Subtype.ext ?_)
      let a0' := (MO181518.eqGradedHom (by simp [MO181518.truncLe0, show p + 1 ≤ 0 by omega] : (MO181518.truncLe0 cSh).obj (p + 1) = cSh.obj (p + 1))).toFun _ a0.2
      change (MO181518.castComp (cSh.obj (p + 1 + 1)) (add_zero _).symm ((MO181518.eqGradedHom _).toFun _
        ((MO181518.eqGradedHom _).toFun _ ((cSh.d (p + 1)).toFun _ a0')))).1 =
        (Sh.2.2 (p + 1) (MO181518.castComp (cSh.obj (p + 1)) (add_zero _).symm a0').1)
      rw [MO181518.eqGradedHom_comp_apply, MO181518.eqGradedHom_rfl]
      have h1 := MO181518.castComp_gcMod_val (dSh.modData (p + 1 + 1)) (add_zero _).symm ((cSh.d (p + 1)).toFun _ a0')
      have h2 := MO181518.castComp_gcMod_val (dSh.modData (p + 1)) (add_zero _).symm a0'
      exact h1.trans (congrArg (Sh.2.2 (p + 1)) h2.symm)
    · intro v; induction v using Quotient.inductionOn' with | h a0 =>
      simp only [φShS, show p + 1 ≤ 0 by omega, ↓reduceDIte, LinearEquiv.refl_apply]
      rfl
  have h7 : MO181518.TotAcyclicAt (MO181518.extCpx (MO181518.truncLe0 cSh)) (-1) :=
    MO181518.totAcyclicAt_of_localQis_left hφShS_qis h6
  -- Step 8: extCpx (truncLe0 cSh) -> cSh
  have h8 : MO181518.TotAcyclicAt cSh (-1) :=
    MO181518.totAcyclicAt_of_localQis_right
      (MO181518.isLocalQis_extToOrig cSh hSh_pos2 (fun k p hp => MO181518.isExact_loc_of_gc dSh k p (hSh_ex k p hp))) h7
  -- Step 9: ker_d0_eq_bot_of_totAcyclicAt_neg_one
  have hSh_acycPos : ∀ p : ℤ, MO181518.IsCechAcyclicPos (cSh.obj p) := by
    intro p
    obtain ⟨ι, t, ht_lo, _, i, r, hi, hr⟩ := hSh_Ret p
    let i_g : MO181518.GradedHom (cSh.obj p) (MO181518.piGraded (Fin ι) fun _ => MO181518.RMod m t) :=
      { toFun := fun n =>
          { toFun := fun x j => ⟨i x.1 j, (MO181518.H_iff_mem_Homog m (n + t) _).mp ((hi n x.1 x.2).2 j)⟩
            map_add' := fun x y => funext fun j => Subtype.ext (congrFun (map_add i x.1 y.1) j)
            map_smul' := fun c x => funext fun j => Subtype.ext (by
              have hsm : i ((MvPolynomial.C c : R) • x.1) = (MvPolynomial.C c : R) • i x.1 := map_smul i _ _
              change i ((MvPolynomial.C c : R) • x.1) j = c • i x.1 j
              rw [hsm, Pi.smul_apply, smul_eq_mul, MvPolynomial.C_mul']) }
        comm_mulZ := fun k n x => funext fun j => Subtype.ext (by
          have hsm : i ((MvPolynomial.X k : R) • x.1) = (MvPolynomial.X k : R) • i x.1 := map_smul i _ _
          change i ((MvPolynomial.X k : R) • x.1) j = MvPolynomial.X k * i x.1 j
          rw [hsm, Pi.smul_apply, smul_eq_mul]) }
    let r_g : MO181518.GradedHom (MO181518.piGraded (Fin ι) fun _ => MO181518.RMod m t) (cSh.obj p) :=
      { toFun := fun n =>
          { toFun := fun y => ⟨r (fun j => (y j).1), hr n (fun j => (y j).1) (fun j => (MO181518.H_iff_mem_Homog m (n + t) _).mpr (y j).2)⟩
            map_add' := fun x y => Subtype.ext (map_add r _ _)
            map_smul' := fun c x => Subtype.ext (by
              have hsm : (fun j => (c • x j).1) = (MvPolynomial.C c : R) • (fun j => (x j).1) :=
                funext fun j => (MvPolynomial.C_mul' (a := c) (p := (x j).1)).symm
              change r (fun j => (c • x j).1) = (MvPolynomial.C c : R) • r (fun j => (x j).1)
              rw [hsm, map_smul]) }
        comm_mulZ := fun k n y => Subtype.ext (by
          have hsm : (fun j => (MvPolynomial.X k : R) * (y j).1) = (MvPolynomial.X k : R) • (fun j => (y j).1) := rfl
          change r (fun j => (MvPolynomial.X k : R) * (y j).1) = (MvPolynomial.X k : R) • r (fun j => (y j).1)
          rw [hsm, map_smul]) }
    exact MO181518.isCechAcyclicPos_of_retract i_g r_g (fun n x => Subtype.ext (hi n x.1 x.2).1)
      (MO181518.isCechAcyclicPos_piGraded _ fun _ => MO181518.isCechAcyclicPos_RMod t ht_lo)
  have hSh_neg_sub : ∀ p : ℤ, p < 0 → Subsingleton ((cSh.obj p).comp 0) := fun p hp =>
    ⟨fun x y => Subtype.ext (by rw [hSh_neg p hp x.1 x.2, hSh_neg p hp y.1 y.2])⟩
  have hinj := MO181518.ker_d0_eq_bot_of_totAcyclicAt_neg_one cSh hSh_acycPos hSh_neg_sub h8
  intro x hx hdx
  have heq : (⟨x, hx⟩ : (cSh.obj 0).comp 0) = 0 :=
    hinj (Subtype.ext (by change Sh.2.2 0 x = Sh.2.2 0 0; rw [hdx, map_zero]))
  exact congrArg Subtype.val heq
