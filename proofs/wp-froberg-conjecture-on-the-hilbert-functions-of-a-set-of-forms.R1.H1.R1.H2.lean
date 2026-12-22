import OMAReductions.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1_H1_R1

-- Step wp-froberg-conjecture-on-the-hilbert-functions-of-a-set-of-forms.R1.H1.R1.H2
-- Credit: @mjkang-estrella
-- Problem definitions and first reduction by @Dugongue.
-- Anick's ternary construction, with an alternative cut argument
-- and simultaneous specialization by Baire category.

/-!
D. J. Anick, Thin algebras of embedding dimension three, J. Algebra 100
(1986), 235–259, §§3–4, doi:10.1016/0021-8693(86)90076-1.
Theorem 4.5 and the determinant argument of Theorem 3.2.
Indices run in processing order (largest source monomial first).
Rows are the matched targets, columns are the source monomials.
-/
noncomputable section
namespace Anick
open Finset MvPolynomial
variable {I Q : Type} [Fintype I] [LinearOrder I] [LinearOrder Q]

/-- An edge to a later target loses to the greedy choice (4.3a).
An edge to an earlier target forces its owner's quotient to be
at most the current quotient (4.4c). -/
structure Matching (I Q : Type) [LinearOrder I] [LinearOrder Q] where
  allowed : I → I → Prop
  label : I → I → Q
  diag : ∀ i, allowed i i
  greedy : ∀ i j, i < j → allowed j i → label j i < label i i
  earlier : ∀ i j, j < i → allowed j i → label j j ≤ label i i

def counts (q : I → Q) : Q →₀ ℕ := ∑ i, Finsupp.single (q i) 1

theorem Matching.unique (m : Matching I Q) (σ : Equiv.Perm I)
    (ok : ∀ i, m.allowed (σ i) i)
    (same : counts (fun i => m.label (σ i) i) = counts (fun i => m.label i i)) :
    σ = 1 := by
  classical
  let S := univ.filter fun i => σ i ≠ i
  by_contra h
  have hn : S.Nonempty := by
    by_contra he
    apply h
    ext i
    exact by_contra fun hi => he ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let q := fun i => m.label i i
  obtain ⟨k, hk, hmin⟩ := exists_min_image S q hn
  let T := S.filter fun i => q i = q k
  have ht : T.Nonempty := ⟨k, mem_filter.mpr ⟨hk,rfl⟩⟩
  let i := T.min' ht
  obtain ⟨hi, he⟩ := mem_filter.mp (T.min'_mem ht)
  have moved : σ i ≠ i := (mem_filter.mp hi).2
  have later : i < σ i := by
    rcases lt_or_gt_of_ne moved with hlt | hgt
    · have hs : σ i ∈ S := mem_filter.mpr ⟨mem_univ _, fun e => moved (σ.injective e)⟩
      have eq : q (σ i) = q k := le_antisymm
        ((m.earlier i (σ i) hlt (ok i)).trans he.le) (hmin _ hs)
      exact (hlt.not_ge (T.min'_le _ (mem_filter.mpr ⟨hs, eq⟩))).elim
    · exact hgt
  let w := m.label (σ i) i
  have hw : w < q k := (m.greedy i _ later (ok i)).trans_le he.le
  have eq := DFunLike.congr_fun same w
  simp only [counts, Finsupp.finsetSum_apply, Finsupp.single_apply] at eq
  apply (ne_of_gt _ ) eq
  refine sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
  · by_cases hj : σ j = j
    · simp [hj]
    · have hne : m.label j j ≠ w :=
        (hw.trans_le (hmin j (mem_filter.mpr ⟨mem_univ _, hj⟩))).ne'
      simp [hne]
  · have hne : m.label i i ≠ w := (m.greedy i _ later (ok i)).ne'
    simp [hne, w]

open scoped Classical in
def Matching.minor (m : Matching I Q) : Matrix I I (MvPolynomial Q ℂ) :=
  Matrix.of fun j i => if m.allowed j i then X (m.label j i) else 0

theorem Matching.coeff_det (m : Matching I Q) :
    coeff (counts fun i => m.label i i) m.minor.det = 1 := by
  classical
  rw [Matrix.det_apply, coeff_sum, sum_eq_single (1 : Equiv.Perm I)]
  · simp [minor, m.diag, X, ← monomial_sum_one, counts, coeff_monomial]
  · intro σ _ hs
    rw [coeff_smul]
    by_cases ok : ∀ i, m.allowed (σ i) i
    · have hne := mt (m.unique σ ok) hs
      simp only [minor, Matrix.of_apply, if_pos (ok _), X, ← monomial_sum_one,
        coeff_monomial, counts] at *
      rw [if_neg hne, smul_zero]
    · obtain ⟨i, hi⟩ := not_forall.mp ok
      rw [prod_eq_zero (mem_univ i) (by simp [minor, hi]), coeff_zero, smul_zero]
  · simp

theorem Matching.det_ne (m : Matching I Q) : m.minor.det ≠ 0 := by
  intro h
  have e := m.coeff_det
  rw [h, coeff_zero] at e
  exact zero_ne_one e

omit [LinearOrder Q] in
/-- One specialization works for a finite family of possibly different sizes. -/
theorem specialize {J : Type} [Fintype J] (p : J → MvPolynomial Q ℂ)
    (h : ∀ j, p j ≠ 0) : ∃ x : Q → ℂ, ∀ j, eval x (p j) ≠ 0 := by
  classical
  by_contra! he
  apply (prod_ne_zero_iff.mpr (fun i _ => h i) : ∏ i, p i ≠ 0)
  apply MvPolynomial.funext
  intro x
  obtain ⟨j, hj⟩ := he x
  rw [map_prod, map_zero]
  exact prod_eq_zero (mem_univ j) hj

/-- Reduction of a product to a standard monomial basis is triangular.
Weights may be chosen separately for every finite degree. -/
structure Reduction (m : Matching I Q) where
  src : I → ℤ
  tgt : I → ℤ
  wt : Q → ℤ
  a : I → I → Q → ℂ
  leading : ∀ i, src i + wt (m.label i i) = tgt i
  normalized : ∀ i, a i i (m.label i i) = 1
  triangular : ∀ j i q, a j i q ≠ 0 →
    tgt j < src i + wt q ∨ (tgt j = src i + wt q ∧ m.allowed j i ∧ q = m.label j i)

variable {m : Matching I Q}

theorem Reduction.rigid (r : Reduction m) (σ : Equiv.Perm I) (f : I → Q)
    (hf : counts f = counts (fun i => m.label i i))
    (ha : ∀ i, r.a (σ i) i (f i) ≠ 0) :
    σ = 1 ∧ f = fun i => m.label i i := by
  have hw := congrArg (Finsupp.linearCombination ℕ r.wt) hf
  simp only [counts, map_sum, Finsupp.linearCombination_single, one_smul] at hw
  have eq : ∑ i, r.tgt (σ i) = ∑ i, (r.src i + r.wt (f i)) := by
    rw [Equiv.sum_comp σ, sum_add_distrib, hw, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (r.leading i).symm
  have ht := fun i => r.triangular _ _ _ (ha i)
  have he : ∀ i, m.allowed (σ i) i ∧ f i = m.label (σ i) i := by
    intro i
    rcases ht i with h | h
    · exact ((ne_of_lt (sum_lt_sum (fun j _ => (ht j).elim le_of_lt (fun e => e.1.le))
        ⟨i, mem_univ _, h⟩)) eq).elim
    · exact h.2
  have ef : f = fun i => m.label (σ i) i := funext fun i => (he i).2
  rw [ef] at hf
  have es := m.unique σ (fun i => (he i).1) hf
  exact ⟨es, by simpa [es] using ef⟩

variable [Fintype Q]
def Reduction.matrix (r : Reduction m) : Matrix I I (MvPolynomial Q ℂ) :=
  Matrix.of fun j i => ∑ q, C (r.a j i q) * X q

theorem Reduction.coeff_det (r : Reduction m) :
    coeff (counts fun i => m.label i i) r.matrix.det = 1 := by
  classical
  let d := fun i => m.label i i
  have term (σ : Equiv.Perm I) (f : I → Q) :
      coeff (counts d) (∏ i, C (r.a (σ i) i (f i)) * X (f i)) =
        if σ = 1 ∧ f = d then 1 else 0 := by
    rw [prod_mul_distrib, ← map_prod]
    simp only [X, ← monomial_sum_one, C_mul_monomial, mul_one, coeff_monomial]
    change (if counts f = counts d then ∏ i, r.a (σ i) i (f i) else 0) = _
    by_cases h : σ = 1 ∧ f = d
    · rcases h with ⟨rfl,rfl⟩
      simp [d, r.normalized]
    rw [if_neg h]
    split
    next hf =>
      by_contra hn
      exact h (r.rigid σ f hf (fun i => prod_ne_zero_iff.mp hn i (mem_univ _)))
    next => rfl
  rw [Matrix.det_apply, coeff_sum]
  simp only [coeff_smul, matrix, Matrix.of_apply, Fintype.prod_sum, coeff_sum]
  change (∑ σ : Equiv.Perm I, Equiv.Perm.sign σ •
    ∑ f : I → Q, coeff (counts d) (∏ i, C (r.a (σ i) i (f i)) * X (f i))) = 1
  simp only [term]
  simp [ite_and]

theorem Reduction.det_ne (r : Reduction m) : r.matrix.det ≠ 0 := by
  intro h
  have e := r.coeff_det
  rw [h, coeff_zero] at e
  exact zero_ne_one e

end Anick
end
/-!
Anick, Thin algebras of embedding dimension three (1986), Theorem 4.3.
Use actual multiples in the greedy algorithm. A point is represented by
its x and z exponents. Its y exponent is implicit at each fixed degree.
-/
namespace Anick
variable {I : Type} [LinearOrder I]

def Better (x z a c : ℕ) := z < c ∨ (z = c ∧ a < x)
def Fits (e x z a c : ℕ) := x ≤ a ∧ z ≤ c ∧ a + c ≤ x + z + e

structure Grid (I : Type) [LinearOrder I] where
  e : ℕ
  x : I → ℕ
  z : I → ℕ
  X : I → ℕ
  Z : I → ℕ
  T : ℕ → ℕ → Prop
  order : ∀ i j, i < j ↔ Better (x i) (z i) (x j) (z j)
  n : ℕ
  bound : ∀ i, x i + z i ≤ n
  left : ∀ i b, b ≤ x i → ∃ j, x j = b ∧ z j = z i
  lower : ∀ i d, z i ≤ d → x i + d ≤ n → ∃ j, x j = x i ∧ z j = d
  targetBound : ∀ a c, T a c → a + c ≤ n + e
  divisor : ∀ b d a c, T a c → b + d ≤ n → Fits e b d a c → ∃ j, x j = b ∧ z j = d
  down : ∀ a c, T (a+1) c → T a c
  below : ∀ a c, T a c → a + c < n + e → T a (c+1)
  mem : ∀ i, T (X i) (Z i)
  fits : ∀ i, Fits e (x i) (z i) (X i) (Z i)
  inj : ∀ i j, X i = X j → Z i = Z j → i = j
  greedy : ∀ i a c, T a c → Fits e (x i) (z i) a c →
    Better a c (X i) (Z i) → ∃ j < i, X j = a ∧ Z j = c

namespace Grid
variable (g : Grid I)
def A (i : I) := g.X i - g.x i
def C (i : I) := g.Z i - g.z i
def LE (i j : I) := g.C j < g.C i ∨ (g.C j = g.C i ∧ g.A i ≤ g.A j)
def Horizontal (i : I) := ∀ j, g.x j = g.x i + 1 → g.z j = g.z i →
  g.LE j i ∧ (0 < g.A i → g.C j = g.C i ∧ g.A j = g.A i)
def Vertical (i : I) := ∀ j, g.x j = g.x i → g.z j + 1 = g.z i → g.LE j i
def Gone (i : I) := ∀ a c, g.T a c →
  ((a = g.X i + 1 ∧ c = g.Z i) ∨ (a = g.X i ∧ c + 1 = g.Z i)) →
  ∃ j < i, g.X j = a ∧ g.Z j = c

theorem earlier {i j : I} : i < j ↔
    g.z i < g.z j ∨ (g.z i = g.z j ∧ g.x j < g.x i) := g.order i j

theorem same {i j : I} (hx : g.x i = g.x j) (hz : g.z i = g.z j) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · have := g.earlier.mp h; omega
  · exact h
  · have := g.earlier.mp h; omega

theorem facts (i : I) : g.X i = g.x i + g.A i ∧ g.Z i = g.z i + g.C i ∧
    g.A i + g.C i ≤ g.e := by
  have := g.fits i
  unfold Fits at this
  unfold A C
  omega

theorem horizontal (i : I) (hg : ∀ j < i, g.Gone j) : g.Horizontal i := by
  intro j hx hz
  have ji : j < i := g.earlier.mpr (by omega)
  have fi := g.facts i
  have fj := g.facts j
  have lo : g.LE j i := by
    by_contra h
    unfold LE at h
    have ht : g.T (g.X j - 1) (g.Z j) := g.down _ _ (by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ g.X j)]; exact g.mem j)
    obtain ⟨k,ki,kx,kz⟩ := g.greedy i _ _ ht (by unfold Fits; omega)
      (by unfold Better; omega)
    have kj : k < j := by
      have := g.earlier.mp ki
      by_cases hkj : k = j
      · subst k; omega
      have : g.x k ≠ g.x j ∨ g.z k ≠ g.z j := by
        by_contra! hn; exact hkj (g.same hn.1 hn.2)
      exact g.earlier.mpr (by omega)
    obtain ⟨l,lk,lx,lz⟩ := hg k ki _ _ (g.mem j) (by omega)
    exact (lt_trans lk kj).ne (g.inj l j lx lz)
  refine ⟨lo, fun hp => ?_⟩
  unfold LE at lo
  by_contra hn
  have hne : ¬(g.X j = g.X i ∧ g.Z j = g.Z i) := fun h => ji.ne (g.inj j i h.1 h.2)
  obtain ⟨k,kj,kx,kz⟩ := g.greedy j _ _ (g.mem i) (by unfold Fits; omega)
    (by unfold Better; omega)
  exact (lt_trans kj ji).ne (g.inj k i kx kz)

theorem gone (i : I) (hh : g.Horizontal i) (hv : g.Vertical i) : g.Gone i := by
  intro a c ht h
  have fi := g.facts i
  by_cases hfit : Fits g.e (g.x i) (g.z i) a c
  · exact g.greedy i _ _ ht hfit (by unfold Better; omega)
  have hb := g.bound i
  unfold Fits at hfit
  rcases h with ⟨ha,hc⟩|⟨ha,hc⟩
  · -- right is impossible if the chosen quotient has no y
    have := g.targetBound a c ht
    have := g.divisor (g.x i + 1) (g.z i) a c ht (by omega) (by unfold Fits; omega)
    obtain ⟨j,hx,hz⟩ := this
    have ji : j < i := g.earlier.mpr (by omega)
    have := (hh j hx hz).1
    have fj := g.facts j
    unfold LE at this
    by_cases he : g.X j = a ∧ g.Z j = c
    · exact ⟨j,ji,he⟩
    obtain ⟨k,hk,ek⟩ := g.greedy j _ _ ht (by unfold Fits; omega) (by unfold Better; omega)
    exact ⟨k,lt_trans hk ji,ek⟩
  · obtain ⟨j,hx,hz⟩ := g.divisor (g.x i) (g.z i - 1) a c ht (by omega)
      (by unfold Fits; omega)
    have ji : j < i := g.earlier.mpr (by omega)
    have := hv j hx (by omega)
    have fj := g.facts j
    unfold LE at this
    by_cases he : g.X j = a ∧ g.Z j = c
    · exact ⟨j,ji,he⟩
    obtain ⟨k,hk,ek⟩ := g.greedy j _ _ ht (by unfold Fits; omega) (by unfold Better; omega)
    exact ⟨k,lt_trans hk ji,ek⟩

theorem row {i j k : I} (hh : ∀ l < i, g.Horizontal l)
    (ki : k < i) (hz : g.z j = g.z k) (hx : g.x k ≤ g.x j) : g.LE j k := by
  induction d : g.x j - g.x k generalizing k with
  | zero =>
    have h := g.same (i := j) (j := k) (by omega) hz
    subst j; unfold LE; omega
  | succ d ih =>
    obtain ⟨l,lx,lz⟩ := g.left j (g.x k+1) (by omega)
    have lk : l < k := g.earlier.mpr (by omega)
    have hl := ih (lt_trans lk ki) lz.symm (by omega) (by omega)
    have hk := (hh k ki l lx (by omega)).1
    unfold LE at *
    omega

theorem extendRight {i j : I} (hh : ∀ l < i, g.Horizontal l)
    (_ji : j < i) (hp : 0 < g.A j) (b : ℕ) (hb : g.x j ≤ b) (hn : b + g.z j ≤ g.n)
    (before : ∀ l, g.z l = g.z j → g.x j ≤ g.x l → l < i) :
    ∃ l, g.x l = b ∧ g.z l = g.z j ∧ g.A l = g.A j ∧ g.C l = g.C j := by
  induction b, hb using Nat.le_induction with
  | base => exact ⟨j,rfl,rfl,rfl,rfl⟩
  | succ b hb ih =>
    obtain ⟨l,lx,lz,la,lc⟩ := ih (by omega)
    have fl := g.facts l
    obtain ⟨k,kx,kz⟩ := g.divisor (b+1) (g.z j) _ _ (g.mem l) hn (by unfold Fits; omega)
    have h := (hh l (before l lz (by omega)) k (by omega) (by omega)).2 (by omega)
    exact ⟨k,kx,kz,by omega,by omega⟩

theorem vertical (i : I) (hg : ∀ j < i, g.Gone j) (hh : ∀ j < i, g.Horizontal j)
    (hv : ∀ j < i, g.Vertical j) : g.Vertical i := by
  intro j hx hz
  have ji : j < i := g.earlier.mpr (by omega)
  have fj := g.facts j
  have fi := g.facts i
  have bi := g.bound i
  by_contra h
  unfold LE at h
  have ht := g.below _ _ (g.mem j) (by omega)
  obtain ⟨k,ki,kx,kz⟩ := g.greedy i _ _ ht (by unfold Fits; omega) (by unfold Better; omega)
  have jk : j < k := by
    rcases lt_trichotomy j k with h|h|h
    · exact h
    · subst k; omega
    obtain ⟨l,lk,lx,lz⟩ := hg k ki _ _ (g.mem j) (by omega)
    exact ((lt_trans lk h).ne (g.inj l j lx lz)).elim
  have fk := g.facts k
  have jk' := g.earlier.mp jk
  have ki' := g.earlier.mp ki
  by_cases he : g.z j = g.z k
  · have := g.row hh ki he (by omega)
    unfold LE at this
    omega
  have bk := g.bound k
  obtain ⟨l,lx,lz,la,lc⟩ := g.extendRight hh ji (by omega) (g.x k) (by omega)
    (by omega) (fun l hl _ => g.earlier.mpr (by omega))
  have := hv k ki l lx (by omega)
  unfold LE at this
  omega

theorem localRules [Fintype I] (i : I) : g.Horizontal i ∧ g.Vertical i ∧ g.Gone i := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hg := fun j hj => (ih j hj).2.2
    have hh := g.horizontal i hg
    have hv := g.vertical i hg (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2.1)
    exact ⟨hh,hv,g.gone i hh hv⟩

variable [Fintype I]

theorem column {j k : I} (hx : g.x j = g.x k) (hz : g.z j ≤ g.z k) : g.LE j k := by
  induction d : g.z k - g.z j generalizing k with
  | zero =>
    have h := g.same hx (by omega)
    subst j; unfold LE; omega
  | succ d ih =>
    have bk := g.bound k
    obtain ⟨l,lx,lz⟩ := g.lower j (g.z k-1) (by omega) (by omega)
    have hl := ih lx.symm (by omega) (by omega)
    have hk := (g.localRules k).2.1 l (by omega) (by omega)
    unfold LE at *
    omega

/-- Theorem 4.4(c), including the incomparable case. -/
theorem earlierLabel {j i : I} (ji : j < i) (h : Fits g.e (g.x i) (g.z i) (g.X j) (g.Z j)) :
    g.LE j i := by
  have he := g.earlier.mp ji
  have bi := g.bound i
  have fj := g.facts j
  unfold Fits at h
  by_cases heq : g.z j = g.z i
  · have hrow := (g.localRules i).1
    obtain ⟨l,lx,lz⟩ := g.left j (g.x i + 1) (by omega)
    have hl := g.row (i := i) (fun k _ => (g.localRules k).1)
      (k := l) (g.earlier.mpr (by omega)) lz.symm (by omega)
    have hi := (hrow l lx (by omega)).1
    unfold LE at *
    omega
  by_cases hx : g.x i ≤ g.x j
  · obtain ⟨l,lx,lz⟩ := g.left j (g.x i) hx
    have hl := g.row (i := i) (fun k _ => (g.localRules k).1)
      (k := l) (g.earlier.mpr (by omega)) lz.symm (by omega)
    have hi := g.column lx (by omega : g.z l ≤ g.z i)
    unfold LE at *
    omega
  obtain ⟨l,lx,lz,la,lc⟩ := g.extendRight (fun k _ => (g.localRules k).1)
    ji (by omega) (g.x i) (by omega) (by omega) (fun k hk _ => g.earlier.mpr (by omega))
  have hi := g.column lx (by omega : g.z l ≤ g.z i)
  unfold LE at *
  omega

omit [Fintype I] in
theorem laterLabel {i j : I} (ij : i < j) (h : Fits g.e (g.x i) (g.z i) (g.X j) (g.Z j)) :
    Better (g.X i) (g.Z i) (g.X j) (g.Z j) := by
  by_contra he
  have hn : ¬(g.X i = g.X j ∧ g.Z i = g.Z j) := fun e => ij.ne (g.inj _ _ e.1 e.2)
  obtain ⟨k,ki,kx,kz⟩ := g.greedy i _ _ (g.mem j) h (by unfold Better at *; omega)
  exact (lt_trans ki ij).ne (g.inj k j kx kz)

end Grid
end Anick
namespace Anick.Grid
variable {I : Type} [LinearOrder I] (g : Grid I)

abbrev Labels (e : ℕ) := Fin (e+1) ×ₗ Fin (e+1)

def quotient (j i : I) : Labels g.e :=
  toLex (⟨g.e - (g.Z j - g.z i), by omega⟩, ⟨min (g.X j - g.x i) g.e, by omega⟩)

def matching [Fintype I] : Matching I (Labels g.e) where
  allowed j i := Fits g.e (g.x i) (g.z i) (g.X j) (g.Z j)
  label := g.quotient
  diag := g.fits
  greedy := by
    intro i j ij h
    have hl := g.laterLabel ij h
    have hi := g.fits i
    unfold Fits Better at *
    simp only [quotient, Prod.Lex.toLex_lt_toLex, Fin.lt_def, Fin.ext_iff]
    omega
  earlier := by
    intro i j ji h
    have hl := g.earlierLabel ji h
    have hi := g.facts i
    have hj := g.facts j
    unfold LE at hl
    simp only [quotient, Prod.Lex.toLex_le_toLex, Fin.lt_def, Fin.le_def, Fin.ext_iff]
    omega

theorem minor_ne [Fintype I] : g.matching.minor.det ≠ 0 := g.matching.det_ne

end Anick.Grid
namespace Anick
open Finset
variable {I : Type} [LinearOrder I]
abbrev Point := ℕ × ℕ
def priority (p : Point) : ℕᵒᵈ ×ₗ ℕ := toLex (OrderDual.toDual p.2, p.1)

theorem priority_lt (p q : Point) :
    priority p < priority q ↔ Better q.1 q.2 p.1 p.2 := by
  rw [priority, priority, Prod.Lex.toLex_lt_toLex]
  change (q.2 < p.2 ∨ p.2 = q.2 ∧ p.1 < q.1) ↔ _
  unfold Better; omega

/-- A reserved target for each source can never be taken earlier. -/
theorem greedyExists (T : Finset Point) (can : I → Point → Prop)
    (reserve : I → Point) (ht : ∀ i, reserve i ∈ T) (hc : ∀ i, can i (reserve i))
    (safe : ∀ j i, j < i → ¬ can j (reserve i))
    (s : Finset I) :
    ∃ f : I → Point, (∀ i ∈ s, f i ∈ T ∧ can i (f i)) ∧ Set.InjOn f s ∧
      ∀ i ∈ s, ∀ p ∈ T, can i p → priority (f i) < priority p →
        ∃ j ∈ s, j < i ∧ f j = p := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨reserve,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨f,hf,hinj,hg⟩ := ih
    let U := T.filter fun p => can i p ∧ ∀ j ∈ s, f j ≠ p
    have hu : reserve i ∈ U := by
      refine mem_filter.mpr ⟨ht i,hc i,fun j hj eq => safe j i (hi j hj) ?_⟩
      rw [← eq]
      exact (hf j hj).2
    obtain ⟨p,hp,hmax⟩ := exists_max_image U priority ⟨_,hu⟩
    obtain ⟨pt,pc,unused⟩ := mem_filter.mp hp
    let F := Function.update f i p
    have Fi : F i = p := Function.update_self _ _ _
    have Fs : ∀ j ∈ s, F j = f j :=
      fun j hj => Function.update_of_ne (hi j hj).ne _ _
    refine ⟨F,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|h
      · rw [Fi]; exact ⟨pt,pc⟩
      · rw [Fs j h]; exact hf j h
    · intro j hj k hk he
      rcases mem_insert.mp hj with rfl|hj1 <;> rcases mem_insert.mp hk with rfl|hk1
      · rfl
      · rw [Fi,Fs k hk1] at he
        exact (unused k hk1 he.symm).elim
      · rw [Fs j hj1,Fi] at he
        exact (unused j hj1 he).elim
      · rw [Fs j hj1,Fs k hk1] at he
        exact hinj hj1 hk1 he
    · intro j hj q hq hcan hlt
      rcases mem_insert.mp hj with rfl|hj
      · rw [Fi] at hlt
        by_contra! h
        exact hlt.not_ge (hmax q (mem_filter.mpr ⟨hq,hcan,fun k hk => by
          rw [← Fs k hk]
          exact h k (mem_insert_of_mem hk) (hi k hk)⟩))
      · rw [Fs j hj] at hlt
        obtain ⟨k,hk,kj,eq⟩ := hg j hj q hq hcan hlt
        exact ⟨k,mem_insert_of_mem hk,kj,(Fs k hk).trans eq⟩

/-- Two step-shaped slices, closed under taking divisors from the upper
slice to the lower, with the z^e embedding available. -/
structure Slices (I : Type) [LinearOrder I] where
  n : ℕ
  e : ℕ
  x : I → ℕ
  z : I → ℕ
  T : Finset Point
  order : ∀ i j, i < j ↔ Better (x i) (z i) (x j) (z j)
  bound : ∀ i, x i + z i ≤ n
  targetBound : ∀ a c, (a,c) ∈ T → a + c ≤ n + e
  left : ∀ i b, b ≤ x i → ∃ j, x j = b ∧ z j = z i
  lower : ∀ i d, z i ≤ d → x i + d ≤ n → ∃ j, x j = x i ∧ z j = d
  divisor : ∀ b d a c, (a,c) ∈ T → b + d ≤ n → Fits e b d a c → ∃ j, x j = b ∧ z j = d
  down : ∀ a c, (a+1,c) ∈ T → (a,c) ∈ T
  below : ∀ a c, (a,c) ∈ T → a + c < n + e → (a,c+1) ∈ T
  embed : ∀ i, (x i,z i + e) ∈ T

theorem Slices.construct [Fintype I] (s : Slices I) :
    ∃ g : Grid I, g.n = s.n ∧ g.e = s.e ∧ g.x = s.x ∧ g.z = s.z ∧
      g.T = (fun a c => (a,c) ∈ s.T) ∧ g.matching.minor.det ≠ 0 := by
  obtain ⟨f,hf,hi,hg⟩ := greedyExists s.T
    (fun i p => Fits s.e (s.x i) (s.z i) p.1 p.2)
    (fun i => (s.x i,s.z i + s.e)) s.embed
    (by intro i; simp [Fits, Nat.add_assoc])
    (by
      intro j i h
      have := (s.order j i).mp h
      simp only [Fits]
      unfold Better at this
      omega) univ
  let g : Grid I := {
    n := s.n, e := s.e, x := s.x, z := s.z, X := fun i => (f i).1, Z := fun i => (f i).2
    T := fun a c => (a,c) ∈ s.T
    order := s.order, bound := s.bound, targetBound := s.targetBound
    left := s.left, lower := s.lower, divisor := s.divisor, down := s.down, below := s.below
    mem := fun i => (hf i (mem_univ _)).1
    fits := fun i => (hf i (mem_univ _)).2
    inj := fun i j hx hz => hi (mem_univ i) (mem_univ j) (Prod.ext hx hz)
    greedy := by
      intro i a c ht hcan hb
      obtain ⟨j,_,hj,he⟩ := hg i (mem_univ _) (a,c) ht hcan ((priority_lt _ _).mpr hb)
      exact ⟨j,hj,by rw [he]; simp⟩
  }
  exact ⟨g,rfl,rfl,rfl,rfl,rfl,g.minor_ne⟩
end Anick
namespace Anick
/-- A slice M n x z records x^x y^(n-x-z) z^z. Shortness says a
minimal excluded monomial is greater than every survivor of its degree. -/
structure Short where
  M : ℕ → ℕ → ℕ → Prop
  bound : ∀ {n x z}, M n x z → x + z ≤ n
  divisor : ∀ {n x z b d m}, M n x z → m ≤ n → b+d ≤ m →
    Fits (n-m) b d x z → M m b d
  short : ∀ {n x z}, x+z ≤ n → ¬ M n x z →
    ∃ m b d, m ≤ n ∧ b+d ≤ m ∧ Fits (n-m) b d x z ∧ ¬ M m b d ∧
      ∀ a c, M m a c → Better b d a c

/-- Anick 4.2. A minimal forbidden divisor of uz^e would contain
positive z-degree and at most n non-z factors. A surviving target
above the z^e band provides a strictly larger divisor of the same degree. -/
theorem Short.dichotomy (s : Short) (n e : ℕ) :
    (∀ x z, s.M n x z → s.M (n+e) x (z+e)) ∨
    (∀ a c, s.M (n+e) a c → e ≤ c) := by
  by_cases h : ∀ a c, s.M (n+e) a c → e ≤ c
  · exact Or.inr h
  push Not at h
  obtain ⟨a,c,ht,hc⟩ := h
  have ba := s.bound ht
  left
  intro x z hu
  have bx := s.bound hu
  by_contra he
  obtain ⟨m,b,d,hm,hb,hf,hbad,hs⟩ := s.short (by omega : x + (z+e) ≤ n+e) he
  unfold Fits at hf
  have hd : z < d := by
    by_contra! h
    exact hbad (s.divisor hu (by omega) hb (by unfold Fits; omega))
  let t := m - (n+e-c)
  let r := m - t - (n+e-a-c)
  have hw : s.M m r t := s.divisor ht hm (by unfold r t; omega)
    (by unfold Fits r t; omega)
  have := hs _ _ hw
  unfold Better r t at this
  omega

theorem Short.preimage (s : Short) {n e a c : ℕ} (ht : s.M (n+e) a c) (hc : e ≤ c) :
    s.M n a (c-e) := by
  have := s.bound ht
  exact s.divisor ht (by omega) (by omega) (by unfold Fits; omega)

variable {I : Type} [LinearOrder I]
/-- In the surjective branch index by the selected sources v/z^e in
descending order. Every diagonal quotient is z^e. -/
def band (e : ℕ) (x z : I → ℕ)
    (ord : ∀ i j, i < j → Better (x i) (z i) (x j) (z j)) :
    Matching I (Grid.Labels e) where
  allowed j i := Fits e (x i) (z i) (x j) (z j+e)
  label j i := toLex (⟨e - (z j+e-z i),by omega⟩, ⟨min (x j-x i) e,by omega⟩)
  diag := by intro i; unfold Fits; omega
  greedy := by
    intro i j ij h
    have := ord i j ij
    unfold Better at this
    unfold Fits at h
    omega
  earlier := by
    intro i j _ _
    simp only [Prod.Lex.toLex_le_toLex, Fin.lt_def, Fin.le_def, Fin.ext_iff]
    omega

end Anick

namespace Anick
namespace Short
variable (s : Short)

theorem leftStep {n a c : ℕ} (h : s.M n (a+1) c) : s.M n a c := by
  have := s.bound h
  by_contra hn
  obtain ⟨m,b,d,hm,hb,hf,hbad,hs⟩ := s.short (by omega : a+c ≤ n) hn
  unfold Fits at hf
  by_cases ht : b+d = m
  · exact hbad (s.divisor h hm hb (by unfold Fits; omega))
  have hw : s.M m (b+1) d := s.divisor h hm (by omega) (by unfold Fits; omega)
  have hh := hs _ _ hw
  unfold Better at hh
  omega

theorem downStep {n a c : ℕ} (h : s.M n a c) (hbound : a+c < n) : s.M n a (c+1) := by
  by_contra hn
  obtain ⟨m,b,d,hm,hb,hf,hbad,hs⟩ := s.short (by omega : a+(c+1) ≤ n) hn
  unfold Fits at hf
  by_cases ht : d = 0
  · exact hbad (s.divisor h hm hb (by unfold Fits; omega))
  have hw : s.M m b (d-1) := s.divisor h hm (by omega) (by unfold Fits; omega)
  have hh := hs _ _ hw
  unfold Better at hh
  omega

theorem left {n a c : ℕ} (h : s.M n a c) (b : ℕ) (hb : b ≤ a) : s.M n b c := by
  induction a, hb using Nat.le_induction with
  | base => exact h
  | succ a _ ih => exact ih (s.leftStep h)

theorem lower {n a c : ℕ} (h : s.M n a c) (d : ℕ) (hd : c ≤ d) (hn : a+d ≤ n) :
    s.M n a d := by
  induction d, hd using Nat.le_induction with
  | base => exact h
  | succ d _ ih => exact s.downStep (ih (by omega)) (by omega)

open Finset
open scoped Classical in
noncomputable def slice (m : ℕ) : Finset Point :=
  ((range (m+1)) ×ˢ (range (m+1))).filter fun p => s.M m p.1 p.2

@[simp] theorem mem_slice (n a c : ℕ) : (a,c) ∈ s.slice n ↔ s.M n a c := by
  classical
  simp only [slice,mem_filter,mem_product,mem_range]
  exact ⟨fun h => h.2, fun h => ⟨by have := s.bound h; omega,h⟩⟩

variable {I : Type} [LinearOrder I]
noncomputable def slices (n e : ℕ) (x z : I → ℕ)
    (ord : ∀ i j, i < j ↔ Better (x i) (z i) (x j) (z j))
    (enum : ∀ a c, s.M n a c ↔ ∃ i, x i = a ∧ z i = c)
    (emb : ∀ a c, s.M n a c → s.M (n+e) a (c+e)) : Slices I where
  n := n
  e := e
  x := x
  z := z
  T := s.slice (n+e)
  order := ord
  bound := fun i => s.bound ((enum _ _).mpr ⟨i,rfl,rfl⟩)
  targetBound := fun a c h => s.bound ((s.mem_slice _ _ _).mp h)
  left := fun i b h => (enum _ _).mp (s.left ((enum _ _).mpr ⟨i,rfl,rfl⟩) b h)
  lower := fun i d h hn => (enum _ _).mp (s.lower ((enum _ _).mpr ⟨i,rfl,rfl⟩) d h hn)
  divisor := fun b d a c ht hb hf => (enum _ _).mp
    (s.divisor ((s.mem_slice _ _ _).mp ht) (by omega) hb (by simpa using hf))
  down := fun a c h => (s.mem_slice _ _ _).mpr (s.leftStep ((s.mem_slice _ _ _).mp h))
  below := fun a c h hb => (s.mem_slice _ _ _).mpr (s.downStep ((s.mem_slice _ _ _).mp h) hb)
  embed := fun i => (s.mem_slice _ _ _).mpr (emb _ _ ((enum _ _).mpr ⟨i,rfl,rfl⟩))

end Short
end Anick
namespace Anick
open MvPolynomial
variable {Q : Type} [Fintype Q]

theorem analyticEval (p : MvPolynomial Q ℂ) :
    AnalyticOnNhd ℂ (fun x => eval x p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using (analyticOnNhd_const (𝕜 := ℂ) (E := Q → ℂ)
      (s := Set.univ) (v := a))
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p q hp =>
    simp only [map_mul, eval_X]
    exact hp.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Q => ℂ) q).analyticOnNhd _)

/-- Avoid all bad degree loci at once, without a regularity bound. -/
theorem specializeCountable {J : Type} [Countable J] (p : J → MvPolynomial Q ℂ)
    (h : ∀ j, p j ≠ 0) : ∃ x : Q → ℂ, ∀ j, eval x (p j) ≠ 0 := by
  classical
  let U := fun j => {x : Q → ℂ | eval x (p j) ≠ 0}
  have ho : ∀ j, IsOpen (U j) :=
    fun j => isOpen_ne_fun (continuous_eval (p j)) continuous_const
  have hd : ∀ j, Dense (U j) := by
    intro j
    rw [dense_iff_inter_open]
    rintro V hV ⟨y,hy⟩
    by_contra hn
    have eq : (fun x => eval x (p j)) = fun _ => (0 : ℂ) := by
      apply (analyticEval (p j)).eq_of_eventuallyEq analyticOnNhd_const (z₀ := y)
      filter_upwards [hV.mem_nhds hy] with x hx
      exact by_contra fun hne => hn ⟨x,hx,hne⟩
    apply h j
    exact MvPolynomial.funext fun x => by rw [map_zero]; exact congrFun eq x
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨x,Set.mem_iInter.mp hx⟩
end Anick
namespace Anick
open MvPolynomial Matrix
variable {Q : Type} [LinearOrder Q] [Fintype Q]
variable {U V : Type} [Fintype U] [Fintype V]

/-- Certificate for a rectangular multiplication matrix in standard bases.
The selected square submatrix may be smaller on either side. -/
structure Certificate (B : Matrix V U (MvPolynomial Q ℂ)) where
  I : Type
  [fin : Fintype I]
  [ord : LinearOrder I]
  rows : I → V
  cols : I → U
  size : Fintype.card I = min (Fintype.card V) (Fintype.card U)
  matching : Matching I Q
  reduction : Reduction matching
  sub : B.submatrix rows cols = reduction.matrix

theorem simultaneous {J : Type} [Countable J] {U V : J → Type}
    [∀ j, Fintype (U j)] [∀ j, Fintype (V j)]
    (B : ∀ j, Matrix (V j) (U j) (MvPolynomial Q ℂ))
    (cert : ∀ j, Certificate (B j)) :
    ∃ x : Q → ℂ, ∀ j, ((B j).map (eval x)).rank =
      min (Fintype.card (V j)) (Fintype.card (U j)) := by
  let : ∀ j, Fintype (cert j).I := fun j => (cert j).fin
  let : ∀ j, LinearOrder (cert j).I := fun j => (cert j).ord
  obtain ⟨x,hx⟩ := specializeCountable (fun j => (cert j).reduction.matrix.det)
    (fun j => (cert j).reduction.det_ne)
  refine ⟨x, fun j => le_antisymm (le_min (rank_le_card_height _) (rank_le_card_width _)) ?_⟩
  have h := hx j
  rw [← (cert j).sub, RingHom.map_det, RingHom.mapMatrix_apply] at h
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  rw [← (cert j).size, ← Matrix.rank_of_isUnit _ hu]
  exact Matrix.rank_submatrix_le ((B j).map (eval x)) (cert j).rows (cert j).cols

end Anick
namespace Anick.Grid
variable {I : Type} [LinearOrder I] [Fintype I] (g : Grid I)

/-- Definition 4.8 in (x,z) coordinates. -/
def Round : Prop := ∀ a c, g.T (a+1) (c+2) → g.T a c → g.T (a+1) (c+1)

omit [Fintype I] in
theorem descend (a c b d : ℕ) (h : g.T a c) (hx : b ≤ a) (hz : c ≤ d)
    (hn : b+d ≤ g.n+g.e) : g.T b d := by
  have hb : g.T b c := by
    induction a, hx using Nat.le_induction with
    | base => exact h
    | succ a _ ih => exact ih (g.down _ _ h)
  induction d, hz using Nat.le_induction with
  | base => exact hb
  | succ d _ ih => exact g.below _ _ (ih (by omega)) (by omega)

omit [Fintype I] in
theorem cornerOfRound (hr : g.Round) {a c b d : ℕ} (h : g.T b d) (ha : g.T a c)
    (hx : a < b) (hz : c < d) : g.T (a+1) (c+1) := by
  induction d, hz using Nat.le_induction generalizing b with
  | base =>
    have := g.targetBound _ _ h
    exact g.descend _ _ _ _ h hx le_rfl (by omega)
  | succ d hd ih =>
    have := g.targetBound _ _ h
    have h' : g.T (a+1) ((d-1)+2) :=
      g.descend _ _ _ _ h hx (by omega) (by omega)
    have h'' := hr a (d-1) h' (g.descend _ _ _ _ ha le_rfl (by omega) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at h''
    exact ih h'' (by omega)

/-- Anick 4.10. Induction on the source replacing x by z. -/
theorem diagonal (hr : g.Round) (i : I) : ∀ k, g.x i = g.x k + 1 → g.z k = g.z i + 1 →
    Better (g.X i) (g.Z i) (g.X k) (g.Z k) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro k hx hz
    have ik : i < k := g.earlier.mpr (by omega)
    have fi := g.facts i
    have fk := g.facts k
    by_contra hn
    have xk : g.X k = g.x k := by
      by_contra he
      exact hn (g.laterLabel ik (by unfold Fits; omega))
    unfold Better at hn
    have gap : g.Z k < g.Z i := by omega
    obtain ⟨j,jx,jz⟩ := g.left i (g.x k) (by omega)
    have jk : j < k := g.earlier.mpr (by omega)
    have fj := g.facts j
    have y := g.laterLabel jk (by unfold Fits; omega)
    have v := (g.localRules k).2.1 j (by omega) (by omega)
    have b := (g.localRules j).1 i (by omega) (by omega)
    unfold Better at y
    unfold LE at v
    have xj : g.X j = g.x k := by
      by_contra he
      have := b.2 (by omega)
      omega
    have zj : g.Z j + 1 = g.Z k := by omega
    have ht := g.targetBound _ _ (g.mem i)
    have corner : g.T (g.x k + 1) (g.Z j + 1) :=
      g.cornerOfRound hr (g.mem i) (by rw [← xj]; exact g.mem j) (by omega) (by omega)
    obtain ⟨p,pi,px,pz⟩ := g.greedy i _ _ corner (by unfold Fits; omega)
      (by unfold Better; omega)
    have fp := g.facts p
    have ep := g.earlier.mp pi
    have bi := g.bound i
    obtain ⟨l,lx,lz⟩ := g.divisor (g.x i) (g.z i - 1) _ _ corner (by omega)
      (by unfold Fits; omega)
    have li : l < i := g.earlier.mpr (by omega)
    have ll := ih l li j (by omega) (by omega)
    have vl := (g.localRules i).2.1 l lx (by omega)
    have fl := g.facts l
    unfold LE at vl
    unfold Better at ll
    omega

end Anick.Grid

namespace Anick.Grid
variable {I : Type} [LinearOrder I] [Fintype I] (g : Grid I)
def Free (a c : ℕ) := g.T a c ∧ ∀ i, ¬ (g.X i = a ∧ g.Z i = c)

omit [Fintype I] in
theorem beatsFree {a c : ℕ} (h : g.Free a c) (i : I)
    (hf : Fits g.e (g.x i) (g.z i) a c) : Better (g.X i) (g.Z i) a c := by
  by_contra hn
  have he := h.2 i
  obtain ⟨j,_,hj⟩ := g.greedy i _ _ h.1 hf (by unfold Better at *; omega)
  exact h.2 j hj

theorem upset (i : I) : ∀ a c, g.T a c → g.X i ≤ a → c ≤ g.Z i →
        ∃ k ≤ i, g.X k = a ∧ g.Z k = c := by
      intro a c ht ha hc
      induction d : (a - g.X i) + (g.Z i - c) generalizing a c with
      | zero => exact ⟨i,le_rfl,by omega⟩
      | succ d ih =>
        by_cases he : a = g.X i
        · obtain ⟨k,ki,kx,kz⟩ := ih a (c+1)
            (g.descend _ _ _ _ ht le_rfl (by omega) (by have := g.targetBound _ _ (g.mem i); omega))
            ha (by omega) (by omega)
          obtain ⟨l,lk,hl⟩ := (g.localRules k).2.2 a c ht (by omega)
          exact ⟨l,lk.le.trans ki,hl⟩
        · obtain ⟨k,ki,kx,kz⟩ := ih (a-1) c (g.down _ _ (by
            rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]; exact ht)) (by omega) hc (by omega)
          obtain ⟨l,lk,hl⟩ := (g.localRules k).2.2 a c ht (by omega)
          exact ⟨l,lk.le.trans ki,hl⟩

theorem verticalBetter (i j : I) (hx : g.x j = g.x i) (hz : g.z j = g.z i + 1) :
    Better (g.X i) (g.Z i) (g.X j) (g.Z j) := by
  have ij : i < j := g.earlier.mpr (by omega)
  have fi := g.facts i
  have fj := g.facts j
  by_cases h : g.X j + g.Z j ≤ g.x i + g.z i + g.e
  · exact g.laterLabel ij (by unfold Fits; omega)
  by_contra hn
  unfold Better at hn
  -- If the later quotient has no y, it could still end higher.
  have hstep : g.X j < g.X i ∨ g.Z i < g.Z j := by
    by_contra! bad
    obtain ⟨k,ki,kx,kz⟩ := g.upset i _ _ (g.mem j) bad.1 bad.2
    exact ij.not_ge ((g.inj k j kx kz) ▸ ki)
  omega

theorem rowConst {j i : I} (hz : g.z i = g.z j) (hx : g.x j = 0) (hp : 0 < g.A j) :
    g.A i = g.A j ∧ g.C i = g.C j := by
  induction hd : g.x i generalizing i with
  | zero =>
    have := g.same (i := i) (j := j) (by omega) hz
    subst i; exact ⟨rfl,rfl⟩
  | succ d ih =>
    obtain ⟨k,kx,kz⟩ := g.left i d (by omega)
    have he := ih (kz.trans hz) kx
    have := ((g.localRules k).1 i (by omega) kz.symm).2 (by omega)
    omega

theorem dropRow (hr : g.Round) (i : I) (d : ℕ) (hd : g.z i ≤ d) (hn : d ≤ g.n) :
    ∃ j, g.z j = d ∧ (g.Z i < g.Z j ∨ (g.Z i = g.Z j ∧ g.X j ≤ g.X i)) := by
  induction d, hd using Nat.le_induction with
  | base => exact ⟨i,rfl,by omega⟩
  | succ d hd ih =>
    obtain ⟨j,jz,hj⟩ := ih (by omega)
    have bj := g.bound j
    obtain ⟨l,lx,lz⟩ := g.left j (g.x j-1) (by omega)
    obtain ⟨k,kx,kz⟩ := g.lower l (d+1) (by omega) (by omega)
    have hh : Better (g.X j) (g.Z j) (g.X k) (g.Z k) := by
      by_cases h : g.x j = 0
      · exact g.verticalBetter j k (by omega) (by omega)
      exact g.diagonal hr j k (by omega) (by omega)
    unfold Better at hh
    exact ⟨k,kz,by omega⟩

theorem freeBound {a c : ℕ} (h : g.Free a c) (i : I) (hx : g.x i = 0)
    (hz : g.z i = min c g.n) :
    g.Z i < c ∨ (g.Z i = c ∧ a < g.X i) := by
  by_contra hn
  have ht := g.targetBound _ _ h.1
  have fi := g.facts i
  have hw := g.descend _ _ 0 c h.1 (by omega) le_rfl (by omega)
  have hf : g.Free 0 c := by
    refine ⟨hw,fun j he => ?_⟩
    obtain ⟨k,_,hk⟩ := g.upset j _ _ h.1 (by omega) (by omega)
    exact h.2 k hk
  have := g.beatsFree hf i (by unfold Fits; omega)
  unfold Better at this
  obtain ⟨k,_,hk⟩ := g.upset i _ _ h.1 (by omega) (by omega)
  exact h.2 k hk

/-- A free point cuts the grid. Every source on or above its row
lands strictly ahead of it. Later rows use only their own z-band. -/
theorem cut (hr : g.Round) {a c : ℕ} (h : g.Free a c) (i : I) (hi : g.z i ≤ c) :
    Better (g.X i) (g.Z i) a c := by
  have bi := g.bound i
  obtain ⟨j,jz,hj⟩ := g.dropRow hr i (min c g.n) (by omega) (by omega)
  obtain ⟨k,kx,kz⟩ := g.left j 0 (by omega)
  have hb := g.freeBound h k kx (kz.trans jz)
  have bj := g.bound j
  have fk := g.facts k
  have fj := g.facts j
  unfold Better
  by_cases hc : c ≤ g.n
  · have := g.rowConst kz.symm kx (by omega)
    omega
  have he := g.same (i := k) (j := j) (by omega) kz
  subst k; omega

theorem belowCut {a c : ℕ} (h : g.Free a c) (i : I) (hi : c < g.z i) :
    g.Z i = g.z i ∧ 0 < g.A i := by
  have bi := g.bound i
  have ht := g.targetBound _ _ h.1
  have hw := g.descend _ _ 0 (g.z i) h.1 (by omega) (by omega) (by omega)
  have hf : g.Free 0 (g.z i) := by
    refine ⟨hw,fun j he => ?_⟩
    obtain ⟨k,_,hk⟩ := g.upset j _ _ h.1 (by omega) (by omega)
    exact h.2 k hk
  obtain ⟨k,kx,kz⟩ := g.left i 0 (by omega)
  have hb := g.freeBound hf k kx (by omega)
  have fk := g.facts k
  have fi := g.facts i
  have := g.rowConst kz.symm kx (by omega)
  omega


theorem fullRow {i : I} (hp : 0 < g.A i) (b : ℕ) (hb : g.x i ≤ b) (hn : b + g.z i ≤ g.n) :
    ∃ l, g.x l = b ∧ g.z l = g.z i ∧ g.A l = g.A i ∧ g.C l = g.C i := by
  induction b, hb using Nat.le_induction with
  | base => exact ⟨i,rfl,rfl,rfl,rfl⟩
  | succ b hb ih =>
    obtain ⟨l,lx,lz,la,lc⟩ := ih (by omega)
    have fl := g.facts l
    obtain ⟨k,kx,kz⟩ := g.divisor (b+1) (g.z i) _ _ (g.mem l) hn (by unfold Fits; omega)
    have h := ((g.localRules l).1 k (by omega) (by omega)).2 (by omega)
    exact ⟨k,kx,kz,by omega,by omega⟩

theorem saturation (hr : g.Round) {a c : ℕ} (h : g.Free a c)
    (i j : I) (ix : g.x i = 0) (iz : g.z i = c+1) (ia : g.A i = a+1)
    (jx : g.x j = 0) (jz : g.z j = c) (ja : g.A j = a+1) (jc : g.C j = 0) :
    g.e ≤ a+1 := by
  by_contra! he
  have bi := g.bound i
  obtain ⟨l,lx,lz,la,lc⟩ := g.fullRow (i := j) (by omega) (g.n-c) (by omega) (by omega)
  obtain ⟨k,kx,kz,ka,kc⟩ := g.fullRow (i := i) (by omega) (g.n-c-1) (by omega) (by omega)
  have fl := g.facts l
  have fk := g.facts k
  have hi := g.belowCut h k (by omega)
  have ht := g.below _ _ (g.mem l) (by omega)
  obtain ⟨p,pk,px,pz⟩ := (g.localRules k).2.2 _ _ ht (by omega)
  have ep := g.earlier.mp pk
  have bp := g.bound p
  have hp := g.cut hr h p (by omega)
  unfold Better at hp
  omega

/-- Roundness of the residual slice, the new part of Anick 4.12. -/
theorem roundFree (hr : g.Round) (a c : ℕ)
    (h2 : g.Free (a+1) (c+2)) (h : g.Free a c) : g.Free (a+1) (c+1) := by
  refine ⟨hr _ _ h2.1 h.1, fun i he => ?_⟩
  have hi : c < g.z i := by
    by_contra! hn
    have := g.cut hr h i hn
    unfold Better at this
    omega
  have hb := g.belowCut h i hi
  have fi := g.facts i
  have bi := g.bound i
  have ix : g.x i = 0 := by
    by_contra hn
    obtain ⟨l,lx,lz⟩ := g.left i (g.x i-1) (by omega)
    have hl := g.belowCut h l (by omega)
    have eq := ((g.localRules l).1 i (by omega) (by omega)).2 hl.2
    have fl := g.facts l
    obtain ⟨k,_,hk⟩ := g.upset l _ _ h.1 (by omega) (by omega)
    exact h.2 k hk
  have ht := g.targetBound _ _ h2.1
  obtain ⟨j,jx,jz⟩ := g.divisor 0 c _ _ h.1 (by omega) (by unfold Fits; omega)
  have hj := g.freeBound h j jx (by omega)
  have fj := g.facts j
  have vl := (g.localRules i).2.1 j (by omega) (by omega)
  unfold LE at vl
  have sat := g.saturation hr h i j ix (by omega) (by omega) jx jz (by omega) (by omega)
  obtain ⟨l,lx,lz⟩ := g.lower i (c+2) (by omega) (by omega)
  have fl := g.facts l
  have v := (g.localRules l).2.1 i (by omega) (by omega)
  unfold LE at v
  exact h2.2 l (by omega)
end Anick.Grid
namespace Anick.Grid
variable {I J : Type} [LinearOrder I] [LinearOrder J] [Fintype I]
variable (g : Grid I) (u : Grid J)

/-- Anick 4.6. Multiplication by x^b y^(m-b-d) z^d takes excluded
points to excluded points. This works across an arbitrary degree gap. -/
theorem liftBound (b d : ℕ) (he : g.e = u.e) (hn : g.n + b + d ≤ u.n)
    (ht : ∀ a c, a+c ≤ g.n+g.e → u.T (a+b) (c+d) → g.T a c)
    (i : I) : ∀ j, u.x j = g.x i + b → u.z j = g.z i + d →
      ¬ Better (u.X j) (u.Z j) (g.X i+b) (g.Z i+d) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro j jx jz h
    have fj := u.facts j
    have bi := g.bound i
    have h0 := ht (u.X j-b) (u.Z j-d) (by omega) (by
      rw [Nat.sub_add_cancel (by omega : b ≤ u.X j),Nat.sub_add_cancel (by omega : d ≤ u.Z j)]
      exact u.mem j)
    unfold Better at h
    obtain ⟨k,ki,kx,kz⟩ := g.greedy i _ _ h0 (by unfold Fits; omega) (by unfold Better; omega)
    have fk := g.facts k
    have bk := g.bound k
    obtain ⟨l,lx,lz⟩ := u.divisor (g.x k+b) (g.z k+d) _ _ (u.mem j)
      (by omega) (by unfold Fits; omega)
    have ek := g.earlier.mp ki
    have lj : l < j := u.earlier.mpr (by omega)
    have hl := u.laterLabel lj (by unfold Fits; omega)
    exact ih k ki l lx lz (by unfold Better at *; omega)

theorem liftExcluded [Fintype J] (b d : ℕ) (he : g.e = u.e) (hn : g.n + b + d ≤ u.n)
    (ht : ∀ a c, a+c ≤ g.n+g.e → u.T (a+b) (c+d) → g.T a c) (i : I) :
    ¬ u.Free (g.X i+b) (g.Z i+d) := by
  intro hf
  have fi := g.facts i
  have bi := g.bound i
  obtain ⟨j,jx,jz⟩ := u.divisor (g.x i+b) (g.z i+d) _ _ hf.1
    (by omega) (by unfold Fits; omega)
  exact g.liftBound u b d he hn ht i j jx jz (u.beatsFree hf j (by unfold Fits; omega))

/-- Formula (15). A free point separates a suffix of source rows.
The smaller grid has the same e and its targets lift by the indicated
power of z. Only the forward source and target embeddings are needed. -/
theorem shift [Fintype J] (hr : u.Round) {a c : ℕ} (hf : u.Free a c)
    (he : g.e = u.e) (hn : g.n + (c+1) = u.n)
    (ht : ∀ b d, u.T b (d+(c+1)) ↔ g.T b d)
    (i : I) : ∀ j, u.x j = g.x i → u.z j = g.z i + (c+1) →
      u.X j = g.X i ∧ u.Z j = g.Z i + (c+1) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro j jx jz
    have hub := g.liftBound u 0 (c+1) he (by omega) (fun b d _ => (ht b d).mp) i j jx jz
    by_contra h
    have fi := g.facts i
    unfold Better at hub
    obtain ⟨k,kj,kx,kz⟩ := u.greedy j _ _ ((ht _ _).mpr (g.mem i))
      (by unfold Fits; omega) (by unfold Better; omega)
    have hk : c < u.z k := by
      by_contra! hb
      have := u.cut hr hf k hb
      unfold Better at this
      omega
    have fk := u.facts k
    have bk := u.bound k
    have ek := u.earlier.mp kj
    obtain ⟨l,lx,lz⟩ := g.divisor (u.x k) (u.z k-(c+1)) _ _ (g.mem i)
      (by omega) (by unfold Fits; omega)
    have li : l < i := g.earlier.mpr (by omega)
    have := ih l li k lx.symm (by omega)
    exact li.ne (g.inj _ _ (by omega) (by omega))

end Anick.Grid
namespace Anick.Short
noncomputable section
variable (s : Short) (e : ℕ)

def Active (n : ℕ) := e ≤ n ∧ ∃ a c, s.M n a c ∧ c < e
def Round := ∀ n a c, s.M n (a+1) (c+2) → s.M n a c → s.M n (a+1) (c+1)

theorem restrict {n x z : ℕ} (h : s.M n x z) (m : ℕ) (hm : m ≤ n) :
    ∃ a c, s.M m a c ∧ c ≤ z := by
  have := s.bound h
  refine ⟨min x m, m - min x m - (n-x-z), s.divisor h hm (by omega) ?_, by omega⟩
  unfold Fits; omega

theorem Active.lower {s : Short} {e n m : ℕ} (h : s.Active e n) (hem : e ≤ m) (hm : m ≤ n) :
    s.Active e m := by
  obtain ⟨_,a,c,ht,hc⟩ := h
  obtain ⟨b,d,hb,hd⟩ := s.restrict ht m hm
  exact ⟨hem,b,d,hb,by omega⟩

structure Level (n : ℕ) where
  I : Type
  [fin : Fintype I]
  [ord : LinearOrder I]
  g : Grid I
  degree : g.n + e = n
  delta : g.e = e
  src : ∀ a c, s.M (n-e) a c ↔ ∃ i, g.x i = a ∧ g.z i = c
  tgt : ∀ a c, g.T a c ↔ s.M n a c

instance {S : Short} {E N : ℕ} (l : S.Level E N) : Fintype l.I := l.fin
instance {S : Short} {E N : ℕ} (l : S.Level E N) : LinearOrder l.I := l.ord

structure Slot (n : ℕ) where
  val : Point
  property : val ∈ s.slice n

theorem levelExists (n : ℕ) (ha : s.Active e n) : Nonempty (s.Level e n) := by
  classical
  let I := s.Slot (n-e)
  let : Fintype I := Fintype.ofInjective (fun i : I => (⟨i.val,i.property⟩ : ↥(s.slice (n-e)))) (by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ h; simp at h; subst b; rfl)
  let key := fun i : I => OrderDual.toDual (priority i.val)
  have inj : Function.Injective key := by
    intro i j h
    change priority i.val = priority j.val at h
    have h' := congrArg ofLex h
    have eq : i.val = j.val := Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')
    cases i; cases j; simp at eq; congr
  let : LinearOrder I := LinearOrder.lift' key inj
  let x := fun i : I => i.val.1
  let z := fun i : I => i.val.2
  have ord : ∀ i j, i < j ↔ Better (x i) (z i) (x j) (z j) :=
    fun i j => priority_lt j.val i.val
  have enum : ∀ a c, s.M (n-e) a c ↔ ∃ i, x i = a ∧ z i = c := by
    intro a c
    rw [← s.mem_slice]
    exact ⟨fun h => ⟨⟨(a,c),h⟩,rfl,rfl⟩,by
      rintro ⟨i,rfl,rfl⟩; exact i.property⟩
  have he := Nat.sub_add_cancel ha.1
  have emb := (s.dichotomy (n-e) e).resolve_right (by
    rw [he]
    obtain ⟨_,a,c,h,hc⟩ := ha
    exact fun f => hc.not_ge (f a c h))
  obtain ⟨g,gn,ge,gx,gz,gt,_⟩ := (s.slices (n-e) e x z ord enum emb).construct
  refine ⟨⟨I,g,?_,ge,?_,?_⟩⟩
  · rw [gn]; exact he
  · change g.x = x at gx
    change g.z = z at gz
    rw [gx,gz]; exact enum
  · intro a c
    rw [gt]
    change (a,c) ∈ s.slice (n-e+e) ↔ _
    rw [he,s.mem_slice]

def level (n : ℕ) (ha : s.Active e n) := Classical.choice (s.levelExists e n ha)

def Keep (n a c : ℕ) :=
  if n < e then s.M n a c else ∃ h : s.Active e n, (s.level e n h).g.Free a c

theorem keep_iff {n : ℕ} (h : s.Active e n) (a c : ℕ) :
    s.Keep e n a c ↔ (s.level e n h).g.Free a c := by
  rw [Keep, if_neg (not_lt.mpr h.1)]
  exact ⟨fun ⟨_,p⟩ => p, fun p => ⟨h,p⟩⟩

theorem kept {n a c : ℕ} (h : s.Keep e n a c) : s.M n a c := by
  unfold Keep at h
  split at h
  · exact h
  · obtain ⟨ha,hf⟩ := h
    exact ((s.level e n ha).tgt _ _).mp hf.1

theorem activeOfKeep {n a c : ℕ} (h : s.Keep e n a c) (he : e ≤ n) : s.Active e n := by
  rw [Keep, if_neg (not_lt.mpr he)] at h
  exact h.choose

theorem keepDiv {n x z b d m : ℕ} (h : s.Keep e n x z) (hm : m ≤ n) (hb : b+d ≤ m)
    (hf : Fits (n-m) b d x z) : s.Keep e m b d := by
  have h0 := s.divisor (s.kept e h) hm hb hf
  by_cases he : m < e
  · rwa [Keep,if_pos he]
  have ha := s.activeOfKeep e h (by omega)
  have hl := ha.lower (le_of_not_gt he) hm
  let u := s.level e n ha
  let l := s.level e m hl
  rw [s.keep_iff e hl]
  refine ⟨(l.tgt _ _).mpr h0, ?_⟩
  intro i eq
  change l.g.X i = b ∧ l.g.Z i = d at eq
  have hu := (s.keep_iff e ha _ _).mp h
  have dn := u.degree
  have dm := l.degree
  unfold Fits at hf
  apply l.g.liftExcluded u.g (x-b) (z-d) (l.delta.trans u.delta.symm) (by omega)
  · intro a c hac ht
    have ht' := (u.tgt _ _).mp ht
    have bt := s.bound ht'
    refine (l.tgt _ _).mpr (s.divisor ht' hm ?_ (by unfold Fits; omega))
    have := l.delta; omega
  · rw [show l.g.X i + (x-b) = x by omega,show l.g.Z i + (z-d) = z by omega]
    exact hu

theorem levelRound (hr : s.Round) {n : ℕ} (h : s.Active e n) :
    (s.level e n h).g.Round := by
  let l := s.level e n h
  intro a c h1 h2
  exact (l.tgt _ _).mpr (hr n a c ((l.tgt _ _).mp h1) ((l.tgt _ _).mp h2))

/-- Anick 3.1(e). A removed point which is not ahead of a survivor
has a proper removed divisor. -/
theorem proper (hr : s.Round) {n x z a c : ℕ} (hx : s.M n x z)
    (hn : ¬ s.Keep e n x z) (h : s.Keep e n a c) (hb : ¬ Better x z a c) :
    ∃ m b d, m < n ∧ b+d ≤ m ∧ Fits (n-m) b d x z ∧ ¬ s.Keep e m b d := by
  have he : e ≤ n := by
    by_contra! he
    rw [Keep,if_pos he] at hn
    exact hn hx
  have ha := s.activeOfKeep e h he
  let u := s.level e n ha
  have hu : u.g.Free a c := (s.keep_iff e ha _ _).mp h
  have hnu : ¬ u.g.Free x z := mt (s.keep_iff e ha _ _).mpr hn
  have ex : ∃ j, u.g.X j = x ∧ u.g.Z j = z := by
    by_contra! hne
    exact hnu ⟨(u.tgt _ _).mpr hx,fun i eq => hne i eq.1 eq.2⟩
  obtain ⟨j,jx,jz⟩ := ex
  have ur : u.g.Round := s.levelRound e hr ha
  have hrow : c < u.g.z j := by
    by_contra! ht
    exact hb (jx ▸ jz ▸ u.g.cut ur hu j ht)
  have bj := u.g.bound j
  have du := u.degree
  let m := n-(c+1)
  have dm : m + (c+1) = n := by unfold m; omega
  have hl := ha.lower (m := m) (by omega) (by omega)
  let l := s.level e m hl
  have dl := l.degree
  have hsrc := (u.src _ _).mpr ⟨j,rfl,rfl⟩
  obtain ⟨i,ix,iz⟩ := (l.src (u.g.x j) (u.g.z j-(c+1))).mp
    (s.divisor hsrc (by omega) (by omega) (by unfold Fits; omega))
  have targets : ∀ b d, u.g.T b (d+(c+1)) ↔ l.g.T b d := by
    intro b d
    rw [u.tgt,l.tgt]
    constructor
    · intro hbd
      have := s.bound hbd
      exact s.divisor hbd (by omega) (by omega) (by unfold Fits; omega)
    · intro hbd
      have emb := (s.dichotomy m (c+1)).resolve_right (by
        rw [dm]; exact fun f => (Nat.lt_succ_self c).not_ge (f _ _ (s.kept e h)))
      simpa only [dm] using emb _ _ hbd
  have eq := l.g.shift u.g ur hu (l.delta.trans u.delta.symm) (by omega) targets i j
    ix.symm (by omega)
  have ht := s.bound ((l.tgt _ _).mp (l.g.mem i))
  refine ⟨m,l.g.X i,l.g.Z i,by omega,ht,by unfold Fits; omega,?_⟩
  intro hk
  exact ((s.keep_iff e hl _ _).mp hk).2 i ⟨rfl,rfl⟩

theorem shortKeep (hr : s.Round) {n x z : ℕ} (hb : x+z ≤ n) (hn : ¬ s.Keep e n x z) :
    ∃ m b d, m ≤ n ∧ b+d ≤ m ∧ Fits (n-m) b d x z ∧ ¬ s.Keep e m b d ∧
      ∀ a c, s.Keep e m a c → Better b d a c := by
  induction n using Nat.strong_induction_on generalizing x z with
  | h n ih =>
    by_cases hm : s.M n x z
    · by_cases head : ∀ a c, s.Keep e n a c → Better x z a c
      · exact ⟨n,x,z,le_rfl,hb,by unfold Fits; omega,hn,head⟩
      push Not at head
      obtain ⟨a,c,h,hc⟩ := head
      obtain ⟨m,b,d,lt,bd,hf,hk⟩ := s.proper e hr hm hn h hc
      obtain ⟨k,p,q,hk,bk,fg,rest⟩ := ih m lt bd hk
      exact ⟨k,p,q,by omega,bk,by unfold Fits at *; omega,rest⟩
    obtain ⟨m,b,d,h1,h2,h3,h4,h5⟩ := s.short hb hm
    exact ⟨m,b,d,h1,h2,h3,fun h => h4 (s.kept e h),fun a c h => h5 a c (s.kept e h)⟩

def next (hr : s.Round) : Short where
  M := s.Keep e
  bound := fun h => s.bound (s.kept e h)
  divisor := s.keepDiv e
  short := s.shortKeep e hr

theorem nextRound (hr : s.Round) : (s.next e hr).Round := by
  intro n a c h2 h0
  change s.Keep e n (a+1) (c+1)
  by_cases he : n < e
  · rw [Keep,if_pos he]
    exact hr n a c (s.kept e h2) (s.kept e h0)
  have ha := s.activeOfKeep e h0 (by omega)
  exact (s.keep_iff e ha _ _).mpr ((s.level e n ha).g.roundFree (s.levelRound e hr ha)
    a c ((s.keep_iff e ha _ _).mp h2) ((s.keep_iff e ha _ _).mp h0))

end
end Anick.Short
namespace Anick.Short
open Finset
variable (s : Short) (e : ℕ)

theorem levelCard {n : ℕ} (l : s.Level e n) :
    Fintype.card l.I = (s.slice (n-e)).card := by
  rw [← card_univ]
  refine card_bij (fun i _ => (l.g.x i,l.g.z i)) ?_ ?_ ?_
  · intro i _
    exact (s.mem_slice _ _ _).mpr ((l.src _ _).mpr ⟨i,rfl,rfl⟩)
  · intro i _ j _ he
    exact l.g.same (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rintro ⟨a,c⟩ h
    obtain ⟨i,hx,hz⟩ := (l.src _ _).mp ((s.mem_slice _ _ _).mp h)
    exact ⟨i,mem_univ _,Prod.ext hx hz⟩

theorem count (hr : s.Round) (n : ℕ) :
    ((s.next e hr).slice n).card =
      (s.slice n).card - if e ≤ n then (s.slice (n-e)).card else 0 := by
  classical
  by_cases he : e ≤ n
  · rw [if_pos he]
    by_cases ha : s.Active e n
    · let l := s.level e n ha
      let f := fun i : l.I => (l.g.X i,l.g.Z i)
      have hi : Function.Injective f := fun i j h =>
        l.g.inj i j (congrArg Prod.fst h) (congrArg Prod.snd h)
      have sub : univ.image f ⊆ s.slice n := by
        intro p hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact (s.mem_slice _ _ _).mpr ((l.tgt _ _).mp (l.g.mem i))
      have eq : (s.next e hr).slice n = s.slice n \ univ.image f := by
        ext ⟨a,c⟩
        rw [mem_slice,mem_sdiff,mem_slice,mem_image]
        change s.Keep e n a c ↔ _
        rw [s.keep_iff e ha]
        change l.g.Free a c ↔ _
        simp [Grid.Free,l.tgt,f]
      rw [eq,card_sdiff_of_subset sub,card_image_of_injective _ hi,card_univ,s.levelCard e l]
    · have high : ∀ a c, s.M n a c → e ≤ c :=
        fun a c h => le_of_not_gt fun hl => ha ⟨he,a,c,h,hl⟩
      have le : (s.slice n).card ≤ (s.slice (n-e)).card := by
        refine card_le_card_of_injOn (fun p => (p.1,p.2-e)) ?_ ?_
        · rintro ⟨a,c⟩ h
          have ht := (s.mem_slice _ _ _).mp h
          have hc := high _ _ ht
          have hb := s.bound ht
          exact (s.mem_slice _ _ _).mpr (s.divisor ht (by omega) (by omega)
            (by unfold Fits; omega))
        · rintro ⟨a,c⟩ h ⟨b,d⟩ k eq
          have := high a c ((s.mem_slice _ _ _).mp h)
          have := high b d ((s.mem_slice _ _ _).mp k)
          simp only [Prod.mk.injEq] at *
          omega
      rw [Nat.sub_eq_zero_of_le le,card_eq_zero]
      apply eq_empty_of_forall_notMem
      rintro ⟨a,c⟩ h
      exact ha (s.activeOfKeep e (((s.next e hr).mem_slice _ _ _).mp h) he)
  · rw [if_neg he,Nat.sub_zero]
    congr 1
    ext ⟨a,c⟩
    rw [mem_slice,mem_slice]
    exact by change s.Keep e n a c ↔ _; rw [Keep,if_pos (by omega)]

theorem closed {i j : ℕ} (hij : i ≤ j) (h : (s.slice i).card = 0) :
    (s.slice j).card = 0 := by
  rw [card_eq_zero] at *
  apply eq_empty_of_forall_notMem
  rintro ⟨a,c⟩ ha
  obtain ⟨b,d,hb,_⟩ := s.restrict ((s.mem_slice _ _ _).mp ha) i hij
  have := (s.mem_slice _ _ _).mpr hb
  rw [h] at this
  exact notMem_empty _ this

def full : Short where
  M n x z := x+z ≤ n
  bound := id
  divisor := fun _ _ hb _ => hb
  short := fun hb hn => (hn hb).elim

theorem fullRound : full.Round := by
  intro n a c h _
  change a+1+(c+2) ≤ n at h
  change a+1+(c+1) ≤ n
  omega

theorem fullCount (n : ℕ) : (full.slice n).card = (n+2).choose 2 := by
  let t := (range (n+1)).sigma (fun i => range (i+1))
  have eq : (full.slice n).card = t.card := by
    refine card_bij (fun p _ => (⟨p.1+p.2,p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_
    · rintro ⟨a,c⟩ h
      have hb : a+c ≤ n := (full.mem_slice _ _ _).mp h
      simp [t]; omega
    · rintro ⟨a,c⟩ _ ⟨b,d⟩ _ h
      have h1 : a+c = b+d := congrArg Sigma.fst h
      have h2 : a = b := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) h
      simp; omega
    · rintro ⟨a,c⟩ h
      simp [t] at h
      refine ⟨(c,a-c),(full.mem_slice _ _ _).mpr (by change c+(a-c) ≤ n; omega),?_⟩
      simp [Nat.add_sub_of_le (by omega : c ≤ a)]
  rw [eq,card_sigma]
  simp only [card_range]
  clear eq t
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ (n+2) 1,Nat.choose_one_right]
    exact Nat.add_comm _ _
end Anick.Short
namespace Anick
noncomputable section
open Grid MvPolynomial
variable {I : Type} [LinearOrder I]
def dx {e : ℕ} (q : Labels e) : ℕ := (ofLex q).2.val
def dz {e : ℕ} (q : Labels e) : ℕ := e - (ofLex q).1.val
def valid {e : ℕ} (q : Labels e) := dx q + dz q ≤ e

def encode (e a c : ℕ) : Labels e :=
  toLex (⟨e-c,by omega⟩,⟨min a e,by omega⟩)

theorem decode {a c e : ℕ} (h : a+c ≤ e) :
    dx (encode e a c) = a ∧ dz (encode e a c) = c := by
  simp only [dx,dz,encode,ofLex_toLex]
  omega

theorem recover {e : ℕ} (q : Labels e) : encode e (dx q) (dz q) = q := by
  apply ofLex.injective
  apply Prod.ext <;> apply Fin.ext <;> simp only [encode,dx,dz,ofLex_toLex] <;> omega

/-- A matched square submatrix with source and target coordinates. -/
structure Table (I : Type) [LinearOrder I] (e : ℕ) where
  x : I → ℕ
  z : I → ℕ
  X : I → ℕ
  Z : I → ℕ
  m : Matching I (Labels e)
  allowed : ∀ j i, m.allowed j i ↔ Fits e (x i) (z i) (X j) (Z j)
  labels : ∀ j i, m.label j i = encode e (X j - x i) (Z j - z i)

def Grid.table [Fintype I] (g : Grid I) : Table I g.e where
  x := g.x
  z := g.z
  X := g.X
  Z := g.Z
  m := g.matching
  allowed := fun _ _ => Iff.rfl
  labels := fun _ _ => rfl

def bandTable (e : ℕ) (x z : I → ℕ)
    (ord : ∀ i j, i < j → Better (x i) (z i) (x j) (z j)) : Table I e where
  x := x
  z := z
  X := x
  Z := fun i => z i + e
  m := band e x z ord
  allowed := fun _ _ => Iff.rfl
  labels := fun _ _ => rfl

namespace Table
variable {e : ℕ} (t : Table I e)

def weight (N a c : ℕ) : ℤ := (a : ℤ) - (N+1 : ℤ) * c

theorem weight_lt {N a c b d : ℕ} (hb : b ≤ N) (h : Better a c b d) :
    weight N b d < weight N a c := by
  unfold weight
  rcases h with h|⟨rfl,h⟩
  · have hc : (c : ℤ)+1 ≤ d := by omega
    have := mul_le_mul_of_nonneg_left hc (by omega : (0 : ℤ) ≤ N+1)
    linarith
  · omega

theorem diag (i : I) :
    valid (t.m.label i i) ∧ t.x i + dx (t.m.label i i) = t.X i ∧
      t.z i + dz (t.m.label i i) = t.Z i := by
  have h := (t.allowed i i).mp (t.m.diag i)
  unfold Fits at h
  unfold valid
  rw [t.labels]
  obtain ⟨hx,hz⟩ := decode (a := t.X i-t.x i) (c := t.Z i-t.z i) (e := e) (by omega)
  omega

/- Normal-form coefficients of the product of a source monomial and
one coefficient monomial. Invalid labels give the zero column. -/
open scoped Classical in
def entry (r : I → ℕ → ℕ → ℂ) (j i : I) (q : Labels e) : ℂ :=
  if valid q then r j (t.x i + dx q) (t.z i + dz q) else 0

def reduction (N : ℕ) (hb : ∀ j, t.X j ≤ N)
    (r : I → ℕ → ℕ → ℂ) (unit : ∀ j, r j (t.X j) (t.Z j) = 1)
    (support : ∀ j a c, r j a c ≠ 0 →
      Better a c (t.X j) (t.Z j) ∨ (a = t.X j ∧ c = t.Z j)) :
    Reduction t.m where
  src i := weight N (t.x i) (t.z i)
  tgt j := weight N (t.X j) (t.Z j)
  wt q := weight N (dx q) (dz q)
  a := t.entry r
  leading := by
    intro i
    obtain ⟨_,hx,hz⟩ := t.diag i
    rw [← hx,← hz]; unfold weight; push_cast; ring
  normalized := by
    intro i
    obtain ⟨hv,hx,hz⟩ := t.diag i
    rw [entry,if_pos hv,hx,hz,unit]
  triangular := by
    intro j i q h
    rw [entry] at h
    split at h
    next hv =>
      have he : weight N (t.x i) (t.z i) + weight N (dx q) (dz q) =
          weight N (t.x i + dx q) (t.z i + dz q) := by unfold weight; push_cast; ring
      rw [he]
      rcases support _ _ _ h with hgt|⟨hx,hz⟩
      · exact Or.inl (weight_lt (hb j) hgt)
      right
      rw [hx,hz,t.allowed,t.labels]
      unfold valid at hv
      refine ⟨rfl,by unfold Fits; omega,?_⟩
      rw [← hx,← hz,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left,recover]
    next => exact (h rfl).elim
end Table
end
end Anick
namespace Anick.Short
noncomputable section
open Grid MvPolynomial
variable (s : Short) (e n : ℕ)

structure Pivots where
  I : Type
  [fin : Fintype I]
  [ord : LinearOrder I]
  t : Table I e
  src : ∀ i, s.M (n-e) (t.x i) (t.z i)
  tgt : ∀ i, s.M n (t.X i) (t.Z i)
  distinct : ∀ i j, t.X i = t.X j → t.Z i = t.Z j → i = j
  kept : ∀ a c, s.Keep e n a c ↔ s.M n a c ∧ ∀ i, ¬ (t.X i = a ∧ t.Z i = c)

instance {S : Short} {E N : ℕ} (l : S.Pivots E N) : Fintype l.I := l.fin
instance {S : Short} {E N : ℕ} (l : S.Pivots E N) : LinearOrder l.I := l.ord

theorem matchesAt {J : Type} [LinearOrder J] [Fintype J] (g : Grid J) (h : g.e = e) :
    ∃ m : Matching J (Labels e),
      (∀ j i, m.allowed j i ↔ Fits e (g.x i) (g.z i) (g.X j) (g.Z j)) ∧
      ∀ j i, m.label j i = encode e (g.X j - g.x i) (g.Z j - g.z i) := by
  subst e
  exact ⟨g.matching,fun _ _ => Iff.rfl,fun _ _ => rfl⟩

theorem pivotsExist (he : e ≤ n) : Nonempty (s.Pivots e n) := by
  classical
  by_cases ha : s.Active e n
  · let l := s.level e n ha
    have build : ∀ g : Grid l.I, g.e = e →
        (∀ a c, s.M (n-e) a c ↔ ∃ i, g.x i = a ∧ g.z i = c) →
        (∀ a c, g.T a c ↔ s.M n a c) →
        (∀ a c, s.Keep e n a c ↔ g.Free a c) → Nonempty (s.Pivots e n) := by
      intro g hge hs ht hk
      obtain ⟨m,hm,hl⟩ := matchesAt e g hge
      let t : Table l.I e := ⟨g.x,g.z,g.X,g.Z,m,hm,hl⟩
      refine ⟨⟨l.I,t,fun i => (hs _ _).mpr ⟨i,rfl,rfl⟩,
        fun i => (ht _ _).mp (g.mem i),g.inj,?_⟩⟩
      intro a c
      rw [hk,Grid.Free,ht]
    exact build l.g l.delta l.src l.tgt (s.keep_iff e ha)
  · let I := s.Slot n
    let : Fintype I := Fintype.ofInjective (fun i : I => (⟨i.val,i.property⟩ : ↥(s.slice n))) (by
      rintro ⟨a,ha⟩ ⟨b,hb⟩ h; simp at h; subst b; rfl)
    let x := fun i : I => i.val.1
    let z := fun i : I => i.val.2-e
    have high : ∀ a c, s.M n a c → e ≤ c :=
      fun a c h => le_of_not_gt fun hl => ha ⟨he,a,c,h,hl⟩
    have ht (i : I) : s.M n i.val.1 i.val.2 := (s.mem_slice _ _ _).mp i.property
    have eq (i : I) : z i + e = i.val.2 := Nat.sub_add_cancel (high _ _ (ht i))
    let key := fun i : I => OrderDual.toDual (priority (x i,z i))
    have inj : Function.Injective key := by
      intro i j h
      change priority (x i,z i) = priority (x j,z j) at h
      have h' := congrArg ofLex h
      have hx : i.val.1 = j.val.1 := congrArg Prod.snd h'
      have hz : z i = z j := congrArg Prod.fst h'
      have hv : i.val = j.val := Prod.ext hx (by rw [← eq,← eq,hz])
      cases i; cases j; simp at hv; congr
    let : LinearOrder I := LinearOrder.lift' key inj
    let t := bandTable e x z (fun i j h => (priority_lt _ _).mp h)
    refine ⟨⟨I,t,?_,?_,?_,?_⟩⟩
    · intro i
      have hb := s.bound (ht i)
      have hi := high _ _ (ht i)
      change s.M (n-e) i.val.1 (i.val.2-e)
      exact s.divisor (ht i) (by omega) (by omega) (by unfold Fits; omega)
    · intro i
      change s.M n i.val.1 (z i+e)
      rw [eq]; exact ht i
    · intro i j hx hz
      change z i+e = z j+e at hz
      change x i = x j at hx
      exact inj (by unfold key; rw [hx,Nat.add_right_cancel hz])
    · intro a c
      constructor
      · intro hk; exact (ha (s.activeOfKeep e hk he)).elim
      · rintro ⟨hm,h⟩
        let i : I := ⟨(a,c),(s.mem_slice _ _ _).mpr hm⟩
        exact (h i ⟨rfl,eq i⟩).elim

end
end Anick.Short

namespace OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
open MvPolynomial

private def cut (a : ℕ → ℤ) (j : ℕ) :=
  if ∀ i ≤ j, 0 < a i then a j else 0

-- In a graded quotient generated in degree one, a zero piece forces all
-- later pieces to vanish. With this condition a maximal rank map in every
-- degree computes exactly the truncation of the *untruncated* difference.
private theorem cut_diff (a h : ℕ → ℤ) (e : ℕ) (he : 0 < e)
    (rank : ∀ j, h j = max 0 (cut a j - if e ≤ j then cut a (j-e) else 0))
    (closed : ∀ i j, i ≤ j → h i = 0 → h j = 0) :
    ∀ j, h j = cut (fun k => a k - if e ≤ k then a (k-e) else 0) j := by
  let b := fun k => a k - if e ≤ k then a (k-e) else 0
  have pos : ∀ j, (∀ i ≤ j, 0 < b i) → ∀ i ≤ j, 0 < a i := by
    intro j hb i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      have hi' := hb i hi
      dsimp [b] at hi'
      split at hi'
      · have := ih (i-e) (by omega) (by omega)
        omega
      · omega
  have step : ∀ i, (∀ k < i, 0 < b k) → h i = max 0 (b i) := by
    intro i hi
    have earlier : ∀ k < i, 0 < a k :=
      fun k hk => pos k (fun l hl => hi l (by omega)) k le_rfl
    rw [rank]
    by_cases hai : 0 < a i
    · have good : ∀ k ≤ i, 0 < a k := by
        intro k hk
        rcases hk.eq_or_lt with rfl | hlt
        · exact hai
        · exact earlier k hlt
      unfold cut b
      rw [if_pos good]
      split
      · rw [if_pos (show ∀ k ≤ i-e, 0 < a k from fun k hk => earlier k (by omega))]
      · rfl
    · have bad : ¬ ∀ k ≤ i, 0 < a k := fun h => hai (h i le_rfl)
      unfold cut b
      rw [if_neg bad]
      split
      · have hp := earlier (i-e) (by omega)
        rw [if_pos (show ∀ k ≤ i-e, 0 < a k from fun k hk => earlier k (by omega))]
        omega
      · omega
  intro j
  change h j = cut b j
  unfold cut
  split
  next hj =>
    rw [step j (fun k hk => hj k hk.le), max_eq_right (hj j le_rfl).le]
  next hj =>
    push Not at hj
    obtain ⟨i, hij, hi⟩ := hj
    have ex : ∃ k, b k ≤ 0 := ⟨i, hi⟩
    apply closed (Nat.find ex) j ((Nat.find_min' ex hi).trans hij)
    rw [step _ (fun k hk => lt_of_not_ge (Nat.find_min ex hk)),
      max_eq_left (Nat.find_spec ex)]

private def series {r : ℕ} (d : Fin r → ℕ) (s : Finset (Fin r)) (j : ℕ) : ℤ :=
  ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card *
    (if ∑ i ∈ t, d i ≤ j then ((j - ∑ i ∈ t, d i + 3 - 1).choose 2 : ℤ) else 0)

private lemma series_insert {r : ℕ} (d : Fin r → ℕ) (s : Finset (Fin r))
    (i : Fin r) (hi : i ∉ s) (j : ℕ) :
    series d (insert i s) j = series d s j -
      if d i ≤ j then series d s (j-d i) else 0 := by
  unfold series
  rw [Finset.sum_powerset_insert hi, sub_eq_add_neg]
  congr 1
  split
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h : i ∉ t := fun h => hi (Finset.mem_powerset.mp ht h)
    simp only [Finset.card_insert_of_notMem h, Finset.sum_insert h, pow_succ,
      show (d i + ∑ k ∈ t, d k ≤ j) = (∑ k ∈ t, d k ≤ j-d i) by apply propext; omega,
      Nat.sub_add_eq]
    ring
  · rw [neg_zero]
    refine Finset.sum_eq_zero fun t ht => ?_
    have h : i ∉ t := fun h => hi (Finset.mem_powerset.mp ht h)
    rw [Finset.sum_insert h, if_neg (by omega), mul_zero]

end OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
namespace OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
open Anick MvPolynomial
noncomputable section

abbrev Poly := MvPolynomial (Fin 3) ℂ

def term (n x z : ℕ) : Poly :=
  X 0 ^ x * X 1 ^ (n-x-z) * X 2 ^ z

/-- The working algebraic invariant. The dimension field records exact
basis size. The second field gives triangular representatives for the
nonstandard monomials. Standard monomials represent themselves. -/
structure Standard (I : Ideal Poly) (s : Short) : Prop where
  homogeneous : ∀ p ∈ I, ∀ n, homogeneousComponent n p ∈ I
  dim : ∀ j, (Module.finrank ℂ (homogeneousSubmodule (Fin 3) ℂ j) : ℤ) -
      Module.finrank ℂ ↥(I.restrictScalars ℂ ⊓ homogeneousSubmodule (Fin 3) ℂ j) =
      ((s.slice j).card : ℤ)
  reduce : ∀ n x z, x+z ≤ n → ¬ s.M n x z → ∃ c : Point → ℂ,
    (∀ p ∈ s.slice n, c p ≠ 0 → Better x z p.1 p.2) ∧
    term n x z - ∑ p ∈ s.slice n, c p • term n p.1 p.2 ∈ I

def Adjoin : Prop :=
  ∀ (I : Ideal Poly) (s : Short) (hr : s.Round), Standard I s →
    ∀ e, 1 ≤ e → ∃ p : Poly, p.IsHomogeneous e ∧
      Standard (I ⊔ Ideal.span {p}) (s.next e hr)

theorem standard_zero
    (hdim : ∀ j : ℕ, Module.finrank ℂ (homogeneousSubmodule (Fin 3) ℂ j) = (j+2).choose 2) :
    Standard ⊥ Short.full := by
  constructor
  · simp
  · intro j
    have eq : (⊥ : Ideal Poly).restrictScalars ℂ ⊓ homogeneousSubmodule (Fin 3) ℂ j = ⊥ := by
      rw [Submodule.restrictScalars_bot,bot_inf_eq]
    rw [eq,hdim,Short.fullCount]; simp
  · intro n x z h hn
    exact (hn h).elim

theorem realize (step : Adjoin) {r : ℕ} (d : Fin r → ℕ) (hd : ∀ i, 1 ≤ d i)
    (hdim : ∀ j : ℕ, Module.finrank ℂ (homogeneousSubmodule (Fin 3) ℂ j) = (j+2).choose 2)
    (t : Finset (Fin r)) :
    ∃ (f : Fin r → Poly) (s : Short), s.Round ∧ (∀ i, (f i).IsHomogeneous (d i)) ∧
      Standard (Ideal.span (f '' (t : Set (Fin r)))) s ∧
      (fun j => ((s.slice j).card : ℤ)) = cut (series d t) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,Short.full,Short.fullRound,fun _ => isHomogeneous_zero _ _ _,?_,?_⟩
    · simpa using standard_zero hdim
    · funext j
      have val : ∀ k, series d ∅ k = ((k+2).choose 2 : ℤ) := by
        intro k
        simp [series]
      rw [Short.fullCount,cut,if_pos,val]
      intro k _
      rw [val]
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ k+2)
  | @insert i t hi ih =>
    obtain ⟨f,s,hr,hf,hs,he⟩ := ih
    obtain ⟨p,hp,hs'⟩ := step _ s hr hs (d i) (hd i)
    let g := Function.update f i p
    refine ⟨g,s.next (d i) hr,s.nextRound _ hr,?_,?_,?_⟩
    · intro k
      by_cases h : k = i
      · subst k; simpa [g] using hp
      · simpa [g,h] using hf k
    · have eq : g '' (t : Set (Fin r)) = f '' (t : Set (Fin r)) := by
        apply Set.image_congr
        intro k hk
        exact Function.update_of_ne (by rintro rfl; exact hi hk) _ _
      rw [Finset.coe_insert, Set.image_insert_eq, eq, Ideal.span_insert, sup_comm]
      simpa [g] using hs'
    · rw [show series d (insert i t) = _ from funext (series_insert d t i hi)]
      refine funext (cut_diff _ _ _ (hd i) ?_ ?_)
      · rw [← he]
        intro j
        simp only [Short.count]
        split <;> omega
      · intro a b hab ha
        exact_mod_cast (s.next (d i) hr).closed hab (by exact_mod_cast ha)

theorem H2_of_adjoin (step : Adjoin) (r : ℕ) (d : Fin r → ℕ) (_hr : 1 ≤ r)
    (hd : ∀ i, 1 ≤ d i)
    (hdim : ∀ j : ℕ, Module.finrank ℂ (homogeneousSubmodule (Fin 3) ℂ j) = (j+2).choose 2)
    (_h0 : expected 3 d 0 = 1) :
    ∃ f : Fin r → Poly, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j, hilbertFn f j = expected 3 d j := by
  obtain ⟨f,s,_,hf,hs,he⟩ := realize step d hd hdim Finset.univ
  simp only [Finset.coe_univ,Set.image_univ] at hs
  refine ⟨f,hf,fun j => ?_⟩
  have hu : series d Finset.univ = coeffE 3 d := by
    funext k
    simp [series,coeffE]
  rw [hilbertFn,hs.dim,congrFun he j,hu]
  rfl

end
end OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
namespace OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
open Anick Anick.Grid MvPolynomial
noncomputable section

structure Normal (I : Ideal Poly) (s : Short) where
  r : ℕ → ℕ → ℕ → Point → ℂ
  unit : ∀ n x z, s.M n x z → r n x z (x,z) = 1
  support : ∀ n x z a c, s.M n a c → r n x z (a,c) ≠ 0 →
    Better x z a c ∨ (x = a ∧ z = c)
  repr : ∀ n x z, x+z ≤ n →
    term n x z - ∑ p ∈ s.slice n, r n x z p • term n p.1 p.2 ∈ I

variable {I : Ideal Poly} {s : Short}

theorem Standard.normal (h : Standard I s) : Nonempty (Normal I s) := by
  classical
  have ex : ∀ n x z, ∃ r : Point → ℂ,
      (s.M n x z → r (x,z) = 1) ∧
      (∀ a c, s.M n a c → r (a,c) ≠ 0 → Better x z a c ∨ (x = a ∧ z = c)) ∧
      (x+z ≤ n → term n x z - ∑ p ∈ s.slice n, r p • term n p.1 p.2 ∈ I) := by
    intro n x z
    by_cases hm : s.M n x z
    · refine ⟨fun p => if (x,z) = p then 1 else 0, by simp, ?_, ?_⟩
      · intro a c _ hn
        dsimp only at hn
        split at hn
        next he => exact Or.inr (Prod.mk.inj he)
        next => exact (hn rfl).elim
      · intro _
        simp [ite_smul,(s.mem_slice n x z).mpr hm]
    by_cases hb : x+z ≤ n
    · obtain ⟨r,hr,hi⟩ := h.reduce n x z hb hm
      exact ⟨r,fun h' => (hm h').elim,
        fun a c ht hn => Or.inl (hr _ ((s.mem_slice _ _ _).mpr ht) hn),fun _ => hi⟩
    exact ⟨fun _ => 0,by simp [hm],by simp,fun h' => (hb h').elim⟩
  choose r hr hs hi using ex
  exact ⟨⟨r,hr,fun n x z => hs n x z,hi⟩⟩

variable (R : Normal I s) (e : ℕ)
def Normal.block {n : ℕ} (p : s.Pivots e n) : Reduction p.t.m :=
  p.t.reduction n (fun i => by have := s.bound (p.tgt i); omega)
    (fun j x z => R.r n x z (p.t.X j,p.t.Z j))
    (fun j => R.unit _ _ _ (p.tgt j))
    (fun j x z => R.support n x z _ _ (p.tgt j))

def Normal.numeric {n : ℕ} (p : s.Pivots e n) (v : Labels e → ℂ) : Matrix p.I p.I ℂ :=
  Matrix.of fun j i => ∑ q, p.t.entry (fun k x z => R.r n x z (p.t.X k,p.t.Z k)) j i q * v q

theorem Normal.generic (P : ∀ n : {n : ℕ // e ≤ n}, s.Pivots e n.val) :
    ∃ v : Labels e → ℂ, ∀ n, IsUnit (R.numeric e (P n) v) := by
  obtain ⟨v,hv⟩ := specializeCountable (fun n => (R.block e (P n)).matrix.det)
    (fun n => (R.block e (P n)).det_ne)
  refine ⟨v,fun n => ?_⟩
  have h := hv n
  rw [RingHom.map_det,RingHom.mapMatrix_apply] at h
  have eq : (R.block e (P n)).matrix.map (eval v) = R.numeric e (P n) v := by
    ext j i
    simp only [Matrix.map_apply,Reduction.matrix,Matrix.of_apply,map_sum,map_mul,eval_C,
      eval_X,numeric]
    rfl
  rw [eq] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)

end
end OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
namespace OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
open Anick Anick.Grid MvPolynomial Finset
noncomputable section
open scoped Classical

theorem term_hom {n x z : ℕ} (h : x+z ≤ n) : (term n x z).IsHomogeneous n := by
  have h0 := (((isHomogeneous_X ℂ (0 : Fin 3)).pow x).mul
    ((isHomogeneous_X ℂ 1).pow (n-x-z))).mul ((isHomogeneous_X ℂ 2).pow z)
  rw [show 1*x+1*(n-x-z)+1*z=n by omega] at h0
  exact h0

theorem term_mul {m n a c b d : ℕ} (h : a+c ≤ m) (k : b+d ≤ n) :
    term m a c * term n b d = term (m+n) (a+b) (c+d) := by
  unfold term
  rw [show m+n-(a+b)-(c+d) = (m-a-c)+(n-b-d) by omega]
  simp only [pow_add]
  ring

variable {I : Ideal Poly} {s : Short} (R : Normal I s) (e : ℕ) (v : Labels e → ℂ)
def form : Poly := ∑ q, if valid q then v q • term e (dx q) (dz q) else 0

theorem form_hom : (form e v).IsHomogeneous e := by
  apply IsHomogeneous.sum
  intro q _
  split
  next h => exact (homogeneousSubmodule (Fin 3) ℂ e).smul_mem (v q) (term_hom h)
  next => exact isHomogeneous_zero _ _ _

def Normal.coord (n a c : ℕ) (p : Point) : ℂ :=
  ∑ q, (if valid q then R.r n (a+dx q) (c+dz q) p else 0) * v q

theorem Normal.coord_pivot {n : ℕ} (P : s.Pivots e n) (i j : P.I) :
    R.coord e v n (P.t.x i) (P.t.z i) (P.t.X j,P.t.Z j) = R.numeric e P v j i := by
  rfl

theorem Normal.relation {n a c : ℕ} (he : e ≤ n) (h : s.M (n-e) a c) :
    (∑ p ∈ s.slice n, R.coord e v n a c p • term n p.1 p.2) ∈
      I ⊔ Ideal.span {form e v} := by
  let W := I ⊔ Ideal.span {form e v}
  have ha := s.bound h
  have hp : term (n-e) a c * form e v ∈ W :=
    W.mul_mem_left _ (show form e v ∈ W from
      (le_sup_right : Ideal.span {form e v} ≤ W) (Ideal.subset_span (by simp)))
  have hd : term (n-e) a c * form e v -
      (∑ p ∈ s.slice n, R.coord e v n a c p • term n p.1 p.2) ∈ I := by
    simp only [form, mul_sum, coord, sum_smul]
    rw [sum_comm (s := s.slice n), ← sum_sub_distrib]
    apply I.sum_mem
    intro q _
    by_cases hq : valid q
    · simp only [if_pos hq,mul_smul_comm, mul_comm _ (v q),mul_smul,← Finset.smul_sum,
        ← smul_sub]
      have hq' : dx q + dz q ≤ e := hq
      rw [term_mul ha hq',Nat.sub_add_cancel he]
      exact (I.restrictScalars ℂ).smul_mem _ (R.repr _ _ _ (by omega))
    · simp [hq]
  have hh := W.sub_mem hp ((show I ≤ W from le_sup_left) hd)
  rw [sub_sub_cancel] at hh
  exact hh


theorem Normal.eliminate (hr : s.Round) {n : ℕ} (he : e ≤ n) (P : s.Pivots e n)
    (hu : IsUnit (R.numeric e P v)) (j : P.I) :
    ∃ c : Point → ℂ, term n (P.t.X j) (P.t.Z j) -
      ∑ p ∈ (s.next e hr).slice n, c p • term n p.1 p.2 ∈ I ⊔ Ideal.span {form e v} := by
  let W := I ⊔ Ideal.span {form e v}
  let B := R.numeric e P v
  let r := fun p => ∑ i, R.coord e v n (P.t.x i) (P.t.z i) p * B⁻¹ i j
  let y := fun k => (P.t.X k,P.t.Z k)
  have hrj : ∀ k, r (y k) = if k = j then 1 else 0 := by
    intro k
    change (∑ i, B k i * B⁻¹ i j) = _
    rw [← Matrix.mul_apply,Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hu),
      Matrix.one_apply]
  have rel : ∑ p ∈ s.slice n, r p • term n p.1 p.2 ∈ W := by
    simp only [r,sum_smul]
    rw [sum_comm]
    apply W.sum_mem
    intro i _
    simp only [mul_comm _ (B⁻¹ i j),mul_smul,← Finset.smul_sum]
    exact (W.restrictScalars ℂ).smul_mem _ (R.relation e v he (P.src i))
  let c := fun p => (if y j = p then (1 : ℂ) else 0) - r p
  refine ⟨c,?_⟩
  have sub : (s.next e hr).slice n ⊆ s.slice n := by
    rintro ⟨a,b⟩ h
    exact (s.mem_slice _ _ _).mpr (s.kept e (((s.next e hr).mem_slice _ _ _).mp h))
  have zero : ∀ p ∈ s.slice n, p ∉ (s.next e hr).slice n → c p • term n p.1 p.2 = 0 := by
    rintro ⟨a,b⟩ hp hn
    have hm := (s.mem_slice _ _ _).mp hp
    rw [Short.mem_slice] at hn
    change ¬ s.Keep e n a b at hn
    rw [P.kept] at hn
    have hex : ∃ k, y k = (a,b) := by
      by_contra! he
      exact hn ⟨hm,fun k h => he k (Prod.ext h.1 h.2)⟩
    obtain ⟨k,hk⟩ := hex
    rw [← hk]
    have inj : Function.Injective y := fun i l h => P.distinct i l
      (congrArg Prod.fst h) (congrArg Prod.snd h)
    simp [c,hrj,inj.eq_iff,eq_comm]
  rw [sum_subset sub zero]
  have ym : y j ∈ s.slice n := (s.mem_slice _ _ _).mpr (P.tgt j)
  simp only [c,sub_smul,sum_sub_distrib,ite_smul,one_smul,zero_smul,sum_ite_eq,if_pos ym]
  change term n (P.t.X j) (P.t.Z j) - (term n (P.t.X j) (P.t.Z j) - _) ∈ W
  rw [sub_sub_cancel]
  exact rel

end
end OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
namespace OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
open Anick Anick.Grid MvPolynomial Finset
noncomputable section
open scoped Classical

def lowerSpace (W : Ideal Poly) (t : Short) (n x z : ℕ) : Submodule ℂ Poly where
  carrier := {p | ∃ c : Point → ℂ,
    (∀ q ∈ t.slice n, c q ≠ 0 → Better x z q.1 q.2) ∧
    p - ∑ q ∈ t.slice n, c q • term n q.1 q.2 ∈ W}
  zero_mem' := ⟨fun _ => 0,by simp,by simp⟩
  add_mem' := by
    rintro p q ⟨c,hc,hp⟩ ⟨d,hd,hq⟩
    refine ⟨fun i => c i+d i,?_,?_⟩
    · intro i hi hn
      by_cases h : c i = 0
      · exact hd _ hi (by simpa [h] using hn)
      exact hc _ hi h
    · simp only [add_smul,sum_add_distrib]
      rw [add_sub_add_comm]
      exact W.add_mem hp hq
  smul_mem' := by
    rintro a p ⟨c,hc,hp⟩
    refine ⟨fun i => a*c i,fun i hi hn => hc i hi (right_ne_zero_of_mul hn),?_⟩
    simp only [mul_smul,← Finset.smul_sum,← smul_sub]
    exact (W.restrictScalars ℂ).smul_mem _ hp

theorem inLower {W : Ideal Poly} {t : Short} {n x z : ℕ} {p : Poly} (h : p ∈ W) :
    p ∈ lowerSpace W t n x z := ⟨fun _ => 0,by simp,by simpa using h⟩

theorem descendLower {W : Ideal Poly} {t : Short} {n x z a c : ℕ}
    (hb : Better x z a c) (h : term n a c ∈ lowerSpace W t n a c) :
    term n a c ∈ lowerSpace W t n x z := by
  obtain ⟨v,hv,hp⟩ := h
  refine ⟨v,fun i hi hn => ?_,hp⟩
  have := hv i hi hn
  unfold Better at *
  omega

theorem includedLower {W : Ideal Poly} {t : Short} {n x z a c : ℕ}
    (hb : Better x z a c) (h : t.M n a c) :
    term n a c ∈ lowerSpace W t n x z := by
  refine ⟨fun p => if (a,c) = p then 1 else 0,?_,?_⟩
  · intro i _ hn
    by_cases he : (a,c) = i
    · rw [← he]; exact hb
    simp [he] at hn
  · simp [ite_smul,(t.mem_slice _ _ _).mpr h]

variable {I : Ideal Poly} {s : Short} (H : Standard I s) (R : Normal I s)
  (e : ℕ) (hr : s.Round) (v : Labels e → ℂ)

def cost (n x z : ℕ) := (n-z)*(n+1)+x

theorem cost_lt {n x z a c : ℕ} (h : Better x z a c) (hb : a+c ≤ n) :
    cost n a c < cost n x z := by
  unfold cost
  rcases h with h|⟨rfl,h⟩
  · have hh : n-c+1 ≤ n-z := by omega
    have hh' := Nat.mul_le_mul_right (n+1) hh
    rw [Nat.add_mul,one_mul] at hh'
    omega
  · omega

include H R in
theorem lowerAll (P : ∀ n : {n : ℕ // e ≤ n}, s.Pivots e n.val)
    (hu : ∀ n, IsUnit (R.numeric e (P n) v)) (n x z : ℕ) (hb : x+z ≤ n)
    (hn : ¬ s.Keep e n x z) :
    term n x z ∈ lowerSpace (I ⊔ Ideal.span {form e v}) (s.next e hr) n x z := by
  let W := I ⊔ Ideal.span {form e v}
  let t := s.next e hr
  induction n using Nat.strong_induction_on generalizing x z with
  | h n ih =>
    induction w : cost n x z using Nat.strong_induction_on generalizing x z with
    | h w hw =>
      let L := lowerSpace W t n x z
      have small : ∀ a c, a+c ≤ n → Better x z a c → term n a c ∈ L := by
        intro a c ha h
        by_cases ht : s.Keep e n a c
        · exact includedLower h ht
        exact descendLower h (hw _ (w ▸ cost_lt h ha) _ _ ha ht rfl)
      by_cases hm : s.M n x z
      · have he : e ≤ n := by
          by_contra! h
          rw [Short.Keep,if_pos h] at hn
          exact hn hm
        let p := P ⟨n,he⟩
        by_cases head : ∀ a c, t.M n a c → Better x z a c
        · have ex : ∃ j, p.t.X j = x ∧ p.t.Z j = z := by
            by_contra! h
            exact hn ((p.kept _ _).mpr ⟨hm,fun j hj => h j hj.1 hj.2⟩)
          obtain ⟨j,rfl,rfl⟩ := ex
          obtain ⟨c,hc⟩ := R.eliminate e v hr he p (hu _) j
          exact ⟨c,fun q hq _ => head _ _ ((t.mem_slice _ _ _).mp hq),hc⟩
        push Not at head
        obtain ⟨a,c,hac,ha⟩ := head
        obtain ⟨m,b,d,lt,bd,hf,hk⟩ := s.proper e hr hm hn hac ha
        obtain ⟨r,hre,rel⟩ := ih m lt b d bd hk
        unfold Fits at hf
        have hd : x-b+(z-d) ≤ n-m := by omega
        have hmul := W.mul_mem_left (term (n-m) (x-b) (z-d)) rel
        rw [mul_sub,term_mul hd bd,Nat.sub_add_cancel lt.le,
          Nat.sub_add_cancel hf.1,Nat.sub_add_cancel hf.2.1,mul_sum] at hmul
        apply (Submodule.sub_mem_iff_left L ?_).mp (inLower hmul)
        apply L.sum_mem
        intro q hq
        by_cases hz : r q = 0
        · simp [hz]
        have heq := hre q hq hz
        have hq' := t.bound ((t.mem_slice _ _ _).mp hq)
        rw [mul_smul_comm,term_mul hd hq',Nat.sub_add_cancel lt.le]
        exact L.smul_mem _ (small _ _ (by omega) (by unfold Better at *; omega))
      obtain ⟨r,hre,rel⟩ := H.reduce n x z hb hm
      have hW : _ ∈ W := (show I ≤ W from le_sup_left) rel
      apply (Submodule.sub_mem_iff_left L ?_).mp (inLower hW)
      apply L.sum_mem
      intro q hq
      by_cases hz : r q = 0
      · simp [hz]
      exact L.smul_mem _ (small _ _ (s.bound ((s.mem_slice _ _ _).mp hq)) (hre q hq hz))
end
end OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
namespace OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms
open Anick MvPolynomial Finset
noncomputable section
open scoped Classical

abbrev piece (n : ℕ) := homogeneousSubmodule (Fin 3) ℂ n
abbrev side (I : Ideal Poly) (n : ℕ) := I.restrictScalars ℂ ⊓ piece n

def vectors (s : Short) (n : ℕ) (p : Poly) : Submodule ℂ Poly :=
  Submodule.span ℂ (Set.range fun i : ↥(s.slice n) => p * term n i.val.1 i.val.2)

theorem finiteVectors (s : Short) (n : ℕ) (p : Poly) : Module.Finite ℂ ↥(vectors s n p) :=
  Module.Finite.span_of_finite _ (Set.finite_range _)

theorem vectors_le (s : Short) (n : ℕ) (p : Poly) :
    Module.finrank ℂ ↥(vectors s n p) ≤ (s.slice n).card := by
  rw [← Fintype.card_coe]
  exact finrank_range_le_card (R := ℂ) _

theorem vector_mem {s : Short} {n x z : ℕ} (p : Poly) (h : s.M n x z) :
    p * term n x z ∈ vectors s n p :=
  Submodule.subset_span ⟨⟨(x,z),(s.mem_slice _ _ _).mpr h⟩,rfl⟩

theorem by_terms {n : ℕ} {V : Submodule ℂ Poly} {p : Poly}
    (h : ∀ x z, x+z ≤ n → p * term n x z ∈ V) (q : Poly) (hq : q ∈ piece n) :
    p * q ∈ V := by
  suffices ∀ f : Poly, p * homogeneousComponent n f ∈ V by
    simpa [homogeneousComponent_of_mem hq] using this q
  intro f
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [map_add,mul_add]; exact V.add_mem hf hg
  | monomial d a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a (rfl : d.degree = d.degree))]
    split
    next he =>
      rw [Finsupp.degree_eq_sum,Fin.sum_univ_three] at he
      have eq : (monomial d a : Poly) = a • term n (d 0) (d 2) := by
        rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_three,
          C_mul',term,show n-d 0-d 2 = d 1 by omega]
      rw [eq,mul_smul_comm]
      exact V.smul_mem _ (h _ _ (by omega))
    next => simp

theorem finitePiece (n : ℕ) : Module.Finite ℂ ↥(piece n) := by
  let := finiteVectors Short.full n 1
  apply Submodule.finiteDimensional_of_le (S₂ := vectors Short.full n 1)
  intro q hq
  simpa using by_terms (n := n) (V := vectors Short.full n 1) (p := 1)
    (fun x z h => vector_mem (s := Short.full) 1 h) q hq

theorem finiteSide (I : Ideal Poly) (n : ℕ) : Module.Finite ℂ ↥(side I n) := by
  let := finitePiece n
  exact Submodule.finiteDimensional_of_le (show side I n ≤ piece n from inf_le_right)

theorem sumBound {U V : Submodule ℂ Poly} (s : Short) (m : ℕ) (p : Poly)
    [Module.Finite ℂ ↥V] (h : U ≤ V ⊔ vectors s m p) :
    Module.finrank ℂ ↥U ≤ Module.finrank ℂ ↥V + (s.slice m).card := by
  let := finiteVectors s m p
  have h1 := Submodule.finrank_mono h
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq V (vectors s m p)
  have h3 := vectors_le s m p
  omega

variable {I : Ideal Poly} {s : Short} {p : Poly} {e : ℕ}

theorem span_bound (n : ℕ) (red : ∀ x z, x+z ≤ n → ¬ s.M n x z →
    term n x z ∈ lowerSpace I s n x z) :
    Module.finrank ℂ ↥(piece n) ≤ Module.finrank ℂ ↥(side I n) + (s.slice n).card := by
  let := finiteSide I n
  apply sumBound s n 1
  intro q hq
  rw [← one_mul q]
  apply by_terms _ q hq
  intro x z hb
  by_cases hm : s.M n x z
  · exact (show vectors s n 1 ≤ side I n ⊔ vectors s n 1 from le_sup_right) (vector_mem 1 hm)
  obtain ⟨c,_,hc⟩ := red x z hb hm
  let a := ∑ i ∈ s.slice n, c i • term n i.1 i.2
  rw [one_mul]
  refine Submodule.mem_sup.mpr ⟨term n x z - a,⟨hc,?_⟩,a,?_,sub_add_cancel _ _⟩
  · apply (piece n).sub_mem (term_hom hb)
    exact (piece n).sum_mem fun i hi => (piece n).smul_mem _
      (term_hom (s.bound ((s.mem_slice _ _ _).mp hi)))
  · apply (vectors s n 1).sum_mem
    intro i hi
    apply (vectors s n 1).smul_mem
    simpa using vector_mem 1 ((s.mem_slice _ _ _).mp hi)

theorem proj_mul (hp : p.IsHomogeneous e) (q : Poly) (n : ℕ) :
    homogeneousComponent n (p*q) =
      if e ≤ n then p * homogeneousComponent (n-e) q else 0 := by
  induction q using MvPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add,map_add,hf,hg,map_add,mul_add]; split <;> simp
  | monomial d a =>
    have hm := isHomogeneous_monomial a (rfl : d.degree = d.degree)
    rw [homogeneousComponent_of_mem (hp.mul hm),homogeneousComponent_of_mem hm]
    split_ifs <;> first | rfl | omega | simp

theorem decompose (H : Standard I s) (hp : p.IsHomogeneous e) {q : Poly}
    (hq : q ∈ I ⊔ Ideal.span {p}) (n : ℕ) :
    ∃ r ∈ side I n, ∃ b ∈ piece (n-e),
      homogeneousComponent n q = r + if e ≤ n then p*b else 0 := by
  obtain ⟨a,ha,c,hc,rfl⟩ := Submodule.mem_sup.mp hq
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hc
  exact ⟨_,⟨H.homogeneous a ha n,homogeneousComponent_mem n a⟩,
    _,homogeneousComponent_mem (n-e) b,by rw [map_add,proj_mul hp]⟩

theorem extendHom (H : Standard I s) (hp : p.IsHomogeneous e) :
    ∀ q ∈ I ⊔ Ideal.span {p}, ∀ n, homogeneousComponent n q ∈ I ⊔ Ideal.span {p} := by
  intro q hq n
  obtain ⟨r,hr,b,_,eq⟩ := decompose H hp hq n
  rw [eq]
  refine Submodule.mem_sup.mpr ⟨r,hr.1,_,?_,rfl⟩
  split
  · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  · exact zero_mem _

theorem side_bound (H : Standard I s) (hp : p.IsHomogeneous e) (n : ℕ) :
    Module.finrank ℂ ↥(side (I ⊔ Ideal.span {p}) n) ≤ Module.finrank ℂ ↥(side I n) +
      if e ≤ n then (s.slice (n-e)).card else 0 := by
  let := finiteSide I n
  by_cases he : e ≤ n
  · rw [if_pos he]
    apply sumBound s (n-e) p
    intro q hq
    obtain ⟨r,hr,b,hb,eq⟩ := decompose H hp hq.1 n
    rw [homogeneousComponent_of_mem hq.2,if_pos rfl,if_pos he] at eq
    rw [eq]
    let V := side I n ⊔ vectors s (n-e) p
    have hs : side I n ≤ V := le_sup_left
    have hv : vectors s (n-e) p ≤ V := le_sup_right
    apply V.add_mem (hs hr)
    apply by_terms _ b hb
    intro x z hx
    by_cases hm : s.M (n-e) x z
    · exact hv (vector_mem _ hm)
    obtain ⟨c,_,hc⟩ := H.reduce _ _ _ hx hm
    have hi := I.mul_mem_left p hc
    rw [mul_sub,mul_sum] at hi
    have ht : (∑ i ∈ s.slice (n-e), p * (c i • term (n-e) i.1 i.2)) ∈ V := by
      apply V.sum_mem
      intro i h
      rw [mul_smul_comm]
      exact V.smul_mem _ (hv (vector_mem _ ((s.mem_slice _ _ _).mp h)))
    apply (V.sub_mem_iff_left ht).mp
    apply hs
    refine ⟨hi,?_⟩
    have hh : (term (n-e) x z - ∑ i ∈ s.slice (n-e), c i • term (n-e) i.1 i.2).IsHomogeneous (n-e) :=
      (piece _).sub_mem (term_hom hx) ((piece _).sum_mem fun i h =>
        (piece _).smul_mem _ (term_hom (s.bound ((s.mem_slice _ _ _).mp h))))
    have h := hp.mul hh
    rw [Nat.add_sub_of_le he,mul_sub,mul_sum] at h
    exact h
  · rw [if_neg he,Nat.add_zero]
    apply Submodule.finrank_mono
    intro q hq
    obtain ⟨r,hr,b,_,eq⟩ := decompose H hp hq.1 n
    rw [homogeneousComponent_of_mem hq.2,if_pos rfl,if_neg he,add_zero] at eq
    exact eq.symm ▸ hr

private theorem dim_arith {a b c d k : ℕ} (h1 : a ≤ c + (d-k)) (h2 : c ≤ b+k)
    (h3 : c ≤ a) (h4 : (a : ℤ) - b = d) : (a : ℤ) - c = ↑(d-k) := by omega

theorem dim_next (H : Standard I s) (hp : p.IsHomogeneous e) (hr : s.Round)
    (red : ∀ n x z, x+z ≤ n → ¬ s.Keep e n x z →
      term n x z ∈ lowerSpace (I ⊔ Ideal.span {p}) (s.next e hr) n x z) (n : ℕ) :
    (Module.finrank ℂ ↥(piece n) : ℤ) - Module.finrank ℂ ↥(side (I ⊔ Ideal.span {p}) n) =
      (((s.next e hr).slice n).card : ℤ) := by
  have h1 := span_bound (I := I ⊔ Ideal.span {p}) (s := s.next e hr) n (red n)
  have h2 := side_bound H hp n
  have := finitePiece n
  have h3 := Submodule.finrank_mono (show side (I ⊔ Ideal.span {p}) n ≤ piece n from inf_le_right)
  have h4 : (Module.finrank ℂ ↥(piece n) : ℤ) - Module.finrank ℂ ↥(side I n) =
      ((s.slice n).card : ℤ) := H.dim n
  rw [Short.count] at h1 ⊢
  exact dim_arith h1 h2 h3 h4

theorem adjoin_proved : Adjoin := by
  intro I s hr H e _
  obtain ⟨R⟩ := H.normal
  let P := fun n : {n : ℕ // e ≤ n} => Classical.choice (s.pivotsExist e n.val n.property)
  obtain ⟨v,hv⟩ := R.generic e P
  have red := lowerAll H R e hr v P hv
  exact ⟨form e v,form_hom e v,extendHom H (form_hom e v),
    dim_next H (form_hom e v) hr red,red⟩

end
end OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

open OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

theorem OMA.solution : OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1_H1_R1.H2 :=
  H2_of_adjoin adjoin_proved
