import OMAStatements.S_mo_459941
import Mathlib

/-! Proof of mo-459941 (rank and determinant of a Schur functor, over any field).

Plan.
* Columns of the Schur map `Y` are alternating under column permutations; a repeated letter in
  a column kills the column; Garnir relations hold (antisymmetrising over a set of more boxes
  than a column has rows gives zero, by a sign-reversing involution for each column
  permutation).
* Straightening over `ℚ`: every column lies in the span of the semistandard columns
  (induction on the lexicographic column sums, then on an inversion count).
* The square minor on semistandard rows and columns is block triangular for the row sums with
  identity blocks, so its determinant is `1`; hence the coefficients are integral, `Y` factors
  as `Y_B * C` over every ring, and the rank over every field is the number of semistandard
  fillings.
* Hook-content formula: the count satisfies the Gelfand–Tsetlin branching recursion; the
  hook-content quotient equals the Weyl product (induction removing the first column), and the
  Weyl product satisfies the same recursion (Vandermonde determinants summed over a box, via
  descending factorials, the hockey-stick sum and a bordered determinant).
* Determinant: `Y * tensor A = H * Y`, so `C * tensor A = sigma(A) * C` for a matrix
  `sigma(A)` on the semistandard span; `A ↦ det sigma(A)` is multiplicative, equal to
  `∏ d_a ^ N_a` on diagonal matrices, the letter counts `N_a` are all equal (a permutation
  matrix over `ℚ`), so `r ∣ n R` and the function is `det ^ (n R / r)` (transvection argument
  copied from the accepted proof of mo-245408); every `R × R` minor is multiplied by it.
-/

namespace OMA.P_mo_459941

open OMA.S_mo_459941 Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}

theorem box_ext {b b' : Box lam} (h1 : b.1 = b'.1) (h2 : b.2.val = b'.2.val) : b = b' := by
  obtain ⟨i, j⟩ := b
  obtain ⟨i', j'⟩ := b'
  simp only at h1 h2
  subst h1
  have : j = j' := Fin.ext h2
  subst this
  rfl

theorem box_ext_iff {b b' : Box lam} : b = b' ↔ b.1 = b'.1 ∧ b.2.val = b'.2.val :=
  ⟨fun h => by subst h; exact ⟨rfl, rfl⟩, fun h => box_ext h.1 h.2⟩

/-- column-preserving permutations -/
def ColPres (p : Perm (Box lam)) : Prop := ∀ b, (p b).2.val = b.2.val

theorem colPres_mul {p q : Perm (Box lam)} (hp : ColPres p) (hq : ColPres q) : ColPres (p * q) := by
  intro b; simp only [Perm.mul_apply]; rw [hp, hq]

theorem colPres_inv {p : Perm (Box lam)} (hp : ColPres p) : ColPres p⁻¹ := by
  intro b
  have := hp (p⁻¹ b)
  have e : p (p⁻¹ b) = b := by simp
  rw [e] at this
  exact this.symm

theorem rowCount_val (v : Word lam r) (i : Fin s) (a : Fin r) :
    (rowCount v i a).val = (univ.filter (fun b : Box lam => b.1 = i ∧ v b = a)).card := by
  simp only [rowCount]
  have : (univ.filter (fun b : Box lam => b.1 = i ∧ v b = a)) =
      (univ.filter (fun j : Fin (lam i) => v ⟨i, j⟩ = a)).map (Function.Embedding.sigmaMk i) := by
    ext ⟨i', j'⟩
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.sigmaMk_apply]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨j', h, rfl⟩
    · rintro ⟨j, h, he⟩
      cases he
      exact ⟨rfl, h⟩
  rw [this, card_map]

theorem rowCount_comp_rowPres (v : Word lam r) (q : Perm (Box lam)) (hq : ∀ b, (q b).1 = b.1) :
    rowCount (v ∘ q) = rowCount v := by
  funext i a
  apply Fin.ext
  rw [rowCount_val, rowCount_val]
  apply Finset.card_equiv q
  intro b
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply, hq]

theorem sign_cast_mul {K : Type} [CommRing K] (p q : Perm (Box lam)) :
    (((Perm.sign (p * q) : ℤ) : K)) = ((Perm.sign p : ℤ) : K) * ((Perm.sign q : ℤ) : K) := by
  simp [Perm.sign_mul]

theorem sign_cast_sq {K : Type} [CommRing K] (p : Perm (Box lam)) :
    ((Perm.sign p : ℤ) : K) * ((Perm.sign p : ℤ) : K) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

/-- the Schur map as a sum over a filtered set of column permutations -/
theorem schurMap_eq (K : Type) [CommRing K] (u : RowCount lam r) (w : Word lam r) :
    schurMap K lam r u w = ∑ p ∈ univ.filter (fun p : Perm (Box lam) =>
      (∀ b, (p b).2.val = b.2.val) ∧ rowCount (w ∘ ⇑p) = u), ((Perm.sign p : ℤ) : K) := by
  rw [Finset.sum_filter]; rfl

/-- the columns of the Schur map are alternating under column permutations -/
theorem schurMap_comp_colPres (K : Type) [CommRing K] (u : RowCount lam r) (w : Word lam r)
    (q : Perm (Box lam)) (hq : ColPres q) :
    schurMap K lam r u (w ∘ q) = ((Perm.sign q : ℤ) : K) * schurMap K lam r u w := by
  rw [schurMap_eq, schurMap_eq, Finset.mul_sum]
  apply Finset.sum_nbij' (fun p => q * p) (fun p => q⁻¹ * p)
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨colPres_mul hq hp.1, ?_⟩
    rw [← hp.2]; rfl
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    refine ⟨colPres_mul (colPres_inv hq) hp.1, ?_⟩
    rw [← hp.2]
    congr 1
    funext b
    simp
  · intro p _; simp
  · intro p _; simp
  · intro p _
    rw [sign_cast_mul, ← mul_assoc, sign_cast_sq, one_mul]

/-- a repeated letter in one column kills the column of the Schur map -/
theorem schurMap_eq_zero_of_rep (K : Type) [CommRing K] (u : RowCount lam r) (w : Word lam r)
    (b1 b2 : Box lam) (hne : b1 ≠ b2) (hcol : b1.2.val = b2.2.val) (hw : w b1 = w b2) :
    schurMap K lam r u w = 0 := by
  rw [schurMap_eq]
  have hsw : ColPres (swap b1 b2) := by
    intro b
    rcases eq_or_ne b b1 with rfl | h1
    · rw [swap_apply_left]; exact hcol.symm
    rcases eq_or_ne b b2 with rfl | h2
    · rw [swap_apply_right]; exact hcol
    rw [swap_apply_of_ne_of_ne h1 h2]
  have hwsw : w ∘ ⇑(swap b1 b2) = w := by
    funext b
    simp only [Function.comp_apply]
    rcases eq_or_ne b b1 with rfl | h1
    · rw [swap_apply_left, hw]
    rcases eq_or_ne b b2 with rfl | h2
    · rw [swap_apply_right, hw]
    rw [swap_apply_of_ne_of_ne h1 h2]
  have hcomp : ∀ p : Perm (Box lam), w ∘ ⇑(swap b1 b2 * p) = w ∘ ⇑p := by
    intro p
    rw [Perm.coe_mul, ← Function.comp_assoc, hwsw]
  refine Finset.sum_involution (fun p _ => swap b1 b2 * p) ?_ ?_ ?_ ?_
  · intro p _
    rw [sign_cast_mul, Perm.sign_swap hne]
    simp
  · intro p _ _ h
    have : swap b1 b2 = 1 := by
      have := congrArg (· * p⁻¹) h
      simpa using this
    have h2 := congrArg (fun f => f b1) this
    simp only [swap_apply_left, Perm.one_apply] at h2
    exact hne h2.symm
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact ⟨colPres_mul hsw hp.1, by rw [hcomp]; exact hp.2⟩
  · intro p _
    simp only [← mul_assoc, swap_mul_self, one_mul]

/-- Garnir relation: antisymmetrizing over `A ∪ B` kills the Schur map whenever every
column permutation brings a box of `A` and a box of `B` into one row. -/
theorem garnir (K : Type) [CommRing K] (A B : Finset (Box lam)) (w : Word lam r)
    (u : RowCount lam r)
    (hpig : ∀ p : Perm (Box lam), ColPres p →
      ∃ x y, p x ∈ A ∧ p y ∈ B ∧ x.1 = y.1 ∧ x ≠ y) (hAB : Disjoint A B) :
    ∑ σ ∈ univ.filter (fun σ : Perm (Box lam) => ∀ b, b ∉ A ∪ B → σ b = b),
      ((Perm.sign σ : ℤ) : K) * schurMap K lam r u (w ∘ σ) = 0 := by
  classical
  simp only [schurMap, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : ColPres p
  · obtain ⟨x, y, hx, hy, hxy, hne⟩ := hpig p hp
    have hpne : p x ≠ p y := by
      intro h
      rw [h] at hx
      exact Finset.disjoint_left.mp hAB hx hy
    set τ := swap (p x) (p y) with hτ
    have hτp : τ * p = p * swap x y := by
      rw [hτ, Equiv.mul_swap_eq_swap_mul]
    have hrow : ∀ b, ((swap x y) b).1 = b.1 := by
      intro b
      rcases eq_or_ne b x with rfl | h1
      · rw [swap_apply_left]; exact hxy.symm
      rcases eq_or_ne b y with rfl | h2
      · rw [swap_apply_right]; exact hxy
      rw [swap_apply_of_ne_of_ne h1 h2]
    refine Finset.sum_involution (fun σ _ => σ * τ) ?_ ?_ ?_ ?_
    · intro σ _
      have hcomp : (w ∘ ⇑(σ * τ)) ∘ ⇑p = ((w ∘ ⇑σ) ∘ ⇑p) ∘ ⇑(swap x y) := by
        have : ⇑(σ * τ) ∘ ⇑p = ⇑σ ∘ ⇑p ∘ ⇑(swap x y) := by
          rw [Perm.coe_mul, Function.comp_assoc, ← Perm.coe_mul, hτp, Perm.coe_mul]
        funext b
        have := congrFun this b
        simp only [Function.comp_apply] at this ⊢
        rw [this]
      have hrc : rowCount ((w ∘ ⇑(σ * τ)) ∘ ⇑p) = rowCount ((w ∘ ⇑σ) ∘ ⇑p) := by
        rw [hcomp, rowCount_comp_rowPres _ _ hrow]
      rw [sign_cast_mul, hτ, Perm.sign_swap hpne]
      by_cases h2 : (∀ b, (p b).2.val = b.2.val) ∧ rowCount ((w ∘ ⇑σ) ∘ ⇑p) = u
      · have h1 : (∀ b, (p b).2.val = b.2.val) ∧ rowCount ((w ∘ ⇑(σ * τ)) ∘ ⇑p) = u :=
          ⟨h2.1, hrc.symm ▸ h2.2⟩
        rw [if_pos h1, if_pos h2]; simp
      · have h1 : ¬ ((∀ b, (p b).2.val = b.2.val) ∧ rowCount ((w ∘ ⇑(σ * τ)) ∘ ⇑p) = u) :=
          fun h => h2 ⟨h.1, hrc ▸ h.2⟩
        rw [if_neg h1, if_neg h2]; simp
    · intro σ _ _ h
      have : τ = 1 := by
        have := congrArg (σ⁻¹ * ·) h
        simpa using this
      have h2 := congrArg (fun f => f (p x)) this
      simp only [hτ, swap_apply_left, Perm.one_apply] at h2
      exact hpne h2.symm
    · intro σ hσ
      simp only [mem_filter, mem_univ, true_and] at hσ ⊢
      intro b hb
      rw [Perm.mul_apply]
      have h1 : b ≠ p x := fun h => hb (by rw [h]; exact mem_union_left _ hx)
      have h2 : b ≠ p y := fun h => hb (by rw [h]; exact mem_union_right _ hy)
      rw [hτ, swap_apply_of_ne_of_ne h1 h2, hσ b hb]
    · intro σ _
      simp only [mul_assoc, hτ, swap_mul_self, mul_one]
  · apply Finset.sum_eq_zero
    intro σ _
    rw [if_neg (fun h => hp h.1), mul_zero]

end OMA.P_mo_459941

namespace OMA.P_mo_459941

open OMA.S_mo_459941 Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}

/-- semistandard fillings: rows weakly increasing, columns strictly increasing -/
def IsSSYT (w : Word lam r) : Prop :=
  (∀ b b' : Box lam, b.1 = b'.1 → b.2.val ≤ b'.2.val → w b ≤ w b') ∧
  (∀ b b' : Box lam, b.2.val = b'.2.val → b.1 < b'.1 → w b < w b')

/-- the column of the Schur map indexed by a word -/
def colv (K : Type) [CommRing K] (w : Word lam r) : RowCount lam r → K :=
  fun u => schurMap K lam r u w

theorem colv_comp_colPres (K : Type) [CommRing K] (w : Word lam r) (q : Perm (Box lam))
    (hq : ColPres q) : colv K (w ∘ q) = ((Perm.sign q : ℤ) : K) • colv K w := by
  funext u
  simp only [colv, Pi.smul_apply, smul_eq_mul]
  exact schurMap_comp_colPres K u w q hq

def colSum (N : ℕ) (w : Word lam r) : Fin N → ℕ :=
  fun j => ∑ b ∈ univ.filter (fun b : Box lam => b.2.val = j.val), (w b).val

def psi (w : Word lam r) : ℕ := ∑ b, (w b).val * (s - b.1.val)

def skey (w : Word lam r) : Lex (Lex (Fin (∑ i, lam i) → ℕ) × ℕ) :=
  toLex (toLex (colSum (∑ i, lam i) w), psi w)

theorem col_lt_N (b : Box lam) : b.2.val < ∑ i, lam i :=
  lt_of_lt_of_le b.2.isLt (Finset.single_le_sum (fun i _ => Nat.zero_le (lam i)) (mem_univ b.1))

/-- pigeonhole for the Garnir relation -/
theorem pig (A B : Finset (Box lam)) (j j' : ℕ) (hA : ∀ b ∈ A, b.2.val = j)
    (hB : ∀ b ∈ B, b.2.val = j') (hjj : j < j')
    (hcard : (univ.filter (fun i' : Fin s => j < lam i')).card < A.card + B.card) :
    ∀ p : Perm (Box lam), ColPres p → ∃ x y, p x ∈ A ∧ p y ∈ B ∧ x.1 = y.1 ∧ x ≠ y := by
  classical
  intro p hp
  set ZA := univ.filter (fun x => p x ∈ A)
  set ZB := univ.filter (fun x => p x ∈ B)
  have hZA : ZA.card = A.card := Finset.card_equiv p (fun x => by simp [ZA])
  have hZB : ZB.card = B.card := Finset.card_equiv p (fun x => by simp [ZB])
  have colA : ∀ x ∈ ZA, x.2.val = j := by
    intro x hx
    simp only [ZA, mem_filter, mem_univ, true_and] at hx
    rw [← hp x]; exact hA _ hx
  have colB : ∀ x ∈ ZB, x.2.val = j' := by
    intro x hx
    simp only [ZB, mem_filter, mem_univ, true_and] at hx
    rw [← hp x]; exact hB _ hx
  have injA : Set.InjOn Sigma.fst (ZA : Set (Box lam)) := by
    intro x hx y hy h
    exact box_ext h ((colA x hx).trans (colA y hy).symm)
  have injB : Set.InjOn Sigma.fst (ZB : Set (Box lam)) := by
    intro x hx y hy h
    exact box_ext h ((colB x hx).trans (colB y hy).symm)
  have h1 : ZA.image Sigma.fst ⊆ univ.filter (fun i' : Fin s => j < lam i') := by
    intro i hi
    simp only [mem_image] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    simp only [mem_filter, mem_univ, true_and]
    have := x.2.isLt
    rw [colA x hx] at this
    exact this
  have h2 : ZB.image Sigma.fst ⊆ univ.filter (fun i' : Fin s => j < lam i') := by
    intro i hi
    simp only [mem_image] at hi
    obtain ⟨x, hx, rfl⟩ := hi
    simp only [mem_filter, mem_univ, true_and]
    have := x.2.isLt
    rw [colB x hx] at this
    omega
  have hc : (univ.filter (fun i' : Fin s => j < lam i')).card <
      (ZA.image Sigma.fst).card + (ZB.image Sigma.fst).card := by
    rw [card_image_of_injOn injA, card_image_of_injOn injB, hZA, hZB]; exact hcard
  obtain ⟨i, hi⟩ := Finset.inter_nonempty_of_card_lt_card_add_card h1 h2 hc
  simp only [mem_inter, mem_image] at hi
  obtain ⟨⟨x, hx, rfl⟩, ⟨y, hy, hxy⟩⟩ := hi
  refine ⟨x, y, ?_, ?_, hxy.symm, ?_⟩
  · simpa [ZA] using hx
  · simpa [ZB] using hy
  · intro h
    have e1 := colA x hx
    have e2 := colB y hy
    rw [h] at e1
    omega

theorem sum_lt_of_threshold (A X : Finset (Box lam)) (f : Box lam → ℕ) (c : ℕ)
    (hA : ∀ x ∈ A, c + 1 ≤ f x) (hXA : ∀ x ∈ X \ A, f x ≤ c) (hcard : X.card = A.card)
    (hne : X ≠ A) : ∑ x ∈ X, f x < ∑ x ∈ A, f x := by
  classical
  have e1 := Finset.sum_sdiff (f := f) (Finset.inter_subset_left : X ∩ A ⊆ X)
  have e2 := Finset.sum_sdiff (f := f) (Finset.inter_subset_left : A ∩ X ⊆ A)
  rw [Finset.sdiff_inter_self_left] at e1 e2
  rw [Finset.inter_comm] at e2
  have c1 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : X ∩ A ⊆ X)
  have c2 := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_left : A ∩ X ⊆ A)
  rw [Finset.sdiff_inter_self_left] at c1 c2
  rw [Finset.inter_comm] at c2
  have hk : (X \ A).card = (A \ X).card := by omega
  have hpos : 0 < (A \ X).card := by
    rw [Finset.card_pos]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
    exact hne (Finset.eq_of_subset_of_card_le h (by omega)).symm
  have s1 : ∑ x ∈ X \ A, f x ≤ (X \ A).card * c := by
    have := Finset.sum_le_card_nsmul (X \ A) f c hXA
    simpa using this
  have s2 : (A \ X).card * (c + 1) ≤ ∑ x ∈ A \ X, f x := by
    have := Finset.card_nsmul_le_sum (A \ X) f (c + 1) (fun x hx => hA x (Finset.mem_sdiff.mp hx).1)
    simpa using this
  have : (X \ A).card * c < (A \ X).card * (c + 1) := by
    rw [hk]; nlinarith
  omega

theorem row_mono_of_adj (w : Word lam r)
    (h : ∀ (i : Fin s) (j : ℕ) (hj : j + 1 < lam i),
      w ⟨i, ⟨j, by omega⟩⟩ ≤ w ⟨i, ⟨j + 1, hj⟩⟩) :
    ∀ b b' : Box lam, b.1 = b'.1 → b.2.val ≤ b'.2.val → w b ≤ w b' := by
  have key : ∀ (i : Fin s) (j d : ℕ) (hj : j + d < lam i),
      w ⟨i, ⟨j, by omega⟩⟩ ≤ w ⟨i, ⟨j + d, hj⟩⟩ := by
    intro i j d
    induction d with
    | zero => intro hj; exact le_refl _
    | succ d ih => intro hj; exact le_trans (ih (by omega)) (h i (j + d) (by omega))
  rintro ⟨i, j⟩ ⟨i', j'⟩ h1 h2
  simp only at h1 h2
  subst h1
  obtain ⟨j, hj⟩ := j
  obtain ⟨j', hj'⟩ := j'
  simp only at h2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
  exact key i j d hj'

end OMA.P_mo_459941

namespace OMA.P_mo_459941

open OMA.S_mo_459941 Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}

/-- the span of the semistandard columns over `ℚ` -/
def SSpan (lam : Fin s → ℕ) (r : ℕ) : Submodule ℚ (RowCount lam r → ℚ) :=
  Submodule.span ℚ (Set.range (fun t : {t : Word lam r // IsSSYT t} => colv ℚ t.1))

theorem colPres_swap {b1 b2 : Box lam} (hcol : b1.2.val = b2.2.val) : ColPres (swap b1 b2) := by
  intro b
  rcases eq_or_ne b b1 with rfl | h1
  · rw [swap_apply_left]; exact hcol.symm
  rcases eq_or_ne b b2 with rfl | h2
  · rw [swap_apply_right]; exact hcol
  rw [swap_apply_of_ne_of_ne h1 h2]

theorem colSum_comp_colPres (N : ℕ) (w : Word lam r) (q : Perm (Box lam)) (hq : ColPres q) :
    colSum N (w ∘ q) = colSum N w := by
  funext k
  simp only [colSum]
  apply Finset.sum_equiv q
  · intro b; simp only [mem_filter, mem_univ, true_and, hq b]
  · intro b _; rfl

theorem psi_swap_lt (w : Word lam r) (b1 b2 : Box lam) (hlt : b1.1 < b2.1) (hw : w b2 < w b1) :
    psi (w ∘ swap b1 b2) < psi w := by
  have hne : b1 ≠ b2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  have key : ∀ v : Word lam r, (psi v : ℤ) = ∑ b, ((v b).val : ℤ) * ((s : ℤ) - b.1.val) := by
    intro v
    simp only [psi]
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro b _
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt b.1.isLt)]
  have hd : (psi (w ∘ swap b1 b2) : ℤ) - psi w =
      ∑ b, (((w (swap b1 b2 b)).val : ℤ) - (w b).val) * ((s : ℤ) - b.1.val) := by
    rw [key, key, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    simp only [Function.comp_apply]
    ring
  rw [Fintype.sum_eq_add b1 b2 hne] at hd
  · rw [swap_apply_left, swap_apply_right] at hd
    have h1 : ((w b2).val : ℤ) < (w b1).val := by exact_mod_cast hw
    have h2 : (b1.1.val : ℤ) < b2.1.val := by exact_mod_cast hlt
    have : (psi (w ∘ swap b1 b2) : ℤ) - psi w < 0 := by
      rw [hd]; nlinarith
    omega
  · rintro b ⟨h1, h2⟩
    rw [swap_apply_of_ne_of_ne h1 h2]; ring

theorem skey_lt_of_psi (v w : Word lam r) (h1 : colSum (∑ i, lam i) v = colSum (∑ i, lam i) w)
    (h2 : psi v < psi w) : skey v < skey w := by
  simp only [skey]
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨by rw [h1], h2⟩)

theorem skey_lt_of_colSum (v w : Word lam r)
    (h : toLex (colSum (∑ i, lam i) v) < toLex (colSum (∑ i, lam i) w)) : skey v < skey w := by
  simp only [skey]
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

theorem maps_union {A B : Finset (Box lam)} {σ : Perm (Box lam)}
    (hσ : ∀ b, b ∉ A ∪ B → σ b = b) {b : Box lam} (hb : b ∈ A ∪ B) : σ b ∈ A ∪ B := by
  by_contra h
  have := hσ (σ b) h
  have e : σ b = b := σ.injective this
  rw [e] at h
  exact h hb

theorem colPres_of_stab (A B : Finset (Box lam)) (j j' : ℕ) (hA : ∀ b ∈ A, b.2.val = j)
    (hB : ∀ b ∈ B, b.2.val = j') (hAB : Disjoint A B) (σ : Perm (Box lam))
    (hσ : ∀ b, b ∉ A ∪ B → σ b = b) (hσA : ∀ a ∈ A, σ a ∈ A) : ColPres σ := by
  classical
  intro b
  by_cases hb : b ∈ A
  · rw [hA _ (hσA b hb), hA b hb]
  by_cases hb' : b ∈ B
  · have h1 : σ b ∈ A ∪ B := maps_union hσ (mem_union_right _ hb')
    have himg : A.image σ = A := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_image] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        exact hσA a ha
      · rw [card_image_of_injective _ σ.injective]
    have h2 : σ b ∉ A := by
      intro h
      rw [← himg] at h
      simp only [mem_image] at h
      obtain ⟨a, ha, he⟩ := h
      have := σ.injective he
      rw [this] at ha
      exact hb ha
    have h3 : σ b ∈ B := by
      rcases mem_union.mp h1 with h | h
      · exact absurd h h2
      · exact h
    rw [hB _ h3, hB b hb']
  · rw [hσ b (by simp [hb, hb'])]

theorem garnir_step (hlam : Antitone lam) (w : Word lam r)
    (hcs : ∀ b b' : Box lam, b.2.val = b'.2.val → b.1 < b'.1 → w b < w b')
    (i : Fin s) (j : ℕ) (hj : j + 1 < lam i)
    (hv : w ⟨i, ⟨j + 1, hj⟩⟩ < w ⟨i, ⟨j, by omega⟩⟩) :
    ∃ (S : Finset (Perm (Box lam))) (c : Perm (Box lam) → ℚ),
      colv ℚ w = ∑ σ ∈ S, c σ • colv ℚ (w ∘ σ) ∧ ∀ σ ∈ S, skey (w ∘ σ) < skey w := by
  classical
  set A := univ.filter (fun b : Box lam => b.2.val = j ∧ i ≤ b.1) with hAdef
  set B := univ.filter (fun b : Box lam => b.2.val = j + 1 ∧ b.1 ≤ i) with hBdef
  have hA : ∀ b ∈ A, b.2.val = j := fun b hb => (mem_filter.mp hb).2.1
  have hB : ∀ b ∈ B, b.2.val = j + 1 := fun b hb => (mem_filter.mp hb).2.1
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b h1 h2
    have := (hA b h1).symm.trans (hB b h2)
    omega
  -- cardinality bound for the pigeonhole
  have hcardA : (univ.filter (fun i' : Fin s => j < lam i' ∧ i ≤ i')).card ≤ A.card := by
    refine le_trans (card_le_card ?_) (card_image_le (s := A) (f := Sigma.fst))
    intro i' hi'
    simp only [mem_filter, mem_univ, true_and] at hi'
    simp only [mem_image]
    exact ⟨⟨i', ⟨j, hi'.1⟩⟩, by simp [hAdef, hi'.2], rfl⟩
  have hcardB : (Iic i).card ≤ B.card := by
    refine le_trans (card_le_card ?_) (card_image_le (s := B) (f := Sigma.fst))
    intro i' hi'
    rw [mem_Iic] at hi'
    simp only [mem_image]
    have : j + 1 < lam i' := lt_of_lt_of_le hj (hlam hi')
    exact ⟨⟨i', ⟨j + 1, this⟩⟩, by simp [hBdef, hi'], rfl⟩
  have hU : (univ.filter (fun i' : Fin s => j < lam i')).card < A.card + B.card := by
    have hsub : univ.filter (fun i' : Fin s => j < lam i') ⊆
        Iio i ∪ univ.filter (fun i' : Fin s => j < lam i' ∧ i ≤ i') := by
      intro i' hi'
      simp only [mem_filter, mem_univ, true_and] at hi'
      rcases lt_or_ge i' i with h | h
      · exact mem_union_left _ (mem_Iio.mpr h)
      · exact mem_union_right _ (by simp [hi', h])
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [Fin.card_Iio] at this
    rw [Fin.card_Iic] at hcardB
    omega
  have hpig := pig A B j (j + 1) hA hB (by omega) hU
  have G : ∀ u, ∑ σ ∈ univ.filter (fun σ : Perm (Box lam) => ∀ b, b ∉ A ∪ B → σ b = b),
      ((Perm.sign σ : ℤ) : ℚ) * schurMap ℚ lam r u (w ∘ σ) = 0 :=
    fun u => garnir ℚ A B w u hpig hAB
  set SAB := univ.filter (fun σ : Perm (Box lam) => ∀ b, b ∉ A ∪ B → σ b = b) with hSAB
  have Gv : ∑ σ ∈ SAB, ((Perm.sign σ : ℤ) : ℚ) • colv ℚ (w ∘ σ) = 0 := by
    funext u
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colv, Pi.zero_apply]
    exact G u
  set S1 := SAB.filter (fun σ => ∀ a ∈ A, σ a ∈ A) with hS1
  set S2 := SAB.filter (fun σ => ¬ ∀ a ∈ A, σ a ∈ A) with hS2
  rw [← Finset.sum_filter_add_sum_filter_not SAB (fun σ => ∀ a ∈ A, σ a ∈ A)] at Gv
  have hS1v : ∑ σ ∈ S1, ((Perm.sign σ : ℤ) : ℚ) • colv ℚ (w ∘ σ) = (S1.card : ℚ) • colv ℚ w := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_smul]
    apply sum_congr rfl
    intro σ hσ
    simp only [hS1, hSAB, mem_filter, mem_univ, true_and] at hσ
    have hcp := colPres_of_stab A B j (j + 1) hA hB hAB σ hσ.1 hσ.2
    rw [colv_comp_colPres ℚ w σ hcp, smul_smul, sign_cast_sq, Nat.cast_one]
  have h1mem : (1 : Perm (Box lam)) ∈ S1 := by
    simp [hS1, hSAB]
  have hcard1 : (S1.card : ℚ) ≠ 0 := by
    have : 0 < S1.card := Finset.card_pos.mpr ⟨1, h1mem⟩
    exact_mod_cast this.ne'
  refine ⟨S2, fun σ => -((S1.card : ℚ)⁻¹ * ((Perm.sign σ : ℤ) : ℚ)), ?_, ?_⟩
  · have e : (S1.card : ℚ) • colv ℚ w = -∑ σ ∈ S2, ((Perm.sign σ : ℤ) : ℚ) • colv ℚ (w ∘ σ) := by
      rw [← hS1v]; exact eq_neg_of_add_eq_zero_left Gv
    have : colv ℚ w = (S1.card : ℚ)⁻¹ • ((S1.card : ℚ) • colv ℚ w) := by
      rw [smul_smul, inv_mul_cancel₀ hcard1, one_smul]
    rw [this, e, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro σ _
    rw [smul_smul, neg_smul]
  · intro σ hσ
    simp only [hS2, hSAB, mem_filter, mem_univ, true_and] at hσ
    obtain ⟨hfix, hnot⟩ := hσ
    apply skey_lt_of_colSum
    have hjN : j < ∑ i, lam i := col_lt_N (⟨i, ⟨j, by omega⟩⟩ : Box lam)
    refine ⟨⟨j, hjN⟩, ?_, ?_⟩
    · intro k hk
      simp only [colSum]
      apply sum_congr rfl
      intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      have hk' : k.val < j := hk
      have : b ∉ A ∪ B := by
        intro h
        rcases mem_union.mp h with h | h
        · have := hA b h; omega
        · have := hB b h; omega
      simp only [Function.comp_apply, hfix b this]
    · show colSum (∑ i, lam i) (w ∘ σ) ⟨j, hjN⟩ < colSum (∑ i, lam i) w ⟨j, hjN⟩
      simp only [colSum]
      set C := univ.filter (fun b : Box lam => b.2.val = j) with hC
      have hAC : A ⊆ C := by
        intro b hb; simp only [hC, mem_filter, mem_univ, true_and]; exact hA b hb
      rw [← Finset.sum_sdiff hAC, ← Finset.sum_sdiff hAC (f := fun b => (w b).val)]
      have e1 : ∑ x ∈ C \ A, ((w ∘ ⇑σ) x).val = ∑ x ∈ C \ A, (w x).val := by
        apply sum_congr rfl
        intro b hb
        rw [mem_sdiff] at hb
        have hbB : b ∉ B := by
          intro h
          have h1 := hB b h
          have h2 : b.2.val = j := by simpa [hC] using hb.1
          omega
        have : b ∉ A ∪ B := by
          intro h; rcases mem_union.mp h with h | h
          · exact hb.2 h
          · exact hbB h
        simp only [Function.comp_apply, hfix b this]
      rw [e1, add_lt_add_iff_left]
      have e2 : ∑ x ∈ A, ((w ∘ ⇑σ) x).val = ∑ x ∈ A.image σ, (w x).val := by
        rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
        rfl
      rw [e2]
      set c := (w ⟨i, ⟨j + 1, hj⟩⟩).val with hc
      have hv' : c < (w ⟨i, ⟨j, by omega⟩⟩).val := hv
      apply sum_lt_of_threshold A (A.image σ) (fun x => (w x).val) c
      · intro x hx
        have hx1 := hA x hx
        have hx2 : i ≤ x.1 := (mem_filter.mp hx).2.2
        rcases eq_or_lt_of_le hx2 with h | h
        · have : x = ⟨i, ⟨j, by omega⟩⟩ := box_ext h.symm hx1
          rw [this]; omega
        · have := hcs ⟨i, ⟨j, by omega⟩⟩ x hx1.symm h
          have : (w ⟨i, ⟨j, by omega⟩⟩).val < (w x).val := this
          omega
      · intro x hx
        rw [mem_sdiff, mem_image] at hx
        obtain ⟨⟨a, ha, rfl⟩, hnA⟩ := hx
        have hu := maps_union hfix (mem_union_left B ha)
        have hxB : σ a ∈ B := by
          rcases mem_union.mp hu with h | h
          · exact absurd h hnA
          · exact h
        have hx1 := hB _ hxB
        have hx2 : (σ a).1 ≤ i := (mem_filter.mp hxB).2.2
        rcases eq_or_lt_of_le hx2 with h | h
        · have : σ a = ⟨i, ⟨j + 1, hj⟩⟩ := box_ext h hx1
          simp only [this, hc, le_refl]
        · have := hcs (σ a) ⟨i, ⟨j + 1, hj⟩⟩ hx1 h
          have : (w (σ a)).val < c := this
          omega
      · exact card_image_of_injective _ σ.injective
      · intro h
        apply hnot
        intro a ha
        rw [← h]
        exact mem_image_of_mem σ ha

end OMA.P_mo_459941


namespace OMA.P_mo_459941

open OMA.S_mo_459941 Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}

/-- straightening over `ℚ`: every column lies in the span of the semistandard columns -/
theorem straighten (hlam : Antitone lam) (w : Word lam r) : colv ℚ w ∈ SSpan lam r := by
  suffices H : ∀ k, ∀ w : Word lam r, skey w = k → colv ℚ w ∈ SSpan lam r from H _ w rfl
  intro k
  induction k using WellFoundedLT.induction with
  | _ k ih =>
  intro w hk
  have IH : ∀ v : Word lam r, skey v < skey w → colv ℚ v ∈ SSpan lam r :=
    fun v hv => ih (skey v) (hk ▸ hv) v rfl
  by_cases hrep : ∃ b1 b2 : Box lam, b1 ≠ b2 ∧ b1.2.val = b2.2.val ∧ w b1 = w b2
  · obtain ⟨b1, b2, hne, hc, hw⟩ := hrep
    have : colv ℚ w = 0 := funext fun u => schurMap_eq_zero_of_rep ℚ u w b1 b2 hne hc hw
    rw [this]; exact Submodule.zero_mem _
  by_cases hinv : ∃ b1 b2 : Box lam, b1.2.val = b2.2.val ∧ b1.1 < b2.1 ∧ w b2 < w b1
  · obtain ⟨b1, b2, hc, hlt, hw⟩ := hinv
    have hne : b1 ≠ b2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    have e := colv_comp_colPres ℚ w (swap b1 b2) (colPres_swap hc)
    rw [Perm.sign_swap hne] at e
    have : colv ℚ w = (-1 : ℚ) • colv ℚ (w ∘ swap b1 b2) := by
      rw [e, smul_smul]; simp
    rw [this]
    apply Submodule.smul_mem
    apply IH
    apply skey_lt_of_psi
    · exact colSum_comp_colPres _ w _ (colPres_swap hc)
    · exact psi_swap_lt w b1 b2 hlt hw
  have hcs : ∀ b b' : Box lam, b.2.val = b'.2.val → b.1 < b'.1 → w b < w b' := by
    intro b b' hc hlt
    rcases lt_trichotomy (w b) (w b') with h | h | h
    · exact h
    · exact absurd ⟨b, b', fun e => by rw [e] at hlt; exact lt_irrefl _ hlt, hc, h⟩ hrep
    · exact absurd ⟨b, b', hc, hlt, h⟩ hinv
  by_cases hss : IsSSYT w
  · exact Submodule.subset_span ⟨⟨w, hss⟩, rfl⟩
  have hadj : ∃ (i : Fin s) (j : ℕ) (hj : j + 1 < lam i),
      w ⟨i, ⟨j + 1, hj⟩⟩ < w ⟨i, ⟨j, by omega⟩⟩ := by
    by_contra hno
    apply hss
    refine ⟨row_mono_of_adj w (fun i j hj => not_lt.mp (fun h => hno ⟨i, j, hj, h⟩)), hcs⟩
  obtain ⟨i, j, hj, hv⟩ := hadj
  obtain ⟨S, c, he, hlt⟩ := garnir_step hlam w hcs i j hj hv
  rw [he]
  exact Submodule.sum_mem _ (fun σ hσ => Submodule.smul_mem _ _ (IH _ (hlt σ hσ)))

/-! ## The triangular minor -/

def rowSum (v : Word lam r) : Fin s → ℕ := fun i => ∑ j : Fin (lam i), (v ⟨i, j⟩).val

theorem rowSum_eq_of_rowCount (v v' : Word lam r) (h : rowCount v = rowCount v') :
    rowSum v = rowSum v' := by
  funext i
  simp only [rowSum]
  have key : ∀ x : Word lam r, ∑ j : Fin (lam i), (x ⟨i, j⟩).val =
      ∑ a : Fin r, (rowCount x i a).val * a.val := by
    intro x
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun j => x ⟨i, j⟩) (t := univ)
      (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro a _
    rw [Finset.sum_congr rfl (fun j hj => by rw [(mem_filter.mp hj).2]), sum_const, smul_eq_mul]
    simp [rowCount]
  rw [key, key, h]

/-- for a semistandard `t` and a column permutation `p ≠ 1`, the row sums of `t ∘ p` are
lexicographically larger -/
theorem rowSum_lt (t : Word lam r) (ht : IsSSYT t) (p : Perm (Box lam)) (hp : ColPres p)
    (hne : p ≠ 1) : toLex (rowSum t) < toLex (rowSum (t ∘ p)) := by
  classical
  -- first row containing a moved box
  have hex : ∃ i : Fin s, ∃ j : Fin (lam i), p ⟨i, j⟩ ≠ ⟨i, j⟩ := by
    by_contra h
    apply hne
    apply Equiv.ext
    intro b
    obtain ⟨i, j⟩ := b
    by_contra h'
    exact h ⟨i, j, h'⟩
  let i0 := Finset.min' (univ.filter (fun i : Fin s => ∃ j : Fin (lam i), p ⟨i, j⟩ ≠ ⟨i, j⟩))
    (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩)
  have hi0 : ∃ j : Fin (lam i0), p ⟨i0, j⟩ ≠ ⟨i0, j⟩ := by
    have := Finset.min'_mem (univ.filter (fun i : Fin s => ∃ j : Fin (lam i), p ⟨i, j⟩ ≠ ⟨i, j⟩))
      (by obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩)
    simpa using this
  have hbelow : ∀ i < i0, ∀ j : Fin (lam i), p ⟨i, j⟩ = ⟨i, j⟩ := by
    intro i hi j
    by_contra h
    have := Finset.min'_le (univ.filter (fun i : Fin s => ∃ j : Fin (lam i), p ⟨i, j⟩ ≠ ⟨i, j⟩))
      i (by simp only [mem_filter, mem_univ, true_and]; exact ⟨j, h⟩)
    exact absurd hi (not_lt.mpr this)
  -- boxes in rows ≥ i0 are sent to rows ≥ i0
  have hge : ∀ b : Box lam, i0 ≤ b.1 → i0 ≤ (p b).1 := by
    intro b hb
    by_contra h
    rw [not_le] at h
    have hfix := hbelow (p b).1 h (p b).2
    have : p (p b) = p b := hfix
    have := p.injective this
    rw [this] at h
    exact absurd hb (not_le.mpr h)
  refine ⟨i0, ?_, ?_⟩
  · intro i hi
    show rowSum t i = rowSum (t ∘ p) i
    simp only [rowSum]
    apply sum_congr rfl
    intro j _
    simp only [Function.comp_apply, hbelow i hi j]
  · show rowSum t i0 < rowSum (t ∘ p) i0
    simp only [rowSum]
    obtain ⟨j0, hj0⟩ := hi0
    apply Finset.sum_lt_sum
    · intro j _
      have hrow : i0 ≤ (p ⟨i0, j⟩).1 := hge _ le_rfl
      have hcol : (p ⟨i0, j⟩).2.val = j.val := hp _
      rcases eq_or_lt_of_le hrow with h | h
      · have : p ⟨i0, j⟩ = ⟨i0, j⟩ := box_ext h.symm hcol
        simp [this]
      · have := ht.2 ⟨i0, j⟩ (p ⟨i0, j⟩) hcol.symm h
        exact le_of_lt this
    · refine ⟨j0, mem_univ _, ?_⟩
      have hrow : i0 ≤ (p ⟨i0, j0⟩).1 := hge _ le_rfl
      have hcol : (p ⟨i0, j0⟩).2.val = j0.val := hp _
      rcases eq_or_lt_of_le hrow with h | h
      · exact absurd (box_ext h.symm hcol) hj0
      · exact ht.2 ⟨i0, j0⟩ (p ⟨i0, j0⟩) hcol.symm h

end OMA.P_mo_459941

namespace OMA.P_mo_459941

open OMA.S_mo_459941 Finset Equiv

variable {s r : ℕ} {lam : Fin s → ℕ}

/-- monotone maps with equal fibre sizes are equal -/
theorem eq_of_monotone_fiber {m : ℕ} (f g : Fin m → Fin r) (hf : Monotone f) (hg : Monotone g)
    (h : ∀ a, (univ.filter (fun j => f j = a)).card = (univ.filter (fun j => g j = a)).card) :
    f = g := by
  classical
  have N : ∀ (F : Fin m → Fin r), Monotone F → ∀ j a, F j < a ↔
      j.val < (univ.filter (fun j' => F j' < a)).card := by
    intro F hF j a
    constructor
    · intro hj
      have hsub : Iic j ⊆ univ.filter (fun j' => F j' < a) := by
        intro j' hj'
        simp only [mem_filter, mem_univ, true_and]
        exact lt_of_le_of_lt (hF (mem_Iic.mp hj')) hj
      have := card_le_card hsub
      rw [Fin.card_Iic] at this
      omega
    · intro hj
      by_contra hc
      rw [not_lt] at hc
      have hsub : univ.filter (fun j' => F j' < a) ⊆ Iio j := by
        intro j' hj'
        simp only [mem_filter, mem_univ, true_and] at hj'
        rw [mem_Iio]
        by_contra h'
        rw [not_lt] at h'
        exact absurd (lt_of_lt_of_le hj' (le_trans hc (hF h'))) (lt_irrefl _)
      have := card_le_card hsub
      rw [Fin.card_Iio] at this
      omega
  have hN : ∀ a, (univ.filter (fun j' => f j' < a)).card = (univ.filter (fun j' => g j' < a)).card := by
    intro a
    rw [card_eq_sum_card_fiberwise (f := f) (t := Iio a) (fun j hj => by simpa using hj),
      card_eq_sum_card_fiberwise (f := g) (t := Iio a) (fun j hj => by simpa using hj)]
    apply sum_congr rfl
    intro a' ha'
    rw [mem_Iio] at ha'
    have e1 : (univ.filter (fun j' => f j' < a)).filter (fun j => f j = a') =
        univ.filter (fun j => f j = a') := by
      ext j; simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ ha', h⟩
    have e2 : (univ.filter (fun j' => g j' < a)).filter (fun j => g j = a') =
        univ.filter (fun j => g j = a') := by
      ext j; simp only [mem_filter, mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨h ▸ ha', h⟩
    rw [e1, e2, h]
  funext j
  rcases lt_trichotomy (f j) (g j) with hlt | heq | hgt
  · have := (N f hf j (g j)).mp hlt
    rw [hN] at this
    exact absurd ((N g hg j (g j)).mpr this) (lt_irrefl _)
  · exact heq
  · have := (N g hg j (f j)).mp hgt
    rw [← hN] at this
    exact absurd ((N f hf j (f j)).mpr this) (lt_irrefl _)

instance (w : Word lam r) : Decidable (IsSSYT w) := by
  unfold IsSSYT; infer_instance

/-- the semistandard words -/
abbrev SS (lam : Fin s → ℕ) (r : ℕ) := {t : Word lam r // IsSSYT t}

theorem ssyt_eq_of_rowCount (a b : SS lam r) (h : rowCount a.1 = rowCount b.1) : a = b := by
  apply Subtype.ext
  funext x
  obtain ⟨i, j⟩ := x
  have := eq_of_monotone_fiber (fun j => a.1 ⟨i, j⟩) (fun j => b.1 ⟨i, j⟩)
    (fun j j' hjj => a.2.1 ⟨i, j⟩ ⟨i, j'⟩ rfl hjj) (fun j j' hjj => b.2.1 ⟨i, j⟩ ⟨i, j'⟩ rfl hjj)
    (fun c => by
      have := congrArg (fun F => (F i c).val) h
      simpa [rowCount] using this)
  exact congrFun this j

/-- the square minor on semistandard rows and columns -/
def Mtri (K : Type) [CommRing K] : Matrix (SS lam r) (SS lam r) K :=
  fun a b => schurMap K lam r (rowCount a.1) b.1

theorem Mtri_eq_zero (K : Type) [CommRing K] (a b : SS lam r)
    (h : toLex (rowSum a.1) < toLex (rowSum b.1)) : Mtri K a b = 0 := by
  simp only [Mtri]
  rw [schurMap_eq]
  apply Finset.sum_eq_zero
  intro p hp
  exfalso
  simp only [mem_filter, mem_univ, true_and] at hp
  have hrs := rowSum_eq_of_rowCount _ _ hp.2
  by_cases h1 : p = 1
  · subst h1
    have : rowCount b.1 = rowCount a.1 := by simpa using hp.2
    rw [ssyt_eq_of_rowCount b a this] at h
    exact lt_irrefl _ h
  · have := rowSum_lt b.1 b.2 p hp.1 h1
    rw [hrs] at this
    exact lt_asymm h this

theorem Mtri_diag (K : Type) [CommRing K] (a : SS lam r) : Mtri K a a = 1 := by
  simp only [Mtri]
  rw [schurMap_eq]
  have : univ.filter (fun p : Perm (Box lam) =>
      (∀ b, (p b).2.val = b.2.val) ∧ rowCount (a.1 ∘ ⇑p) = rowCount a.1) = {1} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hp
      by_contra h1
      have := rowSum_lt a.1 a.2 p hp.1 h1
      rw [rowSum_eq_of_rowCount _ _ hp.2] at this
      exact lt_irrefl _ this
    · rintro rfl
      exact ⟨fun b => rfl, rfl⟩
  rw [this, sum_singleton]
  simp

theorem Mtri_offdiag (K : Type) [CommRing K] (a b : SS lam r) (hab : a ≠ b)
    (h : rowSum a.1 = rowSum b.1) : Mtri K a b = 0 := by
  simp only [Mtri]
  rw [schurMap_eq]
  apply Finset.sum_eq_zero
  intro p hp
  exfalso
  simp only [mem_filter, mem_univ, true_and] at hp
  have hrs := rowSum_eq_of_rowCount _ _ hp.2
  by_cases h1 : p = 1
  · subst h1
    have : rowCount b.1 = rowCount a.1 := by simpa using hp.2
    exact hab (ssyt_eq_of_rowCount b a this).symm
  · have := rowSum_lt b.1 b.2 p hp.1 h1
    rw [hrs, h] at this
    exact lt_irrefl _ this

theorem det_Mtri (K : Type) [CommRing K] : (@Mtri s r lam K _).det = 1 := by
  classical
  have hbt : (@Mtri s r lam K _).BlockTriangular
      (fun t : SS lam r => OrderDual.toDual (toLex (rowSum t.1))) := by
    intro a b hba
    exact Mtri_eq_zero K a b hba
  rw [hbt.det]
  apply Finset.prod_eq_one
  intro k _
  have : (@Mtri s r lam K _).toSquareBlock
      (fun t : SS lam r => OrderDual.toDual (toLex (rowSum t.1))) k = 1 := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    rw [Matrix.one_apply]
    show Mtri K a b = _
    by_cases hab : a = b
    · subst hab; rw [if_pos rfl]; exact Mtri_diag K a
    · have hne : (⟨a, ha⟩ : {t : SS lam r // OrderDual.toDual (toLex (rowSum t.1)) = k}) ≠
          ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
      rw [if_neg hne]
      apply Mtri_offdiag K a b hab
      have := ha.trans hb.symm
      simpa using this
  rw [this, Matrix.det_one]

end OMA.P_mo_459941

namespace OMA.P_mo_459941

open OMA.S_mo_459941 Finset Equiv Matrix

variable {s r : ℕ} {lam : Fin s → ℕ}

theorem schurMap_map (K : Type) [CommRing K] :
    schurMap K lam r = (schurMap ℤ lam r).map (Int.castRingHom K) := by
  ext u w
  simp only [Matrix.map_apply, schurMap, map_sum]
  apply sum_congr rfl
  intro p _
  split_ifs <;> simp

/-- semistandard rows of the Schur map -/
def Ysub (K : Type) [CommRing K] : Matrix (SS lam r) (Word lam r) K :=
  (schurMap K lam r).submatrix (fun t => rowCount t.1) id

/-- semistandard columns of the Schur map -/
def Ycol (K : Type) [CommRing K] : Matrix (RowCount lam r) (SS lam r) K :=
  (schurMap K lam r).submatrix id Subtype.val

/-- coordinates of all columns in the semistandard columns -/
def Cmat (K : Type) [CommRing K] : Matrix (SS lam r) (Word lam r) K :=
  fun t w => ∑ a, (@Mtri s r lam K _).adjugate t a * Ysub K a w

theorem adj_mul_Mtri (K : Type) [CommRing K] :
    (@Mtri s r lam K _).adjugate * Mtri K = 1 := by
  rw [Matrix.adjugate_mul, det_Mtri, one_smul]

theorem Cmat_ss (K : Type) [CommRing K] (t t' : SS lam r) :
    (@Cmat s r lam K _) t t'.1 = if t = t' then 1 else 0 := by
  have := congrFun (congrFun (adj_mul_Mtri (lam := lam) (r := r) K) t) t'
  rw [Matrix.mul_apply, Matrix.one_apply] at this
  rw [← this]
  rfl

theorem Mtri_map (K : Type) [CommRing K] :
    (Mtri ℤ).map (Int.castRingHom K) = (@Mtri s r lam K _) := by
  ext a b
  simp only [Mtri, Matrix.map_apply]
  rw [schurMap_map K]
  rfl

theorem Cmat_map (K : Type) [CommRing K] (t : SS lam r) (w : Word lam r) :
    (@Cmat s r lam K _) t w = ((Cmat ℤ t w : ℤ) : K) := by
  have hadj := RingHom.map_adjugate (Int.castRingHom K) (@Mtri s r lam ℤ _)
  rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, Mtri_map K] at hadj
  simp only [Cmat, Int.cast_sum, Int.cast_mul]
  apply sum_congr rfl
  intro a _
  have e1 := congrFun (congrFun hadj t) a
  simp only [Matrix.map_apply, eq_intCast] at e1
  rw [← e1]
  congr 1
  simp only [Ysub, Matrix.submatrix_apply, id]
  rw [schurMap_map K]
  simp

theorem factor_Q (hlam : Antitone lam) (u : RowCount lam r) (w : Word lam r) :
    schurMap ℚ lam r u w = ∑ t : SS lam r, schurMap ℚ lam r u t.1 * Cmat ℚ t w := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (straighten hlam w)
  have hrow : (Mtri ℚ) *ᵥ c = fun a => Ysub ℚ a w := by
    funext a
    have := congrFun hc (rowCount a.1)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colv] at this
    simp only [Matrix.mulVec, dotProduct, Mtri, Ysub, Matrix.submatrix_apply, id]
    rw [← this]
    apply sum_congr rfl
    intro t _
    ring
  have hcv : c = (Mtri ℚ).adjugate *ᵥ (fun a => Ysub ℚ a w) := by
    rw [← hrow, Matrix.mulVec_mulVec, adj_mul_Mtri, Matrix.one_mulVec]
  have hu := congrFun hc u
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, colv] at hu
  rw [← hu]
  apply sum_congr rfl
  intro t _
  rw [hcv]
  simp only [Matrix.mulVec, dotProduct, Cmat]
  ring

theorem factor_Z (hlam : Antitone lam) (u : RowCount lam r) (w : Word lam r) :
    schurMap ℤ lam r u w = ∑ t : SS lam r, schurMap ℤ lam r u t.1 * Cmat ℤ t w := by
  have h := factor_Q (r := r) hlam u w
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum]
  simp only [Int.cast_mul]
  have e : ∀ v, ((schurMap ℤ lam r u v : ℤ) : ℚ) = schurMap ℚ lam r u v := by
    intro v; rw [schurMap_map ℚ]; simp
  rw [e, h]
  apply sum_congr rfl
  intro t _
  rw [e, Cmat_map ℚ]

theorem factor_K (hlam : Antitone lam) (K : Type) [CommRing K] (u : RowCount lam r)
    (w : Word lam r) :
    schurMap K lam r u w = ∑ t : SS lam r, schurMap K lam r u t.1 * Cmat K t w := by
  have e : ∀ v, schurMap K lam r u v = ((schurMap ℤ lam r u v : ℤ) : K) := by
    intro v; rw [schurMap_map K]; simp
  rw [e, factor_Z hlam, Int.cast_sum]
  apply sum_congr rfl
  intro t _
  rw [Int.cast_mul, e, Cmat_map K]

theorem Ycol_inj (K : Type) [CommRing K] (c : SS lam r → K) (h : Ycol K *ᵥ c = 0) : c = 0 := by
  have h2 : (Mtri K) *ᵥ c = 0 := by
    funext a
    have := congrFun h (rowCount a.1)
    simpa [Matrix.mulVec, dotProduct, Mtri, Ycol] using this
  rw [← Matrix.one_mulVec c, ← adj_mul_Mtri K, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]

theorem Ycol_mul_Cmat (hlam : Antitone lam) (K : Type) [CommRing K] :
    @Ycol s r lam K _ * @Cmat s r lam K _ = schurMap K lam r := by
  ext u w
  rw [Matrix.mul_apply, factor_K hlam K]
  rfl

/-- inclusion of the semistandard words -/
def iota (K : Type) [CommRing K] : Matrix (Word lam r) (SS lam r) K :=
  Matrix.of fun w t => if w = t.1 then (1 : K) else 0

theorem schurMap_mul_iota (K : Type) [CommRing K] :
    schurMap K lam r * @iota s r lam K _ = Ycol K := by
  ext u t
  simp only [Ycol, Matrix.submatrix_apply, id, Matrix.mul_apply, iota, Matrix.of_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]

theorem rank_eq (hlam : Antitone lam) (K : Type) [Field K] :
    (schurMap K lam r).rank = Fintype.card (SS lam r) := by
  classical
  apply le_antisymm
  · rw [← Ycol_mul_Cmat hlam K]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width (@Ycol s r lam K _))
  · have hli : LinearIndependent K (Ycol (lam := lam) (r := r) K).col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have : Ycol K *ᵥ g = 0 := by
        rw [← hg]
        funext u
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.col_apply]
        apply sum_congr rfl
        intro t _
        ring
      exact congrFun (Ycol_inj K g this)
    have h1 : (Ycol (lam := lam) (r := r) K).rank = Fintype.card (SS lam r) := by
      rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hli]
    rw [← h1, ← schurMap_mul_iota K]
    exact Matrix.rank_mul_le_left _ _

end OMA.P_mo_459941

namespace OMA.P_mo_459941

open OMA.S_mo_459941 Finset Equiv Matrix

/-! ## A multiplicative function that is `det ^ e` on diagonal matrices is `det ^ e`.
Copied from the accepted proof of mo-245408 (lefttosolve, author jacklarmer):
`OMA.P_mo_245408.conj_tv`, `hom_transvection`, `hom_eq_det_pow`. -/

section Abstract

variable {K : Type} [Field K] {m : Type} [Fintype m] [DecidableEq m]

theorem conj_tv (i j : m) (hij : i ≠ j) (a c : K) (ha : a ≠ 0) :
    diagonal (fun k => if k = i then a else (1 : K)) * transvection i j c *
      diagonal (fun k => if k = i then a⁻¹ else (1 : K)) = transvection i j (a * c) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hkl : k = l
  · subst hkl
    have h1 : ¬ (i = k ∧ j = k) := fun h => hij (h.1.trans h.2.symm)
    by_cases hk : k = i
    · subst hk
      simp [hij.symm, ha]
    · simp [hk, h1]
  · by_cases h : i = k ∧ j = l
    · obtain ⟨rfl, rfl⟩ := h
      simp [hkl, hij.symm]
    · simp [hkl, h]

theorem hom_transvection (D : Matrix m m K →* K) (e : ℕ)
    (hD : ∀ d : m → K, D (diagonal d) = (∏ i, d i) ^ e) (i j : m) (hij : i ≠ j) (c : K) :
    D (transvection i j c) = 1 := by
  have hmul : ∀ c c' : K, D (transvection i j c) * D (transvection i j c') =
      D (transvection i j (c + c')) := by
    intro c c'
    rw [← map_mul, transvection_mul_transvection_same i j hij]
  have hne : ∀ c : K, D (transvection i j c) ≠ 0 := by
    intro c h
    have h1 := hmul c (-c)
    rw [h, zero_mul, add_neg_cancel, transvection_zero, map_one] at h1
    exact zero_ne_one h1
  have hconj : ∀ a c : K, a ≠ 0 → D (transvection i j (a * c)) = D (transvection i j c) := by
    intro a c ha
    have h1 := congrArg D (conj_tv i j hij a c ha)
    rw [map_mul, map_mul, hD, hD] at h1
    have h2 : (∏ k : m, (if k = i then a else (1 : K))) = a := by simp
    have h3 : (∏ k : m, (if k = i then a⁻¹ else (1 : K))) = a⁻¹ := by simp
    rw [h2, h3] at h1
    rw [← h1]
    have h4 : a ^ e * (a⁻¹) ^ e = 1 := by rw [← mul_pow, mul_inv_cancel₀ ha, one_pow]
    calc a ^ e * D (transvection i j c) * a⁻¹ ^ e
        = D (transvection i j c) * (a ^ e * a⁻¹ ^ e) := by ring
      _ = D (transvection i j c) := by rw [h4, mul_one]
  have hconst : ∀ c : K, c ≠ 0 → D (transvection i j c) = D (transvection i j 1) := by
    intro c hc
    simpa using hconj c 1 hc
  have hx : D (transvection i j 1) = 1 := by
    by_cases h2 : (1 + 1 : K) = 0
    · have h1 := hmul 1 1
      rw [h2, transvection_zero, map_one] at h1
      have h3 : (D (transvection i j 1) - 1) ^ 2 = 0 := by
        linear_combination h1 + (1 - D (transvection i j 1)) * h2
      have h5 := (pow_eq_zero_iff (two_ne_zero)).1 h3
      exact sub_eq_zero.1 h5
    · have h1 := hmul 1 1
      rw [hconst (1 + 1) h2] at h1
      exact mul_left_cancel₀ (hne 1) (h1.trans (mul_one _).symm)
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [hconst c hc, hx]

theorem hom_eq_det_pow (D : Matrix m m K →* K) (e : ℕ)
    (hD : ∀ d : m → K, D (diagonal d) = (∏ i, d i) ^ e) (U : Matrix m m K) :
    D U = U.det ^ e := by
  have hL : ∀ L : List (Matrix.TransvectionStruct m K),
      D (L.map Matrix.TransvectionStruct.toMatrix).prod = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons t L ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, mul_one]
      exact hom_transvection D e hD t.i t.j t.hij t.c
  obtain ⟨L, L', d, rfl⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec U
  rw [map_mul, map_mul, hL, hL, hD, one_mul, mul_one, Matrix.det_mul, Matrix.det_mul,
    Matrix.TransvectionStruct.det_toMatrix_prod, Matrix.TransvectionStruct.det_toMatrix_prod,
    Matrix.det_diagonal, one_mul, mul_one]

end Abstract

variable {s r : ℕ} {lam : Fin s → ℕ}

theorem tensor_mul {K : Type} [CommRing K] (A B : Matrix (Fin r) (Fin r) K) (v w : Word lam r) :
    tensor lam (A * B) v w = ∑ x, tensor lam A v x * tensor lam B x w := by
  simp only [tensor, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem tensor_one {K : Type} [CommRing K] (v w : Word lam r) :
    tensor lam (1 : Matrix (Fin r) (Fin r) K) v w = if v = w then 1 else 0 := by
  simp only [tensor, Matrix.one_apply]
  by_cases h : v = w
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨b, hb⟩ : ∃ b, v b ≠ w b := by
      by_contra h'
      exact h (funext fun b => not_not.mp (fun hb => h' ⟨b, hb⟩))
    exact Finset.prod_eq_zero (mem_univ b) (if_neg hb)

theorem tensor_diag {K : Type} [CommRing K] (d : Fin r → K) (v w : Word lam r) :
    tensor lam (diagonal d) v w = if v = w then ∏ b, d (w b) else 0 := by
  simp only [tensor, Matrix.diagonal_apply]
  by_cases h : v = w
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨b, hb⟩ : ∃ b, v b ≠ w b := by
      by_contra h'
      exact h (funext fun b => not_not.mp (fun hb => h' ⟨b, hb⟩))
    exact Finset.prod_eq_zero (mem_univ b) (if_neg hb)

/-- words with equal row counts differ by a row-preserving permutation -/
theorem exists_rowPerm (v v' : Word lam r) (h : rowCount v = rowCount v') :
    ∃ q : Perm (Box lam), (∀ b, (q b).1 = b.1) ∧ v' = v ∘ q := by
  classical
  have hc : ∀ c : Fin s × Fin r, Fintype.card {b : Box lam // (b.1, v' b) = c} =
      Fintype.card {b : Box lam // (b.1, v b) = c} := by
    rintro ⟨i, a⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have e1 := rowCount_val v i a
    have e2 := rowCount_val v' i a
    rw [h] at e1
    simp only [Prod.mk.injEq]
    rw [← e1, ← e2]
  let q : Perm (Box lam) := Equiv.ofFiberEquiv (f := fun b : Box lam => (b.1, v' b))
    (g := fun b : Box lam => (b.1, v b)) (fun c => Fintype.equivOfCardEq (hc c))
  have hq : ∀ b, ((q b).1, v (q b)) = (b.1, v' b) := fun b =>
    Equiv.ofFiberEquiv_map (f := fun b : Box lam => (b.1, v' b)) (g := fun b : Box lam => (b.1, v b))
      (fun c => Fintype.equivOfCardEq (hc c)) b
  refine ⟨q, fun b => (Prod.mk.injEq _ _ _ _ ▸ hq b).1, ?_⟩
  funext b
  exact ((Prod.mk.injEq _ _ _ _ ▸ hq b).2).symm

/-- sum over words with a given row count -/
def Gsum {K : Type} [CommRing K] (A : Matrix (Fin r) (Fin r) K) (u : RowCount lam r)
    (v : Word lam r) : K :=
  ∑ w'' : Word lam r, if rowCount w'' = u then tensor lam A w'' v else 0

/-- precomposition with a permutation of the boxes, as an equivalence of words -/
def compEquiv (q : Perm (Box lam)) : Word lam r ≃ Word lam r :=
  ⟨fun x => x ∘ ⇑q, fun x => x ∘ ⇑(q⁻¹), fun x => by funext b; simp, fun x => by funext b; simp⟩

theorem Gsum_rowPerm {K : Type} [CommRing K] (A : Matrix (Fin r) (Fin r) K) (u : RowCount lam r)
    (v : Word lam r) (q : Perm (Box lam)) (hq : ∀ b, (q b).1 = b.1) :
    Gsum A u (v ∘ q) = Gsum A u v := by
  simp only [Gsum]
  refine (Fintype.sum_equiv (compEquiv q) _ _ (fun x => ?_)).symm
  show (if rowCount x = u then tensor lam A x v else 0) =
    if rowCount (x ∘ q) = u then tensor lam A (x ∘ q) (v ∘ q) else 0
  rw [rowCount_comp_rowPres _ _ hq]
  congr 1
  simp only [tensor, Function.comp_apply]
  exact (Equiv.prod_comp q (fun b => A (x b) (v b))).symm

theorem Gsum_eq_of_rowCount {K : Type} [CommRing K] (A : Matrix (Fin r) (Fin r) K)
    (u : RowCount lam r) (v v' : Word lam r) (h : rowCount v = rowCount v') :
    Gsum A u v = Gsum A u v' := by
  obtain ⟨q, hq, rfl⟩ := exists_rowPerm v v' h
  exact (Gsum_rowPerm A u v q hq).symm

/-- the action on row counts -/
noncomputable def Hmat {K : Type} [CommRing K] (A : Matrix (Fin r) (Fin r) K) :
    Matrix (RowCount lam r) (RowCount lam r) K := by
  classical
  exact fun u u' => if h : ∃ v : Word lam r, rowCount v = u' then Gsum A u h.choose else 0

/-- equivariance of the Schur map -/
theorem schurMap_tensor {K : Type} [CommRing K] (A : Matrix (Fin r) (Fin r) K)
    (u : RowCount lam r) (w : Word lam r) :
    (schurMap K lam r * tensor lam A) u w = (Hmat (lam := lam) A * schurMap K lam r) u w := by
  classical
  -- right side
  have hR : (Hmat (lam := lam) A * schurMap K lam r) u w = ∑ p : Perm (Box lam),
      if (∀ b, (p b).2.val = b.2.val) then ((Perm.sign p : ℤ) : K) * Gsum A u (w ∘ p) else 0 := by
    simp only [Matrix.mul_apply, schurMap, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro p _
    by_cases hp : ∀ b, (p b).2.val = b.2.val
    · rw [if_pos hp]
      rw [Finset.sum_eq_single (rowCount (w ∘ p))]
      · rw [if_pos ⟨hp, rfl⟩]
        have hex : ∃ v : Word lam r, rowCount v = rowCount (w ∘ p) := ⟨_, rfl⟩
        simp only [Hmat, dif_pos hex]
        rw [Gsum_eq_of_rowCount A u _ _ hex.choose_spec, mul_comm]
      · intro u' _ hu'
        rw [if_neg (fun h => hu' h.2.symm), mul_zero]
      · intro h; exact absurd (mem_univ _) h
    · rw [if_neg hp]
      apply Finset.sum_eq_zero
      intro u' _
      rw [if_neg (fun h => hp h.1), mul_zero]
  rw [hR]
  simp only [Matrix.mul_apply, schurMap, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases hp : ∀ b, (p b).2.val = b.2.val
  · rw [if_pos hp]
    simp only [Gsum, Finset.mul_sum]
    refine Fintype.sum_equiv (compEquiv p) _ _ (fun x => ?_)
    show (if (∀ b, (p b).2.val = b.2.val) ∧ rowCount (x ∘ ⇑p) = u then
        ((Perm.sign p : ℤ) : K) else 0) * tensor lam A x w =
      ((Perm.sign p : ℤ) : K) * if rowCount (x ∘ ⇑p) = u then tensor lam A (x ∘ ⇑p) (w ∘ ⇑p) else 0
    by_cases hc : rowCount (x ∘ ⇑p) = u
    · rw [if_pos ⟨hp, hc⟩, if_pos hc]
      congr 1
      simp only [tensor, Function.comp_apply]
      exact (Equiv.prod_comp p (fun b => A (x b) (w b))).symm
    · rw [if_neg (fun h => hc h.2), if_neg hc, zero_mul, mul_zero]
  · rw [if_neg hp]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (fun h => hp h.1), zero_mul]

end OMA.P_mo_459941

namespace OMA.P_mo_459941

open OMA.S_mo_459941 Finset Equiv Matrix

variable {s r : ℕ} {lam : Fin s → ℕ}

/-- the induced action on the span of the semistandard columns -/
def sig (K : Type) [CommRing K] (A : Matrix (Fin r) (Fin r) K) : Matrix (SS lam r) (SS lam r) K :=
  Matrix.of fun t t' => ∑ w, Cmat K t w * tensor lam A w t'.1

theorem CT (hlam : Antitone lam) (K : Type) [CommRing K] (A : Matrix (Fin r) (Fin r) K)
    (t : SS lam r) (w : Word lam r) :
    ∑ v, Cmat K t v * tensor lam A v w = ∑ t', sig K A t t' * Cmat K t' w := by
  classical
  set D : SS lam r → K := fun t => ∑ v, Cmat K t v * tensor lam A v w -
    ∑ t', sig K A t t' * Cmat K t' w with hD
  -- the image of `D` under the semistandard columns vanishes
  have hYT : ∀ u : RowCount lam r, ∀ x : Word lam r,
      ∑ t : SS lam r, schurMap K lam r u t.1 * ∑ v, Cmat K t v * tensor lam A v x =
        (schurMap K lam r * tensor lam A) u x := by
    intro u x
    rw [Matrix.mul_apply]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro v _
    rw [factor_K hlam K u v, Finset.sum_mul]
    apply sum_congr rfl
    intro t _
    ring
  have hzero : Ycol K *ᵥ D = 0 := by
    funext u
    simp only [Matrix.mulVec, dotProduct, Ycol, Matrix.submatrix_apply, id, hD, mul_sub,
      Finset.sum_sub_distrib, Pi.zero_apply]
    rw [hYT u w, sub_eq_zero]
    -- second sum
    have h2 : ∀ t' : SS lam r, ∑ t : SS lam r, schurMap K lam r u t.1 * sig K A t t' =
        (Hmat (lam := lam) A * schurMap K lam r) u t'.1 := by
      intro t'
      rw [← schurMap_tensor A u t'.1, ← hYT u t'.1]
      rfl
    have e : ∑ t : SS lam r, schurMap K lam r u t.1 * ∑ t', sig K A t t' * Cmat K t' w =
        ∑ t' : SS lam r, (Hmat (lam := lam) A * schurMap K lam r) u t'.1 * Cmat K t' w := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro t' _
      rw [← h2 t', Finset.sum_mul]
      apply sum_congr rfl
      intro t _
      ring
    rw [e, schurMap_tensor A u w]
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro u' _
    rw [factor_K hlam K u' w, Finset.mul_sum]
    apply sum_congr rfl
    intro t' _
    ring
  have := congrFun (Ycol_inj K D hzero) t
  simp only [hD, Pi.zero_apply, sub_eq_zero] at this
  exact this

theorem sig_one (K : Type) [CommRing K] : sig (lam := lam) (r := r) K 1 = 1 := by
  classical
  ext t t'
  simp only [sig, Matrix.of_apply, tensor_one]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
  rw [Cmat_ss, Matrix.one_apply]

theorem sig_apply (K : Type) [CommRing K] (A : Matrix (Fin r) (Fin r) K) (t t' : SS lam r) :
    sig K A t t' = ∑ w, Cmat K t w * tensor lam A w t'.1 := rfl

theorem sig_mul (hlam : Antitone lam) (K : Type) [CommRing K] (A B : Matrix (Fin r) (Fin r) K) :
    sig (lam := lam) K A * sig (lam := lam) K B = sig (lam := lam) K (A * B) := by
  ext t t''
  rw [Matrix.mul_apply]
  symm
  calc sig (lam := lam) K (A * B) t t''
      = ∑ v, (∑ w, Cmat K t w * tensor lam A w v) * tensor lam B v t''.1 := by
        rw [sig_apply]
        simp only [tensor_mul, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply sum_congr rfl; intro v _; apply sum_congr rfl; intro w _; ring
    _ = ∑ v, (∑ t', sig K A t t' * Cmat K t' v) * tensor lam B v t''.1 := by
        simp only [CT hlam K A t]
    _ = ∑ t', sig K A t t' * ∑ v, Cmat K t' v * tensor lam B v t''.1 := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply sum_congr rfl; intro t' _; apply sum_congr rfl; intro v _; ring
    _ = ∑ t', sig K A t t' * sig K B t' t'' := rfl

/-- the determinant of the induced action -/
noncomputable def chi (hlam : Antitone lam) (K : Type) [CommRing K] :
    Matrix (Fin r) (Fin r) K →* K where
  toFun A := (sig (lam := lam) K A).det
  map_one' := by rw [sig_one, Matrix.det_one]
  map_mul' A B := by rw [← sig_mul hlam, Matrix.det_mul]

theorem chi_apply (hlam : Antitone lam) (K : Type) [CommRing K] (A : Matrix (Fin r) (Fin r) K) :
    chi hlam K A = (sig (lam := lam) K A).det := rfl

/-- number of occurrences of a letter in all semistandard words -/
def Nn (lam : Fin s → ℕ) (r : ℕ) (a : Fin r) : ℕ :=
  ∑ t : SS lam r, (univ.filter (fun b => t.1 b = a)).card

theorem chi_diag (hlam : Antitone lam) (K : Type) [CommRing K] (d : Fin r → K) :
    chi hlam K (diagonal d) = ∏ a, d a ^ Nn lam r a := by
  classical
  rw [chi_apply]
  have : sig (lam := lam) K (diagonal d) = diagonal (fun t : SS lam r => ∏ b, d (t.1 b)) := by
    ext t t'
    simp only [sig, Matrix.of_apply, tensor_diag]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]
    rw [Cmat_ss, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; ring
    · ring
  rw [this, Matrix.det_diagonal]
  have e1 : ∀ t : SS lam r, ∏ b, d (t.1 b) = ∏ a, d a ^ (univ.filter (fun b => t.1 b = a)).card := by
    intro t
    rw [← Finset.prod_fiberwise_of_maps_to (g := t.1) (t := univ) (fun _ _ => mem_univ _)]
    apply prod_congr rfl
    intro a _
    rw [Finset.prod_congr rfl (fun b hb => by rw [(mem_filter.mp hb).2]), prod_const]
  simp only [e1]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro a _
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

theorem Nn_const (hlam : Antitone lam) (a a' : Fin r) : Nn lam r a = Nn lam r a' := by
  classical
  set τ := swap a a' with hτ
  let P : Matrix (Fin r) (Fin r) ℚ := Matrix.of fun i j => if τ i = j then 1 else 0
  have hPP : P * P = 1 := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (τ i)]
    · simp only [P, Matrix.of_apply, Matrix.one_apply, hτ, swap_apply_self, if_true, one_mul]
    · intro k _ hk
      simp only [P, Matrix.of_apply]
      rw [if_neg (Ne.symm hk), zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have hχP : chi hlam ℚ P * chi hlam ℚ P = 1 := by
    rw [← map_mul, hPP, map_one]
  have hcomm : ∀ d : Fin r → ℚ, P * diagonal d = diagonal (d ∘ τ) * P := by
    intro d
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [P, Matrix.of_apply, Function.comp_apply]
    split_ifs with h
    · subst h; ring
    · ring
  have hinv : ∀ d : Fin r → ℚ, chi hlam ℚ (diagonal d) = chi hlam ℚ (diagonal (d ∘ τ)) := by
    intro d
    have h := congrArg (chi hlam ℚ) (hcomm d)
    rw [map_mul, map_mul] at h
    have hP0 : chi hlam ℚ P ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hχP; exact zero_ne_one hχP
    exact mul_left_cancel₀ hP0 (h.trans (mul_comm _ _))
  have h2 := hinv (fun x => if x = a then 2 else 1)
  rw [chi_diag, chi_diag] at h2
  have l1 : ∏ x, (if x = a then (2 : ℚ) else 1) ^ Nn lam r x = 2 ^ Nn lam r a := by
    rw [Finset.prod_congr rfl (fun x _ => ite_pow (x = a) 2 1 (Nn lam r x))]
    simp
  have l2 : ∏ x, ((fun x => if x = a then (2 : ℚ) else 1) ∘ τ) x ^ Nn lam r x = 2 ^ Nn lam r a' := by
    have : ∀ x, ((fun x => if x = a then (2 : ℚ) else 1) ∘ τ) x = if x = a' then 2 else 1 := by
      intro x
      simp only [Function.comp_apply, hτ]
      by_cases hx : x = a'
      · subst hx; simp
      · rw [if_neg hx]
        rw [if_neg]
        intro h
        apply hx
        have := congrArg τ h
        rw [hτ, swap_apply_self, swap_apply_left] at this
        exact this
    simp only [this]
    rw [Finset.prod_congr rfl (fun x _ => ite_pow (x = a') 2 1 (Nn lam r x))]
    simp
  rw [l1, l2] at h2
  have : ((2 ^ Nn lam r a : ℕ) : ℚ) = ((2 ^ Nn lam r a' : ℕ) : ℚ) := by push_cast; exact h2
  exact Nat.pow_right_injective (le_refl 2) (Nat.cast_injective this)

end OMA.P_mo_459941

namespace OMA.P_mo_459941

open OMA.S_mo_459941 Finset Equiv

variable {s r : ℕ}

/-- for a monotone map, `F j < a` iff `j` lies below the number of values `< a` -/
theorem mono_lt_iff {m n : ℕ} (F : Fin m → Fin n) (hF : Monotone F) (j : Fin m) (a : Fin n) :
    F j < a ↔ j.val < (univ.filter (fun j' => F j' < a)).card := by
  classical
  constructor
  · intro hj
    have hsub : Iic j ⊆ univ.filter (fun j' => F j' < a) := by
      intro j' hj'
      simp only [mem_filter, mem_univ, true_and]
      exact lt_of_le_of_lt (hF (mem_Iic.mp hj')) hj
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hj
    by_contra hc
    rw [not_lt] at hc
    have hsub : univ.filter (fun j' => F j' < a) ⊆ Iio j := by
      intro j' hj'
      simp only [mem_filter, mem_univ, true_and] at hj'
      rw [mem_Iio]
      by_contra h'
      rw [not_lt] at h'
      exact absurd (lt_of_lt_of_le hj' (le_trans hc (hF h'))) (lt_irrefl _)
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

theorem card_filter_val_lt {n m : ℕ} (h : m ≤ n) :
    (univ.filter (fun j : Fin n => j.val < m)).card = m := by
  have : (univ.filter (fun j : Fin n => j.val < m)).map Fin.valEmbedding = range m := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hx; exact ⟨⟨x, by omega⟩, hx, rfl⟩
  rw [← card_map, this, card_range]

def lamNext (lam : Fin s → ℕ) (i : Fin s) : ℕ :=
  if h : i.val + 1 < s then lam ⟨i.val + 1, h⟩ else 0

/-- shapes obtained by removing a horizontal strip -/
def strip (lam : Fin s → ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset (fun i => Icc (lamNext lam i) (lam i))

theorem mem_strip {lam μ : Fin s → ℕ} :
    μ ∈ strip lam ↔ ∀ i, lamNext lam i ≤ μ i ∧ μ i ≤ lam i := by
  simp [strip, Fintype.mem_piFinset]

theorem lamNext_le {lam : Fin s → ℕ} (hlam : Antitone lam) (i i' : Fin s) (h : i < i') :
    lam i' ≤ lamNext lam i := by
  simp only [lamNext]
  have : i.val + 1 < s := by have := i'.isLt; have : i.val < i'.val := h; omega
  rw [dif_pos this]
  exact hlam (show (⟨i.val + 1, this⟩ : Fin s) ≤ i' from by
    show i.val + 1 ≤ i'.val; have : i.val < i'.val := h; omega)

theorem antitone_of_strip {lam μ : Fin s → ℕ} (hlam : Antitone lam) (hμ : μ ∈ strip lam) :
    Antitone μ := by
  rw [mem_strip] at hμ
  intro i i' h
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · exact le_trans (hμ i').2 (le_trans (lamNext_le hlam i i' h) (hμ i).1)

/-- number of entries below the largest letter in row `i` -/
def lowCount {lam : Fin s → ℕ} (t : Word lam (r + 1)) (i : Fin s) : ℕ :=
  (univ.filter (fun j : Fin (lam i) => t ⟨i, j⟩ < Fin.last r)).card

theorem low_iff {lam : Fin s → ℕ} (t : Word lam (r + 1)) (ht : IsSSYT t) (i : Fin s)
    (j : Fin (lam i)) : (t ⟨i, j⟩).val < r ↔ j.val < lowCount t i := by
  have := mono_lt_iff (fun j => t ⟨i, j⟩) (fun j j' hjj => ht.1 ⟨i, j⟩ ⟨i, j'⟩ rfl hjj) j
    (Fin.last r)
  rw [show lowCount t i = (univ.filter (fun j' : Fin (lam i) => t ⟨i, j'⟩ < Fin.last r)).card
    from rfl, ← this, Fin.lt_iff_val_lt_val, Fin.val_last]

theorem card_SS_succ {lam : Fin s → ℕ} (hlam : Antitone lam) :
    Fintype.card (SS lam (r + 1)) = ∑ μ ∈ strip lam, Fintype.card (SS μ r) := by
  classical
  let F : SS lam (r + 1) → (Fin s → ℕ) := fun t i => lowCount t.1 i
  have hF : ∀ t ∈ (univ : Finset (SS lam (r + 1))), F t ∈ strip lam := by
    intro t _
    rw [mem_strip]
    intro i
    constructor
    · simp only [lamNext, F]
      split_ifs with h
      · let i1 : Fin s := ⟨i.val + 1, h⟩
        have hsub : univ.filter (fun j : Fin (lam i) => j.val < lam i1) ⊆
            univ.filter (fun j : Fin (lam i) => t.1 ⟨i, j⟩ < Fin.last r) := by
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          have hlt : t.1 ⟨i, j⟩ < t.1 ⟨i1, ⟨j.val, hj⟩⟩ :=
            t.2.2 ⟨i, j⟩ ⟨i1, ⟨j.val, hj⟩⟩ rfl (show i.val < i.val + 1 by omega)
          exact lt_of_lt_of_le hlt (Fin.le_last _)
        have := card_le_card hsub
        rw [card_filter_val_lt (hlam (show i ≤ i1 from by show i.val ≤ i.val + 1; omega))] at this
        exact this
      · exact Nat.zero_le _
    · simp only [F, lowCount]
      exact le_trans (card_le_univ _) (by simp)
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hF]
  apply sum_congr rfl
  intro μ hμ
  have hμ' := mem_strip.mp hμ
  have hle : ∀ i, μ i ≤ lam i := fun i => (hμ' i).2
  have hμa : Antitone μ := antitone_of_strip hlam hμ
  rw [← Finset.card_univ (α := SS μ r)]
  refine Finset.card_bij' (fun t ht => (⟨fun b => ⟨(t.1 ⟨b.1, ⟨b.2.val,
      lt_of_lt_of_le b.2.isLt (hle b.1)⟩⟩).val, by
        have ht' : F t = μ := (mem_filter.mp ht).2
        have hc : lowCount t.1 b.1 = μ b.1 := congrFun ht' b.1
        rw [low_iff t.1 t.2, hc]
        exact b.2.isLt⟩, ?_⟩ : SS μ r))
    (fun v _ => (⟨fun b => if h : b.2.val < μ b.1 then (v.1 ⟨b.1, ⟨b.2.val, h⟩⟩).castSucc
      else Fin.last r, ?_⟩ : SS lam (r + 1))) ?_ ?_ ?_ ?_
  · -- the restriction is semistandard
    constructor
    · intro b b' h1 h2
      have := t.2.1 ⟨b.1, ⟨b.2.val, lt_of_lt_of_le b.2.isLt (hle b.1)⟩⟩
        ⟨b'.1, ⟨b'.2.val, lt_of_lt_of_le b'.2.isLt (hle b'.1)⟩⟩ h1 h2
      exact this
    · intro b b' h1 h2
      have := t.2.2 ⟨b.1, ⟨b.2.val, lt_of_lt_of_le b.2.isLt (hle b.1)⟩⟩
        ⟨b'.1, ⟨b'.2.val, lt_of_lt_of_le b'.2.isLt (hle b'.1)⟩⟩ h1 h2
      exact this
  · -- the extension is semistandard
    constructor
    · intro b b' h1 h2
      simp only
      split_ifs with ha hb hb
      · rw [Fin.castSucc_le_castSucc_iff]
        exact v.2.1 ⟨b.1, ⟨b.2.val, ha⟩⟩ ⟨b'.1, ⟨b'.2.val, hb⟩⟩ h1 h2
      · exact Fin.le_last _
      · exfalso
        have e : μ b.1 = μ b'.1 := congrArg μ h1
        omega
      · exact le_refl _
    · intro b b' h1 h2
      simp only
      have hb'lt : b'.2.val < lam b'.1 := b'.2.isLt
      have hbi : μ b'.1 ≤ μ b.1 := hμa (le_of_lt h2)
      have hbb : b.2.val < μ b.1 := by
        rw [h1]
        calc b'.2.val < lam b'.1 := hb'lt
          _ ≤ lamNext lam b.1 := lamNext_le hlam b.1 b'.1 h2
          _ ≤ μ b.1 := (hμ' b.1).1
      rw [dif_pos hbb]
      split_ifs with hb
      · rw [Fin.castSucc_lt_castSucc_iff]
        exact v.2.2 ⟨b.1, ⟨b.2.val, hbb⟩⟩ ⟨b'.1, ⟨b'.2.val, hb⟩⟩ h1 h2
      · exact Fin.castSucc_lt_last _
  · -- the restriction lands in the right fibre (trivial target)
    intro t ht
    exact mem_univ _
  · intro v _
    simp only [mem_filter, mem_univ, true_and]
    funext i
    simp only [F, lowCount]
    have : univ.filter (fun j : Fin (lam i) =>
        (if h : j.val < μ i then (v.1 ⟨i, ⟨j.val, h⟩⟩).castSucc else Fin.last r) < Fin.last r) =
        univ.filter (fun j : Fin (lam i) => j.val < μ i) := by
      ext j
      simp only [mem_filter, mem_univ, true_and]
      split_ifs with h
      · simp [h, Fin.castSucc_lt_last]
      · simp [h]
    rw [this, card_filter_val_lt (hle i)]
  · intro t ht
    have ht' : F t = μ := (mem_filter.mp ht).2
    apply Subtype.ext
    funext b
    simp only
    split_ifs with h
    · apply Fin.ext; simp
    · have hc : lowCount t.1 b.1 = μ b.1 := congrFun ht' b.1
      have h2 : ¬ (t.1 b).val < r := by
        intro h'
        have := (low_iff t.1 t.2 b.1 b.2).mp h'
        rw [hc] at this
        exact h this
      apply Fin.ext
      rw [Fin.val_last]
      have := (t.1 b).isLt
      omega
  · intro v _
    apply Subtype.ext
    funext b
    simp only [dif_pos b.2.isLt]
    rfl

theorem card_SS_zero {lam : Fin s → ℕ} :
    Fintype.card (SS lam 0) = if ∀ i, lam i = 0 then 1 else 0 := by
  classical
  split_ifs with h
  · haveI : IsEmpty (Box lam) := ⟨fun b => by have := b.2.isLt; have h0 := h b.1; omega⟩
    have hss : IsSSYT (fun b : Box lam => (isEmptyElim b : Fin 0)) :=
      ⟨fun b => isEmptyElim b, fun b => isEmptyElim b⟩
    haveI : Unique (SS lam 0) := ⟨⟨⟨_, hss⟩⟩, fun t => Subtype.ext (funext fun b => isEmptyElim b)⟩
    exact Fintype.card_unique
  · obtain ⟨i, hi⟩ : ∃ i, lam i ≠ 0 := by
      by_contra h'
      exact h (fun i => not_not.mp (fun hi => h' ⟨i, hi⟩))
    haveI : IsEmpty (SS lam 0) := ⟨fun t => (t.1 ⟨i, ⟨0, Nat.pos_of_ne_zero hi⟩⟩).elim0⟩
    exact Fintype.card_eq_zero

end OMA.P_mo_459941

namespace OMA.P_mo_459941

open Finset

/-! ## Hook-content products on `ℕ`-indexed shapes and the Weyl product -/

/-- product of differences `∏_{i<j<m} (l i - l j)` -/
def Vl (l : ℕ → ℚ) (m : ℕ) : ℚ := ∏ i ∈ range m, ∏ j ∈ Ico (i + 1) m, (l i - l j)

theorem Vl_zero (l : ℕ → ℚ) : Vl l 0 = 1 := by simp [Vl]

theorem Vl_succ (l : ℕ → ℚ) (m : ℕ) : Vl l (m + 1) = Vl l m * ∏ i ∈ range m, (l i - l m) := by
  simp only [Vl]
  rw [prod_range_succ, Ico_self, prod_empty, mul_one, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [Nat.Ico_succ_right_eq_insert_Ico (by omega), prod_insert (by simp), mul_comm]

theorem Vl_congr (l l' : ℕ → ℚ) (m : ℕ) (h : ∀ i < m, l i = l' i) : Vl l m = Vl l' m := by
  simp only [Vl]
  apply prod_congr rfl
  intro i hi
  apply prod_congr rfl
  intro j hj
  rw [mem_range] at hi
  rw [mem_Ico] at hj
  rw [h i hi, h j hj.2]

theorem Vl_add_const (l : ℕ → ℚ) (c : ℚ) (m : ℕ) : Vl (fun i => l i + c) m = Vl l m := by
  simp only [Vl]
  apply prod_congr rfl; intro i _; apply prod_congr rfl; intro j _; ring

/-- `∏_{i<j<m} (j - i)` -/
def sf (m : ℕ) : ℚ := Vl (fun i => -(i : ℚ)) m

theorem prod_sub_eq_factorial (m : ℕ) : ∏ i ∈ range m, ((m : ℚ) - i) = m.factorial := by
  rw [← prod_range_reflect]
  have : ∀ j ∈ range m, ((m : ℚ) - ((m - 1 - j : ℕ) : ℚ)) = ((j + 1 : ℕ) : ℚ) := by
    intro j hj
    rw [mem_range] at hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  rw [prod_congr rfl this, ← Nat.cast_prod, prod_range_add_one_eq_factorial]

theorem sf_succ (m : ℕ) : sf (m + 1) = sf m * m.factorial := by
  rw [sf, Vl_succ, ← sf]
  congr 1
  rw [← prod_sub_eq_factorial]
  apply prod_congr rfl; intro i _; ring

theorem sf_ne_zero (m : ℕ) : sf m ≠ 0 := by
  induction m with
  | zero => simp [sf, Vl]
  | succ m ih => rw [sf_succ]; exact mul_ne_zero ih (by exact_mod_cast m.factorial_ne_zero)

/-- content product of a shape `L` with rows `< S` and `m` letters -/
def CP (L : ℕ → ℕ) (S m : ℕ) : ℚ := ∏ i ∈ range S, ∏ j ∈ range (L i), ((m : ℚ) + j - i)

def hookN (L : ℕ → ℕ) (S i j : ℕ) : ℕ :=
  (L i - j) + ((range S).filter (fun i' => i < i' ∧ j < L i')).card

/-- hook product -/
def HP (L : ℕ → ℕ) (S : ℕ) : ℚ := ∏ i ∈ range S, ∏ j ∈ range (L i), (hookN L S i j : ℚ)

theorem HP_ne_zero (L : ℕ → ℕ) (S : ℕ) : HP L S ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i _
  apply prod_ne_zero_iff.mpr
  intro j hj
  rw [mem_range] at hj
  have : 0 < hookN L S i j := by simp only [hookN]; omega
  exact_mod_cast this.ne'

def ell (L : ℕ → ℕ) (m : ℕ) : ℕ → ℚ := fun i => (L i : ℚ) + m - 1 - i

theorem prod_range_extend (F : ℕ → ℚ) (a b : ℕ) (hab : a ≤ b) (h : ∀ i, a ≤ i → i < b → F i = 1) :
    ∏ i ∈ range b, F i = ∏ i ∈ range a, F i := by
  symm
  apply prod_subset (Finset.range_mono hab)
  intro i hi hni
  rw [mem_range] at hi hni
  exact h i (by omega) hi

/-- rows beyond the support do not change the content product -/
theorem CP_eq_range (L : ℕ → ℕ) (S m T : ℕ) (hS : ∀ i, S ≤ i → L i = 0)
    (hT : ∀ i, T ≤ i → L i = 0) :
    CP L S m = ∏ i ∈ range T, ∏ j ∈ range (L i), ((m : ℚ) + j - i) := by
  simp only [CP]
  rw [← prod_range_extend _ S (S + T) (by omega), prod_range_extend _ T (S + T) (by omega)]
  · intro i h1 _
    rw [hT i h1, range_zero, prod_empty]
  · intro i h1 _
    rw [hS i h1, range_zero, prod_empty]

theorem HP_eq_range (L : ℕ → ℕ) (S T : ℕ) (hS : ∀ i, S ≤ i → L i = 0)
    (hT : ∀ i, T ≤ i → L i = 0) :
    HP L S = ∏ i ∈ range T, ∏ j ∈ range (L i), (hookN L S i j : ℚ) := by
  simp only [HP]
  rw [← prod_range_extend _ S (S + T) (by omega), prod_range_extend _ T (S + T) (by omega)]
  · intro i h1 _
    rw [hT i h1, range_zero, prod_empty]
  · intro i h1 _
    rw [hS i h1, range_zero, prod_empty]

theorem telescope (a : ℚ) (L : ℕ) :
    (∏ j ∈ range L, (a + 1 + j)) * a = (∏ j ∈ range L, (a + j)) * (a + L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [prod_range_succ, prod_range_succ]
    calc (∏ j ∈ range L, (a + 1 + j)) * (a + 1 + L) * a
        = ((∏ j ∈ range L, (a + 1 + j)) * a) * (a + 1 + L) := by ring
      _ = (∏ j ∈ range L, (a + j)) * (a + L) * (a + (L + 1 : ℕ)) := by rw [ih]; push_cast; ring

/-- the Weyl form of the hook-content product -/
theorem W1 (S : ℕ) : ∀ (n : ℕ) (L : ℕ → ℕ), (∑ i ∈ range S, L i) = n → Antitone L →
    (∀ i, S ≤ i → L i = 0) → ∀ m, (∀ i, m ≤ i → L i = 0) →
      CP L S m * sf m = HP L S * Vl (ell L m) m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L hn hL hS
  classical
  have hex : ∃ i, L i = 0 := ⟨S, hS S le_rfl⟩
  set k := Nat.find hex with hk
  have hpos : ∀ i, i < k → 0 < L i := by
    intro i hi
    exact Nat.pos_of_ne_zero (Nat.find_min hex hi)
  have hzero : ∀ i, k ≤ i → L i = 0 := by
    intro i hi
    have := hL hi
    rw [Nat.find_spec hex] at this
    omega
  have hkS : k ≤ S := Nat.find_min' hex (hS S le_rfl)
  -- claim at m = k
  have claimA : CP L S k * sf k = HP L S * Vl (ell L k) k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · have hL0 : ∀ i, L i = 0 := fun i => hzero i (by omega)
      rw [hk0]
      simp [CP, HP, hL0, sf, Vl]
    · set Lb : ℕ → ℕ := fun i => L i - 1 with hLb
      have hLbA : Antitone Lb := fun i j h => Nat.sub_le_sub_right (hL h) 1
      have hLbS : ∀ i, S ≤ i → Lb i = 0 := fun i h => by simp [hLb, hS i h]
      have hLbk : ∀ i, k ≤ i → Lb i = 0 := fun i h => by simp [hLb, hzero i h]
      have hsum : ∑ i ∈ range S, Lb i < n := by
        rw [← hn]
        apply sum_lt_sum
        · intro i _; exact Nat.sub_le _ _
        · exact ⟨0, mem_range.mpr (by omega), by have := hpos 0 hk0; simp only [hLb]; omega⟩
      have IH := ih _ hsum Lb rfl hLbA hLbS (k + 1) (fun i h => hLbk i (by omega))
      have hLi : ∀ i, i < k → L i = Lb i + 1 := by
        intro i h; have := hpos i h; simp only [hLb]; omega
      -- content product
      have hCP : CP L S k = (k.factorial : ℚ) * CP Lb S (k + 1) := by
        rw [CP_eq_range L S k k hS hzero, CP_eq_range Lb S (k + 1) k hLbS hLbk,
          ← prod_sub_eq_factorial k, ← prod_mul_distrib]
        apply prod_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [hLi i hi, prod_range_succ', mul_comm]
        push_cast
        congr 1
        · ring
        · apply prod_congr rfl; intro j _; ring
      -- hook product
      have hHP : HP L S = (∏ i ∈ range k, ell L k i) * HP Lb S := by
        rw [HP_eq_range L S k hS hzero, HP_eq_range Lb S k hLbS hLbk, ← prod_mul_distrib]
        apply prod_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [hLi i hi, prod_range_succ', mul_comm]
        congr 1
        · -- the first column
          have hf : (range S).filter (fun i' => i < i' ∧ 0 < L i') = Ioo i k := by
            ext i'
            simp only [mem_filter, mem_range, mem_Ioo]
            constructor
            · rintro ⟨_, h1, h2⟩
              refine ⟨h1, ?_⟩
              by_contra h3
              rw [hzero i' (by omega)] at h2
              exact lt_irrefl _ h2
            · rintro ⟨h1, h2⟩
              exact ⟨by omega, h1, hpos i' h2⟩
          simp only [hookN, Nat.sub_zero, hf, Nat.card_Ioo, ell]
          rw [Nat.cast_add, Nat.cast_sub (show 1 ≤ k - i by omega), Nat.cast_sub (le_of_lt hi)]
          push_cast
          ring
        · apply prod_congr rfl
          intro j _
          congr 1
          simp only [hookN]
          have hf : (range S).filter (fun i' => i < i' ∧ j + 1 < L i') =
              (range S).filter (fun i' => i < i' ∧ j < Lb i') := by
            ext i'
            simp only [mem_filter, mem_range, hLb]
            omega
          rw [hf]
          congr 1
          simp only [hLb]
          omega
      -- the Weyl product
      have hV : Vl (ell Lb (k + 1)) (k + 1) = Vl (ell L k) k * ∏ i ∈ range k, ell L k i := by
        rw [Vl_succ]
        have e1 : ∀ i < k, ell Lb (k + 1) i = ell L k i := by
          intro i hi
          simp only [ell, hLb]
          rw [Nat.cast_sub (by have := hpos i hi; omega)]
          push_cast; ring
        have e2 : ell Lb (k + 1) k = 0 := by
          simp only [ell, hLbk k le_rfl]; push_cast; ring
        rw [Vl_congr _ _ k e1]
        congr 1
        apply prod_congr rfl
        intro i hi
        rw [mem_range] at hi
        rw [e1 i hi, e2, sub_zero]
      rw [hCP, hHP]
      calc (k.factorial : ℚ) * CP Lb S (k + 1) * sf k = CP Lb S (k + 1) * sf (k + 1) := by
            rw [sf_succ]; ring
        _ = HP Lb S * Vl (ell Lb (k + 1)) (k + 1) := IH
        _ = (∏ i ∈ range k, ell L k i) * HP Lb S * Vl (ell L k) k := by rw [hV]; ring
  -- claim for m ≥ k
  have claimB : ∀ d, CP L S (k + d) * sf (k + d) = HP L S * Vl (ell L (k + d)) (k + d) := by
    intro d
    induction d with
    | zero => simpa using claimA
    | succ d ihd =>
      have hmz : ∀ i, k + d ≤ i → L i = 0 := fun i h => hzero i (by omega)
      rw [show k + (d + 1) = (k + d) + 1 by omega]
      generalize hm : k + d = m at ihd hmz ⊢
      have hc : CP L S (m + 1) * (m.factorial : ℚ) =
          CP L S m * ∏ i ∈ range m, ((m : ℚ) - i + L i) := by
        rw [CP_eq_range L S (m + 1) m hS hmz, CP_eq_range L S m m hS hmz,
          ← prod_sub_eq_factorial m, ← prod_mul_distrib, ← prod_mul_distrib]
        apply prod_congr rfl
        intro i _
        have := telescope ((m : ℚ) - i) (L i)
        push_cast
        calc (∏ j ∈ range (L i), ((m : ℚ) + 1 + j - i)) * ((m : ℚ) - i)
            = (∏ j ∈ range (L i), ((m : ℚ) - i + 1 + j)) * ((m : ℚ) - i) := by
              congr 1; apply prod_congr rfl; intro j _; ring
          _ = (∏ j ∈ range (L i), ((m : ℚ) - i + j)) * ((m : ℚ) - i + L i) := this
          _ = (∏ j ∈ range (L i), ((m : ℚ) + j - i)) * ((m : ℚ) - i + L i) := by
              congr 1; apply prod_congr rfl; intro j _; ring
      have hV : Vl (ell L (m + 1)) (m + 1) =
          Vl (ell L m) m * ∏ i ∈ range m, ((m : ℚ) - i + L i) := by
        rw [Vl_succ]
        have e1 : Vl (ell L (m + 1)) m = Vl (ell L m) m := by
          rw [← Vl_add_const (ell L m) 1 m]
          apply Vl_congr
          intro i _
          simp only [ell]; push_cast; ring
        rw [e1]
        congr 1
        apply prod_congr rfl
        intro i _
        simp only [ell, hmz m le_rfl]; push_cast; ring
      have hf : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
      apply mul_right_cancel₀ hf
      calc CP L S (m + 1) * sf (m + 1) * m.factorial
          = (CP L S (m + 1) * m.factorial) * sf (m + 1) := by ring
        _ = CP L S m * (∏ i ∈ range m, ((m : ℚ) - i + L i)) * (sf m * m.factorial) := by
            rw [hc, sf_succ]
        _ = (CP L S m * sf m) * (∏ i ∈ range m, ((m : ℚ) - i + L i)) * m.factorial := by ring
        _ = HP L S * Vl (ell L (m + 1)) (m + 1) * m.factorial := by rw [ihd, hV]; ring
  intro m hm
  have hkm : k ≤ m := by
    by_contra h
    have := hpos m (by omega)
    rw [hm m le_rfl] at this
    exact lt_irrefl _ this
  have := claimB (m - k)
  rwa [show k + (m - k) = m by omega] at this

end OMA.P_mo_459941

namespace OMA.P_mo_459941

open Finset Matrix

/-! ## Summing Vandermonde determinants over a box (Gelfand–Tsetlin branching) -/

theorem sum_descFactorial (j β : ℕ) :
    (j + 1) * ∑ c ∈ range β, c.descFactorial j = β.descFactorial (j + 1) := by
  induction β with
  | zero => simp
  | succ β ih =>
    rw [sum_range_succ, mul_add, ih, Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
    rcases le_or_gt j β with h | h
    · have : β - j + (j + 1) = β + 1 := by omega
      calc (β - j) * β.descFactorial j + (j + 1) * β.descFactorial j
          = (β - j + (j + 1)) * β.descFactorial j := by ring
        _ = (β + 1) * β.descFactorial j := by rw [this]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; ring

theorem sum_Ico_descFactorial (j α β : ℕ) (h : α ≤ β) :
    ∑ c ∈ Ico α β, ((c.descFactorial j : ℕ) : ℚ) =
      (β.descFactorial (j + 1) : ℚ) / (j + 1) - (α.descFactorial (j + 1) : ℚ) / (j + 1) := by
  have e : ∀ x : ℕ, ((x.descFactorial (j + 1) : ℕ) : ℚ) / (j + 1) =
      ∑ c ∈ range x, ((c.descFactorial j : ℕ) : ℚ) := by
    intro x
    rw [← sum_descFactorial j x]
    push_cast
    field_simp
  rw [e, e, ← Finset.sum_range_add_sum_Ico _ h]
  ring

theorem det_vandermonde_eq_descFactorial {n : ℕ} (y : Fin n → ℕ) :
    (vandermonde (fun k => (y k : ℚ))).det =
      (Matrix.of fun i j : Fin n => ((y i).descFactorial j : ℚ)).det := by
  rw [det_eval_matrixOfPolynomials_eq_det_vandermonde (fun k => (y k : ℚ))
    (fun j => descPochhammer ℚ j) (fun j => descPochhammer_natDegree ℚ j)
    (fun j => monic_descPochhammer ℚ j)]
  congr 1
  ext i j
  simp [descPochhammer_eval_eq_descFactorial]

/-- the Vandermonde sum over the Gelfand–Tsetlin box -/
theorem VS (n : ℕ) (a : Fin (n + 1) → ℕ) (ha : StrictMono a) :
    ∑ y ∈ Fintype.piFinset (fun k : Fin n => Ico (a k.castSucc) (a k.succ)),
      (vandermonde (fun k => (y k : ℚ))).det =
        (vandermonde (fun k => (a k : ℚ))).det / n.factorial := by
  classical
  -- step 1 and 2: multilinearity in the rows
  have h12 : ∑ y ∈ Fintype.piFinset (fun k : Fin n => Ico (a k.castSucc) (a k.succ)),
      (vandermonde (fun k => (y k : ℚ))).det =
      (Matrix.of fun i j : Fin n =>
        ∑ c ∈ Ico (a i.castSucc) (a i.succ), ((c.descFactorial j : ℕ) : ℚ)).det := by
    simp only [det_vandermonde_eq_descFactorial]
    have := (Matrix.detRowAlternating (n := Fin n) (R := ℚ)).toMultilinearMap.map_sum_finset
      (fun (i : Fin n) (c : ℕ) => fun j : Fin n => ((c.descFactorial j : ℕ) : ℚ))
      (fun i => Ico (a i.castSucc) (a i.succ))
    symm
    convert this using 1
    · congr 1
      ext i j
      simp [Finset.sum_apply]
    · rfl
  rw [h12]
  -- step 3: the entries are differences
  set Q : ℕ → ℕ → ℚ := fun j x => (x.descFactorial (j + 1) : ℚ) / (j + 1) with hQ
  have h3 : (Matrix.of fun i j : Fin n =>
      ∑ c ∈ Ico (a i.castSucc) (a i.succ), ((c.descFactorial j : ℕ) : ℚ)) =
      Matrix.of fun i j : Fin n => Q j (a i.succ) - Q j (a i.castSucc) := by
    ext i j
    simp only [Matrix.of_apply, hQ]
    exact sum_Ico_descFactorial j _ _ (le_of_lt (ha Fin.castSucc_lt_succ))
  rw [h3]
  -- step 4: bordered determinant
  set c : Fin (n + 1) → ℚ := fun j => if j = 0 then 1 else 1 / (j.val : ℚ) with hc
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => ((a i).descFactorial j : ℚ) with hM
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ := M * diagonal c with hB
  have hB0 : ∀ i, B i 0 = 1 := by
    intro i
    simp [hB, hM, hc, Matrix.mul_diagonal]
  have hBs : ∀ i (j : Fin n), B i j.succ = Q j (a i) := by
    intro i j
    simp only [hB, hM, hc, Matrix.mul_diagonal, Matrix.of_apply, hQ, Fin.succ_ne_zero, if_false,
      Fin.val_succ]
    push_cast
    ring
  set Lm : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i k => if k = i then 1 else if k.val + 1 = i.val then -1 else 0 with hLm
  have hLdet : Lm.det = 1 := by
    rw [Matrix.det_of_lowerTriangular]
    · simp [hLm]
    · intro i k hik
      simp only [hLm, Matrix.of_apply]
      have h1 : k ≠ i := ne_of_gt hik
      have h2 : k.val + 1 ≠ i.val := by have : i.val < k.val := hik; omega
      rw [if_neg h1, if_neg h2]
  have hLB0 : ∀ j, (Lm * B) 0 j = B 0 j := by
    intro j
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [hLm]
    · intro k _ hk
      simp only [hLm, Matrix.of_apply, if_neg hk]
      have : k.val + 1 ≠ (0 : Fin (n + 1)).val := by simp
      rw [if_neg this, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  have hLBs : ∀ (i : Fin n) j, (Lm * B) i.succ j = B i.succ j - B i.castSucc j := by
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_eq_add i.succ i.castSucc
      (ne_of_gt (Fin.castSucc_lt_succ (i := i)))]
    · have e1 : Lm i.succ i.succ = 1 := by simp [hLm]
      have e2 : Lm i.succ i.castSucc = -1 := by
        simp only [hLm, Matrix.of_apply]
        rw [if_neg (ne_of_lt (Fin.castSucc_lt_succ (i := i))), if_pos (by simp)]
      rw [e1, e2]; ring
    · rintro k ⟨h1, h2⟩
      simp only [hLm, Matrix.of_apply, if_neg h1]
      have : k.val + 1 ≠ i.succ.val := by
        intro h
        apply h2
        apply Fin.ext
        simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢
        omega
      rw [if_neg this, zero_mul]
  have hdetB : B.det = (Matrix.of fun i j : Fin n => Q j (a i.succ) - Q j (a i.castSucc)).det := by
    rw [← one_mul B.det, ← hLdet, ← Matrix.det_mul, Matrix.det_succ_column_zero,
      Fin.sum_univ_succ]
    have hrest : ∀ i : Fin n, (Lm * B) i.succ 0 = 0 := by
      intro i; rw [hLBs, hB0, hB0, sub_self]
    simp only [hrest, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero,
      one_mul, hLB0, hB0]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.of_apply, hLBs, hBs]
  -- step 5
  have hdetM : B.det = (vandermonde (fun k => (a k : ℚ))).det / n.factorial := by
    rw [hB, Matrix.det_mul, Matrix.det_diagonal, hM, ← det_vandermonde_eq_descFactorial a,
      Fin.prod_univ_succ]
    have : ∏ j : Fin n, c j.succ = 1 / (n.factorial : ℚ) := by
      simp only [hc, Fin.succ_ne_zero, if_false, Fin.val_succ]
      rw [Fin.prod_univ_eq_prod_range (fun j => 1 / ((j + 1 : ℕ) : ℚ)) n]
      rw [prod_div_distrib, prod_const_one, ← Nat.cast_prod, prod_range_add_one_eq_factorial]
    rw [this]
    simp [hc]
    ring
  rw [← hdetB, hdetM]

/-- the product of differences as a Vandermonde determinant -/
theorem Vl_eq_det (l : ℕ → ℚ) (m : ℕ) :
    Vl l m = (vandermonde (fun k : Fin m => l (m - 1 - k))).det := by
  rw [det_vandermonde]
  have h2 : ∀ m : ℕ, Vl l m = ∏ b ∈ range m, ∏ a ∈ range b, (l a - l b) := by
    intro m
    induction m with
    | zero => simp [Vl]
    | succ m ih => rw [Vl_succ, ih, prod_range_succ (fun b => ∏ a ∈ range b, (l a - l b))]
  rw [h2, ← Fin.prod_univ_eq_prod_range (fun b => ∏ a ∈ range b, (l a - l b)) m]
  rw [← Fintype.prod_equiv Fin.revPerm (fun b : Fin m => ∏ j ∈ Ioi (Fin.rev b),
      (l (m - 1 - (j : ℕ)) - l (m - 1 - ((Fin.rev b : Fin m) : ℕ))))
    (fun i : Fin m => ∏ j ∈ Ioi i, (l (m - 1 - (j : ℕ)) - l (m - 1 - (i : ℕ)))) (fun _ => rfl)]
  apply Fintype.prod_congr
  intro b
  symm
  refine Finset.prod_bij' (fun a _ => ((Fin.rev a : Fin m) : ℕ))
    (fun a' ha' => Fin.rev (⟨a', by have := b.isLt; simp only [mem_range] at ha'; omega⟩ : Fin m))
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_Ioi, Fin.lt_iff_val_lt_val, Fin.val_rev] at ha
    simp only [mem_range, Fin.val_rev]
    omega
  · intro a' ha'
    simp only [mem_range] at ha'
    simp only [mem_Ioi, Fin.lt_iff_val_lt_val, Fin.val_rev]
    omega
  · intro a _
    apply Fin.ext
    simp only [Fin.val_rev]
    have := a.isLt
    omega
  · intro a' _
    simp [Fin.val_rev]
  · intro a _
    simp only [Fin.val_rev]
    have hb := b.isLt
    have ha := a.isLt
    congr 2
    · omega
    · omega

end OMA.P_mo_459941

namespace OMA.P_mo_459941

open OMA.S_mo_459941 Finset Matrix

variable {s r : ℕ}

/-- a shape on `Fin s` as a function on `ℕ` -/
def Lext (lam : Fin s → ℕ) : ℕ → ℕ := fun i => if h : i < s then lam ⟨i, h⟩ else 0

theorem Lext_fin (lam : Fin s → ℕ) (i : Fin s) : Lext lam i.val = lam i := by
  simp [Lext]

theorem Lext_ge (lam : Fin s → ℕ) (i : ℕ) (h : s ≤ i) : Lext lam i = 0 := by
  simp only [Lext]; rw [dif_neg (by omega)]

theorem Lext_antitone {lam : Fin s → ℕ} (hlam : Antitone lam) : Antitone (Lext lam) := by
  intro i j hij
  simp only [Lext]
  split_ifs with h1 h2 h2
  · exact hlam (show (⟨i, h2⟩ : Fin s) ≤ ⟨j, h1⟩ from hij)
  · omega
  · exact Nat.zero_le _
  · exact le_refl _

theorem lamNext_eq (lam : Fin s → ℕ) (i : Fin s) : lamNext lam i = Lext lam (i.val + 1) := by
  simp only [lamNext, Lext]

theorem box_prod (lam : Fin s → ℕ) (f : ℕ → ℕ → ℚ) :
    ∏ b : Box lam, f b.1.val b.2.val = ∏ i ∈ range s, ∏ j ∈ range (Lext lam i), f i j := by
  rw [Fintype.prod_sigma, ← Fin.prod_univ_eq_prod_range (fun i => ∏ j ∈ range (Lext lam i), f i j) s]
  apply Fintype.prod_congr
  intro i
  rw [Lext_fin, ← Fin.prod_univ_eq_prod_range (fun j => f i.val j) (lam i)]

theorem hook_eq (lam : Fin s → ℕ) (b : Box lam) :
    hook lam b = hookN (Lext lam) s b.1.val b.2.val := by
  simp only [hook, hookN, Lext_fin]
  congr 1
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨i.isLt, h1, by rw [Lext_fin]; exact h2⟩
  · rintro ⟨hx, h1, h2⟩
    refine ⟨⟨x, hx⟩, ⟨h1, ?_⟩, rfl⟩
    rw [← Lext_fin lam ⟨x, hx⟩]; exact h2

theorem CP_zero_of_row (L : ℕ → ℕ) (S i : ℕ) (hi : i < S) (hL : 0 < L i) : CP L S i = 0 := by
  apply prod_eq_zero (mem_range.mpr hi)
  apply prod_eq_zero (mem_range.mpr hL)
  simp

/-- the Gelfand–Tsetlin branching identity for hook-content quotients -/
theorem HC_rec {lam : Fin s → ℕ} (hlam : Antitone lam) (r : ℕ) :
    CP (Lext lam) s (r + 1) / HP (Lext lam) s =
      ∑ μ ∈ strip lam, CP (Lext μ) s r / HP (Lext μ) s := by
  classical
  set L := Lext lam with hLdef
  have hLA : Antitone L := Lext_antitone hlam
  have hLs : ∀ i, s ≤ i → L i = 0 := fun i h => Lext_ge lam i h
  by_cases hL : L (r + 1) = 0
  · have hLz : ∀ i, r + 1 ≤ i → L i = 0 := by
      intro i h; have := hLA h; rw [hL] at this; omega
    have W := W1 s _ L rfl hLA hLs (r + 1) hLz
    -- the terms of the sum
    have hterm : ∀ μ ∈ strip lam, CP (Lext μ) s r / HP (Lext μ) s =
        if Lext μ r = 0 then Vl (ell (Lext μ) r) r / sf r else 0 := by
      intro μ hμ
      have hμA : Antitone (Lext μ) := Lext_antitone (antitone_of_strip hlam hμ)
      split_ifs with h0
      · have hz : ∀ i, r ≤ i → Lext μ i = 0 := by
          intro i h; have := hμA h; rw [h0] at this; omega
        have W' := W1 s _ (Lext μ) rfl hμA (fun i h => Lext_ge μ i h) r hz
        have hH := HP_ne_zero (Lext μ) s
        have hsf := sf_ne_zero r
        field_simp
        linear_combination W'
      · have hrs : r < s := by
          by_contra h; exact h0 (Lext_ge μ r (by omega))
        rw [CP_zero_of_row _ s r hrs (Nat.pos_of_ne_zero h0), zero_div]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_div]
    -- the Vandermonde sum
    set a : Fin (r + 1) → ℕ := fun k => L (r - k) + k with ha
    have haM : StrictMono a := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro k
      simp only [ha, Fin.coe_castSucc, Fin.val_succ]
      have : L (r - (k + 1)) ≥ L (r - k) := hLA (by omega)
      omega
    have hVS := VS r a haM
    have hVa : Vl (ell L (r + 1)) (r + 1) = (vandermonde (fun k => (a k : ℚ))).det := by
      rw [Vl_eq_det]
      congr 2
      funext k
      simp only [ell, ha]
      have := k.isLt
      rw [show r + 1 - 1 - (k : ℕ) = r - k by omega]
      push_cast [Nat.cast_sub (show (k : ℕ) ≤ r by omega)]
      ring
    have hsum : ∑ μ ∈ (strip lam).filter (fun μ => Lext μ r = 0), Vl (ell (Lext μ) r) r =
        ∑ y ∈ Fintype.piFinset (fun k : Fin r => Ico (a k.castSucc) (a k.succ)),
          (vandermonde (fun k => (y k : ℚ))).det := by
      apply Finset.sum_nbij' (fun μ => fun k : Fin r => Lext μ (r - 1 - k) + k)
        (fun y => fun i : Fin s => if h : i.val < r then y ⟨r - 1 - i.val, by omega⟩ - (r - 1 - i.val)
          else 0)
      · intro μ hμ
        simp only [mem_coe, mem_filter] at hμ
        have hμ' := mem_strip.mp hμ.1
        simp only [mem_coe, Fintype.mem_piFinset, mem_Ico, ha, Fin.coe_castSucc, Fin.val_succ]
        intro k
        have hk := k.isLt
        by_cases hi : r - 1 - k < s
        · have h1 := hμ' ⟨r - 1 - k, hi⟩
          rw [lamNext_eq] at h1
          have e1 : Lext μ (r - 1 - k) = μ ⟨r - 1 - k, hi⟩ := Lext_fin μ ⟨r - 1 - k, hi⟩
          have e2 : Lext lam (r - 1 - k) = lam ⟨r - 1 - k, hi⟩ := Lext_fin lam ⟨r - 1 - k, hi⟩
          simp only at h1
          rw [show r - 1 - (k : ℕ) + 1 = r - k by omega] at h1
          rw [show r - ((k : ℕ) + 1) = r - 1 - k by omega]
          rw [hLdef]
          omega
        · rw [Lext_ge μ _ (by omega), show r - ((k : ℕ) + 1) = r - 1 - k by omega,
            hLs _ (by omega), hLs _ (by omega)]
          omega
      · intro y hy
        simp only [mem_coe, Fintype.mem_piFinset, mem_Ico, ha, Fin.coe_castSucc,
          Fin.val_succ] at hy
        simp only [mem_coe, mem_filter, mem_strip]
        constructor
        · intro i
          rw [lamNext_eq, ← Lext_fin lam i]
          by_cases hir : i.val < r
          · rw [dif_pos hir]
            have h := hy ⟨r - 1 - i.val, by omega⟩
            simp only at h
            rw [show r - (r - 1 - (i : ℕ)) = i + 1 by omega,
              show r - (r - 1 - (i : ℕ) + 1) = i by omega] at h
            rw [hLdef] at h
            omega
          · rw [dif_neg hir]
            have h3 := hLz (i.val + 1) (by omega)
            rw [hLdef] at h3
            exact ⟨by omega, Nat.zero_le _⟩
        · by_cases hrs : r < s
          · have := Lext_fin (fun i : Fin s => if h : i.val < r then
              y ⟨r - 1 - i.val, by omega⟩ - (r - 1 - i.val) else 0) ⟨r, hrs⟩
            simp only at this
            rw [this, dif_neg (lt_irrefl r)]
          · exact Lext_ge _ r (by omega)
      · intro μ hμ
        simp only [mem_coe, mem_filter] at hμ
        have hμA : Antitone μ := antitone_of_strip hlam hμ.1
        funext i
        by_cases hir : i.val < r
        · rw [dif_pos hir]
          simp only
          rw [show r - 1 - (r - 1 - (i : ℕ)) = i by omega, Lext_fin]
          omega
        · rw [dif_neg hir]
          have hrs : r < s := by have := i.isLt; omega
          have h0 : μ ⟨r, hrs⟩ = 0 := by rw [← Lext_fin μ ⟨r, hrs⟩]; exact hμ.2
          have := hμA (show (⟨r, hrs⟩ : Fin s) ≤ i from by show r ≤ i.val; omega)
          omega
      · intro y hy
        simp only [mem_coe, Fintype.mem_piFinset, mem_Ico, ha, Fin.coe_castSucc,
          Fin.val_succ] at hy
        funext k
        have hk := k.isLt
        have h := hy k
        by_cases hi : r - 1 - (k : ℕ) < s
        · have := Lext_fin (fun i : Fin s => if h : i.val < r then
            y ⟨r - 1 - i.val, by omega⟩ - (r - 1 - i.val) else 0) ⟨r - 1 - k, hi⟩
          simp only at this
          rw [this, dif_pos (by omega)]
          have e : (⟨r - 1 - (r - 1 - (k : ℕ)), by omega⟩ : Fin r) = k := by
            apply Fin.ext; simp only; omega
          rw [e]
          rw [show r - 1 - (r - 1 - (k : ℕ)) = k by omega]
          omega
        · rw [Lext_ge _ _ (by omega)]
          rw [show r - ((k : ℕ) + 1) = r - 1 - k by omega, hLs (r - 1 - k) (by omega),
            hLs (r - k) (by omega)] at h
          omega
      · intro μ _
        rw [Vl_eq_det]
        congr 2
        funext k
        simp only [ell]
        have := k.isLt
        push_cast [Nat.cast_sub (show (k : ℕ) ≤ r - 1 by omega), Nat.cast_sub (show 1 ≤ r by omega)]
        ring
    rw [hsum, hVS, ← hVa]
    have hH := HP_ne_zero L s
    have hsf := sf_ne_zero r
    have hfac : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
    rw [sf_succ] at W
    field_simp
    linear_combination W
  · -- a nonzero row at index `r + 1`: both sides vanish
    have hrs : r + 1 < s := by by_contra h; exact hL (hLs _ (by omega))
    rw [CP_zero_of_row L s (r + 1) hrs (Nat.pos_of_ne_zero hL), zero_div]
    symm
    apply Finset.sum_eq_zero
    intro μ hμ
    have hμ' := mem_strip.mp hμ
    have h1 := (hμ' ⟨r, by omega⟩).1
    rw [lamNext_eq] at h1
    have hpos : 0 < Lext μ r := by
      have e : Lext μ r = μ ⟨r, by omega⟩ := Lext_fin μ ⟨r, by omega⟩
      have h2 : Lext lam (r + 1) ≤ μ ⟨r, by omega⟩ := h1
      have h3 : Lext lam (r + 1) ≠ 0 := hL
      rw [e]
      omega
    rw [CP_zero_of_row _ s r (by omega) hpos, zero_div]

/-- the hook-content formula -/
theorem hook_content : ∀ (r : ℕ) (lam : Fin s → ℕ), Antitone lam →
    (Fintype.card (SS lam r) : ℚ) = CP (Lext lam) s r / HP (Lext lam) s := by
  intro r
  induction r with
  | zero =>
    intro lam hlam
    rw [card_SS_zero]
    split_ifs with h
    · have h0 : ∀ i, Lext lam i = 0 := by
        intro i; simp only [Lext]; split_ifs with hi
        · exact h _
        · rfl
      simp [CP, HP, h0]
    · obtain ⟨i, hi⟩ : ∃ i, lam i ≠ 0 := by
        by_contra h'
        exact h (fun i => not_not.mp (fun hi => h' ⟨i, hi⟩))
      have hs : 0 < s := by have := i.isLt; omega
      have h0 : 0 < Lext lam 0 := by
        have e : Lext lam 0 = lam ⟨0, hs⟩ := Lext_fin lam ⟨0, hs⟩
        rw [e]
        have := hlam (show (⟨0, hs⟩ : Fin s) ≤ i from Nat.zero_le _)
        omega
      rw [CP_zero_of_row _ s 0 hs h0, zero_div]
      simp
  | succ r ih =>
    intro lam hlam
    rw [card_SS_succ hlam, Nat.cast_sum, HC_rec hlam r]
    apply Finset.sum_congr rfl
    intro μ hμ
    exact ih μ (antitone_of_strip hlam hμ)

end OMA.P_mo_459941

namespace OMA.P_mo_459941

open OMA.S_mo_459941 Finset Matrix

variable {s r : ℕ}

theorem sum_Nn (lam : Fin s → ℕ) :
    ∑ a, Nn lam r a = (∑ i, lam i) * Fintype.card (SS lam r) := by
  classical
  simp only [Nn]
  rw [Finset.sum_comm]
  have : ∀ t : SS lam r, ∑ a : Fin r, (univ.filter (fun b => t.1 b = a)).card = ∑ i, lam i := by
    intro t
    rw [← Finset.card_eq_sum_card_fiberwise (f := t.1) (t := univ) (fun _ _ => mem_univ _)]
    rw [Finset.card_univ, Fintype.card_sigma]
    simp
  rw [Finset.sum_congr rfl (fun t _ => this t), sum_const, card_univ, smul_eq_mul, mul_comm]

theorem chi_eq_det_pow {lam : Fin s → ℕ} (hlam : Antitone lam) (hr : 0 < r) (K : Type) [Field K]
    (A : Matrix (Fin r) (Fin r) K) : chi hlam K A = A.det ^ Nn lam r ⟨0, hr⟩ := by
  apply hom_eq_det_pow
  intro d
  rw [chi_diag, ← Finset.prod_pow]
  apply prod_congr rfl
  intro a _
  rw [Nn_const hlam a ⟨0, hr⟩]

theorem minor_identity {lam : Fin s → ℕ} (hlam : Antitone lam) (K : Type) [Field K]
    (A : Matrix (Fin r) (Fin r) K) (R : ℕ) (e : SS lam r ≃ Fin R)
    (I : Fin R → RowCount lam r) (J : Fin R → Word lam r) :
    ((schurMap K lam r * tensor lam A).submatrix I J).det =
      chi hlam K A * ((schurMap K lam r).submatrix I J).det := by
  classical
  set X : Matrix (Fin R) (SS lam r) K := (@Ycol s r lam K _).submatrix I id with hX
  set Z : Matrix (SS lam r) (Fin R) K := (@Cmat s r lam K _).submatrix id J with hZ
  set σ : Matrix (SS lam r) (SS lam r) K := sig (lam := lam) K A with hσ
  have E1 : X * σ * Z = (schurMap K lam r * tensor lam A).submatrix I J := by
    ext i j
    symm
    calc ((schurMap K lam r * tensor lam A).submatrix I J) i j
        = ∑ v, schurMap K lam r (I i) v * tensor lam A v (J j) := by
          rw [Matrix.submatrix_apply, Matrix.mul_apply]
      _ = ∑ v, (∑ t : SS lam r, schurMap K lam r (I i) t.1 * Cmat K t v) * tensor lam A v (J j) := by
          apply sum_congr rfl; intro v _; rw [← factor_K hlam K (I i) v]
      _ = ∑ t : SS lam r, schurMap K lam r (I i) t.1 * ∑ v, Cmat K t v * tensor lam A v (J j) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply sum_congr rfl; intro t _; apply sum_congr rfl; intro v _; ring
      _ = ∑ t : SS lam r, schurMap K lam r (I i) t.1 * ∑ t', sig K A t t' * Cmat K t' (J j) := by
          simp only [CT hlam K A]
      _ = (X * σ * Z) i j := by
          simp only [Matrix.mul_apply, hX, hZ, hσ, Ycol, Matrix.submatrix_apply, id,
            Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply sum_congr rfl; intro t' _; apply sum_congr rfl; intro t _; ring
  have E2 : X * Z = (schurMap K lam r).submatrix I J := by
    ext i j
    simp only [Matrix.mul_apply, hX, hZ, Ycol, Matrix.submatrix_apply, id]
    exact (factor_K hlam K (I i) (J j)).symm
  set X' : Matrix (Fin R) (Fin R) K := X.submatrix id e.symm with hX'
  set Z' : Matrix (Fin R) (Fin R) K := Z.submatrix e.symm id with hZ'
  set σ' : Matrix (Fin R) (Fin R) K := σ.submatrix e.symm e.symm with hσ'
  have R1 : X' * σ' * Z' = X * σ * Z := by
    rw [hX', hσ', hZ', Matrix.submatrix_mul_equiv X σ id e.symm e.symm,
      Matrix.submatrix_mul_equiv (X * σ) Z id e.symm id, Matrix.submatrix_id_id]
  have R2 : X' * Z' = X * Z := by
    rw [hX', hZ', Matrix.submatrix_mul_equiv X Z id e.symm id, Matrix.submatrix_id_id]
  rw [← E1, ← E2, ← R1, ← R2, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hσ',
    Matrix.det_submatrix_equiv_self, chi_apply]
  ring

end OMA.P_mo_459941

theorem OMA.solution : type_of% @OMA.S_mo_459941.main := by
  intro K _ r s hr lam hlam Y R n
  have hR : R = Fintype.card (OMA.P_mo_459941.SS lam r) := OMA.P_mo_459941.rank_eq hlam K
  set N0 := OMA.P_mo_459941.Nn lam r ⟨0, hr⟩ with hN0
  have hrN : r * N0 = n * Fintype.card (OMA.P_mo_459941.SS lam r) := by
    have h1 := OMA.P_mo_459941.sum_Nn (r := r) lam
    have h2 : ∑ a : Fin r, OMA.P_mo_459941.Nn lam r a = r * N0 := by
      rw [Finset.sum_congr rfl (fun a _ => OMA.P_mo_459941.Nn_const hlam a ⟨0, hr⟩),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← h2, h1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hR]
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [OMA.P_mo_459941.hook_content r lam hlam]
    have h1 : ∏ b : OMA.S_mo_459941.Box lam, (OMA.S_mo_459941.hook lam b : ℚ) =
        OMA.P_mo_459941.HP (OMA.P_mo_459941.Lext lam) s := by
      have := OMA.P_mo_459941.box_prod lam
        (fun i j => (OMA.P_mo_459941.hookN (OMA.P_mo_459941.Lext lam) s i j : ℚ))
      rw [OMA.P_mo_459941.HP, ← this]
      apply Finset.prod_congr rfl
      intro b _
      rw [OMA.P_mo_459941.hook_eq]
    have h2 : ∏ b : OMA.S_mo_459941.Box lam, ((r : ℚ) + (b.2.val : ℚ) - (b.1.val : ℚ)) =
        OMA.P_mo_459941.CP (OMA.P_mo_459941.Lext lam) s r := by
      have := OMA.P_mo_459941.box_prod lam (fun i j => (r : ℚ) + j - i)
      rw [this]
      rfl
    rw [h1, h2, div_mul_cancel₀ _ (OMA.P_mo_459941.HP_ne_zero _ _)]
  · rw [hR]
    exact ⟨N0, hrN.symm⟩
  · intro A _ I J
    have hdiv : n * R / r = N0 := by
      rw [hR, ← hrN]
      exact Nat.mul_div_cancel_left N0 hr
    rw [hdiv, ← OMA.P_mo_459941.chi_eq_det_pow hlam hr K A]
    exact OMA.P_mo_459941.minor_identity hlam K A R (Fintype.equivFinOfCardEq hR.symm) I J
