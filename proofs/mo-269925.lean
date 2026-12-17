import OMAStatements.S_mo_269925
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.IncMatrix
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Tactic
import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.EquivFin

/-! The sum-of-squares identity underlying the signed Laplacian bound.
The sum is indexed by functions selecting an edge for each vertex; regrouping
by multiplicities gives the multiset form of permanental Cauchy–Binet. -/

open scoped BigOperators

namespace PermanentalGram

variable {V E R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]

def q0 (B : Matrix V E R) (f : V → E) : R :=
  ∏ i, B i (f i)

def q1 (B : Matrix V E R) (f : V → E) : R :=
  (B.submatrix id f).permanent

theorem q2 (B : Matrix V E R) (f : V → E) :
    q1 B f = ∑ σ : Equiv.Perm V, q0 B (f ∘ σ) := by
  unfold q1 Matrix.permanent
  refine Fintype.sum_bijective _ inv_involutive.bijective _ _ ?_
  intro σ
  apply Fintype.prod_equiv σ
  simp

theorem q3 (B : Matrix V E R) (f : V → E) (σ : Equiv.Perm V) :
    q1 B (f ∘ σ) = q1 B f := by
  exact Matrix.permanent_permute_rows σ (B.submatrix id f)

variable [Fintype E]

theorem q4 (B : Matrix V E R) :
    (B * B.transpose).permanent = ∑ f : V → E, q0 B f * q1 B f := by
  classical
  unfold Matrix.permanent
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  unfold q1 Matrix.permanent
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [mul_comm]
  rfl

theorem q5 (B : Matrix V E R) :
    (Nat.factorial (Fintype.card V) : R) * (B * B.transpose).permanent =
      ∑ f : V → E, q1 B f ^ 2 := by
  classical
  have horbit (σ : Equiv.Perm V) :
      (∑ f : V → E, q0 B (f ∘ σ) * q1 B f) =
        ∑ f : V → E, q0 B f * q1 B f := by
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl E)) _ _ ?_
    intro f
    change q0 B (f ∘ σ) * q1 B f =
      q0 B (f ∘ σ) * q1 B (f ∘ σ)
    rw [q3]
  calc
    _ = ∑ σ : Equiv.Perm V, (B * B.transpose).permanent := by
      simp [Fintype.card_perm, nsmul_eq_mul]
    _ = ∑ σ : Equiv.Perm V, ∑ f : V → E,
          q0 B (f ∘ σ) * q1 B f := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [horbit, q4]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.sum_mul, ← q2, pow_two]

/-- The lower bound supplied by doubled-column selections. The fiber
hypothesis says those selections agree at most twice after all column
permutations. For signed incidence matrices the indices are tree-edge pairs. -/
theorem q6
    (B : Matrix V E ℤ) {I : Type*} [Fintype I]
    (q38 : I → V → E)
    (hsquare : ∀ i, q1 B (q38 i) ^ 2 = 4)
    (hfiber : ∀ g : V → E,
      by classical
         exact (Finset.univ.filter fun a : I × Equiv.Perm V => q38 a.1 ∘ a.2 = g).card ≤ 2) :
    (2 : ℤ) * Fintype.card I ≤ (B * B.transpose).permanent := by
  classical
  let f (a : I × Equiv.Perm V) : V → E := q38 a.1 ∘ a.2
  let S := Finset.univ.image f
  have hcard : Fintype.card I * (Fintype.card V).factorial ≤ 2 * S.card := by
    simpa [S, Fintype.card_prod, Fintype.card_perm] using
      Finset.card_le_mul_card_image (f := f) Finset.univ 2 (fun g _ => hfiber g)
  have hc : (Fintype.card I : ℤ) * ((Fintype.card V).factorial : ℤ) ≤
      2 * (S.card : ℤ) := by exact_mod_cast hcard
  have hsum : (4 : ℤ) * S.card ≤
       ∑ g : V → E, q1 B g ^ 2 := by
    calc
      _ = ∑ g ∈ S, q1 B g ^ 2 := by
        have H (g) (hg : g ∈ S) : q1 B g ^ 2 = (4 : ℤ) := by
          obtain ⟨⟨i, σ⟩, -, rfl⟩ := Finset.mem_image.mp hg
          simpa only [f, q3] using hsquare i
        rw [Finset.sum_congr rfl H]
        simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by
         intro g _ _
         exact sq_nonneg _)
  rw [← q5] at hsum
  have hfactorial : (0 : ℤ) < ((Fintype.card V).factorial : ℤ) := by positivity
  apply le_of_mul_le_mul_left _ hfactorial
  linear_combination 2 * hc + hsum

end PermanentalGram

namespace SignedIncidence

open scoped Sym2 Classical

variable {V : Type*} [LinearOrder V]

def q7 (sign : V → V → ℤ) (a b i : V) : ℤ :=
  if i = a then 1 else if i = b then -sign a b else 0

def q8 (sign : V → V → ℤ) : Sym2 V → V → ℤ :=
  Sym2.lift ⟨fun a b => if a < b then q7 sign a b else q7 sign b a,
    by
      intro a b
      obtain h | rfl | h := lt_trichotomy a b
      · simp [h, not_lt_of_ge h.le]
      · rfl
      · simp [h, not_lt_of_ge h.le]⟩

theorem q9 (sign : V → V → ℤ) (a b i : V) :
    q8 sign s(a, b) i =
      (if a < b then q7 sign a b else q7 sign b a) i := rfl

noncomputable def q10 (G : SimpleGraph V) (sign : V → V → ℤ) : Matrix V (Sym2 V) ℤ := by
  classical
  exact Matrix.of fun i e => if e ∈ G.edgeSet then q8 sign e i else 0

theorem q11 (G : SimpleGraph V) (sign : V → V → ℤ) (i : V) (e : Sym2 V) :
    q10 G sign i e = if e ∈ G.edgeSet then q8 sign e i else 0 := by
  classical
  rfl

theorem q12 (G : SimpleGraph V) (sign : V → V → ℤ)
    (i : V) (e : Sym2 V) (h : i ∉ e) : q10 G sign i e = 0 := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, not_or] at h
    by_cases hlt : a < b <;> simp [q11, q9, hlt, q7, h.1, h.2]

theorem q13 (G : SimpleGraph V) (sign : V → V → ℤ)
    (hs : ∀ i j, G.Adj i j → sign i j = 1 ∨ sign i j = -1) (i : V) (e : Sym2 V) :
    q10 G sign i e * q10 G sign i e = if e ∈ G.incidenceSet i then 1 else 0 := by
  classical
  have col (a b : V) (hab : G.Adj a b) :
      q7 sign a b i * q7 sign a b i =
        if i = a ∨ i = b then 1 else 0 := by
    by_cases hi : i = a
    · simp [q7, hi]
    · by_cases hj : i = b
      · obtain h | h := hs a b hab <;> simp [q7, hj, h, hab.ne.symm]
      · simp [q7, hi, hj]
  induction e using Sym2.ind with
  | _ a b =>
    simp only [q11, SimpleGraph.mem_edgeSet, q9,
      SimpleGraph.mk'_mem_incidenceSet_iff]
    by_cases hab : G.Adj a b
    · simp only [hab, if_true, true_and]
      by_cases hlt : a < b
      · rw [if_pos hlt]
        exact col a b hab
      · rw [if_neg hlt]
        simpa only [or_comm] using col b a hab.symm
    · simp [hab]

theorem q14 (G : SimpleGraph V) (sign : V → V → ℤ)
    (hs : ∀ i j, G.Adj i j → sign i j = sign j i) (i j : V) (hij : i ≠ j) :
    q10 G sign i s(i, j) * q10 G sign j s(i, j) =
      if G.Adj i j then -sign i j else 0 := by
  classical
  simp only [q11, SimpleGraph.mem_edgeSet, q9]
  by_cases ha : G.Adj i j
  · by_cases hlt : i < j <;> simp [ha, hlt, q7, hij, hij.symm, hs _ _ ha]
  · simp [ha]

variable [Fintype V]

noncomputable def q15 (G : SimpleGraph V) (sign : V → V → ℤ) :
    Matrix V V ℤ := by
  classical
  exact Matrix.of fun i j => if i = j then ((Finset.univ.filter (G.Adj i)).card : ℤ)
    else if G.Adj i j then -sign i j else 0

theorem q16 (G : SimpleGraph V) (sign : V → V → ℤ)
    (hsymm : ∀ i j, G.Adj i j → sign i j = sign j i)
    (hs : ∀ i j, G.Adj i j → sign i j = 1 ∨ sign i j = -1) :
    q10 G sign * (q10 G sign).transpose = q15 G sign := by
  classical
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, q15, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    let : Fintype (G.neighborSet i) := Fintype.ofFinite _
    rw [if_pos rfl, Finset.sum_congr rfl (fun e _ => q13 G sign hs i e)]
    change (∑ e, G.incMatrix ℤ i e) = _
    rw [G.sum_incMatrix_apply]
    congr 1
    unfold SimpleGraph.degree SimpleGraph.neighborFinset
    congr 1
    ext v
    simp
  · rw [if_neg hij, Finset.sum_eq_single s(i, j)]
    · exact q14 G sign hsymm i j hij
    · intro e _ he
      by_cases hi : i ∈ e
      · have hj : j ∉ e := fun h => he ((Sym2.mem_and_mem_iff hij).mp ⟨hi, h⟩)
        simp [q12 G sign j e hj]
      · simp [q12 G sign i e hi]
    · simp

theorem q17 (G : SimpleGraph V) (sign : V → V → ℤ)
    (hsymm : ∀ i j, G.Adj i j → sign i j = sign j i)
    (hs : ∀ i j, G.Adj i j → sign i j = 1 ∨ sign i j = -1) :
    0 ≤ (q15 G sign).permanent := by
  have hp : (0 : ℤ) < ((Fintype.card V).factorial : ℤ) := by positivity
  have he := PermanentalGram.q5 (q10 G sign)
  rw [q16 G sign hsymm hs] at he
  have hn : (0 : ℤ) ≤ ∑ f, PermanentalGram.q1 (q10 G sign) f ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [← he] at hn
  exact nonneg_of_mul_nonneg_right hn hp

end SignedIncidence

/-! A permutation supported by rootward moves on a tree with a doubled
q34 edge is either the identity or the transposition of the endpoints. -/

open scoped BigOperators

namespace RootwardPermutation

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem q18 (σ : Equiv.Perm V) (r v : V) (hne : r ≠ v)
    (depth : V → ℕ) (hrv : depth v = depth r + 1)
    (hroot : σ r = r ∨ σ r = v)
    (hstep : ∀ i, i ≠ r → σ i ≠ i → depth (σ i) + 1 = depth i) :
    σ = 1 ∨ σ = Equiv.swap r v := by
  classical
  let away := Finset.univ.erase r
  let moved := away.filter fun i => σ i ≠ i
  let delta (i : V) : ℤ := (depth (σ i) : ℤ) - (depth i : ℤ)
  have hsum : ∑ i, delta i = 0 := by
    have hs : (∑ i, (depth (σ i) : ℤ)) = ∑ i, (depth i : ℤ) :=
      Fintype.sum_equiv σ _ _ (fun _ => rfl)
    dsimp [delta]
    rw [Finset.sum_sub_distrib, hs, sub_self]
  have haway : ∑ i ∈ away, delta i = -(moved.card : ℤ) := by
    have ha (i) (hi : i ∈ away) : delta i = if σ i ≠ i then -1 else 0 := by
      have hir : i ≠ r := (Finset.mem_erase.mp hi).1
      by_cases hx : σ i = i
      · simp [delta, hx]
      · have ds := hstep i hir hx
        simp only [if_pos hx, delta]
        omega
    rw [Finset.sum_congr rfl ha, ← Finset.sum_filter]
    simp [moved]
  have hbalance : -(moved.card : ℤ) + delta r = 0 := by
    have hh := Finset.sum_erase_add Finset.univ delta (Finset.mem_univ r)
    change (∑ i ∈ away, delta i) + delta r = ∑ i, delta i at hh
    rwa [haway, hsum] at hh
  rcases hroot with hr | hr
  · left
    have hc : moved.card = 0 := by
      have : delta r = 0 := by simp [delta, hr]
      omega
    apply Equiv.ext
    intro i
    change σ i = i
    by_cases hir : i = r
    · subst i
      exact hr
    · by_contra hs
      have hm : i ∈ moved := by simp [moved, away, hir, hs]
      rw [Finset.card_eq_zero.mp hc] at hm
      simp at hm
  · right
    have hc : moved.card = 1 := by
      have : delta r = 1 := by
        simp [delta, hr, hrv]
      omega
    have hvm : v ∈ moved := by
      have hmove : σ v ≠ v := by
        intro hf
        exact hne (σ.injective (hr.trans hf.symm))
      simp [moved, away, hne.symm, hmove]
    have hsingle : moved = {v} := by
      exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hvm)
        (by simp [hc])).symm
    have hfixed (i : V) (hir : i ≠ r) (hiv : i ≠ v) : σ i = i := by
      by_contra hm
      have hmem : i ∈ moved := by simp [moved, away, hir, hm]
      rw [hsingle] at hmem
      exact hiv (Finset.mem_singleton.mp hmem)
    have hv : σ v = r := by
      obtain ⟨i, hi⟩ := σ.surjective r
      have hiv : i = v := by
        by_contra hn
        by_cases hir : i = r
        · subst i
          exact hne (hi.symm.trans hr)
        · exact hir ((hfixed i hir hn).symm.trans hi)
      simpa [hiv] using hi
    apply Equiv.ext
    intro i
    by_cases hir : i = r
    · subst i
      simpa using hr
    · by_cases hiv : i = v
      · subst i
        simpa using hv
      · simpa [Equiv.swap_apply_of_ne_of_ne hir hiv] using hfixed i hir hiv

/-- The repeated q34 edge has permanent contribution of absolute value two. -/
theorem q19
    {E : Type*} (B : Matrix V E ℤ) (f : V → E) (r v : V) (hne : r ≠ v)
    (hf : f r = f v) (depth : V → ℕ) (hrv : depth v = depth r + 1)
    (hdiag : ∀ i, B i (f i) ^ 2 = 1)
    (hroot : ∀ j, B j (f r) ≠ 0 → j = r ∨ j = v)
    (hstep : ∀ i j, i ≠ r → j ≠ i → B j (f i) ≠ 0 → depth j + 1 = depth i) :
    (B.submatrix id f).permanent ^ 2 = 4 := by
  classical
  let τ := Equiv.swap r v
  have hτ : τ ≠ 1 := by
    intro he
    have h := congrArg (fun p : Equiv.Perm V => p r) he
    exact hne (by simpa [τ] using h.symm)
  let J : Finset (Equiv.Perm V) := {1, τ}
  let w (σ : Equiv.Perm V) : ℤ := ∏ i, B (σ i) (f i)
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm V)), σ ∉ J → w σ = 0 := by
    intro σ _ hJ
    by_contra hh
    have hterm : ∀ i, B (σ i) (f i) ≠ 0 := by
      intro i hi
      exact hh (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have hσ := q18 σ r v hne depth hrv (hroot _ (hterm r))
      (fun i hir his => hstep i (σ i) hir his (hterm i))
    exact hJ (by simpa [J, τ] using hσ)
  have hprod : w τ = w 1 := by
    apply Fintype.prod_equiv τ
    intro i
    have he : f (τ i) = f i := by
      by_cases hr : i = r
      · subst i
        simpa [τ] using hf.symm
      · by_cases hv : i = v
        · subst i
          simpa [τ] using hf
        · simp [τ, Equiv.swap_apply_of_ne_of_ne hr hv]
    simp only [Equiv.Perm.one_apply, he]
  have hone : w 1 ^ 2 = 1 := by
    simp [w, ← Finset.prod_pow, hdiag]
  have hp : (B.submatrix id f).permanent = w 1 + w τ := by
    change ∑ σ, w σ = _
    rw [← Finset.sum_subset (Finset.subset_univ J) hzero, Finset.sum_pair hτ.symm]
  rw [hp, hprod, ← two_mul, mul_pow, hone]
  norm_num

end RootwardPermutation

/-! Rootward orientation of the undirected edges of a finite tree. -/

open SimpleGraph
open scoped Sym2

namespace TreeOrientation

variable {V : Type*} {T : SimpleGraph V}

noncomputable def q20 (hT : T.IsTree) (r x : V) : T.Walk x r :=
  Classical.choose (hT.existsUnique_path x r).exists

theorem q21 (hT : T.IsTree) (r x : V) : (q20 hT r x).IsPath :=
  Classical.choose_spec (hT.existsUnique_path x r).exists

noncomputable def q22 (hT : T.IsTree) (r x : V) : V := (q20 hT r x).snd

theorem q23 (hT : T.IsTree) (r x : V) (hx : x ≠ r) : T.Adj x (q22 hT r x) := by
  let p := q20 hT r x
  exact (p.firstDart (Walk.not_nil_of_ne hx)).adj

theorem q24 (hT : T.IsTree) (r x : V) : (q20 hT r x).length = T.dist x r := by
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist x r
  have he : q20 hT r x = p :=
    (hT.existsUnique_path x r).unique (q21 hT r x) hp
  rw [he, hlen]

theorem q25 (hT : T.IsTree) (r x : V) (hx : x ≠ r) :
    T.dist (q22 hT r x) r + 1 = T.dist x r := by
  let p := q20 hT r x
  have he : q20 hT r (q22 hT r x) = p.tail :=
    (hT.existsUnique_path (q22 hT r x) r).unique
      (q21 hT r (q22 hT r x)) (q21 hT r x).tail
  rw [← q24 hT r _, ← q24 hT r x, he]
  exact Walk.length_tail_add_one (Walk.not_nil_of_ne hx)

theorem q26 (hT : T.IsTree) (r v : V) (h : T.Adj v r) : q22 hT r v = r := by
  have he : q20 hT r v = Walk.cons h Walk.nil :=
    (hT.existsUnique_path v r).unique (q21 hT r v)
      ((Walk.cons_isPath_iff _ _).2 ⟨Walk.IsPath.nil, by simpa using h.ne⟩)
  simp [q22, he]

noncomputable def q27 (hT : T.IsTree) (r : V) (x : {x : V // x ≠ r}) : T.edgeSet :=
  ⟨s(x.val, q22 hT r x), q23 hT r _ x.property⟩

theorem q28 (hT : T.IsTree) (r : V) : Function.Injective (q27 hT r) := by
  intro x y he
  have h : s(x.val, q22 hT r x) = s(y.val, q22 hT r y) := congrArg Subtype.val he
  rcases (Sym2.mk_eq_mk_iff (p := (x.val, q22 hT r x))
    (q := (y.val, q22 hT r y))).mp h with hsame | hswap
  · exact Subtype.ext (congrArg Prod.fst hsame)
  · have hxy : x.val = q22 hT r y := congrArg Prod.fst hswap
    have hyx : q22 hT r x = y.val := congrArg Prod.snd hswap
    have hx := q25 hT r x x.property
    have hy := q25 hT r y y.property
    rw [hyx] at hx
    rw [← hxy] at hy
    omega

theorem q29 [Fintype V] (hT : T.IsTree) (r : V) :
    Function.Surjective (q27 hT r) := by
  classical
  let : Fintype T.edgeSet := Fintype.ofFinite _
  let : Nonempty V := ⟨r⟩
  have hTcard : Fintype.card T.edgeSet + 1 = Fintype.card V := by
    simpa [edgeFinset] using hT.card_edgeFinset
  have hr : Fintype.card {x : V // x ≠ r} + 1 = Fintype.card V := by
    rw [Fintype.card_subtype_compl]
    simp
    exact Nat.sub_add_cancel Fintype.card_pos
  exact ((Fintype.bijective_iff_injective_and_card (q27 hT r)).mpr
    ⟨q28 hT r, by omega⟩).2

end TreeOrientation

/-! Counting permutations of a selection with one repeated pair. -/

namespace DoubledFibers

variable {V E I : Type*} [DecidableEq V]

theorem q30 {f : V → E} {r v : V} (hne : r ≠ v)
    (hcollision : ∀ x y, x ≠ y → f x = f y →
      (x = r ∧ y = v) ∨ (x = v ∧ y = r))
    (σ : Equiv.Perm V) (hs : ∀ x, f (σ x) = f x) :
    σ = 1 ∨ σ = Equiv.swap r v := by
  have hsupp (x : V) (hr : x ≠ r) (hv : x ≠ v) : σ x = x := by
    by_contra h
    rcases hcollision (σ x) x h (hs x) with h | h
    · exact hv h.2
    · exact hr h.2
  have hr : σ r = r ∨ σ r = v := by
    by_cases h : σ r = r
    · exact Or.inl h
    · rcases hcollision (σ r) r h (hs r) with h | h
      · exact (hne h.2).elim
      · exact Or.inr h.1
  have hv : σ v = r ∨ σ v = v := by
    by_cases h : σ v = v
    · exact Or.inr h
    · rcases hcollision (σ v) v h (hs v) with h | h
      · exact Or.inl h.1
      · exact (hne h.2.symm).elim
  rcases hr with hr | hr
  · left
    have hv' : σ v = v := hv.resolve_left fun hv' => hne (σ.injective (hr.trans hv'.symm))
    ext x
    by_cases hx : x = r
    · simpa [hx] using hr
    · by_cases hy : x = v
      · simpa [hy] using hv'
      · simpa using hsupp x hx hy
  · right
    have hv' : σ v = r := hv.resolve_right fun hv' => hne (σ.injective (hr.trans hv'.symm))
    ext x
    by_cases hx : x = r
    · simpa [hx] using hr
    · by_cases hy : x = v
      · simpa [hy] using hv'
      · simpa [Equiv.swap_apply_of_ne_of_ne hx hy] using hsupp x hx hy

theorem q31 [Fintype V] [Fintype I] (q38 : I → V → E) (mark : I → E)
    (q34 q35 : I → V) (hne : ∀ i, q34 i ≠ q35 i)
    (hends : ∀ i, q38 i (q34 i) = mark i ∧ q38 i (q35 i) = mark i)
    (hcollision : ∀ i x y, x ≠ y → q38 i x = q38 i y →
      (x = q34 i ∧ y = q35 i) ∨ (x = q35 i ∧ y = q34 i))
    (hkey : ∀ i j, Set.range (q38 i) = Set.range (q38 j) →
      mark i = mark j → i = j)
    (g : V → E) :
    by classical
       exact (Finset.univ.filter fun a : I × Equiv.Perm V => q38 a.1 ∘ a.2 = g).card ≤ 2 := by
  classical
  let F := Finset.univ.filter fun a : I × Equiv.Perm V => q38 a.1 ∘ a.2 = g
  change F.card ≤ 2
  by_cases hF : F.Nonempty
  · obtain ⟨⟨i, σ⟩, ha⟩ := hF
    have hσ : q38 i ∘ σ = g := (Finset.mem_filter.mp ha).2
    have hrange (j : I) (π : Equiv.Perm V) :
        Set.range (q38 j ∘ π) = Set.range (q38 j) := by
      ext e
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨π x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨π.symm x, by simp⟩
    let second : I × Equiv.Perm V := ⟨i, Equiv.swap (q34 i) (q35 i) * σ⟩
    have hsub : F ⊆ {(i, σ), second} := by
      rintro ⟨j, ρ⟩ hb
      have hρ : q38 j ∘ ρ = g := (Finset.mem_filter.mp hb).2
      have hsame (x : V) : q38 j (ρ (σ.symm x)) = q38 i x := by
        have hh := congrFun (hρ.trans hσ.symm) (σ.symm x)
        simpa [Function.comp_def] using hh
      have he : mark j = mark i := by
        have hneq : ρ (σ.symm (q34 i)) ≠ ρ (σ.symm (q35 i)) :=
          fun hh => hne i (σ.symm.injective (ρ.injective hh))
        have hc : q38 j (ρ (σ.symm (q34 i))) = q38 j (ρ (σ.symm (q35 i))) := by
          rw [hsame, hsame, (hends i).1, (hends i).2]
        have hmark : q38 j (ρ (σ.symm (q34 i))) = mark j := by
          rcases hcollision j _ _ hneq hc with h | h
          · rw [h.1, (hends j).1]
          · rw [h.1, (hends j).2]
        exact hmark.symm.trans ((hsame (q34 i)).trans (hends i).1)
      have hij : j = i := hkey j i
        ((hrange j ρ).symm.trans ((congrArg Set.range (hρ.trans hσ.symm)).trans (hrange i σ))) he
      subst j
      have h : ∀ x, q38 i ((ρ * σ⁻¹) x) = q38 i x := hsame
      rcases q30 (hne i) (hcollision i) (ρ * σ⁻¹) h with h | h
      · have h' := congrArg (fun a => a * σ) h
        have hh : ρ = σ := by simpa [mul_assoc] using h'
        simp [hh]
      · have h' := congrArg (fun a => a * σ) h
        have hh : ρ = Equiv.swap (q34 i) (q35 i) * σ := by simpa [mul_assoc] using h'
        simp [second, hh]
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    simp [he]

end DoubledFibers

namespace SignedSpanning

open SimpleGraph
open scoped BigOperators Sym2 Classical

variable {V : Type*} {G : SimpleGraph V}

structure MarkedTree (G : SimpleGraph V) where
  tree : SimpleGraph V
  le_graph : tree ≤ G
  isTree : tree.IsTree
  edge : Sym2 V
  edge_mem : edge ∈ tree.edgeSet

theorem MarkedTree.ext' (a b : MarkedTree G) (ht : a.tree = b.tree) (he : a.edge = b.edge) :
    a = b := by
  cases a
  cases b
  cases ht
  cases he
  rfl

noncomputable def MarkedTree.equiv :
    MarkedTree G ≃ Σ T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}, T.val.edgeSet where
  toFun a := ⟨⟨a.tree, a.le_graph, a.isTree⟩, ⟨a.edge, a.edge_mem⟩⟩
  invFun a := ⟨a.1.val, a.1.property.1, a.1.property.2, a.2.val, a.2.property⟩
  left_inv := by rintro ⟨⟩; rfl
  right_inv := by rintro ⟨⟨_, _, _⟩, _, _⟩; rfl

theorem q32 (e : Sym2 V) : ∃ p : V × V, e = s(p.1, p.2) := by
  induction e using Sym2.ind with
  | _ u v => exact ⟨(u, v), rfl⟩

noncomputable def q33 (a : MarkedTree G) : V × V := Classical.choose (q32 a.edge)
noncomputable def q34 (a : MarkedTree G) := (q33 a).1
noncomputable def q35 (a : MarkedTree G) := (q33 a).2

theorem q36 (a : MarkedTree G) : a.edge = s(q34 a, q35 a) :=
  Classical.choose_spec (q32 a.edge)

theorem q37 (a : MarkedTree G) : a.tree.Adj (q34 a) (q35 a) := by
  have he := a.edge_mem
  rw [q36 a] at he
  exact he

noncomputable def q38 (a : MarkedTree G) (x : V) : Sym2 V :=
  if x = q34 a then a.edge else s(x, TreeOrientation.q22 a.isTree (q34 a) x)

theorem q39 (a : MarkedTree G) : q38 a (q34 a) = a.edge := by simp [q38]

theorem q40 (a : MarkedTree G) : q38 a (q35 a) = a.edge := by
  rw [q38, if_neg (q37 a).ne.symm,
    TreeOrientation.q26 a.isTree _ _ (q37 a).symm,
    Sym2.eq_swap, ← q36 a]

theorem q41 (a : MarkedTree G) (x : V) : q38 a x ∈ a.tree.edgeSet := by
  by_cases h : x = q34 a
  · simpa [q38, h] using a.edge_mem
  · rw [q38, if_neg h]
    exact TreeOrientation.q23 a.isTree _ _ h

theorem q42 (a : MarkedTree G) (x : V) : x ∈ q38 a x := by
  by_cases h : x = q34 a
  · rw [h, q39, q36]
    simp
  · simp [q38, h]

theorem q43 [Fintype V] (a : MarkedTree G) : Set.range (q38 a) = a.tree.edgeSet := by
  ext e
  constructor
  · rintro ⟨x, rfl⟩
    exact q41 a x
  · intro he
    obtain ⟨x, hx⟩ := TreeOrientation.q29 a.isTree (q34 a) ⟨e, he⟩
    exact ⟨x, by simpa [q38, x.property, TreeOrientation.q27] using congrArg Subtype.val hx⟩

theorem q44 (a : MarkedTree G) {x y : V} (hx : x ≠ q34 a) (hy : y ≠ q34 a)
    (h : q38 a x = q38 a y) : x = y := by
  apply congrArg Subtype.val (TreeOrientation.q28 a.isTree (q34 a) (
    show TreeOrientation.q27 a.isTree (q34 a) ⟨x, hx⟩ =
      TreeOrientation.q27 a.isTree (q34 a) ⟨y, hy⟩ from
        Subtype.ext (by simpa [TreeOrientation.q27, q38, hx, hy] using h)))

theorem q45 (a : MarkedTree G) (x y : V) (hne : x ≠ y)
    (h : q38 a x = q38 a y) :
    (x = q34 a ∧ y = q35 a) ∨ (x = q35 a ∧ y = q34 a) := by
  by_cases hx : x = q34 a
  · subst x
    exact Or.inl ⟨rfl, q44 a hne.symm (q37 a).ne.symm
      (h.symm.trans ((q39 a).trans (q40 a).symm))⟩
  · by_cases hy : y = q34 a
    · subst y
      exact Or.inr ⟨q44 a hx (q37 a).ne.symm
        (h.trans ((q39 a).trans (q40 a).symm)), rfl⟩
    · exact (hne (q44 a hx hy h)).elim

variable [Fintype V]

theorem q46 [LinearOrder V] (sign : V → V → ℤ)
    (hs : ∀ i j, G.Adj i j → sign i j = 1 ∨ sign i j = -1) (a : MarkedTree G) :
    PermanentalGram.q1 (SignedIncidence.q10 G sign) (q38 a) ^ 2 = 4 := by
  classical
  have hadj := q37 a
  apply RootwardPermutation.q19 _ _ _ _ hadj.ne
    ((q39 a).trans (q40 a).symm) (fun x => a.tree.dist x (q34 a))
  · simpa using dist_eq_one_iff_adj.mpr hadj.symm
  · intro x
    rw [pow_two, SignedIncidence.q13 G sign hs]
    apply if_pos
    exact ⟨SimpleGraph.edgeSet_mono a.le_graph (q41 a x), q42 a x⟩
  · intro j hj
    have he : j ∈ q38 a (q34 a) :=
      not_not.mp (fun h => hj (SignedIncidence.q12 G sign _ _ h))
    rwa [q39, q36, Sym2.mem_iff] at he
  · intro i j hi hij hzero
    have he : j ∈ q38 a i :=
      not_not.mp (fun h => hzero (SignedIncidence.q12 G sign _ _ h))
    rw [q38, if_neg hi, Sym2.mem_iff, or_iff_right hij] at he
    rw [he]
    exact TreeOrientation.q25 a.isTree _ _ hi

theorem q47 [Fintype (MarkedTree G)] :
    Fintype.card (MarkedTree G) =
      Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} * (Fintype.card V - 1) := by
  classical
  let : Fintype {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := Fintype.ofFinite _
  let : ∀ T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}, Fintype T.val.edgeSet :=
    fun _ => Fintype.ofFinite _
  rw [Fintype.card_congr (MarkedTree.equiv (G := G)), Fintype.card_sigma]
  have hc (T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}) :
      Fintype.card T.val.edgeSet = Fintype.card V - 1 := by
    have ht : Fintype.card T.val.edgeSet + 1 = Fintype.card V := by
      simpa [SimpleGraph.edgeFinset] using T.property.2.card_edgeFinset
    omega
  simp [hc, Nat.card_eq_fintype_card, mul_comm]

theorem q48 [LinearOrder V] (G : SimpleGraph V) (sign : V → V → ℤ)
    (hsymm : ∀ i j, G.Adj i j → sign i j = sign j i)
    (hs : ∀ i j, G.Adj i j → sign i j = 1 ∨ sign i j = -1)
    [Nonempty V] :
    (2 : ℤ) * ((Fintype.card V : ℤ) - 1) *
      Nat.card {T : SimpleGraph V // T ≤ G ∧ T.IsTree} ≤
      (SignedIncidence.q15 G sign).permanent := by
  classical
  let : Fintype {T : SimpleGraph V // T ≤ G ∧ T.IsTree} := Fintype.ofFinite _
  let : ∀ T : {T : SimpleGraph V // T ≤ G ∧ T.IsTree}, Fintype T.val.edgeSet :=
    fun _ => Fintype.ofFinite _
  let : Fintype (MarkedTree G) := Fintype.ofEquiv _ MarkedTree.equiv.symm
  have hf := DoubledFibers.q31 (q38 (G := G)) MarkedTree.edge q34 q35
    (fun a => (q37 a).ne) (fun a => ⟨q39 a, q40 a⟩) q45
    (fun a b h he => a.ext' b (SimpleGraph.edgeSet_inj.mp
      ((q43 a).symm.trans (h.trans (q43 b)))) he)
  have h := PermanentalGram.q6 (SignedIncidence.q10 G sign)
    q38 (q46 sign hs) hf
  rw [SignedIncidence.q16 G sign hsymm hs, q47 (G := G)] at h
  have hv : 1 ≤ Fintype.card V := Fintype.card_pos
  push_cast [Nat.cast_sub hv] at h
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h

end SignedSpanning

theorem OMA.solution : type_of% @OMA.S_mo_269925.main := by
  intro V _ deq _ G _ sign hsymm hs
  classical
  let equiv := Fintype.equivFin V
  let : LinearOrder V := LinearOrder.lift' equiv equiv.injective
  have he : SignedIncidence.q15 G sign = OMA.S_mo_269925.signedLaplacian G sign := by
    ext i j
    by_cases h : i = j <;> simp [SignedIncidence.q15, OMA.S_mo_269925.signedLaplacian, h]
  have hp (M : Matrix V V ℤ) :
      @Matrix.permanent V (fun a b => LinearOrder.toDecidableEq a b) _ ℤ _ M =
      @Matrix.permanent V deq _ ℤ _ M :=
    congrArg (fun d => @Matrix.permanent V d _ ℤ _ M) (Subsingleton.elim _ _)
  simpa only [he, hp] using SignedSpanning.q48 G sign hsymm hs
