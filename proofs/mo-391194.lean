import OMAStatements.S_mo_391194

open OMA.S_mo_391194
open MvPolynomial

namespace OMA.P_mo_391194

section TopologyBasics

lemma isClosed_zeroLocus {n : ℕ} (S : Set (MvPolynomial (Fin n) ℂ)) :
    @IsClosed _ (zariskiTopology n) (zeroLocus S) := by
  let : TopologicalSpace (Fin n → ℂ) := zariskiTopology n
  rw [← isOpen_compl_iff]
  exact ⟨S, compl_compl _⟩

lemma isClosed_iff_exists_zeroLocus {n : ℕ} (C : Set (Fin n → ℂ)) :
    @IsClosed _ (zariskiTopology n) C ↔ ∃ S : Set (MvPolynomial (Fin n) ℂ), C = zeroLocus S := by
  let : TopologicalSpace (Fin n → ℂ) := zariskiTopology n
  rw [← isOpen_compl_iff]
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S, by rw [← compl_compl C, hS]⟩
  · rintro ⟨S, rfl⟩
    exact ⟨S, compl_compl _⟩

lemma isClosed_singleton_zariski {n : ℕ} (x : Fin n → ℂ) :
    @IsClosed _ (zariskiTopology n) ({x} : Set (Fin n → ℂ)) := by
  rw [isClosed_iff_exists_zeroLocus]
  refine ⟨Set.range (fun i : Fin n => X i - C (x i)), ?_⟩
  ext y
  simp only [Set.mem_singleton_iff, OMA.S_mo_391194.zeroLocus, Set.mem_ofPred_eq, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, map_sub, eval_X, eval_C, sub_eq_zero]
  exact ⟨fun h i => congrFun h i, fun h => funext h⟩

lemma eq_singleton_of_finite_isIrreducible {n : ℕ} {C : Set (Fin n → ℂ)}
    (hfin : C.Finite) (hirr : @IsIrreducible _ (zariskiTopology n) C) :
    ∃ x, C = {x} := by
  let : TopologicalSpace (Fin n → ℂ) := zariskiTopology n
  have hcov : C ⊆ ⋃₀ (hfin.toFinset.image (fun x => ({x} : Set (Fin n → ℂ))) : Set (Set (Fin n → ℂ))) := by
    intro y hy
    refine ⟨{y}, ?_, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨y, hfin.mem_toFinset.mpr hy, rfl⟩)
  have hcl : ∀ z ∈ hfin.toFinset.image (fun x => ({x} : Set (Fin n → ℂ))), IsClosed z := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact isClosed_singleton_zariski x
  obtain ⟨z, hz, hCz⟩ := (isIrreducible_iff_sUnion_isClosed.mp hirr) _ hcl hcov
  rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
  obtain ⟨y, hy⟩ := hirr.nonempty
  have hyx : y = x := hCz hy
  subst hyx
  exact ⟨y, Set.Subset.antisymm hCz (Set.singleton_subset_iff.mpr hy)⟩

lemma closedDim_mono {n : ℕ} {V₁ V₂ : Set (Fin n → ℂ)} (h : V₁ ⊆ V₂) :
    closedDim V₁ ≤ closedDim V₂ := by
  apply Order.krullDim_le_of_strictMono
    (fun C : IrredClosed V₁ => (⟨C.1, C.2.1.trans h, C.2.2.1, C.2.2.2⟩ : IrredClosed V₂))
  intro a b hab
  exact hab

end TopologyBasics

section PolynomialHelpers

lemma eval_aeval_poly {n : ℕ} (v : Fin n → Polynomial ℂ) (f : MvPolynomial (Fin n) ℂ) (t : ℂ) :
    (MvPolynomial.aeval v f).eval t = MvPolynomial.eval (fun k => (v k).eval t) f := by
  have h : (Polynomial.evalRingHom t).comp (MvPolynomial.aeval v).toRingHom =
      MvPolynomial.eval (fun k => (v k).eval t) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro k; simp
  exact RingHom.congr_fun h f

lemma poly_eq_zero_of_forall_eval_eq_zero (p : Polynomial ℂ) (h : ∀ t : ℂ, p.eval t = 0) :
    p = 0 := by
  let s : Finset ℂ := (Finset.range (p.natDegree + 1)).image (Nat.cast : ℕ → ℂ)
  have hcard : p.natDegree < s.card := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  exact Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p s (fun x _ => h x) hcard

lemma natDegree_aeval_le_totalDegree {n : ℕ} (v : Fin n → Polynomial ℂ)
    (hv : ∀ k, (v k).natDegree ≤ 1) (g : MvPolynomial (Fin n) ℂ) :
    (MvPolynomial.aeval v g).natDegree ≤ g.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum g]
  rw [map_sum]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun d hd => ?_⟩
  dsimp only [Function.comp_apply]
  rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
  have h1 : (Polynomial.C (g.coeff d) * d.prod fun k e => v k ^ e).natDegree ≤
      (d.prod fun k e => v k ^ e).natDegree := Polynomial.natDegree_C_mul_le _ _
  have h2 : (d.prod fun k e => v k ^ e).natDegree ≤
      ∑ k ∈ d.support, (v k ^ d k).natDegree := by
    unfold Finsupp.prod
    exact Polynomial.natDegree_prod_le _ _
  have h3 : ∑ k ∈ d.support, (v k ^ d k).natDegree ≤ d.sum (fun _ e => e) := by
    unfold Finsupp.sum
    refine Finset.sum_le_sum fun k _ => ?_
    calc (v k ^ d k).natDegree ≤ d k * (v k).natDegree := Polynomial.natDegree_pow_le
      _ ≤ d k * 1 := Nat.mul_le_mul_left _ (hv k)
      _ = d k := Nat.mul_one _
  have h4 : d.sum (fun _ e => e) ≤ g.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum (fun _ e => e)) hd
  exact h1.trans (h2.trans (h3.trans h4))

lemma isIrreducible_range_of_poly_param {n : ℕ} (φ : ℂ → Fin n → ℂ)
    (hpoly : ∀ f : MvPolynomial (Fin n) ℂ, ∃ p : Polynomial ℂ, ∀ t : ℂ, eval (φ t) f = p.eval t) :
    @IsIrreducible _ (zariskiTopology n) (Set.range φ) := by
  let : TopologicalSpace (Fin n → ℂ) := zariskiTopology n
  refine ⟨⟨φ 0, 0, rfl⟩, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro K₁ K₂ hK₁ hK₂ hcov
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnot₁, hnot₂⟩
  rw [Set.not_subset] at hnot₁ hnot₂
  rcases hnot₁ with ⟨_, ⟨t₁, rfl⟩, ht₁⟩
  rcases hnot₂ with ⟨_, ⟨t₂, rfl⟩, ht₂⟩
  rcases (isClosed_iff_exists_zeroLocus K₁).mp hK₁ with ⟨S₁, rfl⟩
  rcases (isClosed_iff_exists_zeroLocus K₂).mp hK₂ with ⟨S₂, rfl⟩
  simp only [OMA.S_mo_391194.zeroLocus, Set.mem_ofPred_eq, not_forall] at ht₁ ht₂
  rcases ht₁ with ⟨f₁, hf₁, hne₁⟩
  rcases ht₂ with ⟨f₂, hf₂, hne₂⟩
  rcases hpoly f₁ with ⟨p₁, hp₁⟩
  rcases hpoly f₂ with ⟨p₂, hp₂⟩
  have hp₁_ne : p₁ ≠ 0 := by
    intro h0
    apply hne₁
    rw [hp₁, h0, Polynomial.eval_zero]
  have hp₂_ne : p₂ ≠ 0 := by
    intro h0
    apply hne₂
    rw [hp₂, h0, Polynomial.eval_zero]
  have hprod_ne : p₁ * p₂ ≠ 0 := mul_ne_zero hp₁_ne hp₂_ne
  apply hprod_ne
  apply poly_eq_zero_of_forall_eval_eq_zero
  intro t
  rw [Polynomial.eval_mul, ← hp₁, ← hp₂]
  rcases hcov ⟨t, rfl⟩ with h1 | h2
  · rw [h1 f₁ hf₁, zero_mul]
  · rw [h2 f₂ hf₂, mul_zero]

lemma closedDim_range_of_poly_param {n : ℕ} (φ : ℂ → Fin n → ℂ)
    (hinj : Function.Injective φ)
    (hcl : @IsClosed _ (zariskiTopology n) (Set.range φ))
    (hpoly : ∀ f : MvPolynomial (Fin n) ℂ, ∃ p : Polynomial ℂ, ∀ t : ℂ, eval (φ t) f = p.eval t) :
    closedDim (Set.range φ) = 1 := by
  let : TopologicalSpace (Fin n → ℂ) := zariskiTopology n
  have hirr : IsIrreducible (Set.range φ) := isIrreducible_range_of_poly_param φ hpoly
  apply le_antisymm
  · rw [closedDim, Order.krullDim_le_one_iff]
    intro C
    rcases (isClosed_iff_exists_zeroLocus C.1).mp C.2.2.1 with ⟨S, hCS⟩
    by_cases hall : ∀ f ∈ S, ∀ t : ℂ, eval (φ t) f = 0
    · right
      intro D hCD
      change D.1 ⊆ C.1
      refine D.2.1.trans ?_
      rw [hCS]
      rintro _ ⟨t, rfl⟩ f hf
      exact hall f hf t
    · left
      push Not at hall
      rcases hall with ⟨f, hf, t₀, hne⟩
      rcases hpoly f with ⟨p, hp⟩
      have hp_ne : p ≠ 0 := by
        intro h0
        apply hne
        rw [hp, h0, Polynomial.eval_zero]
      have hC_sub : C.1 ⊆ φ '' (p.roots.toFinset : Set ℂ) := by
        intro x hx
        rcases C.2.1 hx with ⟨t, rfl⟩
        refine ⟨t, ?_, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
        rw [← hp]
        rw [hCS] at hx
        exact hx f hf
      have hC_fin : C.1.Finite := ((p.roots.toFinset).finite_toSet.image φ).subset hC_sub
      obtain ⟨x, hx⟩ := eq_singleton_of_finite_isIrreducible hC_fin C.2.2.2
      intro D hDC
      change C.1 ⊆ D.1
      obtain ⟨y, hy⟩ := D.2.2.2.nonempty
      have hyx : y = x := by
        have hyC : y ∈ C.1 := hDC hy
        rw [hx] at hyC
        exact hyC
      subst hyx
      rw [hx]
      exact Set.singleton_subset_iff.mpr hy
  · rw [closedDim, Order.one_le_krullDim_iff]
    let C₀ : IrredClosed (Set.range φ) :=
      ⟨{φ 0}, Set.singleton_subset_iff.mpr ⟨0, rfl⟩, isClosed_singleton_zariski (φ 0),
        isIrreducible_singleton⟩
    let C₁ : IrredClosed (Set.range φ) := ⟨Set.range φ, Set.Subset.rfl, hcl, hirr⟩
    refine ⟨C₀, C₁, ?_⟩
    rw [lt_iff_le_and_ne]
    refine ⟨Set.singleton_subset_iff.mpr ⟨0, rfl⟩, ?_⟩
    intro heq
    have hmem : φ 1 ∈ ({φ 0} : Set (Fin n → ℂ)) := by
      have h1 : φ 1 ∈ C₁.1 := ⟨1, rfl⟩
      rw [← heq] at h1
      exact h1
    have h10 : (1 : ℂ) = 0 := hinj hmem
    exact one_ne_zero h10

end PolynomialHelpers

section BinaryEncoding

def binVal {m : ℕ} (u : Fin m → Bool) : ℕ :=
  ∑ i : Fin m, if u i then 2 ^ (i : ℕ) else 0

lemma binVal_lt {m : ℕ} (u : Fin m → Bool) : binVal u < 2 ^ m := by
  induction m with
  | zero => simp [binVal]
  | succ m ih =>
    unfold binVal
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin m, if u i.castSucc then 2 ^ (i : ℕ) else 0) < 2 ^ m :=
      ih (fun i => u i.castSucc)
    cases hlast : u (Fin.last m) <;> simp [Fin.val_castSucc, Fin.val_last, pow_succ] <;> omega

lemma binVal_injective {m : ℕ} : Function.Injective (@binVal m) := by
  induction m with
  | zero =>
    intro u v _
    funext i
    exact i.elim0
  | succ m ih =>
    intro u v huv
    unfold binVal at huv
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at huv
    simp only [Fin.val_castSucc, Fin.val_last] at huv
    have hu : (∑ i : Fin m, if u i.castSucc then 2 ^ (i : ℕ) else 0) < 2 ^ m :=
      binVal_lt (fun i => u i.castSucc)
    have hv : (∑ i : Fin m, if v i.castSucc then 2 ^ (i : ℕ) else 0) < 2 ^ m :=
      binVal_lt (fun i => v i.castSucc)
    have hlast : u (Fin.last m) = v (Fin.last m) := by
      cases hu' : u (Fin.last m) <;> cases hv' : v (Fin.last m) <;>
        simp [hu', hv'] at huv ⊢ <;> omega
    have hinit : (fun i : Fin m => u i.castSucc) = (fun i : Fin m => v i.castSucc) := by
      apply ih
      unfold binVal
      rw [hlast] at huv
      exact Nat.add_right_cancel huv
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hinit j) i

lemma binVal_surj {m : ℕ} {k : ℕ} (hk : k < 2 ^ m) : ∃ u : Fin m → Bool, binVal u = k := by
  induction m generalizing k with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simp [binVal]
    omega
  | succ m ih =>
    by_cases h : k < 2 ^ m
    · obtain ⟨u, hu⟩ := ih h
      refine ⟨Fin.snoc u false, ?_⟩
      unfold binVal
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
      simpa [binVal] using hu
    · have hk' : k - 2 ^ m < 2 ^ m := by rw [pow_succ] at hk; omega
      obtain ⟨u, hu⟩ := ih hk'
      refine ⟨Fin.snoc u true, ?_⟩
      unfold binVal
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_last]
      have hu' : (∑ i : Fin m, if u i then 2 ^ (i : ℕ) else 0) = k - 2 ^ m := hu
      omega

end BinaryEncoding

section Counterexample

def N (m : ℕ) : ℕ := 2 * m + 3

def idxX (m : ℕ) : Fin (N m) := ⟨0, by unfold N; omega⟩
def idxY (m : ℕ) : Fin (N m) := ⟨1, by unfold N; omega⟩
def idxT (m : ℕ) : Fin (N m) := ⟨2, by unfold N; omega⟩
def idxA (m : ℕ) (i : Fin m) : Fin (N m) := ⟨3 + i.1, by unfold N; omega⟩
def idxB (m : ℕ) (i : Fin m) : Fin (N m) := ⟨3 + m + i.1, by unfold N; omega⟩

noncomputable def eqA (m : ℕ) (i : Fin m) : MvPolynomial (Fin (N m)) ℂ :=
  X (idxA m i) * (X (idxA m i) - X (idxT m))

noncomputable def eqB (m : ℕ) (i : Fin m) : MvPolynomial (Fin (N m)) ℂ :=
  X (idxB m i) * (X (idxB m i) - X (idxT m))

noncomputable def eqX (m : ℕ) : MvPolynomial (Fin (N m)) ℂ :=
  X (idxT m) * X (idxX m) - ∑ i : Fin m, C ((2 ^ (i : ℕ) : ℕ) : ℂ) * X (idxA m i)

noncomputable def eqY (m : ℕ) : MvPolynomial (Fin (N m)) ℂ :=
  X (idxT m) * X (idxY m) - ∑ i : Fin m, C ((2 ^ (i : ℕ) : ℕ) : ℂ) * X (idxB m i)

noncomputable def polySet (m : ℕ) : Finset (MvPolynomial (Fin (N m)) ℂ) :=
  {eqX m, eqY m} ∪ Finset.univ.image (eqA m) ∪ Finset.univ.image (eqB m)

lemma totalDegree_sub_le {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  calc (p + -q).totalDegree ≤ max p.totalDegree (-q).totalDegree := MvPolynomial.totalDegree_add _ _
    _ = max p.totalDegree q.totalDegree := by rw [MvPolynomial.totalDegree_neg]

lemma totalDegree_C_mul_X_le {σ : Type*} (c : ℂ) (k : σ) :
    (C c * X k : MvPolynomial σ ℂ).totalDegree ≤ 1 := by
  calc (C c * X k).totalDegree ≤ (C c : MvPolynomial σ ℂ).totalDegree + (X k : MvPolynomial σ ℂ).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ = 0 + 1 := by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    _ = 1 := zero_add 1

lemma polySet_totalDegree_le_two (m : ℕ) :
    ∀ f ∈ polySet m, f.totalDegree ≤ 2 := by
  intro f hf
  simp only [polySet, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and] at hf
  rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
  · unfold eqX
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · calc (X (idxT m) * X (idxX m) : MvPolynomial (Fin (N m)) ℂ).totalDegree
          ≤ (X (idxT m) : MvPolynomial (Fin (N m)) ℂ).totalDegree +
            (X (idxX m) : MvPolynomial (Fin (N m)) ℂ).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = 1 + 1 := by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
        _ = 2 := rfl
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      exact (totalDegree_C_mul_X_le _ _).trans (by omega)
  · unfold eqY
    refine (totalDegree_sub_le _ _).trans (max_le ?_ ?_)
    · calc (X (idxT m) * X (idxY m) : MvPolynomial (Fin (N m)) ℂ).totalDegree
          ≤ (X (idxT m) : MvPolynomial (Fin (N m)) ℂ).totalDegree +
            (X (idxY m) : MvPolynomial (Fin (N m)) ℂ).totalDegree := MvPolynomial.totalDegree_mul _ _
        _ = 1 + 1 := by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
        _ = 2 := rfl
    · refine MvPolynomial.totalDegree_finsetSum_le fun i _ => ?_
      exact (totalDegree_C_mul_X_le _ _).trans (by omega)
  · unfold eqA
    calc (X (idxA m i) * (X (idxA m i) - X (idxT m)) : MvPolynomial (Fin (N m)) ℂ).totalDegree
        ≤ (X (idxA m i) : MvPolynomial (Fin (N m)) ℂ).totalDegree +
          (X (idxA m i) - X (idxT m) : MvPolynomial (Fin (N m)) ℂ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + max (X (idxA m i) : MvPolynomial (Fin (N m)) ℂ).totalDegree
            (X (idxT m) : MvPolynomial (Fin (N m)) ℂ).totalDegree :=
          Nat.add_le_add (by rw [MvPolynomial.totalDegree_X]) (totalDegree_sub_le _ _)
      _ = 2 := by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; decide
  · unfold eqB
    calc (X (idxB m i) * (X (idxB m i) - X (idxT m)) : MvPolynomial (Fin (N m)) ℂ).totalDegree
        ≤ (X (idxB m i) : MvPolynomial (Fin (N m)) ℂ).totalDegree +
          (X (idxB m i) - X (idxT m) : MvPolynomial (Fin (N m)) ℂ).totalDegree :=
            MvPolynomial.totalDegree_mul _ _
      _ ≤ 1 + max (X (idxB m i) : MvPolynomial (Fin (N m)) ℂ).totalDegree
            (X (idxT m) : MvPolynomial (Fin (N m)) ℂ).totalDegree :=
          Nat.add_le_add (by rw [MvPolynomial.totalDegree_X]) (totalDegree_sub_le _ _)
      _ = 2 := by rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; decide

def planePt (m : ℕ) (x y : ℂ) : Fin (N m) → ℂ := fun k =>
  if k = idxX m then x
  else if k = idxY m then y
  else 0

lemma planePt_idxX (m : ℕ) (x y : ℂ) : planePt m x y (idxX m) = x := by
  simp [planePt]

lemma planePt_idxY (m : ℕ) (x y : ℂ) : planePt m x y (idxY m) = y := by
  have h : idxY m ≠ idxX m := by intro h; exact absurd (congrArg Fin.val h) (by simp [idxX, idxY])
  simp [planePt, h]

lemma planePt_idxT (m : ℕ) (x y : ℂ) : planePt m x y (idxT m) = 0 := by
  have h1 : idxT m ≠ idxX m := by intro h; exact absurd (congrArg Fin.val h) (by simp [idxX, idxT])
  have h2 : idxT m ≠ idxY m := by intro h; exact absurd (congrArg Fin.val h) (by simp [idxY, idxT])
  simp [planePt, h1, h2]

lemma planePt_idxA (m : ℕ) (x y : ℂ) (i : Fin m) : planePt m x y (idxA m i) = 0 := by
  have h1 : idxA m i ≠ idxX m := by intro h; have := congrArg Fin.val h; simp [idxX, idxA] at this
  have h2 : idxA m i ≠ idxY m := by intro h; have := congrArg Fin.val h; simp [idxY, idxA] at this; omega
  simp [planePt, h1, h2]

lemma planePt_idxB (m : ℕ) (x y : ℂ) (i : Fin m) : planePt m x y (idxB m i) = 0 := by
  have h1 : idxB m i ≠ idxX m := by intro h; have := congrArg Fin.val h; simp [idxX, idxB] at this
  have h2 : idxB m i ≠ idxY m := by intro h; have := congrArg Fin.val h; simp [idxY, idxB] at this; omega
  simp [planePt, h1, h2]

def planeSet (m : ℕ) : Set (Fin (N m) → ℂ) :=
  {z | z (idxT m) = 0 ∧ (∀ i : Fin m, z (idxA m i) = 0) ∧ (∀ i : Fin m, z (idxB m i) = 0)}

lemma planePt_mem_planeSet (m : ℕ) (x y : ℂ) : planePt m x y ∈ planeSet m :=
  ⟨planePt_idxT m x y, planePt_idxA m x y, planePt_idxB m x y⟩

lemma eq_planePt_of_mem_planeSet {m : ℕ} {z : Fin (N m) → ℂ} (hz : z ∈ planeSet m) :
    z = planePt m (z (idxX m)) (z (idxY m)) := by
  funext k
  rcases hz with ⟨hT, hA, hB⟩
  by_cases h0 : k = idxX m
  · subst h0; simp [planePt_idxX]
  · by_cases h1 : k = idxY m
    · subst h1; simp [planePt_idxY]
    · by_cases h2 : k = idxT m
      · subst h2; rw [hT, planePt_idxT]
      · have hk2 : k.1 ≠ 0 ∧ k.1 ≠ 1 ∧ k.1 ≠ 2 := by
          refine ⟨?_, ?_, ?_⟩
          · intro h; exact h0 (Fin.ext h)
          · intro h; exact h1 (Fin.ext h)
          · intro h; exact h2 (Fin.ext h)
        by_cases h3 : k.1 < 3 + m
        · have hkA : k = idxA m ⟨k.1 - 3, by omega⟩ := Fin.ext (by simp [idxA]; omega)
          rw [hkA, hA, planePt_idxA]
        · have hkB : k = idxB m ⟨k.1 - (3 + m), by have := k.2; unfold N at this; omega⟩ :=
            Fin.ext (by simp [idxB]; omega)
          rw [hkB, hB, planePt_idxB]

lemma isClosed_planeSet (m : ℕ) : @IsClosed _ (zariskiTopology (N m)) (planeSet m) := by
  rw [isClosed_iff_exists_zeroLocus]
  refine ⟨{X (idxT m)} ∪ Set.range (fun i : Fin m => X (idxA m i)) ∪
    Set.range (fun i : Fin m => X (idxB m i)), ?_⟩
  ext z
  simp only [planeSet, OMA.S_mo_391194.zeroLocus, Set.mem_ofPred_eq, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨hT, hA, hB⟩ f ((rfl | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · simpa using hT
    · simpa using hA i
    · simpa using hB i
  · intro hz
    refine ⟨?_, ?_, ?_⟩
    · simpa using hz (X (idxT m)) (Or.inl (Or.inl rfl))
    · intro i; simpa using hz (X (idxA m i)) (Or.inl (Or.inr ⟨i, rfl⟩))
    · intro i; simpa using hz (X (idxB m i)) (Or.inr ⟨i, rfl⟩)

def linePt (m : ℕ) (u v : Fin m → Bool) (t : ℂ) : Fin (N m) → ℂ := fun k =>
  if k = idxX m then (binVal u : ℂ)
  else if k = idxY m then (binVal v : ℂ)
  else if k = idxT m then t
  else if h1 : 3 ≤ k.1 ∧ k.1 < 3 + m then
    if u ⟨k.1 - 3, by omega⟩ then t else 0
  else if h2 : 3 + m ≤ k.1 ∧ k.1 < 3 + 2 * m then
    if v ⟨k.1 - (3 + m), by omega⟩ then t else 0
  else 0

lemma linePt_idxX (m : ℕ) (u v : Fin m → Bool) (t : ℂ) :
    linePt m u v t (idxX m) = (binVal u : ℂ) := by
  simp [linePt]

lemma linePt_idxY (m : ℕ) (u v : Fin m → Bool) (t : ℂ) :
    linePt m u v t (idxY m) = (binVal v : ℂ) := by
  have h : idxY m ≠ idxX m := by intro h; exact absurd (congrArg Fin.val h) (by simp [idxX, idxY])
  simp [linePt, h]

lemma linePt_idxT (m : ℕ) (u v : Fin m → Bool) (t : ℂ) :
    linePt m u v t (idxT m) = t := by
  have h1 : idxT m ≠ idxX m := by intro h; exact absurd (congrArg Fin.val h) (by simp [idxX, idxT])
  have h2 : idxT m ≠ idxY m := by intro h; exact absurd (congrArg Fin.val h) (by simp [idxY, idxT])
  simp [linePt, h1, h2]

lemma linePt_idxA (m : ℕ) (u v : Fin m → Bool) (t : ℂ) (i : Fin m) :
    linePt m u v t (idxA m i) = if u i then t else 0 := by
  have h1 : idxA m i ≠ idxX m := by intro h; have := congrArg Fin.val h; simp [idxX, idxA] at this
  have h2 : idxA m i ≠ idxY m := by intro h; have := congrArg Fin.val h; simp [idxY, idxA] at this; omega
  have h3 : idxA m i ≠ idxT m := by intro h; have := congrArg Fin.val h; simp [idxT, idxA] at this; omega
  have h4 : 3 ≤ (idxA m i).1 ∧ (idxA m i).1 < 3 + m := by simp [idxA]
  unfold linePt
  rw [if_neg h1, if_neg h2, if_neg h3, dif_pos h4]
  have hidx : (⟨(idxA m i).1 - 3, by omega⟩ : Fin m) = i := Fin.ext (by simp [idxA])
  rw [hidx]

lemma linePt_idxB (m : ℕ) (u v : Fin m → Bool) (t : ℂ) (i : Fin m) :
    linePt m u v t (idxB m i) = if v i then t else 0 := by
  have h1 : idxB m i ≠ idxX m := by intro h; have := congrArg Fin.val h; simp [idxX, idxB] at this
  have h2 : idxB m i ≠ idxY m := by intro h; have := congrArg Fin.val h; simp [idxY, idxB] at this; omega
  have h3 : idxB m i ≠ idxT m := by intro h; have := congrArg Fin.val h; simp [idxT, idxB] at this; omega
  have h4 : ¬ (3 ≤ (idxB m i).1 ∧ (idxB m i).1 < 3 + m) := by simp [idxB]
  have h5 : 3 + m ≤ (idxB m i).1 ∧ (idxB m i).1 < 3 + 2 * m := by simp [idxB]; omega
  unfold linePt
  rw [if_neg h1, if_neg h2, if_neg h3, dif_neg h4, dif_pos h5]
  have hidx : (⟨(idxB m i).1 - (3 + m), by omega⟩ : Fin m) = i := Fin.ext (by simp [idxB])
  rw [hidx]

lemma linePt_zero (m : ℕ) (u v : Fin m → Bool) :
    linePt m u v 0 = planePt m (binVal u : ℂ) (binVal v : ℂ) := by
  funext k
  by_cases h0 : k = idxX m
  · subst h0; rw [linePt_idxX, planePt_idxX]
  · by_cases h1 : k = idxY m
    · subst h1; rw [linePt_idxY, planePt_idxY]
    · by_cases h2 : k = idxT m
      · subst h2; rw [linePt_idxT, planePt_idxT]
      · have hk2 : k.1 ≠ 0 ∧ k.1 ≠ 1 ∧ k.1 ≠ 2 :=
          ⟨fun h => h0 (Fin.ext h), fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h)⟩
        by_cases h3 : k.1 < 3 + m
        · have hkA : k = idxA m ⟨k.1 - 3, by omega⟩ := Fin.ext (by simp [idxA]; omega)
          rw [hkA, linePt_idxA, planePt_idxA]; simp
        · have hkB : k = idxB m ⟨k.1 - (3 + m), by have := k.2; unfold N at this; omega⟩ :=
            Fin.ext (by simp [idxB]; omega)
          rw [hkB, linePt_idxB, planePt_idxB]; simp

def lineSet (m : ℕ) (u v : Fin m → Bool) : Set (Fin (N m) → ℂ) :=
  Set.range (linePt m u v)

lemma linePt_injective (m : ℕ) (u v : Fin m → Bool) : Function.Injective (linePt m u v) := by
  intro t₁ t₂ h
  have := congrFun h (idxT m)
  rwa [linePt_idxT, linePt_idxT] at this

lemma linePt_poly_param (m : ℕ) (u v : Fin m → Bool) :
    ∀ f : MvPolynomial (Fin (N m)) ℂ, ∃ p : Polynomial ℂ, ∀ t : ℂ, eval (linePt m u v t) f = p.eval t := by
  intro f
  let vec : Fin (N m) → Polynomial ℂ := fun k =>
    if k = idxX m then Polynomial.C (binVal u : ℂ)
    else if k = idxY m then Polynomial.C (binVal v : ℂ)
    else if k = idxT m then Polynomial.X
    else if h1 : 3 ≤ k.1 ∧ k.1 < 3 + m then
      if u ⟨k.1 - 3, by omega⟩ then Polynomial.X else 0
    else if h2 : 3 + m ≤ k.1 ∧ k.1 < 3 + 2 * m then
      if v ⟨k.1 - (3 + m), by omega⟩ then Polynomial.X else 0
    else 0
  refine ⟨MvPolynomial.aeval vec f, fun t => ?_⟩
  rw [eval_aeval_poly]
  refine congrArg (fun p => MvPolynomial.eval p f) (funext fun k => ?_)
  simp only [vec, linePt]
  split_ifs <;> simp

lemma isClosed_lineSet (m : ℕ) (u v : Fin m → Bool) :
    @IsClosed _ (zariskiTopology (N m)) (lineSet m u v) := by
  rw [isClosed_iff_exists_zeroLocus]
  let S : Set (MvPolynomial (Fin (N m)) ℂ) :=
    {X (idxX m) - C (binVal u : ℂ), X (idxY m) - C (binVal v : ℂ)} ∪
    Set.range (fun i : Fin m => X (idxA m i) - if u i then X (idxT m) else 0) ∪
    Set.range (fun i : Fin m => X (idxB m i) - if v i then X (idxT m) else 0)
  refine ⟨S, ?_⟩
  ext z
  constructor
  · rintro ⟨t, rfl⟩ f hf
    simp only [S, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hf
    rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · simp [linePt_idxX]
    · simp [linePt_idxY]
    · cases hui : u i <;> simp [linePt_idxA, linePt_idxT, hui]
    · cases hvi : v i <;> simp [linePt_idxB, linePt_idxT, hvi]
  · intro hz
    refine ⟨z (idxT m), ?_⟩
    have hX : z (idxX m) = (binVal u : ℂ) := by
      have h := hz (X (idxX m) - C (binVal u : ℂ)) (by simp [S])
      simpa [sub_eq_zero] using h
    have hY : z (idxY m) = (binVal v : ℂ) := by
      have h := hz (X (idxY m) - C (binVal v : ℂ)) (by simp [S])
      simpa [sub_eq_zero] using h
    have hA : ∀ i : Fin m, z (idxA m i) = if u i then z (idxT m) else 0 := by
      intro i
      have h := hz (X (idxA m i) - if u i then X (idxT m) else 0)
        (Or.inl (Or.inr ⟨i, rfl⟩))
      cases hui : u i <;> simpa [hui, sub_eq_zero] using h
    have hB : ∀ i : Fin m, z (idxB m i) = if v i then z (idxT m) else 0 := by
      intro i
      have h := hz (X (idxB m i) - if v i then X (idxT m) else 0)
        (Or.inr ⟨i, rfl⟩)
      cases hvi : v i <;> simpa [hvi, sub_eq_zero] using h
    funext k
    by_cases h0 : k = idxX m
    · subst h0; rw [linePt_idxX, hX]
    · by_cases h1 : k = idxY m
      · subst h1; rw [linePt_idxY, hY]
      · by_cases h2 : k = idxT m
        · subst h2; rw [linePt_idxT]
        · have hk2 : k.1 ≠ 0 ∧ k.1 ≠ 1 ∧ k.1 ≠ 2 :=
            ⟨fun h => h0 (Fin.ext h), fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h)⟩
          by_cases h3 : k.1 < 3 + m
          · have hkA : k = idxA m ⟨k.1 - 3, by omega⟩ := Fin.ext (by simp [idxA]; omega)
            rw [hkA, linePt_idxA, hA]
          · have hkB : k = idxB m ⟨k.1 - (3 + m), by have := k.2; unfold N at this; omega⟩ :=
              Fin.ext (by simp [idxB]; omega)
            rw [hkB, linePt_idxB, hB]

lemma isIrreducible_lineSet (m : ℕ) (u v : Fin m → Bool) :
    @IsIrreducible _ (zariskiTopology (N m)) (lineSet m u v) :=
  isIrreducible_range_of_poly_param (linePt m u v) (linePt_poly_param m u v)

lemma closedDim_lineSet (m : ℕ) (u v : Fin m → Bool) :
    closedDim (lineSet m u v) = 1 :=
  closedDim_range_of_poly_param (linePt m u v) (linePt_injective m u v)
    (isClosed_lineSet m u v) (linePt_poly_param m u v)

lemma planeSegment_poly_param (m : ℕ) (x₁ y₁ x₂ y₂ : ℂ) :
    ∀ f : MvPolynomial (Fin (N m)) ℂ, ∃ p : Polynomial ℂ, ∀ t : ℂ,
      eval (planePt m (x₁ + t * (x₂ - x₁)) (y₁ + t * (y₂ - y₁))) f = p.eval t := by
  intro f
  let vec : Fin (N m) → Polynomial ℂ := fun k =>
    if k = idxX m then Polynomial.C x₁ + Polynomial.X * Polynomial.C (x₂ - x₁)
    else if k = idxY m then Polynomial.C y₁ + Polynomial.X * Polynomial.C (y₂ - y₁)
    else 0
  refine ⟨MvPolynomial.aeval vec f, fun t => ?_⟩
  rw [eval_aeval_poly]
  refine congrArg (fun p => MvPolynomial.eval p f) (funext fun k => ?_)
  simp only [vec, planePt]
  split_ifs <;> simp

lemma isIrreducible_planeSet (m : ℕ) :
    @IsIrreducible _ (zariskiTopology (N m)) (planeSet m) := by
  let : TopologicalSpace (Fin (N m) → ℂ) := zariskiTopology (N m)
  refine ⟨⟨planePt m 0 0, planePt_mem_planeSet m 0 0⟩, ?_⟩
  rw [isPreirreducible_iff_isClosed_union_isClosed]
  intro K₁ K₂ hK₁ hK₂ hcov
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnot₁, hnot₂⟩
  rw [Set.not_subset] at hnot₁ hnot₂
  rcases hnot₁ with ⟨z₁, hz₁P, hz₁K⟩
  rcases hnot₂ with ⟨z₂, hz₂P, hz₂K⟩
  rw [eq_planePt_of_mem_planeSet hz₁P] at hz₁K
  rw [eq_planePt_of_mem_planeSet hz₂P] at hz₂K
  set x₁ := z₁ (idxX m)
  set y₁ := z₁ (idxY m)
  set x₂ := z₂ (idxX m)
  set y₂ := z₂ (idxY m)
  rcases (isClosed_iff_exists_zeroLocus K₁).mp hK₁ with ⟨S₁, rfl⟩
  rcases (isClosed_iff_exists_zeroLocus K₂).mp hK₂ with ⟨S₂, rfl⟩
  simp only [OMA.S_mo_391194.zeroLocus, Set.mem_ofPred_eq, not_forall] at hz₁K hz₂K
  rcases hz₁K with ⟨f₁, hf₁, hne₁⟩
  rcases hz₂K with ⟨f₂, hf₂, hne₂⟩
  rcases planeSegment_poly_param m x₁ y₁ x₂ y₂ f₁ with ⟨p₁, hp₁⟩
  rcases planeSegment_poly_param m x₁ y₁ x₂ y₂ f₂ with ⟨p₂, hp₂⟩
  have hp₁_ne : p₁ ≠ 0 := by
    intro h0
    apply hne₁
    have := hp₁ 0
    simp [h0] at this
    exact this
  have hp₂_ne : p₂ ≠ 0 := by
    intro h0
    apply hne₂
    have := hp₂ 1
    simp [h0] at this
    exact this
  apply mul_ne_zero hp₁_ne hp₂_ne
  apply poly_eq_zero_of_forall_eval_eq_zero
  intro t
  rw [Polynomial.eval_mul, ← hp₁, ← hp₂]
  rcases hcov (planePt_mem_planeSet m (x₁ + t * (x₂ - x₁)) (y₁ + t * (y₂ - y₁))) with h1 | h2
  · rw [h1 f₁ hf₁, zero_mul]
  · rw [h2 f₂ hf₂, mul_zero]

lemma two_le_closedDim_planeSet (m : ℕ) : (2 : WithBot ℕ∞) ≤ closedDim (planeSet m) := by
  let : TopologicalSpace (Fin (N m) → ℂ) := zariskiTopology (N m)
  let L0 : Set (Fin (N m) → ℂ) := Set.range (fun t : ℂ => planePt m t 0)
  have hL0_sub : L0 ⊆ planeSet m := by
    rintro _ ⟨t, rfl⟩
    exact planePt_mem_planeSet m t 0
  have hL0_cl : IsClosed L0 := by
    rw [isClosed_iff_exists_zeroLocus]
    refine ⟨{X (idxY m), X (idxT m)} ∪ Set.range (fun i : Fin m => X (idxA m i)) ∪
      Set.range (fun i : Fin m => X (idxB m i)), ?_⟩
    ext z
    constructor
    · rintro ⟨t, rfl⟩ f hf
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hf
      rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · simp [planePt_idxY]
      · simp [planePt_idxT]
      · simp [planePt_idxA]
      · simp [planePt_idxB]
    · intro hz
      refine ⟨z (idxX m), ?_⟩
      have hP : z ∈ planeSet m := by
        refine ⟨?_, ?_, ?_⟩
        · simpa using hz (X (idxT m)) (by simp)
        · intro i; simpa using hz (X (idxA m i)) (Or.inl (Or.inr ⟨i, rfl⟩))
        · intro i; simpa using hz (X (idxB m i)) (Or.inr ⟨i, rfl⟩)
      have hY : z (idxY m) = 0 := by simpa using hz (X (idxY m)) (by simp)
      have hEq := eq_planePt_of_mem_planeSet hP
      rw [hY] at hEq
      exact hEq.symm
  have hL0_irr : IsIrreducible L0 := by
    apply isIrreducible_range_of_poly_param (fun t : ℂ => planePt m t 0)
    intro f
    rcases planeSegment_poly_param m 0 0 1 0 f with ⟨p, hp⟩
    refine ⟨p, fun t => ?_⟩
    simpa using hp t
  let C0 : IrredClosed (planeSet m) :=
    ⟨{planePt m 0 0}, Set.singleton_subset_iff.mpr (planePt_mem_planeSet m 0 0),
      isClosed_singleton_zariski _, isIrreducible_singleton⟩
  let C1 : IrredClosed (planeSet m) := ⟨L0, hL0_sub, hL0_cl, hL0_irr⟩
  let C2 : IrredClosed (planeSet m) := ⟨planeSet m, Set.Subset.rfl, isClosed_planeSet m, isIrreducible_planeSet m⟩
  have h01 : C0 < C1 := by
    rw [lt_iff_le_and_ne]
    refine ⟨Set.singleton_subset_iff.mpr ⟨0, rfl⟩, ?_⟩
    intro heq
    have hmem : planePt m 1 0 ∈ ({planePt m 0 0} : Set (Fin (N m) → ℂ)) := by
      have h1 : planePt m 1 0 ∈ C1.1 := ⟨1, rfl⟩
      rw [← heq] at h1
      exact h1
    have h10 : (1 : ℂ) = 0 := by
      have := congrFun hmem (idxX m)
      simpa [planePt_idxX] using this
    exact one_ne_zero h10
  have h12 : C1 < C2 := by
    rw [lt_iff_le_and_ne]
    refine ⟨hL0_sub, ?_⟩
    intro heq
    have hmem : planePt m 0 1 ∈ L0 := by
      have h1 : planePt m 0 1 ∈ C2.1 := planePt_mem_planeSet m 0 1
      rw [← heq] at h1
      exact h1
    rcases hmem with ⟨t, ht⟩
    have h10 : (0 : ℂ) = 1 := by
      have := congrFun ht (idxY m)
      simpa [planePt_idxY] using this
    exact zero_ne_one h10
  let s : LTSeries (IrredClosed (planeSet m)) :=
    { length := 2
      toFun := ![C0, C1, C2]
      step := fun i => by
        fin_cases i
        · exact h01
        · exact h12 }
  exact Order.LTSeries.length_le_krullDim s

def Vset (m : ℕ) : Set (Fin (N m) → ℂ) :=
  zeroLocus (polySet m : Set (MvPolynomial (Fin (N m)) ℂ))

lemma sum_binVal_mul_t {m : ℕ} (u : Fin m → Bool) (t : ℂ) :
    (∑ i : Fin m, ((2 ^ (i : ℕ) : ℕ) : ℂ) * if u i then t else 0) = t * (binVal u : ℂ) := by
  unfold binVal
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases u i <;> simp [mul_comm]

lemma Vset_eq_union (m : ℕ) :
    Vset m = planeSet m ∪ ⋃ p : (Fin m → Bool) × (Fin m → Bool), lineSet m p.1 p.2 := by
  ext z
  constructor
  · intro hz
    have hX : z (idxT m) * z (idxX m) = ∑ i : Fin m, ((2 ^ (i : ℕ) : ℕ) : ℂ) * z (idxA m i) := by
      have h := hz (eqX m) (by simp [polySet])
      simpa [eqX, sub_eq_zero] using h
    have hY : z (idxT m) * z (idxY m) = ∑ i : Fin m, ((2 ^ (i : ℕ) : ℕ) : ℂ) * z (idxB m i) := by
      have h := hz (eqY m) (by simp [polySet])
      simpa [eqY, sub_eq_zero] using h
    have hA : ∀ i : Fin m, z (idxA m i) * (z (idxA m i) - z (idxT m)) = 0 := by
      intro i
      have h := hz (eqA m i) (by simp [polySet])
      simpa [eqA] using h
    have hB : ∀ i : Fin m, z (idxB m i) * (z (idxB m i) - z (idxT m)) = 0 := by
      intro i
      have h := hz (eqB m i) (by simp [polySet])
      simpa [eqB] using h
    by_cases ht : z (idxT m) = 0
    · left
      refine ⟨ht, ?_, ?_⟩
      · intro i
        have hi := hA i
        rw [ht, sub_zero, mul_self_eq_zero] at hi
        exact hi
      · intro i
        have hi := hB i
        rw [ht, sub_zero, mul_self_eq_zero] at hi
        exact hi
    · right
      let u : Fin m → Bool := fun i => @decide (z (idxA m i) = z (idxT m)) (Classical.dec _)
      let v : Fin m → Bool := fun i => @decide (z (idxB m i) = z (idxT m)) (Classical.dec _)
      have hAu : ∀ i : Fin m, z (idxA m i) = if u i then z (idxT m) else 0 := by
        intro i
        rcases mul_eq_zero.mp (hA i) with h0 | h1
        · by_cases heq : z (idxA m i) = z (idxT m)
          · exact absurd (h0.symm.trans heq) (Ne.symm ht)
          · simp [u, heq, h0]
        · have heq : z (idxA m i) = z (idxT m) := sub_eq_zero.mp h1
          simp [u, heq]
      have hBv : ∀ i : Fin m, z (idxB m i) = if v i then z (idxT m) else 0 := by
        intro i
        rcases mul_eq_zero.mp (hB i) with h0 | h1
        · by_cases heq : z (idxB m i) = z (idxT m)
          · exact absurd (h0.symm.trans heq) (Ne.symm ht)
          · simp [v, heq, h0]
        · have heq : z (idxB m i) = z (idxT m) := sub_eq_zero.mp h1
          simp [v, heq]
      have hXu : z (idxX m) = (binVal u : ℂ) := by
        have h1 : z (idxT m) * z (idxX m) = z (idxT m) * (binVal u : ℂ) := by
          rw [hX, ← sum_binVal_mul_t u (z (idxT m))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hAu i]
        exact mul_left_cancel₀ ht h1
      have hYv : z (idxY m) = (binVal v : ℂ) := by
        have h1 : z (idxT m) * z (idxY m) = z (idxT m) * (binVal v : ℂ) := by
          rw [hY, ← sum_binVal_mul_t v (z (idxT m))]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hBv i]
        exact mul_left_cancel₀ ht h1
      refine Set.mem_iUnion.mpr ⟨(u, v), z (idxT m), ?_⟩
      funext k
      by_cases h0 : k = idxX m
      · subst h0; rw [linePt_idxX, hXu]
      · by_cases h1 : k = idxY m
        · subst h1; rw [linePt_idxY, hYv]
        · by_cases h2 : k = idxT m
          · subst h2; rw [linePt_idxT]
          · have hk2 : k.1 ≠ 0 ∧ k.1 ≠ 1 ∧ k.1 ≠ 2 :=
              ⟨fun h => h0 (Fin.ext h), fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h)⟩
            by_cases h3 : k.1 < 3 + m
            · have hkA : k = idxA m ⟨k.1 - 3, by omega⟩ := Fin.ext (by simp [idxA]; omega)
              rw [hkA, linePt_idxA, hAu]
            · have hkB : k = idxB m ⟨k.1 - (3 + m), by have := k.2; unfold N at this; omega⟩ :=
                Fin.ext (by simp [idxB]; omega)
              rw [hkB, linePt_idxB, hBv]
  · rintro (hz | hz)
    · rcases hz with ⟨hT, hA, hB⟩
      intro f hf
      simp only [Finset.mem_coe, polySet, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · simp [eqX, hT, hA]
      · simp [eqY, hT, hB]
      · simp [eqA, hT, hA]
      · simp [eqB, hT, hB]
    · rcases Set.mem_iUnion.mp hz with ⟨⟨u, v⟩, t, rfl⟩
      intro f hf
      simp only [Finset.mem_coe, polySet, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hf
      rcases hf with ((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · simp only [eqX, map_sub, map_mul, eval_X, map_sum, eval_C, linePt_idxT, linePt_idxX,
          linePt_idxA]
        rw [sum_binVal_mul_t, sub_self]
      · simp only [eqY, map_sub, map_mul, eval_X, map_sum, eval_C, linePt_idxT, linePt_idxY,
          linePt_idxB]
        rw [sum_binVal_mul_t, sub_self]
      · simp only [eqA, map_mul, map_sub, eval_X, linePt_idxA, linePt_idxT]
        cases u i <;> simp
      · simp only [eqB, map_mul, map_sub, eval_X, linePt_idxB, linePt_idxT]
        cases v i <;> simp

lemma irredClosed_Vset_subset (m : ℕ) (C : IrredClosed (Vset m)) :
    C.1 ⊆ planeSet m ∨ ∃ u v : Fin m → Bool, C.1 ⊆ lineSet m u v := by
  let : TopologicalSpace (Fin (N m) → ℂ) := zariskiTopology (N m)
  let fam : Finset (Set (Fin (N m) → ℂ)) :=
    insert (planeSet m) (Finset.univ.image (fun p : (Fin m → Bool) × (Fin m → Bool) => lineSet m p.1 p.2))
  have hcl : ∀ z ∈ fam, IsClosed z := by
    intro z hz
    simp only [fam, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with rfl | ⟨⟨u, v⟩, rfl⟩
    · exact isClosed_planeSet m
    · exact isClosed_lineSet m u v
  have hcov : C.1 ⊆ ⋃₀ (fam : Set (Set (Fin (N m) → ℂ))) := by
    intro x hx
    have hxV : x ∈ Vset m := C.2.1 hx
    rw [Vset_eq_union] at hxV
    rcases hxV with hP | hL
    · exact ⟨planeSet m, Finset.mem_coe.mpr (Finset.mem_insert_self _ _), hP⟩
    · rcases Set.mem_iUnion.mp hL with ⟨⟨u, v⟩, hxL⟩
      refine ⟨lineSet m u v, Finset.mem_coe.mpr (Finset.mem_insert_of_mem ?_), hxL⟩
      exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
  obtain ⟨z, hz, hCz⟩ := (isIrreducible_iff_sUnion_isClosed.mp C.2.2.2) fam hcl hcov
  simp only [fam, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
  rcases hz with rfl | ⟨⟨u, v⟩, rfl⟩
  · exact Or.inl hCz
  · exact Or.inr ⟨u, v, hCz⟩

lemma not_planeSet_subset_lineSet (m : ℕ) (u v : Fin m → Bool) :
    ¬ planeSet m ⊆ lineSet m u v := by
  intro hsub
  have hmem : planePt m ((binVal u : ℂ) + 1) 0 ∈ lineSet m u v :=
    hsub (planePt_mem_planeSet m _ 0)
  rcases hmem with ⟨t, ht⟩
  have hx := congrFun ht (idxX m)
  rw [linePt_idxX, planePt_idxX] at hx
  have h01 : (0 : ℂ) = 1 := by
    have := sub_eq_zero.mpr hx
    simpa using this
  exact zero_ne_one h01

lemma not_lineSet_subset_planeSet (m : ℕ) (u v : Fin m → Bool) :
    ¬ lineSet m u v ⊆ planeSet m := by
  intro hsub
  have hmem : linePt m u v 1 ∈ planeSet m := hsub ⟨1, rfl⟩
  have hT : linePt m u v 1 (idxT m) = 0 := hmem.1
  rw [linePt_idxT] at hT
  exact one_ne_zero hT

lemma eq_of_lineSet_subset_lineSet {m : ℕ} {u v u' v' : Fin m → Bool}
    (hsub : lineSet m u v ⊆ lineSet m u' v') : u = u' ∧ v = v' := by
  have hmem : linePt m u v 0 ∈ lineSet m u' v' := hsub ⟨0, rfl⟩
  rcases hmem with ⟨t, ht⟩
  have hx := congrFun ht (idxX m)
  have hy := congrFun ht (idxY m)
  rw [linePt_idxX, linePt_idxX] at hx
  rw [linePt_idxY, linePt_idxY] at hy
  exact ⟨binVal_injective (Nat.cast_injective hx.symm), binVal_injective (Nat.cast_injective hy.symm)⟩

lemma isIrredComponent_planeSet (m : ℕ) : IsIrredComponent (Vset m) (planeSet m) := by
  have hsub : planeSet m ⊆ Vset m := by
    rw [Vset_eq_union]
    exact Set.subset_union_left
  refine ⟨⟨hsub, isClosed_planeSet m, isIrreducible_planeSet m⟩, ?_⟩
  intro C hPC
  rcases irredClosed_Vset_subset m C with hCP | ⟨u, v, hCL⟩
  · exact hCP
  · exact absurd (Set.Subset.trans hPC hCL) (not_planeSet_subset_lineSet m u v)

lemma isIrredComponent_lineSet (m : ℕ) (u v : Fin m → Bool) :
    IsIrredComponent (Vset m) (lineSet m u v) := by
  have hsub : lineSet m u v ⊆ Vset m := by
    rw [Vset_eq_union]
    exact (Set.subset_iUnion (fun p : (Fin m → Bool) × (Fin m → Bool) => lineSet m p.1 p.2) (u, v)).trans
      Set.subset_union_right
  refine ⟨⟨hsub, isClosed_lineSet m u v, isIrreducible_lineSet m u v⟩, ?_⟩
  intro C hLC
  rcases irredClosed_Vset_subset m C with hCP | ⟨u', v', hCL'⟩
  · exact absurd (Set.Subset.trans hLC hCP) (not_lineSet_subset_planeSet m u v)
  · rcases eq_of_lineSet_subset_lineSet (Set.Subset.trans hLC hCL') with ⟨rfl, rfl⟩
    exact hCL'

lemma isIrredComponent_Vset_iff (m : ℕ) (C : Set (Fin (N m) → ℂ)) :
    IsIrredComponent (Vset m) C ↔ C = planeSet m ∨ ∃ u v : Fin m → Bool, C = lineSet m u v := by
  constructor
  · rintro ⟨hC, hmax⟩
    rcases irredClosed_Vset_subset m ⟨C, hC⟩ with hCP | ⟨u, v, hCL⟩
    · left
      have hP_sub : planeSet m ⊆ Vset m := by rw [Vset_eq_union]; exact Set.subset_union_left
      let P' : IrredClosed (Vset m) := ⟨planeSet m, hP_sub, isClosed_planeSet m, isIrreducible_planeSet m⟩
      exact Set.Subset.antisymm hCP (hmax (b := P') hCP)
    · right
      refine ⟨u, v, ?_⟩
      have hL_sub : lineSet m u v ⊆ Vset m := by
        rw [Vset_eq_union]
        exact (Set.subset_iUnion (fun p : (Fin m → Bool) × (Fin m → Bool) => lineSet m p.1 p.2) (u, v)).trans
          Set.subset_union_right
      let L' : IrredClosed (Vset m) := ⟨lineSet m u v, hL_sub, isClosed_lineSet m u v, isIrreducible_lineSet m u v⟩
      exact Set.Subset.antisymm hCL (hmax (b := L') hCL)
  · rintro (rfl | ⟨u, v, rfl⟩)
    · exact isIrredComponent_planeSet m
    · exact isIrredComponent_lineSet m u v

lemma closedDim_Vset_eq_planeSet (m : ℕ) : closedDim (Vset m) = closedDim (planeSet m) := by
  apply le_antisymm
  · unfold closedDim Order.krullDim
    apply sSup_le
    rintro _ ⟨s, rfl⟩
    rcases irredClosed_Vset_subset m s.last with hP | ⟨u, v, hL⟩
    · let s' : LTSeries (IrredClosed (planeSet m)) :=
        { length := s.length
          toFun := fun i => ⟨(s i).1, Set.Subset.trans (s.monotone (Fin.le_last i)) hP, (s i).2.2.1, (s i).2.2.2⟩
          step := fun i => s.step i }
      exact Order.LTSeries.length_le_krullDim s'
    · let s' : LTSeries (IrredClosed (lineSet m u v)) :=
        { length := s.length
          toFun := fun i => ⟨(s i).1, Set.Subset.trans (s.monotone (Fin.le_last i)) hL, (s i).2.2.1, (s i).2.2.2⟩
          step := fun i => s.step i }
      have h1 : (s.length : WithBot ℕ∞) ≤ 1 := by
        have hle : (s'.length : WithBot ℕ∞) ≤ closedDim (lineSet m u v) :=
          Order.LTSeries.length_le_krullDim s'
        rwa [closedDim_lineSet] at hle
      have h12 : (1 : WithBot ℕ∞) ≤ 2 := by decide
      exact h1.trans (h12.trans (two_le_closedDim_planeSet m))
  · apply closedDim_mono
    rw [Vset_eq_union]
    exact Set.subset_union_left

lemma not_isPureDimensional_Vset (m : ℕ) : ¬ IsPureDimensional (Vset m) := by
  intro hpure
  let u0 : Fin m → Bool := fun _ => false
  have heq := hpure (planeSet m) (lineSet m u0 u0)
    (isIrredComponent_planeSet m) (isIrredComponent_lineSet m u0 u0)
  rw [closedDim_lineSet] at heq
  have h2 := two_le_closedDim_planeSet m
  rw [heq] at h2
  exact absurd h2 (by decide)

lemma lineSet_subset_lowerUnion (m : ℕ) (u v : Fin m → Bool) :
    lineSet m u v ⊆ lowerUnion (Vset m) := by
  intro x hx
  refine ⟨lineSet m u v, ⟨isIrredComponent_lineSet m u v, ?_⟩, hx⟩
  rw [closedDim_lineSet, closedDim_Vset_eq_planeSet]
  have h12 : (1 : WithBot ℕ∞) < 2 := by decide
  exact lt_of_lt_of_le h12 (two_le_closedDim_planeSet m)

lemma lowerMaxDim_Vset (m : ℕ) : lowerMaxDim (Vset m) = 1 := by
  unfold lowerMaxDim
  have hset : {closedDim C | (C : Set (Fin (N m) → ℂ)) (_ : IsIrredComponent (Vset m) C ∧ closedDim C < closedDim (Vset m))} = {1} := by
    ext d
    constructor
    · rintro ⟨C, ⟨hcomp, hlt⟩, rfl⟩
      rw [isIrredComponent_Vset_iff] at hcomp
      rcases hcomp with rfl | ⟨u, v, rfl⟩
      · rw [closedDim_Vset_eq_planeSet] at hlt
        exact absurd hlt (lt_irrefl _)
      · exact closedDim_lineSet m u v
    · rintro rfl
      let u0 : Fin m → Bool := fun _ => false
      refine ⟨lineSet m u0 u0, ⟨isIrredComponent_lineSet m u0 u0, ?_⟩, closedDim_lineSet m u0 u0⟩
      rw [closedDim_lineSet, closedDim_Vset_eq_planeSet]
      have h12 : (1 : WithBot ℕ∞) < 2 := by decide
      exact lt_of_lt_of_le h12 (two_le_closedDim_planeSet m)
  rw [hset, csSup_singleton]

lemma eval_planePt_eq_zero_of_grid {m M : ℕ} (hM : M < 2 ^ m)
    (g : MvPolynomial (Fin (N m)) ℂ) (hdeg : g.totalDegree ≤ M)
    (hgrid : ∀ (i : ℕ), i < 2 ^ m → ∀ (j : ℕ), j < 2 ^ m → eval (planePt m (i : ℂ) (j : ℂ)) g = 0) :
    ∀ x y : ℂ, eval (planePt m x y) g = 0 := by
  let S2 : Finset ℂ := (Finset.range (2 ^ m)).image (Nat.cast : ℕ → ℂ)
  have hS2_card : S2.card = 2 ^ m := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hstep1 : ∀ (i : ℕ), i < 2 ^ m → ∀ y : ℂ, eval (planePt m (i : ℂ) y) g = 0 := by
    intro i hi
    let v : Fin (N m) → Polynomial ℂ := fun k =>
      if k = idxX m then Polynomial.C (i : ℂ)
      else if k = idxY m then Polynomial.X
      else 0
    have hv : ∀ k, (v k).natDegree ≤ 1 := by
      intro k
      simp only [v]
      split_ifs <;> simp
    have hdeg_p : (MvPolynomial.aeval v g).natDegree ≤ M :=
      (natDegree_aeval_le_totalDegree v hv g).trans hdeg
    have heval : ∀ y : ℂ, (MvPolynomial.aeval v g).eval y = eval (planePt m (i : ℂ) y) g := by
      intro y
      rw [eval_aeval_poly]
      refine congrArg (fun p => MvPolynomial.eval p g) (funext fun k => ?_)
      simp only [v, planePt]
      split_ifs <;> simp
    have hp0 : MvPolynomial.aeval v g = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S2
      · intro c hc
        rcases Finset.mem_image.mp hc with ⟨j, hj, rfl⟩
        rw [heval]
        exact hgrid i hi j (Finset.mem_range.mp hj)
      · rw [hS2_card]; omega
    intro y
    rw [← heval, hp0, Polynomial.eval_zero]
  intro x y
  let w : Fin (N m) → Polynomial ℂ := fun k =>
    if k = idxX m then Polynomial.X
    else if k = idxY m then Polynomial.C y
    else 0
  have hw : ∀ k, (w k).natDegree ≤ 1 := by
    intro k
    simp only [w]
    split_ifs <;> simp
  have hdeg_q : (MvPolynomial.aeval w g).natDegree ≤ M :=
    (natDegree_aeval_le_totalDegree w hw g).trans hdeg
  have heval : ∀ x : ℂ, (MvPolynomial.aeval w g).eval x = eval (planePt m x y) g := by
    intro x
    rw [eval_aeval_poly]
    refine congrArg (fun p => MvPolynomial.eval p g) (funext fun k => ?_)
    simp only [w, planePt]
    split_ifs <;> simp
  have hq0 : MvPolynomial.aeval w g = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S2
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
      rw [heval]
      exact hstep1 i (Finset.mem_range.mp hi) y
    · rw [hS2_card]; omega
  rw [← heval, hq0, Polynomial.eval_zero]

end Counterexample

end OMA.P_mo_391194

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391194.main) := by
  rintro ⟨degBound, hmain⟩
  let M : ℕ := degBound 2
  let m : ℕ := M + 1
  have hM : M < 2 ^ m := Nat.lt_trans (Nat.lt_succ_self M) (Nat.lt_two_pow_self)
  obtain ⟨T, hTdeg, hlower, hdim⟩ :=
    hmain (OMA.P_mo_391194.N m) 2 (OMA.P_mo_391194.polySet m)
      (OMA.P_mo_391194.polySet_totalDegree_le_two m)
      (OMA.P_mo_391194.not_isPureDimensional_Vset m)
  have hP_sub_W : OMA.P_mo_391194.planeSet m ⊆ zeroLocus T := by
    intro z hzP g hgT
    rw [OMA.P_mo_391194.eq_planePt_of_mem_planeSet hzP]
    apply OMA.P_mo_391194.eval_planePt_eq_zero_of_grid hM g (hTdeg g hgT)
    intro i hi j hj
    obtain ⟨u, rfl⟩ := OMA.P_mo_391194.binVal_surj hi
    obtain ⟨v, rfl⟩ := OMA.P_mo_391194.binVal_surj hj
    have hpt : OMA.P_mo_391194.planePt m (OMA.P_mo_391194.binVal u : ℂ)
        (OMA.P_mo_391194.binVal v : ℂ) ∈ zeroLocus T := by
      rw [← OMA.P_mo_391194.linePt_zero]
      have hmemL : OMA.P_mo_391194.linePt m u v 0 ∈ OMA.P_mo_391194.lineSet m u v := ⟨0, rfl⟩
      exact (hlower (OMA.P_mo_391194.lineSet_subset_lowerUnion m u v hmemL)).1
    exact hpt g hgT
  have hP_sub_WV : OMA.P_mo_391194.planeSet m ⊆ zeroLocus T ∩ OMA.P_mo_391194.Vset m := by
    intro z hzP
    refine ⟨hP_sub_W hzP, ?_⟩
    rw [OMA.P_mo_391194.Vset_eq_union]
    exact Or.inl hzP
  have h2le : (2 : WithBot ℕ∞) ≤ closedDim (zeroLocus T ∩ OMA.P_mo_391194.Vset m) :=
    (OMA.P_mo_391194.two_le_closedDim_planeSet m).trans (OMA.P_mo_391194.closedDim_mono hP_sub_WV)
  change closedDim (zeroLocus T ∩ OMA.P_mo_391194.Vset m) = lowerMaxDim (OMA.P_mo_391194.Vset m) at hdim
  rw [hdim, OMA.P_mo_391194.lowerMaxDim_Vset] at h2le
  exact absurd h2le (by decide)
