import OMAStatements.S_mo_292268
open OMA.S_mo_292268 Module
noncomputable section
/-- Over a countable set of coefficients, one more scalar cannot generate
two algebraically independent complex numbers. -/
theorem outsidePair (s : Set ℂ) (hs : s.Countable) :
    ∃ x y : ℂ, ∀ t : ℂ, x ∈ Subfield.closure (insert t s) →
      y ∉ Subfield.closure (insert t s) := by
  let M := AlgebraicIndependent.matroid ℚ ℂ
  have mem (u : Set ℂ) (z : ℂ) :
      z ∈ M.closure u ↔ IsAlgebraic (IntermediateField.adjoin ℚ u) z := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (IntermediateField.isAlgebraic_adjoin_iff (F := ℚ) (s := u) (x := z)).symm
  have outside (u : Set ℂ) (hu : u.Countable) : ∃ z : ℂ, z ∉ M.closure u := by
    have : Countable (IntermediateField.adjoin ℚ u) :=
      Cardinal.mk_le_aleph0_iff.mp ((IntermediateField.cardinalMk_adjoin_le ℚ u).trans
        (sup_le (sup_le Cardinal.mk_le_aleph0 (Cardinal.le_aleph0_iff_set_countable.mpr hu))
          le_rfl))
    by_contra! h
    apply Set.not_countable_univ (α := ℝ)
    exact ((Algebraic.countable (IntermediateField.adjoin ℚ u) ℂ).preimage
      Complex.ofReal_injective).mono (fun r _ => (mem u r).mp (h r))
  have sub (u : Set ℂ) : (Subfield.closure u : Set ℂ) ⊆ M.closure u := by
    intro z hz
    have le : Subfield.closure u ≤ (IntermediateField.adjoin ℚ u).toSubfield :=
      Subfield.closure_le.mpr (IntermediateField.subset_adjoin ℚ u)
    exact (mem u z).mpr (isAlgebraic_algebraMap (A := ℂ)
      (⟨z, le hz⟩ : IntermediateField.adjoin ℚ u))
  obtain ⟨x, hx⟩ := outside s hs
  obtain ⟨y, hy⟩ := outside (insert x s) (hs.insert x)
  refine ⟨x, y, ?_⟩
  intro t hxt hyt
  have he : M.closure (insert x s) = M.closure (insert t s) :=
    Matroid.closure_insert_congr ⟨sub _ hxt, hx⟩
  apply hy
  rw [he]
  exact sub _ hyt

/-- A right singular chain of length at most n+1. -/
def Chain {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A B : V →ₗ[ℂ] W) (n : ℕ) : Prop :=
  ∃ f : ℕ → V, f 0 ≠ 0 ∧ A (f 0) = 0 ∧ (∀ i, A (f (i+1)) = B (f i)) ∧
    ∀ i, n < i → f i = 0

namespace PencilAux
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A B : V →ₗ[ℂ] W)

/-- Vectors that can be continued to a chain terminating in zero. -/
def Reach (x : V) : Prop :=
  ∃ (n : ℕ) (f : ℕ → V), f 0 = x ∧ (∀ i, A (f (i+1)) = B (f i)) ∧
    ∀ i, n < i → f i = 0

lemma shift {x y : V} (hx : Reach A B x) (hy : B y = A x) (a : ℂ) :
    Reach A B (y - a • x) := by
  obtain ⟨n,f,hf,hr,hz⟩ := hx
  let g : ℕ → V := fun i => Nat.casesOn i y f
  have hg (i : ℕ) : A (g (i+1)) = B (g i) := by
    cases i with
    | zero => exact (congrArg A hf).trans hy.symm
    | succ i => exact hr i
  refine ⟨n+1, fun i => g i - a • f i, ?_, ?_, ?_⟩
  · change y - a • f 0 = _
    rw [hf]
  · intro i
    simp only [map_sub, map_smul, hg, hr]
  · rintro (_|i) hi
    · omega
    · change f i - a • f (i+1) = 0
      rw [hz i (by omega), hz (i+1) (by omega), smul_zero, sub_zero]

lemma vanish (hn : ¬ ∃ n, Chain A B n) {x : V} (hx : Reach A B x)
    (a : ℂ) (ha : A x = a • B x) : x = 0 := by
  obtain ⟨n,f,rfl,hr,hz⟩ := hx
  have step (i : ℕ) (hi : A (f i) = a • B (f i)) : f i = a • f (i+1) := by
    apply sub_eq_zero.mp
    by_contra hne
    refine hn ⟨n, fun j => f (i+j) - a • f (i+j+1), hne, ?_, ?_, ?_⟩
    · simp only [Nat.add_zero, map_sub, map_smul, hr, hi, sub_self]
    · intro j
      simp only [← Nat.add_assoc, map_sub, map_smul, hr]
    · intro j hj
      change f (i+j) - a • f (i+j+1) = 0
      rw [hz (i+j) (by omega), hz (i+j+1) (by omega), smul_zero, sub_zero]
  have e (i : ℕ) : f i = a • f (i+1) := by
    induction i with
    | zero => exact step 0 ha
    | succ i ih =>
      apply step
      rw [hr i, congrArg B ih, map_smul]
  suffices ∀ j i : ℕ, n < i+j → f i = 0 from this (n+1) 0 (by omega)
  intro j
  induction j with
  | zero => exact hz
  | succ j ih =>
    intro i hi
    rw [e i, ih (i+1) (by omega), smul_zero]

lemma indep (hn : ¬ ∃ n, Chain A B n) {ι : Type} (c : ι → ℂ)
    (hc : Function.Injective c) (v : ι → V) (hv : ∀ i, v i ≠ 0)
    (he : ∀ i, A (v i) = c i • B (v i)) : LinearIndependent ℂ v := by
  classical
  have aux (s : Finset ι) (g : ι → ℂ) (h : Reach A B (∑ i ∈ s, g i • v i)) :
      ∀ i ∈ s, g i = 0 := by
    induction s using Finset.induction_on generalizing g with
    | empty => simp
    | @insert j s hj ih =>
      have hy : B (∑ i ∈ insert j s, (c i * g i) • v i) =
          A (∑ i ∈ insert j s, g i • v i) := by
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, map_smul, he, mul_comm, mul_smul]
      have hh := shift A B h hy (c j)
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib] at hh
      simp only [← mul_smul, ← sub_smul, ← sub_mul, Finset.sum_insert hj,
        sub_self, zero_mul, zero_smul, zero_add] at hh
      have hs (i : ι) (hi : i ∈ s) : g i = 0 := by
        have hne : c i ≠ c j := fun eq => hj (hc eq ▸ hi)
        exact (mul_eq_zero.mp (ih (fun k => (c k - c j) * g k) hh i hi)).resolve_left
          (sub_ne_zero.mpr hne)
      intro i hi
      rcases Finset.mem_insert.mp hi with eq | hi
      · subst i
        rw [Finset.sum_insert hj, Finset.sum_eq_zero (fun k hk => by
          rw [hs k hk, zero_smul]), add_zero] at h
        have hz := vanish A B hn h (c j) (by rw [map_smul, he, map_smul, smul_comm])
        exact (smul_eq_zero.mp hz).resolve_right (hv j)
      · exact hs i hi
  apply linearIndependent_iff'.mpr
  intro s g h
  apply aux s g
  rw [h]
  exact ⟨0, fun _ => 0, rfl, fun _ => by simp, fun _ _ => rfl⟩
end PencilAux

theorem pencil {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (A B : V →ₗ[ℂ] W)
    (h : ∀ c : Fin (Module.finrank ℂ V + 1), ¬ Function.Injective (A + (c.val : ℂ) • B)) :
    ∃ n : ℕ, Chain A B n := by
  by_contra hn
  let I := Fin (Module.finrank ℂ V + 1)
  have hex (i : I) : ∃ x : V, x ≠ 0 ∧ A x = -(i.val : ℂ) • B x := by
    have hi := h i
    rw [injective_iff_map_eq_zero] at hi
    push Not at hi
    obtain ⟨x,hx,hne⟩ := hi
    refine ⟨x, hne, ?_⟩
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hx
  choose v hv he using hex
  have hc : Function.Injective (fun i : I => -(i.val : ℂ)) := by
    intro i j h'
    apply Fin.ext
    exact_mod_cast neg_injective h'
  have hdim := (PencilAux.indep A B hn _ hc v hv he).fintype_card_le_finrank
  simp [I] at hdim

section JointMaps
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

theorem jointInj (A B : V →ₗ[ℂ] W) (h : Ind A B) [Nontrivial W] :
    Function.Injective (A.prod B) := by
  obtain ⟨Q,hQ⟩ := Submodule.exists_isCompl (A.prod B).ker
  let p := (A.prod B).ker.projection Q hQ
  have hp (v : V) : (A.prod B) (p v) = 0 := Submodule.projection_apply_mem hQ v
  have pp (v : V) : p (p v) = p v := Submodule.projection_apply_of_mem_left hQ (hp v)
  rcases h p 0 pp (fun _ => rfl) (fun v => (congrArg Prod.fst (hp v)).symm)
      (fun v => (congrArg Prod.snd (hp v)).symm) with ⟨e,_⟩ | ⟨_,e⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have eq : p v = v := Submodule.projection_apply_of_mem_left hQ hv
    rw [← eq, e]
    rfl
  · obtain ⟨w,hw⟩ := exists_ne (0 : W)
    exact (hw (LinearMap.congr_fun e w).symm).elim

theorem jointSurj (A B : V →ₗ[ℂ] W) (h : Ind A B) [Nontrivial V] :
    Function.Surjective ((-B).coprod A) := by
  let R := ((-B).coprod A).range
  obtain ⟨Q,hQ⟩ := Submodule.exists_isCompl R
  let q := R.projection Q hQ
  have qq (w : W) : q (q w) = q w :=
    Submodule.projection_apply_of_mem_left hQ (Submodule.projection_apply_mem hQ w)
  have qa (v : V) : q (A v) = A v :=
    Submodule.projection_apply_of_mem_left hQ ⟨(0,v), by simp [LinearMap.coprod_apply]⟩
  have qb (v : V) : q (B v) = B v :=
    Submodule.projection_apply_of_mem_left hQ ⟨(-v,0), by simp [LinearMap.coprod_apply]⟩
  rcases h LinearMap.id q (fun _ => rfl) qq qa qb with ⟨e,_⟩ | ⟨_,e⟩
  · obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact (hv (LinearMap.congr_fun e v)).elim
  · intro w
    have hw : q w ∈ R := Submodule.projection_apply_mem hQ w
    rw [e] at hw
    exact hw

end JointMaps
section JordanBlock
open Module Module.End
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Fitting decomposition for a commuting operator on an indecomposable. -/
private theorem jfit (T : V →ₗ[ℂ] V)
    (h : ∀ e : V →ₗ[ℂ] V, e.comp e = e → e.comp T = T.comp e → e = 0 ∨ e = LinearMap.id)
    (F : V →ₗ[ℂ] V) (hf : ∀ v, F (T v) = T (F v)) :
    IsNilpotent F ∨ Function.Injective F := by
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    (LinearMap.eventually_isCompl_ker_pow_range_pow F)
  have hp := hn (n+1) (by omega)
  let S := F ^ (n+1)
  let P := LinearMap.ker S
  let Q := LinearMap.range S
  let e := P.projection Q hp
  have hc (v : V) : S (T v) = T (S v) :=
    DFunLike.congr_fun ((show Commute F T from LinearMap.ext hf).pow_left (n+1)).eq v
  have he : e.comp T = T.comp e := by
    apply LinearMap.ext
    intro v
    obtain ⟨x,y,rfl,_⟩ := Submodule.existsUnique_add_of_isCompl hp v
    have hx : T x.val ∈ P := by
      change S (T x.val) = 0
      rw [hc, show S x.val = 0 from x.property, map_zero]
    have hy : T y.val ∈ Q := by
      obtain ⟨z,hz⟩ := y.property
      exact ⟨T z, (hc z).trans (congrArg T hz)⟩
    have h₁ : e (T x.val) = T x.val := Submodule.projection_apply_of_mem_left hp hx
    have h₂ : e (T y.val) = 0 := Submodule.projection_apply_of_mem_right hp hy
    have h₃ : e x.val = x.val := Submodule.projection_apply_left hp x
    have h₄ : e y.val = 0 := Submodule.projection_apply_right hp y
    simp only [LinearMap.comp_apply, map_add, h₁, h₂, h₃, h₄, map_zero, add_zero]
  rcases h e (Submodule.isIdempotentElem_projection hp) he with hz | hi
  · right
    apply LinearMap.ker_eq_bot.mp
    apply le_bot_iff.mp
    intro x hx
    have hm : x ∈ P := by
      change (F ^ (n+1)) x = 0
      rw [pow_succ, mul_apply, show F x = 0 from hx, map_zero]
    exact (Submodule.projection_apply_of_mem_left hp hm).symm.trans
      (DFunLike.congr_fun hz x)
  · left
    refine ⟨n+1, LinearMap.ext fun x => ?_⟩
    have hm : e x ∈ P := Submodule.projection_apply_mem hp x
    rw [hi, LinearMap.id_apply] at hm
    exact hm

private theorem jcyclic [Nontrivial V] (N : V →ₗ[ℂ] V)
    (hn : IsNilpotent N)
    (hd : ∀ C : V →ₗ[ℂ] V, (∀ v, C (N v) = N (C v)) →
      IsNilpotent C ∨ Function.Injective C) :
    ∃ x : V, ⊤ ≤ Submodule.span ℂ
      (Set.range (fun i : Fin (finrank ℂ V) => (N ^ i.val) x)) := by
  classical
  have hex : ∃ n : ℕ, N ^ n = 0 := hn
  obtain ⟨k,hk,hprev⟩ : ∃ k : ℕ, N ^ (k+1) = 0 ∧ N ^ k ≠ 0 := by
    have hs := Nat.find_spec hex
    cases hm : Nat.find hex with
    | zero => rw [hm, pow_zero] at hs; exact (one_ne_zero hs).elim
    | succ k => exact ⟨k, hm ▸ hs, Nat.find_min hex (show k < Nat.find hex by omega)⟩
  obtain ⟨x,hx⟩ : ∃ x : V, (N ^ k) x ≠ 0 := by
    by_contra! hh
    exact hprev (LinearMap.ext hh)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let C : V →ₗ[ℂ] V :=
    { toFun := fun v => ∑ i ∈ Finset.range (k+1), φ ((N ^ (k-i)) v) • (N ^ i) x
      map_add' := by intros; simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [map_smul, RingHom.id_apply, Finset.smul_sum,
        smul_eq_mul, mul_smul] }
  have hc (v : V) : C (N v) = N (C v) := by
    change (∑ i ∈ Finset.range (k+1), φ ((N ^ (k-i)) (N v)) • (N ^ i) x) =
      N (∑ i ∈ Finset.range (k+1), φ ((N ^ (k-i)) v) • (N ^ i) x)
    rw [Finset.sum_range_succ', map_sum, Finset.sum_range_succ]
    have hzero : (N ^ k) (N v) = 0 := by rw [← mul_apply, ← pow_succ, hk]; rfl
    have hzero' : N ((N ^ k) x) = 0 := by rw [← mul_apply, ← pow_succ', hk]; rfl
    simp only [Nat.sub_zero, hzero, map_zero, zero_smul, map_smul, hzero', smul_zero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hil := Finset.mem_range.mp hi
    have hh : (N ^ (k-(i+1))) (N v) = (N ^ (k-i)) v := by
      rw [← mul_apply, ← pow_succ, show k - (i+1) + 1 = k-i by omega]
    rw [hh, pow_succ' N i, mul_apply]
  have hfix : C ((N ^ k) x) = (N ^ k) x := by
    change (∑ i ∈ Finset.range (k+1), φ ((N ^ (k-i)) ((N ^ k) x)) • (N ^ i) x) = _
    rw [Finset.sum_range_succ]
    have hsum : (∑ i ∈ Finset.range k, φ ((N ^ (k-i)) ((N ^ k) x)) • (N ^ i) x) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hil := Finset.mem_range.mp hi
      rw [← mul_apply, ← pow_add, pow_eq_zero_of_le (show k+1 ≤ k-i+k by omega) hk,
        LinearMap.zero_apply, map_zero, zero_smul]
    simp [hsum, hφ]
  have hi : Function.Injective C := by
    rcases hd C hc with ⟨m,hm⟩ | hi
    · have hh : ∀ j : ℕ, (C ^ j) ((N ^ k) x) = (N ^ k) x := by
        intro j
        induction j with
        | zero => rw [pow_zero]; rfl
        | succ j ih => rw [pow_succ', mul_apply, ih, hfix]
      exact (hx ((hh m).symm.trans (DFunLike.congr_fun hm _))).elim
    · exact hi
  refine ⟨x, ?_⟩
  intro v _
  obtain ⟨w,rfl⟩ := LinearMap.surjective_of_injective hi v
  change (∑ i ∈ Finset.range (k+1), φ ((N ^ (k-i)) w) • (N ^ i) x) ∈ _
  apply Submodule.sum_mem
  intro i hi'
  apply Submodule.smul_mem
  by_cases hlt : i < finrank ℂ V
  · exact Submodule.subset_span ⟨⟨i,hlt⟩, rfl⟩
  · have hz : (N ^ finrank ℂ V) x = 0 :=
      ker_pow_le_ker_pow_finrank N (k+1) (show x ∈ LinearMap.ker (N ^ (k+1)) by simp [hk])
    have he : (N ^ i) x = 0 := by
      rw [← Nat.sub_add_cancel (le_of_not_gt hlt), pow_add, mul_apply, hz, map_zero]
    rw [he]
    exact Submodule.zero_mem _

theorem jordan (T : V →ₗ[ℂ] V)
    (h : ∀ e : V →ₗ[ℂ] V, e.comp e = e → e.comp T = T.comp e → e = 0 ∨ e = LinearMap.id) :
    ∃ (t : ℂ) (b : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V),
      ∀ i, T (b i) = t • b i + (if hi : i.val + 1 < Module.finrank ℂ V
        then b ⟨i.val+1,hi⟩ else 0) := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl hs => exact ⟨0, Module.finBasis ℂ V, fun _ => Subsingleton.elim _ _⟩
  | inr hv =>
    obtain ⟨t,ht⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v,hv'⟩ := ht.exists_hasEigenvector
    let N : V →ₗ[ℂ] V := T - t • LinearMap.id
    have hN (x : V) : N x = T x - t • x := rfl
    have hT (x : V) : T x = t • x + N x := by rw [hN, add_comm, sub_add_cancel]
    have hn : IsNilpotent N := by
      rcases jfit T h N (by intro y; rw [hN, hN, map_sub, map_smul]) with hn | hi
      · exact hn
      · exact (hv'.2 (hi (by rw [hN, hv'.apply_eq_smul, sub_self, map_zero]))).elim
    obtain ⟨x,hx⟩ := jcyclic N hn (fun C hc => jfit T h C (by
      intro y
      rw [hT y, hT (C y), map_add, map_smul, hc]))
    refine ⟨t, basisOfTopLeSpanOfCardEqFinrank _ hx (Fintype.card_fin _), ?_⟩
    intro i
    simp only [coe_basisOfTopLeSpanOfCardEqFinrank]
    rw [hT, ← mul_apply, ← pow_succ']
    split
    · rfl
    · have hz : (N ^ finrank ℂ V) x = 0 := by
        obtain ⟨m,hm⟩ := hn
        exact ker_pow_le_ker_pow_finrank N m (show x ∈ LinearMap.ker (N ^ m) by simp [hm])
      rw [show i.val + 1 = finrank ℂ V by omega, hz]

end JordanBlock

open OMA.S_mo_292268 Module in
theorem toRegular {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (A B : V →ₗ[ℂ] W)
    (h : Ind A B) (he : finrank ℂ V = finrank ℂ W) (c : Fin (finrank ℂ V + 1))
    (hc : Function.Injective (A + (c.val : ℂ) • B)) : Regular A B := by
  let L := LinearMap.linearEquivOfInjective (A + (c.val : ℂ) • B) hc he
  let T := L.symm.toLinearMap.comp B
  have hB (v : V) : L (T v) = B v := L.apply_symm_apply _
  have hA (v : V) : A v = L v - (c.val : ℂ) • B v := by
    change A v = A v + (c.val : ℂ) • B v - (c.val : ℂ) • B v
    rw [add_sub_cancel_right]
  obtain ⟨t,b,hb⟩ := jordan T (by
    intro p hp ht
    let q := L.toLinearMap.comp (p.comp L.symm.toLinearMap)
    have hq (v : V) : q (L v) = L (p v) := by
      change L (p (L.symm (L v))) = _
      rw [L.symm_apply_apply]
    have hqq (w : W) : q (q w) = q w := by
      obtain ⟨v,rfl⟩ := L.surjective w
      rw [hq, hq, show p (p v) = p v from DFunLike.congr_fun hp v]
    have hqB (v : V) : q (B v) = B (p v) := by
      rw [← hB v, hq, show p (T v) = T (p v) from DFunLike.congr_fun ht v, hB]
    have hqA (v : V) : q (A v) = A (p v) := by
      rw [hA v, map_sub, map_smul, hq, hqB, hA (p v)]
    exact (h p q (fun v => DFunLike.congr_fun hp v) hqq hqA hqB).imp And.left And.left)
  refine ⟨c,t,b,b.map L, fun i => ⟨rfl, ?_⟩⟩
  rw [← hB, hb, map_add, map_smul]
  split <;> simp [Module.Basis.map_apply]
open OMA.S_mo_292268

section PencilMinors


private def minorsVanish (A : M) : Prop :=
  ∀ i j k l, A i j * A k l = A i l * A k j

private theorem minorsVanish_left (A P : M) (h : minorsVanish A) :
    minorsVanish (P * A) := by
  intro i j k l
  simp only [Matrix.mul_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  linear_combination P i u * P k v * h u j v l

private theorem minorsVanish_right (A Q : M) (h : minorsVanish A) :
    minorsVanish (A * Q) := by
  intro i j k l
  rw [mul_comm ((A * Q) i l)]
  simp only [Matrix.mul_apply, Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  linear_combination Q u j * Q v l * h i u k v

private theorem nonzeroMinor (g : Mˣ) :
    ¬ minorsVanish ((↑g : M) * Arr 1 * (↑g⁻¹ : M)) := by
  intro h
  have h' := minorsVanish_right _ (↑g) (minorsVanish_left _ (↑g⁻¹) h)
  rw [← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one] at h'
  have bad := h' (.inr 0) (.inl 0) (.inr 1) (.inl 1)
  simp [Arr] at bad

/- Each minor of the transformed pencil has the same factor for all T. -/
set_option maxHeartbeats 1000000 in
private theorem minorFactor (P Q : M) (T : Matrix (Fin 2) (Fin 2) ℂ)
    (i j k l : (Fin 2 ⊕ Fin 2)) :
    (P * Arr T * Q) i j * (P * Arr T * Q) k l -
      (P * Arr T * Q) i l * (P * Arr T * Q) k j =
    (T 0 0 * T 1 1 - T 0 1 * T 1 0) *
      ((P * Arr 1 * Q) i j * (P * Arr 1 * Q) k l -
        (P * Arr 1 * Q) i l * (P * Arr 1 * Q) k j) := by
  simp [Arr, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply]
  ring

theorem recover (x y : ℂ) (g : Mˣ) (F : Subfield ℂ)
    (ha : ∀ i j, ((↑g : M) * Arr 1 * (↑g⁻¹ : M)) i j ∈ F)
    (hb : ∀ i j, ((↑g : M) * Arr (companion x y) * (↑g⁻¹ : M)) i j ∈ F) :
    x ∈ F ∧ y ∈ F := by
  have hn := nonzeroMinor g
  unfold minorsVanish at hn
  push Not at hn
  obtain ⟨i, j, k, l, h⟩ := hn
  have hd := sub_ne_zero.mpr h
  have hdF := F.sub_mem (F.mul_mem (ha i j) (ha k l)) (F.mul_mem (ha i l) (ha k j))
  have extract (T : Matrix (Fin 2) (Fin 2) ℂ)
      (ht : ∀ r s, ((↑g : M) * Arr T * (↑g⁻¹ : M)) r s ∈ F) :
      T 0 0 * T 1 1 - T 0 1 * T 1 0 ∈ F := by
    have e := F.div_mem
      (F.sub_mem (F.mul_mem (ht i j) (ht k l)) (F.mul_mem (ht i l) (ht k j))) hdF
    rw [minorFactor, mul_div_cancel_right₀ _ hd] at e
    exact e
  have hy : y ∈ F := by
    simpa [companion] using F.neg_mem (extract (companion x y) hb)
  have hs := extract (1 + companion x y) (by
    intro r s
    have eq : Arr (1 + companion x y) = Arr 1 + Arr (companion x y) := by
      simp only [Arr, Matrix.fromBlocks_add, zero_add]
    rw [eq, mul_add, add_mul, Matrix.add_apply]
    exact F.add_mem (ha r s) (hb r s))
  have hs' : 1 + x - y ∈ F := by
    simpa [companion, Matrix.one_apply] using hs
  exact ⟨by simpa using F.sub_mem (F.add_mem hs' hy) F.one_mem, hy⟩

end PencilMinors

section Reflection
variable {U V W X Y Z : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]

structure Link (A B : U →ₗ[ℂ] V) (C D : V →ₗ[ℂ] W) : Prop where
  inj : Function.Injective (A.prod B)
  sur : Function.Surjective ((-D).coprod C)
  ex : ∀ v w, C w = D v ↔ ∃ u, A u = v ∧ B u = w

variable {A B : U →ₗ[ℂ] V} {C D : V →ₗ[ℂ] W}
  {E F : X →ₗ[ℂ] Y} {G H : Y →ₗ[ℂ] Z}

theorem Link.rel (l : Link A B C D) (u : U) : C (B u) = D (A u) :=
  (l.ex _ _).mpr ⟨u,rfl,rfl⟩

theorem Link.up (l : Link A B C D) (k : Link E F G H)
    (q : V →ₗ[ℂ] Y) (r : W →ₗ[ℂ] Z)
    (hc : ∀ v, r (C v) = G (q v)) (hd : ∀ v, r (D v) = H (q v)) :
    ∃ p : U →ₗ[ℂ] X, (∀ u, q (A u) = E (p u)) ∧ (∀ u, q (B u) = F (p u)) := by
  obtain ⟨s,hs⟩ := (E.prod F).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr k.inj)
  let p := s.comp ((q.comp A).prod (q.comp B))
  have eq (u : U) : (q (A u), q (B u)) = (E.prod F) (p u) := by
    obtain ⟨x,hx,hy⟩ := (k.ex (q (A u)) (q (B u))).mp (by rw [← hc, ← hd, l.rel])
    change _ = (E.prod F) (s (q (A u), q (B u)))
    rw [← hx, ← hy, show s (E x, F x) = x from LinearMap.congr_fun hs x]
    rfl
  exact ⟨p, fun u => congrArg Prod.fst (eq u), fun u => congrArg Prod.snd (eq u)⟩

theorem Link.down (l : Link A B C D) (k : Link E F G H)
    (p : U →ₗ[ℂ] X) (q : V →ₗ[ℂ] Y)
    (ha : ∀ u, q (A u) = E (p u)) (hb : ∀ u, q (B u) = F (p u)) :
    ∃ r : W →ₗ[ℂ] Z, (∀ v, r (C v) = G (q v)) ∧ (∀ v, r (D v) = H (q v)) := by
  let L := (-D).coprod C
  let N := (-(H.comp q)).coprod (G.comp q)
  obtain ⟨s,hs⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr l.sur)
  have hz (a : V × V) (h : L a = 0) : N a = 0 := by
    change -D a.1 + C a.2 = 0 at h
    obtain ⟨u,hx,hy⟩ := (l.ex _ _).mp (neg_add_eq_zero.mp h).symm
    change -H (q a.1) + G (q a.2) = 0
    rw [← hx, ← hy, ha, hb, k.rel, neg_add_cancel]
  have eq (a : V × V) : N (s (L a)) = N a := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hz _ (by rw [map_sub, show L (s (L a)) = L a from LinearMap.congr_fun hs _, sub_self])
  refine ⟨N.comp s, fun v => ?_, fun v => ?_⟩
  · simpa [N,L,LinearMap.coprod_apply] using eq (0,v)
  · simpa [N,L,LinearMap.coprod_apply] using eq (-v,0)

theorem Link.extR (l : Link A B C D) {r s : W →ₗ[ℂ] Z}
    (hc : ∀ v, r (C v) = s (C v)) (hd : ∀ v, r (D v) = s (D v)) : r = s := by
  apply LinearMap.ext
  intro w
  obtain ⟨⟨a,b⟩,rfl⟩ := l.sur w
  change r (-D a + C b) = s (-D a + C b)
  rw [map_add, map_neg, map_add, map_neg, hc, hd]

theorem Link.right (l : Link A B C D) (h : Ind A B) : Ind C D := by
  intro q r hq hr hc hd
  obtain ⟨p,ha,hb⟩ := l.up l q r hc hd
  have hp (u : U) : p (p u) = p u := by
    apply l.inj
    exact Prod.ext (by change A _ = A _; rw [← ha, ← ha, hq])
      (by change B _ = B _; rw [← hb, ← hb, hq])
  rcases h p q hp hq ha hb with ⟨_,e⟩ | ⟨_,e⟩
  · exact Or.inl ⟨e,l.extR (by simp [hc,e]) (by simp [hd,e])⟩
  · exact Or.inr ⟨e,l.extR (by simp [hc,e]) (by simp [hd,e])⟩

theorem Link.left (l : Link A B C D) (h : Ind C D) : Ind A B := by
  intro p q hp hq ha hb
  obtain ⟨r,hc,hd⟩ := l.down l p q ha hb
  have hr : r.comp r = r := l.extR (by simp [hc,hq]) (by simp [hd,hq])
  rcases h q r hq (fun w => LinearMap.congr_fun hr w) hc hd with ⟨e,_⟩ | ⟨e,_⟩
  · left
    refine ⟨LinearMap.ext fun u => l.inj ?_,e⟩
    simp [← ha,← hb,e]
  · right
    refine ⟨LinearMap.ext fun u => l.inj ?_,e⟩
    simp [← ha,← hb,e]

private theorem linkEq :
    (∀ v w, C w = D v ↔ ∃ u, A u = v ∧ B u = w) ↔
      ((-D).coprod C).ker = (A.prod B).range := by
  have eq (v w : V) : (v,w) ∈ ((-D).coprod C).ker ↔ C w = D v := by
    change -D v + C w = 0 ↔ _
    rw [add_comm, ← sub_eq_add_neg, sub_eq_zero]
  have rg (v w : V) : (v,w) ∈ (A.prod B).range ↔ ∃ u, A u = v ∧ B u = w := by
    change (∃ u, (A u, B u) = (v,w)) ↔ _
    simp only [Prod.mk.injEq]
  constructor
  · intro h
    apply Submodule.ext
    rintro ⟨v,w⟩
    rw [eq, rg, h]
  · intro h v w
    rw [← eq, ← rg, h]

theorem Link.dim [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (l : Link A B C D) : finrank ℂ U + finrank ℂ W = finrank ℂ V + finrank ℂ V := by
  have e := ((-D).coprod C).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr l.sur, finrank_top, linkEq.mp l.ex,
    LinearMap.finrank_range_of_inj l.inj, Module.finrank_prod, Nat.add_comm] at e
  exact e

theorem forward [FiniteDimensional ℂ V] (h : Ind A B) [Nontrivial V] :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Module ℂ T) (_ : FiniteDimensional ℂ T)
      (P Q : V →ₗ[ℂ] T), Link A B P Q := by
  let R := (A.prod B).range
  let P := R.mkQ.comp (LinearMap.inr ℂ V V)
  let Q := -(R.mkQ.comp (LinearMap.inl ℂ V V))
  have e : (-Q).coprod P = R.mkQ := by
    unfold P Q
    rw [neg_neg, LinearMap.coprod_comp_inl_inr]
  refine ⟨(V × V) ⧸ R, inferInstance, inferInstance, inferInstance, P, Q,
    jointInj A B h, ?_, linkEq.mpr ?_⟩
  · rw [e]
    exact R.mkQ_surjective
  · rw [e, Submodule.ker_mkQ]

theorem backward [FiniteDimensional ℂ V] (h : Ind C D) [Nontrivial V] :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Module ℂ T) (_ : FiniteDimensional ℂ T)
      (P Q : T →ₗ[ℂ] V), Link P Q C D := by
  let K := ((-D).coprod C).ker
  let P := (LinearMap.fst ℂ V V).comp K.subtype
  let Q := (LinearMap.snd ℂ V V).comp K.subtype
  have e : P.prod Q = K.subtype := by
    apply LinearMap.ext
    intro x
    rfl
  refine ⟨K, inferInstance, inferInstance, inferInstance, P, Q, ?_, jointSurj C D h,
    linkEq.mpr ?_⟩
  · rw [e]
    exact Subtype.val_injective
  · rw [e, Submodule.range_subtype]

theorem Link.isoUp [FiniteDimensional ℂ U] [FiniteDimensional ℂ X]
    (l : Link A B C D) (k : Link E F G H) (he : finrank ℂ U = finrank ℂ X)
    (iso : Iso C D G H) : Iso A B E F := by
  obtain ⟨q,r,hc,hd⟩ := iso
  obtain ⟨p,ha,hb⟩ := l.up k q.toLinearMap r.toLinearMap hc hd
  have hi : Function.Injective p := by
    intro u v huv
    apply l.inj
    exact Prod.ext (q.injective ((ha u).trans ((congrArg E huv).trans (ha v).symm)))
      (q.injective ((hb u).trans ((congrArg F huv).trans (hb v).symm)))
  exact ⟨p.linearEquivOfInjective hi he,q,ha,hb⟩

theorem Link.isoDown [FiniteDimensional ℂ W] [FiniteDimensional ℂ Z]
    (l : Link A B C D) (k : Link E F G H) (he : finrank ℂ W = finrank ℂ Z)
    (iso : Iso A B E F) : Iso C D G H := by
  obtain ⟨p,q,ha,hb⟩ := iso
  obtain ⟨r,hc,hd⟩ := l.down k p.toLinearMap q.toLinearMap ha hb
  have hs : Function.Surjective r := by
    intro z
    obtain ⟨⟨a,b⟩,rfl⟩ := k.sur z
    obtain ⟨v,rfl⟩ := q.surjective a
    obtain ⟨w,rfl⟩ := q.surjective b
    refine ⟨-D v + C w, ?_⟩
    rw [map_add,map_neg,hc,hd]
    rfl
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs
  exact ⟨q,r.linearEquivOfInjective hi he,hc,hd⟩

private theorem unequalCase (n : ℕ) :
    ∀ (U V : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (A B : U →ₗ[ℂ] V), Ind A B → finrank ℂ U + finrank ℂ V = n →
      finrank ℂ U ≠ finrank ℂ V →
      ∀ (X Y : Type) [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
        [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
        (E F : X →ₗ[ℂ] Y), Ind E F → finrank ℂ U = finrank ℂ X →
        finrank ℂ V = finrank ℂ Y → Iso A B E F := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U V _ _ _ _ _ _ A B h hn ne X Y _ _ _ _ _ _ E F k hu hv
    by_cases hz : finrank ℂ U = 0
    · have : Subsingleton U := Module.finrank_zero_iff.mp hz
      refine ⟨LinearEquiv.ofFinrankEq _ _ hu, LinearEquiv.ofFinrankEq _ _ hv, ?_, ?_⟩ <;>
        intro u <;> rw [Subsingleton.elim u (0 : U)] <;> simp
    by_cases hw : finrank ℂ V = 0
    · have : Subsingleton Y := Module.finrank_zero_iff.mp (hv.symm.trans hw)
      exact ⟨LinearEquiv.ofFinrankEq _ _ hu, LinearEquiv.ofFinrankEq _ _ hv,
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
    rcases lt_or_gt_of_ne ne with lt | gt
    · have : Nontrivial U := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hz)
      have : Nontrivial X := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ X by omega)
      obtain ⟨T,_,_,_,P,Q,l⟩ := backward h
      obtain ⟨R,_,_,_,S,J,m⟩ := backward k
      have dl := l.dim
      have dm := m.dim
      exact l.isoDown m hv (ih (finrank ℂ T + finrank ℂ U) (by omega)
        T U P Q (l.left h) rfl (by omega) R X S J (m.left k) (by omega) hu)
    · have : Nontrivial V := Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hw)
      have : Nontrivial Y := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ Y by omega)
      obtain ⟨T,_,_,_,P,Q,l⟩ := forward h
      obtain ⟨R,_,_,_,S,J,m⟩ := forward k
      have dl := l.dim
      have dm := m.dim
      exact l.isoUp m hu (ih (finrank ℂ V + finrank ℂ T) (by omega)
        V T P Q (l.right h) rfl (by omega) Y R S J (m.right k) hv (by omega))
/-- A singular chain shortens by one at each reflection, whereas equal
dimensions are preserved. Hence an indecomposable square pencil is regular. -/
private theorem noEqualChain (n : ℕ) :
    ∀ (U V : Type) [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
      [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (A B : U →ₗ[ℂ] V), Ind A B → finrank ℂ U = finrank ℂ V → ¬ Chain A B n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U V _ _ _ _ _ _ A B h he ch
    obtain ⟨f,hf,ha,hr,hz⟩ := ch
    have hv : 0 < finrank ℂ V := by
      rw [← he]
      exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f 0,hf⟩
    have : Nontrivial V := Module.nontrivial_of_finrank_pos hv
    obtain ⟨T,_,_,_,P,Q,l⟩ := forward h
    have h0 : B (f 0) ≠ 0 := by
      intro hb
      apply hf
      apply l.inj
      rw [map_zero]
      exact Prod.ext ha hb
    have hend (i : ℕ) (hi : n < i+1) : B (f i) = 0 := by
      rw [← hr, hz _ hi, map_zero]
    cases n with
    | zero => exact h0 (hend 0 (by omega))
    | succ k =>
      have hd := l.dim
      refine ih k (by omega) V T P Q (l.right h) (by omega)
        ⟨fun i => B (f i), h0, ?_, ?_, fun i hi => hend i (by omega)⟩
      · rw [← map_zero Q]
        exact (l.ex _ _).mpr ⟨f 0,ha,rfl⟩
      · intro i
        exact (l.ex _ _).mpr ⟨f (i+1),hr i,rfl⟩

theorem equalCase [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] (h : Ind A B)
    (he : finrank ℂ U = finrank ℂ V) : Regular A B := by
  by_contra hn
  obtain ⟨n, ch⟩ := pencil A B (fun c hc => hn (toRegular A B h he c hc))
  exact noEqualChain n U V A B h he ch


end Reflection
theorem tameness : KroneckerTame := by
  intro V W _ _ _ _ _ _ A B h
  exact ⟨equalCase h, unequalCase _ V W A B h rfl⟩
/-- The scalars in a single expression in the generators form a finite set
independent of the specialization and the subsequent change of basis. -/
private theorem expressionScalars {S : Set Actions} {a : Actions}
    (h : a ∈ Algebra.adjoin ℂ S) :
    ∃ c : Set ℂ, c.Finite ∧ ∀ (x y : ℂ) (g : Mˣ) (F : Subfield ℂ), c ⊆ F →
      (∀ b ∈ S, ∀ i j, ((↑g : M) * b x y * (↑g⁻¹ : M)) i j ∈ F) →
      ∀ i j, ((↑g : M) * a x y * (↑g⁻¹ : M)) i j ∈ F := by
  induction h using Algebra.adjoin_induction with
  | mem b hb =>
    exact ⟨∅, Set.finite_empty, fun _ _ _ _ _ hs => hs b hb⟩
  | algebraMap r =>
    refine ⟨{r}, Set.finite_singleton r, ?_⟩
    intro x y g F hc _ i j
    change ((↑g : M) * algebraMap ℂ M r * (↑g⁻¹ : M)) i j ∈ F
    rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one, Matrix.algebraMap_matrix_apply]
    split
    · exact hc (Set.mem_singleton r)
    · exact F.zero_mem
  | add a b _ _ ia ib =>
    obtain ⟨c, hc, ac⟩ := ia
    obtain ⟨d, hd, bd⟩ := ib
    refine ⟨c ∪ d, hc.union hd, ?_⟩
    intro x y g F hcd hs i j
    rw [Pi.add_apply, Pi.add_apply, mul_add, add_mul, Matrix.add_apply]
    exact F.add_mem (ac x y g F (fun _ h => hcd (Or.inl h)) hs i j)
      (bd x y g F (fun _ h => hcd (Or.inr h)) hs i j)
  | mul a b _ _ ia ib =>
    obtain ⟨c, hc, ac⟩ := ia
    obtain ⟨d, hd, bd⟩ := ib
    refine ⟨c ∪ d, hc.union hd, ?_⟩
    intro x y g F hcd hs i j
    have eq : (↑g : M) * (a * b) x y * (↑g⁻¹ : M) =
        ((↑g : M) * a x y * (↑g⁻¹ : M)) * ((↑g : M) * b x y * (↑g⁻¹ : M)) := by
      simp only [Pi.mul_apply, ← mul_assoc, Units.inv_mul_cancel_right]
    rw [eq, Matrix.mul_apply]
    exact sum_mem fun k _ => F.mul_mem (ac x y g F (fun _ h => hcd (Or.inl h)) hs i k)
      (bd x y g F (fun _ h => hcd (Or.inr h)) hs k j)

theorem OMA.solution : type_of% @OMA.S_mo_292268.main := by
  refine ⟨tameness, ?_⟩
  intro S hS
  have ha : (fun _ _ : ℂ => Arr 1) ∈ Algebra.adjoin ℂ S := by
    rw [hS]
    exact Algebra.subset_adjoin (by simp [paths])
  have hb : (fun x y : ℂ => Arr (companion x y)) ∈ Algebra.adjoin ℂ S := by
    rw [hS]
    exact Algebra.subset_adjoin (by simp [paths])
  obtain ⟨c, hc, ac⟩ := expressionScalars ha
  obtain ⟨d, hd, bd⟩ := expressionScalars hb
  obtain ⟨x, y, hxy⟩ := outsidePair (c ∪ d) (hc.union hd).countable
  have hr : ¬ HasForm S x y rational := by
    rintro ⟨t, g, hg⟩
    let F := Subfield.closure (insert t (c ∪ d))
    have hcd : c ∪ d ⊆ (F : Set ℂ) :=
      fun _ h => Subfield.subset_closure (Set.mem_insert_of_mem _ h)
    have hle : Subfield.closure ({t} : Set ℂ) ≤ F :=
      Subfield.closure_mono (Set.singleton_subset_iff.mpr (Set.mem_insert t _))
    have hs : ∀ b ∈ S, ∀ i j, ((↑g : M) * b x y * (↑g⁻¹ : M)) i j ∈ F :=
      fun b h i j => hle (hg b h i j)
    obtain ⟨hx, hy⟩ := recover x y g F (ac x y g F (fun _ h => hcd (Or.inl h)) hs)
      (bd x y g F (fun _ h => hcd (Or.inr h)) hs)
    exact hxy t hx hy
  refine ⟨x, y, ?_, hr⟩
  rintro ⟨t, g, hg⟩
  apply hr
  refine ⟨t, g, ?_⟩
  intro b h i j
  have hs : strict t ⊆ rational t := by
    intro z hz
    simp only [strict, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact Subfield.zero_mem _
    · exact Subfield.one_mem _
    · exact Subfield.subset_closure (Set.mem_singleton _)
  exact hs (hg b h i j)
