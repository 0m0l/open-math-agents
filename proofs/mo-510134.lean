import OMAStatements.S_mo_510134
import Mathlib
open OMA.S_mo_510134 Matrix
namespace Mo510134
abbrev O (n : ℕ) := Matrix.orthogonalGroup (Fin n) ℝ
variable {m n : ℕ}

lemma dc (m n : ℕ) : Continuous (fun p : O m × O n => orthDirectSum p.1 p.2) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  simp only [reindex_apply, submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp <;>
    first | exact continuous_const | (apply Continuous.matrix_elem; fun_prop)

lemma dm (a c : O m) (b d : O n) :
    orthDirectSum (a*c) (b*d) = orthDirectSum a b * orthDirectSum c d := by
  apply Subtype.ext
  change reindex _ _ (fromBlocks (a.val*c.val) 0 0 (b.val*d.val)) =
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 b.val) *
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks c.val 0 0 d.val)
  rw [reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv _ _ _ finSumFinEquiv.symm, fromBlocks_multiply]
  simp

lemma di : Function.Injective (orthStab m n) := by
  intro a b h
  have e := (reindex finSumFinEquiv finSumFinEquiv).injective
    (show reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks a.val 0 0 (1 : Matrix (Fin n) (Fin n) ℝ)) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks b.val 0 0 1) from
        congrArg Subtype.val h)
  exact Subtype.ext (congrArg Matrix.toBlocks₁₁ e)

lemma rc (n : ℕ) : Continuous (blockRot n) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  simp only [reindex_apply, submatrix_apply]
  cases finSumFinEquiv.symm i <;> cases finSumFinEquiv.symm j <;> simp <;> fun_prop

lemma rz (n : ℕ) : blockRot n 0 = 1 := by
  apply Subtype.ext
  change (blockRot n 0).val = 1
  simp [blockRot, reindex_apply, fromBlocks_one]

lemma swapR (a b : O n) :
    blockRot n (Real.pi / 2) * orthDirectSum a b * (blockRot n (Real.pi / 2))⁻¹ =
    orthDirectSum b a := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change (blockRot n _).val * (orthDirectSum a b).val =
    (orthDirectSum b a).val * (blockRot n _).val
  simp [blockRot, orthDirectSum, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]

open Finsupp
abbrev V := ℕ →₀ ℝ
abbrev E := Module.End ℝ V
noncomputable def e (i : ℕ) : V := single i 1

lemma basis {M : Type} [AddCommMonoid M] [Module ℝ M] {f g : V →ₗ[ℝ] M}
    (h : ∀ i, f (e i) = g (e i)) : f = g := by
  apply Finsupp.lhom_ext
  intro i x
  have hx : single i x = x • e i := by simp [e, Finsupp.smul_single]
  rw [hx, map_smul, map_smul, h]

noncomputable def D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  linearCombination ℝ (fun i => lapply i)

lemma dot (x y : V) : infDot x y = D x y := by
  simp [D, linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, infDot]

lemma de (i : ℕ) (x : V) : D (e i) x = x i := by
  simp [D, e]

lemma ds (x y : V) : D x y = D y x := by
  have h : D = D.flip := by
    apply basis
    intro i
    apply basis
    intro j
    simp only [LinearMap.flip_apply, de]
    simp [e, Finsupp.single_apply, eq_comm]
  exact DFunLike.congr_fun (DFunLike.congr_fun h x) y

lemma iso (T : E) (h : ∀ i j, D (T (e i)) (T (e j)) = D (e i) (e j)) :
    ∀ x y, infDot (T x) (T y) = infDot x y := by
  have a : (D.comp T).flip.comp T = D.flip := by
    apply basis
    intro i
    apply basis
    intro j
    exact h j i
  intro x y
  rw [dot, dot]
  exact DFunLike.congr_fun (DFunLike.congr_fun a y) x

variable (f g : ℕ ↪ ℕ) (T U : E)
noncomputable def L : E := linearCombination ℝ (fun i => e (f i))

lemma leq (x : V) : L f x = embDomain f x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, embDomain_add]
  | single i a => simp [L, e, Finsupp.smul_single]

lemma lin (i : ℕ) : L f (e i) = e (f i) := by simp [L, e]

lemma pin (i : ℕ) : pushOrth f T (e (f i)) = L f (T (e i)) := by
  simp [e, pushOrth, leq]

lemma pout {j : ℕ} (h : j ∉ Set.range f) : pushOrth f T (e j) = e j := by
  change ¬ ∃ m, f m = j at h
  simp [pushOrth, e, h]

lemma intertwine (x : V) : pushOrth f T (L f x) = L f (T x) := by
  have h : pushOrth f T * L f = L f * T := by
    apply basis
    intro i
    simp only [Module.End.mul_apply, lin, pin]
  exact DFunLike.congr_fun h x

lemma dl (x y : V) : D (L f x) (L f y) = D x y := by
  have h : (D.comp (L f)).flip.comp (L f) = D.flip := by
    apply basis
    intro i
    apply basis
    intro j
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, lin, de]
    simp [e, Finsupp.single_apply]
  exact DFunLike.congr_fun (DFunLike.congr_fun h y) x

lemma po (ht : IsInfOrth T) : IsInfOrth (pushOrth f T) := by
  obtain ⟨a,N,b⟩ := ht
  constructor
  · apply iso
    intro i j
    by_cases hi : i ∈ Set.range f <;> by_cases hj : j ∈ Set.range f
    · obtain ⟨u,rfl⟩ := hi
      obtain ⟨v,rfl⟩ := hj
      rw [pin, pin, dl, ← dot, a, dot, ← lin f u, ← lin f v, dl]
    · obtain ⟨u,rfl⟩ := hi
      rw [pin, pout f T hj, ds, de, ds, de, ← lin f u, leq, leq,
        embDomain_of_notMem_range _ _ _ hj, embDomain_of_notMem_range _ _ _ hj]
    · obtain ⟨v,rfl⟩ := hj
      rw [pin, pout f T hi, de, de, ← lin f v, leq, leq,
        embDomain_of_notMem_range _ _ _ hi, embDomain_of_notMem_range _ _ _ hi]
    · rw [pout f T hi, pout f T hj]
  · refine ⟨(Finset.range N).sup f + 1, fun k hk => ?_⟩
    change pushOrth f T (e k) = e k
    by_cases h : k ∈ Set.range f
    · obtain ⟨i,rfl⟩ := h
      have hi : N ≤ i := by
        by_contra! h
        exact (Nat.not_lt_of_ge (Finset.le_sup (f := f) (Finset.mem_range.mpr h))) hk
      rw [pin, show T (e i) = e i from b i hi, lin]
    · exact pout f T h

lemma pm : pushOrth f (T * U) = pushOrth f T * pushOrth f U := by
  apply basis
  intro i
  rw [Module.End.mul_apply]
  by_cases h : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := h
    rw [pin, pin, intertwine, Module.End.mul_apply]
  · rw [pout f _ h, pout f _ h, pout f _ h]

lemma pt : pushOrth (f.trans g) T = pushOrth g (pushOrth f T) := by
  apply basis
  intro i
  by_cases h : i ∈ Set.range g
  · obtain ⟨j,rfl⟩ := h
    rw [pin]
    by_cases a : j ∈ Set.range f
    · obtain ⟨k,rfl⟩ := a
      rw [pin]
      change pushOrth (f.trans g) T (e ((f.trans g) k)) = _
      rw [pin, leq, leq, leq, embDomain_trans_apply]
    · rw [pout f _ a, lin]
      exact pout _ _ (fun ⟨k,hk⟩ => a ⟨k,g.injective hk⟩)
  · rw [pout g _ h]
    exact pout _ _ (fun ⟨k,hk⟩ => h ⟨f k,hk⟩)

lemma fixL (h : Disjoint (Set.range f) (Set.range g)) (x : V) :
    pushOrth f T (L g x) = L g x := by
  have a : pushOrth f T * L g = L g := by
    apply basis
    intro i
    rw [Module.End.mul_apply, lin]
    exact pout _ _ (fun hi => Set.disjoint_left.mp h hi ⟨i,rfl⟩)
  exact DFunLike.congr_fun a x

lemma pc (h : Disjoint (Set.range f) (Set.range g)) :
    pushOrth f T * pushOrth g U = pushOrth g U * pushOrth f T := by
  apply basis
  intro i
  rw [Module.End.mul_apply, Module.End.mul_apply]
  by_cases a : i ∈ Set.range f
  · have b : i ∉ Set.range g := Set.disjoint_left.mp h a
    obtain ⟨j,rfl⟩ := a
    rw [pout g _ b, pin, fixL g f U h.symm]
  · rw [pout f _ a]
    by_cases b : i ∈ Set.range g
    · obtain ⟨j,rfl⟩ := b
      rw [pin, fixL f g T h]
    · rw [pout g _ b, pout f _ a]

lemma prodO (l : List E) (h : ∀ t ∈ l, IsInfOrth t) : IsInfOrth l.prod := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl, 0, fun _ _ => rfl⟩
  | cons t l ih =>
    obtain ⟨a,N,b⟩ := h t (by simp)
    obtain ⟨c,M,d⟩ := ih (fun u hu => h u (by simp [hu]))
    rw [List.prod_cons]
    refine ⟨fun x y => (a _ _).trans (c x y), max N M, fun k hk => ?_⟩
    rw [Module.End.mul_apply, d k (le_trans (le_max_right _ _) hk),
      b k (le_trans (le_max_left _ _) hk)]

lemma ein (A : O n) (j : Fin n) :
    embedOrth n A (e j) = ∑ i : Fin n, A.val i j • e i := by
  simp [embedOrth, e]

lemma eout (A : O n) {j : ℕ} (h : ¬ j < n) :
    embedOrth n A (e j) = e j := by simp [embedOrth, e, h]

lemma entry (A : O n) (i j : Fin n) : embedOrth n A (e j) i = A.val i j := by
  rw [ein]
  simp [Finsupp.finsetSum_apply, e, Finsupp.single_apply, Fin.val_inj]

lemma outside (A : O n) (j : Fin n) (i : ℕ) (h : ¬ i < n) :
    embedOrth n A (e j) i = e j i := by
  have a : ∀ k : Fin n, k.val ≠ i := fun k hk => h (hk ▸ k.isLt)
  rw [ein]
  simp [Finsupp.finsetSum_apply, e, a]

lemma eo (A : O n) : IsInfOrth (embedOrth n A) := by
  refine ⟨iso _ ?_, n, fun k hk => eout A (not_lt.mpr hk)⟩
  intro i j
  by_cases hi : i < n <;> by_cases hj : j < n
  · let u : Fin n := ⟨i,hi⟩
    let v : Fin n := ⟨j,hj⟩
    change D (embedOrth n A (e u)) (embedOrth n A (e v)) = D (e u) (e v)
    rw [ein A u, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, de, entry, smul_eq_mul]
    have a : A.val.transpose * A.val = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp A.2
    rw [← show (A.val.transpose * A.val) u v = ∑ k, A.val k u * A.val k v from rfl, a]
    simp [Matrix.one_apply, e, Finsupp.single_apply, eq_comm, Fin.ext_iff]
  · rw [eout A hj, ds, de, ds, de]
    exact outside A ⟨i,hi⟩ j hj
  · rw [eout A hi, de, de]
    exact outside A ⟨j,hj⟩ i hi
  · rw [eout A hi, eout A hj]

lemma em (A B : O n) : embedOrth n (A*B) = embedOrth n A * embedOrth n B := by
  apply basis
  intro j
  rw [Module.End.mul_apply]
  by_cases h : j < n
  · let v : Fin n := ⟨j,h⟩
    rw [ein (A*B) v, ein B v, map_sum]
    simp only [map_smul, ein, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm (f := fun i k : Fin n => (B.val i v * A.val k i) • e k)]
    change (∑ i, (A.val * B.val) i v • e i) = _
    simp [Matrix.mul_apply, Finset.sum_smul, mul_comm]
  · rw [eout _ h, eout _ h, eout _ h]

lemma ei : Function.Injective (embedOrth n) := by
  intro A B h
  apply Subtype.ext
  ext i j
  rw [← entry A i j, h, entry]

lemma oper (k : ℕ) (φ : Fin k → (ℕ ↪ ℕ)) (t : Fin k → E)
    (h : ∀ i j, i ≠ j → Disjoint (Set.range (φ i)) (Set.range (φ j)))
    (a : ∀ i, IsInfOrth (t i)) :
    IsInfOrth (List.ofFn fun i => pushOrth (φ i) (t i)).prod ∧
    ∀ σ : Equiv.Perm (Fin k), (List.ofFn fun i => pushOrth (φ (σ i)) (t (σ i))).prod =
      (List.ofFn fun i => pushOrth (φ i) (t i)).prod := by
  constructor
  · apply prodO
    intro u hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
    exact po _ _ (a i)
  · intro σ
    apply (σ.ofFn_comp_perm (fun i => pushOrth (φ i) (t i))).prod_eq'
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact pc _ _ _ _ (h _ _ (σ.injective.ne (ne_of_lt hij)))

lemma oneD (m n : ℕ) : orthDirectSum (1 : O m) (1 : O n) = 1 := by
  apply Subtype.ext
  change reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 0 (1 : Matrix (Fin n) (Fin n) ℝ)) = 1
  simp [fromBlocks_one, reindex_apply]

lemma dis (A : O m) (B : O n) :
    orthDirectSum A 1 * orthDirectSum 1 B = orthDirectSum A B ∧
    orthDirectSum 1 B * orthDirectSum A 1 = orthDirectSum A B := by
  simp [← dm]

lemma oneE (n : ℕ) : embedOrth n 1 = 1 := by
  apply basis
  intro i
  by_cases h : i < n
  · rw [ein _ ⟨i,h⟩]
    change (∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) j ⟨i,h⟩ • e j) = e i
    simp [Matrix.one_apply]
  · exact eout _ h

lemma oneP : pushOrth f 1 = 1 := by
  apply basis
  intro i
  by_cases h : i ∈ Set.range f
  · obtain ⟨j,rfl⟩ := h
    rw [pin]
    exact lin f j
  · exact pout _ _ h

lemma reflP : pushOrth (Function.Embedding.refl ℕ) T = T := by
  apply basis
  intro i
  simpa [leq, embDomain_refl] using pin (Function.Embedding.refl ℕ) T i

noncomputable def R (n : ℕ) (s : unitInterval) := blockRot n (s.val * (Real.pi / 2))

lemma cr (n : ℕ) : Continuous (R n) :=
  (rc n).comp (continuous_subtype_val.mul continuous_const)

lemma r0 (n : ℕ) : R n 0 = 1 := by simp [R, rz]

lemma r1 (A B : O n) : R n 1 * orthDirectSum A B * (R n 1)⁻¹ = orthDirectSum B A := by
  simp [R, swapR]

lemma ch (n : ℕ) : Continuous (fun p : unitInterval × O n × O n =>
    orthDirectSum p.2.1 (1 : O n) *
      (R n p.1 * orthDirectSum p.2.2 (1 : O n) * (R n p.1)⁻¹)) := by
  have a := dc n n
  have b := cr n
  exact (a.comp (continuous_snd.fst.prodMk continuous_const)).mul
    (((b.comp continuous_fst).mul (a.comp (continuous_snd.snd.prodMk continuous_const))).mul
      (b.comp continuous_fst).inv)

lemma ck (n : ℕ) : Continuous (fun p : unitInterval × O n × O n =>
    R n p.1 * orthDirectSum p.2.1 p.2.2 * (R n p.1)⁻¹) :=
  (((cr n).comp continuous_fst).mul ((dc n n).comp continuous_snd)).mul
    ((cr n).comp continuous_fst).inv

end Mo510134
open Mo510134

theorem OMA.solution : type_of% @OMA.S_mo_510134.main := by
  refine ⟨fun m n => ⟨dc m n, oneD m n, dm, dis, ?_, di⟩,
    fun n => ⟨rc n, rz n, swapR, ?_, ?_⟩,
    po, oneP, pm, reflP, pt, pc, oper, fun n => ⟨eo, oneE n, em, ei⟩⟩
  · exact (dc m n).comp (continuous_id.prodMk (continuous_const (y := 1)))
  · refine ⟨_, ch n, ?_, ?_⟩
    · intro A B
      simp [r0, ← dm]
    · intro A B
      rw [r1, (dis A B).1]
  · refine ⟨_, ck n, ?_, r1⟩
    intro A B
    simp [r0]
