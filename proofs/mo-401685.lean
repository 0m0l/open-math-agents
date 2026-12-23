import OMAStatements.S_mo_401685
import Mathlib
open OMA.S_mo_401685 Matrix

namespace QProof
noncomputable section

variable {k : Type*} [Field k]

open Polynomial in
lemma positive [Infinite k] (p : Polynomial k) (c : k) (hc : c ≠ 0) (z : ℤ)
    (h : ∀ t : k, t ≠ 0 → p.eval t = t ^ z * c) : 0 ≤ z := by
  by_contra! hz
  let n := (-z).toNat
  have hn : 0 < n := by omega
  have he : X ^ n * p = C c := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_univ.sdiff (Set.finite_singleton (0 : k))).mono ?_
    intro t ht
    have ht' : t ≠ 0 := ht.2
    change eval t _ = eval t _
    rw [eval_mul, eval_pow, eval_X, h t ht', eval_C, ← mul_assoc, ← zpow_natCast,
      ← zpow_add₀ ht', show (n : ℤ) + z = 0 by omega, zpow_zero, one_mul]
  have := congrArg (eval (0 : k)) he
  simp [zero_pow hn.ne', hc.symm] at this

lemma proj {n : ℕ} (W : Submodule k (Fin n → k)) :
    ∃ P : Matrix (Fin n) (Fin n) k, (∀ x, P *ᵥ x ∈ W) ∧
      (∀ x ∈ W, P *ᵥ x = x) ∧
      ∀ t : k, (1 + (t - 1) • P).det = t ^ Module.finrank k W := by
  obtain ⟨U,h⟩ := W.exists_isCompl
  let p := W.projection U h
  refine ⟨LinearMap.toMatrix' p, fun x => ?_, fun x hx => ?_, fun t => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact (W.projectionOnto U h x).property
  · rw [LinearMap.toMatrix'_mulVec]
    exact Submodule.projection_apply_of_mem_left h hx
  let e := W.prodEquivOfIsCompl U h
  let l := (t • (LinearMap.id : W →ₗ[k] W)).prodMap (LinearMap.id : U →ₗ[k] U)
  have he : LinearMap.id + (t - 1) • p = e.toLinearMap ∘ₗ l ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨w,u⟩,rfl⟩ := e.surjective x
    simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change (w.val + u.val) + (t - 1) • p (w.val + u.val) = t • w.val + u.val
    rw [map_add, show p w.val = w.val from Submodule.projection_apply_of_mem_left h w.property,
      show p u.val = 0 from Submodule.projection_apply_of_mem_right h u.property]
    module
  rw [← LinearMap.toMatrix'_id, ← map_smul, ← map_add, LinearMap.det_toMatrix', he,
    LinearMap.det_conj]
  simp [l, LinearMap.det_prodMap, LinearMap.det_smul]

universe u
variable {V E : Type u} [Fintype V] {s d : E → V} {a : V → ℕ}
variable {σ : V → ℤ} {f : MvPolynomial (RepVar s d a) k}

lemma weight (g : GLProd a k) (t : k) (ht : t ≠ 0) (r : V → ℕ)
    (hg : ∀ v, (g v).val.det = t ^ r v) (σ : V → ℤ) :
    (∏ v, (g v).val.det ^ σ v) = t ^ (∑ v, σ v * (r v : ℤ)) := by
  have hs (S : Finset V) : t ^ (∑ v ∈ S, σ v * (r v : ℤ)) =
      ∏ v ∈ S, t ^ (σ v * (r v : ℤ)) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih => rw [Finset.sum_insert hv, Finset.prod_insert hv, zpow_add₀ ht, ih]
  rw [hs]
  apply Finset.prod_congr rfl
  intro v _
  rw [hg, mul_comm, _root_.zpow_mul, zpow_natCast]

lemma king [Infinite k] (hf : IsSemiInvariant s d a σ f)
    (M : RepSpace s d a k) (hm : evalRep M f ≠ 0) :
    (∑ v, σ v * (a v : ℤ)) = 0 ∧
    ∀ W : ∀ v, Submodule k (Fin (a v) → k), IsSubrep M W →
      0 ≤ ∑ v, σ v * (Module.finrank k (W v) : ℤ) := by
  classical
  constructor
  · let z := ∑ v, σ v * (a v : ℤ)
    have h : ∀ t : k, t ≠ 0 → t ^ z = 1 := by
      intro t ht
      let g : GLProd a k := fun v =>
        ((isUnit_iff_isUnit_det _).mpr (show IsUnit (t • (1 : Matrix (Fin (a v)) _ k)).det by
          simp [isUnit_iff_ne_zero, ht])).unit
      have hact : glAction g M = M := by
        funext e
        change (g (d e)).val * M e * (g (s e))⁻¹.val = M e
        have he : (g (d e)).val * M e = M e * (g (s e)).val := by
          change (t • (1 : Matrix _ _ k)) * M e = M e * (t • (1 : Matrix _ _ k))
          simp [Matrix.smul_mul, Matrix.mul_smul]
        rw [he, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      have h := hf g M
      rw [hact, weight g t ht a (by
        intro v
        change (t • (1 : Matrix (Fin (a v)) _ k)).det = _
        simp)] at h
      exact mul_right_cancel₀ hm (h.symm.trans (one_mul _).symm)
    have h₁ := positive (Polynomial.C (1 : k)) 1 one_ne_zero z (by
      intro t ht
      simp [h t ht])
    have h₂ := positive (Polynomial.C (1 : k)) 1 one_ne_zero (-z) (by
      intro t ht
      simp [_root_.zpow_neg, h t ht])
    exact le_antisymm (neg_nonneg.mp h₂) h₁
  intro W hw
  choose P hP hp hd using fun v => proj (W v)
  let D : RepSpace s d a k := fun e => P (d e) * M e - M e * P (s e)
  have hD (e : E) : D e * P (s e) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    simp only [D, Matrix.sub_mul, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      hp _ _ (hP _ _), hp _ _ (hw e _ (hP _ _)), sub_self, Matrix.zero_mulVec]
  let X : RepVar s d a → Polynomial k := fun x =>
    Polynomial.C (M x.1 x.2.1 x.2.2) + (Polynomial.X - 1) * Polynomial.C (D x.1 x.2.1 x.2.2)
  apply positive (MvPolynomial.eval₂Hom Polynomial.C X f) _ hm
  intro t ht
  let g : GLProd a k := fun v =>
    ((isUnit_iff_isUnit_det _).mpr (show IsUnit (1 + (t - 1) • P v).det by
      rw [hd]
      exact (isUnit_iff_ne_zero.mpr ht).pow _)).unit
  have act (e : E) : glAction g M e = M e + (t - 1) • D e := by
    have he : (g (d e)).val * M e = (M e + (t - 1) • D e) * (g (s e)).val := by
      change (1 + (t - 1) • P (d e)) * M e = _ * (1 + (t - 1) • P (s e))
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hD, smul_zero, add_zero]
      unfold D
      module
    unfold glAction
    rw [he, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [← weight g t ht (fun v => Module.finrank k (W v)) (fun v => hd v t), ← hf]
  change ((Polynomial.evalRingHom t).comp (MvPolynomial.eval₂Hom Polynomial.C X)) f = _
  unfold evalRep
  congr 1
  apply MvPolynomial.ringHom_ext
  · intro c
    simp
  · intro x
    simp [X, act]

variable {b : V → ℕ}

abbrev Idx {T : Type u} (a b : T → ℕ) := Σ v, Fin (a v) × Fin (b v)

def unpack {R : Type*} (x : Idx a b → R) (v : V) :
    Matrix (Fin (a v)) (Fin (b v)) R := Matrix.of fun i j => x ⟨v,i,j⟩

section
variable [DecidableEq V]

def blocks (b : V → ℕ) (g : GLProd a k) : Matrix (Idx a b) (Idx a b) k :=
  blockDiagonal' fun v => blockDiagonal fun _ : Fin (b v) => (g v).val

lemma block_act (g : GLProd a k) (x : Idx a b → k) (v : V) :
    unpack (blocks b g *ᵥ x) v = (g v).val * unpack x v := by
  ext i j
  simp only [unpack, of_apply, mulVec, dotProduct, Fintype.sum_sigma, blocks]
  rw [Fintype.sum_eq_single v]
  · simp [Fintype.sum_prod_type, blockDiagonal_apply, Matrix.mul_apply]
  · intro w hw
    simp [blockDiagonal'_apply_ne _ _ _ (Ne.symm hw)]

lemma block_det (g : GLProd a k) (b : V → ℕ) :
    (blocks b g).det = ∏ v, (g v).val.det ^ b v := by
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have ht : (blocks b g).BlockTriangular Sigma.fst := by
    rintro ⟨v,i⟩ ⟨w,j⟩ h
    exact blockDiagonal'_apply_ne _ _ _ (ne_of_gt h)
  rw [ht.det_fintype]
  apply Finset.prod_congr rfl
  intro v _
  let e : (Fin (a v) × Fin (b v)) ≃ {x : Idx a b // x.1 = v} :=
    Equiv.ofBijective (fun x => ⟨⟨v,x⟩, rfl⟩) (by
      constructor
      · intro x y h
        simpa using h
      · rintro ⟨⟨w,i⟩,h⟩
        change w = v at h
        subst w
        exact ⟨i,rfl⟩)
  rw [← det_submatrix_equiv_self e]
  have he : ((blocks b g).toSquareBlock Sigma.fst v).submatrix e e =
      blockDiagonal (fun _ : Fin (b v) => (g v).val) := by
    ext i j
    simp [blocks, toSquareBlock, toSquareBlockProp, toBlock, e, Equiv.ofBijective]
  rw [he, det_blockDiagonal]
  simp

end

abbrev Arr (s d : E → V) (a b : V → ℕ) := Idx (a ∘ d) (b ∘ s)

variable [DecidableEq V]

section
variable {R : Type*} [CommRing R]

def diff (N : RepSpace s d b R) (M : RepSpace s d a R)
    (r : Idx a b ≃ Arr s d a b) : (Idx a b → R) →ₗ[R] (Idx a b → R) where
  toFun x i := (M (r i).1 * unpack x (s (r i).1) -
    unpack x (d (r i).1) * N (r i).1) (r i).2.1 (r i).2.2
  map_add' x y := by
    have h (v : V) : unpack (x + y) v = unpack x v + unpack y v := rfl
    ext i
    simp [h, Matrix.mul_add, Matrix.add_mul]
    ring
  map_smul' t x := by
    have h (v : V) : unpack (t • x) v = t • unpack x v := rfl
    ext i
    simp [h, Matrix.mul_smul, Matrix.smul_mul, mul_sub]

def mat (N : RepSpace s d b R) (M : RepSpace s d a R)
    (r : Idx a b ≃ Arr s d a b) := LinearMap.toMatrix' (diff N M r)

lemma mat_act (N : RepSpace s d b R) (M : RepSpace s d a R)
    (r : Idx a b ≃ Arr s d a b) (x : Idx a b → R) (i : Idx a b) :
    (mat N M r *ᵥ x) i = (M (r i).1 * unpack x (s (r i).1) -
      unpack x (d (r i).1) * N (r i).1) (r i).2.1 (r i).2.2 := by
  rw [mat, LinearMap.toMatrix'_mulVec]
  rfl

end

variable (N : RepSpace s d b k) (M : RepSpace s d a k) (r : Idx a b ≃ Arr s d a b)

def poly (N : RepSpace s d b k) (r : Idx a b ≃ Arr s d a b) :
    MvPolynomial (RepVar s d a) k :=
  (mat (fun e => (N e).map MvPolynomial.C)
    (fun e => Matrix.of fun i j => MvPolynomial.X (⟨e,i,j⟩ : RepVar s d a)) r).det

lemma ev : evalRep M (poly N r) = (mat N M r).det := by
  unfold evalRep poly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, mat, LinearMap.toMatrix'_apply, diff, Matrix.mul_apply,
    unpack, Pi.single_apply, apply_ite]

lemma detect : evalRep M (poly N r) ≠ 0 ↔
    ∀ φ : ∀ v, Matrix (Fin (a v)) (Fin (b v)) k, IsQuiverHom N M φ → φ = 0 := by
  rw [ev, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  constructor
  · intro h φ hφ
    let x : Idx a b → k := fun i => φ i.1 i.2.1 i.2.2
    have hx : x = 0 := by
      apply h
      rw [mulVec_zero]
      funext i
      rw [mat_act, show unpack x = φ from rfl, hφ, sub_self]
      rfl
    funext v
    ext i j
    exact congrFun hx ⟨v,i,j⟩
  · intro h x y he
    have hu : unpack (x - y) = 0 := by
      apply h
      intro e
      apply sub_eq_zero.mp
      ext i j
      have hz := congrFun (show mat N M r *ᵥ (x - y) = 0 by rw [mulVec_sub, he, sub_self])
        (r.symm ⟨e,i,j⟩)
      rw [mat_act, r.apply_symm_apply] at hz
      exact hz
    apply sub_eq_zero.mp
    funext i
    exact congrArg (fun z => z i.1 i.2.1 i.2.2) hu

variable [Fintype E] [DecidableEq E]

lemma transform (g : GLProd a k) :
    mat N (glAction g M) r * blocks b g =
    (blocks (b ∘ s) (a := a ∘ d) (fun e => g (d e))).submatrix r r * mat N M r := by
  apply ext_of_mulVec_single
  intro j
  generalize (Pi.single j 1 : Idx a b → k) = x
  rw [← mulVec_mulVec, ← mulVec_mulVec, submatrix_mulVec_equiv]
  funext i
  rw [mat_act, block_act, block_act]
  let y := (mat N M r *ᵥ x) ∘ r.symm
  have hy (e : E) : unpack (a := a ∘ d) (b := b ∘ s) y e =
      M e * unpack x (s e) - unpack x (d e) * N e := by
    ext p q
    change (mat N M r *ᵥ x) (r.symm ⟨e,p,q⟩) = _
    rw [mat_act, r.apply_symm_apply]
  change _ = unpack (a := a ∘ d) (b := b ∘ s)
    (blocks (b ∘ s) (a := a ∘ d) (fun e => g (d e)) *ᵥ y) (r i).1 (r i).2.1 (r i).2.2
  rw [block_act, hy]
  simp only [glAction, Matrix.mul_sub, Matrix.mul_assoc, Function.comp_apply]
  rw [← Matrix.mul_assoc (g (s (r i).1))⁻¹.val, Units.inv_mul, Matrix.one_mul]

lemma semi : IsSemiInvariant s d a
    (fun v => (∑ e, if d e = v then (b (s e) : ℤ) else 0) - (b v : ℤ)) (poly N r) := by
  classical
  intro g M
  have hn (v : V) : (g v).val.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp (g v).isUnit)
  have he := congrArg Matrix.det (transform N M r g)
  rw [det_mul, det_mul, det_submatrix_equiv_self, block_det, block_det] at he
  rw [ev, ev]
  apply mul_right_cancel₀ (show (∏ v, (g v).val.det ^ b v) ≠ 0 from
    Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hn v))
  rw [he, mul_right_comm _ (mat N M r).det, ← Finset.prod_mul_distrib]
  congr 1
  have h (v : V) :
      (g v).val.det ^ ((∑ e, if d e = v then (b (s e) : ℤ) else 0) - (b v : ℤ)) *
        (g v).val.det ^ b v = ∏ e, if d e = v then (g v).val.det ^ b (s e) else 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (hn v), sub_add_cancel]
    have hs : (∑ e, if d e = v then (b (s e) : ℤ) else 0) =
        ((∑ e, if d e = v then b (s e) else 0 : ℕ) : ℤ) := by simp
    rw [hs, zpow_natCast, ← Finset.prod_pow_eq_pow_sum]
    simp [apply_ite]
  simp_rw [h]
  rw [Finset.prod_comm]
  simp

section

abbrev S : Unit → Fin 2 := fun _ => 0
abbrev T : Unit → Fin 2 := fun _ => 1
abbrev A (n : ℕ) : Fin 2 → ℕ := fun _ => n

variable {n : ℕ}

lemma det_ev (M : RepSpace S T (A n) k) :
    evalRep M (detPolyA2 n k) = (M ()).det := by
  unfold evalRep detPolyA2
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

lemma dense [Infinite k] (p : MvPolynomial (RepVar S T (A n)) k)
    (h : ∀ M : RepSpace S T (A n) k, IsUnit (M ()) → evalRep M p = 0) : p = 0 := by
  have hd : detPolyA2 n k ≠ 0 := by
    intro he
    have hh := det_ev (n := n) (k := k) (fun _ => 1)
    rw [he] at hh
    simp [evalRep] at hh
  apply (mul_eq_zero.mp (show p * detPolyA2 n k = 0 from ?_)).resolve_right hd
  apply MvPolynomial.funext
  intro x
  let M : RepSpace S T (A n) k := fun e => Matrix.of fun i j => x ⟨e,i,j⟩
  rw [map_mul, map_zero]
  change evalRep M p * evalRep M (detPolyA2 n k) = 0
  rw [det_ev]
  by_cases hm : (M ()).det = 0
  · rw [hm, mul_zero]
  rw [h M ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm)), zero_mul]

lemma det_semi : IsSemiInvariant S T (A n)
    (fun v => if v = 1 then 1 else -1) (detPolyA2 n k) := by
  intro g M
  rw [det_ev, det_ev]
  have hi : (g 0)⁻¹.val.det = (g 0).val.det⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← det_mul, Units.inv_mul, det_one]
  simp [glAction, S, T, Fin.prod_univ_two, det_mul, hi]
  ring

lemma classify [Infinite k] (hn : 0 < n) (σ : Fin 2 → ℤ)
    (f : MvPolynomial (RepVar S T (A n)) k) (hf : IsSemiInvariant S T (A n) σ f) :
    (σ 0 + σ 1 ≠ 0 ∨ σ 1 < 0 → f = 0) ∧
    ∀ m : ℕ, σ 1 = (m : ℤ) → ∃ c : k, f = MvPolynomial.C c * (detPolyA2 n k) ^ m := by
  constructor
  · intro h
    apply dense
    intro M _
    by_contra hm
    obtain ⟨hb, hw⟩ := king hf M hm
    rw [Fin.sum_univ_two, show A n 0 = n from rfl, ← add_mul] at hb
    let W : ∀ v, Submodule k (Fin (A n v) → k) := fun v => if v = 1 then ⊤ else ⊥
    have hw' := hw W (by intro e x _; simp [W,T])
    simp [Fin.sum_univ_two, W, A] at hw'
    rcases h with h | h
    · exact (mul_ne_zero h (by positivity)) hb
    · exact (not_lt.mpr hw') (mul_neg_of_neg_of_pos h (by positivity))
  intro m hm
  let I : RepSpace S T (A n) k := fun _ => 1
  refine ⟨evalRep I f, sub_eq_zero.mp (dense _ ?_)⟩
  intro M hu
  let g : GLProd (A n) k := fun v => if v = 1 then hu.unit else 1
  have he : glAction g I = M := by
    funext e
    cases e
    simp [glAction, g, I, S, T]
  have hh := hf g I
  rw [he] at hh
  simp [g, Fin.prod_univ_two, hm] at hh
  have hd := det_ev M
  unfold evalRep at *
  rw [map_sub, map_mul, MvPolynomial.eval_C, map_pow, hd, hh, mul_comm, sub_self]

end
end
end QProof

open QProof in
theorem OMA.solution : type_of% @OMA.S_mo_401685.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V E _ s d a k _ _ σ f hf M hm
    exact king hf M hm
  · intro V E _ _ _ s d a b k _ h N
    classical
    let r : Idx a b ≃ Arr s d a b := Fintype.equivOfCardEq (by
      simpa [Idx, Arr, Fintype.card_sigma] using h)
    exact ⟨poly N r, semi N r, fun M => detect N M r⟩
  · intro V E _ s d a k _ M h σ f p hf hp
    by_cases hz : evalRep M f = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, h _ ?_⟩
      intro g
      simp only [map_one, map_zero, one_mul, zero_mul, add_zero, hf g M, hz, mul_zero]
    refine ⟨evalRep M p, -evalRep M f, Or.inr (neg_ne_zero.mpr hz), h _ ?_⟩
    intro g
    have hu := hf g M
    have hv := hp g M
    unfold evalRep at *
    rw [map_add, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, hu, hv]
    ring
  · intro n hn k _ _
    refine ⟨det_semi, ?_, classify hn⟩
    intro M
    rw [det_ev, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
