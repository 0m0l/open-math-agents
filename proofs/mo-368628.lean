import OMAStatements.S_mo_368628
import Mathlib

open OMA.S_mo_368628 SemidirectProduct Multiplicative
open scoped commutatorElement

namespace SurfaceProof
noncomputable section

variable {h : ℕ} {F : Type} [Group F]

abbrev I (h : ℕ) := Fin h ⊕ Fin h

lemma rel (f : I h → F) :
    FreeGroup.lift f (surfaceRelator h) =
      (List.finRange h).foldr (fun i z =>
        (f (.inl i) * f (.inr i) * (f (.inl i))⁻¹ * (f (.inr i))⁻¹) * z) 1 := by
  unfold surfaceRelator
  induction List.finRange h with
  | nil => simp
  | cons i l ih => simp [ih]

def tuples (h : ℕ) (F : Type) [Group F] :
    (SurfaceGroup h →* F) ≃ SurfaceTuples h F where
  toFun f := ⟨(fun i => f (PresentedGroup.of (.inl i)), fun i => f (PresentedGroup.of (.inr i))), by
    have e : FreeGroup.lift (fun i : I h => f (PresentedGroup.of i)) =
        f.comp (PresentedGroup.mk {surfaceRelator h}) := by
      apply FreeGroup.ext_hom
      intro i
      rw [FreeGroup.lift_apply_of]
      rfl
    refine (rel (fun i : I h => f (PresentedGroup.of i))).symm.trans ?_
    rw [e, MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]⟩
  invFun t := PresentedGroup.toGroup (f := Sum.elim t.1.1 t.1.2) (by
    rintro r (rfl : r = surfaceRelator h)
    rw [rel]
    exact t.2)
  left_inv f := by
    apply PresentedGroup.ext
    intro i
    rw [PresentedGroup.toGroup.of]
    cases i <;> rfl
  right_inv t := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> simp [PresentedGroup.toGroup.of]

def abMap (h : ℕ) : SurfaceGroup h →* Multiplicative (I h → ℤ) :=
  PresentedGroup.toGroup (f := fun i => ofAdd (Pi.single i (1 : ℤ))) (by
    rintro r (rfl : r = surfaceRelator h)
    rw [rel]
    induction List.finRange h with
    | nil => rfl
    | cons i l ih => simp only [List.foldr_cons, ih]; simp [mul_assoc])

def abBack (h : ℕ) : Multiplicative (I h → ℤ) →* Abelianization (SurfaceGroup h) where
  toFun v := ∏ i : I h, Abelianization.of (PresentedGroup.of i : SurfaceGroup h) ^ (v.toAdd i)
  map_one' := by simp
  map_mul' x y := by simp [zpow_add, Finset.prod_mul_distrib]

def surfaceAb (h : ℕ) : Abelianization (SurfaceGroup h) ≃* Multiplicative (I h → ℤ) := by
  refine MonoidHom.toMulEquiv (Abelianization.lift (abMap h)) (abBack h) ?_ ?_
  · apply Abelianization.hom_ext
    apply PresentedGroup.ext
    intro i
    cases i <;> simp [abMap, abBack, PresentedGroup.toGroup.of, Pi.single_apply, apply_ite]
  · apply MonoidHom.ext
    intro x
    apply toAdd.injective
    funext j
    cases j <;> simp [abBack, map_prod, abMap, PresentedGroup.toGroup.of, Pi.single_apply,
      Finset.sum_apply, apply_ite]

lemma evalTuple (t : SurfaceTuples h F) (i : I h) :
    (tuples h F).symm t (PresentedGroup.of i) = Sum.elim t.1.1 t.1.2 i :=
  by
    change PresentedGroup.toGroup (rels := {surfaceRelator h}) (f := Sum.elim t.1.1 t.1.2)
      (by rintro r (rfl : r = surfaceRelator h); rw [rel]; exact t.2) (PresentedGroup.of i) = _
    rw [PresentedGroup.toGroup.of]

variable {g b : ℕ} {φ : SurfaceGroup b →* MulAut (SurfaceGroup g)}

lemma compat (p : EquivariantSurfaceTuples φ F)
    : let u := (tuples g F).symm p.val.1
      let v := (tuples b F).symm p.val.2
      ∀ q, u.comp (φ q).toMonoidHom = (MulAut.conj (v q)).toMonoidHom.comp u := by
  intro u v
  let S : Subgroup (SurfaceGroup b) :=
    { carrier := { q | ∀ n, u (φ q n) = v q * u n * (v q)⁻¹ }
      one_mem' := fun n => by simp
      mul_mem' := fun {x y} hx hy n => by
        rw [map_mul, MulAut.mul_apply, hx, hy, map_mul, mul_inv_rev]
        simp only [mul_assoc]
      inv_mem' := fun {x} hx n => by
        have e := hx (φ x⁻¹ n)
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at e
        rw [map_inv v, inv_inv, e]
        group }
  have top : ⊤ ≤ S := by
    rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    have e : u.comp (φ (PresentedGroup.of j)).toMonoidHom =
        (MulAut.conj (v (PresentedGroup.of j))).toMonoidHom.comp u := by
      apply PresentedGroup.ext
      intro i
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        u, v, evalTuple]
      exact p.property j i
    exact fun n => DFunLike.congr_fun e n
  exact fun q => MonoidHom.ext (show ∀ n, u (φ q n) = v q * u n * (v q)⁻¹ from
    top (Subgroup.mem_top q))

def paired (φ : SurfaceGroup b →* MulAut (SurfaceGroup g)) (F : Type) [Group F] :
    (SurfaceGroup g ⋊[φ] SurfaceGroup b →* F) ≃ EquivariantSurfaceTuples φ F where
  toFun f := ⟨(tuples g F (f.comp inl), tuples b F (f.comp inr)), by
    intro j i
    let u := f.comp (inl (φ := φ))
    let v := f.comp (inr (φ := φ))
    change (tuples g F).symm (tuples g F u) (φ (PresentedGroup.of j) (PresentedGroup.of i)) =
      Sum.elim (tuples b F v).val.1 (tuples b F v).val.2 j *
      Sum.elim (tuples g F u).val.1 (tuples g F u).val.2 i *
      (Sum.elim (tuples b F v).val.1 (tuples b F v).val.2 j)⁻¹
    rw [← evalTuple, ← evalTuple, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp only [u, v, MonoidHom.comp_apply, inl_aut, map_mul, map_inv]⟩
  invFun p := SemidirectProduct.lift _ _ (compat p)
  left_inv f := by
    apply SemidirectProduct.hom_ext <;> simp only [lift_comp_inl, lift_comp_inr,
      Equiv.symm_apply_apply]
  right_inv p := by
    apply Subtype.ext
    simp only [lift_comp_inl, lift_comp_inr, Equiv.apply_symm_apply]

variable {N Q : Type} [Group N] [Group Q] {a d : Q →* MulAut N}

lemma fiberEq (e : N ⋊[a] Q ≃* N ⋊[d] Q) (he : ∀ n, (e (inl n)).right = 1) (n : N) :
    inl (e (inl n)).left = e (inl n) := by
  apply SemidirectProduct.ext <;> simp [he]

lemma baseEq (e : N ⋊[a] Q ≃* N ⋊[d] Q) (he : ∀ n, (e (inl n)).right = 1)
    (x : N ⋊[a] Q) : (e (inr x.right)).right = (e x).right := by
  obtain ⟨n,q⟩ := x
  rw [mk_eq_inl_mul_inr]
  simp [he]

lemma criterion (a d : Q →* MulAut N) :
    (∃ e : N ⋊[a] Q ≃* N ⋊[d] Q,
      (∀ n, (e (inl n)).right = 1) ∧ (∀ n, (e.symm (inl n)).right = 1)) ↔
    (∃ (α : MulAut N) (β : MulAut Q) (c : Q → N),
      (∀ q r, c (q * r) = c q * d (β q) (c r)) ∧
      (∀ q n, α (a q n) = c q * d (β q) (α n) * (c q)⁻¹)) := by
  constructor
  · rintro ⟨e, he, hi⟩
    let α : MulAut N :=
      { toFun := fun n => (e (inl n)).left
        invFun := fun n => (e.symm (inl n)).left
        left_inv := fun n => by dsimp only; rw [fiberEq e he, e.symm_apply_apply]; rfl
        right_inv := fun n => by dsimp only; rw [fiberEq e.symm hi, e.apply_symm_apply]; rfl
        map_mul' := fun x y => by simp [he] }
    let β : MulAut Q :=
      { toFun := fun q => (e (inr q)).right
        invFun := fun q => (e.symm (inr q)).right
        left_inv := fun q => by dsimp only; rw [baseEq e.symm hi, e.symm_apply_apply]; rfl
        right_inv := fun q => by dsimp only; rw [baseEq e he, e.apply_symm_apply]; rfl
        map_mul' := fun x y => by simp }
    refine ⟨α, β, fun q => (e (inr q)).left, ?_, ?_⟩
    · intro q r
      dsimp only
      rw [map_mul, map_mul]
      rfl
    · intro q n
      have t : (inl (a q n) * inr q : N ⋊[a] Q) = inr q * inl n := by
        rw [inl_aut, map_inv, inv_mul_cancel_right]
      have s := congrArg (fun z => (e z).left) t
      simp only [map_mul, mul_left, he, map_one, MulAut.one_apply] at s
      exact eq_mul_inv_of_mul_eq s
  · rintro ⟨α, β, c, hc, ha⟩
    let e : N ⋊[a] Q ≃* N ⋊[d] Q :=
      { toFun := fun x => ⟨α x.left * c x.right, β x.right⟩
        invFun := fun y => ⟨α.symm (y.left * (c (β.symm y.right))⁻¹), β.symm y.right⟩
        left_inv := fun x => by apply SemidirectProduct.ext <;> simp
        right_inv := fun y => by apply SemidirectProduct.ext <;> simp
        map_mul' := fun x y => by
          apply SemidirectProduct.ext
          · simp only [mul_left, mul_right, map_mul, hc, ha]
            group
          · simp }
    exact ⟨e, fun n => map_one β, fun n => map_one β.symm⟩

abbrev C (a : Q →* MulAut N) := Abelianization N ⧸ coinvariantSubgroup a

def proj (a : Q →* MulAut N) : N →* C a :=
  (QuotientGroup.mk' (coinvariantSubgroup a)).comp Abelianization.of

lemma invariant (a : Q →* MulAut N) (q : Q) (n : N) : proj a (a q n) = proj a n := by
  apply eq_of_mul_inv_eq_one
  unfold proj
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_inv, ← map_mul,
    QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_closure ⟨q, n, rfl⟩

def out (a : Q →* MulAut N) : N ⋊[a] Q →* C a × Abelianization Q where
  toFun x := (proj a x.left, Abelianization.of x.right)
  map_one' := by simp
  map_mul' x y := by simp [invariant]

def fromC (a : Q →* MulAut N) : C a →* Abelianization (N ⋊[a] Q) :=
  QuotientGroup.lift _ (Abelianization.lift (Abelianization.of.comp inl)) (by
    rw [coinvariantSubgroup, Subgroup.closure_le]
    rintro _ ⟨q, n, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_inv, Abelianization.lift_apply_of,
      Abelianization.lift_apply_of, MonoidHom.comp_apply, MonoidHom.comp_apply,
      inl_aut, map_inv, map_mul, map_mul, map_inv]
    simp [mul_comm, mul_assoc])

def back (a : Q →* MulAut N) : C a × Abelianization Q →* Abelianization (N ⋊[a] Q) where
  toFun p := fromC a p.1 * Abelianization.lift (Abelianization.of.comp inr) p.2
  map_one' := by simp
  map_mul' p r := by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; ac_rfl

lemma abSurj {G : Type} [Group G] (x : Abelianization G) : ∃ y : G, Abelianization.of y = x :=
  QuotientGroup.induction_on x fun y => ⟨y, rfl⟩

def splitAb (a : Q →* MulAut N) :
    Abelianization (N ⋊[a] Q) ≃* C a × Abelianization Q := by
  refine MonoidHom.toMulEquiv (Abelianization.lift (out a)) (back a) ?_ ?_
  · apply Abelianization.hom_ext
    apply MonoidHom.ext
    rintro ⟨n,q⟩
    change Abelianization.of (inl n) * Abelianization.of (inr q) =
      Abelianization.of (⟨n,q⟩ : N ⋊[a] Q)
    rw [← map_mul, ← mk_eq_inl_mul_inr]
  · apply MonoidHom.ext
    rintro ⟨x,y⟩
    obtain ⟨q,rfl⟩ := abSurj y
    obtain ⟨z,rfl⟩ := QuotientGroup.mk'_surjective (coinvariantSubgroup a) x
    obtain ⟨n,rfl⟩ := abSurj z
    change Abelianization.lift (out a) (Abelianization.of (inl n) * Abelianization.of (inr q)) =
      (proj a n, Abelianization.of q)
    rw [← map_mul, ← mk_eq_inl_mul_inr, Abelianization.lift_apply_of]
    rfl

abbrev T := Multiplicative (ℤ × ℤ)
abbrev S := SurfaceGroup 1

def A : S := PresentedGroup.of (.inl 0)
def B : S := PresentedGroup.of (.inr 0)

lemma commuteAB : Commute A B := by
  have t := (tuples 1 S (MonoidHom.id S)).property
  have e : A * B * A⁻¹ * B⁻¹ = 1 := by
    simp [List.finRange_succ] at t
    exact t
  exact eq_mul_of_mul_inv_eq (eq_of_mul_inv_eq_one e)

def coords : S →* T :=
  PresentedGroup.toGroup (f := Sum.elim (fun _ => ofAdd (1,0)) (fun _ => ofAdd (0,1))) (by
    rintro r (rfl : r = surfaceRelator 1)
    rw [rel]
    simp [List.finRange_succ, mul_assoc])

def word : T →* S where
  toFun p := A ^ p.toAdd.1 * B ^ p.toAdd.2
  map_one' := by simp
  map_mul' p q := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
    rw [mul_assoc, ← mul_assoc (A ^ q.toAdd.1),
      ((commuteAB.zpow_left q.toAdd.1).zpow_right p.toAdd.2).eq]
    simp only [mul_assoc]

def torus : S ≃* T := by
  refine MonoidHom.toMulEquiv coords word ?_ ?_
  · apply PresentedGroup.ext
    rintro (i|i) <;> fin_cases i <;>
      simp [coords, word, A, B, PresentedGroup.toGroup.of]
  · apply MonoidHom.ext
    intro x
    ext <;> simp [word, A, B, coords, PresentedGroup.toGroup.of]

abbrev Central (G : Type) [Group G] := commutator G ≤ Subgroup.center G

lemma transfer {G H : Type} [Group G] [Group H] (e : G ≃* H) (h : Central G) :
    Central H := by
  unfold Central
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x, y, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_center_iff]
  intro z
  have t : ⁅e.symm x, e.symm y⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have w := congrArg e (Subgroup.mem_center_iff.mp (h t) (e.symm z))
  simpa only [commutatorElement_def, map_mul, map_inv, MulEquiv.apply_symm_apply] using w

def shear : MulAut T :=
  AddEquiv.toMultiplicative (show (ℤ × ℤ) ≃+ (ℤ × ℤ) from
    { toFun := fun p => (p.1 + p.2, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      map_add' := fun p q => by ext <;> simp; ring })

def flipX : MulAut T :=
  AddEquiv.toMultiplicative (show (ℤ × ℤ) ≃+ (ℤ × ℤ) from
    { toFun := fun p => (p.2 - p.1, p.2)
      invFun := fun p => (p.2 - p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      map_add' := fun p q => by ext <;> simp; ring })

def act (u : MulAut T) : T →* MulAut T where
  toFun q := u ^ q.toAdd.1
  map_one' := by simp
  map_mul' q r := by simp [zpow_add]

def X (k : ℤ) : T := ofAdd (k,0)
def Y (k : ℤ) : T := ofAdd (0,k)

lemma step (u : MulAut T) : act u (X 1) = u := zpow_one _

lemma keep (u : MulAut T) (hu : ∀ p : T, (u p).toAdd.2 = p.toAdd.2) (q n : T) :
    (act u q n).toAdd.2 = n.toAdd.2 := by
  refine zpow_induction_left (g := u) (P := fun v : MulAut T => (v n).toAdd.2 = n.toAdd.2)
    rfl (fun v hv => (hu (v n)).trans hv) ?_ q.toAdd.1
  intro v hv
  have t := hu (u⁻¹ (v n))
  rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply] at t
  exact t.symm.trans hv

lemma coins (u v : MulAut T) (hu : ∀ p : T, (u p).toAdd.2 = p.toAdd.2)
    (hv : ∀ k, v (Y k) * (Y k)⁻¹ = X k) :
    coinvariantSubgroup (act u) ≤ coinvariantSubgroup (act v) := by
  rw [coinvariantSubgroup, Subgroup.closure_le]
  rintro _ ⟨q,n,rfl⟩
  let k := (act u q n).toAdd.1 - n.toAdd.1
  have e : act u q n * n⁻¹ = X k := by
    ext <;> simp [X, k, keep u hu, sub_eq_add_neg]
  rw [← map_inv, ← map_mul, e, ← hv, ← step v, map_mul, map_inv]
  exact Subgroup.subset_closure ⟨X 1, Y k, rfl⟩

lemma same : coinvariantSubgroup (act shear) = coinvariantSubgroup (act flipX) := by
  apply le_antisymm
  · apply coins _ _ (fun _ => rfl)
    intro k
    change ofAdd (k - 0,k) * (ofAdd (0,k))⁻¹ = X k
    ext <;> simp [X]
  · apply coins _ _ (fun _ => rfl)
    intro k
    change ofAdd (0 + k,k) * (ofAdd (0,k))⁻¹ = X k
    ext <;> simp [X]

lemma fixed (q n : T) (h : n.toAdd.2 = 0) : act shear q n = n := by
  have e : shear n = n := by
    change ofAdd (n.toAdd.1 + n.toAdd.2, n.toAdd.2) = n
    rw [h, add_zero, ← h]
    rfl
  have i : shear⁻¹ n = n := by
    apply shear.injective
    rw [← MulAut.mul_apply, mul_inv_cancel, MulAut.one_apply, e]
  refine zpow_induction_left (g := shear) (P := fun v : MulAut T => v n = n)
    rfl ?_ ?_ q.toAdd.1
  · intro v hv
    rw [MulAut.mul_apply, hv, e]
  · intro v hv
    rw [MulAut.mul_apply, hv, i]

lemma good : Central (T ⋊[act shear] T) := by
  let f : T ⋊[act shear] T →* Multiplicative ℤ × T :=
    { toFun := fun x => (ofAdd x.left.toAdd.2, x.right)
      map_one' := by simp
      map_mul' := fun x y => by
        simp [keep shear (fun _ => rfl)] }
  intro x hx
  have e := MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker f hx)
  have hr : x.right = 1 := congrArg Prod.snd e
  have hl : x.left.toAdd.2 = 0 := congrArg (fun z => z.1.toAdd) e
  rw [Subgroup.mem_center_iff]
  intro y
  apply SemidirectProduct.ext
  · rw [mul_left, mul_left, hr, map_one, MulAut.one_apply, fixed _ _ hl, mul_comm]
  · rw [mul_right, mul_right, mul_comm]

lemma bad : ¬ Central (T ⋊[act flipX] T) := by
  intro h
  let w : T ⋊[act flipX] T := inr (X 1)
  have t : ⁅w, inl (X 1)⁆ ∈ commutator (T ⋊[act flipX] T) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have e := Subgroup.mem_center_iff.mp (h t) w
  have c : ⁅w, inl (X 1)⁆ = inl (φ := act flipX) (X (-2)) := by
    unfold w
    rw [commutatorElement_def, ← map_inv, ← inl_aut, step, ← map_inv, ← map_mul]
    rfl
  rw [c] at e
  have s := congrArg SemidirectProduct.left e
  simp only [w, mul_left, left_inl, left_inr, right_inl, right_inr, map_one,
    step, mul_one, one_mul] at s
  have z : (2 : ℤ) = -2 := congrArg (fun p : T => p.toAdd.1) s
  norm_num at z

def pull (u : MulAut T) : S →* MulAut S where
  toFun q := torus.trans ((act u (torus q)).trans torus.symm)
  map_one' := by ext x; simp
  map_mul' q r := by ext x; simp

def transport (u : MulAut T) : S ⋊[pull u] S ≃* T ⋊[act u] T where
  toFun x := ⟨torus x.left, torus x.right⟩
  invFun x := ⟨torus.symm x.left, torus.symm x.right⟩
  left_inv x := by apply SemidirectProduct.ext <;> simp
  right_inv x := by apply SemidirectProduct.ext <;> simp
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change torus (x.left * torus.symm (act u (torus x.right) (torus y.left))) =
        torus x.left * act u (torus x.right) (torus y.left)
      rw [map_mul, MulEquiv.apply_symm_apply]
    · exact map_mul torus x.right y.right

def models (u : MulAut T) :
    Abelianization (S ⋊[pull u] S) ≃* C (act u) × Abelianization T :=
  (transport u).abelianizationCongr.trans (splitAb (act u))

def sameAb : Abelianization (S ⋊[pull shear] S) ≃* Abelianization (S ⋊[pull flipX] S) := by
  refine (models shear).trans (MulEquiv.trans ?_ (models flipX).symm)
  unfold C
  rw [same]

end
end SurfaceProof

open SurfaceProof

theorem OMA.solution : type_of% @OMA.S_mo_368628.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro h
    exact ⟨fun F _ => ⟨tuples h F⟩, ⟨surfaceAb h⟩⟩
  · intro N Q _ _ a d
    refine ⟨criterion a d, ?_⟩
    intro α β h
    obtain ⟨e, _⟩ := (criterion a d).mpr
      ⟨α, β, fun _ => 1, fun _ _ => by simp, fun q n => by simpa using h q n⟩
    exact ⟨e⟩
  · intro N Q _ _ a
    exact ⟨splitAb a⟩
  · have h₁ := transfer (transport shear).symm good
    have h₂ : ¬ Central (S ⋊[pull flipX] S) := fun h => bad (transfer (transport flipX) h)
    exact ⟨pull shear, pull flipX, ⟨sameAb⟩, h₁, h₂, ⟨fun e => h₂ (transfer e h₁)⟩⟩
  · intro g b φ F _
    exact ⟨paired φ F⟩
  · intro G H _ _ ⟨e⟩
    refine ⟨?_, transfer e, transfer e.symm⟩
    intro F _
    exact ⟨⟨fun f => f.comp e.symm.toMonoidHom, fun f => f.comp e.toMonoidHom,
      fun f => MonoidHom.ext fun x => by simp, fun f => MonoidHom.ext fun x => by simp⟩⟩
