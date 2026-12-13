import OMAStatements.S_mo_120315

/-!
Let V be the integer functions on ℤ/17ℤ whose sum is zero, and let S be cyclic shift
on V × V. If P is the sum of the eight shifts indexed by the nonzero squares, the
involution J sends (x, y) to (x + P y, −y). Set T = S J and take the two semidirect
products of V × V by ℤ with actions T and T³.

Every homomorphism from either group to ℤ vanishes on the lattice, since it is
invariant under cyclic shift and the sum of all shifts is zero. An isomorphism
would therefore conjugate T to T³ or T⁻³ on the lattice. Taking seventeenth and
eighteenth powers, it would preserve J and send S to S³ or S⁻³. Modulo two,
the sum of the square-indexed shifts acts as the identity on the image of J − 1.
For S³ and S⁻³ the corresponding identity fails on the difference of two
coordinate vectors. A unimodular change of the two integer coordinates gives
the isomorphism after crossing with ℤ.
-/

open OMA.S_mo_120315
open scoped BigOperators

namespace OMA.Mo120315

private abbrev Z := Multiplicative ℤ

section MappingTorus

variable {N : Type} [CommGroup N]

private def action (a : MulAut N) : Z →* MulAut N := zpowersHom _ a

private abbrev Torus (a : MulAut N) := N ⋊[action a] Z

private theorem action_apply (a : MulAut N) (t : Z) :
    action a t = a ^ (Multiplicative.toAdd t : ℤ) := rfl

private theorem torus_fg (a : MulAut N) [Group.FG N] : Group.FG (Torus a) := by
  let l : N →* Torus a := SemidirectProduct.inl
  let r : Z →* Torus a := SemidirectProduct.inr
  have h : l.range ⊔ r.range = ⊤ := by
    apply top_unique
    intro x _
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    exact Subgroup.mul_mem _
      ((show l.range ≤ l.range ⊔ r.range from le_sup_left) ⟨_, rfl⟩)
      ((show r.range ≤ l.range ⊔ r.range from le_sup_right) ⟨_, rfl⟩)
  exact Group.fg_def.mpr (h ▸
    ((Group.fg_iff_subgroup_fg l.range).mp inferInstance).sup
      ((Group.fg_iff_subgroup_fg r.range).mp inferInstance))

private theorem torus_torsionFree (a : MulAut N) [IsMulTorsionFree N] :
    IsTorsionFree (Torus a) := by
  intro g hne hfin
  obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
  have hr : g.right = 1 := by
    have hh := congrArg (SemidirectProduct.rightHom : Torus a →* Z) hpow
    rw [map_pow, map_one] at hh
    exact (pow_eq_one_iff.mp hh).resolve_right hn.ne'
  have hg : g = SemidirectProduct.inl g.left := by
    ext <;> simp [hr]
  rw [hg, ← map_pow] at hpow
  have hl : g.left ^ n = 1 := SemidirectProduct.inl_injective (hpow.trans (map_one _).symm)
  exact hne (hg.trans (by rw [(pow_eq_one_iff.mp hl).resolve_right hn.ne', map_one]))

private theorem zpow_period (a : MulAut N) (ha : a ^ (34 : ℕ) = 1) (k : ℤ) :
    a ^ (34 * k : ℤ) = 1 := by
  rw [zpow_mul, show (34 : ℤ) = (34 : ℕ) by rfl, zpow_natCast, ha, one_zpow]

private theorem torus_virtuallyAbelian (a : MulAut N) (ha : a ^ (34 : ℕ) = 1) :
    IsVirtuallyAbelian (Torus a) := by
  let m : Z →* Multiplicative (ZMod 34) := (Int.castAddHom _).toMultiplicative
  let f := m.comp (SemidirectProduct.rightHom : Torus a →* Z)
  have hact (g : Torus a) (hg : g ∈ f.ker) : action a g.right = 1 := by
    have hg' : ((Multiplicative.toAdd g.right : ℤ) : ZMod 34) = 0 := hg
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hg'
    rw [action_apply, hk]
    exact zpow_period a ha k
  refine ⟨f.ker, Subgroup.finiteIndex_ker f, ?_⟩
  intro g hg h hh
  ext <;> simp [hact g hg, hact h hh, mul_comm]

/-- An integral change of the two infinite cyclic coordinates interchanges the actions
of a and a³ when a³⁴ = 1. -/
private def torus_stable (a : MulAut N) (ha : a ^ (34 : ℕ) = 1) :
    Torus a × Z ≃* Torus (a ^ (3 : ℕ)) × Z where
  toFun g :=
    let x := Multiplicative.toAdd g.1.right
    let y := Multiplicative.toAdd g.2
    (⟨g.1.left, Multiplicative.ofAdd (-11 * x + 34 * y)⟩,
      Multiplicative.ofAdd (-x + 3 * y))
  invFun g :=
    let x := Multiplicative.toAdd g.1.right
    let y := Multiplicative.toAdd g.2
    (⟨g.1.left, Multiplicative.ofAdd (3 * x - 34 * y)⟩,
      Multiplicative.ofAdd (x - 11 * y))
  left_inv g := by
    apply Prod.ext
    · apply SemidirectProduct.ext
      · rfl
      · apply Multiplicative.toAdd.injective
        dsimp
        ring
    · apply Multiplicative.toAdd.injective
      dsimp
      ring
  right_inv g := by
    apply Prod.ext
    · apply SemidirectProduct.ext
      · rfl
      · apply Multiplicative.toAdd.injective
        dsimp
        ring
    · apply Multiplicative.toAdd.injective
      dsimp
      ring
  map_mul' g h := by
    apply Prod.ext
    · apply SemidirectProduct.ext
      · simp only [Prod.fst_mul, SemidirectProduct.mul_left, action_apply]
        congr 2
        let x := Multiplicative.toAdd g.1.right
        let y := Multiplicative.toAdd g.2
        change a ^ (x : ℤ) = (a ^ (3 : ℕ)) ^ (-11 * x + 34 * y : ℤ)
        rw [← zpow_natCast, ← zpow_mul]
        change a ^ x = a ^ (3 * (-11 * x + 34 * y) : ℤ)
        rw [show (3 : ℤ) * (-11 * x + 34 * y) = x + 34 * (-x + 3 * y) by ring,
          zpow_add, zpow_period a ha, mul_one]
      · apply Multiplicative.toAdd.injective
        dsimp
        ring
    · apply Multiplicative.toAdd.injective
      dsimp
      ring

end MappingTorus

section ExtractAction

variable {N : Type} [CommGroup N] {a b : MulAut N}

private abbrev leftIn (a : MulAut N) : N →* Torus a := SemidirectProduct.inl

private abbrev rightOut (a : MulAut N) : Torus a →* Z := SemidirectProduct.rightHom

private abbrev rightIn (a : MulAut N) : Z →* Torus a := SemidirectProduct.inr

private def killsLattice (a : MulAut N) : Prop :=
  ∀ (f : Torus a →* Z) (x : N), f (leftIn a x) = 1

private theorem eq_leftIn_of_right_eq_one {g : Torus a} (h : g.right = 1) :
    g = leftIn a g.left := by
  apply SemidirectProduct.ext <;> simp [h]

private theorem iso_preserves_left (ha : killsLattice a) (e : Torus a ≃* Torus b) (x : N) :
    e (leftIn a x) = leftIn b (e (leftIn a x)).left :=
  eq_leftIn_of_right_eq_one (ha ((rightOut b).comp e.toMonoidHom) x)

private def leftEquiv (ha : killsLattice a) (hb : killsLattice b)
    (e : Torus a ≃* Torus b) : N ≃* N where
  toFun x := (e (leftIn a x)).left
  invFun x := (e.symm (leftIn b x)).left
  left_inv x := by
    change (e.symm (leftIn b (e (leftIn a x)).left)).left = x
    rw [← iso_preserves_left ha e x, MulEquiv.symm_apply_apply]
    rfl
  right_inv x := by
    change (e (leftIn a (e.symm (leftIn b x)).left)).left = x
    rw [← iso_preserves_left hb e.symm x, MulEquiv.apply_symm_apply]
    rfl
  map_mul' x y := by
    rw [map_mul, map_mul, SemidirectProduct.mul_left, iso_preserves_left ha e x]
    simp

private def onRight (e : Torus a ≃* Torus b) : Z →* Z :=
  (rightOut b).comp (e.toMonoidHom.comp (rightIn a))

private theorem onRight_apply (ha : killsLattice a) (e : Torus a ≃* Torus b) (g : Torus a) :
    onRight e g.right = (e g).right := by
  conv_rhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
  rw [map_mul, SemidirectProduct.mul_right, iso_preserves_left ha e g.left]
  exact (one_mul _).symm

private theorem onRight_generator (ha : killsLattice a)
    (e : Torus a ≃* Torus b) :
    let d := Multiplicative.toAdd (onRight e (Multiplicative.ofAdd 1))
    d = 1 ∨ d = -1 := by
  let d := Multiplicative.toAdd (onRight e (Multiplicative.ofAdd 1))
  let v := Multiplicative.toAdd (onRight e.symm (Multiplicative.ofAdd 1))
  have he : onRight e (onRight e.symm (Multiplicative.ofAdd 1)) = Multiplicative.ofAdd 1 := by
    change onRight e (e.symm (rightIn b (Multiplicative.ofAdd 1))).right = _
    rw [onRight_apply ha, MulEquiv.apply_symm_apply]
    rfl
  have hp : (Multiplicative.ofAdd 1 : Z) ^ v = onRight e.symm (Multiplicative.ofAdd 1) := by
    apply Multiplicative.toAdd.injective
    change v * 1 = v
    exact mul_one _
  rw [← hp, map_zpow] at he
  have hm : v * d = 1 := congrArg Multiplicative.toAdd he
  exact Int.eq_one_or_neg_one_of_mul_eq_one (by rwa [mul_comm] : d * v = 1)

private theorem move_leftIn (g : Torus a) (x : N) :
    g * leftIn a x = leftIn a (action a g.right x) * g := by
  apply SemidirectProduct.ext <;> simp [mul_comm]

private theorem leftEquiv_intertwines (ha : killsLattice a) (hb : killsLattice b)
    (e : Torus a ≃* Torus b) :
    ∃ (u : N ≃* N) (d : ℤ), (d = 1 ∨ d = -1) ∧ ∀ x, u (a x) = (b ^ d) (u x) := by
  let u := leftEquiv ha hb e
  let t : Z := Multiplicative.ofAdd 1
  let d := Multiplicative.toAdd (onRight e t)
  refine ⟨u, d, onRight_generator ha e, ?_⟩
  intro x
  have ht : action a t = a := zpow_one a
  have hs : rightIn a t * leftIn a x = leftIn a (a x) * rightIn a t := by
    simpa [ht] using move_leftIn (rightIn a t) x
  have h := congrArg e hs
  rw [map_mul, map_mul, iso_preserves_left ha e x, iso_preserves_left ha e (a x)] at h
  change e (rightIn a t) * leftIn b (u x) = leftIn b (u (a x)) * e (rightIn a t) at h
  rw [move_leftIn] at h
  have hr : (e (rightIn a t)).right = onRight e t := rfl
  rw [hr, action_apply] at h
  exact (SemidirectProduct.inl_injective (mul_right_cancel h)).symm

end ExtractAction

section Lattice

private abbrev C := ZMod 17

private def sumMap : (C → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ i, x i
  map_add' x y := Finset.sum_add_distrib
  map_smul' n x := by
    change ∑ i, n • x i = n • ∑ i, x i
    exact Finset.smul_sum.symm

private abbrev V := ↥sumMap.ker
private abbrev L := V × V

private instance : AddGroup.FG V :=
  Module.Finite.iff_addGroup_fg.mp inferInstance

private instance : IsAddTorsionFree V :=
  Subtype.val_injective.isAddTorsionFree sumMap.ker.subtype.toAddMonoidHom

private theorem sum_zero (v : V) : ∑ i, v.1 i = 0 := LinearMap.mem_ker.mp v.2

private def shiftF {R : Type} (t : C) (x : C → R) : C → R :=
  fun i => x (i + t)

private theorem sum_shiftF {R : Type} [AddCommMonoid R] (t : C) (x : C → R) :
    ∑ i, shiftF t x i = ∑ i, x i :=
  Fintype.sum_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

private def shiftV (t : C) : V ≃+ V where
  toFun x := ⟨shiftF t x.1, by
    apply LinearMap.mem_ker.mpr
    change ∑ i, shiftF t x.1 i = 0
    rw [sum_shiftF, sum_zero]⟩
  invFun x := ⟨shiftF (-t) x.1, by
    apply LinearMap.mem_ker.mpr
    change ∑ i, shiftF (-t) x.1 i = 0
    rw [sum_shiftF, sum_zero]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [shiftF, add_assoc]
  right_inv x := by
    apply Subtype.ext
    funext i
    simp [shiftF, add_assoc]
  map_add' _ _ := rfl

private def shiftL (t : C) : L ≃+ L :=
  (shiftV t).prodCongr (shiftV t)

private def S (t : C) : MulAut (Multiplicative L) :=
  (shiftL t).toMultiplicative

private theorem S_zero : S 0 = 1 := by
  apply DFunLike.ext
  intro x
  apply Prod.ext <;> apply Subtype.ext <;> funext i <;> exact congrArg _ (add_zero i)

private theorem S_add (s t : C) : S (s + t) = S s * S t := by
  apply DFunLike.ext
  intro x
  apply Prod.ext <;> apply Subtype.ext <;> funext i
  · exact congrArg _ (by abel : i + (s + t) = i + s + t)
  · exact congrArg _ (by abel : i + (s + t) = i + s + t)

private theorem S_pow (t : C) (n : ℕ) : S t ^ n = S ((n : C) * t) := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih => rw [pow_succ, ih, Nat.cast_succ, add_mul, one_mul, S_add]

private def residues : Finset C := {1, 2, 4, 8, 9, 13, 15, 16}

private def maskF {R : Type} [AddCommMonoid R] (k : C) (x : C → R) : C → R :=
  fun i => ∑ r ∈ residues, shiftF (k * r) x i

private def maskV (k : C) : V →+ V where
  toFun x := ⟨maskF k x.1, by
    apply LinearMap.mem_ker.mpr
    change ∑ i, ∑ r ∈ residues, shiftF (k * r) x.1 i = 0
    rw [Finset.sum_comm]
    simp [sum_shiftF, sum_zero]⟩
  map_zero' := by
    apply Subtype.ext
    funext i
    simp [maskF, shiftF]
  map_add' x y := by
    apply Subtype.ext
    funext i
    change ∑ r ∈ residues, (shiftF (k * r) x.1 i + shiftF (k * r) y.1 i) =
      (∑ r ∈ residues, shiftF (k * r) x.1 i) + ∑ r ∈ residues, shiftF (k * r) y.1 i
    exact Finset.sum_add_distrib

private def Jadd : L ≃+ L where
  toFun x := (x.1 + maskV 1 x.2, -x.2)
  invFun x := (x.1 + maskV 1 x.2, -x.2)
  left_inv x := by
    simp only [map_neg, neg_neg]
    congr 1
    abel
  right_inv x := by
    simp only [map_neg, neg_neg]
    congr 1
    abel
  map_add' x y := by
    apply Prod.ext
    · simp [map_add]
      abel
    · exact neg_add _ _

private def J : MulAut (Multiplicative L) := Jadd.toMultiplicative

private theorem J_sq : J ^ (2 : ℕ) = 1 := by
  apply DFunLike.ext
  intro x
  change Jadd (Jadd x) = x
  exact Jadd.left_inv x

private theorem shift_mask (t k : C) (x : V) :
    shiftV t (maskV k x) = maskV k (shiftV t x) := by
  apply Subtype.ext
  funext i
  change ∑ r ∈ residues, x.1 (i + t + k * r) =
    ∑ r ∈ residues, x.1 (i + k * r + t)
  apply Finset.sum_congr rfl
  intro r _
  exact congrArg x.1 (by abel)

private theorem SJ_commute (t : C) : Commute (S t) J := by
  apply DFunLike.ext
  intro x
  change shiftL t (Jadd x) = Jadd (shiftL t x)
  apply Prod.ext
  · change shiftV t (x.1 + maskV 1 x.2) = shiftV t x.1 + maskV 1 (shiftV t x.2)
    rw [map_add, shift_mask]
  · exact map_neg (shiftV t) x.2

private def T : MulAut (Multiplicative L) := S 1 * J

private theorem T_pow (n : ℕ) : T ^ n = S (n : C) * J ^ n := by
  rw [T, (SJ_commute 1).mul_pow, S_pow, mul_one]

private theorem J_even (k : ℕ) : J ^ (2 * k) = 1 := by
  rw [pow_mul, J_sq, one_pow]

private theorem J_odd (k : ℕ) : J ^ (2 * k + 1) = J := by
  rw [pow_succ, J_even, one_mul]

private theorem T_period : T ^ (34 : ℕ) = 1 := by
  rw [T_pow, show ((34 : ℕ) : C) = 0 by decide, S_zero, one_mul]
  exact J_even 17

private theorem T_cube_period : (T ^ (3 : ℕ)) ^ (34 : ℕ) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, T_period, one_pow]

private theorem T_pow_17 : T ^ (17 : ℕ) = J := by
  rw [T_pow, show ((17 : ℕ) : C) = 0 by decide, S_zero, one_mul]
  exact J_odd 8

private theorem T_pow_18 : T ^ (18 : ℕ) = S 1 := by
  rw [T_pow, show ((18 : ℕ) : C) = 1 by decide, J_even 9, mul_one]

private def evaluateV (i : C) : V →+ ℤ where
  toFun x := x.1 i
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem sum_shiftsV (x : V) : ∑ t : C, shiftV t x = 0 := by
  apply Subtype.ext
  funext i
  change evaluateV i (∑ t : C, shiftV t x) = 0
  rw [map_sum]
  change ∑ t : C, x.1 (i + t) = 0
  exact (Fintype.sum_equiv (Equiv.addLeft i) _ _ (fun _ => rfl)).trans (sum_zero x)

private theorem sum_shiftsL (x : L) : ∑ t : C, shiftL t x = 0 := by
  apply Prod.ext
  · change AddMonoidHom.fst V V (∑ t : C, shiftL t x) = 0
    rw [map_sum]
    exact sum_shiftsV x.1
  · change AddMonoidHom.snd V V (∑ t : C, shiftL t x) = 0
    rw [map_sum]
    exact sum_shiftsV x.2

private theorem kills_of_shift_power (a : MulAut (Multiplicative L)) (m : ℕ)
    (hm : a ^ m = S 1) : killsLattice a := by
  intro f x
  have invariant (c : Z) (v : Multiplicative L) :
      f (leftIn a (action a c v)) = f (leftIn a v) := by
    rw [SemidirectProduct.inl_aut]
    simp
  have generator (v : Multiplicative L) : f (leftIn a (S 1 v)) = f (leftIn a v) := by
    simpa only [action_apply, toAdd_ofAdd, zpow_natCast, hm] using
      invariant (Multiplicative.ofAdd (m : ℤ)) v
  have powers (k : ℕ) (v : Multiplicative L) :
      f (leftIn a ((S 1 ^ k) v)) = f (leftIn a v) := by
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [pow_succ', MulAut.mul_apply, generator, ih]
  let F : L →+ ℤ := (f.comp (leftIn a)).toAdditive
  have fixed (t : C) : F (shiftL t x) = F x := by
    have hh := powers t.val x
    rw [S_pow, mul_one, ZMod.natCast_zmod_val] at hh
    exact congrArg Multiplicative.toAdd hh
  have hf := congrArg F (sum_shiftsL x)
  rw [map_sum, map_zero] at hf
  simp only [fixed, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hf
  change F x = 0
  omega

private abbrev F₂ := ZMod 2

private def delta {R : Type} [Zero R] [One R] (j : C) : C → R :=
  fun i => if i = j then 1 else 0

private def maskLinear (k : C) : (C → F₂) →ₗ[F₂] (C → F₂) where
  toFun := maskF k
  map_add' x y := by
    funext i
    exact Finset.sum_add_distrib
  map_smul' n x := by
    funext i
    change ∑ r ∈ residues, n • shiftF (k * r) x i = n • ∑ r ∈ residues, shiftF (k * r) x i
    exact Finset.smul_sum.symm

/-- On each coordinate vector the square of the sum of the eight residue shifts
has the same coefficient at zero as the sum itself, in characteristic two. -/
private theorem mask_idem_basis :
    ∀ j : C, maskF 1 (maskF 1 (delta (R := F₂) j)) 0 = maskF 1 (delta j) 0 := by
  decide

private theorem mask_idem_at_zero (x : C → F₂) : maskF 1 (maskF 1 x) 0 = maskF 1 x 0 := by
  have hx : x = ∑ j : C, x j • delta j := by
    funext i
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, delta, mul_ite]
  change maskLinear 1 (maskLinear 1 x) 0 = maskLinear 1 x 0
  rw [hx]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg (fun z : F₂ => x j • z) (mask_idem_basis j)

private theorem mask_idem (x : C → F₂) : maskF 1 (maskF 1 x) = maskF 1 x := by
  funext i
  simpa only [maskF, shiftF, zero_add, add_assoc] using
    mask_idem_at_zero (fun j => x (i + j))

private def reduceV (x : V) : C → F₂ := fun i => (x.1 i : F₂)

private theorem reduce_mask (k : C) (x : V) :
    reduceV (maskV k x) = maskF k (reduceV x) := by
  funext i
  change ((∑ r ∈ residues, shiftF (k * r) x.1 i : ℤ) : F₂) =
    ∑ r ∈ residues, ((shiftF (k * r) x.1 i : ℤ) : F₂)
  exact map_sum (Int.castAddHom F₂) _ _

private theorem reduce_sub (x y : V) : reduceV (x - y) = reduceV x - reduceV y := by
  funext i
  exact Int.cast_sub _ _

private theorem evenV_iff (x : V) : (∃ y : V, x = y + y) ↔ reduceV x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    funext i
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨y.1 i, (two_mul _).symm⟩
  · intro hx
    have hw (i : C) : ∃ w : ℤ, x.1 i = 2 * w :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (congrFun hx i)
    choose w hw using hw
    have hsum : ∑ i, w i = 0 := by
      have h := sum_zero x
      simp only [hw, ← Finset.mul_sum] at h
      omega
    let y : V := ⟨w, LinearMap.mem_ker.mpr hsum⟩
    refine ⟨y, Subtype.ext (funext fun i => ?_)⟩
    exact (hw i).trans (two_mul _)

private def difference (x : L) : L := Jadd x - x

private def test (k : C) (x : L) : L :=
  (∑ r ∈ residues, shiftL (k * r) (difference x)) - difference x

private theorem mask_sumV (k : C) (x : V) :
    ∑ r ∈ residues, shiftV (k * r) x = maskV k x := by
  apply Subtype.ext
  funext i
  change evaluateV i (∑ r ∈ residues, shiftV (k * r) x) = maskF k x.1 i
  rw [map_sum]
  rfl

private theorem test_first (k : C) (x : L) :
    (test k x).1 = maskV k (maskV 1 x.2) - maskV 1 x.2 := by
  change (AddMonoidHom.fst V V) (∑ r ∈ residues, shiftL (k * r) (difference x)) -
    (difference x).1 = _
  rw [map_sum]
  change (∑ r ∈ residues, shiftV (k * r) (difference x).1) - (difference x).1 = _
  have hx : (difference x).1 = maskV 1 x.2 := by
    change (x.1 + maskV 1 x.2) - x.1 = maskV 1 x.2
    abel
  rw [mask_sumV, hx]

private theorem test_second (k : C) (x : L) :
    (test k x).2 = (x.2 - maskV k x.2) + (x.2 - maskV k x.2) := by
  change (AddMonoidHom.snd V V) (∑ r ∈ residues, shiftL (k * r) (difference x)) -
    (difference x).2 = _
  rw [map_sum]
  change (∑ r ∈ residues, shiftV (k * r) (-x.2 - x.2)) - (-x.2 - x.2) = _
  rw [mask_sumV, map_sub, map_neg]
  abel

private theorem test_one (x : L) : ∃ y : L, test 1 x = y + y := by
  obtain ⟨y, hy⟩ := (evenV_iff (test 1 x).1).mpr (by
    rw [test_first, reduce_sub, reduce_mask, reduce_mask, mask_idem, sub_self])
  exact ⟨(y, x.2 - maskV 1 x.2), Prod.ext hy (test_second 1 x)⟩

private def witnessV : V :=
  ⟨delta 0 - delta 1, LinearMap.mem_ker.mpr (by
    change ∑ i : C, ((delta (R := ℤ) 0) i - delta 1 i) = 0
    simp [Finset.sum_sub_distrib, delta])⟩

private theorem test_not_even_at_witness (k : C) (hk : k = 3 ∨ k = 14) :
    ¬ ∃ y : L, test k (0, witnessV) = y + y := by
  rintro ⟨y, hy⟩
  have he : reduceV (test k (0, witnessV)).1 = 0 :=
    (evenV_iff _).mp ⟨y.1, congrArg Prod.fst hy⟩
  rw [test_first, reduce_sub, reduce_mask, reduce_mask] at he
  have hh := congrFun he 0
  rcases hk with rfl | rfl
  · exact (by decide : maskF 3 (maskF 1 (reduceV witnessV)) 0 -
      maskF 1 (reduceV witnessV) 0 ≠ 0) hh
  · exact (by decide : maskF 14 (maskF 1 (reduceV witnessV)) 0 -
      maskF 1 (reduceV witnessV) 0 ≠ 0) hh

private theorem intertwine_pow {N : Type} [Group N] {a b : MulAut N} {u : N → N}
    (h : ∀ x, u (a x) = b (u x)) (n : ℕ) (x : N) : u ((a ^ n) x) = (b ^ n) (u x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', pow_succ', MulAut.mul_apply, MulAut.mul_apply, h, ih]

private theorem intertwine_shifts {u : Multiplicative L ≃* Multiplicative L} {k : C}
    (h : ∀ x, u (S 1 x) = S k (u x)) (t : C) (x : Multiplicative L) :
    u (S t x) = S (k * t) (u x) := by
  have hh := intertwine_pow h t.val x
  rw [S_pow, S_pow, mul_one, ZMod.natCast_zmod_val, mul_comm t k] at hh
  exact hh

private theorem test_intertwines (u : L ≃+ L) (k : C)
    (hS : ∀ t x, u (shiftL t x) = shiftL (k * t) (u x))
    (hJ : ∀ x, u (Jadd x) = Jadd (u x)) (x : L) :
    u (test 1 x) = test k (u x) := by
  have hD (v : L) : u (difference v) = difference (u v) := by
    rw [difference, difference, map_sub, hJ]
  simp only [test, one_mul, map_sub, map_sum, hS, hD]

set_option maxRecDepth 4096 in
private theorem no_intertwine (n : ℕ) (hn : Odd n) (hk : (n : C) = 3 ∨ (n : C) = 14)
    (u : Multiplicative L ≃* Multiplicative L) :
    ¬ ∀ x, u (T x) = (T ^ n) (u x) := by
  intro h
  have h17 : (T ^ n) ^ (17 : ℕ) = J := by
    rw [← pow_mul, mul_comm n 17, pow_mul, T_pow_17]
    obtain ⟨m, rfl⟩ := hn
    exact J_odd m
  have h18 : (T ^ n) ^ (18 : ℕ) = S (n : C) := by
    rw [← pow_mul, mul_comm n 18, pow_mul, T_pow_18, S_pow, mul_one]
  have hS (x : Multiplicative L) : u (S 1 x) = S (n : C) (u x) := calc
    u (S 1 x) = u ((T ^ (18 : ℕ)) x) :=
      congrArg (fun c : MulAut (Multiplicative L) => u (c x)) T_pow_18.symm
    _ = ((T ^ n) ^ (18 : ℕ)) (u x) := intertwine_pow (a := T) (b := T ^ n) (u := fun x => u x) h 18 x
    _ = S (n : C) (u x) := congrArg (fun c : MulAut (Multiplicative L) => c (u x)) h18
  let v : L ≃+ L := u.toAdditive
  have hShift (t : C) (x : L) : v (shiftL t x) = shiftL ((n : C) * t) (v x) := by
    change u (S t x) = S ((n : C) * t) (u x)
    exact intertwine_shifts hS t x
  have hJ (x : L) : v (Jadd x) = Jadd (v x) := by
    change u (J x) = J (u x)
    calc
      u (J x) = u ((T ^ (17 : ℕ)) x) :=
        congrArg (fun c : MulAut (Multiplicative L) => u (c x)) T_pow_17.symm
      _ = ((T ^ n) ^ (17 : ℕ)) (u x) := intertwine_pow (a := T) (b := T ^ n) (u := fun x => u x) h 17 x
      _ = J (u x) := congrArg (fun c : MulAut (Multiplicative L) => c (u x)) h17
  have hh (x : L) : v (test 1 x) = test (n : C) (v x) :=
    test_intertwines v (n : C) hShift hJ x
  let x := v.symm (0, witnessV)
  obtain ⟨y, hy⟩ := test_one x
  have hz := congrArg v hy
  rw [hh, map_add, show v x = (0, witnessV) from v.apply_symm_apply _] at hz
  exact test_not_even_at_witness _ hk ⟨v y, hz⟩

private theorem T_inv_cube : (T ^ (3 : ℕ))⁻¹ = T ^ (31 : ℕ) := by
  have h : T ^ (3 : ℕ) * T ^ (31 : ℕ) = 1 := by rw [← pow_add]; exact T_period
  calc
    (T ^ (3 : ℕ))⁻¹ = (T ^ (3 : ℕ))⁻¹ * (T ^ (3 : ℕ) * T ^ (31 : ℕ)) := by rw [h, mul_one]
    _ = T ^ (31 : ℕ) := inv_mul_cancel_left _ _

set_option maxRecDepth 4096 in
private theorem tori_not_iso : IsEmpty (Torus T ≃* Torus (T ^ (3 : ℕ))) := by
  refine ⟨fun e => ?_⟩
  have ha := kills_of_shift_power T 18 T_pow_18
  have hb := kills_of_shift_power (T ^ (3 : ℕ)) 6 (by rw [← pow_mul]; exact T_pow_18)
  obtain ⟨u, d, hd, h⟩ := leftEquiv_intertwines ha hb e
  rcases hd with rfl | rfl
  · apply no_intertwine 3 ⟨1, rfl⟩ (Or.inl (by decide)) u
    intro x
    have hx := h x
    rw [zpow_one] at hx
    exact hx
  · apply no_intertwine 31 ⟨15, rfl⟩ (Or.inr (by decide)) u
    intro x
    have hc : (T ^ (3 : ℕ)) ^ (-1 : ℤ) = T ^ (31 : ℕ) :=
      (zpow_neg_one _).trans T_inv_cube
    exact (h x).trans (DFunLike.congr_fun hc (u x))

end Lattice

end OMA.Mo120315

open OMA.Mo120315 in
theorem OMA.solution : type_of% @OMA.S_mo_120315.main := by
  refine ⟨Torus T, Torus (T ^ (3 : ℕ)), inferInstance, inferInstance,
    torus_fg _, torus_fg _, torus_torsionFree _, torus_torsionFree _,
    torus_virtuallyAbelian _ T_period, torus_virtuallyAbelian _ T_cube_period,
    tori_not_iso, ⟨torus_stable T T_period⟩⟩
