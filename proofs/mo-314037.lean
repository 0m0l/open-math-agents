import OMAStatements.S_mo_314037

/-!
Let `D = ℤ[1/2]`, let `Q = D ⋊ ℤ` with the generator acting by doubling, and let
`A` be the augmentation ideal of the group algebra `𝔽₂[D]`. The affine action of
`Q` on the monomial basis preserves `A`. Set `G = A ⋊ Q`.

Translation by the unit of the group algebra normalizes `G` in the larger affine
group and induces an outer automorphism. In a finite image of `G`, the image
of `D` has odd order. A sum of monomials representing this image has augmentation
one, and subtracting that sum from the unit yields a conjugator in `A` for the
induced automorphism.

The group `Out(Q)` has order at most two. An automorphism of `G` inducing the
identity on `Q` acts on `A` by a linear map over the group algebra commuting
with Frobenius, which forces it to fix `A` pointwise. Such automorphisms have square
equal to the identity, so `Out(G)` is virtually elementary abelian of exponent two.
-/

open scoped MonoidAlgebra commutatorElement
open SemidirectProduct
open OMA.S_mo_314037

namespace OMA.Mo314037

noncomputable section

private abbrev D := Localization.Away (2 : ℤ)
private abbrev M := Multiplicative D
private abbrev Z := Multiplicative ℤ
private abbrev k := ZMod 2

private def twoUnit : Dˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := D) (2 : ℤ)).unit

@[simp] private theorem twoUnit_val : (twoUnit : D) = 2 := by
  simp [twoUnit]

private def unitAction {S : Type} [CommRing S] (u : Sˣ) :
    Z →* MulAut (Multiplicative S) where
  toFun n := AddEquiv.toMultiplicative (AddAut.mulLeft (u ^ n.toAdd)).toAdd
  map_one' := by ext a; change Multiplicative.ofAdd (_ * _) = a; simp
  map_mul' n m := by
    ext a
    change Multiplicative.ofAdd ((↑(u ^ (n.toAdd + m.toAdd)) : S) * a.toAdd) =
      Multiplicative.ofAdd ((↑(u ^ n.toAdd) : S) * (↑(u ^ m.toAdd) * a.toAdd))
    rw [zpow_add, Units.val_mul, mul_assoc]

@[simp] private theorem unitAction_apply {S : Type} [CommRing S]
    (u : Sˣ) (z : Z) (a : Multiplicative S) :
    (unitAction u z a).toAdd = (↑(u ^ z.toAdd) : S) * a.toAdd := rfl

private abbrev Aff {S : Type} [CommRing S] (u : Sˣ) :=
  Multiplicative S ⋊[unitAction u] Z

private abbrev Q := Aff twoUnit

private def affine {U V : Type} [Group U] [Group V] {ρ : V →* MulAut U} :
    (U ⋊[ρ] V) →* Equiv.Perm U where
  toFun g := (ρ g.right).toEquiv.trans (Equiv.mulLeft g.left)
  map_one' := by ext x; change 1 * ρ 1 x = x; simp
  map_mul' g h := by
    ext x
    change (g.left * ρ g.right h.left) * ρ (g.right * h.right) x =
      g.left * ρ g.right (h.left * ρ h.right x)
    simp [mul_assoc]

@[simp] private theorem affine_apply {U V : Type} [Group U] [Group V]
    {ρ : V →* MulAut U} (g : U ⋊[ρ] V) (x : U) :
    affine g x = g.left * ρ g.right x := rfl

private abbrev R := k[M]

private def basisMonomial : M →* R := MonoidAlgebra.of k M

@[simp] private theorem basisMonomial_single (a : M) :
    basisMonomial a = MonoidAlgebra.single a 1 := rfl

private def aug : R →+* k := (MonoidAlgebra.lift k k M 1).toRingHom

@[simp] private theorem aug_single (d : M) (c : k) :
    aug (MonoidAlgebra.single d c) = c := by
  change MonoidAlgebra.lift k k M 1 (MonoidAlgebra.single d c) = c
  simp [MonoidAlgebra.lift_single]

private abbrev A := RingHom.ker aug

private def coeffAction {U : Type} [Group U] :
    Equiv.Perm U →* MulAut (Multiplicative (k[U])) where
  toFun p := AddEquiv.toMultiplicative (MonoidAlgebra.mapDomainAddEquiv k p)
  map_one' := by
    apply MulEquiv.ext
    intro x
    apply MonoidAlgebra.coeff_injective
    change Finsupp.mapDomain id (Multiplicative.toAdd x).coeff = _
    rw [Finsupp.mapDomain_id]
    rfl
  map_mul' p q := by
    apply MulEquiv.ext
    intro x
    apply MonoidAlgebra.coeff_injective
    change Finsupp.mapDomain (p ∘ q) (Multiplicative.toAdd x).coeff =
      Finsupp.mapDomain p (Finsupp.mapDomain q (Multiplicative.toAdd x).coeff)
    rw [Finsupp.mapDomain_comp]

private def action : Q →* MulAut (Multiplicative R) := coeffAction.comp affine

private def act (q : Q) : R ≃+ R :=
  (AddEquiv.toMultiplicative (G := R) (H := R)).symm (action q)

@[simp] private theorem act_single (q : Q) (d : M) (c : k) :
    act q (MonoidAlgebra.single d c) = MonoidAlgebra.single (affine q d) c := by
  change MonoidAlgebra.mapDomain (affine q) (MonoidAlgebra.single d c) = _
  simp only [MonoidAlgebra.mapDomain_single]

@[simp] private theorem act_one (x : R) : act 1 x = x := by
  change (action 1 (Multiplicative.ofAdd x)).toAdd = x
  rw [map_one]
  rfl

@[simp] private theorem act_mul (q s : Q) (x : R) : act (q * s) x = act q (act s x) := by
  change (action (q * s) (Multiplicative.ofAdd x)).toAdd = _
  rw [map_mul]
  rfl

@[simp] private theorem aug_act (q : Q) (x : R) : aug (act q x) = aug x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single d c => simp

private def idealAction : Q →* MulAut (Multiplicative A) where
  toFun q := AddEquiv.toMultiplicative <|
    { toFun := fun a => ⟨act q a, by
        change aug (act q a) = 0
        rw [aug_act]
        exact a.property⟩
      invFun := fun a => ⟨act q⁻¹ a, by
        change aug (act q⁻¹ a) = 0
        rw [aug_act]
        exact a.property⟩
      left_inv := by
        intro a
        apply Subtype.ext
        change act q⁻¹ (act q a) = ↑a
        rw [← act_mul, inv_mul_cancel, act_one]
      right_inv := by
        intro a
        apply Subtype.ext
        change act q (act q⁻¹ a) = ↑a
        rw [← act_mul, mul_inv_cancel, act_one]
      map_add' := by intros; apply Subtype.ext; exact map_add (act q) _ _ }
  map_one' := by
    apply MulEquiv.ext
    intro a
    apply Subtype.ext
    exact act_one _
  map_mul' q s := by
    apply MulEquiv.ext
    intro a
    apply Subtype.ext
    exact act_mul q s _

private abbrev G := Multiplicative A ⋊[idealAction] Q

private abbrev iA : Multiplicative A →* G := inl
private abbrev iQ : Q →* G := inr

private def x : M →* Q := inl
private def t : Q := inr (Multiplicative.ofAdd (1 : ℤ))

private theorem act_x (d : M) (v : R) : act (x d) v = basisMonomial d * v := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp [mul_add, hv, hw]
  | single b c =>
    simp [x, MonoidAlgebra.single_mul_single]

private theorem act_t (v : R) : act t v = v ^ 2 := by
  have htwo : (2 : R) = 0 := by
    rw [← map_ofNat (algebraMap k R), show (2 : k) = 0 by decide, map_zero]
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, hv, hw, add_sq, htwo, zero_mul, zero_mul, add_zero]
  | single b c =>
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · simp
    · rw [act_single, pow_two, MonoidAlgebra.single_mul_single, mul_one]
      congr 1
      change (affine t b).toAdd = (b * b).toAdd
      simp [t, two_mul]

private def difference (v : R) (q : Q) : A :=
  ⟨v - act q v, by change aug (v - act q v) = 0; simp⟩

private theorem difference_mul (v : R) (q s : Q) :
    (difference v (q * s) : R) = difference v q + act q (difference v s) := by
  change v - act (q * s) v = (v - act q v) + act q (v - act s v)
  simp

private def translate (v : R) : MulAut G where
  toFun g := ⟨Multiplicative.ofAdd (g.left.toAdd + difference v g.right), g.right⟩
  invFun g := ⟨Multiplicative.ofAdd (g.left.toAdd - difference v g.right), g.right⟩
  left_inv := by intro g; ext <;> simp
  right_inv := by intro g; ext <;> simp
  map_mul' g h := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      change (↑g.left.toAdd + act g.right h.left.toAdd) + ↑(difference v (g.right * h.right)) =
          (↑g.left.toAdd + ↑(difference v g.right)) + act g.right (↑h.left.toAdd + ↑(difference v h.right))
      rw [difference_mul, map_add]
      abel
    · rfl

private def phi : MulAut G := translate 1

private theorem translate_conj (a : A) (g : G) :
    translate (a : R) g = MulAut.conj (inl (Multiplicative.ofAdd a) : G) g := by
  apply SemidirectProduct.ext
  · apply Subtype.ext
    simp only [translate, MulAut.conj_apply, mul_left, mul_right, left_inl, right_inl,
      inv_left, inv_one, map_one, MulAut.one_apply, one_mul]
    change (↑g.left.toAdd : R) + (↑a - act g.right a) = (↑a + ↑g.left.toAdd) + act g.right (-↑a)
    rw [map_neg]
    abel
  · simp [translate, MulAut.conj_apply]

private def toRat : D →+* ℚ :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom ℚ) (by norm_num)

private instance : CharZero D := toRat.charZero

private theorem toRat_injective : Function.Injective toRat := by
  apply (injective_iff_map_eq_zero _).2
  intro d hd
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (2 : ℤ) d
  have ha' := congrArg toRat ha
  have hz : toRat (algebraMap ℤ D a) = (a : ℚ) := IsLocalization.Away.lift_eq _ _ _
  rw [map_mul, hd, zero_mul, hz] at ha'
  have : a = 0 := by exact_mod_cast ha'.symm
  rw [this, map_zero] at ha
  exact ((mul_eq_zero.mp ha).resolve_right ((IsLocalization.Away.algebraMap_pow_isUnit (2 : ℤ) n).ne_zero))


private instance : UniqueProds M :=
  UniqueProds.of_injective_mulHom
    (toRat.toAddMonoidHom.toMultiplicative.toMulHom) toRat_injective inferInstance

private theorem scale_injective :
    Function.Injective (fun n : ℤ => (↑(twoUnit ^ n) : D)) := by
  intro i j h
  have he := congrArg (Units.map toRat.toMonoidHom) (Units.ext h)
  have he' := congrArg (fun u : ℚˣ => (u : ℚ)) he
  have htwo : toRat 2 = 2 := map_ofNat toRat 2
  rw [map_zpow, map_zpow] at he'
  simp only [Units.val_zpow_eq_zpow_val, Units.coe_map, twoUnit_val] at he'
  change toRat 2 ^ i = toRat 2 ^ j at he'
  rw [htwo] at he'
  exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) he'

private theorem q_eq_x {q : Q} (h : q.right = 1) : x q.left = q := by
  exact SemidirectProduct.ext rfl h.symm

private theorem t_zpow (n : ℤ) : t ^ n = (inr (Multiplicative.ofAdd n) : Q) := by
  rw [t, ← map_zpow]
  congr 1
  change n • (1 : ℤ) = n
  simp

private theorem q_normal_form (q : Q) : x q.left * t ^ q.right.toAdd = q := by
  rw [t_zpow]
  exact inl_left_mul_inr_right q

private theorem q_conj_x (q : Q) (d : M) :
    MulAut.conj q (x d) = x (unitAction twoUnit q.right d) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext
  · simp [x, mul_comm]
  · simp [x]

private theorem t_conj_x (d : M) : MulAut.conj t (x d) = x (d * d) := by
  rw [q_conj_x]
  congr 1
  change (unitAction twoUnit t.right d).toAdd = (d * d).toAdd
  simp [t, two_mul]

private theorem comm_t_x (d : M) : ⁅t, x d⁆ = x d := by
  change MulAut.conj t (x d) * (x d)⁻¹ = x d
  rw [t_conj_x, map_mul, mul_inv_cancel_right]

private theorem q_center {q : Q} (h : ∀ s : Q, MulAut.conj q s = s) : q = 1 := by
  have hx := h (x (Multiplicative.ofAdd (1 : D)))
  rw [q_conj_x] at hx
  have he := congrArg (fun s : Q => s.left.toAdd) hx
  change (↑(twoUnit ^ q.right.toAdd) : D) * 1 = 1 at he
  rw [mul_one, ← Units.val_one, ← zpow_zero twoUnit] at he
  have hr : q.right = 1 := scale_injective he
  have ht := h t
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at ht
  have hl := congrArg (fun s : Q => s.left.toAdd) ht
  change q.left.toAdd + (unitAction twoUnit q.right (1 : M)).toAdd =
    (0 : D) + (unitAction twoUnit t.right q.left).toAdd at hl
  simp [t, two_mul, hr] at hl
  exact SemidirectProduct.ext hl hr

private theorem q_sq_eq_one {q : Q} (h : q ^ 2 = 1) : q = 1 := by
  have hr : q.right = 1 := by
    change (rightHom : Q →* Z) q = 1
    apply (pow_eq_one_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
    rw [← map_pow, h, map_one]
  rw [← q_eq_x hr, ← map_pow] at h
  have hl : q.left ^ 2 = 1 := inl_injective (by simpa [x] using h)
  rw [← q_eq_x hr, map_eq_one_iff _ (show Function.Injective x from inl_injective)]
  exact (pow_eq_one_iff_left (by decide : (2 : ℕ) ≠ 0)).mp hl

/-- A conjugator for the unit translation would project to the center of `Q`.
It would then have to equal the unit of the group algebra, which has augmentation one. -/
private theorem phi_outer : phi ∉ Inn G := by
  rintro ⟨q, hq⟩
  have hr : q.right = 1 := by
    apply q_center
    intro s
    have hs := congrArg (fun ψ : MulAut G => (ψ (inr s)).right) hq
    simpa [phi, translate, MulAut.conj_apply] using hs
  rw [← inl_left_mul_inr_right q, hr, map_one, mul_one] at hq
  let g : G := inr (x (Multiplicative.ofAdd (1 : D)))
  have heq : translate (q.left.toAdd : A) g = phi g :=
    (translate_conj q.left.toAdd g).trans (DFunLike.congr_fun hq g)
  have hx := congrArg (fun y : G => (y.left.toAdd : R)) heq
  change (0 : R) + (↑q.left.toAdd - act (x (Multiplicative.ofAdd (1 : D))) ↑q.left.toAdd) =
    0 + (1 - act (x (Multiplicative.ofAdd (1 : D))) 1) at hx
  simp only [act_x, mul_one, zero_add] at hx
  have he : (1 - basisMonomial (Multiplicative.ofAdd (1 : D))) * (↑q.left.toAdd - 1) = 0 := by
    linear_combination hx
  have hne : (1 - basisMonomial (Multiplicative.ofAdd (1 : D))) ≠ 0 := by
    intro e
    have := (MonoidAlgebra.of_injective (R := k) (M := M))
      ((map_one basisMonomial).trans (sub_eq_zero.mp e))
    exact zero_ne_one (α := D) this
  have e := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne)
  have := congrArg aug e
  have hzero : aug (↑q.left.toAdd : R) = 0 := q.left.toAdd.property
  rw [hzero, map_one] at this
  exact zero_ne_one this

private abbrev d₁ : M := Multiplicative.ofAdd (1 : D)

private theorem q_generated (H : Subgroup Q) (hx : x d₁ ∈ H) (ht : t ∈ H) : H = ⊤ := by
  apply top_unique
  intro q _
  have hx_mem (d : M) : x d ∈ H := by
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (2 : ℤ) d.toAdd
    have ha' : d.toAdd * (2 : D) ^ n = (a : D) := by simpa using ha
    have hconj : MulAut.conj (t ^ (n : ℤ)) (x d) = (x d₁) ^ a := by
      rw [q_conj_x, ← map_zpow]
      congr 1
      change (unitAction twoUnit (t ^ (n : ℤ)).right d).toAdd = a • (1 : D)
      rw [t_zpow]
      change (↑(twoUnit ^ (n : ℤ)) : D) * d.toAdd = a • (1 : D)
      rw [zpow_natCast, Units.val_pow_eq_pow_val, twoUnit_val, mul_comm, ha', zsmul_one]
    have hv : (t ^ (n : ℤ))⁻¹ * (x d₁) ^ a * t ^ (n : ℤ) ∈ H :=
      H.mul_mem (H.mul_mem (H.inv_mem (H.zpow_mem ht _)) (H.zpow_mem hx a)) (H.zpow_mem ht _)
    rw [← hconj, MulAut.conj_apply] at hv
    simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hv
  rw [← q_normal_form q]
  exact H.mul_mem (hx_mem _) (H.zpow_mem ht _)

private def recenter : R →+ A where
  toFun r := ⟨r - MonoidAlgebra.single 1 (aug r), by
    change aug (r - MonoidAlgebra.single 1 (aug r)) = 0
    simp⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' r s := by
    apply Subtype.ext
    change r + s - MonoidAlgebra.single 1 (aug (r + s)) =
      (r - MonoidAlgebra.single 1 (aug r)) + (s - MonoidAlgebra.single 1 (aug s))
    rw [map_add, ← MonoidAlgebra.singleAddHom_apply, map_add]
    abel

private theorem recenter_of_aug_zero (a : A) : recenter (a : R) = a := by
  apply Subtype.ext
  change (a : R) - MonoidAlgebra.single (1 : M) (aug a) = (a : R)
  rw [show aug a = 0 from a.property, MonoidAlgebra.single_zero, sub_zero]

private theorem diff_x_eq (d : M) :
    difference 1 (x d) = -recenter (basisMonomial d) := by
  apply Subtype.ext
  change 1 - act (x d) 1 = -(basisMonomial d - MonoidAlgebra.single 1 (aug (basisMonomial d)))
  rw [act_x, mul_one, basisMonomial_single, aug_single, neg_sub]
  rfl

set_option maxHeartbeats 1500000 in
private theorem fgG : Group.FG G := by
  classical
  let e : G := iA (Multiplicative.ofAdd (recenter (basisMonomial d₁)))
  let s : Finset G := {e, iQ (x d₁), iQ t}
  let H := Subgroup.closure (s : Set G)
  have h₀ : e ∈ H := Subgroup.subset_closure (by simp [s])
  have hx : iQ (x d₁) ∈ H := Subgroup.subset_closure (by simp [s])
  have ht : iQ t ∈ H := Subgroup.subset_closure (by simp [s])
  have hQ (q : Q) : iQ q ∈ H :=
    (q_generated (H.comap iQ) hx ht).ge (Subgroup.mem_top q)
  have hsplit (q : Q) :
      phi (iQ q) = iA (Multiplicative.ofAdd (difference 1 q)) * iQ q := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      change (0 : R) + (difference 1 q : R) = (difference 1 q : R) + act 1 0
      rw [act_one, zero_add, add_zero]
    · change q = 1 * q
      rw [one_mul]
  have hφ (q : Q) : phi (iQ q) ∈ H := by
    let J := H.comap (phi.toMonoidHom.comp iQ)
    have h₁ : x d₁ ∈ J := by
      change phi (iQ (x d₁)) ∈ H
      rw [hsplit, diff_x_eq]
      have h := H.inv_mem h₀
      dsimp only [e] at h
      rw [← map_inv] at h
      exact H.mul_mem h hx
    have h₂ : t ∈ J := by
      change phi (iQ t) ∈ H
      rw [hsplit]
      have hd : difference 1 t = 0 := by
        apply Subtype.ext
        change 1 - act t 1 = 0
        simp [act_t]
      rw [hd]
      simpa using ht
    exact (q_generated J h₁ h₂).ge (Subgroup.mem_top q)
  let K : AddSubgroup A := H.toAddSubgroup.comap iA.toAdditiveRight
  have hdiff (d : M) : recenter (basisMonomial d) ∈ K := by
    have hm := H.mul_mem (hφ (x d)) (H.inv_mem (hQ (x d)))
    rw [hsplit, mul_inv_cancel_right, diff_x_eq] at hm
    exact K.neg_mem_iff.mp (show -recenter (basisMonomial d) ∈ K from hm)
  have hr (r : R) : recenter r ∈ K := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact K.zero_mem
    | add r u hr hu => rw [map_add]; exact K.add_mem hr hu
    | single d c =>
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl
      · rw [MonoidAlgebra.single_zero, map_zero]; exact K.zero_mem
      · exact hdiff d
  apply Group.fg_def.mpr
  refine ⟨s, top_unique ?_⟩
  intro g _
  change g ∈ H
  have hm : g.left.toAdd ∈ K := by
    rw [← recenter_of_aug_zero g.left.toAdd]
    exact hr _
  rw [← inl_left_mul_inr_right g]
  exact H.mul_mem hm (hQ _)

private theorem square_surjective : Function.Surjective (fun d : M => d ^ 2) := by
  let e := unitAction twoUnit (Multiplicative.ofAdd (1 : ℤ))
  have hh (d : M) : e d = d ^ 2 := by
    rw [pow_two]
    apply Multiplicative.toAdd.injective
    change (e d).toAdd = (d * d).toAdd
    dsimp only [e]
    rw [unitAction_apply]
    change (↑(twoUnit ^ (1 : ℤ)) : D) * d.toAdd = d.toAdd + d.toAdd
    simp [two_mul]
  intro d
  exact ⟨e.symm d, (hh _).symm.trans (e.apply_symm_apply d)⟩

private def monomialDiff (a b : M) : A :=
  ⟨basisMonomial a - basisMonomial b, by change aug (_ - _) = 0; simp⟩

set_option maxHeartbeats 1500000 in
/-- Differences of monomials with the same image in the finite translation subgroup
are killed in the image of the augmentation ideal. Averaging the representatives
then gives an invariant element of augmentation one modulo that image. -/
private theorem finite_image_inner {F : Type} [Group F] [Finite F] (f : G →* F) :
    ∃ c : G, ∀ g : G, f (MulAut.conj c g) = f (phi g) := by
  classical
  let fQ : Q →* F := f.comp inr
  let fM : M →* F := fQ.comp x
  let fA : Multiplicative A →* F := f.comp inl
  let B := fM.range
  let π := fM.rangeRestrict
  have sqinj : Function.Injective (fun b : B => b ^ 2) := by
    apply Finite.injective_iff_surjective.mpr
    intro b
    obtain ⟨d, rfl⟩ := fM.rangeRestrict_surjective b
    obtain ⟨a, ha⟩ := square_surjective d
    exact ⟨π a, (map_pow π a 2).symm.trans (congrArg π ha)⟩
  have hodd : Odd (Nat.card B) := by
    by_contra h
    rw [Nat.not_odd_iff_even, even_iff_two_dvd] at h
    obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' 2 h
    have hpow : b ^ 2 = 1 := by rw [← hb, pow_orderOf_eq_one]
    have hb' : b = 1 := sqinj (hpow.trans (one_pow _).symm)
    simp [hb'] at hb
  have hdiff (a b : M) (h : π a = π b) :
      fA (Multiplicative.ofAdd (monomialDiff a b)) = 1 := by
    obtain ⟨d, hd⟩ := square_surjective (a * b⁻¹)
    change d ^ 2 = a * b⁻¹ at hd
    have hπd : π d = 1 := by
      apply sqinj
      change π d ^ 2 = (1 : B) ^ 2
      rw [← map_pow π, hd, map_mul, map_inv, h, mul_inv_cancel, one_pow]
    have hfd : fM d = 1 := congrArg Subtype.val hπd
    let r : A := ⟨basisMonomial b * (basisMonomial d - 1), by
      change aug (_ * (_ - 1)) = 0
      simp⟩
    have eq1 : monomialDiff a b =
        (idealAction (x d) (Multiplicative.ofAdd r)).toAdd - r := by
      apply Subtype.ext
      change basisMonomial a - basisMonomial b =
        act (x d) (basisMonomial b * (basisMonomial d - 1)) -
          basisMonomial b * (basisMonomial d - 1)
      rw [act_x]
      have hsq : (basisMonomial d - 1) ^ 2 = basisMonomial (d ^ 2) - 1 := by
        rw [← act_t, map_sub, act_t (1 : R), one_pow, basisMonomial_single, act_single]
        congr 2
        change (affine t d).toAdd = (d ^ 2).toAdd
        simp [t, pow_two, two_mul]
      calc
        _ = basisMonomial b * (basisMonomial (d ^ 2) - 1) := by
          rw [hd, mul_sub, ← map_mul, ← mul_assoc, mul_comm b a, mul_assoc, mul_inv_cancel,
            mul_one, mul_one]
        _ = _ := by rw [← hsq]; ring
    rw [eq1]
    have hsub :
        Multiplicative.ofAdd ((idealAction (x d) (Multiplicative.ofAdd r)).toAdd - r) =
          idealAction (x d) (Multiplicative.ofAdd r) * (Multiplicative.ofAdd r)⁻¹ := by
      apply Multiplicative.toAdd.injective
      apply Subtype.ext
      change (_ : R) - (r : R) = _ + -(r : R)
      exact sub_eq_add_neg _ _
    let y : Multiplicative A := Multiplicative.ofAdd r
    have hfx : f (iQ (x d)) = 1 := hfd
    have hconj : iA (idealAction (x d) y) = iQ (x d) * iA y * (iQ (x d))⁻¹ := by
      calc
        _ = iQ (x d) * iA y * iQ ((x d)⁻¹) := inl_aut _ _
        _ = _ := by rw [map_inv iQ]
    have he : fA (idealAction (x d) y) = fA y := by
      calc
        _ = f (iQ (x d) * iA y * (iQ (x d))⁻¹) := congrArg f hconj
        _ = f (iQ (x d)) * f (iA y) * (f (iQ (x d)))⁻¹ := by simp only [map_mul, map_inv]
        _ = 1 * f (iA y) * (1 : F)⁻¹ :=
          congrArg (fun u : F => u * f (iA y) * u⁻¹) hfx
        _ = fA y := by rw [one_mul, inv_one, mul_one]; rfl
    rw [hsub]
    change fA (idealAction (x d) y * y⁻¹) = 1
    rw [map_mul, map_inv fA y, he, mul_inv_cancel]
  let : Fintype B := Fintype.ofFinite B
  let rep : B → M := fun b => (fM.rangeRestrict_surjective b).choose
  have hrep (b : B) : π (rep b) = b := (fM.rangeRestrict_surjective b).choose_spec
  let v : R := ∑ b : B, basisMonomial (rep b)
  have hv : aug v = 1 := by
    have ho : Odd (Fintype.card B) := by simpa [Nat.card_eq_fintype_card] using hodd
    obtain ⟨n, hn⟩ := ho
    change aug (∑ b : B, basisMonomial (rep b)) = 1
    rw [map_sum]
    simp only [basisMonomial_single, aug_single, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, hn, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    rw [show (2 : k) = 0 by decide, zero_mul, zero_add]
  have hvq (q : Q) : fA (Multiplicative.ofAdd (difference v q)) = 1 := by
    let p : B → B := fun b => π (affine q (rep b))
    have hπ (d : M) : fM (affine q d) =
        fM q.left * (fQ q * fM d * (fQ q)⁻¹) := by
      rw [affine_apply, map_mul]
      have h := congrArg fQ (q_conj_x q d)
      simpa [MulAut.conj_apply, fM] using congrArg (fM q.left * ·) h.symm
    have hinj : Function.Injective p := by
      intro b c h
      have hh := congrArg (fun z : B => (z : F)) h
      change fM (affine q (rep b)) = fM (affine q (rep c)) at hh
      rw [hπ, hπ, mul_left_cancel_iff, mul_right_cancel_iff, mul_left_cancel_iff] at hh
      have hh' : π (rep b) = π (rep c) := Subtype.ext hh
      simpa [hrep] using hh'
    let e := Equiv.ofBijective p ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hd : difference v q = ∑ b : B, monomialDiff (rep (e b)) (affine q (rep b)) := by
      apply Subtype.ext
      change v - act q v = _
      simp only [v, map_sum, Submodule.coe_sum, monomialDiff, basisMonomial_single, act_single]
      rw [Finset.sum_sub_distrib]
      exact congrArg (· - _) (e.sum_comp (fun b => MonoidAlgebra.single (rep b) (1 : k))).symm
    let J : AddSubgroup A := fA.toAdditiveRight.ker
    have hj : (∑ b : B, monomialDiff (rep (e b)) (affine q (rep b)) : A) ∈ J := by
      apply J.sum_mem
      intro b _
      exact hdiff _ _ (hrep (e b))
    rw [← hd] at hj
    exact hj
  let a : A := ⟨1 - v, by change aug (1 - v) = 0; simp [hv]⟩
  refine ⟨inl (Multiplicative.ofAdd a), fun g => ?_⟩
  rw [← translate_conj]
  have hg : phi g = inl (Multiplicative.ofAdd (difference v g.right)) * translate (a : R) g := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      simp only [phi, translate, mul_left, left_inl, right_inl, map_one, MulAut.one_apply]
      change (g.left.toAdd : R) + (1 - act g.right 1) =
        (v - act g.right v) + ((g.left.toAdd : R) + ((1 - v) - act g.right (1 - v)))
      rw [map_sub]
      abel
    · simp [phi, translate]
  rw [hg, map_mul]
  exact ((one_mul _).symm.trans (congrArg (· * f (translate (a : R) g)) (hvq g.right).symm))

private def reduceD (m : ℕ) (h : IsUnit (2 : ZMod m)) : D →+* ZMod m :=
  IsLocalization.Away.lift (2 : ℤ) (g := Int.castRingHom _) (by simpa using h)

private theorem reduceD_int (m : ℕ) (h : IsUnit (2 : ZMod m)) (a : ℤ) :
    reduceD m h (a : D) = (a : ZMod m) :=
  map_intCast (reduceD m h) a

set_option maxHeartbeats 1500000 in
private theorem finite_exponents (s : Finset M) :
    ∃ (m : ℕ) (_ : m ≠ 0) (h : IsUnit (2 : ZMod m)),
      Set.InjOn (fun d : M => reduceD m h d.toAdd) (s : Set M) := by
  classical
  have hd (d : D) : ∃ n : ℕ, ∃ a : ℤ, d * (2 : D) ^ n = (a : D) := by
    simpa using IsLocalization.Away.surj (2 : ℤ) d
  choose n a ha using hd
  let bound := ∑ x ∈ s, ∑ y ∈ s, (a (x.toAdd - y.toAdd)).natAbs
  let m := 2 * bound + 1
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hunit : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr <|
    Nat.prime_two.coprime_iff_not_dvd.mpr (by dsimp [m]; omega)
  refine ⟨m, hm, hunit, fun x hx y hy he => ?_⟩
  let d := x.toAdd - y.toAdd
  change reduceD m hunit x.toAdd = reduceD m hunit y.toAdd at he
  have h₀ : reduceD m hunit d = 0 := by rw [map_sub, he, sub_self]
  have h₁ := congrArg (reduceD m hunit) (ha d)
  rw [map_mul, h₀, zero_mul, reduceD_int] at h₁
  have hle : (a d).natAbs ≤ bound := calc
    _ ≤ ∑ j ∈ s, (a (x.toAdd - j.toAdd)).natAbs :=
      Finset.single_le_sum (fun j _ => Nat.zero_le _) hy
    _ ≤ bound := by
      dsimp only [bound]
      exact Finset.single_le_sum (f := fun i => ∑ j ∈ s, (a (i.toAdd - j.toAdd)).natAbs)
        (fun j _ => Nat.zero_le _) hx
  have hz : a d = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₁.symm) (by simp; dsimp [m]; omega)
  have heq : d = 0 := by
    have H := ha d
    rw [hz, Int.cast_zero] at H
    exact (mul_eq_zero.mp H).resolve_right (pow_ne_zero _ (by norm_num))
  exact Multiplicative.toAdd.injective (sub_eq_zero.mp heq)

private abbrev redM {S : Type} [CommRing S] (f : D →+* S) :=
  f.toAddMonoidHom.toMultiplicative

private def redQ {S : Type} [CommRing S] (f : D →+* S) :
    Q →* Aff (Units.map f.toMonoidHom twoUnit) :=
  SemidirectProduct.map (redM f) (MonoidHom.id _) (by
    intro z
    apply MonoidHom.ext
    intro d
    change f ((↑(twoUnit ^ z.toAdd) : D) * d.toAdd) =
      (↑((Units.map f.toMonoidHom twoUnit) ^ z.toAdd) : S) * f d.toAdd
    rw [map_mul, ← map_zpow]
    rfl)

private theorem red_affine {S : Type} [CommRing S] (f : D →+* S) (q : Q) (d : M) :
    redM f (affine q d) = affine (redQ f q) (redM f d) := by
  change f (q.left.toAdd + (↑(twoUnit ^ q.right.toAdd) : D) * d.toAdd) =
    f q.left.toAdd + (↑((Units.map f.toMonoidHom twoUnit) ^ q.right.toAdd) : S) * f d.toAdd
  rw [map_add, map_mul, ← map_zpow]
  rfl

private abbrev redR {S : Type} [CommRing S] (f : D →+* S) : R →+* k[Multiplicative S] :=
  MonoidAlgebra.mapDomainRingHom k (M := M) (N := Multiplicative S) (redM f)

private def redG {S : Type} [CommRing S] (f : D →+* S) :
    G →* (Multiplicative (k[Multiplicative S]) ⋊[coeffAction.comp affine]
      Aff (Units.map f.toMonoidHom twoUnit)) :=
  SemidirectProduct.map
    (((redR f).toAddMonoidHom.comp A.subtype.toAddMonoidHom).toMultiplicative) (redQ f) (by
      intro q
      apply MonoidHom.ext
      intro a
      apply MonoidAlgebra.coeff_injective
      change Finsupp.mapDomain (redM f) (Finsupp.mapDomain (affine q) (a.toAdd : R).coeff) =
        Finsupp.mapDomain (affine (redQ f q)) (Finsupp.mapDomain (redM f) (a.toAdd : R).coeff)
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      congr 1
      funext d
      exact red_affine f q d)

private def redPerm {S : Type} [CommRing S] (f : D →+* S) :
    G →* Equiv.Perm (Multiplicative (k[Multiplicative S])) :=
  affine.comp (redG f)

private theorem finite_kernel_witness {H F : Type} [Group H] [Group F] [Finite F]
    (f : H →* F) (g : H) (h : f g ≠ 1) :
    ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ g ∉ N :=
  ⟨f.ker, inferInstance, inferInstance, h⟩

set_option maxHeartbeats 1500000 in
/-- Reductions modulo odd integers separate finite sets of dyadic exponents,
and hence separate elements of the augmentation ideal and the translation subgroup. -/
private theorem residuallyFiniteG : IsResiduallyFinite G := by
  classical
  intro g hg
  by_cases hz : g.right.right.toAdd = 0
  · have hred (m : ℕ) [NeZero m] : Finite (Multiplicative (k[Multiplicative (ZMod m)])) :=
      Finite.of_injective
        (fun a : Multiplicative (k[Multiplicative (ZMod m)]) => (a.toAdd.coeff : Multiplicative (ZMod m) → k))
        (fun _ _ h => Multiplicative.toAdd.injective (MonoidAlgebra.coeff_injective (DFunLike.coe_injective h)))
    by_cases ha : (g.left.toAdd : R) = 0
    · have hd : g.right.left ≠ 1 := by
        intro hd
        exact hg (SemidirectProduct.ext (Subtype.ext ha) (SemidirectProduct.ext hd hz))
      obtain ⟨m, hm, hunit, hinj⟩ := finite_exponents {g.right.left, 1}
      let : NeZero m := ⟨hm⟩
      let : Finite (Multiplicative (k[Multiplicative (ZMod m)])) := hred m
      let f := reduceD m hunit
      apply finite_kernel_witness (redPerm f) g
      intro H
      have hh := congrArg (fun p : Equiv.Perm (Multiplicative (k[Multiplicative (ZMod m)])) =>
        (p (Multiplicative.ofAdd 1)).toAdd) H
      change redR f (g.left.toAdd : R) + MonoidAlgebra.mapDomain (affine (redQ f g.right))
        (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1 at hh
      rw [ha, map_zero, zero_add, MonoidAlgebra.mapDomain_single, affine_apply, map_one, mul_one] at hh
      have h := (MonoidAlgebra.of_injective (R := k) (M := Multiplicative (ZMod m))) hh
      change f g.right.left.toAdd = 0 at h
      exact hd (hinj (by simp) (by simp) (h.trans (map_zero f).symm))
    · let r : R := g.left.toAdd
      obtain ⟨m, hm, hunit, hinj⟩ := finite_exponents r.coeff.support
      let : NeZero m := ⟨hm⟩
      let : Finite (Multiplicative (k[Multiplicative (ZMod m)])) := hred m
      let f := reduceD m hunit
      apply finite_kernel_witness (redPerm f) g
      intro H
      have hh := congrArg (fun p : Equiv.Perm (Multiplicative (k[Multiplicative (ZMod m)])) =>
        p 1) H
      change (redG f g).left * (coeffAction.comp affine) (redQ f g.right) 1 = 1 at hh
      rw [map_one, mul_one] at hh
      have hr := congrArg (fun v : Multiplicative (k[Multiplicative (ZMod m)]) => v.toAdd.coeff) hh
      change Finsupp.mapDomain (redM f) r.coeff = 0 at hr
      have hf : Set.InjOn (redM f) (↑r.coeff.support : Set M) :=
        fun _ hx _ hy he => hinj hx hy (congrArg Multiplicative.toAdd he)
      have hc : r.coeff = 0 := Finsupp.mapDomain_injOn (↑r.coeff.support)
        hf (Set.Subset.refl _) (by simp) (hr.trans Finsupp.mapDomain_zero.symm)
      exact ha (MonoidAlgebra.coeff_injective hc)
  · let z := g.right.right.toAdd
    let m := z.natAbs + 1
    let : NeZero m := ⟨Nat.succ_ne_zero _⟩
    let f : G →* Multiplicative (ZMod m) :=
      (Int.castAddHom (ZMod m)).toMultiplicative.comp ((rightHom : Q →* Z).comp rightHom)
    apply finite_kernel_witness f g
    intro h
    change (z : ZMod m) = 0 at h
    suffices z = 0 from hz this
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    rw [Int.natAbs_natCast]
    exact Nat.lt_succ_self _

private instance innNormal (H : Type) [Group H] : (Inn H).Normal := by
  constructor
  intro a ha b
  obtain ⟨h, rfl⟩ := ha
  refine ⟨b h, ?_⟩
  apply MulEquiv.ext
  intro x
  simp [MulAut.conj_apply, MulAut.mul_apply]

private def qBaseAutHom (e : MulAut Q) : M →* M where
  toFun d := (e (x d)).left
  map_one' := by simp
  map_mul' a b := by
    have hr : (e (x a)).right = 1 := by
      change ((rightHom : Q →* Z) (e (x a))) = 1
      rw [← comm_t_x, map_commutatorElement, map_commutatorElement]
      exact (mul_comm _ _ |> commutatorElement_eq_one_iff_mul_comm.mpr)
    simp [hr]

private theorem qAut_x (e : MulAut Q) (d : M) : e (x d) = x (qBaseAutHom e d) := by
  symm
  apply q_eq_x
  change ((rightHom : Q →* Z) (e (x d))) = 1
  rw [← comm_t_x, map_commutatorElement, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)

private theorem addHom_scalar (f : D →+ D) (d : D) : f d = f 1 * d := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (2 : ℤ) d
  have ha' : d * (2 : D) ^ n = (a : D) := by simpa using ha
  have h := congrArg f ha'
  have hm : f (d * (2 : D) ^ n) = f d * (2 : D) ^ n := by
    simpa [nsmul_eq_mul, Nat.cast_pow, mul_comm] using map_nsmul f (2 ^ n : ℕ) d
  have hc : f (a : D) = (a : D) * f 1 := by
    simpa [zsmul_eq_mul] using map_zsmul f a (1 : D)
  rw [hm, hc, ← ha'] at h
  apply mul_right_cancel₀ (pow_ne_zero n (by norm_num : (2 : D) ≠ 0))
  rw [h]
  ring

private def qAutCoeff (e : MulAut Q) : D :=
  (qBaseAutHom e d₁).toAdd

private theorem qAut_x_formula (e : MulAut Q) (d : M) :
    e (x d) = x (Multiplicative.ofAdd (qAutCoeff e * d.toAdd)) := by
  rw [qAut_x]
  exact congrArg (fun a : D => x (Multiplicative.ofAdd a))
    (addHom_scalar (MonoidHom.toAdditive (qBaseAutHom e)) d.toAdd)

private theorem qAutCoeff_unit (e : MulAut Q) : IsUnit (qAutCoeff e) := by
  have h := e.apply_symm_apply (x d₁)
  rw [qAut_x_formula e.symm d₁, qAut_x_formula e] at h
  have he := inl_injective (by simpa only [x] using h)
  change qAutCoeff e * (qAutCoeff e.symm * 1) = 1 at he
  rw [mul_one] at he
  exact isUnit_iff_exists_inv.mpr ⟨_, he⟩

private theorem unit_sign_pow (u : D) (hu : IsUnit u) :
    ∃ j : ℤ, u = (↑(twoUnit ^ j) : D) ∨ u = -(↑(twoUnit ^ j) : D) := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (2 : ℤ) u
  have hau : IsUnit (algebraMap ℤ D a) :=
    ha ▸ hu.mul (IsLocalization.Away.algebraMap_pow_isUnit (2 : ℤ) n)
  obtain ⟨m, hm⟩ := (IsLocalization.Away.algebraMap_isUnit_iff
    (S := D) (x := (2 : ℤ))).mp hau
  have habs : a.natAbs ∣ 2 ^ m := by
    simpa [Int.natAbs_pow] using (Int.natAbs_dvd_natAbs.mpr hm)
  obtain ⟨j, _, hj⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp habs
  have hsign : a = (2 : ℤ) ^ j ∨ a = -((2 : ℤ) ^ j) := by
    simpa [hj] using Int.natAbs_eq a
  refine ⟨(j : ℤ) - (n : ℤ), ?_⟩
  have hscale : (↑(twoUnit ^ ((j : ℤ) - (n : ℤ))) : D) * (2 : D) ^ n = (2 : D) ^ j := by
    have h := congrArg (fun v : Dˣ => (v : D))
      (show twoUnit ^ ((j : ℤ) - (n : ℤ)) * twoUnit ^ (n : ℤ) = twoUnit ^ (j : ℤ) by
        rw [← zpow_add, sub_add_cancel])
    simpa only [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, twoUnit_val] using h
  have ha' : u * (2 : D) ^ n = (a : D) := by simpa using ha
  rcases hsign with hs | hs
  · left
    apply mul_right_cancel₀ (pow_ne_zero n (by norm_num : (2 : D) ≠ 0))
    rw [ha', hscale, hs, Int.cast_pow, Int.cast_ofNat]
  · right
    apply mul_right_cancel₀ (pow_ne_zero n (by norm_num : (2 : D) ≠ 0))
    have hn : -(↑(twoUnit ^ ((j : ℤ) - (n : ℤ))) : D) * (2 : D) ^ n = -((2 : D) ^ j) :=
      (neg_mul _ _).trans (congrArg Neg.neg hscale)
    rw [ha', hn, hs, Int.cast_neg, Int.cast_pow, Int.cast_ofNat]

private theorem qAut_t_right (e : MulAut Q) : (e t).right = t.right := by
  have hm : MulAut.conj (e t) (e (x d₁)) = e (MulAut.conj t (x d₁)) := by
    simp only [MulAut.conj_apply, map_mul, map_inv]
  rw [t_conj_x, qAut_x_formula e d₁, q_conj_x, qAut_x_formula e (d₁ * d₁)] at hm
  have hh := congrArg (fun q : Q => q.left.toAdd) hm
  change (↑(twoUnit ^ (e t).right.toAdd) : D) * (qAutCoeff e * 1) = qAutCoeff e * (1 + 1) at hh
  rw [mul_one, mul_comm (qAutCoeff e), show (1 : D) + 1 = 2 by norm_num, ← twoUnit_val] at hh
  have hh' := mul_right_cancel₀ (qAutCoeff_unit e).ne_zero hh
  have h₁ : (↑(twoUnit ^ (1 : ℤ)) : D) = (twoUnit : D) :=
    congrArg (fun u : Dˣ => (u : D)) (zpow_one twoUnit)
  exact scale_injective (hh'.trans h₁.symm)

private def reflectQ : MulAut Q :=
  SemidirectProduct.congr (AddEquiv.toMultiplicative (AddEquiv.neg D)) (MulEquiv.refl _) (by
    intro z
    apply MulEquiv.ext
    intro d
    apply Multiplicative.toAdd.injective
    change -((↑(twoUnit ^ z.toAdd) : D) * d.toAdd) = (↑(twoUnit ^ z.toAdd) : D) * (-d.toAdd)
    exact (mul_neg (↑(twoUnit ^ z.toAdd) : D) d.toAdd).symm)

private theorem qAut_representatives (e : MulAut Q) :
    ∃ q : Q, e = MulAut.conj q ∨ e = MulAut.conj q * reflectQ := by
  obtain ⟨j, hj⟩ := unit_sign_pow _ (qAutCoeff_unit e)
  let q : Q := ⟨(e t).left⁻¹, Multiplicative.ofAdd j⟩
  have ht : MulAut.conj q t = e t := by
    rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change -(e t).left.toAdd + (↑(twoUnit ^ j) : D) * 0 =
        (e t).left.toAdd + (↑(twoUnit ^ (e t).right.toAdd) : D) * (-(e t).left.toAdd)
      rw [qAut_t_right]
      change -(e t).left.toAdd + (↑(twoUnit ^ j) : D) * 0 =
        (e t).left.toAdd + (↑(twoUnit ^ (1 : ℤ)) : D) * (-(e t).left.toAdd)
      simp only [zpow_one, twoUnit_val]
      ring
    · simp [qAut_t_right, mul_comm]
  have equal_of_eq_gen (f : MulAut Q) (h₁ : e (x d₁) = f (x d₁)) (h₂ : e t = f t) :
      e = f := by
    apply MulEquiv.ext
    intro s
    let H := e.toMonoidHom.eqLocus f.toMonoidHom
    exact (q_generated H h₁ h₂).ge (Subgroup.mem_top s)
  refine ⟨q, hj.elim (fun h => Or.inl ?_) (fun h => Or.inr ?_)⟩
  · apply equal_of_eq_gen _ ?_ ht.symm
    rw [qAut_x_formula, h, q_conj_x]
    rfl
  · apply equal_of_eq_gen (MulAut.conj q * reflectQ)
    · rw [qAut_x_formula, h, MulAut.mul_apply]
      change x (Multiplicative.ofAdd (-(↑(twoUnit ^ j) : D) * 1)) =
        MulAut.conj q (x (Multiplicative.ofAdd (-(1 : D))))
      rw [q_conj_x]
      congr 1
      apply Multiplicative.toAdd.injective
      rw [unitAction_apply]
      change -(↑(twoUnit ^ j) : D) * 1 = (↑(twoUnit ^ j) : D) * (-(1 : D))
      ring
    · rw [MulAut.mul_apply]
      have hreflect : reflectQ t = t := by
        apply SemidirectProduct.ext
        · change -(0 : D) = 0
          exact neg_zero
        · rfl
      rw [hreflect, ht]

private theorem finiteOutQ : Finite (MulAut Q ⧸ Inn Q) := by
  let p := QuotientGroup.mk' (Inn Q)
  refine Finite.of_surjective (fun b : Bool => if b then p reflectQ else 1) ?_
  intro c
  obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective (Inn Q) c
  obtain ⟨q, rfl | rfl⟩ := qAut_representatives e
  · have hq : MulAut.conj q ∈ Inn Q := ⟨q, rfl⟩
    exact ⟨false, ((QuotientGroup.eq_one_iff _).mpr hq).symm⟩
  · refine ⟨true, ?_⟩
    change p reflectQ = p (MulAut.conj q * reflectQ)
    rw [map_mul, show p (MulAut.conj q) = 1 from (QuotientGroup.eq_one_iff _).mpr ⟨q, rfl⟩, one_mul]

private theorem a_sq (a : Multiplicative A) : a ^ 2 = 1 := by
  rw [pow_two]
  apply Subtype.ext
  change (a.toAdd : R) + (a.toAdd : R) = 0
  have h : (2 : R) = 0 := by
    rw [← map_ofNat (algebraMap k R), show (2 : k) = 0 by decide, map_zero]
  rw [← two_mul, h, zero_mul]

private theorem auto_inl_right (e : MulAut G) (a : Multiplicative A) :
    (e (inl a)).right = 1 := by
  apply q_sq_eq_one
  change ((rightHom : G →* Q) (e (inl a))) ^ 2 = 1
  rw [← map_pow, ← map_pow, ← map_pow, a_sq, map_one, map_one, map_one]

private theorem auto_right (e : MulAut G) (g : G) : (e g).right = (e (inr g.right)).right := by
  conv_lhs => rw [← inl_left_mul_inr_right g]
  rw [map_mul, mul_right, auto_inl_right, one_mul]

private def inducedEquiv (e : MulAut G) : MulAut Q where
  toFun q := (e (inr q)).right
  invFun q := (e.symm (inr q)).right
  left_inv q := by
    change (e.symm (iQ (e (iQ q)).right)).right = q
    rw [← auto_right e.symm (e (iQ q)), e.symm_apply_apply, right_inr]
  right_inv q := by
    change (e (iQ (e.symm (iQ q)).right)).right = q
    rw [← auto_right e (e.symm (iQ q)), e.apply_symm_apply, right_inr]
  map_mul' q s := by rw [map_mul, map_mul, mul_right]

private def inducedQ : MulAut G →* MulAut Q where
  toFun := inducedEquiv
  map_one' := by
    apply MulEquiv.ext
    intro q
    rfl
  map_mul' e f := by
    apply MulEquiv.ext
    intro q
    exact auto_right e (f (inr q))

private theorem inducedQ_apply (e : MulAut G) (g : G) :
    inducedQ e g.right = (e g).right :=
  (auto_right e g).symm

private theorem induced_conj (g : G) : inducedQ (MulAut.conj g) = MulAut.conj g.right := by
  apply MulEquiv.ext
  intro q
  change ((MulAut.conj g) (inr q)).right = _
  simp [MulAut.conj_apply]

private def restrictA (e : MulAut G) : A →+ A where
  toFun a := (e (inl (Multiplicative.ofAdd a))).left.toAdd
  map_zero' := by simp
  map_add' a b := by
    change (e (iA (Multiplicative.ofAdd a * Multiplicative.ofAdd b))).left.toAdd = _
    rw [map_mul, map_mul, mul_left, auto_inl_right, map_one, MulAut.one_apply]
    rfl

private theorem auto_inl (e : MulAut G) (a : A) :
    e (inl (Multiplicative.ofAdd a)) = inl (Multiplicative.ofAdd (restrictA e a)) :=
  SemidirectProduct.ext rfl (auto_inl_right e _)

private theorem restrictA_injective (e : MulAut G) : Function.Injective (restrictA e) := by
  intro a b h
  have h' : e (inl (Multiplicative.ofAdd a)) = e (inl (Multiplicative.ofAdd b)) := by
    rw [auto_inl, auto_inl, h]
  exact Multiplicative.ofAdd.injective (inl_injective (e.injective h'))

private theorem g_conj_inl (g : G) (a : Multiplicative A) :
    MulAut.conj g (inl a) = inl (idealAction g.right a) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext
  · simp only [mul_left, left_inl, right_inl, map_one, MulAut.one_apply]
    exact mul_comm _ _
  · simp

private theorem restrictA_act (e : MulAut G) (he : inducedQ e = 1) (q : Q) (a : A) :
    (restrictA e (idealAction q (Multiplicative.ofAdd a)).toAdd : R) =
      act q (restrictA e a) := by
  have hq : (e (inr q)).right = q := DFunLike.congr_fun he q
  have h : iA (idealAction q (Multiplicative.ofAdd a)) =
      MulAut.conj (iQ q) (iA (Multiplicative.ofAdd a)) := inl_aut _ _
  have hh : e (iA (idealAction q (Multiplicative.ofAdd a))) =
      MulAut.conj (e (iQ q)) (e (iA (Multiplicative.ofAdd a))) := by
    rw [h]
    simp only [MulAut.conj_apply, map_mul, map_inv]
  rw [auto_inl e a, g_conj_inl, hq] at hh
  exact congrArg (fun g : G => (g.left.toAdd : R)) hh

private theorem restrictA_smul (e : MulAut G) (he : inducedQ e = 1) (r : R) (a : A) :
    restrictA e (r • a) = r • restrictA e a := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => rw [zero_smul R a, zero_smul R (restrictA e a), map_zero]
  | add r s hr hs => simp [add_smul, hr, hs]
  | single d c =>
    have hc : c = 0 ∨ c = 1 := by revert c; decide
    rcases hc with rfl | rfl
    · rw [MonoidAlgebra.single_zero, zero_smul R a, zero_smul R (restrictA e a), map_zero]
    · have h : (idealAction (x d) (Multiplicative.ofAdd a)).toAdd = basisMonomial d • a := by
        apply Subtype.ext
        exact act_x d a
      apply Subtype.ext
      have hh := restrictA_act e he (x d) a
      rw [h, act_x] at hh
      exact hh

private theorem restrictA_fixed (e : MulAut G) (he : inducedQ e = 1) (a : A) :
    restrictA e a = a := by
  apply Subtype.ext
  by_cases ha : a = 0
  · rw [ha, map_zero]
  have hsq : (idealAction t (Multiplicative.ofAdd a)).toAdd = (a : R) • a := by
    apply Subtype.ext
    exact (act_t (a : R)).trans (pow_two _)
  have h := restrictA_act e he t a
  rw [hsq, restrictA_smul e he, act_t, pow_two] at h
  have hne : (restrictA e a : R) ≠ 0 := by
    intro hz
    apply ha
    apply restrictA_injective e
    rw [map_zero]
    exact Subtype.ext hz
  exact (mul_right_cancel₀ hne h).symm

private theorem aut_sq (e : MulAut G) (he : inducedQ e = 1) : e ^ 2 = 1 := by
  apply MulEquiv.ext
  intro g
  let d := e g * g⁻¹
  have hd : d * g = e g := by simp [d, mul_assoc]
  have hr : d.right = 1 := by
    change (e g).right * g.right⁻¹ = 1
    rw [← inducedQ_apply, he, MulAut.one_apply, mul_inv_cancel]
  have heq : inl d.left = d := SemidirectProduct.ext rfl hr.symm
  have hd2 : d ^ 2 = 1 := by rw [← heq, ← map_pow, a_sq, map_one]
  have hfix : e d = d := by
    rw [← heq]
    exact (auto_inl e d.left.toAdd).trans (congrArg (fun a : A => inl (Multiplicative.ofAdd a))
      (restrictA_fixed e he d.left.toAdd))
  change e (e g) = g
  conv_lhs => rw [← hd, map_mul, hfix, ← hd, ← mul_assoc, ← pow_two, hd2, one_mul]

private def outGToOutQ : (MulAut G ⧸ Inn G) →* (MulAut Q ⧸ Inn Q) :=
  QuotientGroup.lift (Inn G) ((QuotientGroup.mk' (Inn Q)).comp inducedQ) (by
    rintro e ⟨g, rfl⟩
    change QuotientGroup.mk' (Inn Q) (inducedQ (MulAut.conj g)) = 1
    rw [induced_conj]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨g.right, rfl⟩)

private theorem outKernel_sq (a : outGToOutQ.ker) : a ^ 2 = 1 := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective (Inn G) a
  have hp : QuotientGroup.mk' (Inn Q) (inducedQ e) = 1 := ha
  obtain ⟨q, hq⟩ := (QuotientGroup.eq_one_iff _).mp hp
  let e' := (MulAut.conj (inr q : G))⁻¹ * e
  have he' : inducedQ e' = 1 := by
    simp only [e', map_mul, map_inv, induced_conj, right_inr, hq, inv_mul_cancel]
  have hsame : QuotientGroup.mk' (Inn G) e' = QuotientGroup.mk' (Inn G) e := by
    have hc : QuotientGroup.mk' (Inn G) (MulAut.conj (inr q : G)) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
    change QuotientGroup.mk' (Inn G) ((MulAut.conj (inr q : G))⁻¹ * e) = _
    rw [map_mul, map_inv, hc, inv_one, one_mul]
  apply Subtype.ext
  change (QuotientGroup.mk' (Inn G) e) ^ 2 = 1
  rw [← hsame, ← map_pow, aut_sq e' he', map_one]

private theorem exponentTwo_rf {H : Type} [Group H] (h : ∀ a : H, a ^ 2 = 1) :
    IsResiduallyFinite H := by
  classical
  have hi (a : H) : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by rw [← pow_two, h])
  let : CommGroup H :=
    { (inferInstance : Group H) with
      mul_comm := fun a b => by rw [← hi (a * b), mul_inv_rev, hi a, hi b] }
  let : Module (ZMod 2) (Additive H) := AddCommGroup.zmodModule h
  let B := Module.Basis.ofVectorSpace (ZMod 2) (Additive H)
  intro a ha
  have hr : B.repr (Additive.ofMul a) ≠ 0 := by
    intro hz
    apply ha
    exact Additive.ofMul.injective (B.repr.injective (hz.trans (map_zero B.repr).symm))
  obtain ⟨i, hi⟩ : ∃ i, B.repr (Additive.ofMul a) i ≠ 0 := by
    by_contra! h
    exact hr (Finsupp.ext fun i => by simpa using h i)
  let f : H →* Multiplicative (ZMod 2) :=
    MonoidHom.toAdditiveLeft.symm ((Finsupp.lapply i).comp B.repr.toLinearMap).toAddMonoidHom
  exact finite_kernel_witness f a hi

private theorem finite_index_extension_rf {H : Type} [Group H] (J : Subgroup H)
    [J.Normal] [J.FiniteIndex] (h : IsResiduallyFinite J) : IsResiduallyFinite H := by
  classical
  intro a ha
  by_cases hm : a ∈ J
  · obtain ⟨L, _, hf, hL⟩ := h ⟨a, hm⟩ (fun he => ha (congrArg Subtype.val he))
    let S := L.map J.subtype
    have : S.FiniteIndex := by
      rw [Subgroup.finiteIndex_iff, Subgroup.index_map_subtype]
      exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := L)) (Subgroup.FiniteIndex.index_ne_zero (H := J))
    refine ⟨S.normalCore, inferInstance, inferInstance, fun hc => ?_⟩
    obtain ⟨b, hb, he⟩ := S.normalCore_le hc
    exact hL (show (⟨a, hm⟩ : J) ∈ L from (Subtype.ext he : b = ⟨a, hm⟩) ▸ hb)
  · exact ⟨J, inferInstance, inferInstance, hm⟩

private theorem outResiduallyFiniteG : OutResiduallyFinite G := by
  let : Finite (MulAut Q ⧸ Inn Q) := finiteOutQ
  have hOut : IsResiduallyFinite (MulAut G ⧸ Inn G) :=
    finite_index_extension_rf outGToOutQ.ker (exponentTwo_rf outKernel_sq)
  intro a ha
  let p := QuotientGroup.mk' (Inn G)
  have hpa : p a ≠ 1 := fun h => ha ((QuotientGroup.eq_one_iff _).mp h)
  obtain ⟨L, hN, hf, hL⟩ := hOut (p a) hpa
  let f := (QuotientGroup.mk' L).comp p
  refine ⟨f.ker, inferInstance, inferInstance, ?_, ?_⟩
  · intro b hb
    change QuotientGroup.mk' L (p b) = 1
    rw [show p b = 1 from (QuotientGroup.eq_one_iff _).mpr hb, map_one]
  · change QuotientGroup.mk' L (p a) ≠ 1
    exact fun h => hL ((QuotientGroup.eq_one_iff _).mp h)

end

end OMA.Mo314037

open OMA.Mo314037 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_314037.main) := by
  intro h
  let : Group.FG G := fgG
  obtain ⟨N, hChar, hFin, hN⟩ := h G residuallyFiniteG outResiduallyFiniteG phi phi_outer
  obtain ⟨c, hc⟩ := finite_image_inner (QuotientGroup.mk' N)
  apply hN
  refine ⟨c, fun g => (QuotientGroup.eq_one_iff _).mp ?_⟩
  change QuotientGroup.mk' N ((MulAut.conj c g)⁻¹ * phi g) = 1
  rw [map_mul, map_inv, hc, inv_mul_cancel]
