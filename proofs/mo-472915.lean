import OMAStatements.S_mo_472915

open OMA.S_mo_472915

namespace OMA.P_mo_472915

instance (n : ℕ) : Finite (LinAut n) :=
  Finite.of_injective (fun f : LinAut n => (f : V n → V n)) DFunLike.coe_injective

lemma dot_symm {n : ℕ} (x y : V n) : dot x y = dot y x := by
  simp only [dot, mul_comm]

lemma dot_cons {n : ℕ} (a b : F) (x y : V n) :
    dot (Fin.cons a x) (Fin.cons b y) = a * b + dot x y := by
  simp [dot, Fin.sum_univ_succ]

lemma dot_head {n : ℕ} (x : V (n + 1)) :
    dot (Fin.cons 1 (0 : V n)) x = x 0 := by
  simp [dot, Fin.sum_univ_succ]

lemma dot_add_left {n : ℕ} (x y z : V n) :
    dot (x + y) z = dot x z + dot y z := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dot_sub_left {n : ℕ} (x y z : V n) :
    dot (x - y) z = dot x z - dot y z := by
  simp only [dot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma dot_sub_right {n : ℕ} (x y z : V n) :
    dot x (y - z) = dot x y - dot x z := by
  rw [dot_symm x, dot_sub_left, dot_symm y x, dot_symm z x]

lemma dot_smul_left {n : ℕ} (a : F) (x y : V n) :
    dot (a • x) y = a * dot x y := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma dot_smul_right {n : ℕ} (a : F) (x y : V n) :
    dot x (a • y) = a * dot x y := by
  rw [dot_symm x, dot_smul_left, dot_symm y x]

def isometries (n : ℕ) : Subgroup (LinAut n) where
  carrier := {f | ∀ x y, dot (f x) (f y) = dot x y}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro f g hf hg x y
    change dot (f (g x)) (f (g y)) = dot x y
    rw [hf, hg]
  inv_mem' := by
    intro f hf x y
    simpa using (hf (f.symm x) (f.symm y)).symm

def reflectFun {n : ℕ} (w x : V n) : V n :=
  x - (2 * dot w x / dot w w) • w

lemma reflectForm {n : ℕ} (w : V n) (hw : dot w w ≠ 0) (x y : V n) :
    dot (reflectFun w x) (reflectFun w y) = dot x y := by
  simp only [reflectFun, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right]
  rw [dot_symm x w]
  field_simp
  ring

lemma reflectTwice {n : ℕ} (w : V n) (hw : dot w w ≠ 0) (x : V n) :
    reflectFun w (reflectFun w x) = x := by
  ext i
  simp only [reflectFun, dot_sub_right, dot_smul_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

def reflection {n : ℕ} (w : V n) (hw : dot w w ≠ 0) : isometries n :=
  ⟨{ toFun := reflectFun w
     invFun := reflectFun w
     left_inv := reflectTwice w hw
     right_inv := reflectTwice w hw
     map_add' := by
       intro x y
       ext i
       simp only [reflectFun, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
       rw [dot_symm w (x + y), dot_add_left, dot_symm x w, dot_symm y w, mul_add, add_div]
       ring
     map_smul' := by
       intro a x
       ext i
       simp only [reflectFun, dot_smul_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
         RingHom.id_apply, div_eq_mul_inv]
       ring }, reflectForm w hw⟩

lemma reflection_maps {n : ℕ} (x y : V n) (h : dot x x = dot y y)
    (hn : dot (x - y) (x - y) ≠ 0) :
    (reflection (x - y) hn).val x = y := by
  have he : 2 * dot (x - y) x = dot (x - y) (x - y) := by
    rw [dot_sub_right, dot_sub_left, dot_sub_left, dot_symm x y, h]
    ring
  change reflectFun (x - y) x = y
  simp [reflectFun, he, div_self hn]

abbrev sphere (n : ℕ) (a : F) := {x : V n // dot x x = a}

def first (n : ℕ) : V (n + 1) := Fin.cons 1 0

lemma first_norm (n : ℕ) : dot (first n) (first n) = 1 := by
  simp [first, dot_head]

lemma orbit_first (n : ℕ) (v : sphere (n + 1) 1) :
    ∃ f : isometries (n + 1), f.val (first n) = v.val := by
  let x := first n
  let y := v.val
  have hx : dot x x = 1 := first_norm n
  have hy : dot y y = 1 := v.property
  by_cases h : dot (x - y) (x - y) = 0
  · let z : V (n + 1) := (-1 : F) • x
    have hz : dot z z = 1 := by
      rw [show z = (-1 : F) • x from rfl, dot_smul_left, dot_smul_right, hx]
      simp
    have hsum : dot (z - y) (z - y) + dot (x - y) (x - y) = (1 : F) := by
      simp only [z, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, hx, hy]
      rw [dot_symm y x]
      have hfour : (1 : F) + 1 + 1 + 1 = 1 := by decide
      linear_combination hfour
    have hzy : dot (z - y) (z - y) ≠ 0 := by
      rw [h, add_zero] at hsum
      rw [hsum]
      exact one_ne_zero
    have hxz : dot (x - z) (x - z) ≠ 0 := by
      simp only [z, dot_sub_left, dot_sub_right, dot_smul_left, dot_smul_right, hx]
      decide
    exact ⟨reflection (z - y) hzy * reflection (x - z) hxz,
      (congrArg (reflection (z - y) hzy).val (reflection_maps x z (hx.trans hz.symm) hxz)).trans
        (reflection_maps z y (hz.trans hy.symm) hzy)⟩
  · exact ⟨reflection (x - y) h, reflection_maps x y (hx.trans hy.symm) h⟩

def sphereEquiv (n : ℕ) (a : F) :
    sphere (n + 1) a ≃ Σ t : F, sphere n (a - t * t) where
  toFun x := ⟨x.val 0, ⟨Fin.tail x.val, by
    have h := x.property
    rw [dot, Fin.sum_univ_succ] at h
    exact eq_sub_of_add_eq (by simpa [dot, Fin.tail, add_comm] using h)⟩⟩
  invFun x := ⟨Fin.cons x.1 x.2.val, by
    rw [dot_cons, x.2.property, add_sub_cancel]⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.val)
  right_inv x := by
    rcases x with ⟨t, v⟩
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      rfl

def sphereCount : ℕ → F → ℕ
  | 0, a => if a = 0 then 1 else 0
  | n + 1, a => sphereCount n a + 2 * sphereCount n (a - 1)

lemma sphere_card (n : ℕ) (a : F) : Nat.card (sphere n a) = sphereCount n a := by
  induction n generalizing a with
  | zero =>
    have hzero (v : V 0) : dot v v = 0 := by simp [dot]
    by_cases h : a = 0
    · subst a
      rw [sphereCount, if_pos rfl]
      exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨0, hzero 0⟩⟩⟩
    · have : IsEmpty (sphere 0 a) := ⟨fun x => h (x.property.symm.trans (hzero x.val))⟩
      simp [sphereCount, h]
  | succ n ih =>
    rw [Nat.card_congr (sphereEquiv n a), Nat.card_sigma]
    simp_rw [ih]
    let count (t : F) := sphereCount n (a - t * t)
    change (∑ t : Fin 3, count t) = _
    rw [Fin.sum_univ_three]
    have h0 : (0 : F) * 0 = 0 := by decide
    have h1 : (1 : F) * 1 = 1 := by decide
    have h2 : (2 : F) * 2 = 1 := by decide
    change sphereCount n (a - (0 : F) * 0) + sphereCount n (a - 1 * 1) +
      sphereCount n (a - 2 * 2) = _
    rw [h0, h1, h2, sub_zero, sphereCount]
    omega

instance (n : ℕ) : MulAction (isometries n) (sphere n 1) where
  smul f x := ⟨f.val x.val, (f.property _ _).trans x.property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

abbrev firstUnit (n : ℕ) : sphere (n + 1) 1 := ⟨first n, first_norm n⟩

abbrev headStabilizer (n : ℕ) := MulAction.stabilizer (isometries (n + 1)) (firstUnit n)

def splitHead (n : ℕ) : V (n + 1) ≃ₗ[F] F × V n where
  toFun x := (x 0, Fin.tail x)
  invFun x := Fin.cons x.1 x.2
  left_inv x := Fin.cons_self_tail x
  right_inv _ := by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extendHead {n : ℕ} (f : LinAut n) : LinAut (n + 1) :=
  (splitHead n).trans (((LinearEquiv.refl F F).prodCongr f).trans (splitHead n).symm)

lemma extend_apply {n : ℕ} (f : LinAut n) (x : V (n + 1)) :
    extendHead f x = Fin.cons (x 0) (f (Fin.tail x)) := rfl

def extendFix {n : ℕ} (f : isometries n) : headStabilizer n := by
  refine ⟨⟨extendHead f.val, ?_⟩, ?_⟩
  · intro x y
    rw [extend_apply, extend_apply, dot_cons, f.property]
    conv_rhs => rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y]
    rw [dot_cons]
  · rw [MulAction.mem_stabilizer_iff]
    apply Subtype.ext
    change extendHead f.val (first n) = first n
    simp [extend_apply, first]

lemma head_fixed_coord {n : ℕ} (f : isometries (n + 1))
    (hf : f.val (first n) = first n) (x : V (n + 1)) : f.val x 0 = x 0 := by
  have hh := f.property (first n) x
  rwa [hf, first, dot_head, dot_head] at hh

def insertTail (n : ℕ) : V n →ₗ[F] V (n + 1) where
  toFun x := Fin.cons (α := fun _ => F) 0 x
  map_add' x y := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' a x := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

def projectTail (n : ℕ) : V (n + 1) →ₗ[F] V n where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tailMap {n : ℕ} (f : LinAut (n + 1)) : V n →ₗ[F] V n :=
  (projectTail n).comp (f.toLinearMap.comp (insertTail n))

lemma tailMap_apply {n : ℕ} (f : LinAut (n + 1)) (x : V n) :
    tailMap f x = Fin.tail (f (Fin.cons 0 x)) := rfl

lemma tailMap_insert {n : ℕ} {f : isometries (n + 1)}
    (hf : f.val (first n) = first n) (x : V n) :
    Fin.cons 0 (tailMap f.val x) = f.val (Fin.cons 0 x) := by
  have h := head_fixed_coord f hf (Fin.cons 0 x)
  rw [Fin.cons_zero] at h
  rw [tailMap_apply]
  exact (congrArg (fun a => Fin.cons a (Fin.tail (f.val (Fin.cons 0 x)))) h.symm).trans
    (Fin.cons_self_tail _)

def restrictFix {n : ℕ} (g : headStabilizer n) : isometries n := by
  let f := g.val
  have hf : f.val (first n) = first n := congrArg Subtype.val g.property
  have hi : (f⁻¹).val (first n) = first n := by
    change f.val.symm (first n) = first n
    simpa using (congrArg f.val.symm hf).symm
  let e : LinAut n :=
    { tailMap f.val with
      invFun := tailMap ((f⁻¹).val)
      left_inv := by
        intro x
        change Fin.tail (f.val.symm (Fin.cons 0 (tailMap f.val x))) = x
        rw [tailMap_insert hf, LinearEquiv.symm_apply_apply, Fin.tail_cons]
      right_inv := by
        intro x
        change Fin.tail (f.val (Fin.cons 0 (tailMap ((f⁻¹).val) x))) = x
        rw [tailMap_insert hi]
        change Fin.tail (f.val (f.val.symm (Fin.cons 0 x))) = x
        rw [LinearEquiv.apply_symm_apply, Fin.tail_cons] }
  refine ⟨e, ?_⟩
  intro x y
  change dot (tailMap f.val x) (tailMap f.val y) = dot x y
  have h := f.property (Fin.cons 0 x) (Fin.cons 0 y)
  simpa only [← tailMap_insert hf, dot_cons, zero_mul, zero_add] using h

lemma head_decomp {n : ℕ} (x : V (n + 1)) :
    x = x 0 • first n + Fin.cons 0 (Fin.tail x) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [first, Fin.tail]

lemma extend_surjective (n : ℕ) :
    Function.Surjective (extendFix : isometries n → headStabilizer n) := by
  intro g
  refine ⟨restrictFix g, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  ext x i
  let f := g.val
  have hf : f.val (first n) = first n := congrArg Subtype.val g.property
  change Fin.cons (α := fun _ => F) (x 0) (tailMap f.val (Fin.tail x)) i = f.val x i
  conv_rhs => rw [head_decomp x, map_add, map_smul, hf, ← tailMap_insert hf]
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [first]

lemma extend_injective (n : ℕ) :
    Function.Injective (extendFix : isometries n → headStabilizer n) := by
  intro f g h
  apply Subtype.ext
  ext x i
  have hh := congrArg (fun k : headStabilizer n => k.val.val (Fin.cons 0 x) i.succ) h
  simpa [extendFix, extend_apply] using hh

lemma orthogonal_card_succ (n : ℕ) :
    Nat.card (isometries (n + 1)) = sphereCount (n + 1) 1 * Nat.card (isometries n) := by
  have hstab := Nat.card_congr (Equiv.ofBijective (extendFix : isometries n → headStabilizer n)
    ⟨extend_injective n, extend_surjective n⟩)
  have horbit : Function.Bijective
      (Subtype.val : MulAction.orbit (isometries (n + 1)) (firstUnit n) → sphere (n + 1) 1) := by
    refine ⟨Subtype.val_injective, ?_⟩
    intro x
    obtain ⟨f, hf⟩ := orbit_first n x
    exact ⟨⟨x, ⟨f, Subtype.ext hf⟩⟩, rfl⟩
  have hidx : (headStabilizer n).index = sphereCount (n + 1) 1 := by
    rw [MulAction.index_stabilizer, ← Nat.card_coe_set_eq,
      Nat.card_congr (Equiv.ofBijective _ horbit), sphere_card]
  rw [← (headStabilizer n).index_mul_card, hidx, ← hstab]

lemma orthogonal_card_zero : Nat.card (isometries 0) = 1 := by
  have : Subsingleton (LinAut 0) := ⟨fun f g => LinearEquiv.ext (fun _ => Subsingleton.elim _ _)⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨1⟩⟩

lemma orthogonal_card_eight : Nat.card (isometries 8) = 39617438515200 := by
  have hc1 : sphereCount 1 1 = 2 := by decide
  have hc2 : sphereCount 2 1 = 4 := by decide
  have hc3 : sphereCount 3 1 = 6 := by decide
  have hc4 : sphereCount 4 1 = 24 := by decide
  have hc5 : sphereCount 5 1 = 90 := by decide
  have hc6 : sphereCount 6 1 = 252 := by decide
  have hc7 : sphereCount 7 1 = 702 := by decide
  have hc8 : sphereCount 8 1 = 2160 := by decide
  rw [orthogonal_card_succ 7, orthogonal_card_succ 6, orthogonal_card_succ 5,
    orthogonal_card_succ 4, orthogonal_card_succ 3, orthogonal_card_succ 2,
    orthogonal_card_succ 1, orthogonal_card_succ 0, orthogonal_card_zero]
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8]

def multiplier (n : ℕ) : conformal n →* Fˣ :=
  (MonoidHom.snd (LinAut n) Fˣ).comp (conformal n).subtype

def multiplierKernelEquiv (n : ℕ) : (multiplier n).ker ≃ isometries n where
  toFun f := ⟨f.val.val.1, by
    intro x y
    have hunit : f.val.val.2 = 1 := f.property
    have h := f.val.property x y
    simpa [hunit] using h⟩
  invFun f := ⟨⟨(f.val, 1), by
    intro x y
    change dot (f.val x) (f.val y) = 1 * dot x y
    rw [one_mul]
    exact f.property x y⟩, rfl⟩
  left_inv f := by
    have hunit : f.val.val.2 = 1 := f.property
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl hunit.symm
  right_inv _ := rfl

lemma units_card : Nat.card Fˣ = 2 := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units]

def signAt (i : Fin 8) : Fˣ := if i = 0 then -1 else 1

def changeSign : conformal 8 := by
  refine ⟨(LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfUnit (signAt i)), 1), ?_⟩
  intro x y
  change (∑ i, ((signAt i : Fˣ) : F) * x i * (((signAt i : Fˣ) : F) * y i)) = 1 * dot x y
  rw [one_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0 <;> simp [signAt, hi]

lemma changeSign_det : determinant 8 changeSign = -1 := by
  apply Units.ext
  change ↑(LinearEquiv.det changeSign.val.1) = (-1 : F)
  rw [LinearEquiv.coe_det]
  change (LinearMap.pi (fun i : Fin 8 =>
    (LinearEquiv.smulOfUnit (signAt i) : F ≃ₗ[F] F).toLinearMap.comp (LinearMap.proj i))).det = _
  rw [LinearMap.det_pi]
  simp only [LinearMap.det_ring]
  change (∏ i : Fin 8, (signAt i : F)) = _
  rw [Fin.prod_univ_succ]
  simp [signAt]

lemma determinant_surjective : Function.Surjective (determinant 8) := by
  have h : ∀ u : Fˣ, u = 1 ∨ u = -1 := by decide
  intro u
  rcases h u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · exact ⟨changeSign, changeSign_det⟩

lemma cso_card : Nat.card CSO * 2 = Nat.card (conformal 8) := by
  have h := (determinant 8).ker.card_mul_index
  rwa [Subgroup.index_ker, MonoidHom.range_eq_top.mpr determinant_surjective,
    Subgroup.card_top, units_card] at h

lemma scalar_card : Nat.card scalarCenter = 2 := by
  rw [scalarCenter, Nat.card_zpowers]
  apply orderOf_eq_prime
  · rw [pow_two]
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · ext x i
      change (-1 : F) * ((-1 : F) * x i) = x i
      simp
    · rfl
  · intro h
    have h' := congrArg (fun g : CSO => g.val.val.1 (fun _ => 1) 0) h
    change (-1 : F) * 1 = 1 at h'
    exact (by decide : ¬ ((-1 : F) * 1 = 1)) h'

lemma projective_card : Nat.card PCSO * 2 = Nat.card CSO := by
  have h := scalarCenter.index_mul_card
  rwa [scalar_card] at h

lemma conformal_card_dvd :
    Nat.card (conformal 8) ∣ 2 * Nat.card (isometries 8) := by
  have h := (multiplier 8).ker.index_mul_card
  rw [Subgroup.index_ker, Nat.card_congr (multiplierKernelEquiv 8)] at h
  rw [← h]
  have hd := (multiplier 8).range.card_subgroup_dvd_card
  rw [units_card] at hd
  exact Nat.mul_dvd_mul_right hd _

lemma excluded_order (g : PCSO) :
    Nat.card (Subgroup.centralizer ({g} : Set PCSO)) ≠ 2654208 := by
  intro he
  have hd := (Subgroup.centralizer ({g} : Set PCSO)).card_subgroup_dvd_card
  rw [he] at hd
  have hd' : (2654208 : ℕ) * 2 * 2 ∣ Nat.card (conformal 8) := by
    rw [← cso_card, ← projective_card]
    exact Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hd _) _
  have hc := hd'.trans conformal_card_dvd
  rw [orthogonal_card_eight] at hc
  exact (by decide : ¬ (2654208 : ℕ) * 2 * 2 ∣ 2 * 39617438515200) hc

end OMA.P_mo_472915

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_472915.main) := by
  rintro ⟨r, _, _, _, h⟩
  exact OMA.P_mo_472915.excluded_order (r 2) (h 2)
