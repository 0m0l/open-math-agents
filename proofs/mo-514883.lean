import OMAStatements.S_mo_514883

open OMA.S_mo_514883

namespace OMA.P_mo_514883

abbrev F := FreeGroup (Fin 3)
abbrev g := (FreeGroup.of : Fin 3 → F)
abbrev C := rootsOfUnity 2 ℝ

def w (j : Fin 3) : F := g j * g 0 * (g j)⁻¹ * (g 0)⁻¹

def sh (i j : Fin 3) (e : Bool) : F →* F :=
  FreeGroup.lift fun x => if x = i then g x * (if e then w j else (w j)⁻¹) else g x

theorem fgext {G : Type*} [Group G] {f h : F →* G}
    (H : ∀ x, f (g x) = h (g x)) : f = h :=
  FreeGroup.lift.symm.injective (funext H)

theorem sh_cancel (i j : Fin 3) (h0 : (0 : Fin 3) ≠ i) (hj : j ≠ i)
    (e : Bool) : (sh i j (!e)).comp (sh i j e) = MonoidHom.id F := by
  apply fgext
  intro x
  by_cases hx : x = i
  · subst x
    cases e <;> simp [sh, w, h0, hj, mul_assoc]
  · simp [sh, hx]

def shear (i j : Fin 3) (h0 : (0 : Fin 3) ≠ i) (hj : j ≠ i) : F ≃* F :=
  (sh i j true).toMulEquiv (sh i j false) (sh_cancel i j h0 hj true)
    (sh_cancel i j h0 hj false)

def phi : F ≃* F :=
  (shear 2 1 (by decide) (by decide)).trans (shear 1 2 (by decide) (by decide))

theorem sh_ab (i j : Fin 3) (e : Bool) :
    Abelianization.of.comp (sh i j e) = (Abelianization.of : F →* Abelianization F) := by
  apply fgext
  intro x
  by_cases hx : x = i <;> cases e <;> simp [sh, hx, w, mul_comm, mul_left_comm]

theorem phi_ab : Abelianization.map phi.toMonoidHom = MonoidHom.id _ := by
  apply Abelianization.hom_ext
  apply fgext
  intro x
  change Abelianization.of (sh 1 2 true (sh 2 1 true (g x))) = Abelianization.of (g x)
  rw [← MonoidHom.comp_apply Abelianization.of (sh 1 2 true), sh_ab,
    ← MonoidHom.comp_apply Abelianization.of (sh 2 1 true), sh_ab]

def N : Subgroup F := ⨅ (f : F →* C), f.ker

theorem memN (x : F) : x ∈ N ↔ ∀ f : F →* C, f x = 1 := by
  simp [N, MonoidHom.mem_ker]

instance : N.Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro p x hx
  apply (memN _).mpr
  intro f
  exact (memN x).mp hx (f.comp p.toMonoidHom)

instance : N.FiniteIndex := by
  letI : Finite (F →* C) := Finite.of_equiv (Fin 3 → C) FreeGroup.lift
  exact Subgroup.finiteIndex_iInf fun f => Subgroup.finiteIndex_ker f

theorem sqN (x : F) : x ^ 2 ∈ N := by
  apply (memN _).mpr
  intro f
  rw [map_pow]
  apply Subtype.ext
  exact (mem_rootsOfUnity 2 (f x).val).mp (f x).prop

def negC : C := ⟨-1, by rw [mem_rootsOfUnity]; norm_num⟩

noncomputable def act : C →* MulAut (Multiplicative ℝ) where
  toFun z :=
    { toFun := fun x => Multiplicative.ofAdd ((z.val : ℝ) * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd ((↑(z.val⁻¹) : ℝ) * x.toAdd)
      left_inv := fun (x : Multiplicative ℝ) => by
        change (↑(z.val⁻¹) : ℝ) * (↑z.val * x.toAdd) = x.toAdd
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun (x : Multiplicative ℝ) => by
        change (↑z.val : ℝ) * (↑(z.val⁻¹) * x.toAdd) = x.toAdd
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      map_mul' := fun x y => by change (↑z.val : ℝ) * (x.toAdd + y.toAdd) = _
                                exact mul_add _ _ _ }
  map_one' := by ext x; change (1 : ℝ) * x.toAdd = x.toAdd; ring
  map_mul' z t := by
    ext x
    change (↑z.val : ℝ) * ↑t.val * x.toAdd = ↑z.val * (↑t.val * x.toAdd)
    ring

abbrev D := SemidirectProduct (Multiplicative ℝ) C act

noncomputable def r (x : ℝ) : D := ⟨Multiplicative.ofAdd x, 1⟩
noncomputable def s : D := ⟨1, negC⟩

@[simp] theorem rr (x y : ℝ) : r x * r y = r (x+y) := by ext <;> simp [r]
@[simp] theorem ri (x : ℝ) : (r x)⁻¹ = r (-x) := by ext <;> simp [r]
@[simp] theorem ss : s⁻¹ = s := by
  have h : negC⁻¹ = negC := by apply Subtype.ext; simp [negC]
  ext <;> simp [s, h]
@[simp] theorem rs (x : ℝ) : r x * s * (r x)⁻¹ * s⁻¹ = r (2*x) := by
  apply SemidirectProduct.ext
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right,
      SemidirectProduct.inv_left, SemidirectProduct.inv_right, r, s, mul_one, one_mul,
      inv_one, map_one, MulAut.one_apply]
    change Multiplicative.ofAdd (x + (negC.val : ℝ) * (-x)) = Multiplicative.ofAdd (2*x)
    congr 1
    change x + (-1 : ℝ) * (-x) = 2*x
    ring
  · simp only [SemidirectProduct.mul_right, SemidirectProduct.inv_right, r, s]
    group

@[simp] theorem rs' (x : ℝ) : r x * s * r (-x) * s = r (2*x) := by
  simpa only [ri, ss] using rs x

noncomputable def rep (u v : ℝ) : F →* D :=
  FreeGroup.lift fun x => if x = 0 then s else if x = 1 then r u else r v

noncomputable def scale (l : ℝ) : D →* D where
  toFun z := ⟨Multiplicative.ofAdd (l * z.left.toAdd), z.right⟩
  map_one' := by apply SemidirectProduct.ext <;> simp
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change l * (x.left.toAdd + (x.right.val : ℝ) * y.left.toAdd) =
        l * x.left.toAdd + (x.right.val : ℝ) * (l * y.left.toAdd)
      ring
    · rfl

theorem rep_sh1 (u v : ℝ) :
    (rep u v).comp (sh 1 2 true) = rep (u+2*v) v := by
  apply fgext
  intro x
  fin_cases x <;> simp [sh, rep, w]

theorem rep_sh2 (u v : ℝ) :
    (rep u v).comp (sh 2 1 true) = rep u (v+2*u) := by
  apply fgext
  intro x
  fin_cases x <;> simp [sh, rep, w]

theorem rep_phi (u v l : ℝ) (h1 : u + 2*v = l*u) (h2 : v + 2*(u+2*v) = l*v) :
    (rep u v).comp phi.toMonoidHom = (scale l).comp (rep u v) := by
  change ((rep u v).comp (sh 1 2 true)).comp (sh 2 1 true) = _
  rw [rep_sh1, rep_sh2, h2, h1]
  apply fgext
  intro x
  fin_cases x <;> simp [rep] <;> apply SemidirectProduct.ext <;> simp [scale, r, s]

theorem rep_right (u v : ℝ) (x : N) : (rep u v x).right = 1 :=
  (memN x).mp x.prop (SemidirectProduct.rightHom.comp (rep u v))

noncomputable def res (u v : ℝ) : N →* Multiplicative ℝ where
  toFun x := (rep u v x).left
  map_one' := by simp
  map_mul' x y := by
    change (rep u v ((x : F) * (y : F))).left = _
    simp [rep_right u v x]

noncomputable def pN : N →* N where
  toFun x := ⟨phi x, Subgroup.characteristic_iff_le_comap.mp inferInstance phi x.prop⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp

end OMA.P_mo_514883

open OMA.P_mo_514883

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_514883.main) := by
  intro H
  let l := 3 + 2 * Real.sqrt 2
  let v := 1 + Real.sqrt 2
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hl : 1 < l := by dsimp [l]; have := Real.sqrt_nonneg 2; linarith
  have he := rep_phi 1 v l (by dsimp [l,v]; ring) (by dsimp [l,v]; nlinarith)
  let f := (Abelianization.lift (res 1 v)).toAdditiveLeft
  have hf : ∀ x : Additive (Abelianization N), f ((Abelianization.map pN).toAdditive x) = l * f x := by
    intro x
    obtain ⟨y, rfl⟩ := (QuotientGroup.mk'_surjective (commutator N)) (Additive.toMul x)
    change (res 1 v (pN y)).toAdd = l * (res 1 v y).toAdd
    exact congrArg (fun z : D => z.left.toAdd) (DFunLike.congr_fun he (y : F))
  let z : Additive (Abelianization N) := Additive.ofMul (Abelianization.of ⟨g 1 ^ 2, sqN _⟩)
  have hz : f z = 2 := by
    change (rep 1 v (g 1 ^ 2)).left.toAdd = 2
    rw [map_pow, pow_two]
    change (rep 1 v (FreeGroup.of 1) * rep 1 v (FreeGroup.of 1)).left.toAdd = _
    norm_num [rep, r]
  rcases H 3 phi phi_ab N pN (fun _ => rfl) with ⟨m, hm, h⟩ | h
  · have hi (k : ℕ) : f (((Abelianization.map pN).toAdditive)^[k] z) = l^k * f z := by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', hf, ih, pow_succ]; ring
    have hh := hi m
    change f (Additive.ofMul ((Abelianization.map pN)^[m] (Additive.toMul z))) = _ at hh
    rw [h] at hh
    change f z = _ at hh
    rw [hz] at hh
    have := one_lt_pow₀ hl (Nat.ne_of_gt hm)
    nlinarith
  · have hn : f ≠ 0 := by intro h; have := congrArg (fun k : Additive (Abelianization N) →+ ℝ => k z) h; simp [hz] at this
    have := h f l hn hf
    rw [abs_of_pos (by linarith)] at this
    linarith
