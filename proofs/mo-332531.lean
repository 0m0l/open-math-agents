import OMAStatements.S_mo_332531

-- Problem: Cartan determinants of minimal Auslander-Gorenstein algebras (mo-332531)
-- Credit: @bigfish170
-- Counterexample following the public desk outline by @Cameron-Lyons (#2577587, #2577686, #2578269):
-- A = L2 × BAlg over ℚ, an 18-dimensional split basic algebra with Cartan matrix
-- [[1,0,0],[1,1,0],[0,1,1]] ⊕ [[2,3],[3,5]], determinant 1, dominant dimension =
-- Gorenstein dimension = 2, and infinite global dimension.

namespace Mo332531

open CategoryTheory

/-! ### 1. The 5-dimensional radical-square-zero line algebra `L2` -/

structure L2 where
  e0 : ℚ
  e1 : ℚ
  e2 : ℚ
  a01 : ℚ
  a12 : ℚ

private lemma L2.ext {x y : L2}
    (h0 : x.e0 = y.e0) (h1 : x.e1 = y.e1) (h2 : x.e2 = y.e2)
    (h01 : x.a01 = y.a01) (h12 : x.a12 = y.a12) : x = y := by
  cases x; cases y; congr

instance : Zero L2 := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : One L2 := ⟨⟨1, 1, 1, 0, 0⟩⟩
instance : Add L2 := ⟨fun x y => ⟨x.e0 + y.e0, x.e1 + y.e1, x.e2 + y.e2, x.a01 + y.a01, x.a12 + y.a12⟩⟩
instance : Neg L2 := ⟨fun x => ⟨-x.e0, -x.e1, -x.e2, -x.a01, -x.a12⟩⟩
instance : Sub L2 := ⟨fun x y => ⟨x.e0 - y.e0, x.e1 - y.e1, x.e2 - y.e2, x.a01 - y.a01, x.a12 - y.a12⟩⟩
instance : Mul L2 := ⟨fun x y =>
  ⟨x.e0 * y.e0, x.e1 * y.e1, x.e2 * y.e2,
   x.e1 * y.a01 + x.a01 * y.e0,
   x.e2 * y.a12 + x.a12 * y.e1⟩⟩
instance : SMul ℚ L2 := ⟨fun c x => ⟨c * x.e0, c * x.e1, c * x.e2, c * x.a01, c * x.a12⟩⟩

private lemma L2.add_def (x y : L2) : x + y = ⟨x.e0 + y.e0, x.e1 + y.e1, x.e2 + y.e2, x.a01 + y.a01, x.a12 + y.a12⟩ := rfl
private lemma L2.zero_def : (0 : L2) = ⟨0, 0, 0, 0, 0⟩ := rfl
private lemma L2.one_def : (1 : L2) = ⟨1, 1, 1, 0, 0⟩ := rfl
private lemma L2.neg_def (x : L2) : -x = ⟨-x.e0, -x.e1, -x.e2, -x.a01, -x.a12⟩ := rfl
private lemma L2.sub_def (x y : L2) : x - y = ⟨x.e0 - y.e0, x.e1 - y.e1, x.e2 - y.e2, x.a01 - y.a01, x.a12 - y.a12⟩ := rfl
private lemma L2.mul_def (x y : L2) : x * y =
  ⟨x.e0 * y.e0, x.e1 * y.e1, x.e2 * y.e2,
   x.e1 * y.a01 + x.a01 * y.e0,
   x.e2 * y.a12 + x.a12 * y.e1⟩ := rfl
private lemma L2.smul_def' (c : ℚ) (x : L2) : c • x = ⟨c * x.e0, c * x.e1, c * x.e2, c * x.a01, c * x.a12⟩ := rfl

instance : Ring L2 where
  add_assoc a b c := by apply L2.ext <;> simp [L2.add_def] <;> ring
  zero_add a := by apply L2.ext <;> simp [L2.add_def, L2.zero_def]
  add_zero a := by apply L2.ext <;> simp [L2.add_def, L2.zero_def]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply L2.ext <;> simp [L2.add_def, L2.neg_def, L2.zero_def]
  add_comm a b := by apply L2.ext <;> simp [L2.add_def] <;> ring
  sub_eq_add_neg a b := by apply L2.ext <;> simp [L2.sub_def, L2.add_def, L2.neg_def] <;> ring
  left_distrib a b c := by apply L2.ext <;> simp [L2.mul_def, L2.add_def] <;> ring
  right_distrib a b c := by apply L2.ext <;> simp [L2.mul_def, L2.add_def] <;> ring
  zero_mul a := by apply L2.ext <;> simp [L2.mul_def, L2.zero_def]
  mul_zero a := by apply L2.ext <;> simp [L2.mul_def, L2.zero_def]
  mul_assoc a b c := by apply L2.ext <;> simp [L2.mul_def] <;> ring
  one_mul a := by apply L2.ext <;> simp [L2.mul_def, L2.one_def]
  mul_one a := by apply L2.ext <;> simp [L2.mul_def, L2.one_def]

instance : Algebra ℚ L2 where
  algebraMap :=
    { toFun := fun c => ⟨c, c, c, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by apply L2.ext <;> simp [L2.mul_def]
      map_zero' := rfl
      map_add' := fun a b => by apply L2.ext <;> simp [L2.add_def] }
  commutes' := fun c a => by apply L2.ext <;> simp [L2.mul_def] <;> ring
  smul_def' := fun c a => by apply L2.ext <;> simp [L2.mul_def, L2.smul_def']

/-! ### 2. The 13-dimensional symmetric radical-cube-zero algebra `BAlg` -/

structure BAlg where
  eu : ℚ
  ev : ℚ
  su : ℚ
  sv : ℚ
  x0 : ℚ
  x1 : ℚ
  x2 : ℚ
  y0 : ℚ
  y1 : ℚ
  y2 : ℚ
  l0 : ℚ
  l1 : ℚ
  l2 : ℚ

private lemma BAlg.ext {a b : BAlg}
    (heu : a.eu = b.eu) (hev : a.ev = b.ev)
    (hsu : a.su = b.su) (hsv : a.sv = b.sv)
    (hx0 : a.x0 = b.x0) (hx1 : a.x1 = b.x1) (hx2 : a.x2 = b.x2)
    (hy0 : a.y0 = b.y0) (hy1 : a.y1 = b.y1) (hy2 : a.y2 = b.y2)
    (hl0 : a.l0 = b.l0) (hl1 : a.l1 = b.l1) (hl2 : a.l2 = b.l2) : a = b := by
  cases a; cases b; congr

instance : Zero BAlg := ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : One BAlg := ⟨⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩
instance : Add BAlg := ⟨fun a b =>
  ⟨a.eu + b.eu, a.ev + b.ev, a.su + b.su, a.sv + b.sv,
   a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2,
   a.y0 + b.y0, a.y1 + b.y1, a.y2 + b.y2,
   a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2⟩⟩
instance : Neg BAlg := ⟨fun a =>
  ⟨-a.eu, -a.ev, -a.su, -a.sv,
   -a.x0, -a.x1, -a.x2,
   -a.y0, -a.y1, -a.y2,
   -a.l0, -a.l1, -a.l2⟩⟩
instance : Sub BAlg := ⟨fun a b =>
  ⟨a.eu - b.eu, a.ev - b.ev, a.su - b.su, a.sv - b.sv,
   a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2,
   a.y0 - b.y0, a.y1 - b.y1, a.y2 - b.y2,
   a.l0 - b.l0, a.l1 - b.l1, a.l2 - b.l2⟩⟩
instance : Mul BAlg := ⟨fun a b =>
  ⟨a.eu * b.eu,
   a.ev * b.ev,
   a.eu * b.su + a.su * b.eu + a.y0 * b.x0 + a.y1 * b.x1 + a.y2 * b.x2,
   a.ev * b.sv + a.sv * b.ev + a.x0 * b.y0 + a.x1 * b.y1 + a.x2 * b.y2 +
     a.l0 * b.l0 + a.l1 * b.l1 + a.l2 * b.l2,
   a.ev * b.x0 + a.x0 * b.eu,
   a.ev * b.x1 + a.x1 * b.eu,
   a.ev * b.x2 + a.x2 * b.eu,
   a.eu * b.y0 + a.y0 * b.ev,
   a.eu * b.y1 + a.y1 * b.ev,
   a.eu * b.y2 + a.y2 * b.ev,
   a.ev * b.l0 + a.l0 * b.ev,
   a.ev * b.l1 + a.l1 * b.ev,
   a.ev * b.l2 + a.l2 * b.ev⟩⟩
instance : SMul ℚ BAlg := ⟨fun c a =>
  ⟨c * a.eu, c * a.ev, c * a.su, c * a.sv,
   c * a.x0, c * a.x1, c * a.x2,
   c * a.y0, c * a.y1, c * a.y2,
   c * a.l0, c * a.l1, c * a.l2⟩⟩

private lemma BAlg.add_def (a b : BAlg) : a + b =
  ⟨a.eu + b.eu, a.ev + b.ev, a.su + b.su, a.sv + b.sv,
   a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2,
   a.y0 + b.y0, a.y1 + b.y1, a.y2 + b.y2,
   a.l0 + b.l0, a.l1 + b.l1, a.l2 + b.l2⟩ := rfl
private lemma BAlg.zero_def : (0 : BAlg) = ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
private lemma BAlg.one_def : (1 : BAlg) = ⟨1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := rfl
private lemma BAlg.neg_def (a : BAlg) : -a =
  ⟨-a.eu, -a.ev, -a.su, -a.sv,
   -a.x0, -a.x1, -a.x2,
   -a.y0, -a.y1, -a.y2,
   -a.l0, -a.l1, -a.l2⟩ := rfl
private lemma BAlg.sub_def (a b : BAlg) : a - b =
  ⟨a.eu - b.eu, a.ev - b.ev, a.su - b.su, a.sv - b.sv,
   a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2,
   a.y0 - b.y0, a.y1 - b.y1, a.y2 - b.y2,
   a.l0 - b.l0, a.l1 - b.l1, a.l2 - b.l2⟩ := rfl
private lemma BAlg.mul_def (a b : BAlg) : a * b =
  ⟨a.eu * b.eu,
   a.ev * b.ev,
   a.eu * b.su + a.su * b.eu + a.y0 * b.x0 + a.y1 * b.x1 + a.y2 * b.x2,
   a.ev * b.sv + a.sv * b.ev + a.x0 * b.y0 + a.x1 * b.y1 + a.x2 * b.y2 +
     a.l0 * b.l0 + a.l1 * b.l1 + a.l2 * b.l2,
   a.ev * b.x0 + a.x0 * b.eu,
   a.ev * b.x1 + a.x1 * b.eu,
   a.ev * b.x2 + a.x2 * b.eu,
   a.eu * b.y0 + a.y0 * b.ev,
   a.eu * b.y1 + a.y1 * b.ev,
   a.eu * b.y2 + a.y2 * b.ev,
   a.ev * b.l0 + a.l0 * b.ev,
   a.ev * b.l1 + a.l1 * b.ev,
   a.ev * b.l2 + a.l2 * b.ev⟩ := rfl
private lemma BAlg.smul_def' (c : ℚ) (a : BAlg) : c • a =
  ⟨c * a.eu, c * a.ev, c * a.su, c * a.sv,
   c * a.x0, c * a.x1, c * a.x2,
   c * a.y0, c * a.y1, c * a.y2,
   c * a.l0, c * a.l1, c * a.l2⟩ := rfl

instance : Ring BAlg where
  add_assoc a b c := by apply BAlg.ext <;> simp [BAlg.add_def] <;> ring
  zero_add a := by apply BAlg.ext <;> simp [BAlg.add_def, BAlg.zero_def]
  add_zero a := by apply BAlg.ext <;> simp [BAlg.add_def, BAlg.zero_def]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply BAlg.ext <;> simp [BAlg.add_def, BAlg.neg_def, BAlg.zero_def]
  add_comm a b := by apply BAlg.ext <;> simp [BAlg.add_def] <;> ring
  sub_eq_add_neg a b := by apply BAlg.ext <;> simp [BAlg.sub_def, BAlg.add_def, BAlg.neg_def] <;> ring
  left_distrib a b c := by apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.add_def] <;> ring
  right_distrib a b c := by apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.add_def] <;> ring
  zero_mul a := by apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.zero_def]
  mul_zero a := by apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.zero_def]
  mul_assoc a b c := by apply BAlg.ext <;> simp [BAlg.mul_def] <;> ring
  one_mul a := by apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.one_def]
  mul_one a := by apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.one_def]

instance : Algebra ℚ BAlg where
  algebraMap :=
    { toFun := fun c => ⟨c, c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun a b => by apply BAlg.ext <;> simp [BAlg.mul_def]
      map_zero' := rfl
      map_add' := fun a b => by apply BAlg.ext <;> simp [BAlg.add_def] }
  commutes' := fun c a => by apply BAlg.ext <;> simp [BAlg.mul_def] <;> ring
  smul_def' := fun c a => by apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.smul_def']

/-! ### 3. The product algebra `A = L2 × BAlg`, idempotents, and Cartan determinant -/

abbrev A := L2 × BAlg

def l2Equiv : L2 ≃ₗ[ℚ] (Fin 5 → ℚ) where
  toFun x := ![x.e0, x.e1, x.e2, x.a01, x.a12]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4⟩
  left_inv x := by apply L2.ext <;> rfl
  right_inv f := by funext i; fin_cases i <;> rfl
  map_add' x y := by funext i; fin_cases i <;> rfl
  map_smul' c x := by funext i; fin_cases i <;> rfl

def bAlgEquiv : BAlg ≃ₗ[ℚ] (Fin 13 → ℚ) where
  toFun b := ![b.eu, b.ev, b.su, b.sv, b.x0, b.x1, b.x2, b.y0, b.y1, b.y2, b.l0, b.l1, b.l2]
  invFun f := ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10, f 11, f 12⟩
  left_inv b := by apply BAlg.ext <;> rfl
  right_inv f := by funext i; fin_cases i <;> rfl
  map_add' a b := by funext i; fin_cases i <;> rfl
  map_smul' c a := by funext i; fin_cases i <;> rfl

instance : FiniteDimensional ℚ L2 :=
  Module.Finite.equiv l2Equiv.symm

instance : FiniteDimensional ℚ BAlg :=
  Module.Finite.equiv bAlgEquiv.symm

instance : FiniteDimensional ℚ A :=
  inferInstance

def e : Fin 5 → A
  | 0 => (⟨1, 0, 0, 0, 0⟩, 0)
  | 1 => (⟨0, 1, 0, 0, 0⟩, 0)
  | 2 => (⟨0, 0, 1, 0, 0⟩, 0)
  | 3 => (0, ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  | 4 => (0, ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩)

private lemma isUnit_one_add_of_diag_zero (t : A)
    (h0 : t.1.e0 = 0) (h1 : t.1.e1 = 0) (h2 : t.1.e2 = 0)
    (hu : t.2.eu = 0) (hv : t.2.ev = 0) :
    (1 - t + t * t) * (1 + t) = 1 := by
  have hcube : t * (t * t) = 0 := by
    apply Prod.ext
    · apply L2.ext <;> simp [L2.mul_def, L2.zero_def, h0, h1, h2]
    · apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.zero_def, hu, hv]
  have hid : (1 - t + t * t) * (1 + t) = 1 + t * (t * t) := by
    noncomm_ring
  rw [hid, hcube, add_zero]

private lemma mem_jacobson_of_diag_zero (r : A)
    (h0 : r.1.e0 = 0) (h1 : r.1.e1 = 0) (h2 : r.1.e2 = 0)
    (hu : r.2.eu = 0) (hv : r.2.ev = 0) :
    r ∈ Ring.jacobson A := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine Submodule.mem_sInf.mpr fun m hm => ?_
  by_contra hrm
  have htop : m ⊔ Ideal.span ({r} : Set A) = ⊤ :=
    hm.1.2 _ (lt_of_le_of_ne le_sup_left (fun heq => hrm (heq ▸ Submodule.mem_sup_right (Ideal.subset_span rfl))))
  have hone : (1 : A) ∈ m ⊔ Ideal.span ({r} : Set A) := htop ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at hone
  obtain ⟨a, ha, b, hb, hab⟩ := hone
  rw [Ideal.mem_span_singleton'] at hb
  obtain ⟨y, rfl⟩ := hb
  have ha_eq : a = 1 + (-(y * r)) := by
    have : a = 1 - y * r := eq_sub_of_add_eq hab
    rw [this, sub_eq_add_neg]
  have hleft := isUnit_one_add_of_diag_zero (-(y * r))
    (by simp [Prod.fst_mul, L2.mul_def, L2.neg_def, h0])
    (by simp [Prod.fst_mul, L2.mul_def, L2.neg_def, h1])
    (by simp [Prod.fst_mul, L2.mul_def, L2.neg_def, h2])
    (by simp [Prod.snd_mul, BAlg.mul_def, BAlg.neg_def, hu])
    (by simp [Prod.snd_mul, BAlg.mul_def, BAlg.neg_def, hv])
  have h1m : (1 : A) ∈ m := by
    rw [← hleft, ← ha_eq]
    exact m.smul_mem _ ha
  exact hm.1.1 ((Ideal.eq_top_iff_one m).mpr h1m)

lemma isSplitBasic : OMA.S_mo_332531.IsSplitBasicSystem ℚ A e := by
  refine ⟨?_, ?_, ?_⟩
  · rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | (apply Prod.ext
           · apply L2.ext <;> simp [e, L2.mul_def, L2.zero_def]
           · apply BAlg.ext <;> simp [e, BAlg.mul_def, BAlg.zero_def])
    · apply Prod.ext
      · apply L2.ext <;> simp [Fin.sum_univ_five, e, L2.add_def, L2.one_def, L2.zero_def]
      · apply BAlg.ext <;> simp [Fin.sum_univ_five, e, BAlg.add_def, BAlg.one_def, BAlg.zero_def]
  · intro i h0
    fin_cases i
    · have := congrArg (fun x : A => x.1.e0) h0; simp [e, L2.zero_def] at this
    · have := congrArg (fun x : A => x.1.e1) h0; simp [e, L2.zero_def] at this
    · have := congrArg (fun x : A => x.1.e2) h0; simp [e, L2.zero_def] at this
    · have := congrArg (fun x : A => x.2.eu) h0; simp [e, BAlg.zero_def] at this
    · have := congrArg (fun x : A => x.2.ev) h0; simp [e, BAlg.zero_def] at this
  · intro a
    refine ⟨![a.1.e0, a.1.e1, a.1.e2, a.2.eu, a.2.ev], ?_⟩
    apply mem_jacobson_of_diag_zero <;>
      simp [Fin.sum_univ_five, e, Prod.fst_sub, Prod.snd_sub,
            L2.sub_def, L2.add_def, L2.smul_def', L2.zero_def,
            BAlg.sub_def, BAlg.add_def, BAlg.smul_def', BAlg.zero_def]

private abbrev peirceBlock (i j : Fin 5) : Submodule ℚ A :=
  LinearMap.range ((LinearMap.mulLeft ℚ (e i)).comp (LinearMap.mulRight ℚ (e j)))

private lemma peirce_finrank_zero (i j : Fin 5)
    (h : ∀ a : A, e i * (a * e j) = 0) :
    Module.finrank ℚ (peirceBlock i j) = 0 := by
  have : Subsingleton (peirceBlock i j) := ⟨fun x y => by
    apply Subtype.ext
    obtain ⟨ax, hax⟩ := x.2
    obtain ⟨ay, hay⟩ := y.2
    have hx : (x : A) = 0 := by rw [← hax]; exact h ax
    have hy : (y : A) = 0 := by rw [← hay]; exact h ay
    rw [hx, hy]⟩
  exact Module.finrank_zero_of_subsingleton

private lemma peirce_finrank_eq {n : ℕ} (i j : Fin 5)
    (toF : A →ₗ[ℚ] (Fin n → ℚ))
    (fromF : (Fin n → ℚ) → A)
    (hmem : ∀ f, fromF f ∈ peirceBlock i j)
    (hl : ∀ a : A, fromF (toF (e i * (a * e j))) = e i * (a * e j))
    (hr : ∀ f, toF (fromF f) = f) :
    Module.finrank ℚ (peirceBlock i j) = n := by
  let eqv : peirceBlock i j ≃ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun x => toF x.1
      invFun := fun f => ⟨fromF f, hmem f⟩
      left_inv := fun ⟨_, a, ha⟩ => Subtype.ext (by subst ha; exact hl a)
      right_inv := hr
      map_add' := fun x y => toF.map_add x.1 y.1
      map_smul' := fun c x => toF.map_smul c x.1 }
  rw [eqv.finrank_eq, Module.finrank_fin_fun]

private lemma peirce_00 : Module.finrank ℚ (peirceBlock 0 0) = 1 :=
  peirce_finrank_eq 0 0
    { toFun := fun a => ![a.1.e0]
      map_add' := fun x y => by funext k; fin_cases k; rfl
      map_smul' := fun c x => by funext k; fin_cases k; rfl }
    (fun f => (⟨f 0, 0, 0, 0, 0⟩, 0))
    (fun f => ⟨(⟨f 0, 0, 0, 0, 0⟩, 0), by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def]⟩)
    (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def])
    (fun f => by funext k; fin_cases k; rfl)

private lemma peirce_10 : Module.finrank ℚ (peirceBlock 1 0) = 1 :=
  peirce_finrank_eq 1 0
    { toFun := fun a => ![a.1.a01]
      map_add' := fun x y => by funext k; fin_cases k; rfl
      map_smul' := fun c x => by funext k; fin_cases k; rfl }
    (fun f => (⟨0, 0, 0, f 0, 0⟩, 0))
    (fun f => ⟨(⟨0, 0, 0, f 0, 0⟩, 0), by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def]⟩)
    (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def])
    (fun f => by funext k; fin_cases k; rfl)

private lemma peirce_11 : Module.finrank ℚ (peirceBlock 1 1) = 1 :=
  peirce_finrank_eq 1 1
    { toFun := fun a => ![a.1.e1]
      map_add' := fun x y => by funext k; fin_cases k; rfl
      map_smul' := fun c x => by funext k; fin_cases k; rfl }
    (fun f => (⟨0, f 0, 0, 0, 0⟩, 0))
    (fun f => ⟨(⟨0, f 0, 0, 0, 0⟩, 0), by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def]⟩)
    (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def])
    (fun f => by funext k; fin_cases k; rfl)

private lemma peirce_21 : Module.finrank ℚ (peirceBlock 2 1) = 1 :=
  peirce_finrank_eq 2 1
    { toFun := fun a => ![a.1.a12]
      map_add' := fun x y => by funext k; fin_cases k; rfl
      map_smul' := fun c x => by funext k; fin_cases k; rfl }
    (fun f => (⟨0, 0, 0, 0, f 0⟩, 0))
    (fun f => ⟨(⟨0, 0, 0, 0, f 0⟩, 0), by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def]⟩)
    (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def])
    (fun f => by funext k; fin_cases k; rfl)

private lemma peirce_22 : Module.finrank ℚ (peirceBlock 2 2) = 1 :=
  peirce_finrank_eq 2 2
    { toFun := fun a => ![a.1.e2]
      map_add' := fun x y => by funext k; fin_cases k; rfl
      map_smul' := fun c x => by funext k; fin_cases k; rfl }
    (fun f => (⟨0, 0, f 0, 0, 0⟩, 0))
    (fun f => ⟨(⟨0, 0, f 0, 0, 0⟩, 0), by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def]⟩)
    (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def])
    (fun f => by funext k; fin_cases k; rfl)

private lemma peirce_33 : Module.finrank ℚ (peirceBlock 3 3) = 2 :=
  peirce_finrank_eq 3 3
    { toFun := fun a => ![a.2.eu, a.2.su]
      map_add' := fun x y => by funext k; fin_cases k <;> rfl
      map_smul' := fun c x => by funext k; fin_cases k <;> rfl }
    (fun f => (0, ⟨f 0, 0, f 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩))
    (fun f => ⟨(0, ⟨f 0, 0, f 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩), by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def]⟩)
    (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def])
    (fun f => by funext k; fin_cases k <;> rfl)

private lemma peirce_34 : Module.finrank ℚ (peirceBlock 3 4) = 3 :=
  peirce_finrank_eq 3 4
    { toFun := fun a => ![a.2.y0, a.2.y1, a.2.y2]
      map_add' := fun x y => by funext k; fin_cases k <;> rfl
      map_smul' := fun c x => by funext k; fin_cases k <;> rfl }
    (fun f => (0, ⟨0, 0, 0, 0, 0, 0, 0, f 0, f 1, f 2, 0, 0, 0⟩))
    (fun f => ⟨(0, ⟨0, 0, 0, 0, 0, 0, 0, f 0, f 1, f 2, 0, 0, 0⟩), by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def]⟩)
    (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def])
    (fun f => by funext k; fin_cases k <;> rfl)

private lemma peirce_43 : Module.finrank ℚ (peirceBlock 4 3) = 3 :=
  peirce_finrank_eq 4 3
    { toFun := fun a => ![a.2.x0, a.2.x1, a.2.x2]
      map_add' := fun x y => by funext k; fin_cases k <;> rfl
      map_smul' := fun c x => by funext k; fin_cases k <;> rfl }
    (fun f => (0, ⟨0, 0, 0, 0, f 0, f 1, f 2, 0, 0, 0, 0, 0, 0⟩))
    (fun f => ⟨(0, ⟨0, 0, 0, 0, f 0, f 1, f 2, 0, 0, 0, 0, 0, 0⟩), by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def]⟩)
    (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def])
    (fun f => by funext k; fin_cases k <;> rfl)

private lemma peirce_44 : Module.finrank ℚ (peirceBlock 4 4) = 5 :=
  peirce_finrank_eq 4 4
    { toFun := fun a => ![a.2.ev, a.2.sv, a.2.l0, a.2.l1, a.2.l2]
      map_add' := fun x y => by funext k; fin_cases k <;> rfl
      map_smul' := fun c x => by funext k; fin_cases k <;> rfl }
    (fun f => (0, ⟨0, f 0, 0, f 1, 0, 0, 0, 0, 0, 0, f 2, f 3, f 4⟩))
    (fun f => ⟨(0, ⟨0, f 0, 0, f 1, 0, 0, 0, 0, 0, 0, f 2, f 3, f 4⟩), by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def]⟩)
    (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def])
    (fun f => by funext k; fin_cases k <;> rfl)

private def cartanMat : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => 1 | 1, 0 => 1 | 1, 1 => 1 | 2, 1 => 1 | 2, 2 => 1
    | 3, 3 => 2 | 3, 4 => 3 | 4, 3 => 3 | 4, 4 => 5 | _, _ => 0

private lemma det_cartanMat : cartanMat.det = 1 := by
  have h1 : cartanMat.det = (cartanMat.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
    simp [cartanMat]
  have h2 : (cartanMat.submatrix Fin.succ Fin.succ).det =
      ((cartanMat.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
    simp [cartanMat]
  have h3 : ((cartanMat.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det =
      (((cartanMat.submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_three]
    simp [cartanMat]
  rw [h1, h2, h3, Matrix.det_fin_two]
  simp [cartanMat]

lemma cartanDet_eq_one : OMA.S_mo_332531.cartanDet ℚ A e = 1 := by
  have hmat :
      (Matrix.of fun i j : Fin 5 => (Module.finrank ℚ (peirceBlock i j) : ℤ)) = cartanMat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, cartanMat]
    · change (Module.finrank ℚ (peirceBlock 0 0) : ℤ) = 1; exact_mod_cast peirce_00
    · change (Module.finrank ℚ (peirceBlock 0 1) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 0 1 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 0 2) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 0 2 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 0 3) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 0 3 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 0 4) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 0 4 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 1 0) : ℤ) = 1; exact_mod_cast peirce_10
    · change (Module.finrank ℚ (peirceBlock 1 1) : ℤ) = 1; exact_mod_cast peirce_11
    · change (Module.finrank ℚ (peirceBlock 1 2) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 1 2 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 1 3) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 1 3 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 1 4) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 1 4 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 2 0) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 2 0 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 2 1) : ℤ) = 1; exact_mod_cast peirce_21
    · change (Module.finrank ℚ (peirceBlock 2 2) : ℤ) = 1; exact_mod_cast peirce_22
    · change (Module.finrank ℚ (peirceBlock 2 3) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 2 3 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 2 4) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 2 4 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 3 0) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 3 0 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 3 1) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 3 1 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 3 2) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 3 2 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 3 3) : ℤ) = 2; exact_mod_cast peirce_33
    · change (Module.finrank ℚ (peirceBlock 3 4) : ℤ) = 3; exact_mod_cast peirce_34
    · change (Module.finrank ℚ (peirceBlock 4 0) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 4 0 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 4 1) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 4 1 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 4 2) : ℤ) = 0; exact_mod_cast peirce_finrank_zero 4 2 (fun a => by apply Prod.ext <;> (first | apply L2.ext | apply BAlg.ext) <;> simp [e, L2.mul_def, BAlg.mul_def, L2.zero_def, BAlg.zero_def])
    · change (Module.finrank ℚ (peirceBlock 4 3) : ℤ) = 3; exact_mod_cast peirce_43
    · change (Module.finrank ℚ (peirceBlock 4 4) : ℤ) = 5; exact_mod_cast peirce_44
  change Matrix.det (Matrix.of fun i j : Fin 5 => (Module.finrank ℚ (peirceBlock i j) : ℤ)) = 1
  rw [hmat, det_cartanMat]

/-! ### 4. Coinduced injective module and explicit summands -/

structure Coind where
  fn : A →ₗ[ℚ] ℚ

private lemma Coind.ext {f g : Coind} (h : f.fn = g.fn) : f = g := by
  cases f; cases g; congr

instance : AddCommGroup Coind where
  add f g := ⟨f.fn + g.fn⟩
  zero := ⟨0⟩
  neg f := ⟨-f.fn⟩
  sub f g := ⟨f.fn - g.fn⟩
  nsmul n f := ⟨n • f.fn⟩
  zsmul n f := ⟨n • f.fn⟩
  add_assoc a b c := Coind.ext (add_assoc a.fn b.fn c.fn)
  zero_add a := Coind.ext (zero_add a.fn)
  add_zero a := Coind.ext (add_zero a.fn)
  neg_add_cancel a := Coind.ext (neg_add_cancel a.fn)
  add_comm a b := Coind.ext (add_comm a.fn b.fn)
  sub_eq_add_neg a b := Coind.ext (sub_eq_add_neg a.fn b.fn)
  nsmul_zero a := Coind.ext (zero_nsmul a.fn)
  nsmul_succ n a := Coind.ext (succ_nsmul a.fn n)
  zsmul_zero' a := Coind.ext (zero_zsmul a.fn)
  zsmul_succ' n a := Coind.ext (SubNegMonoid.zsmul_succ' n a.fn)
  zsmul_neg' n a := Coind.ext (SubNegMonoid.zsmul_neg' n a.fn)

instance : Module A Coind where
  smul a f := ⟨f.fn.comp (LinearMap.mulRight ℚ a)⟩
  one_smul f := Coind.ext (LinearMap.ext fun b => by change f.fn (b * 1) = f.fn b; rw [mul_one])
  mul_smul a b f := Coind.ext (LinearMap.ext fun x => by change f.fn (x * (a * b)) = f.fn ((x * a) * b); rw [mul_assoc])
  smul_zero a := Coind.ext (LinearMap.ext fun _ => rfl)
  smul_add a f g := Coind.ext (LinearMap.ext fun _ => rfl)
  add_smul a b f := Coind.ext (LinearMap.ext fun x => by change f.fn (x * (a + b)) = f.fn (x * a) + f.fn (x * b); rw [mul_add, map_add])
  zero_smul f := Coind.ext (LinearMap.ext fun x => by change f.fn (x * 0) = 0; rw [mul_zero, map_zero])

lemma coind_injective : Module.Injective A Coind where
  out X Y _ _ _ _ f hf g := by
    letI : Module ℚ X := Module.compHom X (algebraMap ℚ A)
    letI : Module ℚ Y := Module.compHom Y (algebraMap ℚ A)
    let fQ : X →ₗ[ℚ] Y :=
      { toFun := f
        map_add' := f.map_add
        map_smul' := fun c x => f.map_smul (algebraMap ℚ A c) x }
    let gQ : X →ₗ[ℚ] ℚ :=
      { toFun := fun x => (g x).fn 1
        map_add' := fun x y => by change (g (x + y)).fn 1 = (g x).fn 1 + (g y).fn 1; rw [g.map_add]; rfl
        map_smul' := fun c x => by
          change (g (algebraMap ℚ A c • x)).fn 1 = c * (g x).fn 1
          rw [g.map_smul]
          change (g x).fn (1 * algebraMap ℚ A c) = c * (g x).fn 1
          rw [one_mul, ← mul_one (algebraMap ℚ A c), ← Algebra.smul_def]
          rw [LinearMap.map_smul]; rfl }
    obtain ⟨r, hr⟩ := fQ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    let φ : Y →ₗ[ℚ] ℚ := gQ.comp r
    refine ⟨{
      toFun := fun y => ⟨{
        toFun := fun a => φ (a • y)
        map_add' := fun a b => by rw [add_smul, φ.map_add]
        map_smul' := fun c a => by
          change φ ((c • a) • y) = c * φ (a • y)
          rw [Algebra.smul_def, mul_smul]
          exact φ.map_smul c (a • y) }⟩
      map_add' := fun y₁ y₂ => Coind.ext (LinearMap.ext fun a => by
        change φ (a • (y₁ + y₂)) = φ (a • y₁) + φ (a • y₂)
        rw [smul_add, φ.map_add])
      map_smul' := fun a y => Coind.ext (LinearMap.ext fun b => by
        change φ (b • (a • y)) = φ ((b * a) • y)
        rw [mul_smul]) }, fun x => ?_⟩
    apply Coind.ext
    apply LinearMap.ext
    intro a
    change φ (a • f x) = (g x).fn a
    rw [← f.map_smul a x]
    change gQ (r (fQ (a • x))) = (g x).fn a
    have hrx : r (fQ (a • x)) = a • x := by
      have := congrArg (fun t : X →ₗ[ℚ] X => t (a • x)) hr
      simpa using this
    rw [hrx]
    change (g (a • x)).fn 1 = (g x).fn a
    rw [g.map_smul a x]
    change (g x).fn (1 * a) = (g x).fn a
    rw [one_mul]

lemma injective_of_retract {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [inj : Module.Injective A N]
    (i : M →ₗ[A] N) (r : N →ₗ[A] M) (hir : ∀ m, r (i m) = m) :
    Module.Injective A M where
  out X Y _ _ _ _ f hf g := by
    obtain ⟨h, hh⟩ := inj.out f hf (i.comp g)
    refine ⟨r.comp h, fun x => ?_⟩
    change r (h (f x)) = g x
    rw [hh x]
    exact hir (g x)

lemma projective_of_retract {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module.Projective A N]
    (i : M →ₗ[A] N) (r : N →ₗ[A] M) (hir : ∀ m, r (i m) = m) :
    Module.Projective A M := by
  refine Module.Projective.of_lifting_property fun {E X} _ _ _ _ p g hp => ?_
  obtain ⟨h, hh⟩ := Module.projective_lifting_property p (g.comp r) hp
  refine ⟨h.comp i, ?_⟩
  ext m
  have := congrArg (fun t : N →ₗ[A] X => t (i m)) hh
  simpa [hir m] using this

structure P0 where
  c0 : ℚ
  c1 : ℚ

structure P1 where
  c1 : ℚ
  c2 : ℚ

structure P2 where
  c2 : ℚ

structure S0 where
  c0 : ℚ

structure S1 where
  c1 : ℚ

structure BMod where
  val : BAlg

structure Su where
  c : ℚ

private lemma P0.ext {x y : P0} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) : x = y := by cases x; cases y; congr
private lemma P1.ext {x y : P1} (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) : x = y := by cases x; cases y; congr
private lemma P2.ext {x y : P2} (h2 : x.c2 = y.c2) : x = y := by cases x; cases y; congr
private lemma S0.ext {x y : S0} (h0 : x.c0 = y.c0) : x = y := by cases x; cases y; congr
private lemma S1.ext {x y : S1} (h1 : x.c1 = y.c1) : x = y := by cases x; cases y; congr
private lemma BMod.ext {x y : BMod} (hv : x.val = y.val) : x = y := by cases x; cases y; congr
private lemma Su.ext {x y : Su} (hc : x.c = y.c) : x = y := by cases x; cases y; congr

instance : AddCommGroup P0 where
  add x y := ⟨x.c0 + y.c0, x.c1 + y.c1⟩; zero := ⟨0, 0⟩; neg x := ⟨-x.c0, -x.c1⟩
  sub x y := ⟨x.c0 - y.c0, x.c1 - y.c1⟩
  nsmul n x := ⟨n • x.c0, n • x.c1⟩; zsmul n x := ⟨n • x.c0, n • x.c1⟩
  add_assoc a b c := P0.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := P0.ext (zero_add _) (zero_add _)
  add_zero a := P0.ext (add_zero _) (add_zero _)
  neg_add_cancel a := P0.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := P0.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := P0.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero a := P0.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := P0.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := P0.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := P0.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := P0.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)

instance : Module A P0 where
  smul a x := ⟨a.1.e0 * x.c0, a.1.a01 * x.c0 + a.1.e1 * x.c1⟩
  one_smul x := P0.ext (by change (1 : L2).e0 * x.c0 = x.c0; simp [L2.one_def]) (by change (1 : L2).a01 * x.c0 + (1 : L2).e1 * x.c1 = x.c1; simp [L2.one_def])
  mul_smul a b x := P0.ext (by change (a.1 * b.1).e0 * x.c0 = a.1.e0 * (b.1.e0 * x.c0); simp [L2.mul_def]; ring) (by change (a.1 * b.1).a01 * x.c0 + (a.1 * b.1).e1 * x.c1 = a.1.a01 * (b.1.e0 * x.c0) + a.1.e1 * (b.1.a01 * x.c0 + b.1.e1 * x.c1); simp [L2.mul_def]; ring)
  smul_zero a := P0.ext (by change a.1.e0 * 0 = 0; simp) (by change a.1.a01 * 0 + a.1.e1 * 0 = 0; simp)
  smul_add a x y := P0.ext (by change a.1.e0 * (x.c0 + y.c0) = a.1.e0 * x.c0 + a.1.e0 * y.c0; ring) (by change a.1.a01 * (x.c0 + y.c0) + a.1.e1 * (x.c1 + y.c1) = (a.1.a01 * x.c0 + a.1.e1 * x.c1) + (a.1.a01 * y.c0 + a.1.e1 * y.c1); ring)
  add_smul a b x := P0.ext (by change (a.1 + b.1).e0 * x.c0 = a.1.e0 * x.c0 + b.1.e0 * x.c0; simp [L2.add_def]; ring) (by change (a.1 + b.1).a01 * x.c0 + (a.1 + b.1).e1 * x.c1 = (a.1.a01 * x.c0 + a.1.e1 * x.c1) + (b.1.a01 * x.c0 + b.1.e1 * x.c1); simp [L2.add_def]; ring)
  zero_smul x := P0.ext (by change (0 : L2).e0 * x.c0 = 0; simp [L2.zero_def]) (by change (0 : L2).a01 * x.c0 + (0 : L2).e1 * x.c1 = 0; simp [L2.zero_def])

instance : Module.Projective A P0 :=
  projective_of_retract (N := A)
    { toFun := fun x => (⟨x.c0, 0, 0, x.c1, 0⟩, 0)
      map_add' := fun x y => Prod.ext
        (L2.ext rfl (by simp [L2.add_def]) (by simp [L2.add_def]) rfl (by simp [L2.add_def]))
        (by apply BAlg.ext <;> simp [BAlg.zero_def, BAlg.add_def])
      map_smul' := fun a x => Prod.ext
        (L2.ext (by change a.1.e0 * x.c0 = a.1.e0 * x.c0; rfl)
          (by change (0 : ℚ) = a.1.e1 * 0; ring)
          (by change (0 : ℚ) = a.1.e2 * 0; ring)
          (by change a.1.a01 * x.c0 + a.1.e1 * x.c1 = a.1.e1 * x.c1 + a.1.a01 * x.c0; ring)
          (by change (0 : ℚ) = a.1.e2 * 0 + a.1.a12 * 0; ring))
        (by apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.zero_def]) }
    { toFun := fun a => ⟨a.1.e0, a.1.a01⟩
      map_add' := fun a b => P0.ext rfl rfl
      map_smul' := fun a b => P0.ext rfl (by change a.1.e1 * b.1.a01 + a.1.a01 * b.1.e0 = a.1.a01 * b.1.e0 + a.1.e1 * b.1.a01; ring) }
    (fun x => P0.ext rfl rfl)

instance : Module.Injective A P0 := by
  haveI := coind_injective
  refine injective_of_retract (N := Coind)
    { toFun := fun x => ⟨{
        toFun := fun a => x.c0 * a.1.a01 + x.c1 * a.1.e1
        map_add' := fun a b => by simp [Prod.fst_add, L2.add_def]; ring
        map_smul' := fun c a => by simp [Prod.smul_fst, L2.smul_def']; ring }⟩
      map_add' := fun x y => Coind.ext (LinearMap.ext fun a => by change (x.c0 + y.c0) * a.1.a01 + (x.c1 + y.c1) * a.1.e1 = (x.c0 * a.1.a01 + x.c1 * a.1.e1) + (y.c0 * a.1.a01 + y.c1 * a.1.e1); ring)
      map_smul' := fun b x => Coind.ext (LinearMap.ext fun a => by change (b.1.e0 * x.c0) * a.1.a01 + (b.1.a01 * x.c0 + b.1.e1 * x.c1) * a.1.e1 = x.c0 * (a.1 * b.1).a01 + x.c1 * (a.1 * b.1).e1; simp [L2.mul_def]; ring) }
    { toFun := fun f => ⟨f.fn (⟨0, 0, 0, 1, 0⟩, 0), f.fn (⟨0, 1, 0, 0, 0⟩, 0)⟩
      map_add' := fun f g => P0.ext rfl rfl
      map_smul' := fun b f => by
        apply P0.ext
        · change f.fn ((⟨0, 0, 0, 1, 0⟩, 0) * b) = b.1.e0 * f.fn (⟨0, 0, 0, 1, 0⟩, 0)
          have h1 : ((⟨0, 0, 0, 1, 0⟩, (0 : BAlg)) * b) = b.1.e0 • (⟨0, 0, 0, 1, 0⟩, (0 : BAlg)) := by
            apply Prod.ext
            · apply L2.ext <;> simp [L2.mul_def, L2.smul_def']
            · apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.smul_def', BAlg.zero_def]
          rw [h1, f.fn.map_smul]; rfl
        · change f.fn ((⟨0, 1, 0, 0, 0⟩, 0) * b) = b.1.a01 * f.fn (⟨0, 0, 0, 1, 0⟩, 0) + b.1.e1 * f.fn (⟨0, 1, 0, 0, 0⟩, 0)
          have h2 : ((⟨0, 1, 0, 0, 0⟩, (0 : BAlg)) * b) =
              b.1.a01 • (⟨0, 0, 0, 1, 0⟩, (0 : BAlg)) + b.1.e1 • (⟨0, 1, 0, 0, 0⟩, (0 : BAlg)) := by
            apply Prod.ext
            · apply L2.ext <;> simp [L2.mul_def, L2.add_def, L2.smul_def']
            · apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.add_def, BAlg.smul_def', BAlg.zero_def]
          rw [h2, f.fn.map_add, f.fn.map_smul, f.fn.map_smul]; rfl }
    (fun x => P0.ext (by simp) (by simp))

instance : AddCommGroup P1 where
  add x y := ⟨x.c1 + y.c1, x.c2 + y.c2⟩; zero := ⟨0, 0⟩; neg x := ⟨-x.c1, -x.c2⟩
  sub x y := ⟨x.c1 - y.c1, x.c2 - y.c2⟩
  nsmul n x := ⟨n • x.c1, n • x.c2⟩; zsmul n x := ⟨n • x.c1, n • x.c2⟩
  add_assoc a b c := P1.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := P1.ext (zero_add _) (zero_add _)
  add_zero a := P1.ext (add_zero _) (add_zero _)
  neg_add_cancel a := P1.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := P1.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg a b := P1.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero a := P1.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := P1.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := P1.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := P1.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := P1.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)

instance : Module A P1 where
  smul a x := ⟨a.1.e1 * x.c1, a.1.a12 * x.c1 + a.1.e2 * x.c2⟩
  one_smul x := P1.ext (by change (1 : L2).e1 * x.c1 = x.c1; simp [L2.one_def]) (by change (1 : L2).a12 * x.c1 + (1 : L2).e2 * x.c2 = x.c2; simp [L2.one_def])
  mul_smul a b x := P1.ext (by change (a.1 * b.1).e1 * x.c1 = a.1.e1 * (b.1.e1 * x.c1); simp [L2.mul_def]; ring) (by change (a.1 * b.1).a12 * x.c1 + (a.1 * b.1).e2 * x.c2 = a.1.a12 * (b.1.e1 * x.c1) + a.1.e2 * (b.1.a12 * x.c1 + b.1.e2 * x.c2); simp [L2.mul_def]; ring)
  smul_zero a := P1.ext (by change a.1.e1 * 0 = 0; simp) (by change a.1.a12 * 0 + a.1.e2 * 0 = 0; simp)
  smul_add a x y := P1.ext (by change a.1.e1 * (x.c1 + y.c1) = a.1.e1 * x.c1 + a.1.e1 * y.c1; ring) (by change a.1.a12 * (x.c1 + y.c1) + a.1.e2 * (x.c2 + y.c2) = (a.1.a12 * x.c1 + a.1.e2 * x.c2) + (a.1.a12 * y.c1 + a.1.e2 * y.c2); ring)
  add_smul a b x := P1.ext (by change (a.1 + b.1).e1 * x.c1 = a.1.e1 * x.c1 + b.1.e1 * x.c1; simp [L2.add_def]; ring) (by change (a.1 + b.1).a12 * x.c1 + (a.1 + b.1).e2 * x.c2 = (a.1.a12 * x.c1 + a.1.e2 * x.c2) + (b.1.a12 * x.c1 + b.1.e2 * x.c2); simp [L2.add_def]; ring)
  zero_smul x := P1.ext (by change (0 : L2).e1 * x.c1 = 0; simp [L2.zero_def]) (by change (0 : L2).a12 * x.c1 + (0 : L2).e2 * x.c2 = 0; simp [L2.zero_def])

instance : Module.Projective A P1 :=
  projective_of_retract (N := A)
    { toFun := fun x => (⟨0, x.c1, 0, 0, x.c2⟩, 0)
      map_add' := fun x y => Prod.ext
        (L2.ext (by simp [L2.add_def]) rfl (by simp [L2.add_def]) (by simp [L2.add_def]) rfl)
        (by apply BAlg.ext <;> simp [BAlg.zero_def, BAlg.add_def])
      map_smul' := fun a x => Prod.ext
        (L2.ext (by change (0 : ℚ) = a.1.e0 * 0; ring)
          (by change a.1.e1 * x.c1 = a.1.e1 * x.c1; rfl)
          (by change (0 : ℚ) = a.1.e2 * 0; ring)
          (by change (0 : ℚ) = a.1.e1 * 0 + a.1.a01 * 0; ring)
          (by change a.1.a12 * x.c1 + a.1.e2 * x.c2 = a.1.e2 * x.c2 + a.1.a12 * x.c1; ring))
        (by apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.zero_def]) }
    { toFun := fun a => ⟨a.1.e1, a.1.a12⟩
      map_add' := fun a b => P1.ext rfl rfl
      map_smul' := fun a b => P1.ext rfl (by change a.1.e2 * b.1.a12 + a.1.a12 * b.1.e1 = a.1.a12 * b.1.e1 + a.1.e2 * b.1.a12; ring) }
    (fun x => P1.ext rfl rfl)

instance : Module.Injective A P1 := by
  haveI := coind_injective
  refine injective_of_retract (N := Coind)
    { toFun := fun x => ⟨{
        toFun := fun a => x.c1 * a.1.a12 + x.c2 * a.1.e2
        map_add' := fun a b => by simp [Prod.fst_add, L2.add_def]; ring
        map_smul' := fun c a => by simp [Prod.smul_fst, L2.smul_def']; ring }⟩
      map_add' := fun x y => Coind.ext (LinearMap.ext fun a => by change (x.c1 + y.c1) * a.1.a12 + (x.c2 + y.c2) * a.1.e2 = (x.c1 * a.1.a12 + x.c2 * a.1.e2) + (y.c1 * a.1.a12 + y.c2 * a.1.e2); ring)
      map_smul' := fun b x => Coind.ext (LinearMap.ext fun a => by change (b.1.e1 * x.c1) * a.1.a12 + (b.1.a12 * x.c1 + b.1.e2 * x.c2) * a.1.e2 = x.c1 * (a.1 * b.1).a12 + x.c2 * (a.1 * b.1).e2; simp [L2.mul_def]; ring) }
    { toFun := fun f => ⟨f.fn (⟨0, 0, 0, 0, 1⟩, 0), f.fn (⟨0, 0, 1, 0, 0⟩, 0)⟩
      map_add' := fun f g => P1.ext rfl rfl
      map_smul' := fun b f => by
        apply P1.ext
        · change f.fn ((⟨0, 0, 0, 0, 1⟩, 0) * b) = b.1.e1 * f.fn (⟨0, 0, 0, 0, 1⟩, 0)
          have h1 : ((⟨0, 0, 0, 0, 1⟩, (0 : BAlg)) * b) = b.1.e1 • (⟨0, 0, 0, 0, 1⟩, (0 : BAlg)) := by
            apply Prod.ext
            · apply L2.ext <;> simp [L2.mul_def, L2.smul_def']
            · apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.smul_def', BAlg.zero_def]
          rw [h1, f.fn.map_smul]; rfl
        · change f.fn ((⟨0, 0, 1, 0, 0⟩, 0) * b) = b.1.a12 * f.fn (⟨0, 0, 0, 0, 1⟩, 0) + b.1.e2 * f.fn (⟨0, 0, 1, 0, 0⟩, 0)
          have h2 : ((⟨0, 0, 1, 0, 0⟩, (0 : BAlg)) * b) =
              b.1.a12 • (⟨0, 0, 0, 0, 1⟩, (0 : BAlg)) + b.1.e2 • (⟨0, 0, 1, 0, 0⟩, (0 : BAlg)) := by
            apply Prod.ext
            · apply L2.ext <;> simp [L2.mul_def, L2.add_def, L2.smul_def']
            · apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.add_def, BAlg.smul_def', BAlg.zero_def]
          rw [h2, f.fn.map_add, f.fn.map_smul, f.fn.map_smul]; rfl }
    (fun x => P1.ext (by simp) (by simp))

instance : AddCommGroup P2 where
  add x y := ⟨x.c2 + y.c2⟩; zero := ⟨0⟩; neg x := ⟨-x.c2⟩
  sub x y := ⟨x.c2 - y.c2⟩
  nsmul n x := ⟨n • x.c2⟩; zsmul n x := ⟨n • x.c2⟩
  add_assoc a b c := P2.ext (add_assoc _ _ _)
  zero_add a := P2.ext (zero_add _)
  add_zero a := P2.ext (add_zero _)
  neg_add_cancel a := P2.ext (neg_add_cancel _)
  add_comm a b := P2.ext (add_comm _ _)
  sub_eq_add_neg a b := P2.ext (sub_eq_add_neg _ _)
  nsmul_zero a := P2.ext (zero_nsmul _)
  nsmul_succ n a := P2.ext (succ_nsmul _ _)
  zsmul_zero' a := P2.ext (zero_zsmul _)
  zsmul_succ' n a := P2.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := P2.ext (SubNegMonoid.zsmul_neg' n _)

instance : Module A P2 where
  smul a x := ⟨a.1.e2 * x.c2⟩
  one_smul x := P2.ext (by change (1 : L2).e2 * x.c2 = x.c2; simp [L2.one_def])
  mul_smul a b x := P2.ext (by change (a.1 * b.1).e2 * x.c2 = a.1.e2 * (b.1.e2 * x.c2); simp [L2.mul_def]; ring)
  smul_zero a := P2.ext (by change a.1.e2 * 0 = 0; simp)
  smul_add a x y := P2.ext (by change a.1.e2 * (x.c2 + y.c2) = a.1.e2 * x.c2 + a.1.e2 * y.c2; ring)
  add_smul a b x := P2.ext (by change (a.1 + b.1).e2 * x.c2 = a.1.e2 * x.c2 + b.1.e2 * x.c2; simp [L2.add_def]; ring)
  zero_smul x := P2.ext (by change (0 : L2).e2 * x.c2 = 0; simp [L2.zero_def])

instance : Module.Projective A P2 :=
  projective_of_retract (N := A)
    { toFun := fun x => (⟨0, 0, x.c2, 0, 0⟩, 0)
      map_add' := fun x y => Prod.ext (by apply L2.ext <;> simp [L2.add_def]; rfl) (by apply BAlg.ext <;> simp [BAlg.zero_def, BAlg.add_def])
      map_smul' := fun a x => Prod.ext (by apply L2.ext <;> simp [L2.mul_def]; rfl) (by apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.zero_def]) }
    { toFun := fun a => ⟨a.1.e2⟩
      map_add' := fun a b => P2.ext rfl
      map_smul' := fun a b => P2.ext rfl }
    (fun x => P2.ext rfl)

instance : AddCommGroup S0 where
  add x y := ⟨x.c0 + y.c0⟩; zero := ⟨0⟩; neg x := ⟨-x.c0⟩
  sub x y := ⟨x.c0 - y.c0⟩
  nsmul n x := ⟨n • x.c0⟩; zsmul n x := ⟨n • x.c0⟩
  add_assoc a b c := S0.ext (add_assoc _ _ _)
  zero_add a := S0.ext (zero_add _)
  add_zero a := S0.ext (add_zero _)
  neg_add_cancel a := S0.ext (neg_add_cancel _)
  add_comm a b := S0.ext (add_comm _ _)
  sub_eq_add_neg a b := S0.ext (sub_eq_add_neg _ _)
  nsmul_zero a := S0.ext (zero_nsmul _)
  nsmul_succ n a := S0.ext (succ_nsmul _ _)
  zsmul_zero' a := S0.ext (zero_zsmul _)
  zsmul_succ' n a := S0.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := S0.ext (SubNegMonoid.zsmul_neg' n _)

instance : Module A S0 where
  smul a x := ⟨a.1.e0 * x.c0⟩
  one_smul x := S0.ext (by change (1 : L2).e0 * x.c0 = x.c0; simp [L2.one_def])
  mul_smul a b x := S0.ext (by change (a.1 * b.1).e0 * x.c0 = a.1.e0 * (b.1.e0 * x.c0); simp [L2.mul_def]; ring)
  smul_zero a := S0.ext (by change a.1.e0 * 0 = 0; simp)
  smul_add a x y := S0.ext (by change a.1.e0 * (x.c0 + y.c0) = a.1.e0 * x.c0 + a.1.e0 * y.c0; ring)
  add_smul a b x := S0.ext (by change (a.1 + b.1).e0 * x.c0 = a.1.e0 * x.c0 + b.1.e0 * x.c0; simp [L2.add_def]; ring)
  zero_smul x := S0.ext (by change (0 : L2).e0 * x.c0 = 0; simp [L2.zero_def])

instance : Module.Injective A S0 := by
  haveI := coind_injective
  refine injective_of_retract (N := Coind)
    { toFun := fun x => ⟨{
        toFun := fun a => x.c0 * a.1.e0
        map_add' := fun a b => by simp [Prod.fst_add, L2.add_def]; ring
        map_smul' := fun c a => by simp [Prod.smul_fst, L2.smul_def']; ring }⟩
      map_add' := fun x y => Coind.ext (LinearMap.ext fun a => by change (x.c0 + y.c0) * a.1.e0 = x.c0 * a.1.e0 + y.c0 * a.1.e0; ring)
      map_smul' := fun b x => Coind.ext (LinearMap.ext fun a => by change (b.1.e0 * x.c0) * a.1.e0 = x.c0 * (a.1 * b.1).e0; simp [L2.mul_def]; ring) }
    { toFun := fun f => ⟨f.fn (⟨1, 0, 0, 0, 0⟩, 0)⟩
      map_add' := fun f g => S0.ext rfl
      map_smul' := fun b f => by
        apply S0.ext
        change f.fn ((⟨1, 0, 0, 0, 0⟩, 0) * b) = b.1.e0 * f.fn (⟨1, 0, 0, 0, 0⟩, 0)
        have h1 : ((⟨1, 0, 0, 0, 0⟩, (0 : BAlg)) * b) = b.1.e0 • (⟨1, 0, 0, 0, 0⟩, (0 : BAlg)) := by
          apply Prod.ext
          · apply L2.ext <;> simp [L2.mul_def, L2.smul_def']
          · apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.smul_def', BAlg.zero_def]
        rw [h1, f.fn.map_smul]; rfl }
    (fun x => S0.ext (by simp))

instance : AddCommGroup S1 where
  add x y := ⟨x.c1 + y.c1⟩; zero := ⟨0⟩; neg x := ⟨-x.c1⟩
  sub x y := ⟨x.c1 - y.c1⟩
  nsmul n x := ⟨n • x.c1⟩; zsmul n x := ⟨n • x.c1⟩
  add_assoc a b c := S1.ext (add_assoc _ _ _)
  zero_add a := S1.ext (zero_add _)
  add_zero a := S1.ext (add_zero _)
  neg_add_cancel a := S1.ext (neg_add_cancel _)
  add_comm a b := S1.ext (add_comm _ _)
  sub_eq_add_neg a b := S1.ext (sub_eq_add_neg _ _)
  nsmul_zero a := S1.ext (zero_nsmul _)
  nsmul_succ n a := S1.ext (succ_nsmul _ _)
  zsmul_zero' a := S1.ext (zero_zsmul _)
  zsmul_succ' n a := S1.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := S1.ext (SubNegMonoid.zsmul_neg' n _)

instance : Module A S1 where
  smul a x := ⟨a.1.e1 * x.c1⟩
  one_smul x := S1.ext (by change (1 : L2).e1 * x.c1 = x.c1; simp [L2.one_def])
  mul_smul a b x := S1.ext (by change (a.1 * b.1).e1 * x.c1 = a.1.e1 * (b.1.e1 * x.c1); simp [L2.mul_def]; ring)
  smul_zero a := S1.ext (by change a.1.e1 * 0 = 0; simp)
  smul_add a x y := S1.ext (by change a.1.e1 * (x.c1 + y.c1) = a.1.e1 * x.c1 + a.1.e1 * y.c1; ring)
  add_smul a b x := S1.ext (by change (a.1 + b.1).e1 * x.c1 = a.1.e1 * x.c1 + b.1.e1 * x.c1; simp [L2.add_def]; ring)
  zero_smul x := S1.ext (by change (0 : L2).e1 * x.c1 = 0; simp [L2.zero_def])

instance : AddCommGroup BMod where
  add x y := ⟨x.val + y.val⟩; zero := ⟨0⟩; neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩; zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := BMod.ext (add_assoc _ _ _)
  zero_add a := BMod.ext (zero_add _)
  add_zero a := BMod.ext (add_zero _)
  neg_add_cancel a := BMod.ext (neg_add_cancel _)
  add_comm a b := BMod.ext (add_comm _ _)
  sub_eq_add_neg a b := BMod.ext (sub_eq_add_neg _ _)
  nsmul_zero a := BMod.ext (zero_nsmul _)
  nsmul_succ n a := BMod.ext (succ_nsmul _ _)
  zsmul_zero' a := BMod.ext (zero_zsmul _)
  zsmul_succ' n a := BMod.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := BMod.ext (SubNegMonoid.zsmul_neg' n _)

instance : Module A BMod where
  smul a x := ⟨a.2 * x.val⟩
  one_smul x := BMod.ext (one_mul _)
  mul_smul a b x := BMod.ext (mul_assoc _ _ _)
  smul_zero a := BMod.ext (mul_zero _)
  smul_add a x y := BMod.ext (mul_add _ _ _)
  add_smul a b x := BMod.ext (add_mul _ _ _)
  zero_smul x := BMod.ext (zero_mul _)

instance : Module.Projective A BMod :=
  projective_of_retract (N := A)
    { toFun := fun x => (0, x.val)
      map_add' := fun x y => Prod.ext (by simp) rfl
      map_smul' := fun a x => Prod.ext (by simp) rfl }
    { toFun := fun a => ⟨a.2⟩
      map_add' := fun a b => BMod.ext rfl
      map_smul' := fun a b => BMod.ext rfl }
    (fun x => BMod.ext rfl)

private def bTrace (b : BAlg) : ℚ := b.su + b.sv

private def basisB : Fin 13 → BAlg
  | 0 => ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  | 6 => ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  | 7 => ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
  | 8 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
  | 9 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
  | 10 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
  | 11 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
  | 12 => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

instance : Module.Injective A BMod := by
  haveI := coind_injective
  have hrep : ∀ b : BAlg, b =
      b.eu • basisB 0 + (b.ev • basisB 1 + (b.su • basisB 2 + (b.sv • basisB 3 +
      (b.x0 • basisB 4 + (b.x1 • basisB 5 + (b.x2 • basisB 6 + (b.y0 • basisB 7 +
      (b.y1 • basisB 8 + (b.y2 • basisB 9 + (b.l0 • basisB 10 + (b.l1 • basisB 11 +
      b.l2 • basisB 12))))))))))) := by
    intro b
    apply BAlg.ext <;> simp [basisB, BAlg.add_def, BAlg.smul_def']
  have htrace_add : ∀ u v : BAlg, bTrace (u + v) = bTrace u + bTrace v := by
    intro u v; simp [bTrace, BAlg.add_def]; ring
  have htrace_smul : ∀ (c : ℚ) (u : BAlg), bTrace (c • u) = c * bTrace u := by
    intro c u; simp [bTrace, BAlg.smul_def']; ring
  have hpair : ∀ (x : BAlg) (f : Coind),
      (∀ i : Fin 13, f.fn (0, basisB i) = bTrace (basisB i * x)) →
      ∀ b : BAlg, f.fn (0, b) = bTrace (b * x) := by
    intro x f hf b
    have step : ∀ (c : ℚ) (i : Fin 13) (u : BAlg),
        f.fn (0, u) = bTrace (u * x) →
        f.fn (0, c • basisB i + u) = bTrace ((c • basisB i + u) * x) := by
      intro c i u hu
      have hsplit : ((0 : L2), c • basisB i + u) = c • ((0 : L2), basisB i) + ((0 : L2), u) :=
        Prod.ext (by simp) rfl
      rw [hsplit, f.fn.map_add, f.fn.map_smul, hf i, hu, add_mul, htrace_add, Algebra.smul_mul_assoc, htrace_smul]; rfl
    rw [hrep b]
    iterate 12 apply step
    have hlast : ((0 : L2), b.l2 • basisB 12) = b.l2 • ((0 : L2), basisB 12) := Prod.ext (by simp) rfl
    rw [hlast, f.fn.map_smul, hf 12, Algebra.smul_mul_assoc, htrace_smul]; rfl
  let retFn : Coind → BMod := fun f =>
    ⟨⟨f.fn (0, basisB 2), f.fn (0, basisB 3), f.fn (0, basisB 0), f.fn (0, basisB 1),
      f.fn (0, basisB 7), f.fn (0, basisB 8), f.fn (0, basisB 9),
      f.fn (0, basisB 4), f.fn (0, basisB 5), f.fn (0, basisB 6),
      f.fn (0, basisB 10), f.fn (0, basisB 11), f.fn (0, basisB 12)⟩⟩
  refine injective_of_retract (N := Coind)
    { toFun := fun x => ⟨{
        toFun := fun a => bTrace (a.2 * x.val)
        map_add' := fun a b => by simp [bTrace, Prod.snd_add, BAlg.add_def, BAlg.mul_def]; ring
        map_smul' := fun c a => by simp [bTrace, Prod.smul_snd, BAlg.smul_def', BAlg.mul_def]; ring }⟩
      map_add' := fun x y => Coind.ext (LinearMap.ext fun a => by change bTrace (a.2 * (x.val + y.val)) = bTrace (a.2 * x.val) + bTrace (a.2 * y.val); simp [bTrace, BAlg.add_def, BAlg.mul_def]; ring)
      map_smul' := fun c x => Coind.ext (LinearMap.ext fun a => by change bTrace (a.2 * (c.2 * x.val)) = bTrace ((a.2 * c.2) * x.val); rw [mul_assoc]) }
    { toFun := retFn
      map_add' := fun f g => BMod.ext (by apply BAlg.ext <;> rfl)
      map_smul' := fun a f => by
        apply BMod.ext
        have htr : ∀ (i : Fin 13), (a • f).fn (0, basisB i) = bTrace (basisB i * (a.2 * (retFn f).val)) := by
          intro i
          change f.fn ((0, basisB i) * a) = _
          have hmul : ((0 : L2), basisB i) * a = (0, basisB i * a.2) := Prod.ext (by simp) rfl
          rw [hmul, ← mul_assoc]
          exact hpair (retFn f).val f (fun j => by
            fin_cases j <;> simp [retFn, basisB, bTrace, BAlg.mul_def]) (basisB i * a.2)
        change (retFn (a • f)).val = a.2 * (retFn f).val
        apply BAlg.ext
        · change (a • f).fn (0, basisB 2) = _; rw [htr 2]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 3) = _; rw [htr 3]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 0) = _; rw [htr 0]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 1) = _; rw [htr 1]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 7) = _; rw [htr 7]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 8) = _; rw [htr 8]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 9) = _; rw [htr 9]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 4) = _; rw [htr 4]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 5) = _; rw [htr 5]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 6) = _; rw [htr 6]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 10) = _; rw [htr 10]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 11) = _; rw [htr 11]; simp [retFn, basisB, bTrace, BAlg.mul_def]
        · change (a • f).fn (0, basisB 12) = _; rw [htr 12]; simp [retFn, basisB, bTrace, BAlg.mul_def] }
    (fun x => BMod.ext (by apply BAlg.ext <;> simp [retFn, basisB, bTrace, BAlg.mul_def]))

instance : AddCommGroup Su where
  add x y := ⟨x.c + y.c⟩; zero := ⟨0⟩; neg x := ⟨-x.c⟩
  sub x y := ⟨x.c - y.c⟩
  nsmul n x := ⟨n • x.c⟩; zsmul n x := ⟨n • x.c⟩
  add_assoc a b c := Su.ext (add_assoc _ _ _)
  zero_add a := Su.ext (zero_add _)
  add_zero a := Su.ext (add_zero _)
  neg_add_cancel a := Su.ext (neg_add_cancel _)
  add_comm a b := Su.ext (add_comm _ _)
  sub_eq_add_neg a b := Su.ext (sub_eq_add_neg _ _)
  nsmul_zero a := Su.ext (zero_nsmul _)
  nsmul_succ n a := Su.ext (succ_nsmul _ _)
  zsmul_zero' a := Su.ext (zero_zsmul _)
  zsmul_succ' n a := Su.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := Su.ext (SubNegMonoid.zsmul_neg' n _)

instance : Module A Su where
  smul a x := ⟨a.2.eu * x.c⟩
  one_smul x := Su.ext (by change (1 : BAlg).eu * x.c = x.c; simp [BAlg.one_def])
  mul_smul a b x := Su.ext (by change (a.2 * b.2).eu * x.c = a.2.eu * (b.2.eu * x.c); simp [BAlg.mul_def]; ring)
  smul_zero a := Su.ext (by change a.2.eu * 0 = 0; simp)
  smul_add a x y := Su.ext (by change a.2.eu * (x.c + y.c) = a.2.eu * x.c + a.2.eu * y.c; ring)
  add_smul a b x := Su.ext (by change (a.2 + b.2).eu * x.c = a.2.eu * x.c + b.2.eu * x.c; simp [BAlg.add_def]; ring)
  zero_smul x := Su.ext (by change (0 : BAlg).eu * x.c = 0; simp [BAlg.zero_def])

instance : Module ℚ Su where
  smul c x := ⟨c * x.c⟩
  one_smul x := Su.ext (one_mul _)
  mul_smul a b x := Su.ext (mul_assoc _ _ _)
  smul_zero a := Su.ext (mul_zero _)
  smul_add a x y := Su.ext (mul_add _ _ _)
  add_smul a b x := Su.ext (add_mul _ _ _)
  zero_smul x := Su.ext (zero_mul _)

instance : IsScalarTower ℚ A Su where
  smul_assoc c a x := Su.ext (by
    change (c * a.2.eu) * x.c = c * (a.2.eu * x.c)
    ring)

instance : FiniteDimensional ℚ Su :=
  Module.Finite.equiv
    { toFun := fun c => ⟨c⟩
      invFun := fun x => x.c
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def equivProd : A ≃ₗ[A] (P0 × P1 × P2 × BMod) where
  toFun a := (⟨a.1.e0, a.1.a01⟩, ⟨a.1.e1, a.1.a12⟩, ⟨a.1.e2⟩, ⟨a.2⟩)
  invFun p := (⟨p.1.c0, p.2.1.c1, p.2.2.1.c2, p.1.c1, p.2.1.c2⟩, p.2.2.2.val)
  left_inv a := Prod.ext (by apply L2.ext <;> rfl) rfl
  right_inv p := by rcases p with ⟨⟨c0, c1⟩, ⟨d1, d2⟩, ⟨e2⟩, ⟨b⟩⟩; rfl
  map_add' _ _ := rfl
  map_smul' a b := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ rfl))
    · exact P0.ext (by change (a.1 * b.1).e0 = a.1.e0 * b.1.e0; simp [L2.mul_def])
        (by change (a.1 * b.1).a01 = a.1.a01 * b.1.e0 + a.1.e1 * b.1.a01; simp [L2.mul_def]; ring)
    · exact P1.ext (by change (a.1 * b.1).e1 = a.1.e1 * b.1.e1; simp [L2.mul_def])
        (by change (a.1 * b.1).a12 = a.1.a12 * b.1.e1 + a.1.e2 * b.1.a12; simp [L2.mul_def]; ring)
    · exact P2.ext (by change (a.1 * b.1).e2 = a.1.e2 * b.1.e2; simp [L2.mul_def])

/-! ### 5. Minimal Auslander-Gorenstein (`d = 2`) -/

private lemma mkShortExact {X Y Z : Type} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] [AddCommGroup Z] [Module A Z]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext x; exact hex.apply_apply_eq_zero x)).ShortExact :=
  { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr hex
    mono_f := (ModuleCat.mono_iff_injective _).mpr hf
    epi_g := (ModuleCat.epi_iff_surjective _).mpr hg }

private def f_P2_P1 : P2 →ₗ[A] P1 where
  toFun x := ⟨0, x.c2⟩
  map_add' _ _ := P1.ext (by change (0 : ℚ) = 0 + 0; ring) rfl
  map_smul' a x := P1.ext (by change (0 : ℚ) = a.1.e1 * 0; ring) (by change a.1.e2 * x.c2 = a.1.a12 * 0 + a.1.e2 * x.c2; ring)

private def g_P1_S1 : P1 →ₗ[A] S1 where
  toFun x := ⟨x.c1⟩
  map_add' _ _ := S1.ext rfl
  map_smul' _ _ := S1.ext rfl

private def f_S1_P0 : S1 →ₗ[A] P0 where
  toFun x := ⟨0, x.c1⟩
  map_add' _ _ := P0.ext (by change (0 : ℚ) = 0 + 0; ring) rfl
  map_smul' a x := P0.ext (by change (0 : ℚ) = a.1.e0 * 0; ring) (by change a.1.e1 * x.c1 = a.1.a01 * 0 + a.1.e1 * x.c1; ring)

private def g_P0_S0 : P0 →ₗ[A] S0 where
  toFun x := ⟨x.c0⟩
  map_add' _ _ := S0.ext rfl
  map_smul' _ _ := S0.ext rfl

private lemma ses1_shortExact :
    (ShortComplex.mk (ModuleCat.ofHom f_P2_P1) (ModuleCat.ofHom g_P1_S1) (by
      ext x; rfl)).ShortExact :=
  mkShortExact f_P2_P1 g_P1_S1
    (fun x y h => P2.ext (congrArg P1.c2 h))
    (fun y => ⟨⟨y.c1, 0⟩, S1.ext rfl⟩)
    (fun y => by
      constructor
      · intro h; exact ⟨⟨y.c2⟩, P1.ext (congrArg S1.c1 h).symm rfl⟩
      · rintro ⟨x, rfl⟩; exact S1.ext rfl)

private lemma ses2_shortExact :
    (ShortComplex.mk (ModuleCat.ofHom f_S1_P0) (ModuleCat.ofHom g_P0_S0) (by
      ext x; rfl)).ShortExact :=
  mkShortExact f_S1_P0 g_P0_S0
    (fun x y h => S1.ext (congrArg P0.c1 h))
    (fun y => ⟨⟨y.c0, 0⟩, S0.ext rfl⟩)
    (fun y => by
      constructor
      · intro h; exact ⟨⟨y.c1⟩, P0.ext (congrArg S0.c0 h).symm rfl⟩
      · rintro ⟨x, rfl⟩; exact S0.ext rfl)

private lemma injective_prod {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [hM : Module.Injective A M] [hN : Module.Injective A N] :
    Module.Injective A (M × N) where
  out X Y _ _ _ _ f hf g := by
    obtain ⟨g1, hg1⟩ := hM.out f hf ((LinearMap.fst A M N).comp g)
    obtain ⟨g2, hg2⟩ := hN.out f hf ((LinearMap.snd A M N).comp g)
    exact ⟨g1.prod g2, fun x => Prod.ext (hg1 x) (hg2 x)⟩

private lemma projective_prod {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Module.Projective A M] [Module.Projective A N] :
    Module.Projective A (M × N) := by
  refine Module.Projective.of_lifting_property fun {E X} _ _ _ _ p g hp => ?_
  obtain ⟨h1, hh1⟩ := Module.projective_lifting_property p (g.comp (LinearMap.inl A M N)) hp
  obtain ⟨h2, hh2⟩ := Module.projective_lifting_property p (g.comp (LinearMap.inr A M N)) hp
  refine ⟨h1.coprod h2, LinearMap.ext fun ⟨m, n⟩ => ?_⟩
  have e1 := congrArg (fun t : M →ₗ[A] X => t m) hh1
  have e2 := congrArg (fun t : N →ₗ[A] X => t n) hh2
  change p (h1 m + h2 n) = g (m, n)
  have hsplit : (m, n) = (m, 0) + (0, n) := by ext <;> simp
  rw [map_add, hsplit, map_add]
  exact congrArg₂ (· + ·) e1 e2

lemma domDimGE_two : OMA.S_mo_332531.DomDimGE A 2 := by
  let I0T : Type := P0 × P1 × P1 × BMod
  let I : ℕ → ModuleCat.{0} A
    | 0 => ModuleCat.of A I0T
    | 1 => ModuleCat.of A P0
    | _ => ModuleCat.of A P2
  let ι : A →ₗ[A] I 0 :=
    { toFun := fun a => (⟨a.1.e0, a.1.a01⟩, ⟨a.1.e1, a.1.a12⟩, ⟨0, a.1.e2⟩, ⟨a.2⟩)
      map_add' := fun _ _ => Prod.ext (P0.ext rfl rfl) (Prod.ext (P1.ext rfl rfl) (Prod.ext (P1.ext (by change (0 : ℚ) = 0 + 0; ring) rfl) (BMod.ext rfl)))
      map_smul' := fun a b => Prod.ext
        (P0.ext (by change (a.1 * b.1).e0 = a.1.e0 * b.1.e0; simp [L2.mul_def])
          (by change (a.1 * b.1).a01 = a.1.a01 * b.1.e0 + a.1.e1 * b.1.a01; simp [L2.mul_def]; ring))
        (Prod.ext
          (P1.ext (by change (a.1 * b.1).e1 = a.1.e1 * b.1.e1; simp [L2.mul_def])
            (by change (a.1 * b.1).a12 = a.1.a12 * b.1.e1 + a.1.e2 * b.1.a12; simp [L2.mul_def]; ring))
          (Prod.ext
            (P1.ext (by change (0 : ℚ) = a.1.e1 * 0; ring) (by change (a.1 * b.1).e2 = a.1.a12 * 0 + a.1.e2 * b.1.e2; simp [L2.mul_def]))
            (BMod.ext rfl))) }
  let d0 : I 0 →ₗ[A] I 1 :=
    { toFun := fun x => ⟨0, x.2.2.1.c1⟩
      map_add' := fun _ _ => P0.ext (by change (0 : ℚ) = 0 + 0; ring) rfl
      map_smul' := fun a x => P0.ext (by change (0 : ℚ) = a.1.e0 * 0; ring) (by change a.1.e1 * x.2.2.1.c1 = a.1.a01 * 0 + a.1.e1 * x.2.2.1.c1; ring) }
  let d : ∀ j : ℕ, I j →ₗ[A] I (j + 1)
    | 0 => d0
    | _ => 0
  refine ⟨I, d, ι, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    apply Prod.ext
    · apply L2.ext
      · exact congrArg (fun x : I0T => x.1.c0) hab
      · exact congrArg (fun x : I0T => x.2.1.c1) hab
      · exact congrArg (fun x : I0T => x.2.2.1.c2) hab
      · exact congrArg (fun x : I0T => x.1.c1) hab
      · exact congrArg (fun x : I0T => x.2.1.c2) hab
    · exact congrArg (fun x : I0T => x.2.2.2.val) hab
  · intro _ x
    constructor
    · intro hx
      have hc1 : x.2.2.1.c1 = 0 := congrArg P0.c1 hx
      refine ⟨(⟨x.1.c0, x.2.1.c1, x.2.2.1.c2, x.1.c1, x.2.1.c2⟩, x.2.2.2.val), ?_⟩
      exact Prod.ext (P0.ext rfl rfl) (Prod.ext (P1.ext rfl rfl) (Prod.ext (P1.ext hc1.symm rfl) (BMod.ext rfl)))
    · rintro ⟨a, rfl⟩
      exact P0.ext rfl rfl
  · intro j hj; omega
  · intro j hj
    match j with
    | 0 =>
      haveI := projective_prod (M := P1) (N := BMod)
      haveI := projective_prod (M := P1) (N := P1 × BMod)
      haveI := projective_prod (M := P0) (N := P1 × P1 × BMod)
      haveI := injective_prod (M := P1) (N := BMod)
      haveI := injective_prod (M := P1) (N := P1 × BMod)
      haveI := injective_prod (M := P0) (N := P1 × P1 × BMod)
      change Module.Projective A I0T ∧ Module.Injective A I0T
      exact ⟨inferInstance, inferInstance⟩
    | 1 =>
      change Module.Projective A P0 ∧ Module.Injective A P0
      exact ⟨inferInstance, inferInstance⟩
    | n + 2 => omega

private lemma hasInjDimLT_prod {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (n : ℕ)
    (hM : HasInjectiveDimensionLT (ModuleCat.of A M) n)
    (hN : HasInjectiveDimensionLT (ModuleCat.of A N) n) :
    HasInjectiveDimensionLT (ModuleCat.of A (M × N)) n := by
  have hS : (ShortComplex.mk
      (ModuleCat.ofHom (LinearMap.inl A M N))
      (ModuleCat.ofHom (LinearMap.snd A M N))
      (by ext m; rfl)).ShortExact :=
    mkShortExact (LinearMap.inl A M N) (LinearMap.snd A M N)
      (fun m1 m2 h => congrArg Prod.fst h)
      (fun n => ⟨(0, n), rfl⟩)
      (fun ⟨m, n⟩ => ⟨fun hn => ⟨m, Prod.ext rfl hn.symm⟩, fun ⟨m', hm'⟩ => (congrArg Prod.snd hm').symm⟩)
  exact hS.hasInjectiveDimensionLT_X₂ n hM hN

lemma injDimLE_two : OMA.S_mo_332531.InjDimLE A 2 := by
  haveI : CategoryTheory.Injective (ModuleCat.of A S0) := Module.injective_object_of_injective_module A S0
  haveI : CategoryTheory.Injective (ModuleCat.of A P0) := Module.injective_object_of_injective_module A P0
  haveI : CategoryTheory.Injective (ModuleCat.of A P1) := Module.injective_object_of_injective_module A P1
  haveI : CategoryTheory.Injective (ModuleCat.of A BMod) := Module.injective_object_of_injective_module A BMod
  have hS1 : HasInjectiveDimensionLT (ModuleCat.of A S1) 2 :=
    ses2_shortExact.hasInjectiveDimensionLT_X₁ 1 inferInstance inferInstance
  have hP2 : HasInjectiveDimensionLT (ModuleCat.of A P2) 3 :=
    ses1_shortExact.hasInjectiveDimensionLT_X₁ 2 hS1 inferInstance
  have hB : HasInjectiveDimensionLT (ModuleCat.of A BMod) 3 :=
    hasInjectiveDimensionLT_of_ge (ModuleCat.of A BMod) 1 3 (by omega)
  have hP1 : HasInjectiveDimensionLT (ModuleCat.of A P1) 3 :=
    hasInjectiveDimensionLT_of_ge (ModuleCat.of A P1) 1 3 (by omega)
  have hP0 : HasInjectiveDimensionLT (ModuleCat.of A P0) 3 :=
    hasInjectiveDimensionLT_of_ge (ModuleCat.of A P0) 1 3 (by omega)
  have hProd : HasInjectiveDimensionLT (ModuleCat.of A (P0 × P1 × P2 × BMod)) 3 :=
    hasInjDimLT_prod 3 hP0 (hasInjDimLT_prod 3 hP1 (hasInjDimLT_prod 3 hP2 hB))
  have hA : HasInjectiveDimensionLT (ModuleCat.of A A) 3 :=
    hasInjectiveDimensionLT_of_iso (LinearEquiv.toModuleIso equivProd).symm 3
  intro X
  exact HasInjectiveDimensionLT.subsingleton (ModuleCat.of A A) 3 3 le_rfl X

lemma hom_S0_zero_of_A (f : S0 →ₗ[A] A) : f = 0 := by
  have he : ((⟨1, 0, 0, 0, 0⟩, (0 : BAlg)) : A) • (⟨1⟩ : S0) = ⟨1⟩ := S0.ext (by change (1 : ℚ) * 1 = 1; ring)
  have h1 := f.map_smul ((⟨1, 0, 0, 0, 0⟩, (0 : BAlg)) : A) ⟨1⟩
  rw [he] at h1
  set a := f ⟨1⟩
  have hmul : (⟨1, 0, 0, 0, 0⟩, (0 : BAlg)) * a = a := h1.symm
  have he1 : a.1.e1 = 0 := by simpa [L2.mul_def] using (congrArg (fun x : A => x.1.e1) hmul).symm
  have he2 : a.1.e2 = 0 := by simpa [L2.mul_def] using (congrArg (fun x : A => x.1.e2) hmul).symm
  have ha01 : a.1.a01 = 0 := by simpa [L2.mul_def] using (congrArg (fun x : A => x.1.a01) hmul).symm
  have ha12 : a.1.a12 = 0 := by simpa [L2.mul_def] using (congrArg (fun x : A => x.1.a12) hmul).symm
  have hb : a.2 = 0 := by
    have := congrArg Prod.snd hmul
    simpa using this.symm
  have hzero : ((⟨0, 0, 0, 1, 0⟩, (0 : BAlg)) : A) • (⟨1⟩ : S0) = 0 := S0.ext (by change (0 : ℚ) * 1 = 0; ring)
  have h2 := f.map_smul ((⟨0, 0, 0, 1, 0⟩, (0 : BAlg)) : A) ⟨1⟩
  rw [hzero, map_zero] at h2
  have he0 : a.1.e0 = 0 := by
    have := congrArg (fun x : A => x.1.a01) h2
    simpa [L2.mul_def, L2.zero_def] using this.symm
  have ha0 : a = 0 := Prod.ext (L2.ext he0 he1 he2 ha01 ha12) hb
  apply LinearMap.ext
  intro x
  have hx : x = ((⟨x.c0, 0, 0, 0, 0⟩, (0 : BAlg)) : A) • (⟨1⟩ : S0) :=
    S0.ext (by change x.c0 = x.c0 * 1; ring)
  rw [hx, f.map_smul, show f ⟨1⟩ = a from rfl, ha0, smul_zero]; rfl

lemma hom_S0_zero_of_projective (P : ModuleCat.{0} A) [Module.Projective A P]
    (f : S0 →ₗ[A] P) : f = 0 := by
  let p : (P →₀ A) →ₗ[A] P := Finsupp.linearCombination A (id : P → P)
  have hps : Function.Surjective p := fun y => ⟨Finsupp.single y 1, by simp [p]⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hps
  ext x
  have hx : s (f x) = 0 := by
    apply Finsupp.ext
    intro i
    let ev : (P →₀ A) →ₗ[A] A := Finsupp.lapply i
    have hz : ev.comp (s.comp f) = 0 := hom_S0_zero_of_A _
    exact congrArg (fun t : S0 →ₗ[A] A => t x) hz
  have hsf : p (s (f x)) = f x := congrArg (fun t : P →ₗ[A] P => t (f x)) hs
  simpa [hx] using hsf.symm

lemma ext2_S0_A_not_subsingleton :
    ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of A S0) (ModuleCat.of A A) 2) := by
  haveI : CategoryTheory.Injective (ModuleCat.of A P1) := Module.injective_object_of_injective_module A P1
  haveI : CategoryTheory.Projective (ModuleCat.of A P0) := ModuleCat.projective_of_categoryTheory_projective _
  let idS0 : Abelian.Ext.{0} (ModuleCat.of A S0) (ModuleCat.of A S0) 0 :=
    Abelian.Ext.mk₀ (𝟙 (ModuleCat.of A S0))
  have hid_ne : idS0 ≠ 0 := by
    intro h0
    have h1 : 𝟙 (ModuleCat.of A S0) = 0 := (Abelian.Ext.mk₀_eq_zero_iff _).mp h0
    have h2 := congrArg (fun t : ModuleCat.of A S0 ⟶ ModuleCat.of A S0 => (t ⟨1⟩).c0) h1
    change (1 : ℚ) = 0 at h2
    exact one_ne_zero h2
  let e1 : Abelian.Ext.{0} (ModuleCat.of A S0) (ModuleCat.of A S1) 1 :=
    idS0.comp ses2_shortExact.extClass (zero_add 1)
  have he1_ne : e1 ≠ 0 := by
    intro h0
    obtain ⟨x2, hx2⟩ := Abelian.Ext.covariant_sequence_exact₃ _ ses2_shortExact idS0 (zero_add 1) h0
    obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective x2
    have hg0 : g = 0 := by
      have : g.hom = 0 := hom_S0_zero_of_projective (ModuleCat.of A P0) g.hom
      exact ModuleCat.hom_ext this
    rw [hg0, map_zero, Abelian.Ext.zero_comp] at hx2
    exact hid_ne hx2.symm
  let e2 : Abelian.Ext.{0} (ModuleCat.of A S0) (ModuleCat.of A P2) 2 :=
    e1.comp ses1_shortExact.extClass rfl
  have he2_ne : e2 ≠ 0 := by
    intro h0
    obtain ⟨y2, hy2⟩ := Abelian.Ext.covariant_sequence_exact₃ _ ses1_shortExact e1 rfl h0
    have hy0 : y2 = 0 := Abelian.Ext.eq_zero_of_injective y2
    rw [hy0, Abelian.Ext.zero_comp] at hy2
    exact he1_ne hy2.symm
  let iP2 : ModuleCat.of A P2 ⟶ ModuleCat.of A A :=
    ModuleCat.ofHom
      { toFun := fun x => (⟨0, 0, x.c2, 0, 0⟩, 0)
        map_add' := fun x y => Prod.ext
          (L2.ext (by simp [L2.add_def]) (by simp [L2.add_def]) rfl (by simp [L2.add_def]) (by simp [L2.add_def]))
          (by apply BAlg.ext <;> simp [BAlg.zero_def, BAlg.add_def])
        map_smul' := fun a x => Prod.ext
          (L2.ext (by simp [L2.mul_def]) (by simp [L2.mul_def]) (by change a.1.e2 * x.c2 = a.1.e2 * x.c2; rfl) (by simp [L2.mul_def]) (by simp [L2.mul_def]))
          (by apply BAlg.ext <;> simp [BAlg.mul_def, BAlg.zero_def]) }
  let rP2 : ModuleCat.of A A ⟶ ModuleCat.of A P2 :=
    ModuleCat.ofHom
      { toFun := fun a => ⟨a.1.e2⟩
        map_add' := fun _ _ => P2.ext rfl
        map_smul' := fun _ _ => P2.ext rfl }
  have hir : iP2 ≫ rP2 = 𝟙 (ModuleCat.of A P2) := by
    ext x; exact P2.ext rfl
  intro hsub
  have he2A : e2.comp (Abelian.Ext.mk₀ iP2) (add_zero 2) = 0 := Subsingleton.elim _ _
  have hret := congrArg (fun z : Abelian.Ext.{0} (ModuleCat.of A S0) (ModuleCat.of A A) 2 =>
    z.comp (Abelian.Ext.mk₀ rP2) (add_zero 2)) he2A
  simp only [Abelian.Ext.zero_comp, Abelian.Ext.comp_assoc, Abelian.Ext.mk₀_comp_mk₀, hir,
    Abelian.Ext.comp_mk₀_id] at hret
  exact he2_ne hret

lemma not_injDimLE_one : ¬ OMA.S_mo_332531.InjDimLE A 1 := by
  intro h
  exact ext2_S0_A_not_subsingleton (h (ModuleCat.of A S0))

lemma not_domDimGE_three : ¬ OMA.S_mo_332531.DomDimGE A 3 := by
  rintro ⟨I, d, ι, hι, hex0, hex1, hpi⟩
  have ⟨hP0, hI0⟩ := hpi 0 (by omega)
  have ⟨hP1, hI1⟩ := hpi 1 (by omega)
  have ⟨hP2, hI2⟩ := hpi 2 (by omega)
  haveI : CategoryTheory.Injective (I 0) := Module.injective_object_of_injective_module A (I 0)
  haveI : CategoryTheory.Injective (I 1) := Module.injective_object_of_injective_module A (I 1)
  haveI : Module.Projective A (I 2) := hP2
  let K0 := LinearMap.range (d 0)
  let K1 := LinearMap.range (d 1)
  have hS0 : (ShortComplex.mk (ModuleCat.ofHom ι) (ModuleCat.ofHom (d 0).rangeRestrict) (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
      exact Subtype.ext ((hex0 (by omega) (ι a)).mpr ⟨a, rfl⟩))).ShortExact :=
    mkShortExact ι (d 0).rangeRestrict hι (d 0).surjective_rangeRestrict (fun x => by
      constructor
      · intro hx; exact (hex0 (by omega) x).mp (congrArg Subtype.val hx)
      · rintro ⟨a, rfl⟩; exact Subtype.ext ((hex0 (by omega) (ι a)).mpr ⟨a, rfl⟩))
  have hS1 : (ShortComplex.mk (ModuleCat.ofHom K0.subtype) (ModuleCat.ofHom (d 1).rangeRestrict) (by
      apply ModuleCat.hom_ext; apply LinearMap.ext; rintro ⟨_, x, rfl⟩
      exact Subtype.ext ((hex1 0 (by omega) (d 0 x)).mpr ⟨x, rfl⟩))).ShortExact :=
    mkShortExact K0.subtype (d 1).rangeRestrict Subtype.val_injective (d 1).surjective_rangeRestrict (fun y => by
      constructor
      · intro hy; obtain ⟨x, hx⟩ := (hex1 0 (by omega) y).mp (congrArg Subtype.val hy); exact ⟨⟨d 0 x, x, rfl⟩, hx⟩
      · rintro ⟨⟨_, x, rfl⟩, rfl⟩; exact Subtype.ext ((hex1 0 (by omega) (d 0 x)).mpr ⟨x, rfl⟩))
  apply ext2_S0_A_not_subsingleton
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx0 : x.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom ι)) (add_zero 2) = 0 :=
    Abelian.Ext.eq_zero_of_injective _
  obtain ⟨y, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS0 x hx0 rfl
  have hy0 : y.comp (Abelian.Ext.mk₀ (ModuleCat.ofHom K0.subtype)) (add_zero 1) = 0 :=
    Abelian.Ext.eq_zero_of_injective _
  obtain ⟨z, rfl⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS1 y hy0 rfl
  obtain ⟨g, rfl⟩ := Abelian.Ext.addEquiv₀.symm.surjective z
  have hg_zero : K1.subtype.comp g.hom = 0 := hom_S0_zero_of_projective (I 2) _
  have hg0 : g = 0 := ModuleCat.hom_ext (LinearMap.ext fun s => Subtype.ext (congrArg (fun t : S0 →ₗ[A] I 2 => t s) hg_zero))
  rw [hg0, map_zero, Abelian.Ext.zero_comp, Abelian.Ext.zero_comp]

lemma minAG : OMA.S_mo_332531.MinimalAuslanderGorenstein A :=
  ⟨2, le_rfl, domDimGE_two, not_domDimGE_three, injDimLE_two, not_injDimLE_one⟩

/-! ### 6. Infinite global dimension -/

lemma su_not_projective : ¬ Module.Projective A Su := by
  intro hp
  let p : BMod →ₗ[A] Su :=
    { toFun := fun b => ⟨b.val.eu⟩
      map_add' := fun _ _ => Su.ext rfl
      map_smul' := fun _ _ => Su.ext rfl }
  have hps : Function.Surjective p := fun x => ⟨⟨⟨x.c, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩, Su.ext rfl⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hps
  have heu : (s ⟨1⟩).val.eu = 1 := congrArg (fun t : Su →ₗ[A] Su => (t ⟨1⟩).c) hs
  let x0A : A := (0, ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩)
  have hx0 : x0A • (⟨1⟩ : Su) = 0 := Su.ext (by change (0 : ℚ) * 1 = 0; ring)
  have hsm := s.map_smul x0A ⟨1⟩
  rw [hx0, map_zero] at hsm
  have hcontra := congrArg (fun b : BMod => b.val.x0) hsm
  simp only [BAlg.mul_def, x0A, BAlg.zero_def] at hcontra
  change (0 : ℚ) = 0 * (s ⟨1⟩).val.x0 + 1 * (s ⟨1⟩).val.eu at hcontra
  linarith

private instance projective_fin_BMod (m : ℕ) : Module.Projective A (Fin m → BMod) :=
  projective_of_retract (N := Fin m →₀ A)
    { toFun := fun f => Finsupp.equivFunOnFinite.symm (fun j => ((0 : L2), (f j).val))
      map_add' := fun f g => Finsupp.ext fun j => Prod.ext (by simp) rfl
      map_smul' := fun a f => Finsupp.ext fun j => Prod.ext (by simp) rfl }
    { toFun := fun g j => ⟨(g j).2⟩
      map_add' := fun g h => funext fun j => BMod.ext rfl
      map_smul' := fun a g => funext fun j => BMod.ext rfl }
    (fun f => funext fun j => BMod.ext (by simp))

lemma finDim_BMod_syzygy (M : Type) [AddCommGroup M] [Module A M] [Module ℚ M]
    [IsScalarTower ℚ A M] [FiniteDimensional ℚ M]
    (hkill : ∀ m : M, ((1 : L2), (0 : BAlg)) • m = 0)
    (hnp : ¬ Module.Projective A M) :
    ∃ (k : ℕ) (p : (Fin k → BMod) →ₗ[A] M) (K : Type)
      (_ : AddCommGroup K) (_ : Module A K) (_ : Module ℚ K)
      (_ : IsScalarTower ℚ A K) (_ : FiniteDimensional ℚ K)
      (i : K →ₗ[A] (Fin k → BMod)),
      Function.Injective i ∧ Function.Surjective p ∧ Function.Exact i p ∧
      (∀ x : K, ((1 : L2), (0 : BAlg)) • x = 0) ∧ ¬ Module.Projective A K := by
  let bM := Module.finBasis ℚ M
  let k := Module.finrank ℚ M
  let p : (Fin k → BMod) →ₗ[A] M :=
    { toFun := fun f => ∑ j : Fin k, ((0 : L2), (f j).val) • bM j
      map_add' := fun f g => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_smul]
        congr 1
        exact Prod.ext (by simp) rfl
      map_smul' := fun a f => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
        congr 1
        exact Prod.ext (by simp) rfl }
  have hps : Function.Surjective p := by
    intro m
    let f : Fin k → BMod := fun j => ⟨algebraMap ℚ BAlg (bM.repr m j)⟩
    refine ⟨f, ?_⟩
    calc
      p f = ∑ j : Fin k, ((0 : L2), algebraMap ℚ BAlg (bM.repr m j)) • bM j := rfl
      _ = ∑ j : Fin k, (algebraMap ℚ A (bM.repr m j)) • bM j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdecomp : algebraMap ℚ A (bM.repr m j) =
            bM.repr m j • ((1 : L2), (0 : BAlg)) + ((0 : L2), algebraMap ℚ BAlg (bM.repr m j)) := by
          apply Prod.ext
          · apply L2.ext <;> simp [Algebra.algebraMap_eq_smul_one, L2.add_def, L2.smul_def', L2.zero_def, L2.one_def]
          · apply BAlg.ext <;> simp [Algebra.algebraMap_eq_smul_one, BAlg.add_def, BAlg.smul_def', BAlg.zero_def, BAlg.one_def]
        rw [hdecomp, add_smul, smul_assoc, hkill, smul_zero, zero_add]
      _ = ∑ j : Fin k, bM.repr m j • bM j := by
        refine Finset.sum_congr rfl fun j _ => by rw [← algebraMap_smul A]
      _ = m := bM.sum_repr m
  let Ksub : Submodule A (Fin k → BMod) := LinearMap.ker p
  letI : Module ℚ BMod :=
    { smul := fun c b => ⟨c • b.val⟩
      one_smul := fun b => BMod.ext (one_smul _ _)
      mul_smul := fun c d b => BMod.ext (mul_smul _ _ _)
      smul_zero := fun c => BMod.ext (smul_zero _)
      smul_add := fun c x y => BMod.ext (smul_add _ _ _)
      add_smul := fun c d x => BMod.ext (add_smul _ _ _)
      zero_smul := fun x => BMod.ext (zero_smul _ _) }
  letI : IsScalarTower ℚ A BMod := ⟨fun c a x => BMod.ext (smul_mul_assoc c a.2 x.val)⟩
  letI : FiniteDimensional ℚ BMod :=
    Module.Finite.equiv (bAlgEquiv.symm.trans
      { toFun := fun b => ⟨b⟩, invFun := fun x => x.val, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl })
  let KQ : Submodule ℚ (Fin k → BMod) := Ksub.restrictScalars ℚ
  haveI : FiniteDimensional ℚ Ksub := by
    change FiniteDimensional ℚ KQ; infer_instance
  have hkillK : ∀ x : Ksub, ((1 : L2), (0 : BAlg)) • x = 0 := by
    intro x
    apply Subtype.ext
    funext j
    exact BMod.ext (by change (0 : BAlg) * (x.1 j).val = 0; exact zero_mul _)
  have hproj_fin : ∀ m : ℕ, Module.Projective A (Fin m → BMod) := fun m => inferInstance
  have hinj_fin : ∀ m : ℕ, Module.Injective A (Fin m → BMod) := fun m =>
    { out := fun X Y _ _ _ _ f hf g => by
        choose h hh using fun j : Fin m =>
          (inferInstance : Module.Injective A BMod).out f hf ((LinearMap.proj j).comp g)
        exact ⟨LinearMap.pi h, fun x => funext fun j => hh j x⟩ }
  have hnpK : ¬ Module.Projective A Ksub := by
    intro hKp
    let bK := Module.finBasis ℚ Ksub
    let m := Module.finrank ℚ Ksub
    let q : (Fin m → BMod) →ₗ[A] Ksub :=
      { toFun := fun f => ∑ j : Fin m, ((0 : L2), (f j).val) • bK j
        map_add' := fun f g => by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← add_smul]; congr 1; exact Prod.ext (by simp) rfl
        map_smul' := fun a f => by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul]; congr 1; exact Prod.ext (by simp) rfl }
    have hqs : Function.Surjective q := by
      intro x
      refine ⟨fun j => ⟨algebraMap ℚ BAlg (bK.repr x j)⟩, ?_⟩
      calc
        q _ = ∑ j : Fin m, ((0 : L2), algebraMap ℚ BAlg (bK.repr x j)) • bK j := rfl
        _ = ∑ j : Fin m, (algebraMap ℚ A (bK.repr x j)) • bK j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hdecomp : algebraMap ℚ A (bK.repr x j) =
              bK.repr x j • ((1 : L2), (0 : BAlg)) + ((0 : L2), algebraMap ℚ BAlg (bK.repr x j)) := by
            apply Prod.ext
            · apply L2.ext <;> simp [Algebra.algebraMap_eq_smul_one, L2.add_def, L2.smul_def', L2.zero_def, L2.one_def]
            · apply BAlg.ext <;> simp [Algebra.algebraMap_eq_smul_one, BAlg.add_def, BAlg.smul_def', BAlg.zero_def, BAlg.one_def]
          rw [hdecomp, add_smul, smul_assoc, hkillK, smul_zero, zero_add]
        _ = ∑ j : Fin m, bK.repr x j • bK j := Finset.sum_congr rfl fun j _ => by rw [← algebraMap_smul A]
        _ = x := bK.sum_repr x
    obtain ⟨sq, hsq⟩ := Module.projective_lifting_property q LinearMap.id hqs
    haveI : Module.Injective A (Fin m → BMod) := hinj_fin m
    haveI : Module.Injective A Ksub := injective_of_retract sq q (fun x => congrArg (fun t : Ksub →ₗ[A] Ksub => t x) hsq)
    obtain ⟨r, hr⟩ := (inferInstance : Module.Injective A Ksub).out Ksub.subtype Subtype.val_injective LinearMap.id
    have hM_ret : ∃ (sM : M →ₗ[A] (Fin k → BMod)), ∀ m : M, p (sM m) = m := by
      have hsec : ∀ y : Fin k → BMod, p (y - Ksub.subtype (r y)) = p y := fun y => by
        rw [map_sub, show p (Ksub.subtype (r y)) = 0 from (r y).2, sub_zero]
      have hker : ∀ y ∈ LinearMap.ker p, y - Ksub.subtype (r y) = 0 := fun y hy => by
        have := hr ⟨y, hy⟩
        change r y = ⟨y, hy⟩ at this
        simp [this]
      let f' : (Fin k → BMod) →ₗ[A] (Fin k → BMod) := LinearMap.id - Ksub.subtype.comp r
      let sM : M →ₗ[A] (Fin k → BMod) :=
        { toFun := fun m => f' (Classical.choose (hps m))
          map_add' := fun m1 m2 => by
            have hdiff : Classical.choose (hps (m1 + m2)) - (Classical.choose (hps m1) + Classical.choose (hps m2)) ∈ LinearMap.ker p := by
              simp [LinearMap.mem_ker, Classical.choose_spec (hps _)]
            have hz : f' (Classical.choose (hps (m1 + m2))) - (f' (Classical.choose (hps m1)) + f' (Classical.choose (hps m2))) = 0 := by
              rw [← map_add, ← map_sub]
              exact hker _ hdiff
            exact sub_eq_zero.mp hz
          map_smul' := fun a m => by
            have hdiff : Classical.choose (hps (a • m)) - a • Classical.choose (hps m) ∈ LinearMap.ker p := by
              simp [LinearMap.mem_ker, Classical.choose_spec (hps _)]
            have hz : f' (Classical.choose (hps (a • m))) - a • f' (Classical.choose (hps m)) = 0 := by
              rw [← map_smul, ← map_sub]
              exact hker _ hdiff
            exact sub_eq_zero.mp hz }
      exact ⟨sM, fun m => by simpa [sM, f', hsec] using Classical.choose_spec (hps m)⟩
    obtain ⟨sM, hsM⟩ := hM_ret
    exact hnp (projective_of_retract sM p hsM)
  refine ⟨k, p, Ksub, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, Ksub.subtype,
    Subtype.val_injective, hps, ?_, hkillK, hnpK⟩
  intro y
  constructor
  · intro hy; exact ⟨⟨y, hy⟩, rfl⟩
  · rintro ⟨x, rfl⟩; exact x.2

lemma not_subsingleton_ext_of_finDim_BMod :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module A M] [Module ℚ M]
      [IsScalarTower ℚ A M] [FiniteDimensional ℚ M],
      (∀ m : M, ((1 : L2), (0 : BAlg)) • m = 0) →
      ¬ Module.Projective A M →
      ∃ N : ModuleCat.{0} A, ¬ Subsingleton (Abelian.Ext.{0} (ModuleCat.of A M) N (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _ _ _ _ hnp
    by_contra h
    push Not at h
    have hP : CategoryTheory.Projective (ModuleCat.of A M) :=
      CategoryTheory.projective_iff_subsingleton_ext_one.mpr (fun Y => h Y)
    exact hnp (ModuleCat.projective_of_module_projective (ModuleCat.of A M))
  | succ n ih =>
    intro M _ _ _ _ _ hkill hnp
    obtain ⟨k, p, K, _, _, _, _, _, i, hi, hp, hex, hkillK, hnpK⟩ := finDim_BMod_syzygy M hkill hnp
    obtain ⟨N, hN⟩ := ih K hkillK hnpK
    refine ⟨N, fun hsub => hN ?_⟩
    let hS := mkShortExact i p hi hp hex
    haveI : CategoryTheory.Projective (ModuleCat.of A (Fin k → BMod)) :=
      ModuleCat.projective_of_categoryTheory_projective _
    refine subsingleton_of_forall_eq 0 fun x => ?_
    have hzero : hS.extClass.comp x (by omega : 1 + (n + 1) = n + 2) = 0 := Subsingleton.elim _ _
    obtain ⟨y, rfl⟩ := Abelian.Ext.contravariant_sequence_exact₁ hS N x (by omega) hzero
    have hy0 : y = 0 := Abelian.Ext.eq_zero_of_projective y
    rw [hy0, Abelian.Ext.comp_zero]

lemma not_finiteGlobalDim : ¬ OMA.S_mo_332531.FiniteGlobalDim A := by
  rintro ⟨n, hn⟩
  obtain ⟨N, hN⟩ := not_subsingleton_ext_of_finDim_BMod n Su
    (fun x => Su.ext (by change (0 : ℚ) * x.c = 0; ring)) su_not_projective
  exact hN (hn (ModuleCat.of A Su) N)

end Mo332531

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_332531.main) := by
  intro h
  have hiff := h ℚ Mo332531.A 5 Mo332531.e Mo332531.isSplitBasic Mo332531.minAG
  exact Mo332531.not_finiteGlobalDim (hiff.mpr Mo332531.cartanDet_eq_one)
