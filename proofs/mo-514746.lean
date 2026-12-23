import OMAStatements.S_mo_514746

open OMA.S_mo_514746

namespace OMA.P_mo_514746

structure H (g : Type) where
  x : g
  a : ℂ
  b : ℂ
  y : g
  z : g

namespace H

section Instances

variable {g : Type} [LieRing g] [LieAlgebra ℂ g]

lemma ext_iff (u v : H g) :
    u = v ↔ u.x = v.x ∧ u.a = v.a ∧ u.b = v.b ∧ u.y = v.y ∧ u.z = v.z := by
  cases u; cases v; simp

lemma ext {u v : H g} (hx : u.x = v.x) (ha : u.a = v.a) (hb : u.b = v.b)
    (hy : u.y = v.y) (hz : u.z = v.z) : u = v :=
  (ext_iff u v).mpr ⟨hx, ha, hb, hy, hz⟩

instance : Zero (H g) := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Add (H g) := ⟨fun u v => ⟨u.x + v.x, u.a + v.a, u.b + v.b, u.y + v.y, u.z + v.z⟩⟩
instance : Neg (H g) := ⟨fun u => ⟨-u.x, -u.a, -u.b, -u.y, -u.z⟩⟩
instance : Sub (H g) := ⟨fun u v => ⟨u.x - v.x, u.a - v.a, u.b - v.b, u.y - v.y, u.z - v.z⟩⟩
instance : SMul ℂ (H g) := ⟨fun c u => ⟨c • u.x, c * u.a, c * u.b, c • u.y, c • u.z⟩⟩

@[simp] lemma zero_x : (0 : H g).x = 0 := rfl
@[simp] lemma zero_a : (0 : H g).a = 0 := rfl
@[simp] lemma zero_b : (0 : H g).b = 0 := rfl
@[simp] lemma zero_y : (0 : H g).y = 0 := rfl
@[simp] lemma zero_z : (0 : H g).z = 0 := rfl

@[simp] lemma add_x (u v : H g) : (u + v).x = u.x + v.x := rfl
@[simp] lemma add_a (u v : H g) : (u + v).a = u.a + v.a := rfl
@[simp] lemma add_b (u v : H g) : (u + v).b = u.b + v.b := rfl
@[simp] lemma add_y (u v : H g) : (u + v).y = u.y + v.y := rfl
@[simp] lemma add_z (u v : H g) : (u + v).z = u.z + v.z := rfl

@[simp] lemma neg_x (u : H g) : (-u).x = -u.x := rfl
@[simp] lemma neg_a (u : H g) : (-u).a = -u.a := rfl
@[simp] lemma neg_b (u : H g) : (-u).b = -u.b := rfl
@[simp] lemma neg_y (u : H g) : (-u).y = -u.y := rfl
@[simp] lemma neg_z (u : H g) : (-u).z = -u.z := rfl

@[simp] lemma sub_x (u v : H g) : (u - v).x = u.x - v.x := rfl
@[simp] lemma sub_a (u v : H g) : (u - v).a = u.a - v.a := rfl
@[simp] lemma sub_b (u v : H g) : (u - v).b = u.b - v.b := rfl
@[simp] lemma sub_y (u v : H g) : (u - v).y = u.y - v.y := rfl
@[simp] lemma sub_z (u v : H g) : (u - v).z = u.z - v.z := rfl

@[simp] lemma smul_x (c : ℂ) (u : H g) : (c • u).x = c • u.x := rfl
@[simp] lemma smul_a (c : ℂ) (u : H g) : (c • u).a = c * u.a := rfl
@[simp] lemma smul_b (c : ℂ) (u : H g) : (c • u).b = c * u.b := rfl
@[simp] lemma smul_y (c : ℂ) (u : H g) : (c • u).y = c • u.y := rfl
@[simp] lemma smul_z (c : ℂ) (u : H g) : (c • u).z = c • u.z := rfl

instance : AddCommGroup (H g) where
  add_assoc u v w := ext (add_assoc u.x v.x w.x) (add_assoc u.a v.a w.a) (add_assoc u.b v.b w.b)
    (add_assoc u.y v.y w.y) (add_assoc u.z v.z w.z)
  zero_add u := ext (zero_add u.x) (zero_add u.a) (zero_add u.b) (zero_add u.y) (zero_add u.z)
  add_zero u := ext (add_zero u.x) (add_zero u.a) (add_zero u.b) (add_zero u.y) (add_zero u.z)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := ext (neg_add_cancel u.x) (neg_add_cancel u.a) (neg_add_cancel u.b)
    (neg_add_cancel u.y) (neg_add_cancel u.z)
  add_comm u v := ext (add_comm u.x v.x) (add_comm u.a v.a) (add_comm u.b v.b)
    (add_comm u.y v.y) (add_comm u.z v.z)
  sub_eq_add_neg u v := ext (sub_eq_add_neg u.x v.x) (sub_eq_add_neg u.a v.a)
    (sub_eq_add_neg u.b v.b) (sub_eq_add_neg u.y v.y) (sub_eq_add_neg u.z v.z)

instance : Module ℂ (H g) where
  one_smul u := ext (one_smul ℂ u.x) (one_mul u.a) (one_mul u.b) (one_smul ℂ u.y) (one_smul ℂ u.z)
  mul_smul c d u := ext (mul_smul c d u.x) (mul_assoc c d u.a) (mul_assoc c d u.b)
    (mul_smul c d u.y) (mul_smul c d u.z)
  smul_zero c := ext (smul_zero c) (mul_zero c) (mul_zero c) (smul_zero c) (smul_zero c)
  smul_add c u v := ext (smul_add c u.x v.x) (mul_add c u.a v.a) (mul_add c u.b v.b)
    (smul_add c u.y v.y) (smul_add c u.z v.z)
  add_smul c d u := ext (add_smul c d u.x) (add_mul c d u.a) (add_mul c d u.b)
    (add_smul c d u.y) (add_smul c d u.z)
  zero_smul u := ext (zero_smul ℂ u.x) (zero_mul u.a) (zero_mul u.b)
    (zero_smul ℂ u.y) (zero_smul ℂ u.z)

instance : Bracket (H g) (H g) :=
  ⟨fun u v => ⟨0, 0, 0, ⁅u.x, v.x⁆ + u.a • v.x - v.a • u.x, u.b • v.x - v.b • u.x⟩⟩

@[simp] lemma lie_x (u v : H g) : ⁅u, v⁆.x = 0 := rfl
@[simp] lemma lie_a (u v : H g) : ⁅u, v⁆.a = 0 := rfl
@[simp] lemma lie_b (u v : H g) : ⁅u, v⁆.b = 0 := rfl
@[simp] lemma lie_y (u v : H g) : ⁅u, v⁆.y = ⁅u.x, v.x⁆ + u.a • v.x - v.a • u.x := rfl
@[simp] lemma lie_z (u v : H g) : ⁅u, v⁆.z = u.b • v.x - v.b • u.x := rfl

instance : LieRing (H g) where
  add_lie u v w := by
    apply ext <;> simp [add_lie, add_smul, smul_add] <;> abel
  lie_add u v w := by
    apply ext <;> simp [lie_add, add_smul, smul_add] <;> abel
  lie_self u := by
    apply ext <;> simp
  leibniz_lie u v w := by
    apply ext <;> simp

instance : LieAlgebra ℂ (H g) where
  lie_smul c u v := by
    apply ext
    · simp
    · simp
    · simp
    · simp only [lie_y, smul_x, smul_a, smul_y, lie_smul, smul_sub, smul_add, mul_smul]
      rw [smul_comm u.a c v.x, smul_comm c v.a u.x]
    · simp only [lie_z, smul_x, smul_b, smul_z, smul_sub, mul_smul]
      rw [smul_comm u.b c v.x, smul_comm c v.b u.x]

def equivProd (g : Type) [LieRing g] [LieAlgebra ℂ g] :
    H g ≃ₗ[ℂ] g × ℂ × ℂ × g × g where
  toFun u := (u.x, u.a, u.b, u.y, u.z)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩
  left_inv u := by cases u; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [FiniteDimensional ℂ g] : FiniteDimensional ℂ (H g) :=
  (equivProd g).symm.finiteDimensional

def inX (x : g) : H g := ⟨x, 0, 0, 0, 0⟩
def e1 : H g := ⟨0, 1, 0, 0, 0⟩
def e2 : H g := ⟨0, 0, 1, 0, 0⟩
def inY (y : g) : H g := ⟨0, 0, 0, y, 0⟩
def inZ (z : g) : H g := ⟨0, 0, 0, 0, z⟩

omit [LieAlgebra ℂ g] in
@[simp] lemma inX_x (x : g) : (inX x).x = x := rfl
omit [LieAlgebra ℂ g] in
@[simp] lemma inX_a (x : g) : (inX x).a = 0 := rfl
omit [LieAlgebra ℂ g] in
@[simp] lemma inX_b (x : g) : (inX x).b = 0 := rfl
omit [LieAlgebra ℂ g] in
@[simp] lemma e1_x : (e1 : H g).x = 0 := rfl
omit [LieAlgebra ℂ g] in
@[simp] lemma e1_a : (e1 : H g).a = 1 := rfl
omit [LieAlgebra ℂ g] in
@[simp] lemma e1_b : (e1 : H g).b = 0 := rfl
omit [LieAlgebra ℂ g] in
@[simp] lemma e2_x : (e2 : H g).x = 0 := rfl
omit [LieAlgebra ℂ g] in
@[simp] lemma e2_a : (e2 : H g).a = 0 := rfl
omit [LieAlgebra ℂ g] in
@[simp] lemma e2_b : (e2 : H g).b = 1 := rfl

lemma decomp (u : H g) :
    u = inX u.x + u.a • (e1 : H g) + u.b • (e2 : H g) + inY u.y + inZ u.z := by
  apply ext <;> simp [inX, e1, e2, inY, inZ]

@[simp] lemma lie_e1_e2 : ⁅(e1 : H g), (e2 : H g)⁆ = 0 := by
  apply ext <;> simp [e1, e2]

@[simp] lemma lie_e1_inX (x : g) : ⁅(e1 : H g), inX x⁆ = inY x := by
  apply ext <;> simp [e1, inX, inY]

@[simp] lemma lie_e2_inX (x : g) : ⁅(e2 : H g), inX x⁆ = inZ x := by
  apply ext <;> simp [e2, inX, inZ]

@[simp] lemma lie_inX_inX (x y : g) : ⁅inX x, inX y⁆ = inY ⁅x, y⁆ := by
  apply ext <;> simp [inX, inY]

lemma lcs_two_eq_bot : LieModule.lowerCentralSeries ℂ (H g) (H g) 2 = ⊥ := by
  have h1 : ∀ p ∈ LieModule.lowerCentralSeries ℂ (H g) (H g) 1,
      p.x = 0 ∧ p.a = 0 ∧ p.b = 0 := by
    intro p hp
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨u, -, v, -, rfl⟩
      simp
    · simp
    · intro u v _ _ hu hv
      simp [hu.1, hu.2.1, hu.2.2, hv.1, hv.2.1, hv.2.2]
    · intro c u _ hu
      simp [hu.1, hu.2.1, hu.2.2]
  rw [eq_bot_iff]
  intro p hp
  rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · rintro _ ⟨u, -, v, hv, rfl⟩
    have hv' := h1 v hv
    rw [LieSubmodule.mem_bot]
    apply ext <;> simp [hv'.1, hv'.2.1, hv'.2.2]
  · exact zero_mem _
  · intro u v _ _ hu hv
    exact add_mem hu hv
  · intro c u _ hu
    rw [LieSubmodule.mem_bot] at hu ⊢
    simp [hu]

lemma lcs_one_ne_bot [LieAlgebra.IsSimple ℂ g] :
    LieModule.lowerCentralSeries ℂ (H g) (H g) 1 ≠ ⊥ := by
  have hna : ¬ IsLieAbelian g := LieAlgebra.IsSimple.non_abelian ℂ
  have hnt : ∃ x : g, x ≠ 0 := by
    by_contra h
    push Not at h
    apply hna
    exact ⟨fun x y => by simp [h x, h y]⟩
  obtain ⟨x, hx⟩ := hnt
  intro hbot
  have hmem : ⁅(e1 : H g), inX x⁆ ∈ LieModule.lowerCentralSeries ℂ (H g) (H g) 1 := by
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  rw [hbot, LieSubmodule.mem_bot, lie_e1_inX] at hmem
  have : x = 0 := by simpa [inY] using congrArg H.y hmem
  exact hx this

end Instances

section SimpleFacts

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g]

lemma two_le_finrank : 2 ≤ Module.finrank ℂ g := by
  by_contra h
  have hle : Module.finrank ℂ g ≤ 1 := by omega
  have hab : IsLieAbelian g := by
    refine ⟨fun x y => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hspan : Submodule.span ℂ ({x} : Set g) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have h1 : Module.finrank ℂ (Submodule.span ℂ ({x} : Set g)) = 1 :=
          finrank_span_singleton hx
        have h2 : Module.finrank ℂ (Submodule.span ℂ ({x} : Set g)) ≤ Module.finrank ℂ g :=
          Submodule.finrank_le _
        omega
      have hy : y ∈ Submodule.span ℂ ({x} : Set g) := by
        rw [hspan]; exact Submodule.mem_top
      rw [Submodule.mem_span_singleton] at hy
      obtain ⟨c, rfl⟩ := hy
      simp
  exact LieAlgebra.IsSimple.non_abelian ℂ hab

lemma finrank_sub_one_ne_zero : ((Module.finrank ℂ g : ℂ) - 1) ≠ 0 := by
  have h2 : (2 : ℕ) ≤ Module.finrank ℂ g := two_le_finrank (g := g)
  have hne : (Module.finrank ℂ g : ℂ) ≠ 1 := by
    intro heq
    have : Module.finrank ℂ g = 1 := by exact_mod_cast heq
    omega
  exact sub_ne_zero.mpr hne

omit [FiniteDimensional ℂ g] in
lemma derivedSeries_one_eq_top : LieAlgebra.derivedSeries ℂ g 1 = ⊤ := by
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℂ) (L := g)
      (LieAlgebra.derivedSeries ℂ g 1) with hbot | htop
  · exfalso
    apply LieAlgebra.IsSimple.non_abelian (R := ℂ) (L := g)
    refine ⟨fun x y => ?_⟩
    have hmem : ⁅x, y⁆ ∈ LieAlgebra.derivedSeries ℂ g 1 := by
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieAlgebra.derivedSeriesOfIdeal_zero]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    rwa [hbot, LieSubmodule.mem_bot] at hmem
  · exact htop

lemma trace_ad_eq_zero (x : g) : LinearMap.trace ℂ g (LieAlgebra.ad ℂ g x) = 0 := by
  have hx : x ∈ (LieAlgebra.derivedSeries ℂ g 1 : Submodule ℂ g) := by
    rw [derivedSeries_one_eq_top]
    exact Submodule.mem_top
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨u, v, rfl⟩
    have had : LieAlgebra.ad ℂ g ⁅u, v⁆ = ⁅LieAlgebra.ad ℂ g u, LieAlgebra.ad ℂ g v⁆ := by
      ext w
      simp only [LieAlgebra.ad_apply, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply]
      rw [leibniz_lie u v w]
      abel
    rw [had]
    exact LinearMap.trace_lie _ _
  · simp
  · intro u v _ _ hu hv
    simp [map_add, hu, hv]
  · intro c u _ hu
    simp [map_smul, hu]

end SimpleFacts

section Derivations

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g]

instance : FiniteDimensional ℂ (LieDerivation ℂ (H g) (H g)) := by
  let f : LieDerivation ℂ (H g) (H g) →ₗ[ℂ] (H g →ₗ[ℂ] H g) :=
    { toFun := fun D => (D : H g →ₗ[ℂ] H g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := fun D1 D2 h => by
    ext v
    exact LinearMap.congr_fun h v
  exact FiniteDimensional.of_injective f hf

omit [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] in
lemma der_inY_xab (D : LieDerivation ℂ (H g) (H g)) (y : g) :
    (D (inY y)).x = 0 ∧ (D (inY y)).a = 0 ∧ (D (inY y)).b = 0 := by
  have h := D.apply_lie_eq_add (e1 : H g) (inX y)
  rw [lie_e1_inX] at h
  rw [h]
  simp

omit [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] in
lemma der_inZ_xab (D : LieDerivation ℂ (H g) (H g)) (z : g) :
    (D (inZ z)).x = 0 ∧ (D (inZ z)).a = 0 ∧ (D (inZ z)).b = 0 := by
  have h := D.apply_lie_eq_add (e2 : H g) (inX z)
  rw [lie_e2_inX] at h
  rw [h]
  simp

omit [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] in
lemma der_e1_e2_x (D : LieDerivation ℂ (H g) (H g)) :
    (D (e1 : H g)).x = 0 ∧ (D (e2 : H g)).x = 0 := by
  have h := D.apply_lie_eq_add (e1 : H g) (e2 : H g)
  rw [lie_e1_e2, map_zero] at h
  have hy := congrArg H.y h
  have hz := congrArg H.z h
  simp only [zero_y, zero_z, add_y, add_z, lie_y, lie_z, e1_x, e1_a, e1_b, e2_x, e2_a, e2_b,
    zero_lie, lie_zero, one_smul, zero_smul, smul_zero, add_zero, zero_add, sub_zero,
    zero_sub] at hy hz
  exact ⟨neg_eq_zero.mp hz.symm, hy.symm⟩

omit [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] in
lemma der_inY_yz (D : LieDerivation ℂ (H g) (H g)) (x : g) :
    (D (inY x)).y = (D (inX x)).x + (D (e1 : H g)).a • x ∧
    (D (inY x)).z = (D (e1 : H g)).b • x := by
  have h := D.apply_lie_eq_add (e1 : H g) (inX x)
  rw [lie_e1_inX] at h
  have he1 : (D (e1 : H g)).x = 0 := (der_e1_e2_x D).1
  have hy := congrArg H.y h
  have hz := congrArg H.z h
  simp only [add_y, add_z, lie_y, lie_z, e1_x, e1_a, e1_b, inX_x, inX_a, inX_b, he1,
    zero_lie, one_smul, zero_smul, smul_zero, zero_add, sub_zero] at hy hz
  exact ⟨hy, hz⟩

omit [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] in
lemma der_inZ_yz (D : LieDerivation ℂ (H g) (H g)) (x : g) :
    (D (inZ x)).y = (D (e2 : H g)).a • x ∧
    (D (inZ x)).z = (D (inX x)).x + (D (e2 : H g)).b • x := by
  have h := D.apply_lie_eq_add (e2 : H g) (inX x)
  rw [lie_e2_inX] at h
  have he2 : (D (e2 : H g)).x = 0 := (der_e1_e2_x D).2
  have hy := congrArg H.y h
  have hz := congrArg H.z h
  simp only [add_y, add_z, lie_y, lie_z, e2_x, e2_a, e2_b, inX_x, inX_a, inX_b, he2,
    zero_lie, one_smul, zero_smul, smul_zero, add_zero, zero_add, sub_zero] at hy hz
  exact ⟨hy, hz⟩

lemma der_inX_b_and_e1_b (D : LieDerivation ℂ (H g) (H g)) :
    (∀ x : g, (D (inX x)).b = 0) ∧ (D (e1 : H g)).b = 0 := by
  let φ2 : g →ₗ[ℂ] ℂ :=
    { toFun := fun x => (D (inX x)).b
      map_add' := fun x y => by
        have : inX (x + y) = inX x + inX y := by apply ext <;> simp [inX]
        rw [this, map_add]; rfl
      map_smul' := fun c x => by
        have : inX (c • x) = c • inX x := by apply ext <;> simp [inX]
        rw [this, map_smul]; rfl }
  have hrel : ∀ x y : g, (D (e1 : H g)).b • ⁅x, y⁆ = φ2 x • y - φ2 y • x := by
    intro x y
    have h := D.apply_lie_eq_add (inX x) (inX y)
    rw [lie_inX_inX] at h
    have hz := congrArg H.z h
    rw [(der_inY_yz D ⁅x, y⁆).2] at hz
    simp only [add_z, lie_z, inX, zero_smul, zero_sub, sub_zero] at hz
    simpa [φ2, inX, sub_eq_add_neg, add_comm] using hz
  have hφ2 : ∀ x : g, φ2 x = 0 := by
    intro x
    have hlm : (D (e1 : H g)).b • LieAlgebra.ad ℂ g x =
        φ2 x • LinearMap.id - φ2.smulRight x := by
      ext y
      simpa using hrel x y
    have htr := congrArg (LinearMap.trace ℂ g) hlm
    simp only [map_smul, map_sub, trace_ad_eq_zero,
      LinearMap.trace_id, LinearMap.trace_smulRight, smul_eq_mul] at htr
    have htr' : ((Module.finrank ℂ g : ℂ) - 1) * φ2 x = 0 := by
      linear_combination -htr
    exact (mul_eq_zero.mp htr').resolve_left (finrank_sub_one_ne_zero (g := g))
  have he1b : (D (e1 : H g)).b = 0 := by
    have hna : ¬ IsLieAbelian g := LieAlgebra.IsSimple.non_abelian ℂ
    have hne : ∃ x y : g, ⁅x, y⁆ ≠ 0 := by
      by_contra h
      push Not at h
      exact hna ⟨h⟩
    obtain ⟨x, y, hxy⟩ := hne
    have h0 := hrel x y
    rw [hφ2 x, hφ2 y] at h0
    simp only [zero_smul, sub_self] at h0
    exact (smul_eq_zero.mp h0).resolve_right hxy
  exact ⟨hφ2, he1b⟩

lemma der_inX_a_and_inner (D : LieDerivation ℂ (H g) (H g)) :
    (∀ x : g, (D (inX x)).a = 0) ∧
    ∃ u : g, ∀ x : g, (D (inX x)).x = ⁅u, x⁆ + (D (e1 : H g)).a • x := by
  let P : g →ₗ[ℂ] g :=
    { toFun := fun x => (D (inX x)).x
      map_add' := fun x y => by
        have : inX (x + y) = inX x + inX y := by apply ext <;> simp [inX]
        rw [this, map_add]; rfl
      map_smul' := fun c x => by
        have : inX (c • x) = c • inX x := by apply ext <;> simp [inX]
        rw [this, map_smul]; rfl }
  let φ1 : g →ₗ[ℂ] ℂ :=
    { toFun := fun x => (D (inX x)).a
      map_add' := fun x y => by
        have : inX (x + y) = inX x + inX y := by apply ext <;> simp [inX]
        rw [this, map_add]; rfl
      map_smul' := fun c x => by
        have : inX (c • x) = c • inX x := by apply ext <;> simp [inX]
        rw [this, map_smul]; rfl }
  have hrel : ∀ x y : g,
      P ⁅x, y⁆ + (D (e1 : H g)).a • ⁅x, y⁆ =
        ⁅x, P y⁆ + ⁅P x, y⁆ + φ1 x • y - φ1 y • x := by
    intro x y
    have h := D.apply_lie_eq_add (inX x) (inX y)
    rw [lie_inX_inX] at h
    have hy := congrArg H.y h
    rw [(der_inY_yz D ⁅x, y⁆).1] at hy
    simp only [add_y, lie_y, inX, zero_smul, add_zero, sub_zero] at hy
    simpa [P, φ1, inX, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hy
  have hφ1 : ∀ x : g, φ1 x = 0 := by
    intro x
    have hlm : ⁅P, LieAlgebra.ad ℂ g x⁆ + (D (e1 : H g)).a • LieAlgebra.ad ℂ g x -
        LieAlgebra.ad ℂ g (P x) = φ1 x • LinearMap.id - φ1.smulRight x := by
      ext y
      have hxy := hrel x y
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        Ring.lie_def, Module.End.mul_apply, LieAlgebra.ad_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply]
      have h1 : P ⁅x, y⁆ - ⁅x, P y⁆ + (D (e1 : H g)).a • ⁅x, y⁆ - ⁅P x, y⁆ =
          (P ⁅x, y⁆ + (D (e1 : H g)).a • ⁅x, y⁆) - ⁅x, P y⁆ - ⁅P x, y⁆ := by abel
      rw [h1, hxy]; abel
    have htr := congrArg (LinearMap.trace ℂ g) hlm
    simp only [map_sub, map_add, map_smul, LinearMap.trace_lie, trace_ad_eq_zero,
      sub_zero, LinearMap.trace_id, LinearMap.trace_smulRight,
      smul_eq_mul] at htr
    have htr' : ((Module.finrank ℂ g : ℂ) - 1) * φ1 x = 0 := by
      linear_combination -htr
    exact (mul_eq_zero.mp htr').resolve_left (finrank_sub_one_ne_zero (g := g))
  let d : LieDerivation ℂ g g :=
    { toLinearMap := P - (D (e1 : H g)).a • LinearMap.id
      leibniz' := fun x y => by
        have hxy := hrel x y
        rw [hφ1 x, hφ1 y] at hxy
        simp only [zero_smul, add_zero, sub_zero] at hxy
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          lie_sub, lie_smul]
        rw [← lie_skew (P x) y] at hxy
        have h1 : P ⁅x, y⁆ - (D (e1 : H g)).a • ⁅x, y⁆ =
            ⁅x, P y⁆ - ⁅y, P x⁆ - 2 • ((D (e1 : H g)).a • ⁅x, y⁆) := by
          rw [two_nsmul]
          have : P ⁅x, y⁆ = ⁅x, P y⁆ + -⁅y, P x⁆ - (D (e1 : H g)).a • ⁅x, y⁆ :=
            eq_sub_of_add_eq hxy
          rw [this]; abel
        have h2 : ⁅x, P y⁆ - (D (e1 : H g)).a • ⁅x, y⁆ -
            (⁅y, P x⁆ - (D (e1 : H g)).a • ⁅y, x⁆) =
            ⁅x, P y⁆ - ⁅y, P x⁆ - 2 • ((D (e1 : H g)).a • ⁅x, y⁆) := by
          rw [two_nsmul, ← lie_skew x y, smul_neg]
          abel
        rw [h1, h2] }
  obtain ⟨u, hu⟩ := LieDerivation.IsKilling.exists_eq_ad d
  refine ⟨hφ1, u, fun x => ?_⟩
  have hux : d x = ⁅u, x⁆ := by
    rw [← hu]
    simp
  have hdx : d x = P x - (D (e1 : H g)).a • x := rfl
  rw [hdx] at hux
  exact eq_add_of_sub_eq hux

lemma der_apply_xab (D : LieDerivation ℂ (H g) (H g)) (v : H g) :
    (D v).x = (D (inX v.x)).x ∧
    (D v).a = (D (e1 : H g)).a * v.a + (D (e2 : H g)).a * v.b ∧
    (D v).b = (D (e2 : H g)).b * v.b := by
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [decomp v]
    simp only [map_add, map_smul, add_x, smul_x,
      (der_e1_e2_x D).1, (der_e1_e2_x D).2,
      (der_inY_xab D _).1, (der_inZ_xab D _).1, smul_zero, add_zero]
  · conv_lhs => rw [decomp v]
    simp only [map_add, map_smul, add_a, smul_a,
      (der_inY_xab D _).2.1, (der_inZ_xab D _).2.1,
      (der_inX_a_and_inner D).1, add_zero, zero_add]
    ring
  · conv_lhs => rw [decomp v]
    simp only [map_add, map_smul, add_b, smul_b,
      (der_inY_xab D _).2.2, (der_inZ_xab D _).2.2,
      (der_inX_b_and_e1_b D).1, (der_inX_b_and_e1_b D).2, mul_zero, add_zero, zero_add]
    ring

def embed : g →ₗ⁅ℂ⁆ LieDerivation ℂ (H g) (H g) where
  toFun u :=
    { toFun := fun v => ⟨⁅u, v.x⁆, 0, 0, ⁅u, v.y⁆, ⁅u, v.z⁆⟩
      map_add' := fun v w => by apply ext <;> simp [lie_add]
      map_smul' := fun c v => by apply ext <;> simp [lie_smul]
      leibniz' := fun v w => by
        apply ext
        · simp
        · simp
        · simp
        · change ⁅u, ⁅v.x, w.x⁆ + v.a • w.x - w.a • v.x⁆ =
            (⁅v.x, ⁅u, w.x⁆⁆ + v.a • ⁅u, w.x⁆ - (0 : ℂ) • v.x) -
            (⁅w.x, ⁅u, v.x⁆⁆ + w.a • ⁅u, v.x⁆ - (0 : ℂ) • w.x)
          simp only [lie_sub, lie_add, lie_smul, zero_smul, sub_zero, leibniz_lie u v.x w.x]
          rw [← lie_skew ⁅u, v.x⁆ w.x]
          abel
        · change ⁅u, v.b • w.x - w.b • v.x⁆ =
            (v.b • ⁅u, w.x⁆ - (0 : ℂ) • v.x) - (w.b • ⁅u, v.x⁆ - (0 : ℂ) • w.x)
          simp only [lie_sub, lie_smul, zero_smul, sub_zero] }
  map_add' u1 u2 := by
    ext v
    apply ext <;> simp [add_lie]
  map_smul' c u := by
    ext v
    apply ext <;> simp [smul_lie]
  map_lie' {u1 u2} := by
    ext v
    apply ext
    · change ⁅⁅u1, u2⁆, v.x⁆ = ⁅u1, ⁅u2, v.x⁆⁆ - ⁅u2, ⁅u1, v.x⁆⁆
      rw [leibniz_lie u1 u2 v.x]; abel
    · simp
    · simp
    · change ⁅⁅u1, u2⁆, v.y⁆ = ⁅u1, ⁅u2, v.y⁆⁆ - ⁅u2, ⁅u1, v.y⁆⁆
      rw [leibniz_lie u1 u2 v.y]; abel
    · change ⁅⁅u1, u2⁆, v.z⁆ = ⁅u1, ⁅u2, v.z⁆⁆ - ⁅u2, ⁅u1, v.z⁆⁆
      rw [leibniz_lie u1 u2 v.z]; abel

omit [FiniteDimensional ℂ g] [LieAlgebra.IsSimple ℂ g] in
@[simp] lemma embed_apply (u : g) (v : H g) :
    embed u v = ⟨⁅u, v.x⁆, 0, 0, ⁅u, v.y⁆, ⁅u, v.z⁆⟩ := rfl

lemma eq_zero_of_forall_lie_eq_zero {u : g} (h : ∀ x : g, ⁅u, x⁆ = 0) : u = 0 := by
  have had : LieDerivation.ad ℂ g u = 0 := by
    ext x
    simpa [LieDerivation.coe_ad_apply_eq_ad_apply] using h x
  exact (LieDerivation.IsKilling.ad_apply_eq_zero_iff ℂ g u).mp had

lemma embed_injective : Function.Injective (embed (g := g)) := by
  intro u1 u2 h
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_lie_eq_zero
  intro x
  have hv := congrArg (fun D : LieDerivation ℂ (H g) (H g) => (D (inX x)).x) h
  simp only [embed_apply, inX] at hv
  rw [sub_lie, sub_eq_zero]
  exact hv

def radIdeal : LieIdeal ℂ (LieDerivation ℂ (H g) (H g)) where
  carrier := { D | ∀ x : g, (D (inX x)).x = (D (e1 : H g)).a • x }
  add_mem' {D1 D2} h1 h2 x := by
    simp [h1 x, h2 x, add_smul]
  zero_mem' x := by
    simp
  smul_mem' c {D} h x := by
    simp [h x, mul_smul]
  lie_mem {D1 D2} h2 x := by
    have hD1x : (D1 (D2 (inX x))).x = (D2 (e1 : H g)).a • (D1 (inX x)).x := by
      rw [(der_apply_xab D1 _).1, h2 x]
      have : inX ((D2 (e1 : H g)).a • x) = (D2 (e1 : H g)).a • inX x := by
        apply ext <;> simp [inX]
      rw [this, map_smul, smul_x]
    have hD2x : (D2 (D1 (inX x))).x = (D2 (e1 : H g)).a • (D1 (inX x)).x := by
      rw [(der_apply_xab D2 _).1, h2]
    have hD1e1a : (D1 (D2 (e1 : H g))).a = (D1 (e1 : H g)).a * (D2 (e1 : H g)).a := by
      rw [(der_apply_xab D1 _).2.1, (der_inX_b_and_e1_b D2).2]
      ring
    have hD2e1a : (D2 (D1 (e1 : H g))).a = (D2 (e1 : H g)).a * (D1 (e1 : H g)).a := by
      rw [(der_apply_xab D2 _).2.1, (der_inX_b_and_e1_b D1).2]
      ring
    simp only [LieDerivation.commutator_apply, sub_x, sub_a,
      hD1x, hD2x, hD1e1a, hD2e1a]
    rw [mul_comm ((D2 (e1 : H g)).a), sub_self, sub_self, zero_smul]

lemma radIdeal_isSolvable : LieAlgebra.IsSolvable (radIdeal (g := g)) := by
  rw [LieAlgebra.isSolvable_iff (R := ℂ)]
  refine ⟨3, ?_⟩
  rw [LieIdeal.derivedSeries_eq_bot_iff]
  have h1 : ∀ D ∈ LieAlgebra.derivedSeriesOfIdeal ℂ (LieDerivation ℂ (H g) (H g)) 1
      (radIdeal (g := g)),
      (∀ v : H g, (D v).x = 0) ∧ (D (e1 : H g)).a = 0 ∧ (D (e2 : H g)).b = 0 := by
    intro D hD
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hD
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hD
    · rintro _ ⟨D1, hD1, D2, hD2, rfl⟩
      refine ⟨fun v => ?_, ?_, ?_⟩
      · have hx1 : (D1 (D2 v)).x = (D1 (e1 : H g)).a • ((D2 (e1 : H g)).a • v.x) := by
          rw [(der_apply_xab D1 _).1, hD1, (der_apply_xab D2 _).1, hD2]
        have hx2 : (D2 (D1 v)).x = (D2 (e1 : H g)).a • ((D1 (e1 : H g)).a • v.x) := by
          rw [(der_apply_xab D2 _).1, hD2, (der_apply_xab D1 _).1, hD1]
        rw [LieDerivation.commutator_apply, sub_x, hx1, hx2, smul_comm, sub_self]
      · have ha1 : (D1 (D2 (e1 : H g))).a = (D1 (e1 : H g)).a * (D2 (e1 : H g)).a := by
          rw [(der_apply_xab D1 _).2.1, (der_inX_b_and_e1_b D2).2]; ring
        have ha2 : (D2 (D1 (e1 : H g))).a = (D2 (e1 : H g)).a * (D1 (e1 : H g)).a := by
          rw [(der_apply_xab D2 _).2.1, (der_inX_b_and_e1_b D1).2]; ring
        simp only [LieDerivation.commutator_apply, sub_a, ha1, ha2]
        ring
      · have hb1 : (D1 (D2 (e2 : H g))).b = (D1 (e2 : H g)).b * (D2 (e2 : H g)).b := by
          rw [(der_apply_xab D1 _).2.2]
        have hb2 : (D2 (D1 (e2 : H g))).b = (D2 (e2 : H g)).b * (D1 (e2 : H g)).b := by
          rw [(der_apply_xab D2 _).2.2]
        simp only [LieDerivation.commutator_apply, sub_b, hb1, hb2]
        ring
    · simp
    · intro A B _ _ hA hB
      exact ⟨fun v => by simp [hA.1 v, hB.1 v], by simp [hA.2.1, hB.2.1],
        by simp [hA.2.2, hB.2.2]⟩
    · intro c A _ hA
      exact ⟨fun v => by simp [hA.1 v], by simp [hA.2.1], by simp [hA.2.2]⟩
  have h2 : ∀ D ∈ LieAlgebra.derivedSeriesOfIdeal ℂ (LieDerivation ℂ (H g) (H g)) 2
      (radIdeal (g := g)),
      ∀ v : H g, (D v).x = 0 ∧ (D v).a = 0 ∧ (D v).b = 0 := by
    intro D hD
    rw [LieAlgebra.derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hD
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hD
    · rintro _ ⟨D1, hD1, D2, hD2, rfl⟩ v
      have s1 := h1 D1 hD1
      have s2 := h1 D2 hD2
      have hD1b : ∀ w, (D1 w).b = 0 := fun w => by
        rw [(der_apply_xab D1 w).2.2, s1.2.2, zero_mul]
      have hD2b : ∀ w, (D2 w).b = 0 := fun w => by
        rw [(der_apply_xab D2 w).2.2, s2.2.2, zero_mul]
      refine ⟨by simp [s1.1, s2.1], ?_, ?_⟩
      · have ha1 : (D1 (D2 v)).a = 0 := by
          rw [(der_apply_xab D1 _).2.1, s1.2.1, hD2b v]; ring
        have ha2 : (D2 (D1 v)).a = 0 := by
          rw [(der_apply_xab D2 _).2.1, s2.2.1, hD1b v]; ring
        simp [ha1, ha2]
      · simp [hD1b, hD2b]
    · intro v; simp
    · intro A B _ _ hA hB v
      simp [(hA v).1, (hA v).2.1, (hA v).2.2, (hB v).1, (hB v).2.1, (hB v).2.2]
    · intro c A _ hA v
      simp [(hA v).1, (hA v).2.1, (hA v).2.2]
  rw [eq_bot_iff]
  intro D hD
  rw [LieAlgebra.derivedSeriesOfIdeal_succ, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hD
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hD
  · rintro _ ⟨D1, hD1, D2, hD2, rfl⟩
    rw [LieSubmodule.mem_bot]
    have killYZ : ∀ A : LieDerivation ℂ (H g) (H g),
        (∀ w : H g, (A w).x = 0 ∧ (A w).a = 0 ∧ (A w).b = 0) →
        ∀ w : H g, w.x = 0 → w.a = 0 → w.b = 0 → A w = 0 := by
      intro A hA w hwx hwa hwb
      have hY : A (inY w.y) = 0 := by
        apply ext
        · exact (der_inY_xab A w.y).1
        · exact (der_inY_xab A w.y).2.1
        · exact (der_inY_xab A w.y).2.2
        · rw [(der_inY_yz A w.y).1, (hA (inX w.y)).1, (hA e1).2.1]; simp
        · rw [(der_inY_yz A w.y).2, (hA e1).2.2]; simp
      have hZ : A (inZ w.z) = 0 := by
        apply ext
        · exact (der_inZ_xab A w.z).1
        · exact (der_inZ_xab A w.z).2.1
        · exact (der_inZ_xab A w.z).2.2
        · rw [(der_inZ_yz A w.z).1, (hA e2).2.1]; simp
        · rw [(der_inZ_yz A w.z).2, (hA (inX w.z)).1, (hA e2).2.2]; simp
      have hw : w = inY w.y + inZ w.z := by
        apply ext <;> simp [inY, inZ, hwx, hwa, hwb]
      rw [hw, map_add, hY, hZ, add_zero]
    ext v
    have s1 := h2 D1 hD1
    have s2 := h2 D2 hD2
    have h12 : D1 (D2 v) = 0 := killYZ D1 s1 (D2 v) (s2 v).1 (s2 v).2.1 (s2 v).2.2
    have h21 : D2 (D1 v) = 0 := killYZ D2 s2 (D1 v) (s1 v).1 (s1 v).2.1 (s1 v).2.2
    simp [h12, h21]
  · exact Submodule.zero_mem _
  · intro A B _ _ hA hB
    exact Submodule.add_mem _ hA hB
  · intro c A _ hA
    exact Submodule.smul_mem _ c hA

lemma radical_eq_radIdeal :
    LieAlgebra.radical ℂ (LieDerivation ℂ (H g) (H g)) = radIdeal (g := g) := by
  have hle : radIdeal (g := g) ≤ LieAlgebra.radical ℂ (LieDerivation ℂ (H g) (H g)) :=
    (LieAlgebra.LieIdeal.solvable_iff_le_radical ℂ (LieDerivation ℂ (H g) (H g))
      (radIdeal (g := g))).mp radIdeal_isSolvable
  apply le_antisymm _ hle
  intro D hD
  obtain ⟨u, hu⟩ := (der_inX_a_and_inner D).2
  have hsub : D - embed u ∈ radIdeal (g := g) := by
    intro x
    change (D (inX x)).x - (embed u (inX x)).x =
      ((D (e1 : H g)).a - (embed u (e1 : H g)).a) • x
    rw [hu x]
    simp [embed_apply, inX, e1]
  have hmem : embed u ∈ LieAlgebra.radical ℂ (LieDerivation ℂ (H g) (H g)) := by
    have : embed u = D - (D - embed u) := by abel
    rw [this]
    exact Submodule.sub_mem _ hD (hle hsub)
  let I : LieIdeal ℂ g :=
    (LieAlgebra.radical ℂ (LieDerivation ℂ (H g) (H g))).comap (embed (g := g))
  have hI_solv : LieAlgebra.IsSolvable I := by
    rw [LieAlgebra.isSolvable_iff (R := ℂ)]
    have hrad_solv : LieAlgebra.IsSolvable
        (LieAlgebra.radical ℂ (LieDerivation ℂ (H g) (H g))) := inferInstance
    rw [LieAlgebra.isSolvable_iff (R := ℂ)] at hrad_solv
    obtain ⟨k, hk⟩ := hrad_solv
    refine ⟨k, ?_⟩
    rw [LieIdeal.derivedSeries_eq_bot_iff] at hk ⊢
    have hmap : (LieAlgebra.derivedSeriesOfIdeal ℂ g k I).map (embed (g := g)) ≤
        LieAlgebra.derivedSeriesOfIdeal ℂ (LieDerivation ℂ (H g) (H g)) k
          (LieAlgebra.radical ℂ (LieDerivation ℂ (H g) (H g))) := by
      clear hk
      induction k with
      | zero =>
        simp only [LieAlgebra.derivedSeriesOfIdeal_zero]
        exact LieIdeal.map_comap_le
      | succ k ih =>
        simp only [LieAlgebra.derivedSeriesOfIdeal_succ]
        exact le_trans (LieIdeal.map_bracket_le _) (LieSubmodule.mono_lie ih ih)
    rw [hk, le_bot_iff] at hmap
    rw [eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_bot]
    have : embed x ∈ (⊥ : LieIdeal ℂ (LieDerivation ℂ (H g) (H g))) := by
      rw [← hmap]
      exact LieIdeal.mem_map hx
    rw [LieSubmodule.mem_bot] at this
    exact embed_injective (by simpa using this)
  have hI_bot : I = ⊥ := by
    have hI_le := (LieAlgebra.LieIdeal.solvable_iff_le_radical ℂ g I).mp hI_solv
    rwa [LieAlgebra.radical_eq_bot, le_bot_iff] at hI_le
  have hu0 : u = 0 := by
    have : u ∈ I := hmem
    rwa [hI_bot, LieSubmodule.mem_bot] at this
  simpa [hu0] using hsub

lemma isCompl_range_radical :
    IsCompl
      ((embed (g := g)).range : Submodule ℂ (LieDerivation ℂ (H g) (H g)))
      (LieAlgebra.radical ℂ (LieDerivation ℂ (H g) (H g)) :
        Submodule ℂ (LieDerivation ℂ (H g) (H g))) := by
  rw [radical_eq_radIdeal]
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, eq_bot_iff]
    intro D hD
    rcases hD with ⟨hL, hR⟩
    rw [Submodule.mem_bot]
    obtain ⟨u, rfl⟩ := hL
    have hu : u = 0 := by
      apply eq_zero_of_forall_lie_eq_zero
      intro x
      have hx := hR x
      simpa [embed_apply, inX, e1] using hx
    simp [hu]
  · rw [codisjoint_iff, eq_top_iff]
    intro D _
    obtain ⟨u, hu⟩ := (der_inX_a_and_inner D).2
    have hsub : D - embed u ∈ radIdeal (g := g) := by
      intro x
      change (D (inX x)).x - (embed u (inX x)).x =
        ((D (e1 : H g)).a - (embed u (e1 : H g)).a) • x
      rw [hu x]
      simp [embed_apply, inX, e1]
    have heq : D = embed u + (D - embed u) := by abel
    rw [heq]
    exact Submodule.add_mem_sup ⟨u, rfl⟩ hsub

end Derivations

end H

end OMA.P_mo_514746

theorem OMA.solution : type_of% @OMA.S_mo_514746.main := by
  intro g _ _ _ _
  refine ⟨OMA.P_mo_514746.H g, inferInstance, inferInstance, inferInstance,
    OMA.P_mo_514746.H.lcs_two_eq_bot, OMA.P_mo_514746.H.lcs_one_ne_bot,
    (OMA.P_mo_514746.H.embed (g := g)).range,
    OMA.P_mo_514746.H.isCompl_range_radical,
    ⟨LieEquiv.ofInjective (OMA.P_mo_514746.H.embed (g := g))
      OMA.P_mo_514746.H.embed_injective⟩⟩
