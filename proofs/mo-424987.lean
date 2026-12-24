import OMAStatements.S_mo_424987

/-!
# Disproof of MathOverflow 424987

We disprove `OMA.S_mo_424987.main` at `n = 3` (in fact our constructed geodesic metric space is
contractible on every finite depth subcomplex, hence `(n - 1)`-connected for every `n ≥ 1`) using
Stallings's group `SG = ker (h : F₂ × F₂ × F₂ → ℤ)`:

1. `SG` is finitely generated (by the symmetric 24-element set `SL` of level-preserving
   coordinate-pair moves), yet `¬ IsTypeFP 3 SG` (hence `¬ IsTypeF 3 SG`), proved via the exact
   4-term free `ℤ[SG]`-resolution arising from the product of three Cayley trees `T₂ × T₂ × T₂`
   and an explicit infinite family of linearly independent mod-2 3-cohomology functionals.
2. Inside the Bestvina–Brady level set `L = h⁻¹(0) ⊂ T₂ × T₂ × T₂` (whose 1-skeleton is
   `Cay(SG, SL)`), we delete one triangle from each off-line 4-cone to obtain a locally finite
   simplicial 2-complex `Y0` containing the entire 1-skeleton `Cay(SG, SL)`. Equipped with the
   `ℓ¹`-simplex path metric, `Y0` is a geodesic metric space that is `(1, 1)`-quasi-isometric to
   `(SG, wordDist SL)` (exact isometry on vertices) and every finite depth subcomplex `Y0(K)`
   deformation-retracts onto `Y0(0) ≅ T₂ × T₂`, which contracts to the origin, making `Y0`
   `m`-connected for every `m : ℕ`.
-/

namespace Mo424987

open OMA.S_mo_424987

/-! ### Part 1: Stallings's group, finite generation, and `¬ IsTypeFP 3 SG` -/

abbrev F2 : Type := FreeGroup (Fin 2)
def ga : F2 := FreeGroup.of 0
def gb : F2 := FreeGroup.of 1

def htHom : F2 →* Multiplicative ℤ :=
  FreeGroup.lift (fun _ => Multiplicative.ofAdd (1 : ℤ))

def ht (x : F2) : ℤ := Multiplicative.toAdd (htHom x)

lemma ht_one : ht 1 = 0 := by simp [ht]
lemma ht_mul (x y : F2) : ht (x * y) = ht x + ht y := by simp [ht, map_mul]
lemma ht_inv (x : F2) : ht x⁻¹ = -ht x := by simp [ht, map_inv]
lemma ht_ga : ht ga = 1 := by simp [ht, htHom, ga]
lemma ht_gb : ht gb = 1 := by simp [ht, htHom, gb]
lemma ht_of (i : Fin 2) : ht (FreeGroup.of i) = 1 := by simp [ht, htHom]
lemma ht_zpow (x : F2) (m : ℤ) : ht (x ^ m) = m * ht x := by
  simp [ht, map_zpow, toAdd_zpow]

abbrev F23 : Type := F2 × F2 × F2

def ht3 (w : F23) : ℤ := ht w.1 + ht w.2.1 + ht w.2.2

lemma ht3_one : ht3 1 = 0 := by simp [ht3, ht_one]
lemma ht3_mul (a b : F23) : ht3 (a * b) = ht3 a + ht3 b := by
  simp only [ht3, Prod.fst_mul, Prod.snd_mul, ht_mul]; ring
lemma ht3_inv (a : F23) : ht3 a⁻¹ = -ht3 a := by
  simp only [ht3, Prod.fst_inv, Prod.snd_inv, ht_inv]; ring

def HHom : F23 →* Multiplicative ℤ where
  toFun w := Multiplicative.ofAdd (ht3 w)
  map_one' := by simp [ht3_one]
  map_mul' a b := by simp only [ht3_mul, ofAdd_add]

/-- Stallings's group `ker(F₂ × F₂ × F₂ → ℤ)`. -/
abbrev SG : Type := HHom.ker

lemma mem_SG_iff (w : F23) : w ∈ HHom.ker ↔ ht3 w = 0 := by
  change Multiplicative.ofAdd (ht3 w) = Multiplicative.ofAdd (0 : ℤ) ↔ ht3 w = 0
  exact Multiplicative.ofAdd.injective.eq_iff

def mkSG (w : F23) (hw : ht3 w = 0) : SG := ⟨w, (mem_SG_iff w).mpr hw⟩

lemma ht3_sg (g : SG) : ht3 g.val = 0 := (mem_SG_iff g.val).mp g.property

/-- The 24 level-preserving coordinate-pair generators of Stallings's group `SG`. -/
def slGen (dir : Fin 6) (i j : Fin 2) : SG :=
  match dir with
  | 0 => mkSG (FreeGroup.of i, (FreeGroup.of j)⁻¹, 1)
      (by simp [ht3, ht_of, ht_inv, ht_one])
  | 1 => mkSG ((FreeGroup.of j)⁻¹, FreeGroup.of i, 1)
      (by simp [ht3, ht_of, ht_inv, ht_one])
  | 2 => mkSG (FreeGroup.of i, 1, (FreeGroup.of j)⁻¹)
      (by simp [ht3, ht_of, ht_inv, ht_one])
  | 3 => mkSG ((FreeGroup.of j)⁻¹, 1, FreeGroup.of i)
      (by simp [ht3, ht_of, ht_inv, ht_one])
  | 4 => mkSG (1, FreeGroup.of i, (FreeGroup.of j)⁻¹)
      (by simp [ht3, ht_of, ht_inv, ht_one])
  | 5 => mkSG (1, (FreeGroup.of j)⁻¹, FreeGroup.of i)
      (by simp [ht3, ht_of, ht_inv, ht_one])

def SL : Finset SG :=
  (Finset.univ : Finset (Fin 6 × Fin 2 × Fin 2)).image (fun t => slGen t.1 t.2.1 t.2.2)

lemma slGen_mem_SL (dir : Fin 6) (i j : Fin 2) : slGen dir i j ∈ SL :=
  Finset.mem_image.mpr ⟨(dir, i, j), Finset.mem_univ _, rfl⟩

lemma SL_inv_mem {g : SG} (hg : g ∈ SL) : g⁻¹ ∈ SL := by
  rcases Finset.mem_image.mp hg with ⟨⟨dir, i, j⟩, _, rfl⟩
  fin_cases dir
  · convert slGen_mem_SL 1 j i using 1; apply Subtype.ext; simp [slGen, mkSG]
  · convert slGen_mem_SL 0 j i using 1; apply Subtype.ext; simp [slGen, mkSG]
  · convert slGen_mem_SL 3 j i using 1; apply Subtype.ext; simp [slGen, mkSG]
  · convert slGen_mem_SL 2 j i using 1; apply Subtype.ext; simp [slGen, mkSG]
  · convert slGen_mem_SL 5 j i using 1; apply Subtype.ext; simp [slGen, mkSG]
  · convert slGen_mem_SL 4 j i using 1; apply Subtype.ext; simp [slGen, mkSG]

lemma SL_closure_eq_top : Subgroup.closure (SL : Set SG) = ⊤ := by
  have hX : ∀ x : F2, mkSG (x, 1, ga ^ (-ht x))
      (by simp [ht3, ht_one, ht_inv, ht_zpow, ht_ga]) ∈ Subgroup.closure (SL : Set SG) := by
    intro x
    refine FreeGroup.induction_on x ?_ ?_ ?_ ?_
    · convert (Subgroup.closure (SL : Set SG)).one_mem using 1
      apply Subtype.ext; simp [mkSG, ht_one]
    · intro i
      have hEq : mkSG (FreeGroup.of i, 1, ga ^ (-ht (FreeGroup.of i)))
          (by simp [ht3, ht_one, ht_inv, ht_zpow, ht_ga]) = slGen 2 i 0 := by
        apply Subtype.ext; simp [mkSG, slGen, ht_of, ga]
      rw [hEq]; exact Subgroup.subset_closure (slGen_mem_SL 2 i 0)
    · intro i _
      convert (Subgroup.closure (SL : Set SG)).inv_mem
        (Subgroup.subset_closure (slGen_mem_SL 2 i 0)) using 1
      apply Subtype.ext; simp [mkSG, slGen, ht_inv, ht_of, ga]
    · intro a b ha hb
      convert (Subgroup.closure (SL : Set SG)).mul_mem ha hb using 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul, mkSG, Prod.mk_mul_mk, one_mul, ht_mul]
      congr 2; rw [← zpow_add]; congr 1; ring
  have hY : ∀ y : F2, mkSG (1, y, ga ^ (-ht y))
      (by simp [ht3, ht_one, ht_inv, ht_zpow, ht_ga]) ∈ Subgroup.closure (SL : Set SG) := by
    intro y
    refine FreeGroup.induction_on y ?_ ?_ ?_ ?_
    · convert (Subgroup.closure (SL : Set SG)).one_mem using 1
      apply Subtype.ext; simp [mkSG, ht_one]
    · intro i
      have hEq : mkSG (1, FreeGroup.of i, ga ^ (-ht (FreeGroup.of i)))
          (by simp [ht3, ht_one, ht_inv, ht_zpow, ht_ga]) = slGen 4 i 0 := by
        apply Subtype.ext; simp [mkSG, slGen, ht_of, ga]
      rw [hEq]; exact Subgroup.subset_closure (slGen_mem_SL 4 i 0)
    · intro i _
      convert (Subgroup.closure (SL : Set SG)).inv_mem
        (Subgroup.subset_closure (slGen_mem_SL 4 i 0)) using 1
      apply Subtype.ext; simp [mkSG, slGen, ht_inv, ht_of, ga]
    · intro a b ha hb
      convert (Subgroup.closure (SL : Set SG)).mul_mem ha hb using 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul, mkSG, Prod.mk_mul_mk, one_mul, ht_mul]
      congr 2; rw [← zpow_add]; congr 1; ring
  have hZ : ∀ z : F2, mkSG (ga ^ (-ht z), 1, z)
      (by simp [ht3, ht_one, ht_inv, ht_zpow, ht_ga]) ∈ Subgroup.closure (SL : Set SG) := by
    intro z
    refine FreeGroup.induction_on z ?_ ?_ ?_ ?_
    · convert (Subgroup.closure (SL : Set SG)).one_mem using 1
      apply Subtype.ext; simp [mkSG, ht_one]
    · intro i
      have hEq : mkSG (ga ^ (-ht (FreeGroup.of i)), 1, FreeGroup.of i)
          (by simp [ht3, ht_one, ht_inv, ht_zpow, ht_ga]) = slGen 3 i 0 := by
        apply Subtype.ext; simp [mkSG, slGen, ht_of, ga]
      rw [hEq]; exact Subgroup.subset_closure (slGen_mem_SL 3 i 0)
    · intro i _
      convert (Subgroup.closure (SL : Set SG)).inv_mem
        (Subgroup.subset_closure (slGen_mem_SL 3 i 0)) using 1
      apply Subtype.ext; simp [mkSG, slGen, ht_inv, ht_of, ga]
    · intro a b ha hb
      convert (Subgroup.closure (SL : Set SG)).mul_mem ha hb using 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul, mkSG, Prod.mk_mul_mk, one_mul, ht_mul]
      congr 1; rw [← zpow_add]; congr 1; ring
  rw [eq_top_iff]
  rintro ⟨⟨x, y, z⟩, hg⟩ _
  have hsum : ht x + ht y + ht z = 0 := (mem_SG_iff (x, y, z)).mp hg
  have h1 := hX (x * ga ^ ht z)
  have h2 := hY y
  have h3 := hZ z
  have hprod := (Subgroup.closure (SL : Set SG)).mul_mem
    ((Subgroup.closure (SL : Set SG)).mul_mem h1 h2) h3
  convert hprod using 1
  apply Subtype.ext
  simp only [Subgroup.coe_mul, mkSG, Prod.mk_mul_mk, mul_one, one_mul, ht_mul, ht_zpow, ht_ga]
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · rw [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  · rw [← zpow_add]
    have h0 : -(ht x + ht z) + -ht y = 0 := by linarith
    rw [h0, zpow_zero, one_mul]

/-! #### Exact 4-term free `ℤ[SG]`-resolution from `T₂ × T₂ × T₂` -/

abbrev RZG : Type := MonoidAlgebra ℤ SG

lemma mapDomain_neg {α β : Type*} (f : α → β) (v : α →₀ ℤ) :
    (-v).mapDomain f = -(v.mapDomain f) :=
  map_neg (Finsupp.lmapDomain ℤ ℤ f) v

lemma mapDomain_sub {α β : Type*} (f : α → β) (u v : α →₀ ℤ) :
    (u - v).mapDomain f = u.mapDomain f - v.mapDomain f :=
  map_sub (Finsupp.lmapDomain ℤ ℤ f) u v

/-- Semidirect product `F₂ ⋉ (Fin 2 → (F₂ →₀ ℤ))` used to construct the 1-cocycle `sF2`
without explicit reduced-word induction. -/
structure SDP : Type where
  fst : F2
  snd : Fin 2 → (F2 →₀ ℤ)

lemma SDP.ext {a b : SDP} (h1 : a.fst = b.fst) (h2 : a.snd = b.snd) : a = b := by
  cases a; cases b; simp_all

noncomputable instance : Group SDP where
  one := ⟨1, 0⟩
  mul a b := ⟨a.fst * b.fst, fun j => a.snd j + (b.snd j).mapDomain (a.fst * ·)⟩
  inv a := ⟨a.fst⁻¹, fun j => -((a.snd j).mapDomain (a.fst⁻¹ * ·))⟩
  mul_assoc a b c := by
    refine SDP.ext (mul_assoc a.fst b.fst c.fst) ?_
    funext j
    change (a.snd j + (b.snd j).mapDomain (a.fst * ·)) +
        (c.snd j).mapDomain ((a.fst * b.fst) * ·) =
      a.snd j + (b.snd j + (c.snd j).mapDomain (b.fst * ·)).mapDomain (a.fst * ·)
    rw [Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, add_assoc]
    have hcomp : ((a.fst * ·) ∘ (b.fst * ·)) = ((a.fst * b.fst) * ·) :=
      funext fun w => (mul_assoc a.fst b.fst w).symm
    rw [hcomp]
  one_mul a := by
    refine SDP.ext (one_mul a.fst) ?_
    funext j
    change (0 : F2 →₀ ℤ) + (a.snd j).mapDomain ((1 : F2) * ·) = a.snd j
    have hid : (fun w : F2 => (1 : F2) * w) = id := funext one_mul
    rw [zero_add, hid, Finsupp.mapDomain_id]
  mul_one a := by
    refine SDP.ext (mul_one a.fst) ?_
    funext j
    change a.snd j + (0 : F2 →₀ ℤ).mapDomain (a.fst * ·) = a.snd j
    rw [Finsupp.mapDomain_zero, add_zero]
  inv_mul_cancel a := by
    refine SDP.ext (inv_mul_cancel a.fst) ?_
    funext j
    change -((a.snd j).mapDomain (a.fst⁻¹ * ·)) + (a.snd j).mapDomain (a.fst⁻¹ * ·) = 0
    exact neg_add_cancel _

noncomputable def sdpHom : F2 →* SDP :=
  FreeGroup.lift (fun i => ⟨FreeGroup.of i, fun j => if j = i then Finsupp.single 1 1 else 0⟩)

lemma sdpHom_fst (w : F2) : (sdpHom w).fst = w := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · rfl
  · intro i; simp [sdpHom]
  · intro i ih; rw [map_inv]; change (sdpHom (FreeGroup.of i)).fst⁻¹ = _; rw [ih]
  · intro x y hx hy
    rw [map_mul]
    change (sdpHom x).fst * (sdpHom y).fst = x * y
    rw [hx, hy]

noncomputable def sF2 (w : F2) : Fin 2 → (F2 →₀ ℤ) := (sdpHom w).snd

lemma sF2_one : sF2 1 = 0 := rfl

lemma sF2_of (i j : Fin 2) : sF2 (FreeGroup.of i) j = if j = i then Finsupp.single 1 1 else 0 := by
  simp [sF2, sdpHom]

lemma sF2_mul (x y : F2) (j : Fin 2) :
    sF2 (x * y) j = sF2 x j + (sF2 y j).mapDomain (x * ·) := by
  change (sdpHom (x * y)).snd j = _
  rw [map_mul]
  change (sdpHom x).snd j + ((sdpHom y).snd j).mapDomain ((sdpHom x).fst * ·) = _
  rw [sdpHom_fst]; rfl

lemma sF2_inv (x : F2) (j : Fin 2) :
    sF2 x⁻¹ j = -((sF2 x j).mapDomain (x⁻¹ * ·)) := by
  change (sdpHom x⁻¹).snd j = _
  rw [map_inv]
  change -((sdpHom x).snd j).mapDomain ((sdpHom x).fst⁻¹ * ·) = _
  rw [sdpHom_fst]; rfl

noncomputable def dF2 (v : Fin 2 → (F2 →₀ ℤ)) : F2 →₀ ℤ :=
  ∑ i : Fin 2, ((v i).mapDomain (· * FreeGroup.of i) - v i)

lemma dF2_add (u v : Fin 2 → (F2 →₀ ℤ)) : dF2 (u + v) = dF2 u + dF2 v := by
  simp only [dF2, Pi.add_apply, Finsupp.mapDomain_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; abel

lemma dF2_neg (v : Fin 2 → (F2 →₀ ℤ)) : dF2 (-v) = -dF2 v := by
  simp only [dF2, Pi.neg_apply, mapDomain_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_; abel

lemma dF2_mapL (x : F2) (v : Fin 2 → (F2 →₀ ℤ)) :
    dF2 (fun j => (v j).mapDomain (x * ·)) = (dF2 v).mapDomain (x * ·) := by
  change ∑ i : Fin 2, (((v i).mapDomain (x * ·)).mapDomain (· * FreeGroup.of i) -
      (v i).mapDomain (x * ·)) =
    Finsupp.lmapDomain ℤ ℤ (x * ·) (∑ i : Fin 2, ((v i).mapDomain (· * FreeGroup.of i) - v i))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finsupp.lmapDomain_apply, mapDomain_sub]
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  have hcomp : ((· * FreeGroup.of i) ∘ (x * ·)) = ((x * ·) ∘ (· * FreeGroup.of i)) :=
    funext fun w => mul_assoc x w (FreeGroup.of i)
  rw [hcomp]

lemma dF2_sF2 (w : F2) : dF2 (sF2 w) = Finsupp.single w 1 - Finsupp.single 1 1 := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp [sF2_one, dF2]
  · intro i
    simp only [dF2, sF2_of, Fin.sum_univ_two]
    fin_cases i <;> simp [Finsupp.mapDomain_single]
  · intro i _
    have hinv : sF2 (FreeGroup.of i)⁻¹ =
        fun j => -((sF2 (FreeGroup.of i) j).mapDomain ((FreeGroup.of i)⁻¹ * ·)) :=
      funext (sF2_inv (FreeGroup.of i))
    have h0 : dF2 (sF2 (FreeGroup.of i)) =
        Finsupp.single (FreeGroup.of i) 1 - Finsupp.single 1 1 := by
      simp only [dF2, sF2_of, Fin.sum_univ_two]
      fin_cases i <;> simp [Finsupp.mapDomain_single]
    rw [hinv, show (fun j => -((sF2 (FreeGroup.of i) j).mapDomain ((FreeGroup.of i)⁻¹ * ·))) =
        -(fun j => (sF2 (FreeGroup.of i) j).mapDomain ((FreeGroup.of i)⁻¹ * ·)) from rfl,
      dF2_neg, dF2_mapL, h0, mapDomain_sub, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, inv_mul_cancel, mul_one, neg_sub]
  · intro x y hx hy
    have hmul : sF2 (x * y) = sF2 x + fun j => (sF2 y j).mapDomain (x * ·) :=
      funext (sF2_mul x y)
    rw [hmul, dF2_add, dF2_mapL, hx, hy, mapDomain_sub, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, mul_one]
    abel

/-! #### The 4-term `ℤ[SG]`-module complex `C3 → C2 → C1 → C0 → ℤ → 0` -/

abbrev C0 : Type := F23 →₀ ℤ
abbrev C1 : Type := (Fin 2 → C0) × (Fin 2 → C0) × (Fin 2 → C0)
abbrev C2 : Type := (Fin 2 × Fin 2 → C0) × (Fin 2 × Fin 2 → C0) × (Fin 2 × Fin 2 → C0)
abbrev C3 : Type := Fin 2 × Fin 2 × Fin 2 → C0

noncomputable def mulLHom : SG →* Module.End ℤ C0 where
  toFun g := Finsupp.lmapDomain ℤ ℤ (fun w : F23 => g.val * w)
  map_one' := by
    apply LinearMap.ext; intro f
    simp only [Finsupp.lmapDomain_apply, Module.End.one_apply, Subgroup.coe_one]
    have : (fun w : F23 => (1 : F23) * w) = id := funext one_mul
    rw [this, Finsupp.mapDomain_id]
  map_mul' g h := by
    apply LinearMap.ext; intro f
    simp only [Finsupp.lmapDomain_apply, Module.End.mul_apply, Subgroup.coe_mul]
    rw [← Finsupp.mapDomain_comp]
    have hcomp : ((fun w : F23 => g.val * w) ∘ (fun w : F23 => h.val * w)) =
        (fun w : F23 => g.val * h.val * w) :=
      funext fun w => (mul_assoc g.val h.val w).symm
    rw [hcomp]

noncomputable instance : Module RZG C0 :=
  Module.compHom C0 (MonoidAlgebra.lift ℤ (Module.End ℤ C0) SG mulLHom).toRingHom

lemma smul_single_C0 (g : SG) (w : F23) (n : ℤ) :
    (MonoidAlgebra.single g (1 : ℤ)) • (Finsupp.single w n : C0) =
      Finsupp.single (g.val * w) n := by
  change ((MonoidAlgebra.lift ℤ (Module.End ℤ C0) SG mulLHom)
    (MonoidAlgebra.single g 1)) (Finsupp.single w n) = _
  rw [MonoidAlgebra.lift_single]
  simp [mulLHom, Finsupp.mapDomain_single]

lemma intCast_smul_RZG {A : Type*} [AddCommGroup A] [Module RZG A] (k : ℤ) (y : A) :
    (k : RZG) • y = k • y := by
  refine Int.induction_on k (by simp) (fun n ih => ?_) (fun n ih => ?_)
  · simp only [Int.cast_add, Int.cast_one, add_smul, one_smul, ih]
  · simp only [Int.cast_sub, Int.cast_one, sub_smul, one_smul, ih]

/-- Build an `RZG`-linear map from a `ℤ`-linear map that commutes with `g.val * ·`. -/
noncomputable def mkRZGLinear {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module RZG M] [Module RZG N] (L : M →ₗ[ℤ] N)
    (hL : ∀ (g : SG) (x : M), L ((MonoidAlgebra.single g (1 : ℤ)) • x) =
      (MonoidAlgebra.single g (1 : ℤ)) • L x) : M →ₗ[RZG] N where
  toFun := L
  map_add' := L.map_add
  map_smul' r x := by
    dsimp only [RingHom.id_apply]
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ h₁ h₂ => simp [add_smul, h₁, h₂]
    | single g c =>
      have hc : ∀ k : ℤ, MonoidAlgebra.single g k = (k : RZG) * MonoidAlgebra.single g (1 : ℤ) := by
        intro k
        refine Int.induction_on k (by simp) (fun n ih => ?_) (fun n ih => ?_)
        · rw [MonoidAlgebra.single_add, Int.cast_add, Int.cast_one, add_mul, one_mul, ih]
        · change (MonoidAlgebra.singleAddHom (R := ℤ) (M := SG) g) (-↑n - 1) = _
          rw [map_sub, Int.cast_sub, Int.cast_one, sub_mul, one_mul]
          exact congrArg (· - MonoidAlgebra.single g 1) ih
      rw [hc c, mul_smul, intCast_smul_RZG, map_zsmul, hL, mul_smul, intCast_smul_RZG]

/-- Free `RZG`-basis lift out of `C0` using the height decomposition `F23 ≃ SG × ℤ`. -/
def toSG (w : F23) : SG :=
  mkSG (w * (1, 1, ga ^ (-ht3 w)))
    (by rw [ht3_mul]; simp [ht3, ht_one, ht_zpow, ht_ga])

lemma toSG_mul_sg (g : SG) (w : F23) : toSG (g.val * w) = g * toSG w := by
  apply Subtype.ext
  simp only [toSG, mkSG, Subgroup.coe_mul, ht3_mul, ht3_sg, zero_add, mul_assoc]

lemma ht3_mul_sg (g : SG) (w : F23) : ht3 (g.val * w) = ht3 w := by
  rw [ht3_mul, ht3_sg, zero_add]

def basePt (m : ℤ) : F23 := (1, 1, ga ^ m)

lemma ht3_basePt (m : ℤ) : ht3 (basePt m) = m := by
  simp [basePt, ht3, ht_one, ht_zpow, ht_ga]

lemma toSG_basePt (m : ℤ) : toSG (basePt m) = 1 := by
  apply Subtype.ext
  change basePt m * (1, 1, ga ^ (-ht3 (basePt m))) = (1, 1, 1)
  rw [ht3_basePt]
  simp only [basePt, Prod.mk_mul_mk, one_mul, ← zpow_add, add_neg_cancel, zpow_zero]

lemma sg_mul_basePt (w : F23) : (toSG w).val * basePt (ht3 w) = w := by
  simp only [toSG, mkSG, basePt, mul_assoc, Prod.mk_mul_mk, one_mul, ← zpow_add,
    neg_add_cancel, zpow_zero]
  exact mul_one w

noncomputable def liftC0 {M : Type*} [AddCommGroup M] [Module RZG M]
    (φ : ℤ → M) : C0 →ₗ[RZG] M :=
  mkRZGLinear
    (Finsupp.lsum ℤ fun w : F23 =>
      LinearMap.toSpanSingleton ℤ M ((MonoidAlgebra.single (toSG w) (1 : ℤ)) • φ (ht3 w)))
    (fun g f => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
      | single w n =>
        rw [smul_single_C0]
        simp only [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, toSG_mul_sg, ht3_mul_sg]
        rw [show MonoidAlgebra.single (g * toSG w) (1 : ℤ) =
            MonoidAlgebra.single g 1 * MonoidAlgebra.single (toSG w) 1 by
          simp [MonoidAlgebra.single_mul_single]]
        rw [mul_smul, smul_comm])

lemma liftC0_single {M : Type*} [AddCommGroup M] [Module RZG M]
    (φ : ℤ → M) (w : F23) :
    liftC0 φ (Finsupp.single w 1) = (MonoidAlgebra.single (toSG w) (1 : ℤ)) • φ (ht3 w) := by
  simp [liftC0, mkRZGLinear]

lemma liftC0_basePt {M : Type*} [AddCommGroup M] [Module RZG M]
    (φ : ℤ → M) (m : ℤ) :
    liftC0 φ (Finsupp.single (basePt m) 1) = φ m := by
  rw [liftC0_single, toSG_basePt, ht3_basePt]
  change (1 : RZG) • φ m = φ m
  exact one_smul _ _

lemma liftC0_surj_lift {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module RZG M] [Module RZG N]
    (p : M →ₗ[RZG] N) (hp : Function.Surjective p) (q : C0 →ₗ[RZG] N) :
    ∃ r : C0 →ₗ[RZG] M, p.comp r = q := by
  choose φ hφ using fun m : ℤ => hp (q (Finsupp.single (basePt m) 1))
  refine ⟨liftC0 φ, ?_⟩
  apply LinearMap.ext; intro f
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single w n =>
    have hw : (Finsupp.single w n : C0) =
        n • ((MonoidAlgebra.single (toSG w) (1 : ℤ)) • Finsupp.single (basePt (ht3 w)) 1) := by
      rw [smul_single_C0, sg_mul_basePt, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hw, map_zsmul, map_zsmul, LinearMap.comp_apply, map_smul, map_smul, map_smul,
      liftC0_basePt, hφ]

/-! #### Coordinate difference operators `D1, D2, D3` and homotopies `s1, s2, s3, p1, p2, p3` -/

noncomputable def rMul1 (g : F2) : C0 →ₗ[RZG] C0 :=
  mkRZGLinear (Finsupp.lmapDomain ℤ ℤ (fun w : F23 => (w.1 * g, w.2.1, w.2.2)))
    (fun h f => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
      | single w n =>
        rw [smul_single_C0]
        simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rw [smul_single_C0]
        congr 1
        refine Prod.ext (mul_assoc _ _ _) (Prod.ext rfl rfl))

noncomputable def rMul2 (g : F2) : C0 →ₗ[RZG] C0 :=
  mkRZGLinear (Finsupp.lmapDomain ℤ ℤ (fun w : F23 => (w.1, w.2.1 * g, w.2.2)))
    (fun h f => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
      | single w n =>
        rw [smul_single_C0]
        simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rw [smul_single_C0]
        congr 1
        refine Prod.ext rfl (Prod.ext (mul_assoc _ _ _) rfl))

noncomputable def rMul3 (g : F2) : C0 →ₗ[RZG] C0 :=
  mkRZGLinear (Finsupp.lmapDomain ℤ ℤ (fun w : F23 => (w.1, w.2.1, w.2.2 * g)))
    (fun h f => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
      | single w n =>
        rw [smul_single_C0]
        simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        rw [smul_single_C0]
        congr 1
        refine Prod.ext rfl (Prod.ext rfl (mul_assoc _ _ _)))

noncomputable def D1 (i : Fin 2) : C0 →ₗ[RZG] C0 := rMul1 (FreeGroup.of i) - LinearMap.id
noncomputable def D2 (j : Fin 2) : C0 →ₗ[RZG] C0 := rMul2 (FreeGroup.of j) - LinearMap.id
noncomputable def D3 (k : Fin 2) : C0 →ₗ[RZG] C0 := rMul3 (FreeGroup.of k) - LinearMap.id

lemma D1_single (i : Fin 2) (w : F23) (n : ℤ) :
    D1 i (Finsupp.single w n) =
      Finsupp.single (w.1 * FreeGroup.of i, w.2.1, w.2.2) n - Finsupp.single w n := by
  simp [D1, rMul1, mkRZGLinear, Finsupp.mapDomain_single]

lemma D2_single (j : Fin 2) (w : F23) (n : ℤ) :
    D2 j (Finsupp.single w n) =
      Finsupp.single (w.1, w.2.1 * FreeGroup.of j, w.2.2) n - Finsupp.single w n := by
  simp [D2, rMul2, mkRZGLinear, Finsupp.mapDomain_single]

lemma D3_single (k : Fin 2) (w : F23) (n : ℤ) :
    D3 k (Finsupp.single w n) =
      Finsupp.single (w.1, w.2.1, w.2.2 * FreeGroup.of k) n - Finsupp.single w n := by
  simp [D3, rMul3, mkRZGLinear, Finsupp.mapDomain_single]

lemma D1_D2_comm (i j : Fin 2) (f : C0) : D1 i (D2 j f) = D2 j (D1 i f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w n => simp only [D1_single, D2_single, map_sub]; abel

lemma D1_D3_comm (i k : Fin 2) (f : C0) : D1 i (D3 k f) = D3 k (D1 i f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w n => simp only [D1_single, D3_single, map_sub]; abel

lemma D2_D3_comm (j k : Fin 2) (f : C0) : D2 j (D3 k f) = D3 k (D2 j f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w n => simp only [D2_single, D3_single, map_sub]; abel

def idToTriv : ℤ →ₗ[ℤ] TrivialZModule SG where
  toFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def trivToInt : TrivialZModule SG →ₗ[ℤ] ℤ where
  toFun := id
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def epsC : C0 →ₗ[RZG] TrivialZModule SG :=
  mkRZGLinear (Finsupp.lsum ℤ fun _ : F23 => idToTriv)
    (fun g f => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [smul_add, map_add, map_add, smul_add, ha, hb]
      | single w n =>
        rw [smul_single_C0]
        simp only [Finsupp.lsum_single]
        change n = (augRingHom SG (MonoidAlgebra.single g (1 : ℤ))) * n
        simp [augRingHom, MonoidAlgebra.lift_single])

lemma epsC_single (w : F23) (n : ℤ) : epsC (Finsupp.single w n) = idToTriv n := by
  simp [epsC, mkRZGLinear]

lemma epsC_surj : Function.Surjective epsC :=
  fun n => ⟨Finsupp.single (1, 1, 1) (trivToInt n), epsC_single _ _⟩

noncomputable def dC1 : C1 →ₗ[RZG] C0 where
  toFun u := ∑ i : Fin 2, D1 i (u.1 i) + ∑ j : Fin 2, D2 j (u.2.1 j) + ∑ k : Fin 2, D3 k (u.2.2 k)
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]; abel
  map_smul' r u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
      ← Finset.smul_sum, smul_add]

noncomputable def dC2 : C2 →ₗ[RZG] C1 where
  toFun v :=
    (fun i => -(∑ j : Fin 2, D2 j (v.2.2 (i, j))) - ∑ k : Fin 2, D3 k (v.2.1 (i, k)),
     fun j => (∑ i : Fin 2, D1 i (v.2.2 (i, j))) - ∑ k : Fin 2, D3 k (v.1 (j, k)),
     fun k => (∑ i : Fin 2, D1 i (v.2.1 (i, k))) + ∑ j : Fin 2, D2 j (v.1 (j, k)))
  map_add' u v := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun k => ?_)) <;>
      (simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]; abel)
  map_smul' r v := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun k => ?_)) <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
        ← Finset.smul_sum, smul_neg, smul_sub, smul_add])

noncomputable def dC3 : C3 →ₗ[RZG] C2 where
  toFun w :=
    (fun p => ∑ i : Fin 2, D1 i (w (i, p.1, p.2)),
     fun p => -(∑ j : Fin 2, D2 j (w (p.1, j, p.2))),
     fun p => ∑ k : Fin 2, D3 k (w (p.1, p.2, k)))
  map_add' u v := by
    refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
    · simp only [Prod.fst_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, map_add, Finset.sum_add_distrib]; abel
    · simp only [Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' r w := by
    refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) (funext fun p => ?_)) <;>
      (simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
        ← Finset.smul_sum, smul_neg])

lemma epsC_dC1 (u : C1) : epsC (dC1 u) = 0 := by
  have h1 : ∀ i f, epsC (D1 i f) = 0 := fun i f => by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single w n => rw [D1_single, map_sub, epsC_single, epsC_single, sub_self]
  have h2 : ∀ j f, epsC (D2 j f) = 0 := fun j f => by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single w n => rw [D2_single, map_sub, epsC_single, epsC_single, sub_self]
  have h3 : ∀ k f, epsC (D3 k f) = 0 := fun k f => by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single w n => rw [D3_single, map_sub, epsC_single, epsC_single, sub_self]
  simp [dC1, h1, h2, h3]

lemma dC1_dC2 (v : C2) : dC1 (dC2 v) = 0 := by
  simp only [dC1, dC2, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_neg, map_add, map_sum]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have h12 : ∑ i : Fin 2, ∑ j : Fin 2, D1 i (D2 j (v.2.2 (i, j))) =
      ∑ j : Fin 2, ∑ i : Fin 2, D2 j (D1 i (v.2.2 (i, j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => D1_D2_comm i j _
  have h13 : ∑ i : Fin 2, ∑ k : Fin 2, D1 i (D3 k (v.2.1 (i, k))) =
      ∑ k : Fin 2, ∑ i : Fin 2, D3 k (D1 i (v.2.1 (i, k))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => D1_D3_comm i k _
  have h23 : ∑ j : Fin 2, ∑ k : Fin 2, D2 j (D3 k (v.1 (j, k))) =
      ∑ k : Fin 2, ∑ j : Fin 2, D3 k (D2 j (v.1 (j, k))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => D2_D3_comm j k _
  rw [h12, h13, h23]; abel

lemma dC2_dC3 (w : C3) : dC2 (dC3 w) = 0 := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun k => ?_))
  · simp only [dC2, dC3, LinearMap.coe_mk, AddHom.coe_mk, map_neg, map_sum,
      Finset.sum_neg_distrib, sub_neg_eq_add]
    have h : ∑ j : Fin 2, ∑ k : Fin 2, D2 j (D3 k (w (i, j, k))) =
        ∑ k : Fin 2, ∑ j : Fin 2, D3 k (D2 j (w (i, j, k))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => D2_D3_comm j k _
    rw [h, neg_add_cancel]; rfl
  · simp only [dC2, dC3, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
    have h : ∑ i : Fin 2, ∑ k : Fin 2, D1 i (D3 k (w (i, j, k))) =
        ∑ k : Fin 2, ∑ i : Fin 2, D3 k (D1 i (w (i, j, k))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => D1_D3_comm i k _
    rw [h, sub_self]; rfl
  · simp only [dC2, dC3, LinearMap.coe_mk, AddHom.coe_mk, map_neg, map_sum,
      Finset.sum_neg_distrib]
    have h : ∑ i : Fin 2, ∑ j : Fin 2, D1 i (D2 j (w (i, j, k))) =
        ∑ j : Fin 2, ∑ i : Fin 2, D2 j (D1 i (w (i, j, k))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => D1_D2_comm i j _
    rw [h, neg_add_cancel]; rfl

/-! #### Explicit `ℤ`-linear contracting homotopies `S0, S1, S2` for `C_•` -/

noncomputable def s1 (i : Fin 2) : C0 →ₗ[ℤ] C0 :=
  Finsupp.lsum ℤ fun w : F23 =>
    LinearMap.toSpanSingleton ℤ C0 ((sF2 w.1 i).mapDomain (fun x => (x, w.2.1, w.2.2)))

noncomputable def s2 (j : Fin 2) : C0 →ₗ[ℤ] C0 :=
  Finsupp.lsum ℤ fun w : F23 =>
    LinearMap.toSpanSingleton ℤ C0 ((sF2 w.2.1 j).mapDomain (fun y => (w.1, y, w.2.2)))

noncomputable def s3 (k : Fin 2) : C0 →ₗ[ℤ] C0 :=
  Finsupp.lsum ℤ fun w : F23 =>
    LinearMap.toSpanSingleton ℤ C0 ((sF2 w.2.2 k).mapDomain (fun z => (w.1, w.2.1, z)))

noncomputable def p1 : C0 →ₗ[ℤ] C0 :=
  Finsupp.lmapDomain ℤ ℤ (fun w : F23 => (1, w.2.1, w.2.2))

noncomputable def p2 : C0 →ₗ[ℤ] C0 :=
  Finsupp.lmapDomain ℤ ℤ (fun w : F23 => (w.1, 1, w.2.2))

noncomputable def p3 : C0 →ₗ[ℤ] C0 :=
  Finsupp.lmapDomain ℤ ℤ (fun w : F23 => (w.1, w.2.1, 1))

lemma sum_D1_s1 (f : C0) : ∑ i : Fin 2, D1 i (s1 i f) = f - p1 f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]; abel
  | single w n =>
    let emb : F2 → F23 := fun x => (x, w.2.1, w.2.2)
    have h1 : ∀ i, D1 i ((sF2 w.1 i).mapDomain emb) =
        Finsupp.lmapDomain ℤ ℤ emb (((sF2 w.1 i).mapDomain (· * FreeGroup.of i)) - sF2 w.1 i) :=
      fun i => by
        simp only [D1, rMul1, mkRZGLinear, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, Finsupp.lmapDomain_apply, mapDomain_sub, emb]
        rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
    simp only [s1, p1, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_zsmul, ← Finset.smul_sum]
    change n • ∑ i : Fin 2, D1 i ((sF2 w.1 i).mapDomain emb) = _
    simp only [h1, ← map_sum]
    change n • (dF2 (sF2 w.1)).mapDomain emb = _
    rw [dF2_sF2, mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma sum_D2_s2 (f : C0) : ∑ j : Fin 2, D2 j (s2 j f) = f - p2 f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]; abel
  | single w n =>
    let emb : F2 → F23 := fun y => (w.1, y, w.2.2)
    have h2 : ∀ j, D2 j ((sF2 w.2.1 j).mapDomain emb) =
        Finsupp.lmapDomain ℤ ℤ emb
          (((sF2 w.2.1 j).mapDomain (· * FreeGroup.of j)) - sF2 w.2.1 j) :=
      fun j => by
        simp only [D2, rMul2, mkRZGLinear, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, Finsupp.lmapDomain_apply, mapDomain_sub, emb]
        rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
    simp only [s2, p2, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_zsmul, ← Finset.smul_sum]
    change n • ∑ j : Fin 2, D2 j ((sF2 w.2.1 j).mapDomain emb) = _
    simp only [h2, ← map_sum]
    change n • (dF2 (sF2 w.2.1)).mapDomain emb = _
    rw [dF2_sF2, mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma sum_D3_s3 (f : C0) : ∑ k : Fin 2, D3 k (s3 k f) = f - p3 f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finset.sum_add_distrib, ha, hb]; abel
  | single w n =>
    let emb : F2 → F23 := fun z => (w.1, w.2.1, z)
    have h3 : ∀ k, D3 k ((sF2 w.2.2 k).mapDomain emb) =
        Finsupp.lmapDomain ℤ ℤ emb
          (((sF2 w.2.2 k).mapDomain (· * FreeGroup.of k)) - sF2 w.2.2 k) :=
      fun k => by
        simp only [D3, rMul3, mkRZGLinear, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_apply, Finsupp.lmapDomain_apply, mapDomain_sub, emb]
        rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]; rfl
    simp only [s3, p3, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_zsmul, ← Finset.smul_sum]
    change n • ∑ k : Fin 2, D3 k ((sF2 w.2.2 k).mapDomain emb) = _
    simp only [h3, ← map_sum]
    change n • (dF2 (sF2 w.2.2)).mapDomain emb = _
    rw [dF2_sF2, mapDomain_sub, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]

lemma s1_D1 (i' i : Fin 2) (f : C0) : s1 i' (D1 i f) = if i' = i then f else 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; split_ifs <;> simp
  | single w n =>
    simp only [D1_single, map_sub, s1, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
      sF2_mul, sF2_of]
    split_ifs with h
    · simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, mul_one, smul_add,
        add_sub_cancel_left, Finsupp.smul_single, smul_eq_mul, mul_one]
    · simp

lemma s2_D2 (j' j : Fin 2) (f : C0) : s2 j' (D2 j f) = if j' = j then f else 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; split_ifs <;> simp
  | single w n =>
    simp only [D2_single, map_sub, s2, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
      sF2_mul, sF2_of]
    split_ifs with h
    · simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, mul_one, smul_add,
        add_sub_cancel_left, Finsupp.smul_single, smul_eq_mul, mul_one]
    · simp

lemma s3_D3 (k' k : Fin 2) (f : C0) : s3 k' (D3 k f) = if k' = k then f else 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; split_ifs <;> simp
  | single w n =>
    simp only [D3_single, map_sub, s3, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
      sF2_mul, sF2_of]
    split_ifs with h
    · simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, mul_one, smul_add,
        add_sub_cancel_left, Finsupp.smul_single, smul_eq_mul, mul_one]
    · simp

lemma p1_D1 (i : Fin 2) (f : C0) : p1 (D1 i f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w n => simp [D1_single, map_sub, p1, Finsupp.mapDomain_single]

lemma p2_D2 (j : Fin 2) (f : C0) : p2 (D2 j f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w n => simp [D2_single, map_sub, p2, Finsupp.mapDomain_single]

lemma s1_D2_comm (i j : Fin 2) (f : C0) : s1 i (D2 j f) = D2 j (s1 i f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w n =>
    simp only [D2_single, map_sub, s1, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
    rw [map_zsmul, ← smul_sub]
    congr 1
    simp only [D2, rMul2, mkRZGLinear, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply, Finsupp.lmapDomain_apply]
    rw [← Finsupp.mapDomain_comp]; rfl

lemma s1_D3_comm (i k : Fin 2) (f : C0) : s1 i (D3 k f) = D3 k (s1 i f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w n =>
    simp only [D3_single, map_sub, s1, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
    rw [map_zsmul, ← smul_sub]
    congr 1
    simp only [D3, rMul3, mkRZGLinear, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply, Finsupp.lmapDomain_apply]
    rw [← Finsupp.mapDomain_comp]; rfl

lemma p1_D2_comm (j : Fin 2) (f : C0) : p1 (D2 j f) = D2 j (p1 f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w n => simp [D2_single, map_sub, p1, Finsupp.mapDomain_single]

lemma p1_D3_comm (k : Fin 2) (f : C0) : p1 (D3 k f) = D3 k (p1 f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w n => simp [D3_single, map_sub, p1, Finsupp.mapDomain_single]

lemma p2_D3_comm (k : Fin 2) (f : C0) : p2 (D3 k f) = D3 k (p2 f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w n => simp [D3_single, map_sub, p2, Finsupp.mapDomain_single]

lemma s2_D3_comm (j k : Fin 2) (f : C0) : s2 j (D3 k f) = D3 k (s2 j f) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single w n =>
    simp only [D3_single, map_sub, s2, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
    rw [map_zsmul, ← smul_sub]
    congr 1
    simp only [D3, rMul3, mkRZGLinear, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply, Finsupp.lmapDomain_apply]
    rw [← Finsupp.mapDomain_comp]; rfl

lemma p3_p2_p1 (f : C0) : p3 (p2 (p1 f)) = Finsupp.single (1, 1, 1) (trivToInt (epsC f)) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, Finsupp.single_add]
  | single w n =>
    simp only [p1, p2, p3, epsC_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl

noncomputable def S0 (f : C0) : C1 :=
  (fun i => s1 i f, fun j => s2 j (p1 f), fun k => s3 k (p2 (p1 f)))
noncomputable def S1 (u : C1) : C2 :=
  (fun p => s2 p.1 (p1 (u.2.2 p.2)), fun p => s1 p.1 (u.2.2 p.2), fun p => s1 p.1 (u.2.1 p.2))
noncomputable def S2 (v : C2) : C3 := fun t => s1 t.1 (v.1 (t.2.1, t.2.2))

lemma exact_C0 (f : C0) (hf : epsC f = 0) : dC1 (S0 f) = f := by
  simp only [dC1, S0, LinearMap.coe_mk, AddHom.coe_mk, sum_D1_s1, sum_D2_s2, sum_D3_s3, p3_p2_p1,
    hf, map_zero, Finsupp.single_zero, sub_zero]
  abel

lemma exact_C1 (u : C1) (hu : dC1 u = 0) : dC2 (S1 u) = u := by
  have h1 : dC2 (S1 u) + S0 (dC1 u) = u := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun k => ?_))
    · simp only [Prod.fst_add, Pi.add_apply, dC2, S1, S0, dC1, LinearMap.coe_mk, AddHom.coe_mk,
        map_add, map_sum, s1_D1, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        s1_D2_comm, s1_D3_comm]
      abel
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, dC2, S1, S0, dC1, LinearMap.coe_mk,
        AddHom.coe_mk, sum_D1_s1, map_add, map_sum, p1_D1, p1_D2_comm, p1_D3_comm,
        Finset.sum_const_zero, zero_add, s2_D2, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        s2_D3_comm]
      abel
    · simp only [Prod.snd_add, Pi.add_apply, dC2, S1, S0, dC1, LinearMap.coe_mk, AddHom.coe_mk,
        sum_D1_s1, sum_D2_s2, map_add, map_sum, p1_D1, p1_D2_comm, p1_D3_comm, p2_D2, p2_D3_comm,
        Finset.sum_const_zero, zero_add, s3_D3, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      abel
  rw [hu] at h1
  have hS0 : S0 0 = 0 := by
    refine Prod.ext (funext fun _ => ?_) (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)) <;>
      simp [S0]
  rw [hS0, add_zero] at h1; exact h1

lemma exact_C2 (v : C2) (hv : dC2 v = 0) : dC3 (S2 v) = v := by
  have h2 : dC3 (S2 v) + S1 (dC2 v) = v := by
    refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
    · simp only [Prod.fst_add, Pi.add_apply, dC3, S2, S1, dC2, LinearMap.coe_mk, AddHom.coe_mk,
        sum_D1_s1, map_add, map_sum, p1_D1, p1_D2_comm, Finset.sum_const_zero, zero_add,
        s2_D2, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      abel
    · simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, dC3, S2, S1, dC2, LinearMap.coe_mk,
        AddHom.coe_mk, map_add, map_sum, s1_D1, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        s1_D2_comm]
      abel
    · simp only [Prod.snd_add, Pi.add_apply, dC3, S2, S1, dC2, LinearMap.coe_mk, AddHom.coe_mk,
        map_sub, map_sum, s1_D1, Finset.sum_ite_eq, Finset.mem_univ, ite_true, s1_D3_comm]
      abel
  rw [hv] at h2
  have hS1 : S1 0 = 0 := by
    refine Prod.ext (funext fun _ => ?_) (Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)) <;>
      simp [S1]
  rw [hS1, add_zero] at h2; exact h2

lemma dC3_injective : Function.Injective dC3 := by
  intro w₁ w₂ hw
  have h : ∀ w : C3, S2 (dC3 w) = w := fun w => by
    funext ⟨i, j, k⟩
    simp only [S2, dC3, LinearMap.coe_mk, AddHom.coe_mk, map_sum, s1_D1, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [← h w₁, ← h w₂, hw]

/-! #### Free lifting out of `C1, C2, C3` and Comparison Theorem proving `¬ IsTypeFP 3 SG` -/

lemma liftC1_surj_lift {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module RZG M] [Module RZG N]
    (p : M →ₗ[RZG] N) (hp : Function.Surjective p) (q : C1 →ₗ[RZG] N) :
    ∃ r : C1 →ₗ[RZG] M, p.comp r = q := by
  let in1 (i : Fin 2) : C0 →ₗ[RZG] C1 :=
    (LinearMap.inl RZG _ _).comp (LinearMap.single RZG (fun _ : Fin 2 => C0) i)
  let in2 (j : Fin 2) : C0 →ₗ[RZG] C1 :=
    (LinearMap.inr RZG _ _).comp ((LinearMap.inl RZG _ _).comp
      (LinearMap.single RZG (fun _ : Fin 2 => C0) j))
  let in3 (k : Fin 2) : C0 →ₗ[RZG] C1 :=
    (LinearMap.inr RZG _ _).comp ((LinearMap.inr RZG _ _).comp
      (LinearMap.single RZG (fun _ : Fin 2 => C0) k))
  choose r1 hr1 using fun i => liftC0_surj_lift p hp (q.comp (in1 i))
  choose r2 hr2 using fun j => liftC0_surj_lift p hp (q.comp (in2 j))
  choose r3 hr3 using fun k => liftC0_surj_lift p hp (q.comp (in3 k))
  refine ⟨{
    toFun := fun u => ∑ i, r1 i (u.1 i) + ∑ j, r2 j (u.2.1 j) + ∑ k, r3 k (u.2.2 k)
    map_add' := fun u v => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]; abel
    map_smul' := fun c u => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
        ← Finset.smul_sum, smul_add]
  }, ?_⟩
  apply LinearMap.ext; intro u
  have hu : u = ∑ i, in1 i (u.1 i) + ∑ j, in2 j (u.2.1 j) + ∑ k, in3 k (u.2.2 k) := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun k => ?_)) <;>
      simp only [in1, in2, in3, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
        LinearMap.single_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
        Finset.sum_apply, Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero, zero_add,
        Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hcomp : p (∑ i, r1 i (u.1 i) + ∑ j, r2 j (u.2.1 j) + ∑ k, r3 k (u.2.2 k)) =
      ∑ i, (p.comp (r1 i)) (u.1 i) + ∑ j, (p.comp (r2 j)) (u.2.1 j) +
        ∑ k, (p.comp (r3 k)) (u.2.2 k) := by simp
  rw [LinearMap.comp_apply]
  change p (∑ i, r1 i (u.1 i) + ∑ j, r2 j (u.2.1 j) + ∑ k, r3 k (u.2.2 k)) = q u
  rw [hcomp]
  simp only [hr1, hr2, hr3, LinearMap.comp_apply, ← map_sum, ← map_add, ← hu]

lemma liftC2_surj_lift {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module RZG M] [Module RZG N]
    (p : M →ₗ[RZG] N) (hp : Function.Surjective p) (q : C2 →ₗ[RZG] N) :
    ∃ r : C2 →ₗ[RZG] M, p.comp r = q := by
  let in1 (a : Fin 2 × Fin 2) : C0 →ₗ[RZG] C2 :=
    (LinearMap.inl RZG _ _).comp (LinearMap.single RZG (fun _ : Fin 2 × Fin 2 => C0) a)
  let in2 (a : Fin 2 × Fin 2) : C0 →ₗ[RZG] C2 :=
    (LinearMap.inr RZG _ _).comp ((LinearMap.inl RZG _ _).comp
      (LinearMap.single RZG (fun _ : Fin 2 × Fin 2 => C0) a))
  let in3 (a : Fin 2 × Fin 2) : C0 →ₗ[RZG] C2 :=
    (LinearMap.inr RZG _ _).comp ((LinearMap.inr RZG _ _).comp
      (LinearMap.single RZG (fun _ : Fin 2 × Fin 2 => C0) a))
  choose r1 hr1 using fun a => liftC0_surj_lift p hp (q.comp (in1 a))
  choose r2 hr2 using fun a => liftC0_surj_lift p hp (q.comp (in2 a))
  choose r3 hr3 using fun a => liftC0_surj_lift p hp (q.comp (in3 a))
  refine ⟨{
    toFun := fun u => ∑ a, r1 a (u.1 a) + ∑ a, r2 a (u.2.1 a) + ∑ a, r3 a (u.2.2 a)
    map_add' := fun u v => by
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add, Finset.sum_add_distrib]; abel
    map_smul' := fun c u => by
      simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul, RingHom.id_apply,
        ← Finset.smul_sum, smul_add]
  }, ?_⟩
  apply LinearMap.ext; intro u
  have hu : u = ∑ a, in1 a (u.1 a) + ∑ a, in2 a (u.2.1 a) + ∑ a, in3 a (u.2.2 a) := by
    refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun a => ?_) (funext fun a => ?_)) <;>
      simp only [in1, in2, in3, LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
        LinearMap.single_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum,
        Finset.sum_apply, Pi.add_apply, Pi.zero_apply, Finset.sum_const_zero, add_zero, zero_add,
        Pi.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hcomp : p (∑ a, r1 a (u.1 a) + ∑ a, r2 a (u.2.1 a) + ∑ a, r3 a (u.2.2 a)) =
      ∑ a, (p.comp (r1 a)) (u.1 a) + ∑ a, (p.comp (r2 a)) (u.2.1 a) +
        ∑ a, (p.comp (r3 a)) (u.2.2 a) := by simp
  rw [LinearMap.comp_apply]
  change p (∑ a, r1 a (u.1 a) + ∑ a, r2 a (u.2.1 a) + ∑ a, r3 a (u.2.2 a)) = q u
  rw [hcomp]
  simp only [hr1, hr2, hr3, LinearMap.comp_apply, ← map_sum, ← map_add, ← hu]

lemma liftC3_surj_lift {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module RZG M] [Module RZG N]
    (p : M →ₗ[RZG] N) (hp : Function.Surjective p) (q : C3 →ₗ[RZG] N) :
    ∃ r : C3 →ₗ[RZG] M, p.comp r = q := by
  let inT (t : Fin 2 × Fin 2 × Fin 2) : C0 →ₗ[RZG] C3 :=
    LinearMap.single RZG (fun _ : Fin 2 × Fin 2 × Fin 2 => C0) t
  choose rT hrT using fun t => liftC0_surj_lift p hp (q.comp (inT t))
  refine ⟨{
    toFun := fun w => ∑ t, rT t (w t)
    map_add' := fun u v => by simp [Finset.sum_add_distrib]
    map_smul' := fun c u => by simp [← Finset.smul_sum]
  }, ?_⟩
  apply LinearMap.ext; intro w
  have hw : w = ∑ t, inT t (w t) := by
    funext t
    simp only [inT, LinearMap.single_apply, Finset.sum_apply, Pi.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [LinearMap.comp_apply]
  change p (∑ t, rT t (w t)) = q w
  rw [map_sum]
  have h1 : ∑ t, p (rT t (w t)) = ∑ t, (p.comp (rT t)) (w t) := rfl
  rw [h1]
  simp only [hrT, LinearMap.comp_apply, ← map_sum, ← hw]

/-- Trivial `RZG`-module `ZMod 2`. -/
def Z2Mod : Type := ZMod 2
instance : CommRing Z2Mod := inferInstanceAs (CommRing (ZMod 2))
instance : Finite Z2Mod := inferInstanceAs (Finite (ZMod 2))
instance : CharP Z2Mod 2 := inferInstanceAs (CharP (ZMod 2) 2)
instance : Nontrivial Z2Mod := inferInstanceAs (Nontrivial (ZMod 2))
noncomputable def augZ2 : RZG →+* Z2Mod := (Int.castRingHom Z2Mod).comp (augRingHom SG)
noncomputable instance : Module RZG Z2Mod := Module.compHom Z2Mod augZ2

lemma augZ2_single_one (g : SG) : augZ2 (MonoidAlgebra.single g (1 : ℤ)) = 1 := by
  simp [augZ2, augRingHom, MonoidAlgebra.lift_single]

lemma smul_Z2Mod_single (g : SG) (x : Z2Mod) :
    (MonoidAlgebra.single g (1 : ℤ)) • x = x := by
  change augZ2 (MonoidAlgebra.single g (1 : ℤ)) * x = x
  rw [augZ2_single_one, one_mul]

/-- The 3-cohomology functional `Φ_m : Hom_{ℤ[SG]}(C3, ZMod 2) → ZMod 2` summing over the 8
corners at height `m`. -/
noncomputable def phi3 (m : ℤ) (β : C3 →ₗ[RZG] Z2Mod) : Z2Mod :=
  ∑ t : Fin 2 × Fin 2 × Fin 2, β (Pi.single t (Finsupp.single (basePt m) 1))

lemma phi3_comp_dC3 (m : ℤ) (α : C2 →ₗ[RZG] Z2Mod) : phi3 m (α.comp dC3) = 0 := by
  have hEval : ∀ (g : F23) (L : C0 →ₗ[RZG] Z2Mod),
      L (Finsupp.single g 1) = L (Finsupp.single (basePt (ht3 g)) 1) := by
    intro g L
    have hg : (Finsupp.single g 1 : C0) =
        (MonoidAlgebra.single (toSG g) (1 : ℤ)) • Finsupp.single (basePt (ht3 g)) 1 := by
      rw [smul_single_C0, sg_mul_basePt]
    rw [hg, map_smul, smul_Z2Mod_single]
  have hD1 : ∀ (i : Fin 2) (L : C0 →ₗ[RZG] Z2Mod),
      L (D1 i (Finsupp.single (basePt m) 1)) =
        L (Finsupp.single (basePt (m + 1)) 1) - L (Finsupp.single (basePt m) 1) := by
    intro i L
    rw [D1_single, map_sub, hEval _ L]
    have hht : ht3 ((basePt m).1 * FreeGroup.of i, (basePt m).2.1, (basePt m).2.2) = m + 1 := by
      simp [basePt, ht3, ht_of, ht_one, ht_zpow, ht_ga]; ring
    rw [hht]
  have hD2 : ∀ (j : Fin 2) (L : C0 →ₗ[RZG] Z2Mod),
      L (D2 j (Finsupp.single (basePt m) 1)) =
        L (Finsupp.single (basePt (m + 1)) 1) - L (Finsupp.single (basePt m) 1) := by
    intro j L
    rw [D2_single, map_sub, hEval _ L]
    have hht : ht3 ((basePt m).1, (basePt m).2.1 * FreeGroup.of j, (basePt m).2.2) = m + 1 := by
      simp [basePt, ht3, ht_of, ht_one, ht_zpow, ht_ga]; ring
    rw [hht]
  have hD3 : ∀ (k : Fin 2) (L : C0 →ₗ[RZG] Z2Mod),
      L (D3 k (Finsupp.single (basePt m) 1)) =
        L (Finsupp.single (basePt (m + 1)) 1) - L (Finsupp.single (basePt m) 1) := by
    intro k L
    rw [D3_single, map_sub, hEval _ L]
    have hht : ht3 ((basePt m).1, (basePt m).2.1, (basePt m).2.2 * FreeGroup.of k) = m + 1 := by
      simp [basePt, ht3, ht_mul, ht_of, ht_one, ht_zpow, ht_ga]
    rw [hht]
  let α1 (a : Fin 2 × Fin 2) : C0 →ₗ[RZG] Z2Mod :=
    α.comp ((LinearMap.inl RZG _ _).comp (LinearMap.single RZG (fun _ : Fin 2 × Fin 2 => C0) a))
  let α2 (a : Fin 2 × Fin 2) : C0 →ₗ[RZG] Z2Mod :=
    α.comp ((LinearMap.inr RZG _ _).comp ((LinearMap.inl RZG _ _).comp
      (LinearMap.single RZG (fun _ : Fin 2 × Fin 2 => C0) a)))
  let α3 (a : Fin 2 × Fin 2) : C0 →ₗ[RZG] Z2Mod :=
    α.comp ((LinearMap.inr RZG _ _).comp ((LinearMap.inr RZG _ _).comp
      (LinearMap.single RZG (fun _ : Fin 2 × Fin 2 => C0) a)))
  have hterm : ∀ t : Fin 2 × Fin 2 × Fin 2,
      (α.comp dC3) (Pi.single t (Finsupp.single (basePt m) 1)) =
        α1 (t.2.1, t.2.2) (D1 t.1 (Finsupp.single (basePt m) 1)) -
        α2 (t.1, t.2.2) (D2 t.2.1 (Finsupp.single (basePt m) 1)) +
        α3 (t.1, t.2.1) (D3 t.2.2 (Finsupp.single (basePt m) 1)) := by
    intro ⟨i, j, k⟩
    have hd : dC3 (Pi.single (i, j, k) (Finsupp.single (basePt m) 1)) =
        (Pi.single (j, k) (D1 i (Finsupp.single (basePt m) 1)), 0, 0) -
        (0, Pi.single (i, k) (D2 j (Finsupp.single (basePt m) 1)), 0) +
        (0, 0, Pi.single (i, j) (D3 k (Finsupp.single (basePt m) 1))) := by
      refine Prod.ext (funext fun ⟨j', k'⟩ => ?_)
        (Prod.ext (funext fun ⟨i', k'⟩ => ?_) (funext fun ⟨i', j'⟩ => ?_))
      · simp only [dC3, LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.fst_sub,
          Pi.add_apply, Pi.zero_apply, sub_zero, add_zero, Pi.single_apply, Prod.mk.injEq]
        by_cases hj : j' = j <;> by_cases hk : k' = k <;> simp [hj, hk]
        fin_cases i <;> simp
      · simp only [dC3, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.snd_sub,
          Prod.fst_add, Prod.fst_sub, Pi.add_apply, Pi.zero_apply, zero_sub,
          add_zero, Pi.single_apply, Prod.mk.injEq]
        by_cases hi : i' = i <;> by_cases hk : k' = k <;> simp [hi, hk]
        fin_cases j <;> simp
      · simp only [dC3, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add, Prod.snd_sub,
          Pi.add_apply, Pi.zero_apply, sub_zero, zero_add, Pi.single_apply, Prod.mk.injEq]
        by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [hi, hj]
        fin_cases k <;> simp
    rw [LinearMap.comp_apply, hd, map_add, map_sub]
    rfl
  simp only [phi3, hterm, hD1, hD2, hD3]
  have hsum2 : ∀ f : Fin 2 → Z2Mod, f 0 = f 1 → ∑ i : Fin 2, f i = 0 := by
    intro f hf; rw [Fin.sum_univ_two, hf]; exact CharTwo.add_self_eq_zero _
  have hs1 : ∑ t : Fin 2 × Fin 2 × Fin 2,
      (α1 (t.2.1, t.2.2) (Finsupp.single (basePt (m + 1)) 1) -
       α1 (t.2.1, t.2.2) (Finsupp.single (basePt m) 1)) = 0 := by
    rw [Fintype.sum_prod_type]
    have : ∀ p : Fin 2 × Fin 2, ∑ _i : Fin 2,
        (α1 p (Finsupp.single (basePt (m + 1)) 1) - α1 p (Finsupp.single (basePt m) 1)) = 0 :=
      fun p => hsum2 _ rfl
    rw [Finset.sum_comm]; simp [this]
  have hs2 : ∑ t : Fin 2 × Fin 2 × Fin 2,
      (α2 (t.1, t.2.2) (Finsupp.single (basePt (m + 1)) 1) -
       α2 (t.1, t.2.2) (Finsupp.single (basePt m) 1)) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => hsum2 _ rfl
  have hs3 : ∑ t : Fin 2 × Fin 2 × Fin 2,
      (α3 (t.1, t.2.1) (Finsupp.single (basePt (m + 1)) 1) -
       α3 (t.1, t.2.1) (Finsupp.single (basePt m) 1)) = 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun j _ => hsum2 _ rfl
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hs2, hs3]; simp

noncomputable def beta3 (m₀ : ℤ) : C3 →ₗ[RZG] Z2Mod :=
  (liftC0 (fun m => if m = m₀ then (1 : Z2Mod) else 0)).comp
    (LinearMap.proj (R := RZG) (φ := fun _ : Fin 2 × Fin 2 × Fin 2 => C0) (0, 0, 0))

lemma phi3_beta3 (m m₀ : ℤ) : phi3 m (beta3 m₀) = if m = m₀ then 1 else 0 := by
  simp only [phi3, beta3, LinearMap.comp_apply, LinearMap.proj_apply, Pi.single_apply]
  rw [Finset.sum_eq_single (0, 0, 0)]
  · simp [liftC0_basePt]
  · intro t _ ht; simp [ht.symm]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem not_isTypeFP_three : ¬ IsTypeFP 3 SG := by
  rintro ⟨P, hA, hM, d, ε, hFin, hProj, hSurj, hEx0, hEx⟩
  have hEx0' : LinearMap.range (d 0) = LinearMap.ker ε := hEx0 (by decide)
  have hEx1 : LinearMap.range (d 1) = LinearMap.ker (d 0) := hEx 0 (by decide)
  have hEx2 : LinearMap.range (d 2) = LinearMap.ker (d 1) := hEx 1 (by decide)
  -- Helper: lift any map from a projective module into ker(L) along a map with range = ker(L).
  have projLift : ∀ {A B Q : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup Q]
      [Module RZG A] [Module RZG B] [Module RZG Q] [Module.Projective RZG Q]
      (p : A →ₗ[RZG] B) (q : Q →ₗ[RZG] B), (∀ x, q x ∈ LinearMap.range p) →
      ∃ r : Q →ₗ[RZG] A, p.comp r = q := by
    intro A B Q _ _ _ _ _ _ _ p q hq
    let q' : Q →ₗ[RZG] LinearMap.range p := q.codRestrict (LinearMap.range p) hq
    obtain ⟨r, hr⟩ := Module.projective_lifting_property p.rangeRestrict q'
      p.surjective_rangeRestrict
    refine ⟨r, ?_⟩
    apply LinearMap.ext; intro x
    have := congr_arg Subtype.val (LinearMap.congr_fun hr x)
    exact this
  -- 1. Build chain map f : P_• → C_•
  obtain ⟨f0, hf0⟩ := Module.projective_lifting_property epsC ε epsC_surj
  obtain ⟨f1, hf1⟩ := projLift dC1 (f0.comp (d 0)) (fun x => by
    refine ⟨S0 (f0 (d 0 x)), exact_C0 _ ?_⟩
    have hx : d 0 x ∈ LinearMap.ker ε := by rw [← hEx0']; exact ⟨x, rfl⟩
    calc epsC (f0 (d 0 x)) = (epsC.comp f0) (d 0 x) := rfl
      _ = ε (d 0 x) := by rw [hf0]
      _ = 0 := hx)
  obtain ⟨f2, hf2⟩ := projLift dC2 (f1.comp (d 1)) (fun x => by
    refine ⟨S1 (f1 (d 1 x)), exact_C1 _ ?_⟩
    have hx : d 1 x ∈ LinearMap.ker (d 0) := by rw [← hEx1]; exact ⟨x, rfl⟩
    calc dC1 (f1 (d 1 x)) = (dC1.comp f1) (d 1 x) := rfl
      _ = f0 (d 0 (d 1 x)) := by rw [hf1]; rfl
      _ = f0 0 := by rw [LinearMap.mem_ker.mp hx]
      _ = 0 := map_zero f0)
  obtain ⟨f3, hf3⟩ := projLift dC3 (f2.comp (d 2)) (fun x => by
    refine ⟨S2 (f2 (d 2 x)), exact_C2 _ ?_⟩
    have hx : d 2 x ∈ LinearMap.ker (d 1) := by rw [← hEx2]; exact ⟨x, rfl⟩
    calc dC2 (f2 (d 2 x)) = (dC2.comp f2) (d 2 x) := rfl
      _ = f1 (d 1 (d 2 x)) := by rw [hf2]; rfl
      _ = f1 0 := by rw [LinearMap.mem_ker.mp hx]
      _ = 0 := map_zero f1)
  -- 2. Build chain map g : C_• → P_•
  obtain ⟨g0, hg0⟩ := liftC0_surj_lift ε hSurj epsC
  obtain ⟨g1, hg1⟩ := liftC1_surj_lift (d 0).rangeRestrict (d 0).surjective_rangeRestrict
    ((g0.comp dC1).codRestrict (LinearMap.range (d 0)) (fun u => by
      rw [hEx0', LinearMap.mem_ker]
      calc ε (g0 (dC1 u)) = (ε.comp g0) (dC1 u) := rfl
        _ = epsC (dC1 u) := by rw [hg0]
        _ = 0 := epsC_dC1 u))
  have hg1' : (d 0).comp g1 = g0.comp dC1 := by
    apply LinearMap.ext; intro u
    exact congr_arg Subtype.val (LinearMap.congr_fun hg1 u)
  obtain ⟨g2, hg2⟩ := liftC2_surj_lift (d 1).rangeRestrict (d 1).surjective_rangeRestrict
    ((g1.comp dC2).codRestrict (LinearMap.range (d 1)) (fun v => by
      rw [hEx1, LinearMap.mem_ker]
      calc d 0 (g1 (dC2 v)) = ((d 0).comp g1) (dC2 v) := rfl
        _ = g0 (dC1 (dC2 v)) := by rw [hg1']; rfl
        _ = g0 0 := by rw [dC1_dC2]
        _ = 0 := map_zero g0))
  have hg2' : (d 1).comp g2 = g1.comp dC2 := by
    apply LinearMap.ext; intro v
    exact congr_arg Subtype.val (LinearMap.congr_fun hg2 v)
  obtain ⟨g3, hg3⟩ := liftC3_surj_lift (d 2).rangeRestrict (d 2).surjective_rangeRestrict
    ((g2.comp dC3).codRestrict (LinearMap.range (d 2)) (fun w => by
      rw [hEx2, LinearMap.mem_ker]
      calc d 1 (g2 (dC3 w)) = ((d 1).comp g2) (dC3 w) := rfl
        _ = g1 (dC2 (dC3 w)) := by rw [hg2']; rfl
        _ = g1 0 := by rw [dC2_dC3]
        _ = 0 := map_zero g1))
  have hg3' : (d 2).comp g3 = g2.comp dC3 := by
    apply LinearMap.ext; intro w
    exact congr_arg Subtype.val (LinearMap.congr_fun hg3 w)
  -- 3. Build chain homotopy h0 : C0 → C1, h1 : C1 → C2, h2 : C2 → C3 for f ∘ g - id
  obtain ⟨h0, hh0⟩ := liftC0_surj_lift dC1.rangeRestrict dC1.surjective_rangeRestrict
    ((f0.comp g0 - (LinearMap.id : C0 →ₗ[RZG] C0)).codRestrict (LinearMap.range dC1) (fun x => by
      refine ⟨S0 ((f0.comp g0 - (LinearMap.id : C0 →ₗ[RZG] C0)) x), exact_C0 _ ?_⟩
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub]
      have : epsC (f0 (g0 x)) = epsC x := by
        calc epsC (f0 (g0 x)) = (epsC.comp f0) (g0 x) := rfl
          _ = ε (g0 x) := by rw [hf0]
          _ = (ε.comp g0) x := rfl
          _ = epsC x := by rw [hg0]
      rw [this, sub_self]))
  have hh0' : dC1.comp h0 = f0.comp g0 - LinearMap.id := by
    apply LinearMap.ext; intro x
    exact congr_arg Subtype.val (LinearMap.congr_fun hh0 x)
  obtain ⟨h1, hh1⟩ := liftC1_surj_lift dC2.rangeRestrict dC2.surjective_rangeRestrict
    ((f1.comp g1 - (LinearMap.id : C1 →ₗ[RZG] C1) - h0.comp dC1).codRestrict
      (LinearMap.range dC2) (fun u => by
      refine ⟨S1 ((f1.comp g1 - (LinearMap.id : C1 →ₗ[RZG] C1) - h0.comp dC1) u), exact_C1 _ ?_⟩
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub]
      have hA : dC1 (f1 (g1 u)) = f0 (g0 (dC1 u)) := by
        calc dC1 (f1 (g1 u)) = (dC1.comp f1) (g1 u) := rfl
          _ = f0 (d 0 (g1 u)) := by rw [hf1]; rfl
          _ = f0 (((d 0).comp g1) u) := rfl
          _ = f0 (g0 (dC1 u)) := by rw [hg1']; rfl
      have hB : dC1 (h0 (dC1 u)) = f0 (g0 (dC1 u)) - dC1 u := by
        calc dC1 (h0 (dC1 u)) = (dC1.comp h0) (dC1 u) := rfl
          _ = f0 (g0 (dC1 u)) - dC1 u := by rw [hh0']; rfl
      rw [hA, hB]; abel))
  have hh1' : dC2.comp h1 = f1.comp g1 - LinearMap.id - h0.comp dC1 := by
    apply LinearMap.ext; intro u
    exact congr_arg Subtype.val (LinearMap.congr_fun hh1 u)
  obtain ⟨h2, hh2⟩ := liftC2_surj_lift dC3.rangeRestrict dC3.surjective_rangeRestrict
    ((f2.comp g2 - (LinearMap.id : C2 →ₗ[RZG] C2) - h1.comp dC2).codRestrict
      (LinearMap.range dC3) (fun v => by
      refine ⟨S2 ((f2.comp g2 - (LinearMap.id : C2 →ₗ[RZG] C2) - h1.comp dC2) v), exact_C2 _ ?_⟩
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub]
      have hA : dC2 (f2 (g2 v)) = f1 (g1 (dC2 v)) := by
        calc dC2 (f2 (g2 v)) = (dC2.comp f2) (g2 v) := rfl
          _ = f1 (d 1 (g2 v)) := by rw [hf2]; rfl
          _ = f1 (((d 1).comp g2) v) := rfl
          _ = f1 (g1 (dC2 v)) := by rw [hg2']; rfl
      have hB : dC2 (h1 (dC2 v)) = f1 (g1 (dC2 v)) - dC2 v := by
        calc dC2 (h1 (dC2 v)) = (dC2.comp h1) (dC2 v) := rfl
          _ = f1 (g1 (dC2 v)) - dC2 v - h0 (dC1 (dC2 v)) := by rw [hh1']; rfl
          _ = f1 (g1 (dC2 v)) - dC2 v := by rw [dC1_dC2, map_zero, sub_zero]
      rw [hA, hB]; abel))
  have hh2' : dC3.comp h2 = f2.comp g2 - LinearMap.id - h1.comp dC2 := by
    apply LinearMap.ext; intro v
    exact congr_arg Subtype.val (LinearMap.congr_fun hh2 v)
  -- Since dC3 is injective, f3 ∘ g3 - id = h2 ∘ dC3 on the nose!
  have hht3 : f3.comp g3 - LinearMap.id = h2.comp dC3 := by
    apply LinearMap.ext; intro w
    apply dC3_injective
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub]
    have hA : dC3 (f3 (g3 w)) = f2 (g2 (dC3 w)) := by
      calc dC3 (f3 (g3 w)) = (dC3.comp f3) (g3 w) := rfl
        _ = f2 (d 2 (g3 w)) := by rw [hf3]; rfl
        _ = f2 (((d 2).comp g3) w) := rfl
        _ = f2 (g2 (dC3 w)) := by rw [hg3']; rfl
    have hB : dC3 (h2 (dC3 w)) = f2 (g2 (dC3 w)) - dC3 w := by
      calc dC3 (h2 (dC3 w)) = (dC3.comp h2) (dC3 w) := rfl
        _ = f2 (g2 (dC3 w)) - dC3 w - h1 (dC2 (dC3 w)) := by rw [hh2']; rfl
        _ = f2 (g2 (dC3 w)) - dC3 w := by rw [dC2_dC3, map_zero, sub_zero]
    rw [hA, hB]
  -- 4. Contradiction: Hom_{ℤ[SG]}(P 3, Z2Mod) is finite, yet surjects onto every `m₀ : ℤ`.
  obtain ⟨S3, hS3⟩ := (hFin 3).fg_top
  have hInj : Function.Injective (fun ψ : P 3 →ₗ[RZG] Z2Mod => fun s : S3 => ψ s.val) := by
    intro ψ₁ ψ₂ hψ
    apply LinearMap.ext; intro x
    have hx : x ∈ Submodule.span RZG (S3 : Set (P 3)) := by rw [hS3]; trivial
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
      (fun r a _ ha => by simp [ha]) hx
    intro y hy
    exact congr_fun hψ ⟨y, hy⟩
  have : Finite (P (Fin.succ 2) →ₗ[RZG] Z2Mod) := Finite.of_injective _ hInj
  -- Map `m₀ : ℤ ↦ (beta3 m₀).comp f3` is injective into the finite type `P 3 →ₗ[RZG] Z2Mod`!
  have hMapInj : Function.Injective (fun m₀ : ℤ => (beta3 m₀).comp f3) := by
    intro m₁ m₂ hm
    dsimp only at hm
    have hphi : ∀ m : ℤ, phi3 m (beta3 m₁) = phi3 m (beta3 m₂) := by
      intro m
      have hlin : ∀ α₁ α₂ : C3 →ₗ[RZG] Z2Mod, phi3 m (α₁ - α₂) = phi3 m α₁ - phi3 m α₂ :=
        fun α₁ α₂ => by simp [phi3, Finset.sum_sub_distrib]
      have hEq : ∀ m₀ : ℤ, phi3 m (beta3 m₀) = phi3 m (((beta3 m₀).comp f3).comp g3) := by
        intro m₀
        have hsub : beta3 m₀ = ((beta3 m₀).comp f3).comp g3 - ((beta3 m₀).comp h2).comp dC3 := by
          apply LinearMap.ext; intro w
          have hw := LinearMap.congr_fun hht3 w
          simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply] at hw ⊢
          have h1 := congr_arg (beta3 m₀) hw
          rw [map_sub] at h1
          calc beta3 m₀ w
              = beta3 m₀ (f3 (g3 w)) - (beta3 m₀ (f3 (g3 w)) - beta3 m₀ w) := by abel
            _ = beta3 m₀ (f3 (g3 w)) - beta3 m₀ (h2 (dC3 w)) := by rw [h1]
        conv_lhs => rw [hsub]
        rw [hlin, phi3_comp_dC3, sub_zero]
      rw [hEq m₁, hEq m₂, hm]
    have h11 := hphi m₁
    rw [phi3_beta3, phi3_beta3, if_pos rfl] at h11
    by_contra hne
    rw [if_neg hne] at h11
    exact one_ne_zero h11
  have : Finite ℤ := Finite.of_injective _ hMapInj
  exact not_finite ℤ

/-! ### Part 2: The simplicial 2-complex `Y0`, geodesic metric `dY0`, and `(1, 1)`-QI to `SG` -/

/-- Oriented generator step in `F2`: `dirGen true i = of i`, `dirGen false i = (of i)⁻¹`. -/
def dirGen (b : Bool) (i : Fin 2) : F2 := cond b (FreeGroup.of i) (FreeGroup.of i)⁻¹

lemma ht_dirGen (b : Bool) (i : Fin 2) : ht (dirGen b i) = if b then 1 else -1 := by
  cases b <;> simp [dirGen, ht_of, ht_inv]

lemma dirGen_inv (b : Bool) (i : Fin 2) : (dirGen b i)⁻¹ = dirGen (!b) i := by
  cases b <;> simp [dirGen]

lemma dirGen_mul_not (b : Bool) (i : Fin 2) : dirGen b i * dirGen (!b) i = 1 := by
  cases b <;> simp [dirGen]

lemma dirGen_not_mul (b : Bool) (i : Fin 2) : dirGen (!b) i * dirGen b i = 1 := by
  cases b <;> simp [dirGen]

lemma dirGen_ne_one (b : Bool) (i : Fin 2) : dirGen b i ≠ 1 := by
  intro h
  have := congr_arg ht h
  cases b <;> simp [ht_dirGen, ht_one] at this

lemma dirGen_inj {b₁ b₂ : Bool} {i₁ i₂ : Fin 2} (h : dirGen b₁ i₁ = dirGen b₂ i₂) :
    b₁ = b₂ ∧ i₁ = i₂ := by
  have hw := congr_arg FreeGroup.toWord h
  cases b₁ <;> cases b₂ <;> fin_cases i₁ <;> fin_cases i₂ <;>
    simp [dirGen, FreeGroup.toWord_inv, FreeGroup.invRev] at hw ⊢

/-- Strip any leading `(0, _)` letters (`ga^{±1}`) from a reduced word in `F2`. -/
def stripGa : List (Fin 2 × Bool) → List (Fin 2 × Bool)
  | [] => []
  | (i, b) :: t => if i = 0 then stripGa t else (i, b) :: t

/-- Tree distance in `T₂` from `z : F2` to the bi-infinite line `ℓ = {ga^m | m : ℤ}`. -/
def distLine (z : F2) : ℕ := (stripGa z.toWord).length

/-- Parent vertex of `z : F2` toward the origin/line in `T₂` (dropping the last reduced letter). -/
def parentZ (z : F2) : F2 := FreeGroup.mk z.toWord.dropLast

/-- Last letter of `z.toWord` (defaulting to `(0, true)` when `z = 1`). -/
def lastLetter (z : F2) : Fin 2 × Bool := z.toWord.getLastD (0, true)

lemma getLastD_eq_getLast {α : Type*} : ∀ {L : List α} (h : L ≠ []) (d : α),
    L.getLastD d = L.getLast h
  | [], h, _ => (h rfl).elim
  | [_], _, _ => rfl
  | _ :: b :: t, _, d => getLastD_eq_getLast (L := b :: t) (List.cons_ne_nil b t) d

lemma isReduced_dropLast : ∀ {L : List (Fin 2 × Bool)},
    FreeGroup.IsReduced L → FreeGroup.IsReduced L.dropLast
  | [], _ => by simp [FreeGroup.IsReduced]
  | [_], _ => by simp [FreeGroup.IsReduced]
  | a :: b :: t, h => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t)]
    rw [FreeGroup.isReduced_cons_cons] at h
    have ih := isReduced_dropLast h.2
    cases t with
    | nil => simp [FreeGroup.IsReduced]
    | cons c cs =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c cs)] at ih ⊢
      exact FreeGroup.isReduced_cons_cons.mpr ⟨h.1, ih⟩

lemma toWord_parentZ (z : F2) : (parentZ z).toWord = z.toWord.dropLast := by
  rw [parentZ, FreeGroup.toWord_mk, (isReduced_dropLast FreeGroup.isReduced_toWord).reduce_eq]

lemma mk_singleton_eq_dirGen (p : Fin 2 × Bool) : FreeGroup.mk [p] = dirGen p.2 p.1 := by
  rcases p with ⟨i, b⟩
  cases b
  · change FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹
    rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
  · rfl

lemma parentZ_mul_lastLetter {z : F2} (hz : z ≠ 1) :
    parentZ z * dirGen (lastLetter z).2 (lastLetter z).1 = z := by
  have hne : z.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hz
  have hlast : lastLetter z = z.toWord.getLast hne := getLastD_eq_getLast hne _
  rw [hlast, ← mk_singleton_eq_dirGen, parentZ, FreeGroup.mul_mk,
    List.dropLast_append_getLast hne, FreeGroup.mk_toWord]

lemma stripGa_dropLast : ∀ {L : List (Fin 2 × Bool)},
    stripGa L ≠ [] → stripGa L.dropLast = (stripGa L).dropLast
  | [], h => (h rfl).elim
  | (i, b) :: t, h => by
    by_cases hi : i = 0
    · subst hi
      have ht : stripGa t ≠ [] := by simpa [stripGa] using h
      have htne : t ≠ [] := fun h0 => ht (by rw [h0]; rfl)
      simp only [List.dropLast_cons_of_ne_nil htne, stripGa, ite_true]
      exact stripGa_dropLast ht
    · cases t with
      | nil => simp [stripGa, hi]
      | cons c cs =>
        simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c cs), stripGa, hi, ite_false]

lemma distLine_parentZ {z : F2} (hz : 0 < distLine z) : distLine (parentZ z) = distLine z - 1 := by
  have hne : stripGa z.toWord ≠ [] := List.ne_nil_of_length_pos hz
  rw [distLine, toWord_parentZ, stripGa_dropLast hne, List.length_dropLast, distLine]

lemma stripGa_eq_nil_iff : ∀ (L : List (Fin 2 × Bool)),
    stripGa L = [] ↔ ∀ p ∈ L, p.1 = 0
  | [] => by simp [stripGa]
  | (i, b) :: t => by
    by_cases hi : i = 0
    · subst hi; simp [stripGa, stripGa_eq_nil_iff t]
    · simp [stripGa, hi]

lemma mk_eq_ga_ht_of_all_zero : ∀ (L : List (Fin 2 × Bool)),
    (∀ p ∈ L, p.1 = 0) → FreeGroup.mk L = ga ^ ht (FreeGroup.mk L)
  | [], _ => by change (1 : F2) = ga ^ ht 1; simp [ht_one]
  | (i, b) :: t, h => by
    have hi : i = 0 := h (i, b) (List.mem_cons_self ..)
    subst hi
    have hcons : FreeGroup.mk ((0, b) :: t) = dirGen b 0 * FreeGroup.mk t := by
      rw [← mk_singleton_eq_dirGen (0, b), FreeGroup.mul_mk]; rfl
    rw [hcons, ht_mul]
    conv_lhs => rw [mk_eq_ga_ht_of_all_zero t (fun p hp => h p (List.mem_cons_of_mem _ hp))]
    cases b <;> simp [dirGen, ga, ht_of, ht_inv, zpow_add, zpow_neg]

lemma distLine_zero_eq_ga_ht {z : F2} (hz : distLine z = 0) : z = ga ^ ht z := by
  have hnil : stripGa z.toWord = [] := List.eq_nil_of_length_eq_zero hz
  have hall := (stripGa_eq_nil_iff z.toWord).mp hnil
  have h := mk_eq_ga_ht_of_all_zero z.toWord hall
  rwa [FreeGroup.mk_toWord] at h

lemma distLine_ga_zpow (m : ℤ) : distLine (ga ^ m) = 0 := by
  rw [distLine, List.length_eq_zero_iff, stripGa_eq_nil_iff]
  cases m with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, ga, FreeGroup.toWord_of_pow]
    intro p hp
    have := List.eq_of_mem_replicate hp
    rw [this]
  | negSucc n =>
    simp only [zpow_negSucc, ga, FreeGroup.toWord_inv, FreeGroup.toWord_of_pow, FreeGroup.invRev]
    intro p hp
    rcases List.mem_map.mp (List.mem_reverse.mp hp) with ⟨q, hq, rfl⟩
    have := List.eq_of_mem_replicate hq
    rw [this]

lemma isReduced_append_singleton : ∀ {L : List (Fin 2 × Bool)} {p : Fin 2 × Bool},
    FreeGroup.IsReduced L →
    (∀ hne : L ≠ [], L.getLast hne ≠ (p.1, !p.2)) →
    FreeGroup.IsReduced (L ++ [p])
  | [], p, _, _ => by simp [FreeGroup.IsReduced]
  | [a], p, _, hlast => by
    rw [List.singleton_append, FreeGroup.isReduced_cons_cons]
    refine ⟨?_, by simp [FreeGroup.IsReduced]⟩
    intro h1
    by_contra h2
    apply hlast (List.cons_ne_nil a [])
    simp only [List.getLast_singleton]
    rcases a with ⟨i, b⟩; rcases p with ⟨j, c⟩
    simp only at h1 h2 ⊢
    exact Prod.ext h1 (by cases b <;> cases c <;> simp_all)
  | a :: b :: t, p, hred, hlast => by
    rw [FreeGroup.isReduced_cons_cons] at hred
    rw [List.cons_append, List.cons_append, FreeGroup.isReduced_cons_cons]
    refine ⟨hred.1, isReduced_append_singleton hred.2 (fun _ => ?_)⟩
    have := hlast (List.cons_ne_nil a (b :: t))
    simpa [List.getLast_cons (List.cons_ne_nil b t)] using this

lemma stripGa_append_singleton : ∀ (L : List (Fin 2 × Bool)) (p : Fin 2 × Bool),
    stripGa (L ++ [p]) =
      if stripGa L = [] ∧ p.1 = 0 then [] else stripGa L ++ [p]
  | [], (i, b) => by by_cases hi : i = 0 <;> simp [stripGa, hi]
  | (i, b) :: t, p => by
    by_cases hi : i = 0
    · subst hi; simp only [List.cons_append, stripGa, ite_true, stripGa_append_singleton t p]
    · simp [stripGa, hi]

lemma mul_dirGen_cases (z : F2) (b : Bool) (i : Fin 2) :
    (z * dirGen b i = parentZ z ∧ z ≠ 1 ∧ lastLetter z = (i, !b)) ∨
    (parentZ (z * dirGen b i) = z ∧ z * dirGen b i ≠ 1 ∧ lastLetter (z * dirGen b i) = (i, b) ∧
      distLine (z * dirGen b i) = if distLine z = 0 ∧ i = 0 then 0 else distLine z + 1) := by
  by_cases hcancel : ∃ hne : z.toWord ≠ [], z.toWord.getLast hne = (i, !b)
  · left
    rcases hcancel with ⟨hne, hlast⟩
    have hz : z ≠ 1 := mt FreeGroup.toWord_eq_nil_iff.mpr hne
    have hll : lastLetter z = (i, !b) := by rw [lastLetter, getLastD_eq_getLast hne, hlast]
    refine ⟨?_, hz, hll⟩
    have hpm := parentZ_mul_lastLetter hz
    rw [hll] at hpm
    have hmul : dirGen (!b) i * dirGen b i = 1 := by
      simpa using dirGen_mul_not (!b) i
    calc z * dirGen b i = (parentZ z * dirGen (!b) i) * dirGen b i := by rw [hpm]
      _ = parentZ z * (dirGen (!b) i * dirGen b i) := mul_assoc _ _ _
      _ = parentZ z * 1 := by rw [hmul]
      _ = parentZ z := mul_one _
  · right
    push Not at hcancel
    have hred : FreeGroup.IsReduced (z.toWord ++ [(i, b)]) :=
      isReduced_append_singleton FreeGroup.isReduced_toWord hcancel
    have htw : (z * dirGen b i).toWord = z.toWord ++ [(i, b)] := by
      conv_lhs =>
        rw [← FreeGroup.mk_toWord (x := z), ← mk_singleton_eq_dirGen (i, b), FreeGroup.mul_mk,
          FreeGroup.toWord_mk, hred.reduce_eq]
    have hne : z * dirGen b i ≠ 1 := by
      intro h0
      have := congr_arg FreeGroup.toWord h0
      rw [htw, FreeGroup.toWord_one] at this
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) this
    refine ⟨?_, hne, ?_, ?_⟩
    · rw [parentZ, htw, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
        List.dropLast_singleton, List.append_nil, FreeGroup.mk_toWord]
    · rw [lastLetter, htw, getLastD_eq_getLast
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
        List.getLast_append_singleton]
    · rw [distLine, htw, stripGa_append_singleton, distLine]
      by_cases h0 : stripGa z.toWord = [] ∧ i = 0
      · simp [h0]
      · simp [h0]

/-! #### The 1-skeleton `IsL1Edge`, triangles `IsY0Tri`, and simplicial 2-complex `Y0` -/

/-- Adjacency in `Cay(SG, SL)`. -/
def IsL1Edge (u v : SG) : Prop := u⁻¹ * v ∈ SL

lemma isL1Edge_symm {u v : SG} (h : IsL1Edge u v) : IsL1Edge v u := by
  have h1 : (u⁻¹ * v)⁻¹ ∈ SL := SL_inv_mem h
  simpa [IsL1Edge, mul_inv_rev] using h1

lemma not_isL1Edge_self (u : SG) : ¬ IsL1Edge u u := by
  intro h
  simp only [IsL1Edge, inv_mul_cancel] at h
  rcases Finset.mem_image.mp h with ⟨⟨dir, i, j⟩, _, hEq⟩
  have hval := congr_arg (fun g : SG => g.val) hEq
  fin_cases dir <;> simp [slGen, mkSG] at hval

/-- First neighbor `v1` of `v` in `mkLTri v b k i j`. -/
def triV1 (v : SG) (b : Bool) (k i : Fin 2) : SG :=
  mkSG (v.val.1 * dirGen (!b) i, v.val.2.1, v.val.2.2 * dirGen b k)
    (by have h := ht3_sg v; cases b <;> simp [ht3, ht_mul, ht_dirGen] at h ⊢ <;> omega)

/-- Second neighbor `v2` of `v` in `mkLTri v b k i j`. -/
def triV2 (v : SG) (b : Bool) (k j : Fin 2) : SG :=
  mkSG (v.val.1, v.val.2.1 * dirGen (!b) j, v.val.2.2 * dirGen b k)
    (by have h := ht3_sg v; cases b <;> simp [ht3, ht_mul, ht_dirGen] at h ⊢ <;> omega)

/-- A triangle of the Bestvina–Brady level set `L = h⁻¹(0)` with apex `v` and base `{v1, v2}`. -/
def mkLTri (v : SG) (b : Bool) (k i j : Fin 2) : Finset SG :=
  {v, triV1 v b k i, triV2 v b k j}

lemma isL1Edge_v_triV1 (v : SG) (b : Bool) (k i : Fin 2) : IsL1Edge v (triV1 v b k i) := by
  rw [IsL1Edge]
  rcases v with ⟨⟨x, y, z⟩, hv⟩
  cases b
  · convert slGen_mem_SL 2 i k using 1
    apply Subtype.ext; simp [triV1, slGen, mkSG, dirGen]
  · convert slGen_mem_SL 3 k i using 1
    apply Subtype.ext; simp [triV1, slGen, mkSG, dirGen]

lemma isL1Edge_v_triV2 (v : SG) (b : Bool) (k j : Fin 2) : IsL1Edge v (triV2 v b k j) := by
  rw [IsL1Edge]
  rcases v with ⟨⟨x, y, z⟩, hv⟩
  cases b
  · convert slGen_mem_SL 4 j k using 1
    apply Subtype.ext; simp [triV2, slGen, mkSG, dirGen]
  · convert slGen_mem_SL 5 k j using 1
    apply Subtype.ext; simp [triV2, slGen, mkSG, dirGen]

lemma isL1Edge_triV1_triV2 (v : SG) (b : Bool) (k i j : Fin 2) :
    IsL1Edge (triV1 v b k i) (triV2 v b k j) := by
  rw [IsL1Edge]
  rcases v with ⟨⟨x, y, z⟩, hv⟩
  cases b
  · convert slGen_mem_SL 1 j i using 1
    apply Subtype.ext; simp [triV1, triV2, slGen, mkSG, dirGen]
  · convert slGen_mem_SL 0 i j using 1
    apply Subtype.ext; simp [triV1, triV2, slGen, mkSG, dirGen]

/-- Kept 2-simplices of `Y0`: all triangles of `L`, minus `(i, j) = (1, 1)` on off-line cones
pointing toward `ℓ`. -/
def IsY0Tri (T : Finset SG) : Prop :=
  ∃ (v : SG) (b : Bool) (k i j : Fin 2),
    T = mkLTri v b k i j ∧
    ¬ (distLine (v.val.2.2 * dirGen b k) < distLine v.val.2.2 ∧ i = 1 ∧ j = 1)

/-- Simplices of the 2-complex `Y0`. -/
def IsY0Simplex (s : Finset SG) : Prop :=
  s.card ≤ 1 ∨ (∃ u v : SG, IsL1Edge u v ∧ s = {u, v}) ∨ IsY0Tri s

lemma isL1Edge_of_mem_simplex {s : Finset SG} (hs : IsY0Simplex s) {u w : SG}
    (hu : u ∈ s) (hw : w ∈ s) (hne : u ≠ w) : IsL1Edge u w := by
  rcases hs with h1 | ⟨a, b, hab, rfl⟩ | ⟨v, b, k, i, j, rfl, _⟩
  · exact (hne (Finset.card_le_one.mp h1 u hu w hw)).elim
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with hu | hu <;> rcases hw with hw | hw <;> rw [hu, hw] at hne ⊢
    · exact (hne rfl).elim
    · exact hab
    · exact isL1Edge_symm hab
    · exact (hne rfl).elim
  · simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hu hw
    rcases hu with hu | hu | hu <;> rcases hw with hw | hw | hw <;> rw [hu, hw] at hne ⊢
    · exact (hne rfl).elim
    · exact isL1Edge_v_triV1 v b k i
    · exact isL1Edge_v_triV2 v b k j
    · exact isL1Edge_symm (isL1Edge_v_triV1 v b k i)
    · exact (hne rfl).elim
    · exact isL1Edge_triV1_triV2 v b k i j
    · exact isL1Edge_symm (isL1Edge_v_triV2 v b k j)
    · exact isL1Edge_symm (isL1Edge_triV1_triV2 v b k i j)
    · exact (hne rfl).elim

lemma isY0Simplex_subset {s t : Finset SG} (hst : s ⊆ t) (ht : IsY0Simplex t) : IsY0Simplex s := by
  by_cases h1 : s.card ≤ 1
  · exact Or.inl h1
  · by_cases h2 : s.card = 2
    · obtain ⟨u, w, hne, rfl⟩ := Finset.card_eq_two.mp h2
      exact Or.inr (Or.inl ⟨u, w,
        isL1Edge_of_mem_simplex ht (hst (by simp)) (hst (by simp)) hne, rfl⟩)
    · have h3 : 3 ≤ s.card := by omega
      rcases ht with ht1 | ⟨a, b, _, rfl⟩ | ht3
      · have := (Finset.card_le_card hst).trans ht1; omega
      · have hle : ({a, b} : Finset SG).card ≤ 2 := Finset.card_le_two
        have := (Finset.card_le_card hst).trans hle; omega
      · rcases ht3 with ⟨v, b, k, i, j, rfl, hkeep⟩
        have hle : (mkLTri v b k i j).card ≤ 3 := by
          rw [mkLTri]; exact Finset.card_le_three
        have heq : s = mkLTri v b k i j := Finset.eq_of_subset_of_card_le hst (by omega)
        rw [heq]
        exact Or.inr (Or.inr ⟨v, b, k, i, j, rfl, hkeep⟩)

/-- Points of the geometric realization of `Y0` inside `SG →₀ ℝ`. -/
structure Y0 : Type where
  val : SG →₀ ℝ
  nonneg : ∀ v, 0 ≤ val v
  sum_eq_one : val.sum (fun _ x => x) = 1
  simplex : IsY0Simplex val.support

lemma Y0.ext {p q : Y0} (h : p.val = q.val) : p = q := by
  cases p; cases q; simp_all

lemma Y0.support_nonempty (p : Y0) : p.val.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hs := p.sum_eq_one
  rw [Finsupp.sum, h, Finset.sum_empty] at hs
  norm_num at hs

lemma Y0.sum_of_subset (p : Y0) {S : Finset SG} (h : p.val.support ⊆ S) :
    ∑ u ∈ S, p.val u = 1 := by
  rw [← p.sum_eq_one, Finsupp.sum_of_support_subset p.val h (fun _ x => x) (fun _ _ => rfl)]

lemma Y0.le_one (p : Y0) (u : SG) : p.val u ≤ 1 := by
  by_cases hu : u ∈ p.val.support
  · have h := Finset.single_le_sum (fun v _ => p.nonneg v) hu
    have hs : ∑ v ∈ p.val.support, p.val v = 1 := p.sum_eq_one
    linarith
  · rw [Finsupp.notMem_support_iff.mp hu]; norm_num

/-- Embed a vertex `u : SG` into `Y0`. -/
noncomputable def vtx (u : SG) : Y0 where
  val := Finsupp.single u 1
  nonneg v := by
    by_cases h : u = v <;> simp [h]
  sum_eq_one := by simp
  simplex := by left; simp

/-! #### Simplex metric `d1`, chain path metric `dY0`, and `(1, 1)`-QI to `(SG, wordDist SL)` -/

/-- `ℓ¹`-simplex metric `d1 p q = (1/2) ∑_u |p u - q u|` on `Y0`. -/
noncomputable def d1 (p q : Y0) : ℝ :=
  (1 / 2 : ℝ) * (p.val - q.val).sum (fun _ x => |x|)

lemma d1_eq_sum_of_subset (p q : Y0) {S : Finset SG}
    (hp : p.val.support ⊆ S) (hq : q.val.support ⊆ S) :
    d1 p q = (1 / 2 : ℝ) * ∑ u ∈ S, |p.val u - q.val u| := by
  unfold d1
  congr 1
  have hsub : (p.val - q.val).support ⊆ S :=
    Finsupp.support_sub.trans (Finset.union_subset hp hq)
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => abs_zero)]
  rfl

lemma d1_nonneg (p q : Y0) : 0 ≤ d1 p q := by
  rw [d1_eq_sum_of_subset p q Finset.subset_union_left Finset.subset_union_right]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

lemma d1_self (p : Y0) : d1 p p = 0 := by simp [d1]

lemma d1_comm (p q : Y0) : d1 p q = d1 q p := by
  rw [d1_eq_sum_of_subset p q Finset.subset_union_left Finset.subset_union_right,
    d1_eq_sum_of_subset q p Finset.subset_union_right Finset.subset_union_left]
  congr 1
  refine Finset.sum_congr rfl fun u _ => abs_sub_comm _ _

lemma d1_triangle (p q r : Y0) : d1 p r ≤ d1 p q + d1 q r := by
  let S := p.val.support ∪ q.val.support ∪ r.val.support
  have hp : p.val.support ⊆ S := Finset.subset_union_left.trans Finset.subset_union_left
  have hq : q.val.support ⊆ S := Finset.subset_union_right.trans Finset.subset_union_left
  have hr : r.val.support ⊆ S := Finset.subset_union_right
  rw [d1_eq_sum_of_subset p r hp hr, d1_eq_sum_of_subset p q hp hq,
    d1_eq_sum_of_subset q r hq hr, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  exact Finset.sum_le_sum fun u _ => abs_sub_le (p.val u) (q.val u) (r.val u)

lemma eq_of_d1_eq_zero {p q : Y0} (h : d1 p q = 0) : p = q := by
  rw [d1_eq_sum_of_subset p q Finset.subset_union_left Finset.subset_union_right] at h
  have hsum : ∑ u ∈ p.val.support ∪ q.val.support, |p.val u - q.val u| = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hsum
  apply Y0.ext; apply Finsupp.ext; intro u
  by_cases hu : u ∈ p.val.support ∪ q.val.support
  · exact sub_eq_zero.mp (abs_eq_zero.mp (hall u hu))
  · simp only [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hu
    rw [hu.1, hu.2]

lemma d1_le_one (p q : Y0) : d1 p q ≤ 1 := by
  let S := p.val.support ∪ q.val.support
  rw [d1_eq_sum_of_subset p q Finset.subset_union_left Finset.subset_union_right]
  have h1 : ∑ u ∈ S, |p.val u - q.val u| ≤ ∑ u ∈ S, (p.val u + q.val u) :=
    Finset.sum_le_sum fun u _ => by
      calc |p.val u - q.val u| ≤ |p.val u| + |q.val u| := abs_sub _ _
        _ = p.val u + q.val u := by rw [abs_of_nonneg (p.nonneg u), abs_of_nonneg (q.nonneg u)]
  have hp : ∑ u ∈ S, p.val u = 1 := p.sum_of_subset Finset.subset_union_left
  have hq : ∑ u ∈ S, q.val u = 1 := q.sum_of_subset Finset.subset_union_right
  rw [Finset.sum_add_distrib, hp, hq] at h1
  linarith

lemma d1_eq_one_of_disjoint {p q : Y0} (hd : Disjoint p.val.support q.val.support) :
    d1 p q = 1 := by
  let S := p.val.support ∪ q.val.support
  rw [d1_eq_sum_of_subset p q Finset.subset_union_left Finset.subset_union_right]
  have h1 : ∑ u ∈ S, |p.val u - q.val u| = ∑ u ∈ S, (p.val u + q.val u) :=
    Finset.sum_congr rfl fun u _ => by
      by_cases hu : u ∈ p.val.support
      · have hq0 : q.val u = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd hu)
        rw [hq0, sub_zero, add_zero, abs_of_nonneg (p.nonneg u)]
      · have hp0 : p.val u = 0 := Finsupp.notMem_support_iff.mp hu
        rw [hp0, zero_sub, zero_add, abs_neg, abs_of_nonneg (q.nonneg u)]
  have hp : ∑ u ∈ S, p.val u = 1 := p.sum_of_subset Finset.subset_union_left
  have hq : ∑ u ∈ S, q.val u = 1 := q.sum_of_subset Finset.subset_union_right
  rw [h1, Finset.sum_add_distrib, hp, hq]; norm_num

/-- Two points of `Y0` lie in a common closed simplex. -/
def SameSimplex (p q : Y0) : Prop := IsY0Simplex (p.val.support ∪ q.val.support)

lemma sameSimplex_refl (p : Y0) : SameSimplex p p := by
  simpa [SameSimplex] using p.simplex

lemma sameSimplex_symm {p q : Y0} (h : SameSimplex p q) : SameSimplex q p := by
  simpa [SameSimplex, Finset.union_comm] using h

lemma sameSimplex_vtx_of_mem {p : Y0} {u : SG} (hu : u ∈ p.val.support) :
    SameSimplex p (vtx u) := by
  have hsupp : (vtx u).val.support = {u} := by simp [vtx]
  rw [SameSimplex, hsupp, Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hu)]
  exact p.simplex

lemma sameSimplex_vtx_vtx {u v : SG} (h : IsL1Edge u v) : SameSimplex (vtx u) (vtx v) := by
  rw [SameSimplex]
  have hu : (vtx u).val.support = {u} := by simp [vtx]
  have hv : (vtx v).val.support = {v} := by simp [vtx]
  rw [hu, hv]
  exact Or.inr (Or.inl ⟨u, v, h, by ext x; simp⟩)

/-- Word-length basic facts for `(SG, SL)`. -/
lemma mem_SL_or_inv_iff (x : SG) : (x ∈ SL ∨ x⁻¹ ∈ SL) ↔ x ∈ SL :=
  ⟨fun h => h.elim id (fun hx => by simpa using SL_inv_mem hx), Or.inl⟩

/-- Clean word-existence proof for `w : SG`. -/
lemma exists_SL_word_one (w : SG) : ∃ l : List SG, (∀ x ∈ l, x ∈ SL) ∧ l.prod = w := by
  have hmem : w ∈ Subgroup.closure (SL : Set SG) := by rw [SL_closure_eq_top]; trivial
  refine Subgroup.closure_induction (k := (SL : Set SG)) ?_ ?_ ?_ ?_ hmem
  · intro x hx
    exact ⟨[x], fun y hy => by rw [List.mem_singleton.mp hy]; exact hx, by simp⟩
  · exact ⟨[], by simp, rfl⟩
  · rintro a b _ _ ⟨l₁, hl₁, rfl⟩ ⟨l₂, hl₂, rfl⟩
    exact ⟨l₁ ++ l₂, fun x hx => (List.mem_append.mp hx).elim (hl₁ x) (hl₂ x), List.prod_append⟩
  · rintro a _ ⟨l, hl, rfl⟩
    refine ⟨l.reverse.map (·⁻¹), fun x hx => ?_, ?_⟩
    · rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
      exact SL_inv_mem (hl y (List.mem_reverse.mp hy))
    · have hprod : ∀ xs : List SG, (xs.reverse.map (·⁻¹)).prod = xs.prod⁻¹ := fun xs => by
        induction xs with
        | nil => simp
        | cons y ys ih =>
          rw [List.reverse_cons, List.map_append, List.map_singleton, List.prod_append,
            List.prod_singleton, ih, List.prod_cons, mul_inv_rev]
      exact hprod l

lemma wordDistNat_spec (g h : SG) :
    ∃ l : List SG, l.length = wordDistNat SL g h ∧ (∀ x ∈ l, x ∈ SL) ∧ g * l.prod = h := by
  have hne : {k : ℕ | ∃ l : List SG, l.length = k ∧ (∀ x ∈ l, x ∈ SL ∨ x⁻¹ ∈ SL) ∧
      g * l.prod = h}.Nonempty := by
    obtain ⟨l, hl, hp⟩ := exists_SL_word_one (g⁻¹ * h)
    exact ⟨l.length, l, rfl, fun x hx => Or.inl (hl x hx), by rw [hp, mul_inv_cancel_left]⟩
  obtain ⟨l, hlen, hl, hp⟩ := Nat.sInf_mem hne
  exact ⟨l, hlen, fun x hx => (mem_SL_or_inv_iff x).mp (hl x hx), hp⟩

lemma wordDistNat_le_of_word {g h : SG} {l : List SG} (hl : ∀ x ∈ l, x ∈ SL) (hp : g * l.prod = h) :
    wordDistNat SL g h ≤ l.length :=
  Nat.sInf_le ⟨l, rfl, fun x hx => Or.inl (hl x hx), hp⟩

lemma wordDistNat_self (g : SG) : wordDistNat SL g g = 0 :=
  Nat.eq_zero_of_le_zero (wordDistNat_le_of_word (l := []) (by simp) (by simp))

lemma wordDistNat_triangle (g h k : SG) :
    wordDistNat SL g k ≤ wordDistNat SL g h + wordDistNat SL h k := by
  obtain ⟨l₁, hl₁, hm₁, hp₁⟩ := wordDistNat_spec g h
  obtain ⟨l₂, hl₂, hm₂, hp₂⟩ := wordDistNat_spec h k
  have hle := wordDistNat_le_of_word (l := l₁ ++ l₂)
    (fun x hx => (List.mem_append.mp hx).elim (hm₁ x) (hm₂ x))
    (by rw [List.prod_append, ← mul_assoc, hp₁, hp₂])
  simpa [hl₁, hl₂] using hle

lemma wordDistNat_of_isL1Edge {u v : SG} (h : IsL1Edge u v) : wordDistNat SL u v ≤ 1 :=
  wordDistNat_le_of_word (l := [u⁻¹ * v])
    (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact h)
    (by simp)

lemma abs_wordDist_sub_le_one {v0 u w : SG} (h : u = w ∨ IsL1Edge u w) :
    |wordDist SL v0 u - wordDist SL v0 w| ≤ 1 := by
  rcases h with rfl | h
  · simp
  · have h1 : wordDistNat SL v0 u ≤ wordDistNat SL v0 w + 1 :=
      (wordDistNat_triangle v0 w u).trans
        (Nat.add_le_add_left (wordDistNat_of_isL1Edge (isL1Edge_symm h)) _)
    have h2 : wordDistNat SL v0 w ≤ wordDistNat SL v0 u + 1 :=
      (wordDistNat_triangle v0 u w).trans
        (Nat.add_le_add_left (wordDistNat_of_isL1Edge h) _)
    rw [wordDist, wordDist, abs_le]
    have h1' : (wordDistNat SL v0 u : ℝ) ≤ (wordDistNat SL v0 w : ℝ) + 1 := by exact_mod_cast h1
    have h2' : (wordDistNat SL v0 w : ℝ) ≤ (wordDistNat SL v0 u : ℝ) + 1 := by exact_mod_cast h2
    constructor <;> linarith

/-- Barycentric extension of `wordDist SL v0` to `Y0`. -/
noncomputable def fDist (v0 : SG) (p : Y0) : ℝ :=
  p.val.sum (fun u c => c * wordDist SL v0 u)

lemma fDist_vtx (v0 u : SG) : fDist v0 (vtx u) = wordDist SL v0 u := by
  simp [fDist, vtx]

lemma fDist_lipschitz_simplex (v0 : SG) {p q : Y0} (h : SameSimplex p q) :
    |fDist v0 p - fDist v0 q| ≤ d1 p q := by
  let S := p.val.support ∪ q.val.support
  have hSne : S.Nonempty := p.support_nonempty.mono Finset.subset_union_left
  obtain ⟨u0, hu0, hmin⟩ := S.exists_min_image (fun u => wordDistNat SL v0 u) hSne
  let M : ℝ := (wordDistNat SL v0 u0 : ℝ)
  have hbd : ∀ u ∈ S, |wordDist SL v0 u - (M + 1 / 2)| ≤ 1 / 2 := by
    intro u hu
    have hle : M ≤ wordDist SL v0 u := by dsimp only [M, wordDist]; exact_mod_cast hmin u hu
    have hstep : |wordDist SL v0 u - M| ≤ 1 := by
      have : u = u0 ∨ IsL1Edge u u0 :=
        if heq : u = u0 then Or.inl heq else Or.inr (isL1Edge_of_mem_simplex h hu hu0 heq)
      simpa [M, wordDist] using abs_wordDist_sub_le_one (v0 := v0) this
    rw [abs_le] at hstep ⊢
    constructor <;> linarith
  have hp1 : ∑ u ∈ S, p.val u = 1 := p.sum_of_subset Finset.subset_union_left
  have hq1 : ∑ u ∈ S, q.val u = 1 := q.sum_of_subset Finset.subset_union_right
  have hdiff : fDist v0 p - fDist v0 q =
      ∑ u ∈ S, (p.val u - q.val u) * (wordDist SL v0 u - (M + 1 / 2)) := by
    rw [fDist, fDist,
      Finsupp.sum_of_support_subset p.val Finset.subset_union_left
        (fun u c => c * wordDist SL v0 u) (fun _ _ => zero_mul _),
      Finsupp.sum_of_support_subset q.val Finset.subset_union_right
        (fun u c => c * wordDist SL v0 u) (fun _ _ => zero_mul _),
      ← Finset.sum_sub_distrib]
    have h0 : ∑ u ∈ S, (p.val u - q.val u) * (M + 1 / 2) = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hp1, hq1, sub_self, zero_mul]
    calc ∑ u ∈ S, (p.val u * wordDist SL v0 u - q.val u * wordDist SL v0 u)
        = ∑ u ∈ S, (p.val u - q.val u) * wordDist SL v0 u -
            ∑ u ∈ S, (p.val u - q.val u) * (M + 1 / 2) := by
          rw [h0, sub_zero]; refine Finset.sum_congr rfl fun u _ => by ring
      _ = ∑ u ∈ S, (p.val u - q.val u) * (wordDist SL v0 u - (M + 1 / 2)) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun u _ => by ring
  rw [hdiff, d1_eq_sum_of_subset p q Finset.subset_union_left Finset.subset_union_right]
  calc |∑ u ∈ S, (p.val u - q.val u) * (wordDist SL v0 u - (M + 1 / 2))|
      ≤ ∑ u ∈ S, |(p.val u - q.val u) * (wordDist SL v0 u - (M + 1 / 2))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ u ∈ S, |p.val u - q.val u| * |wordDist SL v0 u - (M + 1 / 2)| := by
        refine Finset.sum_congr rfl fun u _ => abs_mul _ _
    _ ≤ ∑ u ∈ S, |p.val u - q.val u| * (1 / 2) :=
        Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hbd u hu) (abs_nonneg _)
    _ = (1 / 2) * ∑ u ∈ S, |p.val u - q.val u| := by rw [← Finset.sum_mul, mul_comm]

/-- A finite simplex-chain from `p` to `q` in `Y0` with intermediate points `l`. -/
def IsChain : Y0 → Y0 → List Y0 → Prop
  | p, q, [] => SameSimplex p q
  | p, q, r :: rs => SameSimplex p r ∧ IsChain r q rs

/-- Total `d1`-length of a chain. -/
noncomputable def chainLen : Y0 → Y0 → List Y0 → ℝ
  | p, q, [] => d1 p q
  | p, q, r :: rs => d1 p r + chainLen r q rs

lemma d1_le_chainLen : ∀ (p q : Y0) (l : List Y0), d1 p q ≤ chainLen p q l
  | p, q, [] => le_rfl
  | p, q, r :: rs => by
    simp only [chainLen]
    linarith [d1_triangle p r q, d1_le_chainLen r q rs]

lemma chainLen_nonneg (p q : Y0) (l : List Y0) : 0 ≤ chainLen p q l :=
  (d1_nonneg p q).trans (d1_le_chainLen p q l)

lemma abs_fDist_sub_le_chainLen (v0 : SG) : ∀ (p q : Y0) (l : List Y0),
    IsChain p q l → |fDist v0 p - fDist v0 q| ≤ chainLen p q l
  | _, _, [], h => fDist_lipschitz_simplex v0 h
  | p, q, r :: rs, ⟨hpr, hrs⟩ =>
    calc |fDist v0 p - fDist v0 q|
        ≤ |fDist v0 p - fDist v0 r| + |fDist v0 r - fDist v0 q| := abs_sub_le _ _ _
      _ ≤ d1 p r + chainLen r q rs :=
        add_le_add (fDist_lipschitz_simplex v0 hpr) (abs_fDist_sub_le_chainLen v0 r q rs hrs)

lemma isChain_append : ∀ {p r q : Y0} {l₁ l₂ : List Y0},
    IsChain p r l₁ → IsChain r q l₂ → IsChain p q (l₁ ++ r :: l₂)
  | _, _, _, [], _, h1, h2 => ⟨h1, h2⟩
  | _, _, _, _ :: _, _, ⟨h1a, h1b⟩, h2 => ⟨h1a, isChain_append h1b h2⟩

lemma chainLen_append : ∀ (p r q : Y0) (l₁ l₂ : List Y0),
    chainLen p q (l₁ ++ r :: l₂) = chainLen p r l₁ + chainLen r q l₂
  | _, _, _, [], _ => rfl
  | _p, r, q, x :: xs, l₂ => by
    simp only [List.cons_append, chainLen, chainLen_append x r q xs l₂, add_assoc]

lemma isChain_reverse : ∀ {p q : Y0} {l : List Y0},
    IsChain p q l → IsChain q p l.reverse
  | _, _, [], h => sameSimplex_symm h
  | p, q, r :: rs, ⟨hpr, hrs⟩ => by
    have h1 : IsChain r p [] := sameSimplex_symm hpr
    simpa [List.reverse_cons] using isChain_append (isChain_reverse hrs) h1

lemma chainLen_reverse : ∀ (p q : Y0) (l : List Y0),
    chainLen q p l.reverse = chainLen p q l
  | p, q, [] => d1_comm q p
  | p, q, r :: rs => by
    rw [List.reverse_cons, chainLen_append q r p rs.reverse [], chainLen_reverse r q rs,
      chainLen, d1_comm r p, chainLen, add_comm]

lemma exists_vtx_chain_of_word : ∀ (u : SG) (w : List SG), (∀ x ∈ w, x ∈ SL) →
    ∃ l : List Y0, IsChain (vtx u) (vtx (u * w.prod)) l ∧
      chainLen (vtx u) (vtx (u * w.prod)) l ≤ w.length
  | u, [], _ => ⟨[], by simpa [IsChain] using sameSimplex_refl (vtx u), by simp [chainLen, d1_self]⟩
  | u, x :: xs, hw => by
    have hx : x ∈ SL := hw x (List.mem_cons_self ..)
    obtain ⟨l, hl, hlen⟩ := exists_vtx_chain_of_word (u * x) xs
      (fun y hy => hw y (List.mem_cons_of_mem _ hy))
    have hedge : IsL1Edge u (u * x) := by simpa [IsL1Edge] using hx
    refine ⟨vtx (u * x) :: l, ⟨sameSimplex_vtx_vtx hedge, ?_⟩, ?_⟩
    · simpa [List.prod_cons, mul_assoc] using hl
    · simp only [List.prod_cons, ← mul_assoc, chainLen, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      linarith [d1_le_one (vtx u) (vtx (u * x)), hlen]

lemma exists_chain (p q : Y0) : ∃ l : List Y0, IsChain p q l := by
  obtain ⟨u, hu⟩ := p.support_nonempty
  obtain ⟨v, hv⟩ := q.support_nonempty
  obtain ⟨w, _, hw, hp⟩ := wordDistNat_spec u v
  obtain ⟨l, hl, _⟩ := exists_vtx_chain_of_word u w hw
  rw [hp] at hl
  have h1 : IsChain p (vtx v) (vtx u :: l) := ⟨sameSimplex_vtx_of_mem hu, hl⟩
  have h2 : IsChain (vtx v) q [] := sameSimplex_symm (sameSimplex_vtx_of_mem hv)
  exact ⟨(vtx u :: l) ++ [vtx v], isChain_append h1 h2⟩

/-- Path metric `dY0` on `Y0`. -/
noncomputable def dY0 (p q : Y0) : ℝ :=
  sInf {x : ℝ | ∃ l : List Y0, IsChain p q l ∧ chainLen p q l = x}

lemma dY0_set_nonempty (p q : Y0) :
    {x : ℝ | ∃ l : List Y0, IsChain p q l ∧ chainLen p q l = x}.Nonempty := by
  obtain ⟨l, hl⟩ := exists_chain p q
  exact ⟨chainLen p q l, l, hl, rfl⟩

lemma dY0_set_bddBelow (p q : Y0) :
    BddBelow {x : ℝ | ∃ l : List Y0, IsChain p q l ∧ chainLen p q l = x} :=
  ⟨0, by rintro _ ⟨l, _, rfl⟩; exact chainLen_nonneg p q l⟩

lemma dY0_le_chainLen {p q : Y0} {l : List Y0} (hl : IsChain p q l) :
    dY0 p q ≤ chainLen p q l :=
  csInf_le (dY0_set_bddBelow p q) ⟨l, hl, rfl⟩

lemma d1_le_dY0 (p q : Y0) : d1 p q ≤ dY0 p q :=
  le_csInf (dY0_set_nonempty p q) (by rintro _ ⟨l, _, rfl⟩; exact d1_le_chainLen p q l)

lemma dY0_le_d1_of_sameSimplex {p q : Y0} (h : SameSimplex p q) : dY0 p q ≤ d1 p q :=
  dY0_le_chainLen (l := []) h

lemma dY0_eq_d1_of_sameSimplex {p q : Y0} (h : SameSimplex p q) : dY0 p q = d1 p q :=
  le_antisymm (dY0_le_d1_of_sameSimplex h) (d1_le_dY0 p q)

lemma dY0_self (p : Y0) : dY0 p p = 0 := by
  rw [dY0_eq_d1_of_sameSimplex (sameSimplex_refl p), d1_self]

lemma dY0_comm (p q : Y0) : dY0 p q = dY0 q p := by
  apply le_antisymm
  · refine le_csInf (dY0_set_nonempty q p) ?_
    rintro _ ⟨l, hl, rfl⟩
    rw [← chainLen_reverse q p l]
    exact dY0_le_chainLen (isChain_reverse hl)
  · refine le_csInf (dY0_set_nonempty p q) ?_
    rintro _ ⟨l, hl, rfl⟩
    rw [← chainLen_reverse p q l]
    exact dY0_le_chainLen (isChain_reverse hl)

lemma dY0_triangle (p r q : Y0) : dY0 p q ≤ dY0 p r + dY0 r q := by
  have h1 : ∀ x ∈ {x : ℝ | ∃ l, IsChain p r l ∧ chainLen p r l = x},
      dY0 p q - x ≤ dY0 r q := by
    rintro _ ⟨l₁, hl₁, rfl⟩
    refine le_csInf (dY0_set_nonempty r q) ?_
    rintro _ ⟨l₂, hl₂, rfl⟩
    have := dY0_le_chainLen (isChain_append hl₁ hl₂)
    rw [chainLen_append] at this
    linarith
  have h2 : dY0 p q - dY0 r q ≤ dY0 p r := by
    refine le_csInf (dY0_set_nonempty p r) ?_
    intro x hx; linarith [h1 x hx]
  linarith

lemma eq_of_dY0_eq_zero {p q : Y0} (h : dY0 p q = 0) : p = q :=
  eq_of_d1_eq_zero (le_antisymm (h ▸ d1_le_dY0 p q) (d1_nonneg p q))

noncomputable instance : MetricSpace Y0 where
  dist := dY0
  dist_self := dY0_self
  dist_comm := dY0_comm
  dist_triangle := dY0_triangle
  eq_of_dist_eq_zero := eq_of_dY0_eq_zero

lemma abs_fDist_sub_le_dist (v0 : SG) (p q : Y0) : |fDist v0 p - fDist v0 q| ≤ dist p q :=
  le_csInf (dY0_set_nonempty p q)
    (by rintro _ ⟨l, hl, rfl⟩; exact abs_fDist_sub_le_chainLen v0 p q l hl)

lemma dist_vtx_vtx (u v : SG) : dist (vtx u) (vtx v) = wordDist SL u v := by
  apply le_antisymm
  · obtain ⟨w, hlen, hw, hp⟩ := wordDistNat_spec u v
    obtain ⟨l, hl, hcl⟩ := exists_vtx_chain_of_word u w hw
    rw [hp] at hl hcl
    calc dist (vtx u) (vtx v) ≤ chainLen (vtx u) (vtx v) l := dY0_le_chainLen hl
      _ ≤ (w.length : ℝ) := hcl
      _ = wordDist SL u v := by rw [hlen, wordDist]
  · have h := abs_fDist_sub_le_dist u (vtx u) (vtx v)
    rw [fDist_vtx, fDist_vtx, wordDist, wordDistNat_self, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _)] at h
    exact h

theorem isQuasiIsometric_Y0 : IsQuasiIsometric SL Y0 := by
  refine ⟨vtx, 1, 1, le_rfl, by norm_num, ?_, ?_⟩
  · intro g h
    rw [dist_vtx_vtx]
    constructor <;> linarith
  · intro p
    obtain ⟨u, hu⟩ := p.support_nonempty
    exact ⟨u, (dY0_le_d1_of_sameSimplex (sameSimplex_vtx_of_mem hu)).trans (d1_le_one p (vtx u))⟩

/-! #### `IsGeodesicSpace Y0`: finite-ball pigeonhole shortcutting, compactness, and segments -/

/-- Combinatorial ball of radius `k` around `v0` in `Cay(SG, SL)`. -/
def ballSG (v0 : SG) : ℕ → Finset SG
  | 0 => {v0}
  | k + 1 => ballSG v0 k ∪ (ballSG v0 k).biUnion (fun u => SL.image (u * ·))

lemma mem_ballSG_of_word : ∀ (v0 : SG) (w : List SG), (∀ x ∈ w, x ∈ SL) →
    v0 * w.prod ∈ ballSG v0 w.length
  | v0, [], _ => by simp [ballSG]
  | v0, w, hw => by
    induction w using List.reverseRecOn with
    | nil => simp [ballSG]
    | append_singleton xs x ih =>
      have hxs : ∀ y ∈ xs, y ∈ SL := fun y hy => hw y (List.mem_append_left _ hy)
      have hx : x ∈ SL := hw x (List.mem_append_right _ (List.mem_singleton_self _))
      have hprev := ih hxs
      rw [List.length_append, List.length_singleton, List.prod_append, List.prod_singleton,
        ← mul_assoc]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v0 * xs.prod, hprev, ?_⟩)
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

lemma ballSG_mono (v0 : SG) {k m : ℕ} (h : k ≤ m) : ballSG v0 k ⊆ ballSG v0 m := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans Finset.subset_union_left

lemma mem_ballSG_of_wordDistNat_le {v0 u : SG} {R : ℕ} (h : wordDistNat SL v0 u ≤ R) :
    u ∈ ballSG v0 R := by
  obtain ⟨w, hlen, hw, hp⟩ := wordDistNat_spec v0 u
  rw [← hp]
  exact ballSG_mono v0 (hlen ▸ h) (mem_ballSG_of_word v0 w hw)

/-- Convex segment inside a simplex of `Y0`. -/
noncomputable def seg (p q : Y0) (h : SameSimplex p q) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : Y0 where
  val := (1 - θ) • p.val + θ • q.val
  nonneg v := by
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith) (p.nonneg v)) (mul_nonneg h0 (q.nonneg v))
  sum_eq_one := by
    let S := p.val.support ∪ q.val.support
    have hsub : ((1 - θ) • p.val + θ • q.val).support ⊆ S :=
      Finsupp.support_add.trans
        (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)
    rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl)]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hp : ∑ u ∈ S, p.val u = 1 := p.sum_of_subset Finset.subset_union_left
    have hq : ∑ u ∈ S, q.val u = 1 := q.sum_of_subset Finset.subset_union_right
    rw [hp, hq]; ring
  simplex := by
    refine isY0Simplex_subset ?_ h
    exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)

lemma seg_zero (p q : Y0) (h : SameSimplex p q) : seg p q h 0 le_rfl (by norm_num) = p := by
  apply Y0.ext; simp [seg]

lemma seg_one (p q : Y0) (h : SameSimplex p q) : seg p q h 1 (by norm_num) le_rfl = q := by
  apply Y0.ext; simp [seg]

lemma seg_support_subset (p q : Y0) (h : SameSimplex p q) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    (seg p q h θ h0 h1).val.support ⊆ p.val.support ∪ q.val.support :=
  Finsupp.support_add.trans (Finset.union_subset_union Finsupp.support_smul Finsupp.support_smul)

lemma sameSimplex_seg (p q : Y0) (h : SameSimplex p q) {θ₁ θ₂ : ℝ}
    (h0₁ : 0 ≤ θ₁) (h1₁ : θ₁ ≤ 1) (h0₂ : 0 ≤ θ₂) (h1₂ : θ₂ ≤ 1) :
    SameSimplex (seg p q h θ₁ h0₁ h1₁) (seg p q h θ₂ h0₂ h1₂) :=
  isY0Simplex_subset
    (Finset.union_subset (seg_support_subset p q h θ₁ h0₁ h1₁)
      (seg_support_subset p q h θ₂ h0₂ h1₂)) h

lemma d1_seg (p q : Y0) (h : SameSimplex p q) {θ₁ θ₂ : ℝ}
    (h0₁ : 0 ≤ θ₁) (h1₁ : θ₁ ≤ 1) (h0₂ : 0 ≤ θ₂) (h1₂ : θ₂ ≤ 1) :
    d1 (seg p q h θ₁ h0₁ h1₁) (seg p q h θ₂ h0₂ h1₂) = |θ₁ - θ₂| * d1 p q := by
  let S := p.val.support ∪ q.val.support
  rw [d1_eq_sum_of_subset _ _ (seg_support_subset p q h θ₁ h0₁ h1₁)
    (seg_support_subset p q h θ₂ h0₂ h1₂),
    d1_eq_sum_of_subset p q Finset.subset_union_left Finset.subset_union_right]
  have hsum : ∑ u ∈ S, |(seg p q h θ₁ h0₁ h1₁).val u - (seg p q h θ₂ h0₂ h1₂).val u| =
      |θ₁ - θ₂| * ∑ u ∈ S, |p.val u - q.val u| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [seg, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    rw [show (1 - θ₁) * p.val u + θ₁ * q.val u - ((1 - θ₂) * p.val u + θ₂ * q.val u) =
      -(θ₁ - θ₂) * (p.val u - q.val u) by ring, abs_mul, abs_neg]
  rw [hsum]; ring

/-- Single-segment arc-length path from `p` to `q` inside a common simplex. -/
noncomputable def segPath (p q : Y0) (h : SameSimplex p q) (t : ℝ) : Y0 :=
  if d1 p q = 0 then p
  else
    seg p q h (max 0 (min 1 (t / d1 p q))) (le_max_left _ _)
      (max_le (by norm_num) (min_le_left _ _))

lemma segPath_zero (p q : Y0) (h : SameSimplex p q) : segPath p q h 0 = p := by
  unfold segPath
  split_ifs with hd
  · rfl
  · have := seg_zero p q h
    convert this using 1
    apply Y0.ext; simp [seg]

lemma segPath_end (p q : Y0) (h : SameSimplex p q) : segPath p q h (d1 p q) = q := by
  unfold segPath
  split_ifs with hd
  · exact eq_of_d1_eq_zero hd
  · have h1 : max (0 : ℝ) (min 1 (d1 p q / d1 p q)) = 1 := by simp [div_self hd]
    have := seg_one p q h
    convert this using 1
    apply Y0.ext; simp [seg, h1]

lemma dist_segPath_le (p q : Y0) (h : SameSimplex p q) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ d1 p q) :
    dist (segPath p q h s) (segPath p q h t) ≤ t - s := by
  unfold segPath
  split_ifs with hd
  · rw [dist_self]; linarith
  · have hpos : 0 < d1 p q := lt_of_le_of_ne (d1_nonneg p q) (Ne.symm hd)
    have hs0 : 0 ≤ s / d1 p q := div_nonneg hs hpos.le
    have hs1 : s / d1 p q ≤ 1 := (div_le_one hpos).mpr (hst.trans ht)
    have ht0 : 0 ≤ t / d1 p q := div_nonneg (hs.trans hst) hpos.le
    have ht1 : t / d1 p q ≤ 1 := (div_le_one hpos).mpr ht
    have hms : max 0 (min 1 (s / d1 p q)) = s / d1 p q := by
      rw [min_eq_right hs1, max_eq_right hs0]
    have hmt : max 0 (min 1 (t / d1 p q)) = t / d1 p q := by
      rw [min_eq_right ht1, max_eq_right ht0]
    calc dist _ _ ≤ d1 _ _ := dY0_le_d1_of_sameSimplex (sameSimplex_seg p q h _ _ _ _)
      _ = |max 0 (min 1 (s / d1 p q)) - max 0 (min 1 (t / d1 p q))| * d1 p q :=
        d1_seg p q h _ _ _ _
      _ = |s / d1 p q - t / d1 p q| * d1 p q := by rw [hms, hmt]
      _ = (t - s) / d1 p q * d1 p q := by
        rw [← sub_div, abs_div, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ t - s),
          abs_of_pos hpos]
      _ = t - s := div_mul_cancel₀ _ hd

/-- Arc-length parameterized piecewise-linear path along a chain `l`. -/
noncomputable def chainPath : ∀ (p q : Y0) (l : List Y0), IsChain p q l → ℝ → Y0
  | p, q, [], h, t => segPath p q h t
  | p, q, r :: rs, ⟨hpr, hrs⟩, t =>
    if t ≤ d1 p r then segPath p r hpr t
    else chainPath r q rs hrs (t - d1 p r)

lemma chainPath_zero : ∀ (p q : Y0) (l : List Y0) (h : IsChain p q l),
    chainPath p q l h 0 = p
  | p, q, [], h => segPath_zero p q h
  | p, q, r :: rs, ⟨hpr, hrs⟩ => by
    simp only [chainPath, d1_nonneg p r, ite_true]
    exact segPath_zero p r hpr

lemma chainPath_end : ∀ (p q : Y0) (l : List Y0) (h : IsChain p q l),
    chainPath p q l h (chainLen p q l) = q
  | p, q, [], h => segPath_end p q h
  | p, q, r :: rs, ⟨hpr, hrs⟩ => by
    rw [chainLen, chainPath]
    by_cases h0 : chainLen r q rs = 0
    · rw [if_pos (by linarith)]
      have hrq : r = q :=
        eq_of_d1_eq_zero (le_antisymm (h0 ▸ d1_le_chainLen r q rs) (d1_nonneg r q))
      rw [h0, add_zero, ← hrq]
      exact segPath_end p r hpr
    · have hpos : 0 < chainLen r q rs := lt_of_le_of_ne (chainLen_nonneg r q rs) (Ne.symm h0)
      rw [if_neg (by linarith), add_sub_cancel_left]
      exact chainPath_end r q rs hrs

lemma dist_chainPath_le : ∀ (p q : Y0) (l : List Y0) (h : IsChain p q l) {s t : ℝ},
    0 ≤ s → s ≤ t → t ≤ chainLen p q l →
    dist (chainPath p q l h s) (chainPath p q l h t) ≤ t - s
  | p, q, [], h, _, _, hs, hst, ht => dist_segPath_le p q h hs hst ht
  | p, q, r :: rs, ⟨hpr, hrs⟩, s, t, hs, hst, ht => by
    simp only [chainLen] at ht
    simp only [chainPath]
    by_cases ht1 : t ≤ d1 p r
    · rw [if_pos (hst.trans ht1), if_pos ht1]
      exact dist_segPath_le p r hpr hs hst ht1
    · by_cases hs1 : s ≤ d1 p r
      · rw [if_pos hs1, if_neg ht1]
        have hA := dist_segPath_le p r hpr hs hs1 le_rfl
        rw [segPath_end p r hpr] at hA
        have hB := dist_chainPath_le r q rs hrs (s := 0) (t := t - d1 p r)
          le_rfl (by linarith) (by linarith)
        rw [chainPath_zero r q rs hrs] at hB
        linarith [dist_triangle (segPath p r hpr s) r (chainPath r q rs hrs (t - d1 p r))]
      · rw [if_neg hs1, if_neg ht1]
        have hB := dist_chainPath_le r q rs hrs (s := s - d1 p r) (t := t - d1 p r)
          (by linarith) (by linarith) (by linarith)
        linarith

/-- Helper: every point in a chain of length `≤ D + 1` stays in `ballSG v0 (Nat.ceil D + 3)`. -/
lemma chain_support_in_ball (v0 : SG) (R : ℕ) {p q : Y0} :
    ∀ (l : List Y0), IsChain p q l →
      (∀ x ∈ l, fDist v0 x + 1 ≤ (R : ℝ)) →
      ∀ x ∈ l, x.val.support ⊆ ballSG v0 R := by
  intro l _ hbd x hx u hu
  have h1 := abs_fDist_sub_le_dist v0 x (vtx u)
  rw [fDist_vtx] at h1
  have hd1 : dist x (vtx u) ≤ 1 :=
    (dY0_le_d1_of_sameSimplex (sameSimplex_vtx_of_mem hu)).trans (d1_le_one _ _)
  have hwd : wordDist SL v0 u ≤ (R : ℝ) := by
    have := (abs_le.mp h1).1
    linarith [hbd x hx]
  rw [wordDist] at hwd
  have hnat : wordDistNat SL v0 u ≤ R := by exact_mod_cast hwd
  exact mem_ballSG_of_wordDistNat_le hnat

lemma fDist_mem_chain_le (v0 : SG) : ∀ {p q : Y0} {l : List Y0}, IsChain p q l →
    ∀ x ∈ l, fDist v0 x ≤ fDist v0 p + chainLen p q l
  | _, _, [], _, _, hx => (List.not_mem_nil hx).elim
  | p, q, r :: rs, ⟨hpr, hrs⟩, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have h1 := abs_fDist_sub_le_chainLen v0 p x [] hpr
      have h2 := (abs_le.mp h1).1
      simp only [chainLen] at h2 ⊢
      linarith [chainLen_nonneg x q rs]
    · have h1 := abs_fDist_sub_le_chainLen v0 p r [] hpr
      have h2 := (abs_le.mp h1).1
      have ih := fDist_mem_chain_le v0 hrs x hx
      simp only [chainLen] at h2 ⊢
      linarith

/-- Pigeonhole shortcutting: any chain inside `Vfin` shortens to `≤ Sfin.card` intermediate pts. -/
lemma shorten_chain {Vfin : Finset SG} (Sfin : Finset (Finset SG))
    (hSfin : ∀ s, s ⊆ Vfin → IsY0Simplex s → s ∈ Sfin) :
    ∀ (n : ℕ) (p q : Y0) (l : List Y0),
      l.length ≤ n → IsChain p q l →
      p.val.support ⊆ Vfin → q.val.support ⊆ Vfin → (∀ x ∈ l, x.val.support ⊆ Vfin) →
      ∃ l' : List Y0, l'.length ≤ Sfin.card ∧ IsChain p q l' ∧
        (∀ x ∈ l', x.val.support ⊆ Vfin) ∧ chainLen p q l' ≤ chainLen p q l := by
  intro n
  induction n with
  | zero =>
    intro p q l hlen hl _ _ _
    have hnil : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil
    exact ⟨[], Nat.zero_le _, hl, by simp, le_rfl⟩
  | succ n ih =>
    intro p q l hlen hl hp hq hsub
    by_cases hle : l.length ≤ Sfin.card
    · exact ⟨l, hle, hl, hsub, le_rfl⟩
    · -- `l.length ≥ Sfin.card + 1`, so there are `l.length + 1 > Sfin.card` steps!
      let pts : Fin (l.length + 2) → Y0 := fun i =>
        if h0 : i.val = 0 then p
        else if h1 : i.val ≤ l.length then l.get ⟨i.val - 1, by omega⟩
        else q
      have hpts_sub : ∀ i, (pts i).val.support ⊆ Vfin := by
        intro i; dsimp only [pts]
        split_ifs
        · exact hp
        · exact hsub _ (List.get_mem _ _)
        · exact hq
      -- Extract consecutive `SameSimplex` from `IsChain`
      have hstep_aux : ∀ (a b : Y0) (xs : List Y0), IsChain a b xs →
          ∀ (k : ℕ) (hk : k ≤ xs.length),
            SameSimplex
              (if hk0 : k = 0 then a else xs.get ⟨k - 1, by omega⟩)
              (if hk' : k < xs.length then xs.get ⟨k, hk'⟩ else b) := by
        intro a b xs
        induction xs generalizing a with
        | nil =>
          intro h k hk
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
          subst hk0; simpa [IsChain] using h
        | cons y ys ihxs =>
          intro ⟨hay, hyb⟩ k hk
          cases k with
          | zero => simpa using hay
          | succ k' =>
            have hk' : k' ≤ ys.length := by simpa using hk
            have := ihxs y hyb k' hk'
            cases k' with
            | zero => simpa using this
            | succ k'' => simpa using this
      let stepSimp : Fin (l.length + 1) → Finset SG := fun i =>
        (pts i.castSucc).val.support ∪ (pts i.succ).val.support
      have hstep_mem : ∀ i : Fin (l.length + 1), stepSimp i ∈ Sfin := by
        intro i
        apply hSfin _ (Finset.union_subset (hpts_sub i.castSucc) (hpts_sub i.succ))
        have hs := hstep_aux p q l hl i.val (Nat.le_of_lt_succ i.isLt)
        dsimp only [stepSimp, pts, Fin.val_castSucc, Fin.val_succ, SameSimplex] at hs ⊢
        by_cases h0 : i.val = 0
        · simp only [h0, dite_true, Nat.zero_add, Nat.one_ne_zero, dite_false]
          by_cases hl0 : 0 < l.length
          · simp only [show 1 ≤ l.length by omega, dite_true, Nat.sub_self]
            simpa [h0, hl0] using hs
          · omega
        · have hle1 : i.val ≤ l.length := Nat.le_of_lt_succ i.isLt
          simp only [h0, dite_false, hle1, dite_true, show i.val + 1 ≠ 0 by omega]
          by_cases hlt : i.val < l.length
          · simp only [show i.val + 1 ≤ l.length by omega, dite_true, Nat.add_sub_cancel]
            simpa [h0, hlt] using hs
          · simp only [show ¬ (i.val + 1 ≤ l.length) by omega, dite_false]
            simpa [h0, hlt] using hs
      have hcard : Sfin.card < (Finset.univ : Finset (Fin (l.length + 1))).card := by
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨i, -, j, -, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
        (fun i _ => hstep_mem i)
      -- WLOG `i.val < j.val`
      wlog hlt : i.val < j.val generalizing i j
      · exact this j i hij.symm heq.symm
          (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne hij).symm)
      have hsplit : ∀ (a b : Y0) (xs : List Y0) (m : ℕ) (hm : m ≤ xs.length), IsChain a b xs →
          ∃ mid : Y0,
            (mid = if h0 : m = 0 then a else xs.get ⟨m - 1, by omega⟩) ∧
            (m = 0 ∨ IsChain a mid (xs.take (m - 1))) ∧
            IsChain mid b (xs.drop m) ∧
            chainLen a b xs =
              (if m = 0 then 0 else chainLen a mid (xs.take (m - 1))) +
              chainLen mid b (xs.drop m) := by
        intro a b xs m
        induction xs generalizing a m with
        | nil =>
          intro hm h
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
          subst hm0
          exact ⟨a, rfl, Or.inl rfl, h, by simp⟩
        | cons y ys ihxs =>
          intro hm ⟨hay, hyb⟩
          cases m with
          | zero => exact ⟨a, rfl, Or.inl rfl, ⟨hay, hyb⟩, by simp⟩
          | succ m' =>
            obtain ⟨mid, hmid, hL, hR, hlen'⟩ := ihxs y m' (by simpa using hm) hyb
            refine ⟨mid, ?_, Or.inr ?_, by simpa using hR, ?_⟩
            · cases m' with
              | zero => simpa using hmid
              | succ m'' => simpa using hmid
            · cases m' with
              | zero => simpa [IsChain, hmid] using hay
              | succ m'' =>
                rcases hL with h0 | hL
                · omega
                · exact ⟨hay, hL⟩
            · cases m' with
              | zero =>
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
                  Nat.add_sub_cancel, List.take_zero, chainLen, List.drop_succ_cons,
                  List.drop_zero] at hlen' ⊢
                rw [hmid]; simp
              | succ m'' =>
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
                  Nat.add_sub_cancel, List.take_succ_cons, List.drop_succ_cons, chainLen]
                  at hlen' ⊢
                linarith
      have hsame_ij : SameSimplex (pts i.castSucc) (pts j.succ) := by
        have hsub_ij : (pts i.castSucc).val.support ∪ (pts j.succ).val.support ⊆ stepSimp i := by
          refine Finset.union_subset Finset.subset_union_left ?_
          rw [heq]; exact Finset.subset_union_right
        have hsj : IsY0Simplex (stepSimp i) := by
          have hs := hstep_aux p q l hl i.val (Nat.le_of_lt_succ i.isLt)
          dsimp only [stepSimp, pts, Fin.val_castSucc, Fin.val_succ, SameSimplex] at hs ⊢
          by_cases h0 : i.val = 0
          · simp only [h0, dite_true, Nat.zero_add, Nat.one_ne_zero, dite_false]
            have hl0 : 0 < l.length := by omega
            simp only [show 1 ≤ l.length by omega, dite_true, Nat.sub_self]
            simpa [h0, hl0] using hs
          · have hle1 : i.val ≤ l.length := Nat.le_of_lt_succ i.isLt
            have hlt1 : i.val < l.length := by omega
            simp only [h0, dite_false, hle1, dite_true, show i.val + 1 ≠ 0 by omega,
              show i.val + 1 ≤ l.length by omega, Nat.add_sub_cancel]
            simpa [h0, hlt1] using hs
        exact isY0Simplex_subset hsub_ij hsj
      obtain ⟨mi, hmi, hiL, hiR, hilen⟩ := hsplit p q l i.val (by omega) hl
      have hmi_eq : mi = pts i.castSucc := by
        rw [hmi]; dsimp only [pts, Fin.val_castSucc]
        by_cases h0 : i.val = 0
        · rw [dif_pos h0, dif_pos h0]
        · rw [dif_neg h0, dif_neg h0, dif_pos (Nat.le_of_lt_succ i.isLt)]
      by_cases hjend : j.val = l.length
      · have hpj : pts j.succ = q := by
          dsimp only [pts, Fin.val_succ]; rw [dif_neg (by omega), dif_neg (by omega)]
        rw [hpj, ← hmi_eq] at hsame_ij
        by_cases hi0 : i.val = 0
        · have hmip : mi = p := by rw [hmi, dif_pos hi0]
          rw [hmip] at hsame_ij
          exact ⟨[], Nat.zero_le _, hsame_ij, by simp, d1_le_chainLen p q l⟩
        · rcases hiL with h0 | hiL
          · exact (hi0 h0).elim
          · let l' := l.take (i.val - 1) ++ [mi]
            have hl'len : l'.length ≤ n := by
              simp only [l', List.length_append, List.length_take, List.length_singleton]
              omega
            have hl'ch : IsChain p q l' := isChain_append hiL (hsame_ij : IsChain mi q [])
            have hl'sub : ∀ x ∈ l', x.val.support ⊆ Vfin := by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hsub x (List.mem_of_mem_take hx)
              · simp only [List.mem_singleton] at hx; subst hx
                rw [hmi_eq]; exact hpts_sub i.castSucc
            have hl'cl : chainLen p q l' ≤ chainLen p q l := by
              rw [chainLen_append p mi q (l.take (i.val - 1)) [], hilen, if_neg hi0, chainLen]
              linarith [d1_le_chainLen mi q (l.drop i.val)]
            obtain ⟨l'', h1, h2, h3, h4⟩ := ih p q l' hl'len hl'ch hp hq hl'sub
            exact ⟨l'', h1, h2, h3, h4.trans hl'cl⟩
      · have hjle : j.val + 1 ≤ l.length := by omega
        obtain ⟨mj, hmj, _, hjR, hjlen⟩ := hsplit mi q (l.drop i.val) (j.val + 1 - i.val)
          (by simp; omega) hiR
        have hmj_eq : mj = pts j.succ := by
          rw [hmj, dif_neg (by omega)]
          dsimp only [pts, Fin.val_succ]
          rw [dif_neg (by omega), dif_pos hjle]
          simp only [List.get_eq_getElem, List.getElem_drop]
          congr 1; omega
        rw [← hmi_eq, ← hmj_eq] at hsame_ij
        have hdrop_eq : (l.drop i.val).drop (j.val + 1 - i.val) = l.drop (j.val + 1) := by
          rw [List.drop_drop]; congr 1; omega
        rw [hdrop_eq] at hjR hjlen
        have hmid_ch : IsChain mi q (mj :: l.drop (j.val + 1)) := ⟨hsame_ij, hjR⟩
        have hmid_len : chainLen mi q (mj :: l.drop (j.val + 1)) ≤
            chainLen mi q (l.drop i.val) := by
          rw [hjlen, if_neg (by omega), chainLen]
          linarith [d1_le_chainLen mi mj ((l.drop i.val).take (j.val + 1 - i.val - 1))]
        by_cases hi0 : i.val = 0
        · have hmip : mi = p := by rw [hmi, dif_pos hi0]
          rw [hmip] at hmid_ch hmid_len
          let l' := mj :: l.drop (j.val + 1)
          have hl'len : l'.length ≤ n := by
            simp only [l', List.length_cons, List.length_drop]; omega
          have hl'sub : ∀ x ∈ l', x.val.support ⊆ Vfin := by
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx
            · rw [hmj_eq]; exact hpts_sub j.succ
            · exact hsub x (List.mem_of_mem_drop hx)
          have hl'cl : chainLen p q l' ≤ chainLen p q l := by
            simpa [l', hi0] using hmid_len
          obtain ⟨l'', h1, h2, h3, h4⟩ := ih p q l' hl'len hmid_ch hp hq hl'sub
          exact ⟨l'', h1, h2, h3, h4.trans hl'cl⟩
        · rcases hiL with h0 | hiL
          · exact (hi0 h0).elim
          · let l' := l.take (i.val - 1) ++ mi :: mj :: l.drop (j.val + 1)
            have hl'len : l'.length ≤ n := by
              simp only [l', List.length_append, List.length_take, List.length_cons,
                List.length_drop]
              omega
            have hl'ch : IsChain p q l' := isChain_append hiL hmid_ch
            have hl'sub : ∀ x ∈ l', x.val.support ⊆ Vfin := by
              intro x hx
              rcases List.mem_append.mp hx with hx | hx
              · exact hsub x (List.mem_of_mem_take hx)
              · rcases List.mem_cons.mp hx with rfl | hx
                · rw [hmi_eq]; exact hpts_sub i.castSucc
                · rcases List.mem_cons.mp hx with rfl | hx
                  · rw [hmj_eq]; exact hpts_sub j.succ
                  · exact hsub x (List.mem_of_mem_drop hx)
            have hl'cl : chainLen p q l' ≤ chainLen p q l := by
              rw [chainLen_append p mi q (l.take (i.val - 1)) (mj :: l.drop (j.val + 1)),
                hilen, if_neg hi0]
              linarith [hmid_len]
            obtain ⟨l'', h1, h2, h3, h4⟩ := ih p q l' hl'len hl'ch hp hq hl'sub
            exact ⟨l'', h1, h2, h3, h4.trans hl'cl⟩

theorem isGeodesicSpace_Y0 : IsGeodesicSpace Y0 := by
  intro p q
  let D : ℝ := dist p q
  obtain ⟨v0, hv0⟩ := p.support_nonempty
  let R : ℕ := Nat.ceil D + 3
  let Vfin : Finset SG := ballSG v0 R
  classical
  let Sfin : Finset (Finset SG) := Vfin.powerset.filter (fun s => IsY0Simplex s)
  let N : ℕ := Sfin.card
  have hSfin : ∀ s, s ⊆ Vfin → IsY0Simplex s → s ∈ Sfin := fun s hs hsim =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hsim⟩
  have hfp : fDist v0 p ≤ 1 := by
    have h1 := abs_fDist_sub_le_dist v0 p (vtx v0)
    rw [fDist_vtx, wordDist, wordDistNat_self, Nat.cast_zero, sub_zero] at h1
    have hd1 : dist p (vtx v0) ≤ 1 :=
      (dY0_le_d1_of_sameSimplex (sameSimplex_vtx_of_mem hv0)).trans (d1_le_one _ _)
    exact (abs_le.mp h1).2.trans hd1
  have hp_sub : p.val.support ⊆ Vfin := by
    intro u hu
    have hle : wordDistNat SL v0 u ≤ 1 := by
      by_cases heq : u = v0
      · subst heq; rw [wordDistNat_self]; exact Nat.zero_le _
      · exact wordDistNat_of_isL1Edge (isL1Edge_of_mem_simplex p.simplex hv0 hu (Ne.symm heq))
    exact mem_ballSG_of_wordDistNat_le (hle.trans (by omega))
  have hq_sub : q.val.support ⊆ Vfin := by
    intro u hu
    have h1 := abs_fDist_sub_le_dist v0 p (vtx u)
    rw [fDist_vtx] at h1
    have hdq : dist q (vtx u) ≤ 1 :=
      (dY0_le_d1_of_sameSimplex (sameSimplex_vtx_of_mem hu)).trans (d1_le_one _ _)
    have hdu : dist p (vtx u) ≤ D + 1 := (dist_triangle p q (vtx u)).trans (by linarith)
    have hwd : wordDist SL v0 u ≤ (R : ℝ) := by
      have hceil : D ≤ (Nat.ceil D : ℝ) := Nat.le_ceil D
      have := (abs_le.mp h1).1
      have hR : (R : ℝ) = (Nat.ceil D : ℝ) + 3 := by push_cast [R]; ring
      linarith
    rw [wordDist] at hwd
    exact mem_ballSG_of_wordDistNat_le (by exact_mod_cast hwd)
  -- Compact space of padded `(N + 2)`-point chains inside `Vfin`
  let W := Fin (N + 2) → Vfin → ℝ
  let K : Set W :=
    {a : W |
      (∀ k u, 0 ≤ a k u) ∧
      (∀ k, ∑ u : Vfin, a k u = 1) ∧
      (∀ u : Vfin, a 0 u = p.val u.val) ∧
      (∀ u : Vfin, a (Fin.last (N + 1)) u = q.val u.val) ∧
      (∀ k : Fin (N + 1), ∃ s ∈ Sfin,
        ∀ u : Vfin, u.val ∉ s → a k.castSucc u = 0 ∧ a k.succ u = 0)}
  let lenW : W → ℝ := fun a =>
    ∑ k : Fin (N + 1), (1 / 2 : ℝ) * ∑ u : Vfin, |a k.castSucc u - a k.succ u|
  -- Convert any short chain `l` (`l.length ≤ N`) in `Vfin` to `a ∈ K` with `lenW a = chainLen`
  have toW : ∀ (l : List Y0), l.length ≤ N → IsChain p q l →
      (∀ x ∈ l, x.val.support ⊆ Vfin) →
      ∃ a ∈ K, lenW a = chainLen p q l := by
    intro l hlen hl hlsub
    -- Pad `l` with `N - l.length` copies of `q` at the end!
    let pad : List Y0 := l ++ List.replicate (N - l.length) q
    have hpad_len : pad.length = N := by simp [pad]; omega
    have hpad_ch : IsChain p q pad := by
      have hrep : ∀ m : ℕ, IsChain q q (List.replicate m q) := fun m => by
        induction m with
        | zero => exact sameSimplex_refl q
        | succ m ih => exact ⟨sameSimplex_refl q, ih⟩
      have hrep_app : ∀ (x : Y0) (xs : List Y0) (m : ℕ), IsChain x q xs →
          IsChain x q (xs ++ List.replicate m q) := by
        intro x xs m
        induction xs generalizing x with
        | nil =>
          intro h
          cases m with
          | zero => exact h
          | succ m => exact ⟨h, hrep m⟩
        | cons y ys ih =>
          intro ⟨hxy, hyq⟩
          exact ⟨hxy, ih y hyq⟩
      exact hrep_app p l (N - l.length) hl
    have hpad_cl : chainLen p q pad = chainLen p q l := by
      have hrep : ∀ m : ℕ, chainLen q q (List.replicate m q) = 0 := fun m => by
        induction m with
        | zero => exact d1_self q
        | succ m ih => simp [List.replicate_succ, chainLen, d1_self, ih]
      have hrep_app : ∀ (x : Y0) (xs : List Y0) (m : ℕ),
          chainLen x q (xs ++ List.replicate m q) = chainLen x q xs := by
        intro x xs m
        induction xs generalizing x with
        | nil =>
          cases m with
          | zero => rfl
          | succ m => simp [List.replicate_succ, chainLen, hrep m]
        | cons y ys ih => simp [chainLen, ih y]
      exact hrep_app p l (N - l.length)
    have hpad_sub : ∀ x ∈ pad, x.val.support ⊆ Vfin := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hlsub x hx
      · rw [List.eq_of_mem_replicate hx]; exact hq_sub
    let pts : Fin (N + 2) → Y0 := fun k =>
      if h0 : k.val = 0 then p
      else if h1 : k.val ≤ N then pad.get ⟨k.val - 1, by omega⟩
      else q
    let a : W := fun k u => (pts k).val u.val
    have hpts_sub : ∀ k, (pts k).val.support ⊆ Vfin := by
      intro k; dsimp only [pts]
      split_ifs
      · exact hp_sub
      · exact hpad_sub _ (List.get_mem _ _)
      · exact hq_sub
    have hpts_step : ∀ k : Fin (N + 1), SameSimplex (pts k.castSucc) (pts k.succ) := by
      have hstep_aux : ∀ (x y : Y0) (xs : List Y0), IsChain x y xs →
          ∀ (k : ℕ) (hk : k ≤ xs.length),
            SameSimplex
              (if hk0 : k = 0 then x else xs.get ⟨k - 1, by omega⟩)
              (if hk' : k < xs.length then xs.get ⟨k, hk'⟩ else y) := by
        intro x y xs
        induction xs generalizing x with
        | nil =>
          intro h k hk
          have := Nat.eq_zero_of_le_zero hk
          subst this; simpa [IsChain] using h
        | cons z zs ih =>
          intro ⟨hxz, hzy⟩ k hk
          cases k with
          | zero => simpa using hxz
          | succ k' =>
            have := ih z hzy k' (by simpa using hk)
            cases k' <;> simpa using this
      intro k
      have hs := hstep_aux p q pad hpad_ch k.val (by omega)
      dsimp only [pts, Fin.val_castSucc, Fin.val_succ]
      by_cases h0 : k.val = 0
      · simp only [h0, dite_true, Nat.zero_add, Nat.one_ne_zero, dite_false]
        by_cases hN : 0 < N
        · simp only [show 1 ≤ N by omega, dite_true, Nat.sub_self]
          simpa [h0, hpad_len, hN] using hs
        · have hN0 : N = 0 := by omega
          simp only [hN0, show ¬ (1 ≤ 0) by omega, dite_false]
          simpa [h0, hpad_len, hN0] using hs
      · have hle1 : k.val ≤ N := Nat.le_of_lt_succ k.isLt
        simp only [h0, dite_false, hle1, dite_true, show k.val + 1 ≠ 0 by omega]
        by_cases hlt : k.val < N
        · simp only [show k.val + 1 ≤ N by omega, dite_true, Nat.add_sub_cancel]
          simpa [h0, hpad_len, hlt] using hs
        · simp only [show ¬ (k.val + 1 ≤ N) by omega, dite_false]
          simpa [h0, hpad_len, hlt] using hs
    have haK : a ∈ K := by
      refine ⟨fun k u => (pts k).nonneg u.val, ?_, ?_, ?_, ?_⟩
      · intro k
        have hs := (pts k).sum_eq_one
        rw [Finsupp.sum_of_support_subset _ (hpts_sub k) _ (fun _ _ => rfl)] at hs
        rw [← hs]; exact Finset.sum_coe_sort Vfin (fun u => (pts k).val u)
      · intro u; simp [a, pts]
      · intro u; simp [a, pts]
      · intro k
        refine ⟨(pts k.castSucc).val.support ∪ (pts k.succ).val.support,
          hSfin _ (Finset.union_subset (hpts_sub k.castSucc) (hpts_sub k.succ)) (hpts_step k), ?_⟩
        intro u hu
        simp only [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hu
        exact hu
    have halen : lenW a = chainLen p q l := by
      rw [← hpad_cl]
      have hterm : ∀ k : Fin (N + 1),
          (1 / 2 : ℝ) * ∑ u : Vfin, |a k.castSucc u - a k.succ u| =
            d1 (pts k.castSucc) (pts k.succ) := by
        intro k
        rw [d1_eq_sum_of_subset _ _ (hpts_sub k.castSucc) (hpts_sub k.succ)]
        congr 1
        exact Finset.sum_coe_sort Vfin (fun u => |(pts k.castSucc).val u - (pts k.succ).val u|)
      simp only [lenW, hterm]
      -- Sum of `d1 (pts k) (pts (k+1))` equals `chainLen p q pad`
      have hsum_aux : ∀ (m : ℕ) (x y : Y0) (xs : List Y0) (hm : xs.length = m),
          ∑ k : Fin (m + 1),
            d1 (if h0 : k.val = 0 then x else xs.get ⟨k.val - 1, by omega⟩)
               (if h1 : k.val < m then xs.get ⟨k.val, by omega⟩ else y) =
            chainLen x y xs := by
        intro m
        induction m with
        | zero =>
          intro x y xs hm
          have hnil : xs = [] := List.eq_nil_of_length_eq_zero hm
          subst hnil; simp [chainLen]
        | succ m ih =>
          intro x y xs hm
          cases xs with
          | nil => simp at hm
          | cons z zs =>
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, Nat.zero_lt_succ, Fin.val_succ,
              Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel, chainLen]
            congr 1
            have := ih z y zs (by simpa using hm)
            rw [← this]
            refine Finset.sum_congr rfl fun k _ => ?_
            refine Fin.cases ?_ ?_ k
            · simp; rfl
            · intro k'; simp
      rw [← hsum_aux N p q pad hpad_len]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [pts, Fin.val_castSucc, Fin.val_succ]
      refine congrArg₂ d1 ?_ ?_
      · by_cases h0 : k.val = 0
        · rw [dif_pos h0, dif_pos h0]
        · rw [dif_neg h0, dif_neg h0, dif_pos (Nat.le_of_lt_succ k.isLt)]
      · rw [dif_neg (by omega)]
        by_cases hlt : k.val < N
        · rw [dif_pos (by omega), dif_pos hlt]
          simp only [Nat.add_sub_cancel]
        · rw [dif_neg (by omega), dif_neg hlt]
    exact ⟨a, haK, halen⟩
  -- Convert any `a ∈ K` back to an actual `IsChain p q l` with `chainLen p q l = lenW a`!
  have fromW : ∀ a ∈ K, ∃ l : List Y0, IsChain p q l ∧ chainLen p q l = lenW a := by
    rintro a ⟨hnn, hsum, ha0, haN, hsim⟩
    let mkY (k : Fin (N + 2)) : Y0 :=
      { val := Finsupp.onFinset Vfin (fun u => if hu : u ∈ Vfin then a k ⟨u, hu⟩ else 0)
          (fun u hu => by by_contra h; exact hu (dif_neg h))
        nonneg := fun u => by
          simp only [Finsupp.onFinset_apply]
          split_ifs with hu
          · exact hnn k ⟨u, hu⟩
          · exact le_rfl
        sum_eq_one := by
          have hsub : (Finsupp.onFinset Vfin (fun u => if hu : u ∈ Vfin then a k ⟨u, hu⟩ else 0)
              (fun u hu => by by_contra h; exact hu (dif_neg h))).support ⊆ Vfin :=
            Finsupp.support_onFinset_subset
          rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => rfl)]
          have : ∑ u ∈ Vfin, (if hu : u ∈ Vfin then a k ⟨u, hu⟩ else 0) =
              ∑ u : Vfin, a k u := by
            rw [← Finset.sum_coe_sort Vfin (fun u => if hu : u ∈ Vfin then a k ⟨u, hu⟩ else 0)]
            refine Finset.sum_congr rfl fun u _ => dif_pos u.property
          simpa [Finsupp.onFinset_apply, this] using hsum k
        simplex := by
          -- Pick adjacent step containing `k`
          by_cases hk : k.val < N + 1
          · obtain ⟨s, hs, hzero⟩ := hsim ⟨k.val, hk⟩
            have hss : IsY0Simplex s := (Finset.mem_filter.mp hs).2
            refine isY0Simplex_subset (fun u hu => ?_) hss
            rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hu
            by_cases hv : u ∈ Vfin
            · rw [dif_pos hv] at hu
              by_contra hus
              exact hu (hzero ⟨u, hv⟩ hus).1
            · exact (hu (dif_neg hv)).elim
          · have hkl : k = Fin.last (N + 1) := Fin.ext (by simp [Fin.last]; omega)
            subst hkl
            refine isY0Simplex_subset (fun u hu => ?_) q.simplex
            rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hu
            by_cases hv : u ∈ Vfin
            · rw [dif_pos hv, haN ⟨u, hv⟩] at hu
              exact Finsupp.mem_support_iff.mpr hu
            · exact (hu (dif_neg hv)).elim }
    have hmk0 : mkY 0 = p := by
      apply Y0.ext; apply Finsupp.ext; intro u
      simp only [mkY, Finsupp.onFinset_apply]
      by_cases hv : u ∈ Vfin
      · rw [dif_pos hv, ha0 ⟨u, hv⟩]
      · rw [dif_neg hv]; exact (Finsupp.notMem_support_iff.mp (fun h => hv (hp_sub h))).symm
    have hmkN : mkY (Fin.last (N + 1)) = q := by
      apply Y0.ext; apply Finsupp.ext; intro u
      simp only [mkY, Finsupp.onFinset_apply]
      by_cases hv : u ∈ Vfin
      · rw [dif_pos hv, haN ⟨u, hv⟩]
      · rw [dif_neg hv]; exact (Finsupp.notMem_support_iff.mp (fun h => hv (hq_sub h))).symm
    have hmk_step : ∀ k : Fin (N + 1), SameSimplex (mkY k.castSucc) (mkY k.succ) := by
      intro k
      obtain ⟨s, hs, hzero⟩ := hsim k
      refine isY0Simplex_subset (fun u hu => ?_) (Finset.mem_filter.mp hs).2
      rcases Finset.mem_union.mp hu with hu | hu <;>
        (rw [Finsupp.mem_support_iff, Finsupp.onFinset_apply] at hu;
         by_cases hv : u ∈ Vfin;
         · rw [dif_pos hv] at hu; by_contra hus
           first | exact hu (hzero ⟨u, hv⟩ hus).1 | exact hu (hzero ⟨u, hv⟩ hus).2
         · exact (hu (dif_neg hv)).elim)
    have hmk_d1 : ∀ k : Fin (N + 1),
        d1 (mkY k.castSucc) (mkY k.succ) =
          (1 / 2 : ℝ) * ∑ u : Vfin, |a k.castSucc u - a k.succ u| := by
      intro k
      have hsup : ∀ k' : Fin (N + 2), (mkY k').val.support ⊆ Vfin := fun k' => by
        dsimp only [mkY]; exact Finsupp.support_onFinset_subset
      rw [d1_eq_sum_of_subset _ _ (hsup k.castSucc) (hsup k.succ)]
      congr 1
      rw [← Finset.sum_coe_sort Vfin]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [mkY, u.property]
    -- Build chain list `[mkY 1, ..., mkY N]` from `mkY 0 = p` to `mkY (N+1) = q`
    have build : ∀ (m : ℕ) (f : Fin (m + 2) → Y0),
        (∀ k : Fin (m + 1), SameSimplex (f k.castSucc) (f k.succ)) →
        ∃ l : List Y0, IsChain (f 0) (f (Fin.last (m + 1))) l ∧
          chainLen (f 0) (f (Fin.last (m + 1))) l =
            ∑ k : Fin (m + 1), d1 (f k.castSucc) (f k.succ) := by
      intro m
      induction m with
      | zero =>
        intro f hf
        exact ⟨[], hf 0, by simp [chainLen]⟩
      | succ m ih =>
        intro f hf
        obtain ⟨l, hl, hcl⟩ := ih (fun k => f k.succ) (fun k => hf k.succ)
        have h0 : Fin.succ (0 : Fin (m + 2)) = 1 := rfl
        have hlast : (Fin.last (m + 1)).succ = Fin.last (m + 1 + 1) := Fin.succ_last _
        rw [h0, hlast] at hl hcl
        refine ⟨f 1 :: l, ⟨hf 0, hl⟩, ?_⟩
        rw [chainLen, hcl]
        symm
        rw [Fin.sum_univ_succ]
        rfl
    obtain ⟨l, hl, hcl⟩ := build N mkY hmk_step
    rw [hmk0, hmkN] at hl hcl
    refine ⟨l, hl, ?_⟩
    rw [hcl]; simp only [lenW, hmk_d1]
  -- Show `K` is compact and nonempty, then minimize `lenW` on `K`!
  have hK_sub : K ⊆ Set.univ.pi (fun _ : Fin (N + 2) =>
      Set.univ.pi (fun _ : Vfin => Set.Icc (0 : ℝ) 1)) := by
    rintro a ⟨hnn, hsum, _, _, _⟩ k _ u _
    refine ⟨hnn k u, ?_⟩
    have := Finset.single_le_sum (fun v _ => hnn k v) (Finset.mem_univ u)
    linarith [hsum k]
  have hcoord : ∀ (k : Fin (N + 2)) (u : Vfin), Continuous (fun a : W => a k u) :=
    fun k u => (continuous_apply u).comp (continuous_apply k)
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {a : W | ∀ k u, 0 ≤ a k u} := by
      have : {a : W | ∀ k u, 0 ≤ a k u} = ⋂ k, ⋂ u, {a : W | 0 ≤ a k u} := by ext a; simp
      rw [this]
      exact isClosed_iInter fun k => isClosed_iInter fun u =>
        isClosed_le continuous_const (hcoord k u)
    have h2 : IsClosed {a : W | ∀ k, ∑ u : Vfin, a k u = 1} := by
      have : {a : W | ∀ k, ∑ u : Vfin, a k u = 1} =
          ⋂ k, {a : W | ∑ u : Vfin, a k u = 1} := by ext a; simp
      rw [this]
      exact isClosed_iInter fun k =>
        isClosed_eq (continuous_finsetSum _ fun u _ => hcoord k u) continuous_const
    have h3 : IsClosed {a : W | ∀ u : Vfin, a 0 u = p.val u.val} := by
      have : {a : W | ∀ u : Vfin, a 0 u = p.val u.val} =
          ⋂ u : Vfin, {a : W | a 0 u = p.val u.val} := by ext a; simp
      rw [this]
      exact isClosed_iInter fun u => isClosed_eq (hcoord 0 u) continuous_const
    have h4 : IsClosed {a : W | ∀ u : Vfin, a (Fin.last (N + 1)) u = q.val u.val} := by
      have : {a : W | ∀ u : Vfin, a (Fin.last (N + 1)) u = q.val u.val} =
          ⋂ u : Vfin, {a : W | a (Fin.last (N + 1)) u = q.val u.val} := by ext a; simp
      rw [this]
      exact isClosed_iInter fun u => isClosed_eq (hcoord (Fin.last (N + 1)) u) continuous_const
    have h5 : IsClosed {a : W | ∀ k : Fin (N + 1), ∃ s ∈ Sfin,
        ∀ u : Vfin, u.val ∉ s → a k.castSucc u = 0 ∧ a k.succ u = 0} := by
      have : {a : W | ∀ k : Fin (N + 1), ∃ s ∈ Sfin,
          ∀ u : Vfin, u.val ∉ s → a k.castSucc u = 0 ∧ a k.succ u = 0} =
        ⋂ k : Fin (N + 1), ⋃ s ∈ Sfin, ⋂ u : Vfin, ⋂ _ : u.val ∉ s,
          {a : W | a k.castSucc u = 0 ∧ a k.succ u = 0} := by ext a; simp
      rw [this]
      exact isClosed_iInter fun k => Sfin.finite_toSet.isClosed_biUnion fun s _ =>
        isClosed_iInter fun u => isClosed_iInter fun _ =>
          (isClosed_eq (hcoord k.castSucc u) continuous_const).inter
            (isClosed_eq (hcoord k.succ u) continuous_const)
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hK_compact : IsCompact K :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      hK_closed hK_sub
  -- Every chain with `chainLen < D + 1` yields a point in `K` with `lenW ≤ chainLen`
  have exists_in_K_lt : ∀ ε > 0, ∃ a ∈ K, lenW a < D + ε := by
    intro ε hε
    let δ := min ε 1
    have hδ : 0 < δ := lt_min hε zero_lt_one
    obtain ⟨x, ⟨l, hl, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (dY0_set_nonempty p q) (by linarith : D < D + δ)
    have hlen1 : chainLen p q l ≤ D + 1 :=
      le_of_lt (lt_of_lt_of_le hlt (by linarith [min_le_right ε 1]))
    have hlsub : ∀ y ∈ l, y.val.support ⊆ Vfin :=
      chain_support_in_ball v0 R l hl (fun y hy => by
        have hfy := fDist_mem_chain_le v0 hl y hy
        have hceil : D ≤ (Nat.ceil D : ℝ) := Nat.le_ceil D
        have hR : (R : ℝ) = (Nat.ceil D : ℝ) + 3 := by push_cast [R]; ring
        linarith)
    obtain ⟨l', hlen', hl', hl'sub, hcl'⟩ :=
      shorten_chain Sfin hSfin l.length p q l le_rfl hl hp_sub hq_sub hlsub
    obtain ⟨a, haK, halen⟩ := toW l' hlen' hl' hl'sub
    exact ⟨a, haK, by linarith [min_le_left ε 1]⟩
  have hK_ne : K.Nonempty := by
    obtain ⟨a, haK, _⟩ := exists_in_K_lt 1 zero_lt_one
    exact ⟨a, haK⟩
  have hlenW_cont : Continuous lenW :=
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul (continuous_finsetSum _ fun u _ =>
        ((hcoord k.castSucc u).sub (hcoord k.succ u)).abs)
  obtain ⟨aMin, haMinK, haMin⟩ := hK_compact.exists_isMinOn hK_ne hlenW_cont.continuousOn
  obtain ⟨lMin, hlMin, hclMin⟩ := fromW aMin haMinK
  have hcl_eq : chainLen p q lMin = D := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      obtain ⟨a, haK, hlt⟩ := exists_in_K_lt ((chainLen p q lMin - D) / 2) (by linarith)
      have hmin : lenW aMin ≤ lenW a := haMin haK
      linarith
    · exact dY0_le_chainLen hlMin
  -- Now `γ := chainPath p q lMin hlMin` is an isometric embedding `[0, D] → Y0`!
  refine ⟨chainPath p q lMin hlMin, chainPath_zero p q lMin hlMin,
    by change chainPath p q lMin hlMin D = q; rw [← hcl_eq]; exact chainPath_end p q lMin hlMin, ?_⟩
  intro s t hs0 hsD ht0 htD
  have hle : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → v ≤ D →
      dist (chainPath p q lMin hlMin u) (chainPath p q lMin hlMin v) = v - u := by
    intro u v hu huv hv
    have h1 := dist_chainPath_le p q lMin hlMin (le_rfl : (0 : ℝ) ≤ 0) hu (by linarith)
    have h2 := dist_chainPath_le p q lMin hlMin hu huv (by linarith)
    have h3 := dist_chainPath_le p q lMin hlMin (hu.trans huv) hv (by linarith)
    rw [chainPath_zero p q lMin hlMin] at h1
    rw [show D = chainLen p q lMin from hcl_eq.symm, chainPath_end p q lMin hlMin] at h3
    have ht1 : D ≤ dist p (chainPath p q lMin hlMin u) + dist (chainPath p q lMin hlMin u) q :=
      dist_triangle p (chainPath p q lMin hlMin u) q
    have ht2 : dist (chainPath p q lMin hlMin u) q ≤
        dist (chainPath p q lMin hlMin u) (chainPath p q lMin hlMin v) +
        dist (chainPath p q lMin hlMin v) q :=
      dist_triangle (chainPath p q lMin hlMin u) (chainPath p q lMin hlMin v) q
    linarith
  rcases le_total s t with hst | hts
  · rw [hle hs0 hst htD, abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [dist_comm, hle ht0 hts hsD, abs_of_nonneg (by linarith)]

/-! ### Part 3: Contractibility of finite-depth subcomplexes and `∀ m, IsKConnected m Y0` -/

abbrev I01 : Type := Set.Icc (0 : ℝ) 1

lemma abs_val_sub_le_two_dist (p q : Y0) (u : SG) : |p.val u - q.val u| ≤ 2 * dist p q := by
  let S := p.val.support ∪ q.val.support
  have hd : d1 p q = (1 / 2 : ℝ) * ∑ v ∈ S, |p.val v - q.val v| :=
    d1_eq_sum_of_subset p q Finset.subset_union_left Finset.subset_union_right
  have hle : |p.val u - q.val u| ≤ ∑ v ∈ S, |p.val v - q.val v| := by
    by_cases hu : u ∈ S
    · exact Finset.single_le_sum (fun v _ => abs_nonneg (p.val v - q.val v)) hu
    · simp only [S, Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hu
      rw [hu.1, hu.2, sub_self, abs_zero]
      exact Finset.sum_nonneg fun v _ => abs_nonneg (p.val v - q.val v)
  have hdY : d1 p q ≤ dist p q := d1_le_dY0 p q
  linarith

lemma continuous_Y0_val (u : SG) : Continuous (fun p : Y0 => p.val u) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / 2, by linarith, fun q hq => ?_⟩
  rw [Real.dist_eq]
  have := abs_val_sub_le_two_dist q p u
  linarith

def simplexSet (s : Finset SG) : Set Y0 := {p : Y0 | p.val.support ⊆ s}

lemma isClosed_simplexSet (s : Finset SG) : IsClosed (simplexSet s) := by
  have hEq : simplexSet s = ⋂ u : {u : SG // u ∉ s}, {p : Y0 | p.val u.val = 0} := by
    ext p
    simp only [simplexSet, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h ⟨u, hu⟩
      exact Finsupp.notMem_support_iff.mp (fun hp => hu (h hp))
    · intro h u hu
      by_contra hus
      exact (Finsupp.mem_support_iff.mp hu) (h ⟨u, hus⟩)
  rw [hEq]
  exact isClosed_iInter fun u => isClosed_eq (continuous_Y0_val u.val) continuous_const

lemma ball_subset_finite_star (p : Y0) (P : Finset SG → Prop) :
    ∃ F : Finset (Finset SG),
      (∀ s ∈ F, IsY0Simplex s ∧ P s) ∧
      {q : Y0 | P q.val.support} ∩ Metric.ball p (1 / 2) ⊆ ⋃ s ∈ F, simplexSet s := by
  classical
  obtain ⟨u0, hu0⟩ := p.support_nonempty
  obtain ⟨B, hB⟩ : ∃ B : Finset SG, ∀ w, wordDistNat SL u0 w ≤ 2 → w ∈ B :=
    ⟨ballSG u0 2, fun _ => mem_ballSG_of_wordDistNat_le⟩
  let F := B.powerset.filter (fun s => IsY0Simplex s ∧ P s)
  refine ⟨F, fun s hs => (Finset.mem_filter.mp hs).2, ?_⟩
  rintro q ⟨hqP, hqball⟩
  rw [Metric.mem_ball, dist_comm] at hqball
  have hd1 : d1 p q < 1 / 2 := (d1_le_dY0 p q).trans_lt hqball
  have hndisj : ¬ Disjoint p.val.support q.val.support := fun hd => by
    have := d1_eq_one_of_disjoint hd; linarith
  rw [Finset.not_disjoint_iff] at hndisj
  obtain ⟨u, hup, huq⟩ := hndisj
  have hsub : q.val.support ⊆ B := by
    intro w hw
    have h1 : wordDistNat SL u0 u ≤ 1 := by
      by_cases heq : u0 = u
      · subst heq; rw [wordDistNat_self]; exact Nat.zero_le _
      · exact wordDistNat_of_isL1Edge (isL1Edge_of_mem_simplex p.simplex hu0 hup heq)
    have h2 : wordDistNat SL u w ≤ 1 := by
      by_cases heq : u = w
      · subst heq; rw [wordDistNat_self]; exact Nat.zero_le _
      · exact wordDistNat_of_isL1Edge (isL1Edge_of_mem_simplex q.simplex huq hw heq)
    exact hB w ((wordDistNat_triangle u0 u w).trans (by omega))
  have hmemF : q.val.support ∈ F :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, q.simplex, hqP⟩
  exact Set.mem_biUnion hmemF (Finset.Subset.refl _)

/-- Local-finiteness pasting: a map on `I01 × A` (`A = {p | P p.val.support}`) is continuous
whenever its restriction to every closed simplex of `A` is continuous. -/
lemma continuous_of_simplexSet {P : Finset SG → Prop}
    {H : I01 × {p : Y0 // P p.val.support} → Y0}
    (hsim : ∀ s : Finset SG, IsY0Simplex s → P s →
      ContinuousOn H {z : I01 × {p : Y0 // P p.val.support} | z.2.val ∈ simplexSet s}) :
    Continuous H := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, ⟨p₀, hp₀⟩⟩
  obtain ⟨F, hF, hcov⟩ := ball_subset_finite_star p₀ P
  let E (s : Finset SG) : Set (I01 × {p : Y0 // P p.val.support}) :=
    {z | z.2.val ∈ simplexSet s}
  have hE_closed : ∀ s, IsClosed (E s) := fun s =>
    (isClosed_simplexSet s).preimage (continuous_subtype_val.comp continuous_snd)
  have hcont_F : ContinuousOn H (⋃ s ∈ F, E s) := by
    classical
    revert hF
    refine Finset.induction_on F ?_ ?_
    · intro _; simp
    · intro a s has ih hF
      have ha : ContinuousOn H (E a) :=
        hsim a (hF a (Finset.mem_insert_self a s)).1 (hF a (Finset.mem_insert_self a s)).2
      have hs : ContinuousOn H (⋃ t ∈ s, E t) :=
        ih (fun t ht => hF t (Finset.mem_insert_of_mem ht))
      have hs_closed : IsClosed (⋃ t ∈ s, E t) :=
        s.finite_toSet.isClosed_biUnion fun t _ => hE_closed t
      have hEq : (⋃ t ∈ insert a s, E t) = E a ∪ ⋃ t ∈ s, E t := by ext z; simp
      rw [hEq]
      exact ha.union_of_isClosed hs (hE_closed a) hs_closed
  let U : Set (I01 × {p : Y0 // P p.val.support}) :=
    {z | z.2.val ∈ Metric.ball p₀ (1 / 2)}
  have hU_open : IsOpen U :=
    Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd)
  have hU_sub : U ⊆ ⋃ s ∈ F, E s := by
    rintro ⟨t, ⟨q, hq⟩⟩ hqU
    have := hcov ⟨hq, hqU⟩
    rcases Set.mem_iUnion₂.mp this with ⟨s, hsF, hqs⟩
    exact Set.mem_iUnion₂.mpr ⟨s, hsF, hqs⟩
  have hmemU : (⟨t₀, ⟨p₀, hp₀⟩⟩ : I01 × {p : Y0 // P p.val.support}) ∈ U :=
    Metric.mem_ball_self (by norm_num)
  exact (hcont_F.mono hU_sub).continuousAt (hU_open.mem_nhds hmemU)

/-- Coordinate-wise continuity inside a single target simplex `t` (`IsY0Simplex t`). -/
lemma continuousOn_of_coords_in_simplex {A : Set Y0} {E : Set (I01 × A)} {H : I01 × A → Y0}
    {t : Finset SG} (ht : IsY0Simplex t)
    (hmap : ∀ z ∈ E, H z ∈ simplexSet t)
    (hcoord : ∀ u ∈ t, ContinuousOn (fun z => (H z).val u) E) :
    ContinuousOn H E := by
  intro z₀ hz₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- Sum of `|(H z).val u - (H z₀).val u|` over `u ∈ t` tends to `0`
  have htend : Filter.Tendsto (fun z => (1 / 2 : ℝ) * ∑ u ∈ t, |(H z).val u - (H z₀).val u|)
      (nhdsWithin z₀ E) (nhds 0) := by
    have h0 : (1 / 2 : ℝ) * ∑ u ∈ t, |(H z₀).val u - (H z₀).val u| = 0 := by simp
    conv_rhs => rw [← h0]
    refine Filter.Tendsto.const_mul (1 / 2 : ℝ) (tendsto_finsetSum t fun u hu => ?_)
    exact ((hcoord u hu z₀ hz₀).sub tendsto_const_nhds).abs
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ, hball⟩ := htend ε hε
  refine ⟨δ, hδ, fun z hz hdz => ?_⟩
  have hsame : SameSimplex (H z) (H z₀) :=
    isY0Simplex_subset (Finset.union_subset (hmap z hz) (hmap z₀ hz₀)) ht
  rw [show dist (H z) (H z₀) = d1 (H z) (H z₀) from dY0_eq_d1_of_sameSimplex hsame,
    d1_eq_sum_of_subset _ _ (hmap z hz) (hmap z₀ hz₀)]
  have := hball hz hdz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _))] at this
  exact this

/-! #### Elementary strong-deformation primitives: `rTri` and `slideEdge` -/

/-- `A` continuously deforms inside `Y0` into `B`. -/
def DeformsInto (A B : Set Y0) : Prop :=
  ∃ H : C(I01 × A, Y0),
    (∀ x : A, H (⟨0, by norm_num⟩, x) = x.val) ∧
    (∀ x : A, H (⟨1, by norm_num⟩, x) ∈ B)

lemma deformsInto_refl (A : Set Y0) : DeformsInto A A :=
  ⟨⟨fun z => z.2.val, continuous_subtype_val.comp continuous_snd⟩,
    fun _ => rfl, fun x => x.property⟩

lemma deformsInto_mono {A B C : Set Y0} (h : DeformsInto A B) (hBC : B ⊆ C) : DeformsInto A C := by
  rcases h with ⟨H, h0, h1⟩
  exact ⟨H, h0, fun x => hBC (h1 x)⟩

lemma deformsInto_trans {A B C : Set Y0} (h1 : DeformsInto A B) (h2 : DeformsInto B C) :
    DeformsInto A C := by
  rcases h1 with ⟨H1, h10, h11⟩
  rcases h2 with ⟨H2, h20, h21⟩
  let r1 : A → B := fun x => ⟨H1 (⟨1, by norm_num⟩, x), h11 x⟩
  have hr1 : Continuous r1 :=
    (H1.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _
  let Hfun : I01 × A → Y0 := fun z =>
    if h : z.1.val ≤ 1 / 2 then
      H1 (⟨2 * z.1.val, by linarith [z.1.property.1], by linarith⟩, z.2)
    else
      H2 (⟨2 * z.1.val - 1, by linarith, by linarith [z.1.property.2]⟩, r1 z.2)
  have hcont : Continuous Hfun := by
    let S1 : Set (I01 × A) := {z | z.1.val ≤ 1 / 2}
    let S2 : Set (I01 × A) := {z | 1 / 2 ≤ z.1.val}
    have hS1 : IsClosed S1 :=
      isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hS2 : IsClosed S2 :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
    have hcov : S1 ∪ S2 = Set.univ := by
      ext z; simp only [S1, S2, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact le_total _ _
    have hc1 : ContinuousOn Hfun S1 := by
      let g1 : I01 × A → Y0 := fun z =>
        H1 (⟨max 0 (min 1 (2 * z.1.val)), le_max_left _ _,
          max_le (by norm_num) (min_le_left _ _)⟩, z.2)
      have hg1 : Continuous g1 :=
        H1.continuous.comp (((continuous_const.max (continuous_const.min
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).subtype_mk _).prodMk
          continuous_snd)
      refine hg1.continuousOn.congr fun z hz => ?_
      have hz' : z.1.val ≤ 1 / 2 := hz
      simp only [Hfun, dif_pos hz', g1]
      refine congrArg H1 (Prod.ext (Subtype.ext ?_) rfl)
      dsimp only
      rw [min_eq_right (by linarith : 2 * z.1.val ≤ 1),
        max_eq_right (by linarith [z.1.property.1] : 0 ≤ 2 * z.1.val)]
    have hc2 : ContinuousOn Hfun S2 := by
      let g2 : I01 × A → Y0 := fun z =>
        H2 (⟨max 0 (min 1 (2 * z.1.val - 1)), le_max_left _ _,
          max_le (by norm_num) (min_le_left _ _)⟩, r1 z.2)
      have hg2 : Continuous g2 :=
        H2.continuous.comp (((continuous_const.max (continuous_const.min
          ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
            continuous_const))).subtype_mk _).prodMk (hr1.comp continuous_snd))
      refine hg2.continuousOn.congr fun z hz => ?_
      by_cases hlt : z.1.val ≤ 1 / 2
      · have heq : z.1.val = 1 / 2 := le_antisymm hlt hz
        simp only [Hfun, dif_pos hlt, g2, heq]
        have h1eq : (⟨2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ : I01) = ⟨1, by norm_num⟩ :=
          Subtype.ext (by norm_num)
        have h0eq : (⟨max 0 (min 1 (2 * (1 / 2 : ℝ) - 1)), by norm_num, by norm_num⟩ : I01) =
            ⟨0, by norm_num⟩ := Subtype.ext (by norm_num)
        rw [h1eq, h0eq, h20]
      · simp only [Hfun, dif_neg hlt, g2]
        refine congrArg H2 (Prod.ext (Subtype.ext ?_) rfl)
        dsimp only
        rw [min_eq_right (by linarith [z.1.property.2] : 2 * z.1.val - 1 ≤ 1),
          max_eq_right (by linarith : 0 ≤ 2 * z.1.val - 1)]
    rw [← continuousOn_univ, ← hcov]
    exact hc1.union_of_isClosed hc2 hS1 hS2
  refine ⟨⟨Hfun, hcont⟩, fun x => ?_, fun x => ?_⟩
  · simp only [ContinuousMap.coe_mk, Hfun, dif_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h0eq : (⟨2 * (0 : ℝ), by norm_num, by norm_num⟩ : I01) = ⟨0, by norm_num⟩ :=
      Subtype.ext (by norm_num)
    rw [h0eq]; exact h10 x
  · simp only [ContinuousMap.coe_mk, Hfun, dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
    have h1eq : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : I01) = ⟨1, by norm_num⟩ :=
      Subtype.ext (by norm_num)
    rw [h1eq]; exact h21 (r1 x)

/-- Elementary triangle collapse `(t0 + 2τm) w0 + (t1 - τm) w1 + (t2 - τm) w2` (`m = min t1 t2`). -/
noncomputable def rTri (w0 w1 w2 : SG) (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h12 : w1 ≠ w2)
    (hT : IsY0Simplex {w0, w1, w2}) (τ : I01) (p : Y0)
    (hp : p.val.support ⊆ {w0, w1, w2}) : Y0 where
  val :=
    let m := min (p.val w1) (p.val w2)
    p.val + Finsupp.single w0 (2 * τ.val * m) - Finsupp.single w1 (τ.val * m) -
      Finsupp.single w2 (τ.val * m)
  nonneg u := by
    dsimp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    have hτ0 : 0 ≤ τ.val := τ.property.1
    have hτ1 : τ.val ≤ 1 := τ.property.2
    have hm0 : 0 ≤ min (p.val w1) (p.val w2) := le_min (p.nonneg w1) (p.nonneg w2)
    have hm1 : min (p.val w1) (p.val w2) ≤ p.val w1 := min_le_left _ _
    have hm2 : min (p.val w1) (p.val w2) ≤ p.val w2 := min_le_right _ _
    by_cases hu0 : w0 = u
    · subst hu0; simp [h01, h02]; nlinarith [p.nonneg w0]
    · by_cases hu1 : w1 = u
      · subst hu1; simp [hu0, h12]; nlinarith
      · by_cases hu2 : w2 = u
        · subst hu2; simp [hu0, hu1]; nlinarith
        · simp [hu0, hu1, hu2, p.nonneg u]
  sum_eq_one := by
    let m := min (p.val w1) (p.val w2)
    let T : Finset SG := {w0, w1, w2}
    have hsub : (p.val + Finsupp.single w0 (2 * τ.val * m) - Finsupp.single w1 (τ.val * m) -
        Finsupp.single w2 (τ.val * m)).support ⊆ T := by
      intro u hu
      by_contra huT
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at huT
      have hp0 : p.val u = 0 := Finsupp.notMem_support_iff.mp (fun h => by
        have := hp h; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        tauto)
      have : (p.val + Finsupp.single w0 (2 * τ.val * m) - Finsupp.single w1 (τ.val * m) -
          Finsupp.single w2 (τ.val * m)) u = 0 := by
        simp [hp0, Ne.symm huT.1, Ne.symm huT.2.1, Ne.symm huT.2.2]
      exact (Finsupp.mem_support_iff.mp hu) this
    rw [Finsupp.sum_of_support_subset _ hsub (fun _ x => x) (fun _ _ => rfl)]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hp1 : ∑ u ∈ T, p.val u = 1 := p.sum_of_subset hp
    have hs0 : ∑ u ∈ T, Finsupp.single w0 (2 * τ.val * m) u = 2 * τ.val * m := by
      rw [Finset.sum_eq_single w0]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact (h (by simp [T])).elim
    have hs1 : ∑ u ∈ T, Finsupp.single w1 (τ.val * m) u = τ.val * m := by
      rw [Finset.sum_eq_single w1]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact (h (by simp [T])).elim
    have hs2 : ∑ u ∈ T, Finsupp.single w2 (τ.val * m) u = τ.val * m := by
      rw [Finset.sum_eq_single w2]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact (h (by simp [T])).elim
    rw [hp1, hs0, hs1, hs2]; ring
  simplex := by
    refine isY0Simplex_subset ?_ hT
    intro u hu
    by_contra huT
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huT
    have hp0 : p.val u = 0 := Finsupp.notMem_support_iff.mp (fun h => by
      have := hp h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto)
    have : (p.val + Finsupp.single w0 (2 * τ.val * min (p.val w1) (p.val w2)) -
        Finsupp.single w1 (τ.val * min (p.val w1) (p.val w2)) -
        Finsupp.single w2 (τ.val * min (p.val w1) (p.val w2))) u = 0 := by
      simp [hp0, Ne.symm huT.1, Ne.symm huT.2.1, Ne.symm huT.2.2]
    exact (Finsupp.mem_support_iff.mp hu) this

lemma rTri_support_subset (w0 w1 w2 : SG) (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h12 : w1 ≠ w2)
    (hT : IsY0Simplex {w0, w1, w2}) (τ : I01) (p : Y0) (hp : p.val.support ⊆ {w0, w1, w2}) :
    (rTri w0 w1 w2 h01 h02 h12 hT τ p hp).val.support ⊆ {w0, w1, w2} := by
  intro u hu
  by_contra huT
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huT
  have hp0 : p.val u = 0 := Finsupp.notMem_support_iff.mp (fun h => by
    have := hp h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto)
  have : (rTri w0 w1 w2 h01 h02 h12 hT τ p hp).val u = 0 := by
    simp [rTri, hp0, Ne.symm huT.1, Ne.symm huT.2.1, Ne.symm huT.2.2]
  exact (Finsupp.mem_support_iff.mp hu) this

lemma rTri_zero (w0 w1 w2 : SG) (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h12 : w1 ≠ w2)
    (hT : IsY0Simplex {w0, w1, w2}) (p : Y0) (hp : p.val.support ⊆ {w0, w1, w2}) :
    rTri w0 w1 w2 h01 h02 h12 hT ⟨0, by norm_num⟩ p hp = p := by
  apply Y0.ext; simp [rTri]

lemma rTri_of_min_zero (w0 w1 w2 : SG) (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h12 : w1 ≠ w2)
    (hT : IsY0Simplex {w0, w1, w2}) (τ : I01) (p : Y0) (hp : p.val.support ⊆ {w0, w1, w2})
    (hm : min (p.val w1) (p.val w2) = 0) :
    rTri w0 w1 w2 h01 h02 h12 hT τ p hp = p := by
  apply Y0.ext; simp [rTri, hm]

lemma rTri_one_not_mem (w0 w1 w2 : SG) (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h12 : w1 ≠ w2)
    (hT : IsY0Simplex {w0, w1, w2}) (p : Y0) (hp : p.val.support ⊆ {w0, w1, w2}) :
    ¬ (w1 ∈ (rTri w0 w1 w2 h01 h02 h12 hT ⟨1, by norm_num⟩ p hp).val.support ∧
       w2 ∈ (rTri w0 w1 w2 h01 h02 h12 hT ⟨1, by norm_num⟩ p hp).val.support) := by
  rintro ⟨h1, h2⟩
  rcases le_total (p.val w1) (p.val w2) with hle | hle
  · apply Finsupp.mem_support_iff.mp h1
    simp [rTri, h01, h12.symm, min_eq_left hle]
  · apply Finsupp.mem_support_iff.mp h2
    simp [rTri, h02, h12, min_eq_right hle]

lemma rTri_swap (w0 w1 w2 : SG) (h01 : w0 ≠ w1) (h02 : w0 ≠ w2) (h12 : w1 ≠ w2)
    (hT : IsY0Simplex {w0, w1, w2}) (hT' : IsY0Simplex {w0, w2, w1})
    (τ : I01) (p : Y0) (hp : p.val.support ⊆ {w0, w1, w2}) (hp' : p.val.support ⊆ {w0, w2, w1}) :
    rTri w0 w1 w2 h01 h02 h12 hT τ p hp = rTri w0 w2 w1 h02 h01 h12.symm hT' τ p hp' := by
  apply Y0.ext; apply Finsupp.ext; intro u
  simp only [rTri, Finsupp.sub_apply, Finsupp.add_apply, min_comm (p.val w1) (p.val w2)]
  ring

/-- Generic simultaneous triangle collapse across disjoint free faces in a subcomplex `P_A`. -/
lemma deformsInto_of_triCollapse {PA PB : Finset SG → Prop}
    (hPA_down : ∀ {s t}, s ⊆ t → PA t → PA s)
    (IsTarget : SG → SG → SG → Prop)
    (hT_valid : ∀ w0 w1 w2, IsTarget w0 w1 w2 →
      w0 ≠ w1 ∧ w0 ≠ w2 ∧ w1 ≠ w2 ∧ IsY0Simplex {w0, w1, w2} ∧ PA {w0, w1, w2})
    (hT_free : ∀ {s w0 w1 w2}, IsY0Simplex s → PA s → IsTarget w0 w1 w2 →
      w1 ∈ s → w2 ∈ s → s ⊆ {w0, w1, w2})
    (hT_uniq : ∀ {s w0 w1 w2 w0' w1' w2'}, IsY0Simplex s → PA s →
      IsTarget w0 w1 w2 → w1 ∈ s → w2 ∈ s →
      IsTarget w0' w1' w2' → w1' ∈ s → w2' ∈ s →
      w0 = w0' ∧ ((w1 = w1' ∧ w2 = w2') ∨ (w1 = w2' ∧ w2 = w1')))
    (hT_done : ∀ {s}, IsY0Simplex s → PA s →
      (∀ w0 w1 w2, IsTarget w0 w1 w2 → ¬ (w1 ∈ s ∧ w2 ∈ s)) → PB s) :
    DeformsInto {p : Y0 | PA p.val.support} {p : Y0 | PB p.val.support} := by
  classical
  let A := {p : Y0 // PA p.val.support}
  let hasTarget (p : Y0) : Prop :=
    ∃ w0 w1 w2, IsTarget w0 w1 w2 ∧ w1 ∈ p.val.support ∧ w2 ∈ p.val.support
  let Hfun : I01 × A → Y0 := fun z =>
    if h : hasTarget z.2.val then
      let w0 := Classical.choose h
      let w1 := Classical.choose (Classical.choose_spec h)
      let w2 := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      let hw := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
      let hv := hT_valid w0 w1 w2 hw.1
      rTri w0 w1 w2 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1 z.1 z.2.val
        (hT_free z.2.val.simplex z.2.property hw.1 hw.2.1 hw.2.2)
    else z.2.val
  have hEq_on_tri : ∀ (w0 w1 w2 : SG) (hw : IsTarget w0 w1 w2) (z : I01 × A)
      (hz : z.2.val.val.support ⊆ {w0, w1, w2}),
      Hfun z = rTri w0 w1 w2 (hT_valid _ _ _ hw).1 (hT_valid _ _ _ hw).2.1
        (hT_valid _ _ _ hw).2.2.1 (hT_valid _ _ _ hw).2.2.2.1 z.1 z.2.val hz := by
    intro w0 w1 w2 hw z hz
    by_cases h : hasTarget z.2.val
    · simp only [Hfun, dif_pos h]
      set w0' := Classical.choose h
      set w1' := Classical.choose (Classical.choose_spec h)
      set w2' := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      have hw' := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
      have huniq := hT_uniq (hT_valid w0 w1 w2 hw).2.2.2.1 (hT_valid w0 w1 w2 hw).2.2.2.2
        hw (by simp) (by simp) hw'.1 (hz hw'.2.1) (hz hw'.2.2)
      rcases huniq with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rfl
      · exact rTri_swap _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [Hfun, dif_neg h]
      have hnot : ¬ (w1 ∈ z.2.val.val.support ∧ w2 ∈ z.2.val.val.support) :=
        fun h12 => h ⟨w0, w1, w2, hw, h12.1, h12.2⟩
      have hmin : min (z.2.val.val w1) (z.2.val.val w2) = 0 := by
        by_cases h1 : w1 ∈ z.2.val.val.support
        · have h2 : z.2.val.val w2 = 0 :=
            Finsupp.notMem_support_iff.mp (fun hm => hnot ⟨h1, hm⟩)
          rw [h2, min_eq_right (z.2.val.nonneg w1)]
        · have h10 : z.2.val.val w1 = 0 := Finsupp.notMem_support_iff.mp h1
          rw [h10, min_eq_left (z.2.val.nonneg w2)]
      exact (rTri_of_min_zero _ _ _ _ _ _ _ _ _ _ hmin).symm
  have hcont : Continuous Hfun := by
    refine continuous_of_simplexSet fun s hs hPA => ?_
    by_cases h : ∃ w0 w1 w2, IsTarget w0 w1 w2 ∧ w1 ∈ s ∧ w2 ∈ s
    · rcases h with ⟨w0, w1, w2, hw, hw1, hw2⟩
      have hs_sub : s ⊆ {w0, w1, w2} := hT_free hs hPA hw hw1 hw2
      have hv := hT_valid w0 w1 w2 hw
      refine continuousOn_of_coords_in_simplex hv.2.2.2.1 ?_ ?_
      · intro z hz
        rw [hEq_on_tri w0 w1 w2 hw z (hz.trans hs_sub)]
        exact rTri_support_subset _ _ _ _ _ _ _ _ _ _
      · intro u _
        have hEq : Set.EqOn (fun z => (Hfun z).val u)
            (fun z => z.2.val.val u +
              Finsupp.single w0 (2 * z.1.val * min (z.2.val.val w1) (z.2.val.val w2)) u -
              Finsupp.single w1 (z.1.val * min (z.2.val.val w1) (z.2.val.val w2)) u -
              Finsupp.single w2 (z.1.val * min (z.2.val.val w1) (z.2.val.val w2)) u)
            {z : I01 × A | z.2.val ∈ simplexSet s} := fun z hz => by
          dsimp only; rw [hEq_on_tri w0 w1 w2 hw z (hz.trans hs_sub)]; rfl
        refine ContinuousOn.congr ?_ hEq
        have hcY : ∀ v : SG, Continuous (fun z : I01 × A => z.2.val.val v) := fun v =>
          (continuous_Y0_val v).comp (continuous_subtype_val.comp continuous_snd)
        have hcT : Continuous (fun z : I01 × A => z.1.val) :=
          continuous_subtype_val.comp continuous_fst
        have hcM : Continuous (fun z : I01 × A => min (z.2.val.val w1) (z.2.val.val w2)) :=
          (hcY w1).min (hcY w2)
        have hcS : ∀ (w : SG) (c : ℝ),
            Continuous (fun z : I01 × A =>
              Finsupp.single w (c * z.1.val * min (z.2.val.val w1) (z.2.val.val w2)) u) := by
          intro w c
          by_cases hwu : w = u
          · subst hwu; simp only [Finsupp.single_eq_same]
            exact ((continuous_const.mul hcT).mul hcM)
          · have h0 : (fun z : I01 × A =>
                Finsupp.single w (c * z.1.val * min (z.2.val.val w1) (z.2.val.val w2)) u) =
                fun _ => 0 := funext fun _ => Finsupp.single_eq_of_ne (Ne.symm hwu)
            rw [h0]; exact continuous_const
        have hcS1 : ∀ w : SG,
            Continuous (fun z : I01 × A =>
              Finsupp.single w (z.1.val * min (z.2.val.val w1) (z.2.val.val w2)) u) := by
          intro w
          by_cases hwu : w = u
          · subst hwu; simp only [Finsupp.single_eq_same]; exact hcT.mul hcM
          · have h0 : (fun z : I01 × A =>
                Finsupp.single w (z.1.val * min (z.2.val.val w1) (z.2.val.val w2)) u) =
                fun _ => 0 := funext fun _ => Finsupp.single_eq_of_ne (Ne.symm hwu)
            rw [h0]; exact continuous_const
        exact ((((hcY u).add (hcS w0 2)).sub (hcS1 w1)).sub (hcS1 w2)).continuousOn
    · refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun z hz => ?_
      have hnot : ¬ hasTarget z.2.val := fun ⟨w0, w1, w2, hw, h1, h2⟩ =>
        h ⟨w0, w1, w2, hw, hz h1, hz h2⟩
      simp [Hfun, dif_neg hnot]
  refine ⟨⟨Hfun, hcont⟩, fun x => ?_, fun x => ?_⟩
  · dsimp only [ContinuousMap.coe_mk, Hfun]
    split_ifs with h
    · exact rTri_zero _ _ _ _ _ _ _ _ _
    · rfl
  · dsimp only [ContinuousMap.coe_mk]
    by_cases h : hasTarget x.val
    · rcases h with ⟨w0, w1, w2, hw, hw1, hw2⟩
      have hsub := hT_free x.val.simplex x.property hw hw1 hw2
      have hv := hT_valid w0 w1 w2 hw
      rw [hEq_on_tri w0 w1 w2 hw (⟨1, by norm_num⟩, x) hsub]
      have hsupp_sub := rTri_support_subset w0 w1 w2 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
        ⟨1, by norm_num⟩ x.val hsub
      have hPA' : PA (rTri w0 w1 w2 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
          ⟨1, by norm_num⟩ x.val hsub).val.support :=
        hPA_down hsupp_sub hv.2.2.2.2
      refine hT_done (rTri _ _ _ _ _ _ _ _ _ _).simplex hPA' ?_
      intro w0' w1' w2' hw' ⟨hm1, hm2⟩
      have huniq := hT_uniq hv.2.2.2.1 hv.2.2.2.2 hw (by simp) (by simp) hw'
        (hsupp_sub hm1) (hsupp_sub hm2)
      rcases huniq with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact rTri_one_not_mem _ _ _ _ _ _ _ _ _ ⟨hm1, hm2⟩
      · exact rTri_one_not_mem _ _ _ _ _ _ _ _ _ ⟨hm2, hm1⟩
    · simp only [Hfun, dif_neg h]
      exact hT_done x.val.simplex x.property
        (fun w0 w1 w2 hw h12 => h ⟨w0, w1, w2, hw, h12.1, h12.2⟩)

/-- Elementary edge slide `p + (τ * p w1) • δ_{w0} - (τ * p w1) • δ_{w1}`. -/
noncomputable def slideEdge (w0 w1 : SG) (hne : w0 ≠ w1) (hE : IsY0Simplex {w0, w1})
    (τ : I01) (p : Y0) (hp : p.val.support ⊆ {w0, w1}) : Y0 where
  val := p.val + Finsupp.single w0 (τ.val * p.val w1) - Finsupp.single w1 (τ.val * p.val w1)
  nonneg u := by
    dsimp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hu0 : w0 = u
    · subst hu0; simp [hne]; nlinarith [τ.property.1, p.nonneg w0, p.nonneg w1]
    · by_cases hu1 : w1 = u
      · subst hu1; simp [hu0]; nlinarith [τ.property.1, τ.property.2, p.nonneg w1]
      · simp [hu0, hu1, p.nonneg u]
  sum_eq_one := by
    let E : Finset SG := {w0, w1}
    have hsub : (p.val + Finsupp.single w0 (τ.val * p.val w1) -
        Finsupp.single w1 (τ.val * p.val w1)).support ⊆ E := by
      intro u hu; by_contra huE
      simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at huE
      have hp0 : p.val u = 0 := Finsupp.notMem_support_iff.mp (fun h => by
        have := hp h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto)
      have : (p.val + Finsupp.single w0 (τ.val * p.val w1) -
          Finsupp.single w1 (τ.val * p.val w1)) u = 0 := by
        simp [hp0, Ne.symm huE.1, Ne.symm huE.2]
      exact (Finsupp.mem_support_iff.mp hu) this
    rw [Finsupp.sum_of_support_subset _ hsub (fun _ x => x) (fun _ _ => rfl)]
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hp1 : ∑ u ∈ E, p.val u = 1 := p.sum_of_subset hp
    have hs0 : ∑ u ∈ E, Finsupp.single w0 (τ.val * p.val w1) u = τ.val * p.val w1 := by
      rw [Finset.sum_eq_single w0]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact (h (by simp [E])).elim
    have hs1 : ∑ u ∈ E, Finsupp.single w1 (τ.val * p.val w1) u = τ.val * p.val w1 := by
      rw [Finset.sum_eq_single w1]
      · simp
      · intro u _ hu; simp [Ne.symm hu]
      · intro h; exact (h (by simp [E])).elim
    rw [hp1, hs0, hs1]; ring
  simplex := by
    refine isY0Simplex_subset ?_ hE
    intro u hu; by_contra huE
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huE
    have hp0 : p.val u = 0 := Finsupp.notMem_support_iff.mp (fun h => by
      have := hp h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto)
    have : (p.val + Finsupp.single w0 (τ.val * p.val w1) -
        Finsupp.single w1 (τ.val * p.val w1)) u = 0 := by
      simp [hp0, Ne.symm huE.1, Ne.symm huE.2]
    exact (Finsupp.mem_support_iff.mp hu) this

lemma slideEdge_support_subset (w0 w1 : SG) (hne : w0 ≠ w1) (hE : IsY0Simplex {w0, w1})
    (τ : I01) (p : Y0) (hp : p.val.support ⊆ {w0, w1}) :
    (slideEdge w0 w1 hne hE τ p hp).val.support ⊆ {w0, w1} := by
  intro u hu; by_contra huE
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at huE
  have hp0 : p.val u = 0 := Finsupp.notMem_support_iff.mp (fun h => by
    have := hp h; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto)
  have : (slideEdge w0 w1 hne hE τ p hp).val u = 0 := by
    simp [slideEdge, hp0, Ne.symm huE.1, Ne.symm huE.2]
  exact (Finsupp.mem_support_iff.mp hu) this

/-- Generic simultaneous edge slide removing free vertices `IsFreeVtx`. -/
lemma deformsInto_of_edgeSlide {PA PB : Finset SG → Prop}
    (IsFreeVtx : SG → Prop) (anchor : SG → SG)
    (hV_valid : ∀ w1, IsFreeVtx w1 →
      anchor w1 ≠ w1 ∧ IsL1Edge (anchor w1) w1 ∧ ¬ IsFreeVtx (anchor w1))
    (hV_free : ∀ {s w1}, IsY0Simplex s → PA s → IsFreeVtx w1 → w1 ∈ s → s ⊆ {anchor w1, w1})
    (hV_done : ∀ {s}, IsY0Simplex s → (∀ u ∈ s, ¬ IsFreeVtx u) →
      ((∃ t, PA t ∧ s ⊆ t) ∨ (∃ w1, IsFreeVtx w1 ∧ s ⊆ {anchor w1})) → PB s) :
    DeformsInto {p : Y0 | PA p.val.support} {p : Y0 | PB p.val.support} := by
  classical
  let A := {p : Y0 // PA p.val.support}
  let hasFree (p : Y0) : Prop := ∃ w1 ∈ p.val.support, IsFreeVtx w1
  let Hfun : I01 × A → Y0 := fun z =>
    if h : hasFree z.2.val then
      let w1 := Classical.choose h
      let hw := Classical.choose_spec h
      let hv := hV_valid w1 hw.2
      slideEdge (anchor w1) w1 hv.1 (Or.inr (Or.inl ⟨anchor w1, w1, hv.2.1, rfl⟩)) z.1 z.2.val
        (hV_free z.2.val.simplex z.2.property hw.2 hw.1)
    else z.2.val
  have hEq_on_edge : ∀ (w1 : SG) (hw1 : IsFreeVtx w1) (z : I01 × A)
      (hz : z.2.val.val.support ⊆ {anchor w1, w1}),
      Hfun z = slideEdge (anchor w1) w1 (hV_valid w1 hw1).1
        (Or.inr (Or.inl ⟨anchor w1, w1, (hV_valid w1 hw1).2.1, rfl⟩)) z.1 z.2.val hz := by
    intro w1 hw1 z hz
    by_cases h : hasFree z.2.val
    · simp only [Hfun, dif_pos h]
      set w1' := Classical.choose h
      have hw' := Classical.choose_spec h
      have hmem := hz hw'.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with heq | rfl
      · exfalso; rw [heq] at hw'; exact (hV_valid w1 hw1).2.2 hw'.2
      · rfl
    · simp only [Hfun, dif_neg h]
      have h0 : z.2.val.val w1 = 0 :=
        Finsupp.notMem_support_iff.mp (fun hm => h ⟨w1, hm, hw1⟩)
      apply Y0.ext; simp [slideEdge, h0]
  have hcont : Continuous Hfun := by
    refine continuous_of_simplexSet fun s hs hPA => ?_
    by_cases h : ∃ w1 ∈ s, IsFreeVtx w1
    · rcases h with ⟨w1, hw1s, hw1⟩
      have hs_sub := hV_free hs hPA hw1 hw1s
      have hv := hV_valid w1 hw1
      have hE : IsY0Simplex {anchor w1, w1} := Or.inr (Or.inl ⟨anchor w1, w1, hv.2.1, rfl⟩)
      refine continuousOn_of_coords_in_simplex hE ?_ ?_
      · intro z hz
        rw [hEq_on_edge w1 hw1 z (hz.trans hs_sub)]
        exact slideEdge_support_subset _ _ _ _ _ _ _
      · intro u _
        have hEq : Set.EqOn (fun z => (Hfun z).val u)
            (fun z => z.2.val.val u +
              Finsupp.single (anchor w1) (z.1.val * z.2.val.val w1) u -
              Finsupp.single w1 (z.1.val * z.2.val.val w1) u)
            {z : I01 × A | z.2.val ∈ simplexSet s} := fun z hz => by
          dsimp only; rw [hEq_on_edge w1 hw1 z (hz.trans hs_sub)]; rfl
        refine ContinuousOn.congr ?_ hEq
        have hcY : ∀ v : SG, Continuous (fun z : I01 × A => z.2.val.val v) := fun v =>
          (continuous_Y0_val v).comp (continuous_subtype_val.comp continuous_snd)
        have hcT : Continuous (fun z : I01 × A => z.1.val) :=
          continuous_subtype_val.comp continuous_fst
        have hcS : ∀ w : SG,
            Continuous (fun z : I01 × A => Finsupp.single w (z.1.val * z.2.val.val w1) u) := by
          intro w
          by_cases hwu : w = u
          · subst hwu; simp only [Finsupp.single_eq_same]; exact hcT.mul (hcY w1)
          · have h0 : (fun z : I01 × A => Finsupp.single w (z.1.val * z.2.val.val w1) u) =
                fun _ => 0 := funext fun _ => Finsupp.single_eq_of_ne (Ne.symm hwu)
            rw [h0]; exact continuous_const
        exact (((hcY u).add (hcS (anchor w1))).sub (hcS w1)).continuousOn
    · refine (continuous_subtype_val.comp continuous_snd).continuousOn.congr fun z hz => ?_
      have hnot : ¬ hasFree z.2.val := fun ⟨w1, hm, hf⟩ => h ⟨w1, hz hm, hf⟩
      simp [Hfun, dif_neg hnot]
  refine ⟨⟨Hfun, hcont⟩, fun x => ?_, fun x => ?_⟩
  · dsimp only [ContinuousMap.coe_mk, Hfun]
    split_ifs with h
    · apply Y0.ext; simp [slideEdge]
    · rfl
  · dsimp only [ContinuousMap.coe_mk]
    by_cases h : hasFree x.val
    · rcases h with ⟨w1, hw1s, hw1⟩
      have hsub := hV_free x.val.simplex x.property hw1 hw1s
      have hv := hV_valid w1 hw1
      rw [hEq_on_edge w1 hw1 (⟨1, by norm_num⟩, x) hsub]
      have hsupp : (slideEdge (anchor w1) w1 hv.1
          (Or.inr (Or.inl ⟨anchor w1, w1, hv.2.1, rfl⟩)) ⟨1, by norm_num⟩ x.val hsub).val.support ⊆
          {anchor w1} := by
        intro u hu
        have hm := slideEdge_support_subset _ _ _ _ _ _ _ hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with rfl | rfl
        · rfl
        · exfalso; apply Finsupp.mem_support_iff.mp hu
          simp [slideEdge, hv.1]
      refine hV_done (slideEdge _ _ _ _ _ _ _).simplex ?_ (Or.inr ⟨w1, hw1, hsupp⟩)
      intro u hu
      rw [Finset.mem_singleton.mp (hsupp hu)]
      exact hv.2.2
    · simp only [Hfun, dif_neg h]
      exact hV_done x.val.simplex (fun u hu hf => h ⟨u, hu, hf⟩)
        (Or.inl ⟨x.val.val.support, x.property, Finset.Subset.refl _⟩)

/-! #### Instantiating the 3 families of strong deformation retractions on `Y0` -/

/-- Vertices of `mkLTri v b k i j` are pairwise distinct. -/
lemma mkLTri_distinct (v : SG) (b : Bool) (k i j : Fin 2) :
    v ≠ triV1 v b k i ∧ v ≠ triV2 v b k j ∧ triV1 v b k i ≠ triV2 v b k j :=
  ⟨fun h => not_isL1Edge_self v (by have h1 := isL1Edge_v_triV1 v b k i; rwa [← h] at h1),
   fun h => not_isL1Edge_self v (by have h1 := isL1Edge_v_triV2 v b k j; rwa [← h] at h1),
   fun h => not_isL1Edge_self (triV1 v b k i)
     (by have h1 := isL1Edge_triV1_triV2 v b k i j; rwa [← h] at h1)⟩

/-- If `z' = z * dirGen b k` has `distLine z' < distLine z`, then `z' = parentZ z` and
`lastLetter z = (k, !b)`. -/
lemma eq_parentZ_of_distLine_lt {z : F2} {b : Bool} {k : Fin 2}
    (h : distLine (z * dirGen b k) < distLine z) :
    z * dirGen b k = parentZ z ∧ lastLetter z = (k, !b) := by
  rcases mul_dirGen_cases z b k with ⟨hp, _, hll⟩ | ⟨_, _, _, hdl⟩
  · exact ⟨hp, hll⟩
  · rw [hdl] at h
    split_ifs at h with h0
    · omega
    · omega

/-- If `z1 = z0 * dirGen b k` has `distLine z0 < distLine z1`, then `z0 = parentZ z1` and
`lastLetter z1 = (k, b)`. -/
lemma eq_parentZ_of_distLine_gt {z0 : F2} {b : Bool} {k : Fin 2}
    (h : distLine z0 < distLine (z0 * dirGen b k)) :
    parentZ (z0 * dirGen b k) = z0 ∧ lastLetter (z0 * dirGen b k) = (k, b) ∧
      distLine (z0 * dirGen b k) = distLine z0 + 1 := by
  rcases mul_dirGen_cases z0 b k with ⟨hp, _, _⟩ | ⟨hp, _, hll, hdl⟩
  · rw [hp] at h
    by_cases h0 : 0 < distLine z0
    · rw [distLine_parentZ h0] at h; omega
    · have hz0 : distLine z0 = 0 := by omega
      have : distLine (parentZ z0) = 0 := by
        have hnil := List.eq_nil_of_length_eq_zero hz0
        rw [distLine, toWord_parentZ, List.length_eq_zero_iff, stripGa_eq_nil_iff]
        intro p hp
        exact (stripGa_eq_nil_iff z0.toWord).mp hnil p (List.dropLast_subset _ hp)
      omega
  · refine ⟨hp, hll, ?_⟩
    rw [hdl] at h ⊢
    split_ifs at h ⊢ with h0
    · omega
    · rfl

/-- If `IsL1Edge u w` and `distLine w.z < distLine u.z`, then `w` is one of the 4 shallower
neighbors `triV1 u b k i` or `triV2 u b k j` where `(k, !b) = lastLetter u.z`. -/
lemma isL1Edge_shallower_cases {u w : SG} (he : IsL1Edge u w)
    (hlt : distLine w.val.2.2 < distLine u.val.2.2) :
    let k := (lastLetter u.val.2.2).1
    let b := !(lastLetter u.val.2.2).2
    (∃ i : Fin 2, w = triV1 u b k i) ∨ (∃ j : Fin 2, w = triV2 u b k j) := by
  intro k b
  rcases Finset.mem_image.mp he with ⟨⟨dir, i, j⟩, _, hEq⟩
  have hmul : w = u * slGen dir i j := by rw [hEq, mul_inv_cancel_left]
  rcases u with ⟨⟨x, y, z⟩, hu⟩
  fin_cases dir
  · have : w.val.2.2 = z := by simp [hmul, slGen, mkSG]
    change distLine w.val.2.2 < distLine z at hlt
    rw [this] at hlt; omega
  · have : w.val.2.2 = z := by simp [hmul, slGen, mkSG]
    change distLine w.val.2.2 < distLine z at hlt
    rw [this] at hlt; omega
  · have hz : w.val.2.2 = z * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
    rw [hz] at hlt
    have ⟨_, hll⟩ := eq_parentZ_of_distLine_lt hlt
    have hk : k = j := by simp [k, hll]
    have hb : b = false := by simp [b, hll]
    left; refine ⟨i, ?_⟩; apply Subtype.ext
    simp [hmul, triV1, slGen, mkSG, dirGen, hk, hb]
  · have hz : w.val.2.2 = z * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
    rw [hz] at hlt
    have ⟨_, hll⟩ := eq_parentZ_of_distLine_lt hlt
    have hk : k = i := by simp [k, hll]
    have hb : b = true := by simp [b, hll]
    left; refine ⟨j, ?_⟩; apply Subtype.ext
    simp [hmul, triV1, slGen, mkSG, dirGen, hk, hb]
  · have hz : w.val.2.2 = z * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
    rw [hz] at hlt
    have ⟨_, hll⟩ := eq_parentZ_of_distLine_lt hlt
    have hk : k = j := by simp [k, hll]
    have hb : b = false := by simp [b, hll]
    right; refine ⟨i, ?_⟩; apply Subtype.ext
    simp [hmul, triV2, slGen, mkSG, dirGen, hk, hb]
  · have hz : w.val.2.2 = z * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
    rw [hz] at hlt
    have ⟨_, hll⟩ := eq_parentZ_of_distLine_lt hlt
    have hk : k = i := by simp [k, hll]
    have hb : b = true := by simp [b, hll]
    right; refine ⟨j, ?_⟩; apply Subtype.ext
    simp [hmul, triV2, slGen, mkSG, dirGen, hk, hb]

/-- Subcomplex `Y0Depth K` of points supported at `distLine ≤ K`. -/
def PDepth (K : ℕ) (s : Finset SG) : Prop := ∀ u ∈ s, distLine u.val.2.2 ≤ K

/-- Strong deformation retraction `Y0Depth (K + 1) → Y0Depth K` in 4 elementary collapses. -/
lemma deformsInto_depth_succ (K : ℕ) :
    DeformsInto {p : Y0 | PDepth (K + 1) p.val.support} {p : Y0 | PDepth K p.val.support} := by
  -- Intermediate simplex predicates
  let P0 := PDepth (K + 1)
  let P1 (s : Finset SG) : Prop :=
    P0 s ∧ ∀ u ∈ s, ∀ w ∈ s, distLine u.val.2.2 = K + 1 → distLine w.val.2.2 = K + 1 → u = w
  let P2 (s : Finset SG) : Prop :=
    P1 s ∧ ∀ u ∈ s, distLine u.val.2.2 = K + 1 →
      let k := (lastLetter u.val.2.2).1; let b := !(lastLetter u.val.2.2).2
      triV1 u b k 1 ∉ s ∧ triV2 u b k 1 ∉ s
  let P3 (s : Finset SG) : Prop :=
    P2 s ∧ ∀ u ∈ s, distLine u.val.2.2 = K + 1 →
      let k := (lastLetter u.val.2.2).1; let b := !(lastLetter u.val.2.2).2
      triV2 u b k 0 ∉ s
  -- Any triangle `mkLTri v b k i j` in `P1` containing `u` with `distLine u.z = K+1` has `v = u`
  have hTri_in_P1 : ∀ {v : SG} {b : Bool} {k i j : Fin 2} {u : SG},
      P1 (mkLTri v b k i j) → u ∈ mkLTri v b k i j → distLine u.val.2.2 = K + 1 →
      v = u ∧ k = (lastLetter u.val.2.2).1 ∧ b = !(lastLetter u.val.2.2).2 := by
    intro v b k i j u hP1 hu hdu
    have hneq := (mkLTri_distinct v b k i j).2.2
    have h12_z : (triV1 v b k i).val.2.2 = (triV2 v b k j).val.2.2 := rfl
    have hv : v = u := by
      simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · rfl
      · exfalso; exact hneq (hP1.2 _ (by simp [mkLTri]) _ (by simp [mkLTri]) hdu (h12_z ▸ hdu))
      · exfalso; exact hneq (hP1.2 _ (by simp [mkLTri]) _ (by simp [mkLTri]) (h12_z.symm ▸ hdu) hdu)
    subst hv
    have hlt : distLine (v.val.2.2 * dirGen b k) < distLine v.val.2.2 := by
      have hle : distLine (triV1 v b k i).val.2.2 ≤ K + 1 := hP1.1 _ (by simp [mkLTri])
      have hne : distLine (triV1 v b k i).val.2.2 ≠ K + 1 := fun heq =>
        (mkLTri_distinct v b k i j).1 (hP1.2 v (by simp [mkLTri]) _ (by simp [mkLTri]) hdu heq)
      change distLine (v.val.2.2 * dirGen b k) ≤ K + 1 at hle
      change distLine (v.val.2.2 * dirGen b k) ≠ K + 1 at hne
      omega
    have ⟨_, hll⟩ := eq_parentZ_of_distLine_lt hlt
    exact ⟨rfl, by simp [hll], by simp [hll]⟩
  -- Substep 1: `P0 → P1` (collapse all Type-`-` triangles with base at depth `K + 1`)
  have step1 : DeformsInto {p : Y0 | P0 p.val.support} {p : Y0 | P1 p.val.support} := by
    let T1 (w0 w1 w2 : SG) : Prop :=
      distLine w0.val.2.2 = K ∧ ∃ (b : Bool) (k i j : Fin 2),
        distLine (w0.val.2.2 * dirGen b k) = K + 1 ∧ w1 = triV1 w0 b k i ∧ w2 = triV2 w0 b k j
    -- Helper: recover `(w0, w1, w2)` uniquely from `{w1, w2}`!
    have hT1_recover : ∀ {w0 w1 w2 : SG}, T1 w0 w1 w2 →
        w1.val.2.2 = w2.val.2.2 ∧ distLine w1.val.2.2 = K + 1 ∧
        w0.val.1 = w2.val.1 ∧ w0.val.2.1 = w1.val.2.1 ∧
        w0.val.2.2 = parentZ w1.val.2.2 ∧
        ht (w1.val.1⁻¹ * w2.val.1) = if (lastLetter w1.val.2.2).2 then 1 else -1 := by
      rintro w0 w1 w2 ⟨hd0, b, k, i, j, hd1, rfl, rfl⟩
      have hgt : distLine w0.val.2.2 < distLine (w0.val.2.2 * dirGen b k) := by omega
      have ⟨hp, hll, _⟩ := eq_parentZ_of_distLine_gt hgt
      refine ⟨rfl, hd1, rfl, rfl, hp.symm, ?_⟩
      change ht ((w0.val.1 * dirGen (!b) i)⁻¹ * w0.val.1) = _
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, dirGen_inv, Bool.not_not, ht_dirGen]
      simp [triV1, mkSG, hll]
    have hT1_free : ∀ {s w0 w1 w2}, IsY0Simplex s → P0 s → T1 w0 w1 w2 →
        w1 ∈ s → w2 ∈ s → s ⊆ {w0, w1, w2} := by
      intro s w0 w1 w2 hs hP0 hT1 hw1 hw2
      rcases hs with h1 | ⟨a, b, _, rfl⟩ | ⟨v, b', k', i', j', rfl, _⟩
      · intro u hu; have := Finset.card_le_one.mp h1 u hu w1 hw1; subst this; simp
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2 hu ⊢
        rcases hT1 with ⟨_, b0, k0, i0, j0, _, rfl, rfl⟩
        have hne := (mkLTri_distinct w0 b0 k0 i0 j0).2.2
        rcases hw1 with h1a | h1b <;> rcases hw2 with h2a | h2b
        · exact (hne (h1a.trans h2a.symm)).elim
        · rcases hu with rfl | rfl
          · exact Or.inr (Or.inl h1a.symm)
          · exact Or.inr (Or.inr h2b.symm)
        · rcases hu with rfl | rfl
          · exact Or.inr (Or.inr h2a.symm)
          · exact Or.inr (Or.inl h1b.symm)
        · exact (hne (h1b.trans h2b.symm)).elim
      · have hrec := hT1_recover hT1
        have hne : w1 ≠ w2 := by
          rcases hT1 with ⟨_, b0, k0, i0, j0, _, rfl, rfl⟩; exact (mkLTri_distinct _ _ _ _ _).2.2
        have hvz_ne : v.val.2.2 ≠ v.val.2.2 * dirGen b' k' := fun h =>
          dirGen_ne_one b' k' (by simpa using h.symm)
        simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        have h12 : (w1 = triV1 v b' k' i' ∧ w2 = triV2 v b' k' j') ∨
            (w1 = triV2 v b' k' j' ∧ w2 = triV1 v b' k' i') := by
          rcases hw1 with h1 | h1 | h1 <;> rcases hw2 with h2 | h2 | h2
          · exact (hne (h1.trans h2.symm)).elim
          · exfalso; apply hvz_ne
            exact (congrArg (fun g : SG => g.val.2.2) h1.symm).trans
              (hrec.1.trans (by rw [h2]; rfl))
          · exfalso; apply hvz_ne
            exact (congrArg (fun g : SG => g.val.2.2) h1.symm).trans
              (hrec.1.trans (by rw [h2]; rfl))
          · exfalso; apply hvz_ne
            exact (congrArg (fun g : SG => g.val.2.2) h2.symm).trans
              (hrec.1.symm.trans (by rw [h1]; rfl))
          · exact (hne (h1.trans h2.symm)).elim
          · exact Or.inl ⟨h1, h2⟩
          · exfalso; apply hvz_ne
            exact (congrArg (fun g : SG => g.val.2.2) h2.symm).trans
              (hrec.1.symm.trans (by rw [h1]; rfl))
          · exact Or.inr ⟨h1, h2⟩
          · exact (hne (h1.trans h2.symm)).elim
        have hzv : v.val.2.2 * dirGen b' k' = w1.val.2.2 := by
          rcases h12 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
        have hdv_le : distLine v.val.2.2 ≤ K + 1 := hP0 v (by simp [mkLTri])
        have hdv_lt : distLine v.val.2.2 < distLine (v.val.2.2 * dirGen b' k') := by
          rw [hzv, hrec.2.1]
          have hne_dl : distLine v.val.2.2 ≠ K + 1 := by
            intro heq
            rcases mul_dirGen_cases v.val.2.2 b' k' with ⟨hp, _, _⟩ | ⟨_, _, _, hdl⟩
            · have := distLine_parentZ (by omega : 0 < distLine v.val.2.2)
              rw [← hp, hzv, hrec.2.1] at this; omega
            · rw [hzv, hrec.2.1] at hdl; split_ifs at hdl; omega
          omega
        have ⟨hpv, hllv, _⟩ := eq_parentZ_of_distLine_gt hdv_lt
        rw [hzv] at hpv hllv
        have hv_eq : v = w0 := by
          rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · rw [hrec.2.2.1, h2]; rfl
            · rw [hrec.2.2.2.1, h1]; rfl
            · rw [hrec.2.2.2.2.1, ← hpv]
          · exfalso
            have hht : ht (w1.val.1⁻¹ * w2.val.1) = if b' then -1 else 1 := by
              rw [h1, h2]
              change ht (v.val.1⁻¹ * (v.val.1 * dirGen (!b') i')) = _
              rw [inv_mul_cancel_left, ht_dirGen]; cases b' <;> simp
            have hb' : b' = (lastLetter w1.val.2.2).2 := by simp [hllv]
            rw [hb', hrec.2.2.2.2.2] at hht
            cases hb : (lastLetter w1.val.2.2).2 <;> simp [hb] at hht
        intro u hu
        simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hu with rfl | rfl | rfl
        · left; exact hv_eq
        · right; left; exact h1.symm
        · right; right; exact h2.symm
        · left; exact hv_eq
        · right; right; exact h2.symm
        · right; left; exact h1.symm
    refine deformsInto_of_triCollapse (fun hsub hP u hu => hP u (hsub hu)) T1 ?_ hT1_free ?_ ?_
    · rintro w0 w1 w2 ⟨hd0, b, k, i, j, hd1, rfl, rfl⟩
      have hd := mkLTri_distinct w0 b k i j
      refine ⟨hd.1, hd.2.1, hd.2.2, Or.inr (Or.inr ⟨w0, b, k, i, j, rfl, by omega⟩), ?_⟩
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · omega
      · change distLine (w0.val.2.2 * dirGen b k) ≤ K + 1; omega
      · change distLine (w0.val.2.2 * dirGen b k) ≤ K + 1; omega
    · intro s w0 w1 w2 w0' w1' w2' hs hP0 hT1 hw1 hw2 hT1' hw1' hw2'
      have hsub := hT1_free hs hP0 hT1 hw1 hw2
      have hrec := hT1_recover hT1
      have hrec' := hT1_recover hT1'
      have hne' : w1' ≠ w2' := by
        rcases hT1' with ⟨_, b0, k0, i0, j0, _, rfl, rfl⟩; exact (mkLTri_distinct _ _ _ _ _).2.2
      have h1' := hsub hw1'; have h2' := hsub hw2'
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
      have hpair : w1 = w1' ∧ w2 = w2' := by
        rcases h1' with h1 | h1 | h1 <;> rcases h2' with h2 | h2 | h2
        · exact (hne' (h1.trans h2.symm)).elim
        · exfalso; have := hrec'.2.1; rw [h1, hT1.1] at this; omega
        · exfalso; have := hrec'.2.1; rw [h1, hT1.1] at this; omega
        · exfalso; have := hrec'.2.1; rw [hrec'.1, h2, hT1.1] at this; omega
        · exact (hne' (h1.trans h2.symm)).elim
        · exact ⟨h1.symm, h2.symm⟩
        · exfalso; have := hrec'.2.1; rw [hrec'.1, h2, hT1.1] at this; omega
        · exfalso
          have hht1 := hrec.2.2.2.2.2
          have hht2 := hrec'.2.2.2.2.2
          rw [h1, h2, ← hrec.1] at hht2
          have hneg : ht (w2.val.1⁻¹ * w1.val.1) = -ht (w1.val.1⁻¹ * w2.val.1) := by
            rw [show w2.val.1⁻¹ * w1.val.1 = (w1.val.1⁻¹ * w2.val.1)⁻¹ by simp, ht_inv]
          rw [hneg, hht1] at hht2
          cases hb : (lastLetter w1.val.2.2).2 <;> simp [hb] at hht2
        · exact (hne' (h1.trans h2.symm)).elim
      rcases hpair with ⟨rfl, rfl⟩
      refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
      apply Subtype.ext
      exact Prod.ext (hrec.2.2.1.trans hrec'.2.2.1.symm)
        (Prod.ext (hrec.2.2.2.1.trans hrec'.2.2.2.1.symm)
          (hrec.2.2.2.2.1.trans hrec'.2.2.2.2.1.symm))
    · -- `hT_done`: if no `T1` free face lies in `s`, then `P1 s`!
      intro s hs hP0 hno
      refine ⟨hP0, fun u hu w hw hdu hdw => ?_⟩
      by_contra hne
      have hedge := isL1Edge_of_mem_simplex hs hu hw hne
      -- Show `u.z = w.z`!
      rcases Finset.mem_image.mp hedge with ⟨⟨dir, i, j⟩, _, hEq⟩
      have hmul : w = u * slGen dir i j := by rw [hEq, mul_inv_cancel_left]
      have hz_eq : u.val.2.2 = w.val.2.2 := by
        rcases u with ⟨⟨x, y, z⟩, _⟩
        change distLine z = K + 1 at hdu
        fin_cases dir
        · simp [hmul, slGen, mkSG]
        · simp [hmul, slGen, mkSG]
        · exfalso
          have hz : w.val.2.2 = z * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rcases mul_dirGen_cases z false j with ⟨hp, _, _⟩ | ⟨_, _, _, hdl⟩
          · have := distLine_parentZ (by omega : 0 < distLine z)
            rw [← hp, ← hz, hdw] at this; omega
          · rw [← hz, hdw] at hdl; split_ifs at hdl; omega
        · exfalso
          have hz : w.val.2.2 = z * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rcases mul_dirGen_cases z true i with ⟨hp, _, _⟩ | ⟨_, _, _, hdl⟩
          · have := distLine_parentZ (by omega : 0 < distLine z)
            rw [← hp, ← hz, hdw] at this; omega
          · rw [← hz, hdw] at hdl; split_ifs at hdl; omega
        · exfalso
          have hz : w.val.2.2 = z * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rcases mul_dirGen_cases z false j with ⟨hp, _, _⟩ | ⟨_, _, _, hdl⟩
          · have := distLine_parentZ (by omega : 0 < distLine z)
            rw [← hp, ← hz, hdw] at this; omega
          · rw [← hz, hdw] at hdl; split_ifs at hdl; omega
        · exfalso
          have hz : w.val.2.2 = z * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rcases mul_dirGen_cases z true i with ⟨hp, _, _⟩ | ⟨_, _, _, hdl⟩
          · have := distLine_parentZ (by omega : 0 < distLine z)
            rw [← hp, ← hz, hdw] at this; omega
          · rw [← hz, hdw] at hdl; split_ifs at hdl; omega
      -- Now `dir` is `0` or `1`; construct `w0` at `parentZ u.z` and contradict `hno`!
      let k0 := (lastLetter u.val.2.2).1
      let b0 := (lastLetter u.val.2.2).2
      have huz_ne : u.val.2.2 ≠ 1 := fun h1 => by
        rw [h1] at hdu; simp [distLine, stripGa] at hdu
      have hpar : parentZ u.val.2.2 * dirGen b0 k0 = u.val.2.2 := parentZ_mul_lastLetter huz_ne
      have hdpar : distLine (parentZ u.val.2.2) = K := by
        rw [distLine_parentZ (by omega)]; omega
      fin_cases dir
      · -- `w = u * (of i, (of j)⁻¹, 1)`
        cases hb0 : b0
        · -- `b0 = false`: `w1 = w`, `w2 = u`, `w0 = (u.1, w.2.1, parentZ u.z)`
          let w0 : SG := mkSG (u.val.1, w.val.2.1, parentZ u.val.2.2) (by
            have h1 := ht3_sg u
            have h2 : w.val.2.1 = u.val.2.1 * (FreeGroup.of j)⁻¹ := by simp [hmul, slGen, mkSG]
            have h3 : ht (parentZ u.val.2.2) + (-1) = ht u.val.2.2 := by
              have := congr_arg ht hpar; rw [hb0, ht_mul, ht_dirGen] at this; simpa using this
            simp only [ht3, h2, ht_mul, ht_inv, ht_of] at h1 ⊢; omega)
          apply hno w0 w u ⟨hdpar, false, k0, i, j,
            by show distLine (parentZ u.val.2.2 * dirGen false k0) = K + 1; rw [← hb0, hpar, hdu],
            ?_, ?_⟩ ⟨hw, hu⟩
          · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · simp [w0, triV1, hmul, slGen, mkSG, dirGen]
            · rfl
            · simp [w0, triV1, hmul, slGen, mkSG]; rw [← hb0, hpar]
          · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · rfl
            · simp [w0, triV2, hmul, slGen, mkSG, dirGen, mul_assoc]
            · change u.val.2.2 = parentZ u.val.2.2 * dirGen false k0; rw [← hb0, hpar]
        · -- `b0 = true`: `w1 = u`, `w2 = w`, `w0 = (w.1, u.2.1, parentZ u.z)`
          let w0 : SG := mkSG (w.val.1, u.val.2.1, parentZ u.val.2.2) (by
            have h1 := ht3_sg u
            have h2 : w.val.1 = u.val.1 * FreeGroup.of i := by simp [hmul, slGen, mkSG]
            have h3 : ht (parentZ u.val.2.2) + 1 = ht u.val.2.2 := by
              have := congr_arg ht hpar; rw [hb0, ht_mul, ht_dirGen] at this; simpa using this
            simp only [ht3, h2, ht_mul, ht_of] at h1 ⊢; omega)
          apply hno w0 u w ⟨hdpar, true, k0, i, j,
            by show distLine (parentZ u.val.2.2 * dirGen true k0) = K + 1; rw [← hb0, hpar, hdu],
            ?_, ?_⟩ ⟨hu, hw⟩
          · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · simp [w0, triV1, hmul, slGen, mkSG, dirGen, mul_assoc]
            · rfl
            · change u.val.2.2 = parentZ u.val.2.2 * dirGen true k0; rw [← hb0, hpar]
          · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · rfl
            · simp [w0, triV2, hmul, slGen, mkSG, dirGen]
            · simp [w0, triV2, hmul, slGen, mkSG]; rw [← hb0, hpar]
      · -- `w = u * ((of j)⁻¹, of i, 1)`
        cases hb0 : b0
        · -- `b0 = false`: `w1 = u`, `w2 = w`, `w0 = (w.1, u.2.1, parentZ u.z)`
          let w0 : SG := mkSG (w.val.1, u.val.2.1, parentZ u.val.2.2) (by
            have h1 := ht3_sg u
            have h2 : w.val.1 = u.val.1 * (FreeGroup.of j)⁻¹ := by simp [hmul, slGen, mkSG]
            have h3 : ht (parentZ u.val.2.2) + (-1) = ht u.val.2.2 := by
              have := congr_arg ht hpar; rw [hb0, ht_mul, ht_dirGen] at this; simpa using this
            simp only [ht3, h2, ht_mul, ht_inv, ht_of] at h1 ⊢; omega)
          apply hno w0 u w ⟨hdpar, false, k0, j, i,
            by show distLine (parentZ u.val.2.2 * dirGen false k0) = K + 1; rw [← hb0, hpar, hdu],
            ?_, ?_⟩ ⟨hu, hw⟩
          · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · simp [w0, triV1, hmul, slGen, mkSG, dirGen, mul_assoc]
            · rfl
            · change u.val.2.2 = parentZ u.val.2.2 * dirGen false k0; rw [← hb0, hpar]
          · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · rfl
            · simp [w0, triV2, hmul, slGen, mkSG, dirGen]
            · simp [w0, triV2, hmul, slGen, mkSG]; rw [← hb0, hpar]
        · -- `b0 = true`: `w1 = w`, `w2 = u`, `w0 = (u.1, w.2.1, parentZ u.z)`
          let w0 : SG := mkSG (u.val.1, w.val.2.1, parentZ u.val.2.2) (by
            have h1 := ht3_sg u
            have h2 : w.val.2.1 = u.val.2.1 * FreeGroup.of i := by simp [hmul, slGen, mkSG]
            have h3 : ht (parentZ u.val.2.2) + 1 = ht u.val.2.2 := by
              have := congr_arg ht hpar; rw [hb0, ht_mul, ht_dirGen] at this; simpa using this
            simp only [ht3, h2, ht_mul, ht_of] at h1 ⊢; omega)
          apply hno w0 w u ⟨hdpar, true, k0, j, i,
            by show distLine (parentZ u.val.2.2 * dirGen true k0) = K + 1; rw [← hb0, hpar, hdu],
            ?_, ?_⟩ ⟨hw, hu⟩
          · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · simp [w0, triV1, hmul, slGen, mkSG, dirGen]
            · rfl
            · simp [w0, triV1, hmul, slGen, mkSG]; rw [← hb0, hpar]
          · apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_)
            · rfl
            · simp [w0, triV2, hmul, slGen, mkSG, dirGen, mul_assoc]
            · change u.val.2.2 = parentZ u.val.2.2 * dirGen true k0; rw [← hb0, hpar]
      · exfalso; exact dirGen_ne_one false j (by
          have : w.val.2.2 = u.val.2.2 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rw [← hz_eq] at this; simpa using this.symm)
      · exfalso; exact dirGen_ne_one true i (by
          have : w.val.2.2 = u.val.2.2 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rw [← hz_eq] at this; simpa using this.symm)
      · exfalso; exact dirGen_ne_one false j (by
          have : w.val.2.2 = u.val.2.2 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rw [← hz_eq] at this; simpa using this.symm)
      · exfalso; exact dirGen_ne_one true i (by
          have : w.val.2.2 = u.val.2.2 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rw [← hz_eq] at this; simpa using this.symm)
  -- Substep 2: `P1 → P2`
  have step2 : DeformsInto {p : Y0 | P1 p.val.support} {p : Y0 | P2 p.val.support} := by
    let T2 (w0 w1 w2 : SG) : Prop :=
      distLine w1.val.2.2 = K + 1 ∧
      let k := (lastLetter w1.val.2.2).1; let b := !(lastLetter w1.val.2.2).2
      (w2 = triV1 w1 b k 1 ∧ w0 = triV2 w1 b k 0) ∨
      (w2 = triV2 w1 b k 1 ∧ w0 = triV1 w1 b k 0)
    have hP1_down : ∀ {s t}, s ⊆ t → P1 t → P1 s := fun hsub ⟨h0, h1⟩ =>
      ⟨fun u hu => h0 u (hsub hu), fun u hu w hw => h1 u (hsub hu) w (hsub hw)⟩
    have hT2_dl : ∀ {u : SG} (hdu : distLine u.val.2.2 = K + 1) (i : Fin 2),
        distLine (triV1 u (!(lastLetter u.val.2.2).2) (lastLetter u.val.2.2).1 i).val.2.2 = K ∧
        distLine (triV2 u (!(lastLetter u.val.2.2).2) (lastLetter u.val.2.2).1 i).val.2.2 = K := by
      intro u hdu i
      have huz : u.val.2.2 ≠ 1 := fun h1 => by rw [h1] at hdu; simp [distLine, stripGa] at hdu
      have hpar : u.val.2.2 * dirGen (!(lastLetter u.val.2.2).2) (lastLetter u.val.2.2).1 =
          parentZ u.val.2.2 := by
        have hp := parentZ_mul_lastLetter huz
        calc u.val.2.2 * dirGen (!(lastLetter u.val.2.2).2) (lastLetter u.val.2.2).1
            = parentZ u.val.2.2 * (dirGen (lastLetter u.val.2.2).2 (lastLetter u.val.2.2).1 *
                dirGen (!(lastLetter u.val.2.2).2) (lastLetter u.val.2.2).1) := by
              rw [← mul_assoc, hp]
          _ = parentZ u.val.2.2 := by rw [dirGen_mul_not, mul_one]
      have hd : distLine (parentZ u.val.2.2) = K := by rw [distLine_parentZ (by omega)]; omega
      exact ⟨by change distLine (u.val.2.2 * _) = K; rw [hpar, hd],
             by change distLine (u.val.2.2 * _) = K; rw [hpar, hd]⟩
    have hT2_free : ∀ {s w0 w1 w2}, IsY0Simplex s → P1 s → T2 w0 w1 w2 →
        w1 ∈ s → w2 ∈ s → s ⊆ {w0, w1, w2} := by
      intro s w0 w1 w2 hs hP1 ⟨hd1, hcase⟩ hw1 hw2
      set k := (lastLetter w1.val.2.2).1; set b := !(lastLetter w1.val.2.2).2
      rcases hs with h1 | ⟨a, c, _, rfl⟩ | ⟨v, b', k', i', j', rfl, hkeep⟩
      · intro u hu; have := Finset.card_le_one.mp h1 u hu w1 hw1; subst this; simp
      · have hne : w1 ≠ w2 := by
          rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (mkLTri_distinct w1 b k 1 0).1
          · exact (mkLTri_distinct w1 b k 0 1).2.1
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2 hu ⊢
        rcases hw1 with h1a | h1b <;> rcases hw2 with h2a | h2b
        · exact (hne (h1a.trans h2a.symm)).elim
        · rcases hu with rfl | rfl
          · exact Or.inr (Or.inl h1a.symm)
          · exact Or.inr (Or.inr h2b.symm)
        · rcases hu with rfl | rfl
          · exact Or.inr (Or.inr h2a.symm)
          · exact Or.inr (Or.inl h1b.symm)
        · exact (hne (h1b.trans h2b.symm)).elim
      · obtain ⟨rfl, rfl, rfl⟩ := hTri_in_P1 hP1 hw1 hd1
        have hlt_dl : distLine (v.val.2.2 * dirGen b k) < distLine v.val.2.2 := by
          have ⟨hdV1, _⟩ := hT2_dl hd1 0
          change distLine (v.val.2.2 * dirGen b k) = K at hdV1; omega
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hw2
          have hi' : i' = 1 := by
            rcases hw2 with h | h | h
            · exact ((mkLTri_distinct v b k 1 0).1 h.symm).elim
            · have hx := congr_arg (fun g : SG => g.val.1) h
              exact (dirGen_inj (mul_left_cancel hx)).2.symm
            · exfalso
              have hx := congr_arg (fun g : SG => g.val.1) h
              exact dirGen_ne_one (!b) 1 (by simpa [triV1, triV2, mkSG, b] using hx)
          have hj' : j' = 0 := by
            fin_cases j'
            · rfl
            · exact (hkeep ⟨hlt_dl, hi', rfl⟩).elim
          subst hi'; subst hj'
          intro u hu; simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
        · simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hw2
          have hj' : j' = 1 := by
            rcases hw2 with h | h | h
            · exact ((mkLTri_distinct v b k 0 1).2.1 h.symm).elim
            · exfalso
              have hy := congr_arg (fun g : SG => g.val.2.1) h
              exact dirGen_ne_one (!b) 1 (by simpa [triV1, triV2, mkSG, b] using hy)
            · have hy := congr_arg (fun g : SG => g.val.2.1) h
              exact (dirGen_inj (mul_left_cancel hy)).2.symm
          have hi' : i' = 0 := by
            fin_cases i'
            · rfl
            · exact (hkeep ⟨hlt_dl, rfl, hj'⟩).elim
          subst hi'; subst hj'
          intro u hu; simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
    refine deformsInto_of_triCollapse hP1_down T2 ?_ hT2_free ?_ ?_
    · rintro w0 w1 w2 ⟨hd1, hcase⟩
      set k := (lastLetter w1.val.2.2).1; set b := !(lastLetter w1.val.2.2).2
      have hdl0 : distLine (triV1 w1 b k 0).val.2.2 = K ∧ distLine (triV2 w1 b k 0).val.2.2 = K :=
        hT2_dl hd1 0
      have hdl1 : distLine (triV1 w1 b k 1).val.2.2 = K ∧ distLine (triV2 w1 b k 1).val.2.2 = K :=
        hT2_dl hd1 1
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hd := mkLTri_distinct w1 b k 1 0
        have hSet : ({triV2 w1 b k 0, w1, triV1 w1 b k 1} : Finset SG) = mkLTri w1 b k 1 0 := by
          ext x; simp [mkLTri]; tauto
        refine ⟨hd.2.1.symm, hd.2.2.symm, hd.1, ?_, ?_⟩
        · rw [hSet]; exact Or.inr (Or.inr ⟨w1, b, k, 1, 0, rfl, by simp⟩)
        · refine ⟨fun u hu => ?_, fun u hu w hw hdu hdw => ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact le_of_lt (by rw [hdl0.2]; omega)
            · omega
            · exact le_of_lt (by rw [hdl1.1]; omega)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
            rcases hu with rfl | rfl | rfl
            · rw [hdl0.2] at hdu; omega
            · rcases hw with rfl | rfl | rfl
              · rw [hdl0.2] at hdw; omega
              · rfl
              · rw [hdl1.1] at hdw; omega
            · rw [hdl1.1] at hdu; omega
      · have hd := mkLTri_distinct w1 b k 0 1
        have hSet : ({triV1 w1 b k 0, w1, triV2 w1 b k 1} : Finset SG) = mkLTri w1 b k 0 1 := by
          ext x; simp [mkLTri]; tauto
        refine ⟨hd.1.symm, hd.2.2, hd.2.1, ?_, ?_⟩
        · rw [hSet]; exact Or.inr (Or.inr ⟨w1, b, k, 0, 1, rfl, by simp⟩)
        · refine ⟨fun u hu => ?_, fun u hu w hw hdu hdw => ?_⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact le_of_lt (by rw [hdl0.1]; omega)
            · omega
            · exact le_of_lt (by rw [hdl1.2]; omega)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
            rcases hu with rfl | rfl | rfl
            · rw [hdl0.1] at hdu; omega
            · rcases hw with rfl | rfl | rfl
              · rw [hdl0.1] at hdw; omega
              · rfl
              · rw [hdl1.2] at hdw; omega
            · rw [hdl1.2] at hdu; omega
    · intro s w0 w1 w2 w0' w1' w2' hs hP1 hT hw1 hw2 hT' hw1' hw2'
      have hsub := hT2_free hs hP1 hT hw1 hw2
      rcases hT with ⟨hd1, hc⟩; rcases hT' with ⟨hd1', hc'⟩
      have hw1_eq : w1 = w1' := hP1.2 w1 hw1 w1' hw1' hd1 hd1'
      subst hw1_eq
      set k := (lastLetter w1.val.2.2).1; set b := !(lastLetter w1.val.2.2).2
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · exfalso
        have hmem := hsub hw2'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · have hy := congr_arg (fun g : SG => g.val.2.1) h
          have := (dirGen_inj (mul_left_cancel hy)).2; simp at this
        · exact (mkLTri_distinct w1 b k 0 1).2.1 h.symm
        · have hy := congr_arg (fun g : SG => g.val.2.1) h
          exact dirGen_ne_one (!b) 1 (by simpa [triV1, triV2, mkSG, b] using hy)
      · exfalso
        have hmem := hsub hw2'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h
        · have hx := congr_arg (fun g : SG => g.val.1) h
          have := (dirGen_inj (mul_left_cancel hx)).2; simp at this
        · exact (mkLTri_distinct w1 b k 1 0).1 h.symm
        · have hx := congr_arg (fun g : SG => g.val.1) h
          exact dirGen_ne_one (!b) 1 (by simpa [triV1, triV2, mkSG, b] using hx)
      · exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · intro s hs hP1 hno
      refine ⟨hP1, fun u hu hdu => ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
      · exact hno _ u _ ⟨hdu, Or.inl ⟨rfl, rfl⟩⟩ ⟨hu, h1⟩
      · exact hno _ u _ ⟨hdu, Or.inr ⟨rfl, rfl⟩⟩ ⟨hu, h2⟩
  -- Substep 3: `P2 → P3`
  have step3 : DeformsInto {p : Y0 | P2 p.val.support} {p : Y0 | P3 p.val.support} := by
    let T3 (w0 w1 w2 : SG) : Prop :=
      distLine w1.val.2.2 = K + 1 ∧
      let k := (lastLetter w1.val.2.2).1; let b := !(lastLetter w1.val.2.2).2
      w2 = triV2 w1 b k 0 ∧ w0 = triV1 w1 b k 0
    have hP2_down : ∀ {s t}, s ⊆ t → P2 t → P2 s := fun hsub ⟨⟨h0, h1⟩, h2⟩ =>
      ⟨⟨fun u hu => h0 u (hsub hu), fun u hu w hw => h1 u (hsub hu) w (hsub hw)⟩,
       fun u hu hdu => ⟨fun hm => (h2 u (hsub hu) hdu).1 (hsub hm),
                        fun hm => (h2 u (hsub hu) hdu).2 (hsub hm)⟩⟩
    have hT3_dl : ∀ {u : SG} (hdu : distLine u.val.2.2 = K + 1),
        distLine (triV1 u (!(lastLetter u.val.2.2).2) (lastLetter u.val.2.2).1 0).val.2.2 = K ∧
        distLine (triV2 u (!(lastLetter u.val.2.2).2) (lastLetter u.val.2.2).1 0).val.2.2 = K := by
      intro u hdu
      have huz : u.val.2.2 ≠ 1 := fun h1 => by rw [h1] at hdu; simp [distLine, stripGa] at hdu
      have hpar : u.val.2.2 * dirGen (!(lastLetter u.val.2.2).2) (lastLetter u.val.2.2).1 =
          parentZ u.val.2.2 := by
        have hp := parentZ_mul_lastLetter huz
        calc u.val.2.2 * _ = parentZ u.val.2.2 * (dirGen _ _ * dirGen _ _) := by
              rw [← mul_assoc, hp]
          _ = parentZ u.val.2.2 := by rw [dirGen_mul_not, mul_one]
      have hd : distLine (parentZ u.val.2.2) = K := by rw [distLine_parentZ (by omega)]; omega
      exact ⟨by change distLine (u.val.2.2 * _) = K; rw [hpar, hd],
             by change distLine (u.val.2.2 * _) = K; rw [hpar, hd]⟩
    refine deformsInto_of_triCollapse hP2_down T3 ?_ ?_ ?_ ?_
    · rintro w0 w1 w2 ⟨hd1, hw2, hw0⟩
      subst hw2; subst hw0
      set k := (lastLetter w1.val.2.2).1; set b := !(lastLetter w1.val.2.2).2
      have hdl0 : distLine (triV1 w1 b k 0).val.2.2 = K ∧ distLine (triV2 w1 b k 0).val.2.2 = K :=
        hT3_dl hd1
      have hd := mkLTri_distinct w1 b k 0 0
      have hSet : ({triV1 w1 b k 0, w1, triV2 w1 b k 0} : Finset SG) = mkLTri w1 b k 0 0 := by
        ext x; simp [mkLTri]; tauto
      refine ⟨hd.1.symm, hd.2.2, hd.2.1, ?_, ?_⟩
      · rw [hSet]; exact Or.inr (Or.inr ⟨w1, b, k, 0, 0, rfl, by simp⟩)
      · refine ⟨⟨fun u hu => ?_, fun u hu w hw hdu hdw => ?_⟩, fun u hu hdu => ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact le_of_lt (by rw [hdl0.1]; omega)
          · omega
          · exact le_of_lt (by rw [hdl0.2]; omega)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
          rcases hu with rfl | rfl | rfl
          · rw [hdl0.1] at hdu; omega
          · rcases hw with rfl | rfl | rfl
            · rw [hdl0.1] at hdw; omega
            · rfl
            · rw [hdl0.2] at hdw; omega
          · rw [hdl0.2] at hdu; omega
        · have hu1 : u = w1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · rw [hdl0.1] at hdu; omega
            · rfl
            · rw [hdl0.2] at hdu; omega
          subst hu1
          refine ⟨?_, ?_⟩ <;>
            (simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; refine ⟨?_, ?_, ?_⟩)
          · intro h; have hx := congr_arg (fun g : SG => g.val.1) h
            have := (dirGen_inj (mul_left_cancel hx)).2; simp at this
          · exact (mkLTri_distinct u b k 1 0).1.symm
          · intro h; have hx := congr_arg (fun g : SG => g.val.1) h
            exact dirGen_ne_one (!b) 1 (by simpa [triV1, triV2, mkSG, b] using hx)
          · intro h; have hy := congr_arg (fun g : SG => g.val.2.1) h
            exact dirGen_ne_one (!b) 1 (by simpa [triV1, triV2, mkSG, b] using hy)
          · exact (mkLTri_distinct u b k 0 1).2.1.symm
          · intro h; have hy := congr_arg (fun g : SG => g.val.2.1) h
            have := (dirGen_inj (mul_left_cancel hy)).2; simp at this
    · intro s w0 w1 w2 hs hP2 ⟨hd1, hw2, hw0⟩ hw1 hw2'
      subst hw2; subst hw0
      set k := (lastLetter w1.val.2.2).1; set b := !(lastLetter w1.val.2.2).2
      rcases hs with h1 | ⟨a, c, _, rfl⟩ | ⟨v, b', k', i', j', rfl, _⟩
      · intro u hu; have := Finset.card_le_one.mp h1 u hu w1 hw1; subst this; simp
      · have hne := (mkLTri_distinct w1 b k 0 0).2.1
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2' hu ⊢
        rcases hw1 with h1a | h1b <;> rcases hw2' with h2a | h2b
        · exact (hne (h1a.trans h2a.symm)).elim
        · rcases hu with rfl | rfl
          · exact Or.inr (Or.inl h1a.symm)
          · exact Or.inr (Or.inr h2b.symm)
        · rcases hu with rfl | rfl
          · exact Or.inr (Or.inr h2a.symm)
          · exact Or.inr (Or.inl h1b.symm)
        · exact (hne (h1b.trans h2b.symm)).elim
      · obtain ⟨rfl, rfl, rfl⟩ := hTri_in_P1 hP2.1 hw1 hd1
        have hi' : i' = 0 := by
          fin_cases i'
          · rfl
          · exfalso; exact (hP2.2 v (by simp [mkLTri]) hd1).1 (by simp [mkLTri])
        have hj' : j' = 0 := by
          fin_cases j'
          · rfl
          · exfalso; exact (hP2.2 v (by simp [mkLTri]) hd1).2 (by simp [mkLTri])
        subst hi'; subst hj'
        intro u hu; simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
    · intro s w0 w1 w2 w0' w1' w2' _ hP2 ⟨hd1, hw2, hw0⟩ hw1 _ ⟨hd1', hw2', hw0'⟩ hw1' _
      subst hw2; subst hw0; subst hw2'; subst hw0'
      have := hP2.1.2 w1 hw1 w1' hw1' hd1 hd1'; subst this
      exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
    · intro s _ hP2 hno
      exact ⟨hP2, fun u hu hdu hm => hno _ u _ ⟨hdu, rfl, rfl⟩ ⟨hu, hm⟩⟩
  -- Substep 4: `P3 → PDepth K` (slide every `u` with `distLine u.z = K + 1` onto `triV1 u b k 0`)
  have step4 : DeformsInto {p : Y0 | P3 p.val.support} {p : Y0 | PDepth K p.val.support} := by
    let anchor (u : SG) : SG :=
      triV1 u (!(lastLetter u.val.2.2).2) (lastLetter u.val.2.2).1 0
    have hanc_dl : ∀ {u : SG}, distLine u.val.2.2 = K + 1 → distLine (anchor u).val.2.2 = K := by
      intro u hdu
      have huz : u.val.2.2 ≠ 1 := fun h1 => by rw [h1] at hdu; simp [distLine, stripGa] at hdu
      have hpar : u.val.2.2 * dirGen (!(lastLetter u.val.2.2).2) (lastLetter u.val.2.2).1 =
          parentZ u.val.2.2 := by
        have hp := parentZ_mul_lastLetter huz
        calc u.val.2.2 * _ = parentZ u.val.2.2 * (dirGen _ _ * dirGen _ _) := by
              rw [← mul_assoc, hp]
          _ = parentZ u.val.2.2 := by rw [dirGen_mul_not, mul_one]
      have hd : distLine (parentZ u.val.2.2) = K := by rw [distLine_parentZ (by omega)]; omega
      change distLine (u.val.2.2 * _) = K; rw [hpar, hd]
    refine deformsInto_of_edgeSlide (fun u => distLine u.val.2.2 = K + 1) anchor ?_ ?_ ?_
    · intro w1 hw1
      refine ⟨(mkLTri_distinct w1 _ _ 0 0).1.symm, isL1Edge_symm (isL1Edge_v_triV1 w1 _ _ 0), ?_⟩
      rw [hanc_dl hw1]; omega
    · intro s w1 hs hP3 hw1 hmem u hu
      by_cases heq : u = w1
      · subst heq; simp
      · have hedge := isL1Edge_of_mem_simplex hs hmem hu (Ne.symm heq)
        have hdu_lt : distLine u.val.2.2 < distLine w1.val.2.2 := by
          have hle : distLine u.val.2.2 ≤ K + 1 := hP3.1.1.1 u hu
          have hne : distLine u.val.2.2 ≠ K + 1 := fun h => heq (hP3.1.1.2 u hu w1 hmem h hw1)
          omega
        rcases isL1Edge_shallower_cases hedge hdu_lt with ⟨i, rfl⟩ | ⟨j, rfl⟩
        · fin_cases i
          · simp [anchor]
          · exfalso; exact (hP3.1.2 w1 hmem hw1).1 hu
        · fin_cases j
          · exfalso; exact hP3.2 w1 hmem hw1 hu
          · exfalso; exact (hP3.1.2 w1 hmem hw1).2 hu
    · intro s _ hno hsrc u hu
      rcases hsrc with ⟨t, hPt, hst⟩ | ⟨w1, hw1, hsub⟩
      · have hle := hPt.1.1.1 u (hst hu)
        have hne := hno u hu
        omega
      · rw [Finset.mem_singleton.mp (hsub hu), hanc_dl hw1]
  exact deformsInto_trans step1 (deformsInto_trans step2 (deformsInto_trans step3 step4))

/-- Strong deformation retraction `Y0Depth K → Y0Depth 0` by induction on `K`. -/
lemma deformsInto_depth_zero (K : ℕ) :
    DeformsInto {p : Y0 | PDepth K p.val.support} {p : Y0 | PDepth 0 p.val.support} := by
  induction K with
  | zero => exact deformsInto_refl _
  | succ K ih => exact deformsInto_trans (deformsInto_depth_succ K) ih

/-- Subcomplex `Y0XLen M`: `distLine u.z = 0` and `u.1.toWord.length ≤ M`. -/
def PXLen (M : ℕ) (s : Finset SG) : Prop :=
  (∀ u ∈ s, distLine u.val.2.2 = 0) ∧ (∀ u ∈ s, u.val.1.toWord.length ≤ M)

/-- Horizontal parent step inside `Y0(0)` reducing `u.1.toWord.length` by 1. -/
def xHorizStep (u : SG) : SG :=
  let i := (lastLetter u.val.1).1; let b := (lastLetter u.val.1).2
  mkSG (u.val.1 * dirGen (!b) i, u.val.2.1, u.val.2.2 * dirGen b 0) (by
    have h := ht3_sg u; cases b <;> simp [ht3, ht_mul, ht_dirGen] at h ⊢ <;> omega)

def xDiagStep (u : SG) (j : Fin 2) : SG :=
  let i := (lastLetter u.val.1).1; let b := (lastLetter u.val.1).2
  mkSG (u.val.1 * dirGen (!b) i, u.val.2.1 * dirGen b j, u.val.2.2) (by
    have h := ht3_sg u; cases b <;> simp [ht3, ht_mul, ht_dirGen] at h ⊢ <;> omega)

lemma mul_lastLetter_inv (x : F2) (hx : x ≠ 1) :
    x * dirGen (!(lastLetter x).2) (lastLetter x).1 = parentZ x := by
  have hp := parentZ_mul_lastLetter hx
  calc x * dirGen (!(lastLetter x).2) (lastLetter x).1
      = parentZ x * (dirGen (lastLetter x).2 (lastLetter x).1 *
          dirGen (!(lastLetter x).2) (lastLetter x).1) := by rw [← mul_assoc, hp]
    _ = parentZ x := by rw [dirGen_mul_not, mul_one]

lemma toWord_length_parentZ {x : F2} (_hx : 0 < x.toWord.length) :
    (parentZ x).toWord.length = x.toWord.length - 1 := by
  rw [toWord_parentZ, List.length_dropLast]

lemma toWord_length_mul_dirGen (x : F2) (b : Bool) (i : Fin 2) :
    (x * dirGen b i = parentZ x ∧ x ≠ 1 ∧ lastLetter x = (i, !b)) ∨
    ((x * dirGen b i).toWord.length = x.toWord.length + 1) := by
  rcases mul_dirGen_cases x b i with h | ⟨hp, hne, hll, _⟩
  · exact Or.inl h
  · right
    have hpar := toWord_parentZ (x * dirGen b i)
    rw [hp] at hpar
    have hne' : (x * dirGen b i).toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hne
    have hlen : (x * dirGen b i).toWord.dropLast.length = (x * dirGen b i).toWord.length - 1 :=
      List.length_dropLast
    rw [← hpar] at hlen
    have hpos : 0 < (x * dirGen b i).toWord.length := List.length_pos_of_ne_nil hne'
    omega

lemma distLine_mul_dirGen_zero {z : F2} (hz : distLine z = 0) (b : Bool) :
    distLine (z * dirGen b 0) = 0 := by
  rw [distLine_zero_eq_ga_ht hz]
  cases b
  · simpa [dirGen, ga, ← zpow_sub_one] using distLine_ga_zpow (ht z - 1)
  · simpa [dirGen, ga, ← zpow_add_one] using distLine_ga_zpow (ht z + 1)

lemma dirGen_k_eq_zero_of_distLine_zero {z : F2} {b : Bool} {k : Fin 2}
    (hz : distLine z = 0) (hz' : distLine (z * dirGen b k) = 0) : k = 0 := by
  rcases mul_dirGen_cases z b k with ⟨_, hne, hll⟩ | ⟨_, _, _, hdl⟩
  · have hnil := List.eq_nil_of_length_eq_zero hz
    have hall := (stripGa_eq_nil_iff z.toWord).mp hnil
    have hne' : z.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hne
    have hmem : lastLetter z ∈ z.toWord := by
      rw [lastLetter, getLastD_eq_getLast hne']; exact List.getLast_mem hne'
    have := hall _ hmem; rw [hll] at this; exact this
  · rw [hdl, hz] at hz'
    fin_cases k
    · rfl
    · simp at hz'

/-- Strong deformation retraction `Y0XLen (M + 1) → Y0XLen M` in 3 elementary collapses. -/
lemma deformsInto_xlen_succ (M : ℕ) :
    DeformsInto {p : Y0 | PXLen (M + 1) p.val.support} {p : Y0 | PXLen M p.val.support} := by
  let B0 := PXLen (M + 1)
  let B1 (s : Finset SG) : Prop :=
    B0 s ∧ ∀ u ∈ s, ∀ w ∈ s, u.val.1.toWord.length = M + 1 → w.val.1.toWord.length = M + 1 → u = w
  let B2 (s : Finset SG) : Prop :=
    B1 s ∧ ∀ u ∈ s, u.val.1.toWord.length = M + 1 → ∀ j : Fin 2, xDiagStep u j ∉ s
  -- Substep A: `B0 → B1` (collapse outer triangles `{v1, v, v2}` with vertical free face `{v, v2}`)
  have stepA : DeformsInto {p : Y0 | B0 p.val.support} {p : Y0 | B1 p.val.support} := by
    let TA (w0 w1 w2 : SG) : Prop :=
      distLine w1.val.2.2 = 0 ∧ w1.val.1.toWord.length = M + 1 ∧
      let i := (lastLetter w1.val.1).1; let b := (lastLetter w1.val.1).2
      w0 = triV1 w1 b 0 i ∧ ∃ j : Fin 2, w2 = triV2 w1 b 0 j
    have hTA_free : ∀ {s w0 w1 w2}, IsY0Simplex s → B0 s → TA w0 w1 w2 →
        w1 ∈ s → w2 ∈ s → s ⊆ {w0, w1, w2} := by
      intro s w0 w1 w2 hs hB0 ⟨hz1, hl1, hw0, j, hw2⟩ hw1 hw2'
      subst hw0; subst hw2
      set i := (lastLetter w1.val.1).1; set b := (lastLetter w1.val.1).2
      rcases hs with h1 | ⟨a, c, _, rfl⟩ | ⟨v, b', k', i', j', rfl, _⟩
      · intro u hu; have := Finset.card_le_one.mp h1 u hu w1 hw1; subst this; simp
      · have hne := (mkLTri_distinct w1 b 0 i j).2.1
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2' hu ⊢
        rcases hw1 with h1a | h1b <;> rcases hw2' with h2a | h2b
        · exact (hne (h1a.trans h2a.symm)).elim
        · rcases hu with rfl | rfl
          · exact Or.inr (Or.inl h1a.symm)
          · exact Or.inr (Or.inr h2b.symm)
        · rcases hu with rfl | rfl
          · exact Or.inr (Or.inr h2a.symm)
          · exact Or.inr (Or.inl h1b.symm)
        · exact (hne (h1b.trans h2b.symm)).elim
      · have hvx_ne : v.val.1 ≠ v.val.1 * dirGen (!b') i' := fun h =>
          dirGen_ne_one (!b') i' (by simpa using h.symm)
        have hne := (mkLTri_distinct w1 b 0 i j).2.1
        have hw12_x : w1.val.1 = (triV2 w1 b 0 j).val.1 := rfl
        simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2'
        have h12 : (w1 = v ∧ triV2 w1 b 0 j = triV2 v b' k' j') ∨
            (w1 = triV2 v b' k' j' ∧ triV2 w1 b 0 j = v) := by
          rcases hw1 with h1 | h1 | h1 <;> rcases hw2' with h2 | h2 | h2
          · exact (hne (h1.trans h2.symm)).elim
          · exfalso; apply hvx_ne
            exact (congrArg (fun g : SG => g.val.1) h1.symm).trans
              (hw12_x.trans (by rw [h2]; rfl))
          · exact Or.inl ⟨h1, h2⟩
          · exfalso; apply hvx_ne
            exact (congrArg (fun g : SG => g.val.1) h2.symm).trans
              (hw12_x.symm.trans (by rw [h1]; rfl))
          · exact (hne (h1.trans h2.symm)).elim
          · exfalso; apply hvx_ne
            exact (show v.val.1 = (triV2 v b' k' j').val.1 from rfl).trans
              ((congrArg (fun g : SG => g.val.1) h2.symm).trans
                (hw12_x.symm.trans (by rw [h1]; rfl)))
          · exact Or.inr ⟨h1, h2⟩
          · exfalso; apply hvx_ne
            exact (show v.val.1 = (triV2 v b' k' j').val.1 from rfl).trans
              ((congrArg (fun g : SG => g.val.1) h1.symm).trans
                (hw12_x.trans (by rw [h2]; rfl)))
          · exact (hne (h1.trans h2.symm)).elim
        have hk' : k' = 0 := dirGen_k_eq_zero_of_distLine_zero
          (hB0.1 v (by simp [mkLTri])) (hB0.1 (triV1 v b' k' i') (by simp [mkLTri]))
        subst hk'
        have hvx : v.val.1 = w1.val.1 := by rcases h12 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
        have hv1_len : (v.val.1 * dirGen (!b') i').toWord.length ≤ M + 1 :=
          hB0.2 (triV1 v b' 0 i') (by simp [mkLTri])
        have hcancel : v.val.1 * dirGen (!b') i' = parentZ v.val.1 ∧
            lastLetter v.val.1 = (i', !!b') := by
          rcases toWord_length_mul_dirGen v.val.1 (!b') i' with ⟨hp, _, hll⟩ | hgt
          · exact ⟨hp, hll⟩
          · rw [hvx] at hv1_len hgt; rw [hl1] at hgt; omega
        rw [hvx, Bool.not_not] at hcancel
        have hi' : i' = i := by simp [i, hcancel.2]
        have hb' : b' = b := by simp [b, hcancel.2]
        subst hi'; subst hb'
        rcases h12 with ⟨rfl, h2⟩ | ⟨h1, h2⟩
        · have hj' : j' = j := by
            have hy := congr_arg (fun g : SG => g.val.2.1) h2
            exact (dirGen_inj (mul_left_cancel hy)).2.symm
          subst hj'
          intro u hu; simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hu ⊢; tauto
        · exfalso
          have hy1 : w1.val.2.1 = v.val.2.1 * dirGen (!b) j' := by rw [h1]; rfl
          have hy2 : v.val.2.1 = w1.val.2.1 * dirGen (!b) j := by rw [← h2]; rfl
          have hht := congr_arg ht hy2
          rw [hy1, ht_mul, ht_mul, ht_dirGen, ht_dirGen] at hht
          cases b <;> (simp at hht; omega)
    refine deformsInto_of_triCollapse (fun hsub ⟨h1, h2⟩ => ⟨fun u hu => h1 u (hsub hu),
        fun u hu => h2 u (hsub hu)⟩) TA ?_ hTA_free ?_ ?_
    · rintro w0 w1 w2 ⟨hz1, hl1, hw0, j, hw2⟩
      subst hw0; subst hw2
      set i := (lastLetter w1.val.1).1; set b := (lastLetter w1.val.1).2
      have hd := mkLTri_distinct w1 b 0 i j
      have hSet : ({triV1 w1 b 0 i, w1, triV2 w1 b 0 j} : Finset SG) = mkLTri w1 b 0 i j := by
        ext x; simp [mkLTri]; tauto
      have hz' : distLine (w1.val.2.2 * dirGen b 0) = 0 := distLine_mul_dirGen_zero hz1 b
      have hx_ne : w1.val.1 ≠ 1 := fun h1 => by rw [h1, FreeGroup.toWord_one] at hl1; simp at hl1
      have hl_par : (triV1 w1 b 0 i).val.1.toWord.length = M := by
        change (w1.val.1 * dirGen (!b) i).toWord.length = M
        rw [mul_lastLetter_inv w1.val.1 hx_ne, toWord_length_parentZ (by omega), hl1]; omega
      refine ⟨hd.1.symm, hd.2.2, hd.2.1, ?_, ?_, ?_⟩
      · rw [hSet]; exact Or.inr (Or.inr ⟨w1, b, 0, i, j, rfl, by omega⟩)
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · omega
        · omega
        · change w1.val.1.toWord.length ≤ M + 1; omega
    · intro s w0 w1 w2 w0' w1' w2' hs hB0 hT hw1 hw2 hT' hw1' hw2'
      have hsub := hTA_free hs hB0 hT hw1 hw2
      rcases hT with ⟨hz1, hl1, hw0, j, hw2e⟩
      rcases hT' with ⟨hz1', hl1', hw0', j', hw2e'⟩
      subst hw0; subst hw2e; subst hw0'; subst hw2e'
      set i := (lastLetter w1.val.1).1; set b := (lastLetter w1.val.1).2
      have hx_ne : w1.val.1 ≠ 1 := fun h1 => by rw [h1, FreeGroup.toWord_one] at hl1; simp at hl1
      have hl_par : (triV1 w1 b 0 i).val.1.toWord.length = M := by
        change (w1.val.1 * dirGen (!b) i).toWord.length = M
        rw [mul_lastLetter_inv w1.val.1 hx_ne, toWord_length_parentZ (by omega), hl1]; omega
      have h1' := hsub hw1'; have h2' := hsub hw2'
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1' h2'
      rcases h1' with h | h | h
      · rw [h] at hl1'; omega
      · subst h
        rcases h2' with h | h | h
        · have : (triV2 w1' b 0 j').val.1.toWord.length = M + 1 := hl1
          rw [h] at this; omega
        · exact ((mkLTri_distinct w1' b 0 i j').2.1 h.symm).elim
        · exact ⟨rfl, Or.inl ⟨rfl, h.symm⟩⟩
      · -- `w1' = triV2 w1 b 0 j`, impossible since `triV2 w1' b 0 j'` would equal `w1`
        exfalso
        have hw1'x : w1'.val.1 = w1.val.1 := by rw [h]; rfl
        have h2'eq : triV2 w1' (lastLetter w1'.val.1).2 0 j' = w1 := by
          rcases h2' with h2 | h2 | h2
          · have : (triV2 w1' (lastLetter w1'.val.1).2 0 j').val.1.toWord.length = M + 1 := by
              change w1'.val.1.toWord.length = M + 1; exact hl1'
            rw [h2] at this; omega
          · exact h2
          · rw [← h] at h2; exact ((mkLTri_distinct w1' _ 0 0 j').2.1 h2.symm).elim
        have hy1 : w1'.val.2.1 = w1.val.2.1 * dirGen (!b) j := by rw [h]; rfl
        have hy2 : w1.val.2.1 = w1'.val.2.1 * dirGen (!b) j' := by
          rw [← h2'eq]; simp [triV2, mkSG, hw1'x, b]
        have hht := congr_arg ht hy2
        rw [hy1, ht_mul, ht_mul, ht_dirGen, ht_dirGen] at hht
        cases b <;> (simp at hht; omega)
    · -- `hT_done`: if no `TA` free face lies in `s`, then `B1 s`!
      intro s hs hB0 hno
      refine ⟨hB0, fun u hu w hw hlu hlw => ?_⟩
      by_contra hne
      have hedge := isL1Edge_of_mem_simplex hs hu hw hne
      rcases Finset.mem_image.mp hedge with ⟨⟨dir, i, j⟩, _, hEq⟩
      have hmul : w = u * slGen dir i j := by rw [hEq, mul_inv_cancel_left]
      have hx_eq : u.val.1 = w.val.1 := by
        fin_cases dir
        · exfalso
          have hx : w.val.1 = u.val.1 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rcases toWord_length_mul_dirGen u.val.1 true i with ⟨hp, _, _⟩ | hgt
          · rw [hx, hp, toWord_length_parentZ (by omega)] at hlw; omega
          · rw [← hx, hlu, hlw] at hgt; omega
        · exfalso
          have hx : w.val.1 = u.val.1 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rcases toWord_length_mul_dirGen u.val.1 false j with ⟨hp, _, _⟩ | hgt
          · rw [hx, hp, toWord_length_parentZ (by omega)] at hlw; omega
          · rw [← hx, hlu, hlw] at hgt; omega
        · exfalso
          have hx : w.val.1 = u.val.1 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rcases toWord_length_mul_dirGen u.val.1 true i with ⟨hp, _, _⟩ | hgt
          · rw [hx, hp, toWord_length_parentZ (by omega)] at hlw; omega
          · rw [← hx, hlu, hlw] at hgt; omega
        · exfalso
          have hx : w.val.1 = u.val.1 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rcases toWord_length_mul_dirGen u.val.1 false j with ⟨hp, _, _⟩ | hgt
          · rw [hx, hp, toWord_length_parentZ (by omega)] at hlw; omega
          · rw [← hx, hlu, hlw] at hgt; omega
        · simp [hmul, slGen, mkSG]
        · simp [hmul, slGen, mkSG]
      -- `dir` is `4` or `5`; `k = 0` since both `z` have `distLine = 0`!
      have hzu := hB0.1 u hu; have hzw := hB0.1 w hw
      fin_cases dir
      · exfalso; exact dirGen_ne_one true i (by
          have : w.val.1 = u.val.1 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rw [← hx_eq] at this; simpa using this.symm)
      · exfalso; exact dirGen_ne_one false j (by
          have : w.val.1 = u.val.1 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rw [← hx_eq] at this; simpa using this.symm)
      · exfalso; exact dirGen_ne_one true i (by
          have : w.val.1 = u.val.1 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rw [← hx_eq] at this; simpa using this.symm)
      · exfalso; exact dirGen_ne_one false j (by
          have : w.val.1 = u.val.1 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rw [← hx_eq] at this; simpa using this.symm)
      · -- `w = u * (1, of i, (of j)⁻¹)`: `j = 0`!
        have hj0 : j = 0 := dirGen_k_eq_zero_of_distLine_zero hzu (by
          have : w.val.2.2 = u.val.2.2 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rwa [← this])
        subst hj0
        cases hb : (lastLetter u.val.1).2
        · -- `b = false`: `w = triV2 u false 0 i`!
          apply hno _ u w ⟨hzu, hlu, rfl, i, ?_⟩ ⟨hu, hw⟩
          apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            simp [triV2, hmul, slGen, mkSG, dirGen, hb]
        · -- `b = true`: `u = triV2 w true 0 i`!
          apply hno _ w u ⟨hzw, hlw, rfl, i, ?_⟩ ⟨hw, hu⟩
          apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            simp [triV2, hmul, slGen, mkSG, dirGen, hb, mul_assoc]
      · -- `w = u * (1, (of j)⁻¹, of i)`: `i = 0`!
        have hi0 : i = 0 := dirGen_k_eq_zero_of_distLine_zero hzu (by
          have : w.val.2.2 = u.val.2.2 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rwa [← this])
        subst hi0
        cases hb : (lastLetter u.val.1).2
        · -- `b = false`: `u = triV2 w false 0 j`!
          apply hno _ w u ⟨hzw, hlw, rfl, j, ?_⟩ ⟨hw, hu⟩
          apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            simp [triV2, hmul, slGen, mkSG, dirGen, hb, mul_assoc]
        · -- `b = true`: `w = triV2 u true 0 j`!
          apply hno _ u w ⟨hzu, hlu, rfl, j, ?_⟩ ⟨hu, hw⟩
          apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            simp [triV2, hmul, slGen, mkSG, dirGen, hb]
  -- Substep B: `B1 → B2` (collapse Case-2 triangles `{xHorizStep u, u, xDiagStep u j}`)
  have stepB : DeformsInto {p : Y0 | B1 p.val.support} {p : Y0 | B2 p.val.support} := by
    let TB (w0 w1 w2 : SG) : Prop :=
      distLine w1.val.2.2 = 0 ∧ w1.val.1.toWord.length = M + 1 ∧
      w0 = xHorizStep w1 ∧ ∃ j : Fin 2, w2 = xDiagStep w1 j
    have hB1_down : ∀ {s t}, s ⊆ t → B1 t → B1 s := fun hsub ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨⟨fun u hu => h1 u (hsub hu), fun u hu => h2 u (hsub hu)⟩,
       fun u hu w hw => h3 u (hsub hu) w (hsub hw)⟩
    -- Notice `{xHorizStep u, u, xDiagStep u j} = mkLTri (xHorizStep u) (!b) 0 i j`!
    have hTB_eq_tri : ∀ (u : SG) (j : Fin 2),
        let i := (lastLetter u.val.1).1; let b := (lastLetter u.val.1).2
        triV1 (xHorizStep u) (!b) 0 i = u ∧ triV2 (xHorizStep u) (!b) 0 j = xDiagStep u j := by
      intro u j i b
      constructor <;> apply Subtype.ext <;>
        simp [triV1, triV2, xHorizStep, xDiagStep, mkSG, i, b, mul_assoc, dirGen_mul_not,
          dirGen_not_mul]
    have hTB_len : ∀ {u : SG}, u.val.1.toWord.length = M + 1 →
        (xHorizStep u).val.1.toWord.length = M ∧
        ∀ j, (xDiagStep u j).val.1.toWord.length = M := by
      intro u hlu
      have hx : u.val.1 ≠ 1 := fun h1 => by rw [h1, FreeGroup.toWord_one] at hlu; simp at hlu
      have hp : (u.val.1 * dirGen (!(lastLetter u.val.1).2)
          (lastLetter u.val.1).1).toWord.length = M := by
        rw [mul_lastLetter_inv u.val.1 hx, toWord_length_parentZ (by omega), hlu]; omega
      exact ⟨hp, fun _ => hp⟩
    have hTB_free : ∀ {s w0 w1 w2}, IsY0Simplex s → B1 s → TB w0 w1 w2 →
        w1 ∈ s → w2 ∈ s → s ⊆ {w0, w1, w2} := by
      intro s w0 w1 w2 hs hB1 ⟨hz1, hl1, hw0, j, hw2e⟩ hw1 hw2
      subst hw0; subst hw2e
      set i := (lastLetter w1.val.1).1; set b := (lastLetter w1.val.1).2
      have hlt := hTB_len hl1
      rcases hs with h1 | ⟨a, c, _, rfl⟩ | ⟨v, b', k', i', j', rfl, _⟩
      · intro u hu; have := Finset.card_le_one.mp h1 u hu w1 hw1; subst this; simp
      · have hne : w1 ≠ xDiagStep w1 j := fun h => by
          have := hlt.2 j; rw [← h] at this; omega
        intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2 hu ⊢
        rcases hw1 with h1a | h1b <;> rcases hw2 with h2a | h2b
        · exact (hne (h1a.trans h2a.symm)).elim
        · rcases hu with rfl | rfl
          · exact Or.inr (Or.inl h1a.symm)
          · exact Or.inr (Or.inr h2b.symm)
        · rcases hu with rfl | rfl
          · exact Or.inr (Or.inr h2a.symm)
          · exact Or.inr (Or.inl h1b.symm)
        · exact (hne (h1b.trans h2b.symm)).elim
      · -- In `mkLTri v b' k' i' j'`, `v` and `triV2` share `.1`, so `w1` is `triV1`
        have hk' : k' = 0 := dirGen_k_eq_zero_of_distLine_zero
          (hB1.1.1 v (by simp [mkLTri])) (hB1.1.1 (triV1 v b' k' i') (by simp [mkLTri]))
        subst hk'
        simp only [mkLTri, Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        have hw1_eq : w1 = triV1 v b' 0 i' := by
          rcases hw1 with h | h | h
          · exfalso; have h2len : (triV2 v b' 0 j').val.1.toWord.length = M + 1 := by
              change v.val.1.toWord.length = M + 1; rw [← h]; exact hl1
            exact (mkLTri_distinct v b' 0 i' j').2.1
              (hB1.2 v (by simp [mkLTri]) _ (by simp [mkLTri]) (h ▸ hl1) h2len)
          · exact h
          · exfalso; have hvlen : v.val.1.toWord.length = M + 1 := by
              change (triV2 v b' 0 j').val.1.toWord.length = M + 1; rw [← h]; exact hl1
            exact (mkLTri_distinct v b' 0 i' j').2.1
              (hB1.2 v (by simp [mkLTri]) _ (by simp [mkLTri]) hvlen (h ▸ hl1))
        -- From `w1 = triV1 v b' 0 i'`, `v.1 = w1.1 * dirGen b' i'` has length ≤ M!
        have hv_len : v.val.1.toWord.length ≤ M := by
          have hle := hB1.1.2 v (by simp [mkLTri])
          have hne : v.val.1.toWord.length ≠ M + 1 := fun heq =>
            (mkLTri_distinct v b' 0 i' j').1
              (hB1.2 v (by simp [mkLTri]) _ (by simp [mkLTri]) heq (hw1_eq ▸ hl1))
          omega
        have hv1 : v.val.1 = w1.val.1 * dirGen b' i' := by
          rw [hw1_eq]; change v.val.1 = v.val.1 * dirGen (!b') i' * dirGen b' i'
          rw [mul_assoc, dirGen_not_mul,
            mul_one]
        have hcancel : lastLetter w1.val.1 = (i', !b') := by
          rcases toWord_length_mul_dirGen w1.val.1 b' i' with ⟨_, _, hll⟩ | hgt
          · exact hll
          · rw [← hv1] at hgt; omega
        have hi' : i' = i := by simp [i, hcancel]
        have hb' : b' = !b := by
          have : b = !b' := by simp [b, hcancel]
          rw [this, Bool.not_not]
        subst hi'; subst hb'
        have hv_eq : v = xHorizStep w1 := by
          apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · exact hv1
          · rw [hw1_eq]; rfl
          · change v.val.2.2 = w1.val.2.2 * dirGen b 0
            rw [hw1_eq]; change v.val.2.2 = v.val.2.2 * dirGen (!b) 0 * dirGen b 0
            rw [mul_assoc, dirGen_not_mul, mul_one]
        have hj' : j' = j := by
          rcases hw2 with h | h | h
          · exfalso
            have hz := congr_arg (fun g : SG => g.val.2.2) h
            rw [hv_eq] at hz
            exact dirGen_ne_one b 0 (by simpa [xDiagStep, xHorizStep, mkSG, b] using hz.symm)
          · exfalso; rw [← hw1_eq] at h
            have := hlt.2 j; rw [h] at this; omega
          · rw [hv_eq, (hTB_eq_tri w1 j').2] at h
            have hy := congr_arg (fun g : SG => g.val.2.1) h
            exact (dirGen_inj (mul_left_cancel hy)).2.symm
        rw [hv_eq, hj', mkLTri, (hTB_eq_tri w1 j).1, (hTB_eq_tri w1 j).2]
    refine deformsInto_of_triCollapse hB1_down TB ?_ hTB_free ?_ ?_
    · rintro w0 w1 w2 ⟨hz1, hl1, rfl, j, rfl⟩
      set i := (lastLetter w1.val.1).1; set b := (lastLetter w1.val.1).2
      have ⟨hv1, hv2⟩ := hTB_eq_tri w1 j
      have hd := mkLTri_distinct (xHorizStep w1) (!b) 0 i j
      rw [hv1, hv2] at hd
      have hSet : ({xHorizStep w1, w1, xDiagStep w1 j} : Finset SG) =
          mkLTri (xHorizStep w1) (!b) 0 i j := by
        rw [mkLTri, hv1, hv2]
      have hz0 : distLine (xHorizStep w1).val.2.2 = 0 := distLine_mul_dirGen_zero hz1 b
      have hlt := hTB_len hl1
      refine ⟨hd.1, hd.2.1, hd.2.2, ?_, ⟨?_, ?_⟩, ?_⟩
      · rw [hSet]; exact Or.inr (Or.inr ⟨xHorizStep w1, !b, 0, i, j, rfl, by omega⟩)
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · have := hlt.1; omega
        · omega
        · have := hlt.2 j; omega
      · intro u hu w hw hlu hlw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hw
        rcases hu with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl <;>
          first | rfl | (have := hlt.1; omega) | (have := hlt.2 j; omega)
    · intro s w0 w1 w2 w0' w1' w2' hs hB1 hT hw1 hw2 hT' hw1' hw2'
      have hsub := hTB_free hs hB1 hT hw1 hw2
      rcases hT with ⟨hz1, hl1, rfl, j, rfl⟩
      rcases hT' with ⟨hz1', hl1', rfl, j', rfl⟩
      have hw1eq : w1 = w1' := hB1.2 w1 hw1 w1' hw1' hl1 hl1'
      subst hw1eq
      have h2' := hsub hw2'
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2'
      rcases h2' with h | h | h
      · exfalso
        have hz := congr_arg (fun g : SG => g.val.2.2) h
        exact dirGen_ne_one (lastLetter w1.val.1).2 0
          (by simpa [xDiagStep, xHorizStep, mkSG] using hz.symm)
      · exfalso; have := (hTB_len hl1).2 j'; rw [h] at this; omega
      · exact ⟨rfl, Or.inl ⟨rfl, h.symm⟩⟩
    · intro s _ hB1 hno
      exact ⟨hB1, fun u hu hlu j hj => hno _ u _ ⟨hB1.1.1 u hu, hlu, rfl, j, rfl⟩ ⟨hu, hj⟩⟩
  -- Substep C: `B2 → PXLen M` (slide every `u` with `u.1.toWord.length = M + 1` to `xHorizStep u`)
  have stepC : DeformsInto {p : Y0 | B2 p.val.support} {p : Y0 | PXLen M p.val.support} := by
    have hlen : ∀ {u : SG}, u.val.1.toWord.length = M + 1 →
        (xHorizStep u).val.1.toWord.length = M := by
      intro u hlu
      have hx : u.val.1 ≠ 1 := fun h1 => by rw [h1, FreeGroup.toWord_one] at hlu; simp at hlu
      change (u.val.1 * dirGen (!(lastLetter u.val.1).2) (lastLetter u.val.1).1).toWord.length = M
      rw [mul_lastLetter_inv u.val.1 hx, toWord_length_parentZ (by omega), hlu]; omega
    let IsFreeX (u : SG) : Prop := distLine u.val.2.2 = 0 ∧ u.val.1.toWord.length = M + 1
    refine deformsInto_of_edgeSlide IsFreeX xHorizStep ?_ ?_ ?_
    · rintro w1 ⟨_, hw1⟩
      have hne : xHorizStep w1 ≠ w1 := fun h => by have := hlen hw1; rw [h] at this; omega
      have hedge : IsL1Edge (xHorizStep w1) w1 := by
        have h1 :
            triV1 (xHorizStep w1) (!(lastLetter w1.val.1).2) 0 (lastLetter w1.val.1).1 = w1 := by
          apply Subtype.ext
          simp [triV1, xHorizStep, mkSG, mul_assoc, dirGen_mul_not, dirGen_not_mul]
        conv_rhs => rw [← h1]
        exact isL1Edge_v_triV1 _ _ _ _
      exact ⟨hne, hedge, fun ⟨_, h⟩ => by rw [hlen hw1] at h; omega⟩
    · intro s w1 hs hB2 ⟨_, hw1⟩ hmem u hu
      by_cases heq : u = w1
      · subst heq; simp
      · have hedge := isL1Edge_of_mem_simplex hs hmem hu (Ne.symm heq)
        have hlu_lt : u.val.1.toWord.length ≤ M := by
          have hle := hB2.1.1.2 u hu
          have hne : u.val.1.toWord.length ≠ M + 1 := fun h => heq (hB2.1.2 u hu w1 hmem h hw1)
          omega
        have hzw1 := hB2.1.1.1 w1 hmem
        rcases Finset.mem_image.mp hedge with ⟨⟨dir, i, j⟩, _, hEq⟩
        have hmul : u = w1 * slGen dir i j := by rw [hEq, mul_inv_cancel_left]
        fin_cases dir
        · exfalso
          have hx : u.val.1 = w1.val.1 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          have hll : lastLetter w1.val.1 = (i, false) := by
            rcases toWord_length_mul_dirGen w1.val.1 true i with ⟨_, _, hll⟩ | hgt
            · exact hll
            · rw [← hx] at hgt; omega
          have hu_eq : u = xDiagStep w1 j := by
            apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
              simp [xDiagStep, hmul, slGen, mkSG, dirGen, hll]
          exact hB2.2 w1 hmem hw1 j (hu_eq ▸ hu)
        · exfalso
          have hx : u.val.1 = w1.val.1 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          have hll : lastLetter w1.val.1 = (j, true) := by
            rcases toWord_length_mul_dirGen w1.val.1 false j with ⟨_, _, hll⟩ | hgt
            · exact hll
            · rw [← hx] at hgt; omega
          have hu_eq : u = xDiagStep w1 i := by
            apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
              simp [xDiagStep, hmul, slGen, mkSG, dirGen, hll]
          exact hB2.2 w1 hmem hw1 i (hu_eq ▸ hu)
        · have hj0 : j = 0 := dirGen_k_eq_zero_of_distLine_zero hzw1 (by
            have : u.val.2.2 = w1.val.2.2 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
            rw [← this]; exact hB2.1.1.1 u hu)
          have hx : u.val.1 = w1.val.1 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          have hll : lastLetter w1.val.1 = (i, false) := by
            rcases toWord_length_mul_dirGen w1.val.1 true i with ⟨_, _, hll⟩ | hgt
            · exact hll
            · rw [← hx] at hgt; omega
          have hu_eq : u = xHorizStep w1 := by
            apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
              simp [xHorizStep, hmul, slGen, mkSG, dirGen, hll, hj0]
          simp [hu_eq]
        · have hi0 : i = 0 := dirGen_k_eq_zero_of_distLine_zero hzw1 (by
            have : u.val.2.2 = w1.val.2.2 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
            rw [← this]; exact hB2.1.1.1 u hu)
          have hx : u.val.1 = w1.val.1 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          have hll : lastLetter w1.val.1 = (j, true) := by
            rcases toWord_length_mul_dirGen w1.val.1 false j with ⟨_, _, hll⟩ | hgt
            · exact hll
            · rw [← hx] at hgt; omega
          have hu_eq : u = xHorizStep w1 := by
            apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
              simp [xHorizStep, hmul, slGen, mkSG, dirGen, hll, hi0]
          simp [hu_eq]
        · exfalso; have : u.val.1 = w1.val.1 := by simp [hmul, slGen, mkSG]
          rw [this] at hlu_lt; omega
        · exfalso; have : u.val.1 = w1.val.1 := by simp [hmul, slGen, mkSG]
          rw [this] at hlu_lt; omega
    · intro s _ hno hsrc
      refine ⟨fun u hu => ?_, fun u hu => ?_⟩
      · rcases hsrc with ⟨t, hBt, hst⟩ | ⟨w1, ⟨hzw1, _⟩, hsub⟩
        · exact hBt.1.1.1 u (hst hu)
        · rw [Finset.mem_singleton.mp (hsub hu)]
          exact distLine_mul_dirGen_zero hzw1 _
      · rcases hsrc with ⟨t, hBt, hst⟩ | ⟨w1, ⟨_, hw1⟩, hsub⟩
        · have hle := hBt.1.1.2 u (hst hu)
          have hne : u.val.1.toWord.length ≠ M + 1 := fun h => hno u hu ⟨hBt.1.1.1 u (hst hu), h⟩
          omega
        · rw [Finset.mem_singleton.mp (hsub hu), hlen hw1]
  exact deformsInto_trans stepA (deformsInto_trans stepB stepC)

lemma deformsInto_xlen_zero (M : ℕ) :
    DeformsInto {p : Y0 | PXLen M p.val.support} {p : Y0 | PXLen 0 p.val.support} := by
  induction M with
  | zero => exact deformsInto_refl _
  | succ M ih => exact deformsInto_trans (deformsInto_xlen_succ M) ih

/-- Subcomplex `Y0YLen N`: `distLine u.z = 0`, `u.1 = 1`, and `u.2.1.toWord.length ≤ N`. -/
def PYLen (N : ℕ) (s : Finset SG) : Prop :=
  (∀ u ∈ s, distLine u.val.2.2 = 0) ∧ (∀ u ∈ s, u.val.1 = 1) ∧
    (∀ u ∈ s, u.val.2.1.toWord.length ≤ N)

def yStep (u : SG) : SG :=
  let j := (lastLetter u.val.2.1).1; let b := (lastLetter u.val.2.1).2
  mkSG (u.val.1, u.val.2.1 * dirGen (!b) j, u.val.2.2 * dirGen b 0) (by
    have h := ht3_sg u; cases b <;> simp [ht3, ht_mul, ht_dirGen] at h ⊢ <;> omega)

lemma deformsInto_ylen_succ (N : ℕ) :
    DeformsInto {p : Y0 | PYLen (N + 1) p.val.support} {p : Y0 | PYLen N p.val.support} := by
  have hlen : ∀ {u : SG}, u.val.2.1.toWord.length = N + 1 →
      (yStep u).val.2.1.toWord.length = N := by
    intro u hlu
    have hy : u.val.2.1 ≠ 1 := fun h1 => by rw [h1, FreeGroup.toWord_one] at hlu; simp at hlu
    change (u.val.2.1 * dirGen (!(lastLetter u.val.2.1).2)
      (lastLetter u.val.2.1).1).toWord.length = N
    rw [mul_lastLetter_inv u.val.2.1 hy, toWord_length_parentZ (by omega), hlu]; omega
  let IsFree (u : SG) : Prop :=
    distLine u.val.2.2 = 0 ∧ u.val.1 = 1 ∧ u.val.2.1.toWord.length = N + 1
  refine deformsInto_of_edgeSlide IsFree yStep ?_ ?_ ?_
  · rintro w1 ⟨_, _, hw1⟩
    have hne : yStep w1 ≠ w1 := fun h => by have := hlen hw1; rw [h] at this; omega
    have hedge : IsL1Edge (yStep w1) w1 := by
      have h1 : triV2 (yStep w1) (!(lastLetter w1.val.2.1).2) 0 (lastLetter w1.val.2.1).1 = w1 := by
        apply Subtype.ext
        simp [triV2, yStep, mkSG, mul_assoc, dirGen_mul_not, dirGen_not_mul]
      conv_rhs => rw [← h1]
      exact isL1Edge_v_triV2 _ _ _ _
    exact ⟨hne, hedge, fun ⟨_, _, h⟩ => by rw [hlen hw1] at h; omega⟩
  · intro s w1 hs hPY ⟨hzw1, hxw1, hlw1⟩ hmem u hu
    by_cases heq : u = w1
    · subst heq; simp
    · have hedge := isL1Edge_of_mem_simplex hs hmem hu (Ne.symm heq)
      have hzu := hPY.1 u hu; have hxu := hPY.2.1 u hu; have hlu := hPY.2.2 u hu
      rcases Finset.mem_image.mp hedge with ⟨⟨dir, i, j⟩, _, hEq⟩
      have hmul : u = w1 * slGen dir i j := by rw [hEq, mul_inv_cancel_left]
      fin_cases dir
      · exfalso; exact dirGen_ne_one true i (by
          have : u.val.1 = w1.val.1 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rw [hxu, hxw1] at this; simpa using this.symm)
      · exfalso; exact dirGen_ne_one false j (by
          have : u.val.1 = w1.val.1 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rw [hxu, hxw1] at this; simpa using this.symm)
      · exfalso; exact dirGen_ne_one true i (by
          have : u.val.1 = w1.val.1 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rw [hxu, hxw1] at this; simpa using this.symm)
      · exfalso; exact dirGen_ne_one false j (by
          have : u.val.1 = w1.val.1 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rw [hxu, hxw1] at this; simpa using this.symm)
      · have hj0 : j = 0 := dirGen_k_eq_zero_of_distLine_zero hzw1 (by
          have : u.val.2.2 = w1.val.2.2 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
          rwa [← this])
        have hy : u.val.2.1 = w1.val.2.1 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
        have hll : lastLetter w1.val.2.1 = (i, false) := by
          rcases toWord_length_mul_dirGen w1.val.2.1 true i with ⟨_, _, hll⟩ | hgt
          · exact hll
          · rw [← hy] at hgt; omega
        have hu_eq : u = yStep w1 := by
          apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            simp [yStep, hmul, slGen, mkSG, dirGen, hll, hj0]
        simp [hu_eq]
      · have hi0 : i = 0 := dirGen_k_eq_zero_of_distLine_zero hzw1 (by
          have : u.val.2.2 = w1.val.2.2 * dirGen true i := by simp [hmul, slGen, mkSG, dirGen]
          rwa [← this])
        have hy : u.val.2.1 = w1.val.2.1 * dirGen false j := by simp [hmul, slGen, mkSG, dirGen]
        have hll : lastLetter w1.val.2.1 = (j, true) := by
          rcases toWord_length_mul_dirGen w1.val.2.1 false j with ⟨_, _, hll⟩ | hgt
          · exact hll
          · rw [← hy] at hgt; omega
        have hu_eq : u = yStep w1 := by
          apply Subtype.ext; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
            simp [yStep, hmul, slGen, mkSG, dirGen, hll, hi0]
        simp [hu_eq]
  · intro s _ hno hsrc
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · rcases hsrc with ⟨t, hPt, hst⟩ | ⟨w1, ⟨hzw1, _, _⟩, hsub⟩
      · exact hPt.1 u (hst hu)
      · rw [Finset.mem_singleton.mp (hsub hu)]
        exact distLine_mul_dirGen_zero hzw1 _
    · rcases hsrc with ⟨t, hPt, hst⟩ | ⟨w1, ⟨_, hxw1, _⟩, hsub⟩
      · exact hPt.2.1 u (hst hu)
      · rw [Finset.mem_singleton.mp (hsub hu)]; exact hxw1
    · rcases hsrc with ⟨t, hPt, hst⟩ | ⟨w1, ⟨_, _, hlw1⟩, hsub⟩
      · have hle := hPt.2.2 u (hst hu)
        have hne : u.val.2.1.toWord.length ≠ N + 1 :=
          fun h => hno u hu ⟨hPt.1 u (hst hu), hPt.2.1 u (hst hu), h⟩
        omega
      · rw [Finset.mem_singleton.mp (hsub hu), hlen hlw1]

lemma deformsInto_ylen_zero (N : ℕ) :
    DeformsInto {p : Y0 | PYLen N p.val.support} {p : Y0 | PYLen 0 p.val.support} := by
  induction N with
  | zero => exact deformsInto_refl _
  | succ N ih => exact deformsInto_trans (deformsInto_ylen_succ N) ih

lemma eq_vtx_one_of_PYLen_zero {p : Y0} (hp : PYLen 0 p.val.support) : p = vtx 1 := by
  have hall : ∀ u ∈ p.val.support, u = 1 := by
    intro u hu
    have hz0 := hp.1 u hu
    have hx1 := hp.2.1 u hu
    have hy1 : u.val.2.1 = 1 :=
      FreeGroup.toWord_eq_nil_iff.mp
        (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hp.2.2 u hu)))
    have hht : ht u.val.2.2 = 0 := by
      have h := ht3_sg u; simp [ht3, hx1, hy1, ht_one] at h; exact h
    have hz1 : u.val.2.2 = 1 := by rw [distLine_zero_eq_ga_ht hz0, hht, zpow_zero]
    apply Subtype.ext; exact Prod.ext hx1 (Prod.ext hy1 hz1)
  have hsub : p.val.support ⊆ {1} := fun u hu => Finset.mem_singleton.mpr (hall u hu)
  have h1 : p.val 1 = 1 := by
    have := p.sum_of_subset hsub; simpa using this
  apply Y0.ext; apply Finsupp.ext; intro u
  by_cases hu : u = 1
  · subst hu; simp [vtx, h1]
  · simp [vtx, Ne.symm hu,
      Finsupp.notMem_support_iff.mp (fun hm => hu (hall u hm))]

/-! #### `IsKConnected m Y0` for every `m : ℕ`, and `OMA.disproof` -/

lemma exists_ball_of_compact_sphere {k : ℕ}
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y0)) :
    ∃ R : ℕ, ∀ x, (f x).val.support ⊆ ballSG 1 R := by
  have hcomp : IsCompact (Set.range f) :=
    isCompact_range f.continuous
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (vtx 1)).mp hcomp.isBounded
  refine ⟨Nat.ceil (max r 0) + 1, fun x u hu => ?_⟩
  have hdx : dist (f x) (vtx 1) ≤ r := hr ⟨x, rfl⟩
  have hdu : dist (vtx 1) (vtx u) ≤ r + 1 := by
    calc dist (vtx 1) (vtx u) ≤ dist (vtx 1) (f x) + dist (f x) (vtx u) := dist_triangle _ _ _
      _ ≤ r + 1 := by
        rw [dist_comm (vtx 1) (f x)]
        have h1 : dist (f x) (vtx u) ≤ 1 :=
          (dY0_le_d1_of_sameSimplex (sameSimplex_vtx_of_mem hu)).trans (d1_le_one _ _)
        linarith
  rw [dist_vtx_vtx, wordDist] at hdu
  have hle : (wordDistNat SL 1 u : ℝ) ≤ (Nat.ceil (max r 0) + 1 : ℕ) := by
    push_cast
    linarith [Nat.le_ceil (max r 0), le_max_left r 0]
  exact mem_ballSG_of_wordDistNat_le (by exact_mod_cast hle)

theorem isKConnected_Y0 (m : ℕ) : IsKConnected m Y0 := by
  refine ⟨⟨vtx 1⟩, fun k _ f => ?_⟩
  let Sk := Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
  let Dk := Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
  -- Helper: compose a continuous map `g : C(Sk, Y0)` with `DeformsInto A B`
  let MapDeforms (g₁ g₂ : C(Sk, Y0)) : Prop :=
    ∃ H : C(I01 × Sk, Y0), (∀ x, H (⟨0, by norm_num⟩, x) = g₁ x) ∧
      (∀ x, H (⟨1, by norm_num⟩, x) = g₂ x)
  have md_trans : ∀ {g₁ g₂ g₃ : C(Sk, Y0)},
      MapDeforms g₁ g₂ → MapDeforms g₂ g₃ → MapDeforms g₁ g₃ := by
    rintro g₁ g₂ g₃ ⟨H1, h10, h11⟩ ⟨H2, h20, h21⟩
    let Hfun : I01 × Sk → Y0 := fun z =>
      if h : z.1.val ≤ 1 / 2 then
        H1 (⟨2 * z.1.val, by linarith [z.1.property.1], by linarith⟩, z.2)
      else
        H2 (⟨2 * z.1.val - 1, by linarith, by linarith [z.1.property.2]⟩, z.2)
    have hcont : Continuous Hfun := by
      let S1 : Set (I01 × Sk) := {z | z.1.val ≤ 1 / 2}
      let S2 : Set (I01 × Sk) := {z | 1 / 2 ≤ z.1.val}
      have hS1 : IsClosed S1 :=
        isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
      have hS2 : IsClosed S2 :=
        isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)
      have hc1 : ContinuousOn Hfun S1 := by
        let g : I01 × Sk → Y0 := fun z =>
          H1 (⟨max 0 (min 1 (2 * z.1.val)), le_max_left _ _,
            max_le (by norm_num) (min_le_left _ _)⟩, z.2)
        have hg : Continuous g :=
          H1.continuous.comp (((continuous_const.max (continuous_const.min
            (continuous_const.mul
              (continuous_subtype_val.comp continuous_fst)))).subtype_mk _).prodMk
            continuous_snd)
        refine hg.continuousOn.congr fun z hz => ?_
        have hz' : z.1.val ≤ 1 / 2 := hz
        simp only [Hfun, dif_pos hz', g]
        refine congrArg H1 (Prod.ext (Subtype.ext ?_) rfl)
        dsimp only
        rw [min_eq_right (by linarith : 2 * z.1.val ≤ 1),
          max_eq_right (by linarith [z.1.property.1] : 0 ≤ 2 * z.1.val)]
      have hc2 : ContinuousOn Hfun S2 := by
        let g : I01 × Sk → Y0 := fun z =>
          H2 (⟨max 0 (min 1 (2 * z.1.val - 1)), le_max_left _ _,
            max_le (by norm_num) (min_le_left _ _)⟩, z.2)
        have hg : Continuous g :=
          H2.continuous.comp (((continuous_const.max (continuous_const.min
            ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
              continuous_const))).subtype_mk _).prodMk continuous_snd)
        refine hg.continuousOn.congr fun z hz => ?_
        by_cases hlt : z.1.val ≤ 1 / 2
        · have heq : z.1.val = 1 / 2 := le_antisymm hlt hz
          simp only [Hfun, dif_pos hlt, g, heq]
          have h1eq : (⟨2 * (1 / 2 : ℝ), by norm_num, by norm_num⟩ : I01) = ⟨1, by norm_num⟩ :=
            Subtype.ext (by norm_num)
          have h0eq : (⟨max 0 (min 1 (2 * (1 / 2 : ℝ) - 1)), by norm_num, by norm_num⟩ : I01) =
              ⟨0, by norm_num⟩ := Subtype.ext (by norm_num)
          rw [h1eq, h0eq, h11, h20]
        · simp only [Hfun, dif_neg hlt, g]
          refine congrArg H2 (Prod.ext (Subtype.ext ?_) rfl)
          dsimp only
          rw [min_eq_right (by linarith [z.1.property.2] : 2 * z.1.val - 1 ≤ 1),
            max_eq_right (by linarith : 0 ≤ 2 * z.1.val - 1)]
      have hcov : S1 ∪ S2 = Set.univ := by
        ext z; exact ⟨fun _ => trivial, fun _ => le_total z.1.val (1 / 2)⟩
      rw [← continuousOn_univ, ← hcov]
      exact hc1.union_of_isClosed hc2 hS1 hS2
    refine ⟨⟨Hfun, hcont⟩, fun x => ?_, fun x => ?_⟩
    · simp only [ContinuousMap.coe_mk, Hfun, dif_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h0eq : (⟨2 * (0 : ℝ), by norm_num, by norm_num⟩ : I01) = ⟨0, by norm_num⟩ :=
        Subtype.ext (by norm_num)
      rw [h0eq]
      exact h10 x
    · simp only [ContinuousMap.coe_mk, Hfun, dif_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2)]
      have h1eq : (⟨2 * (1 : ℝ) - 1, by norm_num, by norm_num⟩ : I01) = ⟨1, by norm_num⟩ :=
        Subtype.ext (by norm_num)
      rw [h1eq]
      exact h21 x
  have md_step : ∀ {A B : Set Y0} (g : C(Sk, Y0)), (∀ x, g x ∈ A) → DeformsInto A B →
      ∃ g' : C(Sk, Y0), (∀ x, g' x ∈ B) ∧ MapDeforms g g' := by
    rintro A B g hg ⟨H, h0, h1⟩
    let H' : C(I01 × Sk, Y0) :=
      ⟨fun z => H (z.1, ⟨g z.2, hg z.2⟩),
       H.continuous.comp (continuous_fst.prodMk ((g.continuous.comp continuous_snd).subtype_mk _))⟩
    let g' : C(Sk, Y0) :=
      ⟨fun x => H' (⟨1, by norm_num⟩, x),
       H'.continuous.comp (continuous_const.prodMk continuous_id)⟩
    exact ⟨g', fun x => h1 ⟨g x, hg x⟩, ⟨H', fun x => h0 ⟨g x, hg x⟩, fun _ => rfl⟩⟩
  -- Stage 1: `f` lands in `Y0Depth K` → deform to `g` in `Y0Depth 0`
  obtain ⟨R1, hR1⟩ := exists_ball_of_compact_sphere f
  let K := (ballSG 1 R1).sup (fun u => distLine u.val.2.2)
  have hfK : ∀ x, f x ∈ {p : Y0 | PDepth K p.val.support} := fun x u hu =>
    Finset.le_sup (f := fun u : SG => distLine u.val.2.2) (hR1 x hu)
  obtain ⟨g, hg0, hfg⟩ := md_step f hfK (deformsInto_depth_zero K)
  -- Stage 2: `g` lands in `Y0XLen M` → deform to `h` in `Y0XLen 0`
  obtain ⟨R2, hR2⟩ := exists_ball_of_compact_sphere g
  let M := (ballSG 1 R2).sup (fun u => u.val.1.toWord.length)
  have hgM : ∀ x, g x ∈ {p : Y0 | PXLen M p.val.support} := fun x =>
    ⟨fun u hu => Nat.eq_zero_of_le_zero (hg0 x u hu),
     fun u hu => Finset.le_sup (f := fun u : SG => u.val.1.toWord.length) (hR2 x hu)⟩
  obtain ⟨h, hh0, hgh⟩ := md_step g hgM (deformsInto_xlen_zero M)
  -- Stage 3: `h` lands in `Y0YLen N` → deform to constant `vtx 1`!
  obtain ⟨R3, hR3⟩ := exists_ball_of_compact_sphere h
  let N := (ballSG 1 R3).sup (fun u => u.val.2.1.toWord.length)
  have hhN : ∀ x, h x ∈ {p : Y0 | PYLen N p.val.support} := fun x =>
    ⟨(hh0 x).1,
     fun u hu => FreeGroup.toWord_eq_nil_iff.mp
       (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ((hh0 x).2 u hu))),
     fun u hu => Finset.le_sup (f := fun u : SG => u.val.2.1.toWord.length) (hR3 x hu)⟩
  obtain ⟨c, hc0, hhc⟩ := md_step h hhN (deformsInto_ylen_zero N)
  have hc_const : ∀ x, c x = vtx 1 := fun x => eq_vtx_one_of_PYLen_zero (hc0 x)
  obtain ⟨H, hH0, hH1⟩ := md_trans hfg (md_trans hgh hhc)
  -- Extend `f` from `Sk` to `Dk` using `H` flattened to `vtx 1` on `‖y‖ ≤ 1/2`!
  let Ffun : Dk → Y0 := fun y =>
    if h : (1 / 2 : ℝ) ≤ ‖y.val‖ then
      have hpos : 0 < ‖y.val‖ := by linarith
      let s : Sk := ⟨‖y.val‖⁻¹ • y.val, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
      let t : I01 := ⟨2 * (1 - ‖y.val‖),
        by have := Metric.mem_closedBall.mp y.property; rw [dist_zero_right] at this; linarith,
        by linarith⟩
      H (t, s)
    else vtx 1
  have hF_cont : Continuous Ffun := by
    let B1 : Set Dk := {y | ‖y.val‖ ≤ 1 / 2}
    let B2 : Set Dk := {y | (1 / 2 : ℝ) ≤ ‖y.val‖}
    have hB1 : IsClosed B1 :=
      isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const
    have hB2 : IsClosed B2 :=
      isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)
    have hc1 : ContinuousOn Ffun B1 := by
      refine (continuous_const (y := vtx 1)).continuousOn.congr fun y hy => ?_
      by_cases hge : (1 / 2 : ℝ) ≤ ‖y.val‖
      · have heq : ‖y.val‖ = 1 / 2 := le_antisymm hy hge
        simp only [Ffun, dif_pos hge]
        have hstep : ∀ (t : I01) (s : Sk), t.val = 1 → H (t, s) = vtx 1 := fun t s ht => by
          rw [show t = ⟨1, by norm_num⟩ from Subtype.ext ht, hH1, hc_const]
        exact hstep _ _ (by dsimp only; rw [heq]; norm_num)
      · simp only [Ffun, dif_neg hge]
    have hc2 : ContinuousOn Ffun B2 := by
      have hnorm_ne : ∀ y ∈ B2, ‖y.val‖ ≠ 0 := fun y hy => by
        change (1 / 2 : ℝ) ≤ ‖y.val‖ at hy; linarith
      have hs_cont : ContinuousOn (fun y : Dk => ‖y.val‖⁻¹ • y.val) B2 :=
        ((continuous_norm.comp continuous_subtype_val).continuousOn.inv₀ hnorm_ne).smul
          continuous_subtype_val.continuousOn
      have ht_cont : ContinuousOn (fun y : Dk => 2 * (1 - ‖y.val‖)) B2 :=
        (continuous_const.mul (continuous_const.sub
          (continuous_norm.comp continuous_subtype_val))).continuousOn
      let g : B2 → I01 × Sk := fun y =>
        (⟨2 * (1 - ‖y.val.val‖),
          by have := Metric.mem_closedBall.mp y.val.property
             rw [dist_zero_right] at this; linarith,
          by have : (1 / 2 : ℝ) ≤ ‖y.val.val‖ := y.property; linarith⟩,
         ⟨‖y.val.val‖⁻¹ • y.val.val, by
          have hpos : 0 < ‖y.val.val‖ := by
            have : (1 / 2 : ℝ) ≤ ‖y.val.val‖ := y.property; linarith
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩)
      have hg_cont : Continuous g := by
        refine Continuous.prodMk ?_ ?_
        · exact (continuousOn_iff_continuous_domRestrict.mp ht_cont).subtype_mk _
        · exact (continuousOn_iff_continuous_domRestrict.mp hs_cont).subtype_mk _
      rw [continuousOn_iff_continuous_domRestrict]
      refine (H.continuous.comp hg_cont).congr fun y => ?_
      change H (g y) = Ffun y.val
      have hy' : (1 / 2 : ℝ) ≤ ‖y.val.val‖ := y.property
      simp only [Ffun, dif_pos hy', g]
    have hcov : B1 ∪ B2 = Set.univ := by
      ext y; exact ⟨fun _ => trivial, fun _ => le_total ‖y.val‖ (1 / 2)⟩
    rw [← continuousOn_univ, ← hcov]
    exact hc1.union_of_isClosed hc2 hB1 hB2
  refine ⟨⟨Ffun, hF_cont⟩, fun x hx => ?_⟩
  have hnx : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
  simp only [ContinuousMap.coe_mk, Ffun, dif_pos (by linarith : (1 / 2 : ℝ) ≤ ‖x‖)]
  refine (congrArg H (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))).trans (hH0 ⟨x, hx⟩)
  · dsimp only; rw [hnx]; norm_num
  · dsimp only; simp [hnx]

end Mo424987

/-- Disproof of MathOverflow 424987 via Stallings's group at `n = 3`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424987.main) := by
  intro hmain
  have hiff := hmain 3 (by decide) Mo424987.SG Mo424987.SL Mo424987.SL_closure_eq_top
  have hF3 : OMA.S_mo_424987.IsTypeF 3 Mo424987.SG :=
    hiff.mpr ⟨Mo424987.Y0, inferInstance, Mo424987.isGeodesicSpace_Y0,
      Mo424987.isKConnected_Y0 2, Mo424987.isQuasiIsometric_Y0⟩
  have hFP3 : OMA.S_mo_424987.IsTypeFP 3 Mo424987.SG := by
    simp only [OMA.S_mo_424987.IsTypeF, show ¬ (3 ≤ 1) by decide, ↓reduceIte] at hF3
    exact hF3.2
  exact Mo424987.not_isTypeFP_three hFP3
