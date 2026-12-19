import OMAStatements.S_mo_115508


open OMA.S_mo_115508

namespace OMA.P_mo_115508

open scoped BigOperators

universe w u v

variable {k : Type w} [CommRing k]

lemma proj_zero_apply {V : ModuleCat.{w} k} (x : V) (n : ℤ) :
    degreeZero V n x = if n = 0 then x else 0 := by
  by_cases hn : n = 0 <;> simp [degreeZero, hn]

lemma proj_zero_project {V : ModuleCat.{w} k} (x : V) (n m : ℤ) :
    degreeZero V n (degreeZero V m x) =
      if n = m then degreeZero V m x else 0 := by
  by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
    simp_all [degreeZero, eq_comm]

lemma proj_zero_decompose {V : ModuleCat.{w} k} (x : V) :
    ∃ S : Finset ℤ, (∑ n ∈ S, degreeZero V n x) = x :=
  ⟨{0}, by simp [degreeZero]⟩

set_option maxHeartbeats 2000000 in
lemma triangleValid {V : ModuleCat.{w} k} {p : V} {d : V →ₗ[k] V}
    {pr : ℤ → V →ₗ[k] V}
    (project : ∀ n m (x : V), pr n (pr m x) = if n = m then pr m x else 0)
    (decompose : ∀ (x : V), ∃ S : Finset ℤ, (∑ n ∈ S, pr n x) = x)
    (d_sq : ∀ (x : V), d (d x) = 0)
    (d_degree : ∀ n (x : V), pr n x = x → pr (n + 1) (d x) = d x)
    (hp : pr 0 p = p) (hdp : d p = 0) : (triangle V p d pr).Valid := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y
    cases X <;> cases Y <;> first | exact project | exact fun n m x => proj_zero_project x n m
  · intro X Y
    cases X <;> cases Y <;> first | exact decompose | exact proj_zero_decompose
  · intro X Y x
    cases X <;> cases Y <;> first | rfl | exact d_sq x
  · intro X Y n x hx
    cases X <;> cases Y <;> first | exact d_degree n x hx | exact map_zero _
  · intro X
    cases X <;> rfl
  · intro X
    cases X <;> rfl
  · intro X Y f
    cases X <;> cases Y <;> simp [triangleId, triangleComp]
  · intro X Y f
    cases X <;> cases Y <;> simp [triangleId, triangleComp]
  · intro W X Y Z f g h
    cases W <;> cases X <;> cases Y <;> cases Z <;> first
    | rfl
    | (simp [triangleComp, smul_smul, mul_assoc] <;> congr 1 <;> ring)
  · intro X Y Z f f' g
    cases X <;> cases Y <;> cases Z <;>
      simp [triangleComp, mul_add, add_smul, smul_add]
  · intro X Y Z f g g'
    cases X <;> cases Y <;> cases Z <;>
      simp [triangleComp, add_mul, add_smul, smul_add]
  · intro X Y Z r f g
    cases X <;> cases Y <;> cases Z <;>
      simp [triangleComp, smul_eq_mul, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  · intro X Y Z r f g
    cases X <;> cases Y <;> cases Z <;>
      simp [triangleComp, smul_eq_mul, smul_smul, mul_assoc, mul_left_comm, mul_comm]
  · intro X Y Z n m f g hf hg
    cases X <;> cases Y <;> cases Z <;>
      simp only [DgData.InDegree, triangle, triangleComp, map_zero, proj_zero_apply] at *
    all_goals
      by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
        (try simp only [degreeZero, hn, if_true, if_false, LinearMap.id_apply,
          LinearMap.zero_apply] at hf) <;>
        (try simp only [degreeZero, hm, if_true, if_false, LinearMap.id_apply,
          LinearMap.zero_apply] at hg) <;>
        (try subst f) <;> (try subst g) <;>
        simp_all only [degreeZero, if_pos, if_neg, if_true, if_false, LinearMap.id_apply, LinearMap.zero_apply,
          zero_add, add_zero, map_smul, hp, map_zero,
          smul_zero, zero_smul, zero_mul, mul_zero]
  · intro X Y Z m f g hg
    have heven : Even (0 : ℤ) := ⟨0, rfl⟩
    cases X <;> cases Y <;> cases Z <;>
      simp only [DgData.InDegree, triangle, triangleComp, LinearMap.zero_apply, map_zero,
        proj_zero_apply, map_smul] at *
    all_goals
      by_cases hm : m = 0 <;>
        (try simp only [degreeZero, hm, if_true, if_false, LinearMap.id_apply,
          LinearMap.zero_apply] at hg) <;>
        (try subst g) <;>
        simp_all only [degreeZero, if_pos, if_neg, if_true, if_false, LinearMap.id_apply, LinearMap.zero_apply,
          heven, hdp, map_zero, zero_mul, mul_zero,
          smul_zero, zero_smul, add_zero, zero_add, one_smul]

lemma chainValid : (chain k).Valid :=
  triangleValid (fun n m x => proj_zero_project x n m) proj_zero_decompose
    (by simp) (by simp) (by simp [degreeZero]) (by simp)

lemma resolutionValid : (resolution k).Valid := by
  apply triangleValid
  · intro n m x
    rcases x with ⟨a, b, c⟩
    by_cases hn : n = 0 <;> by_cases hm : m = 0 <;>
      by_cases hn' : n = -1 <;> by_cases hm' : m = -1 <;>
      (simp_all [resProj, eq_comm] <;> rfl)
  · intro x
    rcases x with ⟨a, b, c⟩
    refine ⟨{0, -1}, ?_⟩
    simp [resProj]
  · intro x
    simp [resD]
  · intro n x hx
    by_cases hn : n = -1
    · subst n
      simp [resD, resProj]
    · have hz : x.2.2 = 0 := by
        have h := congrArg (fun z : ResHom k => z.2.2) hx.symm
        by_cases hn0 : n = 0 <;> simpa [resProj, hn, hn0] using h
      have hdx : resD x = 0 := by
        change ((0, x.2.2, 0) : k × k × k) = 0
        rw [hz]
        rfl
      rw [hdx, map_zero]
  · simp [resProj]
  · rfl

def triangleHomMap {V U : ModuleCat.{w} k} (f : V →ₗ[k] U) :
    (X Y : Vertex) → triangleHom V X Y →ₗ[k] triangleHom U X Y
  | .zero, .two => f
  | .zero, .zero | .zero, .one | .one, .zero | .one, .one | .one, .two
  | .two, .zero | .two, .one | .two, .two => LinearMap.id

set_option maxHeartbeats 1200000 in
def triangleMap {V U : ModuleCat.{w} k} {p : V} {q : U}
    {d : V →ₗ[k] V} {d' : U →ₗ[k] U}
    {pr : ℤ → V →ₗ[k] V} {pr' : ℤ → U →ₗ[k] U}
    (f : V →ₗ[k] U) (fp : f p = q)
    (fd : ∀ x, f (d x) = d' (f x))
    (fpr : ∀ n x, f (pr n x) = pr' n (f x)) :
    DgMap (triangle V p d pr) (triangle U q d' pr') where
  obj := id
  hom := triangleHomMap f
  map_id := by intro X; cases X <;> rfl
  map_comp := by
    intro X Y Z a b
    cases X <;> cases Y <;> cases Z <;>
      simp [triangleComp, triangleHomMap, fp]
  map_d := by
    intro X Y a
    cases X <;> cases Y <;> first | rfl | exact fd a
  map_proj := by
    intro X Y n a
    cases X <;> cases Y <;> first | rfl | exact fpr n a

def augmentation : DgMap (resolution k) (chain k) :=
  triangleMap (LinearMap.fst k k (k × k)) rfl (by intro x; rfl) (by
    intro n x
    by_cases hn : n = 0 <;> by_cases hn' : n = -1 <;>
      simp_all [resProj, degreeZero])

def splittingLinear : (ModuleCat.of k k) →ₗ[k] ResHom k where
  toFun x := (x, 0, 0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def splitting : DgMap (chain k) (resolution k) :=
  triangleMap splittingLinear rfl (by intro x; rfl) (by
    intro n x
    by_cases hn : n = 0 <;> by_cases hn' : n = -1 <;>
      simp_all [resProj, degreeZero, splittingLinear, LinearMap.coe_mk,
        AddHom.coe_mk])

def contractingLinear : ResHom k →ₗ[k] ResHom k where
  toFun x := (0, 0, x.2.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def contracting : (X Y : Vertex) → (resolution k).Hom X Y →ₗ[k] (resolution k).Hom X Y
  | .zero, .two => contractingLinear
  | _, _ => 0

lemma homRetract : HomRetract (chain k) (resolution k) augmentation splitting := by
  refine ⟨fun _ => rfl, ?_, contracting, ?_, ?_⟩
  · intro X Y x
    cases X <;> cases Y <;> rfl
  · intro X Y n x hx
    cases X <;> cases Y <;>
      simp only [DgData.InDegree, contracting, resolution, triangle, LinearMap.zero_apply,
        map_zero] at hx ⊢
    change resProj (n - 1) (contractingLinear x) = contractingLinear x
    by_cases hn : n = 0
    · subst n
      change ((0, 0, x.2.1) : k × k × k) = (0, 0, x.2.1)
      rfl
    · have hz : x.2.1 = 0 := by
        have h := congrArg (fun z : ResHom k => z.2.1) hx.symm
        by_cases hn' : n = -1 <;> simpa [resProj, hn, hn'] using h
      have hh : contractingLinear x = 0 := by
        change ((0, 0, x.2.1) : k × k × k) = 0
        rw [hz]
        rfl
      rw [hh, map_zero]
  · intro X Y x
    cases X <;> cases Y
    all_goals try
      change x - x = 0 + 0
      simp
    rcases x with ⟨a, b, c⟩
    change (a, b, c) - ((a, 0, 0) : k × k × k) = (0, b, 0) + (0, 0, c)
    ext <;> simp

variable {B : DgData.{w,u,v} k}

lemma zero_comp (hB : B.Valid) {X Y Z : B.Obj} (g : B.Hom Y Z) :
    B.comp (0 : B.Hom X Y) g = 0 := by
  simpa using hB.smul_comp X Y Z 0 0 g

lemma comp_zero (hB : B.Valid) {X Y Z : B.Obj} (f : B.Hom X Y) :
    B.comp f (0 : B.Hom Y Z) = 0 := by
  simpa using hB.comp_smul X Y Z 0 f 0

lemma projection_of_degree (hB : B.Valid) {X Y : B.Obj} {m : ℤ} {x : B.Hom X Y}
    (hx : B.InDegree m x) (n : ℤ) :
    B.proj X Y n x = if n = m then x else 0 := by
  have hx' := hB.project X Y n m x
  rw [show B.proj X Y m x = x from hx] at hx'
  exact hx'

lemma arrow_relation :
    (resolution k).d _ _ arrowH = (resolution k).comp arrowA arrowB - arrowC := by
  change ((0, 1, 0) : k × k × k) = (1 * 1 : k) • ((1, 0, 0) : k × k × k) - (1, -1, 0)
  ext <;> simp

def diagramOf (F : DgMap (resolution k) B) : CoherentDiagram B where
  X := F.obj
  a := F.hom _ _ arrowA
  b := F.hom _ _ arrowB
  c := F.hom _ _ arrowC
  h := F.hom _ _ arrowH
  deg_a := by unfold DgData.InDegree; rw [← F.map_proj]; rfl
  deg_b := by unfold DgData.InDegree; rw [← F.map_proj]; rfl
  deg_c := by unfold DgData.InDegree; rw [← F.map_proj]; rfl
  deg_h := by unfold DgData.InDegree; rw [← F.map_proj]; rfl
  closed_a := by rw [← F.map_d]; exact map_zero _
  closed_b := by rw [← F.map_d]; exact map_zero _
  closed_c := by rw [← F.map_d]; exact map_zero _
  dh := by rw [← F.map_d, arrow_relation, map_sub, F.map_comp]

def fromScalar (U : ModuleCat.{v} k) (x : U) : (ModuleCat.of k k) →ₗ[k] U where
  toFun r := r • x
  map_add' _ _ := add_smul _ _ _
  map_smul' r s := by simp [smul_eq_mul, smul_smul]

def fromLong (D : CoherentDiagram B) : ResHom k →ₗ[k] B.Hom (D.X .zero) (D.X .two) where
  toFun x := x.1 • B.comp D.a D.b + x.2.1 • (B.comp D.a D.b - D.c) + x.2.2 • D.h
  map_add' x y := by
    change (x.1 + y.1) • _ + (x.2.1 + y.2.1) • _ + (x.2.2 + y.2.2) • _ = _
    simp only [add_smul]
    abel
  map_smul' r x := by
    change (r * x.1) • _ + (r * x.2.1) • _ + (r * x.2.2) • _ = _
    simp only [RingHom.id_apply, smul_add, smul_smul]

lemma fromLong_apply (D : CoherentDiagram B) (x : ResHom k) :
    fromLong D x = x.1 • B.comp D.a D.b + x.2.1 • (B.comp D.a D.b - D.c) + x.2.2 • D.h :=
  rfl

def extendHom (D : CoherentDiagram B) :
    (X Y : Vertex) → (resolution k).Hom X Y →ₗ[k] B.Hom (D.X X) (D.X Y)
  | .zero, .zero => fromScalar _ (B.idn _)
  | .one, .one => fromScalar _ (B.idn _)
  | .two, .two => fromScalar _ (B.idn _)
  | .zero, .one => fromScalar _ D.a
  | .one, .two => fromScalar _ D.b
  | .zero, .two => fromLong D
  | _, _ => 0

lemma comp_degree_zero (hB : B.Valid) (D : CoherentDiagram B) :
    B.InDegree 0 (B.comp D.a D.b) := by
  simpa using hB.comp_degree _ _ _ 0 0 D.a D.b D.deg_a D.deg_b

lemma comp_closed (hB : B.Valid) (D : CoherentDiagram B) :
    B.d _ _ (B.comp D.a D.b) = 0 := by
  rw [hB.leibniz _ _ _ 0 _ _ D.deg_b, D.closed_a, D.closed_b, zero_comp hB, comp_zero hB]
  simp

lemma fromScalar_apply {U : ModuleCat.{v} k} (x : U) (r : k) :
    fromScalar U x r = r • x := rfl

lemma fromLong_p (D : CoherentDiagram B) :
    fromLong D ((1, 0, 0) : k × k × k) = B.comp D.a D.b := by
  change (1 : k) • B.comp D.a D.b + (0 : k) • (B.comp D.a D.b - D.c) +
    (0 : k) • D.h = B.comp D.a D.b
  simp

lemma scalarProjection (hB : B.Valid) {X Y : B.Obj} {x : B.Hom X Y}
    (hx : B.InDegree 0 x) (n : ℤ) (r : k) :
    fromScalar _ x (degreeZero (ModuleCat.of k k) n r) =
      B.proj X Y n (fromScalar _ x r) := by
  rw [fromScalar_apply, fromScalar_apply, map_smul, projection_of_degree hB hx]
  by_cases hn : n = 0 <;> simp [degreeZero, hn]

lemma longProjection (hB : B.Valid) (D : CoherentDiagram B) (n : ℤ) (f : ResHom k) :
    fromLong D (resProj n f) = B.proj _ _ n (fromLong D f) := by
  rw [fromLong_apply, fromLong_apply, map_add, map_add, map_smul, map_smul, map_smul,
    map_sub, projection_of_degree hB (comp_degree_zero hB D),
    projection_of_degree hB D.deg_c, projection_of_degree hB D.deg_h]
  by_cases hn : n = 0 <;> by_cases hm : n = -1 <;>
    simp_all [resProj]

lemma extendId (D : CoherentDiagram B) (X : Vertex) :
    extendHom D X X ((resolution k).idn X) = B.idn (D.X X) := by
  cases X
  · exact one_smul k (B.idn (D.X .zero))
  · exact one_smul k (B.idn (D.X .one))
  · exact one_smul k (B.idn (D.X .two))

set_option maxHeartbeats 2400000 in
lemma extendComp (hB : B.Valid) (D : CoherentDiagram B) (X Y Z : Vertex)
    (f : (resolution k).Hom X Y) (g : (resolution k).Hom Y Z) :
    extendHom D X Z ((resolution k).comp f g) =
      B.comp (extendHom D X Y f) (extendHom D Y Z g) := by
  change extendHom D X Z (triangleComp (V := ResHom k) (1, 0, 0) X Y Z f g) = _
  cases X <;> cases Y <;> cases Z <;>
    dsimp only [triangleComp, extendHom, fromScalar, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply] <;>
    simp only [map_zero, map_smul, fromLong_p, hB.smul_comp, hB.comp_smul, hB.comp_id,
      hB.id_comp, zero_comp hB, comp_zero hB, smul_smul, mul_comm, zero_smul, smul_zero]
  all_goals
    exact congrArg (fun y : B.Hom (D.X .zero) (D.X .two) => ((f : k) * (g : k)) • y)
      (fromLong_p D)

set_option maxHeartbeats 1200000 in
lemma extendD (hB : B.Valid) (D : CoherentDiagram B) (X Y : Vertex)
    (f : (resolution k).Hom X Y) :
    extendHom D X Y ((resolution k).d X Y f) =
      B.d (D.X X) (D.X Y) (extendHom D X Y f) := by
  cases X <;> cases Y
  all_goals try
    dsimp only [resolution, triangle, extendHom, fromScalar, LinearMap.coe_mk,
      AddHom.coe_mk, LinearMap.zero_apply]
    simp only [zero_smul, map_zero, map_smul, hB.id_closed, D.closed_a, D.closed_b, smul_zero]
  change (0 : k) • B.comp D.a D.b + f.2.2 • (B.comp D.a D.b - D.c) + (0 : k) • D.h =
    B.d _ _ (f.1 • B.comp D.a D.b + f.2.1 • (B.comp D.a D.b - D.c) + f.2.2 • D.h)
  simp only [map_add, map_sub, map_smul, D.closed_c, D.dh,
    comp_closed hB D, zero_smul, smul_zero, zero_add, add_zero, sub_zero]

lemma extendProj (hB : B.Valid) (D : CoherentDiagram B) (X Y : Vertex) (n : ℤ)
    (f : (resolution k).Hom X Y) :
    extendHom D X Y ((resolution k).proj X Y n f) =
      B.proj (D.X X) (D.X Y) n (extendHom D X Y f) := by
  cases X <;> cases Y
  · exact scalarProjection hB (hB.id_degree (D.X .zero)) n f
  · exact scalarProjection hB D.deg_a n f
  · exact longProjection hB D n f
  · exact (map_zero (B.proj (D.X .one) (D.X .zero) n)).symm
  · exact scalarProjection hB (hB.id_degree (D.X .one)) n f
  · exact scalarProjection hB D.deg_b n f
  · exact (map_zero (B.proj (D.X .two) (D.X .zero) n)).symm
  · exact (map_zero (B.proj (D.X .two) (D.X .one) n)).symm
  · exact scalarProjection hB (hB.id_degree (D.X .two)) n f

def extend (hB : B.Valid) (D : CoherentDiagram B) : DgMap (resolution k) B where
  obj := D.X
  hom := extendHom D
  map_id := extendId D
  map_comp := extendComp hB D
  map_d := extendD hB D
  map_proj := extendProj hB D

lemma extend_hom_unique (hB : B.Valid) (F : DgMap (resolution k) B) :
    (extend hB (diagramOf F)).hom = F.hom := by
  funext X Y
  apply LinearMap.ext
  intro x
  have h00 : F.hom .zero .zero (1 : k) = B.idn (F.obj .zero) := F.map_id .zero
  have h11 : F.hom .one .one (1 : k) = B.idn (F.obj .one) := F.map_id .one
  have h22 : F.hom .two .two (1 : k) = B.idn (F.obj .two) := F.map_id .two
  have hp : F.hom .zero .two ((1, 0, 0) : k × k × k) =
      B.comp (F.hom _ _ arrowA) (F.hom _ _ arrowB) := by
    rw [← F.map_comp]
    congr 1
    change ((1, 0, 0) : k × k × k) = (1 * 1 : k) • ((1, 0, 0) : k × k × k)
    simp
  cases X <;> cases Y
  all_goals try
    have hx : x = (0 : PUnit) := Subsingleton.elim _ _
    exact (congrArg (F.hom _ _) hx |>.trans (map_zero _)).symm
  · change (x : k) • B.idn _ = F.hom _ _ x
    rw [← h00, ← map_smul, smul_eq_mul, mul_one]
  · change (x : k) • F.hom .zero .one (1 : k) = F.hom .zero .one x
    rw [← map_smul, smul_eq_mul, mul_one]
  · change (x.1 : k) • B.comp (F.hom _ _ arrowA) (F.hom _ _ arrowB) +
      x.2.1 • (B.comp (F.hom _ _ arrowA) (F.hom _ _ arrowB) - F.hom _ _ arrowC) +
      x.2.2 • F.hom _ _ arrowH = F.hom _ _ x
    rw [← hp, ← map_sub, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    rcases x with ⟨a, b, c⟩
    change a • ((1, 0, 0) : k × k × k) + b • (((1, 0, 0) : k × k × k) - (1, -1, 0)) +
      c • ((0, 0, 1) : k × k × k) = (a, b, c)
    simp
  · change (x : k) • B.idn _ = F.hom _ _ x
    rw [← h11, ← map_smul, smul_eq_mul, mul_one]
  · change (x : k) • F.hom .one .two (1 : k) = F.hom .one .two x
    rw [← map_smul, smul_eq_mul, mul_one]
  · change (x : k) • B.idn _ = F.hom _ _ x
    rw [← h22, ← map_smul, smul_eq_mul, mul_one]

lemma dgmap_ext {F G : DgMap (resolution k) B}
    (hobj : F.obj = G.obj) (hhom : HEq F.hom G.hom) : F = G := by
  cases F
  cases G
  cases hobj
  cases eq_of_heq hhom
  rfl

lemma diagram_ext {D E : CoherentDiagram B} (hX : D.X = E.X) (ha : HEq D.a E.a)
    (hb : HEq D.b E.b) (hc : HEq D.c E.c) (hh : HEq D.h E.h) : D = E := by
  cases D
  cases E
  cases hX
  cases eq_of_heq ha
  cases eq_of_heq hb
  cases eq_of_heq hc
  cases eq_of_heq hh
  rfl

def extensionEquiv (hB : B.Valid) : DgMap (resolution k) B ≃ CoherentDiagram B where
  toFun := diagramOf
  invFun := extend hB
  left_inv F := dgmap_ext rfl (heq_of_eq (extend_hom_unique hB F))
  right_inv D := by
    apply diagram_ext (D := diagramOf (extend hB D)) (E := D) rfl <;> apply heq_of_eq
    · change (1 : k) • D.a = D.a
      simp
    · change (1 : k) • D.b = D.b
      simp
    · change (1 : k) • B.comp D.a D.b +
        (-1 : k) • (B.comp D.a D.b - D.c) + (0 : k) • D.h = D.c
      simp
    · change (0 : k) • B.comp D.a D.b +
        (0 : k) • (B.comp D.a D.b - D.c) + (1 : k) • D.h = D.h
      simp

end OMA.P_mo_115508

open OMA.P_mo_115508 in
theorem OMA.solution : type_of% @OMA.S_mo_115508.main := by
  intro k hk
  refine ⟨chainValid, resolutionValid, ?_, ?_⟩
  · exact ⟨augmentation, splitting, fun _ => rfl, fun _ => rfl,
      HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, homRetract⟩
  · intro B hB
    exact ⟨extensionEquiv hB, fun _ => ⟨rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩⟩
