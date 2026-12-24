import OMAStatements.S_mo_109738

namespace Mo109738Proof

/-! ### Part A: Chain complexes and homology over `ZMod 2` -/

lemma zmod2_eq_zero_or_one (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · left; rfl
  · right; rfl

lemma zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  have h : ((1 : ZMod 2) + 1) • x = 0 := by
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rw [h2, zero_smul]
  rw [add_smul, one_smul] at h
  exact h

lemma zmod2_neg_eq {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) : -x = x :=
  neg_eq_iff_add_eq_zero.mpr (zmod2_add_self x)

lemma zmod2_sub_eq_add {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  rw [sub_eq_add_neg, zmod2_neg_eq]

lemma zmod2_eq_iff_add_eq_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x = y ↔ x + y = 0 := by
  rw [← zmod2_sub_eq_add, sub_eq_zero]

lemma zmod2_neg_one_pow_zsmul {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (k : ℕ) (x : M) : ((-1 : ℤ) ^ k) • x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_smul, neg_one_zsmul, zmod2_neg_eq, ih]

/-- A non-negatively graded chain complex of `ZMod 2`-vector spaces. -/
structure Z2Complex where
  C : ℕ → Type
  [instGrp : ∀ n, AddCommGroup (C n)]
  [instMod : ∀ n, Module (ZMod 2) (C n)]
  d : ∀ n, C (n + 1) →ₗ[ZMod 2] C n
  d_comp_d : ∀ n (x : C (n + 2)), d n (d (n + 1) x) = 0

instance (K : Z2Complex) (n : ℕ) : AddCommGroup (K.C n) := K.instGrp n
instance (K : Z2Complex) (n : ℕ) : Module (ZMod 2) (K.C n) := K.instMod n

/-- Chain map between `Z2Complex`es. -/
structure Z2ChainMap (K L : Z2Complex) where
  f : ∀ n, K.C n →ₗ[ZMod 2] L.C n
  comm : ∀ n (x : K.C (n + 1)), f n (K.d n x) = L.d n (f (n + 1) x)

def Z2ChainMap.id (K : Z2Complex) : Z2ChainMap K K where
  f _ := LinearMap.id
  comm _ _ := rfl

def Z2ChainMap.comp {K L M : Z2Complex} (g : Z2ChainMap L M) (f : Z2ChainMap K L) :
    Z2ChainMap K M where
  f n := (g.f n).comp (f.f n)
  comm n x := by simp [f.comm, g.comm]

/-- Submodule of `n`-cycles in `K`. -/
def Z2Complex.cycles (K : Z2Complex) : ∀ n, Submodule (ZMod 2) (K.C n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (K.d n)

lemma Z2Complex.mem_cycles_zero (K : Z2Complex) (x : K.C 0) : x ∈ K.cycles 0 := trivial

lemma Z2Complex.d_mem_cycles (K : Z2Complex) (n : ℕ) (x : K.C (n + 1)) :
    K.d n x ∈ K.cycles n := by
  cases n with
  | zero => exact K.mem_cycles_zero _
  | succ m => exact K.d_comp_d m x

/-- Boundary map landing in the submodule of cycles. -/
def Z2Complex.dToCycles (K : Z2Complex) (n : ℕ) : K.C (n + 1) →ₗ[ZMod 2] K.cycles n where
  toFun x := ⟨K.d n x, K.d_mem_cycles n x⟩
  map_add' x y := Subtype.ext ((K.d n).map_add x y)
  map_smul' r x := Subtype.ext ((K.d n).map_smul r x)

/-- Submodule of `n`-boundaries inside `n`-cycles. -/
def Z2Complex.bdySub (K : Z2Complex) (n : ℕ) : Submodule (ZMod 2) (K.cycles n) :=
  LinearMap.range (K.dToCycles n)

/-- Homology of `K` in degree `n`. -/
abbrev Z2Homology (K : Z2Complex) (n : ℕ) : Type :=
  (K.cycles n) ⧸ (K.bdySub n)

/-- Class of a cycle in homology. -/
def Z2Homology.mk {K : Z2Complex} {n : ℕ} (x : K.C n) (hx : x ∈ K.cycles n) : Z2Homology K n :=
  Submodule.Quotient.mk ⟨x, hx⟩

lemma Z2Homology.mk_surjective (K : Z2Complex) (n : ℕ) (z : Z2Homology K n) :
    ∃ (x : K.C n) (hx : x ∈ K.cycles n), Z2Homology.mk x hx = z := by
  rcases Submodule.Quotient.mk_surjective _ z with ⟨⟨x, hx⟩, rfl⟩
  exact ⟨x, hx, rfl⟩

lemma Z2Homology.mk_eq_zero_iff {K : Z2Complex} {n : ℕ} (x : K.C n) (hx : x ∈ K.cycles n) :
    Z2Homology.mk x hx = 0 ↔ ∃ y : K.C (n + 1), K.d n y = x := by
  change (Submodule.Quotient.mk ⟨x, hx⟩ : Z2Homology K n) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Z2Complex.bdySub, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩

lemma Z2Homology.mk_eq_iff {K : Z2Complex} {n : ℕ} (x y : K.C n)
    (hx : x ∈ K.cycles n) (hy : y ∈ K.cycles n) :
    Z2Homology.mk x hx = Z2Homology.mk y hy ↔ ∃ z : K.C (n + 1), K.d n z = x + y := by
  rw [zmod2_eq_iff_add_eq_zero]
  have hadd : Z2Homology.mk x hx + Z2Homology.mk y hy =
      Z2Homology.mk (x + y) ((K.cycles n).add_mem hx hy) := rfl
  rw [hadd, Z2Homology.mk_eq_zero_iff]

lemma Z2ChainMap.map_mem_cycles {K L : Z2Complex} (φ : Z2ChainMap K L) (n : ℕ)
    {x : K.C n} (hx : x ∈ K.cycles n) : φ.f n x ∈ L.cycles n := by
  cases n with
  | zero => exact L.mem_cycles_zero _
  | succ m =>
    show L.d m (φ.f (m + 1) x) = 0
    rw [← φ.comm m x, hx, map_zero]

/-- Induced map on cycles. -/
def Z2ChainMap.mapCycles {K L : Z2Complex} (φ : Z2ChainMap K L) (n : ℕ) :
    K.cycles n →ₗ[ZMod 2] L.cycles n where
  toFun x := ⟨φ.f n x.1, φ.map_mem_cycles n x.2⟩
  map_add' x y := Subtype.ext ((φ.f n).map_add x.1 y.1)
  map_smul' r x := Subtype.ext ((φ.f n).map_smul r x.1)

/-- Induced map on homology. -/
def Z2ChainMap.mapH {K L : Z2Complex} (φ : Z2ChainMap K L) (n : ℕ) :
    Z2Homology K n →ₗ[ZMod 2] Z2Homology L n :=
  Submodule.mapQ (K.bdySub n) (L.bdySub n) (φ.mapCycles n) (by
    rintro _ ⟨y, rfl⟩
    refine ⟨φ.f (n + 1) y, Subtype.ext ?_⟩
    exact (φ.comm n y).symm)

lemma Z2ChainMap.mapH_mk {K L : Z2Complex} (φ : Z2ChainMap K L) (n : ℕ)
    (x : K.C n) (hx : x ∈ K.cycles n) :
    φ.mapH n (Z2Homology.mk x hx) = Z2Homology.mk (φ.f n x) (φ.map_mem_cycles n hx) := rfl

lemma Z2ChainMap.mapH_id (K : Z2Complex) (n : ℕ) :
    (Z2ChainMap.id K).mapH n = LinearMap.id := by
  apply LinearMap.ext
  intro z
  rcases Z2Homology.mk_surjective K n z with ⟨x, hx, rfl⟩
  rfl

lemma Z2ChainMap.mapH_comp {K L M : Z2Complex} (g : Z2ChainMap L M) (f : Z2ChainMap K L) (n : ℕ) :
    (g.comp f).mapH n = (g.mapH n).comp (f.mapH n) := by
  apply LinearMap.ext
  intro z
  rcases Z2Homology.mk_surjective K n z with ⟨x, hx, rfl⟩
  rfl

/-- Chain homotopy between `φ` and `ψ` over `ZMod 2` implies equal maps on homology. -/
lemma Z2ChainMap.mapH_eq_of_homotopy {K L : Z2Complex} (φ ψ : Z2ChainMap K L)
    (h : ∀ n, K.C n →ₗ[ZMod 2] L.C (n + 1))
    (h0 : ∀ x : K.C 0, φ.f 0 x + ψ.f 0 x = L.d 0 (h 0 x))
    (hsucc : ∀ n (x : K.C (n + 1)),
      φ.f (n + 1) x + ψ.f (n + 1) x = L.d (n + 1) (h (n + 1) x) + h n (K.d n x))
    (n : ℕ) : φ.mapH n = ψ.mapH n := by
  apply LinearMap.ext
  intro z
  rcases Z2Homology.mk_surjective K n z with ⟨x, hx, rfl⟩
  rw [Z2ChainMap.mapH_mk, Z2ChainMap.mapH_mk, Z2Homology.mk_eq_iff]
  cases n with
  | zero => exact ⟨h 0 x, (h0 x).symm⟩
  | succ m =>
    refine ⟨h (m + 1) x, ?_⟩
    have hx0 : K.d m x = 0 := hx
    have := hsucc m x
    rw [hx0, map_zero, add_zero] at this
    exact this.symm

/-- Subcomplex of a `Z2Complex`. -/
structure Z2Subcomplex (K : Z2Complex) where
  sub : ∀ n, Submodule (ZMod 2) (K.C n)
  d_mem : ∀ n {x : K.C (n + 1)}, x ∈ sub (n + 1) → K.d n x ∈ sub n

/-- Quotient complex `K / S`. -/
def Z2QuotComplex {K : Z2Complex} (S : Z2Subcomplex K) : Z2Complex where
  C n := K.C n ⧸ S.sub n
  d n := Submodule.mapQ (S.sub (n + 1)) (S.sub n) (K.d n) (fun _ hx => S.d_mem n hx)
  d_comp_d n x := by
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      change Submodule.Quotient.mk (K.d n (K.d (n + 1) x)) = 0
      rw [K.d_comp_d n x, Submodule.Quotient.mk_zero]

/-- Typed quotient constructor into `(Z2QuotComplex S).C n`. -/
def Z2Quot.mk {K : Z2Complex} (S : Z2Subcomplex K) {n : ℕ} (x : K.C n) :
    (Z2QuotComplex S).C n :=
  Submodule.Quotient.mk x

/-- Representative of a quotient chain in `K.C n`. -/
noncomputable def Z2Quot.out {K : Z2Complex} (S : Z2Subcomplex K) {n : ℕ}
    (q : (Z2QuotComplex S).C n) : K.C n :=
  Quotient.out (q : K.C n ⧸ S.sub n)

lemma Z2Quot.mk_out {K : Z2Complex} (S : Z2Subcomplex K) {n : ℕ}
    (q : (Z2QuotComplex S).C n) : Z2Quot.mk S (Z2Quot.out S q) = q :=
  Quotient.out_eq (q : K.C n ⧸ S.sub n)

lemma Z2Quot.mk_surjective {K : Z2Complex} (S : Z2Subcomplex K) (n : ℕ)
    (q : (Z2QuotComplex S).C n) : ∃ x : K.C n, Z2Quot.mk S x = q :=
  Submodule.Quotient.mk_surjective (S.sub n) q

lemma Z2Quot.mk_add {K : Z2Complex} (S : Z2Subcomplex K) {n : ℕ} (x y : K.C n) :
    Z2Quot.mk S (x + y) = Z2Quot.mk S x + Z2Quot.mk S y := rfl

lemma Z2Quot.mk_zero {K : Z2Complex} (S : Z2Subcomplex K) {n : ℕ} :
    Z2Quot.mk S (0 : K.C n) = 0 := rfl

lemma Z2Quot.d_mk {K : Z2Complex} (S : Z2Subcomplex K) {n : ℕ} (x : K.C (n + 1)) :
    (Z2QuotComplex S).d n (Z2Quot.mk S x) = Z2Quot.mk S (K.d n x) := rfl

lemma Z2Quot.mk_eq_iff {K : Z2Complex} (S : Z2Subcomplex K) (n : ℕ) (x y : K.C n) :
    Z2Quot.mk S x = Z2Quot.mk S y ↔ x + y ∈ S.sub n := by
  change (Submodule.Quotient.mk x : K.C n ⧸ S.sub n) = Submodule.Quotient.mk y ↔ _
  rw [Submodule.Quotient.eq, zmod2_sub_eq_add]

lemma Z2Quot.mk_eq_zero_iff {K : Z2Complex} (S : Z2Subcomplex K) (n : ℕ) (x : K.C n) :
    Z2Quot.mk S x = 0 ↔ x ∈ S.sub n :=
  Submodule.Quotient.mk_eq_zero (S.sub n)

/-- Quotient projection `K → K / S`. -/
def Z2QuotProj {K : Z2Complex} (S : Z2Subcomplex K) : Z2ChainMap K (Z2QuotComplex S) where
  f n := (S.sub n).mkQ
  comm _ _ := rfl

lemma Z2QuotProj_apply {K : Z2Complex} (S : Z2Subcomplex K) (n : ℕ) (x : K.C n) :
    (Z2QuotProj S).f n x = Z2Quot.mk S x := rfl

/-- Induced map on quotient complexes from a chain map sending `S` into `T`. -/
def Z2ChainMap.mapQuot {K L : Z2Complex} {S : Z2Subcomplex K} {T : Z2Subcomplex L}
    (φ : Z2ChainMap K L) (hST : ∀ n {x}, x ∈ S.sub n → φ.f n x ∈ T.sub n) :
    Z2ChainMap (Z2QuotComplex S) (Z2QuotComplex T) where
  f n := Submodule.mapQ (S.sub n) (T.sub n) (φ.f n) (fun _ hx => hST n hx)
  comm n x := by
    rcases Z2Quot.mk_surjective S (n + 1) x with ⟨x, rfl⟩
    change Z2Quot.mk T (φ.f n (K.d n x)) = Z2Quot.mk T (L.d n (φ.f (n + 1) x))
    rw [φ.comm n x]

lemma Z2ChainMap.mapQuot_mk {K L : Z2Complex} {S : Z2Subcomplex K} {T : Z2Subcomplex L}
    (φ : Z2ChainMap K L) (hST : ∀ n {x}, x ∈ S.sub n → φ.f n x ∈ T.sub n) (n : ℕ) (x : K.C n) :
    (φ.mapQuot hST).f n (Z2Quot.mk S x) = Z2Quot.mk T (φ.f n x) := rfl

/-- Image subcomplex of a chain map `ι : A → X`. -/
def Z2ChainMap.rangeSub {A X : Z2Complex} (ι : Z2ChainMap A X) : Z2Subcomplex X where
  sub n := LinearMap.range (ι.f n)
  d_mem n := by
    rintro _ ⟨a, rfl⟩
    exact ⟨A.d n a, ι.comm n a⟩

lemma Z2Connecting_cycle_aux {A X : Z2Complex} (ι : Z2ChainMap A X)
    (hinj : ∀ n, Function.Injective (ι.f n)) (n : ℕ) (x : X.C (n + 1)) (a : A.C n)
    (ha : ι.f n a = X.d n x) : a ∈ A.cycles n := by
  cases n with
  | zero => exact A.mem_cycles_zero a
  | succ m =>
    apply hinj m
    rw [map_zero, ι.comm m a, ha, X.d_comp_d m x]

/-- Connecting homomorphism `∂ : H_{n+1}(X / range ι) → H_n(A)` for an injective chain map `ι`. -/
noncomputable def Z2Connecting {A X : Z2Complex} (ι : Z2ChainMap A X)
    (hinj : ∀ n, Function.Injective (ι.f n)) (n : ℕ) :
    Z2Homology (Z2QuotComplex ι.rangeSub) (n + 1) →ₗ[ZMod 2] Z2Homology A n :=
  let hdxOf : ∀ (z : (Z2QuotComplex ι.rangeSub).cycles (n + 1)),
      X.d n (Z2Quot.out ι.rangeSub z.1) ∈ ι.rangeSub.sub n := fun z => by
    have hz : (Z2QuotComplex ι.rangeSub).d n z.1 = 0 := z.2
    rw [← Z2Quot.mk_out ι.rangeSub z.1, Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz
    exact hz
  let liftVal : (Z2QuotComplex ι.rangeSub).cycles (n + 1) → A.C n := fun z =>
    Classical.choose (hdxOf z)
  have hliftVal : ∀ z, ι.f n (liftVal z) = X.d n (Z2Quot.out ι.rangeSub z.1) := fun z =>
    Classical.choose_spec (hdxOf z)
  have hliftCyc : ∀ z, liftVal z ∈ A.cycles n := fun z =>
    Z2Connecting_cycle_aux ι hinj n _ _ (hliftVal z)
  have hwell : ∀ (z : (Z2QuotComplex ι.rangeSub).cycles (n + 1)) (x : X.C (n + 1)) (a : A.C n)
      (hx : Z2Quot.mk ι.rangeSub x = z.1) (ha : ι.f n a = X.d n x),
      Z2Homology.mk (liftVal z) (hliftCyc z) =
        Z2Homology.mk a (Z2Connecting_cycle_aux ι hinj n x a ha) := by
    intro z x a hx ha
    rw [Z2Homology.mk_eq_iff]
    have hdiff : Z2Quot.out ι.rangeSub z.1 + x ∈ ι.rangeSub.sub (n + 1) := by
      rw [← Z2Quot.mk_eq_iff ι.rangeSub (n + 1)]
      exact (Z2Quot.mk_out ι.rangeSub z.1).trans hx.symm
    rcases hdiff with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    apply hinj n
    rw [ι.comm n b, hb, map_add, map_add, hliftVal z, ha]
  let toH : (Z2QuotComplex ι.rangeSub).cycles (n + 1) →ₗ[ZMod 2] Z2Homology A n :=
    { toFun := fun z => Z2Homology.mk (liftVal z) (hliftCyc z)
      map_add' := fun z1 z2 => by
        rcases Z2Quot.mk_surjective ι.rangeSub (n + 1) z1.1 with ⟨x1, hx1⟩
        rcases Z2Quot.mk_surjective ι.rangeSub (n + 1) z2.1 with ⟨x2, hx2⟩
        have h1 : X.d n x1 ∈ ι.rangeSub.sub n := by
          have hz : (Z2QuotComplex ι.rangeSub).d n z1.1 = 0 := z1.2
          rw [← hx1, Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz
          exact hz
        have h2 : X.d n x2 ∈ ι.rangeSub.sub n := by
          have hz : (Z2QuotComplex ι.rangeSub).d n z2.1 = 0 := z2.2
          rw [← hx2, Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz
          exact hz
        rcases h1 with ⟨a1, ha1⟩
        rcases h2 with ⟨a2, ha2⟩
        have h12 : Z2Quot.mk ι.rangeSub (x1 + x2) = (z1 + z2).1 := by
          rw [Z2Quot.mk_add, hx1, hx2]; rfl
        have ha12 : ι.f n (a1 + a2) = X.d n (x1 + x2) := by rw [map_add, map_add, ha1, ha2]
        rw [hwell (z1 + z2) (x1 + x2) (a1 + a2) h12 ha12,
          hwell z1 x1 a1 hx1 ha1, hwell z2 x2 a2 hx2 ha2]
        rfl
      map_smul' := fun r z => by
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          rw [hwell 0 0 0 rfl (by simp)]
          rfl
        · simp }
  Submodule.liftQ ((Z2QuotComplex ι.rangeSub).bdySub (n + 1)) toH (by
    rintro z ⟨y, rfl⟩
    rcases Z2Quot.mk_surjective ι.rangeSub (n + 2) y with ⟨x, hx⟩
    have hzx : Z2Quot.mk ι.rangeSub (X.d (n + 1) x) =
        ((Z2QuotComplex ι.rangeSub).dToCycles (n + 1) y).1 := by
      change Z2Quot.mk ι.rangeSub (X.d (n + 1) x) = (Z2QuotComplex ι.rangeSub).d (n + 1) y
      rw [← hx, Z2Quot.d_mk]
    have ha0 : ι.f n 0 = X.d n (X.d (n + 1) x) := by rw [map_zero, X.d_comp_d n x]
    show Z2Homology.mk (liftVal _) (hliftCyc _) = 0
    rw [hwell _ (X.d (n + 1) x) 0 hzx ha0]
    rfl)

lemma Z2Connecting_spec {A X : Z2Complex} (ι : Z2ChainMap A X)
    (hinj : ∀ n, Function.Injective (ι.f n)) (n : ℕ)
    (x : X.C (n + 1)) (a : A.C n) (ha : ι.f n a = X.d n x)
    (hx : Z2Quot.mk ι.rangeSub x ∈ (Z2QuotComplex ι.rangeSub).cycles (n + 1))
    (ha_cyc : a ∈ A.cycles n) :
    Z2Connecting ι hinj n (Z2Homology.mk (Z2Quot.mk ι.rangeSub x) hx) =
      Z2Homology.mk a ha_cyc := by
  classical
  change Z2Homology.mk _ _ = Z2Homology.mk a ha_cyc
  rw [Z2Homology.mk_eq_iff]
  have hdiff : Z2Quot.out ι.rangeSub (Z2Quot.mk ι.rangeSub x) + x ∈ ι.rangeSub.sub (n + 1) := by
    rw [← Z2Quot.mk_eq_iff ι.rangeSub (n + 1)]
    exact Z2Quot.mk_out ι.rangeSub _
  rcases hdiff with ⟨b, hb⟩
  refine ⟨b, ?_⟩
  apply hinj n
  have hdx0 : X.d n (Z2Quot.out ι.rangeSub (Z2Quot.mk ι.rangeSub x)) ∈ ι.rangeSub.sub n := by
    have hz : (Z2QuotComplex ι.rangeSub).d n (Z2Quot.mk ι.rangeSub x) = 0 := hx
    rw [← Z2Quot.mk_out ι.rangeSub (Z2Quot.mk ι.rangeSub x), Z2Quot.d_mk,
      Z2Quot.mk_eq_zero_iff] at hz
    exact hz
  have ha0 : ι.f n (Classical.choose hdx0) =
      X.d n (Z2Quot.out ι.rangeSub (Z2Quot.mk ι.rangeSub x)) := Classical.choose_spec hdx0
  rw [ι.comm n b, hb, map_add, map_add, ha0, ha]

lemma Z2Connecting_natural {A X B Y : Z2Complex}
    (ιA : Z2ChainMap A X) (hinjA : ∀ n, Function.Injective (ιA.f n))
    (ιB : Z2ChainMap B Y) (hinjB : ∀ n, Function.Injective (ιB.f n))
    (φA : Z2ChainMap A B) (φX : Z2ChainMap X Y)
    (hsq : ∀ n a, φX.f n (ιA.f n a) = ιB.f n (φA.f n a)) (n : ℕ) :
    (φA.mapH n).comp (Z2Connecting ιA hinjA n) =
      (Z2Connecting ιB hinjB n).comp
        ((φX.mapQuot (S := ιA.rangeSub) (T := ιB.rangeSub) (by
          rintro m _ ⟨a, rfl⟩; exact ⟨φA.f m a, (hsq m a).symm⟩)).mapH (n + 1)) := by
  let hST : ∀ m {x : X.C m}, x ∈ ιA.rangeSub.sub m → φX.f m x ∈ ιB.rangeSub.sub m := by
    rintro m _ ⟨a, rfl⟩; exact ⟨φA.f m a, (hsq m a).symm⟩
  apply LinearMap.ext
  intro z
  rcases Z2Homology.mk_surjective _ (n + 1) z with ⟨zq, hzq, rfl⟩
  rcases Z2Quot.mk_surjective ιA.rangeSub (n + 1) zq with ⟨x, rfl⟩
  have hdx : X.d n x ∈ ιA.rangeSub.sub n := by
    have hz : (Z2QuotComplex ιA.rangeSub).d n (Z2Quot.mk ιA.rangeSub x) = 0 := hzq
    rw [Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz
    exact hz
  rcases hdx with ⟨a, ha⟩
  have ha_cyc : a ∈ A.cycles n := Z2Connecting_cycle_aux ιA hinjA n x a ha
  simp only [LinearMap.comp_apply]
  rw [Z2Connecting_spec ιA hinjA n x a ha hzq ha_cyc, Z2ChainMap.mapH_mk, Z2ChainMap.mapH_mk]
  have hfa : ιB.f n (φA.f n a) = Y.d n (φX.f (n + 1) x) := by
    rw [← hsq n a, ha, φX.comm n x]
  exact (Z2Connecting_spec ιB hinjB n (φX.f (n + 1) x) (φA.f n a) hfa _ _).symm

/-- Exactness of the LES at `H_n(X)`. -/
lemma Z2LES_exact_at_X {A X : Z2Complex} (ι : Z2ChainMap A X)
    (hinj : ∀ n, Function.Injective (ι.f n)) (n : ℕ) (x : Z2Homology X n) :
    (Z2QuotProj ι.rangeSub).mapH n x = 0 ↔ ∃ a : Z2Homology A n, ι.mapH n a = x := by
  rcases Z2Homology.mk_surjective X n x with ⟨xc, hxc, rfl⟩
  constructor
  · intro h0
    rw [Z2ChainMap.mapH_mk, Z2Homology.mk_eq_zero_iff] at h0
    rcases h0 with ⟨yq, hyq⟩
    rcases Z2Quot.mk_surjective ι.rangeSub (n + 1) yq with ⟨y, rfl⟩
    rw [Z2Quot.d_mk, Z2QuotProj_apply, Z2Quot.mk_eq_iff] at hyq
    rcases hyq with ⟨a, ha⟩
    have ha_cyc : a ∈ A.cycles n := by
      cases n with
      | zero => exact A.mem_cycles_zero a
      | succ m =>
        apply hinj m
        rw [map_zero, ι.comm m a, ha, map_add, X.d_comp_d m y, hxc, add_zero]
    refine ⟨Z2Homology.mk a ha_cyc, ?_⟩
    rw [Z2ChainMap.mapH_mk, Z2Homology.mk_eq_iff]
    refine ⟨y, ?_⟩
    rw [ha, add_assoc, zmod2_add_self, add_zero]
  · rintro ⟨a, ha⟩
    rw [← ha]
    rcases Z2Homology.mk_surjective A n a with ⟨ac, hac, rfl⟩
    rw [Z2ChainMap.mapH_mk, Z2ChainMap.mapH_mk, Z2Homology.mk_eq_zero_iff]
    refine ⟨0, ?_⟩
    rw [map_zero, Z2QuotProj_apply]
    exact ((Z2Quot.mk_eq_zero_iff ι.rangeSub n _).mpr ⟨ac, rfl⟩).symm

/-- Exactness of the LES at `H_{n+1}(X / range ι)`. -/
lemma Z2LES_exact_at_XA {A X : Z2Complex} (ι : Z2ChainMap A X)
    (hinj : ∀ n, Function.Injective (ι.f n)) (n : ℕ)
    (z : Z2Homology (Z2QuotComplex ι.rangeSub) (n + 1)) :
    Z2Connecting ι hinj n z = 0 ↔
      ∃ y : Z2Homology X (n + 1), (Z2QuotProj ι.rangeSub).mapH (n + 1) y = z := by
  rcases Z2Homology.mk_surjective _ (n + 1) z with ⟨zq, hzq, rfl⟩
  rcases Z2Quot.mk_surjective ι.rangeSub (n + 1) zq with ⟨x, rfl⟩
  have hdx : X.d n x ∈ ι.rangeSub.sub n := by
    have hz : (Z2QuotComplex ι.rangeSub).d n (Z2Quot.mk ι.rangeSub x) = 0 := hzq
    rw [Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz
    exact hz
  rcases hdx with ⟨a, ha⟩
  have ha_cyc : a ∈ A.cycles n := Z2Connecting_cycle_aux ι hinj n x a ha
  rw [Z2Connecting_spec ι hinj n x a ha hzq ha_cyc]
  constructor
  · intro h0
    rw [Z2Homology.mk_eq_zero_iff] at h0
    rcases h0 with ⟨b, hb⟩
    have hy_cyc : x + ι.f (n + 1) b ∈ X.cycles (n + 1) := by
      show X.d n (x + ι.f (n + 1) b) = 0
      rw [map_add, ← ι.comm n b, hb, ha, zmod2_add_self]
    refine ⟨Z2Homology.mk (x + ι.f (n + 1) b) hy_cyc, ?_⟩
    rw [Z2ChainMap.mapH_mk, Z2Homology.mk_eq_iff]
    refine ⟨0, ?_⟩
    rw [map_zero, Z2QuotProj_apply, ← Z2Quot.mk_add]
    symm
    rw [Z2Quot.mk_eq_zero_iff]
    have : x + ι.f (n + 1) b + x = ι.f (n + 1) b := by
      rw [add_comm x (ι.f (n + 1) b), add_assoc, zmod2_add_self, add_zero]
    rw [this]
    exact ⟨b, rfl⟩
  · rintro ⟨y, hy⟩
    rcases Z2Homology.mk_surjective X (n + 1) y with ⟨yc, hyc, rfl⟩
    rw [Z2ChainMap.mapH_mk, Z2Homology.mk_eq_iff] at hy
    rcases hy with ⟨wq, hwq⟩
    rcases Z2Quot.mk_surjective ι.rangeSub (n + 2) wq with ⟨w, rfl⟩
    rw [Z2Quot.d_mk, Z2QuotProj_apply, ← Z2Quot.mk_add, Z2Quot.mk_eq_iff] at hwq
    rcases hwq with ⟨b, hb⟩
    rw [Z2Homology.mk_eq_zero_iff]
    refine ⟨b, ?_⟩
    apply hinj n
    have hy0 : X.d n yc = 0 := hyc
    rw [ι.comm n b, hb, map_add, map_add, X.d_comp_d n w, hy0, zero_add, zero_add, ha]

/-- Surjectivity of `H_0(X) → H_0(X / range ι)`. -/
lemma Z2LES_surj_zero {A X : Z2Complex} (ι : Z2ChainMap A X)
    (z : Z2Homology (Z2QuotComplex ι.rangeSub) 0) :
    ∃ y : Z2Homology X 0, (Z2QuotProj ι.rangeSub).mapH 0 y = z := by
  rcases Z2Homology.mk_surjective _ 0 z with ⟨zq, hzq, rfl⟩
  rcases Z2Quot.mk_surjective ι.rangeSub 0 zq with ⟨x, rfl⟩
  refine ⟨Z2Homology.mk x (X.mem_cycles_zero x), ?_⟩
  rw [Z2ChainMap.mapH_mk]
  rfl

/-- Exactness of the LES at `H_n(A)`. -/
lemma Z2LES_exact_at_A {A X : Z2Complex} (ι : Z2ChainMap A X)
    (hinj : ∀ n, Function.Injective (ι.f n)) (n : ℕ) (a : Z2Homology A n) :
    ι.mapH n a = 0 ↔
      ∃ z : Z2Homology (Z2QuotComplex ι.rangeSub) (n + 1), Z2Connecting ι hinj n z = a := by
  rcases Z2Homology.mk_surjective A n a with ⟨ac, hac, rfl⟩
  constructor
  · intro h0
    rw [Z2ChainMap.mapH_mk, Z2Homology.mk_eq_zero_iff] at h0
    rcases h0 with ⟨x, hx⟩
    have hx_cyc : Z2Quot.mk ι.rangeSub x ∈ (Z2QuotComplex ι.rangeSub).cycles (n + 1) := by
      show (Z2QuotComplex ι.rangeSub).d n (Z2Quot.mk ι.rangeSub x) = 0
      rw [Z2Quot.d_mk, hx, Z2Quot.mk_eq_zero_iff]
      exact ⟨ac, rfl⟩
    refine ⟨Z2Homology.mk (Z2Quot.mk ι.rangeSub x) hx_cyc, ?_⟩
    exact Z2Connecting_spec ι hinj n x ac hx.symm hx_cyc hac
  · rintro ⟨z, hz⟩
    rw [← hz]
    rcases Z2Homology.mk_surjective _ (n + 1) z with ⟨zq, hzq, rfl⟩
    rcases Z2Quot.mk_surjective ι.rangeSub (n + 1) zq with ⟨x, rfl⟩
    have hdx : X.d n x ∈ ι.rangeSub.sub n := by
      have hz0 : (Z2QuotComplex ι.rangeSub).d n (Z2Quot.mk ι.rangeSub x) = 0 := hzq
      rw [Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz0
      exact hz0
    rcases hdx with ⟨a0, ha0⟩
    have ha0_cyc : a0 ∈ A.cycles n := Z2Connecting_cycle_aux ι hinj n x a0 ha0
    rw [Z2Connecting_spec ι hinj n x a0 ha0 hzq ha0_cyc, Z2ChainMap.mapH_mk,
      Z2Homology.mk_eq_zero_iff]
    exact ⟨x, ha0.symm⟩

/-- Direct sum of a family of `Z2Complex`es. -/
def Z2DirectSumComplex {ι : Type} [DecidableEq ι] (F : ι → Z2Complex) : Z2Complex where
  C n := DirectSum ι (fun i => (F i).C n)
  d n := DirectSum.lmap (fun i => (F i).d n)
  d_comp_d n x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      simp only [DirectSum.lmap_of, (F i).d_comp_d n y, map_zero]
    | add x y hx hy => simp [hx, hy]

/-- Canonical summand inclusion into a direct sum complex. -/
def Z2DirectSumIncl {ι : Type} [DecidableEq ι] (F : ι → Z2Complex) (i : ι) :
    Z2ChainMap (F i) (Z2DirectSumComplex F) where
  f n := DirectSum.lof (ZMod 2) ι (fun j => (F j).C n) i
  comm n x := by
    change DirectSum.of (fun j => (F j).C n) i ((F i).d n x) =
      DirectSum.lmap (fun j => (F j).d n) (DirectSum.of (fun j => (F j).C (n + 1)) i x)
    rw [DirectSum.lmap_of]

/-- View an element of `(Z2DirectSumComplex F).C k` as a `DirectSum`. -/
def Z2DS.toDS {ι : Type} [DecidableEq ι] {F : ι → Z2Complex} {k : ℕ}
    (x : (Z2DirectSumComplex F).C k) : DirectSum ι (fun j => (F j).C k) := x

/-- Homology commutes with arbitrary direct sums of `Z2Complex`es. -/
lemma Z2DirectSum_homology_bijective {ι : Type} [DecidableEq ι] (F : ι → Z2Complex) (n : ℕ) :
    Function.Bijective
      (DirectSum.toAddMonoid fun i : ι => ((Z2DirectSumIncl F i).mapH n).toAddMonoidHom) := by
  classical
  let Φ : DirectSum ι (fun i => Z2Homology (F i) n) →+ Z2Homology (Z2DirectSumComplex F) n :=
    DirectSum.toAddMonoid fun i => ((Z2DirectSumIncl F i).mapH n).toAddMonoidHom
  have hcomp_d : ∀ (k : ℕ) (x : (Z2DirectSumComplex F).C (k + 1)) (i : ι),
      Z2DS.toDS ((Z2DirectSumComplex F).d k x) i = (F i).d k (Z2DS.toDS x i) := by
    intro k x i
    change (DirectSum.lmap (fun l => (F l).d k) (Z2DS.toDS x)) i = (F i).d k ((Z2DS.toDS x) i)
    induction (Z2DS.toDS x) using DirectSum.induction_on with
    | zero => simp
    | of j y =>
      rw [DirectSum.lmap_of]
      by_cases hji : j = i
      · subst hji; simp
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji),
          map_zero]
    | add a b ha hb => simp [ha, hb]
  have hcomp_cyc : ∀ (x : (Z2DirectSumComplex F).C n) (hx : x ∈ (Z2DirectSumComplex F).cycles n)
      (i : ι), Z2DS.toDS x i ∈ (F i).cycles n := by
    intro x hx i
    cases n with
    | zero => exact (F i).mem_cycles_zero _
    | succ m =>
      show (F i).d m (Z2DS.toDS x i) = 0
      rw [← hcomp_d m x i]
      have hx0 : (Z2DirectSumComplex F).d m x = 0 := hx
      rw [hx0]
      change (0 : DirectSum ι (fun j => (F j).C m)) i = 0
      simp
  let Ψ_cyc : (Z2DirectSumComplex F).cycles n →+ DirectSum ι (fun i => Z2Homology (F i) n) :=
    { toFun := fun x =>
        ∑ i ∈ (Z2DS.toDS x.1).support, DirectSum.of (fun j => Z2Homology (F j) n) i
          (Z2Homology.mk (Z2DS.toDS x.1 i) (hcomp_cyc x.1 x.2 i))
      map_zero' := by
        change ∑ i ∈ (0 : DirectSum ι (fun j => (F j).C n)).support, _ = 0
        simp
      map_add' := fun x y => by
        let S : Finset ι := (Z2DS.toDS x.1).support ∪ (Z2DS.toDS y.1).support
        have hsum : ∀ (z : (Z2DirectSumComplex F).cycles n), (Z2DS.toDS z.1).support ⊆ S →
            ∑ i ∈ (Z2DS.toDS z.1).support, DirectSum.of (fun j => Z2Homology (F j) n) i
              (Z2Homology.mk (Z2DS.toDS z.1 i) (hcomp_cyc z.1 z.2 i)) =
            ∑ i ∈ S, DirectSum.of (fun j => Z2Homology (F j) n) i
              (Z2Homology.mk (Z2DS.toDS z.1 i) (hcomp_cyc z.1 z.2 i)) := by
          intro z hz
          apply Finset.sum_subset hz
          intro i _ hi
          have hzi : Z2DS.toDS z.1 i = 0 := DFinsupp.notMem_support_iff.mp hi
          have hmk0 : Z2Homology.mk (Z2DS.toDS z.1 i) (hcomp_cyc z.1 z.2 i) = 0 := by
            rw [Z2Homology.mk_eq_zero_iff]; exact ⟨0, by rw [map_zero, hzi]⟩
          rw [hmk0, map_zero]
        have hxy : (Z2DS.toDS (x + y).1).support ⊆ S := DFinsupp.support_add
        rw [hsum (x + y) hxy, hsum x Finset.subset_union_left, hsum y Finset.subset_union_right,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← map_add]
        rfl }
  have hΨ_bdy : ∀ y : (Z2DirectSumComplex F).C (n + 1),
      Ψ_cyc ((Z2DirectSumComplex F).dToCycles n y) = 0 := by
    intro y
    change ∑ i ∈ (Z2DS.toDS ((Z2DirectSumComplex F).d n y)).support,
      DirectSum.of (fun j => Z2Homology (F j) n) i
        (Z2Homology.mk (Z2DS.toDS ((Z2DirectSumComplex F).d n y) i) _) = 0
    apply Finset.sum_eq_zero
    intro i _
    have hmk0 : Z2Homology.mk (Z2DS.toDS ((Z2DirectSumComplex F).d n y) i)
        (hcomp_cyc _ ((Z2DirectSumComplex F).d_mem_cycles n y) i) = 0 := by
      rw [Z2Homology.mk_eq_zero_iff]
      exact ⟨Z2DS.toDS y i, (hcomp_d n y i).symm⟩
    rw [hmk0, map_zero]
  let Ψ : Z2Homology (Z2DirectSumComplex F) n →+ DirectSum ι (fun i => Z2Homology (F i) n) :=
    QuotientAddGroup.lift ((Z2DirectSumComplex F).bdySub n).toAddSubgroup Ψ_cyc (by
      rintro _ ⟨y, rfl⟩; exact hΨ_bdy y)
  have hleft : ∀ a, Ψ (Φ a) = a := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => simp
    | of i z =>
      rcases Z2Homology.mk_surjective (F i) n z with ⟨x, hx, rfl⟩
      have hΦ : Φ (DirectSum.of (fun j => Z2Homology (F j) n) i (Z2Homology.mk x hx)) =
          Z2Homology.mk (DirectSum.of (fun j => (F j).C n) i x)
            ((Z2DirectSumIncl F i).map_mem_cycles n hx) := by
        simp only [Φ, DirectSum.toAddMonoid_of]; rfl
      rw [hΦ]
      change ∑ j ∈ (DirectSum.of (fun l => (F l).C n) i x).support,
        DirectSum.of (fun l => Z2Homology (F l) n) j _ = _
      by_cases hx0 : x = 0
      · have hsupp : (DirectSum.of (fun l => (F l).C n) i x).support = ∅ := by
          rw [hx0, map_zero]; exact DFinsupp.support_zero
        rw [hsupp, Finset.sum_empty]
        have hmk0 : Z2Homology.mk x hx = 0 := by
          rw [Z2Homology.mk_eq_zero_iff]; exact ⟨0, by rw [map_zero, hx0]⟩
        rw [hmk0, map_zero]
      · have hsupp : (DirectSum.of (fun l => (F l).C n) i x).support = {i} := by
          change (DFinsupp.single (β := fun l => (F l).C n) i x).support = {i}
          exact DFinsupp.support_single hx0
        rw [hsupp, Finset.sum_singleton]
        congr 1
        rw [Z2Homology.mk_eq_iff]
        refine ⟨0, ?_⟩
        rw [map_zero]
        have hci : Z2DS.toDS
            (DirectSum.of (fun l => (F l).C n) i x : (Z2DirectSumComplex F).C n) i = x := by
          change (DirectSum.of (fun l => (F l).C n) i x) i = x
          simp
        rw [hci, zmod2_add_self]
    | add a b ha hb => simp [map_add, ha, hb]
  have hright : ∀ z, Φ (Ψ z) = z := by
    intro z
    rcases Z2Homology.mk_surjective (Z2DirectSumComplex F) n z with ⟨x, hx, rfl⟩
    change Φ (∑ i ∈ (Z2DS.toDS x).support, DirectSum.of (fun j => Z2Homology (F j) n) i
      (Z2Homology.mk (Z2DS.toDS x i) (hcomp_cyc x hx i))) = Z2Homology.mk x hx
    rw [map_sum]
    have hterm : ∀ i ∈ (Z2DS.toDS x).support,
        Φ (DirectSum.of (fun j => Z2Homology (F j) n) i
          (Z2Homology.mk (Z2DS.toDS x i) (hcomp_cyc x hx i))) =
        Z2Homology.mk ((Z2DirectSumIncl F i).f n (Z2DS.toDS x i))
          ((Z2DirectSumIncl F i).map_mem_cycles n (hcomp_cyc x hx i)) := by
      intro i _
      simp only [Φ, DirectSum.toAddMonoid_of]; rfl
    rw [Finset.sum_congr rfl hterm]
    have hsum_mk : ∀ (s : Finset ι) (g : ∀ i, (F i).cycles n),
        ∑ i ∈ s, Z2Homology.mk ((Z2DirectSumIncl F i).f n (g i).1)
          ((Z2DirectSumIncl F i).map_mem_cycles n (g i).2) =
        Z2Homology.mk (K := Z2DirectSumComplex F) (n := n)
          (∑ i ∈ s, (Z2DirectSumIncl F i).f n (g i).1)
          (Submodule.sum_mem _ fun i _ => (Z2DirectSumIncl F i).map_mem_cycles n (g i).2) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih]
        change Z2Homology.mk ((Z2DirectSumIncl F a).f n (g a).1 +
            ∑ i ∈ s, (Z2DirectSumIncl F i).f n (g i).1) _ =
          Z2Homology.mk (∑ i ∈ insert a s, (Z2DirectSumIncl F i).f n (g i).1) _
        congr 1
        rw [Finset.sum_insert ha]
    rw [hsum_mk (Z2DS.toDS x).support (fun i => ⟨Z2DS.toDS x i, hcomp_cyc x hx i⟩)]
    congr 1
    exact DFinsupp.sum_single (f := Z2DS.toDS x)
  exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

/-- Abstract Excision Lemma: if `sd` is a chain map preserving `A` and `B` with a chain homotopy
`K` to `id` preserving `A` and `B`, and every chain eventually lands in `B` under iterates of `sd`,
then `(B / (A ∩ B)) → (X / A)` induces a bijection on homology in every degree. -/
lemma Z2Excision_bijective {X : Z2Complex} (A B : Z2Subcomplex X)
    (sd : Z2ChainMap X X)
    (hsdA : ∀ n {x}, x ∈ A.sub n → sd.f n x ∈ A.sub n)
    (hsdB : ∀ n {x}, x ∈ B.sub n → sd.f n x ∈ B.sub n)
    (K : ∀ n, X.C n →ₗ[ZMod 2] X.C (n + 1))
    (hKA : ∀ n {x}, x ∈ A.sub n → K n x ∈ A.sub (n + 1))
    (hKB : ∀ n {x}, x ∈ B.sub n → K n x ∈ B.sub (n + 1))
    (hK0 : ∀ x : X.C 0, sd.f 0 x + x = X.d 0 (K 0 x))
    (hKsucc : ∀ n (x : X.C (n + 1)),
      sd.f (n + 1) x + x = X.d (n + 1) (K (n + 1) x) + K n (X.d n x))
    (hsmall : ∀ n (x : X.C n), ∃ m : ℕ, (sd.f n)^[m] x ∈ B.sub n) :
    let BComplex : Z2Complex :=
      { C := fun n => B.sub n
        d := fun n =>
          { toFun := fun x => ⟨X.d n x.1, B.d_mem n x.2⟩
            map_add' := fun x y => Subtype.ext ((X.d n).map_add x.1 y.1)
            map_smul' := fun r x => Subtype.ext ((X.d n).map_smul r x.1) }
        d_comp_d := fun n x => Subtype.ext (X.d_comp_d n x.1) }
    let AinB : Z2Subcomplex BComplex :=
      { sub := fun n => (A.sub n).comap (B.sub n).subtype
        d_mem := fun n _ hx => A.d_mem n hx }
    let inclBX : Z2ChainMap BComplex X :=
      { f := fun n => (B.sub n).subtype
        comm := fun _ _ => rfl }
    let inclQuot : Z2ChainMap (Z2QuotComplex AinB) (Z2QuotComplex A) :=
      inclBX.mapQuot (fun _ _ hx => hx)
    ∀ n, Function.Bijective (inclQuot.mapH n) := by
  intro BComplex AinB inclBX inclQuot n
  let sdPow : ℕ → Z2ChainMap X X := fun m =>
    Nat.rec (Z2ChainMap.id X) (fun _ prev => sd.comp prev) m
  have hsdPow_eq : ∀ m k (x : X.C k), (sdPow m).f k x = (sd.f k)^[m] x := by
    intro m k x
    induction m with
    | zero => rfl
    | succ m ih =>
      show sd.f k ((sdPow m).f k x) = (sd.f k)^[m + 1] x
      rw [ih, Function.iterate_succ_apply']
  have hsdPow_A : ∀ m k {x}, x ∈ A.sub k → (sdPow m).f k x ∈ A.sub k := by
    intro m k x hx
    induction m with
    | zero => exact hx
    | succ m ih => exact hsdA k ih
  have hsdPow_B : ∀ m k {x}, x ∈ B.sub k → (sdPow m).f k x ∈ B.sub k := by
    intro m k x hx
    induction m with
    | zero => exact hx
    | succ m ih => exact hsdB k ih
  let KPow : ℕ → ∀ k, X.C k →ₗ[ZMod 2] X.C (k + 1) := fun m k =>
    ∑ j ∈ Finset.range m, (K k).comp ((sdPow j).f k)
  have hKPow_A : ∀ m k {x}, x ∈ A.sub k → KPow m k x ∈ A.sub (k + 1) := by
    intro m k x hx
    change (∑ j ∈ Finset.range m, (K k).comp ((sdPow j).f k)) x ∈ A.sub (k + 1)
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j _ => hKA k (hsdPow_A j k hx)
  have hKPow_B : ∀ m k {x}, x ∈ B.sub k → KPow m k x ∈ B.sub (k + 1) := by
    intro m k x hx
    change (∑ j ∈ Finset.range m, (K k).comp ((sdPow j).f k)) x ∈ B.sub (k + 1)
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun j _ => hKB k (hsdPow_B j k hx)
  have hKPow0 : ∀ m (x : X.C 0), (sdPow m).f 0 x + x = X.d 0 (KPow m 0 x) := by
    intro m x
    induction m with
    | zero =>
      simp [sdPow, KPow, Z2ChainMap.id, zmod2_add_self]
    | succ m ih =>
      have hsum : KPow (m + 1) 0 x = KPow m 0 x + K 0 ((sdPow m).f 0 x) := by
        change (∑ j ∈ Finset.range (m + 1), (K 0).comp ((sdPow j).f 0)) x = _
        rw [Finset.sum_range_succ, LinearMap.add_apply]; rfl
      rw [hsum, map_add, ← ih, ← hK0 ((sdPow m).f 0 x)]
      show sd.f 0 ((sdPow m).f 0 x) + x =
        ((sdPow m).f 0 x + x) + (sd.f 0 ((sdPow m).f 0 x) + (sdPow m).f 0 x)
      rw [add_comm (sd.f 0 ((sdPow m).f 0 x)) ((sdPow m).f 0 x), ← add_assoc,
        add_comm ((sdPow m).f 0 x) x, add_assoc x, zmod2_add_self, add_zero, add_comm]
  have hKPowSucc : ∀ m k (x : X.C (k + 1)),
      (sdPow m).f (k + 1) x + x = X.d (k + 1) (KPow m (k + 1) x) + KPow m k (X.d k x) := by
    intro m k x
    induction m with
    | zero =>
      simp [sdPow, KPow, Z2ChainMap.id, zmod2_add_self]
    | succ m ih =>
      have hsum1 : KPow (m + 1) (k + 1) x =
          KPow m (k + 1) x + K (k + 1) ((sdPow m).f (k + 1) x) := by
        change (∑ j ∈ Finset.range (m + 1), (K (k + 1)).comp ((sdPow j).f (k + 1))) x = _
        rw [Finset.sum_range_succ, LinearMap.add_apply]; rfl
      have hsum2 : KPow (m + 1) k (X.d k x) =
          KPow m k (X.d k x) + K k ((sdPow m).f k (X.d k x)) := by
        change (∑ j ∈ Finset.range (m + 1), (K k).comp ((sdPow j).f k)) (X.d k x) = _
        rw [Finset.sum_range_succ, LinearMap.add_apply]; rfl
      rw [hsum1, hsum2, map_add, (sdPow m).comm k x]
      have hstep := hKsucc k ((sdPow m).f (k + 1) x)
      calc (sdPow (m + 1)).f (k + 1) x + x
          = ((sdPow (m + 1)).f (k + 1) x + (sdPow m).f (k + 1) x) +
              ((sdPow m).f (k + 1) x + x) := by
            rw [add_assoc, ← add_assoc ((sdPow m).f (k + 1) x), zmod2_add_self, zero_add]
        _ = (X.d (k + 1) (K (k + 1) ((sdPow m).f (k + 1) x)) +
              K k (X.d k ((sdPow m).f (k + 1) x))) +
            (X.d (k + 1) (KPow m (k + 1) x) + KPow m k (X.d k x)) := by
            rw [← hstep, ← ih]; rfl
        _ = (X.d (k + 1) (KPow m (k + 1) x) + X.d (k + 1) (K (k + 1) ((sdPow m).f (k + 1) x))) +
            (KPow m k (X.d k x) + K k (X.d k ((sdPow m).f (k + 1) x))) := by
            abel
  constructor
  · intro z1 z2 hz
    rw [zmod2_eq_iff_add_eq_zero] at hz ⊢
    rw [← map_add] at hz
    generalize z1 + z2 = z at hz ⊢
    rcases Z2Homology.mk_surjective _ n z with ⟨zq, hzq, rfl⟩
    rcases Z2Quot.mk_surjective AinB n zq with ⟨b, rfl⟩
    rw [Z2ChainMap.mapH_mk, Z2Homology.mk_eq_zero_iff] at hz
    rcases hz with ⟨yq, hyq⟩
    rcases Z2Quot.mk_surjective A (n + 1) yq with ⟨y, rfl⟩
    rw [Z2Quot.d_mk, Z2ChainMap.mapQuot_mk, Z2Quot.mk_eq_iff] at hyq
    have hbyA : b.1 + X.d n y ∈ A.sub n := by rw [add_comm]; exact hyq
    rcases hsmall (n + 1) y with ⟨m, hm⟩
    rw [← hsdPow_eq m (n + 1) y] at hm
    have hwB : (sdPow m).f (n + 1) y + KPow m n b.1 ∈ B.sub (n + 1) :=
      (B.sub (n + 1)).add_mem hm (hKPow_B m n b.2)
    let w : BComplex.C (n + 1) := ⟨(sdPow m).f (n + 1) y + KPow m n b.1, hwB⟩
    rw [Z2Homology.mk_eq_zero_iff]
    refine ⟨Z2Quot.mk AinB w, ?_⟩
    rw [Z2Quot.d_mk, Z2Quot.mk_eq_iff AinB n]
    change X.d n ((sdPow m).f (n + 1) y + KPow m n b.1) + b.1 ∈ A.sub n
    rw [map_add, ← (sdPow m).comm n y]
    cases n with
    | zero =>
      have h0 := hKPow0 m b.1
      rw [← h0]
      have hrew : (sdPow m).f 0 (X.d 0 y) + ((sdPow m).f 0 b.1 + b.1) + b.1 =
          (sdPow m).f 0 (b.1 + X.d 0 y) := by
        rw [map_add, add_assoc, add_assoc, zmod2_add_self, add_zero, add_comm]
      rw [hrew]
      exact hsdPow_A m 0 hbyA
    | succ k =>
      have hdbA : X.d k b.1 ∈ A.sub k := by
        have hz0 : (Z2QuotComplex AinB).d k (Z2Quot.mk AinB b) = 0 := hzq
        rw [Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz0
        exact hz0
      have hk := hKPowSucc m k b.1
      have hdK : X.d (k + 1) (KPow m (k + 1) b.1) =
          (sdPow m).f (k + 1) b.1 + b.1 + KPow m k (X.d k b.1) := by
        have h1 := congrArg (· + KPow m k (X.d k b.1)) hk
        rw [add_assoc (X.d (k + 1) (KPow m (k + 1) b.1)), zmod2_add_self, add_zero] at h1
        exact h1.symm
      rw [hdK]
      have hrew : (sdPow m).f (k + 1) (X.d (k + 1) y) +
          ((sdPow m).f (k + 1) b.1 + b.1 + KPow m k (X.d k b.1)) + b.1 =
          (sdPow m).f (k + 1) (b.1 + X.d (k + 1) y) + KPow m k (X.d k b.1) := by
        rw [map_add]
        have : b.1 + b.1 = 0 := zmod2_add_self b.1
        calc (sdPow m).f (k + 1) (X.d (k + 1) y) +
              ((sdPow m).f (k + 1) b.1 + b.1 + KPow m k (X.d k b.1)) + b.1
            = ((sdPow m).f (k + 1) b.1 + (sdPow m).f (k + 1) (X.d (k + 1) y)) +
              KPow m k (X.d k b.1) + (b.1 + b.1) := by abel
          _ = ((sdPow m).f (k + 1) b.1 + (sdPow m).f (k + 1) (X.d (k + 1) y)) +
              KPow m k (X.d k b.1) := by rw [this, add_zero]
      rw [hrew]
      exact (A.sub (k + 1)).add_mem (hsdPow_A m (k + 1) hbyA) (hKPow_A m k hdbA)
  · intro z
    rcases Z2Homology.mk_surjective _ n z with ⟨zq, hzq, rfl⟩
    rcases Z2Quot.mk_surjective A n zq with ⟨x, rfl⟩
    rcases hsmall n x with ⟨m, hm⟩
    rw [← hsdPow_eq m n x] at hm
    let b : BComplex.C n := ⟨(sdPow m).f n x, hm⟩
    have hb_cyc : Z2Quot.mk AinB b ∈ (Z2QuotComplex AinB).cycles n := by
      cases n with
      | zero => exact (Z2QuotComplex AinB).mem_cycles_zero _
      | succ k =>
        show (Z2QuotComplex AinB).d k (Z2Quot.mk AinB b) = 0
        rw [Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff]
        change X.d k ((sdPow m).f (k + 1) x) ∈ A.sub k
        rw [← (sdPow m).comm k x]
        have hdxA : X.d k x ∈ A.sub k := by
          have hz0 : (Z2QuotComplex A).d k (Z2Quot.mk A x) = 0 := hzq
          rw [Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz0
          exact hz0
        exact hsdPow_A m k hdxA
    refine ⟨Z2Homology.mk (Z2Quot.mk AinB b) hb_cyc, ?_⟩
    rw [Z2ChainMap.mapH_mk, Z2Homology.mk_eq_iff]
    refine ⟨Z2Quot.mk A (KPow m n x), ?_⟩
    rw [Z2Quot.d_mk, Z2ChainMap.mapQuot_mk, ← Z2Quot.mk_add]
    cases n with
    | zero =>
      change Z2Quot.mk A (X.d 0 (KPow m 0 x)) = Z2Quot.mk A ((sdPow m).f 0 x + x)
      rw [← hKPow0 m x]
    | succ k =>
      have hdxA : X.d k x ∈ A.sub k := by
        have hz0 : (Z2QuotComplex A).d k (Z2Quot.mk A x) = 0 := hzq
        rw [Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz0
        exact hz0
      change Z2Quot.mk A (X.d (k + 1) (KPow m (k + 1) x)) =
        Z2Quot.mk A ((sdPow m).f (k + 1) x + x)
      rw [hKPowSucc m k x, Z2Quot.mk_add,
        (Z2Quot.mk_eq_zero_iff A (k + 1) _).mpr (hKPow_A m k hdxA), add_zero]


lemma finsupp_single_z2 {α : Type*} (v : α) (r : ZMod 2) :
    Finsupp.single v r = r • Finsupp.single v 1 := by
  simp [Finsupp.smul_single]

/-- A sum over a finset in a `ZMod 2`-module vanishes if there is an involution `τ` flipping a
predicate `P` and preserving the summand `G`. -/
lemma zmod2_sum_eq_zero_of_involution {α M : Type*}
    [AddCommGroup M] [Module (ZMod 2) M]
    (s : Finset α) (P : α → Prop) (τ : α → α) (G : α → M)
    (hmem : ∀ a ∈ s, τ a ∈ s)
    (hinv : ∀ a ∈ s, τ (τ a) = a)
    (hflip : ∀ a ∈ s, P a ↔ ¬ P (τ a))
    (hG : ∀ a ∈ s, G (τ a) = G a) :
    ∑ a ∈ s, G a = 0 := by
  classical
  let s1 := s.filter P
  let s2 := s.filter fun a => ¬ P a
  have hunion : s1 ∪ s2 = s := by
    ext a
    simp only [s1, s2, Finset.mem_union, Finset.mem_filter]
    by_cases h : P a <;> simp [h]
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [s1, s2, Finset.mem_filter] at ha1 ha2
    exact ha2.2 ha1.2
  have hbij : ∑ a ∈ s1, G a = ∑ b ∈ s2, G b := by
    refine Finset.sum_bij (fun a _ => τ a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [s1, s2, Finset.mem_filter] at ha ⊢
      exact ⟨hmem a ha.1, (hflip a ha.1).mp ha.2⟩
    · intro a1 ha1 a2 ha2 h
      simp only [s1, Finset.mem_filter] at ha1 ha2
      have := congrArg τ h
      rwa [hinv a1 ha1.1, hinv a2 ha2.1] at this
    · intro b hb
      simp only [s2, Finset.mem_filter] at hb
      refine ⟨τ b, ?_, hinv b hb.1⟩
      simp only [s1, Finset.mem_filter]
      refine ⟨hmem b hb.1, ?_⟩
      by_contra hnp
      exact hb.2 ((hflip (τ b) (hmem b hb.1)).mpr (by rw [hinv b hb.1]; exact hb.2) |> fun h =>
        False.elim (hnp h))
    · intro a ha
      simp only [s1, Finset.mem_filter] at ha
      exact (hG a ha.1).symm
  rw [← hunion, Finset.sum_union hdisj, ← hbij]
  exact zmod2_add_self _

/-- Standard `n`-simplex in `ℝ^(n+1)`. -/
abbrev Simplex (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

lemma Simplex.ext_coord {n : ℕ} {x y : Simplex n} (h : ∀ j : Fin (n + 1), x.1 j = y.1 j) :
    x = y :=
  Subtype.ext (funext h)

/-- The `i`-th standard vertex of `Simplex n`. -/
def stdVertex {n : ℕ} (i : Fin (n + 1)) : Simplex n :=
  ⟨fun j => if j = i then 1 else 0,
    by
      refine ⟨fun j => ?_, ?_⟩
      · dsimp only; split_ifs <;> norm_num
      · simp⟩

lemma stdVertex_apply {n : ℕ} (i j : Fin (n + 1)) :
    (stdVertex i).1 j = if j = i then 1 else 0 := rfl

/-- Affine map `Simplex m → Simplex n` determined by its vertex images. -/
def affMap {m n : ℕ} (v : Fin (m + 1) → Simplex n) : C(Simplex m, Simplex n) where
  toFun t :=
    ⟨fun j => ∑ i : Fin (m + 1), t.1 i * (v i).1 j,
      by
        refine ⟨fun j => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((v i).2.1 j), ?_⟩
        rw [Finset.sum_comm]
        have h1 : ∀ i : Fin (m + 1), ∑ j : Fin (n + 1), t.1 i * (v i).1 j = t.1 i := fun i => by
          rw [← Finset.mul_sum, (v i).2.2, mul_one]
        simp_rw [h1]
        exact t.2.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro j
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

lemma affMap_apply {m n : ℕ} (v : Fin (m + 1) → Simplex n) (t : Simplex m) (j : Fin (n + 1)) :
    (affMap v t).1 j = ∑ i : Fin (m + 1), t.1 i * (v i).1 j := rfl

lemma affMap_stdVertex {n : ℕ} :
    affMap (stdVertex (n := n)) = ContinuousMap.id (Simplex n) := by
  apply ContinuousMap.ext; intro t
  apply Simplex.ext_coord; intro j
  rw [affMap_apply]
  simp [stdVertex_apply]

lemma affMap_apply_stdVertex {m n : ℕ} (v : Fin (m + 1) → Simplex n) (k : Fin (m + 1)) :
    affMap v (stdVertex k) = v k := by
  apply Simplex.ext_coord; intro j
  rw [affMap_apply]
  simp [stdVertex_apply]

lemma affMap_comp {k m n : ℕ} (v : Fin (m + 1) → Simplex n) (w : Fin (k + 1) → Simplex m) :
    (affMap v).comp (affMap w) = affMap (fun r => affMap v (w r)) := by
  apply ContinuousMap.ext; intro t
  apply Simplex.ext_coord; intro j
  rw [ContinuousMap.comp_apply, affMap_apply, affMap_apply]
  simp_rw [affMap_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The `i`-th face inclusion `Simplex n → Simplex (n + 1)`. -/
def faceMap {n : ℕ} (i : Fin (n + 2)) : C(Simplex n, Simplex (n + 1)) :=
  affMap fun j => stdVertex (i.succAbove j)

lemma faceMap_apply_stdVertex {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    faceMap i (stdVertex j) = stdVertex (i.succAbove j) :=
  affMap_apply_stdVertex _ j

lemma affMap_comp_faceMap {m n : ℕ} (v : Fin (m + 2) → Simplex n) (i : Fin (m + 2)) :
    (affMap v).comp (faceMap i) = affMap (fun j => v (i.succAbove j)) := by
  rw [faceMap, affMap_comp]
  congr 1
  ext j
  rw [affMap_apply_stdVertex]

lemma succAbove_val {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (i.succAbove j).val = if j.val < i.val then j.val else j.val + 1 := by
  by_cases h : j.castSucc < i
  · have hlt : j.val < i.val := h
    rw [Fin.succAbove_of_castSucc_lt i j h, if_pos hlt]
    rfl
  · have hge : ¬ j.val < i.val := h
    rw [Fin.succAbove_of_le_castSucc i j (not_lt.mp h), if_neg hge]
    rfl

/-- Simplicial identity in `ZMod 2`: `∑_i ∑_j F (faceMap j ∘ faceMap i) = 0`. -/
lemma faceMap_comp_sum_zero {n : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (F : C(Simplex n, Simplex (n + 2)) → M) :
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 3), F ((faceMap j).comp (faceMap i)) = 0 := by
  rw [← Fintype.sum_prod_type']
  let P : Fin (n + 2) × Fin (n + 3) → Prop := fun p => p.1.val < p.2.val
  let τ : Fin (n + 2) × Fin (n + 3) → Fin (n + 2) × Fin (n + 3) := fun p =>
    if h : p.1.val < p.2.val then
      (⟨p.2.val - 1, by omega⟩, ⟨p.1.val, by omega⟩)
    else
      (⟨p.2.val, by omega⟩, ⟨p.1.val + 1, by omega⟩)
  refine zmod2_sum_eq_zero_of_involution Finset.univ P τ
    (fun p => F ((faceMap p.2).comp (faceMap p.1)))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro p _
    dsimp only [τ]
    split_ifs with h1 h2 h3
    · exfalso; dsimp at h2; omega
    · apply Prod.ext
      · apply Fin.ext; simp
      · apply Fin.ext; simp; omega
    · apply Prod.ext
      · apply Fin.ext; simp
      · apply Fin.ext; simp
    · exfalso; dsimp at h3; omega
  · intro p _
    dsimp only [P, τ]
    split_ifs with h1 <;> dsimp <;> omega
  · intro p _
    congr 1
    rw [faceMap, affMap_comp_faceMap, faceMap, affMap_comp_faceMap]
    congr 1
    funext k
    congr 1
    apply Fin.ext
    dsimp only [τ]
    split_ifs with h1
    · simp only [succAbove_val]
      split_ifs <;> omega
    · simp only [succAbove_val]
      split_ifs <;> omega

/-! #### Affine Prism Maps (for Homotopy Invariance) -/

/-- Vertex projection of the `j`-th prism simplex on `Δ^n × I`. -/
def prismVert {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.val ≤ j.val then ⟨k.val, by omega⟩ else ⟨k.val - 1, by omega⟩

lemma prismVert_val {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    (prismVert j k).val = if k.val ≤ j.val then k.val else k.val - 1 := by
  dsimp only [prismVert]
  split_ifs <;> rfl

/-- Time coordinate (`0` or `1`) of the `k`-th vertex in the `j`-th prism simplex. -/
def prismTime {n : ℕ} (j : Fin (n + 1)) (k : Fin (n + 2)) : ℝ :=
  if j.val < k.val then 1 else 0

/-- The `j`-th affine prism simplex `Δ^{n+1} → Δ^n × I`. -/
def prismMap (n : ℕ) (j : Fin (n + 1)) : C(Simplex (n + 1), Simplex n × Set.Icc (0 : ℝ) 1) where
  toFun t :=
    (affMap (fun k => stdVertex (prismVert j k)) t,
      ⟨∑ k : Fin (n + 2), t.1 k * prismTime j k,
        by
          constructor
          · refine Finset.sum_nonneg fun k _ => mul_nonneg (t.2.1 k) ?_
            dsimp only [prismTime]; split_ifs <;> norm_num
          · calc ∑ k : Fin (n + 2), t.1 k * prismTime j k
                ≤ ∑ k : Fin (n + 2), t.1 k * 1 := by
                  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (t.2.1 k)
                  dsimp only [prismTime]; split_ifs <;> norm_num
              _ = 1 := by simp [t.2.2]⟩)
  continuous_toFun := by
    refine (affMap _).continuous.prodMk ?_
    apply Continuous.subtype_mk
    apply continuous_finsetSum
    intro k _
    exact ((continuous_apply k).comp continuous_subtype_val).mul continuous_const

/-- Inclusion of `Δ^n` at time `0` into `Δ^n × I`. -/
def simplexTimeZero (n : ℕ) : C(Simplex n, Simplex n × Set.Icc (0 : ℝ) 1) :=
  ⟨fun t => (t, ⟨0, unitInterval.zero_mem⟩), continuous_id.prodMk continuous_const⟩

/-- Inclusion of `Δ^n` at time `1` into `Δ^n × I`. -/
def simplexTimeOne (n : ℕ) : C(Simplex n, Simplex n × Set.Icc (0 : ℝ) 1) :=
  ⟨fun t => (t, ⟨1, unitInterval.one_mem⟩), continuous_id.prodMk continuous_const⟩

lemma prismMap_comp_faceMap_eq {n : ℕ} (j1 j2 : Fin (n + 1)) (i1 i2 : Fin (n + 2))
    (hv : ∀ k : Fin (n + 1), prismVert j1 (i1.succAbove k) = prismVert j2 (i2.succAbove k))
    (ht : ∀ k : Fin (n + 1), prismTime j1 (i1.succAbove k) = prismTime j2 (i2.succAbove k)) :
    (prismMap n j1).comp (faceMap i1) = (prismMap n j2).comp (faceMap i2) := by
  apply ContinuousMap.ext; intro t
  apply Prod.ext
  · apply Simplex.ext_coord; intro r
    change ((affMap (fun k => stdVertex (prismVert j1 k))).comp (faceMap i1) t).1 r =
      ((affMap (fun k => stdVertex (prismVert j2 k))).comp (faceMap i2) t).1 r
    rw [affMap_comp_faceMap, affMap_comp_faceMap]
    simp_rw [hv]
  · apply Subtype.ext
    change ∑ k : Fin (n + 2), (faceMap i1 t).1 k * prismTime j1 k =
      ∑ k : Fin (n + 2), (faceMap i2 t).1 k * prismTime j2 k
    have hsum : ∀ (j : Fin (n + 1)) (i : Fin (n + 2)),
        ∑ k : Fin (n + 2), (faceMap i t).1 k * prismTime j k =
          ∑ m : Fin (n + 1), t.1 m * prismTime j (i.succAbove m) := fun j i => by
      simp_rw [faceMap, affMap_apply, stdVertex_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp
    rw [hsum j1 i1, hsum j2 i2]
    simp_rw [ht]

lemma prismMap_zero_zero (n : ℕ) :
    (prismMap n 0).comp (faceMap 0) = simplexTimeOne n := by
  apply ContinuousMap.ext; intro t
  apply Prod.ext
  · apply Simplex.ext_coord; intro r
    change ((affMap (fun k => stdVertex (prismVert 0 k))).comp (faceMap 0) t).1 r = t.1 r
    rw [affMap_comp_faceMap]
    have hv : (fun k : Fin (n + 1) => stdVertex (prismVert 0 ((0 : Fin (n + 2)).succAbove k))) =
        stdVertex := by
      funext k
      apply congrArg stdVertex
      apply Fin.ext
      rw [prismVert_val, succAbove_val]
      simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
      rw [if_neg (by omega), Nat.add_sub_cancel]
    rw [hv, affMap_stdVertex]; rfl
  · apply Subtype.ext
    change ∑ k : Fin (n + 2), (faceMap 0 t).1 k * prismTime 0 k = 1
    simp_rw [faceMap, affMap_apply, stdVertex_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ m : Fin (n + 1),
        ∑ k : Fin (n + 2), t.1 m * (if k = (0 : Fin (n + 2)).succAbove m then (1 : ℝ) else 0) *
          prismTime 0 k = t.1 m := fun m => by
      simp only [mul_assoc, ← Finset.mul_sum]
      have : ∑ k : Fin (n + 2),
          (if k = (0 : Fin (n + 2)).succAbove m then (1 : ℝ) else 0) * prismTime 0 k = 1 := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          prismTime, succAbove_val]
        simp
      rw [this, mul_one]
    simp_rw [h1]
    exact t.2.2

lemma prismMap_last_last (n : ℕ) :
    (prismMap n (Fin.last n)).comp (faceMap (Fin.last (n + 1))) = simplexTimeZero n := by
  apply ContinuousMap.ext; intro t
  apply Prod.ext
  · apply Simplex.ext_coord; intro r
    change ((affMap (fun k => stdVertex (prismVert (Fin.last n) k))).comp
      (faceMap (Fin.last (n + 1))) t).1 r = t.1 r
    rw [affMap_comp_faceMap]
    have hv : (fun k : Fin (n + 1) =>
        stdVertex (prismVert (Fin.last n) ((Fin.last (n + 1)).succAbove k))) = stdVertex := by
      funext k
      apply congrArg stdVertex
      apply Fin.ext
      have hk := k.isLt
      simp only [prismVert_val, succAbove_val, Fin.val_last]
      split_ifs <;> omega
    rw [hv, affMap_stdVertex]; rfl
  · apply Subtype.ext
    change ∑ k : Fin (n + 2), (faceMap (Fin.last (n + 1)) t).1 k * prismTime (Fin.last n) k = 0
    simp_rw [faceMap, affMap_apply, stdVertex_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    have : ∑ k : Fin (n + 2),
        (if k = (Fin.last (n + 1)).succAbove m then (1 : ℝ) else 0) *
          prismTime (Fin.last n) k = 0 := by
      have hm := m.isLt
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        prismTime, succAbove_val, Fin.val_last]
      split_ifs <;> first | rfl | omega
    rw [this, mul_zero]

/-- Prism boundary identity in degree `0` (over `ZMod 2`). -/
lemma prism_boundary_zero {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (F : C(Simplex 0, Simplex 0 × Set.Icc (0 : ℝ) 1) → M) :
    ∑ i : Fin 2, F ((prismMap 0 0).comp (faceMap i)) =
      F (simplexTimeOne 0) + F (simplexTimeZero 0) := by
  rw [Fin.sum_univ_two]
  have h0 : (prismMap 0 0).comp (faceMap 0) = simplexTimeOne 0 := prismMap_zero_zero 0
  have h1 : (prismMap 0 0).comp (faceMap 1) = simplexTimeZero 0 := prismMap_last_last 0
  rw [h0, h1]

/-- Prism boundary identity in degree `m + 1` (over `ZMod 2`). -/
lemma prism_boundary_succ (m : ℕ) {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (F : C(Simplex (m + 1), Simplex (m + 1) × Set.Icc (0 : ℝ) 1) → M) :
    (∑ j : Fin (m + 2), ∑ i : Fin (m + 3), F ((prismMap (m + 1) j).comp (faceMap i))) +
      (∑ r : Fin (m + 2), ∑ j' : Fin (m + 1),
        F (((faceMap r).prodMap (ContinuousMap.id _)).comp (prismMap m j'))) =
      F (simplexTimeOne (m + 1)) + F (simplexTimeZero (m + 1)) := by
  classical
  rw [← Fintype.sum_prod_type']
  let G : Fin (m + 2) × Fin (m + 3) → M := fun p => F ((prismMap (m + 1) p.1).comp (faceMap p.2))
  let S_end : Finset (Fin (m + 2) × Fin (m + 3)) :=
    {(0, 0), (Fin.last (m + 1), Fin.last (m + 2))}
  let S_cancel : Finset (Fin (m + 2) × Fin (m + 3)) :=
    Finset.univ.filter fun p =>
      (0 < p.1.val ∧ p.2.val = p.1.val) ∨ (p.1.val < m + 1 ∧ p.2.val = p.1.val + 1)
  let S_face : Finset (Fin (m + 2) × Fin (m + 3)) :=
    Finset.univ.filter fun p => p.2.val < p.1.val ∨ p.1.val + 1 < p.2.val
  have hpart : S_end ∪ (S_cancel ∪ S_face) = Finset.univ := by
    ext p
    simp only [S_end, S_cancel, S_face, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hp1 := p.1.isLt
    by_cases h1 : p.2.val < p.1.val
    · exact Or.inr (Or.inr (Or.inl h1))
    · by_cases h2 : p.1.val + 1 < p.2.val
      · exact Or.inr (Or.inr (Or.inr h2))
      · by_cases h3 : p.2.val = p.1.val
        · by_cases hz : p.1.val = 0
          · left; left; ext <;> dsimp <;> omega
          · exact Or.inr (Or.inl (Or.inl ⟨by omega, h3⟩))
        · have h4 : p.2.val = p.1.val + 1 := by omega
          by_cases hl : p.1.val = m + 1
          · left; right; ext <;> dsimp [Fin.val_last] <;> omega
          · exact Or.inr (Or.inl (Or.inr ⟨by omega, h4⟩))
  have hd1 : Disjoint S_end (S_cancel ∪ S_face) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_end, S_cancel, S_face, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with rfl | rfl <;> simp [Fin.val_last] at hp2
  have hd2 : Disjoint S_cancel S_face := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S_cancel, S_face, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    omega
  have hEnd : ∑ p ∈ S_end, G p = F (simplexTimeOne (m + 1)) + F (simplexTimeZero (m + 1)) := by
    have hne : ((0 : Fin (m + 2)), (0 : Fin (m + 3))) ≠ (Fin.last (m + 1), Fin.last (m + 2)) := by
      intro h; have := congrArg (fun q => q.1.val) h; simp [Fin.val_last] at this
    rw [Finset.sum_pair hne]
    simp only [G, prismMap_zero_zero, prismMap_last_last]
  have hCancel : ∑ p ∈ S_cancel, G p = 0 := by
    let P : Fin (m + 2) × Fin (m + 3) → Prop := fun p => p.2.val = p.1.val
    let τ : Fin (m + 2) × Fin (m + 3) → Fin (m + 2) × Fin (m + 3) := fun p =>
      if h : p.2.val = p.1.val then
        (⟨p.1.val - 1, by omega⟩, ⟨p.1.val, by omega⟩)
      else if h2 : p.1.val + 1 < m + 2 then
        (⟨p.1.val + 1, h2⟩, ⟨p.1.val + 1, by omega⟩)
      else p
    refine zmod2_sum_eq_zero_of_involution S_cancel P τ G ?_ ?_ ?_ ?_
    · intro p hp
      simp only [S_cancel, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      dsimp only [τ]; split_ifs <;> simp <;> omega
    · intro p hp
      simp only [S_cancel, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1 := p.1.isLt; have hp2 := p.2.isLt
      dsimp only [τ]
      split_ifs with h1 h2 h3 h4 h5
      · exfalso; simp at h2; omega
      · apply Prod.ext
        · apply Fin.ext; simp; omega
        · apply Fin.ext; simp; omega
      · exfalso; simp at h3; omega
      · apply Prod.ext
        · apply Fin.ext; simp
        · apply Fin.ext; simp; omega
      · exfalso; exact h5 rfl
      · exfalso; exact h5 rfl
      · exfalso; omega
    · intro p hp
      simp only [S_cancel, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      dsimp only [P, τ]
      split_ifs <;> simp <;> omega
    · intro p hp
      simp only [S_cancel, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      dsimp only [G]
      congr 1
      apply prismMap_comp_faceMap_eq
      · intro k
        have hk := k.isLt
        apply Fin.ext
        dsimp only [τ]
        split_ifs <;> simp only [prismVert_val, succAbove_val] <;> split_ifs <;>
          first | rfl | omega
      · intro k
        have hk := k.isLt
        dsimp only [τ]
        split_ifs <;> simp only [prismTime, succAbove_val] <;> split_ifs <;>
          first | rfl | omega
  have hFace : ∑ p ∈ S_face, G p =
      ∑ r : Fin (m + 2), ∑ j' : Fin (m + 1),
        F (((faceMap r).prodMap (ContinuousMap.id _)).comp (prismMap m j')) := by
    rw [← Fintype.sum_prod_type']
    symm
    refine Finset.sum_bij
      (fun q : Fin (m + 2) × Fin (m + 1) => fun _ =>
        if h : q.1.val ≤ q.2.val then
          ((⟨q.2.val + 1, by omega⟩ : Fin (m + 2)), (⟨q.1.val, by omega⟩ : Fin (m + 3)))
        else
          ((⟨q.2.val, by omega⟩ : Fin (m + 2)), (⟨q.1.val + 1, by omega⟩ : Fin (m + 3))))
      ?_ ?_ ?_ ?_
    · intro q _
      simp only [S_face, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> dsimp <;> omega
    · intro q1 _ q2 _ h
      split_ifs at h with h1 h2 h3
      · have ha := congrArg (fun p => p.1.val) h
        have hb := congrArg (fun p => p.2.val) h
        dsimp at ha hb; ext <;> omega
      · have ha := congrArg (fun p => p.1.val) h
        have hb := congrArg (fun p => p.2.val) h
        dsimp at ha hb; omega
      · have ha := congrArg (fun p => p.1.val) h
        have hb := congrArg (fun p => p.2.val) h
        dsimp at ha hb; omega
      · have ha := congrArg (fun p => p.1.val) h
        have hb := congrArg (fun p => p.2.val) h
        dsimp at ha hb; ext <;> omega
    · intro p hp
      simp only [S_face, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1 := p.1.isLt; have hp2 := p.2.isLt
      by_cases hlt : p.2.val < p.1.val
      · refine ⟨(⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩), Finset.mem_univ _, ?_⟩
        rw [dif_pos (by dsimp; omega)]
        apply Prod.ext
        · apply Fin.ext; dsimp; omega
        · apply Fin.ext; dsimp
      · have hgt : p.1.val + 1 < p.2.val := by omega
        refine ⟨(⟨p.2.val - 1, by omega⟩, ⟨p.1.val, by omega⟩), Finset.mem_univ _, ?_⟩
        rw [dif_neg (by dsimp; omega)]
        apply Prod.ext
        · apply Fin.ext; dsimp
        · apply Fin.ext; dsimp; omega
    · intro q _
      dsimp only [G]
      congr 1
      apply ContinuousMap.ext; intro t
      apply Prod.ext
      · apply Simplex.ext_coord; intro s
        change ((faceMap q.1).comp (affMap (fun k => stdVertex (prismVert q.2 k))) t).1 s = _
        rw [faceMap, affMap_comp]
        split_ifs with h
        · change _ = ((affMap (fun k => stdVertex (prismVert ⟨q.2.val + 1, _⟩ k))).comp
            (faceMap ⟨q.1.val, _⟩) t).1 s
          rw [affMap_comp_faceMap]
          have hfn : (fun r => affMap (fun j => stdVertex (q.1.succAbove j))
                (stdVertex (prismVert q.2 r))) =
              (fun j => stdVertex (prismVert ⟨q.2.val + 1, by omega⟩
                ((⟨q.1.val, by omega⟩ : Fin (m + 3)).succAbove j))) := by
            funext k
            rw [affMap_apply_stdVertex]
            apply congrArg stdVertex
            apply Fin.ext
            have hk := k.isLt
            simp only [prismVert_val, succAbove_val]; split_ifs <;> omega
          rw [hfn]
        · change _ = ((affMap (fun k => stdVertex (prismVert ⟨q.2.val, _⟩ k))).comp
            (faceMap ⟨q.1.val + 1, _⟩) t).1 s
          rw [affMap_comp_faceMap]
          have hfn : (fun r => affMap (fun j => stdVertex (q.1.succAbove j))
                (stdVertex (prismVert q.2 r))) =
              (fun j => stdVertex (prismVert ⟨q.2.val, by omega⟩
                ((⟨q.1.val + 1, by omega⟩ : Fin (m + 3)).succAbove j))) := by
            funext k
            rw [affMap_apply_stdVertex]
            apply congrArg stdVertex
            apply Fin.ext
            have hk := k.isLt
            simp only [prismVert_val, succAbove_val]; split_ifs <;> omega
          rw [hfn]
      · apply Subtype.ext
        change ∑ k : Fin (m + 2), t.1 k * prismTime q.2 k = _
        split_ifs with h
        · change _ = ∑ k : Fin (m + 3), (faceMap ⟨q.1.val, _⟩ t).1 k *
            prismTime ⟨q.2.val + 1, _⟩ k
          simp_rw [faceMap, affMap_apply, stdVertex_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          congr 1
          have hk := k.isLt
          simp only [prismTime, succAbove_val]; split_ifs <;> first | rfl | omega
        · change _ = ∑ k : Fin (m + 3), (faceMap ⟨q.1.val + 1, _⟩ t).1 k *
            prismTime ⟨q.2.val, _⟩ k
          simp_rw [faceMap, affMap_apply, stdVertex_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
            Finset.mem_univ, if_true]
          congr 1
          have hk := k.isLt
          simp only [prismTime, succAbove_val]; split_ifs <;> first | rfl | omega
  have htotal : ∑ p : Fin (m + 2) × Fin (m + 3), G p =
      ∑ p ∈ S_end, G p + (∑ p ∈ S_cancel, G p + ∑ p ∈ S_face, G p) := by
    rw [← Finset.sum_union hd2, ← Finset.sum_union hd1, hpart]
  rw [htotal, hEnd, hCancel, zero_add, hFace, add_assoc, zmod2_add_self, add_zero]

/-! #### Barycentric Subdivision and Cone Homotopy on Affine Chains -/

/-- Free `ZMod 2`-module on affine `n`-simplices in `Simplex m`. -/
abbrev AffChain (n m : ℕ) : Type := (Fin (n + 1) → Simplex m) →₀ ZMod 2

/-- Boundary operator on affine chains. -/
noncomputable def dAff {n m : ℕ} : AffChain (n + 1) m →ₗ[ZMod 2] AffChain n m :=
  Finsupp.lsum (ZMod 2) fun v =>
    (LinearMap.id.smulRight (∑ i : Fin (n + 2), Finsupp.single (fun j => v (i.succAbove j)) 1))

lemma dAff_single {n m : ℕ} (v : Fin (n + 2) → Simplex m) :
    dAff (Finsupp.single v 1) =
      ∑ i : Fin (n + 2), Finsupp.single (fun j => v (i.succAbove j)) 1 := by
  simp [dAff]

lemma dAff_comp_dAff {n m : ℕ} (c : AffChain (n + 2) m) : dAff (dAff c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, dAff_single, map_sum]
    simp_rw [dAff_single]
    have h0 : ∑ i : Fin (n + 3), ∑ j : Fin (n + 2),
        Finsupp.single (fun k : Fin (n + 1) => v (i.succAbove (j.succAbove k)))
          (1 : ZMod 2) = 0 := by
      rw [Finset.sum_comm]
      have := faceMap_comp_sum_zero (n := n)
        (F := fun φ => Finsupp.single (fun k => affMap v (φ (stdVertex k))) (1 : ZMod 2))
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      apply congrArg (fun f => Finsupp.single f (1 : ZMod 2))
      funext k
      rw [ContinuousMap.comp_apply, faceMap_apply_stdVertex, faceMap_apply_stdVertex,
        affMap_apply_stdVertex]
    rw [h0, smul_zero]

/-- Augmentation `AffChain 0 m → ZMod 2`. -/
noncomputable def augAff {m : ℕ} : AffChain 0 m →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lsum (ZMod 2) fun _ => LinearMap.id

lemma augAff_single {m : ℕ} (v : Fin 1 → Simplex m) : augAff (Finsupp.single v 1) = 1 := by
  simp [augAff]

lemma augAff_dAff {m : ℕ} (c : AffChain 1 m) : augAff (dAff c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, dAff_single, map_sum,
      Fin.sum_univ_two, augAff_single, augAff_single, zmod2_add_self, smul_zero]

/-- Barycenter of `n + 1` points in `Simplex m`. -/
noncomputable def barycenter {n m : ℕ} (v : Fin (n + 1) → Simplex m) : Simplex m :=
  ⟨fun j => (∑ i : Fin (n + 1), (v i).1 j) / ((n + 1 : ℕ) : ℝ),
    by
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      refine ⟨fun j => div_nonneg (Finset.sum_nonneg fun i _ => (v i).2.1 j) hpos.le, ?_⟩
      rw [← Finset.sum_div, Finset.sum_comm]
      have h1 : ∀ i : Fin (n + 1), ∑ j : Fin (m + 1), (v i).1 j = 1 := fun i => (v i).2.2
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        div_self hpos.ne']⟩

/-- Cone operator prepending vertex `b` to every simplex in an affine chain. -/
noncomputable def coneAff {n m : ℕ} (b : Simplex m) :
    AffChain n m →ₗ[ZMod 2] AffChain (n + 1) m :=
  Finsupp.lsum (ZMod 2) fun v => LinearMap.id.smulRight (Finsupp.single (Fin.cons b v) 1)

lemma coneAff_single {n m : ℕ} (b : Simplex m) (v : Fin (n + 1) → Simplex m) :
    coneAff b (Finsupp.single v 1) = Finsupp.single (Fin.cons b v) 1 := by
  simp [coneAff]

lemma dAff_coneAff_zero {m : ℕ} (b : Simplex m) (c : AffChain 0 m) :
    dAff (coneAff b c) = c + augAff c • Finsupp.single (fun _ : Fin 1 => b) 1 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul,
      coneAff_single, dAff_single, Fin.sum_univ_two, augAff_single, smul_eq_mul, mul_one,
      ← smul_add]
    congr 1
    have h0 : (fun j : Fin 1 =>
        Fin.cons (α := fun _ => Simplex m) b v ((0 : Fin 2).succAbove j)) = v := by
      funext j; fin_cases j; rfl
    have h1 : (fun j : Fin 1 =>
        Fin.cons (α := fun _ => Simplex m) b v ((1 : Fin 2).succAbove j)) = fun _ => b := by
      funext j; fin_cases j; rfl
    rw [h0, h1]

lemma dAff_coneAff_succ {n m : ℕ} (b : Simplex m) (c : AffChain (n + 1) m) :
    dAff (coneAff b c) = c + coneAff b (dAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul, map_smul,
      coneAff_single, dAff_single, Fin.sum_univ_succ, dAff_single, map_sum, ← smul_add]
    congr 1
    have h0 : (fun j : Fin (n + 2) =>
        Fin.cons (α := fun _ => Simplex m) b v ((0 : Fin (n + 3)).succAbove j)) = v := by
      funext j; simp
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coneAff_single]
    apply congrArg (fun f => Finsupp.single f (1 : ZMod 2))
    funext j
    cases j using Fin.cases with
    | zero =>
      have : i.succ.succAbove (0 : Fin (n + 2)) = 0 := by
        apply Fin.ext; simp
      rw [this, Fin.cons_zero, Fin.cons_zero]
    | succ k =>
      have : i.succ.succAbove k.succ = (i.succAbove k).succ := by
        apply Fin.ext; simp only [succAbove_val, Fin.val_succ]; split_ifs <;> omega
      rw [this, Fin.cons_succ, Fin.cons_succ]

/-- Barycentric subdivision on `AffChain n m`. -/
noncomputable def sdAff (m : ℕ) : ∀ n, AffChain n m →ₗ[ZMod 2] AffChain n m
  | 0 => LinearMap.id
  | n + 1 =>
    Finsupp.lsum (ZMod 2) fun v =>
      LinearMap.id.smulRight (coneAff (barycenter v) (sdAff m n (dAff (Finsupp.single v 1))))

lemma sdAff_zero {m : ℕ} (c : AffChain 0 m) : sdAff m 0 c = c := rfl

lemma sdAff_succ_single {m n : ℕ} (v : Fin (n + 2) → Simplex m) :
    sdAff m (n + 1) (Finsupp.single v 1) =
      coneAff (barycenter v) (sdAff m n (dAff (Finsupp.single v 1))) := by
  simp [sdAff]

lemma dAff_sdAff (m : ℕ) : ∀ (n : ℕ) (c : AffChain (n + 1) m),
    dAff (sdAff m (n + 1) c) = sdAff m n (dAff c)
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v r =>
      rw [finsupp_single_z2, map_smul, map_smul, map_smul, map_smul,
        sdAff_succ_single, sdAff_zero, dAff_coneAff_zero, augAff_dAff, zero_smul, add_zero]
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v r =>
      rw [finsupp_single_z2, map_smul, map_smul, map_smul, map_smul,
        sdAff_succ_single, dAff_coneAff_succ, dAff_sdAff m n, dAff_comp_dAff, map_zero, map_zero,
        add_zero]

/-- Chain homotopy `K` between `sdAff` and `id` on `AffChain n m`. -/
noncomputable def kAff (m : ℕ) : ∀ n, AffChain n m →ₗ[ZMod 2] AffChain (n + 1) m
  | 0 => 0
  | n + 1 =>
    Finsupp.lsum (ZMod 2) fun v =>
      LinearMap.id.smulRight (coneAff (barycenter v)
        (sdAff m (n + 1) (Finsupp.single v 1) + Finsupp.single v 1 +
          kAff m n (dAff (Finsupp.single v 1))))

lemma kAff_zero {m : ℕ} (c : AffChain 0 m) : kAff m 0 c = 0 := rfl

lemma kAff_succ_single {m n : ℕ} (v : Fin (n + 2) → Simplex m) :
    kAff m (n + 1) (Finsupp.single v 1) =
      coneAff (barycenter v)
        (sdAff m (n + 1) (Finsupp.single v 1) + Finsupp.single v 1 +
          kAff m n (dAff (Finsupp.single v 1))) := by
  simp [kAff]

lemma dAff_kAff_zero (m : ℕ) (c : AffChain 0 m) :
    sdAff m 0 c + c = dAff (kAff m 0 c) := by
  simp [sdAff_zero, kAff_zero, zmod2_add_self]

lemma dAff_kAff_succ (m : ℕ) : ∀ (n : ℕ) (c : AffChain (n + 1) m),
    sdAff m (n + 1) c + c = dAff (kAff m (n + 1) c) + kAff m n (dAff c)
  | 0, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc (sdAff m 1 x + sdAff m 1 y) + (x + y)
          = (sdAff m 1 x + x) + (sdAff m 1 y + y) := by abel
        _ = (dAff (kAff m 1 x) + kAff m 0 (dAff x)) +
            (dAff (kAff m 1 y) + kAff m 0 (dAff y)) := by rw [hx, hy]
        _ = (dAff (kAff m 1 x) + dAff (kAff m 1 y)) +
            (kAff m 0 (dAff x) + kAff m 0 (dAff y)) := by abel
    | single v r =>
      rw [finsupp_single_z2]
      simp only [map_smul, ← smul_add]
      congr 1
      rw [kAff_succ_single, kAff_zero, add_zero, add_zero, dAff_coneAff_succ, map_add,
        dAff_sdAff, sdAff_zero, zmod2_add_self, map_zero, add_zero]
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc (sdAff m (n + 2) x + sdAff m (n + 2) y) + (x + y)
          = (sdAff m (n + 2) x + x) + (sdAff m (n + 2) y + y) := by abel
        _ = (dAff (kAff m (n + 2) x) + kAff m (n + 1) (dAff x)) +
            (dAff (kAff m (n + 2) y) + kAff m (n + 1) (dAff y)) := by rw [hx, hy]
        _ = (dAff (kAff m (n + 2) x) + dAff (kAff m (n + 2) y)) +
            (kAff m (n + 1) (dAff x) + kAff m (n + 1) (dAff y)) := by abel
    | single v r =>
      rw [finsupp_single_z2]
      simp only [map_smul, ← smul_add]
      congr 1
      rw [kAff_succ_single, dAff_coneAff_succ]
      have hinner : dAff (sdAff m (n + 2) (Finsupp.single v 1) + Finsupp.single v 1 +
          kAff m (n + 1) (dAff (Finsupp.single v 1))) = 0 := by
        rw [map_add, map_add, dAff_sdAff]
        have hih := dAff_kAff_succ m n (dAff (Finsupp.single v 1))
        rw [dAff_comp_dAff, map_zero, add_zero] at hih
        rw [← hih, zmod2_add_self]
      rw [hinner, map_zero, add_zero,
        add_assoc (sdAff m (n + 2) (Finsupp.single v 1) + Finsupp.single v 1),
        zmod2_add_self, add_zero]

/-- Postcomposition of affine chains by an affine map `affMap u : Simplex m → Simplex m'`. -/
noncomputable def postAff {n m m' : ℕ} (u : Fin (m + 1) → Simplex m') :
    AffChain n m →ₗ[ZMod 2] AffChain n m' :=
  Finsupp.lsum (ZMod 2) fun v =>
    LinearMap.id.smulRight (Finsupp.single (fun i => affMap u (v i)) 1)

lemma postAff_single {n m m' : ℕ} (u : Fin (m + 1) → Simplex m') (v : Fin (n + 1) → Simplex m) :
    postAff u (Finsupp.single v 1) = Finsupp.single (fun i => affMap u (v i)) 1 := by
  simp [postAff]

lemma affMap_barycenter {n m m' : ℕ} (u : Fin (m + 1) → Simplex m')
    (v : Fin (n + 1) → Simplex m) :
    affMap u (barycenter v) = barycenter (fun i => affMap u (v i)) := by
  apply Simplex.ext_coord; intro j
  rw [affMap_apply]
  change ∑ r : Fin (m + 1), ((∑ i : Fin (n + 1), (v i).1 r) / ((n + 1 : ℕ) : ℝ)) * (u r).1 j =
    (∑ i : Fin (n + 1), (affMap u (v i)).1 j) / ((n + 1 : ℕ) : ℝ)
  simp_rw [affMap_apply, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  congr 1
  exact Finset.sum_comm

lemma postAff_coneAff {n m m' : ℕ} (u : Fin (m + 1) → Simplex m') (b : Simplex m)
    (c : AffChain n m) :
    postAff u (coneAff b c) = coneAff (affMap u b) (postAff u c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2]
    simp only [map_smul, coneAff_single, postAff_single]
    congr 2; funext i
    cases i using Fin.cases <;> rfl

lemma postAff_dAff {n m m' : ℕ} (u : Fin (m + 1) → Simplex m') (c : AffChain (n + 1) m) :
    postAff u (dAff c) = dAff (postAff u c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2]
    simp only [map_smul, postAff_single, dAff_single, map_sum]

lemma postAff_sdAff {m m' : ℕ} (u : Fin (m + 1) → Simplex m') :
    ∀ (n : ℕ) (c : AffChain n m), postAff u (sdAff m n c) = sdAff m' n (postAff u c)
  | 0, _ => rfl
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v r =>
      rw [finsupp_single_z2]
      simp only [map_smul, postAff_single, sdAff_succ_single, postAff_coneAff, affMap_barycenter,
        postAff_sdAff u n, postAff_dAff, postAff_single]

lemma postAff_kAff {m m' : ℕ} (u : Fin (m + 1) → Simplex m') :
    ∀ (n : ℕ) (c : AffChain n m), postAff u (kAff m n c) = kAff m' n (postAff u c)
  | 0, _ => by simp [kAff_zero]
  | n + 1, c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single v r =>
      rw [finsupp_single_z2]
      simp only [map_smul, postAff_single, kAff_succ_single, postAff_coneAff, affMap_barycenter,
        map_add, postAff_sdAff u (n + 1), postAff_kAff u n, postAff_dAff, postAff_single]

/-! #### Diameter Shrink of Barycentric Subdivision -/

/-- Maximum pairwise sup-norm distance among the vertices of `v : Fin (n + 1) → Simplex m`. -/
noncomputable def diamV {n m : ℕ} (v : Fin (n + 1) → Simplex m) : ℝ :=
  Finset.univ.sup' ⟨(0, 0), Finset.mem_univ _⟩
    fun p : Fin (n + 1) × Fin (n + 1) => dist (v p.1) (v p.2)

lemma dist_le_diamV {n m : ℕ} (v : Fin (n + 1) → Simplex m) (i k : Fin (n + 1)) :
    dist (v i) (v k) ≤ diamV v :=
  Finset.le_sup' (f := fun p : Fin (n + 1) × Fin (n + 1) => dist (v p.1) (v p.2))
    (Finset.mem_univ (i, k))

lemma diamV_nonneg {n m : ℕ} (v : Fin (n + 1) → Simplex m) : 0 ≤ diamV v :=
  le_trans dist_nonneg (dist_le_diamV v 0 0)

lemma diamV_le_iff {n m : ℕ} (v : Fin (n + 1) → Simplex m) {c : ℝ} :
    diamV v ≤ c ↔ ∀ i k, dist (v i) (v k) ≤ c := by
  constructor
  · intro h i k; exact le_trans (dist_le_diamV v i k) h
  · intro h; exact Finset.sup'_le _ _ fun p _ => h p.1 p.2

lemma dist_simplex_le_iff {m : ℕ} (x y : Simplex m) {c : ℝ} (hc : 0 ≤ c) :
    dist x y ≤ c ↔ ∀ j : Fin (m + 1), |x.1 j - y.1 j| ≤ c := by
  change dist x.1 y.1 ≤ c ↔ _
  rw [dist_pi_le_iff hc]
  simp [Real.dist_eq]

lemma dist_affMap_point_le {n m : ℕ} (v : Fin (n + 1) → Simplex m) (t : Simplex n) (w : Simplex m)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, dist (v i) w ≤ c) :
    dist (affMap v t) w ≤ c := by
  rw [dist_simplex_le_iff _ _ hc]
  intro j
  have hrew : (affMap v t).1 j - w.1 j = ∑ i : Fin (n + 1), t.1 i * ((v i).1 j - w.1 j) := by
    simp only [affMap_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, t.2.2, one_mul]
  rw [hrew]
  calc |∑ i : Fin (n + 1), t.1 i * ((v i).1 j - w.1 j)|
      ≤ ∑ i : Fin (n + 1), |t.1 i * ((v i).1 j - w.1 j)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin (n + 1), t.1 i * |(v i).1 j - w.1 j| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (t.2.1 i)]
    _ ≤ ∑ i : Fin (n + 1), t.1 i * c := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (t.2.1 i)
        exact (dist_simplex_le_iff _ _ hc).mp (h i) j
    _ = c := by rw [← Finset.sum_mul, t.2.2, one_mul]

lemma dist_affMap_le_diamV {n m : ℕ} (v : Fin (n + 1) → Simplex m) (t1 t2 : Simplex n) :
    dist (affMap v t1) (affMap v t2) ≤ diamV v := by
  refine dist_affMap_point_le v t1 (affMap v t2) (diamV_nonneg v) fun i => ?_
  rw [dist_comm]
  exact dist_affMap_point_le v t2 (v i) (diamV_nonneg v) fun k => dist_le_diamV v k i

lemma dist_barycenter_vertex_le {n m : ℕ} (v : Fin (n + 1) → Simplex m) (i : Fin (n + 1)) :
    dist (barycenter v) (v i) ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * diamV v := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hc : 0 ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * diamV v :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg n) hpos.le) (diamV_nonneg v)
  rw [dist_simplex_le_iff _ _ hc]
  intro j
  have hrew : (barycenter v).1 j - (v i).1 j =
      (∑ k : Fin (n + 1), ((v k).1 j - (v i).1 j)) / ((n + 1 : ℕ) : ℝ) := by
    simp only [barycenter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, sub_div]
    rw [mul_div_cancel_left₀ _ hpos.ne']
  rw [hrew, abs_div, abs_of_pos hpos]
  have hsplit : ∑ k : Fin (n + 1), ((v k).1 j - (v i).1 j) =
      ∑ k ∈ Finset.univ.erase i, ((v k).1 j - (v i).1 j) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sub_self, zero_add]
  rw [hsplit]
  have hsum : |∑ k ∈ Finset.univ.erase i, ((v k).1 j - (v i).1 j)| ≤ (n : ℝ) * diamV v := by
    calc |∑ k ∈ Finset.univ.erase i, ((v k).1 j - (v i).1 j)|
        ≤ ∑ k ∈ Finset.univ.erase i, |(v k).1 j - (v i).1 j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase i, diamV v := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact (dist_simplex_le_iff _ _ (diamV_nonneg v)).mp (dist_le_diamV v k i) j
      _ = ((Finset.univ.erase i).card : ℝ) * diamV v := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (n : ℝ) * diamV v := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
          simp
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hsum hpos.le

/-- Support vertices of `sdAff` stay in the convex hull of `v` and shrink diameter by `n/(n+1)`. -/
lemma sdAff_support_props (m : ℕ) : ∀ (n : ℕ) (v : Fin (n + 1) → Simplex m)
    (u : Fin (n + 1) → Simplex m),
    u ∈ (sdAff m n (Finsupp.single v 1)).support →
      (∀ (w : Simplex m) (c : ℝ), 0 ≤ c → (∀ i, dist (v i) w ≤ c) → ∀ k, dist (u k) w ≤ c) ∧
      diamV u ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * diamV v
  | 0, v, u, hu => by
    rw [sdAff_zero] at hu
    have huv : u = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    subst huv
    refine ⟨fun w c _ h k => h k, ?_⟩
    rw [diamV_le_iff]
    intro i k
    fin_cases i; fin_cases k
    simp [dist_self]
  | n + 1, v, u, hu => by
    rw [sdAff_succ_single, dAff_single, map_sum, map_sum] at hu
    have hmem := Finsupp.mem_support_iff.mp hu
    rw [Finsupp.finsetSum_apply] at hmem
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmem
    have hcone : u ∈ (coneAff (barycenter v) (sdAff m n
        (Finsupp.single (fun j => v (i.succAbove j)) 1))).support :=
      Finsupp.mem_support_iff.mpr hi
    have hex : ∃ u0 ∈ (sdAff m n (Finsupp.single (fun j => v (i.succAbove j)) 1)).support,
        u = Fin.cons (barycenter v) u0 := by
      set c := sdAff m n (Finsupp.single (fun j => v (i.succAbove j)) 1)
      have hne : (coneAff (barycenter v) c) u ≠ 0 := Finsupp.mem_support_iff.mp hcone
      have hsum : (coneAff (barycenter v) c) u =
          ∑ w ∈ c.support, c w * (Finsupp.single (Fin.cons (barycenter v) w) (1 : ZMod 2)) u := by
        change (Finsupp.lsum (ZMod 2)
          (fun w => LinearMap.id.smulRight (Finsupp.single (Fin.cons (barycenter v) w) 1)) c) u = _
        rw [Finsupp.lsum_apply, Finsupp.sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        change (c w • Finsupp.single (Fin.cons (barycenter v) w) (1 : ZMod 2)) u = _
        rw [Finsupp.smul_apply, smul_eq_mul]
      rw [hsum] at hne
      obtain ⟨w, hw, hwu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      refine ⟨w, hw, ?_⟩
      by_contra hneq
      have h0 : (Finsupp.single (Fin.cons (barycenter v) w) (1 : ZMod 2)) u = 0 :=
        Finsupp.single_eq_of_ne hneq
      rw [h0, mul_zero] at hwu
      exact hwu rfl
    rcases hex with ⟨u0, hu0, rfl⟩
    obtain ⟨hcvx, hdiam⟩ := sdAff_support_props m n (fun j => v (i.succAbove j)) u0 hu0
    have hface_diam : diamV (fun j => v (i.succAbove j)) ≤ diamV v := by
      rw [diamV_le_iff]
      intro a b
      exact dist_le_diamV v (i.succAbove a) (i.succAbove b)
    have hratio : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) := by
      have hp1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hp2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hp1 hp2]
      push_cast
      nlinarith
    constructor
    · intro w c hc hw k
      cases k using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, dist_simplex_le_iff _ _ hc]
        intro j
        have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        have hrew : (barycenter v).1 j - w.1 j =
            (∑ r : Fin (n + 2), ((v r).1 j - w.1 j)) / ((n + 2 : ℕ) : ℝ) := by
          simp only [barycenter, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, sub_div]
          rw [mul_div_cancel_left₀ _ hpos.ne']
        rw [hrew, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
        calc |∑ r : Fin (n + 2), ((v r).1 j - w.1 j)|
            ≤ ∑ r : Fin (n + 2), |(v r).1 j - w.1 j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Fin (n + 2), c := Finset.sum_le_sum fun r _ =>
              (dist_simplex_le_iff _ _ hc).mp (hw r) j
          _ = c * ((n + 2 : ℕ) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      | succ k =>
        rw [Fin.cons_succ]
        exact hcvx w c hc (fun r => hw (i.succAbove r)) k
    · rw [diamV_le_iff]
      intro a b
      have hbary_nonneg : 0 ≤ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * diamV v :=
        mul_nonneg (div_nonneg (by positivity) (by positivity)) (diamV_nonneg v)
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero =>
          rw [dist_self]
          exact hbary_nonneg
        | succ b =>
          rw [Fin.cons_zero, Fin.cons_succ, dist_comm]
          exact hcvx (barycenter v) _ hbary_nonneg
            (fun r => by rw [dist_comm]; exact dist_barycenter_vertex_le v (i.succAbove r)) b
      | succ a =>
        cases b using Fin.cases with
        | zero =>
          rw [Fin.cons_zero, Fin.cons_succ]
          exact hcvx (barycenter v) _ hbary_nonneg
            (fun r => by rw [dist_comm]; exact dist_barycenter_vertex_le v (i.succAbove r)) a
        | succ b =>
          rw [Fin.cons_succ, Fin.cons_succ]
          calc dist (u0 a) (u0 b)
              ≤ diamV u0 := dist_le_diamV u0 a b
            _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * diamV (fun j => v (i.succAbove j)) := hdiam
            _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) * diamV v :=
                mul_le_mul_of_nonneg_left hface_diam (by positivity)
            _ ≤ (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) * diamV v :=
                mul_le_mul_of_nonneg_right hratio (diamV_nonneg v)

lemma sdAff_iter_diamV_le (n : ℕ) (r : ℕ) (u : Fin (n + 1) → Simplex n)
    (hu : u ∈ ((sdAff n n)^[r] (Finsupp.single stdVertex 1)).support) :
    diamV u ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ r * diamV (stdVertex (n := n)) := by
  induction r generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq, pow_zero, one_mul] at hu ⊢
    have huv : u = stdVertex := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
    subst huv
    exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply'] at hu
    set c := (sdAff n n)^[r] (Finsupp.single stdVertex 1)
    have hne : (sdAff n n c) u ≠ 0 := Finsupp.mem_support_iff.mp hu
    have hsum : sdAff n n c = ∑ w ∈ c.support, c w • sdAff n n (Finsupp.single w 1) := by
      conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [finsupp_single_z2, map_smul]
    rw [hsum, Finsupp.finsetSum_apply] at hne
    obtain ⟨w, hw, hwu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have huw : u ∈ (sdAff n n (Finsupp.single w 1)).support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      rw [Finsupp.smul_apply, h0, smul_zero] at hwu
      exact hwu rfl
    have h1 := (sdAff_support_props n n w u huw).2
    have h2 := ih w hw
    rw [pow_succ', mul_assoc]
    exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))

lemma exists_sdAff_small (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℕ, ∀ u ∈ ((sdAff n n)^[r] (Finsupp.single stdVertex 1)).support,
      ∀ t1 t2 : Simplex n, dist (affMap u t1) (affMap u t2) < δ := by
  have hlt1 : (n : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 := by
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_one hpos]
    push_cast; linarith
  have hnn : 0 ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
  have hd_le : diamV (stdVertex (n := n)) ≤ 1 := by
    rw [diamV_le_iff]
    intro i k
    rw [dist_simplex_le_iff _ _ zero_le_one]
    intro j
    simp only [stdVertex_apply]
    split_ifs <;> norm_num
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ hlt1
  refine ⟨r, fun u hu t1 t2 => ?_⟩
  calc dist (affMap u t1) (affMap u t2)
      ≤ diamV u := dist_affMap_le_diamV u t1 t2
    _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ r * diamV (stdVertex (n := n)) :=
        sdAff_iter_diamV_le n r u hu
    _ ≤ ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ r * 1 :=
        mul_le_mul_of_nonneg_left hd_le (pow_nonneg hnn r)
    _ = ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ r := mul_one _
    _ < δ := hr


/-- Canonical homeomorphism `Simplex m → Simplex n` along `h : m = n`. -/
def castSimplex {m n : ℕ} (h : m = n) : C(Simplex m, Simplex n) :=
  affMap fun k => stdVertex (Fin.cast (congrArg (· + 1) h) k)

lemma castSimplex_rfl (n : ℕ) : castSimplex (rfl : n = n) = ContinuousMap.id (Simplex n) := by
  rw [castSimplex]
  have : (fun k : Fin (n + 1) => stdVertex (Fin.cast (congrArg (· + 1) rfl) k)) = stdVertex := rfl
  rw [this, affMap_stdVertex]

lemma affMap_comp_castSimplex {k m n : ℕ} (v : Fin (m + 1) → Simplex n) (h : k = m) :
    (affMap v).comp (castSimplex h) =
      affMap (fun i => v (Fin.cast (congrArg (· + 1) h) i)) := by
  rw [castSimplex, affMap_comp]
  congr 1; funext i; rw [affMap_apply_stdVertex]

/-- A `(p, q)`-shuffle is a `p`-element subset `A ⊆ Fin (p + q)` (the horizontal steps). -/
abbrev Sh (p q : ℕ) : Type := { A : Finset (Fin (p + q)) // A.card = p }

/-- Horizontal coordinate of the `k`-th vertex along shuffle `A`. -/
def shX {p q : ℕ} (A : Sh p q) (k : Fin (p + q + 1)) : Fin (p + 1) :=
  ⟨(A.1.filter fun j => j.val < k.val).card,
    Nat.lt_succ_of_le (by
      calc (A.1.filter fun j => j.val < k.val).card ≤ A.1.card := Finset.card_filter_le _ _
        _ = p := A.2)⟩

/-- Vertical coordinate of the `k`-th vertex along shuffle `A`. -/
def shY {p q : ℕ} (A : Sh p q) (k : Fin (p + q + 1)) : Fin (q + 1) :=
  ⟨(A.1ᶜ.filter fun j => j.val < k.val).card,
    Nat.lt_succ_of_le (by
      have hc : A.1ᶜ.card = q := by
        rw [Finset.card_compl, Fintype.card_fin, A.2]; omega
      calc (A.1ᶜ.filter fun j => j.val < k.val).card ≤ A.1ᶜ.card := Finset.card_filter_le _ _
        _ = q := hc)⟩

/-- The affine map `Δ^{p+q} → Δ^p × Δ^q` associated with a `(p, q)`-shuffle `A`. -/
def shMap {p q : ℕ} (A : Sh p q) : C(Simplex (p + q), Simplex p × Simplex q) :=
  (affMap fun k => stdVertex (shX A k)).prodMk (affMap fun k => stdVertex (shY A k))

lemma shMap_comp_faceMap_direct {p q : ℕ} (A : Sh (p + 1) (q + 1))
    (r : Fin (p + 1 + q + 2)) :
    (shMap A).comp (faceMap r) =
      (affMap fun k : Fin (p + 1 + q + 1) => stdVertex (shX A (r.succAbove k))).prodMk
        (affMap fun k : Fin (p + 1 + q + 1) => stdVertex (shY A (r.succAbove k))) := by
  apply ContinuousMap.ext; intro t
  apply Prod.ext
  · change ((affMap fun k => stdVertex (shX A k)).comp (faceMap r)) t = _
    rw [affMap_comp_faceMap]; rfl
  · change ((affMap fun k => stdVertex (shY A k)).comp (faceMap r)) t = _
    rw [affMap_comp_faceMap]; rfl

/-! #### Strict Unitality of `shMap` -/

lemma sh_zero_left_unique (q : ℕ) (A : Sh 0 q) : A = ⟨∅, Finset.card_empty⟩ := by
  apply Subtype.ext
  exact Finset.card_eq_zero.mp A.2

lemma sh_zero_right_unique (p : ℕ) (A : Sh p 0) : A = ⟨Finset.univ, by simp⟩ := by
  apply Subtype.ext
  apply Finset.eq_univ_of_card
  rw [A.2, Fintype.card_fin, add_zero]

lemma shMap_zero_left (q : ℕ) :
    shMap (⟨∅, Finset.card_empty⟩ : Sh 0 q) =
      (ContinuousMap.const _ (stdVertex (0 : Fin 1))).prodMk (castSimplex (zero_add q)) := by
  apply ContinuousMap.ext; intro t
  apply Prod.ext
  · apply Simplex.ext_coord; intro j
    fin_cases j
    change ∑ k : Fin (0 + q + 1),
        t.1 k * (stdVertex (shX (⟨∅, Finset.card_empty⟩ : Sh 0 q) k)).1 0 =
      (stdVertex 0).1 0
    have h1 : ∀ k : Fin (0 + q + 1),
        (stdVertex (shX (⟨∅, Finset.card_empty⟩ : Sh 0 q) k)).1 0 = 1 := by
      intro k
      have : shX (⟨∅, Finset.card_empty⟩ : Sh 0 q) k = 0 := Fin.eq_zero _
      rw [this]; simp [stdVertex]
    simp_rw [h1, mul_one]
    exact t.2.2
  · apply Simplex.ext_coord; intro j
    change (affMap (fun k => stdVertex (shY (⟨∅, Finset.card_empty⟩ : Sh 0 q) k)) t).1 j =
      (castSimplex (zero_add q) t).1 j
    have hfn : (fun k : Fin (0 + q + 1) => stdVertex (shY (⟨∅, Finset.card_empty⟩ : Sh 0 q) k)) =
        (fun k => stdVertex (Fin.cast (congrArg (· + 1) (zero_add q)) k)) := by
      funext k; apply congrArg stdVertex; apply Fin.ext
      change ((∅ : Finset (Fin (0 + q)))ᶜ.filter fun r => r.val < k.val).card = k.val
      rw [Finset.compl_empty]
      have hbij : (Finset.univ.filter fun r : Fin (0 + q) => r.val < k.val).card =
          (Finset.range k.val).card := by
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_range.mpr hr
        · intro r1 _ r2 _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          have hk := k.isLt
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp [hm]
      rw [hbij, Finset.card_range]
    rw [castSimplex, hfn]

lemma shMap_zero_right (p : ℕ) :
    shMap (⟨Finset.univ, by simp⟩ : Sh p 0) =
      (ContinuousMap.id (Simplex p)).prodMk (ContinuousMap.const _ (stdVertex (0 : Fin 1))) := by
  apply ContinuousMap.ext; intro t
  apply Prod.ext
  · apply Simplex.ext_coord; intro j
    change (affMap (fun k => stdVertex (shX (⟨Finset.univ, by simp⟩ : Sh p 0) k)) t).1 j = t.1 j
    have hfn : (fun k : Fin (p + 0 + 1) =>
        stdVertex (shX (⟨Finset.univ, by simp⟩ : Sh p 0) k)) = stdVertex := by
      funext k; apply congrArg stdVertex; apply Fin.ext
      change (Finset.univ.filter fun r : Fin (p + 0) => r.val < k.val).card = k.val
      have hbij : (Finset.univ.filter fun r : Fin (p + 0) => r.val < k.val).card =
          (Finset.range k.val).card := by
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_range.mpr hr
        · intro r1 _ r2 _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          have hk := k.isLt
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp [hm]
      rw [hbij, Finset.card_range]
    rw [hfn, affMap_stdVertex]; rfl
  · apply Simplex.ext_coord; intro j
    fin_cases j
    change ∑ k : Fin (p + 0 + 1), t.1 k *
        (stdVertex (shY (⟨Finset.univ, by simp⟩ : Sh p 0) k)).1 0 =
      (stdVertex 0).1 0
    have h1 : ∀ k : Fin (p + 0 + 1),
        (stdVertex (shY (⟨Finset.univ, by simp⟩ : Sh p 0) k)).1 0 = 1 := by
      intro k
      have : shY (⟨Finset.univ, by simp⟩ : Sh p 0) k = 0 := Fin.eq_zero _
      rw [this]; simp [stdVertex]
    simp_rw [h1, mul_one]
    exact t.2.2

/-! #### Strict Graded Commutativity of `shMap` (over `ZMod 2`) -/

/-- Swap bijection `Sh p q ≃ Sh q p` taking `A ↦ Aᶜ`. -/
def shSwap {p q : ℕ} (A : Sh p q) : Sh q p :=
  ⟨A.1ᶜ.map (finCongr (add_comm p q)).toEmbedding,
    by
      rw [Finset.card_map, Finset.card_compl, Fintype.card_fin, A.2]
      omega⟩

lemma shSwap_shSwap {p q : ℕ} (A : Sh p q) : shSwap (shSwap A) = A := by
  apply Subtype.ext
  ext j
  simp only [shSwap, Finset.mem_map, Finset.mem_compl, Equiv.toEmbedding_apply, finCongr_apply]
  constructor
  · rintro ⟨i, hi, hij⟩
    by_contra hnj
    apply hi
    refine ⟨j, hnj, ?_⟩
    apply Fin.ext
    have := congrArg Fin.val hij
    simpa using this.symm
  · intro hj
    refine ⟨Fin.cast (add_comm p q) j, ?_, by apply Fin.ext; simp⟩
    rintro ⟨k, hnk, hkj⟩
    have hkj' : k = j := Fin.ext (by simpa using congrArg Fin.val hkj)
    exact hnk (hkj' ▸ hj)

lemma shX_shSwap {p q : ℕ} (A : Sh p q) (k : Fin (p + q + 1)) :
    shX (shSwap A) (Fin.cast (congrArg (· + 1) (add_comm p q)) k) = shY A k := by
  apply Fin.ext
  change (((A.1ᶜ.map (finCongr (add_comm p q)).toEmbedding).filter
      fun j => j.val < k.val).card) = (A.1ᶜ.filter fun j => j.val < k.val).card
  refine Finset.card_bij (fun j _ => Fin.cast (add_comm q p) j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply, finCongr_apply] at hj ⊢
    rcases hj.1 with ⟨i, hi, rfl⟩
    exact ⟨by convert hi using 1; apply Fin.ext; simp, by simpa using hj.2⟩
  · intro j1 _ j2 _ h
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro i hi
    simp only [Finset.mem_filter] at hi
    refine ⟨Fin.cast (add_comm p q) i, ?_, by apply Fin.ext; simp⟩
    simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply, finCongr_apply]
    exact ⟨⟨i, hi.1, rfl⟩, by simpa using hi.2⟩

lemma shY_shSwap {p q : ℕ} (A : Sh p q) (k : Fin (p + q + 1)) :
    shY (shSwap A) (Fin.cast (congrArg (· + 1) (add_comm p q)) k) = shX A k := by
  have := shX_shSwap (shSwap A) (Fin.cast (congrArg (· + 1) (add_comm p q)) k)
  rw [shSwap_shSwap] at this
  have hcast : Fin.cast (congrArg (· + 1) (add_comm q p))
      (Fin.cast (congrArg (· + 1) (add_comm p q)) k) = k := by
    apply Fin.ext; simp
  rw [hcast] at this
  exact this.symm

lemma shMap_swap {p q : ℕ} (A : Sh p q) :
    (⟨Prod.swap, continuous_swap⟩ : C(Simplex p × Simplex q, Simplex q × Simplex p)).comp
        (shMap A) =
      (shMap (shSwap A)).comp (castSimplex (add_comm p q)) := by
  apply ContinuousMap.ext; intro t
  apply Prod.ext
  · change affMap (fun k => stdVertex (shY A k)) t =
      ((affMap fun k => stdVertex (shX (shSwap A) k)).comp (castSimplex (add_comm p q))) t
    rw [affMap_comp_castSimplex]
    apply congrArg (fun f => affMap f t); funext k; rw [shX_shSwap]
  · change affMap (fun k => stdVertex (shX A k)) t =
      ((affMap fun k => stdVertex (shY (shSwap A) k)).comp (castSimplex (add_comm p q))) t
    rw [affMap_comp_castSimplex]
    apply congrArg (fun f => affMap f t); funext k; rw [shY_shSwap]

/-! #### Strict Associativity of `shMap` -/

lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- A 3-way `(p, q, r)`-shuffle represented as a 3-coloring `c : Fin (p + q + r) → Fin 3`. -/
abbrev Sh3 (p q r : ℕ) : Type :=
  { c : Fin (p + q + r) → Fin 3 //
    (Finset.univ.filter fun j => c j = 0).card = p ∧
    (Finset.univ.filter fun j => c j = 1).card = q }

lemma sh3_card_not_two {p q r : ℕ} (c : Sh3 p q r) :
    (Finset.univ.filter fun j => c.1 j ≠ 2).card = p + q := by
  have hunion : (Finset.univ.filter fun j => c.1 j = 0) ∪
      (Finset.univ.filter fun j => c.1 j = 1) =
      (Finset.univ.filter fun j => c.1 j ≠ 2) := by
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fin3_cases (c.1 j) with h | h | h <;> rw [h] <;> decide
  have hdisj : Disjoint (Finset.univ.filter fun j => c.1 j = 0)
      (Finset.univ.filter fun j => c.1 j = 1) := by
    rw [Finset.disjoint_left]; intro j h0 h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0] at h1; exact absurd h1 (by decide)
  rw [← hunion, Finset.card_union_of_disjoint hdisj, c.2.1, c.2.2]

lemma sh3_card_not_zero {p q r : ℕ} (c : Sh3 p q r) :
    (Finset.univ.filter fun j => c.1 j ≠ 0).card = q + r := by
  have hcompl : (Finset.univ.filter fun j => c.1 j ≠ 0) =
      (Finset.univ.filter fun j => c.1 j = 0)ᶜ := by
    ext j; simp
  rw [hcompl, Finset.card_compl, Fintype.card_fin, c.2.1]
  omega

/-- Left decomposition `Sh3 p q r → Sh p q × Sh (p + q) r`. -/
def sh3ToLeft {p q r : ℕ} (c : Sh3 p q r) : Sh p q × Sh (p + q) r :=
  let B : Finset (Fin (p + q + r)) := Finset.univ.filter fun j => c.1 j ≠ 2
  have hB : B.card = p + q := sh3_card_not_two c
  let e : Fin (p + q) ↪o Fin (p + q + r) := B.orderEmbOfFin hB
  let A : Finset (Fin (p + q)) := Finset.univ.filter fun i => c.1 (e i) = 0
  have hA : A.card = p := by
    refine Eq.trans ?_ c.2.1
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i1 _ i2 _ h; exact e.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjB : j ∈ B := by
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, hj]; decide
      have hmem : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hjB
      rcases hmem with ⟨i, rfl⟩
      exact ⟨i, by simp [A, hj], rfl⟩
  (⟨A, hA⟩, ⟨B, hB⟩)

/-- Inverse of `sh3ToLeft`. -/
def leftToSh3 {p q r : ℕ} (ab : Sh p q × Sh (p + q) r) : Sh3 p q r :=
  let A := ab.1; let B := ab.2
  let e : Fin (p + q) ↪o Fin (p + q + r) := B.1.orderEmbOfFin B.2
  let c : Fin (p + q + r) → Fin 3 := fun j =>
    if j ∈ B.1 then
      if j ∈ A.1.map e.toEmbedding then 0 else 1
    else 2
  have hc_emb : ∀ i : Fin (p + q), c (e i) = if i ∈ A.1 then 0 else 1 := fun i => by
    have hmem : e i ∈ B.1 := B.1.orderEmbOfFin_mem B.2 i
    dsimp only [c]
    rw [if_pos hmem]
    have hiff : e i ∈ A.1.map e.toEmbedding ↔ i ∈ A.1 := by
      simp [Finset.mem_map]
    by_cases hi : i ∈ A.1
    · rw [if_pos (hiff.mpr hi), if_pos hi]
    · rw [if_neg (mt hiff.mp hi), if_neg hi]
  ⟨c, by
    refine Eq.trans ?_ A.2
    symm
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc_emb, if_pos hi]
    · intro i1 _ i2 _ h; exact e.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjB : j ∈ B.1 := by
        by_contra hnb
        dsimp only [c] at hj; rw [if_neg hnb] at hj; exact absurd hj (by decide)
      have hmem : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hjB
      rcases hmem with ⟨i, rfl⟩
      rw [hc_emb] at hj
      have hiA : i ∈ A.1 := by by_contra hna; rw [if_neg hna] at hj; exact absurd hj (by decide)
      exact ⟨i, hiA, rfl⟩,
    by
    have hAc : A.1ᶜ.card = q := by rw [Finset.card_compl, Fintype.card_fin, A.2]; omega
    refine Eq.trans ?_ hAc
    symm
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_compl] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc_emb, if_neg hi]
    · intro i1 _ i2 _ h; exact e.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjB : j ∈ B.1 := by
        by_contra hnb
        dsimp only [c] at hj; rw [if_neg hnb] at hj; exact absurd hj (by decide)
      have hmem : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hjB
      rcases hmem with ⟨i, rfl⟩
      rw [hc_emb] at hj
      have hna : i ∉ A.1 := by intro ha; rw [if_pos ha] at hj; exact absurd hj (by decide)
      exact ⟨i, Finset.mem_compl.mpr hna, rfl⟩⟩

lemma leftToSh3_apply_notMem {p q r : ℕ} (ab : Sh p q × Sh (p + q) r)
    {j : Fin (p + q + r)} (hj : j ∉ ab.2.1) : (leftToSh3 ab).1 j = 2 := by
  dsimp only [leftToSh3]; exact if_neg hj

lemma leftToSh3_apply_emb {p q r : ℕ} (ab : Sh p q × Sh (p + q) r) (i : Fin (p + q)) :
    (leftToSh3 ab).1 (ab.2.1.orderEmbOfFin ab.2.2 i) = if i ∈ ab.1.1 then 0 else 1 := by
  dsimp only [leftToSh3]
  have hmem : ab.2.1.orderEmbOfFin ab.2.2 i ∈ ab.2.1 := ab.2.1.orderEmbOfFin_mem ab.2.2 i
  rw [if_pos hmem]
  have hiff : ab.2.1.orderEmbOfFin ab.2.2 i ∈
      ab.1.1.map (ab.2.1.orderEmbOfFin ab.2.2).toEmbedding ↔ i ∈ ab.1.1 := by
    simp [Finset.mem_map]
  by_cases hi : i ∈ ab.1.1
  · rw [if_pos (hiff.mpr hi), if_pos hi]
  · rw [if_neg (mt hiff.mp hi), if_neg hi]

lemma leftToSh3_ne_two_iff {p q r : ℕ} (ab : Sh p q × Sh (p + q) r) (j : Fin (p + q + r)) :
    (leftToSh3 ab).1 j ≠ 2 ↔ j ∈ ab.2.1 := by
  by_cases h : j ∈ ab.2.1
  · have hmem : j ∈ Set.range (ab.2.1.orderEmbOfFin ab.2.2) := by
      rw [Finset.range_orderEmbOfFin]; exact h
    rcases hmem with ⟨i, rfl⟩
    rw [leftToSh3_apply_emb]
    simp only [h, iff_true]; split_ifs <;> decide
  · rw [leftToSh3_apply_notMem ab h]; simp [h]

lemma orderEmbOfFin_congr {N m : ℕ} {S1 S2 : Finset (Fin N)} (h1 : S1.card = m) (h2 : S2.card = m)
    (hS : S1 = S2) (i : Fin m) :
    S1.orderEmbOfFin h1 i = S2.orderEmbOfFin h2 i := by
  subst hS; rfl

lemma sh3ToLeft_bijective (p q r : ℕ) :
    Function.Bijective (sh3ToLeft (p := p) (q := q) (r := r)) := by
  refine ⟨?_, ?_⟩
  · intro c1 c2 h
    have hB : (sh3ToLeft c1).2 = (sh3ToLeft c2).2 := congrArg Prod.snd h
    have hA : (sh3ToLeft c1).1 = (sh3ToLeft c2).1 := congrArg Prod.fst h
    apply Subtype.ext; funext j
    have hB_mem : (c1.1 j ≠ 2) ↔ (c2.1 j ≠ 2) := by
      have := congrArg (fun S : Sh (p + q) r => j ∈ S.1) hB
      simpa [sh3ToLeft] using this
    by_cases hj : c1.1 j = 2
    · have hj2 : c2.1 j = 2 := by by_contra hne; exact (hB_mem.mpr hne) hj
      rw [hj, hj2]
    · have hjB1 : j ∈ (sh3ToLeft c1).2.1 := by simpa [sh3ToLeft] using hj
      have hmem : j ∈ Set.range ((sh3ToLeft c1).2.1.orderEmbOfFin (sh3ToLeft c1).2.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hjB1
      rcases hmem with ⟨i, rfl⟩
      have heeq : (sh3ToLeft c1).2.1.orderEmbOfFin (sh3ToLeft c1).2.2 i =
          (sh3ToLeft c2).2.1.orderEmbOfFin (sh3ToLeft c2).2.2 i :=
        orderEmbOfFin_congr _ _ (congrArg Subtype.val hB) i
      have hA_mem : (c1.1 ((sh3ToLeft c1).2.1.orderEmbOfFin (sh3ToLeft c1).2.2 i) = 0) ↔
          (c2.1 ((sh3ToLeft c2).2.1.orderEmbOfFin (sh3ToLeft c2).2.2 i) = 0) := by
        have := congrArg (fun S : Sh p q => i ∈ S.1) hA
        simpa [sh3ToLeft] using this
      rw [← heeq] at hA_mem
      have hj2 : c2.1 ((sh3ToLeft c1).2.1.orderEmbOfFin (sh3ToLeft c1).2.2 i) ≠ 2 := hB_mem.mp hj
      rcases fin3_cases (c1.1 ((sh3ToLeft c1).2.1.orderEmbOfFin (sh3ToLeft c1).2.2 i)) with
          h1 | h1 | h1 <;>
        rcases fin3_cases (c2.1 ((sh3ToLeft c1).2.1.orderEmbOfFin (sh3ToLeft c1).2.2 i)) with
          h2 | h2 | h2 <;>
        simp_all
  · intro ab
    refine ⟨leftToSh3 ab, ?_⟩
    have hB : (sh3ToLeft (leftToSh3 ab)).2 = ab.2 := by
      apply Subtype.ext; ext j
      change j ∈ Finset.univ.filter (fun x => (leftToSh3 ab).1 x ≠ 2) ↔ j ∈ ab.2.1
      rw [Finset.mem_filter]
      exact ⟨fun h => (leftToSh3_ne_two_iff ab j).mp h.2,
        fun h => ⟨Finset.mem_univ _, (leftToSh3_ne_two_iff ab j).mpr h⟩⟩
    apply Prod.ext _ hB
    apply Subtype.ext; ext i
    change i ∈ Finset.univ.filter (fun x =>
        (leftToSh3 ab).1 ((sh3ToLeft (leftToSh3 ab)).2.1.orderEmbOfFin
          (sh3ToLeft (leftToSh3 ab)).2.2 x) = 0) ↔ i ∈ ab.1.1
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have heeq : (sh3ToLeft (leftToSh3 ab)).2.1.orderEmbOfFin (sh3ToLeft (leftToSh3 ab)).2.2 i =
        ab.2.1.orderEmbOfFin ab.2.2 i :=
      orderEmbOfFin_congr _ _ (congrArg Subtype.val hB) i
    rw [heeq, leftToSh3_apply_emb]
    split_ifs with h <;> simp [h]

/-- Right decomposition `Sh3 p q r → Sh q r × Sh p (q + r)`. -/
def sh3ToRight {p q r : ℕ} (c : Sh3 p q r) : Sh q r × Sh p (q + r) :=
  let D : Finset (Fin (p + (q + r))) :=
    Finset.univ.filter fun j => c.1 (Fin.cast (add_assoc p q r).symm j) = 0
  have hD : D.card = p := by
    refine Eq.trans ?_ c.2.1
    refine Finset.card_bij (fun j _ => Fin.cast (add_assoc p q r).symm j) ?_ ?_ ?_
    · intro j hj; simpa [D] using hj
    · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      refine ⟨Fin.cast (add_assoc p q r) j, ?_, by apply Fin.ext; simp⟩
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcast : Fin.cast (add_assoc p q r).symm (Fin.cast (add_assoc p q r) j) = j := by
        apply Fin.ext; simp
      rw [hcast]
      simpa using hj
  have hDc : Dᶜ.card = q + r := by rw [Finset.card_compl, Fintype.card_fin, hD]; omega
  let e : Fin (q + r) ↪o Fin (p + (q + r)) := Dᶜ.orderEmbOfFin hDc
  let C : Finset (Fin (q + r)) :=
    Finset.univ.filter fun i => c.1 (Fin.cast (add_assoc p q r).symm (e i)) = 1
  have hC : C.card = q := by
    refine Eq.trans ?_ c.2.2
    refine Finset.card_bij (fun i _ => Fin.cast (add_assoc p q r).symm (e i)) ?_ ?_ ?_
    · intro i hi; simpa [C] using hi
    · intro i1 _ i2 _ h
      exact e.injective (Fin.ext (by simpa using congrArg Fin.val h))
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjDc : Fin.cast (add_assoc p q r) j ∈ Dᶜ := by
        simp only [Finset.mem_compl, D, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcast : Fin.cast (add_assoc p q r).symm (Fin.cast (add_assoc p q r) j) = j := by
          apply Fin.ext; simp
        rw [hcast, hj]; decide
      have hmem : Fin.cast (add_assoc p q r) j ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hjDc
      rcases hmem with ⟨i, hi⟩
      refine ⟨i, ?_, ?_⟩
      · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, hi]
        have hcast : Fin.cast (add_assoc p q r).symm (Fin.cast (add_assoc p q r) j) = j := by
          apply Fin.ext; simp
        rw [hcast]; exact hj
      · rw [hi]; apply Fin.ext; simp
  (⟨C, hC⟩, ⟨D, hD⟩)

/-- Inverse of `sh3ToRight`. -/
def rightToSh3 {p q r : ℕ} (cd : Sh q r × Sh p (q + r)) : Sh3 p q r :=
  let C := cd.1; let D := cd.2
  have hDc : D.1ᶜ.card = q + r := by rw [Finset.card_compl, Fintype.card_fin, D.2]; omega
  let e : Fin (q + r) ↪o Fin (p + (q + r)) := D.1ᶜ.orderEmbOfFin hDc
  let c : Fin (p + q + r) → Fin 3 := fun j =>
    let j' : Fin (p + (q + r)) := Fin.cast (add_assoc p q r) j
    if j' ∈ D.1 then 0
    else if j' ∈ C.1.map e.toEmbedding then 1 else 2
  have hc_emb : ∀ i : Fin (q + r),
      c (Fin.cast (add_assoc p q r).symm (e i)) = if i ∈ C.1 then 1 else 2 := fun i => by
    have hmem : e i ∈ D.1ᶜ := D.1ᶜ.orderEmbOfFin_mem hDc i
    have hnd : e i ∉ D.1 := Finset.mem_compl.mp hmem
    have hcast : Fin.cast (add_assoc p q r) (Fin.cast (add_assoc p q r).symm (e i)) = e i := by
      apply Fin.ext; simp
    dsimp only [c]
    rw [hcast, if_neg hnd]
    have hiff : e i ∈ C.1.map e.toEmbedding ↔ i ∈ C.1 := by simp [Finset.mem_map]
    by_cases hi : i ∈ C.1
    · rw [if_pos (hiff.mpr hi), if_pos hi]
    · rw [if_neg (mt hiff.mp hi), if_neg hi]
  ⟨c, by
    refine Eq.trans ?_ D.2
    symm
    refine Finset.card_bij (fun j' _ => Fin.cast (add_assoc p q r).symm j') ?_ ?_ ?_
    · intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
      have hcast : Fin.cast (add_assoc p q r) (Fin.cast (add_assoc p q r).symm j') = j' := by
        apply Fin.ext; simp
      rw [hcast, if_pos hj']
    · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hj
      have hjD : Fin.cast (add_assoc p q r) j ∈ D.1 := by
        by_contra hnd; rw [if_neg hnd] at hj; split_ifs at hj <;> exact absurd hj (by decide)
      exact ⟨Fin.cast (add_assoc p q r) j, hjD, by apply Fin.ext; simp⟩,
    by
    refine Eq.trans ?_ C.2
    symm
    refine Finset.card_bij (fun i _ => Fin.cast (add_assoc p q r).symm (e i)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hc_emb, if_pos hi]
    · intro i1 _ i2 _ h; exact e.injective (Fin.ext (by simpa using congrArg Fin.val h))
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hnd : Fin.cast (add_assoc p q r) j ∉ D.1 := by
        intro hd; dsimp only [c] at hj; rw [if_pos hd] at hj; exact absurd hj (by decide)
      have hmem : Fin.cast (add_assoc p q r) j ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr hnd
      rcases hmem with ⟨i, hi⟩
      have hj_eq : j = Fin.cast (add_assoc p q r).symm (e i) := by
        rw [hi]; apply Fin.ext; simp
      rw [hj_eq, hc_emb] at hj
      have hiC : i ∈ C.1 := by by_contra hnc; rw [if_neg hnc] at hj; exact absurd hj (by decide)
      exact ⟨i, hiC, hj_eq.symm⟩⟩

lemma rightToSh3_apply_mem {p q r : ℕ} (cd : Sh q r × Sh p (q + r))
    {j' : Fin (p + (q + r))} (hj' : j' ∈ cd.2.1) :
    (rightToSh3 cd).1 (Fin.cast (add_assoc p q r).symm j') = 0 := by
  dsimp only [rightToSh3]
  have hcast : Fin.cast (add_assoc p q r) (Fin.cast (add_assoc p q r).symm j') = j' := by
    apply Fin.ext; simp
  rw [hcast, if_pos hj']

lemma rightToSh3_apply_emb {p q r : ℕ} (cd : Sh q r × Sh p (q + r))
    (hDc : cd.2.1ᶜ.card = q + r) (i : Fin (q + r)) :
    (rightToSh3 cd).1 (Fin.cast (add_assoc p q r).symm (cd.2.1ᶜ.orderEmbOfFin hDc i)) =
      if i ∈ cd.1.1 then 1 else 2 := by
  dsimp only [rightToSh3]
  have hcast : Fin.cast (add_assoc p q r)
      (Fin.cast (add_assoc p q r).symm (cd.2.1ᶜ.orderEmbOfFin hDc i)) =
      cd.2.1ᶜ.orderEmbOfFin hDc i := by apply Fin.ext; simp
  have hnd : cd.2.1ᶜ.orderEmbOfFin hDc i ∉ cd.2.1 :=
    Finset.mem_compl.mp (cd.2.1ᶜ.orderEmbOfFin_mem hDc i)
  rw [hcast, if_neg hnd]
  have hiff : cd.2.1ᶜ.orderEmbOfFin hDc i ∈
      cd.1.1.map (cd.2.1ᶜ.orderEmbOfFin hDc).toEmbedding ↔ i ∈ cd.1.1 := by
    simp [Finset.mem_map]
  by_cases hi : i ∈ cd.1.1
  · rw [if_pos (hiff.mpr hi), if_pos hi]
  · rw [if_neg (mt hiff.mp hi), if_neg hi]

lemma rightToSh3_eq_zero_iff {p q r : ℕ} (cd : Sh q r × Sh p (q + r))
    (j' : Fin (p + (q + r))) :
    (rightToSh3 cd).1 (Fin.cast (add_assoc p q r).symm j') = 0 ↔ j' ∈ cd.2.1 := by
  by_cases h : j' ∈ cd.2.1
  · rw [rightToSh3_apply_mem cd h]; simp [h]
  · have hDc : cd.2.1ᶜ.card = q + r := by rw [Finset.card_compl, Fintype.card_fin, cd.2.2]; omega
    have hmem : j' ∈ Set.range (cd.2.1ᶜ.orderEmbOfFin hDc) := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_compl.mpr h
    rcases hmem with ⟨i, rfl⟩
    rw [rightToSh3_apply_emb cd hDc i]
    simp only [h, iff_false]; split_ifs <;> decide

lemma sh3ToRight_bijective (p q r : ℕ) :
    Function.Bijective (sh3ToRight (p := p) (q := q) (r := r)) := by
  refine ⟨?_, ?_⟩
  · intro c1 c2 h
    have hD : (sh3ToRight c1).2 = (sh3ToRight c2).2 := congrArg Prod.snd h
    have hC : (sh3ToRight c1).1 = (sh3ToRight c2).1 := congrArg Prod.fst h
    apply Subtype.ext; funext j
    let j' : Fin (p + (q + r)) := Fin.cast (add_assoc p q r) j
    have hcast : Fin.cast (add_assoc p q r).symm j' = j := by apply Fin.ext; simp [j']
    have hD_mem : (c1.1 j = 0) ↔ (c2.1 j = 0) := by
      have := congrArg (fun S : Sh p (q + r) => j' ∈ S.1) hD
      simpa [sh3ToRight, hcast] using this
    by_cases hj : c1.1 j = 0
    · exact hj.trans (hD_mem.mp hj).symm
    · have hjDc : j' ∈ (sh3ToRight c1).2.1ᶜ := by
        simp only [Finset.mem_compl, sh3ToRight, Finset.mem_filter, Finset.mem_univ, true_and,
          hcast]
        exact hj
      have hDc1 : (sh3ToRight c1).2.1ᶜ.card = q + r := by
        rw [Finset.card_compl, Fintype.card_fin, (sh3ToRight c1).2.2]; omega
      have hDc2 : (sh3ToRight c2).2.1ᶜ.card = q + r := by
        rw [Finset.card_compl, Fintype.card_fin, (sh3ToRight c2).2.2]; omega
      have hmem : j' ∈ Set.range ((sh3ToRight c1).2.1ᶜ.orderEmbOfFin hDc1) := by
        rw [Finset.range_orderEmbOfFin]; exact hjDc
      rcases hmem with ⟨i, hi⟩
      have heeq : (sh3ToRight c1).2.1ᶜ.orderEmbOfFin hDc1 i =
          (sh3ToRight c2).2.1ᶜ.orderEmbOfFin hDc2 i :=
        orderEmbOfFin_congr _ _ (congrArg (fun S : Sh p (q + r) => S.1ᶜ) hD) i
      have hC_mem : (c1.1 (Fin.cast (add_assoc p q r).symm
            ((sh3ToRight c1).2.1ᶜ.orderEmbOfFin hDc1 i)) = 1) ↔
          (c2.1 (Fin.cast (add_assoc p q r).symm
            ((sh3ToRight c2).2.1ᶜ.orderEmbOfFin hDc2 i)) = 1) := by
        have := congrArg (fun S : Sh q r => i ∈ S.1) hC
        simpa [sh3ToRight] using this
      rw [← heeq, hi, hcast] at hC_mem
      have hj2 : c2.1 j ≠ 0 := fun h0 => hj (hD_mem.mpr h0)
      rcases fin3_cases (c1.1 j) with h1 | h1 | h1 <;>
        rcases fin3_cases (c2.1 j) with h2 | h2 | h2 <;>
        simp_all
  · intro cd
    refine ⟨rightToSh3 cd, ?_⟩
    have hD : (sh3ToRight (rightToSh3 cd)).2 = cd.2 := by
      apply Subtype.ext; ext j'
      change j' ∈ Finset.univ.filter (fun x =>
          (rightToSh3 cd).1 (Fin.cast (add_assoc p q r).symm x) = 0) ↔ j' ∈ cd.2.1
      rw [Finset.mem_filter]
      exact ⟨fun h => (rightToSh3_eq_zero_iff cd j').mp h.2,
        fun h => ⟨Finset.mem_univ _, (rightToSh3_eq_zero_iff cd j').mpr h⟩⟩
    apply Prod.ext _ hD
    apply Subtype.ext; ext i
    have hDc1 : (sh3ToRight (rightToSh3 cd)).2.1ᶜ.card = q + r := by
      rw [Finset.card_compl, Fintype.card_fin, (sh3ToRight (rightToSh3 cd)).2.2]; omega
    have hDc2 : cd.2.1ᶜ.card = q + r := by
      rw [Finset.card_compl, Fintype.card_fin, cd.2.2]; omega
    change i ∈ Finset.univ.filter (fun x =>
        (rightToSh3 cd).1 (Fin.cast (add_assoc p q r).symm
          ((sh3ToRight (rightToSh3 cd)).2.1ᶜ.orderEmbOfFin hDc1 x)) = 1) ↔ i ∈ cd.1.1
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    have heeq : (sh3ToRight (rightToSh3 cd)).2.1ᶜ.orderEmbOfFin hDc1 i =
        cd.2.1ᶜ.orderEmbOfFin hDc2 i :=
      orderEmbOfFin_congr _ _ (congrArg (fun S : Sh p (q + r) => S.1ᶜ) hD) i
    rw [heeq, rightToSh3_apply_emb cd hDc2 i]
    split_ifs with h <;> simp [h]

/-- Key `orderEmbOfFin` prefix-count lemma: elements `i` with `i < (S.filter (· < k)).card`
map bijectively under `S.orderEmbOfFin hS` onto `S.filter (· < k)`. -/
lemma orderEmbOfFin_lt_iff_val_lt {N m : ℕ} (S : Finset (Fin N)) (hS : S.card = m)
    (k : Fin (N + 1)) (i : Fin m) :
    i.val < (S.filter fun j => j.val < k.val).card ↔ (S.orderEmbOfFin hS i).val < k.val := by
  let e := S.orderEmbOfFin hS
  let F := S.filter fun j => j.val < k.val
  constructor
  · intro hi
    by_contra hge
    have hge' : k.val ≤ (e i).val := not_lt.mp hge
    have hle : F.card ≤ i.val := by
      have hsub : F ⊆ (Finset.univ.filter fun r : Fin m => r.val < i.val).map e.toEmbedding := by
        intro j hj
        simp only [F, Finset.mem_filter] at hj
        have hmem : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj.1
        rcases hmem with ⟨r, rfl⟩
        rw [Finset.mem_map]
        refine ⟨r, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlt : e r < e i := Fin.lt_def.mpr (lt_of_lt_of_le hj.2 hge')
        exact e.lt_iff_lt.mp hlt
      calc F.card ≤ ((Finset.univ.filter fun r : Fin m => r.val < i.val).map e.toEmbedding).card :=
            Finset.card_le_card hsub
        _ = (Finset.univ.filter fun r : Fin m => r.val < i.val).card := Finset.card_map _
        _ = i.val := by
            have hbij : (Finset.univ.filter fun r : Fin m => r.val < i.val).card =
                (Finset.range i.val).card := by
              refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
              · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                exact Finset.mem_range.mpr hr
              · intro r1 _ r2 _ h; exact Fin.ext h
              · intro a ha; rw [Finset.mem_range] at ha
                have := i.isLt
                refine ⟨⟨a, by omega⟩, ?_, rfl⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ha
            rw [hbij, Finset.card_range]
    exact absurd hi (not_lt.mpr hle)
  · intro hlt
    have hsub : (Finset.univ.filter fun r : Fin m => r.val ≤ i.val).map e.toEmbedding ⊆ F := by
      intro j hj
      rw [Finset.mem_map] at hj
      rcases hj with ⟨r, hr, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [F, Finset.mem_filter]
      refine ⟨S.orderEmbOfFin_mem hS r, ?_⟩
      have hle : (e r).val ≤ (e i).val := e.monotone (show r ≤ i from hr)
      exact lt_of_le_of_lt hle hlt
    have hcard : i.val + 1 ≤ F.card := by
      calc i.val + 1 = (Finset.range (i.val + 1)).card := (Finset.card_range _).symm
        _ = (Finset.univ.filter fun r : Fin m => r.val ≤ i.val).card := by
            symm
            refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
            · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              exact Finset.mem_range.mpr (Nat.lt_succ_of_le hr)
            · intro r1 _ r2 _ h; exact Fin.ext h
            · intro a ha; rw [Finset.mem_range] at ha
              have := i.isLt
              refine ⟨⟨a, by omega⟩, ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact Nat.le_of_lt_succ ha
        _ = ((Finset.univ.filter fun r : Fin m => r.val ≤ i.val).map e.toEmbedding).card :=
            (Finset.card_map _).symm
        _ ≤ F.card := Finset.card_le_card hsub
    exact Nat.lt_of_succ_le hcard

/-- Associativity pointwise match on `Sh3 p q r`: the left and right 2-step shuffle maps agree
on every `c : Sh3 p q r`! -/
lemma shMap_assoc_pointwise {p q r : ℕ} (c : Sh3 p q r) :
    let ab := sh3ToLeft c
    let cd := sh3ToRight c
    ((⟨fun x : (Simplex p × Simplex q) × Simplex r => (x.1.1, (x.1.2, x.2)),
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩ :
        C((Simplex p × Simplex q) × Simplex r, Simplex p × (Simplex q × Simplex r))).comp
      (((shMap ab.1).prodMap (ContinuousMap.id _)).comp (shMap ab.2))) =
    ((((ContinuousMap.id _).prodMap (shMap cd.1)).comp (shMap cd.2)).comp
      (castSimplex (add_assoc p q r))) := by
  intro ab cd
  have h1 : ∀ k : Fin (p + q + r + 1),
      (shX ab.1 (shX ab.2 k)).val = (Finset.univ.filter fun j : Fin (p + q + r) =>
        c.1 j = 0 ∧ j.val < k.val).card := fun k => by
    change (ab.1.1.filter fun i => i.val < (shX ab.2 k).val).card = _
    let e := ab.2.1.orderEmbOfFin ab.2.2
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hc0 : c.1 (e i) = 0 := by simpa [e, ab, sh3ToLeft] using hi.1
      have hlt : (e i).val < k.val := (orderEmbOfFin_lt_iff_val_lt ab.2.1 ab.2.2 k i).mp hi.2
      exact ⟨hc0, hlt⟩
    · intro i1 _ i2 _ h; exact e.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjB : j ∈ ab.2.1 := by simp [ab, sh3ToLeft, hj.1]
      have hmem : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hjB
      rcases hmem with ⟨i, rfl⟩
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter]
      exact ⟨by simpa [e, ab, sh3ToLeft] using hj.1,
        (orderEmbOfFin_lt_iff_val_lt ab.2.1 ab.2.2 k i).mpr hj.2⟩
  have h2 : ∀ k : Fin (p + q + r + 1),
      (shY ab.1 (shX ab.2 k)).val = (Finset.univ.filter fun j : Fin (p + q + r) =>
        c.1 j = 1 ∧ j.val < k.val).card := fun k => by
    change (ab.1.1ᶜ.filter fun i => i.val < (shX ab.2 k).val).card = _
    let e := ab.2.1.orderEmbOfFin ab.2.2
    refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and] at hi ⊢
      have hne2 : c.1 (e i) ≠ 2 := by
        have hmem := ab.2.1.orderEmbOfFin_mem ab.2.2 i
        have hmem' : e i ∈ ab.2.1 := hmem
        simp only [ab, sh3ToLeft, Finset.mem_filter, Finset.mem_univ, true_and] at hmem'
        exact hmem'
      have hne0 : c.1 (e i) ≠ 0 := by simpa [e, ab, sh3ToLeft] using hi.1
      have hc1 : c.1 (e i) = 1 := by
        rcases fin3_cases (c.1 (e i)) with h | h | h <;> simp_all
      have hlt : (e i).val < k.val := (orderEmbOfFin_lt_iff_val_lt ab.2.1 ab.2.2 k i).mp hi.2
      exact ⟨hc1, hlt⟩
    · intro i1 _ i2 _ h; exact e.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjB : j ∈ ab.2.1 := by simp [ab, sh3ToLeft, hj.1]
      have hmem : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hjB
      rcases hmem with ⟨i, rfl⟩
      refine ⟨i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_compl]
      exact ⟨by
          have : c.1 (e i) = 1 := hj.1
          simp only [ab, sh3ToLeft, Finset.mem_filter, Finset.mem_univ, true_and]
          change ¬ c.1 (e i) = 0
          rw [this]; decide,
        (orderEmbOfFin_lt_iff_val_lt ab.2.1 ab.2.2 k i).mpr hj.2⟩
  have h3 : ∀ k : Fin (p + q + r + 1),
      (shY ab.2 k).val = (Finset.univ.filter fun j : Fin (p + q + r) =>
        c.1 j = 2 ∧ j.val < k.val).card := fun k => by
    change (ab.2.1ᶜ.filter fun j => j.val < k.val).card = _
    congr 1; ext j; simp [ab, sh3ToLeft]
  -- Now compute right-side coordinates at k' = Fin.cast _ k
  have hDc : cd.2.1ᶜ.card = q + r := by rw [Finset.card_compl, Fintype.card_fin, cd.2.2]; omega
  let eR := cd.2.1ᶜ.orderEmbOfFin hDc
  have hr1 : ∀ k : Fin (p + q + r + 1),
      (shX cd.2 (Fin.cast (congrArg (· + 1) (add_assoc p q r)) k)).val =
        (Finset.univ.filter fun j : Fin (p + q + r) =>
          c.1 j = 0 ∧ j.val < k.val).card := fun k => by
    change (cd.2.1.filter fun j' => j'.val < k.val).card = _
    refine Finset.card_bij (fun j' _ => Fin.cast (add_assoc p q r).symm j') ?_ ?_ ?_
    · intro j' hj'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cd, sh3ToRight] at hj' ⊢
      exact ⟨hj'.1, by simpa using hj'.2⟩
    · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨Fin.cast (add_assoc p q r) j, ?_, by apply Fin.ext; simp⟩
      simp only [Finset.mem_filter, cd, sh3ToRight, Finset.mem_univ, true_and]
      have hcast : Fin.cast (add_assoc p q r).symm (Fin.cast (add_assoc p q r) j) = j := by
        apply Fin.ext; simp
      rw [hcast]
      exact ⟨hj.1, by simpa using hj.2⟩
  have hr2 : ∀ k : Fin (p + q + r + 1),
      (shX cd.1 (shY cd.2 (Fin.cast (congrArg (· + 1) (add_assoc p q r)) k))).val =
        (Finset.univ.filter fun j : Fin (p + q + r) =>
          c.1 j = 1 ∧ j.val < k.val).card := fun k => by
    let k' := Fin.cast (congrArg (· + 1) (add_assoc p q r)) k
    change (cd.1.1.filter fun i => i.val < (shY cd.2 k').val).card = _
    refine Finset.card_bij (fun i _ => Fin.cast (add_assoc p q r).symm (eR i)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hc1 : c.1 (Fin.cast (add_assoc p q r).symm (eR i)) = 1 := by
        simpa [cd, sh3ToRight, eR] using hi.1
      have hlt : (eR i).val < k'.val := (orderEmbOfFin_lt_iff_val_lt cd.2.1ᶜ hDc k' i).mp hi.2
      exact ⟨hc1, by simpa [k'] using hlt⟩
    · intro i1 _ i2 _ h; exact eR.injective (Fin.ext (by simpa using congrArg Fin.val h))
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjDc : Fin.cast (add_assoc p q r) j ∈ cd.2.1ᶜ := by
        simp only [Finset.mem_compl, cd, sh3ToRight, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcast : Fin.cast (add_assoc p q r).symm (Fin.cast (add_assoc p q r) j) = j := by
          apply Fin.ext; simp
        rw [hcast, hj.1]; decide
      have hmem : Fin.cast (add_assoc p q r) j ∈ Set.range eR := by
        rw [Finset.range_orderEmbOfFin]; exact hjDc
      rcases hmem with ⟨i, hi⟩
      have hjeq : Fin.cast (add_assoc p q r).symm (eR i) = j := by rw [hi]; apply Fin.ext; simp
      refine ⟨i, ?_, hjeq⟩
      simp only [Finset.mem_filter]
      refine ⟨?_, (orderEmbOfFin_lt_iff_val_lt cd.2.1ᶜ hDc k' i).mpr
        (by rw [hi]; simpa [k'] using hj.2)⟩
      simp only [cd, sh3ToRight, Finset.mem_filter, Finset.mem_univ, true_and]
      change c.1 (Fin.cast (add_assoc p q r).symm (eR i)) = 1
      rw [hjeq]; exact hj.1
  have hr3 : ∀ k : Fin (p + q + r + 1),
      (shY cd.1 (shY cd.2 (Fin.cast (congrArg (· + 1) (add_assoc p q r)) k))).val =
        (Finset.univ.filter fun j : Fin (p + q + r) =>
          c.1 j = 2 ∧ j.val < k.val).card := fun k => by
    let k' := Fin.cast (congrArg (· + 1) (add_assoc p q r)) k
    change (cd.1.1ᶜ.filter fun i => i.val < (shY cd.2 k').val).card = _
    refine Finset.card_bij (fun i _ => Fin.cast (add_assoc p q r).symm (eR i)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and] at hi ⊢
      have hne0 : c.1 (Fin.cast (add_assoc p q r).symm (eR i)) ≠ 0 := by
        have hmem : eR i ∈ cd.2.1ᶜ := cd.2.1ᶜ.orderEmbOfFin_mem hDc i
        simp only [Finset.mem_compl, cd, sh3ToRight, Finset.mem_filter, Finset.mem_univ,
          true_and] at hmem
        exact hmem
      have hne1 : c.1 (Fin.cast (add_assoc p q r).symm (eR i)) ≠ 1 := by
        simpa [cd, sh3ToRight, eR] using hi.1
      have hc2 : c.1 (Fin.cast (add_assoc p q r).symm (eR i)) = 2 := by
        rcases fin3_cases (c.1 (Fin.cast (add_assoc p q r).symm (eR i))) with h | h | h <;> simp_all
      have hlt : (eR i).val < k'.val := (orderEmbOfFin_lt_iff_val_lt cd.2.1ᶜ hDc k' i).mp hi.2
      exact ⟨hc2, by simpa [k'] using hlt⟩
    · intro i1 _ i2 _ h; exact eR.injective (Fin.ext (by simpa using congrArg Fin.val h))
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hjDc : Fin.cast (add_assoc p q r) j ∈ cd.2.1ᶜ := by
        simp only [Finset.mem_compl, cd, sh3ToRight, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcast : Fin.cast (add_assoc p q r).symm (Fin.cast (add_assoc p q r) j) = j := by
          apply Fin.ext; simp
        rw [hcast, hj.1]; decide
      have hmem : Fin.cast (add_assoc p q r) j ∈ Set.range eR := by
        rw [Finset.range_orderEmbOfFin]; exact hjDc
      rcases hmem with ⟨i, hi⟩
      have hjeq : Fin.cast (add_assoc p q r).symm (eR i) = j := by rw [hi]; apply Fin.ext; simp
      refine ⟨i, ?_, hjeq⟩
      simp only [Finset.mem_filter, Finset.mem_compl]
      refine ⟨?_, (orderEmbOfFin_lt_iff_val_lt cd.2.1ᶜ hDc k' i).mpr
        (by rw [hi]; simpa [k'] using hj.2)⟩
      simp only [cd, sh3ToRight, Finset.mem_filter, Finset.mem_univ, true_and]
      change ¬ c.1 (Fin.cast (add_assoc p q r).symm (eR i)) = 1
      rw [hjeq, hj.1]; decide
  apply ContinuousMap.ext; intro t
  apply Prod.ext
  · change ((affMap fun k => stdVertex (shX ab.1 k)).comp
        (affMap fun k => stdVertex (shX ab.2 k))) t =
      ((affMap fun k => stdVertex (shX cd.2 k)).comp (castSimplex (add_assoc p q r))) t
    rw [affMap_comp, affMap_comp_castSimplex]
    apply congrArg (fun f => affMap f t); funext k; rw [affMap_apply_stdVertex]
    apply congrArg stdVertex; apply Fin.ext; rw [h1 k, hr1 k]
  · apply Prod.ext
    · change ((affMap fun k => stdVertex (shY ab.1 k)).comp
          (affMap fun k => stdVertex (shX ab.2 k))) t =
        (((affMap fun k => stdVertex (shX cd.1 k)).comp
          (affMap fun k => stdVertex (shY cd.2 k))).comp (castSimplex (add_assoc p q r))) t
      rw [affMap_comp, affMap_comp, affMap_comp_castSimplex]
      apply congrArg (fun f => affMap f t); funext k
      rw [affMap_apply_stdVertex, affMap_apply_stdVertex]
      apply congrArg stdVertex; apply Fin.ext; rw [h2 k, hr2 k]
    · change (affMap fun k => stdVertex (shY ab.2 k)) t =
        (((affMap fun k => stdVertex (shY cd.1 k)).comp
          (affMap fun k => stdVertex (shY cd.2 k))).comp (castSimplex (add_assoc p q r))) t
      rw [affMap_comp, affMap_comp_castSimplex]
      apply congrArg (fun f => affMap f t); funext k; rw [affMap_apply_stdVertex]
      apply congrArg stdVertex; apply Fin.ext; rw [h3 k, hr3 k]

/-! #### Exact Leibniz Rule for `shMap` over `ZMod 2` -/
/-! #### Exact Leibniz Rule for `shMap` over `ZMod 2` (modularized) -/

/-- Horizontal face condition for `(A, r)` in `Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2)`. -/
def shIsHoriz {p q : ℕ} (ar : Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2)) : Prop :=
  (ar.2.val = 0 ∧ (⟨0, by omega⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1) ∨
  (ar.2.val = p + 1 + (q + 1) ∧
    (⟨p + 1 + q, by omega⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1) ∨
  (∃ (h1 : 0 < ar.2.val) (h2 : ar.2.val < p + 1 + (q + 1)),
    (⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1 ∧
    (⟨ar.2.val, h2⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1)

/-- Vertical face condition for `(A, r)`. -/
def shIsVert {p q : ℕ} (ar : Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2)) : Prop :=
  (ar.2.val = 0 ∧ (⟨0, by omega⟩ : Fin (p + 1 + (q + 1))) ∉ ar.1.1) ∨
  (ar.2.val = p + 1 + (q + 1) ∧
    (⟨p + 1 + q, by omega⟩ : Fin (p + 1 + (q + 1))) ∉ ar.1.1) ∨
  (∃ (h1 : 0 < ar.2.val) (h2 : ar.2.val < p + 1 + (q + 1)),
    (⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1))) ∉ ar.1.1 ∧
    (⟨ar.2.val, h2⟩ : Fin (p + 1 + (q + 1))) ∉ ar.1.1)

/-- Interior corner condition for `(A, r)`. -/
def shIsCorner {p q : ℕ} (ar : Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2)) : Prop :=
  ∃ (h1 : 0 < ar.2.val) (h2 : ar.2.val < p + 1 + (q + 1)),
    ((⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1 ↔
      (⟨ar.2.val, h2⟩ : Fin (p + 1 + (q + 1))) ∉ ar.1.1)

/-- Corner terms cancel in pairs in `ZMod 2`. -/
lemma shMap_corner_sum_zero (p q : ℕ) [DecidablePred (shIsCorner (p := p) (q := q))]
    {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (F : C(Simplex (p + 1 + q), Simplex (p + 1) × Simplex (q + 1)) → M) :
    ∑ ar ∈ Finset.univ.filter (shIsCorner (p := p) (q := q)),
      F ((shMap ar.1).comp (faceMap ar.2)) = 0 := by
  let P : Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2) → Prop := fun ar =>
    if h : 0 < ar.2.val ∧ ar.2.val < p + 1 + (q + 1) then
      (⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1
    else False
  let τ : Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2) →
      Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2) := fun ar =>
    if h : 0 < ar.2.val ∧ ar.2.val < p + 1 + (q + 1) then
      let sw := Equiv.swap
        (⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1)))
        (⟨ar.2.val, h.2⟩ : Fin (p + 1 + (q + 1)))
      (⟨ar.1.1.map sw.toEmbedding, by rw [Finset.card_map, ar.1.2]⟩, ar.2)
    else ar
  refine zmod2_sum_eq_zero_of_involution (Finset.univ.filter (shIsCorner (p := p) (q := q)))
    P τ (fun ar => F ((shMap ar.1).comp (faceMap ar.2))) ?_ ?_ ?_ ?_
  · intro ar har
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shIsCorner] at har ⊢
    rcases har with ⟨h1, h2, hiff⟩
    have hτ : τ ar = (⟨ar.1.1.map (Equiv.swap (⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1)))
        ⟨ar.2.val, h2⟩).toEmbedding, by rw [Finset.card_map, ar.1.2]⟩, ar.2) := dif_pos ⟨h1, h2⟩
    rw [hτ]
    refine ⟨h1, h2, ?_⟩
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨x, hx, hxe⟩ ⟨y, hy, hye⟩
      have hx' : x = ⟨ar.2.val, h2⟩ :=
        (Equiv.swap _ _).injective (hxe.trans (Equiv.swap_apply_right _ _).symm)
      have hy' : y = ⟨ar.2.val - 1, by omega⟩ :=
        (Equiv.swap _ _).injective (hye.trans (Equiv.swap_apply_left _ _).symm)
      rw [hx'] at hx; rw [hy'] at hy
      exact (hiff.mp hy) hx
    · intro hnm
      have hna : (⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1))) ∉ ar.1.1 :=
        fun ha => hnm ⟨⟨ar.2.val - 1, by omega⟩, ha, Equiv.swap_apply_left _ _⟩
      have hb : (⟨ar.2.val, h2⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1 := by
        by_contra hnb; exact hna (hiff.mpr hnb)
      exact ⟨⟨ar.2.val, h2⟩, hb, Equiv.swap_apply_right _ _⟩
  · intro ar har
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shIsCorner] at har
    rcases har with ⟨h1, h2, _⟩
    have hτ : τ ar = (⟨ar.1.1.map (Equiv.swap (⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1)))
        ⟨ar.2.val, h2⟩).toEmbedding, by rw [Finset.card_map, ar.1.2]⟩, ar.2) := dif_pos ⟨h1, h2⟩
    rw [hτ]
    dsimp only [τ]; rw [dif_pos ⟨h1, h2⟩]
    refine Prod.ext ?_ rfl
    apply Subtype.ext; ext x
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
    · intro hx; exact ⟨_, ⟨x, hx, rfl⟩, Equiv.swap_apply_self _ _ _⟩
  · intro ar har
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shIsCorner] at har
    rcases har with ⟨h1, h2, hiff⟩
    have hτ : τ ar = (⟨ar.1.1.map (Equiv.swap (⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1)))
        ⟨ar.2.val, h2⟩).toEmbedding, by rw [Finset.card_map, ar.1.2]⟩, ar.2) := dif_pos ⟨h1, h2⟩
    rw [hτ]
    dsimp only [P]; rw [dif_pos ⟨h1, h2⟩, dif_pos ⟨h1, h2⟩]
    simp only [Finset.mem_map, Equiv.toEmbedding_apply]
    constructor
    · intro ha ⟨x, hx, hxe⟩
      have hx' : x = ⟨ar.2.val, h2⟩ :=
        (Equiv.swap _ _).injective (hxe.trans (Equiv.swap_apply_right _ _).symm)
      rw [hx'] at hx; exact (hiff.mp ha) hx
    · intro hnm
      by_contra hna
      have hb : (⟨ar.2.val, h2⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1 := by
        by_contra hnb; exact hna (hiff.mpr hnb)
      exact hnm ⟨⟨ar.2.val, h2⟩, hb, Equiv.swap_apply_right _ _⟩
  · intro ar har
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, shIsCorner] at har
    rcases har with ⟨h1lt, h2lt, _⟩
    dsimp only [τ]; rw [dif_pos ⟨h1lt, h2lt⟩]
    congr 1
    rw [shMap_comp_faceMap_direct, shMap_comp_faceMap_direct]
    let sw := Equiv.swap
      (⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1)))
      (⟨ar.2.val, h2lt⟩ : Fin (p + 1 + (q + 1)))
    have hsw_lt : ∀ (k : Fin (p + 1 + q + 1)) (j : Fin (p + 1 + (q + 1))),
        (sw j).val < (ar.2.succAbove k).val ↔ j.val < (ar.2.succAbove k).val := by
      intro k j
      have hk := succAbove_val ar.2 k
      dsimp only [sw]
      by_cases h1 : j = ⟨ar.2.val - 1, by omega⟩
      · subst h1; rw [Equiv.swap_apply_left, hk]; dsimp only; split_ifs <;> omega
      · by_cases h2 : j = ⟨ar.2.val, h2lt⟩
        · subst h2; rw [Equiv.swap_apply_right, hk]; dsimp only; split_ifs <;> omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hXeq : ∀ k : Fin (p + 1 + q + 1),
        shX ⟨ar.1.1.map sw.toEmbedding, by rw [Finset.card_map, ar.1.2]⟩ (ar.2.succAbove k) =
        shX ar.1 (ar.2.succAbove k) := by
      intro k; apply Fin.ext
      change ((ar.1.1.map sw.toEmbedding).filter fun j => j.val < (ar.2.succAbove k).val).card =
        (ar.1.1.filter fun j => j.val < (ar.2.succAbove k).val).card
      refine Finset.card_bij (fun j _ => sw j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply] at hj ⊢
        rcases hj.1 with ⟨x, hx, rfl⟩
        rw [Equiv.swap_apply_self]
        exact ⟨hx, (hsw_lt k x).mp hj.2⟩
      · intro j1 _ j2 _ h; exact sw.injective h
      · intro x hx
        simp only [Finset.mem_filter] at hx
        refine ⟨sw x, ?_, Equiv.swap_apply_self _ _ _⟩
        simp only [Finset.mem_filter, Finset.mem_map, Equiv.toEmbedding_apply]
        exact ⟨⟨x, hx.1, rfl⟩, (hsw_lt k x).mpr hx.2⟩
    have hYeq : ∀ k : Fin (p + 1 + q + 1),
        shY ⟨ar.1.1.map sw.toEmbedding, by rw [Finset.card_map, ar.1.2]⟩ (ar.2.succAbove k) =
        shY ar.1 (ar.2.succAbove k) := by
      intro k; apply Fin.ext
      change ((ar.1.1.map sw.toEmbedding)ᶜ.filter fun j => j.val < (ar.2.succAbove k).val).card =
        (ar.1.1ᶜ.filter fun j => j.val < (ar.2.succAbove k).val).card
      refine Finset.card_bij (fun j _ => sw j) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_map,
          Equiv.toEmbedding_apply] at hj ⊢
        exact ⟨fun h => hj.1 ⟨sw j, h, Equiv.swap_apply_self _ _ _⟩, (hsw_lt k j).mpr hj.2⟩
      · intro j1 _ j2 _ h; exact sw.injective h
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_compl] at hx
        refine ⟨sw x, ?_, Equiv.swap_apply_self _ _ _⟩
        simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_map, Equiv.toEmbedding_apply]
        refine ⟨?_, (hsw_lt k x).mpr hx.2⟩
        rintro ⟨y, hy, hyx⟩
        exact hx.1 (sw.injective hyx ▸ hy)
    apply ContinuousMap.ext; intro t
    apply Prod.ext
    · change affMap (fun k => stdVertex (shX ⟨ar.1.1.map sw.toEmbedding, _⟩ (ar.2.succAbove k))) t =
        affMap (fun k => stdVertex (shX ar.1 (ar.2.succAbove k))) t
      apply congrArg (fun f => affMap f t); funext k; rw [hXeq k]
    · change affMap (fun k => stdVertex (shY ⟨ar.1.1.map sw.toEmbedding, _⟩ (ar.2.succAbove k))) t =
        affMap (fun k => stdVertex (shY ar.1 (ar.2.succAbove k))) t
      apply congrArg (fun f => affMap f t); funext k; rw [hYeq k]

/-- Position in `Fin (p + 1 + (q + 1))` dropped by a horizontal boundary face `r`. -/
def shHorizPos {p q : ℕ} (r : Fin (p + 1 + q + 2)) : Fin (p + 1 + (q + 1)) :=
  if h : r.val < p + 1 + (q + 1) then ⟨r.val, h⟩ else ⟨p + 1 + q, by omega⟩

/-- Preimage shuffle `B : Finset (Fin (p + (q + 1)))` obtained by deleting `pos` from `A`. -/
def shDelPos {p q : ℕ} (A : Finset (Fin (p + 1 + (q + 1))))
    (pos : Fin (p + 1 + (q + 1))) : Finset (Fin (p + (q + 1))) :=
  Finset.univ.filter fun j =>
    Fin.cast (by omega : p + (q + 1) + 1 = p + 1 + (q + 1))
      ((pos.cast (by omega : p + 1 + (q + 1) = p + (q + 1) + 1)).succAbove j) ∈ A

lemma shDelPos_card {p q : ℕ} (A : Sh (p + 1) (q + 1)) (pos : Fin (p + 1 + (q + 1)))
    (hpos : pos ∈ A.1) : (shDelPos A.1 pos).card = p := by
  have hcard_erase : (A.1.erase pos).card = p := by
    rw [Finset.card_erase_of_mem hpos, A.2]; omega
  refine Eq.trans ?_ hcard_erase
  refine Finset.card_bij
    (fun j _ => Fin.cast (by omega : p + (q + 1) + 1 = p + 1 + (q + 1))
      ((pos.cast (by omega : p + 1 + (q + 1) = p + (q + 1) + 1)).succAbove j)) ?_ ?_ ?_
  · intro j hj
    simp only [shDelPos, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine Finset.mem_erase.mpr ⟨?_, hj⟩
    intro heq
    exact Fin.succAbove_ne (pos.cast (by omega)) j
      (Fin.ext (by simpa using congrArg Fin.val heq))
  · intro j1 _ j2 _ heq
    exact Fin.succAbove_right_injective (Fin.ext (by simpa using congrArg Fin.val heq))
  · intro x hx
    rw [Finset.mem_erase] at hx
    have hne : Fin.cast (by omega : p + 1 + (q + 1) = p + (q + 1) + 1) x ≠
        pos.cast (by omega) := fun heq => hx.1 (Fin.ext (by simpa using congrArg Fin.val heq))
    rcases Fin.exists_succAbove_eq hne with ⟨j, hj⟩
    have hxj : Fin.cast (by omega : p + (q + 1) + 1 = p + 1 + (q + 1))
        ((pos.cast (by omega)).succAbove j) = x := by rw [hj]; apply Fin.ext; simp
    refine ⟨j, ?_, hxj⟩
    simp only [shDelPos, Finset.mem_filter, Finset.mem_univ, true_and, hxj]
    exact hx.2

/-- Inverse vertex index `r` from `(i, B) ∈ Fin (p + 2) × Sh p (q + 1)`. -/
def shHorizR {p q : ℕ} (ib : Fin (p + 2) × Sh p (q + 1)) : Fin (p + 1 + q + 2) :=
  if h0 : ib.1.val = 0 then ⟨0, by omega⟩
  else if hl : ib.1.val = p + 1 then ⟨p + 1 + (q + 1), by omega⟩
  else
    let b := ib.2.1.orderEmbOfFin ib.2.2 ⟨ib.1.val - 1, by omega⟩
    ⟨b.val + 1, by omega⟩

lemma shHorizPos_mem {p q : ℕ} (ar : Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2))
    (har : shIsHoriz ar) : shHorizPos ar.2 ∈ ar.1.1 := by
  dsimp only [shHorizPos]
  rcases har with ⟨h0, ha⟩ | ⟨hl, ha⟩ | ⟨_, h2, _, hb⟩
  · rw [dif_pos (by omega)]; convert ha using 1; apply Fin.ext; simp [h0]
  · rw [dif_neg (by omega)]; exact ha
  · rw [dif_pos h2]; exact hb

lemma shHoriz_r_recover {p q : ℕ} (ar : Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2))
    (har : shIsHoriz ar) (hpos : shHorizPos ar.2 ∈ ar.1.1) :
    ar.2 = shHorizR (shX ar.1 ar.2, ⟨shDelPos ar.1.1 (shHorizPos ar.2),
      shDelPos_card ar.1 (shHorizPos ar.2) hpos⟩) := by
  let B : Sh p (q + 1) := ⟨shDelPos ar.1.1 (shHorizPos ar.2),
    shDelPos_card ar.1 (shHorizPos ar.2) hpos⟩
  dsimp only [shHorizR]
  rcases har with ⟨h0, _⟩ | ⟨hl, _⟩ | ⟨hm1, hm2, ha, hb⟩
  · have hx0 : (shX ar.1 ar.2).val = 0 := by
      change (ar.1.1.filter fun j => j.val < ar.2.val).card = 0; rw [h0]; simp
    rw [dif_pos hx0]; exact Fin.ext h0
  · have hxp : (shX ar.1 ar.2).val = p + 1 := by
      change (ar.1.1.filter fun j => j.val < ar.2.val).card = p + 1
      have : ar.1.1.filter (fun j => j.val < ar.2.val) = ar.1.1 := by
        ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; rw [hl]; exact j.isLt
      rw [this, ar.1.2]
    rw [dif_neg (by omega), dif_pos hxp]; exact Fin.ext hl
  · have hx_pos : 0 < (shX ar.1 ar.2).val := by
      change 0 < (ar.1.1.filter fun j => j.val < ar.2.val).card
      exact Finset.card_pos.mpr ⟨⟨ar.2.val - 1, by omega⟩,
        Finset.mem_filter.mpr ⟨ha, by dsimp; omega⟩⟩
    have hx_lt : (shX ar.1 ar.2).val < p + 1 := by
      change (ar.1.1.filter fun j => j.val < ar.2.val).card < p + 1
      refine lt_of_lt_of_eq ?_ ar.1.2
      refine Finset.card_lt_card ⟨Finset.filter_subset _ _, ?_⟩
      intro hsub; have hmem := hsub hb; simp at hmem
    rw [dif_neg (by omega), dif_neg (by omega)]
    apply Fin.ext
    dsimp only
    let b0 : Fin (p + (q + 1)) := ⟨ar.2.val - 1, by omega⟩
    have hb0_mem : b0 ∈ B.1 := by
      simp only [B, shDelPos, Finset.mem_filter, Finset.mem_univ, true_and]
      convert ha using 1; apply Fin.ext
      simp only [Fin.val_cast, succAbove_val, shHorizPos, dif_pos hm2, b0]
      split_ifs <;> omega
    have hcard_lt : (B.1.filter fun j => j.val < b0.val).card = (shX ar.1 ar.2).val - 1 := by
      have hA_eq : (ar.1.1.filter fun j => j.val < ar.2.val).card =
          (ar.1.1.filter fun j => j.val < ar.2.val - 1).card + 1 := by
        have hsplit : ar.1.1.filter (fun j => j.val < ar.2.val) =
            insert ⟨ar.2.val - 1, by omega⟩ (ar.1.1.filter fun j => j.val < ar.2.val - 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hj, hlt⟩
            by_cases he : j.val = ar.2.val - 1
            · exact Or.inl he
            · exact Or.inr ⟨hj, by omega⟩
          · rintro (he | ⟨hj, hlt⟩)
            · exact ⟨by convert ha using 1; exact Fin.ext he, by omega⟩
            · exact ⟨hj, by omega⟩
        rw [hsplit, Finset.card_insert_of_notMem (by simp)]
      change (B.1.filter fun j => j.val < b0.val).card =
        (ar.1.1.filter fun j => j.val < ar.2.val).card - 1
      rw [hA_eq, Nat.add_sub_cancel]
      refine Finset.card_bij (fun j _ => (⟨j.val, by omega⟩ : Fin (p + 1 + (q + 1)))) ?_ ?_ ?_
      · intro j hj
        simp only [B, shDelPos, Finset.mem_filter, Finset.mem_univ, true_and, b0] at hj ⊢
        refine ⟨?_, hj.2⟩
        convert hj.1 using 1; apply Fin.ext
        simp only [Fin.val_cast, succAbove_val, shHorizPos, dif_pos hm2]
        split_ifs <;> omega
      · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro x hx
        simp only [Finset.mem_filter] at hx
        refine ⟨⟨x.val, by omega⟩, ?_, by apply Fin.ext; rfl⟩
        simp only [B, shDelPos, Finset.mem_filter, Finset.mem_univ, true_and, b0]
        refine ⟨?_, hx.2⟩
        convert hx.1 using 1; apply Fin.ext
        simp only [Fin.val_cast, succAbove_val, shHorizPos, dif_pos hm2]
        split_ifs <;> omega
    have hmem_range : b0 ∈ Set.range (B.1.orderEmbOfFin B.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hb0_mem
    rcases hmem_range with ⟨idx, hidx⟩
    have hidx_val : idx.val = (shX ar.1 ar.2).val - 1 := by
      have h1 := orderEmbOfFin_lt_iff_val_lt B.1 B.2 ⟨b0.val, by omega⟩ idx
      have h2 := orderEmbOfFin_lt_iff_val_lt B.1 B.2 ⟨b0.val + 1, by omega⟩ idx
      have hlt1 : ¬ (B.1.orderEmbOfFin B.2 idx).val < b0.val := by rw [hidx]; omega
      have hlt2 : (B.1.orderEmbOfFin B.2 idx).val < b0.val + 1 := by rw [hidx]; omega
      have hc1 : ¬ idx.val < (B.1.filter fun j => j.val < b0.val).card := mt h1.mp hlt1
      have hc2 : idx.val < (B.1.filter fun j => j.val < b0.val + 1).card := h2.mpr hlt2
      have hstep : (B.1.filter fun j => j.val < b0.val + 1).card =
          (B.1.filter fun j => j.val < b0.val).card + 1 := by
        have hsplit : B.1.filter (fun j => j.val < b0.val + 1) =
            insert b0 (B.1.filter fun j => j.val < b0.val) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff]
          constructor
          · rintro ⟨hj, hlt⟩
            by_cases he : j.val = b0.val
            · exact Or.inl he
            · exact Or.inr ⟨hj, by omega⟩
          · rintro (he | ⟨hj, hlt⟩)
            · exact ⟨by convert hb0_mem using 1; exact Fin.ext he, by omega⟩
            · exact ⟨hj, by omega⟩
        rw [hsplit, Finset.card_insert_of_notMem (by simp)]
      rw [hstep, hcard_lt] at hc2
      rw [hcard_lt] at hc1
      omega
    have heq_idx : (⟨(shX ar.1 ar.2).val - 1, by omega⟩ : Fin p) = idx := Fin.ext hidx_val.symm
    change ar.2.val = (B.1.orderEmbOfFin B.2 ⟨(shX ar.1 ar.2).val - 1, by omega⟩).val + 1
    rw [heq_idx, hidx]
    dsimp only [b0]; omega

lemma shHoriz_map_eq {p q : ℕ} (ar : Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2))
    (har : shIsHoriz ar) (hpos : shHorizPos ar.2 ∈ ar.1.1) :
    let B : Sh p (q + 1) := ⟨shDelPos ar.1.1 (shHorizPos ar.2),
      shDelPos_card ar.1 (shHorizPos ar.2) hpos⟩
    (shMap ar.1).comp (faceMap ar.2) =
      ((faceMap (shX ar.1 ar.2)).prodMap (ContinuousMap.id _)).comp
        ((shMap B).comp (castSimplex (by omega : p + 1 + q = p + (q + 1)))) := by
  intro B
  let pos := shHorizPos ar.2
  rw [shMap_comp_faceMap_direct]
  apply ContinuousMap.ext; intro t
  apply Prod.ext
  · change (affMap fun k : Fin (p + 1 + q + 1) => stdVertex (shX ar.1 (ar.2.succAbove k))) t =
      ((faceMap (shX ar.1 ar.2)).comp ((affMap fun k => stdVertex (shX B k)).comp
        (castSimplex (by omega : p + 1 + q = p + (q + 1))))) t
    rw [affMap_comp_castSimplex, faceMap, affMap_comp]
    apply congrArg (fun f => affMap f t); funext k
    rw [affMap_apply_stdVertex]
    apply congrArg stdVertex; apply Fin.ext
    let k' : Fin (p + (q + 1) + 1) := Fin.cast (by omega) k
    have hk'_val : k'.val = k.val := rfl
    change (ar.1.1.filter fun j => j.val < (ar.2.succAbove k).val).card =
      ((shX ar.1 ar.2).succAbove (shX B k')).val
    rw [succAbove_val, succAbove_val]
    change (ar.1.1.filter fun j => j.val < (if k.val < ar.2.val then k.val else k.val + 1)).card =
      if (B.1.filter fun j => j.val < k'.val).card < (ar.1.1.filter fun j => j.val < ar.2.val).card
      then (B.1.filter fun j => j.val < k'.val).card
      else (B.1.filter fun j => j.val < k'.val).card + 1
    rw [hk'_val]
    have hB_lt : ∀ (m : ℕ), m ≤ pos.val →
        (B.1.filter fun j => j.val < m).card = (ar.1.1.filter fun j => j.val < m).card := by
      intro m hm
      refine Finset.card_bij (fun j _ => (⟨j.val, by omega⟩ : Fin (p + 1 + (q + 1)))) ?_ ?_ ?_
      · intro j hj
        simp only [B, shDelPos, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        refine ⟨?_, hj.2⟩
        convert hj.1 using 1; apply Fin.ext
        simp only [Fin.val_cast, succAbove_val]; split_ifs <;> omega
      · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro x hx
        simp only [Finset.mem_filter] at hx
        refine ⟨⟨x.val, by omega⟩, ?_, by apply Fin.ext; rfl⟩
        simp only [B, shDelPos, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hx.2⟩
        convert hx.1 using 1; apply Fin.ext
        simp only [Fin.val_cast, succAbove_val]; split_ifs <;> omega
    have hB_ge : ∀ (m : ℕ), pos.val ≤ m → m ≤ p + (q + 1) →
        (ar.1.1.filter fun j => j.val < m + 1).card =
          (B.1.filter fun j => j.val < m).card + 1 := by
      intro m hm1 hm2
      have hsplit : ar.1.1.filter (fun j => j.val < m + 1) =
          insert pos ((ar.1.1.erase pos).filter fun j => j.val < m + 1) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨hx, hlt⟩
          by_cases hxp : x = pos
          · exact Or.inl hxp
          · exact Or.inr ⟨⟨hxp, hx⟩, hlt⟩
        · rintro (rfl | ⟨⟨_, hx⟩, hlt⟩)
          · exact ⟨hpos, by omega⟩
          · exact ⟨hx, hlt⟩
      rw [hsplit, Finset.card_insert_of_notMem (by simp)]
      congr 1; symm
      refine Finset.card_bij
        (fun j _ => Fin.cast (by omega : p + (q + 1) + 1 = p + 1 + (q + 1))
          ((pos.cast (by omega)).succAbove j)) ?_ ?_ ?_
      · intro j hj
        simp only [B, shDelPos, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          true_and] at hj ⊢
        refine ⟨⟨?_, hj.1⟩, ?_⟩
        · intro h; exact Fin.succAbove_ne (pos.cast (by omega)) j
            (Fin.ext (by simpa using congrArg Fin.val h))
        · simp only [Fin.val_cast, succAbove_val]; split_ifs <;> omega
      · intro j1 _ j2 _ h
        exact Fin.succAbove_right_injective (Fin.ext (by simpa using congrArg Fin.val h))
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_erase] at hx
        have hne : Fin.cast (by omega : p + 1 + (q + 1) = p + (q + 1) + 1) x ≠
            pos.cast (by omega) := fun h => hx.1.1 (Fin.ext (by simpa using congrArg Fin.val h))
        rcases Fin.exists_succAbove_eq hne with ⟨j, hj⟩
        have hxj : Fin.cast (by omega : p + (q + 1) + 1 = p + 1 + (q + 1))
            ((pos.cast (by omega)).succAbove j) = x := by rw [hj]; apply Fin.ext; simp
        refine ⟨j, ?_, hxj⟩
        simp only [B, shDelPos, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hxj]
        refine ⟨hx.1.2, ?_⟩
        have hv := congrArg Fin.val hxj
        simp only [Fin.val_cast, succAbove_val] at hv
        split_ifs at hv <;> omega
    have hk_le : k.val ≤ p + (q + 1) := by have := k.isLt; omega
    rcases har with ⟨h0, ha⟩ | ⟨hl, ha⟩ | ⟨hm1, hm2, ha, hb⟩
    · have hpos0 : pos.val = 0 := by simp [pos, shHorizPos, h0]
      rw [if_neg (by omega), hB_ge k.val (by omega) hk_le, if_neg (by simp [h0])]
    · have hposl : pos.val = p + 1 + q := by simp [pos, shHorizPos, hl]
      have hlt_k : k.val < ar.2.val := by omega
      rw [if_pos hlt_k, hB_lt k.val (by omega)]
      have hcard_lt : (ar.1.1.filter fun j => j.val < k.val).card <
          (ar.1.1.filter fun j => j.val < ar.2.val).card := by
        refine Finset.card_lt_card ⟨fun j hj => by
          simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩, ?_⟩
        intro hsub
        have hmem : (⟨p + 1 + q, by omega⟩ : Fin (p + 1 + (q + 1))) ∈
            ar.1.1.filter (fun j => j.val < ar.2.val) :=
          Finset.mem_filter.mpr ⟨ha, by dsimp; omega⟩
        have := hsub hmem; simp only [Finset.mem_filter] at this; omega
      rw [if_pos hcard_lt]
    · have hposr : pos.val = ar.2.val := by simp [pos, shHorizPos, hm2]
      by_cases hlt_k : k.val < ar.2.val
      · rw [if_pos hlt_k, hB_lt k.val (by omega)]
        have hcard_lt : (ar.1.1.filter fun j => j.val < k.val).card <
            (ar.1.1.filter fun j => j.val < ar.2.val).card := by
          refine Finset.card_lt_card ⟨fun j hj => by
            simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩, ?_⟩
          intro hsub
          have hmem : (⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1))) ∈
              ar.1.1.filter (fun j => j.val < ar.2.val) :=
            Finset.mem_filter.mpr ⟨ha, by dsimp; omega⟩
          have := hsub hmem; simp only [Finset.mem_filter] at this; omega
        rw [if_pos hcard_lt]
      · rw [if_neg hlt_k, hB_ge k.val (by omega) hk_le]
        have hcard_ge : (ar.1.1.filter fun j => j.val < ar.2.val).card ≤
            (B.1.filter fun j => j.val < k.val).card := by
          rw [← hB_lt ar.2.val (by omega)]
          exact Finset.card_le_card fun j hj => by
            simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩
        rw [if_neg (not_lt.mpr hcard_ge)]
  · change (affMap fun k : Fin (p + 1 + q + 1) => stdVertex (shY ar.1 (ar.2.succAbove k))) t =
      ((affMap fun k => stdVertex (shY B k)).comp
        (castSimplex (by omega : p + 1 + q = p + (q + 1)))) t
    rw [affMap_comp_castSimplex]
    apply congrArg (fun f => affMap f t); funext k
    apply congrArg stdVertex; apply Fin.ext
    let k' : Fin (p + (q + 1) + 1) := Fin.cast (by omega) k
    have hk'_val : k'.val = k.val := rfl
    change (ar.1.1ᶜ.filter fun j => j.val < (ar.2.succAbove k).val).card =
      (B.1ᶜ.filter fun j => j.val < k'.val).card
    rw [hk'_val]
    symm
    refine Finset.card_bij
      (fun j _ => Fin.cast (by omega : p + (q + 1) + 1 = p + 1 + (q + 1))
        ((pos.cast (by omega)).succAbove j)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_compl, B, shDelPos, Finset.mem_univ,
        true_and] at hj ⊢
      refine ⟨hj.1, ?_⟩
      simp only [Fin.val_cast, succAbove_val]
      rcases har with ⟨h0, _⟩ | ⟨hl, _⟩ | ⟨hm1, hm2, _, _⟩
      · have hpos0 : pos.val = 0 := by simp [pos, shHorizPos, h0]
        split_ifs <;> omega
      · have hposl : pos.val = p + 1 + q := by simp [pos, shHorizPos, hl]
        have := k.isLt; split_ifs <;> omega
      · have hposr : pos.val = ar.2.val := by simp [pos, shHorizPos, hm2]
        split_ifs <;> omega
    · intro j1 _ j2 _ h
      exact Fin.succAbove_right_injective (Fin.ext (by simpa using congrArg Fin.val h))
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_compl] at hx
      have hne_pos : x ≠ pos := fun h => hx.1 (h ▸ hpos)
      have hne : Fin.cast (by omega : p + 1 + (q + 1) = p + (q + 1) + 1) x ≠
          pos.cast (by omega) := fun h => hne_pos (Fin.ext (by simpa using congrArg Fin.val h))
      rcases Fin.exists_succAbove_eq hne with ⟨j, hj⟩
      have hxj : Fin.cast (by omega : p + (q + 1) + 1 = p + 1 + (q + 1))
          ((pos.cast (by omega)).succAbove j) = x := by rw [hj]; apply Fin.ext; simp
      refine ⟨j, ?_, hxj⟩
      simp only [Finset.mem_filter, Finset.mem_compl, B, shDelPos, Finset.mem_univ, true_and]
      rw [hxj]
      refine ⟨hx.1, ?_⟩
      have hv := congrArg Fin.val hxj
      simp only [Fin.val_cast, succAbove_val] at hv
      have hlt := hx.2
      rw [succAbove_val] at hlt
      rcases har with ⟨h0, _⟩ | ⟨hl, _⟩ | ⟨hm1, hm2, _, _⟩
      · have hpos0 : pos.val = 0 := by simp [pos, shHorizPos, h0]
        split_ifs at hv hlt <;> omega
      · have hposl : pos.val = p + 1 + q := by simp [pos, shHorizPos, hl]
        have := k.isLt; split_ifs at hv hlt <;> omega
      · have hposr : pos.val = ar.2.val := by simp [pos, shHorizPos, hm2]
        split_ifs at hv hlt <;> omega

/-- Horizontal faces biject onto `Fin (p + 2) × Sh p (q + 1)`. -/
lemma shMap_horiz_sum (p q : ℕ) [DecidablePred (shIsHoriz (p := p) (q := q))]
    {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (F : C(Simplex (p + 1 + q), Simplex (p + 1) × Simplex (q + 1)) → M) :
    ∑ ar ∈ Finset.univ.filter (shIsHoriz (p := p) (q := q)),
      F ((shMap ar.1).comp (faceMap ar.2)) =
    ∑ i : Fin (p + 2), ∑ B : Sh p (q + 1),
      F (((faceMap i).prodMap (ContinuousMap.id _)).comp
        ((shMap B).comp (castSimplex (by omega : p + 1 + q = p + (q + 1))))) := by
  rw [← Fintype.sum_prod_type']
  let defaultB : Sh p (q + 1) :=
    ⟨Finset.univ.filter fun j => j.val < p, by
      have : (Finset.univ.filter fun j : Fin (p + (q + 1)) => j.val < p).card =
          (Finset.range p).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_range.mpr (by simpa using hj)
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro a ha; rw [Finset.mem_range] at ha
          refine ⟨⟨a, by omega⟩, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ha
      rw [this, Finset.card_range]⟩
  let toIB : Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2) → Fin (p + 2) × Sh p (q + 1) := fun ar =>
    if h : shHorizPos ar.2 ∈ ar.1.1 then
      (shX ar.1 ar.2, ⟨shDelPos ar.1.1 (shHorizPos ar.2), shDelPos_card ar.1 _ h⟩)
    else (0, defaultB)
  refine Finset.sum_bij (fun ar _ => toIB ar) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro ar1 h1 ar2 h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hp1 := shHorizPos_mem ar1 h1
    have hp2 := shHorizPos_mem ar2 h2
    dsimp only [toIB] at heq
    rw [dif_pos hp1, dif_pos hp2] at heq
    have hi : shX ar1.1 ar1.2 = shX ar2.1 ar2.2 := congrArg Prod.fst heq
    have hBsub : (⟨shDelPos ar1.1.1 (shHorizPos ar1.2), shDelPos_card ar1.1 _ hp1⟩ : Sh p (q + 1)) =
        ⟨shDelPos ar2.1.1 (shHorizPos ar2.2), shDelPos_card ar2.1 _ hp2⟩ := congrArg Prod.snd heq
    have hr12 : ar1.2 = ar2.2 := by
      rw [shHoriz_r_recover ar1 h1 hp1, shHoriz_r_recover ar2 h2 hp2, hi, hBsub]
    apply Prod.ext _ hr12
    apply Subtype.ext; ext x
    by_cases hx : x = shHorizPos ar1.2
    · subst hx; simp [hp1, hr12 ▸ hp2]
    · have hne : Fin.cast (by omega : p + 1 + (q + 1) = p + (q + 1) + 1) x ≠
          (shHorizPos ar1.2).cast (by omega) :=
        fun h => hx (Fin.ext (by simpa using congrArg Fin.val h))
      rcases Fin.exists_succAbove_eq hne with ⟨j, hj⟩
      have hxj : Fin.cast (by omega : p + (q + 1) + 1 = p + 1 + (q + 1))
          (((shHorizPos ar1.2).cast (by omega)).succAbove j) = x := by rw [hj]; apply Fin.ext; simp
      have hmem := congrArg (fun S : Sh p (q + 1) => j ∈ S.1) hBsub
      simp only [shDelPos, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rw [← hr12, hxj] at hmem
      exact hmem.to_iff
  · intro ib _
    let r := shHorizR ib
    let pos := shHorizPos r
    let emb : Fin (p + (q + 1)) ↪ Fin (p + 1 + (q + 1)) :=
      ⟨fun j => Fin.cast (by omega : p + (q + 1) + 1 = p + 1 + (q + 1))
        ((pos.cast (by omega)).succAbove j),
        fun j1 j2 h => Fin.succAbove_right_injective (Fin.ext (by simpa using congrArg Fin.val h))⟩
    have hemb_val : ∀ x : Fin (p + (q + 1)),
        (emb x).val = if x.val < pos.val then x.val else x.val + 1 := fun x => by
      change (Fin.cast (by omega : p + (q + 1) + 1 = p + 1 + (q + 1))
        ((pos.cast (by omega)).succAbove x)).val = _
      rw [Fin.val_cast, succAbove_val]
      rfl
    let A : Finset (Fin (p + 1 + (q + 1))) := insert pos (ib.2.1.map emb)
    have hpos_nm : pos ∉ ib.2.1.map emb := by
      rw [Finset.mem_map]; rintro ⟨j, _, hj⟩
      have hv := congrArg Fin.val hj
      rw [hemb_val] at hv
      split_ifs at hv <;> omega
    have hAcard : A.card = p + 1 := by
      rw [Finset.card_insert_of_notMem hpos_nm, Finset.card_map, ib.2.2]
    have harH : shIsHoriz (⟨A, hAcard⟩, r) := by
      dsimp only [shIsHoriz, r, shHorizR]
      split_ifs with h0 hl
      · left; refine ⟨rfl, ?_⟩
        have : (⟨0, by omega⟩ : Fin (p + 1 + (q + 1))) = pos := by
          apply Fin.ext; simp only [pos, shHorizPos, r, shHorizR, dif_pos h0]
          rw [dif_pos (by omega)]
        rw [this]; exact Finset.mem_insert_self _ _
      · right; left; refine ⟨rfl, ?_⟩
        have : (⟨p + 1 + q, by omega⟩ : Fin (p + 1 + (q + 1))) = pos := by
          apply Fin.ext; simp only [pos, shHorizPos, r, shHorizR, dif_neg h0, dif_pos hl]
          rw [dif_neg (by omega)]
        rw [this]; exact Finset.mem_insert_self _ _
      · right; right
        let b := ib.2.1.orderEmbOfFin ib.2.2 ⟨ib.1.val - 1, by omega⟩
        have hb_lt := b.isLt
        have hpos_val : pos.val = b.val + 1 := by
          dsimp only [pos, shHorizPos, r, shHorizR]
          rw [dif_neg h0, dif_neg hl, dif_pos (by dsimp; omega)]
        refine ⟨by dsimp; omega, by dsimp; omega, ?_, ?_⟩
        · apply Finset.mem_insert_of_mem; rw [Finset.mem_map]
          refine ⟨b, ib.2.1.orderEmbOfFin_mem ib.2.2 _, ?_⟩
          apply Fin.ext
          rw [hemb_val, hpos_val, if_pos (by omega)]
          exact (Nat.add_sub_cancel b.val 1).symm
        · have : (⟨b.val + 1, by omega⟩ : Fin (p + 1 + (q + 1))) = pos :=
            Fin.ext hpos_val.symm
          rw [this]; exact Finset.mem_insert_self _ _
    refine ⟨(⟨A, hAcard⟩, r), by simp [harH], ?_⟩
    have hposA : pos ∈ A := Finset.mem_insert_self _ _
    dsimp only [toIB]; rw [dif_pos hposA]
    apply Prod.ext
    · apply Fin.ext
      change (A.filter fun j => j.val < r.val).card = ib.1.val
      dsimp only [r, shHorizR]
      split_ifs with h0 hl
      · simp [h0]
      · have : A.filter (fun j => j.val < p + 1 + (q + 1)) = A := by
          ext j; simp only [Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact j.isLt
        rw [this, hAcard, hl]
      · let b := ib.2.1.orderEmbOfFin ib.2.2 ⟨ib.1.val - 1, by omega⟩
        have hb_lt := b.isLt
        have hpos_val : pos.val = b.val + 1 := by
          dsimp only [pos, shHorizPos, r, shHorizR]
          rw [dif_neg h0, dif_neg hl, dif_pos (by dsimp; omega)]
        have hcard_eq : (A.filter fun j => j.val < b.val + 1).card =
            (ib.2.1.filter fun j => j.val < b.val + 1).card := by
          refine Finset.card_bij (fun j hj => (⟨j.val, by
            simp only [Finset.mem_filter] at hj; omega⟩ : Fin (p + (q + 1)))) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, A, Finset.mem_insert, Finset.mem_map] at hj ⊢
            rcases hj.1 with rfl | ⟨x, hx, rfl⟩
            · omega
            · have hlt := hj.2
              rw [hemb_val, hpos_val] at hlt
              have hx_lt : x.val < b.val + 1 := by split_ifs at hlt <;> omega
              have hxeq : (⟨(emb x).val, by omega⟩ : Fin (p + (q + 1))) = x := by
                apply Fin.ext; dsimp only; rw [hemb_val, hpos_val, if_pos hx_lt]
              rw [hxeq]; exact ⟨hx, hj.2⟩
          · intro j1 _ j2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro x hx
            simp only [Finset.mem_filter] at hx
            refine ⟨emb x, ?_, ?_⟩
            · simp only [Finset.mem_filter, A, Finset.mem_insert, Finset.mem_map]
              refine ⟨Or.inr ⟨x, hx.1, rfl⟩, ?_⟩
              rw [hemb_val, hpos_val, if_pos hx.2]; exact hx.2
            · apply Fin.ext; dsimp only; rw [hemb_val, hpos_val, if_pos hx.2]
        rw [hcard_eq]
        have hidx := orderEmbOfFin_lt_iff_val_lt ib.2.1 ib.2.2 ⟨b.val + 1, by omega⟩
          ⟨ib.1.val - 1, by omega⟩
        have h1 : ib.1.val - 1 < (ib.2.1.filter fun j => j.val < b.val + 1).card :=
          hidx.mpr (by dsimp [b]; omega)
        have h2 : (ib.2.1.filter fun j => j.val < b.val + 1).card ≤ ib.1.val := by
          by_contra hgt
          have hlt' : ib.1.val < (ib.2.1.filter fun j => j.val < b.val + 1).card := by omega
          by_cases hltp : ib.1.val < p
          · have hnext := (orderEmbOfFin_lt_iff_val_lt ib.2.1 ib.2.2 ⟨b.val + 1, by omega⟩
              ⟨ib.1.val, hltp⟩).mp hlt'
            have hmono : b.val < (ib.2.1.orderEmbOfFin ib.2.2 ⟨ib.1.val, hltp⟩).val :=
              (ib.2.1.orderEmbOfFin ib.2.2).lt_iff_lt.mpr (Fin.lt_def.mpr (by dsimp; omega))
            dsimp only at hnext; omega
          · have hle_card : (ib.2.1.filter fun j => j.val < b.val + 1).card ≤ ib.2.1.card :=
              Finset.card_filter_le _ _
            rw [ib.2.2] at hle_card; omega
        omega
    · apply Subtype.ext; ext j
      simp only [shDelPos, Finset.mem_filter, Finset.mem_univ, true_and, A, Finset.mem_insert,
        Finset.mem_map]
      constructor
      · rintro (heq | ⟨x, hx, hxe⟩)
        · exfalso
          exact Fin.succAbove_ne (pos.cast (by omega)) j
            (Fin.ext (by simpa using congrArg Fin.val heq))
        · exact emb.injective hxe ▸ hx
      · intro hj; exact Or.inr ⟨j, hj, rfl⟩
  · intro ar har
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at har
    have hpos := shHorizPos_mem ar har
    dsimp only [toIB]; rw [dif_pos hpos]
    exact congrArg F (shHoriz_map_eq ar har hpos)

/-- Vertical faces biject onto `Fin (q + 2) × Sh (p + 1) q` via `shSwap` + `shMap_horiz_sum`. -/
lemma shMap_vert_sum (p q : ℕ) [DecidablePred (shIsVert (p := p) (q := q))]
    {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (F : C(Simplex (p + 1 + q), Simplex (p + 1) × Simplex (q + 1)) → M) :
    ∑ ar ∈ Finset.univ.filter (shIsVert (p := p) (q := q)),
      F ((shMap ar.1).comp (faceMap ar.2)) =
    ∑ j : Fin (q + 2), ∑ C : Sh (p + 1) q,
      F (((ContinuousMap.id _).prodMap (faceMap j)).comp (shMap C)) := by
  let _ : DecidablePred (shIsHoriz (p := q) (q := p)) := Classical.decPred _
  have hqp : p + 1 + q = q + 1 + p := by omega
  have hqp2 : p + 1 + q + 2 = q + 1 + p + 2 := by omega
  let Fsw : C(Simplex (q + 1 + p), Simplex (q + 1) × Simplex (p + 1)) → M := fun φ =>
    F ((⟨Prod.swap, continuous_swap⟩ :
        C(Simplex (q + 1) × Simplex (p + 1), Simplex (p + 1) × Simplex (q + 1))).comp
      (φ.comp (castSimplex hqp)))
  have hH := shMap_horiz_sum q p Fsw
  have hL : ∑ ar ∈ Finset.univ.filter (shIsVert (p := p) (q := q)),
        F ((shMap ar.1).comp (faceMap ar.2)) =
      ∑ br ∈ Finset.univ.filter (shIsHoriz (p := q) (q := p)),
        Fsw ((shMap br.1).comp (faceMap br.2)) := by
    refine Finset.sum_bij (fun ar _ => (shSwap ar.1, Fin.cast hqp2 ar.2)) ?_ ?_ ?_ ?_
    · intro ar har
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, shIsVert, shIsHoriz] at har ⊢
      have hsw : ∀ (m : ℕ) (h1 : m < p + 1 + (q + 1)) (h2 : m < q + 1 + (p + 1)),
          (⟨m, h2⟩ : Fin (q + 1 + (p + 1))) ∈ (shSwap ar.1).1 ↔
            (⟨m, h1⟩ : Fin (p + 1 + (q + 1))) ∉ ar.1.1 := by
        intro m h1 h2
        simp only [shSwap, Finset.mem_map, Finset.mem_compl, Equiv.toEmbedding_apply,
          finCongr_apply]
        constructor
        · rintro ⟨x, hnx, hxm⟩
          exact (Fin.ext (by simpa using congrArg Fin.val hxm) : x = ⟨m, h1⟩) ▸ hnx
        · intro hnm; exact ⟨⟨m, h1⟩, hnm, by apply Fin.ext; simp⟩
      simp only [Fin.val_cast]
      rcases har with ⟨h0, ha⟩ | ⟨hl, ha⟩ | ⟨h1, h2, ha, hb⟩
      · exact Or.inl ⟨h0, (hsw 0 _ _).mpr ha⟩
      · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
        have heq : (⟨q + 1 + p, by omega⟩ : Fin (q + 1 + (p + 1))) = ⟨p + 1 + q, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq]; exact (hsw (p + 1 + q) (by omega) (by omega)).mpr ha
      · exact Or.inr (Or.inr ⟨h1, by omega, (hsw (ar.2.val - 1) (by omega) (by omega)).mpr ha,
          (hsw ar.2.val h2 (by omega)).mpr hb⟩)
    · intro ar1 _ ar2 _ h
      have h1 : ar1.1 = ar2.1 := by
        have := congrArg (fun x => shSwap x.1) h; rwa [shSwap_shSwap, shSwap_shSwap] at this
      have h2 : ar1.2 = ar2.2 := Fin.ext (by simpa using congrArg (fun x => x.2.val) h)
      exact Prod.ext h1 h2
    · intro br hbr
      refine ⟨(shSwap br.1, Fin.cast hqp2.symm br.2), ?_,
        Prod.ext (shSwap_shSwap br.1) (by apply Fin.ext; simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, shIsVert, shIsHoriz] at hbr ⊢
      have hsw : ∀ (m : ℕ) (h1 : m < p + 1 + (q + 1)) (h2 : m < q + 1 + (p + 1)),
          (⟨m, h1⟩ : Fin (p + 1 + (q + 1))) ∉ (shSwap br.1).1 ↔
            (⟨m, h2⟩ : Fin (q + 1 + (p + 1))) ∈ br.1.1 := by
        intro m h1 h2
        simp only [shSwap, Finset.mem_map, Finset.mem_compl, Equiv.toEmbedding_apply,
          finCongr_apply, not_exists, not_and]
        constructor
        · intro h; by_contra hnb; exact h ⟨m, h2⟩ hnb (by apply Fin.ext; simp)
        · intro hb x hnx hxm
          exact hnx ((Fin.ext (by simpa using congrArg Fin.val hxm) : x = ⟨m, h2⟩) ▸ hb)
      simp only [Fin.val_cast]
      rcases hbr with ⟨h0, ha⟩ | ⟨hl, ha⟩ | ⟨h1, h2, ha, hb⟩
      · exact Or.inl ⟨h0, (hsw 0 _ _).mpr ha⟩
      · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
        refine (hsw (p + 1 + q) (by omega) (by omega)).mpr ?_
        convert ha using 1; apply Fin.ext; dsimp; omega
      · exact Or.inr (Or.inr ⟨h1, by omega, (hsw (br.2.val - 1) (by omega) (by omega)).mpr ha,
          (hsw br.2.val (by omega) h2).mpr hb⟩)
    · intro ar _
      dsimp only [Fsw]; congr 1
      rw [shMap_comp_faceMap_direct, shMap_comp_faceMap_direct]
      apply ContinuousMap.ext; intro t
      apply Prod.ext
      · change affMap (fun k => stdVertex (shX ar.1 (ar.2.succAbove k))) t =
          ((affMap fun k => stdVertex (shY (shSwap ar.1) ((Fin.cast hqp2 ar.2).succAbove k))).comp
            (castSimplex hqp)) t
        rw [affMap_comp_castSimplex]
        apply congrArg (fun f => affMap f t); funext k
        rw [← shY_shSwap ar.1 (ar.2.succAbove k)]
        apply congrArg stdVertex; apply congrArg (shY (shSwap ar.1)); apply Fin.ext
        simp only [Fin.val_cast, succAbove_val]
      · change affMap (fun k => stdVertex (shY ar.1 (ar.2.succAbove k))) t =
          ((affMap fun k => stdVertex (shX (shSwap ar.1) ((Fin.cast hqp2 ar.2).succAbove k))).comp
            (castSimplex hqp)) t
        rw [affMap_comp_castSimplex]
        apply congrArg (fun f => affMap f t); funext k
        rw [← shX_shSwap ar.1 (ar.2.succAbove k)]
        apply congrArg stdVertex; apply congrArg (shX (shSwap ar.1)); apply Fin.ext
        simp only [Fin.val_cast, succAbove_val]
  rw [hL, hH]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_bij (fun B _ => shSwap B) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro B1 _ B2 _ h
    have := congrArg shSwap h; rwa [shSwap_shSwap, shSwap_shSwap] at this
  · intro C _; exact ⟨shSwap C, Finset.mem_univ _, shSwap_shSwap C⟩
  · intro B _
    dsimp only [Fsw]; congr 1
    apply ContinuousMap.ext; intro t
    apply Prod.ext
    · change ((affMap fun k => stdVertex (shY B k)).comp
          ((castSimplex (by omega)).comp (castSimplex hqp))) t =
        affMap (fun k => stdVertex (shX (shSwap B) k)) t
      rw [← ContinuousMap.comp_assoc, affMap_comp_castSimplex, affMap_comp_castSimplex]
      apply congrArg (fun f => affMap f t); funext k
      rw [← shX_shSwap B]
      apply congrArg stdVertex; apply congrArg (shX (shSwap B)); apply Fin.ext; simp
    · change (faceMap j) (((affMap fun k => stdVertex (shX B k)).comp
          ((castSimplex (by omega)).comp (castSimplex hqp))) t) =
        (faceMap j) (affMap (fun k => stdVertex (shY (shSwap B) k)) t)
      apply congrArg (faceMap j)
      rw [← ContinuousMap.comp_assoc, affMap_comp_castSimplex, affMap_comp_castSimplex]
      apply congrArg (fun f => affMap f t); funext k
      rw [← shY_shSwap B]
      apply congrArg stdVertex; apply congrArg (shY (shSwap B)); apply Fin.ext; simp

/-- Exact Leibniz rule for the Eilenberg-Zilber shuffle product over `ZMod 2` (positive degrees). -/
lemma shMap_boundary_succ_succ (p q : ℕ) {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (F : C(Simplex (p + 1 + q), Simplex (p + 1) × Simplex (q + 1)) → M) :
    (∑ A : Sh (p + 1) (q + 1), ∑ r : Fin (p + 1 + q + 2),
      F ((shMap A).comp (faceMap r))) =
    (∑ i : Fin (p + 2), ∑ B : Sh p (q + 1),
      F (((faceMap i).prodMap (ContinuousMap.id _)).comp
        ((shMap B).comp (castSimplex (by omega : p + 1 + q = p + (q + 1)))))) +
    (∑ j : Fin (q + 2), ∑ C : Sh (p + 1) q,
      F (((ContinuousMap.id _).prodMap (faceMap j)).comp (shMap C))) := by
  let _ : DecidablePred (shIsHoriz (p := p) (q := q)) := Classical.decPred _
  let _ : DecidablePred (shIsVert (p := p) (q := q)) := Classical.decPred _
  let _ : DecidablePred (shIsCorner (p := p) (q := q)) := Classical.decPred _
  rw [← Fintype.sum_prod_type']
  let S_h := Finset.univ.filter (shIsHoriz (p := p) (q := q))
  let S_v := Finset.univ.filter (shIsVert (p := p) (q := q))
  let S_c := Finset.univ.filter (shIsCorner (p := p) (q := q))
  have hpart : S_c ∪ (S_h ∪ S_v) = Finset.univ := by
    ext ar
    simp only [S_c, S_h, S_v, shIsCorner, shIsHoriz, shIsVert, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    have hr := ar.2.isLt
    by_cases h0 : ar.2.val = 0
    · by_cases hm : (⟨0, by omega⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1
      · exact Or.inr (Or.inl (Or.inl ⟨h0, hm⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h0, hm⟩))
    · by_cases hlast : ar.2.val = p + 1 + (q + 1)
      · by_cases hm : (⟨p + 1 + q, by omega⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1
        · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨hlast, hm⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hlast, hm⟩)))
      · have hm1 : 0 < ar.2.val := by omega
        have hm2 : ar.2.val < p + 1 + (q + 1) := by omega
        by_cases ha : (⟨ar.2.val - 1, by omega⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1 <;>
          by_cases hb : (⟨ar.2.val, hm2⟩ : Fin (p + 1 + (q + 1))) ∈ ar.1.1
        · exact Or.inr (Or.inl (Or.inr (Or.inr ⟨hm1, hm2, ha, hb⟩)))
        · exact Or.inl ⟨hm1, hm2, by simp [ha, hb]⟩
        · exact Or.inl ⟨hm1, hm2, by simp [ha, hb]⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hm1, hm2, ha, hb⟩)))
  have hd1 : Disjoint S_c (S_h ∪ S_v) := by
    rw [Finset.disjoint_left]; intro ar hc hv
    simp only [S_c, S_h, S_v, shIsCorner, shIsHoriz, shIsVert, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hc hv
    rcases hc with ⟨h1c, h2c, hiff⟩
    rcases hv with (⟨h0, _⟩ | ⟨hl, _⟩ | ⟨_, _, ha, hb⟩) | (⟨h0, _⟩ | ⟨hl, _⟩ | ⟨_, _, ha, hb⟩)
    · omega
    · omega
    · exact (hiff.mp ha) hb
    · omega
    · omega
    · exact ha (hiff.mpr hb)
  have hd2 : Disjoint S_h S_v := by
    rw [Finset.disjoint_left]; intro ar hh hv
    simp only [S_h, S_v, shIsHoriz, shIsVert, Finset.mem_filter, Finset.mem_univ, true_and] at hh hv
    rcases hh with ⟨h0, ha⟩ | ⟨hl, ha⟩ | ⟨h1, h2, ha, _⟩ <;>
      rcases hv with ⟨h0', hb⟩ | ⟨hl', hb⟩ | ⟨h1', h2', hb, _⟩ <;>
      first | exact hb ha | omega
  have htotal : ∑ ar : Sh (p + 1) (q + 1) × Fin (p + 1 + q + 2),
        F ((shMap ar.1).comp (faceMap ar.2)) =
      ∑ ar ∈ S_c, F ((shMap ar.1).comp (faceMap ar.2)) +
      (∑ ar ∈ S_h, F ((shMap ar.1).comp (faceMap ar.2)) +
       ∑ ar ∈ S_v, F ((shMap ar.1).comp (faceMap ar.2))) := by
    rw [← Finset.sum_union hd2, ← Finset.sum_union hd1, hpart]
  rw [htotal, shMap_corner_sum_zero p q F, zero_add, shMap_horiz_sum p q F, shMap_vert_sum p q F]


/-! ### Part C1: Topology of `SeqSpace = OnePoint ℕ` and `Simplex n` -/

open scoped TensorProduct
open OMA.S_mo_109738

lemma Z2ChainMap.ext {K L : Z2Complex} {φ ψ : Z2ChainMap K L}
    (h : ∀ n x, φ.f n x = ψ.f n x) : φ = ψ := by
  cases φ; cases ψ
  congr
  funext n; apply LinearMap.ext; exact h n

/-- Chain isomorphism induces a bijection on homology. -/
noncomputable def Z2ChainMap.invOfBijective {K L : Z2Complex} (φ : Z2ChainMap K L)
    (hbij : ∀ n, Function.Bijective (φ.f n)) : Z2ChainMap L K where
  f n := (LinearEquiv.ofBijective (φ.f n) (hbij n)).symm.toLinearMap
  comm n x := by
    apply (hbij n).1
    rw [φ.comm n]
    have h1 : φ.f n ((LinearEquiv.ofBijective (φ.f n) (hbij n)).symm (L.d n x)) = L.d n x :=
      (LinearEquiv.ofBijective (φ.f n) (hbij n)).apply_symm_apply (L.d n x)
    have h2 : φ.f (n + 1) ((LinearEquiv.ofBijective (φ.f (n + 1)) (hbij (n + 1))).symm x) = x :=
      (LinearEquiv.ofBijective (φ.f (n + 1)) (hbij (n + 1))).apply_symm_apply x
    exact h1.trans (congrArg (L.d n) h2.symm)

lemma Z2ChainMap.mapH_bijective_of_bijective {K L : Z2Complex} (φ : Z2ChainMap K L)
    (hbij : ∀ n, Function.Bijective (φ.f n)) (n : ℕ) :
    Function.Bijective (φ.mapH n) := by
  let ψ := φ.invOfBijective hbij
  have hcomp1 : ψ.comp φ = Z2ChainMap.id K :=
    Z2ChainMap.ext fun k x => (LinearEquiv.ofBijective (φ.f k) (hbij k)).symm_apply_apply x
  have hcomp2 : φ.comp ψ = Z2ChainMap.id L :=
    Z2ChainMap.ext fun k x => (LinearEquiv.ofBijective (φ.f k) (hbij k)).apply_symm_apply x
  have hleft : ∀ z, ψ.mapH n (φ.mapH n z) = z := fun z => by
    have := congrArg (fun m : Z2Homology K n →ₗ[ZMod 2] Z2Homology K n => m z)
      ((Z2ChainMap.mapH_comp ψ φ n).symm.trans (by rw [hcomp1, Z2ChainMap.mapH_id]))
    exact this
  have hright : ∀ z, φ.mapH n (ψ.mapH n z) = z := fun z => by
    have := congrArg (fun m : Z2Homology L n →ₗ[ZMod 2] Z2Homology L n => m z)
      ((Z2ChainMap.mapH_comp φ ψ n).symm.trans (by rw [hcomp2, Z2ChainMap.mapH_id]))
    exact this
  exact ⟨Function.LeftInverse.injective hleft, Function.RightInverse.surjective hright⟩

abbrev SeqSpace : Type := OnePoint ℕ

lemma seqSpace_singleton_clopen (k : ℕ) : IsClopen ({(k : SeqSpace)} : Set SeqSpace) := by
  constructor
  · rw [← isOpen_compl_iff, OnePoint.isOpen_iff_of_mem
      (by simp : (OnePoint.infty : SeqSpace) ∈ ({(k : SeqSpace)} : Set SeqSpace)ᶜ)]
    refine ⟨isClosed_discrete _, ?_⟩
    have : (OnePoint.some ⁻¹' ({(k : SeqSpace)} : Set SeqSpace)ᶜ)ᶜ = ({k} : Set ℕ) := by
      ext m; simp
    rw [this]
    exact isCompact_singleton
  · rw [OnePoint.isOpen_iff_of_notMem
      (by simp : (OnePoint.infty : SeqSpace) ∉ ({(k : SeqSpace)} : Set SeqSpace))]
    exact isOpen_discrete _

lemma seqSpace_nhds_infty {O : Set SeqSpace} (hO : IsOpen O)
    (hinf : (OnePoint.infty : SeqSpace) ∈ O) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (k : SeqSpace) ∈ O := by
  have hcomp : IsCompact (OnePoint.some ⁻¹' O)ᶜ := ((OnePoint.isOpen_iff_of_mem hinf).mp hO).2
  have hcov : (OnePoint.some ⁻¹' O)ᶜ ⊆ ⋃ n : ℕ, ({n} : Set ℕ) := fun n _ =>
    Set.mem_iUnion.mpr ⟨n, rfl⟩
  obtain ⟨s, hs⟩ := hcomp.elim_finite_subcover (fun n : ℕ => ({n} : Set ℕ))
    (fun _ => isOpen_discrete _) hcov
  refine ⟨s.sup id + 1, fun k hk => ?_⟩
  by_contra hnk
  have hmem : k ∈ (OnePoint.some ⁻¹' O)ᶜ := hnk
  have hsub := hs hmem
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hsub
  rcases hsub with ⟨m, hm, hmk⟩
  subst hmk
  have hle : k ≤ s.sup id := Finset.le_sup (f := id) hm
  omega

def tailSet (N : ℕ) : Set SeqSpace :=
  (⋃ k ∈ Finset.range N, ({(k : SeqSpace)} : Set SeqSpace))ᶜ

lemma seqSpace_tail_clopen (N : ℕ) : IsClopen (tailSet N) := by
  have hfin : IsClopen (⋃ k ∈ Finset.range N, ({(k : SeqSpace)} : Set SeqSpace)) := by
    refine ⟨?_, ?_⟩
    · exact isClosed_biUnion_finset fun k _ => (seqSpace_singleton_clopen k).isClosed
    · exact isOpen_biUnion fun k _ => (seqSpace_singleton_clopen k).isOpen
  exact hfin.compl

lemma coe_mem_tailSet_iff (N k : ℕ) : (k : SeqSpace) ∈ tailSet N ↔ N ≤ k := by
  simp only [tailSet, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff,
    OnePoint.coe_eq_coe, not_exists]
  constructor
  · intro h; by_contra hlt; exact h k (not_le.mp hlt) rfl
  · intro h i hi heq; omega

/-- Tail modification of a continuous map `K × SeqSpace → X`: agrees with `σ` on `tailSet N`
and equals `σ (t, ∞)` for `k < N`. -/
def tailMod {K X : Type} [TopologicalSpace K] [TopologicalSpace X]
    (σ : C(K × SeqSpace, X)) (N : ℕ) : C(K × SeqSpace, X) where
  toFun p :=
    match p.2 with
    | none => σ (p.1, OnePoint.infty)
    | some k => if N ≤ k then σ (p.1, (k : SeqSpace)) else σ (p.1, OnePoint.infty)
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro p
    let f2 : K × SeqSpace → X := fun q => σ (q.1, OnePoint.infty)
    have hf2 : Continuous f2 := σ.continuous.comp (continuous_fst.prodMk continuous_const)
    by_cases hp : p.2 ∈ tailSet N
    · have hopen : IsOpen ((Set.univ : Set K) ×ˢ tailSet N) :=
        isOpen_univ.prod (seqSpace_tail_clopen N).isOpen
      have hmem : p ∈ (Set.univ : Set K) ×ˢ tailSet N := ⟨trivial, hp⟩
      refine (σ.continuous.continuousAt).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with q hq
      rcases q with ⟨t, s⟩
      cases s with
      | none => rfl
      | some k =>
        have hk : N ≤ k := (coe_mem_tailSet_iff N k).mp hq.2
        change (if N ≤ k then σ (t, (k : SeqSpace)) else σ (t, OnePoint.infty)) =
          σ (t, (k : SeqSpace))
        rw [if_pos hk]
    · have hopen : IsOpen ((Set.univ : Set K) ×ˢ (tailSet N)ᶜ) :=
        isOpen_univ.prod (seqSpace_tail_clopen N).isClosed.isOpen_compl
      have hmem : p ∈ (Set.univ : Set K) ×ˢ (tailSet N)ᶜ := ⟨trivial, hp⟩
      refine (hf2.continuousAt).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hmem] with q hq
      rcases q with ⟨t, s⟩
      cases s with
      | none => rfl
      | some k =>
        have hk : ¬ N ≤ k := by intro h; exact hq.2 ((coe_mem_tailSet_iff N k).mpr h)
        change (if N ≤ k then σ (t, (k : SeqSpace)) else σ (t, OnePoint.infty)) =
          σ (t, OnePoint.infty)
        rw [if_neg hk]

lemma tailMod_infty {K X : Type} [TopologicalSpace K] [TopologicalSpace X]
    (σ : C(K × SeqSpace, X)) (N : ℕ) (t : K) :
    tailMod σ N (t, OnePoint.infty) = σ (t, OnePoint.infty) := rfl

lemma tailMod_coe_ge {K X : Type} [TopologicalSpace K] [TopologicalSpace X]
    (σ : C(K × SeqSpace, X)) (N : ℕ) (t : K) {k : ℕ} (hk : N ≤ k) :
    tailMod σ N (t, (k : SeqSpace)) = σ (t, (k : SeqSpace)) := by
  change (if N ≤ k then σ (t, (k : SeqSpace)) else σ (t, OnePoint.infty)) = σ (t, (k : SeqSpace))
  rw [if_pos hk]

lemma tailMod_mem {K X : Type} [TopologicalSpace K] [TopologicalSpace X]
    (σ : C(K × SeqSpace, X)) (N : ℕ) {W : Set X}
    (hinf : ∀ t, σ (t, OnePoint.infty) ∈ W)
    (hge : ∀ t (k : ℕ), N ≤ k → σ (t, (k : SeqSpace)) ∈ W)
    (p : K × SeqSpace) : tailMod σ N p ∈ W := by
  rcases p with ⟨t, s⟩
  cases s with
  | none => exact hinf t
  | some k =>
    change (if N ≤ k then σ (t, (k : SeqSpace)) else σ (t, OnePoint.infty)) ∈ W
    split_ifs with hk
    · exact hge t k hk
    · exact hinf t

lemma compact_tube_infty {K : Type} [TopologicalSpace K] [CompactSpace K]
    {W : Set (K × SeqSpace)} (hW : IsOpen W)
    (hinf : ∀ t : K, (t, (OnePoint.infty : SeqSpace)) ∈ W) :
    ∃ N : ℕ, ∀ (t : K) (k : ℕ), N ≤ k → (t, (k : SeqSpace)) ∈ W := by
  have hcov : ∀ t : K, ∃ (U : Set K) (V : Set SeqSpace),
      IsOpen U ∧ IsOpen V ∧ t ∈ U ∧ (OnePoint.infty : SeqSpace) ∈ V ∧ U ×ˢ V ⊆ W := fun t =>
    isOpen_prod_iff.mp hW t OnePoint.infty (hinf t)
  choose U V hUo hVo htU hinfV hUV using hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo fun t _ =>
    Set.mem_iUnion.mpr ⟨t, htU t⟩
  let V0 : Set SeqSpace := ⋂ t ∈ s, V t
  have hV0_open : IsOpen V0 := isOpen_biInter_finset fun t _ => hVo t
  have hV0_inf : (OnePoint.infty : SeqSpace) ∈ V0 := Set.mem_iInter₂.mpr fun t _ => hinfV t
  obtain ⟨N, hN⟩ := seqSpace_nhds_infty hV0_open hV0_inf
  refine ⟨N, fun t k hk => ?_⟩
  have ht : t ∈ ⋃ i ∈ s, U i := hs (Set.mem_univ t)
  simp only [Set.mem_iUnion] at ht
  rcases ht with ⟨i, hi, hti⟩
  have hki : (k : SeqSpace) ∈ V i := Set.mem_iInter₂.mp (hN k hk) i hi
  exact hUV i ⟨hti, hki⟩

instance simplex_compactSpace (n : ℕ) : CompactSpace (Simplex n) :=
  isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin (n + 1)))

lemma simplex_isPreconnected (n : ℕ) : IsPreconnected (Set.univ : Set (Simplex n)) := by
  have hc : IsPreconnected (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected
  have : PreconnectedSpace (Simplex n) := isPreconnected_iff_preconnectedSpace.mp hc
  exact isPreconnected_univ

lemma simplex_to_seqSpace_const {n : ℕ} (f : C(Simplex n, SeqSpace)) (t1 t2 : Simplex n) :
    f t1 = f t2 := by
  by_contra hne
  have hex : ∃ k : ℕ, f t1 = (k : SeqSpace) ∨ f t2 = (k : SeqSpace) := by
    cases h1 : f t1 with
    | none =>
      cases h2 : f t2 with
      | none => exact absurd (h1.trans h2.symm) hne
      | some k => exact ⟨k, Or.inr rfl⟩
    | some k => exact ⟨k, Or.inl rfl⟩
  rcases hex with ⟨k, hk⟩
  let W : Set SeqSpace := {(k : SeqSpace)}
  have hcl : IsClopen W := seqSpace_singleton_clopen k
  have hU : IsOpen (f ⁻¹' W) := hcl.isOpen.preimage f.continuous
  have hV : IsOpen (f ⁻¹' Wᶜ) := hcl.isClosed.isOpen_compl.preimage f.continuous
  have hcov : (Set.univ : Set (Simplex n)) ⊆ f ⁻¹' W ∪ f ⁻¹' Wᶜ := fun t _ =>
    by by_cases h : f t ∈ W <;> [exact Or.inl h; exact Or.inr h]
  have hneU : (Set.univ ∩ (f ⁻¹' W)).Nonempty := by
    rcases hk with h1 | h2
    · exact ⟨t1, trivial, h1⟩
    · exact ⟨t2, trivial, h2⟩
  have hneV : (Set.univ ∩ (f ⁻¹' Wᶜ)).Nonempty := by
    rcases hk with h1 | h2
    · exact ⟨t2, trivial, fun h2 => hne (h1.trans h2.symm)⟩
    · exact ⟨t1, trivial, fun h1 => hne (h1.trans h2.symm)⟩
  obtain ⟨t, _, ht1, ht2⟩ := simplex_isPreconnected n (f ⁻¹' W) (f ⁻¹' Wᶜ) hU hV hcov hneU hneV
  exact ht2 ht1

lemma simplex_to_sigma_const {n : ℕ} {ι : Type} {Y : ι → Type} [∀ i, TopologicalSpace (Y i)]
    (f : C(Simplex n, Σ i, Y i)) (t1 t2 : Simplex n) :
    (f t1).1 = (f t2).1 := by
  by_contra hne
  let i0 := (f t1).1
  let W : Set (Σ i, Y i) := Set.range (Sigma.mk i0)
  have hW_open : IsOpen W := by
    rw [isOpen_sigma_iff]
    intro j
    by_cases hji : j = i0
    · rw [hji]
      have : Sigma.mk i0 ⁻¹' W = Set.univ := by ext y; simp [W]
      rw [this]; exact isOpen_univ
    · have : Sigma.mk j ⁻¹' W = ∅ := by
        ext y; simp only [W, Set.mem_preimage, Set.mem_range, Set.mem_empty_iff_false, iff_false]
        rintro ⟨z, hz⟩; exact hji (congrArg Sigma.fst hz).symm
      rw [this]; exact isOpen_empty
  have hWc_open : IsOpen Wᶜ := by
    rw [isOpen_sigma_iff]
    intro j
    by_cases hji : j = i0
    · rw [hji]
      have : Sigma.mk i0 ⁻¹' Wᶜ = ∅ := by ext y; simp [W]
      rw [this]; exact isOpen_empty
    · have : Sigma.mk j ⁻¹' Wᶜ = Set.univ := by
        ext y; simp only [W, Set.mem_preimage, Set.mem_compl_iff, Set.mem_range, Set.mem_univ,
          iff_true]
        rintro ⟨z, hz⟩; exact hji (congrArg Sigma.fst hz).symm
      rw [this]; exact isOpen_univ
  have hU : IsOpen (f ⁻¹' W) := hW_open.preimage f.continuous
  have hV : IsOpen (f ⁻¹' Wᶜ) := hWc_open.preimage f.continuous
  have hcov : (Set.univ : Set (Simplex n)) ⊆ f ⁻¹' W ∪ f ⁻¹' Wᶜ := fun t _ =>
    by by_cases h : f t ∈ W <;> [exact Or.inl h; exact Or.inr h]
  have hneU : (Set.univ ∩ (f ⁻¹' W)).Nonempty := ⟨t1, trivial, (f t1).2, rfl⟩
  have hneV : (Set.univ ∩ (f ⁻¹' Wᶜ)).Nonempty := by
    refine ⟨t2, trivial, ?_⟩
    rintro ⟨y, hy⟩
    have hfst : (⟨i0, y⟩ : Σ i, Y i).1 = (f t2).1 := congrArg Sigma.fst hy
    exact hne hfst
  obtain ⟨t, _, ht1, ht2⟩ := simplex_isPreconnected n (f ⁻¹' W) (f ⁻¹' Wᶜ) hU hV hcov hneU hneV
  exact ht2 ht1

lemma sigma_mk_eq_of_fst_eq {ι : Type} {Y : ι → Type} {i0 : ι} (x : Σ i, Y i) (h : x.1 = i0) :
    Sigma.mk i0 (h ▸ x.2) = x := by
  cases x with
  | mk j y => dsimp at h; subst h; rfl

lemma simplex_lebesgue_two (n : ℕ) {U1 U2 : Set (Simplex n)}
    (hU1 : IsOpen U1) (hU2 : IsOpen U2) (hcov : U1 ∪ U2 = Set.univ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Simplex n, Metric.ball x δ ⊆ U1 ∨ Metric.ball x δ ⊆ U2 := by
  let c : Bool → Set (Simplex n) := fun b => if b then U1 else U2
  have hc : ∀ b, IsOpen (c b) := fun b => by cases b <;> assumption
  have hcu : (Set.univ : Set (Simplex n)) ⊆ ⋃ b : Bool, c b := fun x _ => by
    have hx : x ∈ U1 ∪ U2 := by rw [hcov]; trivial
    rcases hx with h1 | h2
    · exact Set.mem_iUnion.mpr ⟨true, h1⟩
    · exact Set.mem_iUnion.mpr ⟨false, h2⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hc hcu
  refine ⟨δ, hδ, fun x => ?_⟩
  obtain ⟨b, hb⟩ := hball x (Set.mem_univ x)
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

lemma zmod2_tmul_self_ne_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {w : V} (hw : w ≠ 0) : w ⊗ₜ[ZMod 2] w ≠ 0 := by
  let B := Module.Basis.ofVectorSpace (ZMod 2) V
  have hex : ∃ i, B.repr w i ≠ 0 := by
    by_contra hall
    have hr0 : B.repr w = 0 := by ext i; by_contra hi; exact hall ⟨i, hi⟩
    exact hw (B.repr.injective (hr0.trans (map_zero B.repr).symm))
  rcases hex with ⟨i, hi⟩
  have h1 : B.coord i w = 1 := by
    change B.repr w i = 1
    generalize h : B.repr w i = r at hi ⊢
    fin_cases r
    · exact absurd rfl hi
    · rfl
  let ℓ : V →ₗ[ZMod 2] ZMod 2 := B.coord i
  let ψ : V ⊗[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.mul' (ZMod 2) (ZMod 2)).comp (TensorProduct.map ℓ ℓ)
  intro h0
  have hψ := congrArg ψ h0
  simp only [ψ, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply, map_zero,
    ℓ, h1, mul_one] at hψ
  exact one_ne_zero hψ

/-! ### Part C2: Ordinary Singular Chain Complex `SingComplex` over `ZMod 2` -/

abbrev SingChain (X : Type) [TopologicalSpace X] (n : ℕ) : Type := C(Simplex n, X) →₀ ZMod 2

noncomputable def singPush {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) : SingChain X n →ₗ[ZMod 2] SingChain Y n :=
  Finsupp.lsum (ZMod 2) fun σ => LinearMap.id.smulRight (Finsupp.single (f.comp σ) 1)

lemma singPush_single {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (σ : C(Simplex n, X)) :
    singPush f (Finsupp.single σ 1) = Finsupp.single (f.comp σ) 1 := by
  simp [singPush]

lemma singPush_id {X : Type} [TopologicalSpace X] {n : ℕ} :
    singPush (n := n) (ContinuousMap.id X) = LinearMap.id := by
  apply LinearMap.ext; intro c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ r => rw [finsupp_single_z2, map_smul, singPush_single]; rfl

lemma singPush_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n : ℕ} (g : C(Y, Z)) (f : C(X, Y)) :
    singPush (n := n) (g.comp f) = (singPush g).comp (singPush f) := by
  apply LinearMap.ext; intro c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ r =>
    rw [finsupp_single_z2, map_smul, LinearMap.comp_apply, map_smul, singPush_single,
      singPush_single, map_smul, singPush_single]
    rfl

noncomputable def singD {X : Type} [TopologicalSpace X] (n : ℕ) :
    SingChain X (n + 1) →ₗ[ZMod 2] SingChain X n :=
  Finsupp.lsum (ZMod 2) fun σ =>
    LinearMap.id.smulRight (∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) 1)

lemma singD_single {X : Type} [TopologicalSpace X] (n : ℕ) (σ : C(Simplex (n + 1), X)) :
    singD n (Finsupp.single σ 1) = ∑ i : Fin (n + 2), Finsupp.single (σ.comp (faceMap i)) 1 := by
  simp [singD]

noncomputable abbrev SingComplex (X : Type) [TopologicalSpace X] : Z2Complex where
  C n := SingChain X n
  d n := singD n
  d_comp_d n c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single σ r =>
      rw [finsupp_single_z2, map_smul, map_smul, singD_single, map_sum]
      simp_rw [singD_single, ContinuousMap.comp_assoc]
      rw [Finset.sum_comm]
      have h0 := faceMap_comp_sum_zero (n := n)
        (F := fun φ => Finsupp.single (σ.comp φ) (1 : ZMod 2))
      rw [h0, smul_zero]

noncomputable abbrev SingMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Z2ChainMap (SingComplex X) (SingComplex Y) where
  f _ := singPush f
  comm n c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single σ r =>
      rw [finsupp_single_z2, map_smul, map_smul, map_smul, map_smul]
      change r • singPush f (singD n (Finsupp.single σ 1)) =
        r • singD n (singPush f (Finsupp.single σ 1))
      rw [singD_single, singPush_single, singD_single, map_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [singPush_single]; rfl

lemma singPush_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {f : C(X, Y)} (hf : Function.Injective f) :
    Function.Injective (singPush (n := n) f) := by
  intro x y hxy
  have hcomp_inj : Function.Injective (fun σ : C(Simplex n, X) => f.comp σ) := by
    intro σ1 σ2 h; apply ContinuousMap.ext; intro t
    exact hf (congrArg (fun φ : C(Simplex n, Y) => φ t) h)
  have hEq : ∀ (c : SingChain X n) (σ : C(Simplex n, X)),
      singPush f c (f.comp σ) = c σ := by
    intro c σ
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single τ r =>
      rw [finsupp_single_z2, map_smul, singPush_single, Finsupp.smul_apply, Finsupp.smul_apply]
      congr 1
      by_cases h : τ = σ
      · subst h; simp
      · rw [Finsupp.single_eq_of_ne (fun he => h (hcomp_inj he.symm)),
          Finsupp.single_eq_of_ne (Ne.symm h)]
  ext σ
  rw [← hEq x σ, ← hEq y σ, hxy]

noncomputable abbrev SingIncl {X : Type} [TopologicalSpace X] (A : Set X) :
    Z2ChainMap (SingComplex A) (SingComplex X) :=
  SingMap (inclSub A)

lemma SingIncl_injective {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    Function.Injective ((SingIncl A).f n) :=
  singPush_injective Subtype.val_injective

noncomputable abbrev SingRel (X : Type) [TopologicalSpace X] (A : Set X) : Z2Complex :=
  Z2QuotComplex (SingIncl A).rangeSub

lemma mem_singIncl_range_iff {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (c : SingChain X n) :
    c ∈ (SingIncl A).rangeSub.sub n ↔ ∀ σ ∈ c.support, ∀ t, σ t ∈ A := by
  constructor
  · rintro ⟨a, rfl⟩ σ hσ t
    have hne : singPush (inclSub A) a σ ≠ 0 := Finsupp.mem_support_iff.mp hσ
    have hsum : singPush (inclSub A) a =
        ∑ τ ∈ a.support, a τ • Finsupp.single ((inclSub A).comp τ) 1 := by
      conv_lhs => rw [← Finsupp.sum_single a, Finsupp.sum]
      rw [map_sum]; refine Finset.sum_congr rfl fun τ _ => ?_
      rw [finsupp_single_z2, map_smul, singPush_single]
    rw [hsum, Finsupp.finsetSum_apply] at hne
    obtain ⟨τ, _, hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hEq : (inclSub A).comp τ = σ := by
      by_contra hneq
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hneq), smul_zero] at hτ
      exact hτ rfl
    rw [← hEq]; exact (τ t).2
  · intro h
    let liftσ : ∀ σ : C(Simplex n, X), (∀ t, σ t ∈ A) → C(Simplex n, A) := fun σ hσ =>
      ⟨fun t => ⟨σ t, hσ t⟩, σ.continuous.subtype_mk hσ⟩
    refine ⟨∑ σ ∈ c.support.attach, c σ.1 • Finsupp.single (liftσ σ.1 (h σ.1 σ.2)) 1, ?_⟩
    change singPush (inclSub A) _ = c
    rw [map_sum]
    conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    rw [← Finset.sum_attach c.support]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, singPush_single, ← finsupp_single_z2]
    rfl

lemma singRel_empty_sub {X : Type} [TopologicalSpace X] (n : ℕ) :
    (SingIncl (X := X) ∅).rangeSub.sub n = ⊥ := by
  ext c; rw [Submodule.mem_bot, mem_singIncl_range_iff]
  constructor
  · intro h; ext σ; by_contra hne
    exact h σ (Finsupp.mem_support_iff.mpr hne) (stdVertex 0)
  · rintro rfl σ hσ; simp at hσ

noncomputable def SingRelMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    Z2ChainMap (SingRel X A) (SingRel Y B) :=
  (SingMap f).mapQuot (by
    rintro n _ ⟨a, rfl⟩
    refine ⟨(SingMap (restrictPair f hf)).f n a, ?_⟩
    change singPush (inclSub B) (singPush (restrictPair f hf) a) =
      singPush f (singPush (inclSub A) a)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singPush_comp, ← singPush_comp]
    rfl)

lemma SingRelMap_id {X : Type} [TopologicalSpace X] (A : Set X) :
    SingRelMap (ContinuousMap.id X) (Set.mapsTo_id A) = Z2ChainMap.id (SingRel X A) := by
  refine Z2ChainMap.ext fun n q => ?_
  rcases Z2Quot.mk_surjective (SingIncl A).rangeSub n q with ⟨c, rfl⟩
  change Z2Quot.mk _ (singPush (ContinuousMap.id X) c) = Z2Quot.mk _ c
  rw [singPush_id]; rfl

lemma SingRelMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z}
    (g : C(Y, Z)) (hg : Set.MapsTo g B C) (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    SingRelMap (g.comp f) (hg.comp hf) = (SingRelMap g hg).comp (SingRelMap f hf) := by
  refine Z2ChainMap.ext fun n q => ?_
  rcases Z2Quot.mk_surjective (SingIncl A).rangeSub n q with ⟨c, rfl⟩
  change Z2Quot.mk (SingIncl C).rangeSub (singPush (g.comp f) c) =
    Z2Quot.mk (SingIncl C).rangeSub (singPush g (singPush f c))
  rw [singPush_comp]; rfl

/-- Homotopy invariance of `SingRel` via `prismMap`. -/
lemma SingRel_homotopy_inv (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (F : C(X × Set.Icc (0 : ℝ) 1, Y))
    (hF : ∀ x ∈ A, ∀ t : Set.Icc (0 : ℝ) 1, F (x, t) ∈ B) :
    (SingRelMap (homotopyZero F) (fun x hx => hF x hx ⟨0, unitInterval.zero_mem⟩)).mapH n =
      (SingRelMap (homotopyOne F) (fun x hx => hF x hx ⟨1, unitInterval.one_mem⟩)).mapH n := by
  let P_abs : ∀ k, SingChain X k →ₗ[ZMod 2] SingChain Y (k + 1) := fun k =>
    Finsupp.lsum (ZMod 2) fun σ =>
      LinearMap.id.smulRight (∑ j : Fin (k + 1),
        Finsupp.single (F.comp ((σ.prodMap (ContinuousMap.id _)).comp (prismMap k j))) 1)
  have hP_single : ∀ k (σ : C(Simplex k, X)),
      P_abs k (Finsupp.single σ 1) = ∑ j : Fin (k + 1),
        Finsupp.single (F.comp ((σ.prodMap (ContinuousMap.id _)).comp (prismMap k j))) 1 := by
    intro k σ; simp [P_abs]
  have hP_sub : ∀ k {c : SingChain X k}, c ∈ (SingIncl A).rangeSub.sub k →
      P_abs k c ∈ (SingIncl B).rangeSub.sub (k + 1) := by
    intro k c hc
    rcases hc with ⟨a, rfl⟩
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | single σ r =>
      rw [finsupp_single_z2, map_smul, map_smul]
      refine Submodule.smul_mem _ _ ?_
      change P_abs k (singPush (inclSub A) (Finsupp.single σ 1)) ∈ _
      rw [singPush_single, hP_single]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [mem_singIncl_range_iff]
      intro τ hτ t
      have hEq : τ = F.comp ((((inclSub A).comp σ).prodMap (ContinuousMap.id _)).comp
          (prismMap k j)) :=
        Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
      rw [hEq]
      exact hF (σ (prismMap k j t).1).1 (σ (prismMap k j t).1).2 (prismMap k j t).2
  let P_rel : ∀ k, (SingRel X A).C k →ₗ[ZMod 2] (SingRel Y B).C (k + 1) := fun k =>
    Submodule.mapQ ((SingIncl A).rangeSub.sub k) ((SingIncl B).rangeSub.sub (k + 1))
      (P_abs k) (fun _ h => hP_sub k h)
  refine Z2ChainMap.mapH_eq_of_homotopy _ _ P_rel ?_ ?_ n
  · intro q
    rcases Z2Quot.mk_surjective (SingIncl A).rangeSub 0 q with ⟨c, rfl⟩
    change Z2Quot.mk (SingIncl B).rangeSub (singPush (homotopyZero F) c) +
        Z2Quot.mk (SingIncl B).rangeSub (singPush (homotopyOne F) c) =
      Z2Quot.mk (SingIncl B).rangeSub (singD 0 (P_abs 0 c))
    rw [← Z2Quot.mk_add]
    apply congrArg (Z2Quot.mk _)
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc (singPush (homotopyZero F) x + singPush (homotopyZero F) y) +
            (singPush (homotopyOne F) x + singPush (homotopyOne F) y)
          = (singPush (homotopyZero F) x + singPush (homotopyOne F) x) +
            (singPush (homotopyZero F) y + singPush (homotopyOne F) y) := by abel
        _ = singD 0 (P_abs 0 x) + singD 0 (P_abs 0 y) := by rw [hx, hy]
    | single σ r =>
      rw [finsupp_single_z2]
      simp only [map_smul, ← smul_add]
      congr 1
      rw [singPush_single, singPush_single, hP_single, Fin.sum_univ_one, singD_single]
      have h0 := prism_boundary_zero
        (F := fun φ =>
          Finsupp.single (F.comp ((σ.prodMap (ContinuousMap.id _)).comp φ)) (1 : ZMod 2))
      have hz0 : (homotopyZero F).comp σ =
          F.comp ((σ.prodMap (ContinuousMap.id _)).comp (simplexTimeZero 0)) := by
        apply ContinuousMap.ext; intro t; rfl
      have hz1 : (homotopyOne F).comp σ =
          F.comp ((σ.prodMap (ContinuousMap.id _)).comp (simplexTimeOne 0)) := by
        apply ContinuousMap.ext; intro t; rfl
      have hfc0 : ∀ i : Fin 2,
          (F.comp ((σ.prodMap (ContinuousMap.id _)).comp (prismMap 0 0))).comp (faceMap i) =
          F.comp ((σ.prodMap (ContinuousMap.id _)).comp ((prismMap 0 0).comp (faceMap i))) := by
        intro i; apply ContinuousMap.ext; intro t; rfl
      rw [hz0, hz1, add_comm (Finsupp.single _ _)]
      simp_rw [hfc0]
      exact h0.symm
  · intro m q
    rcases Z2Quot.mk_surjective (SingIncl A).rangeSub (m + 1) q with ⟨c, rfl⟩
    change Z2Quot.mk (SingIncl B).rangeSub (singPush (homotopyZero F) c) +
        Z2Quot.mk (SingIncl B).rangeSub (singPush (homotopyOne F) c) =
      Z2Quot.mk (SingIncl B).rangeSub (singD (m + 1) (P_abs (m + 1) c)) +
        Z2Quot.mk (SingIncl B).rangeSub (P_abs m (singD m c))
    rw [← Z2Quot.mk_add, ← Z2Quot.mk_add]
    apply congrArg (Z2Quot.mk _)
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      calc (singPush (homotopyZero F) x + singPush (homotopyZero F) y) +
            (singPush (homotopyOne F) x + singPush (homotopyOne F) y)
          = (singPush (homotopyZero F) x + singPush (homotopyOne F) x) +
            (singPush (homotopyZero F) y + singPush (homotopyOne F) y) := by abel
        _ = (singD (m + 1) (P_abs (m + 1) x) + P_abs m (singD m x)) +
            (singD (m + 1) (P_abs (m + 1) y) + P_abs m (singD m y)) := by rw [hx, hy]
        _ = (singD (m + 1) (P_abs (m + 1) x) + singD (m + 1) (P_abs (m + 1) y)) +
            (P_abs m (singD m x) + P_abs m (singD m y)) := by abel
    | single σ r =>
      rw [finsupp_single_z2]
      simp only [map_smul, ← smul_add]
      congr 1
      rw [singPush_single, singPush_single, hP_single, map_sum, singD_single, map_sum]
      simp_rw [singD_single, hP_single]
      have h1 := prism_boundary_succ m
        (F := fun φ =>
          Finsupp.single (F.comp ((σ.prodMap (ContinuousMap.id _)).comp φ)) (1 : ZMod 2))
      have hz0 : (homotopyZero F).comp σ =
          F.comp ((σ.prodMap (ContinuousMap.id _)).comp (simplexTimeZero (m + 1))) := by
        apply ContinuousMap.ext; intro t; rfl
      have hz1 : (homotopyOne F).comp σ =
          F.comp ((σ.prodMap (ContinuousMap.id _)).comp (simplexTimeOne (m + 1))) := by
        apply ContinuousMap.ext; intro t; rfl
      have hfc1 : ∀ (j : Fin (m + 2)) (i : Fin (m + 3)),
          (F.comp ((σ.prodMap (ContinuousMap.id _)).comp (prismMap (m + 1) j))).comp (faceMap i) =
          F.comp ((σ.prodMap (ContinuousMap.id _)).comp
            ((prismMap (m + 1) j).comp (faceMap i))) := by
        intro j i; apply ContinuousMap.ext; intro t; rfl
      have hfc2 : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
          F.comp (((σ.comp (faceMap i)).prodMap (ContinuousMap.id _)).comp (prismMap m j)) =
          F.comp ((σ.prodMap (ContinuousMap.id _)).comp
            (((faceMap i).prodMap (ContinuousMap.id _)).comp (prismMap m j))) := by
        intro i j; apply ContinuousMap.ext; intro t; rfl
      rw [hz0, hz1, add_comm (Finsupp.single _ _)]
      simp_rw [hfc1, hfc2]
      exact h1.symm

/-- Evaluation of an affine chain in `Simplex m` along a singular simplex `σ : Simplex m → X`. -/
noncomputable def evalAffSing {X : Type} [TopologicalSpace X] {k m : ℕ}
    (σ : C(Simplex m, X)) : AffChain k m →ₗ[ZMod 2] SingChain X k :=
  Finsupp.lsum (ZMod 2) fun v => LinearMap.id.smulRight (Finsupp.single (σ.comp (affMap v)) 1)

lemma evalAffSing_single {X : Type} [TopologicalSpace X] {k m : ℕ}
    (σ : C(Simplex m, X)) (v : Fin (k + 1) → Simplex m) :
    evalAffSing σ (Finsupp.single v 1) = Finsupp.single (σ.comp (affMap v)) 1 := by
  simp [evalAffSing]

lemma evalAffSing_dAff {X : Type} [TopologicalSpace X] {k m : ℕ}
    (σ : C(Simplex m, X)) (c : AffChain (k + 1) m) :
    evalAffSing σ (dAff c) = singD k (evalAffSing σ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul, map_smul, dAff_single, evalAffSing_single,
      singD_single, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAffSing_single, ← affMap_comp_faceMap]; rfl

lemma evalAffSing_postAff {X : Type} [TopologicalSpace X] {k m m' : ℕ}
    (σ : C(Simplex m', X)) (u : Fin (m + 1) → Simplex m') (c : AffChain k m) :
    evalAffSing σ (postAff u c) = evalAffSing (σ.comp (affMap u)) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul, postAff_single, evalAffSing_single,
      evalAffSing_single, ContinuousMap.comp_assoc, affMap_comp]

lemma singPush_evalAffSing {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k m : ℕ}
    (f : C(X, Y)) (σ : C(Simplex m, X)) (c : AffChain k m) :
    singPush f (evalAffSing σ c) = evalAffSing (f.comp σ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul, evalAffSing_single, singPush_single,
      evalAffSing_single, ContinuousMap.comp_assoc]

noncomputable def singSdOp (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingChain X n →ₗ[ZMod 2] SingChain X n :=
  Finsupp.lsum (ZMod 2) fun σ =>
    LinearMap.id.smulRight (evalAffSing σ (sdAff n n (Finsupp.single stdVertex 1)))

lemma singSdOp_single {X : Type} [TopologicalSpace X] (n : ℕ) (σ : C(Simplex n, X)) :
    singSdOp X n (Finsupp.single σ 1) = evalAffSing σ (sdAff n n (Finsupp.single stdVertex 1)) := by
  simp [singSdOp]

lemma singSdOp_evalAffSing {X : Type} [TopologicalSpace X] {n m : ℕ}
    (σ : C(Simplex m, X)) (c : AffChain n m) :
    singSdOp X n (evalAffSing σ c) = evalAffSing σ (sdAff m n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul, map_smul, evalAffSing_single,
      singSdOp_single, ← evalAffSing_postAff σ v, postAff_sdAff v n, postAff_single]
    have hv : (fun i : Fin (n + 1) => affMap v (stdVertex i)) = v := by
      funext i; exact affMap_apply_stdVertex v i
    rw [hv]

lemma singSdOp_iter_single {X : Type} [TopologicalSpace X] (n r : ℕ) (σ : C(Simplex n, X)) :
    (singSdOp X n)^[r] (Finsupp.single σ 1) =
      evalAffSing σ ((sdAff n n)^[r] (Finsupp.single stdVertex 1)) := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero, id_eq, evalAffSing_single, affMap_stdVertex,
      ContinuousMap.comp_id]
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, singSdOp_evalAffSing]

noncomputable abbrev SingSd (X : Type) [TopologicalSpace X] :
    Z2ChainMap (SingComplex X) (SingComplex X) where
  f n := singSdOp X n
  comm n c := by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single σ r =>
      rw [finsupp_single_z2, map_smul, map_smul, map_smul, map_smul]
      congr 1
      change singSdOp X n (singD n (Finsupp.single σ 1)) =
        singD n (singSdOp X (n + 1) (Finsupp.single σ 1))
      rw [singSdOp_single, ← evalAffSing_dAff, dAff_sdAff,
        dAff_single (n := n) (m := n + 1) stdVertex, map_sum (sdAff (n + 1) n),
        map_sum (evalAffSing σ), singD_single, map_sum (singSdOp X n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [singSdOp_single]
      change evalAffSing (σ.comp (affMap (fun j => stdVertex (i.succAbove j)))) _ = _
      rw [← evalAffSing_postAff σ (fun j => stdVertex (i.succAbove j)),
        postAff_sdAff _ n, postAff_single]
      have hf : (fun j : Fin (n + 1) =>
          affMap (fun k => stdVertex (i.succAbove k)) (stdVertex j)) =
          fun j => stdVertex (i.succAbove j) := by
        funext j; exact affMap_apply_stdVertex _ j
      rw [hf]

noncomputable def singKOp (X : Type) [TopologicalSpace X] (n : ℕ) :
    SingChain X n →ₗ[ZMod 2] SingChain X (n + 1) :=
  Finsupp.lsum (ZMod 2) fun σ =>
    LinearMap.id.smulRight (evalAffSing σ (kAff n n (Finsupp.single stdVertex 1)))

lemma singKOp_single {X : Type} [TopologicalSpace X] (n : ℕ) (σ : C(Simplex n, X)) :
    singKOp X n (Finsupp.single σ 1) = evalAffSing σ (kAff n n (Finsupp.single stdVertex 1)) := by
  simp [singKOp]

lemma singSdOp_preserves_range {X : Type} [TopologicalSpace X] (W : Set X) (n : ℕ)
    {c : SingChain X n} (hc : c ∈ (SingIncl W).rangeSub.sub n) :
    singSdOp X n c ∈ (SingIncl W).rangeSub.sub n := by
  rcases hc with ⟨a, rfl⟩
  refine ⟨singSdOp W n a, ?_⟩
  change singPush (inclSub W) (singSdOp W n a) = singSdOp X n (singPush (inclSub W) a)
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul, map_smul, singSdOp_single,
      singPush_single, singSdOp_single, singPush_evalAffSing]

lemma singKOp_preserves_range {X : Type} [TopologicalSpace X] (W : Set X) (n : ℕ)
    {c : SingChain X n} (hc : c ∈ (SingIncl W).rangeSub.sub n) :
    singKOp X n c ∈ (SingIncl W).rangeSub.sub (n + 1) := by
  rcases hc with ⟨a, rfl⟩
  refine ⟨singKOp W n a, ?_⟩
  change singPush (inclSub W) (singKOp W n a) = singKOp X n (singPush (inclSub W) a)
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single σ r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul, map_smul, singKOp_single,
      singPush_single, singKOp_single, singPush_evalAffSing]

/-- Excision for `SingRel` on ANY topological space (no `T2Space` assumption!). -/
lemma SingRel_excision (n : ℕ) (X : Type) [TopologicalSpace X] (U A : Set X)
    (hUA : closure U ⊆ interior A) :
    Function.Bijective
      ((SingRelMap (inclSub Uᶜ) (B := A) (A := Subtype.val ⁻¹' A) (fun _ hx => hx)).mapH n) := by
  let Asub : Z2Subcomplex (SingComplex X) := (SingIncl A).rangeSub
  let Bsub : Z2Subcomplex (SingComplex X) :=
    { sub := fun k => (SingIncl A).rangeSub.sub k ⊔ (SingIncl Uᶜ).rangeSub.sub k
      d_mem := fun k x hx => by
        rw [Submodule.mem_sup] at hx ⊢
        rcases hx with ⟨a, ha, u, hu, rfl⟩
        exact ⟨singD k a, (SingIncl A).rangeSub.d_mem k ha,
          singD k u, (SingIncl Uᶜ).rangeSub.d_mem k hu, (map_add _ _ _).symm⟩ }
  let BComplex : Z2Complex :=
    { C := fun k => Bsub.sub k
      d := fun k =>
        { toFun := fun x => ⟨singD k x.1, Bsub.d_mem k x.2⟩
          map_add' := fun x y => Subtype.ext ((singD k).map_add x.1 y.1)
          map_smul' := fun r x => Subtype.ext ((singD k).map_smul r x.1) }
      d_comp_d := fun k x => Subtype.ext ((SingComplex X).d_comp_d k x.1) }
  let AinB : Z2Subcomplex BComplex :=
    { sub := fun k => (Asub.sub k).comap (Bsub.sub k).subtype
      d_mem := fun k _ hx => Asub.d_mem k hx }
  let inclBX : Z2ChainMap BComplex (SingComplex X) :=
    { f := fun k => (Bsub.sub k).subtype
      comm := fun _ _ => rfl }
  let inclQuot : Z2ChainMap (Z2QuotComplex AinB) (Z2QuotComplex Asub) :=
    inclBX.mapQuot (fun _ _ hx => hx)
  -- Step 1: Algebraic chain isomorphism SingRel Uᶜ (val ⁻¹' A) ≃ Z2QuotComplex AinB
  let toB : Z2ChainMap (SingComplex ↥(Uᶜ)) BComplex :=
    { f := fun k =>
        { toFun := fun x => ⟨(SingIncl Uᶜ).f k x, Submodule.mem_sup_right ⟨x, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (map_add _ _ _)
          map_smul' := fun r x => Subtype.ext (map_smul _ _ _) }
      comm := fun k x => Subtype.ext ((SingIncl Uᶜ).comm k x) }
  let toQuot : Z2ChainMap (SingRel ↥(Uᶜ) (Subtype.val ⁻¹' A)) (Z2QuotComplex AinB) :=
    toB.mapQuot (by
      rintro k _ ⟨a, rfl⟩
      change (SingIncl Uᶜ).f k ((SingIncl (Subtype.val ⁻¹' A)).f k a) ∈ (SingIncl A).rangeSub.sub k
      rw [mem_singIncl_range_iff]
      intro σ hσ t
      have h1 : σ ∈ ((SingIncl Uᶜ).f k ((SingIncl (Subtype.val ⁻¹' A)).f k a)).support := hσ
      have h2 := (mem_singIncl_range_iff (Subtype.val ⁻¹' A) k _).mp ⟨a, rfl⟩
      -- Simpler: use singPush_comp directly!
      have hcomp : singPush (inclSub Uᶜ) (singPush (inclSub (Subtype.val ⁻¹' A)) a) =
          singPush (inclSub A) (singPush (restrictPair (inclSub Uᶜ) (fun _ hx => hx)) a) := by
        have h1 : (singPush (n := k) (inclSub Uᶜ)).comp (singPush (inclSub (Subtype.val ⁻¹' A))) =
            (singPush (inclSub A)).comp
              (singPush (restrictPair (inclSub Uᶜ) (fun _ hx => hx))) := by
          rw [← singPush_comp, ← singPush_comp]; rfl
        exact congrArg (fun φ : SingChain _ k →ₗ[ZMod 2] SingChain X k => φ a) h1
      exact (mem_singIncl_range_iff A k _).mp ⟨_, hcomp.symm⟩ σ h1 t)
  have htoQuot_bij : ∀ k, Function.Bijective (toQuot.f k) := by
    intro k
    constructor
    · intro q1 q2 hq
      rw [zmod2_eq_iff_add_eq_zero] at hq ⊢
      rw [← map_add] at hq
      generalize q1 + q2 = q at hq ⊢
      rcases Z2Quot.mk_surjective _ k q with ⟨x, rfl⟩
      dsimp only [toQuot] at hq
      rw [Z2ChainMap.mapQuot_mk, Z2Quot.mk_eq_zero_iff] at hq
      rw [Z2Quot.mk_eq_zero_iff, mem_singIncl_range_iff]
      have hxA : ∀ σ ∈ ((SingIncl Uᶜ).f k x).support, ∀ t, σ t ∈ A :=
        (mem_singIncl_range_iff A k _).mp hq
      intro σ hσ t
      have hne : ((SingIncl Uᶜ).f k x) ((inclSub Uᶜ).comp σ) ≠ 0 := by
        have hEq : ∀ (c : SingChain ↥(Uᶜ) k),
            singPush (inclSub Uᶜ) c ((inclSub Uᶜ).comp σ) = c σ := by
          intro c
          induction c using Finsupp.induction_linear with
          | zero => simp
          | add a b ha hb => simp [ha, hb]
          | single τ r =>
            rw [finsupp_single_z2, map_smul, singPush_single, Finsupp.smul_apply,
              Finsupp.smul_apply]
            congr 1
            by_cases he : τ = σ
            · subst he; simp
            · rw [Finsupp.single_eq_of_ne (fun h => he (by
                  apply ContinuousMap.ext; intro s
                  exact Subtype.val_injective (congrArg (fun φ : C(Simplex k, X) => φ s) h.symm))),
                Finsupp.single_eq_of_ne (Ne.symm he)]
        change singPush (inclSub Uᶜ) x ((inclSub Uᶜ).comp σ) ≠ 0
        rw [hEq]
        exact Finsupp.mem_support_iff.mp hσ
      exact hxA ((inclSub Uᶜ).comp σ) (Finsupp.mem_support_iff.mpr hne) t
    · intro q
      rcases Z2Quot.mk_surjective AinB k q with ⟨⟨x, hx⟩, rfl⟩
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨a, ha, u, ⟨y, rfl⟩, rfl⟩
      refine ⟨Z2Quot.mk _ y, ?_⟩
      dsimp only [toQuot]
      rw [Z2ChainMap.mapQuot_mk, Z2Quot.mk_eq_iff AinB k]
      change ((SingIncl Uᶜ).f k y + (a + (SingIncl Uᶜ).f k y)) ∈ Asub.sub k
      have : (SingIncl Uᶜ).f k y + (a + (SingIncl Uᶜ).f k y) = a := by
        rw [add_comm a, ← add_assoc, zmod2_add_self, zero_add]
      rw [this]; exact ha
  -- Step 2: Abstract excision Z2Excision_bijective on SingSd and singKOp
  have hsdA : ∀ k {x}, x ∈ Asub.sub k → (SingSd X).f k x ∈ Asub.sub k :=
    fun k _ hx => singSdOp_preserves_range A k hx
  have hsdB : ∀ k {x}, x ∈ Bsub.sub k → (SingSd X).f k x ∈ Bsub.sub k := by
    intro k x hx
    rw [Submodule.mem_sup] at hx ⊢
    rcases hx with ⟨a, ha, u, hu, rfl⟩
    exact ⟨_, singSdOp_preserves_range A k ha, _, singSdOp_preserves_range Uᶜ k hu,
      (map_add _ _ _).symm⟩
  have hKA : ∀ k {x}, x ∈ Asub.sub k → singKOp X k x ∈ Asub.sub (k + 1) :=
    fun k _ hx => singKOp_preserves_range A k hx
  have hKB : ∀ k {x}, x ∈ Bsub.sub k → singKOp X k x ∈ Bsub.sub (k + 1) := by
    intro k x hx
    rw [Submodule.mem_sup] at hx ⊢
    rcases hx with ⟨a, ha, u, hu, rfl⟩
    exact ⟨_, singKOp_preserves_range A k ha, _, singKOp_preserves_range Uᶜ k hu,
      (map_add _ _ _).symm⟩
  have hK0 : ∀ x : (SingComplex X).C 0,
      (SingSd X).f 0 x + x = (SingComplex X).d 0 (singKOp X 0 x) := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      calc ((SingSd X).f 0 a + (SingSd X).f 0 b) + (a + b)
          = ((SingSd X).f 0 a + a) + ((SingSd X).f 0 b + b) := by abel
        _ = (SingComplex X).d 0 (singKOp X 0 a) + (SingComplex X).d 0 (singKOp X 0 b) := by
            rw [ha, hb]
    | single σ r =>
      rw [finsupp_single_z2]; simp only [map_smul, ← smul_add]; congr 1
      change singSdOp X 0 (Finsupp.single σ 1) + Finsupp.single σ 1 =
        singD 0 (singKOp X 0 (Finsupp.single σ 1))
      rw [singSdOp_single, singKOp_single, ← evalAffSing_dAff, ← dAff_kAff_zero 0, map_add,
        evalAffSing_single, affMap_stdVertex, ContinuousMap.comp_id]
  have hKsucc : ∀ k (x : (SingComplex X).C (k + 1)),
      (SingSd X).f (k + 1) x + x =
        (SingComplex X).d (k + 1) (singKOp X (k + 1) x) + singKOp X k ((SingComplex X).d k x) := by
    intro k x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add]
      calc ((SingSd X).f (k + 1) a + (SingSd X).f (k + 1) b) + (a + b)
          = ((SingSd X).f (k + 1) a + a) + ((SingSd X).f (k + 1) b + b) := by abel
        _ = _ := by rw [ha, hb]; abel
    | single σ r =>
      rw [finsupp_single_z2]; simp only [map_smul, ← smul_add]; congr 1
      change singSdOp X (k + 1) (Finsupp.single σ 1) + Finsupp.single σ 1 =
        singD (k + 1) (singKOp X (k + 1) (Finsupp.single σ 1)) +
          singKOp X k (singD k (Finsupp.single σ 1))
      rw [singSdOp_single, singKOp_single, ← evalAffSing_dAff, singD_single, map_sum]
      have hKsum : ∑ i : Fin (k + 2), singKOp X k (Finsupp.single (σ.comp (faceMap i)) 1) =
          evalAffSing σ (kAff (k + 1) k (dAff (Finsupp.single stdVertex 1))) := by
        rw [dAff_single, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [singKOp_single]
        change evalAffSing (σ.comp (affMap (fun j => stdVertex (i.succAbove j)))) _ = _
        rw [← evalAffSing_postAff σ (fun j => stdVertex (i.succAbove j)),
          postAff_kAff _ k, postAff_single]
        have hf : (fun j : Fin (k + 1) =>
            affMap (fun s => stdVertex (i.succAbove s)) (stdVertex j)) =
            fun j => stdVertex (i.succAbove j) := by
          funext j; exact affMap_apply_stdVertex _ j
        rw [hf]
      rw [hKsum, ← map_add, ← dAff_kAff_succ (k + 1) k, map_add, evalAffSing_single,
        affMap_stdVertex, ContinuousMap.comp_id]
  have hsmall : ∀ k (x : (SingComplex X).C k), ∃ m : ℕ, ((SingSd X).f k)^[m] x ∈ Bsub.sub k := by
    intro k x
    have hsingle : ∀ σ : C(Simplex k, X),
        ∃ m : ℕ, ((SingSd X).f k)^[m] (Finsupp.single σ 1) ∈ Bsub.sub k := by
      intro σ
      have hcov : σ ⁻¹' interior A ∪ σ ⁻¹' (closure U)ᶜ = Set.univ := by
        ext t; simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_univ,
          iff_true]
        by_cases h : σ t ∈ closure U
        · exact Or.inl (hUA h)
        · exact Or.inr h
      obtain ⟨δ, hδ, hball⟩ := simplex_lebesgue_two k
        (isOpen_interior.preimage σ.continuous)
        (isClosed_closure.isOpen_compl.preimage σ.continuous) hcov
      obtain ⟨m, hm⟩ := exists_sdAff_small k hδ
      refine ⟨m, ?_⟩
      change (singSdOp X k)^[m] (Finsupp.single σ 1) ∈ Bsub.sub k
      rw [singSdOp_iter_single]
      set c := (sdAff k k)^[m] (Finsupp.single stdVertex 1)
      have hsum : evalAffSing σ c =
          ∑ u ∈ c.support, c u • Finsupp.single (σ.comp (affMap u)) 1 := by
        conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum]
        rw [map_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [finsupp_single_z2, map_smul, evalAffSing_single]
      rw [hsum]
      refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_
      have hball_u : ∀ t : Simplex k, affMap u t ∈ Metric.ball (affMap u (stdVertex 0)) δ :=
        fun t => hm u hu t (stdVertex 0)
      rcases hball (affMap u (stdVertex 0)) with h1 | h2
      · refine Submodule.mem_sup_left ?_
        rw [mem_singIncl_range_iff]
        intro τ hτ t
        have hEq : τ = σ.comp (affMap u) :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
        rw [hEq]
        exact interior_subset (h1 (hball_u t))
      · refine Submodule.mem_sup_right ?_
        rw [mem_singIncl_range_iff]
        intro τ hτ t
        have hEq : τ = σ.comp (affMap u) :=
          Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
        rw [hEq]
        exact fun hU => h2 (hball_u t) (subset_closure hU)
    have hstep : ∀ (a b : ℕ) (y : SingChain X k),
        ((SingSd X).f k)^[a] y ∈ Bsub.sub k → a ≤ b → ((SingSd X).f k)^[b] y ∈ Bsub.sub k := by
      intro a b y hy hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction d with
      | zero => simpa using hy
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        exact hsdB k ih
    induction x using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a b ha hb =>
      rcases ha with ⟨m1, hm1⟩; rcases hb with ⟨m2, hm2⟩
      refine ⟨max m1 m2, ?_⟩
      have hlin : ∀ m (y z : SingChain X k),
          ((SingSd X).f k)^[m] (y + z) = ((SingSd X).f k)^[m] y + ((SingSd X).f k)^[m] z := by
        intro m y z
        induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, map_add]
      rw [hlin]
      exact Submodule.add_mem _ (hstep m1 _ a hm1 (le_max_left _ _))
        (hstep m2 _ b hm2 (le_max_right _ _))
    | single σ r =>
      rcases hsingle σ with ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have hsmul : ∀ (j : ℕ) (y : SingChain X k),
          ((SingSd X).f k)^[j] (r • y) = r • ((SingSd X).f k)^[j] y := by
        intro j y; induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
      rw [finsupp_single_z2, hsmul]
      exact Submodule.smul_mem _ _ hm
  have hExc := Z2Excision_bijective Asub Bsub (SingSd X) hsdA hsdB (singKOp X) hKA hKB hK0 hKsucc
    hsmall n
  have hIso := toQuot.mapH_bijective_of_bijective htoQuot_bij n
  have hcomp : SingRelMap (inclSub Uᶜ) (B := A) (A := Subtype.val ⁻¹' A) (fun _ hx => hx) =
      inclQuot.comp toQuot := by
    refine Z2ChainMap.ext fun k q => ?_
    rcases Z2Quot.mk_surjective _ k q with ⟨x, rfl⟩
    rfl
  rw [hcomp, Z2ChainMap.mapH_comp]
  exact hExc.comp hIso

/-- Milnor additivity for `SingRel _ ∅`. -/
lemma SingRel_additivity (n : ℕ) (ι : Type) [DecidableEq ι] (Y : ι → Type)
    [∀ i, TopologicalSpace (Y i)] :
    Function.Bijective
      (DirectSum.toAddMonoid fun i : ι =>
        ((SingRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom) := by
  let F : ι → Z2Complex := fun i => SingRel (Y i) ∅
  let Φ : Z2ChainMap (Z2DirectSumComplex F) (SingRel (Σ i, Y i) ∅) :=
    { f := fun k => DirectSum.toModule (ZMod 2) ι _ fun i =>
        (SingRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).f k
      comm := fun k x => by
        change (DirectSum.toModule (ZMod 2) ι _ _)
            (DirectSum.lmap (fun i => (F i).d k) (Z2DS.toDS x)) =
          (SingRel (Σ i, Y i) ∅).d k ((DirectSum.toModule (ZMod 2) ι _ _) (Z2DS.toDS x))
        induction (Z2DS.toDS x) using DirectSum.induction_on with
        | zero => simp
        | of i y =>
          rw [DirectSum.lmap_of]
          change (DirectSum.toModule (ZMod 2) ι _ _)
              (DirectSum.lof (ZMod 2) ι (fun j => (F j).C k) i ((F i).d k y)) =
            (SingRel (Σ j, Y j) ∅).d k
              ((DirectSum.toModule (ZMod 2) ι _ _)
                (DirectSum.lof (ZMod 2) ι (fun j => (F j).C (k + 1)) i y))
          rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
          exact (SingRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).comm k y
        | add a b ha hb => simp [ha, hb] }
  have hΦ_bij : ∀ k, Function.Bijective (Φ.f k) := by
    intro k
    -- Identify SingRel Z ∅ with SingChain Z k (since rangeSub ∅ = ⊥)
    have hq_inj : ∀ (Z : Type) [TopologicalSpace Z] (c1 c2 : SingChain Z k),
        Z2Quot.mk (SingIncl (∅ : Set Z)).rangeSub c1 =
          Z2Quot.mk (SingIncl (∅ : Set Z)).rangeSub c2 → c1 = c2 := by
      intro Z _ c1 c2 h
      rw [Z2Quot.mk_eq_iff, singRel_empty_sub, Submodule.mem_bot] at h
      exact (zmod2_eq_iff_add_eq_zero _ _).mpr h
    constructor
    · intro x1 x2 hx
      rw [zmod2_eq_iff_add_eq_zero] at hx ⊢
      rw [← map_add] at hx
      generalize x1 + x2 = x at hx ⊢
      -- Show each component x i = 0
      change Z2DS.toDS x = 0
      apply DFinsupp.ext; intro i
      rcases Z2Quot.mk_surjective (SingIncl (∅ : Set (Y i))).rangeSub k (Z2DS.toDS x i) with
        ⟨ci, hci⟩
      have hci0 : ci = 0 := by
        ext σ
        have hsum_val : ∀ (z : DirectSum ι (fun j => (F j).C k))
            (c : SingChain (Σ j, Y j) k),
            DirectSum.toModule (ZMod 2) ι _
              (fun j => (SingRelMap (sigmaMkMap Y j) (Set.mapsTo_empty _ ∅)).f k) z =
              Z2Quot.mk (SingIncl ∅).rangeSub c →
            c ((sigmaMkMap Y i).comp σ) =
              (Z2Quot.out (SingIncl ∅).rangeSub (z i)) σ := by
          intro z c hzc
          -- Evaluate via induction on z
          have hlift : ∀ z : DirectSum ι (fun j => (F j).C k),
              ∃ cz : SingChain (Σ j, Y j) k,
                DirectSum.toModule (ZMod 2) ι _
                  (fun j => (SingRelMap (sigmaMkMap Y j) (Set.mapsTo_empty _ ∅)).f k) z =
                  Z2Quot.mk (SingIncl ∅).rangeSub cz ∧
                cz ((sigmaMkMap Y i).comp σ) = (Z2Quot.out (SingIncl ∅).rangeSub (z i)) σ := by
            intro z0
            induction z0 using DirectSum.induction_on with
            | zero =>
              refine ⟨0, by rw [map_zero, Z2Quot.mk_zero], ?_⟩
              have h0 : Z2Quot.out (SingIncl (∅ : Set (Y i))).rangeSub
                  (0 : (SingRel (Y i) ∅).C k) = 0 := by
                apply hq_inj; exact Z2Quot.mk_out _ 0
              simp [h0]
            | of j y =>
              rcases Z2Quot.mk_surjective (SingIncl (∅ : Set (Y j))).rangeSub k y with ⟨cy, rfl⟩
              refine ⟨singPush (sigmaMkMap Y j) cy, ?_, ?_⟩
              · change DirectSum.toModule (ZMod 2) ι _ _ (DirectSum.lof (ZMod 2) ι _ j _) = _
                rw [DirectSum.toModule_lof]; rfl
              · by_cases hji : j = i
                · subst hji
                  have hout : Z2Quot.out (SingIncl (∅ : Set (Y j))).rangeSub
                      ((DirectSum.of (fun l => (F l).C k) j (Z2Quot.mk _ cy)) j) = cy := by
                    apply hq_inj; rw [Z2Quot.mk_out]; simp
                  rw [hout]
                  clear hout
                  induction cy using Finsupp.induction_linear with
                  | zero => simp
                  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
                  | single τ r =>
                    rw [finsupp_single_z2, map_smul, singPush_single, Finsupp.smul_apply,
                      Finsupp.smul_apply]
                    congr 1
                    by_cases he : τ = σ
                    · subst he; simp
                    · rw [Finsupp.single_eq_of_ne (fun h => he (by
                          apply ContinuousMap.ext; intro t
                          exact Sigma.mk.inj_iff.mp (congrArg (fun φ : C(Simplex k, _) => φ t)
                            h.symm) |>.2 |> eq_of_heq)),
                        Finsupp.single_eq_of_ne (Ne.symm he)]
                · have hof0 : (DirectSum.of (fun l => (F l).C k) j (Z2Quot.mk _ cy)) i = 0 :=
                    DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji)
                  have hout : Z2Quot.out (SingIncl (∅ : Set (Y i))).rangeSub
                      (0 : (SingRel (Y i) ∅).C k) = 0 := by
                    apply hq_inj; exact Z2Quot.mk_out _ 0
                  rw [hof0, hout, Finsupp.zero_apply]
                  clear hof0 hout
                  induction cy using Finsupp.induction_linear with
                  | zero => simp
                  | add a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, add_zero]
                  | single τ r =>
                    rw [finsupp_single_z2, map_smul, singPush_single, Finsupp.smul_apply]
                    have hne : (sigmaMkMap Y j).comp τ ≠ (sigmaMkMap Y i).comp σ := by
                      intro h
                      exact hji (congrArg (fun φ : C(Simplex k, _) => (φ (stdVertex 0)).1) h)
                    rw [Finsupp.single_eq_of_ne (Ne.symm hne), smul_zero]
            | add a b ha hb =>
              rcases ha with ⟨ca, hca1, hca2⟩
              rcases hb with ⟨cb, hcb1, hcb2⟩
              refine ⟨ca + cb, by rw [map_add, hca1, hcb1, Z2Quot.mk_add], ?_⟩
              rw [Finsupp.add_apply, hca2, hcb2]
              have hadd_out : Z2Quot.out (SingIncl (∅ : Set (Y i))).rangeSub ((a + b) i) =
                  Z2Quot.out (SingIncl (∅ : Set (Y i))).rangeSub (a i) +
                  Z2Quot.out (SingIncl (∅ : Set (Y i))).rangeSub (b i) := by
                apply hq_inj
                rw [Z2Quot.mk_add, Z2Quot.mk_out, Z2Quot.mk_out, Z2Quot.mk_out]; rfl
              rw [hadd_out, Finsupp.add_apply]
          rcases hlift z with ⟨cz, hcz1, hcz2⟩
          have hceq : c = cz := hq_inj _ _ _ (hzc.symm.trans hcz1)
          rw [hceq, hcz2]
        have hout_ci : Z2Quot.out (SingIncl (∅ : Set (Y i))).rangeSub (Z2DS.toDS x i) = ci := by
          apply hq_inj; rw [Z2Quot.mk_out, hci]
        have := hsum_val (Z2DS.toDS x) 0 hx
        rw [hout_ci, Finsupp.zero_apply] at this
        exact this.symm
      rw [← hci, hci0]; rfl
    · intro q
      rcases Z2Quot.mk_surjective (SingIncl ∅).rangeSub k q with ⟨c, rfl⟩
      induction c using Finsupp.induction_linear with
      | zero => exact ⟨0, by rw [map_zero, Z2Quot.mk_zero]⟩
      | add a b ha hb =>
        rcases ha with ⟨xa, hxa⟩; rcases hb with ⟨xb, hxb⟩
        exact ⟨xa + xb, by rw [map_add, hxa, hxb, Z2Quot.mk_add]⟩
      | single σ r =>
        let i0 := (σ (stdVertex 0)).1
        have hconst : ∀ t : Simplex k, (σ t).1 = i0 :=
          fun t => simplex_to_sigma_const σ t (stdVertex 0)
        let σ0 : C(Simplex k, Y i0) :=
          { toFun := fun t => (hconst t) ▸ (σ t).2
            continuous_toFun := by
              have hcomp : (fun t => Sigma.mk i0 ((hconst t) ▸ (σ t).2)) = σ := by
                funext t; exact sigma_mk_eq_of_fst_eq (σ t) (hconst t)
              have hcont : Continuous (fun t => Sigma.mk i0 ((hconst t) ▸ (σ t).2)) := by
                rw [hcomp]; exact σ.continuous
              rw [continuous_def]
              intro s hs
              have hs_sig : IsOpen (Sigma.mk i0 '' s) := by
                rw [isOpen_sigma_iff]; intro j
                by_cases hji : j = i0
                · rw [hji]
                  have : Sigma.mk i0 ⁻¹' (Sigma.mk i0 '' s) = s := by
                    ext y; simp
                  rw [this]; exact hs
                · have : Sigma.mk j ⁻¹' (Sigma.mk i0 '' s) = ∅ := by
                    ext y; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false,
                      iff_false]
                    rintro ⟨z, _, hz⟩; exact hji (congrArg Sigma.fst hz).symm
                  rw [this]; exact isOpen_empty
              have hpre : (fun t => (hconst t) ▸ (σ t).2) ⁻¹' s =
                  (fun t => Sigma.mk i0 ((hconst t) ▸ (σ t).2)) ⁻¹' (Sigma.mk i0 '' s) := by
                ext t; simp
              rw [hpre]
              exact hs_sig.preimage hcont }
        have hfac : (sigmaMkMap Y i0).comp σ0 = σ := by
          apply ContinuousMap.ext; intro t
          exact sigma_mk_eq_of_fst_eq (σ t) (hconst t)
        refine ⟨DirectSum.of (fun j => (F j).C k) i0
          (Z2Quot.mk _ (r • Finsupp.single σ0 1)), ?_⟩
        change DirectSum.toModule (ZMod 2) ι _ _ (DirectSum.lof (ZMod 2) ι _ i0 _) = _
        rw [DirectSum.toModule_lof]
        change Z2Quot.mk (SingIncl ∅).rangeSub
            (singPush (sigmaMkMap Y i0) (r • Finsupp.single σ0 1)) = _
        rw [map_smul, singPush_single, hfac, ← finsupp_single_z2]
  have h1 := Z2DirectSum_homology_bijective F n
  have h2 := Φ.mapH_bijective_of_bijective hΦ_bij n
  have hEq : (DirectSum.toAddMonoid fun i : ι =>
        ((SingRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom) =
      (Φ.mapH n).toAddMonoidHom.comp
        (DirectSum.toAddMonoid fun i : ι => ((Z2DirectSumIncl F i).mapH n).toAddMonoidHom) := by
    apply DirectSum.addHom_ext; intro i z
    rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]
    rcases Z2Homology.mk_surjective (F i) n z with ⟨x, hx, rfl⟩
    change Z2Homology.mk ((SingRelMap (sigmaMkMap Y i) _).f n x) _ =
      Z2Homology.mk (Φ.f n ((Z2DirectSumIncl F i).f n x)) _
    congr 1
    change _ = DirectSum.toModule (ZMod 2) ι _ _
      (DirectSum.lof (ZMod 2) ι (fun j => (F j).C n) i x)
    rw [DirectSum.toModule_lof]
  rw [hEq]
  exact h2.comp h1


/-! ### Part C3: Convergent-Sequence Tail-Germ Chain Complex `TComplex` over `ZMod 2` -/

abbrev ConvSimp (X : Type) [TopologicalSpace X] (n : ℕ) : Type := C(Simplex n × SeqSpace, X)

/-- Tail equivalence of convergent-sequence singular simplices. -/
def ConvEquiv {X : Type} [TopologicalSpace X] {n : ℕ} (σ τ : ConvSimp X n) : Prop :=
  (∀ t : Simplex n, σ (t, OnePoint.infty) = τ (t, OnePoint.infty)) ∧
    ∃ N : ℕ, ∀ (t : Simplex n) (k : ℕ), N ≤ k → σ (t, (k : SeqSpace)) = τ (t, (k : SeqSpace))

def convSetoid (X : Type) [TopologicalSpace X] (n : ℕ) : Setoid (ConvSimp X n) where
  r := ConvEquiv
  iseqv :=
    ⟨fun _ => ⟨fun _ => rfl, 0, fun _ _ _ => rfl⟩,
     fun ⟨h1, N, h2⟩ => ⟨fun t => (h1 t).symm, N, fun t k hk => (h2 t k hk).symm⟩,
     fun ⟨h1, N1, h2⟩ ⟨h3, N2, h4⟩ =>
       ⟨fun t => (h1 t).trans (h3 t), max N1 N2, fun t k hk =>
         (h2 t k (le_trans (le_max_left _ _) hk)).trans
           (h4 t k (le_trans (le_max_right _ _) hk))⟩⟩

/-- Eventually constant convergent-sequence simplices. -/
def EvConst {X : Type} [TopologicalSpace X] {n : ℕ} (σ : ConvSimp X n) : Prop :=
  ∃ N : ℕ, ∀ (t : Simplex n) (k : ℕ), N ≤ k → σ (t, (k : SeqSpace)) = σ (t, OnePoint.infty)

lemma EvConst_congr {X : Type} [TopologicalSpace X] {n : ℕ} {σ τ : ConvSimp X n}
    (h : ConvEquiv σ τ) : EvConst σ ↔ EvConst τ := by
  constructor
  · rintro ⟨N1, hN1⟩
    rcases h with ⟨hinf, N2, hN2⟩
    refine ⟨max N1 N2, fun t k hk => ?_⟩
    rw [← hN2 t k (le_trans (le_max_right _ _) hk), hN1 t k (le_trans (le_max_left _ _) hk), hinf]
  · rintro ⟨N1, hN1⟩
    rcases h with ⟨hinf, N2, hN2⟩
    refine ⟨max N1 N2, fun t k hk => ?_⟩
    rw [hN2 t k (le_trans (le_max_right _ _) hk), hN1 t k (le_trans (le_max_left _ _) hk), hinf]

def EvConstQ {X : Type} [TopologicalSpace X] {n : ℕ} : Quotient (convSetoid X n) → Prop :=
  Quotient.lift EvConst (fun _ _ h => propext (EvConst_congr h))

/-- Non-eventually-constant tail germs. -/
abbrev Germ (X : Type) [TopologicalSpace X] (n : ℕ) : Type :=
  { c : Quotient (convSetoid X n) // ¬ EvConstQ c }

abbrev TChain (X : Type) [TopologicalSpace X] (n : ℕ) : Type := Germ X n →₀ ZMod 2

/-- Send a convergent simplex `σ` to its germ in `TChain X n` (killing `EvConst`). -/
noncomputable def mkGerm {X : Type} [TopologicalSpace X] {n : ℕ} (σ : ConvSimp X n) :
    TChain X n :=
  @dite _ (EvConst σ) (Classical.propDecidable _) (fun _ => 0)
    (fun h => Finsupp.single ⟨Quotient.mk (convSetoid X n) σ, h⟩ 1)

lemma mkGerm_of_evConst {X : Type} [TopologicalSpace X] {n : ℕ} {σ : ConvSimp X n}
    (h : EvConst σ) : mkGerm σ = 0 := by
  dsimp only [mkGerm]; rw [dif_pos h]

lemma mkGerm_of_not_evConst {X : Type} [TopologicalSpace X] {n : ℕ} {σ : ConvSimp X n}
    (h : ¬ EvConst σ) :
    mkGerm σ = Finsupp.single ⟨Quotient.mk (convSetoid X n) σ, h⟩ 1 := by
  dsimp only [mkGerm]; rw [dif_neg h]

lemma mkGerm_congr {X : Type} [TopologicalSpace X] {n : ℕ} {σ τ : ConvSimp X n}
    (h : ConvEquiv σ τ) : mkGerm σ = mkGerm τ := by
  by_cases hσ : EvConst σ
  · rw [mkGerm_of_evConst hσ, mkGerm_of_evConst ((EvConst_congr h).mp hσ)]
  · have hτ : ¬ EvConst τ := fun ht => hσ ((EvConst_congr h).mpr ht)
    rw [mkGerm_of_not_evConst hσ, mkGerm_of_not_evConst hτ]
    congr 1; exact Subtype.ext (Quotient.sound h)

lemma tailMod_convEquiv {X : Type} [TopologicalSpace X] {n : ℕ}
    (σ : ConvSimp X n) (N : ℕ) : ConvEquiv (tailMod σ N) σ :=
  ⟨fun t => tailMod_infty σ N t, N, fun t _ hk => tailMod_coe_ge σ N t hk⟩

/-- Universal linear map from `TChain X n` for `ConvEquiv`-invariant maps killing `EvConst`. -/
noncomputable def tLift {X : Type} [TopologicalSpace X] {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod 2) M]
    (F : ConvSimp X n → M)
    (hcongr : ∀ σ τ, ConvEquiv σ τ → F σ = F τ)
    (hev : ∀ σ, EvConst σ → F σ = 0) :
    TChain X n →ₗ[ZMod 2] M :=
  let _ := hev
  Finsupp.lsum (ZMod 2) fun g =>
    LinearMap.id.smulRight (Quotient.liftOn g.1 F hcongr)

lemma tLift_mkGerm {X : Type} [TopologicalSpace X] {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module (ZMod 2) M]
    (F : ConvSimp X n → M)
    (hcongr : ∀ σ τ, ConvEquiv σ τ → F σ = F τ)
    (hev : ∀ σ, EvConst σ → F σ = 0) (σ : ConvSimp X n) :
    tLift F hcongr hev (mkGerm σ) = F σ := by
  by_cases h : EvConst σ
  · rw [mkGerm_of_evConst h, map_zero, (hev σ h).symm]
  · rw [mkGerm_of_not_evConst h]
    simp [tLift]; rfl

lemma TChain.induction_mkGerm {X : Type} [TopologicalSpace X] {n : ℕ}
    {P : TChain X n → Prop} (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hmk : ∀ σ : ConvSimp X n, P (mkGerm σ)) (c : TChain X n) : P c := by
  induction c using Finsupp.induction_linear with
  | zero => exact h0
  | add x y hx hy => exact hadd x y hx hy
  | single g r =>
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · simpa using h0
    · rcases g with ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | h σ =>
        have hσ : ¬ EvConst σ := hq
        rw [← mkGerm_of_not_evConst hσ]
        exact hmk σ

/-- Helper: `ConvEquiv` and `EvConst` under post- and pre-composition. -/
lemma convEquiv_comp_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) {σ τ : ConvSimp X n} (h : ConvEquiv σ τ) :
    ConvEquiv (f.comp σ) (f.comp τ) :=
  ⟨fun t => congrArg f (h.1 t), h.2.choose, fun t k hk => congrArg f (h.2.choose_spec t k hk)⟩

lemma evConst_comp_left {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) {σ : ConvSimp X n} (h : EvConst σ) : EvConst (f.comp σ) :=
  ⟨h.choose, fun t k hk => congrArg f (h.choose_spec t k hk)⟩

lemma convEquiv_comp_simplex {X : Type} [TopologicalSpace X] {m n : ℕ}
    (φ : C(Simplex m, Simplex n)) {σ τ : ConvSimp X n} (h : ConvEquiv σ τ) :
    ConvEquiv (σ.comp (φ.prodMap (ContinuousMap.id _)))
      (τ.comp (φ.prodMap (ContinuousMap.id _))) :=
  ⟨fun t => h.1 (φ t), h.2.choose, fun t k hk => h.2.choose_spec (φ t) k hk⟩

lemma evConst_comp_simplex {X : Type} [TopologicalSpace X] {m n : ℕ}
    (φ : C(Simplex m, Simplex n)) {σ : ConvSimp X n} (h : EvConst σ) :
    EvConst (σ.comp (φ.prodMap (ContinuousMap.id _))) :=
  ⟨h.choose, fun t k hk => h.choose_spec (φ t) k hk⟩

noncomputable def tPush {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) : TChain X n →ₗ[ZMod 2] TChain Y n :=
  tLift (fun σ => mkGerm (f.comp σ))
    (fun _ _ h => mkGerm_congr (convEquiv_comp_left f h))
    (fun _ h => mkGerm_of_evConst (evConst_comp_left f h))

lemma tPush_mkGerm {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (σ : ConvSimp X n) :
    tPush f (mkGerm σ) = mkGerm (f.comp σ) :=
  tLift_mkGerm _ _ _ σ

lemma tPush_id {X : Type} [TopologicalSpace X] {n : ℕ} :
    tPush (n := n) (ContinuousMap.id X) = LinearMap.id := by
  apply LinearMap.ext; intro c
  induction c using TChain.induction_mkGerm with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hmk σ => rw [tPush_mkGerm]; rfl

lemma tPush_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n : ℕ} (g : C(Y, Z)) (f : C(X, Y)) :
    tPush (n := n) (g.comp f) = (tPush g).comp (tPush f) := by
  apply LinearMap.ext; intro c
  induction c using TChain.induction_mkGerm with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hmk σ => rw [tPush_mkGerm, LinearMap.comp_apply, tPush_mkGerm, tPush_mkGerm]; rfl

noncomputable def tD {X : Type} [TopologicalSpace X] (n : ℕ) :
    TChain X (n + 1) →ₗ[ZMod 2] TChain X n :=
  tLift (fun σ => ∑ i : Fin (n + 2), mkGerm (σ.comp ((faceMap i).prodMap (ContinuousMap.id _))))
    (fun _ _ h => Finset.sum_congr rfl fun _ _ => mkGerm_congr (convEquiv_comp_simplex _ h))
    (fun _ h => Finset.sum_eq_zero fun _ _ => mkGerm_of_evConst (evConst_comp_simplex _ h))

lemma tD_mkGerm {X : Type} [TopologicalSpace X] (n : ℕ) (σ : ConvSimp X (n + 1)) :
    tD n (mkGerm σ) =
      ∑ i : Fin (n + 2), mkGerm (σ.comp ((faceMap i).prodMap (ContinuousMap.id _))) :=
  tLift_mkGerm _ _ _ σ

noncomputable abbrev TComplex (X : Type) [TopologicalSpace X] : Z2Complex where
  C n := TChain X n
  d n := tD n
  d_comp_d n c := by
    induction c using TChain.induction_mkGerm with
    | h0 => simp
    | hadd x y hx hy => simp [hx, hy]
    | hmk σ =>
      rw [tD_mkGerm, map_sum]
      simp_rw [tD_mkGerm]
      rw [Finset.sum_comm]
      have h0 := faceMap_comp_sum_zero (n := n)
        (F := fun φ => mkGerm (σ.comp (φ.prodMap (ContinuousMap.id _))))
      have hrew : ∀ (j : Fin (n + 2)) (i : Fin (n + 3)),
          (σ.comp ((faceMap i).prodMap (ContinuousMap.id _))).comp
            ((faceMap j).prodMap (ContinuousMap.id _)) =
          σ.comp (((faceMap i).comp (faceMap j)).prodMap (ContinuousMap.id _)) := by
        intro j i; apply ContinuousMap.ext; intro p; rfl
      simp_rw [hrew]
      exact h0

noncomputable abbrev TMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Z2ChainMap (TComplex X) (TComplex Y) where
  f _ := tPush f
  comm n c := by
    induction c using TChain.induction_mkGerm with
    | h0 => simp
    | hadd x y hx hy => simp [hx, hy]
    | hmk σ =>
      change tPush f (tD n (mkGerm σ)) = tD n (tPush f (mkGerm σ))
      rw [tD_mkGerm, tPush_mkGerm, tD_mkGerm, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tPush_mkGerm]; rfl

/-- Injectivity of `tPush f` for any injective continuous map `f : C(X, Y)`. -/
def germPushOfInj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (hf : Function.Injective f) (g : Germ X n) : Germ Y n :=
  ⟨Quotient.liftOn g.1 (fun σ => Quotient.mk (convSetoid Y n) (f.comp σ))
      (fun _ _ h => Quotient.sound (convEquiv_comp_left f h)),
    by
      rcases g with ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | h σ =>
        change ¬ EvConst (f.comp σ)
        rintro ⟨N, hN⟩
        exact hq ⟨N, fun t k hk => hf (hN t k hk)⟩⟩

lemma germPushOfInj_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (hf : Function.Injective f) :
    Function.Injective (germPushOfInj (n := n) f hf) := by
  rintro ⟨q1, hq1⟩ ⟨q2, hq2⟩ h
  induction q1 using Quotient.inductionOn with
  | h σ1 =>
    induction q2 using Quotient.inductionOn with
    | h σ2 =>
      apply Subtype.ext
      apply Quotient.sound
      have heq : ConvEquiv (f.comp σ1) (f.comp σ2) := Quotient.exact (congrArg Subtype.val h)
      exact ⟨fun t => hf (heq.1 t), heq.2.choose, fun t k hk => hf (heq.2.choose_spec t k hk)⟩

lemma tPush_eq_single_of_inj {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (hf : Function.Injective f) (c : TChain X n) (g : Germ X n) :
    tPush f c (germPushOfInj f hf g) = c g := by
  induction c using TChain.induction_mkGerm with
  | h0 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hmk σ =>
    by_cases hσ : EvConst σ
    · rw [mkGerm_of_evConst hσ, map_zero]; simp
    · have hfσ : ¬ EvConst (f.comp σ) := by
        rintro ⟨N, hN⟩; exact hσ ⟨N, fun t k hk => hf (hN t k hk)⟩
      rw [tPush_mkGerm, mkGerm_of_not_evConst hσ, mkGerm_of_not_evConst hfσ]
      have hg_eq : (⟨Quotient.mk (convSetoid Y n) (f.comp σ), hfσ⟩ : Germ Y n) =
          germPushOfInj f hf ⟨Quotient.mk (convSetoid X n) σ, hσ⟩ := rfl
      rw [hg_eq]
      by_cases h : (⟨Quotient.mk (convSetoid X n) σ, hσ⟩ : Germ X n) = g
      · rw [h]; simp
      · rw [Finsupp.single_eq_of_ne (fun he => h (germPushOfInj_injective f hf he.symm)),
          Finsupp.single_eq_of_ne (Ne.symm h)]

lemma tPush_injective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {f : C(X, Y)} (hf : Function.Injective f) :
    Function.Injective (tPush (n := n) f) := by
  intro x y hxy; ext g
  rw [← tPush_eq_single_of_inj f hf x g, ← tPush_eq_single_of_inj f hf y g, hxy]

noncomputable abbrev TIncl {X : Type} [TopologicalSpace X] (A : Set X) :
    Z2ChainMap (TComplex A) (TComplex X) :=
  TMap (inclSub A)

lemma TIncl_injective {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ) :
    Function.Injective ((TIncl A).f n) :=
  tPush_injective Subtype.val_injective

noncomputable abbrev TRel (X : Type) [TopologicalSpace X] (A : Set X) : Z2Complex :=
  Z2QuotComplex (TIncl A).rangeSub

lemma mem_tIncl_range_iff {X : Type} [TopologicalSpace X] (A : Set X) (n : ℕ)
    (c : TChain X n) :
    c ∈ (TIncl A).rangeSub.sub n ↔
      ∀ g ∈ c.support, ∃ σ : ConvSimp A n,
        Quotient.mk (convSetoid X n) ((inclSub A).comp σ) = g.1 := by
  constructor
  · rintro ⟨a, rfl⟩ g hg
    have hne : tPush (inclSub A) a g ≠ 0 := Finsupp.mem_support_iff.mp hg
    have hsum : tPush (inclSub A) a =
        ∑ h ∈ a.support,
          a h • Finsupp.single (germPushOfInj (inclSub A) Subtype.val_injective h) 1 := by
      conv_lhs => rw [← Finsupp.sum_single a, Finsupp.sum]
      rw [map_sum]; refine Finset.sum_congr rfl fun h _ => ?_
      rw [finsupp_single_z2, map_smul]; congr 1
      rcases h with ⟨q, hq⟩
      induction q using Quotient.inductionOn with
      | h σ =>
        have hσ : ¬ EvConst σ := hq
        have hfσ : ¬ EvConst ((inclSub A).comp σ) := by
          rintro ⟨N, hN⟩; exact hσ ⟨N, fun t k hk => Subtype.val_injective (hN t k hk)⟩
        rw [← mkGerm_of_not_evConst hσ, tPush_mkGerm, mkGerm_of_not_evConst hfσ]; rfl
    rw [hsum, Finsupp.finsetSum_apply] at hne
    obtain ⟨⟨q, hq⟩, _, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hEq : germPushOfInj (inclSub A) Subtype.val_injective ⟨q, hq⟩ = g := by
      by_contra hneq
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hneq), smul_zero] at hqne
      exact hqne rfl
    induction q using Quotient.inductionOn with
    | h σ => exact ⟨σ, congrArg Subtype.val hEq⟩
  · intro h
    classical
    refine ⟨∑ g ∈ c.support.attach,
      c g.1 • mkGerm (Classical.choose (h g.1 g.2)), ?_⟩
    change tPush (inclSub A) _ = c
    rw [map_sum]
    conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    rw [← Finset.sum_attach c.support]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul, tPush_mkGerm, finsupp_single_z2]
    congr 1
    have hspec := Classical.choose_spec (h g.1 g.2)
    have hnev : ¬ EvConst ((inclSub A).comp (Classical.choose (h g.1 g.2))) := by
      have : EvConstQ (Quotient.mk (convSetoid X n)
          ((inclSub A).comp (Classical.choose (h g.1 g.2)))) = EvConstQ g.1.1 := by rw [hspec]
      exact fun hev => g.1.2 (this ▸ hev)
    rw [mkGerm_of_not_evConst hnev]
    congr 1; exact Subtype.ext hspec

lemma tRel_empty_sub {X : Type} [TopologicalSpace X] (n : ℕ) :
    (TIncl (X := X) ∅).rangeSub.sub n = ⊥ := by
  ext c; rw [Submodule.mem_bot, mem_tIncl_range_iff]
  constructor
  · intro h; ext g; by_contra hne
    rcases h g (Finsupp.mem_support_iff.mpr hne) with ⟨σ, _⟩
    exact (σ (stdVertex 0, OnePoint.infty)).2
  · rintro rfl g hg; simp at hg

noncomputable def TRelMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    Z2ChainMap (TRel X A) (TRel Y B) :=
  (TMap f).mapQuot (by
    rintro n _ ⟨a, rfl⟩
    refine ⟨(TMap (restrictPair f hf)).f n a, ?_⟩
    change tPush (inclSub B) (tPush (restrictPair f hf) a) =
      tPush f (tPush (inclSub A) a)
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← tPush_comp, ← tPush_comp]
    rfl)

lemma TRelMap_id {X : Type} [TopologicalSpace X] (A : Set X) :
    TRelMap (ContinuousMap.id X) (Set.mapsTo_id A) = Z2ChainMap.id (TRel X A) := by
  refine Z2ChainMap.ext fun n q => ?_
  rcases Z2Quot.mk_surjective (TIncl A).rangeSub n q with ⟨c, rfl⟩
  change Z2Quot.mk _ (tPush (ContinuousMap.id X) c) = Z2Quot.mk _ c
  rw [tPush_id]; rfl

lemma TRelMap_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z}
    (g : C(Y, Z)) (hg : Set.MapsTo g B C) (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    TRelMap (g.comp f) (hg.comp hf) = (TRelMap g hg).comp (TRelMap f hf) := by
  refine Z2ChainMap.ext fun n q => ?_
  rcases Z2Quot.mk_surjective (TIncl A).rangeSub n q with ⟨c, rfl⟩
  change Z2Quot.mk (TIncl C).rangeSub (tPush (g.comp f) c) =
    Z2Quot.mk (TIncl C).rangeSub (tPush g (tPush f c))
  rw [tPush_comp]; rfl

/-- Homotopy lift of a convergent simplex `σ : Δ^k × S → X` along `F : X × I → Y` and
`φ : Δ^m → Δ^k × I`. -/
def convHomotopyComp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k m : ℕ}
    (F : C(X × Set.Icc (0 : ℝ) 1, Y)) (σ : ConvSimp X k)
    (φ : C(Simplex m, Simplex k × Set.Icc (0 : ℝ) 1)) : ConvSimp Y m where
  toFun p := F (σ ((φ p.1).1, p.2), (φ p.1).2)
  continuous_toFun :=
    F.continuous.comp
      ((σ.continuous.comp ((continuous_fst.comp (φ.continuous.comp continuous_fst)).prodMk
          continuous_snd)).prodMk
        (continuous_snd.comp (φ.continuous.comp continuous_fst)))

/-- Homotopy invariance of `TRel` via `prismMap`. -/
lemma TRel_homotopy_inv (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (F : C(X × Set.Icc (0 : ℝ) 1, Y))
    (hF : ∀ x ∈ A, ∀ t : Set.Icc (0 : ℝ) 1, F (x, t) ∈ B) :
    (TRelMap (homotopyZero F) (fun x hx => hF x hx ⟨0, unitInterval.zero_mem⟩)).mapH n =
      (TRelMap (homotopyOne F) (fun x hx => hF x hx ⟨1, unitInterval.one_mem⟩)).mapH n := by
  let P_abs : ∀ k, TChain X k →ₗ[ZMod 2] TChain Y (k + 1) := fun k =>
    tLift (fun σ => ∑ j : Fin (k + 1), mkGerm (convHomotopyComp F σ (prismMap k j)))
      (fun σ τ h => Finset.sum_congr rfl fun j _ => mkGerm_congr
        ⟨fun t => congrArg (fun x => F (x, (prismMap k j t).2)) (h.1 (prismMap k j t).1),
         h.2.choose, fun t m hm =>
           congrArg (fun x => F (x, (prismMap k j t).2)) (h.2.choose_spec (prismMap k j t).1 m hm)⟩)
      (fun σ h => Finset.sum_eq_zero fun j _ => mkGerm_of_evConst
        ⟨h.choose, fun t m hm =>
          congrArg (fun x => F (x, (prismMap k j t).2)) (h.choose_spec (prismMap k j t).1 m hm)⟩)
  have hP_mk : ∀ k (σ : ConvSimp X k),
      P_abs k (mkGerm σ) = ∑ j : Fin (k + 1), mkGerm (convHomotopyComp F σ (prismMap k j)) :=
    fun k σ => tLift_mkGerm _ _ _ σ
  have hP_sub : ∀ k {c : TChain X k}, c ∈ (TIncl A).rangeSub.sub k →
      P_abs k c ∈ (TIncl B).rangeSub.sub (k + 1) := by
    intro k c hc
    rcases hc with ⟨a, rfl⟩
    induction a using TChain.induction_mkGerm with
    | h0 => simp
    | hadd x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    | hmk σ =>
      change P_abs k (tPush (inclSub A) (mkGerm σ)) ∈ _
      rw [tPush_mkGerm, hP_mk]
      refine Submodule.sum_mem _ fun j _ => ?_
      let τB : ConvSimp B (k + 1) :=
        ⟨fun p => ⟨convHomotopyComp F ((inclSub A).comp σ) (prismMap k j) p,
            hF (σ ((prismMap k j p.1).1, p.2)).1 (σ ((prismMap k j p.1).1, p.2)).2
              (prismMap k j p.1).2⟩,
          (convHomotopyComp F ((inclSub A).comp σ) (prismMap k j)).continuous.subtype_mk _⟩
      refine ⟨mkGerm τB, ?_⟩
      change tPush (inclSub B) (mkGerm τB) = _
      rw [tPush_mkGerm]; rfl
  let P_rel : ∀ k, (TRel X A).C k →ₗ[ZMod 2] (TRel Y B).C (k + 1) := fun k =>
    Submodule.mapQ ((TIncl A).rangeSub.sub k) ((TIncl B).rangeSub.sub (k + 1))
      (P_abs k) (fun _ h => hP_sub k h)
  refine Z2ChainMap.mapH_eq_of_homotopy _ _ P_rel ?_ ?_ n
  · intro q
    rcases Z2Quot.mk_surjective (TIncl A).rangeSub 0 q with ⟨c, rfl⟩
    change Z2Quot.mk (TIncl B).rangeSub (tPush (homotopyZero F) c) +
        Z2Quot.mk (TIncl B).rangeSub (tPush (homotopyOne F) c) =
      Z2Quot.mk (TIncl B).rangeSub (tD 0 (P_abs 0 c))
    rw [← Z2Quot.mk_add]; apply congrArg (Z2Quot.mk _)
    induction c using TChain.induction_mkGerm with
    | h0 => simp
    | hadd x y hx hy =>
      simp only [map_add]
      calc (tPush (homotopyZero F) x + tPush (homotopyZero F) y) +
            (tPush (homotopyOne F) x + tPush (homotopyOne F) y)
          = (tPush (homotopyZero F) x + tPush (homotopyOne F) x) +
            (tPush (homotopyZero F) y + tPush (homotopyOne F) y) := by abel
        _ = tD 0 (P_abs 0 x) + tD 0 (P_abs 0 y) := by rw [hx, hy]
    | hmk σ =>
      rw [tPush_mkGerm, tPush_mkGerm, hP_mk, Fin.sum_univ_one, tD_mkGerm]
      have h0 := prism_boundary_zero (F := fun φ => mkGerm (convHomotopyComp F σ φ))
      have hz0 : (homotopyZero F).comp σ = convHomotopyComp F σ (simplexTimeZero 0) := by
        apply ContinuousMap.ext; intro p; rfl
      have hz1 : (homotopyOne F).comp σ = convHomotopyComp F σ (simplexTimeOne 0) := by
        apply ContinuousMap.ext; intro p; rfl
      have hfc : ∀ i : Fin 2,
          (convHomotopyComp F σ (prismMap 0 0)).comp ((faceMap i).prodMap (ContinuousMap.id _)) =
          convHomotopyComp F σ ((prismMap 0 0).comp (faceMap i)) := by
        intro i; apply ContinuousMap.ext; intro p; rfl
      rw [hz0, hz1, add_comm (mkGerm _)]
      simp_rw [hfc]
      exact h0.symm
  · intro m q
    rcases Z2Quot.mk_surjective (TIncl A).rangeSub (m + 1) q with ⟨c, rfl⟩
    change Z2Quot.mk (TIncl B).rangeSub (tPush (homotopyZero F) c) +
        Z2Quot.mk (TIncl B).rangeSub (tPush (homotopyOne F) c) =
      Z2Quot.mk (TIncl B).rangeSub (tD (m + 1) (P_abs (m + 1) c)) +
        Z2Quot.mk (TIncl B).rangeSub (P_abs m (tD m c))
    rw [← Z2Quot.mk_add, ← Z2Quot.mk_add]; apply congrArg (Z2Quot.mk _)
    induction c using TChain.induction_mkGerm with
    | h0 => simp
    | hadd x y hx hy =>
      simp only [map_add]
      calc (tPush (homotopyZero F) x + tPush (homotopyZero F) y) +
            (tPush (homotopyOne F) x + tPush (homotopyOne F) y)
          = (tPush (homotopyZero F) x + tPush (homotopyOne F) x) +
            (tPush (homotopyZero F) y + tPush (homotopyOne F) y) := by abel
        _ = _ := by rw [hx, hy]; abel
    | hmk σ =>
      rw [tPush_mkGerm, tPush_mkGerm, hP_mk, map_sum, tD_mkGerm, map_sum]
      simp_rw [tD_mkGerm, hP_mk]
      have h1 := prism_boundary_succ m (F := fun φ => mkGerm (convHomotopyComp F σ φ))
      have hz0 : (homotopyZero F).comp σ = convHomotopyComp F σ (simplexTimeZero (m + 1)) := by
        apply ContinuousMap.ext; intro p; rfl
      have hz1 : (homotopyOne F).comp σ = convHomotopyComp F σ (simplexTimeOne (m + 1)) := by
        apply ContinuousMap.ext; intro p; rfl
      have hfc1 : ∀ (j : Fin (m + 2)) (i : Fin (m + 3)),
          (convHomotopyComp F σ (prismMap (m + 1) j)).comp
            ((faceMap i).prodMap (ContinuousMap.id _)) =
          convHomotopyComp F σ ((prismMap (m + 1) j).comp (faceMap i)) := by
        intro j i; apply ContinuousMap.ext; intro p; rfl
      have hfc2 : ∀ (i : Fin (m + 2)) (j : Fin (m + 1)),
          convHomotopyComp F (σ.comp ((faceMap i).prodMap (ContinuousMap.id _))) (prismMap m j) =
          convHomotopyComp F σ
            (((faceMap i).prodMap (ContinuousMap.id _)).comp (prismMap m j)) := by
        intro i j; apply ContinuousMap.ext; intro p; rfl
      rw [hz0, hz1, add_comm (mkGerm _)]
      simp_rw [hfc1, hfc2]
      exact h1.symm

/-- Evaluation of an affine chain along a convergent simplex `σ : Δ^m × S → X`. -/
noncomputable def evalAffT {X : Type} [TopologicalSpace X] {k m : ℕ}
    (σ : ConvSimp X m) : AffChain k m →ₗ[ZMod 2] TChain X k :=
  Finsupp.lsum (ZMod 2) fun v =>
    LinearMap.id.smulRight (mkGerm (σ.comp ((affMap v).prodMap (ContinuousMap.id _))))

lemma evalAffT_single {X : Type} [TopologicalSpace X] {k m : ℕ}
    (σ : ConvSimp X m) (v : Fin (k + 1) → Simplex m) :
    evalAffT σ (Finsupp.single v 1) =
      mkGerm (σ.comp ((affMap v).prodMap (ContinuousMap.id _))) := by
  simp [evalAffT]

lemma evalAffT_congr {X : Type} [TopologicalSpace X] {k m : ℕ}
    {σ τ : ConvSimp X m} (h : ConvEquiv σ τ) (c : AffChain k m) :
    evalAffT σ c = evalAffT τ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, evalAffT_single, evalAffT_single,
      mkGerm_congr (convEquiv_comp_simplex _ h)]

lemma evalAffT_of_evConst {X : Type} [TopologicalSpace X] {k m : ℕ}
    {σ : ConvSimp X m} (h : EvConst σ) (c : AffChain k m) : evalAffT σ c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, evalAffT_single,
      mkGerm_of_evConst (evConst_comp_simplex _ h), smul_zero]

lemma evalAffT_dAff {X : Type} [TopologicalSpace X] {k m : ℕ}
    (σ : ConvSimp X m) (c : AffChain (k + 1) m) :
    evalAffT σ (dAff c) = tD k (evalAffT σ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul, map_smul, dAff_single, evalAffT_single,
      tD_mkGerm, map_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAffT_single, ← affMap_comp_faceMap]; rfl

lemma evalAffT_postAff {X : Type} [TopologicalSpace X] {k m m' : ℕ}
    (σ : ConvSimp X m') (u : Fin (m + 1) → Simplex m') (c : AffChain k m) :
    evalAffT σ (postAff u c) = evalAffT (σ.comp ((affMap u).prodMap (ContinuousMap.id _))) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul, postAff_single, evalAffT_single,
      evalAffT_single]
    congr 2; apply ContinuousMap.ext; intro p
    change σ (affMap (fun i => affMap u (v i)) p.1, p.2) = σ (affMap u (affMap v p.1), p.2)
    rw [← affMap_comp]; rfl

lemma tPush_evalAffT {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k m : ℕ}
    (f : C(X, Y)) (σ : ConvSimp X m) (c : AffChain k m) :
    tPush f (evalAffT σ c) = evalAffT (f.comp σ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul, evalAffT_single, tPush_mkGerm,
      evalAffT_single, ContinuousMap.comp_assoc]

noncomputable def tSdOp (X : Type) [TopologicalSpace X] (n : ℕ) :
    TChain X n →ₗ[ZMod 2] TChain X n :=
  tLift (fun σ => evalAffT σ (sdAff n n (Finsupp.single stdVertex 1)))
    (fun _ _ h => evalAffT_congr h _)
    (fun _ h => evalAffT_of_evConst h _)

lemma tSdOp_mkGerm {X : Type} [TopologicalSpace X] (n : ℕ) (σ : ConvSimp X n) :
    tSdOp X n (mkGerm σ) = evalAffT σ (sdAff n n (Finsupp.single stdVertex 1)) :=
  tLift_mkGerm _ _ _ σ

lemma tSdOp_evalAffT {X : Type} [TopologicalSpace X] {n m : ℕ}
    (σ : ConvSimp X m) (c : AffChain n m) :
    tSdOp X n (evalAffT σ c) = evalAffT σ (sdAff m n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v r =>
    rw [finsupp_single_z2, map_smul, map_smul, map_smul, map_smul, evalAffT_single, tSdOp_mkGerm,
      ← evalAffT_postAff σ v, postAff_sdAff v n, postAff_single]
    have hv : (fun i : Fin (n + 1) => affMap v (stdVertex i)) = v := by
      funext i; exact affMap_apply_stdVertex v i
    rw [hv]

lemma tSdOp_iter_mkGerm {X : Type} [TopologicalSpace X] (n r : ℕ) (σ : ConvSimp X n) :
    (tSdOp X n)^[r] (mkGerm σ) =
      evalAffT σ ((sdAff n n)^[r] (Finsupp.single stdVertex 1)) := by
  induction r with
  | zero =>
    simp only [Function.iterate_zero, id_eq, evalAffT_single, affMap_stdVertex]
    rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, tSdOp_evalAffT]

noncomputable abbrev TSd (X : Type) [TopologicalSpace X] :
    Z2ChainMap (TComplex X) (TComplex X) where
  f n := tSdOp X n
  comm n c := by
    induction c using TChain.induction_mkGerm with
    | h0 => simp
    | hadd x y hx hy => simp [hx, hy]
    | hmk σ =>
      change tSdOp X n (tD n (mkGerm σ)) = tD n (tSdOp X (n + 1) (mkGerm σ))
      rw [tSdOp_mkGerm, ← evalAffT_dAff, dAff_sdAff,
        dAff_single (n := n) (m := n + 1) stdVertex, map_sum (sdAff (n + 1) n),
        map_sum (evalAffT σ), tD_mkGerm, map_sum (tSdOp X n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tSdOp_mkGerm]
      change evalAffT (σ.comp ((affMap (fun j => stdVertex (i.succAbove j))).prodMap
        (ContinuousMap.id _))) _ = _
      rw [← evalAffT_postAff σ (fun j => stdVertex (i.succAbove j)),
        postAff_sdAff _ n, postAff_single]
      have hf : (fun j : Fin (n + 1) =>
          affMap (fun k => stdVertex (i.succAbove k)) (stdVertex j)) =
          fun j => stdVertex (i.succAbove j) := by
        funext j; exact affMap_apply_stdVertex _ j
      rw [hf]

noncomputable def tKOp (X : Type) [TopologicalSpace X] (n : ℕ) :
    TChain X n →ₗ[ZMod 2] TChain X (n + 1) :=
  tLift (fun σ => evalAffT σ (kAff n n (Finsupp.single stdVertex 1)))
    (fun _ _ h => evalAffT_congr h _)
    (fun _ h => evalAffT_of_evConst h _)

lemma tKOp_mkGerm {X : Type} [TopologicalSpace X] (n : ℕ) (σ : ConvSimp X n) :
    tKOp X n (mkGerm σ) = evalAffT σ (kAff n n (Finsupp.single stdVertex 1)) :=
  tLift_mkGerm _ _ _ σ

lemma tSdOp_preserves_range {X : Type} [TopologicalSpace X] (W : Set X) (n : ℕ)
    {c : TChain X n} (hc : c ∈ (TIncl W).rangeSub.sub n) :
    tSdOp X n c ∈ (TIncl W).rangeSub.sub n := by
  rcases hc with ⟨a, rfl⟩
  refine ⟨tSdOp W n a, ?_⟩
  change tPush (inclSub W) (tSdOp W n a) = tSdOp X n (tPush (inclSub W) a)
  induction a using TChain.induction_mkGerm with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hmk σ => rw [tSdOp_mkGerm, tPush_mkGerm, tSdOp_mkGerm, tPush_evalAffT]

lemma tKOp_preserves_range {X : Type} [TopologicalSpace X] (W : Set X) (n : ℕ)
    {c : TChain X n} (hc : c ∈ (TIncl W).rangeSub.sub n) :
    tKOp X n c ∈ (TIncl W).rangeSub.sub (n + 1) := by
  rcases hc with ⟨a, rfl⟩
  refine ⟨tKOp W n a, ?_⟩
  change tPush (inclSub W) (tKOp W n a) = tKOp X n (tPush (inclSub W) a)
  induction a using TChain.induction_mkGerm with
  | h0 => simp
  | hadd x y hx hy => simp [hx, hy]
  | hmk σ => rw [tKOp_mkGerm, tPush_mkGerm, tKOp_mkGerm, tPush_evalAffT]

/-- Excision for `TRel` on ANY topological space (using `compact_tube_infty` + `tailMod`!). -/
lemma TRel_excision (n : ℕ) (X : Type) [TopologicalSpace X] (U A : Set X)
    (hUA : closure U ⊆ interior A) :
    Function.Bijective
      ((TRelMap (inclSub Uᶜ) (B := A) (A := Subtype.val ⁻¹' A) (fun _ hx => hx)).mapH n) := by
  let Asub : Z2Subcomplex (TComplex X) := (TIncl A).rangeSub
  let Bsub : Z2Subcomplex (TComplex X) :=
    { sub := fun k => (TIncl A).rangeSub.sub k ⊔ (TIncl Uᶜ).rangeSub.sub k
      d_mem := fun k x hx => by
        rw [Submodule.mem_sup] at hx ⊢
        rcases hx with ⟨a, ha, u, hu, rfl⟩
        exact ⟨tD k a, (TIncl A).rangeSub.d_mem k ha,
          tD k u, (TIncl Uᶜ).rangeSub.d_mem k hu, (map_add _ _ _).symm⟩ }
  let BComplex : Z2Complex :=
    { C := fun k => Bsub.sub k
      d := fun k =>
        { toFun := fun x => ⟨tD k x.1, Bsub.d_mem k x.2⟩
          map_add' := fun x y => Subtype.ext ((tD k).map_add x.1 y.1)
          map_smul' := fun r x => Subtype.ext ((tD k).map_smul r x.1) }
      d_comp_d := fun k x => Subtype.ext ((TComplex X).d_comp_d k x.1) }
  let AinB : Z2Subcomplex BComplex :=
    { sub := fun k => (Asub.sub k).comap (Bsub.sub k).subtype
      d_mem := fun k _ hx => Asub.d_mem k hx }
  let inclBX : Z2ChainMap BComplex (TComplex X) :=
    { f := fun k => (Bsub.sub k).subtype
      comm := fun _ _ => rfl }
  let inclQuot : Z2ChainMap (Z2QuotComplex AinB) (Z2QuotComplex Asub) :=
    inclBX.mapQuot (fun _ _ hx => hx)
  let toB : Z2ChainMap (TComplex ↥(Uᶜ)) BComplex :=
    { f := fun k =>
        { toFun := fun x => ⟨(TIncl Uᶜ).f k x, Submodule.mem_sup_right ⟨x, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (map_add _ _ _)
          map_smul' := fun r x => Subtype.ext (map_smul _ _ _) }
      comm := fun k x => Subtype.ext ((TIncl Uᶜ).comm k x) }
  let toQuot : Z2ChainMap (TRel ↥(Uᶜ) (Subtype.val ⁻¹' A)) (Z2QuotComplex AinB) :=
    toB.mapQuot (by
      rintro k _ ⟨a, rfl⟩
      refine ⟨(TMap (restrictPair (inclSub Uᶜ) (fun _ hx => hx))).f k a, ?_⟩
      change tPush (inclSub A) (tPush (restrictPair (inclSub Uᶜ) (fun _ hx => hx)) a) =
        tPush (inclSub Uᶜ) (tPush (inclSub (Subtype.val ⁻¹' A)) a)
      have h1 : (tPush (n := k) (inclSub A)).comp
          (tPush (restrictPair (inclSub Uᶜ) (fun _ hx => hx))) =
          (tPush (inclSub Uᶜ)).comp (tPush (inclSub (Subtype.val ⁻¹' A))) := by
        rw [← tPush_comp, ← tPush_comp]; rfl
      exact congrArg (fun φ : TChain _ k →ₗ[ZMod 2] TChain X k => φ a) h1)
  have htoQuot_bij : ∀ k, Function.Bijective (toQuot.f k) := by
    intro k
    constructor
    · intro q1 q2 hq
      rw [zmod2_eq_iff_add_eq_zero] at hq ⊢
      rw [← map_add] at hq
      generalize q1 + q2 = q at hq ⊢
      rcases Z2Quot.mk_surjective _ k q with ⟨x, rfl⟩
      dsimp only [toQuot] at hq
      rw [Z2ChainMap.mapQuot_mk, Z2Quot.mk_eq_zero_iff] at hq
      rw [Z2Quot.mk_eq_zero_iff, mem_tIncl_range_iff]
      have hxA := (mem_tIncl_range_iff A k _).mp hq
      intro g hg
      have hne : ((TIncl Uᶜ).f k x) (germPushOfInj (inclSub Uᶜ) Subtype.val_injective g) ≠ 0 := by
        have heq := tPush_eq_single_of_inj (inclSub Uᶜ) Subtype.val_injective x g
        change tPush (inclSub Uᶜ) x (germPushOfInj (inclSub Uᶜ) Subtype.val_injective g) ≠ 0
        rw [heq]
        exact Finsupp.mem_support_iff.mp hg
      rcases hxA _ (Finsupp.mem_support_iff.mpr hne) with ⟨σA, hσA⟩
      rcases g with ⟨qg, hqg⟩
      induction qg using Quotient.inductionOn with
      | h σU =>
        have heq : ConvEquiv ((inclSub A).comp σA) ((inclSub Uᶜ).comp σU) :=
          Quotient.exact hσA
        rcases heq with ⟨hinf, N, hN⟩
        have hmem_inf : ∀ t : Simplex k, σU (t, OnePoint.infty) ∈ (Subtype.val ⁻¹' A : Set ↥(Uᶜ)) :=
          fun t => by
            change ((inclSub Uᶜ).comp σU) (t, OnePoint.infty) ∈ A
            rw [← hinf t]; exact (σA _).2
        have hmem_ge : ∀ (t : Simplex k) (m : ℕ), N ≤ m →
            σU (t, (m : SeqSpace)) ∈ (Subtype.val ⁻¹' A : Set ↥(Uᶜ)) := fun t m hm => by
          change ((inclSub Uᶜ).comp σU) (t, (m : SeqSpace)) ∈ A
          rw [← hN t m hm]; exact (σA _).2
        let σUA : ConvSimp ↥(Subtype.val ⁻¹' A : Set ↥(Uᶜ)) k :=
          ⟨fun p => ⟨tailMod σU N p, tailMod_mem σU N hmem_inf hmem_ge p⟩,
            (tailMod σU N).continuous.subtype_mk _⟩
        refine ⟨σUA, Quotient.sound ?_⟩
        exact tailMod_convEquiv σU N
    · intro q
      rcases Z2Quot.mk_surjective AinB k q with ⟨⟨x, hx⟩, rfl⟩
      rw [Submodule.mem_sup] at hx
      rcases hx with ⟨a, ha, u, ⟨y, rfl⟩, rfl⟩
      refine ⟨Z2Quot.mk _ y, ?_⟩
      dsimp only [toQuot]
      rw [Z2ChainMap.mapQuot_mk, Z2Quot.mk_eq_iff AinB k]
      change ((TIncl Uᶜ).f k y + (a + (TIncl Uᶜ).f k y)) ∈ Asub.sub k
      have : (TIncl Uᶜ).f k y + (a + (TIncl Uᶜ).f k y) = a := by
        rw [add_comm a, ← add_assoc, zmod2_add_self, zero_add]
      rw [this]; exact ha
  have hsdA : ∀ k {x}, x ∈ Asub.sub k → (TSd X).f k x ∈ Asub.sub k :=
    fun k _ hx => tSdOp_preserves_range A k hx
  have hsdB : ∀ k {x}, x ∈ Bsub.sub k → (TSd X).f k x ∈ Bsub.sub k := by
    intro k x hx; rw [Submodule.mem_sup] at hx ⊢
    rcases hx with ⟨a, ha, u, hu, rfl⟩
    exact ⟨_, tSdOp_preserves_range A k ha, _, tSdOp_preserves_range Uᶜ k hu,
      (map_add _ _ _).symm⟩
  have hKA : ∀ k {x}, x ∈ Asub.sub k → tKOp X k x ∈ Asub.sub (k + 1) :=
    fun k _ hx => tKOp_preserves_range A k hx
  have hKB : ∀ k {x}, x ∈ Bsub.sub k → tKOp X k x ∈ Bsub.sub (k + 1) := by
    intro k x hx; rw [Submodule.mem_sup] at hx ⊢
    rcases hx with ⟨a, ha, u, hu, rfl⟩
    exact ⟨_, tKOp_preserves_range A k ha, _, tKOp_preserves_range Uᶜ k hu,
      (map_add _ _ _).symm⟩
  have hK0 : ∀ x : (TComplex X).C 0,
      (TSd X).f 0 x + x = (TComplex X).d 0 (tKOp X 0 x) := by
    intro x
    induction x using TChain.induction_mkGerm with
    | h0 => simp
    | hadd a b ha hb =>
      simp only [map_add]
      calc ((TSd X).f 0 a + (TSd X).f 0 b) + (a + b)
          = ((TSd X).f 0 a + a) + ((TSd X).f 0 b + b) := by abel
        _ = (TComplex X).d 0 (tKOp X 0 a) + (TComplex X).d 0 (tKOp X 0 b) := by rw [ha, hb]
    | hmk σ =>
      change tSdOp X 0 (mkGerm σ) + mkGerm σ = tD 0 (tKOp X 0 (mkGerm σ))
      rw [tSdOp_mkGerm, tKOp_mkGerm, ← evalAffT_dAff, ← dAff_kAff_zero 0, map_add, evalAffT_single,
        affMap_stdVertex]
      rfl
  have hKsucc : ∀ k (x : (TComplex X).C (k + 1)),
      (TSd X).f (k + 1) x + x =
        (TComplex X).d (k + 1) (tKOp X (k + 1) x) + tKOp X k ((TComplex X).d k x) := by
    intro k x
    induction x using TChain.induction_mkGerm with
    | h0 => simp
    | hadd a b ha hb =>
      simp only [map_add]
      calc ((TSd X).f (k + 1) a + (TSd X).f (k + 1) b) + (a + b)
          = ((TSd X).f (k + 1) a + a) + ((TSd X).f (k + 1) b + b) := by abel
        _ = _ := by rw [ha, hb]; abel
    | hmk σ =>
      change tSdOp X (k + 1) (mkGerm σ) + mkGerm σ =
        tD (k + 1) (tKOp X (k + 1) (mkGerm σ)) + tKOp X k (tD k (mkGerm σ))
      rw [tSdOp_mkGerm, tKOp_mkGerm, ← evalAffT_dAff, tD_mkGerm, map_sum]
      have hKsum : ∑ i : Fin (k + 2),
            tKOp X k (mkGerm (σ.comp ((faceMap i).prodMap (ContinuousMap.id _)))) =
          evalAffT σ (kAff (k + 1) k (dAff (Finsupp.single stdVertex 1))) := by
        rw [dAff_single, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tKOp_mkGerm]
        change evalAffT (σ.comp ((affMap (fun j => stdVertex (i.succAbove j))).prodMap
          (ContinuousMap.id _))) _ = _
        rw [← evalAffT_postAff σ (fun j => stdVertex (i.succAbove j)),
          postAff_kAff _ k, postAff_single]
        have hf : (fun j : Fin (k + 1) =>
            affMap (fun s => stdVertex (i.succAbove s)) (stdVertex j)) =
            fun j => stdVertex (i.succAbove j) := by
          funext j; exact affMap_apply_stdVertex _ j
        rw [hf]
      rw [hKsum, ← map_add, ← dAff_kAff_succ (k + 1) k, map_add, evalAffT_single, affMap_stdVertex]
      rfl
  have hsmall : ∀ k (x : (TComplex X).C k), ∃ m : ℕ, ((TSd X).f k)^[m] x ∈ Bsub.sub k := by
    intro k x
    have hsingle : ∀ σ : ConvSimp X k,
        ∃ m : ℕ, ((TSd X).f k)^[m] (mkGerm σ) ∈ Bsub.sub k := by
      intro σ
      let σinf : C(Simplex k, X) :=
        σ.comp ⟨fun t => (t, OnePoint.infty), continuous_id.prodMk continuous_const⟩
      have hcov : σinf ⁻¹' interior A ∪ σinf ⁻¹' (closure U)ᶜ = Set.univ := by
        ext t; simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, Set.mem_univ,
          iff_true]
        by_cases h : σinf t ∈ closure U
        · exact Or.inl (hUA h)
        · exact Or.inr h
      obtain ⟨δ, hδ, hball⟩ := simplex_lebesgue_two k
        (isOpen_interior.preimage σinf.continuous)
        (isClosed_closure.isOpen_compl.preimage σinf.continuous) hcov
      obtain ⟨m, hm⟩ := exists_sdAff_small k hδ
      refine ⟨m, ?_⟩
      change (tSdOp X k)^[m] (mkGerm σ) ∈ Bsub.sub k
      rw [tSdOp_iter_mkGerm]
      set c := (sdAff k k)^[m] (Finsupp.single stdVertex 1)
      have hsum : evalAffT σ c =
          ∑ u ∈ c.support, c u • mkGerm (σ.comp ((affMap u).prodMap (ContinuousMap.id _))) := by
        conv_lhs => rw [← Finsupp.sum_single c, Finsupp.sum]
        rw [map_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [finsupp_single_z2, map_smul, evalAffT_single]
      rw [hsum]
      refine Submodule.sum_mem _ fun u hu => Submodule.smul_mem _ _ ?_
      let τ : ConvSimp X k := σ.comp ((affMap u).prodMap (ContinuousMap.id _))
      have hball_u : ∀ t : Simplex k, affMap u t ∈ Metric.ball (affMap u (stdVertex 0)) δ :=
        fun t => hm u hu t (stdVertex 0)
      rcases hball (affMap u (stdVertex 0)) with h1 | h2
      · refine Submodule.mem_sup_left ?_
        have hinf : ∀ t : Simplex k, τ (t, OnePoint.infty) ∈ interior A :=
          fun t => h1 (hball_u t)
        obtain ⟨N, hN⟩ := compact_tube_infty (isOpen_interior.preimage τ.continuous) hinf
        let τA : ConvSimp A k :=
          ⟨fun p => ⟨tailMod τ N p, tailMod_mem τ N (fun t => interior_subset (hinf t))
              (fun t j hj => interior_subset (hN t j hj)) p⟩,
            (tailMod τ N).continuous.subtype_mk _⟩
        refine ⟨mkGerm τA, ?_⟩
        change tPush (inclSub A) (mkGerm τA) = mkGerm τ
        rw [tPush_mkGerm]
        exact mkGerm_congr (tailMod_convEquiv τ N)
      · refine Submodule.mem_sup_right ?_
        have hinf : ∀ t : Simplex k, τ (t, OnePoint.infty) ∈ (closure U)ᶜ :=
          fun t => h2 (hball_u t)
        obtain ⟨N, hN⟩ :=
          compact_tube_infty (isClosed_closure.isOpen_compl.preimage τ.continuous) hinf
        let τU : ConvSimp ↥(Uᶜ) k :=
          ⟨fun p => ⟨tailMod τ N p, tailMod_mem (W := Uᶜ) τ N
              (fun t hU => hinf t (subset_closure hU))
              (fun t j hj hU => hN t j hj (subset_closure hU)) p⟩,
            (tailMod τ N).continuous.subtype_mk _⟩
        refine ⟨mkGerm τU, ?_⟩
        change tPush (inclSub Uᶜ) (mkGerm τU) = mkGerm τ
        rw [tPush_mkGerm]
        exact mkGerm_congr (tailMod_convEquiv τ N)
    have hstep : ∀ (a b : ℕ) (y : TChain X k),
        ((TSd X).f k)^[a] y ∈ Bsub.sub k → a ≤ b → ((TSd X).f k)^[b] y ∈ Bsub.sub k := by
      intro a b y hy hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      clear hab
      induction d with
      | zero => simpa using hy
      | succ d ih => rw [← Nat.add_assoc, Function.iterate_succ_apply']; exact hsdB k ih
    induction x using TChain.induction_mkGerm with
    | h0 => exact ⟨0, by simp⟩
    | hadd a b ha hb =>
      rcases ha with ⟨m1, hm1⟩; rcases hb with ⟨m2, hm2⟩
      refine ⟨max m1 m2, ?_⟩
      have hlin : ∀ m (y z : TChain X k),
          ((TSd X).f k)^[m] (y + z) = ((TSd X).f k)^[m] y + ((TSd X).f k)^[m] z := by
        intro m y z; induction m with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
            Function.iterate_succ_apply', ih, map_add]
      rw [hlin]
      exact Submodule.add_mem _ (hstep m1 _ a hm1 (le_max_left _ _))
        (hstep m2 _ b hm2 (le_max_right _ _))
    | hmk σ => exact hsingle σ
  have hExc := Z2Excision_bijective Asub Bsub (TSd X) hsdA hsdB (tKOp X) hKA hKB hK0 hKsucc
    hsmall n
  have hIso := toQuot.mapH_bijective_of_bijective htoQuot_bij n
  have hcomp : TRelMap (inclSub Uᶜ) (B := A) (A := Subtype.val ⁻¹' A) (fun _ hx => hx) =
      inclQuot.comp toQuot := by
    refine Z2ChainMap.ext fun k q => ?_
    rcases Z2Quot.mk_surjective _ k q with ⟨x, rfl⟩
    rfl
  rw [hcomp, Z2ChainMap.mapH_comp]
  exact hExc.comp hIso

/-- Milnor additivity for `TRel _ ∅`. -/
lemma TRel_additivity (n : ℕ) (ι : Type) [DecidableEq ι] (Y : ι → Type)
    [∀ i, TopologicalSpace (Y i)] :
    Function.Bijective
      (DirectSum.toAddMonoid fun i : ι =>
        ((TRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom) := by
  let F : ι → Z2Complex := fun i => TRel (Y i) ∅
  let Φ : Z2ChainMap (Z2DirectSumComplex F) (TRel (Σ i, Y i) ∅) :=
    { f := fun k => DirectSum.toModule (ZMod 2) ι _ fun i =>
        (TRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).f k
      comm := fun k x => by
        change (DirectSum.toModule (ZMod 2) ι _ _)
            (DirectSum.lmap (fun i => (F i).d k) (Z2DS.toDS x)) =
          (TRel (Σ i, Y i) ∅).d k ((DirectSum.toModule (ZMod 2) ι _ _) (Z2DS.toDS x))
        induction (Z2DS.toDS x) using DirectSum.induction_on with
        | zero => simp
        | of i y =>
          rw [DirectSum.lmap_of]
          change (DirectSum.toModule (ZMod 2) ι _ _)
              (DirectSum.lof (ZMod 2) ι (fun j => (F j).C k) i ((F i).d k y)) =
            (TRel (Σ j, Y j) ∅).d k
              ((DirectSum.toModule (ZMod 2) ι _ _)
                (DirectSum.lof (ZMod 2) ι (fun j => (F j).C (k + 1)) i y))
          rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
          exact (TRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).comm k y
        | add a b ha hb => simp [ha, hb] }
  have hΦ_bij : ∀ k, Function.Bijective (Φ.f k) := by
    intro k
    have hq_inj : ∀ (Z : Type) [TopologicalSpace Z] (c1 c2 : TChain Z k),
        Z2Quot.mk (TIncl (∅ : Set Z)).rangeSub c1 =
          Z2Quot.mk (TIncl (∅ : Set Z)).rangeSub c2 → c1 = c2 := by
      intro Z _ c1 c2 h
      rw [Z2Quot.mk_eq_iff, tRel_empty_sub, Submodule.mem_bot] at h
      exact (zmod2_eq_iff_add_eq_zero _ _).mpr h
    constructor
    · intro x1 x2 hx
      rw [zmod2_eq_iff_add_eq_zero] at hx ⊢
      rw [← map_add] at hx
      generalize x1 + x2 = x at hx ⊢
      change Z2DS.toDS x = 0
      apply DFinsupp.ext; intro i
      rcases Z2Quot.mk_surjective (TIncl (∅ : Set (Y i))).rangeSub k (Z2DS.toDS x i) with ⟨ci, hci⟩
      have hci0 : ci = 0 := by
        ext g
        have hlift : ∀ z : DirectSum ι (fun j => (F j).C k),
            ∃ cz : TChain (Σ j, Y j) k,
              DirectSum.toModule (ZMod 2) ι _
                (fun j => (TRelMap (sigmaMkMap Y j) (Set.mapsTo_empty _ ∅)).f k) z =
                Z2Quot.mk (TIncl ∅).rangeSub cz ∧
              cz (germPushOfInj (sigmaMkMap Y i)
                (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2) g) =
                (Z2Quot.out (TIncl ∅).rangeSub (z i)) g := by
          intro z0
          induction z0 using DirectSum.induction_on with
          | zero =>
            refine ⟨0, by rw [map_zero, Z2Quot.mk_zero], ?_⟩
            have h0 : Z2Quot.out (TIncl (∅ : Set (Y i))).rangeSub (0 : (TRel (Y i) ∅).C k) = 0 := by
              apply hq_inj; exact Z2Quot.mk_out _ 0
            simp [h0]
          | of j y =>
            rcases Z2Quot.mk_surjective (TIncl (∅ : Set (Y j))).rangeSub k y with ⟨cy, rfl⟩
            refine ⟨tPush (sigmaMkMap Y j) cy, ?_, ?_⟩
            · change DirectSum.toModule (ZMod 2) ι _ _ (DirectSum.lof (ZMod 2) ι _ j _) = _
              rw [DirectSum.toModule_lof]; rfl
            · by_cases hji : j = i
              · subst hji
                have hout : Z2Quot.out (TIncl (∅ : Set (Y j))).rangeSub
                    ((DirectSum.of (fun l => (F l).C k) j (Z2Quot.mk _ cy)) j) = cy := by
                  apply hq_inj; rw [Z2Quot.mk_out]; simp
                rw [hout]
                exact tPush_eq_single_of_inj (sigmaMkMap Y j)
                  (fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2) cy g
              · have hof0 : (DirectSum.of (fun l => (F l).C k) j (Z2Quot.mk _ cy)) i = 0 :=
                  DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji)
                have hout : Z2Quot.out (TIncl (∅ : Set (Y i))).rangeSub
                    (0 : (TRel (Y i) ∅).C k) = 0 := by
                  apply hq_inj; exact Z2Quot.mk_out _ 0
                rw [hof0, hout, Finsupp.zero_apply]
                clear hof0 hout
                induction cy using TChain.induction_mkGerm with
                | h0 => simp
                | hadd a b ha hb => rw [map_add, Finsupp.add_apply, ha, hb, add_zero]
                | hmk τ =>
                  rw [tPush_mkGerm]
                  by_cases hτ : EvConst ((sigmaMkMap Y j).comp τ)
                  · rw [mkGerm_of_evConst hτ]; rfl
                  · rw [mkGerm_of_not_evConst hτ]
                    apply Finsupp.single_eq_of_ne
                    intro heq
                    rcases g with ⟨qg, hqg⟩
                    induction qg using Quotient.inductionOn with
                    | h σ =>
                      have hce : ConvEquiv ((sigmaMkMap Y i).comp σ) ((sigmaMkMap Y j).comp τ) :=
                        Quotient.exact (congrArg Subtype.val heq)
                      exact hji (congrArg Sigma.fst (hce.1 (stdVertex 0))).symm
          | add a b ha hb =>
            rcases ha with ⟨ca, hca1, hca2⟩; rcases hb with ⟨cb, hcb1, hcb2⟩
            refine ⟨ca + cb, by rw [map_add, hca1, hcb1, Z2Quot.mk_add], ?_⟩
            rw [Finsupp.add_apply, hca2, hcb2]
            have hadd_out : Z2Quot.out (TIncl (∅ : Set (Y i))).rangeSub ((a + b) i) =
                Z2Quot.out (TIncl (∅ : Set (Y i))).rangeSub (a i) +
                Z2Quot.out (TIncl (∅ : Set (Y i))).rangeSub (b i) := by
              apply hq_inj; rw [Z2Quot.mk_add, Z2Quot.mk_out, Z2Quot.mk_out, Z2Quot.mk_out]; rfl
            rw [hadd_out, Finsupp.add_apply]
        rcases hlift (Z2DS.toDS x) with ⟨cz, hcz1, hcz2⟩
        have hcz0 : cz = 0 := hq_inj _ _ _ (hcz1.symm.trans hx)
        have hout_ci : Z2Quot.out (TIncl (∅ : Set (Y i))).rangeSub (Z2DS.toDS x i) = ci := by
          apply hq_inj; rw [Z2Quot.mk_out, hci]
        rw [hcz0, hout_ci, Finsupp.zero_apply] at hcz2
        exact hcz2.symm
      rw [← hci, hci0]; rfl
    · intro q
      rcases Z2Quot.mk_surjective (TIncl ∅).rangeSub k q with ⟨c, rfl⟩
      induction c using TChain.induction_mkGerm with
      | h0 => exact ⟨0, by rw [map_zero, Z2Quot.mk_zero]⟩
      | hadd a b ha hb =>
        rcases ha with ⟨xa, hxa⟩; rcases hb with ⟨xb, hxb⟩
        exact ⟨xa + xb, by rw [map_add, hxa, hxb, Z2Quot.mk_add]⟩
      | hmk σ =>
        let σinf : C(Simplex k, Σ i, Y i) :=
          σ.comp ⟨fun t => (t, OnePoint.infty), continuous_id.prodMk continuous_const⟩
        let i0 := (σinf (stdVertex 0)).1
        have hconst : ∀ t : Simplex k, (σ (t, OnePoint.infty)).1 = i0 :=
          fun t => simplex_to_sigma_const σinf t (stdVertex 0)
        have hW_open : IsOpen (Set.range (Sigma.mk i0 : Y i0 → Σ i, Y i)) := by
          rw [isOpen_sigma_iff]; intro j
          by_cases hji : j = i0
          · rw [hji]
            have : (Sigma.mk i0 : Y i0 → Σ i, Y i) ⁻¹'
                Set.range (Sigma.mk i0 : Y i0 → Σ i, Y i) = Set.univ := by ext y; simp
            rw [this]; exact isOpen_univ
          · have : (Sigma.mk j : Y j → Σ i, Y i) ⁻¹'
                Set.range (Sigma.mk i0 : Y i0 → Σ i, Y i) = ∅ := by
              ext y; simp only [Set.mem_preimage, Set.mem_range, Set.mem_empty_iff_false, iff_false]
              rintro ⟨z, hz⟩; exact hji (congrArg Sigma.fst hz).symm
            rw [this]; exact isOpen_empty
        have hinf_mem : ∀ t : Simplex k, σ (t, OnePoint.infty) ∈ Set.range (Sigma.mk i0) :=
          fun t => ⟨(hconst t) ▸ (σ (t, OnePoint.infty)).2,
            sigma_mk_eq_of_fst_eq (σ (t, OnePoint.infty)) (hconst t)⟩
        obtain ⟨N, hN⟩ := compact_tube_infty (hW_open.preimage σ.continuous) hinf_mem
        have htm_fst : ∀ p : Simplex k × SeqSpace, (tailMod σ N p).1 = i0 := fun p => by
          rcases tailMod_mem σ N hinf_mem hN p with ⟨y, hy⟩
          exact (congrArg Sigma.fst hy).symm
        let σ0 : ConvSimp (Y i0) k :=
          { toFun := fun p => (htm_fst p) ▸ (tailMod σ N p).2
            continuous_toFun := by
              have hcomp : (fun p => Sigma.mk i0 ((htm_fst p) ▸ (tailMod σ N p).2)) =
                  tailMod σ N := by
                funext p; exact sigma_mk_eq_of_fst_eq (tailMod σ N p) (htm_fst p)
              have hcont : Continuous (fun p => Sigma.mk i0 ((htm_fst p) ▸ (tailMod σ N p).2)) := by
                rw [hcomp]; exact (tailMod σ N).continuous
              rw [continuous_def]; intro s hs
              have hs_sig : IsOpen (Sigma.mk i0 '' s) := by
                rw [isOpen_sigma_iff]; intro j
                by_cases hji : j = i0
                · rw [hji]; have : Sigma.mk i0 ⁻¹' (Sigma.mk i0 '' s) = s := by ext y; simp
                  rw [this]; exact hs
                · have : Sigma.mk j ⁻¹' (Sigma.mk i0 '' s) = ∅ := by
                    ext y; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false,
                      iff_false]
                    rintro ⟨z, _, hz⟩; exact hji (congrArg Sigma.fst hz).symm
                  rw [this]; exact isOpen_empty
              have hpre : (fun p => (htm_fst p) ▸ (tailMod σ N p).2) ⁻¹' s =
                  (fun p => Sigma.mk i0 ((htm_fst p) ▸ (tailMod σ N p).2)) ⁻¹'
                    (Sigma.mk i0 '' s) := by
                ext p; simp
              rw [hpre]; exact hs_sig.preimage hcont }
        have hfac : (sigmaMkMap Y i0).comp σ0 = tailMod σ N := by
          apply ContinuousMap.ext; intro p
          exact sigma_mk_eq_of_fst_eq (tailMod σ N p) (htm_fst p)
        refine ⟨DirectSum.of (fun j => (F j).C k) i0 (Z2Quot.mk _ (mkGerm σ0)), ?_⟩
        change DirectSum.toModule (ZMod 2) ι _ _ (DirectSum.lof (ZMod 2) ι _ i0 _) = _
        rw [DirectSum.toModule_lof]
        change Z2Quot.mk (TIncl ∅).rangeSub (tPush (sigmaMkMap Y i0) (mkGerm σ0)) =
          Z2Quot.mk (TIncl ∅).rangeSub (mkGerm σ)
        rw [tPush_mkGerm, hfac, mkGerm_congr (tailMod_convEquiv σ N)]
  have h1 := Z2DirectSum_homology_bijective F n
  have h2 := Φ.mapH_bijective_of_bijective hΦ_bij n
  have hEq : (DirectSum.toAddMonoid fun i : ι =>
        ((TRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom) =
      (Φ.mapH n).toAddMonoidHom.comp
        (DirectSum.toAddMonoid fun i : ι => ((Z2DirectSumIncl F i).mapH n).toAddMonoidHom) := by
    apply DirectSum.addHom_ext; intro i z
    rw [DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]
    rcases Z2Homology.mk_surjective (F i) n z with ⟨x, hx, rfl⟩
    change Z2Homology.mk ((TRelMap (sigmaMkMap Y i) _).f n x) _ =
      Z2Homology.mk (Φ.f n ((Z2DirectSumIncl F i).f n x)) _
    congr 1
    change _ = DirectSum.toModule (ZMod 2) ι _ _
      (DirectSum.lof (ZMod 2) ι (fun j => (F j).C n) i x)
    rw [DirectSum.toModule_lof]
  rw [hEq]
  exact h2.comp h1


/-! ### Part C4: Abstract Eilenberg-Zilber Descent, Products `ezSS`/`ezST`/`ezTS`, and `CounterH` -/

lemma z2_eqRec_zero {K : Z2Complex} {m m' : ℕ} (h : m = m') :
    (h ▸ (0 : K.C m) : K.C m') = 0 := by
  subst h; rfl

lemma z2_eqRec_add {K : Z2Complex} {m m' : ℕ} (h : m = m') (a b : K.C m) :
    (h ▸ (a + b) : K.C m') = (h ▸ a) + (h ▸ b) := by
  subst h; rfl

lemma z2_eqRec_d {K : Z2Complex} {m m' : ℕ} (h : m = m') (x : K.C (m + 1)) :
    K.d m' (congrArg (· + 1) h ▸ x) = h ▸ K.d m x := by
  subst h; rfl

lemma z2_eqRec_mem_sub {K : Z2Complex} (S : Z2Subcomplex K) {m m' : ℕ} (h : m = m')
    {x : K.C m} (hx : x ∈ S.sub m) : (h ▸ x : K.C m') ∈ S.sub m' := by
  subst h; exact hx

lemma z2_eqRec_symm_eqRec {K : Z2Complex} {m m' : ℕ} (h : m = m') (x : K.C m) :
    (h.symm ▸ (h ▸ x : K.C m') : K.C m) = x := by
  subst h; rfl

lemma z2Quot_proj_bijective_of_bot {K : Z2Complex} (S : Z2Subcomplex K)
    (hbot : ∀ k, S.sub k = ⊥) (k : ℕ) :
    Function.Bijective ((Z2QuotProj S).f k) := by
  constructor
  · intro x y hxy
    rw [Z2QuotProj_apply, Z2QuotProj_apply, Z2Quot.mk_eq_iff, hbot k, Submodule.mem_bot] at hxy
    exact (zmod2_eq_iff_add_eq_zero x y).mpr hxy
  · exact Z2Quot.mk_surjective S k

/-- Abstract LES exactness transferred from `A → X → X/A` to `(A/⊥) → (X/⊥) → (X/A)`. -/
lemma Z2LES_relEmpty_exact_at_X {A X : Z2Complex} (ι : Z2ChainMap A X)
    (hinj : ∀ n, Function.Injective (ι.f n))
    (RA : Z2Subcomplex A) (hRA : ∀ k, RA.sub k = ⊥)
    (RX : Z2Subcomplex X) (hRX : ∀ k, RX.sub k = ⊥)
    (hι : ∀ k {a : A.C k}, a ∈ RA.sub k → ι.f k a ∈ RX.sub k)
    (hX : ∀ k {x : X.C k}, x ∈ RX.sub k → x ∈ ι.rangeSub.sub k)
    (n : ℕ) (x : Z2Homology (Z2QuotComplex RX) n) :
    ((Z2ChainMap.id X).mapQuot hX).mapH n x = 0 ↔
      ∃ a : Z2Homology (Z2QuotComplex RA) n, (ι.mapQuot hι).mapH n a = x := by
  have hπX := (Z2QuotProj RX).mapH_bijective_of_bijective (z2Quot_proj_bijective_of_bot RX hRX) n
  have hπA := (Z2QuotProj RA).mapH_bijective_of_bijective (z2Quot_proj_bijective_of_bot RA hRA) n
  obtain ⟨x0, rfl⟩ := hπX.2 x
  have hj : ((Z2ChainMap.id X).mapQuot hX).comp (Z2QuotProj RX) = Z2QuotProj ι.rangeSub :=
    Z2ChainMap.ext fun k c => rfl
  have hi : (ι.mapQuot hι).comp (Z2QuotProj RA) = (Z2QuotProj RX).comp ι :=
    Z2ChainMap.ext fun k c => rfl
  have h1 : ((Z2ChainMap.id X).mapQuot hX).mapH n ((Z2QuotProj RX).mapH n x0) =
      (Z2QuotProj ι.rangeSub).mapH n x0 := by
    have := congrArg (fun m : Z2Homology X n →ₗ[ZMod 2] _ => m x0)
      ((Z2ChainMap.mapH_comp _ _ n).symm.trans (congrArg (fun φ => φ.mapH n) hj))
    exact this
  rw [h1, Z2LES_exact_at_X ι hinj n x0]
  constructor
  · rintro ⟨a0, rfl⟩
    refine ⟨(Z2QuotProj RA).mapH n a0, ?_⟩
    have := congrArg (fun m : Z2Homology A n →ₗ[ZMod 2] _ => m a0)
      ((Z2ChainMap.mapH_comp _ _ n).symm.trans
        ((congrArg (fun φ => φ.mapH n) hi).trans (Z2ChainMap.mapH_comp _ _ n)))
    exact this
  · rintro ⟨a, ha⟩
    obtain ⟨a0, rfl⟩ := hπA.2 a
    refine ⟨a0, hπX.1 ?_⟩
    have := congrArg (fun m : Z2Homology A n →ₗ[ZMod 2] _ => m a0)
      ((Z2ChainMap.mapH_comp _ _ n).symm.trans
        ((congrArg (fun φ => φ.mapH n) hi).trans (Z2ChainMap.mapH_comp _ _ n)))
    exact this.symm.trans ha

lemma Z2LES_relEmpty_exact_at_XA {A X : Z2Complex} (ι : Z2ChainMap A X)
    (hinj : ∀ n, Function.Injective (ι.f n))
    (RA : Z2Subcomplex A) (hRA : ∀ k, RA.sub k = ⊥)
    (RX : Z2Subcomplex X) (hRX : ∀ k, RX.sub k = ⊥)
    (hX : ∀ k {x : X.C k}, x ∈ RX.sub k → x ∈ ι.rangeSub.sub k)
    (n : ℕ) (z : Z2Homology (Z2QuotComplex ι.rangeSub) (n + 1)) :
    (Z2QuotProj RA).mapH n (Z2Connecting ι hinj n z) = 0 ↔
      ∃ y : Z2Homology (Z2QuotComplex RX) (n + 1),
        ((Z2ChainMap.id X).mapQuot hX).mapH (n + 1) y = z := by
  have hπX := (Z2QuotProj RX).mapH_bijective_of_bijective
    (z2Quot_proj_bijective_of_bot RX hRX) (n + 1)
  have hπA := (Z2QuotProj RA).mapH_bijective_of_bijective (z2Quot_proj_bijective_of_bot RA hRA) n
  have h0 : (Z2QuotProj RA).mapH n (Z2Connecting ι hinj n z) = 0 ↔ Z2Connecting ι hinj n z = 0 := by
    constructor
    · intro h; exact hπA.1 (h.trans (map_zero _).symm)
    · intro h; rw [h, map_zero]
  rw [h0, Z2LES_exact_at_XA ι hinj n z]
  have hj : ((Z2ChainMap.id X).mapQuot hX).comp (Z2QuotProj RX) = Z2QuotProj ι.rangeSub :=
    Z2ChainMap.ext fun k c => rfl
  constructor
  · rintro ⟨y0, rfl⟩
    refine ⟨(Z2QuotProj RX).mapH (n + 1) y0, ?_⟩
    exact congrArg (fun m : Z2Homology X (n + 1) →ₗ[ZMod 2] _ => m y0)
      ((Z2ChainMap.mapH_comp _ _ (n + 1)).symm.trans (congrArg (fun φ => φ.mapH (n + 1)) hj))
  · rintro ⟨y, hy⟩
    obtain ⟨y0, rfl⟩ := hπX.2 y
    refine ⟨y0, ?_⟩
    have hcomp := congrArg (fun m : Z2Homology X (n + 1) →ₗ[ZMod 2] _ => m y0)
      ((Z2ChainMap.mapH_comp _ _ (n + 1)).symm.trans (congrArg (fun φ => φ.mapH (n + 1)) hj))
    exact hcomp.symm.trans hy

lemma Z2LES_relEmpty_surj_zero {A X : Z2Complex} (ι : Z2ChainMap A X)
    (RX : Z2Subcomplex X) (hX : ∀ k {x : X.C k}, x ∈ RX.sub k → x ∈ ι.rangeSub.sub k)
    (z : Z2Homology (Z2QuotComplex ι.rangeSub) 0) :
    ∃ y : Z2Homology (Z2QuotComplex RX) 0, ((Z2ChainMap.id X).mapQuot hX).mapH 0 y = z := by
  obtain ⟨y0, rfl⟩ := Z2LES_surj_zero ι z
  have hj : ((Z2ChainMap.id X).mapQuot hX).comp (Z2QuotProj RX) = Z2QuotProj ι.rangeSub :=
    Z2ChainMap.ext fun k c => rfl
  refine ⟨(Z2QuotProj RX).mapH 0 y0, ?_⟩
  exact congrArg (fun m : Z2Homology X 0 →ₗ[ZMod 2] _ => m y0)
    ((Z2ChainMap.mapH_comp _ _ 0).symm.trans (congrArg (fun φ => φ.mapH 0) hj))

lemma Z2LES_relEmpty_exact_at_A {A X : Z2Complex} (ι : Z2ChainMap A X)
    (hinj : ∀ n, Function.Injective (ι.f n))
    (RA : Z2Subcomplex A) (hRA : ∀ k, RA.sub k = ⊥)
    (RX : Z2Subcomplex X) (hRX : ∀ k, RX.sub k = ⊥)
    (hι : ∀ k {a : A.C k}, a ∈ RA.sub k → ι.f k a ∈ RX.sub k)
    (n : ℕ) (a : Z2Homology (Z2QuotComplex RA) n) :
    (ι.mapQuot hι).mapH n a = 0 ↔
      ∃ z : Z2Homology (Z2QuotComplex ι.rangeSub) (n + 1),
        (Z2QuotProj RA).mapH n (Z2Connecting ι hinj n z) = a := by
  have hπX := (Z2QuotProj RX).mapH_bijective_of_bijective (z2Quot_proj_bijective_of_bot RX hRX) n
  have hπA := (Z2QuotProj RA).mapH_bijective_of_bijective (z2Quot_proj_bijective_of_bot RA hRA) n
  obtain ⟨a0, rfl⟩ := hπA.2 a
  have hi : (ι.mapQuot hι).comp (Z2QuotProj RA) = (Z2QuotProj RX).comp ι :=
    Z2ChainMap.ext fun k c => rfl
  have h1 : (ι.mapQuot hι).mapH n ((Z2QuotProj RA).mapH n a0) =
      (Z2QuotProj RX).mapH n (ι.mapH n a0) :=
    congrArg (fun m : Z2Homology A n →ₗ[ZMod 2] _ => m a0)
      ((Z2ChainMap.mapH_comp _ _ n).symm.trans
        ((congrArg (fun φ => φ.mapH n) hi).trans (Z2ChainMap.mapH_comp _ _ n)))
  rw [h1]
  have h0 : (Z2QuotProj RX).mapH n (ι.mapH n a0) = 0 ↔ ι.mapH n a0 = 0 :=
    ⟨fun h => hπX.1 (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩
  rw [h0, Z2LES_exact_at_A ι hinj n a0]
  constructor
  · rintro ⟨z, hz⟩; exact ⟨z, congrArg ((Z2QuotProj RA).mapH n) hz⟩
  · rintro ⟨z, hz⟩; exact ⟨z, hπA.1 hz⟩

/-- Abstract bilinear chain product over `ZMod 2` satisfying the exact Leibniz rule. -/
structure Z2BilinearProd (K L M : Z2Complex) where
  μ : ∀ p q, K.C p →ₗ[ZMod 2] L.C q →ₗ[ZMod 2] M.C (p + q)
  d_zero_succ : ∀ q (x : K.C 0) (y : L.C (q + 1)),
    M.d (0 + q) (μ 0 (q + 1) x y) = μ 0 q x (L.d q y)
  d_succ_zero : ∀ p (x : K.C (p + 1)) (y : L.C 0),
    M.d (p + 0) (μ (p + 1) 0 x y) = μ p 0 (K.d p x) y
  d_succ_succ : ∀ p q (x : K.C (p + 1)) (y : L.C (q + 1)),
    M.d (p + 1 + q) (μ (p + 1) (q + 1) x y) =
      ((by omega : p + (q + 1) = p + 1 + q) ▸ μ p (q + 1) (K.d p x) y) +
      μ (p + 1) q x (L.d q y)

lemma Z2BilinearProd.d_of_left_cycle {K L M : Z2Complex} (P : Z2BilinearProd K L M)
    (p q : ℕ) {x : K.C p} (hx : x ∈ K.cycles p) (y : L.C (q + 1)) :
    M.d (p + q) (P.μ p (q + 1) x y) = P.μ p q x (L.d q y) := by
  cases p with
  | zero => exact P.d_zero_succ q x y
  | succ p' =>
    have hx0 : K.d p' x = 0 := hx
    rw [P.d_succ_succ p' q x y, hx0, map_zero, LinearMap.zero_apply, z2_eqRec_zero, zero_add]

lemma Z2BilinearProd.mem_cycles {K L M : Z2Complex} (P : Z2BilinearProd K L M)
    (p q : ℕ) {x : K.C p} {y : L.C q} (hx : x ∈ K.cycles p) (hy : y ∈ L.cycles q) :
    P.μ p q x y ∈ M.cycles (p + q) := by
  cases q with
  | zero =>
    cases p with
    | zero => exact M.mem_cycles_zero _
    | succ p' =>
      change M.d (p' + 0) (P.μ (p' + 1) 0 x y) = 0
      have hx0 : K.d p' x = 0 := hx
      rw [P.d_succ_zero, hx0, map_zero, LinearMap.zero_apply]
  | succ q' =>
    change M.d (p + q') (P.μ p (q' + 1) x y) = 0
    have hy0 : L.d q' y = 0 := hy
    rw [P.d_of_left_cycle p q' hx y, hy0, map_zero]

lemma Z2BilinearProd.mem_cycles_rel {K L M : Z2Complex} (P : Z2BilinearProd K L M)
    (S : Z2Subcomplex L) (T : Z2Subcomplex M)
    (hsub : ∀ p q (x : K.C p) {y : L.C q}, y ∈ S.sub q → P.μ p q x y ∈ T.sub (p + q))
    (p q : ℕ) {x : K.C p} (hx : x ∈ K.cycles p)
    {y : L.C q} (hy : Z2Quot.mk S y ∈ (Z2QuotComplex S).cycles q) :
    Z2Quot.mk T (P.μ p q x y) ∈ (Z2QuotComplex T).cycles (p + q) := by
  cases q with
  | zero =>
    cases p with
    | zero => exact (Z2QuotComplex T).mem_cycles_zero _
    | succ p' =>
      show (Z2QuotComplex T).d (p' + 0) (Z2Quot.mk T (P.μ (p' + 1) 0 x y)) = 0
      have hx0 : K.d p' x = 0 := hx
      rw [Z2Quot.d_mk, P.d_succ_zero p' x y, hx0, map_zero, LinearMap.zero_apply, Z2Quot.mk_zero]
  | succ q' =>
    show (Z2QuotComplex T).d (p + q') (Z2Quot.mk T (P.μ p (q' + 1) x y)) = 0
    have hdy : L.d q' y ∈ S.sub q' := by
      have hz : (Z2QuotComplex S).d q' (Z2Quot.mk S y) = 0 := hy
      rwa [Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz
    rw [Z2Quot.d_mk, P.d_of_left_cycle p q' hx y, Z2Quot.mk_eq_zero_iff]
    exact hsub p q' x hdy

/-- Auxiliary right-hand descent of `Z2BilinearProd` for a fixed left cycle `x ∈ K.cycles p`. -/
noncomputable def Z2BilinearProd.mapHRelRight {K L M : Z2Complex} (P : Z2BilinearProd K L M)
    (S : Z2Subcomplex L) (T : Z2Subcomplex M)
    (hsub : ∀ p q (x : K.C p) {y : L.C q}, y ∈ S.sub q → P.μ p q x y ∈ T.sub (p + q))
    (p q : ℕ) (x : K.C p) (hx : x ∈ K.cycles p) :
    Z2Homology (Z2QuotComplex S) q →ₗ[ZMod 2] Z2Homology (Z2QuotComplex T) (p + q) :=
  let onCyc : (Z2QuotComplex S).cycles q →ₗ[ZMod 2] Z2Homology (Z2QuotComplex T) (p + q) :=
    { toFun := fun z =>
        Z2Homology.mk (Z2Quot.mk T (P.μ p q x (Z2Quot.out S z.1)))
          (P.mem_cycles_rel S T hsub p q hx (by rw [Z2Quot.mk_out]; exact z.2))
      map_add' := fun z1 z2 => by
        change Z2Homology.mk _ _ = Z2Homology.mk _ _
        rw [Z2Homology.mk_eq_iff]
        refine ⟨0, ?_⟩
        rw [map_zero, ← Z2Quot.mk_add, ← Z2Quot.mk_add, ← map_add, ← map_add]
        symm; rw [Z2Quot.mk_eq_zero_iff]
        refine hsub p q x ?_
        rw [← Z2Quot.mk_eq_zero_iff S q, Z2Quot.mk_add, Z2Quot.mk_add,
          Z2Quot.mk_out, Z2Quot.mk_out, Z2Quot.mk_out]
        change (z1.1 + z2.1) + (z1.1 + z2.1) = 0
        exact zmod2_add_self _
      map_smul' := fun r z => by
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          rw [Z2Homology.mk_eq_zero_iff]
          refine ⟨0, ?_⟩
          rw [map_zero]; symm; rw [Z2Quot.mk_eq_zero_iff]
          refine hsub p q x ?_
          rw [← Z2Quot.mk_eq_zero_iff S q, Z2Quot.mk_out]; rfl
        · simp }
  Submodule.liftQ ((Z2QuotComplex S).bdySub q) onCyc (by
    rintro z ⟨yq, rfl⟩
    rcases Z2Quot.mk_surjective S (q + 1) yq with ⟨y, rfl⟩
    show Z2Homology.mk (Z2Quot.mk T (P.μ p q x (Z2Quot.out S _))) _ = 0
    rw [Z2Homology.mk_eq_zero_iff]
    refine ⟨Z2Quot.mk T (P.μ p (q + 1) x y), ?_⟩
    rw [Z2Quot.d_mk, P.d_of_left_cycle p q hx y, Z2Quot.mk_eq_iff, ← map_add]
    refine hsub p q x ?_
    rw [← Z2Quot.mk_eq_iff S q, Z2Quot.mk_out, ← Z2Quot.d_mk]; rfl)

lemma Z2BilinearProd.mapHRelRight_mk {K L M : Z2Complex} (P : Z2BilinearProd K L M)
    (S : Z2Subcomplex L) (T : Z2Subcomplex M)
    (hsub : ∀ p q (x : K.C p) {y : L.C q}, y ∈ S.sub q → P.μ p q x y ∈ T.sub (p + q))
    (p q : ℕ) (x : K.C p) (hx : x ∈ K.cycles p)
    (y : L.C q) (hy : Z2Quot.mk S y ∈ (Z2QuotComplex S).cycles q) :
    P.mapHRelRight S T hsub p q x hx (Z2Homology.mk (Z2Quot.mk S y) hy) =
      Z2Homology.mk (Z2Quot.mk T (P.μ p q x y)) (P.mem_cycles_rel S T hsub p q hx hy) := by
  change Z2Homology.mk _ _ = Z2Homology.mk _ _
  rw [Z2Homology.mk_eq_iff]
  refine ⟨0, ?_⟩
  rw [map_zero, ← Z2Quot.mk_add, ← map_add]; symm; rw [Z2Quot.mk_eq_zero_iff]
  refine hsub p q x ?_
  rw [← Z2Quot.mk_eq_iff S q, Z2Quot.mk_out]

/-- Auxiliary descent of `Z2BilinearProd` from `H_p(K) × H_q(L/S) → H_{p+q}(M/T)`. -/
noncomputable def Z2BilinearProd.mapHRelFromK {K L M : Z2Complex} (P : Z2BilinearProd K L M)
    (S : Z2Subcomplex L) (T : Z2Subcomplex M)
    (hsub : ∀ p q (x : K.C p) {y : L.C q}, y ∈ S.sub q → P.μ p q x y ∈ T.sub (p + q))
    (p q : ℕ) :
    Z2Homology K p →ₗ[ZMod 2]
      Z2Homology (Z2QuotComplex S) q →ₗ[ZMod 2]
        Z2Homology (Z2QuotComplex T) (p + q) :=
  let onLeftCyc : K.cycles p →ₗ[ZMod 2]
      Z2Homology (Z2QuotComplex S) q →ₗ[ZMod 2] Z2Homology (Z2QuotComplex T) (p + q) :=
    { toFun := fun xc => P.mapHRelRight S T hsub p q xc.1 xc.2
      map_add' := fun x1 x2 => by
        apply LinearMap.ext; intro z
        rcases Z2Homology.mk_surjective _ q z with ⟨zq, hzq, rfl⟩
        rcases Z2Quot.mk_surjective S q zq with ⟨y, rfl⟩
        rw [LinearMap.add_apply, P.mapHRelRight_mk, P.mapHRelRight_mk, P.mapHRelRight_mk]
        change Z2Homology.mk _ _ = Z2Homology.mk _ _
        congr 1
        rw [← Z2Quot.mk_add]; congr 1
        exact (P.μ p q).map_add x1.1 x2.1 |> fun h => congrArg (fun m => m y) h
      map_smul' := fun r xc => by
        rcases zmod2_eq_zero_or_one r with rfl | rfl
        · simp only [zero_smul, RingHom.id_apply]
          apply LinearMap.ext; intro z
          rcases Z2Homology.mk_surjective _ q z with ⟨zq, hzq, rfl⟩
          rcases Z2Quot.mk_surjective S q zq with ⟨y, rfl⟩
          rw [P.mapHRelRight_mk, LinearMap.zero_apply, Z2Homology.mk_eq_zero_iff]
          refine ⟨0, ?_⟩
          rw [map_zero]; symm
          change Z2Quot.mk T (P.μ p q 0 y) = 0
          rw [map_zero, LinearMap.zero_apply, Z2Quot.mk_zero]
        · simp }
  Submodule.liftQ (K.bdySub p) onLeftCyc (by
    rintro xc ⟨w, rfl⟩
    apply LinearMap.ext; intro z
    rcases Z2Homology.mk_surjective _ q z with ⟨zq, hzq, rfl⟩
    rcases Z2Quot.mk_surjective S q zq with ⟨y, rfl⟩
    change P.mapHRelRight S T hsub p q (K.d p w) (K.d_mem_cycles p w)
      (Z2Homology.mk (Z2Quot.mk S y) hzq) = 0
    rw [P.mapHRelRight_mk, Z2Homology.mk_eq_zero_iff]
    cases q with
    | zero =>
      refine ⟨Z2Quot.mk T (P.μ (p + 1) 0 w y), ?_⟩
      rw [Z2Quot.d_mk, P.d_succ_zero p w y]
    | succ q' =>
      have hdy : L.d q' y ∈ S.sub q' := by
        have hz : (Z2QuotComplex S).d q' (Z2Quot.mk S y) = 0 := hzq
        rwa [Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz
      have hdeg : p + 1 + q' = p + (q' + 1) := by omega
      refine ⟨Z2Quot.mk T (congrArg (· + 1) hdeg ▸ P.μ (p + 1) (q' + 1) w y), ?_⟩
      rw [Z2Quot.d_mk, z2_eqRec_d hdeg, P.d_succ_succ p q' w y, z2_eqRec_add hdeg,
        z2_eqRec_symm_eqRec, Z2Quot.mk_add,
        (Z2Quot.mk_eq_zero_iff T (p + (q' + 1)) _).mpr
          (z2_eqRec_mem_sub T hdeg (hsub (p + 1) q' w hdy)),
        add_zero])

/-- Descend a `Z2BilinearProd` to `(K/R) × (L/S) → (M/T)` in homology, when `R = ⊥`. -/
noncomputable def Z2BilinearProd.mapHRel {K L M : Z2Complex} (P : Z2BilinearProd K L M)
    (R : Z2Subcomplex K) (hR : ∀ k, R.sub k = ⊥)
    (S : Z2Subcomplex L) (T : Z2Subcomplex M)
    (hsub : ∀ p q (x : K.C p) {y : L.C q}, y ∈ S.sub q → P.μ p q x y ∈ T.sub (p + q))
    (p q : ℕ) :
    Z2Homology (Z2QuotComplex R) p →ₗ[ZMod 2]
      Z2Homology (Z2QuotComplex S) q →ₗ[ZMod 2]
        Z2Homology (Z2QuotComplex T) (p + q) :=
  (P.mapHRelFromK S T hsub p q).comp
    (LinearEquiv.ofBijective ((Z2QuotProj R).mapH p)
      ((Z2QuotProj R).mapH_bijective_of_bijective
        (z2Quot_proj_bijective_of_bot R hR) p)).symm.toLinearMap

lemma Z2BilinearProd.mapHRel_mk {K L M : Z2Complex} (P : Z2BilinearProd K L M)
    (R : Z2Subcomplex K) (hR : ∀ k, R.sub k = ⊥)
    (S : Z2Subcomplex L) (T : Z2Subcomplex M)
    (hsub : ∀ p q (x : K.C p) {y : L.C q}, y ∈ S.sub q → P.μ p q x y ∈ T.sub (p + q))
    (p q : ℕ) (x : K.C p) (hx : x ∈ K.cycles p)
    (y : L.C q) (hy : Z2Quot.mk S y ∈ (Z2QuotComplex S).cycles q)
    (hxR : Z2Quot.mk R x ∈ (Z2QuotComplex R).cycles p) :
    P.mapHRel R hR S T hsub p q
        (Z2Homology.mk (Z2Quot.mk R x) hxR) (Z2Homology.mk (Z2Quot.mk S y) hy) =
      Z2Homology.mk (Z2Quot.mk T (P.μ p q x y)) (P.mem_cycles_rel S T hsub p q hx hy) := by
  let πR_bij := (Z2QuotProj R).mapH_bijective_of_bijective (z2Quot_proj_bijective_of_bot R hR) p
  have hinv : (LinearEquiv.ofBijective ((Z2QuotProj R).mapH p) πR_bij).symm
      (Z2Homology.mk (Z2Quot.mk R x) hxR) = Z2Homology.mk x hx := by
    apply πR_bij.1
    change (LinearEquiv.ofBijective ((Z2QuotProj R).mapH p) πR_bij)
        ((LinearEquiv.ofBijective ((Z2QuotProj R).mapH p) πR_bij).symm _) = _
    rw [LinearEquiv.apply_symm_apply, Z2ChainMap.mapH_mk]; rfl
  rw [Z2BilinearProd.mapHRel, LinearMap.comp_apply]
  change P.mapHRelFromK S T hsub p q
      ((LinearEquiv.ofBijective ((Z2QuotProj R).mapH p) πR_bij).symm _) _ = _
  rw [hinv]
  exact P.mapHRelRight_mk S T hsub p q x hx y hy

lemma Z2QuotProj_mem_cycles {K : Z2Complex} (R : Z2Subcomplex K) (n : ℕ)
    {x : K.C n} (hx : x ∈ K.cycles n) :
    Z2Quot.mk R x ∈ (Z2QuotComplex R).cycles n :=
  (Z2QuotProj R).map_mem_cycles n hx

lemma Z2QuotProj_mapH_mk {K : Z2Complex} (R : Z2Subcomplex K) (n : ℕ)
    (x : K.C n) (hx : x ∈ K.cycles n) :
    (Z2QuotProj R).mapH n (Z2Homology.mk x hx) =
      Z2Homology.mk (Z2Quot.mk R x) (Z2QuotProj_mem_cycles R n hx) :=
  (Z2QuotProj R).mapH_mk n x hx

/-! #### Chain-Level Eilenberg-Zilber Products `ezSS`, `ezST`, `ezTS` -/

lemma singChain_eqRec_zero {X : Type} [TopologicalSpace X] {m m' : ℕ} (h : m = m') :
    (h ▸ (0 : SingChain X m) : SingChain X m') = 0 := by subst h; rfl

lemma singChain_eqRec_add {X : Type} [TopologicalSpace X] {m m' : ℕ} (h : m = m')
    (a b : SingChain X m) : (h ▸ (a + b) : SingChain X m') = (h ▸ a) + (h ▸ b) := by
  subst h; rfl

lemma tChain_eqRec_zero {X : Type} [TopologicalSpace X] {m m' : ℕ} (h : m = m') :
    (h ▸ (0 : TChain X m) : TChain X m') = 0 := by subst h; rfl

lemma tChain_eqRec_add {X : Type} [TopologicalSpace X] {m m' : ℕ} (h : m = m')
    (a b : TChain X m) : (h ▸ (a + b) : TChain X m') = (h ▸ a) + (h ▸ b) := by
  subst h; rfl

lemma singChain_eqRec_symm_eqRec {X : Type} [TopologicalSpace X] {m m' : ℕ} (h : m = m')
    (x : SingChain X m) : (h.symm ▸ (h ▸ x : SingChain X m') : SingChain X m) = x := by
  subst h; rfl

lemma tChain_eqRec_symm_eqRec {X : Type} [TopologicalSpace X] {m m' : ℕ} (h : m = m')
    (x : TChain X m) : (h.symm ▸ (h ▸ x : TChain X m') : TChain X m) = x := by
  subst h; rfl

lemma singChain_eqRec_single {X : Type} [TopologicalSpace X] {m m' : ℕ} (h : m = m')
    (σ : C(Simplex m', X)) :
    Finsupp.single (σ.comp (castSimplex h)) (1 : ZMod 2) = (h.symm ▸ Finsupp.single σ 1) := by
  subst h
  rw [castSimplex_rfl m, ContinuousMap.comp_id]

lemma tChain_eqRec_mkGerm {X : Type} [TopologicalSpace X] {m m' : ℕ} (h : m = m')
    (σ : ConvSimp X m') :
    mkGerm (σ.comp ((castSimplex h).prodMap (ContinuousMap.id _))) = (h.symm ▸ mkGerm σ) := by
  subst h
  have : σ.comp ((castSimplex rfl).prodMap (ContinuousMap.id _)) = σ := by
    apply ContinuousMap.ext; rintro ⟨t, s⟩
    change σ (castSimplex rfl t, s) = σ (t, s)
    rw [castSimplex_rfl m]; rfl
  rw [this]

lemma castSimplex_zero_add_faceMap (q : ℕ) (j : Fin (0 + q + 2)) (t : Simplex (0 + q)) :
    castSimplex (zero_add (q + 1)) (faceMap j t) =
      faceMap (Fin.cast (congrArg (· + 2) (zero_add q)) j) (castSimplex (zero_add q) t) := by
  change ((castSimplex (zero_add (q + 1))).comp (faceMap j)) t =
    ((faceMap (Fin.cast (congrArg (· + 2) (zero_add q)) j)).comp (castSimplex (zero_add q))) t
  rw [castSimplex, affMap_comp_faceMap, faceMap, affMap_comp_castSimplex]
  congr 2; funext i; congr 1; apply Fin.ext
  by_cases h : i.castSucc < j
  · have h' : (Fin.cast (congrArg (· + 1) (zero_add q)) i).castSucc <
        Fin.cast (congrArg (· + 2) (zero_add q)) j := by
      exact Fin.lt_def.mpr (by simpa using (Fin.lt_def.mp h))
    rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ h']
    simp
  · have hle : j ≤ i.castSucc := not_lt.mp h
    have hle' : Fin.cast (congrArg (· + 2) (zero_add q)) j ≤
        (Fin.cast (congrArg (· + 1) (zero_add q)) i).castSucc := by
      exact Fin.le_def.mpr (by simpa using (Fin.le_def.mp hle))
    rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.succAbove_of_le_castSucc _ _ hle']
    simp

lemma singChain_sum_eqRec {X : Type} [TopologicalSpace X] {α : Type*} (s : Finset α)
    {m m' : ℕ} (h : m = m') (f : α → SingChain X m) :
    (h ▸ (∑ a ∈ s, f a) : SingChain X m') = ∑ a ∈ s, (h ▸ f a) := by
  subst h; rfl

lemma tChain_sum_eqRec {X : Type} [TopologicalSpace X] {α : Type*} (s : Finset α)
    {m m' : ℕ} (h : m = m') (f : α → TChain X m) :
    (h ▸ (∑ a ∈ s, f a) : TChain X m') = ∑ a ∈ s, (h ▸ f a) := by
  subst h; rfl

/-- Chain-level Eilenberg-Zilber product `Sing × Sing → Sing`. -/
noncomputable def ezSSChain (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] :
    SingChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] SingChain (X × Y) (p + q) :=
  Finsupp.lsum (ZMod 2) fun σ =>
    LinearMap.id.smulRight (Finsupp.lsum (ZMod 2) fun τ =>
      LinearMap.id.smulRight (∑ A : Sh p q, Finsupp.single ((σ.prodMap τ).comp (shMap A)) 1))

lemma ezSSChain_single (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (σ : C(Simplex p, X)) (τ : C(Simplex q, Y)) :
    ezSSChain p q (Finsupp.single σ 1) (Finsupp.single τ 1) =
      ∑ A : Sh p q, Finsupp.single ((σ.prodMap τ).comp (shMap A)) 1 := by
  simp [ezSSChain]

noncomputable def ezSSProd (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    Z2BilinearProd (SingComplex X) (SingComplex Y) (SingComplex (X × Y)) where
  μ p q := ezSSChain p q
  d_zero_succ q x y := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, hx1, hx2]
    | single σ r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y1 y2 hy1 hy2 => simp only [map_add, hy1, hy2]
      | single τ t0 =>
        rw [finsupp_single_z2 (v := σ), finsupp_single_z2 (v := τ)]
        simp only [map_smul, LinearMap.smul_apply]
        congr 2
        have hA0 : ∀ (k : ℕ) (F : Sh 0 k → SingChain (X × Y) (0 + k)),
            ∑ A : Sh 0 k, F A = F ⟨∅, by simp⟩ := fun k F => by
          rw [Finset.sum_eq_single ⟨∅, by simp⟩]
          · intro A _ hne; exact absurd (sh_zero_left_unique _ A) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [ezSSChain_single, hA0 (q + 1), singD_single, singD_single, map_sum]
        simp_rw [ezSSChain_single, hA0 q]
        refine Finset.sum_bij (fun j _ => Fin.cast (congrArg (· + 2) (zero_add q)) j)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨Fin.cast (congrArg (· + 2) (zero_add q)).symm j, Finset.mem_univ _,
            by apply Fin.ext; simp⟩)
          (fun j _ => ?_)
        congr 1; apply ContinuousMap.ext; intro t
        rw [shMap_zero_left (q + 1), shMap_zero_left q]
        change (σ (stdVertex 0), τ (castSimplex (zero_add (q + 1)) (faceMap j t))) =
          (σ (stdVertex 0), τ (faceMap (Fin.cast (congrArg (· + 2) (zero_add q)) j)
            (castSimplex (zero_add q) t)))
        rw [castSimplex_zero_add_faceMap]
  d_succ_zero p x y := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, hx1, hx2]
    | single σ r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y1 y2 hy1 hy2 => simp only [map_add, hy1, hy2]
      | single τ t0 =>
        rw [finsupp_single_z2 (v := σ), finsupp_single_z2 (v := τ)]
        simp only [map_smul, LinearMap.smul_apply]
        congr 2
        have hA0 : ∀ (k : ℕ) (F : Sh k 0 → SingChain (X × Y) k),
            ∑ A : Sh k 0, F A = F ⟨Finset.univ, by simp⟩ := fun k F => by
          rw [Finset.sum_eq_single ⟨Finset.univ, by simp⟩]
          · intro A _ hne; exact absurd (sh_zero_right_unique _ A) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [ezSSChain_single, hA0 (p + 1), singD_single, singD_single, map_sum]
        simp_rw [LinearMap.sum_apply, ezSSChain_single, hA0 p]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; apply ContinuousMap.ext; intro t
        rw [shMap_zero_right (p + 1), shMap_zero_right p]; rfl
  d_succ_succ p q x y := by
    induction x using Finsupp.induction_linear with
    | zero => simp [singChain_eqRec_zero]
    | add x1 x2 hx1 hx2 =>
      simp only [map_add, LinearMap.add_apply, singChain_eqRec_add]
      rw [hx1, hx2]; abel
    | single σ r =>
      induction y using Finsupp.induction_linear with
      | zero => simp [singChain_eqRec_zero]
      | add y1 y2 hy1 hy2 =>
        simp only [map_add, singChain_eqRec_add]
        rw [hy1, hy2]; abel
      | single τ t0 =>
        rw [finsupp_single_z2 (v := σ), finsupp_single_z2 (v := τ)]
        simp only [map_smul, LinearMap.smul_apply]
        have hsmul : ∀ (a : ZMod 2) {m m' : ℕ} (h : m = m') (c : SingChain (X × Y) m),
            (h ▸ (a • c) : SingChain (X × Y) m') = a • (h ▸ c) := by
          intro a m m' h c; subst h; rfl
        rw [hsmul, hsmul, ← smul_add, ← smul_add]
        congr 2
        rw [ezSSChain_single, map_sum, singD_single, map_sum, LinearMap.sum_apply,
          singD_single, map_sum]
        simp_rw [singD_single, ezSSChain_single]
        have hfc : ∀ (A : Sh (p + 1) (q + 1)) (k : Fin (p + 1 + q + 2)),
            ((σ.prodMap τ).comp (shMap A)).comp (faceMap k) =
            (σ.prodMap τ).comp ((shMap A).comp (faceMap k)) :=
          fun _ _ => ContinuousMap.comp_assoc _ _ _
        simp_rw [hfc]
        have hleib := shMap_boundary_succ_succ p q
          (F := fun φ => Finsupp.single ((σ.prodMap τ).comp φ) (1 : ZMod 2))
        rw [hleib]
        congr 1
        rw [singChain_sum_eqRec]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [singChain_sum_eqRec]
        refine Finset.sum_congr rfl fun B _ => ?_
        have heq : ((σ.prodMap τ).comp (((faceMap i).prodMap (ContinuousMap.id _)).comp
            ((shMap B).comp (castSimplex (by omega : p + 1 + q = p + (q + 1)))))) =
            (((σ.comp (faceMap i)).prodMap τ).comp (shMap B)).comp
              (castSimplex (by omega : p + 1 + q = p + (q + 1))) := by
          apply ContinuousMap.ext; intro t; rfl
        rw [heq, singChain_eqRec_single]

/-- Helper map `(Δ^m → Δ^p × Δ^q)` combined with `σ : Δ^p → X` and `τ : Δ^q × S → Y`. -/
def convProdST {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q m : ℕ}
    (σ : C(Simplex p, X)) (τ : ConvSimp Y q) (φ : C(Simplex m, Simplex p × Simplex q)) :
    ConvSimp (X × Y) m where
  toFun u := (σ (φ u.1).1, τ ((φ u.1).2, u.2))
  continuous_toFun :=
    (σ.continuous.comp (continuous_fst.comp (φ.continuous.comp continuous_fst))).prodMk
      (τ.continuous.comp
        ((continuous_snd.comp (φ.continuous.comp continuous_fst)).prodMk continuous_snd))

/-- Helper map `(Δ^m → Δ^p × Δ^q)` combined with `σ : Δ^p × S → X` and `τ : Δ^q → Y`. -/
def convProdTS {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p q m : ℕ}
    (σ : ConvSimp X p) (τ : C(Simplex q, Y)) (φ : C(Simplex m, Simplex p × Simplex q)) :
    ConvSimp (X × Y) m where
  toFun u := (σ ((φ u.1).1, u.2), τ (φ u.1).2)
  continuous_toFun :=
    (σ.continuous.comp
      ((continuous_fst.comp (φ.continuous.comp continuous_fst)).prodMk continuous_snd)).prodMk
      (τ.continuous.comp (continuous_snd.comp (φ.continuous.comp continuous_fst)))

/-- Chain-level Eilenberg-Zilber product `Sing × T → T`. -/
noncomputable def ezSTChain (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] :
    SingChain X p →ₗ[ZMod 2] TChain Y q →ₗ[ZMod 2] TChain (X × Y) (p + q) :=
  Finsupp.lsum (ZMod 2) fun σ =>
    LinearMap.id.smulRight (tLift (fun τ => ∑ A : Sh p q, mkGerm (convProdST σ τ (shMap A)))
      (fun _ _ h => Finset.sum_congr rfl fun A _ => mkGerm_congr
        ⟨fun t => Prod.ext rfl (h.1 (shMap A t).2), h.2.choose,
         fun t k hk => Prod.ext rfl (h.2.choose_spec (shMap A t).2 k hk)⟩)
      (fun _ h => Finset.sum_eq_zero fun A _ => mkGerm_of_evConst
        ⟨h.choose, fun t k hk => Prod.ext rfl (h.choose_spec (shMap A t).2 k hk)⟩))

lemma ezSTChain_single_mkGerm (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (σ : C(Simplex p, X)) (τ : ConvSimp Y q) :
    ezSTChain p q (Finsupp.single σ 1) (mkGerm τ) =
      ∑ A : Sh p q, mkGerm (convProdST σ τ (shMap A)) := by
  simp only [ezSTChain, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply,
    one_smul, tLift_mkGerm]

/-- Helper for `ezTSChain` on a single convergent simplex `σ`. -/
noncomputable def ezTSOnSimp (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (σ : ConvSimp X p) : SingChain Y q →ₗ[ZMod 2] TChain (X × Y) (p + q) :=
  Finsupp.lsum (ZMod 2) fun τ =>
    LinearMap.id.smulRight (∑ A : Sh p q, mkGerm (convProdTS σ τ (shMap A)))

lemma ezTSOnSimp_single (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (σ : ConvSimp X p) (τ : C(Simplex q, Y)) :
    ezTSOnSimp p q σ (Finsupp.single τ 1) = ∑ A : Sh p q, mkGerm (convProdTS σ τ (shMap A)) := by
  simp [ezTSOnSimp]

/-- Chain-level Eilenberg-Zilber product `T × Sing → T`. -/
noncomputable def ezTSChain (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] :
    TChain X p →ₗ[ZMod 2] SingChain Y q →ₗ[ZMod 2] TChain (X × Y) (p + q) :=
  tLift (ezTSOnSimp p q)
    (fun _ _ h => by
      apply LinearMap.ext; intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | single τ r =>
        rw [finsupp_single_z2 (v := τ), map_smul, map_smul, ezTSOnSimp_single, ezTSOnSimp_single]
        congr 1; refine Finset.sum_congr rfl fun A _ => mkGerm_congr
          ⟨fun t => Prod.ext (h.1 (shMap A t).1) rfl, h.2.choose,
           fun t k hk => Prod.ext (h.2.choose_spec (shMap A t).1 k hk) rfl⟩)
    (fun _ h => by
      apply LinearMap.ext; intro c
      induction c using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, map_add, ha, hb]
      | single τ r =>
        rw [finsupp_single_z2 (v := τ), map_smul, ezTSOnSimp_single, LinearMap.zero_apply]
        rw [Finset.sum_eq_zero (fun A _ => mkGerm_of_evConst
          ⟨h.choose, fun t k hk => Prod.ext (h.choose_spec (shMap A t).1 k hk) rfl⟩), smul_zero])

lemma ezTSChain_mkGerm_single (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (σ : ConvSimp X p) (τ : C(Simplex q, Y)) :
    ezTSChain p q (mkGerm σ) (Finsupp.single τ 1) =
      ∑ A : Sh p q, mkGerm (convProdTS σ τ (shMap A)) := by
  rw [ezTSChain, tLift_mkGerm, ezTSOnSimp_single]

noncomputable def ezSTProd (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    Z2BilinearProd (SingComplex X) (TComplex Y) (TComplex (X × Y)) where
  μ p q := ezSTChain p q
  d_zero_succ q x y := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, hx1, hx2]
    | single σ r =>
      induction y using TChain.induction_mkGerm with
      | h0 => simp
      | hadd y1 y2 hy1 hy2 => simp only [map_add, hy1, hy2]
      | hmk τ =>
        rw [finsupp_single_z2 (v := σ)]
        simp only [map_smul, LinearMap.smul_apply]
        congr 1
        have hA0 : ∀ (k : ℕ) (F : Sh 0 k → TChain (X × Y) (0 + k)),
            ∑ A : Sh 0 k, F A = F ⟨∅, by simp⟩ := fun k F => by
          rw [Finset.sum_eq_single ⟨∅, by simp⟩]
          · intro A _ hne; exact absurd (sh_zero_left_unique _ A) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [ezSTChain_single_mkGerm, hA0 (q + 1), tD_mkGerm, tD_mkGerm, map_sum]
        simp_rw [ezSTChain_single_mkGerm, hA0 q]
        refine Finset.sum_bij (fun j _ => Fin.cast (congrArg (· + 2) (zero_add q)) j)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨Fin.cast (congrArg (· + 2) (zero_add q)).symm j, Finset.mem_univ _,
            by apply Fin.ext; simp⟩)
          (fun j _ => ?_)
        congr 1; apply ContinuousMap.ext; intro u
        rw [shMap_zero_left (q + 1), shMap_zero_left q]
        change (σ (stdVertex 0), τ (castSimplex (zero_add (q + 1)) (faceMap j u.1), u.2)) =
          (σ (stdVertex 0), τ (faceMap (Fin.cast (congrArg (· + 2) (zero_add q)) j)
            (castSimplex (zero_add q) u.1), u.2))
        rw [castSimplex_zero_add_faceMap]
  d_succ_zero p x y := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, hx1, hx2]
    | single σ r =>
      induction y using TChain.induction_mkGerm with
      | h0 => simp
      | hadd y1 y2 hy1 hy2 => simp only [map_add, hy1, hy2]
      | hmk τ =>
        rw [finsupp_single_z2 (v := σ)]
        simp only [map_smul, LinearMap.smul_apply]
        congr 1
        have hA0 : ∀ (k : ℕ) (F : Sh k 0 → TChain (X × Y) k),
            ∑ A : Sh k 0, F A = F ⟨Finset.univ, by simp⟩ := fun k F => by
          rw [Finset.sum_eq_single ⟨Finset.univ, by simp⟩]
          · intro A _ hne; exact absurd (sh_zero_right_unique _ A) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [ezSTChain_single_mkGerm, hA0 (p + 1), tD_mkGerm, singD_single, map_sum]
        simp_rw [LinearMap.sum_apply, ezSTChain_single_mkGerm, hA0 p]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; apply ContinuousMap.ext; intro u
        rw [shMap_zero_right (p + 1), shMap_zero_right p]; rfl
  d_succ_succ p q x y := by
    induction x using Finsupp.induction_linear with
    | zero => simp [tChain_eqRec_zero]
    | add x1 x2 hx1 hx2 =>
      simp only [map_add, LinearMap.add_apply, tChain_eqRec_add]; rw [hx1, hx2]; abel
    | single σ r =>
      induction y using TChain.induction_mkGerm with
      | h0 => simp [tChain_eqRec_zero]
      | hadd y1 y2 hy1 hy2 =>
        simp only [map_add, tChain_eqRec_add]; rw [hy1, hy2]; abel
      | hmk τ =>
        rw [finsupp_single_z2 (v := σ)]
        simp only [map_smul, LinearMap.smul_apply]
        have hsmul : ∀ (a : ZMod 2) {m m' : ℕ} (h : m = m') (c : TChain (X × Y) m),
            (h ▸ (a • c) : TChain (X × Y) m') = a • (h ▸ c) := by
          intro a m m' h c; subst h; rfl
        rw [hsmul, ← smul_add]
        congr 1
        rw [ezSTChain_single_mkGerm, map_sum, singD_single, map_sum, LinearMap.sum_apply,
          tD_mkGerm, map_sum]
        simp_rw [tD_mkGerm, ezSTChain_single_mkGerm]
        have hfc : ∀ (A : Sh (p + 1) (q + 1)) (k : Fin (p + 1 + q + 2)),
            (convProdST σ τ (shMap A)).comp ((faceMap k).prodMap (ContinuousMap.id _)) =
            convProdST σ τ ((shMap A).comp (faceMap k)) := by
          intro A k; apply ContinuousMap.ext; intro u; rfl
        simp_rw [hfc]
        rw [shMap_boundary_succ_succ p q (F := fun φ => mkGerm (convProdST σ τ φ))]
        congr 1
        rw [tChain_sum_eqRec]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tChain_sum_eqRec]
        refine Finset.sum_congr rfl fun B _ => ?_
        have heq : convProdST σ τ (((faceMap i).prodMap (ContinuousMap.id _)).comp
            ((shMap B).comp (castSimplex (by omega : p + 1 + q = p + (q + 1))))) =
            (convProdST (σ.comp (faceMap i)) τ (shMap B)).comp
              ((castSimplex (by omega : p + 1 + q = p + (q + 1))).prodMap
                (ContinuousMap.id _)) := by
          apply ContinuousMap.ext; intro u; rfl
        rw [heq, tChain_eqRec_mkGerm]

noncomputable def ezTSProd (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    Z2BilinearProd (TComplex X) (SingComplex Y) (TComplex (X × Y)) where
  μ p q := ezTSChain p q
  d_zero_succ q x y := by
    induction x using TChain.induction_mkGerm with
    | h0 => simp
    | hadd x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, hx1, hx2]
    | hmk σ =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y1 y2 hy1 hy2 => simp only [map_add, hy1, hy2]
      | single τ t0 =>
        rw [finsupp_single_z2 (v := τ)]
        simp only [map_smul]
        congr 1
        have hA0 : ∀ (k : ℕ) (F : Sh 0 k → TChain (X × Y) (0 + k)),
            ∑ A : Sh 0 k, F A = F ⟨∅, by simp⟩ := fun k F => by
          rw [Finset.sum_eq_single ⟨∅, by simp⟩]
          · intro A _ hne; exact absurd (sh_zero_left_unique _ A) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [ezTSChain_mkGerm_single, hA0 (q + 1), tD_mkGerm, singD_single, map_sum]
        simp_rw [ezTSChain_mkGerm_single, hA0 q]
        refine Finset.sum_bij (fun j _ => Fin.cast (congrArg (· + 2) (zero_add q)) j)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨Fin.cast (congrArg (· + 2) (zero_add q)).symm j, Finset.mem_univ _,
            by apply Fin.ext; simp⟩)
          (fun j _ => ?_)
        congr 1; apply ContinuousMap.ext; intro u
        rw [shMap_zero_left (q + 1), shMap_zero_left q]
        change (σ (stdVertex 0, u.2), τ (castSimplex (zero_add (q + 1)) (faceMap j u.1))) =
          (σ (stdVertex 0, u.2), τ (faceMap (Fin.cast (congrArg (· + 2) (zero_add q)) j)
            (castSimplex (zero_add q) u.1)))
        rw [castSimplex_zero_add_faceMap]
  d_succ_zero p x y := by
    induction x using TChain.induction_mkGerm with
    | h0 => simp
    | hadd x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, hx1, hx2]
    | hmk σ =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y1 y2 hy1 hy2 => simp only [map_add, hy1, hy2]
      | single τ t0 =>
        rw [finsupp_single_z2 (v := τ)]
        simp only [map_smul]
        congr 1
        have hA0 : ∀ (k : ℕ) (F : Sh k 0 → TChain (X × Y) k),
            ∑ A : Sh k 0, F A = F ⟨Finset.univ, by simp⟩ := fun k F => by
          rw [Finset.sum_eq_single ⟨Finset.univ, by simp⟩]
          · intro A _ hne; exact absurd (sh_zero_right_unique _ A) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [ezTSChain_mkGerm_single, hA0 (p + 1), tD_mkGerm, tD_mkGerm, map_sum]
        simp_rw [LinearMap.sum_apply, ezTSChain_mkGerm_single, hA0 p]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; apply ContinuousMap.ext; intro u
        rw [shMap_zero_right (p + 1), shMap_zero_right p]; rfl
  d_succ_succ p q x y := by
    induction x using TChain.induction_mkGerm with
    | h0 => simp [tChain_eqRec_zero]
    | hadd x1 x2 hx1 hx2 =>
      simp only [map_add, LinearMap.add_apply, tChain_eqRec_add]; rw [hx1, hx2]; abel
    | hmk σ =>
      induction y using Finsupp.induction_linear with
      | zero => simp [tChain_eqRec_zero]
      | add y1 y2 hy1 hy2 =>
        simp only [map_add, tChain_eqRec_add]; rw [hy1, hy2]; abel
      | single τ t0 =>
        rw [finsupp_single_z2 (v := τ)]
        simp only [map_smul]
        have hsmul : ∀ (a : ZMod 2) {m m' : ℕ} (h : m = m') (c : TChain (X × Y) m),
            (h ▸ (a • c) : TChain (X × Y) m') = a • (h ▸ c) := by
          intro a m m' h c; subst h; rfl
        rw [hsmul, ← smul_add]
        congr 1
        rw [ezTSChain_mkGerm_single, map_sum, tD_mkGerm, map_sum, LinearMap.sum_apply,
          singD_single, map_sum]
        simp_rw [tD_mkGerm, ezTSChain_mkGerm_single]
        have hfc : ∀ (A : Sh (p + 1) (q + 1)) (k : Fin (p + 1 + q + 2)),
            (convProdTS σ τ (shMap A)).comp ((faceMap k).prodMap (ContinuousMap.id _)) =
            convProdTS σ τ ((shMap A).comp (faceMap k)) := by
          intro A k; apply ContinuousMap.ext; intro u; rfl
        simp_rw [hfc]
        rw [shMap_boundary_succ_succ p q (F := fun φ => mkGerm (convProdTS σ τ φ))]
        congr 1
        rw [tChain_sum_eqRec]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tChain_sum_eqRec]
        refine Finset.sum_congr rfl fun B _ => ?_
        have heq : convProdTS σ τ (((faceMap i).prodMap (ContinuousMap.id _)).comp
            ((shMap B).comp (castSimplex (by omega : p + 1 + q = p + (q + 1))))) =
            (convProdTS (σ.comp ((faceMap i).prodMap (ContinuousMap.id _))) τ (shMap B)).comp
              ((castSimplex (by omega : p + 1 + q = p + (q + 1))).prodMap
                (ContinuousMap.id _)) := by
          apply ContinuousMap.ext; intro u; rfl
        rw [heq, tChain_eqRec_mkGerm]

/-! #### Chain-Level Properties of `ezSS`, `ezST`, `ezTS` -/

lemma ezSSChain_natural (p q : ℕ) {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (x : SingChain X p) (y : SingChain Y q) :
    singPush (f.prodMap g) (ezSSChain p q x y) = ezSSChain p q (singPush f x) (singPush g y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, hx1, hx2]
  | single σ r =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y1 y2 hy1 hy2 => simp only [map_add, hy1, hy2]
    | single τ s =>
      rw [finsupp_single_z2 (v := σ), finsupp_single_z2 (v := τ)]
      simp only [map_smul, LinearMap.smul_apply]
      congr 2
      rw [singPush_single, singPush_single, ezSSChain_single, ezSSChain_single, map_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [singPush_single]; rfl

lemma ezSTChain_natural (p q : ℕ) {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (x : SingChain X p) (y : TChain Y q) :
    tPush (f.prodMap g) (ezSTChain p q x y) = ezSTChain p q (singPush f x) (tPush g y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, hx1, hx2]
  | single σ r =>
    induction y using TChain.induction_mkGerm with
    | h0 => simp
    | hadd y1 y2 hy1 hy2 => simp only [map_add, hy1, hy2]
    | hmk τ =>
      rw [finsupp_single_z2 (v := σ)]
      simp only [map_smul, LinearMap.smul_apply]
      congr 1
      rw [singPush_single, tPush_mkGerm, ezSTChain_single_mkGerm, ezSTChain_single_mkGerm, map_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [tPush_mkGerm]; rfl

lemma ezTSChain_natural (p q : ℕ) {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (x : TChain X p) (y : SingChain Y q) :
    tPush (f.prodMap g) (ezTSChain p q x y) = ezTSChain p q (tPush f x) (singPush g y) := by
  induction x using TChain.induction_mkGerm with
  | h0 => simp
  | hadd x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, hx1, hx2]
  | hmk σ =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y1 y2 hy1 hy2 => simp only [map_add, hy1, hy2]
    | single τ s =>
      rw [finsupp_single_z2 (v := τ)]
      simp only [map_smul]
      congr 1
      rw [tPush_mkGerm, singPush_single, ezTSChain_mkGerm_single, ezTSChain_mkGerm_single, map_sum]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [tPush_mkGerm]; rfl

lemma ezSSChain_sub (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) (x : SingChain X p) {y : SingChain Y q} (hy : y ∈ (SingIncl B).rangeSub.sub q) :
    ezSSChain p q x y ∈ (SingIncl ((Set.univ : Set X) ×ˢ B)).rangeSub.sub (p + q) := by
  rcases hy with ⟨b, rfl⟩
  refine ⟨singPush (prodSubRight B) (ezSSChain p q x b), ?_⟩
  change singPush (inclSub _) (singPush (prodSubRight B) (ezSSChain p q x b)) =
    ezSSChain p q x (singPush (inclSub B) b)
  rw [← LinearMap.comp_apply, ← singPush_comp]
  have hcomp : (inclSub ((Set.univ : Set X) ×ˢ B)).comp (prodSubRight B) =
      (ContinuousMap.id X).prodMap (inclSub B) := by
    apply ContinuousMap.ext; intro p; rfl
  rw [hcomp, ezSSChain_natural, singPush_id, LinearMap.id_apply]

lemma ezSTChain_sub (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) (x : SingChain X p) {y : TChain Y q} (hy : y ∈ (TIncl B).rangeSub.sub q) :
    ezSTChain p q x y ∈ (TIncl ((Set.univ : Set X) ×ˢ B)).rangeSub.sub (p + q) := by
  rcases hy with ⟨b, rfl⟩
  refine ⟨tPush (prodSubRight B) (ezSTChain p q x b), ?_⟩
  change tPush (inclSub _) (tPush (prodSubRight B) (ezSTChain p q x b)) =
    ezSTChain p q x (tPush (inclSub B) b)
  rw [← LinearMap.comp_apply, ← tPush_comp]
  have hcomp : (inclSub ((Set.univ : Set X) ×ˢ B)).comp (prodSubRight B) =
      (ContinuousMap.id X).prodMap (inclSub B) := by
    apply ContinuousMap.ext; intro p; rfl
  rw [hcomp, ezSTChain_natural, singPush_id, LinearMap.id_apply]

lemma ezTSChain_sub (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) (x : TChain X p) {y : SingChain Y q} (hy : y ∈ (SingIncl B).rangeSub.sub q) :
    ezTSChain p q x y ∈ (TIncl ((Set.univ : Set X) ×ˢ B)).rangeSub.sub (p + q) := by
  rcases hy with ⟨b, rfl⟩
  refine ⟨tPush (prodSubRight B) (ezTSChain p q x b), ?_⟩
  change tPush (inclSub _) (tPush (prodSubRight B) (ezTSChain p q x b)) =
    ezTSChain p q x (singPush (inclSub B) b)
  rw [← LinearMap.comp_apply, ← tPush_comp]
  have hcomp : (inclSub ((Set.univ : Set X) ×ˢ B)).comp (prodSubRight B) =
      (ContinuousMap.id X).prodMap (inclSub B) := by
    apply ContinuousMap.ext; intro p; rfl
  rw [hcomp, ezTSChain_natural, tPush_id, LinearMap.id_apply]

/-- The unique singular `n`-simplex in `PUnit`. -/
def ptSimp (n : ℕ) : C(Simplex n, PUnit) := ContinuousMap.const (Simplex n) PUnit.unit

lemma ezSSChain_one_left (q : ℕ) {Y : Type} [TopologicalSpace Y] (y : SingChain Y q) :
    singPush (prodPUnitLeft Y) (ezSSChain 0 q (Finsupp.single (ptSimp 0) 1) y) =
      ((zero_add q).symm ▸ y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp [singChain_eqRec_zero]
  | add y1 y2 hy1 hy2 => simp only [map_add, singChain_eqRec_add, hy1, hy2]
  | single τ s =>
    rw [finsupp_single_z2 (v := τ)]
    have hsmul : ∀ (a : ZMod 2) {m m' : ℕ} (h : m = m') (c : SingChain Y m),
        (h ▸ (a • c) : SingChain Y m') = a • (h ▸ c) := by
      intro a m m' h c; subst h; rfl
    rw [map_smul, map_smul, hsmul]; congr 1
    rw [ezSSChain_single, map_sum, Finset.sum_eq_single ⟨∅, by simp⟩]
    · rw [singPush_single, shMap_zero_left q]
      have heq : (prodPUnitLeft Y).comp (((ptSimp 0).prodMap τ).comp
          ((ContinuousMap.const _ (stdVertex 0)).prodMk (castSimplex (zero_add q)))) =
          τ.comp (castSimplex (zero_add q)) := by
        apply ContinuousMap.ext; intro t; rfl
      rw [heq, singChain_eqRec_single]
    · intro A _ hne; exact absurd (sh_zero_left_unique _ A) hne
    · intro h; exact absurd (Finset.mem_univ _) h

lemma ezSTChain_one_left (q : ℕ) {Y : Type} [TopologicalSpace Y] (y : TChain Y q) :
    tPush (prodPUnitLeft Y) (ezSTChain 0 q (Finsupp.single (ptSimp 0) 1) y) =
      ((zero_add q).symm ▸ y) := by
  induction y using TChain.induction_mkGerm with
  | h0 => simp [tChain_eqRec_zero]
  | hadd y1 y2 hy1 hy2 => simp only [map_add, tChain_eqRec_add, hy1, hy2]
  | hmk τ =>
    rw [ezSTChain_single_mkGerm, map_sum, Finset.sum_eq_single ⟨∅, by simp⟩]
    · rw [tPush_mkGerm, shMap_zero_left q]
      have heq : (prodPUnitLeft Y).comp (convProdST (ptSimp 0) τ
          ((ContinuousMap.const _ (stdVertex 0)).prodMk (castSimplex (zero_add q)))) =
          τ.comp ((castSimplex (zero_add q)).prodMap (ContinuousMap.id _)) := by
        apply ContinuousMap.ext; intro u; rfl
      rw [heq, tChain_eqRec_mkGerm]
    · intro A _ hne; exact absurd (sh_zero_left_unique _ A) hne
    · intro h; exact absurd (Finset.mem_univ _) h

lemma ezSSChain_one_right (p : ℕ) {X : Type} [TopologicalSpace X] (x : SingChain X p) :
    singPush (prodPUnitRight X) (ezSSChain p 0 x (Finsupp.single (ptSimp 0) 1)) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, hx1, hx2]
  | single σ r =>
    rw [finsupp_single_z2 (v := σ), map_smul, LinearMap.smul_apply, map_smul]; congr 1
    rw [ezSSChain_single, map_sum, Finset.sum_eq_single ⟨Finset.univ, by simp⟩]
    · rw [singPush_single, shMap_zero_right p]; rfl
    · intro A _ hne; exact absurd (sh_zero_right_unique _ A) hne
    · intro h; exact absurd (Finset.mem_univ _) h

lemma ezTSChain_one_right (p : ℕ) {X : Type} [TopologicalSpace X] (x : TChain X p) :
    tPush (prodPUnitRight X) (ezTSChain p 0 x (Finsupp.single (ptSimp 0) 1)) = x := by
  induction x using TChain.induction_mkGerm with
  | h0 => simp
  | hadd x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, hx1, hx2]
  | hmk σ =>
    rw [ezTSChain_mkGerm_single, map_sum, Finset.sum_eq_single ⟨Finset.univ, by simp⟩]
    · rw [tPush_mkGerm, shMap_zero_right p]; rfl
    · intro A _ hne; exact absurd (sh_zero_right_unique _ A) hne
    · intro h; exact absurd (Finset.mem_univ _) h

lemma ezSSChain_swap (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : SingChain X p) (y : SingChain Y q) :
    singPush (prodSwapMap X Y) (ezSSChain p q x y) =
      ((add_comm q p) ▸ ezSSChain q p y x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [singChain_eqRec_zero]
  | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, singChain_eqRec_add, hx1, hx2]
  | single σ r =>
    induction y using Finsupp.induction_linear with
    | zero => simp [singChain_eqRec_zero]
    | add y1 y2 hy1 hy2 => simp only [map_add, LinearMap.add_apply, singChain_eqRec_add, hy1, hy2]
    | single τ s =>
      rw [finsupp_single_z2 (v := σ), finsupp_single_z2 (v := τ)]
      have hsmul : ∀ (a : ZMod 2) {m m' : ℕ} (h : m = m') (c : SingChain (Y × X) m),
          (h ▸ (a • c) : SingChain (Y × X) m') = a • (h ▸ c) := by
        intro a m m' h c; subst h; rfl
      simp only [map_smul, LinearMap.smul_apply, hsmul]
      rw [smul_comm s r]; congr 2
      rw [ezSSChain_single, ezSSChain_single, map_sum, singChain_sum_eqRec]
      refine Finset.sum_bij (fun A _ => shSwap A) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro A1 _ A2 _ h
        have := congrArg shSwap h; rwa [shSwap_shSwap, shSwap_shSwap] at this
      · intro B _; exact ⟨shSwap B, Finset.mem_univ _, shSwap_shSwap B⟩
      · intro A _
        rw [singPush_single]
        have heq : (prodSwapMap X Y).comp ((σ.prodMap τ).comp (shMap A)) =
            ((τ.prodMap σ).comp (shMap (shSwap A))).comp (castSimplex (add_comm p q)) := by
          have hsw := shMap_swap A
          apply ContinuousMap.ext; intro t
          have ht := congrArg (fun φ : C(Simplex (p + q), Simplex q × Simplex p) => φ t) hsw
          change (τ (shMap A t).2, σ (shMap A t).1) =
            (τ ((shMap (shSwap A)) (castSimplex (add_comm p q) t)).1,
             σ ((shMap (shSwap A)) (castSimplex (add_comm p q) t)).2)
          exact Prod.ext (congrArg τ (congrArg Prod.fst ht)) (congrArg σ (congrArg Prod.snd ht))
        rw [heq, singChain_eqRec_single]

lemma ezSTChain_swap (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : SingChain X p) (y : TChain Y q) :
    tPush (prodSwapMap X Y) (ezSTChain p q x y) =
      ((add_comm q p) ▸ ezTSChain q p y x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [tChain_eqRec_zero]
  | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, tChain_eqRec_add, hx1, hx2]
  | single σ r =>
    induction y using TChain.induction_mkGerm with
    | h0 => simp [tChain_eqRec_zero]
    | hadd y1 y2 hy1 hy2 => simp only [map_add, LinearMap.add_apply, tChain_eqRec_add, hy1, hy2]
    | hmk τ =>
      rw [finsupp_single_z2 (v := σ)]
      have hsmul : ∀ (a : ZMod 2) {m m' : ℕ} (h : m = m') (c : TChain (Y × X) m),
          (h ▸ (a • c) : TChain (Y × X) m') = a • (h ▸ c) := by
        intro a m m' h c; subst h; rfl
      simp only [map_smul, LinearMap.smul_apply, hsmul]; congr 1
      rw [ezSTChain_single_mkGerm, ezTSChain_mkGerm_single, map_sum, tChain_sum_eqRec]
      refine Finset.sum_bij (fun A _ => shSwap A) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro A1 _ A2 _ h
        have := congrArg shSwap h; rwa [shSwap_shSwap, shSwap_shSwap] at this
      · intro B _; exact ⟨shSwap B, Finset.mem_univ _, shSwap_shSwap B⟩
      · intro A _
        rw [tPush_mkGerm]
        have heq : (prodSwapMap X Y).comp (convProdST σ τ (shMap A)) =
            (convProdTS τ σ (shMap (shSwap A))).comp
              ((castSimplex (add_comm p q)).prodMap (ContinuousMap.id _)) := by
          have hsw := shMap_swap A
          apply ContinuousMap.ext; intro u
          have ht := congrArg (fun φ : C(Simplex (p + q), Simplex q × Simplex p) => φ u.1) hsw
          change (τ ((shMap A u.1).2, u.2), σ (shMap A u.1).1) =
            (τ (((shMap (shSwap A)) (castSimplex (add_comm p q) u.1)).1, u.2),
             σ ((shMap (shSwap A)) (castSimplex (add_comm p q) u.1)).2)
          exact Prod.ext (congrArg (fun a => τ (a, u.2)) (congrArg Prod.fst ht))
            (congrArg σ (congrArg Prod.snd ht))
        rw [heq, tChain_eqRec_mkGerm]

lemma ezTSChain_swap (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : TChain X p) (y : SingChain Y q) :
    tPush (prodSwapMap X Y) (ezTSChain p q x y) =
      ((add_comm q p) ▸ ezSTChain q p y x) := by
  induction x using TChain.induction_mkGerm with
  | h0 => simp [tChain_eqRec_zero]
  | hadd x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, tChain_eqRec_add, hx1, hx2]
  | hmk σ =>
    induction y using Finsupp.induction_linear with
    | zero => simp [tChain_eqRec_zero]
    | add y1 y2 hy1 hy2 => simp only [map_add, LinearMap.add_apply, tChain_eqRec_add, hy1, hy2]
    | single τ s =>
      rw [finsupp_single_z2 (v := τ)]
      have hsmul : ∀ (a : ZMod 2) {m m' : ℕ} (h : m = m') (c : TChain (Y × X) m),
          (h ▸ (a • c) : TChain (Y × X) m') = a • (h ▸ c) := by
        intro a m m' h c; subst h; rfl
      simp only [map_smul, LinearMap.smul_apply, hsmul]; congr 1
      rw [ezTSChain_mkGerm_single, ezSTChain_single_mkGerm, map_sum, tChain_sum_eqRec]
      refine Finset.sum_bij (fun A _ => shSwap A) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro A1 _ A2 _ h
        have := congrArg shSwap h; rwa [shSwap_shSwap, shSwap_shSwap] at this
      · intro B _; exact ⟨shSwap B, Finset.mem_univ _, shSwap_shSwap B⟩
      · intro A _
        rw [tPush_mkGerm]
        have heq : (prodSwapMap X Y).comp (convProdTS σ τ (shMap A)) =
            (convProdST τ σ (shMap (shSwap A))).comp
              ((castSimplex (add_comm p q)).prodMap (ContinuousMap.id _)) := by
          have hsw := shMap_swap A
          apply ContinuousMap.ext; intro u
          have ht := congrArg (fun φ : C(Simplex (p + q), Simplex q × Simplex p) => φ u.1) hsw
          change (τ (shMap A u.1).2, σ ((shMap A u.1).1, u.2)) =
            (τ ((shMap (shSwap A)) (castSimplex (add_comm p q) u.1)).1,
             σ (((shMap (shSwap A)) (castSimplex (add_comm p q) u.1)).2, u.2))
          exact Prod.ext (congrArg τ (congrArg Prod.fst ht))
            (congrArg (fun a => σ (a, u.2)) (congrArg Prod.snd ht))
        rw [heq, tChain_eqRec_mkGerm]

/-- Associativity of `ezSS`, `ezST`, `ezTS` at the chain level via `sh3ToLeft`/`sh3ToRight`. -/
lemma ezSSChain_assoc (p q r : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (x : SingChain X p) (y : SingChain Y q) (z : SingChain Z r) :
    singPush (prodAssocMap X Y Z) (ezSSChain (p + q) r (ezSSChain p q x y) z) =
      ((add_assoc p q r).symm ▸ ezSSChain p (q + r) x (ezSSChain q r y z)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [singChain_eqRec_zero]
  | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, singChain_eqRec_add, hx1, hx2]
  | single σ a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [singChain_eqRec_zero]
    | add y1 y2 hy1 hy2 => simp only [map_add, LinearMap.add_apply, singChain_eqRec_add, hy1, hy2]
    | single τ b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [singChain_eqRec_zero]
      | add z1 z2 hz1 hz2 => simp only [map_add, singChain_eqRec_add, hz1, hz2]
      | single ρ c =>
        rw [finsupp_single_z2 (v := σ), finsupp_single_z2 (v := τ), finsupp_single_z2 (v := ρ)]
        have hsmul : ∀ (k : ZMod 2) {m m' : ℕ} (h : m = m') (w : SingChain (X × (Y × Z)) m),
            (h ▸ (k • w) : SingChain (X × (Y × Z)) m') = k • (h ▸ w) := by
          intro k m m' h w; subst h; rfl
        simp only [map_smul, LinearMap.smul_apply, hsmul]; congr 3
        rw [ezSSChain_single, ezSSChain_single, map_sum, LinearMap.sum_apply, map_sum, map_sum,
          singChain_sum_eqRec]
        simp_rw [ezSSChain_single, map_sum, singPush_single, singChain_sum_eqRec]
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        let eL := Equiv.ofBijective (sh3ToLeft (p := p) (q := q) (r := r))
          (sh3ToLeft_bijective p q r)
        let eR := Equiv.ofBijective (sh3ToRight (p := p) (q := q) (r := r))
          (sh3ToRight_bijective p q r)
        refine Finset.sum_bij (fun ab _ => eR (eL.symm ab))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro ab1 _ ab2 _ h
          exact eL.symm.injective (eR.injective h)
        · intro cd _
          refine ⟨eL (eR.symm cd), Finset.mem_univ _, ?_⟩
          simp [eL.symm_apply_apply, eR.apply_symm_apply]
        · intro ab _
          let w := eL.symm ab
          have hwL : sh3ToLeft w = ab := eL.apply_symm_apply ab
          have hpt := shMap_assoc_pointwise w
          dsimp only at hpt
          rw [hwL] at hpt
          have heq : (prodAssocMap X Y Z).comp
              ((((σ.prodMap τ).comp (shMap ab.1)).prodMap ρ).comp (shMap ab.2)) =
              ((σ.prodMap ((τ.prodMap ρ).comp (shMap (eR w).1))).comp (shMap (eR w).2)).comp
                (castSimplex (add_assoc p q r)) := by
            apply ContinuousMap.ext; intro t
            have ht := congrArg (fun φ : C(Simplex (p + q + r), _) => φ t) hpt
            change (σ (shMap ab.1 (shMap ab.2 t).1).1,
                (τ (shMap ab.1 (shMap ab.2 t).1).2, ρ (shMap ab.2 t).2)) =
              (σ (shMap (eR w).2 (castSimplex (add_assoc p q r) t)).1,
                (τ (shMap (eR w).1 (shMap (eR w).2 (castSimplex (add_assoc p q r) t)).2).1,
                 ρ (shMap (eR w).1 (shMap (eR w).2 (castSimplex (add_assoc p q r) t)).2).2))
            exact Prod.ext (congrArg σ (congrArg Prod.fst ht))
              (Prod.ext (congrArg τ (congrArg (fun v => v.2.1) ht))
                (congrArg ρ (congrArg (fun v => v.2.2) ht)))
          change Finsupp.single _ 1 = _
          rw [heq, singChain_eqRec_single]

lemma ezSST_assoc (p q r : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (x : SingChain X p) (y : SingChain Y q) (z : TChain Z r) :
    tPush (prodAssocMap X Y Z) (ezSTChain (p + q) r (ezSSChain p q x y) z) =
      ((add_assoc p q r).symm ▸ ezSTChain p (q + r) x (ezSTChain q r y z)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [tChain_eqRec_zero]
  | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, tChain_eqRec_add, hx1, hx2]
  | single σ a =>
    induction y using Finsupp.induction_linear with
    | zero => simp [tChain_eqRec_zero]
    | add y1 y2 hy1 hy2 => simp only [map_add, LinearMap.add_apply, tChain_eqRec_add, hy1, hy2]
    | single τ b =>
      induction z using TChain.induction_mkGerm with
      | h0 => simp [tChain_eqRec_zero]
      | hadd z1 z2 hz1 hz2 => simp only [map_add, tChain_eqRec_add, hz1, hz2]
      | hmk ρ =>
        rw [finsupp_single_z2 (v := σ), finsupp_single_z2 (v := τ)]
        have hsmul : ∀ (k : ZMod 2) {m m' : ℕ} (h : m = m') (w : TChain (X × (Y × Z)) m),
            (h ▸ (k • w) : TChain (X × (Y × Z)) m') = k • (h ▸ w) := by
          intro k m m' h w; subst h; rfl
        simp only [map_smul, LinearMap.smul_apply, hsmul]; congr 2
        rw [ezSSChain_single, ezSTChain_single_mkGerm, map_sum, LinearMap.sum_apply, map_sum,
          map_sum, tChain_sum_eqRec]
        simp_rw [ezSTChain_single_mkGerm, map_sum, tPush_mkGerm, tChain_sum_eqRec]
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        let eL := Equiv.ofBijective (sh3ToLeft (p := p) (q := q) (r := r))
          (sh3ToLeft_bijective p q r)
        let eR := Equiv.ofBijective (sh3ToRight (p := p) (q := q) (r := r))
          (sh3ToRight_bijective p q r)
        refine Finset.sum_bij (fun ab _ => eR (eL.symm ab))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro ab1 _ ab2 _ h
          exact eL.symm.injective (eR.injective h)
        · intro cd _
          refine ⟨eL (eR.symm cd), Finset.mem_univ _, ?_⟩
          simp [eL.symm_apply_apply, eR.apply_symm_apply]
        · intro ab _
          let w := eL.symm ab
          have hwL : sh3ToLeft w = ab := eL.apply_symm_apply ab
          have hpt := shMap_assoc_pointwise w
          dsimp only at hpt; rw [hwL] at hpt
          have heq : (prodAssocMap X Y Z).comp
              (convProdST ((σ.prodMap τ).comp (shMap ab.1)) ρ (shMap ab.2)) =
              (convProdST σ (convProdST τ ρ (shMap (eR w).1)) (shMap (eR w).2)).comp
                ((castSimplex (add_assoc p q r)).prodMap (ContinuousMap.id _)) := by
            apply ContinuousMap.ext; intro u
            have ht := congrArg (fun φ : C(Simplex (p + q + r), _) => φ u.1) hpt
            change (σ (shMap ab.1 (shMap ab.2 u.1).1).1,
                (τ (shMap ab.1 (shMap ab.2 u.1).1).2, ρ ((shMap ab.2 u.1).2, u.2))) =
              (σ (shMap (eR w).2 (castSimplex (add_assoc p q r) u.1)).1,
                (τ (shMap (eR w).1 (shMap (eR w).2 (castSimplex (add_assoc p q r) u.1)).2).1,
                 ρ ((shMap (eR w).1
                   (shMap (eR w).2 (castSimplex (add_assoc p q r) u.1)).2).2, u.2)))
            exact Prod.ext (congrArg σ (congrArg Prod.fst ht))
              (Prod.ext (congrArg τ (congrArg (fun v => v.2.1) ht))
                (congrArg (fun s => ρ (s, u.2)) (congrArg (fun v => v.2.2) ht)))
          change mkGerm _ = _
          rw [heq, tChain_eqRec_mkGerm]

lemma ezSTS_assoc (p q r : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (x : SingChain X p) (y : TChain Y q) (z : SingChain Z r) :
    tPush (prodAssocMap X Y Z) (ezTSChain (p + q) r (ezSTChain p q x y) z) =
      ((add_assoc p q r).symm ▸ ezSTChain p (q + r) x (ezTSChain q r y z)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [tChain_eqRec_zero]
  | add x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, tChain_eqRec_add, hx1, hx2]
  | single σ a =>
    induction y using TChain.induction_mkGerm with
    | h0 => simp [tChain_eqRec_zero]
    | hadd y1 y2 hy1 hy2 => simp only [map_add, LinearMap.add_apply, tChain_eqRec_add, hy1, hy2]
    | hmk τ =>
      induction z using Finsupp.induction_linear with
      | zero => simp [tChain_eqRec_zero]
      | add z1 z2 hz1 hz2 => simp only [map_add, tChain_eqRec_add, hz1, hz2]
      | single ρ c =>
        rw [finsupp_single_z2 (v := σ), finsupp_single_z2 (v := ρ)]
        have hsmul : ∀ (k : ZMod 2) {m m' : ℕ} (h : m = m') (w : TChain (X × (Y × Z)) m),
            (h ▸ (k • w) : TChain (X × (Y × Z)) m') = k • (h ▸ w) := by
          intro k m m' h w; subst h; rfl
        simp only [map_smul, LinearMap.smul_apply, hsmul]; congr 2
        rw [ezSTChain_single_mkGerm, ezTSChain_mkGerm_single, map_sum, LinearMap.sum_apply,
          map_sum, map_sum, tChain_sum_eqRec]
        simp_rw [ezTSChain_mkGerm_single, ezSTChain_single_mkGerm, map_sum, tPush_mkGerm,
          tChain_sum_eqRec]
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        let eL := Equiv.ofBijective (sh3ToLeft (p := p) (q := q) (r := r))
          (sh3ToLeft_bijective p q r)
        let eR := Equiv.ofBijective (sh3ToRight (p := p) (q := q) (r := r))
          (sh3ToRight_bijective p q r)
        refine Finset.sum_bij (fun ab _ => eR (eL.symm ab))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro ab1 _ ab2 _ h
          exact eL.symm.injective (eR.injective h)
        · intro cd _
          refine ⟨eL (eR.symm cd), Finset.mem_univ _, ?_⟩
          simp [eL.symm_apply_apply, eR.apply_symm_apply]
        · intro ab _
          let w := eL.symm ab
          have hwL : sh3ToLeft w = ab := eL.apply_symm_apply ab
          have hpt := shMap_assoc_pointwise w
          dsimp only at hpt; rw [hwL] at hpt
          have heq : (prodAssocMap X Y Z).comp
              (convProdTS (convProdST σ τ (shMap ab.1)) ρ (shMap ab.2)) =
              (convProdST σ (convProdTS τ ρ (shMap (eR w).1)) (shMap (eR w).2)).comp
                ((castSimplex (add_assoc p q r)).prodMap (ContinuousMap.id _)) := by
            apply ContinuousMap.ext; intro u
            have ht := congrArg (fun φ : C(Simplex (p + q + r), _) => φ u.1) hpt
            change (σ (shMap ab.1 (shMap ab.2 u.1).1).1,
                (τ ((shMap ab.1 (shMap ab.2 u.1).1).2, u.2), ρ (shMap ab.2 u.1).2)) =
              (σ (shMap (eR w).2 (castSimplex (add_assoc p q r) u.1)).1,
                (τ ((shMap (eR w).1 (shMap (eR w).2 (castSimplex (add_assoc p q r) u.1)).2).1, u.2),
                 ρ (shMap (eR w).1 (shMap (eR w).2 (castSimplex (add_assoc p q r) u.1)).2).2))
            exact Prod.ext (congrArg σ (congrArg Prod.fst ht))
              (Prod.ext (congrArg (fun s => τ (s, u.2)) (congrArg (fun v => v.2.1) ht))
                (congrArg ρ (congrArg (fun v => v.2.2) ht)))
          change mkGerm _ = _
          rw [heq, tChain_eqRec_mkGerm]

lemma ezTSS_assoc (p q r : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (x : TChain X p) (y : SingChain Y q) (z : SingChain Z r) :
    tPush (prodAssocMap X Y Z) (ezTSChain (p + q) r (ezTSChain p q x y) z) =
      ((add_assoc p q r).symm ▸ ezTSChain p (q + r) x (ezSSChain q r y z)) := by
  induction x using TChain.induction_mkGerm with
  | h0 => simp [tChain_eqRec_zero]
  | hadd x1 x2 hx1 hx2 => simp only [map_add, LinearMap.add_apply, tChain_eqRec_add, hx1, hx2]
  | hmk σ =>
    induction y using Finsupp.induction_linear with
    | zero => simp [tChain_eqRec_zero]
    | add y1 y2 hy1 hy2 => simp only [map_add, LinearMap.add_apply, tChain_eqRec_add, hy1, hy2]
    | single τ b =>
      induction z using Finsupp.induction_linear with
      | zero => simp [tChain_eqRec_zero]
      | add z1 z2 hz1 hz2 => simp only [map_add, tChain_eqRec_add, hz1, hz2]
      | single ρ c =>
        rw [finsupp_single_z2 (v := τ), finsupp_single_z2 (v := ρ)]
        have hsmul : ∀ (k : ZMod 2) {m m' : ℕ} (h : m = m') (w : TChain (X × (Y × Z)) m),
            (h ▸ (k • w) : TChain (X × (Y × Z)) m') = k • (h ▸ w) := by
          intro k m m' h w; subst h; rfl
        simp only [map_smul, LinearMap.smul_apply, hsmul]; congr 2
        rw [ezTSChain_mkGerm_single, ezSSChain_single, map_sum, LinearMap.sum_apply, map_sum,
          map_sum, tChain_sum_eqRec]
        simp_rw [ezTSChain_mkGerm_single, map_sum, tPush_mkGerm, tChain_sum_eqRec]
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        let eL := Equiv.ofBijective (sh3ToLeft (p := p) (q := q) (r := r))
          (sh3ToLeft_bijective p q r)
        let eR := Equiv.ofBijective (sh3ToRight (p := p) (q := q) (r := r))
          (sh3ToRight_bijective p q r)
        refine Finset.sum_bij (fun ab _ => eR (eL.symm ab))
          (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
        · intro ab1 _ ab2 _ h
          exact eL.symm.injective (eR.injective h)
        · intro cd _
          refine ⟨eL (eR.symm cd), Finset.mem_univ _, ?_⟩
          simp [eL.symm_apply_apply, eR.apply_symm_apply]
        · intro ab _
          let w := eL.symm ab
          have hwL : sh3ToLeft w = ab := eL.apply_symm_apply ab
          have hpt := shMap_assoc_pointwise w
          dsimp only at hpt; rw [hwL] at hpt
          have heq : (prodAssocMap X Y Z).comp
              (convProdTS (convProdTS σ τ (shMap ab.1)) ρ (shMap ab.2)) =
              (convProdTS σ ((τ.prodMap ρ).comp (shMap (eR w).1)) (shMap (eR w).2)).comp
                ((castSimplex (add_assoc p q r)).prodMap (ContinuousMap.id _)) := by
            apply ContinuousMap.ext; intro u
            have ht := congrArg (fun φ : C(Simplex (p + q + r), _) => φ u.1) hpt
            change (σ ((shMap ab.1 (shMap ab.2 u.1).1).1, u.2),
                (τ (shMap ab.1 (shMap ab.2 u.1).1).2, ρ (shMap ab.2 u.1).2)) =
              (σ ((shMap (eR w).2 (castSimplex (add_assoc p q r) u.1)).1, u.2),
                (τ (shMap (eR w).1 (shMap (eR w).2 (castSimplex (add_assoc p q r) u.1)).2).1,
                 ρ (shMap (eR w).1 (shMap (eR w).2 (castSimplex (add_assoc p q r) u.1)).2).2))
            exact Prod.ext (congrArg (fun s => σ (s, u.2)) (congrArg Prod.fst ht))
              (Prod.ext (congrArg τ (congrArg (fun v => v.2.1) ht))
                (congrArg ρ (congrArg (fun v => v.2.2) ht)))
          change mkGerm _ = _
          rw [heq, tChain_eqRec_mkGerm]

/-! #### Homology-Level Products and Assembly of `CounterH` -/

lemma directSum_of_eq_of_eq {F : ℕ → Type*} [∀ n, AddCommMonoid (F n)]
    {m m' : ℕ} (h : m = m') (x : F m) (y : F m') (hxy : h ▸ x = y) :
    DirectSum.of F m x = DirectSum.of F m' y := by
  subst h; exact congrArg (DirectSum.of F m) hxy

lemma z2Homology_eqRec_mk {K : Z2Complex} {m m' : ℕ} (h : m = m')
    (x : K.C m) (hx : x ∈ K.cycles m) (y : K.C m') (hy : y ∈ K.cycles m')
    (hxy : h ▸ x = y) :
    (h ▸ Z2Homology.mk x hx : Z2Homology K m') = Z2Homology.mk y hy := by
  subst h; subst hxy; rfl

lemma z2Quot_eqRec_mk {K : Z2Complex} (S : Z2Subcomplex K) {m m' : ℕ} (h : m = m')
    (x : K.C m) (y : K.C m') (hxy : h ▸ x = y) :
    (h ▸ Z2Quot.mk S x : (Z2QuotComplex S).C m') = Z2Quot.mk S y := by
  subst h; subst hxy; rfl

noncomputable def ezSSHRel (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) :
    Z2Homology (SingRel X ∅) p →ₗ[ZMod 2]
      Z2Homology (SingRel Y B) q →ₗ[ZMod 2]
        Z2Homology (SingRel (X × Y) ((Set.univ : Set X) ×ˢ B)) (p + q) :=
  (ezSSProd X Y).mapHRel (SingIncl ∅).rangeSub singRel_empty_sub
    (SingIncl B).rangeSub (SingIncl ((Set.univ : Set X) ×ˢ B)).rangeSub
    (fun p' q' x _ hy => ezSSChain_sub p' q' B x hy) p q

noncomputable def ezSTHRel (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) :
    Z2Homology (SingRel X ∅) p →ₗ[ZMod 2]
      Z2Homology (TRel Y B) q →ₗ[ZMod 2]
        Z2Homology (TRel (X × Y) ((Set.univ : Set X) ×ˢ B)) (p + q) :=
  (ezSTProd X Y).mapHRel (SingIncl ∅).rangeSub singRel_empty_sub
    (TIncl B).rangeSub (TIncl ((Set.univ : Set X) ×ˢ B)).rangeSub
    (fun p' q' x _ hy => ezSTChain_sub p' q' B x hy) p q

noncomputable def ezTSHRel (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) :
    Z2Homology (TRel X ∅) p →ₗ[ZMod 2]
      Z2Homology (SingRel Y B) q →ₗ[ZMod 2]
        Z2Homology (TRel (X × Y) ((Set.univ : Set X) ×ˢ B)) (p + q) :=
  (ezTSProd X Y).mapHRel (TIncl ∅).rangeSub tRel_empty_sub
    (SingIncl B).rangeSub (TIncl ((Set.univ : Set X) ×ˢ B)).rangeSub
    (fun p' q' x _ hy => ezTSChain_sub p' q' B x hy) p q

noncomputable def ezSSH (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] :
    Z2Homology (SingRel X ∅) p →ₗ[ZMod 2]
      Z2Homology (SingRel Y ∅) q →ₗ[ZMod 2]
        Z2Homology (SingRel (X × Y) ∅) (p + q) :=
  (ezSSProd X Y).mapHRel (SingIncl ∅).rangeSub singRel_empty_sub
    (SingIncl ∅).rangeSub (SingIncl ∅).rangeSub
    (fun _ q' _ y hy => by
      rw [singRel_empty_sub q', Submodule.mem_bot] at hy
      rw [hy, map_zero]; exact Submodule.zero_mem _) p q

noncomputable def ezSTH (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] :
    Z2Homology (SingRel X ∅) p →ₗ[ZMod 2]
      Z2Homology (TRel Y ∅) q →ₗ[ZMod 2]
        Z2Homology (TRel (X × Y) ∅) (p + q) :=
  (ezSTProd X Y).mapHRel (SingIncl ∅).rangeSub singRel_empty_sub
    (TIncl ∅).rangeSub (TIncl ∅).rangeSub
    (fun _ q' _ y hy => by
      rw [tRel_empty_sub q', Submodule.mem_bot] at hy
      rw [hy, map_zero]; exact Submodule.zero_mem _) p q

noncomputable def ezTSH (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] :
    Z2Homology (TRel X ∅) p →ₗ[ZMod 2]
      Z2Homology (SingRel Y ∅) q →ₗ[ZMod 2]
        Z2Homology (TRel (X × Y) ∅) (p + q) :=
  (ezTSProd X Y).mapHRel (TIncl ∅).rangeSub tRel_empty_sub
    (SingIncl ∅).rangeSub (TIncl ∅).rangeSub
    (fun _ q' _ y hy => by
      rw [singRel_empty_sub q', Submodule.mem_bot] at hy
      rw [hy, map_zero]; exact Submodule.zero_mem _) p q

/-- Helper: lift `z : Z2Homology (SingRel X ∅) n` to an absolute cycle `xc : SingChain X n`. -/
lemma singRel_empty_surj {X : Type} [TopologicalSpace X] (n : ℕ)
    (z : Z2Homology (SingRel X ∅) n) :
    ∃ (xc : SingChain X n) (_ : xc ∈ (SingComplex X).cycles n)
      (hxq : Z2Quot.mk (SingIncl ∅).rangeSub xc ∈ (SingRel X ∅).cycles n),
      z = Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub xc) hxq := by
  have hπ := (Z2QuotProj (SingIncl (∅ : Set X)).rangeSub).mapH_bijective_of_bijective
    (z2Quot_proj_bijective_of_bot _ singRel_empty_sub) n
  obtain ⟨z0, rfl⟩ := hπ.2 z
  rcases Z2Homology.mk_surjective (SingComplex X) n z0 with ⟨xc, hxc, rfl⟩
  exact ⟨xc, hxc, (Z2QuotProj _).map_mem_cycles n hxc, rfl⟩

/-- Helper: lift `z : Z2Homology (TRel X ∅) n` to an absolute cycle `xc : TChain X n`. -/
lemma tRel_empty_surj {X : Type} [TopologicalSpace X] (n : ℕ)
    (z : Z2Homology (TRel X ∅) n) :
    ∃ (xc : TChain X n) (_ : xc ∈ (TComplex X).cycles n)
      (hxq : Z2Quot.mk (TIncl ∅).rangeSub xc ∈ (TRel X ∅).cycles n),
      z = Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub xc) hxq := by
  have hπ := (Z2QuotProj (TIncl (∅ : Set X)).rangeSub).mapH_bijective_of_bijective
    (z2Quot_proj_bijective_of_bot _ tRel_empty_sub) n
  obtain ⟨z0, rfl⟩ := hπ.2 z
  rcases Z2Homology.mk_surjective (TComplex X) n z0 with ⟨xc, hxc, rfl⟩
  exact ⟨xc, hxc, (Z2QuotProj _).map_mem_cycles n hxc, rfl⟩

lemma addMonoidHom_prodMap_apply {A B C D : Type*} [AddZeroClass A] [AddZeroClass B]
    [AddZeroClass C] [AddZeroClass D] (f : A →+ C) (g : B →+ D) (x : A × B) :
    f.prodMap g x = (f x.1, g x.2) := rfl

/-- The counterexample additive, multiplicative homology theory `H = H^{sing}(·; 𝔽₂) ⊕ H^T(·; 𝔽₂)`
with square-zero ideal `H^T` (`T ⊗ T = 0`). -/
lemma CounterH_additivity (n : ℕ) (ι : Type) [DecidableEq ι] (Y : ι → Type)
    [∀ i, TopologicalSpace (Y i)] :
    Function.Bijective
      (DirectSum.toAddMonoid fun i : ι =>
        ((SingRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom.prodMap
          ((TRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom) := by
  have hS := SingRel_additivity n ι Y
  have hT := TRel_additivity n ι Y
  let toS : DirectSum ι (fun i => Z2Homology (SingRel (Y i) ∅) n × Z2Homology (TRel (Y i) ∅) n) →+
      DirectSum ι (fun i => Z2Homology (SingRel (Y i) ∅) n) :=
    DirectSum.map fun _ => AddMonoidHom.fst _ _
  let toT : DirectSum ι (fun i => Z2Homology (SingRel (Y i) ∅) n × Z2Homology (TRel (Y i) ∅) n) →+
      DirectSum ι (fun i => Z2Homology (TRel (Y i) ∅) n) :=
    DirectSum.map fun _ => AddMonoidHom.snd _ _
  have hfst : ∀ x, ((DirectSum.toAddMonoid fun i : ι =>
        ((SingRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom.prodMap
          ((TRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom) x).1 =
      (DirectSum.toAddMonoid fun i : ι =>
        ((SingRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom) (toS x) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]; rfl
    | of i p => rw [DirectSum.toAddMonoid_of, DirectSum.map_of, DirectSum.toAddMonoid_of]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, Prod.fst_add, ha, hb]
  have hsnd : ∀ x, ((DirectSum.toAddMonoid fun i : ι =>
        ((SingRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom.prodMap
          ((TRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom) x).2 =
      (DirectSum.toAddMonoid fun i : ι =>
        ((TRelMap (sigmaMkMap Y i) (Set.mapsTo_empty _ ∅)).mapH n).toAddMonoidHom) (toT x) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero]; rfl
    | of i p => rw [DirectSum.toAddMonoid_of, DirectSum.map_of, DirectSum.toAddMonoid_of]; rfl
    | add a b ha hb => rw [map_add, map_add, map_add, Prod.snd_add, ha, hb]
  constructor
  · intro x y hxy
    have hs : toS x = toS y := hS.1 (by rw [← hfst x, ← hfst y, hxy])
    have ht : toT x = toT y := hT.1 (by rw [← hsnd x, ← hsnd y, hxy])
    apply DFinsupp.ext; intro i
    have hsi : (toS x) i = (toS y) i := congrArg (fun f => f i) hs
    have hti : (toT x) i = (toT y) i := congrArg (fun f => f i) ht
    exact Prod.ext hsi hti
  · rintro ⟨a, b⟩
    obtain ⟨s, hs⟩ := hS.2 a
    obtain ⟨t, ht⟩ := hT.2 b
    refine ⟨(DirectSum.map fun _ => AddMonoidHom.inl _ _) s +
      (DirectSum.map fun _ => AddMonoidHom.inr _ _) t, ?_⟩
    have h1S : ∀ z, toS ((DirectSum.map fun _ => AddMonoidHom.inl _ _) z) = z := fun z => by
      induction z using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]
      | of i v => rw [DirectSum.map_of, DirectSum.map_of]; rfl
      | add u v hu hv => rw [map_add, map_add, hu, hv]
    have h2S : ∀ z, toS ((DirectSum.map fun _ => AddMonoidHom.inr _ _) z) = 0 := fun z => by
      induction z using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]
      | of i v => rw [DirectSum.map_of, DirectSum.map_of]; exact map_zero (DirectSum.of _ i)
      | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    have h1T : ∀ z, toT ((DirectSum.map fun _ => AddMonoidHom.inl _ _) z) = 0 := fun z => by
      induction z using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]
      | of i v => rw [DirectSum.map_of, DirectSum.map_of]; exact map_zero (DirectSum.of _ i)
      | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    have h2T : ∀ z, toT ((DirectSum.map fun _ => AddMonoidHom.inr _ _) z) = z := fun z => by
      induction z using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]
      | of i v => rw [DirectSum.map_of, DirectSum.map_of]; rfl
      | add u v hu hv => rw [map_add, map_add, hu, hv]
    exact Prod.ext (by rw [hfst, map_add, h1S, h2S, add_zero, hs])
      (by rw [hsnd, map_add, h1T, h2T, zero_add, ht])

lemma SingRelMap_mem_cycles (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    {x : SingChain X n} (hx : Z2Quot.mk (SingIncl A).rangeSub x ∈ (SingRel X A).cycles n) :
    Z2Quot.mk (SingIncl B).rangeSub (singPush f x) ∈ (SingRel Y B).cycles n :=
  (SingRelMap f hf).map_mem_cycles n hx

lemma TRelMap_mem_cycles (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    {x : TChain X n} (hx : Z2Quot.mk (TIncl A).rangeSub x ∈ (TRel X A).cycles n) :
    Z2Quot.mk (TIncl B).rangeSub (tPush f x) ∈ (TRel Y B).cycles n :=
  (TRelMap f hf).map_mem_cycles n hx

lemma SingRelMap_mapH_mk (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (x : SingChain X n) (hx : Z2Quot.mk (SingIncl A).rangeSub x ∈ (SingRel X A).cycles n) :
    (SingRelMap f hf).mapH n (Z2Homology.mk (Z2Quot.mk (SingIncl A).rangeSub x) hx) =
      Z2Homology.mk (Z2Quot.mk (SingIncl B).rangeSub (singPush f x))
        (SingRelMap_mem_cycles n f hf hx) :=
  (SingRelMap f hf).mapH_mk n _ hx

lemma TRelMap_mapH_mk (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (x : TChain X n) (hx : Z2Quot.mk (TIncl A).rangeSub x ∈ (TRel X A).cycles n) :
    (TRelMap f hf).mapH n (Z2Homology.mk (Z2Quot.mk (TIncl A).rangeSub x) hx) =
      Z2Homology.mk (Z2Quot.mk (TIncl B).rangeSub (tPush f x))
        (TRelMap_mem_cycles n f hf hx) :=
  (TRelMap f hf).mapH_mk n _ hx

lemma ezSSChain_mem_cycles_rel (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) {x : SingChain X p} (hx : x ∈ (SingComplex X).cycles p)
    {y : SingChain Y q} (hy : Z2Quot.mk (SingIncl B).rangeSub y ∈ (SingRel Y B).cycles q) :
    Z2Quot.mk (SingIncl ((Set.univ : Set X) ×ˢ B)).rangeSub (ezSSChain p q x y) ∈
      (SingRel (X × Y) ((Set.univ : Set X) ×ˢ B)).cycles (p + q) :=
  (ezSSProd X Y).mem_cycles_rel (SingIncl B).rangeSub
    (SingIncl ((Set.univ : Set X) ×ˢ B)).rangeSub
    (fun p' q' x' _ hy' => ezSSChain_sub p' q' B x' hy') p q hx hy

lemma ezSTChain_mem_cycles_rel (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) {x : SingChain X p} (hx : x ∈ (SingComplex X).cycles p)
    {y : TChain Y q} (hy : Z2Quot.mk (TIncl B).rangeSub y ∈ (TRel Y B).cycles q) :
    Z2Quot.mk (TIncl ((Set.univ : Set X) ×ˢ B)).rangeSub (ezSTChain p q x y) ∈
      (TRel (X × Y) ((Set.univ : Set X) ×ˢ B)).cycles (p + q) :=
  (ezSTProd X Y).mem_cycles_rel (TIncl B).rangeSub
    (TIncl ((Set.univ : Set X) ×ˢ B)).rangeSub
    (fun p' q' x' _ hy' => ezSTChain_sub p' q' B x' hy') p q hx hy

lemma ezTSChain_mem_cycles_rel (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) {x : TChain X p} (hx : x ∈ (TComplex X).cycles p)
    {y : SingChain Y q} (hy : Z2Quot.mk (SingIncl B).rangeSub y ∈ (SingRel Y B).cycles q) :
    Z2Quot.mk (TIncl ((Set.univ : Set X) ×ˢ B)).rangeSub (ezTSChain p q x y) ∈
      (TRel (X × Y) ((Set.univ : Set X) ×ˢ B)).cycles (p + q) :=
  (ezTSProd X Y).mem_cycles_rel (SingIncl B).rangeSub
    (TIncl ((Set.univ : Set X) ×ˢ B)).rangeSub
    (fun p' q' x' _ hy' => ezTSChain_sub p' q' B x' hy') p q hx hy

lemma ezSSChain_mem_cycles_empty (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : SingChain X p} (hx : x ∈ (SingComplex X).cycles p)
    {y : SingChain Y q} (hy : Z2Quot.mk (SingIncl ∅).rangeSub y ∈ (SingRel Y ∅).cycles q) :
    Z2Quot.mk (SingIncl ∅).rangeSub (ezSSChain p q x y) ∈ (SingRel (X × Y) ∅).cycles (p + q) :=
  (ezSSProd X Y).mem_cycles_rel (SingIncl ∅).rangeSub (SingIncl ∅).rangeSub
    (fun _ q' _ _ hy' => by
      rw [singRel_empty_sub q', Submodule.mem_bot] at hy'
      rw [hy', map_zero]; exact Submodule.zero_mem _) p q hx hy

lemma ezSTChain_mem_cycles_empty (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : SingChain X p} (hx : x ∈ (SingComplex X).cycles p)
    {y : TChain Y q} (hy : Z2Quot.mk (TIncl ∅).rangeSub y ∈ (TRel Y ∅).cycles q) :
    Z2Quot.mk (TIncl ∅).rangeSub (ezSTChain p q x y) ∈ (TRel (X × Y) ∅).cycles (p + q) :=
  (ezSTProd X Y).mem_cycles_rel (TIncl ∅).rangeSub (TIncl ∅).rangeSub
    (fun _ q' _ _ hy' => by
      rw [tRel_empty_sub q', Submodule.mem_bot] at hy'
      rw [hy', map_zero]; exact Submodule.zero_mem _) p q hx hy

lemma ezTSChain_mem_cycles_empty (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : TChain X p} (hx : x ∈ (TComplex X).cycles p)
    {y : SingChain Y q} (hy : Z2Quot.mk (SingIncl ∅).rangeSub y ∈ (SingRel Y ∅).cycles q) :
    Z2Quot.mk (TIncl ∅).rangeSub (ezTSChain p q x y) ∈ (TRel (X × Y) ∅).cycles (p + q) :=
  (ezTSProd X Y).mem_cycles_rel (SingIncl ∅).rangeSub (TIncl ∅).rangeSub
    (fun _ q' _ _ hy' => by
      rw [singRel_empty_sub q', Submodule.mem_bot] at hy'
      rw [hy', map_zero]; exact Submodule.zero_mem _) p q hx hy

lemma ezSSHRel_mk (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) (x : SingChain X p) (hx : x ∈ (SingComplex X).cycles p)
    (hxR : Z2Quot.mk (SingIncl ∅).rangeSub x ∈ (SingRel X ∅).cycles p)
    (y : SingChain Y q) (hy : Z2Quot.mk (SingIncl B).rangeSub y ∈ (SingRel Y B).cycles q) :
    ezSSHRel p q B (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub x) hxR)
        (Z2Homology.mk (Z2Quot.mk (SingIncl B).rangeSub y) hy) =
      Z2Homology.mk (Z2Quot.mk (SingIncl ((Set.univ : Set X) ×ˢ B)).rangeSub (ezSSChain p q x y))
        (ezSSChain_mem_cycles_rel p q B hx hy) :=
  (ezSSProd X Y).mapHRel_mk _ _ _ _ _ p q x hx y hy hxR

lemma ezSTHRel_mk (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) (x : SingChain X p) (hx : x ∈ (SingComplex X).cycles p)
    (hxR : Z2Quot.mk (SingIncl ∅).rangeSub x ∈ (SingRel X ∅).cycles p)
    (y : TChain Y q) (hy : Z2Quot.mk (TIncl B).rangeSub y ∈ (TRel Y B).cycles q) :
    ezSTHRel p q B (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub x) hxR)
        (Z2Homology.mk (Z2Quot.mk (TIncl B).rangeSub y) hy) =
      Z2Homology.mk (Z2Quot.mk (TIncl ((Set.univ : Set X) ×ˢ B)).rangeSub (ezSTChain p q x y))
        (ezSTChain_mem_cycles_rel p q B hx hy) :=
  (ezSTProd X Y).mapHRel_mk _ _ _ _ _ p q x hx y hy hxR

lemma ezTSHRel_mk (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) (x : TChain X p) (hx : x ∈ (TComplex X).cycles p)
    (hxR : Z2Quot.mk (TIncl ∅).rangeSub x ∈ (TRel X ∅).cycles p)
    (y : SingChain Y q) (hy : Z2Quot.mk (SingIncl B).rangeSub y ∈ (SingRel Y B).cycles q) :
    ezTSHRel p q B (Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub x) hxR)
        (Z2Homology.mk (Z2Quot.mk (SingIncl B).rangeSub y) hy) =
      Z2Homology.mk (Z2Quot.mk (TIncl ((Set.univ : Set X) ×ˢ B)).rangeSub (ezTSChain p q x y))
        (ezTSChain_mem_cycles_rel p q B hx hy) :=
  (ezTSProd X Y).mapHRel_mk _ _ _ _ _ p q x hx y hy hxR

lemma ezSSH_mk (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : SingChain X p) (hx : x ∈ (SingComplex X).cycles p)
    (hxR : Z2Quot.mk (SingIncl ∅).rangeSub x ∈ (SingRel X ∅).cycles p)
    (y : SingChain Y q) (hy : Z2Quot.mk (SingIncl ∅).rangeSub y ∈ (SingRel Y ∅).cycles q) :
    ezSSH p q (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub x) hxR)
        (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub y) hy) =
      Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub (ezSSChain p q x y))
        (ezSSChain_mem_cycles_empty p q hx hy) :=
  (ezSSProd X Y).mapHRel_mk _ _ _ _ _ p q x hx y hy hxR

lemma ezSTH_mk (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : SingChain X p) (hx : x ∈ (SingComplex X).cycles p)
    (hxR : Z2Quot.mk (SingIncl ∅).rangeSub x ∈ (SingRel X ∅).cycles p)
    (y : TChain Y q) (hy : Z2Quot.mk (TIncl ∅).rangeSub y ∈ (TRel Y ∅).cycles q) :
    ezSTH p q (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub x) hxR)
        (Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub y) hy) =
      Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub (ezSTChain p q x y))
        (ezSTChain_mem_cycles_empty p q hx hy) :=
  (ezSTProd X Y).mapHRel_mk _ _ _ _ _ p q x hx y hy hxR

lemma ezTSH_mk (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (x : TChain X p) (hx : x ∈ (TComplex X).cycles p)
    (hxR : Z2Quot.mk (TIncl ∅).rangeSub x ∈ (TRel X ∅).cycles p)
    (y : SingChain Y q) (hy : Z2Quot.mk (SingIncl ∅).rangeSub y ∈ (SingRel Y ∅).cycles q) :
    ezTSH p q (Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub x) hxR)
        (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub y) hy) =
      Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub (ezTSChain p q x y))
        (ezTSChain_mem_cycles_empty p q hx hy) :=
  (ezTSProd X Y).mapHRel_mk _ _ _ _ _ p q x hx y hy hxR

noncomputable abbrev CounterH_H (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) : Type :=
  Z2Homology (SingRel X A) n × Z2Homology (TRel X A) n

noncomputable abbrev CounterH_map (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    CounterH_H n X A →+ CounterH_H n Y B :=
  ((SingRelMap f hf).mapH n).toAddMonoidHom.prodMap ((TRelMap f hf).mapH n).toAddMonoidHom

noncomputable abbrev CounterH_boundary (n : ℕ) {X : Type} [TopologicalSpace X] (A : Set X) :
    CounterH_H (n + 1) X A →+ CounterH_H n A ∅ :=
  (((Z2QuotProj (SingIncl ∅).rangeSub).mapH n).comp
    (Z2Connecting (SingIncl A) (SingIncl_injective A) n)).toAddMonoidHom.prodMap
  (((Z2QuotProj (TIncl ∅).rangeSub).mapH n).comp
    (Z2Connecting (TIncl A) (TIncl_injective A) n)).toAddMonoidHom

noncomputable def CounterH_mul (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] :
    CounterH_H p X ∅ →+ CounterH_H q Y ∅ →+ CounterH_H (p + q) (X × Y) ∅ where
  toFun x :=
    { toFun := fun y => (ezSSH p q x.1 y.1, ezSTH p q x.1 y.2 + ezTSH p q x.2 y.1)
      map_zero' := by
        change (ezSSH p q x.1 0, ezSTH p q x.1 0 + ezTSH p q x.2 0) = (0, 0)
        rw [map_zero, map_zero, map_zero, add_zero]
      map_add' := fun y1 y2 => by
        change (ezSSH p q x.1 (y1.1 + y2.1),
            ezSTH p q x.1 (y1.2 + y2.2) + ezTSH p q x.2 (y1.1 + y2.1)) =
          (ezSSH p q x.1 y1.1 + ezSSH p q x.1 y2.1,
            (ezSTH p q x.1 y1.2 + ezTSH p q x.2 y1.1) +
            (ezSTH p q x.1 y2.2 + ezTSH p q x.2 y2.1))
        apply Prod.ext
        · exact map_add _ _ _
        · rw [(ezSTH p q x.1).map_add, (ezTSH p q x.2).map_add]; exact add_add_add_comm _ _ _ _ }
  map_zero' := by
    apply AddMonoidHom.ext; intro y
    change (ezSSH p q 0 y.1, ezSTH p q 0 y.2 + ezTSH p q 0 y.1) = (0, 0)
    rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, add_zero]
  map_add' x1 x2 := by
    apply AddMonoidHom.ext; intro y
    change (ezSSH p q (x1.1 + x2.1) y.1,
        ezSTH p q (x1.1 + x2.1) y.2 + ezTSH p q (x1.2 + x2.2) y.1) =
      (ezSSH p q x1.1 y.1 + ezSSH p q x2.1 y.1,
        (ezSTH p q x1.1 y.2 + ezTSH p q x1.2 y.1) +
        (ezSTH p q x2.1 y.2 + ezTSH p q x2.2 y.1))
    apply Prod.ext
    · rw [map_add, LinearMap.add_apply]
    · rw [(ezSTH p q).map_add, (ezTSH p q).map_add, LinearMap.add_apply, LinearMap.add_apply]
      exact add_add_add_comm _ _ _ _

noncomputable def CounterH_mulRelRight (p q : ℕ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (B : Set Y) :
    CounterH_H p X ∅ →+ CounterH_H q Y B →+
      CounterH_H (p + q) (X × Y) ((Set.univ : Set X) ×ˢ B) where
  toFun x :=
    { toFun := fun y => (ezSSHRel p q B x.1 y.1, ezSTHRel p q B x.1 y.2 + ezTSHRel p q B x.2 y.1)
      map_zero' := by
        change (ezSSHRel p q B x.1 0, ezSTHRel p q B x.1 0 + ezTSHRel p q B x.2 0) = (0, 0)
        rw [map_zero, map_zero, map_zero, add_zero]
      map_add' := fun y1 y2 => by
        change (ezSSHRel p q B x.1 (y1.1 + y2.1),
            ezSTHRel p q B x.1 (y1.2 + y2.2) + ezTSHRel p q B x.2 (y1.1 + y2.1)) =
          (ezSSHRel p q B x.1 y1.1 + ezSSHRel p q B x.1 y2.1,
            (ezSTHRel p q B x.1 y1.2 + ezTSHRel p q B x.2 y1.1) +
            (ezSTHRel p q B x.1 y2.2 + ezTSHRel p q B x.2 y2.1))
        apply Prod.ext
        · exact map_add _ _ _
        · rw [(ezSTHRel p q B x.1).map_add, (ezTSHRel p q B x.2).map_add]
          exact add_add_add_comm _ _ _ _ }
  map_zero' := by
    apply AddMonoidHom.ext; intro y
    change (ezSSHRel p q B 0 y.1, ezSTHRel p q B 0 y.2 + ezTSHRel p q B 0 y.1) = (0, 0)
    rw [map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply,
      LinearMap.zero_apply, add_zero]
  map_add' x1 x2 := by
    apply AddMonoidHom.ext; intro y
    change (ezSSHRel p q B (x1.1 + x2.1) y.1,
        ezSTHRel p q B (x1.1 + x2.1) y.2 + ezTSHRel p q B (x1.2 + x2.2) y.1) =
      (ezSSHRel p q B x1.1 y.1 + ezSSHRel p q B x2.1 y.1,
        (ezSTHRel p q B x1.1 y.2 + ezTSHRel p q B x1.2 y.1) +
        (ezSTHRel p q B x2.1 y.2 + ezTSHRel p q B x2.2 y.1))
    apply Prod.ext
    · rw [map_add, LinearMap.add_apply]
    · rw [(ezSTHRel p q B).map_add, (ezTSHRel p q B).map_add,
        LinearMap.add_apply, LinearMap.add_apply]
      exact add_add_add_comm _ _ _ _

noncomputable abbrev CounterH_one : CounterH_H 0 PUnit ∅ :=
  (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub (Finsupp.single (ptSimp 0) 1))
    ((SingRel PUnit ∅).mem_cycles_zero _), 0)

lemma CounterH_map_mk (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B)
    (a : Z2Homology (SingRel X A) n) (b : Z2Homology (TRel X A) n) :
    CounterH_map n f hf (a, b) = ((SingRelMap f hf).mapH n a, (TRelMap f hf).mapH n b) := rfl

lemma CounterH_boundary_mk (n : ℕ) {X : Type} [TopologicalSpace X] (A : Set X)
    (a : Z2Homology (SingRel X A) (n + 1)) (b : Z2Homology (TRel X A) (n + 1)) :
    CounterH_boundary n A (a, b) =
      ((Z2QuotProj (SingIncl ∅).rangeSub).mapH n
         (Z2Connecting (SingIncl A) (SingIncl_injective A) n a),
       (Z2QuotProj (TIncl ∅).rangeSub).mapH n
         (Z2Connecting (TIncl A) (TIncl_injective A) n b)) := rfl

lemma CounterH_mul_mk (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Z2Homology (SingRel X ∅) p) (b : Z2Homology (TRel X ∅) p)
    (c : Z2Homology (SingRel Y ∅) q) (d : Z2Homology (TRel Y ∅) q) :
    CounterH_mul p q (a, b) (c, d) = (ezSSH p q a c, ezSTH p q a d + ezTSH p q b c) := rfl

lemma CounterH_mulRelRight_mk (p q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y)
    (a : Z2Homology (SingRel X ∅) p) (b : Z2Homology (TRel X ∅) p)
    (c : Z2Homology (SingRel Y B) q) (d : Z2Homology (TRel Y B) q) :
    CounterH_mulRelRight p q B (a, b) (c, d) =
      (ezSSHRel p q B a c, ezSTHRel p q B a d + ezTSHRel p q B b c) := rfl

lemma CounterH_boundary_natural (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) :
    (CounterH_map n (restrictPair f hf) (Set.mapsTo_empty _ ∅)).comp (CounterH_boundary n A) =
      (CounterH_boundary n B).comp (CounterH_map (n + 1) f hf) := by
  apply AddMonoidHom.ext; rintro ⟨a, b⟩
  simp only [AddMonoidHom.comp_apply, addMonoidHom_prodMap_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply]
  apply Prod.ext
  · have hnat := Z2Connecting_natural (SingIncl A) (SingIncl_injective A)
      (SingIncl B) (SingIncl_injective B) (SingMap (restrictPair f hf)) (SingMap f)
      (fun k c => by
        change singPush f (singPush (inclSub A) c) =
          singPush (inclSub B) (singPush (restrictPair f hf) c)
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singPush_comp, ← singPush_comp]; rfl)
      n
    have hsq : (SingRelMap (restrictPair f hf) (Set.mapsTo_empty _ ∅)).comp
        (Z2QuotProj (SingIncl ∅).rangeSub) =
        (Z2QuotProj (SingIncl ∅).rangeSub).comp (SingMap (restrictPair f hf)) :=
      Z2ChainMap.ext fun k c => rfl
    have h1 := congrArg (fun m : Z2Homology (SingComplex A) n →ₗ[ZMod 2] _ =>
        m (Z2Connecting (SingIncl A) (SingIncl_injective A) n a))
      ((Z2ChainMap.mapH_comp _ _ n).symm.trans
        ((congrArg (fun φ => φ.mapH n) hsq).trans (Z2ChainMap.mapH_comp _ _ n)))
    have h2 := congrArg (fun m : Z2Homology (SingRel _ A) (n + 1) →ₗ[ZMod 2] _ => m a) hnat
    exact h1.trans (congrArg ((Z2QuotProj _).mapH n) h2)
  · have hnat := Z2Connecting_natural (TIncl A) (TIncl_injective A)
      (TIncl B) (TIncl_injective B) (TMap (restrictPair f hf)) (TMap f)
      (fun k c => by
        change tPush f (tPush (inclSub A) c) =
          tPush (inclSub B) (tPush (restrictPair f hf) c)
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← tPush_comp, ← tPush_comp]; rfl)
      n
    have hsq : (TRelMap (restrictPair f hf) (Set.mapsTo_empty _ ∅)).comp
        (Z2QuotProj (TIncl ∅).rangeSub) =
        (Z2QuotProj (TIncl ∅).rangeSub).comp (TMap (restrictPair f hf)) :=
      Z2ChainMap.ext fun k c => rfl
    have h1 := congrArg (fun m : Z2Homology (TComplex A) n →ₗ[ZMod 2] _ =>
        m (Z2Connecting (TIncl A) (TIncl_injective A) n b))
      ((Z2ChainMap.mapH_comp _ _ n).symm.trans
        ((congrArg (fun φ => φ.mapH n) hsq).trans (Z2ChainMap.mapH_comp _ _ n)))
    have h2 := congrArg (fun m : Z2Homology (TRel _ A) (n + 1) →ₗ[ZMod 2] _ => m b) hnat
    exact h1.trans (congrArg ((Z2QuotProj _).mapH n) h2)

lemma CounterH_exact_at_X (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X)
    (x : CounterH_H n X ∅) :
    CounterH_map n (ContinuousMap.id X) (Set.mapsTo_empty _ A) x = 0 ↔
      ∃ a : CounterH_H n A ∅, CounterH_map n (inclSub A) (Set.mapsTo_empty _ ∅) a = x := by
  rcases x with ⟨xS, xT⟩
  have hS_eq : SingRelMap (ContinuousMap.id X) (Set.mapsTo_empty _ A) =
      (Z2ChainMap.id (SingComplex X)).mapQuot
        (fun k c hc => by rw [singRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) :=
    Z2ChainMap.ext fun k q => by
      rcases Z2Quot.mk_surjective _ k q with ⟨c, rfl⟩
      change Z2Quot.mk _ (singPush (ContinuousMap.id X) c) = Z2Quot.mk _ c
      rw [singPush_id]; rfl
  have hT_eq : TRelMap (ContinuousMap.id X) (Set.mapsTo_empty _ A) =
      (Z2ChainMap.id (TComplex X)).mapQuot
        (fun k c hc => by rw [tRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) :=
    Z2ChainMap.ext fun k q => by
      rcases Z2Quot.mk_surjective _ k q with ⟨c, rfl⟩
      change Z2Quot.mk _ (tPush (ContinuousMap.id X) c) = Z2Quot.mk _ c
      rw [tPush_id]; rfl
  have hSi : SingRelMap (inclSub A) (Set.mapsTo_empty _ ∅) =
      (SingIncl A).mapQuot
        (fun k c hc => by rw [singRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) :=
    Z2ChainMap.ext fun k q => by rcases Z2Quot.mk_surjective _ k q with ⟨c, rfl⟩; rfl
  have hTi : TRelMap (inclSub A) (Set.mapsTo_empty _ ∅) =
      (TIncl A).mapQuot
        (fun k c hc => by rw [tRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) :=
    Z2ChainMap.ext fun k q => by rcases Z2Quot.mk_surjective _ k q with ⟨c, rfl⟩; rfl
  have hS := Z2LES_relEmpty_exact_at_X (SingIncl A) (SingIncl_injective A)
    (SingIncl ∅).rangeSub singRel_empty_sub (SingIncl ∅).rangeSub singRel_empty_sub
    (fun k c hc => by rw [singRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp)
    (fun k c hc => by rw [singRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) n xS
  have hT := Z2LES_relEmpty_exact_at_X (TIncl A) (TIncl_injective A)
    (TIncl ∅).rangeSub tRel_empty_sub (TIncl ∅).rangeSub tRel_empty_sub
    (fun k c hc => by rw [tRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp)
    (fun k c hc => by rw [tRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) n xT
  simp only [addMonoidHom_prodMap_apply, Prod.mk_eq_zero, Prod.mk.injEq,
    LinearMap.toAddMonoidHom_coe, hS_eq, hT_eq, hSi, hTi, hS, hT]
  constructor
  · rintro ⟨⟨aS, haS⟩, ⟨aT, haT⟩⟩; exact ⟨(aS, aT), haS, haT⟩
  · rintro ⟨⟨aS, aT⟩, haS, haT⟩; exact ⟨⟨aS, haS⟩, ⟨aT, haT⟩⟩

lemma CounterH_exact_at_XA (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X)
    (x : CounterH_H (n + 1) X A) :
    CounterH_boundary n A x = 0 ↔
      ∃ y : CounterH_H (n + 1) X ∅,
        CounterH_map (n + 1) (ContinuousMap.id X) (Set.mapsTo_empty _ A) y = x := by
  rcases x with ⟨xS, xT⟩
  have hS_eq : SingRelMap (ContinuousMap.id X) (Set.mapsTo_empty _ A) =
      (Z2ChainMap.id (SingComplex X)).mapQuot
        (fun k c hc => by rw [singRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) :=
    Z2ChainMap.ext fun k q => by
      rcases Z2Quot.mk_surjective _ k q with ⟨c, rfl⟩
      change Z2Quot.mk _ (singPush (ContinuousMap.id X) c) = Z2Quot.mk _ c
      rw [singPush_id]; rfl
  have hT_eq : TRelMap (ContinuousMap.id X) (Set.mapsTo_empty _ A) =
      (Z2ChainMap.id (TComplex X)).mapQuot
        (fun k c hc => by rw [tRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) :=
    Z2ChainMap.ext fun k q => by
      rcases Z2Quot.mk_surjective _ k q with ⟨c, rfl⟩
      change Z2Quot.mk _ (tPush (ContinuousMap.id X) c) = Z2Quot.mk _ c
      rw [tPush_id]; rfl
  have hS := Z2LES_relEmpty_exact_at_XA (SingIncl A) (SingIncl_injective A)
    (SingIncl ∅).rangeSub singRel_empty_sub (SingIncl ∅).rangeSub singRel_empty_sub
    (fun k c hc => by rw [singRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) n xS
  have hT := Z2LES_relEmpty_exact_at_XA (TIncl A) (TIncl_injective A)
    (TIncl ∅).rangeSub tRel_empty_sub (TIncl ∅).rangeSub tRel_empty_sub
    (fun k c hc => by rw [tRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) n xT
  simp only [addMonoidHom_prodMap_apply, Prod.mk_eq_zero, Prod.mk.injEq,
    LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, hS_eq, hT_eq, hS, hT]
  constructor
  · rintro ⟨⟨yS, hyS⟩, ⟨yT, hyT⟩⟩; exact ⟨(yS, yT), hyS, hyT⟩
  · rintro ⟨⟨yS, yT⟩, hyS, hyT⟩; exact ⟨⟨yS, hyS⟩, ⟨yT, hyT⟩⟩

lemma CounterH_surj_at_XA_zero (X : Type) [TopologicalSpace X] (A : Set X) (x : CounterH_H 0 X A) :
    ∃ y : CounterH_H 0 X ∅, CounterH_map 0 (ContinuousMap.id X) (Set.mapsTo_empty _ A) y = x := by
  rcases x with ⟨xS, xT⟩
  have hS_eq : SingRelMap (ContinuousMap.id X) (Set.mapsTo_empty _ A) =
      (Z2ChainMap.id (SingComplex X)).mapQuot
        (fun k c hc => by rw [singRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) :=
    Z2ChainMap.ext fun k q => by
      rcases Z2Quot.mk_surjective _ k q with ⟨c, rfl⟩
      change Z2Quot.mk _ (singPush (ContinuousMap.id X) c) = Z2Quot.mk _ c
      rw [singPush_id]; rfl
  have hT_eq : TRelMap (ContinuousMap.id X) (Set.mapsTo_empty _ A) =
      (Z2ChainMap.id (TComplex X)).mapQuot
        (fun k c hc => by rw [tRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) :=
    Z2ChainMap.ext fun k q => by
      rcases Z2Quot.mk_surjective _ k q with ⟨c, rfl⟩
      change Z2Quot.mk _ (tPush (ContinuousMap.id X) c) = Z2Quot.mk _ c
      rw [tPush_id]; rfl
  obtain ⟨yS, hyS⟩ := Z2LES_relEmpty_surj_zero (SingIncl A) (SingIncl ∅).rangeSub
    (fun k c hc => by rw [singRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) xS
  obtain ⟨yT, hyT⟩ := Z2LES_relEmpty_surj_zero (TIncl A) (TIncl ∅).rangeSub
    (fun k c hc => by rw [tRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) xT
  refine ⟨(yS, yT), ?_⟩
  simp only [addMonoidHom_prodMap_apply, LinearMap.toAddMonoidHom_coe,
    hS_eq, hT_eq, hyS, hyT]

lemma CounterH_exact_at_A (n : ℕ) (X : Type) [TopologicalSpace X] (A : Set X)
    (a : CounterH_H n A ∅) :
    CounterH_map n (inclSub A) (Set.mapsTo_empty _ ∅) a = 0 ↔
      ∃ x : CounterH_H (n + 1) X A, CounterH_boundary n A x = a := by
  rcases a with ⟨aS, aT⟩
  have hSi : SingRelMap (inclSub A) (Set.mapsTo_empty _ ∅) =
      (SingIncl A).mapQuot
        (fun k c hc => by rw [singRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) :=
    Z2ChainMap.ext fun k q => by rcases Z2Quot.mk_surjective _ k q with ⟨c, rfl⟩; rfl
  have hTi : TRelMap (inclSub A) (Set.mapsTo_empty _ ∅) =
      (TIncl A).mapQuot
        (fun k c hc => by rw [tRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) :=
    Z2ChainMap.ext fun k q => by rcases Z2Quot.mk_surjective _ k q with ⟨c, rfl⟩; rfl
  have hS := Z2LES_relEmpty_exact_at_A (SingIncl A) (SingIncl_injective A)
    (SingIncl ∅).rangeSub singRel_empty_sub (SingIncl ∅).rangeSub singRel_empty_sub
    (fun k c hc => by rw [singRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) n aS
  have hT := Z2LES_relEmpty_exact_at_A (TIncl A) (TIncl_injective A)
    (TIncl ∅).rangeSub tRel_empty_sub (TIncl ∅).rangeSub tRel_empty_sub
    (fun k c hc => by rw [tRel_empty_sub k, Submodule.mem_bot] at hc; rw [hc]; simp) n aT
  simp only [addMonoidHom_prodMap_apply, Prod.mk_eq_zero, Prod.mk.injEq,
    LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply, hSi, hTi, hS, hT]
  constructor
  · rintro ⟨⟨zS, hzS⟩, ⟨zT, hzT⟩⟩; exact ⟨(zS, zT), hzS, hzT⟩
  · rintro ⟨⟨zS, zT⟩, hzS, hzT⟩; exact ⟨⟨zS, hzS⟩, ⟨zT, hzT⟩⟩

lemma CounterH_mulRelRight_comp (p q : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) (x : CounterH_H p X ∅) (y : CounterH_H q Y ∅) :
    CounterH_mulRelRight p q B x
        (CounterH_map q (ContinuousMap.id Y) (Set.mapsTo_empty _ B) y) =
      CounterH_map (p + q) (ContinuousMap.id (X × Y))
        (Set.mapsTo_empty _ ((Set.univ : Set X) ×ˢ B)) (CounterH_mul p q x y) := by
  rcases x with ⟨xS, xT⟩; rcases y with ⟨yS, yT⟩
  obtain ⟨xSc, hxSc, hxSq, rfl⟩ := singRel_empty_surj p xS
  obtain ⟨xTc, hxTc, hxTq, rfl⟩ := tRel_empty_surj p xT
  obtain ⟨ySc, hySc, hySq, rfl⟩ := singRel_empty_surj q yS
  obtain ⟨yTc, hyTc, hyTq, rfl⟩ := tRel_empty_surj q yT
  rw [CounterH_map_mk, CounterH_mulRelRight_mk, CounterH_mul_mk, CounterH_map_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [SingRelMap_mapH_mk, ezSSH_mk p q xSc hxSc hxSq ySc hySq, SingRelMap_mapH_mk,
      ezSSHRel_mk p q B xSc hxSc hxSq (singPush (ContinuousMap.id Y) ySc) _]
    congr 1; congr 1; rw [singPush_id, singPush_id]; rfl
  · rw [map_add, SingRelMap_mapH_mk, TRelMap_mapH_mk,
      ezSTH_mk p q xSc hxSc hxSq yTc hyTq, ezTSH_mk p q xTc hxTc hxTq ySc hySq,
      TRelMap_mapH_mk, TRelMap_mapH_mk,
      ezSTHRel_mk p q B xSc hxSc hxSq (tPush (ContinuousMap.id Y) yTc) _,
      ezTSHRel_mk p q B xTc hxTc hxTq (singPush (ContinuousMap.id Y) ySc) _]
    congr 1
    · congr 1; congr 1; rw [tPush_id, tPush_id]; rfl
    · congr 1; congr 1; rw [singPush_id, tPush_id]; rfl

lemma CounterH_mul_natural (p q : ℕ) {X X' Y Y' : Type} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y']
    (f : C(X, X')) (g : C(Y, Y')) (x : CounterH_H p X ∅) (y : CounterH_H q Y ∅) :
    CounterH_map (p + q) (f.prodMap g) (Set.mapsTo_empty _ ∅) (CounterH_mul p q x y) =
      CounterH_mul p q (CounterH_map p f (Set.mapsTo_empty _ ∅) x)
        (CounterH_map q g (Set.mapsTo_empty _ ∅) y) := by
  rcases x with ⟨xS, xT⟩; rcases y with ⟨yS, yT⟩
  obtain ⟨xSc, hxSc, hxSq, rfl⟩ := singRel_empty_surj p xS
  obtain ⟨xTc, hxTc, hxTq, rfl⟩ := tRel_empty_surj p xT
  obtain ⟨ySc, hySc, hySq, rfl⟩ := singRel_empty_surj q yS
  obtain ⟨yTc, hyTc, hyTq, rfl⟩ := tRel_empty_surj q yT
  have hfxS : singPush f xSc ∈ (SingComplex X').cycles p := (SingMap f).map_mem_cycles p hxSc
  have hfxT : tPush f xTc ∈ (TComplex X').cycles p := (TMap f).map_mem_cycles p hxTc
  rw [CounterH_mul_mk, CounterH_map_mk, CounterH_map_mk, CounterH_map_mk, CounterH_mul_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [ezSSH_mk p q xSc hxSc hxSq ySc hySq, SingRelMap_mapH_mk, SingRelMap_mapH_mk,
      SingRelMap_mapH_mk, ezSSH_mk p q (singPush f xSc) hfxS _ (singPush g ySc) _]
    congr 1; congr 1; exact ezSSChain_natural p q f g xSc ySc
  · rw [map_add, ezSTH_mk p q xSc hxSc hxSq yTc hyTq, ezTSH_mk p q xTc hxTc hxTq ySc hySq,
      TRelMap_mapH_mk, TRelMap_mapH_mk, SingRelMap_mapH_mk, TRelMap_mapH_mk,
      SingRelMap_mapH_mk, TRelMap_mapH_mk,
      ezSTH_mk p q (singPush f xSc) hfxS _ (tPush g yTc) _,
      ezTSH_mk p q (tPush f xTc) hfxT _ (singPush g ySc) _]
    congr 1
    · congr 1; congr 1; exact ezSTChain_natural p q f g xSc yTc
    · congr 1; congr 1; exact ezTSChain_natural p q f g xTc ySc

lemma CounterH_mulRelRight_natural (p q : ℕ) {X X' Y Y' : Type} [TopologicalSpace X]
    [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y'] {B : Set Y} {B' : Set Y'}
    (f : C(X, X')) (g : C(Y, Y')) (hg : Set.MapsTo g B B')
    (x : CounterH_H p X ∅) (y : CounterH_H q Y B) :
    CounterH_map (p + q) (f.prodMap g) (Set.MapsTo.prodMap (Set.mapsTo_univ f Set.univ) hg)
        (CounterH_mulRelRight p q B x y) =
      CounterH_mulRelRight p q B' (CounterH_map p f (Set.mapsTo_empty _ ∅) x)
        (CounterH_map q g hg y) := by
  rcases x with ⟨xS, xT⟩; rcases y with ⟨yS, yT⟩
  obtain ⟨xSc, hxSc, hxSq, rfl⟩ := singRel_empty_surj p xS
  obtain ⟨xTc, hxTc, hxTq, rfl⟩ := tRel_empty_surj p xT
  rcases Z2Homology.mk_surjective _ q yS with ⟨ySq, hySq, rfl⟩
  rcases Z2Quot.mk_surjective (SingIncl B).rangeSub q ySq with ⟨ySc, rfl⟩
  rcases Z2Homology.mk_surjective _ q yT with ⟨yTq, hyTq, rfl⟩
  rcases Z2Quot.mk_surjective (TIncl B).rangeSub q yTq with ⟨yTc, rfl⟩
  have hfxS : singPush f xSc ∈ (SingComplex X').cycles p := (SingMap f).map_mem_cycles p hxSc
  have hfxT : tPush f xTc ∈ (TComplex X').cycles p := (TMap f).map_mem_cycles p hxTc
  have hfg : Set.MapsTo (f.prodMap g) ((Set.univ : Set X) ×ˢ B) ((Set.univ : Set X') ×ˢ B') :=
    Set.MapsTo.prodMap (Set.mapsTo_univ f Set.univ) hg
  change CounterH_map (p + q) (f.prodMap g) hfg (CounterH_mulRelRight p q B _ _) = _
  rw [CounterH_mulRelRight_mk, CounterH_map_mk, CounterH_map_mk, CounterH_map_mk,
    CounterH_mulRelRight_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [ezSSHRel_mk p q B xSc hxSc hxSq ySc hySq, SingRelMap_mapH_mk, SingRelMap_mapH_mk,
      SingRelMap_mapH_mk, ezSSHRel_mk p q B' (singPush f xSc) hfxS _ (singPush g ySc) _]
    congr 1; congr 1; exact ezSSChain_natural p q f g xSc ySc
  · rw [map_add, ezSTHRel_mk p q B xSc hxSc hxSq yTc hyTq,
      ezTSHRel_mk p q B xTc hxTc hxTq ySc hySq,
      TRelMap_mapH_mk, TRelMap_mapH_mk, SingRelMap_mapH_mk, TRelMap_mapH_mk,
      SingRelMap_mapH_mk, TRelMap_mapH_mk,
      ezSTHRel_mk p q B' (singPush f xSc) hfxS _ (tPush g yTc) _,
      ezTSHRel_mk p q B' (tPush f xTc) hfxT _ (singPush g ySc) _]
    congr 1
    · congr 1; congr 1; exact ezSTChain_natural p q f g xSc yTc
    · congr 1; congr 1; exact ezTSChain_natural p q f g xTc ySc

lemma CounterH_boundary_mulRelRight (p q : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (B : Set Y) (x : CounterH_H p X ∅) (y : CounterH_H (q + 1) Y B) :
    CounterH_boundary (p + q) ((Set.univ : Set X) ×ˢ B) (CounterH_mulRelRight p (q + 1) B x y) =
      ((-1 : ℤ) ^ p) •
        CounterH_map (p + q) (prodSubRight B) (Set.mapsTo_empty _ ∅)
          (CounterH_mul p q x (CounterH_boundary q B y)) := by
  rcases x with ⟨xS, xT⟩; rcases y with ⟨yS, yT⟩
  have hsign : ∀ z : CounterH_H (p + q) ↥((Set.univ : Set X) ×ˢ B) ∅,
      ((-1 : ℤ) ^ p) • z = z := fun ⟨a, b⟩ =>
    Prod.ext (zmod2_neg_one_pow_zsmul p a) (zmod2_neg_one_pow_zsmul p b)
  rw [hsign]
  obtain ⟨xSc, hxSc, hxSq, rfl⟩ := singRel_empty_surj p xS
  obtain ⟨xTc, hxTc, hxTq, rfl⟩ := tRel_empty_surj p xT
  rcases Z2Homology.mk_surjective _ (q + 1) yS with ⟨ySq, hySq, rfl⟩
  rcases Z2Quot.mk_surjective (SingIncl B).rangeSub (q + 1) ySq with ⟨ySc, rfl⟩
  rcases Z2Homology.mk_surjective _ (q + 1) yT with ⟨yTq, hyTq, rfl⟩
  rcases Z2Quot.mk_surjective (TIncl B).rangeSub (q + 1) yTq with ⟨yTc, rfl⟩
  have hdyS : singD q ySc ∈ (SingIncl B).rangeSub.sub q := by
    have hz : (SingRel Y B).d q (Z2Quot.mk (SingIncl B).rangeSub ySc) = 0 := hySq
    rwa [Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz
  rcases hdyS with ⟨bSc, hbSc⟩
  have hbSc_cyc : bSc ∈ (SingComplex B).cycles q :=
    Z2Connecting_cycle_aux (SingIncl B) (SingIncl_injective B) q ySc bSc hbSc
  have hdyT : tD q yTc ∈ (TIncl B).rangeSub.sub q := by
    have hz : (TRel Y B).d q (Z2Quot.mk (TIncl B).rangeSub yTc) = 0 := hyTq
    rwa [Z2Quot.d_mk, Z2Quot.mk_eq_zero_iff] at hz
  rcases hdyT with ⟨bTc, hbTc⟩
  have hbTc_cyc : bTc ∈ (TComplex B).cycles q :=
    Z2Connecting_cycle_aux (TIncl B) (TIncl_injective B) q yTc bTc hbTc
  have hsubR : (inclSub ((Set.univ : Set X) ×ˢ B)).comp (prodSubRight B) =
      (ContinuousMap.id X).prodMap (inclSub B) := by
    apply ContinuousMap.ext; intro u; rfl
  rw [CounterH_mulRelRight_mk, CounterH_boundary_mk, CounterH_boundary_mk, CounterH_mul_mk,
    CounterH_map_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [ezSSHRel_mk p (q + 1) B xSc hxSc hxSq ySc hySq,
      Z2Connecting_spec (SingIncl B) (SingIncl_injective B) q ySc bSc hbSc hySq hbSc_cyc,
      Z2QuotProj_mapH_mk, ezSSH_mk p q xSc hxSc hxSq bSc _, SingRelMap_mapH_mk]
    have hW_eq : (SingIncl ((Set.univ : Set X) ×ˢ B)).f (p + q)
          (singPush (prodSubRight B) (ezSSChain p q xSc bSc)) =
        singD (p + q) (ezSSChain p (q + 1) xSc ySc) := by
      change singPush (inclSub _) (singPush (prodSubRight B) (ezSSChain p q xSc bSc)) = _
      rw [← LinearMap.comp_apply, ← singPush_comp, hsubR, ezSSChain_natural, singPush_id]
      change ezSSChain p q xSc ((SingIncl B).f q bSc) = _
      rw [hbSc]; exact ((ezSSProd X Y).d_of_left_cycle p q hxSc ySc).symm
    have hW_cyc : singPush (prodSubRight B) (ezSSChain p q xSc bSc) ∈
        (SingComplex ↥((Set.univ : Set X) ×ˢ B)).cycles (p + q) :=
      Z2Connecting_cycle_aux (SingIncl _) (SingIncl_injective _) (p + q) _ _ hW_eq
    rw [Z2Connecting_spec (SingIncl _) (SingIncl_injective _) (p + q) _ _ hW_eq _ hW_cyc,
      Z2QuotProj_mapH_mk]
  · rw [map_add, map_add, map_add,
      ezSTHRel_mk p (q + 1) B xSc hxSc hxSq yTc hyTq,
      ezTSHRel_mk p (q + 1) B xTc hxTc hxTq ySc hySq,
      Z2Connecting_spec (TIncl B) (TIncl_injective B) q yTc bTc hbTc hyTq hbTc_cyc,
      Z2Connecting_spec (SingIncl B) (SingIncl_injective B) q ySc bSc hbSc hySq hbSc_cyc,
      Z2QuotProj_mapH_mk, Z2QuotProj_mapH_mk,
      ezSTH_mk p q xSc hxSc hxSq bTc _, ezTSH_mk p q xTc hxTc hxTq bSc _,
      TRelMap_mapH_mk, TRelMap_mapH_mk]
    congr 1
    · have hW_eq : (TIncl ((Set.univ : Set X) ×ˢ B)).f (p + q)
            (tPush (prodSubRight B) (ezSTChain p q xSc bTc)) =
          tD (p + q) (ezSTChain p (q + 1) xSc yTc) := by
        change tPush (inclSub _) (tPush (prodSubRight B) (ezSTChain p q xSc bTc)) = _
        rw [← LinearMap.comp_apply, ← tPush_comp, hsubR, ezSTChain_natural, singPush_id]
        change ezSTChain p q xSc ((TIncl B).f q bTc) = _
        rw [hbTc]; exact ((ezSTProd X Y).d_of_left_cycle p q hxSc yTc).symm
      have hW_cyc := Z2Connecting_cycle_aux (TIncl _) (TIncl_injective _) (p + q) _ _ hW_eq
      rw [Z2Connecting_spec (TIncl _) (TIncl_injective _) (p + q) _ _ hW_eq _ hW_cyc,
        Z2QuotProj_mapH_mk]
    · have hW_eq : (TIncl ((Set.univ : Set X) ×ˢ B)).f (p + q)
            (tPush (prodSubRight B) (ezTSChain p q xTc bSc)) =
          tD (p + q) (ezTSChain p (q + 1) xTc ySc) := by
        change tPush (inclSub _) (tPush (prodSubRight B) (ezTSChain p q xTc bSc)) = _
        rw [← LinearMap.comp_apply, ← tPush_comp, hsubR, ezTSChain_natural, tPush_id]
        change ezTSChain p q xTc ((SingIncl B).f q bSc) = _
        rw [hbSc]; exact ((ezTSProd X Y).d_of_left_cycle p q hxTc ySc).symm
      have hW_cyc := Z2Connecting_cycle_aux (TIncl _) (TIncl_injective _) (p + q) _ _ hW_eq
      rw [Z2Connecting_spec (TIncl _) (TIncl_injective _) (p + q) _ _ hW_eq _ hW_cyc,
        Z2QuotProj_mapH_mk]

lemma CounterH_mul_assoc_SST (p q r : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z]
    (xSc : SingChain X p) (hxSc : xSc ∈ (SingComplex X).cycles p)
    (hxSq : Z2Quot.mk (SingIncl ∅).rangeSub xSc ∈ (SingRel X ∅).cycles p)
    (ySc : SingChain Y q) (hySc : ySc ∈ (SingComplex Y).cycles q)
    (hySq : Z2Quot.mk (SingIncl ∅).rangeSub ySc ∈ (SingRel Y ∅).cycles q)
    (zTc : TChain Z r) (hzTq : Z2Quot.mk (TIncl ∅).rangeSub zTc ∈ (TRel Z ∅).cycles r) :
    ((add_assoc p q r) ▸ (TRelMap (prodAssocMap X Y Z) (Set.mapsTo_empty _ ∅)).mapH ((p + q) + r)
        (ezSTH (p + q) r
          (ezSSH p q (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub xSc) hxSq)
            (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub ySc) hySq))
          (Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub zTc) hzTq)) :
        Z2Homology (TRel (X × (Y × Z)) ∅) (p + (q + r))) =
      ezSTH p (q + r) (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub xSc) hxSq)
        (ezSTH q r (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub ySc) hySq)
          (Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub zTc) hzTq)) := by
  have hxyS : ezSSChain p q xSc ySc ∈ (SingComplex (X × Y)).cycles (p + q) :=
    (ezSSProd X Y).mem_cycles p q hxSc hySc
  rw [ezSSH_mk p q xSc hxSc hxSq ySc hySq,
    ezSTH_mk (p + q) r (ezSSChain p q xSc ySc) hxyS _ zTc hzTq,
    ezSTH_mk q r ySc hySc hySq zTc hzTq,
    ezSTH_mk p (q + r) xSc hxSc hxSq (ezSTChain q r ySc zTc) _,
    TRelMap_mapH_mk]
  refine z2Homology_eqRec_mk (add_assoc p q r) _ _ _ _ ?_
  refine z2Quot_eqRec_mk _ (add_assoc p q r) _ _ ?_
  rw [ezSST_assoc, tChain_eqRec_symm_eqRec (add_assoc p q r).symm]

lemma CounterH_mul_assoc_STS (p q r : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z]
    (xSc : SingChain X p) (hxSc : xSc ∈ (SingComplex X).cycles p)
    (hxSq : Z2Quot.mk (SingIncl ∅).rangeSub xSc ∈ (SingRel X ∅).cycles p)
    (yTc : TChain Y q) (hyTc : yTc ∈ (TComplex Y).cycles q)
    (hyTq : Z2Quot.mk (TIncl ∅).rangeSub yTc ∈ (TRel Y ∅).cycles q)
    (zSc : SingChain Z r) (hzSq : Z2Quot.mk (SingIncl ∅).rangeSub zSc ∈ (SingRel Z ∅).cycles r) :
    ((add_assoc p q r) ▸ (TRelMap (prodAssocMap X Y Z) (Set.mapsTo_empty _ ∅)).mapH ((p + q) + r)
        (ezTSH (p + q) r
          (ezSTH p q (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub xSc) hxSq)
            (Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub yTc) hyTq))
          (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub zSc) hzSq)) :
        Z2Homology (TRel (X × (Y × Z)) ∅) (p + (q + r))) =
      ezSTH p (q + r) (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub xSc) hxSq)
        (ezTSH q r (Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub yTc) hyTq)
          (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub zSc) hzSq)) := by
  have hxyST : ezSTChain p q xSc yTc ∈ (TComplex (X × Y)).cycles (p + q) :=
    (ezSTProd X Y).mem_cycles p q hxSc hyTc
  rw [ezSTH_mk p q xSc hxSc hxSq yTc hyTq,
    ezTSH_mk (p + q) r (ezSTChain p q xSc yTc) hxyST _ zSc hzSq,
    ezTSH_mk q r yTc hyTc hyTq zSc hzSq,
    ezSTH_mk p (q + r) xSc hxSc hxSq (ezTSChain q r yTc zSc) _,
    TRelMap_mapH_mk]
  refine z2Homology_eqRec_mk (add_assoc p q r) _ _ _ _ ?_
  refine z2Quot_eqRec_mk _ (add_assoc p q r) _ _ ?_
  rw [ezSTS_assoc, tChain_eqRec_symm_eqRec (add_assoc p q r).symm]

lemma CounterH_mul_assoc_TSS (p q r : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z]
    (xTc : TChain X p) (hxTc : xTc ∈ (TComplex X).cycles p)
    (hxTq : Z2Quot.mk (TIncl ∅).rangeSub xTc ∈ (TRel X ∅).cycles p)
    (ySc : SingChain Y q) (hySc : ySc ∈ (SingComplex Y).cycles q)
    (hySq : Z2Quot.mk (SingIncl ∅).rangeSub ySc ∈ (SingRel Y ∅).cycles q)
    (zSc : SingChain Z r) (hzSq : Z2Quot.mk (SingIncl ∅).rangeSub zSc ∈ (SingRel Z ∅).cycles r) :
    ((add_assoc p q r) ▸ (TRelMap (prodAssocMap X Y Z) (Set.mapsTo_empty _ ∅)).mapH ((p + q) + r)
        (ezTSH (p + q) r
          (ezTSH p q (Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub xTc) hxTq)
            (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub ySc) hySq))
          (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub zSc) hzSq)) :
        Z2Homology (TRel (X × (Y × Z)) ∅) (p + (q + r))) =
      ezTSH p (q + r) (Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub xTc) hxTq)
        (ezSSH q r (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub ySc) hySq)
          (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub zSc) hzSq)) := by
  have hxyTS : ezTSChain p q xTc ySc ∈ (TComplex (X × Y)).cycles (p + q) :=
    (ezTSProd X Y).mem_cycles p q hxTc hySc
  rw [ezTSH_mk p q xTc hxTc hxTq ySc hySq,
    ezTSH_mk (p + q) r (ezTSChain p q xTc ySc) hxyTS _ zSc hzSq,
    ezSSH_mk q r ySc hySc hySq zSc hzSq,
    ezTSH_mk p (q + r) xTc hxTc hxTq (ezSSChain q r ySc zSc) _,
    TRelMap_mapH_mk]
  refine z2Homology_eqRec_mk (add_assoc p q r) _ _ _ _ ?_
  refine z2Quot_eqRec_mk _ (add_assoc p q r) _ _ ?_
  rw [ezTSS_assoc, tChain_eqRec_symm_eqRec (add_assoc p q r).symm]

lemma CounterH_mul_assoc (p q r : ℕ) (X Y Z : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (x : CounterH_H p X ∅) (y : CounterH_H q Y ∅) (z : CounterH_H r Z ∅) :
    DirectSum.map (fun n => CounterH_map n (prodAssocMap X Y Z) (Set.mapsTo_empty _ ∅))
        (DirectSum.of (fun n => CounterH_H n ((X × Y) × Z) ∅) ((p + q) + r)
          (CounterH_mul (p + q) r (CounterH_mul p q x y) z)) =
      DirectSum.of (fun n => CounterH_H n (X × (Y × Z)) ∅) (p + (q + r))
        (CounterH_mul p (q + r) x (CounterH_mul q r y z)) := by
  rcases x with ⟨xS, xT⟩; rcases y with ⟨yS, yT⟩; rcases z with ⟨zS, zT⟩
  obtain ⟨xSc, hxSc, hxSq, rfl⟩ := singRel_empty_surj p xS
  obtain ⟨xTc, hxTc, hxTq, rfl⟩ := tRel_empty_surj p xT
  obtain ⟨ySc, hySc, hySq, rfl⟩ := singRel_empty_surj q yS
  obtain ⟨yTc, hyTc, hyTq, rfl⟩ := tRel_empty_surj q yT
  obtain ⟨zSc, hzSc, hzSq, rfl⟩ := singRel_empty_surj r zS
  obtain ⟨zTc, hzTc, hzTq, rfl⟩ := tRel_empty_surj r zT
  rw [DirectSum.map_of, CounterH_mul_mk, CounterH_mul_mk, CounterH_map_mk,
    CounterH_mul_mk, CounterH_mul_mk]
  refine directSum_of_eq_of_eq (add_assoc p q r) _ _ ?_
  have hprod : ∀ {F G : ℕ → Type} {m m' : ℕ} (h : m = m') (a : F m) (b : G m)
      (a' : F m') (b' : G m'), (h ▸ a = a') → (h ▸ b = b') →
      (h ▸ (a, b) : F m' × G m') = (a', b') := by
    intro F G m m' h a b a' b' ha hb; subst h; subst ha; subst hb; rfl
  apply hprod
  · have hxyS_cyc : ezSSChain p q xSc ySc ∈ (SingComplex (X × Y)).cycles (p + q) :=
      (ezSSProd X Y).mem_cycles p q hxSc hySc
    rw [ezSSH_mk p q xSc hxSc hxSq ySc hySq,
      ezSSH_mk (p + q) r (ezSSChain p q xSc ySc) hxyS_cyc _ zSc hzSq,
      ezSSH_mk q r ySc hySc hySq zSc hzSq,
      ezSSH_mk p (q + r) xSc hxSc hxSq (ezSSChain q r ySc zSc) _,
      SingRelMap_mapH_mk]
    refine z2Homology_eqRec_mk (add_assoc p q r) _ _ _ _ ?_
    refine z2Quot_eqRec_mk _ (add_assoc p q r) _ _ ?_
    rw [ezSSChain_assoc, singChain_eqRec_symm_eqRec (add_assoc p q r).symm]
  · simp only [map_add, LinearMap.add_apply]
    have hadd_rec : ∀ {m m' : ℕ} (h : m = m')
        (a b : Z2Homology (TRel (X × (Y × Z)) ∅) m),
        (h ▸ (a + b) : Z2Homology (TRel (X × (Y × Z)) ∅) m') = (h ▸ a) + (h ▸ b) := by
      intro m m' h a b; subst h; rfl
    rw [hadd_rec, hadd_rec,
      CounterH_mul_assoc_SST p q r xSc hxSc hxSq ySc hySc hySq zTc hzTq,
      CounterH_mul_assoc_STS p q r xSc hxSc hxSq yTc hyTc hyTq zSc hzSq,
      CounterH_mul_assoc_TSS p q r xTc hxTc hxTq ySc hySc hySq zSc hzSq]
    exact (add_assoc _ _ _).symm

lemma CounterH_one_mul (q : ℕ) (Y : Type) [TopologicalSpace Y] (y : CounterH_H q Y ∅) :
    DirectSum.map (fun n => CounterH_map n (prodPUnitLeft Y) (Set.mapsTo_empty _ ∅))
        (DirectSum.of (fun n => CounterH_H n (PUnit × Y) ∅) (0 + q)
          (CounterH_mul 0 q CounterH_one y)) =
      DirectSum.of (fun n => CounterH_H n Y ∅) q y := by
  rcases y with ⟨yS, yT⟩
  obtain ⟨ySc, hySc, hySq, rfl⟩ := singRel_empty_surj q yS
  obtain ⟨yTc, hyTc, hyTq, rfl⟩ := tRel_empty_surj q yT
  rw [DirectSum.map_of, CounterH_one, CounterH_mul_mk, CounterH_map_mk]
  refine directSum_of_eq_of_eq (zero_add q) _ _ ?_
  have hprod : ∀ {F G : ℕ → Type} {m m' : ℕ} (h : m = m') (a : F m) (b : G m)
      (a' : F m') (b' : G m'), (h ▸ a = a') → (h ▸ b = b') →
      (h ▸ (a, b) : F m' × G m') = (a', b') := by
    intro F G m m' h a b a' b' ha hb; subst h; subst ha; subst hb; rfl
  apply hprod
  · rw [ezSSH_mk 0 q (Finsupp.single (ptSimp 0) 1) ((SingComplex PUnit).mem_cycles_zero _) _
        ySc hySq, SingRelMap_mapH_mk]
    refine z2Homology_eqRec_mk (zero_add q) _ _ _ _ ?_
    refine z2Quot_eqRec_mk _ (zero_add q) _ _ ?_
    rw [ezSSChain_one_left, singChain_eqRec_symm_eqRec (zero_add q).symm]
  · rw [map_zero, LinearMap.zero_apply, add_zero,
      ezSTH_mk 0 q (Finsupp.single (ptSimp 0) 1) ((SingComplex PUnit).mem_cycles_zero _) _
        yTc hyTq, TRelMap_mapH_mk]
    refine z2Homology_eqRec_mk (zero_add q) _ _ _ _ ?_
    refine z2Quot_eqRec_mk _ (zero_add q) _ _ ?_
    rw [ezSTChain_one_left, tChain_eqRec_symm_eqRec (zero_add q).symm]

lemma CounterH_mul_one (p : ℕ) (X : Type) [TopologicalSpace X] (x : CounterH_H p X ∅) :
    CounterH_map p (prodPUnitRight X) (Set.mapsTo_empty _ ∅)
      (CounterH_mul p 0 x CounterH_one) = x := by
  rcases x with ⟨xS, xT⟩
  obtain ⟨xSc, hxSc, hxSq, rfl⟩ := singRel_empty_surj p xS
  obtain ⟨xTc, hxTc, hxTq, rfl⟩ := tRel_empty_surj p xT
  rw [CounterH_one, CounterH_mul_mk, CounterH_map_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [ezSSH_mk p 0 xSc hxSc hxSq (Finsupp.single (ptSimp 0) 1) _, SingRelMap_mapH_mk]
    congr 1; congr 1; exact ezSSChain_one_right p xSc
  · rw [(ezSTH p 0 _).map_zero, zero_add (ezTSH p 0 _ _),
      ezTSH_mk p 0 xTc hxTc hxTq (Finsupp.single (ptSimp 0) 1) _, TRelMap_mapH_mk]
    congr 1; congr 1; exact ezTSChain_one_right p xTc

lemma CounterH_mul_comm (p q : ℕ) (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    (x : CounterH_H p X ∅) (y : CounterH_H q Y ∅) :
    DirectSum.map (fun n => CounterH_map n (prodSwapMap X Y) (Set.mapsTo_empty _ ∅))
        (DirectSum.of (fun n => CounterH_H n (X × Y) ∅) (p + q) (CounterH_mul p q x y)) =
      ((-1 : ℤ) ^ (p * q)) •
        DirectSum.of (fun n => CounterH_H n (Y × X) ∅) (q + p) (CounterH_mul q p y x) := by
  rcases x with ⟨xS, xT⟩; rcases y with ⟨yS, yT⟩
  obtain ⟨xSc, hxSc, hxSq, rfl⟩ := singRel_empty_surj p xS
  obtain ⟨xTc, hxTc, hxTq, rfl⟩ := tRel_empty_surj p xT
  obtain ⟨ySc, hySc, hySq, rfl⟩ := singRel_empty_surj q yS
  obtain ⟨yTc, hyTc, hyTq, rfl⟩ := tRel_empty_surj q yT
  rw [DirectSum.map_of, zmod2_neg_one_pow_zsmul, CounterH_mul_mk, CounterH_map_mk, CounterH_mul_mk]
  refine directSum_of_eq_of_eq (add_comm p q) _ _ ?_
  have hprod : ∀ {F G : ℕ → Type} {m m' : ℕ} (h : m = m') (a : F m) (b : G m)
      (a' : F m') (b' : G m'), (h ▸ a = a') → (h ▸ b = b') →
      (h ▸ (a, b) : F m' × G m') = (a', b') := by
    intro F G m m' h a b a' b' ha hb; subst h; subst ha; subst hb; rfl
  apply hprod
  · rw [ezSSH_mk p q xSc hxSc hxSq ySc hySq, ezSSH_mk q p ySc hySc hySq xSc hxSq,
      SingRelMap_mapH_mk]
    refine z2Homology_eqRec_mk (add_comm p q) _ _ _ _ ?_
    refine z2Quot_eqRec_mk _ (add_comm p q) _ _ ?_
    rw [ezSSChain_swap, singChain_eqRec_symm_eqRec (add_comm q p)]
  · have hadd_rec : ∀ {m m' : ℕ} (h : m = m')
        (a b : Z2Homology (TRel (Y × X) ∅) m),
        (h ▸ (a + b) : Z2Homology (TRel (Y × X) ∅) m') = (h ▸ a) + (h ▸ b) := by
      intro m m' h a b; subst h; rfl
    rw [map_add, hadd_rec,
      ezSTH_mk p q xSc hxSc hxSq yTc hyTq, ezTSH_mk p q xTc hxTc hxTq ySc hySq,
      ezSTH_mk q p ySc hySc hySq xTc hxTq, ezTSH_mk q p yTc hyTc hyTq xSc hxSq,
      TRelMap_mapH_mk, TRelMap_mapH_mk]
    conv_lhs => rw [add_comm]
    congr 1
    · refine z2Homology_eqRec_mk (add_comm p q) _ _ _ _ ?_
      refine z2Quot_eqRec_mk _ (add_comm p q) _ _ ?_
      rw [ezTSChain_swap, tChain_eqRec_symm_eqRec (add_comm q p)]
    · refine z2Homology_eqRec_mk (add_comm p q) _ _ _ _ ?_
      refine z2Quot_eqRec_mk _ (add_comm p q) _ _ ?_
      rw [ezSTChain_swap, tChain_eqRec_symm_eqRec (add_comm q p)]

noncomputable abbrev CounterH : AdditiveMultiplicativeHomologyTheory where
  H n X _ A := CounterH_H n X A
  instGroup _ _ _ _ := inferInstance
  map n _ _ _ _ _ _ f hf := CounterH_map n f hf
  map_id n X _ A := by
    apply AddMonoidHom.ext; rintro ⟨a, b⟩
    change ((SingRelMap (ContinuousMap.id X) (Set.mapsTo_id A)).mapH n a,
      (TRelMap (ContinuousMap.id X) (Set.mapsTo_id A)).mapH n b) = (a, b)
    rw [SingRelMap_id, TRelMap_id, Z2ChainMap.mapH_id, Z2ChainMap.mapH_id]; rfl
  map_comp n _ _ _ _ _ _ _ _ _ g hg f hf := by
    apply AddMonoidHom.ext; rintro ⟨a, b⟩
    change ((SingRelMap (g.comp f) (hg.comp hf)).mapH n a,
      (TRelMap (g.comp f) (hg.comp hf)).mapH n b) =
      ((SingRelMap g hg).mapH n ((SingRelMap f hf).mapH n a),
       (TRelMap g hg).mapH n ((TRelMap f hf).mapH n b))
    rw [SingRelMap_comp, TRelMap_comp, Z2ChainMap.mapH_comp, Z2ChainMap.mapH_comp]; rfl
  boundary n _ _ A := CounterH_boundary n A
  boundary_natural n _ _ _ _ _ _ f hf := CounterH_boundary_natural n f hf
  exact_at_X n X _ A x := CounterH_exact_at_X n X A x
  exact_at_XA n X _ A x := CounterH_exact_at_XA n X A x
  surj_at_XA_zero X _ A x := CounterH_surj_at_XA_zero X A x
  exact_at_A n X _ A a := CounterH_exact_at_A n X A a
  homotopy_inv n _ _ _ _ _ _ F hF := by
    apply AddMonoidHom.ext; rintro ⟨a, b⟩
    exact Prod.ext (congrArg (fun m => m a) (SingRel_homotopy_inv n F hF))
      (congrArg (fun m => m b) (TRel_homotopy_inv n F hF))
  excision n X _ U A hUA :=
    let hS := SingRel_excision n X U A hUA
    let hT := TRel_excision n X U A hUA
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => Prod.ext (hS.1 (congrArg Prod.fst h)) (hT.1 (congrArg Prod.snd h)),
      fun ⟨a, b⟩ => let ⟨a0, ha0⟩ := hS.2 a; let ⟨b0, hb0⟩ := hT.2 b; ⟨(a0, b0), Prod.ext ha0 hb0⟩⟩
  additivity n ι _ Y _ := CounterH_additivity n ι Y
  mul p q _ _ _ _ := CounterH_mul p q
  mulRelRight p q _ _ _ _ B := CounterH_mulRelRight p q B
  mulRelRight_comp p q X Y _ _ B x y := CounterH_mulRelRight_comp p q X Y B x y
  mul_natural p q _ _ _ _ _ _ _ _ f g x y := CounterH_mul_natural p q f g x y
  mulRelRight_natural p q _ _ _ _ _ _ _ _ _ _ f g hg x y :=
    CounterH_mulRelRight_natural p q f g hg x y
  boundary_mulRelRight p q X Y _ _ B x y := CounterH_boundary_mulRelRight p q X Y B x y
  one := CounterH_one
  mul_assoc p q r X Y Z _ _ _ x y z := CounterH_mul_assoc p q r X Y Z x y z
  one_mul q Y _ y := CounterH_one_mul q Y y
  mul_one p X _ x := CounterH_mul_one p X x
  mul_comm p q X Y _ _ x y := CounterH_mul_comm p q X Y x y

/-! ### Part C5: Coefficient Ring `H_*(PUnit) ≅ ZMod 2` and Refutation of `MainStmt` -/

lemma tChain_punit_eq_zero (n : ℕ) (c : TChain PUnit n) : c = 0 := by
  induction c using TChain.induction_mkGerm with
  | h0 => rfl
  | hadd a b ha hb => rw [ha, hb, add_zero]
  | hmk σ => exact mkGerm_of_evConst ⟨0, fun _ _ _ => rfl⟩

lemma tRel_punit_homology_eq_zero (n : ℕ) (z : Z2Homology (TRel PUnit ∅) n) : z = 0 := by
  obtain ⟨xc, _, _, rfl⟩ := tRel_empty_surj n z
  rw [Z2Homology.mk_eq_zero_iff]
  refine ⟨0, ?_⟩
  rw [map_zero, tChain_punit_eq_zero n xc, Z2Quot.mk_zero]

lemma singChain_punit_eq_smul (n : ℕ) (c : SingChain PUnit n) :
    c = c (ptSimp n) • Finsupp.single (ptSimp n) 1 := by
  ext σ
  have hσ : σ = ptSimp n := by apply ContinuousMap.ext; intro t; rfl
  rw [hσ, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

lemma singD_punit (n : ℕ) (r : ZMod 2) :
    singD n (r • Finsupp.single (ptSimp (n + 1)) 1) =
      (((n + 2 : ℕ) : ZMod 2) * r) • Finsupp.single (ptSimp n) 1 := by
  rw [map_smul, singD_single]
  have hface : ∀ i : Fin (n + 2), (ptSimp (n + 1)).comp (faceMap i) = ptSimp n := fun _ => by
    apply ContinuousMap.ext; intro t; rfl
  rw [Finset.sum_congr rfl (fun i _ => congrArg (fun f => Finsupp.single f (1 : ZMod 2)) (hface i)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul (ZMod 2), smul_smul, mul_comm]

lemma singRel_punit_homology_succ_eq_zero (k : ℕ) (z : Z2Homology (SingRel PUnit ∅) (k + 1)) :
    z = 0 := by
  obtain ⟨xc, hxc, _, rfl⟩ := singRel_empty_surj (k + 1) z
  rw [Z2Homology.mk_eq_zero_iff]
  have hxc_smul := singChain_punit_eq_smul (k + 1) xc
  rw [hxc_smul] at hxc ⊢
  generalize xc (ptSimp (k + 1)) = r at hxc ⊢
  have hpar : ((k + 2 : ℕ) : ZMod 2) = 1 ∨ ((k + 3 : ℕ) : ZMod 2) = 1 := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · right
      have : (m + m + 3 : ℕ) = 2 * (m + 1) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add, Nat.cast_one]
    · left
      have : (2 * m + 1 + 2 : ℕ) = 2 * (m + 1) + 1 := by omega
      rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add, Nat.cast_one]
  rcases hpar with h1 | h2
  · have hd0 : singD k (r • Finsupp.single (ptSimp (k + 1)) 1) = 0 := hxc
    rw [singD_punit k r, h1, one_mul] at hd0
    have hr0 : r = 0 := by
      have := congrArg (fun f : SingChain PUnit k => f (ptSimp k)) hd0
      simpa using this
    refine ⟨0, ?_⟩
    rw [map_zero, hr0, zero_smul, Z2Quot.mk_zero]
  · refine ⟨Z2Quot.mk _ (r • Finsupp.single (ptSimp (k + 2)) 1), ?_⟩
    rw [Z2Quot.d_mk]
    change Z2Quot.mk (SingIncl ∅).rangeSub
      (singD (k + 1) (r • Finsupp.single (ptSimp (k + 2)) 1)) = _
    rw [singD_punit (k + 1) r, h2, one_mul]

/-- Augmentation `H_0^{sing}(PUnit, ∅) →+ ZMod 2`. -/
noncomputable def singAugPUnit : Z2Homology (SingRel PUnit ∅) 0 →ₗ[ZMod 2] ZMod 2 :=
  let π0 := (Z2QuotProj (SingIncl (∅ : Set PUnit)).rangeSub).mapH 0
  let hπ0 := (Z2QuotProj (SingIncl (∅ : Set PUnit)).rangeSub).mapH_bijective_of_bijective
    (z2Quot_proj_bijective_of_bot _ singRel_empty_sub) 0
  let ev0 : (SingComplex PUnit).cycles 0 →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun xc => xc.1 (ptSimp 0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let fromK : Z2Homology (SingComplex PUnit) 0 →ₗ[ZMod 2] ZMod 2 :=
    Submodule.liftQ ((SingComplex PUnit).bdySub 0) ev0 (by
      rintro xc ⟨y, rfl⟩
      change (singD 0 y) (ptSimp 0) = 0
      rw [singChain_punit_eq_smul 1 y, singD_punit 0]
      have h2 : ((0 + 2 : ℕ) : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_smul]; rfl)
  fromK.comp (LinearEquiv.ofBijective π0 hπ0).symm.toLinearMap

lemma singAugPUnit_mk (xc : SingChain PUnit 0)
    (hxq : Z2Quot.mk (SingIncl ∅).rangeSub xc ∈ (SingRel PUnit ∅).cycles 0) :
    singAugPUnit (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub xc) hxq) = xc (ptSimp 0) := by
  let π0 := (Z2QuotProj (SingIncl (∅ : Set PUnit)).rangeSub).mapH 0
  have hπ0 := (Z2QuotProj (SingIncl (∅ : Set PUnit)).rangeSub).mapH_bijective_of_bijective
    (z2Quot_proj_bijective_of_bot _ singRel_empty_sub) 0
  have hinv : (LinearEquiv.ofBijective π0 hπ0).symm
      (Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub xc) hxq) =
      Z2Homology.mk xc ((SingComplex PUnit).mem_cycles_zero xc) := by
    apply hπ0.1
    change (LinearEquiv.ofBijective π0 hπ0) ((LinearEquiv.ofBijective π0 hπ0).symm _) = _
    rw [LinearEquiv.apply_symm_apply, Z2ChainMap.mapH_mk]; rfl
  dsimp only [singAugPUnit, LinearMap.comp_apply]
  change (Submodule.liftQ _ _ _) ((LinearEquiv.ofBijective π0 hπ0).symm _) = _
  rw [hinv]; rfl

lemma counterH_punit_succ_eq_zero (k : ℕ) (a : CounterH.H (k + 1) PUnit ∅) : a = 0 :=
  Prod.ext (singRel_punit_homology_succ_eq_zero k a.1) (tRel_punit_homology_eq_zero (k + 1) a.2)

lemma counterH_punit_zero_eq_smul (a : CounterH.H 0 PUnit ∅) :
    a = singAugPUnit a.1 • CounterH.one := by
  rcases a with ⟨aS, aT⟩
  obtain ⟨xc, _, hxq, rfl⟩ := singRel_empty_surj 0 aS
  apply Prod.ext
  · rw [singAugPUnit_mk xc hxq]
    change Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub xc) hxq =
      xc (ptSimp 0) • Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub
        (Finsupp.single (ptSimp 0) (1 : ZMod 2))) ((SingRel PUnit ∅).mem_cycles_zero _)
    have hsmul : xc (ptSimp 0) •
          Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub (Finsupp.single (ptSimp 0) 1))
            ((SingRel PUnit ∅).mem_cycles_zero _) =
        Z2Homology.mk (Z2Quot.mk (SingIncl ∅).rangeSub
          (xc (ptSimp 0) • Finsupp.single (ptSimp 0) 1))
          ((SingRel PUnit ∅).mem_cycles_zero _) := by
      rcases zmod2_eq_zero_or_one (xc (ptSimp 0)) with h0 | h1
      · rw [h0, zero_smul, zero_smul, Z2Quot.mk_zero]; rfl
      · rw [h1, one_smul, one_smul]
    rw [hsmul]
    congr 1; congr 1
    exact singChain_punit_eq_smul 0 xc
  · rw [tRel_punit_homology_eq_zero 0 aT]; simp

/-- Coefficient ring isomorphism `TotalH CounterH PUnit ≃+ ZMod 2`. -/
noncomputable def counterHRingIso : TotalH CounterH PUnit ≃+ ZMod 2 :=
  let toFun : TotalH CounterH PUnit →+ ZMod 2 :=
    DirectSum.toAddMonoid fun n =>
      match n with
      | 0 => singAugPUnit.toAddMonoidHom.comp (AddMonoidHom.fst _ _)
      | _ + 1 => 0
  let invFun : ZMod 2 →+ TotalH CounterH PUnit :=
    { toFun := fun r => DirectSum.of (fun n => CounterH.H n PUnit ∅) 0 (r • CounterH.one)
      map_zero' := by simp
      map_add' := fun r s => by rw [add_smul, map_add] }
  { toFun := toFun
    invFun := invFun
    map_add' := toFun.map_add
    left_inv := fun x => by
      induction x using DirectSum.induction_on with
      | zero => simp
      | of n a =>
        cases n with
        | zero =>
          dsimp only [toFun, invFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          rw [DirectSum.toAddMonoid_of]
          change DirectSum.of (fun n => CounterH.H n PUnit ∅) 0
              (singAugPUnit a.1 • CounterH.one) =
            DirectSum.of (fun n => CounterH.H n PUnit ∅) 0 a
          exact congrArg (DirectSum.of _ 0) (counterH_punit_zero_eq_smul a).symm
        | succ k =>
          rw [counterH_punit_succ_eq_zero k a, map_zero, map_zero, map_zero]
      | add u v hu hv => rw [map_add, map_add, hu, hv]
    right_inv := fun r => by
      dsimp only [toFun, invFun, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [DirectSum.toAddMonoid_of]
      change singAugPUnit (r • CounterH.one).1 = r
      rcases zmod2_eq_zero_or_one r with rfl | rfl
      · simp
      · rw [one_smul]
        change singAugPUnit (Z2Homology.mk (Z2Quot.mk _ (Finsupp.single (ptSimp 0) 1)) _) = 1
        rw [singAugPUnit_mk]; simp }

lemma counterHRingIso_of_zero (a : CounterH.H 0 PUnit ∅) :
    counterHRingIso (DirectSum.of (fun n => CounterH.H n PUnit ∅) 0 a) = singAugPUnit a.1 := by
  simp [counterHRingIso]

lemma counterHRingIso_of_succ (k : ℕ) (a : CounterH.H (k + 1) PUnit ∅) :
    counterHRingIso (DirectSum.of (fun n => CounterH.H n PUnit ∅) (k + 1) a) = 0 := by
  simp [counterHRingIso]

lemma counterH_action_eq {Z : Type} [TopologicalSpace Z]
    (p q : ℕ) (a : CounterH.H p PUnit ∅) (z : CounterH.H q Z ∅) :
    counterHRingIso (DirectSum.of (fun n => CounterH.H n PUnit ∅) p a) •
        DirectSum.of (fun n => CounterH.H n Z ∅) q z =
      totalMap CounterH (prodPUnitLeft Z)
        (DirectSum.of (fun n => CounterH.H n (PUnit × Z) ∅) (p + q) (CounterH.mul p q a z)) := by
  cases p with
  | succ k =>
    rw [counterHRingIso_of_succ k a, zero_smul, counterH_punit_succ_eq_zero k a,
      map_zero, AddMonoidHom.zero_apply, map_zero, map_zero]
  | zero =>
    rw [counterHRingIso_of_zero a]
    conv_rhs => rw [counterH_punit_zero_eq_smul a]
    rcases zmod2_eq_zero_or_one (singAugPUnit a.1) with h0 | h1
    · rw [h0, zero_smul, zero_smul, map_zero, AddMonoidHom.zero_apply, map_zero, map_zero]
    · rw [h1, one_smul, one_smul]
      exact (CounterH.one_mul q z).symm

/-- On `SeqSpace`, every `1`-simplex is constant in the `Simplex 1` coordinate, so `tD 0 = 0`. -/
lemma tD_zero_seqSpace (c : TChain SeqSpace 1) : tD 0 c = 0 := by
  induction c using TChain.induction_mkGerm with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, ha, hb, add_zero]
  | hmk σ =>
    rw [tD_mkGerm, Fin.sum_univ_two]
    have heq : σ.comp ((faceMap (0 : Fin 2)).prodMap (ContinuousMap.id _)) =
        σ.comp ((faceMap (1 : Fin 2)).prodMap (ContinuousMap.id _)) := by
      apply ContinuousMap.ext; rintro ⟨t, s⟩
      let fs : C(Simplex 1, SeqSpace) :=
        σ.comp ⟨fun u => (u, s), continuous_id.prodMk continuous_const⟩
      exact simplex_to_seqSpace_const fs (faceMap 0 t) (faceMap 1 t)
    rw [heq]
    exact zmod2_add_self _

/-- The canonical non-eventually-constant `0`-simplex `id : Δ^0 × SeqSpace → SeqSpace`. -/
def idConvSeq : ConvSimp SeqSpace 0 := ⟨Prod.snd, continuous_snd⟩

lemma not_evConst_idConvSeq : ¬ EvConst idConvSeq := by
  rintro ⟨N, hN⟩
  have h := hN (stdVertex 0) N (le_refl N)
  change (N : SeqSpace) = OnePoint.infty at h
  exact OnePoint.coe_ne_infty N h

private abbrev MainStmt : Prop :=
  ∀ (H : AdditiveMultiplicativeHomologyTheory) (R : Type) [CommRing R]
    (ringIso : TotalH H PUnit ≃+ R),
    ringIso (DirectSum.of (fun n => H.H n PUnit ∅) 0 H.one) = 1 →
    (∀ (p q : ℕ) (a : H.H p PUnit ∅) (b : H.H q PUnit ∅),
      ringIso (totalMap H (prodPUnitLeft PUnit)
        (DirectSum.of (fun n => H.H n (PUnit × PUnit) ∅) (p + q) (H.mul p q a b))) =
        ringIso (DirectSum.of (fun n => H.H n PUnit ∅) p a) *
          ringIso (DirectSum.of (fun n => H.H n PUnit ∅) q b)) →
    ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [Module R (TotalH H X)] [Module R (TotalH H Y)] [Module R (TotalH H (X × Y))],
      (∀ (p q : ℕ) (a : H.H p PUnit ∅) (x : H.H q X ∅),
        ringIso (DirectSum.of (fun n => H.H n PUnit ∅) p a) •
            DirectSum.of (fun n => H.H n X ∅) q x =
          totalMap H (prodPUnitLeft X)
            (DirectSum.of (fun n => H.H n (PUnit × X) ∅) (p + q) (H.mul p q a x))) →
      (∀ (p q : ℕ) (a : H.H p PUnit ∅) (y : H.H q Y ∅),
        ringIso (DirectSum.of (fun n => H.H n PUnit ∅) p a) •
            DirectSum.of (fun n => H.H n Y ∅) q y =
          totalMap H (prodPUnitLeft Y)
            (DirectSum.of (fun n => H.H n (PUnit × Y) ∅) (p + q) (H.mul p q a y))) →
      (∀ (p q : ℕ) (a : H.H p PUnit ∅) (z : H.H q (X × Y) ∅),
        ringIso (DirectSum.of (fun n => H.H n PUnit ∅) p a) •
            DirectSum.of (fun n => H.H n (X × Y) ∅) q z =
          totalMap H (prodPUnitLeft (X × Y))
            (DirectSum.of (fun n => H.H n (PUnit × (X × Y)) ∅) (p + q) (H.mul p q a z))) →
      Module.Flat R (TotalH H X) →
      ∃ (μ : TotalH H X ⊗[R] TotalH H Y →ₗ[R] TotalH H (X × Y)),
        (∀ (p q : ℕ) (x : H.H p X ∅) (y : H.H q Y ∅),
          μ ((DirectSum.of (fun n => H.H n X ∅) p x) ⊗ₜ[R]
              (DirectSum.of (fun n => H.H n Y ∅) q y)) =
            DirectSum.of (fun n => H.H n (X × Y) ∅) (p + q) (H.mul p q x y)) ∧
        Function.Bijective μ


/-- Refutation of Question 2 of MathOverflow 109738. -/
theorem disproof_main : ¬ MainStmt := by
  intro hmain
  have h1 : counterHRingIso (DirectSum.of (fun n => CounterH.H n PUnit ∅) 0 CounterH.one) = 1 := by
    rw [counterHRingIso_of_zero]
    change singAugPUnit (Z2Homology.mk (Z2Quot.mk _ (Finsupp.single (ptSimp 0) 1)) _) = 1
    rw [singAugPUnit_mk]; simp
  have hmul : ∀ (p q : ℕ) (a : CounterH.H p PUnit ∅) (b : CounterH.H q PUnit ∅),
      counterHRingIso (totalMap CounterH (prodPUnitLeft PUnit)
        (DirectSum.of (fun n => CounterH.H n (PUnit × PUnit) ∅) (p + q) (CounterH.mul p q a b))) =
        counterHRingIso (DirectSum.of (fun n => CounterH.H n PUnit ∅) p a) *
          counterHRingIso (DirectSum.of (fun n => CounterH.H n PUnit ∅) q b) := by
    intro p q a b
    rw [← counterH_action_eq p q a b]
    cases q with
    | succ k =>
      rw [counterH_punit_succ_eq_zero k b, map_zero, smul_zero, map_zero, mul_zero]
    | zero =>
      rw [counterHRingIso_of_zero b]
      rcases zmod2_eq_zero_or_one
          (counterHRingIso (DirectSum.of (fun n => CounterH.H n PUnit ∅) p a)) with h0 | h1
      · rw [h0, zero_smul, map_zero, zero_mul]
      · rw [h1, one_smul, one_mul, counterHRingIso_of_zero b]
  have hflat : Module.Flat (ZMod 2) (TotalH CounterH SeqSpace) := inferInstance
  obtain ⟨μ, hμ_mul, hμ_bij⟩ := hmain CounterH (ZMod 2) counterHRingIso h1 hmul
    SeqSpace SeqSpace
    (counterH_action_eq (Z := SeqSpace))
    (counterH_action_eq (Z := SeqSpace))
    (counterH_action_eq (Z := SeqSpace × SeqSpace))
    hflat
  let vT : Z2Homology (TRel SeqSpace ∅) 0 :=
    Z2Homology.mk (Z2Quot.mk (TIncl ∅).rangeSub (mkGerm idConvSeq))
      ((TRel SeqSpace ∅).mem_cycles_zero _)
  have hvT_ne : vT ≠ 0 := by
    intro h0
    rw [Z2Homology.mk_eq_zero_iff] at h0
    rcases h0 with ⟨yq, hyq⟩
    rcases Z2Quot.mk_surjective (TIncl ∅).rangeSub 1 yq with ⟨y, rfl⟩
    rw [Z2Quot.d_mk] at hyq
    change Z2Quot.mk (TIncl ∅).rangeSub (tD 0 y) = _ at hyq
    rw [tD_zero_seqSpace y, Z2Quot.mk_zero] at hyq
    have hm0 : mkGerm idConvSeq = 0 := by
      have h := (Z2Quot.mk_eq_zero_iff (TIncl ∅).rangeSub 0 (mkGerm idConvSeq)).mp hyq.symm
      rwa [tRel_empty_sub 0, Submodule.mem_bot] at h
    rw [mkGerm_of_not_evConst not_evConst_idConvSeq] at hm0
    have h10 := congrArg (fun f : TChain SeqSpace 0 =>
      f ⟨Quotient.mk (convSetoid SeqSpace 0) idConvSeq, not_evConst_idConvSeq⟩) hm0
    simp at h10
  let v : CounterH.H 0 SeqSpace ∅ := (0, vT)
  have hv_ne : v ≠ 0 := fun h => hvT_ne (congrArg Prod.snd h)
  let w : TotalH CounterH SeqSpace := DirectSum.of (fun n => CounterH.H n SeqSpace ∅) 0 v
  have hw_ne : w ≠ 0 := fun h => hv_ne (by
    have := congrArg (fun f : TotalH CounterH SeqSpace => f 0) h
    simpa [w] using this)
  have htmul_ne : w ⊗ₜ[ZMod 2] w ≠ 0 := zmod2_tmul_self_ne_zero hw_ne
  have hmul_zero : CounterH.mul 0 0 v v = 0 := by
    apply Prod.ext
    · change ezSSH 0 0 0 0 = 0; simp
    · change ezSTH 0 0 0 vT + ezTSH 0 0 vT 0 = 0; simp
  have hμ_zero : μ (w ⊗ₜ[ZMod 2] w) = μ 0 := by
    rw [hμ_mul 0 0 v v, hmul_zero, map_zero, map_zero]
  exact htmul_ne (hμ_bij.1 hμ_zero)

end Mo109738Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_109738.main) :=
  Mo109738Proof.disproof_main
