import Mathlib.Init

/-!
# Failure of the valuative criterion for stable underlying line bundles

Source: https://mathoverflow.net/questions/263746

Take a smooth elliptic curve with a fixed nonvanishing differential.
For a line bundle L, which is stable, End(L) is canonically the structure
sheaf. Thus a Higgs field in rank one is a scalar times that differential.
The pair with L trivial and scalar u⁻¹ on the Laurent field cannot extend:
evaluation at the origin in a local frame would yield a regular matrix
conjugate over the Laurent field to (u⁻¹). This applies even if the line
bundle varies. Equivalently the scalar is itself the trace coordinate
on the coarse space. This gives a negative answer to properness.

The formal counterexample is the rank-one instance of the Laurent matrix
obstruction below. It allows arbitrary invertible changes of frame. Other
conjuncts give auxiliary abstract bundle, matrix and projective calculations;
they do not assert construction of the moduli scheme.
-/

namespace OMA.S_mo_263746

structure DiscreteField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  decEq : DecidableEq K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero

def fieldPow {K : Type} (F : DiscreteField K) (a : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul a (fieldPow F a n)

def fieldFinSum {K : Type} (F : DiscreteField K) : (n : Nat) → (Fin n → K) → K
  | 0, _ => F.zero
  | n + 1, f => F.add (fieldFinSum F n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

structure BundleInvariants where
  rk : Nat
  deg : Int
  rk_pos : 0 < rk

def slopeLt (E₁ E₂ : BundleInvariants) : Prop :=
  E₁.deg * (E₂.rk : Int) < E₂.deg * (E₁.rk : Int)

def slopeLe (E₁ E₂ : BundleInvariants) : Prop :=
  E₁.deg * (E₂.rk : Int) ≤ E₂.deg * (E₁.rk : Int)

structure FilteredBundle where
  inv : BundleInvariants
  Subbundle : Type
  subInv : Subbundle → BundleInvariants
  sub_rk_lt : ∀ S : Subbundle, (subInv S).rk < inv.rk

def IsSlopeStable (E : FilteredBundle) : Prop :=
  ∀ S : E.Subbundle, slopeLt (E.subInv S) E.inv

def IsSlopeSemistable (E : FilteredBundle) : Prop :=
  ∀ S : E.Subbundle, slopeLe (E.subInv S) E.inv

structure BundleEndSystem (K : Type) (F : DiscreteField K) where
  bundle : FilteredBundle
  EndE : Type
  HiggsSpace : Type
  idEnd : EndE
  smulEnd : K → EndE → EndE
  subEnd : EndE → EndE → EndE
  isZeroEnd : EndE → Prop
  isIsoEnd : EndE → Prop
  one_isIso : isIsoEnd (smulEnd F.one idEnd)
  hasEigenvalue : ∀ f : EndE, ∃ c : K, ¬ isIsoEnd (subEnd f (smulEnd c idEnd))
  sub_zero_iff : ∀ f g : EndE, isZeroEnd (subEnd f g) ↔ f = g
  endTrichotomy : ∀ f : EndE,
    isZeroEnd f ∨ isIsoEnd f ∨
    ∃ S₁ S₂ : bundle.Subbundle,
      (bundle.subInv S₁).rk + (bundle.subInv S₂).rk = bundle.inv.rk ∧
      (bundle.subInv S₁).deg + (bundle.subInv S₂).deg ≥ bundle.inv.deg
  conjAct : (g : EndE) → isIsoEnd g → HiggsSpace → HiggsSpace
  conj_scalar : ∀ (c : K) (h : isIsoEnd (smulEnd c idEnd)) (Φ : HiggsSpace),
    conjAct (smulEnd c idEnd) h Φ = Φ

def HiggsGaugeEquiv {K : Type} {F : DiscreteField K} (sys : BundleEndSystem K F)
    (Φ₁ Φ₂ : sys.HiggsSpace) : Prop :=
  ∃ (g : sys.EndE) (hg : sys.isIsoEnd g), sys.conjAct g hg Φ₁ = Φ₂

structure LaurentSeries (K : Type) (F : DiscreteField K) where
  coeff : Int → K
  minDeg : Int
  vanish_below : ∀ n : Int, n < minDeg → coeff n = F.zero

def LSEq {K : Type} {F : DiscreteField K} (f g : LaurentSeries K F) : Prop :=
  ∀ n : Int, f.coeff n = g.coeff n

def IsRegular {K : Type} {F : DiscreteField K} (f : LaurentSeries K F) : Prop :=
  ∀ n : Int, n < 0 → f.coeff n = F.zero

def lsZero {K : Type} (F : DiscreteField K) : LaurentSeries K F where
  coeff := fun _ => F.zero
  minDeg := 0
  vanish_below := fun _ _ => rfl

def lsConst {K : Type} (F : DiscreteField K) (c : K) : LaurentSeries K F where
  coeff := fun n => if n = 0 then c else F.zero
  minDeg := 0
  vanish_below := fun n hn => by
    have hne : n ≠ 0 := by omega
    simp [hne]

def lsShift {K : Type} {F : DiscreteField K} (k : Int) (f : LaurentSeries K F) :
    LaurentSeries K F where
  coeff := fun n => f.coeff (n - k)
  minDeg := f.minDeg + k
  vanish_below := fun n hn => f.vanish_below (n - k) (by omega)

def lsAdd {K : Type} {F : DiscreteField K} (f g : LaurentSeries K F) :
    LaurentSeries K F where
  coeff := fun n => F.add (f.coeff n) (g.coeff n)
  minDeg := min f.minDeg g.minDeg
  vanish_below := fun n hn => by
    have h1 : n < f.minDeg := by omega
    have h2 : n < g.minDeg := by omega
    rw [f.vanish_below n h1, g.vanish_below n h2, F.zero_add]

def lsConvSum {K : Type} {F : DiscreteField K} (f g : LaurentSeries K F)
    (a n : Int) : Nat → K
  | 0 => F.zero
  | m + 1 =>
    F.add (lsConvSum f g a n m)
      (F.mul (f.coeff (a + (m : Int))) (g.coeff (n - (a + (m : Int)))))

def lsMul {K : Type} {F : DiscreteField K} (f g : LaurentSeries K F) :
    LaurentSeries K F where
  coeff := fun n =>
    if n < f.minDeg + g.minDeg then F.zero
    else lsConvSum f g f.minDeg n ((n - f.minDeg - g.minDeg).toNat + 1)
  minDeg := f.minDeg + g.minDeg
  vanish_below := fun n hn => by simp [hn]

def lsFinSum {K : Type} (F : DiscreteField K) :
    (n : Nat) → (Fin n → LaurentSeries K F) → LaurentSeries K F
  | 0, _ => lsZero F
  | n + 1, f => lsAdd (lsFinSum F n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

abbrev Mat (r : Nat) (R : Type) := Fin r → Fin r → R

def matZeroK {K : Type} (F : DiscreteField K) (r : Nat) : Mat r K :=
  fun _ _ => F.zero

def matIdK {K : Type} (F : DiscreteField K) (r : Nat) : Mat r K :=
  fun i j => if i = j then F.one else F.zero

def matMulK {K : Type} (F : DiscreteField K) {r : Nat} (A B : Mat r K) : Mat r K :=
  fun i j => fieldFinSum F r (fun k => F.mul (A i k) (B k j))

def matSmulK {K : Type} (F : DiscreteField K) {r : Nat} (t : K) (A : Mat r K) : Mat r K :=
  fun i j => F.mul t (A i j)

def matPowK {K : Type} (F : DiscreteField K) {r : Nat} (A : Mat r K) : Nat → Mat r K
  | 0 => matIdK F r
  | m + 1 => matMulK F A (matPowK F A m)

def matTraceK {K : Type} (F : DiscreteField K) {r : Nat} (A : Mat r K) : K :=
  fieldFinSum F r (fun i => A i i)

def matE00 {K : Type} (F : DiscreteField K) (r : Nat) : Mat r K :=
  fun i j => if i.val = 0 ∧ j.val = 0 then F.one else F.zero

def MatLSEq {K : Type} {F : DiscreteField K} {r : Nat}
    (A B : Mat r (LaurentSeries K F)) : Prop :=
  ∀ i j : Fin r, LSEq (A i j) (B i j)

def matIdLS {K : Type} (F : DiscreteField K) (r : Nat) : Mat r (LaurentSeries K F) :=
  fun i j => if i = j then lsConst F F.one else lsZero F

def matMulLS {K : Type} (F : DiscreteField K) {r : Nat}
    (A B : Mat r (LaurentSeries K F)) : Mat r (LaurentSeries K F) :=
  fun i j => lsFinSum F r (fun k => lsMul (A i k) (B k j))

def MatRegular {K : Type} {F : DiscreteField K} {r : Nat}
    (A : Mat r (LaurentSeries K F)) : Prop :=
  ∀ i j : Fin r, IsRegular (A i j)

def matUInvScale {K : Type} (F : DiscreteField K) {r : Nat}
    (Φ₀ : Mat r K) : Mat r (LaurentSeries K F) :=
  fun i j => lsShift (-1) (lsConst F (Φ₀ i j))

def hitchinMap {K : Type} (F : DiscreteField K) (r : Nat) (Φ : Mat r K) (m : Fin r) : K :=
  matTraceK F (matPowK F Φ (m.val + 1))

def GlobalFunctionRigidity {K : Type} (M : Type) (RegFun : (M → K) → Prop) : Prop :=
  ∀ f : M → K, RegFun f → ∀ x y : M, f x = f y

structure SplitRank2Higgs (K : Type) (F : DiscreteField K) where
  d₁ : Int
  d₂ : Int
  Φ : Mat 2 K

def DestabilizedByL1 {K : Type} {F : DiscreteField K} (H : SplitRank2Higgs K F) : Prop :=
  slopeLt ⟨2, H.d₁ + H.d₂, by omega⟩ ⟨1, H.d₁, by omega⟩

def IsL1HiggsInvariant {K : Type} {F : DiscreteField K} (H : SplitRank2Higgs K F) : Prop :=
  H.Φ ⟨1, by omega⟩ ⟨0, by omega⟩ = F.zero

structure ProjHiggsPoint (N : Nat) (K : Type) (F : DiscreteField K) where
  lam : LaurentSeries K F
  phi : Fin N → LaurentSeries K F
  witDeg : Int
  wit_nonzero : lam.coeff witDeg ≠ F.zero ∨ ∃ i : Fin N, (phi i).coeff witDeg ≠ F.zero

def ProjShiftEquiv {N : Nat} {K : Type} {F : DiscreteField K}
    (p q : ProjHiggsPoint N K F) : Prop :=
  ∃ k : Int, LSEq q.lam (lsShift k p.lam) ∧ ∀ i : Fin N, LSEq (q.phi i) (lsShift k (p.phi i))

def IsProjRegular {N : Nat} {K : Type} {F : DiscreteField K}
    (p : ProjHiggsPoint N K F) : Prop :=
  IsRegular p.lam ∧
  (∀ i : Fin N, IsRegular (p.phi i)) ∧
  (p.lam.coeff 0 ≠ F.zero ∨ ∃ i : Fin N, (p.phi i).coeff 0 ≠ F.zero)

def LimitAtInfinity {N : Nat} {K : Type} {F : DiscreteField K}
    (p : ProjHiggsPoint N K F) : Prop :=
  p.lam.coeff 0 = F.zero

def affineOrbitPoint {N : Nat} {K : Type} (F : DiscreteField K)
    (Φ₀ : Fin N → K) : ProjHiggsPoint N K F where
  lam := lsConst F F.one
  phi := fun i => lsShift (-1) (lsConst F (Φ₀ i))
  witDeg := 0
  wit_nonzero := Or.inl (by
    change (if (0 : Int) = 0 then F.one else F.zero) ≠ F.zero
    simp [Ne.symm F.zero_ne_one])

theorem main :
    (∃ (K : Type), Nonempty (DiscreteField K)) ∧
    ∀ (K : Type) (F : DiscreteField K),

      (∀ (sys : BundleEndSystem K F), IsSlopeStable sys.bundle →
        (∀ f : sys.EndE, ∃ c : K, f = sys.smulEnd c sys.idEnd) ∧
        (∀ Φ₁ Φ₂ : sys.HiggsSpace, HiggsGaugeEquiv sys Φ₁ Φ₂ ↔ Φ₁ = Φ₂)) ∧

      (∀ (N : Nat) (Φ₀ : Fin N → K), (∃ i : Fin N, Φ₀ i ≠ F.zero) →
        ¬ ∃ Φ_R : Fin N → LaurentSeries K F,
            (∀ i, IsRegular (Φ_R i)) ∧
            (∀ i, LSEq (Φ_R i) (lsShift (-1) (lsConst F (Φ₀ i))))) ∧

      (∀ (r : Nat), 0 < r →
        ¬ ∃ (Φ_R G Ginv : Mat r (LaurentSeries K F)),
            MatRegular Φ_R ∧
            MatLSEq (matMulLS F G Ginv) (matIdLS F r) ∧
            MatLSEq (matMulLS F Ginv G) (matIdLS F r) ∧
            MatLSEq Φ_R (matMulLS F (matMulLS F G (matUInvScale F (matE00 F r))) Ginv)) ∧

      (∀ (r : Nat) (hr : 0 < r),
        (∀ (Φ G Ginv : Mat r K),
          matMulK F G Ginv = matIdK F r →
          matMulK F Ginv G = matIdK F r →
          ∀ m : Fin r, hitchinMap F r (matMulK F (matMulK F G Φ) Ginv) m = hitchinMap F r Φ m) ∧
        (∀ (t : K) (Φ : Mat r K) (m : Fin r),
          hitchinMap F r (matSmulK F t Φ) m = F.mul (fieldPow F t (m.val + 1)) (hitchinMap F r Φ m)) ∧
        (hitchinMap F r (matE00 F r) ⟨0, hr⟩ = F.one ∧
          hitchinMap F r (matZeroK F r) ⟨0, hr⟩ = F.zero) ∧
        ¬ GlobalFunctionRigidity (Mat r K)
            (fun f => f = fun Φ => hitchinMap F r Φ ⟨0, hr⟩)) ∧

      ((∀ E : FilteredBundle, Nat.gcd E.inv.rk E.inv.deg.natAbs = 1 →
          (IsSlopeSemistable E ↔ IsSlopeStable E)) ∧
       (∀ (m : Nat) (k : Int), 0 < m →
          ∃ E : FilteredBundle,
            E.inv.rk = 2 * m ∧ E.inv.deg = 2 * k ∧
            IsSlopeSemistable E ∧ ¬ IsSlopeStable E) ∧
       (∃ H : SplitRank2Higgs K F, DestabilizedByL1 H ∧ ¬ IsL1HiggsInvariant H)) ∧

      ((∀ (N : Nat) (Φ₀ : Fin N → K), (∃ i : Fin N, Φ₀ i ≠ F.zero) →
          ∃ q : ProjHiggsPoint N K F,
            ProjShiftEquiv (affineOrbitPoint F Φ₀) q ∧
            IsProjRegular q ∧
            LimitAtInfinity q) ∧
       (∀ (N : Nat) (p : ProjHiggsPoint N K F),
          ∃ q : ProjHiggsPoint N K F,
            ProjShiftEquiv p q ∧ IsProjRegular q)) := by
  sorry

end OMA.S_mo_263746
