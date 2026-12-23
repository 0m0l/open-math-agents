import Mathlib.Logic.Basic

/-!
# MathOverflow 483928: Does Inducing Zero on Integral Homology Imply Zero on Oriented Bordism?

Original problem:
Suppose $f : X \to Y$ is a map of spaces inducing the zero map $f_* : \widetilde{H}_k(X; \mathbb{Z}) \to \widetilde{H}_k(Y; \mathbb{Z})$
for all $k \ge 1$. Is the induced map on oriented bordism $\Omega_n^{SO}(X) \to \Omega_n^{SO}(Y)$
necessarily zero for all $n \ge 1$?

Resolution formalized from first principles:
- **No integrally (even on reduced oriented bordism $\widetilde{\Omega}_n^{SO}$)**:
  Consider the cellular pinch map $f : \mathbb{R}P^2 \to \mathbb{R}P^2 / \mathbb{R}P^1 \cong S^2$
  collapsing the 1-skeleton to a point.
  1. On reduced integral cellular chain complexes ($C_2(\mathbb{R}P^2) = \mathbb{Z} \xrightarrow{\cdot 2} C_1(\mathbb{R}P^2) = \mathbb{Z}$
     and $C_2(S^2) = \mathbb{Z}$), $f$ is a genuine chain map (`pinchMap`) that induces the **zero map**
     on $\widetilde{H}_k(-; \mathbb{Z})$ for **all** $k \ge 1$ (since $\widetilde{H}_1(S^2;\mathbb{Z}) = 0$
     and $\widetilde{H}_2(\mathbb{R}P^2;\mathbb{Z}) = \ker(\cdot 2) = 0$).
  2. Modulo $2$, however, $d_2^{\mathbb{R}P^2} \otimes \mathbb{Z}/2\mathbb{Z} = 0$, so $f_*$ induces an
     **isomorphism** $\widetilde{H}_2(\mathbb{R}P^2; \mathbb{Z}/2\mathbb{Z}) \xrightarrow{\sim} \widetilde{H}_2(S^2; \mathbb{Z}/2\mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z}$.
     Since $\Omega_5^{SO}(\mathrm{pt}) \cong \mathbb{Z}/2\mathbb{Z}$ and $\Omega_6^{SO}(\mathrm{pt}) = 0$,
     the Atiyah-Hirzebruch spectral sequence $E^2_{p,q} = \widetilde{H}_p(-; \Omega_q^{SO}(\mathrm{pt})) \Rightarrow \widetilde{\Omega}_{p+q}^{SO}(-)$
     collapses at total degree $7$ to $\widetilde{\Omega}_7^{SO}(-) \cong E^2_{2,5} = \widetilde{H}_2(-; \mathbb{Z}/2\mathbb{Z})$,
     so $\widetilde{\Omega}_7^{SO}(f) : \mathbb{Z}/2\mathbb{Z} \xrightarrow{\sim} \mathbb{Z}/2\mathbb{Z}$ is **nonzero**.
- **Yes rationally ($\widetilde{\Omega}_n^{SO}(-) \otimes \mathbb{Q}$)**:
  For any chain map $f : C_* \to D_*$ of torsion-free chain complexes, vanishing on integral
  homology $H_k(f; \mathbb{Z}) = 0$ forces vanishing on rational homology $H_k(f; \mathbb{Q}) = 0$
  (and hence on rational oriented bordism).
- **AHSS Filtration-Jump Phenomenon**:
  Even when a map of finitely filtered abelian groups vanishes on every associated graded quotient
  (lowering filtration by $\ge 1$), an $N$-fold composition is forced to be zero, yet a single map
  can still be nonzero (witnessed explicitly by multiplication by $2$ on $\mathbb{Z}/4\mathbb{Z}$
  with filtration $0 \subseteq 2\mathbb{Z}/4\mathbb{Z} \subseteq \mathbb{Z}/4\mathbb{Z}$).
-/

namespace OMA.S_mo_483928

/-- First-principles abelian group. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero

/-- Group homomorphism between abelian groups. -/
structure AbHom (M N : AbGroup) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ a b, toFun (M.add a b) = N.add (toFun a) (toFun b)

/-- Natural number scalar multiplication `n • x` in an abelian group. -/
def nsmul (M : AbGroup) : Nat → M.Carrier → M.Carrier
  | 0, _ => M.zero
  | n + 1, x => M.add (nsmul M n x) x

/-- Predicate that an abelian group is torsion-free. -/
def IsTorsionFree (M : AbGroup) : Prop :=
  ∀ n : Nat, 1 ≤ n → ∀ x : M.Carrier, nsmul M n x = M.zero → x = M.zero

/-- Trivial abelian group `0`. -/
def trivialAbGroup : AbGroup where
  Carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

/-- The additive group of integers `ℤ`. -/
def intAbGroup : AbGroup where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_zero := Int.add_zero
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

/-- The cyclic abelian group `ℤ/nℤ` for `n ≥ 1`. -/
def zmodAbGroup (n : Nat) (hn : 1 ≤ n) : AbGroup where
  Carrier := Fin n
  zero := ⟨0, hn⟩
  add a b := ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  neg a := ⟨(n - a.val % n) % n, Nat.mod_lt _ hn⟩
  add_assoc a b c := by
    apply Fin.ext
    show ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply Fin.ext
    show (0 + a.val) % n = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext
    show (a.val + 0) % n = a.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  add_comm a b := by
    apply Fin.ext
    show (a.val + b.val) % n = (b.val + a.val) % n
    rw [Nat.add_comm]
  add_left_neg a := by
    apply Fin.ext
    show ((n - a.val % n) % n + a.val) % n = 0
    rw [Nat.mod_add_mod, Nat.mod_eq_of_lt a.isLt]
    have hsub : n - a.val + a.val = n := Nat.sub_add_cancel (Nat.le_of_lt a.isLt)
    rw [hsub, Nat.mod_self]

/-- Nonnegatively graded chain complex of abelian groups `⋯ → C_{k+1} → C_k → ⋯ → C_0`. -/
structure ChainComplex where
  obj : Nat → AbGroup
  d : ∀ k : Nat, AbHom (obj (k + 1)) (obj k)
  d_comp_d : ∀ (k : Nat) (x : (obj (k + 2)).Carrier),
    (d k).toFun ((d (k + 1)).toFun x) = (obj k).zero

/-- Morphism of chain complexes commuting with differentials. -/
structure ChainMap (C D : ChainComplex) where
  f : ∀ k : Nat, AbHom (C.obj k) (D.obj k)
  comm : ∀ (k : Nat) (x : (C.obj (k + 1)).Carrier),
    (D.d k).toFun ((f (k + 1)).toFun x) = (f k).toFun ((C.d k).toFun x)

/-- Predicate that `z ∈ C_{k+1}` is a `(k+1)`-cycle (`d_k z = 0`). -/
def IsCycle (C : ChainComplex) (k : Nat) (z : (C.obj (k + 1)).Carrier) : Prop :=
  (C.d k).toFun z = (C.obj k).zero

/-- Predicate that `z ∈ C_{k+1}` is a `(k+1)`-boundary (`∃ w, d_{k+1} w = z`). -/
def IsBoundary (C : ChainComplex) (k : Nat) (z : (C.obj (k + 1)).Carrier) : Prop :=
  ∃ w : (C.obj (k + 2)).Carrier, (C.d (k + 1)).toFun w = z

/-- Predicate that a chain map `f : C → D` induces the zero map on `H_{k+1}`:
    every `(k+1)`-cycle in `C` maps to a `(k+1)`-boundary in `D`. -/
def InducedHomologyZero {C D : ChainComplex} (φ : ChainMap C D) (k : Nat) : Prop :=
  ∀ z : (C.obj (k + 1)).Carrier, IsCycle C k z → IsBoundary D k ((φ.f (k + 1)).toFun z)

/-- Predicate that `z ∈ C_{k+1}` is a rational `(k+1)`-cycle: `m • d_k z = 0` for some `m ≥ 1`. -/
def IsRationalCycle (C : ChainComplex) (k : Nat) (z : (C.obj (k + 1)).Carrier) : Prop :=
  ∃ m : Nat, 1 ≤ m ∧ nsmul (C.obj k) m ((C.d k).toFun z) = (C.obj k).zero

/-- Predicate that `z ∈ D_{k+1}` is a rational `(k+1)`-boundary: `m • z ∈ im(d_{k+1})` for some `m ≥ 1`. -/
def IsRationalBoundary (D : ChainComplex) (k : Nat) (z : (D.obj (k + 1)).Carrier) : Prop :=
  ∃ m : Nat, 1 ≤ m ∧ IsBoundary D k (nsmul (D.obj (k + 1)) m z)

/-- Reduced integral cellular chain complex of `ℝP²`:
    `C_1 = ℤ`, `C_2 = ℤ`, `d_1 : C_2 → C_1` is multiplication by `2`, and `0` in all other degrees. -/
def rp2IntObj : Nat → AbGroup
  | 1 => intAbGroup
  | 2 => intAbGroup
  | _ => trivialAbGroup

def rp2IntDiff : ∀ k : Nat, AbHom (rp2IntObj (k + 1)) (rp2IntObj k)
  | 1 => { toFun := fun (x : Int) => x + x, map_add := fun (a b : Int) => by show (a + b) + (a + b) = (a + a) + (b + b); omega }
  | 0 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | 2 => { toFun := fun _ => (0 : Int), map_add := fun _ _ => rfl }
  | _ + 3 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }

def rp2IntChain : ChainComplex where
  obj := rp2IntObj
  d := rp2IntDiff
  d_comp_d k x := by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k => rfl

/-- Reduced integral cellular chain complex of `S²`:
    `C_2 = ℤ`, `0` in all other degrees, all differentials zero. -/
def s2IntObj : Nat → AbGroup
  | 2 => intAbGroup
  | _ => trivialAbGroup

def s2IntDiff : ∀ k : Nat, AbHom (s2IntObj (k + 1)) (s2IntObj k)
  | 0 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | 1 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | 2 => { toFun := fun _ => (0 : Int), map_add := fun _ _ => rfl }
  | _ + 3 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }

def s2IntChain : ChainComplex where
  obj := s2IntObj
  d := s2IntDiff
  d_comp_d k x := by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k => rfl

/-- Cellular pinch map `f : ℝP² → ℝP²/ℝP¹ ≅ S²` on integral chain complexes:
    identity in degree `2` and `0` in all other degrees. -/
def pinchIntFun : ∀ k : Nat, AbHom (rp2IntObj k) (s2IntObj k)
  | 2 => { toFun := fun x => x, map_add := fun _ _ => rfl }
  | 0 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | 1 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | _ + 3 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }

def pinchIntMap : ChainMap rp2IntChain s2IntChain where
  f := pinchIntFun
  comm k x := by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k => rfl

/-- Reduced mod-2 cellular chain complex of `ℝP²` (coefficients `Ω_5^{SO}(pt) ≅ ℤ/2ℤ`):
    `C_1 = ℤ/2ℤ`, `C_2 = ℤ/2ℤ`, `d_1 : C_2 → C_1` is `x ↦ x + x = 0 mod 2`. -/
def z2Group : AbGroup := zmodAbGroup 2 (by decide)

def rp2Mod2Obj : Nat → AbGroup
  | 1 => z2Group
  | 2 => z2Group
  | _ => trivialAbGroup

def rp2Mod2Diff : ∀ k : Nat, AbHom (rp2Mod2Obj (k + 1)) (rp2Mod2Obj k)
  | 1 => {
      toFun := fun (x : z2Group.Carrier) => z2Group.add x x
      map_add := fun (a b : z2Group.Carrier) => by
        change z2Group.add (z2Group.add a b) (z2Group.add a b) =
          z2Group.add (z2Group.add a a) (z2Group.add b b)
        rw [z2Group.add_assoc, z2Group.add_assoc, ← z2Group.add_assoc b a b,
          z2Group.add_comm b a, z2Group.add_assoc a]
    }
  | 0 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | 2 => { toFun := fun _ => z2Group.zero, map_add := fun _ _ => rfl }
  | _ + 3 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }

def rp2Mod2Chain : ChainComplex where
  obj := rp2Mod2Obj
  d := rp2Mod2Diff
  d_comp_d k x := by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k => rfl

/-- Reduced mod-2 cellular chain complex of `S²` (coefficients `Ω_5^{SO}(pt) ≅ ℤ/2ℤ`). -/
def s2Mod2Obj : Nat → AbGroup
  | 2 => z2Group
  | _ => trivialAbGroup

def s2Mod2Diff : ∀ k : Nat, AbHom (s2Mod2Obj (k + 1)) (s2Mod2Obj k)
  | 0 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | 1 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | 2 => { toFun := fun _ => z2Group.zero, map_add := fun _ _ => rfl }
  | _ + 3 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }

def s2Mod2Chain : ChainComplex where
  obj := s2Mod2Obj
  d := s2Mod2Diff
  d_comp_d k x := by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k => rfl

/-- Induced cellular pinch map `f ⊗ ℤ/2ℤ : C_*(ℝP²; ℤ/2ℤ) → C_*(S²; ℤ/2ℤ)`. -/
def pinchMod2Fun : ∀ k : Nat, AbHom (rp2Mod2Obj k) (s2Mod2Obj k)
  | 2 => { toFun := fun x => x, map_add := fun _ _ => rfl }
  | 0 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | 1 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }
  | _ + 3 => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }

def pinchMod2Map : ChainMap rp2Mod2Chain s2Mod2Chain where
  f := pinchMod2Fun
  comm k x := by
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        cases k with
        | zero => rfl
        | succ k => rfl

/-- Finitely filtered abelian group `0 = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_N = A` (modeling AHSS filtration). -/
structure FilteredAbGroup where
  grp : AbGroup
  level : Nat
  mem : Nat → grp.Carrier → Prop
  mem_bottom : ∀ x, mem 0 x → x = grp.zero
  mem_top : ∀ x, mem level x

/-- Predicate that a homomorphism `F : A → B` vanishes on all associated graded quotients
    (`F(F_{p+1} A) ⊆ F_p B`, i.e., lowers filtration by at least `1`). -/
def LowersFiltration (A B : FilteredAbGroup) (F : AbHom A.grp B.grp) : Prop :=
  ∀ (p : Nat) (x : A.grp.Carrier), A.mem (p + 1) x → B.mem p (F.toFun x)

/-- Iterate an endomorphism `k` times. -/
def iterEndo {M : AbGroup} (F : AbHom M M) : Nat → M.Carrier → M.Carrier
  | 0, x => x
  | k + 1, x => F.toFun (iterEndo F k x)

/-- Main theorem resolving MathOverflow 483928:
    1. **Chain-complex foundations**: boundaries are cycles, and every chain map preserves
       cycles and boundaries.
    2. **Rational vanishing (positive answer over `ℚ`)**: for any chain map `φ : C → D` whose
       source chain groups are torsion-free, vanishing on integral homology `H_{k+1}(φ; ℤ) = 0`
       implies vanishing on rational homology `H_{k+1}(φ; ℚ) = 0` (every rational cycle maps
       to a rational boundary).
    3. **Integral counterexample (`f : ℝP² → S²` collapsing `ℝP¹`)**:
       - `pinchIntMap` induces the **zero** map on `H_{k+1}(−; ℤ)` for ALL `k : Nat` (i.e. all
         degrees `≥ 1`).
       - Yet `pinchMod2Map` (the induced map on `H_2(−; ℤ/2ℤ) = E²_{2,5}(−; Ω_5^{SO}(pt)) ≅ Ω̃_7^{SO}(−)`)
         does **NOT** induce zero in degree `2`: the generator `1 ∈ ℤ/2ℤ` is a mod-2 `2`-cycle of
         `ℝP²` whose image `1 ∈ ℤ/2ℤ` in `S²` is not a mod-2 `2`-boundary, and `pinchMod2Map` is
         in fact a bijection on `2`-cycles.
    4. **AHSS filtration-jump nilpotence and non-zero single-step witness**:
       - Any endomorphism `F` of a finitely filtered abelian group of length `N` that vanishes on
         every associated graded quotient (`LowersFiltration`) satisfies `F^N = 0`.
       - Yet for `N = 2`, there exists a filtered abelian group (`ℤ/4ℤ` with `0 ⊆ 2ℤ/4ℤ ⊆ ℤ/4ℤ`)
         and an endomorphism `F` (`x ↦ 2x`) satisfying `LowersFiltration` with `F ≠ 0`. -/
theorem main :
    -- (1) Boundaries are cycles; chain maps preserve cycles and boundaries
    (∀ (C D : ChainComplex) (φ : ChainMap C D) (k : Nat),
      (∀ z : (C.obj (k + 1)).Carrier, IsBoundary C k z → IsCycle C k z) ∧
      (∀ z : (C.obj (k + 1)).Carrier, IsCycle C k z → IsCycle D k ((φ.f (k + 1)).toFun z)) ∧
      (∀ z : (C.obj (k + 1)).Carrier, IsBoundary C k z → IsBoundary D k ((φ.f (k + 1)).toFun z))) ∧
    -- (2) Rational vanishing when integral homology map is zero
    (∀ (C D : ChainComplex) (φ : ChainMap C D) (k : Nat),
      IsTorsionFree (C.obj k) →
      InducedHomologyZero φ k →
      ∀ z : (C.obj (k + 1)).Carrier,
        IsRationalCycle C k z → IsRationalBoundary D k ((φ.f (k + 1)).toFun z)) ∧
    -- (3) Integral counterexample f : ℝP² → S²: zero on all H_{≥1}(−; ℤ), nonzero isomorphism on H_2(−; ℤ/2ℤ) = E²_{2,5}
    ((∀ k : Nat, InducedHomologyZero pinchIntMap k) ∧
      (¬ InducedHomologyZero pinchMod2Map 1) ∧
      (let g : (rp2Mod2Chain.obj 2).Carrier := ⟨1, by decide⟩
       IsCycle rp2Mod2Chain 1 g ∧
       ¬ IsBoundary s2Mod2Chain 1 ((pinchMod2Map.f 2).toFun g)) ∧
      (∀ y : (s2Mod2Chain.obj 2).Carrier,
        ∃ x : (rp2Mod2Chain.obj 2).Carrier,
          IsCycle rp2Mod2Chain 1 x ∧ (pinchMod2Map.f 2).toFun x = y ∧
          ∀ x' : (rp2Mod2Chain.obj 2).Carrier, (pinchMod2Map.f 2).toFun x' = y → x' = x)) ∧
    -- (4) AHSS filtration-jump nilpotence (F^N = 0) & non-zero single-step witness (N = 2, F ≠ 0)
    ((∀ (A : FilteredAbGroup) (F : AbHom A.grp A.grp),
        LowersFiltration A A F →
        ∀ x : A.grp.Carrier, iterEndo F A.level x = A.grp.zero) ∧
      (∃ (A : FilteredAbGroup) (F : AbHom A.grp A.grp),
        A.level = 2 ∧
        LowersFiltration A A F ∧
        ∃ x : A.grp.Carrier, F.toFun x ≠ A.grp.zero)) := by
  sorry

end OMA.S_mo_483928
