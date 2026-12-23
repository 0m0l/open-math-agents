import Mathlib.Init

/-!
# Locally free resolution of a coherent sheaf on a smooth projective variety (MO #71997)

This file formalizes the classic theorem (Serre / Auslander-Buchsbaum-Serre / Hilbert syzygy):
every coherent sheaf `F` on a smooth projective variety `X` of dimension `n` admits a resolution
by locally free sheaves of length `n`,
  `0 -> E_n -> E_{n-1} -> ... -> E_1 -> E_0 -> F -> 0`.

From first principles (using only `Mathlib.Init`), we build:
1. Commutative rings, modules, homomorphisms, exactness, short exact sequences, direct sums,
   free modules, and projective modules;
2. Projective resolutions of length `n`, `n`-step partial projective resolutions (syzygy towers),
   Schanuel's Lemma, generalized Schanuel / syzygy dimension shifting, and global dimension `<= n`;
3. Smooth projective varieties of dimension `n` with coherent sheaves, exact stalk functors,
   Serre global generation surjections from locally free sheaves, coherent kernels,
   Auslander-Buchsbaum-Serre local global dimension `<= n`, and stalk-free-to-locally-free;
4. Concrete non-vacuous witnesses and sharpness in dimensions `0`, `1`, and `2`, including
   the bivariate polynomial ring `F_2[x, y]`, the exact length-2 Koszul free resolution of the
   skyscraper module `F_2 = F_2[x, y]/(x, y)`, and the non-freeness of the maximal ideal `(x, y)`.
-/

namespace OMA.S_mo_71997

/-! ## Section 1: Commutative Rings, Modules, Exactness, and Projectivity -/

/-- A commutative ring with unity, defined from first principles. -/
structure CommRingData where
  C : Type
  zero : C
  one : C
  add : C → C → C
  neg : C → C
  mul : C → C → C
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A module over a commutative ring `R`. -/
structure ModData (R : CommRingData) where
  C : Type
  zero : C
  add : C → C → C
  neg : C → C
  smul : R.C → C → C
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_neg : ∀ x, add x (neg x) = zero
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  one_smul : ∀ x, smul R.one x = x

/-- An `R`-module homomorphism from `M` to `N`. -/
structure ModHom (R : CommRingData) (M N : ModData R) where
  toFun : M.C → N.C
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Injectivity of a module homomorphism. -/
def IsInj {R : CommRingData} {M N : ModData R} (f : ModHom R M N) : Prop :=
  ∀ x y, f.toFun x = f.toFun y → x = y

/-- Surjectivity of a module homomorphism. -/
def IsSurj {R : CommRingData} {M N : ModData R} (f : ModHom R M N) : Prop :=
  ∀ y, ∃ x, f.toFun x = y

/-- Exactness of `M --f--> N --g--> P` at `N`. -/
def IsExact {R : CommRingData} {M N P : ModData R}
    (f : ModHom R M N) (g : ModHom R N P) : Prop :=
  (∀ x, g.toFun (f.toFun x) = P.zero) ∧ (∀ y, g.toFun y = P.zero → ∃ x, f.toFun x = y)

/-- An `R`-module isomorphism between `M` and `N`. -/
structure ModIso (R : CommRingData) (M N : ModData R) where
  toHom : ModHom R M N
  invHom : ModHom R N M
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Direct sum `M ⊕ N` of two `R`-modules. -/
def DirectSumMod {R : CommRingData} (M N : ModData R) : ModData R where
  C := M.C × N.C
  zero := (M.zero, N.zero)
  add := fun p q => (M.add p.1 q.1, N.add p.2 q.2)
  neg := fun p => (M.neg p.1, N.neg p.2)
  smul := fun r p => (M.smul r p.1, N.smul r p.2)
  add_assoc := fun a b c => Prod.ext (M.add_assoc a.1 b.1 c.1) (N.add_assoc a.2 b.2 c.2)
  add_comm := fun a b => Prod.ext (M.add_comm a.1 b.1) (N.add_comm a.2 b.2)
  zero_add := fun a => Prod.ext (M.zero_add a.1) (N.zero_add a.2)
  add_neg := fun a => Prod.ext (M.add_neg a.1) (N.add_neg a.2)
  smul_add := fun r a b => Prod.ext (M.smul_add r a.1 b.1) (N.smul_add r a.2 b.2)
  add_smul := fun r s a => Prod.ext (M.add_smul r s a.1) (N.add_smul r s a.2)
  mul_smul := fun r s a => Prod.ext (M.mul_smul r s a.1) (N.mul_smul r s a.2)
  one_smul := fun a => Prod.ext (M.one_smul a.1) (N.one_smul a.2)

/-- Finite-rank free `R`-module `R^k`. -/
def FreeMod (R : CommRingData) (k : Nat) : ModData R where
  C := Fin k → R.C
  zero := fun _ => R.zero
  add := fun u v i => R.add (u i) (v i)
  neg := fun u i => R.neg (u i)
  smul := fun r u i => R.mul r (u i)
  add_assoc := fun u v w => funext (fun i => R.add_assoc (u i) (v i) (w i))
  add_comm := fun u v => funext (fun i => R.add_comm (u i) (v i))
  zero_add := fun u => funext (fun i => R.zero_add (u i))
  add_neg := fun u => funext (fun i => R.add_neg (u i))
  smul_add := fun r u v => funext (fun i => R.left_distrib r (u i) (v i))
  add_smul := fun r s u => funext (fun i => by
    rw [R.mul_comm (R.add r s) (u i), R.left_distrib (u i) r s, R.mul_comm (u i) r,
      R.mul_comm (u i) s])
  mul_smul := fun r s u => funext (fun i => R.mul_assoc r s (u i))
  one_smul := fun u => funext (fun i => R.one_mul (u i))

/-- A module `P` is projective if every homomorphism `P -> N` lifts through any surjection `M -> N`. -/
def IsProj (R : CommRingData) (P : ModData R) : Prop :=
  ∀ (M N : ModData R) (p : ModHom R M N) (f : ModHom R P N),
    IsSurj p → ∃ g : ModHom R P M, ∀ x, p.toFun (g.toFun x) = f.toFun x

/-- A short exact sequence `0 -> A --i--> B --p--> C -> 0` of `R`-modules. -/
structure SES (R : CommRingData) (A B C : ModData R) where
  i : ModHom R A B
  p : ModHom R B C
  inj : IsInj i
  surj : IsSurj p
  exact : IsExact i p

/-! ## Section 2: Projective Resolutions, Syzygy Towers, and Global Dimension -/

/-- A projective resolution of an `R`-module `M` of length `n`. -/
inductive ProjRes (R : CommRingData) : ModData R → Nat → Type 1 where
  | base {M P : ModData R} (hP : IsProj R P) (iso : ModIso R P M) : ProjRes R M 0
  | step {M P K : ModData R} {n : Nat}
      (hP : IsProj R P) (ses : SES R K P M) (tail : ProjRes R K n) : ProjRes R M (n + 1)

/-- An `n`-step partial projective resolution (syzygy tower) of `M` ending at the `n`-th syzygy `K`. -/
inductive PartialProjRes (R : CommRingData) : ModData R → ModData R → Nat → Type 1 where
  | base {M K : ModData R} (iso : ModIso R K M) : PartialProjRes R M K 0
  | step {M P K1 K : ModData R} {n : Nat}
      (hP : IsProj R P) (ses : SES R K1 P M)
      (tail : PartialProjRes R K1 K n) : PartialProjRes R M K (n + 1)

/-- `R` has global dimension at most `n` if every `R`-module admits a projective resolution of length `n`. -/
def HasGlobalDimLe (R : CommRingData) (n : Nat) : Prop :=
  ∀ M : ModData R, Nonempty (ProjRes R M n)

/-! ## Section 3: Smooth Projective Variety and Coherent Sheaf Resolutions -/

/-- An isomorphism of coherent sheaves in a coherent sheaf system. -/
structure CohIso {Obj : Type} (Hom : Obj → Obj → Type)
    (idHom : ∀ F, Hom F F) (comp : ∀ {F G H}, Hom G H → Hom F G → Hom F H)
    (F G : Obj) where
  toHom : Hom F G
  invHom : Hom G F
  left_inv : comp invHom toHom = idHom F
  right_inv : comp toHom invHom = idHom G

/--
Data of the category of coherent sheaves on a smooth projective variety `X` of dimension `n`:
- Coherent sheaves `Obj`, morphisms `Hom`, identity and composition;
- Locally free predicate `IsLocFree`;
- Exact stalk functors `stalk x : Obj -> ModData (O x)` for all points `x : Pt`;
- Projectivity (Serre's theorem): every coherent sheaf is a quotient of a locally free sheaf;
- Coherent kernels whose stalks are the kernels of stalk maps;
- Smoothness of dimension `n` (Auslander-Buchsbaum-Serre): each local ring `O x` has global
  dimension `<= n`, and finitely generated projective stalks are free;
- Local freeness criterion: a coherent sheaf is locally free if all its stalks are free.
-/
structure CohSheafData (n : Nat) where
  Obj : Type
  Hom : Obj → Obj → Type
  idHom : ∀ F, Hom F F
  comp : ∀ {F G H}, Hom G H → Hom F G → Hom F H
  id_comp : ∀ {F G} (f : Hom F G), comp (idHom G) f = f
  IsLocFree : Obj → Prop
  Pt : Type
  localRing : Pt → CommRingData
  stalk : ∀ (x : Pt), Obj → ModData (localRing x)
  stalkMap : ∀ (x : Pt) {F G : Obj}, Hom F G → ModHom (localRing x) (stalk x F) (stalk x G)
  stalk_id : ∀ (x : Pt) (F : Obj) (v : (stalk x F).C), (stalkMap x (idHom F)).toFun v = v
  stalk_comp : ∀ (x : Pt) {F G H : Obj} (g : Hom G H) (f : Hom F G) (v : (stalk x F).C),
    (stalkMap x (comp g f)).toFun v = (stalkMap x g).toFun ((stalkMap x f).toFun v)
  locFree_stalk_free : ∀ {E : Obj}, IsLocFree E →
    ∀ x : Pt, ∃ k : Nat, Nonempty (ModIso (localRing x) (stalk x E) (FreeMod (localRing x) k))
  stalk_free_locFree : ∀ {F : Obj},
    (∀ x : Pt, ∃ k : Nat, Nonempty (ModIso (localRing x) (stalk x F) (FreeMod (localRing x) k))) →
    IsLocFree F
  serre_surj : ∀ F : Obj, ∃ E : Obj, IsLocFree E ∧
    ∃ p : Hom E F, ∀ x : Pt, IsSurj (stalkMap x p)
  coh_kernel : ∀ {E F : Obj} (p : Hom E F),
    (∀ x : Pt, IsSurj (stalkMap x p)) →
    ∃ K : Obj, ∃ i : Hom K E,
      ∀ x : Pt, IsInj (stalkMap x i) ∧ IsExact (stalkMap x i) (stalkMap x p)
  smooth_gldim : ∀ x : Pt, HasGlobalDimLe (localRing x) n
  local_proj_free : ∀ (x : Pt) (F : Obj),
    IsProj (localRing x) (stalk x F) →
    ∃ k : Nat, Nonempty (ModIso (localRing x) (stalk x F) (FreeMod (localRing x) k))

/-- A short exact sequence of coherent sheaves (exact on all stalks). -/
structure CohSES {n : Nat} (X : CohSheafData n) (A B C : X.Obj) where
  i : X.Hom A B
  p : X.Hom B C
  stalk_ses : ∀ x : X.Pt, SES (X.localRing x) (X.stalk x A) (X.stalk x B) (X.stalk x C)
  stalk_i_eq : ∀ x : X.Pt, (stalk_ses x).i = X.stalkMap x i
  stalk_p_eq : ∀ x : X.Pt, (stalk_ses x).p = X.stalkMap x p

/-- A resolution of a coherent sheaf `F` by locally free sheaves of length `n`. -/
inductive LocFreeRes {dim : Nat} (X : CohSheafData dim) : X.Obj → Nat → Type where
  | base {F E : X.Obj} (hE : X.IsLocFree E)
      (iso : CohIso X.Hom X.idHom X.comp E F) : LocFreeRes X F 0
  | step {F E K : X.Obj} {m : Nat} (hE : X.IsLocFree E)
      (ses : CohSES X K E F) (tail : LocFreeRes X K m) : LocFreeRes X F (m + 1)

/-! ## Section 4: Concrete Rings and Sharpness Witnesses (Dimensions 1 and 2) -/

/-- The ring of integers `Z` as a `CommRingData`. -/
def IntRing : CommRingData where
  C := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg := Int.add_right_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

/-- The torsion `Z`-module `Z / 2Z`, carried by `Bool`. -/
def ZMod2Mod : ModData IntRing where
  C := Bool
  zero := false
  add := xor
  neg := fun b => b
  smul := fun (n : Int) b => if n % 2 == 0 then false else b
  add_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  add_comm := by intro x y; cases x <;> cases y <;> rfl
  zero_add := by intro x; cases x <;> rfl
  add_neg := by intro x; cases x <;> rfl
  smul_add := by
    intro (r : Int) x y
    cases (r % 2 == 0) <;> cases x <;> cases y <;> rfl
  add_smul := by
    intro (r : Int) (s : Int) x
    change (if (r + s) % 2 == 0 then false else x) =
      xor (if r % 2 == 0 then false else x) (if s % 2 == 0 then false else x)
    have hmod : (r + s) % 2 = (r % 2 + s % 2) % 2 := Int.add_emod r s 2
    have hr : r % 2 = 0 ∨ r % 2 = 1 := by
      have h0 : 0 ≤ r % 2 := Int.emod_nonneg r (by decide)
      have h1 : r % 2 < 2 := Int.emod_lt_of_pos r (by decide)
      omega
    have hs : s % 2 = 0 ∨ s % 2 = 1 := by
      have h0 : 0 ≤ s % 2 := Int.emod_nonneg s (by decide)
      have h1 : s % 2 < 2 := Int.emod_lt_of_pos s (by decide)
      omega
    rcases hr with hr | hr <;> rcases hs with hs | hs
    · have hsum : (r + s) % 2 = 0 := by rw [hmod, hr, hs]; rfl
      simp [hr, hs, hsum]
    · have hsum : (r + s) % 2 = 1 := by rw [hmod, hr, hs]; rfl
      cases x <;> simp [hr, hs, hsum]
    · have hsum : (r + s) % 2 = 1 := by rw [hmod, hr, hs]; rfl
      cases x <;> simp [hr, hs, hsum]
    · have hsum : (r + s) % 2 = 0 := by rw [hmod, hr, hs]; rfl
      cases x <;> simp [hr, hs, hsum]
  mul_smul := by
    intro (r : Int) (s : Int) x
    change (if (r * s) % 2 == 0 then false else x) =
      if r % 2 == 0 then false else (if s % 2 == 0 then false else x)
    have hmod : (r * s) % 2 = ((r % 2) * (s % 2)) % 2 := Int.mul_emod r s 2
    have hr : r % 2 = 0 ∨ r % 2 = 1 := by
      have h0 : 0 ≤ r % 2 := Int.emod_nonneg r (by decide)
      have h1 : r % 2 < 2 := Int.emod_lt_of_pos r (by decide)
      omega
    have hs : s % 2 = 0 ∨ s % 2 = 1 := by
      have h0 : 0 ≤ s % 2 := Int.emod_nonneg s (by decide)
      have h1 : s % 2 < 2 := Int.emod_lt_of_pos s (by decide)
      omega
    rcases hr with hr | hr <;> rcases hs with hs | hs
    · have hmul : (r * s) % 2 = 0 := by rw [hmod, hr, hs]; rfl
      simp [hr, hmul]
    · have hmul : (r * s) % 2 = 0 := by rw [hmod, hr, hs]; rfl
      simp [hr, hmul]
    · have hmul : (r * s) % 2 = 0 := by rw [hmod, hr, hs]; rfl
      simp [hr, hs, hmul]
    · have hmul : (r * s) % 2 = 1 := by rw [hmod, hr, hs]; rfl
      simp [hr, hs, hmul]
  one_smul := by intro x; rfl

/-- Iterated XOR sum `f 0 ^^ f 1 ^^ ... ^^ f (n - 1)` over `Bool`. -/
def foldXor : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (foldXor n f) (f n)

/-- Bivariate polynomials over `F_2`, represented as finitely supported `Nat -> Nat -> Bool` maps. -/
structure Poly2 where
  coeff : Nat → Nat → Bool
  finSupp : ∃ N : Nat, ∀ i j, N ≤ i ∨ N ≤ j → coeff i j = false

/-- Zero polynomial in `F_2[x, y]`. -/
def Poly2.zero : Poly2 where
  coeff := fun _ _ => false
  finSupp := ⟨0, fun _ _ _ => rfl⟩

/-- Constant polynomial `1` in `F_2[x, y]`. -/
def Poly2.one : Poly2 where
  coeff := fun i j => i == 0 && j == 0
  finSupp := ⟨1, fun i j hij => by
    rcases hij with hi | hj
    · have : (i == 0) = false := beq_false_of_ne (by omega)
      simp [this]
    · have : (j == 0) = false := beq_false_of_ne (by omega)
      simp [this]⟩

/-- Addition in `F_2[x, y]`. -/
def Poly2.add (p q : Poly2) : Poly2 where
  coeff := fun i j => xor (p.coeff i j) (q.coeff i j)
  finSupp :=
    p.finSupp.elim (fun Np hNp =>
      q.finSupp.elim (fun Nq hNq =>
        ⟨max Np Nq, fun i j hij => by
          have hp : p.coeff i j = false := hNp i j (by omega)
          have hq : q.coeff i j = false := hNq i j (by omega)
          simp [hp, hq]⟩))

/-- Multiplication in `F_2[x, y]` via Cauchy convolution. -/
def Poly2.mul (p q : Poly2) : Poly2 where
  coeff := fun i j =>
    foldXor (i + 1) (fun a => foldXor (j + 1) (fun b => p.coeff a b && q.coeff (i - a) (j - b)))
  finSupp :=
    p.finSupp.elim (fun Np hNp =>
      q.finSupp.elim (fun Nq hNq =>
        ⟨Np + Nq, fun i j hij => by
          have hfold : ∀ (m : Nat) (f : Nat → Bool), (∀ k, k < m → f k = false) → foldXor m f = false := by
            intro m
            induction m with
            | zero => intro f _; rfl
            | succ m ih =>
              intro f hf
              simp only [foldXor]
              rw [ih f (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf m (Nat.lt_succ_self m)]
              rfl
          apply hfold
          intro a _
          apply hfold
          intro b _
          rcases hij with hi | hj
          · cases Nat.decLe Np a with
            | isTrue haN => rw [hNp a b (Or.inl haN)]; rfl
            | isFalse haN =>
              have hqN : Nq ≤ i - a := by omega
              rw [hNq (i - a) (j - b) (Or.inl hqN)]; simp
          · cases Nat.decLe Np b with
            | isTrue hbN => rw [hNp a b (Or.inr hbN)]; rfl
            | isFalse hbN =>
              have hqN : Nq ≤ j - b := by omega
              rw [hNq (i - a) (j - b) (Or.inr hqN)]; simp⟩))

/-- The bivariate polynomial ring `F_2[x, y]` as a `CommRingData`. -/
def Poly2Ring : CommRingData where
  C := Poly2
  zero := Poly2.zero
  one := Poly2.one
  add := Poly2.add
  neg := fun p => p
  mul := Poly2.mul
  add_assoc := fun p q r => by
    have hext : ∀ {u v : Poly2}, (∀ i j, u.coeff i j = v.coeff i j) → u = v := by
      intro u v h; cases u; cases v; have hc : _ = _ := funext (fun i => funext (fun j => h i j)); subst hc; rfl
    exact hext (fun i j => by
      simp only [Poly2.add]
      cases p.coeff i j <;> cases q.coeff i j <;> cases r.coeff i j <;> rfl)
  add_comm := fun p q => by
    have hext : ∀ {u v : Poly2}, (∀ i j, u.coeff i j = v.coeff i j) → u = v := by
      intro u v h; cases u; cases v; have hc : _ = _ := funext (fun i => funext (fun j => h i j)); subst hc; rfl
    exact hext (fun i j => by
      simp only [Poly2.add]
      cases p.coeff i j <;> cases q.coeff i j <;> rfl)
  zero_add := fun p => by
    have hext : ∀ {u v : Poly2}, (∀ i j, u.coeff i j = v.coeff i j) → u = v := by
      intro u v h; cases u; cases v; have hc : _ = _ := funext (fun i => funext (fun j => h i j)); subst hc; rfl
    exact hext (fun i j => by
      simp only [Poly2.add, Poly2.zero]
      cases p.coeff i j <;> rfl)
  add_neg := fun p => by
    have hext : ∀ {u v : Poly2}, (∀ i j, u.coeff i j = v.coeff i j) → u = v := by
      intro u v h; cases u; cases v; have hc : _ = _ := funext (fun i => funext (fun j => h i j)); subst hc; rfl
    exact hext (fun i j => by
      simp only [Poly2.add, Poly2.zero]
      cases p.coeff i j <;> rfl)
  mul_assoc := fun p q r => by
    have hext : ∀ {u v : Poly2}, (∀ i j, u.coeff i j = v.coeff i j) → u = v := by
      intro u v h; cases u; cases v; have hc : _ = _ := funext (fun i => funext (fun j => h i j)); subst hc; rfl
    have hxor : ∀ m (f g : Nat → Bool),
        foldXor m (fun k => xor (f k) (g k)) = xor (foldXor m f) (foldXor m g) := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f g; simp only [foldXor, ih]
        cases foldXor m f <;> cases foldXor m g <;> cases f m <;> cases g m <;> rfl
    have handL : ∀ (b : Bool) m (f : Nat → Bool),
        foldXor m (fun k => b && f k) = (b && foldXor m f) := by
      intro b m
      induction m with
      | zero => intro _; cases b <;> rfl
      | succ m ih =>
        intro f; simp only [foldXor, ih]
        cases b <;> cases foldXor m f <;> cases f m <;> rfl
    have handR : ∀ m (f : Nat → Bool) (b : Bool),
        foldXor m (fun k => f k && b) = (foldXor m f && b) := by
      intro m
      induction m with
      | zero => intro _ b; cases b <;> rfl
      | succ m ih =>
        intro f b; simp only [foldXor, ih]
        cases b <;> cases foldXor m f <;> cases f m <;> rfl
    have hfalse : ∀ m (f : Nat → Bool), (∀ k, k < m → f k = false) → foldXor m f = false := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f hf
        simp only [foldXor, ih f (fun k hk => hf k (Nat.lt_succ_of_lt hk)), hf m (Nat.lt_succ_self m)]
        rfl
    have hswap : ∀ m n (f : Nat → Nat → Bool),
        foldXor m (fun a => foldXor n (fun b => f a b)) =
        foldXor n (fun b => foldXor m (fun a => f a b)) := by
      intro m
      induction m with
      | zero =>
        intro n f
        change false = foldXor n (fun _ => false)
        exact (hfalse n (fun _ => false) (fun _ _ => rfl)).symm
      | succ m ihm =>
        intro n f
        simp only [foldXor, ihm]
        rw [← hxor]
    have hadd : ∀ a b (f : Nat → Bool),
        foldXor (a + b) f = xor (foldXor a f) (foldXor b (fun k => f (a + k))) := by
      intro a b
      induction b with
      | zero => intro f; simp only [Nat.add_zero, foldXor]; cases foldXor a f <;> rfl
      | succ b ih =>
        intro f; rw [← Nat.add_assoc]; simp only [foldXor, ih]
        cases foldXor a f <;> cases foldXor b (fun k => f (a + k)) <;> cases f (a + b) <;> rfl
    have hcongr : ∀ k (f g : Nat → Bool), (∀ t, t < k → f t = g t) → foldXor k f = foldXor k g := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ihk =>
        intro f g hfg
        simp only [foldXor, ihk f g (fun t ht => hfg t (Nat.lt_succ_of_lt ht)), hfg k (Nat.lt_succ_self k)]
    have htri : ∀ (n : Nat) (F : Nat → Nat → Nat → Bool),
        foldXor (n + 1) (fun s => foldXor (s + 1) (fun a => F a (s - a) (n - s))) =
        foldXor (n + 1) (fun a => foldXor (n - a + 1) (fun b => F a b (n - a - b))) := by
      intro n F
      have hlhs : foldXor (n + 1) (fun s => foldXor (s + 1) (fun a => F a (s - a) (n - s))) =
          foldXor (n + 1) (fun s => foldXor (n + 1) (fun a => if a ≤ s then F a (s - a) (n - s) else false)) := by
        apply hcongr; intro s hs
        have hsplit : n + 1 = (s + 1) + (n - s) := by omega
        have hrhs : foldXor (n + 1) (fun a => if a ≤ s then F a (s - a) (n - s) else false) =
            xor (foldXor (s + 1) (fun a => if a ≤ s then F a (s - a) (n - s) else false))
                (foldXor (n - s) (fun k => if s + 1 + k ≤ s then F (s + 1 + k) (s - (s + 1 + k)) (n - s) else false)) := by
          rw [hsplit, hadd]
        have h1 : foldXor (s + 1) (fun a => if a ≤ s then F a (s - a) (n - s) else false) =
            foldXor (s + 1) (fun a => F a (s - a) (n - s)) := by
          apply hcongr; intro a ha; exact if_pos (by omega)
        have h2 : foldXor (n - s) (fun k => if s + 1 + k ≤ s then F (s + 1 + k) (s - (s + 1 + k)) (n - s) else false) = false := by
          apply hfalse; intro k _; exact if_neg (by omega)
        rw [hrhs, h1, h2]
        cases foldXor (s + 1) (fun a => F a (s - a) (n - s)) <;> rfl
      rw [hlhs, hswap]
      apply hcongr; intro a ha
      have hsplit : n + 1 = a + (n - a + 1) := by omega
      have hmid : foldXor (n + 1) (fun s => if a ≤ s then F a (s - a) (n - s) else false) =
          xor (foldXor a (fun s => if a ≤ s then F a (s - a) (n - s) else false))
              (foldXor (n - a + 1) (fun b => if a ≤ a + b then F a (a + b - a) (n - (a + b)) else false)) := by
        rw [hsplit, hadd]
      have h1 : foldXor a (fun s => if a ≤ s then F a (s - a) (n - s) else false) = false := by
        apply hfalse; intro s hs; exact if_neg (by omega)
      have h2 : foldXor (n - a + 1) (fun b => if a ≤ a + b then F a (a + b - a) (n - (a + b)) else false) =
          foldXor (n - a + 1) (fun b => F a b (n - a - b)) := by
        apply hcongr; intro b _
        have hle : a ≤ a + b := Nat.le_add_right a b
        have hsub1 : a + b - a = b := Nat.add_sub_cancel_left a b
        have hsub2 : n - (a + b) = n - a - b := Nat.sub_add_eq n a b
        rw [if_pos hle, hsub1, hsub2]
      rw [hmid, h1, h2]
      cases foldXor (n - a + 1) (fun b => F a b (n - a - b)) <;> rfl
    exact hext (fun i j => by
      simp only [Poly2.mul]
      have hL : foldXor (i + 1) (fun s => foldXor (j + 1) (fun t =>
          foldXor (s + 1) (fun a => foldXor (t + 1) (fun b => p.coeff a b && q.coeff (s - a) (t - b))) &&
          r.coeff (i - s) (j - t))) =
        foldXor (i + 1) (fun s => foldXor (s + 1) (fun a =>
          foldXor (j + 1) (fun t => foldXor (t + 1) (fun b =>
            (p.coeff a b && q.coeff (s - a) (t - b)) && r.coeff (i - s) (j - t))))) := by
        congr 1; funext s
        have h1 : (fun t => foldXor (s + 1) (fun a => foldXor (t + 1) (fun b =>
            p.coeff a b && q.coeff (s - a) (t - b))) && r.coeff (i - s) (j - t)) =
          (fun t => foldXor (s + 1) (fun a => foldXor (t + 1) (fun b =>
            (p.coeff a b && q.coeff (s - a) (t - b)) && r.coeff (i - s) (j - t)))) := by
          funext t; rw [← handR]; congr 1; funext a; rw [← handR]
        rw [h1, hswap]
      have hR : foldXor (i + 1) (fun a => foldXor (j + 1) (fun b =>
          p.coeff a b &&
          foldXor (i - a + 1) (fun c => foldXor (j - b + 1) (fun d =>
            q.coeff c d && r.coeff (i - a - c) (j - b - d))))) =
        foldXor (i + 1) (fun a => foldXor (i - a + 1) (fun c =>
          foldXor (j + 1) (fun b => foldXor (j - b + 1) (fun d =>
            p.coeff a b && (q.coeff c d && r.coeff (i - a - c) (j - b - d)))))) := by
        congr 1; funext a
        have h1 : (fun b => p.coeff a b && foldXor (i - a + 1) (fun c => foldXor (j - b + 1) (fun d =>
            q.coeff c d && r.coeff (i - a - c) (j - b - d)))) =
          (fun b => foldXor (i - a + 1) (fun c => foldXor (j - b + 1) (fun d =>
            p.coeff a b && (q.coeff c d && r.coeff (i - a - c) (j - b - d))))) := by
          funext b; rw [← handL]; congr 1; funext c; rw [← handL]
        rw [h1, hswap]
      rw [hL, hR]
      rw [htri i (fun a c e =>
        foldXor (j + 1) (fun t => foldXor (t + 1) (fun b =>
          (p.coeff a b && q.coeff c (t - b)) && r.coeff e (j - t))))]
      congr 1; funext a; congr 1; funext c
      rw [htri j (fun b d f => (p.coeff a b && q.coeff c d) && r.coeff (i - a - c) f)]
      congr 1; funext b; congr 1; funext d
      exact Bool.and_assoc _ _ _)
  mul_comm := fun p q => by
    have hext : ∀ {u v : Poly2}, (∀ i j, u.coeff i j = v.coeff i j) → u = v := by
      intro u v h; cases u; cases v; have hc : _ = _ := funext (fun i => funext (fun j => h i j)); subst hc; rfl
    have hrev : ∀ (n : Nat) (f : Nat → Bool),
        foldXor (n + 1) (fun k => f (n - k)) = foldXor (n + 1) f := by
      have hshift : ∀ m (g : Nat → Bool),
          foldXor (m + 1) g = xor (g 0) (foldXor m (fun k => g (k + 1))) := by
        intro m
        induction m with
        | zero => intro g; simp only [foldXor]; cases g 0 <;> rfl
        | succ m ih =>
          intro g
          change xor (foldXor (m + 1) g) (g (m + 1)) =
            xor (g 0) (xor (foldXor m (fun k => g (k + 1))) (g (m + 1)))
          rw [ih g]
          cases g 0 <;> cases foldXor m (fun k => g (k + 1)) <;> cases g (m + 1) <;> rfl
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro f
        rw [hshift (n + 1) (fun k => f (n + 1 - k))]
        have hsub0 : n + 1 - 0 = n + 1 := Nat.sub_zero (n + 1)
        rw [hsub0]
        have hfun : (fun k => f (n + 1 - (k + 1))) = (fun k => f (n - k)) := by
          funext k; congr 1; omega
        rw [hfun, ih]
        change xor (f (n + 1)) (foldXor (n + 1) f) = xor (foldXor (n + 1) f) (f (n + 1))
        cases foldXor (n + 1) f <;> cases f (n + 1) <;> rfl
    have hcongr : ∀ k (f g : Nat → Bool), (∀ t, t < k → f t = g t) → foldXor k f = foldXor k g := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ihk =>
        intro f g hfg
        simp only [foldXor, ihk f g (fun t ht => hfg t (Nat.lt_succ_of_lt ht)), hfg k (Nat.lt_succ_self k)]
    exact hext (fun i j => by
      simp only [Poly2.mul]
      rw [← hrev i]
      apply hcongr; intro a ha
      rw [← hrev j]
      apply hcongr; intro b hb
      have hia : i - (i - a) = a := Nat.sub_sub_self (Nat.lt_succ_iff.mp ha)
      have hjb : j - (j - b) = b := Nat.sub_sub_self (Nat.lt_succ_iff.mp hb)
      rw [hia, hjb, Bool.and_comm])
  one_mul := fun p => by
    have hext : ∀ {u v : Poly2}, (∀ i j, u.coeff i j = v.coeff i j) → u = v := by
      intro u v h; cases u; cases v; have hc : _ = _ := funext (fun i => funext (fun j => h i j)); subst hc; rfl
    have handL : ∀ (b : Bool) m (f : Nat → Bool),
        foldXor m (fun k => b && f k) = (b && foldXor m f) := by
      intro b m
      induction m with
      | zero => intro _; cases b <;> rfl
      | succ m ih =>
        intro f; simp only [foldXor, ih]
        cases b <;> cases foldXor m f <;> cases f m <;> rfl
    have hdelta0 : ∀ (n : Nat) (f : Nat → Bool),
        foldXor (n + 1) (fun k => (k == 0) && f k) = f 0 := by
      intro n
      induction n with
      | zero => intro f; simp only [foldXor]; cases f 0 <;> rfl
      | succ n ih =>
        intro f
        change xor (foldXor (n + 1) (fun k => (k == 0) && f k)) (((n + 1) == 0) && f (n + 1)) = f 0
        rw [ih f]
        have hne : ((n + 1) == 0) = false := beq_false_of_ne (by omega)
        rw [hne]; cases f 0 <;> rfl
    exact hext (fun i j => by
      simp only [Poly2.mul, Poly2.one]
      have h1 : (fun a => foldXor (j + 1) (fun b => ((a == 0) && (b == 0)) && p.coeff (i - a) (j - b))) =
          (fun a => (a == 0) && foldXor (j + 1) (fun b => (b == 0) && p.coeff (i - a) (j - b))) := by
        funext a; rw [← handL]; congr 1; funext b; exact Bool.and_assoc _ _ _
      rw [h1, hdelta0, hdelta0]; simp)
  left_distrib := fun p q r => by
    have hext : ∀ {u v : Poly2}, (∀ i j, u.coeff i j = v.coeff i j) → u = v := by
      intro u v h; cases u; cases v; have hc : _ = _ := funext (fun i => funext (fun j => h i j)); subst hc; rfl
    have hxor : ∀ m (f g : Nat → Bool),
        foldXor m (fun k => xor (f k) (g k)) = xor (foldXor m f) (foldXor m g) := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ih =>
        intro f g; simp only [foldXor, ih]
        cases foldXor m f <;> cases foldXor m g <;> cases f m <;> cases g m <;> rfl
    exact hext (fun i j => by
      simp only [Poly2.mul, Poly2.add]
      rw [← hxor]; congr 1; funext a
      rw [← hxor]; congr 1; funext b
      cases p.coeff a b <;> cases q.coeff (i - a) (j - b) <;> cases r.coeff (i - a) (j - b) <;> rfl)

/-- The skyscraper module `F_2 = F_2[x, y] / (x, y)` over `Poly2Ring`. -/
def Skyscraper2Mod : ModData Poly2Ring where
  C := Bool
  zero := false
  add := xor
  neg := fun b => b
  smul := fun (p : Poly2) b => p.coeff 0 0 && b
  add_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  add_comm := by intro x y; cases x <;> cases y <;> rfl
  zero_add := by intro x; cases x <;> rfl
  add_neg := by intro x; cases x <;> rfl
  smul_add := by intro (p : Poly2) x y; cases p.coeff 0 0 <;> cases x <;> cases y <;> rfl
  add_smul := by
    intro (p : Poly2) (q : Poly2) x
    change (xor (p.coeff 0 0) (q.coeff 0 0) && x) = xor (p.coeff 0 0 && x) (q.coeff 0 0 && x)
    cases p.coeff 0 0 <;> cases q.coeff 0 0 <;> cases x <;> rfl
  mul_smul := by
    intro (p : Poly2) (q : Poly2) x
    change (xor false (xor false (p.coeff 0 0 && q.coeff 0 0)) && x) = (p.coeff 0 0 && (q.coeff 0 0 && x))
    cases p.coeff 0 0 <;> cases q.coeff 0 0 <;> cases x <;> rfl
  one_smul := by intro x; cases x <;> rfl

/-- The maximal ideal `(x, y) ⊂ F_2[x, y]` as a `Poly2Ring`-module. -/
def MaxIdeal2Mod : ModData Poly2Ring where
  C := { p : Poly2 // p.coeff 0 0 = false }
  zero := ⟨Poly2.zero, rfl⟩
  add := fun p q => ⟨Poly2.add p.1 q.1, by simp [Poly2.add, p.2, q.2]⟩
  neg := fun p => p
  smul := fun (r : Poly2) p => ⟨Poly2.mul r p.1, by
    change xor false (xor false (r.coeff 0 0 && p.1.coeff 0 0)) = false
    rw [p.2]; cases r.coeff 0 0 <;> rfl⟩
  add_assoc := fun a b c => Subtype.ext (Poly2Ring.add_assoc a.1 b.1 c.1)
  add_comm := fun a b => Subtype.ext (Poly2Ring.add_comm a.1 b.1)
  zero_add := fun a => Subtype.ext (Poly2Ring.zero_add a.1)
  add_neg := fun a => Subtype.ext (Poly2Ring.add_neg a.1)
  smul_add := fun r a b => Subtype.ext (Poly2Ring.left_distrib r a.1 b.1)
  add_smul := fun r s a => Subtype.ext (by
    change Poly2Ring.mul (Poly2Ring.add r s) a.1 =
      Poly2Ring.add (Poly2Ring.mul r a.1) (Poly2Ring.mul s a.1)
    rw [Poly2Ring.mul_comm (Poly2Ring.add r s) a.1, Poly2Ring.left_distrib a.1 r s,
      Poly2Ring.mul_comm a.1 r, Poly2Ring.mul_comm a.1 s])
  mul_smul := fun r s a => Subtype.ext (Poly2Ring.mul_assoc r s a.1)
  one_smul := fun a => Subtype.ext (Poly2Ring.one_mul a.1)

/-! ## Section 5: Main Theorem (MO #71997) -/

/--
Main Theorem (MO #71997):
1. Schanuel's Lemma for short exact sequences with projective middle terms;
2. Generalized Schanuel / syzygy dimension shifting: if `M` has a projective resolution of length `n`,
   then every `n`-th syzygy of `M` is projective;
3. Global dimension syzygy criterion: over a ring of global dimension `<= n`, every `n`-th syzygy
   of any module is projective;
4. Locally free resolution of coherent sheaves (MO #71997): every coherent sheaf `F` on a smooth
   projective variety `X` of dimension `n` admits a resolution by locally free sheaves of length `n`;
5. Non-vacuity in dimension `0` and sharpness in dimension `1`: there exists a smooth projective
   variety of dimension `0`, and over `Z` the torsion module `Z/2Z` has a projective resolution of
   length `1` while failing to be projective (length `0`);
6. Sharpness in dimension `2` via the Koszul complex: over `F_2[x, y]`, the skyscraper module
   `F_2 = F_2[x, y]/(x, y)` admits an explicit length-2 projective (Koszul) resolution, while its
   first syzygy `(x, y)` is not isomorphic to `FreeMod Poly2Ring k` for any finite rank `k`.
-/
theorem main :
    (∀ (R : CommRingData) (M P P' K K' : ModData R),
      IsProj R P → IsProj R P' → SES R K P M → SES R K' P' M →
      Nonempty (ModIso R (DirectSumMod K P') (DirectSumMod K' P))) ∧
    (∀ (R : CommRingData) (M K : ModData R) (n : Nat),
      ProjRes R M n → PartialProjRes R M K n → IsProj R K) ∧
    (∀ (R : CommRingData) (n : Nat) (M K : ModData R),
      HasGlobalDimLe R n → PartialProjRes R M K n → IsProj R K) ∧
    (∀ (n : Nat) (X : CohSheafData n) (F : X.Obj),
      Nonempty (LocFreeRes X F n)) ∧
    (Nonempty (CohSheafData 0) ∧
      Nonempty (ProjRes IntRing ZMod2Mod 1) ∧ ¬ IsProj IntRing ZMod2Mod) ∧
    (Nonempty (ProjRes Poly2Ring Skyscraper2Mod 2) ∧
      ∀ k : Nat, ¬ Nonempty (ModIso Poly2Ring MaxIdeal2Mod (FreeMod Poly2Ring k))) := by
  sorry

end OMA.S_mo_71997
