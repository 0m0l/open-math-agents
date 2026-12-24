import Mathlib.Init

/-!
# Existence of 2-Connections on Principal Lie 2-Bundles (MO-426197)

Formalizes the higher gauge theory answer to MathOverflow 426197
("Given a Lie 2-group G does every principal G 2-bundle admit a 2-connection?"):

1. **Principal G 1-Bundles**: Every principal G-bundle cocycle over a cover with a
   partition of unity admits a 1-connection via partition-of-unity gluing of
   Maurer-Cartan 1-forms.
2. **Higher Abelian Lie n-Groups (All n >= 1)**: Every principal B^(n-1)A n-bundle
   (modeled by a closed Cech n-cocycle of logarithmic 1-forms) admits a Deligne
   n-connection via the Cech partition-of-unity contracting homotopy, yielding a
   globally defined closed (n+1)-curvature.
3. **Principal String-Type 2-Bundles (Waldorf String Connections)**: Every principal
   G-bundle lifted by a Chern-Simons transgression gerbe admits a String 2-connection
   (A_i, a_ij, B_i) whose twisted 3-curvature H_i = d B_i + cs_i is global and
   satisfies the Green-Schwarz Bianchi identity d H_i = p_i.
4. **Fake-Flatness Obstruction**: For a central-extension Lie 2-group with vanishing
   crossed-module differential t_* = 0, Stokes' theorem on a 2-patch cover obstructs
   fake-flat 2-connections whenever the underlying 1-bundle has non-zero first Chern
   period, even though a general (non-fake-flat) 2-connection exists.
-/

namespace OMA.S_mo_426197

/-- An abelian group structure used for differential forms and Lie algebras. -/
structure AbGroup where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  neg_add_cancel : ∀ a, add (neg a) a = zero

/-- Subtraction in an abelian group. -/
def AbGroup.sub (A : AbGroup) (a b : A.Carrier) : A.Carrier :=
  A.add a (A.neg b)

/-- Finite list sum in an abelian group. -/
def AbGroup.sumList (A : AbGroup) : List A.Carrier → A.Carrier
  | [] => A.zero
  | x :: xs => A.add x (A.sumList xs)

/-- A group structure modeling a Lie structure group G. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one

/-- A smooth partition of unity acting linearly on forms over an open cover `I`. -/
structure PartOfUnity (I : Type) (A : AbGroup) where
  cover : List I
  weight : I → A.Carrier → A.Carrier
  weight_zero : ∀ α, weight α A.zero = A.zero
  weight_add : ∀ α x y, weight α (A.add x y) = A.add (weight α x) (weight α y)
  weight_neg : ∀ α x, weight α (A.neg x) = A.neg (weight α x)
  sum_weight : ∀ x, A.sumList (cover.map (fun α => weight α x)) = x

/-- Context for a principal G 1-bundle given by transition cocycles and Maurer-Cartan forms. -/
structure Principal1BundleCtx (I : Type) where
  G : Grp
  gAlg : AbGroup
  pou : PartOfUnity I gAlg
  ad : G.Carrier → gAlg.Carrier → gAlg.Carrier
  ad_zero : ∀ g, ad g gAlg.zero = gAlg.zero
  ad_add : ∀ g x y, ad g (gAlg.add x y) = gAlg.add (ad g x) (ad g y)
  ad_weight : ∀ g α x, ad g (pou.weight α x) = pou.weight α (ad g x)
  gCocycle : I → I → G.Carrier
  mcForm : I → I → gAlg.Carrier
  mc_cocycle : ∀ i j k,
    mcForm i k = gAlg.add (ad (G.inv (gCocycle j k)) (mcForm i j)) (mcForm j k)

/-- A connection on a principal G 1-bundle satisfying the local gauge transformation law. -/
structure Principal1Conn {I : Type} (ctx : Principal1BundleCtx I) where
  A : I → ctx.gAlg.Carrier
  gauge_law : ∀ j k,
    A k = ctx.gAlg.add (ctx.ad (ctx.G.inv (ctx.gCocycle j k)) (A j)) (ctx.mcForm j k)

/-- Simplicial face map `Fin (p + 1) -> Fin (p + 2)` skipping index `r`. -/
def face {p : Nat} (r : Fin (p + 2)) (j : Fin (p + 1)) : Fin (p + 2) :=
  if j.val < r.val then
    ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (p + 1))⟩
  else
    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

/-- Recursive alternating sum `f 0 - f 1 + f 2 - ...` in an abelian group. -/
def altSum (A : AbGroup) : ∀ {m : Nat}, (Fin m → A.Carrier) → A.Carrier
  | 0, _ => A.zero
  | _ + 1, f => A.add (f ⟨0, Nat.zero_lt_succ _⟩) (A.neg (altSum A (fun i => f i.succ)))

/-- Cech p-cochain on cover `I` with values in an abelian group `A`. -/
def CechCochain (I : Type) (A : AbGroup) (p : Nat) : Type :=
  (Fin (p + 1) → I) → A.Carrier

/-- Cech coboundary operator `delta : C^p(I, A) -> C^(p+1)(I, A)`. -/
def cechDelta {I : Type} (A : AbGroup) (p : Nat) (c : CechCochain I A p) :
    CechCochain I A (p + 1) :=
  fun σ => altSum A (fun r : Fin (p + 2) => c (fun j => σ (face r j)))

/-- Differential-algebraic Cech-de Rham complex with partitions of unity in every degree. -/
structure CechDeRhamCtx (I : Type) where
  forms : Nat → AbGroup
  pou : ∀ k, PartOfUnity I (forms k)
  d : ∀ k, (forms k).Carrier → (forms (k + 1)).Carrier
  d_zero : ∀ k, d k (forms k).zero = (forms (k + 1)).zero
  d_add : ∀ k x y, d k ((forms k).add x y) = (forms (k + 1)).add (d k x) (d k y)
  d_neg : ∀ k x, d k ((forms k).neg x) = (forms (k + 1)).neg (d k x)
  dd_zero : ∀ k x, d (k + 1) (d k x) = (forms (k + 2)).zero

/-- Degreewise exterior derivative acting on Cech p-cochains of k-forms. -/
def dCochain {I : Type} (ctx : CechDeRhamCtx I) (k p : Nat)
    (c : CechCochain I (ctx.forms k) p) : CechCochain I (ctx.forms (k + 1)) p :=
  fun σ => ctx.d k (c σ)

/-- A Deligne (m+1)-connection on a closed Cech (m+1)-cocycle `theta` of 1-forms. -/
structure DeligneNConn {I : Type} (ctx : CechDeRhamCtx I) (m : Nat)
    (theta : CechCochain I (ctx.forms 1) (m + 1)) where
  omega : ∀ (p k : Nat), p + k = m + 1 → 1 ≤ k → CechCochain I (ctx.forms k) p
  top_law : ∀ σ,
    cechDelta (ctx.forms 1) m (omega m 1 rfl (Nat.le_refl 1)) σ = theta σ
  step_law : ∀ (p k : Nat) (h1 : (p + 1) + k = m + 1) (h2 : p + (k + 1) = m + 1)
      (hk : 1 ≤ k) (σ : Fin (p + 2) → I),
    cechDelta (ctx.forms (k + 1)) p (omega p (k + 1) h2 (Nat.succ_le_succ (Nat.zero_le k))) σ =
      dCochain ctx k (p + 1) (omega (p + 1) k h1 hk) σ

/-- The top (m+2)-curvature of a Deligne (m+1)-connection. -/
def deligneCurvature {I : Type} {ctx : CechDeRhamCtx I} {m : Nat}
    {theta : CechCochain I (ctx.forms 1) (m + 1)}
    (conn : DeligneNConn ctx m theta) : CechCochain I (ctx.forms (m + 2)) 0 :=
  dCochain ctx (m + 1) 0
    (conn.omega 0 (m + 1) (Nat.zero_add (m + 1)) (Nat.succ_le_succ (Nat.zero_le m)))

/-- Context for a principal String-type 2-bundle: a G-bundle lifted by a
    Chern-Simons transgression gerbe. -/
structure StringBundleCtx (I : Type) where
  base : Principal1BundleCtx I
  cdr : CechDeRhamCtx I
  cs : Principal1Conn base → CechCochain I (cdr.forms 3) 0
  pontryagin : Principal1Conn base → CechCochain I (cdr.forms 4) 0
  tr : Principal1Conn base → CechCochain I (cdr.forms 2) 1
  gerbeTheta : Principal1Conn base → CechCochain I (cdr.forms 1) 2
  d_cs : ∀ A σ, dCochain cdr 3 0 (cs A) σ = pontryagin A σ
  d_tr : ∀ A σ, dCochain cdr 2 1 (tr A) σ = cechDelta (cdr.forms 3) 0 (cs A) σ
  delta_theta : ∀ A σ, cechDelta (cdr.forms 1) 2 (gerbeTheta A) σ = (cdr.forms 1).zero
  d_theta : ∀ A σ, dCochain cdr 1 2 (gerbeTheta A) σ = cechDelta (cdr.forms 2) 1 (tr A) σ

/-- A Waldorf String 2-connection `(A_i, a_ij, B_i)` on a principal String-type 2-bundle. -/
structure String2Conn {I : Type} (ctx : StringBundleCtx I) where
  conn1 : Principal1Conn ctx.base
  connective : CechCochain I (ctx.cdr.forms 1) 1
  curving : CechCochain I (ctx.cdr.forms 2) 0
  connective_law : ∀ σ,
    cechDelta (ctx.cdr.forms 1) 1 connective σ = ctx.gerbeTheta conn1 σ
  curving_law : ∀ σ,
    cechDelta (ctx.cdr.forms 2) 0 curving σ =
      (ctx.cdr.forms 2).sub (dCochain ctx.cdr 1 1 connective σ) (ctx.tr conn1 σ)

/-- The twisted 3-curvature `H_i = d B_i + cs_i(A)` of a String 2-connection. -/
def stringCurvature {I : Type} {ctx : StringBundleCtx I} (S : String2Conn ctx) :
    CechCochain I (ctx.cdr.forms 3) 0 :=
  fun σ => (ctx.cdr.forms 3).add (dCochain ctx.cdr 2 0 S.curving σ) (ctx.cs S.conn1 σ)

/-- A 2-patch principal 2-bundle for a central-extension Lie 2-group (t_* : h -> g)
    equipped with hemisphere integration obeying Stokes' theorem. -/
structure TwoPatch2Bundle where
  form1Patch : Bool → AbGroup
  form1Overlap : AbGroup
  form2Patch : Bool → AbGroup
  form2Gerbe : Bool → AbGroup
  res1 : ∀ i : Bool, (form1Patch i).Carrier → form1Overlap.Carrier
  d1 : ∀ i : Bool, (form1Patch i).Carrier → (form2Patch i).Carrier
  tMap : ∀ i : Bool, (form2Gerbe i).Carrier → (form2Patch i).Carrier
  theta1 : form1Overlap.Carrier
  int2 : ∀ i : Bool, (form2Patch i).Carrier → Int
  int1 : form1Overlap.Carrier → Int
  int2_zero : ∀ i, int2 i (form2Patch i).zero = 0
  int1_sub : ∀ x y, int1 (form1Overlap.sub x y) = int1 x - int1 y
  stokes_false : ∀ A0, int2 false (d1 false A0) = int1 (res1 false A0)
  stokes_true : ∀ A1, int2 true (d1 true A1) = -(int1 (res1 true A1))

/-- A general (not necessarily fake-flat) 2-connection on a 2-patch 2-bundle. -/
structure TwoPatchGeneral2Conn (ctx : TwoPatch2Bundle) where
  A : ∀ i : Bool, (ctx.form1Patch i).Carrier
  B : ∀ i : Bool, (ctx.form2Gerbe i).Carrier
  gauge_law : ctx.form1Overlap.sub (ctx.res1 true (A true)) (ctx.res1 false (A false)) = ctx.theta1

/-- A fake-flat 2-connection additionally satisfies `d A_i + t_*(B_i) = 0` on every patch. -/
structure TwoPatchFakeFlat2Conn (ctx : TwoPatch2Bundle) extends TwoPatchGeneral2Conn ctx where
  fake_flat : ∀ i : Bool,
    (ctx.form2Patch i).add (ctx.d1 i (A i)) (ctx.tMap i (B i)) = (ctx.form2Patch i).zero

/-- Main theorem answering MO-426197:
    1. Every principal G 1-bundle over a cover with a partition of unity admits a 1-connection.
    2. For every n = m + 1 >= 1, every closed Cech n-cocycle of 1-forms admits a Deligne
       n-connection with globally defined closed (n+1)-curvature.
    3. Every principal String-type 2-bundle admits a Waldorf String 2-connection whose
       twisted 3-curvature is global and obeys the Green-Schwarz Bianchi identity.
    4. For central-extension Lie 2-groups (t_* = 0), Stokes' theorem obstructs fake-flat
       2-connections whenever the first Chern period is non-zero, and an explicit 2-patch
       Hopf-type model realizes both existence of a general 2-connection and non-existence
       of any fake-flat 2-connection. -/
theorem main :
    (∀ (I : Type) (ctx : Principal1BundleCtx I), Nonempty (Principal1Conn ctx)) ∧
    (∀ (I : Type) (ctx : CechDeRhamCtx I) (m : Nat)
        (theta : CechCochain I (ctx.forms 1) (m + 1)),
      (∀ σ, cechDelta (ctx.forms 1) (m + 1) theta σ = (ctx.forms 1).zero) →
      (∀ σ, dCochain ctx 1 (m + 1) theta σ = (ctx.forms 2).zero) →
      ∃ conn : DeligneNConn ctx m theta,
        (∀ σ, cechDelta (ctx.forms (m + 2)) 0 (deligneCurvature conn) σ =
          (ctx.forms (m + 2)).zero) ∧
        (∀ σ, dCochain ctx (m + 2) 0 (deligneCurvature conn) σ =
          (ctx.forms (m + 3)).zero)) ∧
    (∀ (I : Type) (ctx : StringBundleCtx I),
      ∃ S : String2Conn ctx,
        (∀ σ, cechDelta (ctx.cdr.forms 3) 0 (stringCurvature S) σ =
          (ctx.cdr.forms 3).zero) ∧
        (∀ σ, dCochain ctx.cdr 3 0 (stringCurvature S) σ =
          ctx.pontryagin S.conn1 σ)) ∧
    ((∀ (ctx : TwoPatch2Bundle),
        (∀ i b, ctx.tMap i b = (ctx.form2Patch i).zero) →
        ctx.int1 ctx.theta1 ≠ 0 →
        ¬ Nonempty (TwoPatchFakeFlat2Conn ctx)) ∧
     (∃ ctx : TwoPatch2Bundle,
        (∀ i b, ctx.tMap i b = (ctx.form2Patch i).zero) ∧
        ctx.int1 ctx.theta1 ≠ 0 ∧
        Nonempty (TwoPatchGeneral2Conn ctx) ∧
        ¬ Nonempty (TwoPatchFakeFlat2Conn ctx))) := by
  sorry

end OMA.S_mo_426197
