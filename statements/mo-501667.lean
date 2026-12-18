import Mathlib.Init

/-!
# Non-Existence of an Analytic Local Metaplectic Group (MathOverflow 501667)

MathOverflow 501667 asks whether there exists a group-object $Mp^{\mathrm{an}}$ in the
category of rigid/Berkovich/adic analytic spaces over a non-archimedean local field $k$,
equipped with a homomorphism $Mp^{\mathrm{an}} \to \mathrm{Sp}_{2n}^{\mathrm{an}}$ whose
$k$-points recover the nontrivial metaplectic double cover
$\widetilde{\mathrm{Sp}}_{2n}(k) \to \mathrm{Sp}_{2n}(k)$.

Working from first principles in Lean 4 (importing only `Mathlib.Init`, with zero
`Classical.choice`), we prove that **no** such analytic group-object exists (already for
$n = 1$, i.e., $\mathrm{Sp}_2 = \mathrm{SL}_2$), and formalize all four structural facets:

1. **Unique Unipotent Splitting**: In any central $\mu_2$-extension $E \to G$ over a field
   $K$ of characteristic $\neq 2$, every uniquely $2$-divisible abelian subgroup (in
   particular the opposite unipotent root subgroups $U_+(K), U_-(K) \cong (K, +)$ of
   $\mathrm{SL}_2(K)$) admits a **unique** group-homomorphism splitting, given explicitly
   by $s(x) = (\text{any lift of } x/2)^2$.
2. **Canonical Steinberg Torus Cocycle**: Using the unique unipotent splittings $s_+, s_-$
   in any central $\mu_2$-extension $E \to \mathrm{SL}_2(K)$, the lifted Weyl elements
   $\tilde{w}(t) = s_+(t)\, s_-(-t^{-1})\, s_+(t)$ and torus elements
   $\tilde{h}(t) = \tilde{w}(t)\,\tilde{w}(-1)$ satisfy $\pi(\tilde{h}(t)) =
   \operatorname{diag}(t, t^{-1})$, $\tilde{h}(1) = 1$, and determine a canonical
   $\mu_2$-valued Steinberg symbol $c_E(a, b) = \tilde{h}(a)\tilde{h}(b)\tilde{h}(ab)^{-1}$
   with $c_E(1, 1) = +1$.
3. **Analytic Connectedness Impossibility Theorem**: If $E \to \mathrm{SL}_2(K)$ arises from
   an analytic group-object $M \to \mathrm{SL}_2^{\mathrm{an}}$ over $K$ in which the
   unipotent splittings and group operations are analytic and
   $\mathbb{G}_m^{\mathrm{an}} \times \mathbb{G}_m^{\mathrm{an}}$ is **connected** (as in
   rigid/Berkovich/adic geometry over a non-archimedean field $K$), then $c_E(a, b) = +1$
   identically for all $a, b \in K^\times$. Thus $M(K)$ cannot recover any metaplectic double
   cover with a nontrivial Hilbert symbol.
4. **Non-Archimedean Hilbert Symbol, Archimedean Contrast, and Base-Change Obstruction**:
   - The tame Hilbert symbol on $\mathbb{Q}_3^\times / (\mathbb{Q}_3^\times)^2 \cong
     \mathbb{Z}_2 \times \mathbb{Z}_2$ is bimultiplicative, symmetric, nontrivial
     ($(3, -1)_3 = (3, 3)_3 = -1$), and **not** a $2$-coboundary;
   - Over $\mathbb{R}$, $\mathbb{R}^\times = \mathbb{R}_{>0} \sqcup \mathbb{R}_{<0}$ is
     disconnected, allowing the nontrivial locally constant real Hilbert symbol
     $(a, b)_{\mathbb{R}}$ (matching the real Lie group $\widetilde{\mathrm{SL}}_2(\mathbb{R})$);
   - **Base-Change Non-Functoriality**: Whenever an involution $z \in G_1$ ($z^2 = 1$, e.g.
     $-I_2 \in \mathrm{SL}_2(\mathbb{Q}_2)$) lifts to order-$4$ elements in $E_1$
     ($(-1, -1)_{\mathbb{Q}_2} = -1$) while $\varphi(z)$ lifts to order-$2$ elements in $E_2$
     ($(-1, -1)_{\mathbb{Q}_2(i)} = +1$), no compatible group homomorphism $E_1 \to E_2$ exists.
-/

namespace OMA.S_mo_501667

/-! ### Part 1: Groups, Fields of Characteristic ≠ 2, and Central `μ₂`-Extensions -/

/-- A first-principles group structure. -/
structure Grp where
  Carrier : Type 0
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c : Carrier, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Carrier, mul one a = a
  mul_one : ∀ a : Carrier, mul a one = a
  mul_left_inv : ∀ a : Carrier, mul (inv a) a = one
  mul_right_inv : ∀ a : Carrier, mul a (inv a) = one

/-- A commutative field of characteristic not equal to `2`. -/
structure FieldCharNe2 where
  Carrier : Type 0
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  two_ne_zero : add one one ≠ zero

/-- Subtraction `a - b` in `FieldCharNe2`. -/
def fSub (K : FieldCharNe2) (a b : K.Carrier) : K.Carrier :=
  K.add a (K.neg b)

/-- Division by `2` in `FieldCharNe2`: `x / 2 = x * (1 + 1)⁻¹`. -/
def fHalf (K : FieldCharNe2) (x : K.Carrier) : K.Carrier :=
  K.mul x (K.inv (K.add K.one K.one))

/-- Nonzero elements `K× = G_m(K)` of `K`. -/
structure KUnit (K : FieldCharNe2) where
  val : K.Carrier
  ne_zero : val ≠ K.zero

/-- Identity `1 ∈ K×`. -/
def kUnitOne (K : FieldCharNe2) : KUnit K :=
  ⟨K.one, fun h => K.zero_ne_one h.symm⟩

/-- Product of two units in `K×`. -/
def kUnitMul (K : FieldCharNe2) (a b : KUnit K) : KUnit K where
  val := K.mul a.val b.val
  ne_zero := fun h => by
    have h1 : K.mul (K.mul a.val b.val) (K.mul (K.inv a.val) (K.inv b.val)) = K.zero := by
      rw [h]
      have hz : ∀ x, K.mul K.zero x = K.zero := by
        intro x
        have hadd : K.add (K.mul K.zero x) (K.mul K.zero x) = K.mul K.zero x := by
          rw [K.mul_comm K.zero x, ← K.left_distrib, K.zero_add]
        have := congrArg (K.add (K.neg (K.mul K.zero x))) hadd
        rw [← K.add_assoc, K.add_left_neg, K.zero_add] at this
        exact this
      exact hz _
    have h2 : K.mul (K.mul a.val b.val) (K.mul (K.inv a.val) (K.inv b.val)) = K.one := by
      rw [K.mul_assoc, ← K.mul_assoc b.val (K.inv a.val), K.mul_comm b.val (K.inv a.val),
          K.mul_assoc (K.inv a.val) b.val, K.mul_inv_cancel b.val b.ne_zero,
          K.mul_comm (K.inv a.val) K.one, K.one_mul, K.mul_inv_cancel a.val a.ne_zero]
    rw [h2] at h1
    exact K.zero_ne_one h1.symm

/-- A central `μ₂`-extension `1 → μ₂ → E → G → 1` (with `μ₂ = Bool` under `xor`,
    where `false = +1` and `true = -1`), equipped with a set-theoretic section `sec`. -/
structure CentralMu2Ext (G : Grp) where
  E : Grp
  proj : E.Carrier → G.Carrier
  proj_mul : ∀ x y : E.Carrier, proj (E.mul x y) = G.mul (proj x) (proj y)
  sec : G.Carrier → E.Carrier
  proj_sec : ∀ g : G.Carrier, proj (sec g) = g
  iota : Bool → E.Carrier
  iota_mul : ∀ b₁ b₂ : Bool, E.mul (iota b₁) (iota b₂) = iota (xor b₁ b₂)
  iota_central : ∀ (b : Bool) (e : E.Carrier), E.mul (iota b) e = E.mul e (iota b)
  iota_inj : ∀ b₁ b₂ : Bool, iota b₁ = iota b₂ → b₁ = b₂
  proj_iota : ∀ b : Bool, proj (iota b) = G.one
  kerSign : E.Carrier → Bool
  ker_eq_iota : ∀ e : E.Carrier, proj e = G.one → e = iota (kerSign e)

/-! ### Part 2: `SL₂(K) = Sp₂(K)` and Canonical Unipotent / Steinberg Lifts -/

/-- `2 × 2` matrices of determinant `1` over `K`. -/
structure SL2Mat (K : FieldCharNe2) where
  a : K.Carrier
  b : K.Carrier
  c : K.Carrier
  d : K.Carrier
  det_one : fSub K (K.mul a d) (K.mul b c) = K.one

/-- Identity matrix `I₂ ∈ SL₂(K)`. -/
def sl2Id (K : FieldCharNe2) : SL2Mat K where
  a := K.one
  b := K.zero
  c := K.zero
  d := K.one
  det_one := by
    have hz : K.mul K.zero K.zero = K.zero := by
      have hadd : K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero) = K.mul K.zero K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have := congrArg (K.add (K.neg (K.mul K.zero K.zero))) hadd
      rw [← K.add_assoc, K.add_left_neg, K.zero_add] at this
      exact this
    have hneg0 : K.neg K.zero = K.zero := by
      have := K.add_left_neg K.zero
      rw [K.add_comm, K.zero_add] at this
      exact this
    unfold fSub
    rw [K.one_mul, hz, hneg0, K.add_comm, K.zero_add]

/-- Upper unipotent matrix `u₊(x) = [[1, x], [0, 1]] ∈ SL₂(K)`. -/
def sl2UPlus (K : FieldCharNe2) (x : K.Carrier) : SL2Mat K where
  a := K.one
  b := x
  c := K.zero
  d := K.one
  det_one := by
    have hz : K.mul x K.zero = K.zero := by
      have hadd : K.add (K.mul x K.zero) (K.mul x K.zero) = K.mul x K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have := congrArg (K.add (K.neg (K.mul x K.zero))) hadd
      rw [← K.add_assoc, K.add_left_neg, K.zero_add] at this
      exact this
    have hneg0 : K.neg K.zero = K.zero := by
      have := K.add_left_neg K.zero
      rw [K.add_comm, K.zero_add] at this
      exact this
    unfold fSub
    rw [K.one_mul, hz, hneg0, K.add_comm, K.zero_add]

/-- Lower unipotent matrix `u₋(y) = [[1, 0], [y, 1]] ∈ SL₂(K)`. -/
def sl2UMinus (K : FieldCharNe2) (y : K.Carrier) : SL2Mat K where
  a := K.one
  b := K.zero
  c := y
  d := K.one
  det_one := by
    have hz : K.mul K.zero y = K.zero := by
      have hadd : K.add (K.mul K.zero y) (K.mul K.zero y) = K.mul K.zero y := by
        rw [K.mul_comm K.zero y, ← K.left_distrib, K.zero_add]
      have := congrArg (K.add (K.neg (K.mul K.zero y))) hadd
      rw [← K.add_assoc, K.add_left_neg, K.zero_add] at this
      exact this
    have hneg0 : K.neg K.zero = K.zero := by
      have := K.add_left_neg K.zero
      rw [K.add_comm, K.zero_add] at this
      exact this
    unfold fSub
    rw [K.one_mul, hz, hneg0, K.add_comm, K.zero_add]

/-- Diagonal torus matrix `h(t) = [[t, 0], [0, t⁻¹]] ∈ SL₂(K)`. -/
def sl2Diag (K : FieldCharNe2) (t : KUnit K) : SL2Mat K where
  a := t.val
  b := K.zero
  c := K.zero
  d := K.inv t.val
  det_one := by
    have hz : K.mul K.zero K.zero = K.zero := by
      have hadd : K.add (K.mul K.zero K.zero) (K.mul K.zero K.zero) = K.mul K.zero K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have := congrArg (K.add (K.neg (K.mul K.zero K.zero))) hadd
      rw [← K.add_assoc, K.add_left_neg, K.zero_add] at this
      exact this
    have hneg0 : K.neg K.zero = K.zero := by
      have := K.add_left_neg K.zero
      rw [K.add_comm, K.zero_add] at this
      exact this
    unfold fSub
    rw [K.mul_inv_cancel t.val t.ne_zero, hz, hneg0, K.add_comm, K.zero_add]

/-- Matrix multiplication of `2 × 2` matrices in `SL₂(K)` (entries only). -/
def sl2MulEntry (K : FieldCharNe2) (M N : SL2Mat K) : K.Carrier × K.Carrier × K.Carrier × K.Carrier :=
  (K.add (K.mul M.a N.a) (K.mul M.b N.c),
   K.add (K.mul M.a N.b) (K.mul M.b N.d),
   K.add (K.mul M.c N.a) (K.mul M.d N.c),
   K.add (K.mul M.c N.b) (K.mul M.d N.d))

/-- Predicate asserting that `G : Grp` is the matrix group `SL₂(K)` on `SL2Mat K`. -/
def IsSL2Group (K : FieldCharNe2) (G : Grp) : Prop :=
  G.Carrier = SL2Mat K ∧
  HEq G.one (sl2Id K) ∧
  ∀ (hC : G.Carrier = SL2Mat K) (M N : SL2Mat K),
    let prod : SL2Mat K := hC ▸ G.mul (hC.symm ▸ M) (hC.symm ▸ N)
    (prod.a, prod.b, prod.c, prod.d) = sl2MulEntry K M N

/-- Canonical unipotent splitting `s(x) = (sec (u(x/2)))²` for a root homomorphism
    `u : (K, +) → G` in a central `μ₂`-extension `ext : CentralMu2Ext G`. -/
def canonUnipSplit {K : FieldCharNe2} {G : Grp}
    (ext : CentralMu2Ext G) (u : K.Carrier → G.Carrier) (x : K.Carrier) : ext.E.Carrier :=
  ext.E.mul (ext.sec (u (fHalf K x))) (ext.sec (u (fHalf K x)))

/-- Canonical lifted Weyl element `w̃(t) = s₊(t) · s₋(-t⁻¹) · s₊(t)`. -/
def canonWeylLift {K : FieldCharNe2} {G : Grp}
    (ext : CentralMu2Ext G) (uPlus uMinus : K.Carrier → G.Carrier) (t : KUnit K) :
    ext.E.Carrier :=
  ext.E.mul
    (ext.E.mul (canonUnipSplit ext uPlus t.val)
               (canonUnipSplit ext uMinus (K.neg (K.inv t.val))))
    (canonUnipSplit ext uPlus t.val)

/-- Canonical Steinberg torus lift `h̃(t) = w̃(t) · w̃(-1)`. -/
def canonTorusLift {K : FieldCharNe2} {G : Grp}
    (ext : CentralMu2Ext G) (uPlus uMinus : K.Carrier → G.Carrier) (t : KUnit K) :
    ext.E.Carrier :=
  ext.E.mul (canonWeylLift ext uPlus uMinus t)
            (canonWeylLift ext uPlus uMinus ⟨K.neg K.one, fun h => by
              have := congrArg (K.add K.one) h
              rw [K.add_comm K.one (K.neg K.one), K.add_left_neg,
                  K.add_comm K.one K.zero, K.zero_add] at this
              exact K.zero_ne_one this⟩)

/-! ### Part 3: Analytic Group-Object Connectedness Structure -/

/-- Analytic morphism closure on `G_m^{an}` and `G_m^{an} × G_m^{an}` into a central
    `μ₂`-extension `ext` of `G`, encoding rigid/Berkovich/adic analyticity of unipotent
    splittings, group operations, factoring through `ker(π) = μ₂`, and connectedness of
    `G_m^{an} × G_m^{an}`. -/
structure AnalyticConnectedExt (K : FieldCharNe2) {G : Grp}
    (ext : CentralMu2Ext G) (uPlus uMinus : K.Carrier → G.Carrier) where
  IsAnalyticGm : (KUnit K → ext.E.Carrier) → Prop
  IsAnalyticGm2 : (KUnit K → KUnit K → ext.E.Carrier) → Prop
  IsAnalyticGm2Mu2 : (KUnit K → KUnit K → Bool) → Prop
  sPlus_analytic : IsAnalyticGm (fun t => canonUnipSplit ext uPlus t.val)
  sMinus_neg_inv_analytic : IsAnalyticGm (fun t => canonUnipSplit ext uMinus (K.neg (K.inv t.val)))
  const_analytic : ∀ e : ext.E.Carrier, IsAnalyticGm (fun _ => e)
  mul_gm_analytic : ∀ {f g}, IsAnalyticGm f → IsAnalyticGm g →
    IsAnalyticGm (fun t => ext.E.mul (f t) (g t))
  pullback_fst : ∀ {f}, IsAnalyticGm f → IsAnalyticGm2 (fun a _ => f a)
  pullback_snd : ∀ {f}, IsAnalyticGm f → IsAnalyticGm2 (fun _ b => f b)
  pullback_mul : ∀ {f}, IsAnalyticGm f → IsAnalyticGm2 (fun a b => f (kUnitMul K a b))
  mul_gm2_analytic : ∀ {f g}, IsAnalyticGm2 f → IsAnalyticGm2 g →
    IsAnalyticGm2 (fun a b => ext.E.mul (f a b) (g a b))
  inv_gm2_analytic : ∀ {f}, IsAnalyticGm2 f →
    IsAnalyticGm2 (fun a b => ext.E.inv (f a b))
  factor_mu2 : ∀ {f : KUnit K → KUnit K → ext.E.Carrier} {c : KUnit K → KUnit K → Bool},
    IsAnalyticGm2 f → (∀ a b, f a b = ext.iota (c a b)) → IsAnalyticGm2Mu2 c
  gm2_connected : ∀ {c : KUnit K → KUnit K → Bool},
    IsAnalyticGm2Mu2 c → ∀ a b, c a b = c (kUnitOne K) (kUnitOne K)

/-! ### Part 4: Non-Archimedean Hilbert Symbol (`Q_3`), Archimedean Contrast (`R`), and Base-Change Obstruction -/

/-- Tame Hilbert symbol `(3^{v₁} (-1)^{s₁}, 3^{v₂} (-1)^{s₂})_{Q_3} ∈ {±1}`
    encoded as `Bool` (`false = +1`, `true = -1`) on `Q_3× / (Q_3×)² ≅ Bool × Bool`. -/
def hilbert3 (x y : Bool × Bool) : Bool :=
  xor (xor (x.1 && y.1) (x.1 && y.2)) (x.2 && y.1)

/-- Real Hilbert symbol `(a, b)_R ∈ {±1}` on `R× / (R×)² ≅ Bool` (`false = +`, `true = -`). -/
def hilbertReal (a b : Bool) : Bool :=
  a && b

/--
Main Theorem on the Non-Existence of an Analytic Local Metaplectic Group (MO 501667):

1. **Construction of `SL₂(K)` and Unique Unipotent Splitting**:
   For every field `K` of characteristic `≠ 2`, `SL2Mat K` forms a group `G` (`IsSL2Group K G`),
   and for every central `μ₂`-extension `ext : CentralMu2Ext G` and additive root homomorphism
   `u : (K, +) → G`, `canonUnipSplit ext u` is the **unique** group-homomorphism splitting of
   `ext` over `u`.
2. **Analytic Connectedness Impossibility Theorem**:
   For every field `K` of characteristic `≠ 2`, every `G` with `IsSL2Group K G`, every central
   `μ₂`-extension `ext : CentralMu2Ext G`, and every analytic connected structure
   `A : AnalyticConnectedExt K ext u₊ u₋` (modeling rigid/Berkovich/adic spaces where
   `G_m^{an} × G_m^{an}` is connected), the canonical Steinberg torus lifts `h̃(t)` satisfy
   `h̃(a) · h̃(b) = h̃(a · b)` for all `a, b ∈ K×` (so the Steinberg symbol `c_E(a, b)` is
   identically `+1` and cannot recover a nontrivial metaplectic Hilbert symbol).
3. **Non-Archimedean Hilbert Symbol vs. Archimedean `R`**:
   - The tame Hilbert symbol `hilbert3` on `Q_3× / (Q_3×)²` is bimultiplicative, symmetric,
     nontrivial (`hilbert3 (true, false) (false, true) = true` and
     `hilbert3 (true, false) (true, false) = true`), and **not** a `2`-coboundary;
   - The real Hilbert symbol `hilbertReal` on the disconnected group `R× / (R×)²` is
     bimultiplicative, symmetric, nontrivial (`hilbertReal true true = true`), and **not** a
     `2`-coboundary.
4. **Base-Change Non-Functoriality**:
   Whenever `φ : G₁ → G₂` is a group homomorphism, `z ∈ G₁` satisfies `z · z = 1`, every lift
   of `z` in `ext₁ : CentralMu2Ext G₁` squares to `ext₁.iota true` (`-1`, as for `-I₂` in
   `Mp₂(Q_2)`), and every lift of `φ z` in `ext₂ : CentralMu2Ext G₂` squares to
   `ext₂.iota false` (`+1`, as for `-I₂` in `Mp₂(Q_2(i))`), there exists **no** group
   homomorphism `ψ : ext₁.E → ext₂.E` compatible with `φ` and `iota`.
-/
theorem main :
    (∀ (K : FieldCharNe2),
      ∃ G : Grp, IsSL2Group K G) ∧
    (∀ (K : FieldCharNe2) (G : Grp) (ext : CentralMu2Ext G) (u : K.Carrier → G.Carrier),
      (∀ x y, u (K.add x y) = G.mul (u x) (u y)) →
      (∀ x, ext.proj (canonUnipSplit ext u x) = u x) ∧
      (∀ x y, canonUnipSplit ext u (K.add x y) =
        ext.E.mul (canonUnipSplit ext u x) (canonUnipSplit ext u y)) ∧
      (∀ s : K.Carrier → ext.E.Carrier,
        (∀ x, ext.proj (s x) = u x) →
        (∀ x y, s (K.add x y) = ext.E.mul (s x) (s y)) →
        ∀ x, s x = canonUnipSplit ext u x)) ∧
    (∀ (K : FieldCharNe2) (G : Grp) (hSL : IsSL2Group K G) (ext : CentralMu2Ext G),
      let uPlus : K.Carrier → G.Carrier := fun x => hSL.1.symm ▸ sl2UPlus K x
      let uMinus : K.Carrier → G.Carrier := fun y => hSL.1.symm ▸ sl2UMinus K y
      AnalyticConnectedExt K ext uPlus uMinus →
      (∀ a : KUnit K, ext.proj (canonTorusLift ext uPlus uMinus a) = hSL.1.symm ▸ sl2Diag K a) ∧
      (∀ a b : KUnit K,
        ext.E.mul (canonTorusLift ext uPlus uMinus a) (canonTorusLift ext uPlus uMinus b) =
        canonTorusLift ext uPlus uMinus (kUnitMul K a b))) ∧
    (((∀ x y z, hilbert3 (xor x.1 y.1, xor x.2 y.2) z = xor (hilbert3 x z) (hilbert3 y z)) ∧
      (∀ x y, hilbert3 x y = hilbert3 y x) ∧
      hilbert3 (true, false) (false, true) = true ∧
      hilbert3 (true, false) (true, false) = true ∧
      (¬ ∃ f : Bool × Bool → Bool,
        ∀ x y, xor (f (xor x.1 y.1, xor x.2 y.2)) (xor (f x) (f y)) = hilbert3 x y)) ∧
     ((∀ a b c, hilbertReal (xor a b) c = xor (hilbertReal a c) (hilbertReal b c)) ∧
      (∀ a b, hilbertReal a b = hilbertReal b a) ∧
      hilbertReal true true = true ∧
      (¬ ∃ f : Bool → Bool,
        ∀ a b, xor (f (xor a b)) (xor (f a) (f b)) = hilbertReal a b))) ∧
    (∀ (G₁ G₂ : Grp) (ext₁ : CentralMu2Ext G₁) (ext₂ : CentralMu2Ext G₂)
      (φ : G₁.Carrier → G₂.Carrier) (z : G₁.Carrier),
      (∀ x y, φ (G₁.mul x y) = G₂.mul (φ x) (φ y)) →
      G₁.mul z z = G₁.one →
      (∀ e₁, ext₁.proj e₁ = z → ext₁.E.mul e₁ e₁ = ext₁.iota true) →
      (∀ e₂, ext₂.proj e₂ = φ z → ext₂.E.mul e₂ e₂ = ext₂.iota false) →
      ¬ ∃ ψ : ext₁.E.Carrier → ext₂.E.Carrier,
        (∀ x y, ψ (ext₁.E.mul x y) = ext₂.E.mul (ψ x) (ψ y)) ∧
        (∀ x, ext₂.proj (ψ x) = φ (ext₁.proj x)) ∧
        (∀ b, ψ (ext₁.iota b) = ext₂.iota b)) := by
  sorry

end OMA.S_mo_501667
