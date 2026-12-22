import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 88992: Slodowy Slices for Two-Block Nilpotents

Formalization of the isomorphism $\pi_k^{-1}(S_n) \simeq \pi^{-1}(S_{n-1})$ for the
standard two-block nilpotent $z_n$ of Jordan type $(n,n)$ in $\mathfrak{gl}_{2n}$:

1. **Weight-Filtered Slodowy Slice Transversality & Canonical Projection**:
   Given a finite weight-graded vector space $V = \bigoplus_{r=0}^{m+1} V_r$ with
   lowest-weight space $U = V_0 = \ker f_n$, complementary sum of higher weight spaces
   $W = \bigoplus_{r=1}^{m+1} V_r = \mathrm{im}(z_n)$, and $M = \bigoplus_{r=0}^{m} V_r$,
   any endomorphism $x = z + y$ where $z : V_r \xrightarrow{\sim} V_{r+1}$ shifts degree by $+1$
   and $y$ is additive and preserves the weight filtration $F_{\le r} V = \bigoplus_{i \le r} V_i$
   induces a canonical bijection $p_W \circ x|_M : M \xrightarrow{\sim} W$.
   Whenever $x(V)$ is transverse to $U = \ker f_n$ ($x(V) \cap U = \{0\}$ and $x(V) = x(M)$),
   the canonical projection restricts to a bijection $p_W|_{x(V)} : x(V) \xrightarrow{\sim} W$
   with explicit additive inverse $\psi_x : W \xrightarrow{\sim} x(V)$, inducing a canonical
   endomorphism $\Phi(x) = p_W \circ x \circ \psi_x : W \to W$ intertwining $x|_{x(V)}$ and
   specializing at $x = z_n$ ($y = 0$) to $\Phi(z_n) = z_{n-1}$ on $W$.

2. **Constructive Flag Fiber Isomorphism & Global Patching**:
   For every $1 \le k \le 2n - 1$ and every transverse slice element $x$, there is an explicit
   equivalence $\pi_k^{-1}(x) \simeq \pi^{-1}(\Phi(x))$ mapping a partial flag
   $(0 = V_0 \subset \cdots \subset V_{k-1} \subset V_{k+1} \subset \cdots \subset V_{2n} = V)$
   to the complete flag on the fixed space $W$ given by $p_W(V_j)$ ($j \le k-1$) and
   $p_W(x(V_{j+2}))$ ($j \ge k-1$), patching globally across the transverse Slodowy slice
   $\Sigma x, \pi_k^{-1}(x) \simeq \Sigma x, \pi^{-1}(\Phi(x))$ and specializing at $x = z_n$
   to Lemma 5 ($\pi_k^{-1}(z_n) \simeq \pi^{-1}(z_{n-1})$).

3. **Concrete $\mathfrak{gl}_4(\mathbb{F}_5)$ Positive & Negative Witnesses ($n = 2$)**:
   An explicit Chevalley $\mathfrak{sl}_2$-triple $(z_2, h_2, f_2)$ on $\mathbb{F}_5^4$ with a
   non-trivial transverse deformation $x = z_2 + y \in S_2$ ($y \neq 0$, $[f_2, y] = 0$,
   $x(V) \cap \ker f_2 = \{0\}$), non-zero induced nilpotent $\Phi(x)$ on $\mathbb{F}_5^2$,
   alongside a negative witness $x_{\mathrm{bad}} \in S_2$ failing transversality
   ($x_{\mathrm{bad}}(V) \cap \ker f_2 \neq \{0\}$), where $p_W|_{x_{\mathrm{bad}}(V)}$ fails
   injectivity and $x_{\mathrm{bad}}$ is invertible.
-/

namespace OMA.S_mo_88992

/-- Minimal field structure. -/
structure KField where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- Minimal vector space over `k`. -/
structure KVec (k : KField) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : k.Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  one_smul : ∀ a, smul k.one a = a
  mul_smul : ∀ r s a, smul (k.mul r s) a = smul r (smul s a)
  smul_add : ∀ r a b, smul r (add a b) = add (smul r a) (smul r b)
  add_smul : ∀ r s a, smul (k.add r s) a = add (smul r a) (smul s a)

/-- A linear map between vector spaces over `k`. -/
structure KLin {k : KField} (V W : KVec k) where
  toFun : V.Carrier → W.Carrier
  map_zero : toFun V.zero = W.zero
  map_add : ∀ u v, toFun (V.add u v) = W.add (toFun u) (toFun v)
  map_smul : ∀ r v, toFun (V.smul r v) = W.smul r (toFun v)

/-- A linear isomorphism between vector spaces over `k`. -/
structure KLinIso {k : KField} (V W : KVec k) where
  toLin : KLin V W
  invFun : W.Carrier → V.Carrier
  left_inv : ∀ v, invFun (toLin.toFun v) = v
  right_inv : ∀ w, toLin.toFun (invFun w) = w

/-- A weight-graded vector space $V = \bigoplus_{r=0}^{m+1} V_r$ with $m + 2$ graded pieces. -/
abbrev GradedVec {k : KField} {m : Nat} (G : Fin (m + 2) → KVec k) : Type :=
  (i : Fin (m + 2)) → (G i).Carrier

/-- The fixed higher-weight subspace $W = \bigoplus_{r=1}^{m+1} V_r = \mathrm{im}(z_n)$. -/
abbrev WVec {k : KField} {m : Nat} (G : Fin (m + 2) → KVec k) : Type :=
  (j : Fin (m + 1)) → (G j.succ).Carrier

/-- The lower-weight subspace $M = \bigoplus_{r=0}^{m} V_r = \mathrm{im}(f_n)$. -/
abbrev MVec {k : KField} {m : Nat} (G : Fin (m + 2) → KVec k) : Type :=
  (j : Fin (m + 1)) → (G j.castSucc).Carrier

/-- Canonical projection $p_W : V \to W$ along $U = V_0 = \ker f_n$. -/
def projW {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (v : GradedVec G) : WVec G :=
  fun j => v j.succ

/-- Canonical inclusion $W \hookrightarrow V$ (setting the $V_0$ component to $0$). -/
def inclW {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (w : WVec G) : GradedVec G :=
  Fin.cases (G 0).zero w

/-- Canonical inclusion $M \hookrightarrow V$ (setting the top $V_{m+1}$ component to $0$). -/
def inclM {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (u : MVec G) : GradedVec G :=
  fun i => if h : i.val < m + 1 then u ⟨i.val, h⟩ else (G i).zero

/-- Pointwise zero in `GradedVec G`. -/
def gZero {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k} : GradedVec G :=
  fun i => (G i).zero

/-- Pointwise addition in `GradedVec G`. -/
def gAdd {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (u v : GradedVec G) : GradedVec G :=
  fun i => (G i).add (u i) (v i)

/-- Pointwise negation in `GradedVec G`. -/
def gNeg {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (v : GradedVec G) : GradedVec G :=
  fun i => (G i).neg (v i)

/-- Pointwise zero in `WVec G`. -/
def wZero {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k} : WVec G :=
  fun j => (G j.succ).zero

/-- Pointwise addition in `WVec G`. -/
def wAdd {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (u v : WVec G) : WVec G :=
  fun j => (G j.succ).add (u j) (v j)

/-- Pointwise negation in `WVec G`. -/
def wNeg {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (w : WVec G) : WVec G :=
  fun j => (G j.succ).neg (w j)

/-- Membership in the lowest-weight space $U = V_0 = \ker f_n$. -/
def InLowestWeight {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (v : GradedVec G) : Prop :=
  projW v = wZero

/-- Data of the standard degree-$+1$ shift nilpotent $z_n$ on $V = \bigoplus_{r=0}^{m+1} V_r$. -/
structure ShiftNilpotent {k : KField} {m : Nat} (G : Fin (m + 2) → KVec k) where
  shift : (j : Fin (m + 1)) → KLinIso (G j.castSucc) (G j.succ)

/-- Action of $z_n$ on `GradedVec G`. -/
def ShiftNilpotent.apply {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (v : GradedVec G) : GradedVec G :=
  Fin.cases (G 0).zero (fun j => (z.shift j).toLin.toFun (v j.castSucc))

/-- Induced nilpotent $z_{n-1}$ on the fixed space $W = \bigoplus_{r=1}^{m+1} V_r$. -/
def ShiftNilpotent.applyW {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (w : WVec G) : WVec G :=
  projW (z.apply (inclW w))

/-- An additive weight-filtration-preserving perturbation $y : V \to V$
    ($y(V_r) \subseteq \bigoplus_{i \le r} V_i$), equivalently $(y v)_r$ depends only on
    $(v_i)_{i \ge r}$. -/
structure SlicePerturbation {k : KField} {m : Nat} (G : Fin (m + 2) → KVec k) where
  toFun : GradedVec G → GradedVec G
  map_zero : toFun gZero = gZero
  map_add : ∀ u v, toFun (gAdd u v) = gAdd (toFun u) (toFun v)
  filtration_dep : ∀ (r : Fin (m + 2)) (v1 v2 : GradedVec G),
    (∀ i : Fin (m + 2), r.val ≤ i.val → v1 i = v2 i) →
    toFun v1 r = toFun v2 r

/-- Action of $x = z_n + y$ in the Slodowy slice $S_n$. -/
def sliceOp {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) (y : SlicePerturbation G) (v : GradedVec G) : GradedVec G :=
  gAdd (z.apply v) (y.toFun v)

/-- A transverse slice element $x = z_n + y \in S_n$: $x(V) \cap \ker f_n = \{0\}$ and $x(V) = x(M)$. -/
structure TransverseSliceElem {k : KField} {m : Nat} {G : Fin (m + 2) → KVec k}
    (z : ShiftNilpotent G) where
  pert : SlicePerturbation G
  transverse : ∀ v : GradedVec G, InLowestWeight (sliceOp z pert v) → sliceOp z pert v = gZero
  image_from_M : ∀ v : GradedVec G, ∃ u : MVec G, sliceOp z pert v = sliceOp z pert (inclM u)

/-- Partial flag in $\pi_k^{-1}(x)$ for $1 \le k \le 2n - 1$ (omitting $V_k$). -/
structure PartialFlagFiber {V : Type} (vZero : V) (vAdd : V → V → V) (vNeg : V → V)
    (x : V → V) (n k : Nat) (_hk1 : 1 ≤ k) (_hk2 : k ≤ 2 * n - 1) where
  sub : (i : Nat) → i ≤ 2 * n → i ≠ k → V → Prop
  sub_zero : ∀ i hi hne, sub i hi hne vZero
  sub_add : ∀ i hi hne u v, sub i hi hne u → sub i hi hne v → sub i hi hne (vAdd u v)
  sub_neg : ∀ i hi hne v, sub i hi hne v → sub i hi hne (vNeg v)
  bot_eq : ∀ v, sub 0 (Nat.zero_le _) (Nat.ne_of_lt _hk1) v ↔ v = vZero
  top_eq : ∀ v, sub (2 * n) (Nat.le_refl _) (by omega) v
  mono : ∀ i j (hi : i ≤ 2 * n) (hj : j ≤ 2 * n) (hni : i ≠ k) (hnj : j ≠ k),
    i ≤ j → ∀ v, sub i hi hni v → sub j hj hnj v
  ker_in_kp1 : ∀ v, x v = vZero → sub (k + 1) (by omega) (by omega) v
  x_kp1_eq_km1 : ∀ w, sub (k - 1) (by omega) (by omega) w ↔
    ∃ v, sub (k + 1) (by omega) (by omega) v ∧ x v = w
  x_step : ∀ i (hi : i ≤ 2 * n) (hni : i ≠ k) (hni1 : i ≠ k + 1) (hi0 : 1 ≤ i),
    ∀ v, sub i hi hni v → sub (i - 1) (by omega) (by omega) (x v)

/-- Complete flag in $\pi^{-1}(\widetilde{x})$ on the fixed space $W$ (length $2n - 2$). -/
structure FullFlagFiber {W : Type} (wZero : W) (wAdd : W → W → W) (wNeg : W → W)
    (xW : W → W) (n : Nat) where
  sub : (j : Nat) → j ≤ 2 * n - 2 → W → Prop
  sub_zero : ∀ j hj, sub j hj wZero
  sub_add : ∀ j hj u v, sub j hj u → sub j hj v → sub j hj (wAdd u v)
  sub_neg : ∀ j hj w, sub j hj w → sub j hj (wNeg w)
  bot_eq : ∀ w, sub 0 (Nat.zero_le _) w ↔ w = wZero
  top_eq : ∀ w, sub (2 * n - 2) (Nat.le_refl _) w
  mono : ∀ i j (hi : i ≤ 2 * n - 2) (hj : j ≤ 2 * n - 2),
    i ≤ j → ∀ w, sub i hi w → sub j hj w
  x_step : ∀ j (hj : j ≤ 2 * n - 2) (hj0 : 1 ≤ j),
    ∀ w, sub j hj w → sub (j - 1) (by omega) (xW w)

/-- Concrete $\mathbb{F}_5^4$ carrier for the $n = 2$ two-block nilpotent witness. -/
abbrev F5Vec4 : Type := (Fin 5 × Fin 5) × (Fin 5 × Fin 5)

/-- Concrete $\mathbb{F}_5^2$ carrier for $W = \mathrm{im}(z_2)$ and $U = \ker f_2$. -/
abbrev F5Vec2 : Type := Fin 5 × Fin 5

/-- Commutator $[A, B](v) = A(B(v)) - B(A(v))$ on `F5Vec4`. -/
def f5Comm (A B : F5Vec4 → F5Vec4) (v : F5Vec4) : F5Vec4 :=
  let ab := A (B v)
  let ba := B (A v)
  ((ab.1.1 - ba.1.1, ab.1.2 - ba.1.2), (ab.2.1 - ba.2.1, ab.2.2 - ba.2.2))

/--
Main theorem for MathOverflow 88992 (Slodowy slices for two-block nilpotents):

1. **Weight-Filtered Transversality & Canonical Projection**:
   For any weight-graded vector space $V = \bigoplus_{r=0}^{m+1} V_r$, shift nilpotent $z_n$,
   and filtration-preserving perturbation $y$:
   - $p_W \circ (z_n + y)|_M : M \to W$ is bijective;
   - For every transverse slice element $x = z_n + y$, there is a canonical inverse
     $\psi_x : W \to V$ landing in $x(V)$ with $p_W(\psi_x(w)) = w$ and
     $\psi_x(p_W(x(v))) = x(v)$, and the induced operator $\Phi(x) = p_W \circ x \circ \psi_x : W \to W$
     intertwines $x|_{x(V)}$ and equals $z_{n-1}$ when $y = 0$.

2. **Global Patching of Flag Fibers $\pi_k^{-1}(S_n) \simeq \pi^{-1}(S_{n-1})$**:
   For every $n \ge 1$, $1 \le k \le 2n - 1$, and transverse slice element $x$ (in particular
   at $x = z_n$ recovering Lemma 5), there exists an explicit `Equiv` between
   `PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n k` and
   `FullFlagFiber wZero wAdd wNeg (Phi x) n`, patching globally over the dependent sum of all
   transverse slice elements.

3. **Concrete $\mathfrak{gl}_4(\mathbb{F}_5)$ Positive & Negative Witnesses ($n = 2$)**:
   - Positive: explicit Chevalley $\mathfrak{sl}_2$-triple $(z_2, h_2, f_2)$ on $\mathbb{F}_5^4$,
     non-trivial transverse slice element $x = z_2 + y \in S_2$ ($y \neq 0$, $[f_2, y] = 0$),
     non-zero nilpotent $\Phi(x)$ on $\mathbb{F}_5^2$ intertwining $x|_{x(V)}$.
   - Negative: explicit $x_{\mathrm{bad}} = z_2 + y_{\mathrm{bad}} \in S_2$ ($[f_2, y_{\mathrm{bad}}] = 0$)
     violating transversality ($x_{\mathrm{bad}}(V) \cap \ker f_2 \neq \{0\}$), where
     $p_W|_{x_{\mathrm{bad}}(V)}$ is not injective and $x_{\mathrm{bad}}$ is invertible.
-/
theorem main :
    (∀ (k : KField) (m : Nat) (G : Fin (m + 2) → KVec k)
        (z : ShiftNilpotent G) (y : SlicePerturbation G),
      ∃ invProj : WVec G → MVec G,
        (∀ u : MVec G, invProj (projW (sliceOp z y (inclM u))) = u) ∧
        (∀ w : WVec G, projW (sliceOp z y (inclM (invProj w))) = w)) ∧
    (∀ (k : KField) (m : Nat) (G : Fin (m + 2) → KVec k)
        (z : ShiftNilpotent G) (x : TransverseSliceElem z),
      ∃ (psi : WVec G → GradedVec G) (phi : WVec G → WVec G),
        (∀ w, ∃ v, sliceOp z x.pert v = psi w) ∧
        (∀ w, projW (psi w) = w) ∧
        (∀ v, psi (projW (sliceOp z x.pert v)) = sliceOp z x.pert v) ∧
        (∀ w, sliceOp z x.pert (psi w) = psi (phi w)) ∧
        (∀ v, projW (sliceOp z x.pert (sliceOp z x.pert v)) =
          phi (projW (sliceOp z x.pert v))) ∧
        ((∀ v, x.pert.toFun v = gZero) →
          (∀ w, psi w = inclW w) ∧ (∀ w, phi w = z.applyW w))) ∧
    (∀ (k : KField) (m : Nat) (G : Fin (m + 2) → KVec k)
        (z : ShiftNilpotent G) (n kk : Nat) (hk1 : 1 ≤ kk) (hk2 : kk ≤ 2 * n - 1),
      ∃ (phiFam : TransverseSliceElem z → WVec G → WVec G),
        (∀ x : TransverseSliceElem z,
          (∀ v, x.pert.toFun v = gZero) → ∀ w, phiFam x w = z.applyW w) ∧
        Nonempty
          ((Σ x : TransverseSliceElem z,
              PartialFlagFiber gZero gAdd gNeg (sliceOp z x.pert) n kk hk1 hk2) ≃
           (Σ x : TransverseSliceElem z,
              FullFlagFiber wZero wAdd wNeg (phiFam x) n))) ∧
    (∃ (z2 h2 f2 yPos xPos yBad xBad : F5Vec4 → F5Vec4)
       (phiPos : F5Vec2 → F5Vec2) (vBad : F5Vec4),
      (∀ v, f5Comm h2 z2 v = let r := z2 v; ((2 * r.1.1, 2 * r.1.2), (2 * r.2.1, 2 * r.2.2))) ∧
      (∀ v, f5Comm h2 f2 v = let r := f2 v; ((-2 * r.1.1, -2 * r.1.2), (-2 * r.2.1, -2 * r.2.2))) ∧
      (∀ v, f5Comm z2 f2 v = h2 v) ∧
      (∀ v, f5Comm f2 yPos v = ((0, 0), (0, 0))) ∧
      (∃ v, yPos v ≠ ((0, 0), (0, 0))) ∧
      (∀ v, xPos v = let a := z2 v; let b := yPos v;
        ((a.1.1 + b.1.1, a.1.2 + b.1.2), (a.2.1 + b.2.1, a.2.2 + b.2.2))) ∧
      (∀ v, (xPos v).2 = (0, 0) → xPos v = ((0, 0), (0, 0))) ∧
      (∀ v, (xPos (xPos v)).2 = phiPos (xPos v).2) ∧
      (∃ w, phiPos w ≠ (0, 0)) ∧
      (∀ w, phiPos (phiPos w) = (0, 0)) ∧
      (∀ v, f5Comm f2 yBad v = ((0, 0), (0, 0))) ∧
      (∀ v, xBad v = let a := z2 v; let b := yBad v;
        ((a.1.1 + b.1.1, a.1.2 + b.1.2), (a.2.1 + b.2.1, a.2.2 + b.2.2))) ∧
      xBad vBad ≠ ((0, 0), (0, 0)) ∧
      (xBad vBad).2 = (0, 0) ∧
      (∀ v, xBad v = ((0, 0), (0, 0)) → v = ((0, 0), (0, 0)))) := by
  sorry

end OMA.S_mo_88992
