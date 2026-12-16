import Mathlib.Init

/-!
# MathOverflow 263177: Geometrical Meaning of the Atiyah-Bredon Exact Sequence

Given a torus $T = (\mathbb{C}^*)^n$ acting on a space $X$ with orbit-dimension filtration
$\emptyset = X_{-1} \subseteq X_0 \subseteq X_1 \subseteq \cdots \subseteq X_n = X$ and base ring
$R = H^*_T(\mathrm{pt}) = S^*\chi(T)$, the Atiyah-Bredon sequence is
$$
  0 \to H^q_T(X) \to H^q_T(X_0) \xrightarrow{d^0_q} H^{q+1}_T(X_1, X_0)
  \xrightarrow{d^1_{q+1}} H^{q+2}_T(X_2, X_1) \to \cdots
$$
where $d^i_q = \gamma_{i+1, q+1} \circ \delta_{i, q}$ is the differential of the triple
$(X_{i+1}, X_i, X_{i-1})$.

This file formalizes the geometric (codimension-support / torsion-hierarchy) meaning of all higher
steps of the Atiyah-Bredon sequence:

1. **General orbit-filtration cohomology & higher-step codimension-torsion meaning**:
   From the bigraded long exact sequences of the triples $(X, X_i, X_{i-1})$, we construct the
   Atiyah-Bredon cochain complex ($d^{i+1}_{q+1} \circ d^i_q = 0$) and prove that for every
   $i, q \in \mathbb{N}$:
   - **Codimension monotonicity**: any module supported in codimension $\ge k + 2$ is also
     supported in codimension $\ge k + 1$.
   - **Higher-step "differ by codimension-$(i+1)$ torsion" property**: if $H^q_T(X, X_i)$ and
     $H^{q+1}_T(X, X_i)$ are supported in codimension $\ge i + 1$, then for every height-$\le i$
     localization $S$, both $\ker(\gamma_{i, q})$ and $\operatorname{coker}(\gamma_{i, q})$ are
     $S$-torsion — directly generalizing "$H^*_T(X)$ and $H^*_T(X_0)$ differ by torsion" to every
     step $i$.
   - **Higher-step obstruction support**: if $H^{q+1}_T(X, X_{i+1})$ is supported in codimension
     $\ge i + 2$, then for every height-$\le i + 1$ localization $S$, every element of
     $\ker(d^i_q)$ is $S$-torsion modulo $\operatorname{im}(\gamma_{i, q})$.
   - **Codimension-torsion-freeness implies Atiyah-Bredon exactness**: if for all $j \le k + 1$
     and all $q$, $H^{q+j}_T(X, X_j)$ is supported in codimension $\ge j + 1$ and
     $H^{q+j}_T(X, X_{j-1})$ has no codimension-$(j + 1)$ torsion, then the Atiyah-Bredon sequence
     is exact from $H^q_T(X)$ through $H^{q+k}_T(X_k, X_{k-1})$ for all $q$.
2. **Unconditional exactness-injectivity equivalence**:
   For every $k \in \mathbb{N}$, exactness of the Atiyah-Bredon sequence up to step $k$ for all
   degrees $q$ is equivalent to the step-by-step injectivity of
   $\gamma_{j, q+j} : H^{q+j}_T(X, X_{j-1}) \hookrightarrow H^{q+j}_T(X_j, X_{j-1})$ for all
   $j \le k + 1$ and all $q$.
3. **Concrete $T = (\mathbb{C}^*)^2$ realization on $X = \mathbb{P}^1 \times \mathbb{P}^1$**:
   Over any base field $K$, for $R = K[t_1, t_2]$ we explicitly construct the rank-4 free $R$-module
   $H^*_T(\mathbb{P}^1 \times \mathbb{P}^1)$, $H^*_T(X_0) = R^4$,
   $H^{*+1}_T(X_1, X_0) \cong (R/(t_1))^2 \oplus (R/(t_2))^2$, and
   $H^{*+2}_T(X_2, X_1) \cong R/(t_1, t_2)$, and prove full exactness together with the exact
   codimension-0, codimension-1, and codimension-2 support hierarchy.
-/

namespace OMA.S_mo_263177

/-- A commutative ring with unity. -/
structure CommRingObj where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- A field (used for the coefficient field `K` of `R = K[t_1, t_2]`). -/
structure BaseField extends CommRingObj where
  inv : carrier → carrier
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

/-- A module over a commutative ring `R`. -/
structure ModObj (R : CommRingObj) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  one_smul : ∀ x, smul R.one x = x
  mul_smul : ∀ r s x, smul (R.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (R.add r s) x = add (smul r x) (smul s x)

/-- An `R`-linear map between `R`-modules. -/
structure ModHom {R : CommRingObj} (M N : ModObj R) where
  toFun : M.carrier → N.carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smul : ∀ r x, toFun (M.smul r x) = N.smul r (toFun x)

/-- Injectivity of an `R`-linear map. -/
def IsInj {R : CommRingObj} {M N : ModObj R} (f : ModHom M N) : Prop :=
  ∀ x y, f.toFun x = f.toFun y → x = y

/-- Surjectivity of an `R`-linear map. -/
def IsSurj {R : CommRingObj} {M N : ModObj R} (f : ModHom M N) : Prop :=
  ∀ y, ∃ x, f.toFun x = y

/-- Exactness of `L --f--> M --g--> N` at `M`: `im(f) = ker(g)`. -/
def IsExact {R : CommRingObj} {L M N : ModObj R} (f : ModHom L M) (g : ModHom M N) : Prop :=
  (∀ x, g.toFun (f.toFun x) = N.zero) ∧
  (∀ y, g.toFun y = N.zero → ∃ x, f.toFun x = y)

/-- A multiplicative subset `S ⊆ R` (e.g., `R \ p` for a prime ideal `p`). -/
structure MultSet (R : CommRingObj) where
  mem : R.carrier → Prop
  one_mem : mem R.one
  mul_mem : ∀ r s, mem r → mem s → mem (R.mul r s)

/-- `M` is `S`-torsion (equivalently, the localization `S⁻¹ M = 0`). -/
def IsSTorsion {R : CommRingObj} (S : MultSet R) (M : ModObj R) : Prop :=
  ∀ m : M.carrier, ∃ s : R.carrier, S.mem s ∧ M.smul s m = M.zero

/--
A codimension hierarchy on `R`: for each `k : Nat`, `locSet k` is the family of multiplicative
sets corresponding to primes of height `≤ k` (e.g., subtori of codimension `≤ k`).
-/
structure CodimHierarchy (R : CommRingObj) where
  locSet : Nat → MultSet R → Prop
  mono : ∀ k S, locSet k S → locSet (k + 1) S

/--
A module `M` is supported in codimension `≥ k + 1` if it is `S`-torsion for every localization `S`
of height `≤ k` (i.e., `M_p = 0` for every prime `p` of height `≤ k`).
For `k = 0`, this is the usual notion of a torsion `R`-module.
-/
def SuppCodimGe {R : CommRingObj} (C : CodimHierarchy R) (k : Nat) (M : ModObj R) : Prop :=
  ∀ S, C.locSet k S → IsSTorsion S M

/--
A module `M` has no codimension-`(k + 1)` torsion if every `R`-linear map from a module supported
in codimension `≥ k + 1` into `M` is zero. For `k = 0`, this means `M` is torsion-free.
-/
def NoCodimTorsion {R : CommRingObj} (C : CodimHierarchy R) (k : Nat) (M : ModObj R) : Prop :=
  ∀ (T : ModObj R) (f : ModHom T M), SuppCodimGe C k T → ∀ t, f.toFun t = M.zero

/--
A bigraded equivariant orbit-filtration cohomology system for `∅ = X_{-1} ⊆ X_0 ⊆ X_1 ⊆ ⋯`:
- `H_pair i q` models `H^q_T(X, X_{i-1})` (with `H_pair 0 q = H^q_T(X)` and
  `H_pair (i + 1) q = H^q_T(X, X_i)`).
- `H_rel i q` models `H^q_T(X_i, X_{i-1})` (with `H_rel 0 q = H^q_T(X_0)`).
- For every `i, q : Nat`, the triple `(X, X_i, X_{i-1})` (or pair `(X, X_0)` at `i = 0`) yields the
  long exact sequence
  `H_pair (i + 1) q --β--> H_pair i q --γ--> H_rel i q --δ--> H_pair (i + 1) (q + 1) --β--> H_pair i (q + 1)`.
-/
structure OrbitFiltration (R : CommRingObj) where
  H_pair : Nat → Nat → ModObj R
  H_rel : Nat → Nat → ModObj R
  β : ∀ i q, ModHom (H_pair (i + 1) q) (H_pair i q)
  γ : ∀ i q, ModHom (H_pair i q) (H_rel i q)
  δ : ∀ i q, ModHom (H_rel i q) (H_pair (i + 1) (q + 1))
  exact_pair : ∀ i q, IsExact (β i q) (γ i q)
  exact_rel : ∀ i q, IsExact (γ i q) (δ i q)
  exact_conn : ∀ i q, IsExact (δ i q) (β i (q + 1))

/-- The Atiyah-Bredon differential `d^i_q = γ_{i+1, q+1} ∘ δ_{i, q} : H_rel i q → H_rel (i+1) (q+1)`. -/
def abDiff {R : CommRingObj} (F : OrbitFiltration R) (i q : Nat) :
    ModHom (F.H_rel i q) (F.H_rel (i + 1) (q + 1)) where
  toFun x := (F.γ (i + 1) (q + 1)).toFun ((F.δ i q).toFun x)
  map_add x y := by rw [(F.δ i q).map_add, (F.γ (i + 1) (q + 1)).map_add]
  map_smul r x := by rw [(F.δ i q).map_smul, (F.γ (i + 1) (q + 1)).map_smul]

/-- The free `R`-module `R^4` of rank 4. -/
def freeMod4 (R : CommRingObj) : ModObj R where
  carrier := R.carrier × R.carrier × R.carrier × R.carrier
  zero := (R.zero, R.zero, R.zero, R.zero)
  add x y := (R.add x.1 y.1, R.add x.2.1 y.2.1, R.add x.2.2.1 y.2.2.1, R.add x.2.2.2 y.2.2.2)
  neg x := (R.neg x.1, R.neg x.2.1, R.neg x.2.2.1, R.neg x.2.2.2)
  smul r x := (R.mul r x.1, R.mul r x.2.1, R.mul r x.2.2.1, R.mul r x.2.2.2)
  add_assoc x y z := by
    simp only [R.add_assoc]
  add_comm x y := by
    simp only [R.add_comm]
  zero_add x := by
    simp only [R.zero_add]
  add_left_neg x := by
    simp only [R.add_left_neg]
  one_smul x := by
    simp only [R.one_mul]
  mul_smul r s x := by
    simp only [R.mul_assoc]
  smul_add r x y := by
    simp only [R.left_distrib]
  add_smul r s x := by
    have h : ∀ a, R.mul (R.add r s) a = R.add (R.mul r a) (R.mul s a) := fun a => by
      rw [R.mul_comm, R.left_distrib, R.mul_comm a r, R.mul_comm a s]
    simp only [h]

theorem main :
    -- Part 1: General Atiyah-Bredon complex and higher-step codimension-torsion meaning.
    (∀ (R : CommRingObj) (C : CodimHierarchy R) (F : OrbitFiltration R),
      -- (a) Codimension-support monotonicity: codimension ≥ k + 2 implies codimension ≥ k + 1.
      (∀ k (M : ModObj R), SuppCodimGe C (k + 1) M → SuppCodimGe C k M) ∧
      -- (b) The Atiyah-Bredon sequence is a cochain complex: d^{i+1}_{q+1} ∘ d^i_q = 0.
      (∀ i q x, (abDiff F (i + 1) (q + 1)).toFun ((abDiff F i q).toFun x) =
        (F.H_rel (i + 2) (q + 2)).zero) ∧
      -- (c) Higher-step "differ by codimension-(i+1) torsion" property:
      --     if H^q_T(X, X_i) and H^{q+1}_T(X, X_i) are supported in codimension ≥ i + 1,
      --     then for every height ≤ i localization S, both ker(γ_{i,q}) and coker(γ_{i,q})
      --     are S-torsion.
      (∀ i q, SuppCodimGe C i (F.H_pair (i + 1) q) →
              SuppCodimGe C i (F.H_pair (i + 1) (q + 1)) →
        ∀ S, C.locSet i S →
          (∀ x, (F.γ i q).toFun x = (F.H_rel i q).zero →
            ∃ s, S.mem s ∧ (F.H_pair i q).smul s x = (F.H_pair i q).zero) ∧
          (∀ y, ∃ s, S.mem s ∧ ∃ x, (F.γ i q).toFun x = (F.H_rel i q).smul s y)) ∧
      -- (d) Higher-step obstruction support: if H^{q+1}_T(X, X_{i+1}) is supported in
      --     codimension ≥ i + 2, then for every height ≤ i + 1 localization S, every element of
      --     ker(d^i_q) is S-torsion modulo im(γ_{i, q}).
      (∀ i q, SuppCodimGe C (i + 1) (F.H_pair (i + 2) (q + 1)) →
        ∀ S, C.locSet (i + 1) S →
          ∀ y, (abDiff F i q).toFun y = (F.H_rel (i + 1) (q + 1)).zero →
            ∃ s, S.mem s ∧ ∃ x, (F.γ i q).toFun x = (F.H_rel i q).smul s y) ∧
      -- (e) Codimension-torsion-freeness implies exactness of the Atiyah-Bredon sequence:
      --     if for all j ≤ k + 1 and all q, H^{q+j}_T(X, X_j) is supported in codimension ≥ j + 1
      --     and H^{q+j}_T(X, X_{j-1}) has no codimension-(j + 1) torsion, then the Atiyah-Bredon
      --     sequence is exact from H^q_T(X) through H^{q+k}_T(X_k, X_{k-1}) for all q.
      (∀ k, (∀ j q, j ≤ k + 1 → SuppCodimGe C j (F.H_pair (j + 1) (q + j))) →
            (∀ j q, j ≤ k + 1 → NoCodimTorsion C j (F.H_pair j (q + j))) →
        ∀ q, IsInj (F.γ 0 q) ∧
             IsExact (F.γ 0 q) (abDiff F 0 q) ∧
             (∀ i, i < k → IsExact (abDiff F i (q + i)) (abDiff F (i + 1) (q + i + 1))))) ∧
    -- Part 2: Unconditional exactness-injectivity equivalence for the Atiyah-Bredon sequence.
    (∀ (R : CommRingObj) (F : OrbitFiltration R) (k : Nat),
      ((∀ j q, j ≤ k + 1 → IsInj (F.γ j (q + j))) ↔
       (∀ q, IsInj (F.γ 0 q) ∧
             IsExact (F.γ 0 q) (abDiff F 0 q) ∧
             (∀ i, i < k → IsExact (abDiff F i (q + i)) (abDiff F (i + 1) (q + i + 1)))))) ∧
    -- Part 3: Concrete T = (ℂ*)^2 realization on X = P^1 × P^1 over R = K[t_1, t_2].
    (∀ (K : BaseField),
      ∃ (R : CommRingObj) (t1 t2 : R.carrier)
        (HX H0 H1 H2 : ModObj R)
        (eFree : ModHom (freeMod4 R) HX) (eFreeInv : ModHom HX (freeMod4 R))
        (γ0 : ModHom HX H0) (d0 : ModHom H0 H1) (d1 : ModHom H1 H2),
        -- HX is a free R-module of rank 4.
        (∀ x, eFreeInv.toFun (eFree.toFun x) = x) ∧
        (∀ y, eFree.toFun (eFreeInv.toFun y) = y) ∧
        -- The Atiyah-Bredon sequence 0 → HX → H0 → H1 → H2 → 0 is exact.
        IsInj γ0 ∧
        IsExact γ0 d0 ∧
        IsExact d0 d1 ∧
        IsSurj d1 ∧
        -- Exact codimension-support hierarchy:
        -- H0 = R^4 is torsion-free with respect to t1 and t2;
        (∀ y, H0.smul t1 y = H0.zero → y = H0.zero) ∧
        (∀ y, H0.smul t2 y = H0.zero → y = H0.zero) ∧
        -- H1 = (R/(t1))^2 ⊕ (R/(t2))^2 is annihilated by t1 * t2 (codimension ≥ 1),
        -- yet neither t1 nor t2 alone annihilates H1 (exact codimension 1);
        (∀ y, H1.smul (R.mul t1 t2) y = H1.zero) ∧
        (∃ y, H1.smul t1 y ≠ H1.zero) ∧
        (∃ y, H1.smul t2 y ≠ H1.zero) ∧
        -- H2 = R/(t1, t2) is nonzero and annihilated by both t1 and t2 (codimension 2).
        (∃ y, y ≠ H2.zero) ∧
        (∀ y, H2.smul t1 y = H2.zero) ∧
        (∀ y, H2.smul t2 y = H2.zero)) := by
  sorry

end OMA.S_mo_263177
