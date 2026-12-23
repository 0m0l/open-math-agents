import Mathlib.Logic.Basic

/-!
# MathOverflow 67051: Ext functor, filtered complexes and spectral sequences

For a bounded chain complex $K_\bullet$ with a bounded increasing filtration $F_\bullet$
and an object $M$ in an abelian category $\mathcal{A}$, the bigraded complex
$$C_{\alpha,\beta}^{(k)} = \operatorname{Ext}^{k-\alpha}\!\left(M,\, \frac{F_\alpha K_\beta}{F_{\alpha-1} K_\beta}\right)$$
(with decreasing indices $\alpha,\beta$ and anticommuting vertical and connecting differentials)
reindexes (after a finite shift to nonnegative total degree $n = \alpha + \beta \in \mathbb{N}$)
to a bounded double complex $D_{\alpha, n}$ with $\alpha \in \{0, \dots, N\}$.

We formalize three results answering what its spectral-sequence abutment $H_{n+1}(\operatorname{Tot}(D))$
can and cannot be expressed as:
1. **Total differential and split-filtration collapse**: $d^{\mathrm{tot}} \circ d^{\mathrm{tot}} = 0$
   for every bounded double complex $D$, and whenever the horizontal connecting differentials vanish
   ($d^h = 0$, e.g. for a split filtration), total cycles and boundaries decompose componentwise as
   vertical cycles and boundaries, so $H_{n+1}(\operatorname{Tot}(D)) \cong \bigoplus_{\alpha} H_{n+1}^v(D_{\alpha,\bullet})$.
2. **Two-step filtration mapping-cone exact sequence**: for any 2-column double complex
   $D : \mathrm{BoundedDoubleCx}\ 1$ (representing a 2-step filtration $0 \subseteq F_0 K_\bullet \subseteq F_1 K_\bullet = K_\bullet$
   with connecting chain map $\delta = d^h$), the total complex is the mapping cone of $\delta$ and its
   homology fits into the exact sequence
   $$H_{n+2}(C_{1,\bullet}) \xrightarrow{\delta_*} H_{n+1}(C_{0,\bullet}) \xrightarrow{\iota_*} H_{n+1}(\operatorname{Tot}(D)) \xrightarrow{\pi_*} H_{n+1}(C_{1,\bullet}) \xrightarrow{\delta_*} H_n(C_{0,\bullet}).$$
3. **Snake-lemma connecting map for $\operatorname{Ext}^*_{\mathbf{Ab}}(\mathbb{Z}/2\mathbb{Z}, -)$ and strict separation**:
   for every short exact sequence $0 \to A \to B \to C \to 0$ of abelian groups, the snake-lemma relation
   for $M = \mathbb{Z}/2\mathbb{Z}$ (via $0 \to \mathbb{Z} \xrightarrow{\cdot 2} \mathbb{Z} \to \mathbb{Z}/2\mathbb{Z} \to 0$)
   is total on $C[2] = \operatorname{Ext}^0(\mathbb{Z}/2\mathbb{Z}, C)$ and well-defined modulo $2A$
   into $\operatorname{Ext}^1(\mathbb{Z}/2\mathbb{Z}, A) = A/2A$. Realizing this on
   $0 \to \mathbb{Z}/2\mathbb{Z} \xrightarrow{\cdot 2} \mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z} \to 0$
   versus the split extension $0 \to \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z} \oplus \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z} \to 0$
   and the trivial filtration $0 \to \mathbb{Z}/4\mathbb{Z} \xrightarrow{\mathrm{id}} \mathbb{Z}/4\mathbb{Z} \to 0 \to 0$
   proves that the abutment depends genuinely on the extension class $\delta$: it is determined neither by
   the associated graded $\operatorname{gr}_\alpha K_\bullet$ alone nor by the underlying complex $K_\bullet$ alone.
-/

namespace OMA.S_mo_67051

/-- An abelian group presented by its carrier, operations, and group axioms. -/
structure AbData where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero

/-- A homomorphism of abelian groups. -/
structure AbHom (A B : AbData) where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- A short exact sequence `0 → A → B → C → 0` of abelian groups. -/
structure ShortExactSeq where
  A : AbData
  B : AbData
  C : AbData
  i : AbHom A B
  p : AbHom B C
  i_inj : ∀ a₁ a₂, i.toFun a₁ = i.toFun a₂ → a₁ = a₂
  p_surj : ∀ c, ∃ b, p.toFun b = c
  exact : ∀ b, p.toFun b = C.zero ↔ ∃ a, i.toFun a = b

/--
A bounded double complex of abelian groups with filtration index `α : Fin (N + 1)`
and total degree `n : Nat` (so vertical degree is `β = n - α`).
Both vertical differentials `dv α n : obj α (n + 1) → obj α n` and horizontal
differentials `dh α n : obj α.succ (n + 1) → obj α.castSucc n` decrease total degree
by `1` and anticommute.
-/
structure BoundedDoubleCx (N : Nat) where
  obj : Fin (N + 1) → Nat → AbData
  dv : ∀ (α : Fin (N + 1)) (n : Nat), AbHom (obj α (n + 1)) (obj α n)
  dh : ∀ (α : Fin N) (n : Nat), AbHom (obj α.succ (n + 1)) (obj α.castSucc n)
  dv_comp : ∀ α n x,
    (dv α n).toFun ((dv α (n + 1)).toFun x) = (obj α n).zero
  dh_comp : ∀ (k : Nat) (hk : k + 2 < N + 1) (n : Nat) (x : (obj ⟨k + 2, hk⟩ (n + 2)).Carrier),
    (dh ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt_succ hk)⟩ n).toFun
      ((dh ⟨k + 1, Nat.lt_of_succ_lt_succ hk⟩ (n + 1)).toFun x) =
    (obj ⟨k, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)⟩ n).zero
  anticomm : ∀ (α : Fin N) (n : Nat) (x : (obj α.succ (n + 2)).Carrier),
    (obj α.castSucc n).add
      ((dh α n).toFun ((dv α.succ (n + 1)).toFun x))
      ((dv α.castSucc n).toFun ((dh α (n + 1)).toFun x)) =
    (obj α.castSucc n).zero

/-- Carrier of the total complex in total degree `n`. -/
abbrev TotCarrier {N : Nat} (D : BoundedDoubleCx N) (n : Nat) : Type :=
  ∀ α : Fin (N + 1), (D.obj α n).Carrier

/-- Zero element of the total complex in degree `n`. -/
def totZero {N : Nat} (D : BoundedDoubleCx N) (n : Nat) : TotCarrier D n :=
  fun α => (D.obj α n).zero

/-- Componentwise addition in the total complex. -/
def totAdd {N : Nat} (D : BoundedDoubleCx N) (n : Nat)
    (x y : TotCarrier D n) : TotCarrier D n :=
  fun α => (D.obj α n).add (x α) (y α)

/-- Componentwise negation in the total complex. -/
def totNeg {N : Nat} (D : BoundedDoubleCx N) (n : Nat)
    (x : TotCarrier D n) : TotCarrier D n :=
  fun α => (D.obj α n).neg (x α)

/-- Total differential `d^{tot}_{n+1} = d^v + d^h : Tot_{n+1}(D) → Tot_n(D)`. -/
def totD {N : Nat} (D : BoundedDoubleCx N) (n : Nat)
    (x : TotCarrier D (n + 1)) : TotCarrier D n :=
  fun α =>
    if h : α.val < N then
      (D.obj α n).add
        ((D.dv α n).toFun (x α))
        ((D.dh ⟨α.val, h⟩ n).toFun (x ⟨α.val + 1, Nat.succ_lt_succ h⟩))
    else
      (D.dv α n).toFun (x α)

/-- Vertical cycle condition in column `α` and total degree `n + 1`. -/
def IsVertCycle {N : Nat} (D : BoundedDoubleCx N) (α : Fin (N + 1)) (n : Nat)
    (x : (D.obj α (n + 1)).Carrier) : Prop :=
  (D.dv α n).toFun x = (D.obj α n).zero

/-- Vertical boundary condition in column `α` and total degree `n + 1`. -/
def IsVertBoundary {N : Nat} (D : BoundedDoubleCx N) (α : Fin (N + 1)) (n : Nat)
    (x : (D.obj α (n + 1)).Carrier) : Prop :=
  ∃ y : (D.obj α (n + 2)).Carrier, (D.dv α (n + 1)).toFun y = x

/-- Vertical homology equivalence in column `α` and total degree `n + 1`. -/
def VertHomologous {N : Nat} (D : BoundedDoubleCx N) (α : Fin (N + 1)) (n : Nat)
    (x y : (D.obj α (n + 1)).Carrier) : Prop :=
  IsVertBoundary D α n ((D.obj α (n + 1)).add x ((D.obj α (n + 1)).neg y))

/-- Total cycle condition in total degree `n + 1`. -/
def IsTotCycle {N : Nat} (D : BoundedDoubleCx N) (n : Nat) (x : TotCarrier D (n + 1)) : Prop :=
  totD D n x = totZero D n

/-- Total boundary condition in total degree `n + 1`. -/
def IsTotBoundary {N : Nat} (D : BoundedDoubleCx N) (n : Nat) (x : TotCarrier D (n + 1)) : Prop :=
  ∃ y : TotCarrier D (n + 2), totD D (n + 1) y = x

/-- Total homology equivalence in total degree `n + 1`. -/
def TotHomologous {N : Nat} (D : BoundedDoubleCx N) (n : Nat)
    (x y : TotCarrier D (n + 1)) : Prop :=
  IsTotBoundary D n (totAdd D (n + 1) x (totNeg D (n + 1) y))

/-- Triviality of total homology in degree `n + 1`: every total cycle is a total boundary. -/
def TotHomologyTrivial {N : Nat} (D : BoundedDoubleCx N) (n : Nat) : Prop :=
  ∀ x : TotCarrier D (n + 1), IsTotCycle D n x → IsTotBoundary D n x

/-- Inclusion of column `0` into the total complex of a 2-column double complex. -/
def col0Incl (D : BoundedDoubleCx 1) (n : Nat)
    (x : (D.obj ⟨0, by decide⟩ n).Carrier) : TotCarrier D n :=
  fun α =>
    match α with
    | ⟨0, _⟩ => x
    | ⟨1, _⟩ => (D.obj ⟨1, by decide⟩ n).zero

/--
Snake-lemma connecting relation for `M = Z/2Z` (via the projective resolution
`0 → Z → Z → Z/2Z → 0` with multiplication by `2`): `c ∈ Ext^0(Z/2Z, C) = C[2]`
lifts to `b ∈ B` with `p(b) = c` and `i(a) = 2b`, representing `δ(c) = [a] ∈ A / 2A = Ext^1(Z/2Z, A)`.
-/
def SnakeDeltaRel (S : ShortExactSeq) (c : S.C.Carrier) (a : S.A.Carrier) : Prop :=
  ∃ b : S.B.Carrier, S.p.toFun b = c ∧ S.i.toFun a = S.B.add b b

/--
Main theorem answering MathOverflow 67051:
1. For every bounded double complex `D`, `totD ∘ totD = 0`, and when `D.dh = 0`
   (split filtration), total cycles and boundaries decompose componentwise into vertical
   cycles and boundaries.
2. For any 2-column double complex `D : BoundedDoubleCx 1` (2-step filtration), the total
   homology fits into the exact mapping-cone long exact sequence of `D.dh 0` at every degree.
3. For every short exact sequence `S` in `Ab`, the `Ext^0(Z/2Z, C) → Ext^1(Z/2Z, A)` snake-lemma
   connecting relation is total on 2-torsion and well-defined modulo `2A`; and realizing this on
   `0 → Z/2Z → Z/4Z → Z/2Z → 0`, `0 → Z/2Z → Z/2Z ⊕ Z/2Z → Z/2Z → 0`, and
   `0 → Z/4Z → Z/4Z → 0 → 0` yields three 2-column double complexes whose abutments strictly
   separate both identical associated gradeds and identical underlying objects.
-/
theorem main :
    (∀ (N : Nat) (D : BoundedDoubleCx N),
      (∀ (n : Nat) (x : TotCarrier D (n + 2)),
        totD D n (totD D (n + 1) x) = totZero D n) ∧
      ((∀ (α : Fin N) (n : Nat) (x : (D.obj α.succ (n + 1)).Carrier),
          (D.dh α n).toFun x = (D.obj α.castSucc n).zero) →
        ∀ (n : Nat) (x : TotCarrier D (n + 1)),
          (IsTotCycle D n x ↔ ∀ α, IsVertCycle D α n (x α)) ∧
          (IsTotBoundary D n x ↔ ∀ α, IsVertBoundary D α n (x α)))) ∧
    (∀ (D : BoundedDoubleCx 1) (n : Nat),
      (∀ (c₀ : (D.obj ⟨0, by decide⟩ (n + 1)).Carrier),
        IsVertCycle D ⟨0, by decide⟩ n c₀ →
          (IsTotBoundary D n (col0Incl D (n + 1) c₀) ↔
            ∃ c₁ : (D.obj ⟨1, by decide⟩ (n + 2)).Carrier,
              IsVertCycle D ⟨1, by decide⟩ (n + 1) c₁ ∧
              VertHomologous D ⟨0, by decide⟩ n c₀
                ((D.dh ⟨0, by decide⟩ (n + 1)).toFun c₁))) ∧
      (∀ (x : TotCarrier D (n + 1)),
        IsTotCycle D n x →
          (IsVertBoundary D ⟨1, by decide⟩ n (x ⟨1, by decide⟩) ↔
            ∃ c₀ : (D.obj ⟨0, by decide⟩ (n + 1)).Carrier,
              IsVertCycle D ⟨0, by decide⟩ n c₀ ∧
              TotHomologous D n x (col0Incl D (n + 1) c₀))) ∧
      (∀ (c₁ : (D.obj ⟨1, by decide⟩ (n + 2)).Carrier),
        IsVertCycle D ⟨1, by decide⟩ (n + 1) c₁ →
          ((∃ x : TotCarrier D (n + 2), IsTotCycle D (n + 1) x ∧ x ⟨1, by decide⟩ = c₁) ↔
            IsVertBoundary D ⟨0, by decide⟩ n
              ((D.dh ⟨0, by decide⟩ (n + 1)).toFun c₁)))) ∧
    ((∀ (S : ShortExactSeq) (c : S.C.Carrier),
        S.C.add c c = S.C.zero →
          (∃ a : S.A.Carrier, SnakeDeltaRel S c a) ∧
          (∀ a₁ a₂ : S.A.Carrier,
            SnakeDeltaRel S c a₁ → SnakeDeltaRel S c a₂ →
              ∃ u : S.A.Carrier, S.A.add a₁ (S.A.neg a₂) = S.A.add u u)) ∧
      (∃ (S_ns S_sp S_tr : ShortExactSeq)
         (hnsA : S_ns.A.Carrier = Fin 2) (hnsB : S_ns.B.Carrier = Fin 4)
         (hnsC : S_ns.C.Carrier = Fin 2)
         (hspA : S_sp.A.Carrier = Fin 2) (hspB : S_sp.B.Carrier = (Fin 2 × Fin 2))
         (hspC : S_sp.C.Carrier = Fin 2)
         (htrA : S_tr.A.Carrier = Fin 4) (htrB : S_tr.B.Carrier = Fin 4)
         (htrC : S_tr.C.Carrier = Unit)
         (D_ns D_sp D_tr : BoundedDoubleCx 1),
        (∀ x y : S_ns.A.Carrier, cast hnsA (S_ns.A.add x y) = cast hnsA x + cast hnsA y) ∧
        (∀ x y : S_ns.B.Carrier, cast hnsB (S_ns.B.add x y) = cast hnsB x + cast hnsB y) ∧
        (∀ x y : S_ns.C.Carrier, cast hnsC (S_ns.C.add x y) = cast hnsC x + cast hnsC y) ∧
        (∀ x y : S_sp.A.Carrier, cast hspA (S_sp.A.add x y) = cast hspA x + cast hspA y) ∧
        (∀ x y : S_sp.B.Carrier,
          cast hspB (S_sp.B.add x y) =
            ((cast hspB x).1 + (cast hspB y).1, (cast hspB x).2 + (cast hspB y).2)) ∧
        (∀ x y : S_sp.C.Carrier, cast hspC (S_sp.C.add x y) = cast hspC x + cast hspC y) ∧
        (∀ x y : S_tr.A.Carrier, cast htrA (S_tr.A.add x y) = cast htrA x + cast htrA y) ∧
        (∀ x y : S_tr.B.Carrier, cast htrB (S_tr.B.add x y) = cast htrB x + cast htrB y) ∧
        (∀ _ : S_tr.C.Carrier, cast htrC S_tr.C.zero = ()) ∧
        (∃ (e₁ : (D_ns.obj ⟨1, by decide⟩ 2).Carrier = S_ns.C.Carrier)
           (e₀ : (D_ns.obj ⟨0, by decide⟩ 1).Carrier = S_ns.A.Carrier),
          ∀ x, SnakeDeltaRel S_ns (cast e₁ x)
            (cast e₀ ((D_ns.dh ⟨0, by decide⟩ 1).toFun x))) ∧
        (∃ (e₁ : (D_sp.obj ⟨1, by decide⟩ 2).Carrier = S_sp.C.Carrier)
           (e₀ : (D_sp.obj ⟨0, by decide⟩ 1).Carrier = S_sp.A.Carrier),
          ∀ x, SnakeDeltaRel S_sp (cast e₁ x)
            (cast e₀ ((D_sp.dh ⟨0, by decide⟩ 1).toFun x))) ∧
        (∃ (e₁ : (D_tr.obj ⟨1, by decide⟩ 2).Carrier = S_tr.C.Carrier)
           (e₀ : (D_tr.obj ⟨0, by decide⟩ 1).Carrier = Fin 2),
          ∀ x, ∃ a : S_tr.A.Carrier,
            SnakeDeltaRel S_tr (cast e₁ x) a ∧
            (cast htrA a).val % 2 = (cast e₀ ((D_tr.dh ⟨0, by decide⟩ 1).toFun x)).val) ∧
        (∀ n : Nat, TotHomologyTrivial D_ns n) ∧
        (¬ TotHomologyTrivial D_sp 0 ∧ ¬ TotHomologyTrivial D_sp 1) ∧
        (¬ TotHomologyTrivial D_tr 0))) := by
  sorry

end OMA.S_mo_67051
