import Mathlib

/-!
# Bijection between I-equivalence classes of tame Langlands parameters and q-stable semisimple classes

Source: https://arxiv.org/abs/2303.13454 (Section `Deligne`, Lemma `transfer` in `main.tex`).

Statement: Let `p` be a prime, `q = p^f` (`f ≥ 1`) a prime power (the residue field
cardinality of a non-archimedean local field `F`), and `I_t = ℤ̂^{(p')} = lim_{p ∤ n} ℤ/nℤ`
the tame inertia group with topological generator `σ = (1 mod n)_n`. Let
`W_t = I_t ⋊ ℤ` be the tame Weil group in which the geometric Frobenius generator `Fr`
satisfies `Fr · σ^q · Fr⁻¹ = σ` (i.e. `Fr` acts on `I_t` by multiplication by `q⁻¹`,
which is well-defined because `gcd(q, n) = 1` for every `p ∤ n`).

Let `G` be a subgroup of `GL_m(K)` over an algebraically closed field `K` of characteristic
`0` (in the paper, `G = Ĝ(ℚ̄_ℓ)` is the dual group of a split reductive group) that is
closed under multiplicative Jordan-Chevalley decomposition (`g = g_s g_u` with `g_s, g_u ∈ G`,
`g_s` semisimple, `g_u` unipotent, `g_s g_u = g_u g_s`). Let:
- `TameParamI G` be the set of `I_t`-equivalence classes of continuous homomorphisms
  `r : W_t →* G` with open kernel (equivalently, `r|_{I_t}` factors through `ℤ/nℤ` for some
  `n > 0` with `p ∤ n`) such that `r(w)` is semisimple (diagonalizable over `K`) for all
  `w ∈ W_t`.
- `ConjQ G` be the set of `G`-conjugacy classes of semisimple elements `s ∈ G` such that
  `s` and `s^q` are `G`-conjugate.

Then:
1. Evaluation at the topological generator `σ ∈ I_t`, `[r] ↦ [r(σ)]`, defines a bijection
   `transfer : TameParamI G ≃ ConjQ G`.
2. For any two such groups `G₁ ≤ GL_{m₁}(K)` and `G₂ ≤ GL_{m₂}(K)` and any group
   homomorphism `ρ : G₁ →* G₂` preserving semisimplicity, the diagram
   `transfer ∘ ρ_* = ρ_* ∘ transfer` commutes.

Conventions mapped to Mathlib:
- `GL_m(K)` is `Matrix.GeneralLinearGroup (Fin m) K`, and semisimplicity of `g ∈ GL_m(K)`
  is diagonalizability over `K`: `∃ P : GL (Fin m) K, ∃ d : Fin m → Kˣ, P * g * P⁻¹ = Matrix.diagonal (fun i => (d i : K))` (equivalent to `IsSemisimple` over an algebraically closed field `K`!).
- Unipotence of `u ∈ GL_m(K)` is nilpotence of `(u : Matrix (Fin m) (Fin m) K) - 1`.
- Notice that `GL_m(K)` itself (`G = ⊤`) satisfies Jordan-Chevalley closure directly;
  assuming it as a hypothesis on `G ≤ GL_m(K)` covers every linear algebraic group
  (in particular every split connected reductive group `Ĝ`) over `ℚ̄_ℓ`.
- Continuity with open kernel for a homomorphism `r : W_t →* G` into the discrete group `G`
  (where `W_t / I_t ≅ ℤ` is discrete) is expressed directly as
  `∃ n : PPrime p, ∀ x : TameInertia p, x.val n = 0 → r (inI x) = 1`.
- By the remark right after Lemma `transfer` in `main.tex`, `(r, N)` is `I`-equivalent to
  `(r, 0)`, so `I`-equivalence classes depend only on `r`.
- Note on `K`: the proof only uses `[Field K] [IsAlgClosed K] [CharZero K]`.
- Not stated: the identification of `I/P` with `Hom((ℚ/ℤ)_{p'}, k^×)` via a fixed choice of
  compatible roots of unity (we start directly from the profinite generator `σ` of `I/P`),
  the `p`-adic Deligne epsilon factor formulas, and the depth-zero Bernstein center theorem.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2303_13454

/-- Positive integers not divisible by `p`. -/
abbrev PPrime (p : ℕ) := {n : ℕ // 0 < n ∧ ¬ p ∣ n}

/-- The tame inertia group `ℤ̂^{(p')} = lim_{p ∤ n} ℤ/nℤ`. -/
structure TameInertia (p : ℕ) where
  val : ∀ n : PPrime p, ZMod n.val
  compat : ∀ (m n : PPrime p) (h : m.val ∣ n.val), ZMod.castHom h (ZMod m.val) (val n) = val m

instance (p : ℕ) : AddCommGroup (TameInertia p) where
  add x y := ⟨fun n => x.val n + y.val n, fun m n h => by rw [map_add, x.compat, y.compat]⟩
  zero := ⟨fun _ => 0, fun _ _ _ => map_zero _⟩
  neg x := ⟨fun n => -x.val n, fun m n h => by rw [map_neg, x.compat]⟩
  add_assoc x y z := by
    change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext _; exact add_assoc _ _ _
  zero_add x := by
    cases x; change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext _; exact zero_add _
  add_zero x := by
    cases x; change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext _; exact add_zero _
  neg_add_cancel x := by
    change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext _; exact neg_add_cancel _
  add_comm x y := by
    change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext _; exact add_comm _ _
  nsmul k x := ⟨fun n => k • x.val n, fun m n h => by rw [map_nsmul, x.compat]⟩
  nsmul_zero x := by
    change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext _; exact zero_nsmul _
  nsmul_succ k x := by
    change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext _; exact succ_nsmul _ _
  zsmul k x := ⟨fun n => k • x.val n, fun m n h => by rw [map_zsmul, x.compat]⟩
  zsmul_zero' x := by
    change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext _; exact zero_zsmul _
  zsmul_succ' k x := by
    change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext _; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' k x := by
    change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext _; exact SubNegMonoid.zsmul_neg' _ _

/-- Topological generator `σ = (1 mod n)_n` of `TameInertia p`. -/
def sigma (p : ℕ) : TameInertia p :=
  ⟨fun _ => 1, fun _ _ _ => map_one _⟩

/-- Multiplication by `q` as an automorphism of `TameInertia p` when `q` is coprime to every
`p'` integer `n`. -/
def mulQEquiv {p q : ℕ} (hq : ∀ n : PPrime p, Nat.Coprime q n.val) :
    TameInertia p ≃+ TameInertia p where
  toFun x := ⟨fun n => (q : ZMod n.val) * x.val n, fun m n h => by
    rw [map_mul, map_natCast, x.compat]⟩
  invFun x := ⟨fun n => ((ZMod.unitOfCoprime q (hq n))⁻¹ : (ZMod n.val)ˣ) * x.val n, fun m n h => by
    rw [map_mul, x.compat]
    congr 1
    have hmul : (q : ZMod n.val) * ((ZMod.unitOfCoprime q (hq n))⁻¹ : (ZMod n.val)ˣ) = 1 :=
      Units.mul_inv (ZMod.unitOfCoprime q (hq n))
    have hcast := congrArg (ZMod.castHom h (ZMod m.val)) hmul
    rw [map_mul, map_natCast, map_one] at hcast
    have hm : (q : ZMod m.val) * ((ZMod.unitOfCoprime q (hq m))⁻¹ : (ZMod m.val)ˣ) = 1 :=
      Units.mul_inv (ZMod.unitOfCoprime q (hq m))
    calc
      ZMod.castHom h (ZMod m.val) ↑(ZMod.unitOfCoprime q (hq n))⁻¹
          = ZMod.castHom h (ZMod m.val) ↑(ZMod.unitOfCoprime q (hq n))⁻¹ * 1 := (mul_one _).symm
      _ = ZMod.castHom h (ZMod m.val) ↑(ZMod.unitOfCoprime q (hq n))⁻¹ *
            ((q : ZMod m.val) * ↑(ZMod.unitOfCoprime q (hq m))⁻¹) := by rw [hm]
      _ = ((q : ZMod m.val) * ZMod.castHom h (ZMod m.val) ↑(ZMod.unitOfCoprime q (hq n))⁻¹) *
            ↑(ZMod.unitOfCoprime q (hq m))⁻¹ := by ring
      _ = 1 * ↑(ZMod.unitOfCoprime q (hq m))⁻¹ := by rw [hcast]
      _ = ↑(ZMod.unitOfCoprime q (hq m))⁻¹ := one_mul _⟩
  left_inv x := by
    cases x; change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext n
    rw [← mul_assoc]
    have hmul : ((ZMod.unitOfCoprime q (hq n))⁻¹ : (ZMod n.val)ˣ) * (q : ZMod n.val) = 1 :=
      Units.inv_mul (ZMod.unitOfCoprime q (hq n))
    rw [hmul, one_mul]
  right_inv x := by
    cases x; change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext n
    rw [← mul_assoc]
    have hmul : (q : ZMod n.val) * ((ZMod.unitOfCoprime q (hq n))⁻¹ : (ZMod n.val)ˣ) = 1 :=
      Units.mul_inv (ZMod.unitOfCoprime q (hq n))
    rw [hmul, one_mul]
  map_add' x y := by
    change TameInertia.mk _ _ = TameInertia.mk _ _
    congr 1; funext n; exact mul_add _ _ _

/-- The Frobenius action `Fr ↦ (x ↦ q⁻¹ x)` on `Multiplicative (TameInertia p)`,
ensuring `Fr · σ^q · Fr⁻¹ = σ`. -/
def frobAction {p q : ℕ} (hq : ∀ n : PPrime p, Nat.Coprime q n.val) :
    Multiplicative ℤ →* MulAut (Multiplicative (TameInertia p)) where
  toFun k :=
    ((AddEquiv.toMultiplicative (mulQEquiv hq))⁻¹ : MulAut (Multiplicative (TameInertia p))) ^
      (Multiplicative.toAdd k)
  map_one' := by simp
  map_mul' a b := by
    change _ ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) = _
    rw [zpow_add]

/-- The tame Weil group `W_t = I_t ⋊ ℤ` with `Fr · σ^q · Fr⁻¹ = σ`. -/
abbrev TameWeil (p q : ℕ) (hq : ∀ n : PPrime p, Nat.Coprime q n.val) :=
  SemidirectProduct (Multiplicative (TameInertia p)) (Multiplicative ℤ) (frobAction hq)

/-- Diagonalizability (semisimplicity) of an element of `GL_m(K)`. -/
def IsSSMat {m : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin m) K) : Prop :=
  ∃ (P : Matrix.GeneralLinearGroup (Fin m) K) (d : Fin m → Kˣ),
    (P * g * P⁻¹).val = Matrix.diagonal (fun i => (d i : K))

/-- Unipotence of an element of `GL_m(K)`. -/
def IsUnipMat {m : ℕ} {K : Type} [Field K] (g : Matrix.GeneralLinearGroup (Fin m) K) : Prop :=
  IsNilpotent (g.val - 1)

/-- A subgroup `G ≤ GL_m(K)` closed under multiplicative Jordan-Chevalley decomposition. -/
def JordanClosed {m : ℕ} {K : Type} [Field K] (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)) :
    Prop :=
  ∀ g ∈ G, ∃ (gs gu : Matrix.GeneralLinearGroup (Fin m) K),
    gs ∈ G ∧ gu ∈ G ∧ IsSSMat gs ∧ IsUnipMat gu ∧ Commute gs gu ∧ g = gs * gu

/-- Tame Langlands parameter (with `N = 0`) into `G ≤ GL_m(K)`: continuous with open kernel
on `I_t` and semisimple image on all of `W_t`. -/
def IsTameParam {p q m : ℕ} (hq : ∀ n : PPrime p, Nat.Coprime q n.val) {K : Type} [Field K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) K))
    (r : TameWeil p q hq →* G) : Prop :=
  (∃ n : PPrime p, ∀ x : TameInertia p, x.val n = 0 →
    r (SemidirectProduct.inl (Multiplicative.ofAdd x)) = 1) ∧
  (∀ w : TameWeil p q hq, IsSSMat (r w).val)

/-- `I`-equivalence relation on tame Langlands parameters. -/
def iEquivSetoid {p q m : ℕ} (hq : ∀ n : PPrime p, Nat.Coprime q n.val) {K : Type} [Field K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)) :
    Setoid {r : TameWeil p q hq →* G // IsTameParam hq G r} where
  r r₁ r₂ := ∃ x : G, ∀ t : TameInertia p,
    x * r₁.val (SemidirectProduct.inl (Multiplicative.ofAdd t)) * x⁻¹ =
      r₂.val (SemidirectProduct.inl (Multiplicative.ofAdd t))
  iseqv :=
    { refl := fun r => ⟨1, fun _ => by simp⟩
      symm := fun ⟨x, hx⟩ => ⟨x⁻¹, fun t => by
        rw [← hx t]; group⟩
      trans := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨y * x, fun t => by
        rw [← hy t, ← hx t]; group⟩ }

/-- Set `Φ^t_{G, F, I}` of `I`-equivalence classes of tame Langlands parameters into `G`. -/
abbrev TameParamI {p q m : ℕ} (hq : ∀ n : PPrime p, Nat.Coprime q n.val) {K : Type} [Field K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)) :=
  Quotient (iEquivSetoid hq G)

/-- Conjugacy relation on `q`-power-stable semisimple elements of `G`. -/
def conjQSetoid {q m : ℕ} {K : Type} [Field K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)) :
    Setoid {s : G // IsSSMat s.val ∧ ∃ g : G, g * s * g⁻¹ = s ^ q} where
  r s₁ s₂ := ∃ x : G, x * s₁.val * x⁻¹ = s₂.val
  iseqv :=
    { refl := fun _ => ⟨1, by simp⟩
      symm := fun ⟨x, hx⟩ => ⟨x⁻¹, by rw [← hx]; group⟩
      trans := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨y * x, by rw [← hy, ← hx]; group⟩ }

/-- Set `(T̂ // W)^{[q]}` of `G`-conjugacy classes of semisimple `s ∈ G` with `s ~ s^q`. -/
abbrev ConjQ (q : ℕ) {m : ℕ} {K : Type} [Field K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)) :=
  Quotient (conjQSetoid (q := q) G)

/-- Evaluation of a tame Langlands parameter at the topological generator `σ ∈ I_t`. -/
def evalAtSigma {p q m : ℕ} (hq : ∀ n : PPrime p, Nat.Coprime q n.val) {K : Type} [Field K]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) K))
    (r : {r : TameWeil p q hq →* G // IsTameParam hq G r}) :
    {s : G // IsSSMat s.val ∧ ∃ g : G, g * s * g⁻¹ = s ^ q} :=
  ⟨r.val (SemidirectProduct.inl (Multiplicative.ofAdd (sigma p))),
    r.property.2 _,
    r.val (SemidirectProduct.inr (Multiplicative.ofAdd (-1))),
    by
      have hrel :
          SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ℤ)) *
            SemidirectProduct.inl (Multiplicative.ofAdd (sigma p)) *
            (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ℤ)))⁻¹ =
          (SemidirectProduct.inl (Multiplicative.ofAdd (sigma p)) : TameWeil p q hq) ^ q := by
        have hact :
            SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ℤ)) *
              SemidirectProduct.inl (Multiplicative.ofAdd (sigma p)) *
              (SemidirectProduct.inr (Multiplicative.ofAdd (-1 : ℤ)))⁻¹ =
            (SemidirectProduct.inl
              ((frobAction hq (Multiplicative.ofAdd (-1 : ℤ))) (Multiplicative.ofAdd (sigma p))) :
                TameWeil p q hq) := by
          rw [← map_inv, ← SemidirectProduct.inl_aut]
        rw [hact, ← map_pow]
        congr 1
        change (frobAction hq (Multiplicative.ofAdd (-1 : ℤ))) (Multiplicative.ofAdd (sigma p)) =
          Multiplicative.ofAdd (q • sigma p)
        simp only [frobAction, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
          zpow_neg_one, inv_inv]
        change Multiplicative.ofAdd (mulQEquiv hq (sigma p)) = Multiplicative.ofAdd (q • sigma p)
        congr 1
        change TameInertia.mk _ _ = TameInertia.mk _ _
        congr 1; funext n
        simp [sigma, nsmul_eq_mul]
      rw [← map_inv, ← map_mul, ← map_mul, hrel, map_pow]⟩

/-- Lemma `transfer`: evaluation at the topological generator `σ ∈ I_t` induces a bijection
`Φ^t_{G, F, I} ≃ (T̂ // W)^{[q]}` natural in every semisimplicity-preserving homomorphism
`ρ : H →* G`. -/
theorem main :
    ∀ (p f : ℕ) (hp : p.Prime), 1 ≤ f →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
    let q := p ^ f
    let hq : ∀ n : PPrime p, Nat.Coprime q n.val :=
      fun n => (Nat.Prime.coprime_iff_not_dvd hp).mpr n.property.2 |>.pow_left f
    (∀ (m : ℕ) (G : Subgroup (Matrix.GeneralLinearGroup (Fin m) K)),
      JordanClosed G →
      ∃ e : TameParamI hq G ≃ ConjQ q G,
        ∀ r : {r : TameWeil p q hq →* G // IsTameParam hq G r},
          e (Quotient.mk _ r) = Quotient.mk _ (evalAtSigma hq G r)) ∧
    (∀ (m₁ m₂ : ℕ)
      (H : Subgroup (Matrix.GeneralLinearGroup (Fin m₁) K))
      (G : Subgroup (Matrix.GeneralLinearGroup (Fin m₂) K))
      (eH : TameParamI hq H ≃ ConjQ q H)
      (eG : TameParamI hq G ≃ ConjQ q G),
      (∀ r : {r : TameWeil p q hq →* H // IsTameParam hq H r},
        eH (Quotient.mk _ r) = Quotient.mk _ (evalAtSigma hq H r)) →
      (∀ r : {r : TameWeil p q hq →* G // IsTameParam hq G r},
        eG (Quotient.mk _ r) = Quotient.mk _ (evalAtSigma hq G r)) →
      ∀ (ρ : H →* G) (hρ : ∀ x : H, IsSSMat x.val → IsSSMat (ρ x).val)
        (r : {r : TameWeil p q hq →* H // IsTameParam hq H r}),
        eG (Quotient.mk _ ⟨ρ.comp r.val,
            ⟨by obtain ⟨n, hn⟩ := r.property.1
                exact ⟨n, fun x hx => by simp [hn x hx]⟩,
             fun w => hρ _ (r.property.2 w)⟩⟩) =
          Quotient.liftOn (eH (Quotient.mk _ r))
            (fun s => Quotient.mk (conjQSetoid (q := q) G) ⟨ρ s.val, hρ _ s.property.1,
              by obtain ⟨g, hg⟩ := s.property.2
                 exact ⟨ρ g, by rw [← map_inv, ← map_mul, ← map_mul, hg, map_pow]⟩⟩)
            (fun _ _ ⟨x, hx⟩ => Quotient.sound ⟨ρ x, by rw [← map_inv, ← map_mul, ← map_mul, hx]⟩)) := by
  sorry

end OMA.S_arxiv_2303_13454
