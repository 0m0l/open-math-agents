import Mathlib

/-!
# Distributions on primitive p-adic vectors as an inverse limit

Source: https://arxiv.org/abs/2512.11514 (Lemma \ref{lemma: inverse limit leads to distributions on X}
in `main.tex`).

The paper defines `X = ℤ_p^n \ (p ℤ_p)^n`, `X_r = (ℤ / p^r ℤ)^n \ (p ℤ / p^r ℤ)^n` for `r ≥ 1`,
transition maps `u_{r+1} : D(X_{r+1}, A) → D(X_r, A)` given by
`u_{r+1}(f)(x) = ∑_{x' ≡ x (mod p^r)} f(x')`, and `D(X, A)` as the abelian group of finitely
additive `A`-valued distributions on compact open subsets of `X` with left `GL_n(ℤ)`-action
`(g · λ)(U) = λ(g⁻¹ U)`. It asserts that `λ ↦ (λ_r)_r`, where `λ_r(x) = λ(U_{x/p^r})`, is a
`Γ`-equivariant (in fact `GL_n(ℤ)`-equivariant) group isomorphism `D(X, A) ≃ lim_r D(X_r, A)`.

Conventions mapped to Mathlib:
- Levels `r ≥ 1` are indexed by `k : ℕ` representing level `k + 1`.
- `primVec p n` is `{ x : Fin n → ℤ_[p] // ∃ i, PadicInt.toZMod (x i) ≠ 0 }`, equipped with the
  subtype topology from `Fin n → ℤ_[p]`.
- `primVecMod p n k` is
  `{ x : Fin n → ZMod (p ^ (k + 1)) // ∃ i, ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p) (x i) ≠ 0 }`.
- `distSpace p n A` consists of functions on `{ U : Set (primVec p n) // IsCompact U ∧ IsOpen U }`
  valued in an `AddCommGroup A` that send `∅` to `0` and are finitely additive on disjoint unions.
- `invLimDist p n A` is the inverse limit of `primVecMod p n k → A` along the summation maps
  `transMap p n A k`.
- We prove the `GL_n(ℤ)`-equivariant isomorphism `distSpace p n A ≃+ invLimDist p n A` with
  explicit forward map `λ ↦ (fun k x => λ (ball p n k x))`. Because the paper's `Γ` is a subgroup
  of `GL_n(ℤ)`, `GL_n(ℤ)`-equivariance immediately implies `Γ`-equivariance.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2512_11514

noncomputable section

/-- Primitive vectors `ℤ_p^n \ (p ℤ_p)^n`. -/
abbrev primVec (p n : ℕ) [Fact p.Prime] : Type :=
  { x : Fin n → ℤ_[p] // ∃ i : Fin n, PadicInt.toZModPow 1 (x i) ≠ 0 }

/-- Primitive vectors `(ℤ / p^(k+1) ℤ)^n \ (p ℤ / p^(k+1) ℤ)^n` at level `r = k + 1 ≥ 1`. -/
abbrev primVecMod (p n k : ℕ) : Type :=
  { x : Fin n → ZMod (p ^ (k + 1)) //
    ∃ i : Fin n, ZMod.castHom (pow_dvd_pow p (Nat.succ_pos k)) (ZMod (p ^ 1)) (x i) ≠ 0 }

/-- Reduction map `X_{k+1} → X_k` from level `k + 2` to level `k + 1`. -/
def redStep (p n k : ℕ) : primVecMod p n (k + 1) → primVecMod p n k := fun x =>
  ⟨fun i => ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1))) (x.1 i), by
    rcases x.2 with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hcomp :
        ZMod.castHom (pow_dvd_pow p (Nat.succ_pos k)) (ZMod (p ^ 1))
          (ZMod.castHom (pow_dvd_pow p (Nat.le_succ (k + 1))) (ZMod (p ^ (k + 1))) (x.1 i)) =
        ZMod.castHom (pow_dvd_pow p (Nat.succ_pos (k + 1))) (ZMod (p ^ 1)) (x.1 i) :=
      congrArg (fun f : ZMod (p ^ (k + 2)) →+* ZMod (p ^ 1) => f (x.1 i))
        (ZMod.castHom_comp (pow_dvd_pow p (Nat.succ_pos k))
          (pow_dvd_pow p (Nat.le_succ (k + 1))))
    rwa [hcomp]⟩

/-- Reduction map `X → X_k` modulo `p^(k+1)`. -/
def redProj (p n k : ℕ) [Fact p.Prime] : primVec p n → primVecMod p n k := fun x =>
  ⟨fun i => PadicInt.toZModPow (k + 1) (x.1 i), by
    rcases x.2 with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hcomp :
        ZMod.castHom (pow_dvd_pow p (Nat.succ_pos k)) (ZMod (p ^ 1))
          (PadicInt.toZModPow (k + 1) (x.1 i)) = PadicInt.toZModPow 1 (x.1 i) :=
      congrArg (fun f : ℤ_[p] →+* ZMod (p ^ 1) => f (x.1 i))
        (PadicInt.zmod_cast_comp_toZModPow 1 (k + 1) (Nat.succ_pos k))
    rwa [hcomp]⟩

/-- The compact open ball `U_{x/p^(k+1)} = redProj⁻¹ {x}` in `X`. -/
def padicBall (p n k : ℕ) [Fact p.Prime] (x : primVecMod p n k) : Set (primVec p n) :=
  redProj p n k ⁻¹' {x}

/-- Action of `GL_n(ℤ)` on `primVec p n` by left matrix-vector multiplication. -/
def glActVec (p n : ℕ) [Fact p.Prime] (g : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : primVec p n) : primVec p n :=
  ⟨(g.1.map (Int.castRingHom ℤ_[p])).mulVec x.1, by
    by_contra hall
    push Not at hall
    rcases x.2 with ⟨i, hi⟩
    apply hi
    have hmul : ((g⁻¹.1.map (Int.castRingHom ℤ_[p])).mulVec
        ((g.1.map (Int.castRingHom ℤ_[p])).mulVec x.1)) i = x.1 i := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, show g⁻¹.1 * g.1 = 1 from
        congrArg Units.val (inv_mul_cancel g)]
      simp [Matrix.map_one]
    rw [← hmul]
    have hrow : ((g⁻¹.1.map (Int.castRingHom ℤ_[p])).mulVec
        ((g.1.map (Int.castRingHom ℤ_[p])).mulVec x.1)) i =
        ∑ j : Fin n, (g⁻¹.1.map (Int.castRingHom ℤ_[p])) i j *
          ((g.1.map (Int.castRingHom ℤ_[p])).mulVec x.1) j := rfl
    rw [hrow, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul, hall j, mul_zero]⟩

/-- Action of `GL_n(ℤ)` on `primVecMod p n k` by left matrix-vector multiplication. -/
def glActMod (p n k : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) ℤ)
    (x : primVecMod p n k) : primVecMod p n k :=
  ⟨(g.1.map (Int.castRingHom (ZMod (p ^ (k + 1))))).mulVec x.1, by
    by_contra hall
    push Not at hall
    rcases x.2 with ⟨i, hi⟩
    apply hi
    have hmul : ((g⁻¹.1.map (Int.castRingHom (ZMod (p ^ (k + 1))))).mulVec
        ((g.1.map (Int.castRingHom (ZMod (p ^ (k + 1))))).mulVec x.1)) i = x.1 i := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, show g⁻¹.1 * g.1 = 1 from
        congrArg Units.val (inv_mul_cancel g)]
      simp [Matrix.map_one]
    rw [← hmul]
    have hrow : ((g⁻¹.1.map (Int.castRingHom (ZMod (p ^ (k + 1))))).mulVec
        ((g.1.map (Int.castRingHom (ZMod (p ^ (k + 1))))).mulVec x.1)) i =
        ∑ j : Fin n, (g⁻¹.1.map (Int.castRingHom (ZMod (p ^ (k + 1))))) i j *
          ((g.1.map (Int.castRingHom (ZMod (p ^ (k + 1))))).mulVec x.1) j := rfl
    rw [hrow, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_mul, hall j, mul_zero]⟩

/-- Finitely additive `A`-valued distributions on compact open subsets of `primVec p n`. -/
def distSpace (p n : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] : Type :=
  { μ : { U : Set (primVec p n) // IsCompact U ∧ IsOpen U } → A //
    (∀ h : IsCompact (∅ : Set (primVec p n)) ∧ IsOpen (∅ : Set (primVec p n)), μ ⟨∅, h⟩ = 0) ∧
    (∀ (U V : { S : Set (primVec p n) // IsCompact S ∧ IsOpen S })
       (hUV : IsCompact (U.1 ∪ V.1) ∧ IsOpen (U.1 ∪ V.1)),
       Disjoint U.1 V.1 → μ ⟨U.1 ∪ V.1, hUV⟩ = μ U + μ V) }

/-- Pointwise `AddCommGroup` structure on `distSpace p n A`. -/
abbrev distSpaceAddCommGroup (p n : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] :
    AddCommGroup (distSpace p n A) where
  add μ ν :=
    ⟨fun U => μ.1 U + ν.1 U,
     fun h => by dsimp only; rw [μ.2.1 h, ν.2.1 h, add_zero],
     fun U V hUV hdisj => by dsimp only; rw [μ.2.2 U V hUV hdisj, ν.2.2 U V hUV hdisj]; abel⟩
  zero := ⟨fun _ => 0, fun _ => rfl, fun _ _ _ _ => (add_zero 0).symm⟩
  neg μ :=
    ⟨fun U => -μ.1 U,
     fun h => by dsimp only; rw [μ.2.1 h, neg_zero],
     fun U V hUV hdisj => by dsimp only; rw [μ.2.2 U V hUV hdisj, neg_add]⟩
  add_assoc _ _ _ := Subtype.ext (funext fun _ => add_assoc _ _ _)
  zero_add _ := Subtype.ext (funext fun _ => zero_add _)
  add_zero _ := Subtype.ext (funext fun _ => add_zero _)
  nsmul m μ :=
    ⟨fun U => m • μ.1 U,
     fun h => by dsimp only; rw [μ.2.1 h, smul_zero],
     fun U V hUV hdisj => by dsimp only; rw [μ.2.2 U V hUV hdisj, smul_add]⟩
  nsmul_zero _ := Subtype.ext (funext fun _ => zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (funext fun _ => succ_nsmul _ _)
  zsmul z μ :=
    ⟨fun U => z • μ.1 U,
     fun h => by dsimp only; rw [μ.2.1 h, smul_zero],
     fun U V hUV hdisj => by dsimp only; rw [μ.2.2 U V hUV hdisj, smul_add]⟩
  zsmul_zero' _ := Subtype.ext (funext fun _ => zero_zsmul _)
  zsmul_succ' m μ := Subtype.ext (funext fun U => by
    change ((m : ℤ) + 1) • μ.1 U = (m : ℤ) • μ.1 U + μ.1 U
    rw [add_smul, one_smul])
  zsmul_neg' m μ := Subtype.ext (funext fun U => by
    change Int.negSucc m • μ.1 U = -((m.succ : ℤ) • μ.1 U)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := Subtype.ext (funext fun _ => neg_add_cancel _)
  add_comm _ _ := Subtype.ext (funext fun _ => add_comm _ _)

/-- Transition map `u_{k+2} : D(X_{k+1}, A) → D(X_k, A)` summing over fibers of `redStep`. -/
def transMap (p n : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] (k : ℕ)
    (f : primVecMod p n (k + 1) → A) : primVecMod p n k → A :=
  let _ : NeZero (p ^ (k + 2)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  fun x =>
    ∑ x' ∈ (Finset.univ : Finset (primVecMod p n (k + 1))).filter (fun y => redStep p n k y = x), f x'

/-- The inverse limit `lim_{k : ℕ} D(X_k, A)` along the summation maps `transMap`. -/
def invLimDist (p n : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] : Type :=
  { f : ∀ k : ℕ, primVecMod p n k → A // ∀ k : ℕ, transMap p n A k (f (k + 1)) = f k }

/-- Pointwise `AddCommGroup` structure on `invLimDist p n A`. -/
abbrev invLimDistAddCommGroup (p n : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A] :
    AddCommGroup (invLimDist p n A) where
  add f g :=
    ⟨fun k x => f.1 k x + g.1 k x,
     fun k => by
       funext x
       change ∑ x' ∈ _, (f.1 (k + 1) x' + g.1 (k + 1) x') = f.1 k x + g.1 k x
       rw [Finset.sum_add_distrib]
       exact congrArg₂ (· + ·) (congrFun (f.2 k) x) (congrFun (g.2 k) x)⟩
  zero :=
    ⟨fun _ _ => 0, fun k => by funext x; change ∑ x' ∈ _, (0 : A) = 0; simp⟩
  neg f :=
    ⟨fun k x => -f.1 k x,
     fun k => by
       funext x
       change ∑ x' ∈ _, -(f.1 (k + 1) x') = -(f.1 k x)
       rw [Finset.sum_neg_distrib]
       exact congrArg Neg.neg (congrFun (f.2 k) x)⟩
  add_assoc _ _ _ := Subtype.ext (funext fun _ => funext fun _ => add_assoc _ _ _)
  zero_add _ := Subtype.ext (funext fun _ => funext fun _ => zero_add _)
  add_zero _ := Subtype.ext (funext fun _ => funext fun _ => add_zero _)
  nsmul m f :=
    ⟨fun k x => m • f.1 k x,
     fun k => by
       funext x
       change ∑ x' ∈ _, m • f.1 (k + 1) x' = m • f.1 k x
       rw [← Finset.smul_sum]
       exact congrArg (m • ·) (congrFun (f.2 k) x)⟩
  nsmul_zero _ := Subtype.ext (funext fun _ => funext fun _ => zero_nsmul _)
  nsmul_succ _ _ := Subtype.ext (funext fun _ => funext fun _ => succ_nsmul _ _)
  zsmul z f :=
    ⟨fun k x => z • f.1 k x,
     fun k => by
       funext x
       change ∑ x' ∈ _, z • f.1 (k + 1) x' = z • f.1 k x
       rw [← Finset.smul_sum]
       exact congrArg (z • ·) (congrFun (f.2 k) x)⟩
  zsmul_zero' _ := Subtype.ext (funext fun _ => funext fun _ => zero_zsmul _)
  zsmul_succ' m f := Subtype.ext (funext fun k => funext fun x => by
    change ((m : ℤ) + 1) • f.1 k x = (m : ℤ) • f.1 k x + f.1 k x
    rw [add_smul, one_smul])
  zsmul_neg' m f := Subtype.ext (funext fun k => funext fun x => by
    change Int.negSucc m • f.1 k x = -((m.succ : ℤ) • f.1 k x)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel _ := Subtype.ext (funext fun _ => funext fun _ => neg_add_cancel _)
  add_comm _ _ := Subtype.ext (funext fun _ => funext fun _ => add_comm _ _)

theorem main :
    ∀ (p n : ℕ) [Fact p.Prime] (A : Type) [AddCommGroup A],
      ∃ (hball : ∀ (k : ℕ) (x : primVecMod p n k),
          IsCompact (padicBall p n k x) ∧ IsOpen (padicBall p n k x))
        (e : @AddEquiv (distSpace p n A) (invLimDist p n A)
          (distSpaceAddCommGroup p n A).toAdd (invLimDistAddCommGroup p n A).toAdd),
        (∀ (μ : distSpace p n A) (k : ℕ) (x : primVecMod p n k),
          (e μ).1 k x = μ.1 ⟨padicBall p n k x, hball k x⟩) ∧
        (∀ (g : Matrix.GeneralLinearGroup (Fin n) ℤ) (μ₁ μ₂ : distSpace p n A),
          (∀ (U : { S : Set (primVec p n) // IsCompact S ∧ IsOpen S })
             (hU : IsCompact (glActVec p n g⁻¹ '' U.1) ∧ IsOpen (glActVec p n g⁻¹ '' U.1)),
             μ₂.1 U = μ₁.1 ⟨glActVec p n g⁻¹ '' U.1, hU⟩) →
          ∀ (k : ℕ) (x : primVecMod p n k),
            (e μ₂).1 k x = (e μ₁).1 k (glActMod p n k g⁻¹ x)) := by
  sorry

end

end OMA.S_arxiv_2512_11514
