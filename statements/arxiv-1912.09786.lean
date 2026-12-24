import Mathlib

/-!
# Regular sequences and initial ideals for the V-tilde filtration (arXiv:1912.09786)

Source: https://arxiv.org/abs/1912.09786
Main reference: Lemma `lem:reg-seq-Groebner` and Corollary `cor:Involutive_V-Filt`
(Section 3, lines 1410-1565 of `main.tex`), on the ring
`G_n = C{t, x_1, ..., x_n}[T, X_1, ..., X_n]` with its decreasing `Z`-filtration
`V~^d G_n` defined by `ord_t - ord_T >= d`.

Conventions mapped to Mathlib:
- `ZFiltration G` packages a decreasing (`antitone`) multiplicative `Z`-filtration
  `V : Z -> AddSubgroup G` on a commutative ring `G` with `1 in V 0` and exact order
  existence (`x != 0 -> exists d, x in V d and x notin V (d + 1)`). This covers
  `G_n = C{t, x_1, ..., x_n}[T, X_1, ..., X_n]` as a subring of the formal ring
  `VtildeAmbient n = MvPolynomial (Fin (n + 1)) (MvPowerSeries (Fin (n + 1)) Complex)`
  (where index `0` corresponds to `t` in the power series and `T` in the polynomial,
  and indices `1..n` correspond to `x_i` and `X_i`).
- `GrRing F` is the associated graded commutative ring
  `DirectSum Z (fun d => F.V d / (F.V (d + 1)).addSubgroupOf (F.V d))`,
  and `sigma F x` is the principal symbol of `x` in `GrRing F` (and `0` for `x = 0`).
- Regular sequences use Mathlib's `RingTheory.Sequence.IsRegular`.
- The paper states `sigma(I) = (sigma(f_1), ..., sigma(f_k))` as an equality of ideals
  in `gr`, i.e., `Ideal.span (sigma F '' (Ideal.ofList fs : Set G)) = Ideal.ofList (fs.map (sigma F))`;
  we prove the stronger pointwise membership `sigma F f in Ideal.ofList (fs.map (sigma F))`
  for every `f in Ideal.ofList fs`, together with the standard-representation consequence
  of Corollary `cor:Involutive_V-Filt` (every `f in Ideal.ofList fs` equals a sum
  `sum g_i * f_i` with `g_i * f_i in F.V (ord F f)` whenever `f != 0`, and `g_i = 0` when `f = 0`).

What is formalized:
1. Lemma `lem:reg-seq-Groebner` and the standard-representation part of Corollary
   `cor:Involutive_V-Filt` for any commutative ring `G` equipped with a `ZFiltration`.
2. Construction of the paper's `V~`-filtration on `VtildeAmbient n` and its restriction
   to any subring `S` (in particular the convergent subring `C{t, x_1, ..., x_n}[T, X_1, ..., X_n]`),
   so part 1 applies verbatim to `S`.
3. A sharpness witness on `VtildeAmbient 1`: the non-regular pair `[x + t, x]` has
   `t in Ideal.ofList [x + t, x]` with `sigma t notin Ideal.ofList [sigma (x + t), sigma x]`.

Not formalized here: the concrete SK-free-divisor application identifying the symbols of
the specific generators of `I(h)` in Corollary `cor:Involutive_V-Filt`, nor analytic
convergence of power series beyond applying part 2 to an arbitrary subring `S`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1912_09786

/-- A decreasing, multiplicative, separated, exhaustive `ℤ`-filtration on a commutative ring. -/
structure ZFiltration (G : Type*) [CommRing G] where
  V : ℤ → AddSubgroup G
  antitone : ∀ {a b : ℤ}, a ≤ b → V b ≤ V a
  one_mem : (1 : G) ∈ V 0
  mul_mem : ∀ {a b : ℤ} {x y : G}, x ∈ V a → y ∈ V b → x * y ∈ V (a + b)
  exists_ord : ∀ x : G, x ≠ 0 → ∃ d : ℤ, x ∈ V d ∧ x ∉ V (d + 1)

/-- The filtration order of `x` (maximum `d` with `x ∈ V d`, or `0` when `x = 0`). -/
noncomputable def ord {G : Type*} [CommRing G] (F : ZFiltration G) (x : G) : ℤ :=
  @dite ℤ (x ≠ 0) (Classical.propDecidable _) (fun hx => (F.exists_ord x hx).choose) (fun _ => 0)

/-- The `d`-th graded piece `V^d / V^{d+1}` of a `ZFiltration`. -/
abbrev GrPiece {G : Type*} [CommRing G] (F : ZFiltration G) (d : ℤ) : Type _ :=
  F.V d ⧸ (F.V (d + 1)).addSubgroupOf (F.V d)

private def grMul {G : Type*} [CommRing G] (F : ZFiltration G) (a b : ℤ) :
    GrPiece F a →+ GrPiece F b →+ GrPiece F (a + b) :=
  QuotientAddGroup.lift _
    { toFun := fun x =>
        QuotientAddGroup.lift _
          { toFun := fun y =>
              (QuotientAddGroup.mk ⟨x.1 * y.1, F.mul_mem x.2 y.2⟩ : GrPiece F (a + b))
            map_zero' := by
              change (QuotientAddGroup.mk ⟨x.1 * 0, _⟩ : GrPiece F (a + b)) = 0
              rw [QuotientAddGroup.eq_zero_iff]
              change x.1 * 0 ∈ F.V (a + b + 1)
              rw [mul_zero]
              exact (F.V (a + b + 1)).zero_mem
            map_add' := fun y₁ y₂ => by
              change (QuotientAddGroup.mk ⟨x.1 * (y₁.1 + y₂.1), _⟩ : GrPiece F (a + b)) =
                QuotientAddGroup.mk ⟨x.1 * y₁.1, _⟩ + QuotientAddGroup.mk ⟨x.1 * y₂.1, _⟩
              rw [← QuotientAddGroup.mk_add]
              exact congrArg QuotientAddGroup.mk (Subtype.ext (mul_add x.1 y₁.1 y₂.1)) }
          (by
            intro y hy
            change (QuotientAddGroup.mk ⟨x.1 * y.1, _⟩ : GrPiece F (a + b)) = 0
            rw [QuotientAddGroup.eq_zero_iff]
            exact F.antitone (by omega) (F.mul_mem x.2 hy))
      map_zero' := by
        ext y
        change (QuotientAddGroup.mk ⟨0 * y.1, _⟩ : GrPiece F (a + b)) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        change 0 * y.1 ∈ F.V (a + b + 1)
        rw [zero_mul]
        exact (F.V (a + b + 1)).zero_mem
      map_add' := fun x₁ x₂ => by
        ext y
        change (QuotientAddGroup.mk ⟨(x₁.1 + x₂.1) * y.1, _⟩ : GrPiece F (a + b)) =
          QuotientAddGroup.mk ⟨x₁.1 * y.1, _⟩ + QuotientAddGroup.mk ⟨x₂.1 * y.1, _⟩
        rw [← QuotientAddGroup.mk_add]
        exact congrArg QuotientAddGroup.mk (Subtype.ext (add_mul x₁.1 x₂.1 y.1)) }
    (by
      intro x hx
      ext y
      change (QuotientAddGroup.mk ⟨x.1 * y.1, _⟩ : GrPiece F (a + b)) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      exact F.antitone (by omega) (F.mul_mem hx y.2))

private def natCastMem {G : Type*} [CommRing G] (F : ZFiltration G) :
    ∀ n : ℕ, ((n : G) ∈ F.V 0)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.cast_succ]
    exact (F.V 0).add_mem (natCastMem F n) F.one_mem

private def intCastMem {G : Type*} [CommRing G] (F : ZFiltration G) :
    ∀ z : ℤ, ((z : G) ∈ F.V 0)
  | Int.ofNat n => by
    rw [Int.ofNat_eq_natCast, Int.cast_natCast]
    exact natCastMem F n
  | Int.negSucc n => by
    rw [Int.cast_negSucc]
    exact (F.V 0).neg_mem (natCastMem F (n + 1))

private def powMem {G : Type*} [CommRing G] (F : ZFiltration G) {i : ℤ}
    (x : F.V i) : ∀ n : ℕ, x.1 ^ n ∈ F.V (n • i)
  | 0 => by
    simpa using F.one_mem
  | n + 1 => by
    have h : x.1 ^ (n + 1) = x.1 ^ n * x.1 := pow_succ x.1 n
    have hm : x.1 ^ n * x.1 ∈ F.V (n • i + i) := F.mul_mem (powMem F x n) x.2
    have heq : n • i + i = (n + 1) • i := (succ_nsmul i n).symm
    rw [h]
    exact heq ▸ hm

private def grPow {G : Type*} [CommRing G] (F : ZFiltration G) (n : ℕ) {i : ℤ} :
    GrPiece F i → GrPiece F (n • i) :=
  fun q => Quotient.liftOn' q (fun x : F.V i =>
    (QuotientAddGroup.mk ⟨x.1 ^ n, powMem F x n⟩ : GrPiece F (n • i))) (by
    intro x y hxy
    change (QuotientAddGroup.mk ⟨x.1 ^ n, _⟩ : GrPiece F (n • i)) =
      QuotientAddGroup.mk ⟨y.1 ^ n, _⟩
    have hdiff : x.1 - y.1 ∈ F.V (i + 1) := by
      have h : -x + y ∈ (F.V (i + 1)).addSubgroupOf (F.V i) :=
        QuotientAddGroup.leftRel_apply.mp hxy
      change -x.1 + y.1 ∈ F.V (i + 1) at h
      simpa [sub_eq_add_neg, add_comm] using (F.V (i + 1)).neg_mem h
    rw [QuotientAddGroup.eq_iff_sub_mem]
    change x.1 ^ n - y.1 ^ n ∈ F.V (n • i + 1)
    induction n with
    | zero =>
      simp only [pow_zero, sub_self]
      exact (F.V _).zero_mem
    | succ k ih =>
      have hdecomp : x.1 ^ (k + 1) - y.1 ^ (k + 1) =
          (x.1 - y.1) * x.1 ^ k + y.1 * (x.1 ^ k - y.1 ^ k) := by ring
      rw [hdecomp]
      have h1 : (x.1 - y.1) * x.1 ^ k ∈ F.V (i + 1 + k • i) :=
        F.mul_mem hdiff (powMem F x k)
      have h2 : y.1 * (x.1 ^ k - y.1 ^ k) ∈ F.V (i + (k • i + 1)) :=
        F.mul_mem y.2 ih
      have hle1 : (k + 1) • i + 1 ≤ i + 1 + k • i := by
        rw [succ_nsmul]; omega
      have hle2 : (k + 1) • i + 1 ≤ i + (k • i + 1) := by
        rw [succ_nsmul]; omega
      exact (F.V _).add_mem (F.antitone hle1 h1) (F.antitone hle2 h2))

private def sigmaMkEq {G : Type*} [CommRing G] (F : ZFiltration G) {i j : ℤ}
    (hij : i = j) (x : F.V i) (y : F.V j) (hxy : x.1 = y.1) :
    (GradedMonoid.mk i (QuotientAddGroup.mk x : GrPiece F i) : GradedMonoid (GrPiece F)) =
      GradedMonoid.mk j (QuotientAddGroup.mk y : GrPiece F j) := by
  subst hij
  rw [Subtype.ext hxy]

instance instGOne {G : Type*} [CommRing G] (F : ZFiltration G) :
    GradedMonoid.GOne (GrPiece F) where
  one := QuotientAddGroup.mk ⟨1, F.one_mem⟩

instance instGMul {G : Type*} [CommRing G] (F : ZFiltration G) :
    GradedMonoid.GMul (GrPiece F) where
  mul {i j} x y := grMul F i j x y

instance instGCommRing {G : Type*} [CommRing G] (F : ZFiltration G) :
    DirectSum.GCommRing (GrPiece F) where
  one := GradedMonoid.GOne.one
  mul {i j} x y := grMul F i j x y
  one_mul := by
    rintro ⟨i, x⟩
    induction x using QuotientAddGroup.induction_on with
    | H x => exact sigmaMkEq F (zero_add i) _ x (one_mul x.1)
  mul_one := by
    rintro ⟨i, x⟩
    induction x using QuotientAddGroup.induction_on with
    | H x => exact sigmaMkEq F (add_zero i) _ x (mul_one x.1)
  mul_assoc := by
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      induction y using QuotientAddGroup.induction_on with
      | H y =>
        induction z using QuotientAddGroup.induction_on with
        | H z => exact sigmaMkEq F (add_assoc i j k) _ _ (mul_assoc x.1 y.1 z.1)
  mul_comm := by
    rintro ⟨i, x⟩ ⟨j, y⟩
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      induction y using QuotientAddGroup.induction_on with
      | H y => exact sigmaMkEq F (add_comm i j) _ _ (mul_comm x.1 y.1)
  gnpow n {i} x := grPow F n x
  gnpow_zero' := by
    rintro ⟨i, x⟩
    induction x using QuotientAddGroup.induction_on with
    | H x => exact sigmaMkEq F (zero_nsmul i) _ ⟨1, F.one_mem⟩ (pow_zero x.1)
  gnpow_succ' n := by
    rintro ⟨i, x⟩
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      exact sigmaMkEq F (succ_nsmul i n) _ _ (pow_succ x.1 n)
  mul_zero {i j} x := (grMul F i j x).map_zero
  zero_mul {i j} y := by
    change grMul F i j 0 y = 0
    rw [(grMul F i j).map_zero]
    rfl
  mul_add {i j} x y z := (grMul F i j x).map_add y z
  add_mul {i j} x y z := by
    change grMul F i j (x + y) z = grMul F i j x z + grMul F i j y z
    rw [(grMul F i j).map_add]
    rfl
  natCast n := (QuotientAddGroup.mk ⟨(n : G), natCastMem F n⟩ : GrPiece F 0)
  natCast_zero := by
    change (QuotientAddGroup.mk ⟨((0 : ℕ) : G), _⟩ : GrPiece F 0) = 0
    rw [QuotientAddGroup.eq_zero_iff]
    change ((0 : ℕ) : G) ∈ F.V (0 + 1)
    rw [Nat.cast_zero]
    exact (F.V (0 + 1)).zero_mem
  natCast_succ n := by
    change (QuotientAddGroup.mk ⟨((n + 1 : ℕ) : G), _⟩ : GrPiece F 0) =
      (QuotientAddGroup.mk ⟨(n : G), _⟩ : GrPiece F 0) +
      (QuotientAddGroup.mk ⟨(1 : G), F.one_mem⟩ : GrPiece F 0)
    rw [← QuotientAddGroup.mk_add]
    exact congrArg QuotientAddGroup.mk (Subtype.ext (Nat.cast_succ n))
  intCast z := (QuotientAddGroup.mk ⟨(z : G), intCastMem F z⟩ : GrPiece F 0)
  intCast_ofNat n :=
    congrArg QuotientAddGroup.mk (Subtype.ext (Int.cast_natCast n))
  intCast_negSucc_ofNat n := by
    change (QuotientAddGroup.mk ⟨(Int.negSucc n : G), _⟩ : GrPiece F 0) =
      -(QuotientAddGroup.mk ⟨((n + 1 : ℕ) : G), _⟩ : GrPiece F 0)
    rw [← QuotientAddGroup.mk_neg]
    exact congrArg QuotientAddGroup.mk (Subtype.ext (Int.cast_negSucc n))

/-- The associated graded commutative ring `⊕_{d ∈ ℤ} V^d / V^{d+1}` of `F`. -/
abbrev GrRing {G : Type*} [CommRing G] (F : ZFiltration G) : Type _ :=
  DirectSum ℤ (GrPiece F)

/-- The principal symbol `σ(x) ∈ GrRing F` (and `0` for `x = 0`). -/
noncomputable def sigma {G : Type*} [CommRing G] (F : ZFiltration G) (x : G) : GrRing F :=
  @dite (GrRing F) (x ≠ 0) (Classical.propDecidable _)
    (fun hx => DirectSum.of (GrPiece F) (F.exists_ord x hx).choose
      (QuotientAddGroup.mk ⟨x, (F.exists_ord x hx).choose_spec.1⟩))
    (fun _ => 0)

/-- The ambient formal ring `ℂ⟦t, x₁, ..., xₙ⟧[T, X₁, ..., Xₙ]`, with index `0` for `t` and `T`. -/
abbrev VtildeAmbient (n : ℕ) : Type :=
  MvPolynomial (Fin (n + 1)) (MvPowerSeries (Fin (n + 1)) ℂ)

/-- The `d`-th step of the `V~`-filtration on `VtildeAmbient n`: `ord_t - ord_T ≥ d`. -/
def vtildeSubgroup (n : ℕ) (d : ℤ) : AddSubgroup (VtildeAmbient n) where
  carrier := { p | ∀ β α : Fin (n + 1) →₀ ℕ,
    MvPowerSeries.coeff α (MvPolynomial.coeff β p) ≠ 0 → (d : ℤ) ≤ (α 0 : ℤ) - (β 0 : ℤ) }
  zero_mem' := by
    intro β α h
    simp at h
  add_mem' := by
    intro p q hp hq β α h
    rw [MvPolynomial.coeff_add, map_add] at h
    by_cases h1 : MvPowerSeries.coeff α (MvPolynomial.coeff β p) ≠ 0
    · exact hp β α h1
    · push Not at h1
      rw [h1, zero_add] at h
      exact hq β α h
  neg_mem' := by
    intro p hp β α h
    rw [MvPolynomial.coeff_neg, map_neg, neg_ne_zero] at h
    exact hp β α h

/-- The restriction of a `ZFiltration` on `G` to any subring `S : Subring G`. -/
def restrictFiltration {G : Type*} [CommRing G] (F : ZFiltration G) (S : Subring G) :
    ZFiltration S where
  V d := (F.V d).comap S.subtype.toAddMonoidHom
  antitone h _ hx := F.antitone h hx
  one_mem := F.one_mem
  mul_mem hx hy := F.mul_mem hx hy
  exists_ord x hx := F.exists_ord x.1 (fun h => hx (Subtype.ext h))

/-- Main statement combining Lemma `lem:reg-seq-Groebner`, the standard representation in
Corollary `cor:Involutive_V-Filt`, the `V~`-filtration on `VtildeAmbient n` and every subring
thereof (in particular `ℂ{t, x₁, ..., xₙ}[T, X₁, ..., Xₙ]`), and a non-regular sharpness
witness. -/
theorem main :
    (∀ (G : Type) [CommRing G] (F : ZFiltration G) (fs : List G),
      RingTheory.Sequence.IsRegular (GrRing F) (fs.map (sigma F)) →
      (∀ f ∈ Ideal.ofList fs, sigma F f ∈ Ideal.ofList (fs.map (sigma F))) ∧
      Ideal.span (sigma F '' (Ideal.ofList fs : Set G)) = Ideal.ofList (fs.map (sigma F)) ∧
      (∀ f ∈ Ideal.ofList fs, ∃ gs : List G,
        gs.length = fs.length ∧
        f = (List.zipWith (· * ·) gs fs).sum ∧
        (f = 0 → ∀ i : Fin gs.length, gs[i] = 0) ∧
        (f ≠ 0 → ∀ i : Fin fs.length, ∀ h : i.1 < gs.length,
          gs[i.1]'h * fs[i] ∈ F.V (ord F f)))) ∧
    (∀ (n : ℕ), ∃ (Fn : ZFiltration (VtildeAmbient n)),
      (∀ d : ℤ, Fn.V d = vtildeSubgroup n d) ∧
      (∀ (S : Subring (VtildeAmbient n)) (fs : List S),
        RingTheory.Sequence.IsRegular (GrRing (restrictFiltration Fn S))
          (fs.map (sigma (restrictFiltration Fn S))) →
        Ideal.span (sigma (restrictFiltration Fn S) '' (Ideal.ofList fs : Set S)) =
          Ideal.ofList (fs.map (sigma (restrictFiltration Fn S))))) ∧
    (∃ (F1 : ZFiltration (VtildeAmbient 1)),
      (∀ d : ℤ, F1.V d = vtildeSubgroup 1 d) ∧
      let t : VtildeAmbient 1 := MvPolynomial.C (MvPowerSeries.X (0 : Fin 2))
      let x : VtildeAmbient 1 := MvPolynomial.C (MvPowerSeries.X (1 : Fin 2))
      t ∈ Ideal.ofList [x + t, x] ∧
      sigma F1 t ∉ Ideal.ofList ([x + t, x].map (sigma F1))) := by
  sorry

end OMA.S_arxiv_1912_09786
