import OMAStatements.S_mo_402961

/-! Definitions for the more general helper theorems. They are not used in the statement. -/

namespace OMA.S_mo_402961
open Polynomial unitInterval

/-! ### The special case where the constant coefficient `a_1` varies

These definitions are used by the helper theorems only. `given_of_hyp` below compares them with the
general ones of the statement. -/

/-- The coordinate line through `b` on which only the constant coefficient `a_1` varies. -/
def line {n : ℕ} [NeZero n] (b : Fin n → ℂ) (c : ℂ) : Fin n → ℂ := Function.update b 0 c

/-- The punctures `A` of that line. -/
def Punct {n : ℕ} [NeZero n] (b : Fin n → ℂ) : Set ℂ := {c | line b c ∈ Disc n}

/-- The inclusion of the punctured line `ℂ ∖ A` into `ℂ^n ∖ Δ`. -/
def incl {n : ℕ} [NeZero n] (b : Fin n → ℂ) : C({c : ℂ // c ∉ Punct b}, Compl n) where
  toFun c := ⟨line b c.1, c.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.update 0 continuous_subtype_val

/-- The point of the segment from `c₀` to `p` at distance `ρ` from `p`. -/
noncomputable def foot (c₀ p : ℂ) (ρ : ℝ) : ℂ := p + ρ * ((c₀ - p) / ‖c₀ - p‖)

/-- The straight segment from `x` to `y`. -/
noncomputable def seg (x y : ℂ) : Path x y where
  toFun t := x + ((t : ℝ) : ℂ) * (y - x)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The standard loop around `p` based at `c₀`: go straight towards `p` up to distance `ρ`, turn
once counterclockwise around `p`, and come back along the same segment. -/
noncomputable def lasso (c₀ p : ℂ) (ρ : ℝ) : Path c₀ c₀ :=
  ((seg c₀ (foot c₀ p ρ)).trans (circ p (foot c₀ p ρ))).trans (seg c₀ (foot c₀ p ρ)).symm

/-- The line through `b` is a real line with `n` punctures through the real-rooted polynomial with
roots `r_0 < r_1 < ... < r_n`. -/
def RealLine {n : ℕ} [NeZero n] (b : Fin n → ℂ) (r : Fin (n + 1) → ℝ) : Prop :=
  StrictMono r ∧ f b = ∏ j, (X - C (r j : ℂ)) ∧ (Punct b).ncard = n

/-- The homomorphism `π₁(ℂ ∖ A) → π₁(ℂ^n ∖ Δ) → B(n+1)` of the question: the inclusion of the line
followed by the root map `R`. Here `x` is the base point and `w` lists the roots there. -/
noncomputable def toBraid {n : ℕ} [NeZero n] (R : C(Compl n, UConf (n + 1))) (b : Fin n → ℂ)
    (x : {c : ℂ // c ∉ Punct b}) (w : Conf (n + 1)) (hw : R (incl b x) = ⟦w⟧) :
    FundamentalGroup {c : ℂ // c ∉ Punct b} x →* FundamentalGroup (UConf (n + 1)) ⟦w⟧ :=
  (FundamentalGroup.mapOfEq R hw).comp (FundamentalGroup.map (incl b) x)

/-- A special case of `Given`: `a_1` varies and the roots at the base point are numbered by increasing
real part, so that no base change is needed. There are `n`
punctures `p_1, ..., p_n`; `γ_k` is a loop once around `p_k`; the `γ_k` generate `π₁(ℂ ∖ A)`; the
inclusion induces a surjection `π₁(ℂ ∖ A) → π₁(ℂ^n ∖ Δ)`; the roots `w_1, ..., w_{n+1}` at the base
point are numbered by increasing real part; `t_k` is the `k`-th standard generator of `B(n+1)`, the
half twist of `w_k` and `w_{k+1}`, and the `t_k` generate `B(n+1)`. -/
structure Hyp {n : ℕ} [NeZero n] (b : Fin n → ℂ) (x : {c : ℂ // c ∉ Punct b}) (w : Conf (n + 1))
    (p : Fin n → ℂ) (γ : Fin n → Path x x) (t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧) : Prop where
  card : (Punct b).ncard = n
  inj : Function.Injective p
  range : Set.range p = Punct b
  around : ∀ k, OnceAround (p k) (γ k)
  gen : Subgroup.closure (Set.range fun k => FundamentalGroup.fromPath ⟦γ k⟧) = ⊤
  surj : Function.Surjective (FundamentalGroup.map (incl b) x)
  roots : StrictMono fun j => (w.1 j).re
  artin : ∀ k, ∀ s : I, ∃ h, t k s = ⟦⟨halfTwist w.1 k s, h⟩⟧
  gen_t : Subgroup.closure (Set.range fun k => FundamentalGroup.fromPath ⟦t k⟧) = ⊤

/-- **(E)** for one index: the loop `γ` is mapped to the class of `t` in `B(n+1)`. -/
def MapsTo {n : ℕ} [NeZero n] (R : C(Compl n, UConf (n + 1))) {b : Fin n → ℂ}
    {x : {c : ℂ // c ∉ Punct b}} {w : Conf (n + 1)} (hw : R (incl b x) = ⟦w⟧) (γ : Path x x)
    (t : Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧) : Prop :=
  toBraid R b x w hw (FundamentalGroup.fromPath ⟦γ⟧) = FundamentalGroup.fromPath ⟦t⟧

/-- **(X)** for one loop: following the roots of `f_a` continuously along `γ`, starting from the
numbering `w`, exchanges the `i`-th and the `j`-th root and returns all others to their places. -/
def Exchanges {n : ℕ} [NeZero n] (R : C(Compl n, UConf (n + 1))) {b : Fin n → ℂ}
    {x : {c : ℂ // c ∉ Punct b}} (w : Conf (n + 1)) (γ : Path x x) (i j : Fin (n + 1)) : Prop :=
  ∃ z : C(I, Conf (n + 1)), z 0 = w ∧ (∀ s, R (incl b (γ s)) = ⟦z s⟧) ∧
    (z 1).1 = w.1 ∘ Equiv.swap i j

/-- The answer on the line through `b`. The punctures can be numbered `p_1, ..., p_n` so that for each
base point `c₀` in the upper half plane near `b_0` and all small radii, with one list `w` of the roots
and one list `t` of the standard generators:
* the straight loops `γ_k` around `p_k` satisfy all hypotheses, `γ_k` is mapped to `t_k`, and `γ_k`
  exchanges the roots `k` and `k+1`, for every `k`;
* for every renumbering `g` of the punctures together with their loops all hypotheses still hold, but
  both claims fail at every index `k` moved by `g`;
* with the numbering `p` unchanged, conjugating the whole system by one suitable loop `δ` preserves all
  hypotheses, but the loop around the first puncture now exchanges the first and the third root, and
  both claims fail for it. -/
def LineAnswer {n : ℕ} [NeZero n] (hn : 3 < n) (R : C(Compl n, UConf (n + 1))) (b : Fin n → ℂ) :
    Prop :=
  ∃ p : Fin n → ℂ, (∀ k, (p k).im = 0) ∧ (∀ k, p k ≠ b 0) ∧
    ∀ c₀ : ℂ, 0 < c₀.im → (∀ k, ‖c₀ - b 0‖ < ‖p k - b 0‖) →
      ∃ (hc : c₀ ∉ Punct b) (w : Conf (n + 1)) (hw : R (incl b ⟨c₀, hc⟩) = ⟦w⟧),
        ∃ ε > 0, ∀ ρ : Fin n → ℝ, (∀ k, 0 < ρ k ∧ ρ k < ε) →
          ∃ (γ : Fin n → Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ Punct b}) ⟨c₀, hc⟩)
            (t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧),
            (∀ k s, (γ k s : ℂ) = lasso c₀ (p k) (ρ k) s) ∧
            (Hyp b ⟨c₀, hc⟩ w p γ t ∧
              ∀ k, MapsTo R hw (γ k) (t k) ∧ Exchanges R w (γ k) k.castSucc k.succ) ∧
            (∀ g : Equiv.Perm (Fin n), Hyp b ⟨c₀, hc⟩ w (p ∘ g) (γ ∘ g) t ∧
              ∀ k, g k ≠ k →
                ¬ MapsTo R hw (γ (g k)) (t k) ∧ ¬ Exchanges R w (γ (g k)) k.castSucc k.succ) ∧
            ∃ δ : Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ Punct b}) ⟨c₀, hc⟩,
              Hyp b ⟨c₀, hc⟩ w p (fun k => (δ.trans (γ k)).trans δ.symm) t ∧
              Exchanges R w ((δ.trans (γ ⟨0, by omega⟩)).trans δ.symm) ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
              ¬ MapsTo R hw ((δ.trans (γ ⟨0, by omega⟩)).trans δ.symm) (t ⟨0, by omega⟩) ∧
              ¬ Exchanges R w ((δ.trans (γ ⟨0, by omega⟩)).trans δ.symm)
                ⟨0, by omega⟩ ⟨1, by omega⟩

/-! ### Centred configurations and translations -/

/-- The translate `z + v` of an ordered configuration. -/
def shift {m : ℕ} (v : ℂ) (z : Conf m) : Conf m :=
  ⟨fun j => z.1 j + v, fun _ _ h => z.2 (add_right_cancel h)⟩

/-- The translate `q + v` of an unordered configuration. -/
def translate {m : ℕ} (v : ℂ) : UConf m → UConf m :=
  Quotient.map (shift v) (by rintro z z' ⟨g, h⟩; exact ⟨g, by funext j; simp [shift, h]⟩)

/-- The sum of the points of an unordered configuration. -/
def rootSum {m : ℕ} : UConf m → ℂ :=
  Quotient.lift (fun z : Conf m => ∑ j, z.1 j)
    (by rintro z z' ⟨g, h⟩; simp only [h]; exact (Equiv.sum_comp g _).symm)

/-- Centred unordered configurations: the points have sum `0`. -/
abbrev CUConf (m : ℕ) := {q : UConf m // rootSum q = 0}

/-! ### Arbitrary complex lines -/

/-- The complex line `c ↦ b + c v` in the space of coefficients. -/
def aline {n : ℕ} (b v : Fin n → ℂ) (c : ℂ) : Fin n → ℂ := fun i => b i + c * v i

/-- The punctures of that line. -/
def APunct {n : ℕ} (b v : Fin n → ℂ) : Set ℂ := {c | aline b v c ∈ Disc n}

/-- The inclusion of the punctured line into `ℂ^n ∖ Δ`. -/
def aincl {n : ℕ} (b v : Fin n → ℂ) : C({c : ℂ // c ∉ APunct b v}, Compl n) where
  toFun c := ⟨aline b v c.1, c.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold aline; fun_prop

/-- `p` is a simple puncture of the line `b + c v`: the polynomial at `p` has one double root
`ζ i = ζ j` and no other coincidence of roots, and `∑ v_l ξ^(l-1) ≠ 0` at the double root `ξ`, that
is, the line crosses `Δ` transversally there. -/
def SimplePunct {n : ℕ} (b v : Fin n → ℂ) (p : ℂ) : Prop :=
  ∃ (ζ : Fin (n + 1) → ℂ) (i j : Fin (n + 1)), i ≠ j ∧ ζ i = ζ j ∧
    f (aline b v p) = ∏ l, (X - C (ζ l)) ∧
    (∀ l l', ζ l = ζ l' → l = l' ∨ (l = i ∧ l' = j) ∨ (l = j ∧ l' = i)) ∧
    ∑ l : Fin n, v l * ζ i ^ (l : ℕ) ≠ 0

/-- The round positive half twist of the points `i` and `j` of `w`: they turn counterclockwise by a
half turn around their midpoint, all other points stay fixed. -/
noncomputable def roundTwist {m : ℕ} (w : Fin m → ℂ) (i j : Fin m) (t : ℝ) : Fin m → ℂ := fun l =>
  let e := Complex.exp (Real.pi * t * Complex.I) * ((w j - w i) / 2)
  if l = i then (w i + w j) / 2 - e else if l = j then (w i + w j) / 2 + e else w l

/-! ### The claims about the root map `R` -/

/-- **A.** `R` is a homeomorphism onto the *centred* unordered configurations, an arbitrary unordered
configuration is a centred one and a translation, and `R` is bijective on fundamental groups. -/
def HomeoClaim {n : ℕ} (R : C(Compl n, UConf (n + 1))) : Prop :=
  (∃ Φ : Compl n ≃ₜ CUConf (n + 1), ∀ a, (Φ a : UConf (n + 1)) = R a) ∧
  (∃ T : ℂ × CUConf (n + 1) ≃ₜ UConf (n + 1), ∀ v q, T (v, q) = translate v q.1) ∧
  ∀ a, Function.Bijective (FundamentalGroup.map R a)

/-- **B.** For every complex line, every simple puncture `p`, every small circle around `p`, every path
`δ` from any base point `c₀` to the circle, and every numbering `w` of the roots at `c₀`: the circle
is mapped to the round half twist of two roots `i ≠ j` (numbered by following them along `δ`), and
following the roots along `δ · circle · δ⁻¹` exchanges `i` and `j` and returns all others. -/
def LineClaim {n : ℕ} (R : C(Compl n, UConf (n + 1))) : Prop :=
  ∀ (b v : Fin n → ℂ) (p : ℂ), SimplePunct b v p → ∃ ε > 0, ∀ q : ℂ, 0 < ‖q - p‖ → ‖q - p‖ < ε →
    ∃ (hq : q ∉ APunct b v) (κ : Path (⟨q, hq⟩ : {c : ℂ // c ∉ APunct b v}) ⟨q, hq⟩),
      (∀ t, (κ t : ℂ) = circ p q t) ∧
      ∀ (c₀ : {c : ℂ // c ∉ APunct b v}) (δ : Path c₀ ⟨q, hq⟩) (w : Conf (n + 1)),
        R (aincl b v c₀) = ⟦w⟧ →
        ∃ (i j : Fin (n + 1)) (z : C(I, Conf (n + 1))) (hz : R (aincl b v ⟨q, hq⟩) = ⟦z 1⟧)
          (τ : Path (⟦z 1⟧ : UConf (n + 1)) ⟦z 1⟧),
          i ≠ j ∧ z 0 = w ∧ (∀ t, R (aincl b v (δ t)) = ⟦z t⟧) ∧
          (∀ l, l ≠ i → l ≠ j →
            ‖(z 1).1 i - (z 1).1 j‖ < ‖(z 1).1 l - ((z 1).1 i + (z 1).1 j) / 2‖) ∧
          (∀ t : I, ∃ h, τ t = ⟦⟨roundTwist (z 1).1 i j t, h⟩⟧) ∧
          FundamentalGroup.mapOfEq R hz
              (FundamentalGroup.map (aincl b v) ⟨q, hq⟩ (FundamentalGroup.fromPath ⟦κ⟧)) =
            FundamentalGroup.fromPath ⟦τ⟧ ∧
          ∃ z' : C(I, Conf (n + 1)), z' 0 = w ∧
            (∀ t, R (aincl b v (((δ.trans κ).trans δ.symm) t)) = ⟦z' t⟧) ∧
            (z' 1).1 = w.1 ∘ Equiv.swap i j

/-- **B'.** The line of the question: if only the constant coefficient varies and there are exactly `n`
punctures, then all of them are simple, so `LineClaim` applies to each. -/
def ConstantLineClaim (n : ℕ) [NeZero n] : Prop :=
  ∀ b : Fin n → ℂ,
    (∀ c, line b c = aline (Function.update b 0 0) (Pi.single 0 1) c) ∧
    ((Punct b).ncard = n → ∀ p ∈ Punct b, SimplePunct (Function.update b 0 0) (Pi.single 0 1) p)

/-- **C.** Real lines with `n` punctures exist, and for each of them the punctures can be numbered
`p_1, ..., p_n` so that, for each base point `c₀` in the upper half plane near the real-rooted member:
the standard loop `γ_k` around `p_k` is mapped by `π₁(ℂ ∖ A) → π₁(UConf (n+1)) = B(n+1)` to the
`k`-th standard generator `t_k`; the `γ_k` generate `π₁(ℂ ∖ A)`, the `t_k` generate `B(n+1)`, and the
homomorphism `π₁(ℂ ∖ A) → B(n+1)` is surjective; for the roots listed in the order `w ∘ g`, the loop
`γ_k` exchanges the entries `g⁻¹ k` and `g⁻¹ (k+1)` (so `k` and `k+1` for the increasing order
`g = 1`); and the choice of the path to `p_k` matters: any two prescribed roots are exchanged by some
loop `δ γ_k δ⁻¹` around the same puncture, and for `n ≥ 2` some such loop is not mapped to `t_k`. -/
def RealLineClaim {n : ℕ} [NeZero n] (R : C(Compl n, UConf (n + 1))) : Prop :=
  (∃ b r, RealLine (n := n) b r) ∧
  ∀ b r, RealLine (n := n) b r →
    ∃ p : Fin n → ℂ, Function.Injective p ∧ Set.range p = Punct b ∧ (∀ k, (p k).im = 0) ∧
      (∀ k, p k ≠ b 0) ∧
      ∀ c₀ : ℂ, 0 < c₀.im → (∀ k, ‖c₀ - b 0‖ < ‖p k - b 0‖) →
        ∃ (hc : c₀ ∉ Punct b) (w : Conf (n + 1)) (hw : R (incl b ⟨c₀, hc⟩) = ⟦w⟧),
          StrictMono (fun j => (w.1 j).re) ∧
          ∃ ε > 0, ∀ ρ : Fin n → ℝ, (∀ k, 0 < ρ k ∧ ρ k < ε) →
            (∀ k, ∀ c ∈ Punct b, c ≠ p k → ρ k < ‖c - p k‖) ∧
            ∃ (γ : Fin n → Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ Punct b}) ⟨c₀, hc⟩)
              (τ : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧),
              (∀ k t, (γ k t : ℂ) = lasso c₀ (p k) (ρ k) t) ∧
              (∀ k, ∀ t : I, ∃ h, τ k t = ⟦⟨halfTwist w.1 k t, h⟩⟧) ∧
              (∀ k, FundamentalGroup.mapOfEq R hw
                  (FundamentalGroup.map (incl b) ⟨c₀, hc⟩ (FundamentalGroup.fromPath ⟦γ k⟧)) =
                FundamentalGroup.fromPath ⟦τ k⟧) ∧
              Subgroup.closure (Set.range fun k => FundamentalGroup.fromPath ⟦γ k⟧) = ⊤ ∧
              Subgroup.closure (Set.range fun k => FundamentalGroup.fromPath ⟦τ k⟧) = ⊤ ∧
              Function.Surjective ((FundamentalGroup.mapOfEq R hw).comp
                (FundamentalGroup.map (incl b) ⟨c₀, hc⟩)) ∧
              (∀ k, ∀ g : Equiv.Perm (Fin (n + 1)), ∃ z : C(I, Conf (n + 1)),
                (z 0).1 = w.1 ∘ g ∧ (∀ t, R (incl b (γ k t)) = ⟦z t⟧) ∧
                (z 1).1 = (z 0).1 ∘ Equiv.swap (g.symm k.castSucc) (g.symm k.succ)) ∧
              (∀ k, ∀ i j : Fin (n + 1), i ≠ j →
                ∃ (δ : Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ Punct b}) ⟨c₀, hc⟩) (z : C(I, Conf (n + 1))),
                  z 0 = w ∧ (∀ t, R (incl b (((δ.trans (γ k)).trans δ.symm) t)) = ⟦z t⟧) ∧
                  (z 1).1 = w.1 ∘ Equiv.swap i j) ∧
              (2 ≤ n → ∀ k, ∃ δ : Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ Punct b}) ⟨c₀, hc⟩,
                FundamentalGroup.mapOfEq R hw (FundamentalGroup.map (incl b) ⟨c₀, hc⟩
                  (FundamentalGroup.fromPath ⟦(δ.trans (γ k)).trans δ.symm⟧)) ≠
                FundamentalGroup.fromPath ⟦τ k⟧)

/-- The coefficients of `x^(n+1) - x`. -/
def starPt (n : ℕ) : Fin n → ℂ := fun i => if (i : ℕ) = 1 then -1 else 0

/-- **D1.** The universal reading fails for straight paths. On the line `x^(n+1) - x + c`, `n ≥ 3`,
there are `n` punctures; for the straight loops from the base point `0` all `n` loops move one common
root `j₀`, so no numbering of the punctures and of the roots makes the `k`-th loop exchange the
`k`-th and `(k+1)`-st root for all `k`. -/
def StarClaim {n : ℕ} [NeZero n] (R : C(Compl n, UConf (n + 1))) : Prop :=
  3 ≤ n → (Punct (starPt n)).ncard = n ∧
    ∃ (h0 : (0 : ℂ) ∉ Punct (starPt n)), ∃ ε > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ε →
      ∃ γ : ℂ → Path (⟨0, h0⟩ : {c : ℂ // c ∉ Punct (starPt n)}) ⟨0, h0⟩,
        (∀ p ∈ Punct (starPt n), ∀ t, (γ p t : ℂ) = lasso 0 p ρ t) ∧
        (∀ w : Conf (n + 1), R (incl (starPt n) ⟨0, h0⟩) = ⟦w⟧ → ∃ j₀, ∀ p ∈ Punct (starPt n),
          ∃ (l : Fin (n + 1)) (z : C(I, Conf (n + 1))), l ≠ j₀ ∧ z 0 = w ∧
            (∀ t, R (incl (starPt n) (γ p t)) = ⟦z t⟧) ∧ (z 1).1 = w.1 ∘ Equiv.swap j₀ l) ∧
        ¬ ∃ (w : Conf (n + 1)) (P : Fin n → ℂ), (∀ k, P k ∈ Punct (starPt n)) ∧
          ∀ k : Fin n, ∃ z : C(I, Conf (n + 1)), z 0 = w ∧
            (∀ t, R (incl (starPt n) (γ (P k) t)) = ⟦z t⟧) ∧
            (z 1).1 = w.1 ∘ Equiv.swap k.castSucc k.succ

/-- **D2.** Varying another coefficient. On the line `x^(n+1) + c x + 1`, `n ≥ 2`, there are `n + 1`
punctures instead of `n`. On the line `x^(n+1) + x^2 + c x`, `n ≥ 3`, there are exactly `n` punctures,
one of them is `c = 0`, and every loop once around it, along any path, returns every root to its
place: it exchanges no roots. -/
def OtherCoefficientClaim {n : ℕ} (R : C(Compl n, UConf (n + 1))) : Prop :=
  (∀ h : 2 ≤ n,
    (APunct (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℂ))
      (Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ))).ncard = n + 1) ∧
  ∀ h : 3 ≤ n, ∀ b v : Fin n → ℂ, b = Pi.single (⟨2, by omega⟩ : Fin n) (1 : ℂ) →
    v = Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ) →
    (APunct b v).ncard = n ∧ (0 : ℂ) ∈ APunct b v ∧
    ∃ ε > 0, ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ε →
      ∃ (hq : q ∉ APunct b v) (κ : Path (⟨q, hq⟩ : {c : ℂ // c ∉ APunct b v}) ⟨q, hq⟩),
        (∀ t, (κ t : ℂ) = circ 0 q t) ∧
        ∀ (c₀ : {c : ℂ // c ∉ APunct b v}) (δ : Path c₀ ⟨q, hq⟩) (w : Conf (n + 1)),
          R (aincl b v c₀) = ⟦w⟧ → ∃ z : C(I, Conf (n + 1)), z 0 = w ∧
            (∀ t, R (aincl b v (((δ.trans κ).trans δ.symm) t)) = ⟦z t⟧) ∧ z 1 = w

end OMA.S_mo_402961

open OMA.S_mo_402961

namespace OMA.Aux
open Polynomial unitInterval Topology

noncomputable def P {m : ℕ} (z : Fin m → ℂ) : ℂ[X] := ∏ j, (X - C (z j))

lemma P_comp {m : ℕ} (z : Fin m → ℂ) (g : Equiv.Perm (Fin m)) : P (z ∘ g) = P z :=
  Equiv.prod_comp g (fun j => X - C (z j))

lemma P_roots {m : ℕ} (z : Fin m → ℂ) : (P z).roots = Finset.univ.val.map z := by
  have := roots_multiset_prod_X_sub_C (Finset.univ.val.map z)
  rw [Multiset.map_map] at this
  exact this

lemma P_eq_iff {m : ℕ} (z z' : Fin m → ℂ) :
    P z = P z' ↔ ∃ g : Equiv.Perm (Fin m), z' = z ∘ g := by
  constructor
  · intro h
    have h1 : Finset.univ.val.map z = Finset.univ.val.map z' := by
      rw [← P_roots, ← P_roots, h]
    have h2 : ∀ v : ℂ, Nonempty ({a // z' a = v} ≃ {b // z b = v}) := by
      intro v
      have := congrArg (Multiset.count v) h1
      rw [Multiset.count_map, Multiset.count_map] at this
      refine ⟨Fintype.equivOfCardEq ?_⟩
      rw [Fintype.card_subtype, Fintype.card_subtype]
      simp only [eq_comm (a := v)] at this
      exact this.symm
    refine ⟨Equiv.ofFiberEquiv (fun v => (h2 v).some), ?_⟩
    funext j
    exact (Equiv.ofFiberEquiv_map (fun v => (h2 v).some) j).symm
  · rintro ⟨g, rfl⟩
    exact (P_comp z g).symm

lemma P_monic {m : ℕ} (z : Fin m → ℂ) : (P z).Monic := monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _

lemma P_eval {m : ℕ} (z : Fin m → ℂ) (x : ℂ) : (P z).eval x = ∏ j, (x - z j) := by
  simp [P, eval_prod]

lemma P_eval_eq_zero {m : ℕ} (z : Fin m → ℂ) (x : ℂ) : (P z).eval x = 0 ↔ ∃ j, z j = x := by
  rw [P_eval, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

variable {n : ℕ}

lemma sum_deg_lt (a : Fin n → ℂ) :
    (∑ i : Fin n, C (a i) * X ^ (i : ℕ)).degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  refine (degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
  intro i _
  refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
  exact_mod_cast (by omega : (i : ℕ) < n + 1)

lemma f_monic (a : Fin n → ℂ) : (f a).Monic := by
  unfold f
  exact monic_X_pow_add (by simpa using sum_deg_lt a)

lemma f_natDegree (a : Fin n → ℂ) : (f a).natDegree = n + 1 := by
  apply natDegree_eq_of_degree_eq_some
  unfold f
  rw [degree_add_eq_left_of_degree_lt]
  · simp
  · rw [degree_X_pow]; exact sum_deg_lt a

lemma exists_P (a : Fin n → ℂ) : ∃ z : Fin (n + 1) → ℂ, f a = P z := by
  have hs : (f a).Splits := IsAlgClosed.splits _
  have h1 := hs.eq_prod_roots_of_monic (f_monic a)
  have h2 : (f a).roots.card = n + 1 := by rw [← hs.natDegree_eq_card_roots, f_natDegree]
  have h3 : (f a).roots.toList.length = n + 1 := by simpa using h2
  refine ⟨fun j => (f a).roots.toList.get (j.cast h3.symm), ?_⟩
  have h4 : Finset.univ.val.map (fun j : Fin (n+1) => (f a).roots.toList.get (j.cast h3.symm))
      = (f a).roots := by
    have : List.ofFn (fun j : Fin (n+1) => (f a).roots.toList.get (j.cast h3.symm))
        = (f a).roots.toList := by
      apply List.ext_get
      · simp [h2]
      · intro i h h'
        rw [List.get_eq_getElem, List.getElem_ofFn]; rfl
    conv_rhs => rw [← Multiset.coe_toList (f a).roots, ← this]
    simp [Fin.univ_val_map]
  conv_lhs => rw [h1, ← h4]
  rw [Multiset.map_map]; rfl

lemma mem_Disc_iff (a : Fin n → ℂ) (z : Fin (n + 1) → ℂ) (h : f a = P z) :
    a ∈ Disc n ↔ ¬ Function.Injective z := by
  constructor
  · rintro ⟨x, hx⟩ hz
    have hsep : (P z).Separable := separable_prod_X_sub_C_iff.2 hz
    rw [h, pow_two] at hx
    exact not_isUnit_X_sub_C x (hsep.squarefree _ hx)
  · intro hz
    simp only [Function.Injective, not_forall] at hz
    obtain ⟨i, j, hij, hne⟩ := hz
    refine ⟨z i, ?_⟩
    rw [h, P, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hne, Finset.mem_univ j⟩),
      ← mul_assoc, ← hij, ← pow_two]
    exact dvd_mul_right _ _

lemma f_eval (a : Fin n → ℂ) (x : ℂ) :
    (f a).eval x = x ^ (n + 1) + ∑ i : Fin n, a i * x ^ (i : ℕ) := by
  simp [f, eval_finset_sum]

lemma root_bound (a : Fin n → ℂ) (x : ℂ) (h : (f a).eval x = 0) :
    ‖x‖ ≤ 1 + ∑ i, ‖a i‖ := by
  by_contra hx
  push Not at hx
  have hs : 0 ≤ ∑ i, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h1 : 1 ≤ ‖x‖ := by linarith
  rw [f_eval] at h
  have h2 : ‖x‖ ^ (n + 1) ≤ (∑ i, ‖a i‖) * ‖x‖ ^ n := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_left h, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 i.2.le) (norm_nonneg _)
  rw [pow_succ, mul_comm] at h2
  have := le_of_mul_le_mul_right h2 (by positivity)
  linarith

lemma isClosed_rel : IsClosed {q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) | f q.1 = P q.2} := by
  have : {q : (Fin n → ℂ) × (Fin (n + 1) → ℂ) | f q.1 = P q.2} =
      ⋂ x : ℂ, {q | q.1 |> fun a => x ^ (n + 1) + ∑ i : Fin n, a i * x ^ (i : ℕ) =
        ∏ j, (x - q.2 j)} := by
    ext q
    simp only [Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h x; rw [← f_eval, ← P_eval, h]
    · intro h; apply Polynomial.funext; intro x; rw [f_eval, P_eval]; exact h x
  rw [this]
  refine isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)

/-- Continuity of roots. -/
lemma close_roots (a₀ : Fin n → ℂ) (V : Set (Fin (n + 1) → ℂ)) (hV : IsOpen V)
    (h : ∀ z, f a₀ = P z → z ∈ V) : ∀ᶠ a in 𝓝 a₀, ∀ z, f a = P z → z ∈ V := by
  have hb : ∀ᶠ a : Fin n → ℂ in 𝓝 a₀, ∑ i, ‖a i‖ < (∑ i, ‖a₀ i‖) + 1 := by
    have : Continuous fun a : Fin n → ℂ => ∑ i, ‖a i‖ := by fun_prop
    exact this.continuousAt.eventually_lt continuousAt_const (by simp)
  set K : Set (Fin (n + 1) → ℂ) := Metric.closedBall 0 (∑ i, ‖a₀ i‖ + 2) ∩ Vᶜ
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right hV.isClosed_compl
  have h1 := hK.eventually_forall_of_forall_eventually (x₀ := a₀)
    (P := fun a z => ¬ f a = P z) (by
      intro z hz
      exact isClosed_rel.isOpen_compl.mem_nhds (fun hh => hz.2 (h z hh)))
  filter_upwards [hb, h1] with a ha1 ha2 z hz
  by_contra hzV
  refine ha2 z ⟨?_, hzV⟩ hz
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have := root_bound a (z j) (by rw [hz, P_eval_eq_zero]; exact ⟨j, rfl⟩)
  linarith

lemma isOpen_inj (m : ℕ) : IsOpen {z : Fin m → ℂ | Function.Injective z} := by
  have : {z : Fin m → ℂ | Function.Injective z} =
      ⋂ i : Fin m, ⋂ j : Fin m, {z | i = j ∨ z i ≠ z j} := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Function.Injective]
    exact forall₂_congr fun i j => by tauto
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases h : i = j
  · simp [h]
  · simp only [h, false_or]
    exact isOpen_ne_fun (by fun_prop) (by fun_prop)

lemma mk_eq_iff {m : ℕ} (z z' : Conf m) : (⟦z⟧ : UConf m) = ⟦z'⟧ ↔ P z.1 = P z'.1 := by
  rw [Quotient.eq, P_eq_iff]; rfl

lemma exists_conf (a : Compl n) : ∃ z : Conf (n + 1), f a.1 = P z.1 := by
  obtain ⟨z, hz⟩ := exists_P a.1
  refine ⟨⟨z, ?_⟩, hz⟩
  by_contra h
  exact a.2 ((mem_Disc_iff _ _ hz).2 h)

lemma exists_R : ∃ R : C(Compl n, UConf (n + 1)),
    ∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1 := by
  choose s hs using exists_conf (n := n)
  have spec : ∀ (a : Compl n) (z : Conf (n + 1)),
      (⟦s a⟧ : UConf (n + 1)) = ⟦z⟧ ↔ f a.1 = P z.1 := by
    intro a z; rw [mk_eq_iff, hs a]
  refine ⟨⟨fun a => ⟦s a⟧, ?_⟩, spec⟩
  rw [continuous_iff_continuousAt]
  intro a U hU
  obtain ⟨U', hU', hUo, haU⟩ := mem_nhds_iff.1 hU
  set W : Set (Conf (n + 1)) := (fun z => (⟦z⟧ : UConf (n + 1))) ⁻¹' U'
  have hW : IsOpen W := hUo.preimage continuous_quotient_mk'
  have hV : IsOpen (Subtype.val '' W) := (isOpen_inj (n + 1)).isOpenMap_subtype_val _ hW
  have := close_roots a.1 _ hV (by
    intro z hz
    have hinj : Function.Injective z := by
      by_contra h
      exact a.2 ((mem_Disc_iff _ _ hz).2 h)
    refine ⟨⟨z, hinj⟩, ?_, rfl⟩
    show (⟦⟨z, hinj⟩⟧ : UConf (n + 1)) ∈ U'
    rw [← (spec a ⟨z, hinj⟩).2 hz]
    exact haU)
  have h2 := (continuous_subtype_val.tendsto a).eventually this
  rw [Filter.mem_map]
  filter_upwards [h2] with a' ha'
  obtain ⟨z, hz, hz'⟩ := ha' (s a').1 (hs a')
  have : z = s a' := Subtype.ext hz'
  rw [this] at hz
  exact hU' hz

/-! ### the covering -/

lemma covering (m : ℕ) : IsCoveringMap (fun z : Conf m => (⟦z⟧ : UConf m)) := by
  letI : MulAction (Equiv.Perm (Fin m)) (Conf m) :=
    { smul := fun g z => ⟨z.1 ∘ ⇑g⁻¹, z.2.comp g⁻¹.injective⟩
      one_smul := fun z => rfl
      mul_smul := fun g h z => by
        apply Subtype.ext
        show z.1 ∘ ⇑(g * h)⁻¹ = (z.1 ∘ ⇑h⁻¹) ∘ ⇑g⁻¹
        rw [mul_inv_rev]; rfl }
  haveI : ContinuousConstSMul (Equiv.Perm (Fin m)) (Conf m) :=
    ⟨fun g => by
      refine Continuous.subtype_mk ?_ _
      exact continuous_pi fun j => (continuous_apply (g⁻¹ j)).comp continuous_subtype_val⟩
  haveI : LocallyCompactSpace (Conf m) := (isOpen_inj m).locallyCompactSpace
  haveI : IsCancelSMul (Equiv.Perm (Fin m)) (Conf m) := by
    rw [isCancelSMul_iff_eq_one_of_smul_eq]
    intro g z h
    have h' : z.1 ∘ ⇑g⁻¹ = z.1 := congrArg Subtype.val h
    have : g⁻¹ = 1 := by
      ext j
      have := z.2 (congrFun h' j)
      simpa using congrArg Fin.val this
    simpa using this
  have hq : IsQuotientMap (fun z : Conf m => (⟦z⟧ : UConf m)) := isQuotientMap_quotient_mk'
  refine (hq.isQuotientCoveringMap_of_properlyDiscontinuousSMul
    (G := Equiv.Perm (Fin m)) ?_).isCoveringMap
  intro z z'
  rw [Quotient.eq]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, Subtype.ext ?_⟩
    show z'.1 ∘ ⇑g⁻¹ = z.1
    rw [hg]; funext j; simp
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_⟩
    rw [← hg]
    show z'.1 = (z'.1 ∘ ⇑g⁻¹) ∘ g
    funext j; simp

/-! ### real-rooted polynomials -/

noncomputable def g (r : Fin (n + 1) → ℝ) : ℂ[X] := P (fun j => (r j : ℂ))

lemma g_mono (r : Fin (n + 1) → ℝ) (x y : ℂ) (hre : x.re = y.re) (him : x.im ^ 2 < y.im ^ 2)
    (h0 : (g r).eval x ≠ 0) : ‖(g r).eval x‖ < ‖(g r).eval y‖ := by
  rw [g, P_eval] at *
  rw [P_eval, norm_prod, norm_prod]
  refine Finset.prod_lt_prod_of_nonempty (fun j hj => ?_) (fun j _ => ?_) Finset.univ_nonempty
  · exact norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 h0 j hj)
  · apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, hre, sub_zero]
    nlinarith

lemma g_conj (r : Fin (n + 1) → ℝ) (x : ℂ) :
    (g r).eval ((starRingEnd ℂ) x) = (starRingEnd ℂ) ((g r).eval x) := by
  simp [g, P_eval, map_prod]

lemma g_same_re (r : Fin (n + 1) → ℝ) (x y : ℂ) (hne : x ≠ y) (hre : x.re = y.re)
    (h : (g r).eval x = (g r).eval y) : ((g r).eval x).im = 0 := by
  by_cases h0 : (g r).eval x = 0
  · simp [h0]
  rcases lt_trichotomy (x.im ^ 2) (y.im ^ 2) with h1 | h1 | h1
  · exact absurd (congrArg norm h) (g_mono r x y hre h1 h0).ne
  · have h2 : y = (starRingEnd ℂ) x := by
      apply Complex.ext
      · simp [hre]
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h3 | h3
        · exact absurd (Complex.ext hre h3) hne
        · simp [h3]
    rw [h2, g_conj] at h
    exact Complex.conj_eq_iff_im.1 h.symm
  · exact absurd (congrArg norm h) (g_mono r y x hre.symm h1 (h ▸ h0)).ne'

lemma line_f [NeZero n] (b : Fin n → ℂ) (c : ℂ) : f (line b c) = f b + C (c - b 0) := by
  have h : ∀ i : Fin n, C (line b c i) * X ^ (i : ℕ) =
      C (b i) * X ^ (i : ℕ) + (if i = 0 then C (c - b 0) else 0) := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp [line]
    · simp [line, hi]
  unfold f
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib]
  simp [add_assoc]

lemma f_eval_zero [NeZero n] (b : Fin n → ℂ) : (f b).eval 0 = b 0 := by
  rw [f_eval, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext (by simpa using h))
    simp [this]
  · simp

lemma g_real (r : Fin (n + 1) → ℝ) (x : ℝ) :
    (g r).eval (x : ℂ) = ((∏ j, (x - r j) : ℝ) : ℂ) := by
  rw [g, P_eval]; push_cast; rfl

lemma g_map (r : Fin (n + 1) → ℝ) :
    g r = (∏ j, (X - C (r j)) : ℝ[X]).map Complex.ofRealHom := by
  simp [g, P, Polynomial.map_prod]

lemma g_dd_real (r : Fin (n + 1) → ℝ) (x : ℝ) :
    ((derivative (derivative (g r))).eval (x : ℂ)).im = 0 := by
  rw [g_map, derivative_map, derivative_map, eval_map]
  have := eval₂_at_apply (p := derivative (derivative (∏ j, (X - C (r j)) : ℝ[X])))
    Complex.ofRealHom x
  rw [Complex.ofRealHom_eq_coe] at this
  rw [this]; simp

structure Crit (r : Fin (n + 1) → ℝ) (ξ : Fin n → ℝ) : Prop where
  left : ∀ k, r k.castSucc < ξ k
  right : ∀ k, ξ k < r k.succ
  crit : ∀ k, (derivative (g r)).eval (ξ k : ℂ) = 0

lemma crit_inj {r : Fin (n + 1) → ℝ} (hr : StrictMono r) {ξ : Fin n → ℝ} (h : Crit r ξ) :
    StrictMono ξ := by
  intro i j hij
  have : r i.succ ≤ r j.castSucc := hr.monotone (by
    rw [Fin.le_def]; simp; exact hij)
  exact (h.right i).trans_le (this.trans (h.left j).le)

lemma g_deriv {r : Fin (n + 1) → ℝ} (hr : StrictMono r) {ξ : Fin n → ℝ} (h : Crit r ξ) :
    ∃ q : ℂ, q ≠ 0 ∧ derivative (g r) = (∏ k, (X - C (ξ k : ℂ))) * C q := by
  have hinj : Function.Injective fun k => (ξ k : ℂ) :=
    Complex.ofReal_injective.comp (crit_inj hr h).injective
  have hd : (∏ k, (X - C (ξ k : ℂ))) ∣ derivative (g r) :=
    Finset.prod_dvd_of_coprime (fun i _ j _ hij => pairwise_coprime_X_sub_C hinj hij)
      fun k _ => dvd_iff_isRoot.2 (h.crit k)
  obtain ⟨Q, hQ⟩ := hd
  have hm : (∏ k, (X - C (ξ k : ℂ))).Monic := P_monic (fun k => (ξ k : ℂ))
  have hdeg : (g r).natDegree = n + 1 := by simp [g, P]
  have hdeg' : (derivative (g r)).natDegree = n := by
    rw [natDegree_derivative, hdeg]; rfl
  have hne : derivative (g r) ≠ 0 := by
    intro h0
    have := natDegree_eq_zero_of_derivative_eq_zero h0
    omega
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hne (by simpa using hQ)
  have h2 : Q.natDegree = 0 := by
    have := congrArg natDegree hQ
    rw [hdeg', hm.natDegree_mul' hQ0] at this
    simp at this
    exact this
  rw [eq_C_of_natDegree_eq_zero h2] at hQ hQ0
  exact ⟨Q.coeff 0, by simpa using hQ0, hQ⟩

lemma crit_only {r : Fin (n + 1) → ℝ} (hr : StrictMono r) {ξ : Fin n → ℝ} (h : Crit r ξ) (x : ℂ)
    (hx : (derivative (g r)).eval x = 0) : ∃ k, x = ξ k := by
  obtain ⟨q, hq, h1⟩ := g_deriv hr h
  rw [h1, eval_mul, eval_C, eval_prod, mul_eq_zero, or_iff_left hq, Finset.prod_eq_zero_iff] at hx
  obtain ⟨k, _, hk⟩ := hx
  exact ⟨k, by simpa [sub_eq_zero] using hk⟩

lemma crit_nondeg {r : Fin (n + 1) → ℝ} (hr : StrictMono r) {ξ : Fin n → ℝ} (h : Crit r ξ)
    (k : Fin n) : (derivative (derivative (g r))).eval (ξ k : ℂ) ≠ 0 := by
  obtain ⟨q, hq, h1⟩ := g_deriv hr h
  have hinj : Function.Injective fun k => (ξ k : ℂ) :=
    Complex.ofReal_injective.comp (crit_inj hr h).injective
  have hsep : (∏ k, (X - C (ξ k : ℂ))).Separable := separable_prod_X_sub_C_iff.2 hinj
  have h0 : (∏ k, (X - C (ξ k : ℂ))).eval (ξ k : ℂ) = 0 := by
    rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  have := hsep.aeval_derivative_ne_zero (x := (ξ k : ℂ))
    (by rw [coe_aeval_eq_eval]; exact h0)
  rw [h1, derivative_mul]
  simp only [derivative_C, mul_zero, add_zero, eval_mul, eval_C]
  exact mul_ne_zero (by simpa using this) hq

lemma sq_dvd_iff (q : ℂ[X]) (hq : q ≠ 0) (x : ℂ) :
    (X - C x) ^ 2 ∣ q ↔ q.eval x = 0 ∧ (derivative q).eval x = 0 := by
  rw [← le_rootMultiplicity_iff hq]
  exact one_lt_rootMultiplicity_iff_isRoot hq

lemma g_add_ne (r : Fin (n + 1) → ℝ) (c : ℂ) : g r + C c ≠ 0 := by
  intro h
  have h1 : (g r).natDegree = n + 1 := by simp [g, P]
  have h2 : g r = C (-c) := by rw [C_neg]; exact eq_neg_of_add_eq_zero_left h
  rw [h2] at h1; simp at h1

lemma punct_iff [NeZero n] {b : Fin n → ℂ} {r : Fin (n + 1) → ℝ} (hb : f b = g r) (c : ℂ) :
    c ∈ Punct b ↔ ∃ x, (g r).eval x = b 0 - c ∧ (derivative (g r)).eval x = 0 := by
  show (∃ x, (X - C x) ^ 2 ∣ f (line b c)) ↔ _
  refine exists_congr fun x => ?_
  rw [line_f, hb, sq_dvd_iff _ (g_add_ne r _)]
  simp only [eval_add, eval_C, derivative_add, derivative_C, add_zero]
  refine and_congr_left fun _ => ?_
  constructor <;> intro h <;> linear_combination h

lemma range_p [NeZero n] {b : Fin n → ℂ} {r : Fin (n + 1) → ℝ} (hr : StrictMono r)
    (hb : f b = g r) {ξ : Fin n → ℝ} (h : Crit r ξ) :
    Set.range (fun k => b 0 - (g r).eval (ξ k : ℂ)) = Punct b := by
  ext c
  rw [punct_iff hb]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨ξ k, by ring, h.crit k⟩
  · rintro ⟨x, h1, h2⟩
    obtain ⟨k, rfl⟩ := crit_only hr h x h2
    exact ⟨k, by simp [h1]⟩

lemma b_real [NeZero n] {b : Fin n → ℂ} {r : Fin (n + 1) → ℝ} (hb : f b = g r) : (b 0).im = 0 := by
  rw [← f_eval_zero b, hb, ← Complex.ofReal_zero, g_real, Complex.ofReal_im]

lemma g_crit_ne {r : Fin (n + 1) → ℝ} (hr : StrictMono r) {ξ : Fin n → ℝ} (h : Crit r ξ)
    (k : Fin n) : (g r).eval (ξ k : ℂ) ≠ 0 := by
  rw [g_real, Complex.ofReal_ne_zero, Finset.prod_ne_zero_iff]
  intro j _ h0
  have h1 := h.left k
  have h2 := h.right k
  rw [sub_eq_zero] at h0
  rw [h0] at h1 h2
  have h3 := hr.lt_iff_lt.1 h1
  have h4 := hr.lt_iff_lt.1 h2
  simp [Fin.lt_def] at h3 h4
  omega

/-- critical points maximising the modulus on each interval -/
lemma exists_crit {r : Fin (n + 1) → ℝ} (hr : StrictMono r) :
    ∃ ξ, Crit r ξ ∧ ∀ k, ∀ y ∈ Set.Icc (r k.castSucc) (r k.succ),
      ‖(g r).eval (y : ℂ)‖ ≤ ‖(g r).eval (ξ k : ℂ)‖ := by
  have key : ∀ k : Fin n, ∃ x : ℝ, r k.castSucc < x ∧ x < r k.succ ∧
      (derivative (g r)).eval (x : ℂ) = 0 ∧ ∀ y ∈ Set.Icc (r k.castSucc) (r k.succ),
      ‖(g r).eval (y : ℂ)‖ ≤ ‖(g r).eval (x : ℂ)‖ := by
    intro k
    have hlt : r k.castSucc < r k.succ := hr Fin.castSucc_lt_succ
    set G : ℝ[X] := ∏ j, (X - C (r j)) with hG
    have hGe : ∀ x : ℝ, (g r).eval (x : ℂ) = ((G.eval x : ℝ) : ℂ) := by
      intro x; rw [g_real, hG, eval_prod]; simp
    have hc : ContinuousOn (fun x => |G.eval x|) (Set.Icc (r k.castSucc) (r k.succ)) :=
      (G.continuous.abs).continuousOn
    obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hlt.le) hc
    have hzero : ∀ j, G.eval (r j) = 0 := by
      intro j; rw [hG, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    have hne : ∀ y, r k.castSucc < y → y < r k.succ → G.eval y ≠ 0 := by
      intro y h1 h2
      rw [hG, eval_prod, Finset.prod_ne_zero_iff]
      intro j _ h0
      simp [sub_eq_zero] at h0
      rw [h0] at h1 h2
      have h3 := hr.lt_iff_lt.1 h1
      have h4 := hr.lt_iff_lt.1 h2
      simp [Fin.lt_def] at h3 h4
      omega
    have hx0 : G.eval x ≠ 0 := by
      intro h0
      obtain ⟨y, hy1, hy2⟩ := exists_between hlt
      have : |G.eval y| ≤ |G.eval x| := hmax ⟨hy1.le, hy2.le⟩
      rw [h0, abs_zero] at this
      exact hne y hy1 hy2 (abs_nonpos_iff.1 this)
    have hx1 : r k.castSucc < x := lt_of_le_of_ne hx.1 (by rintro h; exact hx0 (h ▸ hzero _))
    have hx2 : x < r k.succ := lt_of_le_of_ne hx.2 (by rintro h; exact hx0 (h ▸ hzero _))
    have hloc : IsLocalMax (fun y => G.eval y ^ 2) x := by
      filter_upwards [Icc_mem_nhds hx1 hx2] with y hy
      exact sq_le_sq.2 (hmax hy)
    have hd := hloc.hasDerivAt_eq_zero ((G.hasDerivAt x).pow 2)
    have hd' : (derivative G).eval x = 0 := by
      simpa [hx0] using hd
    refine ⟨x, hx1, hx2, ?_, ?_⟩
    · rw [g_map, ← hG, derivative_map, eval_map]
      have := eval₂_at_apply (p := derivative G) Complex.ofRealHom x
      rw [Complex.ofRealHom_eq_coe] at this
      rw [this, hd']; simp
    · intro y hy
      rw [hGe, hGe, Complex.norm_real, Complex.norm_real]
      exact hmax hy
  choose ξ h1 h2 h3 h4 using key
  exact ⟨ξ, ⟨h1, h2, h3⟩, h4⟩

lemma exists_real_line [NeZero n] : ∃ b r, RealLine (n := n) b r := by
  set μ : ℝ := (∑ j : Fin (n + 1), (2 : ℝ) ^ (j : ℕ)) / (n + 1) with hμ
  set r : Fin (n + 1) → ℝ := fun j => 2 ^ (j : ℕ) - μ with hrdef
  have hr : StrictMono r := by
    intro i j hij
    have : (2 : ℝ) ^ (i : ℕ) < 2 ^ (j : ℕ) := pow_lt_pow_right₀ (by norm_num) hij
    simp only [hrdef]; linarith
  have hsum : ∑ j, r j = 0 := by
    simp only [hrdef, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hμ]; push_cast; field_simp; ring
  have hdeg : (g r).natDegree = n + 1 := by simp [g, P]
  have hmon : (g r).Monic := P_monic _
  have hb : f (fun i : Fin n => (g r).coeff i) = g r := by
    have hco : (g r).coeff n = 0 := by
      have := prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (n + 1)))
        (fun j => (r j : ℂ)) (by simp)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
      rw [g, P, this, ← Complex.ofReal_sum, hsum]; simp
    have h1 : (g r).coeff (n + 1) = 1 := by rw [← hdeg]; exact hmon
    conv_rhs => rw [(g r).as_sum_range_C_mul_X_pow, hdeg, Finset.sum_range_succ,
      Finset.sum_range_succ, hco, h1]
    rw [f, Finset.sum_range]
    simp [add_comm]
  obtain ⟨ξ, hξ, hmax⟩ := exists_crit hr
  refine ⟨_, r, hr, hb, ?_⟩
  rw [← range_p hr hb hξ]
  have hstep : ∀ k k' : Fin n, (k' : ℕ) = k + 1 →
      ‖(g r).eval (ξ k : ℂ)‖ < ‖(g r).eval (ξ k' : ℂ)‖ := by
    intro k k' hk
    set y := ξ k + μ with hy
    have hy1 : (2 : ℝ) ^ (k : ℕ) < y := by
      have := hξ.left k; simp [hrdef] at this; linarith
    have hy2 : y < (2 : ℝ) ^ ((k : ℕ) + 1) := by
      have := hξ.right k; simp [hrdef] at this; linarith
    have hin : 2 * y - μ ∈ Set.Icc (r k'.castSucc) (r k'.succ) := by
      constructor
      · simp only [hrdef, Fin.val_castSucc, hk, pow_succ]; linarith
      · simp only [hrdef, Fin.val_succ, hk]
        have : (2 : ℝ) ^ ((k : ℕ) + 1 + 1) = 2 * 2 ^ ((k : ℕ) + 1) := by ring
        linarith
    refine lt_of_lt_of_le ?_ (hmax k' _ hin)
    rw [g_real, g_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have e1 : ∏ j, (ξ k - r j) = (∏ j : Fin n, (y - 2 ^ (j : ℕ))) * (y - 2 ^ n) := by
      rw [Fin.prod_univ_castSucc]
      simp only [hrdef, hy, Fin.val_castSucc, Fin.val_last]
      congr 1
      · exact Finset.prod_congr rfl fun j _ => by ring
      · ring
    have e2 : ∏ j, (2 * y - μ - r j) = (2 * y - 1) * (2 ^ n * ∏ j : Fin n, (y - 2 ^ (j : ℕ))) := by
      rw [Fin.prod_univ_succ]
      have : (2 : ℝ) ^ n = ∏ _j : Fin n, (2 : ℝ) := by simp
      rw [this, ← Finset.prod_mul_distrib]
      simp only [hrdef, Fin.val_zero, Fin.val_succ]
      congr 1
      · ring
      · exact Finset.prod_congr rfl fun j _ => by ring
    have hne := g_crit_ne hr hξ k
    rw [g_real, Complex.ofReal_ne_zero, e1] at hne
    rw [e1, e2]
    set A := ∏ j : Fin n, (y - 2 ^ (j : ℕ)) with hA
    have hA0 : A ≠ 0 := left_ne_zero_of_mul hne
    have hApos : 0 < |A| := abs_pos.2 hA0
    have hone : (1 : ℝ) ≤ 2 ^ (k : ℕ) := one_le_pow₀ (by norm_num)
    have hyn : y < 2 ^ n := hy2.trans_le (pow_le_pow_right₀ (by norm_num) k.2)
    rw [abs_mul, abs_mul, abs_mul, abs_of_neg (by linarith : y - 2 ^ n < 0),
      abs_of_pos (by linarith : 0 < 2 * y - 1), abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    have h2n : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have : -(y - 2 ^ n) < (2 * y - 1) * 2 ^ n := by nlinarith
    nlinarith
  have hsm : StrictMono fun k : Fin n => ‖(g r).eval (ξ k : ℂ)‖ := by
    intro i j hij
    have key : ∀ d : ℕ, ∀ j : Fin n, (j : ℕ) = i + d + 1 →
        ‖(g r).eval (ξ i : ℂ)‖ < ‖(g r).eval (ξ j : ℂ)‖ := by
      intro d
      induction d with
      | zero => intro j hj; exact hstep i j hj
      | succ d ih =>
        intro j hj
        have hlt : (i : ℕ) + d + 1 < n := by have := j.2; omega
        exact (ih ⟨i + d + 1, hlt⟩ rfl).trans (hstep _ _ (by simp only; omega))
    exact key ((j : ℕ) - i - 1) j (by have : (i : ℕ) < j := hij; omega)
  have hinj : Function.Injective fun k : Fin n =>
      (fun i : Fin n => (g r).coeff i) 0 - (g r).eval (ξ k : ℂ) := by
    intro i j hij
    exact hsm.injective (congrArg norm (sub_right_injective hij))
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  simp

lemma p_inj [NeZero n] {b : Fin n → ℂ} (p : Fin n → ℂ) (hp : Set.range p = Punct b)
    (h : (Punct b).ncard = n) : Function.Injective p := by
  classical
  rw [← hp, ← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset] at h
  have := Finset.card_image_iff.1 (h.trans (by simp : n = (Finset.univ : Finset (Fin n)).card))
  intro i j hij
  exact this (by simp) (by simp) hij

/-! ### half twists -/

noncomputable def U (d : ℂ) (t : ℝ) : ℂ :=
  (Real.cos (Real.pi * t) : ℂ) * d + Complex.I * Real.sin (Real.pi * t) * (d.re : ℂ)

lemma U_zero (d : ℂ) : U d 0 = d := by simp [U]
lemma U_one (d : ℂ) : U d 1 = -d := by simp [U]

lemma U_re (d : ℂ) (t : ℝ) : (U d t).re = Real.cos (Real.pi * t) * d.re := by
  simp only [U, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma U_im (d : ℂ) (t : ℝ) :
    (U d t).im = Real.cos (Real.pi * t) * d.im + Real.sin (Real.pi * t) * d.re := by
  simp only [U, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma cs (t : ℝ) : Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

lemma U_ne (d : ℂ) (hd : 0 < d.re) (t : ℝ) : U d t ≠ 0 := by
  intro h
  have h1 := U_re d t
  have h2 := U_im d t
  rw [h] at h1 h2
  simp only [Complex.zero_re, Complex.zero_im] at h1 h2
  have hc : Real.cos (Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · linarith
  rw [hc] at h2
  have hs : Real.sin (Real.pi * t) = 0 := by
    rcases mul_eq_zero.1 (by linarith : Real.sin (Real.pi * t) * d.re = 0) with h | h
    · exact h
    · linarith
  have := cs t
  rw [hs, hc] at this
  norm_num at this

/-- The key positivity: half turns along ellipses and circles never point in opposite directions. -/
lemma U_pos (d : ℂ) (hd : 0 < d.re) (t : ℝ) :
    0 < (U d t / (Complex.exp (Real.pi * t * Complex.I) * d)).re := by
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  set c := Real.cos (Real.pi * t) with hc
  set s := Real.sin (Real.pi * t) with hs
  have hE : Complex.exp (Real.pi * t * Complex.I) = ⟨c, s⟩ := by
    rw [← Complex.ofReal_mul]
    exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
  have hcs : s ^ 2 + c ^ 2 = 1 := cs t
  have hE0 : Complex.exp (Real.pi * t * Complex.I) * d ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _) hd0
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ (Complex.normSq_pos.2 hE0)
  rw [hE, U_re, U_im, ← hc, ← hs]
  simp only [Complex.mul_re, Complex.mul_im]
  have : c * d.re * (c * d.re - s * d.im) + (c * d.im + s * d.re) * (c * d.im + s * d.re)
      = (s ^ 2 + c ^ 2) * d.re ^ 2 + (c * d.im) ^ 2 + s * d.re * (c * d.im) := by ring
  rw [this, hcs]
  have hs1 : s ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  nlinarith [sq_nonneg (s * d.re + 2 * (c * d.im)), sq_nonneg (c * d.im), mul_pos hd hd,
    mul_nonneg (sub_nonneg.2 hs1) (mul_pos hd hd).le]

lemma halfTwist_left (w : Fin (n + 1) → ℂ) (k : Fin n) (t : ℝ) :
    halfTwist w k t k.castSucc =
      (w k.castSucc + w k.succ) / 2 - U (w k.succ - w k.castSucc) t / 2 := by
  simp [halfTwist, U]

lemma halfTwist_right (w : Fin (n + 1) → ℂ) (k : Fin n) (t : ℝ) :
    halfTwist w k t k.succ =
      (w k.castSucc + w k.succ) / 2 + U (w k.succ - w k.castSucc) t / 2 := by
  have : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne'
  simp [halfTwist, U, this]

lemma halfTwist_other (w : Fin (n + 1) → ℂ) (k : Fin n) (t : ℝ) (j : Fin (n + 1))
    (h1 : j ≠ k.castSucc) (h2 : j ≠ k.succ) : halfTwist w k t j = w j := by
  simp [halfTwist, h1, h2]

lemma halfTwist_zero (w : Fin (n + 1) → ℂ) (k : Fin n) : halfTwist w k 0 = w := by
  funext j
  by_cases h1 : j = k.castSucc
  · subst h1; rw [halfTwist_left, U_zero]; ring
  by_cases h2 : j = k.succ
  · subst h2; rw [halfTwist_right, U_zero]; ring
  · rw [halfTwist_other w k 0 j h1 h2]

lemma halfTwist_one (w : Fin (n + 1) → ℂ) (k : Fin n) :
    halfTwist w k 1 = w ∘ Equiv.swap k.castSucc k.succ := by
  funext j
  by_cases h1 : j = k.castSucc
  · subst h1; rw [halfTwist_left, U_one]; simp; ring
  by_cases h2 : j = k.succ
  · subst h2; rw [halfTwist_right, U_one]; simp; ring
  · rw [halfTwist_other w k 1 j h1 h2]; simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma halfTwist_continuous (k : Fin n) :
    Continuous fun q : (Fin (n + 1) → ℂ) × ℝ => halfTwist q.1 k q.2 := by
  refine continuous_pi fun j => ?_
  unfold halfTwist
  by_cases h1 : j = k.castSucc
  · simp only [h1, if_true]; fun_prop
  by_cases h2 : j = k.succ
  · simp only [h1, h2, if_false, if_true]
    have : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne'
    simp only [this, if_false]
    fun_prop
  · simp only [h1, h2, if_false]; fun_prop

lemma halfTwist_inj (w : Fin (n + 1) → ℂ) (hw : StrictMono fun j => (w j).re) (k : Fin n) (t : ℝ) :
    Function.Injective (halfTwist w k t) := by
  have hlt : (w k.castSucc).re < (w k.succ).re := hw Fin.castSucc_lt_succ
  set d := w k.succ - w k.castSucc with hd
  have hdre : 0 < d.re := by rw [hd, Complex.sub_re]; linarith
  have hc1 := Real.cos_le_one (Real.pi * t)
  have hc2 := Real.neg_one_le_cos (Real.pi * t)
  have hstrip : ∀ j, (j = k.castSucc ∨ j = k.succ) →
      (w k.castSucc).re ≤ (halfTwist w k t j).re ∧ (halfTwist w k t j).re ≤ (w k.succ).re := by
    have h2 : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z => by simp
    have hdd : d.re = (w k.succ).re - (w k.castSucc).re := by rw [hd, Complex.sub_re]
    rintro j (rfl | rfl)
    · rw [halfTwist_left, Complex.sub_re, h2, h2, U_re, Complex.add_re, ← hd, hdd]
      constructor <;> nlinarith
    · rw [halfTwist_right, Complex.add_re, h2, h2, U_re, Complex.add_re, ← hd, hdd]
      constructor <;> nlinarith
  have hout : ∀ j, j ≠ k.castSucc → j ≠ k.succ →
      (w j).re < (w k.castSucc).re ∨ (w k.succ).re < (w j).re := by
    intro j h1 h2
    rcases lt_or_gt_of_ne h1 with h | h
    · exact Or.inl (hw h)
    · refine Or.inr (hw ?_)
      refine lt_of_le_of_ne ?_ (Ne.symm h2)
      rw [Fin.lt_def] at h; rw [Fin.le_def]
      simp at h ⊢; omega
  have hpair : halfTwist w k t k.castSucc ≠ halfTwist w k t k.succ := by
    intro h
    rw [halfTwist_left, halfTwist_right, ← hd] at h
    exact U_ne d hdre t (by linear_combination -h)
  have hmix : ∀ i j, (i = k.castSucc ∨ i = k.succ) → j ≠ k.castSucc → j ≠ k.succ →
      halfTwist w k t i ≠ halfTwist w k t j := by
    intro i j hi h1 h2 h
    have h3 := hstrip i hi
    rw [h, halfTwist_other w k t j h1 h2] at h3
    rcases hout j h1 h2 with h4 | h4 <;> linarith [h3.1, h3.2]
  intro i j hij
  by_cases hi : i = k.castSucc ∨ i = k.succ <;> by_cases hj : j = k.castSucc ∨ j = k.succ
  · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rfl
    · exact absurd hij hpair
    · exact absurd hij.symm hpair
    · rfl
  · push Not at hj; exact absurd hij (hmix i j hi hj.1 hj.2)
  · push Not at hi; exact absurd hij.symm (hmix j i hj hi.1 hi.2)
  · push Not at hi hj
    rw [halfTwist_other w k t i hi.1 hi.2, halfTwist_other w k t j hj.1 hj.2] at hij
    exact hw.injective (congrArg Complex.re hij)

/-! ### homotopies -/

/-- A free homotopy of loops gives a conjugation of based loops. -/
lemma transport {Y : Type*} [TopologicalSpace Y] {x y : Y} (H : C(I × I, Y)) (β : Path x y)
    (h0 : ∀ s, H (s, 0) = β s) (h1 : ∀ s, H (s, 1) = β s) (T₀ : Path x x) (T₁ : Path y y)
    (hT₀ : ∀ t, T₀ t = H (0, t)) (hT₁ : ∀ t, T₁ t = H (1, t)) :
    ((β.trans T₁).trans β.symm).Homotopic T₀ := by
  have hsc : SimplyConnectedSpace (I × I) := by
    have : ContractibleSpace I :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    infer_instance
  let bot : Path ((0, 0) : I × I) (1, 0) := ⟨⟨fun s => (s, 0), by fun_prop⟩, rfl, rfl⟩
  let top : Path ((0, 1) : I × I) (1, 1) := ⟨⟨fun s => (s, 1), by fun_prop⟩, rfl, rfl⟩
  let lft : Path ((0, 0) : I × I) (0, 1) := ⟨⟨fun s => (0, s), by fun_prop⟩, rfl, rfl⟩
  let rgt : Path ((1, 0) : I × I) (1, 1) := ⟨⟨fun s => (1, s), by fun_prop⟩, rfl, rfl⟩
  have hh := SimplyConnectedSpace.paths_homotopic ((bot.trans rgt).trans top.symm) lft
  have e00 : H (0, 0) = x := by rw [h0]; exact β.source
  have e01 : H (0, 1) = x := by rw [h1]; exact β.source
  have e10 : H (1, 0) = y := by rw [h0]; exact β.target
  have e11 : H (1, 1) = y := by rw [h1]; exact β.target
  have h2 := hh.map H
  have h3 : ((β.trans T₁).trans β.symm) =
      (((bot.trans rgt).trans top.symm).map H.continuous).cast e00.symm e01.symm := by
    ext t
    simp only [Path.cast_coe, Path.map_coe, Function.comp, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact (h0 _).symm
    · exact hT₁ _
    · exact (h1 _).symm
  have h4 : T₀ = (lft.map H.continuous).cast e00.symm e01.symm := by
    ext t; exact hT₀ t
  rw [h3, h4]
  exact ⟨(h2.some).pathCast e00.symm e01.symm⟩

/-- A real continuous nonvanishing function on the interval keeps its sign. -/
lemma sign_const (u : I → ℝ) (hu : Continuous u) (h : ∀ t, u t ≠ 0) (h0 : 0 < u 0) (t : I) :
    0 < u t := by
  by_contra hneg
  push Not at hneg
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hu ⟨t, hneg⟩ ⟨0, h0.le⟩
  exact h s hs

/-! ### local analysis at a puncture -/

section local_analysis
variable {m : ℕ}

def S (a b : Fin m) : Finset (Fin m) := (Finset.univ.erase a).erase b

lemma mem_S {a b j : Fin m} : j ∈ S a b ↔ j ≠ b ∧ j ≠ a := by simp [S]

noncomputable def Q (a b : Fin m) (ξ : ℂ) (y : Fin m → ℂ) : ℂ := ∏ j ∈ S a b, (ξ - y j)
noncomputable def L (a b : Fin m) (ξ : ℂ) (y : Fin m → ℂ) : ℂ := ∑ j ∈ S a b, (ξ - y j)⁻¹
noncomputable def F (a b : Fin m) (ξ : ℂ) (y : Fin m → ℂ) : ℂ :=
  ((ξ - y a) * (ξ - y b) * L a b ξ y ^ 2 - 4) / Q a b ξ y

lemma P_split (a b : Fin m) (hab : a ≠ b) (y : Fin m → ℂ) :
    P y = (X - C (y a)) * (X - C (y b)) * ∏ j ∈ S a b, (X - C (y j)) := by
  rw [P, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩), ← mul_assoc]
  rfl

lemma eval_W (a b : Fin m) (ξ : ℂ) (y : Fin m → ℂ) :
    (∏ j ∈ S a b, (X - C (y j))).eval ξ = Q a b ξ y := by
  rw [eval_prod]; simp [Q]

lemma eval_dW (a b : Fin m) (ξ : ℂ) (y : Fin m → ℂ) (h : ∀ j ∈ S a b, ξ - y j ≠ 0) :
    (derivative (∏ j ∈ S a b, (X - C (y j)))).eval ξ = Q a b ξ y * L a b ξ y := by
  rw [derivative_prod_finset, eval_finsetSum, L, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Q, ← Finset.mul_prod_erase _ _ hi, eval_mul, eval_prod]
  simp only [eval_sub, eval_X, eval_C, derivative_sub, derivative_X, derivative_C, sub_zero,
    eval_one, mul_one]
  have := h i hi
  field_simp

lemma alg (a b : Fin m) (hab : a ≠ b) (ξ : ℂ) (y : Fin m → ℂ) (h : ∀ j ∈ S a b, ξ - y j ≠ 0)
    (w : ℂ) (h0 : (P y).eval ξ = w) (h1 : (derivative (P y)).eval ξ = 0) :
    (y b - y a) ^ 2 = w * F a b ξ y ∧ y a + y b - 2 * ξ = w * (L a b ξ y / Q a b ξ y) := by
  have hQ : Q a b ξ y ≠ 0 := Finset.prod_ne_zero_iff.2 h
  rw [P_split a b hab, eval_mul, eval_W] at h0
  rw [P_split a b hab, derivative_mul, eval_add, eval_mul, eval_mul, eval_W, eval_dW a b ξ y h] at h1
  simp only [derivative_mul, eval_mul, eval_add, eval_sub, eval_X, eval_C, derivative_sub,
    derivative_X, derivative_C, sub_zero, eval_one, mul_one, one_mul] at h0 h1
  set q := Q a b ξ y
  set l := L a b ξ y with hl
  have h2 : y a + y b - 2 * ξ = (ξ - y a) * (ξ - y b) * l := by
    apply mul_right_cancel₀ hQ
    linear_combination -h1
  constructor
  · rw [F, ← hl]
    rw [mul_div_assoc', eq_div_iff hQ, ← h0]
    have : (y b - y a) ^ 2 = (y a + y b - 2 * ξ) ^ 2 - 4 * ((ξ - y a) * (ξ - y b)) := by ring
    rw [this, h2]; ring
  · rw [h2, ← h0]; field_simp

lemma Q_dd (a b : Fin m) (hab : a ≠ b) (ξ : ℂ) (ζ : Fin m → ℂ) (ha : ζ a = ξ) (hb : ζ b = ξ) :
    (derivative (derivative (P ζ))).eval ξ = 2 * Q a b ξ ζ := by
  rw [P_split a b hab, ha, hb, ← eval_W]
  simp only [derivative_mul, derivative_add, eval_mul, eval_add, eval_sub, eval_X, eval_C,
    derivative_sub, derivative_X, derivative_C, sub_zero, eval_one, mul_one, one_mul, sub_self,
    derivative_one, eval_zero]
  ring

/-- The radius of good control near the limit configuration. -/
lemma exists_eta (a b : Fin m) (ξ : ℂ) (ζ : Fin m → ℂ) (ha : ζ a = ξ) (hb : ζ b = ξ)
    (hS : ∀ j ∈ S a b, (ζ j).re ≠ ξ.re) (u : ℂ) (hu : (u * (-4 / Q a b ξ ζ)).im ≠ 0) :
    ∃ η > 0, (∀ i j, ζ i ≠ ζ j → 8 * η ≤ ‖ζ i - ζ j‖) ∧
      (∀ j ∈ S a b, 8 * η ≤ |(ζ j).re - ξ.re|) ∧
      ∀ y : Fin m → ℂ, (∀ j, ‖y j - ζ j‖ < η) →
        (∀ j ∈ S a b, ξ - y j ≠ 0) ∧ ‖F a b ξ y / (-4 / Q a b ξ ζ) - 1‖ < 1 / 3 ∧
        2 * ‖L a b ξ y / Q a b ξ y‖ * ‖y b - y a‖ < |(u * F a b ξ y).im| := by
  have hne : ∀ j ∈ S a b, ξ - ζ j ≠ 0 := by
    intro j hj h
    exact hS j hj (by rw [← sub_eq_zero.1 h])
  have hQ : Q a b ξ ζ ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  have hκ : (-4 / Q a b ξ ζ) ≠ 0 := div_ne_zero (by norm_num) hQ
  have cQ : ContinuousAt (Q a b ξ) ζ := by
    have : Continuous (Q a b ξ) := by unfold Q; fun_prop
    exact this.continuousAt
  have cL : ContinuousAt (L a b ξ) ζ := by
    unfold L
    refine tendsto_finsetSum _ fun j hj => ?_
    exact ContinuousAt.inv₀ (continuous_const.sub (continuous_apply j)).continuousAt (hne j hj)
  have cF : ContinuousAt (F a b ξ) ζ := by
    unfold F
    refine ContinuousAt.div ?_ cQ hQ
    exact (((by fun_prop : ContinuousAt (fun y : Fin m → ℂ => (ξ - y a) * (ξ - y b)) ζ).mul
      (cL.pow 2)).sub continuousAt_const)
  have F0 : F a b ξ ζ = -4 / Q a b ξ ζ := by simp [F, ha]
  have e1 : ∀ᶠ y in 𝓝 ζ, ∀ j ∈ S a b, ξ - y j ≠ 0 := by
    have := cQ.eventually_ne hQ
    filter_upwards [this] with y hy
    exact Finset.prod_ne_zero_iff.1 hy
  have e2 : ∀ᶠ y in 𝓝 ζ, ‖F a b ξ y / (-4 / Q a b ξ ζ) - 1‖ < 1 / 3 := by
    have : ContinuousAt (fun y => ‖F a b ξ y / (-4 / Q a b ξ ζ) - 1‖) ζ :=
      ((cF.div_const _).sub continuousAt_const).norm
    refine this.eventually_lt continuousAt_const ?_
    simp only [F0, div_self hκ]; norm_num
  have e3 : ∀ᶠ y in 𝓝 ζ,
      2 * ‖L a b ξ y / Q a b ξ y‖ * ‖y b - y a‖ < |(u * F a b ξ y).im| := by
    refine ContinuousAt.eventually_lt ?_ ?_ ?_
    · exact (continuousAt_const.mul (cL.div cQ hQ).norm).mul (by fun_prop)
    · exact (Complex.continuous_im.continuousAt.comp (continuousAt_const.mul cF)).abs
    · rw [F0, ha, hb, sub_self, norm_zero, mul_zero]
      exact abs_pos.2 hu
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  have t1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i j, ζ i ≠ ζ j → 8 * η ≤ ‖ζ i - ζ j‖ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases h : ζ i = ζ j
    · simp [h]
    · have h1 : (0 : ℝ) < ‖ζ i - ζ j‖ / 8 := by
        have := norm_pos_iff.2 (sub_ne_zero.2 h); positivity
      filter_upwards [Ioo_mem_nhdsGT h1] with η hη _
      linarith [hη.2]
  have t2 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ j, j ∈ S a b → 8 * η ≤ |(ζ j).re - ξ.re| := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases h : j ∈ S a b
    · have h1 : (0 : ℝ) < |(ζ j).re - ξ.re| / 8 := by
        have := abs_pos.2 (sub_ne_zero.2 (hS j h)); positivity
      filter_upwards [Ioo_mem_nhdsGT h1] with η hη _
      linarith [hη.2]
    · simp [h]
  obtain ⟨η, h1, h2, h3⟩ := (t1.and (t2.and (Ioo_mem_nhdsGT hδ))).exists
  refine ⟨η, h3.1, h1, h2, fun y hy => ?_⟩
  have hd : dist y ζ < δ := by
    refine lt_of_le_of_lt ?_ h3.2
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg h3.1.le]
    exact fun j => (hy j).le
  obtain ⟨g1, g2, g3⟩ := hball hd
  exact ⟨g1, g2, g3⟩

end local_analysis

lemma U_norm (d : ℂ) (t : ℝ) : ‖U d t‖ ≤ 2 * ‖d‖ := by
  unfold U
  have h1 : ‖(Real.cos (Real.pi * t) : ℂ) * d‖ ≤ 1 * ‖d‖ := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (norm_nonneg _)
  have h2 : ‖Complex.I * Real.sin (Real.pi * t) * (d.re : ℂ)‖ ≤ 1 * ‖d‖ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul (Real.abs_sin_le_one _) (Complex.abs_re_le_norm d) (norm_nonneg _)
      zero_le_one
  linarith [norm_add_le ((Real.cos (Real.pi * t) : ℂ) * d)
    (Complex.I * Real.sin (Real.pi * t) * (d.re : ℂ))]

lemma ratio_pos (A B : ℂ) (hA : ‖A - 1‖ < 1 / 3) (hB : ‖B - 1‖ < 1 / 3) : 0 < (A / B).re := by
  have a1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hA)
  have a2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hA)
  have b1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hB)
  have b2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hB)
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at a1 a2 b1 b2
  have hB0 : B ≠ 0 := by rintro rfl; simp at b1; linarith
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ (Complex.normSq_pos.2 hB0)
  have h1 : 4 / 9 < A.re * B.re := by nlinarith
  have h2 : -(1 / 9) < A.im * B.im := by
    have : |A.im * B.im| ≤ 1 / 3 * (1 / 3) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨a2.1.le, a2.2.le⟩) (abs_le.2 ⟨b2.1.le, b2.2.le⟩)
        (abs_nonneg _) (by norm_num)
    have := (abs_le.1 this).1
    have h3 : A.im * B.im ≠ -(1 / 9) := by
      intro h
      have h5 : |A.im| * |B.im| = 1 / 9 := by rw [← abs_mul, h]; norm_num
      have h6 : |A.im| < 1 / 3 := abs_lt.2 a2
      have h7 : |B.im| < 1 / 3 := abs_lt.2 b2
      nlinarith [abs_nonneg A.im, abs_nonneg B.im]
    refine lt_of_le_of_ne (by linarith) (Ne.symm h3)
  linarith

/-- The circle around a puncture gives the half twist, once the colliding pair is known. -/
lemma local_homotopy (k : Fin n) (z : C(I, Conf (n + 1)))
    (hmono : StrictMono fun j => ((z 0).1 j).re)
    (hP : P (z 0).1 = P (z 1).1) (w₀ κ : ℂ) (hκ : κ ≠ 0) (Φ : I → ℂ)
    (hΦ : ∀ t, ‖Φ t / κ - 1‖ < 1 / 3)
    (hD : ∀ t : I, ((z t).1 k.succ - (z t).1 k.castSucc) ^ 2 =
      w₀ * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) * Φ t)
    (ζ : Fin (n + 1) → ℂ) (hζ : ζ k.castSucc = ζ k.succ)
    (hζi : ∀ i j, ζ i = ζ j → i = j ∨ (i = k.castSucc ∧ j = k.succ) ∨ (i = k.succ ∧ j = k.castSucc))
    (η : ℝ) (hη : 0 < η) (hsep : ∀ i j, ζ i ≠ ζ j → 8 * η ≤ ‖ζ i - ζ j‖)
    (hz : ∀ t j, ‖(z t).1 j - ζ j‖ < η)
    (Cp Tp : Path (⟦z 0⟧ : UConf (n + 1)) ⟦z 0⟧) (hC : ∀ t, Cp t = ⟦z t⟧)
    (hT : ∀ t : I, ∃ h, Tp t = ⟦⟨halfTwist (z 0).1 k t, h⟩⟧) : Cp.Homotopic Tp := by
  set D : I → ℂ := fun t => (z t).1 k.succ - (z t).1 k.castSucc with hDdef
  set d := D 0 with hd
  have hkk : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  have hdre : 0 < d.re := by
    have := hmono (Fin.castSucc_lt_succ (i := k))
    simp only [hd, hDdef, Complex.sub_re]; linarith
  have hd0 : d ≠ 0 := by rintro h; rw [h] at hdre; simp at hdre
  set E : I → ℂ := fun t => Complex.exp (Real.pi * ((t : ℝ) : ℂ) * Complex.I) with hE
  have hE0 : ∀ t, E t ≠ 0 := fun t => Complex.exp_ne_zero _
  have hEsq : ∀ t : I, Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) = E t ^ 2 := by
    intro t; simp only [hE]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hcz : ∀ j, Continuous fun t => (z t).1 j := fun j =>
    (continuous_apply j).comp (continuous_subtype_val.comp z.continuous)
  have hcD : Continuous D := (hcz _).sub (hcz _)
  have hcE : Continuous E := by fun_prop
  set Y : I → ℂ := fun t => D t / (E t * d) with hY
  have hcY : Continuous Y := hcD.div (hcE.mul continuous_const) fun t => mul_ne_zero (hE0 t) hd0
  have hd2 : d ^ 2 = w₀ * Φ 0 := by have := hD 0; simpa using this
  have hw0 : w₀ ≠ 0 := by rintro rfl; rw [zero_mul] at hd2; exact hd0 (pow_eq_zero_iff two_ne_zero |>.1 hd2)
  have hΦ0 : Φ 0 ≠ 0 := by intro h; rw [h, mul_zero] at hd2; exact hd0 (pow_eq_zero_iff two_ne_zero |>.1 hd2)
  have hYsq : ∀ t, Y t ^ 2 = (Φ t / κ) / (Φ 0 / κ) := by
    intro t
    simp only [hY]
    rw [div_pow, mul_pow, hd2]
    have : D t ^ 2 = w₀ * E t ^ 2 * Φ t := by rw [← hEsq]; exact hD t
    rw [this]
    have := hE0 t
    field_simp
  have hYre : ∀ t, (Y t).re ≠ 0 := by
    intro t h
    have h1 := ratio_pos _ _ (hΦ t) (hΦ 0)
    rw [← hYsq t, pow_two, Complex.mul_re, h] at h1
    nlinarith [mul_self_nonneg (Y t).im]
  have hY0 : Y 0 = 1 := by
    simp only [hY, hE]
    rw [← hd]; simp [hd0]
  have hYpos : ∀ t, 0 < (Y t).re :=
    sign_const _ (Complex.continuous_re.comp hcY) hYre (by simp [hY0])
  have hDY : ∀ t, D t = E t * d * Y t := by
    intro t; simp only [hY]; rw [mul_div_cancel₀ _ (mul_ne_zero (hE0 t) hd0)]
  -- the endpoint
  have hend : (z 1).1 = (z 0).1 ∘ Equiv.swap k.castSucc k.succ := by
    obtain ⟨σ', hσ⟩ := (P_eq_iff _ _).1 hP
    have hfix : ∀ j, j ≠ k.castSucc → j ≠ k.succ → σ' j = j := by
      intro j h1 h2
      have a1 := hz 1 j
      have a2 := hz 0 (σ' j)
      rw [hσ, Function.comp] at a1
      have : ζ (σ' j) = ζ j := by
        by_contra hne
        have a3 := hsep _ _ hne
        have a4 : ζ (σ' j) - ζ j = ((z 0).1 (σ' j) - ζ j) - ((z 0).1 (σ' j) - ζ (σ' j)) := by ring
        rw [a4] at a3
        linarith [norm_sub_le ((z 0).1 (σ' j) - ζ j) ((z 0).1 (σ' j) - ζ (σ' j))]
      rcases hζi _ _ this with h | h | h
      · exact h
      · exact absurd h.2 h2
      · exact absurd h.2 h1
    have hpair : ∀ i, (i = k.castSucc ∨ i = k.succ) → σ' i = k.castSucc ∨ σ' i = k.succ := by
      intro i hi
      by_contra hcon
      push Not at hcon
      have := σ'.injective (hfix _ hcon.1 hcon.2)
      rw [this] at hcon
      rcases hi with h | h
      · exact hcon.1 h
      · exact hcon.2 h
    have hne : σ' k.castSucc ≠ k.castSucc := by
      intro h
      have h2 : σ' k.succ = k.succ := by
        rcases hpair _ (Or.inr rfl) with h3 | h3
        · exact absurd (σ'.injective (h3.trans h.symm)) hkk.symm
        · exact h3
      have h3 : D 1 = d := by simp only [hDdef, hd, hσ, Function.comp, h, h2]
      have h4 : Y 1 = -1 := by
        simp only [hY, h3, hE]
        simp [Complex.exp_pi_mul_I, div_neg, hd0]
      have := hYpos 1
      rw [h4] at this; simp at this; linarith
    have h1 : σ' k.castSucc = k.succ := (hpair _ (Or.inl rfl)).resolve_left hne
    have h2 : σ' k.succ = k.castSucc := by
      rcases hpair _ (Or.inr rfl) with h3 | h3
      · exact h3
      · exact absurd (σ'.injective (h3.trans h1.symm)) hkk.symm
    rw [hσ]
    funext j
    by_cases e1 : j = k.castSucc
    · subst e1; simp [h1]
    by_cases e2 : j = k.succ
    · subst e2; simp [h2]
    simp [hfix j e1 e2, Equiv.swap_apply_of_ne_of_ne e1 e2]
  -- the homotopy
  set T : I → Fin (n + 1) → ℂ := fun t => halfTwist (z 0).1 k t with hTdef
  have hTz : ∀ t j, ‖T t j - ζ j‖ ≤ 3 * η := by
    intro t j
    have hdn : ‖d‖ ≤ 2 * η := by
      have e : d = ((z 0).1 k.succ - ζ k.succ) - ((z 0).1 k.castSucc - ζ k.castSucc) := by
        rw [hζ]; simp only [hd, hDdef]; ring
      rw [e]
      linarith [norm_sub_le ((z 0).1 k.succ - ζ k.succ) ((z 0).1 k.castSucc - ζ k.castSucc),
        hz 0 k.succ, hz 0 k.castSucc]
    have hU := U_norm d t
    have hmid : ‖((z 0).1 k.castSucc + (z 0).1 k.succ) / 2 - ζ k.succ‖ ≤ η := by
      have e : ((z 0).1 k.castSucc + (z 0).1 k.succ) / 2 - ζ k.succ =
          (((z 0).1 k.succ - ζ k.succ) + ((z 0).1 k.castSucc - ζ k.castSucc)) / 2 := by
        rw [hζ]; ring
      rw [e, norm_div]
      have := norm_add_le ((z 0).1 k.succ - ζ k.succ) ((z 0).1 k.castSucc - ζ k.castSucc)
      simp only [Complex.norm_ofNat]
      linarith [hz 0 k.succ, hz 0 k.castSucc]
    have hU2 : ‖U d t / 2‖ ≤ 2 * η := by
      rw [norm_div]; simp only [Complex.norm_ofNat]; linarith
    by_cases h1 : j = k.castSucc
    · subst h1
      simp only [hTdef]
      rw [halfTwist_left, hζ, sub_right_comm]
      exact (norm_sub_le _ _).trans (by linarith)
    by_cases h2 : j = k.succ
    · subst h2
      simp only [hTdef]
      rw [halfTwist_right, add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith)
    · simp only [hTdef]
      rw [halfTwist_other _ _ _ _ h1 h2]
      linarith [hz 0 j]
  set G : I × I → Fin (n + 1) → ℂ := fun q j =>
    (1 - ((q.1 : ℝ) : ℂ)) * (z q.2).1 j + ((q.1 : ℝ) : ℂ) * T q.2 j with hG
  have hGz : ∀ q j, ‖G q j - ζ j‖ ≤ 3 * η := by
    rintro ⟨s, t⟩ j
    have e : G (s, t) j - ζ j = ((1 - (s : ℝ) : ℝ) : ℂ) * ((z t).1 j - ζ j) +
        ((s : ℝ) : ℂ) * (T t j - ζ j) := by simp only [hG]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg s.2.1,
      Real.norm_of_nonneg (by linarith [s.2.2] : (0 : ℝ) ≤ 1 - s)]
    nlinarith [hz t j, hTz t j, s.2.1, s.2.2, norm_nonneg ((z t).1 j - ζ j),
      mul_le_mul_of_nonneg_left (hTz t j) s.2.1,
      mul_le_mul_of_nonneg_left (hz t j).le (by linarith [s.2.2] : (0 : ℝ) ≤ 1 - s)]
  have hGpair : ∀ q, G q k.succ ≠ G q k.castSucc := by
    rintro ⟨s, t⟩ h
    have e : G (s, t) k.succ - G (s, t) k.castSucc = E t * d *
        (((1 - (s : ℝ) : ℝ) : ℂ) * Y t + ((s : ℝ) : ℂ) * (U d t / (E t * d))) := by
      have h1 : E t * d * (((1 - (s : ℝ) : ℝ) : ℂ) * Y t + ((s : ℝ) : ℂ) * (U d t / (E t * d))) =
          ((1 - (s : ℝ) : ℝ) : ℂ) * (E t * d * Y t) + ((s : ℝ) : ℂ) * U d t := by
        have h8 := hE0 t
        have h9 : U d t = E t * d * (U d t / (E t * d)) := by
          rw [mul_div_cancel₀ _ (mul_ne_zero h8 hd0)]
        conv_rhs => rw [h9]
        ring
      rw [h1, ← hDY]
      simp only [hG, hTdef]
      rw [halfTwist_left, halfTwist_right]
      simp only [hd, hDdef]; push_cast; ring
    rw [h, sub_self] at e
    have h2 := (mul_eq_zero.1 e.symm).resolve_left (mul_ne_zero (hE0 t) hd0)
    have h3 := congrArg Complex.re h2
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.zero_re] at h3
    have h4 := U_pos d hdre t
    have h5 := hYpos t
    change 0 < (U d t / (E t * d)).re at h4
    have h6 := s.2.1
    have h7 := s.2.2
    rcases eq_or_lt_of_le h6 with h8 | h8
    · rw [← h8] at h3; simp at h3; linarith
    · nlinarith [mul_pos h8 h4, mul_nonneg (sub_nonneg.2 h7) h5.le]
  have hGinj : ∀ q, Function.Injective (G q) := by
    intro q i j hij
    by_contra hne
    by_cases h : ζ i = ζ j
    · rcases hζi i j h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne h1
      · exact hGpair q hij.symm
      · exact hGpair q hij
    · have a1 := hsep _ _ h
      have a2 : ζ i - ζ j = (G q j - ζ j) - (G q i - ζ i) := by rw [hij]; ring
      rw [a2] at a1
      linarith [norm_sub_le (G q j - ζ j) (G q i - ζ i), hGz q i, hGz q j]
  have hcT : Continuous fun q : I × I => T q.2 :=
    (halfTwist_continuous k).comp
      (continuous_const.prodMk (continuous_subtype_val.comp continuous_snd))
  have hcG : Continuous G := by
    refine continuous_pi fun j => ?_
    have h1 : Continuous fun q : I × I => (z q.2).1 j := (hcz j).comp continuous_snd
    have h2 : Continuous fun q : I × I => T q.2 j := (continuous_apply j).comp hcT
    have h3 : Continuous fun q : I × I => ((q.1 : ℝ) : ℂ) := by fun_prop
    exact ((continuous_const.sub h3).mul h1).add (h3.mul h2)
  have hT0 : T 0 = (z 0).1 := by simp only [hTdef]; exact halfTwist_zero _ _
  have hT1 : T 1 = (z 1).1 := by simp only [hTdef]; rw [hend]; exact halfTwist_one _ _
  refine ⟨⟨⟨⟨fun q => ⟦⟨G q, hGinj q⟩⟧, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · exact continuous_quotient_mk'.comp (hcG.subtype_mk _)
  · intro t
    show (⟦⟨G (0, t), _⟩⟧ : UConf (n + 1)) = Cp t
    rw [hC]; congr 1; apply Subtype.ext; funext j; simp [hG]
  · intro t
    show (⟦⟨G (1, t), _⟩⟧ : UConf (n + 1)) = Tp t
    obtain ⟨h, h'⟩ := hT t
    rw [h']; congr 1; apply Subtype.ext; funext j; simp [hG, hTdef]
  · intro s t ht
    show (⟦⟨G (s, t), _⟩⟧ : UConf (n + 1)) = Cp t
    rw [hC]; congr 1; apply Subtype.ext; funext j
    rcases ht with rfl | ht
    · simp only [hG, hT0]; ring
    · rw [Set.mem_singleton_iff] at ht; subst ht
      simp only [hG, hT1]; ring

/-! ### tracking the roots -/

lemma re_ne {r : Fin (n + 1) → ℝ} {b₀ c : ℂ} (hb : b₀.im = 0) (hc : c.im ≠ 0)
    {y : Fin (n + 1) → ℂ} (hy : P y = g r + C (c - b₀)) (hinj : Function.Injective y)
    {i j : Fin (n + 1)} (hij : i ≠ j) : (y i).re ≠ (y j).re := by
  intro h
  have key : ∀ i, (g r).eval (y i) = b₀ - c := by
    intro i
    have h1 : (P y).eval (y i) = 0 := (P_eval_eq_zero y _).2 ⟨i, rfl⟩
    rw [hy, eval_add, eval_C] at h1
    linear_combination h1
  have h2 := g_same_re r (y i) (y j) (fun e => hij (hinj e)) h (by rw [key, key])
  rw [key, Complex.sub_im, hb] at h2
  exact hc (by linarith)

lemma re_ne_crit {r : Fin (n + 1) → ℝ} {b₀ c : ℂ} {x : ℝ} (hx : (g r).eval (x : ℂ) ≠ 0)
    (hc : ‖c - b₀‖ < ‖(g r).eval (x : ℂ)‖)
    {y : Fin (n + 1) → ℂ} (hy : P y = g r + C (c - b₀)) (j : Fin (n + 1)) : (y j).re ≠ x := by
  intro h
  have key : (g r).eval (y j) = b₀ - c := by
    have h1 : (P y).eval (y j) = 0 := (P_eval_eq_zero y _).2 ⟨j, rfl⟩
    rw [hy, eval_add, eval_C] at h1
    linear_combination h1
  have h2 : ‖(g r).eval (y j)‖ = ‖c - b₀‖ := by rw [key, norm_sub_rev]
  by_cases h0 : (y j).im = 0
  · have : y j = (x : ℂ) := Complex.ext (by simpa using h) (by simpa using h0)
    rw [this] at h2; linarith
  · have := g_mono r (x : ℂ) (y j) (by simpa using h.symm)
      (by simpa using (by positivity : 0 < (y j).im ^ 2)) hx
    linarith

def Side (x : ℝ) (k : Fin n) (y : Fin (n + 1) → ℂ) : Prop :=
  (∀ j, j ≤ k.castSucc → (y j).re < x) ∧ ∀ j, k.succ ≤ j → x < (y j).re

lemma cont_re (z : C(I, Conf (n + 1))) (j : Fin (n + 1)) : Continuous fun t => ((z t).1 j).re :=
  Complex.continuous_re.comp
    ((continuous_apply j).comp (continuous_subtype_val.comp z.continuous))

lemma track_mono (z : C(I, Conf (n + 1)))
    (h : ∀ t i j, i ≠ j → ((z t).1 i).re ≠ ((z t).1 j).re)
    (h0 : StrictMono fun j => ((z 0).1 j).re) (t : I) : StrictMono fun j => ((z t).1 j).re := by
  intro i j hij
  have := sign_const (fun t => ((z t).1 j).re - ((z t).1 i).re) ((cont_re z j).sub (cont_re z i))
    (fun t => sub_ne_zero.2 (h t j i hij.ne')) (sub_pos.2 (h0 hij)) t
  exact sub_pos.1 this

lemma track_side (z : C(I, Conf (n + 1))) (x : ℝ) (k : Fin n)
    (h : ∀ t j, ((z t).1 j).re ≠ x) (h0 : Side x k (z 0).1) (t : I) : Side x k (z t).1 := by
  constructor
  · intro j hj
    exact sub_pos.1 (sign_const (fun t => x - ((z t).1 j).re) (continuous_const.sub (cont_re z j))
      (fun t => sub_ne_zero.2 (h t j).symm) (sub_pos.2 (h0.1 j hj)) t)
  · intro j hj
    exact sub_pos.1 (sign_const (fun t => ((z t).1 j).re - x) ((cont_re z j).sub continuous_const)
      (fun t => sub_ne_zero.2 (h t j)) (sub_pos.2 (h0.2 j hj)) t)

/-- the colliding pair is the pair `k, k+1` -/
lemma pair_index (y : Fin (n + 1) → ℂ) (hy : StrictMono fun j => (y j).re) (x : ℝ) (k : Fin n)
    (hs : Side x k y) (η : ℝ) (i i' : Fin (n + 1)) (h1 : |(y i).re - x| < η)
    (h2 : |(y i').re - x| < η) (hi : (y i).re < x) (hi' : x < (y i').re)
    (ho : ∀ j, j ≠ i → j ≠ i' → η ≤ |(y j).re - x|) : i = k.castSucc ∧ i' = k.succ := by
  have a1 := abs_lt.1 h1
  have a2 := abs_lt.1 h2
  have hdich : ∀ j : Fin (n + 1), j ≤ k.castSucc ∨ k.succ ≤ j := by
    intro j; simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega
  have b1 : i ≤ k.castSucc := (hdich i).resolve_right fun h => by linarith [hs.2 i h]
  have b2 : k.succ ≤ i' := (hdich i').resolve_left fun h => by linarith [hs.1 i' h]
  constructor
  · by_contra hne
    have h3 : (y i).re < (y k.castSucc).re := hy (lt_of_le_of_ne b1 hne)
    have h4 := hs.1 _ le_rfl
    have h5 := ho k.castSucc (Ne.symm hne) (by rintro h; rw [← h] at hi'; linarith)
    have : |(y k.castSucc).re - x| < η := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  · by_contra hne
    have h3 : (y k.succ).re < (y i').re := hy (lt_of_le_of_ne b2 (Ne.symm hne))
    have h4 := hs.2 _ le_rfl
    have h5 := ho k.succ (by rintro h; rw [← h] at hi; linarith) (Ne.symm hne)
    have : |(y k.succ).re - x| < η := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith

/-- the labelling of the roots by nearby limit roots is constant along a path -/
lemma label_const (z : C(I, Conf (n + 1))) (ζ : Fin (n + 1) → ℂ) (η : ℝ)
    (hsep : ∀ i j, ζ i ≠ ζ j → 8 * η ≤ ‖ζ i - ζ j‖)
    (hV : ∀ t, ∃ e : Equiv.Perm (Fin (n + 1)), ∀ j, ‖(z t).1 (e j) - ζ j‖ < η)
    (e : Equiv.Perm (Fin (n + 1))) (he : ∀ j, ‖(z 0).1 (e j) - ζ j‖ < η) (t : I) :
    ∀ j, ‖(z t).1 (e j) - ζ j‖ < η := by
  have hc : ∀ j, Continuous fun t => ‖(z t).1 (e j) - ζ j‖ := fun j =>
    (((continuous_apply (e j)).comp (continuous_subtype_val.comp z.continuous)).sub
      continuous_const).norm
  set W : Set I := {t | ∀ j, ‖(z t).1 (e j) - ζ j‖ < η} with hW
  have hη : 0 < η := (norm_nonneg _).trans_lt (he 0)
  have ho : IsOpen W := by
    have : W = ⋂ j, {t | ‖(z t).1 (e j) - ζ j‖ < η} := by ext; simp [hW]
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (hc j) continuous_const
  have hcl : IsClosed W := by
    have : W = ⋂ j, {t | ‖(z t).1 (e j) - ζ j‖ ≤ η} := by
      ext t
      simp only [hW, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun h j => (h j).le, fun h j => ?_⟩
      obtain ⟨e', he'⟩ := hV t
      have h1 := he' (e'.symm (e j))
      rw [Equiv.apply_symm_apply] at h1
      have h2 : ζ (e'.symm (e j)) = ζ j := by
        by_contra hne
        have a1 := hsep _ _ hne
        have a2 : ζ (e'.symm (e j)) - ζ j =
          ((z t).1 (e j) - ζ j) - ((z t).1 (e j) - ζ (e'.symm (e j))) := by ring
        rw [a2] at a1
        linarith [norm_sub_le ((z t).1 (e j) - ζ j) ((z t).1 (e j) - ζ (e'.symm (e j))), h j]
      rwa [h2] at h1
    rw [this]
    exact isClosed_iInter fun j => isClosed_le (hc j) continuous_const
  have : W = Set.univ := IsClopen.eq_univ ⟨hcl, ho⟩ ⟨0, he⟩
  have ht : t ∈ W := by rw [this]; trivial
  exact ht

/-- opposite sides, from the two symmetric functions of the pair -/
lemma opposite (A B u q F' : ℂ) (x ρ : ℝ) (hρ : 0 < ρ) (hu : ‖u‖ = 1)
    (h1 : (B - A) ^ 2 = ρ * u * F') (h2 : A + B - 2 * x = ρ * u * q)
    (h3 : 2 * ‖q‖ * ‖B - A‖ < |(u * F').im|) :
    (A.re < x ∧ x < B.re) ∨ (B.re < x ∧ x < A.re) := by
  set d := B - A with hd
  set s := A + B - 2 * x with hs
  have e1 : ‖s‖ = ρ * ‖q‖ := by
    rw [h2, norm_mul, norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg hρ.le]; ring
  have e2 : (d ^ 2).im = ρ * (u * F').im := by
    rw [h1, mul_assoc, Complex.im_ofReal_mul]
  have e3 : |(d ^ 2).im| ≤ 2 * |d.re| * ‖d‖ := by
    have : (d ^ 2).im = 2 * d.re * d.im := by rw [pow_two, Complex.mul_im]; ring
    rw [this, abs_mul, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm d) (by positivity)
  rw [e2, abs_mul, abs_of_pos hρ] at e3
  have e4 : 2 * ‖s‖ * ‖d‖ < 2 * |d.re| * ‖d‖ := by
    have := mul_lt_mul_of_pos_left h3 hρ
    rw [e1]; nlinarith
  have e5 : ‖s‖ < |d.re| := by
    by_contra hcon
    push Not at hcon
    nlinarith [norm_nonneg d, mul_le_mul_of_nonneg_right hcon (norm_nonneg d)]
  have e6 : |s.re| < |d.re| := (Complex.abs_re_le_norm s).trans_lt e5
  have hsr : s.re = A.re + B.re - 2 * x := by simp [hs]
  have hdr : d.re = B.re - A.re := by simp [hd]
  rw [hsr, hdr] at e6
  rcases le_or_gt 0 (B.re - A.re) with h | h
  · rw [abs_of_nonneg h] at e6
    have := abs_lt.1 e6
    left; constructor <;> linarith [this.1, this.2]
  · rw [abs_of_neg h] at e6
    have := abs_lt.1 e6
    right; constructor <;> linarith [this.1, this.2]

/-! ### lifting -/

section lifting
variable [NeZero n] {R : C(Compl n, UConf (n + 1))}
  (hR : ∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1)
  {b : Fin n → ℂ} {r : Fin (n + 1) → ℝ} (hb : f b = g r)
include hR hb

lemma lift_line (c : C(I, {c : ℂ // c ∉ Punct b})) (e : Conf (n + 1))
    (he : R (incl b (c 0)) = ⟦e⟧) :
    ∃ z : C(I, Conf (n + 1)), z 0 = e ∧ (∀ t, R (incl b (c t)) = ⟦z t⟧) ∧
      ∀ t, P (z t).1 = g r + C ((c t : ℂ) - b 0) := by
  have cov := covering (n + 1)
  let γ₀ : C(I, UConf (n + 1)) := (R.comp (incl b)).comp c
  have h1 := cov.liftPath_lifts γ₀ e he
  have h2 : ∀ t, R (incl b (c t)) = ⟦cov.liftPath γ₀ e he t⟧ := fun t => (congrFun h1 t).symm
  refine ⟨cov.liftPath γ₀ e he, cov.liftPath_zero γ₀ e he, h2, fun t => ?_⟩
  rw [← (hR _ _).1 (h2 t), ← hb]
  exact line_f b _

end lifting

lemma twist_path (w : Conf (n + 1)) (hw : StrictMono fun j => (w.1 j).re) (k : Fin n) :
    ∃ τ : Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧,
      ∀ t : I, τ t = ⟦⟨halfTwist w.1 k t, halfTwist_inj w.1 hw k t⟩⟧ := by
  have hc : Continuous fun t : I =>
      (⟨halfTwist w.1 k t, halfTwist_inj w.1 hw k t⟩ : Conf (n + 1)) :=
    ((halfTwist_continuous k).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  refine ⟨⟨⟨fun t => ⟦⟨halfTwist w.1 k t, halfTwist_inj w.1 hw k t⟩⟧,
    continuous_quotient_mk'.comp hc⟩, ?_, ?_⟩, fun t => rfl⟩
  · show (⟦⟨halfTwist w.1 k ((0 : I) : ℝ), _⟩⟧ : UConf (n + 1)) = ⟦w⟧
    congr 1; apply Subtype.ext; exact halfTwist_zero _ _
  · show (⟦⟨halfTwist w.1 k ((1 : I) : ℝ), _⟩⟧ : UConf (n + 1)) = ⟦w⟧
    symm
    exact Quotient.sound ⟨Equiv.swap k.castSucc k.succ, halfTwist_one _ _⟩

/-! ### the limit configuration at a puncture -/

lemma zeta_facts [NeZero n] {b : Fin n → ℂ} {r : Fin (n + 1) → ℝ} (hr : StrictMono r)
    (hb : f b = g r) {ξ : Fin n → ℝ} (h : Crit r ξ)
    (hinj : Function.Injective fun k => b 0 - (g r).eval (ξ k : ℂ)) (k : Fin n) :
    ∃ (ζ : Fin (n + 1) → ℂ) (i₁ i₂ : Fin (n + 1)), i₁ ≠ i₂ ∧
      f (line b (b 0 - (g r).eval (ξ k : ℂ))) = P ζ ∧
      ζ i₁ = ξ k ∧ ζ i₂ = ξ k ∧
      (∀ j ∈ S i₁ i₂, (ζ j).re ≠ ((ξ k : ℝ) : ℂ).re) ∧
      (∀ i j, ζ i = ζ j → i = j ∨ (i = i₁ ∧ j = i₂) ∨ (i = i₂ ∧ j = i₁)) ∧
      (Q i₁ i₂ (ξ k : ℂ) ζ).im = 0 ∧ Q i₁ i₂ (ξ k : ℂ) ζ ≠ 0 := by
  set p := b 0 - (g r).eval (ξ k : ℂ) with hp
  obtain ⟨ζ, hζ⟩ := exists_P (line b p)
  have hPζ : P ζ = g r + C (p - b 0) := by rw [← hζ, line_f, hb]
  have hpP : p ∈ Punct b := by rw [← range_p hr hb h]; exact ⟨k, rfl⟩
  have hni : ¬ Function.Injective ζ := (mem_Disc_iff _ _ hζ).1 hpP
  have hdbl : ∀ i j, i ≠ j → ζ i = ζ j → ζ i = ξ k := by
    intro i j hij he
    have hdvd : (X - C (ζ i)) ^ 2 ∣ g r + C (p - b 0) := by
      rw [← hPζ, P_split i j hij, ← he, ← pow_two]; exact dvd_mul_right _ _
    rw [sq_dvd_iff _ (g_add_ne r _)] at hdvd
    simp only [eval_add, eval_C, derivative_add, derivative_C, add_zero] at hdvd
    obtain ⟨l, hl⟩ := crit_only hr h _ hdvd.2
    have h1 := hdvd.1
    rw [hl] at h1
    have : l = k := hinj (by
      show b 0 - (g r).eval (ξ l : ℂ) = b 0 - (g r).eval (ξ k : ℂ)
      rw [hp] at h1; linear_combination -h1)
    rw [hl, this]
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨i₁, i₂, he, hne⟩ := hni
  have h1 : ζ i₁ = ξ k := hdbl i₁ i₂ hne he
  have h2 : ζ i₂ = ξ k := by rw [← he]; exact h1
  have hdd := Q_dd i₁ i₂ hne (ξ k : ℂ) ζ h1 h2
  have hdd2 : derivative (derivative (P ζ)) = derivative (derivative (g r)) := by
    rw [hPζ]; simp
  rw [hdd2] at hdd
  have hQ : Q i₁ i₂ (ξ k : ℂ) ζ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdd
    exact crit_nondeg hr h k hdd
  have hQim : (Q i₁ i₂ (ξ k : ℂ) ζ).im = 0 := by
    have h3 := g_dd_real r (ξ k)
    rw [hdd] at h3
    simpa using h3
  have hSne : ∀ j ∈ S i₁ i₂, ζ j ≠ ξ k := by
    intro j hj h0
    exact Finset.prod_ne_zero_iff.1 hQ j hj (by rw [h0, sub_self])
  refine ⟨ζ, i₁, i₂, hne, hζ, h1, h2, ?_, ?_, hQim, hQ⟩
  · intro j hj hre
    have h3 : (P ζ).eval (ζ j) = 0 := (P_eval_eq_zero ζ _).2 ⟨j, rfl⟩
    rw [hPζ, eval_add, eval_C] at h3
    have h4 : (g r).eval (ζ j) = (g r).eval (ξ k : ℂ) := by
      rw [hp] at h3; linear_combination h3
    by_cases h0 : (ζ j).im = 0
    · exact hSne j hj (Complex.ext hre (by simpa using h0))
    · have := g_mono r (ξ k : ℂ) (ζ j) hre.symm
        (by simpa using (by positivity : 0 < (ζ j).im ^ 2)) (g_crit_ne hr h k)
      rw [h4] at this
      exact lt_irrefl _ this
  · intro i j hij
    by_cases hijn : i = j
    · exact Or.inl hijn
    right
    have h3 := hdbl i j hijn hij
    have h4 : ζ j = ξ k := by rw [← hij]; exact h3
    have h5 : ∀ l, ζ l = ξ k → l = i₁ ∨ l = i₂ := by
      intro l hl
      by_contra hcon
      push Not at hcon
      exact hSne l (mem_S.2 ⟨hcon.2, hcon.1⟩) hl
    rcases h5 i h3 with rfl | rfl <;> rcases h5 j h4 with rfl | rfl
    · exact absurd rfl hijn
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hijn

/-- The loop around one puncture. -/
lemma circle_step [NeZero n] {R : C(Compl n, UConf (n + 1))}
    (hR : ∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1)
    {b : Fin n → ℂ} {r : Fin (n + 1) → ℝ} (hr : StrictMono r)
    (hb : f b = g r) {ξ : Fin n → ℝ} (h : Crit r ξ)
    (hinj : Function.Injective fun k => b 0 - (g r).eval (ξ k : ℂ)) (k : Fin n)
    (u : ℂ) (hu : ‖u‖ = 1) (huim : 0 < u.im) :
    ∃ ε > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ε →
      ∀ (c : C(I, {c : ℂ // c ∉ Punct b})),
      (∀ t, (c t : ℂ) = (b 0 - (g r).eval (ξ k : ℂ)) +
        ρ * u * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))) →
      ∀ m : Conf (n + 1), StrictMono (fun j => (m.1 j).re) → Side (ξ k) k m.1 →
      R (incl b (c 0)) = ⟦m⟧ →
      ∀ (Cp Tp : Path (⟦m⟧ : UConf (n + 1)) ⟦m⟧), (∀ t, Cp t = R (incl b (c t))) →
        (∀ t : I, ∃ h, Tp t = ⟦⟨halfTwist m.1 k t, h⟩⟧) → Cp.Homotopic Tp := by
  obtain ⟨ζ, i₁, i₂, hne, hζ, h1, h2, hS, hζi, hQim, hQ⟩ := zeta_facts hr hb h hinj k
  set p := b 0 - (g r).eval (ξ k : ℂ) with hp
  set x : ℂ := ((ξ k : ℝ) : ℂ) with hx
  have hκim : (u * (-4 / Q i₁ i₂ x ζ)).im ≠ 0 := by
    have hQr : Q i₁ i₂ x ζ = (((Q i₁ i₂ x ζ).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simpa using hQim)
    have hq0 : (Q i₁ i₂ x ζ).re ≠ 0 := by
      intro h0; rw [h0] at hQr; exact hQ (by simpa using hQr)
    have : (-4 / Q i₁ i₂ x ζ) = ((-4 / (Q i₁ i₂ x ζ).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, ← hQr]; norm_num
    rw [this, Complex.im_mul_ofReal]
    exact mul_ne_zero huim.ne' (div_ne_zero (by norm_num) hq0)
  obtain ⟨η, hη, hsep, hsepre, hctl⟩ := exists_eta i₁ i₂ x ζ h1 h2 hS u hκim
  -- closeness of the roots
  set V : Set (Fin (n + 1) → ℂ) :=
    ⋃ e : Equiv.Perm (Fin (n + 1)), ⋂ j, {z | ‖z (e j) - ζ j‖ < η} with hVdef
  have hVo : IsOpen V := isOpen_iUnion fun e => isOpen_iInter_of_finite fun j =>
    isOpen_lt (by fun_prop) continuous_const
  have hcl := close_roots (line b p) V hVo (by
    intro z hz
    obtain ⟨e, he⟩ := (P_eq_iff _ _).1 (hζ.symm.trans hz)
    refine Set.mem_iUnion.2 ⟨e.symm, Set.mem_iInter.2 fun j => ?_⟩
    simp [he, hη])
  have hcont : Continuous fun c : ℂ => line b c := by
    unfold line; exact continuous_const.update 0 continuous_id
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((hcont.tendsto p).eventually hcl)
  refine ⟨ε, hε, fun ρ hρ hρε c hc m hm hside hm0 Cp Tp hCp hTp => ?_⟩
  obtain ⟨z, hz0, hzR, hzP⟩ := lift_line hR hb c m hm0
  have hw : ∀ t : I, ‖(ρ : ℂ) * u * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))‖ = ρ := by
    intro t
    have : (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, norm_mul, hu, this, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg hρ.le]; ring
  have hzV : ∀ t, ∃ e : Equiv.Perm (Fin (n + 1)), ∀ j, ‖(z t).1 (e j) - ζ j‖ < η := by
    intro t
    have hd : dist (c t : ℂ) p < ε := by
      rw [dist_eq_norm, hc t, add_sub_cancel_left, hw]; exact hρε
    have h3 := hball hd (z t).1 (by rw [line_f, hb]; exact (hzP t).symm)
    obtain ⟨e, he⟩ := Set.mem_iUnion.1 h3
    exact ⟨e, fun j => Set.mem_iInter.1 he j⟩
  obtain ⟨e, he⟩ := hzV 0
  have hlab := label_const z ζ η hsep hzV e he
  -- algebra of the pair
  set y : I → Fin (n + 1) → ℂ := fun t => (z t).1 ∘ e with hy
  have hyP : ∀ t, P (y t) = g r + C ((c t : ℂ) - b 0) := fun t => by
    rw [hy]; exact (P_comp _ _).trans (hzP t)
  have hctl' := fun t => hctl (y t) (hlab t)
  have halg := fun t => alg i₁ i₂ hne x (y t) (hctl' t).1
    (ρ * u * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)))
    (by rw [hyP, eval_add, eval_C, hc, hp]; ring)
    (by rw [hyP]; simpa using h.crit k)
  -- identify the pair
  have hre : ∀ w w' : ℂ, |w.re - w'.re| ≤ ‖w - w'‖ := fun w w' => by
    rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have hxre : x.re = ξ k := by simp [hx]
  have hnear : ∀ i, ζ i = x → |((z 0).1 (e i)).re - ξ k| < η := by
    intro i hi
    have a1 := he i
    rw [hi] at a1
    have a2 := hre ((z 0).1 (e i)) x
    rw [hxre] at a2
    linarith
  have hfar : ∀ j, j ≠ e i₁ → j ≠ e i₂ → η ≤ |((z 0).1 j).re - ξ k| := by
    intro j hj1 hj2
    have hjS : e.symm j ∈ S i₁ i₂ := mem_S.2
      ⟨fun h => hj2 (by rw [← h]; simp), fun h => hj1 (by rw [← h]; simp)⟩
    have a1 := hsepre _ hjS
    have a2 := he (e.symm j)
    rw [Equiv.apply_symm_apply] at a2
    have a3 := hre ((z 0).1 j) (ζ (e.symm j))
    rw [hxre] at a1
    have a4 : (ζ (e.symm j)).re - ξ k = (((z 0).1 j).re - ξ k) -
      (((z 0).1 j).re - (ζ (e.symm j)).re) := by ring
    rw [a4] at a1
    have := abs_sub (((z 0).1 j).re - ξ k) (((z 0).1 j).re - (ζ (e.symm j)).re)
    linarith
  have hopp := opposite (y 0 i₁) (y 0 i₂) u (L i₁ i₂ x (y 0) / Q i₁ i₂ x (y 0))
    (F i₁ i₂ x (y 0)) (ξ k) ρ hρ hu (by simpa using (halg 0).1) (by simpa using (halg 0).2)
    (hctl' 0).2.2
  have hm' : StrictMono fun j => ((z 0).1 j).re := by rw [hz0]; exact hm
  have hside' : Side (ξ k) k (z 0).1 := by rw [hz0]; exact hside
  have hidx : (e i₁ = k.castSucc ∧ e i₂ = k.succ) ∨ (e i₁ = k.succ ∧ e i₂ = k.castSucc) := by
    rcases hopp with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · exact Or.inl (pair_index (z 0).1 hm' (ξ k) k hside' η (e i₁) (e i₂) (hnear _ h1) (hnear _ h2)
        a1 a2 hfar)
    · have := pair_index (z 0).1 hm' (ξ k) k hside' η (e i₂) (e i₁) (hnear _ h2) (hnear _ h1)
        a1 a2 (fun j hj1 hj2 => hfar j hj2 hj1)
      exact Or.inr ⟨this.2, this.1⟩
  have hκ0 : (-4 / Q i₁ i₂ x ζ) ≠ 0 := div_ne_zero (by norm_num) hQ
  have es : ∀ i j, e i = j → e.symm j = i := fun i j hij => by rw [← hij]; simp
  subst hz0
  refine local_homotopy k z hm ?_ (ρ * u) (-4 / Q i₁ i₂ x ζ) hκ0 (fun t => F i₁ i₂ x (y t))
    (fun t => (hctl' t).2.1) ?_ (ζ ∘ e.symm) ?_ ?_ η hη ?_ ?_ Cp Tp
    (fun t => (hCp t).trans (hzR t)) hTp
  · rw [hzP, hzP, hc, hc]; simp
  · intro t
    rw [← (halg t).1]
    rcases hidx with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · simp only [hy, Function.comp, a1, a2]
    · simp only [hy, Function.comp, a1, a2]; ring
  · rcases hidx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      simp only [Function.comp, es _ _ a1, es _ _ a2, h1, h2]
  · intro i j hij
    have e' : ∀ i j, e.symm i = j → i = e j := fun i j hij => by rw [← hij]; simp
    rcases hζi _ _ hij with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl (e.symm.injective h3)
    · rw [e' _ _ h3, e' _ _ h4]
      rcases hidx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [a1, a2]
    · rw [e' _ _ h3, e' _ _ h4]
      rcases hidx with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> simp [a1, a2]
  · intro i j hij; exact hsep _ _ hij
  · intro t j
    have := hlab t (e.symm j)
    rwa [Equiv.apply_symm_apply] at this

/-! ### relabelling and monodromy -/

/-- relabelling an ordered configuration -/
def actP {m : ℕ} (e : Equiv.Perm (Fin m)) (z : Conf m) : Conf m := ⟨z.1 ∘ e, z.2.comp e.injective⟩

lemma actP_cont {m : ℕ} (e : Equiv.Perm (Fin m)) : Continuous (actP e) := by
  have h : ∀ j, Continuous fun z : Conf m => z.1 (e j) := fun j =>
    (continuous_apply (e j)).comp continuous_subtype_val
  exact Continuous.subtype_mk (continuous_pi h) _

lemma mk_actP {m : ℕ} (e : Equiv.Perm (Fin m)) (z : Conf m) : (⟦actP e z⟧ : UConf m) = ⟦z⟧ :=
  (Quotient.sound ⟨e, rfl⟩ : (⟦z⟧ : UConf m) = ⟦actP e z⟧).symm

lemma twist_lift (w : Conf (n + 1)) (hw : StrictMono fun j => (w.1 j).re) (k : Fin n) :
    ∃ zT : Path w (actP (Equiv.swap k.castSucc k.succ) w),
      ∀ t : I, (zT t).1 = halfTwist w.1 k t :=
  ⟨⟨⟨fun t => ⟨halfTwist w.1 k t, halfTwist_inj w.1 hw k t⟩,
    ((halfTwist_continuous k).comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩,
    Subtype.ext (halfTwist_zero _ _), Subtype.ext (halfTwist_one _ _)⟩, fun _ => rfl⟩

lemma lift_end {w : Conf (n + 1)} (z z' : C(I, Conf (n + 1))) (hz : z 0 = w) (hz' : z' 0 = w)
    (q q' : Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧) (hq : ∀ t, q t = ⟦z t⟧) (hq' : ∀ t, q' t = ⟦z' t⟧)
    (h : q.Homotopic q') : z 1 = z' 1 := by
  have cov := covering (n + 1)
  have hrel := (cov.homotopicRel_iff_comp (f₀ := z) (f₁ := z') (S := {0, 1})
    ⟨0, by simp, by rw [hz, hz']⟩).2 (by
      have e0 : (ContinuousMap.comp ⟨_, cov.continuous⟩ z : C(I, UConf (n + 1))) =
          q.toContinuousMap := by ext t; exact (hq t).symm
      have e1 : (ContinuousMap.comp ⟨_, cov.continuous⟩ z' : C(I, UConf (n + 1))) =
          q'.toContinuousMap := by ext t; exact (hq' t).symm
      rw [e0, e1]; exact h)
  obtain ⟨K⟩ := hrel
  exact (K.eq_fst 1 (by simp : (1 : I) ∈ ({0, 1} : Set I))).symm.trans (K.apply_one 1)

/-- Conjugating a half twist by a neighbouring one changes its class. -/
lemma no_conj (w : Conf (n + 1)) (hw : StrictMono fun j => (w.1 j).re) (k l : Fin n)
    (hl : (l : ℕ) = k + 1 ∨ (k : ℕ) = l + 1) (τ τ' : Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧)
    (hτ : ∀ t : I, τ t = ⟦⟨halfTwist w.1 k t, halfTwist_inj w.1 hw k t⟩⟧)
    (hτ' : ∀ t : I, τ' t = ⟦⟨halfTwist w.1 l t, halfTwist_inj w.1 hw l t⟩⟧)
    (h : ((τ'.trans τ).trans τ'.symm).Homotopic τ) : False := by
  obtain ⟨sk, hsk⟩ : ∃ s, s = Equiv.swap k.castSucc k.succ := ⟨_, rfl⟩
  obtain ⟨sl, hsl⟩ : ∃ s, s = Equiv.swap l.castSucc l.succ := ⟨_, rfl⟩
  have hhA := twist_lift w hw l
  have hhB := twist_lift w hw k
  rw [← hsl] at hhA
  rw [← hsk] at hhB
  obtain ⟨A, hA⟩ := hhA
  obtain ⟨B, hB⟩ := hhB
  have hA' : ∀ t, τ' t = ⟦A t⟧ := fun t => by rw [hτ']; congr 1; exact Subtype.ext (hA t).symm
  have hB' : ∀ t, τ t = ⟦B t⟧ := fun t => by rw [hτ]; congr 1; exact Subtype.ext (hB t).symm
  have e2 : actP sl (actP sk w) = actP (sl * sk * sl) (actP sl w) := by
    apply Subtype.ext; funext j
    simp [actP, hsl]
  let Λ := (A.trans (B.map (actP_cont sl))).trans
    ((A.symm.map (actP_cont (sl * sk * sl))).cast e2 rfl)
  have hΛ : ∀ t, ((τ'.trans τ).trans τ'.symm) t = ⟦Λ t⟧ := by
    intro t
    simp only [Λ, Path.trans_apply]
    split_ifs
    · exact hA' _
    · exact (hB' _).trans (mk_actP sl _).symm
    · exact (hA' _).trans (mk_actP (sl * sk * sl) _).symm
  have h1 : Λ 1 = B 1 := lift_end (Λ : C(I, Conf (n + 1))) (B : C(I, Conf (n + 1)))
    Λ.source B.source _ τ hΛ hB' h
  rw [Λ.target, B.target] at h1
  have h2 : ∀ j, (sl * sk * sl) j = sk j := fun j =>
    w.2 (congrFun (congrArg Subtype.val h1) j)
  rcases hl with hl | hl
  · have e3 : k.succ = l.castSucc := Fin.ext (by simp [hl])
    have e4 : sl k.castSucc = k.castSucc := by
      rw [hsl]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; simp at this; omega)
        (fun h => by have := congrArg Fin.val h; simp at this; omega)
    have e5 : sk k.castSucc = k.succ := by rw [hsk]; exact Equiv.swap_apply_left _ _
    have e6 : sl k.succ = l.succ := by rw [e3, hsl]; exact Equiv.swap_apply_left _ _
    have h3 := h2 k.castSucc
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e4, e5, e6] at h3
    have := congrArg Fin.val h3; simp at this; omega
  · have e3 : k.castSucc = l.succ := Fin.ext (by simp [hl])
    have e4 : sl k.succ = k.succ := by
      rw [hsl]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h => by have := congrArg Fin.val h; simp at this; omega)
        (fun h => by have := congrArg Fin.val h; simp at this; omega)
    have e5 : sk k.succ = k.castSucc := by rw [hsk]; exact Equiv.swap_apply_right _ _
    have e6 : sl k.castSucc = l.castSucc := by rw [e3, hsl]; exact Equiv.swap_apply_right _ _
    have h3 := h2 k.succ
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, e4, e5, e6] at h3
    have := congrArg Fin.val h3; simp at this; omega


lemma seg_im (x y : ℂ) (hx : 0 < x.im) (hy : 0 < y.im) (t : I) :
    0 < (x + ((t : ℝ) : ℂ) * (y - x)).im := by
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im]
  have h0 := t.2.1
  have h1 := t.2.2
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]; simpa using hx
  · nlinarith [mul_pos h hy, mul_nonneg (sub_nonneg.2 h1) hx.le]

/-! ### A: the homeomorphism onto centred configurations -/

lemma f_coeff (a : Fin n → ℂ) (i : Fin n) : (f a).coeff i = a i := by
  unfold f
  rw [coeff_add, coeff_X_pow, if_neg (by have := i.2; omega), zero_add, finsetSum_coeff,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul, coeff_X_pow, if_neg (fun h => hj (Fin.ext h.symm)), mul_zero]
  · simp

lemma f_coeff_n (a : Fin n → ℂ) : (f a).coeff n = 0 := by
  unfold f
  rw [coeff_add, coeff_X_pow, if_neg (by omega), zero_add, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul, coeff_X_pow, if_neg (by have := j.2; omega), mul_zero]

lemma P_coeff_n (z : Fin (n + 1) → ℂ) : (P z).coeff n = -∑ j, z j := by
  have := prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (n + 1))) z (by simp)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
  exact this

lemma f_inj {a a' : Fin n → ℂ} (h : f a = f a') : a = a' :=
  funext fun i => by rw [← f_coeff a i, h, f_coeff]

lemma f_of_sum (z : Fin (n + 1) → ℂ) (h : ∑ j, z j = 0) :
    f (fun i : Fin n => (P z).coeff i) = P z := by
  have hdeg : (P z).natDegree = n + 1 := by simp [P]
  have h1 : (P z).coeff (n + 1) = 1 := by
    have := P_monic z
    rwa [Monic, leadingCoeff, hdeg] at this
  conv_rhs => rw [(P z).as_sum_range_C_mul_X_pow, hdeg, Finset.sum_range_succ,
    Finset.sum_range_succ, P_coeff_n, h, h1]
  rw [f, Finset.sum_range]
  simp [add_comm]

lemma coeff_cont {ι : Type*} [DecidableEq ι] (s : Finset ι) : ∀ i : ℕ,
    Continuous fun z : ι → ℂ => (∏ j ∈ s, (X - C (z j))).coeff i := by
  induction s using Finset.induction_on with
  | empty => intro i; simp only [Finset.prod_empty]; exact continuous_const
  | insert a s ha ih =>
    intro i
    simp only [Finset.prod_insert ha, sub_mul, coeff_sub, coeff_C_mul]
    refine Continuous.sub ?_ ((continuous_apply a).mul (ih i))
    cases i with
    | zero => simp only [coeff_X_mul_zero]; exact continuous_const
    | succ i => simp only [coeff_X_mul]; exact ih i

noncomputable def cf : UConf (n + 1) → Fin n → ℂ :=
  Quotient.lift (fun z i => (P z.1).coeff i) (by
    rintro z z' ⟨g, h⟩
    simp only [h, P_comp])

lemma cf_cont : Continuous (cf (n := n)) := by
  refine Continuous.quotient_lift ?_ _
  exact continuous_pi fun i => (coeff_cont Finset.univ (i : ℕ)).comp continuous_subtype_val

lemma cf_spec (z : Conf (n + 1)) (h : rootSum (⟦z⟧ : UConf (n + 1)) = 0) :
    f (cf (⟦z⟧ : UConf (n + 1))) = P z.1 := f_of_sum z.1 h

lemma cf_mem (q : UConf (n + 1)) (h : rootSum q = 0) : cf q ∉ Disc n := by
  induction q using Quotient.inductionOn with
  | h z => rw [mem_Disc_iff _ _ (cf_spec z h)]; exact not_not.2 z.2

lemma rootSum_cont (m : ℕ) : Continuous (rootSum (m := m)) := by
  refine Continuous.quotient_lift ?_ _
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val

lemma mk_open (m : ℕ) : IsOpenQuotientMap (fun z : Conf m => (⟦z⟧ : UConf m)) :=
  ⟨Quotient.mk_surjective, continuous_quotient_mk', (covering m).isOpenMap⟩

lemma translate_cont (m : ℕ) : Continuous fun q : ℂ × UConf m => translate q.1 q.2 := by
  have h := ((IsOpenQuotientMap.id (X := ℂ)).prodMap (mk_open m)).isQuotientMap
  rw [h.continuous_iff]
  have h2 : Continuous fun q : ℂ × Conf m => shift q.1 q.2 := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd)).add continuous_fst
  exact continuous_quotient_mk'.comp h2

lemma translate_translate {m : ℕ} (u v : ℂ) (q : UConf m) :
    translate u (translate v q) = translate (v + u) q := by
  induction q using Quotient.inductionOn with
  | h z =>
    show (⟦shift u (shift v z)⟧ : UConf m) = ⟦shift (v + u) z⟧
    congr 1; apply Subtype.ext; funext j; simp [shift, add_assoc]

lemma translate_zero {m : ℕ} (q : UConf m) : translate 0 q = q := by
  induction q using Quotient.inductionOn with
  | h z =>
    show (⟦shift 0 z⟧ : UConf m) = ⟦z⟧
    congr 1; apply Subtype.ext; funext j; simp [shift]

lemma rootSum_translate {m : ℕ} (v : ℂ) (q : UConf m) :
    rootSum (translate v q) = rootSum q + m * v := by
  induction q using Quotient.inductionOn with
  | h z =>
    show ∑ j, (z.1 j + v) = ∑ j, z.1 j + m * v
    simp [Finset.sum_add_distrib]

/-- the centre of mass -/
noncomputable def mean (q : UConf (n + 1)) : ℂ := rootSum q / ((n + 1 : ℕ) : ℂ)

lemma mean_cont : Continuous (mean (n := n)) := (rootSum_cont _).div_const _

lemma rootSum_centre (q : UConf (n + 1)) : rootSum (translate (-mean q) q) = 0 := by
  have : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [rootSum_translate, mean]; field_simp; ring

section homeo
variable {R : C(Compl n, UConf (n + 1))}
  (hR : ∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1)
include hR

lemma rootSum_R (a : Compl n) : rootSum (R a) = 0 := by
  obtain ⟨z, hz⟩ := exists_conf a
  rw [(hR a z).2 hz]
  have h1 := f_coeff_n a.1
  rw [hz, P_coeff_n, neg_eq_zero] at h1
  exact h1

lemma cf_R (a : Compl n) : cf (R a) = a.1 := by
  obtain ⟨z, hz⟩ := exists_conf a
  have h0 := rootSum_R hR a
  rw [(hR a z).2 hz] at h0 ⊢
  exact f_inj ((cf_spec z h0).trans hz.symm)

lemma R_cf (q : UConf (n + 1)) (h : rootSum q = 0) : R ⟨cf q, cf_mem q h⟩ = q := by
  induction q using Quotient.inductionOn with
  | h z => exact (hR _ z).2 (cf_spec z h)

theorem partA : HomeoClaim R := by
  refine ⟨⟨{ toFun := fun a => ⟨R a, rootSum_R hR a⟩
             invFun := fun q => ⟨cf q.1, cf_mem q.1 q.2⟩
             left_inv := fun a => Subtype.ext (cf_R hR a)
             right_inv := fun q => Subtype.ext (R_cf hR q.1 q.2)
             continuous_toFun := R.continuous.subtype_mk _
             continuous_invFun := (cf_cont.comp continuous_subtype_val).subtype_mk _ },
      fun a => rfl⟩, ⟨{ toFun := fun q => translate q.1 q.2.1
                        invFun := fun q => (mean q, ⟨translate (-mean q) q, rootSum_centre q⟩)
                        left_inv := ?_
                        right_inv := ?_
                        continuous_toFun := ?_
                        continuous_invFun := ?_ }, fun v q => rfl⟩, ?_⟩
  · rintro ⟨v, q, hq⟩
    have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hm : mean (translate v q) = v := by
      rw [mean, rootSum_translate, hq, zero_add, mul_div_cancel_left₀ _ hne]
    refine Prod.ext hm (Subtype.ext ?_)
    show translate (-mean (translate v q)) (translate v q) = q
    rw [hm, translate_translate, add_neg_cancel, translate_zero]
  · intro q
    show translate (mean q) (translate (-mean q) q) = q
    rw [translate_translate, neg_add_cancel, translate_zero]
  · exact (translate_cont (n + 1)).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  · refine mean_cont.prodMk (Continuous.subtype_mk ?_ _)
    exact (translate_cont (n + 1)).comp (mean_cont.neg.prodMk continuous_id)
  · intro a
    let ctr : C(UConf (n + 1), Compl n) :=
      ⟨fun q => ⟨cf (translate (-mean q) q), cf_mem _ (rootSum_centre q)⟩,
        (cf_cont.comp ((translate_cont (n + 1)).comp
          (mean_cont.neg.prodMk continuous_id))).subtype_mk _⟩
    have hmR : ∀ a, mean (R a) = 0 := fun a => by rw [mean, rootSum_R hR, zero_div]
    have hctr : ∀ a, ctr (R a) = a := by
      intro a
      apply Subtype.ext
      show cf (translate (-mean (R a)) (R a)) = a.1
      rw [hmR, neg_zero, translate_zero, cf_R hR]
    have hRc : ∀ q, R (ctr q) = translate (-mean q) q := fun q => R_cf hR _ (rootSum_centre q)
    constructor
    · intro p q
      induction p using Quotient.inductionOn with | h p => ?_
      induction q using Quotient.inductionOn with | h q => ?_
      intro h
      have h1 : (p.map R.continuous).Homotopic (q.map R.continuous) := Quotient.exact h
      have h2 := (h1.map ctr).pathCast (hctr a).symm (hctr a).symm
      have e : ∀ p : Path a a, ((p.map R.continuous).map ctr.continuous).cast
          (hctr a).symm (hctr a).symm = p := by
        intro p; apply Path.ext; funext t; exact hctr (p t)
      rw [e, e] at h2
      exact Quotient.sound h2
    · intro q
      induction q using Quotient.inductionOn with | h q => ?_
      refine ⟨⟦(q.map ctr.continuous).cast (hctr a).symm (hctr a).symm⟧, Quotient.sound ?_⟩
      have hc1 : Continuous fun x : I × I =>
          translate (-((1 - ((x.1 : ℝ) : ℂ)) * mean (q x.2))) (q x.2) := by
        refine (translate_cont (n + 1)).comp (Continuous.prodMk ?_ (q.continuous.comp continuous_snd))
        exact ((continuous_const.sub (by fun_prop)).mul
          (mean_cont.comp (q.continuous.comp continuous_snd))).neg
      refine ⟨⟨⟨⟨_, hc1⟩, fun t => ?_, fun t => ?_⟩, fun s t ht => ?_⟩⟩
      · show translate (-((1 - (((0 : I) : ℝ) : ℂ)) * mean (q t))) (q t) = R (ctr (q t))
        rw [hRc]; simp
      · show translate (-((1 - (((1 : I) : ℝ) : ℂ)) * mean (q t))) (q t) = q t
        simp [translate_zero]
      · have h0 : mean (q t) = 0 := by
          rcases ht with rfl | ht
          · rw [q.source]; exact hmR a
          · rw [Set.mem_singleton_iff] at ht; subst ht; rw [q.target]; exact hmR a
        show translate (-((1 - ((s : ℝ) : ℂ)) * mean (q t))) (q t) = R (ctr (q t))
        rw [hRc, h0]; simp
end homeo

/-! ### B: arbitrary complex lines -/

section round
variable {m : ℕ}

noncomputable def E (t : ℝ) : ℂ := Complex.exp (Real.pi * t * Complex.I)

lemma E_ne (t : ℝ) : E t ≠ 0 := Complex.exp_ne_zero _
lemma E_zero : E 0 = 1 := by simp [E]
lemma E_one : E 1 = -1 := by simp [E, Complex.exp_pi_mul_I]
lemma E_cont : Continuous E := by unfold E; fun_prop
lemma E_norm (t : ℝ) : ‖E t‖ = 1 := by
  unfold E; rw [← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _
lemma E_sq (t : ℝ) : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) = E t ^ 2 := by
  unfold E; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma rT_left (w : Fin m → ℂ) (i j : Fin m) (t : ℝ) :
    roundTwist w i j t i = (w i + w j) / 2 - E t * ((w j - w i) / 2) := by simp [roundTwist, E]

lemma rT_right (w : Fin m → ℂ) {i j : Fin m} (h : i ≠ j) (t : ℝ) :
    roundTwist w i j t j = (w i + w j) / 2 + E t * ((w j - w i) / 2) := by
  simp [roundTwist, E, h.symm]

lemma rT_other (w : Fin m → ℂ) (i j : Fin m) (t : ℝ) (l : Fin m) (h1 : l ≠ i) (h2 : l ≠ j) :
    roundTwist w i j t l = w l := by simp [roundTwist, h1, h2]

lemma rT_zero (w : Fin m → ℂ) {i j : Fin m} (h : i ≠ j) : roundTwist w i j 0 = w := by
  funext l
  by_cases h1 : l = i
  · subst h1; rw [rT_left, E_zero]; ring
  by_cases h2 : l = j
  · subst h2; rw [rT_right _ h, E_zero]; ring
  · rw [rT_other _ _ _ _ _ h1 h2]

lemma rT_one (w : Fin m → ℂ) {i j : Fin m} (h : i ≠ j) :
    roundTwist w i j 1 = w ∘ Equiv.swap i j := by
  funext l
  by_cases h1 : l = i
  · subst h1; rw [rT_left, E_one]; simp; ring
  by_cases h2 : l = j
  · subst h2; rw [rT_right _ h, E_one]; simp; ring
  · rw [rT_other _ _ _ _ _ h1 h2]; simp [Equiv.swap_apply_of_ne_of_ne h1 h2]

lemma rT_cont (w : Fin m → ℂ) {i j : Fin m} (h : i ≠ j) :
    Continuous fun t : ℝ => roundTwist w i j t := by
  refine continuous_pi fun l => ?_
  by_cases h1 : l = i
  · subst h1; simp only [rT_left]
    exact continuous_const.sub (E_cont.mul continuous_const)
  by_cases h2 : l = j
  · subst h2; simp only [rT_right _ h]
    exact continuous_const.add (E_cont.mul continuous_const)
  · simp only [rT_other _ _ _ _ _ h1 h2]; exact continuous_const

lemma rT_inj (w : Fin m → ℂ) (hw : Function.Injective w) {i j : Fin m} (h : i ≠ j)
    (hs : ∀ l, l ≠ i → l ≠ j → ‖w i - w j‖ < ‖w l - (w i + w j) / 2‖) (t : ℝ) :
    Function.Injective (roundTwist w i j t) := by
  have hd : w j - w i ≠ 0 := sub_ne_zero.2 fun e => h (hw e).symm
  have hpair : roundTwist w i j t i ≠ roundTwist w i j t j := by
    rw [rT_left, rT_right _ h]
    intro e
    have : E t * (w j - w i) = 0 := by linear_combination -e
    exact mul_ne_zero (E_ne t) hd this
  have hnear : ∀ l, l = i ∨ l = j →
      ‖roundTwist w i j t l - (w i + w j) / 2‖ ≤ ‖w i - w j‖ := by
    have h3 : ‖E t * ((w j - w i) / 2)‖ ≤ ‖w i - w j‖ := by
      rw [norm_mul, E_norm, one_mul, norm_div, norm_sub_rev]
      simp only [Complex.norm_ofNat]; linarith [norm_nonneg (w i - w j)]
    rintro l (rfl | rfl)
    · rw [rT_left, sub_sub_cancel_left, norm_neg]; exact h3
    · rw [rT_right _ h, add_sub_cancel_left]; exact h3
  have hmix : ∀ l l', (l = i ∨ l = j) → l' ≠ i → l' ≠ j →
      roundTwist w i j t l ≠ roundTwist w i j t l' := by
    intro l l' hl h1 h2 e
    have h3 := hnear l hl
    rw [e, rT_other _ _ _ _ _ h1 h2] at h3
    exact absurd (hs l' h1 h2) (not_lt.2 h3)
  intro a b hab
  by_cases ha : a = i ∨ a = j <;> by_cases hb : b = i ∨ b = j
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rfl
    · exact absurd hab hpair
    · exact absurd hab.symm hpair
    · rfl
  · push Not at hb; exact absurd hab (hmix a b ha hb.1 hb.2)
  · push Not at ha; exact absurd hab.symm (hmix b a hb ha.1 ha.2)
  · push Not at ha hb
    rw [rT_other _ _ _ _ _ ha.1 ha.2, rT_other _ _ _ _ _ hb.1 hb.2] at hab
    exact hw hab

lemma round_path (w : Conf m) {i j : Fin m} (h : i ≠ j)
    (hs : ∀ l, l ≠ i → l ≠ j → ‖w.1 i - w.1 j‖ < ‖w.1 l - (w.1 i + w.1 j) / 2‖) :
    ∃ τ : Path (⟦w⟧ : UConf m) ⟦w⟧,
      ∀ t : I, τ t = ⟦⟨roundTwist w.1 i j t, rT_inj w.1 w.2 h hs t⟩⟧ := by
  have hc : Continuous fun t : I =>
      (⟨roundTwist w.1 i j t, rT_inj w.1 w.2 h hs t⟩ : Conf m) :=
    ((rT_cont w.1 h).comp continuous_subtype_val).subtype_mk _
  refine ⟨⟨⟨fun t => ⟦⟨roundTwist w.1 i j t, rT_inj w.1 w.2 h hs t⟩⟧,
    continuous_quotient_mk'.comp hc⟩, ?_, ?_⟩, fun t => rfl⟩
  · show (⟦⟨roundTwist w.1 i j ((0 : I) : ℝ), _⟩⟧ : UConf m) = ⟦w⟧
    congr 1; apply Subtype.ext; exact rT_zero _ h
  · show (⟦⟨roundTwist w.1 i j ((1 : I) : ℝ), _⟩⟧ : UConf m) = ⟦w⟧
    symm
    exact Quotient.sound ⟨Equiv.swap i j, rT_one _ h⟩

/-- The circle around a puncture gives the round half twist of the colliding pair. -/
lemma local_round (i j : Fin m) (hkk : i ≠ j) (z : C(I, Conf m))
    (hP : P (z 0).1 = P (z 1).1) (w₀ κ : ℂ) (hκ : κ ≠ 0) (Φ : I → ℂ)
    (hΦ : ∀ t, ‖Φ t / κ - 1‖ < 1 / 3)
    (hD : ∀ t : I, ((z t).1 j - (z t).1 i) ^ 2 =
      w₀ * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) * Φ t)
    (ζ : Fin m → ℂ) (hζ : ζ i = ζ j)
    (hζi : ∀ a b, ζ a = ζ b → a = b ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i))
    (η : ℝ) (hη : 0 < η) (hsep : ∀ a b, ζ a ≠ ζ b → 8 * η ≤ ‖ζ a - ζ b‖)
    (hz : ∀ t l, ‖(z t).1 l - ζ l‖ < η) :
    (z 1).1 = (z 0).1 ∘ Equiv.swap i j ∧
    (∀ l, l ≠ i → l ≠ j →
      ‖(z 0).1 i - (z 0).1 j‖ < ‖(z 0).1 l - ((z 0).1 i + (z 0).1 j) / 2‖) ∧
    ∀ (Cp Tp : Path (⟦z 0⟧ : UConf m) ⟦z 0⟧), (∀ t, Cp t = ⟦z t⟧) →
      (∀ t : I, ∃ h, Tp t = ⟦⟨roundTwist (z 0).1 i j t, h⟩⟧) → Cp.Homotopic Tp := by
  set D : I → ℂ := fun t => (z t).1 j - (z t).1 i with hDdef
  set d := D 0 with hd
  have hd0 : d ≠ 0 := sub_ne_zero.2 fun e => hkk ((z 0).2 e).symm
  have hcz : ∀ l, Continuous fun t => (z t).1 l := fun l =>
    (continuous_apply l).comp (continuous_subtype_val.comp z.continuous)
  have hcD : Continuous D := (hcz _).sub (hcz _)
  have hcE : Continuous fun t : I => E t := E_cont.comp continuous_subtype_val
  set Y : I → ℂ := fun t => D t / (E t * d) with hY
  have hcY : Continuous Y := hcD.div (hcE.mul continuous_const) fun t => mul_ne_zero (E_ne t) hd0
  have hd2 : d ^ 2 = w₀ * Φ 0 := by have := hD 0; simpa using this
  have hw0 : w₀ ≠ 0 := by
    rintro rfl; rw [zero_mul] at hd2; exact hd0 (pow_eq_zero_iff two_ne_zero |>.1 hd2)
  have hΦ0 : Φ 0 ≠ 0 := by
    intro h; rw [h, mul_zero] at hd2; exact hd0 (pow_eq_zero_iff two_ne_zero |>.1 hd2)
  have hYsq : ∀ t, Y t ^ 2 = (Φ t / κ) / (Φ 0 / κ) := by
    intro t
    simp only [hY]
    rw [div_pow, mul_pow, hd2]
    have : D t ^ 2 = w₀ * E t ^ 2 * Φ t := by rw [← E_sq]; exact hD t
    rw [this]
    have := E_ne t
    field_simp
  have hYre : ∀ t, (Y t).re ≠ 0 := by
    intro t h
    have h1 := ratio_pos _ _ (hΦ t) (hΦ 0)
    rw [← hYsq t, pow_two, Complex.mul_re, h] at h1
    nlinarith [mul_self_nonneg (Y t).im]
  have hY0 : Y 0 = 1 := by
    simp only [hY]
    rw [← hd]; simp [hd0, E_zero]
  have hYpos : ∀ t, 0 < (Y t).re :=
    sign_const _ (Complex.continuous_re.comp hcY) hYre (by simp [hY0])
  have hDY : ∀ t, D t = E t * d * Y t := by
    intro t; simp only [hY]; rw [mul_div_cancel₀ _ (mul_ne_zero (E_ne t) hd0)]
  -- the endpoint
  have hend : (z 1).1 = (z 0).1 ∘ Equiv.swap i j := by
    obtain ⟨g', hg⟩ := (P_eq_iff _ _).1 hP
    have hfix : ∀ l, l ≠ i → l ≠ j → g' l = l := by
      intro l h1 h2
      have a1 := hz 1 l
      have a2 := hz 0 (g' l)
      rw [hg, Function.comp] at a1
      have : ζ (g' l) = ζ l := by
        by_contra hne
        have a3 := hsep _ _ hne
        have a4 : ζ (g' l) - ζ l = ((z 0).1 (g' l) - ζ l) - ((z 0).1 (g' l) - ζ (g' l)) := by ring
        rw [a4] at a3
        linarith [norm_sub_le ((z 0).1 (g' l) - ζ l) ((z 0).1 (g' l) - ζ (g' l))]
      rcases hζi _ _ this with h | h | h
      · exact h
      · exact absurd h.2 h2
      · exact absurd h.2 h1
    have hpair : ∀ l, (l = i ∨ l = j) → g' l = i ∨ g' l = j := by
      intro l hl
      by_contra hcon
      push Not at hcon
      have := g'.injective (hfix _ hcon.1 hcon.2)
      rw [this] at hcon
      rcases hl with h | h
      · exact hcon.1 h
      · exact hcon.2 h
    have hne : g' i ≠ i := by
      intro h
      have h2 : g' j = j := by
        rcases hpair _ (Or.inr rfl) with h3 | h3
        · exact absurd (g'.injective (h3.trans h.symm)) hkk.symm
        · exact h3
      have h3 : D 1 = d := by simp only [hDdef, hd, hg, Function.comp, h, h2]
      have h4 : Y 1 = -1 := by
        simp only [hY, h3]
        simp [E_one, hd0]
      have := hYpos 1
      rw [h4] at this; simp at this; linarith
    have h1 : g' i = j := (hpair _ (Or.inl rfl)).resolve_left hne
    have h2 : g' j = i := by
      rcases hpair _ (Or.inr rfl) with h3 | h3
      · exact h3
      · exact absurd (g'.injective (h3.trans h1.symm)) hkk.symm
    rw [hg]
    funext l
    by_cases e1 : l = i
    · subst e1; simp [h1]
    by_cases e2 : l = j
    · subst e2; simp [h2]
    simp [hfix l e1 e2, Equiv.swap_apply_of_ne_of_ne e1 e2]
  have hdn : ‖d‖ ≤ 2 * η := by
    have e : d = ((z 0).1 j - ζ j) - ((z 0).1 i - ζ i) := by
      rw [hζ]; simp only [hd, hDdef]; ring
    rw [e]
    linarith [norm_sub_le ((z 0).1 j - ζ j) ((z 0).1 i - ζ i), hz 0 j, hz 0 i]
  have hmid : ‖((z 0).1 i + (z 0).1 j) / 2 - ζ j‖ ≤ η := by
    have e : ((z 0).1 i + (z 0).1 j) / 2 - ζ j =
        (((z 0).1 j - ζ j) + ((z 0).1 i - ζ i)) / 2 := by
      rw [hζ]; ring
    rw [e, norm_div]
    have := norm_add_le ((z 0).1 j - ζ j) ((z 0).1 i - ζ i)
    simp only [Complex.norm_ofNat]
    linarith [hz 0 j, hz 0 i]
  refine ⟨hend, ?_, ?_⟩
  · intro l h1 h2
    have h3 : ζ l ≠ ζ j := by
      intro h; rcases hζi _ _ h with h | h | h
      · exact h2 h
      · exact h1 h.1
      · exact h2 h.1
    have h4 := hsep _ _ h3
    have h5 : ζ l - ζ j = ((z 0).1 l - ((z 0).1 i + (z 0).1 j) / 2) +
        ((((z 0).1 i + (z 0).1 j) / 2 - ζ j) - ((z 0).1 l - ζ l)) := by ring
    rw [h5] at h4
    have h6 := norm_add_le ((z 0).1 l - ((z 0).1 i + (z 0).1 j) / 2)
      ((((z 0).1 i + (z 0).1 j) / 2 - ζ j) - ((z 0).1 l - ζ l))
    have h7 := norm_sub_le (((z 0).1 i + (z 0).1 j) / 2 - ζ j) ((z 0).1 l - ζ l)
    have h8 : ‖(z 0).1 i - (z 0).1 j‖ = ‖d‖ := by rw [norm_sub_rev]
    rw [h8]
    linarith [hz 0 l]
  intro Cp Tp hC hT
  -- the homotopy
  set T : I → Fin m → ℂ := fun t => roundTwist (z 0).1 i j t with hTdef
  have hTz : ∀ t l, ‖T t l - ζ l‖ ≤ 3 * η := by
    intro t l
    have hU2 : ‖E t * (((z 0).1 j - (z 0).1 i) / 2)‖ ≤ 2 * η := by
      rw [norm_mul, E_norm, one_mul, norm_div]; simp only [Complex.norm_ofNat]
      change ‖d‖ / 2 ≤ _; linarith [norm_nonneg d]
    by_cases h1 : l = i
    · subst h1
      simp only [hTdef]
      rw [rT_left, hζ, sub_right_comm]
      exact (norm_sub_le _ _).trans (by linarith)
    by_cases h2 : l = j
    · subst h2
      simp only [hTdef]
      rw [rT_right _ hkk, add_sub_right_comm]
      exact (norm_add_le _ _).trans (by linarith)
    · simp only [hTdef]
      rw [rT_other _ _ _ _ _ h1 h2]
      linarith [hz 0 l]
  set G : I × I → Fin m → ℂ := fun q l =>
    (1 - ((q.1 : ℝ) : ℂ)) * (z q.2).1 l + ((q.1 : ℝ) : ℂ) * T q.2 l with hG
  have hGz : ∀ q l, ‖G q l - ζ l‖ ≤ 3 * η := by
    rintro ⟨s, t⟩ l
    have e : G (s, t) l - ζ l = ((1 - (s : ℝ) : ℝ) : ℂ) * ((z t).1 l - ζ l) +
        ((s : ℝ) : ℂ) * (T t l - ζ l) := by simp only [hG]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg s.2.1,
      Real.norm_of_nonneg (by linarith [s.2.2] : (0 : ℝ) ≤ 1 - s)]
    nlinarith [hz t l, hTz t l, s.2.1, s.2.2, norm_nonneg ((z t).1 l - ζ l),
      mul_le_mul_of_nonneg_left (hTz t l) s.2.1,
      mul_le_mul_of_nonneg_left (hz t l).le (by linarith [s.2.2] : (0 : ℝ) ≤ 1 - s)]
  have hGpair : ∀ q, G q j ≠ G q i := by
    rintro ⟨s, t⟩ h
    have e : G (s, t) j - G (s, t) i = E t * d *
        (((1 - (s : ℝ) : ℝ) : ℂ) * Y t + ((s : ℝ) : ℂ)) := by
      have h1 : E t * d * (((1 - (s : ℝ) : ℝ) : ℂ) * Y t + ((s : ℝ) : ℂ)) =
          ((1 - (s : ℝ) : ℝ) : ℂ) * (E t * d * Y t) + ((s : ℝ) : ℂ) * (E t * d) := by ring
      rw [h1, ← hDY]
      simp only [hG, hTdef]
      rw [rT_left, rT_right _ hkk]
      simp only [hd, hDdef]; push_cast; ring
    rw [h, sub_self] at e
    have h2 := (mul_eq_zero.1 e.symm).resolve_left (mul_ne_zero (E_ne t) hd0)
    have h3 := congrArg Complex.re h2
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at h3
    have h5 := hYpos t
    have h6 := s.2.1
    have h7 := s.2.2
    rcases eq_or_lt_of_le h6 with h8 | h8
    · rw [← h8] at h3; simp at h3; linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 h7) h5.le]
  have hGinj : ∀ q, Function.Injective (G q) := by
    intro q a b hab
    by_contra hne
    by_cases h : ζ a = ζ b
    · rcases hζi a b h with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne h1
      · exact hGpair q hab.symm
      · exact hGpair q hab
    · have a1 := hsep _ _ h
      have a2 : ζ a - ζ b = (G q b - ζ b) - (G q a - ζ a) := by rw [hab]; ring
      rw [a2] at a1
      linarith [norm_sub_le (G q b - ζ b) (G q a - ζ a), hGz q a, hGz q b]
  have hcT : Continuous fun q : I × I => T q.2 :=
    (rT_cont (z 0).1 hkk).comp (continuous_subtype_val.comp continuous_snd)
  have hcG : Continuous G := by
    refine continuous_pi fun l => ?_
    have h1 : Continuous fun q : I × I => (z q.2).1 l := (hcz l).comp continuous_snd
    have h2 : Continuous fun q : I × I => T q.2 l := (continuous_apply l).comp hcT
    have h3 : Continuous fun q : I × I => ((q.1 : ℝ) : ℂ) := by fun_prop
    exact ((continuous_const.sub h3).mul h1).add (h3.mul h2)
  have hT0 : T 0 = (z 0).1 := by simp only [hTdef]; exact rT_zero _ hkk
  have hT1 : T 1 = (z 1).1 := by simp only [hTdef]; rw [hend]; exact rT_one _ hkk
  refine ⟨⟨⟨⟨fun q => ⟦⟨G q, hGinj q⟩⟧, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · exact continuous_quotient_mk'.comp (hcG.subtype_mk _)
  · intro t
    show (⟦⟨G (0, t), _⟩⟧ : UConf m) = Cp t
    rw [hC]; congr 1; apply Subtype.ext; funext l; simp [hG]
  · intro t
    show (⟦⟨G (1, t), _⟩⟧ : UConf m) = Tp t
    obtain ⟨h, h'⟩ := hT t
    rw [h']; congr 1; apply Subtype.ext; funext l; simp [hG, hTdef]
  · intro s t ht
    show (⟦⟨G (s, t), _⟩⟧ : UConf m) = Cp t
    rw [hC]; congr 1; apply Subtype.ext; funext l
    rcases ht with rfl | ht
    · simp only [hG, hT0]; ring
    · rw [Set.mem_singleton_iff] at ht; subst ht
      simp only [hG, hT1]; ring

noncomputable def F₁ (a b : Fin m) (ξ ν : ℂ) (y : Fin m → ℂ) : ℂ :=
  ((ξ - y a) * (ξ - y b) * (L a b ξ y - ν) ^ 2 - 4) / Q a b ξ y

lemma alg₁ (a b : Fin m) (hab : a ≠ b) (ξ ν : ℂ) (y : Fin m → ℂ)
    (h : ∀ j ∈ S a b, ξ - y j ≠ 0) (w : ℂ) (h0 : (P y).eval ξ = w)
    (h1 : (derivative (P y)).eval ξ = w * ν) : (y b - y a) ^ 2 = w * F₁ a b ξ ν y := by
  have hQ : Q a b ξ y ≠ 0 := Finset.prod_ne_zero_iff.2 h
  rw [P_split a b hab, eval_mul, eval_W] at h0
  rw [P_split a b hab, derivative_mul, eval_add, eval_mul, eval_mul, eval_W,
    eval_dW a b ξ y h] at h1
  simp only [derivative_mul, eval_mul, eval_add, eval_sub, eval_X, eval_C, derivative_sub,
    derivative_X, derivative_C, sub_zero, eval_one, mul_one, one_mul] at h0 h1
  set q := Q a b ξ y
  set l := L a b ξ y with hl
  have h2 : y a + y b - 2 * ξ = (ξ - y a) * (ξ - y b) * (l - ν) := by
    apply mul_right_cancel₀ hQ
    rw [← h0] at h1
    linear_combination -h1
  rw [F₁, ← hl, mul_div_assoc', eq_div_iff hQ, ← h0]
  have : (y b - y a) ^ 2 = (y a + y b - 2 * ξ) ^ 2 - 4 * ((ξ - y a) * (ξ - y b)) := by ring
  rw [this, h2]; ring

lemma exists_eta₁ (a b : Fin m) (ξ ν : ℂ) (ζ : Fin m → ℂ) (ha : ζ a = ξ)
    (hne : ∀ j ∈ S a b, ξ - ζ j ≠ 0) (η₀ : ℝ) (hη₀ : 0 < η₀) :
    ∃ η > 0, η ≤ η₀ ∧ (∀ i j, ζ i ≠ ζ j → 8 * η ≤ ‖ζ i - ζ j‖) ∧
      ∀ y : Fin m → ℂ, (∀ j, ‖y j - ζ j‖ < η) →
        (∀ j ∈ S a b, ξ - y j ≠ 0) ∧ ‖F₁ a b ξ ν y / (-4 / Q a b ξ ζ) - 1‖ < 1 / 3 := by
  have hQ : Q a b ξ ζ ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  have hκ : (-4 / Q a b ξ ζ) ≠ 0 := div_ne_zero (by norm_num) hQ
  have cQ : ContinuousAt (Q a b ξ) ζ := by
    have : Continuous (Q a b ξ) := by unfold Q; fun_prop
    exact this.continuousAt
  have cL : ContinuousAt (L a b ξ) ζ := by
    unfold L
    refine tendsto_finsetSum _ fun j hj => ?_
    exact ContinuousAt.inv₀ (continuous_const.sub (continuous_apply j)).continuousAt (hne j hj)
  have cF : ContinuousAt (F₁ a b ξ ν) ζ := by
    unfold F₁
    refine ContinuousAt.div ?_ cQ hQ
    exact (((by fun_prop : ContinuousAt (fun y : Fin m → ℂ => (ξ - y a) * (ξ - y b)) ζ).mul
      ((cL.sub continuousAt_const).pow 2)).sub continuousAt_const)
  have F0 : F₁ a b ξ ν ζ = -4 / Q a b ξ ζ := by simp [F₁, ha]
  have e1 : ∀ᶠ y in 𝓝 ζ, ∀ j ∈ S a b, ξ - y j ≠ 0 := by
    filter_upwards [cQ.eventually_ne hQ] with y hy
    exact Finset.prod_ne_zero_iff.1 hy
  have e2 : ∀ᶠ y in 𝓝 ζ, ‖F₁ a b ξ ν y / (-4 / Q a b ξ ζ) - 1‖ < 1 / 3 := by
    have : ContinuousAt (fun y => ‖F₁ a b ξ ν y / (-4 / Q a b ξ ζ) - 1‖) ζ :=
      ((cF.div_const _).sub continuousAt_const).norm
    refine this.eventually_lt continuousAt_const ?_
    simp only [F0, div_self hκ]; norm_num
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  have t1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i j, ζ i ≠ ζ j → 8 * η ≤ ‖ζ i - ζ j‖ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases h : ζ i = ζ j
    · simp [h]
    · have h1 : (0 : ℝ) < ‖ζ i - ζ j‖ / 8 := by
        have := norm_pos_iff.2 (sub_ne_zero.2 h); positivity
      filter_upwards [Ioo_mem_nhdsGT h1] with η hη _
      linarith [hη.2]
  obtain ⟨η, h1, h3⟩ := (t1.and (Ioo_mem_nhdsGT (lt_min hδ hη₀))).exists
  refine ⟨η, h3.1, (h3.2.trans_le (min_le_right _ _)).le, h1, fun y hy => ?_⟩
  have hd : dist y ζ < δ := by
    refine lt_of_le_of_lt ?_ (h3.2.trans_le (min_le_left _ _))
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg h3.1.le]
    exact fun j => (hy j).le
  exact hball hd

lemma lift_gen (γ : C(I, UConf m)) (e : Conf m) (he : γ 0 = ⟦e⟧) :
    ∃ z : C(I, Conf m), z 0 = e ∧ ∀ t, γ t = ⟦z t⟧ :=
  ⟨(covering m).liftPath γ e he, (covering m).liftPath_zero γ e he,
    fun t => (congrFun ((covering m).liftPath_lifts γ e he) t).symm⟩

/-- lift of a conjugate `α β α⁻¹` -/
lemma conj_lift {Z : Type*} [TopologicalSpace Z] (r : C(Z, UConf m)) {c q : Z} (α : Path c q)
    (β : Path q q) {w u : Conf m} (A : Path w u) (hA : ∀ t, r (α t) = ⟦A t⟧)
    (s : Equiv.Perm (Fin m)) (B : Path u (actP s u)) (hB : ∀ t, r (β t) = ⟦B t⟧) :
    ∃ Λ : Path w (actP s w), ∀ t, r (((α.trans β).trans α.symm) t) = ⟦Λ t⟧ := by
  refine ⟨(A.trans B).trans (A.map (actP_cont s)).symm, fun t => ?_⟩
  simp only [Path.trans_apply]
  split_ifs
  · exact hA _
  · exact hB _
  · exact (hA _).trans (mk_actP s _).symm

end round

noncomputable def dirP (v : Fin n → ℂ) : ℂ[X] := ∑ i : Fin n, C (v i) * X ^ (i : ℕ)

lemma aline_f (b v : Fin n → ℂ) (p c : ℂ) :
    f (aline b v c) = f (aline b v p) + C (c - p) * dirP v := by
  simp only [f, dirP, aline, add_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_add, map_mul, map_sub]; ring

lemma dirP_eval (v : Fin n → ℂ) (x : ℂ) : (dirP v).eval x = ∑ l : Fin n, v l * x ^ (l : ℕ) := by
  simp [dirP, eval_finsetSum]

lemma aline_cont (b v : Fin n → ℂ) : Continuous (aline b v) := by unfold aline; fun_prop

theorem partB_strong {R : C(Compl n, UConf (n + 1))}
    (hR : ∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1)
    (b v : Fin n → ℂ) (p : ℂ) (ζ : Fin (n + 1) → ℂ) (i₀ j₀ : Fin (n + 1)) (hij : i₀ ≠ j₀)
    (hζij : ζ i₀ = ζ j₀) (hPζ : f (aline b v p) = P ζ)
    (hζi : ∀ l l', ζ l = ζ l' → l = l' ∨ (l = i₀ ∧ l' = j₀) ∨ (l = j₀ ∧ l' = i₀))
    (hV : ∑ l : Fin n, v l * ζ i₀ ^ (l : ℕ) ≠ 0) (η₀ : ℝ) (hη₀ : 0 < η₀) :
    ∃ ε > 0, ∀ q : ℂ, 0 < ‖q - p‖ → ‖q - p‖ < ε →
    ∃ (hq : q ∉ APunct b v) (κ : Path (⟨q, hq⟩ : {c : ℂ // c ∉ APunct b v}) ⟨q, hq⟩),
      (∀ t, (κ t : ℂ) = circ p q t) ∧
      ∀ (c₀ : {c : ℂ // c ∉ APunct b v}) (δ : Path c₀ ⟨q, hq⟩) (w : Conf (n + 1)),
        R (aincl b v c₀) = ⟦w⟧ →
        ∃ (i j : Fin (n + 1)) (z : C(I, Conf (n + 1))) (hz : R (aincl b v ⟨q, hq⟩) = ⟦z 1⟧)
          (τ : Path (⟦z 1⟧ : UConf (n + 1)) ⟦z 1⟧),
          i ≠ j ∧ z 0 = w ∧ (∀ t, R (aincl b v (δ t)) = ⟦z t⟧) ∧
          (∀ l, l ≠ i → l ≠ j →
            ‖(z 1).1 i - (z 1).1 j‖ < ‖(z 1).1 l - ((z 1).1 i + (z 1).1 j) / 2‖) ∧
          (∀ t : I, ∃ h, τ t = ⟦⟨roundTwist (z 1).1 i j t, h⟩⟧) ∧
          FundamentalGroup.mapOfEq R hz
              (FundamentalGroup.map (aincl b v) ⟨q, hq⟩ (FundamentalGroup.fromPath ⟦κ⟧)) =
            FundamentalGroup.fromPath ⟦τ⟧ ∧
          (∃ z' : C(I, Conf (n + 1)), z' 0 = w ∧
            (∀ t, R (aincl b v (((δ.trans κ).trans δ.symm) t)) = ⟦z' t⟧) ∧
            (z' 1).1 = w.1 ∘ Equiv.swap i j) ∧
          ∃ e : Equiv.Perm (Fin (n + 1)), e i₀ = i ∧ e j₀ = j ∧
            ∀ l, ‖(z 1).1 (e l) - ζ l‖ < η₀ := by
  set ξ := ζ i₀ with hξ
  rw [← dirP_eval] at hV
  set ν := (derivative (dirP v)).eval ξ / (dirP v).eval ξ with hν
  have hne : ∀ l ∈ S i₀ j₀, ξ - ζ l ≠ 0 := by
    intro l hl h0
    have := mem_S.1 hl
    rcases hζi i₀ l (sub_eq_zero.1 h0) with h | h | h
    · exact this.2 h.symm
    · exact this.1 h.2
    · exact hij h.1
  have hQ : Q i₀ j₀ ξ ζ ≠ 0 := Finset.prod_ne_zero_iff.2 hne
  have hκ0 : (-4 / Q i₀ j₀ ξ ζ) ≠ 0 := div_ne_zero (by norm_num) hQ
  obtain ⟨η, hη, hηη, hsep, hctl⟩ := exists_eta₁ i₀ j₀ ξ ν ζ rfl hne η₀ hη₀
  set V : Set (Fin (n + 1) → ℂ) :=
    ⋃ e : Equiv.Perm (Fin (n + 1)), ⋂ j, {z | ‖z (e j) - ζ j‖ < η} with hVdef
  have hVo : IsOpen V := isOpen_iUnion fun e => isOpen_iInter_of_finite fun j =>
    isOpen_lt (by fun_prop) continuous_const
  have hcl := close_roots (aline b v p) V hVo (by
    intro z hz
    obtain ⟨e, he⟩ := (P_eq_iff _ _).1 (hPζ.symm.trans hz)
    refine Set.mem_iUnion.2 ⟨e.symm, Set.mem_iInter.2 fun j => ?_⟩
    simp [he, hη])
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (((aline_cont b v).tendsto p).eventually hcl)
  -- algebra of the pair
  have halg : ∀ (c : ℂ) (y : Fin (n + 1) → ℂ), P y = f (aline b v c) →
      (∀ j, ‖y j - ζ j‖ < η) →
      (y j₀ - y i₀) ^ 2 = (c - p) * (dirP v).eval ξ * F₁ i₀ j₀ ξ ν y := by
    intro c y hy hyη
    have hy' : P y = P ζ + C (c - p) * dirP v := by rw [hy, aline_f b v p c, hPζ]
    have z1 : (P ζ).eval ξ = 0 := (P_eval_eq_zero ζ _).2 ⟨i₀, rfl⟩
    have z2 : (derivative (P ζ)).eval ξ = 0 := by
      rw [P_split i₀ j₀ hij, ← hζij]
      simp only [derivative_mul, eval_mul, eval_add, eval_sub, eval_X, eval_C, sub_self]
      ring
    refine alg₁ i₀ j₀ hij ξ ν y (hctl y hyη).1 _ ?_ ?_
    · rw [hy', eval_add, z1, eval_mul, eval_C, zero_add]
    · rw [hy', derivative_add, eval_add, z2, derivative_C_mul, eval_mul, eval_C, zero_add, hν]
      field_simp
  have hout : ∀ c, 0 < ‖c - p‖ → ‖c - p‖ < ε → c ∉ APunct b v := by
    intro c h1 h2 h3
    obtain ⟨y, hy⟩ := exists_P (aline b v c)
    refine (mem_Disc_iff _ _ hy).1 h3 ?_
    obtain ⟨e, he⟩ := Set.mem_iUnion.1 (hball (by rwa [dist_eq_norm]) y hy)
    have he' : ∀ j, ‖(y ∘ e) j - ζ j‖ < η := fun j => Set.mem_iInter.1 he j
    have h4 := halg c (y ∘ e) (by rw [P_comp, hy]) he'
    have h5 : F₁ i₀ j₀ ξ ν (y ∘ e) ≠ 0 := by
      intro h0
      have := (hctl _ he').2
      rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this
      norm_num at this
    have h6 : (y ∘ e) j₀ ≠ (y ∘ e) i₀ := by
      intro h0
      rw [h0, sub_self, zero_pow two_ne_zero] at h4
      exact mul_ne_zero (mul_ne_zero (norm_pos_iff.1 h1) hV) h5 h4.symm
    have h7 : Function.Injective (y ∘ e) := by
      intro l l' hl
      have h8 : ζ l = ζ l' := by
        by_contra hcon
        have a1 := hsep _ _ hcon
        have a2 : ζ l - ζ l' = ((y ∘ e) l' - ζ l') - ((y ∘ e) l - ζ l) := by rw [hl]; ring
        rw [a2] at a1
        linarith [norm_sub_le ((y ∘ e) l' - ζ l') ((y ∘ e) l - ζ l), he' l, he' l']
      rcases hζi _ _ h8 with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact absurd hl.symm h6
      · exact absurd hl h6
    intro l l' hl
    have := h7 (a₁ := e.symm l) (a₂ := e.symm l') (by simpa using hl)
    exact e.symm.injective this
  refine ⟨ε, hε, fun q hq0 hqε => ⟨hout q hq0 hqε, ?_⟩⟩
  have hcn : ∀ t : I, ‖circ p q t - p‖ = ‖q - p‖ := by
    intro t
    have e1 : circ p q t = p + (q - p) * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) := rfl
    have : (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e1, add_sub_cancel_left, norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one]
  let κ : Path (⟨q, hout q hq0 hqε⟩ : {c : ℂ // c ∉ APunct b v}) ⟨q, hout q hq0 hqε⟩ :=
    { toFun := fun t => ⟨circ p q t, hout _ (by rw [hcn]; exact hq0) (by rw [hcn]; exact hqε)⟩
      continuous_toFun := (circ p q).continuous.subtype_mk _
      source' := Subtype.ext (circ p q).source
      target' := Subtype.ext (circ p q).target }
  have hκv : ∀ t : I, (κ t : ℂ) =
      p + (q - p) * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) := fun t => rfl
  refine ⟨κ, fun t => rfl, fun c₀ δ w hw => ?_⟩
  let r : C({c : ℂ // c ∉ APunct b v}, UConf (n + 1)) := R.comp (aincl b v)
  obtain ⟨z, hz0, hzR⟩ := lift_gen (r.comp (δ : C(I, {c : ℂ // c ∉ APunct b v}))) w (by
    show r (δ 0) = _
    rw [δ.source]; exact hw)
  have hz1 : R (aincl b v ⟨q, hout q hq0 hqε⟩) = ⟦z 1⟧ := by
    have := hzR 1
    change r (δ 1) = _ at this
    rwa [δ.target] at this
  obtain ⟨y, hy0, hyR⟩ := lift_gen (r.comp (κ : C(I, {c : ℂ // c ∉ APunct b v}))) (z 1) (by
    show r (κ 0) = _
    rw [κ.source]; exact hz1)
  have hyP : ∀ t, P (y t).1 = f (aline b v (κ t)) := fun t => ((hR _ _).1 (hyR t)).symm
  have hyV : ∀ t, ∃ e : Equiv.Perm (Fin (n + 1)), ∀ j, ‖(y t).1 (e j) - ζ j‖ < η := by
    intro t
    have hd : dist (κ t : ℂ) p < ε := by rw [dist_eq_norm]; exact (hcn t).trans_lt hqε
    obtain ⟨e, he⟩ := Set.mem_iUnion.1 (hball hd (y t).1 (hyP t).symm)
    exact ⟨e, fun j => Set.mem_iInter.1 he j⟩
  obtain ⟨e, he⟩ := hyV 0
  have hlab := label_const y ζ η hsep hyV e he
  have es : ∀ l l', e.symm l = l' → l = e l' := fun l l' h => by rw [← h]; simp
  have hij' : e i₀ ≠ e j₀ := fun h => hij (e.injective h)
  obtain ⟨hend, hfar, hhom⟩ := local_round (e i₀) (e j₀) hij' y
    (by rw [hyP, hyP, κ.source, κ.target]) ((q - p) * (dirP v).eval ξ) (-4 / Q i₀ j₀ ξ ζ) hκ0
    (fun t => F₁ i₀ j₀ ξ ν ((y t).1 ∘ e)) (fun t => (hctl _ (hlab t)).2)
    (fun t => by
      have := halg (κ t) ((y t).1 ∘ e) (by rw [P_comp, hyP]) (hlab t)
      simp only [Function.comp] at this ⊢
      rw [this, hκv]; ring)
    (ζ ∘ e.symm) (by simpa using hζij)
    (fun a a' h => by
      rcases hζi _ _ h with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (e.symm.injective h)
      · exact Or.inr (Or.inl ⟨es _ _ h, es _ _ h'⟩)
      · exact Or.inr (Or.inr ⟨es _ _ h, es _ _ h'⟩))
    η hη (fun a a' h => hsep _ _ h)
    (fun t l => by
      have := hlab t (e.symm l)
      rwa [Equiv.apply_symm_apply] at this)
  rw [hy0] at hend hfar hhom
  obtain ⟨τ, hτ⟩ := round_path (z 1) hij' hfar
  refine ⟨e i₀, e j₀, z, hz1, τ, hij', hz0, hzR, hfar, fun t => ⟨_, hτ t⟩, ?_, ?_,
    e, rfl, rfl, fun l => by rw [← hy0]; exact (he l).trans_le hηη⟩
  · rw [FundamentalGroup.mapOfEq_apply]
    refine Quotient.sound (hhom _ τ (fun t => ?_) fun t => ⟨_, hτ t⟩)
    exact hyR t
  · let A : Path w (z 1) := ⟨z, hz0, rfl⟩
    let B : Path (z 1) (actP (Equiv.swap (e i₀) (e j₀)) (z 1)) := ⟨y, hy0, Subtype.ext hend⟩
    obtain ⟨Λ, hΛ⟩ := conj_lift r δ κ A (fun t => hzR t) _ B (fun t => hyR t)
    exact ⟨Λ, Λ.source, hΛ, congrArg Subtype.val Λ.target⟩

theorem partB {R : C(Compl n, UConf (n + 1))}
    (hR : ∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1) : LineClaim R := by
  rintro b v p ⟨ζ, i₀, j₀, hij, hζij, hPζ, hζi, hV⟩
  obtain ⟨ε, hε, h⟩ := partB_strong hR b v p ζ i₀ j₀ hij hζij hPζ hζi hV 1 one_pos
  refine ⟨ε, hε, fun q h1 h2 => ?_⟩
  obtain ⟨hq, κ, hκ, h3⟩ := h q h1 h2
  refine ⟨hq, κ, hκ, fun c₀ δ w hw => ?_⟩
  obtain ⟨i, j, z, hz, τ, a1, a2, a3, a4, a5, a6, a7, -⟩ := h3 c₀ δ w hw
  exact ⟨i, j, z, hz, τ, a1, a2, a3, a4, a5, a6, a7⟩

lemma line_eq_aline [NeZero n] (b : Fin n → ℂ) (c : ℂ) :
    line b c = aline (Function.update b 0 0) (Pi.single 0 1) c := by
  funext i
  by_cases h : i = 0
  · subst h; simp [line, aline]
  · simp [line, aline, h]

theorem partB' (n : ℕ) [NeZero n] : ConstantLineClaim n := by
  classical
  refine fun b => ⟨line_eq_aline b, fun hcard p hp => ?_⟩
  set G := f b with hG
  have hGd : G.natDegree = n + 1 := f_natDegree b
  have hd1 : (derivative G).natDegree = n := by rw [natDegree_derivative, hGd]; rfl
  have hdne : derivative G ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hd1; exact NeZero.ne n hd1.symm
  have hadd : ∀ c : ℂ, G + C c ≠ 0 := by
    intro c h
    have h2 : G = C (-c) := by rw [C_neg]; exact eq_neg_of_add_eq_zero_left h
    rw [h2] at hGd; simp at hGd
  have hiff : ∀ c x, (X - C x) ^ 2 ∣ f (line b c) ↔
      b 0 - G.eval x = c ∧ (derivative G).eval x = 0 := by
    intro c x
    rw [line_f, ← hG, sq_dvd_iff _ (hadd _)]
    simp only [eval_add, eval_C, derivative_add, derivative_C, add_zero]
    refine and_congr_left fun _ => ?_
    constructor <;> intro h <;> linear_combination -h
  set T := (derivative G).roots.toFinset with hT
  have himg : Punct b = ((T.image fun x => b 0 - G.eval x : Finset ℂ) : Set ℂ) := by
    ext c
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, hT, Multiset.mem_toFinset,
      mem_roots hdne, IsRoot.def]
    show (∃ x, (X - C x) ^ 2 ∣ f (line b c)) ↔ _
    exact exists_congr fun x => (hiff c x).trans and_comm
  rw [himg, Set.ncard_coe_finset] at hcard
  have h1 : T.card ≤ (derivative G).roots.card := Multiset.toFinset_card_le _
  have h2 : (derivative G).roots.card ≤ n := (card_roots' _).trans hd1.le
  have h3 : (T.image fun x => b 0 - G.eval x).card ≤ T.card := Finset.card_image_le
  have hinj : Set.InjOn (fun x => b 0 - G.eval x) (T : Set ℂ) :=
    Finset.card_image_iff.1 (le_antisymm h3 (by omega))
  have hnd : (derivative G).roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.1 (by rw [← hT]; omega)
  have hG2 : ∀ x, (derivative G).eval x = 0 → (derivative (derivative G)).eval x ≠ 0 := by
    intro x hx hx2
    have := (one_lt_rootMultiplicity_iff_isRoot hdne).2 ⟨hx, hx2⟩
    rw [← count_roots] at this
    exact absurd (Multiset.nodup_iff_count_le_one.1 hnd x) (not_le.2 this)
  obtain ⟨ζ, hζ⟩ := exists_P (line b p)
  have hni : ¬ Function.Injective ζ := (mem_Disc_iff _ _ hζ).1 hp
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨i, j, he, hij⟩ := hni
  have hdbl : ∀ l l', l ≠ l' → ζ l = ζ l' →
      b 0 - G.eval (ζ l) = p ∧ (derivative G).eval (ζ l) = 0 := by
    intro l l' hl hl'
    rw [← hiff, hζ, P_split l l' hl, ← hl', ← pow_two]; exact dvd_mul_right _ _
  have hsame : ∀ l l', l ≠ l' → ζ l = ζ l' → ζ l = ζ i := by
    intro l l' hl hl'
    have a1 := hdbl l l' hl hl'
    have a2 := hdbl i j hij he
    refine hinj ?_ ?_ (a1.1.trans a2.1.symm)
    · rw [Finset.mem_coe, hT, Multiset.mem_toFinset, mem_roots hdne]; exact a1.2
    · rw [Finset.mem_coe, hT, Multiset.mem_toFinset, mem_roots hdne]; exact a2.2
  have hQ : Q i j (ζ i) ζ ≠ 0 := by
    have hdd := Q_dd i j hij (ζ i) ζ rfl he.symm
    intro h0
    refine hG2 (ζ i) (hdbl i j hij he).2 ?_
    have : derivative (derivative (P ζ)) = derivative (derivative G) := by
      rw [← hζ, line_f, ← hG]; simp
    rw [← this, hdd, h0, mul_zero]
  have h5 : ∀ l, ζ l = ζ i → l = i ∨ l = j := by
    intro l hl
    by_contra hcon
    push Not at hcon
    exact Finset.prod_ne_zero_iff.1 hQ l (mem_S.2 ⟨hcon.2, hcon.1⟩) (by rw [hl, sub_self])
  refine ⟨ζ, i, j, hij, he, by rw [← line_eq_aline]; exact hζ, fun l l' hl => ?_, ?_⟩
  · by_cases hll : l = l'
    · exact Or.inl hll
    right
    have h6 := hsame l l' hll hl
    rcases h5 l h6 with rfl | rfl <;> rcases h5 l' (hl.symm.trans h6) with rfl | rfl
    · exact absurd rfl hll
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hll
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro l _ hl; simp [hl]
    · simp

/-! ### C: generation of the fundamental group of the punctured line -/

section generation
open CategoryTheory
variable {Y : Type*} [TopologicalSpace Y]

/-- the class of a path, as an arrow of the fundamental groupoid -/
def cl {x y : Y} (p : Path x y) : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y :=
  (⟦p⟧ : Path.Homotopic.Quotient x y)

lemma cl_trans {x y z : Y} (p : Path x y) (q : Path y z) : cl (p.trans q) = cl p ≫ cl q := rfl
lemma cl_symm {x y : Y} (p : Path x y) : cl p.symm = Groupoid.inv (cl p) := rfl
lemma cl_refl (x : Y) : cl (Path.refl x) = 𝟙 _ := rfl
lemma cl_eq {x y : Y} {p q : Path x y} (h : p.Homotopic q) : cl p = cl q := Quotient.sound h

/-- Induction along a path, over an open cover. -/
lemma good_ind {ι : Type*} {x₀ : Y}
    (Good : ∀ x : Y, (FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x) → Prop)
    (W : ι → Set Y) (hW : ∀ i, IsOpen (W i))
    (hstep : ∀ i x y (p : Path x y), (∀ t, p t ∈ W i) → ∀ η, Good x η → Good y (η ≫ cl p))
    {a b : Y} (l : Path a b) (hcov : ∀ t, ∃ i, l t ∈ W i) (η : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk a)
    (hη : Good a η) : Good b (η ≫ cl l) := by
  have red : ∀ (a' b' : Y) (ha : a' = a) (hb : b' = b),
      (∀ η : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk a', Good a' η →
        Good b' (η ≫ cl (l.cast ha hb))) → Good b (η ≫ cl l) := by
    intro a' b' ha hb h
    subst ha; subst hb
    exact h η hη
  refine red (l 0) (l 1) l.source l.target fun η hη => ?_
  rw [← Path.subpath_zero_one]
  set T : Set I := {t | Good (l t) (η ≫ cl (l.subpath 0 t))} with hT
  have hloc : ∀ t : I, ∃ J ∈ 𝓝 t, ∀ s ∈ J, ∀ s' ∈ J, s ∈ T → s' ∈ T := by
    intro t
    obtain ⟨i, hi⟩ := hcov t
    have h1 : l ⁻¹' (W i) ∈ 𝓝 t := ((hW i).preimage l.continuous).mem_nhds hi
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨Metric.ball t ε, Metric.ball_mem_nhds _ hε, fun s hs s' hs' hsT => ?_⟩
    have h2 : ∀ u, l.subpath s s' u ∈ W i := by
      intro u
      have h3 : l.subpath s s' u ∈ Set.range (l.subpath s s') := ⟨u, rfl⟩
      rw [Path.range_subpath] at h3
      obtain ⟨v, hv, hv'⟩ := h3
      rw [← hv']
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs hs' ⊢
      rcases Set.mem_uIcc.1 hv with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · have h4' : (s : ℝ) ≤ v := h4
        have h5' : (v : ℝ) ≤ s' := h5
        constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
      · have h4' : (s' : ℝ) ≤ v := h4
        have h5' : (v : ℝ) ≤ s := h5
        constructor <;> linarith [hs.1, hs.2, hs'.1, hs'.2]
    have h3 := hstep i _ _ (l.subpath s s') h2 _ hsT
    rw [Category.assoc, ← cl_trans, cl_eq ⟨Path.Homotopy.subpathTransSubpath l 0 s s'⟩] at h3
    exact h3
  have ho : IsOpen T := isOpen_iff_mem_nhds.2 fun t ht => by
    obtain ⟨J, hJ, h⟩ := hloc t
    exact Filter.mem_of_superset hJ fun s hs => h t (mem_of_mem_nhds hJ) s hs ht
  have hc : IsClosed T := ⟨isOpen_iff_mem_nhds.2 fun t ht => by
    obtain ⟨J, hJ, h⟩ := hloc t
    exact Filter.mem_of_superset hJ fun s hs hsT => ht (h s hs t (mem_of_mem_nhds hJ) hsT)⟩
  have h0 : (0 : I) ∈ T := by
    show Good (l 0) (η ≫ cl (l.subpath 0 0))
    rw [Path.subpath_self, cl_refl, Category.comp_id]; exact hη
  have h1 : (1 : I) ∈ T := by
    rw [IsClopen.eq_univ ⟨hc, ho⟩ ⟨0, h0⟩]; trivial
  exact h1

/-- path connected, and paths inside are determined by their endpoints up to homotopy -/
def Nice (S : Set Y) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, ∃ p : Path x y, ∀ t, p t ∈ S) ∧
  ∀ (x y : Y) (p q : Path x y), (∀ t, p t ∈ S) → (∀ t, q t ∈ S) → p.Homotopic q

lemma mem_trans {S : Set Y} {x y z : Y} {p : Path x y} {q : Path y z} (hp : ∀ t, p t ∈ S)
    (hq : ∀ t, q t ∈ S) (t : I) : p.trans q t ∈ S := by
  rw [Path.trans_apply]; split_ifs
  · exact hp _
  · exact hq _

/-- Generation: `V` simply connected, "bridges" `N k` crossing from `Nm k` to `Np k`; every loop in the
union is a product of the loops which cross one bridge once, and their inverses. -/
lemma generation_path {ι : Type*} {x₀ : Y} (V : Set Y) (N Np Nm : ι → Set Y)
    (hV : IsOpen V) (hN : ∀ k, IsOpen (N k))
    (h0 : x₀ ∈ V)
    (nV : Nice V) (nN : ∀ k, Nice (N k))
    (hNN : ∀ k l, k ≠ l → N k ∩ N l ⊆ V)
    (hpm : ∀ k, N k ∩ V ⊆ Np k ∪ Nm k)
    (hpV : ∀ k, Np k ⊆ N k ∩ V) (hmV : ∀ k, Nm k ⊆ N k ∩ V)
    (nNp : ∀ k, Nice (Np k)) (nNm : ∀ k, Nice (Nm k))
    (a b : ι → Y) (ha : ∀ k, a k ∈ Nm k) (hb : ∀ k, b k ∈ Np k)
    (γ : ι → Path x₀ x₀) (u : ∀ k, Path x₀ (a k)) (v : ∀ k, Path (a k) (b k))
    (w : ∀ k, Path (b k) x₀) (hu : ∀ k t, u k t ∈ V) (hv : ∀ k t, v k t ∈ N k)
    (hw : ∀ k t, w k t ∈ V) (hγ : ∀ k, cl (γ k) = cl (u k) ≫ cl (v k) ≫ cl (w k))
    (l : Path x₀ x₀) (hcov : ∀ t, l t ∈ V ∨ ∃ k, l t ∈ N k) :
    (FundamentalGroup.fromPath ⟦l⟧ : FundamentalGroup Y x₀) ∈
      Subgroup.closure (Set.range fun k =>
        (FundamentalGroup.fromPath ⟦γ k⟧ : FundamentalGroup Y x₀)) := by
  set H := Subgroup.closure (Set.range fun k =>
    (FundamentalGroup.fromPath ⟦γ k⟧ : FundamentalGroup Y x₀)) with hH
  have hmul : ∀ h h' : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀,
      h ∈ H → h' ∈ H → h ≫ h' ∈ H := fun h h' hh hh' => H.mul_mem hh' hh
  have hinv : ∀ h : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x₀,
      h ∈ H → Groupoid.inv h ∈ H := fun h hh => H.inv_mem hh
  have hone : 𝟙 (FundamentalGroupoid.mk x₀) ∈ H := H.one_mem
  have hγH : ∀ k, cl (γ k) ∈ H := fun k => Subgroup.subset_closure ⟨k, rfl⟩
  -- the two forms
  let G1 : ∀ x : Y, (FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x) → Prop :=
    fun x η => ∃ h ∈ H, ∃ s : Path x₀ x, (∀ t, s t ∈ V) ∧ η = h ≫ cl s
  let G2 : ι → ∀ x : Y, (FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x) → Prop :=
    fun k x η => ∃ h ∈ H, ∃ (s : Path x₀ (b k)) (r : Path (b k) x), (∀ t, s t ∈ V) ∧
      (∀ t, r t ∈ N k) ∧ η = h ≫ cl s ≫ cl r
  have star : ∀ k x (s : Path x₀ (b k)) (r : Path (b k) x), (∀ t, s t ∈ V) → (∀ t, r t ∈ N k) →
      x ∈ V → G1 x (cl s ≫ cl r) := by
    intro k x s r hs hr hx
    have hxN : x ∈ N k := by have := hr 1; rwa [r.target] at this
    rcases hpm k ⟨hxN, hx⟩ with hx' | hx'
    · obtain ⟨r', hr'⟩ := (nNp k).1 _ (hb k) _ hx'
      refine ⟨𝟙 _, hone, s.trans r', mem_trans hs fun t => (hpV k (hr' t)).2, ?_⟩
      rw [Category.id_comp, cl_trans, cl_eq ((nN k).2 _ _ r r' hr fun t => (hpV k (hr' t)).1)]
    · obtain ⟨r', hr'⟩ := (nNm k).1 _ (ha k) _ hx'
      have e1 : cl r = cl (v k).symm ≫ cl r' := by
        rw [← cl_trans]
        exact cl_eq ((nN k).2 _ _ _ _ hr (mem_trans (fun t => hv k _) fun t => (hmV k (hr' t)).1))
      have e2 : cl s = cl (w k).symm := cl_eq (nV.2 _ _ _ _ hs fun t => hw k _)
      refine ⟨Groupoid.inv (cl (γ k)), hinv _ (hγH k), (u k).trans r',
        mem_trans (hu k) fun t => (hmV k (hr' t)).2, ?_⟩
      rw [e1, e2, hγ, cl_trans, cl_symm, cl_symm]
      simp
  have star' : ∀ k x, x ∈ N k → ∀ η, G1 x η → G2 k x η := by
    rintro k x hxN η ⟨h, hh, s, hs, rfl⟩
    have hx : x ∈ V := by have := hs 1; rwa [s.target] at this
    obtain ⟨s2, hs2⟩ := nV.1 _ h0 _ (hpV k (hb k)).2
    obtain ⟨r2, hr2⟩ := (nN k).1 _ (hpV k (hb k)).1 _ hxN
    obtain ⟨h', hh', s', hs', e⟩ := star k x s2 r2 hs2 hr2 hx
    refine ⟨h ≫ Groupoid.inv h', hmul _ _ hh (hinv _ hh'), s2, r2, hs2, hr2, ?_⟩
    rw [e, cl_eq (nV.2 _ _ s s' hs hs')]
    simp
  have conv : ∀ k x, x ∈ V → ∀ η, G2 k x η → G1 x η := by
    rintro k x hx η ⟨h, hh, s, r, hs, hr, rfl⟩
    obtain ⟨h', hh', s', hs', e⟩ := star k x s r hs hr hx
    exact ⟨h ≫ h', hmul _ _ hh hh', s', hs', by rw [e, Category.assoc]⟩
  have key := good_ind (x₀ := x₀) (fun x η => G1 x η ∨ ∃ k, G2 k x η)
    (fun o : Option ι => o.elim V N)
    (by rintro (_ | k); exacts [hV, hN k])
    (by
      rintro (_ | k) x y p hp η hη
      · have hx : x ∈ V := by have := hp 0; rwa [p.source] at this
        have h1 : G1 x η := by
          rcases hη with h | ⟨k, h⟩
          · exact h
          · exact conv k x hx η h
        obtain ⟨h, hh, s, hs, rfl⟩ := h1
        exact Or.inl ⟨h, hh, s.trans p, mem_trans hs hp, by rw [cl_trans, Category.assoc]⟩
      · have hx : x ∈ N k := by have := hp 0; rwa [p.source] at this
        have h2 : G2 k x η := by
          rcases hη with h | ⟨l, h⟩
          · exact star' k x hx η h
          · by_cases hlk : l = k
            · rw [← hlk]; exact h
            · have hxl : x ∈ N l := by
                obtain ⟨_, _, _, r, _, hr, _⟩ := h
                have := hr 1; rwa [r.target] at this
              exact star' k x hx η (conv l x (hNN l k hlk ⟨hxl, hx⟩) η h)
        obtain ⟨h, hh, s, r, hs, hr, rfl⟩ := h2
        exact Or.inr ⟨k, h, hh, s, r.trans p, hs, mem_trans hr hp, by
          rw [cl_trans, Category.assoc, Category.assoc]⟩)
    l (by
      intro t
      rcases hcov t with h | ⟨k, h⟩
      · exact ⟨none, h⟩
      · exact ⟨some k, h⟩)
    (𝟙 _) (Or.inl ⟨𝟙 _, hone, Path.refl x₀, fun _ => h0, by rw [cl_refl, Category.comp_id]⟩)
  rw [Category.id_comp] at key
  obtain ⟨h, hh, s, hs, e⟩ : G1 x₀ (cl l) := by
    rcases key with h | ⟨k, h⟩
    · exact h
    · exact conv k x₀ h0 _ h
  rw [cl_eq (nV.2 _ _ s (Path.refl x₀) hs fun _ => h0), cl_refl, Category.comp_id] at e
  show cl l ∈ H
  rw [e]; exact hh

lemma generation {ι : Type*} {x₀ : Y} (V : Set Y) (N Np Nm : ι → Set Y)
    (hV : IsOpen V) (hN : ∀ k, IsOpen (N k)) (hcov : ∀ x, x ∈ V ∨ ∃ k, x ∈ N k)
    (h0 : x₀ ∈ V)
    (nV : Nice V) (nN : ∀ k, Nice (N k))
    (hNN : ∀ k l, k ≠ l → N k ∩ N l ⊆ V)
    (hpm : ∀ k, N k ∩ V ⊆ Np k ∪ Nm k)
    (hpV : ∀ k, Np k ⊆ N k ∩ V) (hmV : ∀ k, Nm k ⊆ N k ∩ V)
    (nNp : ∀ k, Nice (Np k)) (nNm : ∀ k, Nice (Nm k))
    (a b : ι → Y) (ha : ∀ k, a k ∈ Nm k) (hb : ∀ k, b k ∈ Np k)
    (γ : ι → Path x₀ x₀) (u : ∀ k, Path x₀ (a k)) (v : ∀ k, Path (a k) (b k))
    (w : ∀ k, Path (b k) x₀) (hu : ∀ k t, u k t ∈ V) (hv : ∀ k t, v k t ∈ N k)
    (hw : ∀ k t, w k t ∈ V) (hγ : ∀ k, cl (γ k) = cl (u k) ≫ cl (v k) ≫ cl (w k)) :
    Subgroup.closure (Set.range fun k =>
      (FundamentalGroup.fromPath ⟦γ k⟧ : FundamentalGroup Y x₀)) = ⊤ := by
  rw [eq_top_iff]
  intro l _
  induction l using Quotient.inductionOn with | h l => ?_
  exact generation_path V N Np Nm hV hN h0 nV nN hNN hpm hpV hmV nNp nNm a b ha hb γ u v w hu hv hw
    hγ l fun t => hcov _

/-- Paths can be pushed into general position chart by chart. -/
lemma dense_gen {ι : Type*} {x₀ : Y} (V Y₀ : Set Y) (W : ι → Set Y) (hW : ∀ i, IsOpen (W i))
    (hcov : ∀ x, ∃ i, x ∈ W i) (hx₀ : x₀ ∈ V) (hVY : V ⊆ Y₀) (nW : ∀ i, Nice (W i))
    (hb : ∀ i, ∀ y ∈ V, ∀ y' ∈ V, y ∈ W i → y' ∈ W i →
      ∃ p : Path y y', ∀ t, p t ∈ W i ∧ p t ∈ Y₀)
    (hc : ∀ i j x, x ∈ W i → x ∈ W j → ∃ y ∈ V, ∃ r : Path y x, ∀ t, r t ∈ W i ∧ r t ∈ W j)
    (l : Path x₀ x₀) : ∃ l' : Path x₀ x₀, (∀ t, l' t ∈ Y₀) ∧ cl l = cl l' := by
  have key := good_ind (x₀ := x₀)
    (fun x η => ∃ i, ∃ y ∈ V, ∃ (s : Path x₀ y) (r : Path y x), (∀ t, s t ∈ Y₀) ∧
      (∀ t, r t ∈ W i) ∧ η = cl s ≫ cl r) W hW
    (by
      rintro j x x' p hp η ⟨i, y, hy, s, r, hs, hr, rfl⟩
      have hx : x ∈ W i := by have := hr 1; rwa [r.target] at this
      have hx' : x ∈ W j := by have := hp 0; rwa [p.source] at this
      have hyi : y ∈ W i := by have := hr 0; rwa [r.source] at this
      obtain ⟨y₁, hy₁, r₁, hr₁⟩ := hc i j x hx hx'
      have hyi₁ : y₁ ∈ W i := by have := (hr₁ 0).1; rwa [r₁.source] at this
      obtain ⟨e, he⟩ := hb i y hy y₁ hy₁ hyi hyi₁
      refine ⟨j, y₁, hy₁, s.trans e, r₁.trans p, mem_trans hs fun t => (he t).2,
        mem_trans (fun t => (hr₁ t).2) hp, ?_⟩
      have h1 : cl r = cl e ≫ cl r₁ := by
        rw [← cl_trans]
        exact cl_eq ((nW i).2 _ _ _ _ hr (mem_trans (fun t => (he t).1) fun t => (hr₁ t).1))
      rw [h1, cl_trans, cl_trans]
      simp only [Category.assoc])
    l (fun t => hcov _) (𝟙 _) (by
      obtain ⟨i, hi⟩ := hcov x₀
      exact ⟨i, x₀, hx₀, Path.refl _, Path.refl _, fun _ => hVY hx₀, fun _ => hi, by
        rw [cl_refl, Category.comp_id]⟩)
  rw [Category.id_comp] at key
  obtain ⟨i, y, hy, s, r, hs, hr, e⟩ := key
  have hyi : y ∈ W i := by have := hr 0; rwa [r.source] at this
  have hxi : x₀ ∈ W i := by have := hr 1; rwa [r.target] at this
  obtain ⟨q, hq⟩ := hb i y hy x₀ hx₀ hyi hxi
  refine ⟨s.trans q, mem_trans hs fun t => (hq t).2, ?_⟩
  rw [e, cl_trans, cl_eq ((nW i).2 _ _ _ _ hr fun t => (hq t).1)]

/-- cutting a path at two times -/
lemma cut {a b : Y} (C : Path a b) (t₁ t₂ : I) (h : t₁ ≤ t₂) :
    ∃ (u : Path a (C t₁)) (v : Path (C t₁) (C t₂)) (w : Path (C t₂) b),
      cl C = cl u ≫ cl v ≫ cl w ∧ (∀ t, ∃ s ≤ t₁, u t = C s) ∧
      (∀ t, ∃ s, t₁ ≤ s ∧ s ≤ t₂ ∧ v t = C s) ∧ ∀ t, ∃ s, t₂ ≤ s ∧ w t = C s := by
  refine ⟨(C.subpath 0 t₁).cast C.source.symm rfl, C.subpath t₁ t₂,
    (C.subpath t₂ 1).cast rfl C.target.symm, ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · have h1 : (C.subpath 0 1).Homotopic
        ((C.subpath 0 t₁).trans ((C.subpath t₁ t₂).trans (C.subpath t₂ 1))) :=
      (Path.Homotopic.trans ((Path.Homotopic.refl _).hcomp
        ⟨Path.Homotopy.subpathTransSubpath C t₁ t₂ 1⟩)
        ⟨Path.Homotopy.subpathTransSubpath C 0 t₁ 1⟩).symm
    have h2 := h1.pathCast C.source.symm C.target.symm
    have e1 : (C.subpath 0 1).cast C.source.symm C.target.symm = C := by
      apply Path.ext; rw [Path.subpath_zero_one]; rfl
    rw [e1] at h2
    rw [← cl_trans, ← cl_trans, cl_eq h2]
    congr 1
  · have h3 : C.subpath 0 t₁ t ∈ Set.range (C.subpath 0 t₁) := ⟨t, rfl⟩
    rw [Path.range_subpath_of_le _ _ _ t₁.2.1] at h3
    obtain ⟨s, hs, e⟩ := h3
    exact ⟨s, hs.2, e.symm⟩
  · have h3 : C.subpath t₁ t₂ t ∈ Set.range (C.subpath t₁ t₂) := ⟨t, rfl⟩
    rw [Path.range_subpath_of_le _ _ _ h] at h3
    obtain ⟨s, hs, e⟩ := h3
    exact ⟨s, hs.1, hs.2, e.symm⟩
  · have h3 : C.subpath t₂ 1 t ∈ Set.range (C.subpath t₂ 1) := ⟨t, rfl⟩
    rw [Path.range_subpath_of_le _ _ _ t₂.2.2] at h3
    obtain ⟨s, hs, e⟩ := h3
    exact ⟨s, hs.1, e.symm⟩

end generation

section plane

lemma nice_of_sc (A S : Set ℂ) (hS : ∀ c ∈ S, c ∉ A) (h : S.Nonempty → SimplyConnectedSpace S) :
    Nice ({x | (x : ℂ) ∈ S} : Set {c : ℂ // c ∉ A}) := by
  have hc : Continuous fun s : S => (⟨s.1, hS s.1 s.2⟩ : {c : ℂ // c ∉ A}) :=
    continuous_subtype_val.subtype_mk _
  constructor
  · intro x hx y hy
    haveI := h ⟨_, hx⟩
    obtain ⟨p⟩ : Nonempty (Path (⟨x, hx⟩ : S) ⟨y, hy⟩) := ⟨PathConnectedSpace.somePath _ _⟩
    exact ⟨p.map hc, fun t => (p t).2⟩
  · intro x y p q hp hq
    have hx : (x : ℂ) ∈ S := by have := hp 0; rwa [p.source] at this
    have hy : (y : ℂ) ∈ S := by have := hp 1; rwa [p.target] at this
    haveI := h ⟨_, hx⟩
    let p' : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
      { toFun := fun t => ⟨p t, hp t⟩
        continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
        source' := Subtype.ext (by show ((p 0 : {c : ℂ // c ∉ A}) : ℂ) = x; rw [p.source])
        target' := Subtype.ext (by show ((p 1 : {c : ℂ // c ∉ A}) : ℂ) = y; rw [p.target]) }
    let q' : Path (⟨x, hx⟩ : S) ⟨y, hy⟩ :=
      { toFun := fun t => ⟨q t, hq t⟩
        continuous_toFun := (continuous_subtype_val.comp q.continuous).subtype_mk _
        source' := Subtype.ext (by show ((q 0 : {c : ℂ // c ∉ A}) : ℂ) = x; rw [q.source])
        target' := Subtype.ext (by show ((q 1 : {c : ℂ // c ∉ A}) : ℂ) = y; rw [q.target]) }
    exact (SimplyConnectedSpace.paths_homotopic p' q').map ⟨_, hc⟩

lemma nice_convex (A S : Set ℂ) (hS : ∀ c ∈ S, c ∉ A) (h : Convex ℝ S) :
    Nice ({x | (x : ℂ) ∈ S} : Set {c : ℂ // c ∉ A}) :=
  nice_of_sc A S hS fun hne => by
    haveI := h.contractibleSpace hne
    infer_instance

/-- the affine coordinate with `c₀ ↦ 0`, `p ↦ 1` -/
noncomputable def co (c₀ p c : ℂ) : ℂ := (c - c₀) / (p - c₀)

lemma co_cont (c₀ p : ℂ) : Continuous (co c₀ p) := by unfold co; fun_prop

lemma co_comb (c₀ p x y : ℂ) (a b : ℝ) (h : a + b = 1) :
    co c₀ p (a • x + b • y) = a * co c₀ p x + b * co c₀ p y := by
  have h' : (a : ℂ) + b = 1 := by exact_mod_cast h
  simp only [co, Complex.real_smul]
  have : (a : ℂ) * x + b * y - c₀ = a * (x - c₀) + b * (y - c₀) := by linear_combination c₀ * h'
  rw [this]; ring

lemma co_im_ne {c₀ p q : ℂ} (hc : 0 < c₀.im) (hp : p.im = 0) (hq : q.im = 0) (hne : q ≠ p) :
    (co c₀ p q).im ≠ 0 := by
  have h1 : p - c₀ ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp [hp] at this; linarith
  intro h
  rw [co, Complex.div_im, ← sub_div, div_eq_zero_iff] at h
  rcases h with h | h
  · simp only [Complex.sub_re, Complex.sub_im, hp, hq] at h
    have h2 : (q.re - p.re) * c₀.im = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact hne (Complex.ext (by linarith) (by rw [hp, hq]))
    · linarith
  · exact h1 (Complex.normSq_eq_zero.1 h)

end plane

/-- The part of the line from `c₀` through `p` which lies beyond `p`. -/
def ray (c₀ p : ℂ) : Set ℂ := {c | (co c₀ p c).im = 0 ∧ 1 ≤ (co c₀ p c).re}

lemma ray_closed (c₀ p : ℂ) : IsClosed (ray c₀ p) :=
  (isClosed_eq (Complex.continuous_im.comp (co_cont c₀ p)) continuous_const).inter
    (isClosed_le continuous_const (Complex.continuous_re.comp (co_cont c₀ p)))

lemma foot_sub (c₀ p : ℂ) (ρ : ℝ) :
    foot c₀ p ρ - p = ((ρ / ‖c₀ - p‖ : ℝ) : ℂ) * (c₀ - p) := by
  rw [foot]; push_cast; ring

lemma co_circ {c₀ p : ℂ} (h : p - c₀ ≠ 0) (ρ : ℝ) (t : I) :
    (co c₀ p (circ p (foot c₀ p ρ) t)).re = 1 - ρ / ‖c₀ - p‖ * Real.cos (2 * Real.pi * t) ∧
    (co c₀ p (circ p (foot c₀ p ρ) t)).im = -(ρ / ‖c₀ - p‖ * Real.sin (2 * Real.pi * t)) := by
  have e1 : circ p (foot c₀ p ρ) t =
      p + (foot c₀ p ρ - p) * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) := rfl
  have e2 : (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have e3 : co c₀ p (circ p (foot c₀ p ρ) t) =
      1 - ((ρ / ‖c₀ - p‖ : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    rw [e1, foot_sub, e2, co, div_eq_iff h]; ring
  rw [e3]
  constructor
  · rw [Complex.sub_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.one_re]
  · rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.one_im, zero_sub]

lemma circ_norm {c₀ p : ℂ} (h : 0 < ‖c₀ - p‖) {ρ : ℝ} (hρ : 0 < ρ) (t : I) :
    ‖circ p (foot c₀ p ρ) t - p‖ = ρ := by
  have e1 : circ p (foot c₀ p ρ) t =
      p + (foot c₀ p ρ - p) * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) := rfl
  have e2 : (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, add_sub_cancel_left, foot_sub, e2, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  field_simp

lemma nice_mono_path {Y : Type*} [TopologicalSpace Y] {S : Set Y} {x : Y} {y : Y} {p : Path x y}
    (h : ∀ t, p t ∈ S) (t : I) : p.symm t ∈ S := h _

/-- **Generation.** The standard loops around real punctures generate. -/
theorem gen_line (A : Set ℂ) (p : Fin n → ℂ) (hinj : Function.Injective p) (hA : Set.range p = A)
    (him : ∀ k, (p k).im = 0) (c₀ : ℂ) (hc₀ : 0 < c₀.im) (hc : c₀ ∉ A) :
    ∃ ε > 0, ∀ ρ : Fin n → ℝ, (∀ k, 0 < ρ k ∧ ρ k < ε) →
      ∀ γ : Fin n → Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ A}) ⟨c₀, hc⟩,
        (∀ k t, (γ k t : ℂ) = lasso c₀ (p k) (ρ k) t) →
        Subgroup.closure (Set.range fun k => FundamentalGroup.fromPath ⟦γ k⟧) = ⊤ := by
  have hne : ∀ k, p k - c₀ ≠ 0 := by
    intro k h
    have := congrArg Complex.im h
    simp [him k] at this; linarith
  have hpos : ∀ k, 0 < ‖c₀ - p k‖ := fun k => by
    rw [norm_sub_rev]; exact norm_pos_iff.2 (hne k)
  have hoff : ∀ k l, l ≠ k → p k ∉ ray c₀ (p l) := fun k l h h' =>
    co_im_ne hc₀ (him l) (him k) (fun e => h (hinj e).symm) h'.1
  have ev1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k l, l ≠ k → ∀ c, ‖c - p k‖ < ε → c ∉ ray c₀ (p l) := by
    refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun l => ?_
    by_cases h : l = k
    · simp [h]
    · obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1
        ((ray_closed c₀ (p l)).isOpen_compl.mem_nhds (hoff k l h))
      filter_upwards [Ioo_mem_nhdsGT he] with ε hε _ c hcε
      exact hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hcε.trans hε.2)
  have ev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ k, ε < ‖c₀ - p k‖ := by
    refine Filter.eventually_all.2 fun k => ?_
    filter_upwards [Ioo_mem_nhdsGT (hpos k)] with ε hε
    exact hε.2
  obtain ⟨ε, h1ε, h2ε, h3ε⟩ := (ev1.and (ev2.and self_mem_nhdsWithin)).exists
  have ev3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k l, l ≠ k →
      δ * |(co c₀ (p k) (p l)).re| ≤ |(co c₀ (p k) (p l)).im| := by
    refine Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun l => ?_
    by_cases h : l = k
    · simp [h]
    · have h1 := abs_pos.2 (co_im_ne hc₀ (him k) (him l) (fun e => h (hinj e)))
      have h2 : 0 < |(co c₀ (p k) (p l)).im| / (|(co c₀ (p k) (p l)).re| + 1) := by positivity
      filter_upwards [Ioo_mem_nhdsGT h2] with δ hδ _
      have h3 := (lt_div_iff₀ (by positivity)).1 hδ.2
      nlinarith [hδ.1]
  obtain ⟨δ, h1δ, h2δ⟩ := (ev3.and self_mem_nhdsWithin).exists
  replace h2δ : 0 < δ := h2δ
  refine ⟨ε, h3ε, fun ρ hρ γ hγ => ?_⟩
  -- the cover
  let Vc : Set ℂ := {c | ∀ k, c ∉ ray c₀ (p k)}
  let Nc : Fin n → Set ℂ := fun k =>
    {c | 1 < (co c₀ (p k) c).re ∧ |(co c₀ (p k) c).im| < δ * (co c₀ (p k) c).re}
  let Pc : Fin n → Set ℂ := fun k => Nc k ∩ {c | 0 < (co c₀ (p k) c).im}
  let Mc : Fin n → Set ℂ := fun k => Nc k ∩ {c | (co c₀ (p k) c).im < 0}
  have coc : ∀ k, Continuous fun c => (co c₀ (p k) c).re := fun k =>
    Complex.continuous_re.comp (co_cont _ _)
  have coi : ∀ k, Continuous fun c => (co c₀ (p k) c).im := fun k =>
    Complex.continuous_im.comp (co_cont _ _)
  have hself : ∀ k, co c₀ (p k) (p k) = 1 := fun k => div_self (hne k)
  have hbase : ∀ k, co c₀ (p k) c₀ = 0 := fun k => by simp [co]
  have hNray : ∀ k l, l ≠ k → ∀ c ∈ Nc k, c ∉ ray c₀ (p l) := by
    rintro k l hlk c ⟨h1, h2⟩ ⟨h3, h4⟩
    set s := (co c₀ (p l) c).re with hs
    have h5 : co c₀ (p l) c = (s : ℂ) := Complex.ext (by simp [hs]) (by simpa using h3)
    have h6 : c - c₀ = s * (p l - c₀) := by
      rw [← h5, co, div_mul_cancel₀ _ (hne l)]
    have h7 : co c₀ (p k) c = s * co c₀ (p k) (p l) := by
      simp only [co]; rw [h6]; ring
    rw [h7, Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos (by linarith)] at h2
    have h8 := h1δ k l hlk
    have h9 := le_abs_self (co c₀ (p k) (p l)).re
    have hs0 : 0 < s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h8 hs0.le, mul_le_mul_of_nonneg_left h9 h2δ.le,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9 h2δ.le) hs0.le]
  have hVA : ∀ c ∈ Vc, c ∉ A := by
    intro c hcV hcA
    rw [← hA] at hcA; obtain ⟨k, rfl⟩ := hcA
    exact hcV k ⟨by rw [hself]; simp, by rw [hself]; simp⟩
  have hNA : ∀ k, ∀ c ∈ Nc k, c ∉ A := by
    intro k c hcN hcA
    rw [← hA] at hcA; obtain ⟨l, rfl⟩ := hcA
    by_cases h : l = k
    · subst h
      have := hcN.1; rw [hself, Complex.one_re] at this; exact lt_irrefl _ this
    · exact hNray k l h _ hcN ⟨by rw [hself]; simp, by rw [hself]; simp⟩
  have hNconv : ∀ k, Convex ℝ (Nc k) := by
    intro k x hx y hy a b ha hb hab
    have e := co_comb c₀ (p k) x y a b hab
    have er : (co c₀ (p k) (a • x + b • y)).re = a * (co c₀ (p k) x).re + b * (co c₀ (p k) y).re := by
      rw [e, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have ei : (co c₀ (p k) (a • x + b • y)).im = a * (co c₀ (p k) x).im + b * (co c₀ (p k) y).im := by
      rw [e, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    have hx3 := abs_lt.1 hx2
    have hy3 := abs_lt.1 hy2
    refine ⟨?_, ?_⟩
    · rw [er]
      rcases eq_or_lt_of_le ha with h | h
      · have : b = 1 := by linarith
        rw [← h, this]; linarith
      · nlinarith [mul_lt_mul_of_pos_left hx1 h, mul_le_mul_of_nonneg_left hy1.le hb]
    · rw [er, ei, abs_lt]
      rcases eq_or_lt_of_le ha with h | h
      · have : b = 1 := by linarith
        rw [← h, this]; constructor <;> linarith [hy3.1, hy3.2]
      · constructor
        · nlinarith [mul_lt_mul_of_pos_left hx3.1 h, mul_le_mul_of_nonneg_left hy3.1.le hb]
        · nlinarith [mul_lt_mul_of_pos_left hx3.2 h, mul_le_mul_of_nonneg_left hy3.2.le hb]
  have hPconv : ∀ k, Convex ℝ (Pc k) := by
    intro k
    refine (hNconv k).inter fun x hx y hy a b ha hb hab => ?_
    have hx' : 0 < (co c₀ (p k) x).im := hx
    have hy' : 0 < (co c₀ (p k) y).im := hy
    show 0 < (co c₀ (p k) (a • x + b • y)).im
    rw [co_comb c₀ (p k) x y a b hab, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    rcases eq_or_lt_of_le ha with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; linarith
    · nlinarith [mul_pos h hx', mul_nonneg hb hy'.le]
  have hMconv : ∀ k, Convex ℝ (Mc k) := by
    intro k
    refine (hNconv k).inter fun x hx y hy a b ha hb hab => ?_
    have hx' : (co c₀ (p k) x).im < 0 := hx
    have hy' : (co c₀ (p k) y).im < 0 := hy
    show (co c₀ (p k) (a • x + b • y)).im < 0
    rw [co_comb c₀ (p k) x y a b hab, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    rcases eq_or_lt_of_le ha with h | h
    · have : b = 1 := by linarith
      rw [← h, this]; linarith
    · nlinarith [mul_pos h (neg_pos.2 hx'), mul_nonneg hb (neg_pos.2 hy').le]
  have hPV : ∀ k, Pc k ⊆ Nc k ∩ Vc := by
    rintro k c ⟨h1, h2⟩
    refine ⟨h1, fun l => ?_⟩
    by_cases h : l = k
    · subst h; exact fun h' => (ne_of_gt h2) h'.1
    · exact hNray k l h c h1
  have hMV : ∀ k, Mc k ⊆ Nc k ∩ Vc := by
    rintro k c ⟨h1, h2⟩
    refine ⟨h1, fun l => ?_⟩
    by_cases h : l = k
    · subst h; exact fun h' => (ne_of_lt h2) h'.1
    · exact hNray k l h c h1
  have h0V : c₀ ∈ Vc := fun k h => by
    have := h.2; rw [hbase, Complex.zero_re] at this; linarith
  have hsegV : ∀ c ∈ Vc, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → c₀ + s * (c - c₀) ∈ Vc := by
    rintro c hcV s hs0 hs1 k ⟨h1, h2⟩
    have e : co c₀ (p k) (c₀ + s * (c - c₀)) = s * co c₀ (p k) c := by
      simp only [co]; ring
    rw [e, Complex.im_ofReal_mul] at h1
    rw [e, Complex.re_ofReal_mul] at h2
    have hs : 0 < s := by
      rcases eq_or_lt_of_le hs0 with h | h
      · rw [← h] at h2; linarith
      · exact h
    refine hcV k ⟨(mul_eq_zero.1 h1).resolve_left hs.ne', ?_⟩
    by_contra h3
    push Not at h3
    nlinarith
  have hVstar : StarConvex ℝ c₀ Vc := by
    intro y hy a b ha hb hab
    have := hsegV y hy b hb (by linarith)
    convert this using 1
    have h' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    simp only [Complex.real_smul]
    linear_combination c₀ * h'
  have hVo : IsOpen Vc := by
    have : Vc = ⋂ k, (ray c₀ (p k))ᶜ := by ext c; simp [Vc]
    rw [this]
    exact isOpen_iInter_of_finite fun k => (ray_closed _ _).isOpen_compl
  have hNo : ∀ k, IsOpen (Nc k) := fun k =>
    (isOpen_lt continuous_const (coc k)).inter
      (isOpen_lt (coi k).abs (continuous_const.mul (coc k)))
  -- decomposition of the loops
  have hdec : ∀ k, ∃ (a b : {c : ℂ // c ∉ A}) (u : Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ A}) a) (v : Path a b)
      (w : Path b ⟨c₀, hc⟩), (a : ℂ) ∈ Mc k ∧ (b : ℂ) ∈ Pc k ∧ (∀ t, (u t : ℂ) ∈ Vc) ∧
      (∀ t, (v t : ℂ) ∈ Nc k) ∧ (∀ t, (w t : ℂ) ∈ Vc) ∧
      cl (γ k) = CategoryTheory.CategoryStruct.comp (cl u)
        (CategoryTheory.CategoryStruct.comp (cl v) (cl w)) := by
    intro k
    obtain ⟨hρ0, hρε⟩ := hρ k
    set q := foot c₀ (p k) (ρ k) with hq
    set θ := ρ k / ‖c₀ - p k‖ with hθ
    have hθ0 : 0 < θ := div_pos hρ0 (hpos k)
    have hθ1 : θ < 1 := (div_lt_one (hpos k)).2 (hρε.trans (h2ε k))
    have hCray : ∀ (t : I) l, l ≠ k → circ (p k) q t ∉ ray c₀ (p l) := fun t l hl =>
      h1ε k l hl _ (by rw [hq, circ_norm (hpos k) hρ0]; exact hρε)
    have hCA : ∀ t : I, circ (p k) q t ∉ A := by
      intro t h
      rw [← hA] at h; obtain ⟨l, hl⟩ := h
      by_cases h : l = k
      · have := circ_norm (hpos k) hρ0 t
        rw [← hq, ← hl, h, sub_self, norm_zero] at this; exact hρ0.ne this
      · exact hCray t l h (by rw [← hl]; exact ⟨by rw [hself]; simp, by rw [hself]; simp⟩)
    have hCV : ∀ t : I, ((t : ℝ) < 1 / 2 ∨ 1 / 2 < (t : ℝ)) → circ (p k) q t ∈ Vc := by
      intro t ht l
      by_cases h : l = k
      · subst h
        rintro ⟨h1, h2⟩
        rw [hq, (co_circ (hne l) (ρ l) t).2, neg_eq_zero, mul_eq_zero,
          or_iff_right hθ0.ne'] at h1
        rw [hq, (co_circ (hne l) (ρ l) t).1] at h2
        have ht0 := t.2.1
        have ht1 := t.2.2
        have hpi := Real.pi_pos
        rcases ht with h3 | h3
        · rcases eq_or_lt_of_le ht0 with h4 | h4
          · rw [← h4, mul_zero, Real.cos_zero] at h2; linarith
          · exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).ne' h1
        · rcases eq_or_lt_of_le ht1 with h4 | h4
          · rw [h4, mul_one, Real.cos_two_pi] at h2; linarith
          · have h5 : Real.sin (2 * Real.pi * t - 2 * Real.pi) < 0 :=
              Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
            rw [Real.sin_sub_two_pi] at h5
            exact h5.ne h1
      · exact hCray t l h
    have hqV : q ∈ Vc := by
      have := hCV 0 (Or.inl (by norm_num))
      rwa [(circ (p k) q).source] at this
    have hsV : ∀ t : I, seg c₀ q t ∈ Vc := fun t => hsegV q hqV t t.2.1 t.2.2
    let α : Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ A}) ⟨q, hVA q hqV⟩ :=
      { toFun := fun t => ⟨seg c₀ q t, hVA _ (hsV t)⟩
        continuous_toFun := (seg c₀ q).continuous.subtype_mk _
        source' := Subtype.ext (seg c₀ q).source
        target' := Subtype.ext (seg c₀ q).target }
    let Cc : Path (⟨q, hVA q hqV⟩ : {c : ℂ // c ∉ A}) ⟨q, hVA q hqV⟩ :=
      { toFun := fun t => ⟨circ (p k) q t, hCA t⟩
        continuous_toFun := (circ (p k) q).continuous.subtype_mk _
        source' := Subtype.ext (circ (p k) q).source
        target' := Subtype.ext (circ (p k) q).target }
    have hγe : γ k = (α.trans Cc).trans α.symm := by
      apply Path.ext; funext t; apply Subtype.ext
      rw [hγ k t]
      show (((seg c₀ q).trans (circ (p k) q)).trans (seg c₀ q).symm) t =
        (((α.trans Cc).trans α.symm) t : ℂ)
      simp only [Path.trans_apply, Path.symm_apply]
      split_ifs <;> rfl
    -- the times near `1/2`
    have hhalf : circ (p k) q ⟨1 / 2, by norm_num, by norm_num⟩ ∈ Nc k := by
      have h1 := co_circ (hne k) (ρ k) ⟨1 / 2, by norm_num, by norm_num⟩
      have e : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
      simp only [e, Real.cos_pi, Real.sin_pi] at h1
      rw [← hq] at h1
      show 1 < _ ∧ |_| < _
      rw [h1.1, h1.2]
      simp only [mul_zero, neg_zero, abs_zero]
      constructor
      · linarith
      · have : 0 < 1 - ρ k / ‖c₀ - p k‖ * -1 := by linarith
        exact mul_pos h2δ this
    obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1
      (((hNo k).preimage (circ (p k) q).continuous).mem_nhds hhalf)
    set κ := min (e / 2) (1 / 4) with hκ
    have hκ0 : 0 < κ := lt_min (by linarith) (by norm_num)
    have hκ1 : κ ≤ 1 / 4 := min_le_right _ _
    have hκ2 : κ < e := (min_le_left _ _).trans_lt (by linarith)
    let t₁ : I := ⟨1 / 2 - κ, by linarith, by linarith⟩
    let t₂ : I := ⟨1 / 2 + κ, by linarith, by linarith⟩
    have h12 : t₁ ≤ t₂ := by show (1 / 2 - κ : ℝ) ≤ 1 / 2 + κ; linarith
    have hin : ∀ s : I, t₁ ≤ s → s ≤ t₂ → circ (p k) q s ∈ Nc k := by
      intro s h1 h2
      have h1' : (1 / 2 - κ : ℝ) ≤ s := h1
      have h2' : (s : ℝ) ≤ 1 / 2 + κ := h2
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      constructor <;> simp only <;> linarith
    obtain ⟨u, v, w, huvw, hu, hv, hw⟩ := cut Cc t₁ t₂ h12
    refine ⟨Cc t₁, Cc t₂, α.trans u, v, w.trans α.symm, ⟨hin t₁ le_rfl h12, ?_⟩,
      ⟨hin t₂ h12 le_rfl, ?_⟩, ?_, ?_, ?_, ?_⟩
    · show (co c₀ (p k) (circ (p k) q t₁)).im < 0
      rw [hq, (co_circ (hne k) (ρ k) t₁).2, neg_lt_zero]
      refine mul_pos hθ0 (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · have : (0 : ℝ) < 1 / 2 - κ := by linarith
        exact mul_pos (by positivity) this
      · show 2 * Real.pi * (1 / 2 - κ) < Real.pi
        nlinarith [Real.pi_pos]
    · show 0 < (co c₀ (p k) (circ (p k) q t₂)).im
      rw [hq, (co_circ (hne k) (ρ k) t₂).2, Left.neg_pos_iff]
      refine mul_neg_of_pos_of_neg hθ0 ?_
      show Real.sin (2 * Real.pi * (1 / 2 + κ)) < 0
      rw [← Real.sin_sub_two_pi]
      refine Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_ <;> nlinarith [Real.pi_pos]
    · refine mem_trans (S := {x : {c : ℂ // c ∉ A} | (x : ℂ) ∈ Vc}) (fun t => hsV t) fun t => ?_
      obtain ⟨s, hs, e⟩ := hu t
      rw [e]
      refine hCV s (Or.inl ?_)
      have : (s : ℝ) ≤ 1 / 2 - κ := hs
      linarith
    · intro t
      obtain ⟨s, hs1, hs2, e⟩ := hv t
      rw [e]; exact hin s hs1 hs2
    · refine mem_trans (S := {x : {c : ℂ // c ∉ A} | (x : ℂ) ∈ Vc}) (fun t => ?_)
        fun t => hsV _
      obtain ⟨s, hs, e⟩ := hw t
      rw [e]
      refine hCV s (Or.inr ?_)
      have : (1 / 2 + κ : ℝ) ≤ s := hs
      linarith
    · rw [hγe, cl_trans, cl_trans, huvw, cl_trans, cl_trans]
      simp only [CategoryTheory.Category.assoc]
  choose a b u v w ha hb hu hv hw hdec using hdec
  refine generation (ι := Fin n) {x : {c : ℂ // c ∉ A} | (x : ℂ) ∈ Vc} (fun k => {x : {c : ℂ // c ∉ A} | (x : ℂ) ∈ Nc k})
    (fun k => {x : {c : ℂ // c ∉ A} | (x : ℂ) ∈ Pc k}) (fun k => {x : {c : ℂ // c ∉ A} | (x : ℂ) ∈ Mc k})
    (hVo.preimage continuous_subtype_val) (fun k => (hNo k).preimage continuous_subtype_val)
    ?_ h0V ?_ (fun k => nice_convex A _ (hNA k) (hNconv k)) ?_ ?_
    (fun k x hx => hPV k hx) (fun k x hx => hMV k hx)
    (fun k => nice_convex A _ (fun c hc => hNA k c hc.1) (hPconv k))
    (fun k => nice_convex A _ (fun c hc => hNA k c hc.1) (hMconv k))
    a b ha hb γ u v w hu hv hw hdec
  · intro x
    by_cases h : (x : ℂ) ∈ Vc
    · exact Or.inl h
    · right
      simp only [Vc, Set.mem_ofPred_eq, not_forall, not_not] at h
      obtain ⟨k, h1, h2⟩ := h
      refine ⟨k, ?_⟩
      have h3 : (co c₀ (p k) x).re ≠ 1 := by
        intro h3
        have h4 : co c₀ (p k) x = 1 := Complex.ext (by simpa using h3) (by simpa using h1)
        rw [co, div_eq_one_iff_eq (hne k)] at h4
        exact x.2 (hA.subset ⟨k, (sub_left_injective h4).symm⟩)
      have h4 := lt_of_le_of_ne h2 (Ne.symm h3)
      exact ⟨h4, by rw [h1, abs_zero]; exact mul_pos h2δ (by linarith)⟩
  · refine nice_of_sc A Vc hVA fun hne' => ?_
    have := hVstar.contractibleSpace ⟨c₀, h0V⟩
    infer_instance
  · rintro k l hkl x ⟨h1, h2⟩ m
    by_cases h : m = k
    · subst h; exact hNray l m hkl x h2
    · exact hNray k m h x h1
  · rintro k x ⟨h1, h2⟩
    have h3 : (co c₀ (p k) x).im ≠ 0 := fun h => h2 k ⟨h, h1.1.le⟩
    rcases lt_or_gt_of_ne h3 with h | h
    · exact Or.inr ⟨h1, h⟩
    · exact Or.inl ⟨h1, h⟩

/-! ### Generation of the braid group by the half twists -/

section charts
variable {m : ℕ}

/-- the image of a set of ordered configurations -/
def Im (C : Set (Conf m)) : Set (UConf m) := {q | ∃ z ∈ C, (⟦z⟧ : UConf m) = q}

lemma Im_open {C : Set (Conf m)} (h : IsOpen C) : IsOpen (Im C) := by
  have : Im C = (fun z : Conf m => (⟦z⟧ : UConf m)) '' C := by ext q; simp [Im]
  rw [this]; exact (mk_open m).isOpenMap _ h

/-- A convex set of ordered configurations which meets each class at most once. -/
structure Chart (C : Set (Conf m)) : Prop where
  op : IsOpen C
  conv : ∀ z ∈ C, ∀ z' ∈ C, ∀ s : I, ∃ y ∈ C,
    y.1 = fun j => (1 - ((s : ℝ) : ℂ)) * z.1 j + ((s : ℝ) : ℂ) * z'.1 j
  dis : ∀ z ∈ C, ∀ g : Equiv.Perm (Fin m), actP g z ∈ C → g = 1

lemma Chart.unique {C : Set (Conf m)} (h : Chart C) {z z' : Conf m} (hz : z ∈ C) (hz' : z' ∈ C)
    (e : (⟦z⟧ : UConf m) = ⟦z'⟧) : z = z' := by
  obtain ⟨g, hg⟩ := Quotient.exact e
  have e1 : actP g z = z' := Subtype.ext hg.symm
  have := h.dis z hz g (by rw [e1]; exact hz')
  rw [this] at e1; exact e1

/-- lifts of paths in a chart stay in the chart -/
lemma Chart.lift {C : Set (Conf m)} (h : Chart C) {x y : UConf m} (p : Path x y)
    (hp : ∀ t, p t ∈ Im C) (z : Conf m) (hz : z ∈ C) (hx : x = ⟦z⟧) :
    ∃ l : C(I, Conf m), l 0 = z ∧ (∀ t, p t = ⟦l t⟧) ∧ ∀ t, l t ∈ C := by
  obtain ⟨l, h0, hl⟩ := lift_gen (p : C(I, UConf m)) z (by show p 0 = _; rw [p.source, hx])
  refine ⟨l, h0, hl, ?_⟩
  set T : Set I := {t | l t ∈ C} with hT
  have ho : IsOpen T := h.op.preimage l.continuous
  have hc : IsClosed T := by
    have : Tᶜ = ⋃ g : {g : Equiv.Perm (Fin m) // g ≠ 1}, {t | actP g.1 (l t) ∈ C} := by
      ext t
      simp only [Set.mem_compl_iff, Set.mem_iUnion]
      constructor
      · intro ht
        obtain ⟨u, hu, hu'⟩ := hp t
        have h1 : (⟦l t⟧ : UConf m) = ⟦u⟧ := (hl t).symm.trans hu'.symm
        obtain ⟨g, hg⟩ := Quotient.exact h1
        have e1 : actP g (l t) = u := Subtype.ext hg.symm
        refine ⟨⟨g, ?_⟩, by show actP g (l t) ∈ C; rw [e1]; exact hu⟩
        rintro rfl
        exact ht (by show l t ∈ C; have : l t = u := e1; rw [this]; exact hu)
      · rintro ⟨⟨g, hg⟩, h1⟩ h2
        exact hg (h.dis _ h2 g h1)
    rw [← isOpen_compl_iff, this]
    exact isOpen_iUnion fun g => h.op.preimage ((actP_cont g.1).comp l.continuous)
  have h1 : T = Set.univ := IsClopen.eq_univ ⟨hc, ho⟩ ⟨0, by show l 0 ∈ C; rw [h0]; exact hz⟩
  intro t
  have : t ∈ T := by rw [h1]; trivial
  exact this

/-- the straight path in a chart -/
lemma Chart.path {C : Set (Conf m)} (h : Chart C) (z z' : Conf m) (hz : z ∈ C) (hz' : z' ∈ C) :
    ∃ p : Path (⟦z⟧ : UConf m) ⟦z'⟧, ∀ t, ∃ y ∈ C, p t = ⟦y⟧ ∧
      y.1 = fun j => (1 - ((t : ℝ) : ℂ)) * z.1 j + ((t : ℝ) : ℂ) * z'.1 j := by
  choose y hy hy' using h.conv z hz z' hz'
  have hc : Continuous y := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ y) = fun t : I => fun j =>
        (1 - ((t : ℝ) : ℂ)) * z.1 j + ((t : ℝ) : ℂ) * z'.1 j := funext hy'
    rw [this]; fun_prop
  refine ⟨⟨⟨fun t => ⟦y t⟧, continuous_quotient_mk'.comp hc⟩, ?_, ?_⟩,
    fun t => ⟨y t, hy t, rfl, hy' t⟩⟩
  · show (⟦y 0⟧ : UConf m) = ⟦z⟧
    congr 1; apply Subtype.ext; rw [hy']; funext j; simp
  · show (⟦y 1⟧ : UConf m) = ⟦z'⟧
    congr 1; apply Subtype.ext; rw [hy']; funext j; simp

lemma Chart.nice {C : Set (Conf m)} (h : Chart C) : Nice (Im C) := by
  constructor
  · rintro x ⟨z, hz, rfl⟩ y ⟨z', hz', rfl⟩
    obtain ⟨p, hp⟩ := h.path z z' hz hz'
    exact ⟨p, fun t => by obtain ⟨y, hy, e, -⟩ := hp t; exact ⟨y, hy, e.symm⟩⟩
  · intro x y p q hp hq
    obtain ⟨z, hz, hx⟩ : x ∈ Im C := by have := hp 0; rwa [p.source] at this
    obtain ⟨l, l0, hl, hlC⟩ := h.lift p hp z hz hx.symm
    obtain ⟨k, k0, hk, hkC⟩ := h.lift q hq z hz hx.symm
    have h1 : l 1 = k 1 := h.unique (hlC 1) (hkC 1) (by
      rw [← hl, ← hk, p.target, q.target])
    choose y hy hy' using fun st : I × I => h.conv (l st.2) (hlC st.2) (k st.2) (hkC st.2) st.1
    have hlc : ∀ j, Continuous fun t => (l t).1 j := fun j =>
      (continuous_apply j).comp (continuous_subtype_val.comp l.continuous)
    have hkc : ∀ j, Continuous fun t => (k t).1 j := fun j =>
      (continuous_apply j).comp (continuous_subtype_val.comp k.continuous)
    have hc : Continuous y := by
      refine continuous_induced_rng.2 ?_
      have : (Subtype.val ∘ y) = fun st : I × I => fun j =>
          (1 - ((st.1 : ℝ) : ℂ)) * (l st.2).1 j + ((st.1 : ℝ) : ℂ) * (k st.2).1 j := funext hy'
      rw [this]
      refine continuous_pi fun j => ?_
      have h3 : Continuous fun q : I × I => ((q.1 : ℝ) : ℂ) := by fun_prop
      exact ((continuous_const.sub h3).mul ((hlc j).comp continuous_snd)).add
        (h3.mul ((hkc j).comp continuous_snd))
    refine ⟨⟨⟨⟨fun st => ⟦y st⟧, continuous_quotient_mk'.comp hc⟩, ?_, ?_⟩, ?_⟩⟩
    · intro t
      show (⟦y (0, t)⟧ : UConf m) = p t
      rw [hl]; congr 1; apply Subtype.ext; rw [hy']; funext j; simp
    · intro t
      show (⟦y (1, t)⟧ : UConf m) = q t
      rw [hk]; congr 1; apply Subtype.ext; rw [hy']; funext j; simp
    · intro s t ht
      show (⟦y (s, t)⟧ : UConf m) = p t
      rw [hl]; congr 1; apply Subtype.ext; rw [hy']; funext j
      have h2 : k t = l t := by
        rcases ht with rfl | ht
        · rw [l0, k0]
        · rw [Set.mem_singleton_iff] at ht; subst ht; exact h1.symm
      show (1 - ((s : ℝ) : ℂ)) * (l t).1 j + ((s : ℝ) : ℂ) * (k t).1 j = _
      rw [h2]; ring

lemma re_comb (s : I) (a b : ℂ) : ((1 - ((s : ℝ) : ℂ)) * a + ((s : ℝ) : ℂ) * b).re =
    (1 - s) * a.re + s * b.re := by
  have : (1 - ((s : ℝ) : ℂ)) = ((1 - (s : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

lemma im_comb (s : I) (a b : ℂ) : ((1 - ((s : ℝ) : ℂ)) * a + ((s : ℝ) : ℂ) * b).im =
    (1 - s) * a.im + s * b.im := by
  have : (1 - ((s : ℝ) : ℂ)) = ((1 - (s : ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]

lemma comb_lt (s : I) {a b c d : ℝ} (h1 : a < c) (h2 : b < d) :
    (1 - s) * a + s * b < (1 - s) * c + s * d := by
  rcases eq_or_lt_of_le s.2.1 with h | h
  · rw [← h]; linarith
  · nlinarith [mul_lt_mul_of_pos_left h2 h, mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 s.2.2)]

lemma mono_perm {f : Fin m → ℝ} (hf : StrictMono f) (g : Equiv.Perm (Fin m))
    (hg : StrictMono (f ∘ g)) : g = 1 := by
  have h1 : StrictMono g := fun i j hij => hf.lt_iff_lt.1 (hg hij)
  have h2 : StrictMono.orderIsoOfSurjective g h1 g.surjective = OrderIso.refl _ :=
    Subsingleton.elim _ _
  ext j
  exact congrArg Fin.val (DFunLike.congr_fun h2 j)

end charts

/-- sorted configurations -/
def Srt (m : ℕ) : Set (Conf m) := {z | StrictMono fun j => (z.1 j).re}

lemma isOpen_re_lt {m : ℕ} (i j : Fin m) : IsOpen {z : Conf m | (z.1 i).re < (z.1 j).re} :=
  isOpen_lt (Complex.continuous_re.comp ((continuous_apply i).comp continuous_subtype_val))
    (Complex.continuous_re.comp ((continuous_apply j).comp continuous_subtype_val))

lemma isOpen_im_lt {m : ℕ} (i j : Fin m) : IsOpen {z : Conf m | (z.1 i).im < (z.1 j).im} :=
  isOpen_lt (Complex.continuous_im.comp ((continuous_apply i).comp continuous_subtype_val))
    (Complex.continuous_im.comp ((continuous_apply j).comp continuous_subtype_val))

lemma chart_Srt (m : ℕ) : Chart (Srt m) where
  op := by
    have : Srt m = ⋂ i : Fin m, ⋂ j : Fin m, {z | i < j → (z.1 i).re < (z.1 j).re} := by
      ext z; simp [Srt, StrictMono]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases h : i < j
    · simpa [h] using isOpen_re_lt i j
    · simp [h]
  conv := by
    intro z hz z' hz' s
    have h : StrictMono fun j =>
        ((1 - ((s : ℝ) : ℂ)) * z.1 j + ((s : ℝ) : ℂ) * z'.1 j).re := by
      intro i j hij
      simp only [re_comb]
      exact comb_lt s (hz hij) (hz' hij)
    exact ⟨⟨_, fun i j hij => h.injective (congrArg Complex.re hij)⟩, h, rfl⟩
  dis := fun z hz g hg => mono_perm (f := fun j => (z.1 j).re) hz g hg

/-- configurations sorted except that the points `k`, `k+1` are only ordered by height -/
def Brd (k : Fin n) : Set (Conf (n + 1)) :=
  {z | (∀ i j, i < j → ¬ (i = k.castSucc ∧ j = k.succ) → (z.1 i).re < (z.1 j).re) ∧
    (z.1 k.castSucc).im < (z.1 k.succ).im}

/-- number of points to the left -/
noncomputable def cnt {m : ℕ} (z : Fin m → ℂ) (x : ℝ) : ℕ :=
  (Finset.univ.filter fun j => (z j).re < x).card

lemma cnt_comp {m : ℕ} (z : Fin m → ℂ) (g : Equiv.Perm (Fin m)) (x : ℝ) :
    cnt (z ∘ g) x = cnt z x := by
  unfold cnt
  refine Finset.card_bij (fun j _ => g j) (by simp) (fun a _ b _ h => g.injective h) ?_
  intro b hb
  exact ⟨g.symm b, by simpa using hb, by simp⟩

lemma cnt_Brd {k : Fin n} {z : Conf (n + 1)} (hz : z ∈ Brd k) (i : Fin (n + 1))
    (h1 : i ≠ k.castSucc) (h2 : i ≠ k.succ) : cnt z.1 (z.1 i).re = i := by
  have : (Finset.univ.filter fun j => (z.1 j).re < (z.1 i).re) = Finset.univ.filter (· < i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_contra hcon
      rcases eq_or_lt_of_le (not_lt.1 hcon) with h3 | h3
      · rw [h3] at h; exact lt_irrefl _ h
      · have := hz.1 i j h3 fun h => h1 h.1
        linarith
    · intro h
      exact hz.1 j i h fun h => h2 h.2
  have h3 : Finset.univ.filter (· < i) = Finset.Iio i := by ext; simp
  rw [cnt, this, h3, Fin.card_Iio]

lemma cnt_Brd' {k : Fin n} {z : Conf (n + 1)} (hz : z ∈ Brd k) (i : Fin (n + 1))
    (hi : i = k.castSucc ∨ i = k.succ) :
    cnt z.1 (z.1 i).re = k ∨ cnt z.1 (z.1 i).re = k + 1 := by
  have h1 : (Finset.univ.filter fun j : Fin (n + 1) => (j : ℕ) < k) ⊆
      Finset.univ.filter fun j => (z.1 j).re < (z.1 i).re := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine hz.1 j i ?_ ?_
    · rcases hi with rfl | rfl <;> simp [Fin.lt_def] <;> omega
    · rintro ⟨rfl, -⟩; simp at hj
  have h2 : (Finset.univ.filter fun j => (z.1 j).re < (z.1 i).re) ⊆
      (Finset.univ.filter fun j : Fin (n + 1) => (j : ℕ) < k + 2).erase i := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hj ⊢
    refine ⟨by rintro rfl; exact lt_irrefl _ hj, ?_⟩
    by_contra hcon
    have : (z.1 i).re < (z.1 j).re := by
      refine hz.1 i j ?_ ?_
      · rcases hi with rfl | rfl <;> simp [Fin.lt_def] <;> omega
      · rintro ⟨-, rfl⟩; simp at hcon
    linarith
  have card : ∀ a : ℕ, a ≤ n + 1 →
      (Finset.univ.filter fun j : Fin (n + 1) => (j : ℕ) < a).card = a := by
    intro a ha
    rw [Fin.card_filter_val_lt]; omega
  have hk := k.2
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  rw [Finset.card_erase_of_mem (by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl <;> simp), card _ (by omega)] at c2
  rw [card _ (by omega)] at c1
  unfold cnt
  omega

lemma chart_Brd (k : Fin n) : Chart (Brd k) where
  op := by
    have h0 : Brd k = {z : Conf (n + 1) | ∀ i j, i < j → ¬ (i = k.castSucc ∧ j = k.succ) →
        (z.1 i).re < (z.1 j).re} ∩ {z | (z.1 k.castSucc).im < (z.1 k.succ).im} := rfl
    rw [h0]
    refine IsOpen.inter ?_ (isOpen_im_lt _ _)
    have : {z : Conf (n + 1) | ∀ i j, i < j → ¬ (i = k.castSucc ∧ j = k.succ) →
        (z.1 i).re < (z.1 j).re} = ⋂ i : Fin (n + 1), ⋂ j : Fin (n + 1),
          {z | i < j → ¬ (i = k.castSucc ∧ j = k.succ) → (z.1 i).re < (z.1 j).re} := by
      ext z; simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases h : i < j ∧ ¬ (i = k.castSucc ∧ j = k.succ)
    · convert isOpen_re_lt i j using 1
      ext z; exact ⟨fun h' => h' h.1 h.2, fun h' _ _ => h'⟩
    · convert isOpen_univ using 1
      ext z; exact ⟨fun _ => trivial, fun _ a b => absurd ⟨a, b⟩ h⟩
  conv := by
    intro z hz z' hz' s
    have h1 : ∀ i j, i < j → ¬ (i = k.castSucc ∧ j = k.succ) →
        ((1 - ((s : ℝ) : ℂ)) * z.1 i + ((s : ℝ) : ℂ) * z'.1 i).re <
        ((1 - ((s : ℝ) : ℂ)) * z.1 j + ((s : ℝ) : ℂ) * z'.1 j).re := by
      intro i j hij h
      simp only [re_comb]
      exact comb_lt s (hz.1 i j hij h) (hz'.1 i j hij h)
    have h2 : ((1 - ((s : ℝ) : ℂ)) * z.1 k.castSucc + ((s : ℝ) : ℂ) * z'.1 k.castSucc).im <
        ((1 - ((s : ℝ) : ℂ)) * z.1 k.succ + ((s : ℝ) : ℂ) * z'.1 k.succ).im := by
      simp only [im_comb]
      exact comb_lt s hz.2 hz'.2
    have h3 : ∀ i j, i < j →
        (1 - ((s : ℝ) : ℂ)) * z.1 i + ((s : ℝ) : ℂ) * z'.1 i ≠
        (1 - ((s : ℝ) : ℂ)) * z.1 j + ((s : ℝ) : ℂ) * z'.1 j := by
      intro i j hij e
      by_cases h : i = k.castSucc ∧ j = k.succ
      · obtain ⟨rfl, rfl⟩ := h; rw [e] at h2; exact lt_irrefl _ h2
      · have := h1 i j hij h; rw [e] at this; exact lt_irrefl _ this
    refine ⟨⟨fun j => (1 - ((s : ℝ) : ℂ)) * z.1 j + ((s : ℝ) : ℂ) * z'.1 j, fun i j hij => ?_⟩,
      ⟨h1, h2⟩, rfl⟩
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (h3 i j h)
    · exact h
    · exact absurd hij.symm (h3 j i h)
  dis := by
    intro z hz g hg
    have hfix : ∀ i, i ≠ k.castSucc → i ≠ k.succ → g i = i := by
      intro i h1 h2
      have a1 : cnt z.1 (z.1 (g i)).re = i := by
        rw [← cnt_comp z.1 g]; exact cnt_Brd hg i h1 h2
      by_cases h3 : g i = k.castSucc ∨ g i = k.succ
      · exfalso
        have h1' : (i : ℕ) ≠ k := fun h => h1 (Fin.ext h)
        have h2' : (i : ℕ) ≠ k + 1 := fun h => h2 (Fin.ext h)
        rcases cnt_Brd' hz (g i) h3 with h | h <;> omega
      · push Not at h3
        have := cnt_Brd hz (g i) h3.1 h3.2
        exact Fin.ext (this.symm.trans a1)
    have hpair : g k.castSucc = k.castSucc ∨ g k.castSucc = k.succ := by
      by_contra hcon
      push Not at hcon
      exact hcon.1 (g.injective (hfix _ hcon.1 hcon.2))
    have hpair' : g k.succ = k.castSucc ∨ g k.succ = k.succ := by
      by_contra hcon
      push Not at hcon
      exact hcon.2 (g.injective (hfix _ hcon.1 hcon.2))
    have hkk : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
    have hc : g k.castSucc = k.castSucc := by
      refine hpair.resolve_right fun h => ?_
      have h' : g k.succ = k.castSucc := hpair'.resolve_right fun h' =>
        hkk (g.injective (h.trans h'.symm))
      have h1 : (z.1 (g k.castSucc)).im < (z.1 (g k.succ)).im := hg.2
      rw [h, h'] at h1
      exact lt_asymm h1 hz.2
    have hs : g k.succ = k.succ := hpair'.resolve_left fun h =>
      hkk (g.injective (hc.trans h.symm))
    ext i
    by_cases h1 : i = k.castSucc
    · rw [h1, hc]; rfl
    by_cases h2 : i = k.succ
    · rw [h2, hs]; rfl
    rw [hfix i h1 h2]; rfl

lemma mem_V {m : ℕ} {z : Conf m} (h : Function.Injective fun j => (z.1 j).re) :
    (⟦z⟧ : UConf m) ∈ Im (Srt m) :=
  ⟨actP (Tuple.sort fun j => (z.1 j).re) z,
    (Tuple.monotone_sort fun j => (z.1 j).re).strictMono_of_injective (h.comp (Equiv.injective _)),
    mk_actP _ _⟩

lemma re_inj_of_V {m : ℕ} {z : Conf m} (h : (⟦z⟧ : UConf m) ∈ Im (Srt m)) :
    Function.Injective fun j => (z.1 j).re := by
  obtain ⟨y, hy, e⟩ := h
  obtain ⟨g, hg⟩ := Quotient.exact e
  have : (fun j => (z.1 j).re) = (fun j => (y.1 j).re) ∘ g := by funext j; rw [hg]; rfl
  rw [this]
  exact (StrictMono.injective hy).comp g.injective

/-- at most one pair of points on a common vertical line -/
def Y₀ (n : ℕ) : Set (UConf (n + 1)) := {q | q ∈ Im (Srt (n + 1)) ∨ ∃ k : Fin n, q ∈ Im (Brd k)}

lemma mem_Y₀ (z : Conf (n + 1)) (j : Fin (n + 1))
    (h : ∀ a b, a ≠ j → b ≠ j → (z.1 a).re = (z.1 b).re → a = b) :
    (⟦z⟧ : UConf (n + 1)) ∈ Y₀ n := by
  by_cases hinj : Function.Injective fun j => (z.1 j).re
  · exact Or.inl (mem_V hinj)
  right
  obtain ⟨g, hgm⟩ : ∃ g : Equiv.Perm (Fin (n + 1)),
      Monotone ((fun a => toLex ((z.1 a).re, (z.1 a).im)) ∘ g) :=
    ⟨_, Tuple.monotone_sort _⟩
  have hLinj : Function.Injective fun a => (toLex ((z.1 a).re, (z.1 a).im) : ℝ ×ₗ ℝ) := by
    intro a b hab
    have h1 := congrArg ofLex hab
    simp only [ofLex_toLex, Prod.mk.injEq] at h1
    exact z.2 (Complex.ext h1.1 h1.2)
  have hgs := hgm.strictMono_of_injective (hLinj.comp g.injective)
  have hlt : ∀ a b, a < b → (z.1 (g a)).re < (z.1 (g b)).re ∨
      ((z.1 (g a)).re = (z.1 (g b)).re ∧ (z.1 (g a)).im < (z.1 (g b)).im) := by
    intro a b hab
    have := hgs hab
    simpa [Prod.Lex.toLex_lt_toLex] using this
  have hle : ∀ a b, a < b → (z.1 (g a)).re ≤ (z.1 (g b)).re := fun a b hab =>
    (hlt a b hab).elim le_of_lt fun h => h.1.le
  obtain ⟨p, q, hpq, hre⟩ : ∃ p q, p < q ∧ (z.1 (g p)).re = (z.1 (g q)).re := by
    simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have hne' : g.symm a ≠ g.symm b := fun h => hne (g.symm.injective h)
    rcases lt_or_gt_of_ne hne' with h | h
    · exact ⟨_, _, h, by simpa using hab⟩
    · exact ⟨_, _, h, by simpa using hab.symm⟩
  have hj : ∀ a b, a < b → (z.1 (g a)).re = (z.1 (g b)).re → g a = j ∨ g b = j := by
    intro a b hab he
    by_contra hcon
    push Not at hcon
    exact hab.ne (g.injective (h _ _ hcon.1 hcon.2 he))
  have hne : ∀ a b, a < b → g a = j → g b ≠ j := fun a b hab h1 h2 =>
    hab.ne (g.injective (h1.trans h2.symm))
  have huniq : ∀ a b, a < b → (z.1 (g a)).re = (z.1 (g b)).re → a = p ∧ b = q := by
    intro a b hab he
    rcases hj a b hab he with h1 | h1 <;> rcases hj p q hpq hre with h2 | h2
    · have e1 : a = p := g.injective (h1.trans h2.symm)
      refine ⟨e1, g.injective (h _ _ (hne a b hab h1) (hne p q hpq h2) ?_)⟩
      rw [← he, ← hre, e1]
    · have e1 : a = q := g.injective (h1.trans h2.symm)
      have e2 : b = p := g.injective (h _ _ (hne a b hab h1)
        (fun h3 => hne p q hpq h3 h2) (by rw [← he, hre, e1]))
      rw [e1, e2] at hab
      exact absurd hab (lt_asymm hpq)
    · have e1 : b = p := g.injective (h1.trans h2.symm)
      have e2 : a = q := g.injective (h _ _ (fun h3 => hne a b hab h3 h1) (hne p q hpq h2)
        (by rw [he, ← hre, e1]))
      rw [e1, e2] at hab
      exact absurd hab (lt_asymm hpq)
    · have e1 : b = q := g.injective (h1.trans h2.symm)
      refine ⟨g.injective (h _ _ (fun h3 => hne a b hab h3 h1) (fun h3 => hne p q hpq h3 h2) ?_), e1⟩
      rw [he, hre, e1]
  have hcons : (q : ℕ) = p + 1 := by
    by_contra hcon
    have hpq' : (p : ℕ) < q := hpq
    have hq := q.2
    obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), (r : ℕ) = p + 1 := ⟨⟨p + 1, by omega⟩, rfl⟩
    have hpr : p < r := by rw [Fin.lt_def]; omega
    have hrq : r < q := by rw [Fin.lt_def]; omega
    have h1 := hle p r hpr
    have h2 := hle r q hrq
    exact hrq.ne (huniq p r hpr (le_antisymm h1 (by rw [hre]; exact h2))).2
  have hpn : (p : ℕ) < n := by have := q.2; omega
  refine ⟨⟨p, hpn⟩, actP g z, ⟨fun a b hab hn => ?_, ?_⟩, mk_actP _ _⟩
  · refine (hlt a b hab).resolve_right fun h3 => hn ?_
    obtain ⟨e1, e2⟩ := huniq a b hab h3.1
    exact ⟨e1.trans (Fin.ext rfl), e2.trans (Fin.ext hcons)⟩
  · have e1 : (⟨p, hpn⟩ : Fin n).castSucc = p := Fin.ext rfl
    have e2 : (⟨p, hpn⟩ : Fin n).succ = q := Fin.ext hcons.symm
    rw [e1, e2]
    exact ((hlt p q hpq).resolve_left fun h3 => h3.ne hre).2

/-! ### round charts -/

def Bal {m : ℕ} (c : Conf m) (ε : ℝ) : Set (Conf m) := {z | ∀ j, ‖z.1 j - c.1 j‖ < ε}

lemma chart_Bal {m : ℕ} (c : Conf m) (ε : ℝ) (hε : ∀ i j, i ≠ j → 4 * ε ≤ ‖c.1 i - c.1 j‖) :
    Chart (Bal c ε) where
  op := by
    have : Bal c ε = ⋂ j, {z | ‖z.1 j - c.1 j‖ < ε} := by ext; simp [Bal]
    rw [this]
    exact isOpen_iInter_of_finite fun j => isOpen_lt
      (((continuous_apply j).comp continuous_subtype_val).sub continuous_const).norm continuous_const
  conv := by
    intro z hz z' hz' s
    have h1 : ∀ j, ‖((1 - ((s : ℝ) : ℂ)) * z.1 j + ((s : ℝ) : ℂ) * z'.1 j) - c.1 j‖ < ε := by
      intro j
      have e : ((1 - ((s : ℝ) : ℂ)) * z.1 j + ((s : ℝ) : ℂ) * z'.1 j) - c.1 j =
          ((1 - (s : ℝ) : ℝ) : ℂ) * (z.1 j - c.1 j) + ((s : ℝ) : ℂ) * (z'.1 j - c.1 j) := by
        push_cast; ring
      rw [e]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg s.2.1,
        Real.norm_of_nonneg (by linarith [s.2.2] : (0 : ℝ) ≤ 1 - s)]
      have := comb_lt s (hz j) (hz' j)
      linarith
    refine ⟨⟨_, fun i j hij => ?_⟩, h1, rfl⟩
    by_contra hne
    have h2 := hε i j hne
    have e : c.1 i - c.1 j = (((1 - ((s : ℝ) : ℂ)) * z.1 j + ((s : ℝ) : ℂ) * z'.1 j) - c.1 j) -
        (((1 - ((s : ℝ) : ℂ)) * z.1 i + ((s : ℝ) : ℂ) * z'.1 i) - c.1 i) := by
      have hij' : (1 - ((s : ℝ) : ℂ)) * z.1 i + ((s : ℝ) : ℂ) * z'.1 i =
        (1 - ((s : ℝ) : ℂ)) * z.1 j + ((s : ℝ) : ℂ) * z'.1 j := hij
      rw [hij']; ring
    rw [e] at h2
    have h3 := norm_sub_le (((1 - ((s : ℝ) : ℂ)) * z.1 j + ((s : ℝ) : ℂ) * z'.1 j) - c.1 j)
      (((1 - ((s : ℝ) : ℂ)) * z.1 i + ((s : ℝ) : ℂ) * z'.1 i) - c.1 i)
    linarith [h1 i, h1 j, norm_nonneg ((1 - ((s : ℝ) : ℂ)) * z.1 i + ((s : ℝ) : ℂ) * z'.1 i - c.1 i)]
  dis := by
    intro z hz g hg
    ext j
    by_contra hne
    have hne' : g j ≠ j := fun h => hne (congrArg Fin.val h)
    have h2 := hε _ _ hne'
    have h1 : ‖z.1 (g j) - c.1 j‖ < ε := hg j
    have h3 := hz (g j)
    have e : c.1 (g j) - c.1 j = (z.1 (g j) - c.1 j) - (z.1 (g j) - c.1 (g j)) := by ring
    rw [e] at h2
    linarith [norm_sub_le (z.1 (g j) - c.1 j) (z.1 (g j) - c.1 (g j)),
      norm_nonneg (z.1 (g j) - c.1 j)]

lemma exists_rad {m : ℕ} (c : Conf m) :
    ∃ ε > 0, ∀ i j, i ≠ j → 4 * ε ≤ ‖c.1 i - c.1 j‖ := by
  have t1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 4 * ε ≤ ‖c.1 i - c.1 j‖ := by
    refine Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_
    by_cases h : i = j
    · simp [h]
    · have h1 : (0 : ℝ) < ‖c.1 i - c.1 j‖ / 4 := by
        have := norm_pos_iff.2 (sub_ne_zero.2 fun e => h (c.2 e)); positivity
      filter_upwards [Ioo_mem_nhdsGT h1] with ε hε _
      linarith [hε.2]
  obtain ⟨ε, h1, h2⟩ := (t1.and self_mem_nhdsWithin).exists
  exact ⟨ε, h2, h1⟩

/-- moving one point -/
lemma mover {B : Set (Conf (n + 1))} (hB : Chart B) (z z' : Conf (n + 1)) (hz : z ∈ B)
    (hz' : z' ∈ B) (j : Fin (n + 1)) (hag : ∀ i, i ≠ j → z.1 i = z'.1 i)
    (h : ∀ a b, a ≠ j → b ≠ j → (z.1 a).re = (z.1 b).re → a = b) :
    ∃ p : Path (⟦z⟧ : UConf (n + 1)) ⟦z'⟧, ∀ t, p t ∈ Im B ∧ p t ∈ Y₀ n := by
  obtain ⟨p, hp⟩ := hB.path z z' hz hz'
  refine ⟨p, fun t => ?_⟩
  obtain ⟨y, hy, e, hy'⟩ := hp t
  refine ⟨⟨y, hy, e.symm⟩, ?_⟩
  rw [e]
  have h1 : ∀ i, i ≠ j → y.1 i = z.1 i := by
    intro i hi
    rw [hy']
    show (1 - ((t : ℝ) : ℂ)) * z.1 i + ((t : ℝ) : ℂ) * z'.1 i = z.1 i
    rw [← hag i hi]; ring
  exact mem_Y₀ y j fun a b ha hb hab => h a b ha hb (by rwa [h1 a ha, h1 b hb] at hab)

/-- moving the points one after the other -/
lemma chain (c : Conf (n + 1)) (ε : ℝ) (hε : ∀ i j, i ≠ j → 4 * ε ≤ ‖c.1 i - c.1 j‖)
    (u v : Conf (n + 1)) (hu : u ∈ Bal c ε) (hv : v ∈ Bal c ε)
    (hu' : Function.Injective fun j => (u.1 j).re) (hv' : Function.Injective fun j => (v.1 j).re)
    (huv : ∀ a b, (u.1 a).re ≠ (v.1 b).re) :
    ∃ p : Path (⟦u⟧ : UConf (n + 1)) ⟦v⟧, ∀ t, p t ∈ Im (Bal c ε) ∧ p t ∈ Y₀ n := by
  let F : ℕ → Fin (n + 1) → ℂ := fun j i => if (i : ℕ) < j then v.1 i else u.1 i
  have hF : ∀ j, Function.Injective fun i => (F j i).re := by
    intro j a b hab
    simp only [F] at hab
    split_ifs at hab
    · exact hv' hab
    · exact absurd hab.symm (huv _ _)
    · exact absurd hab (huv _ _)
    · exact hu' hab
  let M : ℕ → Conf (n + 1) := fun j => ⟨F j, fun a b hab => hF j (congrArg Complex.re hab)⟩
  have hM : ∀ j, M j ∈ Bal c ε := by
    intro j i
    show ‖F j i - c.1 i‖ < ε
    simp only [F]
    split_ifs
    · exact hv i
    · exact hu i
  have key : ∀ j : ℕ, j ≤ n + 1 →
      ∃ p : Path (⟦u⟧ : UConf (n + 1)) ⟦M j⟧, ∀ t, p t ∈ Im (Bal c ε) ∧ p t ∈ Y₀ n := by
    intro j
    induction j with
    | zero =>
      intro _
      have : M 0 = u := by apply Subtype.ext; funext i; simp [M, F]
      rw [this]
      exact ⟨Path.refl _, fun t => ⟨⟨u, hu, rfl⟩, Or.inl (mem_V hu')⟩⟩
    | succ j ih =>
      intro hj
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨q, hq⟩ := mover (chart_Bal c ε hε) (M j) (M (j + 1)) (hM _) (hM _) ⟨j, by omega⟩
        (by
          intro i hi
          have hi' : (i : ℕ) ≠ j := fun h => hi (Fin.ext h)
          show F j i = F (j + 1) i
          simp only [F]
          by_cases h : (i : ℕ) < j
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)])
        (fun a b _ _ hab => hF j hab)
      exact ⟨p.trans q, fun t => ⟨mem_trans (S := Im (Bal c ε)) (fun t => (hp t).1)
        (fun t => (hq t).1) t, mem_trans (S := Y₀ n) (fun t => (hp t).2) (fun t => (hq t).2) t⟩⟩
  have hend : M (n + 1) = v := by
    apply Subtype.ext; funext i
    show F (n + 1) i = v.1 i
    simp only [F]; rw [if_pos i.2]
  have h := key (n + 1) le_rfl
  rwa [hend] at h

lemma ball_connect (c : Conf (n + 1)) (ε : ℝ) (hε : ∀ i j, i ≠ j → 4 * ε ≤ ‖c.1 i - c.1 j‖)
    (y y' : UConf (n + 1)) (hy : y ∈ Im (Srt (n + 1))) (hy' : y' ∈ Im (Srt (n + 1)))
    (hyB : y ∈ Im (Bal c ε)) (hyB' : y' ∈ Im (Bal c ε)) :
    ∃ p : Path y y', ∀ t, p t ∈ Im (Bal c ε) ∧ p t ∈ Y₀ n := by
  obtain ⟨u, hu, rfl⟩ := hyB
  obtain ⟨v, hv, rfl⟩ := hyB'
  have hu' := re_inj_of_V hy
  have hv' := re_inj_of_V hy'
  have e1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, ‖v.1 j + δ - c.1 j‖ < ε := by
    refine Filter.eventually_all.2 fun j => ?_
    have h1 : Continuous fun δ : ℝ => ‖v.1 j + δ - c.1 j‖ := by fun_prop
    refine (h1.continuousAt.eventually_lt continuousAt_const ?_).filter_mono nhdsWithin_le_nhds
    simpa using hv j
  have e2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ a b, (u.1 a).re ≠ (v.1 b).re + δ := by
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    rcases le_or_gt ((u.1 a).re - (v.1 b).re) 0 with h | h
    · filter_upwards [self_mem_nhdsWithin] with δ hδ e
      have : 0 < δ := hδ
      linarith
    · filter_upwards [Ioo_mem_nhdsGT h] with δ hδ e
      linarith [hδ.2]
  obtain ⟨δ, h1, h2⟩ := (e1.and e2).exists
  let v' : Conf (n + 1) := shift δ v
  have hv'' : Function.Injective fun j => (v'.1 j).re := by
    intro a b hab
    have : (v.1 a + δ).re = (v.1 b + δ).re := hab
    simp only [Complex.add_re, Complex.ofReal_re] at this
    exact hv' (by simp only; linarith)
  obtain ⟨p, hp⟩ := chain c ε hε u v' hu h1 hu' hv'' (fun a b h => h2 a b (by
    have : (v'.1 b).re = (v.1 b + δ).re := rfl
    rw [this, Complex.add_re, Complex.ofReal_re] at h; exact h))
  obtain ⟨q, hq⟩ := (chart_Bal c ε hε).path v' v h1 hv
  have hq' : ∀ t, q t ∈ Im (Bal c ε) ∧ q t ∈ Y₀ n := by
    intro t
    obtain ⟨y, hy, e, hy'⟩ := hq t
    refine ⟨⟨y, hy, e.symm⟩, Or.inl ?_⟩
    rw [e]
    refine mem_V fun a b hab => hv' ?_
    simp only [hy', re_comb] at hab
    have e3 : ∀ a, (v'.1 a).re = (v.1 a).re + δ := fun a => by
      show (v.1 a + δ).re = _
      rw [Complex.add_re, Complex.ofReal_re]
    rw [e3, e3] at hab
    simp only
    linarith
  exact ⟨p.trans q, fun t => ⟨mem_trans (S := Im (Bal c ε)) (fun t => (hp t).1)
    (fun t => (hq' t).1) t, mem_trans (S := Y₀ n) (fun t => (hp t).2) (fun t => (hq' t).2) t⟩⟩

/-- generic configurations are dense, along short straight paths -/
lemma dense_V {m : ℕ} (O : Set (Conf m)) (hO : IsOpen O) (z : Conf m) (hz : z ∈ O) :
    ∃ y ∈ Im (Srt m), ∃ r : Path y (⟦z⟧ : UConf m), ∀ t, r t ∈ Im O := by
  have hO' : IsOpen (Subtype.val '' O) := (isOpen_inj m).isOpenMap_subtype_val _ hO
  let L : ℝ → Fin m → ℂ := fun s j => z.1 j + ((s * (j : ℕ) : ℝ) : ℂ)
  have hL : Continuous L := by unfold L; fun_prop
  have hL0 : L 0 = z.1 := by funext j; simp [L]
  have e1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), L s ∈ Subtype.val '' O := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((hO'.preimage hL).mem_nhds ?_)
    show L 0 ∈ (Subtype.val '' O : Set (Fin m → ℂ))
    rw [hL0]; exact ⟨z, hz, rfl⟩
  have e2 : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ a b : Fin m, a < b → (L s a).re ≠ (L s b).re := by
    refine Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => ?_
    by_cases hab : a < b
    · have hab' : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast hab
      have key : ∀ s : ℝ, (L s a).re = (L s b).re →
          s * (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) = (z.1 a).re - (z.1 b).re := by
        intro s h
        simp only [L, Complex.add_re, Complex.ofReal_re] at h
        linarith
      rcases le_or_gt ((z.1 a).re - (z.1 b).re) 0 with h | h
      · filter_upwards [self_mem_nhdsWithin] with s hs _ e
        have hs' : 0 < s := hs
        have := key s e
        nlinarith [mul_pos hs' (sub_pos.2 hab')]
      · have h3 : 0 < ((z.1 a).re - (z.1 b).re) / (((b : ℕ) : ℝ) - ((a : ℕ) : ℝ)) :=
          div_pos h (sub_pos.2 hab')
        filter_upwards [Ioo_mem_nhdsGT h3] with s hs _ e
        have h4 := (lt_div_iff₀ (sub_pos.2 hab')).1 hs.2
        rw [key s e] at h4
        exact lt_irrefl _ h4
    · simp [hab]
  obtain ⟨s₀, hs₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (e1.and e2)
  have hs₀' : 0 < s₀ := hs₀
  have hgen : ∀ s, 0 < s → s < s₀ → Function.Injective fun j => (L s j).re := by
    intro s h1 h2 a b hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd hab ((hsub ⟨h1, h2⟩).2 a b h)
    · exact h
    · exact absurd hab.symm ((hsub ⟨h1, h2⟩).2 b a h)
  have hmem : ∀ s, 0 ≤ s → s < s₀ → ∃ y ∈ O, y.1 = L s := by
    intro s h1 h2
    rcases eq_or_lt_of_le h1 with h | h
    · exact ⟨z, hz, by rw [← h, hL0]⟩
    · exact (hsub ⟨h, h2⟩).1
  choose y hy hy' using fun t : I => hmem ((1 - t) * (s₀ / 2))
    (mul_nonneg (by linarith [t.2.2]) (by linarith)) (by nlinarith [t.2.1, t.2.2])
  have hc : Continuous y := by
    refine continuous_induced_rng.2 ?_
    have : (Subtype.val ∘ y) = fun t : I => L ((1 - t) * (s₀ / 2)) := funext hy'
    rw [this]; exact hL.comp (by fun_prop)
  refine ⟨⟦y 0⟧, mem_V ?_, ⟨⟨fun t => ⟦y t⟧, continuous_quotient_mk'.comp hc⟩, rfl, ?_⟩,
    fun t => ⟨y t, hy t, rfl⟩⟩
  · rw [hy']
    simpa using hgen (s₀ / 2) (by linarith) (by linarith)
  · show (⟦y 1⟧ : UConf m) = ⟦z⟧
    congr 1; apply Subtype.ext; rw [hy']; simp [hL0]

/-- every loop based at a generic configuration can be put in general position -/
lemma general_position (w : Conf (n + 1)) (hw : StrictMono fun j => (w.1 j).re)
    (l : Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧) :
    ∃ l' : Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧, (∀ t, l' t ∈ Y₀ n) ∧ cl l = cl l' := by
  refine dense_gen (ι := {p : Conf (n + 1) × ℝ // ∀ i j, i ≠ j → 4 * p.2 ≤ ‖p.1.1 i - p.1.1 j‖})
    (Im (Srt (n + 1))) (Y₀ n) (fun p => Im (Bal p.1.1 p.1.2))
    (fun p => Im_open (chart_Bal _ _ p.2).op) ?_ ⟨w, hw, rfl⟩ (fun q hq => Or.inl hq)
    (fun p => (chart_Bal _ _ p.2).nice)
    (fun p y hy y' hy' h h' => ball_connect _ _ p.2 y y' hy hy' h h') ?_ l
  · intro x
    induction x using Quotient.inductionOn with
    | h z =>
      obtain ⟨ε, hε, h⟩ := exists_rad z
      exact ⟨⟨(z, ε), h⟩, z, fun j => by rw [sub_self, norm_zero]; exact hε, rfl⟩
  · rintro p q x ⟨z, hz, rfl⟩ hq
    obtain ⟨y, hy, r, hr⟩ := dense_V
      (Bal p.1.1 p.1.2 ∩ (fun z : Conf (n + 1) => (⟦z⟧ : UConf (n + 1))) ⁻¹' Im (Bal q.1.1 q.1.2))
      ((chart_Bal _ _ p.2).op.inter
        ((Im_open (chart_Bal _ _ q.2).op).preimage continuous_quotient_mk')) z ⟨hz, hq⟩
    refine ⟨y, hy, r, fun t => ?_⟩
    obtain ⟨v, ⟨hv1, hv2⟩, e⟩ := hr t
    exact ⟨⟨v, hv1, e⟩, by rw [← e]; exact hv2⟩

/-! ### the bridges -/

lemma Chart.inter_re {m : ℕ} {C : Set (Conf m)} (h : Chart C) (a b : Fin m) :
    Chart (C ∩ {z | (z.1 a).re < (z.1 b).re}) where
  op := h.op.inter (isOpen_re_lt a b)
  conv := by
    rintro z ⟨hz, hz2⟩ z' ⟨hz', hz2'⟩ s
    obtain ⟨y, hy, e⟩ := h.conv z hz z' hz' s
    refine ⟨y, ⟨hy, ?_⟩, e⟩
    show (y.1 a).re < (y.1 b).re
    simp only [e, re_comb]
    exact comb_lt s hz2 hz2'
  dis := fun z hz g hg => h.dis z hz.1 g hg.1

lemma Brd_re_inj {k : Fin n} {z : Conf (n + 1)}
    (hz : ∀ i j, i < j → ¬ (i = k.castSucc ∧ j = k.succ) → (z.1 i).re < (z.1 j).re)
    (h : (z.1 k.castSucc).re ≠ (z.1 k.succ).re) : Function.Injective fun j => (z.1 j).re := by
  have key : ∀ i j, i < j → (z.1 i).re ≠ (z.1 j).re := by
    intro i j hij
    by_cases hp : i = k.castSucc ∧ j = k.succ
    · obtain ⟨rfl, rfl⟩ := hp; exact h
    · exact (hz i j hij hp).ne
  intro i j hij
  rcases lt_trichotomy i j with h1 | h1 | h1
  · exact absurd hij (key i j h1)
  · exact h1
  · exact absurd hij.symm (key j i h1)

lemma cnt_tie {k : Fin n} {z : Conf (n + 1)} (hz : z ∈ Brd k)
    (h : (z.1 k.castSucc).re = (z.1 k.succ).re) : cnt z.1 (z.1 k.castSucc).re = k := by
  have h1 : (Finset.univ.filter fun j => (z.1 j).re < (z.1 k.castSucc).re) =
      Finset.univ.filter fun j : Fin (n + 1) => (j : ℕ) < k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj
      by_contra hcon
      by_cases e1 : j = k.castSucc
      · rw [e1] at hj; exact lt_irrefl _ hj
      by_cases e2 : j = k.succ
      · rw [e2, h] at hj; exact lt_irrefl _ hj
      have h2 : k.castSucc < j := by
        rw [Fin.lt_def, Fin.val_castSucc]
        have : (j : ℕ) ≠ k := fun h => e1 (Fin.ext h)
        omega
      have := hz.1 _ _ h2 fun h => e2 h.2
      linarith
    · intro hj
      refine hz.1 j _ (by rw [Fin.lt_def, Fin.val_castSucc]; exact hj) ?_
      rintro ⟨rfl, -⟩; simp at hj
  rw [cnt, h1, Fin.card_filter_val_lt]
  have := k.2
  omega

lemma Brd_inter {k l : Fin n} (hkl : k ≠ l) : Im (Brd k) ∩ Im (Brd l) ⊆ Im (Srt (n + 1)) := by
  rintro q ⟨⟨z, hz, rfl⟩, ⟨z', hz', e⟩⟩
  by_cases h1 : (z.1 k.castSucc).re = (z.1 k.succ).re
  swap
  · exact mem_V (Brd_re_inj hz.1 h1)
  by_cases h2 : (z'.1 l.castSucc).re = (z'.1 l.succ).re
  swap
  · rw [← e]; exact mem_V (Brd_re_inj hz'.1 h2)
  exfalso
  obtain ⟨g, hg⟩ := Quotient.exact e.symm
  have hval : ∀ j, z'.1 (g.symm j) = z.1 j := fun j => by rw [hg]; simp
  have hne : g.symm k.castSucc ≠ g.symm k.succ := fun h =>
    Fin.castSucc_lt_succ.ne (g.symm.injective h)
  have hre : (z'.1 (g.symm k.castSucc)).re = (z'.1 (g.symm k.succ)).re := by
    rw [hval, hval, h1]
  have hmem : (z'.1 (g.symm k.castSucc)).re = (z'.1 l.castSucc).re := by
    rcases lt_or_gt_of_ne hne with h | h
    · by_cases hp : g.symm k.castSucc = l.castSucc ∧ g.symm k.succ = l.succ
      · rw [hp.1]
      · exact absurd hre (hz'.1 _ _ h hp).ne
    · by_cases hp : g.symm k.succ = l.castSucc ∧ g.symm k.castSucc = l.succ
      · rw [hp.2, h2]
      · exact absurd hre.symm (hz'.1 _ _ h hp).ne
  have c1 := cnt_tie hz h1
  have c2 := cnt_tie hz' h2
  rw [← hmem, hval, hg, cnt_comp, c1] at c2
  exact hkl (Fin.ext c2)

section twist
variable (w : Conf (n + 1)) (hw : StrictMono fun j => (w.1 j).re) (k : Fin n)

noncomputable def hT (t : ℝ) : Conf (n + 1) := ⟨halfTwist w.1 k t, halfTwist_inj w.1 hw k t⟩

lemma hT_cont : Continuous (hT w hw k) :=
  ((halfTwist_continuous k).comp (continuous_const.prodMk continuous_id)).subtype_mk _

lemma hT_re (t : ℝ) :
    ((hT w hw k t).1 k.castSucc).re = ((w.1 k.castSucc).re + (w.1 k.succ).re) / 2 -
      Real.cos (Real.pi * t) * ((w.1 k.succ).re - (w.1 k.castSucc).re) / 2 ∧
    ((hT w hw k t).1 k.succ).re = ((w.1 k.castSucc).re + (w.1 k.succ).re) / 2 +
      Real.cos (Real.pi * t) * ((w.1 k.succ).re - (w.1 k.castSucc).re) / 2 := by
  have h2 : ∀ z : ℂ, (z / 2).re = z.re / 2 := fun z => by simp
  constructor
  · show (halfTwist w.1 k t k.castSucc).re = _
    rw [halfTwist_left, Complex.sub_re, h2, h2, U_re, Complex.add_re, Complex.sub_re]
  · show (halfTwist w.1 k t k.succ).re = _
    rw [halfTwist_right, Complex.add_re, h2, h2, U_re, Complex.add_re, Complex.sub_re]

lemma hT_im (t : ℝ) : ((hT w hw k t).1 k.succ).im - ((hT w hw k t).1 k.castSucc).im =
    Real.cos (Real.pi * t) * (w.1 k.succ - w.1 k.castSucc).im +
      Real.sin (Real.pi * t) * (w.1 k.succ - w.1 k.castSucc).re := by
  have h2 : ∀ z : ℂ, (z / 2).im = z.im / 2 := fun z => by simp
  show (halfTwist w.1 k t k.succ).im - (halfTwist w.1 k t k.castSucc).im = _
  rw [halfTwist_left, halfTwist_right, Complex.sub_im, Complex.add_im, h2, h2, U_im]
  ring

lemma hT_out (t : ℝ) (i j : Fin (n + 1)) (hij : i < j) (hp : ¬ (i = k.castSucc ∧ j = k.succ)) :
    ((hT w hw k t).1 i).re < ((hT w hw k t).1 j).re := by
  have hlt : (w.1 k.castSucc).re < (w.1 k.succ).re := hw Fin.castSucc_lt_succ
  have hc1 := Real.cos_le_one (Real.pi * t)
  have hc2 := Real.neg_one_le_cos (Real.pi * t)
  obtain ⟨r1, r2⟩ := hT_re w hw k t
  have hstrip : ∀ l, l = k.castSucc ∨ l = k.succ →
      (w.1 k.castSucc).re ≤ ((hT w hw k t).1 l).re ∧ ((hT w hw k t).1 l).re ≤ (w.1 k.succ).re := by
    rintro l (rfl | rfl)
    · rw [r1]; constructor <;> nlinarith
    · rw [r2]; constructor <;> nlinarith
  have hother : ∀ l, ¬ (l = k.castSucc ∨ l = k.succ) → (hT w hw k t).1 l = w.1 l := by
    intro l hl
    push Not at hl
    exact halfTwist_other w.1 k t l hl.1 hl.2
  have hij' : (i : ℕ) < j := hij
  by_cases hi : i = k.castSucc ∨ i = k.succ <;> by_cases hj : j = k.castSucc ∨ j = k.succ
  · exfalso
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact lt_irrefl _ hij
    · exact hp ⟨rfl, rfl⟩
    · simp at hij'
    · exact lt_irrefl _ hij
  · rw [hother j hj]
    have h1 : k.succ < j := by
      push Not at hj
      have a1 : (j : ℕ) ≠ k := fun h => hj.1 (Fin.ext h)
      have a2 : (j : ℕ) ≠ k + 1 := fun h => hj.2 (Fin.ext h)
      rw [Fin.lt_def, Fin.val_succ]
      rcases hi with rfl | rfl <;> simp at hij' <;> omega
    exact (hstrip i hi).2.trans_lt (hw h1)
  · rw [hother i hi]
    have h1 : i < k.castSucc := by
      push Not at hi
      have a1 : (i : ℕ) ≠ k := fun h => hi.1 (Fin.ext h)
      have a2 : (i : ℕ) ≠ k + 1 := fun h => hi.2 (Fin.ext h)
      rw [Fin.lt_def, Fin.val_castSucc]
      rcases hj with rfl | rfl <;> simp at hij' <;> omega
    exact (hw h1).trans_le (hstrip j hj).1
  · rw [hother i hi, hother j hj]; exact hw hij

lemma hT_V (t : ℝ) (h : Real.cos (Real.pi * t) ≠ 0) :
    (⟦hT w hw k t⟧ : UConf (n + 1)) ∈ Im (Srt (n + 1)) := by
  have hlt : (w.1 k.castSucc).re < (w.1 k.succ).re := hw Fin.castSucc_lt_succ
  refine mem_V (Brd_re_inj (hT_out w hw k t) ?_)
  obtain ⟨r1, r2⟩ := hT_re w hw k t
  rw [r1, r2]
  intro e
  have : Real.cos (Real.pi * t) * ((w.1 k.succ).re - (w.1 k.castSucc).re) = 0 := by linarith
  exact (mul_ne_zero h (sub_pos.2 hlt).ne') this

lemma hT_dec (τ : Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧) (hτ : ∀ t : I, τ t = ⟦hT w hw k t⟧) :
    ∃ (a b : UConf (n + 1)) (u : Path (⟦w⟧ : UConf (n + 1)) a) (v : Path a b) (x : Path b ⟦w⟧),
      a ∈ Im (Brd k ∩ {z | (z.1 k.castSucc).re < (z.1 k.succ).re}) ∧
      b ∈ Im (Brd k ∩ {z | (z.1 k.succ).re < (z.1 k.castSucc).re}) ∧
      (∀ t, u t ∈ Im (Srt (n + 1))) ∧ (∀ t, v t ∈ Im (Brd k)) ∧ (∀ t, x t ∈ Im (Srt (n + 1))) ∧
      cl τ = CategoryTheory.CategoryStruct.comp (cl u)
        (CategoryTheory.CategoryStruct.comp (cl v) (cl x)) := by
  have hlt : (w.1 k.castSucc).re < (w.1 k.succ).re := hw Fin.castSucc_lt_succ
  have hpi := Real.pi_pos
  have hhalf : hT w hw k (1 / 2) ∈ Brd k := by
    refine ⟨hT_out w hw k _, ?_⟩
    have h1 := hT_im w hw k (1 / 2)
    have e : Real.pi * (1 / 2) = Real.pi / 2 := by ring
    rw [e, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.sub_re] at h1
    linarith
  obtain ⟨e, he, hball⟩ := Metric.mem_nhds_iff.1
    (((chart_Brd k).op.preimage (hT_cont w hw k)).mem_nhds hhalf)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = min (e / 2) (1 / 4) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact lt_min (by linarith) (by norm_num)
  have hκ1 : κ ≤ 1 / 4 := by rw [hκ]; exact min_le_right _ _
  have hκ2 : κ < e := by rw [hκ]; exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨t₁, ht₁⟩ : ∃ t : I, (t : ℝ) = 1 / 2 - κ := ⟨⟨1 / 2 - κ, by linarith, by linarith⟩, rfl⟩
  obtain ⟨t₂, ht₂⟩ : ∃ t : I, (t : ℝ) = 1 / 2 + κ := ⟨⟨1 / 2 + κ, by linarith, by linarith⟩, rfl⟩
  have h12 : t₁ ≤ t₂ := by show (t₁ : ℝ) ≤ t₂; rw [ht₁, ht₂]; linarith
  have hin : ∀ s : I, t₁ ≤ s → s ≤ t₂ → hT w hw k s ∈ Brd k := by
    intro s h1 h2
    have h1' : (t₁ : ℝ) ≤ s := h1
    have h2' : (s : ℝ) ≤ t₂ := h2
    rw [ht₁] at h1'; rw [ht₂] at h2'
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcp : ∀ s : I, s ≤ t₁ → 0 < Real.cos (Real.pi * s) := by
    intro s h1
    have h1' : (s : ℝ) ≤ t₁ := h1
    rw [ht₁] at h1'
    have := s.2.1
    exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hcn : ∀ s : I, t₂ ≤ s → Real.cos (Real.pi * s) < 0 := by
    intro s h1
    have h1' : (t₂ : ℝ) ≤ s := h1
    rw [ht₂] at h1'
    have := s.2.2
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  obtain ⟨u, v, x, huvx, hu, hv, hx⟩ := cut τ t₁ t₂ h12
  refine ⟨τ t₁, τ t₂, u, v, x, ?_, ?_, ?_, ?_, ?_, huvx⟩
  · refine ⟨_, ⟨hin t₁ le_rfl h12, ?_⟩, (hτ t₁).symm⟩
    show ((hT w hw k t₁).1 k.castSucc).re < ((hT w hw k t₁).1 k.succ).re
    obtain ⟨r1, r2⟩ := hT_re w hw k t₁
    rw [r1, r2]
    linarith [mul_pos (hcp t₁ le_rfl) (sub_pos.2 hlt)]
  · refine ⟨_, ⟨hin t₂ h12 le_rfl, ?_⟩, (hτ t₂).symm⟩
    show ((hT w hw k t₂).1 k.succ).re < ((hT w hw k t₂).1 k.castSucc).re
    obtain ⟨r1, r2⟩ := hT_re w hw k t₂
    rw [r1, r2]
    linarith [mul_neg_of_neg_of_pos (hcn t₂ le_rfl) (sub_pos.2 hlt)]
  · intro t
    obtain ⟨s, hs, e⟩ := hu t
    rw [e, hτ]; exact hT_V w hw k s (hcp s hs).ne'
  · intro t
    obtain ⟨s, hs1, hs2, e⟩ := hv t
    rw [e, hτ]; exact ⟨_, hin s hs1 hs2, rfl⟩
  · intro t
    obtain ⟨s, hs, e⟩ := hx t
    rw [e, hτ]; exact hT_V w hw k s (hcn s hs).ne

end twist

/-- **Artin generation.** The half twists generate the braid group. -/
theorem half_gen (w : Conf (n + 1)) (hw : StrictMono fun j => (w.1 j).re)
    (τ : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧)
    (hτ : ∀ k, ∀ t : I, τ k t = ⟦⟨halfTwist w.1 k t, halfTwist_inj w.1 hw k t⟩⟧) :
    Subgroup.closure (Set.range fun k =>
      (FundamentalGroup.fromPath ⟦τ k⟧ : FundamentalGroup (UConf (n + 1)) ⟦w⟧)) = ⊤ := by
  have hdec := fun k => hT_dec w hw k (τ k) (hτ k)
  choose a b u v x ha hb hu hv hx hdec using hdec
  rw [eq_top_iff]
  intro l _
  induction l using Quotient.inductionOn with | h l => ?_
  obtain ⟨l', hl', e⟩ := general_position w hw l
  have key := generation_path (Im (Srt (n + 1))) (fun k => Im (Brd k))
    (fun k => Im (Brd k ∩ {z | (z.1 k.succ).re < (z.1 k.castSucc).re}))
    (fun k => Im (Brd k ∩ {z | (z.1 k.castSucc).re < (z.1 k.succ).re}))
    (Im_open (chart_Srt _).op) (fun k => Im_open (chart_Brd k).op) ⟨w, hw, rfl⟩
    (chart_Srt _).nice (fun k => (chart_Brd k).nice) (fun k l h => Brd_inter h)
    (by
      rintro k q ⟨⟨z, hz, rfl⟩, h⟩
      have h1 := re_inj_of_V h
      have h2 : (z.1 k.castSucc).re ≠ (z.1 k.succ).re := fun h =>
        Fin.castSucc_lt_succ.ne (h1 h)
      rcases lt_or_gt_of_ne h2 with h3 | h3
      · exact Or.inr ⟨z, ⟨hz, h3⟩, rfl⟩
      · exact Or.inl ⟨z, ⟨hz, h3⟩, rfl⟩)
    (by
      rintro k q ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, mem_V (Brd_re_inj hz.1 (ne_of_gt h))⟩)
    (by
      rintro k q ⟨z, ⟨hz, h⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, mem_V (Brd_re_inj hz.1 (ne_of_lt h))⟩)
    (fun k => ((chart_Brd k).inter_re _ _).nice) (fun k => ((chart_Brd k).inter_re _ _).nice)
    a b ha hb τ u v x hu hv hx hdec l' hl'
  have e' : (FundamentalGroup.fromPath ⟦l⟧ : FundamentalGroup (UConf (n + 1)) ⟦w⟧) =
      FundamentalGroup.fromPath ⟦l'⟧ := e
  show (FundamentalGroup.fromPath ⟦l⟧ : FundamentalGroup (UConf (n + 1)) ⟦w⟧) ∈ _
  rw [e']; exact key

/-! ### C: real lines -/

theorem partC [NeZero n] {R : C(Compl n, UConf (n + 1))}
    (hR : ∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1) : RealLineClaim R := by
  refine ⟨exists_real_line, ?_⟩
  rintro b r ⟨hr, hb, hcard⟩
  replace hb : f b = g r := hb
  obtain ⟨ξ, hξ, -⟩ := exists_crit hr
  have hrange := range_p hr hb hξ
  have hinj := p_inj _ hrange hcard
  have hb0 : (b 0).im = 0 := b_real hb
  set p : Fin n → ℂ := fun k => b 0 - (g r).eval (ξ k : ℂ) with hp
  have hpim : ∀ k, (p k).im = 0 := by
    intro k; simp only [hp]; rw [g_real, Complex.sub_im, hb0, Complex.ofReal_im, sub_zero]
  have hpn : ∀ k, ‖p k - b 0‖ = ‖(g r).eval (ξ k : ℂ)‖ := by
    intro k; simp only [hp]; rw [sub_sub_cancel_left, norm_neg]
  have hpb : ∀ k, p k ≠ b 0 := by
    intro k h0
    have h1 := hpn k
    rw [h0, sub_self, norm_zero] at h1
    exact g_crit_ne hr hξ k (norm_eq_zero.1 h1.symm)
  have hreal : ∀ c ∈ Punct b, c.im = 0 := by
    intro c hc; rw [← hrange] at hc; obtain ⟨k, rfl⟩ := hc; exact hpim k
  have hup : ∀ c : ℂ, 0 < c.im → c ∉ Punct b := fun c hc h0 => hc.ne' (hreal c h0)
  refine ⟨p, hinj, hrange, hpim, hpb, fun c₀ hc₀ hnear => ?_⟩
  have hc := hup c₀ hc₀
  have hrinj : Function.Injective fun j => (r j : ℂ) :=
    Complex.ofReal_injective.comp hr.injective
  have hb0P : b 0 ∉ Punct b := by
    intro h0; rw [← hrange] at h0; obtain ⟨k, hk⟩ := h0; exact hpb k hk
  -- the base configuration
  have hc1 : ∀ t : I, b 0 + ((t : ℝ) : ℂ) * (c₀ - b 0) ∉ Punct b := by
    intro t
    rcases eq_or_lt_of_le t.2.1 with h | h
    · rw [← h]; simpa using hb0P
    · apply hup
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, hb0]
      have := mul_pos h hc₀
      linarith
  let c1 : C(I, {c : ℂ // c ∉ Punct b}) :=
    ⟨fun t => ⟨b 0 + ((t : ℝ) : ℂ) * (c₀ - b 0), hc1 t⟩, by fun_prop⟩
  have hc1v : ∀ t, (c1 t : ℂ) = b 0 + ((t : ℝ) : ℂ) * (c₀ - b 0) := fun t => rfl
  obtain ⟨z1, hz10, hz1R, hz1P⟩ := lift_line hR hb c1 ⟨fun j => (r j : ℂ), hrinj⟩ (by
    rw [hR]
    show f (line b _) = _
    rw [line_f, hb, hc1v]; simp [g])
  have hmono0 : StrictMono fun j => ((z1 0).1 j).re := by
    rw [hz10]; simpa using hr
  have hz1mono : ∀ t, StrictMono fun j => ((z1 t).1 j).re := by
    refine track_mono z1 (fun t i j hij => ?_) hmono0
    rcases eq_or_lt_of_le t.2.1 with h | h
    · have : t = 0 := Subtype.ext h.symm
      rw [this]; exact fun h' => hij (hmono0.injective h')
    · refine re_ne hb0 ?_ (hz1P t) (z1 t).2 hij
      rw [hc1v, Complex.add_im, Complex.im_ofReal_mul, Complex.sub_im, hb0]
      have := mul_pos h hc₀
      exact ne_of_gt (by linarith)
  have hz1side : ∀ k t, Side (ξ k) k (z1 t).1 := by
    intro k
    refine track_side z1 (ξ k) k (fun t j => ?_) ?_
    · refine re_ne_crit (g_crit_ne hr hξ k) ?_ (hz1P t) j
      rw [hc1v, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1,
        ← hpn]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.2.2) (hnear k)
    · rw [hz10]
      constructor
      · intro j hj; simpa using (hr.monotone hj).trans_lt (hξ.left k)
      · intro j hj; simpa using (hξ.right k).trans_le (hr.monotone hj)
  have hend : (⟨c₀, hc⟩ : {c : ℂ // c ∉ Punct b}) = c1 1 := by
    apply Subtype.ext; rw [hc1v]; simp
  have hw : R (incl b ⟨c₀, hc⟩) = ⟦z1 1⟧ := by rw [hend]; exact hz1R 1
  refine ⟨hc, z1 1, hw, hz1mono 1, ?_⟩
  have hwm : StrictMono fun j => ((z1 1).1 j).re := hz1mono 1
  have hws' : ∀ k, Side (ξ k) k (z1 1).1 := fun k => hz1side k 1
  generalize z1 1 = w at hw hwm hws'
  suffices block : ∀ k : Fin n, ∃ ε > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ε →
      (∀ c ∈ Punct b, c ≠ p k → ρ < ‖c - p k‖) ∧
      ∃ (γ : Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ Punct b}) ⟨c₀, hc⟩)
        (τ : Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧),
        (∀ t, (γ t : ℂ) = lasso c₀ (p k) ρ t) ∧
        (∀ t : I, τ t = ⟦⟨halfTwist w.1 k t, halfTwist_inj w.1 hwm k t⟩⟧) ∧
        (((γ.map (incl b).continuous).map R.continuous).cast hw.symm hw.symm).Homotopic τ by
    choose εk hεk hk using block
    obtain ⟨ε₀, hε₀, hgen⟩ := gen_line (Punct b) p hinj hrange hpim c₀ hc₀ hc
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, (∀ k, ε < εk k) ∧ ε < ε₀ := by
      refine (Filter.eventually_all.2 fun k => ?_).and ?_
      · filter_upwards [Ioo_mem_nhdsGT (hεk k)] with ε hε using hε.2
      · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hε.2
    obtain ⟨ε, ⟨hε1, hε2⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
    refine ⟨ε, hε, fun ρ hρ => ?_⟩
    have h := fun k => hk k (ρ k) (hρ k).1 ((hρ k).2.trans (hε1 k))
    choose hsmall γ τ hγ hτ hhom using h
    have hmap : ∀ k, FundamentalGroup.mapOfEq R hw
        (FundamentalGroup.map (incl b) ⟨c₀, hc⟩ (FundamentalGroup.fromPath ⟦γ k⟧)) =
          FundamentalGroup.fromPath ⟦τ k⟧ := by
      intro k
      rw [FundamentalGroup.mapOfEq_apply]
      exact Quotient.sound (hhom k)
    have hcl := hgen ρ (fun k => ⟨(hρ k).1, (hρ k).2.trans hε2⟩) γ hγ
    let rr : C({c : ℂ // c ∉ Punct b}, UConf (n + 1)) := R.comp (incl b)
    have hB : ∀ k, ∃ B : Path w (actP (Equiv.swap k.castSucc k.succ) w),
        ∀ t, rr (γ k t) = ⟦B t⟧ := by
      intro k
      obtain ⟨z, hz0, hzR⟩ := lift_gen (rr.comp (γ k : C(I, {c : ℂ // c ∉ Punct b}))) w (by
        show rr (γ k 0) = _
        rw [(γ k).source]; exact hw)
      obtain ⟨zT, hzT⟩ := twist_lift w hwm k
      have := lift_end z zT hz0 zT.source _ (τ k) (fun t => hzR t)
        (fun t => by rw [hτ]; congr 1; exact Subtype.ext (hzT t).symm) (hhom k)
      exact ⟨⟨z, hz0, this.trans zT.target⟩, hzR⟩
    choose B hB using hB
    have hreach : ∀ g : Equiv.Perm (Fin (n + 1)),
        ∃ (δ : Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ Punct b}) ⟨c₀, hc⟩) (A : Path w (actP g w)),
          ∀ t, rr (δ t) = ⟦A t⟧ := by
      intro g
      have hg : g ∈ Submonoid.closure
          (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction hg using Submonoid.closure_induction_right with
      | one => exact ⟨Path.refl _, Path.refl w, fun t => hw⟩
      | mul_right x hx y hy ih =>
        obtain ⟨k, rfl⟩ := hy
        obtain ⟨δ, A, hA⟩ := ih
        have hQ : ∀ t, rr (((γ k).trans δ) t) =
            ⟦((B k).trans (A.map (actP_cont (Equiv.swap k.castSucc k.succ)))) t⟧ := by
          intro t
          simp only [Path.trans_apply]
          split_ifs
          · exact hB k _
          · exact (hA _).trans (mk_actP _ _).symm
        exact ⟨(γ k).trans δ,
          (B k).trans (A.map (actP_cont (Equiv.swap k.castSucc k.succ))), hQ⟩
    have hcl2 := half_gen w hwm τ hτ
    refine ⟨hsmall, γ, τ, hγ, fun k t => ⟨_, hτ k t⟩, hmap, hcl, hcl2, ?_, ?_, ?_, ?_⟩
    · rw [← MonoidHom.range_eq_top, MonoidHom.range_eq_map, ← hcl, MonoidHom.map_closure,
        ← Set.range_comp]
      refine Eq.trans ?_ hcl2
      congr 2
      funext k
      exact hmap k
    · intro k g
      refine ⟨⟨fun t => actP g (B k t), (actP_cont g).comp (B k).continuous⟩, ?_, fun t => ?_, ?_⟩
      · show (actP g (B k 0)).1 = _
        rw [(B k).source]; rfl
      · exact (hB k t).trans (mk_actP g _).symm
      · show (actP g (B k 1)).1 = (actP g (B k 0)).1 ∘ _
        rw [(B k).source, (B k).target]
        funext j
        show w.1 (Equiv.swap k.castSucc k.succ (g j)) = w.1 (g (Equiv.swap _ _ j))
        rw [g.injective.map_swap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · intro k i j hij
      have hkk : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
      obtain ⟨g, hgi, hgj⟩ : ∃ g : Equiv.Perm (Fin (n + 1)), g i = k.castSucc ∧ g j = k.succ := by
        refine ⟨Equiv.swap (Equiv.swap i k.castSucc j) k.succ * Equiv.swap i k.castSucc, ?_, ?_⟩
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
          refine Equiv.swap_apply_of_ne_of_ne (fun h => hij ?_) hkk
          have := congrArg (Equiv.swap i k.castSucc) h
          rwa [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      obtain ⟨δ, A, hA⟩ := hreach g
      have he : actP (Equiv.swap i j) (actP g w) =
          actP g (actP (Equiv.swap k.castSucc k.succ) w) := by
        apply Subtype.ext; funext l
        show w.1 (g (Equiv.swap i j l)) = w.1 (Equiv.swap k.castSucc k.succ (g l))
        rw [g.injective.map_swap, hgi, hgj]
      obtain ⟨Λ, hΛ⟩ := conj_lift rr δ (γ k) A hA (Equiv.swap i j)
        (((B k).map (actP_cont g)).cast rfl he) (fun t => (hB k t).trans (mk_actP g _).symm)
      exact ⟨δ, Λ, Λ.source, hΛ, congrArg Subtype.val Λ.target⟩
    · intro hn k
      obtain ⟨l, hl⟩ : ∃ l : Fin n, (l : ℕ) = k + 1 ∨ (k : ℕ) = l + 1 := by
        by_cases h : (k : ℕ) + 1 < n
        · exact ⟨⟨k + 1, h⟩, Or.inl rfl⟩
        · have := k.2
          exact ⟨⟨k - 1, by omega⟩, Or.inr (by simp only; omega)⟩
      refine ⟨γ l, fun heq => ?_⟩
      rw [FundamentalGroup.mapOfEq_apply] at heq
      have h1 : ((((((γ l).trans (γ k)).trans (γ l).symm).map (incl b).continuous).map
          R.continuous).cast hw.symm hw.symm).Homotopic (τ k) := Quotient.exact heq
      have h2 : ((((((γ l).trans (γ k)).trans (γ l).symm).map (incl b).continuous).map
          R.continuous).cast hw.symm hw.symm) =
          ((((((γ l).map (incl b).continuous).map R.continuous).cast hw.symm hw.symm).trans
            ((((γ k).map (incl b).continuous).map R.continuous).cast hw.symm hw.symm)).trans
            ((((γ l).map (incl b).continuous).map R.continuous).cast hw.symm hw.symm).symm) := by
        ext t
        show R (incl b ((((γ l).trans (γ k)).trans (γ l).symm) t)) = _
        simp only [Path.trans_apply, Path.symm_apply]
        split_ifs <;> rfl
      rw [h2] at h1
      exact no_conj w hwm k l hl (τ k) (τ l) (hτ k) (hτ l)
        ((((hhom l).hcomp (hhom k)).hcomp (hhom l).symm₂).symm.trans h1)
  intro k
  have hws := hws' k
  -- the direction of approach
  have hcp : 0 < ‖c₀ - p k‖ := by
    rw [norm_pos_iff, sub_ne_zero]; rintro h; rw [h, hpim] at hc₀; exact lt_irrefl _ hc₀
  set u : ℂ := (c₀ - p k) / ‖c₀ - p k‖ with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, norm_norm, div_self hcp.ne']
  have huim : 0 < u.im := by
    rw [hu, Complex.div_ofReal_im, Complex.sub_im, hpim, sub_zero]; exact div_pos hc₀ hcp
  obtain ⟨ε₁, hε₁, hcirc⟩ := circle_step hR hr hb hξ hinj k u hu1 huim
  have hfin : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ l, p l ≠ p k → ρ < ‖p l - p k‖ := by
    refine Filter.eventually_all.2 fun l => ?_
    by_cases h : p l = p k
    · simp [h]
    · filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 (sub_ne_zero.2 h))] with ρ hρ _
      exact hρ.2
  obtain ⟨ε₂, hε₂, hε₂0⟩ := (hfin.and self_mem_nhdsWithin).exists
  refine ⟨min ε₁ (min ε₂ ‖c₀ - p k‖), lt_min hε₁ (lt_min hε₂0 hcp), fun ρ hρ hρε => ?_⟩
  have hρ1 := hρε.trans_le (min_le_left _ _)
  have hρ2 := hρε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ3 := hρε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : ∀ c ∈ Punct b, c ≠ p k → ρ < ‖c - p k‖ := by
    intro c hcP hne
    rw [← hrange] at hcP; obtain ⟨l, rfl⟩ := hcP
    exact hρ2.trans (hε₂ l hne)
  refine ⟨hsmall, ?_⟩
  set q := foot c₀ (p k) ρ with hq
  have hqv : q = p k + ρ * u := rfl
  have hqim : 0 < q.im := by
    rw [hqv, Complex.add_im, Complex.im_ofReal_mul, hpim, zero_add]; exact mul_pos hρ huim
  -- the segment
  have hαmem : ∀ t : I, seg c₀ q t ∉ Punct b := fun t => hup _ (seg_im c₀ q hc₀ hqim t)
  let α : Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ Punct b}) ⟨q, hup q hqim⟩ :=
    { toFun := fun t => ⟨seg c₀ q t, hαmem t⟩
      continuous_toFun := (seg c₀ q).continuous.subtype_mk _
      source' := Subtype.ext (seg c₀ q).source
      target' := Subtype.ext (seg c₀ q).target }
  -- the circle
  have hCv : ∀ t : I, circ (p k) q t =
      p k + ρ * u * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) := by
    intro t
    show p k + (q - p k) * _ = _
    rw [hqv, add_sub_cancel_left]
  have hCn : ∀ t : I, ‖circ (p k) q t - p k‖ = ρ := by
    intro t
    have : (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hCv, add_sub_cancel_left, norm_mul, norm_mul, hu1, this, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, Real.norm_of_nonneg hρ.le]; ring
  have hCmem : ∀ t : I, circ (p k) q t ∉ Punct b := by
    intro t h0
    by_cases h1 : circ (p k) q t = p k
    · have := hCn t; rw [h1, sub_self, norm_zero] at this; exact hρ.ne this
    · exact (hsmall _ h0 h1).ne' (hCn t)
  let Cc : Path (⟨q, hup q hqim⟩ : {c : ℂ // c ∉ Punct b}) ⟨q, hup q hqim⟩ :=
    { toFun := fun t => ⟨circ (p k) q t, hCmem t⟩
      continuous_toFun := (circ (p k) q).continuous.subtype_mk _
      source' := Subtype.ext (circ (p k) q).source
      target' := Subtype.ext (circ (p k) q).target }
  let γ := (α.trans Cc).trans α.symm
  have hγ : ∀ t, (γ t : ℂ) = lasso c₀ (p k) ρ t := by
    intro t
    show (((α.trans Cc).trans α.symm) t : ℂ) =
      (((seg c₀ q).trans (circ (p k) q)).trans (seg c₀ q).symm) t
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  -- lift the segment
  obtain ⟨za, hza0, hzaR, hzaP⟩ := lift_line hR hb (α : C(I, {c : ℂ // c ∉ Punct b})) w (by
    show R (incl b (α 0)) = _
    rw [α.source]; exact hw)
  have hαv : ∀ t : I, ((α : C(I, {c : ℂ // c ∉ Punct b})) t : ℂ) =
      c₀ + ((t : ℝ) : ℂ) * (q - c₀) := fun t => rfl
  have hzamono : ∀ t, StrictMono fun j => ((za t).1 j).re := by
    refine track_mono za (fun t i j hij => ?_) (by rw [hza0]; exact hwm)
    refine re_ne hb0 ?_ (hzaP t) (za t).2 hij
    rw [hαv]; exact (seg_im c₀ q hc₀ hqim t).ne'
  have hzaside : ∀ t, Side (ξ k) k (za t).1 := by
    refine track_side za (ξ k) k (fun t j => ?_) (by rw [hza0]; exact hws)
    refine re_ne_crit (g_crit_ne hr hξ k) ?_ (hzaP t) j
    rw [hαv, ← hpn]
    set θ : ℝ := ρ / ‖c₀ - p k‖ with hθ
    have hθ0 : 0 < θ := div_pos hρ hcp
    have hθ1 : θ < 1 := (div_lt_one hcp).2 hρ3
    have hqθ : q = p k + (θ : ℂ) * (c₀ - p k) := by
      rw [hqv, hu, hθ]; push_cast; ring
    set l : ℝ := 1 - t + t * θ with hl
    have ht0 := t.2.1
    have ht1 := t.2.2
    have hl0 : 0 < l := by
      rcases eq_or_lt_of_le ht0 with h | h
      · rw [hl, ← h]; norm_num
      · have := mul_pos h hθ0; rw [hl]; linarith
    have hl1 : l ≤ 1 := by rw [hl]; nlinarith
    have e : c₀ + ((t : ℝ) : ℂ) * (q - c₀) - b 0 =
        (l : ℂ) * (c₀ - b 0) + ((1 - l : ℝ) : ℂ) * (p k - b 0) := by
      rw [hqθ, hl]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hl0.le,
      Real.norm_of_nonneg (by linarith)]
    nlinarith [mul_lt_mul_of_pos_left (hnear k) hl0]
  set m := za 1 with hm
  have hRq : R (incl b ⟨q, hup q hqim⟩) = ⟦m⟧ := by
    have := hzaR 1
    rwa [show (α : C(I, {c : ℂ // c ∉ Punct b})) 1 = ⟨q, hup q hqim⟩ from α.target] at this
  -- the paths of unordered configurations
  let RL : C({c : ℂ // c ∉ Punct b}, UConf (n + 1)) := R.comp (incl b)
  let β : Path (⟦w⟧ : UConf (n + 1)) ⟦m⟧ := (α.map RL.continuous).cast hw.symm hRq.symm
  let Cp : Path (⟦m⟧ : UConf (n + 1)) ⟦m⟧ := (Cc.map RL.continuous).cast hRq.symm hRq.symm
  obtain ⟨Tm, hTm⟩ := twist_path m (hzamono 1) k
  obtain ⟨τ, hτ⟩ := twist_path w hwm k
  have hCT : Cp.Homotopic Tm := by
    refine hcirc ρ hρ hρ1 (Cc : C(I, {c : ℂ // c ∉ Punct b})) (fun t => hCv t) m (hzamono 1)
      (hzaside 1) ?_ Cp Tm (fun t => rfl) (fun t => ⟨_, hTm t⟩)
    rw [show (Cc : C(I, {c : ℂ // c ∉ Punct b})) 0 = ⟨q, hup q hqim⟩ from Cc.source]
    exact hRq
  have hβ : ∀ s, β s = ⟦za s⟧ := fun s => hzaR s
  -- transport of the half twist along the segment
  have hHc : Continuous fun st : I × I =>
      (⟨halfTwist (za st.1).1 k st.2, halfTwist_inj _ (hzamono st.1) k st.2⟩ : Conf (n + 1)) := by
    refine Continuous.subtype_mk ?_ _
    exact (halfTwist_continuous k).comp
      ((continuous_subtype_val.comp (za.continuous.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd))
  let H : C(I × I, UConf (n + 1)) :=
    ⟨fun st => ⟦⟨halfTwist (za st.1).1 k st.2, halfTwist_inj _ (hzamono st.1) k st.2⟩⟧,
      continuous_quotient_mk'.comp hHc⟩
  have htr : ((β.trans Tm).trans β.symm).Homotopic τ := by
    refine transport H β (fun s => ?_) (fun s => ?_) τ Tm (fun t => ?_) (fun t => ?_)
    · rw [hβ]
      show (⟦⟨halfTwist (za s).1 k ((0 : I) : ℝ), _⟩⟧ : UConf (n + 1)) = _
      congr 1; apply Subtype.ext; exact halfTwist_zero _ _
    · rw [hβ]
      show (⟦⟨halfTwist (za s).1 k ((1 : I) : ℝ), _⟩⟧ : UConf (n + 1)) = _
      symm
      exact Quotient.sound ⟨Equiv.swap k.castSucc k.succ, halfTwist_one _ _⟩
    · rw [hτ]
      show _ = (⟦⟨halfTwist (za 0).1 k t, _⟩⟧ : UConf (n + 1))
      congr 1; apply Subtype.ext
      show halfTwist w.1 k t = halfTwist (za 0).1 k t
      rw [hza0]
    · rw [hTm]; rfl
  have hfull : ((β.trans Cp).trans β.symm).Homotopic τ :=
    (((Path.Homotopic.refl β).hcomp hCT).hcomp (Path.Homotopic.refl β.symm)).trans htr
  have hγeq : ((γ.map (incl b).continuous).map R.continuous).cast hw.symm hw.symm =
      (β.trans Cp).trans β.symm := by
    ext t
    show R (incl b (((α.trans Cc).trans α.symm) t)) = ((β.trans Cp).trans β.symm) t
    simp only [Path.trans_apply, Path.symm_apply]
    split_ifs <;> rfl
  have hhom : (((γ.map (incl b).continuous).map R.continuous).cast hw.symm hw.symm).Homotopic τ := by
    rw [hγeq]; exact hfull
  exact ⟨γ, τ, hγ, hτ, hhom⟩

/-! ### D2: other coefficients -/

lemma ncard_pow_eq (m : ℕ) (hm : m ≠ 0) (a : ℂ) (ha : a ≠ 0) : {x : ℂ | x ^ m = a}.ncard = m := by
  classical
  have hne : (X ^ m - C a : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) a
  have hsep : (X ^ m - C a : ℂ[X]).Separable :=
    separable_X_pow_sub_C a (by exact_mod_cast hm) ha
  have h1 : {x : ℂ | x ^ m = a} = ((X ^ m - C a : ℂ[X]).roots.toFinset : Set ℂ) := by
    ext x
    simp [mem_roots hne, sub_eq_zero, hm]
  rw [h1, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (nodup_roots hsep),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_X_pow_sub_C]

lemma mem_Disc_eval (a : Fin n → ℂ) :
    a ∈ Disc n ↔ ∃ x, (f a).eval x = 0 ∧ (derivative (f a)).eval x = 0 :=
  exists_congr fun x => sq_dvd_iff _ (f_monic a).ne_zero x

lemma sum_single (i : Fin n) (c x : ℂ) :
    ∑ l : Fin n, (Pi.single i c : Fin n → ℂ) l * x ^ (l : ℕ) = c * x ^ (i : ℕ) := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl; simp [hl]
  · simp

lemma f_single_line (i j : Fin n) (c : ℂ) :
    f (aline (Pi.single i 1) (Pi.single j 1) c) =
      X ^ (n + 1) + X ^ (i : ℕ) + C c * X ^ (j : ℕ) := by
  apply Polynomial.funext
  intro x
  rw [f_eval]
  have : ∀ l : Fin n, aline (Pi.single i 1) (Pi.single j 1) c l * x ^ (l : ℕ) =
      (Pi.single i (1 : ℂ) : Fin n → ℂ) l * x ^ (l : ℕ) +
        c * ((Pi.single j (1 : ℂ) : Fin n → ℂ) l * x ^ (l : ℕ)) := by
    intro l; simp only [aline]; ring
  rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_single, sum_single]
  simp [add_assoc]

lemma punct_D2a (h : 2 ≤ n) :
    (APunct (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℂ))
      (Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ))).ncard = n + 1 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hset : APunct (Pi.single (⟨0, by omega⟩ : Fin n) (1 : ℂ))
      (Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ)) =
      (fun x : ℂ => -((n : ℂ) + 1) * x ^ n) '' {x | x ^ (n + 1) = 1 / n} := by
    ext c
    show aline _ _ c ∈ Disc n ↔ _
    rw [mem_Disc_eval, f_single_line]
    simp only [pow_zero, pow_one, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one,
      derivative_add, derivative_X_pow, derivative_one, derivative_C_mul, derivative_X, mul_one,
      add_zero, Nat.add_sub_cancel, Set.mem_image, Set.mem_ofPred_eq, map_natCast, eval_natCast]
    refine exists_congr fun x => ?_
    push_cast
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, by linear_combination -h2⟩
      rw [eq_div_iff hn]
      have : c = -((n : ℂ) + 1) * x ^ n := by linear_combination h2
      rw [this] at h1
      linear_combination -h1
    · rintro ⟨h1, h2⟩
      rw [eq_div_iff hn] at h1
      refine ⟨?_, by rw [← h2]; ring⟩
      rw [← h2]
      linear_combination -h1
  rw [hset, Set.ncard_image_of_injOn, ncard_pow_eq _ (Nat.succ_ne_zero n) _ (one_div_ne_zero hn)]
  intro x hx y hy hxy
  simp only [Set.mem_ofPred_eq] at hx hy
  have h1 : x ^ n = y ^ n := mul_left_cancel₀ (neg_ne_zero.2 hn1) hxy
  rw [pow_succ] at hx hy
  rw [h1] at hx
  have h2 : y ^ n ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hy; exact one_div_ne_zero hn hy.symm
  exact mul_left_cancel₀ h2 (hx.trans hy.symm)

lemma punct_D2b (h : 3 ≤ n) :
    (APunct (Pi.single (⟨2, by omega⟩ : Fin n) (1 : ℂ))
      (Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ))).ncard = n ∧
    (0 : ℂ) ∈ APunct (Pi.single (⟨2, by omega⟩ : Fin n) (1 : ℂ))
      (Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ)) := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1 : (n : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast (by omega : n ≠ 1)
  have hset : APunct (Pi.single (⟨2, by omega⟩ : Fin n) (1 : ℂ))
      (Pi.single (⟨1, by omega⟩ : Fin n) (1 : ℂ)) =
      insert 0 ((fun x : ℂ => -(((n : ℂ) - 1) / n) * x) '' {x | x ^ (n - 1) = -1 / n}) := by
    ext c
    show aline _ _ c ∈ Disc n ↔ _
    rw [mem_Disc_eval, f_single_line]
    simp only [pow_one, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, mul_one,
      Nat.add_sub_cancel, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, map_natCast,
      eval_natCast]
    have hpow : ∀ x : ℂ, x ^ n = x ^ (n - 1) * x := fun x => by
      rw [← pow_succ]; congr 1; omega
    constructor
    · rintro ⟨x, h1, h2⟩
      norm_num at h2
      by_cases hx : x = 0
      · left; rw [hx] at h2; simpa [show n ≠ 0 by omega] using h2
      · right
        have h3 : x ^ n + x + c = 0 := by
          apply mul_left_cancel₀ hx
          rw [mul_zero, ← h1]; ring
        have h4 : (n : ℂ) * x ^ (n - 1) + 1 = 0 := by
          apply mul_right_cancel₀ hx
          have := hpow x
          linear_combination h2 - h3 - (n : ℂ) * this
        have h5 : x ^ (n - 1) = -1 / n := by
          rw [eq_div_iff hn]; linear_combination h4
        refine ⟨x, h5, ?_⟩
        rw [hpow, h5] at h3
        field_simp
        field_simp at h3
        linear_combination -h3
    · rintro (rfl | ⟨x, h1, h2⟩)
      · exact ⟨0, by simp, by simp [show n ≠ 0 by omega]⟩
      · refine ⟨x, ?_, ?_⟩
        · rw [← h2, pow_succ, hpow, h1]; field_simp; ring
        · rw [← h2, hpow, h1]; norm_num; field_simp; ring
  have h0 : (0 : ℂ) ∉ (fun x : ℂ => -(((n : ℂ) - 1) / n) * x) '' {x | x ^ (n - 1) = -1 / n} := by
    rintro ⟨x, hx, h0⟩
    have : x = 0 := (mul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 (div_ne_zero hn1 hn))
    rw [Set.mem_ofPred_eq, this, zero_pow (by omega)] at hx
    exact div_ne_zero (by norm_num) hn hx.symm
  have hfin : {x : ℂ | x ^ (n - 1) = -1 / n}.Finite := by
    apply Set.finite_of_ncard_pos
    rw [ncard_pow_eq _ (by omega) _ (div_ne_zero (by norm_num) hn)]; omega
  constructor
  · rw [hset, Set.ncard_insert_of_notMem h0 (hfin.image _), Set.ncard_image_of_injective _
      (mul_right_injective₀ (neg_ne_zero.2 (div_ne_zero hn1 hn))),
      ncard_pow_eq _ (by omega) _ (div_ne_zero (by norm_num) hn)]
    omega
  · rw [hset]; exact Set.mem_insert _ _

lemma P_cons {m : ℕ} (x : ℂ) (y : Fin m → ℂ) :
    P (Fin.cons x y : Fin (m + 1) → ℂ) = (X - C x) * P y := by
  rw [P, Fin.prod_univ_succ]; simp [P]

/-- the coefficients of `x^(m+1) + x + c` -/
def low (m : ℕ) (c : ℂ) : Fin m → ℂ := fun i => if (i : ℕ) = 0 then c else if (i : ℕ) = 1 then 1 else 0

lemma low_cont (m : ℕ) : Continuous (low m) := by
  refine continuous_pi fun i => ?_
  unfold low
  split_ifs <;> fun_prop

lemma f_low (m : ℕ) (hm : 2 ≤ m) (c : ℂ) : f (low m c) = X ^ (m + 1) + X + C c := by
  apply Polynomial.funext
  intro x
  rw [f_eval]
  have : ∀ l : Fin m, low m c l * x ^ (l : ℕ) =
      (Pi.single (⟨0, by omega⟩ : Fin m) c : Fin m → ℂ) l * x ^ (l : ℕ) +
      (Pi.single (⟨1, by omega⟩ : Fin m) (1 : ℂ) : Fin m → ℂ) l * x ^ (l : ℕ) := by
    intro l
    by_cases h0 : l = ⟨0, by omega⟩
    · subst h0; simp [low]
    · by_cases h1 : l = ⟨1, by omega⟩
      · subst h1; simp [low]
      · have h0' : (l : ℕ) ≠ 0 := fun h => h0 (Fin.ext h)
        have h1' : (l : ℕ) ≠ 1 := fun h => h1 (Fin.ext h)
        simp [low, h0, h1, h0', h1']
  rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, sum_single, sum_single]
  simp; ring

lemma low_zero_notMem (m : ℕ) (hm : 2 ≤ m) : low m 0 ∉ Disc m := by
  rw [mem_Disc_eval, f_low m hm]
  rintro ⟨x, h1, h2⟩
  simp only [eval_add, eval_pow, eval_X, eval_C, derivative_add, derivative_X_pow, derivative_X,
    derivative_C, eval_mul, eval_one, eval_zero, add_zero, map_natCast, eval_natCast,
    Nat.add_sub_cancel] at h1 h2
  push_cast at h2
  have h3 : ((m : ℂ) + 1) * x ^ (m + 1) + x = 0 := by
    rw [pow_succ]; linear_combination x * h2
  have h4 : (m : ℂ) * x = 0 := by linear_combination ((m : ℂ) + 1) * h1 - h3
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hx : x = 0 := (mul_eq_zero.1 h4).resolve_left hm0
  rw [hx, zero_pow (by omega)] at h2
  simp at h2

lemma circ_zero_norm (q : ℂ) (t : I) : ‖circ 0 q t‖ = ‖q‖ := by
  have e1 : circ 0 q t = 0 + (q - 0) * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) := rfl
  have : (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e1, zero_add, sub_zero, norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma ball_sc (ε : ℝ) (hε : 0 < ε) : SimplyConnectedSpace {c : ℂ // ‖c‖ < ε} := by
  have hconv : Convex ℝ {c : ℂ | ‖c‖ < ε} := by
    have : {c : ℂ | ‖c‖ < ε} = Metric.ball 0 ε := by ext; simp
    rw [this]; exact convex_ball _ _
  have : ContractibleSpace {c : ℂ | ‖c‖ < ε} := hconv.contractibleSpace ⟨0, by simpa using hε⟩
  exact (inferInstance : SimplyConnectedSpace {c : ℂ | ‖c‖ < ε})

lemma lift_end' {m : ℕ} {w : Conf m} (z z' : C(I, Conf m)) (hz : z 0 = w) (hz' : z' 0 = w)
    (q q' : Path (⟦w⟧ : UConf m) ⟦w⟧) (hq : ∀ t, q t = ⟦z t⟧) (hq' : ∀ t, q' t = ⟦z' t⟧)
    (h : q.Homotopic q') : z 1 = z' 1 := by
  have cov := covering m
  have hrel := (cov.homotopicRel_iff_comp (f₀ := z) (f₁ := z') (S := {0, 1})
    ⟨0, by simp, by rw [hz, hz']⟩).2 (by
      have e0 : (ContinuousMap.comp ⟨_, cov.continuous⟩ z : C(I, UConf m)) =
          q.toContinuousMap := by ext t; exact (hq t).symm
      have e1 : (ContinuousMap.comp ⟨_, cov.continuous⟩ z' : C(I, UConf m)) =
          q'.toContinuousMap := by ext t; exact (hq' t).symm
      rw [e0, e1]; exact h)
  obtain ⟨K⟩ := hrel
  exact (K.eq_fst 1 (by simp : (1 : I) ∈ ({0, 1} : Set I))).symm.trans (K.apply_one 1)

/-- a loop which extends to a simply connected space lifts to a closed loop -/
lemma lift_closed {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z] {m : ℕ}
    (φ : C(Z, UConf m)) {q : Z} (κ : Path q q) :
    ∃ y : C(I, Conf m), y 1 = y 0 ∧ ∀ t, φ (κ t) = ⟦y t⟧ := by
  obtain ⟨e, he⟩ : ∃ e, φ q = ⟦e⟧ := (Quotient.exists_rep _).imp fun _ h => h.symm
  obtain ⟨y, hy0, hyR⟩ := lift_gen (φ.comp (κ : C(I, Z))) e (by
    show φ (κ 0) = _
    rw [κ.source]; exact he)
  refine ⟨y, ?_, hyR⟩
  have hh : ((κ.map φ.continuous).cast he.symm he.symm).Homotopic
      (((Path.refl q).map φ.continuous).cast he.symm he.symm) :=
    ((SimplyConnectedSpace.paths_homotopic κ (Path.refl q)).map φ).pathCast he.symm he.symm
  rw [hy0]
  exact lift_end' y (ContinuousMap.const _ e) hy0 rfl _ _ (fun t => hyR t) (fun t => he) hh

lemma low_ball (m : ℕ) (hm : 2 ≤ m) : ∃ ε > 0, ∀ c : ℂ, ‖c‖ < ε → low m c ∉ Disc m := by
  have hev : ∀ᶠ a in 𝓝 (low m 0), a ∉ Disc m := by
    have := close_roots (low m 0) {z | Function.Injective z} (isOpen_inj _) (by
      intro z hz
      by_contra hcon
      exact low_zero_notMem m hm ((mem_Disc_iff _ _ hz).2 hcon))
    filter_upwards [this] with a ha had
    obtain ⟨z, hz⟩ := exists_P a
    exact (mem_Disc_iff _ _ hz).1 had (ha z hz)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (((low_cont m).tendsto 0).eventually hev)
  exact ⟨ε, hε, fun c hc => hball (by simpa using hc)⟩

lemma low_map (m : ℕ) (ε : ℝ) (hlow : ∀ c : ℂ, ‖c‖ < ε → low m c ∉ Disc m) :
    ∃ φ : C({c : ℂ // ‖c‖ < ε}, UConf (m + 1)),
      ∀ c (z : Conf (m + 1)), φ c = ⟦z⟧ → f (low m c.1) = P z.1 := by
  obtain ⟨R', hR'⟩ := exists_R (n := m)
  have hc : Continuous fun c : {c : ℂ // ‖c‖ < ε} =>
      (⟨low m c.1, hlow c.1 c.2⟩ : OMA.S_mo_402961.Compl m) :=
    ((low_cont m).comp continuous_subtype_val).subtype_mk _
  exact ⟨⟨fun c => R' ⟨low m c.1, hlow c.1 c.2⟩, R'.continuous.comp hc⟩,
    fun c z h => (hR' ⟨low m c.1, hlow c.1 c.2⟩ z).1 h⟩

lemma ball_loop (ε : ℝ) (q : ℂ) (hq : ‖q‖ < ε) :
    ∃ κ : Path (⟨q, hq⟩ : {c : ℂ // ‖c‖ < ε}) ⟨q, hq⟩, ∀ t, (κ t : ℂ) = circ 0 q t := by
  have h : ∀ t : I, ‖circ 0 q t‖ < ε := fun t => by rw [circ_zero_norm]; exact hq
  let κ : Path (⟨q, hq⟩ : {c : ℂ // ‖c‖ < ε}) ⟨q, hq⟩ :=
    { toFun := fun t => ⟨circ 0 q t, h t⟩
      continuous_toFun := (circ 0 q).continuous.subtype_mk _
      source' := Subtype.ext (circ 0 q).source
      target' := Subtype.ext (circ 0 q).target }
  exact ⟨κ, fun t => rfl⟩

lemma low_closed (m : ℕ) (ε : ℝ) (hε : 0 < ε) (hlow : ∀ c : ℂ, ‖c‖ < ε → low m c ∉ Disc m)
    (q : ℂ) (hq : ‖q‖ < ε) :
    ∃ y : C(I, Conf (m + 1)), y 1 = y 0 ∧ ∀ t, f (low m (circ 0 q t)) = P (y t).1 := by
  obtain ⟨φ, hφ⟩ := low_map m ε hlow
  obtain ⟨κ, hκ⟩ := ball_loop ε q hq
  have := ball_sc ε hε
  obtain ⟨y, hy, hyR⟩ := lift_closed φ κ
  exact ⟨y, hy, fun t => by rw [← hκ]; exact hφ _ _ (hyR t)⟩

/-- adding the root `0` -/
lemma add_zero_root (m : ℕ) (y : C(I, Conf (m + 1))) (h : y 1 = y 0) (h0 : ∀ t l, (y t).1 l ≠ 0) :
    ∃ Z : C(I, Conf (m + 1 + 1)), Z 1 = Z 0 ∧ ∀ t, P (Z t).1 = X * P (y t).1 := by
  have hinj : ∀ t, Function.Injective (Fin.cons 0 (y t).1 : Fin (m + 1 + 1) → ℂ) := fun t =>
    Fin.cons_injective_iff.2 ⟨fun ⟨l, hl⟩ => h0 t l hl, (y t).2⟩
  have hc : Continuous fun t => (Fin.cons 0 (y t).1 : Fin (m + 1 + 1) → ℂ) := by
    refine continuous_pi fun l => ?_
    refine Fin.cases ?_ (fun l => ?_) l
    · simp only [Fin.cons_zero]; exact continuous_const
    · simp only [Fin.cons_succ]
      exact (continuous_apply l).comp (continuous_subtype_val.comp y.continuous)
  refine ⟨⟨fun t => ⟨_, hinj t⟩, hc.subtype_mk _⟩, ?_, fun t => ?_⟩
  · apply Subtype.ext
    show (Fin.cons 0 (y 1).1 : Fin (m + 1 + 1) → ℂ) = Fin.cons 0 (y 0).1
    rw [h]
  · show P (Fin.cons 0 (y t).1 : Fin (m + 1 + 1) → ℂ) = _
    rw [P_cons]; simp

/-- if one lift of a loop is closed, so is every lift of every conjugate -/
lemma closed_conj {W : Type*} [TopologicalSpace W] {m : ℕ} (r : C(W, UConf m)) {c q : W}
    (δ : Path c q) (κ : Path q q) (Z : C(I, Conf m)) (hZ : Z 1 = Z 0) (hZR : ∀ t, r (κ t) = ⟦Z t⟧)
    (w : Conf m) (hw : r c = ⟦w⟧) :
    ∃ z : C(I, Conf m), z 0 = w ∧ (∀ t, r (((δ.trans κ).trans δ.symm) t) = ⟦z t⟧) ∧ z 1 = w := by
  obtain ⟨z, hz0, hzR⟩ := lift_gen (r.comp (δ : C(I, W))) w (by
    show r (δ 0) = _
    rw [δ.source]; exact hw)
  have hz1 : (⟦Z 0⟧ : UConf m) = ⟦z 1⟧ := by
    have h1 := hzR 1
    have h2 := hZR 0
    change r (δ 1) = _ at h1
    rw [δ.target] at h1
    rw [κ.source] at h2
    exact h2.symm.trans h1
  obtain ⟨g, hg⟩ := Quotient.exact hz1
  have hg' : actP g (Z 0) = z 1 := Subtype.ext hg.symm
  let A : Path w (z 1) := ⟨z, hz0, rfl⟩
  let B : Path (z 1) (actP 1 (z 1)) :=
    ⟨⟨fun t => actP g (Z t), (actP_cont g).comp Z.continuous⟩, hg', by
      show actP g (Z 1) = z 1
      rw [hZ]; exact hg'⟩
  obtain ⟨Λ, hΛ⟩ := conj_lift r δ κ A (fun t => hzR t) 1 B
    (fun t => (hZR t).trans (mk_actP g _).symm)
  exact ⟨Λ, Λ.source, hΛ, Λ.target⟩

lemma D2loop (m : ℕ) (hm : 2 ≤ m) {R : C(OMA.S_mo_402961.Compl (m + 1), UConf (m + 1 + 1))}
    (hR : ∀ (a : OMA.S_mo_402961.Compl (m + 1)) (z : Conf (m + 1 + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1)
    (b v : Fin (m + 1) → ℂ) (hline : ∀ c, f (aline b v c) = X * f (low m c)) :
    ∃ ε > 0, ∀ q : ℂ, 0 < ‖q‖ → ‖q‖ < ε →
      ∃ (hq : q ∉ APunct b v) (κ : Path (⟨q, hq⟩ : {c : ℂ // c ∉ APunct b v}) ⟨q, hq⟩),
        (∀ t, (κ t : ℂ) = circ 0 q t) ∧
        ∀ (c₀ : {c : ℂ // c ∉ APunct b v}) (δ : Path c₀ ⟨q, hq⟩) (w : Conf (m + 1 + 1)),
          R (aincl b v c₀) = ⟦w⟧ → ∃ z : C(I, Conf (m + 1 + 1)), z 0 = w ∧
            (∀ t, R (aincl b v (((δ.trans κ).trans δ.symm) t)) = ⟦z t⟧) ∧ z 1 = w := by
  obtain ⟨ε, hε, hlow⟩ := low_ball m hm
  have hne : ∀ q : ℂ, 0 < ‖q‖ → ∀ (y : Fin (m + 1) → ℂ), f (low m q) = P y → ∀ l, y l ≠ 0 := by
    intro q hq y hy l hl
    have h1 : (f (low m q)).eval 0 = 0 := by rw [hy, P_eval_eq_zero]; exact ⟨l, hl⟩
    rw [f_low m hm] at h1
    exact norm_pos_iff.1 hq (by simpa using h1)
  have hout : ∀ c : ℂ, 0 < ‖c‖ → ‖c‖ < ε → c ∉ APunct b v := by
    intro c h1 h2 h3
    obtain ⟨y, hy⟩ := exists_P (low m c)
    have hyinj : Function.Injective y := by
      by_contra hcon; exact hlow c h2 ((mem_Disc_iff _ _ hy).2 hcon)
    have hz : f (aline b v c) = P (Fin.cons 0 y : Fin (m + 1 + 1) → ℂ) := by
      rw [hline, hy, P_cons]; simp
    exact (mem_Disc_iff _ _ hz).1 h3 (Fin.cons_injective_iff.2
      ⟨fun ⟨l, hl⟩ => hne c h1 y hy l hl, hyinj⟩)
  refine ⟨ε, hε, fun q hq0 hqε => ⟨hout q hq0 hqε, ?_⟩⟩
  obtain ⟨y, hy, hyP⟩ := low_closed m ε hε hlow q hqε
  obtain ⟨Z, hZ, hZP⟩ := add_zero_root m y hy fun t l =>
    hne (circ 0 q t) (by rw [circ_zero_norm]; exact hq0) _ (hyP t) l
  let κ : Path (⟨q, hout q hq0 hqε⟩ : {c : ℂ // c ∉ APunct b v}) ⟨q, hout q hq0 hqε⟩ :=
    { toFun := fun t => ⟨circ 0 q t, hout _ (by rw [circ_zero_norm]; exact hq0)
        (by rw [circ_zero_norm]; exact hqε)⟩
      continuous_toFun := (circ 0 q).continuous.subtype_mk _
      source' := Subtype.ext (circ 0 q).source
      target' := Subtype.ext (circ 0 q).target }
  refine ⟨κ, fun t => rfl, fun c₀ δ w hw => ?_⟩
  refine closed_conj (R.comp (aincl b v)) δ κ Z hZ (fun t => ?_) w hw
  refine (hR _ _).2 ?_
  show f (aline b v (circ 0 q t)) = P (Z t).1
  rw [hline, hyP, hZP]

theorem partD2 {R : C(Compl n, UConf (n + 1))}
    (hR : ∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1) :
    OtherCoefficientClaim R := by
  refine ⟨punct_D2a, fun h b v hb hv => ?_⟩
  refine ⟨by rw [hb, hv]; exact (punct_D2b h).1, by rw [hb, hv]; exact (punct_D2b h).2, ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine D2loop m (by omega) hR b v fun c => ?_
  rw [hb, hv, f_single_line, f_low m (by omega)]; simp only [pow_one]; ring

/-! ### D1: the star -/

lemma starPt_eq (h : 2 ≤ n) : starPt n = Pi.single (⟨1, by omega⟩ : Fin n) (-1 : ℂ) := by
  funext i
  by_cases hi : i = ⟨1, by omega⟩
  · subst hi; simp [starPt]
  · have : (i : ℕ) ≠ 1 := fun h => hi (Fin.ext h)
    simp [starPt, hi, this]

lemma f_star [NeZero n] (h : 2 ≤ n) (c : ℂ) : f (line (starPt n) c) = X ^ (n + 1) - X + C c := by
  have h0 : starPt n 0 = 0 := by
    show (if ((0 : Fin n) : ℕ) = 1 then (-1 : ℂ) else 0) = 0
    rw [if_neg (by simp)]
  rw [line_f, h0, sub_zero]
  congr 1
  apply Polynomial.funext
  intro x
  rw [f_eval, starPt_eq h, sum_single]
  simp; ring

lemma star_eval [NeZero n] (h : 2 ≤ n) (c x : ℂ) :
    (f (line (starPt n) c)).eval x = x ^ (n + 1) - x + c := by rw [f_star h]; simp

lemma star_deriv [NeZero n] (h : 2 ≤ n) (c x : ℂ) :
    (derivative (f (line (starPt n) c))).eval x = ((n : ℂ) + 1) * x ^ n - 1 := by
  rw [f_star h]; simp

lemma cast_ne (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n

lemma punct_star [NeZero n] (h : 2 ≤ n) : Punct (starPt n) =
    (fun x : ℂ => ((n : ℂ) / (n + 1)) * x) '' {x | x ^ n = 1 / ((n : ℂ) + 1)} := by
  have hn1 := cast_ne n
  ext c
  show line _ c ∈ Disc n ↔ _
  rw [mem_Disc_eval]
  simp only [star_eval h, star_deriv h, Set.mem_image, Set.mem_ofPred_eq]
  refine exists_congr fun x => ?_
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : x ^ n = 1 / ((n : ℂ) + 1) := by rw [eq_div_iff hn1]; linear_combination h2
    refine ⟨h3, ?_⟩
    rw [pow_succ, h3] at h1
    field_simp at h1 ⊢
    linear_combination -h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← h2, pow_succ, h1]; field_simp; ring
    · rw [h1]; field_simp; ring

/-- `x - x^(n+1)` takes the value at a critical point only once in the disc -/
lemma star_unique (hn : 1 ≤ n) {x ξ : ℂ} (hξ : ((n : ℂ) + 1) * ξ ^ n = 1) (hx : ‖x‖ ≤ ‖ξ‖)
    (h : x - x ^ (n + 1) = ξ - ξ ^ (n + 1)) : x = ξ := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl; rw [zero_pow (by omega), mul_zero] at hξ; exact zero_ne_one hξ
  obtain ⟨u, rfl⟩ : ∃ u, x = u * ξ := ⟨x / ξ, by field_simp⟩
  have hu : ‖u‖ ≤ 1 := by
    rw [norm_mul] at hx
    exact le_of_mul_le_mul_right (by linarith) (norm_pos_iff.2 hξ0)
  have h1 : ((n : ℂ) + 1) * (1 - u) = 1 - u ^ (n + 1) := by
    apply mul_right_cancel₀ hξ0
    have e : ξ ^ (n + 1) = ξ ^ n * ξ := pow_succ _ _
    rw [mul_pow, e] at h
    linear_combination (-((n : ℂ) + 1)) * h + (1 - u ^ (n + 1)) * ξ * hξ
  by_contra hne
  have hu1 : u ≠ 1 := by rintro rfl; exact hne (one_mul _)
  have h2 : ∑ i ∈ Finset.range (n + 1), u ^ i = (n : ℂ) + 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm hu1))
    rw [mul_neg_geom_sum, ← h1]; ring
  have hle : ∀ i, (u ^ i).re ≤ 1 := fun i =>
    (Complex.re_le_norm _).trans (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu)
  have hlt : u.re < 1 := by
    rcases lt_or_ge u.re 1 with h3 | h3
    · exact h3
    · exfalso
      have h4 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have h5 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
      have h6 : u.im = 0 := by nlinarith [sq_nonneg u.im]
      have h7 : u.re = 1 := by nlinarith [sq_nonneg u.im]
      exact hu1 (Complex.ext (by simpa using h7) (by simpa using h6))
  have h3 : (∑ i ∈ Finset.range (n + 1), u ^ i).re < ∑ i ∈ Finset.range (n + 1), (1 : ℝ) := by
    rw [Complex.re_sum]
    exact Finset.sum_lt_sum (fun i _ => hle i) ⟨1, by simp; omega, by simpa using hlt⟩
  rw [h2] at h3
  simp at h3

/-- no root on the critical circle before the puncture is reached -/
lemma star_barrier {s : ℝ} (hs : ((n : ℝ) + 1) * s ^ n = 1) {x c : ℂ} (hx : ‖x‖ = s)
    (h : x ^ (n + 1) - x + c = 0) : (n : ℝ) / (n + 1) * s ≤ ‖c‖ := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : c = x - x ^ (n + 1) := by linear_combination h
  have h2 : ‖x‖ - ‖x ^ (n + 1)‖ ≤ ‖c‖ := by rw [h1]; exact norm_sub_norm_le _ _
  rw [norm_pow, hx, pow_succ] at h2
  have h3 : s ^ n = 1 / ((n : ℝ) + 1) := by rw [eq_div_iff hn.ne']; linarith
  rw [h3] at h2
  have h4 : (n : ℝ) / (n + 1) * s = s - 1 / ((n : ℝ) + 1) * s := by field_simp; ring
  rw [h4]; exact h2

lemma star_zeta [NeZero n] {b b' v : Fin n → ℂ} (hn : 2 ≤ n)
    (hev : ∀ c x, (f (line b c)).eval x = x ^ (n + 1) - x + c)
    (hdv : ∀ c x, (derivative (f (line b c))).eval x = ((n : ℂ) + 1) * x ^ n - 1)
    (hla : ∀ c, line b c = aline b' v c) (s : ℝ) (hs0 : 0 < s) (hs : ((n : ℝ) + 1) * s ^ n = 1)
    (p : ℂ) (hsimp : SimplePunct b' v p) :
    ∃ (ζ : Fin (n + 1) → ℂ) (i₀ j₁ : Fin (n + 1)) (η₀ : ℝ), 0 < η₀ ∧ i₀ ≠ j₁ ∧ ζ i₀ = ζ j₁ ∧
      f (aline b' v p) = P ζ ∧
      (∀ l l', ζ l = ζ l' → l = l' ∨ (l = i₀ ∧ l' = j₁) ∨ (l = j₁ ∧ l' = i₀)) ∧
      ∑ l : Fin n, v l * ζ i₀ ^ (l : ℕ) ≠ 0 ∧ ∀ l, l ≠ i₀ → l ≠ j₁ → s + η₀ < ‖ζ l‖ := by
  obtain ⟨ζ, i₀, j₁, hij, hζij, hPζ, hζi, hV⟩ := hsimp
  replace hPζ : f (aline b' v p) = P ζ := hPζ
  -- the double root
  have hroot : ∀ l, ζ l - ζ l ^ (n + 1) = p := by
    intro l
    have h1 : (P ζ).eval (ζ l) = 0 := (P_eval_eq_zero ζ _).2 ⟨l, rfl⟩
    rw [← hPζ, ← hla, hev] at h1
    linear_combination -h1
  have hξ : ((n : ℂ) + 1) * ζ i₀ ^ n = 1 := by
    have h1 : (derivative (P ζ)).eval (ζ i₀) = 0 := by
      rw [P_split i₀ j₁ hij, ← hζij]
      simp only [derivative_mul, eval_mul, eval_add, eval_sub, eval_X, eval_C, sub_self]
      ring
    rw [← hPζ, ← hla, hdv] at h1
    linear_combination h1
  have hξs : ‖ζ i₀‖ = s := by
    have h1 := congrArg norm hξ
    rw [norm_mul, norm_pow, norm_one] at h1
    have h2 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; ring
    rw [h2] at h1
    replace h1 := h1.trans hs.symm
    exact (pow_left_inj₀ (norm_nonneg _) hs0.le (show n ≠ 0 by omega)).1
      (mul_left_cancel₀ (by positivity) h1)
  have hfar : ∀ l, l ≠ i₀ → l ≠ j₁ → s < ‖ζ l‖ := by
    intro l h1 h2
    by_contra hcon
    push Not at hcon
    have h3 := star_unique (by omega) hξ (by rw [hξs]; exact hcon) ((hroot l).trans (hroot i₀).symm)
    rcases hζi _ _ h3 with h | h | h
    · exact h1 h
    · exact h1 h.1
    · exact h2 h.1
  have hη : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ l, l ≠ i₀ → l ≠ j₁ → s + η < ‖ζ l‖ := by
    refine Filter.eventually_all.2 fun l => ?_
    by_cases h1 : l = i₀
    · simp [h1]
    by_cases h2 : l = j₁
    · simp [h2]
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hfar l h1 h2))] with η hη _ _
    linarith [hη.2]
  obtain ⟨η₀, hη1, hη0⟩ := (hη.and self_mem_nhdsWithin).exists
  exact ⟨ζ, i₀, j₁, η₀, hη0, hij, hζij, hPζ, hζi, hV, hη1⟩

lemma seg_lift {A : Set ℂ} {x y : ℂ} (hx : x ∉ A) (hy : y ∉ A) (h : ∀ t : I, seg x y t ∉ A) :
    ∃ δ : Path (⟨x, hx⟩ : {c : ℂ // c ∉ A}) ⟨y, hy⟩, ∀ t, (δ t : ℂ) = seg x y t := by
  let δ : Path (⟨x, hx⟩ : {c : ℂ // c ∉ A}) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨seg x y t, h t⟩
      continuous_toFun := (seg x y).continuous.subtype_mk _
      source' := Subtype.ext (seg x y).source
      target' := Subtype.ext (seg x y).target }
  exact ⟨δ, fun t => rfl⟩

lemma lasso_val {A : Set ℂ} {x y p : ℂ} {hx : x ∉ A} {hy : y ∉ A}
    (δ : Path (⟨x, hx⟩ : {c : ℂ // c ∉ A}) ⟨y, hy⟩) (κ : Path (⟨y, hy⟩ : {c : ℂ // c ∉ A}) ⟨y, hy⟩)
    (hδ : ∀ t, (δ t : ℂ) = seg x y t) (hκ : ∀ t, (κ t : ℂ) = circ p y t) (t : I) :
    (((δ.trans κ).trans δ.symm) t : ℂ) = (((seg x y).trans (circ p y)).trans (seg x y).symm) t := by
  simp only [Path.trans_apply, Path.symm_apply]
  split_ifs
  · exact hδ _
  · exact hκ _
  · exact hδ _

lemma path_transfer {A B : Set ℂ} (h : ∀ c, c ∉ A → c ∉ B) {x y : ℂ} (hx : x ∉ A) (hy : y ∉ A)
    (hx' : x ∉ B) (hy' : y ∉ B) (β : Path (⟨x, hx⟩ : {c : ℂ // c ∉ A}) ⟨y, hy⟩) :
    ∃ γ : Path (⟨x, hx'⟩ : {c : ℂ // c ∉ B}) ⟨y, hy'⟩, ∀ t, (γ t : ℂ) = (β t : ℂ) := by
  have hJ : Continuous fun c : {c : ℂ // c ∉ A} => (⟨c.1, h c.1 c.2⟩ : {c : ℂ // c ∉ B}) :=
    continuous_subtype_val.subtype_mk _
  exact ⟨β.map hJ, fun t => rfl⟩

lemma R_line_eq [NeZero n] (R : C(Compl n, UConf (n + 1))) {b b' v : Fin n → ℂ}
    (hla : ∀ c, line b c = aline b' v c) (c : {c : ℂ // c ∉ Punct b})
    (c' : {c : ℂ // c ∉ APunct b' v}) (h : c.1 = c'.1) : R (incl b c) = R (aincl b' v c') := by
  have h1 : (incl b c).1 = (aincl b' v c').1 := by
    have h2 : (incl b c).1 = line b c.1 := rfl
    have h3 : (aincl b' v c').1 = aline b' v c'.1 := rfl
    rw [h2, h3, h, hla]
  rw [Subtype.ext h1]

lemma star_transfer [NeZero n] (R : C(Compl n, UConf (n + 1))) {b b' v : Fin n → ℂ}
    (hla : ∀ c, line b c = aline b' v c) {x q : ℂ} (h0 : x ∉ Punct b) (h0' : x ∉ APunct b' v)
    (hq : q ∉ APunct b' v) (δ : Path (⟨x, h0'⟩ : {c : ℂ // c ∉ APunct b' v}) ⟨q, hq⟩)
    (κ : Path (⟨q, hq⟩ : {c : ℂ // c ∉ APunct b' v}) ⟨q, hq⟩) :
    ∃ γ : Path (⟨x, h0⟩ : {c : ℂ // c ∉ Punct b}) ⟨x, h0⟩,
      (∀ t, (γ t : ℂ) = (((δ.trans κ).trans δ.symm) t : ℂ)) ∧
      ∀ t, R (incl b (γ t)) = R (aincl b' v (((δ.trans κ).trans δ.symm) t)) := by
  have hPe : ∀ c, c ∉ APunct b' v → c ∉ Punct b := fun c h h' => h (by
    show aline b' v c ∈ Disc n
    rw [← hla]; exact h')
  obtain ⟨γ, hγ⟩ := path_transfer hPe h0' h0' h0 h0 ((δ.trans κ).trans δ.symm)
  exact ⟨γ, hγ, fun t => R_line_eq R hla _ _ (hγ t)⟩

lemma star_core [NeZero n] {R : C(Compl n, UConf (n + 1))}
    (hR : ∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1) (hn : 2 ≤ n)
    {b b' v : Fin n → ℂ}
    (hev : ∀ c x, (f (line b c)).eval x = x ^ (n + 1) - x + c)
    (hdv : ∀ c x, (derivative (f (line b c))).eval x = ((n : ℂ) + 1) * x ^ n - 1)
    (hla : ∀ c, line b c = aline b' v c) (s : ℝ) (hs0 : 0 < s) (hs : ((n : ℝ) + 1) * s ^ n = 1)
    (hnorm : ∀ p ∈ Punct b, ‖p‖ = (n : ℝ) / (n + 1) * s)
    (h0 : (0 : ℂ) ∉ Punct b) (p : ℂ) (hp : p ∈ Punct b) (hsimp : SimplePunct b' v p) :
    ∃ ε > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ε →
      ∃ γ : Path (⟨0, h0⟩ : {c : ℂ // c ∉ Punct b}) ⟨0, h0⟩,
        (∀ t, (γ t : ℂ) = lasso 0 p ρ t) ∧
        ∀ w : Conf (n + 1), R (incl b ⟨0, h0⟩) = ⟦w⟧ → ∀ j₀, w.1 j₀ = 0 →
          ∃ (l : Fin (n + 1)) (z : C(I, Conf (n + 1))), l ≠ j₀ ∧ z 0 = w ∧
            (∀ t, R (incl b (γ t)) = ⟦z t⟧) ∧ (z 1).1 = w.1 ∘ Equiv.swap j₀ l := by
  obtain ⟨ζ, i₀, j₁, η₀, hη0, hij, hζij, hPζ, hζi, hV, hη1⟩ :=
    star_zeta hn hev hdv hla s hs0 hs p hsimp
  have hp0 : 0 < ‖p‖ := by
    rw [hnorm p hp]
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  obtain ⟨ε₁, hε₁, hB⟩ := partB_strong hR b' v p ζ i₀ j₁ hij hζij hPζ hζi hV η₀ hη0
  refine ⟨min ε₁ ‖p‖, lt_min hε₁ hp0, fun ρ hρ hρε => ?_⟩
  have hρ1 := hρε.trans_le (min_le_left _ _)
  have hρ2 := hρε.trans_le (min_le_right _ _)
  obtain ⟨q, hq⟩ : ∃ q, q = foot 0 p ρ := ⟨_, rfl⟩
  have hqp : q - p = ((ρ / ‖p‖ : ℝ) : ℂ) * (-p) := by
    rw [hq, foot, zero_sub, norm_neg]; push_cast; ring
  have hqn : ‖q - p‖ = ρ := by
    rw [hqp, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hqp' : ‖q‖ < ‖p‖ := by
    have h1 : q = ((1 - ρ / ‖p‖ : ℝ) : ℂ) * p := by
      rw [← sub_add_cancel q p, hqp]; push_cast; ring
    have h2 : ρ / ‖p‖ < 1 := (div_lt_one hp0).2 hρ2
    have h3 : 0 < ρ / ‖p‖ := by positivity
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  obtain ⟨hqA, κ, hκ, hB⟩ := hB q (by rw [hqn]; exact hρ) (by rw [hqn]; exact hρ1)
  have hPe : ∀ c, c ∈ APunct b' v ↔ c ∈ Punct b := fun c => by
    show aline b' v c ∈ Disc n ↔ line b c ∈ Disc n
    rw [hla]
  have hsegn : ∀ t : I, ‖seg 0 q t‖ < ‖p‖ := by
    intro t
    show ‖0 + ((t : ℝ) : ℂ) * (q - 0)‖ < _
    rw [zero_add, sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg t.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.2.2) hqp'
  have hsegA : ∀ t : I, seg 0 q t ∉ APunct b' v := by
    intro t h
    have h1 := hsegn t
    rw [hnorm _ ((hPe _).1 h), hnorm p hp] at h1
    exact lt_irrefl _ h1
  have h0' : (0 : ℂ) ∉ APunct b' v := fun h => h0 ((hPe 0).1 h)
  obtain ⟨δ, hδ⟩ := seg_lift h0' hqA hsegA
  obtain ⟨γ, hγ, hγR⟩ := star_transfer R hla h0 h0' hqA δ κ
  have hγ0 : R (incl b ⟨0, h0⟩) = R (aincl b' v ⟨0, h0'⟩) := by
    have := hγR 0
    rwa [γ.source, Path.source] at this
  refine ⟨γ, fun t => ?_, fun w hw j₀ hj₀ => ?_⟩
  · rw [hγ, lasso, ← hq]
    exact lasso_val δ κ hδ hκ t
  obtain ⟨i, j, z, hz, τ, hij', hz0, hzR, -, -, -, ⟨z', hz'0, hz'R, hz'1⟩, e, he1, he2, hcl⟩ :=
    hB ⟨0, h0'⟩ δ w (hγ0.symm.trans hw)
  -- the root starting at `0` stays inside
  have hin : ∀ t, 0 < s - ‖(z t).1 j₀‖ := by
    refine sign_const _ (continuous_const.sub ((continuous_apply j₀).comp
      (continuous_subtype_val.comp z.continuous)).norm) (fun t ht => ?_) ?_
    · have h1 : f (aline b' v (δ t)) = P (z t).1 := (hR (aincl b' v (δ t)) (z t)).1 (hzR t)
      have h2 : (P (z t).1).eval ((z t).1 j₀) = 0 := (P_eval_eq_zero _ _).2 ⟨j₀, rfl⟩
      rw [← h1, hδ, ← hla, hev] at h2
      have h3 := star_barrier hs (sub_eq_zero.1 ht).symm h2
      rw [← hnorm p hp] at h3
      exact absurd (hsegn t) (not_lt.2 h3)
    · rw [hz0, hj₀, norm_zero, sub_zero]; exact hs0
  have hj : j₀ = i ∨ j₀ = j := by
    by_contra hcon
    push Not at hcon
    have h1 : e.symm j₀ ≠ i₀ := fun h => hcon.1 (by rw [← he1, ← h]; simp)
    have h2 : e.symm j₀ ≠ j₁ := fun h => hcon.2 (by rw [← he2, ← h]; simp)
    have h3 := hη1 _ h1 h2
    have h4 := hcl (e.symm j₀)
    rw [Equiv.apply_symm_apply] at h4
    have h5 := norm_sub_norm_le (ζ (e.symm j₀)) ((z 1).1 j₀)
    rw [norm_sub_rev] at h5
    linarith [hin 1]
  have hlift : ∀ t, R (incl b (γ t)) = ⟦z' t⟧ := fun t => (hγR t).trans (hz'R t)
  rcases hj with rfl | rfl
  · exact ⟨j, z', hij'.symm, hz'0, hlift, hz'1⟩
  · exact ⟨i, z', hij', hz'0, hlift, by rw [Equiv.swap_comm]; exact hz'1⟩

lemma star_final [NeZero n] {R : C(Compl n, UConf (n + 1))}
    (hR : ∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1) (hn3 : 3 ≤ n)
    {b b' v : Fin n → ℂ}
    (hev' : ∀ c x, (f (line b c)).eval x = x ^ (n + 1) - x + c)
    (hdv : ∀ c x, (derivative (f (line b c))).eval x = ((n : ℂ) + 1) * x ^ n - 1)
    (hla : ∀ c, line b c = aline b' v c) (s : ℝ) (hs0 : 0 < s) (hs : ((n : ℝ) + 1) * s ^ n = 1)
    (hnorm : ∀ p ∈ Punct b, ‖p‖ = (n : ℝ) / (n + 1) * s) (h0 : (0 : ℂ) ∉ Punct b)
    (hcard : (Punct b).ncard = n) (hsimp : ∀ p ∈ Punct b, SimplePunct b' v p) :
    ∃ ε > 0, ∀ ρ : ℝ, 0 < ρ → ρ < ε →
      ∃ γ : ℂ → Path (⟨0, h0⟩ : {c : ℂ // c ∉ Punct b}) ⟨0, h0⟩,
        (∀ p ∈ Punct b, ∀ t, (γ p t : ℂ) = lasso 0 p ρ t) ∧
        (∀ w : Conf (n + 1), R (incl b ⟨0, h0⟩) = ⟦w⟧ → ∃ j₀, ∀ p ∈ Punct b,
          ∃ (l : Fin (n + 1)) (z : C(I, Conf (n + 1))), l ≠ j₀ ∧ z 0 = w ∧
            (∀ t, R (incl b (γ p t)) = ⟦z t⟧) ∧ (z 1).1 = w.1 ∘ Equiv.swap j₀ l) ∧
        ¬ ∃ (w : Conf (n + 1)) (P : Fin n → ℂ), (∀ k, P k ∈ Punct b) ∧
          ∀ k : Fin n, ∃ z : C(I, Conf (n + 1)), z 0 = w ∧
            (∀ t, R (incl b (γ (P k) t)) = ⟦z t⟧) ∧
            (z 1).1 = w.1 ∘ Equiv.swap k.castSucc k.succ := by
  have hn : 2 ≤ n := by omega
  have hfin : (Punct b).Finite := by
    apply Set.finite_of_ncard_pos; rw [hcard]; omega
  have core : ∀ p, ∃ ε > 0, p ∈ Punct b → ∀ ρ : ℝ, 0 < ρ → ρ < ε →
      ∃ γ : Path (⟨0, h0⟩ : {c : ℂ // c ∉ Punct b}) ⟨0, h0⟩,
        (∀ t, (γ t : ℂ) = lasso 0 p ρ t) ∧
        ∀ w : Conf (n + 1), R (incl b ⟨0, h0⟩) = ⟦w⟧ → ∀ j₀, w.1 j₀ = 0 →
          ∃ (l : Fin (n + 1)) (z : C(I, Conf (n + 1))), l ≠ j₀ ∧ z 0 = w ∧
            (∀ t, R (incl b (γ t)) = ⟦z t⟧) ∧ (z 1).1 = w.1 ∘ Equiv.swap j₀ l := by
    intro p
    by_cases hp : p ∈ Punct b
    · obtain ⟨ε, hε, h⟩ := star_core hR hn hev' hdv hla s hs0 hs hnorm h0 p hp (hsimp p hp)
      exact ⟨ε, hε, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hp⟩
  choose εp hεp hcore using core
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ Punct b, ε < εp p := by
    refine (Filter.eventually_all_finite hfin).2 fun p _ => ?_
    filter_upwards [Ioo_mem_nhdsGT (hεp p)] with ε hε using hε.2
  obtain ⟨ε, hε1, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨ε, hε, fun ρ hρ hρε => ?_⟩
  have hg : ∀ p, ∃ γ : Path (⟨0, h0⟩ : {c : ℂ // c ∉ Punct b}) ⟨0, h0⟩,
      p ∈ Punct b → (∀ t, (γ t : ℂ) = lasso 0 p ρ t) ∧
        ∀ w : Conf (n + 1), R (incl b ⟨0, h0⟩) = ⟦w⟧ → ∀ j₀, w.1 j₀ = 0 →
          ∃ (l : Fin (n + 1)) (z : C(I, Conf (n + 1))), l ≠ j₀ ∧ z 0 = w ∧
            (∀ t, R (incl b (γ t)) = ⟦z t⟧) ∧ (z 1).1 = w.1 ∘ Equiv.swap j₀ l := by
    intro p
    by_cases hp : p ∈ Punct b
    · obtain ⟨γ, h⟩ := hcore p hp ρ hρ (hρε.trans (hε1 p hp))
      exact ⟨γ, fun _ => h⟩
    · exact ⟨Path.refl _, fun h => absurd h hp⟩
  choose γ hγ using hg
  have hpos : ∀ w : Conf (n + 1), R (incl b ⟨0, h0⟩) = ⟦w⟧ → ∃ j₀, w.1 j₀ = 0 := by
    intro w hw
    have h1 : f (line b 0) = P w.1 := (hR (incl b ⟨0, h0⟩) w).1 hw
    rw [← P_eval_eq_zero, ← h1, hev']
    simp
  refine ⟨γ, fun p hp => (hγ p hp).1, fun w hw => ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hpos w hw
    exact ⟨j₀, fun p hp => (hγ p hp).2 w hw j₀ hj₀⟩
  · rintro ⟨w, Q, hQ, hk⟩
    have hw : R (incl b ⟨0, h0⟩) = ⟦w⟧ := by
      obtain ⟨z, hz0, hzR, -⟩ := hk ⟨0, by omega⟩
      have := hzR 0
      rwa [hz0, (γ _).source] at this
    obtain ⟨j₀, hj₀⟩ := hpos w hw
    have key : ∀ k : Fin n, j₀ = k.castSucc ∨ j₀ = k.succ := by
      intro k
      obtain ⟨z, hz0, hzR, hz1⟩ := hk k
      obtain ⟨l, z', hl, hz'0, hz'R, hz'1⟩ := (hγ _ (hQ k)).2 w hw j₀ hj₀
      have h1 := lift_end z z' hz0 hz'0
        ((((γ (Q k)).map (incl b).continuous).map R.continuous).cast hw.symm hw.symm)
        ((((γ (Q k)).map (incl b).continuous).map R.continuous).cast hw.symm hw.symm)
        (fun t => hzR t) (fun t => hz'R t) (Path.Homotopic.refl _)
      rw [← h1, hz1] at hz'1
      have h2 := w.2 (congrFun hz'1 j₀)
      rw [Equiv.swap_apply_left] at h2
      by_contra hcon
      push Not at hcon
      rw [Equiv.swap_apply_of_ne_of_ne hcon.1 hcon.2] at h2
      exact hl h2.symm
    have a1 := key ⟨0, by omega⟩
    have a2 := key ⟨2, by omega⟩
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at a1 a2
    omega

theorem partD1 [NeZero n] {R : C(Compl n, UConf (n + 1))}
    (hR : ∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = P z.1) : StarClaim R := by
  intro hn3
  have hn : 2 ≤ n := by omega
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hT := ncard_pow_eq n (by omega) _ (one_div_ne_zero (cast_ne n))
  have hcard : (Punct (starPt n)).ncard = n := by
    rw [punct_star hn, Set.ncard_image_of_injective _
      (mul_right_injective₀ (div_ne_zero hn0 (cast_ne n))), hT]
  obtain ⟨x₀, hx₀⟩ : {x : ℂ | x ^ n = 1 / ((n : ℂ) + 1)}.Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero; rw [hT]; omega
  have hnn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    have : (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]; push_cast; ring
  have hTn : ∀ x : ℂ, x ^ n = 1 / ((n : ℂ) + 1) → ‖x‖ ^ n = 1 / ((n : ℝ) + 1) := by
    intro x hx; rw [← norm_pow, hx, norm_div, norm_one, hnn]
  obtain ⟨s, hsdef⟩ : ∃ s, s = ‖x₀‖ := ⟨_, rfl⟩
  have hs1 : s ^ n = 1 / ((n : ℝ) + 1) := by rw [hsdef]; exact hTn _ hx₀
  have hs : ((n : ℝ) + 1) * s ^ n = 1 := by rw [hs1]; field_simp
  have hs0 : 0 < s := by
    refine lt_of_le_of_ne (by rw [hsdef]; exact norm_nonneg _) fun h => ?_
    rw [← h, zero_pow (by omega), mul_zero] at hs; exact zero_ne_one hs
  have hnorm : ∀ p ∈ Punct (starPt n), ‖p‖ = (n : ℝ) / (n + 1) * s := by
    intro p hp
    rw [punct_star hn] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    have h1 : ‖x‖ = s :=
      (pow_left_inj₀ (norm_nonneg _) hs0.le (by omega)).1 ((hTn x hx).trans hs1.symm)
    show ‖(n : ℂ) / (n + 1) * x‖ = _
    rw [norm_mul, norm_div, hnn, h1, Complex.norm_natCast]
  have h0 : (0 : ℂ) ∉ Punct (starPt n) := by
    intro h
    have h1 := hnorm 0 h
    rw [norm_zero] at h1
    have : 0 < (n : ℝ) / (n + 1) * s := by positivity
    linarith
  exact ⟨hcard, h0, star_final hR hn3 (star_eval hn) (star_deriv hn) (line_eq_aline (starPt n))
    s hs0 hs hnorm h0 hcard ((partB' n (starPt n)).2 hcard)⟩

/-! ### The question: good choices, renumbered punctures, other paths -/

section question

lemma swap_ne {k l : Fin n} (h : l ≠ k) :
    Equiv.swap l.castSucc l.succ ≠ Equiv.swap k.castSucc k.succ := by
  intro h0
  have h1 := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e k.castSucc) h0
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_def] at h1
  have h2 : (l : ℕ) ≠ k := fun h' => h (Fin.ext h')
  split_ifs at h1 with h3 h4 <;>
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

variable [NeZero n] {R : C(Compl n, UConf (n + 1))} {b : Fin n → ℂ}
  {x : {c : ℂ // c ∉ Punct b}} {w : Conf (n + 1)}

/-- the loop of unordered configurations described by a loop in the punctured line -/
noncomputable def img (R : C(Compl n, UConf (n + 1))) (hw : R (incl b x) = ⟦w⟧) (γ : Path x x) :
    Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧ :=
  ((γ.map (incl b).continuous).map R.continuous).cast hw.symm hw.symm

lemma toBraid_img (hw : R (incl b x) = ⟦w⟧) (γ : Path x x) :
    toBraid R b x w hw (FundamentalGroup.fromPath ⟦γ⟧) = FundamentalGroup.fromPath ⟦img R hw γ⟧ := by
  show FundamentalGroup.mapOfEq R hw
        (FundamentalGroup.map (incl b) x (FundamentalGroup.fromPath ⟦γ⟧)) = _
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

/-- Equality with a half twist, or another exchange, determines where the roots go. -/
lemma not_both (hw : R (incl b x) = ⟦w⟧) (hwm : StrictMono fun j => (w.1 j).re) (γ : Path x x)
    (i j : Fin (n + 1)) (hE : Exchanges R w γ i j) (k : Fin n)
    (hne : Equiv.swap i j ≠ Equiv.swap k.castSucc k.succ) (t : Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧)
    (ht : ∀ s : I, ∃ h, t s = ⟦⟨halfTwist w.1 k s, h⟩⟧) :
    ¬ MapsTo R hw γ t ∧ ¬ Exchanges R w γ k.castSucc k.succ := by
  obtain ⟨z, hz0, hz, hz1⟩ := hE
  have fin : ∀ z' : C(I, Conf (n + 1)), z 1 = z' 1 →
      (z' 1).1 = w.1 ∘ Equiv.swap k.castSucc k.succ → False := by
    intro z' h1 h2
    rw [← h1, hz1] at h2
    exact hne (Equiv.ext fun l => w.2 (congrFun h2 l))
  constructor
  · intro h
    have h' : (img R hw γ).Homotopic t := by
      have h2 := (toBraid_img hw γ).symm.trans h
      exact Quotient.exact h2
    obtain ⟨zT, hzT⟩ := twist_lift w hwm k
    refine fin zT (lift_end z zT hz0 zT.source _ t (fun s => hz s) (fun s => ?_) h') ?_
    · obtain ⟨h3, h4⟩ := ht s
      rw [h4]; congr 1; exact Subtype.ext (hzT s).symm
    · exact congrArg Subtype.val zT.target
  · rintro ⟨z', hz0', hz', hz1'⟩
    exact fin z' (lift_end z z' hz0 hz0' (img R hw γ) (img R hw γ) (fun s => hz s)
      (fun s => hz' s) (Path.Homotopic.refl _)) hz1'

/-- conjugating by a loop `δ` does not change "once around `p`" -/
lemma around_conj {A : Set ℂ} {y : {c : ℂ // c ∉ A}} {p : ℂ} {γ : Path y y} (h : OnceAround p γ)
    (δ : Path y y) : OnceAround p ((δ.trans γ).trans δ.symm) := by
  obtain ⟨q, α, κ, h1, h2, h3⟩ := h
  refine ⟨q, δ.trans α, κ, h1, h2, ?_⟩
  have e : cl ((δ.trans γ).trans δ.symm) =
      cl (((δ.trans α).trans κ).trans (δ.trans α).symm) := by
    simp only [cl_trans, cl_symm, cl_eq h3, CategoryTheory.Groupoid.inv_eq_inv,
      CategoryTheory.IsIso.inv_comp, CategoryTheory.Category.assoc]
  exact Quotient.exact e

/-- the straight loop goes once around its puncture -/
lemma around_lasso {A : Set ℂ} {c₀ p : ℂ} (hc : c₀ ∉ A) (hp : p ∈ A) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : ∀ c ∈ A, c ≠ p → ρ < ‖c - p‖)
    (γ : Path (⟨c₀, hc⟩ : {c : ℂ // c ∉ A}) ⟨c₀, hc⟩) (hγ : ∀ s, (γ s : ℂ) = lasso c₀ p ρ s) :
    OnceAround p γ := by
  have hcp : c₀ ≠ p := fun h => hc (h ▸ hp)
  have hn0 : 0 < ‖c₀ - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hcp)
  have hq : ‖foot c₀ p ρ - p‖ = ρ := by
    rw [foot, add_sub_cancel_left, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
      norm_norm, div_self hn0.ne', mul_one, Real.norm_of_nonneg hρ.le]
  -- the three pieces are read off from the loop itself
  have hval : ∀ s : I, lasso c₀ p ρ s ∉ A := fun s => by rw [← hγ]; exact (γ s).2
  have hC : ∀ s : I, circ p (foot c₀ p ρ) s ∉ A := by
    intro s h0
    have h1 : ‖circ p (foot c₀ p ρ) s - p‖ = ρ := by
      have : (2 * Real.pi * Complex.I * ((s : ℝ) : ℂ)) =
          ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
      show ‖p + (foot c₀ p ρ - p) * Complex.exp (2 * Real.pi * Complex.I * ((s : ℝ) : ℂ)) - p‖ = ρ
      rw [add_sub_cancel_left, norm_mul, hq, this, Complex.norm_exp_ofReal_mul_I, mul_one]
    by_cases h2 : circ p (foot c₀ p ρ) s = p
    · rw [h2, sub_self, norm_zero] at h1; exact hρ.ne h1
    · exact (hs _ h0 h2).ne' h1
  have hS : ∀ s : I, seg c₀ (foot c₀ p ρ) s ∉ A := by
    intro s
    have h4 : seg c₀ (foot c₀ p ρ) s ∈ Set.range (lasso c₀ p ρ) := by
      rw [lasso, Path.trans_range, Path.symm_range]; exact Or.inr ⟨s, rfl⟩
    obtain ⟨u, hu⟩ := h4
    rw [← hu]; exact hval _
  have hqA : foot c₀ p ρ ∉ A := by
    have := hS 1
    rwa [(seg c₀ (foot c₀ p ρ)).target] at this
  obtain ⟨δ, hδ⟩ := seg_lift hc hqA hS
  let κ : Path (⟨foot c₀ p ρ, hqA⟩ : {c : ℂ // c ∉ A}) ⟨foot c₀ p ρ, hqA⟩ :=
    { toFun := fun s => ⟨circ p (foot c₀ p ρ) s, hC s⟩
      continuous_toFun := (circ p (foot c₀ p ρ)).continuous.subtype_mk _
      source' := Subtype.ext (circ p (foot c₀ p ρ)).source
      target' := Subtype.ext (circ p (foot c₀ p ρ)).target }
  refine ⟨⟨foot c₀ p ρ, hqA⟩, δ, κ, fun c h h' => ?_, fun s => rfl, ?_⟩
  · show ‖foot c₀ p ρ - p‖ < _
    rw [hq]; exact hs c h h'
  · have : γ = (δ.trans κ).trans δ.symm := by
      ext s
      rw [hγ, lasso_val δ κ hδ (fun _ => rfl) s]
      rfl
    rw [this]

/-- renumbering punctures and loops together preserves all hypotheses -/
lemma hyp_relabel {p : Fin n → ℂ} {γ : Fin n → Path x x}
    {t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧} (h : Hyp b x w p γ t) (g : Equiv.Perm (Fin n)) :
    Hyp b x w (p ∘ g) (γ ∘ g) t where
  card := h.card
  inj := h.inj.comp g.injective
  range := by rw [g.surjective.range_comp]; exact h.range
  around k := h.around (g k)
  gen := by
    have : (Set.range fun k => FundamentalGroup.fromPath ⟦(γ ∘ g) k⟧) =
        Set.range fun k => FundamentalGroup.fromPath (⟦γ k⟧ : Path.Homotopic.Quotient x x) :=
      g.surjective.range_comp fun k => FundamentalGroup.fromPath ⟦γ k⟧
    rw [this]; exact h.gen
  surj := h.surj
  roots := h.roots
  artin := h.artin
  gen_t := h.gen_t

/-- conjugating the whole system by one loop preserves all hypotheses -/
lemma hyp_conj {p : Fin n → ℂ} {γ : Fin n → Path x x}
    {t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧} (h : Hyp b x w p γ t) (δ : Path x x) :
    Hyp b x w p (fun k => (δ.trans (γ k)).trans δ.symm) t where
  card := h.card
  inj := h.inj
  range := h.range
  around k := around_conj (h.around k) δ
  gen := by
    set D : FundamentalGroup {c : ℂ // c ∉ Punct b} x := FundamentalGroup.fromPath ⟦δ⟧ with hD
    have e : (Set.range fun k => (FundamentalGroup.fromPath ⟦(δ.trans (γ k)).trans δ.symm⟧ :
        FundamentalGroup {c : ℂ // c ∉ Punct b} x)) =
        (MulAut.conj D⁻¹).toMonoidHom '' Set.range fun k => FundamentalGroup.fromPath ⟦γ k⟧ := by
      rw [← Set.range_comp]
      congr 1
      funext k
      show _ = D⁻¹ * FundamentalGroup.fromPath ⟦γ k⟧ * D⁻¹⁻¹
      rw [inv_inv, mul_assoc]
      rfl
    rw [e, ← MonoidHom.map_closure, h.gen, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact (MulAut.conj D⁻¹).surjective
  surj := h.surj
  roots := h.roots
  artin := h.artin
  gen_t := h.gen_t

theorem line_answer (hn : 3 < n) (hA : ∀ a, Function.Bijective (FundamentalGroup.map R a))
    (hC : RealLineClaim R) (b : Fin n → ℂ) (r : Fin (n + 1) → ℝ) (hb : RealLine b r) :
    LineAnswer hn R b := by
  obtain ⟨p, hinj, hrange, hpim, hpb, hmain⟩ := hC.2 b r hb
  refine ⟨p, hpim, hpb, fun c₀ hc₀ hnear => ?_⟩
  obtain ⟨hc, w, hw, hwm, ε, hε, H⟩ := hmain c₀ hc₀ hnear
  refine ⟨hc, w, hw, ε, hε, fun ρ hρ => ?_⟩
  obtain ⟨hsmall, γ, t, hγ, ht, hmap, hgen, hgent, hsurj, hperm, hpath, -⟩ := H ρ hρ
  have hinjR : Function.Injective (FundamentalGroup.mapOfEq R hw) := by
    exact (MulEquiv.injective (CategoryTheory.eqToIso
      (congrArg FundamentalGroupoid.mk hw)).conj).comp (hA _).1
  have hsurj' : Function.Surjective (FundamentalGroup.map (incl b) ⟨c₀, hc⟩) :=
    Function.Surjective.of_comp_left (f := FundamentalGroup.mapOfEq R hw)
      (g := FundamentalGroup.map (incl b) ⟨c₀, hc⟩) hsurj hinjR
  have hHyp : Hyp b ⟨c₀, hc⟩ w p γ t :=
    { card := hb.2.2
      inj := hinj
      range := hrange
      around := fun k => around_lasso hc (hrange ▸ Set.mem_range_self k) (hρ k).1 (hsmall k) (γ k) (hγ k)
      gen := hgen
      surj := hsurj'
      roots := hwm
      artin := ht
      gen_t := hgent }
  have hex : ∀ k, Exchanges R w (γ k) k.castSucc k.succ := by
    intro k
    obtain ⟨z, hz0, hz, hz1⟩ := hperm k 1
    refine ⟨z, Subtype.ext hz0, hz, ?_⟩
    rw [hz1, hz0]; rfl
  refine ⟨γ, t, hγ, ⟨hHyp, fun k => ⟨hmap k, hex k⟩⟩, fun g => ⟨hyp_relabel hHyp g, fun k hk => ?_⟩, ?_⟩
  · exact not_both hw hwm _ _ _ (hex (g k)) k (swap_ne hk) (t k) (ht k)
  · obtain ⟨δ, z, hz0, hz, hz1⟩ := hpath ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp)
    have hE : Exchanges R w ((δ.trans (γ ⟨0, by omega⟩)).trans δ.symm) ⟨0, by omega⟩
        ⟨2, by omega⟩ := ⟨z, hz0, hz, hz1⟩
    have hne : Equiv.swap (⟨0, by omega⟩ : Fin (n + 1)) ⟨2, by omega⟩ ≠
        Equiv.swap (⟨0, by omega⟩ : Fin n).castSucc (⟨0, by omega⟩ : Fin n).succ := by
      intro h0
      have h1 := congrArg (fun e : Equiv.Perm (Fin (n + 1)) => e ⟨0, by omega⟩) h0
      have h2 : Equiv.swap (⟨0, by omega⟩ : Fin n).castSucc (⟨0, by omega⟩ : Fin n).succ
          (⟨0, by omega⟩ : Fin (n + 1)) = (⟨0, by omega⟩ : Fin n).succ := Equiv.swap_apply_left _ _
      simp only [Equiv.swap_apply_left] at h1
      rw [h2] at h1
      have h3 : (2 : ℕ) = 0 + 1 := congrArg Fin.val h1
      omega
    have hnb := not_both hw hwm _ _ _ hE ⟨0, by omega⟩ hne (t ⟨0, by omega⟩) (ht _)
    exact ⟨δ, hyp_conj hHyp δ, hE, hnb.1, hnb.2⟩

end question

/-! ### assembly -/

/-- All the more general claims, for every `n ≥ 1`. -/
theorem all_claims : ∀ (n : ℕ) [NeZero n],
    ∃ R : C(Compl n, UConf (n + 1)),
      (∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = ∏ j, (X - C (z.1 j))) ∧
      HomeoClaim R ∧ LineClaim R ∧ ConstantLineClaim n ∧ RealLineClaim R ∧ StarClaim R ∧
      OtherCoefficientClaim R := by
  intro n _
  obtain ⟨R, hR⟩ := exists_R (n := n)
  exact ⟨R, hR, partA hR, partB hR, partB' n, partC hR, partD1 hR, partD2 hR⟩

/-- The standard half twists at a configuration with increasing real parts form an Artin system; the
base change is constant. -/
lemma artin_refl {n : ℕ} {w : Conf (n + 1)} (hwm : StrictMono fun j => (w.1 j).re)
    {t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧}
    (ht : ∀ k, ∀ s : I, ∃ h, t k s = ⟦⟨halfTwist w.1 k s, h⟩⟧) : ArtinSystem w t := by
  refine ⟨w, Path.refl w, t, hwm, ht, fun k => ?_⟩
  have e : forget (Path.refl w) = Path.refl (⟦w⟧ : UConf (n + 1)) := Path.ext (funext fun _ => rfl)
  rw [e, Path.refl_symm]
  have h1 : (((Path.refl _).trans (t k)).trans (Path.refl _)).Homotopic
      ((Path.refl _).trans (t k)) := ⟨Path.Homotopy.transRefl _⟩
  have h2 : ((Path.refl _).trans (t k)).Homotopic (t k) := ⟨Path.Homotopy.reflTrans _⟩
  exact (h1.trans h2).symm

/-- The special case `Hyp` satisfies all the hypotheses of the question. -/
lemma given_of_hyp {n : ℕ} [NeZero n] {b : Fin n → ℂ} {x : {c : ℂ // c ∉ Punct b}}
    {w : Conf (n + 1)} {p : Fin n → ℂ} {γ : Fin n → Path x x}
    {t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧} (h : Hyp b x w p γ t) :
    Given (0 : Fin n) b x w p γ t where
  card := h.card
  inj := h.inj
  range := h.range
  around := h.around
  gen := h.gen
  surj := h.surj
  artin := artin_refl h.roots h.artin
  gen_t := h.gen_t

/-- For every `n > 3`, all hypotheses of the question hold for some data for which both claims are true
at every index, and for other data for which both claims fail at some index. -/
theorem question_examples (n : ℕ) (hn : 3 < n) :
    ∃ R : C(Compl n, UConf (n + 1)),
      (∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = ∏ j, (X - C (z.1 j))) ∧
      (∀ a, Function.Bijective (FundamentalGroup.map R a)) ∧
      (∃ (i : Fin n) (b : Fin n → ℂ) (x : {c : ℂ // c ∉ PunctAt i b}) (w : Conf (n + 1))
        (hw : R (inclAt i b x) = ⟦w⟧) (p : Fin n → ℂ) (γ : Fin n → Path x x)
        (t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧), Given i b x w p γ t ∧
        ∀ k, SendsTo R hw (γ k) (t k) ∧ Swaps R w (γ k) k.castSucc k.succ) ∧
      (∃ (i : Fin n) (b : Fin n → ℂ) (x : {c : ℂ // c ∉ PunctAt i b}) (w : Conf (n + 1))
        (hw : R (inclAt i b x) = ⟦w⟧) (p : Fin n → ℂ) (γ : Fin n → Path x x)
        (t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧), Given i b x w p γ t ∧
        ∃ k, ¬ SendsTo R hw (γ k) (t k) ∧ ¬ Swaps R w (γ k) k.castSucc k.succ) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨R, hR, hA, -, -, hC, -, -⟩ := all_claims n
  obtain ⟨b, r, hb⟩ := hC.1
  have hb0 : (b 0).im = 0 := b_real hb.2.1
  obtain ⟨p, -, hpb, H⟩ := line_answer hn hA.2.2 hC b r hb
  have hpos : ∀ k, 0 < ‖p k - b 0‖ := fun k => norm_pos_iff.2 (sub_ne_zero.2 (hpb k))
  obtain ⟨η, hη, hη0⟩ : ∃ η : ℝ, (∀ k, η < ‖p k - b 0‖) ∧ 0 < η := by
    have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k, η < ‖p k - b 0‖ :=
      Filter.eventually_all.2 fun k => by
        filter_upwards [Ioo_mem_nhdsGT (hpos k)] with η hη using hη.2
    exact (hev.and self_mem_nhdsWithin).exists
  obtain ⟨hc, w, hw, ε, hε, H'⟩ := H (b 0 + η * Complex.I) (by simpa [hb0] using hη0) (fun k => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hη0.le]
    exact hη k)
  obtain ⟨γ, t, -, hgood, hrel, -⟩ :=
    H' (fun _ => ε / 2) (fun _ => ⟨by positivity, by linarith⟩)
  obtain ⟨h1, h2⟩ := hrel (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
  exact ⟨R, hR, hA.2.2,
    ⟨0, b, ⟨_, hc⟩, w, hw, p, γ, t, given_of_hyp hgood.1, hgood.2⟩,
    ⟨0, b, ⟨_, hc⟩, w, hw, _, _, t, given_of_hyp h1, ⟨0, by omega⟩,
      h2 _ (by simp [Fin.ext_iff])⟩⟩

theorem main_proof : type_of% @OMA.S_mo_402961.main := by
  intro n hn
  obtain ⟨R, hR, hA, -, i, b, x, w, hw, p, γ, t, hG, k, h1, h2⟩ := question_examples n hn
  exact ⟨R, hR, hA, fun h => h1 (h i b x w hw p γ t hG k), fun h => h2 (h i b x w hw p γ t hG k)⟩

end OMA.Aux

theorem OMA.solution : type_of% @OMA.S_mo_402961.main := by
  exact OMA.Aux.main_proof
