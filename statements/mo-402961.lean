import Mathlib

/-!
MathOverflow 402961
Source: https://mathoverflow.net/questions/402961/braid-group-and-the-fundamental-group-of-coefficients-of-polynomials
Credit: @asieke
-/

namespace OMA.S_mo_402961

open Polynomial unitInterval

/-- `f_a = x^(n+1) + ∑_{i=1}^n a_i x^(i-1)`; the coordinate `a_i` is `a ⟨i-1, _⟩`. -/
noncomputable def f {n : ℕ} (a : Fin n → ℂ) : ℂ[X] :=
  X ^ (n + 1) + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)

/-- The discriminant locus: those `a` for which `f_a` has a double root. -/
def Disc (n : ℕ) : Set (Fin n → ℂ) := {a | ∃ x : ℂ, (X - C x) ^ 2 ∣ f a}

/-- The space `ℂ^n ∖ Δ`. -/
abbrev Compl (n : ℕ) := {a : Fin n → ℂ // a ∉ Disc n}

/-- Ordered configurations of `m` distinct points of the plane. -/
abbrev Conf (m : ℕ) := {z : Fin m → ℂ // Function.Injective z}

/-- Two ordered configurations are identified when they differ by a relabelling. -/
instance confSetoid (m : ℕ) : Setoid (Conf m) where
  r z z' := ∃ g : Equiv.Perm (Fin m), z'.1 = z.1 ∘ g
  iseqv :=
    { refl := fun _ => ⟨1, rfl⟩
      symm := fun ⟨g, h⟩ => ⟨g⁻¹, by rw [h]; funext j; simp⟩
      trans := fun ⟨g, h⟩ ⟨g2, h2⟩ => ⟨g * g2, by rw [h2, h]; rfl⟩ }

/-- Unordered configurations of `m` points of the plane. A loop in this space is a geometric braid
on `m` strands, and its fundamental group is the braid group `B(m)`. -/
abbrev UConf (m : ℕ) := Quotient (confSetoid m)

/-- The line of the question's edit: only the coefficient with index `i` varies, all others are fixed
and equal to those of `b`. The index `i` is arbitrary. -/
def coordLine {n : ℕ} (i : Fin n) (b : Fin n → ℂ) (c : ℂ) : Fin n → ℂ := Function.update b i c

/-- The punctures `A` of that line. -/
def PunctAt {n : ℕ} (i : Fin n) (b : Fin n → ℂ) : Set ℂ := {c | coordLine i b c ∈ Disc n}

/-- The inclusion `a_i ↦ (a_1, ..., a_i, ..., a_n)` of the punctured line `ℂ ∖ A` into `ℂ^n ∖ Δ`. -/
def inclAt {n : ℕ} (i : Fin n) (b : Fin n → ℂ) : C({c : ℂ // c ∉ PunctAt i b}, Compl n) where
  toFun c := ⟨coordLine i b c.1, c.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_const.update i continuous_subtype_val

/-- The circle of centre `p` through `q`, traversed once counterclockwise from `q`. -/
noncomputable def circ (p q : ℂ) : Path q q where
  toFun t := p + (q - p) * Complex.exp (2 * Real.pi * Complex.I * ((t : ℝ) : ℂ))
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- The `k`-th positive half twist of a configuration `w`: the points `k` and `k+1` turn
counterclockwise around their midpoint by a half turn, which exchanges them, and all other points
stay fixed. (If `w k` and `w (k+1)` have the same height this is the round half turn; in general it
is the half turn along an ellipse staying in the vertical strip between the two points.) For a
configuration with increasing real parts this is the braid diagram whose only crossing is the one
of strands `k` and `k+1`, that is the standard Artin generator. -/
noncomputable def halfTwist {n : ℕ} (w : Fin (n + 1) → ℂ) (k : Fin n) (t : ℝ) :
    Fin (n + 1) → ℂ := fun j =>
  let m := (w k.castSucc + w k.succ) / 2
  let d := w k.succ - w k.castSucc
  let δ := (Real.cos (Real.pi * t) : ℂ) * d + Complex.I * Real.sin (Real.pi * t) * (d.re : ℂ)
  if j = k.castSucc then m - δ / 2 else if j = k.succ then m + δ / 2 else w j

/-! ### The given information and the two claims of the question -/

/-- `γ` goes once around the puncture `p` of `ℂ ∖ A`: up to homotopy in `ℂ ∖ A` it follows some path
`δ` to a point `q`, turns once counterclockwise on the circle of centre `p` through `q`, which encloses
no other point of `A`, and comes back along `δ`. The path `δ` is not specified, as in the question. -/
def OnceAround {A : Set ℂ} {x : {c : ℂ // c ∉ A}} (p : ℂ) (γ : Path x x) : Prop :=
  ∃ (q : {c : ℂ // c ∉ A}) (δ : Path x q) (κ : Path q q),
    (∀ c ∈ A, c ≠ p → ‖(q : ℂ) - p‖ < ‖c - p‖) ∧ (∀ s, (κ s : ℂ) = circ p q s) ∧
    γ.Homotopic ((δ.trans κ).trans δ.symm)

/-- The path of unordered configurations given by a path of ordered ones. -/
noncomputable def forget {m : ℕ} {w v : Conf m} (θ : Path w v) : Path (⟦w⟧ : UConf m) ⟦v⟧ :=
  θ.map continuous_quotient_mk'

/-- `t_1, ..., t_n` are the Artin generators of `B(n+1)`, in this order, at the base point `w`: there
are a standard configuration `v`, numbered by increasing real part, and an arbitrary path `θ` of
ordered configurations from `w` to `v`, such that `t_k` is the standard half twist of `v_k` and
`v_{k+1}` carried back along `θ`. As `θ` keeps track of the individual points, the numbering of `w` is
the one compatible with `v`. Nothing is required of the position of the points of `w`. -/
def ArtinSystem {n : ℕ} (w : Conf (n + 1)) (t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧) : Prop :=
  ∃ (v : Conf (n + 1)) (θ : Path w v) (τ : Fin n → Path (⟦v⟧ : UConf (n + 1)) ⟦v⟧),
    (StrictMono fun j => (v.1 j).re) ∧
    (∀ k, ∀ s : I, ∃ h, τ k s = ⟦⟨halfTwist v.1 k s, h⟩⟧) ∧
    ∀ k, (t k).Homotopic (((forget θ).trans (τ k)).trans (forget θ).symm)

/-- The information given in the question, for the line through `b` on which the coefficient with index
`i` varies, with base point `x` and a numbering `w` of the roots there: there are `n` punctures
`p_1, ..., p_n`; `γ_k` is a loop once around `p_k`; the `γ_k` generate `π₁(ℂ ∖ A)`; the inclusion
induces a surjection `π₁(ℂ ∖ A) → π₁(ℂ^n ∖ Δ)`; and `t_1, ..., t_n` are the Artin generators of
`B(n+1)`. -/
structure Given {n : ℕ} (i : Fin n) (b : Fin n → ℂ) (x : {c : ℂ // c ∉ PunctAt i b})
    (w : Conf (n + 1)) (p : Fin n → ℂ) (γ : Fin n → Path x x)
    (t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧) : Prop where
  card : (PunctAt i b).ncard = n
  inj : Function.Injective p
  range : Set.range p = PunctAt i b
  around : ∀ k, OnceAround (p k) (γ k)
  gen : Subgroup.closure (Set.range fun k => FundamentalGroup.fromPath ⟦γ k⟧) = ⊤
  surj : Function.Surjective (FundamentalGroup.map (inclAt i b) x)
  artin : ArtinSystem w t
  gen_t : Subgroup.closure (Set.range fun k => FundamentalGroup.fromPath ⟦t k⟧) = ⊤

/-- **(E)** for one index: the homomorphism `π₁(ℂ ∖ A) → π₁(ℂ^n ∖ Δ) ≅ B(n+1)` of the question, that
is, the inclusion followed by the root map `R`, sends the class of `γ` to the class of `t`. -/
def SendsTo {n : ℕ} (R : C(Compl n, UConf (n + 1))) {i : Fin n} {b : Fin n → ℂ}
    {x : {c : ℂ // c ∉ PunctAt i b}} {w : Conf (n + 1)} (hw : R (inclAt i b x) = ⟦w⟧)
    (γ : Path x x) (t : Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧) : Prop :=
  FundamentalGroup.mapOfEq R hw
    (FundamentalGroup.map (inclAt i b) x (FundamentalGroup.fromPath ⟦γ⟧)) =
    FundamentalGroup.fromPath ⟦t⟧

/-- **(X)** for one loop: following the roots of `f_a` continuously along `γ`, starting from the
numbering `w`, exchanges the `j`-th and the `l`-th root and returns all others to their places. -/
def Swaps {n : ℕ} (R : C(Compl n, UConf (n + 1))) {i : Fin n} {b : Fin n → ℂ}
    {x : {c : ℂ // c ∉ PunctAt i b}} (w : Conf (n + 1)) (γ : Path x x) (j l : Fin (n + 1)) : Prop :=
  ∃ z : C(I, Conf (n + 1)), z 0 = w ∧ (∀ s, R (inclAt i b (γ s)) = ⟦z s⟧) ∧
    (z 1).1 = w.1 ∘ Equiv.swap j l

/-- **Answer to the question**, for every `n > 3`. Let `R : ℂ^n ∖ Δ → UConf (n+1)` be the root map,
which induces the isomorphism `π₁(ℂ^n ∖ Δ) ≅ B(n+1)`. For lines on which any one coefficient varies, the
information given in the question does not imply that `γ_k` is mapped to `t_k` for all `k`, and it does
not imply that `γ_k` exchanges the roots `k` and `k+1` for all `k`. -/
theorem main : ∀ n : ℕ, 3 < n →
    ∃ R : C(Compl n, UConf (n + 1)),
      (∀ (a : Compl n) (z : Conf (n + 1)), R a = ⟦z⟧ ↔ f a.1 = ∏ j, (X - C (z.1 j))) ∧
      (∀ a, Function.Bijective (FundamentalGroup.map R a)) ∧
      (¬ ∀ (i : Fin n) (b : Fin n → ℂ) (x : {c : ℂ // c ∉ PunctAt i b}) (w : Conf (n + 1))
          (hw : R (inclAt i b x) = ⟦w⟧) (p : Fin n → ℂ) (γ : Fin n → Path x x)
          (t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧),
          Given i b x w p γ t → ∀ k, SendsTo R hw (γ k) (t k)) ∧
      (¬ ∀ (i : Fin n) (b : Fin n → ℂ) (x : {c : ℂ // c ∉ PunctAt i b}) (w : Conf (n + 1))
          (_ : R (inclAt i b x) = ⟦w⟧) (p : Fin n → ℂ) (γ : Fin n → Path x x)
          (t : Fin n → Path (⟦w⟧ : UConf (n + 1)) ⟦w⟧),
          Given i b x w p γ t → ∀ k, Swaps R w (γ k) k.castSucc k.succ) := by
  sorry

end OMA.S_mo_402961
