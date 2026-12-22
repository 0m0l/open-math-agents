import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring

namespace OMA.S_mo_504608

/-!
# Abel-Jacobi Map, Jacobian Torus, and the Principal Polarization Isomorphism $\mu : H_1(X;\mathbb{Z}) \xrightarrow{\sim} H^1(X;\mathbb{Z})$

For a closed oriented Riemann surface $X$ of genus $g$:
- $H_1(X; \mathbb{Z}) \cong \mathbb{Z}^{2g}$ is modeled by `Lattice g := (Fin g → ℤ) × (Fin g → ℤ)`
  with the canonical unimodular symplectic intersection form `sympFormZ g`.
- $H^1(X; \mathbb{Z}) \cong \mathrm{Hom}_{\mathbb{Z}}(H_1(X; \mathbb{Z}), \mathbb{Z})$ is
  modeled by `H1CohomZ g := Lattice g →+ ℤ`.
- The Jacobian torus $\mathrm{Jac}_g = H_1(X; \mathbb{R}) / H_1(X; \mathbb{Z})$ and its dual
  torus $\mathrm{Jac}_g^\vee = H^1(X; \mathbb{R}) / H^1(X; \mathbb{Z})$ are constructed as
  real quotient additive groups.
- We establish:
  1. Bilinearity, alternation, and skew-symmetry of the genus-$g$ symplectic intersection form.
  2. The canonical Poincaré-duality / principal-polarization isomorphism
     $\mu_g : H_1(X; \mathbb{Z}) \xrightarrow{\sim_+} H^1(X; \mathbb{Z})$ given by
     $\mu_g(x)(y) = \omega_g(x, y)$.
  3. Exact unimodularity over $\mathbb{R}$: $\omega_{g,\mathbb{R}}$ maps the integral lattice
     $H_1(X; \mathbb{Z})$ bijectively onto the integral dual lattice $H^1(X; \mathbb{Z})$ and
     descends to a principal polarization isomorphism $\mathrm{Jac}_g \simeq_+ \mathrm{Jac}_g^\vee$.
  4. Basepoint independence of the Abel-Jacobi homomorphism $\mathrm{Div}^0(X) \to_+ \mathrm{Jac}_g$
     and the basepoint-shifted bijection $\mathrm{Div}^0(X) \simeq \mathrm{Div}^d(X)$ compatible
     with Abel-Jacobi when $u(p_0) = 0$.
  5. Concrete non-degenerate genus $g = 1$ (explicit 2-torsion point $[(1/2, 0)] \neq 0$ on
     $\mathrm{Jac}_1$ and its nonzero image in $\mathrm{Jac}_1^\vee$) and genus $g = 2$ checks.
-/

/-- The genus-$g$ integral first homology lattice $H_1(X; \mathbb{Z}) \cong \mathbb{Z}^{2g}$
in a canonical symplectic basis $(a_1, \dots, a_g, b_1, \dots, b_g)$. -/
abbrev Lattice (g : ℕ) : Type := (Fin g → ℤ) × (Fin g → ℤ)

/-- The genus-$g$ real first homology space $H_1(X; \mathbb{R}) \cong \mathbb{R}^{2g}$. -/
abbrev RealH1 (g : ℕ) : Type := (Fin g → ℝ) × (Fin g → ℝ)

/-- Integral first cohomology $H^1(X; \mathbb{Z}) \cong \mathrm{Hom}_{\mathbb{Z}}(H_1(X; \mathbb{Z}), \mathbb{Z})$. -/
abbrev H1CohomZ (g : ℕ) : Type := Lattice g →+ ℤ

/-- Real first cohomology $H^1(X; \mathbb{R}) \cong \mathrm{Hom}_{\mathbb{R}}(H_1(X; \mathbb{R}), \mathbb{R})$. -/
abbrev RealH1Cohom (g : ℕ) : Type := RealH1 g →ₗ[ℝ] ℝ

/-- Canonical unimodular symplectic intersection form on $H_1(X; \mathbb{Z})$. -/
def sympFormZ (g : ℕ) (x y : Lattice g) : ℤ :=
  ∑ i : Fin g, (x.1 i * y.2 i - x.2 i * y.1 i)

/-- Canonical symplectic intersection form extended to $H_1(X; \mathbb{R})$. -/
noncomputable def sympFormR (g : ℕ) (x y : RealH1 g) : ℝ :=
  ∑ i : Fin g, (x.1 i * y.2 i - x.2 i * y.1 i)

/-- The Poincaré duality / principal polarization map $\mu_g : H_1(X; \mathbb{Z}) \to H^1(X; \mathbb{Z})$
defined by $\mu_g(x)(y) = \omega_g(x, y)$. -/
def poincareMu (g : ℕ) : Lattice g →+ H1CohomZ g where
  toFun := fun x =>
    { toFun := fun y => sympFormZ g x y
      map_zero' := by simp [sympFormZ]
      map_add' := fun y₁ y₂ => by
        simp only [sympFormZ, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring }
  map_zero' := by
    ext y
    simp [sympFormZ]
  map_add' := fun x₁ x₂ => by
    ext y
    change sympFormZ g (x₁ + x₂) y = sympFormZ g x₁ y + sympFormZ g x₂ y
    simp only [sympFormZ, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Embedding of the integral lattice $H_1(X; \mathbb{Z}) \hookrightarrow H_1(X; \mathbb{R})$. -/
noncomputable def embedLattice (g : ℕ) : Lattice g →+ RealH1 g where
  toFun := fun x => (fun i => (x.1 i : ℝ), fun i => (x.2 i : ℝ))
  map_zero' := by ext i <;> simp
  map_add' := fun x y => by ext i <;> simp

/-- The integral period lattice subgroup $H_1(X; \mathbb{Z}) \le H_1(X; \mathbb{R})$. -/
noncomputable def latticeSubgroup (g : ℕ) : AddSubgroup (RealH1 g) :=
  (embedLattice g).range

/-- The Jacobian torus $\mathrm{Jac}_g = H_1(X; \mathbb{R}) / H_1(X; \mathbb{Z})$. -/
abbrev JacTorus (g : ℕ) : Type := RealH1 g ⧸ latticeSubgroup g

/-- The real symplectic duality map $\omega_{g,\mathbb{R}}^\sharp : H_1(X; \mathbb{R}) \to H^1(X; \mathbb{R})$. -/
noncomputable def sympDualR (g : ℕ) : RealH1 g →ₗ[ℝ] RealH1Cohom g where
  toFun := fun x =>
    { toFun := fun y => sympFormR g x y
      map_add' := fun y₁ y₂ => by
        simp only [sympFormR, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      map_smul' := fun r y => by
        simp only [sympFormR, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring }
  map_add' := fun x₁ x₂ => by
    ext y
    change sympFormR g (x₁ + x₂) y = sympFormR g x₁ y + sympFormR g x₂ y
    simp only [sympFormR, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  map_smul' := fun r x => by
    ext y
    change sympFormR g (r • x) y = r * sympFormR g x y
    simp only [sympFormR, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- The integral dual lattice $H^1(X; \mathbb{Z}) \le H^1(X; \mathbb{R})$, consisting of
$\mathbb{R}$-linear functionals taking integer values on $H_1(X; \mathbb{Z})$. -/
noncomputable def integralDualSubgroup (g : ℕ) : AddSubgroup (RealH1Cohom g) where
  carrier := { φ : RealH1Cohom g | ∀ x : Lattice g, ∃ n : ℤ, φ (embedLattice g x) = n }
  zero_mem' := fun _ => ⟨0, by simp⟩
  add_mem' := fun {φ₁ φ₂} h₁ h₂ x => by
    obtain ⟨n₁, hn₁⟩ := h₁ x
    obtain ⟨n₂, hn₂⟩ := h₂ x
    exact ⟨n₁ + n₂, by simp [hn₁, hn₂]⟩
  neg_mem' := fun {φ} h x => by
    obtain ⟨n, hn⟩ := h x
    exact ⟨-n, by simp [hn]⟩

/-- The dual Jacobian torus $\mathrm{Jac}_g^\vee = H^1(X; \mathbb{R}) / H^1(X; \mathbb{Z})$. -/
abbrev DualJacTorus (g : ℕ) : Type := RealH1Cohom g ⧸ integralDualSubgroup g

/-- Degree homomorphism on the formal divisor group $\mathrm{Div}(X) = X \to_0 \mathbb{Z}$. -/
noncomputable def divDeg {X : Type} : (X →₀ ℤ) →+ ℤ :=
  Finsupp.liftAddHom (fun _ : X => AddMonoidHom.id ℤ)

/-- Extension of an Abel-Jacobi map $u : X \to \mathrm{Jac}_g$ to the divisor group
$\mathrm{Div}(X) \to_+ \mathrm{Jac}_g$. -/
noncomputable def abelJacobiExt {X : Type} {g : ℕ} (u : X → JacTorus g) : (X →₀ ℤ) →+ JacTorus g :=
  Finsupp.liftAddHom (fun p : X => zmultiplesHom (JacTorus g) (u p))

/-- Concrete 2-torsion point $[(1/2, 0)]$ in the genus-1 Jacobian torus $\mathrm{Jac}_1$. -/
noncomputable def halfPeriod1 : JacTorus 1 :=
  QuotientAddGroup.mk (fun _ => (1 / 2 : ℝ), fun _ => (0 : ℝ))

/--
Main theorem for `mo-504608`: Abel-Jacobi map, Jacobian torus, and the canonical
Poincaré-duality / principal-polarization isomorphism $\mu : H_1(X; \mathbb{Z}) \xrightarrow{\sim} H^1(X; \mathbb{Z})$.

1. **Symplectic intersection form**: `sympFormZ g` is alternating and skew-symmetric.
2. **Poincaré duality / principal polarization $\mu_g$**: `poincareMu g` is a bijective
   group homomorphism $H_1(X; \mathbb{Z}) \xrightarrow{\sim} H^1(X; \mathbb{Z})$.
3. **Unimodularity & dual Jacobian torus isomorphism**: For every $\varphi \in H^1(X; \mathbb{R})$,
   $\varphi$ lies in the integral dual lattice $H^1(X; \mathbb{Z})$ if and only if
   $\varphi = \omega_{g,\mathbb{R}}^\sharp(x)$ for some $x \in H_1(X; \mathbb{Z})$; hence
   $\omega_{g,\mathbb{R}}^\sharp$ descends to an additive isomorphism
   $\Phi_g : \mathrm{Jac}_g \simeq_+ \mathrm{Jac}_g^\vee$.
4. **Abel-Jacobi basepoint independence and degree-$0 \leftrightarrow$ degree-$d$ shift**:
   - On degree-$0$ divisors $\mathrm{Div}^0(X) = \ker(\mathrm{divDeg})$, shifting $u$ by any
     constant $c \in \mathrm{Jac}_g$ leaves `abelJacobiExt` invariant.
   - Fixing a basepoint $p_0 \in X$ with $u(p_0) = 0$, the shift $D \mapsto D + d \cdot [p_0]$
     gives a bijection $\mathrm{Div}^0(X) \simeq \mathrm{Div}^d(X)$ that commutes with
     `abelJacobiExt u`.
5. **Concrete genus-1 and genus-2 non-degenerate checks**:
   - On $\mathrm{Jac}_1$, `halfPeriod1 ≠ 0` and `halfPeriod1 + halfPeriod1 = 0`, and its image
     under $\Phi_1$ is nonzero in $\mathrm{Jac}_1^\vee$.
   - On $\Lambda_1$ and $\Lambda_2$, explicit symplectic evaluations witness non-degeneracy of
     $\mu_1$ and $\mu_2$.
-/
theorem main :
    (∀ (g : ℕ) (x y : Lattice g),
      sympFormZ g x x = 0 ∧ sympFormZ g x y = -sympFormZ g y x) ∧
    (∀ g : ℕ, Function.Bijective (poincareMu g)) ∧
    (∀ (g : ℕ) (φ : RealH1Cohom g),
      φ ∈ integralDualSubgroup g ↔ ∃ x : Lattice g, sympDualR g (embedLattice g x) = φ) ∧
    (∀ g : ℕ, ∃ Φ : JacTorus g ≃+ DualJacTorus g,
      ∀ v : RealH1 g, Φ (QuotientAddGroup.mk v) = QuotientAddGroup.mk (sympDualR g v)) ∧
    (∀ (X : Type) (g : ℕ) (u : X → JacTorus g) (c : JacTorus g) (D : X →₀ ℤ),
      divDeg D = 0 → abelJacobiExt (fun p => u p + c) D = abelJacobiExt u D) ∧
    (∀ (X : Type) (g : ℕ) (u : X → JacTorus g) (p₀ : X) (d : ℤ),
      u p₀ = 0 →
      ∃ e : { D : X →₀ ℤ // divDeg D = 0 } ≃ { D : X →₀ ℤ // divDeg D = d },
        ∀ D : { D : X →₀ ℤ // divDeg D = 0 },
          abelJacobiExt u (e D).val = abelJacobiExt u D.val) ∧
    (halfPeriod1 ≠ 0 ∧ halfPeriod1 + halfPeriod1 = 0 ∧
      QuotientAddGroup.mk (s := integralDualSubgroup 1)
        (sympDualR 1 (fun _ => (1 / 2 : ℝ), fun _ => (0 : ℝ))) ≠ 0) ∧
    (poincareMu 1 (fun _ => 1, fun _ => 0) (fun _ => 0, fun _ => 1) = 1 ∧
      poincareMu 2
        (fun i => if i.val = 0 then 1 else 0, fun _ => 0)
        (fun _ => 0, fun i => if i.val = 0 then 1 else 0) = 1) := by
  sorry

end OMA.S_mo_504608
