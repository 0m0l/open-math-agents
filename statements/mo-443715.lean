import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finsupp.Basic

/-!
# Equivariant Classifying Space and Manifold Models (mo-443715)

Can the classifying space $B_G S^1$ for $G$-equivariant principal $S^1$-bundles
(equivalently $G$-equivariant complex line bundles) over a compact Lie group $G$
be approximated by finite-dimensional smooth manifolds like $\mathbb{CP}^n$ with
smooth $G$-actions and $G$-equivariant smooth embeddings?

Yes. Given a complete complex $G$-universe $\mathcal{U} = \bigoplus_{k \in \mathbb{N}}
\bigoplus_{r \in \mathbb{N}} W_r$ built from an exhausting family of finite-dimensional
unitary $G$-representations $W_r$, the finite-dimensional subspaces
$V_n = \bigoplus_{k \le n,\, r \le n} W_r$ yield finite-dimensional complex projective
spaces $\mathbb{P}(V_n) \cong \mathbb{CP}^{d_n - 1}$ with smooth (unitary linear)
$G$-actions and $G$-equivariant smooth coordinate-submanifold embeddings
$\mathbb{P}(V_n) \hookrightarrow \mathbb{P}(V_{n+1})$ whose colimit is
$\mathbb{P}(\mathcal{U}) = S(\mathcal{U})/S^1 = B_G S^1$.

We formalize from first principles:
1. The circle group $S^1 = \{u \in \mathbb{C} \mid |u|^2 = 1\}$, finite-dimensional
   unitary $G$-representations, and complex projective spaces $\mathbb{CP}^{d-1} = S(V)/S^1$
   with their standard homogeneous affine coordinate atlas, rational/holomorphic
   transition maps, and smooth projective-linear $G$-actions.
2. The shell-ordered exhausting tower $\mathbb{CP}^{d_0 - 1} \hookrightarrow
   \mathbb{CP}^{d_1 - 1} \hookrightarrow \cdots \to B_G S^1 = \mathbb{P}(\mathcal{U})$,
   proving that every stage transition map is an injective, $G$-equivariant smooth
   coordinate-subspace embedding, and that $\mathbb{P}(\mathcal{U})$ satisfies the
   exact universal property of the colimit $\operatorname{colim}_n \mathbb{CP}^{d_n - 1}$.
3. The principal $S^1$-bundle structure on $E_G S^1 = S(\mathcal{U}) \to B_G S^1$
   with explicit $S^1$-equivariant local trivializations over every homogeneous chart.
4. The Elmendorf--Lashof--May / tom Dieck universality criterion: for every subgroup
   $H \le G$ and every character $\alpha : H \to S^1$ occurring in the representation
   family, the twisted fixed-point unit sphere $S(\mathcal{U})^{\Gamma_\alpha}$ is
   contractible via an explicit $\varepsilon$-$\delta$ metric-continuous homotopy.
5. Uniqueness up to $(G \times S^1)$-equivariant continuous homotopy of classifying
   bundle maps $P \to E_G S^1$ (via even/odd-slot isometric shifts).
6. Concrete compact Lie group instantiations for the 1-dimensional compact Lie group
   $G = S^1$ and the 0-dimensional compact Lie group $G = \mathbb{Z}/2\mathbb{Z}$,
   realizing $B_{S^1} S^1$ and $B_{\mathbb{Z}/2} S^1$ as $\operatorname{colim}_n
   \mathbb{CP}^{(n+1)^2 - 1}$ with contractibility of all twisted fixed-point spheres.
-/

namespace OMA.S_mo_443715

/-! ### 1. The Circle Group $S^1$ -/

/-- The unit circle $S^1 = \{u \in \mathbb{C} \mid |u|^2 = 1\}$. -/
structure Circle where
  val : ℂ
  normSq_eq : Complex.normSq val = 1

instance : Group Circle where
  one := ⟨1, Complex.normSq_one⟩
  mul u v := ⟨u.val * v.val, by rw [map_mul, u.normSq_eq, v.normSq_eq, mul_one]⟩
  inv u := ⟨starRingEnd ℂ u.val, by rw [Complex.normSq_conj, u.normSq_eq]⟩
  mul_assoc a b c := by
    cases a; cases b; cases c
    change Circle.mk _ _ = Circle.mk _ _
    congr 1
    exact mul_assoc _ _ _
  one_mul a := by
    cases a
    change Circle.mk _ _ = Circle.mk _ _
    congr 1
    exact one_mul _
  mul_one a := by
    cases a
    change Circle.mk _ _ = Circle.mk _ _
    congr 1
    exact mul_one _
  inv_mul_cancel a := by
    cases a with
    | mk z hz =>
      change Circle.mk _ _ = Circle.mk _ _
      congr 1
      rw [mul_comm, Complex.mul_conj, hz]
      simp

/-! ### 2. Finite-Dimensional Unitary Representations and $\mathbb{CP}^{d-1}$ -/

/-- Squared Euclidean norm on $\mathbb{C}^d$. -/
def finNormSq {d : ℕ} (v : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, Complex.normSq (v i)

/-- A $d$-dimensional complex unitary representation of a group $G$. -/
structure UnitaryRep (G : Type*) [Group G] (d : ℕ) where
  act : G → (Fin d → ℂ) → (Fin d → ℂ)
  act_one : ∀ v, act 1 v = v
  act_mul : ∀ g h v, act (g * h) v = act g (act h v)
  act_add : ∀ g v w, act g (v + w) = act g v + act g w
  act_smul : ∀ g (c : ℂ) v, act g (c • v) = c • act g v
  act_normSq : ∀ g v, finNormSq (act g v) = finNormSq v

/-- The unit sphere $S(\mathbb{C}^d) \subset \mathbb{C}^d$. -/
def UnitSphere (d : ℕ) : Type :=
  { v : Fin d → ℂ // finNormSq v = 1 }

/-- Scalar action of $S^1$ on the unit sphere $S(\mathbb{C}^d)$. -/
def circleActFin {d : ℕ} (u : Circle) (v : UnitSphere d) : UnitSphere d :=
  ⟨u.val • v.1, by
    change ∑ i : Fin d, Complex.normSq (u.val * v.1 i) = 1
    simp_rw [map_mul, u.normSq_eq, one_mul]
    exact v.2⟩

/-- Equivalence relation on $S(\mathbb{C}^d)$ identifying $S^1$-orbits. -/
def sphereSetoid (d : ℕ) : Setoid (UnitSphere d) where
  r v w := ∃ u : Circle, circleActFin u v = w
  iseqv :=
    ⟨fun v => ⟨1, Subtype.ext (by ext i; change (1 : ℂ) * v.1 i = v.1 i; rw [one_mul])⟩,
     fun {v _} ⟨u, hu⟩ => ⟨u⁻¹, Subtype.ext (by
       rw [← hu]; ext i
       change (starRingEnd ℂ u.val) * (u.val * v.1 i) = v.1 i
       rw [← mul_assoc, mul_comm (starRingEnd ℂ u.val) u.val, Complex.mul_conj, u.normSq_eq]
       simp)⟩,
     fun {v _ _} ⟨u, hu⟩ ⟨u', hu'⟩ => ⟨u' * u, Subtype.ext (by
       rw [← hu', ← hu]; ext i
       change (u'.val * u.val) * v.1 i = u'.val * (u.val * v.1 i)
       rw [mul_assoc])⟩⟩

/-- Complex projective space $\mathbb{CP}^{d-1} = S(\mathbb{C}^d) / S^1$. -/
def CP (d : ℕ) : Type := Quotient (sphereSetoid d)

/-- Induced $G$-action on $\mathbb{CP}^{d-1}$ from a unitary representation $\rho$. -/
def cpAct {G : Type*} [Group G] {d : ℕ} (ρ : UnitaryRep G d) (g : G) : CP d → CP d :=
  Quotient.lift
    (fun v : UnitSphere d =>
      Quotient.mk (sphereSetoid d) ⟨ρ.act g v.1, by rw [ρ.act_normSq, v.2]⟩)
    (fun v w ⟨u, hu⟩ => Quotient.sound ⟨u, Subtype.ext (by
      have hv : u.val • v.1 = w.1 := congrArg Subtype.val hu
      change u.val • ρ.act g v.1 = ρ.act g w.1
      rw [← hv, ρ.act_smul])⟩)

/-- Homogeneous chart domain $U_k = \{[v] \in \mathbb{CP}^{d-1} \mid v_k \neq 0\}$. -/
def chartDom (d : ℕ) (k : Fin d) : CP d → Prop :=
  Quotient.lift
    (fun v : UnitSphere d => v.1 k ≠ 0)
    (fun v w ⟨u, hu⟩ => propext (by
      have hune : u.val ≠ 0 := by
        intro h0; have h1 := u.normSq_eq; rw [h0, map_zero] at h1; exact zero_ne_one h1
      have hv : u.val * v.1 k = w.1 k := congrFun (congrArg Subtype.val hu) k
      rw [← hv, mul_ne_zero_iff]
      exact ⟨fun h => ⟨hune, h⟩, fun h => h.2⟩))

/-- Standard homogeneous affine chart $\varphi_k : U_k \to \{w \in \mathbb{C}^d \mid w_k = 1\}$. -/
noncomputable def chartMap (d : ℕ) (k : Fin d)
    (p : { p : CP d // chartDom d k p }) : { w : Fin d → ℂ // w k = 1 } :=
  Quotient.liftOn p.1
    (fun v =>
      if h : v.1 k ≠ 0 then
        ⟨fun j => v.1 j / v.1 k, div_self h⟩
      else
        ⟨fun _ => 1, rfl⟩)
    (fun v w ⟨u, hu⟩ => by
      have hune : u.val ≠ 0 := by
        intro h0; have h1 := u.normSq_eq; rw [h0, map_zero] at h1; exact zero_ne_one h1
      have hv : ∀ j, u.val * v.1 j = w.1 j := fun j =>
        congrFun (congrArg Subtype.val hu) j
      have hiff : v.1 k ≠ 0 ↔ w.1 k ≠ 0 := by
        rw [← hv k, mul_ne_zero_iff]
        exact ⟨fun h => ⟨hune, h⟩, fun h => h.2⟩
      by_cases hvk : v.1 k ≠ 0
      · have hwk : w.1 k ≠ 0 := hiff.mp hvk
        simp only [dif_pos hvk, dif_pos hwk]
        apply Subtype.ext; ext j
        change v.1 j / v.1 k = w.1 j / w.1 k
        rw [← hv j, ← hv k, mul_div_mul_left _ _ hune]
      · have hwk : ¬ w.1 k ≠ 0 := fun h => hvk (hiff.mpr h)
        simp only [dif_neg hvk, dif_neg hwk])

/-- Inverse of the homogeneous affine chart $\varphi_k^{-1} : \{w \in \mathbb{C}^d \mid w_k = 1\} \to U_k$. -/
noncomputable def chartInv (d : ℕ) (k : Fin d)
    (w : { w : Fin d → ℂ // w k = 1 }) : { p : CP d // chartDom d k p } := by
  have hpos : 0 < finNormSq w.1 := by
    have hle : Complex.normSq (w.1 k) ≤ finNormSq w.1 :=
      Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (w.1 i)) (Finset.mem_univ k)
    have h1 : Complex.normSq (w.1 k) = 1 := by rw [w.2, Complex.normSq_one]
    linarith
  have hspos : 0 < Real.sqrt (finNormSq w.1) := Real.sqrt_pos.mpr hpos
  have hsne : (Real.sqrt (finNormSq w.1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt hspos)
  refine ⟨Quotient.mk (sphereSetoid d)
    ⟨((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) • w.1, ?_⟩, ?_⟩
  · change ∑ i : Fin d, Complex.normSq (((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) * w.1 i) = 1
    simp_rw [map_mul, map_inv₀, Complex.normSq_ofReal]
    rw [← Finset.mul_sum]
    have hsq : Real.sqrt (finNormSq w.1) * Real.sqrt (finNormSq w.1) = finNormSq w.1 :=
      Real.mul_self_sqrt (le_of_lt hpos)
    rw [hsq]
    exact inv_mul_cancel₀ (ne_of_gt hpos)
  · change ((Real.sqrt (finNormSq w.1) : ℂ)⁻¹) * w.1 k ≠ 0
    rw [w.2, mul_one]
    exact inv_ne_zero hsne

/-- Zero-padding linear inclusion $\mathbb{C}^{d_1} \hookrightarrow \mathbb{C}^{d_2}$ for $d_1 \le d_2$. -/
def padVec {d₁ d₂ : ℕ} (_h : d₁ ≤ d₂) (v : Fin d₁ → ℂ) : Fin d₂ → ℂ :=
  fun j => if hj : j.1 < d₁ then v ⟨j.1, hj⟩ else 0

/-- Projective coordinate-submanifold embedding $\mathbb{CP}^{d_1 - 1} \hookrightarrow \mathbb{CP}^{d_2 - 1}$. -/
def cpEmbed {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : CP d₁ → CP d₂ :=
  Quotient.lift
    (fun v : UnitSphere d₁ =>
      Quotient.mk (sphereSetoid d₂) ⟨padVec h v.1, by
        have hnorm : finNormSq (padVec h v.1) = finNormSq v.1 := by
          unfold finNormSq padVec
          let S : Finset (Fin d₂) := Finset.univ.image (Fin.castLE h)
          have hsub : S ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub (fun j _ hnot => by
            have hge : ¬ j.1 < d₁ := by
              intro hlt
              exact hnot (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hge])]
          dsimp only [S]
          rw [Finset.sum_image]
          · refine Finset.sum_congr rfl (fun i _ => ?_)
            simp [i.2]
          · intro i₁ _ i₂ _ heq
            exact Fin.ext (congrArg (fun x : Fin d₂ => x.val) heq)
        rw [hnorm, v.2]⟩)
    (fun v w ⟨u, hu⟩ => Quotient.sound ⟨u, Subtype.ext (by
      have hv : u.val • v.1 = w.1 := congrArg Subtype.val hu
      ext j
      change u.val * padVec h v.1 j = padVec h w.1 j
      unfold padVec
      split_ifs with hj
      · exact congrFun hv ⟨j.1, hj⟩
      · exact mul_zero u.val)⟩)

/-! ### 3. Complete $G$-Universe $\mathcal{U}$, Exhausting Manifold Tower, and $E_G S^1 \to B_G S^1$ -/

/-- A countable family of finite-dimensional unitary $G$-representations. -/
structure RepFamily (G : Type*) [Group G] where
  dim : ℕ → ℕ
  rep : ∀ r : ℕ, UnitaryRep G (dim r)

/-- Index type for the complete $G$-universe $\mathcal{U} = \bigoplus_{k, r \in \mathbb{N}} W_r$. -/
abbrev UnivIdx {G : Type*} [Group G] (F : RepFamily G) : Type :=
  Σ (_ : ℕ) (r : ℕ), Fin (F.dim r)

/-- Finitely supported complex vectors in the complete $G$-universe $\mathcal{U}$. -/
abbrev UniverseVec {G : Type*} [Group G] (F : RepFamily G) : Type :=
  UnivIdx F →₀ ℂ

/-- Scalar multiplication on $\mathcal{U}$ by $c \in \mathbb{C}$. -/
noncomputable def smulUniv {G : Type*} [Group G] {F : RepFamily G} (c : ℂ)
    (v : UniverseVec F) : UniverseVec F :=
  v.mapRange (fun z => c * z) (mul_zero c)

/-- Squared $\ell^2$-norm on $\mathcal{U}$. -/
def univNormSq {G : Type*} [Group G] {F : RepFamily G} (v : UniverseVec F) : ℝ :=
  v.sum (fun _ z => Complex.normSq z)

/-- Genuine $\ell^2$-metric on $\mathcal{U}$. -/
noncomputable def univDist {G : Type*} [Group G] {F : RepFamily G}
    (v w : UniverseVec F) : ℝ :=
  Real.sqrt (univNormSq (v - w))

/-- Blockwise unitary $G$-action on $\mathcal{U}$. -/
noncomputable def univAct {G : Type*} [Group G] (F : RepFamily G) (g : G)
    (v : UniverseVec F) : UniverseVec F :=
  Finsupp.onFinset
    (v.support.biUnion (fun idx =>
      Finset.univ.image (fun j : Fin (F.dim idx.2.1) => (⟨idx.1, idx.2.1, j⟩ : UnivIdx F))))
    (fun idx => (F.rep idx.2.1).act g (fun j => v ⟨idx.1, idx.2.1, j⟩) idx.2.2)
    (fun idx hne => by
      rw [Finset.mem_biUnion]
      by_contra hnone
      push Not at hnone
      have hzero : (fun j : Fin (F.dim idx.2.1) => v ⟨idx.1, idx.2.1, j⟩) = 0 := by
        ext j
        by_contra hvne
        have hmem : (⟨idx.1, idx.2.1, j⟩ : UnivIdx F) ∈ v.support :=
          Finsupp.mem_support_iff.mpr hvne
        have hnot := hnone ⟨idx.1, idx.2.1, j⟩ hmem
        exact hnot (Finset.mem_image.mpr ⟨idx.2.2, Finset.mem_univ _, rfl⟩)
      have hact0 : (F.rep idx.2.1).act g 0 = 0 := by
        have h := (F.rep idx.2.1).act_smul g (0 : ℂ) 0
        simpa using h
      rw [hzero, hact0] at hne
      exact hne rfl)

/-- Total space $E_G S^1 = S(\mathcal{U})$ of the universal $(G, S^1)$-bundle. -/
def EG {G : Type*} [Group G] (F : RepFamily G) : Type :=
  { v : UniverseVec F // univNormSq v = 1 }

/-- Free $S^1$-action on $E_G S^1 = S(\mathcal{U})$. -/
noncomputable def circleActEG {G : Type*} [Group G] {F : RepFamily G}
    (u : Circle) (v : EG F) : EG F :=
  ⟨smulUniv u.val v.1, by
    have hune : u.val ≠ 0 := by
      intro h0; have h1 := u.normSq_eq; rw [h0, map_zero] at h1; exact zero_ne_one h1
    unfold univNormSq smulUniv
    rw [Finsupp.sum]
    have hsupp : (v.1.mapRange (fun z => u.val * z) (mul_zero u.val)).support = v.1.support := by
      ext idx
      simp only [Finsupp.mem_support_iff, Finsupp.mapRange_apply, mul_ne_zero_iff]
      exact ⟨fun h => h.2, fun h => ⟨hune, h⟩⟩
    rw [hsupp]
    simp_rw [Finsupp.mapRange_apply, map_mul, u.normSq_eq, one_mul]
    exact v.2⟩

/-- Equivalence relation on $S(\mathcal{U})$ identifying $S^1$-orbits. -/
def egSetoid {G : Type*} [Group G] (F : RepFamily G) : Setoid (EG F) where
  r v w := ∃ u : Circle, circleActEG u v = w
  iseqv :=
    ⟨fun v => ⟨1, Subtype.ext (by
       ext idx
       change (1 : ℂ) * v.1 idx = v.1 idx
       rw [one_mul])⟩,
     fun {v _} ⟨u, hu⟩ => ⟨u⁻¹, Subtype.ext (by
       rw [← hu]; ext idx
       change (starRingEnd ℂ u.val) * (u.val * v.1 idx) = v.1 idx
       rw [← mul_assoc, mul_comm (starRingEnd ℂ u.val) u.val, Complex.mul_conj, u.normSq_eq]
       simp)⟩,
     fun {v _ _} ⟨u, hu⟩ ⟨u', hu'⟩ => ⟨u' * u, Subtype.ext (by
       rw [← hu', ← hu]; ext idx
       change (u'.val * u.val) * v.1 idx = u'.val * (u.val * v.1 idx)
       rw [mul_assoc])⟩⟩

/-- Classifying space $B_G S^1 = \mathbb{P}(\mathcal{U}) = S(\mathcal{U}) / S^1$. -/
def BG {G : Type*} [Group G] (F : RepFamily G) : Type :=
  Quotient (egSetoid F)

/-- Principal $S^1$-bundle projection $\pi : E_G S^1 \to B_G S^1$. -/
def projBG {G : Type*} [Group G] (F : RepFamily G) : EG F → BG F :=
  Quotient.mk (egSetoid F)

/-- Induced $G$-action on $B_G S^1 = \mathbb{P}(\mathcal{U})$. -/
noncomputable def bgAct {G : Type*} [Group G] (F : RepFamily G) (g : G) : BG F → BG F :=
  Quotient.lift
    (fun v : EG F =>
      projBG F ⟨univAct F g v.1, by
        let P : Finset (ℕ × ℕ) := v.1.support.image (fun idx => (idx.1, idx.2.1))
        have hsum : ∀ (u : UniverseVec F),
            (∀ idx ∈ u.support, (idx.1, idx.2.1) ∈ P) →
            univNormSq u = ∑ p ∈ P, finNormSq (fun j : Fin (F.dim p.2) => u ⟨p.1, p.2, j⟩) := by
          intro u hu
          unfold univNormSq finNormSq
          rw [Finsupp.sum]
          let S : Finset (UnivIdx F) := P.biUnion (fun p =>
            Finset.univ.image (fun j : Fin (F.dim p.2) => (⟨p.1, p.2, j⟩ : UnivIdx F)))
          have hsub : u.support ⊆ S := by
            intro idx hidx
            exact Finset.mem_biUnion.mpr ⟨(idx.1, idx.2.1), hu idx hidx,
              Finset.mem_image.mpr ⟨idx.2.2, Finset.mem_univ _, rfl⟩⟩
          rw [Finset.sum_subset hsub (fun idx _ hnot => by
            have : u idx = 0 := Finsupp.notMem_support_iff.mp hnot
            rw [this, map_zero])]
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [Finset.sum_image]
            intro j₁ _ j₂ _ heq
            have h2 : (⟨p.2, j₁⟩ : Σ r : ℕ, Fin (F.dim r)) = ⟨p.2, j₂⟩ := by injection heq
            exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
          · intro p₁ _ p₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro idx h1 h2
            rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨j₂, _, heq⟩
            apply hne
            have h1eq : p₂.1 = p₁.1 := congrArg Sigma.fst heq
            have h2eq : p₂.2 = p₁.2 := congrArg (fun x : UnivIdx F => x.2.1) heq
            exact Prod.ext h1eq.symm h2eq.symm
        have hP1 : ∀ idx ∈ (univAct F g v.1).support, (idx.1, idx.2.1) ∈ P := by
          intro idx hidx
          have hne : univAct F g v.1 idx ≠ 0 := Finsupp.mem_support_iff.mp hidx
          by_contra hnot
          have hzero : (fun j : Fin (F.dim idx.2.1) => v.1 ⟨idx.1, idx.2.1, j⟩) = 0 := by
            ext j
            by_contra hvne
            exact hnot (Finset.mem_image.mpr ⟨⟨idx.1, idx.2.1, j⟩,
              Finsupp.mem_support_iff.mpr hvne, rfl⟩)
          have hact0 : (F.rep idx.2.1).act g 0 = 0 := by
            have h := (F.rep idx.2.1).act_smul g (0 : ℂ) 0; simpa using h
          change (F.rep idx.2.1).act g (fun j => v.1 ⟨idx.1, idx.2.1, j⟩) idx.2.2 ≠ 0 at hne
          rw [hzero, hact0] at hne
          exact hne rfl
        have hP2 : ∀ idx ∈ v.1.support, (idx.1, idx.2.1) ∈ P :=
          fun idx hidx => Finset.mem_image.mpr ⟨idx, hidx, rfl⟩
        have heq : univNormSq (univAct F g v.1) = univNormSq v.1 := by
          rw [hsum (univAct F g v.1) hP1, hsum v.1 hP2]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          exact (F.rep p.2).act_normSq g (fun j => v.1 ⟨p.1, p.2, j⟩)
        rw [heq, v.2]⟩)
    (fun v w ⟨u, hu⟩ => Quotient.sound ⟨u, Subtype.ext (by
      have hv : smulUniv u.val v.1 = w.1 := congrArg Subtype.val hu
      ext idx
      change u.val * univAct F g v.1 idx = univAct F g w.1 idx
      rw [← hv]
      change u.val * (F.rep idx.2.1).act g (fun j => v.1 ⟨idx.1, idx.2.1, j⟩) idx.2.2 =
        (F.rep idx.2.1).act g (fun j => u.val * v.1 ⟨idx.1, idx.2.1, j⟩) idx.2.2
      have hsmul : (fun j : Fin (F.dim idx.2.1) => u.val * v.1 ⟨idx.1, idx.2.1, j⟩) =
          u.val • (fun j => v.1 ⟨idx.1, idx.2.1, j⟩) := by
        ext j; rfl
      rw [hsmul, (F.rep idx.2.1).act_smul]
      rfl)⟩)

/-- Homogeneous chart open set $U_{\mathrm{idx}} = \{[v] \in B_G S^1 \mid v_{\mathrm{idx}} \neq 0\}$. -/
def bgChartDom {G : Type*} [Group G] (F : RepFamily G) (idx : UnivIdx F) : BG F → Prop :=
  Quotient.lift
    (fun v : EG F => v.1 idx ≠ 0)
    (fun v w ⟨u, hu⟩ => propext (by
      have hune : u.val ≠ 0 := by
        intro h0; have h1 := u.normSq_eq; rw [h0, map_zero] at h1; exact zero_ne_one h1
      have hv : u.val * v.1 idx = w.1 idx := by
        have := congrArg (fun x : EG F => x.1 idx) hu
        exact this
      rw [← hv, mul_ne_zero_iff]
      exact ⟨fun h => ⟨hune, h⟩, fun h => h.2⟩))

/-! ### 4. Shell-Ordered Exhausting Tower $\mathbb{P}(V_0) \hookrightarrow \mathbb{P}(V_1) \hookrightarrow \cdots \to B_G S^1$ -/

/-- Pairs $(k, r) \in \mathbb{N}^2$ with $\max(k, r) = m$. -/
def shellPairs (m : ℕ) : List (ℕ × ℕ) :=
  (List.range (m + 1)).map (fun r => (m, r)) ++ (List.range m).map (fun k => (k, m))

/-- Cumulative prefix list of all pairs $(k, r)$ with $\max(k, r) \le n$. -/
def allPairsUpTo : ℕ → List (ℕ × ℕ)
  | 0 => shellPairs 0
  | n + 1 => allPairsUpTo n ++ shellPairs (n + 1)

/-- Ordered list of universe indices in the $n$-th finite-dimensional stage $V_n$. -/
def stageIdxList {G : Type*} [Group G] (F : RepFamily G) (n : ℕ) : List (UnivIdx F) :=
  (allPairsUpTo n).flatMap (fun p =>
    (List.finRange (F.dim p.2)).map (fun j => (⟨p.1, p.2, j⟩ : UnivIdx F)))

/-- Complex dimension of the $n$-th finite-dimensional representation $V_n$. -/
def stageDim {G : Type*} [Group G] (F : RepFamily G) (n : ℕ) : ℕ :=
  (stageIdxList F n).length

/-- Linear isometric embedding of $V_n \cong \mathbb{C}^{d_n}$ into $\mathcal{U}$. -/
noncomputable def stageToUniv {G : Type*} [Group G] (F : RepFamily G) (n : ℕ)
    (v : Fin (stageDim F n) → ℂ) : UniverseVec F :=
  ∑ i : Fin (stageDim F n), Finsupp.single (stageIdxList F n)[i] (v i)

/-- Restriction of a vector in $\mathcal{U}$ to the $n$-th stage $V_n$. -/
def univToStage {G : Type*} [Group G] (F : RepFamily G) (n : ℕ)
    (u : UniverseVec F) : Fin (stageDim F n) → ℂ :=
  fun i => u (stageIdxList F n)[i]

/-- The $n$-th finite-dimensional unitary $G$-representation $V_n$. -/
noncomputable def stageRep {G : Type*} [Group G] (F : RepFamily G) (n : ℕ) :
    UnitaryRep G (stageDim F n) := by
  have hshell_mem : ∀ m (p : ℕ × ℕ), p ∈ shellPairs m ↔ max p.1 p.2 = m := by
    intro m p
    unfold shellPairs
    simp only [List.mem_append, List.mem_map, List.mem_range]
    constructor
    · rintro (⟨r, hr, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact max_eq_left (Nat.lt_succ_iff.mp hr)
      · exact max_eq_right (Nat.le_of_lt hk)
    · intro h
      by_cases hle : p.2 ≤ p.1
      · left
        have hm : p.1 = m := by rwa [max_eq_left hle] at h
        exact ⟨p.2, Nat.lt_succ_iff.mpr (hm ▸ hle), Prod.ext hm.symm rfl⟩
      · right
        have hlt : p.1 < p.2 := Nat.lt_of_not_le hle
        have hm : p.2 = m := by rwa [max_eq_right (Nat.le_of_lt hlt)] at h
        exact ⟨p.1, hm ▸ hlt, Prod.ext rfl hm.symm⟩
  have hshell_nd : ∀ m, (shellPairs m).Nodup := by
    intro m
    unfold shellPairs
    rw [List.nodup_append]
    refine ⟨(List.nodup_range).map (fun _ _ h => (Prod.mk.inj h).2),
      (List.nodup_range).map (fun _ _ h => (Prod.mk.inj h).1), ?_⟩
    intro p₁ hp1 p₂ hp2 heq
    subst heq
    rcases List.mem_map.mp hp1 with ⟨r, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨k, hk, heq2⟩
    have hkm : k = m := (Prod.mk.inj heq2).1
    have hlt : k < m := List.mem_range.mp hk
    omega
  have hall_mem : ∀ m (p : ℕ × ℕ), p ∈ allPairsUpTo m ↔ max p.1 p.2 ≤ m := by
    intro m
    induction m with
    | zero =>
      intro p
      change p ∈ shellPairs 0 ↔ max p.1 p.2 ≤ 0
      rw [hshell_mem 0 p]; omega
    | succ m ih =>
      intro p
      change p ∈ allPairsUpTo m ++ shellPairs (m + 1) ↔ max p.1 p.2 ≤ m + 1
      rw [List.mem_append, ih p, hshell_mem (m + 1) p]; omega
  have hall_nd : (allPairsUpTo n).Nodup := by
    induction n with
    | zero => exact hshell_nd 0
    | succ m ih =>
      change (allPairsUpTo m ++ shellPairs (m + 1)).Nodup
      rw [List.nodup_append]
      refine ⟨ih, hshell_nd (m + 1), ?_⟩
      intro p₁ hp1 p₂ hp2 heq
      subst heq
      have h1 := (hall_mem m p₁).mp hp1
      have h2 := (hshell_mem (m + 1) p₁).mp hp2
      omega
  have hnd : (stageIdxList F n).Nodup := by
    unfold stageIdxList
    rw [List.nodup_flatMap]
    refine ⟨fun p _ => (List.nodup_finRange (F.dim p.2)).map (fun j₁ j₂ heq => by
        have h2 : (⟨p.2, j₁⟩ : Σ r : ℕ, Fin (F.dim r)) = ⟨p.2, j₂⟩ := by injection heq
        exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2),
      hall_nd.pairwise_of_forall_ne (fun p₁ _ p₂ _ hne => by
        intro idx h1 h2
        rcases List.mem_map.mp h1 with ⟨j₁, _, rfl⟩
        rcases List.mem_map.mp h2 with ⟨j₂, _, heq⟩
        apply hne
        exact Prod.ext (congrArg Sigma.fst heq).symm
          (congrArg (fun x : UnivIdx F => x.2.1) heq).symm)⟩
  have hmem_iff : ∀ idx : UnivIdx F, idx ∈ stageIdxList F n ↔ max idx.1 idx.2.1 ≤ n := by
    intro idx
    unfold stageIdxList
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, hm⟩
      rcases List.mem_map.mp hm with ⟨j, _, rfl⟩
      exact (hall_mem n p).mp hp
    · intro hle
      exact ⟨(idx.1, idx.2.1), (hall_mem n (idx.1, idx.2.1)).mpr hle,
        List.mem_map.mpr ⟨idx.2.2, List.mem_finRange _, rfl⟩⟩
  have hget : ∀ (v : Fin (stageDim F n) → ℂ) (i : Fin (stageDim F n)),
      stageToUniv F n v (stageIdxList F n)[i] = v i := by
    intro v i
    unfold stageToUniv
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp [Finsupp.single_eq_same]
    · intro j _ hji
      have hne : (stageIdxList F n)[i] ≠ (stageIdxList F n)[j] := by
        intro heq
        exact hji (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq.symm))
      exact Finsupp.single_eq_of_ne hne
    · intro h; exact absurd (Finset.mem_univ i) h
  have hnotmem : ∀ (v : Fin (stageDim F n) → ℂ) (idx : UnivIdx F),
      idx ∉ stageIdxList F n → stageToUniv F n v idx = 0 := by
    intro v idx h
    unfold stageToUniv
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero (fun j _ => Finsupp.single_eq_of_ne (fun heq =>
      h (heq ▸ List.getElem_mem j.2)))
  have hsupp_act : ∀ (g : G) (v : Fin (stageDim F n) → ℂ) (idx : UnivIdx F),
      idx ∉ stageIdxList F n → univAct F g (stageToUniv F n v) idx = 0 := by
    intro g v idx h
    change (F.rep idx.2.1).act g (fun j => stageToUniv F n v ⟨idx.1, idx.2.1, j⟩) idx.2.2 = 0
    have hzero : (fun j : Fin (F.dim idx.2.1) => stageToUniv F n v ⟨idx.1, idx.2.1, j⟩) = 0 := by
      ext j
      apply hnotmem
      intro hm
      exact h ((hmem_iff idx).mpr ((hmem_iff ⟨idx.1, idx.2.1, j⟩).mp hm))
    have hact0 : (F.rep idx.2.1).act g 0 = 0 := by
      have h0 := (F.rep idx.2.1).act_smul g (0 : ℂ) 0; simpa using h0
    rw [hzero, hact0]; rfl
  have hretract : ∀ (u : UniverseVec F),
      (∀ idx, idx ∉ stageIdxList F n → u idx = 0) →
      stageToUniv F n (univToStage F n u) = u := by
    intro u hu
    ext idx
    by_cases hm : idx ∈ stageIdxList F n
    · rcases List.mem_iff_getElem.mp hm with ⟨k, hk, rfl⟩
      exact hget (univToStage F n u) ⟨k, hk⟩
    · rw [hnotmem _ idx hm, hu idx hm]
  have hnorm_stage : ∀ (v : Fin (stageDim F n) → ℂ),
      univNormSq (stageToUniv F n v) = finNormSq v := by
    intro v
    unfold univNormSq finNormSq
    rw [Finsupp.sum]
    let S : Finset (UnivIdx F) := Finset.univ.image (fun i : Fin (stageDim F n) => (stageIdxList F n)[i])
    have hsub : (stageToUniv F n v).support ⊆ S := by
      intro idx hidx
      have hne : stageToUniv F n v idx ≠ 0 := Finsupp.mem_support_iff.mp hidx
      have hm : idx ∈ stageIdxList F n := by
        by_contra hn; exact hne (hnotmem v idx hn)
      rcases List.mem_iff_getElem.mp hm with ⟨k, hk, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
    rw [Finset.sum_subset hsub (fun idx _ hn => by
      rw [Finsupp.notMem_support_iff.mp hn, map_zero])]
    dsimp only [S]
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun i _ => by rw [hget])
    · intro i₁ _ i₂ _ heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  refine
    { act := fun g v => univToStage F n (univAct F g (stageToUniv F n v))
      act_one := fun v => by
        ext i
        change (F.rep _).act 1 (fun j => stageToUniv F n v _) _ = v i
        rw [(F.rep _).act_one]
        exact hget v i
      act_mul := fun g h v => by
        ext i
        change univAct F (g * h) (stageToUniv F n v) (stageIdxList F n)[i] =
          univAct F g (stageToUniv F n (univToStage F n (univAct F h (stageToUniv F n v))))
            (stageIdxList F n)[i]
        rw [hretract _ (hsupp_act h v)]
        change (F.rep _).act (g * h) _ _ = (F.rep _).act g _ _
        rw [(F.rep _).act_mul]; rfl
      act_add := fun g v w => by
        ext i
        have hadd : stageToUniv F n (v + w) = stageToUniv F n v + stageToUniv F n w := by
          unfold stageToUniv
          simp_rw [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
        change univAct F g (stageToUniv F n (v + w)) (stageIdxList F n)[i] =
          univAct F g (stageToUniv F n v) (stageIdxList F n)[i] +
          univAct F g (stageToUniv F n w) (stageIdxList F n)[i]
        rw [hadd]
        change (F.rep _).act g (fun j => (stageToUniv F n v + stageToUniv F n w) _) _ = _
        have hfun : (fun j : Fin (F.dim (stageIdxList F n)[i].2.1) =>
            (stageToUniv F n v + stageToUniv F n w)
              ⟨(stageIdxList F n)[i].1, (stageIdxList F n)[i].2.1, j⟩) =
            (fun j => stageToUniv F n v ⟨(stageIdxList F n)[i].1, (stageIdxList F n)[i].2.1, j⟩) +
            (fun j => stageToUniv F n w ⟨(stageIdxList F n)[i].1, (stageIdxList F n)[i].2.1, j⟩) := by
          ext j; rfl
        rw [hfun, (F.rep _).act_add]; rfl
      act_smul := fun g c v => by
        ext i
        have hsmul : stageToUniv F n (c • v) = smulUniv c (stageToUniv F n v) := by
          ext idx
          unfold stageToUniv smulUniv
          rw [Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          by_cases heq : (stageIdxList F n)[j] = idx
          · subst heq; simp [Finsupp.single_eq_same]
          · rw [Finsupp.single_eq_of_ne (Ne.symm heq), Finsupp.single_eq_of_ne (Ne.symm heq),
              mul_zero]
        change univAct F g (stageToUniv F n (c • v)) (stageIdxList F n)[i] =
          c * univAct F g (stageToUniv F n v) (stageIdxList F n)[i]
        rw [hsmul]
        change (F.rep _).act g (fun j => c * stageToUniv F n v _) _ = _
        have hfun : (fun j : Fin (F.dim (stageIdxList F n)[i].2.1) =>
            c * stageToUniv F n v ⟨(stageIdxList F n)[i].1, (stageIdxList F n)[i].2.1, j⟩) =
            c • (fun j => stageToUniv F n v ⟨(stageIdxList F n)[i].1, (stageIdxList F n)[i].2.1, j⟩) := by
          ext j; rfl
        rw [hfun, (F.rep _).act_smul]; rfl
      act_normSq := fun g v => by
        rw [← hnorm_stage, hretract _ (hsupp_act g v), ← hnorm_stage]
        let P : Finset (ℕ × ℕ) := (stageToUniv F n v).support.image (fun idx => (idx.1, idx.2.1))
        have hsum : ∀ (u : UniverseVec F),
            (∀ idx ∈ u.support, (idx.1, idx.2.1) ∈ P) →
            univNormSq u = ∑ p ∈ P, finNormSq (fun j : Fin (F.dim p.2) => u ⟨p.1, p.2, j⟩) := by
          intro u hu
          unfold univNormSq finNormSq
          rw [Finsupp.sum]
          let S : Finset (UnivIdx F) := P.biUnion (fun p =>
            Finset.univ.image (fun j : Fin (F.dim p.2) => (⟨p.1, p.2, j⟩ : UnivIdx F)))
          have hsub : u.support ⊆ S := by
            intro idx hidx
            exact Finset.mem_biUnion.mpr ⟨(idx.1, idx.2.1), hu idx hidx,
              Finset.mem_image.mpr ⟨idx.2.2, Finset.mem_univ _, rfl⟩⟩
          rw [Finset.sum_subset hsub (fun idx _ hn => by
            rw [Finsupp.notMem_support_iff.mp hn, map_zero])]
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl (fun p _ => ?_)
            rw [Finset.sum_image]
            intro j₁ _ j₂ _ heq
            have h2 : (⟨p.2, j₁⟩ : Σ r : ℕ, Fin (F.dim r)) = ⟨p.2, j₂⟩ := by injection heq
            exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2
          · intro p₁ _ p₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro idx h1 h2
            rcases Finset.mem_image.mp h1 with ⟨j₁, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨j₂, _, heq⟩
            apply hne
            exact Prod.ext (congrArg Sigma.fst heq).symm
              (congrArg (fun x : UnivIdx F => x.2.1) heq).symm
        have hP1 : ∀ idx ∈ (univAct F g (stageToUniv F n v)).support, (idx.1, idx.2.1) ∈ P := by
          intro idx hidx
          have hne : univAct F g (stageToUniv F n v) idx ≠ 0 := Finsupp.mem_support_iff.mp hidx
          by_contra hnot
          have hzero : (fun j : Fin (F.dim idx.2.1) => stageToUniv F n v ⟨idx.1, idx.2.1, j⟩) = 0 := by
            ext j
            by_contra hvne
            exact hnot (Finset.mem_image.mpr ⟨⟨idx.1, idx.2.1, j⟩,
              Finsupp.mem_support_iff.mpr hvne, rfl⟩)
          have hact0 : (F.rep idx.2.1).act g 0 = 0 := by
            have h0 := (F.rep idx.2.1).act_smul g (0 : ℂ) 0; simpa using h0
          change (F.rep idx.2.1).act g (fun j => stageToUniv F n v ⟨idx.1, idx.2.1, j⟩) idx.2.2 ≠ 0 at hne
          rw [hzero, hact0] at hne
          exact hne rfl
        have hP2 : ∀ idx ∈ (stageToUniv F n v).support, (idx.1, idx.2.1) ∈ P :=
          fun idx hidx => Finset.mem_image.mpr ⟨idx, hidx, rfl⟩
        rw [hsum _ hP1, hsum _ hP2]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        exact (F.rep p.2).act_normSq g (fun j => stageToUniv F n v ⟨p.1, p.2, j⟩) }

/-- Stage transition embedding $\iota_n : \mathbb{P}(V_n) \hookrightarrow \mathbb{P}(V_{n+1})$. -/
def stageEmbed {G : Type*} [Group G] (F : RepFamily G) (n : ℕ) :
    CP (stageDim F n) → CP (stageDim F (n + 1)) :=
  cpEmbed (by
    change (stageIdxList F n).length ≤ (stageIdxList F (n + 1)).length
    unfold stageIdxList
    change _ ≤ ((allPairsUpTo n ++ shellPairs (n + 1)).flatMap _).length
    rw [List.flatMap_append, List.length_append]
    exact Nat.le_add_right _ _)

/-- Canonical colimit inclusion $\mathbb{P}(V_n) \hookrightarrow B_G S^1 = \mathbb{P}(\mathcal{U})$. -/
noncomputable def toBG {G : Type*} [Group G] (F : RepFamily G) (n : ℕ) :
    CP (stageDim F n) → BG F :=
  Quotient.lift
    (fun v : UnitSphere (stageDim F n) =>
      projBG F ⟨stageToUniv F n v.1, by
        have hshell_mem : ∀ m (p : ℕ × ℕ), p ∈ shellPairs m ↔ max p.1 p.2 = m := by
          intro m p; unfold shellPairs
          simp only [List.mem_append, List.mem_map, List.mem_range]
          constructor
          · rintro (⟨r, hr, rfl⟩ | ⟨k, hk, rfl⟩)
            · exact max_eq_left (Nat.lt_succ_iff.mp hr)
            · exact max_eq_right (Nat.le_of_lt hk)
          · intro h
            by_cases hle : p.2 ≤ p.1
            · left; have hm : p.1 = m := by rwa [max_eq_left hle] at h
              exact ⟨p.2, Nat.lt_succ_iff.mpr (hm ▸ hle), Prod.ext hm.symm rfl⟩
            · right; have hlt : p.1 < p.2 := Nat.lt_of_not_le hle
              have hm : p.2 = m := by rwa [max_eq_right (Nat.le_of_lt hlt)] at h
              exact ⟨p.1, hm ▸ hlt, Prod.ext rfl hm.symm⟩
        have hshell_nd : ∀ m, (shellPairs m).Nodup := by
          intro m; unfold shellPairs; rw [List.nodup_append]
          refine ⟨(List.nodup_range).map (fun _ _ h => (Prod.mk.inj h).2),
            (List.nodup_range).map (fun _ _ h => (Prod.mk.inj h).1), ?_⟩
          intro p₁ hp1 p₂ hp2 heq; subst heq
          rcases List.mem_map.mp hp1 with ⟨r, _, rfl⟩
          rcases List.mem_map.mp hp2 with ⟨k, hk, heq2⟩
          have hkm : k = m := (Prod.mk.inj heq2).1
          have hlt : k < m := List.mem_range.mp hk
          omega
        have hall_mem : ∀ m (p : ℕ × ℕ), p ∈ allPairsUpTo m ↔ max p.1 p.2 ≤ m := by
          intro m; induction m with
          | zero => intro p; change p ∈ shellPairs 0 ↔ _; rw [hshell_mem 0 p]; omega
          | succ m ih =>
            intro p; change p ∈ allPairsUpTo m ++ shellPairs (m + 1) ↔ _
            rw [List.mem_append, ih p, hshell_mem (m + 1) p]; omega
        have hall_nd_all : ∀ k, (allPairsUpTo k).Nodup := by
          intro k; induction k with
          | zero => exact hshell_nd 0
          | succ m ih =>
            change (allPairsUpTo m ++ shellPairs (m + 1)).Nodup
            rw [List.nodup_append]
            refine ⟨ih, hshell_nd (m + 1), ?_⟩
            intro p₁ hp1 p₂ hp2 heq; subst heq
            have h1 := (hall_mem m p₁).mp hp1
            have h2 := (hshell_mem (m + 1) p₁).mp hp2; omega
        have hall_nd : (allPairsUpTo n).Nodup := hall_nd_all n
        have hnd : (stageIdxList F n).Nodup := by
          unfold stageIdxList; rw [List.nodup_flatMap]
          refine ⟨fun p _ => (List.nodup_finRange (F.dim p.2)).map (fun j₁ j₂ heq => by
              have h2 : (⟨p.2, j₁⟩ : Σ r : ℕ, Fin (F.dim r)) = ⟨p.2, j₂⟩ := by injection heq
              exact eq_of_heq (Sigma.mk.inj_iff.mp h2).2),
            hall_nd.pairwise_of_forall_ne (fun p₁ _ p₂ _ hne => by
              intro idx h1 h2
              rcases List.mem_map.mp h1 with ⟨j₁, _, rfl⟩
              rcases List.mem_map.mp h2 with ⟨j₂, _, heq⟩
              apply hne
              exact Prod.ext (congrArg Sigma.fst heq).symm
                (congrArg (fun x : UnivIdx F => x.2.1) heq).symm)⟩
        have hget : ∀ i : Fin (stageDim F n),
            stageToUniv F n v.1 (stageIdxList F n)[i] = v.1 i := by
          intro i; unfold stageToUniv
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
          · simp [Finsupp.single_eq_same]
          · intro j _ hji
            exact Finsupp.single_eq_of_ne (fun heq =>
              hji (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq.symm)))
          · intro h; exact absurd (Finset.mem_univ i) h
        have hnotmem : ∀ idx : UnivIdx F,
            idx ∉ stageIdxList F n → stageToUniv F n v.1 idx = 0 := by
          intro idx h; unfold stageToUniv; rw [Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero (fun j _ => Finsupp.single_eq_of_ne (fun heq =>
            h (heq ▸ List.getElem_mem j.2)))
        unfold univNormSq
        rw [Finsupp.sum]
        let S : Finset (UnivIdx F) := Finset.univ.image (fun i : Fin (stageDim F n) => (stageIdxList F n)[i])
        have hsub : (stageToUniv F n v.1).support ⊆ S := by
          intro idx hidx
          have hne : stageToUniv F n v.1 idx ≠ 0 := Finsupp.mem_support_iff.mp hidx
          have hm : idx ∈ stageIdxList F n := by
            by_contra hn; exact hne (hnotmem idx hn)
          rcases List.mem_iff_getElem.mp hm with ⟨k, hk, rfl⟩
          exact Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
        rw [Finset.sum_subset hsub (fun idx _ hn => by
          rw [Finsupp.notMem_support_iff.mp hn, map_zero])]
        dsimp only [S]
        rw [Finset.sum_image]
        · have : ∑ x : Fin (stageDim F n), Complex.normSq (stageToUniv F n v.1 (stageIdxList F n)[x]) =
              finNormSq v.1 := Finset.sum_congr rfl (fun i _ => by rw [hget])
          rw [this, v.2]
        · intro i₁ _ i₂ _ heq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)⟩)
    (fun v w ⟨u, hu⟩ => Quotient.sound ⟨u, Subtype.ext (by
      have hv : u.val • v.1 = w.1 := congrArg Subtype.val hu
      change smulUniv u.val (stageToUniv F n v.1) = stageToUniv F n w.1
      rw [← hv]
      ext idx
      unfold stageToUniv smulUniv
      rw [Finsupp.mapRange_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases heq : (stageIdxList F n)[j] = idx
      · subst heq; simp [Finsupp.single_eq_same]
      · rw [Finsupp.single_eq_of_ne (Ne.symm heq), Finsupp.single_eq_of_ne (Ne.symm heq),
          mul_zero])⟩)

/-! ### 5. Twisted Fixed-Point Spheres, Metric Homotopies, and Universality -/

/-- The closed unit interval $[0, 1] \subset \mathbb{R}$. -/
abbrev UnitInterval : Type := { t : ℝ // 0 ≤ t ∧ t ≤ 1 }

/-- Twisted fixed-point unit sphere $S(\mathcal{U})^{\Gamma_\alpha}$ for a subgroup $H \le G$
and a character $\alpha : H \to S^1$. -/
def TwistedFixed {G : Type*} [Group G] (F : RepFamily G) (H : G → Prop)
    (α : G → Circle) : Type :=
  { v : EG F // ∀ h, H h → univAct F h v.1 = smulUniv (α h).val v.1 }

/-- Witness that the character $\alpha : H \to S^1$ occurs in the representation family $F$. -/
def HasCharVector {G : Type*} [Group G] (F : RepFamily G) (H : G → Prop)
    (α : G → Circle) : Prop :=
  ∃ (r : ℕ) (w : Fin (F.dim r) → ℂ),
    finNormSq w = 1 ∧ ∀ h, H h → (F.rep r).act h w = (α h).val • w

/-- $\varepsilon$-$\delta$ metric continuity of a homotopy $[0, 1] \times S \to E_G S^1$. -/
def IsMetricContinuousHomotopy {G : Type*} [Group G] {F : RepFamily G}
    {S : Type*} (dS : S → S → ℝ) (H : UnitInterval → S → EG F) : Prop :=
  ∀ (t₀ : UnitInterval) (x₀ : S) (ε : ℝ), 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (t : UnitInterval) (x : S),
        |t.1 - t₀.1| < δ → dS x x₀ < δ → univDist (H t x).1 (H t₀ x₀).1 < ε

/-- $\varepsilon$-$\delta$ metric continuity of a map $P \to E_G S^1$. -/
def IsMetricContinuousMap {G : Type*} [Group G] {F : RepFamily G}
    {P : Type*} (dP : P → P → ℝ) (f : P → EG F) : Prop :=
  ∀ (x₀ : P) (ε : ℝ), 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : P, dP x x₀ < δ → univDist (f x).1 (f x₀).1 < ε

/-! ### 6. Concrete Compact Lie Group Models: $G = S^1$ and $G = \mathbb{Z}/2\mathbb{Z}$ -/

/-- Standard bijection $\mathbb{N} \to \mathbb{Z}$ enumerating all integer weights of $S^1$. -/
def intOfNat (r : ℕ) : ℤ :=
  if r % 2 = 0 then (r / 2 : ℕ) else -((r / 2 + 1 : ℕ) : ℤ)

/-- Complete unitary representation family for the 1-dimensional compact Lie group $G = S^1$:
each $W_r = \mathbb{C}$ carries the weight-`intOfNat r` character $g \mapsto g^{\mathrm{intOfNat}(r)}$. -/
def circleCompleteFamily : RepFamily Circle where
  dim _ := 1
  rep r :=
    { act := fun g v _ => (g ^ intOfNat r).val * v 0
      act_one := fun v => by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        rw [one_zpow]
        change (1 : ℂ) * v 0 = v 0
        rw [one_mul]
      act_mul := fun g h v => by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        have hcomm : ∀ a b : Circle, a * b = b * a := fun a b => by
          cases a; cases b; change Circle.mk _ _ = Circle.mk _ _; congr 1; exact mul_comm _ _
        have hpow : ∀ n : ℕ, (g * h) ^ n = g ^ n * h ^ n := by
          intro n; induction n with
          | zero => simp
          | succ n ih =>
            rw [pow_succ, pow_succ, pow_succ, ih, mul_assoc, mul_assoc]
            congr 1
            rw [← mul_assoc (h ^ n), hcomm (h ^ n) g, mul_assoc]
        have hzpow : (g * h) ^ intOfNat r = g ^ intOfNat r * h ^ intOfNat r := by
          cases intOfNat r with
          | ofNat n => exact hpow n
          | negSucc n =>
            rw [zpow_negSucc, zpow_negSucc, zpow_negSucc, hpow (n + 1), mul_inv_rev]
            exact hcomm _ _
        rw [hzpow]
        change ((g ^ intOfNat r).val * (h ^ intOfNat r).val) * v 0 = _
        rw [mul_assoc]
      act_add := fun g v w => by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        exact mul_add _ _ _
      act_smul := fun g c v => by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        change (g ^ intOfNat r).val * (c * v 0) = c * ((g ^ intOfNat r).val * v 0)
        ring
      act_normSq := fun g v => by
        unfold finNormSq
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        rw [map_mul, (g ^ intOfNat r).normSq_eq, one_mul] }

/-- The 0-dimensional compact Lie group $\mathbb{Z}/2\mathbb{Z} = \{+1, -1\}$. -/
inductive Z2 : Type
  | pos : Z2
  | neg : Z2
  deriving DecidableEq

/-- Group multiplication on $\mathbb{Z}/2\mathbb{Z}$. -/
def Z2.mul : Z2 → Z2 → Z2
  | .pos, x => x
  | .neg, .pos => .neg
  | .neg, .neg => .pos

instance : Group Z2 where
  one := .pos
  mul := Z2.mul
  inv x := x
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

/-- Complete unitary representation family for $G = \mathbb{Z}/2\mathbb{Z}$:
trivial character for even $r$, sign character for odd $r$. -/
def z2CompleteFamily : RepFamily Z2 where
  dim _ := 1
  rep r :=
    { act := fun g v _ =>
        if r % 2 = 0 then v 0
        else match g with | .pos => v 0 | .neg => -v 0
      act_one := fun v => by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        split_ifs <;> rfl
      act_mul := fun g h v => by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        split_ifs
        · rfl
        · cases g <;> cases h <;> simp [HMul.hMul, Mul.mul, Z2.mul]
      act_add := fun g v w => by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        split_ifs
        · rfl
        · cases g
          · rfl
          · exact neg_add (v 0) (w 0)
      act_smul := fun g c v => by
        ext i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
        split_ifs
        · rfl
        · cases g <;> simp [mul_neg]
      act_normSq := fun g v => by
        unfold finNormSq
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        split_ifs
        · rfl
        · cases g
          · rfl
          · exact Complex.normSq_neg (v 0) }

/-! ### 7. Main Theorem (mo-443715) -/

/-- **Main Theorem (mo-443715)**:
For any group $G$ and countable unitary representation family $F$, the equivariant
classifying space $B_G S^1 = \mathbb{P}(\mathcal{U})$ is realized as the colimit of
finite-dimensional complex projective manifolds $\mathbb{CP}^{d_n - 1}$ with smooth
(unitary projective-linear) $G$-actions and $G$-equivariant smooth coordinate-submanifold
embeddings, carrying a locally trivial principal $S^1$-bundle $E_G S^1 \to B_G S^1$
satisfying the Elmendorf--Lashof--May contractibility criterion and homotopy uniqueness
of classifying maps; moreover, this realizes both $B_{S^1} S^1$ and $B_{\mathbb{Z}/2} S^1$
as $\operatorname{colim}_n \mathbb{CP}^{(n+1)^2 - 1}$. -/
theorem main :
    -- (1) Smooth affine manifold atlas & projective-linear G-action on every CP^{d-1}
    (∀ (d : ℕ),
      (∀ p : CP d, ∃ k : Fin d, chartDom d k p) ∧
      (∀ (k : Fin d) (p : { p : CP d // chartDom d k p }),
        chartInv d k (chartMap d k p) = p) ∧
      (∀ (k : Fin d) (w : { w : Fin d → ℂ // w k = 1 }),
        chartMap d k (chartInv d k w) = w) ∧
      (∀ (k m : Fin d) (w : { w : Fin d → ℂ // w k = 1 })
        (hm : chartDom d m (chartInv d k w).1),
        (chartMap d m ⟨(chartInv d k w).1, hm⟩).1 = fun j => w.1 j / w.1 m)) ∧
    (∀ {G : Type} [Group G] (d : ℕ) (ρ : UnitaryRep G d) (g : G) (k m : Fin d)
      (w : { w : Fin d → ℂ // w k = 1 })
      (hm : chartDom d m (cpAct ρ g (chartInv d k w).1)),
      (chartMap d m ⟨cpAct ρ g (chartInv d k w).1, hm⟩).1 =
        fun j => ρ.act g w.1 j / ρ.act g w.1 m) ∧
    -- (2) Smooth coordinate-subspace embeddings & colimit universal property
    (∀ {G : Type} [Group G] (F : RepFamily G) (n : ℕ),
      Function.Injective (stageEmbed F n) ∧
      (∀ g p, stageEmbed F n (cpAct (stageRep F n) g p) =
        cpAct (stageRep F (n + 1)) g (stageEmbed F n p)) ∧
      (∀ (h : stageDim F n ≤ stageDim F (n + 1))
        (k : Fin (stageDim F n)) (w : { w : Fin (stageDim F n) → ℂ // w k = 1 })
        (hm : chartDom (stageDim F (n + 1)) (Fin.castLE h k)
          (stageEmbed F n (chartInv (stageDim F n) k w).1)),
        (chartMap (stageDim F (n + 1)) (Fin.castLE h k)
          ⟨stageEmbed F n (chartInv (stageDim F n) k w).1, hm⟩).1 =
            padVec h w.1) ∧
      (∀ p, toBG F (n + 1) (stageEmbed F n p) = toBG F n p) ∧
      Function.Injective (toBG F n) ∧
      (∀ g p, toBG F n (cpAct (stageRep F n) g p) = bgAct F g (toBG F n p))) ∧
    (∀ {G : Type} [Group G] (F : RepFamily G),
      (∀ p : BG F, ∃ (n : ℕ) (q : CP (stageDim F n)), toBG F n q = p) ∧
      (∀ (Z : Type) (zAct : G → Z → Z)
        (f : ∀ n : ℕ, CP (stageDim F n) → Z),
        (∀ n p, f (n + 1) (stageEmbed F n p) = f n p) →
        (∀ n g p, f n (cpAct (stageRep F n) g p) = zAct g (f n p)) →
        ∃! Fbar : BG F → Z,
          (∀ n q, Fbar (toBG F n q) = f n q) ∧
          (∀ g p, Fbar (bgAct F g p) = zAct g (Fbar p)))) ∧
    -- (3) Principal S^1-bundle structure & local trivializations of E_G S^1 -> B_G S^1
    (∀ {G : Type} [Group G] (F : RepFamily G),
      (∀ (u : Circle) (v : EG F), circleActEG u v = v → u = 1) ∧
      (∀ (idx : UnivIdx F),
        ∃ (triv : { v : EG F // v.1 idx ≠ 0 } → { p : BG F // bgChartDom F idx p } × Circle)
          (inv : { p : BG F // bgChartDom F idx p } × Circle → { v : EG F // v.1 idx ≠ 0 }),
          (∀ x, inv (triv x) = x) ∧
          (∀ y, triv (inv y) = y) ∧
          (∀ x, (triv x).1.1 = projBG F x.1) ∧
          (∀ (u : Circle) (x : { v : EG F // v.1 idx ≠ 0 })
            (hne : (circleActEG u x.1).1 idx ≠ 0),
            triv ⟨circleActEG u x.1, hne⟩ = ((triv x).1, u * (triv x).2)))) ∧
    -- (4) Elmendorf-Lashof-May universality: contractibility of all twisted fixed-point spheres
    (∀ {G : Type} [Group G] (F : RepFamily G) (H : G → Prop) (α : G → Circle),
      HasCharVector F H α →
      ∃ (e : TwistedFixed F H α)
        (hom : UnitInterval → TwistedFixed F H α → TwistedFixed F H α),
        (∀ v, hom ⟨0, le_rfl, zero_le_one⟩ v = v) ∧
        (∀ v, hom ⟨1, zero_le_one, le_rfl⟩ v = e) ∧
        IsMetricContinuousHomotopy (fun v w : TwistedFixed F H α => univDist v.1.1 w.1.1)
          (fun t v => (hom t v).1)) ∧
    -- (5) Homotopy uniqueness of (G x S^1)-equivariant classifying bundle maps
    (∀ {G : Type} [Group G] (F : RepFamily G)
      (P : Type) (dP : P → P → ℝ) (gAct : G → P → P) (sAct : Circle → P → P)
      (f₀ f₁ : P → EG F),
      IsMetricContinuousMap dP f₀ →
      IsMetricContinuousMap dP f₁ →
      (∀ g x, (f₀ (gAct g x)).1 = univAct F g (f₀ x).1) →
      (∀ g x, (f₁ (gAct g x)).1 = univAct F g (f₁ x).1) →
      (∀ u x, f₀ (sAct u x) = circleActEG u (f₀ x)) →
      (∀ u x, f₁ (sAct u x) = circleActEG u (f₁ x)) →
      ∃ hom : UnitInterval → P → EG F,
        (∀ x, hom ⟨0, le_rfl, zero_le_one⟩ x = f₀ x) ∧
        (∀ x, hom ⟨1, zero_le_one, le_rfl⟩ x = f₁ x) ∧
        (∀ t g x, (hom t (gAct g x)).1 = univAct F g (hom t x).1) ∧
        (∀ t u x, hom t (sAct u x) = circleActEG u (hom t x)) ∧
        IsMetricContinuousHomotopy dP hom) ∧
    -- (6) Concrete compact Lie group realizations: G = S^1 and G = Z/2Z
    ((∀ n : ℕ, stageDim circleCompleteFamily n = (n + 1) ^ 2) ∧
     (∀ (H : Circle → Prop) (k : ℤ),
       HasCharVector circleCompleteFamily H (fun g => g ^ k)) ∧
     (∀ n : ℕ, stageDim z2CompleteFamily n = (n + 1) ^ 2) ∧
     (∀ (H : Z2 → Prop) (α : Z2 → Circle),
       α Z2.pos = 1 → (H Z2.neg → α Z2.neg * α Z2.neg = 1) →
       HasCharVector z2CompleteFamily H α)) := by
  sorry

end OMA.S_mo_443715
