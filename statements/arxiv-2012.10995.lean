import Mathlib

/-!
# Gluing lemma for degree-0 line bundles on rational multicomponent curves with triple points

Source: https://arxiv.org/abs/2012.10995
Paper: "A Surface Degeneration With Non-Collapsible Contractible Dual Complex"
Location: Section "Smoothing", Subsection "Line bundles on multicomponent curves",
Lemma `\ref{lem:glue}` ("gluing lemma").

Statement formalized:
Let $R$ be a curve with rational components (normalizations $R_i$, indexed by `S`) and only
triple points (indexed by `T`), encoded by the bipartite incidence multigraph `inc : T → Fin 3 → S`
mapping each triple point $t_j$ and each of its three local branches $a \in \{0,1,2\}$ to the
component $R_i$ containing that branch (allowing multiple edges when a component passes through a
triple point more than once). Set $G_j = (\mathbb{C}^*)^3$, let $\delta : \mathbb{C}^* \to
(\mathbb{C}^*)^3$ be the diagonal embedding, set $\widetilde{G}_j = G_j / \operatorname{im}(\delta)$,
and let $q : \prod_{i \in S} \mathbb{C}^* \to \prod_{j \in T} \widetilde{G}_j$ send each
component scalar $h_i$ to the image of $h_{\mathrm{inc}(j,a)}$ on every branch $(j, a)$ incident to
$R_i$. Then the group of isomorphism classes of gluing data for degree-0 line bundles on $R$
(trivialized on each rational component and at each triple-point fiber, modulo changes of
trivialization) is canonically isomorphic as a multiplicative abelian group to
$\bigl(\prod_{j \in T} \widetilde{G}_j\bigr) / \operatorname{im}(q)$, sending the class of a
gluing cocycle $\varphi$ to the class of $(j \mapsto [\varphi_j])$.

Conventions and limitations:
- Normalization descent and the fact that every degree-0 line bundle on $\mathbb{P}^1$ is trivial
  (so a degree-0 line bundle on $R$ is determined up to isomorphism by transition scalars
  `φ : T → Fin 3 → ℂˣ` modulo component rescalings `α : S → ℂˣ` and triple-point fiber rescalings
  `β : T → ℂˣ`) are represented by the quotient group `LineBundleGroup S T inc`.
- We formalize the statement for arbitrary index types `S` and `T` (which includes the finite case
  of a curve with finitely many components and triple points).
- The isomorphism is stated over $\mathbb{C}^\times$ (matching the paper), though the proof works
  for any commutative group.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2012_10995

/-- The diagonal embedding `δ : ℂˣ →* (Fin 3 → ℂˣ)` mapping `c` to `(c, c, c)`. -/
def diagEmb : ℂˣ →* (Fin 3 → ℂˣ) where
  toFun c := fun _ => c
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The quotient torus `G̃ = (ℂˣ)³ / im(δ)`. -/
abbrev Gtilde : Type := (Fin 3 → ℂˣ) ⧸ diagEmb.range

/-- The natural map `q : (S → ℂˣ) →* (T → G̃)` induced by the bipartite incidence multigraph
`inc : T → Fin 3 → S`. -/
def qHom (S T : Type) (inc : T → Fin 3 → S) : (S → ℂˣ) →* (T → Gtilde) :=
  MonoidHom.pi fun j : T =>
    (QuotientGroup.mk' diagEmb.range).comp
      (MonoidHom.pi fun a : Fin 3 => Pi.evalMonoidHom (fun _ : S => ℂˣ) (inc j a))

/-- The image subgroup `im(q) ≤ (T → G̃)`. -/
def qRange (S T : Type) (inc : T → Fin 3 → S) : Subgroup (T → Gtilde) where
  carrier := Set.range (qHom S T inc)
  one_mem' := ⟨1, (qHom S T inc).map_one⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, (qHom S T inc).map_mul a b⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, by funext j; rfl⟩

/-- Changes of trivialization on components (`α : S → ℂˣ`) and triple-point fibers
(`β : T → ℂˣ`) acting on gluing cocycles `φ : T → Fin 3 → ℂˣ`. -/
def gaugeHom (S T : Type) (inc : T → Fin 3 → S) :
    ((S → ℂˣ) × (T → ℂˣ)) →* (T → Fin 3 → ℂˣ) where
  toFun p j a := p.2 j * p.1 (inc j a)
  map_one' := by
    funext j a
    simp
  map_mul' p₁ p₂ := by
    funext j a
    change (p₁.2 j * p₂.2 j) * (p₁.1 (inc j a) * p₂.1 (inc j a)) =
      (p₁.2 j * p₁.1 (inc j a)) * (p₂.2 j * p₂.1 (inc j a))
    ac_rfl

/-- The group of isomorphism classes of degree-0 line bundle gluing data on `(S, T, inc)`
under pointwise tensor product. -/
abbrev LineBundleGroup (S T : Type) (inc : T → Fin 3 → S) : Type :=
  (T → Fin 3 → ℂˣ) ⧸ (gaugeHom S T inc).range

theorem main :
    ∀ (S T : Type) (inc : T → Fin 3 → S),
      letI : (qRange S T inc).Normal := ⟨fun n hn g => by
        have hcomm : g * n = n * g := by
          funext j
          obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (g j)
          obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (n j)
          rw [Pi.mul_apply, Pi.mul_apply, ← ha, ← hb, ← QuotientGroup.mk_mul,
            ← QuotientGroup.mk_mul, mul_comm]
        have hcancel : n * g * g⁻¹ = n := by
          funext j
          exact mul_inv_cancel_right (n j) (g j)
        rwa [hcomm, hcancel]⟩
      ∃ e : LineBundleGroup S T inc ≃* ((T → Gtilde) ⧸ qRange S T inc),
        ∀ φ : T → Fin 3 → ℂˣ,
          e (QuotientGroup.mk φ) =
            QuotientGroup.mk (fun j : T => QuotientGroup.mk (φ j)) := by
  sorry

end OMA.S_arxiv_2012_10995
