import Mathlib

/-!
Source: https://mathoverflow.net/questions/133154

The question asks for specific manifolds `M, N` with `dim N - dim M < 3` for
which the embedding Taylor tower either fails to converge (an example other
than the cited classical knots) or converges. We give an example in the
convergence case. Take both manifolds to be the discrete two-point smooth
0-manifold. Their codimension is zero.

For a discrete finite 0-manifold, the opens that are unions of at most `k`
open 0-balls are exactly the subsets with at most `k` points, including the
empty subset. The smooth embeddings into a finite discrete 0-manifold are
the injective functions. The smooth function-space topology here is the
finite product topology restricted to the embeddings: only the values at
the finitely many points vary, since there are no positive-order derivatives.

We use the Bousfield–Kan topological homotopy limit for each stage (over
the opposite of the inclusion poset of these opens) and again for the
inverse tower (over the opposite of the natural numbers). The model below
is the space of natural families of maps from the realizations of the
nerves of the overcategories. A map from each such realization is given
by continuous maps from the simplices for all chains, compatible with all
simplicial operators. The canonical comparison sends an embedding to the
family of its restrictions. We show that this comparison is a homeomorphism,
which implies convergence.
-/

namespace OMA.S_mo_133154

open scoped Topology

/-- A diagram of spaces over a preorder. -/
structure Diagram (I : Type) [Preorder I] where
  obj : I → TopCat
  map : ∀ {i j : I}, i ≤ j → C(obj i, obj j)
  map_id : ∀ (i : I) (x : obj i), map (le_refl i) x = x
  map_comp : ∀ {i j l : I} (h : i ≤ j) (g : j ≤ l) (x : obj i),
    map g (map h x) = map (h.trans g) x

abbrev Simplex (n : ℕ) := stdSimplex ℝ (Fin (n + 1))

/-- An `n`-simplex in the nerve of the overcategory at `i`. -/
abbrev Chain {I : Type} [Preorder I] (i : I) (n : ℕ) :=
  { c : Fin (n + 1) →o I // ∀ v, c v ≤ i }

def Chain.pull {I : Type} [Preorder I] {i : I} {m n : ℕ}
    (c : Chain i n) (a : Fin (m + 1) →o Fin (n + 1)) : Chain i m :=
  ⟨c.1.comp a, fun v => c.2 (a v)⟩

def Chain.raise {I : Type} [Preorder I] {i j : I} {n : ℕ}
    (c : Chain i n) (h : i ≤ j) : Chain j n :=
  ⟨c.1, fun v => (c.2 v).trans h⟩

abbrev Families {I : Type} [Preorder I] (D : Diagram I) :=
  (i : I) → (n : ℕ) → Chain i n → C(Simplex n, D.obj i)

/-- The Bousfield–Kan homotopy limit, with the subspace topology from the
product of compact-open mapping spaces. -/
abbrev Holim {I : Type} [Preorder I] (D : Diagram I) :=
  { f : Families D //
    (∀ (i : I) (m n : ℕ) (c : Chain i n) (a : Fin (m + 1) →o Fin (n + 1))
       (t : Simplex m), f i m (c.pull a) t = f i n c (stdSimplex.map a t)) ∧
    (∀ (i j : I) (h : i ≤ j) (n : ℕ) (c : Chain i n) (t : Simplex n),
       D.map h (f i n c t) = f j n (c.raise h) t) }

/-- A strict compatible family gives a point of the homotopy limit. -/
def Holim.ofFamily {I : Type} [Preorder I] {D : Diagram I}
    (x : ∀ i, D.obj i) (hx : ∀ i j (h : i ≤ j), D.map h (x i) = x j) : Holim D :=
  ⟨fun i _ _ => ContinuousMap.const _ (x i), ⟨by intros; rfl, by
    intro i j h n c t
    exact hx i j h⟩⟩

/-- The embedding space between discrete 0-manifolds with finite source. -/
abbrev Emb (α : Type) (n : ℕ) := { f : α → Fin n // Function.Injective f }

abbrev Opens (m k : ℕ) := ({s : Finset (Fin m) // s.card ≤ k})ᵒᵈ

def openSubset {m k : ℕ} (s : Opens m k) : Finset (Fin m) := s.1

abbrev OpenPoints {m k : ℕ} (s : Opens m k) := {x : Fin m // x ∈ openSubset s}

def embedRestrict {m n k : ℕ} {s t : Opens m k} (h : s ≤ t)
    (f : Emb (OpenPoints s) n) : Emb (OpenPoints t) n :=
  ⟨fun x => f.1 ⟨x.1, h x.2⟩, fun _ _ he => Subtype.ext (congrArg (fun z : OpenPoints s => z.1) (f.2 he))⟩

abbrev openDiagram (m n k : ℕ) : Diagram (Opens m k) where
  obj s := TopCat.of (Emb (OpenPoints s) n)
  map h := ⟨embedRestrict h, continuous_of_discreteTopology⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

abbrev Stage (m n k : ℕ) := Holim (openDiagram m n k)

def includeOpens {m k l : ℕ} (h : k ≤ l) : Opens m k →o Opens m l where
  toFun s := ⟨s.1, s.2.trans h⟩
  monotone' _ _ hst := hst

def includeChain {m k l d : ℕ} (h : k ≤ l) {s : Opens m k} (c : Chain s d) :
    Chain (includeOpens h s) d :=
  ⟨(includeOpens h).comp c.1, fun v => c.2 v⟩

/-- The map from stage `l` to stage `k` is restriction of the coherent family. -/
def stageRestrict {m n k l : ℕ} (h : k ≤ l) : Stage m n l → Stage m n k :=
  fun f => ⟨fun s d c => f.1 (includeOpens h s) d (includeChain h c), ⟨by
    intro s a b c θ x
    exact f.2.1 (includeOpens h s) a b (includeChain h c) θ x, by
    intro s t hst d c x
    exact f.2.2 (includeOpens h s) (includeOpens h t)
      (show includeOpens h s ≤ includeOpens h t from hst) d (includeChain h c) x⟩⟩

abbrev tower (m n : ℕ) : Diagram ℕᵒᵈ where
  obj k := TopCat.of (Stage m n k)
  map h := ⟨stageRestrict h, by
    apply Continuous.subtype_mk
    exact continuous_pi fun s => continuous_pi fun d => continuous_pi fun c =>
      (continuous_apply (includeChain h c)).comp
        ((continuous_apply d).comp
          ((continuous_apply (includeOpens h s)).comp continuous_subtype_val))⟩
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

abbrev TaylorLimit (m n : ℕ) := Holim (tower m n)

def comparisonStage {m n : ℕ} (k : ℕ) (f : Emb (Fin m) n) : Stage m n k :=
  Holim.ofFamily (fun s => ⟨fun x => f.1 x.1, fun _ _ h => Subtype.ext (f.2 h)⟩)
    (by intros; rfl)

def comparison {m n : ℕ} (f : Emb (Fin m) n) : TaylorLimit m n :=
  Holim.ofFamily (fun k => comparisonStage k f) (by intros; rfl)

/-- The two-point discrete 0-manifold embeds into itself and its tower converges. -/
theorem main : (0 : ℤ) - 0 < 3 ∧
    ∃ e : Emb (Fin 2) 2 ≃ₜ TaylorLimit 2 2, ∀ f, e f = comparison f := by
  sorry

end OMA.S_mo_133154
