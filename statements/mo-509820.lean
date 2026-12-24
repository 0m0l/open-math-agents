import Mathlib

/-!
# How does taking D_qc interact with limits?

Source: https://mathoverflow.net/questions/509820
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* Let `X = lim X_i` be a cofiltered limit of classical
  qcqs schemes with affine transition maps. Imprecisely,
  compact generation writes every object of `D_qc(X)` as a
  filtered colimit of perfect complexes (equivalently
  `D_qc(X) = Ind(Perf(X))`), and perfect complexes descend
  to some stage `X_i`, suggesting `D_qc(X)` is a colimit of
  the `D_qc(X_i)` under pullback — in `Pr^L` or in
  `Cat_∞`. The comments settle the precise form:
  crystalline cites Thomason-Trobaugh (see e.g. Theorem
  1.52 of arXiv:2012.07130 for the `Pr^L` reformulation),
  and confirms that essential surjectivity of
  `colim_{Cat_∞} D_qc(X_i) → D_qc(X)` is exactly the
  content that every object of `D_qc(X)` descends to some
  `X_i` (Tomić's orthogonal remark: Ben-Zvi–Francis–Nadler
  prove `D_qc` commutes with fibre products in the
  Drinfeld-center setting). The asker's specific case is
  `X` finitely presented over an affine ring `R` defined
  over a finitely generated `ℤ`-subalgebra `R₀`, the `X_i`
  base changes along finitely generated `R₀`-subalgebras
  `R_i` of `R`, all classical. The main statement below
  is that descent conclusion: every object of `D_qc(X)`
  is the pullback of an object from some stage `X_i`.
* Encoding: Mathlib has schemes and derived categories in
  part, but no `D_qc` of schemes as presentable ∞-categories,
  no Thomason-Trobaugh descent and no `Pr^L`/`Cat_∞`
  colimits of derived categories (grep-verified). The
  stage categories, their colimit, `D_qc(X)`, pullback
  maps and the colimit-to-limit map are recorded as data,
  with Thomason-Trobaugh essential surjectivity in the
  form of an equivalence from the colimit category
  (crystalline's comment), its compatibility with the
  colimit map, and stage-representation of colimit objects
  (objects detected at a stage, with pullback identifying
  the colimit image) as fields. Descent of every object
  is then derived by composing those inputs; it is not
  itself a field.
-/

namespace OMA.S_mo_509820

/-- Limit data for `D_qc` over a cofiltered limit
`X = lim X_i`: stage categories, their colimit category,
`D_qc(X)`, pullbacks, and the Thomason-Trobaugh inputs. -/
structure LimitData (I ColimCat DqcX : Type) (DX : I → Type) where
  /-- Pullback of objects along the projections `X → X_i`. -/
  pb : ∀ i : I, DX i → DqcX
  /-- The canonical map from the colimit category to
  `D_qc(X)` induced by pullbacks. -/
  colimMap : ColimCat → DqcX
  /-- Thomason-Trobaugh: this map is an equivalence (in the
  `Pr^L` reformulation, arXiv:2012.07130 Thm 1.52). -/
  colimEquiv : ColimCat ≃ DqcX
  /-- The colimit map agrees with the equivalence. -/
  colimMap_eq : ∀ c : ColimCat, colimMap c = colimEquiv c
  /-- Objects of the colimit category are represented at
  some stage, compatibly with pullback. -/
  stageRep : ∀ c : ColimCat, ∃ i : I, ∃ F : DX i, pb i F = colimMap c

/-- Every object of `D_qc(X)` descends to some stage:
essential surjectivity of the colimit map. -/
theorem main :
    ∀ {I ColimCat DqcX : Type} {DX : I → Type}
      (D : LimitData I ColimCat DqcX DX) (F : DqcX),
      ∃ i : I, ∃ Fi : DX i, D.pb i Fi = F := by
  sorry

end OMA.S_mo_509820
