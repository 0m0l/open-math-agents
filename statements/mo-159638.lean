import Mathlib

/-!
# Sequential colimits as cokernels of `1 - s` and sequential limits as kernels of `1 - s`

Source: https://mathoverflow.net/questions/159638 (question body and comment [2], score 3).

Comment [2] observes that Neeman's homotopy colimit / limit construction for an `ω`-indexed
sequence in a triangulated category (completing `1 - s : ∐ X_n → ∐ X_n` or `∏ X_n → ∏ X_n` to a
distinguished triangle) is the additive 1-categorical formula expressing a sequential colimit as a
cokernel and a sequential limit as a kernel:
> "Neeman's construction is (to my eyes) just a version of the usual formula for colimits in an
> additive 1-category using coproducts and cokernels. I think the reason why it works is just the
> fact that `ω` is a free category."

Specifically, for any preadditive category `C` (`Type 1`, `Category.{0}` — covering `Ab`,
`ModuleCat`, and all small preadditive categories):
1. For any sequence `F : ℕ ⥤ C` admitting a countable coproduct `∐ (fun n => F.obj n)`, define the
   shift endomorphism `s : (∐ fun n => F.obj n) ⟶ (∐ fun n => F.obj n)` sending the `n`-th summand
   via `F.map (homOfLE (Nat.le_succ n))` into the `(n + 1)`-st summand.
   - Any cokernel cofork `cf` of `𝟙 _ - s` induces a canonical cocone on `F` with legs
     `Sigma.ι _ n ≫ cf.π`, and `cf` is a cokernel (`Nonempty (IsColimit cf)`) iff that cocone is a
     colimit of `F`.
   - Whenever `HasCokernel (𝟙 _ - s)` holds, `HasColimit F` holds and `colimit F ≅ cokernel (𝟙 _ - s)`.
2. Dually, for any co-sequence `G : ℕᵒᵖ ⥤ C` admitting a countable product `∏ᶜ (fun n => G.obj (op n))`,
   define the shift endomorphism `t` projecting from coordinate `n + 1` and applying
   `G.map (homOfLE (Nat.le_succ n)).op`.
   - Any kernel fork `kf` of `𝟙 _ - t` induces a canonical cone on `G` with projections
     `kf.ι ≫ Pi.π _ n`, and `kf` is a kernel (`Nonempty (IsLimit kf)`) iff that cone is a limit of `G`.
   - Whenever `HasKernel (𝟙 _ - t)` holds, `HasLimit G` holds and `limit G ≅ kernel (𝟙 _ - t)`.

This formalizes the 1-categorical additive statement from comment [2] and the shift formulas in
the question body; it does not formalize stable `∞`-categories or triangulated homotopy (co)limits.

Credit: @yhay81
-/

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_159638

/-- Shift endomorphism on `∐ (fun n => F.obj n)` mapping summand `n` to summand `n + 1` via `F`. -/
noncomputable def colimShift {C : Type 1} [Category.{0} C] [Preadditive C]
    (F : ℕ ⥤ C) [HasCoproduct (fun n : ℕ => F.obj n)] :
    (∐ fun n : ℕ => F.obj n) ⟶ (∐ fun n : ℕ => F.obj n) :=
  Sigma.desc fun n => F.map (homOfLE (Nat.le_succ n)) ≫ Sigma.ι (fun k : ℕ => F.obj k) (n + 1)

/-- Dual shift endomorphism on `∏ᶜ (fun n => G.obj (op n))` mapping coordinate `n + 1` to `n`. -/
noncomputable def limShift {C : Type 1} [Category.{0} C] [Preadditive C]
    (G : ℕᵒᵖ ⥤ C) [HasProduct (fun n : ℕ => G.obj (op n))] :
    (∏ᶜ fun n : ℕ => G.obj (op n)) ⟶ (∏ᶜ fun n : ℕ => G.obj (op n)) :=
  Pi.lift fun n => Pi.π (fun k : ℕ => G.obj (op k)) (n + 1) ≫ G.map (homOfLE (Nat.le_succ n)).op

theorem main :
    ∀ (C : Type 1) [Category.{0} C] [Preadditive C],
      (∀ (F : ℕ ⥤ C) [HasCoproduct (fun n : ℕ => F.obj n)],
        (∀ (cf : CokernelCofork (𝟙 (∐ fun n : ℕ => F.obj n) - colimShift F)),
          ∃ (cc : Cocone F) (hpt : cc.pt = cf.pt),
            (∀ n : ℕ, cc.ι.app n = Sigma.ι (fun k : ℕ => F.obj k) n ≫ cf.π ≫ eqToHom hpt.symm) ∧
            (Nonempty (IsColimit cf) ↔ Nonempty (IsColimit cc))) ∧
        (∀ [HasCokernel (𝟙 (∐ fun n : ℕ => F.obj n) - colimShift F)],
          ∃ (_ : HasColimit F),
            Nonempty (colimit F ≅ cokernel (𝟙 (∐ fun n : ℕ => F.obj n) - colimShift F)))) ∧
      (∀ (G : ℕᵒᵖ ⥤ C) [HasProduct (fun n : ℕ => G.obj (op n))],
        (∀ (kf : KernelFork (𝟙 (∏ᶜ fun n : ℕ => G.obj (op n)) - limShift G)),
          ∃ (cn : Cone G) (hpt : cn.pt = kf.pt),
            (∀ n : ℕ, cn.π.app (op n) = eqToHom hpt ≫ kf.ι ≫ Pi.π (fun k : ℕ => G.obj (op k)) n) ∧
            (Nonempty (IsLimit kf) ↔ Nonempty (IsLimit cn))) ∧
        (∀ [HasKernel (𝟙 (∏ᶜ fun n : ℕ => G.obj (op n)) - limShift G)],
          ∃ (_ : HasLimit G),
            Nonempty (limit G ≅ kernel (𝟙 (∏ᶜ fun n : ℕ => G.obj (op n)) - limShift G)))) := by
  sorry

end OMA.S_mo_159638
