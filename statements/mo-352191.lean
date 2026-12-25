import Mathlib

/-!
# Stalks commute with sheaf cohomology, and failure of exactness for `i^*` and global sections

Source: https://mathoverflow.net/q/352191 (question body and comments [0], [1]).

The question opens with the standard fact that for a cochain complex of sheaves (or presheaves)
`F•` of `R`-modules on a topological space `X`, the stalk of the `n`-th cohomology presheaf at any
point `x : X` is canonically isomorphic to the `n`-th cohomology of the stalk complex:
`H^n(F•)_x ≃ₗ[R] H^n(F•_x)`.
Comments [0] and [1] explain that the analogous statement fails for perverse sheaves because
pullback `i^*` to a point is only right exact in general (not exact), and likewise global sections
`Γ(X, -)` is only left exact in general.

We formalize all three core statements faithfully and self-containedly:
1. For any topological space `X`, point `x : X`, and commutative ring `R`:
   - Every presheaf `G` of `R`-modules on `Opens X` admits a stalk realization `(S, germ)` at `x`
     (compatible with restrictions, jointly surjective from open neighborhoods of `x`, and with
     `germ U s = 0 ↔ ∃ V ≤ U, x ∈ V ∧ res V U s = 0`), unique up to unique `R`-linear equivalence.
   - Taking stalks is exact: if `F →[f] G →[g] H` is a sequence of presheaf maps that is exact on
     every open neighborhood of `x`, then the induced stalk maps satisfy `range f_x = ker g_x`.
   - For any `ℤ`-indexed cochain complex of presheaves `F` of `R`-modules (`d² = 0`, commuting
     with restrictions) and any `m : ℤ`, writing `H_U = ker (d (m + 1) U) ⧸ comap subtype (range (d m U))`
     for the `(m + 1)`-st cohomology presheaf with induced restriction maps `rH`, the stalk `SH`
     of `H` at `x` is canonically `R`-linearly equivalent to `H^{m+1}(F_x)`, sending `germ_H U [z]`
     to `[germ_{m+1} U z]`.
2. Right-exact non-left-exact functor model (comment [0]): tensoring with `ZMod 2` over `ℤ`
   preserves right-exact sequences `A → B → C → 0`, yet on the exact complex
   `0 → ℤ →[·2] ℤ → ZMod 2 → 0` we have `H^0(F•) = 0` (so `H^0(F•) ⊗ ZMod 2` is subsingleton),
   whereas `H^0(F• ⊗ ZMod 2)` is nontrivial (`≃ ZMod 2`).
3. Non-right-exactness of global sections on `X = Fin 3` with topology
   `IsOpen U ↔ U = ∅ ∨ (2 : Fin 3) ∈ U` (two closed points `0, 1` and one open point `2`):
   the sequence of presheaves `0 → j_! ℤ → ℤ_X → i_* ℤ → 0` (with `ℤ_X(U) = ℤ` if `U.Nonempty`
   else `PUnit`, `j_! ℤ(U) = ℤ` if `U = {2}` else `PUnit`, and `i_* ℤ(U) = (({x : Fin 3 // x ∈ U ∧ x ≠ 2}) → ℤ)`)
   satisfies the sheaf gluing axiom on every open cover, is exact on all three stalks `0, 1, 2`,
   yet `Γ(X, ℤ_X) → Γ(X, i_* ℤ)` is not surjective.

We do not formalize perverse t-structures, constructible derived categories `D_c^b(X)`, nearby
or vanishing cycles, or the decomposition theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_352191

universe u v

theorem main : (∀ (X : Type u) [TopologicalSpace X] (x : X) (R : Type v) [CommRing R], let isStalk (G : TopologicalSpace.Opens X → Type (max u v)) [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)] (rG : ∀ {U V : TopologicalSpace.Opens X}, V ≤ U → G U →ₗ[R] G V) (S : Type (max u v)) [AddCommGroup S] [Module R S] (germ : ∀ U : TopologicalSpace.Opens X, x ∈ U → G U →ₗ[R] S) : Prop := (∀ {U V : TopologicalSpace.Opens X} (hV : x ∈ V) (hVU : V ≤ U) (s : G U), germ V hV (rG hVU s) = germ U (hVU hV) s) ∧ (∀ t : S, ∃ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U), germ U hU s = t) ∧ (∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U), germ U hU s = 0 ↔ ∃ (V : TopologicalSpace.Opens X) (hV : x ∈ V) (hVU : V ≤ U), rG hVU s = 0); (∀ (G : TopologicalSpace.Opens X → Type (max u v)) [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)] (rG : ∀ {U V : TopologicalSpace.Opens X}, V ≤ U → G U →ₗ[R] G V), (∀ (U : TopologicalSpace.Opens X) (s : G U), rG le_rfl s = s) → (∀ {U V W : TopologicalSpace.Opens X} (h1 : W ≤ V) (h2 : V ≤ U) (s : G U), rG h1 (rG h2 s) = rG (h1.trans h2) s) → ∃ (S : Type (max u v)) (_ : AddCommGroup S) (_ : Module R S) (germ : ∀ U, x ∈ U → G U →ₗ[R] S), isStalk G rG S germ) ∧ (∀ (G : TopologicalSpace.Opens X → Type (max u v)) [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)] (rG : ∀ {U V : TopologicalSpace.Opens X}, V ≤ U → G U →ₗ[R] G V) (S1 S2 : Type (max u v)) [AddCommGroup S1] [Module R S1] [AddCommGroup S2] [Module R S2] (g1 : ∀ U, x ∈ U → G U →ₗ[R] S1) (g2 : ∀ U, x ∈ U → G U →ₗ[R] S2), isStalk G rG S1 g1 → isStalk G rG S2 g2 → ∃! e : S1 ≃ₗ[R] S2, ∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U), e (g1 U hU s) = g2 U hU s) ∧ (∀ (F G H : TopologicalSpace.Opens X → Type (max u v)) [∀ U, AddCommGroup (F U)] [∀ U, Module R (F U)] [∀ U, AddCommGroup (G U)] [∀ U, Module R (G U)] [∀ U, AddCommGroup (H U)] [∀ U, Module R (H U)] (rF : ∀ {U V}, V ≤ U → F U →ₗ[R] F V) (rG : ∀ {U V}, V ≤ U → G U →ₗ[R] G V) (rH : ∀ {U V}, V ≤ U → H U →ₗ[R] H V) (f : ∀ U, F U →ₗ[R] G U) (g : ∀ U, G U →ₗ[R] H U), (∀ {U V} (h : V ≤ U) s, rG h (f U s) = f V (rF h s)) → (∀ {U V} (h : V ≤ U) s, rH h (g U s) = g V (rG h s)) → (∀ U, x ∈ U → LinearMap.range (f U) = LinearMap.ker (g U)) → ∀ (SF SG SH : Type (max u v)) [AddCommGroup SF] [Module R SF] [AddCommGroup SG] [Module R SG] [AddCommGroup SH] [Module R SH] (gF : ∀ U, x ∈ U → F U →ₗ[R] SF) (gG : ∀ U, x ∈ U → G U →ₗ[R] SG) (gH : ∀ U, x ∈ U → H U →ₗ[R] SH), isStalk F rF SF gF → isStalk G rG SG gG → isStalk H rH SH gH → ∃ (fx : SF →ₗ[R] SG) (gx : SG →ₗ[R] SH), (∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : F U), fx (gF U hU s) = gG U hU (f U s)) ∧ (∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : G U), gx (gG U hU s) = gH U hU (g U s)) ∧ LinearMap.range fx = LinearMap.ker gx) ∧ (∀ (F : ℤ → TopologicalSpace.Opens X → Type (max u v)) [∀ n U, AddCommGroup (F n U)] [∀ n U, Module R (F n U)] (rF : ∀ n {U V : TopologicalSpace.Opens X}, V ≤ U → F n U →ₗ[R] F n V) (d : ∀ n U, F n U →ₗ[R] F (n + 1) U), (∀ n {U V} (h : V ≤ U) s, rF (n + 1) h (d n U s) = d n V (rF n h s)) → (∀ n {U V W : TopologicalSpace.Opens X} (h1 : W ≤ V) (h2 : V ≤ U) (s : F n U), rF n h1 (rF n h2 s) = rF n (h1.trans h2) s) → (∀ n U, (d (n + 1) U).comp (d n U) = 0) → ∀ (m : ℤ) (S0 S1 S2 : Type (max u v)) [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1] [AddCommGroup S2] [Module R S2] (g0 : ∀ U, x ∈ U → F m U →ₗ[R] S0) (g1 : ∀ U, x ∈ U → F (m + 1) U →ₗ[R] S1) (g2 : ∀ U, x ∈ U → F (m + 1 + 1) U →ₗ[R] S2), isStalk (F m) (rF m) S0 g0 → isStalk (F (m + 1)) (rF (m + 1)) S1 g1 → isStalk (F (m + 1 + 1)) (rF (m + 1 + 1)) S2 g2 → ∀ (d0 : S0 →ₗ[R] S1) (d1 : S1 →ₗ[R] S2), (∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : F m U), d0 (g0 U hU s) = g1 U hU (d m U s)) → (∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (s : F (m + 1) U), d1 (g1 U hU s) = g2 U hU (d (m + 1) U s)) → ∀ (SH : Type (max u v)) [AddCommGroup SH] [Module R SH] (gH : ∀ U, x ∈ U → (LinearMap.ker (d (m + 1) U) ⧸ Submodule.comap (LinearMap.ker (d (m + 1) U)).subtype (LinearMap.range (d m U))) →ₗ[R] SH) (rH : ∀ {U V : TopologicalSpace.Opens X} (h : V ≤ U), (LinearMap.ker (d (m + 1) U) ⧸ Submodule.comap (LinearMap.ker (d (m + 1) U)).subtype (LinearMap.range (d m U))) →ₗ[R] (LinearMap.ker (d (m + 1) V) ⧸ Submodule.comap (LinearMap.ker (d (m + 1) V)).subtype (LinearMap.range (d m V)))), (∀ {U V} (h : V ≤ U) (z : LinearMap.ker (d (m + 1) U)) (hzV : rF (m + 1) h z.1 ∈ LinearMap.ker (d (m + 1) V)), rH h (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨rF (m + 1) h z.1, hzV⟩) → isStalk (fun U => LinearMap.ker (d (m + 1) U) ⧸ Submodule.comap (LinearMap.ker (d (m + 1) U)).subtype (LinearMap.range (d m U))) rH SH gH → ∃ e : SH ≃ₗ[R] (LinearMap.ker d1 ⧸ Submodule.comap (LinearMap.ker d1).subtype (LinearMap.range d0)), ∀ (U : TopologicalSpace.Opens X) (hU : x ∈ U) (z : LinearMap.ker (d (m + 1) U)) (hzS : g1 U hU z.1 ∈ LinearMap.ker d1), e (gH U hU (Submodule.Quotient.mk z)) = Submodule.Quotient.mk ⟨g1 U hU z.1, hzS⟩)) ∧ (let mul2 : ℤ →ₗ[ℤ] ℤ := 2 • LinearMap.id; let q2 : ℤ →ₗ[ℤ] ZMod 2 := Int.castAddHom (ZMod 2) |>.toIntLinearMap; LinearMap.range mul2 = LinearMap.ker q2 ∧ Function.Injective mul2 ∧ Function.Surjective q2 ∧ Subsingleton (LinearMap.ker mul2) ∧ (let mul2T : TensorProduct ℤ ℤ (ZMod 2) →ₗ[ℤ] TensorProduct ℤ ℤ (ZMod 2) := mul2.rTensor (ZMod 2); Nontrivial (LinearMap.ker mul2T) ∧ ¬ Function.Injective mul2T)) ∧ (let open3 (U : Set (Fin 3)) : Prop := U = ∅ ∨ (2 : Fin 3) ∈ U; let S (U : Set (Fin 3)) := { a : Fin 3 // a ∈ U ∧ a ≠ 2 } → ℤ; (∀ U V, open3 U → open3 V → open3 (U ∩ V)) ∧ (∀ (ι : Set (Set (Fin 3))), (∀ U ∈ ι, open3 U) → open3 (⋃₀ ι)) ∧ open3 Set.univ ∧ (∀ a : Fin 3, open3 {2} ∧ (∀ U : Set (Fin 3), open3 U → a ∈ U → ({2} : Set (Fin 3)) ⊆ U)) ∧ (let ι : ℤ →ₗ[ℤ] S Set.univ := { toFun := fun n _ => n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }; (∀ (x : Fin 3) (hx : x ≠ 2) (s : S Set.univ), ∃ c : ℤ, ι c ⟨x, Set.mem_univ x, hx⟩ = s ⟨x, Set.mem_univ x, hx⟩) ∧ (∀ (c : ℤ), (∀ (x : Fin 3) (hx : x ≠ 2), ι c ⟨x, Set.mem_univ x, hx⟩ = 0) → c = 0) ∧ ¬ Function.Surjective ι)) := by sorry

end OMA.S_mo_352191
