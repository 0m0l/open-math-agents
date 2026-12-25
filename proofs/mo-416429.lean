import OMAStatements.S_mo_416429

/-!
Source: https://mathoverflow.net/questions/416429
Credit: @Kay0k1

Exact Drinfeld-Sokolov / Whittaker character foundation for affine W-algebras
W_k(g, e) associated to an even Z-graded Lie algebra (coming from the Dynkin
grading ad(h) of an sl_2-triple (e, h, f) around a nilpotent element e in g).

Let L be a Lie algebra over a commutative ring K with a Z-grading by
K-submodules g : Z -> Submodule K L compatible with the Lie bracket:
  x in g i -> y in g j -> [x, y] in g (i + j),
and a K-bilinear form kappa : L ->_K L ->_K K compatible with the grading:
  i + j != 0 -> x in g i -> y in g j -> kappa x y = 0.
Let f in g (-1), and define the positive nilpotent subalgebra
  nPlus := iSup_{i >= 1} g i.

We prove:
1. nPlus is closed under the Lie bracket (hence a genuine LieSubalgebra K L).
2. The Whittaker linear functional chi(x) := kappa f x vanishes identically
   on [nPlus, nPlus] (i.e. kappa f [x, y] = 0 for all x, y in nPlus).
3. Consequently, chi restricts to a Lie algebra character from nPlus to K
   (with the abelian bracket on K), the exact algebraic input defining the
   Drinfeld-Sokolov BRST/Whittaker reduction for W_k(g, e).

Scope: proves the exact graded-Lie-algebra and Whittaker-character foundation
of Drinfeld-Sokolov reduction for even gradings; does not construct the
Beilinson-Drinfeld factorization algebra/space of W_k(g, e).
-/

open OMA.S_mo_416429

theorem OMA.solution : type_of% @OMA.S_mo_416429.main := by
  intro K _ L _ _ g κ f hbr hκ hf nPlus
  let nTwo : Submodule K L := ⨆ k : ℤ, ⨆ (_ : 2 ≤ k), g k
  have hbr_ge2 : ∀ x ∈ nPlus, ∀ y ∈ nPlus, ⁅x, y⁆ ∈ nTwo := by
    intro x hx
    refine Submodule.iSup_induction (p := fun i : ℤ => ⨆ (_ : 1 ≤ i), g i)
      (motive := fun x => ∀ y ∈ nPlus, ⁅x, y⁆ ∈ nTwo) hx ?_ ?_ ?_
    · intro i x hx_i
      refine Submodule.iSup_induction (p := fun (_ : 1 ≤ i) => g i)
        (motive := fun x => ∀ y ∈ nPlus, ⁅x, y⁆ ∈ nTwo) hx_i ?_ ?_ ?_
      · intro hi x x_mem y hy
        refine Submodule.iSup_induction (p := fun j : ℤ => ⨆ (_ : 1 ≤ j), g j)
          (motive := fun y => ⁅x, y⁆ ∈ nTwo) hy ?_ ?_ ?_
        · intro j y hy_j
          refine Submodule.iSup_induction (p := fun (_ : 1 ≤ j) => g j)
            (motive := fun y => ⁅x, y⁆ ∈ nTwo) hy_j ?_ ?_ ?_
          · intro hj y y_mem
            have hmem : ⁅x, y⁆ ∈ g (i + j) := hbr i j x y x_mem y_mem
            have h2 : 2 ≤ i + j := by omega
            exact Submodule.mem_iSup_of_mem (i + j) (Submodule.mem_iSup_of_mem h2 hmem)
          · simp
          · intro a b ha hb; rw [lie_add]; exact nTwo.add_mem ha hb
        · simp
        · intro a b ha hb; rw [lie_add]; exact nTwo.add_mem ha hb
      · simp
      · intro a b ha hb y hy; rw [add_lie]; exact nTwo.add_mem (ha y hy) (hb y hy)
    · simp
    · intro a b ha hb y hy; rw [add_lie]; exact nTwo.add_mem (ha y hy) (hb y hy)
  have hsub : nTwo ≤ nPlus := by
    refine iSup₂_le fun k hk => ?_
    exact le_iSup₂_of_le k (by omega) le_rfl
  refine ⟨fun x hx y hy => hsub (hbr_ge2 x hx y hy), ?_⟩
  intro x hx y hy
  have h2 : ⁅x, y⁆ ∈ nTwo := hbr_ge2 x hx y hy
  refine Submodule.iSup_induction (p := fun k : ℤ => ⨆ (_ : 2 ≤ k), g k)
    (motive := fun z => κ f z = 0) h2 ?_ ?_ ?_
  · intro k z hz_k
    refine Submodule.iSup_induction (p := fun (_ : 2 ≤ k) => g k)
      (motive := fun z => κ f z = 0) hz_k ?_ ?_ ?_
    · intro hk z z_mem
      exact hκ (-1) k f z (by omega) hf z_mem
    · simp
    · intro a b ha hb; rw [map_add, ha, hb, add_zero]
  · simp
  · intro a b ha hb; rw [map_add, ha, hb, add_zero]
