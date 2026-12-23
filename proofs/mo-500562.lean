import OMAStatements.S_mo_500562
import Mathlib
-- Credit: @pankajarm

namespace OMA.X233w2B

open CategoryTheory Limits OMA.S_mo_500562

theorem isZero_of_sum {P C : Type 1} [Category.{0} P] [Category.{0} C] [Preadditive P]
    [Preadditive C] (F : P ⥤ C) [F.Additive] {Y Z : P} (hZ : IsZero (F.obj Z)) {r : ℕ}
    (i : Fin r → (Z ⟶ Y)) (p : Fin r → (Y ⟶ Z)) (h : ∑ j, p j ≫ i j = 𝟙 Y) :
    IsZero (F.obj Y) := by
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← h, F.map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [F.map_comp, hZ.eq_of_tgt (F.map (p j)) 0, zero_comp]

section
variable {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]

instance subsingHom (y z : FundamentalGroupoid X) : Subsingleton (y ⟶ z) :=
  inferInstanceAs (Subsingleton (Path.Homotopic.Quotient y.as z.as))

noncomputable def pth (y z : FundamentalGroupoid X) : y ⟶ z :=
  (⟦PathConnectedSpace.somePath y.as z.as⟧ : Path.Homotopic.Quotient y.as z.as)

variable {k : Type} [Field k]

noncomputable def tr (M : Loc X k) (y z : FundamentalGroupoid X) : M.obj y →ₗ[k] M.obj z :=
  (M.map (pth y z)).hom

theorem tr_comp (M : Loc X k) (y z w : FundamentalGroupoid X) (v : M.obj y) :
    tr M z w (tr M y z v) = tr M y w v := by
  unfold tr
  rw [← ModuleCat.comp_apply, ← M.map_comp, Subsingleton.elim (pth y z ≫ pth z w) (pth y w)]

theorem tr_self (M : Loc X k) (y : FundamentalGroupoid X) (v : M.obj y) :
    tr M y y v = v := by
  unfold tr
  rw [Subsingleton.elim (pth y y) (𝟙 y), M.map_id]
  rfl

theorem map_eq_tr (M : Loc X k) {y z : FundamentalGroupoid X} (f : y ⟶ z) (v : M.obj y) :
    (M.map f).hom v = tr M y z v := by
  unfold tr; rw [Subsingleton.elim f (pth y z)]

noncomputable def incl (M : Loc X k) (x : FundamentalGroupoid X) (v : M.obj x) :
    unitSystem X k ⟶ M where
  app y := ModuleCat.ofHom (LinearMap.toSpanSingleton k _ (tr M x y v))
  naturality y z f := by
    ext
    simp [map_eq_tr, tr_comp]

noncomputable def proj (M : Loc X k) (x : FundamentalGroupoid X) (c : M.obj x →ₗ[k] k) :
    M ⟶ unitSystem X k where
  app y := ModuleCat.ofHom (c.comp (tr M y x))
  naturality y z f := by
    ext v
    simp [map_eq_tr, tr_comp]

theorem decomp (M : Loc X k) (x : FundamentalGroupoid X) [Module.Finite k (M.obj x)] :
    ∃ r : ℕ, ∃ (i : Fin r → (unitSystem X k ⟶ M)) (p : Fin r → (M ⟶ unitSystem X k)),
      ∑ j, p j ≫ i j = 𝟙 M := by
  let b := Module.finBasis k (M.obj x)
  refine ⟨_, fun j => incl M x (b j), fun j => proj M x (b.coord j), ?_⟩
  ext y v
  simp only [NatTrans.app_sum, NatTrans.comp_app, NatTrans.id_app]
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  simp [incl, proj]
  simp_rw [← map_smul, ← map_sum]
  rw [b.sum_repr, tr_comp, tr_self]

theorem solve : ∀ (X k : Type) [TopologicalSpace X] [SimplyConnectedSpace X] [Field k]
    (P C : Type 1) [Category.{0} P] [Category.{0} C] [Preadditive P] [Preadditive C]
    [HasImages P] [HasImageMaps P]
    (A B : Loc X k ⥤ P) [B.Additive] (η : A ⟶ B)
    (H : ℤ → P ⥤ C) [∀ n, (H n).Additive] (d : ℤ)
    (base : ∀ n : ℤ, n % 2 ≠ d % 2 →
      IsZero ((H n).obj (image (η.app (unitSystem X k)))))
    (M : Loc X k) (x : FundamentalGroupoid X) [Module.Finite k (M.obj x)],
    ∀ n : ℤ, n % 2 ≠ d % 2 → IsZero ((H n).obj (image (η.app M))) := by
  intro X k _ _ _ P C _ _ _ _ _ _ A B _ η H _ d base M x _ n hn
  obtain ⟨r, i, p, hip⟩ := decomp M x
  let sq : ∀ {N N' : Loc X k} (g : N ⟶ N'), Arrow.mk (η.app N) ⟶ Arrow.mk (η.app N') :=
    fun g => Arrow.homMk (A.map g) (B.map g) (η.naturality g)
  have key : ∀ {N N' : Loc X k} (g : N ⟶ N'),
      image.map (sq g) ≫ image.ι (η.app N') = image.ι (η.app N) ≫ B.map g := by
    intro N N' g
    exact image.map_ι (sq g)
  refine isZero_of_sum (H n) (base n hn) (fun j => image.map (sq (i j)))
    (fun j => image.map (sq (p j))) ?_
  rw [← cancel_mono (image.ι (η.app M)), Preadditive.sum_comp]
  simp only [Category.assoc, key, Category.id_comp]
  simp only [← Category.assoc, key]
  simp only [Category.assoc, ← Preadditive.comp_sum, ← B.map_comp, ← B.map_sum, hip,
    B.map_id, Category.comp_id]

end

end OMA.X233w2B

theorem OMA.solution : type_of% @OMA.S_mo_500562.main := OMA.X233w2B.solve

