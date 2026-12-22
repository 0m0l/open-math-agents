import OMAStatements.S_mo_365588

namespace OMA.S_mo_365588

private lemma homogPoly_ext {d : Int} {p q : HomogPoly d} (h : ∀ k, p.coeff k = q.coeff k) : p = q := by
  cases p; cases q; congr; funext k; exact h k

private lemma modHom_ext {C : MonoidalCat} {A : AlgObj C} {M N : ModObj C A}
    {f g : ModHom C A M N} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; congr

/-! ## Part 1: Algebraicity of algebras under a strong monoidal equivalence -/

private lemma algebraize_algebra (C D : MonoidalCat) (F : StrongMonoidalFunctor C D)
    (hEq : IsEquiv F.toCatFunctor) (A_an : AlgObj D) :
    ∃ A_alg : AlgObj C, Nonempty (AlgIso D (pushAlg F A_alg) A_an) := by
  obtain ⟨hFull, hFaith, hEss⟩ := hEq
  obtain ⟨X, ⟨e⟩⟩ := hEss A_an.carrier
  let mulD : D.Hom (F.mapObj (C.tensorObj X X)) (F.mapObj X) :=
    D.comp e.inv (D.comp A_an.mul (D.comp (D.tensorHom e.hom e.hom) (F.muInv X X)))
  let oneD : D.Hom (F.mapObj C.unitObj) (F.mapObj X) :=
    D.comp e.inv (D.comp A_an.one F.epsInv)
  obtain ⟨m, hm⟩ := hFull mulD
  obtain ⟨u, hu⟩ := hFull oneD
  have hpush_m : D.comp (F.mapHom m) (F.mu X X) =
      D.comp e.inv (D.comp A_an.mul (D.tensorHom e.hom e.hom)) := by
    rw [hm]
    simp only [mulD, ← D.comp_assoc, F.inv_mu, D.comp_id]
  have hpush_u : D.comp (F.mapHom u) F.eps = D.comp e.inv A_an.one := by
    rw [hu]
    simp only [oneD, ← D.comp_assoc, F.inv_eps, D.comp_id]
  have he_m : D.comp e.hom (D.comp (F.mapHom m) (F.mu X X)) =
      D.comp A_an.mul (D.tensorHom e.hom e.hom) := by
    rw [hpush_m, D.comp_assoc, e.hom_inv, D.id_comp]
  have he_u : D.comp e.hom (D.comp (F.mapHom u) F.eps) = A_an.one := by
    rw [hpush_u, D.comp_assoc, e.hom_inv, D.id_comp]
  have hmul_assoc : C.comp m (C.tensorHom m (C.id X)) =
      C.comp (C.comp m (C.tensorHom (C.id X) m)) (C.assoc X X X) := by
    apply hFaith
    -- Compare after composing on the right with the iso `mu (X⊗X) X ∘ (mu X X ⊗ id)`
    -- and on the left with `e.hom`.
    let α := D.comp (F.mu (C.tensorObj X X) X) (D.tensorHom (F.mu X X) (D.id (F.mapObj X)))
    let αInv := D.comp (D.tensorHom (F.muInv X X) (D.id (F.mapObj X))) (F.muInv (C.tensorObj X X) X)
    have hα : D.comp α αInv = D.id (F.mapObj (C.tensorObj (C.tensorObj X X) X)) := by
      simp only [α, αInv, ← D.comp_assoc]
      rw [D.comp_assoc (D.tensorHom (F.mu X X) (D.id (F.mapObj X))), ← D.tensor_comp,
          F.mu_inv, D.id_comp, D.tensor_id, D.id_comp, F.mu_inv]
    have hL : D.comp e.hom (D.comp (F.mapHom (C.comp m (C.tensorHom m (C.id X)))) α) =
        D.comp (D.comp A_an.mul (D.tensorHom A_an.mul (D.id A_an.carrier)))
          (D.tensorHom (D.tensorHom e.hom e.hom) e.hom) := by
      have h1 : D.comp (F.mapHom (C.comp m (C.tensorHom m (C.id X)))) α =
          D.comp (D.comp (F.mapHom m) (F.mu X X))
            (D.tensorHom (D.comp (F.mapHom m) (F.mu X X)) (D.id (F.mapObj X))) := by
        simp only [α, F.map_comp, ← D.comp_assoc]
        rw [D.comp_assoc (F.mapHom (C.tensorHom m (C.id X))), ← F.mu_nat, F.map_id,
            ← D.comp_assoc, ← D.tensor_comp, D.id_comp, D.comp_assoc]
      have h2 : D.comp (D.tensorHom e.hom e.hom) (D.tensorHom (D.comp (F.mapHom m) (F.mu X X)) (D.id (F.mapObj X))) =
          D.comp (D.tensorHom A_an.mul (D.id A_an.carrier)) (D.tensorHom (D.tensorHom e.hom e.hom) e.hom) := by
        rw [← D.tensor_comp, ← D.tensor_comp, he_m, D.comp_id, D.id_comp]
      rw [h1, D.comp_assoc, he_m, ← D.comp_assoc, h2, D.comp_assoc]
    have hR : D.comp e.hom (D.comp (F.mapHom (C.comp (C.comp m (C.tensorHom (C.id X) m)) (C.assoc X X X))) α) =
        D.comp (D.comp (D.comp A_an.mul (D.tensorHom (D.id A_an.carrier) A_an.mul))
          (D.assoc A_an.carrier A_an.carrier A_an.carrier))
          (D.tensorHom (D.tensorHom e.hom e.hom) e.hom) := by
      have h1 : D.comp (F.mapHom (C.comp (C.comp m (C.tensorHom (C.id X) m)) (C.assoc X X X))) α =
          D.comp (D.comp (D.comp (F.mapHom m) (F.mu X X))
            (D.tensorHom (D.id (F.mapObj X)) (D.comp (F.mapHom m) (F.mu X X))))
            (D.assoc (F.mapObj X) (F.mapObj X) (F.mapObj X)) := by
        simp only [α, F.map_comp, ← D.comp_assoc]
        rw [F.mu_assoc, D.comp_assoc (F.mapHom (C.tensorHom (C.id X) m)), ← F.mu_nat, F.map_id,
            ← D.comp_assoc, D.comp_assoc (D.tensorHom (D.id (F.mapObj X)) (F.mapHom m)),
            ← D.tensor_comp, D.id_comp, D.comp_assoc, D.comp_assoc]
      have h2 : D.comp (D.tensorHom e.hom e.hom) (D.tensorHom (D.id (F.mapObj X)) (D.comp (F.mapHom m) (F.mu X X))) =
          D.comp (D.tensorHom (D.id A_an.carrier) A_an.mul) (D.tensorHom e.hom (D.tensorHom e.hom e.hom)) := by
        rw [← D.tensor_comp, ← D.tensor_comp, D.comp_id, D.id_comp, he_m]
      rw [h1, D.comp_assoc, D.comp_assoc, he_m, ← D.comp_assoc A_an.mul, h2,
          D.comp_assoc A_an.mul, ← D.comp_assoc (D.comp A_an.mul _),
          ← D.assoc_nat e.hom e.hom e.hom, D.comp_assoc]
    have hEq' : D.comp e.hom (D.comp (F.mapHom (C.comp m (C.tensorHom m (C.id X)))) α) =
        D.comp e.hom (D.comp (F.mapHom (C.comp (C.comp m (C.tensorHom (C.id X) m)) (C.assoc X X X))) α) := by
      rw [hL, hR, A_an.mul_assoc]
    have hEq2 := congrArg (fun t => D.comp (D.comp e.inv t) αInv) hEq'
    simp only [D.comp_assoc e.inv e.hom, e.inv_hom, D.id_comp, ← D.comp_assoc _ α αInv, hα, D.comp_id] at hEq2
    exact hEq2
  have hone_mul : C.comp m (C.tensorHom u (C.id X)) = C.leftUnitor X := by
    apply hFaith
    let β := D.comp (F.mu C.unitObj X) (D.tensorHom F.eps (D.id (F.mapObj X)))
    let βInv := D.comp (D.tensorHom F.epsInv (D.id (F.mapObj X))) (F.muInv C.unitObj X)
    have hβ : D.comp β βInv = D.id (F.mapObj (C.tensorObj C.unitObj X)) := by
      simp only [β, βInv, ← D.comp_assoc]
      rw [D.comp_assoc (D.tensorHom F.eps (D.id (F.mapObj X))), ← D.tensor_comp,
          F.eps_inv, D.id_comp, D.tensor_id, D.id_comp, F.mu_inv]
    have hL : D.comp e.hom (D.comp (F.mapHom (C.comp m (C.tensorHom u (C.id X)))) β) =
        D.comp (D.leftUnitor A_an.carrier) (D.tensorHom (D.id D.unitObj) e.hom) := by
      have h1 : D.comp (F.mapHom (C.comp m (C.tensorHom u (C.id X)))) β =
          D.comp (D.comp (F.mapHom m) (F.mu X X))
            (D.tensorHom (D.comp (F.mapHom u) F.eps) (D.id (F.mapObj X))) := by
        simp only [β, F.map_comp, ← D.comp_assoc]
        rw [D.comp_assoc (F.mapHom (C.tensorHom u (C.id X))), ← F.mu_nat, F.map_id,
            ← D.comp_assoc, ← D.tensor_comp, D.id_comp, D.comp_assoc]
      have h2 : D.comp (D.tensorHom e.hom e.hom) (D.tensorHom (D.comp (F.mapHom u) F.eps) (D.id (F.mapObj X))) =
          D.comp (D.tensorHom A_an.one (D.id A_an.carrier)) (D.tensorHom (D.id D.unitObj) e.hom) := by
        rw [← D.tensor_comp, ← D.tensor_comp, he_u, D.comp_id, D.comp_id, D.id_comp]
      rw [h1, D.comp_assoc, he_m, ← D.comp_assoc, h2, D.comp_assoc, A_an.one_mul]
    have hR : D.comp e.hom (D.comp (F.mapHom (C.leftUnitor X)) β) =
        D.comp (D.leftUnitor A_an.carrier) (D.tensorHom (D.id D.unitObj) e.hom) := by
      rw [F.mu_leftUnitor, D.leftUnitor_nat]
    have hEq' : D.comp e.hom (D.comp (F.mapHom (C.comp m (C.tensorHom u (C.id X)))) β) =
        D.comp e.hom (D.comp (F.mapHom (C.leftUnitor X)) β) := hL.trans hR.symm
    have hEq2 := congrArg (fun t => D.comp (D.comp e.inv t) βInv) hEq'
    simp only [D.comp_assoc e.inv e.hom, e.inv_hom, D.id_comp, ← D.comp_assoc _ β βInv, hβ, D.comp_id] at hEq2
    exact hEq2
  refine ⟨⟨X, m, u, hmul_assoc, hone_mul⟩, ⟨⟨e, he_m, he_u⟩⟩⟩

/-! ## Part 2: Algebraicity of modules under a strong monoidal equivalence -/

private lemma algebraize_module (C D : MonoidalCat) (F : StrongMonoidalFunctor C D)
    (hEq : IsEquiv F.toCatFunctor) (A : AlgObj C) (M_an : ModObj D (pushAlg F A)) :
    ∃ M_alg : ModObj C A, Nonempty (ModIso D (pushAlg F A) (pushMod F A M_alg) M_an) := by
  obtain ⟨hFull, hFaith, hEss⟩ := hEq
  obtain ⟨Y, ⟨e⟩⟩ := hEss M_an.carrier
  let actD : D.Hom (F.mapObj (C.tensorObj A.carrier Y)) (F.mapObj Y) :=
    D.comp e.inv (D.comp M_an.act (D.comp (D.tensorHom (D.id (F.mapObj A.carrier)) e.hom) (F.muInv A.carrier Y)))
  obtain ⟨act, hact⟩ := hFull actD
  have hpush_act : D.comp (F.mapHom act) (F.mu A.carrier Y) =
      D.comp e.inv (D.comp M_an.act (D.tensorHom (D.id (F.mapObj A.carrier)) e.hom)) := by
    rw [hact]
    simp only [actD, ← D.comp_assoc, F.inv_mu, D.comp_id]
  have he_act : D.comp e.hom (D.comp (F.mapHom act) (F.mu A.carrier Y)) =
      D.comp M_an.act (D.tensorHom (D.id (F.mapObj A.carrier)) e.hom) := by
    rw [hpush_act, D.comp_assoc, e.hom_inv, D.id_comp]
  have hact_assoc : C.comp act (C.tensorHom A.mul (C.id Y)) =
      C.comp (C.comp act (C.tensorHom (C.id A.carrier) act)) (C.assoc A.carrier A.carrier Y) := by
    apply hFaith
    let α := D.comp (F.mu (C.tensorObj A.carrier A.carrier) Y) (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj Y)))
    let αInv := D.comp (D.tensorHom (F.muInv A.carrier A.carrier) (D.id (F.mapObj Y))) (F.muInv (C.tensorObj A.carrier A.carrier) Y)
    have hα : D.comp α αInv = D.id (F.mapObj (C.tensorObj (C.tensorObj A.carrier A.carrier) Y)) := by
      simp only [α, αInv, ← D.comp_assoc]
      rw [D.comp_assoc (D.tensorHom (F.mu A.carrier A.carrier) (D.id (F.mapObj Y))), ← D.tensor_comp,
          F.mu_inv, D.id_comp, D.tensor_id, D.id_comp, F.mu_inv]
    have hL : D.comp e.hom (D.comp (F.mapHom (C.comp act (C.tensorHom A.mul (C.id Y)))) α) =
        D.comp (D.comp M_an.act (D.tensorHom (pushAlg F A).mul (D.id M_an.carrier)))
          (D.tensorHom (D.tensorHom (D.id (F.mapObj A.carrier)) (D.id (F.mapObj A.carrier))) e.hom) := by
      have h1 : D.comp (F.mapHom (C.comp act (C.tensorHom A.mul (C.id Y)))) α =
          D.comp (D.comp (F.mapHom act) (F.mu A.carrier Y))
            (D.tensorHom (pushAlg F A).mul (D.id (F.mapObj Y))) := by
        simp only [α, pushAlg, F.map_comp, ← D.comp_assoc]
        rw [D.comp_assoc (F.mapHom (C.tensorHom A.mul (C.id Y))), ← F.mu_nat, F.map_id,
            ← D.comp_assoc, ← D.tensor_comp, D.id_comp, D.comp_assoc]
      have h2 : D.comp (D.tensorHom (D.id (pushAlg F A).carrier) e.hom) (D.tensorHom (pushAlg F A).mul (D.id (F.mapObj Y))) =
          D.comp (D.tensorHom (pushAlg F A).mul (D.id M_an.carrier))
            (D.tensorHom (D.tensorHom (D.id (pushAlg F A).carrier) (D.id (pushAlg F A).carrier)) e.hom) := by
        rw [← D.tensor_comp, ← D.tensor_comp, D.id_comp, D.comp_id, D.tensor_id, D.comp_id, D.id_comp]
      exact (congrArg (D.comp e.hom) h1).trans
        ((D.comp_assoc _ _ _).trans
          ((congrArg (fun t => D.comp t (D.tensorHom (pushAlg F A).mul (D.id (F.mapObj Y)))) he_act).trans
            ((D.comp_assoc _ _ _).symm.trans
              ((congrArg (D.comp M_an.act) h2).trans (D.comp_assoc _ _ _)))))
    have hR : D.comp e.hom (D.comp (F.mapHom (C.comp (C.comp act (C.tensorHom (C.id A.carrier) act)) (C.assoc A.carrier A.carrier Y))) α) =
        D.comp (D.comp (D.comp M_an.act (D.tensorHom (D.id (F.mapObj A.carrier)) M_an.act))
          (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) M_an.carrier))
          (D.tensorHom (D.tensorHom (D.id (F.mapObj A.carrier)) (D.id (F.mapObj A.carrier))) e.hom) := by
      have h1 : D.comp (F.mapHom (C.comp (C.comp act (C.tensorHom (C.id A.carrier) act)) (C.assoc A.carrier A.carrier Y))) α =
          D.comp (D.comp (D.comp (F.mapHom act) (F.mu A.carrier Y))
            (D.tensorHom (D.id (F.mapObj A.carrier)) (D.comp (F.mapHom act) (F.mu A.carrier Y))))
            (D.assoc (F.mapObj A.carrier) (F.mapObj A.carrier) (F.mapObj Y)) := by
        simp only [α, F.map_comp, ← D.comp_assoc]
        rw [F.mu_assoc, D.comp_assoc (F.mapHom (C.tensorHom (C.id A.carrier) act)), ← F.mu_nat, F.map_id,
            ← D.comp_assoc, D.comp_assoc (D.tensorHom (D.id (F.mapObj A.carrier)) (F.mapHom act)),
            ← D.tensor_comp, D.id_comp, D.comp_assoc, D.comp_assoc]
      have h2 : D.comp (D.tensorHom (D.id (pushAlg F A).carrier) e.hom)
            (D.tensorHom (D.id (pushAlg F A).carrier) (D.comp (F.mapHom act) (F.mu A.carrier Y))) =
          D.comp (D.tensorHom (D.id (pushAlg F A).carrier) M_an.act)
            (D.tensorHom (D.id (pushAlg F A).carrier) (D.tensorHom (D.id (pushAlg F A).carrier) e.hom)) :=
        ((D.tensor_comp _ _ _ _).symm).trans
          ((congrArg (D.tensorHom (D.comp (D.id (pushAlg F A).carrier) (D.id (pushAlg F A).carrier))) he_act).trans
            (D.tensor_comp _ _ _ _))
      have h3 : D.comp (D.tensorHom (D.id (pushAlg F A).carrier) (D.tensorHom (D.id (pushAlg F A).carrier) e.hom))
            (D.assoc (pushAlg F A).carrier (pushAlg F A).carrier (F.mapObj Y)) =
          D.comp (D.assoc (pushAlg F A).carrier (pushAlg F A).carrier M_an.carrier)
            (D.tensorHom (D.tensorHom (D.id (pushAlg F A).carrier) (D.id (pushAlg F A).carrier)) e.hom) :=
        (D.assoc_nat (D.id (pushAlg F A).carrier) (D.id (pushAlg F A).carrier) e.hom).symm
      rw [h1, D.comp_assoc, D.comp_assoc, he_act, ← D.comp_assoc M_an.act]
      calc D.comp (D.comp M_an.act (D.comp (D.tensorHom (D.id (pushAlg F A).carrier) e.hom)
              (D.tensorHom (D.id (pushAlg F A).carrier) (D.comp (F.mapHom act) (F.mu A.carrier Y)))))
            (D.assoc (pushAlg F A).carrier (pushAlg F A).carrier (F.mapObj Y))
          = D.comp (D.comp M_an.act (D.comp (D.tensorHom (D.id (pushAlg F A).carrier) M_an.act)
              (D.tensorHom (D.id (pushAlg F A).carrier) (D.tensorHom (D.id (pushAlg F A).carrier) e.hom))))
            (D.assoc (pushAlg F A).carrier (pushAlg F A).carrier (F.mapObj Y)) := by rw [h2]; rfl
        _ = D.comp (D.comp M_an.act (D.tensorHom (D.id (pushAlg F A).carrier) M_an.act))
            (D.comp (D.tensorHom (D.id (pushAlg F A).carrier) (D.tensorHom (D.id (pushAlg F A).carrier) e.hom))
              (D.assoc (pushAlg F A).carrier (pushAlg F A).carrier (F.mapObj Y))) := by rw [D.comp_assoc M_an.act, ← D.comp_assoc]
        _ = D.comp (D.comp (D.comp M_an.act (D.tensorHom (D.id (pushAlg F A).carrier) M_an.act))
              (D.assoc (pushAlg F A).carrier (pushAlg F A).carrier M_an.carrier))
            (D.tensorHom (D.tensorHom (D.id (pushAlg F A).carrier) (D.id (pushAlg F A).carrier)) e.hom) := by rw [h3, D.comp_assoc]
    have hEq' : D.comp e.hom (D.comp (F.mapHom (C.comp act (C.tensorHom A.mul (C.id Y)))) α) =
        D.comp e.hom (D.comp (F.mapHom (C.comp (C.comp act (C.tensorHom (C.id A.carrier) act)) (C.assoc A.carrier A.carrier Y))) α) := by
      rw [hL, hR, M_an.act_assoc]; rfl
    have hEq2 := congrArg (fun t => D.comp (D.comp e.inv t) αInv) hEq'
    simp only [D.comp_assoc e.inv e.hom, e.inv_hom, D.id_comp, ← D.comp_assoc _ α αInv, hα, D.comp_id] at hEq2
    exact hEq2
  have hone_act : C.comp act (C.tensorHom A.one (C.id Y)) = C.leftUnitor Y := by
    apply hFaith
    let β := D.comp (F.mu C.unitObj Y) (D.tensorHom F.eps (D.id (F.mapObj Y)))
    let βInv := D.comp (D.tensorHom F.epsInv (D.id (F.mapObj Y))) (F.muInv C.unitObj Y)
    have hβ : D.comp β βInv = D.id (F.mapObj (C.tensorObj C.unitObj Y)) := by
      simp only [β, βInv, ← D.comp_assoc]
      rw [D.comp_assoc (D.tensorHom F.eps (D.id (F.mapObj Y))), ← D.tensor_comp,
          F.eps_inv, D.id_comp, D.tensor_id, D.id_comp, F.mu_inv]
    have hL : D.comp e.hom (D.comp (F.mapHom (C.comp act (C.tensorHom A.one (C.id Y)))) β) =
        D.comp (D.leftUnitor M_an.carrier) (D.tensorHom (D.id D.unitObj) e.hom) := by
      have h1 : D.comp (F.mapHom (C.comp act (C.tensorHom A.one (C.id Y)))) β =
          D.comp (D.comp (F.mapHom act) (F.mu A.carrier Y))
            (D.tensorHom (pushAlg F A).one (D.id (F.mapObj Y))) := by
        simp only [β, pushAlg, F.map_comp, ← D.comp_assoc]
        rw [D.comp_assoc (F.mapHom (C.tensorHom A.one (C.id Y))), ← F.mu_nat, F.map_id,
            ← D.comp_assoc, ← D.tensor_comp, D.id_comp, D.comp_assoc]
      have h2 : D.comp (D.tensorHom (D.id (pushAlg F A).carrier) e.hom) (D.tensorHom (pushAlg F A).one (D.id (F.mapObj Y))) =
          D.comp (D.tensorHom (pushAlg F A).one (D.id M_an.carrier)) (D.tensorHom (D.id D.unitObj) e.hom) := by
        rw [← D.tensor_comp, ← D.tensor_comp, D.id_comp, D.comp_id, D.comp_id, D.id_comp]
      rw [h1, D.comp_assoc, he_act, ← D.comp_assoc]
      exact (congrArg (D.comp M_an.act) h2).trans ((D.comp_assoc _ _ _).trans
        (congrArg (fun t => D.comp t (D.tensorHom (D.id D.unitObj) e.hom)) M_an.one_act))
    have hR : D.comp e.hom (D.comp (F.mapHom (C.leftUnitor Y)) β) =
        D.comp (D.leftUnitor M_an.carrier) (D.tensorHom (D.id D.unitObj) e.hom) := by
      rw [F.mu_leftUnitor, D.leftUnitor_nat]
    have hEq' : D.comp e.hom (D.comp (F.mapHom (C.comp act (C.tensorHom A.one (C.id Y)))) β) =
        D.comp e.hom (D.comp (F.mapHom (C.leftUnitor Y)) β) := hL.trans hR.symm
    have hEq2 := congrArg (fun t => D.comp (D.comp e.inv t) βInv) hEq'
    simp only [D.comp_assoc e.inv e.hom, e.inv_hom, D.id_comp, ← D.comp_assoc _ β βInv, hβ, D.comp_id] at hEq2
    exact hEq2
  refine ⟨⟨Y, act, hact_assoc, hone_act⟩, ⟨⟨e, he_act⟩⟩⟩

/-! ## Part 3: Full faithfulness and equivalence on module categories -/

private lemma full_faithful_modules (C D : MonoidalCat) (F : StrongMonoidalFunctor C D)
    (hEq : IsEquiv F.toCatFunctor) (A : AlgObj C) :
    IsEquiv (pushModFunctor F A) := by
  obtain ⟨hFull, hFaith, hEss⟩ := hEq
  refine ⟨?_, ?_, ?_⟩
  · -- IsFull
    intro M N ψ
    obtain ⟨f, hf⟩ := hFull ψ.hom
    have hf_act : C.comp f M.act = C.comp N.act (C.tensorHom (C.id A.carrier) f) := by
      apply hFaith
      have h1 : D.comp (F.mapHom (C.comp f M.act)) (F.mu A.carrier M.carrier) =
          D.comp (F.mapHom (C.comp N.act (C.tensorHom (C.id A.carrier) f))) (F.mu A.carrier M.carrier) := by
        have hψ : D.comp ψ.hom (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier)) =
            D.comp (D.comp (F.mapHom N.act) (F.mu A.carrier N.carrier)) (D.tensorHom (D.id (F.mapObj A.carrier)) ψ.hom) :=
          ψ.hom_act
        have hmu : D.comp (F.mu A.carrier N.carrier) (D.tensorHom (D.id (F.mapObj A.carrier)) ψ.hom) =
            D.comp (F.mapHom (C.tensorHom (C.id A.carrier) f)) (F.mu A.carrier M.carrier) := by
          have h0 := F.mu_nat (C.id A.carrier) f
          rw [F.map_id, hf] at h0
          exact h0
        have s1 : D.comp (F.mapHom (C.comp f M.act)) (F.mu A.carrier M.carrier) =
            D.comp ψ.hom (D.comp (F.mapHom M.act) (F.mu A.carrier M.carrier)) := by
          rw [F.map_comp, ← D.comp_assoc, hf]; rfl
        have s2 : D.comp (D.comp (F.mapHom N.act) (F.mu A.carrier N.carrier)) (D.tensorHom (D.id (F.mapObj A.carrier)) ψ.hom) =
            D.comp (F.mapHom (C.comp N.act (C.tensorHom (C.id A.carrier) f))) (F.mu A.carrier M.carrier) :=
          (D.comp_assoc _ _ _).symm.trans
            ((congrArg (D.comp (F.mapHom N.act)) hmu).trans
              ((D.comp_assoc _ _ _).trans
                (congrArg (fun t => D.comp t (F.mu A.carrier M.carrier)) (F.map_comp N.act (C.tensorHom (C.id A.carrier) f)).symm)))
        exact s1.trans (hψ.trans s2)
      have h2 := congrArg (fun t => D.comp t (F.muInv A.carrier M.carrier)) h1
      simp only [← D.comp_assoc, F.mu_inv, D.comp_id] at h2
      exact h2
    exact ⟨⟨f, hf_act⟩, modHom_ext hf⟩
  · -- IsFaithful
    intro M N φ₁ φ₂ h
    exact modHom_ext (hFaith φ₁.hom φ₂.hom (congrArg ModHom.hom h))
  · -- IsEssSurj
    intro M_an
    obtain ⟨M_alg, ⟨e⟩⟩ := algebraize_module C D F ⟨hFull, hFaith, hEss⟩ A M_an
    have hinv_act : D.comp e.iso.inv M_an.act =
        D.comp (pushMod F A M_alg).act (D.tensorHom (D.id (pushAlg F A).carrier) e.iso.inv) := by
      have h1 := congrArg (fun t => D.comp e.iso.inv (D.comp t (D.tensorHom (D.id (pushAlg F A).carrier) e.iso.inv))) e.hom_act
      rw [D.comp_assoc, D.comp_assoc e.iso.inv e.iso.hom, e.iso.inv_hom, D.id_comp] at h1
      rw [← D.comp_assoc M_an.act, ← D.tensor_comp, D.id_comp, e.iso.hom_inv, D.tensor_id, D.comp_id] at h1
      exact h1.symm
    exact ⟨M_alg, ⟨{
      hom := ⟨e.iso.hom, e.hom_act⟩
      inv := ⟨e.iso.inv, hinv_act⟩
      hom_inv := modHom_ext e.iso.hom_inv
      inv_hom := modHom_ext e.iso.inv_hom
    }⟩⟩

/-! ## Part 4: Full GAGA Transfer via Finite Cover -/

private def catIsoRefl {C : Cat} (X : C.Obj) : CatIso C X X :=
  ⟨C.id X, C.id X, C.id_comp _, C.id_comp _⟩

private def catIsoSymm {C : Cat} {X Y : C.Obj} (e : CatIso C X Y) : CatIso C Y X :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

private def catIsoTrans {C : Cat} {X Y Z : C.Obj} (e₁ : CatIso C X Y) (e₂ : CatIso C Y Z) : CatIso C X Z :=
  ⟨C.comp e₂.hom e₁.hom, C.comp e₁.inv e₂.inv,
    by rw [← C.comp_assoc, C.comp_assoc e₁.hom, e₁.hom_inv, C.id_comp, e₂.hom_inv],
    by rw [← C.comp_assoc, C.comp_assoc e₂.inv, e₂.inv_hom, C.id_comp, e₁.inv_hom]⟩

private lemma isEquiv_comp {C D E : Cat} {F : CatFunctor C D} {G : CatFunctor D E}
    (hF : IsEquiv F) (hG : IsEquiv G) : IsEquiv (compFunctor G F) := by
  obtain ⟨hFf, hFfa, hFe⟩ := hF
  obtain ⟨hGf, hGfa, hGe⟩ := hG
  refine ⟨?_, ?_, ?_⟩
  · intro X Y g
    obtain ⟨f₁, hf₁⟩ := hGf g
    obtain ⟨f₂, hf₂⟩ := hFf f₁
    exact ⟨f₂, by dsimp [compFunctor]; rw [hf₂, hf₁]⟩
  · intro X Y f₁ f₂ h
    exact hFfa _ _ (hGfa _ _ h)
  · intro Z
    obtain ⟨Y, ⟨e₁⟩⟩ := hGe Z
    obtain ⟨X, ⟨e₂⟩⟩ := hFe Y
    let e₂' : CatIso E (G.mapObj (F.mapObj X)) (G.mapObj Y) :=
      ⟨G.mapHom e₂.hom, G.mapHom e₂.inv,
        (G.map_comp e₂.hom e₂.inv).symm.trans ((congrArg G.mapHom e₂.hom_inv).trans (G.map_id Y)),
        (G.map_comp e₂.inv e₂.hom).symm.trans ((congrArg G.mapHom e₂.inv_hom).trans (G.map_id (F.mapObj X)))⟩
    exact ⟨X, ⟨catIsoTrans e₂' e₁⟩⟩

private lemma gaga_via_finite_cover (S : FiniteCoverGAGASystem) : IsEquiv S.curveAnFun := by
  have hModEq : IsEquiv (pushModFunctor S.baseAnFun S.algStruct) :=
    full_faithful_modules S.baseAlg S.baseAn S.baseAnFun S.baseEquiv S.algStruct
  have hRHS : IsEquiv (compFunctor (pushModFunctor S.baseAnFun S.algStruct) S.pushAlgFun) :=
    isEquiv_comp S.pushAlgEquiv hModEq
  obtain ⟨hRf, hRfa, hRe⟩ := hRHS
  obtain ⟨hPf, hPfa, hPe⟩ := S.pushAnEquiv
  let α := S.commIso
  refine ⟨?_, ?_, ?_⟩
  · -- IsFull S.curveAnFun
    intro X Y g
    let M := modCat S.baseAn (pushAlg S.baseAnFun S.algStruct)
    let αX : CatIso M (S.pushAnFun.mapObj (S.curveAnFun.mapObj X)) ((pushModFunctor S.baseAnFun S.algStruct).mapObj (S.pushAlgFun.mapObj X)) := α.app X
    let αY : CatIso M (S.pushAnFun.mapObj (S.curveAnFun.mapObj Y)) ((pushModFunctor S.baseAnFun S.algStruct).mapObj (S.pushAlgFun.mapObj Y)) := α.app Y
    let g' := M.comp αY.hom (M.comp (S.pushAnFun.mapHom g) αX.inv)
    obtain ⟨f, hf⟩ := hRf g'
    have hf' : (pushModFunctor S.baseAnFun S.algStruct).mapHom (S.pushAlgFun.mapHom f) = g' := hf
    refine ⟨f, hPfa _ _ ?_⟩
    have hnat : M.comp αY.hom (S.pushAnFun.mapHom (S.curveAnFun.mapHom f)) =
        M.comp ((pushModFunctor S.baseAnFun S.algStruct).mapHom (S.pushAlgFun.mapHom f)) αX.hom := α.naturality f
    have h1 : M.comp αY.hom (S.pushAnFun.mapHom (S.curveAnFun.mapHom f)) =
        M.comp αY.hom (S.pushAnFun.mapHom g) := by
      rw [hnat, hf']
      dsimp only [g']
      rw [← M.comp_assoc, ← M.comp_assoc, αX.inv_hom, M.comp_id]
    have h2 := congrArg (M.comp αY.inv) h1
    rw [M.comp_assoc, M.comp_assoc, αY.inv_hom, M.id_comp, M.id_comp] at h2
    exact h2
  · -- IsFaithful S.curveAnFun
    intro X Y f₁ f₂ h
    apply hRfa
    let M := modCat S.baseAn (pushAlg S.baseAnFun S.algStruct)
    let αX : CatIso M (S.pushAnFun.mapObj (S.curveAnFun.mapObj X)) ((pushModFunctor S.baseAnFun S.algStruct).mapObj (S.pushAlgFun.mapObj X)) := α.app X
    let αY : CatIso M (S.pushAnFun.mapObj (S.curveAnFun.mapObj Y)) ((pushModFunctor S.baseAnFun S.algStruct).mapObj (S.pushAlgFun.mapObj Y)) := α.app Y
    have h1 : M.comp αY.hom (S.pushAnFun.mapHom (S.curveAnFun.mapHom f₁)) =
        M.comp ((pushModFunctor S.baseAnFun S.algStruct).mapHom (S.pushAlgFun.mapHom f₁)) αX.hom := α.naturality f₁
    have h2 : M.comp αY.hom (S.pushAnFun.mapHom (S.curveAnFun.mapHom f₂)) =
        M.comp ((pushModFunctor S.baseAnFun S.algStruct).mapHom (S.pushAlgFun.mapHom f₂)) αX.hom := α.naturality f₂
    rw [h] at h1
    have h3 := congrArg (fun t => M.comp t αX.inv) (h1.symm.trans h2)
    rw [← M.comp_assoc, ← M.comp_assoc, αX.hom_inv, M.comp_id, M.comp_id] at h3
    exact h3
  · -- IsEssSurj S.curveAnFun
    intro Y
    obtain ⟨X, ⟨e⟩⟩ := hRe (S.pushAnFun.mapObj Y)
    let M := modCat S.baseAn (pushAlg S.baseAnFun S.algStruct)
    let isoM : CatIso M (S.pushAnFun.mapObj (S.curveAnFun.mapObj X)) (S.pushAnFun.mapObj Y) :=
      catIsoTrans (α.app X) e
    obtain ⟨u, hu⟩ := hPf isoM.hom
    obtain ⟨v, hv⟩ := hPf isoM.inv
    have huv : S.curveAn.comp u v = S.curveAn.id Y :=
      hPfa _ _ (by rw [S.pushAnFun.map_comp, hu, hv, isoM.hom_inv, S.pushAnFun.map_id])
    have hvu : S.curveAn.comp v u = S.curveAn.id (S.curveAnFun.mapObj X) :=
      hPfa _ _ (by rw [S.pushAnFun.map_comp, hv, hu, isoM.inv_hom, S.pushAnFun.map_id])
    exact ⟨X, ⟨⟨u, v, huv, hvu⟩⟩⟩

/-! ## Part 5: Concrete Birkhoff–Grothendieck & Elliptic Witness -/

private lemma part5 :
    (∀ (d : Int), d < 0 → ∀ p : HomogPoly d, p = hzero d) ∧
    (hmul ellipticFactorL ellipticFactorR = ellipticQuartic ∧
     hmul ellipticFactorR ellipticFactorL = ellipticQuartic) ∧
    (∀ (a : HomogPoly 0) (b : HomogPoly 0),
      hmul (hmul ellipticFactorR ellipticFactorL) a = hmul ellipticQuartic a ∧
      hmul (hmul ellipticFactorL ellipticFactorR) b = hmul ellipticQuartic b) ∧
    (∀ k : Int, (0 : Int) + (-1) ≠ k + (k - 2)) ∧
    (∀ φ : EllipticBundleEnd, IsEllipticAlgLinear φ → φ.u = 0 ∧ φ.v = 0 ∧ φ.c = φ.d) := by
  have hLR : hmul ellipticFactorL ellipticFactorR = ellipticQuartic := by
    apply homogPoly_ext; intro k
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | k + 5 =>
      rw [(hmul ellipticFactorL ellipticFactorR).vanish (k + 5) (by omega),
          ellipticQuartic.vanish (k + 5) (by omega)]
  have hRL : hmul ellipticFactorR ellipticFactorL = ellipticQuartic := by
    apply homogPoly_ext; intro k
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | 4 => rfl
    | k + 5 =>
      rw [(hmul ellipticFactorR ellipticFactorL).vanish (k + 5) (by omega),
          ellipticQuartic.vanish (k + 5) (by omega)]
  refine ⟨?_, ⟨hLR, hRL⟩, ?_, ?_, ?_⟩
  · intro d hd p
    exact homogPoly_ext fun k => p.vanish k (by omega)
  · intro a b
    exact ⟨congrArg (fun t => hmul t a) hRL, congrArg (fun t => hmul t b) hLR⟩
  · intro k; omega
  · intro φ ⟨h1, _, h3, _⟩
    have hu : (hmul (linearForm φ.u φ.v) ellipticFactorL).coeff 0 = (hzero (1 + 1)).coeff 0 :=
      congrArg (fun p => p.coeff 0) h1
    have hv : (hmul (linearForm φ.u φ.v) ellipticFactorL).coeff 1 = (hzero (1 + 1)).coeff 1 :=
      congrArg (fun p => p.coeff 1) h1
    have hcd : (hmul (constPoly φ.d) ellipticFactorL).coeff 0 = (hmul ellipticFactorL (constPoly φ.c)).coeff 0 :=
      congrArg (fun p => p.coeff 0) h3
    change 0 + φ.u * 1 = 0 at hu
    change 0 + φ.u * 0 + φ.v * 1 = 0 at hv
    change 0 + φ.d * 1 = 0 + 1 * φ.c at hcd
    omega

end OMA.S_mo_365588

theorem OMA.solution : type_of% @OMA.S_mo_365588.main :=
  ⟨OMA.S_mo_365588.algebraize_algebra,
   OMA.S_mo_365588.algebraize_module,
   OMA.S_mo_365588.full_faithful_modules,
   OMA.S_mo_365588.gaga_via_finite_cover,
   OMA.S_mo_365588.part5⟩
