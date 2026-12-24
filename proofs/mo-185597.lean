import OMAStatements.S_mo_185597

namespace OMA.Mo185597

open Module OMA.S_mo_185597

variable {k G V : Type} [Field k] [CharP k 2] [Group G]
  [AddCommGroup V] [Module k V]

omit [CharP k 2] in
private theorem act_mul (ρ : Representation k G V) (g h : G) (v : V) :
    ρ (g * h) v = ρ g (ρ h v) := by rw [map_mul]; rfl

omit [CharP k 2] in
private theorem fixed_pow (ρ : Representation k G V) {g : G} {v : V}
    (h : ρ g v = v) (i : ℕ) : ρ (g ^ i) v = v := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, act_mul, h, ih]

private theorem double_zero (k : Type) [Field k] [CharP k 2] [Module k V] (v : V) :
    v + v = 0 := by
  rw [← two_smul k, CharTwo.two_eq_zero, zero_smul]

private theorem step_fixed (ρ : Representation k G V) {g : G} {v : V}
    (hv : v ≠ 0) (h : ρ (g ^ 2) v = v) :
    ∃ w : V, w ≠ 0 ∧ ρ g w = w ∧ (w = v ∨ w = ρ g v + v) := by
  by_cases he : ρ g v = v
  · exact ⟨v, hv, he, Or.inl rfl⟩
  refine ⟨ρ g v + v, ?_, ?_, Or.inr rfl⟩
  · intro hz
    apply he
    have hh := double_zero k v
    calc
      ρ g v = (ρ g v + v) + v := by rw [add_assoc, hh, add_zero]
      _ = v := by rw [hz, zero_add]
  · rw [map_add, ← act_mul, ← pow_two, h, add_comm]

private theorem common_fixed (ρ : Representation k G V) {r s : G} {m : ℕ}
    (hr : r ^ 4 = 1) (hs : s ^ 2 = r ^ m) (hrs : r * s = s * r ^ 3)
    (gen : ∀ g : G, ∃ i : Fin 4, g = r ^ (i : ℕ) ∨ g = s * r ^ (i : ℕ))
    {v : V} (hv : v ≠ 0) :
    ∃ w : V, w ≠ 0 ∧ ∀ g, ρ g w = w := by
  have h4 : ρ ((r ^ 2) ^ 2) v = v := by
    rw [← pow_mul]
    change ρ (r ^ 4) v = v
    rw [hr, map_one]
    rfl
  obtain ⟨u, hu, hu', _⟩ := step_fixed ρ hv h4
  obtain ⟨t, ht, ht', _⟩ := step_fixed ρ hu hu'
  have ht2 : ρ (s ^ 2) t = t := by rw [hs, fixed_pow ρ ht']
  have hst : ρ r (ρ s t) = ρ s t := by
    rw [← act_mul, hrs, act_mul, fixed_pow ρ ht']
  obtain ⟨w, hw, hws, he⟩ := step_fixed ρ ht ht2
  have hwr : ρ r w = w := by
    rcases he with rfl | rfl
    · exact ht'
    · rw [map_add, hst, ht']
  refine ⟨w, hw, fun g => ?_⟩
  obtain ⟨i, rfl | rfl⟩ := gen g
  · exact fixed_pow ρ hwr i
  · rw [act_mul, fixed_pow ρ hwr, hws]

private theorem triangular (r s : G) (m : ℕ)
    (hr : r ^ 4 = 1) (hs : s ^ 2 = r ^ m) (hrs : r * s = s * r ^ 3)
    (gen : ∀ g : G, ∃ i : Fin 4, g = r ^ (i : ℕ) ∨ g = s * r ^ (i : ℕ)) :
    UnitriangularForm k G := by
  classical
  have aux (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : Representation k G V), finrank k V = n →
      ∃ b : Basis (Fin (finrank k V)) k V,
        ∀ g, Unitriangular (LinearMap.toMatrix b b (ρ g)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ _ ρ hn
      by_cases hz : n = 0
      · refine ⟨Module.finBasis k V, fun g => ⟨?_, ?_⟩⟩
        · intro i
          have := i.isLt
          omega
        · intro i
          have := i.isLt
          omega
      obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := k) (M := V)).mp
        (by omega)
      obtain ⟨w, hw, hfix⟩ := common_fixed ρ hr hs hrs gen hv
      let P : Submodule k V := k ∙ w
      have hp : finrank k P = 1 := finrank_span_singleton hw
      have hP (g : G) (x : V) (hx : x ∈ P) : ρ g x = x := by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [map_smul, hfix]
      have hInv (g : G) : P ≤ P.comap (ρ g) := fun x hx => by
        change ρ g x ∈ P
        rwa [hP g x hx]
      let τ := ρ.quotient P hInv
      have hdim := P.finrank_quotient_add_finrank
      have hlt : finrank k (V ⧸ P) < n := by omega
      obtain ⟨bQ, hbQ⟩ := ih _ hlt _ τ rfl
      let bP : Basis (Fin 1) k P :=
        FiniteDimensional.basisSingleton (Fin 1) hp ⟨w, Submodule.mem_span_singleton_self w⟩
          (by intro h; exact hw (congrArg Subtype.val h))
      let b := bP.sumQuot bQ
      have hQ (g : G) (x : V) : P.mkQ (ρ g x) = τ g (P.mkQ x) := rfl
      have hb (j : Fin (finrank k (V ⧸ P))) :
          P.mkQ (b (Sum.inr j)) = bQ j := by
        exact Basis.sumQuot_inr bP bQ j
      have ha (j : Fin 1) : b (Sum.inl j) = (bP j : V) :=
        Basis.sumQuot_inl bP bQ j
      have hrepr (x : V) (i : Fin (finrank k (V ⧸ P))) :
          b.repr x (Sum.inr i) = bQ.repr (P.mkQ x) i := by
        have h : b.coord (Sum.inr i) = (bQ.coord i).comp P.mkQ := by
          apply b.ext
          intro j
          cases j with
          | inl j =>
            have hj : P.mkQ (b (Sum.inl j)) = 0 := by
              rw [ha, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              exact (bP j).property
            simp [Basis.coord_apply, Basis.repr_self, hj]
          | inr j => simp [Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, hb]
        exact LinearMap.congr_fun h x
      let e : Fin 1 ⊕ Fin (finrank k (V ⧸ P)) ≃ Fin (finrank k V) :=
        finSumFinEquiv.trans (finCongr (by omega))
      have el (i : Fin 1) : (e (Sum.inl i)).val = 0 := by
        have := i.isLt
        change i.val = 0
        omega
      have er (i : Fin (finrank k (V ⧸ P))) : (e (Sum.inr i)).val = 1 + i.val := rfl
      refine ⟨b.reindex e, fun g => ⟨?_, ?_⟩⟩
      · intro i
        obtain ⟨i, rfl⟩ := e.surjective i
        simp only [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
          Equiv.symm_apply_apply]
        cases i with
        | inl i =>
          have hf : ρ g (b (Sum.inl i)) = b (Sum.inl i) := by
            rw [ha]; exact hP g _ (bP i).property
          rw [hf]
          simp
        | inr i =>
          rw [hrepr, hQ, hb]
          simpa only [LinearMap.toMatrix_apply] using (hbQ g).1 i
      · intro i j hij
        obtain ⟨i, rfl⟩ := e.surjective i
        obtain ⟨j, rfl⟩ := e.surjective j
        simp only [LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply,
          Equiv.symm_apply_apply]
        change (e j).val < (e i).val at hij
        cases i with
        | inl i => rw [el] at hij; omega
        | inr i =>
          rw [hrepr, hQ]
          cases j with
          | inl j =>
            have hj : P.mkQ (b (Sum.inl j)) = 0 := by
              rw [ha, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
              exact (bP j).property
            simp [hj]
          | inr j =>
            rw [hb]
            rw [← LinearMap.toMatrix_apply]
            apply (hbQ g).2
            rw [er, er] at hij
            change j.val < i.val
            omega
  intro V _ _ _ ρ
  exact aux _ V ρ rfl

section Matrices

variable {k G : Type} [Field k] [Group G]

private abbrev matEquiv :
    Module.End k (Fin 2 → k) ≃ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  LinearMap.toMatrixAlgEquiv'

private def matrices (ρ : Representation k G (Fin 2 → k)) :
    G →* Matrix (Fin 2) (Fin 2) k :=
  matEquiv.toMonoidHom.comp ρ

private theorem shear_zero : shear (0 : k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear]

private theorem shear_mul (a b : k) : shear a * shear b = shear (a + b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private theorem unitriangular_shear {A : Matrix (Fin 2) (Fin 2) k}
    (h : Unitriangular A) : A = shear (A 0 1) := by
  have haz := h.2 1 0 (by decide)
  have h0 := h.1 0
  have h1 := h.1 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear, haz, h0, h1]

private theorem normal_exists (ht : UnitriangularForm k G)
    (ρ : Representation k G (Fin 2 → k)) (r s : G) :
    ∃ (a b : k) (σ : Representation k G (Fin 2 → k)),
      HasDimTwoForm σ r s a b ∧ Isomorphic ρ σ := by
  classical
  have hdim : finrank k (Fin 2 → k) = 2 := by simp [Module.finrank_fintype_fun_eq_card]
  obtain ⟨b, hb⟩ := ht (Fin 2 → k) ρ
  let c := b.reindex (finCongr hdim)
  let e := c.equivFun
  let σ : Representation k G (Fin 2 → k) := e.conjRingEquiv.toMonoidHom.comp ρ
  have hm (g : G) : LinearMap.toMatrix' (σ g) = LinearMap.toMatrix c c (ρ g) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, LinearMap.toMatrix_apply]
    change e (ρ g (e.symm (Pi.single j 1))) i = _
    have hj : e.symm (Pi.single j 1) = c j := by
      apply e.injective
      rw [e.apply_symm_apply]
      funext l
      simp [e, Pi.single_apply, eq_comm]
    rw [hj]
    exact congrFun (c.equivFun_apply _) i
  have hu (g : G) : Unitriangular (LinearMap.toMatrix' (σ g)) := by
    rw [hm]
    constructor
    · intro i
      simpa only [c, LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply]
        using (hb g).1 ((finCongr hdim).symm i)
    · intro i j hij
      have hlt : (finCongr hdim).symm j < (finCongr hdim).symm i := hij
      simpa only [c, LinearMap.toMatrix_apply, Basis.reindex_apply, Basis.repr_reindex_apply]
        using (hb g).2 _ _ hlt
  refine ⟨LinearMap.toMatrix' (σ r) 0 1, LinearMap.toMatrix' (σ s) 0 1, σ,
    ⟨unitriangular_shear (hu r), unitriangular_shear (hu s)⟩, e, ?_⟩
  intro g v
  change e (ρ g v) = e (ρ g (e.symm (e v)))
  rw [e.symm_apply_apply]

private theorem all_parameters [CharP k 2] (r s : G)
    (p : G →* Multiplicative (ZMod 2 × ZMod 2))
    (hr : (p r).toAdd = (1, 0)) (hs : (p s).toAdd = (0, 1)) (a b : k) :
    ∃ ρ : Representation k G (Fin 2 → k), HasDimTwoForm ρ r s a b := by
  let z := ZMod.castHom (dvd_refl 2) k
  let f (g : G) := z (p g).toAdd.1 * a + z (p g).toAdd.2 * b
  let R : G →* Matrix (Fin 2) (Fin 2) k :=
    { toFun := fun g => shear (f g)
      map_one' := by
        have h : f 1 = 0 := by simp [f]
        rw [h, shear_zero]
      map_mul' := by
        intro g h
        rw [shear_mul]
        congr 1
        have hh : (p (g * h)).toAdd = (p g).toAdd + (p h).toAdd := by
          rw [map_mul]
          rfl
        simp only [f, hh, Prod.fst_add, Prod.snd_add, map_add]
        ring }
  let ρ := matEquiv.symm.toMonoidHom.comp R
  refine ⟨ρ, ?_, ?_⟩
  · change matEquiv (matEquiv.symm (R r)) = _
    rw [AlgEquiv.apply_symm_apply]
    change shear (f r) = _
    simp [f, hr]
  · change matEquiv (matEquiv.symm (R s)) = _
    rw [AlgEquiv.apply_symm_apply]
    change shear (f s) = _
    simp [f, hs]

private theorem shear_relation {C : Matrix (Fin 2) (Fin 2) k} {a b : k}
    (h : C * shear a = shear b * C) :
    C 1 0 * a = 0 ∧ C 0 0 * a = b * C 1 1 := by
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 1 1) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 1) h
  simp [shear, Matrix.mul_apply, Fin.sum_univ_two] at h11 h01
  exact ⟨mul_eq_zero.mpr h11, by linear_combination h01⟩

private theorem shear_central_idempotent {C : Matrix (Fin 2) (Fin 2) k} {a : k}
    (ha : a ≠ 0) (h : C * shear a = shear a * C) (hi : C * C = C) :
    C = 0 ∨ C = 1 := by
  obtain ⟨hz, hd⟩ := shear_relation h
  have h10 : C 1 0 = 0 := (mul_eq_zero.mp hz).resolve_right ha
  have he : C 0 0 = C 1 1 := mul_right_cancel₀ ha (hd.trans (mul_comm _ _))
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) hi
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 1) hi
  simp [Matrix.mul_apply, Fin.sum_univ_two, h10, ← he] at h00 h01
  have hf : C 0 0 * (C 0 0 - 1) = 0 := by linear_combination h00
  rcases mul_eq_zero.mp hf with h0 | h1
  · have h01' : C 0 1 = 0 := by simpa [h0] using h01.symm
    left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h0, h10, h01', ← he]
  · have h1' := sub_eq_zero.mp h1
    have h01' : C 0 1 = 0 := by simpa [h1'] using h01
    right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h1', h10, h01', ← he]

private theorem intertwine_all {R S : G →* Matrix (Fin 2) (Fin 2) k} {r s : G}
    (gen : ∀ g : G, ∃ i : Fin 4, g = r ^ (i : ℕ) ∨ g = s * r ^ (i : ℕ))
    {C : Matrix (Fin 2) (Fin 2) k}
    (hr : C * R r = S r * C) (hs : C * R s = S s * C) :
    ∀ g, C * R g = S g * C := by
  have hp (i : ℕ) : C * R (r ^ i) = S (r ^ i) * C := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, map_mul, map_mul, ← mul_assoc, ih, mul_assoc, hr, ← mul_assoc]
  intro g
  obtain ⟨i, rfl | rfl⟩ := gen g
  · exact hp i
  · rw [map_mul, map_mul, ← mul_assoc, hs, mul_assoc, hp, ← mul_assoc]

private theorem indecomp_iff {r s : G}
    (gen : ∀ g : G, ∃ i : Fin 4, g = r ^ (i : ℕ) ∨ g = s * r ^ (i : ℕ))
    {ρ : Representation k G (Fin 2 → k)} {a b : k}
    (h : HasDimTwoForm ρ r s a b) : Indecomposable ρ ↔ a ≠ 0 ∨ b ≠ 0 := by
  have hr : matrices ρ r = shear a := h.1
  have hs : matrices ρ s = shear b := h.2
  constructor
  · intro hind
    by_contra! hz
    let C : Matrix (Fin 2) (Fin 2) k := !![1, 0; 0, 0]
    let E := matEquiv.symm C
    have hE : E * E = E := by
      apply matEquiv.injective
      rw [map_mul]
      change matEquiv (matEquiv.symm C) * matEquiv (matEquiv.symm C) = matEquiv (matEquiv.symm C)
      simp only [AlgEquiv.apply_symm_apply]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : ∀ g, C * matrices ρ g = matrices ρ g * C := by
      apply intertwine_all gen
      · simp [hr, hz.1, shear_zero]
      · simp [hs, hz.2, shear_zero]
    have hcomm (g : G) : Commute E (ρ g) := by
      apply matEquiv.injective
      rw [map_mul, map_mul]
      change matEquiv (matEquiv.symm C) * matrices ρ g =
        matrices ρ g * matEquiv (matEquiv.symm C)
      simpa only [AlgEquiv.apply_symm_apply] using hc g
    rcases hind E hE hcomm with h0 | h1
    · have hh : C = 0 := by simpa [E] using congrArg (matEquiv (k := k)) h0
      have hh' := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 0) hh
      simp [C] at hh'
    · have hh : C = 1 := by simpa [E] using congrArg (matEquiv (k := k)) h1
      have hh' := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 1 1) hh
      simp [C] at hh'
  · intro hn E hE hc
    let C := matEquiv E
    have hi : C * C = C := by simpa only [map_mul] using congrArg (matEquiv (k := k)) hE
    have hm (g : G) : C * matrices ρ g = matrices ρ g * C := by
      exact (hc g).map (matEquiv (k := k)).toMonoidHom
    have hz : C = 0 ∨ C = 1 := by
      rcases hn with ha | hb
      · exact shear_central_idempotent ha (hr ▸ hm r) hi
      · exact shear_central_idempotent hb (hs ▸ hm s) hi
    rcases hz with h0 | h1
    · exact Or.inl (matEquiv.injective (by simpa only [map_zero] using h0))
    · exact Or.inr (matEquiv.injective (by simpa only [map_one] using h1))

private theorem iso_iff {r s : G}
    (gen : ∀ g : G, ∃ i : Fin 4, g = r ^ (i : ℕ) ∨ g = s * r ^ (i : ℕ))
    {ρ σ : Representation k G (Fin 2 → k)} {a b a' b' : k}
    (hρ : HasDimTwoForm ρ r s a b) (hσ : HasDimTwoForm σ r s a' b') :
    Isomorphic ρ σ ↔ ∃ c : k, c ≠ 0 ∧ a' = c * a ∧ b' = c * b := by
  classical
  have hr : matrices ρ r = shear a := hρ.1
  have hs : matrices ρ s = shear b := hρ.2
  have hr' : matrices σ r = shear a' := hσ.1
  have hs' : matrices σ s = shear b' := hσ.2
  constructor
  · rintro ⟨f, hf⟩
    let C := matEquiv (f : Module.End k (Fin 2 → k))
    have hC : IsUnit C :=
      (LinearMap.isUnit_toMatrix'_iff).2
        ⟨LinearMap.GeneralLinearGroup.ofLinearEquiv f, rfl⟩
    have hc (g : G) : C * matrices ρ g = matrices σ g * C := by
      have hh : (f : Module.End k (Fin 2 → k)) * ρ g =
          σ g * (f : Module.End k (Fin 2 → k)) := by
        ext v
        exact congrFun (hf g _) _
      simpa [C, matrices, map_mul] using congrArg (matEquiv (k := k)) hh
    obtain ⟨hza, ha⟩ := shear_relation (hr ▸ hr' ▸ hc r)
    obtain ⟨hzb, hb⟩ := shear_relation (hs ▸ hs' ▸ hc s)
    by_cases hz : a = 0 ∧ b = 0
    · have hzero (x y : k) (h : C * shear x = shear y * C) (hx : x = 0) :
          y = 0 := by
        have h' : (1 : Matrix (Fin 2) (Fin 2) k) = shear y := by
          apply hC.mul_left_inj.mp
          simpa [hx, shear_zero] using h
        have he := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M 0 1) h'
        simpa [shear] using he.symm
      exact ⟨1, one_ne_zero, by rw [hz.1, mul_zero]; exact hzero a a' (hr ▸ hr' ▸ hc r) hz.1,
        by rw [hz.2, mul_zero]; exact hzero b b' (hs ▸ hs' ▸ hc s) hz.2⟩
    · have h10 : C 1 0 = 0 := by
        by_contra hn
        exact hz ⟨(mul_eq_zero.mp hza).resolve_left hn, (mul_eq_zero.mp hzb).resolve_left hn⟩
      have hdet := ((Matrix.isUnit_iff_isUnit_det C).mp hC).ne_zero
      rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
      have hn0 : C 0 0 ≠ 0 := left_ne_zero_of_mul hdet
      have hn1 : C 1 1 ≠ 0 := right_ne_zero_of_mul hdet
      refine ⟨C 0 0 / C 1 1, div_ne_zero hn0 hn1, ?_, ?_⟩
      · rw [div_mul_eq_mul_div, eq_div_iff hn1]
        exact ha.symm
      · rw [div_mul_eq_mul_div, eq_div_iff hn1]
        exact hb.symm
  · rintro ⟨c, hc, rfl, rfl⟩
    let C : Matrix (Fin 2) (Fin 2) k := !![c, 0; 0, 1]
    have hu : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).2
      (isUnit_iff_ne_zero.mpr (by simpa [C, Matrix.det_fin_two] using hc))
    have hC (x : k) : C * shear x = shear (c * x) * C := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [C, shear, Matrix.mul_apply, Fin.sum_univ_two]
    have h := intertwine_all gen (hr.symm ▸ hr'.symm ▸ hC a) (hs.symm ▸ hs'.symm ▸ hC b)
    let u := Units.map (matEquiv (k := k)).symm.toMonoidHom hu.unit
    let f := LinearMap.GeneralLinearGroup.generalLinearEquiv k (Fin 2 → k) u
    have hf : matEquiv (f : Module.End k (Fin 2 → k)) = C := by
      change matEquiv (matEquiv.symm (↑hu.unit : Matrix (Fin 2) (Fin 2) k)) = C
      rw [AlgEquiv.apply_symm_apply, IsUnit.unit_spec]
    refine ⟨f, fun g v => ?_⟩
    have he : (f : Module.End k (Fin 2 → k)) * ρ g =
        σ g * (f : Module.End k (Fin 2 → k)) := by
      apply matEquiv.injective
      simpa [matrices, map_mul, hf] using h g
    exact LinearMap.congr_fun he v

private theorem dim_two [CharP k 2] (ht : UnitriangularForm k G) {r s : G}
    (gen : ∀ g : G, ∃ i : Fin 4, g = r ^ (i : ℕ) ∨ g = s * r ^ (i : ℕ))
    (p : G →* Multiplicative (ZMod 2 × ZMod 2))
    (hr : (p r).toAdd = (1, 0)) (hs : (p s).toAdd = (0, 1)) :
    DimTwoNormalForms k G r s :=
  ⟨fun ρ => normal_exists ht ρ r s, all_parameters r s p hr hs,
    fun _ _ _ h => indecomp_iff gen h, fun _ _ _ _ _ _ h h' => iso_iff gen h h'⟩

end Matrices

private def dihedralBits : DihedralGroup 4 → Multiplicative (ZMod 2 × ZMod 2)
  | .r i => Multiplicative.ofAdd (ZMod.cast i, 0)
  | .sr i => Multiplicative.ofAdd (ZMod.cast i, 1)

private def quaternionBits : QuaternionGroup 2 → Multiplicative (ZMod 2 × ZMod 2)
  | .a i => Multiplicative.ofAdd (ZMod.cast i, 0)
  | .xa i => Multiplicative.ofAdd (ZMod.cast i, 1)

private def dihedralParity : DihedralGroup 4 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun := dihedralBits
  map_one' := by decide
  map_mul' := by decide

private def quaternionParity : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun := quaternionBits
  map_one' := by decide
  map_mul' := by decide

private theorem dihedral_gen (g : DihedralGroup 4) :
    ∃ i : Fin 4, g = (DihedralGroup.r 1) ^ (i : ℕ) ∨
      g = DihedralGroup.sr 0 * (DihedralGroup.r 1) ^ (i : ℕ) := by
  cases g with
  | r i => fin_cases i <;> decide
  | sr i => fin_cases i <;> decide

private theorem quaternion_gen (g : QuaternionGroup 2) :
    ∃ i : Fin 4, g = (QuaternionGroup.a 1) ^ (i : ℕ) ∨
      g = QuaternionGroup.xa 0 * (QuaternionGroup.a 1) ^ (i : ℕ) := by
  cases g with
  | a i => fin_cases i <;> decide
  | xa i => fin_cases i <;> decide

end OMA.Mo185597

open OMA.Mo185597 OMA.S_mo_185597 in
theorem OMA.solution : type_of% @OMA.S_mo_185597.main := by
  intro k _ _
  have hD : UnitriangularForm k (DihedralGroup 4) :=
    triangular (DihedralGroup.r 1) (DihedralGroup.sr 0) 0
      (by decide) (by decide) (by decide) dihedral_gen
  have hQ : UnitriangularForm k (QuaternionGroup 2) :=
    triangular (QuaternionGroup.a 1) (QuaternionGroup.xa 0) 2
      (by decide) (by decide) (by decide) quaternion_gen
  exact ⟨⟨hD, dim_two hD dihedral_gen dihedralParity (by decide) (by decide)⟩,
    ⟨hQ, dim_two hQ quaternion_gen quaternionParity (by decide) (by decide)⟩⟩
