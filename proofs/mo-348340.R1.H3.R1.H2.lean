import OMAReductions.R_mo_348340_R1_H3_R1

-- MO 348340, reduction R1.H3.R1, step H2: over any field there are finitely many algebras of
-- dimension at most D that have a multiplicative basis, up to isomorphism.
-- Such an algebra is coded by the size m of the basis and its multiplication table with entries
-- in Option (Fin m). There are finitely many codes with m at most D, and two algebras with the
-- same code are isomorphic.
-- The enumeration of the realized codes follows boundedFiniteField in the merged reduction file.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-348340.R1.lean (via LTS Wiki)

-- Two algebras having multiplicative bases with the same multiplication table are isomorphic.
-- The linear equivalence l matching the two bases is multiplicative on pairs of basis vectors,
-- hence everywhere by bilinearity. It maps 1 to 1 because l 1 is a left identity of the target:
-- every y is l x for some x, and l 1 * l x = l (1 * x) = l x.
theorem OMA.algEquiv_of_same_table {K B C : Type} [Field K] [Ring B] [Algebra K B] [Ring C]
    [Algebra K C] {m : ℕ} (τ : Fin m → Fin m → Option (Fin m))
    (b : Fin m → B) (hbli : LinearIndependent K b) (hbsp : Submodule.span K (Set.range b) = ⊤)
    (hb : ∀ i j, b i * b j = (τ i j).elim 0 b)
    (c : Fin m → C) (hcli : LinearIndependent K c) (hcsp : Submodule.span K (Set.range c) = ⊤)
    (hc : ∀ i j, c i * c j = (τ i j).elim 0 c) : Nonempty (B ≃ₐ[K] C) := by
  let bb : Module.Basis (Fin m) K B := Module.Basis.mk hbli hbsp.ge
  let cc : Module.Basis (Fin m) K C := Module.Basis.mk hcli hcsp.ge
  let l : B ≃ₗ[K] C := bb.equiv cc (Equiv.refl _)
  have hl : ∀ i, l (b i) = c i := by
    intro i
    have h := bb.equiv_apply i cc (Equiv.refl _)
    simpa [bb, cc] using h
  have hmul : ∀ x y, l (x * y) = l x * l y := by
    have h : (LinearMap.mul K B).compr₂ l.toLinearMap =
        (LinearMap.mul K C).compl₁₂ l.toLinearMap l.toLinearMap := by
      refine LinearMap.ext_basis bb bb ?_
      intro i j
      have hbi : bb i = b i := Module.Basis.mk_apply hbli hbsp.ge i
      have hbj : bb j = b j := Module.Basis.mk_apply hbli hbsp.ge j
      rw [hbi, hbj]
      change l (b i * b j) = l (b i) * l (b j)
      rw [hl, hl, hb, hc]
      cases τ i j with
      | none => exact map_zero l
      | some k => exact hl k
    intro x y
    exact LinearMap.congr_fun₂ h x y
  have hone : l 1 = 1 := by
    have h1 : ∀ y, l 1 * y = y := by
      intro y
      obtain ⟨x, rfl⟩ := l.surjective y
      rw [← hmul, one_mul]
    simpa using h1 1
  exact ⟨AlgEquiv.ofLinearEquiv l hone hmul⟩

theorem OMA.solution : OMA.R_mo_348340_R1_H3_R1.H2 := by
  classical
  intro K _ D
  let Code := Σ m : Fin (D + 1), (Fin m.val → Fin m.val → Option (Fin m.val))
  let instCode : Fintype Code := by
    dsimp [Code]
    infer_instance
  let realizes (B : AlgCat.{0} K) (c : Code) : Prop :=
    ∃ b : Fin c.1.val → B, LinearIndependent K b ∧ Submodule.span K (Set.range b) = ⊤ ∧
      ∀ i j, b i * b j = (c.2 i j).elim 0 b
  have same (B C : AlgCat.{0} K) (c : Code) (hB : realizes B c) (hC : realizes C c) :
      Nonempty (B ≃ₐ[K] C) := by
    obtain ⟨b, hbli, hbsp, hb⟩ := hB
    obtain ⟨c', hcli, hcsp, hc⟩ := hC
    exact OMA.algEquiv_of_same_table c.2 b hbli hbsp hb c' hcli hcsp hc
  let T := {c : Code // ∃ B : AlgCat.{0} K, realizes B c}
  let instT : Fintype T := Fintype.ofFinite T
  let pick (c : T) : AlgCat.{0} K := Classical.choose c.property
  have hpick (c : T) : realizes (pick c) c.val := Classical.choose_spec c.property
  let enum := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun i => pick (enum i), ?_⟩
  intro A _ _ _ hA hD
  obtain ⟨m, b, hli, hsp, hmul⟩ := hA
  have hm : Module.finrank K A = m := by
    have h := Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge)
    simpa using h
  let m' : Fin (D + 1) := ⟨m, by omega⟩
  let τ : Fin m → Fin m → Option (Fin m) := fun i j =>
    if h : ∃ k, b i * b j = b k then some (Classical.choose h) else none
  let c : Code := ⟨m', τ⟩
  have hc : realizes (AlgCat.of K A) c := by
    refine ⟨b, hli, hsp, ?_⟩
    intro i j
    change b i * b j = (τ i j).elim 0 b
    by_cases h : ∃ k, b i * b j = b k
    · have hτ : τ i j = some (Classical.choose h) := dif_pos h
      rw [hτ]
      exact Classical.choose_spec h
    · have hτ : τ i j = none := dif_neg h
      rw [hτ]
      exact (hmul i j).resolve_right h
  let t : T := ⟨c, ⟨AlgCat.of K A, hc⟩⟩
  obtain ⟨i, hi⟩ := enum.surjective t
  refine ⟨i, ?_⟩
  change Nonempty (A ≃ₐ[K] pick (enum i))
  rw [hi]
  exact same (AlgCat.of K A) (pick t) c hc (hpick t)
