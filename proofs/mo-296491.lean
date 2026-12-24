import OMAStatements.S_mo_296491
import Mathlib

open TensorProduct

private lemma quad_props {A B : Type} [AddCommGroup A] [AddCommGroup B] (q : A → B)
    (heven : ∀ a : A, q (-a) = q a)
    (hbi : ∀ a₁ a₂ b : A,
      q (a₁ + a₂ + b) - q (a₁ + a₂) - q b =
        (q (a₁ + b) - q a₁ - q b) + (q (a₂ + b) - q a₂ - q b)) :
    q 0 = 0 ∧
    (∀ a : A, q (a + a) - q a - q a = (2 : ℤ) • q a) ∧
    (∀ (n : ℤ) (a : A), q (n • a) = (n * n) • q a) := by
  have h0 : q 0 = 0 := by
    have h := hbi 0 0 0
    simp only [add_zero] at h
    have : q 0 - q 0 - q 0 = -q 0 := by abel
    rw [this] at h
    have h2 : -q 0 = -q 0 + -q 0 := h
    have h3 : q 0 = 0 := by
      have := congrArg (fun x => x + q 0) h2
      simp only [neg_add_cancel, add_assoc] at this
      have := congrArg (fun x => x + q 0) this.symm
      simpa [add_assoc] using this.symm
    exact h3
  let δ : A → A → B := fun x y => q (x + y) - q x - q y
  have hsym : ∀ x y, δ x y = δ y x := fun x y => by
    dsimp [δ]; rw [add_comm x y]; abel
  have hδ_add_l : ∀ x₁ x₂ y, δ (x₁ + x₂) y = δ x₁ y + δ x₂ y := hbi
  have hδ_add_r : ∀ x y₁ y₂, δ x (y₁ + y₂) = δ x y₁ + δ x y₂ := fun x y₁ y₂ => by
    rw [hsym, hδ_add_l, hsym y₁ x, hsym y₂ x]
  have hδ_zero_l : ∀ y, δ 0 y = 0 := fun y => by
    dsimp [δ]; rw [zero_add, h0]; abel
  have hδ_neg_l : ∀ x y, δ (-x) y = -δ x y := fun x y => by
    have h := hδ_add_l (-x) x y
    rw [neg_add_cancel, hδ_zero_l] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hδ_self : ∀ a, δ a a = (2 : ℤ) • q a := fun a => by
    have h := hδ_neg_l a a
    have hneg : δ (-a) a = -(2 : ℤ) • q a := by
      dsimp [δ]
      rw [neg_add_cancel, h0, heven a]
      rw [show (-(2 : ℤ)) • q a = -(q a + q a) by rw [neg_smul, two_zsmul]]
      abel
    rw [hneg] at h
    have := congrArg Neg.neg h
    simpa [neg_smul] using this.symm
  have hδ_nat_l : ∀ (k : ℕ) (x y : A), δ (k • x) y = (k : ℤ) • δ x y := by
    intro k x y
    induction k with
    | zero => simp [hδ_zero_l]
    | succ k ih =>
      rw [succ_nsmul, hδ_add_l, ih, Nat.cast_succ, add_zsmul, one_zsmul]
  have hnat : ∀ (k : ℕ) (a : A), q (k • a) = ((k : ℤ) * (k : ℤ)) • q a := by
    intro k a
    induction k with
    | zero => simp [h0]
    | succ k ih =>
      have hstep : q (k • a + a) = q (k • a) + q a + δ (k • a) a := by
        dsimp [δ]; abel
      rw [succ_nsmul, hstep, ih, hδ_nat_l, hδ_self, ← smul_assoc, smul_eq_mul]
      rw [Nat.cast_succ]
      rw [show ((k : ℤ) + 1) * ((k : ℤ) + 1) = (k : ℤ) * (k : ℤ) + 1 + (k : ℤ) * 2 by ring]
      rw [add_zsmul, add_zsmul, one_zsmul]
  have hint : ∀ (n : ℤ) (a : A), q (n • a) = (n * n) • q a := by
    intro n a
    cases n with
    | ofNat k =>
      simpa [Int.ofNat_eq_natCast] using hnat k a
    | negSucc k =>
      rw [negSucc_zsmul, heven, hnat (k + 1) a]
      congr 1
  exact ⟨h0, hδ_self, hint⟩

private lemma quad_bracket_add {A B : Type} [AddCommGroup A] [AddCommGroup B] (q : A → B)
    (hbi : ∀ a₁ a₂ b : A,
      q (a₁ + a₂ + b) - q (a₁ + a₂) - q b =
        (q (a₁ + b) - q a₁ - q b) + (q (a₂ + b) - q a₂ - q b))
    (x y₁ y₂ : A) :
    q (x + (y₁ + y₂)) - q x - q (y₁ + y₂) =
      (q (x + y₁) - q x - q y₁) + (q (x + y₂) - q x - q y₂) := by
  have h1 := hbi y₁ y₂ x
  simpa [add_comm, add_left_comm, add_assoc] using
    (show q (y₁ + y₂ + x) - q (y₁ + y₂) - q x =
        (q (y₁ + x) - q y₁ - q x) + (q (y₂ + x) - q y₂ - q x) from h1) |> fun hh => by
      have : q (x + (y₁ + y₂)) - q x - q (y₁ + y₂) = q (y₁ + y₂ + x) - q (y₁ + y₂) - q x := by
        rw [add_comm x (y₁ + y₂)]; abel
      rw [this, hh]
      rw [add_comm y₁ x, add_comm y₂ x]
      abel

private noncomputable def bracketBilin {A G : Type} [AddCommGroup A] [AddCommGroup G]
    (γ : A → G)
    (hbi : ∀ a₁ a₂ b : A,
      γ (a₁ + a₂ + b) - γ (a₁ + a₂) - γ b =
        (γ (a₁ + b) - γ a₁ - γ b) + (γ (a₂ + b) - γ a₂ - γ b)) :
    A →ₗ[ℤ] A →ₗ[ℤ] G :=
  { toFun := fun a =>
      { toFun := fun b => γ (a + b) - γ a - γ b
        map_add' := fun b₁ b₂ => quad_bracket_add γ hbi a b₁ b₂
        map_smul' := fun n b => by
          let φ : A →+ G :=
            { toFun := fun b => γ (a + b) - γ a - γ b
              map_zero' := by
                have h := quad_bracket_add γ hbi a 0 0
                simp only [add_zero] at h
                have := congrArg (fun x => x - (γ (a + 0) - γ a - γ 0)) h
                simpa using this.symm
              map_add' := fun b₁ b₂ => quad_bracket_add γ hbi a b₁ b₂ }
          simpa [φ] using map_zsmul φ n b }
    map_add' := fun a₁ a₂ => by
      ext b
      exact hbi a₁ a₂ b
    map_smul' := fun n a => by
      ext b
      let ψ : A →+ G :=
        { toFun := fun a => γ (a + b) - γ a - γ b
          map_zero' := by
            have h := hbi 0 0 b
            simp only [add_zero] at h
            have := congrArg (fun x => x - (γ (0 + b) - γ 0 - γ b)) h
            simpa using this.symm
          map_add' := fun a₁ a₂ => hbi a₁ a₂ b }
      simpa [ψ] using map_zsmul ψ n a }

theorem OMA.solution : type_of% @OMA.S_mo_296491.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Existence and uniqueness of universal quadratic group Gamma(A)
    intro A _
    constructor
    · -- Existence via quotient of A →₀ ℤ
      let R : AddSubgroup (A →₀ ℤ) :=
        AddSubgroup.closure
          ({v : A →₀ ℤ | ∃ a : A, v = Finsupp.single (-a) 1 - Finsupp.single a 1} ∪
           {v : A →₀ ℤ | ∃ a₁ a₂ b : A,
             v = (Finsupp.single (a₁ + a₂ + b) 1 - Finsupp.single (a₁ + a₂) 1 - Finsupp.single b 1) -
                 ((Finsupp.single (a₁ + b) 1 - Finsupp.single a₁ 1 - Finsupp.single b 1) +
                  (Finsupp.single (a₂ + b) 1 - Finsupp.single a₂ 1 - Finsupp.single b 1))})
      let G := (A →₀ ℤ) ⧸ R
      let γ : A → G := fun a => QuotientAddGroup.mk (Finsupp.single a 1)
      have hγ_even : ∀ a : A, γ (-a) = γ a := by
        intro a
        have hm : Finsupp.single (-a) (1 : ℤ) - Finsupp.single a 1 ∈ R :=
          AddSubgroup.subset_closure (Or.inl ⟨a, rfl⟩)
        have hz : (QuotientAddGroup.mk (Finsupp.single (-a) (1 : ℤ) - Finsupp.single a 1) : G) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr hm
        exact sub_eq_zero.mp (by simpa [γ, QuotientAddGroup.mk_sub] using hz)
      have hγ_bi : ∀ a₁ a₂ b : A,
          γ (a₁ + a₂ + b) - γ (a₁ + a₂) - γ b =
            (γ (a₁ + b) - γ a₁ - γ b) + (γ (a₂ + b) - γ a₂ - γ b) := by
        intro a₁ a₂ b
        have hm :
            (Finsupp.single (a₁ + a₂ + b) (1 : ℤ) - Finsupp.single (a₁ + a₂) 1 - Finsupp.single b 1) -
            ((Finsupp.single (a₁ + b) 1 - Finsupp.single a₁ 1 - Finsupp.single b 1) +
             (Finsupp.single (a₂ + b) 1 - Finsupp.single a₂ 1 - Finsupp.single b 1)) ∈ R :=
          AddSubgroup.subset_closure (Or.inr ⟨a₁, a₂, b, rfl⟩)
        have hz : (QuotientAddGroup.mk
            ((Finsupp.single (a₁ + a₂ + b) (1 : ℤ) - Finsupp.single (a₁ + a₂) 1 - Finsupp.single b 1) -
             ((Finsupp.single (a₁ + b) 1 - Finsupp.single a₁ 1 - Finsupp.single b 1) +
              (Finsupp.single (a₂ + b) 1 - Finsupp.single a₂ 1 - Finsupp.single b 1))) : G) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr hm
        exact sub_eq_zero.mp (by simpa [γ, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add] using hz)
      refine ⟨G, inferInstance, γ, hγ_even, hγ_bi, ?_⟩
      intro B _ q hqe hqb
      let lift0 : (A →₀ ℤ) →+ B := Finsupp.liftAddHom (fun a => zmultiplesHom B (q a))
      have hlift0 : ∀ a : A, lift0 (Finsupp.single a 1) = q a := fun a => by
        simp [lift0, zmultiplesHom_apply]
      have hker : ∀ v ∈ R, lift0 v = 0 := by
        intro v hv
        refine AddSubgroup.closure_induction ?_ ?_ ?_ ?_ hv
        · rintro _ (⟨a, rfl⟩ | ⟨a₁, a₂, b, rfl⟩)
          · simp [map_sub, hlift0, hqe a]
          · simp [map_sub, map_add, hlift0, hqb a₁ a₂ b]
        · exact map_zero _
        · intro x y _ _ hx hy; simp [map_add, hx, hy]
        · intro x _ hx; simp [map_neg, hx]
      let f : G →+ B := QuotientAddGroup.lift R lift0 (fun v hv => AddMonoidHom.mem_ker.mpr (hker v hv))
      refine ⟨f, fun a => hlift0 a, fun g hg => ?_⟩
      apply QuotientAddGroup.addMonoidHom_ext
      apply Finsupp.addHom_ext
      intro a k
      have h1 : g (QuotientAddGroup.mk (Finsupp.single a (1 : ℤ))) =
          f (QuotientAddGroup.mk (Finsupp.single a 1)) := by
        rw [hg a]; exact (hlift0 a).symm
      change g (QuotientAddGroup.mk (Finsupp.single a k)) =
        f (QuotientAddGroup.mk (Finsupp.single a k))
      have hs : (Finsupp.single a k : A →₀ ℤ) = k • Finsupp.single a (1 : ℤ) := by
        ext x; simp
      rw [hs, QuotientAddGroup.mk_zsmul, map_zsmul, map_zsmul, h1]
    · -- Uniqueness up to unique AddEquiv
      intro G₁ G₂ _ _ γ₁ γ₂ ⟨h1e, h1b, h1u⟩ ⟨h2e, h2b, h2u⟩
      obtain ⟨f, hf, _⟩ := h1u G₂ γ₂ h2e h2b
      obtain ⟨g, hg, _⟩ := h2u G₁ γ₁ h1e h1b
      obtain ⟨_, _, h1id⟩ := h1u G₁ γ₁ h1e h1b
      obtain ⟨_, _, h2id⟩ := h2u G₂ γ₂ h2e h2b
      have hgf : g.comp f = AddMonoidHom.id G₁ :=
        (h1id (g.comp f) (fun a => by simp [hf a, hg a])).trans
          (h1id (AddMonoidHom.id G₁) (fun _ => rfl)).symm
      have hfg : f.comp g = AddMonoidHom.id G₂ :=
        (h2id (f.comp g) (fun a => by simp [hg a, hf a])).trans
          (h2id (AddMonoidHom.id G₂) (fun _ => rfl)).symm
      let e : G₁ ≃+ G₂ :=
        { toFun := f
          invFun := g
          left_inv := fun x => DFunLike.congr_fun hgf x
          right_inv := fun y => DFunLike.congr_fun hfg y
          map_add' := map_add f }
      refine ⟨e, hf, ?_⟩
      intro e' he'
      obtain ⟨_, _, hu⟩ := h1u G₂ γ₂ h2e h2b
      have heq : e'.toAddMonoidHom = f :=
        (hu e'.toAddMonoidHom he').trans (hu f hf).symm
      ext x
      exact DFunLike.congr_fun heq x
  · -- Part 2: Fundamental identities
    intro A B _ _ q he hb
    exact quad_props q he hb
  · -- Part 3: Maps s : G ->+ A ⊗ A and w : A ⊗ A ->+ G
    intro A G _ _ γ hγe hγb hγu
    have hs_even : ∀ a : A, (-a) ⊗ₜ[ℤ] (-a) = a ⊗ₜ[ℤ] a := fun a => by
      simp [TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    have hs_bi : ∀ a₁ a₂ b : A,
        (a₁ + a₂ + b) ⊗ₜ[ℤ] (a₁ + a₂ + b) - (a₁ + a₂) ⊗ₜ[ℤ] (a₁ + a₂) - b ⊗ₜ[ℤ] b =
          ((a₁ + b) ⊗ₜ[ℤ] (a₁ + b) - a₁ ⊗ₜ[ℤ] a₁ - b ⊗ₜ[ℤ] b) +
          ((a₂ + b) ⊗ₜ[ℤ] (a₂ + b) - a₂ ⊗ₜ[ℤ] a₂ - b ⊗ₜ[ℤ] b) := fun a₁ a₂ b => by
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    obtain ⟨s, hs, _⟩ := hγu (A ⊗[ℤ] A) (fun a => a ⊗ₜ[ℤ] a) hs_even hs_bi
    let wLin : A ⊗[ℤ] A →ₗ[ℤ] G := TensorProduct.lift (bracketBilin γ hγb)
    let w : A ⊗[ℤ] A →+ G := wLin.toAddMonoidHom
    have hw : ∀ a b : A, w (a ⊗ₜ[ℤ] b) = γ (a + b) - γ a - γ b := fun a b => by
      change TensorProduct.lift (bracketBilin γ hγb) (a ⊗ₜ[ℤ] b) = γ (a + b) - γ a - γ b; rw [TensorProduct.lift.tmul]; rfl
    have hq_self := (quad_props γ hγe hγb).2.1
    have h2e : ∀ a : A, (2 : ℤ) • γ a = (2 : ℤ) • γ (-a) := fun a => by rw [hγe]
    obtain ⟨_, _, h2u⟩ := hγu G (fun a => (2 : ℤ) • γ a)
      (fun a => by rw [hγe])
      (fun a₁ a₂ b => by
        have h := congrArg (fun x => (2 : ℤ) • x) (hγb a₁ a₂ b)
        simpa [smul_sub, smul_add] using h)
    have hws_eq : w.comp s = (2 : ℤ) • AddMonoidHom.id G := by
      have h1 : (w.comp s).comp (AddMonoidHom.id G) = w.comp s := rfl
      refine (h2u (w.comp s) fun a => ?_).trans
        (h2u ((2 : ℤ) • AddMonoidHom.id G) fun a => rfl).symm
      change w (s (γ a)) = (2 : ℤ) • γ a
      rw [hs a, hw a a, hq_self a]
    refine ⟨s, w, hs, hw, fun g => DFunLike.congr_fun hws_eq g, fun a b => ?_⟩
    rw [hw a b, map_sub, map_sub, hs (a + b), hs a, hs b]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
    abel
  · -- Part 4: Product decomposition Gamma(A x B) ~=+ Gamma(A) x Gamma(B) x (A ⊗ B)
    intro A B GA GB GAB _ _ _ _ _ γA γB γAB hAe hAb hAu hBe hBb hBu hABe hABb hABu
    have hf_even : ∀ p : A × B,
        (γA (-p.1), γB (-p.2), (-p.1) ⊗ₜ[ℤ] (-p.2)) =
          (γA p.1, γB p.2, p.1 ⊗ₜ[ℤ] p.2) := fun ⟨a, b⟩ => by
      simp [hAe, hBe, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    have hf_bi : ∀ p₁ p₂ p₃ : A × B,
        (γA (p₁ + p₂ + p₃).1, γB (p₁ + p₂ + p₃).2, (p₁ + p₂ + p₃).1 ⊗ₜ[ℤ] (p₁ + p₂ + p₃).2) -
          (γA (p₁ + p₂).1, γB (p₁ + p₂).2, (p₁ + p₂).1 ⊗ₜ[ℤ] (p₁ + p₂).2) -
          (γA p₃.1, γB p₃.2, p₃.1 ⊗ₜ[ℤ] p₃.2) =
        ((γA (p₁ + p₃).1, γB (p₁ + p₃).2, (p₁ + p₃).1 ⊗ₜ[ℤ] (p₁ + p₃).2) -
          (γA p₁.1, γB p₁.2, p₁.1 ⊗ₜ[ℤ] p₁.2) -
          (γA p₃.1, γB p₃.2, p₃.1 ⊗ₜ[ℤ] p₃.2)) +
        ((γA (p₂ + p₃).1, γB (p₂ + p₃).2, (p₂ + p₃).1 ⊗ₜ[ℤ] (p₂ + p₃).2) -
          (γA p₂.1, γB p₂.2, p₂.1 ⊗ₜ[ℤ] p₂.2) -
          (γA p₃.1, γB p₃.2, p₃.1 ⊗ₜ[ℤ] p₃.2)) := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨a₃, b₃⟩ => by
      refine Prod.ext (hAb a₁ a₂ a₃) (Prod.ext (hBb b₁ b₂ b₃) ?_)
      simp only [Prod.fst_add, Prod.snd_add, Prod.snd_sub,
        TensorProduct.add_tmul, TensorProduct.tmul_add]
      abel
    obtain ⟨f, hf, _⟩ := hABu (GA × GB × (A ⊗[ℤ] B))
      (fun p => (γA p.1, γB p.2, p.1 ⊗ₜ[ℤ] p.2)) hf_even hf_bi
    obtain ⟨iA, hiA, _⟩ := hAu GAB (fun a => γAB (a, 0))
      (fun a => by simpa using hABe (a, 0))
      (fun a₁ a₂ a₃ => by simpa using hABb (a₁, 0) (a₂, 0) (a₃, 0))
    obtain ⟨iB, hiB, _⟩ := hBu GAB (fun b => γAB (0, b))
      (fun b => by simpa using hABe (0, b))
      (fun b₁ b₂ b₃ => by simpa using hABb (0, b₁) (0, b₂) (0, b₃))
    let br := bracketBilin γAB hABb
    let cLin : A ⊗[ℤ] B →ₗ[ℤ] GAB := TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun b => br (a, 0) (0, b)
            map_add' := fun b₁ b₂ => by
              rw [show ((0 : A), b₁ + b₂) = (0, b₁) + (0, b₂) by ext <;> simp]
              exact map_add (br (a, 0)) (0, b₁) (0, b₂)
            map_smul' := fun n b => by
              rw [show ((0 : A), n • b) = n • (0, b) by ext <;> simp]
              exact map_smul (br (a, 0)) n (0, b) }
        map_add' := fun a₁ a₂ => by
          ext b
          change br (a₁ + a₂, 0) (0, b) = br (a₁, 0) (0, b) + br (a₂, 0) (0, b)
          rw [show (a₁ + a₂, (0 : B)) = (a₁, 0) + (a₂, 0) by ext <;> simp]
          exact LinearMap.congr_fun (map_add br (a₁, 0) (a₂, 0)) (0, b)
        map_smul' := fun n a => by
          ext b
          change br (n • a, 0) (0, b) = n • br (a, 0) (0, b)
          rw [show (n • a, (0 : B)) = n • (a, 0) by ext <;> simp]
          exact LinearMap.congr_fun (map_smul br n (a, 0)) (0, b) }
    let c : A ⊗[ℤ] B →+ GAB := cLin.toAddMonoidHom
    have hc : ∀ a b, c (a ⊗ₜ[ℤ] b) = γAB (a, b) - γAB (a, 0) - γAB (0, b) := fun a b => by
      have h1 : cLin (a ⊗ₜ[ℤ] b) = br (a, 0) (0, b) := rfl
      simpa [c, h1, br, bracketBilin] using congrArg (fun p : A × B => γAB p - γAB (a, 0) - γAB (0, b))
        (show ((a : A), (0 : B)) + ((0 : A), (b : B)) = (a, b) by ext <;> simp)
    let g : GA × GB × (A ⊗[ℤ] B) →+ GAB :=
      { toFun := fun x => iA x.1 + iB x.2.1 + c x.2.2
        map_zero' := by simp
        map_add' := fun x y => by simp [map_add]; abel }
    have hgf : g.comp f = AddMonoidHom.id GAB := by
      obtain ⟨_, _, hu⟩ := hABu GAB γAB hABe hABb
      refine (hu (g.comp f) fun ⟨a, b⟩ => ?_).trans (hu (AddMonoidHom.id GAB) fun _ => rfl).symm
      have := hf (a, b)
      change g (f (γAB (a, b))) = γAB (a, b)
      rw [this]
      change iA (γA a) + iB (γB b) + c (a ⊗ₜ[ℤ] b) = γAB (a, b)
      rw [hiA a, hiB b, hc a b]
      abel
    have hA0 : γA 0 = 0 := (quad_props γA hAe hAb).1
    have hB0 : γB 0 = 0 := (quad_props γB hBe hBb).1
    have hfiA : ∀ x : GA, f (iA x) = (x, 0, 0) := by
      have h1 : f.comp iA = (AddMonoidHom.inl GA (GB × (A ⊗[ℤ] B))) := by
        obtain ⟨_, _, hu⟩ := hAu (GA × GB × (A ⊗[ℤ] B)) (fun a => (γA a, 0, 0))
          (fun a => by simp [hAe])
          (fun a₁ a₂ a₃ => Prod.ext (hAb a₁ a₂ a₃) (by simp))
        refine (hu (f.comp iA) fun a => ?_).trans
          (hu (AddMonoidHom.inl GA (GB × (A ⊗[ℤ] B))) fun _ => rfl).symm
        change f (iA (γA a)) = (γA a, 0, 0)
        rw [hiA a, hf (a, 0), hB0, TensorProduct.tmul_zero]
      exact fun x => DFunLike.congr_fun h1 x
    have hfiB : ∀ y : GB, f (iB y) = (0, y, 0) := by
      let inB : GB →+ GA × GB × (A ⊗[ℤ] B) :=
        { toFun := fun y => (0, y, 0), map_zero' := rfl, map_add' := fun _ _ => by simp }
      have h1 : f.comp iB = inB := by
        obtain ⟨_, _, hu⟩ := hBu (GA × GB × (A ⊗[ℤ] B)) (fun b => (0, γB b, 0))
          (fun b => by simp [hBe])
          (fun b₁ b₂ b₃ => Prod.ext (by simp) (Prod.ext (hBb b₁ b₂ b₃) (by simp)))
        refine (hu (f.comp iB) fun b => ?_).trans (hu inB fun _ => rfl).symm
        change f (iB (γB b)) = (0, γB b, 0)
        rw [hiB b, hf (0, b), hA0, TensorProduct.zero_tmul]
      exact fun y => DFunLike.congr_fun h1 y
    have hfc : ∀ t : A ⊗[ℤ] B, f (c t) = (0, 0, t) := by
      let inC : A ⊗[ℤ] B →+ GA × GB × (A ⊗[ℤ] B) :=
        { toFun := fun t => (0, 0, t), map_zero' := rfl, map_add' := fun _ _ => by simp }
      have h1 : (f.comp c) = inC := by
        apply AddMonoidHom.ext
        intro t
        refine TensorProduct.induction_on t ?_ ?_ ?_
        · rw [map_zero]; rfl
        · intro a b
          change f (c (a ⊗ₜ[ℤ] b)) = (0, 0, a ⊗ₜ[ℤ] b)
          rw [hc a b, map_sub, map_sub, hf (a, b), hf (a, 0), hf (0, b), hA0, hB0,
              TensorProduct.tmul_zero, TensorProduct.zero_tmul]
          simp
        · intro x y hx hy
          simp [map_add, hx, hy, inC]
      exact fun t => DFunLike.congr_fun h1 t
    let e : GAB ≃+ GA × GB × (A ⊗[ℤ] B) :=
      { toFun := f
        invFun := g
        left_inv := fun z => DFunLike.congr_fun hgf z
        right_inv := fun ⟨x, y, t⟩ => by
          change f (iA x + iB y + c t) = (x, y, t)
          rw [map_add, map_add, hfiA x, hfiB y, hfc t]
          simp
        map_add' := map_add f }
    exact ⟨e, fun a b => hf (a, b)⟩
  · -- Part 5: Gamma(Z) ~=+ Z
    intro GZ _ γZ hZe hZb hZu
    obtain ⟨f, hf, _⟩ := hZu ℤ (fun n => n * n)
      (fun n => by ring)
      (fun a₁ a₂ b => by ring)
    let g : ℤ →+ GZ := zmultiplesHom GZ (γZ 1)
    have hqZ := (quad_props γZ hZe hZb).2.2
    have hfg : ∀ n : ℤ, f (g n) = n := fun n => by
      simp [g, zmultiplesHom_apply, map_zsmul, hf 1]
    have hgf : g.comp f = AddMonoidHom.id GZ := by
      obtain ⟨_, _, hu⟩ := hZu GZ γZ hZe hZb
      refine (hu (g.comp f) fun n => ?_).trans (hu (AddMonoidHom.id GZ) fun _ => rfl).symm
      change g (f (γZ n)) = γZ n
      rw [hf n]
      change (n * n) • γZ 1 = γZ n
      simpa using (hqZ n 1).symm
    exact ⟨{ toFun := f, invFun := g,
             left_inv := fun z => DFunLike.congr_fun hgf z,
             right_inv := hfg, map_add' := map_add f }, hf⟩
  · -- Part 6: Gamma(ZMod 2) ~=+ ZMod 4 and non-injectivity of s
    intro G2 _ γ2 h2e h2b h2u
    let q4 : ZMod 2 → ZMod 4 := fun a => if a = 0 then 0 else 1
    have hq4e : ∀ a : ZMod 2, q4 (-a) = q4 a := by decide
    have hq4b : ∀ a₁ a₂ b : ZMod 2,
        q4 (a₁ + a₂ + b) - q4 (a₁ + a₂) - q4 b =
          (q4 (a₁ + b) - q4 a₁ - q4 b) + (q4 (a₂ + b) - q4 a₂ - q4 b) := by decide
    obtain ⟨f, hf, _⟩ := h2u (ZMod 4) q4 hq4e hq4b
    have h20 : γ2 0 = 0 := (quad_props γ2 h2e h2b).1
    have h2self : (2 : ℤ) • γ2 1 = -((2 : ℤ) • γ2 1) := by
      have hs := (quad_props γ2 h2e h2b).2.1 1
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h11, h20] at hs
      have hsum : (2 : ℤ) • γ2 1 + (2 : ℤ) • γ2 1 = 0 := by
        rw [two_zsmul]
        have := congrArg (fun x => x + (γ2 1 + γ2 1)) hs
        simpa [sub_eq_add_neg, add_assoc, two_zsmul] using this.symm
      exact eq_neg_of_add_eq_zero_left hsum
    have h4zero : (4 : ℤ) • γ2 1 = 0 := by
      have : (2 : ℤ) • γ2 1 + (2 : ℤ) • γ2 1 = 0 := by
        nth_rw 1 [h2self]; exact neg_add_cancel _
      rw [← add_zsmul] at this
      exact this
    let g : ZMod 4 →+ G2 :=
      ZMod.lift 4 ⟨zmultiplesHom G2 (γ2 1), by simpa [zmultiplesHom_apply] using h4zero⟩
    have hg1 : g 1 = γ2 1 := by
      change ZMod.lift 4 ⟨zmultiplesHom G2 (γ2 1), _⟩ ((1 : ℤ) : ZMod 4) = γ2 1
      rw [ZMod.lift_coe]
      simp [zmultiplesHom_apply]
    have hfg : ∀ k : ZMod 4, f (g k) = k := by
      intro k
      have h1 : f (g 1) = 1 := by
        rw [hg1, hf 1]
        change (if (1 : ZMod 2) = 0 then (0 : ZMod 4) else 1) = 1
        decide
      have hk : k = k.val • (1 : ZMod 4) := by
        rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      rw [hk, map_nsmul, map_nsmul, h1]
    have hgf : g.comp f = AddMonoidHom.id G2 := by
      obtain ⟨_, _, hu⟩ := h2u G2 γ2 h2e h2b
      refine (hu (g.comp f) fun a => ?_).trans (hu (AddMonoidHom.id G2) fun _ => rfl).symm
      change g (f (γ2 a)) = γ2 a
      rw [hf a]
      fin_cases a
      · change g (if (0 : ZMod 2) = 0 then 0 else 1) = γ2 0
        rw [if_pos rfl, map_zero, h20]
      · change g (if (1 : ZMod 2) = 0 then 0 else 1) = γ2 1
        rw [if_neg (by decide : (1 : ZMod 2) ≠ 0), hg1]
    let e : G2 ≃+ ZMod 4 :=
      { toFun := f, invFun := g,
        left_inv := fun z => DFunLike.congr_fun hgf z,
        right_inv := hfg, map_add' := map_add f }
    refine ⟨⟨e, by simp [e, hf 0, q4], by simp [e, hf 1, q4]⟩, ?_⟩
    intro s hs hinj
    have hne : (2 : ℤ) • γ2 1 ≠ 0 := by
      intro hz
      have := congrArg e hz
      simp [e, map_zsmul, hf 1, q4] at this
      exact (by decide : (2 : ZMod 4) ≠ 0) this
    have hs0 : s ((2 : ℤ) • γ2 1) = s 0 := by
      rw [map_zsmul, map_zero, hs 1]
      change (2 : ℤ) • ((1 : ZMod 2) ⊗ₜ[ℤ] (1 : ZMod 2)) = 0
      rw [TensorProduct.smul_tmul']
      have : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
      rw [this, TensorProduct.zero_tmul]
    exact hne (hinj hs0)
