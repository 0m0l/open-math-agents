import OMAStatements.S_mo_429574

namespace OMA.S_mo_429574.Sol
open Module OMA.S_mo_429574

section A
variable {k P Q : Type} [Field k] [AddCommGroup P] [Module k P] [AddCommGroup Q] [Module k Q]

theorem indep3 {s : Fin 3 → P} (hs : LinearIndependent k s) (a b c : k)
    (h : a • s 0 + b • s 1 + c • s 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have := Fintype.linearIndependent_iff.mp hs ![a, b, c] (by simp [Fin.sum_univ_three, h])
  exact ⟨this 0, this 1, this 2⟩

def kap (s : Fin 3 → P) : Fin 3 → (Fin 3 → P) :=
  ![![s 1, -s 0, 0], ![s 2, 0, -s 0], ![0, s 2, -s 1]]

theorem kap_indep {s : Fin 3 → P} (hs : LinearIndependent k s) : LinearIndependent k (kap s) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  simp [kap, Fin.sum_univ_three] at h0 h1
  obtain ⟨-, e0, e1⟩ := indep3 hs 0 (g 0) (g 1) (by simpa using h0)
  obtain ⟨-, -, e2⟩ := indep3 hs (-g 0) 0 (g 2) (by simpa [neg_smul] using h1)
  intro i; fin_cases i <;> simp [e0, e1, e2]

theorem relations_apply (μ : Fin 3 → P →ₗ[k] Q) (v : Fin 3 → P) :
    relations μ v = ∑ i, μ i (v i) := rfl

theorem contract_apply (μ : Fin 3 → P →ₗ[k] Q) (r : ℕ) (p : Index (r+1) → P) (t : Index r) :
    contract μ r p t = ∑ i, μ i (p (Sym.cons i t)) := rfl

theorem ker_rep [FiniteDimensional k P] {s : Fin 3 → P} {μ : Fin 3 → P →ₗ[k] Q}
    (hs : LinearIndependent k s) (hsym : ∀ i j, μ i (s j) = μ j (s i))
    (hdim : finrank k (LinearMap.ker (relations μ)) = 3)
    (v : Fin 3 → P) (hv : relations μ v = 0) : ∃ c : Fin 3 → k, ∑ i, c i • kap s i = v := by
  have hle : Submodule.span k (Set.range (kap s)) ≤ LinearMap.ker (relations μ) := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [kap, relations_apply, Fin.sum_univ_three, hsym]
  have heq := Submodule.eq_of_le_of_finrank_eq hle
    (by rw [finrank_span_eq_card (kap_indep hs), hdim]; simp)
  have : v ∈ Submodule.span k (Set.range (kap s)) := by rw [heq]; exact hv
  exact (Submodule.mem_span_range_iff_exists_fun k).mp this

theorem contract_inj [CharZero k] [FiniteDimensional k P] {s : Fin 3 → P} {μ : Fin 3 → P →ₗ[k] Q}
    (hs : LinearIndependent k s) (hsym : ∀ i j, μ i (s j) = μ j (s i))
    (hdim : finrank k (LinearMap.ker (relations μ)) = 3) (r : ℕ) :
    Function.Injective (contract μ (r+1)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  have hA : ∀ t : Index (r+1), ∃ A : Fin 3 → Fin 3 → k, (∀ i j, A i j = - A j i) ∧
      ∀ i, p (Sym.cons i t) = ∑ j, A i j • s j := by
    intro t
    obtain ⟨c, hc⟩ := ker_rep hs hsym hdim (fun i => p (Sym.cons i t))
      (by have := congrFun hp t; simpa [relations_apply, contract_apply] using this)
    refine ⟨![![0, c 0, c 1], ![-c 0, 0, c 2], ![-c 1, -c 2, 0]], ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp
    · intro i
      have := congrFun hc i
      fin_cases i <;> simp [kap, Fin.sum_univ_three] at this ⊢ <;> rw [← this]
  choose A hanti hp' using hA
  have hsym' : ∀ u : Index r, ∀ i l j, A (Sym.cons l u) i j = A (Sym.cons i u) l j := by
    intro u i l j
    have e : ∑ j, A (Sym.cons l u) i j • s j = ∑ j, A (Sym.cons i u) l j • s j := by
      rw [← hp', ← hp', Sym.cons_swap]
    have := Fintype.linearIndependent_iff.mp hs (fun j => A (Sym.cons l u) i j - A (Sym.cons i u) l j)
      (by simp [sub_smul, Finset.sum_sub_distrib, e])
    exact sub_eq_zero.mp (this j)
  have hz : ∀ u : Index r, ∀ a b c, A (Sym.cons b u) a c = 0 := by
    intro u a b c
    have h1 := hanti (Sym.cons b u) a c
    have h2 := hsym' u c b a
    have h3 := hanti (Sym.cons c u) b a
    have h4 := hsym' u a c b
    have h5 := hanti (Sym.cons a u) c b
    have h6 := hsym' u b a c
    have : (2:k) * A (Sym.cons b u) a c = 0 := by
      linear_combination h1 - h2 - h3 + h4 + h5 - h6
    exact (mul_eq_zero.mp this).resolve_left two_ne_zero
  funext m
  obtain ⟨i, m', rfl⟩ := Sym.exists_eq_cons_of_succ m
  obtain ⟨l, u, rfl⟩ := Sym.exists_eq_cons_of_succ m'
  rw [hp']
  simp [hz]

end A

section B
variable {k E C H D W A B U : Type} [Field k] [AddCommGroup E] [Module k E] [AddCommGroup C]
  [Module k C] [AddCommGroup H] [Module k H] [AddCommGroup D] [Module k D] [AddCommGroup W]
  [Module k W] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup U]
  [Module k U]

theorem h0_dim [FiniteDimensional k E] (F₀ : A →ₗ[k] E × C) (F₁ : (A × B) →ₗ[k] C × H × D)
    (F₂ : (B × U) →ₗ[k] D × W) (h1 : Function.Injective F₁) (h2 : Function.Injective F₂)
    (hF1 : ∀ x, F₁ (x,0) = ((F₀ x).2,0,0)) (hF2 : ∀ x y, F₂ (y,0) = ((F₁ (x,y)).2.2,0)) :
    finrank k (classes (dZero k E C H D) (LinearMap.range F₁) (LinearMap.range F₀))
      = finrank k E := by
  let φ : E →ₗ[k] (E × C) ⧸ LinearMap.range F₀ := (LinearMap.range F₀).mkQ ∘ₗ LinearMap.inl k E C
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      LinearMap.mem_range, LinearMap.inl_apply] at he
    obtain ⟨a, ha⟩ := he
    have e1 : F₁ (a,0) = F₁ 0 := by rw [hF1, ha, map_zero]; rfl
    have ha0 : a = 0 := congrArg Prod.fst (h1 e1)
    rw [ha0, map_zero] at ha
    exact (congrArg Prod.fst ha).symm
  have hrange : LinearMap.range φ =
      classes (dZero k E C H D) (LinearMap.range F₁) (LinearMap.range F₀) := by
    apply le_antisymm
    · rintro _ ⟨e, rfl⟩
      refine Submodule.mem_map.mpr ⟨(e,0), ?_, rfl⟩
      exact ⟨0, map_zero F₁⟩
    · intro z hz
      obtain ⟨⟨e, c⟩, hx, rfl⟩ := Submodule.mem_map.mp hz
      obtain ⟨⟨a, b⟩, hab⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hx)
      have hb : b = 0 := by
        have h3 := hF2 a b
        rw [hab] at h3
        have h4 : F₂ (b,0) = F₂ 0 :=
          (by simpa [dZero] using h3 : F₂ (b,0) = (0,0)).trans (map_zero F₂).symm
        exact congrArg Prod.fst (h2 h4)
      subst hb
      rw [hF1] at hab
      have hc : (F₀ a).2 = c := by have := congrArg Prod.fst hab; simpa [dZero] using this
      refine ⟨e - (F₀ a).1, ?_⟩
      simp only [φ, LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.inl_apply]
      rw [Submodule.Quotient.eq]
      refine ⟨-a, ?_⟩
      ext <;> simp [hc]
  rw [← hrange, LinearMap.finrank_range_of_inj hinj]

theorem h1_dim [FiniteDimensional k H] [FiniteDimensional k U] (F₀ : A →ₗ[k] E × C)
    (F₁ : (A × B) →ₗ[k] C × H × D)
    (F₂ : (B × U) →ₗ[k] D × W) (T : U →ₗ[k] W)
    (h2 : Function.Injective F₂)
    (hF1 : ∀ x, F₁ (x,0) = ((F₀ x).2,0,0)) (hF2 : ∀ x y, F₂ (y,0) = ((F₁ (x,y)).2.2,0))
    (hT : ∀ y u, (F₂ (y,u)).2 = T u) :
    finrank k (classes (dOne k C H D W) (LinearMap.range F₂)
      (LinearMap.range F₁ ⊔ LinearMap.range (dZero k E C H D)))
      = finrank k H + finrank k (LinearMap.ker T) := by
  set S := LinearMap.range F₁ ⊔ LinearMap.range (dZero k E C H D)
  let g : (LinearMap.ker T) →ₗ[k] D :=
    LinearMap.fst k D W ∘ₗ F₂ ∘ₗ LinearMap.inr k B U ∘ₗ (LinearMap.ker T).subtype
  let ψ0 : (H × LinearMap.ker T) →ₗ[k] C × H × D :=
    LinearMap.inr k C (H × D) ∘ₗ (LinearMap.prodMap LinearMap.id g)
  let ψ := S.mkQ ∘ₗ ψ0
  have hF2u : ∀ u : LinearMap.ker T, F₂ (0, (u : U)) = (g u, 0) := by
    intro u
    have := hT 0 u
    rw [u.2] at this
    exact Prod.ext rfl this
  have hsplit2 : ∀ b u, F₂ (b,u) = F₂ (b,0) + F₂ (0,u) := by
    intro b u; rw [← map_add]; simp
  have hsplit1 : ∀ a b, F₁ (a,b) = F₁ (a,0) + F₁ (0,b) := by
    intro a b; rw [← map_add]; simp
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨h, u⟩ he
    simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at he
    obtain ⟨z1, hz1, z2, hz2, hz⟩ := Submodule.mem_sup.mp he
    obtain ⟨⟨a, b⟩, rfl⟩ := LinearMap.mem_range.mp hz1
    obtain ⟨⟨e, c⟩, rfl⟩ := LinearMap.mem_range.mp hz2
    have hh : (F₁ (a,b)).2.1 = h := by
      have := congrArg (fun z => z.2.1) hz; simpa [ψ0, dZero] using this
    have hd : (F₁ (a,b)).2.2 = g u := by
      have := congrArg (fun z => z.2.2) hz; simpa [ψ0, dZero] using this
    have e3 : F₂ (b,0) = F₂ (0, (u : U)) := by rw [hF2 a b, hF2u, hd]
    have e4 := h2 e3
    have hb : b = 0 := congrArg Prod.fst e4
    have hu : (u : U) = 0 := (congrArg Prod.snd e4).symm
    subst hb
    rw [hF1] at hh
    have hu' : u = 0 := Subtype.ext hu
    subst hu'
    simp at hh
    simp [hh]
  have hrange : LinearMap.range ψ = classes (dOne k C H D W) (LinearMap.range F₂) S := by
    apply le_antisymm
    · rintro _ ⟨⟨h, u⟩, rfl⟩
      refine Submodule.mem_map.mpr ⟨ψ0 (h, u), ?_, rfl⟩
      refine ⟨(0, (u : U)), ?_⟩
      rw [hF2u]
      simp [ψ0, dOne]
    · intro z hz
      obtain ⟨⟨c, h, d⟩, hx, rfl⟩ := Submodule.mem_map.mp hz
      obtain ⟨⟨b, u⟩, hbu⟩ := LinearMap.mem_range.mp (Submodule.mem_comap.mp hx)
      have hTu : T u = 0 := by
        rw [← hT b u, hbu]; simp [dOne]
      have hd : d = (F₁ (0,b)).2.2 + g ⟨u, hTu⟩ := by
        have := congrArg Prod.fst hbu
        rw [hsplit2, hF2 0 b, hF2u ⟨u, hTu⟩] at this
        simpa [dOne] using this.symm
      refine ⟨(h - (F₁ (0,b)).2.1, ⟨u, hTu⟩), ?_⟩
      simp only [ψ, LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [Submodule.Quotient.eq]
      refine Submodule.mem_sup.mpr ⟨-F₁ (0,b), ⟨(0,-b), by rw [← map_neg, Prod.neg_mk, neg_zero]⟩,
        dZero k E C H D (0, (F₁ (0,b)).1 - c), ⟨_, rfl⟩, ?_⟩
      ext
      all_goals (try simp [ψ0, dZero, hd])
      abel
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod]

end B

theorem card_index (n : ℕ) : Fintype.card (Index n) = (n+2).choose 2 := by
  rw [Sym.card_sym_eq_choose]
  simp only [Fintype.card_fin]
  rw [show 3 + n - 1 = n + 2 by omega]
  exact Nat.choose_symm_add

end OMA.S_mo_429574.Sol

open OMA.S_mo_429574.Sol OMA.S_mo_429574 Module

theorem OMA.solution : type_of% @OMA.S_mo_429574.main := by
  intro k P Q _ _ _ _ _ _ _ _ s μ hs hsym hdim r n a b E H U W T
  have hsurj : Function.Surjective T :=
    LinearMap.dualMap_surjective_of_injective (contract_inj hs hsym hdim r)
  refine ⟨hsurj, ?_⟩
  intro A B C D _ _ _ _ _ _ _ _ F₀ F₁ F₂ h1 h2 hF1 hF2 hT d₀ d₁ H₀ H₁
  have cE : finrank k E = a := by
    simp only [E, Module.finrank_fintype_fun_eq_card, card_index]; rfl
  have cH : finrank k H = 3 * a := by
    simp only [H, Module.finrank_pi_fintype, Module.finrank_self,
      Fintype.card_fin, Finset.sum_const, Finset.card_univ, card_index, smul_eq_mul]
    simp only [a, n]; ring
  have cU : finrank k U = b * finrank k Q := by
    simp only [U, Subspace.dual_finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, card_index, smul_eq_mul]; rfl
  have cW : finrank k W = a * finrank k P := by
    simp only [W, Subspace.dual_finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
      Finset.card_univ, card_index, smul_eq_mul]; rfl
  have cK : finrank k (LinearMap.ker T) + a * finrank k P = b * finrank k Q := by
    have := LinearMap.finrank_range_add_finrank_ker T
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, cW, cU] at this
    linarith
  have e0 : finrank k H₀ = a := (h0_dim F₀ F₁ F₂ h1 h2 hF1 hF2).trans cE
  have e1 : finrank k H₁ = 3 * a + finrank k (LinearMap.ker T) :=
    (h1_dim F₀ F₁ F₂ T h2 hF1 hF2 hT).trans (by rw [cH])
  refine ⟨e0, by linarith, ?_⟩
  intro χ hP hQ
  rw [hP, hQ] at cK
  rw [e1]
  have ha : (a : ℚ) = (n+2) * (n+1) / 2 := by
    simp only [a]; rw [Nat.cast_choose_two]; push_cast; ring
  have hb : (b : ℚ) = (n+1) * n / 2 := by
    simp only [b]; rw [Nat.cast_choose_two]; push_cast; ring
  have h3 : 3 * n - 1 = 3 * r + 5 := by simp only [n]; omega
  rw [h3]
  have hK : (finrank k (LinearMap.ker T) : ℚ) + a * (χ + 2) = b * (7 * χ) := by exact_mod_cast cK
  have hn : (n : ℚ) = r + 2 := by simp [n]
  qify
  rw [hn] at ha hb
  push_cast [hn]
  rw [ha, hb] at hK
  linear_combination hK + 2 * ha
