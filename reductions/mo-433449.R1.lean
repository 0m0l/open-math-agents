import OMAStatements.S_mo_433449

/- Credit: @bigdegenenergy -/

namespace OMA.R_mo_433449_R1

open OMA.S_mo_433449 (SubIso Extends homogeneity)

/-- Finite abelian simple groups have no nonextendible subgroup isomorphisms. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Finite G → IsSimpleGroup G →
    (∀ x y : G, x * y = y * x) → homogeneity G = 1

/-- The rank-one family of projective special linear groups has an attained
maximum among its subunit homogeneity values. -/
def H2 : Prop :=
  ∃ (G₀ : Type) (_ : Group G₀), Finite G₀ ∧ IsSimpleGroup G₀ ∧ homogeneity G₀ < 1 ∧
    (∃ (F : Type) (_ : Field F), Finite F ∧
      Nonempty (G₀ ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) ∧
    ∀ (G : Type) [Group G], Finite G → IsSimpleGroup G → homogeneity G < 1 →
      (∃ (F : Type) (_ : Field F), Finite F ∧
        Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) →
      homogeneity G ≤ homogeneity G₀

/-- The nonabelian simple groups outside the rank-one family, if they
contribute any subunit values, have an attained maximum there. -/
def H3 : Prop :=
  ∀ (W : Type) [Group W], Finite W → IsSimpleGroup W → homogeneity W < 1 →
    (¬ ∀ x y : W, x * y = y * x) →
    (¬ ∃ (F : Type) (_ : Field F), Finite F ∧
      Nonempty (W ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) →
    ∃ (G₀ : Type) (_ : Group G₀), Finite G₀ ∧ IsSimpleGroup G₀ ∧ homogeneity G₀ < 1 ∧
      (¬ ∀ x y : G₀, x * y = y * x) ∧
      (¬ ∃ (F : Type) (_ : Field F), Finite F ∧
        Nonempty (G₀ ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) ∧
      ∀ (G : Type) [Group G], Finite G → IsSimpleGroup G → homogeneity G < 1 →
        (¬ ∀ x y : G, x * y = y * x) →
        (¬ ∃ (F : Type) (_ : Field F), Finite F ∧
          Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) →
        homogeneity G ≤ homogeneity G₀

private theorem extends_of_comm {G : Type} [Group G] [IsSimpleGroup G]
    (hc : ∀ x y : G, x * y = y * x) (t : SubIso G) : Extends t := by
  have ends (H : Subgroup G) : H = ⊥ ∨ H = ⊤ := by
    apply Subgroup.Normal.eq_bot_or_eq_top
    constructor
    intro n hn g
    rwa [hc g n, mul_assoc, mul_inv_cancel, mul_one]
  have noMixed (e : (⊤ : Subgroup G) ≃* (⊥ : Subgroup G)) : False := by
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have he : e ⟨g, Subgroup.mem_top g⟩ = e 1 := Subsingleton.elim _ _
    exact hg (congrArg Subtype.val (e.injective he))
  obtain ⟨H, K, e⟩ := t
  rcases ends H with rfl | rfl <;> rcases ends K with rfl | rfl
  · refine ⟨MulEquiv.refl G, fun h => ?_⟩
    exact congrArg Subtype.val (Subsingleton.elim h (e h))
  · exact (noMixed e.symm).elim
  · exact (noMixed e).elim
  · exact ⟨(Subgroup.topEquiv.symm.trans e).trans Subgroup.topEquiv, fun _ => rfl⟩

/-- The abelian case is proved independently of either maximization hypothesis. -/
theorem abelian_case : H1 := by
  intro G _ hfin hs hc
  letI : Finite G := hfin
  letI : IsSimpleGroup G := hs
  have hall : ∀ t : SubIso G, Extends t := extends_of_comm hc
  have hcard := Nat.card_congr (Equiv.subtypeUnivEquiv hall)
  letI : Nonempty (SubIso G) := ⟨⟨⊥, ⊥, MulEquiv.refl _⟩⟩
  have hpos : 0 < Nat.card (SubIso G) := Nat.card_pos
  rw [homogeneity, hcard, div_self]
  exact_mod_cast hpos.ne'

/-- Compare the maxima from the two nonabelian families, after excluding
abelian groups via their homogeneity of one. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_433449.main := by
  classical
  intro h₁ h₂ h₃
  have nonab (G : Type) [Group G] (hf : Finite G) (hs : IsSimpleGroup G)
      (hh : homogeneity G < 1) : ¬ ∀ x y : G, x * y = y * x := by
    intro hc
    exact hh.ne (h₁ G hf hs hc)
  obtain ⟨P, iP, fP, sP, lP, _, maxP⟩ := h₂
  by_cases hex : ∃ (W : Type) (_ : Group W), Finite W ∧ IsSimpleGroup W ∧
      homogeneity W < 1 ∧
      ¬ (∃ (F : Type) (_ : Field F), Finite F ∧
        Nonempty (W ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F))
  · obtain ⟨W, iW, fW, sW, lW, outW⟩ := hex
    obtain ⟨Q, iQ, fQ, sQ, lQ, _, _, maxQ⟩ := h₃ W fW sW lW (nonab W fW sW lW) outW
    have bound (G : Type) [Group G] (hf : Finite G) (hs : IsSimpleGroup G)
        (hh : homogeneity G < 1) :
        homogeneity G ≤ homogeneity P ∨ homogeneity G ≤ homogeneity Q := by
      by_cases h : ∃ (F : Type) (_ : Field F), Finite F ∧
          Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
      · exact Or.inl (maxP G hf hs hh h)
      · exact Or.inr (maxQ G hf hs hh (nonab G hf hs hh) h)
    rcases le_total (homogeneity P) (homogeneity Q) with hpq | hqp
    · refine ⟨Q, iQ, fQ, sQ, lQ, ?_⟩
      intro G _ hf hs hh
      exact (bound G hf hs hh).elim (fun hp => hp.trans hpq) id
    · refine ⟨P, iP, fP, sP, lP, ?_⟩
      intro G _ hf hs hh
      exact (bound G hf hs hh).elim id (fun hq => hq.trans hqp)
  · refine ⟨P, iP, fP, sP, lP, ?_⟩
    intro G iG hf hs hh
    apply maxP G hf hs hh
    by_contra hout
    exact hex ⟨G, iG, hf, hs, hh, hout⟩

end OMA.R_mo_433449_R1
