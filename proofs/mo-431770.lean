import OMAStatements.S_mo_431770

open OMA.S_mo_431770

theorem OMA.solution : type_of% @OMA.S_mo_431770.main := by
  intro L _ _ _ _ K P h hP
  have : Nontrivial P := (LieSubmodule.nontrivial_iff_ne_bot ℝ K L).mpr hP
  refine LieModule.IsIrreducible.mk fun P₁ hP₁ => ?_
  let Q₁ : LieSubmodule ℝ K L := P₁.map P.incl
  have hQ₁_mem : ∀ x : L, x ∈ Q₁ ↔ ∃ y : P, y ∈ P₁ ∧ (y : L) = x := by
    intro x
    simp [Q₁, LieSubmodule.mem_map]
  have hQ₁_ne : Q₁ ≠ ⊥ := by
    intro hbot
    apply hP₁
    rw [eq_bot_iff]
    intro y hy
    have hmem : (y : L) ∈ Q₁ := (hQ₁_mem _).mpr ⟨y, hy, rfl⟩
    rw [hbot] at hmem
    exact Subtype.ext hmem
  let BP : LinearMap.BilinForm ℝ P := (killingForm ℝ L).restrict P.toSubmodule
  have hBP_refl : BP.IsRefl := fun x y hxy => by
    change killingForm ℝ L (y : L) (x : L) = 0
    rw [LieModule.traceForm_comm]
    exact hxy
  let P₂ : Submodule ℝ P := BP.orthogonal P₁.toSubmodule
  have hdisj : Disjoint P₁.toSubmodule P₂ := by
    rw [Submodule.disjoint_def]
    intro x hx₁ hx₂
    by_contra hx0
    have hpos : 0 < killingForm ℝ L (x : L) (x : L) :=
      h.killing_pos x.1 x.2 (by simpa using hx0)
    have hzero : killingForm ℝ L (x : L) (x : L) = 0 := hx₂ x hx₁
    linarith
  have hcomplP : IsCompl P₁.toSubmodule P₂ :=
    (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hBP_refl).mpr hdisj
  have hcomm : ∀ x ∈ P₁, ∀ y ∈ P₂, ⁅(x : L), (y : L)⁆ = 0 := by
    intro x hx y hy
    have hxyK : ⁅(x : L), (y : L)⁆ ∈ K := h.bracket_mem x.1 x.2 y.1 y.2
    by_contra hne
    have hneg : killingForm ℝ L ⁅(x : L), (y : L)⁆ ⁅(x : L), (y : L)⁆ < 0 :=
      h.killing_neg _ hxyK hne
    let k : K := ⟨⁅(x : L), (y : L)⁆, hxyK⟩
    have hkx : ⁅k, x⁆ ∈ P₁ := P₁.lie_mem hx
    have hzero : killingForm ℝ L ⁅(k : L), (x : L)⁆ (y : L) = 0 :=
      hy ⁅k, x⁆ hkx
    have hinv : killingForm ℝ L (k : L) ⁅(x : L), (y : L)⁆ =
        killingForm ℝ L ⁅(k : L), (x : L)⁆ (y : L) :=
      (LieModule.traceForm_apply_lie_apply ℝ L L (k : L) (x : L) (y : L)).symm
    have heq0 : killingForm ℝ L ⁅(x : L), (y : L)⁆ ⁅(x : L), (y : L)⁆ = 0 :=
      hinv.trans hzero
    linarith
  let gen : Set L := {z : L | ∃ x : P, x ∈ P₁ ∧ ∃ y : P, y ∈ P₁ ∧ z = ⁅(x : L), (y : L)⁆}
  let S : Submodule ℝ L := Submodule.span ℝ gen
  have hS_le_K : S ≤ K.toSubmodule := by
    rw [Submodule.span_le]
    rintro z ⟨x, _, y, _, rfl⟩
    exact h.bracket_mem x.1 x.2 y.1 y.2
  have hK_S : ∀ k ∈ K, ∀ s ∈ S, ⁅k, s⁆ ∈ S := by
    intro k hk s hs
    induction hs using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨x, hx, y, hy, rfl⟩
      rw [leibniz_lie]
      have h1 : ⁅k, (x : L)⁆ = ((⁅(⟨k, hk⟩ : K), x⁆ : P) : L) := rfl
      have h2 : ⁅k, (y : L)⁆ = ((⁅(⟨k, hk⟩ : K), y⁆ : P) : L) := rfl
      refine Submodule.add_mem _ (Submodule.subset_span ?_) (Submodule.subset_span ?_)
      · exact ⟨⁅(⟨k, hk⟩ : K), x⁆, P₁.lie_mem hx, y, hy, by rw [h1]⟩
      · exact ⟨x, hx, ⁅(⟨k, hk⟩ : K), y⁆, P₁.lie_mem hy, by rw [h2]⟩
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [lie_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ c ih
  have hP₁_S : ∀ x : P, x ∈ P₁ → ∀ s ∈ S, ⁅(x : L), s⁆ ∈ Q₁.toSubmodule := by
    intro x hx s hs
    have hsK : s ∈ K := hS_le_K hs
    have hneg : ⁅(x : L), s⁆ = -⁅s, (x : L)⁆ := by rw [← lie_skew]
    rw [hneg]
    refine Submodule.neg_mem _ ?_
    exact (hQ₁_mem _).mpr ⟨⁅(⟨s, hsK⟩ : K), x⁆, P₁.lie_mem hx, rfl⟩
  have hP₂_S : ∀ y : P, y ∈ P₂ → ∀ s ∈ S, ⁅(y : L), s⁆ = 0 := by
    intro y hy s hs
    induction hs using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨u, hu, v, hv, rfl⟩
      rw [leibniz_lie]
      have h1 : ⁅(y : L), (u : L)⁆ = 0 := by rw [← lie_skew, hcomm u hu y hy, neg_zero]
      have h2 : ⁅(y : L), (v : L)⁆ = 0 := by rw [← lie_skew, hcomm v hv y hy, neg_zero]
      simp [h1, h2]
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [lie_add, ih₁, ih₂, add_zero]
    | smul c _ _ ih => rw [lie_smul, ih, smul_zero]
  let I : LieIdeal ℝ L :=
    { toSubmodule := S ⊔ Q₁.toSubmodule
      lie_mem := by
        intro a b hb
        have ha : a ∈ K.toSubmodule ⊔ P.toSubmodule := by
          rw [h.isCompl.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp ha with ⟨k, hk, p, hp, rfl⟩
        have hp_mem : (⟨p, hp⟩ : P) ∈ P₁.toSubmodule ⊔ P₂ := by
          rw [hcomplP.sup_eq_top]; trivial
        rcases Submodule.mem_sup.mp hp_mem with ⟨p₁, hp₁, p₂, hp₂, hp_eq⟩
        have hp_eqL : p = (p₁ : L) + (p₂ : L) := congrArg Subtype.val hp_eq.symm
        rcases Submodule.mem_sup.mp hb with ⟨s, hs, q, hq, rfl⟩
        rcases (hQ₁_mem q).mp hq with ⟨q₁, hq₁, rfl⟩
        rw [hp_eqL, add_lie, add_lie, lie_add, lie_add, lie_add]
        refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) (Submodule.add_mem _ ?_ ?_)
        · exact Submodule.mem_sup_left (hK_S k hk s hs)
        · exact Submodule.mem_sup_right ((hQ₁_mem _).mpr ⟨⁅(⟨k, hk⟩ : K), q₁⁆, P₁.lie_mem hq₁, rfl⟩)
        · exact Submodule.add_mem _ (Submodule.mem_sup_right (hP₁_S p₁ hp₁ s hs))
            (Submodule.mem_sup_left (Submodule.subset_span ⟨p₁, hp₁, q₁, hq₁, rfl⟩))
        · have hq₂ : ⁅(p₂ : L), (q₁ : L)⁆ = 0 := by
            rw [← lie_skew, hcomm q₁ hq₁ p₂ hp₂, neg_zero]
          rw [hP₂_S p₂ hp₂ s hs, hq₂, add_zero]
          exact Submodule.zero_mem _ }
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℝ) (L := L) I with hbot | htop
  · exfalso
    apply hQ₁_ne
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ I := Submodule.mem_sup_right hx
    rw [hbot] at this
    exact this
  · rw [eq_top_iff]
    intro p _
    have hpI : (p : L) ∈ I := by rw [htop]; trivial
    rcases Submodule.mem_sup.mp hpI with ⟨s, hs, q, hq, hsq⟩
    rcases (hQ₁_mem q).mp hq with ⟨q₁, hq₁, rfl⟩
    have hsP : s ∈ P.toSubmodule := by
      have : s = (p : L) - (q₁ : L) := eq_sub_of_add_eq hsq
      rw [this]
      exact Submodule.sub_mem _ p.2 q₁.2
    have hs0 : s = 0 := by
      have hmem : s ∈ K.toSubmodule ⊓ P.toSubmodule := ⟨hS_le_K hs, hsP⟩
      rw [h.isCompl.inf_eq_bot] at hmem
      exact hmem
    have hpq : p = q₁ := Subtype.ext (by simpa [hs0] using hsq.symm)
    rwa [hpq]
